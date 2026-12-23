/-
Surgery on a link in two stages, for any splitting of its components.
-/
import Canon.Lemmas.Manifold3.SurgeryMapSnoc

/-!
# Surgery in two stages

The components of a link are divided into two families by embeddings `f₁` and `f₂` of their index
types.  A surgery map along the first family followed by a surgery map along the image of the
second family is a surgery map along the whole link, with coefficients `0 / 1` throughout.

## Main results

* `Export.SphereGluing.isSurgeryMap_of_split`
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Export.SphereGluing

open Manifold3

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {oY : Manifold.Orientation (𝓡 3) Y} {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {oM : Manifold.Orientation (𝓡 3) M} {P : Type*} [TopologicalSpace P]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) P] [IsManifold (𝓡 3) ∞ P]
  {oP : Manifold.Orientation (𝓡 3) P} {n₁ n₂ n : ℕ} {L : Knot.Link (𝓡 3) Y n}

omit [IsManifold (𝓡 3) ∞ Y] in
/-- A point off a link is off each of its sublinks. -/
theorem mem_complement_of_sublink (f : Fin n₁ ↪ Fin n) {x : Y} (hx : x ∈ L.complement) :
    x ∈ (L.sublink f).complement := by
  rw [Knot.Link.mem_complement] at hx ⊢
  exact fun i t => hx _ t

/-- The polar form of a nonzero complex number, as an exponential. -/
theorem exp_log_norm_add_arg {w : ℂ} (hw : w ≠ 0) :
    Complex.exp ((Real.log ‖w‖ : ℂ) + (w.arg : ℂ) * Complex.I) = w := by
  rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log (norm_pos_iff.2 hw),
    Complex.norm_mul_exp_arg_mul_I]

/-- **Two stages of one surgery.**  If `g` is the surgery along the components in the range of
`f₁` and `g₂` the surgery along the images under `g` of the solid tori of the components in the
range of `f₂`, then `g₂ ∘ g` is the surgery along the whole link. -/
theorem isSurgeryMap_of_split {T : Knot.Tube L} (f₁ : Fin n₁ ↪ Fin n) (f₂ : Fin n₂ ↪ Fin n)
    (hdisj : ∀ i j, f₁ i ≠ f₂ j) (hcover : ∀ k, (∃ i, f₁ i = k) ∨ ∃ j, f₂ j = k)
    {T₁ : Knot.Tube (L.sublink f₁)} (hT₁ : ∀ i x, T₁ i x = T (f₁ i) x)
    {K : Knot.Link (𝓡 3) M n₂} {U : Knot.Tube K} {g : Y → M} {g₂ : M → P}
    (hU : ∀ j x, U j x = g (T (f₂ j) x)) (hT : T.PreservesOrientation oY)
    (hg : IsSurgeryMap oY T₁ 0 1 oM g) (hg₂ : IsSurgeryMap oM U 0 1 oP g₂) :
    IsSurgeryMap oY T 0 1 oP (g₂ ∘ g) := by
  classical
  have hs := fun {x} (hx : x ∈ (L.sublink f₁).complement) => hg.contMDiffAt_preservesAt hx
  have hs₂ := fun {x} (hx : x ∈ K.complement) => hg₂.contMDiffAt_preservesAt hx
  have hgi := hg.injOn
  have hgi₂ := hg₂.injOn
  obtain ⟨-, -, h, r, s, -, -, -, hhs, hho, hcov, hdet, hglue, hinj, hcore⟩ := hg
  obtain ⟨hP, -, h₂, r₂, s₂, -, -, -, hhs₂, hho₂, hcov₂, hdet₂, hglue₂, hinj₂, hcore₂⟩ := hg₂
  -- the second family lies off the first
  have hoff : ∀ j z, T (f₂ j) z ∈ (L.sublink f₁).complement := fun j z => by
    rw [Knot.Link.mem_complement]
    intro i t e
    have e' : T (f₁ i) (t, 0) = T (f₂ j) (z.1, z.2) := (T.core (f₁ i) t).trans e
    exact hdisj i j (T.injective e').1
  -- a new solid torus of the first stage lies off the carried solid tori
  have hsep : ∀ i z j x, h i z ≠ g (T (f₂ j) x) := by
    rintro i ⟨t, w⟩ j x e
    rcases eq_or_ne w 0 with rfl | hw
    · exact hcore i t ⟨⟨_, hoff j x⟩, e.symm⟩
    · have hy := T₁.mem_complement i
        (((1 : Fin n₁ → ℤ) i : ℝ) * w.arg + (s i : ℝ) * t)
        (Complex.exp_ne_zero ((Real.log ‖w‖ : ℂ) +
          ((((0 : Fin n₁ → ℤ) i : ℝ) * w.arg + (r i : ℝ) * t : ℝ) : ℂ) * Complex.I))
      have e1 := hglue i ⟨_, hy⟩ t (Real.log ‖w‖) w.arg rfl
      rw [exp_log_norm_add_arg hw] at e1
      have e2 := hgi hy (hoff j x) (e1.trans e)
      rw [hT₁] at e2
      exact hdisj i j (T.injective (t := x.1) (w' := x.2) e2).1
  have hK : ∀ j t, K j t = g (T (f₂ j) (t, 0)) := fun j t => by rw [← U.core, hU]
  have hmemK : ∀ i z, h i z ∈ K.complement := fun i z => by
    rw [Knot.Link.mem_complement]
    intro j t e
    exact hsep i z j _ (e.symm.trans (hK j t))
  have hgmem : ∀ x ∈ L.complement, g x ∈ K.complement := fun x hx => by
    rw [Knot.Link.mem_complement]
    intro j t e
    exact (Knot.Link.mem_complement L x).1 hx (f₂ j) t ((T.core _ t).symm.trans
      (hgi (hoff j _) (mem_complement_of_sublink f₁ hx) ((hK j t).symm.trans e)))
  obtain ⟨hemb, hgs, hor⟩ := isOpenEmbedding_of_preservesAt (oY := oY) (oM := oP)
    (U := L.complement) (f := g₂ ∘ g)
    (fun x hx => (hs₂ (hgmem x hx)).1.comp x (hs (mem_complement_of_sublink f₁ hx)).1)
    (fun x hx => (hs₂ (hgmem x hx)).2.comp (hs (mem_complement_of_sublink f₁ hx)).2
      ((hs₂ (hgmem x hx)).1.mdifferentiableAt (by simp))
      ((hs (mem_complement_of_sublink f₁ hx)).1.mdifferentiableAt (by simp)))
    (fun x hx y hy e => hgi (mem_complement_of_sublink f₁ hx) (mem_complement_of_sublink f₁ hy)
      (hgi₂ (hgmem x hx) (hgmem y hy) e))
  -- the two families as one
  let e : Fin n₁ ⊕ Fin n₂ ≃ Fin n := Equiv.ofBijective (Sum.elim f₁ f₂)
    ⟨Function.Injective.sumElim f₁.injective f₂.injective hdisj,
      fun k => (hcover k).elim (fun ⟨i, hi⟩ => ⟨.inl i, hi⟩) fun ⟨j, hj⟩ => ⟨.inr j, hj⟩⟩
  let H : Fin n → ℝ × ℂ → P := fun k => Sum.elim (fun i => g₂ ∘ h i) h₂ (e.symm k)
  let S : Fin n → ℤ := fun k => Sum.elim s s₂ (e.symm k)
  let R : Fin n → ℤ := fun k => Sum.elim r r₂ (e.symm k)
  have e1 : ∀ i, e.symm (f₁ i) = .inl i := fun i => e.symm_apply_apply (.inl i)
  have e2 : ∀ j, e.symm (f₂ j) = .inr j := fun j => e.symm_apply_apply (.inr j)
  have hall : ∀ {p : Fin n → Prop}, (∀ i, p (f₁ i)) → (∀ j, p (f₂ j)) → ∀ k, p k :=
    fun h1 h2 k => (hcover k).elim (fun ⟨i, hi⟩ => hi ▸ h1 i) fun ⟨j, hj⟩ => hj ▸ h2 j
  have hmix : ∀ i z j t w, g₂ (h i z) ≠ h₂ j (t, w) := by
    intro i z j t w e'
    rcases eq_or_ne w 0 with rfl | hw
    · exact hcore₂ j t ⟨⟨_, hmemK i z⟩, e'⟩
    · have hy := U.mem_complement j (((1 : Fin n₂ → ℤ) j : ℝ) * w.arg + (s₂ j : ℝ) * t)
        (Complex.exp_ne_zero ((Real.log ‖w‖ : ℂ) +
          ((((0 : Fin n₂ → ℤ) j : ℝ) * w.arg + (r₂ j : ℝ) * t : ℝ) : ℂ) * Complex.I))
      have h1 := hglue₂ j ⟨_, hy⟩ t (Real.log ‖w‖) w.arg rfl
      rw [exp_log_norm_add_arg hw] at h1
      have h3 := hgi₂ (hmemK i z) hy (e'.trans h1.symm)
      rw [hU] at h3
      exact hsep i z j _ h3
  refine ⟨hP, hT, H, R, S, hemb, hgs, hor, hall (fun i => ?_) fun j => ?_,
    hall (fun i => ?_) fun j => ?_, ?_, hall (fun i => ?_) fun j => ?_,
    hall (fun i y t u θ hy => ?_) fun j y t u θ hy => ?_, ?_,
    hall (fun i t => ?_) fun j t => ?_⟩
  · simp only [H, e1]
    exact fun z => (hs₂ (hmemK i z)).1.comp z (hhs i z)
  · simp only [H, e2]
    exact hhs₂ j
  · simp only [H, e1]
    exact fun z => (hs₂ (hmemK i z)).2.comp (hho i z)
      ((hs₂ (hmemK i z)).1.mdifferentiableAt (by simp)) ((hhs i).mdifferentiableAt (by simp))
  · simp only [H, e2]
    exact hho₂ j
  · refine eq_univ_of_forall fun x => ?_
    rcases (hcov₂ ▸ mem_univ x : x ∈ _) with ⟨⟨m, hm⟩, rfl⟩ | hx
    · rcases (hcov ▸ mem_univ m : m ∈ _) with ⟨⟨y, hy⟩, rfl⟩ | hy
      · refine Or.inl ⟨⟨y, ?_⟩, rfl⟩
        rw [Knot.Link.mem_complement]
        refine hall (fun i t e' => (Knot.Link.mem_complement _ y).1 hy i t e') fun j t e' => ?_
        exact (Knot.Link.mem_complement K _).1 hm j t (by rw [hK, T.core, e'])
      · obtain ⟨i, z, rfl⟩ := mem_iUnion.1 hy
        exact Or.inr (mem_iUnion.2 ⟨f₁ i, z, by simp [H, e1]⟩)
    · obtain ⟨j, z, rfl⟩ := mem_iUnion.1 hx
      exact Or.inr (mem_iUnion.2 ⟨f₂ j, z, by simp [H, e2]⟩)
  · simpa [S, R, e1] using hdet i
  · simpa [S, R, e2] using hdet₂ j
  · simp only [H, S, R, e1, Sum.elim_inl] at hy ⊢
    exact congrArg g₂ (hglue i ⟨y, mem_complement_of_sublink f₁ y.2⟩ t u θ
      (by rw [hT₁]; simpa using hy))
  · simp only [H, S, R, e2, Sum.elim_inr] at hy ⊢
    refine hglue₂ j ⟨g y, hgmem y y.2⟩ t u θ ?_
    rw [hU]
    simpa using congrArg g hy
  · intro k l t t' w w' he
    revert he
    refine hall (p := fun k => H k (t, w) = H l (t', w') → k = l ∧ w = w' ∧
      ∃ m : ℤ, t - t' = m * (2 * Real.pi)) (fun i => ?_) (fun j => ?_) k
    all_goals refine hall (p := fun l => H _ (t, w) = H l (t', w') → _ = l ∧ w = w' ∧
      ∃ m : ℤ, t - t' = m * (2 * Real.pi)) (fun a => ?_) (fun a => ?_) l
    all_goals intro he; simp only [H, e1, e2, Sum.elim_inl, Sum.elim_inr, Function.comp_apply] at he
    · obtain ⟨h1, h3⟩ := hinj _ _ _ _ _ _ (hgi₂ (hmemK _ _) (hmemK _ _) he)
      exact ⟨congrArg _ h1, h3⟩
    · exact absurd he (hmix _ _ _ _ _)
    · exact absurd he.symm (hmix _ _ _ _ _)
    · obtain ⟨h1, h3⟩ := hinj₂ _ _ _ _ _ _ he
      exact ⟨congrArg _ h1, h3⟩
  · simp only [H, e1]
    rintro ⟨y, hy⟩
    exact hcore i t ⟨⟨y, mem_complement_of_sublink f₁ y.2⟩,
      hgi₂ (hgmem y y.2) (hmemK i _) hy⟩
  · simp only [H, e2]
    rintro ⟨y, hy⟩
    exact hcore₂ j t ⟨⟨_, hgmem y y.2⟩, hy⟩

end Export.SphereGluing
