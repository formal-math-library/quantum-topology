/-
Surgery on a graph clasper does not depend on the system of solid tori.
-/
import Canon.Lemmas.Clasper.AtlasUnique.Main
import Canon.Lemmas.Clasper.TubeShrink
import Canon.Lemmas.Clasper.TubeSurgery
import Canon.Lemmas.Knot.TubeCone
import Canon.Lemmas.Knot.TubeFlip
import Canon.Lemmas.Manifold.Orientation.OpensSummand

/-!
# Uniqueness of the result of surgery on a graph clasper

An orientation-preserving diffeomorphism carries a surgery along solid tori to the surgery along
their images, and the result does not see the directions in which the solid tori are run through.
Two systems of solid tori of a graph clasper differ by such a diffeomorphism, a renumbering and
changes of direction; so all results of surgery on the clasper are diffeomorphic, and each of
them is a result of the surgery along every system.

## Main results

* `Clasper.IsTubeSurgery.map_turn`: surgery along the image of a family of solid tori, some of
  them turned over.
* `Clasper.GraphClasper.IsSurgeryTube.diffeomorphic`: independence of the system of solid tori
  and of the neighbourhood.
* `Clasper.GraphClasper.IsSurgeryResult.diffeomorphic`: uniqueness of the result.
* `Clasper.GraphClasper.IsSurgeryResult.exists_isTubeSurgery`: a result is obtained along every
  system of solid tori, up to their collars.
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace Clasper

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {M' : Type*} [TopologicalSpace M'] [T2Space M']
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M'] [IsManifold (𝓡 3) ∞ M']
  {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {N' : Type*} [TopologicalSpace N']
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N'] [IsManifold (𝓡 3) ∞ N']
  {oM : Manifold.Orientation (𝓡 3) M} {oM' : Manifold.Orientation (𝓡 3) M'}
  {oN : Manifold.Orientation (𝓡 3) N} {oN' : Manifold.Orientation (𝓡 3) N'}

/-- The image of a family of solid tori under an orientation-preserving diffeomorphism, with
some of the solid tori turned over, has the same results of surgery. -/
theorem IsTubeSurgery.map_turn {ι : Type*} {κ : ι → ℝ × ℂ → M} (h : IsTubeSurgery oM κ oN)
    (Φ : M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ M') (hΦ : oM.Preserves oM' Φ) (S : ι → Bool) :
    IsTubeSurgery oM' (fun i p => Φ (κ i (turn (S i) p))) oN := by
  obtain ⟨c, e, L, T, hT, hN, hor, f, g, r, s, hf, hfs, ⟨oU, hU, hUf⟩, hgs, hgo, hcov, hdet,
    hglue⟩ := h
  let A : Fin c → (ℝ × ℂ) ≃L[ℝ] (ℝ × ℂ) := fun j =>
    if S (e j) then Knot.Tube.halfTurn else ContinuousLinearEquiv.refl ℝ (ℝ × ℂ)
  let T₁ := T.mapDiffeo Φ
  let L' : Knot.Link (𝓡 3) M' c :=
    { toFun := fun j t => T₁ j ((bif S (e j) then -1 else 1) * t, 0)
      contMDiff' := fun j => Knot.Tube.contMDiff_comp_curve (T₁.contMDiff j)
        (contDiff_const.mul contDiff_id) contDiff_const
      periodic' := fun j t => by
        cases S (e j)
        · simp only [cond_false, one_mul]
          exact T₁.periodic j t 0
        · simp only [cond_true]
          rw [← T₁.periodic j ((-1 : ℝ) * (t + 2 * Real.pi)) 0]
          congr 2
          ring
      mfderiv_ne_zero' := fun j t => Knot.Tube.mfderiv_comp_ne_zero (T₁.contMDiff j)
        ((hasDerivAt_id t).const_mul (bif S (e j) then (-1 : ℝ) else 1))
        (hasDerivAt_const t (0 : ℂ)) (Or.inl (by cases S (e j) <;> simp))
        (T₁.mfderiv_injective j _)
      injective' := fun i j a b hab => by
        obtain ⟨rfl, -, k, hk⟩ := T₁.injective hab
        refine ⟨rfl, ?_⟩
        cases hS : S (e i) <;> simp only [hS, cond_true, cond_false] at hk
        · exact ⟨k, by linarith⟩
        · exact ⟨-k, by push_cast; linarith⟩ }
  have hA : ∀ j (p : ℝ × ℂ), A j p = turn (S (e j)) p := fun j p => by
    cases hS : S (e j) <;> simp [A, hS, turn, turnOver]
  let T' : Knot.Tube L' :=
    { toFun := fun j p => T₁ j (A j p)
      contMDiff' := fun j => Knot.Tube.contMDiff_comp_cle (T₁.contMDiff j) (A j)
      periodic' := fun j t w => by
        simp only [hA]
        cases S (e j)
        · exact T₁.periodic j t w
        · show T₁ j (-(t + 2 * Real.pi), _) = T₁ j (-t, _)
          rw [← T₁.periodic j (-(t + 2 * Real.pi))]
          congr 2
          ring
      mfderiv_injective' := fun j p =>
        Knot.Tube.mfderiv_comp_cle_injective (T₁.contMDiff j) (A j) p (T₁.mfderiv_injective j _)
      injective' := fun i j a b w w' hab => by
        rw [hA, hA] at hab
        obtain ⟨rfl, -⟩ := T₁.injective hab
        refine ⟨rfl, ?_⟩
        cases hS : S (e i) <;> simp only [hS, turn, turnOver, if_true, Bool.false_eq_true,
          if_false] at hab <;> obtain ⟨-, h2, k, hk⟩ := T₁.injective hab
        · exact ⟨h2, k, hk⟩
        · exact ⟨(starRingEnd ℂ).injective h2, -k, by push_cast; linarith⟩
      core' := fun j t => by
        show T₁ j (A j (t, 0)) = T₁ j ((bif S (e j) then -1 else 1) * t, 0)
        rw [hA]
        cases S (e j) <;> simp [turn, turnOver] }
  have hT' : ∀ j (p : ℝ × ℂ), T' j p = Φ (T j (turn (S (e j)) p)) := fun j p => by
    show Φ (T j (A j p)) = _
    rw [hA]
  have hmem : ∀ y : L'.complement, Φ.symm (y : M') ∈ L.complement := fun y => by
    rw [Knot.Link.mem_complement]
    intro j t ht
    refine ((Knot.Link.mem_complement _ _).1 y.2) j ((bif S (e j) then -1 else 1) * t) ?_
    show Φ (T j _) = (y : M')
    rw [← Φ.apply_symm_apply (y : M'), ← ht, ← T.core j t]
    cases S (e j) <;> simp
  have hmem' : ∀ x : L.complement, Φ (x : M) ∈ L'.complement := fun x => by
    rw [Knot.Link.mem_complement]
    intro j t ht
    have h1 : Φ (T j ((bif S (e j) then -1 else 1) * t, 0)) = Φ (x : M) := ht
    have h2 := Φ.injective h1
    rw [T.core] at h2
    exact ((Knot.Link.mem_complement _ _).1 x.2) j _ h2
  let ψ : L'.complement ≃ₜ L.complement :=
    { toFun := fun y => ⟨Φ.symm y, hmem y⟩
      invFun := fun x => ⟨Φ x, hmem' x⟩
      left_inv := fun y => Subtype.ext (Φ.apply_symm_apply _)
      right_inv := fun x => Subtype.ext (Φ.symm_apply_apply _)
      continuous_toFun := (Φ.symm.continuous.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (Φ.continuous.comp continuous_subtype_val).subtype_mk _ }
  have hψ : ContMDiff (𝓡 3) (𝓡 3) ∞ ψ :=
    (ContMDiff.subtypeVal_comp_iff L.complement ψ).1 (Φ.symm.contMDiff.comp contMDiff_subtype_val)
  refine ⟨c, e, L', T', fun j => funext fun p => by rw [hT', hT], hN, fun j p => ?_,
    f ∘ ψ, fun j => g j ∘ turn (S (e j)), r, s, hf.comp ψ.isOpenEmbedding, hfs.comp hψ,
    ⟨oM'.restrictOpens L'.complement, oM'.restrictOpens_preserves _, fun y => ?_⟩,
    fun j => (hgs j).comp (contDiff_turn _).contMDiff, fun j p => ?_, ?_, hdet,
    fun j y t u θ hy => ?_⟩
  · have e' : T' j = Φ ∘ T j ∘ turn (S (e j)) := funext (hT' j)
    rw [e']
    have hd : MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T j) (turn (S (e j)) p) := by
      have h1 := (T.contMDiff j).mdifferentiableAt (x := turn (S (e j)) p) (by simp)
      rwa [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h1
    exact (hΦ _).comp ((hor j _).comp (preservesAt_turn _ p) hd
      ((contDiff_turn _).contMDiff.mdifferentiableAt (by simp)))
      (Φ.contMDiff.mdifferentiableAt (by simp))
      (hd.comp p ((contDiff_turn _).contMDiff.mdifferentiableAt (by simp)))
  · have hψo : (oM'.restrictOpens L'.complement).Preserves oU ψ := by
      rw [Manifold.Orientation.eq_restrictOpens_of_preserves hU]
      refine Manifold.Orientation.Preserves.of_subtype_val_comp
        (hψ.mdifferentiable (by simp)) fun x => ?_
      exact ((Manifold.Orientation.Preserves.diffeomorph_symm hΦ) (x : M')).comp
        (oM'.restrictOpens_preserves _ x) (Φ.symm.contMDiff.mdifferentiableAt (by simp))
        ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero)
    exact (hUf _).comp (hψo y) ((hfs _).mdifferentiableAt (by simp))
      (hψ.mdifferentiableAt (by simp))
  · exact (hgo j _).comp (preservesAt_turn _ p) ((hgs j).mdifferentiableAt (by simp))
      ((contDiff_turn _).contMDiff.mdifferentiableAt (by simp))
  · have hr : ∀ j, Set.range (g j ∘ turn (S (e j))) = Set.range (g j) := fun j =>
      (Involutive.surjective (turn_turn _)).range_comp _
    rw [ψ.surjective.range_comp, iUnion_congr hr, hcov]
  · rw [hT'] at hy
    have hy' : ((ψ y : L.complement) : M) = T j (turn (S (e j))
        (((1 : ℤ) : ℝ) * θ + (s j : ℝ) * t,
          Complex.exp ((u : ℂ) + ((((0 : ℤ) : ℝ) * θ + (r j : ℝ) * t : ℝ) : ℂ) * Complex.I))) := by
      show Φ.symm (y : M') = _
      rw [hy, Φ.symm_apply_apply]
    show f (ψ y) = g j (turn (S (e j)) _)
    cases hS : S (e j)
    · rw [hS] at hy'
      exact hglue j _ t u θ hy'
    · rw [hS] at hy'
      have hconj : ∀ a : ℝ, (starRingEnd ℂ) (Complex.exp ((u : ℂ) + (a : ℂ) * Complex.I)) =
          Complex.exp ((u : ℂ) + ((-a : ℝ) : ℂ) * Complex.I) := fun a => by
        rw [← Complex.exp_conj]
        simp
      simp only [turn, turnOver, if_true, hconj] at hy' ⊢
      refine hglue j _ (-t) u (-θ) (hy'.trans (congrArg (T j) (Prod.ext (by ring) ?_)))
      refine congrArg Complex.exp ?_
      push_cast [Int.cast_zero]
      ring

namespace GraphClasper

variable {γ : Set M} {G : GraphClasper oM γ} {U U' : Set M}
  {κ κ' : Fin G.numEdges × Bool → ℝ × ℂ → M}

/-- A result of surgery along one system of solid tori is, for every second system, a result of
surgery along a family which agrees with the second system on the solid tori `‖w‖ ≤ 1` and is a
system itself. -/
theorem IsSurgeryTube.exists_isTubeSurgery (hκ : G.IsSurgeryTube U κ)
    (hκ' : G.IsSurgeryTube U' κ') (h : IsTubeSurgery oM κ oN) :
    ∃ κ'' : Fin G.numEdges × Bool → ℝ × ℂ → M, G.IsSurgeryTube U' κ'' ∧
      (∀ z t (w : ℂ), ‖w‖ ≤ 1 → κ'' z (t, w) = κ' z (t, w)) ∧ IsTubeSurgery oM κ'' oN := by
  obtain ⟨Ψ, e, S, hΨ, hval⟩ := hκ.exists_push hκ'
  have h1 := (h.map_turn Ψ hΨ.preserves S).reindex e.symm
  have heq : ∀ z t (w : ℂ), ‖w‖ ≤ 1 →
      Ψ (κ (e.symm z) (turn (S (e.symm z)) (t, w))) = κ' z (t, w) := fun z t w hw => by
    rw [hval (e.symm z) (turn (S (e.symm z)) (t, w)).1 _ (by rw [norm_turn_snd]; exact hw),
      Prod.mk.eta, turn_turn, Equiv.apply_symm_apply]
  refine ⟨_, ?_, heq, h1⟩
  obtain ⟨ends, twist, χ, hA, hU, hv⟩ := hκ'
  exact ⟨ends, twist, χ, hA, hU, fun x t w hw => (heq (ends x) t w hw).trans (hv x t w hw)⟩

/-- **Independence of the system of solid tori.**  Surgeries along two systems of solid tori of a
graph clasper, in any two neighbourhoods of it, give diffeomorphic oriented manifolds. -/
theorem IsSurgeryTube.diffeomorphic (hκ : G.IsSurgeryTube U κ) (hκ' : G.IsSurgeryTube U' κ')
    (h : IsTubeSurgery oM κ oN) (h' : IsTubeSurgery oM κ' oN') : oN.Diffeomorphic oN' := by
  obtain ⟨κ'', -, heq, h''⟩ := hκ.exists_isTubeSurgery hκ' h
  exact h''.diffeomorphic_of_eqOn h' fun z t w hw => heq z t w hw.le

/-- **Uniqueness of the result of surgery on a graph clasper.** -/
theorem IsSurgeryResult.diffeomorphic (h : G.IsSurgeryResult oN) (h' : G.IsSurgeryResult oN') :
    oN.Diffeomorphic oN' := by
  obtain ⟨U, κ, hκ, hS⟩ := h
  obtain ⟨U', κ', hκ', hS'⟩ := h'
  exact hκ.diffeomorphic hκ' hS hS'

/-- Given one result of surgery on a graph clasper, the results are the oriented manifolds related
to it by an orientation-preserving diffeomorphism. -/
theorem IsSurgeryResult.iff_diffeomorphic (h : G.IsSurgeryResult oN) :
    G.IsSurgeryResult oN' ↔ oN.Diffeomorphic oN' :=
  ⟨fun h' => h.diffeomorphic h', fun hd => h.congr_right hd⟩

/-- A result of surgery on a graph clasper is a result of the surgery along every system of solid
tori of it, up to the collars of the solid tori. -/
theorem IsSurgeryResult.exists_isTubeSurgery (h : G.IsSurgeryResult oN)
    (hκ : G.IsSurgeryTube U κ) :
    ∃ κ' : Fin G.numEdges × Bool → ℝ × ℂ → M, G.IsSurgeryTube U κ' ∧
      (∀ z t (w : ℂ), ‖w‖ ≤ 1 → κ' z (t, w) = κ z (t, w)) ∧ IsTubeSurgery oM κ' oN := by
  obtain ⟨U₀, κ₀, hκ₀, hS⟩ := h
  exact hκ₀.exists_isTubeSurgery hκ hS

/-- If some surgery along a system of solid tori of a graph clasper has a result, then the
results of the surgery along this system are exactly the results of surgery on the clasper. -/
theorem IsSurgeryTube.isTubeSurgery_iff (hκ : G.IsSurgeryTube U κ) (h : IsTubeSurgery oM κ oN) :
    IsTubeSurgery oM κ oN' ↔ G.IsSurgeryResult oN' :=
  ⟨fun h' => ⟨U, κ, hκ, h'⟩, fun h' =>
    h.congr_right (IsSurgeryResult.diffeomorphic ⟨U, κ, hκ, h⟩ h')⟩

end GraphClasper

end Clasper
