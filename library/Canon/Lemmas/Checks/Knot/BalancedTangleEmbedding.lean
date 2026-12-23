/-
Balanced tangles as properly embedded compact one-manifolds.
-/
import Canon.Knot.BalancedTangle
import Canon.Lemmas.Checks.TangleEmbedding

/-!
# Balanced tangles are properly embedded one-manifolds

A tangle in the product sutured manifold `D × I` is a properly embedded compact one-manifold.  It
is called admissible if its end points avoid the sutures, so that they lie inside the two end
discs, and balanced if the two end discs contain equally many of them.  `Knot.BalancedTangle` lists
the arcs and the closed components of such a tangle by parametrisations instead.  The sets of
points are the same.

## Main definitions

* `Checks.BalancedTangleEmbedding.IsAdmissibleBalanced`: the definition by an embedding.

## Main results

* `Checks.BalancedTangleEmbedding.exists_carrier_eq_iff`: a set of points is that of some
  `Knot.BalancedTangle` exactly when it is the image of such an embedding.
-/

open Set Function Manifold
open scoped Manifold ContDiff Topology

noncomputable section

namespace Checks.BalancedTangleEmbedding

open CompactOrientedCurve Knot OneManifold TangleEmbedding

/-- **The definition by an embedding.**  The map `φ` embeds the compact one-manifold `X` smoothly
and properly in `D × I`: the boundary of `X` goes to the boundary of `D × I`, transversally, and
the interior to the interior.  The tangle is admissible, its end points lie in the open end discs,
and balanced, the bottom and the top disc contain equally many points of it. -/
structure IsAdmissibleBalanced (X : CompactOrientedCurve) (φ : X.carrier → ℂ × ℝ) : Prop where
  isSmoothEmbedding : IsSmoothEmbedding (𝓡∂ 1) 𝓘(ℝ, ℂ × ℝ) ∞ φ
  interior_mem : ∀ x, (𝓡∂ 1).IsInteriorPoint x → φ x ∈ openCylinder
  boundary_mem : ∀ x, (𝓡∂ 1).IsBoundaryPoint x → φ x ∈ endDiscs
  transverse : ∀ x, (𝓡∂ 1).IsBoundaryPoint x → mfderiv (𝓡∂ 1) 𝓘(ℝ) (fun y => (φ y).2) x ≠ 0
  balanced : {p ∈ range φ | p.2 = 0}.ncard = {p ∈ range φ | p.2 = 1}.ncard

/-- The velocity of the height along a curve. -/
theorem deriv_height {γ : ℝ → ℂ × ℝ} (hγ : ContDiff ℝ ∞ γ) (t : ℝ) :
    deriv (fun s => (γ s).2) t = (deriv γ t).2 :=
  (hγ.differentiable (by simp) t).hasDerivAt.hasFDerivAt.snd.hasDerivAt.deriv.trans (by simp)

/-! ### The number of end points -/

/-- Let `E` list `2 a` different end points, all the points of a set at the heights `0` and `1`.
Then `a` of them are at the bottom exactly when the set has as many points at the bottom as at the
top. -/
theorem ncard_bottom_eq_iff {a : ℕ} {S : Set (ℂ × ℝ)} {E : Fin a × Bool → ℂ × ℝ} (hE : Injective E)
    (hS : range E = {p ∈ S | p.2 = 0 ∨ p.2 = 1}) :
    {q | (E q).2 = 0}.ncard = a ↔ {p ∈ S | p.2 = 0}.ncard = {p ∈ S | p.2 = 1}.ncard := by
  have hmem : ∀ q, E q ∈ S ∧ ((E q).2 = 0 ∨ (E q).2 = 1) := fun q => hS.subset (mem_range_self q)
  have himg : ∀ v : ℝ, v = 0 ∨ v = 1 → {p ∈ S | p.2 = v}.ncard = {q | (E q).2 = v}.ncard := by
    intro v hv
    rw [← ncard_image_of_injective _ hE]
    congr 1
    ext p
    constructor
    · rintro ⟨hp, rfl⟩
      obtain ⟨q, rfl⟩ := hS.superset ⟨hp, hv⟩
      exact ⟨q, rfl, rfl⟩
    · rintro ⟨q, hq, rfl⟩
      exact ⟨(hmem q).1, hq⟩
  have hsum : {q | (E q).2 = 0}.ncard + {q | (E q).2 = 1}.ncard = 2 * a := by
    have hd : Disjoint {q | (E q).2 = 0} {q | (E q).2 = 1} := disjoint_left.2 fun q h0 h1 =>
      zero_ne_one ((show (E q).2 = 0 from h0).symm.trans h1)
    rw [← ncard_union_eq hd,
      show {q | (E q).2 = 0} ∪ {q | (E q).2 = 1} = univ from eq_univ_of_forall fun q => (hmem q).2,
      ncard_univ, Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
      mul_comm]
  rw [himg 0 (.inl rfl), himg 1 (.inr rfl)]
  omega

/-! ### The agreement -/

/-- The components of an admissible balanced tangle form a `Knot.BalancedTangle`. -/
theorem IsAdmissibleBalanced.exists_balancedTangle {X : CompactOrientedCurve}
    {φ : X.carrier → ℂ × ℝ} (h : IsAdmissibleBalanced X φ) :
    ∃ (n c : ℕ) (T : BalancedTangle n c), T.carrier = range φ := by
  obtain ⟨a, c, α, β, hc⟩ := exists_areComponents X
  have hsm : ContMDiff (𝓡∂ 1) 𝓘(ℝ, ℂ × ℝ) ∞ φ := h.isSmoothEmbedding.isImmersion.contMDiff
  have hmd : MDifferentiable (𝓡∂ 1) 𝓘(ℝ, ℂ × ℝ) φ := hsm.mdifferentiable (by simp)
  have hφi : Injective φ := h.isSmoothEmbedding.isEmbedding.injective
  have hne := mfderiv_ne_zero_of_isSmoothEmbedding h.isSmoothEmbedding
  choose γ hγ hγf using fun i => exists_contDiff_extension
    (hsm.comp (hc.arc_isPart i).isLocalDiffeomorph.contMDiff)
  have hγ' : ∀ i (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1), γ i t = φ (α i (⟨t, ht⟩ : Icc (0 : ℝ) 1)) :=
    fun i t ht => hγf i (⟨t, ht⟩ : Icc (0 : ℝ) 1)
  have hbd : ∀ i (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1), t = 0 ∨ t = 1 →
      (𝓡∂ 1).IsBoundaryPoint (α i (⟨t, ht⟩ : Icc (0 : ℝ) 1)) := fun i t ht =>
    (hc.isBoundaryPoint_arc_iff i ⟨t, ht⟩).2
  have hint : ∀ x, ¬ (𝓡∂ 1).IsBoundaryPoint x → φ x ∈ openCylinder := fun x hx =>
    h.interior_mem x ((ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).2 hx)
  have hend : ∀ i (t : ℝ), t = 0 ∨ t = 1 → γ i t ∈ endDiscs := fun i t h01 => by
    have ht : t ∈ Icc (0 : ℝ) 1 := by rcases h01 with rfl | rfl <;> simp
    rw [hγ' i t ht]
    exact h.boundary_mem _ (hbd i t ht h01)
  have htr : ∀ i (t : ℝ), t = 0 ∨ t = 1 → (deriv (γ i) t).2 ≠ 0 := fun i t h01 h0 => by
    have ht : t ∈ Icc (0 : ℝ) 1 := by rcases h01 with rfl | rfl <;> simp
    refine h.transverse _ (hbd i t ht h01) ((mfderiv_comp_eq_zero_iff
      ((hc.arc_isPart i).isLocalDiffeomorph _)
      ((contDiff_snd.contMDiff.comp hsm).mdifferentiable (by simp) _)).1 ?_)
    have h2 : (Prod.snd ∘ φ) ∘ α i = fun s : Icc (0 : ℝ) 1 => (γ i s).2 :=
      funext fun s => congrArg Prod.snd (hγf i s).symm
    rw [h2]
    exact (mfderiv_interval_eq_zero_iff (contDiff_snd.comp (hγ i)) ⟨t, ht⟩).2
      ((deriv_height (hγ i) t).trans h0)
  have hinj : ∀ i i' t t', t ∈ Icc (0 : ℝ) 1 → t' ∈ Icc (0 : ℝ) 1 → γ i t = γ i' t' →
      i = i' ∧ t = t' := fun i i' t t' ht ht' he => by
    rw [hγ' i t ht, hγ' i' t' ht'] at he
    obtain ⟨h1, h2⟩ := hc.arc_injective (hφi he)
    exact ⟨h1, congrArg intervalVal h2⟩
  -- the points of the tangle are those of its curves
  have hrange : range φ = (⋃ i, γ i '' Icc (0 : ℝ) 1) ∪ ⋃ j, range (φ ∘ β j ∘ circlePoint) := by
    ext p
    constructor
    · rintro ⟨x, rfl⟩
      rcases hc.exists_eq x with ⟨i, t, rfl⟩ | ⟨j, t, -, rfl⟩
      · exact .inl (mem_iUnion.2 ⟨i, _, t.2, hγf i t⟩)
      · exact .inr (mem_iUnion.2 ⟨j, t, rfl⟩)
    · rintro (hp | hp)
      · obtain ⟨i, t, ht, rfl⟩ := mem_iUnion.1 hp
        exact ⟨_, (hγ' i t ht).symm⟩
      · obtain ⟨j, t, rfl⟩ := mem_iUnion.1 hp
        exact ⟨_, rfl⟩
  have hopen : ∀ i, ∀ t ∈ Ioo (0 : ℝ) 1, γ i t ∈ openCylinder := fun i t ht => by
    rw [hγ' i t ⟨ht.1.le, ht.2.le⟩]
    exact hint _ fun hb => ((hc.isBoundaryPoint_arc_iff i _).1 hb).elim ht.1.ne' ht.2.ne
  have hcirc : ∀ j t, φ (β j (circlePoint t)) ∈ openCylinder := fun j t =>
    hint _ (hc.not_isBoundaryPoint_circle j _)
  let T : BalancedTangle a c :=
    { arc := γ
      circle := fun j => φ ∘ β j ∘ circlePoint
      arc_contDiff := hγ
      circle_contDiff := fun j => contMDiff_iff_contDiff.1
        (hsm.comp (hc.isLocalDiffeomorph_circle j).contMDiff)
      circle_periodic := fun j t => by simp only [comp_apply, circlePoint_add_one]
      arc_deriv_ne_zero := fun i t ht h0 => hne _ ((mfderiv_comp_eq_zero_iff
        ((hc.arc_isPart i).isLocalDiffeomorph (⟨t, ht⟩ : Icc (0 : ℝ) 1)) (hmd _)).1 (by
          rw [show φ ∘ α i = fun s : Icc (0 : ℝ) 1 => γ i s from funext fun s => (hγf i s).symm]
          exact (mfderiv_interval_eq_zero_iff (hγ i) ⟨t, ht⟩).2 h0))
      circle_deriv_ne_zero := fun j t h0 => hne _ ((mfderiv_comp_eq_zero_iff
        (hc.isLocalDiffeomorph_circle j t) (hmd _)).1 (mfderiv_line_eq_zero_iff.2 h0))
      arc_injective := fun i i' t ht t' ht' => hinj i i' t t' ht ht'
      circle_injective := fun j j' t ht t' ht' he => by
        obtain ⟨h1, h2⟩ := hc.circle_injective (hφi he)
        exact ⟨h1, circlePoint_injOn ht ht' h2⟩
      arc_ne_circle := fun i j t ht t' he => by
        rw [hγ' i t ht] at he
        exact hc.arc_ne_circle _ _ _ _ (hφi he)
      arc_mem_openCylinder := hopen
      circle_mem_openCylinder := hcirc
      arc_zero_mem := fun i => hend i 0 (.inl rfl)
      arc_one_mem := fun i => hend i 1 (.inr rfl)
      arc_zero_transverse := fun i => htr i 0 (.inl rfl)
      arc_one_transverse := fun i => htr i 1 (.inr rfl)
      balanced := by
        have hb : ∀ b : Bool, (bif b then (1 : ℝ) else 0) = 0 ∨ (bif b then (1 : ℝ) else 0) = 1 :=
          fun b => by cases b <;> simp
        have hb' : ∀ b : Bool, (bif b then (1 : ℝ) else 0) ∈ Icc (0 : ℝ) 1 := fun b => by
          cases b <;> simp
        refine (ncard_bottom_eq_iff (E := fun p : Fin a × Bool => γ p.1 (bif p.2 then 1 else 0))
          ?_ ?_).2 h.balanced
        · rintro ⟨i, b⟩ ⟨i', b'⟩ he
          obtain ⟨rfl, ht⟩ := hinj _ _ _ _ (hb' b) (hb' b') he
          cases b <;> cases b' <;> simp at ht ⊢
        · ext p
          constructor
          · rintro ⟨⟨i, b⟩, rfl⟩
            exact ⟨⟨_, (hγ' i _ (hb' b)).symm⟩, (hend i _ (hb b)).2⟩
          · rintro ⟨hp, hp2⟩
            have hp' : p ∉ openCylinder := fun ho => by
              have h2 := ho.2
              rcases hp2 with e | e <;> simp [e] at h2
            rw [hrange] at hp
            rcases hp with hp | hp
            · obtain ⟨i, t, ht, rfl⟩ := mem_iUnion.1 hp
              rcases ht.1.eq_or_lt with rfl | h0
              · exact ⟨(i, false), rfl⟩
              rcases ht.2.eq_or_lt with rfl | h1
              · exact ⟨(i, true), rfl⟩
              exact absurd (hopen i t ⟨h0, h1⟩) hp'
            · obtain ⟨j, t, rfl⟩ := mem_iUnion.1 hp
              exact absurd (hcirc j t) hp' }
  exact ⟨a, c, T, hrange.symm⟩

/-- Every `Knot.BalancedTangle` is the image of an admissible balanced tangle. -/
theorem exists_isAdmissibleBalanced {n c : ℕ} (T : BalancedTangle n c) :
    ∃ (X : CompactOrientedCurve) (φ : X.carrier → ℂ × ℝ),
      IsAdmissibleBalanced X φ ∧ range φ = T.carrier := by
  obtain ⟨X, α, β, hc⟩ := exists_areComponents_of_numbers n c
  obtain ⟨φ, harc', hcirc'⟩ := hc.exists_map (fun i t => T.arc i (intervalVal t)) T.circle
    T.circle_periodic
  have harc : ∀ i, φ ∘ α i = fun t : Icc (0 : ℝ) 1 => T.arc i t := fun i => funext (harc' i)
  have hcirc : ∀ j, φ ∘ (β j ∘ circlePoint) = T.circle j := fun j => funext (hcirc' j)
  have hsm : ContMDiff (𝓡∂ 1) 𝓘(ℝ, ℂ × ℝ) ∞ φ := by
    refine hc.contMDiff (fun i => ?_) fun j => ?_
    · rw [harc]
      exact (T.arc_contDiff i).contMDiff.comp
        (contMDiff_subtypeVal_Icc (x := (0 : ℝ)) (y := 1) (n := ∞))
    · exact (congrArg (ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ × ℝ) ∞) (hcirc j)).mpr
        (T.circle_contDiff j).contMDiff
  have hmd : MDifferentiable (𝓡∂ 1) 𝓘(ℝ, ℂ × ℝ) φ := hsm.mdifferentiable (by simp)
  have hne : ∀ x, mfderiv (𝓡∂ 1) 𝓘(ℝ, ℂ × ℝ) φ x ≠ 0 := fun x h0 => by
    rcases hc.exists_eq x with ⟨i, t, rfl⟩ | ⟨j, t, -, rfl⟩
    · have h1 := (mfderiv_comp_eq_zero_iff ((hc.arc_isPart i).isLocalDiffeomorph t) (hmd _)).2 h0
      rw [harc] at h1
      exact T.arc_deriv_ne_zero i _ t.2 ((mfderiv_interval_eq_zero_iff (T.arc_contDiff i) t).1 h1)
    · have h1 := (mfderiv_comp_eq_zero_iff (p := β j ∘ circlePoint)
        (hc.isLocalDiffeomorph_circle j t) (hmd _)).2 h0
      rw [hcirc] at h1
      exact T.circle_deriv_ne_zero j t (mfderiv_line_eq_zero_iff.1 h1)
  have hi : Injective φ := fun x y hxy => by
    rcases hc.exists_eq x with ⟨i, t, rfl⟩ | ⟨j, t, ht, rfl⟩ <;>
      rcases hc.exists_eq y with ⟨i', t', rfl⟩ | ⟨j', t', ht', rfl⟩
    · obtain ⟨rfl, h2⟩ := T.arc_injective i i' _ t.2 _ t'.2
        ((harc' i t).symm.trans (hxy.trans (harc' i' t')))
      exact congrArg (α i) (Subtype.ext h2)
    · exact absurd ((harc' i t).symm.trans (hxy.trans (hcirc' j' t')))
        (T.arc_ne_circle i j' _ t.2 t')
    · exact absurd ((harc' i' t').symm.trans (hxy.symm.trans (hcirc' j t)))
        (T.arc_ne_circle i' j _ t'.2 t)
    · obtain ⟨rfl, h2⟩ := T.circle_injective j j' t ht t' ht'
        ((hcirc' j t).symm.trans (hxy.trans (hcirc' j' t')))
      rw [h2]
  have hrange : range φ = T.carrier := by
    ext p
    constructor
    · rintro ⟨x, rfl⟩
      rcases hc.exists_eq x with ⟨i, t, rfl⟩ | ⟨j, t, -, rfl⟩
      · exact .inl (mem_iUnion.2 ⟨i, intervalVal t, t.2, (harc' i t).symm⟩)
      · exact .inr (mem_iUnion.2 ⟨j, t, (hcirc' j t).symm⟩)
    · rintro (hp | hp)
      · obtain ⟨i, t, ht, rfl⟩ := mem_iUnion.1 hp
        exact ⟨_, harc' i ⟨t, ht⟩⟩
      · obtain ⟨j, t, rfl⟩ := mem_iUnion.1 hp
        exact ⟨_, hcirc' j t⟩
  have hend : ∀ i (t : ℝ), t = 0 ∨ t = 1 → T.arc i t ∈ endDiscs := fun i t h01 => by
    rcases h01 with rfl | rfl
    exacts [T.arc_zero_mem i, T.arc_one_mem i]
  have hbd : ∀ x, (𝓡∂ 1).IsBoundaryPoint x →
      ∃ i, ∃ t : Icc (0 : ℝ) 1, ((t : ℝ) = 0 ∨ (t : ℝ) = 1) ∧ α i t = x := fun x hx => by
    rcases hc.exists_eq x with ⟨i, t, rfl⟩ | ⟨j, t, -, rfl⟩
    · exact ⟨i, t, (hc.isBoundaryPoint_arc_iff i t).1 hx, rfl⟩
    · exact absurd hx (hc.not_isBoundaryPoint_circle j _)
  refine ⟨X, φ, ⟨HalfSpace.isSmoothEmbedding_of_injective_mfderiv (by simp) hsm hi
    fun x => injective_of_ne_zero (F := ℂ × ℝ) (hne x),
    fun x hx => ?_, fun x hx => ?_, fun x hx h0 => ?_, ?_⟩, hrange⟩
  · rw [ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint] at hx
    rcases hc.exists_eq x with ⟨i, t, rfl⟩ | ⟨j, t, -, rfl⟩
    · rw [hc.isBoundaryPoint_arc_iff i t, not_or] at hx
      rw [harc' i t]
      exact T.arc_mem_openCylinder i _ ⟨t.2.1.lt_of_ne' hx.1, t.2.2.lt_of_ne hx.2⟩
    · rw [hcirc']
      exact T.circle_mem_openCylinder j t
  · obtain ⟨i, t, h01, rfl⟩ := hbd x hx
    rw [harc' i t]
    exact hend i t h01
  · obtain ⟨i, t, h01, rfl⟩ := hbd x hx
    have h1 := (mfderiv_comp_eq_zero_iff ((hc.arc_isPart i).isLocalDiffeomorph t)
      ((contDiff_snd.contMDiff.comp hsm).mdifferentiable (by simp) _)).2 h0
    have h2 : (Prod.snd ∘ φ) ∘ α i = fun s : Icc (0 : ℝ) 1 => (T.arc i s).2 :=
      funext fun s => congrArg Prod.snd (harc' i s)
    rw [h2] at h1
    have h3 := (deriv_height (T.arc_contDiff i) t).symm.trans
      ((mfderiv_interval_eq_zero_iff (contDiff_snd.comp (T.arc_contDiff i)) t).1 h1)
    rcases h01 with h | h
    · rw [h] at h3
      exact T.arc_zero_transverse i h3
    · rw [h] at h3
      exact T.arc_one_transverse i h3
  · have hb : ∀ b : Bool, (bif b then (1 : ℝ) else 0) = 0 ∨ (bif b then (1 : ℝ) else 0) = 1 :=
      fun b => by cases b <;> simp
    have hb' : ∀ b : Bool, (bif b then (1 : ℝ) else 0) ∈ Icc (0 : ℝ) 1 := fun b => by
      cases b <;> simp
    rw [hrange]
    refine (ncard_bottom_eq_iff (E := fun p : Fin n × Bool => T.arc p.1 (bif p.2 then 1 else 0))
      ?_ ?_).1 T.balanced
    · rintro ⟨i, b⟩ ⟨i', b'⟩ he
      obtain ⟨rfl, ht⟩ := T.arc_injective _ _ _ (hb' b) _ (hb' b') he
      cases b <;> cases b' <;> simp at ht ⊢
    · ext p
      constructor
      · rintro ⟨⟨i, b⟩, rfl⟩
        exact ⟨.inl (mem_iUnion.2 ⟨i, _, hb' b, rfl⟩), (hend i _ (hb b)).2⟩
      · rintro ⟨hp, hp2⟩
        have hp' : p ∉ openCylinder := fun ho => by
          have h2 := ho.2
          rcases hp2 with e | e <;> simp [e] at h2
        rcases hp with hp | hp
        · obtain ⟨i, t, ht, rfl⟩ := mem_iUnion.1 hp
          rcases ht.1.eq_or_lt with rfl | h0
          · exact ⟨(i, false), rfl⟩
          rcases ht.2.eq_or_lt with rfl | h1
          · exact ⟨(i, true), rfl⟩
          exact absurd (T.arc_mem_openCylinder i t ⟨h0, h1⟩) hp'
        · obtain ⟨j, t, rfl⟩ := mem_iUnion.1 hp
          exact absurd (T.circle_mem_openCylinder j t) hp'

/-- **Agreement.**  The sets of points of the tangles `Knot.BalancedTangle` are the images of the
compact one-manifolds that are properly embedded in `D × I`, admissible and balanced. -/
theorem exists_carrier_eq_iff {S : Set (ℂ × ℝ)} :
    (∃ (n c : ℕ) (T : BalancedTangle n c), T.carrier = S) ↔
      ∃ (X : CompactOrientedCurve) (φ : X.carrier → ℂ × ℝ),
        IsAdmissibleBalanced X φ ∧ range φ = S := by
  constructor
  · rintro ⟨n, c, T, rfl⟩
    exact exists_isAdmissibleBalanced T
  · rintro ⟨X, φ, h, rfl⟩
    exact h.exists_balancedTangle

end Checks.BalancedTangleEmbedding
