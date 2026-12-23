import Canon.Braid.UniversalVassiliev
import Canon.Lemmas.Braid.Magnus.NonMultiplicative
import Canon.Lemmas.Braid.UniversalVassiliev

/-!
# Tests for universal Vassiliev invariants of pure braids

* The Magnus expansion of pure braids is a universal Vassiliev invariant, with coefficients in
  any commutative ring.
* The element of the group algebra of the pure braid group that a singular braid with trivial
  permutation determines exists and is unique, so the condition does not depend on a choice: it
  holds for one such element exactly when it holds for all.
* A universal Vassiliev invariant takes every pure braid to a series that starts with the empty
  diagram, and it detects the powers of the augmentation ideal of the group algebra: an element
  lies in the `n`-th power exactly when its value has no term of degree less than `n`. Two
  universal Vassiliev invariants have the same term of degree `n` on the `n`-th power.
* Its truncations are Vassiliev invariants: a linear map that kills the series without terms of
  degree at most `n`, applied to a universal Vassiliev invariant, is a Vassiliev invariant of
  order at most `n` of pure braids. Conversely every Vassiliev invariant of order at most `n` of
  pure braids factors through a universal Vassiliev invariant by such a linear map.
* Over a ring of characteristic zero a universal Vassiliev invariant is injective, and therefore
  Vassiliev invariants distinguish pure braids: two distinct pure braids differ in some term of
  the universal invariant, which is a Vassiliev invariant of order at most its degree.
* A universal Vassiliev invariant need not be multiplicative: the Magnus expansion is not, on
  three or more strands.
* Over a nonzero ring the zero map is not universal, and neither is the constant map `1` on two
  strands, which does not see the chord of the singular braid `τ₀ σ₀`.
-/

namespace Braid.UniversalVassilievSanity

open ChordDiagram MonoidAlgebra GroupAlgebra GradedCompletion SingularBraidMonoid BraidGroup

variable {k : Type*} [CommRing k] {m : ℕ}

/-- Example: the Magnus expansion of pure braids, with coefficients in any commutative ring, is a
universal Vassiliev invariant. -/
theorem isUniversalVassiliev_magnus (k : Type*) [CommRing k] (m : ℕ) :
    IsUniversalVassiliev (magnus k m) := by
  intro s hs
  obtain ⟨y, hy, hys⟩ := exists_subgroupIncl_eq_desingularize k hs
  exact ⟨y, hys.symm, fun d hd => mem_degreeGE.1 (magnusLin_mem_degreeGE k m hy) d hd,
    leading_eq_chordDiagram hs hys.symm⟩

/-- The element of the group algebra of the pure braid group that a singular braid with trivial
permutation determines exists and is unique. -/
theorem existsUnique_mapDomain_eq_desingularize (s : SingularBraidMonoid m)
    (hs : SingularBraidMonoid.toPerm m s = 1) :
    ∃! x : MonoidAlgebra k ↥(PureBraidGroup m),
      MonoidAlgebra.mapDomain Subtype.val x = desingularize k m s := by
  obtain ⟨y, -, hys⟩ := exists_subgroupIncl_eq_desingularize k hs
  exact ⟨y, hys.symm, fun z hz =>
    MonoidAlgebra.mapDomain_injective Subtype.val_injective (hz.trans hys)⟩

/-- The condition does not depend on a choice: since the element `x` that a singular braid with
trivial permutation determines is unique, a map is a universal Vassiliev invariant exactly when
the value of its linear extension at every such `x` has no term of degree less than the number
`n` of double points and has the chord diagram of the singular braid as its term of degree `n`. -/
theorem isUniversalVassiliev_iff_forall
    {Z : ↥(PureBraidGroup m) → GradedCompletion (HorizontalAlgebra.gradedPart k m)} :
    IsUniversalVassiliev Z ↔
      ∀ s : SingularBraidMonoid m, SingularBraidMonoid.toPerm m s = 1 →
        ∀ x : MonoidAlgebra k ↥(PureBraidGroup m),
          MonoidAlgebra.mapDomain Subtype.val x = desingularize k m s →
          (∀ d < s.doublePoints, component (HorizontalAlgebra.gradedPart k m) d
            (Finsupp.linearCombination k Z x.coeff) = 0) ∧
          component (HorizontalAlgebra.gradedPart k m) s.doublePoints
            (Finsupp.linearCombination k Z x.coeff) = chordDiagram k m s := by
  constructor
  · intro hZ s hs x hx
    obtain ⟨y, hy, h⟩ := hZ s hs
    have hxy : x = y :=
      MonoidAlgebra.mapDomain_injective Subtype.val_injective (hx.trans hy.symm)
    exact hxy ▸ h
  · intro h s hs
    obtain ⟨y, -, hys⟩ := exists_subgroupIncl_eq_desingularize k hs
    exact ⟨y, hys.symm, h s hs y hys.symm⟩

/-- A universal Vassiliev invariant takes every pure braid to a series whose term of degree `0`
is the empty diagram. -/
theorem component_zero_eq_one
    {Z : ↥(PureBraidGroup m) → GradedCompletion (HorizontalAlgebra.gradedPart k m)}
    (hZ : IsUniversalVassiliev Z) (β : ↥(PureBraidGroup m)) :
    component (HorizontalAlgebra.gradedPart k m) 0 (Z β) = 1 := by
  have hs : SingularBraidMonoid.toPerm m (ofBraid m (β : BraidGroup m)) = 1 := by
    rw [toPerm_ofBraid]
    exact PureBraidGroup.mem_iff.1 β.2
  obtain ⟨x, hx, -, h0⟩ := hZ _ hs
  have hxβ : x = MonoidAlgebra.single β 1 := by
    apply MonoidAlgebra.mapDomain_injective Subtype.val_injective
    rw [hx, desingularize_ofBraid, MonoidAlgebra.mapDomain_single]
  rw [doublePoints_ofBraid, hxβ, chordDiagram_ofBraid, ← lin_apply, lin_single, one_smul] at h0
  exact h0

/-- A universal Vassiliev invariant detects the powers of the augmentation ideal of the group
algebra of the pure braid group: an element lies in the `n`-th power exactly when its value has
no term of degree less than `n`. -/
theorem mem_augmentationIdeal_pow_iff
    {Z : ↥(PureBraidGroup m) → GradedCompletion (HorizontalAlgebra.gradedPart k m)}
    (hZ : IsUniversalVassiliev Z) (n : ℕ) (x : MonoidAlgebra k ↥(PureBraidGroup m)) :
    x ∈ MonoidAlgebra.augmentationIdealB k ↥(PureBraidGroup m) ^ n ↔
      ∀ d < n, component (HorizontalAlgebra.gradedPart k m) d
        (Finsupp.linearCombination k Z x.coeff) = 0 := by
  have h : x ∈ MonoidAlgebra.augmentationIdealB k ↥(PureBraidGroup m) ^ n ↔
      x ∈ augPow k ↥(PureBraidGroup m) n := by
    rw [← augmentationIdeal_pow_restrictScalars]
    exact Iff.rfl
  rw [h]
  exact ⟨fun hx => mem_degreeGE.1 (hZ.lin_mem_degreeGE hx),
    fun hx => hZ.mem_augPow_of_lin_mem_degreeGE (mem_degreeGE.2 hx)⟩

/-- Two universal Vassiliev invariants have the same term of degree `n` on the `n`-th power of
the augmentation ideal. -/
theorem component_eq_component_of_mem_augmentationIdeal_pow
    {Z Z' : ↥(PureBraidGroup m) → GradedCompletion (HorizontalAlgebra.gradedPart k m)}
    (hZ : IsUniversalVassiliev Z) (hZ' : IsUniversalVassiliev Z') (n : ℕ)
    (x : MonoidAlgebra k ↥(PureBraidGroup m))
    (hx : x ∈ MonoidAlgebra.augmentationIdealB k ↥(PureBraidGroup m) ^ n) :
    component (HorizontalAlgebra.gradedPart k m) n (Finsupp.linearCombination k Z x.coeff) =
      component (HorizontalAlgebra.gradedPart k m) n (Finsupp.linearCombination k Z' x.coeff) := by
  have hx' : x ∈ augPow k ↥(PureBraidGroup m) n := by
    rw [← augmentationIdeal_pow_restrictScalars]
    exact hx
  rw [← lin_apply, ← lin_apply, hZ.component_lin_eq_leading hx',
    hZ'.component_lin_eq_leading hx']

/-- The truncations of a universal Vassiliev invariant are Vassiliev invariants: if the linear map
`w` on series of chord diagrams kills the series without terms of degree at most `n`, then every
function on braids that is `w ∘ Z` on pure braids is a Vassiliev invariant of order at most `n`
of pure braids. -/
theorem isVassilievOn_of_isUniversalVassiliev
    {Z : ↥(PureBraidGroup m) → GradedCompletion (HorizontalAlgebra.gradedPart k m)}
    (hZ : IsUniversalVassiliev Z) {V : Type*} [AddCommGroup V] [Module k V] (n : ℕ)
    (w : GradedCompletion (HorizontalAlgebra.gradedPart k m) →ₗ[k] V)
    (hw : ∀ y, (∀ d ≤ n, component (HorizontalAlgebra.gradedPart k m) d y = 0) → w y = 0)
    (v : BraidGroup m → V) (hv : ∀ β : ↥(PureBraidGroup m), v β = w (Z β)) :
    IsVassilievOn 1 n v := by
  intro s hs hn
  obtain ⟨x, hx, hlow, -⟩ := hZ s hs
  rw [← lin_desingularize k m v s, ← hx, ← lin_comp_mapDomain k Subtype.val v, lin_apply,
    show (fun p : ↥(PureBraidGroup m) => v p) = w ∘ Z from funext hv,
    ← Finsupp.apply_linearCombination]
  exact hw _ fun d hd => hlow d (by omega)

/-- Every Vassiliev invariant of pure braids factors through a universal one: an invariant `v`
of order at most `n`, with values in a module over the ring of coefficients, is `w ∘ Z` on pure
braids for a linear map `w` that vanishes on the series without terms of degree at most `n`. -/
theorem exists_linearMap_of_isVassilievOn
    {Z : ↥(PureBraidGroup m) → GradedCompletion (HorizontalAlgebra.gradedPart k m)}
    (hZ : IsUniversalVassiliev Z) {V : Type*} [AddCommGroup V] [Module k V] (n : ℕ)
    (v : BraidGroup m → V) (hv : IsVassilievOn 1 n v) :
    ∃ w : GradedCompletion (HorizontalAlgebra.gradedPart k m) →ₗ[k] V,
      (∀ y, (∀ d ≤ n, component (HorizontalAlgebra.gradedPart k m) d y = 0) → w y = 0) ∧
        ∀ β : ↥(PureBraidGroup m), v β = w (Z β) := by
  obtain ⟨w, hw, hvw⟩ := hZ.exists_linearMap_of_isVassilievOn hv
  exact ⟨w, fun y hy => hw y (mem_degreeGE.2 fun d hd => hy d (Nat.lt_succ_iff.mp hd)), hvw⟩

/-- A universal Vassiliev invariant with coefficients in a ring of characteristic zero is
injective: it tells any two pure braids apart. -/
theorem injective_of_isUniversalVassiliev [CharZero k]
    {Z : ↥(PureBraidGroup m) → GradedCompletion (HorizontalAlgebra.gradedPart k m)}
    (hZ : IsUniversalVassiliev Z) : Function.Injective Z :=
  hZ.injective

/-- Vassiliev invariants distinguish pure braids: for a universal Vassiliev invariant `Z` with
coefficients in a ring of characteristic zero and two distinct pure braids, the term of some
degree `n` of `Z`, a Vassiliev invariant of order at most `n` of pure braids with values in the
chord diagrams, takes different values on the two braids. -/
theorem exists_isVassilievOn_ne_of_isUniversalVassiliev [CharZero k]
    {Z : ↥(PureBraidGroup m) → GradedCompletion (HorizontalAlgebra.gradedPart k m)}
    (hZ : IsUniversalVassiliev Z) {β γ : ↥(PureBraidGroup m)} (h : β ≠ γ) :
    ∃ (n : ℕ) (v : BraidGroup m → HorizontalAlgebra k m), IsVassilievOn 1 n v ∧
      (∀ δ : ↥(PureBraidGroup m),
        v δ = component (HorizontalAlgebra.gradedPart k m) n (Z δ)) ∧
      v β ≠ v γ := by
  classical
  have hne : Z β ≠ Z γ := fun h' => h (hZ.injective h')
  obtain ⟨n, hn⟩ : ∃ n, component (HorizontalAlgebra.gradedPart k m) n (Z β) ≠
      component (HorizontalAlgebra.gradedPart k m) n (Z γ) := by
    by_contra hall
    exact hne (GradedCompletion.ext fun d => not_not.1 fun hd => hall ⟨d, hd⟩)
  let v : BraidGroup m → HorizontalAlgebra k m := fun b =>
    if hb : b ∈ PureBraidGroup m then
      component (HorizontalAlgebra.gradedPart k m) n (Z ⟨b, hb⟩)
    else 0
  have hv : ∀ δ : ↥(PureBraidGroup m),
      v δ = component (HorizontalAlgebra.gradedPart k m) n (Z δ) := fun δ => dif_pos δ.2
  refine ⟨n, v, isVassilievOn_of_isUniversalVassiliev hZ n
    (component (HorizontalAlgebra.gradedPart k m) n) (fun y hy => hy n le_rfl) v hv, hv, ?_⟩
  rw [hv, hv]
  exact hn

/-- A universal Vassiliev invariant need not be multiplicative: on three or more strands the
Magnus expansion, which is a universal Vassiliev invariant, is not a homomorphism, combing not
being multiplicative. -/
theorem isUniversalVassiliev_magnus_not_multiplicative (k : Type*) [CommRing k] [Nontrivial k]
    (m : ℕ) (hm : 3 ≤ m) :
    IsUniversalVassiliev (magnus k m) ∧
      ∃ β γ : ↥(PureBraidGroup m), magnus k m (β * γ) ≠ magnus k m β * magnus k m γ :=
  ⟨isUniversalVassiliev_magnus k m, exists_magnus_mul_ne k m hm⟩

/-- Non-example: over a nonzero ring the zero map is not a universal Vassiliev invariant, since
the term of degree `0` of the value on a braid has to be the empty diagram. -/
theorem not_isUniversalVassiliev_zero [Nontrivial k] :
    ¬ IsUniversalVassiliev
      (fun _ : ↥(PureBraidGroup m) => (0 : GradedCompletion (HorizontalAlgebra.gradedPart k m))) := by
  intro h
  have h1 := component_zero_eq_one h 1
  rw [map_zero] at h1
  have h2 := congrArg (HorizontalAlgebra.liftCommute (k := k) (fun _ : Chord m => (0 : k))
    fun _ _ => Commute.all _ _) h1
  rw [map_zero, map_one] at h2
  exact zero_ne_one h2

/-- Non-example: over a nonzero ring the constant map `1` on the pure braids on two strands is
not a universal Vassiliev invariant: its linear extension has no term of degree `1`, while the
singular braid `τ₀ σ₀`, with trivial permutation and one double point, has the chord diagram
with one chord. -/
theorem not_isUniversalVassiliev_one [Nontrivial k] :
    ¬ IsUniversalVassiliev
      (fun _ : ↥(PureBraidGroup 2) => (1 : GradedCompletion (HorizontalAlgebra.gradedPart k 2))) := by
  intro h
  have hs : SingularBraidMonoid.toPerm 2 (τ 0 * ofBraid 2 (σ 0)) = 1 := by
    rw [map_mul, toPerm_ofBraid, toPerm_τ, ← map_mul, ← pow_two]
    exact PureBraidGroup.mem_iff.1 (PureBraidGroup.σ_sq_mem 0)
  obtain ⟨x, -, -, h1⟩ := h _ hs
  have hz : ∀ f : ↥(PureBraidGroup 2) →₀ k,
      component (HorizontalAlgebra.gradedPart k 2) 1 (Finsupp.linearCombination k
        (fun _ : ↥(PureBraidGroup 2) => (1 : GradedCompletion (HorizontalAlgebra.gradedPart k 2)))
        f) = 0 := by
    intro f
    induction f using Finsupp.induction_linear with
    | zero => rw [map_zero, map_zero]
    | add f g hf hg => rw [map_add, map_add, hf, hg, add_zero]
    | single a b =>
      rw [Finsupp.linearCombination_single, map_smul, component_one, if_neg one_ne_zero,
        smul_zero]
  rw [doublePoints_mul, doublePoints_τ, doublePoints_ofBraid, hz, chordDiagram_mul_ofBraid,
    chordDiagram_τ] at h1
  exact HorizontalAlgebra.ι_ne_zero _ h1.symm

end Braid.UniversalVassilievSanity
