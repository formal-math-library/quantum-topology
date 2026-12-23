import Canon.Geometry.Manifold.Bordism.PinStructure
import Canon.AlgebraicTopology.TQFT.SymmetryType.Stable
import Canon.AlgebraicTopology.TQFT.SymmetryType.Pin.Sanity
import Canon.LinearAlgebra.CliffordAlgebra.Lorentz
import Mathlib.Geometry.Manifold.Riemannian.Basic

open CliffordAlgebra Bundle MulOpposite CategoryTheory

noncomputable section

universe u

namespace CliffordAlgebra

/-- The form `ε ∑ xᵢ²` of `Cliff^±_n`. -/
abbrev signForm (n : ℕ) (ε : ℝ) : QuadraticForm ℝ (Fin n → ℝ) :=
  QuadraticMap.weightedSumSquares ℝ fun _ : Fin n => ε

/-- The unit vector `eᵢ ∈ Pin^±_n` (`eᵢ² = ε`). -/
def unitVector (n : ℕ) (ε : ℝ) (hε : ε = 1 ∨ ε = -1) (i : Fin n) :
    pinGroupOfUnitVectors (signForm n ε) :=
  have hQ : signForm n ε (Pi.single i 1) = ε := by
    simp [QuadraticMap.weightedSumSquares_apply, Pi.single_apply]
  have h1 : ι (signForm n ε) (Pi.single i 1) * ι (signForm n ε) (ε • Pi.single i 1) = 1 := by
    rw [map_smul, mul_smul_comm, ι_sq_scalar, hQ, Algebra.smul_def, ← map_mul]
    rcases hε with rfl | rfl <;> norm_num
  have h2 : ι (signForm n ε) (ε • Pi.single i 1) * ι (signForm n ε) (Pi.single i 1) = 1 := by
    rw [map_smul, smul_mul_assoc, ι_sq_scalar, hQ, Algebra.smul_def, ← map_mul]
    rcases hε with rfl | rfl <;> norm_num
  ⟨⟨ι _ (Pi.single i 1), ι _ (ε • Pi.single i 1), h1, h2⟩,
    Subgroup.subset_closure (Or.inr ⟨Pi.single i 1, rfl, by rw [hQ]; exact hε⟩)⟩

/-- The unit vector `eᵢ` acts on `ℝⁿ` by the reflection in `eᵢ^⊥`: the `(i, i)` entry of its
image in `Oₙ` is `-1`. Catches the untwisted adjoint action `v ↦ x v x⁻¹` (which sends `eᵢ` to
`-r_{eᵢ}`, entry `+1`) and a trivial cover.
Catalogue: qt-def-pin-structure. -/
theorem pinCover_unitVector (n : ℕ) (ε : ℝ) (hε : ε = 1 ∨ ε = -1) (i : Fin n) :
    (pinCover n ε hε (unitVector n ε hε i) : Matrix (Fin n) (Fin n) ℝ) i i = -1 := by
  let _ : Invertible (2 : ℝ) := invertibleOfNonzero two_ne_zero
  change (ExteriorAlgebra.ιInv (R := ℝ) (M := Fin n → ℝ) (equivExterior _
    (involute (ι (signForm n ε) (Pi.single i 1)) * ι _ (Pi.single i 1) *
      (((unitVector n ε hε i : (CliffordAlgebra (signForm n ε))ˣ)⁻¹ :
        (CliffordAlgebra (signForm n ε))ˣ) : (CliffordAlgebra (signForm n ε)))))) i = -1
  have hu : ((unitVector n ε hε i : (CliffordAlgebra (signForm n ε))ˣ) : CliffordAlgebra _) =
      ι (signForm n ε) (Pi.single i 1) := rfl
  rw [involute_ι, ← hu, neg_mul, neg_mul, Units.mul_inv_cancel_right, hu, map_neg, map_neg]
  change -(ExteriorAlgebra.ιInv (R := ℝ) (M := Fin n → ℝ)
    (changeForm changeForm.associated_neg_proof (ι (signForm n ε) (Pi.single i 1)))) i = -1
  rw [changeForm_ι, ExteriorAlgebra.ι_leftInverse, Pi.single_eq_same]

/-- The central `-1 ∈ Pin^±_n` lies in the kernel of `Pin^±_n → Oₙ` (so `Pin^±_n → Oₙ` is a double
cover, `P/{±1} = ρ(P)`). Catches an action that is not by conjugation (e.g. left multiplication).
Catalogue: qt-def-pin-structure. -/
theorem pinCover_pinNegOne (n : ℕ) (ε : ℝ) (hε : ε = 1 ∨ ε = -1) :
    pinCover n ε hε (pinNegOne (signForm n ε)) = 1 := by
  let _ : Invertible (2 : ℝ) := invertibleOfNonzero two_ne_zero
  refine Subtype.ext (Matrix.ext fun i j => ?_)
  change (ExteriorAlgebra.ιInv (R := ℝ) (M := Fin n → ℝ) (equivExterior _
    (involute (-1 : CliffordAlgebra (signForm n ε)) * ι _ (Pi.single j 1) * -1))) i = _
  rw [map_neg, map_one, neg_mul, one_mul, mul_neg, mul_one, neg_neg]
  change ExteriorAlgebra.ιInv (R := ℝ) (M := Fin n → ℝ)
    (changeForm changeForm.associated_neg_proof (ι _ (Pi.single j 1))) i = _
  rw [changeForm_ι, ExteriorAlgebra.ι_leftInverse, Pi.single_apply, OneMemClass.coe_one,
    Matrix.one_apply]

/-- Agreement: for `ε = +1` the cover is the library's `pinPlusCover` (`Pin⁺ₙ → Oₙ` of
`Canon.AlgebraicTopology.TQFT.SymmetryType.Stable`). Catches a sign or normalisation change.
Catalogue: qt-def-pin-structure. -/
theorem pinCover_one_eq_pinPlusCover (n : ℕ) (x : pinPlus n) :
    (pinCover n 1 (Or.inl rfl) x : Matrix (Fin n) (Fin n) ℝ) = pinPlusCover n x :=
  rfl

/-- `-1 ≠ 1` in `Pin^±_n`. Catches `pinNegOne` taken to be the identity.
Catalogue: qt-con-action-of-a-double-cover-on-the-set-of-pin-structures. -/
theorem pinNegOne_ne_one (n : ℕ) (ε : ℝ) : pinNegOne (signForm n ε) ≠ 1 := by
  let _ : Invertible (2 : ℝ) := invertibleOfNonzero two_ne_zero
  intro h
  have h' : (-1 : CliffordAlgebra (signForm n ε)) = 1 :=
    congrArg (fun x : pinGroupOfUnitVectors (signForm n ε) =>
      ((x : (CliffordAlgebra (signForm n ε))ˣ) : CliffordAlgebra (signForm n ε))) h
  have h2 : algebraMap ℝ (CliffordAlgebra (signForm n ε)) 2 = 0 := by
    rw [map_ofNat, ← one_add_one_eq_two]; nth_rewrite 1 [← h']; exact neg_add_cancel 1
  have h3 := congrArg (algebraMap ℝ (CliffordAlgebra (signForm n ε)) ⅟2 * ·) h2
  simp only [← map_mul, invOf_mul_self, map_one, mul_zero] at h3
  exact one_ne_zero h3

/-- `α̂` negates the odd elements: `α̂(eᵢ) = -eᵢ`. Catches `α̂ = id` (no `w₁`-twist at all).
Catalogue: qt-con-alternative-description-of-the-w1-transform-via-the-automorp. -/
theorem pinInvolute_unitVector (n : ℕ) (ε : ℝ) (hε : ε = 1 ∨ ε = -1) (i : Fin n) :
    pinInvolute (signForm n ε) (unitVector n ε hε i) =
      pinNegOne (signForm n ε) * unitVector n ε hε i :=
  Subtype.ext (Units.ext (show involute (ι (signForm n ε) (Pi.single i 1)) =
    -1 * ι (signForm n ε) (Pi.single i 1) by rw [involute_ι, neg_one_mul]))

/-- `α̂` covers the identity of `Oₙ`: `ρ ∘ α̂ = ρ` (the hypothesis of `HnStructure.twist`).
Catches an `α̂` that changes the image in `Oₙ` (e.g. multiplication by `-1` on even elements
composed with a reflection).
Catalogue: qt-con-alternative-description-of-the-w1-transform-via-the-automorp. -/
theorem pinCover_pinInvolute (n : ℕ) (ε : ℝ) (hε : ε = 1 ∨ ε = -1)
    (g : pinGroupOfUnitVectors (signForm n ε)) :
    pinCover n ε hε (pinInvolute (signForm n ε) g) = pinCover n ε hε g := by
  have hs : involute ((g : (CliffordAlgebra (signForm n ε))ˣ) : (CliffordAlgebra (signForm n ε))) =
        ((g : (CliffordAlgebra (signForm n ε))ˣ) : (CliffordAlgebra (signForm n ε))) ∨
      involute ((g : (CliffordAlgebra (signForm n ε))ˣ) : (CliffordAlgebra (signForm n ε))) =
        -((g : (CliffordAlgebra (signForm n ε))ˣ) : (CliffordAlgebra (signForm n ε))) :=
    (Subgroup.closure_le (signedUnits (signForm n ε))).mpr (by
      rintro u (rfl | ⟨v, hv, -⟩)
      · exact Or.inl (by rw [Units.val_neg, Units.val_one, map_neg, map_one])
      · exact Or.inr (by rw [hv, involute_ι])) g.2
  rcases hs with h | h
  · exact congrArg _ (Subtype.ext (Units.ext h))
  · rw [show pinInvolute (signForm n ε) g = pinNegOne _ * g from Subtype.ext (Units.ext
      (show involute ((g : (CliffordAlgebra (signForm n ε))ˣ) : (CliffordAlgebra (signForm n ε))) =
          -1 * ((g : (CliffordAlgebra (signForm n ε))ˣ) : (CliffordAlgebra (signForm n ε))) by
        rw [h, neg_one_mul])), map_mul, pinCover_pinNegOne, one_mul]

/-- Agreement with `Pin⁺ₙ` (qt-def-pin-group, `Lorentz.pinPlusGroup`) for
`n ≥ 1`: the group generated by `-1` and the vectors with `Q v = ±1` in `Cliff⁺ₙ` is the group
generated by the unit vectors (`v² = +1`), since `-1 = eᵢ·(-eᵢ)`. At `n = 0` they differ (`{±1}`
here, trivial there). Catches a carrier with other generators (e.g. `Q v = -1` vectors only).
Catalogue: qt-def-pin-structure. -/
theorem pinGroupOfUnitVectors_pos_eq_pinPlusGroup (n : ℕ) (hn : 1 ≤ n) :
    pinGroupOfUnitVectors (signForm n 1) = Lorentz.pinPlusGroup n := by
  let i : Fin n := ⟨0, hn⟩
  let u : (CliffordAlgebra (signForm n 1))ˣ := unitVector n 1 (Or.inl rfl) i
  have hu : (u : CliffordAlgebra (signForm n 1)) = ι _ (Pi.single i 1) := rfl
  have hQ : signForm n 1 (Pi.single i 1) = 1 := by
    simp [QuadraticMap.weightedSumSquares_apply, Pi.single_apply]
  have hmem : u ∈ Lorentz.pinPlusGroup n := Subgroup.subset_closure ⟨_, hQ, hu⟩
  have hneg : -u ∈ Lorentz.pinPlusGroup n := Subgroup.subset_closure
    ⟨-Pi.single i 1, by rw [QuadraticMap.map_neg, hQ], by rw [Units.val_neg, hu, map_neg]⟩
  have huu : u * u = 1 :=
    Units.ext (by rw [Units.val_mul, hu, ι_sq_scalar, hQ, map_one, Units.val_one])
  refine le_antisymm ((Subgroup.closure_le _).mpr ?_) ((Subgroup.closure_le _).mpr ?_)
  · rintro x (rfl | ⟨v, hv, h | h⟩)
    · have h1 : u * -u = -1 := by rw [mul_neg, huu]
      exact h1 ▸ mul_mem hmem hneg
    · exact Subgroup.subset_closure ⟨v, h, hv⟩
    · have h0 : 0 ≤ signForm n 1 v := by
        rw [QuadraticMap.weightedSumSquares_apply]
        exact Finset.sum_nonneg fun j _ => by rw [one_smul]; exact mul_self_nonneg _
      rw [h] at h0; norm_num at h0
  · rintro x ⟨v, hv, hx⟩
    exact Subgroup.subset_closure (Or.inr ⟨v, hx, Or.inl hv⟩)

/-- Agreement with `Pin⁻ₙ` (qt-def-pin-group, `Lorentz.pinMinusGroup`) for
`n ≥ 1`: in `Cliff⁻ₙ` the group generated by `-1` and the vectors with `Q v = ±1` is the group
generated by the unit vectors (`v² = -1`), since `-1 = eᵢ²`. At `n = 0` they differ.
Catches a sign change of the form (`Pin⁻` built on `+∑ xᵢ²`).
Catalogue: qt-def-pin-structure. -/
theorem pinGroupOfUnitVectors_neg_eq_pinMinusGroup (n : ℕ) (hn : 1 ≤ n) :
    pinGroupOfUnitVectors (signForm n (-1)) = Lorentz.pinMinusGroup n := by
  let i : Fin n := ⟨0, hn⟩
  let u : (CliffordAlgebra (signForm n (-1)))ˣ := unitVector n (-1) (Or.inr rfl) i
  have hu : (u : CliffordAlgebra (signForm n (-1))) = ι _ (Pi.single i 1) := rfl
  have hQ : signForm n (-1) (Pi.single i 1) = -1 := by
    simp [QuadraticMap.weightedSumSquares_apply, Pi.single_apply]
  have hmem : u ∈ Lorentz.pinMinusGroup n := Subgroup.subset_closure ⟨_, hQ, hu⟩
  have huu : u * u = -1 := Units.ext (by
    rw [Units.val_mul, hu, ι_sq_scalar, hQ, map_neg, map_one, Units.val_neg, Units.val_one])
  refine le_antisymm ((Subgroup.closure_le _).mpr ?_) ((Subgroup.closure_le _).mpr ?_)
  · rintro x (rfl | ⟨v, hv, h | h⟩)
    · exact huu ▸ mul_mem hmem hmem
    · have h0 : signForm n (-1) v ≤ 0 := by
        rw [QuadraticMap.weightedSumSquares_apply]
        exact Finset.sum_nonpos fun j _ => by
          rw [smul_eq_mul, neg_one_mul, neg_nonpos]; exact mul_self_nonneg _
      rw [h] at h0; norm_num at h0
    · exact Subgroup.subset_closure ⟨v, h, hv⟩
  · rintro x ⟨v, hv, hx⟩
    exact Subgroup.subset_closure (Or.inr ⟨v, hx, Or.inr hv⟩)

/-- Agreement: `α̂ = pinInvolute` is the library's `pinHatAutomorphism` (3.33)-(3.34) of
`Canon.AlgebraicTopology.TQFT.SymmetryType.Pin` as a group automorphism. Catches an `α̂` that
drifts from the pin-hat automorphism (e.g. the identity).
Catalogue: qt-con-alternative-description-of-the-w1-transform-via-the-automorp. -/
theorem pinInvolute_toMulEquiv {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (Q : QuadraticForm ℝ V) :
    (pinInvolute Q : pinGroupOfUnitVectors Q ≃* pinGroupOfUnitVectors Q) = pinHatAutomorphism Q :=
  MulEquiv.ext fun _ => rfl

end CliffordAlgebra

namespace PrincipalBundle

/-- A principal bundle's action is free. -/
theorem op_smul_ne_self {G : Type*} [Group G] [TopologicalSpace G] {B : Type*}
    [TopologicalSpace B] (P : PrincipalBundle.{u} G B) (p : P.E) {g : G} (hg : g ≠ 1) :
    op g • p ≠ p := by
  obtain ⟨e, hb, he⟩ := P.exists_trivialization (P.proj p)
  intro h
  have h' := he p (e.mem_source.2 hb) g
  rw [h] at h'
  exact hg (by simpa using h')

/-- The projection of a principal bundle is continuous. -/
theorem continuous_proj {G : Type*} [Group G] [TopologicalSpace G] {B : Type*}
    [TopologicalSpace B] (P : PrincipalBundle.{u} G B) : Continuous P.proj :=
  continuous_iff_continuousAt.2 fun p => by
    obtain ⟨e, hb, -⟩ := P.exists_trivialization (P.proj p)
    exact e.continuousAt_proj (e.mem_source.2 hb)

end PrincipalBundle

/-- The trivial double cover `X × Bool → X` is a covering map. -/
theorem isCoveringMap_fst_bool {X : Type*} [TopologicalSpace X] :
    IsCoveringMap (Prod.fst : X × Bool → X) :=
  IsFiberBundle.isCoveringMap (F := Bool) fun _ => ⟨
    { toOpenPartialHomeomorph := (Homeomorph.refl (X × Bool)).toOpenPartialHomeomorph
      baseSet := Set.univ
      open_baseSet := isOpen_univ
      source_eq := by simp
      target_eq := Set.univ_prod_univ.symm
      proj_toFun := fun _ _ => rfl }, Set.mem_univ _⟩

variable {n : ℕ} {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H} {X : Type*} [TopologicalSpace X]
  [ChartedSpace H X]

namespace OrientationDoubleCover

/-- Every fibre of `X̂ → X` has exactly two points (the two orientations of `T_x X`), in every
dimension including `0`. Catches a carrier that forgets the orientation (`X̂ = X`) or records an
orientation of `X` rather than of the tangent space.
Catalogue: qt-def-orientation-double-cover-2. -/
theorem card_fiber (x : X) : Nat.card {q : OrientationDoubleCover I X // q.proj = x} = 2 := by
  have : FiniteDimensional ℝ (TangentSpace I x) :=
    inferInstanceAs (FiniteDimensional ℝ (EuclideanSpace ℝ (Fin n)))
  have hn : Module.finrank ℝ (TangentSpace I x) = n := finrank_euclideanSpace_fin
  let e : {q : OrientationDoubleCover I X // q.proj = x} ≃
      Orientation ℝ (TangentSpace I x) (Fin n) :=
    { toFun := fun q => q.2 ▸ q.1.orientation
      invFun := fun o => ⟨⟨x, o⟩, rfl⟩
      left_inv := by rintro ⟨⟨y, o⟩, rfl⟩; rfl
      right_inv := fun o => rfl }
  rw [Nat.card_congr e, Nat.card_eq_two_iff]
  let o₀ : Orientation ℝ (TangentSpace I x) (Fin n) :=
    (Module.finBasisOfFinrankEq ℝ (TangentSpace I x) hn).orientation
  refine ⟨o₀, -o₀, Module.Ray.ne_neg_self o₀, Set.eq_univ_of_forall fun o => ?_⟩
  rcases o.eq_or_eq_neg o₀ (by rw [Fintype.card_fin, hn]) with h | h <;> simp [h]

/-- Reversing the orientation is a deck involution without fixed points. Catches a cover whose
deck transformation is trivial.
Catalogue: qt-def-orientation-double-cover-2. -/
theorem reverse_ne (q : OrientationDoubleCover I X) :
    (⟨q.proj, -q.orientation⟩ : OrientationDoubleCover I X) ≠ q := by
  obtain ⟨x, o⟩ := q
  intro h
  exact Module.Ray.ne_neg_self o (OrientationDoubleCover.mk.inj h).2.symm

variable [RiemannianBundle (fun x : X ↦ TangentSpace I x)] [IsManifold I 1 X]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) (fun x : X ↦ TangentSpace I x)]

/-- The projection `X̂ → X` is continuous for the quotient topology from `BO(X)`. Catches the
indiscrete topology (and any topology not coming from the frame bundle that is too coarse).
Catalogue: qt-def-orientation-double-cover-2. -/
theorem continuous_proj :
    Continuous (OrientationDoubleCover.proj : OrientationDoubleCover I X → X) :=
  continuous_coinduced_dom.2 (continuous_fst.comp (continuous_induced_dom
    (f := fun b : OrthonormalFrameBundle I X ↦
      (b.proj, fun i ↦ (⟨b.proj, b.frame i⟩ : TangentBundle I X)))))

end OrientationDoubleCover

variable [RiemannianBundle (fun x : X ↦ TangentSpace I x)] [IsManifold I 1 X]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) (fun x : X ↦ TangentSpace I x)]
  {ε : ℝ} {hε : ε = 1 ∨ ε = -1}

namespace PinStructure

/-- The frames `θ(b) = [p, k]` transform under `Pin^±_n` through the double cover:
`[p, k] = [p·g, ρ(g)⁻¹ k]` with `ρ = pinCover`. Catches a pin structure taken along another
homomorphism to `Oₙ` (the trivial one, or an `Oₙ`-structure).
Catalogue: qt-def-pin-structure. -/
theorem θ_eq_mk_smul (ξ : PinStructure I X ε hε) (b : OrthonormalFrameBundle I X)
    (p : ξ.bundle.E) (k : Matrix.orthogonalGroup (Fin n) ℝ)
    (g : pinGroupOfUnitVectors (signForm n ε))
    (h : ξ.θ b = PrincipalBundle.extendGroup.mk _ (p, k)) :
    ξ.θ b =
      PrincipalBundle.extendGroup.mk (pinCover n ε hε) (op g • p, (pinCover n ε hε g)⁻¹ * k) :=
  h.trans (Quot.sound ⟨g⁻¹, Prod.ext (congrArg (fun x => op x • p) (inv_inv g).symm)
    (by simp [map_inv])⟩)

/-- `θ : BO(X) ≅ P/{±1}`: the points `p` and `p·(-1)` of `P` give the same frame. Catches a
structure group in which `-1` acts nontrivially on frames (a cover that is not `Pin → O`).
Catalogue: qt-def-pin-structure. -/
theorem θ_eq_mk_negOne (ξ : PinStructure I X ε hε) (b : OrthonormalFrameBundle I X)
    (p : ξ.bundle.E) (k : Matrix.orthogonalGroup (Fin n) ℝ)
    (h : ξ.θ b = PrincipalBundle.extendGroup.mk _ (p, k)) :
    ξ.θ b = PrincipalBundle.extendGroup.mk _ (op (pinNegOne (signForm n ε)) • p, k) := by
  rw [θ_eq_mk_smul ξ b p k (pinNegOne _) h, pinCover_pinNegOne, inv_one, one_mul]

/-- Inhabitation: the trivial double cover `X × Bool → X` (deck involution `b ↦ !b`) acts
trivially, through `Φ((x, b), p) = p` for `b = true` and `p·(-1)` for `b = false`. Catches a
`DoubleCoverTwist` that is empty for every double cover (a degenerate definition).
Catalogue: qt-con-action-of-a-double-cover-on-the-set-of-pin-structures. -/
theorem DoubleCoverTwist.nonempty_trivial (ξ : PinStructure I X ε hε) :
    Nonempty (DoubleCoverTwist (fun p : X × Bool ↦ p.1) (fun p ↦ (p.1, !p.2)) ξ ξ) := by
  let m : pinGroupOfUnitVectors (signForm n ε) := pinNegOne (signForm n ε)
  let c : Bool → (pinGroupOfUnitVectors (signForm n ε))ᵐᵒᵖ := fun b ↦ op (cond b 1 m)
  have hm : ∀ p : ξ.bundle.E, op m • op m • p = p := fun p => by
    rw [smul_smul, ← op_mul, show m * m = 1 from Subtype.ext (Units.ext (by
      change (-1 : CliffordAlgebra (signForm n ε)) * -1 = 1; rw [neg_one_mul, neg_neg])),
      op_one, one_smul]
  have hcomm : ∀ g : pinGroupOfUnitVectors (signForm n ε), m * g = g * m := fun g =>
    Subtype.ext (Units.ext (by
      change -1 * ((g : (CliffordAlgebra (signForm n ε))ˣ) : CliffordAlgebra (signForm n ε)) =
        ((g : (CliffordAlgebra (signForm n ε))ˣ) : CliffordAlgebra (signForm n ε)) * -1
      rw [mul_neg_one, neg_one_mul]))
  have hsec : Continuous fun p : ξ.bundle.E =>
      (⟨((ξ.bundle.proj p, true), p), rfl⟩ :
        {a : (X × Bool) × ξ.bundle.E // a.1.1 = ξ.bundle.proj a.2}) :=
    Continuous.subtype_mk (((PrincipalBundle.continuous_proj ξ.bundle).prodMk
      continuous_const).prodMk continuous_id) _
  refine ⟨{ isCoveringMap_q := isCoveringMap_fst_bool
            q_τ := fun _ ↦ rfl
            involutive_τ := fun a ↦ by simp
            τ_ne := fun a h ↦ by simpa using congrArg Prod.snd h
            Φ := fun a ↦ c a.1.1.2 • a.1.2
            isQuotientMap_Φ := Topology.IsQuotientMap.of_inverse hsec
              (((continuous_of_discreteTopology (f := c)).comp (continuous_snd.comp
                (continuous_fst.comp continuous_subtype_val))).smul
                (continuous_snd.comp continuous_subtype_val))
              fun p => by simp [c]
            Φ_eq_iff := ?_
            proj_Φ := fun a ↦ (ξ.bundle.proj_smul _ _).trans a.2.symm
            Φ_smul := ?_
            θ_Φ := ?_ }⟩
  · rintro ⟨⟨⟨x, b⟩, p⟩, hp⟩ ⟨⟨⟨y, b'⟩, p'⟩, hp'⟩
    simp only at hp hp'
    subst hp hp'
    constructor
    · intro h
      cases b <;> cases b' <;> simp only [c, cond_true, cond_false, op_one, one_smul] at h
      · obtain rfl := smul_left_cancel _ h
        exact Or.inl rfl
      · subst h
        exact Or.inr (by dsimp only; rw [ξ.bundle.proj_smul]; rfl)
      · obtain rfl : p' = op m • p := by rw [h, hm]
        exact Or.inr (by dsimp only; rw [ξ.bundle.proj_smul]; rfl)
      · subst h
        exact Or.inl rfl
    · rintro (h | h) <;> simp only [Prod.mk.injEq] at h <;> obtain ⟨⟨-, rfl⟩, rfl⟩ := h
      · rfl
      · cases b
        · change op m • p = op 1 • op m • p
          rw [op_one, one_smul]
        · change op 1 • p = op m • op m • p
          rw [hm, op_one, one_smul]
  · rintro ⟨⟨⟨x, b⟩, p⟩, hp⟩ g
    cases b
    · change op m • op g • p = op g • op m • p
      rw [smul_smul, smul_smul, ← op_mul, ← op_mul, hcomm]
    · change op 1 • op g • p = op g • op 1 • p
      rw [op_one, one_smul, one_smul]
  · rintro f ⟨⟨⟨x, b⟩, p⟩, hp⟩ k h
    cases b
    · exact θ_eq_mk_negOne ξ f p k h
    · exact h.trans (congrArg (fun p => PrincipalBundle.extendGroup.mk _ (p, k))
        (one_smul _ p).symm)

/-- Exclusion: the identity `X → X` with `τ = id` (no deck involution) admits no twist: `Φ_eq_iff`
would identify `(x, p)` with `(x, p·(-1))`, so `Φ(x, p)·(-1) = Φ(x, p)`, against the freeness of
`P'`. Catches a `Φ_eq_iff` or `Φ_smul` that does not carry `-1 ∈ Pin^±_n`.
Catalogue: qt-con-action-of-a-double-cover-on-the-set-of-pin-structures. -/
theorem DoubleCoverTwist.isEmpty_id (ξ ξ' : PinStructure I X ε hε) [Nonempty ξ.bundle.E] :
    IsEmpty (DoubleCoverTwist (id : X → X) id ξ ξ') := by
  refine ⟨fun d => ?_⟩
  obtain ⟨p⟩ := ‹Nonempty ξ.bundle.E›
  let a : {a : X × ξ.bundle.E // id a.1 = ξ.bundle.proj a.2} := ⟨(ξ.bundle.proj p, p), rfl⟩
  have h1 := (d.Φ_eq_iff a ⟨(ξ.bundle.proj p, op (pinNegOne _) • p),
    (ξ.bundle.proj_smul _ _).symm⟩).2 (Or.inr rfl)
  exact PrincipalBundle.op_smul_ne_self ξ'.bundle (d.Φ a) (pinNegOne_ne_one n ε)
    (h1.trans (d.Φ_smul a _)).symm

/-- The action of a double cover identifies `(q, p)` with `(τ q, p·(-1))`. Catches the quotient by
the deck involution alone (without `-1 ∈ Pin^±_n`), which is `P` again, not the twisted bundle.
Catalogue: qt-con-action-of-a-double-cover-on-the-set-of-pin-structures. -/
theorem DoubleCoverTwist.Φ_deck {Q : Type*} [TopologicalSpace Q] {q : Q → X} {τ : Q → Q}
    (hτ : ∀ x, q (τ x) = q x) {ξ ξ' : PinStructure I X ε hε} (d : DoubleCoverTwist q τ ξ ξ')
    (a : {a : Q × ξ.bundle.E // q a.1 = ξ.bundle.proj a.2}) :
    d.Φ ⟨(τ a.1.1, op (pinNegOne (signForm n ε)) • a.1.2),
      (hτ _).trans (a.2.trans (ξ.bundle.proj_smul _ _).symm)⟩ = d.Φ a :=
  ((d.Φ_eq_iff _ _).2 (Or.inr rfl)).symm

/-- Non-instance: over the same point `q` of a double cover without fixed points, `p` and
`p·(-1)` stay distinct in the twisted bundle. Catches the quotient by all of `{±1} ⊂ Pin^±_n`
acting on `P` alone (which collapses `P` to `P/{±1}`).
Catalogue: qt-con-action-of-a-double-cover-on-the-set-of-pin-structures. -/
theorem DoubleCoverTwist.Φ_negOne_ne {Q : Type*} [TopologicalSpace Q] {q : Q → X} {τ : Q → Q}
    (hτ : ∀ x, τ x ≠ x) {ξ ξ' : PinStructure I X ε hε} (d : DoubleCoverTwist q τ ξ ξ')
    (a : {a : Q × ξ.bundle.E // q a.1 = ξ.bundle.proj a.2}) :
    d.Φ ⟨(a.1.1, op (pinNegOne (signForm n ε)) • a.1.2),
      a.2.trans (ξ.bundle.proj_smul _ _).symm⟩ ≠ d.Φ a := by
  intro h
  rcases (d.Φ_eq_iff _ _).1 h.symm with h' | h'
  · exact PrincipalBundle.op_smul_ne_self ξ.bundle a.1.2 (pinNegOne_ne_one n ε)
      (congrArg Prod.snd h')
  · exact hτ a.1.1 (congrArg Prod.fst h').symm

/-- The `w₁`-transform identifies `(x, o, p)` with `(x, -o, p·(-1))`: the orientation double cover
acts through orientation reversal. Catches a deck involution that keeps the orientation.
Catalogue: qt-def-the-w1-involution. -/
theorem W1Transform.Φ_reverse {ξ ξ' : PinStructure I X ε hε} (w : W1Transform ξ ξ')
    (a : {a : OrientationDoubleCover I X × ξ.bundle.E // a.1.proj = ξ.bundle.proj a.2}) :
    w.Φ ⟨(⟨a.1.1.proj, -a.1.1.orientation⟩, op (pinNegOne (signForm n ε)) • a.1.2),
      a.2.trans (ξ.bundle.proj_smul _ _).symm⟩ = w.Φ a :=
  DoubleCoverTwist.Φ_deck (τ := fun q ↦ ⟨q.proj, -q.orientation⟩) (fun _ => rfl) w a

/-- Non-instance: the `w₁`-transform does not identify `p` with `p·(-1)` over a fixed orientation
(it is a new `Pin^±_n`-bundle, not `P/{±1}`). Catches the quotient by `-1` on `P` alone.
Catalogue: qt-def-the-w1-involution. -/
theorem W1Transform.Φ_negOne_ne {ξ ξ' : PinStructure I X ε hε} (w : W1Transform ξ ξ')
    (a : {a : OrientationDoubleCover I X × ξ.bundle.E // a.1.proj = ξ.bundle.proj a.2}) :
    w.Φ ⟨(a.1.1, op (pinNegOne (signForm n ε)) • a.1.2),
      a.2.trans (ξ.bundle.proj_smul _ _).symm⟩ ≠ w.Φ a :=
  DoubleCoverTwist.Φ_negOne_ne OrientationDoubleCover.reverse_ne w a

/-- Remark A.9: on the `w₁`-transform `P^∼ = P^{α̂}` an odd element acts differently from how it
acts on `P` (`p ·∼ eᵢ = p·(-eᵢ) ≠ p·eᵢ`). Catches a twist that returns `(P, θ)` unchanged or twists
by the identity.
Catalogue: qt-con-alternative-description-of-the-w1-transform-via-the-automorp. -/
theorem twist_pinInvolute_smul_ne (ξ : PinStructure I X ε hε) (i : Fin n) (p : ξ.bundle.E) :
    @SMul.smul _ _
      (ξ.twist (pinInvolute _) (pinCover_pinInvolute n ε hε)).bundle.mulAction.toSMul
      (op (unitVector n ε hε i)) p ≠ op (unitVector n ε hε i) • p := by
  intro h
  change op (pinInvolute _ (unitVector n ε hε i)) • p = _ at h
  rw [pinInvolute_unitVector, op_mul, mul_smul] at h
  exact PrincipalBundle.op_smul_ne_self ξ.bundle p (pinNegOne_ne_one n ε) (smul_left_cancel _ h)

/-- The `w₁`-transform is an involution on the action: twisting twice by `α̂` gives back the
action of `P`. Catches a twist by an automorphism that is not an involution.
Catalogue: qt-con-alternative-description-of-the-w1-transform-via-the-automorp. -/
theorem twist_twist_pinInvolute_smul (ξ : PinStructure I X ε hε)
    (g : pinGroupOfUnitVectors (signForm n ε)) (p : ξ.bundle.E) :
    @SMul.smul _ _ ((ξ.twist (pinInvolute _) (pinCover_pinInvolute n ε hε)).twist
      (pinInvolute _) (pinCover_pinInvolute n ε hε)).bundle.mulAction.toSMul (op g) p =
      op g • p := by
  change op (pinInvolute _ (pinInvolute _ g)) • p = _
  rw [show pinInvolute (signForm n ε) (pinInvolute _ g) = g from
    Subtype.ext (Units.ext (involute_involute _))]

/-- The spin flip of a pin manifold moves every point of `P` (`-1` acts freely). Catches the
identity map and a flip by `k₀ = 1`.
Catalogue: qt-def-spin-flip-2-rotation-acting-on-spin-frames. -/
theorem spinFlip_ne_self (ξ : PinStructure I X ε hε) (p : ξ.bundle.E) :
    ξ.spinFlip.1 p ≠ p :=
  PrincipalBundle.op_smul_ne_self ξ.bundle p (pinNegOne_ne_one n ε)

/-- The flip by the distinguished element `-1 ∈ Pin^±_n` is an involution, since `(-1)² = 1`.
Catches a distinguished element of order `4` (e.g. a unit vector `eᵢ` with `eᵢ² = -1` in
`Pin⁻ₙ`, or `-eᵢ`), which gives a flip that is not an involution.
Catalogue: qt-def-spin-flip-2-rotation-acting-on-spin-frames. -/
theorem spinFlip_spinFlip (ξ : PinStructure I X ε hε) (p : ξ.bundle.E) :
    ξ.spinFlip.1 (ξ.spinFlip.1 p) = p := by
  change op (pinNegOne (signForm n ε)) • op (pinNegOne (signForm n ε)) • p = p
  rw [smul_smul, ← op_mul, show pinNegOne (signForm n ε) * pinNegOne _ = 1 from
    Subtype.ext (Units.ext (by
      change (-1 : CliffordAlgebra (signForm n ε)) * -1 = 1; rw [neg_one_mul, neg_neg])),
    op_one, one_smul]

end PinStructure

namespace HnStructure

variable {G : Type*} [Group G] [TopologicalSpace G] {ρ : G →ₜ* Matrix.orthogonalGroup (Fin n) ℝ}

/-- The spin flip covers the identity of `BO(X) ≅ ρ(P)` when `k₀ ∈ ker ρ`: `[p·k₀, k] = [p, k]`.
Catches a flip acting on the left of `O(n)` or by an element outside `K`.
Catalogue: qt-def-spin-flip-2-rotation-acting-on-spin-frames. -/
theorem extendGroup_mk_spinFlip (ξ : HnStructure I X ρ) (k₀ : G) (hk₀ : k₀ ∈ Subgroup.center G)
    (hk : ρ k₀ = 1) (p : ξ.bundle.E) (k : Matrix.orthogonalGroup (Fin n) ℝ) :
    PrincipalBundle.extendGroup.mk ρ ((ξ.spinFlip k₀ hk₀ hk).1 p, k) =
      PrincipalBundle.extendGroup.mk ρ (p, k) :=
  (ξ.spinFlip k₀ hk₀ hk).2.2.2 p k

/-- The spin flip is the action of `k₀` itself: `p ↦ p·k₀`. Catches the identity map (or any other
automorphism of the `Hₙ`-structure) in place of the action of the distinguished element.
Catalogue: qt-def-spin-flip-2-rotation-acting-on-spin-frames. -/
theorem spinFlip_apply (ξ : HnStructure I X ρ) (k₀ : G) (hk₀ : k₀ ∈ Subgroup.center G)
    (hk : ρ k₀ = 1) (p : ξ.bundle.E) : (ξ.spinFlip k₀ hk₀ hk).1 p = op k₀ • p :=
  rfl

end HnStructure

/-- The inclusion `Spinₙ ⊂ Pin⁺ₙ`, a lift of `Spinₙ → SOₙ` along `Pin⁺ₙ → Oₙ`. -/
def SymmetryType.spinInclusion : SymmetryType.SpinLift (pinCover n 1 (Or.inl rfl)).toMonoidHom where
  toHom := (spinOfPinPlus n).subtype
  ρ_toHom _ := rfl
  commute_ker z k hk := (SymmetryType.PinSanity.spinInclusion n).commute_ker z k hk

/-- For the inclusion `Spinₙ ⊂ Pin⁺ₙ`, the canonical element `s(-1)` is `-1 ∈ Pin⁺ₙ`. -/
theorem SymmetryType.canonicalCentralElement_spinInclusion :
    SymmetryType.canonicalCentralElement _ (SymmetryType.spinInclusion (n := n)) =
      pinNegOne (signForm n 1) :=
  rfl

/-- For the inclusion `Spinₙ ⊂ Pin⁺ₙ`, the canonical element `s(-1)` is central. -/
theorem SymmetryType.canonicalCentralElement_spinInclusion_mem_center :
    SymmetryType.canonicalCentralElement _ (SymmetryType.spinInclusion (n := n)) ∈
      Subgroup.center (pinGroupOfUnitVectors (signForm n 1)) := by
  rw [SymmetryType.canonicalCentralElement_spinInclusion]
  exact Subgroup.mem_center_iff.mpr fun g ↦ Subtype.ext (Units.ext (by
    change ((g : (CliffordAlgebra (signForm n 1))ˣ) : CliffordAlgebra (signForm n 1)) * -1 =
      -1 * ((g : (CliffordAlgebra (signForm n 1))ˣ) : CliffordAlgebra (signForm n 1))
    rw [mul_neg_one, neg_one_mul]))

/-- The `Hₙ`-spin flip at the distinguished `k₀ = s(-1)` of Corollary 2.12, for the pin⁺ cover
`Pin⁺ₙ → Oₙ` with `s` the inclusion `Spinₙ ⊂ Pin⁺ₙ`, is the pin spin flip `p ↦ p·(-1)`. Catches a
`k₀` other than the image of `-1 ∈ Spinₙ` (e.g. `s(1) = 1`, the identity flip).
Catalogue: qt-def-spin-flip-2-rotation-acting-on-spin-frames. -/
theorem PinStructure.spinFlipOfSpinLift_spinInclusion (ξ : PinStructure I X 1 (Or.inl rfl)) :
    ξ.spinFlipOfSpinLift SymmetryType.spinInclusion
        SymmetryType.canonicalCentralElement_spinInclusion_mem_center =
      ξ.spinFlip :=
  rfl

section Euclidean

open scoped Manifold

variable [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n))
  fun x : EuclideanSpace ℝ (Fin n) => TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x]

/-- On `ℝⁿ`, the spin flip of a pin structure (the trivial one in particular) is the
identity of `ℝⁿ` covered by the action `p ↦ p·(-1)` of `-1 ∈ Pin^±_n` on the frames, and it moves
every frame. Catches a flip by another element, one not over the identity, and the identity.
Catalogue: qt-def-spin-flip-2-rotation-acting-on-spin-frames. -/
theorem PinStructure.spinFlip_euclidean
    (ξ : PinStructure 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) ε hε)
    (p : ξ.bundle.E) :
    ξ.spinFlip.1 p = op (pinNegOne (signForm n ε)) • p ∧
      ξ.bundle.proj (ξ.spinFlip.1 p) = ξ.bundle.proj p ∧ ξ.spinFlip.1 p ≠ p :=
  ⟨rfl, ξ.bundle.proj_smul _ p, PinStructure.spinFlip_ne_self ξ p⟩

end Euclidean

namespace CategoryTheory.Functor

/-- A purely bosonic theory (odd parts zero) on which the spin flips act trivially
satisfies spin-statistics. Catches a grading operator with the sign on the even part.
Catalogue: qt-def-spin-statistics-theorem. -/
theorem satisfiesSpinStatistics_of_bosonic {C : Type*} [Category C]
    (F : C ⥤ SuperVect ℂ) (sf : ∀ Y : C, Y ⟶ Y)
    (hbos : ∀ Y i, i ≠ 0 → Subsingleton ((F.obj Y : GradedObject (ZMod 2) (ModuleCat ℂ)) i))
    (hflip : ∀ Y, F.map (sf Y) = 𝟙 _) :
    F.SatisfiesSpinStatistics sf := by
  intro Y i
  rw [hflip]
  split_ifs with hi
  · rfl
  · have := hbos Y i hi
    exact ModuleCat.hom_ext (LinearMap.ext fun _ => Subsingleton.elim _ _)

/-- The super vector space `ℂ^{1|1}`. -/
def superLine : SuperVect ℂ :=
  (fun _ => ModuleCat.of ℂ ℂ : GradedObject (ZMod 2) (ModuleCat ℂ))

/-- Non-instance: a theory with a nonzero odd part on which the spin flip acts trivially
violates spin-statistics. Catches a grading operator without the sign (`(-1)^F = 1`).
Catalogue: qt-def-spin-statistics-theorem. -/
theorem not_satisfiesSpinStatistics_superLine :
    ¬ ((Functor.const (Discrete PUnit.{1})).obj superLine).SatisfiesSpinStatistics
      (fun Y => 𝟙 Y) := by
  intro h
  have h1 := h ⟨PUnit.unit⟩ 1
  rw [if_neg (by decide)] at h1
  have h1' : (𝟙 (ModuleCat.of ℂ ℂ) : ModuleCat.of ℂ ℂ ⟶ ModuleCat.of ℂ ℂ) = -𝟙 _ := h1
  have h2 := congrArg (fun f : ModuleCat.of ℂ ℂ ⟶ ModuleCat.of ℂ ℂ => f.hom (1 : ℂ)) h1'
  norm_num at h2

end CategoryTheory.Functor

