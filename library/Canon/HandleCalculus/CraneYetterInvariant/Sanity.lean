/-
Tests for the Crane–Yetter invariant in the normalisation of Bärenz and Barrett.
-/
import Canon.CraneYetter.Invariant.Sanity
import Canon.CraneYetter.NormalisedInvariant
import Canon.HandleCalculus.CraneYetterInvariant
import Canon.HandleCalculus.Trisection.Sanity
import Canon.Lemmas.Braid.ClosureSurgery
import Canon.Lemmas.CraneYetter.InverseTwist
import Canon.Lemmas.CraneYetter.QuantumSl2
import Canon.Lemmas.CraneYetter.Representatives
import Canon.Lemmas.CraneYetter.SphereTrivialValue
import Canon.Lemmas.CraneYetter.VecGTrivialBetti
import Canon.Lemmas.Dichromatic.ModularValues
import Canon.Lemmas.FurtherTheory.CraneYetter.CyclicThreeSum
import Canon.Lemmas.FurtherTheory.CraneYetter.ProjectivePlaneValue
import Canon.Lemmas.FurtherTheory.CraneYetter.SphereValue
import Canon.Lemmas.FurtherTheory.SmoothTriangulation.Exists
import Canon.Lemmas.Kirby.DottedEmpty
import Canon.Lemmas.Kirby.DottedProjectivePlane
import Canon.Lemmas.Manifold.CircleProdEuler
import Canon.Lemmas.SingularHomology.TorusBetti
import Canon.Lemmas.TensorCat.RibbonScalarDim
import Canon.Lemmas.TensorCat.VecG.GaussIntegrals
import Canon.Lemmas.Triangulation.FundamentalOrientation
import Canon.Lemmas.Triangulation.SimplexBoundaryChain
import Canon.QuantumInvariant.Dichromatic.Sanity

/-!
# Tests for the Crane–Yetter invariant

* Existence: every closed oriented smooth 4-manifold has an invariant for every premodular category
  of non-zero dimension over an algebraically closed field.
* Uniqueness: for the graded vector spaces of a finite abelian group with a bicharacter as
  braiding, no choice of a triangulation changes the invariant. Over `ℂ` the reversed orientation
  gives the complex conjugate.
* Values for trivially braided `ℤ/2`-graded vector spaces, of dimension `2`: the 4-sphere has `1`,
  the 4-torus `16`, and the orientation does not matter.
* Values for the three anyons of the cyclic group of order three, of twists `1`, `ω`, `ω`: the empty
  manifold has `3`, the 4-sphere `1`, the complex projective plane `(1 + 2 ω) / 3`, and with the
  reversed orientation `(1 + 2 ω ^ 2) / 3`. On every closed 4-manifold the invariant is a sum of
  powers of `ω` over the second cohomology modulo three. The inverse twist gives no invariant.
* For super vector spaces the complex projective plane has the invariant `0`. For quantum `sl₂` at
  a sixteenth root of unity, with three simple objects of dimensions `1`, `√2`, `1`, the empty
  manifold has `4`. With one class of simple objects every manifold has the invariant `1`.
* Comparison: on the 4-sphere and on the complex projective plane with either orientation the
  invariant is the dichromatic invariant of the identity functor of a modular category.
* Non-examples: manifolds of dimension three, manifolds that are not compact and categories of
  dimension zero have no invariant.
-/

namespace HandleCalculus.CraneYetterInvariantSanity

open CategoryTheory hiding SimpleClass
open MonoidalCategory TensorCat TensorCat.VecG AlgebraicTopology Module Metric
open groupCohomology groupCohomology.mulAbelianCocycles₃
open FurtherTheory
open scoped Manifold ContDiff

section General

universe w v u w'

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type w'} [TopologicalSpace W] [ChartedSpace H W]
  [IsManifold I 1 W] {o : Manifold.Orientation I W} {z : k}

/-- The normalised invariant of the theory of state sums is the same relation. -/
theorem isCraneYetterInvariant_iff_isNormalisedInvariant :
    IsCraneYetterInvariant k θ W o z ↔ CraneYetter.IsNormalisedInvariant k θ W o z :=
  Iff.rfl

/-- Property. For a category of dimension one the invariant is a state sum. -/
theorem exists_isStateSum_of_premodularDim_eq_one (h : IsCraneYetterInvariant k θ W o z)
    (hN : premodularDim k θ = 1) : ∃ T, CraneYetter.IsStateSum k θ W o T z := by
  obtain ⟨T, s, -, hs, rfl⟩ := h
  exact ⟨T, by rwa [hN, one_zpow, mul_one]⟩

/-- Convention on the orientation. The signs that make the 4-simplices of a triangulation of
class `C¹` a fundamental cycle of `o` give a value at `o`, and with all of them reversed, each
15j network replaced by its mirror image, a value at `-o`. -/
theorem isCraneYetterInvariant_of_triangulation (hθ : IsPremodular k θ) (S : SimpleClass C → C)
    (B : ∀ a b c : SimpleClass C,
      Module.Basis (Fin (Module.finrank k (S a ⊗ S b ⟶ S c))) k (S a ⊗ S b ⟶ S c))
    (hS : ∀ a, ∃ _ : Simple (S a), SimpleClass.mk (S a) = a) (h1 : ∃ a, S a = 𝟙_ C)
    (hend : ∀ a, Module.finrank k (S a ⟶ S a) = 1)
    (hdim : ∀ a, ribbonScalarDim k θ (S a) ≠ 0)
    (hN : (∑ᶠ a, ribbonScalarDim k θ (S a) ^ 2) ≠ 0) {T : TriangulationB W}
    (hT : T.IsOfClass I 1) (oT : T.Orientation 4)
    (hfc : Manifold.IsFundamentalCycle o oT.singularChain) :
    IsCraneYetterInvariant k θ W o (CraneYetter.IsStateSum.stateSum k θ S B oT *
        premodularDim k θ ^ (1 - eulerCharacteristic W)) ∧
      IsCraneYetterInvariant k θ W (-o) (CraneYetter.IsStateSum.stateSum k θ S B oT.negSigns *
        premodularDim k θ ^ (1 - eulerCharacteristic W)) :=
  ⟨⟨T, _, hT, CraneYetter.isStateSum_of_triangulation hθ S B hS h1 hend hdim hN T oT hfc, rfl⟩,
    T, _, hT, CraneYetter.isStateSum_neg_iff.2 ⟨S, B, oT, hθ, hS, h1, hend, hdim, hN, hfc, rfl⟩,
    rfl⟩

/-- Non-example. A manifold of dimension three has no Crane–Yetter invariant. -/
theorem not_isCraneYetterInvariant_of_finrank_eq_three (hE : Module.finrank ℝ E = 3) :
    ¬ IsCraneYetterInvariant k θ W o z := by
  rintro ⟨T, s, -, hs, -⟩
  have := hs.finrank_eq
  omega

/-- Non-example. Euclidean 4-space, which is not compact, has no Crane–Yetter invariant. -/
theorem not_isCraneYetterInvariant_euclideanSpace
    (o : Manifold.Orientation (𝓡 4) (EuclideanSpace ℝ (Fin 4))) :
    ¬ IsCraneYetterInvariant k θ (EuclideanSpace ℝ (Fin 4)) o z :=
  fun ⟨T, _, _, hs, _⟩ => CraneYetter.not_isStateSum_euclideanSpace o T hs

/-- Non-example. A category of dimension zero has no Crane–Yetter invariant. -/
theorem not_isCraneYetterInvariant_of_premodularDim_eq_zero (hN : premodularDim k θ = 0) :
    ¬ IsCraneYetterInvariant k θ W o z := by
  rintro ⟨T, s, -, hs, -⟩
  exact hs.premodularDim_ne_zero hN

/-- Value. With one class of simple objects the invariant of every manifold is `1`. -/
theorem eq_one_of_subsingleton [Subsingleton (SimpleClass C)]
    (h : IsCraneYetterInvariant k θ W o z) : z = 1 := by
  obtain ⟨T, s, -, hs, rfl⟩ := h
  have hN : premodularDim k θ = 1 := by
    obtain ⟨S, -, -, hC, hS, ⟨a₀, ha₀⟩, -, -, -, -, -⟩ := id hs
    obtain ⟨hsimple, ha⟩ := hS a₀
    obtain ⟨i⟩ := SimpleClass.nonempty_out_mk_iso (S a₀)
    rw [ha] at i
    rw [hC.premodularDim_eq, premodularDimAux, finsum_eq_single _ a₀
      fun x hx => absurd (Subsingleton.elim x a₀) hx, ribbonScalarDim_eq_of_iso k _ i, ha₀,
      hC.2.1.ribbonScalarDim_unit k (id_ne_zero_of_bijective_algebraMap hC.1.unit_end), one_pow]
  rw [hs.eq_one_of_subsingleton, hN, one_zpow, mul_one]

/-- The squares of the dimensions of any representatives add up to the dimension of the
category. -/
theorem finsum_ribbonScalarDim_sq_eq (hθ : IsPremodular k θ) {S : SimpleClass C → C}
    (hS : ∀ a, ∃ _ : Simple (S a), SimpleClass.mk (S a) = a) :
    ∑ᶠ a, ribbonScalarDim k θ (S a) ^ 2 = premodularDim k θ := by
  rw [hθ.premodularDim_eq, premodularDimAux]
  refine finsum_congr fun a => ?_
  obtain ⟨hs, ha⟩ := hS a
  obtain ⟨e⟩ := SimpleClass.nonempty_out_mk_iso (S a)
  rw [ha] at e
  rw [ribbonScalarDim_eq_of_iso k _ e]

end General

section Existence

universe w v u

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type} [TopologicalSpace W] [ChartedSpace H W]
  [IsManifold I 1 W] {o : Manifold.Orientation I W}

/-- Existence. For every premodular category of non-zero dimension over an algebraically closed
field, every closed oriented smooth 4-manifold has an invariant. -/
theorem exists_isCraneYetterInvariant [IsAlgClosed k] [I.Boundaryless] [IsManifold I ∞ W]
    [CompactSpace W] [T2Space W] (hθ : IsPremodular k θ) (hN : premodularDim k θ ≠ 0)
    (hE : finrank ℝ E = 4) (o : Manifold.Orientation I W) :
    ∃ z, IsCraneYetterInvariant k θ W o z := by
  have := hθ.1
  have : FiniteDimensional ℝ E := FiniteDimensional.of_finrank_pos (by rw [hE]; norm_num)
  obtain ⟨T, hT⟩ := SmoothTriangulation.exists_isOfClass_one I W
  obtain ⟨S, B, hS, h1, hend, hdim⟩ := exists_representatives_of_isFusion k θ
  obtain ⟨oT, hoT⟩ := hT.exists_orientation_isFundamental o hE
  exact ⟨_, (isCraneYetterInvariant_of_triangulation hθ S B hS h1 hend hdim
    (by rwa [finsum_ribbonScalarDim_sq_eq hθ hS]) hT oT
    (oT.isFundamentalCycle_singularChain_iff.2 hoT)).1⟩

/-- Value at a second Euler characteristic. On the empty manifold of dimension four, of Euler
characteristic `0` and state sum `1`, the invariant is the dimension of the category. -/
theorem isCraneYetterInvariant_iff_of_isEmpty [IsEmpty W] (hE : Module.finrank ℝ E = 4)
    (hθ : IsPremodular k θ) (S : SimpleClass C → C)
    (B : ∀ a b c : SimpleClass C,
      Module.Basis (Fin (Module.finrank k (S a ⊗ S b ⟶ S c))) k (S a ⊗ S b ⟶ S c))
    (hS : ∀ a, ∃ _ : Simple (S a), SimpleClass.mk (S a) = a) (h1 : ∃ a, S a = 𝟙_ C)
    (hend : ∀ a, Module.finrank k (S a ⟶ S a) = 1)
    (hdim : ∀ a, ribbonScalarDim k θ (S a) ≠ 0)
    (hN : (∑ᶠ a, ribbonScalarDim k θ (S a) ^ 2) ≠ 0) (z : k) :
    IsCraneYetterInvariant k θ W o z ↔ z = premodularDim k θ := by
  have hval : ∀ (T : TriangulationB W) (s : k),
      CraneYetter.IsStateSum k θ W o T s ↔ s = 1 := fun T s =>
    CraneYetter.isStateSum_iff_eq_one_of_isEmpty hE hθ S B hS h1 hend hdim hN
  constructor
  · rintro ⟨T, s, -, hs, rfl⟩
    rw [(hval T s).1 hs, eulerCharacteristic_of_isEmpty, sub_zero, zpow_one, one_mul]
  · rintro rfl
    refine ⟨TriangulationB.ofIsEmpty W, 1, ⟨?_, ?_⟩, (hval _ 1).2 rfl, by
      rw [eulerCharacteristic_of_isEmpty, sub_zero, zpow_one, one_mul]⟩
    · norm_num
    · intro s hs
      obtain ⟨v, -⟩ := (TriangulationB.ofIsEmpty W).nonempty_of_mem s hs
      exact v.elim0

end Existence

section Lines

universe u

variable {k : Type u} [Field k] {A : Type} [AddCommGroup A] [Finite A]
  {ζ : mulAbelianCocycles₃ (Multiplicative A) kˣ}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type} [TopologicalSpace W] [ChartedSpace H W]
  [IsManifold I 1 W] [BoundarylessManifold I W] {o : Manifold.Orientation I W}

/-- Uniqueness. For the graded vector spaces of a finite abelian group with a bicharacter as
braiding, every closed oriented manifold has at most one invariant: no choice of a triangulation
changes it. -/
theorem unique_of_bicharacter (hζ : ∀ a b c, ζ.1.1 a b c = 1) {z z' : k}
    (h : IsCraneYetterInvariant k (twist ζ) W o z)
    (h' : IsCraneYetterInvariant k (twist ζ) W o z') : z = z' := by
  obtain ⟨T, s, -, hs, rfl⟩ := h
  obtain ⟨T', s', -, hs', rfl⟩ := h'
  rw [LineStateSum.eq_of_isStateSum hζ hs hs']

/-- Existence and uniqueness. Over an algebraically closed field every closed oriented smooth
4-manifold has exactly one invariant for graded lines with a bicharacter as braiding. -/
theorem existsUnique_of_bicharacter [IsAlgClosed k] [I.Boundaryless] [IsManifold I ∞ W]
    [CompactSpace W] [T2Space W] (hζ : ∀ a b c, ζ.1.1 a b c = 1) (hA : (Nat.card A : k) ≠ 0)
    (hE : finrank ℝ E = 4) (o : Manifold.Orientation I W) :
    ∃! z, IsCraneYetterInvariant k (twist ζ) W o z := by
  obtain ⟨z, hz⟩ := exists_isCraneYetterInvariant (isPremodular_twist ζ)
    (by rwa [premodularDim_twist, Nat.card_congr (Multiplicative.toAdd (α := A))]) hE o
  exact ⟨z, hz, fun _ h => unique_of_bicharacter hζ h hz⟩

/-- Orientation. For complex graded lines with a bicharacter as braiding the invariant of the
manifold with the reversed orientation is the complex conjugate. -/
theorem eq_conj_of_neg {ζ : mulAbelianCocycles₃ (Multiplicative A) ℂˣ}
    (hζ : ∀ a b c, ζ.1.1 a b c = 1) {z z' : ℂ} (h : IsCraneYetterInvariant ℂ (twist ζ) W o z)
    (h' : IsCraneYetterInvariant ℂ (twist ζ) W (-o) z') : z' = starRingEnd ℂ z := by
  obtain ⟨T, s, -, hs, rfl⟩ := h
  obtain ⟨T', s', -, hs', rfl⟩ := h'
  rw [LineStateSum.eq_conj_of_isStateSum_neg hζ hs hs', map_mul, map_zpow₀, premodularDim_twist,
    map_natCast]

/-- Value on the 4-sphere. For graded lines with a bicharacter as braiding it is `1`, and nothing
else, whatever the braiding. -/
theorem isCraneYetterInvariant_sphere_iff_of_bicharacter [IsAlgClosed k]
    (hζ : ∀ a b c, ζ.1.1 a b c = 1) (hA : (Nat.card A : k) ≠ 0) (z : k) :
    IsCraneYetterInvariant k (twist ζ) (sphere (0 : EuclideanSpace ℝ (Fin 5)) 1)
      (Manifold.sphereOrientation 4) z ↔ z = 1 := by
  have hN : premodularDim k (twist ζ) ≠ 0 := by
    rwa [premodularDim_twist, Nat.card_congr (Multiplicative.toAdd (α := A))]
  have key : ∀ z, IsCraneYetterInvariant k (twist ζ) (sphere (0 : EuclideanSpace ℝ (Fin 5)) 1)
      (Manifold.sphereOrientation 4) z → z = 1 := by
    rintro z ⟨T, s, -, hs, rfl⟩
    rw [LineStateSum.eq_premodularDim_of_sphere hζ hs, eulerCharacteristic_sphere_four,
      ← zpow_one_add₀ hN]
    norm_num
  refine ⟨key z, ?_⟩
  rintro rfl
  obtain ⟨z, hz⟩ := exists_isCraneYetterInvariant (isPremodular_twist ζ) hN
    finrank_euclideanSpace_fin (Manifold.sphereOrientation 4)
  rwa [← key z hz]

end Lines

section TrivialBraiding

/-- The dimension of the `ℤ/2`-graded vector spaces is `2`. -/
theorem premodularDim_zmod_two :
    premodularDim ℂ (twist (1 : mulAbelianCocycles₃ (Multiplicative (ZMod 2)) ℂˣ)) = 2 := by
  rw [premodularDim_twist, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  norm_num

/-- Value and example (the 4-sphere, dimension two). The Crane–Yetter invariant of the standard
4-sphere for trivially braided `ℤ/2`-graded complex vector spaces is `1` and nothing else. -/
theorem isCraneYetterInvariant_sphere_iff (z : ℂ) :
    IsCraneYetterInvariant ℂ (twist (1 : mulAbelianCocycles₃ (Multiplicative (ZMod 2)) ℂˣ))
      (sphere (0 : EuclideanSpace ℝ (Fin 5)) 1) (Manifold.sphereOrientation 4) z ↔ z = 1 :=
  isCraneYetterInvariant_sphere_iff_of_bicharacter (fun _ _ _ => rfl) (by simp) z

/-- The 4-torus has Euler characteristic `0`. -/
theorem eulerCharacteristic_flatTorus_four : eulerCharacteristic (Manifold.FlatTorus 4) = 0 := by
  obtain ⟨N, hN⟩ := exists_isHomologyFinite_of_compactSpace (𝓡 3) (Manifold.FlatTorus 3)
  let e : Circle × Manifold.FlatTorus 3 ≃ₜ Manifold.FlatTorus 4 :=
    (Homeomorph.prodComm _ _).trans (((Homeomorph.refl _).prodCongr
      (AddCircle.homeomorphCircle one_ne_zero).symm).trans (Manifold.FlatTorus.splitHomeomorph 3))
  rw [← eulerCharacteristic_eq_of_homotopyEquiv e.toHomotopyEquiv,
    (Manifold.eulerCharacteristic_circle_prod_eq_zero hN).2]

/-- Value with first homology. For trivially braided `ℤ/2`-graded complex vector spaces the 4-torus
has the invariant `16` and no other: the state sum is `2 ^ (1 - 4 + 6)` and the Euler characteristic
is `0`. -/
theorem isCraneYetterInvariant_flatTorus_iff (z : ℂ) :
    IsCraneYetterInvariant ℂ (twist (1 : mulAbelianCocycles₃ (Multiplicative (ZMod 2)) ℂˣ))
      (Manifold.FlatTorus 4) (Manifold.FlatTorus.orientation 4) z ↔ z = 16 := by
  have key : ∀ z, IsCraneYetterInvariant ℂ
      (twist (1 : mulAbelianCocycles₃ (Multiplicative (ZMod 2)) ℂˣ))
      (Manifold.FlatTorus 4) (Manifold.FlatTorus.orientation 4) z → z = 16 := by
    rintro z ⟨T, s, -, hs, rfl⟩
    have hb := fun n => (Manifold.FlatTorus.finite_and_finrank_homology (ZMod 2) 4 n).2
    rw [hs.eq_two_zpow_bettiModTwo, hb, hb, hb, premodularDim_zmod_two,
      eulerCharacteristic_flatTorus_four]
    norm_num [Nat.choose]
  refine ⟨key z, ?_⟩
  rintro rfl
  obtain ⟨z, hz⟩ := exists_isCraneYetterInvariant (isPremodular_twist _)
    (by rw [premodularDim_zmod_two]; norm_num) finrank_euclideanSpace_fin
    (Manifold.FlatTorus.orientation 4)
  rwa [← key z hz]

universe u

variable {k : Type u} [Field k] [CharZero k] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {W : Type} [TopologicalSpace W]
  [ChartedSpace H W] [IsManifold I 1 W] {o o' : Manifold.Orientation I W} {z z' : k}

/-- Property. For trivially braided `ℤ/2`-graded vector spaces every manifold has at most one
value, whatever its triangulation and orientation. -/
theorem unique_zmod_two
    (h : IsCraneYetterInvariant k (twist (1 : mulAbelianCocycles₃ (Multiplicative (ZMod 2)) kˣ))
      W o z)
    (h' : IsCraneYetterInvariant k (twist (1 : mulAbelianCocycles₃ (Multiplicative (ZMod 2)) kˣ))
      W o' z') : z = z' := by
  obtain ⟨T, s, -, hs, rfl⟩ := h
  obtain ⟨T', s', -, hs', rfl⟩ := h'
  rw [hs.eq_two_zpow_bettiModTwo, hs'.eq_two_zpow_bettiModTwo]

end TrivialBraiding

section Twist

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type} [TopologicalSpace W] [ChartedSpace H W]
  [IsManifold I 1 W] {o : Manifold.Orientation I W}

/-- The twist convention. The three anyons with the inverse of their twist have no Crane–Yetter
invariant: the twist enters as it is, not inverted. -/
theorem not_isCraneYetterInvariant_cyclicThree_symm (z : ℂ) :
    ¬ IsCraneYetterInvariant ℂ (twist cyclicThreeComplex).symm W o z := by
  rintro ⟨T, s, -, ⟨-, -, -, hθ, -⟩, -⟩
  exact CraneYetter.not_isTwist_symm_cyclicThreeComplex hθ.2.1

/-- The dimension of the three anyons is `3`. -/
theorem premodularDim_cyclicThree : premodularDim ℂ (twist cyclicThreeComplex) = 3 := by
  rw [premodularDim_twist, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  norm_num

/-- Value with a twist that is no involution. For the three anyons of the cyclic group of order
three, with twists `1`, `ω`, `ω` for a cube root of unity `ω`, the empty manifold of dimension
four has the invariant `3` and no other. -/
theorem isCraneYetterInvariant_cyclicThree_iff_of_isEmpty [IsEmpty W]
    (hE : Module.finrank ℝ E = 4) (z : ℂ) :
    IsCraneYetterInvariant ℂ (twist cyclicThreeComplex) W o z ↔ z = 3 := by
  have hθ := isPremodular_twist cyclicThreeComplex
  have := hθ.1
  obtain ⟨S, B, hS, h1, hend, hdim⟩ := exists_representatives_of_isFusion ℂ
    (twist cyclicThreeComplex)
  refine (isCraneYetterInvariant_iff_of_isEmpty hE hθ S B hS h1 hend hdim ?_ z).trans ?_
  · rw [finsum_ribbonScalarDim_sq_eq hθ hS, premodularDim_cyclicThree]
    norm_num
  · rw [premodularDim_cyclicThree]

/-- Value with a twist that is no involution. For the three anyons of the cyclic group of order
three the 4-sphere has the invariant `1` and no other. -/
theorem isCraneYetterInvariant_sphere_cyclicThree_iff (z : ℂ) :
    IsCraneYetterInvariant ℂ (twist cyclicThreeComplex)
      (sphere (0 : EuclideanSpace ℝ (Fin 5)) 1) (Manifold.sphereOrientation 4) z ↔ z = 1 :=
  isCraneYetterInvariant_sphere_iff_of_bicharacter LineStateSum.cyclicThreeComplex_fst (by simp) z

/-- Value with dimensions that are not one. For the category of quantum `sl₂` at a sixteenth root of
unity, whose three simple objects have the dimensions `1`, `√2`, `1`, the empty manifold of
dimension four has the invariant `4` and no other. -/
theorem isCraneYetterInvariant_quantumSl2_iff_of_isEmpty {s : ℂˣ}
    (hs : (s : ℂ) = Complex.exp (2 * Real.pi * Complex.I / 16)) [IsEmpty W]
    (hE : Module.finrank ℝ E = 4) (z : ℂ) :
    IsCraneYetterInvariant ℂ (QuantumSl2.FundamentalQuotient.twist s) W o z ↔ z = 4 := by
  have h4 := QuantumSl2.FundamentalQuotient.isPrimitiveRoot_pow_four_of_eq_exp_sixteenth hs
  obtain ⟨S, B, hS, h1, hend, hdim, hN⟩ := CraneYetter.exists_representatives_quantumSl2 hs
  rw [isCraneYetterInvariant_iff_of_isEmpty hE
    (QuantumSl2.FundamentalQuotient.isModular_twist_four h4).1 S B hS h1 hend hdim hN,
    QuantumSl2.FundamentalQuotient.premodularDim_twist_four h4]

/-- Value on every closed manifold. For the three anyons of the cyclic group of order three, with
`ω = exp (2 π i / 3)`, the invariant of a closed oriented 4-manifold `W` is
`|H⁰| / |H¹| * 3 ^ (1 - χ)` times the sum of the `ω ^ q x` over the classes `x` of `H²(W; ℤ/3)`,
where `q x` is the value of the square `x ∪ x` on the fundamental cycle `c`. -/
theorem eq_finsum_cubeRootUnit [BoundarylessManifold I W] {z : ℂ}
    (h : IsCraneYetterInvariant ℂ (twist cyclicThreeComplex) W o z) {c : singularChain W 4}
    (hc : Manifold.IsFundamentalCycle o c)
    {q : singularCohomologyB (ZMod 3) W (ZMod 3) 2 → ZMod 3}
    (hq : ∀ φ : singularCocyclesB (ZMod 3) W (ZMod 3) 2, q (Submodule.Quotient.mk φ) =
      Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul (ZMod 3) (ZMod 3)) 2 2 φ.1 φ.1) c) :
    z = Nat.card (singularCohomologyB (ZMod 3) W (ZMod 3) 0) /
          Nat.card (singularCohomologyB (ZMod 3) W (ZMod 3) 1) *
        (∑ᶠ x, (cubeRootUnit : ℂ) ^ (q x).val) * 3 ^ (1 - eulerCharacteristic W) := by
  obtain ⟨T, s, -, hs, rfl⟩ := h
  rw [LineStateSum.eq_finsum_cubeRootUnit hs hc hq, premodularDim_cyclicThree]

end Twist

section ProjectivePlane

open Kirby

universe u

variable {k : Type u} [Field k] {A : Type} [AddCommGroup A] [Finite A]
  {ζ : mulAbelianCocycles₃ (Multiplicative A) kˣ} {z : k}

/-- Value on the complex projective plane. For graded lines with a bicharacter as braiding it is
the Gauss sum of the twist divided by the dimension; with the reversed orientation it is the Gauss
sum of the inverse twist divided by the dimension. -/
theorem eq_gaussSum_div_premodularDim (hζ : ∀ a b c, ζ.1.1 a b c = 1) :
    (IsCraneYetterInvariant k (twist ζ) ProjectivePlane ProjectivePlane.orientation z →
        z = gaussSum k (twist ζ) 1 / premodularDim k (twist ζ)) ∧
      (IsCraneYetterInvariant k (twist ζ) ProjectivePlane (-ProjectivePlane.orientation) z →
        z = gaussSum k (twist ζ) (-1) / premodularDim k (twist ζ)) := by
  have hχ : eulerCharacteristic ProjectivePlane = 3 := by
    rw [ProjectiveTrisection.isTrisection_piece.eulerCharacteristic_eq]
    norm_num
  have key : ∀ {N g : k}, N ≠ 0 →
      N * g * N ^ (1 - eulerCharacteristic ProjectivePlane) = g / N := by
    intro N g hN
    rw [hχ, show (1 - 3 : ℤ) = -2 by norm_num, zpow_neg,
      zpow_two]
    field_simp
  constructor
  · rintro ⟨T, s, -, hs, rfl⟩
    rw [LineStateSum.eq_premodularDim_mul_gaussSum hζ hs, key hs.premodularDim_ne_zero]
  · rintro ⟨T, s, -, hs, rfl⟩
    rw [LineStateSum.eq_premodularDim_mul_gaussSum_neg hζ hs, key hs.premodularDim_ne_zero]

/-- Value on the complex projective plane, which tells the twist from its inverse. For the three
anyons of the cyclic group of order three, with `ω = exp (2 π i / 3)`, the invariant is
`(1 + 2 ω) / 3` and no other number, and `(1 + 2 ω ^ 2) / 3` for the reversed orientation. -/
theorem isCraneYetterInvariant_projectivePlane_iff (z : ℂ) :
    (IsCraneYetterInvariant ℂ (twist cyclicThreeComplex) ProjectivePlane
        ProjectivePlane.orientation z ↔ z = (1 + 2 * cubeRootUnit) / 3) ∧
      (IsCraneYetterInvariant ℂ (twist cyclicThreeComplex) ProjectivePlane
        (-ProjectivePlane.orientation) z ↔ z = (1 + 2 * cubeRootUnit ^ 2) / 3) := by
  have h := fun z : ℂ =>
    eq_gaussSum_div_premodularDim (z := z) LineStateSum.cyclicThreeComplex_fst
  have hex := exists_isCraneYetterInvariant (I := 𝓡 4) (W := ProjectivePlane)
    (isPremodular_twist cyclicThreeComplex) (by rw [premodularDim_cyclicThree]; norm_num)
    finrank_euclideanSpace_fin
  rw [LineStateSum.gaussSum_cyclicThree.1, LineStateSum.gaussSum_cyclicThree.2,
    premodularDim_cyclicThree] at h
  constructor
  · refine ⟨(h z).1, ?_⟩
    rintro rfl
    obtain ⟨z, hz⟩ := hex ProjectivePlane.orientation
    rwa [← (h z).1 hz]
  · refine ⟨(h z).2, ?_⟩
    rintro rfl
    obtain ⟨z, hz⟩ := hex (-ProjectivePlane.orientation)
    rwa [← (h z).2 hz]

/-- The orientation matters. No number is the invariant of the complex projective plane with both
orientations for the three anyons. -/
theorem not_isCraneYetterInvariant_neg_projectivePlane {z : ℂ}
    (h : IsCraneYetterInvariant ℂ (twist cyclicThreeComplex) ProjectivePlane
      ProjectivePlane.orientation z) :
    ¬ IsCraneYetterInvariant ℂ (twist cyclicThreeComplex) ProjectivePlane
      (-ProjectivePlane.orientation) z := by
  intro h'
  have e := ((eq_gaussSum_div_premodularDim LineStateSum.cyclicThreeComplex_fst).1 h).symm.trans
    ((eq_gaussSum_div_premodularDim LineStateSum.cyclicThreeComplex_fst).2 h')
  rw [premodularDim_cyclicThree] at e
  exact LineStateSum.gaussSum_cyclicThree_ne (by linear_combination 3 * e)

/-- Value with a Gauss sum that vanishes. For super vector spaces the complex projective plane,
which has no spin structure, has the invariant `0`. -/
theorem eq_zero_of_sVec (h : IsCraneYetterInvariant k (twist (sVecCocycle k)) ProjectivePlane
    ProjectivePlane.orientation z) : z = 0 := by
  rw [(eq_gaussSum_div_premodularDim fun _ _ _ => rfl).1 h, gaussSum_twist_sVec, zero_div]

end ProjectivePlane

section Dichromatic

open Limits
open Dichromatic (colour linkInvariant kirbyDim_twistPivotal transparentDim_id_of_isModular
  linkInvariant_id_kink linkInvariant_nil_zero)

universe w v u

variable {k : Type w} [Field k] [IsAlgClosed k] {D : Type u} [Category.{v} D] [Preadditive D]
  [Linear k D] [MonoidalCategory D] [BraidedCategory D] [RightRigidCategory D] {θ : 𝟭 D ≅ 𝟭 D}

/-- The dichromatic invariant of the identity functor of a modular category is read from any
presentation of a closed manifold by a framed link with dots. -/
theorem isInvariant_id (h : IsModular k θ) [Fintype (SimpleClass D)]
    [HasBiproduct (colour (C := D) (𝟭 D))] {W : Type} [TopologicalSpace W]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) W] [IsManifold (𝓡 4) 1 W]
    {o : Manifold.Orientation (𝓡 4) W} {n m : ℕ} {w : List (Fin (n - 1) × Bool)}
    {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
    {e : Fin m → ReshetikhinTuraev.Component w} {d : Set (Fin m)}
    (he : Braid.IsFramedClosure w L e) (hP : Kirby.IsDottedPresentation L d W o) :
    letI : PivotalCategoryB D := twistPivotal θ h.1.2.1
    Dichromatic.IsInvariant k θ (𝟭 D) W o (linkInvariant k θ (𝟭 D) w (e '' d)) := by
  let _ : PivotalCategoryB D := twistPivotal θ h.1.2.1
  have := h.1.1
  obtain ⟨hN, hZ⟩ := (isModular_iff_premodularDim_ne_zero_and_hasTrivialMugerCenter k θ h.1
    fun X _ => IsLocallyFinite.bijective_algebraMap_end k X).1 h
  have hS : ∀ X : D, Simple X → IsSimpleObject k X := fun X _ =>
    IsLocallyFinite.bijective_algebraMap_end k X
  refine ⟨{ h.1.1, isSpherical_twistPivotal h.1.2 with }, inferInstance, inferInstance,
    ⟨h.1, PivotalFunctorSanity.isPivotalFunctor_id⟩, fun Y hY => ?_, hS, hS,
    kirbyDim_twistPivotal (k := k) h.1 ▸ hN, hN, ?_,
    ModelWithCorners.Boundaryless.boundary_eq_empty, n, w, m, L, e, d, he, hP, inferInstance,
    inferInstance, inferInstance, rfl⟩
  · obtain ⟨n, b, ⟨hb⟩, ⟨e⟩⟩ := hZ Y hY
    have hpt : θ.hom.app b.pt = 𝟙 b.pt := hb.isColimit.hom_ext fun i => by
      simpa [h.1.2.1.app_unit] using θ.hom.naturality (b.ι i.as)
    have hn := θ.hom.naturality e.hom
    simp only [Functor.id_obj, Functor.id_map, hpt, Category.comp_id] at hn
    exact (cancel_mono e.hom).1 (hn.symm.trans (Category.id_comp e.hom).symm)
  · rw [transparentDim_id_of_isModular (k := k) h]
    exact one_ne_zero

variable {A : Type} [AddCommGroup A] [Finite A] {ζ : mulAbelianCocycles₃ (Multiplicative A) kˣ}

/-- Comparison with the dichromatic invariant. For a modular category of graded lines with a
bicharacter as braiding, the invariant of the 4-sphere and that of the complex projective plane with
either orientation are the dichromatic invariants of the identity functor. -/
theorem isInvariant_id_of_isCraneYetterInvariant (hζ : ∀ a b c, ζ.1.1 a b c = 1)
    (h : IsModular k (twist ζ)) {z : k} :
    letI : PivotalCategoryB (VecG k (toCocycle ζ)) := twistPivotal (twist ζ) h.1.2.1
    (IsCraneYetterInvariant k (twist ζ) (sphere (0 : EuclideanSpace ℝ (Fin 5)) 1)
        (Manifold.sphereOrientation 4) z →
      Dichromatic.IsInvariant k (twist ζ) (𝟭 (VecG k (toCocycle ζ)))
        (sphere (0 : EuclideanSpace ℝ (Fin 5)) 1) (Manifold.sphereOrientation 4) z) ∧
    (IsCraneYetterInvariant k (twist ζ) Kirby.ProjectivePlane Kirby.ProjectivePlane.orientation z →
      Dichromatic.IsInvariant k (twist ζ) (𝟭 (VecG k (toCocycle ζ))) Kirby.ProjectivePlane
        Kirby.ProjectivePlane.orientation z) ∧
    (IsCraneYetterInvariant k (twist ζ) Kirby.ProjectivePlane (-Kirby.ProjectivePlane.orientation)
        z →
      Dichromatic.IsInvariant k (twist ζ) (𝟭 (VecG k (toCocycle ζ))) Kirby.ProjectivePlane
        (-Kirby.ProjectivePlane.orientation) z) := by
  let _ : PivotalCategoryB (VecG k (toCocycle ζ)) := twistPivotal (twist ζ) h.1.2.1
  have := h.1.1
  have := IsLocallyFinite.hasFiniteBiproducts (k := k) (C := VecG k (toCocycle ζ))
  have := SimpleClass.finite_of_isFiniteAbelian k (VecG k (toCocycle ζ))
  let _ := Fintype.ofFinite (SimpleClass (VecG k (toCocycle ζ)))
  have hv := linkInvariant_id_kink (k := k) h
  have hA : (Nat.card A : k) ≠ 0 := by
    have hN := ((isModular_iff_premodularDim_ne_zero_and_hasTrivialMugerCenter k _ h.1
      fun X _ => IsLocallyFinite.bijective_algebraMap_end k X).1 h).1
    rwa [premodularDim_twist, Nat.card_congr (Multiplicative.toAdd (α := A))] at hN
  refine ⟨fun hz => ?_, fun hz => ?_, fun hz => ?_⟩
  · let L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 0 :=
      ⟨⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
        fun i => i.elim0⟩, fun c => c.elim0⟩
    have h1 := linkInvariant_nil_zero (k := k) (F := 𝟭 (VecG k (toCocycle ζ))) h.1.2.1
      (id_ne_zero_of_bijective_algebraMap h.1.1.unit_end)
      ((fun c => c.elim0) '' (∅ : Set (Fin 0)))
    rw [(isCraneYetterInvariant_sphere_iff_of_bicharacter hζ hA z).1 hz, ← h1]
    exact isInvariant_id h (Braid.isFramedClosure_nil_zero L _)
      (Kirby.isDottedPresentation_sphere_of_fin_zero L)
  · rw [(eq_gaussSum_div_premodularDim hζ).1 hz, ← hv.1, ← Set.image_empty fun _ => _]
    exact isInvariant_id h Braid.isFramedClosure_pos_kink Kirby.isDottedPresentation_projectivePlane
  · rw [(eq_gaussSum_div_premodularDim hζ).2 hz, ← hv.2, ← Set.image_empty fun _ => _]
    exact isInvariant_id h Braid.isFramedClosure_neg_kink
      Kirby.isDottedPresentation_projectivePlane_neg

end Dichromatic

end HandleCalculus.CraneYetterInvariantSanity
