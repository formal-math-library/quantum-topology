import Canon.DerivedGeometry.ClassifyingStack.Sanity
import Canon.LanglandsStatement.CentralTwist
import Canon.Lemmas.DerivedGeometry.ClassifyingPoints.GeneralLinear.EquivalentMaps
import Canon.Lemmas.DerivedGeometry.ClassifyingPoints.QuotientFibre
import Canon.Lemmas.Hopf.CentralPoints
import Canon.Lemmas.LanglandsTheory.RepresentationTests.CentralProduct
import Canon.Lemmas.LanglandsTheory.RepresentationTests.CentralWitness
import Canon.Lemmas.LanglandsTheory.RepresentationTests.TwistLine
import Canon.Lemmas.LanglandsTheory.RepresentationTests.TwistValue
import Canon.Lemmas.LanglandsTheory.Tori.PostcompAt
import Canon.Lemmas.LanglandsStatement.CentralTwist.ScalarMatrices
import Canon.Lemmas.LanglandsStatement.CentralTwist.SquareRootsOfOne
import Canon.Lemmas.LanglandsStatement.CentralTwist.UpperTriangular
import Canon.Lemmas.LanglandsStatement.CentralTwistFixtures
import Canon.Lemmas.SatakeTheory.Centre.Action
import Canon.RingTheory.HopfAlgebra.Center.Sanity

/-!
# Tests for the twist by local systems of the centre

* The points of the centre are those that lie in Mathlib's centre of the group of points of every
  algebra.  Every affine group has a centre, and only one.
* The centre of `GL₂` is the group of the scalar matrices, that of `SL₂` the group `μ₂`, in every
  characteristic; neither is trivial or the whole group.  Over the field with two elements a matrix
  that is not in the centre can commute with all points in that field.
* A commutative group is its own centre, the constant group of `S₃` has trivial centre and not
  itself, and for `𝔾ₘ` the trivial subgroup and the squares are not the centre.
* The centre of an affine group acts on the classifying stack, and any two actions are naturally
  equivalent.  The action multiplies torsors induced along homomorphisms.
* It has the laws of an action: the trivial torsor acts as the identity, and acting twice is acting
  by the product.  The multiplication of `pt/Z` is the action of `Z`, which is its own centre, and
  has inverses.
* The projection is the action where the centre is trivial, as for `S₃`; it is not for an algebraic
  group whose centre has a point other than `1`, as `GL₂`.  On the terminal prestack, the
  classifying stack of the trivial group, no other algebraic group has such an action.
* A twisted map has at each point the value acted on by that of the local system there, so twists
  compose as the actions do, and the trivial action twists nothing.
* Trivial torsors under a commutative group, its own centre, multiply: there the twist multiplies
  automorphisms of bundles, and for `𝔾ₘ` over `ℚ` some twist is not the identity.
* The line acts on itself by translation: there the values at two points move differently.
-/

namespace LanglandsStatement.CentralTwistSanity

universe u

open CategoryTheory Limits Opposite Simplicial DerivedGeometry InfinityCat AlgebraicGeometry
open CentralTwistFixtures MainEquivalence
open HopfPoint (GLTwo)
open RepresentationPointsFixtures (line)
open scoped MonoidalCategory LaurentPolynomial TensorProduct

noncomputable section

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]

/-! ## The centre -/

/-- A commutative group is its own centre. -/
theorem isCentreInclusion_id [Coalgebra.IsCocomm k H] :
    IsCentreInclusion (BialgHom.id k H) := by
  refine ⟨Function.surjective_id, ?_⟩
  rw [show RingHom.ker ((BialgHom.id k H : H →ₐc[k] H) : H →ₐ[k] H) = ⊥ from
    (RingHom.injective_iff_ker_eq_bot _).1 Function.injective_id]
  exact HopfAlgebra.CenterSanity.center_bot k H

/-- A group that is its own centre is commutative. -/
theorem commute_of_isCentreInclusion_id (h : IsCentreInclusion (BialgHom.id k H))
    (R : CommAlgCat.{u} k) (a b : HopfAlgebra.Points k H R) : Commute a b :=
  h.commute R a b

section General

variable {Hz Hz' : Type u} [CommRing Hz] [HopfAlgebra k Hz] [CommRing Hz'] [HopfAlgebra k Hz']

/-- A map of algebras that vanishes on the kernel of a surjection factors through it. -/
theorem exists_algHom_apply_eq {i : H →ₐc[k] Hz} (hi : Function.Surjective i) {R : Type u}
    [CommRing R] [Algebra k R] (f : H →ₐ[k] R)
    (h : ∀ a ∈ RingHom.ker (i : H →ₐ[k] Hz), f a = 0) : ∃ g : Hz →ₐ[k] R, ∀ a, g (i a) = f a := by
  let e := Ideal.quotientKerAlgEquivOfSurjective (f := (i : H →ₐ[k] Hz)) hi
  exact ⟨(Ideal.Quotient.liftₐ _ f h).comp e.symm.toAlgHom, fun a =>
    congrArg (Ideal.Quotient.liftₐ _ f h)
      (e.symm_apply_eq.2 (show i a = e (Ideal.Quotient.mk _ a) from rfl))⟩

/-- The centre in terms of Mathlib's centre of a group: the points of `Spec Hz` in an algebra are
the points of the group that are central in the group of points of every algebra over it. -/
theorem isCentreInclusion_iff (i : H →ₐc[k] Hz) :
    IsCentreInclusion i ↔ Function.Surjective i ∧
      ∀ (R : CommAlgCat.{u} k) (g : HopfAlgebra.Points k H R), g ∈ (restrictPoints k i R).range ↔
        ∀ (S : CommAlgCat.{u} k) (f : R ⟶ S),
          HopfAlgebra.pointsMap k H f.hom g ∈ Subgroup.center (HopfAlgebra.Points k H S) := by
  have hr (hi : Function.Surjective i) (R : CommAlgCat.{u} k) (g : HopfAlgebra.Points k H R) :
      g ∈ (restrictPoints k i R).range ↔
        ∀ a ∈ RingHom.ker (i : H →ₐ[k] Hz), g.1.ofConv a = 0 := by
    constructor
    · rintro ⟨z, rfl⟩ a ha
      exact (congrArg z.1.ofConv (show i a = 0 from ha)).trans (map_zero z.1.ofConv)
    · intro h
      obtain ⟨z, hz⟩ := exists_algHom_apply_eq hi g.1.ofConv h
      exact ⟨HopfAlgebra.Points.ofAlgHom k Hz z,
        Units.ext (WithConv.ofConv_injective (AlgHom.ext hz))⟩
  have hc (R : CommAlgCat.{u} k) (g : HopfAlgebra.Points k H R) :
      (∀ (S : CommAlgCat.{u} k) (f : R ⟶ S),
        HopfAlgebra.pointsMap k H f.hom g ∈ Subgroup.center (HopfAlgebra.Points k H S)) ↔
      ∀ (S : Type u) [CommRing S] [Algebra k S] (φ : R →ₐ[k] S) (h : WithConv (H →ₐ[k] S)),
        WithConv.toConv (φ.comp g.1.ofConv) * h = h * WithConv.toConv (φ.comp g.1.ofConv) := by
    refine ⟨fun H' S _ _ φ h => ?_, fun H' S f => Subgroup.mem_center_iff.2 fun h => Units.ext ?_⟩
    · exact congrArg Units.val (Subgroup.mem_center_iff.1 (H' (CommAlgCat.of k S)
        (CommAlgCat.ofHom φ)) (HopfAlgebra.Points.ofAlgHom k H h.ofConv)).symm
    · exact (H' S f.hom h.1).symm
  refine and_congr_right fun hi =>
    ⟨fun h R g => ?_, fun h => ⟨isHopfIdeal_ker i, fun R _ _ g => ?_⟩⟩
  · rw [hr hi, hc]
    exact h.2 R g.1.ofConv
  · have := h (CommAlgCat.of k R) (HopfAlgebra.Points.ofAlgHom k H g)
    rw [hr hi, hc] at this
    exact this

/-- Points of the centre are points of the group. -/
theorem restrictPoints_injective {i : H →ₐc[k] Hz} (hi : IsCentreInclusion i)
    (R : CommAlgCat.{u} k) :
    Function.Injective (restrictPoints k i R) := fun z z' h => by
  refine Units.ext (WithConv.ofConv_injective (AlgHom.ext fun x => ?_))
  obtain ⟨a, rfl⟩ := hi.1 x
  exact congrArg (fun p : HopfAlgebra.Points k H R => p.1.ofConv a) h

/-- The centre is commutative: it is its own centre. -/
theorem isCentreInclusion_id_centre {i : H →ₐc[k] Hz} (hi : IsCentreInclusion i) :
    IsCentreInclusion (BialgHom.id k Hz) := by
  refine (isCentreInclusion_iff _).2 ⟨Function.surjective_id, fun R g => iff_of_true
    ⟨g, Units.ext rfl⟩ fun S f => Subgroup.mem_center_iff.2 fun z => ?_⟩
  refine restrictPoints_injective hi S ?_
  rw [map_mul, map_mul]
  exact (hi.commute S _ _).symm

variable (k H) in
/-- Every affine group over a field has a centre. -/
theorem exists_isCentreInclusion :
    ∃ (Hz : Type u) (_ : CommRing Hz) (_ : HopfAlgebra k Hz) (i : H →ₐc[k] Hz),
      IsCentreInclusion i :=
  SatakeTheory.exists_isCentreInclusion k H

/-- The centre is unique up to a unique isomorphism. -/
theorem existsUnique_equiv_of_isCentreInclusion {i : H →ₐc[k] Hz} {i' : H →ₐc[k] Hz'}
    (hi : IsCentreInclusion i) (hi' : IsCentreInclusion i') :
    ∃! e : Hz ≃ₐc[k] Hz', ∀ a, e (i a) = i' a := by
  have hk := HopfAlgebra.CenterSanity.center_eq hi.2 hi'.2
  obtain ⟨e, he⟩ := exists_algHom_apply_eq hi.1 (i' : H →ₐ[k] Hz') fun a ha =>
    RingHom.mem_ker.1 (hk ▸ ha)
  let φ : Hz →ₐc[k] Hz' := BialgHom.ofAlgHom e
    (AlgHom.ext fun x => by
      obtain ⟨a, rfl⟩ := hi.1 x
      exact (congrArg (Coalgebra.counit (R := k)) (he a)).trans
        ((CoalgHomClass.counit_comp_apply i' a).trans (CoalgHomClass.counit_comp_apply i a).symm))
    (AlgHom.ext fun x => by
      obtain ⟨a, rfl⟩ := hi.1 x
      change Algebra.TensorProduct.map e e (Coalgebra.comul (i a)) = Coalgebra.comul (e (i a))
      rw [he, ← CoalgHomClass.map_comp_comul_apply i]
      refine Eq.trans ?_ (CoalgHomClass.map_comp_comul_apply i' a)
      refine DFunLike.congr_fun (f := ((Algebra.TensorProduct.map e e).toLinearMap ∘ₗ
        TensorProduct.map _ _)) (g := TensorProduct.map _ _) (TensorProduct.ext' fun x y => ?_) _
      exact congrArg₂ (· ⊗ₜ[k] ·) (he x) (he y))
  have hb : Function.Bijective φ := by
    refine ⟨(injective_iff_map_eq_zero φ).2 fun x hx => ?_, fun y => ?_⟩
    · obtain ⟨a, rfl⟩ := hi.1 x
      exact RingHom.mem_ker.1 (hk ▸ (show a ∈ RingHom.ker (i' : H →ₐ[k] Hz') from
        (he a).symm.trans hx))
    · obtain ⟨a, rfl⟩ := hi'.1 y
      exact ⟨i a, he a⟩
  refine ⟨BialgEquiv.ofBijective φ hb, he, fun e' h => BialgEquiv.ext fun x => ?_⟩
  obtain ⟨a, rfl⟩ := hi.1 x
  exact (h a).trans (he a).symm

end General

section Matrices

variable (k)

/-- The centre of `GL₂` is the group of the scalar matrices. -/
theorem isCentreInclusion_glTwo : IsCentreInclusion (scalarMatrices k) :=
  isCentreInclusion_scalarMatrices k

/-- It is not trivial. -/
theorem not_isCentreInclusion_counit_glTwo :
    ¬ IsCentreInclusion (Bialgebra.counitBialgHom k (GLTwo k)) := fun h => by
  have hx : (GLTwo.x 0 0 - 1 : GLTwo k) ∈ RingHom.ker
      ((Bialgebra.counitBialgHom k (GLTwo k) : GLTwo k →ₐc[k] k) : GLTwo k →ₐ[k] k) := by
    change Coalgebra.counit (R := k) (GLTwo.x 0 0 - 1 : GLTwo k) = 0
    rw [map_sub, GLTwo.counit_x, Bialgebra.counit_one, if_pos rfl, sub_self]
  rw [HopfAlgebra.CenterSanity.center_eq h.2 (isCentreInclusion_glTwo k).2] at hx
  have h₀ : scalarMatricesAlgHom k (GLTwo.x 0 0 - 1) = 0 := hx
  rw [map_sub, map_one, scalarMatricesAlgHom_x, if_pos rfl, sub_eq_zero,
    ← LaurentPolynomial.T_zero] at h₀
  exact one_ne_zero ((AddMonoidAlgebra.single_left_inj (one_ne_zero (α := k))).1 h₀)

/-- It is not the whole group. -/
theorem not_isCentreInclusion_id_glTwo :
    ¬ IsCentreInclusion (BialgHom.id k (GLTwo k)) := fun h => by
  have e : RingHom.ker ((BialgHom.id k (GLTwo k) : GLTwo k →ₐc[k] GLTwo k) :
      GLTwo k →ₐ[k] GLTwo k) = ⊥ := le_antisymm (fun _ hx => hx) bot_le
  exact HopfAlgebra.CenterSanity.not_center_glTwo_bot k (e ▸ h.2)

/-- The centre of `SL₂` is the group `μ₂` of the square roots of one, in every characteristic. -/
theorem isCentreInclusion_slTwo : IsCentreInclusion (signMatrices k) :=
  isCentreInclusion_signMatrices k

/-- In characteristic two `μ₂` has one point in each field and is still not the trivial subgroup:
the centre is not read off points in fields. -/
theorem not_isCentreInclusion_counit_slTwo [CharP k 2] :
    (∀ (K : Type u) [Field K] [Algebra k K],
      Subsingleton (HopfAlgebra.Points k (SquareRootsOfOne k) K)) ∧
    ¬ IsCentreInclusion (Bialgebra.counitBialgHom k (SpecialLinearTwo k)) :=
  ⟨fun K _ _ => subsingleton_points_squareRootsOfOne k K,
    not_isCentreInclusion_counit_specialLinearTwo k⟩

/-- Over the field with two elements the centre of the group of the upper triangular `2 × 2`
matrices is the group of the scalar matrices. -/
theorem isCentreInclusion_scalarTriangular_two :
    IsCentreInclusion (scalarTriangular (ZMod 2)) :=
  ⟨scalarTriangular_surjective _, HopfAlgebra.CenterSanity.center_borelTwo _⟩

/-- There the matrix `(1, 1; 0, 1)` commutes with all points in that field and is not scalar: points
of the centre commute over every algebra. -/
theorem exists_commute_notMem_range_two :
    ∃ g : HopfAlgebra.Points (ZMod 2) (BorelTwo.CoordRing (ZMod 2))
        (CommAlgCat.of (ZMod 2) (ZMod 2)),
      (∀ h, Commute g h) ∧ g ∉ (restrictPoints (ZMod 2) (scalarTriangular (ZMod 2)) _).range := by
  obtain ⟨g, hg, hn⟩ := BorelTwo.exists_forall_mul_comm
  refine ⟨HopfAlgebra.Points.ofAlgHom _ _ g, fun h => Units.ext (hg h.1), fun ⟨z, hz⟩ => hn ?_⟩
  intro a ha
  refine (congrArg (fun p : HopfAlgebra.Points (ZMod 2) (BorelTwo.CoordRing (ZMod 2)) _ =>
    p.1.ofConv a) hz).symm.trans ?_
  exact (congrArg z.1.ofConv (show scalarTriangular (ZMod 2) a = 0 from ha)).trans (map_zero _)

end Matrices

section Constant

/-- The functions on `S₃`, the Hopf algebra of its constant group scheme. -/
def S3Functions : Type := Equiv.Perm (Fin 3) → ℚ

instance : CommRing S3Functions := inferInstanceAs (CommRing (Equiv.Perm (Fin 3) → ℚ))

instance : HopfAlgebra ℚ S3Functions :=
  Hadic.FunctionMonoid.hopfAlgebra ℚ (Equiv.Perm (Fin 3))

/-- The constant group scheme of `S₃` has trivial centre. -/
theorem isCentreInclusion_counit_perm_three :
    IsCentreInclusion (Bialgebra.counitBialgHom ℚ S3Functions) := by
  refine ⟨fun c => ⟨algebraMap ℚ _ c, by simp⟩, ?_⟩
  rw [show RingHom.ker ((Bialgebra.counitBialgHom ℚ S3Functions :
      S3Functions →ₐc[ℚ] ℚ) : S3Functions →ₐ[ℚ] ℚ) =
      HopfPoint.Constant.vanishingIdeal ℚ (⊥ : Subgroup (Equiv.Perm (Fin 3))) from ?_]
  · exact (HopfAlgebra.CenterSanity.center_vanishingIdeal_iff ℚ _).2
      HopfPoint.center_perm_three.symm
  · refine Ideal.ext fun f => RingHom.mem_ker.trans ?_
    refine Iff.trans ?_ (HopfPoint.Constant.mem_vanishingIdeal
      (H := (⊥ : Subgroup (Equiv.Perm (Fin 3)))) (f := (f : Equiv.Perm (Fin 3) → ℚ))).symm
    exact ⟨fun h x hx => by rw [Subgroup.mem_bot.1 hx]; exact h,
      fun h => h 1 (Subgroup.mem_bot.2 rfl)⟩

/-- The constant group scheme of `S₃` is not its own centre. -/
theorem not_isCentreInclusion_id_perm_three :
    ¬ IsCentreInclusion (BialgHom.id ℚ S3Functions) := fun h => by
  refine HopfAlgebra.CenterSanity.not_center_perm_three_top ?_
  rw [HopfPoint.Constant.vanishingIdeal_top]
  have e : RingHom.ker ((BialgHom.id ℚ S3Functions :
    S3Functions →ₐc[ℚ] S3Functions) : S3Functions →ₐ[ℚ] S3Functions) = ⊥ :=
      le_antisymm (fun x hx => hx) bot_le
  exact e ▸ h.2

end Constant

section Torus

/-- The trivial subgroup of `𝔾ₘ` is not its centre. -/
theorem not_isCentreInclusion_counit_gm :
    ¬ IsCentreInclusion (Bialgebra.counitBialgHom ℚ ℚ[T;T⁻¹]) := fun h =>
  HopfAlgebra.CenterSanity.not_center_gm_ker_counit h.2

/-- The map `T ↦ T²`, with zero kernel, is not the inclusion of the centre of `𝔾ₘ`: it is a
double cover. -/
theorem not_isCentreInclusion_square :
    ¬ IsCentreInclusion (AddMonoidAlgebra.mapDomainBialgHom ℚ
      (AddMonoidHom.mulLeft (2 : ℤ)) : ℚ[T;T⁻¹] →ₐc[ℚ] ℚ[T;T⁻¹]) := fun h => by
  obtain ⟨f, hf⟩ := h.1 (LaurentPolynomial.T 1)
  have h₁ := congrArg (fun g : ℚ[T;T⁻¹] => g.coeff 1) hf
  simp only [LaurentPolynomial.T] at h₁
  erw [Finsupp.mapDomain_of_notMem_range _ _ (by rintro ⟨n, hn⟩; simp at hn; omega)] at h₁
  simp at h₁

end Torus

/-! ## Multiplication by the centre -/

variable {Hz : Type u} [CommRing Hz] [HopfAlgebra k Hz] {i : H →ₐc[k] Hz}

/-- On the centre multiplication is the inclusion, and with `1` it changes nothing. -/
theorem centreMultiplication_one (hi : IsCentreInclusion i) (R : CommAlgCat.{u} k)
    (g : HopfAlgebra.Points k H R) (z : HopfAlgebra.Points k Hz R) :
    (centreMultiplication hi).app R ((1, z) : HopfAlgebra.Points k H R × _) =
        restrictPoints k i R z ∧
      (centreMultiplication hi).app R ((g, 1) : _ × HopfAlgebra.Points k Hz R) = g :=
  ⟨one_mul _, (congrArg (g * ·) (map_one (restrictPoints k i R))).trans (mul_one g)⟩

/-! ## The action of the centre -/

section Values

/-- An action of a prestack on another, over the algebras. -/
abbrev Action (W V : Prestack k) : Type (u + 1) :=
  Over.mk (pullback.fst W.proj V.proj ≫ W.proj) ⟶ W.obj

variable {W V : Prestack k} (m : Action W V) {T T' : Over (animatedAlgebras k : SSet.{u + 1})}

/-- The value of an action at families of points over the same algebras. -/
def act (x : T ⟶ W.obj) (z : T ⟶ V.obj) : T ⟶ W.obj :=
  Over.homMk (V := Over.mk (pullback.fst W.proj V.proj ≫ W.proj))
    (pullback.lift x.left z.left ((Over.w x).trans (Over.w z).symm))
    ((pullback.lift_fst_assoc _ _ _ _).trans (Over.w x)) ≫ m

/-- Its values are taken pointwise. -/
theorem comp_act (f : T' ⟶ T) (x : T ⟶ W.obj) (z : T ⟶ V.obj) :
    f ≫ act m x z = act m (f ≫ x) (f ≫ z) :=
  (Category.assoc _ _ _).symm.trans (congrArg (· ≫ m) (Over.OverMorphism.ext (pullback.hom_ext
    ((Category.assoc _ _ _).trans ((congrArg (f.left ≫ ·) (pullback.lift_fst _ _ _)).trans
      (pullback.lift_fst _ _ _).symm))
    ((Category.assoc _ _ _).trans ((congrArg (f.left ≫ ·) (pullback.lift_snd _ _ _)).trans
      (pullback.lift_snd _ _ _).symm)))))

/-- Equivalent families have equivalent values. -/
theorem act_congr {x x' : T ⟶ W.obj} {z z' : T ⟶ V.obj}
    (hx : AreNaturallyEquivalentOver W.proj x.left x'.left)
    (hz : AreNaturallyEquivalentOver V.proj z.left z'.left) :
    AreNaturallyEquivalentOver W.proj (act m x z).left (act m x' z').left := by
  have := animatedAlgebras.quasicategory k
  have := (show SSet.leftFibrations W.proj from W.property).innerFibration
  refine CatTransfer.areNaturallyEquivalentOver_comp_right m.left
    ((Over.w m).trans pullback.condition)
    (areNaturallyEquivalentOver_pairs (M := W.obj) (N := V.obj) W.property V.property ?_ ?_)
  · simpa only [Over.homMk_left, pullback.lift_fst] using hx
  · simpa only [Over.homMk_left, pullback.lift_snd] using hz

/-- The family of points with the values of `π`. -/
def constantFamily (π : Prestack.point k ⟶ V) (T : Over (animatedAlgebras k : SSet.{u + 1})) :
    T ⟶ V.obj :=
  Over.homMk (V := (Prestack.point k).obj) T.hom (Category.comp_id _) ≫ π.hom

/-- It has these values in every family. -/
theorem comp_constantFamily (π : Prestack.point k ⟶ V) (f : T' ⟶ T) :
    f ≫ constantFamily π T = constantFamily π T' :=
  (Category.assoc _ _ _).symm.trans (congrArg (· ≫ π.hom) (Over.OverMorphism.ext (Over.w f)))

end Values

section ClassifyingStack

variable {BG BZ : Prestack k} {η : classifyingPoints k H ⟶ BG.obj}
  {ηZ : classifyingPoints k Hz ⟶ BZ.obj}

/-- **The centre acts on the classifying stack, and in one way**: the actions are the maps that are
naturally equivalent to one of them. -/
theorem exists_isCentralAction_iff [CharZero k] (hη : IsClassifyingStack k H η)
    (hηZ : IsClassifyingStack k Hz ηZ) (hi : IsCentreInclusion i) :
    ∃ m : Over.mk (pullback.fst BG.proj BZ.proj ≫ BG.proj) ⟶ BG.obj,
      ∀ m' : Over.mk (pullback.fst BG.proj BZ.proj ≫ BG.proj) ⟶ BG.obj,
        IsCentralAction η ηZ hi m' ↔ AreNaturallyEquivalentOver BG.proj m'.left m.left := by
  obtain ⟨m, hm⟩ := SatakeTheory.exists_isCentralAction hi hη hηZ
  exact ⟨m, fun m' =>
    ⟨fun h => SatakeTheory.areNaturallyEquivalentOver_of_isCentralAction h hm,
      fun h => hm.of_areNaturallyEquivalentOver (CatTransfer.areNaturallyEquivalentOver_symm
        (SSet.leftFibrations.isCoCartesianFibration BG.property) h)⟩⟩

/-- The homomorphism to a product with two given components. -/
def homPair {K : CommAlgCat.{u} k ⥤ GrpCat.{u}} (a : K ⟶ affineGroupFunctor k H)
    (z : K ⟶ affineGroupFunctor k Hz) :
    K ⟶ groupProd (affineGroupFunctor k H) (affineGroupFunctor k Hz) where
  app R := GrpCat.ofHom ((a.app R).hom.prod (z.app R).hom)
  naturality _ _ f := GrpCat.hom_ext (MonoidHom.ext fun x => Prod.ext
    (ConcreteCategory.congr_hom (a.naturality f) x) (ConcreteCategory.congr_hom (z.naturality f) x))

section Laws

variable {hi : IsCentreInclusion i} {m : Action BG BZ}

/-- Trivial torsors go to those induced along a homomorphism. -/
abbrev induced {K K' : CommAlgCat.{u} k ⥤ GrpCat.{u}} (a : K ⟶ K') :
    (ClassicalPrestack.classifying K).animatedPoints ⟶
      (ClassicalPrestack.classifying K').animatedPoints :=
  ClassicalPrestack.animatedPointsMap (classifyingMap a)

/-- **The action multiplies**: torsors induced along homomorphisms `a` to the group and `z` to the
centre go to the torsor induced along `a · z`. -/
theorem act_induced (h : IsCentralAction η ηZ hi m) {K : CommAlgCat.{u} k ⥤ GrpCat.{u}}
    (a : K ⟶ affineGroupFunctor k H) (z : K ⟶ affineGroupFunctor k Hz) :
    AreNaturallyEquivalentOver BG.proj (act m (induced a ≫ η) (induced z ≫ ηZ)).left
      (induced (homPair a z ≫ centreMultiplication hi) ≫ η).left := by
  have e : induced (homPair a z) ≫ act m (induced productFst ≫ η) (induced productSnd ≫ ηZ) =
      act m (induced a ≫ η) (induced z ≫ ηZ) := comp_act m _ _ _
  rw [← e]
  exact CatTransfer.areNaturallyEquivalentOver_comp_left (induced (homPair a z)).left h.2.2

open LanglandsSpectral (groupProdFst groupProdSnd) in
/-- Maps to `pt/G` out of `pt/G × pt/Z × pt/Z` are determined by their values on trivial torsors. -/
theorem isLocalAlong_triples [CharZero k] (hη : IsClassifyingStack k H η)
    (hηZ : IsClassifyingStack k Hz ηZ) :
    SSet.IsLocalAlong (baseProd.lift (induced (groupProdFst (affineGroupFunctor k H)
        (LanglandsSpectral.groupProd (affineGroupFunctor k Hz) (affineGroupFunctor k Hz))) ≫ η)
      (induced (groupProdSnd _ _) ≫ baseProd.lift (induced (groupProdFst _ _) ≫ ηZ)
        (induced (groupProdSnd _ _) ≫ ηZ))) BG.obj := by
  let hE := SatakeTheory.AnimatedEquivalence.isEquivalence_toAnimated k
  let Z := affineGroupFunctor k Hz
  have hs : IsDerivedStack (baseProd BZ.obj BZ.obj) := by
    have h := isDerivedStack_pullback (S := (Prestack.point k).obj)
      (Over.homMk BZ.proj (Category.comp_id _)) hηZ.1 hηZ.2.1 (Prestack.point.isDerivedStack k)
      BZ.proj hηZ.1 ((Category.comp_id BZ.proj).symm ▸ hηZ.2.1)
    change IsDerivedStack (Over.mk (pullback.snd BZ.proj BZ.proj ≫ BZ.proj ≫ 𝟙 _)) at h
    rwa [Category.comp_id] at h
  exact (ClassicalPrestack.classifying _).isLocalAlong_pairs_of_isUniversalMapTo hE
    (fun _ => inferInstance) (LanglandsSpectral.isPullback_classifyingProd _ _) hη
    ⟨hs.1, hs, fun W hW hW' => (ClassicalPrestack.classifying
      Z).isLocalAlong_pairs_of_isUniversalMapTo hE (fun _ => inferInstance)
        (LanglandsSpectral.isPullback_classifyingProd Z Z) hηZ hηZ hW
        (fun Y hY => isDerivedStack_mappingFibration_of_isEquivalence hE hY hW') _
        (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)⟩ hη.1
    (fun Y hY => isDerivedStack_mappingFibration_of_isEquivalence hE hY hη.2.1) _
    (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)

/-- **Acting twice is acting by the product**: the multiplication `μ` of `pt/Z` is the action of `Z`
as its own centre. -/
theorem act_act [CharZero k] (h : IsCentralAction η ηZ hi m)
    {hz : IsCentreInclusion (BialgHom.id k Hz)} {μ : Action BZ BZ} (hμ : IsCentralAction ηZ ηZ hz μ)
    {T : Over (animatedAlgebras k : SSet.{u + 1})} (x : T ⟶ BG.obj) (z z' : T ⟶ BZ.obj) :
    AreNaturallyEquivalentOver BG.proj (act m (act m x z) z').left (act m x (act μ z z')).left := by
  let G := affineGroupFunctor k H
  let Z := affineGroupFunctor k Hz
  have hBG := SSet.leftFibrations.isCoCartesianFibration BG.property
  have := (show SSet.leftFibrations BG.proj from BG.property).innerFibration
  have := (show SSet.leftFibrations BZ.proj from BZ.property).innerFibration
  let a : LanglandsSpectral.groupProd G (LanglandsSpectral.groupProd Z Z) ⟶ G :=
    LanglandsSpectral.groupProdFst _ _
  let b : LanglandsSpectral.groupProd G (LanglandsSpectral.groupProd Z Z) ⟶ Z :=
    LanglandsSpectral.groupProdSnd _ _ ≫ LanglandsSpectral.groupProdFst _ _
  let c : LanglandsSpectral.groupProd G (LanglandsSpectral.groupProd Z Z) ⟶ Z :=
    LanglandsSpectral.groupProdSnd _ _ ≫ LanglandsSpectral.groupProdSnd _ _
  let p := baseProd.fst BG.obj (baseProd BZ.obj BZ.obj)
  let s := baseProd.snd BG.obj (baseProd BZ.obj BZ.obj)
  let q := s ≫ baseProd.fst BZ.obj BZ.obj
  let r := s ≫ baseProd.snd BZ.obj BZ.obj
  have key : AreNaturallyEquivalentOver BG.proj (act m (act m p q) r).left
      (act m p (act μ q r)).left := by
    refine (isLocalAlong_triples h.1 h.2.1).areNaturallyEquivalentOver h.1.1 ?_
    simp only [comp_act]
    rw [show _ ≫ p = induced a ≫ η from baseProd.lift_fst _ _,
      show _ ≫ q = induced b ≫ ηZ from ?_, show _ ≫ r = induced c ≫ ηZ from ?_]
    · have e : homPair (homPair a b ≫ centreMultiplication hi) c ≫ centreMultiplication hi =
          homPair a (homPair b c ≫ centreMultiplication hz) ≫ centreMultiplication hi := by
        refine NatTrans.ext (funext fun R => GrpCat.hom_ext (MonoidHom.ext fun x => ?_))
        refine (mul_assoc ((a.app R).hom x) (restrictPoints k i R ((b.app R).hom x)) _).trans ?_
        exact congrArg ((a.app R).hom x * ·) (map_mul (restrictPoints k i R) _ _).symm
      have e₁ := act_congr m (act_induced h a b)
        (CatTransfer.areNaturallyEquivalentOver_rfl (induced c ≫ ηZ).left)
      have e₂ := act_induced h (homPair a b ≫ centreMultiplication hi) c
      have e₃ := act_congr m (CatTransfer.areNaturallyEquivalentOver_rfl (induced a ≫ η).left)
        (act_induced hμ b c)
      have e₄ := act_induced h a (homPair b c ≫ centreMultiplication hz)
      rw [← e] at e₄
      exact CatTransfer.areNaturallyEquivalentOver_trans hBG
        (CatTransfer.areNaturallyEquivalentOver_trans hBG e₁ e₂)
        (CatTransfer.areNaturallyEquivalentOver_symm hBG
          (CatTransfer.areNaturallyEquivalentOver_trans hBG e₃ e₄))
    · refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (baseProd.lift_snd _ _)).trans ?_)
      exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (baseProd.lift_snd _ _))
    · refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (baseProd.lift_snd _ _)).trans ?_)
      exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (baseProd.lift_fst _ _))
  let t := baseProd.lift x (baseProd.lift z z')
  have hq : t ≫ q = z := (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) (baseProd.lift_snd _ _)).trans (baseProd.lift_fst _ _))
  have hr : t ≫ r = z' := (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) (baseProd.lift_snd _ _)).trans (baseProd.lift_snd _ _))
  have h₁ := CatTransfer.areNaturallyEquivalentOver_comp_left t.left key
  rw [← Over.comp_left, ← Over.comp_left] at h₁
  simpa only [comp_act, hq, hr, show t ≫ p = x from baseProd.lift_fst _ _] using h₁

open ClassifyingStackSanity ClassicalPrestack in
/-- The trivial torsor is induced along the trivial homomorphism. -/
theorem constantFamily_trivialTorsor [CharZero k] {π : Prestack.point k ⟶ BZ}
    (hπ : IsTrivialTorsorPoint k Hz ηZ π) (K : CommAlgCat.{u} k ⥤ GrpCat.{u}) :
    AreNaturallyEquivalentOver BZ.proj (constantFamily π (classifying K).animatedPoints).left
      (induced (groupOne (affineGroupFunctor k Hz) : K ⟶ _) ≫ ηZ).left := by
  let E := affineGroupFunctor k k
  let t : ActedFunctor.QuotientPoint (ActedFunctor.point E) := ⟨CommAlgCat.of k k, PUnit.unit⟩
  have hE (R : CommAlgCat.{u} k) : Subsingleton (E.obj R) :=
    ⟨fun f g => Units.ext (WithConv.ofConv_injective (Subsingleton.elim (α := k →ₐ[k] R) _ _))⟩
  have ht : IsInitial t := IsInitial.ofUniqueHom
    (fun a => ⟨CommAlgCat.ofHom (Algebra.ofId k a.base), 1, rfl⟩)
    fun a f => ActedFunctor.QuotientPoint.Hom.ext (CommAlgCat.hom_ext (Subsingleton.elim _ _))
      ((hE a.base).elim _ _)
  let j : (classifying E).animatedPoints ⟶ BZ.obj := induced (groupOne _) ≫ ηZ
  have h : AreNaturallyEquivalentOver BZ.proj (constantFamily π (classifying E).animatedPoints).left
      j.left := by
    refine SSet.leftFibrations.areNaturallyEquivalentOver_of_vertex BZ.property
      (ComposableArrows.mk₀ t) (leftAnodyne_const_of_isInitial ht)
        ((Over.w _).trans (Over.w _).symm) ?_
    obtain ⟨e, he⟩ := exists_edge_of_isTrivialTorsorPoint Hz hπ
      ((induced (groupOne (affineGroupFunctor k Hz) : E ⟶ _)).left.app (op ⦋0⦌)
        (ComposableArrows.mk₀ t))
    exact SSet.leftFibrations.areNaturallyEquivalentOver_of_edges BZ.property e (SSet.Edge.id _)
      (he.trans (SSet.σ_naturality_apply _ _ _).symm)
  rw [← comp_constantFamily π (induced (groupOne E : K ⟶ E))]
  exact CatTransfer.areNaturallyEquivalentOver_comp_left (induced (groupOne E : K ⟶ E)).left h

open ClassicalPrestack in
/-- **The trivial torsor acts as the identity.** -/
theorem act_trivialTorsor [CharZero k] (h : IsCentralAction η ηZ hi m)
    {π : Prestack.point k ⟶ BZ} (hπ : IsTrivialTorsorPoint k Hz ηZ π)
    {T : Over (animatedAlgebras k : SSet.{u + 1})} (x : T ⟶ BG.obj) :
    AreNaturallyEquivalentOver BG.proj (act m x (constantFamily π T)).left x.left := by
  have hBG := SSet.leftFibrations.isCoCartesianFibration BG.property
  have := (show SSet.leftFibrations BG.proj from BG.property).innerFibration
  have key : AreNaturallyEquivalentOver BG.proj (act m (𝟙 BG.obj) (constantFamily π _)).left
      (𝟙 BG.obj : BG.obj ⟶ BG.obj).left := by
    refine (h.1.2.2 BG.obj h.1.1 h.1.2.1).areNaturallyEquivalentOver h.1.1 ?_
    rw [comp_act, Category.comp_id, comp_constantFamily]
    refine CatTransfer.areNaturallyEquivalentOver_trans hBG
      (act_congr m (CatTransfer.areNaturallyEquivalentOver_rfl η.left)
        (constantFamily_trivialTorsor hπ _)) ?_
    have e := act_induced h (𝟙 _) (groupOne _)
    rwa [show homPair (𝟙 _) (groupOne _) ≫ centreMultiplication hi = 𝟙 _ from
      NatTrans.ext (funext fun R => GrpCat.hom_ext (MonoidHom.ext fun g =>
        (centreMultiplication_one hi R g 1).2))] at e
  have e := CatTransfer.areNaturallyEquivalentOver_comp_left x.left key
  rwa [← Over.comp_left, ← Over.comp_left, comp_act, Category.comp_id, comp_constantFamily] at e

open ClassicalPrestack in
/-- **`pt/Z` has inverses** for its multiplication `μ`, the action of `Z` as its own centre. -/
theorem exists_act_inverse [CharZero k] {hz : IsCentreInclusion (BialgHom.id k Hz)}
    {μ : Action BZ BZ} (hμ : IsCentralAction ηZ ηZ hz μ) {π : Prestack.point k ⟶ BZ}
    (hπ : IsTrivialTorsorPoint k Hz ηZ π) :
    ∃ ν : BZ.obj ⟶ BZ.obj, ∀ {T : Over (animatedAlgebras k : SSet.{u + 1})} (z : T ⟶ BZ.obj),
      AreNaturallyEquivalentOver BZ.proj (act μ z (z ≫ ν)).left (constantFamily π T).left := by
  have hBZ := SSet.leftFibrations.isCoCartesianFibration BZ.property
  have := (show SSet.leftFibrations BZ.proj from BZ.property).innerFibration
  let Z := affineGroupFunctor k Hz
  let inv : Z ⟶ Z :=
    { app := fun R => GrpCat.ofHom (MonoidHom.mk' (fun z : HopfAlgebra.Points k Hz R => z⁻¹)
        fun a b => (mul_inv_rev a b).trans (hz.commute R b⁻¹ a⁻¹).eq)
      naturality := fun _ _ f => GrpCat.hom_ext (MonoidHom.ext fun z =>
        (map_inv (Z.map f).hom z).symm) }
  obtain ⟨ν, hν⟩ := (hμ.1.2.2 BZ.obj hμ.1.1 hμ.1.2.1).exists_comp_areNaturallyEquivalentOver
    hμ.1.1 (induced inv ≫ ηZ)
  refine ⟨ν, fun {T} z => ?_⟩
  have key : AreNaturallyEquivalentOver BZ.proj (act μ (𝟙 BZ.obj) ν).left
      (constantFamily π BZ.obj).left := by
    refine (hμ.1.2.2 BZ.obj hμ.1.1 hμ.1.2.1).areNaturallyEquivalentOver hμ.1.1 ?_
    rw [comp_act, Category.comp_id, comp_constantFamily]
    have e := act_induced hμ (𝟙 _) inv
    rw [show homPair (𝟙 _) inv ≫ centreMultiplication hz = groupOne _ from
      NatTrans.ext (funext fun R => GrpCat.hom_ext (MonoidHom.ext fun z =>
        mul_inv_cancel (z : HopfAlgebra.Points k Hz R)))] at e
    exact CatTransfer.areNaturallyEquivalentOver_trans hBZ
      (act_congr μ (CatTransfer.areNaturallyEquivalentOver_rfl ηZ.left) hν)
      (CatTransfer.areNaturallyEquivalentOver_trans hBZ e
        (CatTransfer.areNaturallyEquivalentOver_symm hBZ (constantFamily_trivialTorsor hπ _)))
  have e := CatTransfer.areNaturallyEquivalentOver_comp_left z.left key
  rwa [← Over.comp_left, ← Over.comp_left, comp_act, Category.comp_id, comp_constantFamily] at e

end Laws

/-- A classifying stack of an algebraic group tells homomorphisms to the group apart: if two of them
become equivalent in it, a point that one of them sends to `1` goes to `1` under the other. -/
theorem eq_one_of_areNaturallyEquivalent [CharZero k] [Algebra.FiniteType k H]
    {K : CommAlgCat.{u} k ⥤ GrpCat.{u}} {a b : K ⟶ affineGroupFunctor k H}
    (hη : IsClassifyingStack k H η) (h : AreNaturallyEquivalent
      ((ClassicalPrestack.animatedPointsMap (classifyingMap a)).left ≫ η.left)
      ((ClassicalPrestack.animatedPointsMap (classifyingMap b)).left ≫ η.left))
    {R : CommAlgCat.{u} k} {x : K.obj R} (hx : a.app R x = 1) : b.app R x = 1 := by
  let o : ActedFunctor.QuotientPoint (ActedFunctor.point K) := ⟨R, PUnit.unit⟩
  let f : o ⟶ o := ⟨𝟙 _, x, rfl⟩
  exact congrArg ActedFunctor.QuotientPoint.Hom.elem (map_eq_id_of_areNaturallyEquivalent hη
    (α := (classifyingMap a).toFunctor) (β := (classifyingMap b).toFunctor) h (φ := f)
      (ActedFunctor.QuotientPoint.Hom.ext rfl hx))

/-- For an algebraic group whose centre has a point other than `1` the projection is not the action
of the centre. -/
theorem not_isCentralAction_fst [CharZero k] [Algebra.FiniteType k H] (hi : IsCentreInclusion i)
    (R : CommAlgCat.{u} k) (z : HopfAlgebra.Points k Hz R) (hz : z ≠ 1) :
    ¬ IsCentralAction η ηZ hi (Over.homMk (pullback.fst _ _) rfl) := fun h => by
  have h₁ : AreNaturallyEquivalentOver BG.proj (classifyingPair η ηZ ≫ pullback.fst _ _) _ :=
    h.2.2
  rw [classifyingPair, pullback.lift_fst] at h₁
  refine hz (restrictPoints_injective hi R
    (((one_mul _).symm.trans ?_).trans (map_one _).symm))
  exact eq_one_of_areNaturallyEquivalent h.1 (a := productFst) (b := centreMultiplication hi)
    (CatTransfer.areNaturallyEquivalent_of_areNaturallyEquivalentOver h₁)
    (x := ((1, z) : HopfAlgebra.Points k H R × HopfAlgebra.Points k Hz R)) rfl

/-- For a group with trivial centre the projection is the action of the centre. -/
theorem isCentralAction_fst (hη : IsClassifyingStack k H η) (hηZ : IsClassifyingStack k Hz ηZ)
    (hi : IsCentreInclusion i)
    (h : ∀ (R : CommAlgCat.{u} k) (z : HopfAlgebra.Points k Hz R), z = 1) :
    IsCentralAction η ηZ hi (Over.homMk (pullback.fst _ _) rfl) := by
  have hmul : centreMultiplication hi = productFst := by
    refine NatTrans.ext (funext fun R => GrpCat.hom_ext (MonoidHom.ext
      fun (p : HopfAlgebra.Points k H R × HopfAlgebra.Points k Hz R) => ?_))
    exact (congrArg (fun z => p.1 * restrictPoints k i R z) (h R p.2)).trans
      ((congrArg (p.1 * ·) (map_one _)).trans (mul_one p.1))
  have := (show SSet.leftFibrations BG.proj from BG.property).innerFibration
  refine ⟨hη, hηZ, ?_⟩
  change AreNaturallyEquivalentOver BG.proj (classifyingPair η ηZ ≫ pullback.fst _ _) _
  rw [hmul, classifyingPair, pullback.lift_fst]
  exact CatTransfer.areNaturallyEquivalentOver_rfl _

/-- On a prestack with at most one point over each algebra, as the terminal one, there is no action
of the centre of an algebraic group other than the trivial one. -/
theorem not_isCentralAction_of_mono [CharZero k] [Algebra.FiniteType k H] [Mono BG.proj]
    (R : CommAlgCat.{u} k) (g : HopfAlgebra.Points k H R) (hg : g ≠ 1) (hi : IsCentreInclusion i)
    (m : Over.mk (pullback.fst BG.proj BZ.proj ≫ BG.proj) ⟶ BG.obj) :
    ¬ IsCentralAction η ηZ hi m := fun h => by
  have := (show SSet.leftFibrations BG.proj from BG.property).innerFibration
  let one : affineGroupFunctor k H ⟶ affineGroupFunctor k H :=
    { app := fun _ => GrpCat.ofHom 1
      naturality := fun _ _ f => GrpCat.hom_ext (MonoidHom.ext fun _ =>
        (map_one ((affineGroupFunctor k H).map f).hom).symm) }
  refine hg (eq_one_of_areNaturallyEquivalent h.1 (a := one) (b := 𝟙 _) ?_ (x := g) rfl)
  have e : (ClassicalPrestack.animatedPointsMap (classifyingMap one)).left ≫ η.left =
      (ClassicalPrestack.animatedPointsMap (classifyingMap (𝟙 _))).left ≫ η.left := by
    exact (cancel_mono BG.proj).1 ((Over.w (ClassicalPrestack.animatedPointsMap
      (classifyingMap one) ≫ η)).trans (Over.w (ClassicalPrestack.animatedPointsMap
        (classifyingMap (𝟙 (affineGroupFunctor k H))) ≫ η)).symm)
  rw [e]
  exact CatTransfer.areNaturallyEquivalent_of_areNaturallyEquivalentOver
    (CatTransfer.areNaturallyEquivalentOver_rfl (q := BG.proj) _)

end ClassifyingStack

/-- `𝔾ₘ` acts on the classifying stack of `GL₂` through the scalar matrices, and not by the
projection. -/
theorem exists_isCentralAction_glTwo (k : Type u) [Field k] [CharZero k] :
    ∃ (BG BZ : Prestack k) (η : classifyingPoints k (GLTwo k) ⟶ BG.obj)
      (ηZ : classifyingPoints k k[T;T⁻¹] ⟶ BZ.obj),
      (∃ m, IsCentralAction η ηZ (isCentreInclusion_glTwo k) m) ∧
        ¬ IsCentralAction η ηZ (isCentreInclusion_glTwo k) (Over.homMk (pullback.fst _ _) rfl) := by
  have : Algebra.FiniteType k (GLTwo k) :=
    have : Algebra.FinitePresentation (MvPolynomial (Fin 2 × Fin 2) k) (GLTwo k) :=
      IsLocalization.Away.finitePresentation (GLTwo.det k)
    Algebra.FiniteType.trans
      (inferInstance : Algebra.FiniteType k (MvPolynomial (Fin 2 × Fin 2) k)) inferInstance
  obtain ⟨BG, η, -, hη, -⟩ := exists_classifyingStack_point k (GLTwo k)
    (SatakeTheory.AnimatedEquivalence.isEquivalence_toAnimated k)
  obtain ⟨BZ, ηZ, -, hηZ, -⟩ := exists_classifyingStack_point k k[T;T⁻¹]
    (SatakeTheory.AnimatedEquivalence.isEquivalence_toAnimated k)
  refine ⟨BG, BZ, η, ηZ, SatakeTheory.exists_isCentralAction _ hη hηZ, ?_⟩
  refine not_isCentralAction_fst _ (CommAlgCat.of k k[T;T⁻¹])
    (HopfAlgebra.Points.ofAlgHom k k[T;T⁻¹] (AlgHom.id k _)) fun h => ?_
  have hT := congrArg (fun p : HopfAlgebra.Points k k[T;T⁻¹] k[T;T⁻¹] =>
    p.1.ofConv (LaurentPolynomial.T 1)) h
  simp [HopfAlgebra.Points.ofAlgHom, HopfAlgebra.pointsMap, HopfAlgebra.universalPoint,
    AlgHom.convOne_def] at hT
  rw [← LaurentPolynomial.T_zero] at hT
  exact one_ne_zero ((AddMonoidAlgebra.single_left_inj (one_ne_zero (α := k))).1 hT)

/-- The constant group of `S₃`, whose centre is trivial, has the projection as this action. -/
theorem isCentralAction_fst_perm_three {BG BZ : Prestack ℚ}
    {η : classifyingPoints ℚ S3Functions ⟶ BG.obj} {ηZ : classifyingPoints ℚ ℚ ⟶ BZ.obj}
    (hη : IsClassifyingStack ℚ S3Functions η) (hηZ : IsClassifyingStack ℚ ℚ ηZ) :
    IsCentralAction η ηZ isCentreInclusion_counit_perm_three
      (Over.homMk (pullback.fst _ _) rfl) :=
  isCentralAction_fst hη hηZ _ fun _ _ =>
    Units.ext (WithConv.ofConv_injective (Subsingleton.elim (α := ℚ →ₐ[ℚ] _) _ _))

/-! ## The twist -/

section TrivialAction

variable (X : Over (Spec (CommRingCat.of k))) {W V : Prestack k} {S : SSet.{u + 1}}
  (q : S ⟶ animatedAlgebras k) (N : Over S) (c : N.left ⟶ (schemeDeRham X).points)
  (hc : c ≫ (schemeDeRham X).proj = N.hom ≫ q) (τ : schemeDeRham X ⟶ V)

/-- The trivial action twists nothing. -/
theorem localSystemTwist_fst :
    localSystemTwist X (W := W) (Over.homMk (pullback.fst W.proj V.proj) rfl) τ q N c hc = 𝟙 _ := by
  refine Over.OverMorphism.ext (NatTrans.ext (funext fun n =>
    ConcreteCategory.hom_ext _ _ fun x => ?_))
  refine congrArg (fun f => (⟨(x : MappingSimplex N ((Over.pullback q).obj W.obj) n).base, f⟩ :
    MappingSimplex N ((Over.pullback q).obj W.obj) n))
      (Over.OverMorphism.ext (pullback.hom_ext ?_ ?_))
  · simp only [twistAt, Over.homMk_left, Over.comp_left, Category.assoc]
    erw [pullback.lift_fst, pullback.lift_fst, pullback.lift_fst_assoc]
  · simp only [twistAt, Over.homMk_left, Over.comp_left, Category.assoc]
    erw [pullback.lift_snd, pullback.lift_fst_assoc]
    rfl

end TrivialAction

variable (X : Over (Spec (CommRingCat.of k))) {W V : Prestack k} (m : Action W V)
  (τ : schemeDeRham X ⟶ V)

/-- The action of the value of a local system at a point of the curve. -/
def actAt : pullback W.proj (schemeDeRham X).proj ⟶ W.points :=
  pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ Prestack.Hom.points τ)
    (by rw [Category.assoc, Prestack.Hom.points_proj]; exact pullback.condition) ≫ m.left

/-- The action keeps the algebra. -/
theorem actAt_proj : actAt X m τ ≫ W.proj = pullback.snd _ _ ≫ (schemeDeRham X).proj :=
  (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Over.w m)).trans
    ((pullback.lift_fst_assoc _ _ _ _).trans pullback.condition))

variable {S : SSet.{u + 1}} (q : S ⟶ animatedAlgebras k) (N : Over S)

/-- The `n`-simplices of the maps from the neighbourhoods to a prestack. -/
abbrev Maps (W : Prestack k) (n : ℕ) : Type (u + 1) :=
  MappingSimplex N ((Over.pullback q).obj W.obj) (op ⦋n⦌)

variable {q N} {n : ℕ}

/-- The value of a map at a simplex of its neighbourhood. -/
def valueAt (x : Maps q N W n) (z : (Δ[n] : SSet.{u + 1}) ⟶ N.left) (hz : z ≫ N.hom = x.base) :
    (Δ[n] : SSet.{u + 1}) ⟶ W.points :=
  SSet.yonedaEquiv.symm ((pullback.fst W.proj q).app _ (mappingFibration.evalSimplex x z hz))

variable {c : N.left ⟶ (schemeDeRham X).points} (hc : c ≫ (schemeDeRham X).proj = N.hom ≫ q)

/-- The twisted map. -/
def twisted (x : Maps q N W n) : Maps q N W n :=
  (localSystemTwist X m τ q N c hc).left.app _ x

/-- At each point of a neighbourhood the value of the twisted map is the value of the map, acted on
by the value of the local system at the point of the curve below. -/
theorem valueAt_twisted (x : Maps q N W n) (z : (Δ[n] : SSet.{u + 1}) ⟶ N.left)
    (hz : z ≫ N.hom = x.base) :
    ∃ h, valueAt (twisted X m τ hc x) z hz =
      pullback.lift (valueAt x z hz) (z ≫ c) h ≫ actAt X m τ := by
  obtain ⟨h, e⟩ := LanglandsTheory.evalSimplex_localSystemTwist X m τ q N c hc x z hz
  have h' : valueAt x z hz ≫ W.proj = (z ≫ c) ≫ (schemeDeRham X).proj := by
    refine h.trans ?_
    simp only [Category.assoc, Prestack.Hom.points_proj]
  refine ⟨h', ?_⟩
  refine (congrArg SSet.yonedaEquiv.symm e).trans (SSet.yonedaEquiv.injective ?_)
  refine (Equiv.apply_symm_apply _ _).trans (Eq.trans (SSet.yonedaEquiv_comp _ _).symm
    (congrArg SSet.yonedaEquiv ?_))
  refine (congrArg (· ≫ m.left) (pullback.hom_ext ?_ ?_)).trans (Category.assoc _ _ _)
  · rw [pullback.lift_fst, Category.assoc, pullback.lift_fst, pullback.lift_fst]
    rfl
  · rw [pullback.lift_snd, Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc,
      Category.assoc]

/-- The twists compose as the actions do: if acting by the value of `τ` and then by that of `τ'` is
acting by that of `τ''`, then twisting by `τ` and then by `τ'` is twisting by `τ''`. -/
theorem localSystemTwist_comp (τ' τ'' : schemeDeRham X ⟶ V)
    (h : pullback.lift (actAt X m τ) (pullback.snd _ _) (actAt_proj X m τ) ≫ actAt X m τ' =
      actAt X m τ'') :
    localSystemTwist X m τ q N c hc ≫ localSystemTwist X m τ' q N c hc =
      localSystemTwist X m τ'' q N c hc := by
  refine (LanglandsTheory.postcompAt_comp _ _).trans
    (congrArg mappingFibration.postcompAt (Over.OverMorphism.ext (pullback.hom_ext ?_ ?_)))
  · let w := pullback.fst ((Over.pullback q).obj W.obj).hom N.hom ≫ pullback.fst W.proj q
    let x := pullback.snd ((Over.pullback q).obj W.obj).hom N.hom ≫ c
    have e : w ≫ W.proj = x ≫ (schemeDeRham X).proj := by
      simp only [w, x, Category.assoc, hc, pullback.condition]
      exact pullback.condition_assoc _
    have hT : ∀ σ : schemeDeRham X ⟶ V, (twistAt X m σ q N c hc).left ≫ pullback.fst _ _ =
        pullback.lift w x e ≫ actAt X m σ := fun σ =>
      (pullback.lift_fst _ _ _).trans ((congrArg (· ≫ m.left) (pullback.hom_ext
        ((pullback.lift_fst _ _ _).trans ((Category.assoc _ _ _).trans
          ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans (pullback.lift_fst _ _ _))).symm)
        ((pullback.lift_snd _ _ _).trans ((Category.assoc _ _ _).trans
          ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans
            ((pullback.lift_snd_assoc _ _ _ _).trans (Category.assoc _ _ _)))).symm))).trans
      (Category.assoc _ _ _))
    refine Eq.trans ?_ ((congrArg (pullback.lift w x e ≫ ·) h).trans (hT τ'').symm)
    refine ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (hT τ'))).trans
      ((Category.assoc _ _ _).symm.trans (Eq.trans ?_ (Category.assoc _ _ _)))
    refine congrArg (· ≫ actAt X m τ') (pullback.hom_ext ?_ ?_)
    · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans ?_)
      refine Eq.trans ?_ ((Category.assoc _ _ _).trans
        (congrArg (_ ≫ ·) (pullback.lift_fst _ _ _))).symm
      exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (pullback.lift_fst _ _ _))).trans
        (hT τ)
    · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans ?_)
      refine Eq.trans ?_ ((Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans (pullback.lift_snd _ _ _))).symm
      exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (pullback.lift_snd _ _ _))
  · refine ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (pullback.lift_snd _ _ _))).trans ?_
    exact (Over.w (LanglandsTheory.moveWithPoint _)).trans (pullback.lift_snd _ _ _).symm

/-! ## The centre acting on the classifying prestack -/

variable (k H) in
/-- Multiplication of bundles under a commutative group. -/
def multiplication [Coalgebra.IsCocomm k H] :
    Action (reducedClassifying k H) (reducedClassifying k H) :=
  LanglandsTheory.CentralProduct.productAction fun R a b =>
    IsCentreInclusion.commute (isCentreInclusion_id (H := H)) R a b

/-- On trivial torsors it is multiplication in the group, its own centre. -/
theorem classifyingPair_multiplication [Coalgebra.IsCocomm k H] :
    classifyingPair (toReducedClassifying k H) (toReducedClassifying k H) ≫
        (multiplication k H).left =
      (ClassicalPrestack.animatedPointsMap
        (classifyingMap (centreMultiplication (isCentreInclusion_id (H := H))))).left ≫
          (toReducedClassifying k H).left :=
  LanglandsTheory.CentralProduct.classifyingPair_productAction _

/-- The group element along an edge of the classifying prestack, with its algebra. -/
def automorphismAt (w : (Δ[1] : SSet.{u + 1}) ⟶ (reducedClassifying k H).points) :
    Σ R : CommAlgCat.{u} k, HopfAlgebra.Points k H R :=
  let a : ComposableArrows (ActedFunctor.QuotientPoint
      (ActedFunctor.point (affineGroupFunctor k H))) 1 :=
    SSet.yonedaEquiv (w ≫ Subfunctor.ι _ ≫ CartesianMonoidalCategory.fst _ _)
  ⟨(a.obj 1).base, (a.map' 0 1).elem⟩

/-- Along each edge of a neighbourhood the twist multiplies the automorphism of a bundle by that of
the local system there. -/
theorem automorphismAt_twisted [Coalgebra.IsCocomm k H]
    (τ : schemeDeRham X ⟶ reducedClassifying k H) (x : Maps q N (reducedClassifying k H) 1)
    (z : (Δ[1] : SSet.{u + 1}) ⟶ N.left) (hz : z ≫ N.hom = x.base) :
    ∃ (R : CommAlgCat.{u} k) (g h : HopfAlgebra.Points k H R),
      automorphismAt (valueAt x z hz) = ⟨R, g⟩ ∧
      automorphismAt (z ≫ c ≫ Prestack.Hom.points τ) = ⟨R, h⟩ ∧
      automorphismAt (valueAt (twisted X (multiplication k H) τ hc x) z hz) = ⟨R, g * h⟩ := by
  obtain ⟨e, he⟩ := valueAt_twisted X (multiplication k H) τ hc x z hz
  obtain ⟨R, a, b, ha, hb, hab⟩ := LanglandsTheory.CentralProduct.exists_edgeElement_mul
    (fun R a b => IsCentreInclusion.commute (isCentreInclusion_id (H := H)) R a b)
      (pullback.lift _ _ e ≫ pullback.lift (pullback.fst _ _)
        (pullback.snd _ _ ≫ Prestack.Hom.points τ)
        (by rw [Category.assoc, Prestack.Hom.points_proj]; exact pullback.condition))
  refine ⟨R, a, b, Eq.trans ?_ ha, Eq.trans ?_ hb, (congrArg automorphismAt
    (he.trans (Category.assoc _ _ _).symm)).trans hab⟩
  · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst]
    rfl
  · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc, Category.assoc]
    rfl

omit hc in
/-- A map of the whole curve restricts to the neighbourhoods over a simplex. -/
theorem exists_valueAt (hc : c ≫ (schemeDeRham X).proj = N.hom ≫ q) (g : schemeDeRham X ⟶ W)
    (σ : (Δ[n] : SSet.{u + 1}) ⟶ S) :
    ∃ (x : Maps q N W n) (h : x.base = σ), ∀ (z : (Δ[n] : SSet.{u + 1}) ⟶ N.left)
      (hz : z ≫ N.hom = σ), valueAt x z (hz.trans h.symm) = z ≫ c ≫ Prestack.Hom.points g := by
  refine ⟨MappingSimplex.mk σ (Over.homMk (pullback.lift (pullback.snd _ _ ≫ c ≫
    Prestack.Hom.points g) (pullback.snd _ _ ≫ N.hom) ?_) (pullback.lift_snd _ _ _)), rfl,
    fun z hz => ?_⟩
  · simp only [Category.assoc]
    exact congrArg (_ ≫ ·) ((congrArg (c ≫ ·) (Prestack.Hom.points_proj g)).trans hc)
  · refine SSet.yonedaEquiv.injective ((Equiv.apply_symm_apply _ _).trans
      ((SSet.yonedaEquiv_comp _ _).symm.trans (congrArg SSet.yonedaEquiv ?_)))
    simp only [Category.assoc]
    refine (congrArg (fun t => _ ≫ _ ≫ t) (pullback.lift_fst _ _ _)).trans ?_
    refine (congrArg (_ ≫ ·) (pullback.lift_snd_assoc _ _ _ _)).trans ?_
    exact pullback.lift_snd_assoc _ _ _ _

open LanglandsTheory.TwistAutomorphism LanglandsTheory.CentralWitness in
/-- For the multiplicative group over `ℚ` some local system on `Spec ℚ` twists bundles other than
trivially. -/
theorem exists_localSystemTwist_multiplication_ne_id :
    ∃ τ : schemeDeRham (spectrum ℚ) ⟶ reducedClassifying ℚ ℚ[T;T⁻¹],
      localSystemTwist (spectrum ℚ) (multiplication ℚ ℚ[T;T⁻¹]) τ
        (operationTuples.toAlgebras (spectrum ℚ)) (operationIncidence (spectrum ℚ))
        (operationIncidencePoint (spectrum ℚ)) (operationIncidencePoint_proj (spectrum ℚ)) ≠
          𝟙 _ := by
  obtain ⟨g, hg⟩ := exists_point_ne_one
  refine ⟨gaugedSystem g, fun h => ?_⟩
  obtain ⟨z, hz⟩ : ∃ z : (Δ[1] : SSet.{1}) ⟶ (operationIncidence (spectrum ℚ)).left,
      automorphismAt (z ≫ operationIncidencePoint (spectrum ℚ) ≫
          Prestack.Hom.points (gaugedSystem g)) =
        ⟨(lineChain ℚ).obj 1, (pointAt g ((lineChain ℚ).obj 1))⁻¹⟩ :=
    ⟨linePart g ≫ pointMark (spectrum ℚ) (reducedClassifying ℚ ℚ[T;T⁻¹]) 0 0, by
      rw [Category.assoc]
      exact exists_edge_automorphism g⟩
  obtain ⟨x, hx, -⟩ := exists_valueAt (n := 1) (spectrum ℚ)
    (operationIncidencePoint_proj (spectrum ℚ)) (gaugedSystem g)
      (z ≫ (operationIncidence (spectrum ℚ)).hom)
  obtain ⟨R, a, b, ha, hb, hab⟩ := automorphismAt_twisted (spectrum ℚ)
    (operationIncidencePoint_proj (spectrum ℚ)) (gaugedSystem g) x z hx.symm
  have hab' := (congrArg (fun y => automorphismAt (SSet.yonedaEquiv.symm
    ((pullback.fst _ (operationTuples.toAlgebras (spectrum ℚ))).app _ y)))
      (mappingFibration.evalSimplex_congr (h' := hx.symm)
        (congrArg (fun f => f.left.app _ x) h) rfl)).symm.trans hab
  have hb₁ : b = 1 := mul_eq_left.1 (eq_of_heq (Sigma.ext_iff.1 (ha.symm.trans hab')).2).symm
  subst hb₁
  obtain ⟨rfl, e⟩ := Sigma.ext_iff.1 (hb.symm.trans hz)
  exact hg _ nontrivial_lineChain_one (inv_eq_one.1 (eq_of_heq e).symm)

/-! ## The line acting on itself -/

/-- A rational point of the line, in its de Rham prestack. -/
def linePoint (a : k) : (Δ[0] : SSet.{u + 1}) ⟶ (schemeDeRham (line k)).points :=
  SSet.yonedaEquiv.symm (LanglandsTheory.RepresentationObject.deRhamPoint a)

/-- The rational points lie over one algebra. -/
theorem linePoint_proj (a : k) : linePoint a ≫ (schemeDeRham (line k)).proj =
    SSet.yonedaEquiv.symm (LanglandsTheory.RepresentationObject.groundAlgebraVertex k) :=
  SSet.yonedaEquiv_symm_comp _ _

/-- A polynomial sends the points to its values. -/
theorem linePoint_polynomialDeRham (P : Polynomial k) (a : k) :
    linePoint a ≫ Prestack.Hom.points (LanglandsTheory.RepresentationObject.polynomialDeRham P) =
      linePoint (P.eval a) :=
  (SSet.yonedaEquiv_symm_comp _ _).trans (congrArg SSet.yonedaEquiv.symm
    (LanglandsTheory.RepresentationObject.polynomialDeRham_deRhamPoint P a))

/-- For the line acting on itself by translation and its identity as local system, the constant map
with value `b` is twisted to one with the value `b + a` at each point `a`: at different points these
differ. -/
theorem exists_twisted_line [CharZero k] (b : k) : Function.Injective (linePoint (k := k)) ∧
    ∃ x : Maps (𝟙 _) (schemeDeRham (line k)).obj (schemeDeRham (line k)) 0, ∀ a : k, ∃ h,
      valueAt x (linePoint a) h = linePoint b ∧
      valueAt (twisted (line k) (LanglandsTheory.TwistLine.translationAction k) (𝟙 _) (c := 𝟙 _)
        (Category.id_comp _) x) (linePoint a) h = linePoint (b + a) := by
  obtain ⟨x, hx, H⟩ := exists_valueAt (n := 0) (line k) (N := (schemeDeRham (line k)).obj)
    (q := 𝟙 _) (c := 𝟙 _) ((Category.id_comp _).trans (Category.comp_id _).symm)
    (LanglandsTheory.RepresentationObject.polynomialDeRham (Polynomial.C b))
    (SSet.yonedaEquiv.symm (LanglandsTheory.RepresentationObject.groundAlgebraVertex k))
  refine ⟨fun _ _ h => LanglandsTheory.RepresentationObject.deRhamPoint_injective
    (SSet.yonedaEquiv.symm.injective h), x,
      fun a => ⟨(linePoint_proj a).trans hx.symm, ?_, ?_⟩⟩
  · refine (H _ (linePoint_proj a)).trans ((linePoint_polynomialDeRham _ a).trans ?_)
    rw [Polynomial.eval_C]
  · obtain ⟨e, he⟩ := valueAt_twisted (line k) (LanglandsTheory.TwistLine.translationAction k) (𝟙 _)
      (Category.id_comp _) x (linePoint a) ((linePoint_proj a).trans hx.symm)
    refine he.trans ?_
    have h := congrArg (linePoint a ≫ ·)
      (LanglandsTheory.TwistLine.translationAction_polynomialDeRham (Polynomial.C b))
    refine Eq.trans ?_ (h.trans ((linePoint_polynomialDeRham _ a).trans ?_))
    · refine (Category.assoc _ _ _).symm.trans (Eq.trans (congrArg (· ≫ _)
        (pullback.hom_ext ?_ ?_)) (Category.assoc _ _ _))
      · simp only [Category.assoc, pullback.lift_fst]
        exact H _ (linePoint_proj a)
      · simp only [Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc, Category.id_comp]
    · rw [Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X]

/-! ## Two points -/

/-- Two points act on two points: where the point `c` carries `b` to `b'`, the twist by the constant
local system with value `c` carries the constant map `b` to the constant map `b'`. -/
theorem localSystemTwist_constantSimplex (m : Over.mk (pullback.fst (twoPoints k).proj
      (twoPoints k).proj ≫ (twoPoints k).proj) ⟶ (twoPoints k).obj) (b b' c : Bool)
    (h : pullback.lift (pointSection k b) (pointSection k c)
      ((pointSection_proj b).trans (pointSection_proj c).symm) ≫ m.left = pointSection k b') :
    (localSystemTwist (spectrum k) m (constantSystem k c) (𝟙 _) (schemeDeRham (spectrum k)).obj
        (𝟙 _) (by rw [Category.id_comp, Category.comp_id])).left.app _ (constantSimplex k b) =
      constantSimplex k b' := by
  refine congrArg (MappingSimplex.mk _) (Over.OverMorphism.ext (pullback.hom_ext ?_ ?_))
  · let P := (arrowsOut (schemeDeRham (spectrum k)).obj).obj (Over.mk
      (SSet.yonedaEquiv.symm ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)
        (ComposableArrows.mk₀ (CommAlgCat.of k k)))))
    have e : (P.hom ≫ pointSection k b) ≫ (twoPoints k).proj =
        (P.hom ≫ pointSection k c) ≫ (twoPoints k).proj := by
      simp only [Category.assoc, pointSection_proj]
    have hP : pullback.lift (P.hom ≫ pointSection k b) (P.hom ≫ pointSection k c) e ≫ m.left =
        P.hom ≫ pointSection k b' := by
      refine Eq.trans ?_ ((Category.assoc _ _ _).trans (congrArg (P.hom ≫ ·) h))
      exact congrArg (· ≫ m.left) (pullback.hom_ext
        ((pullback.lift_fst _ _ _).trans ((Category.assoc _ _ _).trans
          (congrArg (_ ≫ ·) (pullback.lift_fst _ _ _))).symm)
        ((pullback.lift_snd _ _ _).trans ((Category.assoc _ _ _).trans
          (congrArg (_ ≫ ·) (pullback.lift_snd _ _ _))).symm))
    refine Eq.trans ?_ (hP.trans ?_)
    · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans
        ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ m.left) (pullback.hom_ext ?_ ?_))))
      · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans
          (Eq.trans ?_ (pullback.lift_fst _ _ _).symm))
        refine (pullback.lift_fst_assoc _ _ _ _).trans ((pullback.lift_fst _ _ _).trans ?_)
        exact congrArg (P.hom ≫ ·) (Category.id_comp _)
      · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans
          (Eq.trans ?_ (pullback.lift_snd _ _ _).symm))
        refine (pullback.lift_snd_assoc _ _ _ _).trans ?_
        exact (congrArg (pullback.snd _ _ ≫ ·) (Category.id_comp _)).trans
          (Category.assoc _ _ _).symm
    · exact ((pullback.lift_fst _ _ _).trans (congrArg (P.hom ≫ ·) (Category.id_comp _))).symm
  · exact (Over.w _).trans (Over.w _).symm

variable (k) in
/-- Where the action forgets the point acted on, the twist takes every constant local system to the
constant one it twists by. -/
theorem forgetfulTwist_constantSimplex (b : Bool) :
    (localSystemTwist (spectrum k) (W := twoPoints k) (V := twoPoints k)
        (Over.homMk (pullback.snd _ _) pullback.condition.symm) (constantSystem k true) (𝟙 _)
        (schemeDeRham (spectrum k)).obj (𝟙 _)
        (by rw [Category.id_comp, Category.comp_id])).left.app _ (constantSimplex k b) =
      constantSimplex k true :=
  localSystemTwist_constantSimplex _ b true true (pullback.lift_snd _ _ _)

end

end LanglandsStatement.CentralTwistSanity
