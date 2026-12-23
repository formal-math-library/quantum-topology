import Canon.AlgebraicGeometry.Group.FiniteFlat.Order.Sanity
import Canon.ClassicalLanglands.ConnectionLineBundle.Sanity
import Canon.ClassicalLanglands.ConnectionModuli
import Canon.Lemmas.AlgebraicGeometry.SmallGroupSchemes
import Canon.Lemmas.ClassicalLanglands.Connection.ConnectionModuliExists
import Canon.Lemmas.ClassicalLanglands.Connection.GlobalGenerator
import Canon.Lemmas.ClassicalLanglands.Connection.TwoPointBundle
import Canon.Lemmas.ClassicalLanglands.Picard.EllipticWitness.Jacobian
import Canon.Lemmas.FurtherNotions.ConnectionFamilies
import Canon.Lemmas.FurtherNotions.ConnectionFamilies.Moduli
import Mathlib.AlgebraicGeometry.Morphisms.FlatMono

/-!
# Tests for the group law on the moduli of line bundles with connection

Some abelian variety has a universal family over a group, not of exponent two, whose law is the
tensor product; a universal family determines such a law, and the universal pair of points decides
whether a law is one. Some abelian variety with a one-form other than zero has such a group over its
dual, with the one-forms as kernel of the forgetful map, and not so for the constant family over
this group. For an abelian variety the homomorphisms from the one-forms are natural by themselves,
and whenever the one-forms are a kernel they have finite dimension.

For the zero group every group scheme obeys the tensor law with the trivial family and the identity
has the kernel of one-forms, of which there are none, while a map killing a larger group does not;
for a universal family the point of a one-form is unique, so the homomorphism from one-forms is. On
the multiplicative group families have pullbacks to every base, the family `d` over a point obeys
the law and `d + dT` does not, not being its own tensor square. A map forgets the connection when
the bundle of the family is the pullback of the given one, as for a non-trivial bundle on the group
with two points, and not otherwise.
The names with `Internal` keep statements with large types out of the library suggestions that Lean
computes for each file.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj Opposite
  DerivedGeometry TensorProduct

namespace ClassicalLanglands.ConnectionModuliTests

open TrivialFamily ConnectionLineBundleSanity

open TrivialFamily renaming point → pt

open ConnectionLineBundle (IsFrame)

attribute [local instance] sectionsAlgebra

section ZeroGroup

variable {k : Type u} [Field k] {T : Over (Spec (CommRingCat.of k))}

instance subsingleton_vectorFields_point (U : (pt k).left.Opens) :
    Subsingleton (vectorFields (pt k) U) :=
  subsingleton_of_forall_eq 0 vectorField_point

/-- The point has no one-forms. -/
instance Internal.subsingleton_forms_point : Subsingleton (globalOneForms (pt k)) :=
  ⟨fun _ _ => Subtype.ext (funext fun _ => LinearMap.ext fun P =>
    (congrArg _ (Subsingleton.elim P 0)).trans ((map_zero _).trans
      ((map_zero _).symm.trans (congrArg _ (Subsingleton.elim 0 P)))))⟩

/-- A tensor product with a module which is zero is zero. -/
theorem subsingleton_tmul {R M N : Type*} [CommSemiring R] [AddCommMonoid M] [AddCommMonoid N]
    [Module R M] [Module R N] [Subsingleton N] : Subsingleton (M ⊗[R] N) :=
  subsingleton_of_forall_eq 0 fun θ => by
    induction θ using TensorProduct.induction_on with
    | zero => rfl
    | tmul r ω => rw [Subsingleton.elim ω 0, TensorProduct.tmul_zero]
    | add x y hx hy => rw [hx, hy, _root_.add_zero]

instance Internal.subsingleton_tensor : Subsingleton (Γ(T.left, ⊤) ⊗[k] globalOneForms (pt k)) :=
  subsingleton_tmul

/-- One-forms of the point take the value zero. -/
theorem Internal.formValue_eq_zero {U : (pt k).left.Opens} {V : (pt k ⊗ T).left.Opens}
    (h : V ≤ (fst (pt k) T).left ⁻¹ᵁ U) (P : vectorFields (pt k) U)
    (θ : Γ(T.left, ⊤) ⊗[k] globalOneForms (pt k)) : formValue h P θ = 0 := by
  rw [Subsingleton.elim θ 0]
  exact map_zero _

/-- Every family over every scheme is `(O, d)`: it has no one-form to be twisted by. -/
theorem Internal.isTwistOfTrivial (L : ConnectionLineBundle (pt k) T)
    (θ : Γ(T.left, ⊤) ⊗[k] globalOneForms (pt k)) : L.IsTwistOfTrivial θ := by
  have : IsIso (zeroSection (pt k) T).left :=
    inferInstanceAs (IsIso ((Over.forget _).map (zeroSection (pt k) T)))
  have := isIso_of_isIso_adjoint _ L.rigidification L.isIso_rigidification
  have hb : ∀ W, Function.Bijective (L.atZero W) := fun W =>
    ConcreteCategory.bijective_of_isIso (L.rigidification.app W)
  obtain ⟨s, hs⟩ := (hb ⊤).2 1
  refine ⟨s, fun W h => ?_, hs, fun U V h P => ?_⟩
  · have hmap : L.atZero W (restrictModuleSection L.obj h s) = 1 := by
      refine (ConcreteCategory.congr_hom
        (L.rigidification.mapPresheaf.naturality (homOfLE h).op) s).trans ?_
      change (T.left.presheaf.map _).hom (L.atZero ⊤ s) = 1
      rw [hs, map_one]
    have hlin : ∀ a, L.atZero W (a • restrictModuleSection L.obj h s) =
        (zeroSection (pt k) T).left.app W a := fun a => by
      refine ((L.rigidification.app_smul a _).trans ?_)
      change (zeroSection (pt k) T).left.app W a * L.atZero W _ = _
      rw [hmap, _root_.mul_one]
    refine (Function.Bijective.of_comp_iff' (hb W) _).1 ?_
    rw [show (L.atZero W) ∘ (fun a => a • restrictModuleSection L.obj h s) =
      (zeroSection (pt k) T).left.app W from funext hlin]
    exact ConcreteCategory.bijective_of_isIso ((zeroSection (pt k) T).left.app W)
  · have h1 : L.connection.act h P (restrictModuleSection L.obj le_top s) = 0 :=
      (congrArg (fun Q => L.connection.act h Q (restrictModuleSection L.obj le_top s))
        (Subsingleton.elim P 0)).trans (DFunLike.congr_fun (map_zero (L.connection.act h)) _)
    exact h1.trans ((congrArg (· • restrictModuleSection L.obj le_top s)
      (Internal.formValue_eq_zero h P θ)).trans (zero_smul _ _)).symm

/-- Multiplication of functions, as a pairing of the sections of the structure sheaf. -/
def mulSections (V : (pt k ⊗ T).left.Opens) :
    Γ((pt k ⊗ T).left, V) →+ Γ((pt k ⊗ T).left, V) →+ Γ((pt k ⊗ T).left, V) :=
  AddMonoidHom.mul

/-- A function which is a frame of the structure sheaf is a unit on each smaller open. -/
theorem bijective_mul_of_frames {Y : Scheme.{u}} {W : Y.Opens} {a b : Γ(Y, W)}
    (ha : Function.Bijective fun r : Γ(Y, W) => r * a)
    (hb : Function.Bijective fun r : Γ(Y, W) => r * b) :
    Function.Bijective fun r : Γ(Y, W) => r * (a * b) := by
  rw [show (fun r : Γ(Y, W) => r * (a * b)) = (fun r => r * b) ∘ fun r => r * a from
    funext fun r => (_root_.mul_assoc r a b).symm]
  exact hb.comp ha

set_option maxHeartbeats 1000000 in
-- comparing the sections of the structure sheaf with functions is slow
/-- The trivial families are the tensor products of trivial families. -/
theorem trivial_isTensor :
    (zeroFamily T).IsTensor (zeroFamily T) (zeroFamily T) := by
  refine ⟨fun V => mulSections V,
    fun V V' i (s t : Γ((pt k ⊗ T).left, V)) =>
      map_mul ((pt k ⊗ T).left.presheaf.map (homOfLE i).op).hom s t,
    fun V a (s t : Γ((pt k ⊗ T).left, V)) => ⟨_root_.mul_assoc a s t, mul_left_comm s a t⟩,
    fun V (s t : Γ((pt k ⊗ T).left, V)) hs ht W h => ?_,
    fun U V h P (s t : Γ((pt k ⊗ T).left, V)) => ?_,
    fun V (s t : Γ((pt k ⊗ T).left, V)) =>
      map_mul ((zeroSection (pt k) T).left.app V).hom s t⟩
  · have e := bijective_mul_of_frames (a := ((pt k ⊗ T).left.presheaf.map (homOfLE h).op).hom s)
      (b := ((pt k ⊗ T).left.presheaf.map (homOfLE h).op).hom t) (hs W h) (ht W h)
    rw [← map_mul] at e
    exact e
  · exact ((congrArg₂ (· + ·) (zero_mul t) (mul_zero s)).trans (_root_.add_zero _)).symm

/-- For every group scheme `S` the trivial family obeys the tensor law. -/
theorem zeroFamily_isTensorLaw (S : Over (Spec (CommRingCat.of k))) [GrpObj S] :
    (zeroFamily S).IsTensorLaw := fun T a b =>
  ⟨_, _, _, nonempty_hom (zeroFamily T) a _, nonempty_hom (zeroFamily T) b _,
    nonempty_hom (zeroFamily T) (a * b) _, trivial_isTensor⟩

/-- An isomorphism of group schemes has the one-forms of the point, of which there are none, as its
kernel. -/
theorem hasOneFormKernel_of_isIso {S B : Over (Spec (CommRingCat.of k))} [GrpObj S] [GrpObj B]
    (P : ConnectionLineBundle (pt k) S) (π : S ⟶ B) [IsMonHom π] [IsIso π] :
    P.HasOneFormKernel π :=
  have : IsIso π.left := inferInstanceAs (IsIso ((Over.forget _).map π))
  ⟨inferInstance, inferInstance, inferInstance, fun T => 1, fun T T' f θ => MonObj.comp_one f,
    fun T => ⟨fun θ θ' _ => Subsingleton.elim θ θ',
    fun f => ⟨fun h => ⟨1, (map_one _).trans ((cancel_mono π).1 ((one_comp π).trans h.symm))⟩,
      fun h => by
        obtain ⟨θ, rfl⟩ := h
        exact one_comp π⟩,
    fun θ L _ => Internal.isTwistOfTrivial L θ⟩⟩

/-- For every group scheme the identity has the one-forms of the point, of which there are none,
as its kernel. -/
theorem id_hasOneFormKernel (S : Over (Spec (CommRingCat.of k))) [GrpObj S] :
    (zeroFamily S).HasOneFormKernel (𝟙 S) :=
  hasOneFormKernel_of_isIso _ _

/-- For the zero group, which has no one-forms, the quasi-compact extensions are the isomorphisms. -/
theorem hasOneFormKernel_iff_isIso {S B : Over (Spec (CommRingCat.of k))} [GrpObj S] [GrpObj B]
    {P : ConnectionLineBundle (pt k) S} {π : S ⟶ B} [QuasiCompact π.left] :
    P.HasOneFormKernel π ↔ IsMonHom π ∧ IsIso π := by
  refine ⟨fun h => ⟨h.1, ?_⟩, fun h =>
    have := h.1
    have := h.2
    hasOneFormKernel_of_isIso P π⟩
  have := h.1
  have := h.2.1
  have := h.2.2.1
  have : Mono π := ⟨fun {T} f g e => h.2.2.2.elim fun κ hκ => by
    have h1 : (f * g⁻¹) ≫ π = 1 := by rw [mul_comp, GrpObj.inv_comp, e, mul_inv_cancel]
    obtain ⟨θ, hθ⟩ := ((hκ.2 T).2.1 _).1 h1
    rw [Subsingleton.elim θ 1, map_one] at hθ
    exact mul_inv_eq_one.1 hθ.symm⟩
  have : IsIso ((Over.forget _).map π) := Flat.isIso_of_surjective_of_mono π.left
  exact isIso_of_reflects_iso π (Over.forget _)

/-- On the multiplicative group the identity is not constant. -/
theorem id_ne_one : 𝟙 (GroupScheme.multiplicativeGroupOver k).X ≠ 1 := fun h => by
  refine SmallGroupSchemes.not_isProper_multiplicativeGroupOver k ?_
  let G := (GroupScheme.multiplicativeGroupOver k).X
  have : IsIso (toUnit G) := ⟨η[G], ((h.trans Hom.one_def)).symm, toUnit_unique _ _⟩
  have : IsIso G.hom := by
    have e : (toUnit G).left = G.hom := (Category.comp_id _).symm.trans (Over.w (toUnit G))
    rw [← e]
    exact inferInstanceAs (IsIso ((Over.forget _).map (toUnit G)))
  infer_instance

/-- There is a group other than the point for which the identity has the one-forms as kernel. -/
theorem exists_hasOneFormKernel (k : Type u) [Field k] :
    ∃ (A : Over (Spec (CommRingCat.of k))) (_ : GrpObj A) (S : Over (Spec (CommRingCat.of k)))
      (_ : GrpObj S) (P : ConnectionLineBundle A S),
      Subsingleton (globalOneForms A) ∧ 𝟙 S ≠ 1 ∧ P.HasOneFormKernel (𝟙 S) :=
  ⟨_, inferInstance, _, inferInstance, zeroFamily (GroupScheme.multiplicativeGroupOver k).X,
    Internal.subsingleton_forms_point, id_ne_one, id_hasOneFormKernel _⟩

/-- A map killing a group other than the point does not have the one-forms of the point as its
kernel. -/
theorem not_hasOneFormKernel_toUnit {S : Over (Spec (CommRingCat.of k))} [GrpObj S]
    (hS : 𝟙 S ≠ 1) (P : ConnectionLineBundle (pt k) S) :
    ¬ P.HasOneFormKernel (toUnit S) := fun h => by
  obtain ⟨-, -, -, κ, -, hκ⟩ := h
  obtain ⟨θ, hθ⟩ := ((hκ S).2.1 (𝟙 S)).1 (toUnit_unique _ _)
  exact hS (hθ.symm.trans (by rw [Subsingleton.elim θ 1, map_one]))

/-- There is a group mapping onto the point whose points, all killed, are not all given by
one-forms, though every family over it is trivial. -/
theorem Internal.exists_not_hasOneFormKernel (k : Type u) [Field k] :
    ∃ (A : Over (Spec (CommRingCat.of k))) (_ : GrpObj A) (S : Over (Spec (CommRingCat.of k)))
      (_ : GrpObj S) (P : ConnectionLineBundle A S) (B : Over (Spec (CommRingCat.of k)))
      (_ : GrpObj B) (π : S ⟶ B), IsMonHom π ∧ Flat π.left ∧ Surjective π.left ∧
      Subsingleton (globalOneForms A) ∧
      (∀ (T : Over (Spec (CommRingCat.of k))) (f : T ⟶ S), f ≫ π = 1) ∧
      (∀ (T : Over (Spec (CommRingCat.of k))) (L : ConnectionLineBundle A T) (θ),
        L.IsTwistOfTrivial θ) ∧ ¬ P.HasOneFormKernel π := by
  let G := (GroupScheme.multiplicativeGroupOver k).X
  have : Subsingleton (𝟙_ (Over (Spec (CommRingCat.of k)))).left :=
    inferInstanceAs (Subsingleton (PrimeSpectrum k))
  have : IsIntegral (𝟙_ (Over (Spec (CommRingCat.of k)))).left :=
    inferInstanceAs (IsIntegral (Spec (CommRingCat.of k)))
  exact ⟨_, inferInstance, G, inferInstance, zeroFamily _,
    _, inferInstance, toUnit _, inferInstance, inferInstance,
    ⟨fun x => ⟨η[G].left x, Subsingleton.elim _ _⟩⟩,
    Internal.subsingleton_forms_point, fun _ _ => toUnit_unique _ _,
    fun _ L θ => Internal.isTwistOfTrivial L θ, not_hasOneFormKernel_toUnit id_ne_one _⟩

/-- The inverse of a group is a homomorphism only if the group is commutative. -/
theorem isCommMonObj_of_isMonHom_inv (G : Over (Spec (CommRingCat.of k))) [GrpObj G]
    [IsMonHom ((𝟙 G)⁻¹)] : IsCommMonObj G := by
  have e : ∀ {T} (a : T ⟶ G), a ≫ (𝟙 G)⁻¹ = a⁻¹ := fun a => by
    rw [GrpObj.comp_inv, Category.comp_id]
  refine (isCommMonObj_iff_isMulCommutative G).2 fun T => ⟨⟨fun a b => ?_⟩⟩
  have h := mul_comp a⁻¹ b⁻¹ (𝟙 G)⁻¹
  rwa [e, e, e, mul_inv_rev, inv_inv, inv_inv, eq_comm] at h

/-- An isomorphism of schemes which fixes the unit need not be an extension, as it need not be a
homomorphism: the inverse of a group which is not commutative. -/
theorem Internal.exists_isIso_not_hasOneFormKernel :
    ∃ (A S : Over (Spec (CommRingCat.of ℚ))) (_ : GrpObj A) (_ : GrpObj S)
      (P : ConnectionLineBundle A S) (π : S ⟶ S), Subsingleton (globalOneForms A) ∧
      (∀ (T : Over (Spec (CommRingCat.of ℚ))) (L : ConnectionLineBundle A T) (θ),
        L.IsTwistOfTrivial θ) ∧ IsIso π ∧ η ≫ π = η ∧ ¬ P.HasOneFormKernel π := by
  let G := (GroupScheme.constantGrp (Spec (CommRingCat.of ℚ)) (Equiv.Perm (Fin 3))).X
  have e : (𝟙 G)⁻¹ ≫ (𝟙 G)⁻¹ = 𝟙 G := by
    rw [GrpObj.comp_inv, Category.comp_id, inv_inv]
  refine ⟨_, G, inferInstance, inferInstance, zeroFamily G, (𝟙 G)⁻¹,
    Internal.subsingleton_forms_point, fun _ L θ => Internal.isTwistOfTrivial L θ, ⟨_, e, e⟩, ?_,
    fun h => ?_⟩
  · rw [GrpObj.comp_inv, Category.comp_id, one_eq_one, inv_one]
  · have := h.1
    exact GroupScheme.not_isCommMonObj_constantGrp_perm _ (isCommMonObj_of_isMonHom_inv G)

/-- The unit of the square roots of unity is not an isomorphism. -/
theorem not_isIso_unit : ¬ IsIso η[TwoPointGroup.space k] := fun h => by
  have e : toUnit (TwoPointGroup.space k) ≫ η[TwoPointGroup.space k] = 𝟙 _ :=
    (cancel_epi η[TwoPointGroup.space k]).1 (by
      rw [← Category.assoc, toUnit_unique (η ≫ toUnit _) (𝟙 _), Category.id_comp,
        Category.comp_id])
  have e' : (toUnit (TwoPointGroup.space k)).left = (TwoPointGroup.space k).hom :=
    (Category.comp_id _).symm.trans (Over.w (toUnit (TwoPointGroup.space k)))
  have e2 : Spec.map (CommRingCat.ofHom (algebraMap k (TwoPointGroup.Functions k))) ≫
      Spec.map (CommRingCat.ofHom
        (Bialgebra.counitAlgHom k (TwoPointGroup.Functions k)).toRingHom) = 𝟙 _ :=
    (congrArg (· ≫ η[TwoPointGroup.space k].left) e'.symm).trans (congrArg CommaMorphism.left e)
  rw [← Spec.map_comp, ← Spec.map_id] at e2
  have e3 := ConcreteCategory.congr_hom (Spec.map_injective e2) (TwoPointGroup.flip k)
  have e4 : algebraMap k (TwoPointGroup.Functions k) 1 = TwoPointGroup.flip k :=
    (congrArg _ (TwoPointGroup.counit_flip k).symm).trans e3
  have e5 := congrArg (fun x : TwoPointGroup.Functions k => x.coeff 1) e4
  simp [AddMonoidAlgebra.one_def] at e5

/-- The unit of the square roots of unity is not an extension by the zero group. -/
theorem unit_not_hasOneFormKernel (P : ConnectionLineBundle (pt k) (𝟙_ _)) :
    ¬ P.HasOneFormKernel η[TwoPointGroup.space k] := fun h =>
  have : IsAffine (𝟙_ (Over (Spec (CommRingCat.of k)))).left :=
    inferInstanceAs (IsAffine (Spec (CommRingCat.of k)))
  have : IsAffine (TwoPointGroup.space k).left :=
    inferInstanceAs (IsAffine (Spec (CommRingCat.of (TwoPointGroup.Functions k))))
  not_isIso_unit (hasOneFormKernel_iff_isIso.1 h).2

/-- A flat homomorphism with trivial kernel need not be an extension, as it need not be surjective:
the unit of the square roots of unity over the rational numbers. -/
theorem Internal.exists_flat_not_hasOneFormKernel :
    ∃ (A S B : Over (Spec (CommRingCat.of ℚ))) (_ : GrpObj A) (_ : GrpObj S) (_ : GrpObj B)
      (P : ConnectionLineBundle A S) (π : S ⟶ B), Subsingleton (globalOneForms A) ∧
      (∀ (T : Over (Spec (CommRingCat.of ℚ))) (L : ConnectionLineBundle A T) (θ),
        L.IsTwistOfTrivial θ) ∧ IsMonHom π ∧ Flat π.left ∧ Mono π ∧ ¬ P.HasOneFormKernel π :=
  have := TwoPointGroup.isOpenImmersion_one ℚ
  ⟨_, _, _, inferInstance, inferInstance, inferInstance, zeroFamily _, η[TwoPointGroup.space ℚ],
    Internal.subsingleton_forms_point, fun _ L θ => Internal.isTwistOfTrivial L θ, inferInstance,
    inferInstance, ⟨fun _ _ _ => toUnit_unique _ _⟩, unit_not_hasOneFormKernel _⟩

/-- In characteristic two the square roots of unity have only one point. -/
theorem surjective_unit : Surjective η[TwoPointGroup.space (ZMod 2)].left := by
  let ε := (Bialgebra.counitAlgHom (ZMod 2) (TwoPointGroup.Functions (ZMod 2))).toRingHom
  have hε : Function.Surjective ε := fun c => ⟨algebraMap _ _ c, AlgHom.commutes _ c⟩
  refine ⟨fun x => (range_comap_of_surjective _ ε hε).ge fun y hy => ?_⟩
  obtain ⟨c, d, rfl⟩ := TwoPointGroup.exists_eq (ZMod 2) y
  have h : c + d = 0 := by
    have h : Bialgebra.counitAlgHom (ZMod 2) (TwoPointGroup.Functions (ZMod 2)) _ = 0 := hy
    rwa [map_add, map_mul, TwoPointGroup.counit_flip, AlgHom.commutes, AlgHom.commutes,
      Algebra.algebraMap_self_apply, Algebra.algebraMap_self_apply, _root_.mul_one] at h
  have h1 := congrArg (algebraMap (ZMod 2) (TwoPointGroup.Functions (ZMod 2))) h
  have h2 := congrArg (algebraMap (ZMod 2) (TwoPointGroup.Functions (ZMod 2)))
    (show (2 : ZMod 2) = 0 from rfl)
  rw [map_add, map_zero] at h1
  rw [map_ofNat, map_zero] at h2
  refine x.isPrime.mem_of_pow_mem 2 ?_
  convert x.asIdeal.zero_mem
  linear_combination (algebraMap (ZMod 2) (TwoPointGroup.Functions (ZMod 2)) d) ^ 2 *
    TwoPointGroup.flip_mul_flip (ZMod 2) + (algebraMap _ _ c + algebraMap _ _ d) * h1 +
      algebraMap _ _ c * algebraMap _ _ d * (TwoPointGroup.flip (ZMod 2) - 1) * h2

/-- A surjective homomorphism with trivial kernel need not be an extension, as it need not be flat:
the unit of the square roots of unity in characteristic two. -/
theorem Internal.exists_surjective_not_hasOneFormKernel :
    ∃ (k : Type) (_ : Field k) (A S B : Over (Spec (CommRingCat.of k))) (_ : GrpObj A)
      (_ : GrpObj S) (_ : GrpObj B) (P : ConnectionLineBundle A S) (π : S ⟶ B),
      Subsingleton (globalOneForms A) ∧
      (∀ (T : Over (Spec (CommRingCat.of k))) (L : ConnectionLineBundle A T) (θ),
        L.IsTwistOfTrivial θ) ∧ IsMonHom π ∧ Surjective π.left ∧ Mono π ∧
      ¬ P.HasOneFormKernel π :=
  ⟨ZMod 2, inferInstance, _, _, _, inferInstance, inferInstance, inferInstance, zeroFamily _,
    η[TwoPointGroup.space (ZMod 2)], Internal.subsingleton_forms_point,
    fun _ L θ => Internal.isTwistOfTrivial L θ, inferInstance,
    surjective_unit, ⟨fun _ _ _ => toUnit_unique _ _⟩, unit_not_hasOneFormKernel _⟩

end ZeroGroup

section VectorGroup

variable {k : Type u} [Field k] {S B : Over (Spec (CommRingCat.of k))} [GrpObj S] [GrpObj B]

omit [GrpObj S] in
/-- A map of group schemes has a kernel. -/
theorem exists_kernel (π : S ⟶ B) :
    ∃ (K : Over (Spec (CommRingCat.of k))) (i : K ⟶ S), i ≫ π = 1 ∧
      ∀ (T : Over (Spec (CommRingCat.of k))) (f : T ⟶ S), f ≫ π = 1 → ∃ l : T ⟶ K, l ≫ i = f := by
  have e : ∀ {T : Over (Spec (CommRingCat.of k))} (p : T ⟶ 𝟙_ _), p ≫ η[B] = 1 := fun p => by
    rw [Hom.one_def, toUnit_unique p (toUnit _)]
  exact ⟨Limits.pullback π η[B], Limits.pullback.fst π η[B], Limits.pullback.condition.trans (e _),
    fun T f h => ⟨Limits.pullback.lift f (toUnit T) (h.trans (e _).symm),
      Limits.pullback.lift_fst _ _ _⟩⟩

/-- If the kernel of a map of group schemes consists of the functions with coefficients in a vector
space, this space has finite dimension. -/
theorem finite_of_kernel {π : S ⟶ B} {V : Type u} [AddCommGroup V] [Module k V]
    {q : ∀ {T T' : Over (Spec (CommRingCat.of k))}, (T' ⟶ T) →
      Γ(T.left, ⊤) ⊗[k] V →ₗ[k] Γ(T'.left, ⊤) ⊗[k] V}
    (hq : ∀ {T T' : Over (Spec (CommRingCat.of k))} (f : T' ⟶ T),
      ∃ p : Γ(T.left, ⊤) →ₗ[k] Γ(T'.left, ⊤), q f = p.rTensor V)
    (κ : ∀ T : Over (Spec (CommRingCat.of k)), Multiplicative (Γ(T.left, ⊤) ⊗[k] V) →* (T ⟶ S))
    (hp : ∀ (T T' : Over (Spec (CommRingCat.of k))) (f : T' ⟶ T) θ,
      f ≫ κ T (.ofAdd θ) = κ T' (.ofAdd (q f θ)))
    (hi : ∀ T, Function.Injective (κ T)) (hκ : ∀ T (f : T ⟶ S), f ≫ π = 1 ↔ f ∈ Set.range (κ T)) :
    Module.Finite k V := by
  obtain ⟨K, i, h, hK⟩ := exists_kernel π
  obtain ⟨ω, hω⟩ := (hκ K i).1 h
  obtain ⟨W, hW, hωW⟩ := TensorProduct.exists_finite_submodule_right_of_setFinite {ω.toAdd}
    (Set.finite_singleton _)
  suffices h : W = ⊤ from Module.finite_def.2 (h ▸ Module.Finite.iff_fg.1 hW)
  refine eq_top_iff.2 fun v _ => ?_
  let O := 𝟙_ (Over (Spec (CommRingCat.of k)))
  obtain ⟨l, hl⟩ := hK O (κ O (.ofAdd (1 ⊗ₜ v))) ((hκ O _).2 ⟨_, rfl⟩)
  have hv : 1 ⊗ₜ v = q l ω.toAdd :=
    Multiplicative.ofAdd.injective (hi O (by rw [← hp, ofAdd_toAdd, hω, hl]))
  obtain ⟨p, hp⟩ := hq l
  have h : ∀ w, W.mkQ.lTensor Γ(O.left, ⊤) (p.rTensor V (W.subtype.lTensor _ w)) = 0 := fun w => by
    induction w using TensorProduct.induction_on with
    | zero => simp
    | tmul r x => simp [(Submodule.Quotient.mk_eq_zero W).2 x.2]
    | add x y hx hy => simp [hx, hy]
  obtain ⟨w, hw⟩ := hωW rfl
  have : Nontrivial Γ(O.left, ⊤) :=
    (Scheme.ΓSpecIso (CommRingCat.of k)).commRingCatIsoToRingEquiv.toEquiv.nontrivial
  have h' := h w
  rw [hw, ← hp, ← hv] at h'
  simpa using Module.Flat.tensorProduct_mk_injective k (V ⧸ W) Γ(O.left, ⊤)
    (a₁ := W.mkQ v) (a₂ := 0) (by simpa using h')

/-- If the one-forms are the kernel of a map of group schemes, they have finite dimension. -/
theorem Internal.finite_of_hasOneFormKernel {A : Over (Spec (CommRingCat.of k))} [GrpObj A]
    {P : ConnectionLineBundle A S} {π : S ⟶ B} (h : P.HasOneFormKernel π) :
    Module.Finite k (globalOneForms A) :=
  h.2.2.2.elim fun κ hκ => finite_of_kernel (V := globalOneForms A)
    (q := ConnectionLineBundle.pullForms A) (fun _ => ⟨_, rfl⟩) κ hκ.1
    (fun T => (hκ.2 T).1) fun T => (hκ.2 T).2.1

end VectorGroup

section Frames

variable {k : Type u} [Field k] {A T T' : Over (Spec (CommRingCat.of k))} [GrpObj A]
  {g : T' ⟶ T} [IsIso g] {L : ConnectionLineBundle A T} {L' : ConnectionLineBundle A T'}

/-- A map of families on the sections over an open. -/
abbrev mapSections (h : ConnectionLineBundle.Hom g L L') (V : (A ⊗ T).left.Opens) :
    Γ(L.obj, V) →+ Γ(L'.obj, (A ◁ g).left ⁻¹ᵁ V) :=
  (h.map.app V).hom

/-- A map of families over an isomorphism is bijective on sections. -/
theorem bijective_map (h : ConnectionLineBundle.Hom g L L') (V : (A ⊗ T).left.Opens) :
    Function.Bijective (mapSections h V) := by
  have : IsIso (A ◁ g).left := inferInstanceAs (IsIso ((Over.forget _).map (A ◁ g)))
  have := isIso_of_isIso_adjoint _ h.map h.isIso_map
  exact ConcreteCategory.bijective_of_isIso (h.map.app V)

omit [IsIso g] in
/-- A map of families is semilinear. -/
theorem map_smul_section (h : ConnectionLineBundle.Hom g L L') (V : (A ⊗ T).left.Opens)
    (a : Γ((A ⊗ T).left, V)) (s : Γ(L.obj, V)) :
    (mapSections h V) (a • s) = ((A ◁ g).left.app V).hom a • (mapSections h V) s :=
  h.map.app_smul a s

/-- A map of families over an isomorphism takes a frame to a frame. -/
theorem isFrame_map (h : ConnectionLineBundle.Hom g L L') {V : (A ⊗ T).left.Opens}
    {s : Γ(L.obj, V)} (hs : IsFrame L.obj s) :
    IsFrame (V := (A ◁ g).left ⁻¹ᵁ V) L'.obj ((mapSections h V) s) := by
  have : IsIso (A ◁ g).left := inferInstanceAs (IsIso ((Over.forget _).map (A ◁ g)))
  intro W hW
  obtain ⟨W', rfl⟩ : ∃ W', (A ◁ g).left ⁻¹ᵁ W' = W :=
    ⟨inv (A ◁ g).left ⁻¹ᵁ W, by
      rw [← Scheme.Hom.comp_preimage, IsIso.hom_inv_id, Scheme.Hom.id_preimage]⟩
  have hW' : W' ≤ V := by
    intro x hx
    obtain ⟨y, rfl⟩ := (A ◁ g).left.surjective x
    exact hW hx
  have e : restrictModuleSection L'.obj hW ((mapSections h V) s) =
      (mapSections h W') (restrictModuleSection L.obj hW' s) :=
    (ConcreteCategory.congr_hom (h.map.mapPresheaf.naturality (homOfLE hW').op) s).symm
  have hb : Function.Bijective fun a : Γ((A ⊗ T).left, W') =>
      ((A ◁ g).left.app W').hom a • (mapSections h W') (restrictModuleSection L.obj hW' s) := by
    rw [show (fun a : Γ((A ⊗ T).left, W') => ((A ◁ g).left.app W').hom a •
      (mapSections h W') (restrictModuleSection L.obj hW' s)) = (mapSections h W') ∘
        fun a => a • restrictModuleSection L.obj hW' s from
      funext fun a => (map_smul_section h W' a _).symm]
    exact (bijective_map h W').comp (hs W' hW')
  rw [e]
  exact (Function.Bijective.of_comp_iff (f := fun b : Γ((A ⊗ T').left, (A ◁ g).left ⁻¹ᵁ W') =>
    b • (mapSections h W') (restrictModuleSection L.obj hW' s))
    (ConcreteCategory.bijective_of_isIso ((A ◁ g).left.app W'))).1 hb

omit [IsIso g] in
/-- A map of families commutes with the derivatives of global sections. -/
theorem Internal.mapSections_act (h : ConnectionLineBundle.Hom g L L') (P : vectorFields A ⊤)
    (x : Γ(L.obj, ⊤)) :
    L'.connection.act (U := ⊤) (V := (A ◁ g).left ⁻¹ᵁ ⊤) (fun _ _ => trivial) P
        (mapSections h ⊤ x) =
      mapSections h ⊤ (L.connection.act (U := ⊤) (V := ⊤) (fun _ _ => trivial) P x) :=
  (h.isHorizontal.2 ⊤ ⊤ (fun _ _ => trivial) P x).symm

/-- A zero frame means that there are no functions other than zero. -/
theorem subsingleton_of_frame {t : Γ(L'.obj, (A ◁ g).left ⁻¹ᵁ ⊤)}
    (ht : IsFrame L'.obj t) (h0 : t = 0) : Subsingleton Γ((A ⊗ T).left, ⊤) := by
  have : IsIso (A ◁ g).left := inferInstanceAs (IsIso ((Over.forget _).map (A ◁ g)))
  have hr : restrictModuleSection L'.obj (le_refl ((A ◁ g).left ⁻¹ᵁ ⊤)) t = 0 := by
    rw [h0, map_zero]
  have hs : Subsingleton Γ((A ⊗ T').left, (A ◁ g).left ⁻¹ᵁ ⊤) :=
    subsingleton_of_forall_eq 0 fun x => (ht _ le_rfl).1 (by simp only [hr, smul_zero])
  exact (ConcreteCategory.bijective_of_isIso ((A ◁ g).left.app ⊤)).1.subsingleton

set_option maxHeartbeats 1000000 in
-- comparing sections of the modules is slow
/-- If a family over an isomorphic base is the tensor square of the pullback of `P`, then the
derivatives of the sections of `P` and of its tensor square satisfy the product rule. -/
theorem exists_square (h1 : ConnectionLineBundle.Hom g L L') {L2 L3 : ConnectionLineBundle A T'}
    (h2 : ConnectionLineBundle.Hom g L L2) (h3 : ConnectionLineBundle.Hom g L L3)
    (ht : L'.IsTensor L2 L3) {s : Γ(L.obj, ⊤)} (hs : IsFrame L.obj s)
    (P : vectorFields A ⊤) {c : Γ((A ⊗ T).left, ⊤)}
    (hc : L.connection.act (U := ⊤) (V := ⊤) (fun _ _ => trivial) P s = c • s) :
    ∃ b : Γ((A ⊗ T).left, ⊤), (b = 0 → Subsingleton Γ((A ⊗ T).left, ⊤)) ∧
      L.connection.act (U := ⊤) (V := ⊤) (fun _ _ => trivial) P (b • s) = (2 * c * b) • s := by
  obtain ⟨β, -, hlin, hfr, hact, -⟩ := ht
  let W := (A ◁ g).left ⁻¹ᵁ ⊤
  let x := mapSections h1 ⊤ s
  let y := mapSections h2 ⊤ s
  let c' := ((A ◁ g).left.app ⊤).hom c
  have htf : IsFrame L3.obj (β W x y) := hfr _ _ _ (isFrame_map h1 hs) (isFrame_map h2 hs)
  obtain ⟨u, hu⟩ := (bijective_map h3 ⊤).2 (β W x y)
  obtain ⟨b, hb⟩ := (hs ⊤ le_rfl).2 u
  have hb' : b • s = u := (congrArg (b • ·)
    (ConcreteCategory.congr_hom (L.obj.presheaf.map_id (op ⊤)) s).symm).trans hb
  have e1 : L'.connection.act (U := ⊤) (V := W) (fun _ _ => trivial) P x = c' • x :=
    (Internal.mapSections_act h1 P s).trans
      ((congrArg (mapSections h1 ⊤) hc).trans (map_smul_section h1 ⊤ c s))
  have e2 : L2.connection.act (U := ⊤) (V := W) (fun _ _ => trivial) P y = c' • y :=
    (Internal.mapSections_act h2 P s).trans
      ((congrArg (mapSections h2 ⊤) hc).trans (map_smul_section h2 ⊤ c s))
  have e3 : L3.connection.act (U := ⊤) (V := W) (fun _ _ => trivial) P (β W x y) =
      c' • β W x y + c' • β W x y :=
    (hact ⊤ W (fun _ _ => trivial) P x y).trans (congrArg₂ (· + ·)
      ((congrArg (fun z => β W z y) e1).trans (hlin W c' x y).1)
      ((congrArg (β W x) e2).trans (hlin W c' x y).2))
  have e4 : mapSections h3 ⊤ (L.connection.act (U := ⊤) (V := ⊤) (fun _ _ => trivial) P u) =
      mapSections h3 ⊤ (c • u + c • u) :=
    ((Internal.mapSections_act h3 P u).symm.trans ((congrArg (fun z =>
      L3.connection.act (U := ⊤) (V := W) (fun _ _ => trivial) P z) hu).trans e3)).trans
      ((congrArg₂ (· + ·) ((map_smul_section h3 ⊤ c u).trans (congrArg (c' • ·) hu))
        ((map_smul_section h3 ⊤ c u).trans (congrArg (c' • ·) hu))).symm.trans
          (map_add (mapSections h3 ⊤) _ _).symm)
  refine ⟨b, fun h0 => subsingleton_of_frame htf ?_, ?_⟩
  · exact hu.symm.trans ((congrArg (mapSections h3 ⊤)
      (hb'.symm.trans ((congrArg (· • s) h0).trans (zero_smul _ _)))).trans (map_zero _))
  · rw [hb', (bijective_map h3 ⊤).1 e4, ← hb', ← add_smul, ← two_mul, smul_smul]

end Frames

section Twist

variable (k : Type u) [Field k]

/-- The family `d + dT` does not obey the tensor law of the trivial group: it is not its own
tensor square. -/
theorem twist_not_isTensorLaw : ¬ (ofFunction (gm k) (coord k)).IsTensorLaw := fun h => by
  obtain ⟨L₁, L₂, L, ⟨h1⟩, ⟨h2⟩, ⟨h3⟩, ht⟩ := h (pt k) (𝟙 _) (𝟙 _)
  rw [show (𝟙 (pt k) * 𝟙 (pt k) : pt k ⟶ pt k) = 𝟙 (pt k) from
    toUnit_unique _ _] at h3
  have hV : (⊤ : (gm k ⊗ pt k).left.Opens) ≤ (fst (gm k) (pt k)).left ⁻¹ᵁ ⊤ :=
    fun _ _ => trivial
  let one : Γ((ofFunction (gm k) (coord k)).obj, ⊤) := (1 : Γ((gm k ⊗ pt k).left, ⊤))
  let c := pullSection (fst (gm k) (pt k)) hV (coord k)
  have he : vectorFieldApply (euler k) (coord k) = coord k :=
    (euler_coord k).trans (by rw [map_one, _root_.one_mul])
  have hc : (ofFunction (gm k) (coord k)).connection.act hV (euler k) one = c • one :=
    ((push_one_gauge (gm k) (coord k) hV (euler k)).trans (congrArg (pullSection _ hV)
      ((congrArg (vectorFieldApply (euler k)) (restrictSections_self (gm k) ⊤ (coord k))).trans
        he))).trans (_root_.mul_one c).symm
  obtain ⟨b, hb0, hb⟩ := exists_square h1 h2 h3 ht (one_isFrame (gm k) (coord k)) (euler k) hc
  have hd : deriv (coord k) hV (euler k) b = pullSection (fst (gm k) (pt k)) hV
      (algebraMap k _ 2 * coord k) * b := by
    have e : deriv (coord k) hV (euler k) (b * (1 : Γ((gm k ⊗ pt k).left, ⊤))) =
        (2 * c * b) * 1 := hb
    rw [_root_.mul_one, _root_.mul_one] at e
    rw [e, map_mul, map_ofNat, map_ofNat]
  have := hb0 (eq_zero_of_deriv_eq k (c := 1) (d := 2) (by norm_num) (coord k) b hV hd
    (euler_coord k))
  have e := push_fst hV (coord k)
  rw [Subsingleton.elim (pullSection (fst (gm k) (pt k)) hV (coord k)) 0, map_zero] at e
  exact coord_ne_zero k (e.trans (restrictSections_self (gm k) ⊤ (coord k))).symm

end Twist

section MultiplicativeGroup

variable {k : Type u} [Field k]

instance : LocallyOfFiniteType (gm k).hom := by
  change LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap k (LaurentPolynomial k))))
  rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
  exact RingHom.finiteType_algebraMap.2 inferInstance

/-- A family on the multiplicative group has a pullback to every base. -/
theorem exists_pullback {S T : Over (Spec (CommRingCat.of k))}
    (P : ConnectionLineBundle (gm k) S) (a : T ⟶ S) :
    ∃ L : ConnectionLineBundle (gm k) T, Nonempty (ConnectionLineBundle.Hom a P L) :=
  (exists_invariantFrame (G := gm k)).elim fun F => ConnectionLineBundle.exists_hom F a P

/-- Over a point with the trivial group law, the family `d` on the multiplicative group obeys the
tensor law. -/
theorem ofFunction_zero_isTensorLaw : (ofFunction (gm k) 0).IsTensorLaw := fun T a b => by
  obtain ⟨L₁, ⟨h₁⟩⟩ := exists_pullback (ofFunction (gm k) 0) a
  obtain ⟨L₂, ⟨h₂⟩⟩ := exists_pullback (ofFunction (gm k) 0) b
  obtain ⟨L, -, ht⟩ := ConnectionLineBundle.exists_isTensor L₁ L₂
  have hP : (ofFunction (gm k) 0).IsTensor (ofFunction (gm k) 0) (ofFunction (gm k) 0) := by
    simpa only [_root_.add_zero] using ofFunction_isTensor (gm k) 0 0
  obtain rfl : b = a := toUnit_unique _ _
  obtain ⟨h₃⟩ := hP.nonempty_hom ht h₁ h₂
  rw [show b * b = b from toUnit_unique _ _]
  exact ⟨L₁, L₂, L, ⟨h₁⟩, ⟨h₂⟩, ⟨h₃⟩, ht⟩

/-- There is a family with pullbacks at all points whose group law is not the tensor product. -/
theorem exists_not_isTensorLaw (k : Type u) [Field k] :
    ∃ (A : Over (Spec (CommRingCat.of k))) (_ : GrpObj A) (S : Over (Spec (CommRingCat.of k)))
      (_ : GrpObj S) (P : ConnectionLineBundle A S),
      (∀ (T : Over (Spec (CommRingCat.of k))) (a : T ⟶ S),
        ∃ L : ConnectionLineBundle A T, Nonempty (ConnectionLineBundle.Hom a P L)) ∧
      ¬ P.IsTensorLaw :=
  ⟨_, inferInstance, _, inferInstance, ofFunction (gm k) (coord k),
    fun _ => exists_pullback _, twist_not_isTensorLaw k⟩

end MultiplicativeGroup

section Kernel

open Scheme.Modules in
set_option maxHeartbeats 4000000 in
-- comparing sections of the modules is slow
/-- Two families that are the trivial one twisted by the same one-form are isomorphic. -/
theorem Internal.nonempty_hom_of_isTwistOfTrivial {k : Type u} [Field k]
    {A T : Over (Spec (CommRingCat.of k))} [GrpObj A] (F : InvariantFrame A)
    {L L' : ConnectionLineBundle A T} {θ : Γ(T.left, ⊤) ⊗[k] globalOneForms A}
    (h : L.IsTwistOfTrivial θ) (h' : L'.IsTwistOfTrivial θ) :
    Nonempty (ConnectionLineBundle.Hom (𝟙 T) L L') := by
  obtain ⟨s, hs, h0, hd⟩ := h
  obtain ⟨s', hs', h0', hd'⟩ := h'
  obtain ⟨e₁, he₁⟩ := IsGenerator.exists_iso_unit (L := L.obj) (z := s) hs
  obtain ⟨e₂, he₂⟩ := IsGenerator.exists_iso_unit (L := L'.obj) (z := s') hs'
  let e := e₁ ≪≫ e₂.symm
  have hes : (e.hom.app ⊤).hom s = s' :=
    (congrArg (fun x => (e₂.inv.app ⊤).hom x) (he₁.trans he₂.symm)).trans
      (congrArg (fun q : L'.obj ⟶ L'.obj => (Scheme.Modules.Hom.app q ⊤).hom s') e₂.hom_inv_id)
  have hres : ∀ W, (e.hom.app W).hom (restrictModuleSection L.obj le_top s) =
      restrictModuleSection L'.obj (le_top : W ≤ ⊤) s' := fun W =>
    (ConcreteCategory.congr_hom (e.hom.mapPresheaf.naturality (homOfLE le_top).op) s).trans
      (congrArg (restrictModuleSection L'.obj (le_top : W ≤ ⊤)) hes)
  refine ConnectionLineBundle.nonempty_hom_id_of_iso F e (fun i W x => ?_) ?_
  · obtain ⟨a, rfl⟩ := (hs W le_top).2 x
    have d₁ := (F.isDerivativeAlong_frameAct L.connection i).smul W a
      (restrictModuleSection L.obj le_top s)
    have d₂ := (F.isDerivativeAlong_frameAct L'.connection i).smul W a
      (restrictModuleSection L'.obj le_top s')
    have v₁ : F.frameAct L.connection i W (restrictModuleSection L.obj le_top s) =
        formValue (V := W) (U := ⊤) (fun _ _ => trivial) (F.field i) θ •
          restrictModuleSection L.obj le_top s := hd ⊤ W (fun _ _ => trivial) (F.field i)
    have v₂ : F.frameAct L'.connection i W (restrictModuleSection L'.obj le_top s') =
        formValue (V := W) (U := ⊤) (fun _ _ => trivial) (F.field i) θ •
          restrictModuleSection L'.obj le_top s' := hd' ⊤ W (fun _ _ => trivial) (F.field i)
    have lin : ∀ (b : Γ((A ⊗ T).left, W)) (y : Γ(L.obj, W)),
        (e.hom.app W).hom (b • y) = b • (e.hom.app W).hom y := fun b y => e.hom.app_smul b y
    let φ : Γ((A ⊗ T).left, W) := formValue (V := W) (U := ⊤) (fun _ _ => trivial) (F.field i) θ
    let D : Γ((A ⊗ T).left, W) := globalDerivation (F.lift T i) W a
    let r : Γ(L.obj, W) := restrictModuleSection L.obj le_top s
    let r' : Γ(L'.obj, W) := restrictModuleSection L'.obj le_top s'
    have l₁ : (e.hom.app W).hom (F.frameAct L.connection i W (a • r)) = D • r' + a • (φ • r') :=
      ((congrArg (e.hom.app W).hom (d₁.trans (congrArg (fun y => D • r + a • y) v₁))).trans
        (map_add (e.hom.app W).hom (D • r) (a • (φ • r)))).trans (congrArg₂ (· + ·)
          ((lin D r).trans (congrArg (D • ·) (hres W)))
          ((lin a (φ • r)).trans (congrArg (a • ·)
            ((lin φ r).trans (congrArg (φ • ·) (hres W))))))
    have l₂ : F.frameAct L'.connection i W (a • r') = D • r' + a • (φ • r') :=
      d₂.trans (congrArg (fun y => D • r' + a • y) v₂)
    exact l₁.trans (l₂.symm.trans (congrArg (F.frameAct L'.connection i W)
      ((lin a r).trans (congrArg (a • ·) (hres W))).symm))
  · ext W x
    obtain ⟨a, rfl⟩ := (hs W le_top).2 x
    have lin : (e.hom.app W).hom (a • restrictModuleSection L.obj le_top s) =
        a • restrictModuleSection L'.obj le_top s' :=
      (e.hom.app_smul a _).trans (congrArg (a • ·) (hres W))
    refine (congrArg (L'.atZero W) lin).trans ((L'.atZero_smul (V := W) a _).trans
      (Eq.trans ?_ (L.atZero_smul (V := W) a _).symm))
    refine congrArg (_ * ·) (((L'.atZero_res (le_top : W ≤ ⊤) s').symm).trans
      (Eq.trans ?_ (L.atZero_res (le_top : W ≤ ⊤) s)))
    rw [h0, h0']

set_option maxHeartbeats 1000000 in
-- morphisms into a product are slow to unify
/-- For a universal family the point whose families are the trivial one twisted by a given
one-form is unique. -/
theorem Internal.eq_of_isTwistOfTrivial {k : Type u} [Field k]
    {A S T : Over (Spec (CommRingCat.of k))} [GrpObj A] [IsCommMonObj A] (F : InvariantFrame A)
    {P : ConnectionLineBundle A S} (hP : P.IsUniversal) {g g' : T ⟶ S}
    {θ : Γ(T.left, ⊤) ⊗[k] globalOneForms A}
    (hg : ∀ L : ConnectionLineBundle A T, Nonempty (ConnectionLineBundle.Hom g P L) →
      L.IsTwistOfTrivial θ)
    (hg' : ∀ L : ConnectionLineBundle A T, Nonempty (ConnectionLineBundle.Hom g' P L) →
      L.IsTwistOfTrivial θ) : g = g' := by
  obtain ⟨L, hL⟩ := ConnectionLineBundle.exists_hom F g P
  obtain ⟨L', hL'⟩ := ConnectionLineBundle.exists_hom F g' P
  obtain ⟨i⟩ := Internal.nonempty_hom_of_isTwistOfTrivial F (hg' L' hL') (hg L hL)
  refine (hP T L).unique hL ?_
  have c := ConnectionLineBundle.nonempty_hom_comp hL'.some i
  rw [Category.id_comp] at c
  exact c

end Kernel

section Forgetful

variable {k : Type u} [Field k] {A S B : Over (Spec (CommRingCat.of k))} [GrpObj A]

/-- The map is forgetful when the bundle of the family is the pullback of the given one. -/
theorem isForgetfulMap_of_iso (P : ConnectionLineBundle A S) (Q : RigidifiedLineBundle η[A] B)
    (π : S ⟶ B) (e : P.obj ≅ (Q.pullback π).bundle.1) : P.IsForgetfulMap Q π :=
  fun T f L ⟨h⟩ => by
    obtain ⟨e', -⟩ := Q.pullback_comp π f
    have := h.isIso_map
    exact ⟨(asIso (((Scheme.Modules.pullbackPushforwardAdjunction (A ◁ f).left).homEquiv _ _).symm
      h.map)).symm ≪≫ (Scheme.Modules.pullback (A ◁ f).left).mapIso e ≪≫ e'⟩

/-- The map is forgetful exactly when the bundle of the family is the pullback of the given one. -/
theorem isForgetfulMap_iff {P : ConnectionLineBundle A S} {Q : RigidifiedLineBundle η[A] B}
    {π : S ⟶ B} : P.IsForgetfulMap Q π ↔ Nonempty (P.obj ≅ (Q.pullback π).bundle.1) :=
  ⟨fun h => Category.id_comp π ▸ h S (𝟙 S) P P.nonempty_hom_self,
    fun ⟨e⟩ => isForgetfulMap_of_iso P Q π e⟩

/-- A rigidified bundle over a group without vector fields, as a family with connection. -/
def ofRigidified (hA : ∀ (U : A.left.Opens) (P : vectorFields A U), P = 0)
    (Q : RigidifiedLineBundle η[A] S) : ConnectionLineBundle A S where
  obj := Q.bundle.1
  isInvertible := Q.bundle.2
  connection :=
    { isPullback := IsPullback.of_hasPullback _ _
      act := fun _ => 0
      act_map := fun h i P s => map_zero _
      act_restrict := fun _ _ _ _ => rfl
      act_smul := fun h a P s => (smul_zero _).symm
      act_leibniz := fun {U V} h a P s => by
        rw [hA U P]
        change (0 : Γ(Q.bundle.1, V)) =
          pullSection _ h (0 : Γ(A.left, U)) • s + pullSection _ h a • (0 : Γ(Q.bundle.1, V))
        rw [map_zero, zero_smul, smul_zero, add_zero]
      act_const := fun h hW r P s => (smul_zero _).symm
      act_lie := fun h P Q' s => (sub_zero _).symm }
  rigidification := (Scheme.Modules.pullbackPushforwardAdjunction
    (zeroSection A S).left).homEquiv _ _ Q.rigidification.hom
  isIso_rigidification := by
    exact (congrArg IsIso (Equiv.symm_apply_apply _ _)).mpr Q.rigidification.isIso_hom

end Forgetful

section TwoComponents

open TwoPointGroup

/-- Some map forgetting the connection has a family with a non-trivial bundle. -/
theorem exists_isForgetfulMap :
    ∃ (A : Over (Spec (CommRingCat.of ℚ))) (_ : GrpObj A)
      (S B : Over (Spec (CommRingCat.of ℚ))) (P : ConnectionLineBundle A S)
      (Q : RigidifiedLineBundle η[A] B) (π : S ⟶ B),
      P.IsForgetfulMap Q π ∧ IsEmpty (P.obj ≅ SheafOfModules.unit (A ⊗ S).left.ringCatSheaf) := by
  obtain ⟨T, Q, hQ⟩ := exists_nontrivial_family
  obtain ⟨e, -⟩ := Q.pullback_id
  let P := ofRigidified (A := space ℚ) (S := T) (fun _ P => vectorField_eq_zero (k := ℚ) P) Q
  exact ⟨_, inferInstance, T, T, P, Q, 𝟙 T, isForgetfulMap_of_iso P Q (𝟙 T) e.symm, hQ⟩

/-- Some map does not forget the connection: the bundle of the family is not the given one. -/
theorem exists_not_isForgetfulMap :
    ∃ (A : Over (Spec (CommRingCat.of ℚ))) (_ : GrpObj A)
      (S B : Over (Spec (CommRingCat.of ℚ))) (P : ConnectionLineBundle A S)
      (Q : RigidifiedLineBundle η[A] B) (π : S ⟶ B), ¬ P.IsForgetfulMap Q π := by
  obtain ⟨T, Q, hQ⟩ := exists_nontrivial_family
  let O : RigidifiedLineBundle η[space ℚ] T :=
    ⟨Scheme.LineBundle.trivial _, Scheme.Modules.pullbackUnitIso _⟩
  obtain ⟨e, -⟩ := Q.pullback_id
  obtain ⟨e', -⟩ := Q.pullback_comp (𝟙 T) (𝟙 T)
  refine ⟨_, inferInstance, T, T,
    ofRigidified (A := space ℚ) (fun _ P => vectorField_eq_zero (k := ℚ) P) O, Q, 𝟙 T,
    fun h => ?_⟩
  obtain ⟨f⟩ := h T (𝟙 T) _ (ConnectionLineBundle.nonempty_hom_self _)
  rw [Category.id_comp] at f
  exact hQ.false (e.symm ≪≫ f.symm)

end TwoComponents

section AbelianVariety

open FurtherNotions
open ConnectionLineBundle (IsTensor Hom)

/-- The law is read at all points and not only at the rational ones: it is the tensor product
exactly when it is so for the universal pair of points, the two projections of `S × S`. -/
theorem isTensorLaw_iff_universalPair {k : Type u} [Field k]
    {A S : Over (Spec (CommRingCat.of k))} [GrpObj A] [IsCommMonObj A] [LocallyOfFiniteType A.hom]
    [GrpObj S] (P : ConnectionLineBundle A S) :
    P.IsTensorLaw ↔ ∃ L₁ L₂ L : ConnectionLineBundle A (S ⊗ S), Nonempty (Hom (fst S S) P L₁) ∧
      Nonempty (Hom (snd S S) P L₂) ∧ Nonempty (Hom (fst S S * snd S S) P L) ∧
        IsTensor L₁ L₂ L := by
  refine ⟨fun h => h _ _ _, fun ⟨L₁, L₂, L, ⟨f₁⟩, ⟨f₂⟩, ⟨f⟩, ht⟩ T a b => ?_⟩
  obtain ⟨F⟩ := exists_invariantFrame (G := A)
  obtain ⟨M₁, ⟨g₁⟩⟩ := ConnectionLineBundle.exists_hom F (lift a b) L₁
  obtain ⟨M₂, ⟨g₂⟩⟩ := ConnectionLineBundle.exists_hom F (lift a b) L₂
  obtain ⟨M, -, hM⟩ := ConnectionLineBundle.exists_isTensor M₁ M₂
  obtain ⟨g⟩ := ht.nonempty_hom hM g₁ g₂
  have e : lift a b ≫ (fst S S * snd S S) = a * b := by simp [MonObj.comp_mul]
  exact ⟨M₁, M₂, M, lift_fst a b ▸ ConnectionLineBundle.nonempty_hom_comp f₁ g₁,
    lift_snd a b ▸ ConnectionLineBundle.nonempty_hom_comp f₂ g₂,
    e ▸ ConnectionLineBundle.nonempty_hom_comp f g, hM⟩

/-- If the law of the base of a universal family on an abelian variety is the tensor product, then
the sum of two points is the only point whose family is the tensor product of theirs. -/
theorem nonempty_hom_iff_eq_mul {k : Type u} [Field k] [IsAlgClosed k]
    {A S T : Over (Spec (CommRingCat.of k))} [GrpObj A] [IsAbelianVariety A] [GrpObj S]
    {P : ConnectionLineBundle A S} (hP : P.IsUniversal) (hT : P.IsTensorLaw) {a b c : T ⟶ S}
    {L₁ L₂ L : ConnectionLineBundle A T} (h₁ : Nonempty (Hom a P L₁)) (h₂ : Nonempty (Hom b P L₂))
    (h : IsTensor L₁ L₂ L) : Nonempty (Hom c P L) ↔ c = a * b := by
  obtain ⟨m, hm, -⟩ := ConnectionFamily.exists_tensorPoint hP T
  obtain ⟨M₁, M₂, M, g₁, g₂, g, hM⟩ := hT T a b
  rw [(hm g₁ g₂ hM).1 g]
  exact hm h₁ h₂ h

/-- Some abelian variety over the algebraic numbers has a universal family over a group, not of
exponent two, whose law is the tensor product. -/
theorem exists_isTensorLaw : ∃ (A : Over (Spec (CommRingCat.of (AlgebraicClosure ℚ))))
    (_ : GrpObj A) (_ : IsAbelianVariety A) (S : Over (Spec (CommRingCat.of (AlgebraicClosure ℚ))))
    (_ : GrpObj S) (P : ConnectionLineBundle A S), P.IsUniversal ∧ P.IsTensorLaw ∧
      ∃ a : 𝟙_ _ ⟶ S, a * a ≠ 1 := by
  obtain ⟨A, i, hA, -, -, -, -, -, -, h0, -⟩ :=
    exists_isDualAbelianVariety_positive (AlgebraicClosure ℚ)
  have := IsAbelianVariety.isIntegral A
  obtain ⟨g, hg⟩ := DualAbelianVariety.exists_topologicalKrullDim_eq A.hom
  obtain ⟨S, j, P, hP, hT, -, -, h⟩ := ConnectionFamily.exists_isUniversal hg
  exact ⟨A, i, hA, S, j, P, hP, hT, h (Nat.pos_of_ne_zero fun h => by simp [hg, h] at h0)⟩

/-- The one-form of the families at a point is pulled back with the point. -/
theorem Internal.eq_pullForms {k : Type u} [Field k] [IsAlgClosed k]
    {A S T T' : Over (Spec (CommRingCat.of k))} [GrpObj A] [IsAbelianVariety A]
    {P : ConnectionLineBundle A S} {x : T ⟶ S} {y : T' ⟶ S} {f : T' ⟶ T} (h : f ≫ x = y)
    {θ : Γ(T.left, ⊤) ⊗[k] globalOneForms A} {θ' : Γ(T'.left, ⊤) ⊗[k] globalOneForms A}
    (hx : ∀ L : ConnectionLineBundle A T, Nonempty (Hom x P L) → L.IsTwistOfTrivial θ)
    (hy : ∀ L : ConnectionLineBundle A T', Nonempty (Hom y P L) → L.IsTwistOfTrivial θ') :
    θ' = ConnectionLineBundle.pullForms A f θ := by
  have := IsAbelianVariety.isCommMonObj A
  have := IsAbelianVariety.smooth A
  have hF := exists_invariantFrame (G := A)
  obtain ⟨F⟩ := hF
  have hL := ConnectionLineBundle.exists_hom F x P
  obtain ⟨L, ⟨l⟩⟩ := hL
  have hM := ConnectionLineBundle.exists_hom F f L
  obtain ⟨M, ⟨m⟩⟩ := hM
  exact ConnectionLineBundle.IsTwistOfTrivial.Internal.unique
    (hy M (h ▸ ConnectionLineBundle.nonempty_hom_comp l m)) ((hx L ⟨l⟩).pullForm m)

/-- On an abelian variety the homomorphisms from the one-forms are natural by themselves, as the
one-form of a family is unique. -/
theorem Internal.hasOneFormKernel_iff_forall {k : Type u} [Field k] [IsAlgClosed k]
    {A S B : Over (Spec (CommRingCat.of k))} [GrpObj A] [IsAbelianVariety A] [GrpObj S] [GrpObj B]
    {P : ConnectionLineBundle A S} {π : S ⟶ B} :
    P.HasOneFormKernel π ↔ IsMonHom π ∧ Flat π.left ∧ Surjective π.left ∧
      ∀ T : Over (Spec (CommRingCat.of k)),
        ∃ κ : Multiplicative (Γ(T.left, ⊤) ⊗[k] globalOneForms A) →* (T ⟶ S),
          Function.Injective κ ∧ (∀ f : T ⟶ S, f ≫ π = 1 ↔ f ∈ Set.range κ) ∧
          ∀ θ (L : ConnectionLineBundle A T), Nonempty (Hom (κ (.ofAdd θ)) P L) →
            L.IsTwistOfTrivial θ := by
  refine and_congr_right' (and_congr_right' (and_congr_right'
    ⟨fun h T => h.elim fun κ hκ => ⟨κ T, hκ.2 T⟩, fun h => ?_⟩))
  choose κ hi hr hκ using h
  refine ⟨κ, fun T T' f θ => ?_, fun T => ⟨hi T, hr T, hκ T⟩⟩
  have h : f ≫ κ T (.ofAdd θ) ∈ Set.range (κ T') := (hr T' _).1 (by
    rw [Category.assoc, (hr T _).2 ⟨_, rfl⟩, MonObj.comp_one])
  exact h.elim fun θ' h => h.symm.trans
    (congrArg (κ T' <| .ofAdd ·) (Internal.eq_pullForms h.symm (hκ T θ) (hκ T' θ'.toAdd)))

/-- Some abelian variety with a one-form other than zero has, over its dual, a universal family
whose base obeys the tensor law and has the vector group of the one-forms as kernel. -/
theorem exists_hasOneFormKernel_nontrivial :
    ∃ (A B : Over (Spec (CommRingCat.of (AlgebraicClosure ℚ)))) (_ : GrpObj A) (_ : GrpObj B)
      (_ : IsAbelianVariety A) (Q : RigidifiedLineBundle η[A] B),
      IsDualAbelianVariety A B Q ∧ Nontrivial (globalOneForms A) ∧
      ∃ (S : Over (Spec (CommRingCat.of (AlgebraicClosure ℚ)))) (_ : GrpObj S)
        (P : ConnectionLineBundle A S) (π : S ⟶ B),
        P.IsUniversal ∧ P.IsTensorLaw ∧ P.IsForgetfulMap Q π ∧ P.HasOneFormKernel π := by
  have h := exists_isDualAbelianVariety_positive (AlgebraicClosure ℚ)
  obtain ⟨A, i, hA, B, j, Q, hQ, hQT, hB, h0, -⟩ := h
  have := IsAbelianVariety.isIntegral A
  have := IsAbelianVariety.smooth A
  have := IsAbelianVariety.isCommMonObj A
  have h := DualAbelianVariety.exists_topologicalKrullDim_eq A.hom
  obtain ⟨g, hg⟩ := h
  have h := exists_invariantFrame (G := A)
  obtain ⟨F⟩ := h
  have : NeZero F.rank := ⟨fun h => by simp [hg, ← F.rank_eq hg, h] at h0⟩
  refine ⟨A, B, i, j, hA, Q, hQ, F.oneFormsEquiv.toEquiv.nontrivial, ?_⟩
  obtain ⟨S, l, P, π, hP, hT, -, -, -, -, -, -, -, -, hπ, hK⟩ := exists_connectionModuli hg hQ hQT
  exact ⟨S, l, P, π, hP, hT, hπ, hK⟩

/-- An element of a vector space is zero if it is zero with coefficients in an algebra. -/
theorem eq_zero_of_tmul_eq_zero {k R V : Type*} [Field k] [CommRing R] [Nontrivial R] [Algebra k R]
    [AddCommMonoid V] [Module k V] {v : V} (h : (1 : R) ⊗ₜ[k] v = 0) : v = 0 :=
  let _ := Module.addCommMonoidToAddCommGroup k (M := V)
  Module.Flat.tensorProduct_mk_injective k V R (h.trans (TensorProduct.tmul_zero _ _).symm)

/-- If the one-forms are the kernel both for a family and for its pullback along the constant map,
there are none but zero. -/
theorem Internal.subsingleton_of_hasOneFormKernel {k : Type u} [Field k] [IsAlgClosed k]
    {A S B : Over (Spec (CommRingCat.of k))} [GrpObj A] [IsAbelianVariety A] [GrpObj S] [GrpObj B]
    {P P' : ConnectionLineBundle A S} {π : S ⟶ B} (h : P.HasOneFormKernel π)
    (h' : P'.HasOneFormKernel π) (l : ConnectionLineBundle.Hom (1 : S ⟶ S) P P') :
    Subsingleton (globalOneForms A) := by
  have := IsAbelianVariety.isCommMonObj A
  have := IsAbelianVariety.smooth A
  have hF := exists_invariantFrame (G := A)
  obtain ⟨F⟩ := hF
  have hK := h.2.2.2
  have hK' := h'.2.2.2
  obtain ⟨κ, -, hκ⟩ := hK
  obtain ⟨κ', -, hκ'⟩ := hK'
  have hT : ∃ T : Over (Spec (CommRingCat.of k)), Nontrivial Γ(T.left, ⊤) :=
    ⟨𝟙_ _, (Scheme.ΓSpecIso (CommRingCat.of _)).commRingCatIsoToRingEquiv.nontrivial⟩
  obtain ⟨T, _⟩ := hT
  refine subsingleton_of_forall_eq 0 fun ω =>
    eq_zero_of_tmul_eq_zero (k := k) (R := Γ(T.left, ⊤)) ?_
  have hL := ConnectionLineBundle.exists_hom F (κ' T (.ofAdd (1 ⊗ₜ ω))) P'
  obtain ⟨L, ⟨m⟩⟩ := hL
  have h0 := ConnectionLineBundle.nonempty_hom_comp l m
  rw [MonObj.comp_one, ← map_one (κ T)] at h0
  exact ConnectionLineBundle.IsTwistOfTrivial.Internal.unique ((hκ' T).2.2 _ L ⟨m⟩)
    ((hκ T).2.2 0 L h0)

/-- The families count, and not only the groups: over the extension of some abelian variety by the
one-forms there is another family, a constant one, that does not have them as kernel. -/
theorem exists_family_not_hasOneFormKernel :
    ∃ (A S B : Over (Spec (CommRingCat.of (AlgebraicClosure ℚ)))) (_ : GrpObj A) (_ : GrpObj S)
      (_ : GrpObj B) (P P' : ConnectionLineBundle A S) (π : S ⟶ B),
      P.HasOneFormKernel π ∧ ¬ P'.HasOneFormKernel π := by
  have h := exists_hasOneFormKernel_nontrivial
  obtain ⟨A, B, i, j, _, Q, -, hA, S, l, P, π, -, -, -, hK⟩ := h
  have := IsAbelianVariety.isCommMonObj A
  have := IsAbelianVariety.smooth A
  have hF := exists_invariantFrame (G := A)
  obtain ⟨F⟩ := hF
  have hP := ConnectionLineBundle.exists_hom F (1 : S ⟶ S) P
  obtain ⟨P', ⟨m⟩⟩ := hP
  exact ⟨A, S, B, i, l, j, P, P', π, hK, fun h => not_subsingleton_iff_nontrivial.2 hA
    (Internal.subsingleton_of_hasOneFormKernel hK h m)⟩

end AbelianVariety

end ClassicalLanglands.ConnectionModuliTests

end
