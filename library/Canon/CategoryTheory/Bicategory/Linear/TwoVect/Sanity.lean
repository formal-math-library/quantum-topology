import Canon.CategoryTheory.Bicategory.Linear.TwoVect
import Canon.Lemmas.HandleCalculus.CompletedMonoidal.Structure
import Canon.Lemmas.HandleCalculus.CompletedTensor.AlgebraModel
import Canon.TensorCat.DeligneIdempotent.Sanity
import Mathlib.CategoryTheory.Preadditive.Mat
import Mathlib.Algebra.Algebra.Subalgebra.Centralizer
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.CategoryTheory.Idempotents.Basic
import Mathlib.CategoryTheory.Preadditive.SingleObj
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Matrix.Basis

/-!
# Tests for the group of bimodule maps and for the 2-category of linear categories

`Bimod.homAddSubgroup M N` is the additive group of the maps `M.X ⟶ N.X` that commute with the
left and the right action.  The tests

* identify its members with the morphisms `M ⟶ N` of Mathlib's category of bimodules, and show
  that they contain the identities and are closed under composition;
* recover a bimodule map out of the regular bimodule from the image of the unit, through either
  action;
* compute it for the regular bimodule of an algebra `A` over a field: the bimodule endomorphisms
  are the multiplications by the elements of the centre of `A`.  For the `2 × 2` matrices the
  multiplications by a scalar matrix are bimodule maps, and the left and the right multiplication
  by a matrix unit, which are linear over one side only, are not.

`CauchyCompleteLinCat k` is a `k`-linear category with finite direct sums and split idempotents,
and `TwoVect k` is the 2-category of these, with the `k`-linear functors and all their natural
transformations.  The tests

* take the category of all vector spaces as an object, derive a zero object, binary direct sums
  and the splitting of idempotents in every object, and exclude `k` as a category with one object;
* show that the identities, the composition of 1-cells, the vertical composition and the whiskering
  of 2-cells are those of functors and natural transformations, and that the associator and the
  unitors have identity components;
* show that the functor under a 1-cell preserves sums and scalar multiples, that every linear
  functor is a 1-cell and that the 2-cells are all the natural transformations; a constant
  functor at the line (not additive) and the complex conjugate of a complex vector space
  (additive, not linear) are not 1-cells;
* compute the 2-cells from the identity of `Vect` to itself: they are the scalars of `k`, so not
  all of them are invertible;
* take linear equivalences of categories to equivalences in `TwoVect k` and back;
* link the 2-category to its completed tensor product: a symmetric monoidal structure of the kind
  `HandleCalculus.CompletedTensor.CompletedSymMonBicat` exists on this very bicategory, any two
  of its objects have a completed product, and the product of the projective modules of two
  algebras is that of the tensor product of the algebras;
* show that the 2-category leaves no choice in this product: 1-cells out of it are the bilinear
  functors, and two structures of that kind have equivalent products of any two objects;
* exclude matrices over a ring with an idempotent, which have direct sums but unsplit idempotents.
-/

noncomputable section

namespace Bimod.HomAddSubgroupSanity

open CategoryTheory MonoidalCategory

universe u

section General

variable {C : Type*} [Category C] [MonoidalCategory C] [Preadditive C] [MonoidalPreadditive C]
  {A B : Mon C}

/-- The members of `homAddSubgroup M N` are the underlying maps of the morphisms `M ⟶ N` of
Mathlib's category of bimodules. -/
theorem mem_iff_exists_hom (M N : Bimod A B) (h : M.X ⟶ N.X) :
    h ∈ homAddSubgroup M N ↔ ∃ f : M ⟶ N, f.hom = h :=
  ⟨fun hh => ⟨⟨h, hh.1, hh.2⟩, rfl⟩, by rintro ⟨f, rfl⟩; exact ⟨f.left_act_hom, f.right_act_hom⟩⟩

/-- The identity is a bimodule map. -/
theorem id_mem (M : Bimod A B) : 𝟙 M.X ∈ homAddSubgroup M M :=
  (mem_iff_exists_hom M M _).2 ⟨𝟙 M, rfl⟩

/-- Bimodule maps are closed under composition. -/
theorem comp_mem {M N P : Bimod A B} {f : M.X ⟶ N.X} {g : N.X ⟶ P.X}
    (hf : f ∈ homAddSubgroup M N) (hg : g ∈ homAddSubgroup N P) :
    f ≫ g ∈ homAddSubgroup M P := by
  obtain ⟨f', rfl⟩ := (mem_iff_exists_hom M N f).1 hf
  obtain ⟨g', rfl⟩ := (mem_iff_exists_hom N P g).1 hg
  exact (mem_iff_exists_hom M P _).2 ⟨f' ≫ g', rfl⟩

/-- A bimodule map out of the regular bimodule is the left action on the image of the unit. -/
theorem eq_unit_actLeft {N : Bimod A A} {h : A.X ⟶ N.X}
    (hh : h ∈ homAddSubgroup (regular A) N) :
    h = (ρ_ A.X).inv ≫ (A.X ◁ (MonObj.one ≫ h)) ≫ N.actLeft := by
  have h1 : MonObj.mul ≫ h = (A.X ◁ h) ≫ N.actLeft := hh.1
  rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, ← h1, ← Category.assoc (A.X ◁ _),
    MonObj.mul_one, Iso.inv_hom_id_assoc]

/-- A bimodule map out of the regular bimodule is the right action on the image of the unit. -/
theorem eq_unit_actRight {N : Bimod A A} {h : A.X ⟶ N.X}
    (hh : h ∈ homAddSubgroup (regular A) N) :
    h = (λ_ A.X).inv ≫ ((MonObj.one ≫ h) ▷ A.X) ≫ N.actRight := by
  have h1 : MonObj.mul ≫ h = (h ▷ A.X) ≫ N.actRight := hh.2
  rw [MonoidalCategory.comp_whiskerRight, Category.assoc, ← h1, ← Category.assoc (_ ▷ A.X),
    MonObj.one_mul, Iso.inv_hom_id_assoc]

end General

/-! ### The regular bimodule of an algebra -/

section Algebra

variable (K : Type u) [Field K]

/-- A `K`-algebra as a monoid object in the category of `K`-vector spaces. -/
abbrev monOf (A : Type u) [Ring A] [Algebra K A] : Mon (ModuleCat.{u} K) :=
  ModuleCat.MonModuleEquivalenceAlgebra.inverse.obj (AlgCat.of K A)

variable (A : Type u) [Ring A] [Algebra K A]

/-- The left action of the regular bimodule of `A` on pure tensors is the multiplication. -/
theorem regular_actLeft_tmul (a x : A) :
    (regular (monOf K A)).actLeft.hom (a ⊗ₜ[K] x) = a * x :=
  rfl

/-- The bimodule endomorphisms of the regular bimodule of an algebra `A` are the multiplications
by the elements of the centre of `A`. -/
theorem mem_regular_iff (h : A →ₗ[K] A) :
    ModuleCat.ofHom h ∈ homAddSubgroup (regular (monOf K A)) (regular (monOf K A)) ↔
      ∃ z ∈ Subalgebra.center K A, ∀ x : A, h x = x * z := by
  constructor
  · rintro ⟨hl, hr⟩
    have hl' : ∀ a x : A, h (a * x) = a * h x := fun a x =>
      congrArg (fun φ => φ.hom (a ⊗ₜ[K] x)) hl
    have hr' : ∀ x b : A, h (x * b) = h x * b := fun x b =>
      congrArg (fun φ => φ.hom (x ⊗ₜ[K] b)) hr
    refine ⟨h 1, Subalgebra.mem_center_iff.2 fun b => ?_, fun x => ?_⟩
    · rw [← hl', ← hr', mul_one, one_mul]
    · rw [← hl', mul_one]
  · rintro ⟨z, hz, hx⟩
    have hz' := Subalgebra.mem_center_iff.1 hz
    constructor
    · refine ModuleCat.MonoidalCategory.tensor_ext fun (a x : A) => ?_
      change h (a * x) = a * h x
      rw [hx, hx, mul_assoc]
    · refine ModuleCat.MonoidalCategory.tensor_ext fun (x b : A) => ?_
      change h (x * b) = h x * b
      rw [hx, hx, mul_assoc, mul_assoc, hz' b]

/-- The multiplication by a scalar is a bimodule endomorphism of the regular bimodule. -/
theorem smul_mem (c : K) :
    ModuleCat.ofHom (c • LinearMap.id : A →ₗ[K] A) ∈
      homAddSubgroup (regular (monOf K A)) (regular (monOf K A)) :=
  (mem_regular_iff K A _).2 ⟨algebraMap K A c, Subalgebra.algebraMap_mem _ c, fun x => by
    rw [LinearMap.smul_apply, LinearMap.id_apply, ← Algebra.commutes, Algebra.smul_def]⟩

end Algebra

/-! ### Matrices: maps linear over one side only -/

/-- The right multiplication by the matrix unit `E₁₂`, a map of left modules over the `2 × 2`
rational matrices, is not a bimodule map. -/
theorem mulRight_single_not_mem :
    ModuleCat.ofHom (LinearMap.mulRight ℚ (Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℚ))) ∉
      homAddSubgroup (regular (monOf ℚ (Matrix (Fin 2) (Fin 2) ℚ)))
        (regular (monOf ℚ (Matrix (Fin 2) (Fin 2) ℚ))) := by
  intro hmem
  obtain ⟨z, hz, hx⟩ := (mem_regular_iff ℚ _ _).1 hmem
  have h1 := hx 1
  rw [LinearMap.mulRight_apply, one_mul, one_mul] at h1
  have h2 := Subalgebra.mem_center_iff.1 hz (Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : ℚ))
  rw [← h1, Matrix.single_mul_single_same, Matrix.single_mul_single_of_ne _ _ _ _ (by decide)]
    at h2
  have h3 := congrFun (congrFun h2 0) 1
  simp at h3

/-- The left multiplication by the matrix unit `E₁₂`, a map of right modules over the `2 × 2`
rational matrices, is not a bimodule map. -/
theorem mulLeft_single_not_mem :
    ModuleCat.ofHom (LinearMap.mulLeft ℚ (Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℚ))) ∉
      homAddSubgroup (regular (monOf ℚ (Matrix (Fin 2) (Fin 2) ℚ)))
        (regular (monOf ℚ (Matrix (Fin 2) (Fin 2) ℚ))) := by
  intro hmem
  obtain ⟨z, hz, hx⟩ := (mem_regular_iff ℚ _ _).1 hmem
  have h1 := hx 1
  rw [LinearMap.mulLeft_apply, mul_one, one_mul] at h1
  have h2 := Subalgebra.mem_center_iff.1 hz (Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : ℚ))
  rw [← h1, Matrix.single_mul_single_same, Matrix.single_mul_single_of_ne _ _ _ _ (by decide)]
    at h2
  have h3 := congrFun (congrFun h2 0) 1
  simp at h3

end Bimod.HomAddSubgroupSanity

/-! ### The 2-category of Cauchy complete linear categories -/

namespace CategoryTheory.TwoVectSanity

open Limits _root_.CategoryTheory.Bicategory

universe u

section Objects

variable {k : Type u} [Field k]

/-- An object of `2Vect_k` has a zero object, the empty direct sum. -/
theorem hasZeroObject (C : CauchyCompleteLinCat.{u, u, u + 1} k) : HasZeroObject C.carrier :=
  hasZeroObject_of_hasFiniteBiproducts _

/-- An object of `2Vect_k` has direct sums of two objects. -/
theorem hasBinaryBiproducts (C : CauchyCompleteLinCat.{u, u, u + 1} k) :
    HasBinaryBiproducts C.carrier :=
  hasBinaryBiproducts_of_finite_biproducts _

/-- In an object of `2Vect_k` every idempotent splits. -/
theorem exists_split (C : CauchyCompleteLinCat.{u, u, u + 1} k) (X : C.carrier) (p : X ⟶ X)
    (hp : p ≫ p = p) : ∃ (Y : C.carrier) (i : Y ⟶ X) (e : X ⟶ Y), i ≫ e = 𝟙 Y ∧ e ≫ i = p :=
  C.isCauchyComplete.toIsIdempotentComplete.idempotents_split X p hp

/-- The field `k`, seen as a linear category with one object, is not equivalent to an object of
`2Vect_k`: the endomorphisms of a zero object would correspond to the elements of `k`. -/
theorem not_equivalence_singleObj (C : CauchyCompleteLinCat.{u, u, u + 1} k) :
    IsEmpty (C.carrier ≌ SingleObj k) := by
  refine ⟨fun e => ?_⟩
  obtain ⟨⟨Z, hZ⟩⟩ := hasZeroObject C
  have hsub : Subsingleton (Z ⟶ Z) := ⟨fun f g => hZ.eq_of_src f g⟩
  have hk : Subsingleton (e.functor.obj Z ⟶ e.functor.obj Z) :=
    (e.fullyFaithfulFunctor.homEquiv (X := Z) (Y := Z)).symm.subsingleton
  exact one_ne_zero (α := k) (hk.elim (1 : k) 0)

/-- The category of all vector spaces over `k` is Cauchy complete. -/
abbrev vect (k : Type u) [Field k] : CauchyCompleteLinCat.{u, u, u + 1} k :=
  { carrier := ModuleCat.{u} k
    isCauchyComplete :=
      { toHasFiniteBiproducts := Abelian.hasFiniteBiproducts
        toIsIdempotentComplete := inferInstance } }

/-- A Cauchy complete linear category as an object of `2Vect_k`. -/
abbrev obj (C : CauchyCompleteLinCat.{u, u, u + 1} k) : TwoVect.{u, u, u + 1} k :=
  ⟨C⟩

end Objects

section OneCells

variable {k : Type u} [Field k] {C D : CauchyCompleteLinCat.{u, u, u + 1} k}

/-- The functor under a 1-cell of `2Vect_k`. -/
abbrev functorOf (G : obj C ⟶ obj D) : C.carrier ⥤ D.carrier :=
  (Functor.equivCatHom C.carrier D.carrier).symm G.1.hom

/-- A `k`-linear functor is a 1-cell of `2Vect_k`. -/
theorem exists_hom (F : C.carrier ⥤ D.carrier) [F.Additive] [F.Linear k] :
    ∃ G : obj C ⟶ obj D, functorOf G = F :=
  ⟨⟨InducedBicategory.mkHom F.toCatHom, ⟨‹F.Additive›, ‹F.Linear k›⟩⟩, rfl⟩

/-- The functor under a 1-cell of `2Vect_k` preserves sums of morphisms. -/
theorem map_add (G : obj C ⟶ obj D) {A B : C.carrier} (f g : A ⟶ B) :
    (functorOf G).map (f + g) = (functorOf G).map f + (functorOf G).map g := by
  obtain ⟨h, -⟩ := G.2
  exact h.map_add

/-- The functor under a 1-cell of `2Vect_k` commutes with the scalars of `k`. -/
theorem map_smul (G : obj C ⟶ obj D) {A B : C.carrier} (r : k) (f : A ⟶ B) :
    (functorOf G).map (r • f) = r • (functorOf G).map f := by
  obtain ⟨_, h⟩ := G.2
  exact h.map_smul f r

/-- The 2-cells between two 1-cells of `2Vect_k` are all the natural transformations between
the functors under them. -/
def hom₂Equiv (F G : obj C ⟶ obj D) : (F ⟶ G) ≃ (functorOf F ⟶ functorOf G) where
  toFun η := η.hom.toNatTrans
  invFun α := InducedBicategory.mkHom₂ α.toCatHom₂
  left_inv _ := rfl
  right_inv _ := rfl

end OneCells

section Composition

variable {k : Type u} [Field k] {C D E F : CauchyCompleteLinCat.{u, u, u + 1} k}

/-- The identity 1-cell of an object of `2Vect_k` is the identity functor. -/
theorem functorOf_id (C : CauchyCompleteLinCat.{u, u, u + 1} k) :
    functorOf (𝟙 (obj C)) = 𝟭 C.carrier :=
  rfl

/-- 1-cells of `2Vect_k` compose as functors do. -/
theorem functorOf_comp (G : obj C ⟶ obj D) (H : obj D ⟶ obj E) :
    functorOf (G ≫ H) = functorOf G ⋙ functorOf H :=
  rfl

/-- 2-cells compose vertically as natural transformations do. -/
theorem hom₂Equiv_comp {G G' G'' : obj C ⟶ obj D} (η : G ⟶ G') (θ : G' ⟶ G'') :
    hom₂Equiv G G'' (η ≫ θ) = hom₂Equiv G G' η ≫ hom₂Equiv G' G'' θ :=
  rfl

/-- Whiskering on the left with a 1-cell is whiskering with its functor. -/
theorem hom₂Equiv_whiskerLeft (G : obj C ⟶ obj D) {H H' : obj D ⟶ obj E} (η : H ⟶ H') :
    hom₂Equiv (G ≫ H) (G ≫ H') (G ◁ η) = Functor.whiskerLeft (functorOf G) (hom₂Equiv H H' η) :=
  rfl

/-- Whiskering on the right with a 1-cell is whiskering with its functor. -/
theorem hom₂Equiv_whiskerRight {G G' : obj C ⟶ obj D} (η : G ⟶ G') (H : obj D ⟶ obj E) :
    hom₂Equiv (G ≫ H) (G' ≫ H) (η ▷ H) =
      Functor.whiskerRight (hom₂Equiv G G' η) (functorOf H) :=
  rfl

/-- The associator of `2Vect_k` is the identity at every object. -/
theorem associator_app (G : obj C ⟶ obj D) (H : obj D ⟶ obj E) (K : obj E ⟶ obj F)
    (X : C.carrier) :
    (hom₂Equiv _ _ (α_ G H K).hom).app X =
      𝟙 ((functorOf K).obj ((functorOf H).obj ((functorOf G).obj X))) :=
  rfl

/-- The left unitor of `2Vect_k` is the identity at every object. -/
theorem leftUnitor_app (G : obj C ⟶ obj D) (X : C.carrier) :
    (hom₂Equiv _ _ (λ_ G).hom).app X = 𝟙 ((functorOf G).obj X) :=
  rfl

/-- The right unitor of `2Vect_k` is the identity at every object. -/
theorem rightUnitor_app (G : obj C ⟶ obj D) (X : C.carrier) :
    (hom₂Equiv _ _ (ρ_ G).hom).app X = 𝟙 ((functorOf G).obj X) :=
  rfl

end Composition

/-- A constant functor at a non-zero vector space, which is not additive, is not a 1-cell of
`2Vect_k`. -/
theorem const_not_hom (k : Type u) [Field k] :
    ¬∃ G : obj (vect k) ⟶ obj (vect k),
      functorOf G = (Functor.const (ModuleCat.{u} k)).obj (ModuleCat.of k k) := by
  rintro ⟨G, hG⟩
  have h := map_add G (0 : ModuleCat.of k k ⟶ ModuleCat.of k k) 0
  rw [hG] at h
  simp only [Functor.const_obj_obj, Functor.const_obj_map] at h
  have h1 := congrArg (fun f : ModuleCat.of k k ⟶ ModuleCat.of k k => f.hom (1 : k)) h
  change (1 : k) = 1 + 1 at h1
  exact one_ne_zero (α := k) (by rw [left_eq_add] at h1; exact h1)

/-- The complex conjugate of a complex vector space is an additive functor of `Vect_ℂ` that is
not `ℂ`-linear: it is not a 1-cell of `2Vect_ℂ`. -/
theorem conj_additive_not_hom :
    (ModuleCat.restrictScalars.{0} (starRingEnd ℂ)).Additive ∧
      ¬∃ G : obj (vect.{0} ℂ) ⟶ obj (vect.{0} ℂ),
        functorOf G = ModuleCat.restrictScalars.{0} (starRingEnd ℂ) := by
  refine ⟨inferInstance, ?_⟩
  rintro ⟨G, hG⟩
  have h := map_smul G Complex.I (𝟙 (ModuleCat.of ℂ ℂ))
  rw [hG] at h
  have h1 := congrArg (fun f : (ModuleCat.restrictScalars.{0} (starRingEnd ℂ)).obj
    (ModuleCat.of ℂ ℂ) ⟶ (ModuleCat.restrictScalars.{0} (starRingEnd ℂ)).obj
      (ModuleCat.of ℂ ℂ) => f.hom (1 : ℂ)) h
  change Complex.I * 1 = (starRingEnd ℂ) Complex.I * 1 at h1
  rw [Complex.conj_I, mul_one, mul_one] at h1
  have h2 := congrArg Complex.im h1
  simp at h2
  norm_num at h2

/-! #### Values, equivalences and the link with the completed tensor product -/

section Linking

open HandleCalculus.CompletedTensor
open scoped TensorProduct

variable (k : Type u) [Field k]

/-- A 2-cell from the identity of `Vect` to itself, as a natural transformation. -/
abbrev endOfId (η : 𝟙 (obj (vect k)) ⟶ 𝟙 (obj (vect k))) :
    𝟭 (ModuleCat.{u} k) ⟶ 𝟭 (ModuleCat.{u} k) :=
  hom₂Equiv _ _ η

/-- The natural endomorphisms of the identity of `Vect` are exactly the scalars: a 2-cell
`id ⟶ id` of that object is multiplication by one and only one scalar. -/
theorem existsUnique_scalar_hom₂_id (η : 𝟙 (obj (vect k)) ⟶ 𝟙 (obj (vect k))) :
    ∃! a : k, ∀ (M : ModuleCat.{u} k) (x : M), ((endOfId k η).app M).hom x = a • x := by
  refine ⟨((endOfId k η).app (ModuleCat.of k k)).hom (1 : k), fun M x => ?_, fun b hb => ?_⟩
  · let f : ModuleCat.of k k ⟶ M := ModuleCat.ofHom (LinearMap.toSpanSingleton k M x)
    have hn := congrArg (fun g => g.hom (1 : k)) ((endOfId k η).naturality f)
    change ((endOfId k η).app M).hom ((1 : k) • x) =
      (((endOfId k η).app (ModuleCat.of k k)).hom (1 : k) : k) • x at hn
    rw [one_smul] at hn
    exact hn
  · have h := hb (ModuleCat.of k k) (1 : k)
    exact (h.trans (mul_one b)).symm

/-- A 2-cell need not be invertible: the zero transformation of the identity of `Vect` is none. -/
theorem exists_not_isIso_hom₂ : ∃ η : 𝟙 (obj (vect k)) ⟶ 𝟙 (obj (vect k)), ¬IsIso η := by
  let z : 𝟭 (ModuleCat.{u} k) ⟶ 𝟭 (ModuleCat.{u} k) := 0
  let η : 𝟙 (obj (vect k)) ⟶ 𝟙 (obj (vect k)) := (hom₂Equiv _ _).symm z
  refine ⟨η, fun h => one_ne_zero (α := k) ?_⟩
  have h1 := congrArg (fun θ => ((endOfId k θ).app (ModuleCat.of k k)).hom (1 : k))
    (IsIso.hom_inv_id η)
  change ((endOfId k (inv η)).app (ModuleCat.of k k)).hom (0 : k) = (1 : k) at h1
  rw [map_zero] at h1
  exact h1.symm

/-- An equivalence of categories that is linear in both directions is an equivalence in
`2Vect_k`. -/
theorem exists_equivalence_functorOf {C D : CauchyCompleteLinCat.{u, u, u + 1} k}
    (e : C.carrier ≌ D.carrier) (hfa : e.functor.Additive) (hia : e.inverse.Additive)
    (hf : e.functor.Linear k) (hi : e.inverse.Linear k) :
    ∃ E : obj C ≌ obj D, functorOf E.hom = e.functor ∧ functorOf E.inv = e.inverse := by
  let F : obj C ⟶ obj D := ⟨InducedBicategory.mkHom e.functor.toCatHom, hfa, hf⟩
  let G : obj D ⟶ obj C := ⟨InducedBicategory.mkHom e.inverse.toCatHom, hia, hi⟩
  let η : 𝟙 (obj C) ≅ F ≫ G :=
    { hom := (hom₂Equiv (𝟙 _) (F ≫ G)).symm e.unit
      inv := (hom₂Equiv (F ≫ G) (𝟙 _)).symm e.unitInv
      hom_inv_id := (hom₂Equiv (𝟙 _) (𝟙 _)).injective e.unitIso.hom_inv_id
      inv_hom_id := (hom₂Equiv (F ≫ G) (F ≫ G)).injective e.unitIso.inv_hom_id }
  let ε : G ≫ F ≅ 𝟙 (obj D) :=
    { hom := (hom₂Equiv (G ≫ F) (𝟙 _)).symm e.counit
      inv := (hom₂Equiv (𝟙 _) (G ≫ F)).symm e.counitInv
      hom_inv_id := (hom₂Equiv (G ≫ F) (G ≫ F)).injective e.counitIso.hom_inv_id
      inv_hom_id := (hom₂Equiv (𝟙 _) (𝟙 _)).injective e.counitIso.inv_hom_id }
  exact ⟨Bicategory.Equivalence.mkOfAdjointifyCounit η ε, rfl, rfl⟩

/-- Equivalent in `2Vect_k` is the same as equivalent as linear categories: by functors that are
linear in both directions. -/
theorem nonempty_equivalence_iff (C D : CauchyCompleteLinCat.{u, u, u + 1} k) :
    Nonempty (obj C ≌ obj D) ↔
      ∃ (e : C.carrier ≌ D.carrier) (_ : e.functor.Additive) (_ : e.inverse.Additive),
        e.functor.Linear k ∧ e.inverse.Linear k := by
  constructor
  · rintro ⟨e⟩
    obtain ⟨_, hf⟩ := e.hom.2
    obtain ⟨_, hi⟩ := e.inv.2
    exact ⟨CategoryTheory.Equivalence.mk (functorOf e.hom) (functorOf e.inv)
      { hom := hom₂Equiv (𝟙 _) (e.hom ≫ e.inv) e.unit.hom
        inv := hom₂Equiv (e.hom ≫ e.inv) (𝟙 _) e.unit.inv
        hom_inv_id := congrArg (hom₂Equiv (𝟙 _) (𝟙 _)) e.unit.hom_inv_id
        inv_hom_id := congrArg (hom₂Equiv (e.hom ≫ e.inv) (e.hom ≫ e.inv)) e.unit.inv_hom_id }
      { hom := hom₂Equiv (e.inv ≫ e.hom) (𝟙 _) e.counit.hom
        inv := hom₂Equiv (𝟙 _) (e.inv ≫ e.hom) e.counit.inv
        hom_inv_id := congrArg (hom₂Equiv (e.inv ≫ e.hom) (e.inv ≫ e.hom)) e.counit.hom_inv_id
        inv_hom_id := congrArg (hom₂Equiv (𝟙 _) (𝟙 _)) e.counit.inv_hom_id },
      ‹_›, ‹_›, hf, hi⟩
  · rintro ⟨e, hfa, hia, hf, hi⟩
    exact ⟨(exists_equivalence_functorOf k e hfa hia hf hi).choose⟩

/-- The completed tensor product makes this very bicategory symmetric monoidal. -/
theorem exists_symMonBicat_carrier :
    ∃ V : CompletedSymMonBicat k, V.toSymMonBicat.carrier = TwoVect.{u, u, u + 1} k :=
  ⟨Completed.completedStructure k, rfl⟩

/-- Any two objects have a third as completed tensor product: a bilinear functor on pairs, of
which the homs are tensor products and of which the image generates. -/
theorem exists_completedProduct (C D : TwoVect.{u, u, u + 1} k) :
    ∃ (E : TwoVect.{u, u, u + 1} k) (P : Ob C × Ob D ⥤ Ob E),
      TensorCat.IsKaroubiDeligneProduct k P :=
  ⟨_, _, (Completed.completedStructure k).box.isCompletedProduct C D⟩

/-- The 2-category determines the product: two structures of the kind `CompletedSymMonBicat` have
equivalent products of any two objects, and the equivalence carries the pure tensors of the one to
those of the other. -/
theorem exists_equivalence_tensorObj (V V' : CompletedSymMonBicat k)
    (C D : TwoVect.{u, u, u + 1} k) :
    ∃ e : V.monoidal.tensorObj C D ≌ V'.monoidal.tensorObj C D,
      Nonempty (V.box.box C D ⋙ linFunctor e.hom ≅ V'.box.box C D) := by
  obtain ⟨F, hFa, hFl, ⟨i⟩⟩ :=
    (V.box.isCompletedProduct C D).exists_equivalence (V'.box.isCompletedProduct C D)
  obtain ⟨e, he, -⟩ := exists_equivalence_functorOf k
    (C := toLinCat (V.monoidal.tensorObj C D)) (D := toLinCat (V'.monoidal.tensorObj C D)) F hFa
    F.inverse_additive hFl (F.inverseLinear k)
  exact ⟨e, ⟨eqToIso (congrArg (V.box.box C D ⋙ ·) he) ≪≫ i⟩⟩

/-- The product has its universal property in the 2-category: a functor `B` on pairs of objects
that is bilinear on morphisms is a 1-cell out of the product, restricted to pure tensors, and this
1-cell is unique up to an invertible 2-cell. -/
theorem exists_hom_tensorObj (V : CompletedSymMonBicat k) {C D E : TwoVect.{u, u, u + 1} k}
    (B : Ob C × Ob D ⥤ Ob E)
    (hB : ∀ (x x' : Ob C) (y y' : Ob D),
      ∃ b : ((x ⟶ x') ⊗[k] (y ⟶ y')) →ₗ[k] (B.obj (x, y) ⟶ B.obj (x', y')),
        ∀ (f : x ⟶ x') (g : y ⟶ y'), b (f ⊗ₜ[k] g) = B.map (Prod.mkHom f g)) :
    ∃ F : V.monoidal.tensorObj C D ⟶ E, Nonempty (V.box.box C D ⋙ linFunctor F ≅ B) ∧
      ∀ G : V.monoidal.tensorObj C D ⟶ E, Nonempty (V.box.box C D ⋙ linFunctor G ≅ B) →
        Nonempty (F ≅ G) := by
  have := (toLinCat E).isCauchyComplete.toHasFiniteBiproducts
  have := (toLinCat E).isCauchyComplete.toIsIdempotentComplete
  have h := V.box.isCompletedProduct C D
  obtain ⟨F, hFa, hFl, ⟨i⟩⟩ := h.exists_lift B hB
  let F' : V.monoidal.tensorObj C D ⟶ E := ⟨InducedBicategory.mkHom F.toCatHom, hFa, hFl⟩
  refine ⟨F', ⟨i⟩, fun G ⟨j⟩ => ?_⟩
  obtain ⟨hGa, -⟩ := G.2
  obtain ⟨m⟩ := h.nonempty_iso_of_comp_iso (F := F) (F' := linFunctor G) (i ≪≫ j.symm)
  exact ⟨{ hom := (hom₂Equiv F' G).symm m.hom
           inv := (hom₂Equiv G F').symm m.inv
           hom_inv_id := (hom₂Equiv F' F').injective m.hom_inv_id
           inv_hom_id := (hom₂Equiv G G).injective m.inv_hom_id }⟩

/-- Example: the finitely generated projective modules of an algebra are an object, and for two
algebras the monoidal product of these objects is the object of their tensor product. -/
theorem exists_equivalence_projObj (A A' : Type u) [Ring A] [Algebra k A] [Ring A']
    [Algebra k A'] :
    ∃ Φ : Ob ((Completed.completedStructure k).monoidal.tensorObj (projObj k A) (projObj k A')) ≌
        ProjCat (A ⊗[k] A'),
      Φ.functor.Additive ∧ Nonempty (Φ.functor.obj
        ((Completed.completedStructure k).box.pure (freeOne A) (freeOne A')) ≅
          freeOne (A ⊗[k] A')) := by
  obtain ⟨Φ, h, _, hΦ⟩ := (Completed.completedStructure k).box.exists_equivalence_tensor_projCat
    (k := k) (A := A) (B' := A')
  exact ⟨Φ, h, hΦ⟩

/-- Matrices over `k × k` have finite direct sums, but the idempotent `(1, 0)` does not split:
the trace of a splitting would be a whole number equal to `(1, 0)`. They are equivalent to no
object of `2Vect_k`. -/
theorem not_equivalence_mat (C : CauchyCompleteLinCat.{u, u, u + 1} k) :
    IsEmpty (C.carrier ≌ Mat (k × k)) := by
  refine ⟨fun e => ?_⟩
  let X : Mat (k × k) := FintypeCat.of (ULift.{u} (Fin 1))
  have : IsIdempotentComplete (Mat (k × k)) :=
    (Idempotents.isIdempotentComplete_iff_of_equivalence e).1
      C.isCauchyComplete.toIsIdempotentComplete
  let p : X ⟶ X := fun _ _ => ((1, 0) : k × k)
  have hp : p ≫ p = p := by
    funext a b
    rw [Mat.comp_apply]
    simp [p, X]
  obtain ⟨Y, i, r, hir, hri⟩ := IsIdempotentComplete.idempotents_split X p hp
  let T : FintypeCat.{u} := Y
  let S : FintypeCat.{u} := X
  let := T.fintype
  let := S.fintype
  have h1 : ∀ y : T, (∑ x : S, i y x * r x y) = 1 := fun y => by
    have := congrFun (congrFun hir y) y
    rw [Mat.comp_apply, Mat.id_apply_self] at this
    exact this
  have h2 : ∀ x : S, (∑ y : T, r x y * i y x) = ((1, 0) : k × k) := fun x => by
    have := congrFun (congrFun hri x) x
    rw [Mat.comp_apply] at this
    exact this
  have hS : Fintype.card S = 1 := by
    rw [Fintype.card_eq_nat_card]
    change Nat.card (ULift.{u} (Fin 1)) = 1
    simp
  have h3 : ((Fintype.card T : ℕ) : k × k) = (1, 0) := by
    calc ((Fintype.card T : ℕ) : k × k) = ∑ y : T, ∑ x : S, i y x * r x y := by
          rw [Finset.sum_congr rfl fun y _ => h1 y]
          simp
      _ = ∑ x : S, ∑ y : T, r x y * i y x := by
          rw [Finset.sum_comm]; simp only [mul_comm]
      _ = (1, 0) := by
          rw [Finset.sum_congr rfl fun x _ => h2 x, Finset.sum_const, Finset.card_univ, hS,
            one_smul]
  have ha : ((Fintype.card T : ℕ) : k) = 1 :=
    (Prod.fst_natCast _).symm.trans (congrArg (fun q : k × k => q.1) h3)
  have hb : ((Fintype.card T : ℕ) : k) = 0 :=
    (Prod.snd_natCast _).symm.trans (congrArg (fun q : k × k => q.2) h3)
  exact one_ne_zero (α := k) (ha.symm.trans hb)

end Linking

end CategoryTheory.TwoVectSanity

end
