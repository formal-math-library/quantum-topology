/-
The rank of a semisimple category.
-/
import Canon.Lemmas.Hecke.GenericSemisimple
import Canon.Lemmas.SatakeTheory.Existence.SimpleTransformations
import Canon.Lemmas.TensorCat.FDRepDim
import Canon.Lemmas.TensorCat.FPdimValues

/-!
# The rank of a semisimple category

The rank of a semisimple category counts its simple objects up to isomorphism.  It is also the
dimension of the space of natural endomorphisms of the identity functor, which for the
representations of a finite group is the centre of the group algebra, so that there the rank is the
number of conjugacy classes.  The representations form a pointed category exactly when the group is
commutative, since a fusion category is pointed exactly when its Frobenius–Perron dimension is its
rank.

This is proved for `TensorCat.rank` and `TensorCat.IsPointed`.

* `Checks.FusionRank.finrank_end_id`: the rank and the identity functor.
* `Checks.FusionRank.rank_fdRep`: the rank of the representations of a finite group.
* `Checks.FusionRank.isPointed_fdRep_iff`: the groups whose representations are pointed.
-/

universe w v u

namespace Checks.FusionRank

open CategoryTheory MonoidalCategory TensorCat Module

section Semisimple

variable (k : Type w) [Field k] [IsAlgClosed k] (C : Type u) [Category.{v} C] [Preadditive C]
  [Linear k C]

/-- The rank of a semisimple category is the dimension of the space of natural endomorphisms of
its identity functor. -/
theorem finrank_end_id [IsLocallyFinite k C] [IsSemisimple C] [Finite (SimpleClass C)] :
    finrank k (End (𝟭 C)) = rank C := by
  have := Fintype.ofFinite (SimpleClass C)
  have hfin : ∀ X Y : C, Module.Finite k (X ⟶ Y) := IsLocallyFinite.finite_hom
  let L : End (𝟭 C) →ₗ[k] ∀ a : SimpleClass C, (a.out ⟶ a.out) :=
    { toFun η a := η.app a.out
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  have hL : Function.Bijective L := by
    refine ⟨fun s t h ↦ Ocneanu.natTrans_ext_of_app_out k fun a ↦ congrFun h a, fun τ ↦ ?_⟩
    obtain ⟨η, hη, -⟩ := SatakeTheory.existsUnique_natTrans_of_simple (k := k) (F := 𝟭 C)
      (G := 𝟭 C) τ (by simp)
    exact ⟨η, funext hη⟩
  have := IsLocallyFinite.toAbelian k C
  rw [(LinearEquiv.ofBijective L hL).finrank_eq, Module.finrank_pi_fintype,
    Finset.sum_congr rfl fun a _ ↦ finrank_endomorphism_simple_eq_one k a.out]
  simp [rank]

end Semisimple

section Representations

variable {k G : Type u} [Field k] [Group G] [Finite G]

/-- The orbit morphism of a vector sends an element of the group algebra to its value there. -/
theorem fdRepLin_fdRepOrbitHom (V : FDRep k G) (x : V) (y : MonoidAlgebra k G) :
    fdRepLin (fdRepOrbitHom V x) y = Representation.asAlgebraHom V.ρ y x := by
  have h : fdRepLin (fdRepOrbitHom V x) =
      (LinearMap.applyₗ x).comp (Representation.asAlgebraHom V.ρ).toLinearMap := by
    apply MonoidAlgebra.lhom_ext'
    intro g
    refine LinearMap.ext_ring ?_
    exact (fdRepOrbitLin_single V x g 1).trans
      (congrArg (fun f : Module.End k V ↦ f x) (Representation.asAlgebraHom_single V.ρ g 1)).symm
  exact congr($h y)

/-- Morphisms of representations commute with the action of the group algebra. -/
theorem fdRepLin_asAlgebraHom {V W : FDRep k G} (f : V ⟶ W) (y : MonoidAlgebra k G) (x : V) :
    fdRepLin f (Representation.asAlgebraHom V.ρ y x) =
      Representation.asAlgebraHom W.ρ y (fdRepLin f x) := by
  have h : fdRepOrbitHom V x ≫ f = fdRepOrbitHom W (fdRepLin f x) := by
    rw [← fdRepOrbitHom_apply_one W (fdRepOrbitHom V x ≫ f), fdRepLin_comp]
    exact congr(fdRepOrbitHom W (fdRepLin f $(fdRepLin_orbitHom V x)))
  rw [← fdRepLin_fdRepOrbitHom, ← fdRepLin_fdRepOrbitHom, ← h]
  rfl

/-- The value of a natural endomorphism of the identity functor of the representations of a finite
group at the unit of the group algebra. -/
noncomputable def endIdToGroupAlgebra : End (𝟭 (FDRep k G)) →ₗ[k] MonoidAlgebra k G where
  toFun η := fdRepLin (η.app (FDRep.of (Representation.leftRegular k G))) (.single 1 1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- A natural endomorphism of the identity functor acts on every representation as its value in the
group algebra. -/
theorem fdRepLin_app (η : End (𝟭 (FDRep k G))) (V : FDRep k G) (x : V) :
    fdRepLin (η.app V) x = Representation.asAlgebraHom V.ρ (endIdToGroupAlgebra η) x := by
  have h := congr(fdRepLin $(η.naturality (fdRepOrbitHom V x)) (.single 1 1))
  rw [fdRepLin_comp, fdRepLin_comp] at h
  rw [← fdRepLin_fdRepOrbitHom]
  refine .trans ?_ h
  exact congrArg (fdRepLin (η.app V)) (fdRepLin_orbitHom V x).symm

/-- The natural endomorphisms of the identity functor are the central elements of the group
algebra. -/
theorem range_endIdToGroupAlgebra :
    LinearMap.range (endIdToGroupAlgebra (k := k) (G := G)) =
      Subalgebra.toSubmodule (Subalgebra.center k (MonoidAlgebra k G)) := by
  have hreg (x y : MonoidAlgebra k G) :
      Representation.asAlgebraHom (FDRep.of (Representation.leftRegular k G)).ρ x y = x * y :=
    Representation.asAlgebraHom_ofMulAction_smul_eq_mul x y
  ext z
  refine ⟨?_, fun hz ↦ ?_⟩
  · rintro ⟨η, rfl⟩
    refine (Subalgebra.mem_center_iff (R := k)).2 fun y ↦ ?_
    have h := fdRepLin_app η (FDRep.of (Representation.leftRegular k G)) y
    have h' := fdRepLin_asAlgebraHom (η.app (FDRep.of (Representation.leftRegular k G))) y
      (MonoidAlgebra.single (1 : G) (1 : k))
    refine (hreg _ _).symm.trans (h'.symm.trans ?_)
    refine .trans ?_ (h.trans (hreg _ _))
    exact congrArg _ ((hreg y (MonoidAlgebra.single 1 1)).trans (mul_one y))
  · have hz' := (Subalgebra.mem_center_iff (R := k)).1 hz
    refine ⟨{ app V :=
                { hom := fgModuleCatHomOfLinearMap (Representation.asAlgebraHom V.ρ z)
                  comm g := ?_ }
              naturality V W f := ?_ }, ?_⟩
    · ext x
      have h := congr(Representation.asAlgebraHom V.ρ $(hz' (.single g 1)) x)
      rw [map_mul, map_mul, Representation.asAlgebraHom_single_one] at h
      exact h.symm
    · apply fdRepLin_injective
      ext x
      exact (fdRepLin_asAlgebraHom f z x).symm
    · exact (hreg z (MonoidAlgebra.single 1 1)).trans (mul_one z)

/-- The representations of a finite group have as rank the number of conjugacy classes. -/
theorem rank_fdRep [IsAlgClosed k] [NeZero (Nat.card G : k)] :
    rank (FDRep k G) = Nat.card (ConjClasses G) := by
  have := fdRep_isFusion k G
  have : Finite (SimpleClass (FDRep k G)) := SimpleClass.finite_of_isFiniteAbelian k _
  rw [← finrank_end_id k, ← MonoidAlgebra.finrank_center k G]
  have hinj : Function.Injective (endIdToGroupAlgebra (k := k) (G := G)) := by
    intro η θ h
    refine NatTrans.ext (funext fun V ↦ fdRepLin_injective (LinearMap.ext fun x ↦ ?_))
    rw [fdRepLin_app, h, fdRepLin_app]
  rw [← LinearMap.finrank_range_of_inj hinj, range_endIdToGroupAlgebra]
  rfl

/-- The representations of a finite group form a pointed category exactly when the group is
commutative. -/
theorem isPointed_fdRep_iff [IsAlgClosed k] [NeZero (Nat.card G : k)] :
    IsPointed (FDRep k G) ↔ ∀ g h : G, g * h = h * g := by
  have := fdRep_isFusion k G
  have : Finite (SimpleClass (FDRep k G)) := SimpleClass.finite_of_isFiniteAbelian k _
  have := Fintype.ofFinite (SimpleClass (FDRep k G))
  have hG : FPdimCat k (FDRep k G) = Nat.card G := by
    rw [FPdimCat, finsum_eq_sum_of_fintype, ← fdRep_sum_sq_finrank k G]
    simp [FrobeniusPerron.FPdim_fdRep]
  rw [FrobeniusPerron.isPointed_iff_FPdimCat_eq_rank k, hG, rank_fdRep, Nat.cast_inj]
  have : Finite (ConjClasses G) := .of_surjective _ ConjClasses.mk_surjective
  constructor
  · intro h x y
    have hinj := (Nat.bijective_iff_surjective_and_card _).2 ⟨ConjClasses.mk_surjective, h⟩
    have hxy : x = y * x * y⁻¹ :=
      hinj.1 (ConjClasses.mk_eq_mk_iff_isConj.2 (isConj_iff.2 ⟨y, rfl⟩))
    exact eq_mul_inv_iff_mul_eq.1 hxy
  · intro h
    refine Nat.card_congr (.ofBijective _ ⟨fun x y hxy ↦ ?_, ConjClasses.mk_surjective⟩)
    obtain ⟨c, rfl⟩ := isConj_iff.1 (ConjClasses.mk_eq_mk_iff_isConj.1 hxy)
    rw [h c x, mul_inv_cancel_right]

end Representations

end Checks.FusionRank
