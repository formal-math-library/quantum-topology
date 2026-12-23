import Canon.AlgebraicGeometry.RanSpace.FactorizationAlgebra
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.CategoryTheory.Limits.ConcreteCategory.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.TensorProduct.Maps

universe u

open CategoryTheory Limits MonoidalCategory Opposite
open scoped TensorProduct

namespace AlgebraicGeometry
namespace CommFactorizationAlgebra
variable {k P : Type u} [CommRing k] [DecidableEq P] (A : CommFactorizationAlgebra k P)

/-- The unit insertion `QCoh(Spec A)_S → QCoh(Spec A)_T` for `S ⊆ T`, `M ↦ M ⊠ O_{T∖S}`: pullback
along `Spec A_T → Spec A_S`, i.e. extension of scalars `A_T ⊗_{A_S} M` along the unital map.
See more: GLC II (Kac–Moody localization and the FLE), §4.3.3.
Catalogue: rt-def-factorization-category-qcoh. -/
noncomputable def qcohInsert {S T : Finset P} (h : S ⊆ T) :
    ModuleCat.{u} (A.toFunctor.obj S) ⥤ ModuleCat.{u} (A.toFunctor.obj T) :=
  ModuleCat.extendScalars (A.toFunctor.map (homOfLE h)).hom.toRingHom

/-- The factorization unit of `QCoh(Spec A)` at `S`: the structure sheaf `O_{Spec A_S} = A_S`.
See more: GLC II (Kac–Moody localization and the FLE), §4.3.3.
Catalogue: rt-def-factorization-category-qcoh. -/
def qcohUnit (S : Finset P) : ModuleCat.{u} (A.toFunctor.obj S) :=
  ModuleCat.of _ (A.toFunctor.obj S)

/-- The factorization functor `QCoh_S × QCoh_T → QCoh_{S ∪ T}` (`S`, `T` disjoint), the external
product `M ⊠ N = pr₁^* M ⊗ pr₂^* N` on `Spec A_{S ∪ T} = Spec A_S × Spec A_T`.
See more: GLC II (Kac–Moody localization and the FLE), §4.3.3.
Catalogue: rt-def-factorization-category-qcoh. -/
noncomputable def qcohExtProd (S T : Finset P) (_h : Disjoint S T) :
    ModuleCat.{u} (A.toFunctor.obj S) × ModuleCat.{u} (A.toFunctor.obj T) ⥤
      ModuleCat.{u} (A.toFunctor.obj (S ∪ T)) :=
  (A.qcohInsert Finset.subset_union_left).prod (A.qcohInsert Finset.subset_union_right) ⋙
    tensor _

variable {A} in
/-- The component at `S` of a tower `n ↦ 𝔅_n` of commutative factorization algebras:
`n ↦ 𝔅_{n,S}`, whose limit is the ring of functions of `L_S = colim_n Spec 𝔅_{n,S}`.
See more: GLC II (Kac–Moody localization and the FLE), §4.3.6.
Catalogue: rt-def-factorization-category-qcoh-co. -/
def towerAt (𝔅 : ℕᵒᵖ ⥤ CommFactorizationAlgebra k P) (S : Finset P) :
    ℕᵒᵖ ⥤ CommAlgCat.{u} k where
  obj n := (𝔅.obj n).toFunctor.obj S
  map f := NatTrans.app (𝔅.map f) S
  map_id n := by rw [𝔅.map_id]; rfl
  map_comp f g := by rw [𝔅.map_comp]; rfl

end CommFactorizationAlgebra

variable (k P : Type u) [CommRing k] [DecidableEq P]

/-- A *factorization ind-affine scheme* over the discrete Ran space of `P`:
`L = colim_n Spec 𝔅_n` for a tower of commutative factorization algebras `𝔅_{n+1} → 𝔅_n`, each
`L_{n,S} = Spec 𝔅_{n,S} → L_S` a closed embedding (`lim_m 𝔅_{m,S} → 𝔅_{n,S}` surjective), with
`L^+ = Spec 𝔅_0` and `ι : L^+ → L` the first term.
See more: GLC II (Kac–Moody localization and the FLE), §4.3.6.
Catalogue: rt-def-factorization-category-qcoh-co. -/
structure FactorizationIndAffineScheme where
  /-- The tower `n ↦ 𝔅_n`; `𝔅_{n+1} → 𝔅_n` restricts functions to `L_n ⊆ L_{n+1}`. -/
  tower : ℕᵒᵖ ⥤ CommFactorizationAlgebra k P
  /-- Closed embeddings: the functions on `L_S` surject onto those on `L_{n,S}`. -/
  surjective (n : ℕ) (S : Finset P) :
    Function.Surjective (limit.π (CommFactorizationAlgebra.towerAt tower S) (op n)).hom

namespace FactorizationIndAffineScheme
variable {k P} (L : FactorizationIndAffineScheme k P) (S : Finset P)

/-- The ring of functions `B_S = lim_n 𝔅_{n,S}` of the ind-affine scheme `L_S`.
See more: GLC II (Kac–Moody localization and the FLE), §4.3.6.
Catalogue: rt-def-factorization-category-qcoh-co. -/
noncomputable abbrev funcRing : CommAlgCat.{u} k :=
  limit (CommFactorizationAlgebra.towerAt L.tower S)

/-- Restriction of functions `B_S → 𝔅_{n,S}` along the closed embedding `i_n : L_{n,S} → L_S`.
See more: GLC II (Kac–Moody localization and the FLE), §4.3.6.
Catalogue: rt-def-factorization-category-qcoh-co. -/
noncomputable abbrev restrictTo (n : ℕ) :
    L.funcRing S ⟶ (L.tower.obj (op n)).toFunctor.obj S :=
  limit.π (CommFactorizationAlgebra.towerAt L.tower S) (op n)

/-- `QCoh^co(L)_S = colim_n QCoh(L_{n,S})` (colimit along `(i_n)_*`), in the heart: the
`B_S`-modules in which every element is annihilated by `ker(B_S → 𝔅_{n,S})` for some `n`.
See more: GLC II (Kac–Moody localization and the FLE), §4.3.6.
Catalogue: rt-def-factorization-category-qcoh-co. -/
def qcohCo : ObjectProperty (ModuleCat.{u} (L.funcRing S)) :=
  fun M => ∀ m : M, ∃ n : ℕ, ∀ b : L.funcRing S, (L.restrictTo S n).hom b = 0 → b • m = 0

/-- The pushforward `(i_n)_* : QCoh(L_{n,S}) → QCoh^co(L)_S`: restriction of scalars along
`B_S → 𝔅_{n,S}`.
See more: GLC II (Kac–Moody localization and the FLE), §4.3.6.
Catalogue: rt-def-factorization-category-qcoh-co. -/
noncomputable def pushforward (n : ℕ) :
    ModuleCat.{u} ((L.tower.obj (op n)).toFunctor.obj S) ⥤ (L.qcohCo S).FullSubcategory :=
  (L.qcohCo S).lift (ModuleCat.restrictScalars (L.restrictTo S n).hom.toRingHom)
    fun _ m => ⟨n, fun b hb => (ModuleCat.restrictScalars.smul_def _ b m).trans (by
      rw [show (L.restrictTo S n).hom.toRingHom b = 0 from hb, zero_smul]; rfl)⟩

/-- The factorization unit of `QCoh^co(L)` at `S`: `ι_* O_{L^+}`, the direct image of the
structure sheaf of `L^+_S = Spec 𝔅_{0,S}` along the closed embedding `ι : L^+_S → L_S`.
See more: GLC II (Kac–Moody localization and the FLE), §4.3.6.
Catalogue: rt-def-factorization-category-qcoh-co. -/
noncomputable def qcohCoUnit : (L.qcohCo S).FullSubcategory :=
  (L.pushforward S 0).obj (ModuleCat.of _ ((L.tower.obj (op 0)).toFunctor.obj S))

/-- A `B_S`-module as a `k`-module, along `k → B_S` (a local instance of this file).
See more: GLC II (Kac–Moody localization and the FLE), §§4.3.6, B.13.8.
Catalogue: rt-def-factorization-category-qcoh-co. -/
noncomputable abbrev moduleK (M : ModuleCat.{u} (L.funcRing S)) : Module k M :=
  Module.compHom M (algebraMap k (L.funcRing S))

attribute [local instance] moduleK

/-- The `ker(B_S → 𝔅_{n,S})`-torsion `(i_n)_*(i_n)^! M ⊆ M`: the largest submodule supported on
`L_{n,S}`.
See more: GLC II (Kac–Moody localization and the FLE), §§4.3.6, B.13.8.
Catalogue: rt-def-factorization-category-qcoh-co. -/
noncomputable abbrev torsion (n : ℕ) (M : ModuleCat.{u} (L.funcRing S)) :
    Submodule (L.funcRing S) M :=
  Submodule.torsionBySet (L.funcRing S) M (RingHom.ker (L.restrictTo S n).hom)

/-- The restriction `𝔅_{m,S} → 𝔅_{n,S}` along `L_{n,S} ⊆ L_{m,S}` (`n ≤ m`).
See more: GLC II (Kac–Moody localization and the FLE), §§4.3.6, B.13.8.
Catalogue: rt-def-factorization-category-qcoh-co. -/
noncomputable abbrev trans {n m : ℕ} (h : n ≤ m) :
    (L.tower.obj (op m)).toFunctor.obj S ⟶ (L.tower.obj (op n)).toFunctor.obj S :=
  (L.tower.map (homOfLE h).op).app S

/-- The `k`-structure of `moduleK` is compatible with the `B_S`-action.
See more: GLC II (Kac–Moody localization and the FLE), §§4.3.6, B.13.8.
Catalogue: rt-def-factorization-category-qcoh-co. -/
theorem isScalarTowerK (M : ModuleCat.{u} (L.funcRing S)) : IsScalarTower k (L.funcRing S) M :=
  IsScalarTower.of_compHom k (L.funcRing S) M

attribute [local instance] isScalarTowerK

/-- The `B_S`-action of a `B_S`-module is `k`-linear.
See more: GLC II (Kac–Moody localization and the FLE), §§4.3.6, B.13.8.
Catalogue: rt-def-factorization-category-qcoh-co. -/
theorem smulCommClassK (M : ModuleCat.{u} (L.funcRing S)) : SMulCommClass (L.funcRing S) k M :=
  ⟨fun b r m => by
    change b • (algebraMap k (L.funcRing S) r • m) = algebraMap k (L.funcRing S) r • b • m
    rw [smul_smul, smul_smul, mul_comm]⟩

attribute [local instance] smulCommClassK

/-- `ker(B_S → 𝔅_{n,S})` acts by zero on the torsion.
See more: GLC II (Kac–Moody localization and the FLE), §§4.3.6, B.13.8.
Catalogue: rt-def-factorization-category-qcoh-co. -/
theorem lsmul_torsion_eq_zero (n : ℕ) (M : ModuleCat.{u} (L.funcRing S)) :
    ∀ b ∈ RingHom.ker (L.restrictTo S n).hom, Algebra.lsmul k k (L.torsion S n M) b = 0 :=
  fun b hb => LinearMap.ext fun x =>
    Subtype.ext ((Submodule.mem_torsionBySet_iff _ _).mp x.2 ⟨b, hb⟩)

/-- A function vanishing on `L_{m,S}` vanishes on `L_{n,S} ⊆ L_{m,S}` (`n ≤ m`).
See more: GLC II (Kac–Moody localization and the FLE), §§4.3.6, B.13.8.
Catalogue: rt-def-factorization-category-qcoh-co. -/
theorem restrictTo_ker_mono {n m : ℕ} (h : n ≤ m) {b : L.funcRing S}
    (hb : (L.restrictTo S m).hom b = 0) : (L.restrictTo S n).hom b = 0 := by
  change (limit.π (CommFactorizationAlgebra.towerAt L.tower S) (op n)).hom b = 0
  rw [← limit.w (CommFactorizationAlgebra.towerAt L.tower S) (homOfLE h).op]
  have e : (L.restrictTo S m).hom b =
      (0 : (CommFactorizationAlgebra.towerAt L.tower S).obj (op m)) := hb
  change ((CommFactorizationAlgebra.towerAt L.tower S).map (homOfLE h).op).hom
    ((L.restrictTo S m).hom b) = 0
  rw [e, map_zero]

/-- `π_n = (𝔅_{m,S} → 𝔅_{n,S}) ∘ π_m`.
See more: GLC II (Kac–Moody localization and the FLE), §§4.3.6, B.13.8.
Catalogue: rt-def-factorization-category-qcoh-co. -/
theorem restrictTo_trans {n m : ℕ} (h : n ≤ m) :
    L.restrictTo S m ≫ L.trans S h = L.restrictTo S n :=
  limit.w (CommFactorizationAlgebra.towerAt L.tower S) (homOfLE h).op

/-- The `𝔅_{n,S}`-action on the `ker π_n`-torsion, through `B_S ⧸ ker π_n ≃ 𝔅_{n,S}` (`π_n` is
surjective).
See more: GLC II (Kac–Moody localization and the FLE), §§4.3.6, B.13.8.
Catalogue: rt-def-factorization-category-qcoh-co. -/
noncomputable def torsionAct (n : ℕ) (M : ModuleCat.{u} (L.funcRing S)) :
    (L.tower.obj (op n)).toFunctor.obj S →ₐ[k] Module.End k (L.torsion S n M) :=
  (Ideal.Quotient.liftₐ (RingHom.ker (L.restrictTo S n).hom) (Algebra.lsmul k k (L.torsion S n M))
    (L.lsmul_torsion_eq_zero S n M)).comp
    (Ideal.quotientKerAlgEquivOfSurjective (L.surjective n S)).symm.toAlgHom

variable {S} in
/-- A map `M → M'` restricted to `M[ker π_n] → M'[ker π_m]` (`n ≤ m`).
See more: GLC II (Kac–Moody localization and the FLE), §§4.3.6, B.13.8.
Catalogue: rt-def-factorization-category-qcoh-co. -/
noncomputable def torsionMap {M M' : ModuleCat.{u} (L.funcRing S)} (f : M ⟶ M') {n m : ℕ}
    (h : n ≤ m) : L.torsion S n M →ₗ[k] L.torsion S m M' :=
  { toFun x := ⟨f.hom x.1, (Submodule.mem_torsionBySet_iff _ _).mpr fun i => by
      rw [← map_smul, (Submodule.mem_torsionBySet_iff _ _).mp x.2
        ⟨i.1, L.restrictTo_ker_mono S h i.2⟩, map_zero]⟩
    map_add' x y := Subtype.ext (map_add f.hom x.1 y.1)
    map_smul' r x := Subtype.ext (map_smul (f.hom.restrictScalars k) r x.1) }

variable {S} in
/-- The factorization isomorphism `𝔅_{n,S ∪ T} → 𝔅_{n,S} ⊗_k 𝔅_{n,T}` (`S`, `T` disjoint), the
inverse of the coproduct structure of the factorization algebra `𝔅_n`.
See more: GLC II (Kac–Moody localization and the FLE), §§4.3.6, B.13.8.
Catalogue: rt-def-factorization-category-qcoh-co. -/
noncomputable def factMap (T : Finset P) (h : Disjoint S T) (n : ℕ) :
    (L.tower.obj (op n)).toFunctor.obj (S ∪ T) ⟶
      CommAlgCat.of k ((L.tower.obj (op n)).toFunctor.obj S ⊗[k]
        (L.tower.obj (op n)).toFunctor.obj T) :=
  ((L.tower.obj (op n)).factorization S T h).desc
    (BinaryCofan.mk (CommAlgCat.ofHom Algebra.TensorProduct.includeLeft)
      (CommAlgCat.ofHom Algebra.TensorProduct.includeRight))

/-- `π_n b` acts on the torsion as `b` does.
See more: GLC II (Kac–Moody localization and the FLE), §§4.3.6, B.13.8.
Catalogue: rt-def-factorization-category-qcoh-co. -/
theorem torsionAct_apply (n : ℕ) (M : ModuleCat.{u} (L.funcRing S)) (b : L.funcRing S)
    (x : L.torsion S n M) : L.torsionAct S n M ((L.restrictTo S n).hom b) x = b • x := by
  have h : (Ideal.quotientKerAlgEquivOfSurjective (L.surjective n S)).symm
      ((L.restrictTo S n).hom b) = Ideal.Quotient.mk _ b := (AlgEquiv.symm_apply_eq _).mpr rfl
  change Ideal.Quotient.liftₐ _ (Algebra.lsmul k k (L.torsion S n M))
    (L.lsmul_torsion_eq_zero S n M)
    ((Ideal.quotientKerAlgEquivOfSurjective (L.surjective n S)).symm
      ((L.restrictTo S n).hom b)) x = b • x
  rw [h]
  rfl

/-- `torsionMap f h` is `f` on elements.
See more: GLC II (Kac–Moody localization and the FLE), §§4.3.6, B.13.8.
Catalogue: rt-def-factorization-category-qcoh-co. -/
theorem torsionMap_apply {M M' : ModuleCat.{u} (L.funcRing S)} (f : M ⟶ M') {n m : ℕ}
    (h : n ≤ m) (x : L.torsion S n M) : (L.torsionMap f h x : M') = f.hom x := rfl

/-- `torsionMap` is semilinear along `𝔅_{m,S} → 𝔅_{n,S}`.
See more: GLC II (Kac–Moody localization and the FLE), §§4.3.6, B.13.8.
Catalogue: rt-def-factorization-category-qcoh-co. -/
theorem torsionMap_act {M M' : ModuleCat.{u} (L.funcRing S)} (f : M ⟶ M') {n m : ℕ}
    (h : n ≤ m) (a : (L.tower.obj (op m)).toFunctor.obj S) :
    L.torsionMap f h ∘ₗ L.torsionAct S n M ((L.trans S h).hom a) =
      L.torsionAct S m M' a ∘ₗ L.torsionMap f h := by
  obtain ⟨b, rfl⟩ := L.surjective m S a
  have e : (L.trans S h).hom ((L.restrictTo S m).hom b) = (L.restrictTo S n).hom b := by
    rw [← L.restrictTo_trans S h]; rfl
  refine LinearMap.ext fun x => Subtype.ext ?_
  change (L.torsionMap f h (L.torsionAct S n M ((L.trans S h).hom ((L.restrictTo S m).hom b)) x)
    : M') = (L.torsionAct S m M' ((L.restrictTo S m).hom b) (L.torsionMap f h x) : M')
  rw [e, L.torsionAct_apply, L.torsionAct_apply, torsionMap_apply, Submodule.coe_smul,
    Submodule.coe_smul, map_smul, torsionMap_apply]

variable {S} in
/-- `factMap` restricted to `𝔅_{n,S}` is the left inclusion.
See more: GLC II (Kac–Moody localization and the FLE), §§4.3.6, B.13.8.
Catalogue: rt-def-factorization-category-qcoh-co. -/
theorem factMap_inl (T : Finset P) (h : Disjoint S T) (n : ℕ) :
    (L.tower.obj (op n)).toFunctor.map (homOfLE (Finset.subset_union_left (s₂ := T))) ≫
      L.factMap T h n = CommAlgCat.ofHom Algebra.TensorProduct.includeLeft :=
  ((L.tower.obj (op n)).factorization S T h).fac _ ⟨WalkingPair.left⟩

variable {S} in
/-- `factMap` restricted to `𝔅_{n,T}` is the right inclusion.
See more: GLC II (Kac–Moody localization and the FLE), §§4.3.6, B.13.8.
Catalogue: rt-def-factorization-category-qcoh-co. -/
theorem factMap_inr (T : Finset P) (h : Disjoint S T) (n : ℕ) :
    (L.tower.obj (op n)).toFunctor.map (homOfLE (Finset.subset_union_right (s₁ := S))) ≫
      L.factMap T h n = CommAlgCat.ofHom Algebra.TensorProduct.includeRight :=
  ((L.tower.obj (op n)).factorization S T h).fac _ ⟨WalkingPair.right⟩

variable {S} in
/-- `factMap` commutes with the restrictions along `L_n ⊆ L_m`.
See more: GLC II (Kac–Moody localization and the FLE), §§4.3.6, B.13.8.
Catalogue: rt-def-factorization-category-qcoh-co. -/
theorem trans_factMap (T : Finset P) (h : Disjoint S T) {n m : ℕ} (hnm : n ≤ m) :
    L.trans (S ∪ T) hnm ≫ L.factMap T h n = L.factMap T h m ≫
      CommAlgCat.ofHom (Algebra.TensorProduct.map (L.trans S hnm).hom (L.trans T hnm).hom) := by
  refine BinaryCofan.IsColimit.hom_ext ((L.tower.obj (op m)).factorization S T h) ?_ ?_
  · change (L.tower.obj (op m)).toFunctor.map (homOfLE (Finset.subset_union_left (s₂ := T))) ≫
        L.trans (S ∪ T) hnm ≫ L.factMap T h n =
      (L.tower.obj (op m)).toFunctor.map (homOfLE (Finset.subset_union_left (s₂ := T))) ≫
        L.factMap T h m ≫
        CommAlgCat.ofHom (Algebra.TensorProduct.map (L.trans S hnm).hom (L.trans T hnm).hom)
    rw [reassoc_of% L.factMap_inl T h m, ← Category.assoc,
      NatTrans.naturality (L.tower.map (homOfLE hnm).op), Category.assoc, L.factMap_inl]
    ext a
    simp only [homOfLE_leOfHom, CommAlgCat.hom_comp, ConcreteCategory.hom_ofHom, AlgHom.coe_comp,
      Function.comp_apply, Algebra.TensorProduct.includeLeft_apply,
      Algebra.TensorProduct.map_comp_includeLeft]
  · change (L.tower.obj (op m)).toFunctor.map (homOfLE (Finset.subset_union_right (s₁ := S))) ≫
        L.trans (S ∪ T) hnm ≫ L.factMap T h n =
      (L.tower.obj (op m)).toFunctor.map (homOfLE (Finset.subset_union_right (s₁ := S))) ≫
        L.factMap T h m ≫
        CommAlgCat.ofHom (Algebra.TensorProduct.map (L.trans S hnm).hom (L.trans T hnm).hom)
    rw [reassoc_of% L.factMap_inr T h m, ← Category.assoc,
      NatTrans.naturality (L.tower.map (homOfLE hnm).op), Category.assoc, L.factMap_inr]
    ext a
    simp only [homOfLE_leOfHom, CommAlgCat.hom_comp, ConcreteCategory.hom_ofHom, AlgHom.coe_comp,
      Function.comp_apply, Algebra.TensorProduct.includeRight_apply,
      Algebra.TensorProduct.map_comp_includeRight]

variable {S} in
/-- The action of `𝔅_{n,S} ⊗_k 𝔅_{n,T}` on `M[ker π_n] ⊗_k N[ker π_n]`, factorwise.
See more: GLC II (Kac–Moody localization and the FLE), §§4.3.6, B.13.8.
Catalogue: rt-def-factorization-category-qcoh-co. -/
noncomputable def tensorAct (T : Finset P) (n : ℕ) (M : ModuleCat.{u} (L.funcRing S))
    (N : ModuleCat.{u} (L.funcRing T)) :
    (L.tower.obj (op n)).toFunctor.obj S ⊗[k] (L.tower.obj (op n)).toFunctor.obj T →ₐ[k]
      Module.End k (L.torsion S n M ⊗[k] L.torsion T n N) :=
  Algebra.TensorProduct.lift
    ((Module.End.rTensorAlgHom k _ (L.torsion T n N)).comp (L.torsionAct S n M))
    ((Module.End.lTensorAlgHom k _ (L.torsion S n M)).comp (L.torsionAct T n N)) fun a b => by
      change LinearMap.rTensor _ (L.torsionAct S n M a) ∘ₗ LinearMap.lTensor _
          (L.torsionAct T n N b) = LinearMap.lTensor _ (L.torsionAct T n N b) ∘ₗ
        LinearMap.rTensor _ (L.torsionAct S n M a)
      rw [LinearMap.rTensor_comp_lTensor, LinearMap.lTensor_comp_rTensor]

variable {S} in
/-- The action of `B_{S ∪ T}` on `M[ker π_n] ⊗_k N[ker π_n]` through `π_n` and
`𝔅_{n,S ∪ T} ≅ 𝔅_{n,S} ⊗_k 𝔅_{n,T}`.
See more: GLC II (Kac–Moody localization and the FLE), §§4.3.6, B.13.8.
Catalogue: rt-def-factorization-category-qcoh-co. -/
noncomputable def extAct (T : Finset P) (h : Disjoint S T) (n : ℕ)
    (M : ModuleCat.{u} (L.funcRing S)) (N : ModuleCat.{u} (L.funcRing T)) :
    L.funcRing (S ∪ T) →ₐ[k] Module.End k (L.torsion S n M ⊗[k] L.torsion T n N) :=
  (L.tensorAct T n M N).comp ((L.factMap T h n).hom.comp (L.restrictTo (S ∪ T) n).hom)

variable {S} in
/-- `a ⊗ a'` acts as `a ⊗ a'`.
See more: GLC II (Kac–Moody localization and the FLE), §§4.3.6, B.13.8.
Catalogue: rt-def-factorization-category-qcoh-co. -/
theorem tensorAct_tmul (T : Finset P) (n : ℕ) (M : ModuleCat.{u} (L.funcRing S))
    (N : ModuleCat.{u} (L.funcRing T)) (a : (L.tower.obj (op n)).toFunctor.obj S)
    (a' : (L.tower.obj (op n)).toFunctor.obj T) :
    L.tensorAct T n M N (a ⊗ₜ a') = TensorProduct.map (L.torsionAct S n M a)
      (L.torsionAct T n N a') := by
  rw [tensorAct, Algebra.TensorProduct.lift_tmul]
  change LinearMap.rTensor _ (L.torsionAct S n M a) ∘ₗ LinearMap.lTensor _
    (L.torsionAct T n N a') = _
  rw [LinearMap.rTensor_comp_lTensor]

variable {S} in
/-- `torsionMap ⊗ torsionMap` is semilinear along the restrictions.
See more: GLC II (Kac–Moody localization and the FLE), §§4.3.6, B.13.8.
Catalogue: rt-def-factorization-category-qcoh-co. -/
theorem tensorAct_map (T : Finset P) {n m : ℕ} (hnm : n ≤ m) {M M' : ModuleCat.{u} (L.funcRing S)}
    (f : M ⟶ M') {N N' : ModuleCat.{u} (L.funcRing T)} (g : N ⟶ N')
    (c : (L.tower.obj (op m)).toFunctor.obj S ⊗[k] (L.tower.obj (op m)).toFunctor.obj T) :
    TensorProduct.map (L.torsionMap f hnm) (L.torsionMap g hnm) ∘ₗ
      L.tensorAct T n M N (Algebra.TensorProduct.map (L.trans S hnm).hom (L.trans T hnm).hom c) =
    L.tensorAct T m M' N' c ∘ₗ TensorProduct.map (L.torsionMap f hnm) (L.torsionMap g hnm) := by
  induction c using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero, map_zero, LinearMap.comp_zero, LinearMap.zero_comp]
  | tmul a a' =>
    rw [Algebra.TensorProduct.map_tmul, tensorAct_tmul, tensorAct_tmul, ← TensorProduct.map_comp,
      ← TensorProduct.map_comp, L.torsionMap_act S f hnm, L.torsionMap_act T g hnm]
  | add c c' hc hc' =>
    rw [map_add, map_add, map_add, LinearMap.comp_add, LinearMap.add_comp, hc, hc']

variable {S} in
/-- `torsionMap ⊗ torsionMap` is `B_{S ∪ T}`-linear.
See more: GLC II (Kac–Moody localization and the FLE), §§4.3.6, B.13.8.
Catalogue: rt-def-factorization-category-qcoh-co. -/
theorem extAct_map (T : Finset P) (h : Disjoint S T) {n m : ℕ} (hnm : n ≤ m)
    {M M' : ModuleCat.{u} (L.funcRing S)} (f : M ⟶ M') {N N' : ModuleCat.{u} (L.funcRing T)}
    (g : N ⟶ N') (b : L.funcRing (S ∪ T)) :
    TensorProduct.map (L.torsionMap f hnm) (L.torsionMap g hnm) ∘ₗ L.extAct T h n M N b =
      L.extAct T h m M' N' b ∘ₗ TensorProduct.map (L.torsionMap f hnm) (L.torsionMap g hnm) := by
  have e : (L.factMap T h n).hom ((L.restrictTo (S ∪ T) n).hom b) =
      Algebra.TensorProduct.map (L.trans S hnm).hom (L.trans T hnm).hom
        ((L.factMap T h m).hom ((L.restrictTo (S ∪ T) m).hom b)) := by
    rw [← L.restrictTo_trans (S ∪ T) hnm]
    change (L.trans (S ∪ T) hnm ≫ L.factMap T h n).hom ((L.restrictTo (S ∪ T) m).hom b) = _
    rw [L.trans_factMap]
    rfl
  change TensorProduct.map (L.torsionMap f hnm) (L.torsionMap g hnm) ∘ₗ
      L.tensorAct T n M N ((L.factMap T h n).hom ((L.restrictTo (S ∪ T) n).hom b)) =
    L.tensorAct T m M' N' ((L.factMap T h m).hom ((L.restrictTo (S ∪ T) m).hom b)) ∘ₗ _
  rw [e, L.tensorAct_map]

variable {S} in
/-- `ker(B_{S ∪ T} → 𝔅_{n,S ∪ T})` acts by zero on the `n`-th level.
See more: GLC II (Kac–Moody localization and the FLE), §§4.3.6, B.13.8.
Catalogue: rt-def-factorization-category-qcoh-co. -/
theorem extAct_restrictTo_eq_zero (T : Finset P) (h : Disjoint S T) (n : ℕ)
    (M : ModuleCat.{u} (L.funcRing S)) (N : ModuleCat.{u} (L.funcRing T)) (b : L.funcRing (S ∪ T))
    (hb : (L.restrictTo (S ∪ T) n).hom b = 0) : L.extAct T h n M N b = 0 := by
  change L.tensorAct T n M N ((L.factMap T h n).hom ((L.restrictTo (S ∪ T) n).hom b)) = 0
  rw [hb, map_zero, map_zero]

variable {S} in
/-- The `B_{S ∪ T}`-module structure given by `extAct`.
See more: GLC II (Kac–Moody localization and the FLE), §§4.3.6, B.13.8.
Catalogue: rt-def-factorization-category-qcoh-co. -/
noncomputable abbrev extModule (T : Finset P) (h : Disjoint S T) (n : ℕ)
    (M : ModuleCat.{u} (L.funcRing S)) (N : ModuleCat.{u} (L.funcRing T)) :
    Module (L.funcRing (S ∪ T)) (L.torsion S n M ⊗[k] L.torsion T n N) :=
  Module.compHom _ (L.extAct T h n M N).toRingHom

variable {S} in
/-- The `n`-th term `(i_n)_*((i_n)^! M ⊠ (i_n)^! N)` of `M ⊠ N`: `M[ker π_n] ⊗_k N[ker π_n]` with
`B_{S ∪ T}` acting through `𝔅_{n,S ∪ T} ≅ 𝔅_{n,S} ⊗_k 𝔅_{n,T}`, i.e. `(𝔅_n).qcohExtProd` of the
level-`n` restrictions read through the factorization isomorphism.
See more: GLC II (Kac–Moody localization and the FLE), §§4.3.6, B.13.8.
Catalogue: rt-def-factorization-category-qcoh-co. -/
noncomputable def extLevel (T : Finset P) (h : Disjoint S T) (n : ℕ)
    (M : ModuleCat.{u} (L.funcRing S)) (N : ModuleCat.{u} (L.funcRing T)) :
    ModuleCat.{u} (L.funcRing (S ∪ T)) :=
  letI := L.extModule T h n M N
  ModuleCat.of _ (L.torsion S n M ⊗[k] L.torsion T n N)

variable {S} in
/-- The maps of the levels of `M ⊠ N` induced by `M → M'`, `N → N'` and `n ≤ m`.
See more: GLC II (Kac–Moody localization and the FLE), §§4.3.6, B.13.8.
Catalogue: rt-def-factorization-category-qcoh-co. -/
noncomputable def extLevelMap (T : Finset P) (h : Disjoint S T) {n m : ℕ} (hnm : n ≤ m)
    {M M' : ModuleCat.{u} (L.funcRing S)} (f : M ⟶ M') {N N' : ModuleCat.{u} (L.funcRing T)}
    (g : N ⟶ N') : L.extLevel T h n M N ⟶ L.extLevel T h m M' N' :=
  letI := L.extModule T h n M N
  letI := L.extModule T h m M' N'
  ModuleCat.ofHom
    { toFun := TensorProduct.map (L.torsionMap f hnm) (L.torsionMap g hnm)
      map_add' := map_add _
      map_smul' := fun b t => LinearMap.congr_fun (L.extAct_map T h hnm f g b) t }

variable {S} in
/-- Maps out of a level are determined on pure tensors.
See more: GLC II (Kac–Moody localization and the FLE), §§4.3.6, B.13.8.
Catalogue: rt-def-factorization-category-qcoh-co. -/
theorem extLevel_hom_ext (T : Finset P) (h : Disjoint S T) {n : ℕ}
    {M : ModuleCat.{u} (L.funcRing S)} {N : ModuleCat.{u} (L.funcRing T)}
    {X : ModuleCat.{u} (L.funcRing (S ∪ T))} {f g : L.extLevel T h n M N ⟶ X}
    (hfg : ∀ (x : L.torsion S n M) (y : L.torsion T n N), f.hom (x ⊗ₜ y) = g.hom (x ⊗ₜ y)) :
    f = g :=
  ModuleCat.hom_ext <| LinearMap.ext fun t =>
    TensorProduct.induction_on (M := L.torsion S n M) (N := L.torsion T n N)
      (motive := fun t => f.hom t = g.hom t) t
      ((map_zero f.hom).trans (map_zero g.hom).symm) hfg fun a b ha hb =>
        (map_add f.hom a b).trans ((congrArg₂ (· + ·) ha hb).trans (map_add g.hom a b).symm)

variable {S} in
/-- The diagram `n ↦ (i_n)_*((i_n)^! M ⊠ (i_n)^! N)` whose colimit is `M ⊠ N`.
See more: GLC II (Kac–Moody localization and the FLE), §§4.3.6, B.13.8.
Catalogue: rt-def-factorization-category-qcoh-co. -/
noncomputable def extDiagram (T : Finset P) (h : Disjoint S T)
    (M : ModuleCat.{u} (L.funcRing S)) (N : ModuleCat.{u} (L.funcRing T)) :
    ℕ ⥤ ModuleCat.{u} (L.funcRing (S ∪ T)) where
  obj n := L.extLevel T h n M N
  map φ := L.extLevelMap T h (leOfHom φ) (𝟙 M) (𝟙 N)
  map_id _ := L.extLevel_hom_ext T h fun _ _ => rfl
  map_comp _ _ := L.extLevel_hom_ext T h fun _ _ => rfl

variable {S} in
/-- `extDiagram`, functorially in `(M, N)`.
See more: GLC II (Kac–Moody localization and the FLE), §§4.3.6, B.13.8.
Catalogue: rt-def-factorization-category-qcoh-co. -/
noncomputable def extDiagramFunctor (T : Finset P) (h : Disjoint S T) :
    (L.qcohCo S).FullSubcategory × (L.qcohCo T).FullSubcategory ⥤
      (ℕ ⥤ ModuleCat.{u} (L.funcRing (S ∪ T))) where
  obj X := L.extDiagram T h X.1.obj X.2.obj
  map φ :=
    { app _ := L.extLevelMap T h le_rfl φ.1.hom φ.2.hom
      naturality _ _ _ := L.extLevel_hom_ext T h fun _ _ => rfl }
  map_id _ := NatTrans.ext (funext fun _ => L.extLevel_hom_ext T h fun _ _ => rfl)
  map_comp _ _ := NatTrans.ext (funext fun _ => L.extLevel_hom_ext T h fun _ _ => rfl)

variable {S} in
/-- The factorization functor `⊠ : QCoh^co(L)_S × QCoh^co(L)_T → QCoh^co(L)_{S ∪ T}` (`S`, `T`
disjoint): `M ⊠ N = colim_n (i_n)_*((i_n)^! M ⊠ (i_n)^! N)`, the level-`n` product taken on
`L_{n,S ∪ T} = L_{n,S} × L_{n,T}`. On the heart this is `M ⊗_k N` with the discrete
`B_{S ∪ T}`-action.
See more: GLC II (Kac–Moody localization and the FLE), §§4.3.6, B.13.8.
Catalogue: rt-def-factorization-category-qcoh-co. -/
noncomputable def qcohCoExtProd (T : Finset P) (h : Disjoint S T) :
    (L.qcohCo S).FullSubcategory × (L.qcohCo T).FullSubcategory ⥤
      (L.qcohCo (S ∪ T)).FullSubcategory :=
  (L.qcohCo (S ∪ T)).lift (L.extDiagramFunctor T h ⋙ colim) fun X x => by
    have := preservesSmallestFilteredColimits_of_preservesFilteredColimits
      (forget (ModuleCat.{u} (L.funcRing (S ∪ T))))
    obtain ⟨n, y, rfl⟩ := Concrete.colimit_exists_rep ((L.extDiagramFunctor T h).obj X) x
    refine ⟨n, fun b hb => ?_⟩
    change b • (colimit.ι ((L.extDiagramFunctor T h).obj X) n).hom y = 0
    rw [← map_smul]
    change (colimit.ι ((L.extDiagramFunctor T h).obj X) n).hom
      (L.extAct T h n X.1.obj X.2.obj b y) = 0
    rw [L.extAct_restrictTo_eq_zero T h n _ _ b hb]
    exact map_zero _

variable {S} in
/-- Transport of `QCoh^co(L)_S` along an equality `S = T` of finite sets.
See more: GLC II (Kac–Moody localization and the FLE), §§4.3.6, B.13.8.
Catalogue: rt-def-factorization-category-qcoh-co. -/
noncomputable def qcohCoTransport {T : Finset P} (e : S = T) :
    (L.qcohCo S).FullSubcategory ⥤ (L.qcohCo T).FullSubcategory :=
  e ▸ 𝟭 _

variable {S} in
/-- The unit insertion `QCoh^co(L)_S → QCoh^co(L)_T` (`S ⊆ T`): `M ↦ M ⊠ ι_* O_{L^+, T ∖ S}`,
transported along `S ∪ (T ∖ S) = T`.
See more: GLC II (Kac–Moody localization and the FLE), §§4.3.6, B.13.8.
Catalogue: rt-def-factorization-category-qcoh-co. -/
noncomputable def qcohCoInsert {T : Finset P} (hST : S ⊆ T) :
    (L.qcohCo S).FullSubcategory ⥤ (L.qcohCo T).FullSubcategory :=
  (𝟭 _).prod' ((Functor.const _).obj (L.qcohCoUnit (T \ S))) ⋙
    L.qcohCoExtProd (T \ S) Finset.disjoint_sdiff ⋙
    L.qcohCoTransport (Finset.union_sdiff_of_subset hST)

/-- The `𝔅_{n,S}`-module structure of the `ker π_n`-torsion, through `torsionAct`.
See more: GLC II (Kac–Moody localization and the FLE), §§4.3.6, B.13.8.
Catalogue: rt-def-factorization-category-qcoh-co. -/
noncomputable abbrev torsionModule (n : ℕ) (M : ModuleCat.{u} (L.funcRing S)) :
    Module ((L.tower.obj (op n)).toFunctor.obj S) (L.torsion S n M) :=
  Module.compHom _ (L.torsionAct S n M).toRingHom

/-- `(i_n)^! : QCoh^co(L)_S → QCoh(L_{n,S})`, the right adjoint of `(i_n)_*`: the
`ker(B_S → 𝔅_{n,S})`-torsion of `M`, a `𝔅_{n,S}`-module through the surjection `π_n`.
See more: GLC II (Kac–Moody localization and the FLE), §§4.3.6, B.13.8.
Catalogue: rt-def-factorization-category-qcoh-co. -/
noncomputable def upperShriek (n : ℕ) :
    (L.qcohCo S).FullSubcategory ⥤ ModuleCat.{u} ((L.tower.obj (op n)).toFunctor.obj S) where
  obj M :=
    letI := L.torsionModule S n M.obj
    ModuleCat.of _ (L.torsion S n M.obj)
  map {M M'} g :=
    letI := L.torsionModule S n M.obj
    letI := L.torsionModule S n M'.obj
    ModuleCat.ofHom
      { toFun := L.torsionMap g.hom le_rfl
        map_add' := map_add _
        map_smul' := fun c x => by
          obtain ⟨b, rfl⟩ := L.surjective n S c
          change L.torsionMap g.hom le_rfl (L.torsionAct S n M.obj ((L.restrictTo S n).hom b) x) =
            L.torsionAct S n M'.obj ((L.restrictTo S n).hom b) (L.torsionMap g.hom le_rfl x)
          rw [L.torsionAct_apply, L.torsionAct_apply]
          exact Subtype.ext (map_smul g.hom.hom b x.1) }
  map_id _ := rfl
  map_comp _ _ := rfl

end FactorizationIndAffineScheme
end AlgebraicGeometry
