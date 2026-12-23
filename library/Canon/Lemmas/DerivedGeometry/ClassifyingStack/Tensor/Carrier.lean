import Canon.Lemmas.DerivedGeometry.ClassifyingStack.SemifreeModel
import Canon.Lemmas.DerivedGeometry.ClassifyingStack.Tensor.Evaluation
import Canon.Lemmas.DerivedGeometry.DG.SemifreeTensor

/-!
# The underlying complex of a tensor product of complexes of comodules

The tensor product of the semifree models of finitely many complexes of comodules, seen with the
trivial coaction, with the multilinear map to it from the complexes.  Linear maps out of it are
given by families of multilinear maps in all degrees of the inputs.

## Main definitions and results

* `DerivedGeometry.precompTuple`: a multilinear map composed with maps of dg modules at its inputs;
* `DerivedGeometry.ComoduleComplex.plainTensor M S`, `DerivedGeometry.ComoduleComplex.plainTensorMap M S`;
* `DerivedGeometry.ComoduleComplex.exists_plainTensor_factor`.
-/

universe u v

open CategoryTheory DerivedGeometry.Koszul
open scoped TensorProduct

noncomputable section

namespace DerivedGeometry

section precomp

variable {k : Type v} [CommRing k] {A B : DGAlgCat.{u} k} {φ : A ⟶ B} {p : ℕ}
  {P Q : Fin p → DGModule A} {S : Finset (Fin p)} {N : DGModule B}
  (e : ∀ a, (P a).carrier →+ (Q a).carrier)
  (hmem : ∀ a {n : ℤ} {x : (P a).carrier}, x ∈ (P a).deg n → e a x ∈ (Q a).deg n)
  (hsmul : ∀ a (r : A.carrier) (x : (P a).carrier), e a (r • x) = r • e a x)
  (hd : ∀ a x, e a ((P a).d x) = (Q a).d (e a x))

/-- The image of a homogeneous element. -/
def imageHomog (a : Fin p) (x : (P a).Homog) : (Q a).Homog :=
  ⟨x.degree, e a x.val, hmem a x.mem⟩

theorem imageHomog_slot (x : ∀ b, (P b).Homog) (a : Fin p) (z : (P a).Homog) :
    (fun b => imageHomog e hmem b (DGModule.slot x a z b)) =
      DGModule.slot (fun b => imageHomog e hmem b (x b)) a (imageHomog e hmem a z) :=
  funext fun b => Function.apply_update (fun b => imageHomog e hmem b) x a z b

/-- A multilinear map composed at each input with a map of dg modules. -/
def precompTuple (f : MultilinearMap φ Q S N) : MultilinearMap φ P S N where
  toFun x := f.toFun fun a => imageHomog e hmem a (x a)
  mem' x := f.mem' fun a => imageHomog e hmem a (x a)
  congr' h := f.congr' fun a ha => congrArg (imageHomog e hmem a) (h a ha)
  map_add' {a} ha x n u v hu hv := by
    simp only [imageHomog_slot]
    refine Eq.trans ?_ (f.map_add' ha _ (e a u) (e a v) (hmem a hu) (hmem a hv))
    exact congrArg f.toFun (congrArg (DGModule.slot _ a)
      (DGModule.Homog.ext rfl (map_add (e a) u v)))
  map_smul' {a} ha x i r hr := by
    simp only [imageHomog_slot]
    refine Eq.trans ?_ (f.map_smul' ha (fun b => imageHomog e hmem b (x b)) r hr)
    exact congrArg f.toFun (congrArg (DGModule.slot _ a)
      (DGModule.Homog.ext rfl (hsmul a r (x a).val)))
  d_apply' x := by
    refine (f.d_apply' _).trans (Finset.sum_congr rfl fun a _ => ?_)
    simp only [imageHomog_slot]
    refine congrArg (_ • ·) (congrArg f.toFun (congrArg (DGModule.slot _ a) ?_))
    exact DGModule.Homog.ext rfl (hd a (x a).val).symm

end precomp

namespace ComoduleComplex

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [Bialgebra k H] {p : ℕ}
  (M : Fin p → ComoduleComplex k H) (S : Finset (Fin p))

/-- The tensor product of the semifree models. -/
abbrev tensorModel : SemifreeModule (groundAlgebra k).obj :=
  semifreeTensor (𝟙 (groundAlgebra k).obj) (fun a => (M a).model) S

/-- The generators of the tensor product: tuples of members of the adapted bases. -/
abbrev TensorIndex : Type u := ∀ a : {a // a ∈ S}, Σ n, (M a.1).IndexIn n

/-- The differential of the tensor product of the models, as a linear map. -/
def tensorDiff : (TensorIndex M S →₀ k) →ₗ[k] TensorIndex M S →₀ k where
  toFun := SemifreeModule.extendD (groundAlgebra k).obj (tensorModel M S).differential
  map_add' := map_add _
  map_smul' c x :=
    (extendD_groundAlgebra _ _).trans ((map_smul _ c x).trans
      (congrArg (c • ·) (extendD_groundAlgebra _ _).symm))

/-- The tensor product of the models as a complex of comodules with the trivial coaction. -/
def plainTensor : ComoduleComplex k H where
  toComod :=
    { carrier := TensorIndex M S →₀ k
      coact := (TensorProduct.mk k (TensorIndex M S →₀ k) H).flip 1
      coassoc := by
        ext v
        simp [Bialgebra.comul_one, Algebra.TensorProduct.one_def]
      counit := by
        ext v
        simp }
  deg n :=
    { __ := (tensorModel M S).degSubgroup n
      smul_mem' := fun c x hx i => by
        change c * (show TensorIndex M S →₀ k from x) i ∈ groundDeg k _
        exact (groundDeg k _).smul_mem c (hx i) }
  isInternal := (tensorModel M S).isInternal
  coact_mem {n x} hx := ⟨(⟨x, hx⟩ : Subtype _) ⊗ₜ[k] (1 : H), rfl⟩
  d := Comod.ofHom (tensorDiff M S) (LinearMap.ext fun _ => rfl)
  d_mem := (tensorModel M S).extendD_mem
  d_d := Comod.hom_ext (LinearMap.ext (tensorModel M S).extendD_extendD)

/-- The multilinear map from the complexes to the tensor product of their models. -/
def plainTensorMap : MultilinearMap (𝟙 (groundAlgebra k).obj)
    (fun a => (M a).toDGModule) S (plainTensor M S).toDGModule :=
  precompTuple (fun a => (M a).toModel.toLinearMap.toAddMonoidHom)
    (fun a _ _ hx => (M a).toModel_mem hx)
    (fun a r x => (M a).toModel.map_smul r x)
    (fun a x => (M a).toModel_diff x)
    (show MultilinearMap _ _ S (plainTensor M S).toDGModule from
      semifreeTensorMap (𝟙 (groundAlgebra k).obj) (fun a => (M a).model) S)

/-- A tuple of the adapted bases is sent to its generator. -/
theorem evalAt_plainTensorMap_basis (i : TensorIndex M S) :
    evalAt (plainTensorMap M S) (fun a => (i a).1)
      (fun a => (M a.1).basisIn (i a).1 (i a).2) = Finsupp.single i (1 : k) := by
  refine Eq.trans ?_ (semifreeTensorMap_genTuple (𝟙 (groundAlgebra k).obj)
    (fun a => (M a).model) S i)
  refine (semifreeTensorMap (𝟙 (groundAlgebra k).obj) (fun a => (M a).model) S).congr'
    fun a ha => ?_
  refine ((congrArg (imageHomog _ _ a) (fillTuple_of_mem _ _ ha)).trans ?_).trans
    (genTuple_of_mem (M := fun a => (M a).model) i ha).symm
  refine DGModule.Homog.ext rfl ?_
  change (M a).adaptedBasis.repr ((M a).basisIn _ _).1 = Finsupp.single _ 1
  have h : ((M a).basisIn (i ⟨a, ha⟩).1 (i ⟨a, ha⟩).2).1 = (M a).adaptedBasis (i ⟨a, ha⟩) :=
    (congrFun ((M a).isInternal.collectedBasis_coe (M a).basisIn) (i ⟨a, ha⟩)).symm
  rw [h]
  exact (M a).adaptedBasis.repr_self _

/-- Families of multilinear maps in all degrees factor linearly through the tensor product. -/
theorem exists_plainTensor_factor {W : Type*} [AddCommGroup W] [Module k W]
    (G : ∀ d : {a // a ∈ S} → ℤ,
      _root_.MultilinearMap k (fun a : {a // a ∈ S} => (M a.1).deg (d a)) W) :
    ∃ g : (plainTensor M S).toComod.carrier →ₗ[k] W,
      ∀ d v, g (evalAt (plainTensorMap M S) d v) = G d v := by
  let g : (plainTensor M S).toComod.carrier →ₗ[k] W :=
    Finsupp.linearCombination k fun i : TensorIndex M S =>
      G (fun a => (i a).1) fun a => (M a.1).basisIn (i a).1 (i a).2
  refine ⟨g, fun d => congrFun (congrArg DFunLike.coe (Module.Basis.ext_multilinear
    (f := g.compMultilinearMap (evalAt (plainTensorMap M S) d)) (g := G d)
    (fun a => (M a.1).basisIn (d a)) fun j => ?_))⟩
  change g (evalAt (plainTensorMap M S) d fun a => (M a.1).basisIn (d a) (j a)) = _
  rw [evalAt_plainTensorMap_basis M S fun a => ⟨d a, j a⟩]
  exact (Finsupp.linearCombination_single k 1 _).trans (one_smul k _)

/-- Linear maps out of the tensor product are determined on the values of the multilinear map. -/
theorem plainTensor_hom_ext {W : Type*} [AddCommGroup W] [Module k W]
    {g g' : (plainTensor M S).toComod.carrier →ₗ[k] W}
    (h : ∀ d v, g (evalAt (plainTensorMap M S) d v) = g' (evalAt (plainTensorMap M S) d v)) :
    g = g' :=
  Finsupp.lhom_ext' fun i : TensorIndex M S => LinearMap.ext_ring <| by
    have := h (fun a => (i a).1) fun a => (M a.1).basisIn (i a).1 (i a).2
    rw [evalAt_plainTensorMap_basis] at this
    exact this

end ComoduleComplex

end DerivedGeometry
