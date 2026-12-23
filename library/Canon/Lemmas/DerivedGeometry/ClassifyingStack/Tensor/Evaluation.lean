import Canon.Lemmas.DerivedGeometry.ClassifyingStack.ComplexBridge.Components
import Canon.Lemmas.LinearAlgebra.MultilinearTensor
import Mathlib.RingTheory.TensorProduct.Maps

/-!
# Multilinear maps of complexes of comodules in fixed degrees

For fixed degrees of its inputs a multilinear map of complexes of comodules is a multilinear map
of vector spaces, which extends to the pieces tensored with a commutative algebra.  The map is
equivariant when the coaction on a value is the extension applied to the coactions on the inputs.

## Main definitions and results

* `DerivedGeometry.evalAt f d`: the multilinear map in the degrees `d`;
* `DerivedGeometry.evalTensor f d R`: its extension to the tensor products with `R`;
* `DerivedGeometry.isEquivariant_iff`: the criterion.
-/

universe u

open CategoryTheory DerivedGeometry.Koszul
open scoped TensorProduct

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [Bialgebra k H]

variable {p : ℕ} {φ : (groundAlgebra k).obj ⟶ (groundAlgebra k).obj}
  {M : Fin p → ComoduleComplex k H} {S : Finset (Fin p)} {N : ComoduleComplex k H}

open Classical in
/-- A tuple with given members of given degrees at the positions of `S`, zero elsewhere. -/
def fillTuple (d : {a // a ∈ S} → ℤ) (v : ∀ a : {a // a ∈ S}, (M a.1).deg (d a)) (a : Fin p) :
    (M a).toDGModule.Homog :=
  if h : a ∈ S then ⟨d ⟨a, h⟩, (v ⟨a, h⟩).1, (v ⟨a, h⟩).2⟩ else (M a).toDGModule.zeroHomog

theorem fillTuple_of_mem (d : {a // a ∈ S} → ℤ) (v : ∀ a : {a // a ∈ S}, (M a.1).deg (d a))
    {a : Fin p} (h : a ∈ S) :
    fillTuple d v a = ⟨d ⟨a, h⟩, (v ⟨a, h⟩).1, (v ⟨a, h⟩).2⟩ :=
  dif_pos h

theorem fillTuple_update [DecidableEq {a // a ∈ S}] (d : {a // a ∈ S} → ℤ)
    (v : ∀ a : {a // a ∈ S}, (M a.1).deg (d a)) (a : {a // a ∈ S}) (w : (M a.1).deg (d a)) :
    fillTuple d (Function.update v a w) = DGModule.slot (fillTuple d v) a.1 ⟨d a, w.1, w.2⟩ := by
  funext b
  rcases eq_or_ne b a.1 with rfl | hb
  · rw [fillTuple_of_mem _ _ a.2, DGModule.slot, Function.update_self, Function.update_self]
  · rw [DGModule.slot, Function.update_of_ne hb]
    by_cases h : b ∈ S
    · rw [fillTuple_of_mem _ _ h, fillTuple_of_mem _ _ h,
        Function.update_of_ne fun e => hb (congrArg Subtype.val e)]
    · simp [fillTuple, h]

/-- A value on a filled tuple has the total degree. -/
theorem toFun_fillTuple_mem (f : MultilinearMap φ (fun a => (M a).toDGModule) S N.toDGModule)
    (d : {a // a ∈ S} → ℤ) (v : ∀ a : {a // a ∈ S}, (M a.1).deg (d a)) :
    f.toFun (fillTuple d v) ∈ N.deg (∑ a, d a) := by
  have h := f.mem' (fillTuple d v)
  rw [← Finset.sum_coe_sort S, Finset.sum_congr rfl fun (a : {a // a ∈ S}) _ =>
    congrArg DGModule.Homog.degree (fillTuple_of_mem d v a.2)] at h
  exact h

/-- A multilinear map in given degrees of its inputs. -/
def evalAt (f : MultilinearMap φ (fun a => (M a).toDGModule) S N.toDGModule)
    (d : {a // a ∈ S} → ℤ) :
    _root_.MultilinearMap k (fun a : {a // a ∈ S} => (M a.1).deg (d a)) N.toComod.carrier where
  toFun v := f.toFun (fillTuple d v)
  map_update_add' v a x y := by
    rw [fillTuple_update, fillTuple_update, fillTuple_update]
    exact f.map_add' a.2 _ x.1 y.1 x.2 y.2
  map_update_smul' v a c x := by
    rw [fillTuple_update, fillTuple_update]
    exact map_smul_slot f a.2 _ c x

theorem evalAt_apply (f : MultilinearMap φ (fun a => (M a).toDGModule) S N.toDGModule)
    (x : ∀ a, (M a).toDGModule.Homog) :
    evalAt f (fun a => (x a.1).degree) (fun a => ⟨(x a.1).val, (x a.1).mem⟩) = f.toFun x :=
  f.congr' fun _ h => fillTuple_of_mem _ _ h

/-- The extension of a multilinear map in given degrees to the tensor products with a commutative
algebra. -/
def evalTensor (f : MultilinearMap φ (fun a => (M a).toDGModule) S N.toDGModule)
    (d : {a // a ∈ S} → ℤ) (R : Type u) [CommRing R] [Algebra k R] :
    _root_.MultilinearMap k (fun a : {a // a ∈ S} => (M a.1).deg (d a) ⊗[k] R)
      (N.toComod.carrier ⊗[k] R) :=
  (evalAt f d).exists_tensor.choose

theorem evalTensor_tmul (f : MultilinearMap φ (fun a => (M a).toDGModule) S N.toDGModule)
    (d : {a // a ∈ S} → ℤ) (R : Type u) [CommRing R] [Algebra k R]
    (v : ∀ a : {a // a ∈ S}, (M a.1).deg (d a)) (r : {a // a ∈ S} → R) :
    (evalTensor f d R fun a => v a ⊗ₜ[k] r a) = evalAt f d v ⊗ₜ[k] ∏ a, r a :=
  (evalAt f d).exists_tensor.choose_spec v r

/-- A map of algebras goes through the extensions. -/
theorem lTensor_evalTensor (f : MultilinearMap φ (fun a => (M a).toDGModule) S N.toDGModule)
    (d : {a // a ∈ S} → ℤ) {R R' : Type u} [CommRing R] [Algebra k R] [CommRing R'] [Algebra k R']
    (h : R →ₐ[k] R') (t : ∀ a : {a // a ∈ S}, (M a.1).deg (d a) ⊗[k] R) :
    h.toLinearMap.lTensor _ (evalTensor f d R t) =
      evalTensor f d R' fun a => h.toLinearMap.lTensor _ (t a) := by
  refine congrFun (congrArg DFunLike.coe (_root_.MultilinearMap.ext_tmul
    (f := (h.toLinearMap.lTensor _).compMultilinearMap (evalTensor f d R))
    (g := (evalTensor f d R').compLinearMap fun a => h.toLinearMap.lTensor _)
    fun v r => ?_)) t
  simp [evalTensor_tmul, map_prod]

/-- The extension has values in the total degree. -/
theorem evalTensor_mem (f : MultilinearMap φ (fun a => (M a).toDGModule) S N.toDGModule)
    (d : {a // a ∈ S} → ℤ) (R : Type u) [CommRing R] [Algebra k R]
    (t : ∀ a : {a // a ∈ S}, (M a.1).deg (d a) ⊗[k] R) :
    evalTensor f d R t ∈ LinearMap.range ((N.deg (∑ a, d a)).subtype.rTensor R) := by
  obtain ⟨F, hF⟩ := ((evalAt f d).codRestrict _ (toFun_fillTuple_mem f d)).exists_tensor
    (R := R)
  refine ⟨F t, congrFun (congrArg DFunLike.coe (_root_.MultilinearMap.ext_tmul
    (f := ((N.deg (∑ a, d a)).subtype.rTensor R).compMultilinearMap F) (g := evalTensor f d R)
    fun v r => ?_)) t⟩
  refine (congrArg ((N.deg (∑ a, d a)).subtype.rTensor R) (hF v r)).trans ?_
  rw [evalTensor_tmul, LinearMap.rTensor_tmul]
  rfl

/-- The value on expansions is the extension applied to the tensors that they expand. -/
theorem valueOnExpansions_eq_evalTensor
    (f : MultilinearMap φ (fun a => (M a).toDGModule) S N.toDGModule)
    (x : ∀ a, (M a).toDGModule.Homog) (E : ∀ a : {a // a ∈ S}, Expansion (M a) (x a).degree) :
    valueOnExpansions f x E = evalTensor f (fun a => (x a.1).degree) H fun a => (E a).toTensor := by
  classical
  simp only [Expansion.toTensor]
  rw [_root_.MultilinearMap.map_sum, valueOnExpansions]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [evalTensor_tmul]
  exact congrArg (· ⊗ₜ[k] _) (f.congr' fun a h => by
    rw [replaceAt_of_mem _ _ h, fillTuple_of_mem _ _ h])

/-- An expansion expands an element exactly when its tensor is the coaction on the piece. -/
theorem Expansion.expands_iff {P : ComoduleComplex k H} {n : ℤ} (E : Expansion P n)
    (x : P.deg n) : E.Expands x.1 ↔ E.toTensor = (P.piece n).coact x := by
  rw [Expansion.Expands, ← P.rTensor_subtype_piece_coact, (P.injective_rTensor_subtype n).eq_iff,
    eq_comm]

/-- A multilinear map is equivariant exactly when, in all degrees of the inputs, the coaction on
a value is the extension applied to the coactions on the inputs. -/
theorem isEquivariant_iff (f : MultilinearMap φ (fun a => (M a).toDGModule) S N.toDGModule) :
    IsEquivariant f ↔
      ∀ (d : {a // a ∈ S} → ℤ) (v : ∀ a : {a // a ∈ S}, (M a.1).deg (d a)),
        N.toComod.coact (evalAt f d v) =
          evalTensor f d H fun a => ((M a.1).piece (d a)).coact (v a) := by
  refine ⟨fun hf d v => ?_, fun h x E hE => ?_⟩
  · let x := fillTuple d v
    have hx : (fun a : {a // a ∈ S} => (x a.1).degree) = d :=
      funext fun a => congrArg DGModule.Homog.degree (fillTuple_of_mem d v a.2)
    choose E hE using fun a : {a // a ∈ S} => exists_expands (M a.1) (x a.1).mem
    refine ((hf x E hE).trans (valueOnExpansions_eq_evalTensor f x E)).trans ?_
    suffices key : ∀ (d' : {a // a ∈ S} → ℤ) (_ : d' = d)
        (t : ∀ a : {a // a ∈ S}, (M a.1).deg (d' a) ⊗[k] H),
        (∀ a, ((M a.1).deg (d' a)).subtype.rTensor H (t a) = (M a.1).toComod.coact (v a).1) →
        evalTensor f d' H t = evalTensor f d H fun a => ((M a.1).piece (d a)).coact (v a) from
      key _ hx _ fun a => (hE a).symm.trans (congrArg (M a.1).toComod.coact
        (congrArg DGModule.Homog.val (fillTuple_of_mem d v a.2)))
    rintro d' rfl t ht
    exact congrArg _ (funext fun a => (M a.1).injective_rTensor_subtype _
      ((ht a).trans ((M a.1).rTensor_subtype_piece_coact _ _).symm))
  · rw [valueOnExpansions_eq_evalTensor, ← evalAt_apply f x, h]
    exact congrArg _ (funext fun a => (((E a).expands_iff ⟨_, (x a.1).mem⟩).1 (hE a)).symm)

end DerivedGeometry
