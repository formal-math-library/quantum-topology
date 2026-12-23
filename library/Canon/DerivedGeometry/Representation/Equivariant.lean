import Canon.DerivedGeometry.DG.MultilinearMap
import Canon.DerivedGeometry.Representation.Complex
import Mathlib.RingTheory.Flat.Basic

/-!
# Equivariant multilinear maps of complexes of comodules

A multilinear map of the underlying complexes of complexes of comodules is equivariant when the
coaction on a value is obtained from expansions `∑ yᵢ ⊗ hᵢ` of the coactions on the inputs by
applying the map to the `yᵢ` and multiplying the `hᵢ`.  So equivariant maps with inputs at `S`
are the maps of complexes of comodules out of the tensor product of the inputs, the coaction on a
tensor product being the product of the coactions.

The value computed from expansions only depends on the tensors that they expand, and equivariant
maps compose.

## Main definitions

* `DerivedGeometry.Expansion M n`: finite sums `∑ yᵢ ⊗ hᵢ` with `yᵢ` of degree `n`;
* `DerivedGeometry.IsEquivariant f`: the multilinear map `f` is equivariant.
-/

universe u

open CategoryTheory DerivedGeometry.Koszul
open scoped TensorProduct

namespace DerivedGeometry

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [Bialgebra k H]

/-- A finite sum of pure tensors `∑ yᵢ ⊗ hᵢ` with all `yᵢ` in the piece of degree `n` of a
complex of comodules. -/
def Expansion (M : ComoduleComplex k H) (n : ℤ) : Type u :=
  Σ r : ℕ, Fin r → M.deg n × H

/-- The tensor that an expansion expands. -/
noncomputable def Expansion.toTensor {M : ComoduleComplex k H} {n : ℤ} (E : Expansion M n) :
    M.deg n ⊗[k] H :=
  ∑ i, (E.2 i).1 ⊗ₜ[k] (E.2 i).2

/-- An expansion is an expansion of the coaction on `x` if it sums to it. -/
def Expansion.Expands {M : ComoduleComplex k H} {n : ℤ} (E : Expansion M n)
    (x : M.toComod.carrier) : Prop :=
  M.toComod.coact x = (M.deg n).subtype.rTensor H E.toTensor

/-- The coaction on an element of a piece has an expansion in that piece. -/
theorem exists_expands (M : ComoduleComplex k H) {n : ℤ} {x : M.toComod.carrier}
    (hx : x ∈ M.deg n) : ∃ E : Expansion M n, E.Expands x := by
  obtain ⟨t, ht⟩ := M.coact_mem hx
  obtain ⟨s, hs⟩ := TensorProduct.exists_finset t
  refine ⟨⟨s.card, fun i => (s.equivFin.symm i).1⟩, ?_⟩
  change M.toComod.coact x = _
  rw [← ht, hs]
  refine congrArg _ ?_
  rw [← s.sum_coe_sort]
  exact (Fintype.sum_equiv s.equivFin.symm _ _ fun i => rfl).symm

variable {p q : ℕ}
  {φ : (groundAlgebra k).obj ⟶ (groundAlgebra k).obj}
  {M : Fin p → ComoduleComplex k H} {S : Finset (Fin p)} {N : ComoduleComplex k H}

/-- A tuple with the members at the positions of `S` replaced by elements of the same degrees. -/
def replaceAt (x : ∀ a, (M a).toDGModule.Homog)
    (y : ∀ a : {a // a ∈ S}, (M a).deg (x a).degree) : ∀ a, (M a).toDGModule.Homog :=
  fun a => if h : a ∈ S then ⟨(x a).degree, (y ⟨a, h⟩).1, (y ⟨a, h⟩).2⟩ else x a

@[simp]
theorem replaceAt_degree (x : ∀ a, (M a).toDGModule.Homog)
    (y : ∀ a : {a // a ∈ S}, (M a).deg (x a).degree) (a : Fin p) :
    (replaceAt x y a).degree = (x a).degree := by
  by_cases h : a ∈ S <;> simp [replaceAt, h]

theorem replaceAt_of_mem (x : ∀ a, (M a).toDGModule.Homog)
    (y : ∀ a : {a // a ∈ S}, (M a).deg (x a).degree) {a : Fin p} (h : a ∈ S) :
    replaceAt x y a = ⟨(x a).degree, (y ⟨a, h⟩).1, (y ⟨a, h⟩).2⟩ :=
  dif_pos h

/-- The value on the coactions of the inputs: for expansions `∑ yᵢ ⊗ hᵢ` at the positions of `S`,
the sum over all choices of one term at each position of the map applied to the chosen `yᵢ`,
tensored with the product of the chosen `hᵢ`. -/
noncomputable def valueOnExpansions
    (f : MultilinearMap φ (fun a => (M a).toDGModule) S N.toDGModule)
    (x : ∀ a, (M a).toDGModule.Homog) (E : ∀ a : {a // a ∈ S}, Expansion (M a) (x a).degree) :
    N.toComod.carrier ⊗[k] H :=
  ∑ c : ∀ a, Fin (E a).1,
    f.toFun (replaceAt x fun a => ((E a).2 (c a)).1) ⊗ₜ[k] ∏ a, ((E a).2 (c a)).2

/-- A multilinear map between complexes of comodules is *equivariant* if the coaction on its
value is its value on the coactions of its inputs: if `ρ xₐ = ∑ yₐᵢ ⊗ hₐᵢ` at each position then
`ρ f(x) = ∑ f(y) ⊗ ∏ h`, the sum over the choices of one term at each position.  With no inputs
it says that the value is invariant.

See more: standard textbooks -/
def IsEquivariant (f : MultilinearMap φ (fun a => (M a).toDGModule) S N.toDGModule) : Prop :=
  ∀ (x : ∀ a, (M a).toDGModule.Homog) (E : ∀ a : {a // a ∈ S}, Expansion (M a) (x a).degree),
    (∀ a, (E a).Expands (x a.1).val) → N.toComod.coact (f.toFun x) = valueOnExpansions f x E

section independence

variable (f : MultilinearMap φ (fun a => (M a).toDGModule) S N.toDGModule)

/-- An input is linear over the ground field. -/
theorem map_smul_slot {a : Fin p} (ha : a ∈ S) (x : ∀ b, (M b).toDGModule.Homog) {n : ℤ}
    (c : k) (v : (M a).deg n) :
    f.toFun (DGModule.slot x a ⟨n, (c • v : (M a).deg n).1, (c • v).2⟩) =
      c • f.toFun (DGModule.slot x a ⟨n, v.1, v.2⟩) := by
  have hc : c ∈ (groundAlgebra k).obj.deg 0 := by simp [groundDeg]
  have h := f.map_smul' ha (DGModule.slot x a ⟨n, v.1, v.2⟩) c hc
  rw [zero_mul, Int.negOnePow_zero, Units.val_one, one_smul] at h
  have e : φ.toAlgHom c = c := AlgHom.commutes φ.toAlgHom c
  rw [e] at h
  refine Eq.trans (congrArg f.toFun ?_) h
  have hs : (⟨n, (c • v : (M a).deg n).1, (c • v).2⟩ : (M a).toDGModule.Homog) =
      (DGModule.slot x a ⟨n, v.1, v.2⟩ a).smul c hc := by
    ext
    · simp
    · simp
  rw [hs]
  exact (Function.update_idem _ _ x).symm

/-- With expansions at all positions but `a`, the value as a linear map of the tensor at `a`. -/
noncomputable def valueAt {a : {a // a ∈ S}} (x : ∀ b, (M b).toDGModule.Homog)
    (E : ∀ b : {b // b ≠ a}, Expansion (M b.1) (x b.1).degree) :
    (M a).deg (x a).degree ⊗[k] H →ₗ[k] N.toComod.carrier ⊗[k] H :=
  TensorProduct.lift <| LinearMap.mk₂ k
    (fun (v : (M a).deg (x a).degree) (h : H) => ∑ c : ∀ b, Fin (E b).1,
      f.toFun (DGModule.slot (replaceAt x fun b => if hb : b = a then 0
        else ((E ⟨b, hb⟩).2 (c ⟨b, hb⟩)).1) a.1 ⟨(x a).degree, v.1, v.2⟩) ⊗ₜ[k]
          (h * ∏ b, ((E b).2 (c b)).2))
    (fun v w h => by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [← TensorProduct.add_tmul]
      exact congrArg (fun t => t ⊗ₜ[k] _) (f.map_add' a.2 _ v.1 w.1 v.2 w.2))
    (fun r v h => by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [TensorProduct.smul_tmul']
      exact congrArg (fun t => t ⊗ₜ[k] _) (map_smul_slot f a.2 _ r v))
    (fun v h h' => by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [← TensorProduct.tmul_add, add_mul])
    (fun r v h => by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [smul_mul_assoc, TensorProduct.tmul_smul])

theorem valueOnExpansions_eq_valueAt {a : {a // a ∈ S}} (x : ∀ b, (M b).toDGModule.Homog)
    (E : ∀ b : {b // b ∈ S}, Expansion (M b) (x b).degree) :
    valueOnExpansions f x E = valueAt f (a := a) x (fun b => E b.1) (E a).toTensor := by
  classical
  rw [valueOnExpansions, Expansion.toTensor, map_sum,
    ← (Equiv.piSplitAt a fun b => Fin (E b).1).symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [valueAt, TensorProduct.lift.tmul, LinearMap.mk₂_apply]
  refine Finset.sum_congr rfl fun c _ => ?_
  let d := (Equiv.piSplitAt a fun b => Fin (E b).1).symm (i, c)
  have hd : d a = i := by simp [d]
  have hd' : ∀ b : {b // b ≠ a}, d b.1 = c b := fun b => by simp [d, b.2]
  refine congrArg₂ (fun y h => y ⊗ₜ[k] h) (f.congr' fun b hb => ?_) ?_
  · rcases eq_or_ne b a.1 with rfl | hne
    · rw [replaceAt_of_mem _ _ hb, DGModule.slot, Function.update_self]
      simp
    · have hne' : (⟨b, hb⟩ : {b // b ∈ S}) ≠ a := fun e => hne (congrArg Subtype.val e)
      rw [replaceAt_of_mem _ _ hb, DGModule.slot, Function.update_of_ne hne,
        replaceAt_of_mem _ _ hb]
      simp only [dif_neg hne']
      exact congrArg (fun j => (⟨_, ((E ⟨b, hb⟩).2 j).1.1, ((E ⟨b, hb⟩).2 j).1.2⟩ :
        (M b).toDGModule.Homog)) (hd' ⟨_, hne'⟩)
  · rw [Fintype.prod_eq_mul_prod_subtype_ne _ a]
    refine congrArg₂ (· * ·) ?_ (Finset.prod_congr rfl fun b _ => ?_)
    · exact congrArg (fun j => ((E a).2 j).2) hd
    · exact congrArg (fun j => ((E b.1).2 j).2) (hd' b)

/-- The value on expansions only depends on the tensors that they expand. -/
theorem valueOnExpansions_congr (x : ∀ b, (M b).toDGModule.Homog)
    (E E' : ∀ b : {b // b ∈ S}, Expansion (M b) (x b).degree)
    (h : ∀ b, (E b).toTensor = (E' b).toTensor) :
    valueOnExpansions f x E = valueOnExpansions f x E' := by
  classical
  suffices key : ∀ U : Finset {b // b ∈ S},
      valueOnExpansions f x (fun b => if b ∈ U then E' b else E b) = valueOnExpansions f x E by
    simpa using (key Finset.univ).symm
  intro U
  induction U using Finset.induction_on with
  | empty => simp
  | insert a U ha ih =>
    rw [← ih, valueOnExpansions_eq_valueAt f (a := a), valueOnExpansions_eq_valueAt f (a := a)]
    have e₁ : (fun b : {b // b ≠ a} => if b.1 ∈ insert a U then E' b.1 else E b.1) =
        fun b : {b // b ≠ a} => if b.1 ∈ U then E' b.1 else E b.1 := funext fun b => by simp [b.2]
    rw [e₁]
    simp [ha, h a]

end independence

section oneTerm

/-- The expansion with one term. -/
def oneTerm (x : ∀ a, (M a).toDGModule.Homog) (g : Fin p → H) (a : {a // a ∈ S}) :
    Expansion (M a) (x a).degree :=
  ⟨1, fun _ => (⟨(x a.1).val, (x a.1).mem⟩, g a.1)⟩

/-- The tensor of the expansion with one term. -/
theorem toTensor_oneTerm (x : ∀ a, (M a).toDGModule.Homog) (g : Fin p → H) (a : {a // a ∈ S}) :
    (oneTerm x g a).toTensor = (⟨(x a.1).val, (x a.1).mem⟩ : (M a.1).deg (x a.1).degree) ⊗ₜ g a.1 :=
  Fin.sum_univ_one _

/-- The value on expansions with one term is the value tensored with the product. -/
theorem valueOnExpansions_oneTerm
    (f : MultilinearMap φ (fun a => (M a).toDGModule) S N.toDGModule)
    (x : ∀ a, (M a).toDGModule.Homog) (g : Fin p → H) :
    valueOnExpansions f x (oneTerm x g) = f.toFun x ⊗ₜ[k] ∏ a ∈ S, g a := by
  let u : Unique (∀ a : {a // a ∈ S}, Fin (oneTerm x g a).1) :=
    ⟨⟨fun _ => (0 : Fin 1)⟩, fun c => funext fun a => Subsingleton.elim (α := Fin 1) _ _⟩
  rw [valueOnExpansions, Fintype.sum_subsingleton _ u.default]
  refine congrArg₂ (fun y h => y ⊗ₜ[k] h) (f.congr' fun a ha => ?_) (Finset.prod_coe_sort S g)
  rw [replaceAt_of_mem _ _ ha]
  rfl

/-- Over the ground field as bialgebra every multilinear map is equivariant: complexes of
comodules over it are complexes of vector spaces. -/
theorem isEquivariant_self {M : Fin p → ComoduleComplex k k} {N : ComoduleComplex k k}
    (f : MultilinearMap φ (fun a => (M a).toDGModule) S N.toDGModule) : IsEquivariant f := by
  have trivial' : ∀ (P : ComoduleComplex k k) (v : P.toComod.carrier),
      P.toComod.coact v = v ⊗ₜ[k] (1 : k) := fun P v => by
    have h := P.toComod.counit_apply v
    rwa [show (Coalgebra.counit (R := k) (A := k)) = LinearMap.id from rfl,
      LinearMap.lTensor_id] at h
  intro x E hE
  rw [valueOnExpansions_congr f x E (oneTerm x fun _ => 1) fun a => ?_,
    valueOnExpansions_oneTerm, Finset.prod_const_one, trivial']
  refine Module.Flat.rTensor_preserves_injective_linearMap _ (Submodule.injective_subtype _) ?_
  rw [toTensor_oneTerm, LinearMap.rTensor_tmul]
  exact (hE a).symm.trans (trivial' _ _)

end oneTerm

section closure

variable {T : Finset (Fin q)} {L : Fin q → ComoduleComplex k H} {K : ComoduleComplex k H}
  {ψ : (groundAlgebra k).obj ⟶ (groundAlgebra k).obj} {α : Fin p → Option (Fin q)}

/-- The identity of the complex at one position is equivariant. -/
theorem isEquivariant_proj (a : Fin p) (hS : S = {a}) :
    IsEquivariant (N := M a) (MultilinearMap.proj (fun b => (M b).toDGModule) a S hS) := by
  classical
  subst hS
  intro x E hE
  let a₀ : {b // b ∈ ({a} : Finset (Fin p))} := ⟨a, Finset.mem_singleton_self a⟩
  let u : Unique {b // b ∈ ({a} : Finset (Fin p))} :=
    ⟨⟨a₀⟩, fun b => Subtype.ext (Finset.mem_singleton.1 b.2)⟩
  change (M a).toComod.coact (x a).val = _
  rw [show (M a).toComod.coact (x a).val = _ from hE a₀, valueOnExpansions, Expansion.toTensor,
    map_sum]
  refine Fintype.sum_equiv (@Equiv.piUnique _ u fun b => Fin (E b).1).symm _ _ fun i => ?_
  rw [LinearMap.rTensor_tmul]
  refine congrArg₂ (fun y h => y ⊗ₜ[k] h) ?_ ?_
  · change _ = (replaceAt x _ a).val
    rw [replaceAt_of_mem x _ a₀.2]
    exact congrArg (fun j => ((E a₀).2 j).1.1)
      ((@Equiv.piUnique _ u fun b => Fin (E b).1).apply_symm_apply i).symm
  · let := u
    rw [Fintype.prod_subsingleton _ a₀]
    exact congrArg (fun j => ((E a₀).2 j).2)
      ((@Equiv.piUnique _ u fun b => Fin (E b).1).apply_symm_apply i).symm

/-- The positions of a preimage, sorted by their images. -/
noncomputable def preimageEquiv (hS : IsPreimage α T S) :
    (Σ j : {j // j ∈ T}, {a // a ∈ fibre α j.1}) ≃ {a // a ∈ S} :=
  Equiv.ofBijective (fun t => ⟨t.2.1, hS.mem t.1.2 (mem_fibre.1 t.2.2)⟩) <| by
    refine ⟨fun t t' h => ?_, fun a => ?_⟩
    · have h' : t.2.1 = t'.2.1 := congrArg Subtype.val h
      exact Sigma.subtype_ext (Subtype.ext (Option.some_injective _
        ((mem_fibre.1 t.2.2).symm.trans (h' ▸ mem_fibre.1 t'.2.2)))) h'
    · obtain ⟨j, hj, ha⟩ := (hS a.1).1 a.2
      exact ⟨⟨⟨j, hj⟩, ⟨a.1, mem_fibre.2 ha⟩⟩, rfl⟩

/-- Equivariant maps compose. -/
theorem isEquivariant_comp (f : ∀ j, MultilinearMap φ (fun a => (M a).toDGModule) (fibre α j)
      (L j).toDGModule)
    (g : MultilinearMap ψ (fun j => (L j).toDGModule) T K.toDGModule) (hS : IsPreimage α T S)
    (hf : ∀ j, IsEquivariant (f j)) (hg : IsEquivariant g) :
    IsEquivariant (MultilinearMap.comp f g hS) := by
  classical
  intro x E hE
  let e := preimageEquiv hS
  let sgn : ℤ := ((crossing α S fun a => (x a).degree).negOnePow : ℤ)
  let v := MultilinearMap.values f x
  let F (j : {j // j ∈ T}) (a : {a // a ∈ fibre α j.1}) : Expansion (M a.1) (x a.1).degree :=
    E (e ⟨j, a⟩)
  let C (j : {j // j ∈ T}) : Type := ∀ a, Fin (F j a).1
  let out (j : {j // j ∈ T}) (c : C j) : (L j.1).deg (v j.1).degree :=
    ⟨(f j.1).toFun (replaceAt x fun a => ((F j a).2 (c a)).1), by
      have h := (f j.1).mem' (replaceAt x fun a => ((F j a).2 (c a)).1)
      simp only [replaceAt_degree] at h
      exact h⟩
  let E' (j : {j // j ∈ T}) : Expansion (L j.1) (v j.1).degree :=
    ⟨Fintype.card (C j), fun i =>
      (out j ((Fintype.equivFin (C j)).symm i),
        ∏ a, ((F j a).2 ((Fintype.equivFin (C j)).symm i a)).2)⟩
  have hE' : ∀ j, (E' j).Expands (v j.1).val := fun j => by
    refine (hf j.1 x (F j) fun a => hE (e ⟨j, a⟩)).trans ?_
    change valueOnExpansions (f j.1) x (F j) = (Submodule.subtype _).rTensor H
      (∑ i : Fin (Fintype.card (C j)), ((E' j).2 i).1 ⊗ₜ[k] ((E' j).2 i).2)
    rw [map_sum]
    exact (Fintype.sum_equiv (Fintype.equivFin (C j)).symm _ _ fun i => rfl).symm
  change K.toComod.coact (sgn • g.toFun v) = _
  rw [map_zsmul, hg v E' hE', valueOnExpansions, valueOnExpansions, Finset.smul_sum]
  let Φ : (∀ b, Fin (E b).1) ≃ ∀ j, Fin (E' j).1 :=
    ((Equiv.piCongrLeft (fun b => Fin (E b).1) e).symm.trans
      (Equiv.piCurry fun (j : {j // j ∈ T}) (a : {a // a ∈ fibre α j.1}) => Fin (F j a).1)).trans
        (Equiv.piCongrRight fun j => Fintype.equivFin (C j))
  have hΦ : ∀ c j, (Fintype.equivFin (C j)).symm (Φ c j) = fun a => c (e ⟨j, a⟩) := fun c j =>
    (Fintype.equivFin (C j)).symm_apply_apply fun a => c (e ⟨j, a⟩)
  refine (Fintype.sum_equiv Φ _ _ fun c => ?_).symm
  let y := fun b => ((E b).2 (c b)).1
  change MultilinearMap.toFun (MultilinearMap.comp f g hS) (replaceAt x y) ⊗ₜ[k] _ = _
  rw [MultilinearMap.comp_toFun]
  simp only [replaceAt_degree]
  rw [← TensorProduct.smul_tmul']
  refine congrArg (fun t => sgn • t) (congrArg₂ (fun w h => w ⊗ₜ[k] h) (g.congr' fun j hj => ?_) ?_)
  · rw [replaceAt_of_mem _ _ hj]
    have hy : ∀ a ∈ fibre α j, replaceAt x y a =
        replaceAt x (fun b : {a // a ∈ fibre α j} =>
          ((F ⟨j, hj⟩ b).2 ((Fintype.equivFin (C ⟨j, hj⟩)).symm (Φ c ⟨j, hj⟩) b)).1) a :=
      fun a ha => by
        rw [replaceAt_of_mem _ _ (hS.mem hj (mem_fibre.1 ha)), replaceAt_of_mem _ _ ha, hΦ]
        rfl
    ext
    · change ∑ a ∈ fibre α j, (replaceAt x y a).degree = ∑ a ∈ fibre α j, (x a).degree
      exact Finset.sum_congr rfl fun a _ => replaceAt_degree x y a
    · exact (f j).congr' hy
  · rw [← e.prod_comp, Fintype.prod_sigma]
    refine Finset.prod_congr rfl fun j _ => Finset.prod_congr rfl fun a _ => ?_
    rw [hΦ]

end closure

section restrict

variable {H' : Type u} [CommRing H'] [Bialgebra k H']

/-- A multilinear map, seen between the complexes restricted along a map of bialgebras. -/
abbrev restrictMap (h : H →ₐc[k] H')
    (f : MultilinearMap φ (fun a => (M a).toDGModule) S N.toDGModule) :
    MultilinearMap φ (fun a => ((M a).restrict h).toDGModule) S (N.restrict h).toDGModule where
  toFun := f.toFun
  mem' := f.mem'
  congr' := f.congr'
  map_add' := f.map_add'
  map_smul' := f.map_smul'
  d_apply' := f.d_apply'

/-- An equivariant map stays equivariant after restriction along a map of bialgebras. -/
theorem isEquivariant_restrictMap (h : H →ₐc[k] H')
    {f : MultilinearMap φ (fun a => (M a).toDGModule) S N.toDGModule} (hf : IsEquivariant f) :
    IsEquivariant (M := fun a => (M a).restrict h) (restrictMap h f) := by
  classical
  intro x E hE
  have hx : ∀ a : {a // a ∈ S}, ∃ D : Expansion (M a) (x a).degree, D.Expands (x a.1).val :=
    fun a => exists_expands (M a.1) (x a.1).mem
  choose D hD using hx
  let D' (a : {a // a ∈ S}) : Expansion ((M a).restrict h) (x a).degree :=
    ⟨(D a).1, fun i => (((D a).2 i).1, h ((D a).2 i).2)⟩
  have e : ∀ a, (D' a).toTensor = (h : H →ₗ[k] H').lTensor _ (D a).toTensor := fun a => by
    change ∑ i, ((D' a).2 i).1 ⊗ₜ[k] ((D' a).2 i).2 =
      (h : H →ₗ[k] H').lTensor _ (∑ i, ((D a).2 i).1 ⊗ₜ[k] ((D a).2 i).2)
    rw [map_sum]
    rfl
  have hD' : ∀ a, (D' a).toTensor = (E a).toTensor := fun a => by
    refine Module.Flat.rTensor_preserves_injective_linearMap _ Subtype.val_injective
      (Eq.trans ?_ (hE a))
    rw [e]
    exact (ComoduleComplex.lTensor_rTensor (h : H →ₗ[k] H')
      ((M a.1).deg (x a.1).degree).subtype _).trans
        (congrArg ((h : H →ₗ[k] H').lTensor _) (hD a).symm)
  rw [← valueOnExpansions_congr (restrictMap h f) x D' E hD']
  refine (congrArg ((h : H →ₗ[k] H').lTensor _) (hf x D hD)).trans ?_
  refine (map_sum ((h : H →ₗ[k] H').lTensor _) _ _).trans
    (Fintype.sum_congr _ _ fun c => ?_)
  exact congrArg (fun t => f.toFun _ ⊗ₜ[k] t) (map_prod h _ _)

end restrict

end DerivedGeometry
