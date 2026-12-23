import Canon.DerivedGeometry.DG.Homology
import Canon.Lemmas.DerivedGeometry.DGModule.Basic

/-!
# Multilinear maps with one input

A multilinear map of dg modules with a single input is given by an additive map that is
semilinear, has degree zero and commutes with the differentials; composition of maps of tuples
with single inputs is composition of these maps.

## Main definitions and results

* `DerivedGeometry.MultilinearMap.extend f ha`: the additive map.
* `DerivedGeometry.ModuleTuple.extend_comp_maps`: composition.
-/

universe u v

open CategoryTheory DerivedGeometry.Koszul DirectSum

namespace DerivedGeometry

variable {k : Type v} [CommRing k]

namespace MultilinearMap

variable {A B : DGAlgCat.{u} k} {φ : A ⟶ B} {p : ℕ} {M : Fin p → DGModule A}
  {S : Finset (Fin p)} {N : DGModule B}

/-- The additive map that a multilinear map gives at one input, the others being zero. -/
noncomputable def extend (f : MultilinearMap φ M S N) {a : Fin p} (ha : a ∈ S) :
    (M a).carrier →+ N.carrier :=
  let _ := (M a).isInternal.chooseDecomposition
  (DirectSum.toAddMonoid fun n => f.inSlot ha (fun b => (M b).zeroHomog) n).comp
    (decomposeAddEquiv (M a).deg).toAddMonoidHom

variable (f : MultilinearMap φ M S N) {a : Fin p} (ha : a ∈ S)

/-- On homogeneous elements the additive map is the value on that element alone. -/
theorem extend_apply_mem (n : ℤ) (u : (M a).carrier) (hu : u ∈ (M a).deg n) :
    f.extend ha u = f.single a n u hu := by
  let _ := (M a).isInternal.chooseDecomposition
  show DirectSum.toAddMonoid (fun n => f.inSlot ha (fun b => (M b).zeroHomog) n)
    (decompose (M a).deg u) = _
  rw [decompose_of_mem _ hu, DirectSum.toAddMonoid_of]
  rfl

variable {f} (hS : S = {a})
include hS

/-- A map with one input only depends on that input. -/
theorem toFun_eq_extend (x : ∀ b, (M b).Homog) : f.toFun x = f.extend ha (x a).val := by
  rw [f.extend_apply_mem ha _ _ (x a).mem]
  refine f.congr' fun b hb => ?_
  rw [hS, Finset.mem_singleton] at hb
  subst hb
  simp

/-- The additive map of a map with one input has degree zero. -/
theorem extend_mem {n : ℤ} {u : (M a).carrier} (hu : u ∈ (M a).deg n) :
    f.extend ha u ∈ N.deg n := by
  subst hS
  rw [f.extend_apply_mem ha n u hu]
  have h := f.mem' (DGModule.slot (fun b => (M b).zeroHomog) a ⟨n, u, hu⟩)
  rw [Finset.sum_singleton] at h
  simpa [MultilinearMap.single] using h

/-- The additive map of a map with one input is semilinear. -/
theorem extend_smul (r : A.carrier) (u : (M a).carrier) :
    f.extend ha (r • u) = φ.toAlgHom r • f.extend ha u := by
  induction r using DirectSum.Decomposition.inductionOn A.deg with
  | zero => rw [zero_smul, map_zero, map_zero, zero_smul]
  | add r s hr hs => rw [add_smul, map_add, hr, hs, map_add, add_smul]
  | @homogeneous e r =>
    induction u using DGModule.induction_on with
    | h₀ => rw [smul_zero, map_zero, smul_zero]
    | hadd u v hu hv => rw [smul_add, map_add, hu, hv, map_add, smul_add]
    | hmem n u hu =>
      let x : ∀ b, (M b).Homog := DGModule.slot (fun b => (M b).zeroHomog) a ⟨n, u, hu⟩
      have h := f.map_smul' ha x r.1 r.2
      have h₀ : before S a (fun b => (x b).degree) = 0 :=
        Finset.sum_eq_zero fun b hb => if_neg (by
          rw [hS, Finset.mem_singleton] at hb
          simp [hb])
      rw [h₀, mul_zero, Int.negOnePow_zero, Units.val_one, one_smul, toFun_eq_extend ha hS,
        toFun_eq_extend ha hS] at h
      simpa [x] using h

/-- The additive map of a map with one input commutes with the differentials. -/
theorem extend_d (u : (M a).carrier) : f.extend ha ((M a).d u) = N.d (f.extend ha u) := by
  subst hS
  induction u using DGModule.induction_on with
  | h₀ => simp
  | hadd u v hu hv => rw [map_add, map_add, hu, hv, map_add, map_add]
  | hmem n u hu =>
    let x : ∀ b, (M b).Homog := DGModule.slot (fun b => (M b).zeroHomog) a ⟨n, u, hu⟩
    have h := f.d_apply' x
    have h₀ : before {a} a (fun b => (x b).degree) = 0 :=
      Finset.sum_eq_zero fun b hb => if_neg (by
        rw [Finset.mem_singleton] at hb
        simp [hb])
    rw [toFun_eq_extend ha rfl, Finset.sum_singleton, toFun_eq_extend ha rfl, h₀,
      Int.negOnePow_zero, Units.val_one, one_smul] at h
    simpa [x] using h.symm

end MultilinearMap

namespace ModuleTuple

variable {X Y Z : ModuleTuple.{u} k}

/-- Composites of maps with single inputs compose the additive maps. -/
theorem extend_comp_maps (f : X ⟶ Y) (g : Y ⟶ Z) {a : Fin X.index.card} {i : Fin Y.index.card}
    {l : Fin Z.index.card} (hf : fibre f.indexHom i = {a}) (hg : fibre g.indexHom l = {i})
    (hfg : fibre (f ≫ g).indexHom l = {a}) (u : (X.obj a).carrier) :
    ((f ≫ g).maps l).extend (hfg ▸ Finset.mem_singleton_self a) u =
      (g.maps l).extend (hg ▸ Finset.mem_singleton_self i)
        ((f.maps i).extend (hf ▸ Finset.mem_singleton_self a) u) := by
  induction u using DGModule.induction_on with
  | h₀ => simp
  | hadd u v hu hv => rw [map_add, hu, hv, map_add, map_add]
  | hmem n u hu =>
    let x : ∀ b, (X.obj b).Homog := DGModule.slot (fun b => (X.obj b).zeroHomog) a ⟨n, u, hu⟩
    have h₀ : crossing f.indexHom (fibre (f ≫ g).indexHom l) (fun b => (x b).degree) = 0 := by
      refine crossing_eq_zero _ fun b hb c hc hbc => ?_
      rw [hfg, Finset.mem_singleton] at hb hc
      subst hb hc
      exact lt_irrefl _ hbc.1
    have h : ((f ≫ g).maps l).toFun x =
        (((crossing f.indexHom (fibre (f ≫ g).indexHom l) fun b => (x b).degree).negOnePow : ℤ)) •
          (g.maps l).toFun (MultilinearMap.values f.maps x) := rfl
    rw [h₀, Int.negOnePow_zero, Units.val_one, one_smul,
      MultilinearMap.toFun_eq_extend _ hfg, MultilinearMap.toFun_eq_extend _ hg] at h
    change ((f ≫ g).maps l).extend _ (x a).val =
      (g.maps l).extend _ ((f.maps i).toFun x) at h
    rw [MultilinearMap.toFun_eq_extend _ hf] at h
    simpa [x] using h

end ModuleTuple

end DerivedGeometry
