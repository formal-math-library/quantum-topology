import Canon.Lemmas.DerivedGeometry.DGHom.AtiyahDerivation
import Canon.Lemmas.DerivedGeometry.DGModule.Basic
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Differentials.PartialDerivatives

/-!
# The differentials of a semifree algebra are semifree

The differentials of a semifree algebra are the semifree module on its generators, the generator
`g` corresponding to `D g`; the differential of the generator `g` is the vector of partial
derivatives of `d g`.  The coordinates of a differential are read off from its jet.

* `DerivedGeometry.FreeGenerators.differentialsModule`: the semifree module;
* `DerivedGeometry.FreeGenerators.toDifferentials`: the map to the differentials;
* `DerivedGeometry.FreeGenerators.toDifferentials_bijective`: it is bijective;
* `DerivedGeometry.FreeGenerators.ofDifferentials`: the inverse map.
-/

universe u

open CategoryTheory DirectSum CommDGAlgCat DerivedGeometry.DG

namespace DerivedGeometry.FreeGenerators

attribute [local instance] FreeGenerators.order

variable {k : Type u} [CommRing k] {A : CommDGAlgCat.{u} k} (G : FreeGenerators A)

/-- The combination of the differentials of the generators with given coefficients. -/
noncomputable abbrev combineD : (G.Index →₀ A.obj.carrier) →ₗ[A.obj.carrier]
    (differentials A).carrier :=
  Finsupp.linearCombination A.obj.carrier fun i => universalDerivation A (G.gen i)

variable [Algebra ℚ k]

/-- The pair of the zero section and the jet, on the tensor square. -/
noncomputable def pairJet : TensorCarrier A A →ₐ[k] TensorCarrier A G.unitTarget :=
  GradedTensorProduct.lift A.obj.deg A.obj.deg (tensorLeft A G.unitTarget).hom.toAlgHom G.jet
    fun i j a b => by
      rw [Units.smul_def, mul_comm j i]
      exact (tensor A G.unitTarget).property ((tensorLeft A G.unitTarget).hom.map_mem a.2)
        (G.jet_mem b.2)

theorem pairJet_tm (a b : A.obj.carrier) : G.pairJet (tm a b) = tm a 1 * G.jet b := rfl

theorem jetFst_pairJet (z : TensorCarrier A A) :
    G.jetFst (G.pairJet z) = multiplicationAlgHom A z := by
  induction z using tensor_induction with
  | h0 => simp
  | hadd x y hx hy => simp [hx, hy]
  | h i j a b _ _ => rw [pairJet_tm, jetFst_tm_one_mul, jetFst_jet, multiplicationAlgHom_tm]

theorem pairJet_eq_zero {z : TensorCarrier A A} (hz : z ∈ diagonalSquare A) : G.pairJet z = 0 := by
  replace hz := (mem_diagonalSquare A).1 hz
  induction hz using AddSubgroup.closure_induction with
  | mem z hz =>
    obtain ⟨a, b, ha, hb, rfl⟩ := hz
    exact (map_mul G.pairJet a b).trans (G.mul_eq_zero_of_jetFst
      ((G.jetFst_pairJet a).trans ha) ((G.jetFst_pairJet b).trans hb))
  | zero => exact map_zero _
  | add a b _ _ ha hb => exact (map_add G.pairJet a b).trans (by rw [ha, hb, add_zero])
  | neg a _ ha => exact (map_neg G.pairJet a).trans (by rw [ha, neg_zero])

/-- The pairing on the first neighbourhood of the diagonal. -/
noncomputable def neighbourhoodJet :
    (firstNeighbourhood A).obj.carrier →ₐ[k] TensorCarrier A G.unitTarget :=
  (diagonalSquare A).ringCon.liftₐ G.pairJet fun x y h =>
    (RingCon.ker_apply _).2 (sub_eq_zero.1 ((map_sub G.pairJet x y).symm.trans
      (G.pairJet_eq_zero ((TwoSidedIdeal.rel_iff _ _ _).1 h))))

/-- The coordinates of a differential. -/
noncomputable def coordinates : (differentials A).carrier →+ (G.Index →₀ A.obj.carrier) :=
  AddMonoidHom.mk' (fun w => G.jetSnd (G.neighbourhoodJet w.1)) fun v w =>
    (congrArg G.jetSnd (map_add G.neighbourhoodJet v.1 w.1)).trans (map_add G.jetSnd _ _)

theorem coordinates_smul_universalDerivation (a b : A.obj.carrier) :
    G.coordinates (a • universalDerivation A b) = a • G.partialD b := by
  let x : TensorCarrier A A := tm a 1
  let y : TensorCarrier A A := tm 1 b
  let z : TensorCarrier A A := tm b 1
  have e : G.jetSnd (G.pairJet (x * (y - z))) = a • G.partialD b := by
    have hz : G.jetSnd (tm b (1 : G.unitTarget.obj.carrier)) = 0 :=
      Finsupp.ext fun j => by rw [jetSnd_tm_apply, unitSnd_one]; simp
    simp only [x, y, z, map_mul, map_sub, pairJet_tm, map_one, mul_one, ← tm_one, one_mul,
      jetSnd_tm_one_mul, hz, sub_zero, partialD_apply]
  exact e

theorem coordinates_combineD (x : G.Index →₀ A.obj.carrier) :
    G.coordinates (G.combineD x) = x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single i c =>
    rw [Finsupp.linearCombination_single, coordinates_smul_universalDerivation, partialD_gen,
      Finsupp.smul_single, smul_eq_mul, mul_one]

theorem universalDerivation_eq_combineD (r : A.obj.carrier) :
    universalDerivation A r = G.combineD (G.partialD r) := by
  have hone : universalDerivation A 1 = 0 := Subtype.ext (sub_eq_zero.2
    ((map_one (derivationSection A).hom.toAlgHom).trans
      (map_one (zeroSection A).hom.toAlgHom).symm))
  induction r using G.induction_on with
  | hone => rw [hone, partialD_one, map_zero]
  | hzero => simp
  | hadd a b ha hb => simp [ha, hb]
  | hsmul c a ha =>
    have hc : universalDerivation A (c • a) =
        algebraMap k A.obj.carrier c • universalDerivation A a := by
      have hd : universalDerivation A (algebraMap k A.obj.carrier c) = 0 :=
        Subtype.ext (sub_eq_zero.2 (((derivationSection A).hom.toAlgHom.commutes c).trans
          ((zeroSection A).hom.toAlgHom.commutes c).symm))
      have hc₀ : algebraMap k A.obj.carrier c ∈ A.obj.deg 0 := by
        rw [Algebra.algebraMap_eq_smul_one]
        exact Submodule.smul_mem _ c (SetLike.one_mem_graded _)
      rw [Algebra.smul_def, universalDerivation_mul hc₀, hd, smul_zero, zero_add]
    rw [hc, ha, map_smul G.partialD, ← algebraMap_smul A.obj.carrier c (G.partialD a), map_smul]
  | hgen i a ha =>
    rw [universalDerivation_mul (G.gen_mem i), ha, partialD_gen_mul, map_add, map_smul,
      Finsupp.linearCombination_single, add_comm]

/-- Every differential is a combination of those of the generators. -/
theorem combineD_surjective : Function.Surjective G.combineD := by
  intro w
  let cls : TensorCarrier A A →ₐ[k] (firstNeighbourhood A).obj.carrier :=
    (toNeighbourhood A).hom.toAlgHom
  let val : (differentials A).carrier →+ (firstNeighbourhood A).obj.carrier :=
    AddMonoidHom.mk' (fun u => u.1) fun _ _ => rfl
  have key : ∀ z : TensorCarrier A A, ∃ u, val (G.combineD u) =
      cls z - cls (tm (multiplicationAlgHom A z) 1) := fun z => by
    induction z using tensor_induction with
    | h0 => exact ⟨0, by rw [map_zero, map_zero, map_zero, map_zero, zero_tm, map_zero, sub_zero]⟩
    | hadd x y hx hy =>
      obtain ⟨u, hu⟩ := hx
      obtain ⟨v, hv⟩ := hy
      refine ⟨u + v, ?_⟩
      rw [map_add, map_add, hu, hv, map_add, map_add, add_tm, map_add]
      abel
    | h i j a b _ _ =>
      refine ⟨a • G.partialD b, ?_⟩
      rw [map_smul, ← universalDerivation_eq_combineD]
      show cls (tm a 1) * (cls (tm 1 b) - cls (tm b 1)) = _
      have e₁ : tm a (1 : A.obj.carrier) * tm 1 b = tm a b :=
        (tm_mul a b (SetLike.one_mem_graded A.obj.deg) (SetLike.one_mem_graded A.obj.deg)).trans
          (by simp)
      have e₂ : tm a (1 : A.obj.carrier) * tm b 1 = tm (a * b) 1 :=
        (tm_mul a 1 (SetLike.one_mem_graded A.obj.deg) ‹b ∈ A.obj.deg j›).trans (by simp)
      rw [mul_sub, ← map_mul cls, ← map_mul cls, e₁, e₂, multiplicationAlgHom_tm]
  obtain ⟨z, hz⟩ := DGQuotient.mk_surjective w.1
  obtain ⟨u, hu⟩ := key z
  have h0 : multiplicationAlgHom A z = 0 := by
    have h : (augmentation A).hom.toAlgHom w.1 = 0 := w.2
    rw [← hz] at h
    exact h
  rw [h0, zero_tm, map_zero, sub_zero] at hu
  exact ⟨u, Subtype.ext (hu.trans hz)⟩

theorem combineD_injective : Function.Injective G.combineD :=
  Function.LeftInverse.injective G.coordinates_combineD

theorem d_universalDerivation_gen (i : G.Index) :
    (differentials A).d (universalDerivation A (G.gen i)) =
      G.combineD (G.partialD (A.obj.d (G.gen i))) := by
  rw [← universalDerivation_d, universalDerivation_eq_combineD]

/-- The semifree module of differentials of a semifree algebra. -/
noncomputable def differentialsModule : SemifreeModule A.obj where
  basis := G.Index
  degree i := G.degree i
  rank := G.degree
  differential i := G.partialD (A.obj.d (G.gen i))
  differential_mem i j := G.partialD_mem (A.obj.d_mem (G.gen_mem i)) j
  rank_lt i j h := by
    by_contra hn
    exact h (G.eq_zero_of_neg (by omega) (G.partialD_mem (A.obj.d_mem (G.gen_mem i)) j))
  differential_sq i := by
    refine G.combineD_injective ?_
    have key : ∀ x : G.Index →₀ A.obj.carrier,
        G.combineD (SemifreeModule.extendD A.obj (fun i => G.partialD (A.obj.d (G.gen i))) x) =
          (differentials A).d (G.combineD x) := fun x => by
      induction x using Finsupp.induction_linear with
      | zero => simp
      | add x y hx hy => simp [hx, hy]
      | single j a =>
        rw [SemifreeModule.extendD_single, map_add, map_smul, Finsupp.linearCombination_single,
          Finsupp.linearCombination_single, DGModule.d_smul_twist, d_universalDerivation_gen]
    rw [key, ← d_universalDerivation_gen, (differentials A).d_d, map_zero]

/-- The map from the semifree module to the differentials. -/
noncomputable def toDifferentials : G.differentialsModule.toDGModule ⟶ differentials A :=
  G.differentialsModule.lift (fun i => universalDerivation A (G.gen i))
    (fun i => universalDerivation_mem (G.gen_mem i)) fun i => G.d_universalDerivation_gen i

theorem toDifferentials_apply (x : G.Index →₀ A.obj.carrier) :
    G.toDifferentials.toLinearMap x = G.combineD x := rfl

/-- **The differentials of a semifree algebra are free on the differentials of the generators.** -/
theorem toDifferentials_bijective : Function.Bijective G.toDifferentials.toLinearMap :=
  ⟨G.combineD_injective, G.combineD_surjective⟩

theorem coordinates_mem {n : ℤ} {w : (differentials A).carrier}
    (hw : w ∈ (differentials A).deg n) (j : G.Index) :
    G.coordinates w j ∈ A.obj.deg (n - G.degree j) := by
  obtain ⟨x, hx, he⟩ := (hw : w.1 ∈ (firstNeighbourhood A).obj.deg n)
  refine (DFunLike.congr_fun (congrArg (fun q => G.jetSnd (G.neighbourhoodJet q)) he) j :) ▸ ?_
  show G.jetSnd (G.pairJet x) j ∈ _
  clear he
  induction hx using Submodule.span_induction with
  | zero => exact (congrArg G.jetSnd (map_zero G.pairJet)).trans (map_zero G.jetSnd) ▸ zero_mem _
  | add x y _ _ hx hy =>
    exact (congrArg G.jetSnd (map_add G.pairJet x y)).trans (map_add G.jetSnd _ _) ▸
      add_mem hx hy
  | smul c x _ hx =>
    exact (congrArg G.jetSnd (map_smul G.pairJet c x)).trans (map_smul G.jetSnd c _) ▸
      Submodule.smul_mem _ c hx
  | mem x hx =>
    obtain ⟨p, q, a, b, rfl, ha, hb, rfl⟩ := hx
    rw [pairJet_tm, jetSnd_tm_one_mul, Finsupp.smul_apply, smul_eq_mul, add_sub_assoc]
    exact SetLike.mul_mem_graded ha (G.partialD_mem hb j)

theorem combineD_coordinates (w : (differentials A).carrier) :
    G.combineD (G.coordinates w) = w := by
  obtain ⟨x, rfl⟩ := G.combineD_surjective w
  rw [coordinates_combineD]

/-- The inverse map from the differentials to the semifree module. -/
noncomputable def ofDifferentials : differentials A ⟶ G.differentialsModule.toDGModule where
  toLinearMap :=
    { toFun := fun w => G.coordinates w
      map_add' := map_add G.coordinates
      map_smul' := fun a w => G.combineD_injective <| by
        show G.combineD (G.coordinates (a • w)) = G.combineD (a • G.coordinates w)
        rw [combineD_coordinates, map_smul, combineD_coordinates] }
  map_mem hw j := G.coordinates_mem hw j
  map_d w := G.combineD_injective <| by
    show G.combineD (G.coordinates _) =
      G.toDifferentials.toLinearMap (G.differentialsModule.toDGModule.d (G.coordinates w))
    rw [combineD_coordinates]
    exact ((G.toDifferentials.map_d _).trans
      (congrArg (differentials A).d (G.combineD_coordinates w))).symm

theorem ofDifferentials_toDifferentials :
    G.toDifferentials ≫ G.ofDifferentials = 𝟙 _ :=
  DGModule.hom_ext G.coordinates_combineD

theorem toDifferentials_ofDifferentials :
    G.ofDifferentials ≫ G.toDifferentials = 𝟙 _ :=
  DGModule.hom_ext G.combineD_coordinates

end DerivedGeometry.FreeGenerators
