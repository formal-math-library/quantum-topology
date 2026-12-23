import Canon.Lemmas.Comodule.GradedEquivalence
import Canon.Lemmas.DerivedGeometry.ClassifyingStack.ComplexBridge
import Canon.Lemmas.DerivedGeometry.ClassifyingStack.ComplexBridge.MatrixRepresentative
import Canon.Lemmas.DerivedGeometry.ClassifyingStack.Tensor.Universal
import Mathlib.RingTheory.Bialgebra.MonoidAlgebra

/-!
# Complexes that are one weight in degree zero

A complex of comodules over `k[X]` is a *weight line* of weight `χ` if it is the line of the
character `χ` in degree zero.  Tensor products add the weights, and weight lines are the only
complexes with zero differential, nothing in negative degrees and a tensor product that is a line
in degree zero.

## Main definitions and results

* `DerivedGeometry.ComoduleComplex.IsWeightLine M χ`: the property;
* `DerivedGeometry.ComoduleComplex.IsWeightLine.tensor`: tensor products add weights;
* `DerivedGeometry.ComoduleComplex.IsWeightLine.nonempty_point_iso`: the weight determines the
  complex;
* `DerivedGeometry.ComoduleComplex.exists_isWeightLine_factor`: factors of lines in degree zero.
-/

universe u

open CategoryTheory DerivedGeometry.Koszul
open scoped TensorProduct

noncomputable section

namespace DerivedGeometry.ComoduleComplex

variable {k : Type u} [Field k]

section General

variable {H : Type u} [CommRing H] [Bialgebra k H] {p : ℕ}

/-- A tensor product of complexes with zero differential has zero differential. -/
theorem diff_tensor_eq_zero {M : Fin p → ComoduleComplex k H} {S : Finset (Fin p)}
    (h : ∀ a ∈ S, (M a).diff = 0) : (tensor M S).diff = 0 := by
  refine tensor_hom_ext M S fun d v => ?_
  rw [diff_evalAt]
  refine Finset.sum_eq_zero fun a _ => ?_
  have h0 : lowerMap M S d a a (v a) = 0 := by
    refine Subtype.ext ?_
    classical
    change Comod.Hom.toLinearMap (if a = a then (M a.1).d else 𝟙 (M a.1).toComod) (v a).1 = 0
    rw [if_pos rfl]
    exact LinearMap.congr_fun (h a.1 a.2) (v a).1
  erw [_root_.MultilinearMap.map_coord_zero _ a h0]
  exact smul_zero _

end General

variable {X : Type} [AddCommMonoid X]

/-- The complex is the line of the character `χ` in degree zero. -/
def IsWeightLine (M : ComoduleComplex k (AddMonoidAlgebra k X)) (χ : X) : Prop :=
  M.diff = 0 ∧ ∃ v ∈ M.deg 0, v ≠ 0 ∧ Submodule.span k {v} = ⊤ ∧
    M.toComod.coact v = v ⊗ₜ[k] AddMonoidAlgebra.single χ (1 : k)

variable {M N : ComoduleComplex k (AddMonoidAlgebra k X)} {χ : X}

/-- A weight line lies in degree zero. -/
theorem IsWeightLine.deg_zero_eq_top (h : M.IsWeightLine χ) : M.deg 0 = ⊤ := by
  obtain ⟨-, v, hv, -, hs, -⟩ := h
  exact top_unique (hs.symm.le.trans ((Submodule.span_singleton_le_iff_mem _ _).2 hv))

/-- A weight line has nothing outside degree zero. -/
theorem IsWeightLine.deg_eq_bot (h : M.IsWeightLine χ) {n : ℤ} (hn : n ≠ 0) : M.deg n = ⊥ :=
  disjoint_top.1 (h.deg_zero_eq_top ▸ M.isInternal.submodule_iSupIndep.pairwiseDisjoint hn)

/-- A weight line is one-dimensional. -/
theorem IsWeightLine.finrank_eq_one (h : M.IsWeightLine χ) :
    Module.finrank k M.toComod.carrier = 1 := by
  obtain ⟨-, v, -, hv, hs, -⟩ := h
  rw [← finrank_top, ← hs, finrank_span_singleton hv]

/-- The character `χ` placed in degree zero. -/
theorem exists_isWeightLine (χ : X) :
    ∃ M : ComoduleComplex k (AddMonoidAlgebra k X), M.IsWeightLine χ := by
  have hd : IsMatrixData (k := k) (fun _ : Fin 1 => (0 : ℤ))
      (fun _ _ => AddMonoidAlgebra.single χ (1 : k)) 0 :=
    { comatrix := ⟨fun i j => by simp, fun i j => by simp [Subsingleton.elim i j]⟩
      coeff_degree := fun _ _ _ => rfl
      diff_degree := fun i j h => (h rfl).elim
      diff_sq := Matrix.zero_mul _
      diff_comm := fun l j => by simp }
  refine ⟨ofMatrixData hd, ?_, Pi.single 0 1, single_mem_familyDegree _ 0,
    fun h => one_ne_zero (α := k)
    ((Pi.single_eq_same (M := fun _ => k) (0 : Fin 1) 1).symm.trans
      (congrFun (show (Pi.single 0 1 : Fin 1 → k) = 0 from h) 0)), ?_, ?_⟩
  · exact map_zero Matrix.toLin'
  · refine eq_top_iff.2 fun x _ => Submodule.mem_span_singleton.2 
      ⟨(show Fin 1 → k from x) 0, funext fun i => ?_⟩
    obtain rfl := Subsingleton.elim i (0 : Fin 1)
    exact (congrArg ((show Fin 1 → k from x) 0 * ·) (Pi.single_eq_same 0 1)).trans (mul_one _)
  · exact (FDComod.matrixCoact_single _ _).trans (Fin.sum_univ_one _)

/-- Weight lines of one weight are isomorphic. -/
theorem IsWeightLine.nonempty_point_iso (hM : M.IsWeightLine χ) (hN : N.IsWeightLine χ) :
    Nonempty (ComoduleTuple.point M ≅ ComoduleTuple.point N) := by
  have h₀ := hM.deg_zero_eq_top
  have h₀' := hN.deg_zero_eq_top
  obtain ⟨hdM, v, -, hv, hsv, hcv⟩ := id hM
  obtain ⟨hdN, w, -, hw, hsw, hcw⟩ := id hN
  let φ : M.toComod.carrier ≃ₗ[k] N.toComod.carrier :=
    (LinearEquiv.ofTop _ hsv).symm.trans ((LinearEquiv.toSpanNonzeroSingleton k _ v hv).symm.trans
      ((LinearEquiv.toSpanNonzeroSingleton k _ w hw).trans (LinearEquiv.ofTop _ hsw)))
  have hφ : φ v = w := by
    have h1 : LinearEquiv.toSpanNonzeroSingleton k _ v hv 1 = (LinearEquiv.ofTop _ hsv).symm v :=
      (LinearEquiv.toSpanNonzeroSingleton_one k _ v hv).trans (Subtype.ext rfl)
    simp only [φ, LinearEquiv.trans_apply]
    rw [← h1, LinearEquiv.symm_apply_apply, LinearEquiv.toSpanNonzeroSingleton_one]
    rfl
  refine ⟨(ComoduleTuple.toCochainFunctor k _).preimageIso (toCochainIsoOfEquiv φ (fun n => ?_)
    (fun x => ?_) fun x => ?_)⟩
  · by_cases hn : n = 0
    · subst hn
      rw [h₀, h₀', Submodule.map_top]
      exact LinearMap.range_eq_top.2 φ.surjective
    · rw [hM.deg_eq_bot hn, hN.deg_eq_bot hn, Submodule.map_bot]
  · obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 (hsv.ge (Submodule.mem_top (x := x)))
    simp only [map_smul, hφ, hcv, hcw, LinearMap.rTensor_tmul, LinearEquiv.coe_coe]
  · rw [hdM, hdN]
    exact map_zero φ

/-- Tensor products of weight lines add the weights. -/
theorem IsWeightLine.tensor {p : ℕ} {M : Fin p → ComoduleComplex k (AddMonoidAlgebra k X)}
    {S : Finset (Fin p)} {χ : Fin p → X} (h : ∀ a ∈ S, (M a).IsWeightLine (χ a)) :
    (ComoduleComplex.tensor M S).IsWeightLine (∑ a ∈ S, χ a) := by
  choose v hv hv0 hvs hvc using fun a : {a // a ∈ S} => (h a.1 a.2).2
  let v₀ : ∀ a : {a // a ∈ S}, (M a.1).deg ((0 : {a // a ∈ S} → ℤ) a) := fun a => ⟨v a, hv a⟩
  let w := evalAt (tensorMap M S) 0 v₀
  have hspan : Submodule.span k {w} = ⊤ := by
    refine eq_top_iff.2 ((tensorBasis M S).span_eq.symm.le.trans (Submodule.span_le.2 ?_))
    rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe, tensorBasis_apply]
    have hi : (fun a : {a // a ∈ S} => (i a).1) = 0 := funext fun a => by
      by_contra hne
      exact ((M a.1).basisIn _).ne_zero (i a).2 (Subtype.ext ((Submodule.mem_bot k).1
        (((h a.1 a.2).deg_eq_bot hne).le ((M a.1).basisIn _ (i a).2).2)))
    suffices ∀ d, d = 0 → ∀ x : ∀ a : {a // a ∈ S}, (M a.1).deg (d a),
        evalAt (tensorMap M S) d x ∈ Submodule.span k {w} from this _ hi _
    rintro _ rfl x
    choose c hc using fun a => Submodule.mem_span_singleton.1
      ((hvs a).ge (Submodule.mem_top (x := (x a).1)))
    obtain rfl : x = fun a => c a • v₀ a := funext fun a => Subtype.ext (hc a).symm
    rw [_root_.MultilinearMap.map_smul_univ]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self w)
  refine ⟨diff_tensor_eq_zero fun a ha => (h a ha).1, w, ?_, ?_, hspan, ?_⟩
  · have := toFun_fillTuple_mem (tensorMap M S) 0 v₀
    rwa [Finset.sum_congr rfl fun a _ => Pi.zero_apply a, Finset.sum_const_zero] at this
  · intro hw
    have hne : ∀ a : {a // a ∈ S}, Nonempty (Σ n, (M a.1).IndexIn n) := fun a => by
      have : Nontrivial (M a.1).toComod.carrier := ⟨v a, 0, hv0 a⟩
      exact (M a.1).adaptedBasis.index_nonempty
    obtain ⟨i⟩ : Nonempty (TensorIndex M S) := Classical.nonempty_pi.2 hne
    refine (tensorBasis M S).ne_zero i ((Submodule.mem_bot k).1 ?_)
    rw [← Submodule.span_zero_singleton k, ← hw, hspan]
    exact Submodule.mem_top
  · rw [(isEquivariant_iff _).1 (isEquivariant_tensorMap M S)]
    have hp : (fun a : {a // a ∈ S} => ((M a.1).piece 0).coact (v₀ a)) =
        fun a => v₀ a ⊗ₜ[k] AddMonoidAlgebra.single (χ a.1) (1 : k) := funext fun a => by
      refine (M a.1).injective_rTensor_subtype _ ?_
      rw [rTensor_subtype_piece_coact, hvc a]
      rfl
    erw [hp, evalTensor_tmul]
    refine congrArg (w ⊗ₜ[k] ·) ?_
    rw [Finset.prod_coe_sort S fun a => AddMonoidAlgebra.single (χ a) (1 : k),
      AddMonoidAlgebra.prod_single, Finset.prod_const_one]

/-- The factors of a line in degree zero are weight lines, when their differentials vanish and
they have nothing in negative degrees. -/
theorem exists_isWeightLine_factor {p : ℕ} {M : Fin p → ComoduleComplex k (AddMonoidAlgebra k X)}
    {S : Finset (Fin p)} (hd : ∀ a ∈ S, (M a).diff = 0)
    (hneg : ∀ a ∈ S, ∀ n : ℤ, n < 0 → (M a).deg n = ⊥)
    (hT : ∀ n : ℤ, n ≠ 0 → (ComoduleComplex.tensor M S).deg n = ⊥)
    (hrk : Module.finrank k (ComoduleComplex.tensor M S).toComod.carrier = 1) {a : Fin p}
    (ha : a ∈ S) : ∃ χ, (M a).IsWeightLine χ := by
  classical
  have hcard : Nat.card (TensorIndex M S) = 1 :=
    (Module.finrank_eq_nat_card_basis (tensorBasis M S)).symm.trans hrk
  obtain ⟨hsub, ⟨i⟩⟩ := Nat.card_eq_one_iff_unique.1 hcard
  have hsum : ∑ b : {b // b ∈ S}, (i b).1 = 0 := by
    by_contra hne
    refine (tensorBasis M S).ne_zero i ((Submodule.mem_bot k).1 ((hT _ hne).le ?_))
    rw [tensorBasis_apply]
    exact toFun_fillTuple_mem (tensorMap M S) _ _
  have hnn : ∀ b : {b // b ∈ S}, 0 ≤ (i b).1 := fun b => by
    by_contra hlt
    exact ((M b.1).basisIn _).ne_zero (i b).2 (Subtype.ext ((Submodule.mem_bot k).1
      ((hneg b.1 b.2 _ (not_le.1 hlt)).le ((M b.1).basisIn _ (i b).2).2)))
  have h0 : (i ⟨a, ha⟩).1 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun b _ => hnn b).1 hsum _ (Finset.mem_univ _)
  have hone : ∀ j : Σ n, (M a).IndexIn n, j = i ⟨a, ha⟩ := fun j => by
    have := congrFun (hsub.elim (Function.update i ⟨a, ha⟩ j) i) ⟨a, ha⟩
    rwa [Function.update_self] at this
  let v := (M a).adaptedBasis (i ⟨a, ha⟩)
  have hspan : Submodule.span k {v} = ⊤ :=
    eq_top_iff.2 ((M a).adaptedBasis.span_eq.symm.le.trans (Submodule.span_mono
      (Set.range_subset_iff.2 fun j => congrArg (M a).adaptedBasis (hone j))))
  have hv : v ≠ 0 := (M a).adaptedBasis.ne_zero _
  obtain ⟨χ, hχ⟩ : ∃ χ, Comod.weightProj (M a).toComod χ v ≠ 0 := by
    by_contra hall
    push Not at hall
    refine hv ?_
    rw [← Comod.sum_weightFamily (M a).toComod v,
      show Comod.weightFamily (M a).toComod v = 0 from Finsupp.ext hall, map_zero]
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1
    (hspan.ge (Submodule.mem_top (x := Comod.weightProj (M a).toComod χ v)))
  have hmem := Comod.weightProj_mem (M a).toComod χ v
  rw [← hc] at hmem hχ
  refine ⟨χ, hd a ha, v, h0 ▸ (M a).adaptedBasis_mem _, hv, hspan, ?_⟩
  exact (Comod.mem_weightPart _).1
    ((Submodule.smul_mem_iff _ (fun h => hχ (by rw [h, zero_smul]))).1 hmem)

end DerivedGeometry.ComoduleComplex

end
