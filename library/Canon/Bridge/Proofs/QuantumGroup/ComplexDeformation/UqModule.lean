import Canon.Bridge.Proofs.QuantumGroup.QNumber
import Canon.Lemmas.QuantumGroup.HighestWeight.RootLattice
import Canon.Lemmas.QuantumGroup.HighestWeight.Integrable
import Canon.Lemmas.QuantumGroup.HighestWeight.WeightSpaces
import Canon.Lemmas.QuantumGroup.WeightModule
import Canon.Other.Proofs.Lemmas.QuantumGroup.Family.Deformation
import Canon.QuantumGroup.RMatrixBraiding

/-!
# Modules of the quantum group as weight representations

Let `q` be no root of unity. A finite-dimensional module of the quantum group of the root lattice
of a Cartan datum, which is the sum of its weight spaces at integral weights, is on the standard
space of its dimension a weight representation of the weight lattice of the same datum, indexed
through a bijection.

## Main definitions

* `Bridge.ComplexDeformation.IsDatumMatch`: two data with the same matrix and symmetrisers.
* `Bridge.ComplexDeformation.ofUqModule`: the weight representation of a module.
-/

noncomputable section

namespace Bridge.ComplexDeformation

open QuantumGroup

/-- The datum `D` has the matrix and the symmetrisers of `C`, indexed through `e`. -/
structure IsDatumMatch {I ι : Type*} (D : Canon.CartanDatum I) (C : CartanDatum ι) (e : I ≃ ι) :
    Prop where
  /-- The matrices agree. -/
  cartan : ∀ i j, D.a i j = C.cartan (e i) (e j)
  /-- The symmetrisers agree. -/
  d_eq : ∀ i, D.d i = C.d (e i)

/-- A weight in the coordinates of `I`, in the coordinates of `ι`. -/
def reindexWeight {I ι : Type*} (e : I ≃ ι) : (I → ℤ) ≃+ (ι → ℤ) where
  toFun μ := μ ∘ e.symm
  invFun x := x ∘ e
  left_inv μ := by ext i; simp
  right_inv x := by ext i; simp
  map_add' _ _ := rfl

/-- The coordinates of a reindexed weight. -/
@[simp]
theorem reindexWeight_apply {I ι : Type*} (e : I ≃ ι) (μ : I → ℤ) (i : ι) :
    reindexWeight e μ i = μ (e.symm i) :=
  rfl

section

variable {I ι : Type*} {D : Canon.CartanDatum I} {C : CartanDatum ι} {e : I ≃ ι}

/-- The simple roots correspond. -/
theorem IsDatumMatch.reindexWeight_root (h : IsDatumMatch D C e) (i : I) :
    reindexWeight e (D.weightLattice.root i) = C.simpleRoot (e i) := by
  ext j
  simp [Canon.CartanDatum.weightLattice, CartanDatum.simpleRoot, h.cartan]

variable {k : Type*} [Field k] {q : kˣ}

/-- Where `q` is no root of unity, `q ^ d - q ^ (-d)` is not zero. -/
theorem pow_d_sub_inv_ne_zero (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) (i : ι) :
    ((q ^ C.d i : kˣ) : k) - (((q ^ C.d i)⁻¹ : kˣ) : k) ≠ 0 := fun h => by
  refine hq (C.d i + C.d i) (by have := C.d_pos i; omega) ?_
  rw [pow_add, ← eq_inv_iff_mul_eq_one]
  exact Units.ext (sub_eq_zero.1 h)

end

variable {I : Type} {ι : Type*} {D : Canon.CartanDatum I} {C : CartanDatum ι} {e : I ≃ ι}
  {k : Type} [Field k] {q : kˣ} (M : Type*) [AddCommGroup M] [Module k M]
  [Module (Uq k q (RootDatum.rootLattice C)) M]
  [IsScalarTower k (Uq k q (RootDatum.rootLattice C)) M] [FiniteDimensional k M]

/-- The coordinates of a finite-dimensional module in a basis. -/
def coordEquiv : M ≃ₗ[k] (Fin (Module.finrank k M) → k) :=
  (Module.finBasis k M).equivFun

/-- The action of the quantum group on the coordinates of a module. -/
def coordAction :
    Uq k q (RootDatum.rootLattice C) →ₐ[k] Module.End k (Fin (Module.finrank k M) → k) :=
  ((coordEquiv M).conjAlgEquiv k).toAlgHom.comp
    (IsRMatrixBraiding.action k q (RootDatum.rootLattice C) M)

/-- The action on coordinates is the action of the module. -/
theorem coordAction_coordEquiv (u : Uq k q (RootDatum.rootLattice C)) (m : M) :
    coordAction M u (coordEquiv M m) = coordEquiv (k := k) M (u • m) := by
  simp [coordAction, IsRMatrixBraiding.action]

/-- The quantum Serre element of operators of a module. -/
theorem quantumSerre_coordAction (h : IsDatumMatch D C e)
    (X : ι → Uq k q (RootDatum.rootLattice C)) (i j : I)
    (hX : qSerre k (q ^ C.d (e i)) (C.serreExp (e i) (e j)) (X (e i)) (X (e j)) = 0) :
    D.quantumSerre q (fun l => coordAction M (X (e l))) i j = 0 := by
  rw [← map_zero (coordAction (C := C) (q := q) M), ← hX, ← D.map_quantumSerre]
  congr 1
  simp [Canon.CartanDatum.quantumSerre, qSerre, h.cartan, h.d_eq, CartanDatum.serreExp,
    otherQBinom_eq]

variable (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
  (hM : ⨆ x : ι → ℤ, weightSpace q (RootDatum.rootLattice C) M (C.weight x) = ⊤)

/-- A finite-dimensional module of type 1 of the quantum group as a weight representation. -/
def ofUqModule (h : IsDatumMatch D C e) : Canon.WeightRepresentation D.weightLattice q where
  space := Fin (Module.finrank k M) → k
  weightSpace μ := (weightSpace q (RootDatum.rootLattice C) M
    (C.weight (reindexWeight e μ))).map (coordEquiv (k := k) M).toLinearMap
  weightSpace_indep := by
    have := ((iSupIndep_weightSpace (R := RootDatum.rootLattice C) (V := M) hq).comp
      (f := fun μ : I → ℤ => C.weight (reindexWeight e μ))
      (C.weight_injective.comp (reindexWeight e).injective))
    exact (LinearMap.iSupIndep_map _ (coordEquiv (k := k) M).injective this)
  iSup_weightSpace := by
    rw [← Submodule.map_iSup,
      (reindexWeight e).surjective.iSup_comp (g := fun x => weightSpace q (RootDatum.rootLattice C)
        M (C.weight x)), hM, Submodule.map_top, LinearEquiv.range]
  E i := coordAction M (Uq.E k q (RootDatum.rootLattice C) (e i))
  F i := coordAction M (Uq.F k q (RootDatum.rootLattice C) (e i))
  E_mem i μ v hv := by
    obtain ⟨m, hm, rfl⟩ := hv
    refine ⟨_, ?_, (coordAction_coordEquiv M _ m).symm⟩
    rw [map_add, h.reindexWeight_root, CartanDatum.weight_add, ← LatticeDatum.rootLattice_pairing]
    exact E_smul_mem_weightSpace hm _
  F_mem i μ v hv := by
    obtain ⟨m, hm, rfl⟩ := hv
    refine ⟨_, ?_, (coordAction_coordEquiv M _ m).symm⟩
    rw [map_sub, h.reindexWeight_root, CartanDatum.weight_sub, ← LatticeDatum.rootLattice_pairing]
    exact F_smul_mem_weightSpace hm _
  E_F_self i μ v hv := by
    obtain ⟨m, hm, rfl⟩ := hv
    rw [LinearEquiv.coe_coe, coordAction_coordEquiv, coordAction_coordEquiv,
      coordAction_coordEquiv, coordAction_coordEquiv, ← map_sub, ← map_smul, ← mul_smul,
      ← mul_smul, ← sub_smul, Uq.E_mul_F_sub, smul_assoc, sub_smul, hm, hm, map_neg,
      LatticeDatum.weight_rootLattice_root, ← sub_smul, smul_smul]
    congr 2
    rw [h.d_eq, otherQInt_eq, inv_mul_eq_iff_eq_mul₀ (pow_d_sub_inv_ne_zero hq (e i)),
      sub_inv_mul_qInt, ← zpow_natCast, ← zpow_mul, ← zpow_mul, mul_neg]
    simp [Canon.CartanDatum.weightLattice]
  E_F_ne i j hij := by
    rw [← map_mul, ← map_mul, Uq.E_mul_F_comm fun hh => hij (e.injective hh)]
  serre_E i j hij := quantumSerre_coordAction M h _ i j (Uq.qSerre_E fun hh => hij (e.injective hh))
  serre_F i j hij := quantumSerre_coordAction M h _ i j (Uq.qSerre_F fun hh => hij (e.injective hh))

variable (h : IsDatumMatch D C e)

/-- The operator `E i` on the coordinates. -/
theorem ofUqModule_E_apply (i : I) (m : M) :
    (ofUqModule M hq hM h).E i (coordEquiv (k := k) M m) =
      coordEquiv (k := k) M (Uq.E k q (RootDatum.rootLattice C) (e i) • m) :=
  coordAction_coordEquiv M _ m

/-- The operator `F i` on the coordinates. -/
theorem ofUqModule_F_apply (i : I) (m : M) :
    (ofUqModule M hq hM h).F i (coordEquiv (k := k) M m) =
      coordEquiv (k := k) M (Uq.F k q (RootDatum.rootLattice C) (e i) • m) :=
  coordAction_coordEquiv M _ m

/-- The weight vectors are those of the module. -/
theorem mem_ofUqModule_weightSpace {μ : I → ℤ} {m : M} :
    coordEquiv (k := k) M m ∈ (ofUqModule M hq hM h).weightSpace μ ↔
      m ∈ weightSpace q (RootDatum.rootLattice C) M (C.weight (reindexWeight e μ)) :=
  (Submodule.mem_map_equiv (e := coordEquiv (k := k) M) _).trans
    (by rw [LinearEquiv.symm_apply_apply])

/-- The singular vectors are the weight vectors killed by every `E i`. -/
theorem mem_singular_ofUqModule {μ : I → ℤ} {m : M} :
    coordEquiv (k := k) M m ∈ Canon.WeightRepresentation.singular (ofUqModule M hq hM h) μ ↔
      m ∈ weightSpace q (RootDatum.rootLattice C) M (C.weight (reindexWeight e μ)) ∧
        ∀ i, Uq.E k q (RootDatum.rootLattice C) i • m = 0 := by
  refine Canon.WeightRepresentation.mem_singular.trans
    (and_congr (mem_ofUqModule_weightSpace M hq hM h) (e.forall_congr fun {i} => ?_))
  exact (iff_of_eq (congrArg (· = 0) (ofUqModule_E_apply M hq hM h i m))).trans
    (LinearEquiv.map_eq_zero_iff _)

/-- A monomial in the `F i` on the coordinates. -/
theorem monomialF_ofUqModule (a : List I) (m : M) :
    (ofUqModule M hq hM h).monomialF a (coordEquiv (k := k) M m) =
      coordEquiv (k := k) M (((a.map e).map (Uq.F k q (RootDatum.rootLattice C))).prod • m) := by
  rw [← coordAction_coordEquiv M, map_list_prod, List.map_map, List.map_map]
  rfl

/-- A module generated by a weight vector killed by every `E i` is spanned by the monomials on
it. -/
theorem span_monomialF_ofUqModule {wt : (ι →₀ ℤ) →+ ℤ} {m : M}
    (hm : m ∈ weightSpace q (RootDatum.rootLattice C) M wt)
    (hE : ∀ i, Uq.E k q (RootDatum.rootLattice C) i • m = 0)
    (hgen : Submodule.span (Uq k q (RootDatum.rootLattice C)) {m} = ⊤) :
    Submodule.span k (Set.range fun a =>
      (ofUqModule M hq hM h).monomialF a (coordEquiv (k := k) M m)) = ⊤ := by
  refine eq_top_iff.2 fun z _ => ?_
  obtain ⟨y, rfl⟩ := (coordEquiv (k := k) M).surjective z
  refine (Submodule.span_le.2 ?_ : Submodule.span k (Set.range fun w : List ι =>
    (w.map (Uq.F k q (RootDatum.rootLattice C))).prod • m) ≤
      (Submodule.span k (Set.range fun a => (ofUqModule M hq hM h).monomialF a
        (coordEquiv (k := k) M m))).comap (coordEquiv (k := k) M).toLinearMap)
    ((Uq.span_prod_F_eq_top hm hE hgen).ge Submodule.mem_top)
  rintro _ ⟨w, rfl⟩
  exact Submodule.subset_span ⟨w.map e.symm,
    (monomialF_ofUqModule M hq hM h _ m).trans
      (by simp; rfl)⟩

end Bridge.ComplexDeformation

end
