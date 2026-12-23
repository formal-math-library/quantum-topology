/-
Opers on the trivial torsor of a split reductive group.
-/
import Canon.Lemmas.ComplementaryLemmas.BorelExtension
import Canon.Lemmas.ComplementaryLemmas.RootFiltration
import Canon.Lemmas.ComplementaryLemmas.TrivialTorsor.Connection
import Canon.Lemmas.MainEquivalence.Centre.GluingMatrix
import Canon.Lemmas.SatakeTheory.Parabolic.Levi

/-!
# Opers on the trivial torsor

Let `G = Spec H` be a connected reductive group with a root decomposition over a field `k` of
characteristic zero, `b` a base of its roots and `B` the Borel subgroup of `b`.  The trivial
`G`-torsor over `Spec A` has a trivial reduction to `B`, and the part of degree `-1` of its
symmetries is the sum of the trivial line bundles of the negatives of the simple roots.  An
`ℏ`-connection `ℏ d + s` on the trivial torsor is an oper for this reduction exactly when `s` takes
values in the sum of `A ⊗ Lie B` and the lines of the negatives of the simple roots, and its
coefficient at each of these lines is an isomorphism.

## Main definitions

* `ComplementaryLemmas.SplitOper.coefficient`: the coefficient at the negative of a simple root.
* `ComplementaryLemmas.SplitOper.operStructure`: the trivial torsor with its trivial reduction.

## Main results

* `ComplementaryLemmas.SplitOper.bijective_component_iff`: the components of a family of symmetries.
* `ComplementaryLemmas.SplitOper.exists_hOper_iff`: the opers with this reduction.
* `ComplementaryLemmas.SplitOper.exists_hOper_iff_isUnit`: the same in a coordinate.
-/

noncomputable section

open TensorProduct HopfAlgebra RootPairing Bialgebra.Quotient

universe u v w

namespace ComplementaryLemmas.SplitOper

section Generator

variable {A V : Type*} [CommRing A] [AddCommGroup V] [Module A V] {M K : Submodule A V} {v : V}
  (hv : v ∈ M) (h₁ : ∀ a : A, a • v ∈ K → a = 0) (h₂ : ∀ x ∈ M, ∃ a : A, a • v - x ∈ K)

/-- A quotient of submodules with a free generator. -/
def generatorEquiv : A ≃ₗ[A] M ⧸ K.submoduleOf M :=
  LinearEquiv.ofBijective ((K.submoduleOf M).mkQ ∘ₗ LinearMap.toSpanSingleton A M ⟨v, hv⟩)
    ⟨(injective_iff_map_eq_zero _).2 fun a ha ↦
      h₁ a ((Submodule.Quotient.mk_eq_zero (K.submoduleOf M)).1 ha), fun x ↦ by
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      obtain ⟨a, ha⟩ := h₂ x x.2
      exact ⟨a, (Submodule.Quotient.eq _).2 ha⟩⟩

theorem bijective_generatorEquiv_iff {Z : Type*} (f : Z → A) :
    Function.Bijective (fun z ↦ generatorEquiv hv h₁ h₂ (f z)) ↔ Function.Bijective f :=
  (generatorEquiv hv h₁ h₂).bijective.of_comp_iff' f

end Generator

open Coefficients RootFiltration TrivialTorsor

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]

variable (k H) in
theorem faithfullyFlat : Module.FaithfullyFlat k H := by
  have : Nontrivial H := nontrivial_of_ne (1 : H) 0 fun h ↦ one_ne_zero <|
    (Bialgebra.counit_one (R := k) (A := H)).symm.trans ((congrArg _ h).trans (map_zero _))
  infer_instance

attribute [local instance] faithfullyFlat

variable [CharZero k] {X : Type u} [AddCommGroup X] [Module.Free ℤ X] {ι : Type v} [Finite ι]
  {Y : Type u} [AddCommGroup Y] {φ : H →ₐc[k] AddMonoidAlgebra k X} {R : RootDatum ι X Y}
  (F : RootDecomposition φ R) (b : R.Base) {A : Type w} [CommRing A] [Algebra k A]

section Coefficient

variable (A) in
/-- The coefficient of the negative of a root in an element of `A ⊗ 𝔤`. -/
def coefficient (i : ι) : A ⊗[k] PointDerivation k H →ₗ[A] A :=
  LinearMap.liftBaseChange A (Algebra.linearMap k A ∘ₗ coord F (R.reflectionPerm i i))

theorem coefficient_tmul (i : ι) (a : A) (ξ : PointDerivation k H) :
    coefficient F A i (a ⊗ₜ ξ) = a * algebraMap k A (coord F (R.reflectionPerm i i) ξ) := rfl

open Classical in
theorem coefficient_tmul_rootVec (i j : ι) (a : A) :
    coefficient F A i (a ⊗ₜ[k] F.rootVec (R.reflectionPerm j j)) = if i = j then a else 0 := by
  rw [coefficient_tmul]
  split_ifs with h
  · rw [h, coord_rootVec_self, map_one, mul_one]
  · rw [coord_rootVec_of_ne F fun h' ↦ h ?_, map_zero, mul_zero]
    have h1 := congrArg R.root h'
    rw [root_reflectionPerm, root_reflectionPerm, reflection_apply_self, reflection_apply_self,
      neg_inj] at h1
    exact (R.root.injective h1).symm

theorem repr_coefficient (i : ι) (x : A ⊗[k] PointDerivation k H)
    (j : Module.Free.ChooseBasisIndex k A) :
    (Module.Free.chooseBasis k A).repr (coefficient F A i x) j =
      coord F (R.reflectionPerm i i) (component j x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, Finsupp.add_apply, hx, hy]
  | tmul a ξ =>
    rw [coefficient_tmul, component_tmul, map_smul, mul_comm, ← Algebra.smul_def, map_smul,
      Finsupp.smul_apply, smul_eq_mul, smul_eq_mul, mul_comm]

theorem coefficient_eq_zero_iff {i : ι} {x : A ⊗[k] PointDerivation k H} :
    coefficient F A i x = 0 ↔ ∀ j, coord F (R.reflectionPerm i i) (component j x) = 0 := by
  rw [← (Module.Free.chooseBasis k A).repr.map_eq_zero_iff, Finsupp.ext_iff]
  exact forall_congr' fun j ↦ by rw [repr_coefficient, Finsupp.zero_apply]

theorem mem_lowerWithout_baseChange_iff {i : ι} {x : A ⊗[k] PointDerivation k H} :
    x ∈ (lowerWithout F b i).baseChange A ↔
      x ∈ (lower F b).baseChange A ∧ coefficient F A i x = 0 := by
  rw [mem_baseChange_iff, mem_baseChange_iff, coefficient_eq_zero_iff, ← forall_and]
  exact forall_congr' fun j ↦ mem_lowerWithout_iff F b

theorem mem_borelSubalgebra_baseChange_iff {x : A ⊗[k] PointDerivation k H} :
    x ∈ (F.borelSubalgebra b).toSubmodule.baseChange A ↔
      x ∈ (lower F b).baseChange A ∧ ∀ i ∈ b.support, coefficient F A i x = 0 := by
  simp only [mem_baseChange_iff, coefficient_eq_zero_iff, LieSubalgebra.mem_toSubmodule,
    mem_borelSubalgebra_iff F b]
  exact ⟨fun h ↦ ⟨fun j ↦ (h j).1, fun i hi j ↦ (h j).2 i hi⟩,
    fun h j ↦ ⟨h.1 j, fun i hi ↦ h.2 i hi j⟩⟩

omit [CharZero k] [Module.Free ℤ X] [Finite ι] in
theorem tmul_rootVec_mem {i : ι} (hi : i ∈ b.support) (a : A) :
    a ⊗ₜ[k] F.rootVec (R.reflectionPerm i i) ∈ (lower F b).baseChange A :=
  Submodule.tmul_mem_baseChange_of_mem _
    (Submodule.mem_sup_right (F.rootVec_mem_rootSpan (reflectionPerm_mem_lowerRoots b hi)))

end Coefficient

instance : (F.borelIdeal b).IsHopfIdeal k := isHopfIdeal_generatedIdeal _

theorem mkBialgHom_surjective :
    Function.Surjective (mkBialgHom (R := k) (F.borelIdeal b)) := Ideal.Quotient.mk_surjective

variable (A) in
/-- The ideal of the reduction of the trivial torsor to the Borel subgroup of a base. -/
def reductionIdeal : Ideal (A ⊗[k] H) :=
  RingHom.ker (reduction A (mkBialgHom (R := k) (F.borelIdeal b)) (mkBialgHom_surjective F b)).q

variable [Algebra.FiniteType k H]

/-- The Lie algebra of the Borel subgroup of a base. -/
theorem subgroupLie_eq :
    subgroupLie (mkBialgHom (R := k) (F.borelIdeal b)) = (F.borelSubalgebra b).toSubmodule := by
  ext ξ
  refine Iff.trans ⟨?_, fun h ↦ ?_⟩ (F.mem_borelSubalgebra_iff_forall_borelIdeal b).symm
  · rintro ⟨η, rfl⟩
    exact SatakeTheory.Parabolic.map_mkBialgHom_mem _ η
  · obtain ⟨η, rfl⟩ := SatakeTheory.Parabolic.exists_map_mkBialgHom_eq (F.borelIdeal b) h
    exact ⟨η, rfl⟩

theorem field_mem_reductionModule {x : A ⊗[k] PointDerivation k H} {d : Derivation k A A} :
    field (x, d) ∈ reductionModule (torsor k A H) (reductionIdeal F b A) ↔
      x ∈ (F.borelSubalgebra b).toSubmodule.baseChange A := by
  rw [reductionIdeal, field_mem_reductionModule_iff, subgroupLie_eq]

theorem mem_borelModule {D : Derivation k (A ⊗[k] H) (A ⊗[k] H)} :
    D ∈ borelModule (torsor k A H) (reductionIdeal F b A) ↔
      ∃ x ∈ (F.borelSubalgebra b).toSubmodule.baseChange A, field (x, 0) = D := by
  rw [reductionIdeal, mem_borelModule_iff, subgroupLie_eq]

/-- The symmetries of degree at least `-1`. -/
theorem field_mem_minusOneModule {x : A ⊗[k] PointDerivation k H} {d : Derivation k A A} :
    field (x, d) ∈ minusOneModule (torsor k A H) (reductionIdeal F b A) ↔
      x ∈ (lower F b).baseChange A := by
  rw [reductionIdeal, field_mem_minusOneModule_iff, subgroupLie_eq]
  constructor
  · intro h
    refine mem_baseChange_iff.2 fun j ↦ mem_lower_of_lie F b fun i hi ↦ ?_
    rw [← component_lie]
    refine mem_baseChange_iff.1 ?_ j
    have hi' : F.rootVec i ∈ F.borelSubalgebra b := (F.rootVec_mem_borelSubalgebra_iff b).2
      (show 0 < b.height i by rw [b.height_one_of_mem_support hi]; exact one_pos)
    have ht := F.torusLie_mem_borelSubalgebra b (corootMap k R i)
    have h2 : ⁅(1 : A) ⊗ₜ[k] ((2⁻¹ : k) • torusLie φ (corootMap k R i)),
        (1 : A) ⊗ₜ[k] F.rootVec i⁆ = (1 : A) ⊗ₜ[k] F.rootVec i := by
      rw [LieAlgebra.ExtendScalars.bracket_tmul, smul_lie, F.lie_corootMap_self, smul_smul,
        inv_mul_cancel₀ two_ne_zero, one_smul, mul_one]
    rw [← h2]
    exact h _ (Submodule.tmul_mem_baseChange_of_mem _ (Submodule.smul_mem _ _ ht)) _
      (Submodule.tmul_mem_baseChange_of_mem _ hi')
  · intro hx y hy z hz
    exact lie_mem_baseChange (fun x hx y hy ↦ lie_mem_borelSubalgebra F b hx hy) hx
      (lie_mem_baseChange (fun x hx y hy ↦ F.lie_mem_heightSpan_one b hx hy) hy hz)

theorem exists_field_eq_of_mem_minusOneModule {D : Derivation k (A ⊗[k] H) (A ⊗[k] H)}
    (hD : D ∈ minusOneModule (torsor k A H) (reductionIdeal F b A)) :
    ∃ x ∈ (lower F b).baseChange A, ∃ d, field (x, d) = D := by
  obtain ⟨x, d, rfl⟩ := exists_field_eq hD.1
  exact ⟨x, (field_mem_minusOneModule F b).1 hD, d, rfl⟩

variable (A) in
/-- The kernel of the projection to the line of the negative of a simple root. -/
def rootKernel (i : ι) : Submodule A (Derivation k (A ⊗[k] H) (A ⊗[k] H)) :=
  (((lowerWithout F b i).baseChange A).prod ⊤).map field

omit [CharZero k] [Module.Free ℤ X] [Finite ι] in
theorem field_mem_rootKernel {i : ι} {x : A ⊗[k] PointDerivation k H} {d : Derivation k A A} :
    field (x, d) ∈ rootKernel F b A i ↔ x ∈ (lowerWithout F b i).baseChange A := by
  constructor
  · rintro ⟨v, hv, h⟩
    obtain rfl := field_injective h
    exact hv.1
  · exact fun h ↦ ⟨(x, d), ⟨h, trivial⟩, rfl⟩

/-- The line of the negative of a simple root. -/
def lineEquiv {i : ι} (hi : i ∈ b.support) :=
  generatorEquiv (K := rootKernel F b A i)
    (v := field ((1 : A) ⊗ₜ F.rootVec (R.reflectionPerm i i), 0))
    ((field_mem_minusOneModule F b).2 (tmul_rootVec_mem F b hi 1)) (fun a ha ↦ by
      rw [← map_smul, Prod.smul_mk, field_mem_rootKernel, mem_lowerWithout_baseChange_iff, map_smul,
        coefficient_tmul_rootVec, if_pos rfl] at ha
      exact (mul_one a).symm.trans ha.2) fun D hD ↦ by
      obtain ⟨x, hx, d, rfl⟩ := exists_field_eq_of_mem_minusOneModule F b hD
      refine ⟨coefficient F A i x, ?_⟩
      rw [← map_smul, ← map_sub, Prod.smul_mk, Prod.mk_sub_mk, field_mem_rootKernel,
        mem_lowerWithout_baseChange_iff]
      refine ⟨sub_mem (Submodule.smul_mem _ _ (tmul_rootVec_mem F b hi 1)) hx, ?_⟩
      rw [map_sub, map_smul, coefficient_tmul_rootVec, if_pos rfl, smul_eq_mul, mul_one, sub_self]

variable [Module.Finite ℤ X] [hconn : ConnectedSpace (PrimeSpectrum H)] (h : IsReductive k H)
  {κ : Type*} (e : κ ≃ b.support)

variable (A) in
/-- **The trivial torsor** of a group with a root decomposition, with its trivial reduction to the
Borel subgroup of a base. -/
def operStructure : OperStructure (torsor k A H) (F.borelIdeal b) κ where
  isReductive := h
  connected := hconn
  isBorel := have := F.isReduced; BorelExtension.isBorel F b
  ideal := reductionIdeal F b A
  isReduction := ⟨A ⊗[k] (H ⧸ F.borelIdeal b), H ⧸ F.borelIdeal b, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance,
    reduction A _ (mkBialgHom_surjective F b), rfl, Ideal.mk_ker⟩
  rootKernel i := rootKernel F b A (e i)
  rootKernel_le i := by
    rintro _ ⟨v, hv, rfl⟩
    exact (field_mem_minusOneModule F b).2 ((mem_lowerWithout_baseChange_iff F b).1 hv.1).1
  lie_mem i := by
    intro D hD D' hD'
    obtain ⟨y, hy, rfl⟩ := (mem_borelModule F b).1 hD
    obtain ⟨⟨x, d⟩, hx, rfl⟩ := hD'
    have h0 : Lie.Derivation.ofDerivation (PointDerivation k H) (0 : Derivation k A A) = 0 :=
      map_zero _
    rw [lie_field, field_mem_rootKernel, h0, LieDerivation.zero_apply, add_zero]
    exact sub_mem
      (lie_mem_baseChange (fun y hy x hx ↦ lie_mem_lowerWithout F b (e i).2 hy hx) hy hx.1)
      ((mem_lowerWithout_baseChange_iff F b).2
        (((mem_borelSubalgebra_baseChange_iff F b).1 (ofDerivation_mem_baseChange d hy)).imp_right
          fun h ↦ h _ (e i).2))
  invertible i := .congr (lineEquiv F b (e i).2)
  mem_iff := by
    intro D hD
    obtain ⟨x, hx, d, rfl⟩ := exists_field_eq_of_mem_minusOneModule F b hD
    simp only [field_mem_reductionModule, field_mem_rootKernel, mem_lowerWithout_baseChange_iff,
      mem_borelSubalgebra_baseChange_iff, hx, true_and]
    refine ⟨fun h i ↦ h _ (e i).2, fun h i hi ↦ ?_⟩
    have := h (e.symm ⟨i, hi⟩)
    rwa [e.apply_symm_apply] at this
  exists_sub_mem x := by
    have := Fintype.ofEquiv _ e.symm
    choose y hy d hd using fun i ↦ exists_field_eq_of_mem_minusOneModule F b (x i).2
    refine ⟨field (∑ i, coefficient F A (e i) (y i) ⊗ₜ F.rootVec (R.reflectionPerm (e i) (e i)), 0),
      (field_mem_minusOneModule F b).2 (sum_mem fun i _ ↦ tmul_rootVec_mem F b (e i).2 _),
      fun i ↦ ?_⟩
    rw [← hd, ← map_sub, Prod.mk_sub_mk, field_mem_rootKernel, mem_lowerWithout_baseChange_iff]
    refine ⟨sub_mem (sum_mem fun i _ ↦ tmul_rootVec_mem F b (e i).2 _) (hy i), ?_⟩
    rw [map_sub, map_sum, Finset.sum_eq_single i (fun j _ hj ↦ ?_) (by simp),
      coefficient_tmul_rootVec, if_pos rfl, sub_self]
    rw [coefficient_tmul_rootVec, if_neg fun h ↦ hj (e.injective (Subtype.ext h.symm))]

theorem component_field (i : κ) {x : A ⊗[k] PointDerivation k H} {d : Derivation k A A}
    (hx : field (x, d) ∈ (operStructure F b A h e).minusOne) :
    (operStructure F b A h e).component i ⟨field (x, d), hx⟩ =
      lineEquiv F b (e i).2 (coefficient F A (e i) x) := by
  refine (Submodule.Quotient.eq _).2 ?_
  have hx' := (field_mem_minusOneModule F b).1 hx
  change field (x, d) - coefficient F A (e i) x • field _ ∈ rootKernel F b A (e i)
  rw [← map_smul, ← map_sub, Prod.smul_mk, Prod.mk_sub_mk, field_mem_rootKernel,
    mem_lowerWithout_baseChange_iff]
  refine ⟨sub_mem hx' (Submodule.smul_mem _ _ (tmul_rootVec_mem F b (e i).2 1)), ?_⟩
  rw [map_sub, map_smul, coefficient_tmul_rootVec, if_pos rfl, smul_eq_mul, mul_one, sub_self]

/-- The components of a family of symmetries at the negative of a simple root. -/
theorem bijective_component_iff (i : κ) {Z : Type*} {s : Z → A ⊗[k] PointDerivation k H}
    {d : Z → Derivation k A A} (hs : ∀ z, field (s z, d z) ∈ (operStructure F b A h e).minusOne) :
    Function.Bijective (fun z ↦ (operStructure F b A h e).component i ⟨field (s z, d z), hs z⟩) ↔
      Function.Bijective fun z ↦ coefficient F A (e i) (s z) := by
  rw [funext fun z ↦ component_field F b h e i (hs z)]
  exact bijective_generatorEquiv_iff (V := Derivation k (A ⊗[k] H) (A ⊗[k] H)) _ _ _ _

/-- **The opers on the trivial torsor** with the trivial reduction. -/
theorem exists_hOper_iff [Module.Invertible A (Derivation k A A)] (ℏ : k)
    (s : Derivation k A A →ₗ[A] A ⊗[k] PointDerivation k H) :
    (∃ O : HOper (torsor k A H) (F.borelIdeal b) κ ℏ,
      O.toHConnection = connection ℏ s ∧ O.bBundle = operStructure F b A h e) ↔
    (∀ ξ, s ξ ∈ (lower F b).baseChange A) ∧
      ∀ i, Function.Bijective fun ξ ↦ coefficient F A (e i) (s ξ) := by
  constructor
  · rintro ⟨⟨c, B, h₁, h₂⟩, rfl, rfl⟩
    exact ⟨fun ξ ↦ (field_mem_minusOneModule F b).1 (h₁ ξ), fun i ↦
      (bijective_component_iff F b h e i h₁).1 (h₂ i)⟩
  · rintro ⟨h₁, h₂⟩
    exact ⟨⟨connection ℏ s, operStructure F b A h e,
      fun ξ ↦ (field_mem_minusOneModule F b).2 (h₁ ξ),
      fun i ↦ (bijective_component_iff F b h e i _).2 (h₂ i)⟩, rfl, rfl⟩

/-- **Opers in a coordinate**: the connection `ℏ d + (∑ ψ_i f_i + v) dt`, with `v` in the Lie
algebra of the Borel subgroup, is an oper exactly when all `ψ_i` are units. -/
theorem exists_hOper_iff_isUnit [Fintype κ] [Module.Invertible A (Derivation k A A)] (ℏ : k)
    {d : Derivation k A A} (hd : Function.Bijective fun a : A ↦ a • d) (ψ : κ → A)
    {v : A ⊗[k] PointDerivation k H} (hv : v ∈ (F.borelSubalgebra b).toSubmodule.baseChange A) :
    (∃ O : HOper (torsor k A H) (F.borelIdeal b) κ ℏ, O.toHConnection = connection ℏ
      (formOf hd (∑ i, ψ i ⊗ₜ F.rootVec (R.reflectionPerm (e i) (e i)) + v)) ∧
        O.bBundle = operStructure F b A h e) ↔ ∀ i, IsUnit (ψ i) := by
  rw [exists_hOper_iff]
  obtain ⟨hv, hv'⟩ := (mem_borelSubalgebra_baseChange_iff F b).1 hv
  rw [and_iff_right fun ξ ↦ ?_]
  · refine forall_congr' fun i ↦
      (bijective_iff_isUnit hd (coefficient F A (e i) ∘ₗ formOf hd _)).trans ?_
    rw [LinearMap.comp_apply, formOf_apply, map_add, hv' _ (e i).2, add_zero, map_sum,
      Finset.sum_eq_single i (fun j _ hj ↦ ?_) (by simp), coefficient_tmul_rootVec, if_pos rfl]
    rw [coefficient_tmul_rootVec, if_neg fun h ↦ hj (e.injective (Subtype.ext h.symm))]
  · exact Submodule.smul_mem _ _ (add_mem (sum_mem fun i _ ↦ tmul_rootVec_mem F b (e i).2 _) hv)

end ComplementaryLemmas.SplitOper
