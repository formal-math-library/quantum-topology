import Canon.AlgebraicGeometry.TateModule.Determinant
import Canon.AlgebraicGeometry.Stack.BunG.LevelStructure
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.Matrix.Mul
import Mathlib.RingTheory.LaurentSeries

open CategoryTheory TensorProduct DirectSum Topology Filter AlgebraicGeometry WithZero LaurentSeries

universe u v

section TateModule
variable {R : Type u} [CommRing R]

/-- A direct sum over the empty index is zero. -/
instance DirectSum.subsingleton_of_pEmpty (Q : PEmpty.{u + 1} → ModuleCat.{u} R) :
    Subsingleton (⨁ j, Q j) :=
  ⟨fun _ _ => DFinsupp.ext fun j => j.elim⟩

/-- The dual of a zero module is zero. -/
theorem Module.Dual.subsingleton_of_subsingleton {X : Type u} [AddCommGroup X] [Module R X]
    [Subsingleton X] : Subsingleton (Module.Dual R X) :=
  ⟨fun f g => LinearMap.ext fun x => by rw [Subsingleton.elim x 0, map_zero, map_zero]⟩

/-- A ring with the discrete topology is a Tate module over itself (`P = R`, `Q = 0`). -/
theorem Module.IsTateModule.self_of_discreteTopology [TopologicalSpace R] [DiscreteTopology R] :
    Module.IsTateModule R R := by
  let Q : PEmpty.{u + 1} → ModuleCat.{u} R := fun j => j.elim
  have := Module.Dual.subsingleton_of_subsingleton (R := R) (X := ⨁ j, Q j)
  let _ : Unique (Module.Dual R (⨁ j, Q j)) := uniqueOfSubsingleton 0
  let e : R ≃ₗ[R] (⨁ _ : PUnit.{u + 1}, (ModuleCat.of R R : Type u)) ×
      Module.Dual R (⨁ j, Q j) :=
    (DirectSum.lid R R PUnit.{u + 1}).symm ≪≫ₗ LinearEquiv.prodUnique.symm
  refine ⟨inferInstance, PUnit, PEmpty, fun _ => ModuleCat.of R R, Q,
    fun _ => ⟨inferInstanceAs (Module.Finite R R), inferInstanceAs (Module.Projective R R)⟩,
    fun j => j.elim, e, ⟨fun t => ⟨fun ht => ⟨⊥, Submodule.fg_bot, fun x hx => ?_⟩,
      fun ⟨N, _, hN⟩ => ?_⟩⟩⟩
  · have hx0 : e x = 0 := Prod.ext hx.1 (Subsingleton.elim _ _)
    rw [e.map_eq_zero_iff.1 hx0]
    exact mem_of_mem_nhds ht
  · rw [nhds_discrete, Filter.mem_pure]
    exact hN (by simp)

/-- The zero module is a Tate module (`P = Q = 0`). -/
theorem Module.IsTateModule.punit (R : Type u) [CommRing R] :
    Module.IsTateModule R PUnit.{u + 1} := by
  have : DiscreteTopology PUnit.{u + 1} := Subsingleton.discreteTopology
  let P : PEmpty.{u + 1} → ModuleCat.{u} R := fun j => j.elim
  have := Module.Dual.subsingleton_of_subsingleton (R := R) (X := ⨁ j, P j)
  refine ⟨inferInstance, PEmpty, PEmpty, P, P, fun j => j.elim, fun j => j.elim,
    LinearEquiv.ofSubsingleton _ _, ⟨fun t => ⟨fun ht => ⟨⊥, Submodule.fg_bot, fun x _ => ?_⟩,
      fun ⟨N, _, hN⟩ => ?_⟩⟩⟩
  · rw [Subsingleton.elim x 0]
    exact mem_of_mem_nhds ht
  · rw [nhds_discrete, Filter.mem_pure]
    exact hN (by simp)

/-- A Tate module is separated: a nonzero vector avoids some neighbourhood of `0`. -/
theorem Module.IsTateModule.exists_nhds_zero_notMem {M : Type v} [AddCommGroup M] [Module R M]
    [TopologicalSpace M] (h : Module.IsTateModule R M) {x : M} (hx : x ≠ 0) :
    ∃ s ∈ 𝓝 (0 : M), x ∉ s := by
  obtain ⟨-, ι, κ, P, Q, -, -, e, hb⟩ := h
  by_cases h1 : (e x).1 = 0
  · obtain ⟨q, hq⟩ : ∃ q, (e x).2 q ≠ 0 := by
      by_contra! H
      exact hx (e.map_eq_zero_iff.1 (Prod.ext h1
        (LinearMap.ext fun q => (H q).trans (LinearMap.zero_apply q).symm)))
    exact ⟨_, hb.mem_of_mem (Submodule.fg_span_singleton q),
      fun hmem => hq (hmem.2 q (Submodule.mem_span_singleton_self q))⟩
  · exact ⟨_, hb.mem_of_mem Submodule.fg_bot, fun hmem => h1 hmem.1⟩

end TateModule

section Family
variable (k : Type u) [Field k] [TopologicalSpace k] [DiscreteTopology k]

/-- `0` is a lattice of the discrete line `k`. -/
theorem Submodule.bot_isTateLattice_of_discreteTopology : (⊥ : Submodule k k).IsTateLattice :=
  ⟨isOpen_discrete _, fun _ _ => ⟨∅, bot_le⟩⟩

/-- The discrete line `k` is a lattice of itself. -/
theorem Submodule.top_isTateLattice_of_discreteTopology : (⊤ : Submodule k k).IsTateLattice :=
  ⟨isOpen_discrete _, fun _ _ => ⟨{1}, fun x _ => Submodule.mem_sup_right (by
    rw [Finset.coe_singleton]; exact Submodule.mem_span_singleton.2 ⟨x, mul_one x⟩)⟩⟩

/-- In the discrete line `k`, `0 ⊗̂ k = 0`: an element of `k ⊗̂ k` vanishing modulo the lattice `0`
is zero. -/
theorem TensorProduct.completedTate.latticeTensor_bot_of_discreteTopology :
    TensorProduct.completedTate.latticeTensor k
        ⟨⊥, Submodule.bot_isTateLattice_of_discreteTopology k⟩ =
      (⊥ : Submodule k (TensorProduct.completedTate k k k)) := by
  refine eq_bot_iff.2 fun x hx => ?_
  have hc : ∀ L L' : {L : Submodule k k // L.IsTateLattice}, ∀ h : L.1 ≤ L'.1,
      (Submodule.factor h).baseChange k (x.1 L) = x.1 L' := x.2
  have hx' : x.1 ⟨⊥, Submodule.bot_isTateLattice_of_discreteTopology k⟩ = 0 :=
    LinearMap.mem_ker.1 hx
  rw [Submodule.mem_bot]
  refine Subtype.ext (funext fun L => ?_)
  rw [← hc ⟨⊥, Submodule.bot_isTateLattice_of_discreteTopology k⟩ L bot_le, hx', map_zero]
  rfl

/-- In the discrete line `k`, all of `k ⊗̂ k` (`= k ⊗̂ k` for the bounded lattice `k`) is a
`k`-family of lattices. -/
theorem Submodule.top_isTateLatticeFamily_of_discreteTopology :
    (⊤ : Submodule k (TensorProduct.completedTate k k k)).IsTateLatticeFamily := by
  refine ⟨⟨⟨⊥, Submodule.bot_isTateLattice_of_discreteTopology k⟩, le_top⟩,
    ⟨⟨⊤, Submodule.top_isTateLattice_of_discreteTopology k⟩, fun x _ => ?_⟩,
    ⟨⊥, isCompl_top_bot, .of_equiv' (Submodule.botEquivPUnit.symm : PUnit.{u + 1} ≃ₗ[k] _)⟩⟩
  show x.1 ⟨⊤, Submodule.top_isTateLattice_of_discreteTopology k⟩ = 0
  induction x.1 ⟨⊤, Submodule.top_isTateLattice_of_discreteTopology k⟩ using
    TensorProduct.induction_on with
  | zero => rfl
  | tmul r q =>
    obtain ⟨q, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    rw [(Submodule.Quotient.mk_eq_zero _).2 Submodule.mem_top, TensorProduct.tmul_zero]
  | add a b ha hb => rw [ha, hb, add_zero]

end Family

section LaurentFamily
variable (k : Type u) [Field k]

/-- The lattice `X^D k[[X]]` of Laurent series with no coefficient below degree `D`. -/
def LaurentSeries.truncLattice (D : ℤ) : Submodule k k⸨X⸩ where
  carrier := {f | ∀ n < D, f.coeff n = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' := fun hf hg n hn => by simp [hf n hn, hg n hn]
  smul_mem' := fun c f hf n hn => by simp [hf n hn]

/-- Membership in `X^D k[[X]]` is `v(f) ≤ exp (-D)`. -/
theorem LaurentSeries.mem_truncLattice_iff {D : ℤ} {f : k⸨X⸩} :
    f ∈ LaurentSeries.truncLattice k D ↔ Valued.v f ≤ exp (-D) :=
  (LaurentSeries.valuation_le_iff_coeff_lt_eq_zero k).symm

/-- The `X^D k[[X]]` form a basis of neighbourhoods of `0` in `k((X))`. -/
theorem LaurentSeries.hasBasis_truncLattice :
    (𝓝 (0 : k⸨X⸩)).HasBasis (fun _ : ℤ => True)
      (fun D => (LaurentSeries.truncLattice k D : Set k⸨X⸩)) := by
  refine (Valued.hasBasis_nhds_zero k⸨X⸩ ℤᵐ⁰).to_hasBasis (fun γ _ => ?_) (fun D _ => ?_)
  · have hγ : MonoidWithZeroHom.ValueGroup₀.embedding γ.1 ≠ 0 :=
      (map_ne_zero_iff _ MonoidWithZeroHom.ValueGroup₀.embedding_injective).2 γ.ne_zero
    refine ⟨-log (MonoidWithZeroHom.ValueGroup₀.embedding γ.1) + 1, trivial, fun f hf => ?_⟩
    rw [SetLike.mem_coe, LaurentSeries.mem_truncLattice_iff] at hf
    show Valued.v.restrict f < γ.1
    rw [Valuation.restrict_lt_iff_lt_embedding, ← exp_log hγ]
    refine hf.trans_lt (exp_lt_exp.2 ?_)
    omega
  · let y : k⸨X⸩ := HahnSeries.single D 1
    have hy : Valued.v y = exp (-D) := LaurentSeries.valuation_single_zpow k D
    have hy0 : Valued.v.restrict y ≠ 0 := by
      rw [← map_ne_zero_iff _ MonoidWithZeroHom.ValueGroup₀.embedding_injective,
        Valuation.embedding_restrict, hy]
      exact exp_ne_zero
    refine ⟨Units.mk0 _ hy0, trivial, fun f (hf : Valued.v.restrict f < Valued.v.restrict y) => ?_⟩
    rw [Valuation.restrict_lt_iff, hy] at hf
    exact (LaurentSeries.mem_truncLattice_iff k).2 hf.le

open Classical in
/-- `X^D k[[X]] ⊆ X^E k[[X]] + span {X^n | D ≤ n < E}`. -/
theorem LaurentSeries.truncLattice_le_sup_span (D E : ℤ) :
    LaurentSeries.truncLattice k D ≤ LaurentSeries.truncLattice k E ⊔ Submodule.span k
      ((Finset.Ico D E).image fun n => (HahnSeries.single n 1 : k⸨X⸩) : Set k⸨X⸩) := by
  intro f hf
  let g : k⸨X⸩ := ∑ n ∈ Finset.Ico D E, f.coeff n • HahnSeries.single n 1
  have hg : g ∈ Submodule.span k
      ((Finset.Ico D E).image fun n => (HahnSeries.single n 1 : k⸨X⸩) : Set k⸨X⸩) :=
    Submodule.sum_mem _ fun n hn => Submodule.smul_mem _ _
      (Submodule.subset_span (by simp only [Finset.coe_image]; exact ⟨n, hn, rfl⟩))
  have hgc : ∀ m, g.coeff m = if m ∈ Finset.Ico D E then f.coeff m else 0 := by
    intro m
    simp only [g, HahnSeries.coeff_sum, HahnSeries.coeff_smul, HahnSeries.coeff_single,
      smul_eq_mul, mul_ite, mul_one, mul_zero]
    split_ifs with hm
    · rw [Finset.sum_ite_eq]; simp [hm]
    · rw [Finset.sum_ite_eq]; simp [hm]
  refine Submodule.mem_sup.2 ⟨f - g, fun n hn => ?_, g, hg, sub_add_cancel f g⟩
  rw [HahnSeries.coeff_sub, hgc]
  split_ifs with hm
  · exact sub_self _
  · rw [Finset.mem_Ico] at hm
    rw [hf n (by omega), sub_zero]

/-- `X^D k[[X]]` is a lattice of `k((X))`: open and bounded. -/
theorem LaurentSeries.truncLattice_isTateLattice (D : ℤ) :
    (LaurentSeries.truncLattice k D).IsTateLattice := by
  refine ⟨(LaurentSeries.truncLattice k D).toAddSubgroup.isOpen_of_mem_nhds
    ((LaurentSeries.hasBasis_truncLattice k).mem_of_mem trivial), fun U hU => ?_⟩
  obtain ⟨E, -, hE⟩ := (LaurentSeries.hasBasis_truncLattice k).mem_iff.1 (hU.mem_nhds U.zero_mem)
  exact ⟨_, (LaurentSeries.truncLattice_le_sup_span k D E).trans
    (sup_le_sup_right (fun x hx => hE hx) _)⟩

/-- In the Tate space `k((X))`, `0 ⊆ k((X)) ⊗̂ k` is not a `k`-family of lattices: it is not
open, since every lattice `L ⊇ X^D k[[X]]` carries the nonzero family `1 ⊗ X^D ∈ L ⊗̂ k`. -/
theorem Submodule.not_isTateLatticeFamily_bot_laurentSeries :
    ¬ (⊥ : Submodule k (TensorProduct.completedTate k k⸨X⸩ k)).IsTateLatticeFamily := by
  rintro ⟨⟨L, hL⟩, -, -⟩
  obtain ⟨D, -, hD⟩ := (LaurentSeries.hasBasis_truncLattice k).mem_iff.1
    (L.2.1.mem_nhds L.1.zero_mem)
  let v : k⸨X⸩ := HahnSeries.single D 1
  have hv : v ∈ L.1 := hD fun n hn => by simp [v, hn.ne]
  let M : {L : Submodule k k⸨X⸩ // L.IsTateLattice} :=
    ⟨LaurentSeries.truncLattice k (D + 1), LaurentSeries.truncLattice_isTateLattice k (D + 1)⟩
  let x : TensorProduct.completedTate k k⸨X⸩ k :=
    ⟨fun N => (1 : k) ⊗ₜ[k] Submodule.Quotient.mk v, fun N N' h => by
      rw [LinearMap.baseChange_tmul]; rfl⟩
  have hx : x ∈ TensorProduct.completedTate.latticeTensor k L := by
    show (1 : k) ⊗ₜ[k] (Submodule.Quotient.mk v : k⸨X⸩ ⧸ L.1) = 0
    rw [(Submodule.Quotient.mk_eq_zero _).2 hv, TensorProduct.tmul_zero]
  have h0 : (1 : k) ⊗ₜ[k] (Submodule.Quotient.mk v : k⸨X⸩ ⧸ M.1) = 0 :=
    congrFun (congrArg Subtype.val ((Submodule.mem_bot k).1 (hL hx))) M
  have h1 := congrArg (TensorProduct.lid k _) h0
  rw [TensorProduct.lid_tmul, one_smul, map_zero, Submodule.Quotient.mk_eq_zero] at h1
  have h2 : v.coeff D = 0 := h1 D (by omega)
  simp [v] at h2

/-- A lattice `L` of `k((X))` misses some `X^n`: it lies in `X^D k[[X]]` for some `D`
(bounded: `L ⊆ k[[X]] + span S`, `S` finite), which misses `X^{D-1}`. -/
theorem LaurentSeries.exists_single_notMem_of_isTateLattice {L : Submodule k k⸨X⸩}
    (hL : L.IsTateLattice) : ∃ n : ℤ, (HahnSeries.single n 1 : k⸨X⸩) ∉ L := by
  obtain ⟨S, hS⟩ := hL.2 _ (LaurentSeries.truncLattice_isTateLattice k 0).1
  let D : ℤ := -((S.sup fun s => (-s.order).toNat : ℕ) : ℤ)
  have hD : L ≤ LaurentSeries.truncLattice k D := by
    refine hS.trans (sup_le (fun f hf n hn => hf n (by omega)) (Submodule.span_le.2 ?_))
    intro s hs n hn
    have h1 : (-s.order).toNat ≤ S.sup fun s => (-s.order).toNat := Finset.le_sup (f := fun s :
      k⸨X⸩ => (-s.order).toNat) hs
    exact HahnSeries.coeff_eq_zero_of_lt_order (by omega)
  refine ⟨D - 1, fun hv => ?_⟩
  have h2 := hD hv (D - 1) (by omega)
  simp at h2

/-- In the Tate space `k((X))`, all of `k((X)) ⊗̂ k` is not a `k`-family of lattices: it is open
but not bounded, since for every lattice `L` some `X^n ∉ L`, and the constant family `1 ⊗ X^n`
lies in `⊤` but not in `L ⊗̂ k`. -/
theorem Submodule.not_isTateLatticeFamily_top_laurentSeries :
    ¬ (⊤ : Submodule k (TensorProduct.completedTate k k⸨X⸩ k)).IsTateLatticeFamily := by
  rintro ⟨-, ⟨L, hL⟩, -⟩
  obtain ⟨n, hn⟩ := LaurentSeries.exists_single_notMem_of_isTateLattice k L.2
  let v : k⸨X⸩ := HahnSeries.single n 1
  let x : TensorProduct.completedTate k k⸨X⸩ k :=
    ⟨fun N => (1 : k) ⊗ₜ[k] Submodule.Quotient.mk v, fun N N' h => by
      rw [LinearMap.baseChange_tmul]; rfl⟩
  have h0 : (1 : k) ⊗ₜ[k] (Submodule.Quotient.mk v : k⸨X⸩ ⧸ L.1) = 0 :=
    LinearMap.mem_ker.1 (hL (Submodule.mem_top (x := x)))
  have h1 := congrArg (TensorProduct.lid k _) h0
  rw [TensorProduct.lid_tmul, one_smul, map_zero, Submodule.Quotient.mk_eq_zero] at h1
  exact hn h1

end LaurentFamily

section Family
variable (k : Type u) [Field k] [TopologicalSpace k] [DiscreteTopology k]

end Family

section Bundle

/-- The fibres of a Tate vector bundle are separated (through the embedding `i` of a fibre into a
Tate module). -/
theorem AlgebraicGeometry.TateVectorBundle.exists_nhds_zero_notMem
    {Y : AffineScheme.{u}ᵒᵖ ⥤ Type u} (E : TateVectorBundle Y) (R : CommRingCat.{u}) (y)
    {x : E.fiber R y} (hx : x ≠ 0) : ∃ s ∈ 𝓝 (0 : E.fiber R y), x ∉ s := by
  obtain ⟨N, _, _, _, i, p, hN, hi, -, hpi⟩ := E.isTate R y
  have hix : i x ≠ 0 := fun h => hx (by
    rw [← LinearMap.id_apply (R := R) x, ← hpi, LinearMap.comp_apply, h, map_zero])
  obtain ⟨s, hs, hxs⟩ := hN.exists_nhds_zero_notMem hix
  exact ⟨i ⁻¹' s, hi.continuousAt.preimage_mem_nhds (by rwa [map_zero]), hxs⟩

/-- Every prestack carries the zero Tate vector bundle. -/
theorem AlgebraicGeometry.TateVectorBundle.nonempty (Y : AffineScheme.{u}ᵒᵖ ⥤ Type u) :
    Nonempty (TateVectorBundle Y) :=
  have : DiscreteTopology PUnit.{u + 1} := Subsingleton.discreteTopology
  ⟨{ fiber := fun _ _ => PUnit
     isTate := fun R _ => ⟨PUnit, inferInstance, inferInstance, inferInstance, LinearMap.id,
       LinearMap.id, Module.IsTateModule.punit R, continuous_id, continuous_id, rfl⟩
     pull := fun _ _ => 0
     continuous_pull := fun _ _ => continuous_of_discreteTopology
     pull_smul := fun _ _ _ _ => Subsingleton.elim _ _
     pull_id := fun _ _ _ => heq_of_eq (Subsingleton.elim _ _)
     pull_comp := fun _ _ _ _ => heq_of_eq (Subsingleton.elim _ _)
     isCompletedBaseChange := fun _ _ _ _ _ χ _ _ => ⟨0, ⟨isOpen_discrete _, fun m => by
        rw [LinearMap.zero_apply, Subsingleton.elim m 0, map_zero]⟩,
        fun χ' _ => LinearMap.ext fun m => by rw [Subsingleton.elim m 0, map_zero, map_zero]⟩ }⟩

/-- Uniqueness in the completed base change: an `R'`-linear map with open kernel on `F_{f^*y}`
that kills the image of `pull f y` is zero. -/
theorem AlgebraicGeometry.TateVectorBundle.eq_zero_of_pull {Y : AffineScheme.{u}ᵒᵖ ⥤ Type u}
    (E : TateVectorBundle Y) {R R' : CommRingCat.{u}} (f : R ⟶ R') (y) {T : Type u}
    [AddCommGroup T] [Module R' T]
    (χ' : E.fiber R' ((AffineScheme.Spec.rightOp ⋙ Y).map f y) →ₗ[R'] T)
    (ho : IsOpen (χ' ⁻¹' {0})) (h : ∀ m, χ' (E.pull f y m) = 0) : χ' = 0 := by
  have hopen : ∀ {X : Type u} [TopologicalSpace X] (s : Set X), s = Set.univ → IsOpen s :=
    fun s hs => hs ▸ isOpen_univ
  obtain ⟨_, -, huniq⟩ := E.isCompletedBaseChange f y T 0
    (hopen _ (Set.eq_univ_of_forall fun _ => rfl)) (fun _ _ => by simp)
  exact (huniq χ' ⟨ho, h⟩).trans
    (huniq 0 ⟨hopen _ (Set.eq_univ_of_forall fun _ => rfl), fun _ => rfl⟩).symm

/-- The unit Tate vector bundle: the discrete fibre `R` at every `R`-point, pulled back
along `f : R → R'` by `f`. -/
def AlgebraicGeometry.TateVectorBundle.unit (Y : AffineScheme.{u}ᵒᵖ ⥤ Type u) :
    TateVectorBundle Y where
  fiber R _ := R
  topologicalSpace _ _ := ⊥
  isTate R _ := by
    let _ : TopologicalSpace R := ⊥
    have : DiscreteTopology R := ⟨rfl⟩
    exact ⟨R, inferInstance, inferInstance, ⊥, LinearMap.id, LinearMap.id,
      Module.IsTateModule.self_of_discreteTopology, continuous_bot, continuous_bot, rfl⟩
  pull f _ := f.hom.toAddMonoidHom
  continuous_pull _ _ := continuous_bot
  pull_smul f _ r m := map_mul f.hom r m
  pull_id _ _ _ := HEq.rfl
  pull_comp _ _ _ _ := HEq.rfl
  isCompletedBaseChange {R R'} f _ T _ _ χ _ hχ := by
    let _ : TopologicalSpace R' := ⊥
    have : DiscreteTopology R' := ⟨rfl⟩
    refine ⟨LinearMap.toSpanSingleton R' T (χ 1), ⟨isOpen_discrete _, fun m => ?_⟩,
      fun χ' hχ' => LinearMap.ext fun r => ?_⟩
    · change f.hom m • χ 1 = χ m
      rw [← hχ, smul_eq_mul, mul_one]
    · change χ' r = r • χ 1
      rw [← hχ'.2 1]
      change χ' r = r • χ' (f.hom 1)
      rw [map_one, ← map_smul, smul_eq_mul, mul_one]

/-- A non-degenerate Tate vector bundle on every prestack: the unit bundle, whose fibre `R` at an
`R`-point is nonzero for every nonzero ring `R`. -/
theorem AlgebraicGeometry.TateVectorBundle.exists_nontrivial_fiber
    (Y : AffineScheme.{u}ᵒᵖ ⥤ Type u) :
    ∃ E : TateVectorBundle Y, ∀ (R : CommRingCat.{u}) y, Nontrivial R → Nontrivial (E.fiber R y) :=
  ⟨TateVectorBundle.unit Y, fun _ _ h => h⟩

/-- The identity of `Tate_Y` is the identity on every fibre. -/
theorem AlgebraicGeometry.TateVectorBundle.id_app {Y : AffineScheme.{u}ᵒᵖ ⥤ Type u}
    (E : TateVectorBundle Y) (R : CommRingCat.{u}) (y) (m : E.fiber R y) :
    TateVectorBundle.Hom.app (𝟙 E) R y m = m :=
  rfl

/-- Composition in `Tate_Y` is composition of fibre maps. -/
theorem AlgebraicGeometry.TateVectorBundle.comp_app {Y : AffineScheme.{u}ᵒᵖ ⥤ Type u}
    {E E' E'' : TateVectorBundle Y} (φ : E ⟶ E') (ψ : E' ⟶ E'') (R : CommRingCat.{u}) (y)
    (m : E.fiber R y) :
    TateVectorBundle.Hom.app (φ ≫ ψ) R y m =
      TateVectorBundle.Hom.app ψ R y (TateVectorBundle.Hom.app φ R y m) :=
  rfl

/-- Multiplication by `n : ℤ` on every fibre of the unit bundle. -/
noncomputable def AlgebraicGeometry.TateVectorBundle.unitZSMul
    (Y : AffineScheme.{u}ᵒᵖ ⥤ Type u) (n : ℤ) :
    TateVectorBundle.unit Y ⟶ TateVectorBundle.unit Y where
  app _ _ := n • LinearMap.id
  continuous_app _ _ := continuous_bot
  app_pull f _ m := (map_zsmul f.hom n m).symm

/-- On the terminal prestack (the point `Spec ℤ`), `app_pull` forces every endomorphism `φ` of
the unit bundle to act on the fibre `R` at every `R`-point as multiplication by the image of the
integer `n = φ_ℤ(1)`. -/
theorem AlgebraicGeometry.TateVectorBundle.unit_hom_app_eq_intCast_mul
    (φ : TateVectorBundle.unit ((Functor.const AffineScheme.{0}ᵒᵖ).obj PUnit.{1}) ⟶
      TateVectorBundle.unit ((Functor.const AffineScheme.{0}ᵒᵖ).obj PUnit.{1}))
    (R : CommRingCat.{0}) (y) (r : R) :
    φ.app R y r = (Int.cast (R := R) (φ.app (CommRingCat.of ℤ) PUnit.unit (1 : ℤ))) * r := by
  have key : ∀ (ψ : (R : Type) →ₗ[R] R) (r : R), ψ r = r * ψ 1 := fun ψ r => by
    rw [← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
  have h := φ.app_pull (CommRingCat.ofHom (Int.castRingHom R)) PUnit.unit (1 : ℤ)
  change φ.app R y ((1 : ℤ) : (R : Type)) =
    (Int.cast (R := R) (φ.app (CommRingCat.of ℤ) PUnit.unit (1 : ℤ))) at h
  rw [Int.cast_one] at h
  exact (key (φ.app R y) r).trans (by erw [h, mul_comm])

/-- On the terminal prestack the endomorphisms of the unit bundle are the integers:
`φ ↦ φ_ℤ(1)`, with inverse `n ↦ n • id`. -/
theorem AlgebraicGeometry.TateVectorBundle.nonempty_unit_end_equiv_int :
    Nonempty ((TateVectorBundle.unit ((Functor.const AffineScheme.{0}ᵒᵖ).obj PUnit.{1}) ⟶
      TateVectorBundle.unit ((Functor.const AffineScheme.{0}ᵒᵖ).obj PUnit.{1})) ≃ ℤ) :=
  ⟨{ toFun := fun φ => id (α := ℤ) (φ.app (CommRingCat.of ℤ) PUnit.unit (1 : ℤ))
     invFun := fun n => TateVectorBundle.unitZSMul _ n
     left_inv := fun φ => TateVectorBundle.Hom.ext (funext fun R => funext fun y =>
       LinearMap.ext fun (r : (R : Type)) => by
         change id (α := ℤ) (φ.app (CommRingCat.of ℤ) PUnit.unit (1 : ℤ)) • r = φ.app R y r
         rw [TateVectorBundle.unit_hom_app_eq_intCast_mul φ R y r, zsmul_eq_mul]; rfl)
     right_inv := fun n => by
       change n • (1 : ℤ) = n
       rw [smul_eq_mul, mul_one] }⟩

/-- A morphism of Tate vector bundles that is neither zero nor the identity: multiplication by
`2` on the unit bundle is injective, and not the identity, on the fibre `R` at every `R`-point of
every prestack when `R` is a domain of characteristic zero. -/
theorem AlgebraicGeometry.TateVectorBundle.exists_unit_hom_injective_ne_id
    (Y : AffineScheme.{u}ᵒᵖ ⥤ Type u) :
    ∃ φ : TateVectorBundle.unit Y ⟶ TateVectorBundle.unit Y, ∀ (R : CommRingCat.{u}) y,
      IsDomain R → CharZero R → Function.Injective (φ.app R y) ∧ φ.app R y ≠ LinearMap.id := by
  refine ⟨TateVectorBundle.unitZSMul Y 2, fun R y _ _ =>
    ⟨fun (r s : (R : Type u)) h => ?_, fun h => ?_⟩⟩
  · change (2 : ℤ) • r = (2 : ℤ) • s at h
    rw [zsmul_eq_mul, zsmul_eq_mul] at h
    exact mul_left_cancel₀ (M₀ := (R : Type u)) (Int.cast_ne_zero.2 two_ne_zero) h
  · have h1 : (2 : ℤ) • (1 : (R : Type u)) = 1 := LinearMap.congr_fun h (1 : (R : Type u))
    rw [two_zsmul, add_eq_right] at h1
    exact one_ne_zero h1

end Bundle

section Determinant
variable {k : Type u} [Field k] {V : Type v} [AddCommGroup V] [Module k V]

/-- For commensurable `L, L'` the relative determinant `d(L', L)` is a line. -/
theorem Submodule.finrank_relDet (L' L : Submodule k V)
    [FiniteDimensional k (L ⧸ L'.comap L.subtype)]
    [FiniteDimensional k (L' ⧸ L.comap L'.subtype)] :
    Module.finrank k (L'.RelDet L) = 1 := by
  unfold Submodule.RelDet
  rw [Module.finrank_tensorProduct, Subspace.dual_finrank_eq, exteriorPower.finrank_eq,
    exteriorPower.finrank_eq, Nat.choose_self, Nat.choose_self]

/-- `d(L', L)` is `det(L/U) ⊗ det(L'/U)^∨` in this order: a
pure tensor `ω ⊗ φ` is nonzero exactly when both factors are. -/
theorem Submodule.tmul_ne_zero_relDet_iff (L' L : Submodule k V)
    (ω : ⋀[k]^(Module.finrank k (L ⧸ L'.comap L.subtype)) (L ⧸ L'.comap L.subtype))
    (φ : Module.Dual k (⋀[k]^(Module.finrank k (L' ⧸ L.comap L'.subtype))
      (L' ⧸ L.comap L'.subtype))) :
    (ω ⊗ₜ φ : L'.RelDet L) ≠ 0 ↔ ω ≠ 0 ∧ φ ≠ 0 := by
  refine ⟨fun h => ⟨fun hω => h (by rw [hω, zero_tmul]), fun hφ => h (by rw [hφ, tmul_zero])⟩,
    fun ⟨hω, hφ⟩ h => ?_⟩
  obtain ⟨f, hf⟩ : ∃ f : Module.Dual k _, f ω ≠ 0 := by
    by_contra! H
    exact hω ((Module.forall_dual_apply_eq_zero_iff k ω).1 H)
  obtain ⟨g, hg⟩ : ∃ g : Module.Dual k _, g φ ≠ 0 := by
    by_contra! H
    exact hφ ((Module.forall_dual_apply_eq_zero_iff k φ).1 H)
  have h' := congrArg (TensorProduct.lift ((LinearMap.mul k k).compl₁₂ f g)) h
  rw [TensorProduct.lift.tmul, map_zero] at h'
  exact mul_ne_zero hf hg h'

/-- For `L' ≤ L`, `d(L', L) ≅ det(L/L')`: `ω ↦ ω ⊗ ε` is bijective for a generator `ε` of
`(⋀^0 (L'/U))^∨ = (⋀^0 0)^∨`. -/
theorem Submodule.exists_bijective_tmul_relDet_of_le {L' L : Submodule k V} (h : L' ≤ L) :
    ∃ ε : Module.Dual k (⋀[k]^(Module.finrank k (L' ⧸ L.comap L'.subtype))
      (L' ⧸ L.comap L'.subtype)),
      Function.Bijective fun ω : ⋀[k]^(Module.finrank k (L ⧸ L'.comap L.subtype))
        (L ⧸ L'.comap L.subtype) => (ω ⊗ₜ ε : L'.RelDet L) := by
  have : Subsingleton (L' ⧸ L.comap L'.subtype) := by
    rw [Submodule.comap_subtype_eq_top.2 h]; infer_instance
  have hB : Module.finrank k (Module.Dual k (⋀[k]^(Module.finrank k (L' ⧸ L.comap L'.subtype))
      (L' ⧸ L.comap L'.subtype))) = Module.finrank k k := by
    rw [Subspace.dual_finrank_eq, exteriorPower.finrank_eq, Nat.choose_self, Module.finrank_self]
  let e := LinearEquiv.ofFinrankEq _ k hB
  refine ⟨e.symm 1, ?_⟩
  convert ((TensorProduct.congr (LinearEquiv.refl k _) e).trans
    (TensorProduct.rid k _)).symm.bijective using 1
  funext ω
  simp

/-- `⋀^{dim A/p} (A/p) ≃ ⋀^{dim A/q} (A/q)` for equal submodules `p = q`. -/
noncomputable def Submodule.topExteriorPowerQuotEquivOfEq {A : Type v} [AddCommGroup A]
    [Module k A] (p q : Submodule k A) (h : p = q) :
    ⋀[k]^(Module.finrank k (A ⧸ p)) (A ⧸ p) ≃ₗ[k] ⋀[k]^(Module.finrank k (A ⧸ q)) (A ⧸ q) := by
  subst h; exact LinearEquiv.refl k _

/-- `(L ∩ L') ∩ L = L' ∩ L` inside `L`. -/
theorem Submodule.comap_subtype_inf_left (L L' : Submodule k V) :
    (L ⊓ L').comap L.subtype = L'.comap L.subtype := by
  ext x; simp

/-- `(L ∩ L') ∩ L' = L ∩ L'` inside `L'`. -/
theorem Submodule.comap_subtype_inf_right (L L' : Submodule k V) :
    (L ⊓ L').comap L'.subtype = L.comap L'.subtype := by
  ext x; simp

/-- `d(L', L)` is the library's `Submodule.relativeDeterminant (L ∩ L') L L'`
(`Canon.AlgebraicGeometry.Stack.BunG.LevelStructure`, node rt-con-tate-line-bundle), i.e.
`Module.detRatio k (L/U) (L'/U)` at `U = L ∩ L'`: the quotients are by equal submodules. -/
noncomputable def Submodule.relDetEquivRelativeDeterminant (L' L : Submodule k V) :
    L'.RelDet L ≃ₗ[k] Submodule.relativeDeterminant (L ⊓ L') L L' inf_le_left inf_le_right :=
  TensorProduct.congr
    (Submodule.topExteriorPowerQuotEquivOfEq _ _ (Submodule.comap_subtype_inf_left L L').symm)
    (Submodule.topExteriorPowerQuotEquivOfEq _ _ (Submodule.comap_subtype_inf_right L L')).dualMap

/-- `TensorProduct.congr` of two identifications of equal quotients is the identity up to
`HEq`. -/
theorem Submodule.congr_topExteriorPowerQuotEquivOfEq_heq {A B : Type v} [AddCommGroup A]
    [Module k A] [AddCommGroup B] [Module k B] (p q : Submodule k A) (p' q' : Submodule k B)
    (h : p = q) (h' : p' = q')
    (x : ⋀[k]^(Module.finrank k (A ⧸ p)) (A ⧸ p) ⊗[k]
      Module.Dual k (⋀[k]^(Module.finrank k (B ⧸ q')) (B ⧸ q'))) :
    TensorProduct.congr (Submodule.topExteriorPowerQuotEquivOfEq p q h)
      (Submodule.topExteriorPowerQuotEquivOfEq p' q' h').dualMap x ≍ x := by
  subst h h'
  refine heq_of_eq ?_
  induction x using TensorProduct.induction_on with
  | zero => exact LinearEquiv.map_zero _
  | tmul a b => rfl
  | add a b ha hb => rw [LinearEquiv.map_add, ha, hb]

/-- The identification `d(L', L) ≃ relativeDeterminant (L ∩ L') L L'` is the identity (up to
`HEq`: the two types agree after rewriting `(L ∩ L') ∩ L = L' ∩ L`), not merely some isomorphism
of lines. -/
theorem Submodule.relDetEquivRelativeDeterminant_heq (L' L : Submodule k V) (x : L'.RelDet L) :
    Submodule.relDetEquivRelativeDeterminant L' L x ≍ x :=
  Submodule.congr_topExteriorPowerQuotEquivOfEq_heq _ _ _ _ _ _ x

/-- For `P' ≤ P`, the fibre `λ_{(P,P')} = det(P/P')` sits in degree `-dim(P/P')`. -/
theorem Submodule.relDetDegree_of_le {P P' : Submodule k V} (h : P' ≤ P) :
    P.relDetDegree P' = -(Module.finrank k (P ⧸ P'.comap P.subtype) : ℤ) := by
  have : Subsingleton (P' ⧸ P.comap P'.subtype) := by
    rw [Submodule.comap_subtype_eq_top.2 h]; infer_instance
  rw [Submodule.relDetDegree, Module.finrank_zero_of_subsingleton (M := P' ⧸ P.comap P'.subtype),
    Nat.cast_zero, zero_sub]

/-- The degree is antisymmetric: `deg λ_{(P,P')} = -deg λ_{(P',P)}`. -/
theorem Submodule.relDetDegree_swap (P P' : Submodule k V) :
    P.relDetDegree P' = -P'.relDetDegree P := by
  rw [Submodule.relDetDegree, Submodule.relDetDegree, neg_sub]

end Determinant

section Grassmannian

/-- Over a field the Plücker fibre `⋀^a B` at a point of `Grass(M, a)` is a line. -/
theorem Module.Grassmannian.finrank_plueckerLine {k : Type u} [Field k] {M : Type v}
    [AddCommGroup M] [Module k M] {a : ℕ} (N : Module.Grassmannian k M a) :
    Module.finrank k N.PlueckerLine = 1 := by
  have h : Module.finrank k (M ⧸ N.toSubmodule) = a := by
    simpa using N.rankAtStalk_eq (Classical.arbitrary _)
  unfold Module.Grassmannian.PlueckerLine
  rw [exteriorPower.finrank_eq, h, Nat.choose_self]

variable {R : Type u} [CommRing R] {M : Type v} [AddCommGroup M] [Module R M] {a : ℕ}

/-- The identity of `M` fixes every point of `Grass(M, a)`. -/
theorem Module.Grassmannian.mapLinearEquiv_refl (N : Module.Grassmannian R M a) :
    N.mapLinearEquiv (LinearEquiv.refl R M) = N :=
  Module.Grassmannian.ext (by simp [Module.Grassmannian.mapLinearEquiv])

/-- The action is a left action: `f`, then `g`, is the action of `g ∘ f`. -/
theorem Module.Grassmannian.mapLinearEquiv_trans (N : Module.Grassmannian R M a)
    (f g : M ≃ₗ[R] M) : (N.mapLinearEquiv f).mapLinearEquiv g = N.mapLinearEquiv (f.trans g) :=
  Module.Grassmannian.ext (by
    simp only [Module.Grassmannian.mapLinearEquiv, LinearEquiv.coe_trans, Submodule.map_comp])

/-- `g = 1` acts trivially on `Grass(V ⊗ W, a)` through `g ⊗ 1`. -/
theorem Module.Grassmannian.tensorLeft_refl {k : Type u} [Field k] {V W : Type v}
    [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    (N : Module.Grassmannian k (V ⊗[k] W) a) : N.tensorLeft (LinearEquiv.refl k V) = N :=
  Module.Grassmannian.ext (by
    simp [Module.Grassmannian.tensorLeft, Module.Grassmannian.mapLinearEquiv])

/-- `GL(V)` acts on the left on `Grass(V ⊗ W, a)`: `f`, then `g`, is the action of `g ∘ f`. -/
theorem Module.Grassmannian.tensorLeft_trans {k : Type u} [Field k] {V W : Type v}
    [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    (N : Module.Grassmannian k (V ⊗[k] W) a) (f g : V ≃ₗ[k] V) :
    (N.tensorLeft f).tensorLeft g = N.tensorLeft (f.trans g) := by
  unfold Module.Grassmannian.tensorLeft
  rw [Module.Grassmannian.mapLinearEquiv_trans, ← TensorProduct.congr_trans,
    LinearEquiv.refl_trans]

/-- `⋀^a` of the quotient isomorphism induced by `g` depends on the target submodule
`g(N)` only through its value (up to `HEq`). -/
theorem Module.Grassmannian.heq_exteriorPowerMap_quotientEquiv (P Q Q' : Submodule R M)
    (g : M ≃ₗ[R] M) (h : P.map (g : M →ₗ[R] M) = Q) (h' : P.map (g : M →ₗ[R] M) = Q')
    (x : ⋀[R]^a (M ⧸ P)) :
    exteriorPower.map a (Submodule.Quotient.equiv P Q g h).toLinearMap x ≍
      exteriorPower.map a (Submodule.Quotient.equiv P Q' g h').toLinearMap x := by
  obtain rfl : Q = Q' := h.symm.trans h'
  rfl

/-- `g` acts on decomposable vectors of the Plücker fibre:
`b₁ ∧ ⋯ ∧ b_a ↦ g b₁ ∧ ⋯ ∧ g b_a`. -/
theorem Module.Grassmannian.PlueckerLine.map_ιMulti (g : M ≃ₗ[R] M)
    (N : Module.Grassmannian R M a) (v : Fin a → M) :
    PlueckerLine.map g N (exteriorPower.ιMulti R a fun i => Submodule.Quotient.mk (v i)) =
      exteriorPower.ιMulti R a fun i => Submodule.Quotient.mk (g (v i)) :=
  exteriorPower.map_apply_ιMulti _ _

/-- The identity of `M` acts as the identity on every Plücker fibre (over
`mapLinearEquiv_refl`). -/
theorem Module.Grassmannian.PlueckerLine.map_refl (N : Module.Grassmannian R M a)
    (x : N.PlueckerLine) : PlueckerLine.map (LinearEquiv.refl R M) N x ≍ x := by
  have hN : N.toSubmodule.map ((LinearEquiv.refl R M : M ≃ₗ[R] M) : M →ₗ[R] M) =
      N.toSubmodule := by simp
  unfold Module.Grassmannian.PlueckerLine.map
  refine (Module.Grassmannian.heq_exteriorPowerMap_quotientEquiv N.toSubmodule _ _ _ rfl hN
    x).trans (heq_of_eq ?_)
  have he : (Submodule.Quotient.equiv N.toSubmodule N.toSubmodule (LinearEquiv.refl R M)
      hN).toLinearMap = LinearMap.id :=
    Submodule.linearMap_qext _ (LinearMap.ext fun _ => rfl)
  rw [he, exteriorPower.map_id, LinearMap.id_apply]

/-- The action on Plücker fibres is a left action: `f`, then `g`, is the action of `g ∘ f`
(over `mapLinearEquiv_trans`). -/
theorem Module.Grassmannian.PlueckerLine.map_trans (N : Module.Grassmannian R M a)
    (f g : M ≃ₗ[R] M) (x : N.PlueckerLine) :
    PlueckerLine.map g (N.mapLinearEquiv f) (PlueckerLine.map f N x) ≍
      PlueckerLine.map (f.trans g) N x := by
  have hfg : N.toSubmodule.map ((f.trans g : M ≃ₗ[R] M) : M →ₗ[R] M) =
      ((N.mapLinearEquiv f).mapLinearEquiv g).toSubmodule :=
    (congrArg Module.Grassmannian.toSubmodule (N.mapLinearEquiv_trans f g)).symm
  let e₁ := Submodule.Quotient.equiv N.toSubmodule (N.mapLinearEquiv f).toSubmodule f rfl
  let e₂ := Submodule.Quotient.equiv (N.mapLinearEquiv f).toSubmodule
    ((N.mapLinearEquiv f).mapLinearEquiv g).toSubmodule g rfl
  have h₁ : PlueckerLine.map g (N.mapLinearEquiv f) ∘ₗ PlueckerLine.map f N =
      exteriorPower.map a (e₂.toLinearMap ∘ₗ e₁.toLinearMap) :=
    (exteriorPower.map_comp _ _).symm
  have h₂ : e₂.toLinearMap ∘ₗ e₁.toLinearMap =
      (Submodule.Quotient.equiv N.toSubmodule _ (f.trans g) hfg).toLinearMap :=
    Submodule.linearMap_qext _ (LinearMap.ext fun _ => rfl)
  refine (heq_of_eq ((LinearMap.congr_fun h₁ x).trans
    (congrArg (fun φ => exteriorPower.map a φ x) h₂))).trans ?_
  exact Module.Grassmannian.heq_exteriorPowerMap_quotientEquiv _ _ _ _ hfg rfl x

/-- `g` acts on Plücker fibres by isomorphisms `⋀^a (M/N) ≃ ⋀^a (M/g(N))`. -/
theorem Module.Grassmannian.PlueckerLine.map_bijective (g : M ≃ₗ[R] M)
    (N : Module.Grassmannian R M a) : Function.Bijective (PlueckerLine.map g N) := by
  let e := Submodule.Quotient.equiv N.toSubmodule (N.mapLinearEquiv g).toSubmodule g rfl
  refine Function.bijective_iff_has_inverse.2
    ⟨exteriorPower.map a e.symm.toLinearMap, fun x => ?_, fun x => ?_⟩
  · change (exteriorPower.map a e.symm.toLinearMap ∘ₗ exteriorPower.map a e.toLinearMap) x = x
    rw [← exteriorPower.map_comp, e.symm_comp, exteriorPower.map_id, LinearMap.id_apply]
  · change (exteriorPower.map a e.toLinearMap ∘ₗ exteriorPower.map a e.symm.toLinearMap) x = x
    rw [← exteriorPower.map_comp, e.comp_symm, exteriorPower.map_id, LinearMap.id_apply]

end Grassmannian

section Fock
variable {k : Type u} [Field k] {F : Type v} [AddCommGroup F] [Module k F] [TopologicalSpace F]
  [IsTopologicalAddGroup F]

/-- The hyperbolic form is `(v, φ) ↦ φ v`, i.e. Mathlib's `QuadraticForm.dualProd` at `(φ, v)`. -/
theorem Module.topDual.hyperbolicForm_apply (v : F) (φ : Module.topDual k F) :
    Module.topDual.hyperbolicForm k F (v, φ) = (φ : Module.Dual k F) v ∧
      Module.topDual.hyperbolicForm k F (v, φ) =
        QuadraticForm.dualProd k F ((φ : Module.Dual k F), v) :=
  ⟨rfl, rfl⟩

/-- The vacuum `1 ∈ C` lies on the line `λ^C_{P₀}` of the defining lattice `P₀`. -/
theorem CliffordAlgebra.mk_one_mem_fockLine (P₀ : Submodule k F) :
    Submodule.Quotient.mk 1 ∈ CliffordAlgebra.fockLine P₀ P₀ := by
  intro x hx
  rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one, Submodule.Quotient.mk_eq_zero]
  exact Submodule.subset_span ⟨x, hx, rfl⟩

/-- For the zero space every vector of the Fock space lies on `λ^C_P`. -/
theorem CliffordAlgebra.fockLine_eq_top_of_subsingleton [Subsingleton F] (P₀ P : Submodule k F) :
    CliffordAlgebra.fockLine P₀ P = ⊤ := by
  refine eq_top_iff.2 fun c _ => ?_
  intro x _
  have hx : x = 0 := Prod.ext (Subsingleton.elim _ _)
    (Subtype.ext (LinearMap.ext fun v => by simp [Subsingleton.elim v 0]))
  rw [hx, map_zero, zero_smul]

end Fock

section FockLine
variable {k : Type u} [Field k] [TopologicalSpace k] [DiscreteTopology k]

/-- The two-dimensional Fock representation of the Clifford algebra of the discrete line:
`(a, φ) ↦ !![0, φ 1; a, 0]`. -/
def CliffordAlgebra.fockRepDiscreteLine :
    CliffordAlgebra (M := k × Module.topDual k k) (Module.topDual.hyperbolicForm k k) →ₐ[k]
      Matrix (Fin 2) (Fin 2) k :=
  CliffordAlgebra.lift _ ⟨
    { toFun := fun y => !![0, (y.2 : Module.Dual k k) 1; y.1, 0]
      map_add' := fun x y => by
        ext i j; fin_cases i <;> fin_cases j <;> simp
      map_smul' := fun c x => by
        ext i j; fin_cases i <;> fin_cases j <;> simp },
    fun y => by
      have hq : Module.topDual.hyperbolicForm k k y = y.1 * (y.2 : Module.Dual k k) 1 := by
        change (y.2 : Module.Dual k k) y.1 = _
        rw [← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
      rw [hq]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.algebraMap_eq_diagonal, mul_comm]⟩

/-- In the discrete line with `P₀ = 0`, the vacuum is not killed by `ι(k ⊕ k^⊥)`: it is not on
`λ^C_k` (the Fock representation sends `ι(1, 0)` to a matrix not killing `(1, 0)`). -/
theorem CliffordAlgebra.mk_one_not_mem_fockLine_bot_top :
    Submodule.Quotient.mk 1 ∉ CliffordAlgebra.fockLine (⊥ : Submodule k k) ⊤ := by
  intro h
  have h1 := h ((1 : k), 0) ⟨Submodule.mem_top, Submodule.zero_mem _⟩
  rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one, Submodule.Quotient.mk_eq_zero] at h1
  have key := Submodule.span_induction
    (p := fun j _ => Matrix.mulVec (CliffordAlgebra.fockRepDiscreteLine j) ![(1 : k), 0] = 0)
    ?_ ?_ ?_ ?_ h1
  · have h2 := congrFun key 1
    simp [CliffordAlgebra.fockRepDiscreteLine] at h2
  · rintro x ⟨y, hy, rfl⟩
    have hy1 : y.1 = 0 := (Submodule.mem_bot k).1 hy.1
    simp only [CliffordAlgebra.fockRepDiscreteLine, CliffordAlgebra.lift_ι_apply,
      LinearMap.coe_mk, AddHom.coe_mk, hy1]
    ext i
    fin_cases i <;> simp
  · simp
  · intro a b _ _ ha hb
    rw [map_add, Matrix.add_mulVec, ha, hb, add_zero]
  · intro c a _ ha
    rw [smul_eq_mul, map_mul, ← Matrix.mulVec_mulVec, ha, Matrix.mulVec_zero]

/-- In the discrete line with `P₀ = k`, the vacuum is not on `λ^C_0`: `0^⊥` contains `id`, and
`ι(0, id)` does not kill the vacuum of `Cl/Cl·ι(k ⊕ 0)` (the Fock representation kills `(0, 1)` by
every `ι(a, 0)` and sends it to `(1, 0)` by `ι(0, id)`). -/
theorem CliffordAlgebra.mk_one_not_mem_fockLine_top_bot :
    Submodule.Quotient.mk 1 ∉ CliffordAlgebra.fockLine (⊤ : Submodule k k) ⊥ := by
  intro h
  let φ : Module.topDual k k := ⟨LinearMap.id, isOpen_discrete _⟩
  have h1 := h ((0 : k), φ) ⟨Submodule.zero_mem _, Submodule.mem_comap.2
    ((Submodule.mem_dualAnnihilator _).2 fun v hv => by
      rw [(Submodule.mem_bot k).1 hv, map_zero])⟩
  rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one, Submodule.Quotient.mk_eq_zero] at h1
  have key := Submodule.span_induction
    (p := fun j _ => Matrix.mulVec (CliffordAlgebra.fockRepDiscreteLine j) ![(0 : k), 1] = 0)
    ?_ ?_ ?_ ?_ h1
  · have h2 := congrFun key 0
    simp [CliffordAlgebra.fockRepDiscreteLine, φ] at h2
  · rintro x ⟨y, hy, rfl⟩
    have hy2 : (y.2 : Module.Dual k k) 1 = 0 :=
      (Submodule.mem_dualAnnihilator _).1 (Submodule.mem_comap.1 hy.2) 1 Submodule.mem_top
    simp only [CliffordAlgebra.fockRepDiscreteLine, CliffordAlgebra.lift_ι_apply,
      LinearMap.coe_mk, AddHom.coe_mk, hy2]
    ext i
    fin_cases i <;> simp
  · simp
  · intro a b _ _ ha hb
    rw [map_add, Matrix.add_mulVec, ha, hb, add_zero]
  · intro c a _ ha
    rw [smul_eq_mul, map_mul, ← Matrix.mulVec_mulVec, ha, Matrix.mulVec_zero]

end FockLine
