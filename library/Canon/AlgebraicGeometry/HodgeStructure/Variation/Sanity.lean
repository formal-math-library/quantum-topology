import Canon.AlgebraicGeometry.HodgeStructure.Variation
import Canon.AlgebraicGeometry.HodgeStructure.MumfordTate
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Analysis.Complex.UpperHalfPlane.Manifold
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.TensorProduct.Pi

noncomputable section

open TensorProduct Topology Manifold Filter Complex ComplexConjugate
open scoped UpperHalfPlane

namespace Complex

/-- Agreement: for `r = 0` nothing is punctured: `D₁^0 × D₁^s` is the open unit polydisk, the unit
ball of `ℂ^s` for the sup norm. -/
theorem puncturedPolydisk_zero_left (s : ℕ) :
    (puncturedPolydisk 0 s : Set (Fin (0 + s) → ℂ)) = Metric.ball 0 1 := by
  ext z
  change ((∀ i, ‖z i‖ < 1) ∧ ∀ i : Fin 0, z (Fin.castAdd s i) ≠ 0) ↔ z ∈ Metric.ball 0 1
  rw [mem_ball_zero_iff, pi_norm_lt_iff one_pos]
  exact ⟨fun h => h.1, fun h => ⟨h, fun i => i.elim0⟩⟩

/-- Non-instance: for `r > 0` the origin lies on a removed hyperplane. -/
theorem zero_notMem_puncturedPolydisk {r : ℕ} (s : ℕ) (hr : 0 < r) :
    (0 : Fin (r + s) → ℂ) ∉ puncturedPolydisk r s := fun h =>
  (show _ ∧ ∀ i : Fin r, (0 : Fin (r + s) → ℂ) (Fin.castAdd s i) ≠ 0 from h).2 ⟨0, hr⟩ rfl

/-- Characterisation: the FIRST `r` coordinates are punctured: `(1/2, 0) ∈ D₁^{*1} × D₁^1` and
`(0, 1/2) ∉ D₁^{*1} × D₁^1`. -/
theorem mem_puncturedPolydisk_one_one :
    (![1 / 2, 0] : Fin 2 → ℂ) ∈ puncturedPolydisk 1 1 ∧
      (![0, 1 / 2] : Fin 2 → ℂ) ∉ puncturedPolydisk 1 1 := by
  refine ⟨(show (∀ i, ‖(![1 / 2, 0] : Fin 2 → ℂ) i‖ < 1) ∧
      ∀ i : Fin 1, (![1 / 2, 0] : Fin 2 → ℂ) (Fin.castAdd 1 i) ≠ 0 from ⟨?_, fun i => ?_⟩),
    fun h => ?_⟩
  · rw [Fin.forall_fin_two]
    norm_num
  · rw [Fin.fin_one_eq_zero i]
    exact (by norm_num : (1 / 2 : ℂ) ≠ 0)
  · exact (show _ ∧ ∀ i : Fin 1, (![0, 1 / 2] : Fin 2 → ℂ) (Fin.castAdd 1 i) ≠ 0 from h).2 0 rfl

end Complex

namespace Submodule

/-- Characterisation: the Grassmann topology makes the Stiefel map `e ↦ span(e)` continuous (it is
the quotient topology; on `G_1(ℂ²)` the discrete topology fails this). -/
theorem continuous_span_grassmannTopology {E : Type*} [AddCommGroup E] [Module ℂ E]
    [TopologicalSpace E] (d : ℕ) :
    @Continuous _ _ _ (grassmannTopology ℂ d)
      (fun e : {e : Fin d → E // LinearIndependent ℂ e} => span ℂ (Set.range e.1)) :=
  continuous_coinduced_rng

theorem span_range_fin_one {E : Type*} [AddCommGroup E] [Module ℂ E] (e : Fin 1 → E) :
    span ℂ (Set.range e) = ℂ ∙ e 0 := by
  rw [Set.range_unique]
  rfl

/-- Characterisation (not discrete): on `G_1(ℂ²)` the point `{ℂ·(1,0)}` is not open, since the
lines `ℂ·(1,t)` tend to it as `t → 0`. -/
theorem not_isOpen_singleton_grassmannTopology :
    ¬ IsOpen[grassmannTopology ℂ 1]
      ({ℂ ∙ (![1, 0] : Fin 2 → ℂ)} : Set (Submodule ℂ (Fin 2 → ℂ))) := by
  intro h
  let g : ℂ → {e : Fin 1 → Fin 2 → ℂ // LinearIndependent ℂ e} := fun t =>
    ⟨fun _ => ![1, t], linearIndependent_unique_iff.2 fun h0 => by
      simpa using congrFun h0 0⟩
  have hg : Continuous g := by
    refine Continuous.subtype_mk (continuous_pi fun _ => continuous_pi fun i => ?_) _
    fin_cases i
    · exact continuous_const
    · exact continuous_id
  have hpre : g ⁻¹' ((fun e : {e : Fin 1 → Fin 2 → ℂ // LinearIndependent ℂ e} =>
      span ℂ (Set.range e.1)) ⁻¹' {ℂ ∙ (![1, 0] : Fin 2 → ℂ)}) = {0} := by
    ext t
    simp only [Set.mem_preimage, Set.mem_singleton_iff, g, span_range_fin_one]
    refine ⟨fun ht => ?_, fun ht => by rw [ht]⟩
    obtain ⟨a, ha⟩ := mem_span_singleton.1 (ht ▸ mem_span_singleton_self (![1, t] : Fin 2 → ℂ))
    simpa using (congrFun ha 1).symm
  exact not_isOpen_singleton (0 : ℂ) (hpre ▸ (isOpen_coinduced.1 h).preimage hg)

/-- Characterisation (not indiscrete): on `G_1(ℂ²)` the complement of the point `{ℂ·(0,1)}` is
open: its preimage is the open set of frames `e` with `e₀ ≠ 0` in the first coordinate. -/
theorem isOpen_ne_grassmannTopology :
    IsOpen[grassmannTopology ℂ 1] {L : Submodule ℂ (Fin 2 → ℂ) | L ≠ ℂ ∙ ![0, 1]} := by
  have key : ∀ v : Fin 2 → ℂ, v ≠ 0 → (ℂ ∙ v = ℂ ∙ ![0, 1] ↔ v 0 = 0) := fun v hv => by
    refine ⟨fun h => ?_, fun h => ?_⟩
    · obtain ⟨a, ha⟩ := mem_span_singleton.1 (h ▸ mem_span_singleton_self v)
      simpa using (congrFun ha 0).symm
    · have hv1 : v 1 ≠ 0 := fun h1 => hv (funext fun i => by fin_cases i <;> simpa)
      have : v = v 1 • ![0, 1] := funext fun i => by fin_cases i <;> simp [h]
      rw [this, span_singleton_smul_eq (IsUnit.mk0 _ hv1)]
  rw [isOpen_coinduced]
  have hpre : (fun e : {e : Fin 1 → Fin 2 → ℂ // LinearIndependent ℂ e} =>
      span ℂ (Set.range e.1)) ⁻¹' {L | L ≠ ℂ ∙ ![0, 1]} =
        Subtype.val ⁻¹' {e : Fin 1 → Fin 2 → ℂ | e 0 0 ≠ 0} := by
    ext e
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, span_range_fin_one]
    exact (key _ (e.2.ne_zero 0)).not
  rw [hpre]
  exact (isOpen_ne_fun ((continuous_apply 0).comp (continuous_apply 0)) continuous_const).preimage
    continuous_subtype_val

end Submodule

namespace HodgeStructure

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Complex conjugation on `V(ℂ)` is an involution. -/
theorem complexConj_complexConj (x : ℂ ⊗[ℝ] V) :
    TensorProduct.complexConj ℝ V (TensorProduct.complexConj ℝ V x) = x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul z v => simp [TensorProduct.complexConj]
  | add x y hx hy => rw [map_add, map_add, hx, hy]

/-- Degenerate (the source's `d(q,p) = d(p,q)`): if `d(p,q) ≠ 0 = d(q,p)` then `S(d, T) = ∅`, as
conjugation carries `V^{p,q}` injectively into `V^{q,p}`. -/
theorem parameterSpace_eq_empty_of_not_symm {n : ℤ} {d : ℤ × ℤ → ℕ}
    {T : Set (Σ r : ℕ, MultilinearMap ℝ (fun _ : Fin r => V) ℝ)} {t₀ : LinearMap.BilinForm ℝ V}
    {p q : ℤ} (hpq : d (p, q) ≠ 0) (hqp : d (q, p) = 0) : parameterSpace n d T t₀ = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.2 fun h hh => ?_
  obtain ⟨-, hd, -, -⟩ := hh
  have h2 : h.component (q, p) = ⊥ :=
    Submodule.rank_eq_zero.1 (by rw [hd, hqp, Nat.cast_zero])
  have h1 : h.component (p, q) ≠ ⊥ := fun hb => hpq (by
    have := hd (p, q)
    rw [hb, rank_bot] at this
    exact_mod_cast this.symm)
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h1
  have hc := h.conj_mem p q x hx
  rw [h2, Submodule.mem_bot] at hc
  exact hx0 (by rw [← complexConj_complexConj x, hc, map_zero])

/-- Non-instance: the zero form polarizes no Hodge structure on `ℝ²`, so `S(d, T) = ∅` for
`t₀ = 0`, whatever `n`, `d`, `T`. -/
theorem parameterSpace_zero_eq_empty (n : ℤ) (d : ℤ × ℤ → ℕ)
    (T : Set (Σ r : ℕ, MultilinearMap ℝ (fun _ : Fin r => Fin 2 → ℝ) ℝ)) :
    parameterSpace n d T (0 : LinearMap.BilinForm ℝ (Fin 2 → ℝ)) = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.2 fun h hh => ?_
  obtain ⟨hw, -, -, hpol⟩ := hh
  obtain ⟨-, -, hpos⟩ := hpol
  have hw' : h.weightComponent n = ⊤ := hw
  have he : (Pi.single 0 1 : Fin 2 → ℝ) ∈ h.weightComponent n := hw' ▸ Submodule.mem_top
  simp only [weightComponent, Submodule.mem_comap, Submodule.restrictScalars_mem,
    TensorProduct.mk_apply] at he
  have hxc : TensorProduct.complexConj ℝ _ ((1 : ℂ) ⊗ₜ[ℝ] (Pi.single 0 1 : Fin 2 → ℝ)) =
      (1 : ℂ) ⊗ₜ[ℝ] (Pi.single 0 1 : Fin 2 → ℝ) := by
    simp [TensorProduct.complexConj]
  have hx0 : (1 : ℂ) ⊗ₜ[ℝ] (Pi.single 0 1 : Fin 2 → ℝ) ≠ 0 := fun h0 => by
    have := congrFun (congrArg (TensorProduct.piScalarRight ℝ ℂ ℂ (Fin 2)) h0) 0
    simp at this
  have := (hpos _ he hxc hx0).2
  simp at this

section Plane

/-- `V(ℂ) = ℂ ⊗_ℝ ℝ² ≃ ℂ²`. -/
abbrev planeEquiv : ℂ ⊗[ℝ] (Fin 2 → ℝ) ≃ₗ[ℂ] (Fin 2 → ℂ) :=
  TensorProduct.piScalarRight ℝ ℂ ℂ (Fin 2)

/-- Under `ℂ ⊗_ℝ ℝ² ≃ ℂ²`, complex conjugation is coordinatewise conjugation. -/
theorem planeEquiv_complexConj (x : ℂ ⊗[ℝ] (Fin 2 → ℝ)) (i : Fin 2) :
    planeEquiv (TensorProduct.complexConj ℝ _ x) i = conj (planeEquiv x i) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul z r => simp [TensorProduct.complexConj, Complex.real_smul]
  | add x y hx hy => simp_all

theorem planeEquiv_symm_ne_zero (c : ℂ) : planeEquiv.symm (![c, 1] : Fin 2 → ℂ) ≠ 0 := fun h => by
  have := congrFun (planeEquiv.symm.injective (h.trans (map_zero _).symm)) 1
  simp at this

theorem planeEquiv_smul_zero (a c : ℂ) :
    planeEquiv (a • planeEquiv.symm (![c, 1] : Fin 2 → ℂ)) 0 = a * c := by
  simp

theorem planeEquiv_smul_one (a c : ℂ) :
    planeEquiv (a • planeEquiv.symm (![c, 1] : Fin 2 → ℂ)) 1 = a := by
  simp

/-- For `c ∉ ℝ`, the lines `ℂ·(c,1)` and `ℂ·(c̄,1)` of `ℂ²` are complementary. -/
theorem isCompl_span_pair_one_variation {c : ℂ} (hc : c.im ≠ 0) :
    IsCompl (ℂ ∙ (![c, 1] : Fin 2 → ℂ)) (ℂ ∙ ![conj c, 1]) := by
  have hd : c - conj c ≠ 0 := by
    rw [Complex.sub_conj]
    simp [hc, Complex.I_ne_zero]
  refine ⟨?_, ?_⟩
  · rw [Submodule.disjoint_def]
    intro x hx hy
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hx
    obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.1 hy
    have h0 := congrFun hb 0
    have h1 := congrFun hb 1
    simp at h0 h1
    subst h1
    have : b * (c - conj c) = 0 := by linear_combination -h0
    have hb0 : b = 0 := by simpa [hd] using this
    simp [hb0]
  · rw [codisjoint_iff, eq_top_iff]
    intro v _
    refine Submodule.mem_sup.2 ⟨((v 0 - conj c * v 1) / (c - conj c)) • ![c, 1],
      Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _),
      ((c * v 1 - v 0) / (c - conj c)) • ![conj c, 1],
      Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _), ?_⟩
    funext i
    fin_cases i <;> simp <;> field_simp <;> ring

/-- For `c ∉ ℝ`, the lines `ℂ·(c,1)` and `ℂ·(c̄,1)` of `V(ℂ)` are complementary. -/
theorem isCompl_planeLines {c : ℂ} (hc : c.im ≠ 0) :
    IsCompl (ℂ ∙ planeEquiv.symm ![c, 1]) (ℂ ∙ planeEquiv.symm ![conj c, 1]) := by
  have := (Submodule.orderIsoMapComap planeEquiv.symm).isCompl (isCompl_span_pair_one_variation hc)
  simpa [Submodule.map_span, Set.image_singleton] using this

/-- Complex conjugation carries `ℂ·(c,1)` into `ℂ·(c̄,1)`. -/
theorem complexConj_mem_planeLine {c : ℂ} {x : ℂ ⊗[ℝ] (Fin 2 → ℝ)}
    (hx : x ∈ ℂ ∙ planeEquiv.symm ![c, 1]) :
    TensorProduct.complexConj ℝ _ x ∈ ℂ ∙ planeEquiv.symm ![conj c, 1] := by
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hx
  refine Submodule.mem_span_singleton.2 ⟨conj a, planeEquiv.injective (funext fun i => ?_)⟩
  rw [planeEquiv_complexConj]
  fin_cases i <;> simp

/-- The summands `V^{a,b} = ℂ(τ, 1)`, `V^{b,a} = ℂ(τ̄, 1)`, all others `0`. -/
def planeComponent (a b : ℤ) (τ : ℂ) (pq : ℤ × ℤ) : Submodule ℂ (ℂ ⊗[ℝ] (Fin 2 → ℝ)) :=
  if pq = (a, b) then ℂ ∙ planeEquiv.symm ![τ, 1]
  else if pq = (b, a) then ℂ ∙ planeEquiv.symm ![conj τ, 1] else ⊥

theorem planeComponent_fst (a b : ℤ) (τ : ℂ) :
    planeComponent a b τ (a, b) = ℂ ∙ planeEquiv.symm ![τ, 1] := if_pos rfl

theorem planeComponent_snd {a b : ℤ} (hab : a ≠ b) (τ : ℂ) :
    planeComponent a b τ (b, a) = ℂ ∙ planeEquiv.symm ![conj τ, 1] := by
  rw [planeComponent, if_neg (fun h => hab (Prod.ext_iff.1 h).2), if_pos rfl]

theorem planeComponent_of_ne {a b : ℤ} {τ : ℂ} {pq : ℤ × ℤ} (h1 : pq ≠ (a, b))
    (h2 : pq ≠ (b, a)) : planeComponent a b τ pq = ⊥ := by
  rw [planeComponent, if_neg h1, if_neg h2]

/-- The Hodge structure on `ℝ²` of type `(a,b) + (b,a)` with `V^{a,b} = ℂ(τ, 1)`, `τ ∉ ℝ`. -/
def plane (a b : ℤ) (hab : a ≠ b) (τ : ℂ) (hτ : τ.im ≠ 0) : HodgeStructure ℝ (Fin 2 → ℝ) where
  component := planeComponent a b τ
  isInternal := by
    have hcompl := isCompl_planeLines hτ
    rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
    refine ⟨fun i => ?_, eq_top_iff.2 ?_⟩
    · by_cases h1 : i = (a, b)
      · subst h1
        rw [planeComponent_fst]
        refine hcompl.disjoint.mono_right (iSup₂_le fun j hj => ?_)
        by_cases h2 : j = (b, a)
        · rw [h2, planeComponent_snd hab]
        · rw [planeComponent_of_ne hj h2]
          exact bot_le
      · by_cases h2 : i = (b, a)
        · subst h2
          rw [planeComponent_snd hab]
          refine hcompl.symm.disjoint.mono_right (iSup₂_le fun j hj => ?_)
          by_cases h3 : j = (a, b)
          · rw [h3, planeComponent_fst]
          · rw [planeComponent_of_ne h3 hj]
            exact bot_le
        · rw [planeComponent_of_ne h1 h2]
          exact disjoint_bot_left
    · rw [← hcompl.sup_eq_top]
      exact sup_le (le_iSup_of_le (a, b) (planeComponent_fst a b τ).ge)
        (le_iSup_of_le (b, a) (planeComponent_snd hab τ).ge)
  conj_mem p q x hx := by
    by_cases h1 : (p, q) = (a, b)
    · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h1
      rw [planeComponent_fst] at hx
      rw [planeComponent_snd hab]
      exact complexConj_mem_planeLine hx
    by_cases h2 : (p, q) = (b, a)
    · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h2
      rw [planeComponent_snd hab] at hx
      rw [planeComponent_fst]
      simpa using complexConj_mem_planeLine hx
    · rw [planeComponent_of_ne h1 h2, Submodule.mem_bot] at hx
      rw [hx, map_zero]
      exact zero_mem _

variable {a b : ℤ} {hab : a ≠ b} {τ : ℂ} {hτ : τ.im ≠ 0}

theorem plane_component : (plane a b hab τ hτ).component = planeComponent a b τ := rfl

theorem plane_isOfWeight : (plane a b hab τ hτ).IsOfWeight (a + b) := by
  have h : (⨆ (pq : ℤ × ℤ) (_ : pq.1 + pq.2 = a + b), (plane a b hab τ hτ).component pq) = ⊤ :=
    eq_top_iff.2 ((isCompl_planeLines hτ).sup_eq_top ▸ sup_le
      (le_iSup₂_of_le (a, b) rfl (planeComponent_fst a b τ).ge)
      (le_iSup₂_of_le (b, a) (add_comm b a) (planeComponent_snd hab τ).ge))
  show (plane a b hab τ hτ).weightComponent (a + b) = ⊤
  simp [weightComponent, h]

theorem plane_filtration (p : ℤ) :
    (plane a b hab τ hτ).filtration p =
      (if p ≤ a then ℂ ∙ planeEquiv.symm ![τ, 1] else ⊥) ⊔
        (if p ≤ b then ℂ ∙ planeEquiv.symm ![conj τ, 1] else ⊥) := by
  refine le_antisymm (iSup₂_le fun pq hpq => ?_) (sup_le ?_ ?_)
  · rw [plane_component]
    by_cases h1 : pq = (a, b)
    · subst h1
      rw [planeComponent_fst, if_pos (show p ≤ a from hpq)]
      exact le_sup_left
    by_cases h2 : pq = (b, a)
    · subst h2
      rw [planeComponent_snd hab, if_pos (show p ≤ b from hpq)]
      exact le_sup_right
    · rw [planeComponent_of_ne h1 h2]
      exact bot_le
  · split_ifs with h
    · exact le_iSup₂_of_le (a, b) h (planeComponent_fst a b τ).ge
    · exact bot_le
  · split_ifs with h
    · exact le_iSup₂_of_le (b, a) h (planeComponent_snd hab τ).ge
    · exact bot_le

theorem plane_filtration_top {p : ℤ} (ha : p ≤ a) (hb : p ≤ b) :
    (plane a b hab τ hτ).filtration p = ⊤ := by
  rw [plane_filtration, if_pos ha, if_pos hb]
  exact (isCompl_planeLines hτ).sup_eq_top

theorem plane_filtration_fst {p : ℤ} (ha : p ≤ a) (hb : ¬ p ≤ b) :
    (plane a b hab τ hτ).filtration p = ℂ ∙ planeEquiv.symm ![τ, 1] := by
  rw [plane_filtration, if_pos ha, if_neg hb, sup_bot_eq]

theorem plane_filtration_snd {p : ℤ} (ha : ¬ p ≤ a) (hb : p ≤ b) :
    (plane a b hab τ hτ).filtration p = ℂ ∙ planeEquiv.symm ![conj τ, 1] := by
  rw [plane_filtration, if_neg ha, if_pos hb, bot_sup_eq]

theorem plane_filtration_bot {p : ℤ} (ha : ¬ p ≤ a) (hb : ¬ p ≤ b) :
    (plane a b hab τ hτ).filtration p = ⊥ := by
  rw [plane_filtration, if_neg ha, if_neg hb, sup_bot_eq]

end Plane

section ParameterSpace

/-- `h_ℂ(z₁, z₂)` acts on `V^{p,q}` by `z₁^{-p} z₂^{-q}`. -/
theorem hodgeActionC_apply_of_mem (h : HodgeStructure ℝ V) (z : ℂˣ × ℂˣ) {p q : ℤ}
    {x : ℂ ⊗[ℝ] V} (hx : x ∈ h.component (p, q)) :
    (h.hodgeActionC z : Module.End ℂ (ℂ ⊗[ℝ] V)) x =
      ((z.1 : ℂ) ^ (-p) * (z.2 : ℂ) ^ (-q)) • x := by
  set e := LinearEquiv.ofBijective (DirectSum.coeLinearMap h.component) h.isInternal
  have he : e.symm x = DirectSum.lof ℂ (ℤ × ℤ) (fun i => h.component i) (p, q) ⟨x, hx⟩ := by
    apply e.injective
    rw [LinearEquiv.apply_symm_apply]
    exact (DirectSum.coeLinearMap_of (A := h.component) (p, q) ⟨x, hx⟩).symm
  have hd : DFinsupp.mapRange.linearEquiv (fun pq : ℤ × ℤ => LinearEquiv.smulOfUnit
      (M := h.component pq) (z.1 ^ (-pq.1) * z.2 ^ (-pq.2))) (e.symm x) =
      DirectSum.lof ℂ (ℤ × ℤ) (fun i => h.component i) (p, q)
        ((z.1 ^ (-p) * z.2 ^ (-q) : ℂˣ) • ⟨x, hx⟩) := by
    rw [he]
    exact DFinsupp.mapRange_single (hf := fun _ => map_zero _)
  change e (DFinsupp.mapRange.linearEquiv _ (e.symm x)) = _
  rw [hd]
  refine (DirectSum.coeLinearMap_of (A := h.component) (p, q) _).trans ?_
  simp [Units.smul_def]

/-- `h(z)` acts on `V^{p,q}` by `z^{-p} z̄^{-q}`. -/
theorem hodgeAction_apply_of_mem (h : HodgeStructure ℝ V) (z : ℂˣ) {p q : ℤ}
    {x : ℂ ⊗[ℝ] V} (hx : x ∈ h.component (p, q)) :
    (h.hodgeAction z : Module.End ℂ (ℂ ⊗[ℝ] V)) x =
      ((z : ℂ) ^ (-p) * (starRingEnd ℂ z) ^ (-q)) • x := by
  rw [show h.hodgeAction z = h.hodgeActionC (z, Units.map (starRingEnd ℂ : ℂ →* ℂ) z) from rfl,
    hodgeActionC_apply_of_mem h _ hx]
  rfl

/-- `-ω` for `ω` the standard symplectic form on `ℝ²`: `ψ(x, y) = x₁y₀ - x₀y₁`. -/
def planeForm : LinearMap.BilinForm ℝ (Fin 2 → ℝ) :=
  LinearMap.mk₂ ℝ (fun x y => x 1 * y 0 - x 0 * y 1) (fun _ _ _ => by simp; ring)
    (fun _ _ _ => by simp; ring) (fun _ _ _ => by simp; ring) (fun _ _ _ => by simp; ring)

theorem planeForm_baseChange (x y : ℂ ⊗[ℝ] (Fin 2 → ℝ)) :
    planeForm.baseChange ℂ x y =
      planeEquiv x 1 * planeEquiv y 0 - planeEquiv x 0 * planeEquiv y 1 := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x x' hx hx' => rw [map_add, LinearMap.add_apply, hx, hx']; simp; ring
  | tmul a u =>
    induction y using TensorProduct.induction_on with
    | zero => simp
    | add y y' hy hy' => rw [map_add, hy, hy']; simp; ring
    | tmul b w => simp [planeForm, Complex.real_smul]; ring

theorem im_I_ne_zero : Complex.I.im ≠ 0 := by simp

/-- On the plane structure at `τ = i` (`V^{1,0} = ℂ(i, 1)`) the Weil operator is
`(x₀, x₁) ↦ (x₁, -x₀)`. -/
theorem plane_I_hodgeAction_I (x : ℂ ⊗[ℝ] (Fin 2 → ℝ)) :
    planeEquiv (((plane 1 0 one_ne_zero Complex.I im_I_ne_zero).hodgeAction
      (Units.mk0 Complex.I Complex.I_ne_zero) : Module.End ℂ _) x) =
      ![planeEquiv x 1, -planeEquiv x 0] := by
  have hx : x ∈ (ℂ ∙ planeEquiv.symm ![Complex.I, 1]) ⊔
      (ℂ ∙ planeEquiv.symm ![conj Complex.I, 1]) :=
    (isCompl_planeLines (c := Complex.I) (by simp)).sup_eq_top ▸ Submodule.mem_top
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 hx
  have hy' : y ∈ (plane 1 0 one_ne_zero Complex.I im_I_ne_zero).component (1, 0) := by
    rwa [plane_component, planeComponent_fst]
  have hz' : z ∈ (plane 1 0 one_ne_zero Complex.I im_I_ne_zero).component (0, 1) := by
    rwa [plane_component, planeComponent_snd one_ne_zero]
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hy
  obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.1 hz
  rw [map_add, hodgeAction_apply_of_mem _ _ hy', hodgeAction_apply_of_mem _ _ hz']
  funext i
  simp only [map_add, map_smul, LinearEquiv.apply_symm_apply, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul]
  fin_cases i <;> simp [Complex.conj_I]
  · linear_combination (-a - b) * Complex.I_sq
  · ring

theorem plane_I_rank_component (pq : ℤ × ℤ) :
    Module.rank ℂ ((plane 1 0 one_ne_zero Complex.I im_I_ne_zero).component pq) =
      ((if pq = (1, 0) ∨ pq = (0, 1) then 1 else 0 : ℕ) : Cardinal) := by
  rw [plane_component]
  by_cases h1 : pq = (1, 0)
  · rw [h1, planeComponent_fst, if_pos (Or.inl rfl), ← Module.finrank_eq_rank,
      finrank_span_singleton (planeEquiv_symm_ne_zero _)]
  by_cases h2 : pq = (0, 1)
  · rw [h2, planeComponent_snd one_ne_zero, if_pos (Or.inr rfl),
      ← Module.finrank_eq_rank,
      finrank_span_singleton (planeEquiv_symm_ne_zero _)]
  · rw [planeComponent_of_ne h1 h2, if_neg (by tauto), rank_bot]
    simp

/-- `-ω` polarizes the plane structure at `τ = i` in weight `1`: `ψ(x, Cx) = x₀² + x₁²`. -/
theorem plane_I_isPolarization :
    (plane 1 0 one_ne_zero Complex.I im_I_ne_zero).IsPolarization 1 planeForm := by
  refine ⟨fun p q p' q' x y hpq hpq' hx hy hne => ?_, fun x _ y _ => ?_, fun x _ hx hx0 => ?_⟩
  ·
    rw [plane_component] at hx hy
    have key : ∀ w : ℂ ⊗[ℝ] (Fin 2 → ℝ), x ∈ ℂ ∙ w → y ∈ ℂ ∙ w →
        planeForm.baseChange ℂ x y = 0 := fun w hxw hyw => by
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hxw
      obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.1 hyw
      rw [planeForm_baseChange]
      simp
      ring
    by_cases h1 : (p, q) = (1, 0) <;> by_cases h2 : (p, q) = (0, 1) <;>
      by_cases h1' : (p', q') = (1, 0) <;> by_cases h2' : (p', q') = (0, 1)
    all_goals first
      | (obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h1; obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h1'
         rw [planeComponent_fst] at hx hy; exact key _ hx hy)
      | (obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h2; obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h2'
         rw [planeComponent_snd one_ne_zero] at hx hy; exact key _ hx hy)
      | (obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h1; obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h2'
         norm_num at hne)
      | (obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h2; obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h1'
         norm_num at hne)
      | (rw [planeComponent_of_ne h1 h2, Submodule.mem_bot] at hx; rw [hx]; simp)
      | (rw [planeComponent_of_ne h1' h2', Submodule.mem_bot] at hy; rw [hy]; simp)
  · rw [planeForm_baseChange, planeForm_baseChange, plane_I_hodgeAction_I, plane_I_hodgeAction_I]
    simp
    ring
  · have hre : ∀ i, planeEquiv x i = ((planeEquiv x i).re : ℂ) := fun i => by
      have := planeEquiv_complexConj x i
      rw [hx] at this
      exact (Complex.conj_eq_iff_re.1 this.symm).symm
    rw [planeForm_baseChange, plane_I_hodgeAction_I]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [hre 0, hre 1]
    have hne : (planeEquiv x 0).re ≠ 0 ∨ (planeEquiv x 1).re ≠ 0 := by
      by_contra hc
      push Not at hc
      refine hx0 (planeEquiv.injective (funext fun i => ?_))
      have hi : (planeEquiv x i).re = 0 := by
        fin_cases i
        exacts [hc.1, hc.2]
      rw [map_zero, Pi.zero_apply, hre i, hi, Complex.ofReal_zero]
    constructor
    · simp
    · have : 0 < (planeEquiv x 1).re ^ 2 + (planeEquiv x 0).re ^ 2 := by
        rcases hne with h | h <;> positivity
      simpa [sq] using this

/-- Test (`S(d, T)` admits something): for the Hodge numbers `d(1,0) = d(0,1) = 1` of `H¹` of an
elliptic curve, `S(d, ∅)` on `ℝ²` is nonempty: the plane structure `V^{1,0} = ℂ(i, 1)` lies in it
for `t₀ = -ω`, `ω` the standard symplectic form. -/
theorem exists_parameterSpace_nonempty : ∃ t₀ : LinearMap.BilinForm ℝ (Fin 2 → ℝ),
    (parameterSpace 1 (fun pq => if pq = (1, 0) ∨ pq = (0, 1) then 1 else 0) ∅ t₀).Nonempty :=
  ⟨planeForm, plane 1 0 one_ne_zero Complex.I im_I_ne_zero,
    by simpa using
      (plane_isOfWeight : (plane 1 0 one_ne_zero Complex.I im_I_ne_zero).IsOfWeight (1 + 0)),
    plane_I_rank_component, fun _ h => h.elim, plane_I_isPolarization⟩

/-- Characterisation (the topology of `S(d, T)`): `h ↦ V_h^{p,q}` is continuous from `S(d, T)` to
`G_{d(p,q)}(V(ℂ))` with the Grassmann topology for the module topology of `V(ℂ)`. -/
theorem continuous_component_parameterSpace (n : ℤ) (d : ℤ × ℤ → ℕ)
    (T : Set (Σ r : ℕ, MultilinearMap ℝ (fun _ : Fin r => V) ℝ))
    (t₀ : LinearMap.BilinForm ℝ V) (pq : ℤ × ℤ) :
    @Continuous (parameterSpace n d T t₀) (Submodule ℂ (ℂ ⊗[ℝ] V)) _
      (@Submodule.grassmannTopology ℂ _ _ _ _ (moduleTopology ℂ (ℂ ⊗[ℝ] V)) (d pq))
      (fun h => (h : HodgeStructure ℝ V).component pq) := by
  let τ : ∀ _ : ℤ × ℤ, TopologicalSpace (Submodule ℂ (ℂ ⊗[ℝ] V)) := fun pq =>
    @Submodule.grassmannTopology ℂ _ _ _ _ (moduleTopology ℂ (ℂ ⊗[ℝ] V)) (d pq)
  let : TopologicalSpace (ℤ × ℤ → Submodule ℂ (ℂ ⊗[ℝ] V)) := @Pi.topologicalSpace _ _ τ
  let : TopologicalSpace (Submodule ℂ (ℂ ⊗[ℝ] V)) := τ pq
  exact (@continuous_apply _ _ τ pq).comp continuous_induced_dom

end ParameterSpace

section Local

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℂ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]

/-- A holomorphic family of weight `n` whose holomorphic frames satisfy the transversality clause
is a variation of Hodge structures of the constant weight `n`. -/
theorem IsHolomorphicFamily.isVariation {h : S → HodgeStructure ℝ V} {n : ℤ}
    (hH : IsHolomorphicFamily I h n)
    (hG : ∀ (p : ℤ) (s₀ : S), ∃ U ∈ 𝓝 s₀, ∃ (d : ℕ) (e : Fin d → S → ℂ ⊗[ℝ] V),
      IsHolomorphicFrame I h p U e ∧ ∀ s ∈ U, ∀ φ : ℂ ⊗[ℝ] V →ₗ[ℂ] ℂ,
        (∀ x ∈ (h s).filtration (p - 1), φ x = 0) →
          ∀ i, mfderiv I 𝓘(ℂ) (fun t => φ (e i t)) s = 0) :
    IsVariation I h fun _ => n :=
  ⟨IsLocallyConstant.const n, hH.isOfWeight,
    fun pq s₀ => (hH.exists_local_frame pq).elim fun d hd => ⟨d, hd s₀⟩, hG⟩

/-- Every subspace of a finite-dimensional `V(ℂ)` has a finite basis. -/
theorem exists_frame_of_finiteDimensional [FiniteDimensional ℝ V] (W : Submodule ℂ (ℂ ⊗[ℝ] V)) :
    ∃ (d : ℕ) (v : Fin d → ℂ ⊗[ℝ] V),
      LinearIndependent ℂ v ∧ Submodule.span ℂ (Set.range v) = W := by
  let b := Module.finBasis ℂ W
  refine ⟨_, fun i => (b i : ℂ ⊗[ℝ] V), b.linearIndependent.map' W.subtype W.ker_subtype, ?_⟩
  rw [show (fun i => (b i : ℂ ⊗[ℝ] V)) = W.subtype ∘ b from rfl, Set.range_comp,
    Submodule.span_image, b.span_eq, Submodule.map_top, Submodule.range_subtype]

/-- A locally constant family of Hodge structures on a finite-dimensional `V`, with a locally
constant weight, is a variation of Hodge structures: constant frames have zero differential. -/
theorem isVariation_of_isLocallyConstant [FiniteDimensional ℝ V] {h : S → HodgeStructure ℝ V}
    {n : S → ℤ} (hh : IsLocallyConstant h) (hn : IsLocallyConstant n)
    (hw : ∀ s, (h s).IsOfWeight (n s)) : IsVariation I h n := by
  have hU : ∀ s₀, {s | h s = h s₀} ∈ 𝓝 s₀ := fun s₀ => (hh.isOpen_fiber (h s₀)).mem_nhds rfl
  refine ⟨hn, hw, fun pq s₀ => ?_, fun p s₀ => ?_⟩
  · obtain ⟨d, v, hli, hsp⟩ := exists_frame_of_finiteDimensional ((h s₀).component pq)
    refine ⟨d, _, hU s₀, fun i _ => v i, fun i => ?_, fun s hs => ?_⟩
    · let _ : TopologicalSpace (ℂ ⊗[ℝ] V) := moduleTopology ℂ _
      exact continuousOn_const
    · rw [show h s = h s₀ from hs]
      exact ⟨hli, hsp⟩
  · obtain ⟨d, v, hli, hsp⟩ := exists_frame_of_finiteDimensional ((h s₀).filtration p)
    refine ⟨_, hU s₀, d, fun i _ => v i, fun s hs => ?_, fun s _ φ _ i => mfderiv_const⟩
    rw [show h s = h s₀ from hs]
    exact ⟨fun i φ => mdifferentiableAt_const, hli, hsp⟩

end Local

section UpperHalfPlane

theorem coe_im_ne_zero (τ : ℍ) : (τ : ℂ).im ≠ 0 := τ.im_pos.ne'

/-- The family `τ ↦ plane a b τ` over the upper half plane. -/
abbrev planeFamily (a b : ℤ) (hab : a ≠ b) (τ : ℍ) : HodgeStructure ℝ (Fin 2 → ℝ) :=
  plane a b hab τ (coe_im_ne_zero τ)

theorem isContinuousFamily_planeFamily {a b n : ℤ} (hab : a ≠ b) (hn : a + b = n) :
    IsContinuousFamily (planeFamily a b hab) n := by
  subst hn
  let _ : TopologicalSpace (ℂ ⊗[ℝ] (Fin 2 → ℝ)) := moduleTopology ℂ _
  have : IsModuleTopology ℂ (ℂ ⊗[ℝ] (Fin 2 → ℝ)) := ⟨rfl⟩
  have : ContinuousAdd (ℂ ⊗[ℝ] (Fin 2 → ℝ)) := IsModuleTopology.toContinuousAdd ℂ _
  have hcont : Continuous (planeEquiv.symm.toLinearMap) :=
    IsModuleTopology.continuous_of_linearMap _
  have key : ∀ f : ℍ → ℂ, Continuous f →
      Continuous fun τ => planeEquiv.symm (![f τ, 1] : Fin 2 → ℂ) := by
    intro f hf
    refine hcont.comp (continuous_pi fun i => ?_)
    fin_cases i
    · exact hf
    · exact continuous_const
  refine ⟨fun τ => plane_isOfWeight, fun pq => ?_⟩
  by_cases h1 : pq = (a, b)
  · subst h1
    refine ⟨1, fun _ => ⟨Set.univ, Filter.univ_mem,
      fun _ τ => planeEquiv.symm ![(τ : ℂ), 1], fun _ =>
        (key _ UpperHalfPlane.continuous_coe).continuousOn, fun τ _ => ?_⟩⟩
    refine ⟨linearIndependent_unique_iff.2 (planeEquiv_symm_ne_zero _), ?_⟩
    rw [planeFamily, plane_component, planeComponent_fst, Set.range_const]
  by_cases h2 : pq = (b, a)
  · subst h2
    refine ⟨1, fun _ => ⟨Set.univ, Filter.univ_mem,
      fun _ τ => planeEquiv.symm ![conj (τ : ℂ), 1], fun _ =>
        (key _ (continuous_conj.comp UpperHalfPlane.continuous_coe)).continuousOn,
          fun τ _ => ?_⟩⟩
    refine ⟨linearIndependent_unique_iff.2 (planeEquiv_symm_ne_zero _), ?_⟩
    rw [planeFamily, plane_component, planeComponent_snd hab, Set.range_const]
  · refine ⟨0, fun _ => ⟨Set.univ, Filter.univ_mem, fun i => i.elim0, fun i => i.elim0,
      fun τ _ => ⟨linearIndependent_empty_type, ?_⟩⟩⟩
    rw [planeFamily, plane_component, planeComponent_of_ne h1 h2, Set.range_eq_empty,
      Submodule.span_empty]

/-- `τ ↦ ψ(τ, 1)` is holomorphic on `ℍ` for every `ℂ`-linear `ψ`. -/
theorem mdifferentiableAt_line (ψ : ℂ ⊗[ℝ] (Fin 2 → ℝ) →ₗ[ℂ] ℂ) (τ : ℍ) :
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun t : ℍ => ψ (planeEquiv.symm ![(t : ℂ), 1])) τ := by
  have hv : Differentiable ℂ (fun z : ℂ => (![z, 1] : Fin 2 → ℂ)) :=
    differentiable_pi.2 fun i => by fin_cases i <;> (simp; try fun_prop)
  have hg : Differentiable ℂ (fun z : ℂ => ψ (planeEquiv.symm ![z, 1])) :=
    (LinearMap.toContinuousLinearMap (ψ ∘ₗ planeEquiv.symm.toLinearMap)).differentiable.comp hv
  exact (mdifferentiableAt_iff_differentiableAt.2 (hg (τ : ℂ))).comp τ
    (UpperHalfPlane.mdifferentiable_coe τ)

/-- The standard basis of `V(ℂ)`. -/
def stdBasis : Module.Basis (Fin 2) ℂ (ℂ ⊗[ℝ] (Fin 2 → ℝ)) :=
  (Pi.basisFun ℂ (Fin 2)).map planeEquiv.symm

/-- The constant frame `(e₁, e₂)`. -/
def stdFrame : Fin 2 → ℍ → ℂ ⊗[ℝ] (Fin 2 → ℝ) := fun i _ => stdBasis i

/-- The frame `τ ↦ (τ, 1)`. -/
def lineFrame : Fin 1 → ℍ → ℂ ⊗[ℝ] (Fin 2 → ℝ) := fun _ τ => planeEquiv.symm ![(τ : ℂ), 1]

/-- The empty frame. -/
def emptyFrame : Fin 0 → ℍ → ℂ ⊗[ℝ] (Fin 2 → ℝ) := fun i => i.elim0

theorem isHolomorphicFrame_std {a b : ℤ} (hab : b < a) {p : ℤ} (hpb : p ≤ b) :
    IsHolomorphicFrame 𝓘(ℂ) (planeFamily a b hab.ne') p Set.univ stdFrame := by
  intro τ _
  refine ⟨fun i φ => show MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun _ : ℍ => φ (stdBasis i)) τ from
    mdifferentiableAt_const, stdBasis.linearIndependent, ?_⟩
  rw [planeFamily, plane_filtration_top (hpb.trans hab.le) hpb]
  exact stdBasis.span_eq

theorem isHolomorphicFrame_line {a b : ℤ} (hab : b < a) {p : ℤ} (hpa : p ≤ a) (hpb : ¬ p ≤ b) :
    IsHolomorphicFrame 𝓘(ℂ) (planeFamily a b hab.ne') p Set.univ lineFrame := by
  intro τ _
  refine ⟨fun i φ => mdifferentiableAt_line φ τ,
    linearIndependent_unique_iff.2 (planeEquiv_symm_ne_zero (τ : ℂ)), ?_⟩
  rw [planeFamily, plane_filtration_fst hpa hpb, Set.range_unique]
  rfl

theorem isHolomorphicFrame_empty {a b : ℤ} (hab : a ≠ b) {p : ℤ} (hpa : ¬ p ≤ a)
    (hpb : ¬ p ≤ b) : IsHolomorphicFrame 𝓘(ℂ) (planeFamily a b hab) p Set.univ emptyFrame := by
  intro τ _
  refine ⟨fun i => i.elim0, linearIndependent_empty_type, ?_⟩
  rw [planeFamily, plane_filtration_bot hpa hpb, Set.range_eq_empty, Submodule.span_empty]

/-- For `a > b` the family `V^{a,b}_τ = ℂ(τ, 1)` over `ℍ` is holomorphic: `F^p` is `V(ℂ)`,
`ℂ(τ, 1)` or `0`. -/
theorem isHolomorphicFamily_planeFamily {a b n : ℤ} (hab : b < a) (hn : a + b = n) :
    IsHolomorphicFamily 𝓘(ℂ) (planeFamily a b hab.ne') n := by
  refine ⟨isContinuousFamily_planeFamily hab.ne' hn, fun p => ?_⟩
  by_cases hpb : p ≤ b
  · exact ⟨2, fun _ => ⟨Set.univ, Filter.univ_mem, _, isHolomorphicFrame_std hab hpb⟩⟩
  by_cases hpa : p ≤ a
  · exact ⟨1, fun _ => ⟨Set.univ, Filter.univ_mem, _, isHolomorphicFrame_line hab hpa hpb⟩⟩
  · exact ⟨0, fun _ => ⟨Set.univ, Filter.univ_mem, _, isHolomorphicFrame_empty _ hpa hpb⟩⟩

/-- Test (the family of elliptic curves `ℂ/(ℤτ + ℤ)` over `ℍ`): `H¹` with `V^{1,0}_τ = ℂ(τ, 1)`
is a variation of Hodge structures of weight `1`. The line moves holomorphically and its
derivative `(1, 0)` leaves `F¹`, so this fails if transversality asks `dF^p ⊆ F^p`. -/
theorem isVariation_ellipticFamily :
    IsVariation 𝓘(ℂ) (planeFamily 1 0 one_ne_zero) fun _ => 1 := by
  refine (isHolomorphicFamily_planeFamily zero_lt_one (add_zero 1)).isVariation fun p τ₀ => ?_
  by_cases hp0 : p ≤ 0
  · refine ⟨Set.univ, Filter.univ_mem, 2, stdFrame, isHolomorphicFrame_std zero_lt_one hp0,
      fun s _ φ _ i => ?_⟩
    show mfderiv 𝓘(ℂ) 𝓘(ℂ) (fun _ : ℍ => φ (stdBasis i)) s = 0
    exact mfderiv_const
  by_cases hp1 : p ≤ 1
  · refine ⟨Set.univ, Filter.univ_mem, 1, lineFrame,
      isHolomorphicFrame_line zero_lt_one hp1 hp0, fun s _ φ hφ i => ?_⟩
    have htop : (planeFamily 1 0 one_ne_zero s).filtration (p - 1) = ⊤ :=
      plane_filtration_top (by omega) (by omega)
    have hz : (fun t => φ (lineFrame i t)) = fun _ => 0 :=
      funext fun t => hφ _ (htop ▸ Submodule.mem_top)
    rw [hz]
    exact mfderiv_const
  · exact ⟨Set.univ, Filter.univ_mem, 0, emptyFrame, isHolomorphicFrame_empty _ hp1 hp0,
      fun s _ φ _ i => i.elim0⟩

/-- The family of elliptic curves `ℂ/(ℤτ + ℤ)` over `ℍ`: `H¹` with `V^{1,0}_τ = ℂ(τ, 1)`,
`V^{0,1}_τ = ℂ(τ̄, 1)` is a holomorphic family of Hodge structures of weight `1`
(Milne, *Introduction to Shimura Varieties*, p. 29). -/
theorem isHolomorphicFamily_ellipticFamily :
    IsHolomorphicFamily 𝓘(ℂ) (planeFamily 1 0 one_ne_zero) 1 :=
  isHolomorphicFamily_planeFamily zero_lt_one (add_zero 1)

/-- The family of elliptic curves `ℂ/(ℤτ + ℤ)` over `ℍ`, as a named family: `H¹` of type
`(1,0) + (0,1)` with `V^{1,0}_τ = ℂ(τ, 1)`. -/
def ellipticFamily : ℍ → HodgeStructure ℝ (Fin 2 → ℝ) :=
  planeFamily 1 0 one_ne_zero

/-- Milne's family of elliptic curves over `ℍ` (ISV, footnote 16, p. 29) is a holomorphic family
of Hodge structures of weight `1`: `isHolomorphicFamily_ellipticFamily` for the named family. -/
theorem isHolomorphicFamily_ellipticFamily' : IsHolomorphicFamily 𝓘(ℂ) ellipticFamily 1 :=
  isHolomorphicFamily_ellipticFamily

/-- Milne's family of elliptic curves over `ℍ` (ISV, footnote 16, p. 29) is a variation of Hodge
structures of the constant weight `1`: `isVariation_ellipticFamily` for the named family, with
the weight `Function.const ℍ 1`. -/
theorem isVariation_ellipticFamily' :
    IsVariation 𝓘(ℂ) ellipticFamily (Function.const ℍ 1) :=
  isVariation_ellipticFamily

/-- Some vector of a frame spanning `ℂ(c, 1)` is nonzero. -/
theorem exists_frame_ne_zero {d : ℕ} {v : Fin d → ℂ ⊗[ℝ] (Fin 2 → ℝ)} {c : ℂ}
    (hspan : Submodule.span ℂ (Set.range v) = ℂ ∙ planeEquiv.symm ![c, 1]) : Nonempty (Fin d) := by
  by_contra hd
  have : IsEmpty (Fin d) := not_nonempty_iff.1 hd
  rw [Set.range_eq_empty, Submodule.span_empty] at hspan
  exact planeEquiv_symm_ne_zero _ (Submodule.span_singleton_eq_bot.1 hspan.symm)

/-- Non-instance: the weight-zero family of type `(1,-1) + (-1,1)` with `V^{1,-1}_τ = ℂ(τ, 1)` is a
holomorphic family but not a variation, of any weight: `F¹ = F⁰ = ℂ(τ, 1)` and
`d(τ, 1)/dτ = (1, 0) ∉ F⁰`. -/
theorem isHolomorphicFamily_tiltFamily_and_not_isVariation :
    IsHolomorphicFamily 𝓘(ℂ) (planeFamily 1 (-1) (by norm_num)) 0 ∧
      ∀ n : ℍ → ℤ, ¬ IsVariation 𝓘(ℂ) (planeFamily 1 (-1) (by norm_num)) n := by
  refine ⟨isHolomorphicFamily_planeFamily (by norm_num) (by norm_num), fun n hV => ?_⟩
  obtain ⟨U, hU, d, e, hfr, htr⟩ := hV.griffiths 1 UpperHalfPlane.I
  set τ₀ : ℍ := UpperHalfPlane.I
  have hτ₀ : τ₀ ∈ U := mem_of_mem_nhds hU
  have hz : 0 < (τ₀ : ℂ).im := τ₀.im_pos
  have hF : ∀ τ : ℍ, (planeFamily 1 (-1) (by norm_num) τ).filtration 1 =
      ℂ ∙ planeEquiv.symm ![(τ : ℂ), 1] := fun τ =>
    plane_filtration_fst le_rfl (by norm_num)
  have hF0 : (planeFamily 1 (-1) (by norm_num) τ₀).filtration (1 - 1) =
      ℂ ∙ planeEquiv.symm ![(τ₀ : ℂ), 1] := plane_filtration_fst (by norm_num) (by norm_num)
  obtain ⟨hdiff, hli, hspan⟩ := hfr τ₀ hτ₀
  obtain ⟨i⟩ := exists_frame_ne_zero (hspan.trans (hF τ₀))
  have hmem : ∀ τ ∈ U, ∃ c : ℂ, c • planeEquiv.symm ![(τ : ℂ), 1] = e i τ := fun τ hτ => by
    obtain ⟨-, -, hs⟩ := hfr τ hτ
    have : e i τ ∈ Submodule.span ℂ (Set.range fun j => e j τ) := Submodule.subset_span ⟨i, rfl⟩
    rw [hs, hF] at this
    exact Submodule.mem_span_singleton.1 this
  let χ : ℂ ⊗[ℝ] (Fin 2 → ℝ) →ₗ[ℂ] ℂ :=
    (LinearMap.proj 0 - (τ₀ : ℂ) • LinearMap.proj 1) ∘ₗ planeEquiv.toLinearMap
  let ψ : ℂ ⊗[ℝ] (Fin 2 → ℝ) →ₗ[ℂ] ℂ := LinearMap.proj 1 ∘ₗ planeEquiv.toLinearMap
  have hχ : ∀ x, χ x = planeEquiv x 0 - (τ₀ : ℂ) * planeEquiv x 1 := fun x => rfl
  have hψ : ∀ x, ψ x = planeEquiv x 1 := fun x => rfl
  have hχψ : ∀ τ ∈ U, χ (e i τ) = ψ (e i τ) * ((τ : ℂ) - τ₀) := fun τ hτ => by
    obtain ⟨c, hc⟩ := hmem τ hτ
    rw [← hc, hχ, hψ, planeEquiv_smul_zero, planeEquiv_smul_one]
    ring
  have hkill : ∀ x ∈ (planeFamily 1 (-1) (by norm_num) τ₀).filtration (1 - 1), χ x = 0 := by
    intro x hx
    rw [hF0] at hx
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hx
    rw [hχ, planeEquiv_smul_zero, planeEquiv_smul_one]
    ring
  have h0 := htr τ₀ hτ₀ χ hkill i
  have hF' : HasMFDerivAt 𝓘(ℂ) 𝓘(ℂ) (fun t => χ (e i t))
      (UpperHalfPlane.ofComplex (τ₀ : ℂ)) 0 := by
    rw [UpperHalfPlane.ofComplex_apply, ← h0]
    exact (hdiff i χ).hasMFDerivAt
  have h2 := hF'.comp (τ₀ : ℂ) (UpperHalfPlane.mdifferentiableAt_ofComplex hz).hasMFDerivAt
  rw [ContinuousLinearMap.zero_comp, hasMFDerivAt_iff_hasFDerivAt] at h2
  have hg1 : DifferentiableAt ℂ ((fun t => ψ (e i t)) ∘ UpperHalfPlane.ofComplex) (τ₀ : ℂ) :=
    UpperHalfPlane.mdifferentiableAt_iff.1 (hdiff i ψ)
  have h2' : HasFDerivAt ((fun t => χ (e i t)) ∘ UpperHalfPlane.ofComplex) (0 : ℂ →L[ℂ] ℂ)
      (τ₀ : ℂ) := h2
  have hG : HasDerivAt (fun z => ((fun t => ψ (e i t)) ∘ UpperHalfPlane.ofComplex) z * (id z - τ₀))
      (((fun t => ψ (e i t)) ∘ UpperHalfPlane.ofComplex) τ₀) (τ₀ : ℂ) :=
    (hg1.hasDerivAt.mul ((hasDerivAt_id (τ₀ : ℂ)).sub
      (hasDerivAt_const (τ₀ : ℂ) (τ₀ : ℂ)))).congr_deriv (by simp)
  have hev : ((fun t => χ (e i t)) ∘ UpperHalfPlane.ofComplex) =ᶠ[𝓝 (τ₀ : ℂ)]
      fun z => ((fun t => ψ (e i t)) ∘ UpperHalfPlane.ofComplex) z * (id z - τ₀) := by
    have hU' : UpperHalfPlane.ofComplex ⁻¹' U ∈ 𝓝 (τ₀ : ℂ) :=
      (UpperHalfPlane.mdifferentiableAt_ofComplex hz).continuousAt.preimage_mem_nhds
        (by rwa [UpperHalfPlane.ofComplex_apply])
    filter_upwards [hU', UpperHalfPlane.eventuallyEq_coe_comp_ofComplex hz] with z hzU hzc
    simp only [Function.comp_apply, id_eq] at hzc ⊢
    rw [hχψ _ hzU, hzc]
  have huniq := h2'.unique ((hasDerivAt_iff_hasFDerivAt.1 hG).congr_of_eventuallyEq hev)
  have hval := DFunLike.congr_fun huniq (1 : ℂ)
  simp only [zero_apply, ContinuousLinearMap.toSpanSingleton_apply, one_smul,
    Function.comp_apply, UpperHalfPlane.ofComplex_apply] at hval
  obtain ⟨c, hc⟩ := hmem τ₀ hτ₀
  rw [← hc, hψ, planeEquiv_smul_one] at hval
  exact hli.ne_zero i (by rw [← hc, ← hval, zero_smul])

/-- `z ↦ z̄` is nowhere complex differentiable. -/
theorem not_differentiableAt_conj (z : ℂ) : ¬ DifferentiableAt ℂ (starRingEnd ℂ) z := by
  intro h
  have h1 := h.hasFDerivAt.restrictScalars ℝ
  have h2 : HasFDerivAt (fun w : ℂ => conjCLE w) (conjCLE : ℂ →L[ℝ] ℂ) z := conjCLE.hasFDerivAt
  simp only [conjCLE_apply] at h2
  have h3 := h1.unique h2
  have hI := DFunLike.congr_fun h3 I
  have h1' := DFunLike.congr_fun h3 1
  simp only [ContinuousLinearMap.coe_restrictScalars', ContinuousLinearEquiv.coe_coe,
    conjCLE_apply, conj_I, map_one] at hI h1'
  have hlin : fderiv ℂ (starRingEnd ℂ) z I = I * fderiv ℂ (starRingEnd ℂ) z 1 := by
    rw [← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
  rw [hI, h1', mul_one] at hlin
  have := congrArg Complex.im hlin
  norm_num at this

/-- Non-instance (Milne's weight `-1` family, type `(-1,0) + (0,-1)`, `V^{-1,0}_τ = ℂ(τ, 1)`): a
continuous family that is not holomorphic, since `F⁰_τ = V^{0,-1}_τ = ℂ(τ̄, 1)`. -/
theorem isContinuousFamily_milneFamily_and_not_isHolomorphicFamily :
    IsContinuousFamily (planeFamily (-1) 0 (by norm_num)) (-1) ∧
      ¬ IsHolomorphicFamily 𝓘(ℂ) (planeFamily (-1) 0 (by norm_num)) (-1) := by
  refine ⟨isContinuousFamily_planeFamily _ (by norm_num), fun hH => ?_⟩
  obtain ⟨d, hd⟩ := hH.exists_holomorphicFrame 0
  set τ₀ : ℍ := UpperHalfPlane.I
  obtain ⟨U, hU, e, hfr⟩ := hd τ₀
  have hτ₀ : τ₀ ∈ U := mem_of_mem_nhds hU
  have hz : 0 < (τ₀ : ℂ).im := τ₀.im_pos
  have hF : ∀ τ : ℍ, (planeFamily (-1) 0 (by norm_num) τ).filtration 0 =
      ℂ ∙ planeEquiv.symm ![conj (τ : ℂ), 1] := fun τ =>
    plane_filtration_snd (by norm_num) le_rfl
  obtain ⟨hdiff, hli, hspan⟩ := hfr τ₀ hτ₀
  obtain ⟨i⟩ := exists_frame_ne_zero (hspan.trans (hF τ₀))
  have hmem : ∀ τ ∈ U, ∃ c : ℂ, c • planeEquiv.symm ![conj (τ : ℂ), 1] = e i τ :=
    fun τ hτ => by
      obtain ⟨-, -, hs⟩ := hfr τ hτ
      have : e i τ ∈ Submodule.span ℂ (Set.range fun j => e j τ) :=
        Submodule.subset_span ⟨i, rfl⟩
      rw [hs, hF] at this
      exact Submodule.mem_span_singleton.1 this
  let ψ₀ : ℂ ⊗[ℝ] (Fin 2 → ℝ) →ₗ[ℂ] ℂ := LinearMap.proj 0 ∘ₗ planeEquiv.toLinearMap
  let ψ₁ : ℂ ⊗[ℝ] (Fin 2 → ℝ) →ₗ[ℂ] ℂ := LinearMap.proj 1 ∘ₗ planeEquiv.toLinearMap
  have hψ₀ : ∀ x, ψ₀ x = planeEquiv x 0 := fun x => rfl
  have hψ₁ : ∀ x, ψ₁ x = planeEquiv x 1 := fun x => rfl
  have hg0 : DifferentiableAt ℂ ((fun t => ψ₀ (e i t)) ∘ UpperHalfPlane.ofComplex) (τ₀ : ℂ) :=
    UpperHalfPlane.mdifferentiableAt_iff.1 (hdiff i ψ₀)
  have hg1 : DifferentiableAt ℂ ((fun t => ψ₁ (e i t)) ∘ UpperHalfPlane.ofComplex) (τ₀ : ℂ) :=
    UpperHalfPlane.mdifferentiableAt_iff.1 (hdiff i ψ₁)
  have hne : ((fun t => ψ₁ (e i t)) ∘ UpperHalfPlane.ofComplex) (τ₀ : ℂ) ≠ 0 := by
    obtain ⟨c, hc⟩ := hmem τ₀ hτ₀
    rw [Function.comp_apply, UpperHalfPlane.ofComplex_apply, ← hc, hψ₁, planeEquiv_smul_one]
    rintro rfl
    exact hli.ne_zero i (by rw [← hc, zero_smul])
  have hev : (starRingEnd ℂ : ℂ → ℂ) =ᶠ[𝓝 (τ₀ : ℂ)] fun z =>
      ((fun t => ψ₀ (e i t)) ∘ UpperHalfPlane.ofComplex) z /
        ((fun t => ψ₁ (e i t)) ∘ UpperHalfPlane.ofComplex) z := by
    have hU' : UpperHalfPlane.ofComplex ⁻¹' U ∈ 𝓝 (τ₀ : ℂ) :=
      (UpperHalfPlane.mdifferentiableAt_ofComplex hz).continuousAt.preimage_mem_nhds
        (by rwa [UpperHalfPlane.ofComplex_apply])
    filter_upwards [hU', UpperHalfPlane.eventuallyEq_coe_comp_ofComplex hz,
      hg1.continuousAt.eventually_ne hne] with z hzU hzc hz1
    obtain ⟨c, hc⟩ := hmem _ hzU
    simp only [Function.comp_apply, id_eq] at hzc hz1 ⊢
    rw [← hc, hψ₁, planeEquiv_smul_one] at hz1
    rw [← hc, hψ₀, hψ₁, planeEquiv_smul_zero, planeEquiv_smul_one, hzc, eq_div_iff hz1]
    ring
  exact not_differentiableAt_conj _ ((hg0.div hg1 hne).congr_of_eventuallyEq hev)

/-- The family on `ℍ ⊔ ℍ` of type `(0,0)` on the first copy and the constant structure of type
`(1,-1) + (-1,1)` with `V^{1,-1} = ℂ(i, 1)` on the second: weight `0` on both copies, but
`dim V^{0,0}` is `2` on one and `0` on the other. -/
def twoComp : ℍ ⊕ ℍ → HodgeStructure ℝ (Fin 2 → ℝ) :=
  Sum.elim (fun _ => pureOfType ℝ (Fin 2 → ℝ) 0)
    fun _ => planeFamily 1 (-1) (by norm_num) UpperHalfPlane.I

theorem isLocallyConstant_twoComp : IsLocallyConstant twoComp := by
  rw [IsLocallyConstant.iff_eventually_eq]
  rintro (x | x)
  · filter_upwards [isOpen_range_inl.mem_nhds ⟨x, rfl⟩] with y ⟨z, hz⟩
    subst hz
    rfl
  · filter_upwards [isOpen_range_inr.mem_nhds ⟨x, rfl⟩] with y ⟨z, hz⟩
    subst hz
    rfl

theorem twoComp_isOfWeight (s : ℍ ⊕ ℍ) : (twoComp s).IsOfWeight 0 := by
  rcases s with x | x
  · refine eq_top_iff.2 fun v _ => ?_
    simp only [HodgeStructure.weightComponent, Submodule.mem_comap,
      Submodule.restrictScalars_mem, TensorProduct.mk_apply]
    exact Submodule.mem_iSup_of_mem (0, 0) (Submodule.mem_iSup_of_mem (show (0 : ℤ) + 0 = 0 by rfl)
      (by simp [twoComp, pureOfType]))
  · rw [show (0 : ℤ) = 1 + -1 by norm_num]
    exact (plane_isOfWeight :
      (planeFamily 1 (-1) (by norm_num) UpperHalfPlane.I).IsOfWeight (1 + -1))

/-- Milne's non-connected clause (ISV p. 29: a variation of Hodge structures on a nonconnected
manifold is one on each connected component): `twoComp` on `ℍ ⊔ ℍ` is constant on each component,
so a variation of weight `0`, though its Hodge numbers differ between the two components, so it is
a variation of no single weight and Hodge numbers (`IsVariationOfWeight`). -/
theorem isVariation_twoComp :
    IsVariation 𝓘(ℂ) twoComp (fun _ => 0) ∧ ∀ n : ℤ, ¬ IsVariationOfWeight 𝓘(ℂ) twoComp n := by
  refine ⟨isVariation_of_isLocallyConstant isLocallyConstant_twoComp (IsLocallyConstant.const 0)
    twoComp_isOfWeight, fun n hV => ?_⟩
  obtain ⟨d, hd⟩ := hV.1.toIsContinuousFamily.exists_local_frame (0, 0)
  obtain ⟨U, hU, e, -, hfr⟩ := hd (Sum.inr UpperHalfPlane.I)
  obtain ⟨hli, hsp⟩ := hfr _ (mem_of_mem_nhds hU)
  have hbot : (twoComp (Sum.inr UpperHalfPlane.I)).component (0, 0) = ⊥ := by
    unfold twoComp
    exact planeComponent_of_ne (a := 1) (b := -1) (τ := (UpperHalfPlane.I : ℂ)) (pq := (0, 0))
      (by decide) (by decide)
  have hd0 : d = 0 := by
    by_contra hne
    have i : Fin d := ⟨0, Nat.pos_of_ne_zero hne⟩
    have hmem : e i (Sum.inr UpperHalfPlane.I) ∈ Submodule.span ℂ
        (Set.range fun j => e j (Sum.inr UpperHalfPlane.I)) := Submodule.subset_span ⟨i, rfl⟩
    rw [hsp, hbot, Submodule.mem_bot] at hmem
    exact hli.ne_zero i hmem
  subst hd0
  obtain ⟨U', hU', e', -, hfr'⟩ := hd (Sum.inl UpperHalfPlane.I)
  obtain ⟨-, hsp'⟩ := hfr' _ (mem_of_mem_nhds hU')
  rw [Set.range_eq_empty, Submodule.span_empty] at hsp'
  have htop : (twoComp (Sum.inl UpperHalfPlane.I)).component (0, 0) = ⊤ := by
    simp [twoComp, pureOfType]
  rw [htop] at hsp'
  exact planeEquiv_symm_ne_zero 0 ((Submodule.mem_bot ℂ).1 (hsp' ▸ Submodule.mem_top))

/-- On the plane structure at `τ = x + iy` (`V^{1,0} = ℂ(τ, 1)`) the Weil operator is
`(v₀, v₁) ↦ ((-x v₀ + |τ|² v₁) / y, (-v₀ + x v₁) / y)` (at `τ = i`: `plane_I_hodgeAction_I`). -/
theorem plane_hodgeAction_I {τ : ℂ} (hτ : τ.im ≠ 0) (x : ℂ ⊗[ℝ] (Fin 2 → ℝ)) :
    planeEquiv (((plane 1 0 one_ne_zero τ hτ).hodgeAction
      (Units.mk0 Complex.I Complex.I_ne_zero) : Module.End ℂ _) x) =
      ![(-τ.re * planeEquiv x 0 + (τ.re ^ 2 + τ.im ^ 2) * planeEquiv x 1) / τ.im,
        (-planeEquiv x 0 + τ.re * planeEquiv x 1) / τ.im] := by
  have hx : x ∈ (ℂ ∙ planeEquiv.symm ![τ, 1]) ⊔ (ℂ ∙ planeEquiv.symm ![conj τ, 1]) :=
    (isCompl_planeLines hτ).sup_eq_top ▸ Submodule.mem_top
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 hx
  have hy' : y ∈ (plane 1 0 one_ne_zero τ hτ).component (1, 0) := by
    rwa [plane_component, planeComponent_fst]
  have hz' : z ∈ (plane 1 0 one_ne_zero τ hτ).component (0, 1) := by
    rwa [plane_component, planeComponent_snd one_ne_zero]
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hy
  obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.1 hz
  rw [map_add, hodgeAction_apply_of_mem _ _ hy', hodgeAction_apply_of_mem _ _ hz']
  have him : (τ.im : ℂ) ≠ 0 := by exact_mod_cast hτ
  have hre : τ = τ.re + τ.im * Complex.I := (Complex.re_add_im τ).symm
  have hconj : conj τ = τ.re - τ.im * Complex.I := by
    apply Complex.ext <;> simp
  funext i
  simp only [map_add, map_smul, LinearEquiv.apply_symm_apply, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul]
  fin_cases i <;> simp [Complex.conj_I]
  all_goals
    rw [hconj, eq_div_iff him]
    generalize τ.re = x at hre him ⊢
    generalize τ.im = y at hre him ⊢
    subst hre
    first | ring1 | linear_combination (-(a + b) * (y : ℂ) ^ 2) * Complex.I_sq

/-- The plane structure of type `(1,0) + (0,1)` has the Hodge numbers of an elliptic curve. -/
theorem plane_rank_component {τ : ℂ} (hτ : τ.im ≠ 0) (pq : ℤ × ℤ) :
    Module.rank ℂ ((plane 1 0 one_ne_zero τ hτ).component pq) =
      ((if pq = (1, 0) ∨ pq = (0, 1) then 1 else 0 : ℕ) : Cardinal) := by
  rw [plane_component]
  by_cases h1 : pq = (1, 0)
  · rw [h1, planeComponent_fst, if_pos (Or.inl rfl), ← Module.finrank_eq_rank,
      finrank_span_singleton (planeEquiv_symm_ne_zero _)]
  by_cases h2 : pq = (0, 1)
  · rw [h2, planeComponent_snd one_ne_zero, if_pos (Or.inr rfl),
      ← Module.finrank_eq_rank,
      finrank_span_singleton (planeEquiv_symm_ne_zero _)]
  · rw [planeComponent_of_ne h1 h2, if_neg (by tauto), rank_bot]
    simp

/-- `-ω` polarizes the plane structure at every `τ` with `Im τ > 0` in weight `1`:
`ψ(v, Cv) = ((v₀ - x v₁)² + y² v₁²) / y` for real `v`. -/
theorem plane_isPolarization {τ : ℂ} (hτ : 0 < τ.im) :
    (plane 1 0 one_ne_zero τ hτ.ne').IsPolarization 1 planeForm := by
  refine ⟨fun p q p' q' x y hpq hpq' hx hy hne => ?_, fun x _ y _ => ?_, fun x _ hx hx0 => ?_⟩
  ·
    rw [plane_component] at hx hy
    have key : ∀ w : ℂ ⊗[ℝ] (Fin 2 → ℝ), x ∈ ℂ ∙ w → y ∈ ℂ ∙ w →
        planeForm.baseChange ℂ x y = 0 := fun w hxw hyw => by
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hxw
      obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.1 hyw
      rw [planeForm_baseChange]
      simp
      ring
    by_cases h1 : (p, q) = (1, 0) <;> by_cases h2 : (p, q) = (0, 1) <;>
      by_cases h1' : (p', q') = (1, 0) <;> by_cases h2' : (p', q') = (0, 1)
    all_goals first
      | (obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h1; obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h1'
         rw [planeComponent_fst] at hx hy; exact key _ hx hy)
      | (obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h2; obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h2'
         rw [planeComponent_snd one_ne_zero] at hx hy; exact key _ hx hy)
      | (obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h1; obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h2'
         norm_num at hne)
      | (obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h2; obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h1'
         norm_num at hne)
      | (rw [planeComponent_of_ne h1 h2, Submodule.mem_bot] at hx; rw [hx]; simp)
      | (rw [planeComponent_of_ne h1' h2', Submodule.mem_bot] at hy; rw [hy]; simp)
  · rw [planeForm_baseChange, planeForm_baseChange, plane_hodgeAction_I, plane_hodgeAction_I]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  · have hre : ∀ i, planeEquiv x i = ((planeEquiv x i).re : ℂ) := fun i => by
      have := planeEquiv_complexConj x i
      rw [hx] at this
      exact (Complex.conj_eq_iff_re.1 this.symm).symm
    rw [planeForm_baseChange, plane_hodgeAction_I]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [hre 0, hre 1]
    have hne : (planeEquiv x 0).re ≠ 0 ∨ (planeEquiv x 1).re ≠ 0 := by
      by_contra hc
      push Not at hc
      refine hx0 (planeEquiv.injective (funext fun i => ?_))
      have hi : (planeEquiv x i).re = 0 := by
        fin_cases i
        exacts [hc.1, hc.2]
      rw [map_zero, Pi.zero_apply, hre i, hi, Complex.ofReal_zero]
    generalize (planeEquiv x 0).re = u at hne
    generalize (planeEquiv x 1).re = v at hne
    have hy : τ.im ≠ 0 := hτ.ne'
    have heq : (v : ℂ) * ((-τ.re * u + (τ.re ^ 2 + τ.im ^ 2) * v) / τ.im) -
        u * ((-u + τ.re * v) / τ.im) =
          (((u - τ.re * v) ^ 2 + τ.im ^ 2 * v ^ 2) / τ.im : ℝ) := by
      push_cast
      field_simp
      ring
    rw [heq, Complex.ofReal_im, Complex.ofReal_re]
    refine ⟨rfl, div_pos ?_ hτ⟩
    rcases eq_or_ne v 0 with hv | hv
    · subst hv
      have hu : u ≠ 0 := hne.resolve_right (by simp)
      simpa using pow_pos (abs_pos.2 hu) 2 |>.trans_eq (sq_abs u)
    · have := mul_pos (pow_pos hτ 2) (pow_pos (abs_pos.2 hv) 2)
      rw [sq_abs] at this
      positivity

/-- Instance (`S(d, T)` contains the elliptic family): for `d(1,0) = d(0,1) = 1` and `t₀ = -ω`,
every `h_τ` (`V^{1,0}_τ = ℂ(τ, 1)`, `τ ∈ ℍ`) lies in `S(d, ∅)`. -/
theorem planeFamily_mem_parameterSpace (τ : ℍ) :
    planeFamily 1 0 one_ne_zero τ ∈
      parameterSpace 1 (fun pq => if pq = (1, 0) ∨ pq = (0, 1) then 1 else 0) ∅ planeForm :=
  ⟨by simpa using (plane_isOfWeight : (planeFamily 1 0 one_ne_zero τ).IsOfWeight (1 + 0)),
    plane_rank_component _, fun _ h => h.elim, plane_isPolarization τ.im_pos⟩

/-- Characterisation (the topology of `S(d, T)` on a concrete family): the elliptic family
`τ ↦ h_τ` is continuous from `ℍ` into `S(d, ∅)`, `d(1,0) = d(0,1) = 1`, `t₀ = -ω`, with the topology
induced from `∏_{p,q} G_{d(p,q)}(V(ℂ))`: its frames `(τ, 1)`, `(τ̄, 1)` move continuously. -/
theorem continuous_planeFamily_parameterSpace :
    Continuous fun τ : ℍ => (⟨planeFamily 1 0 one_ne_zero τ, planeFamily_mem_parameterSpace τ⟩ :
      parameterSpace 1 (fun pq => if pq = (1, 0) ∨ pq = (0, 1) then 1 else 0) ∅ planeForm) := by
  let _ : TopologicalSpace (ℂ ⊗[ℝ] (Fin 2 → ℝ)) := moduleTopology ℂ _
  have : IsModuleTopology ℂ (ℂ ⊗[ℝ] (Fin 2 → ℝ)) := ⟨rfl⟩
  have : ContinuousAdd (ℂ ⊗[ℝ] (Fin 2 → ℝ)) := IsModuleTopology.toContinuousAdd ℂ _
  have hcont : Continuous (planeEquiv.symm.toLinearMap) :=
    IsModuleTopology.continuous_of_linearMap _
  have line : ∀ f : ℍ → ℂ, Continuous f →
      @Continuous ℍ _ _ (Submodule.grassmannTopology ℂ 1)
        fun τ => ℂ ∙ planeEquiv.symm (![f τ, 1] : Fin 2 → ℂ) := by
    intro f hf
    let _ : TopologicalSpace (Submodule ℂ (ℂ ⊗[ℝ] (Fin 2 → ℝ))) := Submodule.grassmannTopology ℂ 1
    have hfr : Continuous fun τ => planeEquiv.symm (![f τ, 1] : Fin 2 → ℂ) := by
      refine hcont.comp (continuous_pi fun i => ?_)
      fin_cases i
      · exact hf
      · exact continuous_const
    have hst : Continuous fun τ : ℍ => (⟨fun _ : Fin 1 => planeEquiv.symm (![f τ, 1] : Fin 2 → ℂ),
        linearIndependent_unique_iff.2 (planeEquiv_symm_ne_zero _)⟩ :
          {e : Fin 1 → ℂ ⊗[ℝ] (Fin 2 → ℝ) // LinearIndependent ℂ e}) :=
      (continuous_pi fun _ => hfr).subtype_mk _
    refine (continuous_coinduced_rng.comp hst).congr fun τ => ?_
    simp only [Function.comp_apply, Set.range_const]
  refine continuous_induced_rng.2 (continuous_pi (T := fun pq =>
    @Submodule.grassmannTopology ℂ _ _ _ _ (moduleTopology ℂ (ℂ ⊗[ℝ] (Fin 2 → ℝ)))
      (if pq = (1, 0) ∨ pq = (0, 1) then 1 else 0)) fun pq => ?_)
  by_cases h1 : pq = (1, 0)
  · subst h1
    simpa [planeFamily, plane_component, planeComponent_fst] using
      line _ UpperHalfPlane.continuous_coe
  by_cases h2 : pq = (0, 1)
  · subst h2
    simpa [planeFamily, plane_component, planeComponent_snd] using
      line _ (continuous_conj.comp UpperHalfPlane.continuous_coe)
  · simp only [Function.comp_apply, planeFamily, plane_component, planeComponent_of_ne h1 h2]
    exact @continuous_const _ _ _ (@Submodule.grassmannTopology ℂ _ _ _ _ (moduleTopology ℂ _) _) _

end UpperHalfPlane

section Agreement

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℂ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]

/-- A map into `∏ᵢ Fᵢ` is differentiable at `s₀` if every coordinate is. -/
theorem mdifferentiableAt_pi_of_forall {ι : Type*} [Fintype ι] {F : ι → Type*}
    [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℂ (F i)] {f : S → ∀ i, F i} {s₀ : S}
    (hf : ∀ i, MDifferentiableAt I 𝓘(ℂ, F i) (fun s => f s i) s₀) :
    MDifferentiableAt I 𝓘(ℂ, ∀ i, F i) f s₀ := by
  simp only [mdifferentiableAt_iff] at hf ⊢
  exact ⟨continuousAt_pi.2 fun i => (hf i).1, differentiableWithinAt_pi.2 fun i => (hf i).2⟩

/-- `F^p ⊆ F^{p-1}`. -/
theorem filtration_le_filtration_sub_one (h : HodgeStructure ℝ V) (p : ℤ) :
    h.filtration p ≤ h.filtration (p - 1) :=
  iSup₂_le fun pq hpq => le_iSup₂_of_le pq (by omega) le_rfl

/-- A linearly independent family `v₁, …, v_d` has dual functionals `ψⱼ(vᵢ) = δᵢⱼ`. -/
theorem exists_dual_of_linearIndependent {d : ℕ} {v : Fin d → ℂ ⊗[ℝ] V}
    (hv : LinearIndependent ℂ v) :
    ∃ ψ : Fin d → (ℂ ⊗[ℝ] V →ₗ[ℂ] ℂ), ∀ i j, ψ j (v i) = if i = j then 1 else 0 := by
  have key : ∀ j, ∃ g : ℂ ⊗[ℝ] V →ₗ[ℂ] ℂ, g ∘ₗ (Submodule.span ℂ (Set.range v)).subtype =
      (Module.Basis.span hv).coord j := fun j => LinearMap.exists_extend _
  choose ψ hψ using key
  refine ⟨ψ, fun i j => ?_⟩
  have := congrArg (fun g => g (Module.Basis.span hv i)) (hψ j)
  simp only [LinearMap.comp_apply, Submodule.subtype_apply, Module.Basis.coord_apply,
    Module.Basis.repr_self] at this
  rw [Module.Basis.span_apply] at this
  rw [this, Finsupp.single_apply]

/-- Frame form ⇒ section form: write a section `e` of `F^p` in a transversal holomorphic frame,
`e = Σ cᵢ eᵢ` with `c = A⁻¹(ψⱼ ∘ e)`, `A = (ψⱼ ∘ eᵢ)` invertible near `s₀`, and apply Leibniz:
`d(φ ∘ e)_{s₀} = Σ (dcᵢ · φ(eᵢ(s₀)) + cᵢ(s₀) · d(φ ∘ eᵢ)_{s₀}) = 0`. -/
theorem isGriffithsTransversal_of_isVariation {h : S → HodgeStructure ℝ V} {n : S → ℤ}
    (hV : IsVariation I h n) : IsGriffithsTransversal I h := by
  intro p s₀ e he hediff φ hφ
  obtain ⟨U, hU, d, f, hfr, htr⟩ := hV.griffiths p s₀
  have hs₀ : s₀ ∈ U := mem_of_mem_nhds hU
  obtain ⟨hfd, hli, hspan₀⟩ := hfr s₀ hs₀
  obtain ⟨ψ, hψ⟩ := exists_dual_of_linearIndependent hli
  let Φ : (Fin d → Fin d → ℂ) →L[ℂ] ((Fin d → ℂ) →L[ℂ] (Fin d → ℂ)) :=
    LinearMap.toContinuousLinearMap (LinearMap.toContinuousLinearMap.toLinearMap ∘ₗ
      Matrix.toLin'.toLinearMap ∘ₗ (Matrix.ofLinearEquiv ℂ).toLinearMap)
  have hΦ : ∀ M c j, Φ M c j = ∑ i, M j i * c i := fun M c j => by
    simp [Φ, Matrix.mulVec, dotProduct]
  let L : S → (Fin d → ℂ) →L[ℂ] (Fin d → ℂ) := fun s => Φ fun j i => ψ j (f i s)
  have hL₀ : L s₀ = 1 := ContinuousLinearMap.ext fun c => funext fun j => by
    simp [L, hΦ, hψ]
  have hL : MDifferentiableAt I 𝓘(ℂ, (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)) L s₀ :=
    DifferentiableAt.comp_mdifferentiableAt Φ.differentiableAt
      (mdifferentiableAt_pi_of_forall fun j => mdifferentiableAt_pi_of_forall fun i => hfd i (ψ j))
  have hunit : ∀ᶠ s in 𝓝 s₀, IsUnit (L s) :=
    hL.continuousAt.preimage_mem_nhds (Units.isOpen.mem_nhds (by rw [hL₀]; exact isUnit_one))
  let C : S → Fin d → ℂ := fun s => Ring.inverse (L s) fun j => ψ j (e s)
  have hC : MDifferentiableAt I 𝓘(ℂ, Fin d → ℂ) C s₀ :=
    MDifferentiableAt.clm_apply
      ((differentiableAt_inverse (by rw [hL₀]; exact isUnit_one)).comp_mdifferentiableAt hL)
      (mdifferentiableAt_pi_of_forall fun j => hediff (ψ j))
  have hev : (fun s => φ (e s)) =ᶠ[𝓝 s₀] ∑ i, fun s => C s i * φ (f i s) := by
    filter_upwards [he, hU, hunit] with s hs hsU hsu
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 ((hfr s hsU).2.2 ▸ hs)
    have hLc : (fun j => ψ j (e s)) = L s c := funext fun j => by
      simp only [L, hΦ, ← hc, map_sum, map_smul, smul_eq_mul, mul_comm]
    have hCc : C s = c := by
      change Ring.inverse (L s) _ = c
      rw [hLc]
      exact congrArg (fun T : (Fin d → ℂ) →L[ℂ] (Fin d → ℂ) => T c)
        (Ring.inverse_mul_cancel _ hsu)
    rw [Finset.sum_apply, hCc, ← hc, map_sum]
    simp only [map_smul, smul_eq_mul]
  have hterm : ∀ i ∈ Finset.univ, HasMFDerivAt I 𝓘(ℂ) (fun s => C s i * φ (f i s)) s₀ 0 := by
    intro i _
    have h1 : HasMFDerivAt I 𝓘(ℂ) (fun s => C s i) s₀ (mfderiv I 𝓘(ℂ) (fun s => C s i) s₀) :=
      (DifferentiableAt.comp_mdifferentiableAt
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d => ℂ) i).differentiableAt
        hC).hasMFDerivAt
    have h2 : HasMFDerivAt I 𝓘(ℂ) (fun s => φ (f i s)) s₀ 0 := by
      rw [← htr s₀ hs₀ φ hφ i]
      exact (hfd i φ).hasMFDerivAt
    have h0 : φ (f i s₀) = 0 := hφ _ (filtration_le_filtration_sub_one _ p
      (hspan₀ ▸ Submodule.subset_span ⟨i, rfl⟩))
    refine (h1.mul h2).congr_mfderiv ?_
    have key : ∀ (a : ℂ) (D : E →L[ℂ] ℂ), a • (0 : E →L[ℂ] ℂ) + (0 : ℂ) • D = 0 := by
      intro a D; ext v; simp
    rw [h0]
    exact key _ _
  have hsum : HasMFDerivAt I 𝓘(ℂ) (∑ i, fun s => C s i * φ (f i s)) s₀ 0 := by
    refine (HasMFDerivAt.sum hterm).congr_mfderiv ?_
    change ∑ _i : Fin d, (0 : E →L[ℂ] ℂ) = 0
    exact Finset.sum_const_zero
  exact (hsum.congr_of_eventuallyEq hev).mfderiv

/-- Section form ⇒ frame form: every holomorphic frame of `F^p` on an open set is a family of
sections differentiable at each of its points. -/
theorem isVariation_of_isGriffithsTransversal {h : S → HodgeStructure ℝ V} {n : ℤ}
    (hH : IsHolomorphicFamily I h n) (hG : IsGriffithsTransversal I h) :
    IsVariation I h fun _ => n := by
  refine hH.isVariation fun p s₀ => ?_
  obtain ⟨d, hd⟩ := hH.exists_holomorphicFrame p
  obtain ⟨U, hU, e, hfr⟩ := hd s₀
  refine ⟨interior U, interior_mem_nhds.2 hU, d, e, fun s hs => hfr s (interior_subset hs),
    fun s hs φ hφ i => hG p s (e i) ?_ (fun ψ => (hfr s (interior_subset hs)).1 i ψ) φ hφ⟩
  filter_upwards [isOpen_interior.mem_nhds hs] with t ht
  rw [← (hfr t (interior_subset ht)).2.2]
  exact Submodule.subset_span ⟨i, rfl⟩

/-- Agreement (with `HodgeStructure.IsGriffithsTransversal`, node nt-def-griffiths-transversality):
the frame form of Griffiths transversality in `IsVariation` is the library's section form, so a
variation of Hodge structures of weight `n` is a holomorphic family that is Griffiths
transversal. -/
theorem isVariationOfWeight_iff (I : ModelWithCorners ℂ E H) (h : S → HodgeStructure ℝ V)
    (n : ℤ) : IsVariationOfWeight I h n ↔ IsHolomorphicFamily I h n ∧ IsGriffithsTransversal I h :=
  ⟨fun hV => ⟨hV.1, isGriffithsTransversal_of_isVariation hV.2⟩,
    fun hHG => ⟨hHG.1, isVariation_of_isGriffithsTransversal hHG.1 hHG.2⟩⟩

/-- On a preconnected `S`, local frames of `W_s` of locally chosen size have one size: the size
is `dim W_s`, which is locally constant, hence constant. -/
theorem exists_frame_size_of_preconnectedSpace [PreconnectedSpace S] {X : Type*}
    [AddCommGroup X] [Module ℂ X] (W : S → Submodule ℂ X)
    (P : (d : ℕ) → Set S → (Fin d → S → X) → Prop)
    (hP : ∀ d U e, P d U e → ∀ s ∈ U, LinearIndependent ℂ (fun i => e i s) ∧
      Submodule.span ℂ (Set.range fun i => e i s) = W s)
    (hloc : ∀ s₀, ∃ d, ∃ U ∈ 𝓝 s₀, ∃ e, P d U e) :
    ∃ d, ∀ s₀, ∃ U ∈ 𝓝 s₀, ∃ e, P d U e := by
  have hD : ∀ d U e, P d U e → ∀ s ∈ U, Module.finrank ℂ (W s) = d := by
    intro d U e hPe s hs
    obtain ⟨hli, hsp⟩ := hP d U e hPe s hs
    rw [← hsp, finrank_span_eq_card hli, Fintype.card_fin]
  have hlc : IsLocallyConstant fun s => Module.finrank ℂ (W s) := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    obtain ⟨d, U, hU, e, hPe⟩ := hloc x
    filter_upwards [hU] with y hy
    rw [hD d U e hPe y hy, hD d U e hPe x (mem_of_mem_nhds hU)]
  rcases isEmpty_or_nonempty S with hS | ⟨⟨s₁⟩⟩
  · exact ⟨0, fun s₀ => isEmptyElim s₀⟩
  refine ⟨Module.finrank ℂ (W s₁), fun s₀ => ?_⟩
  obtain ⟨d, U, hU, e, hPe⟩ := hloc s₀
  have hd : d = Module.finrank ℂ (W s₁) := by
    rw [← hlc.apply_eq_of_preconnectedSpace s₀ s₁, hD d U e hPe s₀ (mem_of_mem_nhds hU)]
  subst hd
  exact ⟨U, hU, e, hPe⟩

/-- Agreement (the connected case): on a preconnected `S` a variation of Hodge structures has one
weight `m` and is a variation of weight `m` in the fixed-weight sense, with one set of Hodge
numbers on `S`; conversely every `IsVariationOfWeight` is a variation. -/
theorem isVariation_iff_isVariationOfWeight [PreconnectedSpace S] (I : ModelWithCorners ℂ E H)
    (h : S → HodgeStructure ℝ V) (n : S → ℤ) :
    IsVariation I h n ↔ ∃ m : ℤ, n = (fun _ => m) ∧ IsVariationOfWeight I h m := by
  refine ⟨fun hV => ?_, fun ⟨m, hn, hV⟩ => by subst hn; exact hV.2⟩
  have hm : ∃ m : ℤ, n = fun _ => m := by
    rcases isEmpty_or_nonempty S with hS | ⟨⟨s₁⟩⟩
    · exact ⟨0, funext fun s => isEmptyElim s⟩
    · exact ⟨n s₁, funext fun s => hV.isLocallyConstant.apply_eq_of_preconnectedSpace s s₁⟩
  obtain ⟨m, rfl⟩ := hm
  refine ⟨m, rfl, ⟨⟨hV.isOfWeight, fun pq => ?_⟩, fun p => ?_⟩, hV⟩
  · exact exists_frame_size_of_preconnectedSpace (fun s => (h s).component pq) _
      (fun _ _ _ hPe => hPe.2) (hV.exists_local_frame pq)
  · refine exists_frame_size_of_preconnectedSpace (fun s => (h s).filtration p)
      (fun d U e => IsHolomorphicFrame I h p U e) (fun _ _ _ hPe s hs => (hPe s hs).2)
      fun s₀ => ?_
    obtain ⟨U, hU, d, e, hfr, -⟩ := hV.griffiths p s₀
    exact ⟨d, U, hU, e, hfr⟩

end Agreement

end HodgeStructure
