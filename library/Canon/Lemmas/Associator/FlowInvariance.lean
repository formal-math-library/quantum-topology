import Canon.Lemmas.Associator.PentagonDerivation
import Canon.Lemmas.Associator.TwistedFlow

/-!
# The flow of an infinitesimal symmetry on Drinfeld associators

An infinitesimal symmetry `ψ` of degree `n` moves a Drinfeld associator `Φ` to another one with
the same terms of degree less than `n`, whose term of degree `n` is moved by `ψ`: this is the
unipotent action of the graded Grothendieck–Teichmüller group.

## Main statements

* `Associator.IsInfinitesimalSymmetry.exists_isDrinfeldAssociator_add`.
-/

open TensorProduct PowerSeries

attribute [local instance] LieRing.ofAssociativeRing

namespace Associator.IsInfinitesimalSymmetry

variable {k : Type*} [CommRing k] {n : ℕ} {ψ : FreeAlgebra k (Fin 2)}

/-- The values at the variables of the derivation of `ψ`: `A ↦ [ψ, A]`, `B ↦ 0`. -/
noncomputable def twistValue (ψ : FreeAlgebra k (Fin 2)) : Fin 2 → FreeAlgebra k (Fin 2) :=
  ![⁅ψ, FreeAlgebra.ι k 0⁆, 0]

/-- The derivation of `ψ` obeys the Leibniz rule. -/
theorem derivation_twistValue_mul (ψ x y : FreeAlgebra k (Fin 2)) :
    FreeAlgebra.derivation (twistValue ψ) (x * y) =
      FreeAlgebra.derivation (twistValue ψ) x * y +
        x * FreeAlgebra.derivation (twistValue ψ) y := by
  rw [FreeAlgebra.derivation_mul, add_comm]

/-- The operator of the flow of `ψ` raises the degree by `n`. -/
theorem twist_mem_gradedPart (h : IsInfinitesimalSymmetry n ψ) {d : ℕ}
    {x : FreeAlgebra k (Fin 2)} (hx : x ∈ FreeAlgebra.gradedPart k (Fin 2) d) :
    twist (FreeAlgebra.derivation (twistValue ψ)) ψ 0 x ∈
      FreeAlgebra.gradedPart k (Fin 2) (d + n) := by
  have hval : ∀ i, twistValue ψ i ∈ FreeAlgebra.gradedPart k (Fin 2) (n + 1) := by
    have hA : FreeAlgebra.ι k (0 : Fin 2) ∈ FreeAlgebra.gradedPart k (Fin 2) 1 := by
      rw [FreeAlgebra.gradedPart, pow_one]
      exact Submodule.subset_span ⟨0, rfl⟩
    intro i
    fin_cases i
    · simp only [twistValue, Ring.lie_def]
      refine Submodule.sub_mem _ (SetLike.mul_mem_graded h.mem hA) ?_
      rw [add_comm]
      exact SetLike.mul_mem_graded hA h.mem
    · exact Submodule.zero_mem _
  rw [twist_apply, zero_mul, sub_zero]
  refine Submodule.add_mem _ ?_ (SetLike.mul_mem_graded hx h.mem)
  have key : ∀ {e}, ∀ y ∈ Submodule.span k (Set.range (FreeAlgebra.ι k (X := Fin 2))) ^ e,
      FreeAlgebra.derivation (twistValue ψ) y ∈ FreeAlgebra.gradedPart k (Fin 2) (e + n) := by
    intro e y hy
    induction hy using Submodule.pow_induction_on_left' with
    | algebraMap r =>
      rw [Algebra.algebraMap_eq_smul_one, map_smul,
        leibniz_map_one (derivation_twistValue_mul ψ), smul_zero]
      exact Submodule.zero_mem _
    | add a b i _ _ iha ihb => rw [map_add]; exact Submodule.add_mem _ iha ihb
    | mem_mul m hm i a ha ih =>
      have hdm : FreeAlgebra.derivation (twistValue ψ) m ∈
          FreeAlgebra.gradedPart k (Fin 2) (n + 1) := by
        induction hm using Submodule.span_induction with
        | mem z hz =>
          obtain ⟨j, rfl⟩ := hz
          rw [FreeAlgebra.derivation_ι]
          exact hval j
        | zero => rw [map_zero]; exact Submodule.zero_mem _
        | add a b _ _ iha ihb => rw [map_add]; exact Submodule.add_mem _ iha ihb
        | smul r a _ iha => rw [map_smul]; exact Submodule.smul_mem _ r iha
      have hm1 : m ∈ FreeAlgebra.gradedPart k (Fin 2) 1 := by
        rwa [FreeAlgebra.gradedPart, pow_one]
      rw [derivation_twistValue_mul]
      refine Submodule.add_mem _ ?_ ?_
      · rw [show i.succ + n = n + 1 + i by omega]
        exact SetLike.mul_mem_graded hdm ha
      · rw [show i.succ + n = 1 + (i + n) by omega]
        exact SetLike.mul_mem_graded hm1 ih
  exact key x hx

variable [Algebra ℚ k]

/-- The flow carries values of a series to values of its flow. -/
theorem eval_flow {S : Type*} [Ring S] [Algebra k S] {θ : S →ₗ[k] S}
    (hθ : ∀ x y, θ (x * y) = θ x * y + x * θ y)
    (Φ Φ' : GradedCompletion (FreeAlgebra.gradedPart k (Fin 2)))
    (hΦ' : (Φ' : PowerSeries (FreeAlgebra k (Fin 2))) =
      flow n (twist (FreeAlgebra.derivation (twistValue ψ)) ψ 0) Φ)
    {a b u w : S} (hu : u = FreeAlgebra.lift k ![a, b] ψ + w) (hb : θ b = ⁅w, b⁆)
    (ha : θ a = ⁅u, a⁆) :
    eval Φ' a b = flow n (twist θ u w) (eval Φ a b) := by
  rw [eval, eval, hΦ', hu]
  refine map_flow n (FreeAlgebra.lift k ![a, b]) ?_ _
  refine map_twist (derivation_twistValue_mul ψ) hθ _ _ fun i => ?_
  fin_cases i
  · simp [FreeAlgebra.derivation_ι, twistValue, ha, hu, Ring.lie_def, add_mul, mul_add]
    abel
  · simp [FreeAlgebra.derivation_ι, twistValue, hb, Ring.lie_def]

/-- The exponential of an element moved by an inner derivation is fixed by the flow. -/
theorem flow_expSeries {S : Type*} [Ring S] [Algebra k S] {θ : S →ₗ[k] S}
    (hθ : ∀ x y, θ (x * y) = θ x * y + x * θ y) {a w : S} (ha : θ a = ⁅w, a⁆) (μ : k) :
    flow n (twist θ w w) (expSeries μ a) = expSeries μ a := by
  refine flow_eq_self n fun j => ?_
  rw [expSeries, coeff_mk, map_smul, twist_pow_eq_zero hθ (ha.trans (Ring.lie_def w a)), smul_zero]

/-- The flow of an infinitesimal symmetry `ψ` of degree `n` turns a Drinfeld associator into one
with the same terms of degree less than `n` and with the term of degree `n` moved by `ψ`. -/
theorem exists_isDrinfeldAssociator_add (h : IsInfinitesimalSymmetry n ψ) {μ : k}
    {Φ : GradedCompletion (FreeAlgebra.gradedPart k (Fin 2))} (hΦ : IsDrinfeldAssociator μ Φ) :
    ∃ Φ' : GradedCompletion (FreeAlgebra.gradedPart k (Fin 2)), IsDrinfeldAssociator μ Φ' ∧
      (∀ j < n, GradedCompletion.component (FreeAlgebra.gradedPart k (Fin 2)) j Φ' =
        GradedCompletion.component (FreeAlgebra.gradedPart k (Fin 2)) j Φ) ∧
      GradedCompletion.component (FreeAlgebra.gradedPart k (Fin 2)) n Φ' =
        GradedCompletion.component (FreeAlgebra.gradedPart k (Fin 2)) n Φ + ψ := by
  have hn : 1 ≤ n := le_trans (by norm_num) h.two_le
  set d := FreeAlgebra.derivation (twistValue ψ) with hddef
  have hd : ∀ x y, d (x * y) = d x * y + x * d y := derivation_twistValue_mul ψ
  set A := FreeAlgebra.ι k (0 : Fin 2) with hA
  set B := FreeAlgebra.ι k (1 : Fin 2) with hB
  have hdA : d A = ⁅ψ, A⁆ := by simp [d, A, twistValue, FreeAlgebra.derivation_ι]
  have hdB : d B = 0 := by simp [d, B, twistValue, FreeAlgebra.derivation_ι]
  have hmem : flow n (twist d ψ 0) (Φ : PowerSeries (FreeAlgebra k (Fin 2))) ∈
      GradedCompletion (FreeAlgebra.gradedPart k (Fin 2)) := by
    intro j
    rw [flow, coeff_mk]
    refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
    rw [coeff_shiftMap_pow]
    split_ifs with hij
    · have hgen : ∀ (i e : ℕ), ∀ x ∈ FreeAlgebra.gradedPart k (Fin 2) e,
          (twist d ψ 0 ^ i) x ∈ FreeAlgebra.gradedPart k (Fin 2) (e + n * i) := by
        intro i
        induction i with
        | zero => simp
        | succ i ih =>
          intro e x hx
          rw [pow_succ', Module.End.mul_apply, Nat.mul_succ, ← add_assoc]
          exact twist_mem_gradedPart h (ih e x hx)
      have := hgen i (j - n * i) _ (Φ.2 (j - n * i))
      rwa [Nat.sub_add_cancel hij] at this
    · exact Submodule.zero_mem _
  set Φ' : GradedCompletion (FreeAlgebra.gradedPart k (Fin 2)) := ⟨_, hmem⟩ with hΦ'
  have hid : FreeAlgebra.lift k ![A, B] = AlgHom.id k (FreeAlgebra k (Fin 2)) := by
    refine FreeAlgebra.hom_ext (funext fun i => ?_)
    fin_cases i <;> simp [A, B]
  refine ⟨Φ', ?_, fun j hj => ?_, ?_⟩
  · constructor
    · -- the hexagon
      set C := -A - B with hC
      set u := FreeAlgebra.lift k ![B, C] ψ with hu
      have hAψ : FreeAlgebra.lift k ![A, B] ψ = ψ := by rw [hid]; rfl
      have hcy : FreeAlgebra.lift k ![C, A] ψ + u + ψ = 0 := h.cyclic
      have hbr : ⁅ψ, A⁆ = ⁅u, C⁆ := h.bracket
      have hdC : d C = ⁅-u, C⁆ := by
        rw [hC, map_sub, map_neg, hdA, hdB, sub_zero, hbr, neg_lie]
      rw [eval_flow hd Φ Φ' rfl (a := A) (b := B) (u := ψ) (w := 0)
          (by rw [add_zero, hAψ]) (by rw [hdB, zero_lie]) hdA,
        eval_flow hd Φ Φ' rfl (a := B) (b := C) (u := 0) (w := -u)
          (by rw [← hu, add_neg_cancel]) hdC (by rw [hdB, zero_lie]),
        eval_flow hd Φ Φ' rfl (a := C) (b := A) (u := -u) (w := ψ)
          (by linear_combination (norm := abel) -hcy) hdA hdC,
        ← flow_expSeries (n := n) hd (a := A) (w := ψ) hdA ((2⁻¹ : ℚ) • μ),
        ← flow_expSeries (n := n) hd (a := C) (w := -u) hdC ((2⁻¹ : ℚ) • μ),
        ← flow_expSeries (n := n) hd (a := B) (w := 0) (by rw [hdB, zero_lie]) ((2⁻¹ : ℚ) • μ),
        ← flow_twist_mul hn hd, ← flow_twist_mul hn hd, ← flow_twist_mul hn hd,
        ← flow_twist_mul hn hd, ← flow_twist_mul hn hd]
      rw [hΦ.hexagon]
      exact flow_one n hd ψ
    · -- the pentagon
      obtain ⟨θ, hθ'⟩ := h.exists_pentagon_derivation
      set a := ChordDiagram.HorizontalAlgebra.chord k (0 : Fin 4) 1 (by decide)
      set b := ChordDiagram.HorizontalAlgebra.chord k (1 : Fin 4) 2 (by decide)
      set c := ChordDiagram.HorizontalAlgebra.chord k (0 : Fin 4) 2 (by decide)
      set t := ChordDiagram.HorizontalAlgebra.chord k (2 : Fin 4) 3 (by decide)
      set e := ChordDiagram.HorizontalAlgebra.chord k (1 : Fin 4) 3 (by decide)
      set pa := FreeAlgebra.lift k ![a, b] ψ
      set pb := FreeAlgebra.lift k ![a + c, e + t] ψ
      set pc := FreeAlgebra.lift k ![b, t] ψ
      set pl := FreeAlgebra.lift k ![a, b + e] ψ
      set pr := FreeAlgebra.lift k ![c + b, t] ψ
      obtain ⟨hθ, hP, ha1, ha2, hb0, hb1, hac, hcb, het, ht1, ht2, hbe⟩ :=
        hθ' a b c t e rfl rfl rfl rfl rfl pa pb pc pl pr rfl rfl rfl rfl rfl
      rw [eval_flow hθ Φ Φ' rfl (a := a) (b := b) (u := pa) (w := 0)
          (add_zero _).symm (by rw [hb0, zero_lie]) ha1,
        eval_flow hθ Φ Φ' rfl (a := a + c) (b := e + t) (u := 0) (w := -pb)
          (add_neg_cancel _).symm het (by rw [hac, zero_lie]),
        eval_flow hθ Φ Φ' rfl (a := b) (b := t) (u := -pb) (w := -pb - pc)
          (by abel) ht1 hb1,
        eval_flow hθ Φ Φ' rfl (a := a) (b := b + e) (u := pa - pr) (w := -pb - pc)
          (by linear_combination (norm := abel) -hP) hbe ha2,
        eval_flow hθ Φ Φ' rfl (a := c + b) (b := t) (u := pa) (w := pa - pr)
          (by abel) ht2 hcb,
        ← flow_twist_mul hn hθ, ← flow_twist_mul hn hθ, ← flow_twist_mul hn hθ, hΦ.pentagon]
    · -- group-likeness
      let θ : FreeAlgebra k (Fin 2) ⊗[k] FreeAlgebra k (Fin 2) →ₗ[k]
          FreeAlgebra k (Fin 2) ⊗[k] FreeAlgebra k (Fin 2) :=
        TensorProduct.map d LinearMap.id + TensorProduct.map LinearMap.id d
      have hθ : ∀ x y, θ (x * y) = θ x * y + x * θ y := by
        intro x y
        induction x using TensorProduct.induction_on with
        | zero => simp
        | add p q hp hq =>
          simp only [add_mul, map_add, hp, hq]
          abel
        | tmul p q =>
          induction y using TensorProduct.induction_on with
          | zero => simp
          | add r s hr hs =>
            simp only [mul_add, map_add, hr, hs]
            abel
          | tmul r s =>
            simp [θ, hd, add_tmul, tmul_add, add_mul, mul_add]
            abel
      have hd1 : d 1 = 0 := leibniz_map_one hd
      set Δψ := freeComul k (Fin 2) ψ with hΔψ
      set L := (Algebra.TensorProduct.includeLeft :
        FreeAlgebra k (Fin 2) →ₐ[k] FreeAlgebra k (Fin 2) ⊗[k] FreeAlgebra k (Fin 2))
      set R := (Algebra.TensorProduct.includeRight :
        FreeAlgebra k (Fin 2) →ₐ[k] FreeAlgebra k (Fin 2) ⊗[k] FreeAlgebra k (Fin 2))
      have hLflow : PowerSeries.map L.toRingHom (Φ' : PowerSeries (FreeAlgebra k (Fin 2))) =
          flow n (twist θ (L ψ) 0) (PowerSeries.map L.toRingHom Φ) := by
        refine map_flow n L (fun x => ?_) _
        have := map_twist hd hθ L ψ (w := 0) (fun i => by
          simp [L, θ, hd1]) x
        rwa [add_zero] at this
      have hRflow : PowerSeries.map R.toRingHom (Φ' : PowerSeries (FreeAlgebra k (Fin 2))) =
          flow n (twist θ Δψ (L ψ)) (PowerSeries.map R.toRingHom Φ) := by
        refine map_flow n R (fun x => ?_) _
        have := map_twist hd hθ R ψ (w := L ψ) (fun i => by
          simp [L, R, θ, hd1]) x
        rwa [hΔψ, h.primitive, add_comm]
      have hDflow : PowerSeries.map (freeComul k (Fin 2)).toRingHom
            (Φ' : PowerSeries (FreeAlgebra k (Fin 2))) =
          flow n (twist θ Δψ 0) (PowerSeries.map (freeComul k (Fin 2)).toRingHom Φ) := by
        refine map_flow n (freeComul k (Fin 2)) (fun x => ?_) _
        have := map_twist hd hθ (freeComul k (Fin 2)) ψ (w := 0) (fun i => by
          have hΔ : ∀ l, freeComul k (Fin 2) (FreeAlgebra.ι k l) =
              FreeAlgebra.ι k l ⊗ₜ[k] 1 + 1 ⊗ₜ[k] FreeAlgebra.ι k l := fun l => by
            simp [freeComul]
          rw [zero_mul, mul_zero, sub_zero, add_zero]
          fin_cases i
          · change θ (freeComul k (Fin 2) A) = freeComul k (Fin 2) (d A)
            rw [hdA, Ring.lie_def, map_sub (freeComul k (Fin 2)), map_mul, map_mul, h.primitive,
              hΔ 0]
            simp [θ, hd1, ← hA, hdA, Ring.lie_def, add_mul, mul_add, sub_tmul, tmul_sub]
            abel
          · change θ (freeComul k (Fin 2) B) = freeComul k (Fin 2) (d B)
            rw [hdB, map_zero, hΔ 1]
            simp [θ, hd1, ← hB, hdB]) x
        rwa [add_zero] at this
      have hprod : PowerSeries.map (freeComul k (Fin 2)).toRingHom
            (Φ' : PowerSeries (FreeAlgebra k (Fin 2))) =
          PowerSeries.map L.toRingHom Φ' * PowerSeries.map R.toRingHom Φ' := by
        rw [hDflow, hLflow, hRflow, ← flow_twist_mul hn hθ]
        congr 1
        refine PowerSeries.ext fun j => ?_
        rw [coeff_map, coeff_mul]
        refine (hΦ.groupLike.comul_component j).trans (Finset.sum_congr rfl fun p _ => ?_)
        simp [L, R, GradedCompletion.component_apply]
      refine ⟨?_, fun j => ?_⟩
      · rw [GradedCompletion.component_apply]
        change coeff 0 (flow n _ _) = 1
        rw [coeff_flow_of_lt _ _ (by omega), ← GradedCompletion.component_apply]
        exact hΦ.groupLike.component_zero
      · have e := congrArg (coeff j) hprod
        rw [coeff_map, coeff_mul] at e
        refine e.trans (Finset.sum_congr rfl fun p _ => ?_)
        simp [L, R, GradedCompletion.component_apply]
    · -- the two-cycle relation
      have hs : FreeAlgebra.lift k ![B, A] ψ + ψ = 0 := h.swap
      have hAψ : FreeAlgebra.lift k ![A, B] ψ = ψ := by rw [hid]; rfl
      rw [eval_flow hd Φ Φ' rfl (a := A) (b := B) (u := ψ) (w := 0)
          (by rw [add_zero, hAψ]) (by rw [hdB, zero_lie]) hdA,
        eval_flow hd Φ Φ' rfl (a := B) (b := A) (u := 0) (w := ψ) hs.symm hdA
          (by rw [hdB, zero_lie]),
        ← flow_twist_mul hn hd, hΦ.swap_mul]
      exact flow_one n hd ψ
  · rw [GradedCompletion.component_apply, GradedCompletion.component_apply]
    exact coeff_flow_of_lt _ _ hj
  · rw [GradedCompletion.component_apply, GradedCompletion.component_apply]
    change coeff n (flow n _ _) = _
    rw [coeff_flow_self hn, ← GradedCompletion.component_apply,
      ← GradedCompletion.component_apply, hΦ.groupLike.component_zero, twist_one hd, sub_zero]

end Associator.IsInfinitesimalSymmetry
