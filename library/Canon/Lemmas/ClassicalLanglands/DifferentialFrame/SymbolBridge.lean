import Canon.Lemmas.ClassicalLanglands.DifferentialFrame.GoodFiltration
import Canon.Lemmas.RingTheory.Filtered.FreeResolution
import Mathlib.LinearAlgebra.Finsupp.Pi

/-!
# A differential frame as a filtered ring with commutative symbols

The order filtration and the principal symbols of a differential frame form a `SymbolRing` with
symbols in `R[ξ₁, …, ξₙ]`, the integer degrees below zero being empty. A module with a good
filtration has a presentation by a shifted free module whose symbols present the graded module.
-/

noncomputable section

open MvPolynomial

universe u v w

namespace DifferentialFrame

variable {R : Type u} {D : Type v} [CommRing R] [Ring D] {n : ℕ}

variable (R n) in
/-- The forms of integer degree `p`: none but zero when `p` is negative. -/
def formsOfDegree (p : ℤ) : AddSubgroup (MvPolynomial (Fin n) R) :=
  if 0 ≤ p then (homogeneousSubmodule (Fin n) R p.toNat).toAddSubgroup else ⊥

theorem mem_formsOfDegree {p : ℤ} {s : MvPolynomial (Fin n) R} :
    s ∈ formsOfDegree R n p ↔ if 0 ≤ p then s.IsHomogeneous p.toNat else s = 0 := by
  rw [formsOfDegree]
  split_ifs with h
  · exact mem_homogeneousSubmodule _ _
  · exact AddSubgroup.mem_bot

theorem isHomogeneous_mem_formsOfDegree {a : ℕ} {s : MvPolynomial (Fin n) R}
    (hs : s.IsHomogeneous a) : s ∈ formsOfDegree R n a := by
  simp [mem_formsOfDegree, hs]

theorem homogeneousComponent_formsOfDegree {p : ℤ} {s : MvPolynomial (Fin n) R}
    (hs : s ∈ formsOfDegree R n p) (a : ℕ) :
    homogeneousComponent a s = if (a : ℤ) = p then s else 0 := by
  rw [mem_formsOfDegree] at hs
  split_ifs at hs with h
  · rw [homogeneousComponent_of_mem ((mem_homogeneousSubmodule _ _).2 hs)]
    exact if_congr (by omega) rfl rfl
  · simp [hs]

variable (R n) in
/-- The polynomials are the direct sum of the forms of the integer degrees. -/
theorem isInternal_formsOfDegree : DirectSum.IsInternal (formsOfDegree R n) := by
  classical
  have key : ∀ (t : DirectSum ℤ fun p => formsOfDegree R n p) (a : ℕ),
      homogeneousComponent a (DirectSum.coeAddMonoidHom (formsOfDegree R n) t) =
        (t (a : ℤ) : MvPolynomial (Fin n) R) := by
    intro t a
    induction t using DirectSum.induction_on with
    | zero => simp
    | of p x =>
      rw [DirectSum.coeAddMonoidHom_of, homogeneousComponent_formsOfDegree x.2]
      by_cases h : (a : ℤ) = p
      · subst h
        simp
      · rw [if_neg h, DirectSum.of_eq_of_ne _ _ _ h]
        simp
    | add x y hx hy => simp [hx, hy]
  refine ⟨(injective_iff_map_eq_zero _).2 fun t ht => DFinsupp.ext fun p => Subtype.ext ?_,
    fun s => ?_⟩
  · by_cases h : 0 ≤ p
    · obtain ⟨a, rfl⟩ := Int.eq_ofNat_of_zero_le h
      rw [← key, ht, map_zero]
      rfl
    · have := (t p).2
      rw [mem_formsOfDegree, if_neg h] at this
      exact this
  · refine ⟨∑ a ∈ Finset.range (s.totalDegree + 1), DirectSum.of _ (a : ℤ)
      ⟨_, isHomogeneous_mem_formsOfDegree (homogeneousComponent_isHomogeneous a s)⟩, ?_⟩
    rw [map_sum]
    simpa only [DirectSum.coeAddMonoidHom_of] using sum_homogeneousComponent s

variable (Φ : DifferentialFrame R D n)

/-- The filtered ring of a frame: order filtration and principal symbols. -/
def symbolRing : FilteredAlgebra.SymbolRing D (MvPolynomial (Fin n) R) where
  piece p := Φ.orderLT (p + 1).toNat
  comp := formsOfDegree R n
  symbol p := Φ.symbol p.toNat
  mono _ _ h := Φ.orderLT_mono (by omega)
  piece_neg p hp := by rw [show (p + 1).toNat = 0 by omega, Φ.orderLT_zero]
  one_mem := by rw [show ((0 : ℤ) + 1).toNat = 1 by omega]; exact Φ.one_mem_orderLT
  mul_mem {p q x y} hx hy := by
    by_cases hp : p < 0
    · rw [show (p + 1).toNat = 0 by omega, Φ.orderLT_zero, AddSubgroup.mem_bot] at hx
      rw [hx, zero_mul]
      exact zero_mem _
    obtain ⟨a, rfl⟩ : ∃ a : ℕ, p = a := ⟨p.toNat, by omega⟩
    rw [show ((a : ℤ) + 1).toNat = a + 1 by omega] at hx
    by_cases hq : q < 0
    · rw [show (q + 1).toNat = 0 by omega, Φ.orderLT_zero, AddSubgroup.mem_bot] at hy
      rw [hy, mul_zero]
      exact zero_mem _
    exact Φ.orderLT_mono (by omega) (Φ.mul_mem_orderLT hx hy)
  exhaustive x := by
    obtain ⟨d, hd⟩ := Φ.exists_mem_orderLT x
    exact ⟨d, by rwa [show ((d : ℤ) + 1).toNat = d + 1 by omega]⟩
  symbol_mem {p x} hx := by
    rw [mem_formsOfDegree]
    split_ifs with h
    · exact Φ.symbol_isHomogeneous _ _
    · rw [show (p + 1).toNat = 0 by omega, Φ.orderLT_zero, AddSubgroup.mem_bot] at hx
      rw [hx, map_zero]
  exists_symbol {p s} hs := by
    rw [mem_formsOfDegree] at hs
    split_ifs at hs with h
    · refine ⟨Φ.nf s, ?_, Φ.symbol_nf hs⟩
      rw [show (p + 1).toNat = p.toNat + 1 by omega]
      exact Φ.nf_mem_orderLT (isHomogeneous_mem_polyLT hs)
    · exact ⟨0, zero_mem _, by rw [hs, map_zero]⟩
  symbol_add _ _ := map_add _ _ _
  symbol_eq_zero {p x} hx := by
    rw [show (p - 1 + 1).toNat = p.toNat by omega]
    refine ⟨fun h => ?_, Φ.symbol_eq_zero⟩
    by_cases hp : 0 ≤ p
    · rw [show (p + 1).toNat = p.toNat + 1 by omega] at hx
      exact Φ.mem_orderLT_of_symbol_eq_zero hx h
    · exact Φ.orderLT_mono (by omega) hx
  symbol_mul {p q x y} hx hy := by
    by_cases hp : p < 0
    · rw [show (p + 1).toNat = 0 by omega, Φ.orderLT_zero, AddSubgroup.mem_bot] at hx
      simp [hx]
    by_cases hq : q < 0
    · rw [show (q + 1).toNat = 0 by omega, Φ.orderLT_zero, AddSubgroup.mem_bot] at hy
      simp [hy]
    obtain ⟨a, rfl⟩ : ∃ a : ℕ, p = a := ⟨p.toNat, by omega⟩
    obtain ⟨b, rfl⟩ : ∃ b : ℕ, q = b := ⟨q.toNat, by omega⟩
    exact Φ.symbol_mul hx hy
  isInternal := isInternal_formsOfDegree R n

theorem symbolRing_piece (p : ℤ) : Φ.symbolRing.piece p = Φ.orderLT (p + 1).toNat := rfl

theorem symbolRing_symbol (p : ℤ) (x : D) : Φ.symbolRing.symbol p x = Φ.symbol p.toNat x := rfl

theorem symbolRing_component (p : ℤ) (s : MvPolynomial (Fin n) R) :
    Φ.symbolRing.component p s = if 0 ≤ p then homogeneousComponent p.toNat s else 0 := by
  induction s using Φ.symbolRing.induction_comp with
  | h0 => simp
  | hadd s t hs ht =>
    rw [map_add, hs, ht]
    split_ifs <;> simp
  | hcomp q s hs =>
    rw [Φ.symbolRing.component_of_mem hs]
    by_cases hp : 0 ≤ p
    · rw [if_pos hp, homogeneousComponent_formsOfDegree hs]
      exact if_congr (by omega) rfl rfl
    · rw [if_neg hp]
      split_ifs with h
      · have hs' : s ∈ formsOfDegree R n q := hs
        rwa [mem_formsOfDegree, if_neg (h ▸ hp)] at hs'
      · rfl

/-- Symbols of coefficients of bounded order applied to classes give the class of the
combination. -/
theorem Filtration.exists_sum_symbol_smul_cls {M : Type w} [AddCommGroup M] [Module D M]
    {Φ : DifferentialFrame R D n} (G : Φ.Filtration M) {m : ℕ}
    (g : Fin m → Σ j, G.level (j + 1)) {j : ℕ} {y : Fin m → D}
    (hy : y ∈ Φ.symbolRing.piecePi (fun i => ((g i).1 : ℤ)) j) :
    ∃ h : ∑ i, y i • ((g i).2 : M) ∈ G.level (j + 1),
      ∑ i, Φ.symbolRing.symbolPi (fun i => ((g i).1 : ℤ)) j y i • G.cls (g i).1 (g i).2 =
        G.cls j ⟨_, h⟩ := by
  have hterm : ∀ i, ∃ h : y i • ((g i).2 : M) ∈ G.level (j + 1),
      Φ.symbolRing.symbol ((j : ℤ) - (g i).1) (y i) • G.cls (g i).1 (g i).2 =
        G.cls j ⟨_, h⟩ := by
    intro i
    have hyi := Φ.symbolRing.mem_piecePi.1 hy i
    rw [symbolRing_piece] at hyi
    by_cases hle : (g i).1 ≤ j
    · rw [show ((j : ℤ) - (g i).1 + 1).toNat = j - (g i).1 + 1 by omega] at hyi
      have hmem := G.smul_mem_succ hyi (g i).2.2
      rw [Nat.sub_add_cancel hle] at hmem
      refine ⟨hmem, ?_⟩
      rw [symbolRing_symbol, show ((j : ℤ) - (g i).1).toNat = j - (g i).1 by omega,
        G.symbol_smul_cls hyi]
      exact G.cls_congr (Nat.sub_add_cancel hle) rfl
    · rw [show ((j : ℤ) - (g i).1 + 1).toNat = 0 by omega, Φ.orderLT_zero,
        AddSubgroup.mem_bot] at hyi
      have hy0 : y i • ((g i).2 : M) = 0 := by rw [hyi, zero_smul]
      refine ⟨hy0 ▸ zero_mem _, ?_⟩
      rw [show Φ.symbolRing.symbol ((j : ℤ) - (g i).1) (y i) = 0 by
          rw [hyi, Φ.symbolRing.symbol_zero],
        zero_smul, eq_comm, G.cls_eq_zero_iff]
      show y i • ((g i).2 : M) ∈ _
      rw [hy0]
      exact zero_mem _
  choose h heq using hterm
  refine ⟨sum_mem fun i _ => h i, ?_⟩
  simp only [FilteredAlgebra.SymbolRing.symbolPi, heq, ← map_sum]
  exact G.cls_congr rfl (by simp)

open FilteredAlgebra in
/-- A good filtration comes from a presentation by a shifted free module whose symbols present the
graded module. -/
theorem Filtration.IsGood.exists_stage {M : Type w} [AddCommGroup M] [Module D M]
    {G : Φ.Filtration M} (hG : G.IsGood) :
    ∃ (t : SymbolRing.Stage D) (π : (Fin t.rank → D) →ₗ[D] M), Function.Surjective π ∧
      LinearMap.ker π = t.sub ∧
      Nonempty (((Fin t.rank → MvPolynomial (Fin n) R) ⧸
          Φ.symbolRing.symbolSpan t.shift t.sub) ≃ₗ[MvPolynomial (Fin n) R] G.Gr) := by
  classical
  obtain ⟨T, hT⟩ := hG.exists_generators
  set F := Φ.symbolRing with hF
  let g : Fin T.card → Σ j, G.level (j + 1) := fun i => (T.equivFin.symm i).1
  let d : Fin T.card → ℤ := fun i => ((g i).1 : ℤ)
  let π : (Fin T.card → D) →ₗ[D] M := Fintype.linearCombination D fun i => ((g i).2 : M)
  let φ : (Fin T.card → MvPolynomial (Fin n) R) →ₗ[MvPolynomial (Fin n) R] G.Gr :=
    Fintype.linearCombination (MvPolynomial (Fin n) R) fun i => G.cls (g i).1 (g i).2
  have hπ : ∀ y, π y = ∑ i, y i • ((g i).2 : M) := fun y => Fintype.linearCombination_apply _ _ y
  have hφ : ∀ v, φ v = ∑ i, v i • G.cls (g i).1 (g i).2 := fun v =>
    Fintype.linearCombination_apply _ _ v
  have hstrict : ∀ (j : ℕ), ∀ m ∈ G.level (j + 1), ∃ y ∈ F.piecePi d j, π y = m := by
    intro j m hm
    rw [hT j] at hm
    induction hm using AddSubgroup.closure_induction with
    | mem x hx =>
      obtain ⟨t, ht, htj, Q, hQ, rfl⟩ := hx
      refine ⟨Pi.single (T.equivFin ⟨t, ht⟩) Q, F.mem_piecePi.2 fun i => ?_, ?_⟩
      · by_cases hi : i = T.equivFin ⟨t, ht⟩
        · subst hi
          rw [Pi.single_eq_same, hF, symbolRing_piece]
          refine Φ.orderLT_mono ?_ hQ
          simp only [d, g, Equiv.symm_apply_apply]
          omega
        · rw [Pi.single_eq_of_ne hi]
          exact zero_mem _
      · rw [hπ, Finset.sum_eq_single (T.equivFin ⟨t, ht⟩)]
        · rw [Pi.single_eq_same]
          exact congrArg (fun s : T => Q • (s.1.2 : M)) (T.equivFin.symm_apply_apply ⟨t, ht⟩)
        · exact fun i _ hi => by rw [Pi.single_eq_of_ne hi, zero_smul]
        · exact fun h => absurd (Finset.mem_univ _) h
    | zero => exact ⟨0, zero_mem _, map_zero π⟩
    | add x y _ _ hx hy =>
      obtain ⟨a, ha, rfl⟩ := hx
      obtain ⟨b, hb, rfl⟩ := hy
      exact ⟨a + b, add_mem ha hb, map_add π a b⟩
    | neg x _ hx =>
      obtain ⟨a, ha, rfl⟩ := hx
      exact ⟨-a, neg_mem ha, map_neg π a⟩
  have hsymb : ∀ (j : ℕ) {y : Fin T.card → D}, y ∈ F.piecePi d j →
      ∃ h : π y ∈ G.level (j + 1), φ (F.symbolPi d j y) = G.cls j ⟨π y, h⟩ := by
    intro j y hy
    obtain ⟨h, he⟩ := G.exists_sum_symbol_smul_cls g hy
    refine ⟨hπ y ▸ h, (hφ _).trans (he.trans (G.cls_congr rfl (hπ y).symm))⟩
  have hneg : ∀ p : ℤ, p < 0 → ∀ y ∈ F.piecePi d p, y = 0 := by
    refine fun p hp y hy => funext fun i => ?_
    have := F.mem_piecePi.1 hy i
    rwa [F.piece_neg _ (by simp only [d]; omega), AddSubgroup.mem_bot] at this
  have hsurj : Function.Surjective φ := fun z => by
    induction z using G.gr_induction with
    | zero => exact ⟨0, map_zero φ⟩
    | add p q hp hq =>
      obtain ⟨a, rfl⟩ := hp
      obtain ⟨b, rfl⟩ := hq
      exact ⟨a + b, map_add φ a b⟩
    | cls j x =>
      obtain ⟨y, hy, hyx⟩ := hstrict j x x.2
      obtain ⟨h, he⟩ := hsymb j hy
      exact ⟨F.symbolPi d j y, he.trans (G.cls_congr rfl hyx)⟩
  have hker : LinearMap.ker φ = F.symbolSpan d (LinearMap.ker π) := by
    refine le_antisymm (fun v hv => ?_) (Submodule.span_le.2 ?_)
    · obtain ⟨s, hs⟩ := F.exists_sum_componentPi d v
      rw [← hs]
      refine sum_mem fun p _ => ?_
      by_cases hp : p < 0
      · obtain ⟨y, hy, hyv⟩ := F.exists_symbolPi (F.componentPi_mem d p v)
        rw [hneg p hp y hy, F.symbolPi_zero] at hyv
        rw [← hyv]
        exact zero_mem _
      obtain ⟨j, rfl⟩ : ∃ j : ℕ, p = j := ⟨p.toNat, by omega⟩
      obtain ⟨y, hy, hyv⟩ := F.exists_symbolPi (F.componentPi_mem d (j : ℤ) v)
      have hpart : φ (F.componentPi d (j : ℤ) v) = G.part j (φ v) := by
        rw [hφ, hφ, map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [G.part_smul_cls, SymbolRing.componentPi_apply, hF, symbolRing_component]
        by_cases hle : (g i).1 ≤ j
        · rw [if_pos hle, if_pos (by simp only [d]; omega),
            show ((j : ℤ) - d i).toNat = j - (g i).1 by simp only [d]; omega]
        · rw [if_neg hle, if_neg (by simp only [d]; omega), zero_smul]
      obtain ⟨hmem, he⟩ := hsymb j hy
      rw [hyv, hpart, LinearMap.mem_ker.1 hv, map_zero, eq_comm, G.cls_eq_zero_iff] at he
      obtain ⟨z, hz, hzπ⟩ : ∃ z ∈ F.piecePi d ((j : ℤ) - 1), π z = π y := by
        rcases j with _ | j
        · rw [G.level_zero, AddSubgroup.mem_bot] at he
          exact ⟨0, zero_mem _, (map_zero π).trans he.symm⟩
        · obtain ⟨z, hz, hzπ⟩ := hstrict j _ he
          exact ⟨z, by rwa [Nat.cast_succ, add_sub_cancel_right], hzπ⟩
      have hz' := F.piecePi_mono d (show (j : ℤ) - 1 ≤ j by omega) hz
      have heq : F.symbolPi d j (y - z) = F.componentPi d (j : ℤ) v := by
        rw [F.symbolPi_sub hy hz', (F.symbolPi_eq_zero hz').2 hz, sub_zero, hyv]
      exact heq ▸ SymbolRing.symbolPi_mem_symbolSpan (by simp [hzπ]) (sub_mem hy hz')
    · rintro _ ⟨p, y, hy0, hy, rfl⟩
      by_cases hp : p < 0
      · rw [hneg p hp y hy, F.symbolPi_zero]
        exact zero_mem _
      obtain ⟨j, rfl⟩ : ∃ j : ℕ, p = j := ⟨p.toNat, by omega⟩
      obtain ⟨h, he⟩ := hsymb j hy
      rw [SetLike.mem_coe, LinearMap.mem_ker, he, G.cls_eq_zero_iff]
      show π y ∈ _
      rw [LinearMap.mem_ker.1 hy0]
      exact zero_mem _
  refine ⟨⟨T.card, d, LinearMap.ker π⟩, π, fun m => ?_, rfl, ⟨?_⟩⟩
  · obtain ⟨j, hj⟩ := G.exhaustive_succ m
    obtain ⟨y, -, hy⟩ := hstrict j m hj
    exact ⟨y, hy⟩
  · exact (Submodule.quotEquivOfEq _ _ hker.symm).trans (φ.quotKerEquivOfSurjective hsurj)

end DifferentialFrame
