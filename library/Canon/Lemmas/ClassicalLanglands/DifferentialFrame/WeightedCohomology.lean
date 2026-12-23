import Canon.Lemmas.ClassicalLanglands.DifferentialFrame.WeightedKoszul
import Canon.Lemmas.ClassicalLanglands.Koszul.Symbol.Complex

/-!
# The cohomology of weighted coordinates

Let the eigenvectors of the Euler operator of weighted coordinates span a module, and let the
symbols of the operators of these coordinates vanish on its characteristic variety only where those
of their partners do. Then the Koszul complex of the operators has cohomology only in degree zero.
It is finitely generated over the constants if the module is, and it vanishes if and only if the
characteristic variety has no such points.

## Main results

* `WeightedCoordinates.exactAt_koszulComplex`: exactness in the other degrees.
* `WeightedCoordinates.finite_quotient`: finiteness in degree zero.
* `WeightedCoordinates.iSup_range_eq_top_iff`: vanishing in degree zero.
-/

noncomputable section

open CategoryTheory

namespace DifferentialFrame.WeightedCoordinates

variable {A R D : Type*} [CommRing A] [CommRing R] [Ring D] [Algebra A R] [Algebra A D] {n : ℕ}
  {Φ : DifferentialFrame R D n} {W : Φ.WeightedCoordinates A}
  {M : Type*} [AddCommGroup M] [Module D M] {G : Φ.Filtration M} {π : Set ℤ → M →+ M}

namespace IsWeightProjection

variable (h : W.IsWeightProjection G π)
include h

theorem algebraMap_smul_mem (a : A) {m : ℤ} {v : M} (hv : v ∈ degreeLE G π m) :
    algebraMap A D a • v ∈ degreeLE G π m := by
  rw [mem_degreeLE] at hv ⊢
  intro p
  rw [h.smul, ← W.coeff_algebraMap]
  exact G.coeff_smul_mem _ (hv p)

theorem symbol_algebraMap_smul {σ : ℤ → M → G.Gr}
    (hσ : ∀ m, ∀ v ∈ degreeLE G π m, ∀ p : ℕ,
      ∃ hv : π {m - p} v ∈ G.level (p + 1), G.part p (σ m v) = G.cls p ⟨_, hv⟩)
    (a : A) {m : ℤ} {v : M} (hv : v ∈ degreeLE G π m) :
    σ m (algebraMap A D a • v) = algebraMap A (MvPolynomial (Fin n) R) a • σ m v := by
  refine G.part_ext fun p => ?_
  obtain ⟨h1, h2⟩ := hσ m _ (h.algebraMap_smul_mem a hv) p
  obtain ⟨h3, h4⟩ := hσ m v hv p
  rw [h2]
  refine Eq.trans ?_ (G.part_C_smul (algebraMap A R a) p _).symm
  rw [h4, G.C_smul_cls]
  exact G.cls_congr rfl ((h.smul a _ v).trans (congrArg (· • _) (W.coeff_algebraMap a).symm))

end IsWeightProjection

variable [Module A M] [IsScalarTower A D M]

variable (W) in
theorem ofHom_toEnd_comm (i j : Fin n) :
    ModuleCat.ofHom (W.toEnd M i) ≫ ModuleCat.ofHom (W.toEnd M j) =
      ModuleCat.ofHom (W.toEnd M j) ≫ ModuleCat.ofHom (W.toEnd M i) := by
  rw [← ModuleCat.ofHom_comp, ← ModuleCat.ofHom_comp]
  exact congrArg _ (W.commute_toEnd M j i)

variable [Algebra ℚ A] [Module ℚ M] [IsNoetherianRing R]
  (hE : ⨆ μ, (W.eulerEnd M).eigenspace μ = ⊤) (hM : W.IsTransverse M)
include hE hM

/-- **The top cohomology is finitely generated.** -/
theorem finite_quotient [Module.Finite D M] :
    Module.Finite A (M ⧸ ⨆ i, LinearMap.range (W.toEnd M i)) := by
  obtain ⟨G, π, hG, h⟩ := W.exists_isWeightProjection hE
  obtain ⟨σ, hσ⟩ := h.exists_symbolMap
  obtain ⟨b, hb⟩ := h.exists_forall_mem_symbolSpan hG (hM.mem_radical hG)
  obtain ⟨q, hq⟩ := h.exists_lower_mem_range hG
  obtain ⟨l, g, hg⟩ := IsWeightProjection.exists_family_sub_mem hG (hM.mem_radical hG)
  set U := ⨆ i, LinearMap.range (W.toEnd M i)
  have hU (c : Fin n → M) : ∑ i, W.operator i • c i ∈ U := sum_mem fun i _ =>
    Submodule.mem_iSup_of_mem i ⟨c i, rfl⟩
  choose v hv hvg using fun (m : ℤ) i => h.exists_symbol_eq hσ m (g i)
  let T := ⋃ m ∈ Set.Icc q b, Set.range (v m)
  let P := Submodule.span A T ⊔ U
  have hstep (m : ℤ) (x : M) (hx : x ∈ degreeLE G π m) (hσx : σ m x ∈ W.symbolSpan G)
      (ih : ∀ x ∈ degreeLE G π (m - 1), x ∈ P) : x ∈ P := by
    obtain ⟨c, hc⟩ := (h.isSymbol hσ).exists_sub_sum_mem hx hσx
    rw [← sub_add_cancel x (∑ i, W.operator i • c i)]
    exact add_mem (ih _ hc) (Submodule.mem_sup_right (hU c))
  have hP (m : ℤ) (hm : q ≤ m) : ∀ x ∈ degreeLE G π m, x ∈ P := by
    induction m, hm using Int.leInduction with
    | base =>
      intro x hx
      obtain ⟨c, -, hc⟩ := h.exists_deriv_eq_of_shift hq (Pi.single Finset.univ x) (fun t => by
        obtain rfl | ht := eq_or_ne t Finset.univ
        · rwa [Pi.single_eq_same, Koszul.shift_univ]
        · rw [Pi.single_eq_of_ne ht]
          exact zero_mem _) (Koszul.deriv_single_univ _ x)
      have h1 := congrFun hc Finset.univ
      rw [Pi.single_eq_same, Koszul.deriv_apply] at h1
      rw [← h1]
      exact Submodule.mem_sup_right (sum_mem fun i _ => zsmul_mem
        (Submodule.mem_iSup_of_mem i (LinearMap.mem_range_self _ _)) _)
    | succ m hm ih =>
      intro x hx
      obtain hmb | hmb := lt_or_ge b (m + 1)
      · exact hstep _ x hx (hb _ hmb _ (h.symbol_mem_piece hσ hx)) (by rwa [add_sub_cancel_right])
      · obtain ⟨a, ha⟩ := hg (σ (m + 1) x)
        obtain ⟨f, hf⟩ := (h.isSymbol hσ).exists_hom (m + 1)
        have h1 : ∑ i, algebraMap A D (a i) • v (m + 1) i ∈ degreeLE G π (m + 1) :=
          sum_mem fun i _ => h.algebraMap_smul_mem _ (hv _ i)
        have h2 : ∑ i, algebraMap A D (a i) • v (m + 1) i ∈ P := by
          refine sum_mem fun i _ => ?_
          rw [algebraMap_smul]
          exact P.smul_mem _ (Submodule.mem_sup_left (Submodule.subset_span
            (Set.mem_biUnion ⟨by omega, hmb⟩ ⟨i, rfl⟩)))
        rw [← sub_add_cancel x (∑ i, algebraMap A D (a i) • v (m + 1) i)]
        refine add_mem (hstep _ _ (sub_mem hx h1) ?_ (by rwa [add_sub_cancel_right])) h2
        have h3 := h.gr_mem_symbolSpan {m + 1} ha
        have h4 := map_sub f ⟨x, hx⟩ (∑ i, ⟨_, h.algebraMap_smul_mem (a i) (hv _ i)⟩)
        rw [map_sum, hf, hf] at h4
        rw [map_sub, map_sum, h.mem_piece.1 (h.symbol_mem_piece hσ hx)] at h3
        simp only [hf, h.symbol_algebraMap_smul hσ _ (hv _ _), hvg] at h4
        rw [AddSubgroup.coe_sub, AddSubmonoidClass.coe_finsetSum] at h4
        rw [h4]
        simp only [MvPolynomial.algebraMap_apply, h.gr_algebraMap] at h3 ⊢
        exact h3
  have h1 : P = ⊤ := by
    refine eq_top_iff.2 fun x _ => ?_
    obtain ⟨m, hm⟩ := h.exists_mem_degreeLE x
    exact hP (max q m) (le_max_left _ _) x (h.monotone_degreeLE (le_max_right _ _) hm)
  have hT : T.Finite := (Set.finite_Icc q b).biUnion fun m _ => Set.finite_range (v m)
  rw [Module.finite_def, ← (Submodule.map_mkQ_eq_top U (Submodule.span A T)).2 (sup_comm U _ ▸ h1)]
  exact (Submodule.fg_span hT).map _

/-- The quotient vanishes if and only if the symbols of the operators have no common zeros on the
characteristic variety. -/
theorem iSup_range_eq_top_iff : ⨆ i, LinearMap.range (W.toEnd M i) = ⊤ ↔
    ∀ P ∈ Φ.characteristicPrimes M, ∃ i, W.symbol i ∉ P.asIdeal := by
  rw [← exists_sum_eq_iff hE hM, Submodule.eq_top_iff']
  refine forall_congr' fun v => ⟨fun hv => ?_, fun ⟨c, hc⟩ => hc ▸ sum_mem fun i _ =>
    Submodule.mem_iSup_of_mem i ⟨c i, rfl⟩⟩
  obtain ⟨f, hf, hfv⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ _).1 hv
  choose c hc using hf
  refine ⟨c, ?_⟩
  rw [← hfv, Finsupp.sum_fintype _ _ fun _ => rfl]
  exact Finset.sum_congr rfl fun i _ => hc i

/-- **The Koszul complex is exact** away from degree zero. -/
theorem exactAt_koszulComplex {m : ℤ} (hm : m ≠ 0) :
    (CochainComplex.koszulComplex n (fun i => ModuleCat.ofHom (W.toEnd M i))
      W.ofHom_toEnd_comm).ExactAt m :=
  (Koszul.exactAt_koszulComplex_iff _ _).2 fun c hc h0 =>
    exists_deriv_eq hE hM h0 (hc _ (by simpa using hm))

end DifferentialFrame.WeightedCoordinates

end
