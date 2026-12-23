import Canon.Lemmas.ClassicalLanglands.DifferentialFrame.GoodFiltration
import Canon.Lemmas.ClassicalLanglands.DifferentialFrame.WeightProjection
import Canon.Lemmas.ClassicalLanglands.DifferentialFrame.WeightedCoordinates
import Mathlib.Algebra.Module.LinearMap.Rat

/-!
# Good filtrations by weight spaces

Let the eigenvectors with rational eigenvalues of the Euler operator of weighted coordinates span a
finitely generated module. Then it has a good filtration whose levels are sums of weight spaces.
-/

noncomputable section

open Module

namespace DifferentialFrame.WeightedCoordinates

variable {A R D : Type*} [CommRing A] [CommRing R] [Ring D] [Algebra A R] [Algebra A D] {n : ℕ}
  {Φ : DifferentialFrame R D n} (W : Φ.WeightedCoordinates A)
  (M : Type*) [AddCommGroup M] [Module D M] [Module ℚ M]

/-- The Euler operator of a module. -/
def eulerEnd : Module.End ℚ M := (DistribSMul.toAddMonoidHom M W.euler).toRatLinearMap

variable {M}

theorem mem_eigenspace {μ : ℚ} {m : M} :
    m ∈ (W.eulerEnd M).eigenspace μ ↔ W.euler • m = μ • m := Module.End.mem_eigenspace_iff

/-- The projections to sums of weight spaces, for a filtration by such sums. -/
structure IsWeightProjection (G : Φ.Filtration M) (π : Set ℤ → M →+ M) : Prop where
  inter : ∀ S T m, π S (π T m) = π (S ∩ T) m
  union : ∀ S T m, Disjoint S T → π (S ∪ T) m = π S m + π T m
  exists_eq : ∀ m, ∃ b : ℕ, ∀ S, Set.Icc (-b : ℤ) b ⊆ S → π S m = m
  coord : ∀ i S m, π S (Φ.coeff (W.coord i) • m) =
    Φ.coeff (W.coord i) • π {j | j + W.weight i ∈ S} m
  op : ∀ i S m, π S (Φ.op i • m) = Φ.op i • π {j | j - W.weight i ∈ S} m
  smul : ∀ (a : A) S m, π S (algebraMap A D a • m) = algebraMap A D a • π S m
  mem : ∀ {j S m}, m ∈ G.level j → π S m ∈ G.level j

theorem coord_smul_mem_eigenspace {μ : ℚ} {m : M} (hm : m ∈ (W.eulerEnd M).eigenspace μ)
    (i : Fin n) : Φ.coeff (W.coord i) • m ∈ (W.eulerEnd M).eigenspace (μ + W.weight i) := by
  rw [mem_eigenspace] at hm ⊢
  have h1 : Φ.coeff (W.coord i) • μ • m = μ • Φ.coeff (W.coord i) • m :=
    map_rat_smul (DistribSMul.toAddMonoidHom M (Φ.coeff (W.coord i))) μ m
  rw [← mul_smul, W.euler_mul_coord, add_smul, mul_smul, hm, h1, add_smul, Int.cast_smul_eq_zsmul,
    smul_assoc]

theorem op_smul_mem_eigenspace {μ : ℚ} {m : M} (hm : m ∈ (W.eulerEnd M).eigenspace μ)
    (i : Fin n) : Φ.op i • m ∈ (W.eulerEnd M).eigenspace (μ - W.weight i) := by
  rw [mem_eigenspace] at hm ⊢
  have h1 : Φ.op i • μ • m = μ • Φ.op i • m :=
    map_rat_smul (DistribSMul.toAddMonoidHom M (Φ.op i)) μ m
  rw [← mul_smul, W.euler_mul_op, sub_smul, mul_smul, hm, h1, sub_smul, Int.cast_smul_eq_zsmul,
    smul_assoc]

theorem algebraMap_smul_mem_eigenspace {μ : ℚ} {m : M} (hm : m ∈ (W.eulerEnd M).eigenspace μ)
    (a : A) : algebraMap A D a • m ∈ (W.eulerEnd M).eigenspace μ := by
  rw [mem_eigenspace] at hm ⊢
  have h1 : algebraMap A D a • μ • m = μ • algebraMap A D a • m :=
    map_rat_smul (DistribSMul.toAddMonoidHom M (algebraMap A D a)) μ m
  rw [← mul_smul, ← Algebra.commutes, mul_smul, hm, h1]

theorem euler_mem_orderLT : W.euler ∈ Φ.orderLT 2 :=
  sum_mem fun i _ => zsmul_mem (Φ.coeff_mul_mem_orderLT (Φ.op_mem_orderLT i) _) _

variable [Algebra ℚ A]

omit [Algebra A R] in
theorem algebraMap_algebraMap_smul (q : ℚ) (m : M) :
    algebraMap A D (algebraMap ℚ A q) • m = q • m := by
  exact @map_rat_smul M M _ _ (Module.compHom M ((algebraMap A D).comp (algebraMap ℚ A))) _ _ _ _
    (AddMonoidHom.id M) q m

/-- **Good filtrations by weight spaces** exist. -/
theorem exists_isWeightProjection [Module.Finite D M] (hM : ⨆ μ, (W.eulerEnd M).eigenspace μ = ⊤) :
    ∃ (G : Φ.Filtration M) (π : Set ℤ → M →+ M), G.IsGood ∧ W.IsWeightProjection G π := by
  classical
  obtain ⟨π, hπ, hN⟩ := Module.End.exists_floor_projection hM
  have hspan : Submodule.span D {m : M | ∃ μ, m ∈ (W.eulerEnd M).eigenspace μ} = ⊤ := by
    refine eq_top_iff.2 fun m _ => ?_
    induction (hM ▸ Submodule.mem_top : m ∈ ⨆ μ, (W.eulerEnd M).eigenspace μ) using
      Submodule.iSup_induction' with
    | mem μ m hm => exact Submodule.subset_span ⟨μ, hm⟩
    | zero => exact zero_mem _
    | add x y _ _ hx hy => exact add_mem (hx trivial) (hy trivial)
  obtain ⟨s, hs, hs'⟩ := (Submodule.fg_span_iff_fg_span_finset_subset _).1
    (hspan ▸ (Module.Finite.fg_top : (⊤ : Submodule D M).FG))
  rw [hspan] at hs'
  let G := Φ.spanFiltration (s : Set M) hs'.symm
  have hsmul (q : ℚ) {j : ℕ} {m : M} (hm : m ∈ G.level j) : q • m ∈ G.level j := by
    rw [← algebraMap_algebraMap_smul (A := A) (D := D), ← W.coeff_algebraMap]
    have := G.smul_mem' (a := 0) (Φ.coeff_mem_orderLT (algebraMap A R (algebraMap ℚ A q))) hm
    rwa [zero_add] at this
  have hE (j : ℕ) : ∀ m ∈ G.level j, W.euler • m ∈ G.level j := by
    intro m hm
    induction hm using AddSubgroup.closure_induction with
    | mem x hx =>
      obtain ⟨P, hP, g, hg, rfl⟩ := hx
      obtain ⟨μ, hμ⟩ := hs hg
      rw [mem_eigenspace] at hμ
      rcases j with _ | j
      · rw [Φ.orderLT_zero, AddSubgroup.mem_bot] at hP
        rw [hP, zero_smul, smul_zero]
        exact zero_mem _
      have h1 : W.euler • P • g = (W.euler * P - P * W.euler) • g + μ • P • g := by
        have h2 : P • μ • g = μ • P • g := map_rat_smul (DistribSMul.toAddMonoidHom M P) μ g
        rw [← h2, ← hμ, sub_smul, mul_smul, mul_smul, sub_add_cancel]
      rw [h1]
      have h2 := Φ.commutator_mem_orderLT (a := 1) (b := j) W.euler_mem_orderLT hP
      rw [add_comm] at h2
      exact add_mem (AddSubgroup.subset_closure ⟨_, h2, g, hg, rfl⟩)
        (hsmul μ (AddSubgroup.subset_closure ⟨P, hP, g, hg, rfl⟩))
    | zero => rw [smul_zero]; exact zero_mem _
    | add x y _ _ hx hy => rw [smul_add]; exact add_mem hx hy
    | neg x _ hx => rw [smul_neg]; exact neg_mem hx
  have key {motive : M → Prop} (h0 : motive 0) (hadd : ∀ x y, motive x → motive y → motive (x + y))
      (h : ∀ μ, ∀ m ∈ (W.eulerEnd M).eigenspace μ, motive m) (m : M) : motive m :=
    Submodule.iSup_induction _ (motive := motive)
      (hM ▸ Submodule.mem_top : m ∈ ⨆ μ, (W.eulerEnd M).eigenspace μ) h h0 hadd
  refine ⟨G, fun S => (π S).toAddMonoidHom, spanFiltration_isGood s _, ⟨fun S T => ?_,
    fun S T m hST => ?_, ?_, fun i S => ?_, fun i S => ?_, fun a S => ?_, fun {j S m} hm => ?_⟩⟩
  · refine key (by simp) (fun x y hx hy => by simp only [map_add, hx, hy]) fun μ m hm => ?_
    change π S (π T m) = π (S ∩ T) m
    rw [hπ T μ m hm, hπ (S ∩ T) μ m hm, Set.mem_inter_iff, apply_ite (π S), hπ S μ m hm, map_zero]
    split_ifs <;> tauto
  · induction m using key with
    | h0 => simp
    | hadd x y hx hy => simp only [map_add, hx, hy]; abel
    | h μ m hm =>
      change π (S ∪ T) m = π S m + π T m
      rw [hπ _ μ m hm, hπ _ μ m hm, hπ _ μ m hm, Set.mem_union]
      by_cases hS : ⌊μ⌋ ∈ S
      · rw [if_pos (.inl hS), if_pos hS, if_neg (Set.disjoint_left.1 hST hS), add_zero]
      · rw [or_iff_right hS, if_neg hS, zero_add]
  · refine key ⟨0, fun S _ => map_zero _⟩ ?_ fun μ m hm => ?_
    · rintro x y ⟨b, hb⟩ ⟨c, hc⟩
      refine ⟨max b c, fun S hS => ?_⟩
      rw [map_add, hb S (subset_trans (Set.Icc_subset_Icc (by simp) (by simp)) hS),
        hc S (subset_trans (Set.Icc_subset_Icc (by simp) (by simp)) hS)]
    · refine ⟨⌊μ⌋.natAbs, fun S hS => (hπ S μ m hm).trans (if_pos (hS ?_))⟩
      constructor <;> omega
  · refine key (by simp) (fun x y hx hy => by simp only [smul_add, map_add, hx, hy])
      fun μ m hm => ?_
    refine (hπ S _ _ (W.coord_smul_mem_eigenspace hm i)).trans ?_
    change _ = _ • π _ m
    rw [hπ _ μ m hm, Int.floor_add_intCast, smul_ite, smul_zero]
    rfl
  · refine key (by simp) (fun x y hx hy => by simp only [smul_add, map_add, hx, hy])
      fun μ m hm => ?_
    refine (hπ S _ _ (W.op_smul_mem_eigenspace hm i)).trans ?_
    change _ = _ • π _ m
    rw [hπ _ μ m hm, Int.floor_sub_intCast, smul_ite, smul_zero]
    rfl
  · refine key (by simp) (fun x y hx hy => by simp only [smul_add, map_add, hx, hy])
      fun μ m hm => ?_
    refine (hπ S _ _ (W.algebraMap_smul_mem_eigenspace hm a)).trans ?_
    change _ = _ • π _ m
    rw [hπ _ μ m hm, smul_ite, smul_zero]
  · exact hN { toAddSubmonoid := (G.level j).toAddSubmonoid, smul_mem' := fun q _ h => hsmul q h }
      (hE j) S m hm

end DifferentialFrame.WeightedCoordinates

end
