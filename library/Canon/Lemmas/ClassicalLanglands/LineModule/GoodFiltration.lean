import Canon.Lemmas.ClassicalLanglands.LineModule.Chart
import Canon.Lemmas.ClassicalLanglands.LineModule.Graded

/-!
# Good filtrations on the projective line

A module over differential operators on the product of a base with the projective line that is
finitely generated over both charts has good filtrations over the charts that agree on the
intersection.

## Main result

* `LineSheaf.FormMap.exists_lineFiltration`
-/

noncomputable section

open DifferentialFrame DifferentialFrame.Filtration

namespace LineSheaf

variable {R D M₀ M₁ M : Type*} [CommRing R] [Ring D] {n : ℕ}
  [AddCommGroup M₀] [Module D M₀] [AddCommGroup M₁] [Module D M₁] [AddCommGroup M] [Module D M]
  (L : LineSheaf D M₀ M₁ M) {Φ : DifferentialFrame R D n}

/-- The filtration over the intersection which a filtration over the first chart generates. -/
def extend (G : Φ.Filtration M₀) (hG : ∀ j, ∀ x ∈ G.level j, L.coord₀ x ∈ G.level j) :
    Φ.Filtration M where
  level j :=
    { carrier := {y | ∃ i, ∃ x ∈ G.level j, L.res₀ x = (L.coord ^ i) y}
      zero_mem' := ⟨0, 0, zero_mem _, by rw [map_zero, map_zero]⟩
      add_mem' := by
        rintro y z ⟨i, x, hx, hy⟩ ⟨k, w, hw, hz⟩
        refine ⟨k + i, (L.coord₀ ^ k) x + (L.coord₀ ^ i) w, add_mem
          (FormMap.LineFiltration.pow_mem_level _ _ hG k hx)
          (FormMap.LineFiltration.pow_mem_level _ _ hG i hw), ?_⟩
        rw [map_add, L.res₀_pow_coord₀, L.res₀_pow_coord₀, hy, hz, ← LinearEquiv.mul_apply,
          ← LinearEquiv.mul_apply, ← pow_add, ← pow_add, add_comm i k, map_add]
      neg_mem' := by
        rintro y ⟨i, x, hx, hy⟩
        exact ⟨i, -x, neg_mem hx, by rw [map_neg, map_neg, hy]⟩ }
  level_zero := by
    rw [eq_bot_iff]
    rintro y ⟨i, x, hx, hy⟩
    rw [G.level_zero, AddSubgroup.mem_bot] at hx
    rw [hx, map_zero] at hy
    exact (L.coord ^ i).injective (hy.symm.trans (map_zero _).symm)
  mono' := by
    rintro j k hjk y ⟨i, x, hx, hy⟩
    exact ⟨i, x, G.mono' hjk hx, hy⟩
  exhaustive y := by
    obtain ⟨i, x, hx⟩ := L.exists_res₀ y
    obtain ⟨j, hj⟩ := G.exhaustive x
    exact ⟨j, i, x, hj, hx⟩
  smul_mem' := by
    rintro a j P y hP ⟨i, x, hx, hy⟩
    exact ⟨i, P • x, G.smul_mem' hP hx, by rw [map_smul, map_smul, hy]⟩

variable {L} {G : Φ.Filtration M₀} {hG : ∀ j, ∀ x ∈ G.level j, L.coord₀ x ∈ G.level j}

theorem mem_extend {j : ℕ} {y : M} :
    y ∈ (L.extend G hG).level j ↔ ∃ i, ∃ x ∈ G.level j, L.res₀ x = (L.coord ^ i) y := Iff.rfl

theorem coord_mem_extend {j : ℕ} {y : M} (hy : y ∈ (L.extend G hG).level j) :
    L.coord y ∈ (L.extend G hG).level j := by
  obtain ⟨i, x, hx, h⟩ := hy
  exact ⟨i, L.coord₀ x, hG _ _ hx, by
    rw [L.res₀_coord₀, h, ← LinearEquiv.mul_apply, ← LinearEquiv.mul_apply, ← pow_succ,
      ← pow_succ']⟩

theorem coord_inv_mem_extend {j : ℕ} {y : M} (hy : y ∈ (L.extend G hG).level j) :
    L.coord⁻¹ y ∈ (L.extend G hG).level j := by
  obtain ⟨i, x, hx, h⟩ := hy
  exact ⟨i + 1, x, hx, by
    rw [h, pow_succ, LinearEquiv.mul_apply, ← LinearEquiv.mul_apply L.coord, mul_inv_cancel]
    rfl⟩

/-- If a module over the intersection is filtered compatibly with the functions and the derivation,
and some generators over the first chart have degree zero, then the filtration that they generate
lies in the given one. -/
theorem extend_restrict_spanFiltration_le {E₀ : Type*} [Ring E₀] [Module E₀ M₀] {f : L.FormMap}
    {Ψ₀ : DifferentialFrame (Polynomial R) E₀ (n + 1)} (h₀ : IsLineChart Φ Ψ₀ L.coord₀ f.op₀)
    {s : Set M₀} (hs : Submodule.span E₀ s = ⊤)
    (hG : ∀ j, ∀ x ∈ (h₀.restrict (Ψ₀.spanFiltration s hs)).level j,
      L.coord₀ x ∈ (h₀.restrict (Ψ₀.spanFiltration s hs)).level j)
    {W : Φ.Filtration M} (hW : ∀ j, ∀ y ∈ W.level j, L.coord y ∈ W.level j)
    (hW' : ∀ j, ∀ y ∈ W.level j, L.coord⁻¹ y ∈ W.level j)
    (hop : ∀ j, ∀ y ∈ W.level j, f.op y ∈ W.level (j + 1)) (h : ∀ g ∈ s, L.res₀ g ∈ W.level 1)
    (j : ℕ) : (L.extend _ hG).level j ≤ W.level j := by
  have h1 : ∀ x ∈ (Ψ₀.spanFiltration s hs).level j, L.res₀ x ∈ W.level j := by
    intro x hx
    induction hx using AddSubgroup.closure_induction with
    | mem x hx =>
      obtain ⟨P, hP, g, hg, rfl⟩ := hx
      rcases j with _ | a
      · rw [Ψ₀.orderLT_zero, AddSubgroup.mem_bot] at hP
        rw [hP, zero_smul, map_zero]
        exact zero_mem _
      · exact h₀.smul_mem_of_forall (W := fun j => (W.level j).comap L.res₀.toAddMonoidHom)
          (fun {a j P x} hP hx => by
            change L.res₀ (P • x) ∈ W.level (a + j)
            rw [map_smul]
            exact W.smul_mem' hP hx)
          (fun j x hx => by
            change L.res₀ (L.coord₀ x) ∈ W.level j
            rw [L.res₀_coord₀]
            exact hW _ _ hx)
          (fun j x hx => by
            change L.res₀ (f.op₀ x) ∈ W.level (j + 1)
            rw [f.res₀_op₀]
            exact hop _ _ hx)
          (fun _ _ h => AddSubgroup.comap_mono (W.mono' h)) hP (h g hg)
    | zero => rw [map_zero]; exact zero_mem _
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | neg x _ hx => rw [map_neg]; exact neg_mem hx
  rintro y ⟨i, x, hx, hy⟩
  have h2 := h1 x hx
  rw [hy] at h2
  clear hy
  induction i with
  | zero => exact h2
  | succ i ih =>
    refine ih ?_
    have h3 := hW' _ _ h2
    rwa [pow_succ', ← LinearEquiv.mul_apply, inv_mul_cancel_left] at h3

namespace FormMap

variable {f : L.FormMap}

theorem coord_op_pow (h : ∀ x, f.op (L.coord x) = L.coord (f.op x) + x) (i : ℕ) (y : M) :
    L.coord (f.op ((L.coord ^ i) y)) = (L.coord ^ (i + 1)) (f.op y) + i • (L.coord ^ i) y := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ' _ i, LinearEquiv.mul_apply, h, map_add, ih, map_add, map_nsmul, succ_nsmul,
      ← LinearEquiv.mul_apply, ← pow_succ', ← LinearEquiv.mul_apply L.coord, add_assoc]

theorem op_mem_extend (h : ∀ x, f.op (L.coord x) = L.coord (f.op x) + x)
    (hG' : ∀ j, ∀ x ∈ G.level j, f.op₀ x ∈ G.level (j + 1)) {j : ℕ} {y : M}
    (hy : y ∈ (L.extend G hG).level j) : f.op y ∈ (L.extend G hG).level (j + 1) := by
  obtain ⟨i, x, hx, hy⟩ := hy
  refine ⟨i + 1, L.coord₀ (f.op₀ x) - i • x,
    sub_mem (hG _ _ (hG' _ _ hx)) (nsmul_mem (G.mono' j.le_succ hx) i), ?_⟩
  rw [map_sub, map_nsmul, L.res₀_coord₀, f.res₀_op₀, hy, coord_op_pow h, add_sub_cancel_right]

theorem flip_op_coord (h : ∀ x, f.op (L.coord x) = L.coord (f.op x) + x) (x : M) :
    f.flip.op (L.flip.coord x) = L.flip.coord (f.flip.op x) + x := by
  change -L.coord (L.coord (f.op (L.coord.symm x))) =
    L.coord.symm (-L.coord (L.coord (f.op x))) + x
  have h1 := h (L.coord.symm x)
  rw [L.coord.apply_symm_apply] at h1
  rw [h1, map_add, map_add, map_neg, map_add, L.coord.symm_apply_apply, L.coord.apply_symm_apply,
    L.coord.symm_apply_apply]
  abel

variable {E₀ E₁ : Type*} [Ring E₀] [Ring E₁] [Module E₀ M₀] [Module E₁ M₁]
  {Ψ₀ : DifferentialFrame (Polynomial R) E₀ (n + 1)}
  {Ψ₁ : DifferentialFrame (Polynomial R) E₁ (n + 1)}

/-- A map that raises degrees by one. -/
theorem mem_of_mem_raise {N : Type*} [AddCommGroup N] [Module D N] (G : Φ.Filtration N)
    (a : Module.End D N) (ha : ∀ j, ∀ x ∈ G.level j, a x ∈ G.level (j + 1)) :
    ∀ j, ∀ x ∈ G.raise.level j, a x ∈ G.level j := by
  rintro (_ | j) x hx
  · have hx' : x ∈ G.level 0 := hx
    rw [G.level_zero, AddSubgroup.mem_bot] at hx'
    rw [hx', map_zero]
    exact zero_mem _
  · exact ha j x (mem_raise_level.1 hx)

omit [Ring E₁] [Module E₁ M₁] in
theorem coord₀_mem_restrict (h₀ : IsLineChart Φ Ψ₀ L.coord₀ f.op₀) (G : Ψ₀.Filtration M₀) (j : ℕ)
    (x : M₀) (hx : x ∈ (h₀.restrict G).level j) : L.coord₀ x ∈ (h₀.restrict G).level j := by
  rw [← h₀.coeff_X_smul, ← zero_add j]
  exact G.smul_mem' (Ψ₀.coeff_mem_orderLT _) hx

omit [Ring E₁] [Module E₁ M₁] in
theorem op₀_mem_restrict (h₀ : IsLineChart Φ Ψ₀ L.coord₀ f.op₀) (G : Ψ₀.Filtration M₀) (j : ℕ)
    (x : M₀) (hx : x ∈ (h₀.restrict G).level j) : f.op₀ x ∈ (h₀.restrict G).level (j + 1) := by
  rw [← h₀.op_last_smul, add_comm]
  exact G.smul_mem' (Ψ₀.op_mem_orderLT _) hx

theorem extend_le_flip_extend (h₀ : IsLineChart Φ Ψ₀ L.coord₀ f.op₀)
    (h₁ : IsLineChart Φ Ψ₁ L.coord₁ f.op₁) (h : ∀ x, f.op (L.coord x) = L.coord (f.op x) + x)
    {u₀ : Set M₀} {u₁ : Set M₁} (hu₀ : Submodule.span E₀ u₀ = ⊤) (hu₁ : Submodule.span E₁ u₁ = ⊤)
    (hu : ∀ g ∈ u₀, ∃ i, ∃ x ∈ u₁, (L.coord ^ i) (L.res₁ x) = L.res₀ g) (j : ℕ) :
    (L.extend _ (coord₀_mem_restrict h₀ (Ψ₀.spanFiltration u₀ hu₀))).level j ≤
      (L.flip.extend _ (coord₀_mem_restrict (f := f.flip) h₁
        (Ψ₁.spanFiltration u₁ hu₁))).level j := by
  set W := L.flip.extend _ (coord₀_mem_restrict (f := f.flip) h₁ (Ψ₁.spanFiltration u₁ hu₁))
  have hW : ∀ j, ∀ y ∈ W.level j, L.coord y ∈ W.level j := fun j y hy =>
    coord_inv_mem_extend (L := L.flip) hy
  have hW' : ∀ j, ∀ y ∈ W.level j, L.coord⁻¹ y ∈ W.level j := fun j y hy =>
    coord_mem_extend (L := L.flip) hy
  refine extend_restrict_spanFiltration_le h₀ hu₀ _ hW hW' (fun j y hy => ?_) (fun g hg => ?_) j
  · have h2 := hW' _ _ (hW' _ _ (neg_mem (op_mem_extend (f := f.flip) (flip_op_coord h)
      (op₀_mem_restrict (f := f.flip) h₁ _) hy)))
    change L.coord.symm (L.coord.symm (- -L.coord (L.coord (f.op y)))) ∈ _ at h2
    rwa [neg_neg, L.coord.symm_apply_apply, L.coord.symm_apply_apply] at h2
  · obtain ⟨i, x, hx, hg⟩ := hu g hg
    refine ⟨i, x,
      AddSubgroup.subset_closure ⟨1, Ψ₁.one_mem_orderLT, x, hx, (one_smul _ _).symm⟩, ?_⟩
    rw [← hg]
    change L.res₁ x = (L.coord⁻¹ ^ i) ((L.coord ^ i) (L.res₁ x))
    rw [inv_pow]
    exact ((L.coord ^ i).symm_apply_apply _).symm

/-- **Good filtrations on the projective line**: a module that is finitely generated over both
charts has good filtrations there that agree on the intersection. -/
theorem exists_lineFiltration [Module.Finite E₀ M₀] [Module.Finite E₁ M₁]
    (h₀ : IsLineChart Φ Ψ₀ L.coord₀ f.op₀) (h₁ : IsLineChart Φ Ψ₁ L.coord₁ f.op₁)
    (h : ∀ x, f.op (L.coord x) = L.coord (f.op x) + x) :
    ∃ (G₀ : Ψ₀.Filtration M₀) (G₁ : Ψ₁.Filtration M₁) (F : f.LineFiltration Φ),
      G₀.IsGood ∧ G₁.IsGood ∧ F.fil₀ = h₀.restrict G₀ ∧ F.fil₁ = h₁.restrict G₁ := by
  classical
  obtain ⟨s₀, hs₀⟩ := (Module.Finite.fg_top : (⊤ : Submodule E₀ M₀).FG)
  obtain ⟨s₁, hs₁⟩ := (Module.Finite.fg_top : (⊤ : Submodule E₁ M₁).FG)
  choose i₀ x₀ hx₀ using fun g : M₁ => L.exists_res₀ (L.res₁ g)
  choose i₁ x₁ hx₁ using fun g : M₀ => L.exists_res₁ (L.res₀ g)
  let u₀ := s₀ ∪ s₁.image x₀
  let u₁ := s₁ ∪ s₀.image x₁
  have hu₀ : Submodule.span E₀ (u₀ : Set M₀) = ⊤ := by
    rw [eq_top_iff, ← hs₀]
    exact Submodule.span_mono (Finset.coe_subset.2 Finset.subset_union_left)
  have hu₁ : Submodule.span E₁ (u₁ : Set M₁) = ⊤ := by
    rw [eq_top_iff, ← hs₁]
    exact Submodule.span_mono (Finset.coe_subset.2 Finset.subset_union_left)
  have h2 := extend_le_flip_extend h₀ h₁ h hu₀ hu₁ fun g hg => by
    obtain hg | hg := Finset.mem_union.1 (Finset.mem_coe.1 hg)
    · exact ⟨i₁ g, x₁ g, Finset.mem_coe.2 (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hg)),
        hx₁ g⟩
    · obtain ⟨g, hg', rfl⟩ := Finset.mem_image.1 hg
      exact ⟨i₀ g, g, Finset.mem_coe.2 (Finset.mem_union_left _ hg'), (hx₀ g).symm⟩
  have h3 := extend_le_flip_extend (f := f.flip) h₁ h₀ (flip_op_coord h) hu₁ hu₀ fun g hg => by
    obtain hg | hg := Finset.mem_union.1 (Finset.mem_coe.1 hg)
    · exact ⟨i₀ g, x₀ g, Finset.mem_coe.2 (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hg)),
        by
          change (L.coord⁻¹ ^ i₀ g) (L.res₀ (x₀ g)) = L.res₁ g
          rw [hx₀, inv_pow]
          exact (L.coord ^ _).symm_apply_apply _⟩
    · obtain ⟨g, hg', rfl⟩ := Finset.mem_image.1 hg
      refine ⟨i₁ g, g, Finset.mem_coe.2 (Finset.mem_union_left _ hg'), ?_⟩
      change (L.coord⁻¹ ^ i₁ g) (L.res₀ g) = L.res₁ (x₁ g)
      rw [← hx₁, inv_pow]
      exact (L.coord ^ _).symm_apply_apply _
  refine ⟨Ψ₀.spanFiltration (u₀ : Set M₀) hu₀, Ψ₁.spanFiltration (u₁ : Set M₁) hu₁,
    { fil₀ := h₀.restrict _
      fil₁ := h₁.restrict _
      fil := L.extend _ (coord₀_mem_restrict h₀ _)
      coord₀_mem := coord₀_mem_restrict h₀ _
      coord₁_mem := coord₀_mem_restrict (f := f.flip) h₁ _
      op₀_mem := mem_of_mem_raise _ _ (op₀_mem_restrict h₀ _)
      op₁_mem := mem_of_mem_raise _ _ (op₀_mem_restrict (f := f.flip) h₁ _)
      op_mem := mem_of_mem_raise _ _ fun j y hy => op_mem_extend h (op₀_mem_restrict h₀ _) hy
      mem_iff₀ := fun j y => Iff.rfl
      mem_iff₁ := fun j y => ⟨fun hy => ?_, fun hy => ?_⟩ },
    spanFiltration_isGood u₀ hu₀, spanFiltration_isGood u₁ hu₁, rfl, rfl⟩
  · obtain ⟨i, x, hx, hy⟩ := h2 j hy
    refine ⟨i, x, hx, ?_⟩
    change L.res₁ x = (L.coord⁻¹ ^ i) y at hy
    rw [hy, inv_pow]
    exact (L.coord ^ i).apply_symm_apply y
  · obtain ⟨i, x, hx, hy⟩ := hy
    obtain ⟨k, z, hz, hy'⟩ := h3 j (x := y) ⟨i, x, hx, by
      change L.res₁ x = (L.coord⁻¹ ^ i) y
      rw [← hy, inv_pow]
      exact ((L.coord ^ i).symm_apply_apply _).symm⟩
    refine ⟨k, z, hz, ?_⟩
    change L.res₀ z = ((L.coord⁻¹)⁻¹ ^ k) y at hy'
    rwa [inv_inv] at hy'

end FormMap

end LineSheaf
