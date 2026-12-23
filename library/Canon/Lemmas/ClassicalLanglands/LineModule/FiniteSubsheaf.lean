import Canon.Lemmas.ClassicalLanglands.LineModule.ChartSubmodule
import Canon.Lemmas.ClassicalLanglands.LineModule.GoodFiltration
import Canon.Lemmas.ClassicalLanglands.LineModule.Subsheaf

/-!
# Finitely generated subsheaves on the projective line

## Main result

* `LineSheaf.FormMap.exists_isStable`: finitely many sections of a module over the differential
  operators on the product of a base with the projective line lie in a submodule that is finitely
  generated over both charts.
-/

noncomputable section

open DifferentialFrame

namespace LineSheaf

variable {R D M₀ M₁ M : Type*} [CommRing R] [Ring D] {n : ℕ}
  [AddCommGroup M₀] [Module D M₀] [AddCommGroup M₁] [Module D M₁] [AddCommGroup M] [Module D M]
  (L : LineSheaf D M₀ M₁ M)

/-- The submodule over the intersection which a submodule over the first chart generates. -/
def extendSubmodule (P : Submodule D M₀) (hP : ∀ x ∈ P, L.coord₀ x ∈ P) : Submodule D M where
  carrier := {y | ∃ i, ∃ x ∈ P, L.res₀ x = (L.coord ^ i) y}
  zero_mem' := ⟨0, 0, zero_mem _, by rw [map_zero, map_zero]⟩
  add_mem' := by
    have h : ∀ i, ∀ x ∈ P, (L.coord₀ ^ i) x ∈ P := fun i x hx => by
      induction i with
      | zero => exact hx
      | succ i ih => rw [pow_succ']; exact hP _ ih
    rintro y z ⟨i, x, hx, hy⟩ ⟨k, w, hw, hz⟩
    refine ⟨k + i, (L.coord₀ ^ k) x + (L.coord₀ ^ i) w, add_mem (h k x hx) (h i w hw), ?_⟩
    rw [map_add, L.res₀_pow_coord₀, L.res₀_pow_coord₀, hy, hz, ← LinearEquiv.mul_apply,
      ← LinearEquiv.mul_apply, ← pow_add, ← pow_add, add_comm i k, map_add]
  smul_mem' := by
    rintro c y ⟨i, x, hx, hy⟩
    exact ⟨i, c • x, P.smul_mem c hx, by rw [map_smul, map_smul, hy]⟩

variable {L} {P : Submodule D M₀} {hP : ∀ x ∈ P, L.coord₀ x ∈ P}

theorem coord_mem_extendSubmodule {y : M} (hy : y ∈ L.extendSubmodule P hP) :
    L.coord y ∈ L.extendSubmodule P hP := by
  obtain ⟨i, x, hx, h⟩ := hy
  exact ⟨i, L.coord₀ x, hP _ hx, by
    rw [L.res₀_coord₀, h, ← LinearEquiv.mul_apply, ← LinearEquiv.mul_apply, ← pow_succ,
      ← pow_succ']⟩

theorem coord_inv_mem_extendSubmodule {y : M} (hy : y ∈ L.extendSubmodule P hP) :
    L.coord⁻¹ y ∈ L.extendSubmodule P hP := by
  obtain ⟨i, x, hx, h⟩ := hy
  exact ⟨i + 1, x, hx, by
    rw [h, pow_succ, LinearEquiv.mul_apply, ← LinearEquiv.mul_apply L.coord, mul_inv_cancel]
    rfl⟩

namespace FormMap

variable {f : L.FormMap}

theorem op_mem_extendSubmodule (h : ∀ x, f.op (L.coord x) = L.coord (f.op x) + x)
    (hP' : ∀ x ∈ P, f.op₀ x ∈ P) {y : M} (hy : y ∈ L.extendSubmodule P hP) :
    f.op y ∈ L.extendSubmodule P hP := by
  obtain ⟨i, x, hx, hy⟩ := hy
  refine ⟨i + 1, L.coord₀ (f.op₀ x) - i • x, sub_mem (hP _ (hP' _ hx)) (nsmul_mem hx i), ?_⟩
  rw [map_sub, map_nsmul, L.res₀_coord₀, f.res₀_op₀, hy, coord_op_pow h, add_sub_cancel_right]

variable {E₀ E₁ : Type*} [Ring E₀] [Ring E₁] [Module E₀ M₀] [Module E₁ M₁]
  {Φ : DifferentialFrame R D n} {Ψ₀ : DifferentialFrame (Polynomial R) E₀ (n + 1)}
  {Ψ₁ : DifferentialFrame (Polynomial R) E₁ (n + 1)}

omit [Ring E₁] [Module E₁ M₁] in
theorem extendSubmodule_span_le (h₀ : IsLineChart Φ Ψ₀ L.coord₀ f.op₀) {s : Set M₀}
    {W : Submodule D M} (hW : ∀ y ∈ W, L.coord y ∈ W) (hW' : ∀ y ∈ W, L.coord⁻¹ y ∈ W)
    (hop : ∀ y ∈ W, f.op y ∈ W) (h : ∀ g ∈ s, L.res₀ g ∈ W) :
    L.extendSubmodule _ (h₀.t_mem (Submodule.span E₀ s)) ≤ W := by
  have h1 : ∀ x ∈ Submodule.span E₀ s, L.res₀ x ∈ W := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx => exact h x hx
    | zero => rw [map_zero]; exact zero_mem _
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | smul c x _ hx =>
      exact h₀.smul_mem (W := W.comap L.res₀)
        (fun x hx => by
          rw [Submodule.mem_comap, L.res₀_coord₀]
          exact hW _ hx)
        (fun x hx => by
          rw [Submodule.mem_comap, f.res₀_op₀]
          exact hop _ hx) c hx
  rintro y ⟨i, x, hx, hy⟩
  have h2 := h1 x hx
  rw [hy] at h2
  clear hy
  induction i with
  | zero => exact h2
  | succ i ih =>
    refine ih ?_
    have h3 := hW' _ h2
    rwa [pow_succ', ← LinearEquiv.mul_apply, inv_mul_cancel_left] at h3

theorem extendSubmodule_le_flip (h₀ : IsLineChart Φ Ψ₀ L.coord₀ f.op₀)
    (h₁ : IsLineChart Φ Ψ₁ L.coord₁ f.op₁) (h : ∀ x, f.op (L.coord x) = L.coord (f.op x) + x)
    {u₀ : Set M₀} {u₁ : Set M₁}
    (hu : ∀ g ∈ u₀, ∃ i, ∃ x ∈ u₁, (L.coord ^ i) (L.res₁ x) = L.res₀ g) :
    L.extendSubmodule _ (h₀.t_mem (Submodule.span E₀ u₀)) ≤
      L.flip.extendSubmodule _ (h₁.t_mem (Submodule.span E₁ u₁)) := by
  set W := L.flip.extendSubmodule _ (h₁.t_mem (Submodule.span E₁ u₁))
  have hW : ∀ y ∈ W, L.coord y ∈ W := fun y hy => coord_inv_mem_extendSubmodule (L := L.flip) hy
  have hW' : ∀ y ∈ W, L.coord⁻¹ y ∈ W := fun y hy => coord_mem_extendSubmodule (L := L.flip) hy
  refine extendSubmodule_span_le h₀ hW hW' (fun y hy => ?_) fun g hg => ?_
  · have h2 := hW' _ (hW' _ (neg_mem (op_mem_extendSubmodule (f := f.flip) (flip_op_coord h)
      (h₁.d_mem _) hy)))
    change L.coord.symm (L.coord.symm (- -L.coord (L.coord (f.op y)))) ∈ _ at h2
    rwa [neg_neg, L.coord.symm_apply_apply, L.coord.symm_apply_apply] at h2
  · obtain ⟨i, x, hx, hg⟩ := hu g hg
    refine ⟨i, x, Submodule.subset_span hx, ?_⟩
    rw [← hg]
    change L.res₁ x = (L.coord⁻¹ ^ i) ((L.coord ^ i) (L.res₁ x))
    rw [inv_pow]
    exact ((L.coord ^ i).symm_apply_apply _).symm

/-- **Finitely generated submodules on the projective line** contain any finitely many sections. -/
theorem exists_isStable (h₀ : IsLineChart Φ Ψ₀ L.coord₀ f.op₀)
    (h₁ : IsLineChart Φ Ψ₁ L.coord₁ f.op₁) (h : ∀ x, f.op (L.coord x) = L.coord (f.op x) + x)
    (s₀ : Finset M₀) (s₁ : Finset M₁) :
    ∃ (P₀ : Submodule E₀ M₀) (P₁ : Submodule E₁ M₁) (P : Submodule D M), P₀.FG ∧ P₁.FG ∧
      (s₀ : Set M₀) ⊆ P₀ ∧ (s₁ : Set M₁) ⊆ P₁ ∧
      f.IsStable (h₀.restrictSubmodule P₀) (h₁.restrictSubmodule P₁) P := by
  classical
  choose i₀ x₀ hx₀ using fun g : M₁ => L.exists_res₀ (L.res₁ g)
  choose i₁ x₁ hx₁ using fun g : M₀ => L.exists_res₁ (L.res₀ g)
  let u₀ := s₀ ∪ s₁.image x₀
  let u₁ := s₁ ∪ s₀.image x₁
  have h2 := extendSubmodule_le_flip (u₀ := u₀) (u₁ := u₁) h₀ h₁ h fun g hg => by
    obtain hg | hg := Finset.mem_union.1 (Finset.mem_coe.1 hg)
    · exact ⟨i₁ g, x₁ g, Finset.mem_coe.2 (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hg)),
        hx₁ g⟩
    · obtain ⟨g, hg', rfl⟩ := Finset.mem_image.1 hg
      exact ⟨i₀ g, g, Finset.mem_coe.2 (Finset.mem_union_left _ hg'), (hx₀ g).symm⟩
  have h3 := extendSubmodule_le_flip (f := f.flip) (u₀ := u₁) (u₁ := u₀) h₁ h₀ (flip_op_coord h)
    fun g hg => by
      obtain hg | hg := Finset.mem_union.1 (Finset.mem_coe.1 hg)
      · exact ⟨i₀ g, x₀ g,
          Finset.mem_coe.2 (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hg)), by
            change (L.coord⁻¹ ^ i₀ g) (L.res₀ (x₀ g)) = L.res₁ g
            rw [hx₀, inv_pow]
            exact (L.coord ^ _).symm_apply_apply _⟩
      · obtain ⟨g, hg', rfl⟩ := Finset.mem_image.1 hg
        refine ⟨i₁ g, g, Finset.mem_coe.2 (Finset.mem_union_left _ hg'), ?_⟩
        change (L.coord⁻¹ ^ i₁ g) (L.res₀ g) = L.res₁ (x₁ g)
        rw [← hx₁, inv_pow]
        exact (L.coord ^ _).symm_apply_apply _
  refine ⟨Submodule.span E₀ u₀, Submodule.span E₁ u₁,
    L.extendSubmodule _ (h₀.t_mem (Submodule.span E₀ u₀)), ⟨u₀, rfl⟩, ⟨u₁, rfl⟩,
    (Finset.coe_subset.2 Finset.subset_union_left).trans Submodule.subset_span,
    (Finset.coe_subset.2 Finset.subset_union_left).trans Submodule.subset_span,
    { coord₀_mem := h₀.t_mem _
      coord₁_mem := h₁.t_mem _
      mem_iff₀ := fun y => Iff.rfl
      mem_iff₁ := fun y => ?_
      op₀_mem := h₀.d_mem _
      op₁_mem := h₁.d_mem _
      op_mem := fun y hy => op_mem_extendSubmodule h (h₀.d_mem _) hy }⟩
  rw [show y ∈ L.extendSubmodule _ (h₀.t_mem (Submodule.span E₀ (u₀ : Set M₀))) ↔
    y ∈ L.flip.extendSubmodule _ (h₁.t_mem (Submodule.span E₁ (u₁ : Set M₁))) from
      ⟨fun h => h2 h, fun h => h3 h⟩]
  refine exists_congr fun i => exists_congr fun x => and_congr_right fun hx => ?_
  change L.res₁ x = (L.coord⁻¹ ^ i) y ↔ _
  rw [inv_pow]
  exact (L.coord ^ i).eq_symm_apply

end FormMap

end LineSheaf
