/-
The neck relation: a circle beside a strand can be cut.
-/
import Canon.Lemmas.BarNatan.DiskCob3.FourTube
import Canon.Lemmas.BarNatan.DiskCob3.Slab
import Canon.Lemmas.BarNatan.DiskCob3.WindowSurface

/-!
# The neck relation

A circle that bounds a disc `D` dies and is born again.  If a strand passes `D` on the left and
on the right, then a ball meets this cobordism in four discs: the lids that close the two parts of
the wall over the circle, and a disc in the curtain over the strand on each side.  The relation
`4Tu` for these discs expresses the identity by surfaces that begin with the death of the circle or
end with its birth.

## Main definitions

* `BarNatan.DiskCob3.AddsDisc.merge`, `BarNatan.DiskCob3.AddsDisc.split`: the circle merges with
  the strand on its left, and it splits off the strand on its right.
* `BarNatan.DiskCob3.AddsDisc.tube`: a tube between the two sides of the strand.

## Main results

* `BarNatan.DiskCob3.AddsDisc.neck`: the neck relation.
-/

open Set Metric Topology Filter CategoryTheory

noncomputable section

namespace BarNatan.DiskCob3

open CylinderCobordism (solidCylinder)
open EmbeddedCob3 (stack curtain mem_curtain)

/-! ### Heights -/

/-- A continuous increasing function that stays near a line is an isomorphism of the real line. -/
theorem exists_orderIso_eq {f : ℝ → ℝ} (hf : Continuous f) (hm : StrictMono f) {a b : ℝ}
    (ha : 0 < a) (h : ∀ t, a * t - b ≤ f t ∧ f t ≤ a * t + b) : ∃ g : ℝ ≃o ℝ, ∀ t, g t = f t := by
  have h1 : Tendsto (fun t : ℝ => a * t) atTop atTop := tendsto_id.const_mul_atTop ha
  have h2 : Tendsto (fun t : ℝ => a * t) atBot atBot := tendsto_id.const_mul_atBot ha
  exact ⟨hm.orderIsoOfSurjective f (hf.surjective
    (tendsto_atTop_mono (fun t => (h t).1) (tendsto_atTop_add_const_right _ (-b) h1))
    (tendsto_atBot_mono (fun t => (h t).2) (tendsto_atBot_add_const_right _ b h2))), fun t => rfl⟩

/-- Heights for the levels of the relation `4Tu`. -/
theorem exists_heights : ∃ ψ : ℝ ≃o ℝ, 0 < ψ (-4) ∧ ψ (-3) = 1 / 8 ∧ ψ (-2) = 1 / 4 ∧
    ψ (-1) = 7 / 16 ∧ ψ 1 = 9 / 16 ∧ ψ 2 = 3 / 4 ∧ ψ 3 = 7 / 8 ∧ ψ 4 < 1 := by
  obtain ⟨ψ, hψ⟩ := exists_orderIso_eq (a := 1 / 16) (b := 1) (f := fun t => 1 / 2 +
    max (min (t / 16) (max (3 * t / 16 + 1 / 8) (max (t / 8) (t / 16 - 3 / 16))))
      (min (3 * t / 16 - 1 / 8) (min (t / 8) (t / 16 + 3 / 16)))) (by fun_prop)
    (fun s t h => by
      refine add_lt_add_right (max_lt_max (min_lt_min (by linarith) (max_lt_max (by linarith)
        (max_lt_max (by linarith) (by linarith)))) (min_lt_min (by linarith) (min_lt_min
        (by linarith) (by linarith)))) _) (by norm_num) fun t => by
      constructor
      · have h1 : t / 16 - 3 / 16 ≤ max (min (t / 16)
            (max (3 * t / 16 + 1 / 8) (max (t / 8) (t / 16 - 3 / 16))))
            (min (3 * t / 16 - 1 / 8) (min (t / 8) (t / 16 + 3 / 16))) :=
          le_max_of_le_left (le_min (by linarith) (le_max_of_le_right (le_max_right _ _)))
        linarith
      · have h1 : max (min (t / 16) (max (3 * t / 16 + 1 / 8) (max (t / 8) (t / 16 - 3 / 16))))
            (min (3 * t / 16 - 1 / 8) (min (t / 8) (t / 16 + 3 / 16))) ≤ t / 16 + 3 / 16 :=
          max_le (min_le_of_left_le (by linarith)) (min_le_of_right_le (min_le_right _ _))
        linarith
  refine ⟨ψ, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [hψ] <;> norm_num [max_def, min_def]

/-- Heights that move the levels of a death, a tube and a birth. -/
theorem exists_reparam : ∃ θ : ℝ ≃o ℝ, θ 0 = 0 ∧ θ (1 / 4) = 1 / 8 ∧ θ (7 / 16) = 5 / 16 ∧
    θ (9 / 16) = 7 / 16 ∧ θ (3 / 4) = 3 / 4 ∧ θ 1 = 1 := by
  obtain ⟨θ, hθ⟩ := exists_orderIso_eq (a := 1) (b := 1)
    (f := fun t => min t (max (t / 2) (max (t - 1 / 8) (2 * t - 3 / 4)))) (by fun_prop)
    (fun s t h => min_lt_min h (max_lt_max (by linarith) (max_lt_max (by linarith)
      (by linarith)))) one_pos fun t =>
      ⟨le_min (by linarith) (le_max_of_le_right (le_max_of_le_left (by linarith))),
        min_le_of_left_le (by linarith)⟩
  refine ⟨θ, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [hθ] <;> norm_num [max_def, min_def]

/-! ### The relation `4Tu` in a window -/

/-- The half-spaces on the two sides of a window, together with the column over the square at the
levels in `J` and a piece over the set `Q` at the levels in `K`. -/
def windowSolid (J : Set ℝ) (Q : Set ℂ) (K : Set ℝ) : Set (ℂ × ℝ) :=
  sides ×ˢ univ ∪ square ×ˢ J ∪ Q ×ˢ K

/-- Whether a point lies in such a solid depends only on how its level lies to `J` and `K`. -/
theorem windowSolid_iff {J J' K K' : Set ℝ} {t t' : ℝ} (hJ : t ∈ J ↔ t' ∈ J') (hK : t ∈ K ↔ t' ∈ K')
    (Q : Set ℂ) (w : ℂ) : (w, t) ∈ windowSolid J Q K ↔ (w, t') ∈ windowSolid J' Q K' :=
  or_congr (or_congr Iff.rfl (and_congr_right' hJ)) (and_congr_right' hK)

/-- Such a solid without the further piece. -/
theorem windowSolid_empty (J : Set ℝ) (Q : Set ℂ) :
    windowSolid J Q ∅ = sides ×ˢ univ ∪ square ×ˢ J := by
  rw [windowSolid, prod_empty, union_empty]

/-- In the ball the new surface of the relation `4Tu` is the boundary of a solid. -/
theorem mem_replaceInBall_apply_iff {e : ℂ × ℝ → ℂ × ℝ} (he : e.Injective) {W C : Set (ℂ × ℝ)}
    {x : ℂ × ℝ} : e x ∈ replaceInBall e W C ↔
      x ∈ closedBall 0 4 ∧ x ∈ frontier W ∨ x ∉ closedBall 0 4 ∧ e x ∈ C := by
  rw [replaceInBall, mem_union, he.mem_set_image, Set.mem_sdiff, he.mem_set_image, or_comm,
    and_comm (b := x ∉ _)]
  rfl

variable {φ : ℂ → ℂ} {S D : Set ℂ} {V W P : Set (ℂ × ℝ)}

/-- The boundary of a solid with other heights. -/
theorem mem_frontier_heights (ψ : ℝ ≃o ℝ) (h : ∀ w s, (w, s) ∈ W ↔ (w, ψ s) ∈ V) (w : ℂ) (s : ℝ) :
    (w, s) ∈ frontier W ↔ (w, ψ s) ∈ frontier V := by
  let g : (ℂ × ℝ) ≃ₜ (ℂ × ℝ) := (Homeomorph.refl ℂ).prodCongr ψ.toHomeomorph
  rw [show W = g ⁻¹' V from ext fun x => h x.1 x.2, ← g.preimage_frontier]
  rfl

/-- In a window the new surface of the relation `4Tu` is the boundary of a solid. -/
theorem replaceInBall_windowSurface (hφ : φ.Injective) (ψ : ℝ ≃o ℝ)
    (hψ : ∀ s ∈ Icc (-4 : ℝ) 4, ψ s ∈ Icc (0 : ℝ) 1) (hP : IsClosed P) (hP' : P ⊆ closedBall 0 4)
    (hW : ∀ w s, (w, s) ∈ W ↔ (w, ψ s) ∈ V) {V₀ : Set (ℂ × ℝ)}
    (hV : ∀ w s, (w, s) ∉ P → ((w, ψ s) ∈ V₀ ↔ (w, ψ s) ∈ V)) :
    replaceInBall (Prod.map φ ψ) W (windowSurface S φ V₀) = windowSurface S φ V := by
  have he : (Prod.map φ ψ).Injective := hφ.prodMap ψ.injective
  ext ⟨z, t⟩
  obtain ⟨s, rfl⟩ := ψ.surjective t
  by_cases hz : z ∈ range φ
  · obtain ⟨w, rfl⟩ := hz
    rw [show (φ w, ψ s) = Prod.map φ ψ (w, s) from rfl, mem_replaceInBall_apply_iff he,
      Prod.map_apply, apply_mem_windowSurface hφ, apply_mem_windowSurface hφ,
      mem_frontier_heights ψ hW]
    by_cases hx : (w, s) ∈ closedBall (0 : ℂ × ℝ) 4
    · have hs : s ∈ Icc (-4 : ℝ) 4 := by
        rw [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff, Real.norm_eq_abs, abs_le] at hx
        exact hx.2
      simp [hx, hψ s hs]
    · have h1 : (w, ψ s) ∈ frontier V₀ ↔ (w, ψ s) ∈ frontier V := by
        let g : (ℂ × ℝ) ≃ₜ (ℂ × ℝ) := (Homeomorph.refl ℂ).prodCongr ψ.toHomeomorph
        refine mem_frontier_congr (O := g.symm ⁻¹' Pᶜ) (hP.isOpen_compl.preimage g.symm.continuous)
          (fun x hx => ?_) (x := g (w, s)) fun h => hx (hP' (g.symm_apply_apply (w, s) ▸ h))
        have h2 := hV (g.symm x).1 (g.symm x).2 hx
        exact (g.apply_symm_apply x) ▸ h2
      simp only [hx, h1, false_and, false_or, not_false_eq_true, true_and]
  · have h1 : (z, ψ s) ∉ range (Prod.map φ ψ) := by
      rintro ⟨x, hx⟩
      exact hz ⟨x.1, congrArg Prod.fst hx⟩
    have h2 : (z, ψ s) ∈ replaceInBall (Prod.map φ ψ) W (windowSurface S φ V₀) ↔
        (z, ψ s) ∈ windowSurface S φ V₀ := by
      refine (or_iff_left fun h => h1 (image_subset_range _ _ h)).trans
        (and_iff_left fun h => h1 (image_subset_range _ _ h))
    rw [h2, mem_windowSurface_of_notMem hz, mem_windowSurface_of_notMem hz]

variable {B : Set ℂ} {S T : DiskCob3 B} {Q : Set ℂ}

/-- The levels of the two parts of the wall over a circle that dies and is born again. -/
def lidLevels : Set ℝ := Iic (1 / 4) ∪ Ici (3 / 4)

/-- The circle that bounds the disc `D` dies and is born again. -/
theorem IsWindow.stack_deathSurface_birthSurface {S : Set ℂ} (hφ : IsWindow S D φ) (Q : Set ℂ) :
    stack (deathSurface S D) (birthSurface S D) =
      windowSurface S φ (windowSolid lidLevels Q ∅) := by
  rw [hφ.deathSurface_eq, hφ.birthSurface_eq, ← windowSolid_empty _ Q, ← windowSolid_empty _ Q]
  refine stack_windowSurface hφ.injective (ε := 1 / 4) (by norm_num) (fun w t ht => ?_)
    fun w t ht => ?_
  · refine windowSolid_iff ?_ (iff_of_false id id) Q w
    rw [lidLevels, mem_union, mem_Iic, mem_Ici, mem_Ici, or_iff_right (by linarith)]
    constructor <;> intro h <;> linarith
  · refine windowSolid_iff ?_ (iff_of_false id id) Q w
    rw [lidLevels, mem_union, mem_Iic, mem_Ici, mem_Iic, or_iff_left (by linarith)]
    constructor <;> intro h <;> linarith

/-- The relation `4Tu` for a circle that dies and is born again in a window. -/
theorem AddsDisc.exists_fourTube (h : AddsDisc S T D) (hφ : IsWindow S.curve D φ) :
    ∃ (h₁₂ : IsCobordism T T
        (windowSurface S.curve φ (windowSolid lidLevels square (Icc (1 / 8) (7 / 8)))))
      (h₃₄ : IsCobordism T T (windowSurface S.curve φ
        (windowSolid lidLevels (Icc (-3) 3 ×ℂ Icc (3 / 2) 2) (Icc (7 / 16) (9 / 16)))))
      (h₁₃ : IsCobordism T T (windowSurface S.curve φ
        (windowSolid lidLevels (Icc (-3) 0 ×ℂ Icc (-1) 1) (Icc (3 / 4) (7 / 8)))))
      (h₂₄ : IsCobordism T T (windowSurface S.curve φ
        (windowSolid lidLevels (Icc 0 3 ×ℂ Icc (-1) 1) (Icc (1 / 8) (1 / 4))))),
      DiskCob3l.homMk _ h₁₂ + DiskCob3l.homMk _ h₃₄ =
        DiskCob3l.homMk _ h₁₃ + DiskCob3l.homMk _ h₂₄ := by
  obtain ⟨ψ, h4, h3, h2, h1, h1', h2', h3', h4'⟩ := exists_heights
  have he : IsOpenEmbedding (Prod.map φ ψ) :=
    hφ.isOpenEmbedding.prodMap ψ.toHomeomorph.isOpenEmbedding
  have hψ : ∀ s ∈ Icc (-4 : ℝ) 4, 0 < ψ s ∧ ψ s < 1 := fun s hs =>
    ⟨h4.trans_le (ψ.monotone hs.1), (ψ.monotone hs.2).trans_lt h4'⟩
  have hlid : ∀ s, s ∈ Iic (-2 : ℝ) ∪ Ici 2 ↔ ψ s ∈ lidLevels := fun s => by
    rw [lidLevels, mem_union, mem_union, mem_Iic, mem_Ici, mem_Iic, mem_Ici, ← h2, ← h2',
      ψ.le_iff_le, ψ.le_iff_le]
  have hblocks : ∀ (Q : Set ℂ) (K K' : Set ℝ), (∀ s, s ∈ K ↔ ψ s ∈ K') → ∀ w s,
      (w, s) ∈ blocks ∪ Q ×ˢ K ↔ (w, ψ s) ∈ windowSolid lidLevels Q K' := fun Q K K' hK w s => by
    rw [← windowSolid_iff (hlid s) (hK s)]
    refine or_congr_left ?_
    simp only [blocks, square, sides, mem_union, mem_prod, Complex.mem_reProdIm]
    tauto
  have hcb : ∀ {x : ℂ × ℝ}, x ∈ closedBall (0 : ℂ × ℝ) 4 → x.2 ∈ Icc (-4 : ℝ) 4 := fun {x} hx => by
    rw [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff, Real.norm_eq_abs, abs_le] at hx
    exact hx.2
  set C := stack (deathSurface S.curve D) (birthSurface S.curve D) with hC_def
  have hC : IsCobordism T T C := h.isCobordism_death.stack h.isCobordism_birth
  have hball : Prod.map φ ψ '' closedBall 0 4 ⊆ interior solidCylinder := by
    rintro _ ⟨⟨w, s⟩, hx, rfl⟩
    exact mem_interior_solidCylinder.2
      ⟨mem_ball_zero_iff.1 (hφ.range_subset ⟨w, rfl⟩), hψ s (hcb hx)⟩
  have hmem : ∀ x ∈ closedBall (0 : ℂ × ℝ) 4, (Prod.map φ ψ x ∈ C ↔ x ∈ frontier blocks) := by
    rintro ⟨w, s⟩ hx
    have hs := hψ s (hcb hx)
    rw [hC_def, hφ.stack_deathSurface_birthSurface ∅, Prod.map_apply,
      apply_mem_windowSurface hφ.injective, and_iff_right ⟨hs.1.le, hs.2.le⟩,
      ← mem_frontier_heights ψ (hblocks ∅ ∅ ∅ fun s => iff_of_false id id), prod_empty, union_empty]
  have hdiscs : C ∩ Prod.map φ ψ '' closedBall 0 4 =
      Prod.map φ ψ '' (closedBall 0 4 ∩ frontier blocks) := by
    ext p
    constructor
    · rintro ⟨hp, x, hx, rfl⟩
      exact ⟨x, ⟨hx, (hmem x hx).1 hp⟩, rfl⟩
    · rintro ⟨x, ⟨hx, hx'⟩, rfl⟩
      exact ⟨(hmem x hx).2 hx', x, hx, rfl⟩
  have key : ∀ {a b a' b' c d : ℝ} (K' : Set ℝ), -3 ≤ a → b ≤ 3 → -2 ≤ a' → b' ≤ 2 → -4 ≤ c →
      d ≤ 4 → (∀ s, s ∈ Icc c d ↔ ψ s ∈ K') →
        replaceInBall (Prod.map φ ψ) (blocks ∪ (Icc a b ×ℂ Icc a' b') ×ˢ Icc c d) C =
          windowSurface S.curve φ (windowSolid lidLevels (Icc a b ×ℂ Icc a' b') K') := by
    intro a b a' b' c d K' ha hb ha' hb' hc hd hK
    rw [hC_def, hφ.stack_deathSurface_birthSurface (Icc a b ×ℂ Icc a' b')]
    refine replaceInBall_windowSurface (P := (Icc a b ×ℂ Icc a' b') ×ˢ Icc c d) hφ.injective ψ
      (fun s hs => ⟨(hψ s hs).1.le, (hψ s hs).2.le⟩)
      ((isClosed_Icc.reProdIm isClosed_Icc).prod isClosed_Icc) ?_ (hblocks _ _ _ hK)
      fun w s hP => ?_
    · rintro ⟨w, s⟩ ⟨⟨h1, h2⟩, h3⟩
      have h1 : w.re ∈ Icc a b := h1
      have h2 : w.im ∈ Icc a' b' := h2
      rw [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff, Real.norm_eq_abs, abs_le]
      refine ⟨abs_le_of_sq_le_sq' ?_ (by norm_num) |>.2, by linarith [h3.1], by linarith [h3.2]⟩
      rw [Complex.sq_norm, Complex.normSq_apply]
      nlinarith [h1.1, h1.2, h2.1, h2.2]
    · have h1 : ¬(w ∈ Icc a b ×ℂ Icc a' b' ∧ ψ s ∈ K') := fun h => hP ⟨h.1, (hK s).2 h.2⟩
      exact or_congr_right (iff_of_false (fun h => h.2) h1)
  have hcob := fun P hP => isCobordism_replaceInBall hC he hball hdiscs (P := P) hP
  have final : ∀ {C₁ C₂ C₃ C₄ : Set (ℂ × ℝ)},
      replaceInBall (Prod.map φ ψ) (blocks ∪ box₁₂) C = C₁ →
      replaceInBall (Prod.map φ ψ) (blocks ∪ box₃₄) C = C₂ →
      replaceInBall (Prod.map φ ψ) (blocks ∪ box₁₃) C = C₃ →
      replaceInBall (Prod.map φ ψ) (blocks ∪ box₂₄) C = C₄ →
      ∃ (h₁ : IsCobordism T T C₁) (h₂ : IsCobordism T T C₂) (h₃ : IsCobordism T T C₃)
        (h₄ : IsCobordism T T C₄), DiskCob3l.homMk _ h₁ + DiskCob3l.homMk _ h₂ =
          DiskCob3l.homMk _ h₃ + DiskCob3l.homMk _ h₄ := by
    rintro _ _ _ _ rfl rfl rfl rfl
    exact ⟨hcob _ (by tauto), hcob _ (by tauto), hcob _ (by tauto), hcob _ (by tauto),
      DiskCob3l.homMk_add_homMk hC he hball hdiscs _ _ _ _⟩
  have hIcc : ∀ {a b c d : ℝ}, ψ a = c → ψ b = d → ∀ s, s ∈ Icc a b ↔ ψ s ∈ Icc c d := by
    rintro a b _ _ rfl rfl s
    exact and_congr ψ.le_iff_le.symm ψ.le_iff_le.symm
  exact final
    (key _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (hIcc h3 h3'))
    (key _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (hIcc h1 h1'))
    (key _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (hIcc h2' h3'))
    (key _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (hIcc h3 h2))

/-! ### Merging, splitting and the tube -/

/-- At levels at which a solid in a window is vertical, so is its surface. -/
theorem IsWindow.mem_windowSurface_iff_of_level {S : Set ℂ} (hφ : IsWindow S D φ) {J K O : Set ℝ}
    (hO : IsOpen O) {p : Prop} (hJ : ∀ t ∈ O, (t ∈ J ↔ p)) (hK : ∀ t ∈ O, t ∉ K) {t : ℝ}
    (ht : t ∈ O) (ht' : t ∈ Icc (0 : ℝ) 1) (z : ℂ) :
    (z, t) ∈ windowSurface S φ (windowSolid J Q K) ↔ z ∈ S ∨ z ∈ frontier D ∧ p := by
  have hp : IsClosed {_t : ℝ | p} ∧ frontier {_t : ℝ | p} = ∅ := by
    by_cases h : p <;> simp [h]
  have h1 := mem_windowSurface_iff (S := S) (φ := φ) (V := windowSolid J Q K)
    (W := sides ×ˢ univ ∪ square ×ˢ {_t : ℝ | p}) hφ.injective (Homeomorph.refl ℝ) hO
    (fun w t ht => ?_) ht ht' ht' z
  · refine h1.trans ((hφ.mem_windowSurface_column hp.1).trans ((and_iff_right ht').trans ?_))
    rw [hp.2]
    exact or_congr_right (or_iff_left fun h => h.2)
  · exact (or_iff_left fun h => hK t ht h.2).trans (or_congr_right (and_congr_right' (hJ t ht)))

/-- The part of a surface in a window between two levels at which it is vertical. -/
theorem IsWindow.isCobordism_slab {S : Set ℂ} (hφ : IsWindow S D φ) {X Y X' Y' : DiskCob3 B}
    {J K J' K' : Set ℝ} (hW : IsCobordism X Y (windowSurface S φ (windowSolid J Q K))) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) {ε : ℝ} (hε : 0 < ε)
    (hJ : ∀ t, -ε < t → t < 1 + ε → (t ∈ J' ↔ a + (b - a) * t ∈ J))
    (hK : ∀ t, -ε < t → t < 1 + ε → (t ∈ K' ↔ a + (b - a) * t ∈ K)) {p q : Prop}
    (hX : ∀ z, z ∈ X'.curve ↔ z ∈ S ∨ z ∈ frontier D ∧ p)
    (hY : ∀ z, z ∈ Y'.curve ↔ z ∈ S ∨ z ∈ frontier D ∧ q)
    (hJb : ∀ t ∈ Ioo (b - ε) (b + ε), (t ∈ J ↔ p)) (hKb : ∀ t ∈ Ioo (b - ε) (b + ε), t ∉ K)
    (hJa : ∀ t ∈ Ioo (a - ε) (a + ε), (t ∈ J ↔ q)) (hKa : ∀ t ∈ Ioo (a - ε) (a + ε), t ∉ K) :
    IsCobordism X' Y' (windowSurface S φ (windowSolid J' Q K')) := by
  have hba : 0 < b - a := sub_pos.2 hab
  have h1 := hW.slab (T := X') (T' := Y') ha hab hb (by
    filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds (sub_lt_self b hε) (lt_add_of_pos_right b hε)),
      nhdsWithin_le_nhds (Ioi_mem_nhds (ha.trans_lt hab)), self_mem_nhdsWithin] with t ht h0 ht' z
    rw [hX, hφ.mem_windowSurface_iff_of_level isOpen_Ioo hJb hKb ht
      ⟨(mem_Ioi.1 h0).le, (mem_Iic.1 ht').trans hb⟩]) (by
    filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds (sub_lt_self a hε) (lt_add_of_pos_right a hε)),
      nhdsWithin_le_nhds (Iio_mem_nhds (hab.trans_le hb)), self_mem_nhdsWithin] with t ht h0 ht' z
    rw [hY, hφ.mem_windowSurface_iff_of_level isOpen_Ioo hJa hKa ht
      ⟨ha.trans (mem_Ici.1 ht'), (mem_Iio.1 h0).le⟩])
  convert h1 using 1
  have key : ∀ z, ∀ t ∈ Icc (0 : ℝ) 1, ((z, t) ∈ windowSurface S φ (windowSolid J' Q K') ↔
      (z, a + (b - a) * t) ∈ windowSurface S φ (windowSolid J Q K)) := fun z t ht =>
    mem_windowSurface_iff hφ.injective ((Homeomorph.mulLeft₀ (b - a) hba.ne').trans
      (Homeomorph.addLeft a)) (isOpen_Ioo (a := -ε) (b := 1 + ε))
      (fun w t ht => windowSolid_iff (hJ t ht.1 ht.2) (hK t ht.1 ht.2) Q w)
      ⟨by linarith [ht.1], by linarith [ht.2]⟩ ht
      (show a + (b - a) * t ∈ Icc (0 : ℝ) 1 from
        ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩) z
  ext ⟨z, t⟩
  exact ⟨fun h => ⟨h.1, (key z t h.1).1 h⟩, fun h => (key z t h.1).2 h.2⟩

/-- The levels of the two columns of the relation `4Tu`. -/
theorem mem_lidLevels {t : ℝ} : t ∈ lidLevels ↔ t ≤ 1 / 4 ∨ 3 / 4 ≤ t := Iff.rfl

namespace AddsDisc

variable (h : AddsDisc S T D) (hφ : IsWindow S.curve D φ)

include h

/-- The larger state consists of the smaller one and the boundary of `D`. -/
theorem mem_iff_true (z : ℂ) : z ∈ T.curve ↔ z ∈ S.curve ∨ z ∈ frontier D ∧ True := by
  rw [h.curve_eq, and_true]
  rfl

include hφ

/-- The surface by which the boundary of `D` merges with the strand on its left is a cobordism. -/
theorem isCobordism_merge : IsCobordism T S (windowSurface S.curve φ
    (windowSolid (Ici (1 / 2)) (Icc (-3) 0 ×ℂ Icc (-1) 1) (Icc (1 / 2) (3 / 4)))) := by
  obtain ⟨-, -, h₁₃, -⟩ := h.exists_fourTube hφ
  refine hφ.isCobordism_slab h₁₃ (a := 1 / 2) (b := 1) (ε := 1 / 8) (by norm_num) (by norm_num)
    le_rfl (by norm_num) (fun t ht ht' => ?_) (fun t ht ht' => ?_) h.mem_iff_true
    (fun _ => (or_iff_left And.right).symm) (fun t ht => ?_) (fun t ht ht' => ?_) (fun t ht => ?_)
    fun t ht ht' => ?_
  · rw [mem_lidLevels, mem_Ici, or_iff_right (by linarith)]
    constructor <;> intro h <;> linarith
  · constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
  · exact iff_true_intro (mem_lidLevels.2 (Or.inr (by linarith [ht.1])))
  · linarith [ht.1, ht'.2]
  · exact iff_of_false (fun h' => (mem_lidLevels.1 h').elim (fun h' => by linarith [ht.1])
      fun h' => by linarith [ht.2]) id
  · linarith [ht.2, ht'.1]

/-- The surface by which the boundary of `D` splits off the strand on its right is a cobordism. -/
theorem isCobordism_split : IsCobordism S T (windowSurface S.curve φ
    (windowSolid (Iic (1 / 2)) (Icc 0 3 ×ℂ Icc (-1) 1) (Icc (1 / 4) (1 / 2)))) := by
  obtain ⟨-, -, -, h₂₄, -⟩ := h.exists_fourTube hφ
  refine hφ.isCobordism_slab h₂₄ (a := 0) (b := 1 / 2) (ε := 1 / 16) le_rfl (by norm_num)
    (by norm_num) (by norm_num) (fun t ht ht' => ?_) (fun t ht ht' => ?_)
    (fun _ => (or_iff_left And.right).symm) h.mem_iff_true (fun t ht => ?_) (fun t ht ht' => ?_)
    (fun t ht => ?_) fun t ht ht' => ?_
  · rw [mem_lidLevels, mem_Iic, or_iff_left (by linarith)]
    constructor <;> intro h <;> linarith
  · constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
  · exact iff_of_false (fun h' => (mem_lidLevels.1 h').elim (fun h' => by linarith [ht.1])
      fun h' => by linarith [ht.2]) id
  · linarith [ht.1, ht'.2]
  · exact iff_true_intro (mem_lidLevels.2 (Or.inl (by linarith [ht.2])))
  · linarith [ht.2, ht'.1]

/-- The curtain with a tube between the two strands is a cobordism. -/
theorem isCobordism_tube : IsCobordism S S (windowSurface S.curve φ
    (windowSolid ∅ (Icc (-3) 3 ×ℂ Icc (3 / 2) 2) (Icc (1 / 4) (3 / 4)))) := by
  obtain ⟨-, h₃₄, -⟩ := h.exists_fourTube hφ
  refine hφ.isCobordism_slab h₃₄ (a := 3 / 8) (b := 5 / 8) (ε := 1 / 32) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (fun t ht ht' => ?_) (fun t ht ht' => ?_)
    (fun _ => (or_iff_left And.right).symm) (fun _ => (or_iff_left And.right).symm)
    (fun t ht => ?_) (fun t ht ht' => ?_) (fun t ht => ?_) fun t ht ht' => ?_
  · exact iff_of_false id fun h' => (mem_lidLevels.1 h').elim (fun h' => by linarith)
      fun h' => by linarith
  · constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
  · exact iff_of_false (fun h' => (mem_lidLevels.1 h').elim (fun h' => by linarith [ht.1])
      fun h' => by linarith [ht.2]) id
  · linarith [ht.1, ht'.2]
  · exact iff_of_false (fun h' => (mem_lidLevels.1 h').elim (fun h' => by linarith [ht.1])
      fun h' => by linarith [ht.2]) id
  · linarith [ht.2, ht'.1]

/-- The circle that bounds `D` merges with the strand on its left. -/
def merge : T ⟶ S := homMk _ (h.isCobordism_merge hφ)

/-- The circle that bounds `D` splits off the strand on its right. -/
def split : S ⟶ T := homMk _ (h.isCobordism_split hφ)

/-- A tube between the two sides of the strand, behind the disc `D`. -/
def tube : S ⟶ S := homMk _ (h.isCobordism_tube hφ)

/-- The tube may lie between other levels. -/
theorem exists_tube_eq_homMk :
    ∃ hC : IsCobordism S S (windowSurface S.curve φ
      (windowSolid ∅ (Icc (-3) 3 ×ℂ Icc (3 / 2) 2) (Icc (3 / 8) (5 / 8)))),
      h.tube hφ = homMk _ hC := by
  obtain ⟨u, hu⟩ := exists_orderIso_eq (a := 2 / 3) (b := 1)
    (f := fun t => max (2 / 3 * t) (min (2 * t - 1 / 2) (2 / 3 * t + 1 / 3))) (by fun_prop)
    (fun s t h => max_lt_max (by linarith) (min_lt_min (by linarith) (by linarith))) (by norm_num)
    fun t => ⟨le_max_of_le_left (by linarith),
      max_le (by linarith) (min_le_of_right_le (by linarith))⟩
  have u0 : u 0 = 0 := by rw [hu]; norm_num [max_def, min_def]
  have u1 : u (3 / 8) = 1 / 4 := by rw [hu]; norm_num [max_def, min_def]
  have u2 : u (5 / 8) = 3 / 4 := by rw [hu]; norm_num [max_def, min_def]
  have u3 : u 1 = 1 := by rw [hu]; norm_num [max_def, min_def]
  have hT := h.isCobordism_tube hφ
  have key : ∀ z, ∀ t ∈ Icc (0 : ℝ) 1, ((z, t) ∈ windowSurface S.curve φ
      (windowSolid ∅ (Icc (-3) 3 ×ℂ Icc (3 / 2) 2) (Icc (3 / 8) (5 / 8))) ↔
        (z, u t) ∈ windowSurface S.curve φ
          (windowSolid ∅ (Icc (-3) 3 ×ℂ Icc (3 / 2) 2) (Icc (1 / 4) (3 / 4)))) := fun z t ht =>
    mem_windowSurface_iff hφ.injective u.toHomeomorph isOpen_univ (fun w t _ => by
      refine windowSolid_iff (iff_of_false id id) ?_ _ w
      rw [← u1, ← u2]
      exact and_congr u.le_iff_le.symm u.le_iff_le.symm) (mem_univ t) ht
        ⟨u0 ▸ u.monotone ht.1, u3 ▸ u.monotone ht.2⟩ z
  have hC := hT.comp_heights (T := S) (T' := S) u u0.ge u3.le (by
    rw [u3]
    exact hT.top) (by
    rw [u0]
    exact hT.bottom)
  have e : {p : ℂ × ℝ | p.2 ∈ Icc (0 : ℝ) 1 ∧ (p.1, u p.2) ∈ windowSurface S.curve φ
      (windowSolid ∅ (Icc (-3) 3 ×ℂ Icc (3 / 2) 2) (Icc (1 / 4) (3 / 4)))} =
        windowSurface S.curve φ
          (windowSolid ∅ (Icc (-3) 3 ×ℂ Icc (3 / 2) 2) (Icc (3 / 8) (5 / 8))) := by
    ext ⟨z, t⟩
    exact ⟨fun h => (key z t h.1).2 h.2, fun h => ⟨h.1, (key z t h.1).1 h⟩⟩
  rw [e] at hC
  exact ⟨hC, (homMk_eq_homMk.2 (isotopic_of_reparam hC hT u.toHomeomorph.continuous
    (u.strictMono.strictMonoOn _) u0 u3 key)).symm⟩

/-- **The neck relation**: a circle beside a strand can be cut. -/
theorem neck : 𝟙 ((DiskCob3l.proj B).obj T) +
      (DiskCob3l.proj B).map (h.death ≫ h.tube hφ ≫ h.birth) =
    (DiskCob3l.proj B).map (h.merge hφ ≫ h.birth) +
      (DiskCob3l.proj B).map (h.death ≫ h.split hφ) := by
  obtain ⟨h₁₂, h₃₄, h₁₃, h₂₄, key⟩ := h.exists_fourTube hφ
  have hcongr : ∀ {X Y : DiskCob3 B} {C C' : Set (ℂ × ℝ)} (hC : IsCobordism X Y C)
      (hC' : IsCobordism X Y C'), C = C' → homMk C hC = homMk C' hC' := by
    rintro X Y C _ hC hC' rfl
    rfl
  have e₁₂ : homMk _ h₁₂ = 𝟙 T := by
    refine hcongr h₁₂ (isCobordism_curtain T) ?_
    rw [h.curve_eq, hφ.curtain_union_eq]
    congr 1
    ext ⟨w, t⟩
    refine or_assoc.trans (or_congr_right ?_)
    have ht : (t ∈ lidLevels ∨ t ∈ Icc (1 / 8 : ℝ) (7 / 8)) := by
      by_contra! ht
      rw [mem_lidLevels, not_or, not_le, not_le] at ht
      exact ht.2 ⟨by linarith, by linarith⟩
    exact ⟨fun h' => h'.elim (fun h' => ⟨h'.1, trivial⟩) fun h' => ⟨h'.1, trivial⟩,
      fun h' => ht.imp (fun ht => ⟨h'.1, ht⟩) fun ht => ⟨h'.1, ht⟩⟩
  have e₁₃ : homMk _ h₁₃ = h.merge hφ ≫ h.birth := by
    refine hcongr h₁₃ ((h.isCobordism_merge hφ).stack h.isCobordism_birth) ?_
    rw [hφ.birthSurface_eq, ← windowSolid_empty _ (Icc (-3) 0 ×ℂ Icc (-1) 1)]
    refine (stack_windowSurface hφ.injective (ε := 1 / 4) (by norm_num) (fun w t ht => ?_)
      fun w t ht => ?_).symm
    · refine windowSolid_iff ?_ ?_ _ w
      · rw [mem_lidLevels, mem_Ici, or_iff_right (by linarith)]
        constructor <;> intro h <;> linarith
      · constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
    · refine windowSolid_iff ?_ (iff_of_false (fun h => by linarith [h.1]) id) _ w
      rw [mem_lidLevels, mem_Iic, or_iff_left (by linarith)]
      constructor <;> intro h <;> linarith
  have e₂₄ : homMk _ h₂₄ = h.death ≫ h.split hφ := by
    refine hcongr h₂₄ (h.isCobordism_death.stack (h.isCobordism_split hφ)) ?_
    rw [hφ.deathSurface_eq, ← windowSolid_empty _ (Icc 0 3 ×ℂ Icc (-1) 1)]
    refine (stack_windowSurface hφ.injective (ε := 1 / 4) (by norm_num) (fun w t ht => ?_)
      fun w t ht => ?_).symm
    · refine windowSolid_iff ?_ (iff_of_false (fun h => by linarith [h.2]) id) _ w
      rw [mem_lidLevels, mem_Ici, or_iff_right (by linarith)]
      constructor <;> intro h <;> linarith
    · refine windowSolid_iff ?_ ?_ _ w
      · rw [mem_lidLevels, mem_Iic, or_iff_left (by linarith)]
        constructor <;> intro h <;> linarith
      · constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
  have e₃₄ : homMk _ h₃₄ = h.death ≫ h.tube hφ ≫ h.birth := by
    have hC := h.isCobordism_death.stack ((h.isCobordism_tube hφ).stack h.isCobordism_birth)
    refine (homMk_eq_homMk (hC' := hC)).2 ?_
    obtain ⟨θ, θ0, θ1, θ2, θ3, θ4, θ5⟩ := exists_reparam
    have h1 : stack (windowSurface S.curve φ (windowSolid ∅ (Icc (-3) 3 ×ℂ Icc (3 / 2) 2)
        (Icc (1 / 4) (3 / 4)))) (birthSurface S.curve D) = windowSurface S.curve φ
          (windowSolid (Iic (1 / 4)) (Icc (-3) 3 ×ℂ Icc (3 / 2) 2) (Icc (5 / 8) (7 / 8))) := by
      rw [hφ.birthSurface_eq, ← windowSolid_empty _ (Icc (-3) 3 ×ℂ Icc (3 / 2) 2)]
      refine stack_windowSurface hφ.injective (ε := 1 / 8) (by norm_num) (fun w t ht => ?_)
        fun w t ht => ?_
      · refine windowSolid_iff (iff_of_false (fun h => ?_) id) ?_ _ w
        · linarith [mem_Iic.1 h]
        · constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
      · refine windowSolid_iff ?_ (iff_of_false (fun h => by linarith [h.1]) id) _ w
        rw [mem_Iic, mem_Iic]
        constructor <;> intro h <;> linarith
    have h2 : stack (deathSurface S.curve D) (windowSurface S.curve φ
        (windowSolid (Iic (1 / 4)) (Icc (-3) 3 ×ℂ Icc (3 / 2) 2) (Icc (5 / 8) (7 / 8)))) =
          windowSurface S.curve φ (windowSolid (Iic (1 / 8) ∪ Ici (3 / 4))
            (Icc (-3) 3 ×ℂ Icc (3 / 2) 2) (Icc (5 / 16) (7 / 16))) := by
      rw [hφ.deathSurface_eq, ← windowSolid_empty _ (Icc (-3) 3 ×ℂ Icc (3 / 2) 2)]
      refine stack_windowSurface hφ.injective (ε := 1 / 32) (by norm_num) (fun w t ht => ?_)
        fun w t ht => ?_
      · refine windowSolid_iff ?_ (iff_of_false (fun h => by linarith [h.2]) id) _ w
        rw [mem_union, mem_Iic, mem_Ici, mem_Ici, or_iff_right (by linarith)]
        constructor <;> intro h <;> linarith
      · refine windowSolid_iff ?_ ?_ _ w
        · rw [mem_union, mem_Iic, mem_Ici, mem_Iic, or_iff_left (by linarith)]
          constructor <;> intro h <;> linarith
        · constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
    refine isotopic_of_reparam h₃₄ hC θ.toHomeomorph.continuous (θ.strictMono.strictMonoOn _) θ0 θ5
      fun z t ht => ?_
    rw [h1, h2]
    refine mem_windowSurface_iff hφ.injective θ.toHomeomorph isOpen_univ (fun w t _ => ?_)
      (mem_univ t) ht ⟨θ0 ▸ θ.monotone ht.1, θ5 ▸ θ.monotone ht.2⟩ z
    have key : ∀ {a b : ℝ}, θ a = b → (a ≤ t ↔ b ≤ θ t) ∧ (t ≤ a ↔ θ t ≤ b) := by
      rintro a _ rfl
      exact ⟨θ.le_iff_le.symm, θ.le_iff_le.symm⟩
    exact windowSolid_iff (or_congr (key θ1).2 (key θ4).1) (and_congr (key θ2).1 (key θ3).2) _ w
  rw [← e₁₃, ← e₂₄, ← e₃₄, ← (DiskCob3l.proj B).map_id, ← e₁₂]
  exact key

end AddsDisc

end BarNatan.DiskCob3
