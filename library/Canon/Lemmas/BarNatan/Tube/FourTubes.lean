/-
The four tubes of the relation `4Tu`.
-/
import Canon.Lemmas.BarNatan.DiskCob3.FourTube
import Canon.Lemmas.BarNatan.Tube.Handle

/-!
# The four tubes of the relation `4Tu`

In the relation `4Tu` a ball meets a surface in four discs, and two of them are replaced by a tube.

## Main results

* `BarNatan.DiskCob3.exists_isTube₁₂`, `BarNatan.DiskCob3.exists_isTube₃₄`,
  `BarNatan.DiskCob3.exists_isTube₁₃`, `BarNatan.DiskCob3.exists_isTube₂₄`: the tubes, and the discs
  in which they end.
-/

open Set Metric Topology

namespace BarNatan.DiskCob3

open CylinderCobordism (solidCylinder)

variable {C : Set (ℂ × ℝ)} {e : ℂ × ℝ → ℂ × ℝ}

/-! ### The four discs -/

/-- Connected parts of the four discs of the relation `4Tu`, in which the tubes end: at the end of
the upper column, at the end of the lower column, in the left wall and in the right wall. -/
def disc : Fin 4 → Set (ℂ × ℝ) :=
  ![(Icc (-1) 1 ×ℂ Icc (-1) 1) ×ˢ {2} ∪ ({-1} ×ℂ Icc (-1) 1) ×ˢ Icc 2 3,
    (Icc (-1) 1 ×ℂ Icc (-1) 1) ×ˢ {-2} ∪ ({1} ×ℂ Icc (-1) 1) ×ˢ Icc (-3) (-2),
    ({-2} ×ℂ Icc (-1) 2) ×ˢ Icc (-1) 3, ({2} ×ℂ Icc (-1) 2) ×ˢ Icc (-3) 1]

/-- Rectangles are convex. -/
theorem convex_reProdIm {s t : Set ℝ} (hs : Convex ℝ s) (ht : Convex ℝ t) : Convex ℝ (s ×ℂ t) :=
  (hs.linear_preimage Complex.reLm).inter (ht.linear_preimage Complex.imLm)

/-- The parts of the four discs are connected. -/
theorem isConnected_disc (i : Fin 4) : IsConnected (disc i) := by
  have hI := convex_Icc (𝕜 := ℝ) (β := ℝ)
  have hs := convex_singleton (𝕜 := ℝ) (E := ℝ)
  have hc : ∀ {s t u : Set ℝ} (p : ℂ × ℝ), Convex ℝ s → Convex ℝ t → Convex ℝ u →
      p ∈ (s ×ℂ t) ×ˢ u → IsConnected ((s ×ℂ t) ×ˢ u) := fun p hs ht hu hp =>
    ((convex_reProdIm hs ht).prod hu).isConnected ⟨p, hp⟩
  fin_cases i
  · have h1 : ((-1, 2) : ℂ × ℝ) ∈ (Icc (-1) 1 ×ℂ Icc (-1) 1) ×ˢ {2} := by
      simp [Complex.mem_reProdIm]
    have h2 : ((-1, 2) : ℂ × ℝ) ∈ ({-1} ×ℂ Icc (-1) 1) ×ˢ Icc 2 3 :=
      ⟨by simp [Complex.mem_reProdIm], by norm_num⟩
    exact (hc _ (hI _ _) (hI _ _) (hs _) h1).union ⟨_, h1, h2⟩ (hc _ (hs _) (hI _ _) (hI _ _) h2)
  · have h1 : ((1, -2) : ℂ × ℝ) ∈ (Icc (-1) 1 ×ℂ Icc (-1) 1) ×ˢ {-2} := by
      simp [Complex.mem_reProdIm]
    have h2 : ((1, -2) : ℂ × ℝ) ∈ ({1} ×ℂ Icc (-1) 1) ×ˢ Icc (-3) (-2) :=
      ⟨by simp [Complex.mem_reProdIm], by norm_num⟩
    exact (hc _ (hI _ _) (hI _ _) (hs _) h1).union ⟨_, h1, h2⟩ (hc _ (hs _) (hI _ _) (hI _ _) h2)
  · exact hc (-2, 0) (hs _) (hI _ _) (hI _ _) (by simp [Complex.mem_reProdIm])
  · exact hc (2, 0) (hs _) (hI _ _) (hI _ _) (by simp [Complex.mem_reProdIm])

/-- The points of a box of the size `6 × 4 × 6` lie in the ball. -/
theorem mem_closedBall_of_abs_le {p : ℂ × ℝ} (h1 : |p.1.re| ≤ 3) (h2 : |p.1.im| ≤ 2)
    (h3 : |p.2| ≤ 3) : p ∈ closedBall (0 : ℂ × ℝ) 4 := by
  rw [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff, Complex.norm_def]
  refine ⟨Real.sqrt_le_iff.2 ⟨by norm_num, ?_⟩, h3.trans (by norm_num)⟩
  rw [Complex.normSq_apply]
  nlinarith [abs_mul_abs_self p.1.re, abs_mul_abs_self p.1.im, abs_nonneg p.1.re,
    abs_nonneg p.1.im]

/-- A point of the blocks from which a direction leads out of the blocks is on their boundary. -/
theorem mem_frontier_blocks {p : ℂ × ℝ} (hp : p ∈ blocks) (u : ℂ × ℝ)
    (hu : ∀ t ∈ Ioo (0 : ℝ) 1, p + t • u ∉ blocks) : p ∈ frontier blocks := by
  rw [frontier_eq_closure_inter_closure]
  refine ⟨subset_closure hp, ?_⟩
  have h1 : MapsTo (fun t : ℝ => p + t • u) (Ioo 0 1) blocksᶜ := hu
  have h2 := h1.closure (by fun_prop)
  rw [closure_Ioo zero_ne_one] at h2
  simpa using h2 (left_mem_Icc.2 zero_le_one)

/-- The parts of the four discs lie on the boundary of the blocks, in the ball. -/
theorem disc_subset (i : Fin 4) : disc i ⊆ closedBall 0 4 ∩ frontier blocks := by
  rintro ⟨⟨x, y⟩, t⟩ hp
  have key : ∀ u v : ℝ, |x| ≤ 3 → |y| ≤ 2 → |t| ≤ 3 → ((⟨x, y⟩, t) : ℂ × ℝ) ∈ blocks →
      (∀ r ∈ Ioo (0 : ℝ) 1, ((⟨x + r * u, y⟩, t + r * v) : ℂ × ℝ) ∉ blocks) →
      ((⟨x, y⟩, t) : ℂ × ℝ) ∈ closedBall 0 4 ∩ frontier blocks := fun u v h1 h2 h3 h4 h5 => by
    refine ⟨mem_closedBall_of_abs_le h1 h2 h3, mem_frontier_blocks h4 (⟨u, 0⟩, v) fun r hr => ?_⟩
    have h6 : ((⟨x, y⟩, t) : ℂ × ℝ) + r • (⟨u, 0⟩, v) = (⟨x + r * u, y⟩, t + r * v) :=
      Prod.ext (Complex.ext (by simp) (by simp)) (by simp)
    exact h6 ▸ h5 r hr
  simp only [blocks, mem_union, mem_prod, Complex.mem_reProdIm, mem_Icc, mem_Ici, mem_Iic,
    mem_univ, and_true] at key
  fin_cases i
  all_goals
    simp only [disc, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val, mem_union,
      mem_prod, Complex.mem_reProdIm, mem_Icc, mem_singleton_iff] at hp
  · rcases hp with hp | hp
    · exact key 0 (-1) (by grind) (by grind) (by grind) (by grind) (by grind)
    · exact key (-1) 0 (by grind) (by grind) (by grind) (by grind) (by grind)
  · rcases hp with hp | hp
    · exact key 0 1 (by grind) (by grind) (by grind) (by grind) (by grind)
    · exact key 1 0 (by grind) (by grind) (by grind) (by grind) (by grind)
  · exact key 1 0 (by grind) (by grind) (by grind) (by grind) (by grind)
  · exact key (-1) 0 (by grind) (by grind) (by grind) (by grind) (by grind)

/-! ### The tubes -/

/-- A box that joins two blocks, in the coordinates `τ`, makes a tube between the discs `i` and
`j`. -/
theorem exists_isTube_replaceInBall (he : IsOpenEmbedding e)
    (hdiscs : C ∩ e '' closedBall 0 4 = e '' (closedBall 0 4 ∩ frontier blocks))
    (τ : ℂ × ℝ ≃ₜ ℂ × ℝ) {P : Set (ℂ × ℝ)} (c c' d d' a' a b b' : ℝ) (hc : c < c') (hd : d < d')
    (hab : a < b) (ha : a' < a) (hb : b < b') (i j : Fin 4)
    (hP : τ ⁻¹' P = (Icc c c' ×ℂ Icc d d') ×ˢ Icc a' b')
    (h : τ ⁻¹' blocks ∩ (Icc c c' ×ℂ Icc d d') ×ˢ Icc a' b' =
      (Icc c c' ×ℂ Icc d d') ×ˢ (Icc a' a ∪ Icc b b')) (hPB : P ⊆ closedBall 0 4)
    (hi : MapsTo τ ((Icc c c' ×ℂ Icc d d') ×ˢ {a}) (disc i))
    (hj : MapsTo τ ((Icc c c' ×ℂ Icc d d') ×ˢ {b}) (disc j)) :
    ∃ φ, IsTube φ C (replaceInBall e (blocks ∪ P) C) ∧
      φ '' solidCylinder ⊆ e '' closedBall 0 4 ∧ φ '' (closedBall 0 1 ×ˢ {0}) ⊆ e '' disc i ∧
      φ '' (closedBall 0 1 ×ˢ {1}) ⊆ e '' disc j := by
  have hB : (Icc c c' ×ℂ Icc d d') ×ˢ Icc a b ⊆ τ ⁻¹' closedBall 0 4 :=
    (prod_mono_right (Icc_subset_Icc ha.le hb.le)).trans (hP ▸ preimage_mono hPB)
  have himg : ∀ D, e ∘ τ '' (τ ⁻¹' D) = e '' D := fun D => by
    rw [image_comp, τ.image_preimage]
  have hne : (interior (Icc c c' ×ℂ Icc d d')).Nonempty := by
    obtain ⟨x, hx⟩ := nonempty_Ioo.2 hc
    obtain ⟨y, hy⟩ := nonempty_Ioo.2 hd
    rw [Complex.interior_reProdIm, interior_Icc, interior_Icc]
    exact ⟨⟨x, y⟩, hx, hy⟩
  obtain ⟨φ, h1, h2, h3, h4⟩ := exists_isTube (he.comp τ.isOpenEmbedding)
    (isClosed_blocks.preimage τ.continuous) (convex_reProdIm (convex_Icc c c') (convex_Icc d d'))
    (isCompact_Icc.reProdIm isCompact_Icc) hne hab ha hb h hB (C := C)
    (C' := replaceInBall e (blocks ∪ P) C) (by
      rw [himg, hdiscs, ← τ.preimage_frontier, ← preimage_inter, himg]) (by
      rw [himg, ← hP, ← preimage_union, ← τ.preimage_frontier, ← preimage_inter, himg,
        replaceInBall, union_inter_distrib_right, sdiff_inter_self, empty_union]
      exact inter_eq_self_of_subset_left (image_mono inter_subset_left)) (by
      rw [himg, replaceInBall, union_sdiff_distrib, Set.sdiff_sdiff, union_self,
        sdiff_eq_empty.2 (image_mono inter_subset_left), union_empty])
  refine ⟨φ, h1, h2.trans_subset ((image_mono hB).trans_eq (himg _)), ?_, ?_⟩
  · rw [h3, image_comp]
    exact image_mono hi.image_subset
  · rw [h4, image_comp]
    exact image_mono hj.image_subset

/-- **The tube that joins the two columns.** -/
theorem exists_isTube₁₂ (he : IsOpenEmbedding e)
    (hdiscs : C ∩ e '' closedBall 0 4 = e '' (closedBall 0 4 ∩ frontier blocks)) :
    ∃ φ, IsTube φ C (replaceInBall e (blocks ∪ box₁₂) C) ∧
      φ '' solidCylinder ⊆ e '' closedBall 0 4 ∧ φ '' (closedBall 0 1 ×ˢ {0}) ⊆ e '' disc 1 ∧
      φ '' (closedBall 0 1 ×ˢ {1}) ⊆ e '' disc 0 := by
  refine exists_isTube_replaceInBall he hdiscs (.refl _) (-1) 1 (-1) 1 (-3) (-2) 2 3 (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) 1 0 rfl ?_ ?_ (fun p hp => Or.inl hp)
    fun p hp => Or.inl hp
  · ext ⟨⟨x, y⟩, t⟩
    simp only [blocks, mem_preimage, Homeomorph.refl_apply, id, mem_inter_iff, mem_union, mem_prod,
      Complex.mem_reProdIm, mem_Icc, mem_Ici, mem_Iic, mem_univ, and_true]
    grind
  · rintro ⟨⟨x, y⟩, t⟩ hp
    simp only [box₁₂, mem_prod, Complex.mem_reProdIm, mem_Icc] at hp
    exact mem_closedBall_of_abs_le (by grind) (by grind) (by grind)

/-- Space turned in such a way that its height becomes the real part. -/
noncomputable def turn : ℂ × ℝ ≃ₜ ℂ × ℝ where
  toFun p := (Complex.equivRealProdCLM.symm (p.2, p.1.re), p.1.im)
  invFun p := (Complex.equivRealProdCLM.symm (p.1.im, p.2), p.1.re)
  left_inv p := Prod.ext (Complex.ext (by simp) (by simp)) (by simp)
  right_inv p := Prod.ext (Complex.ext (by simp) (by simp)) (by simp)
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

theorem turn_apply (p : ℂ × ℝ) : turn p = (⟨p.2, p.1.re⟩, p.1.im) := rfl

/-- **The tube that joins the two walls.** -/
theorem exists_isTube₃₄ (he : IsOpenEmbedding e)
    (hdiscs : C ∩ e '' closedBall 0 4 = e '' (closedBall 0 4 ∩ frontier blocks)) :
    ∃ φ, IsTube φ C (replaceInBall e (blocks ∪ box₃₄) C) ∧
      φ '' solidCylinder ⊆ e '' closedBall 0 4 ∧ φ '' (closedBall 0 1 ×ˢ {0}) ⊆ e '' disc 2 ∧
      φ '' (closedBall 0 1 ×ˢ {1}) ⊆ e '' disc 3 := by
  refine exists_isTube_replaceInBall he hdiscs turn (3 / 2) 2 (-1) 1 (-3) (-2) 2 3 (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) 2 3 ?_ ?_ ?_ ?_ ?_
  · ext ⟨⟨x, y⟩, t⟩
    simp only [box₃₄, turn_apply, mem_preimage, mem_prod, Complex.mem_reProdIm, mem_Icc]
    grind
  · ext ⟨⟨x, y⟩, t⟩
    simp only [blocks, turn_apply, mem_preimage, mem_inter_iff, mem_union, mem_prod,
      Complex.mem_reProdIm, mem_Icc, mem_Ici, mem_Iic, mem_univ, and_true]
    grind
  · rintro ⟨⟨x, y⟩, t⟩ hp
    simp only [box₃₄, mem_prod, Complex.mem_reProdIm, mem_Icc] at hp
    exact mem_closedBall_of_abs_le (by grind) (by grind) (by grind)
  all_goals
    rintro ⟨⟨x, y⟩, t⟩ hp
    simp only [disc, turn_apply, Matrix.cons_val, mem_prod, Complex.mem_reProdIm, mem_Icc,
      mem_singleton_iff] at hp ⊢
    grind

/-- **The tube that joins the upper column and the left wall.** -/
theorem exists_isTube₁₃ (he : IsOpenEmbedding e)
    (hdiscs : C ∩ e '' closedBall 0 4 = e '' (closedBall 0 4 ∩ frontier blocks)) :
    ∃ φ, IsTube φ C (replaceInBall e (blocks ∪ box₁₃) C) ∧
      φ '' solidCylinder ⊆ e '' closedBall 0 4 ∧ φ '' (closedBall 0 1 ×ˢ {0}) ⊆ e '' disc 2 ∧
      φ '' (closedBall 0 1 ×ˢ {1}) ⊆ e '' disc 0 := by
  refine exists_isTube_replaceInBall he hdiscs turn (-1) 1 2 3 (-3) (-2) (-1) 0 (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) 2 0 ?_ ?_ ?_ ?_ ?_
  · ext ⟨⟨x, y⟩, t⟩
    simp only [box₁₃, turn_apply, mem_preimage, mem_prod, Complex.mem_reProdIm, mem_Icc]
    grind
  · ext ⟨⟨x, y⟩, t⟩
    simp only [blocks, turn_apply, mem_preimage, mem_inter_iff, mem_union, mem_prod,
      Complex.mem_reProdIm, mem_Icc, mem_Ici, mem_Iic, mem_univ, and_true]
    grind
  · rintro ⟨⟨x, y⟩, t⟩ hp
    simp only [box₁₃, mem_prod, Complex.mem_reProdIm, mem_Icc] at hp
    exact mem_closedBall_of_abs_le (by grind) (by grind) (by grind)
  all_goals
    rintro ⟨⟨x, y⟩, t⟩ hp
    simp only [disc, turn_apply, Matrix.cons_val, mem_union, mem_prod, Complex.mem_reProdIm,
      mem_Icc, mem_singleton_iff] at hp ⊢
    grind

/-- **The tube that joins the lower column and the right wall.** -/
theorem exists_isTube₂₄ (he : IsOpenEmbedding e)
    (hdiscs : C ∩ e '' closedBall 0 4 = e '' (closedBall 0 4 ∩ frontier blocks)) :
    ∃ φ, IsTube φ C (replaceInBall e (blocks ∪ box₂₄) C) ∧
      φ '' solidCylinder ⊆ e '' closedBall 0 4 ∧ φ '' (closedBall 0 1 ×ˢ {0}) ⊆ e '' disc 1 ∧
      φ '' (closedBall 0 1 ×ˢ {1}) ⊆ e '' disc 3 := by
  refine exists_isTube_replaceInBall he hdiscs turn (-1) 1 (-3) (-2) 0 1 2 3 (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) 1 3 ?_ ?_ ?_ ?_ ?_
  · ext ⟨⟨x, y⟩, t⟩
    simp only [box₂₄, turn_apply, mem_preimage, mem_prod, Complex.mem_reProdIm, mem_Icc]
    grind
  · ext ⟨⟨x, y⟩, t⟩
    simp only [blocks, turn_apply, mem_preimage, mem_inter_iff, mem_union, mem_prod,
      Complex.mem_reProdIm, mem_Icc, mem_Ici, mem_Iic, mem_univ, and_true]
    grind
  · rintro ⟨⟨x, y⟩, t⟩ hp
    simp only [box₂₄, mem_prod, Complex.mem_reProdIm, mem_Icc] at hp
    exact mem_closedBall_of_abs_le (by grind) (by grind) (by grind)
  all_goals
    rintro ⟨⟨x, y⟩, t⟩ hp
    simp only [disc, turn_apply, Matrix.cons_val, mem_union, mem_prod, Complex.mem_reProdIm,
      mem_Icc, mem_singleton_iff] at hp ⊢
    grind

end BarNatan.DiskCob3
