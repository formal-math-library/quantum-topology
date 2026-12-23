/-
Surfaces that are seen through a window.
-/
import Canon.Lemmas.BarNatan.DiskCob3.Birth
import Canon.Lemmas.Topology.SupportedExtension

/-!
# Surfaces in a window

A window is a part of the disc with coordinates in which a smoothing consists of the two lines
`re z = ± 2`, with a disc between them.  A solid in the space over the window gives a surface in the
cylinder: over the window it is the boundary of the solid, and elsewhere the curtain over the
smoothing.

## Main definitions

* `BarNatan.DiskCob3.IsWindow S D φ`: through the window `φ` the disc `D` is a square, and the curve
  `S` consists of two lines beside it.
* `BarNatan.DiskCob3.windowSurface S φ V`: the surface that is the boundary of `V` in the window.

## Main results

* `BarNatan.DiskCob3.stack_windowSurface`: stacks of such surfaces.
* `BarNatan.DiskCob3.IsWindow.birthSurface_eq`, `BarNatan.DiskCob3.IsWindow.deathSurface_eq`: births
  and deaths.
-/

open Set Metric Topology CategoryTheory

namespace BarNatan.DiskCob3

open EmbeddedCob3 (stack curtain mem_curtain mem_stack)

/-! ### Frontiers -/

/-- Whether a point is in the frontier of a set depends only on the set near the point. -/
theorem mem_frontier_congr {M : Type*} [TopologicalSpace M] {V W O : Set M} (hO : IsOpen O)
    (h : ∀ x ∈ O, (x ∈ V ↔ x ∈ W)) {x : M} (hx : x ∈ O) : x ∈ frontier V ↔ x ∈ frontier W := by
  have h1 : V ∩ O = W ∩ O := ext fun y => and_congr_left fun hy => h y hy
  have h2 := frontier_inter_open_inter (s := V) hO
  rw [h1, frontier_inter_open_inter hO] at h2
  exact ⟨fun hV => (h2 ▸ ⟨hV, hx⟩ : x ∈ frontier W ∩ O).1,
    fun hW => (h2.symm ▸ ⟨hW, hx⟩ : x ∈ frontier V ∩ O).1⟩

/-- The frontier of the union of two disjoint closed sets. -/
theorem frontier_union_of_disjoint {M : Type*} [TopologicalSpace M] {V W : Set M} (hV : IsClosed V)
    (hW : IsClosed W) (h : Disjoint V W) : frontier (V ∪ W) = frontier V ∪ frontier W := by
  have key : ∀ {V W : Set M}, IsClosed W → Disjoint V W → ∀ x ∈ V,
      (x ∈ frontier (V ∪ W) ↔ x ∈ frontier V) := fun hW h x hx =>
    mem_frontier_congr hW.isOpen_compl (fun y hy => by simp [show y ∉ _ from hy])
      (disjoint_left.1 h hx)
  ext x
  constructor
  · intro hx
    rcases (hV.union hW).frontier_subset hx with h1 | h1
    · exact Or.inl ((key hW h x h1).1 hx)
    · exact Or.inr ((key hV h.symm x h1).1 (by rwa [union_comm]))
  · rintro (hx | hx)
    · exact (key hW h x (hV.frontier_subset hx)).2 hx
    · rw [union_comm]
      exact (key hV h.symm x (hW.frontier_subset hx)).2 hx

/-! ### Surfaces in a window -/

/-- The surface that is the boundary of the solid `V` in the window `φ`, and elsewhere the curtain
over the curve `S`. -/
def windowSurface (S : Set ℂ) (φ : ℂ → ℂ) (V : Set (ℂ × ℝ)) : Set (ℂ × ℝ) :=
  {p | p.2 ∈ Icc (0 : ℝ) 1 ∧
    (p.1 ∉ range φ ∧ p.1 ∈ S ∨ ∃ w, φ w = p.1 ∧ (w, p.2) ∈ frontier V)}

variable {S D : Set ℂ} {φ : ℂ → ℂ} {V V' W : Set (ℂ × ℝ)} {z w : ℂ} {t : ℝ}

/-- Outside the window the surface is the curtain. -/
theorem mem_windowSurface_of_notMem (hz : z ∉ range φ) :
    (z, t) ∈ windowSurface S φ V ↔ t ∈ Icc (0 : ℝ) 1 ∧ z ∈ S := by
  refine and_congr_right' ⟨?_, fun h => Or.inl ⟨hz, h⟩⟩
  rintro (h | ⟨w, h, -⟩)
  exacts [h.2, (hz ⟨w, h⟩).elim]

/-- In the window the surface is the boundary of the solid. -/
theorem apply_mem_windowSurface (hφ : φ.Injective) :
    (φ w, t) ∈ windowSurface S φ V ↔ t ∈ Icc (0 : ℝ) 1 ∧ (w, t) ∈ frontier V := by
  refine and_congr_right' ⟨?_, fun h => Or.inr ⟨w, rfl, h⟩⟩
  rintro (h | ⟨v, h, hv⟩)
  exacts [(h.1 ⟨w, rfl⟩).elim, hφ h ▸ hv]

/-- The surface of a solid `V` that is the solid `W` with other heights. -/
theorem mem_windowSurface_iff (hφ : φ.Injective) (u : ℝ ≃ₜ ℝ) {J : Set ℝ} (hJ : IsOpen J)
    (h : ∀ w, ∀ t ∈ J, ((w, t) ∈ V ↔ (w, u t) ∈ W)) (ht : t ∈ J) (ht₀ : t ∈ Icc (0 : ℝ) 1)
    (ht₁ : u t ∈ Icc (0 : ℝ) 1) (z : ℂ) :
    (z, t) ∈ windowSurface S φ V ↔ (z, u t) ∈ windowSurface S φ W := by
  by_cases hz : z ∈ range φ
  · obtain ⟨w, rfl⟩ := hz
    rw [apply_mem_windowSurface hφ, apply_mem_windowSurface hφ, and_iff_right ht₀,
      and_iff_right ht₁]
    let g : (ℂ × ℝ) ≃ₜ (ℂ × ℝ) := (Homeomorph.refl ℂ).prodCongr u
    refine (mem_frontier_congr (W := g ⁻¹' W) (hJ.preimage continuous_snd)
      (fun x hx => h x.1 x.2 hx) ht).trans ?_
    rw [← g.preimage_frontier]
    rfl
  · rw [mem_windowSurface_of_notMem hz, mem_windowSurface_of_notMem hz, and_iff_right ht₀,
      and_iff_right ht₁]

/-- The stack of two surfaces in a window. -/
theorem stack_windowSurface (hφ : φ.Injective) {ε : ℝ} (hε : 0 < ε)
    (h : ∀ w t, 1 / 2 - ε < t → ((w, t) ∈ W ↔ (w, 2 * t - 1) ∈ V))
    (h' : ∀ w t, t < 1 / 2 + ε → ((w, t) ∈ W ↔ (w, 2 * t) ∈ V')) :
    stack (windowSurface S φ V) (windowSurface S φ V') = windowSurface S φ W := by
  let d : ℝ ≃ₜ ℝ := Homeomorph.mulLeft₀ 2 two_ne_zero
  have hup : ∀ z t, 1 / 2 ≤ t → t ≤ 1 →
      ((z, t) ∈ windowSurface S φ W ↔ (z, 2 * t - 1) ∈ windowSurface S φ V) := fun z t ht ht' =>
    mem_windowSurface_iff hφ (d.trans (Homeomorph.subRight 1)) isOpen_Ioi
      (fun w t ht => h w t ht) (by rw [mem_Ioi]; linarith) ⟨by linarith, ht'⟩
      (show 2 * t - 1 ∈ Icc (0 : ℝ) 1 from ⟨by linarith, by linarith⟩) z
  have hlow : ∀ z t, 0 ≤ t → t ≤ 1 / 2 →
      ((z, t) ∈ windowSurface S φ W ↔ (z, 2 * t) ∈ windowSurface S φ V') := fun z t ht ht' =>
    mem_windowSurface_iff hφ d isOpen_Iio (fun w t ht => h' w t ht)
      (by rw [mem_Iio]; linarith) ⟨ht, by linarith⟩
      (show 2 * t ∈ Icc (0 : ℝ) 1 from ⟨by linarith, by linarith⟩) z
  ext ⟨z, t⟩
  rw [mem_stack]
  constructor
  · rintro (hp | hp)
    · have := hp.1
      exact (hlow z t (by linarith [this.1]) (by linarith [this.2])).2 hp
    · have := hp.1
      exact (hup z t (by linarith [this.1]) (by linarith [this.2])).2 hp
  · intro hp
    rcases le_total t (1 / 2) with ht | ht
    · exact Or.inl ((hlow z t hp.1.1 ht).1 hp)
    · exact Or.inr ((hup z t ht hp.1.2).1 hp)

/-! ### Windows -/

/-- The square with the corners `± 1 ± i`. -/
def square : Set ℂ := Icc (-1) 1 ×ℂ Icc (-1) 1

/-- The square is closed. -/
theorem isClosed_square : IsClosed square := isClosed_Icc.reProdIm isClosed_Icc

/-- The points of the plane that do not lie between the two lines of a window. -/
def sides : Set ℂ := (Iic (-2) ∪ Ici 2) ×ℂ univ

/-- The two half-planes beside a window are closed. -/
theorem isClosed_sides : IsClosed sides :=
  (isClosed_Iic.union isClosed_Ici).reProdIm isClosed_univ

/-- The two lines of a window bound the half-planes beside it. -/
theorem mem_frontier_sides : z ∈ frontier sides ↔ |z.re| = 2 := by
  have h3 : Disjoint (Iic (-2 : ℝ)) (Ici 2) := by
    rw [disjoint_left]
    intro x hx hx'
    linarith [mem_Iic.1 hx, mem_Ici.1 hx']
  rw [sides, Complex.frontier_reProdIm, frontier_univ, closure_univ,
    frontier_union_of_disjoint isClosed_Iic isClosed_Ici h3, frontier_Iic, frontier_Ici,
    abs_eq (by norm_num)]
  simp [Complex.mem_reProdIm, or_comm]

/-- The boundary of a column over the square and of the half-spaces beside it. -/
theorem mem_frontier_column {J : Set ℝ} (hJ : IsClosed J) :
    (z, t) ∈ frontier (sides ×ˢ univ ∪ square ×ˢ J) ↔
      |z.re| = 2 ∨ z ∈ frontier square ∧ t ∈ J ∨ z ∈ square ∧ t ∈ frontier J := by
  have h2 : Disjoint (sides ×ˢ (univ : Set ℝ)) (square ×ˢ J) := by
    rw [disjoint_left]
    rintro ⟨w, s⟩ hw' hw
    have h3 : w.re ∈ Icc (-1 : ℝ) 1 := hw.1.1
    have h4 : w.re ∈ Iic (-2 : ℝ) ∪ Ici 2 := hw'.1.1
    rcases h4 with h4 | h4
    · linarith [h3.1, mem_Iic.1 h4]
    · linarith [h3.2, mem_Ici.1 h4]
  rw [frontier_union_of_disjoint (isClosed_sides.prod isClosed_univ) (isClosed_square.prod hJ) h2,
    frontier_prod_univ_eq, frontier_prod_eq, isClosed_square.closure_eq, hJ.closure_eq]
  simp only [mem_union, mem_prod, mem_univ, and_true, mem_frontier_sides]
  tauto

/-- A window in the disc through which one sees the disc `D` as the square with the corners
`± 1 ± i`, and the curve `S` as two lines beside it. -/
structure IsWindow (S D : Set ℂ) (φ : ℂ → ℂ) : Prop where
  isOpenEmbedding : IsOpenEmbedding φ
  range_subset : range φ ⊆ ball 0 1
  image_square : φ '' square = D
  mem_iff : ∀ z, φ z ∈ S ↔ |z.re| = 2

namespace IsWindow

variable (hφ : IsWindow S D φ)

include hφ

/-- A window is injective. -/
theorem injective : φ.Injective := hφ.isOpenEmbedding.injective

/-- The disc is seen as the square. -/
theorem apply_mem_iff : φ z ∈ D ↔ z ∈ square := by
  rw [← hφ.image_square, hφ.injective.mem_set_image]

/-- The disc lies in the window. -/
theorem notMem (hz : z ∉ range φ) : z ∉ D := fun h => by
  rw [← hφ.image_square] at h
  exact hz (image_subset_range φ square h)

/-- The disc is closed. -/
theorem isClosed : IsClosed D := by
  rw [← hφ.image_square]
  exact ((isCompact_Icc.reProdIm isCompact_Icc).image hφ.isOpenEmbedding.continuous).isClosed

/-- The boundary of the disc lies in the window. -/
theorem notMem_frontier (hz : z ∉ range φ) : z ∉ frontier D := fun h =>
  hφ.notMem hz (hφ.isClosed.frontier_subset h)

/-- The boundary of the disc is seen as the boundary of the square. -/
theorem apply_mem_frontier_iff : φ z ∈ frontier D ↔ z ∈ frontier square := by
  have h := hφ.isOpenEmbedding.isOpenMap.preimage_frontier_eq_frontier_preimage
    hφ.isOpenEmbedding.continuous D
  rw [show φ ⁻¹' D = square from ext fun z => hφ.apply_mem_iff] at h
  rw [← h, mem_preimage]

/-- The surface that consists of the curtain over `S`, of a wall over the boundary of `D` at the
levels in `J` and of lids at the ends of `J`. -/
theorem mem_windowSurface_column {J : Set ℝ} (hJ : IsClosed J) :
    (z, t) ∈ windowSurface S φ (sides ×ˢ univ ∪ square ×ˢ J) ↔ t ∈ Icc (0 : ℝ) 1 ∧
      (z ∈ S ∨ z ∈ frontier D ∧ t ∈ J ∨ z ∈ D ∧ t ∈ frontier J) := by
  by_cases hz : z ∈ range φ
  · obtain ⟨w, rfl⟩ := hz
    rw [apply_mem_windowSurface hφ.injective, mem_frontier_column hJ, hφ.mem_iff, hφ.apply_mem_iff,
      hφ.apply_mem_frontier_iff]
  · rw [mem_windowSurface_of_notMem hz]
    simp only [hφ.notMem hz, hφ.notMem_frontier hz, false_and, or_false]

/-- The curtain over `S`, seen in the window. -/
theorem curtain_eq : curtain S = windowSurface S φ (sides ×ˢ univ) := by
  ext ⟨z, t⟩
  rw [← union_empty (sides ×ˢ (univ : Set ℝ)), ← prod_empty (s := square),
    hφ.mem_windowSurface_column isClosed_empty]
  simp only [mem_curtain, frontier_empty, mem_empty_iff_false, and_false, or_false, mem_Icc]
  exact and_comm

/-- The curtain over `S` and the boundary of `D`, seen in the window. -/
theorem curtain_union_eq :
    curtain (S ∪ frontier D) = windowSurface S φ (sides ×ˢ univ ∪ square ×ˢ univ) := by
  ext ⟨z, t⟩
  rw [hφ.mem_windowSurface_column isClosed_univ]
  simp only [mem_curtain, frontier_univ, mem_empty_iff_false, and_false, or_false, mem_Icc,
    mem_union, mem_univ, and_true]
  exact and_comm

/-- The birth of the boundary of `D`, seen in the window. -/
theorem birthSurface_eq :
    birthSurface S D = windowSurface S φ (sides ×ˢ univ ∪ square ×ˢ Iic (1 / 2)) := by
  ext ⟨z, t⟩
  rw [hφ.mem_windowSurface_column isClosed_Iic, frontier_Iic]
  constructor
  · rintro (⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, rfl⟩)
    · exact ⟨h', Or.inl h⟩
    · exact ⟨⟨h'.1, h'.2.trans (by norm_num)⟩, Or.inr (Or.inl ⟨h, h'.2⟩)⟩
    · exact ⟨by norm_num, Or.inr (Or.inr ⟨h, rfl⟩)⟩
  · rintro ⟨h', h | ⟨h, h''⟩ | ⟨h, rfl⟩⟩
    · exact Or.inl ⟨h, h'⟩
    · exact Or.inr (Or.inl ⟨h, h'.1, h''⟩)
    · exact Or.inr (Or.inr ⟨h, rfl⟩)

/-- The death of the boundary of `D`, seen in the window. -/
theorem deathSurface_eq :
    deathSurface S D = windowSurface S φ (sides ×ˢ univ ∪ square ×ˢ Ici (1 / 2)) := by
  ext ⟨z, t⟩
  rw [hφ.mem_windowSurface_column isClosed_Ici, frontier_Ici]
  constructor
  · rintro (⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, rfl⟩)
    · exact ⟨h', Or.inl h⟩
    · exact ⟨⟨h'.1.trans' (by norm_num), h'.2⟩, Or.inr (Or.inl ⟨h, h'.1⟩)⟩
    · exact ⟨by norm_num, Or.inr (Or.inr ⟨h, rfl⟩)⟩
  · rintro ⟨h', h | ⟨h, h''⟩ | ⟨h, rfl⟩⟩
    · exact Or.inl ⟨h, h'⟩
    · exact Or.inr (Or.inl ⟨h, h'', h'.2⟩)
    · exact Or.inr (Or.inr ⟨h, rfl⟩)

/-- A homeomorphism that moves only points of a compact set in the open layer between the levels `0`
and `1` is an isotopy of surfaces in a window. -/
theorem isotopic (h : (ℂ × ℝ) ≃ₜ (ℂ × ℝ)) {N : Set (ℂ × ℝ)} (hN : IsCompact N)
    (hN' : ∀ x ∈ N, x.2 ∈ Ioo (0 : ℝ) 1) (hh : ∀ x ∉ N, h x = x) (V : Set (ℂ × ℝ)) :
    Isotopic (windowSurface S φ V) (windowSurface S φ (h '' V)) := by
  obtain ⟨H, hH, hH'⟩ := h.exists_extension (hφ.isOpenEmbedding.prodMap .id) hN hh
  refine isotopic_iff.2 ⟨H, fun p hp => hH' p ?_, ?_⟩
  · rintro ⟨⟨w, t⟩, hx, rfl⟩
    exact hp (mem_interior_solidCylinder.2
      ⟨mem_ball_zero_iff.1 (hφ.range_subset ⟨w, rfl⟩), hN' (w, t) hx⟩)
  have key : ∀ p, H p ∈ windowSurface S φ (h '' V) ↔ p ∈ windowSurface S φ V := by
    rintro ⟨z, t⟩
    by_cases hz : z ∈ range φ
    · obtain ⟨w, rfl⟩ := hz
      have hI : (h (w, t)).2 ∈ Icc (0 : ℝ) 1 ↔ t ∈ Icc (0 : ℝ) 1 := by
        by_cases hx : (w, t) ∈ N
        · have hx' : h (w, t) ∈ N := by
            by_contra hx'
            exact hx' ((h.injective (hh _ hx')).symm ▸ hx)
          exact iff_of_true (Ioo_subset_Icc_self (hN' _ hx')) (Ioo_subset_Icc_self (hN' _ hx))
        · rw [hh _ hx]
      have h1 : H (φ w, t) = (φ (h (w, t)).1, (h (w, t)).2) := hH (w, t)
      rw [h1, apply_mem_windowSurface hφ.injective, apply_mem_windowSurface hφ.injective, hI,
        ← h.image_frontier]
      exact and_congr_right' h.injective.mem_set_image
    · rw [hH' (z, t), mem_windowSurface_of_notMem hz, mem_windowSurface_of_notMem hz]
      rintro ⟨x, -, hx⟩
      exact hz ⟨x.1, congrArg Prod.fst hx⟩
  ext p
  obtain ⟨p, rfl⟩ := H.surjective p
  rw [key, H.injective.mem_set_image]

end IsWindow

end BarNatan.DiskCob3
