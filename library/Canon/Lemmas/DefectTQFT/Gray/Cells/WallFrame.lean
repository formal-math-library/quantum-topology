import Canon.Lemmas.DefectTQFT.Gray.Frame.Framed
import Canon.Lemmas.DefectTQFT.Gray.Frame.Keeps

/-!
# Frames made steady on their walls

A frame has at every level a slice that stands still. A turn of space that moves only the middle
coordinate, and that only beside the core in the first, makes the middle coordinate of a frame
that of its bottom slice on the walls of the first axis, and keeps every picture that shows bulks
there.

## Main results

* `DefectTQFT.IsCellFrame.exists_slice`.
* `DefectTQFT.wallTime`, `DefectTQFT.exists_wallTurn`.
-/

open Set Function

noncomputable section

universe u

namespace DefectTQFT

variable {F : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ)} {lo hi : Fin 3 → ℝ}

/-- The slice of a frame at a level, repeated at every level. -/
theorem IsCellFrame.exists_slice (h : IsCellFrame F lo hi) (z : ℝ) :
    ∃ G : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ), IsTriangular G ∧
      (∀ q, G q = ![F ![q 0, q 1, z] 0, F ![q 0, q 1, z] 1, F q 2]) ∧
      ∀ q i, (F 0 i ≤ G q i ↔ 0 ≤ q i) ∧ (G q i ≤ F 1 i ↔ q i ≤ 1) := by
  have hd := h.toIsTriangular.apply_eq
  have pt : IsPiecewiseAffine fun p : ℝ × ℝ × ℝ => ![p.1, p.2.1, z] :=
    IsPiecewiseAffine.pi fun i => by
      fin_cases i
      exacts [IsPiecewiseAffine.fst, IsPiecewiseAffine.fst.comp IsPiecewiseAffine.snd,
        IsPiecewiseAffine.const z]
  have pt' : IsPiecewiseAffine fun p : ℝ × ℝ => ![0, p.1, z] :=
    IsPiecewiseAffine.pi fun i => by
      fin_cases i
      exacts [IsPiecewiseAffine.const 0, IsPiecewiseAffine.fst, IsPiecewiseAffine.const z]
  have pt'' : IsPiecewiseAffine fun w : ℝ => ![0, 0, w] := IsPiecewiseAffine.pi fun i => by
    fin_cases i
    exacts [IsPiecewiseAffine.const 0, IsPiecewiseAffine.const 0, IsPiecewiseAffine.id]
  have hsa : ∀ y u, ∃ x, F ![x, y, z] 0 = u := fun y u => by
    set r := F.symm ![u, F ![0, y, z] 1, F ![0, y, z] 2] with hr
    have hFr : F r = ![u, F ![0, y, z] 1, F ![0, y, z] 2] := F.apply_symm_apply _
    refine ⟨r 0, ?_⟩
    have h1 : r 1 = y := h.toIsTriangular.apply_symm_eq 1 r ![0, y, z] fun j hj => by
      rw [hFr]; fin_cases j <;> simp at hj ⊢
    have h2 : r 2 = z := h.toIsTriangular.apply_symm_eq 2 r ![0, y, z] fun j hj => by
      rw [hFr]; fin_cases j <;> simp at hj ⊢
    show F ![r 0, y, z] 0 = u
    rw [show (![r 0, y, z] : Fin 3 → ℝ) = r from funext fun i => by
      fin_cases i <;> simp [h1, h2], hFr]
    rfl
  have hsb : ∀ u, ∃ y, F ![0, y, z] 1 = u := fun u => by
    set r := F.symm ![0, u, F ![0, 0, z] 2] with hr
    have hFr : F r = ![0, u, F ![0, 0, z] 2] := F.apply_symm_apply _
    have h2 : r 2 = z := h.toIsTriangular.apply_symm_eq 2 r ![0, 0, z] fun j hj => by
      rw [hFr]; fin_cases j <;> simp at hj ⊢
    refine ⟨r 1, ?_⟩
    show F ![0, r 1, z] 1 = u
    rw [hd 1 _ r fun j hj => by fin_cases j <;> simp_all, hFr]
    rfl
  have hsc : ∀ u, ∃ w, F ![0, 0, w] 2 = u := fun u => by
    set r := F.symm ![0, 0, u] with hr
    refine ⟨r 2, ?_⟩
    show F ![0, 0, r 2] 2 = u
    rw [hd 2 _ r fun j hj => by fin_cases j <;> simp at hj ⊢, F.apply_symm_apply]
    rfl
  obtain ⟨G, hG, e⟩ := exists_triangular
    (a := fun p => F ![p.1, p.2.1, z] 0) (b := fun p => F ![0, p.1, z] 1)
    (c := fun w => F ![0, 0, w] 2) ((h.isPiecewiseAffine.comp pt).apply 0)
    (fun y _ x x' hx => (h.lt_iff 0 _ _ fun j hj => by fin_cases j <;> simp at hj ⊢).2
      (by simpa using hx))
    (fun y _ => hsa y) ((h.isPiecewiseAffine.comp pt').apply 1)
    (fun _ y y' hy => (h.lt_iff 1 _ _ fun j hj => by fin_cases j <;> simp at hj ⊢).2
      (by simpa using hy))
    (fun _ => hsb) ((h.isPiecewiseAffine.comp pt'').apply 2)
    (fun w w' hw => (h.lt_iff 2 _ _ fun j hj => absurd hj (by omega)).2 (by simpa using hw))
    hsc
  refine ⟨G, hG, fun q => ?_, fun q i => ?_⟩
  · rw [e, hd 1 ![0, q 1, z] ![q 0, q 1, z] fun j hj => by fin_cases j <;> simp at hj ⊢,
      hd 2 ![0, 0, q 2] q fun j hj => by fin_cases j <;> simp at hj ⊢]
  · rw [e]
    fin_cases i
    · exact ⟨h.zero_apply_le_iff _ 0, h.apply_le_one_iff _ 0⟩
    · exact ⟨h.zero_apply_le_iff _ 1, h.apply_le_one_iff _ 1⟩
    · exact ⟨h.zero_apply_le_iff _ 2, h.apply_le_one_iff _ 2⟩

/-- The middle coordinate that is the time `g` on the walls `L`, `U` of the first axis and beyond
them, and the middle coordinate itself on the lane from `0` to `h`. -/
def wallTime (L U h Y₀ Y₁ : ℝ) (g : ℝ × ℝ → ℝ) (r : Fin 3 → ℝ) : ℝ :=
  blend (Y₁ - Y₀) (max 0 (min 1 (min ((r 0 - L) / (0 - L)) ((U - r 0) / (U - h)))))
    (r 1 + (g (max Y₀ (min Y₁ (r 1)), r 2) - max Y₀ (min Y₁ (r 1)))) (r 1)

variable {L U h Y₀ Y₁ : ℝ} {g : ℝ × ℝ → ℝ}

/-- A turn that moves only the middle coordinate, only beside the lane in the first, and on the
two walls by a given time. -/
theorem exists_wallTurn (hL : L < 0) (hh : 0 < h) (hU : h < U) (hY : Y₀ ≤ Y₁)
    (hg : IsPiecewiseAffine g) (hgm : ∀ z, StrictMono fun y => g (y, z))
    (hg₀ : ∀ z, g (Y₀, z) = Y₀) (hg₁ : ∀ z, g (Y₁, z) = Y₁) :
    ∃ C : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ), IsPiecewiseAffine C ∧ IsPiecewiseAffine C.symm ∧
      (∀ r, C r = ![r 0, wallTime L U h Y₀ Y₁ g r, r 2]) ∧
      (∀ r, C r 0 = r 0 ∧ C r 2 = r 2) ∧
      (∀ r, r 0 ∈ Icc 0 h → C r = r) ∧
      (∀ r, r 1 ∈ Icc Y₀ Y₁ → g (r 1, r 2) = r 1 → C r = r) ∧
      (∀ r, r 0 = L ∨ r 0 = U → r 1 ∈ Icc Y₀ Y₁ → C r 1 = g (r 1, r 2)) ∧
      (∀ r, (Y₀ ≤ C r 1 ↔ Y₀ ≤ r 1) ∧ (C r 1 ≤ Y₁ ↔ r 1 ≤ Y₁)) ∧
      ∀ {Λ : Fin 4 → Type u} {μ : (Fin 3 → ℝ) → Mark Λ} {X : Set (Fin 3 → ℝ)},
        (∀ r ∈ X, r 0 ∉ Ioo 0 h → (μ r).stratum.1 = 3 ∧ μ (C r) = μ r) →
          KeepsMarks C X μ μ := by
  set cl : ℝ → ℝ := fun y => max Y₀ (min Y₁ y) with hcl
  have cin : ∀ y ∈ Icc Y₀ Y₁, cl y = y := fun y hy => by
    simp [hcl, hy.1, hy.2]
  have clo : ∀ y ≤ Y₀, cl y = Y₀ := fun y hy => max_eq_left ((min_le_right _ _).trans hy)
  have chi : ∀ y, Y₁ ≤ y → cl y = Y₁ := fun y hy => by
    simp [hcl, min_eq_left hy, hY]
  set γ : ℝ × ℝ → ℝ := fun p => p.1 + (g (cl p.1, p.2) - cl p.1) with hγdef
  have γin : ∀ y ∈ Icc Y₀ Y₁, ∀ z, γ (y, z) = g (y, z) := fun y hy z => by
    simp [hγdef, cin y hy]
  have γlo : ∀ y ≤ Y₀, ∀ z, γ (y, z) = y := fun y hy z => by simp [hγdef, clo y hy, hg₀]
  have γhi : ∀ y, Y₁ ≤ y → ∀ z, γ (y, z) = y := fun y hy z => by simp [hγdef, chi y hy, hg₁]
  have hcla : IsPiecewiseAffine cl :=
    (IsPiecewiseAffine.const Y₀).max ((IsPiecewiseAffine.const Y₁).min IsPiecewiseAffine.id)
  have hγ : IsPiecewiseAffine γ := IsPiecewiseAffine.fst.add
    ((hg.comp ((hcla.comp IsPiecewiseAffine.fst).prodMk IsPiecewiseAffine.snd)).sub
      (hcla.comp IsPiecewiseAffine.fst))
  have γmem : ∀ y ∈ Icc Y₀ Y₁, ∀ z, γ (y, z) ∈ Icc Y₀ Y₁ := fun y hy z => by
    rw [γin y hy]
    exact ⟨(hg₀ z).symm.trans_le ((hgm z).monotone hy.1),
      ((hgm z).monotone hy.2).trans_eq (hg₁ z)⟩
  have hγm : ∀ z, StrictMono fun y => γ (y, z) := fun z => by
    intro y y' hy
    show γ (y, z) < γ (y', z)
    rcases le_or_gt y' Y₀ with h' | h'
    · rwa [γlo y (hy.le.trans h'), γlo y' h']
    rcases le_or_gt Y₁ y with h'' | h''
    · rwa [γhi y h'', γhi y' (h''.trans hy.le)]
    rcases le_or_gt y Y₀ with k | k <;> rcases le_or_gt Y₁ y' with k' | k'
    · rwa [γlo y k, γhi y' k']
    · rw [γlo y k, γin y' ⟨h'.le, k'.le⟩]
      exact k.trans_lt ((hg₀ z).symm.trans_lt (hgm z h'))
    · rw [γin y ⟨k.le, h''.le⟩, γhi y' k']
      exact ((hgm z h'').trans_eq (hg₁ z)).trans_le k'
    · rw [γin y ⟨k.le, h''.le⟩, γin y' ⟨h'.le, k'.le⟩]
      exact hgm z hy
  set K := Y₁ - Y₀ with hK
  have gap : ∀ y z, |γ (y, z) - y| ≤ K := fun y z => by
    rcases le_total y Y₀ with h' | h'
    · rw [γlo y h', sub_self, abs_zero]; linarith
    rcases le_total Y₁ y with h'' | h''
    · rw [γhi y h'', sub_self, abs_zero]; linarith
    have := γmem y ⟨h', h''⟩ z
    rw [abs_le]
    constructor <;> linarith [this.1, this.2]
  set s : ℝ → ℝ := fun x => max 0 (min 1 (min ((x - L) / (0 - L)) ((U - x) / (U - h)))) with hs
  have hsa : IsPiecewiseAffine s := by
    simp only [hs, div_eq_mul_inv]
    exact (IsPiecewiseAffine.const 0).max ((IsPiecewiseAffine.const 1).min
      (((IsPiecewiseAffine.id.sub (IsPiecewiseAffine.const L)).mul_const _).min
        (((IsPiecewiseAffine.const U).sub IsPiecewiseAffine.id).mul_const _)))
  have s1 : ∀ x ∈ Icc 0 h, s x = 1 := fun x hx => by
    have h₁ : 1 ≤ (x - L) / (0 - L) := by rw [le_div_iff₀ (by linarith)]; linarith [hx.1]
    have h₂ : 1 ≤ (U - x) / (U - h) := by rw [le_div_iff₀ (by linarith)]; linarith [hx.2]
    simp only [hs]
    rw [min_eq_left (le_min h₁ h₂), max_eq_right zero_le_one]
  have s0 : ∀ x, x = L ∨ x = U → s x = 0 := fun x hx => by
    refine max_eq_left ((min_le_right _ _).trans ?_)
    rcases hx with rfl | rfl
    · exact (min_le_left _ _).trans (by simp)
    · exact (min_le_right _ _).trans (by simp)
  set B : ℝ × ℝ × ℝ → ℝ := fun p => blend K (s (p.1 * h)) (γ p.2) p.2.1 with hBdef
  have hB₀ : ∀ u z, ∀ y ≤ Y₀, B (u, y, z) = y := fun u z y hy => by
    simp [hBdef, γlo y hy, blend_self]
  have hB₁ : ∀ u z y, Y₁ ≤ y → B (u, y, z) = y := fun u z y hy => by
    simp [hBdef, γhi y hy, blend_self]
  obtain ⟨C, hC, hC', eC⟩ := exists_axisHomeomorph (1 : Fin 3)
    (f := fun p => blend K (s (p.2 0)) (γ (p.1, p.2 2)) p.1)
    (IsPiecewiseAffine.blend K (hsa.comp (IsPiecewiseAffine.snd.apply 0))
      (hγ.comp (IsPiecewiseAffine.fst.prodMk (IsPiecewiseAffine.snd.apply 2)))
      IsPiecewiseAffine.fst)
    (fun q => blend_strictMono K (s (q 0)) (hγm (q 2)) strictMono_id)
    (fun q w => by
      rcases le_total w Y₀ with hw | hw
      · exact ⟨w, by simp [γlo w hw, blend_self]⟩
      rcases le_total Y₁ w with hw' | hw'
      · exact ⟨w, by simp [γhi w hw', blend_self]⟩
      refine mem_range_of_exists_le_of_exists_ge ?_ ⟨Y₀, by simp [γlo Y₀ le_rfl, blend_self, hw]⟩
        ⟨Y₁, by simp [γhi Y₁ le_rfl, blend_self, hw']⟩
      exact ((IsPiecewiseAffine.blend K (IsPiecewiseAffine.const (s (q 0)))
        (hγ.comp (IsPiecewiseAffine.id.prodMk (IsPiecewiseAffine.const (q 2))))
        IsPiecewiseAffine.id).continuous))
    fun s q r => by simp
  have e1 : ∀ r, C r 1 = blend K (s (r 0)) (γ (r 1, r 2)) (r 1) := fun r => by simp [eC]
  have e02 : ∀ r, C r 0 = r 0 ∧ C r 2 = r 2 := fun r => by simp [eC]
  have stay : ∀ r, C r 1 = r 1 → C r = r := fun r hr => funext fun i => by
    fin_cases i
    exacts [(e02 r).1, hr, (e02 r).2]
  refine ⟨C, hC, hC', fun r => funext fun i => by
      fin_cases i
      exacts [(e02 r).1, e1 r, (e02 r).2], e02, fun r hr => stay r (by rw [e1, s1 _ hr, blend_one]),
    fun r hr he => stay r (by rw [e1, γin _ hr, he, blend_self]),
    fun r hr hr' => by rw [e1, s0 _ hr, blend_zero (gap _ _), γin _ hr'], fun r => ?_,
    fun {Λ μ X} hμ => ?_⟩
  · rw [e1]
    constructor
    · conv_lhs => rw [← blend_self K (s (r 0)) Y₀]
      have := (blend_strictMono K (s (r 0)) (hγm (r 2)) strictMono_id).le_iff_le
        (a := Y₀) (b := r 1)
      simpa [γlo Y₀ le_rfl] using this
    · conv_lhs => rw [← blend_self K (s (r 0)) Y₁]
      have := (blend_strictMono K (s (r 0)) (hγm (r 2)) strictMono_id).le_iff_le
        (a := r 1) (b := Y₁)
      simpa [γhi Y₁ le_rfl] using this
  · have lane : ∀ r ∈ X, (μ r).stratum.1 ≠ 3 → r 0 ∈ Icc 0 h := fun r hr h3 => by
      by_contra hn
      exact h3 (hμ r hr fun h' => hn (Ioo_subset_Icc_self h')).1
    refine keepsMarks_frameMap (a := fun p => p.1 / h) (a' := fun p => p.1 / h) (B := B) (c := id)
      (n := 0) (b := fun _ => Prod.fst) (y₁ := Y₁) (d₁ := 0) hC hC' (continuous_fst.div_const h)
      (fun _ _ x x' hx => (div_lt_div_iff_of_pos_right hh).2 hx)
      (fun _ _ x x' hx => (div_lt_div_iff_of_pos_right hh).2 hx) strictMono_id (fun q => ?_)
      (fun u z y hy => by rw [hB₁ u z y hy, add_zero]) (fun l hl u hu y z => ?_)
      (fun _ _ _ => strictMono_id) (fun r hr => ?_) fun r hr hs2 => ⟨0, le_rfl, ?_⟩
    · refine ⟨by simp [(e02 q).1], ?_, (e02 q).2⟩
      simp only [hBdef, e1, div_mul_cancel₀ _ hh.ne']
    · obtain rfl := Nat.le_zero.1 hl
      simp only [Nat.cast_zero, mul_zero, zero_add] at hu
      simp [hBdef, s1 (u * h) ⟨mul_nonneg hu.1 hh.le, mul_le_of_le_one_left hh.le hu.2⟩, blend_one]
    · by_cases h0 : r 0 ∈ Ioo 0 h
      · rw [stay r (by rw [e1, s1 _ (Ioo_subset_Icc_self h0), blend_one])]
      · exact (hμ r hr h0).2
    · have := lane r hr (by rw [hs2]; decide)
      simp only [Nat.cast_zero, mul_zero, zero_add]
      exact ⟨div_nonneg this.1 hh.le, (div_le_one hh).2 this.2⟩

end DefectTQFT

end
