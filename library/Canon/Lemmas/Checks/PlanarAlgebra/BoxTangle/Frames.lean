import Canon.Lemmas.Checks.PlanarAlgebra.BoxTangle.Annular

/-!
# Drawings with a hole for a smaller box

A list of slices with one hole is drawn in the standard box so that the hole is the one of an
annular tangle. Storeys over a smaller box are put into this hole.

## Main definitions

* `Checks.BoxTangle.IsFrame`: drawings above and below the hole.

## Main results

* `Checks.BoxTangle.exists_isFrame`: every list of slices with a hole has a frame.
* `Checks.BoxTangle.IsFrame.eventually_exists_hasWord`: a storey in the hole of a frame is the
  drawing of a tangle.
-/

open Set Metric Filter Topology PlanarAlgebra LabelledAnnulusTangle FurtherNotions.PlanarIsotopy
open Checks.LabelledTangle
open PlanarAlgebraB (Holed Valid holes fill shade)
open ShadedPlanar (discs Slice)

noncomputable section

namespace Checks.BoxTangle

universe u

variable {L : ℕ → Type u} {j k p : ℕ} {ι κ : Type} {m : ι → ℕ} {v : ι → ℂ} {r s t : ℝ}

/-! ### Lists of slices with a hole -/

/-- A list of slices with one hole is filled by putting the given slices between two fixed lists. -/
theorem exists_fill_valid {s : Bool} {a b : ℕ} {w : List (PlanarAlgebraB.Slice (Holed L))}
    (hw : Valid s a w b) (h : holes w = [j]) :
    ∃ (p q : ℕ) (u d : List (PlanarAlgebraB.Slice L)), Valid s a u (p + j + q) ∧
      Valid s (p + j + q) d b ∧ shade s p = false ∧
        ∀ t, fill t w = u ++ t.map (PlanarAlgebraB.Slice.shift p) ++ d := by
  induction w generalizing a with
  | nil => cases h
  | cons g w ih =>
    rw [PlanarAlgebraB.holes_cons] at h
    obtain ⟨hg, hw⟩ := hw
    rcases g with ⟨i, (_ | _) | ⟨n, _ | x⟩⟩
    · obtain ⟨p, q, u, d, h1, h2, h3, h4⟩ := ih hw h
      exact ⟨p, q, (i, .inl false) :: u, d, ⟨hg, h1⟩, h2, h3, fun t => by
        rw [PlanarAlgebraB.fill_cons, h4]; rfl⟩
    · obtain ⟨p, q, u, d, h1, h2, h3, h4⟩ := ih hw h
      exact ⟨p, q, (i, .inl true) :: u, d, ⟨hg, h1⟩, h2, h3, fun t => by
        rw [PlanarAlgebraB.fill_cons, h4]; rfl⟩
    · obtain ⟨h5, h6⟩ := List.cons.inj h
      obtain rfl : n = j := h5
      have h6 : holes w = [] := h6
      have hg : i + n ≤ a ∧ shade s i = false := hg
      have hw : Valid s (a - n + n) w b := hw
      refine ⟨i, a - (i + n), [], fill [] w, ?_, ?_, hg.2, fun t => ?_⟩
      · exact (Nat.add_sub_cancel' hg.1).symm
      · rw [Nat.add_sub_cancel' hg.1]
        rw [Nat.sub_add_cancel (by omega)] at hw
        exact PlanarAlgebraB.Valid.fill (j := 0) rfl hw (by simp [h6])
      · rw [PlanarAlgebraB.fill_cons, PlanarAlgebraB.fill_eq_of_holes_eq_nil h6 t []]
        rfl
    · obtain ⟨p, q, u, d, h1, h2, h3, h4⟩ := ih hw h
      exact ⟨p, q, (i, .inr ⟨n, x⟩) :: u, d, ⟨hg, h1⟩, h2, h3, fun t => by
        rw [PlanarAlgebraB.fill_cons, h4]; rfl⟩

/-! ### The hole -/

/-- Vertical lines are a storey without events. -/
theorem isStorey_lines {V : Set ℝ} (hV : V.Finite) (hr : ∀ x ∈ V, |x| < r) :
    IsStorey m v s t r V [] V (lines V) := by
  refine ⟨hV.isClosed.preimage Complex.continuous_re, fun z => hr z.re, fun _ _ => Iff.rfl,
    fun _ _ => Iff.rfl, [], .nil, .nil, fun z hz => .inr ?_, nofun⟩
  simpa using IsBeside.isRegularAt_union (p := 0) (S := ∅) nofun hV isClosed_empty hz

/-- The factor by which the hole of an annular tangle becomes smaller. -/
def scale (j : ℕ) : ℝ := ((j : ℝ) + 2)⁻¹

/-- The middle of the lower edge of the rescaled hole, seen from the middle of the lower edge of
the standard `k`-box. -/
def holeBase (j k : ℕ) : ℂ := ⟨-(k / 2), scale j / 2⟩

theorem scale_pos (j : ℕ) : 0 < scale j := by
  unfold scale
  positivity

theorem scale_mul (j : ℕ) : scale j * (j + 2) = 1 :=
  inv_mul_cancel₀ (by positivity)

theorem scale_le (j : ℕ) : scale j ≤ 1 / 2 := by
  nlinarith [scale_mul j, scale_pos j, j.cast_nonneg (α := ℝ)]

/-- The rescaled hole, seen from the middles of the lower edges. -/
theorem rescale_sub (j k : ℕ) (z : ℂ) : rescale j z - (((k : ℝ) + 1) / 2 : ℝ) =
    holeBase j k + scale j * (z - (((j : ℝ) + 1) / 2 : ℝ)) := by
  have h := scale_mul j
  apply Complex.ext
  · simp only [rescale, holeBase, scale, Complex.sub_re, Complex.add_re, Complex.smul_re,
      smul_eq_mul, Complex.ofReal_re, Complex.re_ofReal_mul] at h ⊢
    linear_combination h / 2
  · simp only [rescale, holeBase, scale, Complex.sub_im, Complex.add_im, Complex.smul_im,
      smul_eq_mul, Complex.ofReal_im, Complex.im_ofReal_mul] at h ⊢
    ring

/-- The abscissas of the strings at the height of the hole: those of the hole and those of `V`. -/
def holeEnds (j k : ℕ) (V : Set ℝ) : Set ℝ :=
  (fun x => (holeBase j k).re + scale j * x) '' places j ∪ V

/-- The set `S` is put into the hole, between the vertical lines over `V`. -/
def inHole (j k : ℕ) (V : Set ℝ) (S : Set ℂ) : Set ℂ :=
  (fun z : ℂ => holeBase j k + scale j * z) '' S ∪ lines V

/-- Drawings of the lists `x` and `y` above and below the hole, with the vertical lines over `V`
beside the hole, of which `p` are on its left. -/
structure IsFrame (j k p : ℕ) (m : κ → ℕ) (v : κ → ℂ) (x y : List (Slice κ)) (V : Set ℝ)
    (U D : Set ℂ) : Prop where
  upper : IsStorey m v (7 / 4 * scale j) (15 / 16) (((k : ℝ) + 1) / 2) (holeEnds j k V) x
    (places k) U
  lower : IsStorey m v (scale j / 8) (scale j / 4) (((k : ℝ) + 1) / 2) (places k) y
    (holeEnds j k V) D
  finite : V.Finite
  abs_re_lt : ∀ x ∈ V, |x| < ((k : ℝ) + 1) / 2
  beside : IsBeside p V {z | |z.re - (holeBase j k).re| ≤ scale j * ((j + 1) / 2)}

/-- The set `S` in the hole of the frame. -/
def frame (j k : ℕ) (V : Set ℝ) (U D S : Set ℂ) : Set ℂ :=
  stack (7 / 4 * scale j) (stack (scale j / 4) D (inHole j k V S)) U

variable {g : κ → Sigma L} {f : ι → Sigma L} {x y : List (Slice κ)} {x' : List (Slice ι)}
  {u : κ → ℂ} {V : Set ℝ} {U D S : Set ℂ}

/-- A storey is put into the hole. -/
theorem IsFrame.isStorey_inHole (hF : IsFrame j k p (fun i => (g i).1) u x y V U D)
    (hS : IsStorey m v (1 / 4) (3 / 4) (((j : ℝ) + 1) / 2) (places j) x' (places j) S) :
    IsStorey m (fun i => holeBase j k + scale j * v i) (scale j / 4) (7 / 4 * scale j)
      (((k : ℝ) + 1) / 2) (holeEnds j k V) (x'.map (Slice.shift p)) (holeEnds j k V)
      (inHole j k V S) := by
  have hj := scale_pos j
  obtain ⟨q, hq, hqb⟩ := exists_similarity (holeBase j k) hj
  have hre : ∀ z, (q z).re = (holeBase j k).re + scale j * z.re := fun z => by
    rw [hqb, Complex.add_re, Complex.re_ofReal_mul]
  have hqs : IsStretch (holeBase j k).im (scale j) q := ⟨hq.1, fun z => by
    rw [hqb, Complex.add_im, Complex.im_ofReal_mul], fun y a b hab => by
      simpa only [hre, add_lt_add_iff_left, mul_lt_mul_iff_right₀ hj] using hab⟩
  have h1 := hS.image (v' := fun i => holeBase j k + scale j * v i) hj hqs (fun z _ _ _ => hqb z)
    (by norm_num : (-1 / 4 : ℝ) ≤ 1 / 4) (by norm_num : (3 / 4 : ℝ) ≤ 5 / 4)
    (r' := ((k : ℝ) + 1) / 2) (f := fun x => (holeBase j k).re + scale j * x)
    (g := fun x => (holeBase j k).re + scale j * x) (fun z hz => ?_) (fun z _ _ => hre z)
    (fun z _ _ => hre z) fun _ _ => rfl
  · have h2 : IsBeside p V (q '' S) := by
      rintro _ ⟨z, hz, rfl⟩
      refine hF.beside _ ?_
      rw [mem_ofPred_eq, hre, add_sub_cancel_left, abs_mul, abs_of_pos hj]
      gcongr
      exact (hS.abs_re_lt z hz).le
    have h3 := h1.union_lines hF.finite le_rfl hF.abs_re_lt h2
    have h4 : (holeBase j k).im + scale j * (-1 / 4) = scale j / 4 := by
      rw [holeBase]
      ring
    have h5 : (holeBase j k).im + scale j * (5 / 4) = 7 / 4 * scale j := by
      rw [holeBase]
      ring
    rw [h4, h5, funext hqb] at h3
    exact h3
  · have h2 := abs_lt.1 (hS.abs_re_lt z hz)
    have h3 := scale_mul j
    have hk := k.cast_nonneg (α := ℝ)
    rw [hre, abs_lt]
    simp only [holeBase]
    constructor <;> nlinarith

/-- **A storey in the hole of a frame.** -/
theorem IsFrame.isStorey (hF : IsFrame j k p (fun i => (g i).1) u x y V U D)
    (hS : IsStorey (fun i => (f i).1) v (1 / 4) (3 / 4) (((j : ℝ) + 1) / 2) (places j) x' (places j)
      S) :
    IsStorey (fun i => (Sum.elim g f i).1) (Sum.elim u fun i => holeBase j k + scale j * v i)
      (scale j / 8) (15 / 16) (((k : ℝ) + 1) / 2) (places k)
      (x.map (Slice.map .inl) ++ ((x'.map (Slice.shift p)).map (Slice.map .inr) ++
        y.map (Slice.map .inl))) (places k) (frame j k V U D S) := by
  have hj := scale_pos j
  have hj' := scale_le j
  set F : κ ⊕ ι → Sigma L := Sum.elim g f
  set w : κ ⊕ ι → ℂ := Sum.elim u fun i => holeBase j k + scale j * v i
  have h1 := IsStorey.map (m := fun i => (F i).1) (v := w) Sum.inl hF.lower
  have h2 := IsStorey.map (m := fun i => (F i).1) (v := w) Sum.inr (hF.isStorey_inHole hS)
  have h3 := IsStorey.map (m := fun i => (F i).1) (v := w) Sum.inl hF.upper
  exact (h1.stack h2 (by linarith) (by linarith)).stack h3 (by linarith) (by linarith)

/-- **A storey in the hole of a frame is the drawing of a tangle** with boxes of any small size. -/
theorem IsFrame.eventually_exists_hasWord {q : ℕ}
    (hF : IsFrame j k p (fun i => (g i).1) u x y V U D)
    (hx : Valid false k (label g x) (p + j + q))
    (hy : Valid false (p + j + q) (label g y) k)
    (hp : shade false p = false) (hd : (discs (x ++ y)).Nodup)
    (hm : ∀ i, i ∈ discs (x ++ y))
    (hS : IsStorey (fun i => (f i).1) v (1 / 4) (3 / 4) (((j : ℝ) + 1) / 2) (places j) x' (places j)
      S) (hx' : Valid false j (label f x') j) (hd' : (discs x').Nodup)
    (hm' : ∀ i, i ∈ discs x') :
    ∀ᶠ l : ℝ in 𝓝[>] 0, ∀ c : κ ⊕ ι → ℂ ≃ₜ ℂ, (∀ i z, c i z =
        (Sum.elim u (fun i => holeBase j k + scale j * v i) i + (((k : ℝ) + 1) / 2 : ℝ)) +
          l * (z - centre (Sum.elim g f i).1)) →
      ∃ T : LabelledBoxTangle L k, HasWord T
          (label g x ++ (label f x').map (PlanarAlgebraB.Slice.shift p) ++ label g y) ∧
        ConsistsOf T (Sum.elim g f) c (cut k (fun i => (Sum.elim g f i).1) c
          ((fun z => z - (((k : ℝ) + 1) / 2 : ℝ)) ⁻¹' frame j k V U D S)) := by
  have hj := scale_pos j
  have h1 : label (Sum.elim g f) (x.map (Slice.map .inl) ++
      ((x'.map (Slice.shift p)).map (Slice.map .inr) ++ y.map (Slice.map .inl))) =
      label g x ++ (label f x').map (PlanarAlgebraB.Slice.shift p) ++ label g y := by
    rw [label_append, label_append, label_map_comp, label_map_comp, label_map_comp,
      ← label_sh, List.append_assoc]
    rfl
  rw [← h1]
  have h2 : (discs (x.map (Slice.map .inl) ++ ((x'.map (Slice.shift p)).map (Slice.map .inr) ++
      y.map (Slice.map .inl)))).Perm
        ((discs (x ++ y)).map (Sum.inl : κ → κ ⊕ ι) ++ (discs x').map Sum.inr) := by
    simp only [ShadedPlanar.discs_append, discs_map, discs_shift, List.map_append,
      List.append_assoc]
    exact List.perm_append_comm.append_left _
  have h3 := (hp.symm ▸ hx' : Valid (shade false p) j _ j).shift q
  refine (hF.isStorey hS).eventually_exists_hasWord (by linarith) (by norm_num) ?_ ?_ fun i => ?_
  · rw [h1, List.append_assoc]
    exact hx.append (h3.append hy)
  · rw [h2.nodup_iff]
    refine List.nodup_append.2 ⟨hd.map Sum.inl_injective, hd'.map Sum.inr_injective, ?_⟩
    simp
  · rw [h2.mem_iff]
    rcases i with i | i
    · exact List.mem_append_left _ (List.mem_map_of_mem (hm i))
    · exact List.mem_append_right _ (List.mem_map_of_mem (hm' i))

/-- **Every list of slices with a hole has a frame.** -/
theorem exists_isFrame {q : ℕ} {a b : List (PlanarAlgebraB.Slice L)}
    (ha : Valid false k a (p + j + q))
    (hb : Valid false (p + j + q) b k) :
    ∃ (n : ℕ) (g : Fin n → Sigma L) (x y : List (Slice (Fin n))) (u : Fin n → ℂ) (V : Set ℝ)
      (U D : Set ℂ), label g x = a ∧ label g y = b ∧ (discs (x ++ y)).Nodup ∧
        (∀ i, i ∈ discs (x ++ y)) ∧ IsFrame j k p (fun i => (g i).1) u x y V U D := by
  obtain ⟨n, g, z, hz, hzd, hzm⟩ := exists_label_eq (a ++ b)
  obtain ⟨x, y, rfl, rfl, rfl⟩ := List.map_eq_append_iff.1 hz
  have hj := scale_pos j
  have hj' := scale_mul j
  have hj1 := scale_le j
  have hk := k.cast_nonneg (α := ℝ)
  obtain ⟨P, hP, hPf, hPn⟩ := (Ioo_infinite (by linarith : -(((k : ℝ) + 1) / 2) <
    -(((k : ℝ) + 1) / 2) + scale j / 2)).exists_subset_ncard_eq p
  obtain ⟨Q, hQ, hQf, hQn⟩ := (Ioo_infinite (by linarith : -(((k : ℝ) + 1) / 2) + 1 - scale j / 2 <
    ((k : ℝ) + 1) / 2)).exists_subset_ncard_eq q
  have hbase : (holeBase j k).re = -(k / 2) := rfl
  have hbeside : IsBeside p (P ∪ Q) {z | |z.re - (holeBase j k).re| ≤ scale j * ((j + 1) / 2)} := by
    intro z hz
    obtain ⟨h1, h2⟩ := abs_le.1 (mem_ofPred.1 hz)
    rw [hbase] at h1 h2
    have h3 : ∀ x ∈ P, x < z.re := fun x hx => by linarith [(hP hx).2]
    have h4 : ∀ x ∈ Q, z.re < x := fun x hx => by linarith [(hQ hx).1]
    refine ⟨fun h => h.elim (fun h => lt_irrefl _ (h3 _ h)) fun h => lt_irrefl _ (h4 _ h), ?_⟩
    rw [← hPn]
    congr 1
    ext x
    exact ⟨fun h => h.1.resolve_right fun h' => lt_asymm h.2 (h4 x h'), fun h => ⟨.inl h, h3 x h⟩⟩
  have hlt : ∀ x ∈ P ∪ Q, |x| < ((k : ℝ) + 1) / 2 := by
    rintro x (hx | hx)
    · exact abs_lt.2 ⟨(hP hx).1, by linarith [(hP hx).2]⟩
    · exact abs_lt.2 ⟨by linarith [(hQ hx).1], (hQ hx).2⟩
  have hH : ∀ x ∈ (fun x => (holeBase j k).re + scale j * x) '' places j,
      |x - (holeBase j k).re| ≤ scale j * ((j + 1) / 2) := by
    rintro _ ⟨x, hx, rfl⟩
    rw [add_sub_cancel_left, abs_mul, abs_of_pos hj]
    gcongr
    exact (abs_lt_of_mem_places hx).le
  have hends : (holeEnds j k (P ∪ Q)).Finite := ((finite_places j).image _).union (hPf.union hQf)
  have hendslt : ∀ x ∈ holeEnds j k (P ∪ Q), |x| < ((k : ℝ) + 1) / 2 := by
    rintro x (hx | hx)
    · obtain ⟨h1, h2⟩ := abs_le.1 (hH x hx)
      rw [hbase] at h1 h2
      exact abs_lt.2 ⟨by linarith, by linarith⟩
    · exact hlt x hx
  have hcard : (holeEnds j k (P ∪ Q)).ncard = p + j + q := by
    have h1 : Disjoint P Q := disjoint_left.2 fun x hx hx' => by linarith [(hP hx).2, (hQ hx').1]
    rw [holeEnds, ncard_union_eq (disjoint_left.2 fun x hx => (hbeside ⟨x, 0⟩ (hH x hx)).1)
      ((finite_places j).image _) (hPf.union hQf), ncard_union_eq h1 hPf hQf, hPn, hQn,
      ncard_image_of_injective _ fun x y h => mul_left_cancel₀ hj.ne' (add_left_cancel h),
      ncard_places]
    omega
  rw [ShadedPlanar.discs_append] at hzd
  obtain ⟨hx, hy, hxy⟩ := List.nodup_append.1 hzd
  obtain ⟨u₁, U, hU, -⟩ := exists_isStorey_lines (s := 7 / 4 * scale j) (t := 15 / 16) ha hx
    (by linarith) (by linarith) hends hendslt hcard (finite_places k)
    (fun _ => abs_lt_of_mem_places) (ncard_places k) (empty_subset _) (empty_subset _) nofun
  obtain ⟨u₂, D, hD, -⟩ := exists_isStorey_lines (s := scale j / 8) (t := scale j / 4) hb hy
    (by linarith) (by linarith) (finite_places k) (fun _ => abs_lt_of_mem_places) (ncard_places k)
    hends hendslt hcard (empty_subset _) (empty_subset _) nofun
  classical
  refine ⟨n, g, x, y, fun i => if i ∈ discs y then u₂ i else u₁ i, P ∪ Q, U, D, rfl, rfl, ?_, hzm,
    hU.congr_vertex fun i hi => if_neg fun h => hxy i hi i h rfl,
    hD.congr_vertex fun i hi => if_pos hi, hPf.union hQf, hlt, hbeside⟩
  rwa [ShadedPlanar.discs_append]

end Checks.BoxTangle

end
