import Canon.Lemmas.Checks.PlanarAlgebra.BoxTangle.Beside
import Canon.Lemmas.Checks.PlanarAlgebra.BoxTangle.Comparison
import Canon.Lemmas.Checks.PlanarAlgebra.BoxTangle.Normal
import Canon.Lemmas.Checks.PlanarAlgebra.BoxTangle.Positive
import Canon.Lemmas.Checks.PlanarAlgebra.BoxTangle.Unwind

/-!
# Labelled tangles and planar tangles in the standard box

A labelled tangle, an element of `PlanarAlgebraB.TangleB`, is a list of slices up to three moves.
Jones considers labelled planar tangles in the standard box up to smooth isotopies that fix the
boundary of the box. A list of slices is drawn as such a tangle, every tangle is isotopic to a
drawing, and two lists give the same labelled tangle exactly when their drawings are isotopic.

## Main definitions

* `Checks.BoxTangle.IsDrawnAs`: a labelled planar tangle is drawn as a list of slices says.

## Main results

* `Checks.BoxTangle.exists_isDrawnAs`: every list of slices has a drawing.
* `Checks.BoxTangle.exists_isDrawnAs_isotopic`: every labelled planar tangle is isotopic to a
  drawing.
* `Checks.BoxTangle.IsHomeomorphic.isotopic`: homeomorphic tangles are isotopic.
* `Checks.BoxTangle.HasPositiveBoxes.exists_isDrawnAs_isotopic`,
  `Checks.BoxTangle.HasPositiveBoxes.isotopic`: the same for tangles with boxes of size `0` in
  positive regions.
* `Checks.BoxTangle.ofWord_eq_iff_isotopic`: lists of slices give the same labelled tangle exactly
  when their drawings are isotopic.
* `Checks.BoxTangle.exists_equiv_labelledBoxTangleClasses`: labelled tangles are the isotopy classes
  of labelled planar tangles.
-/

open Set Metric Filter Topology PlanarAlgebra FurtherNotions.PlanarIsotopy
open ShadedPlanar (discs Slice)
open Checks.LabelledTangle
open scoped ContDiff

noncomputable section

namespace Checks.BoxTangle

universe u

variable {L : ℕ → Type u} {k : ℕ} {T T' : LabelledBoxTangle L k} {ι κ : Type} {f : ι → Sigma L}
  {f' : κ → Sigma L} {J : ℕ → ℂ ≃ₜ ℂ} {c c' : ι → ℂ ≃ₜ ℂ} {A A' S S' : Set ℂ} {v v' : ι → ℂ}
  {ρ ρ' : ι → ℝ} {x : List (Slice ι)} {y : List (Slice κ)}

/-- The tangle `T` is drawn as the list of slices `w` says, which is read from the upper edge of the
standard box to its lower edge. The boxes of `T` are upright, and its strings go up and down except
at the cups and caps of `w`. To count the strings on the left of a slice, the strings are continued
to the centres of the boxes. -/
def IsDrawnAs (T : LabelledBoxTangle L k) (w : List (PlanarAlgebraB.Slice L)) : Prop :=
  ∃ (x : List (Slice T.Boxes)) (v : T.Boxes → ℂ) (l : T.Boxes → ℝ) (S : Set ℂ),
    label T.boxLabel x = w ∧ (discs x).Nodup ∧ (∀ i, i ∈ discs x) ∧
    IsUprightBoxDrawing (fun i => T.size i.1) k x v l S ∧
    T.strings = {z ∈ S ∩ standardBox k | ∀ i, z ∉ interior (T.box i)} ∧
    ∀ i, T.box i = (fun z => v i + l i * (z - centre (T.size i.1))) '' standardBox (T.size i.1) ∧
      ∀ j, T.mark i j = v i + l i * (standardBoxMark _ j - centre (T.size i.1))

/-- A drawing with upright boxes is one with renamed boxes. -/
theorem IsUprightBoxDrawing.relabel {m : κ → ℕ} {v : κ → ℂ} {l : κ → ℝ}
    (h : IsUprightBoxDrawing m k y v l S) (τ : ι ≃ κ) :
    IsUprightBoxDrawing (m ∘ τ) k (y.map (Slice.map τ.symm)) (v ∘ τ) (l ∘ τ) S where
  isDrawing := by
    obtain ⟨δ, hδ, h1, h2, h3, h4, e, he, hw, hr⟩ := h.isDrawing
    refine ⟨δ, hδ, h1, h2, h3, h4, e, he, List.forall₂_map_left_iff.2 (hw.imp fun g a hg => ?_), hr⟩
    obtain ⟨h5, h6, h7⟩ := hg
    cases g with
    | min p => exact ⟨h5, h6, h7⟩
    | max p => exact ⟨h5, h6, h7⟩
    | disc p i => exact ⟨h5, h6, by simpa [Slice.map] using h7⟩
  pos i := h.pos (τ i)
  subset i := h.subset (τ i)
  disjoint i j hij := h.disjoint (τ.injective.ne hij)
  mem_iff i := h.mem_iff (τ i)

/-- A tangle that consists of the parts of a drawing with upright boxes is drawn in this way. -/
theorem ConsistsOf.isDrawnAs {l : ι → ℝ}
    (hT : ConsistsOf T f c {z ∈ S ∩ standardBox k | ∀ i, z ∉ c i '' interior (standardBox (f i).1)})
    (hS : IsUprightBoxDrawing (fun i => (f i).1) k x v l S)
    (hc : ∀ i, ∀ z ∈ standardBox (f i).1, c i z = v i + l i * (z - centre (f i).1))
    (hxd : (discs x).Nodup) (hxm : ∀ i, i ∈ discs x) : IsDrawnAs T (label f x) := by
  obtain ⟨hA, τ, hτ⟩ := hT
  obtain rfl : T.boxLabel ∘ τ = f := funext fun i => (hτ i).1
  have h2 := hS.relabel τ.symm
  have h3 : discs (x.map (Slice.map τ)) = (discs x).map τ := by
    rw [← shift_zero_comp_map, ShadedPlanar.discs_map_shift]
  have h4 : (T.boxLabel ∘ τ) ∘ τ.symm = T.boxLabel := funext fun i =>
    congrArg T.boxLabel (τ.apply_symm_apply i)
  have h1 : label T.boxLabel (x.map (Slice.map τ)) = label (T.boxLabel ∘ τ) x :=
    (congrArg (fun f => label f _) h4.symm).trans (label_map τ.symm x)
  have h5 : (fun i => ((T.boxLabel ∘ τ) i).1) ∘ τ.symm = fun i => T.size i.1 := funext fun i =>
    congrArg (fun i => (T.boxLabel i).1) (τ.apply_symm_apply i)
  rw [h5] at h2
  refine ⟨_, _, _, S, h1, h3 ▸ hxd.map τ.injective, fun i => ?_, h2, ?_, fun i => ?_⟩
  · rw [h3]
    exact List.mem_map.2 ⟨τ.symm i, hxm _, τ.apply_symm_apply i⟩
  · rw [hA]
    ext z
    refine and_congr_right fun _ => ?_
    rw [τ.surjective.forall]
    refine forall_congr' fun i => ?_
    rw [(hτ i).2.1, ← (c i).image_interior]
  · obtain ⟨i, rfl⟩ := τ.surjective i
    rw [Function.comp_apply, Function.comp_apply, τ.symm_apply_apply]
    exact ⟨(hτ i).2.1.trans (image_congr (hc i)), fun j => ((hτ i).2.2 j j rfl).trans
      (hc i _ (standardBoxMark_mem j))⟩

/-- A tangle that is drawn with upright boxes is isotopic to one that is cut out of a drawing. -/
theorem IsDrawnAs.exists_isCutOut {w : List (PlanarAlgebraB.Slice L)} (h : IsDrawnAs T w)
    {s : ℕ → ℝ} (hJ : ∀ m, IsTurn m (s m) (J m))
    (hφ : ∀ m, ∃ φ ρ M, IsUnwinding m (s m) (J m) φ ρ M) :
    ∃ (x : List (Slice T.Boxes)) (v : T.Boxes → ℂ) (ρ : T.Boxes → ℝ) (S : Set ℂ)
      (T' : LabelledBoxTangle L k), label T.boxLabel x = w ∧ (discs x).Nodup ∧ (∀ i, i ∈ discs x) ∧
        IsBoxDrawing (colour T.boxLabel) k (up (colour T.boxLabel) x) v ρ S ∧ T.Isotopic T' ∧
          IsCutOut J T' T.boxLabel v ρ S := by
  obtain ⟨x, v, l, S, hw, hxd, hxm, hS, hA, hi⟩ := h
  obtain ⟨ρ, S', Θ, hS', hΘ, hΘk, hΘi, hΘS⟩ := exists_turned hS hxm hJ hφ
  choose c _ hc using fun i => exists_similarity (v i - l i * centre (T.size i.1)) (hS.pos i)
  have hc' : ∀ i z, c i z = v i + l i * (z - centre (T.size i.1)) := fun i z => by
    rw [hc]
    ring
  have hbox : ∀ i, T.box i = c i '' standardBox (T.size i.1) := fun i =>
    (hi i).1.trans (image_congr fun z _ => (hc' i z).symm)
  have hT : ConsistsOf T T.boxLabel c T.strings := ⟨rfl, .refl _, fun i => ⟨rfl, hbox i,
    fun j j' hj => by
      obtain rfl := Fin.ext hj
      exact ((hi i).2 j).trans (hc' i _).symm⟩⟩
  obtain ⟨T', hT1, hT2⟩ := hT.exists_isCutOut (fun m => ⟨s m, hJ m⟩) hS'.pos hΘ hΘk
    (fun i z hz => (congrArg Θ (hc' i z)).trans (hΘi i z hz)) (S := S') fun z => by
      have h1 : (∀ i, z ∉ interior (T.box i)) ↔
          ∀ i, z ∉ c i '' interior (standardBox (T.boxLabel i).1) := forall_congr' fun i => by
        rw [hbox, ← (c i).image_interior]
        rfl
      rw [hA, mem_ofPred_eq, h1, mem_inter_iff, and_assoc]
      refine and_congr_left fun h2 => hΘS z fun i a ha => ?_
      rintro rfl
      exact h2.2 i ⟨a, ha, hc' i a⟩
  exact ⟨x, v, ρ, S', T', hw, hxd, hxm, hS', hT1, hT2⟩

/-- **Every drawing with upright boxes is the drawing of a labelled tangle.** -/
theorem IsUprightBoxDrawing.exists_consistsOf {l : ι → ℝ}
    (hS : IsUprightBoxDrawing (fun i => (f i).1) k x v l S)
    (hx : PlanarAlgebraB.Valid false k (label f x) k) (hxm : ∀ i, i ∈ discs x) :
    ∃ (T : LabelledBoxTangle L k) (c : ι → ℂ ≃ₜ ℂ),
      ConsistsOf T f c {z ∈ S ∩ standardBox k | ∀ i, z ∉ c i '' interior (standardBox (f i).1)} ∧
        ∀ i, ∀ z ∈ standardBox (f i).1, c i z = v i + l i * (z - centre (f i).1) := by
  choose s J φ r M hJ using exists_isUnwinding
  obtain ⟨ρ, S', Θ, hS', hΘ, hΘk, hΘi, hΘS⟩ :=
    exists_turned hS hxm (fun m => (hJ m).1) fun m => ⟨_, _, _, (hJ m).2⟩
  obtain ⟨c, hc⟩ := exists_isPlaced (fun m => ⟨s m, (hJ m).1⟩) (fun i => (f i).1) v hS'.pos
  obtain ⟨T', hT'⟩ := hS'.exists_consistsOf (valid_up hx 0)
    (fun i => discs_up (X := colour f) x ▸ List.mem_reverse.2 (hxm i)) hc
  obtain ⟨T, hT⟩ := hT'.exists_image (isOrientedDiffeo_iff.2 (isOrientedDiffeo_iff.1 hΘ).symm)
    fun z hz => Θ.symm_apply_eq.2 (hΘk.apply_eq hz.2).symm
  have hci : ∀ i, ∀ z ∈ standardBox (f i).1,
      (c i).trans Θ.symm z = v i + l i * (z - centre (f i).1) := fun i z hz =>
    Θ.symm_apply_eq.2 ((hc.apply_eq i z).trans (hΘi i z hz).symm)
  refine ⟨T, _, ?_, hci⟩
  convert hT using 1
  ext w
  have h1 : (∀ i, w ∉ (c i).trans Θ.symm '' interior (standardBox (f i).1)) ↔
      ∀ i, Θ w ∉ c i '' interior (standardBox (f i).1) := forall_congr' fun i => not_congr
    ⟨fun ⟨z, hz, h⟩ => ⟨z, hz, Θ.symm_apply_eq.1 h⟩, fun ⟨z, hz, h⟩ => ⟨z, hz, Θ.symm_apply_eq.2 h⟩⟩
  rw [Θ.image_symm, mem_preimage, mem_ofPred_eq, mem_ofPred_eq, ← h1, mem_inter_iff, mem_inter_iff,
    hΘk.mem_standardBox_iff]
  refine and_congr_left fun h2 => and_congr_left fun _ => hΘS w fun i z hz hw => h2 i ⟨z, hz, ?_⟩
  exact (hci i z (interior_subset hz)).trans hw.symm

/-- **Every list of slices is drawn as a tangle.** -/
theorem exists_isDrawnAs {w : List (PlanarAlgebraB.Slice L)}
    (hw : PlanarAlgebraB.Valid false k w k) : ∃ T : LabelledBoxTangle L k, IsDrawnAs T w := by
  obtain ⟨n, f, x, rfl, hxd, hxm⟩ := exists_label_eq w
  obtain ⟨v, l, S, hS⟩ := exists_isUprightBoxDrawing hw hxd hxm
  obtain ⟨T, c, hT, hc⟩ := hS.exists_consistsOf hw hxm
  exact ⟨T, hT.isDrawnAs hS hc hxd hxm⟩

/-- Every tangle whose boxes of size `0` lie in positive regions is isotopic to the drawing of a
picture in the standard box that is read downwards. If the first strings of the tangle are vertical
lines, so are those of the picture. -/
theorem HasPositiveBoxes.exists_isDrawnAs_down (h : HasPositiveBoxes T) {j : ℕ} (hj : j ≤ k)
    (hT : ∀ n < j, ∀ y ∈ Icc (0 : ℝ) 1, (⟨(n : ℝ) + 1, y⟩ : ℂ) ∈ T.strings) :
    ∃ u v ρ S T', IsBoxDrawing (colour T.boxLabel) k u v ρ S ∧
      (∀ n < j, ∀ y : ℝ, (⟨(n : ℝ) + 1, y⟩ : ℂ) ∈ S) ∧
      PlanarAlgebraB.Valid false k (label T.boxLabel (down (colour T.boxLabel) u)) k ∧
      T.Isotopic T' ∧ IsDrawnAs T' (label T.boxLabel (down (colour T.boxLabel) u)) := by
  choose s J φ r M hJ using exists_isUnwinding
  obtain ⟨Φ, c, hΦ, hA, hc, hl⟩ := exists_isNormal_lines T hT fun m => (hJ m).1
  obtain ⟨T₁, h1, hT₁⟩ := (ConsistsOf.self T).exists_isotopic hΦ
  replace hT₁ := hT₁.congr (c' := c) (fun i => (hc i).1.trans (image_comp _ _ _).symm) fun i =>
    (hc i).2
  have : Finite T.Boxes := Subtype.finite
  obtain ⟨u, v, ρ, S, Θ, hS, hud, hum, hΘ, hSl⟩ :=
    IsNormal.exists_isShownBy_lines (X := colour T.boxLabel) (fun m => (hJ m).1) hA
  obtain ⟨T₂, h2, hT₂⟩ := hΘ.exists_isCutOut (fun m => ⟨s m, (hJ m).1⟩) hT₁ hA hS
  obtain ⟨d, hd, hd'⟩ := id hT₂
  have hx := valid_down ((h.of_isHomeomorphic (.of_isotopic (h1.trans h2))).valid hS hd hd') 0
  have hux : IsoIn (colour T.boxLabel) k k u
      (up (colour T.boxLabel) (down (colour T.boxLabel) u)) :=
    (red_up_down _ u _ _ (valid_iff.1 (valid_up hx 0)).1).2.symm
  obtain ⟨T', hT'⟩ := exists_isDrawnAs hx
  obtain ⟨y, v', ρ', S', T₃, hy, hyd, hym, hS', h3, hT₃⟩ :=
    hT'.exists_isCutOut (fun m => (hJ m).1) fun m => ⟨_, _, _, (hJ m).2⟩
  have hp := hux.perm_discs
  rw [discs_up] at hp
  have h4 : T₂.Isotopic T₃ := hT₂.isotopic_of_ofWord_eq hT₃ hS hux hS' (hx := hx)
    (hy := hy.symm ▸ hx) (List.nodup_reverse.1 (hp.nodup_iff.1 hud))
    (fun i => List.mem_reverse.1 (hp.mem_iff.1 (hum i))) hyd hym (by congr 1; exact hy.symm)
  exact ⟨u, v, ρ, S, T', hS, fun n hn => hSl n (hn.trans_le hj) (hl n hn), hx,
    ((h1.trans h2).trans h4).trans h3.symm, hT'⟩

/-- Every tangle whose boxes of size `0` lie in positive regions is isotopic to a drawing. -/
theorem HasPositiveBoxes.exists_isDrawnAs_isotopic (h : HasPositiveBoxes T) :
    ∃ w T', PlanarAlgebraB.Valid false k w k ∧ T.Isotopic T' ∧ IsDrawnAs T' w := by
  obtain ⟨_, _, _, _, T', -, -, h⟩ := h.exists_isDrawnAs_down k.zero_le nofun
  exact ⟨_, T', h⟩

/-- **Every tangle is isotopic to a drawing.** -/
theorem exists_isDrawnAs_isotopic [IsEmpty (L 0)] (T : LabelledBoxTangle L k) :
    ∃ w T', PlanarAlgebraB.Valid false k w k ∧ T.Isotopic T' ∧ IsDrawnAs T' w :=
  (hasPositiveBoxes_of_isEmpty T).exists_isDrawnAs_isotopic

/-- Lists of slices give the same labelled tangle when their drawings are homeomorphic. -/
theorem ofWord_eq_of_isHomeomorphic {w w' : List (PlanarAlgebraB.Slice L)}
    (hw : PlanarAlgebraB.Valid false k w k) (hw' : PlanarAlgebraB.Valid false k w' k)
    (hT : IsDrawnAs T w) (hT' : IsDrawnAs T' w') (h : IsHomeomorphic T T') :
    PlanarAlgebraB.TangleB.ofWord w hw = PlanarAlgebraB.TangleB.ofWord w' hw' := by
  choose s J φ r M hJ using exists_isUnwinding
  obtain ⟨x, v, ρ, S, T₁, rfl, hxd, hxm, hS, h1, h2⟩ :=
    hT.exists_isCutOut (fun m => (hJ m).1) fun m => ⟨_, _, _, (hJ m).2⟩
  obtain ⟨y, v', ρ', S', T₁', rfl, hyd, hym, hS', h1', h2'⟩ :=
    hT'.exists_isCutOut (fun m => (hJ m).1) fun m => ⟨_, _, _, (hJ m).2⟩
  exact h2.ofWord_eq h2' (((IsHomeomorphic.of_isotopic h1.symm).trans h).trans (.of_isotopic h1'))
    hS hS' hw hw' hxd hxm hyd hym

/-- **Lists of slices give the same labelled tangle exactly when their drawings are isotopic.** -/
theorem ofWord_eq_iff_isotopic {w w' : List (PlanarAlgebraB.Slice L)}
    (hw : PlanarAlgebraB.Valid false k w k) (hw' : PlanarAlgebraB.Valid false k w' k)
    (hT : IsDrawnAs T w) (hT' : IsDrawnAs T' w') :
    PlanarAlgebraB.TangleB.ofWord w hw = PlanarAlgebraB.TangleB.ofWord w' hw' ↔ T.Isotopic T' := by
  refine ⟨fun h => ?_, fun h => ofWord_eq_of_isHomeomorphic hw hw' hT hT' (.of_isotopic h)⟩
  choose s J φ r M hJ using exists_isUnwinding
  obtain ⟨x, v, ρ, S, T₁, rfl, hxd, hxm, hS, h1, h2⟩ :=
    hT.exists_isCutOut (fun m => (hJ m).1) fun m => ⟨_, _, _, (hJ m).2⟩
  obtain ⟨y, v', ρ', S', T₁', rfl, hyd, hym, hS', h1', h2'⟩ :=
    hT'.exists_isCutOut (fun m => (hJ m).1) fun m => ⟨_, _, _, (hJ m).2⟩
  exact (h1.trans (h2.isotopic_of_ofWord_eq h2' hS (IsoIn.refl _ _ _ _) hS' hxd hxm hyd hym
    h)).trans h1'.symm

/-- Tangles that are carried onto each other by a homeomorphism are isotopic, if their boxes of size
`0` lie in positive regions. -/
theorem HasPositiveBoxes.isotopic (hT : HasPositiveBoxes T) (h : IsHomeomorphic T T') :
    T.Isotopic T' := by
  obtain ⟨w, T₁, hw, h1, h2⟩ := hT.exists_isDrawnAs_isotopic
  obtain ⟨w', T₁', hw', h1', h2'⟩ := (hT.of_isHomeomorphic h).exists_isDrawnAs_isotopic
  have h3 := ((IsHomeomorphic.of_isotopic h1.symm).trans h).trans (.of_isotopic h1')
  exact (h1.trans ((ofWord_eq_iff_isotopic hw hw' h2 h2').1
    (ofWord_eq_of_isHomeomorphic hw hw' h2 h2' h3))).trans h1'.symm

/-- **Tangles that are carried onto each other by a homeomorphism are isotopic.** -/
theorem IsHomeomorphic.isotopic [IsEmpty (L 0)] (h : IsHomeomorphic T T') : T.Isotopic T' :=
  (hasPositiveBoxes_of_isEmpty T).isotopic h

/-- **The labelled tangles are Jones's set `T_k(L)`** of the labelled planar `k`-tangles up to
smooth isotopies that fix the boundary of the standard `k`-box. The list of slices `w` is sent to
the class of its drawing, a tangle with upright boxes: on the way from the upper edge of the
standard box to its lower edge one meets exactly the cups, the caps and the labelled boxes of `w`,
each with the stated number of strings on its left. There are no boxes of size `0`, as in the
source, whose sets of labels are `L 1`, `L 2`, ... -/
theorem exists_equiv_labelledBoxTangleClasses [IsEmpty (L 0)] (k : ℕ) :
    ∃ e : PlanarAlgebraB.TangleB L false k k ≃ LabelledBoxTangleClasses L k,
      ∀ w hw T, e (.ofWord w hw) = Quotient.mk _ T ↔ ∃ T', T.Isotopic T' ∧ IsDrawnAs T' w := by
  choose D hD using fun w : {w : List (PlanarAlgebraB.Slice L) //
    PlanarAlgebraB.Valid false k w k} => exists_isDrawnAs w.2
  let e : PlanarAlgebraB.TangleB L false k k → LabelledBoxTangleClasses L k :=
    Quot.lift (fun w => Quotient.mk _ (D w)) fun w w' h => Quotient.sound
      ((ofWord_eq_iff_isotopic w.2 w'.2 (hD w) (hD w')).1 (Quot.sound h))
  have he : ∀ w hw T, e (.ofWord w hw) = Quotient.mk _ T ↔ ∃ T', T.Isotopic T' ∧ IsDrawnAs T' w :=
    fun w hw T => by
      refine ⟨fun h => ⟨_, (Quotient.exact h).symm, hD ⟨w, hw⟩⟩, fun ⟨T', h1, h2⟩ => ?_⟩
      exact Quotient.sound (((ofWord_eq_iff_isotopic hw hw (hD _) h2).1 rfl).trans h1.symm)
  refine ⟨.ofBijective e ⟨?_, ?_⟩, he⟩
  · rintro ⟨w⟩ ⟨w'⟩ h
    exact (ofWord_eq_iff_isotopic w.2 w'.2 (hD w) (hD w')).2 (Quotient.exact h)
  · rintro ⟨T⟩
    obtain ⟨w, T', hw, h⟩ := exists_isDrawnAs_isotopic T
    exact ⟨.ofWord w hw, (he w hw T).2 ⟨T', h⟩⟩

end Checks.BoxTangle

end
