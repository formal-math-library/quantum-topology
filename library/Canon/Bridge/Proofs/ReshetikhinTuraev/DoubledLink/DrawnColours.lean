/-
The colours that a drawn diagram uses.
-/
import Canon.Other.Proofs.Knot.Tangle.NumberedDiagram
import Canon.Other.Proofs.Skein.RibbonDrawing
import Mathlib.Data.Set.List

/-!
# The colours of drawn diagrams

Every end of a slice that a picture shows is at a point of the picture, so its colour is a colour
of the picture. A diagram whose colours come from an injective change of
colours comes from one diagram in the finer colours.

## Main results

* `Canon.Skein.IsWordPicture.exists_colour_eq`
* `Canon.Skein.IsDrawing.exists_strandColour_eq`
* `Canon.SlicedTangle.existsUnique_colourStrands_eq`
-/

noncomputable section

open Set Function

namespace Canon

open SlicedTangle (Slice Generator NoCoupon IsPath)

universe v u u'

variable {κ : Type u} {κ₀ : Type u'}

namespace Skein

variable {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}

/-- A strand that runs between two heights gives its colour to a point of the picture. -/
private theorem IsStrands.exists_colour_eq {P : SpacePicture κ Coupon} {n : ℕ}
    {e : Fin n → TangleEnd κ} {lo hi : Fin n → ℝ} {γ : Fin n → ℝ → EuclideanSpace ℝ (Fin 3)}
    (h : IsStrands P e lo hi γ) (i : Fin n) (hi' : lo i < hi i) :
    ∃ d ∈ P.ribbons, d.colour = (e i).1 := by
  obtain ⟨-, -, hset, hd⟩ := h
  obtain ⟨y, hy⟩ := exists_between hi'
  obtain ⟨d, hdP, hp⟩ : γ i y ∈ P.ribbonSet :=
    hset ▸ mem_iUnion.2 ⟨i, y, Ioo_subset_Icc_self hy, rfl⟩
  exact ⟨d, hdP, ((hd d hdP).2 i y hy hp).1⟩

/-- The ends of vertical strands have colours of the picture. -/
private theorem IsVertical.exists_colour_eq {P : SpacePicture κ Coupon}
    {s : List (TangleEnd κ)} {a b : ℝ} (hab : a < b) (h : IsVertical P s a b)
    {e : TangleEnd κ} (he : e ∈ s) : ∃ d ∈ P.ribbons, d.colour = e.1 := by
  obtain ⟨-, γ, hγ, -⟩ := h
  obtain ⟨i, rfl⟩ := List.mem_iff_get.1 he
  exact hγ.exists_colour_eq i hab

/-- The ends of an elementary tangle have colours of the picture. -/
private theorem IsElementary.exists_colour_eq {P : SpacePicture κ Coupon} {a b : ℝ}
    {x : Generator κ Coupon} (h : IsElementary P a b x)
    {e : TangleEnd κ} (he : e ∈ x.src ++ x.tgt) : ∃ d ∈ P.ribbons, d.colour = e.1 := by
  cases x with
  | crossing p q o =>
    obtain ⟨-, γ, m, hm, hγ, -⟩ := h
    have hab : a < b := hm.1.trans hm.2
    have he' : e = p ∨ e = q := by
      simp [Generator.src, Generator.tgt] at he
      tauto
    rcases he' with rfl | rfl
    exacts [hγ.exists_colour_eq 0 hab, hγ.exists_colour_eq 1 hab]
  | cup p =>
    obtain ⟨-, γ, m, hm, hγ, -⟩ := h
    have he' : e = p ∨ e = p.flip := by
      simpa [Generator.src, Generator.tgt] using he
    rcases he' with rfl | rfl
    exacts [hγ.exists_colour_eq 0 hm.2, hγ.exists_colour_eq 1 hm.2]
  | cap p =>
    obtain ⟨-, γ, m, hm, hγ, -⟩ := h
    have he' : e = p ∨ e = p.flip := by
      simpa [Generator.src, Generator.tgt] using he
    rcases he' with rfl | rfl
    exacts [hγ.exists_colour_eq 0 hm.1, hγ.exists_colour_eq 1 hm.1]
  | @coupon u t box =>
    obtain ⟨c, r, k, γ, -, hk, hac, hcb, -, hγ, -⟩ := h
    rcases List.mem_append.1 he with he | he <;> obtain ⟨i, rfl⟩ := List.mem_iff_get.1 he
    · obtain ⟨d, hd, hcol⟩ := hγ.exists_colour_eq (Fin.castAdd _ i)
        (by erw [Fin.append_left, Fin.append_left]; exact hac)
      refine ⟨d, hd, hcol.trans ?_⟩
      erw [Fin.append_left]
      rfl
    · obtain ⟨d, hd, hcol⟩ := hγ.exists_colour_eq (Fin.natAdd _ i)
        (by erw [Fin.append_right, Fin.append_right]; exact hcb)
      refine ⟨d, hd, hcol.trans ?_⟩
      erw [Fin.append_right]
      rfl

/-- **The ends of the slices that a picture shows have colours of the picture.** -/
theorem IsWordPicture.exists_colour_eq {P : SpacePicture κ Coupon} :
    ∀ {w : List (Slice κ Coupon)} {s : List (TangleEnd κ)} {a b : ℝ},
      IsWordPicture P w s a b → ∀ x ∈ w, ∀ e ∈ x.src ++ x.tgt,
        ∃ d ∈ P.ribbons, d.colour = e.1
  | [], _, _, _, _, _, hx => absurd hx List.not_mem_nil
  | x :: w, _, a, b, h, y, hy => by
    obtain ⟨c, hc, hx, hw⟩ := h
    rcases List.mem_cons.1 hy with rfl | hy
    · obtain ⟨p, q, -, -, -, -, hl, hm, hr⟩ := hx
      intro e he
      have he' : e ∈ y.left ∨ e ∈ y.gen.src ++ y.gen.tgt ∨ e ∈ y.right := by
        simp [SlicedTangle.Slice.src, SlicedTangle.Slice.tgt] at he ⊢
        tauto
      rcases he' with he' | he' | he'
      · obtain ⟨d, hd, hcol⟩ := hl.exists_colour_eq hc.1 he'
        exact ⟨d, hd.1, hcol⟩
      · obtain ⟨d, hd, hcol⟩ := hm.exists_colour_eq he'
        exact ⟨d, hd.1, hcol⟩
      · obtain ⟨d, hd, hcol⟩ := hr.exists_colour_eq hc.1 he'
        exact ⟨d, hd.1, hcol⟩
    · exact exists_colour_eq hw y hy

open scoped Manifold in
/-- The ends of the slices of a drawn graph have colours of its strands. -/
theorem IsDrawing.exists_strandColour_eq
    {T : EmbeddedRibbonGraph κ Coupon (𝓡 3) (EuclideanSpace ℝ (Fin 3))}
    {d : SlicedTangle κ Coupon [] []} (hd : IsDrawing (RibbonPicture.ofGraph T) d)
    {x : Slice κ Coupon} (hx : x ∈ d.slices) {e : TangleEnd κ} (he : e ∈ x.src ++ x.tgt) :
    ∃ i, T.strandColour i = e.1 := by
  obtain ⟨_, ⟨i, _, _, _, _, rfl⟩, hp⟩ := hd.2.1.exists_colour_eq x hx e he
  exact ⟨i, hp⟩

end Skein

namespace SlicedTangle

variable {f : κ₀ → κ}

/-- An injective change of colours is injective on ends. -/
private theorem injective_prodMap (hf : Injective f) :
    Injective (Prod.map f _root_.id : TangleEnd κ₀ → TangleEnd κ) :=
  hf.prodMap injective_id

/-- An injective change of colours is injective on slices. -/
theorem Slice.colourStrands_injective (hf : Injective f) :
    Injective (Slice.colourStrands f : Slice κ₀ (NoCoupon κ₀) → Slice κ (NoCoupon κ)) := by
  rintro ⟨l, g, r⟩ ⟨l', g', r'⟩ h
  simp only [Slice.colourStrands, Slice.mk.injEq] at h
  obtain ⟨hl, hg, hr⟩ := h
  obtain rfl := List.map_injective_iff.2 (injective_prodMap hf) hl
  obtain rfl := List.map_injective_iff.2 (injective_prodMap hf) hr
  cases g <;> cases g'
  all_goals first
    | (rename_i box; exact box.elim)
    | (simp [Generator.colourStrands, (injective_prodMap hf).eq_iff] at hg ⊢; try tauto)

/-- A list of ends with colours in the range comes from one in the finer colours. -/
private theorem exists_map_eq (l : List (TangleEnd κ)) (h : ∀ e ∈ l, e.1 ∈ range f) :
    ∃ l₀ : List (TangleEnd κ₀), l₀.map (Prod.map f _root_.id) = l := by
  have : l ∈ range (List.map (Prod.map f _root_.id : TangleEnd κ₀ → TangleEnd κ)) := by
    rw [range_list_map]
    intro e he
    obtain ⟨c, hc⟩ := h e he
    exact ⟨(c, e.2), Prod.ext hc rfl⟩
  exact this

/-- A slice in the colours of a range has a lift. -/
private theorem exists_slice_colourStrands_eq (x : Slice κ (NoCoupon κ))
    (h : ∀ e ∈ x.src ++ x.tgt, e.1 ∈ range f) :
    ∃ x₀ : Slice κ₀ (NoCoupon κ₀), (x₀.colourStrands f : Slice κ (NoCoupon κ)) = x := by
  obtain ⟨l, g, r⟩ := x
  obtain ⟨l₀, rfl⟩ := exists_map_eq l fun e he => h e (by simp [Slice.src, he])
  obtain ⟨r₀, rfl⟩ := exists_map_eq r fun e he => h e (by simp [Slice.src, he])
  cases g with
  | crossing a b o =>
    obtain ⟨a₀, ha⟩ := h a (by simp [Slice.src, Generator.src])
    obtain ⟨b₀, hb⟩ := h b (by simp [Slice.src, Generator.src])
    exact ⟨⟨l₀, .crossing (a₀, a.2) (b₀, b.2) o, r₀⟩,
      by simp [Slice.colourStrands, Generator.colourStrands, Prod.map, ha, hb]⟩
  | cup a =>
    obtain ⟨a₀, ha⟩ := h a (by simp [Slice.tgt, Generator.tgt])
    exact ⟨⟨l₀, .cup (a₀, a.2), r₀⟩,
      by simp [Slice.colourStrands, Generator.colourStrands, Prod.map, ha]⟩
  | cap a =>
    obtain ⟨a₀, ha⟩ := h a (by simp [Slice.src, Generator.src])
    exact ⟨⟨l₀, .cap (a₀, a.2), r₀⟩,
      by simp [Slice.colourStrands, Generator.colourStrands, Prod.map, ha]⟩
  | coupon box => exact box.elim

/-- A word between lifted rows in the colours of a range has a lift between those rows. -/
private theorem exists_word_colourStrands_eq (hf : Injective f) :
    ∀ {w : List (Slice κ (NoCoupon κ))} {s₀ t₀ : List (TangleEnd κ₀)},
      IsPath (s₀.map (Prod.map f _root_.id)) w (t₀.map (Prod.map f _root_.id)) →
        (∀ x ∈ w, ∀ e ∈ x.src ++ x.tgt, e.1 ∈ range f) →
          ∃ w₀ : List (Slice κ₀ (NoCoupon κ₀)), IsPath s₀ w₀ t₀ ∧
            w₀.map (Slice.colourStrands f) = w
  | [], _, _, hw, _ => ⟨[], List.map_injective_iff.2 (injective_prodMap hf) hw, rfl⟩
  | x :: w, _, _, hw, h => by
    obtain ⟨x₀, rfl⟩ := exists_slice_colourStrands_eq x (h x (List.mem_cons_self ..))
    obtain ⟨hs, hw⟩ := hw
    rw [Slice.src_colourStrands] at hs
    rw [Slice.tgt_colourStrands] at hw
    obtain ⟨w₀, hp, rfl⟩ := exists_word_colourStrands_eq hf hw fun y hy =>
      h y (List.mem_cons_of_mem _ hy)
    exact ⟨x₀ :: w₀, ⟨List.map_injective_iff.2 (injective_prodMap hf) hs, hp⟩, rfl⟩

/-- **A diagram in the colours of the range of an injective change of colours comes from one
diagram in the finer colours.** -/
theorem existsUnique_colourStrands_eq (hf : Injective f) {s₀ t₀ : List (TangleEnd κ₀)}
    (d : SlicedTangle κ (NoCoupon κ) (s₀.map (Prod.map f _root_.id))
      (t₀.map (Prod.map f _root_.id)))
    (h : ∀ x ∈ d.slices, ∀ e ∈ x.src ++ x.tgt, e.1 ∈ range f) :
    ∃! d₀ : SlicedTangle κ₀ (NoCoupon κ₀) s₀ t₀, d₀.colourStrands f = d := by
  obtain ⟨w₀, hp, hw⟩ := exists_word_colourStrands_eq hf d.isPath h
  refine ⟨⟨w₀, hp⟩, SlicedTangle.ext hw, fun d' h' => SlicedTangle.ext ?_⟩
  refine List.map_injective_iff.2 (Slice.colourStrands_injective hf) ?_
  exact (congrArg SlicedTangle.slices h').trans hw.symm

end SlicedTangle

end Canon

end
