/-
Planes around waiting squares.
-/
import Canon.DefectTQFT.RTDefect.Proofs.Graphs.Seam.NearlyFRS
import Canon.DefectTQFT.RTDefect.Proofs.Graphs.Seam.PlaneVectors
import Canon.Lemmas.Tangle.ProductClass

/-!
# Planes around waiting squares

The places of the legs of a coupon may be prescribed in a coupon plane, as long as they keep
their order.  Hence a square of a multiplication or of a comultiplication shows the square which
may give way to its fragment.

## Main results

* `FieldTheoryResults.RTDefect.exists_couponPlane_places`: a coupon plane with given places.
* `FieldTheoryResults.RTDefect.exists_squarePlane`: the planes around waiting squares.
-/

open CategoryTheory MonoidalCategory MonObj ComonObj Set Function DefectTQFT DefectTQFT.FRS
open DefectTQFT.FRS.Network DefectTQFT.RTDefect
open RibbonGraphB (level unitSquare)
open scoped ContDiff Manifold

noncomputable section

universe w v u

namespace FieldTheoryResults.RTDefect

/-- An increasing smooth map of the line fixes the ends of the interval and takes given increasing
places to others. -/
theorem exists_contDiff_places {n : ℕ} {a b : Fin n → ℝ} (ha : StrictMono a) (hb : StrictMono b)
    (ha' : ∀ i, a i ∈ Ioo (0 : ℝ) 1) (hb' : ∀ i, b i ∈ Ioo (0 : ℝ) 1) :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ (∀ y, 0 < deriv g y) ∧ g 0 = 0 ∧ g 1 = 1 ∧
      ∀ i, g (a i) = b i := by
  have key : ∀ y : Fin n → ℝ, StrictMono y → (∀ i, y i ∈ Ioo (0 : ℝ) 1) →
      ((0 : ℝ) :: (List.ofFn y ++ [1])).Pairwise (· < ·) := fun y hy hy' => by
    rw [List.pairwise_cons, List.pairwise_append]
    refine ⟨fun t ht => ?_, List.pairwise_ofFn.2 fun i j hij => hy hij,
      List.pairwise_singleton _ _, fun t ht v hv => ?_⟩
    · rcases List.mem_append.1 ht with ht | ht
      · obtain ⟨i, rfl⟩ := List.mem_ofFn.1 ht
        exact (hy' i).1
      · rw [List.mem_singleton.1 ht]
        exact one_pos
    · obtain ⟨i, rfl⟩ := List.mem_ofFn.1 ht
      rw [List.mem_singleton.1 hv]
      exact (hy' i).2
  obtain ⟨g, ⟨hg, hg', -⟩, hg0, hgm⟩ := TangleB.exists_isIncrDiffeo_map_eq (List.ofFn a ++ [1])
    (List.ofFn b ++ [1]) 0 (by simp) (key a ha ha') (key b hb hb')
  rw [List.map_append] at hgm
  obtain ⟨e1, e2⟩ := List.append_inj hgm (by simp)
  rw [List.map_ofFn, List.ofFn_inj] at e1
  exact ⟨g, hg, hg', hg0 0 le_rfl, by simpa using e2, congrFun e1⟩

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A} {N : Network X}
  {c : Fin N.graph.coupons}

/-- **A coupon plane with given places**, increasing along each base. -/
theorem exists_couponPlane_places (D : Double X)
    (hslice : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, (N.strand r s).2 = 0)
    {bot top : List (Fin N.graph.ribbons)} (hlegs : N.LegsAre c bot top)
    {cc : N.LegIndex c → ℝ} (hcc : ∀ j, cc j ∈ Ioo (0 : ℝ) 1)
    (hmono : ∀ t, StrictMono fun i => cc ⟨t, i⟩) {l r : ℝ} (hlr : l < r) {V : Set X.carrier}
    (hV : IsOpen V) (hcV : N.plaque c '' unitSquare ⊆ V) :
    ∃ Ψ, IsCouponPlane N c l r (fun j => l + cc j * (r - l)) Ψ ∧ range Ψ ⊆ V := by
  have hdir : ∀ j : N.LegIndex c, (legAt j).2 = !j.1 := by
    rintro ⟨t, i⟩
    have h := legAt_mem (N := N) ⟨t, i⟩
    obtain ⟨r, -, e⟩ : ∃ r : Fin N.graph.ribbons, True ∧ (r, !t) = legAt ⟨t, i⟩ := by
      cases t
      · rw [show N.graph.legs c false = _ from hlegs.1] at h
        obtain ⟨r, -, e⟩ := List.mem_map.1 h
        exact ⟨r, trivial, e⟩
      · rw [show N.graph.legs c true = _ from hlegs.2] at h
        obtain ⟨r, -, e⟩ := List.mem_map.1 h
        exact ⟨r, trivial, e⟩
    rw [← e]
  choose xs hxs hxI hF using N.legs_attached c
  have hlen : ∀ j : N.LegIndex c, j.2.1 < (xs j.1).length := fun j =>
    (hF j.1).length_eq ▸ j.2.2
  set x : N.LegIndex c → ℝ := fun j => (xs j.1)[j.2.1]'(hlen j) with hx
  have hmx : ∀ t, StrictMono fun i => x ⟨t, i⟩ := fun t i i' h =>
    List.pairwise_iff_getElem.1 (List.sortedLT_iff_pairwise.1 (hxs t)) i.1 i'.1 _ _ h
  have hxpt : ∀ j : N.LegIndex c, x j ∈ Ioo (0 : ℝ) 1 ∧
      (N.strand (legAt j).1 (level (legAt j).2)).1 = N.plaque c (x j, level j.1) := fun j =>
    ⟨hxI j.1 _ (List.getElem_mem _), congrArg Prod.fst
      ((List.forall₂_iff_get.1 (hF j.1)).2 j.2.1 j.2.2 (hlen j)).1⟩
  choose g hg hg' hg0 hg1 hga using fun t => exists_contDiff_places (hmono t) (hmx t)
    (fun i => hcc ⟨t, i⟩) fun i => (hxpt ⟨t, i⟩).1
  exact exists_couponPlane D hslice hdir hxpt hg hg' hg0 hg1 (fun j => hga j.1 j.2) hlr hV hcV

/-- The colours along a list of ribbons are those of the places. -/
theorem colour_getElem {bot : List (Fin N.graph.ribbons)} {L : List C}
    (h : bot.map N.colouring.ribbon = L) (hL : ∀ Y ∈ L, Y = A) {r : Fin N.graph.ribbons}
    (hr : r ∈ bot) : N.colouring.ribbon r = A :=
  hL _ (h ▸ List.mem_map_of_mem hr)

/-- **Planes around waiting squares**: a square of the multiplication shows the square which may
become a vertex and two edges, a square of the comultiplication the one which may become a vertex
and an edge; the legs keep their order. -/
theorem exists_squarePlane (D : Double X)
    (hslice : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, (N.strand r s).2 = 0) (hc : IsPendingCoupon N c)
    {V : Set X.carrier} (hV : IsOpen V) (hcV : N.plaque c '' unitSquare ⊆ V) :
    (∃ (Ψ : ℝ × ℝ → X.carrier) (place : N.LegIndex c → ℝ) (e : MulLine ≃ N.LegIndex c),
      IsCouponPlane N c (1 / 8) (3 / 4) place Ψ ∧ range Ψ ⊆ V ∧
      (∀ t, place (e t) = (mulSquare A (1 / 4) (1 / 2) (by norm_num) (by norm_num)
        (by norm_num)).place t) ∧
      ((e .left).1 = false ∧ (e .right).1 = false ∧ (e .out).1 = true) ∧
      ShowsSketch N Ψ (mulSquare A (1 / 4) (1 / 2) (by norm_num) (by norm_num) (by norm_num))) ∨
    ∃ (Ψ : ℝ × ℝ → X.carrier) (place : N.LegIndex c → ℝ) (e : ComulLine ≃ N.LegIndex c),
      IsCouponPlane N c (1 / 12) (7 / 8) place Ψ ∧ range Ψ ⊆ V ∧
      (∀ t, place (e t) = (comulSquare A (1 / 2) (3 / 4) (by norm_num) (by norm_num)
        (by norm_num)).place t) ∧
      ((e .inp).1 = false ∧ (e .left).1 = true ∧ (e .right).1 = true) ∧
      ShowsSketch N Ψ (comulSquare A (1 / 2) (3 / 4) (by norm_num) (by norm_num)
        (by norm_num)) := by
  obtain ⟨-, bot, top, hlegs, h⟩ := hc
  have hcol : ∀ (L L' : List C), bot.map N.colouring.ribbon = L →
      top.map N.colouring.ribbon = L' → (∀ Y ∈ L, Y = A) → (∀ Y ∈ L', Y = A) →
        ∀ j : N.LegIndex c, N.colouring.ribbon (legAt j).1 = A := by
    rintro L L' hb ht hL hL' ⟨t, i⟩
    have h := legAt_mem (N := N) ⟨t, i⟩
    cases t
    · rw [show N.graph.legs c false = _ from hlegs.1] at h
      obtain ⟨r, hr, e⟩ := List.mem_map.1 h
      rw [← e]
      exact colour_getElem hb hL hr
    · rw [show N.graph.legs c true = _ from hlegs.2] at h
      obtain ⟨r, hr, e⟩ := List.mem_map.1 h
      rw [← e]
      exact colour_getElem ht hL' hr
  rcases h with ⟨hb, ht, hm⟩ | ⟨hb, ht, hm⟩
  · have h2 : (N.graph.legs c false).length = 2 := by
      rw [hlegs.1, List.length_map]
      simpa using congrArg List.length hb
    have h1 : (N.graph.legs c true).length = 1 := by
      rw [hlegs.2, List.length_map]
      simpa using congrArg List.length ht
    let e : MulLine ≃ N.LegIndex c :=
      { toFun := fun t => match t with
          | .left => ⟨false, ⟨0, by omega⟩⟩
          | .right => ⟨false, ⟨1, by omega⟩⟩
          | .out => ⟨true, ⟨0, by omega⟩⟩
        invFun := fun j => match j with
          | ⟨false, ⟨0, _⟩⟩ => .left
          | ⟨false, ⟨_ + 1, _⟩⟩ => .right
          | ⟨true, _⟩ => .out
        left_inv := fun t => by cases t <;> rfl
        right_inv := fun j => by
          rcases j with ⟨_ | _, ⟨_ | n, hi⟩⟩
          · rfl
          · obtain rfl : n = 0 := by omega
            rfl
          · rfl
          · omega }
    obtain ⟨Ψ, hΨ, hr⟩ := exists_couponPlane_places D hslice hlegs
      (cc := fun j => match e.symm j with | .left => 1 / 5 | .right => 3 / 5 | .out => 2 / 5)
      (fun j => by cases e.symm j <;> norm_num) (fun t i i' hii => by
        cases t
        · obtain ⟨i, hi⟩ := i
          obtain ⟨i', hi'⟩ := i'
          obtain rfl : i = 0 := by simp only [Fin.mk_lt_mk] at hii; omega
          obtain rfl : i' = 1 := by simp only [Fin.mk_lt_mk] at hii; omega
          show (1 / 5 : ℝ) < 3 / 5
          norm_num
        · exact absurd hii (by
            have := i.2
            have := i'.2
            simp only [Fin.lt_def]
            omega))
      (show (1 / 8 : ℝ) < 3 / 4 by norm_num) hV hcV
    refine Or.inl ⟨Ψ, _, e, hΨ, hr, fun t => ?_, ⟨rfl, rfl, rfl⟩,
      hΨ.showsSketch (d₀ := ()) (fun _ => rfl) ?_ hm e (fun t => ?_) (fun t => ?_)
        (hcol _ _ hb ht (by simp) (by simp))⟩
    · simp only [Equiv.symm_apply_apply]
      cases t <;> norm_num
    · norm_num
    · simp only [Equiv.symm_apply_apply]
      cases t <;> norm_num
    · cases t <;> rfl
  · have h2 : (N.graph.legs c true).length = 2 := by
      rw [hlegs.2, List.length_map]
      simpa using congrArg List.length ht
    have h1 : (N.graph.legs c false).length = 1 := by
      rw [hlegs.1, List.length_map]
      simpa using congrArg List.length hb
    let e : ComulLine ≃ N.LegIndex c :=
      { toFun := fun t => match t with
          | .inp => ⟨false, ⟨0, by omega⟩⟩
          | .left => ⟨true, ⟨0, by omega⟩⟩
          | .right => ⟨true, ⟨1, by omega⟩⟩
        invFun := fun j => match j with
          | ⟨false, _⟩ => .inp
          | ⟨true, ⟨0, _⟩⟩ => .left
          | ⟨true, ⟨_ + 1, _⟩⟩ => .right
        left_inv := fun t => by cases t <;> rfl
        right_inv := fun j => by
          rcases j with ⟨_ | _, ⟨_ | n, hi⟩⟩
          · rfl
          · omega
          · rfl
          · obtain rfl : n = 0 := by omega
            rfl }
    obtain ⟨Ψ, hΨ, hr⟩ := exists_couponPlane_places D hslice hlegs
      (cc := fun j => match e.symm j with | .inp => 2 / 19 | .left => 10 / 19 | .right => 16 / 19)
      (fun j => by cases e.symm j <;> norm_num) (fun t i i' hii => by
        cases t
        · exact absurd hii (by
            have := i.2
            have := i'.2
            simp only [Fin.lt_def]
            omega)
        · obtain ⟨i, hi⟩ := i
          obtain ⟨i', hi'⟩ := i'
          obtain rfl : i = 0 := by simp only [Fin.mk_lt_mk] at hii; omega
          obtain rfl : i' = 1 := by simp only [Fin.mk_lt_mk] at hii; omega
          show (10 / 19 : ℝ) < 16 / 19
          norm_num)
      (show (1 / 12 : ℝ) < 7 / 8 by norm_num) hV hcV
    refine Or.inr ⟨Ψ, _, e, hΨ, hr, fun t => ?_, ⟨rfl, rfl, rfl⟩,
      hΨ.showsSketch (d₀ := ()) (fun _ => rfl) ?_ hm e (fun t => ?_) (fun t => ?_)
        (hcol _ _ hb ht (by simp) (by simp))⟩
    · simp only [Equiv.symm_apply_apply]
      cases t <;> norm_num
    · norm_num
    · simp only [Equiv.symm_apply_apply]
      cases t <;> norm_num
    · cases t <;> rfl

end FieldTheoryResults.RTDefect

end
