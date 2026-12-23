/-
A morphism on the one strand of a colour is slid round its loop.
-/
import Canon.Lyubashenko.Proofs.Bichrome.PathCoupon
import Canon.Lyubashenko.Proofs.Bichrome.RedToBlue

/-!
# Sliding a morphism round a loop

A closed word has the colour `c` on one arc only, which runs through a place beside another strand.
Recoloured by `A`, with `g ≫ h` at the place, it evaluates as recoloured by `B`, with `h ≫ g` there.
-/

open CategoryTheory MonoidalCategory
open Canon Canon.SlicedTangle TensorCat Lyubashenko.Contraction Lyubashenko.Bichrome

noncomputable section

namespace SkeinStructure.GraphBasis

universe v u

variable {C : Type u} [Category.{v} C]

open scoped Classical in
/-- The map of colours that sends `c` to `X` and keeps the others. -/
def toColour (c X : C) : C → C := Function.update id c X

omit [Category.{v} C] in
/-- The changed colour has the new one. -/
theorem toColour_self (c X : C) : toColour c X c = X := by simp [toColour]

omit [Category.{v} C] in
/-- The other colours are kept. -/
theorem toColour_of_ne {c Y : C} (X : C) (h : Y ≠ c) : toColour c X Y = Y := by
  simp [toColour, h]

omit [Category.{v} C] in
/-- Recolouring `c` by another colour leaves no red colour. -/
theorem isBlueing_toColour (c X : C) :
    IsBlueing (fun Y => Y = c) (fun _ => False) (toColour c X) c :=
  ⟨rfl, not_false, fun _ h => toColour_of_ne X h, fun _ h => (iff_false_intro h).symm⟩

variable [MonoidalCategory C] [RigidCategory C]

/-- A morphism on the first of two strands. -/
def strandBox {A B : C} (g : A ⟶ B) (p : TangleEnd C) : Box C [(A, true), p] [(B, true), p] :=
  g ▷ lineObj [p]

variable [Preadditive C] [BraidedCategory C] [Canon.RibbonCategory C]

omit [Preadditive C] in
/-- The coupon of a morphism on the first of two strands has the value of the morphism on it. -/
theorem same_strandBox {A B : C} (g : A ⟶ B) (p : TangleEnd C) :
    Same [(⟨[], .coupon (strandBox g p), []⟩ : Sl C)] [upS [] [p] g] := by
  refine ⟨[(A, true), p], [(B, true), p], ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ?_⟩
  refine (evalPath_coupon _ _).trans ?_
  change strandBox g p = 𝟙 (endsObject id [(A, true), p]) ≫
    Slice.eval id boxMap (upS [] [p] g) ≫ 𝟙 (endsObject id [(B, true), p])
  simp only [strandBox, upS, arrowS, arrow, boxMap, Slice.eval, padEnds, Generator.eval,
    Generator.src, Generator.tgt, Slice.tgt, List.nil_append, List.cons_append,
    Canon.tensorList_cons,
    Canon.tensorList_nil, tensorListAppendIso_cons, tensorListAppendIso_nil, Iso.trans_hom,
    Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom, whiskerLeftIso_inv]
  dsimp [endObject]
  monoidal

omit [Preadditive C] in
/-- Two morphisms on the first of two strands compose. -/
theorem same_strandBox_comp {A B D : C} (g : A ⟶ B) (h : B ⟶ D) (p : TangleEnd C) :
    Same [(⟨[], .coupon (strandBox (g ≫ h) p), []⟩ : Sl C)]
      [(⟨[], .coupon (strandBox g p), []⟩ : Sl C), ⟨[], .coupon (strandBox h p), []⟩] := by
  have p₁ : IsPath [(A, true), p] [(⟨[], .coupon (strandBox g p), []⟩ : Sl C)] [(B, true), p] :=
    ⟨rfl, rfl⟩
  have p₂ : IsPath [(B, true), p] [(⟨[], .coupon (strandBox h p), []⟩ : Sl C)] [(D, true), p] :=
    ⟨rfl, rfl⟩
  refine ⟨[(A, true), p], [(D, true), p], ⟨rfl, rfl⟩, p₁.append p₂, ?_⟩
  refine Eq.trans ?_ (evalPath_append id boxMap p₁ p₂ (p₁.append p₂)).symm
  refine (evalPath_coupon _ _).trans ((comp_whiskerRight g h _).trans ?_)
  exact congrArg₂ (· ≫ ·) (evalPath_coupon _ p₁).symm (evalPath_coupon _ p₂).symm

variable {F : C} {j : ∀ X : C, (Xᘁ : C) ⊗ X ⟶ F}

/-- A coupon of a morphism on the first of two strands beside a line is the morphism there. -/
theorem pullW_strandBox {A B : C} (g : A ⟶ B) (p : TangleEnd C) (l : List (TangleEnd C))
    (K : Val C) :
    pullW [(⟨l, .coupon (strandBox g p), []⟩ : Sl C)] K (l ++ [(A, true), p]) =
      pullW [upS l [p] g] K (l ++ [(A, true), p]) := by
  have e := pullW_eq_of_evalEq (same_strandBox g p) l []
    (L := l ++ [(A, true), p]) (t := l ++ [(B, true), p]) (t' := l ++ [(B, true), p])
    (by simp [IsPath, Slice.src, Slice.tgt, Slice.whisker, Generator.src, Generator.tgt])
    (by simp [IsPath, Slice.src, Slice.tgt, Slice.whisker, Generator.src, Generator.tgt, upS,
      arrowS]) K
  simpa [Slice.whisker, upS, arrowS] using e

/-- **A morphism is slid round a loop.** -/
theorem pullW_coupon_slide (hj : IsRightDualCoend F j) {c : C} {p : TangleEnd C} (hp : p.1 ≠ c)
    {r : List (TangleEnd C)} {b a : List (Sl C)} (hb : IsPath [] b ([(c, true), p] ++ r))
    (ha : IsPath ([(c, true), p] ++ r) a []) (sb : IsSeparated (fun Y => Y = c) b)
    (sa : IsSeparated (fun Y => Y = c) a)
    (hopen : ∀ b' x a', movedWord b a [] [(c, true), p] r = b' ++ x :: a' →
      ∀ e : TangleEnd C, keep (fun Y => Y = c) x.gen = some (.cup e) → e.1 = c →
        mate (evs (nf (fun Y => Y = c) a').word) x.left.length ≠ x.left.length + 1)
    {A B : C} (g : A ⟶ B) (h : B ⟶ A) :
    pullW (b.map (blueSlice (toColour c A)) ++
        (⟨[], .coupon (strandBox (g ≫ h) p), r.map (Prod.map (toColour c A) _root_.id)⟩ ::
          a.map (blueSlice (toColour c A)))) (single [] (𝟙 (𝟙_ C))) [] =
      pullW (b.map (blueSlice (toColour c B)) ++
        (⟨[], .coupon (strandBox (h ≫ g) p), r.map (Prod.map (toColour c B) _root_.id)⟩ ::
          a.map (blueSlice (toColour c B)))) (single [] (𝟙 (𝟙_ C))) [] := by
  obtain ⟨Z, d⟩ := p
  let α : 𝟙_ C ⟶ F := 0
  let red : C → Prop := fun Y => Y = c
  let q : TangleEnd C := (Z, !d)
  let s : List (TangleEnd C) := [(c, true), (Z, d)]
  let rest := movedWord b a [] s r
  have hds : dualEnds s ++ s = [q, (c, false), (c, true), (Z, d)] := by
    simp [s, q, dualEnds, TangleEnd.flip]
  have hrest : IsPath [q, (c, false), (c, true), (Z, d)] rest [] :=
    hds ▸ isPath_movedWord (l := []) (by simpa [s] using hb) (by simpa [s] using ha)
  have srest : IsSeparated red rest := by
    rw [isSeparated_iff] at sb sa ⊢
    intro z hz
    simp only [rest, movedWord, List.mem_append] at hz
    rcases hz with hz | hz | hz
    · exact ((couponsBlue_map_whisker _ _).2 sb) z hz
    · intro _ _ box hg
      obtain ⟨y, -, rfl⟩ : ∃ y ∈ carryWord (Coupon := NoCoupon C) [] s r (dualEnds s ++ s) s,
          y.liftNoCoupon = z := List.mem_map.1
        (map_liftNoCoupon_carryWord (Coupon := Box C) [] s r (dualEnds s ++ s) s ▸ hz)
      obtain ⟨l₀, g₀, r₀⟩ := y
      cases g₀ with
      | coupon box => exact nomatch box
      | _ => simp [Generator.liftNoCoupon] at hg
    · exact sa z hz
  have rr := reads_nf hrest srest
  set E := (nf red rest).ends with hE
  set Φ := (nf red rest).vec with hΦdef
  set w := evs (nf red rest).word with hwdef
  let K : Val C := fun L => pullW (Φ.map (Slice.whisker · L [])) (zv j α w) L
  have hΦ : IsPath [] Φ E := rr.vec
  -- the colour `c` is on one arc
  have hm : mate w 1 = 2 := by
    refine mate_eq_succ_of_fit (A := [q]) (x := (c, false)) (y := (c, true)) (B := (Z, d) :: E)
      (valid_evs rr.word) (fit_evs rr.word) fun e he => ?_
    simp only [List.cons_append, List.nil_append, List.mem_cons] at he
    rcases he with rfl | rfl | he
    · exact hp
    · exact hp
    · exact fun h' => rr.blue e he h'
  -- the word above the moved place, recoloured
  have moved : ∀ (X : C) (f : Box C [(X, true), (Z, d)] [(X, true), (Z, d)]),
      pullW (b.map (blueSlice (toColour c X)) ++
        (⟨[], .coupon f, r.map (Prod.map (toColour c X) _root_.id)⟩ ::
          a.map (blueSlice (toColour c X)))) (single [] (𝟙 (𝟙_ C))) [] =
      pullW [⟨[], .cup q, []⟩, ⟨[q], .cup (X, false), [(Z, d)]⟩,
        ⟨[q, (X, false)], .coupon f, []⟩] K [] := by
    intro X f
    set σ := toColour c X
    have hσ := isBlueing_toColour c X
    have hZ : σ Z = Z := toColour_of_ne X hp
    let s' : List (TangleEnd C) := [(X, true), (Z, d)]
    have hs' : s.map (Prod.map σ _root_.id) = s' := by
      simp [s, s', Prod.map, hZ, σ, toColour_self]
    have hmoved : rest.map (blueSlice σ) = movedWord (b.map (blueSlice σ)) (a.map (blueSlice σ))
        [] s' (r.map (Prod.map σ _root_.id)) := by
      simp only [rest, movedWord, List.map_append, map_mapColours_whisker,
        map_mapColours_carryWord, List.map_nil, ← dualEnds_map, hs']
    have hb' : IsPath [] (b.map (blueSlice σ)) ([] ++ (s' ++ r.map (Prod.map σ _root_.id))) := by
      simpa [← hs', s] using hb.mapColours σ (fun {_ _} box => substituteBox σ box)
    have ha' : IsPath ([] ++ (s' ++ r.map (Prod.map σ _root_.id))) (a.map (blueSlice σ)) [] := by
      simpa [← hs', s] using ha.mapColours σ (fun {_ _} box => substituteBox σ box)
    have iso := wordIsotopic_movedWord_coupon hb' ha' f
    rw [← hmoved] at iso
    refine (pullW_eq_of_wordIsotopic iso _).symm.trans ?_
    let S : List (TangleEnd C) := [q, (X, false), (X, true), (Z, d)]
    have hS : [q, (c, false), (c, true), (Z, d)].map (Prod.map σ _root_.id) = S := by
      simp [S, q, Prod.map, hZ, σ, toColour_self]
    have hblock : blockWord (Generator.coupon f : Generator C (Box C)) =
        [⟨[], .cup q, []⟩, ⟨[q], .cup (X, false), [(Z, d)]⟩,
          ⟨[q, (X, false)], .coupon f, []⟩] := by
      simp [blockWord, q, Generator.src, dualEnds, TangleEnd.flip, cupsWord, Slice.whisker]
    rw [hblock, pullW_append]
    refine pullW_congr (t := S) ?_ ?_
    · simp [S, q, IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt, TangleEnd.flip]
    obtain ⟨Ψ, hrel, hiso⟩ := hσ.exists_related (j := j) (α := α) hj hrest srest hopen
    rw [hS] at hrel
    have hpath : IsPath S (rest.map (blueSlice σ)) [] := by
      rw [← hS]
      simpa using hrest.mapColours σ (fun {_ _} box => substituteBox σ box)
    have e := pullW_nf (j := j) (α := α) (fun _ => False) [] hpath
      (hσ.isSeparated_blueSlice srest) (fun x _ a => by
        intro hk
        exact red_of_keep_cup hk) []
    simp only [List.append_nil, map_whisker_nil] at e
    have hfit : Fit (mate w) (S ++ E) := by
      simpa [w, evs_map_bareMap] using fit_evs hrel.fst.word
    have e' := hrel.value S (Recoloured.refl S) (by simpa [evs_map_bareMap] using hfit)
    have hz : zv j α [] = single [] (𝟙 (𝟙_ C)) := rfl
    rw [hz] at e
    refine (eq_of_line_eq (List.append_nil S).symm e).symm.trans ?_
    have hiso' := hiso.whisker S []
    simp only [List.append_nil] at hiso'
    refine (pullW_eq_of_wordIsotopic hiso' _).trans ?_
    rw [List.map_append, pullW_append]
    refine pullW_congr (t := S ++ E) (by simpa using hΦ.whisker S []) ?_
    simpa [evs_map_bareMap, w] using e'.symm
  -- dinaturality of the family above the moved place
  have slideK : ∀ {X Y : C} (m : X ⟶ Y),
      pullW [upS [q, (Y, false)] [(Z, d)] m] K [q, (Y, false), (X, true), (Z, d)] =
        pullW [downS [q] [(X, true), (Z, d)] m] K [q, (Y, false), (X, true), (Z, d)] := by
    intro X Y m
    let M : List (TangleEnd C) := [q, (Y, false), (X, true), (Z, d)]
    have push : ∀ x : Sl C, x.src = M →
        pullW [x] K M = pullW (Φ.map (Slice.whisker · M []))
          (pullW [x.whisker [] E] (zv j α w)) M := by
      intro x hx
      have hx' : IsPath M [x] x.tgt := ⟨hx, rfl⟩
      have e := pullW_comm hx' hΦ (zv j α w)
      simp only [List.map_cons, List.map_nil, Slice.whisker_nil] at e
      exact (pullW_congr (K := K) (K' := pullW (Φ.map (Slice.whisker · x.tgt [])) (zv j α w))
        hx' rfl).trans e
    rw [push _ (by simp [M]), push _ (by simp [M])]
    refine pullW_congr (t := M ++ E) (by simpa using hΦ.whisker M []) ?_
    have hv : Valid w ((M ++ E).map Prod.snd) := by
      simpa [M, w] using valid_evs rr.word
    have hm' : mate w 2 = 1 := by rw [← hm, hv.mate.inv _ (by simp [M])]
    have e := slide hj (α := α) hv m (M := M ++ E) (p := 2) (q := 1) rfl (by simp [M])
      (by simp [M]) hm'
    have e₁ := arrV_append (a := (X, true)) (b := (Y, true)) m (zv j α w) [q, (Y, false)]
      ((Z, d) :: E)
    have e₂ := arrV_append (a := (Y, false)) (b := (X, false)) (rightAdjointMate m) (zv j α w) [q]
      ((X, true) :: (Z, d) :: E)
    simpa [M, upV, downV, upS, downS, arrowS, Slice.whisker] using e₁.symm.trans (e.trans e₂)
  -- one cup to the other
  rw [moved A, moved B]
  refine pullW_congr (w := [(⟨[], .cup q, []⟩ : Sl C)]) (t := [q, (Z, d)])
    (by simp [q, IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt, TangleEnd.flip]) ?_
  let cupS : C → Sl C := fun X => ⟨[q], .cup (X, false), [(Z, d)]⟩
  have pcup : ∀ X, IsPath [q, (Z, d)] [cupS X] [q, (X, false), (X, true), (Z, d)] := fun X => by
    simp [cupS, IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt, TangleEnd.flip]
  have split : ∀ {X Y : C} (g₁ : X ⟶ Y) (g₂ : Y ⟶ X),
      pullW [cupS X, ⟨[q, (X, false)], .coupon (strandBox (g₁ ≫ g₂) (Z, d)), []⟩] K [q, (Z, d)] =
        pullW [cupS X, upS [q, (X, false)] [(Z, d)] g₁, upS [q, (X, false)] [(Z, d)] g₂] K
          [q, (Z, d)] := by
    intro X Y g₁ g₂
    refine pullW_congr (w := [cupS X]) (pcup X) ?_
    have e := pullW_eq_of_evalEq (same_strandBox_comp g₁ g₂ (Z, d)) [q, (X, false)] []
      (L := [q, (X, false), (X, true), (Z, d)]) (t := [q, (X, false), (X, true), (Z, d)])
      (t' := [q, (X, false), (X, true), (Z, d)])
      (by simp [IsPath, Slice.src, Slice.tgt, Slice.whisker, Generator.src, Generator.tgt])
      (by simp [IsPath, Slice.src, Slice.tgt, Slice.whisker, Generator.src, Generator.tgt]) K
    simp only [List.map_cons, List.map_nil, Slice.whisker, List.append_nil] at e
    refine e.trans ?_
    refine (pullW_congr (w := [(⟨[q, (X, false)], .coupon (strandBox g₁ (Z, d)), []⟩ : Sl C)])
      (t := [q, (X, false), (Y, true), (Z, d)])
      (by simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt])
      (pullW_strandBox g₂ (Z, d) [q, (X, false)] K)).trans ?_
    exact pullW_strandBox g₁ (Z, d) [q, (X, false)] _
  show pullW [cupS A, _] K [q, (Z, d)] = pullW [cupS B, _] K [q, (Z, d)]
  rw [split g h, split h g]
  -- `h` to the other side of the cup
  calc pullW [cupS A, upS [q, (A, false)] [(Z, d)] g, upS [q, (A, false)] [(Z, d)] h] K [q, (Z, d)]
      = pullW [cupS A, upS [q, (A, false)] [(Z, d)] g, downS [q] [(B, true), (Z, d)] h] K
          [q, (Z, d)] :=
        pullW_congr (w := [cupS A, upS [q, (A, false)] [(Z, d)] g])
          (t := [q, (A, false), (B, true), (Z, d)])
          (by simp [cupS, IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt,
            TangleEnd.flip, upS, arrowS]) (slideK h)
    _ = pullW [cupS A, downS [q] [(A, true), (Z, d)] h, upS [q, (B, false)] [(Z, d)] g] K
          [q, (Z, d)] := by
        refine pullW_congr (w := [cupS A]) (pcup A) ?_
        have e := pullW_comm (w := [downS [q] [] h]) (v := [upS [] [(Z, d)] g])
          (L := [q, (A, false)]) (T := [q, (B, false)]) (R := [(A, true), (Z, d)])
          (R' := [(B, true), (Z, d)])
          (by simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt, downS, arrowS])
          (by simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt, upS, arrowS]) K
        simpa [Slice.whisker, upS, downS, arrowS] using e.symm
    _ = pullW [cupS B, upS [q, (B, false)] [(Z, d)] h, upS [q, (B, false)] [(Z, d)] g] K
          [q, (Z, d)] := by
        have e := pullW_eq_of_evalEq (evalEq_arrow_cup false h) [q] [(Z, d)]
          (L := [q, (Z, d)]) (t := [q, (B, false), (A, true), (Z, d)])
          (t' := [q, (B, false), (A, true), (Z, d)])
          (by simp [IsPath, Slice.src, Slice.tgt, Slice.whisker, Generator.src, Generator.tgt,
            downS, arrowS, TangleEnd.flip])
          (by simp [IsPath, Slice.src, Slice.tgt, Slice.whisker, Generator.src, Generator.tgt,
            upS, arrowS, TangleEnd.flip])
          (pullW [upS [q, (B, false)] [(Z, d)] g] K)
        simpa [cupS, Slice.whisker, upS, downS, arrowS] using e

end SkeinStructure.GraphBasis

end
