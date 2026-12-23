/-
The value of a piece with straight lines outside a strip.
-/
import Canon.Homfly.GraphBasis.Proofs.Manifold.PartDiagram
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.LayerFigure.Staircase

/-!
# The middle between straight lines

A diagram whose ribbons outside a strip are straight lines over its boundary points is the
diagram of its part in the strip beside these lines, so its value is some morphism on the block of
the letters in the strip.  For the piece between the two layers this is a morphism inside the two
lines at rest on each side.

## Main results

* `FieldTheoryResults.Orbifold.exists_insideDiagram`: the part in the strip and the value of the piece.
* `FieldTheoryResults.Orbifold.exists_middleValue`: the value of the piece between the layers.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB RibbonGraphB.Diagram Autonomous
open TangleB.RibbonCat (signedObj)
open DefectTQFT.FrobeniusNetwork (planarValue)
open SkeinStructure.GraphBasis (IsEndsIn partDiagram figure_partDiagram support_partDiagram_subset)

universe v u

noncomputable section

namespace FieldTheoryResults.Orbifold

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]
  [Preadditive V] [MonoidalPreadditive V] [BraidedCategory V] {θ : 𝟭 V ≅ 𝟭 V}

/-- **A piece that is straight outside a strip.**  If the ribbons of a diagram outside the strip
`lo < y < hi` are the straight lines over the points there and its coupons lie in the strip, then
its part in the strip is a diagram, and the value is that of the part on the block of the letters
in the strip. -/
theorem exists_insideDiagram (hθ : TensorCat.IsRibbon θ) {X Y L R : Boundary V}
    (hX : X.IsCentred) (hY : Y.IsCentred) {lo hi : ℝ} (hlo : 0 < lo) (hlh : lo < hi) (hhi : hi < 1)
    (hXs : ∀ a ∈ X.pts, a.1.2 ≠ lo ∧ a.1.2 ≠ hi) (hYs : ∀ a ∈ Y.pts, a.1.2 ≠ lo ∧ a.1.2 ≠ hi)
    (hLX : L.pts = X.pts ∩ {a | a.1.2 < lo}) (hLY : L.pts = Y.pts ∩ {a | a.1.2 < lo})
    (hRX : R.pts = X.pts ∩ {a | hi < a.1.2}) (hRY : R.pts = Y.pts ∩ {a | hi < a.1.2})
    (P : Diagram X Y)
    (hlines : {z ∈ P.figure.1 | z.1.2.1 ∉ Ioo lo hi} = (L.cylinder ⊔ R.cylinder).1)
    (hcoupons : ∀ w ∈ P.figure.2, ∀ q, (w.1 q).2.1 ∈ Ioo lo hi) :
    ∃ (A B : Boundary V) (hA : A.IsCentred) (hB : B.IsCentred) (D : Diagram A B)
      (eX : X.colWord = L.colWord ++ (A.colWord ++ R.colWord))
      (eY : Y.colWord = L.colWord ++ (B.colWord ++ R.colWord)),
      A.pts = X.pts ∩ {a | a.1.2 ∈ Ioo lo hi} ∧ B.pts = Y.pts ∩ {a | a.1.2 ∈ Ioo lo hi} ∧
      D.figure = ({z ∈ P.figure.1 | z.1.2.1 ∈ Ioo lo hi}, P.figure.2) ∧
      planarValue hθ P hX hY = (castIso signedObj eX).hom ≫
        blockOp signedObj L.colWord (planarValue hθ D hA hB) R.colWord ≫
          (castIso signedObj eY.symm).hom := by
  obtain ⟨A, hA, hAc⟩ := exists_subBoundary X {a | a.1.2 ∈ Ioo lo hi}
  obtain ⟨B, hB, hBc⟩ := exists_subBoundary Y {a | a.1.2 ∈ Ioo lo hi}
  set K : Set (ℝ × ℝ × ℝ) := {p | p.2.1 ∈ Ioo lo hi}
  -- a ribbon point out of the strip is off its two sides
  have hoff : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1,
      (P.strand r s).2.1 ∈ Ioo lo hi ∨ (P.strand r s).2.1 < lo ∨ hi < (P.strand r s).2.1 := by
    intro r s hs
    refine or_iff_not_imp_left.2 fun h => ?_
    have hz : (P.strand r s, (1 * outward (P.graph.dir r)) • deriv (P.strand r) s,
        (1 : ℝ) • P.framing r s + (0 : ℝ) • deriv (P.strand r) s, P.colouring.ribbon r) ∈
          {z ∈ P.figure.1 | z.1.2.1 ∉ Ioo lo hi} :=
      ⟨⟨r, s, hs, 1, one_pos, 1, one_pos, 0, rfl⟩, h⟩
    rw [hlines] at hz
    rcases hz with hz | hz <;> obtain ⟨a, ha, e⟩ := Boundary.exists_eq_of_mem_cylinder _ hz
    · rw [hLX] at ha
      exact Or.inl (e ▸ ha.2)
    · rw [hRX] at ha
      exact Or.inr (e ▸ ha.2)
  have hside : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      P.strand r s ∈ K → P.strand r t ∈ K := by
    intro r s hs t ht hsK
    have hc : _root_.IsPreconnected ((fun u => (P.strand r u).2.1) '' Icc (0 : ℝ) 1) :=
      isPreconnected_Icc.image _ (P.strand_contDiff r).continuous.snd.fst.continuousOn
    rcases hoff r t ht with h | h | h
    · exact h
    · have := hc.Icc_subset (mem_image_of_mem _ ht) (mem_image_of_mem _ hs) ⟨h.le, hsK.1.le⟩
      obtain ⟨u, hu, e⟩ := this
      have e' : (P.strand r u).2.1 = lo := e
      rcases hoff r u hu with h' | h' | h'
      · exact absurd h'.1 e'.le.not_gt
      · exact absurd h' e'.ge.not_gt
      · exact absurd (e' ▸ h') hlh.le.not_gt
    · have := hc.Icc_subset (mem_image_of_mem _ hs) (mem_image_of_mem _ ht) ⟨hsK.2.le, h.le⟩
      obtain ⟨u, hu, e⟩ := this
      have e' : (P.strand r u).2.1 = hi := e
      rcases hoff r u hu with h' | h' | h'
      · exact absurd h'.2 e'.ge.not_gt
      · exact absurd (e' ▸ h') hlh.le.not_gt
      · exact absurd h' e'.le.not_gt
  have hsquare : ∀ c, ∀ q ∈ unitSquare, P.plaque c q ∈ K := fun c q hq =>
    hcoupons ((fun p : unitSquare => P.plaque c p), Arrow.mk (P.colouring.coupon c)) ⟨c, rfl⟩
      ⟨q, hq⟩
  have hsep : P.Separates K :=
    ⟨fun r s hs => ⟨hside r s hs 0 ⟨le_rfl, zero_le_one⟩,
      hside r 0 ⟨le_rfl, zero_le_one⟩ s hs⟩,
      fun c q hq => iff_of_true (hsquare c q hq)
        (hsquare c _ ⟨⟨le_rfl, zero_le_one⟩, le_rfl, zero_le_one⟩)⟩
  have hends : IsEndsIn P K A B := by
    refine ⟨fun top a ha => ?_, fun b hb hbK top a ha h => ?_⟩
    · have ha' : a ∈ (if top then Y else X).pts ∧ a.1.2 ∈ Ioo lo hi := by
        cases top
        · exact hA.subset ha
        · exact hB.subset ha
      obtain ⟨b, hb, e⟩ := P.boundary_covered top a ha'.1
      refine ⟨b, hb, hside b.1 _ (level_mem_Icc b.2) 0 ⟨le_rfl, zero_le_one⟩ ?_, e⟩
      rw [show K = {p | p.2.1 ∈ Ioo lo hi} from rfl, mem_ofPred_eq, e]
      exact ha'.2
    · have hK' := hside b.1 0 ⟨le_rfl, zero_le_one⟩ _ (level_mem_Icc b.2) hbK
      rw [show K = {p | p.2.1 ∈ Ioo lo hi} from rfl, mem_ofPred_eq, h] at hK'
      cases top
      · exact hA.symm ▸ ⟨ha, hK'⟩
      · exact hB.symm ▸ ⟨ha, hK'⟩
  have hD : (partDiagram P hsep hends).figure =
      ({z ∈ P.figure.1 | z.1.2.1 ∈ Ioo lo hi}, P.figure.2) := by
    rw [figure_partDiagram]
    exact Prod.ext rfl (sep_eq_self_iff_mem_true.2 hcoupons)
  have hsplit : ∀ {Z A : Boundary V}, A.pts = Z.pts ∩ {a | a.1.2 ∈ Ioo lo hi} →
      L.pts = Z.pts ∩ {a | a.1.2 < lo} → R.pts = Z.pts ∩ {a | hi < a.1.2} →
      (∀ a ∈ Z.pts, a.1.2 ≠ lo ∧ a.1.2 ≠ hi) → Z.pts = L.pts ∪ (A.pts ∪ R.pts) := by
    intro Z A hA hL hR hs
    rw [hA, hL, hR, ← inter_union_distrib_left, ← inter_union_distrib_left]
    refine (inter_eq_left.2 fun a ha => ?_).symm
    rcases lt_or_gt_of_ne (hs a ha).1 with h | h
    · exact Or.inl h
    · exact Or.inr ((lt_or_gt_of_ne (hs a ha).2).imp (fun h' => ⟨h, h'⟩) id)
  have eX := colWord_eq_blocks hlh hXs hLX hA hRX
  have eY := colWord_eq_blocks hlh hYs hLY hB hRY
  refine ⟨A, B, hAc hX, hBc hY, _, eX, eY, hA, hB, hD, ?_⟩
  refine planarValue_besideLines hθ (hAc hX) (hBc hY) hX hY (hsplit hA hLX hRX hXs)
    (hsplit hB hLY hRY hYs) hlo hlh hhi (fun a ha => (hLX ▸ ha).2) (fun a ha => (hRX ▸ ha).2)
    (fun a ha => (hA ▸ ha).2) (fun a ha => (hB ▸ ha).2) _
    (fun p hp => (support_partDiagram_subset hsep hends hp).2) P ?_ eX eY.symm
  rw [hD]
  refine Prod.ext ?_ ?_
  · simp only [Prod.fst_sup, sup_eq_union]
    have hl : {z ∈ P.figure.1 | z.1.2.1 ∉ Ioo lo hi} = L.cylinder.1 ∪ R.cylinder.1 := hlines
    rw [← union_assoc, union_comm L.cylinder.1, union_assoc, ← hl]
    ext z
    exact ⟨fun hz => (em _).imp (⟨hz, ·⟩) (⟨hz, ·⟩), fun hz => hz.elim And.left And.left⟩
  · exact ((empty_union _).trans (union_empty _)).symm

/-- **The piece between the two layers**: straight lines outside a strip, two on each side, give
some morphism inside two lines at rest on each side. -/
theorem exists_middleValue (hθ : TensorCat.IsRibbon θ) {T : V} {w w' : List (V × Bool)}
    {X Y L R : Boundary V} (hX : X.IsCentred) (hY : Y.IsCentred)
    (eX : X.colWord = [(T, true)] ++ (([(T, true)] ++ (w ++ [(T, false)])) ++ [(T, false)]))
    (eY : Y.colWord = [(T, true)] ++ (([(T, true)] ++ (w' ++ [(T, false)])) ++ [(T, false)]))
    (hLw : L.colWord = [(T, true), (T, true)]) (hRw : R.colWord = [(T, false), (T, false)])
    {lo hi : ℝ} (hlo : 0 < lo) (hlh : lo < hi) (hhi : hi < 1)
    (hXs : ∀ a ∈ X.pts, a.1.2 ≠ lo ∧ a.1.2 ≠ hi) (hYs : ∀ a ∈ Y.pts, a.1.2 ≠ lo ∧ a.1.2 ≠ hi)
    (hLX : L.pts = X.pts ∩ {a | a.1.2 < lo}) (hLY : L.pts = Y.pts ∩ {a | a.1.2 < lo})
    (hRX : R.pts = X.pts ∩ {a | hi < a.1.2}) (hRY : R.pts = Y.pts ∩ {a | hi < a.1.2})
    (P : Diagram X Y)
    (hlines : {z ∈ P.figure.1 | z.1.2.1 ∉ Ioo lo hi} = (L.cylinder ⊔ R.cylinder).1)
    (hcoupons : ∀ w ∈ P.figure.2, ∀ q, (w.1 q).2.1 ∈ Ioo lo hi) :
    ∃ f : listObj signedObj w ⟶ listObj signedObj w',
      planarValue hθ P hX hY = (castIso signedObj eX).hom ≫
        blockOp signedObj [(T, true)] (blockOp signedObj [(T, true)] f [(T, false)]) [(T, false)] ≫
          (castIso signedObj eY.symm).hom := by
  obtain ⟨A, B, hA, hB, D, eX', eY', -, -, -, hv⟩ :=
    exists_insideDiagram hθ hX hY hlo hlh hhi hXs hYs hLX hLY hRX hRY P hlines hcoupons
  have hw : ∀ {u z v : List (V × Bool)},
      z = [(T, true)] ++ (([(T, true)] ++ (u ++ [(T, false)])) ++ [(T, false)]) →
      z = L.colWord ++ (v ++ R.colWord) → v = u := fun {u z v} e e' => by
    refine (List.append_cancel_right (bs := [(T, false), (T, false)]) ?_).symm
    refine List.append_cancel_left (as := [(T, true), (T, true)]) ?_
    rw [← hLw, ← hRw, ← e', e, hLw, hRw]
    simp
  refine ⟨(castIso signedObj (hw eX eX').symm).hom ≫ planarValue hθ D hA hB ≫
    (castIso signedObj (hw eY eY')).hom, ?_⟩
  have key : ∀ {z z' l r a b u u' : List (V × Bool)} (hl : l = [(T, true), (T, true)])
      (hr : r = [(T, false), (T, false)]) (ha : a = u) (hb : b = u')
      (ez : z = l ++ (a ++ r)) (ez' : l ++ (b ++ r) = z')
      (g : z = [(T, true)] ++ (([(T, true)] ++ (u ++ [(T, false)])) ++ [(T, false)]))
      (g' : [(T, true)] ++ (([(T, true)] ++ (u' ++ [(T, false)])) ++ [(T, false)]) = z')
      (f : listObj signedObj a ⟶ listObj signedObj b),
      (castIso signedObj ez).hom ≫ blockOp signedObj l f r ≫ (castIso signedObj ez').hom =
        (castIso signedObj g).hom ≫ blockOp signedObj [(T, true)] (blockOp signedObj [(T, true)]
          ((castIso signedObj ha.symm).hom ≫ f ≫ (castIso signedObj hb).hom) [(T, false)])
          [(T, false)] ≫ (castIso signedObj g').hom := by
    intro z z' l r a b u u' hl hr ha hb ez ez' g g' f
    subst hl hr ha hb
    simp only [castIso_refl, Iso.refl_hom, Category.id_comp, Category.comp_id, blockOp_blockOp,
      Category.assoc, castIso_hom_trans, castIso_hom_trans_assoc]
    rfl
  rw [hv]
  exact key hLw hRw (hw eX eX') (hw eY eY') eX' eY'.symm eX eY.symm _

end FieldTheoryResults.Orbifold

end
