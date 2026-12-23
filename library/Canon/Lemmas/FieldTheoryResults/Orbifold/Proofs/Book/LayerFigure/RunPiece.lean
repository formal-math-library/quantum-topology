/-
The pieces of two layers that are runs.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.LayerFigure.PieceSlabs

/-!
# Runs as pieces

When a diagram is seen from the front in a slab and its steps there, from one level to the next,
are a birth and crossings of the new line with the letters of a block, every piece of the slab has
the run as planar value; likewise above the block with crossings back and a death.

## Main definitions

* `FieldTheoryResults.Orbifold.IsFrontSlab`: a slab in which a diagram is seen from the front.

## Main results

* `FieldTheoryResults.Orbifold.IsFrontSlab.planarValue_eq`: a piece morphism over the slab is the value.
* `FieldTheoryResults.Orbifold.IsFrontSlab.planarValue_runOpen`, `planarValue_runShut`: the two runs
  between other letters.
* `FieldTheoryResults.Orbifold.IsFrontSlab.planarValue_runOpen_nil`, `planarValue_runShut_nil`: the runs
  alone.
-/

open CategoryTheory MonoidalCategory Set Autonomous RibbonGraphB RibbonGraphB.Diagram
open TangleB.RibbonCat (signedObj)
open DefectTQFT.FrobeniusNetwork (IsPiece planarValue stretchLevel stretchLevel_strictMono
  stretchLevel_left stretchLevel_right)

universe z w v u

noncomputable section

namespace FieldTheoryResults.Orbifold

/-- A block without letters on either side. -/
theorem blockOp_nil_nil {L : Type w} {D : Type u} [Category.{v} D] [MonoidalCategory D]
    (o : L → D) {a b : List L} (f : listObj o a ⟶ listObj o b) :
    blockOp o [] f [] = (castIso o (List.append_nil a)).hom ≫ f ≫
      (castIso o (List.append_nil b).symm).hom := by
  rw [blockOp_nil, appIso_nil_right]
  have e : (appIso o b []).inv = (ρ_ _).hom ≫ (castIso o (List.append_nil b).symm).hom := by
    rw [← appIso_nil_right_inv o b]
    simp
  rw [e]
  simp

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]
  [BraidedCategory V] [Preadditive V] [MonoidalPreadditive V] {θ : 𝟭 V ≅ 𝟭 V}
  {hθ : TensorCat.IsRibbon θ} {A B X Y : Boundary V}

/-- **A diagram is seen from the front between two heights**: its points there lie on arcs to the
heights or to coupons, its coupons there are upright and avoided, it is immersed on the screen,
framed to the viewer, and its double points are in the windows. -/
structure IsFrontSlab (E : Diagram A B) (a b : ℝ) (W : Finset (ℝ × ℝ)) : Prop where
  arcs : ∀ r', ∀ s' ∈ Icc (0 : ℝ) 1, (E.strand r' s').2.2 ∈ Icc a b →
    ∃ t ∈ Icc (0 : ℝ) 1, (∀ u ∈ uIcc s' t, (E.strand r' u).2.2 ∈ Icc a b) ∧
      ((E.strand r' t).2.2 = a ∨ (E.strand r' t).2.2 = b ∨
        ∃ c, ∃ q ∈ unitSquare, E.plaque c q = E.strand r' t)
  upright : ∀ c, (∃ q ∈ unitSquare, (E.plaque c q).2.2 ∈ Icc a b) →
    ∃ l r lo hi : ℝ, l < r ∧ lo < hi ∧
      ∀ q ∈ unitSquare, E.plaque c q = (1 / 2, l + (r - l) * q.1, lo + (hi - lo) * q.2)
  immersed : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, (E.strand r s).2.2 ∈ Icc a b →
    (deriv (E.strand r) s).2 ≠ 0
  avoids : ∀ r c, ∀ s ∈ Icc (0 : ℝ) 1, ∀ q ∈ unitSquare, (E.strand r s).2.2 ∈ Icc a b →
    (E.strand r s).2 = (E.plaque c q).2 →
      ∃ e top, (r, e) ∈ E.graph.legs c top ∧ s = level e ∧ q.2 = level top
  viewer : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, (E.strand r s).2.2 ∈ Icc a b →
    (E.framing r s).2.1 * (deriv (E.strand r) s).2.2 =
        (E.framing r s).2.2 * (deriv (E.strand r) s).2.1 →
      0 < viewerPart (deriv (E.strand r) s) (E.framing r s)
  double : ∀ r r', ∀ s ∈ Icc (0 : ℝ) 1, ∀ s' ∈ Icc (0 : ℝ) 1,
    (E.strand r s).2.2 ∈ Icc a b → (E.strand r s).2 = (E.strand r' s').2 → (r, s) ≠ (r', s') →
      ∃ w ∈ W, (E.strand r s).2.2 ∈ Ioo w.1 w.2

variable {E : Diagram A B} {a b : ℝ} {W : Finset (ℝ × ℝ)} {L : Set ℝ} {P : Diagram X Y}

/-- **A piece morphism over a slab seen from the front is the value of the piece.** -/
theorem IsFrontSlab.planarValue_eq (hF : IsFrontSlab E a b W) (hab : a < b)
    (hL : L.Finite) (hLab : L ⊆ Ioo a b) (hLW : ∀ z ∈ L, ∀ w ∈ W, z ∉ Icc w.1 w.2)
    (hreg : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, (E.strand r s).2.2 ∈ L → (deriv (E.strand r) s).2.2 ≠ 0)
    (hcoupon : ∀ c, ∀ q ∈ unitSquare, (E.plaque c q).2.2 ∉ L) {u v : List (V × Bool)}
    {f : listObj signedObj u ⟶ listObj signedObj v}
    (hf : HasPieceMorphism hθ E a b W L a b u v f) (h : IsPiece P E a b) (hX : X.IsCentred)
    (hY : Y.IsCentred) (hu : X.colWord = u) (hv : v = Y.colWord) :
    planarValue hθ P hX hY =
      (castIso signedObj hu).hom ≫ f ≫ (castIso signedObj hv).hom := by
  obtain ⟨P', hfig, hdir⟩ := P.exists_dir_eq_true
  have h' : IsPiece P' E a b := by rw [IsPiece, hfig]; exact h
  have hval : planarValue hθ P hX hY = planarValue hθ P' hX hY := by
    simp only [planarValue, presentedVal_eq_of_figure_eq hθ hX hY hfig.symm]
  have hann := h'.annular_eq_false_of_arcs hab hF.arcs
  have hf' := hf P' h' hann hdir
  rw [stretchLevel_left, stretchLevel_right hab] at hf'
  obtain ⟨R, S, hR, hS, e, e', hfs⟩ := hf'
  rw [hval, planarValue_piece_of_hasSlabValue h' hab
    (h'.isFrontPicture hab hann hF.upright hF.immersed hF.avoids) hX hY
    (h'.isFramedToViewer hab hF.viewer) hF.double hL hLab hLW hreg hcoupon hR hS hfs
    (hu.trans e.symm) (e'.symm.trans hv)]
  simp only [Category.assoc, castIso_hom_trans, castIso_hom_trans_assoc]

variable {ι : Type z} {x : ι → V × Bool} {T : V} {l : List ι} {s : ℕ → ℝ}

omit [Preadditive V] [MonoidalPreadditive V] [BraidedCategory V] [Category.{v} V]
  [MonoidalCategory V] [RightRigidCategory V] in
/-- The levels of a run are finitely many. -/
theorem finite_runLevels (s : ℕ → ℝ) (l : List ι) :
    {z | ∃ k, 0 < k ∧ k ≤ l.length ∧ s k = z}.Finite :=
  ((finite_Icc 0 l.length).image s).subset fun _ ⟨k, _, hk, e⟩ => ⟨k, ⟨k.zero_le, hk⟩, e⟩

/-- **A run below a block, among other letters, is the value of the piece**: the levels `s k` for
`1 ≤ k ≤ l.length` lie in the slab, a birth is under them and one crossing between any two. -/
theorem IsFrontSlab.planarValue_runOpen (hF : IsFrontSlab E a b W)
    (cr : ∀ i, signedObj (x i) ⊗ T ⟶ T ⊗ signedObj (x i)) (hl : l ≠ [])
    (pre post : List (V × Bool)) (hs₀ : s 0 = b) (has : a < s l.length)
    (hlt : ∀ k < l.length, s (k + 1) < s k) (hLdef : L = {z | ∃ k, 0 < k ∧ k ≤ l.length ∧ s k = z})
    (hLW : ∀ z ∈ L, ∀ w ∈ W, z ∉ Icc w.1 w.2)
    (hreg : ∀ r, ∀ t ∈ Icc (0 : ℝ) 1, (E.strand r t).2.2 ∈ L → (deriv (E.strand r) t).2.2 ≠ 0)
    (hcoupon : ∀ c, ∀ q ∈ unitSquare, (E.plaque c q).2.2 ∉ L)
    (hcup : HasPieceMorphism hθ E a b W L a (s l.length) ((pre ++ l.map x) ++ ([] ++ post))
      ((pre ++ l.map x) ++ ([(T, true), (T, false)] ++ post))
      (blockOp signedObj (pre ++ l.map x) (cupOp signedObj (t := (T, true)) (t' := (T, false))
        (η_ T (Tᘁ : V))) post))
    (hv : ∀ k (hk : k < l.length), HasPieceMorphism hθ E a b W L (s (k + 1)) (s k)
      ((pre ++ (l.take k).map x) ++
        ([x l[k], (T, true)] ++ ((l.drop (k + 1)).map x ++ ([(T, false)] ++ post))))
      ((pre ++ (l.take k).map x) ++
        ([(T, true), x l[k]] ++ ((l.drop (k + 1)).map x ++ ([(T, false)] ++ post))))
      (blockOp signedObj (pre ++ (l.take k).map x) (pairOp signedObj (cr l[k]))
        ((l.drop (k + 1)).map x ++ ([(T, false)] ++ post))))
    (h : IsPiece P E a b) (hX : X.IsCentred) (hY : Y.IsCentred)
    (hu : X.colWord = pre ++ (l.map x ++ post))
    (hw : pre ++ (([(T, true)] ++ (l.map x ++ [(T, false)])) ++ post) = Y.colWord) :
    planarValue hθ P hX hY = (castIso signedObj hu).hom ≫
      blockOp signedObj pre (runOpen cr l) post ≫ (castIso signedObj hw).hom := by
  have hsk : ∀ k, 0 < k → k ≤ l.length → s k < b := fun k hk => by
    induction k, (hk : 1 ≤ k) using Nat.le_induction with
    | base => exact fun h1 => hs₀ ▸ hlt 0 h1
    | succ k _ ih => exact fun hk' => (hlt k hk').trans (ih (by omega))
  have hsa : ∀ j, j ≤ l.length → a < s (l.length - j) := fun j => by
    induction j with
    | zero => exact fun _ => by simpa using has
    | succ j ih => exact fun hj => (ih (by omega)).trans (by
        have := hlt (l.length - (j + 1)) (by omega)
        rwa [show l.length - (j + 1) + 1 = l.length - j by omega] at this)
  have hab : a < b := has.trans (hsk _ (List.length_pos_iff.2 hl) le_rfl)
  have hLab : L ⊆ Ioo a b := by
    subst hLdef
    rintro _ ⟨k, hk, hk', rfl⟩
    exact ⟨by simpa [Nat.sub_sub_self hk'] using hsa (l.length - k) (Nat.sub_le _ _), hsk k hk hk'⟩
  refine hF.planarValue_eq hab (hLdef ▸ finite_runLevels s l) hLab hLW hreg hcoupon
    (fun X' Y' P' h' hann hdir => ?_) h hX hY hu hw
  have hmono := stretchLevel_strictMono hab
  have key := hasSlabMorphism_runOpen cr (L := stretchLevel a b '' L) ?_ hl pre post
    (s := fun k => stretchLevel a b (s k)) ?_ ?_ ?_ (hmono has) (fun k hk => hmono (hlt k hk))
    (hcup P' h' hann hdir) (fun k hk => hv k hk P' h' hann hdir)
  · simpa only [hs₀] using key
  · rintro _ ⟨z, hz, rfl⟩
    exact ⟨(stretchLevel_left (a := a) (b := b)) ▸ hmono (hLab hz).1,
      (stretchLevel_right hab) ▸ hmono (hLab hz).2⟩
  · exact mem_insert_iff.2 (Or.inl stretchLevel_left)
  · exact mem_insert_iff.2 (Or.inl (by simp [hs₀, stretchLevel_right hab]))
  · exact fun k hk hk' => mem_image_of_mem _ (hLdef ▸ ⟨k, hk, hk', rfl⟩)

/-- **A run above a block, among other letters, is the value of the piece**: the levels `s k` for
`1 ≤ k ≤ l.length` lie in the slab, one crossing is between any two and a death over them. -/
theorem IsFrontSlab.planarValue_runShut (hF : IsFrontSlab E a b W)
    (cr : ∀ i, T ⊗ signedObj (x i) ⟶ signedObj (x i) ⊗ T) (hl : l ≠ [])
    (pre post : List (V × Bool)) (hs₀ : s 0 = a) (hsb : s l.length < b)
    (hlt : ∀ k < l.length, s k < s (k + 1)) (hLdef : L = {z | ∃ k, 0 < k ∧ k ≤ l.length ∧ s k = z})
    (hLW : ∀ z ∈ L, ∀ w ∈ W, z ∉ Icc w.1 w.2)
    (hreg : ∀ r, ∀ t ∈ Icc (0 : ℝ) 1, (E.strand r t).2.2 ∈ L → (deriv (E.strand r) t).2.2 ≠ 0)
    (hcoupon : ∀ c, ∀ q ∈ unitSquare, (E.plaque c q).2.2 ∉ L)
    (hv : ∀ k (hk : k < l.length), HasPieceMorphism hθ E a b W L (s k) (s (k + 1))
      ((pre ++ (l.take k).map x) ++
        ([(T, true), x l[k]] ++ ((l.drop (k + 1)).map x ++ ([(T, false)] ++ post))))
      ((pre ++ (l.take k).map x) ++
        ([x l[k], (T, true)] ++ ((l.drop (k + 1)).map x ++ ([(T, false)] ++ post))))
      (blockOp signedObj (pre ++ (l.take k).map x) (pairOp signedObj (x := (T, true))
        (y := x l[k]) (x' := x l[k]) (y' := (T, true)) (cr l[k]))
        ((l.drop (k + 1)).map x ++ ([(T, false)] ++ post))))
    (hcap : HasPieceMorphism hθ E a b W L (s l.length) b
      ((pre ++ l.map x) ++ ([(T, true), (T, false)] ++ post)) ((pre ++ l.map x) ++ ([] ++ post))
      (blockOp signedObj (pre ++ l.map x) (capOp signedObj (t := (T, true)) (t' := (T, false))
        (DefectTQFT.evaluationTwisted θ T)) post))
    (h : IsPiece P E a b) (hX : X.IsCentred) (hY : Y.IsCentred)
    (hu : X.colWord = pre ++ (([(T, true)] ++ (l.map x ++ [(T, false)])) ++ post))
    (hw : pre ++ (l.map x ++ post) = Y.colWord) :
    planarValue hθ P hX hY = (castIso signedObj hu).hom ≫
      blockOp signedObj pre (runShut θ cr l) post ≫ (castIso signedObj hw).hom := by
  have hsk : ∀ k, 0 < k → k ≤ l.length → a < s k := fun k hk => by
    induction k, (hk : 1 ≤ k) using Nat.le_induction with
    | base => exact fun h1 => hs₀ ▸ hlt 0 h1
    | succ k _ ih => exact fun hk' => (ih (by omega)).trans (hlt k hk')
  have hsb' : ∀ j, j ≤ l.length → s (l.length - j) < b := fun j => by
    induction j with
    | zero => exact fun _ => by simpa using hsb
    | succ j ih => exact fun hj => lt_trans (by
        have := hlt (l.length - (j + 1)) (by omega)
        rwa [show l.length - (j + 1) + 1 = l.length - j by omega] at this) (ih (by omega))
  have hab : a < b := (hsk _ (List.length_pos_iff.2 hl) le_rfl).trans hsb
  have hLab : L ⊆ Ioo a b := by
    subst hLdef
    rintro _ ⟨k, hk, hk', rfl⟩
    exact ⟨hsk k hk hk', by simpa [Nat.sub_sub_self hk'] using hsb' (l.length - k) (Nat.sub_le _ _)⟩
  refine hF.planarValue_eq hab (hLdef ▸ finite_runLevels s l) hLab hLW hreg hcoupon
    (fun X' Y' P' h' hann hdir => ?_) h hX hY hu hw
  have hmono := stretchLevel_strictMono hab
  have key := hasSlabMorphism_runShut cr (L := stretchLevel a b '' L) ?_ hl pre post
    (s := fun k => stretchLevel a b (s k)) ?_ ?_ ?_ (hmono hsb) (fun k hk => hmono (hlt k hk))
    (fun k hk => hv k hk P' h' hann hdir) (hcap P' h' hann hdir)
  · simpa only [hs₀] using key
  · rintro _ ⟨z, hz, rfl⟩
    exact ⟨(stretchLevel_left (a := a) (b := b)) ▸ hmono (hLab hz).1,
      (stretchLevel_right hab) ▸ hmono (hLab hz).2⟩
  · exact mem_insert_iff.2 (Or.inl (by simp [hs₀]))
  · exact mem_insert_iff.2 (Or.inl (stretchLevel_right hab))
  · exact fun k hk hk' => mem_image_of_mem _ (hLdef ▸ ⟨k, hk, hk', rfl⟩)

/-- **A run below a block alone is the value of the piece.** -/
theorem IsFrontSlab.planarValue_runOpen_nil (hF : IsFrontSlab E a b W)
    (cr : ∀ i, signedObj (x i) ⊗ T ⟶ T ⊗ signedObj (x i)) (hl : l ≠ [])
    (hs₀ : s 0 = b) (has : a < s l.length)
    (hlt : ∀ k < l.length, s (k + 1) < s k) (hLdef : L = {z | ∃ k, 0 < k ∧ k ≤ l.length ∧ s k = z})
    (hLW : ∀ z ∈ L, ∀ w ∈ W, z ∉ Icc w.1 w.2)
    (hreg : ∀ r, ∀ t ∈ Icc (0 : ℝ) 1, (E.strand r t).2.2 ∈ L → (deriv (E.strand r) t).2.2 ≠ 0)
    (hcoupon : ∀ c, ∀ q ∈ unitSquare, (E.plaque c q).2.2 ∉ L)
    (hcup : HasPieceMorphism hθ E a b W L a (s l.length) (([] ++ l.map x) ++ ([] ++ []))
      (([] ++ l.map x) ++ ([(T, true), (T, false)] ++ []))
      (blockOp signedObj ([] ++ l.map x) (cupOp signedObj (t := (T, true)) (t' := (T, false))
        (η_ T (Tᘁ : V))) []))
    (hv : ∀ k (hk : k < l.length), HasPieceMorphism hθ E a b W L (s (k + 1)) (s k)
      (([] ++ (l.take k).map x) ++
        ([x l[k], (T, true)] ++ ((l.drop (k + 1)).map x ++ ([(T, false)] ++ []))))
      (([] ++ (l.take k).map x) ++
        ([(T, true), x l[k]] ++ ((l.drop (k + 1)).map x ++ ([(T, false)] ++ []))))
      (blockOp signedObj ([] ++ (l.take k).map x) (pairOp signedObj (cr l[k]))
        ((l.drop (k + 1)).map x ++ ([(T, false)] ++ []))))
    (h : IsPiece P E a b) (hX : X.IsCentred) (hY : Y.IsCentred) (hu : X.colWord = l.map x)
    (hw : [(T, true)] ++ (l.map x ++ [(T, false)]) = Y.colWord) :
    planarValue hθ P hX hY = (castIso signedObj hu).hom ≫ runOpen cr l ≫
      (castIso signedObj hw).hom := by
  rw [hF.planarValue_runOpen cr hl [] [] hs₀ has hlt hLdef hLW hreg hcoupon hcup hv h hX hY
    (hu.trans (by simp)) (Eq.trans (by simp) hw), blockOp_nil_nil]
  simp only [Category.assoc, castIso_hom_trans, castIso_hom_trans_assoc]

/-- **A run above a block alone is the value of the piece.** -/
theorem IsFrontSlab.planarValue_runShut_nil (hF : IsFrontSlab E a b W)
    (cr : ∀ i, T ⊗ signedObj (x i) ⟶ signedObj (x i) ⊗ T) (hl : l ≠ [])
    (hs₀ : s 0 = a) (hsb : s l.length < b)
    (hlt : ∀ k < l.length, s k < s (k + 1)) (hLdef : L = {z | ∃ k, 0 < k ∧ k ≤ l.length ∧ s k = z})
    (hLW : ∀ z ∈ L, ∀ w ∈ W, z ∉ Icc w.1 w.2)
    (hreg : ∀ r, ∀ t ∈ Icc (0 : ℝ) 1, (E.strand r t).2.2 ∈ L → (deriv (E.strand r) t).2.2 ≠ 0)
    (hcoupon : ∀ c, ∀ q ∈ unitSquare, (E.plaque c q).2.2 ∉ L)
    (hv : ∀ k (hk : k < l.length), HasPieceMorphism hθ E a b W L (s k) (s (k + 1))
      (([] ++ (l.take k).map x) ++
        ([(T, true), x l[k]] ++ ((l.drop (k + 1)).map x ++ ([(T, false)] ++ []))))
      (([] ++ (l.take k).map x) ++
        ([x l[k], (T, true)] ++ ((l.drop (k + 1)).map x ++ ([(T, false)] ++ []))))
      (blockOp signedObj ([] ++ (l.take k).map x) (pairOp signedObj (x := (T, true))
        (y := x l[k]) (x' := x l[k]) (y' := (T, true)) (cr l[k]))
        ((l.drop (k + 1)).map x ++ ([(T, false)] ++ []))))
    (hcap : HasPieceMorphism hθ E a b W L (s l.length) b
      (([] ++ l.map x) ++ ([(T, true), (T, false)] ++ [])) (([] ++ l.map x) ++ ([] ++ []))
      (blockOp signedObj ([] ++ l.map x) (capOp signedObj (t := (T, true)) (t' := (T, false))
        (DefectTQFT.evaluationTwisted θ T)) []))
    (h : IsPiece P E a b) (hX : X.IsCentred) (hY : Y.IsCentred)
    (hu : X.colWord = [(T, true)] ++ (l.map x ++ [(T, false)])) (hw : l.map x = Y.colWord) :
    planarValue hθ P hX hY = (castIso signedObj hu).hom ≫ runShut θ cr l ≫
      (castIso signedObj hw).hom := by
  rw [hF.planarValue_runShut cr hl [] [] hs₀ hsb hlt hLdef hLW hreg hcoupon hv hcap h hX hY
    (hu.trans (by simp)) (Eq.trans (by simp) hw), blockOp_nil_nil]
  simp only [Category.assoc, castIso_hom_trans, castIso_hom_trans_assoc]

end FieldTheoryResults.Orbifold

end
