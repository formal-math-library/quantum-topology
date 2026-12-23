/-
The regions of a book at the seam.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.Cut.RowStrands
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.RegionValue.BlocksJoined
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.RegionValue.RowPath
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.RegionValue.RowStrips

/-!
# The regions of a book at the seam

The leaves read at their references stand side by side in the fan coordinate, each in the strip
of its region between the lines of the other strands, and this row is moved back to the seam.  The
value of the diagram there is, after the reordering to the sweep, the product of the operators of
the leaves on the blocks of their regions.

## Main results

* `FieldTheoryResults.Orbifold.blocksOp_heq`: blocks of words with the same objects.
* `FieldTheoryResults.Orbifold.exists_regionsDiagram`: the diagram at the seam and its value.
-/

open CategoryTheory MonoidalCategory Set Filter Function Topology Autonomous RibbonGraphB
open DefectTQFT.SurgeryHQFT.OpenBook DefectTQFT.SurgeryHQFT.OpenBook.Model
open DefectTQFT.SurgeryHQFT.OpenBook.Cell (BookShears BookChoices BookScene straightPoint centroid
  lane)
open DefectTQFT.SurgeryHQFT.OpenBook.Coordinates (seamPlace seamBoundary seamEnd openHexagon
  isOpen_openHexagon restPath_mem_openHexagon)
open DefectTQFT.SurgeryHQFT.OpenBook.Stages (PageStrand restPath rowTable slots bookFlips)
open DefectTQFT.BookPicture (signedIso)
open TangleB.RibbonCat (signedObj)
open scoped ContDiff

universe w w' v u

noncomputable section

namespace FieldTheoryResults.Orbifold

variable {n : ℕ} {D : Type u} [Category.{v} D] [MonoidalCategory D]

/-- An operator on a block of one word is that on the block of a word with the same objects. -/
theorem blockOp_heq {L : Type w} {L' : Type w'} {o : L → D} {o' : L' → D} :
    ∀ {pre : List L} {pre' : List L'}, pre.map o = pre'.map o' →
    ∀ {m : List L} {m' : List L'}, m.map o = m'.map o' →
    ∀ {post : List L} {post' : List L'}, post.map o = post'.map o' →
    ∀ {f : listObj o m ⟶ listObj o m} {f' : listObj o' m' ⟶ listObj o' m'}, HEq f f' →
      HEq (blockOp o pre f post) (blockOp o' pre' f' post')
  | [], [], _, m, m', hm, post, post', hp, f, f', hf => by
    have hmp : (m ++ post).map o = (m' ++ post').map o' := by simp [hm, hp]
    have comp : ∀ {A A' B B' E E' : D} {u : A ⟶ B} {u' : A' ⟶ B'} {r : B ⟶ E} {r' : B' ⟶ E'},
        A = A' → B = B' → E = E' → HEq u u' → HEq r r' → HEq (u ≫ r) (u' ≫ r') := by
      intro A A' B B' E E' u u' r r' hA hB hE hu hr
      subst hA hB hE
      rw [eq_of_heq hu, eq_of_heq hr]
    have hT : (listObj o m ⊗ listObj o post) = (listObj o' m' ⊗ listObj o' post') := by
      rw [listObj_eq_of_map_eq hm, listObj_eq_of_map_eq hp]
    exact comp (listObj_eq_of_map_eq hmp) hT (listObj_eq_of_map_eq hmp) (appIso_hom_heq hm hp)
      (comp hT hT (listObj_eq_of_map_eq hmp)
        (whiskerRight_heq (listObj_eq_of_map_eq hm) (listObj_eq_of_map_eq hm)
          (listObj_eq_of_map_eq hp) hf)
        (appIso_inv_heq hm hp))
  | [], _ :: _, h, _, _, _, _, _, _, _, _, _ => by simp at h
  | _ :: _, [], h, _, _, _, _, _, _, _, _, _ => by simp at h
  | x :: pre, x' :: pre', h, m, m', hm, post, post', hp, f, f', hf => by
    obtain ⟨hx, h'⟩ := List.cons.inj h
    have e : (pre ++ (m ++ post)).map o = (pre' ++ (m' ++ post')).map o' := by simp [h', hm, hp]
    exact whiskerLeft_heq hx (listObj_eq_of_map_eq e) (listObj_eq_of_map_eq e)
      (blockOp_heq h' hm hp hf)

/-- **Operators on blocks of one word** are those on the blocks of a word with the same
objects. -/
theorem blocksOp_heq {L : Type w} {L' : Type w'} {o : L → D} {o' : L' → D} {W : List L}
    {W' : List L'} (hW : W.map o = W'.map o') :
    ∀ {r : ℕ} {pre mid post : Fin r → List L} {pre' mid' post' : Fin r → List L'}
      {h : ∀ i, W = pre i ++ (mid i ++ post i)} {h' : ∀ i, W' = pre' i ++ (mid' i ++ post' i)}
      {f : ∀ i, listObj o (mid i) ⟶ listObj o (mid i)}
      {f' : ∀ i, listObj o' (mid' i) ⟶ listObj o' (mid' i)},
      (∀ i, (pre i).length = (pre' i).length) → (∀ i, (mid i).map o = (mid' i).map o') →
      (∀ i, HEq (f i) (f' i)) →
      HEq (blocksOp o W pre mid post h f) (blocksOp o' W' pre' mid' post' h' f')
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _ => by
    have : ∀ {A A' : D}, A = A' → HEq (𝟙 A) (𝟙 A') := by rintro A A' rfl; rfl
    exact this (listObj_eq_of_map_eq hW)
  | r + 1, pre, mid, post, pre', mid', post', h, h', f, f', hl, hm, hf => by
    have comp : ∀ {A A' B B' E E' : D} {u : A ⟶ B} {u' : A' ⟶ B'} {r : B ⟶ E} {r' : B' ⟶ E'},
        A = A' → B = B' → E = E' → HEq u u' → HEq r r' → HEq (u ≫ r) (u' ≫ r') := by
      intro A A' B B' E E' u u' r r' hA hB hE hu hr
      subst hA hB hE
      rw [eq_of_heq hu, eq_of_heq hr]
    have cast : ∀ {A A' B B' : D} (e : A = B) (e' : A' = B'), A = A' →
        HEq (eqToHom e) (eqToHom e') := by rintro A A' B B' rfl rfl rfl; rfl
    have e : (pre 0).map o ++ ((mid 0).map o ++ (post 0).map o) =
        (pre' 0).map o' ++ ((mid' 0).map o' ++ (post' 0).map o') := by
      rw [← List.map_append, ← List.map_append, ← h 0, ← List.map_append, ← List.map_append,
        ← h' 0, hW]
    obtain ⟨e₁, e₂⟩ := List.append_inj e (by simp [hl 0])
    have e₃ : (post 0).map o = (post' 0).map o' := by
      rw [hm 0] at e₂
      exact List.append_cancel_left e₂
    have hT : listObj o (pre 0 ++ (mid 0 ++ post 0)) = listObj o' (pre' 0 ++ (mid' 0 ++ post' 0)) :=
      listObj_eq_of_map_eq (by simp only [List.map_append, e])
    have hW' := listObj_eq_of_map_eq hW
    exact comp hW' hT hW' (cast (congrArg (listObj o) (h 0)) (congrArg (listObj o') (h' 0)) hW')
      (comp hT hT hW' (blockOp_heq e₁ (hm 0) e₃ (hf 0)) (comp hT hW' hW'
        (cast (congrArg (listObj o) (h 0).symm) (congrArg (listObj o') (h' 0).symm) hT)
        (blocksOp_heq hW (fun i => hl i.succ) (fun i => hm i.succ) fun i => hf i.succ)))

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C] [MonoidalPreadditive C]
  [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C}

/-- The vertical line of a strand of the row at a place, with its colour and direction. -/
def strandLine (place : PageStrand n → ℝ × ℝ) (pt : PageStrand n → C × Bool) (x : PageStrand n) :
    Figure C :=
  curveFigure (fun u => ((place x).1, (place x).2, u)) (fun _ => (1, 0, 0)) (outward (pt x).2)
    (pt x).1

/-- **The regions of a book at the seam.** -/
theorem exists_regionsDiagram (hθ : TensorCat.IsRibbon θ) {w : List (Fin (n - 1) × Bool)}
    {s : BookShears w} {slack : ℝ} {Ch : BookChoices s slack} (E : BookScene Ch) {t₂ : ℝ}
    (ht : t₂ < E.margin) {r : ℕ} {g a : Fin r → ℕ} (hle : ∀ i, a i + g i ≤ n)
    (ha : ∀ i, 1 ≤ a i) (hn : ∀ i, a i + g i < n) (hord : ∀ i j, i < j → a i + g i < a j)
    {δ : ∀ i, RegionIndex (g i) → C(stdSimplex ℝ (Fin 3), ℝ × ℝ)}
    (hδ : ∀ i, IsRegionPattern (g i) (δ i)) {K₀ : Fin r → ℝ × ℝ × ℝ → ℂ}
    {h₀ : ∀ i, 1 + g i ≤ g i + 2} (hK : ∀ i, IsRegionChart (h₀ i) (δ i) (K₀ i))
    {W : Fin r → ℝ → ℂ × ℝ → ℂ}
    (hW : ∀ i, IsRegionMotion (h₀ := h₀ i) (hle i) (δ i) (K₀ i) (W i))
    {w₀ : ∀ i, List (Fin (g i + 2 - 1) × Bool)} {s₀ : ∀ i, BookShears (w₀ i)} {sk : Fin r → ℝ}
    {C₀ : ∀ i, BookChoices (s₀ i) (sk i)} (E₀ : ∀ i, BookScene (C₀ i)) {t₀ : Fin r → ℝ}
    (ht₀ : ∀ i, t₀ i < (E₀ i).margin) (X : C) (sl : Fin n → C) (colS : PageStrand n → C)
    (hcol : ∀ x, colS x = (pageFactor X sl x).1) (F₀ : Fin r → Figure C)
    {K' : Fin r → Set (ℝ × ℝ × ℝ)} (hK'c : ∀ i, IsCompact (K' i))
    (hF₀ : ∀ i, LiesIn (F₀ i) (K' i)) (hK' : ∀ i, ∀ p ∈ K' i,
      p ∈ lensPlace (K₀ i) (t₀ i) (E₀ i).margin '' openRounded (g i) ∨ ∃ x : RegionIndex (g i),
        straightPoint p = centroid (slots (g i + 2)) (rowTable (g i + 2) (regionTri (h₀ i) x)) ∧
          p.2.2 ∈ ({t₀ i, (E₀ i).margin} : Set ℝ))
    (D₀ : ∀ i, Diagram (blockBoundary X fun k : Fin (g i) => sl ⟨a i + k, by
        have := hle i; omega⟩)
      (blockBoundary X fun k : Fin (g i) => sl ⟨a i + k, by have := hle i; omega⟩))
    (hD₀ : ∀ i, (D₀ i).figure = (F₀ i).map (seamBox (E₀ i) (t₀ i)) ⊔
      blockSlots fun k : Fin (g i) => sl ⟨a i + k, by have := hle i; omega⟩) :
    ∃ D : Diagram (seamBoundary colS) (seamBoundary colS),
      D.figure = ((⨆ x : {x // ∀ i, x ∉ range (regionTri (hle i))},
          lane (fun _ => slots n) (rowTable n x.1) (Icc t₂ E.margin) X) ⊔ ⨆ i, (F₀ i).map
            (regionMove (W i) (t₀ i) (E₀ i).margin t₂ E.margin)).map (seamBox E t₂) ⊔
        slotLines colS ∧
      ∀ (hw : (seamBoundary colS).colWord.map signedObj = (rowWord X sl).map signedObj)
        (pre post : Fin r → List (SweepLetter C))
        (hWd : ∀ i, sweepWord X sl = pre i ++ (regionWord X (fun k : Fin (g i) =>
          sl ⟨a i + k, by have := hle i; omega⟩) ++ post i)),
        (∀ i, (pre i).length = 5 * a i + 1) →
        ((Boundary.evalObjIso _ ≪≫ signedIso signedObj hw).inv ≫
            D.presentedVal hθ (Coordinates.seamBoundary_isCentred colS)
              (Coordinates.seamBoundary_isCentred colS) ≫
            (Boundary.evalObjIso _ ≪≫ signedIso signedObj hw).hom) ≫ sweepMap X sl =
          sweepMap X sl ≫ blocksOp sweepObj (sweepWord X sl) pre
            (fun i => regionWord X fun k : Fin (g i) => sl ⟨a i + k, by have := hle i; omega⟩)
            post hWd fun i => regionValue hθ X _ (D₀ i) := by
  classical
  set pt := pageFactor X sl with hpt
  set slw := fun i => fun k : Fin (g i) => sl ⟨a i + k, by have := hle i; omega⟩ with hslw
  obtain ⟨Pf, hPf, -, hfan, hlay, hnear⟩ := exists_fanPath n (frameSlope n)
  choose Dw hDw hhex hsupp hval using fun i => exists_regionBlock hθ (hδ i) (hK i) (hle i) (ha i)
    (hn i) (hW i) (E₀ i) (ht₀ i) hPf hfan hlay hnear X sl (sl := slw i) (fun _ => rfl) (F₀ i)
    (hK'c i) (hF₀ i) (hK' i) (D₀ i) (hD₀ i) ht
  set XF := fanBoundary pt (id : PageStrand n → PageStrand n) with hXF
  set lo := fun i => fanHeight n ((a i : ℝ) - 1 + 1 / 100 - 1 / 1000) with hlo
  set hi := fun i => fanHeight n ((a i : ℝ) + g i - 1 / 100 + 1 / 1000) with hhi
  have hin := fun i x => fanPlace_mem_fanStrip_iff (hle i) (ha i) (hn i) x
  have hlh : ∀ i, 0 < lo i ∧ lo i < hi i ∧ hi i < 1 := fun i => fanStrip_bounds (ha i) (hn i)
  have hside : ∀ b ∈ XF.pts, ∀ i, b.1.2 ≠ lo i ∧ b.1.2 ≠ hi i := by
    rintro _ ⟨x, rfl⟩ i
    exact ⟨(hin i x).2.1, (hin i x).2.2⟩
  choose XL hXL hXLc using fun i => exists_subBoundary XF {b | b.1.2 < lo i}
  choose XR hXR hXRc using fun i => exists_subBoundary XF {b | hi i < b.1.2}
  obtain ⟨X₀, hX₀, -⟩ := exists_subBoundary XF {b | ∀ i, b.1.2 ∉ Ioo (lo i) (hi i)}
  have hXw : ∀ i, (fanBoundary pt (regionEmb (hle i))).pts =
      XF.pts ∩ {b | b.1.2 ∈ Ioo (lo i) (hi i)} := fun i => by
    ext b
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨⟨regionEmb (hle i) y, rfl⟩, (hin i _).1.2 ⟨y, rfl⟩⟩
    · rintro ⟨⟨x, rfl⟩, hx⟩
      obtain ⟨y, hy⟩ := (hin i x).1.1 hx
      exact ⟨y, by simp only [hy, id]⟩
  have hblocks := fun i => colWord_eq_blocks (hlh i).2.1 (fun b hb => hside b hb i) (hXL i) (hXw i)
    (hXR i)
  have hwc : ∀ i, (fanBoundary pt (regionEmb (hle i))).IsCentred := fun i =>
    isCentred_fanBoundary _ _
  obtain ⟨D₁, hD₁, hv₁⟩ := exists_blocksJoined hθ (isCentred_fanBoundary pt id) hlh
    (fun i j hij => fanStrip_le (hord i j hij)) hside hXL hXw hXR hX₀ hblocks hwc Dw
    fun i p hp => (hsupp i p hp).2
  have hX₀pts : ∀ b ∈ X₀.pts, ∃ x, (∀ i, x ∉ range (regionEmb (hle i))) ∧
      b = (((1 / 2 : ℝ), fanPlace n x), ((1 : ℝ), (0 : ℝ)), pt x) := by
    intro b hb
    rw [hX₀] at hb
    obtain ⟨⟨x, rfl⟩, hx⟩ := hb
    exact ⟨x, fun i hi' => hx i ((hin i x).1.2 hi'), rfl⟩
  obtain ⟨G, D₂, hG, hGd, hD₂, hv₂⟩ := exists_rowMoved hθ E hPf hfan hlay X sl colS hcol D₁
    fun p hp => by
      rcases mem_support_of_figure_eq_sup hD₁ hp with
        (⟨z, hz, rfl⟩ | ⟨w, hw, q, rfl⟩) | (⟨z, hz, rfl⟩ | ⟨w, hw, q, rfl⟩)
      · rw [Prod.fst_iSup, iSup_eq_iUnion] at hz
        obtain ⟨i, hz⟩ := mem_iUnion.1 hz
        exact (hsupp i _ ((Dw i).fst_mem_support_of_mem_figure hz)).1
      · rw [Prod.snd_iSup, iSup_eq_iUnion] at hw
        obtain ⟨i, hw⟩ := mem_iUnion.1 hw
        exact (hsupp i _ ((Dw i).apply_mem_support_of_mem_figure hw q)).1
      · obtain ⟨b, hb, t, -, u, -, q, -, v, rfl⟩ := hz
        obtain ⟨x, -, rfl⟩ := hX₀pts b hb
        exact ⟨_, restPath_mem_openHexagon x, by rw [(hfan x).2.2.1]; simp [fanPlace]⟩
      · exact absurd hw (notMem_empty _)
  -- the lines
  have hline : ∀ x, (strandLine (fun x => ((1 / 2 : ℝ), fanPlace n x)) pt x).map (planeLift G) =
      strandLine (seamPlace n) pt x := fun x => by
    obtain ⟨P, U, hP, hread, hx, -⟩ := exists_seamToFan E hPf hfan hlay
    obtain ⟨hxU, hx1, -, hxv⟩ := hx x
    have hz := restPath_mem_openHexagon (n := n) x
    have e₀ : Pf 1 (pagePlace n (restPath n x)) = (1 / 2, fanPlace n x) := (hfan x).2.2.1
    have hGx : G (1 / 2, fanPlace n x) = seamPlace n x := by
      rw [← e₀, hG _ hz, seamRead_restPath]
    have hGdiff : DifferentiableAt ℝ G (1 / 2, fanPlace n x) :=
      e₀ ▸ (hGd _ hz).differentiableAt (by simp)
    have hfd : fderiv ℝ G (1 / 2, fanPlace n x) (1, 0) = (1, 0) := by
      let R : ℝ × ℝ → ℝ × ℝ := fun q => seamRead E ⟨q.1, q.2⟩
      set r : ℝ × ℝ := ((restPath n x).re, (restPath n x).im)
      have hR : R r = seamPlace n x := seamRead_restPath E x
      have hRd : DifferentiableAt ℝ R r :=
        (contDiff_seamRead_pair E).differentiable (by simp) r
      have hev : G ∘ P 1 ∘ R =ᶠ[𝓝 r] R := by
        have hc : Continuous fun q : ℝ × ℝ => (⟨q.1, q.2⟩ : ℂ) :=
          Complex.equivRealProdCLM.symm.continuous
        filter_upwards [((isOpen_openHexagon n).preimage hc).mem_nhds
          (show (⟨r.1, r.2⟩ : ℂ) ∈ openHexagon n from hz)] with q hq
        show G (P 1 (seamRead E ⟨q.1, q.2⟩)) = _
        rw [(hread _ hq).2, hG _ hq]
      have hPd : DifferentiableAt ℝ (P 1) (R r) :=
        (hP.contDiffAt 1 (hR.symm ▸ hxU)).differentiableAt (by simp)
      have hGd' : DifferentiableAt ℝ G (P 1 (R r)) := by rw [hR, hx1]; exact hGdiff
      have e := (hGd'.hasFDerivAt.comp r (hPd.hasFDerivAt.comp r hRd.hasFDerivAt)).unique
        (hRd.hasFDerivAt.congr_of_eventuallyEq hev)
      have hinj : Function.Injective (fderiv ℝ R r) := by
        refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
        have ha := area_seamRead_pos E r
        have e₁ : fderiv ℝ R r v = v.1 • fderiv ℝ R r (1, 0) + v.2 • fderiv ℝ R r (0, 1) := by
          rw [← map_smul, ← map_smul, ← map_add]
          congr 1
          ext <;> simp
        rw [hv] at e₁
        simp only [CGP.GluingExists.area] at ha
        have h₁ : 0 = v.1 * (fderiv ℝ R r (1, 0)).1 + v.2 * (fderiv ℝ R r (0, 1)).1 :=
          congrArg Prod.fst e₁
        have h₂ : 0 = v.1 * (fderiv ℝ R r (1, 0)).2 + v.2 * (fderiv ℝ R r (0, 1)).2 :=
          congrArg Prod.snd e₁
        refine Prod.ext (mul_right_cancel₀ ha.ne' ?_) (mul_right_cancel₀ ha.ne' ?_)
        · simp only [Prod.fst_zero, zero_mul]
          linear_combination (fderiv ℝ R r (0, 1)).1 * h₂ - (fderiv ℝ R r (0, 1)).2 * h₁
        · simp only [Prod.snd_zero, zero_mul]
          linear_combination (fderiv ℝ R r (1, 0)).2 * h₁ - (fderiv ℝ R r (1, 0)).1 * h₂
      obtain ⟨v, hv⟩ : ∃ v, fderiv ℝ R r v = (1, 0) :=
        LinearMap.surjective_of_injective (f := (fderiv ℝ R r).toLinearMap) hinj (1, 0)
      have := congrArg (fun L : (ℝ × ℝ) →L[ℝ] ℝ × ℝ => L v) e
      simp only [ContinuousLinearMap.comp_apply, hv] at this
      rwa [hR, hxv, hx1] at this
    rw [strandLine, strandLine, map_planeLift_line hGdiff one_pos hfd, hGx]
  -- the figures in the slab
  have hslab : ∀ i, (((F₀ i).map (regionMove (W i) (t₀ i) (E₀ i).margin t₂ E.margin)).map
      (fanBox n Pf t₂ E.margin)).map (planeLift G) =
      ((F₀ i).map (regionMove (W i) (t₀ i) (E₀ i).margin t₂ E.margin)).map (seamBox E t₂) := by
    intro i
    set T := (F₀ i).map (regionMove (W i) (t₀ i) (E₀ i).margin t₂ E.margin)
    have hsp : Continuous straightPoint :=
      Complex.equivRealProdCLM.symm.continuous.comp (continuous_fst.prodMk continuous_snd.fst)
    have hev : ∀ p : ℝ × ℝ × ℝ, straightPoint p ∈ openHexagon n →
        planeLift G ∘ fanBox n Pf t₂ E.margin =ᶠ[𝓝 p] seamBox E t₂ := fun p hp => by
      filter_upwards [((isOpen_openHexagon n).preimage hsp).mem_nhds hp] with p' hp'
      simp only [Function.comp_apply, planeLift, fanBox, Prod.mk.eta, hG _ hp']
      rfl
    rw [map_map_of_differentiableAt T fun z hz => ?_]
    · exact Figure.map_congr (fun z hz => hev _ ((hhex i).1 z hz))
        fun q hq e => (hev _ ((hhex i).2 q hq e)).self_of_nhds
    · have hp := (hhex i).1 z hz
      have hd : DifferentiableAt ℝ
          (fun q : ℝ × ℝ × ℝ => Pf 1 (pagePlace n (straightPoint q))) z.1 := by
        obtain ⟨L, -, hL⟩ := hasFDerivAt_pagePlace (n := n) (straightPoint z.1)
        exact ((hPf.contDiffAt 1 (pagePlace_mem_fanDomain hp)).differentiableAt (by simp)).comp z.1
          (hL.differentiableAt.comp z.1 (Complex.equivRealProdCLM.symm.differentiableAt.comp z.1
            (differentiableAt_fst.prodMk differentiableAt_snd.fst)))
      refine ⟨hd.fst.prodMk (hd.snd.prodMk (by fun_prop)), ?_⟩
      have hg : DifferentiableAt ℝ G ((fanBox n Pf t₂ E.margin z.1).1,
          (fanBox n Pf t₂ E.margin z.1).2.1) := (hGd _ hp).differentiableAt (by simp)
      have h₁ := hg.comp (f := fun q : ℝ × ℝ × ℝ => (q.1, q.2.1)) (fanBox n Pf t₂ E.margin z.1)
        (differentiableAt_fst.prodMk differentiableAt_snd.fst)
      exact h₁.fst.prodMk (h₁.snd.prodMk differentiableAt_snd.snd)
  have hcyl : X₀.cylinder = ⨆ x : {x // ∀ i, x ∉ range (regionEmb (hle i))},
      strandLine (fun x => ((1 / 2 : ℝ), fanPlace n x)) pt x.1 := by
    rw [Boundary.cylinder_eq_iSup_curveFigure]
    refine le_antisymm (iSup₂_le fun b hb => ?_) (iSup_le fun x => ?_)
    · obtain ⟨x, hx, rfl⟩ := hX₀pts b hb
      exact le_iSup_of_le ⟨x, hx⟩ le_rfl
    · refine le_iSup₂_of_le (((1 / 2 : ℝ), fanPlace n x.1), ((1 : ℝ), (0 : ℝ)), pt x.1) ?_ le_rfl
      rw [hX₀]
      exact ⟨⟨x.1, rfl⟩, fun i hm => x.2 i ((hin i x.1).1.1 hm)⟩
  have hfanSlots : ∀ i, fanSlots (hle i) (slw i) = ⨆ k : Fin (g i),
      strandLine (fun x => ((1 / 2 : ℝ), fanPlace n x)) pt (regionEmb (hle i) (.inr k)) := fun i =>
    iSup_congr fun k => rfl
  refine ⟨D₂, ?_, fun hw pre post hWd hlen => ?_⟩
  · rw [hD₂, hD₁, Figure.map_sup, Figure.map_iSup, hcyl, Figure.map_iSup]
    simp only [hline, hDw, Figure.map_sup, hslab, hfanSlots, Figure.map_iSup, iSup_sup_eq]
    have hsl : ∀ k : Fin n, strandLine (seamPlace n) pt (.inr k) = curveFigureOn (Icc (0 : ℝ) 1)
        (fun u => ((seamPlace n (.inr k)).1, (seamPlace n (.inr k)).2, u)) (fun _ => (1, 0, 0))
        (outward false) (colS (.inr k)) := fun k => by rw [hcol]; rfl
    simp only [slotLines, ← hsl]
    have hlane : ∀ i : Fin (4 * (n + 1)),
        (lane (fun _ => slots n) (rowTable n i) (Icc t₂ E.margin) X).map (seamBox E t₂) =
          strandLine (seamPlace n) pt (.inl i) := fun i => map_seamBox_lane E ht i X
    simp only [hlane]
    refine le_antisymm (sup_le (sup_le ?_ ?_) ?_) (sup_le (sup_le ?_ ?_) ?_)
    · exact le_sup_of_le_left le_sup_right
    · exact le_sup_of_le_right (iSup₂_le fun i k => le_iSup_of_le
        ⟨a i + k, by have := hle i; omega⟩ le_rfl)
    · refine iSup_le fun ⟨x, hx⟩ => ?_
      rcases x with j | k
      · refine le_sup_of_le_left (le_sup_of_le_left (le_iSup_of_le ⟨j, fun i hj => ?_⟩ le_rfl))
        obtain ⟨y, hy⟩ := hj
        exact hx i ⟨.inl y, by simp [regionEmb, hy]⟩
      · exact le_sup_of_le_right (le_iSup_of_le k le_rfl)
    · refine le_sup_of_le_right
        (iSup_le fun ⟨j, hj⟩ => le_iSup_of_le ⟨.inl j, fun i hm => ?_⟩ le_rfl)
      obtain ⟨y | k, hy⟩ := hm
      · exact hj i ⟨y, by simpa [regionEmb] using hy⟩
      · simp [regionEmb] at hy
    · exact le_sup_of_le_left le_sup_left
    · refine iSup_le fun k => ?_
      by_cases hk : ∃ i, a i ≤ (k : ℕ) ∧ (k : ℕ) < a i + g i
      · obtain ⟨i, h₁, h₂⟩ := hk
        refine le_sup_of_le_left (le_sup_of_le_right (le_iSup₂_of_le i ⟨k - a i, by omega⟩ ?_))
        rw [show regionEmb (hle i) (.inr ⟨k - a i, by omega⟩) = .inr k by
          simp [regionEmb, Fin.ext_iff]; omega]
      · push Not at hk
        refine le_sup_of_le_right (le_iSup_of_le ⟨.inr k, fun i hm => ?_⟩ le_rfl)
        obtain ⟨y | j, hy⟩ := hm <;> simp [regionEmb, Fin.ext_iff] at hy
        have := hk i (by omega)
        omega
  · have hmS : ∀ x : PageStrand n, sweepObj (strandLetter X sl x) = signedObj (pt x) := fun _ => rfl
    have hsplit := fun i => exists_sweepSplit (hle i) (ha i) (hn i)
    choose preS postS hS hSlen using hsplit
    have hXwW : ∀ i, (fanBoundary pt (regionEmb (hle i))).colWord =
        ((regionOrder (g i)).map (regionEmb (hle i))).map pt := fun i =>
      colWord_fanBoundary pt _ (pairwise_regionOrder (hle i)) fun x => by
        simp [mem_regionOrder]
    have hmid : ∀ i, (fanBoundary pt (regionEmb (hle i))).colWord.map signedObj =
        (regionWord X (slw i)).map sweepObj := fun i => by
      rw [hXwW, ← map_regionOrder X sl (hle i), List.map_map, List.map_map, List.map_map]
      rfl
    have hXFW : XF.colWord = (sweepStrands n).map pt := colWord_fanBoundary_id pt
    have hs : XF.colWord.map signedObj = (sweepWord X sl).map sweepObj := by
      rw [hXFW, ← map_sweepStrands, List.map_map, List.map_map]
      rfl
    have hpre : ∀ i, (XL i).colWord.length = (pre i).length := fun i => by
      rw [hlen i, ← hSlen i]
      obtain ⟨preP, postP, e, hb₁, hb₂⟩ := sweepStrands_eq_append (hle i) (ha i) (hn i)
      have hLword : (XL i).colWord = (preS i).map pt := by
        refine colWord_eq_of_pairwise (fanPlace n) pt (Subtype.val : {x // x ∈ preS i} → _) ?_ ?_
          fun x => ⟨fun hx => ⟨⟨x, hx⟩, rfl⟩, fun ⟨y, hy⟩ => hy ▸ y.2⟩
        · rw [hXL i]
          ext b
          constructor
          · rintro ⟨⟨x, rfl⟩, hx⟩
            refine ⟨⟨x, ?_⟩, rfl⟩
            have hmem : x ∈ sweepStrands n := mem_sweepStrands x
            rw [hS i] at hmem
            rcases List.mem_append.1 hmem with hm | hm
            · exact hm
            · exfalso
              obtain ⟨y, hy⟩ : ∃ y, segPlace n (regionEmb (hle i) y) ≤ segPlace n x := by
                rcases List.mem_append.1 hm with hm | hm
                · obtain ⟨y, -, rfl⟩ := List.mem_map.1 hm
                  exact ⟨y, le_rfl⟩
                · have hp := pairwise_sweepStrands (n := n)
                  rw [hS i] at hp
                  refine ⟨.inl (.inr (0, false)), le_of_lt ?_⟩
                  exact (List.pairwise_append.1 (List.pairwise_append.1 hp).2.1).2.2 _
                    (List.mem_map_of_mem (mem_regionOrder _)) x hm
              have h₁ := ((hin i (regionEmb (hle i) y)).1.2 ⟨y, rfl⟩).1
              rcases hy.lt_or_eq with hy | hy
              · exact lt_irrefl _ (h₁.trans ((fanPlace_lt hy).trans hx))
              · by_cases he : regionEmb (hle i) y = x
                · exact lt_irrefl _ (h₁.trans (he ▸ hx))
                · have := segPlace_apart he
                  rw [hy, sub_self, abs_zero] at this
                  linarith
          · rintro ⟨⟨x, hx⟩, rfl⟩
            refine ⟨⟨x, rfl⟩, ?_⟩
            have hp := pairwise_sweepStrands (n := n)
            rw [hS i] at hp
            have hlt := (List.pairwise_append.1 hp).2.2 x hx
              (regionEmb (hle i) (.inl (.inr (0, false))))
              (List.mem_append_left _ (List.mem_map_of_mem (mem_regionOrder _)))
            rcases lt_trichotomy (fanPlace n x) (lo i) with h' | h' | h'
            · exact h'
            · exact absurd h' (hin i x).2.1
            · exfalso
              have h₂ := ((hin i (regionEmb (hle i) (.inl (.inr (0, false))))).1.2 ⟨_, rfl⟩).2
              obtain ⟨y, hy⟩ := (hin i x).1.1 ⟨h', (fanPlace_lt hlt).trans h₂⟩
              have hnd := nodup_sweepStrands (n := n)
              rw [hS i] at hnd
              exact (List.nodup_append.1 hnd).2.2 x hx x (List.mem_append_left _
                (hy ▸ List.mem_map_of_mem (mem_regionOrder y))) rfl
        · have hp := pairwise_sweepStrands (n := n)
          rw [hS i] at hp
          exact (List.pairwise_append.1 hp).1.imp fanPlace_lt
      simp [hLword]
    have key : HEq (blocksOp signedObj XF.colWord (fun i => (XL i).colWord)
          (fun i => (fanBoundary pt (regionEmb (hle i))).colWord) (fun i => (XR i).colWord) hblocks
          fun i => (fanBoundary pt (regionEmb (hle i))).evalObjIso.inv ≫
            (Dw i).presentedVal hθ (hwc i) (hwc i) ≫
            (fanBoundary pt (regionEmb (hle i))).evalObjIso.hom)
        (blocksOp sweepObj (sweepWord X sl) pre
          (fun i => regionWord X (slw i)) post hWd fun i => regionValue hθ X (slw i) (D₀ i)) := by
      refine blocksOp_heq hs hpre hmid fun i => ?_
      rw [← hval i (hmid i)]
      have k : ∀ {Z A A' : C} (j : Z ≅ A) (p : A = A') (f : Z ⟶ Z),
          HEq (j.inv ≫ f ≫ j.hom) ((j ≪≫ eqToIso p).inv ≫ f ≫ (j ≪≫ eqToIso p).hom) := by
        intro Z A A' j p f
        subst p
        simp
      exact k _ (listObj_eq_of_map_eq (hmid i)) _
    rw [hv₂ hw hs]
    congr 1
    have k' : ∀ {Z A A' : C} (j : Z ≅ A) (p : A = A') (f : Z ⟶ Z) (u : A ⟶ A) (u' : A' ⟶ A'),
        j.inv ≫ f ≫ j.hom = u → HEq u u' →
        (j ≪≫ eqToIso p).inv ≫ f ≫ (j ≪≫ eqToIso p).hom = u' := by
      intro Z A A' j p f u u' h hh
      subst p
      obtain rfl := eq_of_heq hh
      simpa using h
    exact k' _ (listObj_eq_of_map_eq hs) _ _ _ hv₁ key

end FieldTheoryResults.Orbifold

end
