/-
Blocks of a boundary side by side.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.RegionValue.SidesJoined

/-!
# Blocks side by side

Diagrams in disjoint strips, each on the points of a centred boundary in its strip, make with the
lines over the other points one diagram on the boundary.  Its value on the product of the word of
the boundary is the composite of the values on the blocks of the word.

## Main definitions

* `FieldTheoryResults.Orbifold.blockOp`: a morphism on a block of a word.
* `FieldTheoryResults.Orbifold.blocksOp`: morphisms on blocks, one after the other.

## Main results

* `FieldTheoryResults.Orbifold.colWord_eq_blocks`: the word of a boundary split at a strip.
* `FieldTheoryResults.Orbifold.exists_blocksJoined`: the value.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB RibbonGraphB.Diagram Autonomous
open TangleB.RibbonCat (signedObj)

universe w v u

noncomputable section

namespace FieldTheoryResults.Orbifold

section Words

variable {L : Type w} {D : Type u} [Category.{v} D] [MonoidalCategory D] (o : L → D)

/-- **A morphism on a block of a word**, beside the other letters. -/
def blockOp (pre : List L) {a b : List L} (f : listObj o a ⟶ listObj o b) (post : List L) :
    listObj o (pre ++ (a ++ post)) ⟶ listObj o (pre ++ (b ++ post)) :=
  listWhiskerLeft o pre ((appIso o a post).hom ≫ f ▷ listObj o post ≫ (appIso o b post).inv)

/-- **Morphisms on blocks of a word**, one after the other. -/
def blocksOp (W : List L) : ∀ {r : ℕ} (pre mid post : Fin r → List L)
    (_ : ∀ i, W = pre i ++ (mid i ++ post i)),
    (∀ i, listObj o (mid i) ⟶ listObj o (mid i)) → (listObj o W ⟶ listObj o W)
  | 0, _, _, _, _, _ => 𝟙 (listObj o W)
  | _ + 1, pre, mid, post, h, f =>
    (castIso o (h 0)).hom ≫ blockOp o (pre 0) (f 0) (post 0) ≫ (castIso o (h 0).symm).hom ≫
      blocksOp W (fun i => pre i.succ) (fun i => mid i.succ) (fun i => post i.succ)
        (fun i => h i.succ) fun i => f i.succ

/-- Letters on the left of all blocks. -/
theorem blocksOp_append (P : List L) : ∀ {r : ℕ} {W W' : List L} (hW : W = P ++ W')
    (pre pre' mid post : Fin r → List L) (_ : ∀ i, pre i = P ++ pre' i)
    (h : ∀ i, W = pre i ++ (mid i ++ post i)) (h' : ∀ i, W' = pre' i ++ (mid i ++ post i))
    (f : ∀ i, listObj o (mid i) ⟶ listObj o (mid i)),
    blocksOp o W pre mid post h f = (castIso o hW).hom ≫
      listWhiskerLeft o P (blocksOp o W' pre' mid post h' f) ≫ (castIso o hW.symm).hom
  | 0, W, W', hW, _, _, _, _, _, _, _, _ => by
    subst hW
    simp [blocksOp]
  | r + 1, W, W', hW, pre, pre', mid, post, hp, h, h', f => by
    have key : ∀ {p : List L} (hp : p = P ++ pre' 0) (h₀ : W = p ++ (mid 0 ++ post 0))
        (X : listObj o W' ⟶ listObj o W'),
        (castIso o h₀).hom ≫ blockOp o p (f 0) (post 0) ≫ (castIso o h₀.symm).hom ≫
            ((castIso o hW).hom ≫ listWhiskerLeft o P X ≫ (castIso o hW.symm).hom) =
          (castIso o hW).hom ≫ listWhiskerLeft o P ((castIso o (h' 0)).hom ≫
            blockOp o (pre' 0) (f 0) (post 0) ≫ (castIso o (h' 0).symm).hom ≫ X) ≫
            (castIso o hW.symm).hom := by
      intro p hp h₀ X
      subst hp hW
      simp only [blockOp, listWhiskerLeft_append, listWhiskerLeft_comp, listWhiskerLeft_castIso,
        castIso_refl, Iso.refl_hom, Category.id_comp, Category.comp_id, Category.assoc,
        castIso_hom_trans_assoc]
    change _ ≫ _ ≫ _ ≫ blocksOp o W _ _ _ _ _ = _
    rw [blocksOp_append P hW (fun i => pre i.succ) (fun i => pre' i.succ) (fun i => mid i.succ)
      (fun i => post i.succ) (fun i => hp i.succ) (fun i => h i.succ) (fun i => h' i.succ)
      fun i => f i.succ]
    exact key (hp 0) (h 0) _

end Words

variable {V : Type u}

/-- The word of a boundary split at a strip free of points on its sides. -/
theorem colWord_eq_blocks {X XL Xw XR : Boundary V} {lo hi : ℝ} (hlh : lo < hi)
    (hside : ∀ a ∈ X.pts, a.1.2 ≠ lo ∧ a.1.2 ≠ hi) (hL : XL.pts = X.pts ∩ {a | a.1.2 < lo})
    (hw : Xw.pts = X.pts ∩ {a | a.1.2 ∈ Ioo lo hi}) (hR : XR.pts = X.pts ∩ {a | hi < a.1.2}) :
    X.colWord = XL.colWord ++ (Xw.colWord ++ XR.colWord) := by
  obtain ⟨Z, hZ, -⟩ := exists_subBoundary X {a | lo < a.1.2}
  rw [Boundary.colWord_eq_append (A₁ := XL) (A₂ := Z) (c := lo) ?_ (fun a ha => ?_) fun a ha => ?_,
    Boundary.colWord_eq_append (A := Z) (A₁ := Xw) (A₂ := XR) (c := hi) ?_ (fun a ha => ?_)
      fun a ha => ?_]
  · rw [hZ, hw, hR]
    ext a
    constructor
    · rintro ⟨ha, h⟩
      exact (lt_or_gt_of_ne (hside a ha).2).imp (fun h' => ⟨ha, h, h'⟩) (⟨ha, ·⟩)
    · rintro (⟨ha, h, -⟩ | ⟨ha, h⟩)
      exacts [⟨ha, h⟩, ⟨ha, hlh.trans h⟩]
  · rw [hw] at ha
    exact ha.2.2
  · rw [hR] at ha
    exact ha.2
  · rw [hL, hZ, ← inter_union_distrib_left]
    exact (inter_eq_left.2 fun a ha => lt_or_gt_of_ne (hside a ha).1).symm
  · rw [hL] at ha
    exact ha.2
  · rw [hZ] at ha
    exact ha.2

variable [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]

/-- A point of a diagram drawn by two figures is in one of them. -/
theorem mem_support_of_figure_eq_sup {A B : Boundary V} {D : Diagram A B} {T T' : Figure V}
    (h : D.figure = T ⊔ T') {p : ℝ × ℝ × ℝ} (hp : p ∈ D.support) :
    ((∃ z ∈ T.1, z.1 = p) ∨ ∃ w ∈ T.2, ∃ q, w.1 q = p) ∨
      ((∃ z ∈ T'.1, z.1 = p) ∨ ∃ w ∈ T'.2, ∃ q, w.1 q = p) := by
  rw [D.mem_support_iff_figure, h] at hp
  rcases hp with ⟨z, hz | hz, e⟩ | ⟨w, hw | hw, q, e⟩
  exacts [Or.inl (Or.inl ⟨z, hz, e⟩), Or.inr (Or.inl ⟨z, hz, e⟩),
    Or.inl (Or.inr ⟨w, hw, q, e⟩), Or.inr (Or.inr ⟨w, hw, q, e⟩)]

variable [Preadditive V] [MonoidalPreadditive V] [BraidedCategory V] {θ : 𝟭 V ≅ 𝟭 V}
  (hθ : TensorCat.IsRibbon θ)

include hθ in
/-- **Two sides of a plane on words**: the value on the product of the word is the tensor product
of the values. -/
theorem exists_juxtaposedWord {A B A' B' X Y : Boundary V} (hA : A.IsCentred) (hB : B.IsCentred)
    (hA' : A'.IsCentred) (hB' : B'.IsCentred) (hX : X.IsCentred) (hY : Y.IsCentred)
    (hXp : X.pts = A.pts ∪ A'.pts) (hYp : Y.pts = B.pts ∪ B'.pts) {c : ℝ} (hc0 : 0 < c)
    (hc1 : c < 1) (D : Diagram A B) (D' : Diagram A' B') (hD : ∀ p ∈ D.support, p.2.1 < c)
    (hD' : ∀ p ∈ D'.support, c < p.2.1) (hwX : X.colWord = A.colWord ++ A'.colWord)
    (hwY : Y.colWord = B.colWord ++ B'.colWord) :
    ∃ H : Diagram X Y, H.figure = D.figure ⊔ D'.figure ∧
      X.evalObjIso.inv ≫ H.presentedVal hθ hX hY ≫ Y.evalObjIso.hom =
        (castIso signedObj hwX).hom ≫ (appIso signedObj A.colWord A'.colWord).hom ≫
          ((A.evalObjIso.inv ≫ D.presentedVal hθ hA hB ≫ B.evalObjIso.hom) ⊗ₘ
            (A'.evalObjIso.inv ≫ D'.presentedVal hθ hA' hB' ≫ B'.evalObjIso.hom)) ≫
          (appIso signedObj B.colWord B'.colWord).inv ≫ (castIso signedObj hwY.symm).hom := by
  obtain ⟨H, eX, eY, hH, hv⟩ :=
    exists_juxtaposed hθ hA hB hA' hB' hX hY hXp hYp hc0 hc1 D D' hD hD'
  refine ⟨H, hH, ?_⟩
  rw [hv]
  -- the lists as variables
  have key : ∀ {LA LA' MA MA' L M : List V} {l lA lA' m mA mA' : List (V × Bool)}
      (hA : LA = lA.map signedObj) (hA' : LA' = lA'.map signedObj)
      (hB : MA = mA.map signedObj) (hB' : MA' = mA'.map signedObj)
      (h : L = l.map signedObj) (h' : M = m.map signedObj) (e : l = lA ++ lA')
      (e' : m = mA ++ mA') (E : L = LA ++ LA') (E' : M = MA ++ MA')
      (f : tensorList LA ⟶ tensorList MA) (g : tensorList LA' ⟶ tensorList MA'),
      (eqToIso (congrArg tensorList h) ≪≫ tensorListIso signedObj l).inv ≫
          (eqToHom (congrArg tensorList E) ≫ (tensorListAppend LA LA').inv ≫ (f ⊗ₘ g) ≫
            (tensorListAppend MA MA').hom ≫ eqToHom (congrArg tensorList E').symm) ≫
          (eqToIso (congrArg tensorList h') ≪≫ tensorListIso signedObj m).hom =
        (castIso signedObj e).hom ≫ (appIso signedObj lA lA').hom ≫
          (((eqToIso (congrArg tensorList hA) ≪≫ tensorListIso signedObj lA).inv ≫ f ≫
              (eqToIso (congrArg tensorList hB) ≪≫ tensorListIso signedObj mA).hom) ⊗ₘ
            ((eqToIso (congrArg tensorList hA') ≪≫ tensorListIso signedObj lA').inv ≫ g ≫
              (eqToIso (congrArg tensorList hB') ≪≫ tensorListIso signedObj mA').hom)) ≫
          (appIso signedObj mA mA').inv ≫ (castIso signedObj e'.symm).hom := by
    intro LA LA' MA MA' L M l lA lA' m mA mA' hA hA' hB hB' h h' e e' E E' f g
    subst hA hA' hB hB' h h' e e'
    simp only [eqToIso_refl, Iso.refl_trans, castIso_refl, Iso.refl_hom, Category.id_comp,
      Category.comp_id]
    have k' : eqToHom (congrArg tensorList E').symm ≫ (tensorListIso signedObj (mA ++ mA')).hom =
        (tensorListAppend _ _).inv ≫
          ((tensorListIso signedObj mA).hom ⊗ₘ (tensorListIso signedObj mA').hom) ≫
            (appIso signedObj mA mA').inv := by
      rw [← tensorListIso_append signedObj mA mA']
      simp
    have k'' : (tensorListIso signedObj (lA ++ lA')).inv ≫ eqToHom (congrArg tensorList E) =
        (appIso signedObj lA lA').hom ≫
          ((tensorListIso signedObj lA).inv ⊗ₘ (tensorListIso signedObj lA').inv) ≫
            (tensorListAppend _ _).hom := by
      have k₃ : (tensorListIso signedObj (lA ++ lA')).hom = eqToHom (congrArg tensorList E) ≫
          (tensorListAppend _ _).inv ≫
            ((tensorListIso signedObj lA).hom ⊗ₘ (tensorListIso signedObj lA').hom) ≫
              (appIso signedObj lA lA').inv := by
        rw [← tensorListIso_append signedObj lA lA']
        simp
      rw [Iso.inv_comp_eq, k₃]
      simp
    simp only [Category.assoc]
    rw [k', reassoc_of% k'']
    simp [tensorHom_comp_tensorHom_assoc]
  exact key A.map_ptObj_pointList A'.map_ptObj_pointList B.map_ptObj_pointList
    B'.map_ptObj_pointList X.map_ptObj_pointList Y.map_ptObj_pointList hwX hwY eX eY _ _

include hθ in
/-- **Blocks side by side**: the lines over the points off the strips and the diagrams in the
strips make a diagram whose value on the word is that of the blocks. -/
theorem exists_blocksJoined : ∀ {r : ℕ} {X : Boundary V} (hX : X.IsCentred) {lo hi : Fin r → ℝ},
    (∀ i, 0 < lo i ∧ lo i < hi i ∧ hi i < 1) → (∀ i j, i < j → hi i ≤ lo j) →
    (∀ a ∈ X.pts, ∀ i, a.1.2 ≠ lo i ∧ a.1.2 ≠ hi i) →
    ∀ {XL Xw XR : Fin r → Boundary V} {X₀ : Boundary V},
    (∀ i, (XL i).pts = X.pts ∩ {a | a.1.2 < lo i}) →
    (∀ i, (Xw i).pts = X.pts ∩ {a | a.1.2 ∈ Ioo (lo i) (hi i)}) →
    (∀ i, (XR i).pts = X.pts ∩ {a | hi i < a.1.2}) →
    X₀.pts = X.pts ∩ {a | ∀ i, a.1.2 ∉ Ioo (lo i) (hi i)} →
    ∀ (hw : ∀ i, X.colWord = (XL i).colWord ++ ((Xw i).colWord ++ (XR i).colWord))
      (hwc : ∀ i, (Xw i).IsCentred) (Dw : ∀ i, Diagram (Xw i) (Xw i)),
    (∀ i, ∀ p ∈ (Dw i).support, p.2.1 ∈ Ioo (lo i) (hi i)) →
    ∃ D : Diagram X X, D.figure = (⨆ i, (Dw i).figure) ⊔ X₀.cylinder ∧
      X.evalObjIso.inv ≫ D.presentedVal hθ hX hX ≫ X.evalObjIso.hom =
        blocksOp signedObj X.colWord (fun i => (XL i).colWord) (fun i => (Xw i).colWord)
          (fun i => (XR i).colWord) hw fun i =>
            (Xw i).evalObjIso.inv ≫ (Dw i).presentedVal hθ (hwc i) (hwc i) ≫
              (Xw i).evalObjIso.hom
  | 0, X, hX, lo, hi, _, _, _, XL, Xw, XR, X₀, _, _, _, hX₀, _, _, Dw, _ => by
    refine ⟨X.cylinderDiagram, ?_, ?_⟩
    · rw [X.figure_cylinderDiagram, iSup_of_empty, bot_sup_eq]
      simp only [Boundary.cylinder, hX₀, IsEmpty.forall_iff, Set.ofPred_true, inter_univ]
    · rw [(isCentredEvaluation_presentedVal hθ).vertical hX X.isVertical_cylinderDiagram]
      simp [blocksOp]
  | r + 1, X, hX, lo, hi, hlh, hsep, hside, XL, Xw, XR, X₀, hL, hM, hR, hX₀, hw, hwc, Dw,
      hDw => by
    obtain ⟨hlo, hlh₀, hhi⟩ := hlh 0
    have hsub : ∀ {Y : Boundary V} {S : Set _}, Y.pts = X.pts ∩ S → Y.IsCentred :=
      fun e a ha => hX a (by rw [e] at ha; exact ha.1)
    have hZc : (XR 0).IsCentred := hsub (hR 0)
    have hsep₀ : ∀ i : Fin r, hi 0 ≤ lo i.succ := fun i => hsep 0 i.succ (Fin.succ_pos i)
    -- the blocks after the first
    choose XL' hL' hL'c using
      fun i : Fin r => exists_subBoundary (XR 0) {a | a.1.2 < lo i.succ}
    obtain ⟨R₀, hR₀, -⟩ := exists_subBoundary (XR 0)
      {a | ∀ i : Fin r, a.1.2 ∉ Ioo (lo i.succ) (hi i.succ)}
    have hMs : ∀ i : Fin r, (Xw i.succ).pts =
        (XR 0).pts ∩ {a | a.1.2 ∈ Ioo (lo i.succ) (hi i.succ)} := fun i => by
      rw [hM, hR]
      ext a
      exact ⟨fun h => ⟨⟨h.1, (hsep₀ i).trans_lt h.2.1⟩, h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩
    have hRs : ∀ i : Fin r, (XR i.succ).pts = (XR 0).pts ∩ {a | hi i.succ < a.1.2} := fun i => by
      rw [hR, hR]
      ext a
      exact ⟨fun h => ⟨⟨h.1, ((hsep₀ i).trans_lt (hlh i.succ).2.1).trans h.2⟩, h.2⟩,
        fun h => ⟨h.1.1, h.2⟩⟩
    have hsides : ∀ a ∈ (XR 0).pts, ∀ i : Fin r, a.1.2 ≠ lo i.succ ∧ a.1.2 ≠ hi i.succ :=
      fun a ha i => hside a (by rw [hR] at ha; exact ha.1) i.succ
    have hw' : ∀ i : Fin r, (XR 0).colWord =
        (XL' i).colWord ++ ((Xw i.succ).colWord ++ (XR i.succ).colWord) := fun i =>
      colWord_eq_blocks (hlh i.succ).2.1 (fun a ha => hsides a ha i) (hL' i) (hMs i) (hRs i)
    obtain ⟨D', hD', hv'⟩ := exists_blocksJoined hZc (fun i => hlh i.succ)
      (fun i j hij => hsep _ _ (Fin.succ_lt_succ_iff.2 hij)) hsides hL' hMs hRs hR₀ hw'
      (fun i => hwc i.succ) (fun i => Dw i.succ) fun i => hDw i.succ
    have hD's : ∀ p ∈ D'.support, hi 0 < p.2.1 := fun p hp => by
      rcases mem_support_of_figure_eq_sup hD' hp with
        (⟨z, hz, rfl⟩ | ⟨w, hw, q, rfl⟩) | (⟨z, hz, rfl⟩ | ⟨w, hw, q, rfl⟩)
      · rw [Prod.fst_iSup, iSup_eq_iUnion] at hz
        obtain ⟨i, hz⟩ := mem_iUnion.1 hz
        exact (hsep₀ i).trans_lt
          (hDw i.succ _ ((Dw i.succ).fst_mem_support_of_mem_figure hz)).1
      · rw [Prod.snd_iSup, iSup_eq_iUnion] at hw
        obtain ⟨i, hw⟩ := mem_iUnion.1 hw
        exact (hsep₀ i).trans_lt
          (hDw i.succ _ ((Dw i.succ).apply_mem_support_of_mem_figure hw q)).1
      · obtain ⟨a, ha, e⟩ := R₀.exists_eq_of_mem_cylinder hz
        rw [hR₀, hR] at ha
        rw [e]
        exact ha.1.2
      · exact absurd hw (notMem_empty w)
    -- the first block and the rest
    obtain ⟨Z, hZp, hZZ⟩ := exists_subBoundary X {a | lo 0 < a.1.2}
    have hZ₀ : Z.pts = (Xw 0).pts ∪ (XR 0).pts := by
      rw [hZp, hM, hR]
      ext a
      constructor
      · rintro ⟨ha, h⟩
        exact (lt_or_gt_of_ne (hside a ha 0).2).imp (fun h' => ⟨ha, h, h'⟩) (⟨ha, ·⟩)
      · rintro (⟨ha, h, -⟩ | ⟨ha, h⟩)
        exacts [⟨ha, h⟩, ⟨ha, hlh₀.trans h⟩]
    have hwZ : Z.colWord = (Xw 0).colWord ++ (XR 0).colWord :=
      Boundary.colWord_eq_append hZ₀ (c := hi 0)
        (fun a ha => by rw [hM] at ha; exact ha.2.2) fun a ha => by rw [hR] at ha; exact ha.2
    obtain ⟨H₁, hH₁, hv₁⟩ := exists_juxtaposedWord hθ (hwc 0) (hwc 0) hZc hZc
      (hZZ hX) (hZZ hX) hZ₀ hZ₀ (hlo.trans hlh₀) hhi
      (Dw 0) D' (fun p hp => (hDw 0 p hp).2) hD's hwZ hwZ
    have hXp : X.pts = (XL 0).pts ∪ Z.pts := by
      rw [hL, hZp, ← inter_union_distrib_left]
      exact (inter_eq_left.2 fun a ha => lt_or_gt_of_ne (hside a ha 0).1).symm
    obtain ⟨H, hH, hv⟩ := exists_juxtaposedWord hθ (hsub (hL 0)) (hsub (hL 0)) (hZZ hX)
      (hZZ hX) hX hX hXp hXp hlo
      (hlh₀.trans hhi) (XL 0).cylinderDiagram H₁
      (fun p hp => by
        rcases mem_support_of_figure_eq_sup (T := ⊥)
            ((XL 0).figure_cylinderDiagram.trans (bot_sup_eq _).symm) hp with
          (⟨z, hz, rfl⟩ | ⟨w, hw, q, rfl⟩) | (⟨z, hz, rfl⟩ | ⟨w, hw, q, rfl⟩)
        · exact absurd hz (notMem_empty z)
        · exact absurd hw (notMem_empty w)
        · obtain ⟨a, ha, e⟩ := (XL 0).exists_eq_of_mem_cylinder hz
          rw [hL] at ha
          rw [e]
          exact ha.2
        · exact absurd hw (notMem_empty w))
      (fun p hp => by
        rcases mem_support_of_figure_eq_sup hH₁ hp with h | h
        · exact (hDw 0 p ((Dw 0).mem_support_iff_figure.2 h)).1
        · exact hlh₀.trans (hD's p (D'.mem_support_iff_figure.2 h)))
      ((hw 0).trans (congrArg _ hwZ.symm)) ((hw 0).trans (congrArg _ hwZ.symm))
    refine ⟨H, ?_, ?_⟩
    · have hX₀' : X₀.pts = (XL 0).pts ∪ R₀.pts := by
        rw [hX₀, hR₀, hR, hL]
        ext a
        constructor
        · rintro ⟨ha, h⟩
          refine (lt_or_gt_of_ne (hside a ha 0).1).imp (⟨ha, ·⟩) fun h' => ?_
          exact ⟨⟨ha, lt_of_le_of_ne (not_lt.1 fun h'' => h 0 ⟨h', h''⟩)
            (hside a ha 0).2.symm⟩, fun i => h i.succ⟩
        · rintro (⟨ha, h⟩ | ⟨⟨ha, h⟩, hi'⟩)
          · refine ⟨ha, fun i h' => ?_⟩
            obtain rfl | ⟨i, rfl⟩ := i.eq_zero_or_eq_succ
            · exact lt_asymm h h'.1
            · exact lt_asymm h (((hlh₀.trans_le (hsep₀ i)).trans h'.1))
          · refine ⟨ha, fun i => ?_⟩
            obtain rfl | ⟨i, rfl⟩ := i.eq_zero_or_eq_succ
            · exact fun h' => lt_asymm h h'.2
            · exact hi' i
      rw [hH, hH₁, hD', (XL 0).figure_cylinderDiagram, cylinder_eq_sup hX₀']
      let F := fun i => (Dw i).figure
      have hF : (⨆ i, F i) = F 0 ⊔ ⨆ i : Fin r, F i.succ := by
        refine le_antisymm (iSup_le fun i => ?_)
          (sup_le (le_iSup F 0) (iSup_le fun i => le_iSup F i.succ))
        obtain rfl | ⟨i, rfl⟩ := i.eq_zero_or_eq_succ
        · exact le_sup_left
        · exact le_sup_of_le_right (le_iSup_of_le i le_rfl)
      change _ = (⨆ i, F i) ⊔ _
      rw [hF]
      simp only [F]
      ac_rfl
    · rw [hv, hv₁, hv', (isCentredEvaluation_presentedVal hθ).vertical (hsub (hL 0))
        (XL 0).isVertical_cylinderDiagram, Category.id_comp, Iso.inv_hom_id]
      have hP : ∀ i : Fin r, (XL i.succ).colWord =
          ((XL 0).colWord ++ (Xw 0).colWord) ++ (XL' i).colWord := fun i =>
        List.append_cancel_right (as := (XL i.succ).colWord) <| (hw i.succ).symm.trans <| by
          rw [hw 0, hw' i]
          simp only [List.append_assoc]
      change _ = _ ≫ _ ≫ _ ≫ blocksOp signedObj _ _ _ _ _ _
      rw [blocksOp_append signedObj ((XL 0).colWord ++ (Xw 0).colWord)
        (W' := (XR 0).colWord) ((hw 0).trans (List.append_assoc _ _ _).symm)
        (fun i => (XL i.succ).colWord) (fun i => (XL' i).colWord) (fun i => (Xw i.succ).colWord)
        (fun i => (XR i.succ).colWord) hP (fun i => hw i.succ) hw']
      have key : ∀ {P M R Z W : List (V × Bool)} (hZ : Z = M ++ R) (hW : W = P ++ Z)
          (f : listObj signedObj M ⟶ listObj signedObj M)
          (g : listObj signedObj R ⟶ listObj signedObj R),
          (castIso signedObj hW).hom ≫ (appIso signedObj P Z).hom ≫
              (𝟙 _ ⊗ₘ ((castIso signedObj hZ).hom ≫ (appIso signedObj M R).hom ≫ (f ⊗ₘ g) ≫
                (appIso signedObj M R).inv ≫ (castIso signedObj hZ.symm).hom)) ≫
              (appIso signedObj P Z).inv ≫ (castIso signedObj hW.symm).hom =
            (castIso signedObj (hW.trans (congrArg _ hZ))).hom ≫ blockOp signedObj P f R ≫
              (castIso signedObj (hW.trans (congrArg _ hZ)).symm).hom ≫
              (castIso signedObj ((hW.trans (congrArg _ hZ)).trans
                (List.append_assoc P M R).symm)).hom ≫
              listWhiskerLeft signedObj (P ++ M) g ≫
              (castIso signedObj ((hW.trans (congrArg _ hZ)).trans
                (List.append_assoc P M R).symm).symm).hom := by
        intro P M R Z W hZ hW f g
        subst hZ hW
        rw [id_tensorHom, ← reassoc_of% listWhiskerLeft_eq signedObj P,
          listWhiskerLeft_append, blockOp]
        simp only [castIso_refl, Iso.refl_hom, Category.id_comp, Category.comp_id,
          Category.assoc, castIso_hom_trans_assoc, castIso_hom_trans, ← listWhiskerLeft_comp]
        refine congrArg (listWhiskerLeft signedObj P) ?_
        rw [listWhiskerLeft_eq signedObj M g, MonoidalCategory.tensorHom_def]
        simp
      exact key hwZ _ _ _

end FieldTheoryResults.Orbifold

end
