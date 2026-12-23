/-
Two diagrams that lie on the two sides of a plane, taken together.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Book.Cut.SideBySide
import Canon.Lemmas.FieldTheoryResults.Orbifold.Book.RegionValue.Turned

/-!
# Juxtaposition in place

Two diagrams of the cube, one in the half-space `y < c`, the other in `y > c`, make one diagram
between the unions of their boundaries.  Its value is the tensor product of their values.

## Main results

* `FieldTheoryResults.Orbifold.exists_unsqueezed`: a diagram in a strip widened to the cube, with the same
  value.
* `FieldTheoryResults.Orbifold.exists_juxtaposed`: the union of two sides and its value.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB RibbonGraphB.Diagram
open scoped ContDiff Topology

universe v u

noncomputable section

namespace FieldTheoryResults.Orbifold

variable {V : Type u} [Category.{v} V] [Preadditive V] [MonoidalCategory V]
  [MonoidalPreadditive V] [BraidedCategory V] [RightRigidCategory V] {θ : 𝟭 V ≅ 𝟭 V}
  (hθ : TensorCat.IsRibbon θ)

omit [Preadditive V] [MonoidalPreadditive V] [BraidedCategory V] [MonoidalCategory V]
  [RightRigidCategory V] [Category.{v} V] in
/-- A centred boundary in a strip is a centred boundary of the square moved into the strip, read
in the same order. -/
theorem exists_unsqueezedBoundary {A : Boundary V} (hA : A.IsCentred) {b h : ℝ} (hh : 0 < h)
    (hstrip : ∀ a ∈ A.pts, a.1.2 ∈ Ioo b (b + h)) :
    ∃ A' : Boundary V, A'.IsCentred ∧
      A'.pts = Boundary.movePt (Block.rect 0 1 (-(b / h)) (1 / h)) '' A.pts ∧
      A.pts = Boundary.movePt (Block.rect 0 1 b h) '' A'.pts ∧
      A'.pointList = A.pointList.map (Boundary.movePt (Block.rect 0 1 (-(b / h)) (1 / h))) := by
  set m := Block.rect 0 1 (-(b / h)) (1 / h) with hm
  have happ : ∀ p : ℝ × ℝ, m.app p = (p.1, (p.2 - b) / h) := fun p => by
    rw [hm, Block.app_rect, zero_add, one_mul]
    congr 1
    ring
  have hdet : 0 < m.det := by simp [hm, Block.det, Block.rect, hh]
  let A' : Boundary V :=
    { pts := Boundary.movePt m '' A.pts
      finite := A.finite.image _
      mem_openSquare := by
        rintro _ ⟨a, ha, rfl⟩
        show m.app a.1 ∈ openSquare
        rw [happ]
        obtain ⟨h1, -⟩ := A.mem_openSquare a ha
        obtain ⟨h2, h3⟩ := hstrip a ha
        exact ⟨h1, div_pos (by linarith) hh, (div_lt_one hh).2 (by linarith)⟩
      framing_ne_zero := by
        rintro _ ⟨a, ha, rfl⟩
        show m.lin a.2.1 ≠ 0
        rw [(hA a ha).2, hm, Block.lin_rect]
        simp
      position_injective := by
        rintro _ ⟨a, ha, rfl⟩ _ ⟨a', ha', rfl⟩ e
        rw [A.position_injective a ha a' ha' (Block.app_injective hdet.ne' e)] }
  refine ⟨A', ?_, rfl, ?_, ?_⟩
  · rintro _ ⟨a, ha, rfl⟩
    refine ⟨?_, ?_⟩
    · show (m.app a.1).1 = _
      rw [happ]
      exact (hA a ha).1
    · show m.lin a.2.1 = _
      rw [(hA a ha).2, hm, Block.lin_rect]
      simp
  · rw [show A'.pts = Boundary.movePt m '' A.pts from rfl, image_image]
    refine (image_id' A.pts).symm.trans (image_congr fun a _ => ?_)
    show a = _
    refine Prod.ext ?_ (Prod.ext ?_ rfl)
    · simp only [Boundary.movePt, happ, Block.app_rect, zero_add, one_mul, add_sub_cancel,
        mul_div_cancel₀ _ hh.ne']
    · simp only [Boundary.movePt, hm, Block.lin_rect, one_mul, ← mul_assoc,
        mul_one_div_cancel hh.ne']
  · refine (Boundary.eq_pointList A' ?_ fun a => ?_).symm
    · rw [List.pairwise_map]
      refine A.pairwise_pointList.imp ?_
      intro a a' haa
      simp only [Boundary.Before, Boundary.movePt, happ] at haa ⊢
      rcases haa with h' | ⟨h', h''⟩
      · exact Or.inl (by gcongr)
      · exact Or.inr ⟨by rw [h'], h''⟩
    · simp only [List.mem_map, Boundary.mem_pointList]
      rfl

include hθ in
/-- **A diagram in a strip** is a diagram of the cube moved into the strip, with the same value. -/
theorem exists_unsqueezed {A B : Boundary V} (hA : A.IsCentred) (hB : B.IsCentred)
    (D : Diagram A B) {b h : ℝ} (hb : 0 ≤ b) (hh : 0 < h) (hbh : b + h ≤ 1)
    (hstrip : ∀ p ∈ D.support, p.2.1 ∈ Ioo b (b + h)) :
    ∃ (A' B' : Boundary V) (hA' : A'.IsCentred) (hB' : B'.IsCentred) (F : Diagram A' B')
      (eA : A.pointList.map Boundary.ptObj = A'.pointList.map Boundary.ptObj)
      (eB : B.pointList.map Boundary.ptObj = B'.pointList.map Boundary.ptObj),
      A.pts = Boundary.movePt (Block.rect 0 1 b h) '' A'.pts ∧
      B.pts = Boundary.movePt (Block.rect 0 1 b h) '' B'.pts ∧
      D.figure = F.figure.map (Block.tube fun _ => Block.rect 0 1 b h) ∧
      D.presentedVal hθ hA hB ≫ eqToHom (congrArg tensorList eB) =
        eqToHom (congrArg tensorList eA) ≫ F.presentedVal hθ hA' hB' := by
  have hpt : ∀ top : Bool, ∀ a ∈ (if top then B else A).pts, a.1.2 ∈ Ioo b (b + h) :=
      fun top a ha => by
    obtain ⟨r, -, e⟩ := D.boundary_covered top a ha
    have := hstrip _ (D.strand_mem_support r.1 (level_mem_Icc r.2))
    rw [e] at this
    exact this
  obtain ⟨A', hA', hA'p, hAp, hlA⟩ := exists_unsqueezedBoundary hA hh fun a ha => hpt false a ha
  obtain ⟨B', hB', hB'p, hBp, hlB⟩ := exists_unsqueezedBoundary hB hh fun a ha => hpt true a ha
  set m := Block.rect 0 1 (-(b / h)) (1 / h) with hm
  have happ : ∀ p : ℝ × ℝ, m.app p = (p.1, (p.2 - b) / h) := fun p => by
    rw [hm, Block.app_rect, zero_add, one_mul]
    congr 1
    ring
  have htube : ∀ p : ℝ × ℝ × ℝ, Block.tube (fun _ => m) p = (p.1, (p.2.1 - b) / h, p.2.2) :=
    fun p => by simp only [Block.tube, happ]
  have hlin : ∀ d : ℝ × ℝ × ℝ, m.linTube d = (d.1, 1 / h * d.2.1, d.2.2) := fun d => by
    simp only [Block.linTube_apply, hm, Block.lin_rect, one_mul]
  have hends : ∀ top : Bool, ∀ a ∈ (if top then B else A).pts,
      Boundary.movePt m a ∈ (if top then B' else A').pts ∧
        TurnsEnd (Block.tube fun _ => m) top top a (Boundary.movePt m a) := fun top a ha => by
    refine ⟨?_, rfl, ?_, ?_, Filter.Eventually.of_forall fun z => ⟨?_, ?_, ?_⟩⟩
    · cases top
      · exact hA'p.symm.subset (mem_image_of_mem _ ha)
      · exact hB'p.symm.subset (mem_image_of_mem _ ha)
    · show a.2.2.2 = _
      cases top <;> cases a.2.2.2 <;> rfl
    · show Block.tube (fun _ => m) (a.1.1, a.1.2, level top) = _
      rfl
    · rfl
    · rfl
    · rw [Block.fderiv_tube_const]
      rfl
  obtain ⟨F, hF⟩ := exists_diagram_turned (A' := A') (B' := B') D
    (Θ := Block.tube fun _ => m) (Block.contDiff_tube_const m)
    (fun p _ q _ e => by
      simp only [htube, Prod.mk.injEq] at e
      refine Prod.ext e.1 (Prod.ext ?_ e.2.2)
      have := e.2.1
      field_simp at this
      linarith)
    (fun q hq hc => by
      rw [htube]
      obtain ⟨h1, h2⟩ := hstrip q hq
      exact ⟨⟨hc.1.1, div_pos (by linarith) hh, (div_lt_one hh).2 (by linarith)⟩, hc.2⟩)
    (fun p _ => by
      simp only [Block.fderiv_tube_const, hlin, det3]
      simp [hh])
    (fun c q hq => by
      rw [Block.fderiv_tube_const_comp m ((D.plaque_contDiff c).differentiable (by simp) q)]
      exact D.plaque_upward c q hq)
    (fun top a ha => ⟨top, _, (hends top a ha).1, (hends top a ha).2⟩)
    (fun top a' ha' => by
      have : a' ∈ Boundary.movePt m '' (if top then B else A).pts := by
        cases top
        · exact hA'p.subset ha'
        · exact hB'p.subset ha'
      obtain ⟨a, ha, rfl⟩ := this
      exact ⟨top, a, ha, rfl⟩)
  have hmm : ∀ p : ℝ × ℝ × ℝ,
      Block.tube (fun _ => Block.rect 0 1 b h) (Block.tube (fun _ => m) p) = p := fun p => by
    rw [htube]
    simp only [Block.tube, Block.app_rect, zero_add, one_mul, mul_div_cancel₀ _ hh.ne',
      add_sub_cancel]
  have hfig : D.figure = F.figure.map (Block.tube fun _ => Block.rect 0 1 b h) := by
    rw [hF, Figure.map_map ((Block.contDiff_tube_const m).differentiable (by simp))
      ((Block.contDiff_tube_const _).differentiable (by simp))]
    rw [show Block.tube (fun _ => Block.rect 0 1 b h) ∘ Block.tube (fun _ => m) = id from
      funext hmm, Figure.map_id]
  have hwl : ∀ (S S' : Boundary V), S'.pointList = S.pointList.map (Boundary.movePt m) →
      S.pointList.map Boundary.ptObj = S'.pointList.map Boundary.ptObj := fun S S' e => by
    rw [e, List.map_map]
    rfl
  refine ⟨A', B', hA', hB', F, hwl A A' hlA, hwl B B' hlB, hAp, hBp, hfig, ?_⟩
  have hc₀ : Block.IsStrip fun _ : Fin 1 => Block.rect 0 1 b h :=
    ⟨fun _ => Block.isRect_rect one_pos hh le_rfl (by norm_num) hb hbh,
      fun i j hij => absurd (Subsingleton.elim i j ▸ hij) (lt_irrefl _)⟩
  have hc₁ : Block.IsStrip fun _ : Fin 1 => Block.rect 0 1 0 1 :=
    ⟨fun _ => Block.isRect_rect one_pos one_pos le_rfl (by norm_num) le_rfl (by norm_num),
      fun i j hij => absurd (Subsingleton.elim i j ▸ hij) (lt_irrefl _)⟩
  have hsl0 : ∀ n n' : Block, Block.slide n n' 0 = n := fun _ _ =>
    Block.slide_of_le (by norm_num)
  have hsl1 : ∀ n n' : Block, Block.slide n n' 1 = n' := fun _ _ =>
    Block.slide_of_ge (by norm_num)
  have hone : ∀ a : (ℝ × ℝ) × (ℝ × ℝ) × V × Bool,
      Boundary.movePt (Block.rect 0 1 0 1) a = a := fun a => by
    simp only [Boundary.movePt, Block.app_rect, Block.lin_rect, zero_add, one_mul]
  refine presentedVal_comp_eqToHom_of_tubes hθ (fun _ : Fin 1 => F)
    (Block.isPath_slide_of_isStrip hc₀ hc₁)
    (fun t _ p => Block.app_fst_slide (fun q => by simp [Block.app_rect])
      (fun q => by simp [Block.app_rect]) t p)
    (fun _ => hA') (fun _ => hB') hA hA' hB hB' (T := D) (T' := F)
    (by simp only [hsl0, iUnion_const]; exact hAp)
    (by simp only [hsl1, iUnion_const, hone, image_id'])
    (by simp only [hsl0, iUnion_const]; exact hBp)
    (by simp only [hsl1, iUnion_const, hone, image_id'])
    (by simp only [hsl0, iSup_const]; exact hfig)
    (by
      simp only [hsl1, iSup_const]
      rw [show Block.tube (fun _ => Block.rect 0 1 0 1) = id from
        funext fun p => by simp [Block.tube, Block.app_rect], Figure.map_id])
    (hwl A A' hlA) (hwl B B' hlB)

omit [Preadditive V] [MonoidalPreadditive V] [BraidedCategory V] [RightRigidCategory V] in
/-- Casts of the factors of a product of two lists go to casts of the product. -/
theorem eqToHom_tensor_tensorListAppend {l₁ l₂ m₁ m₂ n₁ n₂ o₁ o₂ L M : List V} (e₁ : l₁ = m₁)
    (e₂ : l₂ = m₂) (d₁ : n₁ = o₁) (d₂ : n₂ = o₂) (eL : L = l₁ ++ l₂) (eM : M = n₁ ++ n₂)
    (eL' : L = m₁ ++ m₂) (eM' : M = o₁ ++ o₂)
    (f : tensorList m₁ ⟶ tensorList o₁) (g : tensorList m₂ ⟶ tensorList o₂) :
    eqToHom (congrArg tensorList eL') ≫ (tensorListAppend m₁ m₂).inv ≫ (f ⊗ₘ g) ≫
        (tensorListAppend o₁ o₂).hom ≫ eqToHom (congrArg tensorList eM').symm =
      eqToHom (congrArg tensorList eL) ≫ (tensorListAppend l₁ l₂).inv ≫
        ((eqToHom (congrArg tensorList e₁) ≫ f ≫ eqToHom (congrArg tensorList d₁).symm) ⊗ₘ
          (eqToHom (congrArg tensorList e₂) ≫ g ≫ eqToHom (congrArg tensorList d₂).symm)) ≫
        (tensorListAppend n₁ n₂).hom ≫ eqToHom (congrArg tensorList eM).symm := by
  subst e₁ e₂ d₁ d₂
  simp

include hθ in
/-- **Two sides of a plane.**  A diagram in `y < c` and a diagram in `y > c` make one diagram
between the unions of their boundaries, with the tensor product of their values as value. -/
theorem exists_juxtaposed {A B A' B' X Y : Boundary V} (hA : A.IsCentred) (hB : B.IsCentred)
    (hA' : A'.IsCentred) (hB' : B'.IsCentred) (hX : X.IsCentred) (hY : Y.IsCentred)
    (hXp : X.pts = A.pts ∪ A'.pts) (hYp : Y.pts = B.pts ∪ B'.pts) {c : ℝ} (hc0 : 0 < c)
    (hc1 : c < 1) (D : Diagram A B) (D' : Diagram A' B') (hD : ∀ p ∈ D.support, p.2.1 < c)
    (hD' : ∀ p ∈ D'.support, c < p.2.1) :
    ∃ (H : Diagram X Y)
      (hwX : X.pointList.map Boundary.ptObj =
        A.pointList.map Boundary.ptObj ++ A'.pointList.map Boundary.ptObj)
      (hwY : Y.pointList.map Boundary.ptObj =
        B.pointList.map Boundary.ptObj ++ B'.pointList.map Boundary.ptObj),
      H.figure = D.figure ⊔ D'.figure ∧
      H.presentedVal hθ hX hY = eqToHom (congrArg tensorList hwX) ≫
        (tensorListAppend _ _).inv ≫ (D.presentedVal hθ hA hB ⊗ₘ D'.presentedVal hθ hA' hB') ≫
          (tensorListAppend _ _).hom ≫ eqToHom (congrArg tensorList hwY).symm := by
  have hd : Disjoint D.support D'.support :=
    disjoint_left.2 fun p hp hp' => lt_asymm (hD p hp) (hD' p hp')
  obtain ⟨A₀, B₀, hA₀, hB₀, F, eA, eB, hAp, hBp, hF, hv⟩ := exists_unsqueezed hθ hA hB D
    (b := 0) (h := c) le_rfl hc0 (by linarith) fun p hp =>
      ⟨(D.mem_openSquare_and_mem_Icc_of_mem_support hp).1.2.1, by linarith [hD p hp]⟩
  obtain ⟨A₁, B₁, hA₁, hB₁, G, eA', eB', hA'p, hB'p, hG, hv'⟩ := exists_unsqueezed hθ hA' hB' D'
    (b := c) (h := 1 - c) hc0.le (by linarith) (by linarith) fun p hp =>
      ⟨hD' p hp, by linarith [(D'.mem_openSquare_and_mem_Icc_of_mem_support hp).1.2.2]⟩
  have hpt : ∀ {S T : Boundary V} (E : Diagram S T) (top : Bool), ∀ a ∈ (if top then T else S).pts,
      ∃ p ∈ E.support, p.2.1 = a.1.2 := fun E top a ha => by
    obtain ⟨r, -, e⟩ := E.boundary_covered top a ha
    exact ⟨_, E.strand_mem_support r.1 (level_mem_Icc r.2), by rw [e]⟩
  have hlist : ∀ (top : Bool) (Z : Boundary V),
      Z.pts = (if top then B else A).pts ∪ (if top then B' else A').pts →
      Z.pointList.map Boundary.ptObj = (if top then B else A).pointList.map Boundary.ptObj ++
        (if top then B' else A').pointList.map Boundary.ptObj := fun top Z hZ => by
    rw [← List.map_append]
    refine congrArg (List.map Boundary.ptObj) (Boundary.pointList_eq_append (c := c) hZ ?_ ?_)
    · intro a ha
      obtain ⟨p, hp, e⟩ := hpt D top a ha
      exact e ▸ hD p hp
    · intro a ha
      obtain ⟨p, hp, e⟩ := hpt D' top a ha
      exact e ▸ hD' p hp
  have hwX := hlist false X hXp
  have hwY := hlist true Y hYp
  have hwX' : X.pointList.map Boundary.ptObj = (A₀.tensor A₁).pointList.map Boundary.ptObj := by
    rw [hwX, Boundary.map_ptObj_pointList_tensor, ← eA, ← eA']
    rfl
  have hwY' : Y.pointList.map Boundary.ptObj = (B₀.tensor B₁).pointList.map Boundary.ptObj := by
    rw [hwY, Boundary.map_ptObj_pointList_tensor, ← eB, ← eB']
    rfl
  refine ⟨D.union D' hd hXp hYp, hwX, hwY, figure_union .., ?_⟩
  rw [presentedVal_sideBySide hθ hA₀ hB₀ hA₁ hB₁ hX hY hc0 hc1 F G (H := D.union D' hd hXp hYp)
    (by rw [hXp, hAp, hA'p]) (by rw [hYp, hBp, hB'p]) (by rw [figure_union, hF, hG]) hwX' hwY']
  rw [comp_eqToHom_iff] at hv hv'
  rw [hv, hv']
  simp only [Category.assoc]
  have h := eqToHom_tensor_tensorListAppend eA eA' eB eB' hwX hwY
    (hwX'.trans (Boundary.map_ptObj_pointList_tensor A₀ A₁))
    (hwY'.trans (Boundary.map_ptObj_pointList_tensor B₀ B₁))
    (F.presentedVal hθ hA₀ hB₀) (G.presentedVal hθ hA₁ hB₁)
  refine Eq.trans ?_ h
  simp [Boundary.evalObjTensor]

end FieldTheoryResults.Orbifold

end
