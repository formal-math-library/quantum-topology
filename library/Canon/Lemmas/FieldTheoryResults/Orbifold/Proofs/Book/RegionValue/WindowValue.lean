/-
The value of a figure at consecutive slots of a row.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.Closed.SlotDiagram
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.RegionValue.SidesJoined
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.RegionValue.SlotWindow

/-!
# Figures at windows of a row

A row has points on the middle line at increasing places, directed downwards.  A diagram that
shows a figure beside consecutive points of a row, in the strip about them, gives one that shows
it beside the whole row; its value is the operator of the first on the window.

## Main definitions

* `FieldTheoryResults.Orbifold.IsRowAt`: the rows.
* `FieldTheoryResults.Orbifold.IsRowAt.iso`: their evaluations as products at the slots.

## Main results

* `FieldTheoryResults.Orbifold.isRowAt_slotBoundary`, `slotBoundaryIso_eq`: the slots at the seam.
* `FieldTheoryResults.Orbifold.exists_windowValue`: the value.
-/

open CategoryTheory Set Filter Topology RibbonGraphB RibbonGraphB.Diagram
open CategoryTheory.MonoidalCategory hiding tensorList
open LatticeConjectures.Skein.LabelledLanes
open DefectTQFT.SurgeryHQFT.OpenBook.Coordinates (seamPlace)

universe v u

noncomputable section

namespace FieldTheoryResults.Orbifold

variable {C : Type u}

/-- **A row**: points on the middle line at the places `p`, directed downwards. -/
def IsRowAt {n : ℕ} (p : Fin n → ℝ) (col : Fin n → C) (X : Boundary C) : Prop :=
  X.pts = range fun k => (((1 : ℝ) / 2, p k), ((1 : ℝ), (0 : ℝ)), col k, false)

variable {n : ℕ} {p : Fin n → ℝ} {col : Fin n → C} {X : Boundary C}

/-- A row is centred. -/
theorem IsRowAt.isCentred (h : IsRowAt p col X) : X.IsCentred := by
  intro a ha
  rw [h] at ha
  obtain ⟨k, rfl⟩ := ha
  exact ⟨rfl, rfl⟩

/-- The places of a row. -/
theorem IsRowAt.image_fst (h : IsRowAt p col X) :
    Prod.fst '' X.pts = range fun k => (((1 : ℝ) / 2, p k) : ℝ × ℝ) := by
  rw [h, ← range_comp]
  rfl

/-- Rows exist at all increasing places of the interval. -/
theorem exists_isRowAt (hp : StrictMono p) (hmem : ∀ k, p k ∈ Ioo (0 : ℝ) 1) (col : Fin n → C) :
    ∃ X : Boundary C, IsRowAt p col X :=
  ⟨{  pts := range fun k => (((1 : ℝ) / 2, p k), ((1 : ℝ), (0 : ℝ)), col k, false)
      finite := finite_range _
      mem_openSquare := by
        rintro _ ⟨k, rfl⟩
        exact ⟨⟨by norm_num, by norm_num⟩, hmem k⟩
      framing_ne_zero := by rintro _ ⟨k, rfl⟩; simp
      position_injective := by
        rintro _ ⟨j, rfl⟩ _ ⟨k, rfl⟩ h
        rw [hp.injective (congrArg Prod.snd h)] }, rfl⟩

/-- The slots at the seam are a row. -/
theorem isRowAt_slotBoundary (col : Fin n → C) :
    IsRowAt (fun k : Fin n => (pagePlace n (k.val : ℂ)).2) col (slotBoundary col) := by
  refine congrArg range (funext fun k => ?_)
  refine Prod.ext ?_ rfl
  rw [seamPlace_slot]
  exact Prod.ext (by simp [pagePlace]) rfl

variable [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The objects of a row in their order. -/
theorem IsRowAt.map_ptObj (h : IsRowAt p col X) (hp : StrictMono p) :
    X.pointList.map Boundary.ptObj = List.ofFn fun k => ((col k)ᘁ : C) := by
  rw [← Boundary.eq_pointList X
    (l := List.ofFn fun k => (((1 : ℝ) / 2, p k), ((1 : ℝ), (0 : ℝ)), col k, false))
    (List.pairwise_ofFn.2 fun i j hij => Or.inl (hp hij))
    fun a => by rw [show X.pts = _ from h]; simp [List.mem_ofFn], List.map_ofFn]
  rfl

/-- **The evaluation of a row** is the product at the slots. -/
def IsRowAt.iso (h : IsRowAt p col X) (hp : StrictMono p) :
    X.evalObj ≅ slotsObj fun k => ((col k)ᘁ : C) :=
  eqToIso (congrArg tensorList (h.map_ptObj hp)) ≪≫ slotsListIso _

/-- The rebracketing of a row of slots is that of the list. -/
theorem rowIso_slotRow {ι : Type*} (pt : ι → C × Bool) : ∀ {n : ℕ} (f : Fin n → ι)
    (e : RibbonDiagramB.endObjs (labelRow pt (slotRow f)) =
      List.ofFn fun s => RibbonDiagramB.signedObj (pt (f s))),
    (RibbonDiagramB.rowIso (labelRow pt (slotRow f))).hom ≫ eqToHom (labelObj_slotRow pt f) =
      eqToHom (congrArg tensorList e) ≫
        (slotsListIso fun s => RibbonDiagramB.signedObj (pt (f s))).hom
  | 0, f, e => by
    change 𝟙 _ ≫ 𝟙 _ = _
    have key : ∀ {L : List C} (e : [] = L) (h : L = []),
        eqToHom (congrArg tensorList e) ≫ eqToHom (congrArg tensorList h) = 𝟙 (tensorList []) := by
      intro L e h
      subst h
      simp
    exact ((Category.id_comp _).trans (key e List.ofFn_zero).symm)
  | n + 1, f, e => by
    have e' : RibbonDiagramB.endObjs (labelRow pt (slotRow fun s => f s.succ)) =
        List.ofFn fun s => RibbonDiagramB.signedObj (pt (f s.succ)) := by
      rw [endObjs_labelRow, labels_slotRow, List.map_ofFn]
      rfl
    have ih := rowIso_slotRow pt (fun s => f s.succ) e'
    have key : ∀ {x : C} {L L' M : List C} (e' : L = L') (e : x :: L = M) (hM : M = x :: L')
        {Y Z : C} (r : tensorList L ⟶ Y) (q : Y = Z) (l : tensorList L' ⟶ Z),
        r ≫ eqToHom q = eqToHom (congrArg tensorList e') ≫ l →
        ((RibbonDiagramB.tensorListAppend [x] L).hom ≫ (𝟙 x ⊗ₘ r)) ≫
            eqToHom (congrArg (x ⊗ ·) q) =
          eqToHom (congrArg tensorList e) ≫ eqToHom (congrArg tensorList hM) ≫
            (tensorListCons x L').hom ≫ x ◁ l := by
      intro x L L' M e' e hM Y Z r q l h
      subst e' e q
      simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at h ⊢
      subst h
      cases L <;> simp [RibbonDiagramB.tensorListAppend, tensorListCons] <;>
        exact congrArg _ (id_tensorHom x r)
    exact key e' e List.ofFn_succ _ _ _ ih

/-- **The evaluation of the slots at the seam** is that of their row. -/
theorem slotBoundaryIso_eq (col : Fin n → C) :
    slotBoundaryIso col = (isRowAt_slotBoundary col).iso strictMono_snd_pagePlace := by
  ext
  have e : RibbonDiagramB.endObjs
      (labelRow (fun s : Fin n => (col s, false)) (slotRow fun s => s)) =
      List.ofFn fun s => RibbonDiagramB.signedObj ((fun s : Fin n => (col s, false)) s) := by
    rw [endObjs_labelRow, labels_slotRow, List.map_ofFn]
    rfl
  simp only [slotBoundaryIso, rowComparison, IsRowAt.iso, Iso.trans_hom, eqToIso.hom,
    Category.assoc]
  erw [rowIso_slotRow (fun s : Fin n => (col s, false)) (fun s => s) e, eqToHom_trans_assoc]
  rfl

variable [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}
  (hθ : TensorCat.IsRibbon θ)

include hθ in
/-- **The value of a figure at a window of a row** is its operator on the window. -/
theorem exists_windowValue : ∀ (a g m : ℕ) {n : ℕ} (h : m + g + a = n) {p : Fin n → ℝ}
    (hp : StrictMono p), (∀ k, p k ∈ Ioo (0 : ℝ) 1) → ∀ {col : Fin n → C} {X Xw : Boundary C}
    (hX : IsRowAt p col X)
    (hXw : IsRowAt (fun j : Fin g => p ⟨j + a, by omega⟩)
      (fun j : Fin g => col ⟨j + a, by omega⟩) Xw)
    {lo hi : ℝ}, 0 < lo → hi < 1 → lo < hi →
    (∀ k : Fin n, (k.val < a → p k < lo) ∧ (a ≤ k.val → k.val < a + g → p k ∈ Ioo lo hi) ∧
      (a + g ≤ k.val → hi < p k)) →
    ∀ {T : Figure C} {K : Set (ℝ × ℝ × ℝ)}, IsCompact K → K ⊆ openCube →
    (∀ q ∈ K, q.2.1 ∈ Ioo lo hi) → (∀ q ∈ K, (q.1, q.2.1) ∉ Prod.fst '' Xw.pts) → LiesIn T K →
    ∀ (Dw : Diagram Xw Xw), Dw.figure = T ⊔ Xw.cylinder →
    ∃ D : Diagram X X, D.figure = T ⊔ X.cylinder ∧
      (hX.iso hp).inv ≫ D.presentedVal hθ hX.isCentred hX.isCentred ≫ (hX.iso hp).hom =
        windowOp a g m h (fun k => ((col k)ᘁ : C))
          ((hXw.iso fun i j hij => hp (Fin.lt_def.2 (Nat.add_lt_add_right hij a))).inv ≫
            Dw.presentedVal hθ hXw.isCentred hXw.isCentred ≫
            (hXw.iso fun i j hij => hp (Fin.lt_def.2 (Nat.add_lt_add_right hij a))).hom)
  | 0, g, m, _, rfl, p, hp, hmem, col, X, Xw, hX, hXw, lo, hi, hlo, hhi, hlh, hpk, T, K, hK, hKo,
      hKy, hKX, hT, Dw, hDw => by
    have hp' : StrictMono fun j : Fin m => p ⟨j + g, by omega⟩ := fun i j hij =>
      hp (Fin.lt_def.2 (Nat.add_lt_add_right hij g))
    obtain ⟨A', hA'⟩ := exists_isRowAt hp' (fun j => hmem _) fun j : Fin m => col ⟨j + g, by omega⟩
    have hXp : X.pts = Xw.pts ∪ A'.pts := by
      rw [hX, hXw, hA']
      ext x
      constructor
      · rintro ⟨k, rfl⟩
        by_cases hk : k.val < g
        · exact Or.inl ⟨⟨k, hk⟩, rfl⟩
        · refine Or.inr ⟨⟨k.val - g, by omega⟩, ?_⟩
          simp only [Nat.sub_add_cancel (not_lt.1 hk)]
      · rintro (⟨j, rfl⟩ | ⟨j, rfl⟩) <;> exact ⟨_, rfl⟩
    have hsw : ∀ q ∈ Dw.support, q.2.1 < hi := fun q hq => by
      rcases mem_support_beside hT hDw hq with h | h
      · exact (hKy q h).2
      · rw [hXw.image_fst] at h
        obtain ⟨j, e⟩ := h
        rw [show q.2.1 = p ⟨j + 0, by omega⟩ from (congrArg Prod.snd e).symm]
        exact ((hpk _).2.1 (Nat.zero_le _) (by simp)).2
    have hcy : A'.cylinderDiagram.figure = (⊥ : Figure C) ⊔ A'.cylinder :=
      A'.figure_cylinderDiagram.trans (bot_sup_eq _).symm
    have hs' : ∀ q ∈ A'.cylinderDiagram.support, hi < q.2.1 := fun q hq => by
      rcases mem_support_beside (K := ∅) ⟨fun z h => absurd h (notMem_empty z),
        fun w h => absurd h (notMem_empty w)⟩ hcy hq with h | h
      · exact h.elim
      · rw [hA'.image_fst] at h
        obtain ⟨j, e⟩ := h
        rw [show q.2.1 = p ⟨j + g, by omega⟩ from (congrArg Prod.snd e).symm]
        exact (hpk _).2.2 (by simp)
    obtain ⟨D, hwX, hwY, hD, hv⟩ := exists_juxtaposed hθ hXw.isCentred hXw.isCentred
      hA'.isCentred hA'.isCentred hX.isCentred hX.isCentred hXp hXp (hlo.trans hlh) hhi Dw
      A'.cylinderDiagram hsw hs'
    refine ⟨D, by rw [hD, hDw, A'.figure_cylinderDiagram, sup_assoc, ← cylinder_eq_sup hXp], ?_⟩
    rw [hv, (isCentredEvaluation_presentedVal hθ).vertical hA'.isCentred
      A'.isVertical_cylinderDiagram]
    -- the lists as variables
    have key : ∀ {L L₁ L₂ M M₁ M₂ : List C} {E Ew S : C} (eE : L = M) (e₁ : L₁ = M₁) (e₂ : L₂ = M₂)
        (hL : L = L₁ ++ L₂) (e : M₁ ++ M₂ = M) (l : tensorList M ≅ E) (l₁ : tensorList M₁ ≅ Ew)
        (l₂ : tensorList M₂ ≅ S) (s : E ≅ Ew ⊗ S) (f : tensorList L₁ ⟶ tensorList L₁),
        (tensorListAppend M₁ M₂).hom ≫ eqToHom (congrArg tensorList e) ≫ l.hom =
          (l₁.hom ⊗ₘ l₂.hom) ≫ s.inv →
        (eqToIso (congrArg tensorList eE) ≪≫ l).inv ≫ (eqToHom (congrArg tensorList hL) ≫
            (tensorListAppend L₁ L₂).inv ≫ (f ⊗ₘ 𝟙 _) ≫
              (tensorListAppend L₁ L₂).hom ≫ eqToHom (congrArg tensorList hL).symm) ≫
            (eqToIso (congrArg tensorList eE) ≪≫ l).hom =
          s.hom ≫ ((eqToIso (congrArg tensorList e₁) ≪≫ l₁).inv ≫ f ≫
            (eqToIso (congrArg tensorList e₁) ≪≫ l₁).hom) ▷ S ≫ s.inv := by
      intro L L₁ L₂ M M₁ M₂ E Ew S eE e₁ e₂ hL e l l₁ l₂ s f h
      subst eE e₁ e₂ e
      simp only [eqToHom_refl, Category.id_comp] at h
      have h' : l.hom = (tensorListAppend L₁ L₂).inv ≫ (l₁.hom ⊗ₘ l₂.hom) ≫ s.inv :=
        (Iso.eq_inv_comp _).2 h
      have h'' : l.inv = s.hom ≫ (l₁.inv ⊗ₘ l₂.inv) ≫
          (tensorListAppend L₁ L₂).hom := by
        rw [← cancel_mono l.hom, Iso.inv_hom_id, h']
        simp
      simp [h', h'']
      simp only [← tensorHom_id, tensorHom_comp_tensorHom_assoc, Category.id_comp,
        Category.comp_id, Iso.inv_hom_id]
    have e : (List.ofFn fun j : Fin g => ((col ⟨j + 0, by omega⟩)ᘁ : C)) ++
        (List.ofFn fun j : Fin m => ((col ⟨j + g, by omega⟩)ᘁ : C)) =
          List.ofFn fun k => ((col k)ᘁ : C) := by
      rw [← hXw.map_ptObj fun i j hij => hp (Fin.lt_def.2 (Nat.add_lt_add_right hij 0)),
        ← hA'.map_ptObj hp', ← hX.map_ptObj hp]
      exact hwX.symm
    exact key (hX.map_ptObj hp)
      (hXw.map_ptObj fun i j hij => hp (Fin.lt_def.2 (Nat.add_lt_add_right hij 0)))
      (hA'.map_ptObj hp') hwX e _ _ _ _ _
      (slotsListIso_append g m rfl (fun k => ((col k)ᘁ : C)) e)
  | a + 1, g, m, _, rfl, p, hp, hmem, col, X, Xw, hX, hXw, lo, hi, hlo, hhi, hlh, hpk, T, K, hK,
      hKo, hKy, hKX, hT, Dw, hDw => by
    let p' : Fin (m + g + a) → ℝ := fun k => p k.succ
    have hp' : StrictMono p' := fun i j hij => hp (Fin.succ_lt_succ_iff.2 hij)
    obtain ⟨X', hX'⟩ := exists_isRowAt hp' (fun k => hmem _) fun k : Fin (m + g + a) => col k.succ
    obtain ⟨A, hA⟩ := exists_isRowAt (p := fun _ : Fin 1 => p 0) (fun i j h =>
      absurd h (by rw [Subsingleton.elim i j]; exact lt_irrefl _)) (fun _ => hmem 0)
      fun _ => col 0
    obtain ⟨D', hD', hv'⟩ := exists_windowValue a g m rfl hp' (fun k => hmem _) hX'
      (Xw := Xw) (hXw := hXw) hlo hhi hlh (fun k => ⟨fun hk => (hpk k.succ).1 (by simpa using hk),
        fun h₁ h₂ => (hpk k.succ).2.1 (by simpa using h₁) (by simp only [Fin.val_succ]; omega),
        fun h₁ => (hpk k.succ).2.2 (by simp only [Fin.val_succ]; omega)⟩) hK hKo hKy hKX hT Dw hDw
    -- a plane between the first point and the rest
    have hev : ∀ᶠ c in 𝓝[>] p 0, c < lo ∧ c < 1 ∧ ∀ k : Fin (m + g + a), c < p' k :=
      (((eventually_lt_nhds ((hpk 0).1 (by simp))).and ((eventually_lt_nhds (hmem 0).2).and
        (eventually_all.2 fun k => eventually_lt_nhds (hp (Fin.succ_pos k))))).filter_mono
          nhdsWithin_le_nhds)
    obtain ⟨c, ⟨hclo, hc1, hck⟩, hc0⟩ := (hev.and self_mem_nhdsWithin).exists
    have hXp : X.pts = A.pts ∪ X'.pts := by
      rw [hX, hA, hX']
      ext x
      constructor
      · rintro ⟨k, rfl⟩
        obtain rfl | ⟨k, rfl⟩ := k.eq_zero_or_eq_succ
        · exact Or.inl ⟨0, rfl⟩
        · exact Or.inr ⟨k, rfl⟩
      · rintro (⟨j, rfl⟩ | ⟨j, rfl⟩) <;> exact ⟨_, rfl⟩
    have hcy : A.cylinderDiagram.figure = (⊥ : Figure C) ⊔ A.cylinder :=
      A.figure_cylinderDiagram.trans (bot_sup_eq _).symm
    have hsA : ∀ q ∈ A.cylinderDiagram.support, q.2.1 < c := fun q hq => by
      rcases mem_support_beside (K := ∅) ⟨fun z h => absurd h (notMem_empty z),
        fun w h => absurd h (notMem_empty w)⟩ hcy hq with h | h
      · exact h.elim
      · rw [hA.image_fst] at h
        obtain ⟨j, e⟩ := h
        rw [show q.2.1 = p 0 from (congrArg Prod.snd e).symm]
        exact hc0
    have hs' : ∀ q ∈ D'.support, c < q.2.1 := fun q hq => by
      rcases mem_support_beside hT hD' hq with h | h
      · exact hclo.trans (hKy q h).1
      · rw [hX'.image_fst] at h
        obtain ⟨j, e⟩ := h
        rw [show q.2.1 = p' j from (congrArg Prod.snd e).symm]
        exact hck j
    obtain ⟨D, hwX, hwY, hD, hv⟩ := exists_juxtaposed hθ hA.isCentred hA.isCentred hX'.isCentred
      hX'.isCentred hX.isCentred hX.isCentred hXp hXp ((hmem 0).1.trans hc0) hc1 A.cylinderDiagram
      D' hsA hs'
    refine ⟨D, by rw [hD, hD', A.figure_cylinderDiagram, cylinder_eq_sup hXp]; ac_rfl, ?_⟩
    rw [hv, (isCentredEvaluation_presentedVal hθ).vertical hA.isCentred
      A.isVertical_cylinderDiagram]
    have key : ∀ {x E : C} {L L₁ L' M M' : List C} (eE : L = M) (e₁ : L₁ = [x]) (e' : L' = M')
        (hM : M = x :: M') (hL : L = L₁ ++ L') (l : tensorList M' ≅ E)
        (f : tensorList L' ⟶ tensorList L') {r : E ⟶ E},
        (eqToIso (congrArg tensorList e') ≪≫ l).inv ≫ f ≫
          (eqToIso (congrArg tensorList e') ≪≫ l).hom = r →
        (eqToIso (congrArg tensorList eE) ≪≫ eqToIso (congrArg tensorList hM) ≪≫
            tensorListCons x M' ≪≫ whiskerLeftIso x l).inv ≫
          (eqToHom (congrArg tensorList hL) ≫ (tensorListAppend L₁ L').inv ≫
            (𝟙 _ ⊗ₘ f) ≫ (tensorListAppend L₁ L').hom ≫
              eqToHom (congrArg tensorList hL).symm) ≫
          (eqToIso (congrArg tensorList eE) ≪≫ eqToIso (congrArg tensorList hM) ≪≫
            tensorListCons x M' ≪≫ whiskerLeftIso x l).hom = x ◁ r := by
      intro x E L L₁ L' M M' eE e₁ e' hM hL l f r hr
      subst eE e₁ e' hr hM
      have hone : (tensorListAppend [x] L').hom = (tensorListCons x L').inv := by
        have t : ∀ (Y : C) {Z : C} (k : x ⊗ Y ⟶ Z),
            (ρ_ x).inv ▷ Y ≫ (α_ x (𝟙_ C) Y).hom ≫ x ◁ (λ_ Y).hom ≫ k = k := fun Y Z k => by simp
        rw [tensorListAppend_cons_hom, tensorListAppend_nil_hom]
        exact t _ _
      have hone' : (tensorListAppend [x] L').inv =
          (tensorListCons x L').hom :=
        ((Iso.comp_hom_eq_id _).1 (by rw [hone]; exact Iso.hom_inv_id _)).symm
      simp [hone, hone']
      erw [Category.comp_id, Category.assoc, Category.assoc, Iso.inv_hom_id_assoc,
        Iso.inv_hom_id_assoc]
      rfl
    exact key (hX.map_ptObj hp) (by rw [hA.map_ptObj fun i j h =>
      absurd h (by rw [Subsingleton.elim i j]; exact lt_irrefl _)]; rfl) (hX'.map_ptObj hp')
      List.ofFn_succ hwX _ _ hv'

end FieldTheoryResults.Orbifold

end
