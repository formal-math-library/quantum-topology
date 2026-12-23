import Canon.DGGPR.StateSpace.Proofs.Bichrome.Levels
import Canon.DGGPR.StateSpace.Proofs.Forms.KindBichrome

/-!
# The red cycles of a word in a closing are connected

## Main results

* `DGGPR.colourPart_wordFigure`: the edges and coupons of a red cycle of a word in a closing.
* `DGGPR.isPreconnected_colourPart_kindFigure`: with a colour for each red cycle, they form a
  connected set.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory Set RibbonGraphB FieldTheoryResults.DGGPR
  DGGPR.StateSpace
open LatticeConjectures.Skein.LabelledLanes (labelRow)
open DefectTQFT.HandlebodyModel (footColour linkRow)
open RibbonDiagramB (boundary obj couponRows ends endColours endObjs rowIso)

universe v u

noncomputable section

namespace DGGPR

/-- The ends of the cycles at the top of a word. -/
theorem mem_linkRow {C : Type u} (c : ℕ → C) : ∀ n j : ℕ, j < n →
    ((1 / 2, 1 - 7 / 8 / 2 ^ (n - 1 - j)), (1, 0), c j, false) ∈
      (boundary (labelRow (footColour c c) (linkRow n))).pts
  | 0, j, h => absurd h j.not_lt_zero
  | n + 1, j, h => by
    rcases Nat.lt_succ_iff_lt_or_eq.1 h with h | rfl
    · refine Or.inr ⟨_, mem_linkRow c n j h, ?_⟩
      have e : n + 1 - 1 - j = (n - 1 - j) + 1 := by omega
      simp only [Boundary.movePt, Block.rHalf, Block.app_rect, Block.lin_rect, e, pow_succ]
      refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext (Prod.ext ?_ ?_) rfl) <;> simp only <;> ring
    · refine Or.inl ⟨_, Or.inl ⟨_, rfl, rfl⟩, ?_⟩
      have e : j + 1 - 1 - j = 0 := by omega
      simp only [Boundary.movePt, Block.lHalf, Block.app_rect, Block.lin_rect, e, pow_zero]
      refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext (Prod.ext ?_ ?_) rfl) <;> norm_num

section

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {V : C}
  {A : Set (Arrow C)} {X Y : FreeMonoidalCategory (C × Bool)}

/-- The coupons with colours in `A` are those that the edges of colour `V` meet, if this holds for
their rows. -/
theorem mem_iff_exists_mem_range {T : RibbonDiagramB C X Y}
    (h : ∀ r ∈ couponRows T, r.2.2 ∈ A ↔ ∃ a ∈ r.1 ++ r.2.1, a.1 = V)
    {w : (unitSquare → ℝ × ℝ × ℝ) × Arrow C} (hw : w ∈ T.figure.2) :
    w.2 ∈ A ↔ ∃ z ∈ T.figure.1, z.2.2.2 = V ∧ z.1 ∈ range w.1 := by
  obtain ⟨D, hD⟩ := T.isDrawn
  have hrow := fun c => h _ (RibbonDiagramB.couponRow_mem_couponRows T hD c)
  rw [← hD] at hw ⊢
  obtain ⟨c, rfl⟩ := hw
  refine (hrow c).trans ⟨?_, ?_⟩
  · rintro ⟨a, ha, rfl⟩
    obtain ⟨top, ha⟩ : ∃ top, a ∈ D.legRow c top :=
      (List.mem_append.1 ha).elim (fun h => ⟨false, h⟩) fun h => ⟨true, h⟩
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha
    obtain ⟨x, hx, h1, -⟩ := D.exists_isLegAt hb
    exact ⟨_, ⟨b.1, level b.2, level_mem_Icc _, 1, one_pos, 1, one_pos, 0, rfl⟩, rfl,
      ⟨(x, level top), Diagram.mem_unitSquare_level hx top⟩, h1.symm⟩
  · rintro ⟨_, ⟨r, s, hs, a, -, b, -, d, rfl⟩, rfl, ⟨q, hq⟩, e⟩
    obtain ⟨e, top, hb, -⟩ := D.strand_plaque r c s q hs hq e.symm
    refine ⟨(D.colouring.ribbon r, D.graph.upward (r, e) !top), List.mem_append.2 ?_, rfl⟩
    cases top
    exacts [.inl (List.mem_map_of_mem hb), .inr (List.mem_map_of_mem hb)]

/-- Expressions without coupons in their drawings. -/
theorem couponRows_eq_empty (T : RibbonDiagramB C X Y) (h : T.figure.2 = ∅) :
    couponRows T = ∅ := by
  induction T with
  | comp f g ihf ihg =>
    obtain ⟨h1, h2⟩ := union_empty_iff.1 h
    exact union_empty_iff.2 ⟨ihf (image_eq_empty.1 h1), ihg (image_eq_empty.1 h2)⟩
  | tensor f g ihf ihg =>
    obtain ⟨h1, h2⟩ := union_empty_iff.1 h
    exact union_empty_iff.2 ⟨ihf (image_eq_empty.1 h1), ihg (image_eq_empty.1 h2)⟩
  | coupon X Y f => exact (h.le (.inr rfl)).elim
  | _ => rfl

end

section

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C] {F V : C}
  {i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F} {L R : FreeMonoidalCategory (C × Bool)}
  {cap : RibbonDiagramB C (guideRow L R) .unit} {A : Set (Arrow C)} {g : ℕ} {s : Shrink} {δ : ℝ}
  {link : ℕ → Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ))} {m : ℕ}

/-- **A red cycle of a word in a closing.** -/
theorem colourPart_wordFigure (hδ : 0 < δ)
    (hnhd : ∀ p ∈ wordCube, wordPlace g δ p ∈ cofillingNhd g s)
    (hlink : ∀ j, ∀ z ∈ link j, z.1 ∈ cofillingNhd g s ∧ 19 / 32 ≤ z.1.2.2)
    (hL : V ∉ endColours L) (hR : V ∉ endColours R) (x : obj (blueRow F (g + 1) .unit) ⟶ 𝟙_ C)
    {p : ℕ → WordPiece L} (hm : m ≤ g) (hp : ∀ j ≤ g, (p j).1 = V ↔ j = m)
    (hA : ∀ r ∈ couponRows (linkedWord i cap (c := fun j => (p j).1) (fun j => (p j).2) (g + 1) x),
      r.2.2 ∈ A ↔ ∃ a ∈ r.1 ++ r.2.1, a.1 = V) :
    BordismFigure.colourPart (wordFigure i cap g s δ link x p) V = cofillingChart g s ''
      (wordPlace g δ '' shade V A (linkedWord i cap (c := fun j => (p j).1) (fun j => (p j).2)
        (g + 1) x).figure ∪ Prod.fst '' link m) := by
  set E := linkedWord i cap (c := fun j => (p j).1) (fun j => (p j).2) (g + 1) x
  have hfoot : ∀ z ∈ (footedFigure E).1, z.2.2.2 = V → z ∈ E.figure.1 := by
    rintro z ⟨⟨z, hz, rfl⟩ | hz, -⟩ hV
    · have h := shade_id_eq_empty (A := A) (notMem_tensor (notMem_tensor notMem_unit notMem_unit)
        (notMem_tensor (notMem_tensor notMem_unit hL) hR))
      exact (h.le (.inl ⟨z, hz, hV, rfl⟩)).elim
    · exact hz
  have hfoot' : ∀ z ∈ E.figure.1, z ∈ (footedFigure E).1 := fun z hz =>
    ⟨.inr hz, lt_of_lt_of_le (by norm_num) (mem_cube_of_mem_figure E hz).2.1⟩
  have hcube : ∀ z ∈ E.figure.1, z.1 ∈ wordCube := fun z hz =>
    have h := mem_cube_of_mem_figure E hz
    ⟨Ioo_subset_Icc_self h.1.1, Ioo_subset_Icc_self h.1.2, h.2⟩
  have hcoupon : ∀ w ∈ E.figure.2, ∀ q, w.1 q ∈ openCube := fun w hw q =>
    RibbonDiagramB.mem_openCube_of_mem_figure_snd E hw q
  have hopen : ∀ q ∈ openCube, q ∈ wordCube := fun q h =>
    ⟨Ioo_subset_Icc_self h.1.1, Ioo_subset_Icc_self h.1.2, Ioo_subset_Icc_self h.2⟩
  refine Subset.antisymm ?_ ?_
  · rintro q ⟨_, ⟨z, hz, rfl⟩, hV, hq⟩
    have hw : q = cofillingChart g s z.1 ∨ ∃ w ∈ E.figure.2, ∃ r,
        cofillingChart g s (wordPlace g δ (w.1 r)) = cofillingChart g s z.1 ∧
          ∃ r', cofillingChart g s (wordPlace g δ (w.1 r')) = q := by
      refine hq.imp Eq.symm ?_
      rintro ⟨w, ⟨_, ⟨w, hw, rfl⟩ | hw, -, hs⟩, ⟨r, hr⟩, ⟨r', hr'⟩⟩
      · obtain ⟨r₁, h₁⟩ := hs.range_eq.subset ⟨r, hr⟩
        obtain ⟨r₂, h₂⟩ := hs.range_eq.subset ⟨r', hr'⟩
        exact ⟨w, hw, r₁, h₁, r₂, h₂⟩
      · exact hw.elim
    rcases hz with ⟨z, hz, rfl⟩ | ⟨j, hj, hz, e⟩
    · have hz' := hfoot z hz hV
      rcases hw with rfl | ⟨w, hw, r, hr, r', rfl⟩
      · exact ⟨_, .inl ⟨_, .inl ⟨z, hz', hV, rfl⟩, rfl⟩, rfl⟩
      · refine ⟨_, .inl ⟨_, .inr ⟨w, hw, (mem_iff_exists_mem_range hA hw).2 ⟨z, hz', hV, r, ?_⟩,
          r', rfl⟩, rfl⟩, rfl⟩
        exact injective_wordPlace g hδ (injOn_cofillingChart g s
          (hnhd _ (hopen _ (hcoupon w hw r))) (hnhd _ (hcube z hz')) hr)
    · obtain rfl := (hp j hj).1 (e.symm.trans hV)
      rcases hw with rfl | ⟨w, hw, r, hr, -⟩
      · exact ⟨_, .inr ⟨_, hz, rfl⟩, rfl⟩
      · have e := injOn_cofillingChart g s (hnhd _ (hopen _ (hcoupon w hw r))) (hlink j _ hz).1 hr
        have h1 := (hlink j _ hz).2
        have h2 := (hcoupon w hw r).2.2
        rw [← show _ = z.1 from e] at h1
        simp only [wordPlace] at h1
        linarith
  · rintro _ ⟨_, ⟨_, ⟨z, hz, hV, rfl⟩ | ⟨w, hw, hwA, q, rfl⟩, rfl⟩ | ⟨z, hz, rfl⟩, rfl⟩
    · exact ⟨_, ⟨_, .inl ⟨z, hfoot' z hz, rfl⟩, rfl⟩, hV, .inl rfl⟩
    · obtain ⟨z, hz, hV, r, hr⟩ := (mem_iff_exists_mem_range hA hw).1 hwA
      exact ⟨_, ⟨_, .inl ⟨z, hfoot' z hz, rfl⟩, rfl⟩, hV, .inr ⟨(cofillingChart g s ∘
        wordPlace g δ ∘ w.1, w.2), ⟨_, .inl ⟨w, hw, rfl⟩, rfl, IsSameCoupon.refl _⟩,
        ⟨r, congrArg (cofillingChart g s ∘ wordPlace g δ) hr⟩, q, rfl⟩⟩
    · exact ⟨_, ⟨(z.1, z.2.1, z.2.2, V), .inr ⟨m, hm, hz, ((hp m hm).2 rfl).symm⟩, rfl⟩, rfl,
        .inl rfl⟩

/-- The red cycle is connected if it is in the word. -/
theorem isPreconnected_colourPart_wordFigure (hδ : 0 < δ)
    (hnhd : ∀ p ∈ wordCube, wordPlace g δ p ∈ cofillingNhd g s)
    (hlink : ∀ j, ∀ z ∈ link j, z.1 ∈ cofillingNhd g s ∧ 19 / 32 ≤ z.1.2.2)
    (hL : V ∉ endColours L) (hR : V ∉ endColours R) (x : obj (blueRow F (g + 1) .unit) ⟶ 𝟙_ C)
    {p : ℕ → WordPiece L} (hm : m ≤ g) (hp : ∀ j ≤ g, (p j).1 = V ↔ j = m)
    (hA : ∀ r ∈ couponRows (linkedWord i cap (c := fun j => (p j).1) (fun j => (p j).2) (g + 1) x),
      r.2.2 ∈ A ↔ ∃ a ∈ r.1 ++ r.2.1, a.1 = V)
    (hword : IsPathConnected (shade V A (linkedWord i cap (c := fun j => (p j).1)
      (fun j => (p j).2) (g + 1) x).figure))
    (hloop : _root_.IsConnected (Prod.fst '' link m) ∧
      wordPlace g δ (linkSpot g false m) ∈ Prod.fst '' link m) :
    _root_.IsPreconnected (BordismFigure.colourPart (wordFigure i cap g s δ link x p) V) := by
  rw [colourPart_wordFigure hδ hnhd hlink hL hR x hm hp hA]
  set E := linkedWord i cap (c := fun j => (p j).1) (fun j => (p j).2) (g + 1) x
  obtain ⟨z, hz, hV, hz'⟩ := exists_mem_figure E true
    (mem_linkRow (fun j => (p j).1) (g + 1) m (Nat.lt_succ_of_le hm))
  have hz'' : z.1 = linkSpot g false m := hz'
  have h := _root_.IsConnected.union ⟨_, mem_image_of_mem _
    (.inl ⟨z, hz, hV.trans ((hp m hm).2 rfl), hz''⟩), hloop.2⟩
    (hword.isConnected.image _ (contDiff_wordPlace g δ).continuous.continuousOn) hloop.1
  refine h.isPreconnected.image _ ((contMDiffOn_cofillingChart g s).continuousOn.mono ?_)
  rintro _ (⟨_, ⟨z, hz, -, rfl⟩ | ⟨w, hw, -, q, rfl⟩, rfl⟩ | ⟨z, hz, rfl⟩)
  · have h := mem_cube_of_mem_figure E hz
    exact hnhd _ ⟨Ioo_subset_Icc_self h.1.1, Ioo_subset_Icc_self h.1.2, h.2⟩
  · have h := RibbonDiagramB.mem_openCube_of_mem_figure_snd E hw q
    exact hnhd _ ⟨Ioo_subset_Icc_self h.1.1, Ioo_subset_Icc_self h.1.2, Ioo_subset_Icc_self h.2⟩
  · exact (hlink m z hz).1

end

open LabelColour

section

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {J : Type}

/-- A product does not see the labels if its factors do not. -/
theorem obj_tensorList {a a' : Discrete (J → C)} : ∀ {l : List (LabelColour J C)},
    (∀ X ∈ l, X.obj a = X.obj a') →
      (RibbonGraphB.tensorList l).obj a = (RibbonGraphB.tensorList l).obj a'
  | [], _ => rfl
  | [X], h => h X List.mem_cons_self
  | X :: _ :: _, h => congrArg₂ (· ⊗ ·) (h X List.mem_cons_self)
    (obj_tensorList fun Z hZ => h Z (List.mem_cons_of_mem _ hZ))

variable [RigidCategory C] {F : C}

/-- Blue strands do not see the labels. -/
theorem obj_of_mem_blueRow {a a' : Discrete (J → C)} : ∀ (n : ℕ)
    {B : FreeMonoidalCategory (LabelColour J C × Bool)}, (∀ X ∈ endObjs B, X.obj a = X.obj a') →
      ∀ X ∈ endObjs (blueRow (blue F) n B), X.obj a = X.obj a'
  | 0, _, h => h
  | n + 1, _, h => obj_of_mem_blueRow n fun X hX => (List.mem_append.1 hX).elim (h X) fun hX => by
    rw [List.mem_singleton.1 hX]
    rfl

end

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C] [Preadditive C]
  [MonoidalPreadditive C] [HasZeroObject C] {F : C} (i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F)

open ZeroObject

/-- The ends of a red cycle see whether its label is zero. -/
theorem isZero_of_dual_tensor_eq {X : C} (h : (Xᘁ : C) ⊗ X = ((0 : C)ᘁ : C) ⊗ (0 : C)) :
    IsZero X := by
  have h0 : IsZero (((0 : C)ᘁ : C) ⊗ (0 : C)) := (IsZero.iff_id_eq_zero _).2 (by
    rw [← whiskerLeft_id, (isZero_zero C).eq_of_src (𝟙 0) 0, MonoidalPreadditive.whiskerLeft_zero])
  have h1 := ExactPairing.evaluation_coevaluation X (Xᘁ)
  rw [(h ▸ h0 : IsZero ((Xᘁ : C) ⊗ X)).eq_of_src (ε_ _ _) 0,
    MonoidalPreadditive.whiskerLeft_zero, comp_zero, comp_zero] at h1
  exact (IsZero.iff_id_eq_zero X).2
    (by simpa using congrArg (fun f => (λ_ X).inv ≫ f ≫ (ρ_ X).hom) h1.symm)

variable {J : Type} [DecidableEq J]

/-- The colours of the coupons of a red cycle see its label. -/
theorem ne_cycleArrow (h1 : 𝟙 (𝟙_ C) ≠ 0) {j : J} {f : Arrow (LabelColour J C)}
    (h : f.left.obj ⟨Function.update (fun _ => 0) j (𝟙_ C)⟩ = f.left.obj ⟨fun _ => 0⟩) :
    f ≠ cycleArrow (leg i) (red C j) := by
  rintro rfl
  have h' := isZero_of_dual_tensor_eq (X := Function.update (fun _ => (0 : C)) j (𝟙_ C) j) h
  rw [Function.update_self] at h'
  exact h1 (h'.eq_of_src _ _)

omit [RigidCategory C] [MonoidalPreadditive C] in
/-- The colour of a red cycle sees its label. -/
theorem ne_red (h1 : 𝟙 (𝟙_ C) ≠ 0) {j : J} {X : LabelColour J C}
    (h : X.obj ⟨Function.update (fun _ => 0) j (𝟙_ C)⟩ = X.obj ⟨fun _ => 0⟩) : X ≠ red C j := by
  rintro rfl
  have h' : 𝟙_ C = 0 := by simpa [red] using h
  exact h1 ((h' ▸ isZero_zero C : IsZero (𝟙_ C)).eq_of_src _ _)

/-- **The red cycles of a word in a closing are connected**, with a colour for each red cycle. -/
theorem isPreconnected_colourPart_kindFigure (h1 : 𝟙 (𝟙_ C) ≠ 0) {A G : C} {g : ℕ} {s : Shrink}
    {δ : ℝ} (hδ : 0 < δ) (hnhd : ∀ p ∈ wordCube, wordPlace g δ p ∈ cofillingNhd g s)
    {cap : RibbonDiagramB (LabelColour (Fin (g + 1)) C)
      (guideRow (.of (blue A, true)) (.of (blue A, false))) .unit}
    (hcap : ∀ z ∈ cap.figure.1, z.2.2.2 = blue A) (hcap' : cap.figure.2 = ∅)
    (f : 𝟙_ C ⊗ A ⟶ ((Gᘁ : C) ⊗ G) ⊗ A) (x : obj (blueRow F (g + 1) .unit) ⟶ 𝟙_ C) {m : ℕ}
    (hm : m ≤ g) :
    _root_.IsPreconnected (BordismFigure.colourPart (kindFigure i cap f x m s δ)
      (red C (Fin.ofNat (g + 1) m))) := by
  set κ : ℕ → Fin (g + 1) := Fin.ofNat (g + 1)
  set V : LabelColour (Fin (g + 1)) C := red C (κ m)
  have hκ : ∀ j ≤ g, κ j = κ m ↔ j = m := fun j hj => by
    simp [κ, Fin.ext_iff, Nat.mod_eq_of_lt (Nat.lt_succ_of_le hj),
      Nat.mod_eq_of_lt (Nat.lt_succ_of_le hm)]
  have hblue : ∀ W : C, (blue W : LabelColour (Fin (g + 1)) C) ≠ V := fun W => ne_red h1 rfl
  have hval : ∀ j, j ≠ κ m → (red C j).obj ⟨Function.update (fun _ => 0) (κ m) (𝟙_ C)⟩ =
      (red C j).obj ⟨fun _ => 0⟩ := fun j hj => by simp [red, Function.update_of_ne hj]
  have hred : ∀ j, red C j = V ↔ j = κ m := fun j =>
    ⟨fun h => by_contra fun hj => ne_red h1 (hval j hj) h, fun h => h ▸ rfl⟩
  have hcyc : ∀ j, cycleArrow (leg i) (red C j) = cycleArrow (leg i) V ↔ j = κ m := fun j =>
    ⟨fun h => by_contra fun hj => ne_cycleArrow i h1
      (congrArg (fun X : C => (Xᘁ : C) ⊗ X) (hval j hj)) h, fun h => h ▸ rfl⟩
  have hx : ∀ Y (y : RibbonGraphB.tensorList (endObjs (blueRow (blue F) (g + 1) .unit)) ⟶ Y),
      Arrow.mk y ≠ cycleArrow (leg i) V := fun Y y =>
    ne_cycleArrow i h1 (obj_tensorList (obj_of_mem_blueRow (g + 1) fun X hX => by cases hX))
  have hL : ∀ b : Bool, V ∉ endColours (.of (blue A, b)) := fun b => notMem_of (hblue A)
  have hne : ∀ j ≤ g, j ≠ m → red C (κ j) ≠ V := fun j hj h h' => h ((hκ j hj).1 ((hred _).1 h'))
  -- the coupons of the turned cycles
  have hsrc : V ∉ endColours (FreeMonoidalCategory.unit.tensor (.of (blue A, true))) :=
    notMem_tensor notMem_unit (hL true)
  have htgt : ∀ j ≤ g, j ≠ m →
      V ∉ endColours ((cyclePair (red C (κ j))).tensor (.of (blue A, true))) := fun j hj h =>
    notMem_tensor (notMem_tensor (notMem_of (hne j hj h)) (notMem_of (hne j hj h))) (hL true)
  refine isPreconnected_colourPart_wordFigure (A := {cycleArrow (leg i) V}) hδ hnhd
    (fun j z hz => mem_of_mem_linkLoops s hz) (hL true) (hL false) (blueCoupon x) hm
    (fun j hj => (hred _).trans (hκ j hj)) (fun r hr => ?_) ?_
    ⟨(isConnected_linkLoops δ hm).1, (isConnected_linkLoops δ hm).2 false⟩
  · rcases mem_couponRows_linkedWord _ _ _ hr with h | ⟨j, hj, h | rfl⟩ | rfl
    · exact ((couponRows_eq_empty cap hcap').le h).elim
    · by_cases hjm : j < m
      · rw [turnedPieces, if_pos hjm] at h
        obtain rfl := h
        refine iff_of_false (ne_cycleArrow i h1 rfl) ?_
        rintro ⟨a, ha, hV⟩
        rcases List.mem_append.1 ha with ha | ha
        exacts [hsrc ⟨a, ha, hV⟩, htgt j (hjm.le.trans hm) hjm.ne ⟨a, ha, hV⟩]
      · rw [turnedPieces, if_neg hjm] at h
        simp [littleArc, RibbonDiagramB.nestedCup, couponRows] at h
    · rw [← cycleArrow_eq]
      refine ((hcyc (κ j)).trans (hred (κ j)).symm).trans ⟨fun h => ⟨_, List.mem_cons_self, h⟩, ?_⟩
      rintro ⟨a, ha, hV⟩
      simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl
      exacts [hV, hV, (hblue F hV).elim]
    · refine iff_of_false (hx _ _) ?_
      rintro ⟨a, ha, hV⟩
      rw [List.append_nil] at ha
      exact notMem_blueRow (hblue F) (g + 1) notMem_unit ⟨a, ha, hV⟩
  · refine isPathConnected_comp (isPathConnected_cycleWord (c := fun j => red C (κ j)) (k := m)
      (hangs_of_eq_empty ?_) (hL true) (hL false) rfl ?_ (g + 1) .unit .unit (blueCoupon x)
      (Nat.lt_succ_of_le hm) (fun j hj => ⟨⟨hblue F, (hcyc _).trans (hred _).symm⟩, fun hjm =>
        ⟨hne j (Nat.lt_succ_iff.1 hj) hjm, ?_⟩⟩) notMem_unit notMem_unit (hx _ _))
      (hangs_struct _ _)
    · refine eq_empty_of_forall_notMem ?_
      rintro p (⟨z, hz, hV, -⟩ | ⟨w, hw, -⟩)
      exacts [hblue A ((hcap z hz).symm.trans hV), hcap'.le hw]
    · rw [turnedPieces, if_neg m.lt_irrefl]
      exact isPathConnected_littleArc (hL true)
    · by_cases hjm' : j < m
      · rw [turnedPieces, if_pos hjm']
        exact hangs_of_eq_empty (shade_coupon_eq_empty hsrc (htgt j (hjm'.le.trans hm) hjm)
          (ne_cycleArrow i h1 rfl))
      · rw [turnedPieces, if_neg hjm']
        exact hangs_littleArc (hne j (Nat.lt_succ_iff.1 hj) hjm)

end DGGPR

end
