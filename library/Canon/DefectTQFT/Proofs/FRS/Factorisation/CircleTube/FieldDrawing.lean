/-
The drawing of the picture of a sheet that is cut in the column of two fields.
-/
import Canon.DefectTQFT.Proofs.FRS.Factorisation.CircleTube.FieldDomain
import Canon.DefectTQFT.Proofs.FRS.Factorisation.CircleTube.FieldPlacement
import Canon.DefectTQFT.Proofs.FRS.Factorisation.CircleTube.FieldTails
import Canon.DefectTQFT.Proofs.FRS.NormalForm.Bulk.Fragment.SlitCoupons
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.CapPiece.Algebra
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.Resolution.Handle

/-!
# The drawing of the picture of a sheet that is cut

After the pull with a valley the picture of a sheet that is cut is the column of two fields: the
windows of the two caps and the four columns are its ribbons in the cube, over the roof and under
the floor they go on as straight lines.  Its value is that of the arch of the two fields.

Everything here is a helper for the factorisation of the correlators.

## Main results

* `DefectTQFT.FRS.exists_fieldDrawing`: the drawing with its value.
-/

open CategoryTheory MonoidalCategory RibbonGraphB Set Real

open RibbonDiagramB (boundary isCentred_boundary rowEval)
open DefectTQFT.FrobeniusNetwork (bareField)
open DefectTQFT.FrobeniusNetwork.Standard (up)
open DefectTQFT.FRS.FieldsColumn (ribbonAt couponAt placedSquare boxClock centredFeet)
open DGGPR.Spanning (columnSlab)

noncomputable section

universe w v u

namespace DefectTQFT.FRS

open Net (Plane)

namespace Horseshoe

variable {C : Type u} [Category.{v} C] {ε l s₀ s δ : ℝ}

/-! ### Sets of coloured points in the slab -/

/-- The coloured points in the slab. -/
private def inSlab (S : Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C)) :
    Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C) :=
  {z ∈ S | z.1 ∈ columnSlab}

/-- The coloured points where the pull is given, pulled to the slab. -/
private def pulled (ε : ℝ) (S : Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C)) :
    Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C) :=
  inSlab (Figure.map (valleyPull ε) (({z ∈ S | z.1 ∈ pullDomain ε}, ∅) : Figure C)).1

omit [Category.{v} C] in
private theorem inSlab_union (S T : Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C)) :
    inSlab (S ∪ T) = inSlab S ∪ inSlab T := by
  ext z
  simp only [inSlab, mem_union, mem_ofPred_eq, or_and_right]

private theorem pulled_union (S T : Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C)) :
    pulled ε (S ∪ T) = pulled ε S ∪ pulled ε T := by
  have e : ({z ∈ S ∪ T | z.1 ∈ pullDomain ε} :
      Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C)) =
      {z ∈ S | z.1 ∈ pullDomain ε} ∪ {z ∈ T | z.1 ∈ pullDomain ε} := by
    ext z
    simp only [mem_union, mem_ofPred_eq, or_and_right]
  simp only [pulled, Figure.map, e, image_union, inSlab_union]

private theorem pulled_of_mem {F : Figure C} (h : ∀ z ∈ F.1, z.1 ∈ pullDomain ε) :
    pulled ε F.1 = inSlab (Figure.map (valleyPull ε) F).1 := by
  simp only [pulled, Figure.map]
  rw [show {z ∈ F.1 | z.1 ∈ pullDomain ε} = F.1 from sep_eq_self_iff_mem_true.2 h]

/-! ### One half -/

/-- The times of a column are those from its start, below also those under the floor. -/
private theorem columnTimes_eq (hε : 0 < ε) (hε1 : ε ≤ 1 / 1000) (hs : 0 < s)
    (hsε : s ≤ ε / 4000) :
    columnTimes s = Icc (columnStart ε s true) 1 ∧
      columnTimes s = {t ∈ columnTimes s | t ≤ columnFloor ε} ∪ Icc (columnStart ε s false) 1 := by
  have hπ := pi_gt_three
  have h1 : √(1 - s) ≤ 1 := sqrt_le_one.2 (by linarith)
  have e : columnTimes s = Icc (columnStart ε s true) 1 := by
    ext t
    simp only [columnTimes, columnStart, if_true, mem_ofPred_eq, mem_Icc]
    constructor
    · rintro ⟨⟨h0, ht⟩, hsq⟩
      exact ⟨by linarith [le_sqrt_of_sq_le hsq], ht⟩
    · rintro ⟨h0, ht⟩
      refine ⟨⟨by linarith, ht⟩, ?_⟩
      nlinarith [sq_sqrt (show (0 : ℝ) ≤ 1 - s by linarith), sqrt_nonneg (1 - s)]
  have hfloor : columnStart ε s true ≤ columnFloor ε := by
    simp only [columnStart, if_true, columnFloor]
    have : √(50 * ε / π) ≤ √(1 - s) := sqrt_le_sqrt (by
      rw [div_le_iff₀ pi_pos]
      nlinarith)
    linarith
  refine ⟨e, ?_⟩
  rw [show columnStart ε s false = columnFloor ε by simp [columnStart]]
  ext t
  simp only [e, mem_union, mem_ofPred_eq, mem_Icc]
  constructor
  · rintro ⟨h0, ht⟩
    rcases le_total t (columnFloor ε) with h | h
    exacts [Or.inl ⟨⟨h0, ht⟩, h⟩, Or.inr ⟨h, ht⟩]
  · rintro (⟨h, -⟩ | ⟨h0, ht⟩)
    exacts [h, ⟨hfloor.trans h0, ht⟩]

variable [MonoidalCategory C] {A : C} [FrobeniusObj A] {Ψ : Bool → ℝ → ℝ}
  {X : CapRibbon → ℝ → ℝ} {P ν : FieldsRibbon → ℝ → ℝ × ℝ × ℝ}

/-- The ribbon of the column of two fields in the colour `X'`. -/
private def ribbonPart (c : ℝ) (Ψ : Bool → ℝ → ℝ) (X : CapRibbon → ℝ → ℝ)
    (P ν : FieldsRibbon → ℝ → ℝ × ℝ × ℝ) (r : FieldsRibbon) (X' : C) :
    Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C) :=
  (curveFigureOn (Icc 0 1) (fieldRibbon c Ψ X P r) (fieldsFraming ν r) 1 X').1

/-- The ribbons in one half of the column. -/
private def halfPart (c : ℝ) (Ψ : Bool → ℝ → ℝ) (X : CapRibbon → ℝ → ℝ)
    (P ν : FieldsRibbon → ℝ → ℝ × ℝ × ℝ) (b : Bool) (A Y Y' : C) :
    Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C) :=
  ((⋃ col ∈ ({.pairLeft, .pairRight, .out, .fanLeft, .fanRight, .exit} : Finset CapRibbon),
    ribbonPart c Ψ X P ν (b, col) A) ∪ ribbonPart c Ψ X P ν (b, .left) Y) ∪
      ribbonPart c Ψ X P ν (b, .right) Y'

/-- **One cap under the pull.** -/
private theorem pulled_capPicture (hε : 0 < ε) (hε1 : ε ≤ 1 / 1000) (hl : 0 < l)
    (hlε : l ≤ ε / 64) (hs : 0 < s) (hsε : s ≤ ε / 4000)
    (hs₀ : s₀ ∈ Ioo (1 - √(1 - s)) 1) (hs₀ε : (1 - s₀) ^ 2 ≤ ε / 256)
    (hX : ∀ b : Bool,
      (Figure.map (valleyPull ε) (windowLoop (!b) (l / 16) 0 capInside A ⊔
        windowLine (!b) (l / 16) 0
          (Icc (5 + CapPiece.apexHeight 1) (25 * ε / (l / 16))) A)).1 =
      ⋃ r ∈ ({.pairLeft, .pairRight, .out, .fanLeft, .fanRight, .exit} : Finset CapRibbon),
        (curveFigureOn (Icc 0 1) (windowCurve (l / 16) Ψ X (b, r)) (fun _ => (1, 0, 0)) 1 A).1)
    (hP : ∀ (Y : C) (b above : Bool),
      (Figure.map (valleyPull ε) (curveFigureOn (Icc (columnStart ε s above) 1)
        (columnStrand (!b) above l s₀) (columnFraming (!b) above s₀) 1 Y)).1 =
      (curveFigureOn (Icc 0 1) (P (columnRibbon b above)) (ν (columnRibbon b above)) 1 Y).1)
    (b : Bool) {Y Y' : C} (φ : (Y ⊗ A) ⊗ Y' ⟶ A) :
    pulled ε (capPicture A (!b) φ l s₀ s).1 =
      inSlab (halfLine b (Iic 0) Y').1 ∪ inSlab (halfPart (l / 16) Ψ X P ν b A Y Y') ∪
        inSlab (halfLine b (Ici 1) A).1 := by
  have hπ := pi_gt_three
  set c := l / 16 with hc'
  have hc : 0 < c := by positivity
  obtain ⟨htrue, hfalse⟩ := columnTimes_eq hε hε1 hs hsε
  -- the parts inside the cube
  have hwin : ∀ z ∈ (windowLoop (!b) c 0 capInside A ⊔
      windowLine (!b) c 0 (Icc (5 + CapPiece.apexHeight 1) (25 * ε / c)) A).1,
      z.1 ∈ pullDomain ε := by
    intro z hz
    simp only [windowLoop, windowLine, Prod.fst_sup, sup_eq_union, mem_union] at hz
    rcases hz with (hz | hz) | hz <;> obtain ⟨t, ht, a, -, b', -, e, rfl⟩ := hz
    iterate 2
      · obtain ⟨⟨x1, x2⟩, -, y2⟩ := CapPiece.loop_mem_box t
        refine windowPlace_mem_pullDomain hε hε1 hl hlε _ (abs_le.2 ⟨x1.le, x2.le⟩) ⟨?_, ?_⟩
        · refine mul_nonneg hc.le ?_
          rw [CapPiece.loop_one_apply, CapPiece.height]
          nlinarith [neg_one_le_sin t, sin_le_one t]
        · nlinarith
    · refine windowPlace_mem_pullDomain hε hε1 hl hlε _ (by simp) ⟨?_, ?_⟩
      · have : (0 : ℝ) ≤ t := le_trans (by linarith [(CapPiece.apex_pos 1).2.1]) ht.1
        simpa using mul_nonneg hc.le this
      · have := (le_div_iff₀ hc).1 ht.2
        show c * t ≤ 75 * ε
        linarith
  have hcol : ∀ (above : Bool) (W : C), ∀ z ∈ (curveFigureOn (Icc (columnStart ε s above) 1)
      (columnStrand (!b) above l s₀) (columnFraming (!b) above s₀) 1 W).1,
      z.1 ∈ pullDomain ε := by
    rintro above W _ ⟨t, ht, a, -, b', -, e, rfl⟩
    cases above
    · refine columnStrand_mem_pullDomain (s := s) hε hε1 hl hlε hs₀.2 hs₀ε _ _
        (hfalse.symm ▸ Or.inr ht) (Or.inr ?_)
      simp only [columnStart, Bool.false_eq_true, if_false, columnFloor] at ht
      have h0 : 0 ≤ 50 * ε / π := by positivity
      have h1 : (1 - t) ^ 2 ≤ 50 * ε / π := by
        nlinarith [sq_sqrt h0, sqrt_nonneg (50 * ε / π), ht.1, ht.2]
      have := (le_div_iff₀ pi_pos).1 h1
      rw [columnWay]
      linarith
    · exact columnStrand_mem_pullDomain (s := s) hε hε1 hl hlε hs₀.2 hs₀ε _ _ (htrue.symm ▸ ht)
        (Or.inl rfl)
  -- the exit goes on over the roof, the lower column under the floor
  have hroof : pulled ε (windowLine (!b) c 0 (Ici (5 + CapPiece.apexHeight 1)) A).1 =
      pulled ε (windowLine (!b) c 0 (Icc (5 + CapPiece.apexHeight 1) (25 * ε / c)) A).1 ∪
        inSlab (halfLine b (Ici 1) A).1 := by
    have hle : 5 + CapPiece.apexHeight 1 ≤ 25 * ε / c := by
      rw [le_div_iff₀ hc, show CapPiece.apexHeight 1 = 48 / 625 from rfl]
      linarith
    rw [← Icc_union_Ici_eq_Ici hle, windowLine, curveFigureOn_union, Prod.fst_sup]
    refine (pulled_union _ _).trans ?_
    exact congrArg _ (map_roof hε hε1 hl hlε b A)
  have hbelow : pulled ε (curveFigureOn (columnTimes s) (columnStrand (!b) false l s₀)
      (columnFraming (!b) false s₀) 1 Y').1 = inSlab (halfLine b (Iic 0) Y').1 ∪
        inSlab (ribbonPart c Ψ X P ν (b, .right) Y') := by
    conv_lhs => rw [hfalse]
    rw [curveFigureOn_union, Prod.fst_sup]
    refine (pulled_union _ _).trans ?_
    rw [pulled_of_mem (hcol false Y'), hP Y' b false]
    exact congrArg (fun S => S ∪ _) (map_floor hε hε1 hl hlε hsε hs₀.2 hs₀ε b Y')
  have habove : pulled ε (curveFigureOn (columnTimes s) (columnStrand (!b) true l s₀)
      (columnFraming (!b) true s₀) 1 Y).1 = inSlab (ribbonPart c Ψ X P ν (b, .left) Y) := by
    rw [htrue, pulled_of_mem (hcol true Y), hP Y b true]
    rfl
  have hmid : pulled ε (windowLoop (!b) c 0 capInside A).1 ∪
      pulled ε (windowLine (!b) c 0 (Icc (5 + CapPiece.apexHeight 1) (25 * ε / c)) A).1 =
      inSlab (⋃ col ∈ ({.pairLeft, .pairRight, .out, .fanLeft, .fanRight, .exit} :
        Finset CapRibbon), ribbonPart c Ψ X P ν (b, col) A) := by
    refine (pulled_union _ _).symm.trans ((pulled_of_mem hwin).trans
      (congrArg inSlab ((hX b).trans (iUnion₂_congr fun col hcol => ?_))))
    cases col <;> simp at hcol <;> rfl
  simp only [capPicture, Prod.fst_sup, sup_eq_union, union_empty, pulled_union]
  rw [show ((⋃ i : {i : Fin 4 // i ≠ 0}, apexInside i.1) ∪ ⋃ f, fieldInside f) = capInside from rfl,
    ← hc', hroof, hbelow, habove, halfPart, inSlab_union, inSlab_union, ← hmid]
  ac_rfl

/-! ### The coupons -/

/-- The square of a coupon in a window. -/
private def windowSquare (b : Bool) (c : ℝ) (k : CapCoupon) (q : unitSquare) : ℝ × ℝ × ℝ :=
  windowPlace b c 0 (affineSquare !₂[(windowRect k).1.1, (windowRect k).2.1]
    !₂[(windowRect k).1.2 - (windowRect k).1.1, 0]
    !₂[0, (windowRect k).2.2 - (windowRect k).2.1] q)

/-- The morphism of a coupon of a cap. -/
private def windowMorphism {Y Y' : C} (φ : (Y ⊗ A) ⊗ Y' ⟶ A) : CapCoupon → Arrow C
  | .pair => Arrow.mk (pairMorphism A)
  | .field => Arrow.mk ((α_ Y A Y').inv ≫ φ)
  | .fan => Arrow.mk (vertexMorphism A)
  | .edgeLeft | .edgeRight => Arrow.mk (edgeMorphism A)

/-- The coupons of a cap. -/
private theorem capPicture_snd (b : Bool) {Y Y' : C} (φ : (Y ⊗ A) ⊗ Y' ⟶ A) :
    (capPicture A b φ l s₀ s).2 =
      range fun k => (windowSquare b (l / 16) k, windowMorphism φ k) := by
  have hsq : ∀ k, windowSquare b (l / 16) k = fun q : unitSquare =>
      windowPlace b (l / 16) 0 (match k with
        | .pair => affineSquare (CapPiece.fieldCorner false) (CapPiece.fieldBase false)
            (CapPiece.fieldSide false) q
        | .field => affineSquare (CapPiece.fieldCorner true) (CapPiece.fieldBase true)
            (CapPiece.fieldSide true) q
        | .fan => affineSquare (apexCorner 1) (apexBase 1) (apexSide 1) q
        | .edgeLeft => affineSquare (apexCorner 2) (apexBase 2) (apexSide 2) q
        | .edgeRight => affineSquare (apexCorner 3) (apexBase 3) (apexSide 3) q) := fun k =>
    funext fun q => congrArg (windowPlace b (l / 16) 0) (by
      ext i
      cases k <;> fin_cases i <;>
        simp [affineSquare, windowRect, CapPiece.fieldCorner, CapPiece.fieldBase,
          CapPiece.fieldSide, apexCorner, apexBase, apexSide, CapPiece.place, CapPiece.apexWidth,
          CapPiece.apexHeight, edgeBottom] <;> norm_num)
  ext w
  simp only [capPicture, windowLoop, windowLine, Prod.snd_sup, curveFigureOn_snd, sup_eq_union,
    empty_union, mem_union, mem_insert_iff, mem_singleton_iff, mem_range]
  constructor
  · rintro (⟨⟨i, hi⟩, rfl⟩ | rfl | rfl)
    · fin_cases i
      · exact absurd rfl hi
      · exact ⟨.fan, by rw [hsq]; rfl⟩
      · exact ⟨.edgeLeft, by rw [hsq]; rfl⟩
      · exact ⟨.edgeRight, by rw [hsq]; rfl⟩
    · exact ⟨.field, by rw [hsq]; rfl⟩
    · exact ⟨.pair, by rw [hsq]; rfl⟩
  · rintro ⟨k, rfl⟩
    cases k <;> rw [hsq]
    · exact Or.inr (Or.inr rfl)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl ⟨⟨1, by decide⟩, rfl⟩
    · exact Or.inl ⟨⟨2, by decide⟩, rfl⟩
    · exact Or.inl ⟨⟨3, by decide⟩, rfl⟩

/-- A change of the height gives the same coupon. -/
private theorem isSameCoupon_comp_height {Z : Type*} (F : ℝ × ℝ → Z) {τ : ℝ → ℝ}
    (hτ : StrictMono τ) (hc : Continuous τ) (h0 : τ 0 = 0) (h1 : τ 1 = 1) :
    IsSameCoupon (fun q : unitSquare => F q)
      (fun q : unitSquare => F ((q : ℝ × ℝ).1, τ (q : ℝ × ℝ).2)) := by
  have hmaps : ∀ t ∈ Icc (0 : ℝ) 1, τ t ∈ Icc (0 : ℝ) 1 := fun t ht =>
    ⟨h0 ▸ hτ.monotone ht.1, h1 ▸ hτ.monotone ht.2⟩
  set R : unitSquare → unitSquare := fun q =>
    ⟨((q : ℝ × ℝ).1, τ (q : ℝ × ℝ).2), q.2.1, hmaps _ q.2.2⟩
  have hRb : Function.Bijective R := by
    refine ⟨fun q q' e => ?_, fun q => ?_⟩
    · obtain ⟨e1, e2⟩ := Prod.mk.inj (congrArg Subtype.val e)
      exact Subtype.ext (Prod.ext e1 (hτ.injective e2))
    · obtain ⟨t, ht, e⟩ := intermediate_value_Icc zero_le_one hc.continuousOn
        (show (q : ℝ × ℝ).2 ∈ Icc (τ 0) (τ 1) by rw [h0, h1]; exact q.2.2)
      exact ⟨⟨((q : ℝ × ℝ).1, t), q.2.1, ht⟩, Subtype.ext (Prod.ext rfl e)⟩
  have hRc : Continuous R := by fun_prop
  have : CompactSpace unitSquare := isCompact_iff_compactSpace.1 (isCompact_Icc.prod isCompact_Icc)
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective R hRb) hRc, fun _ => rfl,
    fun q => ⟨⟨fun h => hτ.injective (h.trans h0.symm), fun h => (congrArg τ h).trans h0⟩,
      ⟨fun h => hτ.injective (h.trans h1.symm), fun h => (congrArg τ h).trans h1⟩⟩,
    fun _ _ _ _ h => h⟩

variable {Q : Option FieldsCoupon → ℝ → ℝ}

/-- **A coupon of a window under the pull.** -/
private theorem windowSquare_isSameCoupon (hε : 0 < ε) (hε1 : ε ≤ 1 / 1000) (hl : 0 < l)
    (hlε : l ≤ ε / 64) (hΨ : IsFieldClock ε (l / 16) s Ψ)
    (hQ : ∀ k, EqOn (Q k) (boxPlace (l / 16) δ k) (Icc 0 1)) (b : Bool) (k : CapCoupon) :
    IsSameCoupon (valleyPull ε ∘ windowSquare (!b) (l / 16) k)
      (unitSquare.domRestrict (placedSquare Q (fieldBoxLevel Ψ) (some (b, k)))) := by
  obtain ⟨r1, r2, r3⟩ := windowRect_bounds k
  obtain ⟨hy, hy0, hy1, hu, h0, h1⟩ : (windowRect k).2.1 < (windowRect k).2.2 ∧
      0 ≤ (windowRect k).2.1 ∧ (windowRect k).2.2 ≤ 6 ∧ k.rect.2.1 < k.rect.2.2 ∧
      Ψ (boxClock (some (b, k))) k.rect.2.1 = windowLevel ε (l / 16) (windowRect k).2.1 ∧
      Ψ (boxClock (some (b, k))) k.rect.2.2 = windowLevel ε (l / 16) (windowRect k).2.2 := by
    cases k <;> simp only [windowRect, CapCoupon.rect, boxClock, edgeBottom] <;>
      refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
    exacts [hΨ.pair, hΨ.field, hΨ.fan, hΨ.leftEdge, hΨ.rightEdge]
  have e := windowBox_isSameCoupon hε hε1 hl hlε hΨ b (boxClock (some (b, k))) r2 r1.le r3.le hy
    hy0 hy1 hu h0 h1
  rw [show unitSquare.domRestrict (placedSquare Q (fieldBoxLevel Ψ) (some (b, k))) =
      fun q : unitSquare => ((1 / 2 : ℝ), boxPlace (l / 16) δ (some (b, k)) (q : ℝ × ℝ).1,
        fieldBoxLevel Ψ (some (b, k)) (q : ℝ × ℝ).2) from
    funext fun q => Prod.ext rfl (Prod.ext (hQ (some (b, k)) q.2.1) rfl)]
  exact e

/-- **The coupon across the glued disc under the pull.** -/
private theorem handleSquare_isSameCoupon (hε : 0 < ε) (hε1 : ε ≤ 1 / 1000) (hs : 0 < s)
    (hsε : s ≤ ε / 4000) (hδ : 0 < δ) (hδε : δ ≤ ε / 32) (hΨ : IsFieldClock ε (l / 16) s Ψ)
    (hQ : ∀ k, EqOn (Q k) (boxPlace (l / 16) δ k) (Icc 0 1)) :
    IsSameCoupon (valleyPull ε ∘ handleSquare s δ)
      (unitSquare.domRestrict (placedSquare Q (fieldBoxLevel Ψ) none)) := by
  have hπ := pi_lt_d2
  set F : ℝ × ℝ → ℝ × ℝ × ℝ := fun q =>
    (1 / 2, handleSide δ q.1, columnLevel ε (ε / 4 + π * (s * (2 * q.2 - 1)) / 2))
  set τ : ℝ → ℝ := fun t => (((Ψ false (-7 + t) - 1 / 2) * (50 * ε) - ε / 4) / (π * s / 2) + 1) / 2
  have hτm : StrictMono τ := fun t t' h => by
    have := strictMono_of_deriv_pos (hΨ.rising false) (show -7 + t < -7 + t' by linarith)
    simp only [τ]
    gcongr
  have hτc : Continuous τ := by
    have := (hΨ.smooth false).continuous
    fun_prop
  have hπs : π * s / 2 ≠ 0 := by positivity
  have h0 : τ 0 = 0 := by
    simp only [τ, add_zero, hΨ.handle.1, columnLevel]
    field_simp
    ring
  have h1 : τ 1 = 1 := by
    simp only [τ, show (-7 : ℝ) + 1 = -6 by norm_num, hΨ.handle.2, columnLevel]
    field_simp
    ring
  convert isSameCoupon_comp_height F hτm hτc h0 h1 using 1
  · funext q
    obtain ⟨⟨a0, a1⟩, b0, b1⟩ := q.2
    have hv : |π * (s * (2 * (q : ℝ × ℝ).2 - 1)) / 2| ≤ ε / 960 := by
      rw [abs_le]
      constructor <;> nlinarith [mul_pos pi_pos hs]
    have ha : |δ * ((q : ℝ × ℝ).1 - 1 / 2) / 16| ≤ ε / 960 := by
      rw [abs_le]
      constructor <;> nlinarith
    show valleyPull ε (π / 2 + π * (s * (2 * (q : ℝ × ℝ).2 - 1)) / 2,
      δ * ((q : ℝ × ℝ).1 - 1 / 2) / 16, 0) = _
    rw [valleyPull_middleSquare hε hε1 hv ha, columnUndo_mk]
    simp only [F, handleSide, mul_zero, zero_add]
    congr 3
    · ring
    · ring
  · funext q
    refine Prod.ext rfl (Prod.ext (hQ none q.2.1) ?_)
    show Ψ false (-7 + (-6 - -7) * (q : ℝ × ℝ).2) = columnLevel ε _
    rw [show (-6 - -7 : ℝ) = 1 by norm_num, one_mul]
    simp only [τ, columnLevel]
    field_simp
    ring

variable [RightRigidCategory C] {U V U' V' : C}

/-- The ribbons of a diagram of the placement are those of the two halves. -/
private theorem strandFigure_ofShape {c : ℝ} {h : (U'ᘁ : C) ⟶ U} {f : (U ⊗ A) ⊗ V ⟶ A}
    {g : (U' ⊗ A) ⊗ V' ⟶ A} {Z : Option FieldsCoupon → ℝ → ℝ}
    (d : Diagram (boundary (up V ⊗ up V')) (boundary (up A ⊗ up A)))
    (hd : d.shape = ⟨fieldsColumnGraph, fieldsColumnColouring A h f g,
      fun r => fieldRibbon c Ψ X P (ribbonAt r), fun r => fieldsFraming ν (ribbonAt r),
      fun a => placedSquare Q Z (couponAt a)⟩) :
    (d.ofShape _ hd).strandFigure =
      halfPart c Ψ X P ν false A U V ∪ halfPart c Ψ X P ν true A U' V' := by
  have e : (d.ofShape _ hd).strandFigure =
      ⋃ r : FieldsRibbon, ribbonPart c Ψ X P ν r (fieldsColour A U V U' V' r) := by
    rw [← ribbonAt.surjective.iUnion_comp]
    ext z
    simp only [mem_iUnion, ribbonPart, curveFigureOn, mem_ofPred_eq, mul_one]
    have : ∀ r, outward (fieldsColumnGraph.dir r) = 1 := fun r => rfl
    simp [Diagram.strandFigure, Diagram.ofShape, fieldsColumnColouring, this]
    rfl
  rw [e]
  ext z
  simp only [halfPart, mem_union, mem_iUnion, Finset.mem_insert, Finset.mem_singleton, exists_prop,
    or_and_right, exists_or, exists_eq_left]
  constructor
  · rintro ⟨⟨_ | _, col⟩, hz⟩ <;> cases col <;> simp only [fieldsColour] at hz <;> simp only [hz,
      true_or, or_true]
  · rintro ((((hz | hz | hz | hz | hz | hz) | hz) | hz) |
      (((hz | hz | hz | hz | hz | hz) | hz) | hz))
    all_goals exact ⟨_, hz⟩

end Horseshoe

open Horseshoe

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} (hθ : TensorCat.IsRibbon θ) {A : C} [FrobeniusObj A]

/-- **The drawing of the picture of a sheet that is cut.** -/
theorem exists_fieldDrawing (hμΔ : ComonObj.comul (X := A) ≫ MonObj.mul = 𝟙 A)
    {ε l s₀ s δ : ℝ} (hε : 0 < ε)
    (hε1 : ε ≤ 1 / 1000) (hl : 0 < l) (hlε : l ≤ ε / 64) (hs : 0 < s) (hsε : s ≤ ε / 4000)
    (hδ : 0 < δ) (hδε : δ ≤ ε / 32) (hs₀ : s₀ ∈ Ioo (1 - √(1 - s)) 1)
    (hs₀ε : (1 - s₀) ^ 2 ≤ ε / 256) {U V U' V' : C} (e : U ≅ (U'ᘁ : C)) (φ : bulkFields k A U V)
    (φ' : bulkFields k A U' V') (c : k) :
    letI := handlePairing θ e
    ∃ d : Diagram (boundary (up V ⊗ up V')) (boundary (up A ⊗ up A)),
      (∀ a, ∀ q ∈ unitSquare, (d.plaque a q).1 = 1 / 2 ∧
        ∃ t : ℝ, 0 < t ∧ fderiv ℝ (d.plaque a) q (0, 1) = (0, 0, t)) ∧
      d.presentedVal hθ (isCentred_boundary _) (isCentred_boundary _) =
        c • ((rowEval (up V ⊗ up V')).hom ≫
          fieldArch A (bulkFieldsEquivCentral k U V φ).1 (bulkFieldsEquivCentral k U' V' φ').1 ≫
          (rowEval (up A ⊗ up A)).inv) ∧
      IsColumnDrawing ε (valleyPull ε) (fieldPicture A φ.1 φ'.1 (c • e.inv) l s₀ s δ) d := by
  let := handlePairing θ e
  obtain ⟨Ψ, hΨ⟩ := exists_fieldClock hε hε1 (c := l / 16) (by positivity) (by linarith) hs hsε
  obtain ⟨X, hX, hXfig⟩ := exists_windowTrack hε hε1 hl hlε hΨ A
  obtain ⟨P, ν, hP, hPfig⟩ :=
    exists_columnTrack.{v, u} hε hε1 hl hlε hs hsε hδ hδε hs₀ hs₀ε hΨ
  obtain ⟨Q, hQ⟩ := exists_boxSides (c := l / 16) (δ := δ) (by positivity) (by linarith) hδ
    (by linarith)
  have hF := isFramedPlacement_field (c := l / 16) hε hε1 (by positivity) (by linarith) hΨ hX hP hδ
    (by linarith) hQ
  have hη : (TensorCat.twistedPairing θ U').coevaluation' ≫ (c • e.inv) ▷ U' = c • η_ U U' := by
    rw [MonoidalLinear.smul_whiskerRight, Linear.comp_smul]
    rfl
  obtain ⟨d, hd, hval⟩ := exists_framedPlacementDiagram A φ.1 φ'.1 hθ hη hμΔ φ.2.2 φ'.2.2 hF
  refine ⟨d.ofShape _ hd, fun a q hq => ⟨rfl, ?_⟩, ?_, ?_⟩
  · refine ⟨_, (hF.box_rising (couponAt a) q.2 hq.2).2, ?_⟩
    have h1 : HasFDerivAt (placedSquare Q (fieldBoxLevel Ψ) (couponAt a))
        ((0 : ℝ × ℝ →L[ℝ] ℝ).prod
          ((deriv (Q (couponAt a)) q.1 • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
            (deriv (fieldBoxLevel Ψ (couponAt a)) q.2 • ContinuousLinearMap.snd ℝ ℝ ℝ))) q :=
      (hasFDerivAt_const _ _).prodMk
        ((((hF.box_smooth _).1.differentiable (by simp) q.1).hasDerivAt.comp_hasFDerivAt q
            hasFDerivAt_fst).prodMk
          (((hF.box_smooth _).2.differentiable (by simp) q.2).hasDerivAt.comp_hasFDerivAt q
            hasFDerivAt_snd))
    show fderiv ℝ (placedSquare Q (fieldBoxLevel Ψ) (couponAt a)) q (0, 1) = _
    rw [h1.fderiv]
    simp
  · rw [Diagram.ofShape_eq d _ hd, hval, bareField_eq_bulkFieldsEquivCentral,
      bareField_eq_bulkFieldsEquivCentral]
    rfl
  have hdom := fieldPicture_domain (A := A) (δ := δ) (s := s) hε hε1 hl hlε hs₀.2
    (abs_le.2 ⟨by linarith, by linarith⟩) (abs_le.2 ⟨by linarith, by linarith⟩) φ.1 φ'.1 (c • e.inv)
  -- each coupon of the column with one of the picture
  let pic : Option FieldsCoupon → (unitSquare → ℝ × ℝ × ℝ) × Arrow C
    | none => (handleSquare s δ, Arrow.mk (c • e.inv))
    | some (false, k) => (windowSquare true (l / 16) k, windowMorphism φ.1 k)
    | some (true, k) => (windowSquare false (l / 16) k, windowMorphism φ'.1 k)
  have hpic : (fieldPicture A φ.1 φ'.1 (c • e.inv) l s₀ s δ).2 = range pic := by
    simp only [fieldPicture, Prod.snd_sup, sup_eq_union, capPicture_snd]
    ext w
    simp only [mem_union, mem_range, mem_singleton_iff]
    constructor
    · rintro ((⟨k, rfl⟩ | ⟨k, rfl⟩) | rfl)
      exacts [⟨some (false, k), rfl⟩, ⟨some (true, k), rfl⟩, ⟨none, rfl⟩]
    · rintro ⟨_ | ⟨_ | _, k⟩, rfl⟩
      exacts [Or.inr rfl, Or.inl (Or.inl ⟨k, rfl⟩), Or.inl (Or.inr ⟨k, rfl⟩)]
  have hsame : ∀ a : Fin 11, (pic (couponAt a)).2 =
      Arrow.mk ((fieldsColumnColouring A (c • e.inv) φ.1 φ'.1).coupon a) ∧
      IsSameCoupon (valleyPull ε ∘ (pic (couponAt a)).1)
        (unitSquare.domRestrict (placedSquare Q (fieldBoxLevel Ψ) (couponAt a))) := by
    intro a
    obtain ⟨o, rfl⟩ := couponAt.symm.surjective a
    rw [Equiv.apply_symm_apply]
    rcases o with _ | ⟨_ | _, k⟩
    · exact ⟨rfl, handleSquare_isSameCoupon hε hε1 hs hsε hδ hδε hΨ fun k => (hQ k).2.2⟩
    · refine ⟨?_, windowSquare_isSameCoupon hε hε1 hl hlε hΨ (fun k => (hQ k).2.2) false k⟩
      cases k <;> first
        | rfl
        | exact vertexMorphism_eq_fan
    · refine ⟨?_, windowSquare_isSameCoupon hε hε1 hl hlε hΨ (fun k => (hQ k).2.2) true k⟩
      cases k <;> first
        | rfl
        | exact vertexMorphism_eq_fan
  refine ⟨hdom.1, hdom.2.1, hdom.2.2, ?_, ?_, ?_⟩
  · have hcap := pulled_capPicture hε hε1 hl hlε hs hsε hs₀ hs₀ε hXfig
      (fun Y b above => hPfig C Y b above)
    show inSlab (_ ∪ Diagram.strandFigure (d.ofShape _ hd) ∪ _) =
      pulled ε (((capPicture A true φ.1 l s₀ s).1 ∪ (capPicture A false φ'.1 l s₀ s).1) ∪ ∅)
    rw [union_empty, pulled_union,
      show pulled ε (capPicture A true φ.1 l s₀ s).1 = _ from hcap false φ.1]
    refine Eq.trans ?_ (congrArg _ (hcap true φ'.1).symm)
    rw [strandFigure_ofShape d hd, inSlab_union, inSlab_union, inSlab_union,
      show inSlab ((boundary (up V ⊗ up V')).cylinder.map (DGGPR.Spanning.shift (-1))).1 = _
        from (cylinder_pair V V').1,
      show inSlab ((boundary (up A ⊗ up A)).cylinder.map (DGGPR.Spanning.shift 1)).1 = _
        from (cylinder_pair A A).2]
    change inSlab _ ∪ _ ∪ inSlab _ = _
    rw [inSlab_union, inSlab_union]
    ac_rfl
  · rintro _ ⟨a, rfl⟩
    exact ⟨_, hpic.symm ▸ mem_range_self (couponAt a), hsame a⟩
  · intro w' hw'
    rw [hpic] at hw'
    obtain ⟨o, rfl⟩ := hw'
    obtain ⟨a, rfl⟩ := couponAt.surjective o
    exact ⟨_, mem_range_self a, hsame a⟩

end DefectTQFT.FRS

end
