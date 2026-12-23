/-
The coupons of a glued filling of a cut sheet inside the tube.
-/
import Canon.DefectTQFT.Proofs.FRS.Factorisation.CircleColumn.CouponSides
import Canon.DefectTQFT.Proofs.FRS.Factorisation.CircleColumn.Handle
import Canon.DefectTQFT.Proofs.FRS.Factorisation.CircleTube.Pictures
import Canon.DefectTQFT.Proofs.FRS.Factorisation.CircleTube.SiteCoupons
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.CapFill

/-!
# The coupons of a glued filling inside the tube

The figures in the caps of a cut have one coupon at each upper site and two at the field, with
the morphisms of the picture of a sheet that is cut.  The fold puts their squares in the windows
of this picture and the squares across the glued discs on the two arcs of the core.  The other
coupons are outside the tube.

Everything here is a helper for the factorisation of the correlators.

## Main results

* `DefectTQFT.FRS.BandFill.IsCap.capPicture_coupons`: the coupons of the figures in the caps.
* `DefectTQFT.FRS.capCoupons_inside`: the coupons in the tube are those of the picture.
-/

open CategoryTheory MonoidalCategory DGGPR RibbonGraphB Set Manifold Real

noncomputable section

universe w v u

namespace DefectTQFT.FRS

open Net (Plane)

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A}
  {f : ℝ × ℝ × ℝ → X.carrier} {ε : ℝ} {hf : IsCircleCollar X f ε} {D : Double X}
  {i j i' j' : C} {φ : bulkFields k A i j} {φ' : bulkFields k A i' j'}
  {B : BandLayout hf D} {Y : CircleCut X f ε i j i' j' φ φ'}

omit [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] [RightRigidCategory C] in
/-- The coupons of the picture of a cap. -/
theorem capPicture_snd (b : Bool) {U V : C} (χ : (U ⊗ A) ⊗ V ⟶ A) (l s₀ s : ℝ) :
    (capPicture A b χ l s₀ s).2 =
      (range fun i : {i : Fin 4 // i ≠ 0} => siteCoupon A b (l / 16) 0 i.1) ∪
        range fun field : Bool => ((fun q : unitSquare => windowPlace b (l / 16) 0
          (affineSquare (CapPiece.fieldCorner field) (CapPiece.fieldBase field)
            (CapPiece.fieldSide field) q)),
          if field then Arrow.mk ((α_ U A V).inv ≫ χ) else Arrow.mk (pairMorphism A)) := by
  rw [Bool.range_eq, pair_comm]
  show (∅ ∪ ∅) ∪ ∅ ∪ ∅ ∪ ∅ ∪ _ = _
  simp only [union_self, empty_union, if_true, Bool.false_eq_true, if_false]

omit [RightRigidCategory C] in
/-- The morphism of the field at a new insertion. -/
theorem CircleCut.bulkField_morphism_new (Y : CircleCut X f ε i j i' j' φ φ') :
    (CouponKind.bulkField (Y.bulkEquiv (Sum.inr true)) : CouponKind Y.sheet).morphism =
        Arrow.mk ((α_ i A j).inv ≫ φ.1) ∧
      (CouponKind.bulkField (Y.bulkEquiv (Sum.inr false)) : CouponKind Y.sheet).morphism =
        Arrow.mk ((α_ i' A j').inv ≫ φ'.1) := by
  obtain ⟨h1, h2, h3⟩ := Y.upper_field
  obtain ⟨h4, h5, h6⟩ := Y.lower_field
  exact ⟨arrow_reassoc h1 h2 h3, arrow_reassoc h4 h5 h6⟩

namespace BandFill.IsCap

variable {hc : range B.collar.map ⊆ (B.cutPart Y).toPart.source} {F : BandFill B (B.cutPart Y) hc}
  {l : ℝ} {n : F.Inner ≃ Bool × Fin 4} (hF : F.IsCap l n)

include hF

omit [RightRigidCategory C] in
/-- The morphism at an upper site. -/
theorem morph_site {m : F.Inner} (h0 : (n m).2 ≠ 0) (d : (F.piece m).part.Coupon) :
    (F.piece m).part.morph d = siteMorphism A (n m).2 :=
  F.morph_site_of_isEmpty (hF.isEmpty_inner m h0) (by rw [hF.marks_eq, if_neg h0]) (hF.out_eq m) d

omit [RightRigidCategory C] in
/-- Every square is in the window of its cap. -/
theorem exists_square (m : F.Inner) (d : (F.piece m).part.Coupon) :
    ∃ x : unitSquare → Plane, ∀ q, x q ∈ CapPiece.box ∧
      (F.piece m).part.plaque d q = Y.capFrame l (n m).1 (x q) := by
  by_cases h0 : (n m).2 = 0
  · obtain ⟨field, -, hpl⟩ := hF.plaque_field m h0 d
    exact ⟨_, fun q => ⟨(affineSquare_mem_box q.2).2 field, hpl q q.2⟩⟩
  · exact ⟨_, fun q => ⟨(affineSquare_mem_box q.2).1 (n m).2,
      (hF.plaque_eq m h0 d q q.2).trans (by rw [← affineSquare_apex])⟩⟩

omit [RightRigidCategory C] in
/-- **The coupons of the figures in the caps** are those of the two pictures. -/
theorem capPicture_coupons (hl : 0 < l) (hl' : l ≤ 1 / 32) (s₀ s : ℝ) :
    (capPicture A true φ.1 l s₀ s ⊔ capPicture A false φ'.1 l s₀ s).2 =
      {w | ∃ m d, ∃ x : unitSquare → Plane, (∀ q : unitSquare, x q ∈ CapPiece.box ∧
          (F.piece m).part.plaque d q = Y.capFrame l (n m).1 (x q)) ∧
        w = ((fun q => windowPlace (n m).1 (l / 16) 0 (x q)), (F.piece m).part.morph d)} := by
  set pl : Bool → Y.sheet.Bulk := fun b => Y.bulkEquiv (Sum.inr b)
  set κ : Bool → Bool → Arrow C := fun b field =>
    ((if field then .bulkField (pl b) else .pair (pl b)) : CouponKind Y.sheet).morphism with hκ
  set pic : Bool → Set ((unitSquare → ℝ × ℝ × ℝ) × Arrow C) := fun b =>
    (range fun i : {i : Fin 4 // i ≠ 0} => siteCoupon A b (l / 16) 0 i.1) ∪
      range fun field : Bool => ((fun q : unitSquare => windowPlace b (l / 16) 0
        (affineSquare (CapPiece.fieldCorner field) (CapPiece.fieldBase field)
          (CapPiece.fieldSide field) q)), κ b field) with hpic
  have hunion : (capPicture A true φ.1 l s₀ s ⊔ capPicture A false φ'.1 l s₀ s).2 =
      pic true ∪ pic false := by
    obtain ⟨h1, h2⟩ := Y.bulkField_morphism_new
    show (capPicture A true φ.1 l s₀ s).2 ∪ (capPicture A false φ'.1 l s₀ s).2 = _
    rw [capPicture_snd, capPicture_snd]
    simp only [hpic, hκ]
    congr <;> funext field <;> cases field <;>
      simp [pl, h1, h2] <;> rfl
  have huniq : ∀ {b : Bool} {x y : unitSquare → Plane},
      (∀ q, x q ∈ CapPiece.box) → (∀ q, y q ∈ CapPiece.box) →
      (∀ q, Y.capFrame l b (x q) = Y.capFrame l b (y q)) → x = y := fun hx hy h =>
    funext fun q => ((Y.capFrame_eq_iff hf.width.1 hl hl' (hx q) (hy q)).1 (h q)).2
  rw [hunion]
  ext w
  constructor
  · intro hw
    obtain ⟨b, hb⟩ : ∃ b, w ∈ pic b := by
      rcases hw with hw | hw
      exacts [⟨true, hw⟩, ⟨false, hw⟩]
    rcases hb with ⟨⟨i, hi⟩, rfl⟩ | ⟨field, rfl⟩
    · obtain ⟨m, hm⟩ := n.surjective (b, i)
      have h0 : (n m).2 ≠ 0 := by rw [hm]; exact hi
      obtain ⟨d, -⟩ := (F.piece m).part.slot_leg ⟨0, (F.star m).pos⟩
      refine ⟨m, d, fun q => affineSquare (apexCorner i) (apexBase i) (apexSide i) q,
        fun q => ⟨(affineSquare_mem_box q.2).1 i, ?_⟩, ?_⟩
      · rw [hF.plaque_eq m h0 d q q.2, ← affineSquare_apex, hm]
      · rw [hF.morph_site h0 d, hm]
        rfl
    · obtain ⟨m, hm⟩ := n.surjective (b, 0)
      have h0 : (n m).2 = 0 := by rw [hm]
      have hb : pl b ∈ F.marks m := by
        rw [hF.marks_eq, if_pos h0, hm]
        rfl
      obtain ⟨d, hd⟩ : ∃ d, (F.piece m).part.kind d =
          if field then .bulkField (pl b) else .pair (pl b) := by
        cases field
        exacts [((F.piece m).pair _ hb).exists, ((F.piece m).bulkField _ hb).exists]
      obtain ⟨field', hkind, hpl⟩ := hF.plaque_field m h0 d
      obtain rfl : field' = field := by
        rw [hd] at hkind
        cases field <;> cases field' <;> first | rfl | simp at hkind
      refine ⟨m, d, _, fun q => ⟨(affineSquare_mem_box q.2).2 field', hpl q q.2⟩, ?_⟩
      rw [((F.piece m).shapes d).2.2, hd, hm]
  · rintro ⟨m, d, x, hx, rfl⟩
    obtain ⟨b, hb⟩ : ∃ b, (n m).1 = b := ⟨_, rfl⟩
    have hmem : ((fun q => windowPlace b (l / 16) 0 (x q)), (F.piece m).part.morph d) ∈ pic b := by
      rw [hb] at hx
      by_cases h0 : (n m).2 = 0
      · obtain ⟨field, hkind, hpl⟩ := hF.plaque_field m h0 d
        refine Or.inr ⟨field, Prod.ext ?_ ?_⟩
        · obtain rfl := huniq (fun q => (hx q).1) (fun q => (affineSquare_mem_box q.2).2 field)
            fun q => (hx q).2.symm.trans (by rw [hpl q q.2, hb])
          rfl
        · show κ b field = _
          rw [((F.piece m).shapes d).2.2, hkind, hb]
      · refine Or.inl ⟨⟨_, h0⟩, Prod.ext ?_ (hF.morph_site h0 d).symm⟩
        obtain rfl := huniq (fun q => (hx q).1) (fun q => (affineSquare_mem_box q.2).1 (n m).2)
          fun q => (hx q).2.symm.trans (by rw [hF.plaque_eq m h0 d q q.2, ← affineSquare_apex, hb])
        rfl
    rw [hb]
    cases b
    exacts [Or.inr hmem, Or.inl hmem]

end BandFill.IsCap

variable {M : DecoratedCobordism DecoratedSurface.empty D.surface}
  {e : M.toBordismB.carrier → X.carrier × ℝ} {τ : Circle × ℂ → M.toBordismB.carrier}
  {g : ∀ s, (B.layout.piece s).part.Inner → ℝ → X.carrier × ℝ}
  {ν : ∀ s, (B.layout.piece s).part.Inner → ℝ → EuclideanSpace ℝ (Fin 2) × ℝ}
  (h : ∀ s, (B.layout.piece s).part.IsDrawn D B.chart B.domain (g s) (ν s))
  (Y : CircleCut X f ε i j i' j' φ φ') {D' : Double Y.sheet}

/-- **The coupons of a glued filling in the tube are those of the picture.** -/
theorem capCoupons_inside (he : D.IsConnectingManifold M.toBordismB e)
    (hτ : ∀ p, e (τ p) = circlePoint f B.width D.height p)
    (hw : B.width ≤ ε) (hP : (Y.sheetPart hf).toSheetPatch.Matches D D')
    {hc : range B.collar.map ⊆ (B.cutPart Y).toPart.source} (F : BandFill B (B.cutPart Y) hc)
    (T : F.splice.NewDrawing D') {l : ℝ} (hl : 0 < l) (hl' : l ≤ 1 / 32)
    {n : F.Inner ≃ Bool × Fin 4} (hF : F.IsCap l n)
    {M' : DecoratedCobordism DecoratedSurface.empty D'.surface}
    {e' : M'.toBordismB.carrier → Y.sheet.carrier × ℝ}
    (hh : ∀ x ∉ f '' equator, D'.height (Y.rest x) = D.height x)
    (hMc : (fun w => (e' ∘ w.1, w.2)) '' M'.graph.figure.2 =
      (F.splice.splicedNetwork ((Y.sheetPart hf).matches_restrict _ _ _ _ hP)
        B.chart_apart B.isFieldChart (B.chart_mapsTo_cutPart Y) (fun s _ => h s) T).couponFigure)
    {θ : 𝟭 C ≅ 𝟭 C} {e₁ : i ≅ i'ᘁ} {e₂ : j ≅ j'ᘁ} {P : ArcPairs D'.surface}
    {glue : D'.surface.surface.carrier → D.surface.surface.carrier}
    (hH : Y.IsFoldedData θ e₁ e₂ D D' P glue)
    {d : ℝ} (hv : ∀ σ ∈ Icc 0 d, ∀ y, (∃ b, ∃ p ∈ hemisphere b, (D'.incl y).1 = Y.cap b p) →
      e' (M'.toBordismB.outCollar (halfLineMk σ, y)) = ((D'.incl y).1, (1 - σ) * (D'.incl y).2))
    (Sg : RT.TubeSurgery M.toBordismB τ) {s₀ s δ : ℝ} (hs : s ∈ Ioo (0 : ℝ) (1 / 4)) (hsd : s ≤ d)
    (hδ : δ ∈ Ioo (0 : ℝ) 1) :
    let g' := CircleColumn.foldGlue (Y.narrow hf B.width_pos hw) D D' e Sg e'
    {w ∈ (BordismFigure.map g' M'.graph.figure).2 ∪ {w | ∃ n, w.2 = Arrow.mk (P.coupon n) ∧
        IsSameCoupon (P.absorbedSquare M' g' s δ n) w.1} | ∀ q, w.1 q ∈ tubeBall Sg 1} =
      {w ∈ (Figure.image (𝓡∂ (2 + 1)) (tubePlace Sg)
        (fieldPicture A φ.1 φ'.1 ((TensorCat.ribbonScalarDim k θ i)⁻¹ • e₁.inv) l s₀ s δ ⊔
          (∅, {((fun q : unitSquare => ((3 * π / 2 - π * (s * (2 * (q : ℝ × ℝ).2 - 1)) / 2,
              δ * ((q : ℝ × ℝ).1 - 1 / 2) / 16, 0) : ℝ × ℝ × ℝ)),
            Arrow.mk ((TensorCat.ribbonScalarDim k θ j)⁻¹ • e₂.inv))}))).2 |
        ∀ q, w.1 q ∈ tubeBall Sg 1} := by
  intro g'
  have hfw := hf.narrow B.width_pos hw
  have hPY := (Y.sheetPart hf).matches_restrict B.outside B.isOpen_outside
    B.boundary_subset_outside B.bulkPt_mem_outside hP
  have hcaps := hF.capPicture_coupons hl hl' s₀ s
  have hplace : ∀ {b : Bool} {x : Plane} {z : M'.toBordismB.carrier}, x ∈ CapPiece.box →
      e' z = (Y.capFrame l b x, 0) → g' z = tubePlace Sg (windowPlace b (l / 16) 0 x) := by
    intro b x z ⟨⟨h1, h2⟩, h3, h4⟩ hz
    have hsmall : l ^ 2 * (x 0 ^ 2 + x 1 ^ 2) ≤ 3 / 4 :=
      calc l ^ 2 * (x 0 ^ 2 + x 1 ^ 2) ≤ (1 / 32) ^ 2 * (x 0 ^ 2 + x 1 ^ 2) := by gcongr
        _ ≤ 3 / 4 := by nlinarith
    refine (CircleColumn.foldGlue_capFrame (Y := Y.narrow hf B.width_pos hw) (u := 0) hfw he hτ
      hsmall (by norm_num) (hz.trans (Prod.ext rfl (zero_mul _).symm))).trans ?_
    refine congrArg Sg.newTube (Prod.ext ?_ ?_)
    · cases b <;> simp [CircleFold.axisTurn, windowPlace, capAngle]
    · apply Complex.ext <;> simp [windowPlace] <;> ring
  obtain ⟨hnum, -, hc₁, hc₂, -⟩ := id hH
  have hsquare : ∀ m : Fin P.num, P.absorbedSquare M' g' s δ m = fun q : unitSquare =>
      tubePlace Sg (CircleColumn.handleAngle m (s * (2 * (q : ℝ × ℝ).2 - 1)),
        δ * ((q : ℝ × ℝ).1 - 1 / 2) / 16, 0) := fun m => funext fun q =>
    (CircleColumn.foldGlue_absorbedSquare (Y := Y.narrow hf B.width_pos hw) hfw he hτ
      (hH.narrow hf B.width_pos hw) hv m hs.1.le hsd (by linarith [hs.2]) ⟨hδ.1.le, hδ.2.le⟩
      q).trans (congrArg Sg.newTube (Prod.ext rfl (Complex.ext (by simp) (by simp))))
  ext w
  simp only [mem_ofPred_eq, and_congr_left_iff]
  intro hin
  constructor
  · rintro (⟨w', hw', rfl⟩ | ⟨m, hm, hsame⟩)
    · rcases F.couponFigure_pieces h hPY (B.chart_mapsTo_cutPart Y) T
        (hMc.subset (mem_image_of_mem _ hw')) with ⟨w₀, hw₀, hmove⟩ | ⟨m, c, hmor, ρ, hρ, hρ'⟩
      · exact absurd (hin ⟨(0, 0), ⟨le_rfl, zero_le_one⟩, le_rfl, zero_le_one⟩)
          (B.foldGlue_notMem_tubeBall_of_outer Y hw he hτ hh hw₀
            (congrFun (congrArg Prod.fst hmove) _).symm)
      · obtain ⟨x, hx⟩ := hF.exists_square m c
        refine ⟨((fun q => windowPlace (n m).1 (l / 16) 0 (x q)), _),
          Or.inl (Or.inl (hcaps.ge ⟨m, c, x, hx, rfl⟩)), hmor, ρ, fun q => ?_, hρ'⟩
        exact hplace (hx (ρ q)).1 ((hρ q).trans (Prod.ext (hx (ρ q)).2 rfl))
    · rw [hsquare m] at hsame
      obtain rfl | rfl : m = Fin.cast hnum.symm 0 ∨ m = Fin.cast hnum.symm 1 := by
        rcases m with ⟨m, hm⟩
        rcases m with _ | _ | m
        exacts [Or.inl rfl, Or.inr rfl, absurd hm (by omega)]
      · exact ⟨_, Or.inl (Or.inr rfl), hm.trans hc₁, hsame⟩
      · exact ⟨_, Or.inr rfl, hm.trans hc₂, hsame⟩
  · rintro ⟨w₀, hw₀, hw2, hsame⟩
    rcases hw₀ with (hw₀ | rfl) | rfl
    · obtain ⟨m, c, x, hx, rfl⟩ := hcaps.subset hw₀
      obtain ⟨ρ, hρ, hρ'⟩ := hsame
      obtain ⟨w', hw', he'⟩ : ((fun q => ((F.piece m).part.plaque c (ρ q), (0 : ℝ))), w.2) ∈
          (fun w => (e' ∘ w.1, w.2)) '' M'.graph.figure.2 := by
        rw [hMc, F.couponFigure_spliced h hPY (B.chart_mapsTo_cutPart Y) T]
        exact Or.inr ⟨some m, c, hw2, ρ, fun _ => rfl, hρ'⟩
      obtain ⟨he₁, he₂⟩ := Prod.ext_iff.1 he'
      refine Or.inl ⟨w', hw', Prod.ext (funext fun q => ?_) he₂⟩
      rw [hρ q]
      exact hplace (hx (ρ q)).1 ((congrFun he₁ q).trans (Prod.ext (hx (ρ q)).2 rfl))
    · exact Or.inr ⟨Fin.cast hnum.symm 0, hw2.trans hc₁.symm, (hsquare _).symm ▸ hsame⟩
    · exact Or.inr ⟨Fin.cast hnum.symm 1, hw2.trans hc₂.symm, (hsquare _).symm ▸ hsame⟩

end DefectTQFT.FRS

end
