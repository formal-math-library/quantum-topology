import Canon.Bridge.Proofs.CGP.State.Johnson.EdgeColour
import Canon.Bridge.Proofs.CGP.State.Johnson.MarkLift
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SpaceValue.BlowUpSubstitution
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SpaceValue.LineValue

/-!
# A twisted arc at an eigenvector coupon

An arc through a cylinder ends at a coupon whose morphism is an eigenvector of the twist at that
end. Then a full twist of the cylinder multiplies the value by the eigenvalue or its inverse,
whatever the colour of the arc.

## Main results

* `Canon.SpaceRibbonGraph.value_fullTwist_eigen`
-/

noncomputable section

open CategoryTheory MonoidalCategory Set
open scoped Manifold ContDiff

namespace Canon

open UnrolledWeightModule Skein Skein.Encircled SlicedTangle RenormalizedInvariant
  ModifiedTraceConstruction

variable {r : ℕ} [r.AtLeastTwo]

/-- The twist of one sign or the other, on every object. -/
def signedTwist (o : Bool) (X : UnrolledWeightModule r) : X ⟶ X :=
  bif o then (RibbonCategory.twist X).hom else (RibbonCategory.twist X).inv

/-- An eigenvector of the twist is one of its inverse. -/
lemma isEigenAt_signedTwist (o : Bool) {a : CouponLabel (UnrolledWeightModule r)
      (CouponColour (UnrolledWeightModule r))} {p : a.Port} {μ : ℂ} (hμ : μ ≠ 0)
    (h : IsEigenAt (F := _root_.id) (signedTwist true) (fun _ _ f => f) a μ p) :
    IsEigenAt (F := _root_.id) (signedTwist o) (fun _ _ f => f) a (bif o then μ else μ⁻¹) p := by
  cases o
  swap
  · exact h
  have hinv : ∀ (s : List (TangleEnd (UnrolledWeightModule r))) (i : ℕ),
      lineInsert (F := _root_.id) (signedTwist false) s i ≫ lineInsert (signedTwist true) s i =
          𝟙 _ ∧
        lineInsert (F := _root_.id) (signedTwist true) s i ≫ lineInsert (signedTwist false) s i =
          𝟙 _ := fun s i =>
    ⟨lineInsert_inv (signedTwist false) (signedTwist true)
      (fun c => (RibbonCategory.twist c).inv_hom_id) (fun c => (RibbonCategory.twist c).hom_inv_id)
      s i, lineInsert_inv (signedTwist true) (signedTwist false)
      (fun c => (RibbonCategory.twist c).hom_inv_id) (fun c => (RibbonCategory.twist c).inv_hom_id)
      s i⟩
  rcases p with j | j
  · have e : lineInsert (F := _root_.id) (signedTwist true) a.bottom j ≫ a.box = μ • a.box := h
    show lineInsert (F := _root_.id) (signedTwist false) a.bottom j ≫ a.box = μ⁻¹ • a.box
    rw [eq_inv_smul_iff₀ hμ, ← Linear.comp_smul, ← e, ← Category.assoc, (hinv _ _).1,
      Category.id_comp]
  · have e : a.box ≫ lineInsert (F := _root_.id) (signedTwist true) a.top j = μ • a.box := h
    show a.box ≫ lineInsert (F := _root_.id) (signedTwist false) a.top j = μ⁻¹ • a.box
    rw [eq_inv_smul_iff₀ hμ, ← Linear.smul_comp, ← e, Category.assoc, (hinv _ _).2,
      Category.comp_id]

namespace SlicedTangle

variable {κ : Type*} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type*}
  (σ : κ → UnrolledWeightModule r)
  (G : ∀ ⦃s t : List (TangleEnd κ)⦄, Coupon s t → (endsObject σ s ⟶ endsObject σ t))

/-- A full turn of one end evaluates to the twist at it. -/
lemma eval_eq_lineInsert_signedTwist (o : Bool) {c : κ}
    (d : SlicedTangle κ Coupon [(c, true)] [(c, true)])
    (hw : WordIsotopic [(c, true)] [(c, true)] d.slices (RibbonLevel.fullTurnWord o [(c, true)])) :
    d.eval σ G = lineInsert (fun c => signedTwist o (σ c)) [(c, true)] 0 := by
  have hturn : d.eval σ G =
      (⟨RibbonLevel.fullTurnWord o [(c, true)], RibbonLevel.isPath_fullTurnWord o _⟩ :
        SlicedTangle κ Coupon [(c, true)] [(c, true)]).eval σ G :=
    congrArg (DiagramCategory.evaluation (respectsCouponMoves σ G)).map
      (DiagramCategory.homMk_eq_of_wordIsotopic (X := ⟨_⟩) (Y := ⟨_⟩) (d := d)
        (e := ⟨RibbonLevel.fullTurnWord o _, RibbonLevel.isPath_fullTurnWord o _⟩) hw)
  have htw : (RibbonCategory.twist (σ c ⊗ 𝟙_ (UnrolledWeightModule r))).hom =
      (RibbonCategory.twist (σ c)).hom ⊗ₘ 𝟙 (𝟙_ _) := by
    rw [← cancel_mono (ρ_ (σ c)).hom, ← RibbonCategory.twist_naturality (ρ_ (σ c)).hom,
      tensorHom_id, rightUnitor_naturality]
  rw [hturn]
  cases o
  · rw [eval_fullTurn_neg]
    show (RibbonCategory.twist (σ c ⊗ 𝟙_ (UnrolledWeightModule r))).inv =
      (RibbonCategory.twist (σ c)).inv ⊗ₘ 𝟙 (𝟙_ _)
    rw [← cancel_mono (RibbonCategory.twist (σ c ⊗ 𝟙_ (UnrolledWeightModule r))).hom,
      Iso.inv_hom_id, htw, tensorHom_comp_tensorHom, Iso.inv_hom_id, Category.comp_id,
      id_tensorHom_id]
  · rw [eval_fullTurn_pos]
    exact htw

end SlicedTangle

namespace SpaceRibbonGraph

private lemma trace_conj {P Q U : UnrolledWeightModule r} (e : P = Q)
    (hP : rightIdealGeneratedBy (idealGenerator r) P)
    (hQ : rightIdealGeneratedBy (idealGenerator r) Q) (f : Q ⟶ U) (g : U ⟶ Q) (a : P ⟶ U)
    (b : U ⟶ P) (ha : a = eqToHom e ≫ f) (hb : b = g ≫ eqToHom e.symm) :
    typicalTrace r Q hQ (f ≫ g) = typicalTrace r P hP (a ≫ b) := by
  subst e ha hb
  simp

/-- The value of a graph is the trace at a line of a drawing in any labels. -/
theorem value_eq_trace_labels {κ : Type*}
    {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type*} {G G' : SpaceRibbonGraph r}
    (hG : G.IsIsotopic G') {d : SlicedTangle κ Coupon [] []} {σ : κ → UnrolledWeightModule r}
    {g : ∀ {a b : List (TangleEnd κ)}, Coupon a b →
      CouponColour (UnrolledWeightModule r) (a.map (Prod.map σ _root_.id))
        (b.map (Prod.map σ _root_.id))}
    (hd : IsDrawing (RibbonPicture.ofGraph G'.1) (d.mapColours σ g))
    {s : List (TangleEnd κ)} {p q : List (Slice κ Coupon)}
    (hp : IsPath [] p s) (hq : IsPath s q []) (e : d.slices = p ++ q)
    (hs : ∃ a ∈ s, Projective (σ a.1))
    (hS : rightIdealGeneratedBy (idealGenerator r)
      (endsObject ((_root_.id : _ → UnrolledWeightModule r) ∘ σ) s)) :
    G.value = typicalTrace r _ hS
      (evalPath (_root_.id ∘ σ) (pullCoupon _root_.id σ couponColour g) q hq ≫
        evalPath (_root_.id ∘ σ) (pullCoupon _root_.id σ couponColour g) p hp) := by
  obtain ⟨a, ha, hP⟩ := hs
  have hsm : ∃ c ∈ s.map (Prod.map σ _root_.id), rightIdealGeneratedBy (idealGenerator r) c.1 :=
    ⟨_, List.mem_map_of_mem ha, generated_of_projective (σ a.1)⟩
  have hedge : HasEdgeColouredIn (d.mapColours σ g) fun P => Projective P := by
    rcases IsPath.eq_or_exists_tgt hp with rfl | ⟨z, hz, rfl⟩
    · simp at ha
    · refine ⟨_, List.mem_map_of_mem (e ▸ List.mem_append_left q hz), Prod.map σ _root_.id a, ?_,
      hP⟩
      rw [Slice.tgt_mapColours]
      exact List.mem_append_right _ (List.mem_map_of_mem ha)
  obtain ⟨x, hx⟩ := exists_isProjectiveRenormalizedValue _ hedge
  have hval : G.HasValue x := ⟨G', _, hG, hd, hx⟩
  have hq' : IsPath (s.map (Prod.map σ _root_.id)) (q.map (Slice.mapColours σ g)) [] :=
    hq.mapColours σ g
  have hp' : IsPath [] (p.map (Slice.mapColours σ g)) (s.map (Prod.map σ _root_.id)) :=
    hp.mapColours σ g
  refine hval.value_eq.trans ((isLevelValue_unique isModifiedTrace_typicalTrace
    (isLevelValue_of_isProjectiveRenormalizedValue hx)
    ⟨_, _, _, hp', hq', (isObjectIdeal_rightIdealGeneratedBy _).endsObject_mem hsm,
      (congrArg (List.map (Slice.mapColours σ g)) e).trans List.map_append, hsm, rfl⟩).trans ?_)
  refine trace_conj (endsObject_map_comp _ σ s).symm hS _ _ _ _ _ ?_ ?_
  · exact (evalPath_mapColours _ σ couponColour g hq).trans
      (congrArg (CategoryStruct.comp _) ((congrArg (CategoryStruct.comp _) (eqToHom_refl _ _)).trans
        (Category.comp_id _)))
  · exact (evalPath_mapColours _ σ couponColour g hp).trans
      ((congrArg (fun f => CategoryStruct.comp f _) (eqToHom_refl _ _)).trans (Category.id_comp _))

/-- The colours without marks. -/
abbrev markedVal : MarkedColour (UnrolledWeightModule r) → UnrolledWeightModule r :=
  (_root_.id : UnrolledWeightModule r → _) ∘ MarkedColour.val

/-- The morphisms of marked coupons, without marks. -/
abbrev markedBox : ∀ ⦃s t : List (TangleEnd (MarkedColour (UnrolledWeightModule r)))⦄,
    CouponColour (MarkedColour (UnrolledWeightModule r)) s t →
      (endsObject markedVal s ⟶ endsObject markedVal t) :=
  pullCoupon _root_.id MarkedColour.val couponColour MarkedColour.forgetBox

lemma markedBox_eq : (markedBox (r := r)) = fun _ _ f => MarkedColour.forgetHom _root_.id f := by
  funext s t f
  exact MarkedColour.pullCoupon_forgetBox f

/-- A drawing of a marked graph, without marks. -/
lemma isDrawing_forgetBox {P : ClosedEmbeddedRibbonGraph (MarkedColour (UnrolledWeightModule r))
      (CouponColour (MarkedColour (UnrolledWeightModule r))) (𝓡 3) (EuclideanSpace ℝ (Fin 3))}
    {D : SlicedTangle _ (CouponColour (MarkedColour (UnrolledWeightModule r))) [] []}
    (hdraw : IsDrawing (RibbonPicture.ofGraph P.1) D) :
    IsDrawing (RibbonPicture.ofGraph (P.substitute MarkedColour.val MarkedColour.forgetBox).1)
      (D.mapColours MarkedColour.val MarkedColour.forgetBox) := by
  rw [RibbonPicture.ofGraph_substitute]
  exact hdraw.mapColours

/-- The pairing of the halves at a line in the ideal: the modified trace. -/
def cutPairing {κ : Type*} {σ : κ → UnrolledWeightModule r} {u : List (TangleEnd κ)}
    (hU : rightIdealGeneratedBy (idealGenerator r) (endsObject σ u)) :
    (endsObject σ [] ⟶ endsObject σ u) →ₗ[ℂ] (endsObject σ u ⟶ endsObject σ []) →ₗ[ℂ] ℂ :=
  LinearMap.mk₂ ℂ (fun x z => typicalTrace r _ hU (z ≫ x))
    (fun x x' z => by rw [Preadditive.comp_add, map_add])
    (fun c x z => by rw [Linear.comp_smul, map_smul])
    (fun x z z' => by rw [Preadditive.add_comp, map_add])
    (fun c x z => by rw [Linear.smul_comp, map_smul])

lemma cutPairing_apply {κ : Type*} {σ : κ → UnrolledWeightModule r} {u : List (TangleEnd κ)}
    (hU : rightIdealGeneratedBy (idealGenerator r) (endsObject σ u))
    (x : endsObject σ [] ⟶ endsObject σ u) (z : endsObject σ u ⟶ endsObject σ []) :
    cutPairing hU x z = typicalTrace r _ hU (z ≫ x) := rfl

lemma cutPairing_comp {κ : Type*} {σ : κ → UnrolledWeightModule r} {u : List (TangleEnd κ)}
    (hU : rightIdealGeneratedBy (idealGenerator r) (endsObject σ u))
    (x : endsObject σ [] ⟶ endsObject σ u) (z : endsObject σ u ⟶ endsObject σ [])
    (g : endsObject σ u ⟶ endsObject σ u) :
    cutPairing hU (x ≫ g) z = cutPairing hU x (g ≫ z) := by
  rw [cutPairing_apply, cutPairing_apply, ← Category.assoc]
  exact (isModifiedTrace_typicalTrace.cyclic hU hU (z ≫ x) g).trans
    (congrArg (typicalTrace r _ hU) (Category.assoc g z x).symm)

/-- The turned middle beside the turned ends is the twist at the marked end. -/
lemma evalPath_middle (o : Bool) {δ : MarkedColour (UnrolledWeightModule r)}
    (d : SlicedTangle _ (CouponColour (MarkedColour (UnrolledWeightModule r))) [(δ, true)]
      [(δ, true)])
    (hword : WordIsotopic [(δ, true)] [(δ, true)] d.slices
      (RibbonLevel.fullTurnWord o [(δ, true)]))
    (hwh : IsPath ([(δ, true)] ++ turnEnds [(δ, true)])
      (d.slices.map (Slice.whisker · [] (turnEnds [(δ, true)])))
      ([(δ, true)] ++ turnEnds [(δ, true)])) :
    evalPath markedVal markedBox _ hwh =
      lineInsert (F := markedVal) (fun a => signedTwist o (markedVal a))
        ([(δ, true)] ++ turnEnds [(δ, true)]) 0 := by
  refine (evalPath_whisker markedVal markedBox [] (turnEnds [(δ, true)]) d.isPath hwh).trans ?_
  rw [show evalPath markedVal markedBox d.slices d.isPath = d.eval markedVal markedBox from rfl,
    eval_eq_lineInsert_signedTwist markedVal markedBox o d hword]
  refine Eq.trans ?_ ((lineInsert_padEnds_bottom (F := markedVal)
    (fun a => signedTwist o (markedVal a)) []
    (turnEnds [(δ, true)]) (𝟙 (endsObject markedVal [(δ, true)])) Nat.zero_lt_one).symm.trans ?_)
  · rw [Category.comp_id]
  · exact (congrArg (fun g => lineInsert (F := markedVal) (fun a => signedTwist o (markedVal a))
      ([(δ, true)] ++ turnEnds [(δ, true)]) 0 ≫ g)
      (padEnds_eqToHom markedVal [] (turnEnds [(δ, true)]) (s := [(δ, true)]) rfl)).trans
      (Category.comp_id _)

/-- **A twisted arc at an eigenvector coupon.** A full twist of a bundle of one arc, ending at a
coupon whose morphism is an eigenvector of the twist at that end, multiplies the value by the
eigenvalue or, for the negative twist, by its inverse. -/
theorem value_fullTwist_eigen (o : Bool) {T T' : SpaceRibbonGraph r}
    {V : UnrolledWeightModule r} (h : T.1.IsDiscBundle 2 [(V, true)])
    (hu : ∀ a, ∀ u ∈ T.1.domain a, T.1.curve a u ∈ bundleCylinder 2 →
      ∃ b : ℝ, |b| = 1 ∧
        ((T.1.band a u).2 : EuclideanSpace ℝ (Fin 3)) = b • EuclideanSpace.single 0 1)
    (hc : EmbeddedRibbonGraph.IsCarriedBy (fullTwist (bif o then 1 else -1)) T.1 T'.1)
    (hT : T.HasProjectiveStrand) {i : Fin T.1.numEdges} (hV : T.1.edgeColour i = V)
    (honly : ∀ a, ∀ u ∈ T.1.domain a, T.1.curve a u ∈ bundleCylinder 2 → a = .inr i)
    {b : Fin 2} {c : Fin T.1.numCoupons} {p : (T.1.label c).Port}
    (hp : T.1.endpoint (i, b) = Sum.inl ⟨c, p⟩) {μ : ℂ} (hμ : μ ≠ 0)
    (heig : IsEigenAt (F := _root_.id) (signedTwist true) (fun _ _ f => f) (T.1.label c) μ p) :
    T'.value = (bif o then μ else μ⁻¹) * T.value := by
  classical
  set ν : ℂ := bif o then μ else μ⁻¹
  -- the arc gets a mark
  let σ : T.1.Strand → MarkedColour (UnrolledWeightModule r) := fun a =>
    MarkedColour.mk (T.1.strandColour a) (decide (a = .inr i))
  have hσ : ∀ a, (σ a).val = T.1.strandColour a := fun a => rfl
  set δ : MarkedColour (UnrolledWeightModule r) := MarkedColour.mk V true
  have hσi : σ (.inr i) = δ := by
    simp only [σ, δ, decide_true]
    exact congrArg (MarkedColour.mk · true) hV
  set R := ClosedEmbeddedRibbonGraph.marked T hσ
  have hcol : ∀ a, R.1.strandColour a = σ a := ClosedEmbeddedRibbonGraph.strandColour_marked T hσ
  have hB : R.1.IsDiscBundle 2 [(δ, true)] := by
    refine ⟨h.one_lt, h.coupon_notMem, fun a u hua huC => ?_, h.exists_param⟩
    have ha : a = .inr i := honly a u (by rcases a with a | a <;> exact hua) huC
    subst ha
    obtain ⟨j, h0, h1, -, hrest⟩ := h.exists_place (.inr i) u hua huC
    obtain rfl : j = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (Nat.lt_one_iff.1 j.isLt)
    exact ⟨⟨0, Nat.zero_lt_one⟩, h0, h1, (hcol _).trans hσi, hrest⟩
  have huR : ∀ a, ∀ u ∈ R.1.domain a, R.1.curve a u ∈ bundleCylinder 2 →
      ∃ b : ℝ, |b| = 1 ∧
        ((R.1.band a u).2 : EuclideanSpace ℝ (Fin 3)) = b • EuclideanSpace.single 0 1 :=
    fun a u hua huC => by rcases a with a | a <;> exact hu _ u hua huC
  set k : ℤ := bif o then 1 else -1
  obtain ⟨R', -, hcR, -⟩ := R.exists_fullTwisted hB.disjoint_twistWall k
  set R₀ : SpaceRibbonGraph r :=
    R.substitute MarkedColour.val MarkedColour.forgetBox with hR₀
  obtain ⟨T₂, -, -, huniq⟩ :=
    ClosedEmbeddedRibbonGraph.exists_fullTwisted R₀ hB.disjoint_twistWall k
  have hT' : T'.IsIsotopic (R'.substitute MarkedColour.val MarkedColour.forgetBox) :=
    Relation.EqvGen.trans _ _ _
      (Relation.EqvGen.symm _ _ (huniq T'
        (ClosedEmbeddedRibbonGraph.isCarriedBy_unmarked T hσ hc)))
      (huniq _ hcR.substitute)
  have hT₀ : T.IsIsotopic R₀ :=
    Relation.EqvGen.symm _ _ (ClosedEmbeddedRibbonGraph.isIsotopic_unmarked T hσ)
  -- the bundle and the twisted bundle as drawings with common surroundings
  obtain ⟨S, d, hiso, hsame, hid, hd, hword, hrow⟩ :=
    ClosedEmbeddedRibbonGraph.exists_twist_drawing o hB huR hcR
  have hsub : (closedBoxᶜ : Set (EuclideanSpace ℝ (Fin 3))) ⊆ modelBoxᶜ :=
    compl_subset_compl.2 RibbonTangle.modelBox_subset_closedBox
  have hout : (RibbonPicture.ofGraph S.1).restrict closedBoxᶜ =
      (RibbonPicture.ofGraph R.bundleCharted.1).restrict closedBoxᶜ := by
    rw [← RibbonPicture.restrict_restrict _ hsub, hsame, RibbonPicture.restrict_restrict _ hsub]
  obtain ⟨w, v, hw, hv, hD⟩ := exists_common_surroundings ![R.bundleCharted, S]
    ![SlicedTangle.id [(δ, true)], d]
    (fun i j => by
      fin_cases i <;> fin_cases j
      exacts [rfl, hout.symm, hout, rfl])
    (fun i => by
      fin_cases i
      exacts [hid, hd])
    (δ := 1 / 3) (by norm_num) (x := lane 1) (x' := lane 1)
    (fun i => by
      have h1 := hrow (-(1 + 1 / 3)) (-1) (by norm_num) (by norm_num) (.inl le_rfl)
      have h2 := hrow 1 (1 + 1 / 3) (by norm_num) (by norm_num) (.inr le_rfl)
      fin_cases i
      exacts [⟨h1.1, h2.1⟩, ⟨h1.2, h2.2⟩])
  obtain ⟨P₀, D₀, hiso₀, hdraw₀, hsl₀⟩ := hD 0
  obtain ⟨P₁, D₁, hiso₁, hdraw₁, hsl₁⟩ := hD 1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hiso₀ hiso₁ hsl₀ hsl₁
  rw [show (SlicedTangle.id [(δ, true)] :
      SlicedTangle _ (CouponColour (MarkedColour (UnrolledWeightModule r))) _ _).slices = []
      from rfl,
    List.map_nil, List.nil_append] at hsl₀
  have hisoP : R.IsIsotopic P₀ :=
    Relation.EqvGen.trans _ _ _ R.isIsotopic_bundleCharted hiso₀
  -- values as traces at a projective line of the surroundings
  have hval₀ : T.IsIsotopic (P₀.substitute MarkedColour.val MarkedColour.forgetBox) :=
    Relation.EqvGen.trans _ _ _ hT₀ hisoP.substitute
  have hval₁ : T'.IsIsotopic (P₁.substitute MarkedColour.val MarkedColour.forgetBox) :=
    Relation.EqvGen.trans _ _ _ hT'
      (show R'.IsIsotopic P₁ from Relation.EqvGen.trans _ _ _ hiso hiso₁).substitute
  obtain ⟨e, he⟩ := (hasProjectiveStrand_iff_of_isIsotopic hval₀).1 hT
  obtain ⟨y₀, hy₀, a₀, ha₀, hac⟩ := RibbonLevel.exists_end_of_isDrawing hdraw₀ e
  have hproj : Projective a₀.1.val := by
    rw [hac]
    rcases e with e | e <;> exact he
  obtain ⟨u₀, p₀, q₀, hp₀, hq₀, hsplit, hau⟩ := D₀.exists_line_of_end hy₀ ha₀
  have hU := generated_endsObject_comp (σ := MarkedColour.val) ⟨a₀, hau, hproj⟩
  set τ := typicalTrace r _ hU
  set B := cutPairing (κ := MarkedColour (UnrolledWeightModule r)) (σ := markedVal) hU
  -- the eigenvector coupon and the connected colour
  have heig' : ∃ p' : (R.1.label c).Port, ((R.1.label c).portEnd p').1 = δ ∧
      IsEigenAt (F := markedVal) (fun a => signedTwist o (markedVal a)) markedBox
        (R.1.label c) ν p' := by
    obtain ⟨p', hp', he'⟩ := ClosedEmbeddedRibbonGraph.exists_isEigenAt_marked T hσ
      (signedTwist o) hp (isEigenAt_signedTwist o hμ heig)
    exact ⟨p', hp'.trans hσi, (markedBox_eq (r := r)).symm ▸ he'⟩
  obtain ⟨y, hy, s, t, box, hgen, port, hport, hbox⟩ := hdraw₀.exists_couponLabel hisoP
    (fun a => ∃ p : a.Port, (a.portEnd p).1 = δ ∧
      IsEigenAt (F := markedVal) (fun a => signedTwist o (markedVal a)) markedBox a ν p) heig'
  obtain ⟨eL, eE, hcolE⟩ := hisoP.exists_strandEquiv
  have honce : ∀ a, P₀.1.strandColour a = δ → a = Sum.inr (eE i) := fun a ha => by
    obtain ⟨a, rfl⟩ := (Equiv.sumCongr eL eE).surjective a
    rw [hcolE, hcol] at ha
    obtain rfl : a = .inr i := of_decide_eq_true (congrArg Prod.snd ha)
    rfl
  have hedge : P₀.1.edgeColour (eE i) = δ :=
    (hcolE (.inr i)).trans ((hcol _).trans hσi)
  obtain ⟨hconn, huni⟩ := isPreconnected_colourSet_edge (eE i) hedge honce
  obtain ⟨h₁, h₂⟩ := insert_eq_smul (F := markedVal) (fun a => signedTwist o (markedVal a))
    markedBox δ hdraw₀ huni hconn hp₀ hq₀ hsplit (k := ℂ) B
    (fun x z g => cutPairing_comp hU x z g)
    (μ := ν) (y := y) hy (s := s) (t := t) (box := box) hgen port hport hbox
  have hvalue₀ : T.value =
      B (evalPath markedVal markedBox p₀ hp₀) (evalPath markedVal markedBox q₀ hq₀) :=
    value_eq_trace_labels hval₀ (isDrawing_forgetBox hdraw₀) hp₀ hq₀ hsplit ⟨a₀, hau, hproj⟩ hU
  have hwh : IsPath ([(δ, true)] ++ turnEnds [(δ, true)])
      (d.slices.map (Slice.whisker · [] (turnEnds [(δ, true)])))
      ([(δ, true)] ++ turnEnds [(δ, true)]) := d.isPath.whisker [] _
  rcases List.append_eq_append_iff.1 (hsl₀.symm.trans hsplit) with ⟨z, rfl, rfl⟩ | ⟨z, rfl, rfl⟩
  · -- the line is above the middle
    obtain ⟨m, hwm, hzm⟩ := isPath_append_iff.1 hp₀
    obtain rfl : [(δ, true)] ++ turnEnds [(δ, true)] = m := hw.tgt_unique hwm
    have hp₁ := hwm.append (hwh.append hzm)
    have e₁ : D₁.slices = (w ++ (d.slices.map (Slice.whisker · [] (turnEnds [(δ, true)])) ++ z)) ++
        q₀ := by
      rw [hsl₁]
      simp
    rw [hvalue₀, value_eq_trace_labels hval₁ (isDrawing_forgetBox hdraw₁) hp₁ hq₀ e₁
        ⟨a₀, hau, hproj⟩ hU,
      ← h₁ rfl hwm hzm 0 Nat.zero_lt_two rfl, cutPairing_apply]
    rw [evalPath_append markedVal markedBox hwm (hwh.append hzm) hp₁,
      evalPath_append markedVal markedBox hwh hzm (hwh.append hzm), evalPath_middle o d hword hwh]
  · -- the line is below the middle
    obtain ⟨m, hzm, hvm⟩ := isPath_append_iff.1 hq₀
    obtain rfl : [(δ, true)] ++ turnEnds [(δ, true)] = m := hw.tgt_unique (hp₀.append hzm)
    have hq₁ := hzm.append (hwh.append hvm)
    have e₁ : D₁.slices = p₀ ++ (z ++ (d.slices.map (Slice.whisker · [] (turnEnds [(δ, true)])) ++
        v)) := by
      rw [hsl₁]
      simp
    rw [hvalue₀, value_eq_trace_labels hval₁ (isDrawing_forgetBox hdraw₁) hp₀ hq₁ e₁
        ⟨a₀, hau, hproj⟩ hU,
      ← h₂ rfl hzm hvm 0 Nat.zero_lt_two rfl, cutPairing_apply]
    rw [evalPath_append markedVal markedBox hzm (hwh.append hvm) hq₁,
      evalPath_append markedVal markedBox hwh hvm (hwh.append hvm), evalPath_middle o d hword hwh]

end SpaceRibbonGraph

end Canon

end
