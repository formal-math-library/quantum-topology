/-
Tests for lifts of value one.
-/
import Canon.BarNatan.ElementaryCobordism
import Canon.Export.LinkHom.LiftOfValueOne
import Canon.Export.LinkHom.RegionColour.Sanity
import Canon.Export.LinkHom.TwistedComparison.Sanity
import Canon.Lemmas.ClarkMorrisonWalker.EmptyLine
import Canon.Lemmas.ClarkMorrisonWalker.EntryHomotopy
import Canon.Lemmas.ClarkMorrisonWalker.FaithfulScalars
import Canon.Lemmas.Export.LinkHom.CircleHandle
import Canon.Lemmas.Export.LinkHom.ColourGluing
import Canon.Lemmas.Export.LinkHom.EmptyComparison

/-!
# Tests for lifts of value one

The identity of every diagram with a colour read from the regions is the lift of value one of its
formal identity, in particular for a circle, a circle with a handle shows the value at the colour
of the regions, and `-i` normalises a disc coloured `true`.  The zero
map is no lift of value one, the notion depends on the homotopy class of the map alone, a lift of
value one is homotopic to a lift up to a unit, and two of one formal map are homotopic.
-/

noncomputable section

namespace Export.LiftOfValueOneSanity

open BarNatan CategoryTheory ClarkMorrisonWalker

variable {X Y : OrientedTangleDiagram []} {κ : FormalComparison GaussianInt gaussianI X}
  {κ' : FormalComparison GaussianInt gaussianI Y} {k : CodePoint X.toCode → Bool}
  {φ : recordComplex GaussianInt gaussianI X ⟶ recordComplex GaussianInt gaussianI Y}

/-- No unit makes the value of the zero class one. -/
theorem not_isNormalisingUnit_zero : ∀ {O O' : Smoothing 0} (u : GaussianIntˣ)
    (x : O.Loop → Bool) (y : O'.Loop → Bool),
    ¬ IsNormalisingUnit u x y (0 : Cob3l.of O ⟶ Cob3l.of O') := fun u x y h => by
  have h' := h 0 (Functor.map_zero _ _ _)
  simp [colourValue] at h'

/-- A disc of the colour `true` has the value `i`, so the unit one does not normalise it. -/
theorem not_isNormalisingUnit_disc :
    ¬ IsNormalisingUnit 1 (fun l : (Smoothing.circles 0).Loop => l.elim0)
      (fun _ : (Smoothing.circles 1).Loop => true)
      ((Cob3l.quotient 0).map (Finsupp.single (Cobordism.elementary 1 0) 1 :
        Cob3.freeOf (Smoothing.circles 0) ⟶ Cob3.freeOf (Smoothing.circles 1))) := fun h => by
  have h' := h _ rfl
  have e : colourValue (fun l : (Smoothing.circles 0).Loop => l.elim0)
      (fun _ : (Smoothing.circles 1).Loop => true)
      (Finsupp.single (Cobordism.elementary 1 0) 1 :
        Cob3.freeOf (Smoothing.circles 0) ⟶ Cob3.freeOf (Smoothing.circles 1)) =
      (1 : ℤ) • cobordismValue (fun l : (Smoothing.circles 0).Loop => l.elim0)
        (fun _ : (Smoothing.circles 1).Loop => true) (Cobordism.elementary 1 0) :=
    Finsupp.sum_single_index (zero_smul _ _)
  rw [e] at h'
  revert h'
  decide +kernel

/-- The zero map is no lift of value one of the zero map. -/
theorem not_isLiftOfValueOne_zero :
    ¬ IsLiftOfValueOne κ κ' φ (fun _ _ => 0) := fun ⟨_, _, u, _, _, _, _, _, h⟩ =>
  not_isNormalisingUnit_zero u _ _ h

/-- The unit one normalises the class of a product between equal colourings. -/
theorem isNormalisingUnit_id : ∀ (O : Smoothing 0) (x : O.Loop → Bool),
    IsNormalisingUnit 1 x x (𝟙 (Cob3l.of O)) := fun O x z hz => by
  have e : colourValue x x z = colourValue x x (𝟙 (Cob3.freeOf O)) :=
    colourValue_congr x x (hz.trans ((Cob3l.quotient 0).map_id _).symm)
  rw [Units.val_one, one_mul, e, colourValue_id]

/-- Minus one does not normalise the class of a product between equal colourings. -/
theorem not_isNormalisingUnit_neg_one_id : ∀ (O : Smoothing 0) (x : O.Loop → Bool),
    ¬ IsNormalisingUnit (-1) x x (𝟙 (Cob3l.of O)) := fun O x h => by
  have h' := h (𝟙 _) ((Cob3l.quotient 0).map_id _)
  rw [colourValue_id] at h'
  revert h'
  decide +kernel

/-- A disc coloured `true` is normalised by `-i`, by whatever combination its class is written. -/
theorem isNormalisingUnit_disc :
    IsNormalisingUnit gaussianI⁻¹ (fun l : (Smoothing.circles 0).Loop => l.elim0)
      (fun _ : (Smoothing.circles 1).Loop => true)
      ((Cob3l.quotient 0).map (Cob3.freeMk (Cobordism.elementary 1 0))) := fun z hz => by
  refine (congrArg (_ * ·) ((colourValue_congr _ _ hz).trans
    (colourValueHom_freeMk _ _ (Cobordism.elementary 1 0)))).trans ?_
  decide +kernel

open scoped Classical in
/-- The identity is the lift of value one of the formal identity. -/
theorem isLiftOfValueOne_id : ∀ (X : OrientedTangleDiagram [])
    (κ : FormalComparison GaussianInt gaussianI X) (k : CodePoint X.toCode → Bool),
    IsRegionColour X k → IsLiftOfValueOne κ κ (𝟙 _) fun a a' =>
      if h : a = a' then eqToHom (congrArg (fun b => Cob3l.of (X.smoothing b)) h) else 0 := by
  intro X κ k hk
  let f : ∀ a a' : X.State, Cob3l.of (X.smoothing a) ⟶ Cob3l.of (X.smoothing a') := fun a a' =>
    if h : a = a' then eqToHom (congrArg (fun b => Cob3l.of (X.smoothing b)) h) else 0
  have hf : ∀ a, f a a = 𝟙 _ := fun a => (dif_pos rfl).trans rfl
  refine ⟨k, k, 1, 𝟙 _, hk, hk, ⟨Homotopy.refl _⟩, fun a a' => ?_, ?_⟩
  · refine Eq.trans ?_ (one_smul GaussianInt _).symm
    rcases eq_or_ne a a' with rfl | hne
    · refine Eq.trans ?_ (congrArg (fun g => (κ.iso a).inv ≫
        (Cob3l.toDotted GaussianInt 0 ⋙ alternatingFunctor GaussianInt gaussianI).map g ≫
          (κ.iso a).hom) (hf a)).symm
      refine ((dif_pos rfl).trans (Mat_.id_apply_self _ _)).trans ?_
      exact ((congrArg ((κ.iso a).inv ≫ ·) ((congrArg (· ≫ (κ.iso a).hom)
        ((Cob3l.toDotted GaussianInt 0 ⋙ alternatingFunctor GaussianInt gaussianI).map_id
          _)).trans (Category.id_comp _))).trans
          (Iso.inv_hom_id _)).symm
    · have hr : chainEntry (𝟙 (recordComplex GaussianInt gaussianI X)) a a' = 0 := by
        unfold chainEntry
        by_cases h : X.toCode.1.stateHeight X.toCode.2 a' = X.toCode.1.stateHeight X.toCode.2 a
        · exact (dif_pos h).trans (Mat_.id_apply_of_ne _ _ _ fun e =>
            hne (congrArg Subtype.val e :))
        · exact dif_neg h
      refine hr.trans (Eq.symm ?_)
      refine (congrArg (fun g => (κ.iso a).inv ≫
        (Cob3l.toDotted GaussianInt 0 ⋙ alternatingFunctor GaussianInt gaussianI).map g ≫
          (κ.iso a').hom)
          (dif_neg hne : f a a' = 0)).trans ?_
      exact (congrArg ((κ.iso a).inv ≫ ·) ((congrArg (· ≫ (κ.iso a').hom)
        ((LinkHom.seamlessCob GaussianInt gaussianI).map_zero _ _)).trans Limits.zero_comp)).trans
          Limits.comp_zero
  · exact (congrArg (IsNormalisingUnit 1 _ _) (hf _)).mpr (isNormalisingUnit_id _ _)

/-- The identity of a counterclockwise circle, whose regions colour it `true`, is a lift of value
one. -/
theorem exists_isLiftOfValueOne : ∃ (X : OrientedTangleDiagram [])
    (κ : FormalComparison GaussianInt gaussianI X)
    (f : ∀ a a' : X.State, Cob3l.of (X.smoothing a) ⟶ Cob3l.of (X.smoothing a')),
    Nonempty (CodePoint X.toCode) ∧ IsLiftOfValueOne κ κ (𝟙 _) f :=
  let ⟨κ, _⟩ := TwistedComparisonSanity.exists_isTwistedBy_circles GaussianInt gaussianI 1
  ⟨Circles.circles 1, κ, _, ⟨Sum.inr (0 : Fin 1)⟩,
    isLiftOfValueOne_id _ _ _ (RegionColourSanity.isRegionColour_circle true)⟩

/-- On a counterclockwise circle the product plus twice the product with a handle has the value
`-1` in the colour `true`, so its negative is its lift of value one; in the colour `false` the
value would be `3`, which no unit normalises. -/
theorem exists_isLiftOfValueOne_handle :
    ∀ κ : FormalComparison GaussianInt gaussianI (Circles.circles 1),
      ∃ φ, IsLiftOfValueOne κ κ φ Circles.handleFamily := fun κ => by
  obtain ⟨φ, hφ⟩ := Circles.exists_chainEntry_eq 1 fun a a' => ((-1 : GaussianIntˣ) : GaussianInt) •
    ((κ.iso a).inv ≫ (Cob3l.toDotted GaussianInt 0 ⋙ alternatingFunctor GaussianInt gaussianI).map
      (Circles.handleFamily a a') ≫ (κ.iso a').hom)
  refine ⟨φ, fun _ => true, fun _ => true, -1, φ, RegionColourSanity.isRegionColour_circle true,
    RegionColourSanity.isRegionColour_circle true, ⟨Homotopy.refl _⟩, hφ, fun z hz => ?_⟩
  have hl : loopColour (Circles.circles 1) _ (fun _ => true)
      (loopThrough (Circles.circles 1) ((Circles.circles 1).toCode.1.orientedState
        (Circles.circles 1).toCode.2) (Sum.inr (0 : Fin 1))) = true := decide_eq_true fun _ _ => rfl
  rw [Circles.colourValue_handleSum _ (fun m => Circles.loop_eq _ m _) z
    (hz.trans (Circles.handleFamily_self _)), hl]
  decide +kernel

variable {f : ∀ (a : X.State) (a' : Y.State),
  Cob3l.of (X.smoothing a) ⟶ Cob3l.of (Y.smoothing a')}
  {ψ : recordComplex GaussianInt gaussianI X ⟶ recordComplex GaussianInt gaussianI Y}

/-- A map homotopic to a lift of value one is a lift of value one. -/
theorem of_homotopy (h : IsLiftOfValueOne κ κ' φ f) (e : Homotopy φ ψ) :
    IsLiftOfValueOne κ κ' ψ f :=
  let ⟨k, k', u, φ₁, hk, hk', ⟨e₁⟩, hu⟩ := h
  ⟨k, k', u, φ₁, hk, hk', ⟨e.symm.trans e₁⟩, hu⟩

/-- A lift of value one is homotopic to a lift up to a unit. -/
theorem exists_isLiftUpToUnit (h : IsLiftOfValueOne κ κ' φ f) :
    ∃ φ₁, Nonempty (Homotopy φ φ₁) ∧ IsLiftUpToUnit κ κ' φ₁ f :=
  let ⟨_, _, u, φ₁, _, _, e, hu, _⟩ := h
  ⟨φ₁, e, u, hu⟩

/-- Two lifts of value one of one formal map are homotopic. -/
theorem homotopic_unique (h : IsLiftOfValueOne κ κ' φ f) (h' : IsLiftOfValueOne κ κ' ψ f) :
    Nonempty (Homotopy φ ψ) := by
  obtain ⟨k, k', u, φ₁, hk, hk', ⟨e₁⟩, hu, hv⟩ := h
  obtain ⟨l, l', u', ψ₁, hl, hl', ⟨e₂⟩, hu', hv'⟩ := h'
  obtain rfl := RegionColourSanity.isRegionColour_unique hk hl
  obtain rfl := RegionColourSanity.isRegionColour_unique hk' hl'
  let s : X.State := X.toCode.1.orientedState X.toCode.2
  let t : Y.State := Y.toCode.1.orientedState Y.toCode.2
  obtain ⟨z, hz⟩ : ∃ z : Cob3.freeOf (X.smoothing s) ⟶ Cob3.freeOf (Y.smoothing t),
      (Cob3l.quotient 0).map z = f s t := Quot.exists_rep (f s t)
  have e := (hv z hz).trans (hv' z hz).symm
  have hne : colourValue (loopColour X s k) (loopColour Y t k') z ≠ 0 := fun h0 => by
    have h1 := hv z hz
    rw [h0, mul_zero] at h1
    exact zero_ne_one h1
  obtain rfl : φ₁ = ψ₁ := HomologicalComplex.hom_ext _ _ fun r => funext fun a => funext fun b =>
    (chainEntry_eq_f φ₁ a b).symm.trans <| ((hu a.1 b.1).trans
      ((congrArg (· • _) (mul_right_cancel₀ hne e)).trans (hu' a.1 b.1).symm)).trans
        (chainEntry_eq_f ψ₁ a b)
  exact ⟨e₁.trans e₂.symm⟩

/-- The empty diagram has no regions but the outside, and no points to colour. -/
theorem isRegionColour_empty :
    IsRegionColour EmptyComparison.diagram (fun _ => false) :=
  ⟨fun _ => false, rfl, fun x => x.elim (fun q => q.elim0) fun y => y.1.elim0, fun l => l.elim0,
    fun x => x.elim (fun q => q.elim0) fun y => y.1.elim0, fun l => l.elim0⟩

/-- On the empty diagram the negative of the identity is no lift of value one of the formal
identity, not even up to homotopy. -/
theorem not_isLiftOfValueOne_neg_id :
    ¬ IsLiftOfValueOne (EmptyComparison.comparison GaussianInt gaussianI)
      (EmptyComparison.comparison GaussianInt gaussianI) (-𝟙 _)
      (fun a a' : EmptyComparison.diagram.State =>
        open scoped Classical in
        if h : a = a' then
          eqToHom (congrArg (fun b => Cob3l.of (EmptyComparison.diagram.smoothing b)) h)
        else 0) := fun h => by
  obtain ⟨H⟩ := homotopic_unique h
    (isLiftOfValueOne_id _ (EmptyComparison.comparison GaussianInt gaussianI) _
      isRegionColour_empty)
  have : IsEmpty EmptyComparison.diagram.toCode.1.Crossing := ⟨fun c => c.elim0⟩
  have e := EmptyLine.eq_of_quotient_map_eq
    (fun r hr => EmptyLine.isEmpty_stateLayer _ _ hr)
    (fun r hr => EmptyLine.isEmpty_stateLayer _ _ hr)
    (HomotopyCategory.eq_of_homotopy _ _ H)
  let s : EmptyComparison.diagram.State := fun c => c.elim0
  have hs : (2 : GaussianInt) •
      𝟙 (stateObject GaussianInt gaussianI EmptyComparison.diagram s) = 0 := by
    have e' := congrFun (congrFun (congrArg (fun g => g.f
      (EmptyComparison.diagram.toCode.1.stateHeight EmptyComparison.diagram.toCode.2 s)) e)
      ⟨s, rfl⟩) ⟨s, rfl⟩
    rw [two_smul, add_eq_zero_iff_eq_neg]
    refine (Mat_.id_apply_self _ _).symm.trans (e'.symm.trans ?_)
    exact congrArg Neg.neg (Mat_.id_apply_self _ _)
  have hE : EmptyComparison.Bare DisorientedSmoothing.empty :=
    ⟨inferInstanceAs (IsEmpty PEmpty), inferInstanceAs (IsEmpty PEmpty),
      inferInstanceAs (IsEmpty PEmpty)⟩
  have h2 : (2 : GaussianInt) • 𝟙 (DisCob.of DisorientedSmoothing.empty :
      DisCob GaussianInt gaussianI) = 0 := by
    rw [← EmptyComparison.surface_comp GaussianInt gaussianI hE (EmptyComparison.bare_target s)]
    rw [← Linear.comp_smul, ← Category.id_comp (DisCob.ofSurface (EmptyComparison.surface
      (EmptyComparison.bare_target s) hE)), ← Linear.smul_comp, hs, Limits.zero_comp,
      Limits.comp_zero]
  have h3 := (DisCob.smul_id_empty_eq_zero_iff 2).1 h2
  revert h3
  decide

/-- Where the colour of points is one on each circle, the colour of a circle is that of any of its
points. -/
theorem loopColour_loopThrough (s : X.State)
    (hk : ∀ p q, loopThrough X s p = loopThrough X s q → k p = k q) (p : CodePoint X.toCode) :
    loopColour X s k (loopThrough X s p) = k p := by
  rcases h : k p
  · exact decide_eq_false fun hall => Bool.false_ne_true (h.symm.trans (hall p rfl))
  · exact decide_eq_true fun q hq => (hk q p hq).trans h

/-- A circle without crossings has the colour of its one point. -/
theorem loopColour_circle : ∀ b c : Bool, ∀ l,
    loopColour (OrientedTangleDiagram.circles 1 fun _ => b) Fin.elim0 (fun _ => c) (Sum.inl l) =
      c := by
  intro b c l
  cases c <;> simp only [loopColour, decide_eq_true_eq, decide_eq_false_iff_not]
  · exact fun hall => Bool.false_ne_true (hall (Sum.inr l) rfl)
  · exact fun _ _ => trivial

/-- The canonical generator has Lee's `b` on a counterclockwise circle and `a` on a clockwise
one. -/
theorem loopColour_regionColour_circle (b : Bool)
    (k : CodePoint (OrientedTangleDiagram.circles 1 fun _ => b).toCode → Bool)
    (hk : IsRegionColour (OrientedTangleDiagram.circles 1 fun _ => b) k) (l) :
    loopColour (OrientedTangleDiagram.circles 1 fun _ => b) Fin.elim0 k (Sum.inl l) = b := by
  rw [RegionColourSanity.isRegionColour_unique hk (RegionColourSanity.isRegionColour_circle b)]
  exact loopColour_circle b b l

end Export.LiftOfValueOneSanity

end
