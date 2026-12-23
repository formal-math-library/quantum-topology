/-
The surfaces of the isomorphisms at the states of the closed curl.
-/
import Canon.Lemmas.ClarkMorrisonWalker.ColouredSurfaces
import Canon.Lemmas.ClarkMorrisonWalker.Components
import Canon.Lemmas.ClarkMorrisonWalker.DegreePart
import Canon.Lemmas.Export.LinkHom.ClosedCurlStates

/-!
# The surfaces at the states of the closed curl

The isomorphisms at the two states are in both directions units times single surfaces of degree
zero.

## Main results

* `Export.ClosedCurl.stateIso_mem`.
* `Export.ClosedCurl.stateIso_false`, `Export.ClosedCurl.stateIso_true`: the surfaces.
* `Export.ClosedCurl.flip_isColouredBy`, `Export.ClosedCurl.flip_components`: their colours and
  components at the oriented state.
-/

noncomputable section

namespace Export.ClosedCurl

open CategoryTheory BarNatan ClarkMorrisonWalker Sum CurlPictures CurlMerge CurlFlip

set_option synthInstance.maxSize 65536
set_option backward.isDefEq.respectTransparency false

/-- A surface carried along renamings keeps its degree. -/
theorem degree_carry {S S' T T' : DisorientedSmoothing} (Y : DisorientedSurface S T)
    (σ : SmoothingIso S S') (τ : SmoothingIso T T') : (Y.carry σ τ).degree = Y.degree := by
  have h : Nat.card {m : EndMark S' T' // m.isEntry = true} =
      Nat.card {m : EndMark S T // m.isEntry = true} :=
    (Nat.card_congr ((σ.endMark τ).subtypeEquiv fun m => by rw [SmoothingIso.isEntry_endMark])).symm
  show (∑ᶠ r, Y.euler r - _) - 2 * ∑ᶠ r, (Y.dots r : ℤ) = _
  rw [h]
  rfl

/-- The four pictures have degree zero. -/
theorem degree_pictures (k : Bool) : (twoFlip k).degree = 0 ∧ (toMarkedAt k).degree = 0 ∧
    (ofMarkedAt k).degree = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · have : IsEmpty {m : EndMark two two // m.isEntry = true} := ⟨fun m => m.1.elim
      (Sum.elim PEmpty.elim PEmpty.elim) (Sum.elim PEmpty.elim PEmpty.elim)⟩
    simp [DisorientedSurface.degree, DisorientedSurface.eulerChar, twoFlip,
      DisorientedSurface.ofTable]
  · have : Nat.card {m : EndMark one marked // m.isEntry = true} = 1 := by
      rw [Nat.card_eq_one_iff_exists]
      refine ⟨⟨inr (inl ()), rfl⟩, ?_⟩
      rintro ⟨(m | m) | (m | m), h⟩
      exacts [m.elim, m.elim, rfl, absurd h Bool.false_ne_true]
    cases k <;>
      simp [DisorientedSurface.degree, DisorientedSurface.eulerChar,
        finsum_eq_sum_of_fintype, this]
  · have : Nat.card {m : EndMark marked one // m.isEntry = true} = 1 := by
      rw [Nat.card_eq_one_iff_exists]
      refine ⟨⟨inl (inr ()), rfl⟩, ?_⟩
      rintro ⟨(m | m) | (m | m), h⟩
      exacts [absurd h Bool.false_ne_true, rfl, m.elim, m.elim]
    cases k <;>
      simp [DisorientedSurface.degree, DisorientedSurface.eulerChar,
        finsum_eq_sum_of_fintype, this]

variable (R : Type) [CommRing R] (ω : Rˣ)

/-- At the oriented state the isomorphism is the circle turned round, both ways. -/
theorem stateIso_false :
    (stateIso R ω (curlState false)).hom =
        DisCob.ofSurface ((twoFlip outerSide).carry loopsA splitIso) ∧
      (stateIso R ω (curlState false)).inv =
        DisCob.ofSurface ((twoFlip (!outerSide)).carry splitIso loopsA) := by
  rw [stateIso_curlState, DisCob.ofSurface_carry, DisCob.ofSurface_carry]
  exact ⟨rfl, Category.assoc _ _ _⟩

/-- At the other state it is a unit times a seam into the marked circle, both ways. -/
theorem stateIso_true : ∃ c c' : Rˣ,
    (stateIso R ω (curlState true)).hom =
        (c : R) • DisCob.ofSurface ((toMarkedAt outerSide).carry loopsB markedIso) ∧
      (stateIso R ω (curlState true)).inv =
        (c' : R) • DisCob.ofSurface ((ofMarkedAt outerSide).carry markedIso loopsB) := by
  rw [stateIso_curlState]
  refine ⟨edgeSign R * (seamUnit outerSide ω)⁻¹,
    (edgeSign R * (seamUnit outerSide ω)⁻¹ * seamUnit outerSide ω)⁻¹, ?_, ?_⟩
  · rw [DisCob.ofSurface_carry]
    simp [stateIso', markedEquiv, Linear.smul_comp, Linear.comp_smul]
  · rw [DisCob.ofSurface_carry]
    simp [stateIso', markedEquiv, Linear.smul_comp, Linear.comp_smul]

/-- Both directions have degree zero. -/
theorem stateIso_mem (s : curl.State) :
    (stateIso R ω s).hom ∈ DisCob.ofDegree R ω 0
        (DisorientedSmoothing.ofCircles (curl.smoothing s).Loop)
        (curlCode.disorientedSmoothing curlOut s) ∧
      (stateIso R ω s).inv ∈ DisCob.ofDegree R ω 0 (curlCode.disorientedSmoothing curlOut s)
        (DisorientedSmoothing.ofCircles (curl.smoothing s).Loop) := by
  have e := eq_curlState s
  generalize s ⟨0, by decide⟩ = b at e
  subst e
  have mem : ∀ {S T : DisorientedSmoothing} (Y : DisorientedSurface S T), Y.degree = 0 →
      (DisCob.ofSurface Y : (DisCob.of S : DisCob R ω) ⟶ DisCob.of T) ∈
        DisCob.ofDegree R ω 0 S T := fun Y h =>
    Submodule.subset_span ⟨DisorientedCobordism.mk Y, h, rfl⟩
  cases b
  · rw [(stateIso_false R ω).1, (stateIso_false R ω).2]
    exact ⟨mem _ ((degree_carry _ _ _).trans (degree_pictures _).1),
      mem _ ((degree_carry _ _ _).trans (degree_pictures _).1)⟩
  · obtain ⟨c, c', h, h'⟩ := stateIso_true R ω
    rw [h, h']
    exact ⟨Submodule.smul_mem _ _ (mem _ ((degree_carry _ _ _).trans (degree_pictures _).2.1)),
      Submodule.smul_mem _ _ (mem _ ((degree_carry _ _ _).trans (degree_pictures _).2.2))⟩

/-- The code has no closed curves. -/
instance : IsEmpty (Fin curl.toCode.1.loops) :=
  ⟨fun l => Nat.not_lt_zero l.1 (Nat.lt_of_lt_of_eq l.2 (by decide +kernel))⟩

/-- A dart of a circle of the oriented state has the colour and the loop of the circle. -/
theorem circle_points (C : curlCode.UnmarkedCircle curlOut (curlState false)) (i : ZMod 4)
    (h : curlCode.dartCircle (curlState false) (curlDart i) = C.1) :
    (!(splitIso.circle.symm C)) = colour false (inl (curlDart i)) ∧
      loopsA.circle.symm (dartLoop (curlState false) i) = splitIso.circle.symm C := by
  have key : ∀ (C : curlCode.UnmarkedCircle curlOut (curlState false)) (i : ZMod 4),
      curlCode.dartCircle (curlState false) (curlDart i) = C.1 →
        (!(splitIso.circle.symm C)) = decide (i = 1 ∨ i = 2) := by
    decide +kernel
  have h' := key C i h
  refine ⟨h', ?_⟩
  rw [Equiv.symm_apply_eq]
  refine (dartLoop_eq i).trans (congrArg (dartLoop (curlState false)) ?_)
  revert h'
  generalize splitIso.circle.symm C = c
  intro h'
  by_cases hi : i = 1 ∨ i = 2 <;> simp [hi] at h' ⊢ <;> simp [h']

/-- Regions with one label are in one component, and only those, if a label changes across no
seam and every region has a representative of its label in its component. -/
theorem bijective_of_label {S T : DisorientedSmoothing} (Y : DisorientedSurface S T) {L Q : Type}
    (r : L → Y.Region) (q : Y.Region → Q) (hq : Function.Bijective (q ∘ r))
    (hsame : ∀ a b, q a = q b → Y.compOf a = Y.compOf b)
    (hadj : ∀ z, q (Y.regionOf (inr (inr (z, true)))) = q (Y.regionOf (inr (inr (z, false))))) :
    Function.Bijective fun l => Y.compOf (r l) := by
  refine ⟨fun l l' h => hq.1 ?_, fun C => ?_⟩
  · exact congrArg (Quot.lift q fun a b ⟨z, ha, hb⟩ => by rw [ha, hb]; exact hadj z) h
  · induction C using Quot.ind with
    | mk a =>
      obtain ⟨l, hl⟩ := hq.2 (q a)
      exact ⟨l, hsame _ _ hl⟩

/-- The colours of a circle turned round beside one left as it is, carried along renamings: the
side `j` of the seam has the colour `false`. -/
theorem flip_isColouredBy {S T : DisorientedSmoothing} [IsEmpty S.Mark] [IsEmpty T.Mark]
    (σ : SmoothingIso two S) (τ : SmoothingIso two T) (k j : Bool) :
    ((twoFlip k).carry σ τ).IsColouredBy
      (Sum.elim (fun C => !(σ.circle.symm C) && (k != j)) fun _ => false)
      (Sum.elim (fun C => !(τ.circle.symm C) && ((!k) != j)) fun _ => false) := by
  refine ⟨⟨fun r => r.elim false (· != j), fun z => by cases z; cases j <;> rfl⟩,
    ⟨fun C => ?_, fun m => isEmptyElim m⟩, fun C => ?_, fun m => isEmptyElim m⟩
  · show Option.elim ((twoFlip k).regionOf (inl (σ.circle.symm C))) _ _ =
      (!(σ.circle.symm C) && _)
    generalize σ.circle.symm C = c
    cases c <;> cases k <;> cases j <;> rfl
  · show Option.elim ((twoFlip k).regionOf (inr (inl (τ.circle.symm C)))) _ _ =
      (!(τ.circle.symm C) && _)
    generalize τ.circle.symm C = c
    cases c <;> cases k <;> cases j <;> rfl

/-- Its components are the two annuli, met at either end once. -/
theorem flip_components {S T : DisorientedSmoothing} (σ : SmoothingIso two S)
    (τ : SmoothingIso two T) (k : Bool) :
    let Y := (twoFlip k).carry σ τ
    Function.Bijective (fun C => Y.compOf (Y.regionOf (inl C))) ∧
      Function.Bijective (fun C => Y.compOf (Y.regionOf (inr (inl C)))) ∧
      ∀ C C', τ.circle.symm C' = σ.circle.symm C →
        Y.compOf (Y.regionOf (inr (inl C'))) = Y.compOf (Y.regionOf (inl C)) := by
  intro Y
  have same : ∀ a b : Option Bool, a.isSome = b.isSome → Y.compOf a = Y.compOf b := by
    intro a b hab
    rcases a with _ | (_ | _) <;> rcases b with _ | (_ | _) <;>
      first
      | rfl
      | exact Bool.noConfusion hab
      | exact Quot.sound ⟨(), rfl, rfl⟩
      | exact (Quot.sound ⟨(), rfl, rfl⟩).symm
  refine ⟨bijective_of_label Y _ Option.isSome ?_ same fun z => by cases z; rfl,
    bijective_of_label Y _ Option.isSome ?_ same fun z => by cases z; rfl, fun C C' h => ?_⟩
  · refine Function.Bijective.comp (f := σ.circle.symm) (g := fun c =>
      ((twoFlip k).regionOf (inl c)).isSome) ?_ σ.circle.symm.bijective
    show Function.Bijective fun c : Bool => ((twoFlip k).regionOf (inl c)).isSome
    exact ⟨fun a b h => by cases a <;> cases b <;> first | rfl | exact Bool.noConfusion h,
      fun c => ⟨!c, by cases c <;> rfl⟩⟩
  · refine Function.Bijective.comp (f := τ.circle.symm) (g := fun c =>
      ((twoFlip k).regionOf (inr (inl c))).isSome) ?_ τ.circle.symm.bijective
    show Function.Bijective fun c : Bool => ((twoFlip k).regionOf (inr (inl c))).isSome
    exact ⟨fun a b h => by cases a <;> cases b <;> first | rfl | exact Bool.noConfusion h,
      fun c => ⟨!c, by cases c <;> rfl⟩⟩
  · refine same _ _ ?_
    show ((twoFlip k).regionOf (inr (inl (τ.circle.symm C')))).isSome =
      ((twoFlip k).regionOf (inl (σ.circle.symm C))).isSome
    rw [h]
    generalize σ.circle.symm C = c
    cases c <;> rfl

end Export.ClosedCurl

end
