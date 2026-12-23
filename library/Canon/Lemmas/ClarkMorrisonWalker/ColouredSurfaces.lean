/-
Coloured connected surfaces between circles without marks.
-/
import Canon.Lemmas.ClarkMorrisonWalker.ConnectedSurfaces
import Canon.Lemmas.ClarkMorrisonWalker.DottedDiscs

/-!
# Coloured connected surfaces between circles

Surfaces coloured by two signs, opposite across every seam, glue to coloured surfaces if the colours
agree where they meet, and a connected surface stays connected if each component glued to it meets
it.  Over the Gaussian integers at `ω = i` a connected coloured surface between circles without
marks whose degree is minus the number of these circles is killed by no scalar but zero: closed by
discs without dots it is a connected coloured surface of degree zero.

## Main definitions and results

* `ClarkMorrisonWalker.DisorientedSurface.IsColouredBy`: colours of the two ends that extend.
* `ClarkMorrisonWalker.DisorientedSurface.IsColouredBy.comp`.
* `ClarkMorrisonWalker.DisorientedSurface.subsingleton_component_comp_right`,
  `subsingleton_component_comp_left`.
* `ClarkMorrisonWalker.DisCob.eq_zero_of_smul_ofSurface_coloured`: the detection.
-/

noncomputable section

namespace ClarkMorrisonWalker

open CategoryTheory Sum

namespace DisorientedSurface

variable {S T U : DisorientedSmoothing} (f : DisorientedSurface S T) (g : DisorientedSurface T U)

/-- Colours of the circles and of the sides of the marks of both ends that some colouring of the
surface takes there. -/
def IsColouredBy (Y : DisorientedSurface S T) (a : S.Circle ⊕ S.Mark × Bool → Bool)
    (b : T.Circle ⊕ T.Mark × Bool → Bool) : Prop :=
  ∃ col : Y.Colouring,
    ((∀ c, col.1 (Y.regionOf (inl c)) = a (inl c)) ∧
      ∀ m i, col.1 (Y.regionOf (sidePiece Y.seamOf (inl m) i)) = a (inr (m, i))) ∧
    (∀ c, col.1 (Y.regionOf (inr (inl c))) = b (inl c)) ∧
      ∀ m i, col.1 (Y.regionOf (sidePiece Y.seamOf (inr m) i)) = b (inr (m, i))

/-- Surfaces coloured alike where they meet glue to a coloured surface. -/
theorem IsColouredBy.comp {f : DisorientedSurface S T} {g : DisorientedSurface T U}
    {a : S.Circle ⊕ S.Mark × Bool → Bool} {b : T.Circle ⊕ T.Mark × Bool → Bool}
    {c : U.Circle ⊕ U.Mark × Bool → Bool} (hf : f.IsColouredBy a b) (hg : g.IsColouredBy b c) :
    (f.comp g).IsColouredBy a c := by
  obtain ⟨col, ⟨hac, ham⟩, hbc, hbm⟩ := hf
  obtain ⟨col', ⟨hbc', hbm'⟩, hcc, hcm⟩ := hg
  let col'' : Quot (f.RegionJoined g) → Bool := Quot.lift (Sum.elim col.1 col'.1) (by
    rintro _ _ (⟨x, rfl, rfl⟩ | ⟨m, i, rfl, rfl⟩)
    exacts [(hbc x).trans (hbc' x).symm, (hbm m i).trans (hbm' m i).symm])
  exact ⟨⟨col'', fun z => by
    induction z using Quot.ind with
    | _ z => rcases z with z | z; exacts [col.2 z, col'.2 z]⟩, ⟨hac, ham⟩, hcc, hcm⟩

/-- A connected surface glued to one each of whose components meets it stays connected. -/
theorem subsingleton_component_comp_right [Subsingleton f.Component] [Nonempty f.Component]
    (hg : Function.Surjective g.lowerComp) : Subsingleton (f.comp g).Component := by
  obtain ⟨k⟩ := ‹Nonempty f.Component›
  have key : ∀ q : Quot (f.ComponentJoined g), q = Quot.mk _ (inl k) := by
    rintro ⟨x | x⟩
    · exact congrArg (fun y => Quot.mk _ (inl y)) (Subsingleton.elim x k)
    · obtain ⟨e, rfl⟩ := hg x
      refine (Quot.sound ?_).symm
      exact ⟨e, congrArg inl (Subsingleton.elim _ _), rfl⟩
  have : Subsingleton (Quot (f.ComponentJoined g)) := ⟨fun p q => (key p).trans (key q).symm⟩
  exact (f.componentComp g).injective.subsingleton

/-- A connected surface with one each of whose components meets it glued below stays connected. -/
theorem subsingleton_component_comp_left [Subsingleton g.Component] [Nonempty g.Component]
    (hf : Function.Surjective f.upperComp) : Subsingleton (f.comp g).Component := by
  obtain ⟨k⟩ := ‹Nonempty g.Component›
  have key : ∀ q : Quot (f.ComponentJoined g), q = Quot.mk _ (inr k) := by
    rintro ⟨x | x⟩
    · obtain ⟨e, rfl⟩ := hf x
      exact Quot.sound ⟨e, rfl, congrArg inr (Subsingleton.elim _ _)⟩
    · exact congrArg (fun y => Quot.mk _ (inr y)) (Subsingleton.elim x k)
  have : Subsingleton (Quot (f.ComponentJoined g)) := ⟨fun p q => (key p).trans (key q).symm⟩
  exact (f.componentComp g).injective.subsingleton

/-- A glued surface is not empty if the lower one is not. -/
theorem nonempty_component_comp [h : Nonempty f.Component] : Nonempty (f.comp g).Component :=
  h.map fun c => (f.componentComp g).symm (Quot.mk _ (inl c))

/-- A glued surface is not empty if the upper one is not. -/
theorem nonempty_component_comp' [h : Nonempty g.Component] : Nonempty (f.comp g).Component :=
  h.map fun c => (f.componentComp g).symm (Quot.mk _ (inr c))

end DisorientedSurface

namespace DottedDiscs

open DisorientedSurface

variable {S : DisorientedSmoothing} [IsEmpty S.Source] [IsEmpty S.Sink]

/-- Discs take any colours. -/
theorem isColouredBy_cups (d : S.Circle → ℕ) (a : S.Circle ⊕ S.Mark × Bool → Bool) :
    (cups d).IsColouredBy (fun _ => true) a :=
  ⟨⟨fun c => a (inl c), fun z => z.elim⟩,
    ⟨fun c => c.elim, fun m => m.elim PEmpty.elim PEmpty.elim⟩, fun _ => rfl,
    fun m => m.elim isEmptyElim isEmptyElim⟩

/-- Discs take any colours. -/
theorem isColouredBy_caps (d : S.Circle → ℕ) (a : S.Circle ⊕ S.Mark × Bool → Bool) :
    (caps d).IsColouredBy a (fun _ => true) :=
  ⟨⟨fun c => a (inl c), fun z => z.elim⟩,
    ⟨fun _ => rfl, fun m => m.elim isEmptyElim isEmptyElim⟩, fun c => c.elim,
    fun m => m.elim PEmpty.elim PEmpty.elim⟩

/-- Every disc over the circles meets them. -/
theorem surjective_upperComp_cups (d : S.Circle → ℕ) : Function.Surjective (cups d).upperComp :=
  Quot.ind fun c => ⟨Quot.mk _ (inl c), rfl⟩

/-- Every disc under the circles meets them. -/
theorem surjective_lowerComp_caps (d : S.Circle → ℕ) : Function.Surjective (caps d).lowerComp :=
  Quot.ind fun c => ⟨Quot.mk _ (inl c), rfl⟩

/-- Discs without dots over the circles have as degree their number. -/
theorem degree_cups_zero [Finite S.Circle] :
    (cups (S := S) fun _ => 0).degree = Nat.card S.Circle := by
  have : Fintype S.Circle := Fintype.ofFinite _
  show ∑ᶠ _c : S.Circle, (1 : ℤ) - _ - 2 * ∑ᶠ _c : S.Circle, ((0 : ℕ) : ℤ) = _
  simp [finsum_eq_sum_of_fintype]

/-- Discs without dots under the circles have as degree their number. -/
theorem degree_caps_zero [Finite S.Circle] :
    (caps (S := S) fun _ => 0).degree = Nat.card S.Circle := by
  have : Fintype S.Circle := Fintype.ofFinite _
  show ∑ᶠ _c : S.Circle, (1 : ℤ) - _ - 2 * ∑ᶠ _c : S.Circle, ((0 : ℕ) : ℤ) = _
  simp [finsum_eq_sum_of_fintype]

end DottedDiscs

namespace DisCob

open DisorientedSurface DottedDiscs

variable {S T : DisorientedSmoothing} [IsEmpty S.Source] [IsEmpty S.Sink] [IsEmpty T.Source]
  [IsEmpty T.Sink] [Finite S.Circle] [Finite T.Circle]

/-- **A connected coloured surface between circles of the right degree is free** over the Gaussian
integers at `ω = i`. -/
theorem eq_zero_of_smul_ofSurface_coloured (Y : DisorientedSurface S T)
    [Subsingleton Y.Component] [Nonempty Y.Component]
    (hdeg : Y.degree + Nat.card S.Circle + Nat.card T.Circle = 0)
    {a : S.Circle ⊕ S.Mark × Bool → Bool} {b : T.Circle ⊕ T.Mark × Bool → Bool}
    (hcol : Y.IsColouredBy a b) {c : GaussianInt}
    (h : c • (ofSurface Y : (of S : DisCob GaussianInt gaussianI) ⟶ of T) = 0) : c = 0 := by
  let A := cups (S := S) fun _ => 0
  let L := caps (S := T) fun _ => 0
  let Z := (A.comp Y).comp L
  obtain ⟨col, -⟩ :=
    ((isColouredBy_cups (fun _ => 0) a).comp hcol).comp (isColouredBy_caps (fun _ => 0) b)
  have := A.subsingleton_component_comp_left Y (surjective_upperComp_cups _)
  have := A.nonempty_component_comp' Y
  have := (A.comp Y).subsingleton_component_comp_right L (surjective_lowerComp_caps _)
  have := (A.comp Y).nonempty_component_comp L
  have hZ : Z.degree = 0 := by
    have e₁ := Discs.degree_comp (DisorientedCobordism.mk A) (DisorientedCobordism.mk Y)
    have e₂ := Discs.degree_comp (DisorientedCobordism.mk (A.comp Y)) (DisorientedCobordism.mk L)
    change (A.comp Y).degree = A.degree + Y.degree at e₁
    change Z.degree = (A.comp Y).degree + L.degree at e₂
    rw [e₂, e₁, degree_cups_zero, degree_caps_zero]
    linarith
  refine (smul_ofSurface_closed_eq_zero_iff Z hZ col c).1 ?_
  have e := congrArg (fun x => (ofSurface A : (of DisorientedSmoothing.empty :
    DisCob GaussianInt gaussianI) ⟶ of S) ≫ x ≫ ofSurface L) h
  simp only [Linear.smul_comp, Linear.comp_smul, Limits.zero_comp, Limits.comp_zero] at e
  rw [← Category.assoc] at e
  refine Eq.trans (congrArg (c • ·) ?_) e
  rw [SplitSlide.ofSurface_comp (IsHomeomorphic.rfl' (Y := A.comp Y)),
    SplitSlide.ofSurface_comp (IsHomeomorphic.rfl' (Y := Z))]

end DisCob

end ClarkMorrisonWalker

end
