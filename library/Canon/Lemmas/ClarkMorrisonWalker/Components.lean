/-
The components of disoriented surfaces, seams forgotten.
-/
import Canon.ClarkMorrisonWalker.Composition
import Canon.ClarkMorrisonWalker.Insertion

/-!
# Components of disoriented surfaces

Forgetting the seams, a surface falls into components, the classes of its regions under being on
the two sides of one seam.  An end falls into cycles, its circles without marks and the circles
through its marks.  Gluing two surfaces glues their components along the middle cycles and adds
Euler characteristics.

## Main definitions and results

* `DisorientedSmoothing.EndCycle`, `DisorientedSurface.Component`, `DisorientedSurface.dotsOn`,
  `DisorientedSurface.componentEuler`;
* `DisorientedSurface.componentComp`: the components of a glued surface;
* `DisorientedSurface.eulerChar_comp`, `DisorientedSurface.eulerChar_insertPicture`.
-/

namespace ClarkMorrisonWalker

open Sum

namespace DisorientedSmoothing

variable (S : DisorientedSmoothing)

/-- The circles without marks and the marks of a smoothing. -/
abbrev Point : Type := S.Circle ⊕ S.Mark

/-- An interval leads from a source to a sink. -/
def MarkStep (a b : S.Point) : Prop :=
  ∃ x : S.Source × Bool, a = inr (inl x.1) ∧ b = inr (inr (S.interval x).1)

/-- The circles of a smoothing, with and without marks. -/
abbrev EndCycle : Type := Quot S.MarkStep

end DisorientedSmoothing

namespace DisorientedSurface

variable {S T U : DisorientedSmoothing} (Y : DisorientedSurface S T)

/-- Two regions are on the two sides of one seam. -/
def Adjacent (r r' : Y.Region) : Prop :=
  ∃ z, r = Y.regionOf (inr (inr (z, true))) ∧ r' = Y.regionOf (inr (inr (z, false)))

/-- The components of a surface, seams forgotten. -/
abbrev Component : Type := Quot Y.Adjacent

/-- The component of a region. -/
abbrev compOf (r : Y.Region) : Y.Component := Quot.mk _ r

/-- The component through a seam. -/
def seamComp (z : Y.Seam) : Y.Component := Y.compOf (Y.regionOf (inr (inr (z, true))))

/-- Both sides of a seam are in the component through it. -/
theorem compOf_side (z : Y.Seam) (b : Bool) :
    Y.compOf (Y.regionOf (inr (inr (z, b)))) = Y.seamComp z := by
  cases b
  · exact (Quot.sound ⟨z, rfl, rfl⟩).symm
  · rfl

/-- The component at a point of the lower end. -/
def lowerPoint : S.Point → Y.Component :=
  Sum.elim (fun c => Y.compOf (Y.regionOf (inl c))) fun m => Y.seamComp (Y.seamOf (inl m))

/-- The component at a point of the upper end. -/
def upperPoint : T.Point → Y.Component :=
  Sum.elim (fun c => Y.compOf (Y.regionOf (inr (inl c)))) fun m => Y.seamComp (Y.seamOf (inr m))

/-- The component at a cycle of the lower end. -/
def lowerComp : S.EndCycle → Y.Component :=
  Quot.lift Y.lowerPoint (by
    rintro _ _ ⟨x, rfl, rfl⟩
    show Y.seamComp _ = Y.seamComp _
    rw [← Y.compOf_side _ x.2, ← Y.compOf_side _ (S.interval x).2]
    exact congrArg Y.compOf (Y.regionOf_step _ _ (.inl ⟨x, rfl, rfl⟩)))

/-- The component at a cycle of the upper end. -/
def upperComp : T.EndCycle → Y.Component :=
  Quot.lift Y.upperPoint (by
    rintro _ _ ⟨x, rfl, rfl⟩
    show Y.seamComp _ = Y.seamComp _
    rw [← Y.compOf_side _ x.2, ← Y.compOf_side _ (T.interval x).2]
    exact congrArg Y.compOf (Y.regionOf_step _ _ (.inr ⟨x, rfl, rfl⟩)))

/-- The component at a cycle of either end. -/
def endComp : S.EndCycle ⊕ T.EndCycle → Y.Component := Sum.elim Y.lowerComp Y.upperComp

/-- The dots on a component. -/
noncomputable def dotsOn : Y.Component → ℕ := fiberSum Y.dots Y.compOf

/-- The Euler characteristic of a component: that of its regions, less one for each seam arc. -/
noncomputable def componentEuler (k : Y.Component) : ℤ :=
  ∑ᶠ r : {r // Y.compOf r = k}, Y.euler r -
    Nat.card {m : EndMark S T // m.isEntry = true ∧ Y.seamComp (Y.seamOf m) = k}

/-- Homeomorphic surfaces have the same components, with the same dots. -/
theorem IsHomeomorphic.exists_component {Y' : DisorientedSurface S T} (h : Y.IsHomeomorphic Y') :
    ∃ e : Y.Component ≃ Y'.Component, ∀ c, Y'.dotsOn (e c) = Y.dotsOn c := by
  obtain ⟨eZ, eR, -, hp, -, hd⟩ := h
  let e : Y.Component ≃ Y'.Component := Quot.congr eR fun r r' => by
    constructor
    · rintro ⟨z, rfl, rfl⟩
      exact ⟨eZ z, hp _, hp _⟩
    · rintro ⟨z, hr, hr'⟩
      refine ⟨eZ.symm z, eR.injective ?_, eR.injective ?_⟩
      · rw [hr, hp]; simp
      · rw [hr', hp]; simp
  refine ⟨e, fun c => ?_⟩
  rw [dotsOn, dotsOn, ← fiberSum_equiv eR e Y'.dots Y'.compOf Y.compOf (fun _ => rfl) c]
  exact congrArg (fun d => fiberSum d _ c) (funext hd)

/-- The fibre sums add up to the sum. -/
theorem finsum_fiberSum {α β A : Type*} [AddCommMonoid A] [Finite α] [Finite β] (e : α → A)
    (φ : α → β) : ∑ᶠ c, fiberSum e φ c = ∑ᶠ a, e a := by
  classical
  have := Fintype.ofFinite α
  have := Fintype.ofFinite β
  simp only [fiberSum, finsum_eq_sum_of_fintype]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => by simp

/-- The seams are entered at the sinks of the lower and the sources of the upper end. -/
theorem natCard_entry :
    Nat.card {m : EndMark S T // m.isEntry = true} = Nat.card S.Sink + Nat.card T.Source := by
  rw [← Nat.card_sum]
  refine Nat.card_congr
    { toFun := fun m => match m with
        | ⟨inl (inl _), h⟩ => absurd h (by simp [EndMark.isEntry])
        | ⟨inl (inr t), _⟩ => inl t
        | ⟨inr (inl s), _⟩ => inr s
        | ⟨inr (inr _), h⟩ => absurd h (by simp [EndMark.isEntry])
      invFun := Sum.elim (fun t => ⟨inl (inr t), rfl⟩) fun s => ⟨inr (inl s), rfl⟩
      left_inv := ?_
      right_inv := ?_ }
  · rintro ⟨(s | t) | (s | t), h⟩ <;> first | rfl | simp [EndMark.isEntry] at h
  · rintro (t | s) <;> rfl

section comp

variable (f : DisorientedSurface S T) (g : DisorientedSurface T U)

/-- Components of the two surfaces at one middle cycle. -/
def ComponentJoined (a b : f.Component ⊕ g.Component) : Prop :=
  ∃ e : T.EndCycle, a = inl (f.upperComp e) ∧ b = inr (g.lowerComp e)

/-- The components of a glued surface are those of the two, glued along the middle cycles. -/
noncomputable def componentComp : (f.comp g).Component ≃ Quot (f.ComponentJoined g) where
  toFun := Quot.lift
    (Quot.lift (fun r => Quot.mk _ (Sum.map f.compOf g.compOf r)) (by
      rintro _ _ (⟨c, rfl, rfl⟩ | ⟨m, i, rfl, rfl⟩)
      · exact Quot.sound ⟨Quot.mk _ (inl c), rfl, rfl⟩
      · exact Quot.sound ⟨Quot.mk _ (inr m), congrArg inl (f.compOf_side _ i),
          congrArg inr (g.compOf_side _ i)⟩)) (by
    rintro _ _ ⟨z, rfl, rfl⟩
    induction z using Quot.ind with
    | mk z =>
      rcases z with z | z
      · exact congrArg (fun c => Quot.mk _ (inl c)) (Quot.sound ⟨z, rfl, rfl⟩)
      · exact congrArg (fun c => Quot.mk _ (inr c)) (Quot.sound ⟨z, rfl, rfl⟩))
  invFun := Quot.lift
    (Sum.elim
      (Quot.lift (fun r => (f.comp g).compOf (Quot.mk _ (inl r)))
        (by rintro _ _ ⟨z, rfl, rfl⟩; exact Quot.sound ⟨Quot.mk _ (inl z), rfl, rfl⟩))
      (Quot.lift (fun r => (f.comp g).compOf (Quot.mk _ (inr r)))
        (by rintro _ _ ⟨z, rfl, rfl⟩; exact Quot.sound ⟨Quot.mk _ (inr z), rfl, rfl⟩))) (by
    rintro _ _ ⟨e, rfl, rfl⟩
    induction e using Quot.ind with
    | mk p =>
      rcases p with c | m
      · exact congrArg (f.comp g).compOf (Quot.sound (.inl ⟨c, rfl, rfl⟩))
      · exact congrArg (f.comp g).compOf (Quot.sound (.inr ⟨m, true, rfl, rfl⟩)))
  left_inv c := by
    induction c using Quot.ind with
    | mk r =>
      induction r using Quot.ind with
      | mk r => rcases r with r | r <;> rfl
  right_inv c := by
    induction c using Quot.ind with
    | mk c => rcases c with c | c <;> induction c using Quot.ind <;> rfl

/-- Euler characteristics add under gluing. -/
theorem eulerChar_comp : (f.comp g).eulerChar = f.eulerChar + g.eulerChar := by
  have h : ∑ᶠ C, (f.comp g).euler C =
      (∑ᶠ r, f.euler r + ∑ᶠ r, g.euler r) - 2 * (Nat.card T.Source : ℤ) := by
    have hi : ∑ᶠ _x : T.Source × Bool, (1 : ℤ) = 2 * (Nat.card T.Source : ℤ) := by
      have := Fintype.ofFinite T.Source
      simp [finsum_eq_sum_of_fintype, mul_comm]
    show ∑ᶠ C, (fiberSum (Sum.elim f.euler g.euler) (Quot.mk _) C -
      fiberSum (fun _ => (1 : ℤ)) (f.middleRegion g) C) = _
    rw [finsum_sub_distrib (Set.toFinite _) (Set.toFinite _), finsum_fiberSum, finsum_fiberSum, hi]
    have := Fintype.ofFinite f.Region
    have := Fintype.ofFinite g.Region
    simp [finsum_eq_sum_of_fintype, Fintype.sum_sum_type]
  simp only [eulerChar, h, natCard_entry, Nat.cast_add]
  have := T.natCard_source
  omega

end comp

/-- A product has Euler characteristic zero. -/
theorem eulerChar_product (S : DisorientedSmoothing) : (product S).eulerChar = 0 := by
  have := Fintype.ofFinite S.Circle
  have := Fintype.ofFinite S.Source
  simp only [eulerChar, natCard_entry]
  show ∑ᶠ r, Sum.elim (fun _ => (0 : ℤ)) (fun _ => 1) r - _ = _
  rw [finsum_eq_sum_of_fintype]
  simp [Fintype.sum_sum_type, Nat.card_eq_fintype_card, ← S.natCard_source]
  ring

/-- A picture beside a product has the Euler characteristic of the picture. -/
theorem eulerChar_insertPicture (T : DisorientedSmoothing) {M : DisorientedSmoothing}
    (P : DisorientedSurface M DisorientedSmoothing.empty) :
    (insertPicture T P).eulerChar = P.eulerChar := by
  have h := eulerChar_product T
  simp only [eulerChar, natCard_entry] at h ⊢
  have := Fintype.ofFinite (product T).Region
  have := Fintype.ofFinite P.Region
  rw [show ∑ᶠ r, (insertPicture T P).euler r =
      ∑ᶠ r, (product T).euler r + ∑ᶠ r, P.euler r by
    show ∑ᶠ r, Sum.elim (product T).euler P.euler r = _
    simp [finsum_eq_sum_of_fintype, Fintype.sum_sum_type]]
  rw [show Nat.card (T.disjointUnion M).Sink = Nat.card T.Sink + Nat.card M.Sink from Nat.card_sum,
    show Nat.card DisorientedSmoothing.empty.Source = 0 from Nat.card_eq_zero.2
      (.inl (inferInstanceAs (IsEmpty PEmpty)))]
  push_cast at h ⊢
  omega

end DisorientedSurface

end ClarkMorrisonWalker
