/-
The components of a closed surface into which a local picture is plugged.
-/
import Canon.Lemmas.ClarkMorrisonWalker.EulerBound

/-!
# A picture plugged into a closed surface

A picture between a surface below and one above gives a closed surface, whose components are those
of the two surfaces outside, glued along the rest of the curves, glued further to the components
of the picture along its curves.  Its weight modulo two is one if its Euler characteristic is twice
the number of its components and each of them has one dot.

## Main definitions and results

* `ClarkMorrisonWalker.DisorientedSurface.closedWeight`;
* `ClarkMorrisonWalker.DisorientedSurface.plugEquiv`, `closedWeight_plug`.
-/

namespace ClarkMorrisonWalker

open Sum

open scoped Classical in
/-- One if `χ` is twice the number of components and each has one dot, else zero. -/
noncomputable def componentsWeight {G : Type} (χ : ℤ) (d : G → ℕ) : ZMod 2 :=
  if χ = 2 * (Nat.card G : ℤ) ∧ ∀ g, d g = 1 then 1 else 0

/-- The weight is read along bijections. -/
theorem componentsWeight_equiv {G G' : Type} (e : G ≃ G') (χ : ℤ) (d : G → ℕ) (d' : G' → ℕ)
    (h : ∀ g, d' (e g) = d g) : componentsWeight χ d = componentsWeight χ d' := by
  classical
  unfold componentsWeight
  refine if_congr (and_congr ?_ ⟨fun hd g => ?_, fun hd g => (h g).symm.trans (hd _)⟩) rfl rfl
  · rw [Nat.card_congr e]
  · rw [← e.apply_symm_apply g, h]
    exact hd _

namespace DisorientedSurface

/-- The weight modulo two of a closed surface. -/
noncomputable def closedWeight
    (Y : DisorientedSurface DisorientedSmoothing.empty DisorientedSmoothing.empty) : ZMod 2 :=
  componentsWeight Y.eulerChar Y.dotsOn

/-- Homeomorphic closed surfaces have one weight. -/
theorem IsHomeomorphic.closedWeight_eq
    {Y Y' : DisorientedSurface DisorientedSmoothing.empty DisorientedSmoothing.empty}
    (h : Y.IsHomeomorphic Y') : Y.closedWeight = Y'.closedWeight := by
  obtain ⟨e, he⟩ := h.exists_component
  rw [closedWeight, closedWeight, h.eulerChar_eq]
  exact componentsWeight_equiv e _ _ _ he

/-- The side of an interval at its sink is in the component at its source. -/
theorem lowerPoint_source {S T : DisorientedSmoothing} (Y : DisorientedSurface S T) (t : S.Sink)
    (i : Bool) :
    Y.lowerPoint (inr (inl (S.interval.symm (t, i)).1)) = Y.lowerPoint (inr (inr t)) :=
  congrArg Y.lowerComp (Quot.sound ⟨S.interval.symm (t, i), rfl,
    by rw [Equiv.apply_symm_apply]⟩)

variable {U M : DisorientedSmoothing}
  (a : DisorientedSurface DisorientedSmoothing.empty (U.disjointUnion M))
  (b : DisorientedSurface U DisorientedSmoothing.empty) (P : DisorientedSurface M DisorientedSmoothing.empty)

/-- A point of the rest of the curves, among all of them. -/
def restPoint : U.Point → (U.disjointUnion M).Point := Sum.map inl (Sum.map inl inl)

/-- A point of the curves of a picture, among all of them. -/
def picturePoint : M.Point → (U.disjointUnion M).Point := Sum.map inr (Sum.map inr inr)

/-- The outside surfaces meet at a point of the rest of the curves. -/
def OutsideJoined (p q : a.Component ⊕ b.Component) : Prop :=
  ∃ e : U.Point, p = inl (a.upperPoint (restPoint e)) ∧ q = inr (b.lowerPoint e)

/-- The components outside the picture. -/
abbrev Outside : Type := Quot (a.OutsideJoined b)

/-- The component outside at a point of the curves of the picture. -/
def outsideAt (e : M.Point) : a.Outside b := Quot.mk _ (inl (a.upperPoint (picturePoint e)))

/-- The dots on the components outside. -/
noncomputable def outsideDots : a.Outside b → ℕ :=
  fiberSum (Sum.elim a.dotsOn b.dotsOn) (Quot.mk _)

/-- The picture meets the outside at a point of its curves. -/
def PlugJoined (p q : a.Outside b ⊕ P.Component) : Prop :=
  ∃ e : M.Point, p = inl (a.outsideAt b e) ∧ q = inr (P.lowerPoint e)

/-- The components outside and those of the picture, glued along its curves. -/
abbrev Plug : Type := Quot (a.PlugJoined b P)

/-- The dots on the glued components. -/
noncomputable def plugDots : a.Plug b P → ℕ :=
  fiberSum (Sum.elim (a.outsideDots b) P.dotsOn) (Quot.mk _)

/-- The closed surface with the picture plugged in. -/
noncomputable def plug : DisorientedSurface DisorientedSmoothing.empty DisorientedSmoothing.empty :=
  a.comp ((insertPicture U P).comp b)

/-- The component of a region of the product on the rest of the curves. -/
def productToPlug : (product U).Region → a.Plug b P :=
  Sum.elim (fun c => Quot.mk _ (inl (Quot.mk _ (inr (b.lowerPoint (inl c))))))
    fun x => Quot.mk _ (inl (Quot.mk _ (inr (b.lowerPoint (inr (inl x.1))))))

/-- A strip of the product lies in the component of its mark above. -/
theorem productToPlug_side (m : U.Mark) (i : Bool) :
    a.productToPlug b P ((product U).regionOf (inr (inr (m, i)))) =
      Quot.mk _ (inl (Quot.mk _ (inr (b.lowerPoint (inr m))))) := by
  rcases m with s | t
  · rfl
  · exact congrArg (fun c => Quot.mk _ (inl (Quot.mk _ (inr c)))) (b.lowerPoint_source t i)

/-- The component of a region of the picture beside the product, glued to the upper surface. -/
def innerToPlug : Quot ((insertPicture U P).RegionJoined b) → a.Plug b P :=
  Quot.lift
    (Sum.elim (Sum.elim (a.productToPlug b P) fun r => Quot.mk _ (inr (P.compOf r)))
      fun r => Quot.mk _ (inl (Quot.mk _ (inr (b.compOf r))))) (by
    rintro _ _ (⟨c, rfl, rfl⟩ | ⟨m, i, rfl, rfl⟩)
    · rfl
    · refine (a.productToPlug_side b P m i).trans ?_
      exact congrArg (fun c => Quot.mk _ (inl (Quot.mk _ (inr c)))) (b.compOf_side _ i).symm)

/-- The components of the plugged surface are those outside and of the picture, glued. -/
noncomputable def plugEquiv : (a.plug b P).Component ≃ a.Plug b P where
  toFun := Quot.lift
    (Quot.lift
      (Sum.elim (fun r => Quot.mk _ (inl (Quot.mk _ (inl (a.compOf r))))) (a.innerToPlug b P)) (by
      rintro _ _ (⟨c, rfl, rfl⟩ | ⟨m, i, rfl, rfl⟩)
      · rcases c with c | c
        · exact congrArg (fun k => Quot.mk _ (inl k)) (Quot.sound ⟨inl c, rfl, rfl⟩)
        · exact Quot.sound ⟨inl c, rfl, rfl⟩
      · have key : Quot.mk (a.PlugJoined b P) (inl (Quot.mk _ (inl (a.compOf
            (a.regionOf (sidePiece a.seamOf (inr m) i)))))) =
              Quot.mk _ (inl (Quot.mk _ (inl (a.upperPoint (inr m))))) :=
          congrArg (fun k => Quot.mk _ (inl (Quot.mk _ (inl k)))) (a.compOf_side _ i)
        refine key.trans ?_
        rcases m with (s | s) | (t | t)
        · exact (congrArg (fun k => Quot.mk _ (inl k)) (Quot.sound ⟨inr (inl s), rfl, rfl⟩)).trans
            (a.productToPlug_side b P (inl s) i).symm
        · exact (Quot.sound ⟨inr (inl s), rfl, rfl⟩).trans
            (congrArg (fun k => Quot.mk _ (inr k)) (P.compOf_side _ i).symm)
        · exact (congrArg (fun k => Quot.mk _ (inl k)) (Quot.sound ⟨inr (inr t), rfl, rfl⟩)).trans
            (a.productToPlug_side b P (inr t) i).symm
        · exact (Quot.sound ⟨inr (inr t), rfl, rfl⟩).trans
            (congrArg (fun k => Quot.mk _ (inr k)) (P.compOf_side _ i).symm))) (by
    rintro _ _ ⟨z, rfl, rfl⟩
    induction z using Quot.ind with
    | mk z =>
      rcases z with z | z
      · exact congrArg (fun k => Quot.mk _ (inl (Quot.mk _ (inl k)))) (Quot.sound ⟨z, rfl, rfl⟩)
      · induction z using Quot.ind with
        | mk z =>
          rcases z with (m | z) | z
          · exact (a.productToPlug_side b P m true).trans (a.productToPlug_side b P m false).symm
          · exact congrArg (fun k => Quot.mk _ (inr k)) (Quot.sound ⟨z, rfl, rfl⟩)
          · exact congrArg (fun k => Quot.mk _ (inl (Quot.mk _ (inr k))))
              (Quot.sound ⟨z, rfl, rfl⟩))
  invFun := Quot.lift
    (Sum.elim
      (Quot.lift
        (Sum.elim
          (Quot.lift (fun r => (a.plug b P).compOf (Quot.mk _ (inl r)))
            (by rintro _ _ ⟨z, rfl, rfl⟩; exact Quot.sound ⟨Quot.mk _ (inl z), rfl, rfl⟩))
          (Quot.lift (fun r => (a.plug b P).compOf (Quot.mk _ (inr (Quot.mk _ (inr r)))))
            (by rintro _ _ ⟨z, rfl, rfl⟩
                exact Quot.sound ⟨Quot.mk _ (inr (Quot.mk _ (inr z))), rfl, rfl⟩))) (by
        rintro _ _ ⟨(c | m), rfl, rfl⟩
        · exact congrArg (a.plug b P).compOf ((Quot.sound (.inl ⟨inl c, rfl, rfl⟩)).trans
            (congrArg (fun r => Quot.mk _ (inr r)) (Quot.sound (.inl ⟨c, rfl, rfl⟩))))
        · rcases m with s | t
          · exact congrArg (a.plug b P).compOf ((Quot.sound (.inr ⟨inl (inl s), true, rfl, rfl⟩)).trans
              (congrArg (fun r => Quot.mk _ (inr r)) (Quot.sound (.inr ⟨inl s, true, rfl, rfl⟩))))
          · exact congrArg (a.plug b P).compOf ((Quot.sound (.inr ⟨inr (inl t), true, rfl, rfl⟩)).trans
              (congrArg (fun r => Quot.mk _ (inr r)) (Quot.sound (.inr ⟨inr t, true, rfl, rfl⟩))))))
      (Quot.lift (fun r => (a.plug b P).compOf (Quot.mk _ (inr (Quot.mk _ (inl (inr r))))))
        (by rintro _ _ ⟨z, rfl, rfl⟩
            exact Quot.sound ⟨Quot.mk _ (inr (Quot.mk _ (inl (inr z)))), rfl, rfl⟩))) (by
    rintro _ _ ⟨(c | m), rfl, rfl⟩
    · exact congrArg (a.plug b P).compOf (Quot.sound (.inl ⟨inr c, rfl, rfl⟩))
    · rcases m with s | t
      · exact congrArg (a.plug b P).compOf (Quot.sound (.inr ⟨inl (inr s), true, rfl, rfl⟩))
      · exact congrArg (a.plug b P).compOf (Quot.sound (.inr ⟨inr (inr t), true, rfl, rfl⟩)))
  left_inv C := by
    induction C using Quot.ind with
    | mk r =>
      induction r using Quot.ind with
      | mk r =>
        rcases r with r | r
        · rfl
        · induction r using Quot.ind with
          | mk r =>
            rcases r with ((c | ⟨s, i⟩) | r) | r
            · exact congrArg (fun r => (a.plug b P).compOf (Quot.mk _ (inr r)))
                (Quot.sound (.inl ⟨c, rfl, rfl⟩)).symm
            · refine Eq.trans ?_ (congrArg (fun r => (a.plug b P).compOf (Quot.mk _ (inr r)))
                (Quot.sound (.inr ⟨inl s, i, rfl, rfl⟩)).symm)
              cases i
              · exact Quot.sound ⟨Quot.mk _ (inr (Quot.mk _ (inr (b.seamOf (inl (inl s)))))),
                  rfl, rfl⟩
              · rfl
            · rfl
            · rfl
  right_inv C := by
    induction C using Quot.ind with
    | mk C =>
      rcases C with C | C
      · induction C using Quot.ind with
        | mk C => rcases C with C | C <;> induction C using Quot.ind <;> rfl
      · induction C using Quot.ind
        rfl

/-- The dots of the plugged surface are those outside and of the picture. -/
theorem dotsOn_plug (C : (a.plug b P).Component) :
    (a.plug b P).dotsOn C = a.plugDots b P (a.plugEquiv b P C) := by
  have key : ∀ {A Z B E Q R D : Type} [Finite A] [Finite Z] [Finite B] [Finite E] [Finite Q]
      [Finite R] (e : A → ℕ) (p : B → ℕ) (q : E → ℕ) (m₁ : (Z ⊕ B) ⊕ E → Q) (m₂ : A ⊕ Q → R)
      (g : R → D) (c : D),
      fiberSum (fiberSum (Sum.elim e (fiberSum (Sum.elim (Sum.elim (fun _ => 0) p) q) m₁)) m₂) g c =
        fiberSum e (fun x => g (m₂ (inl x))) c +
          (fiberSum p (fun x => g (m₂ (inr (m₁ (inl (inr x)))))) c +
            fiberSum q (fun x => g (m₂ (inr (m₁ (inr x))))) c) := by
    intros
    simp only [fiberSum_fiberSum, fiberSum_elim, fiberSum_zero, zero_add]
    rfl
  have hQ : Finite (Quot ((insertPicture U P).RegionJoined b)) :=
    Finite.of_surjective (Quot.mk _) Quot.mk_surjective
  have hR : Finite (Quot (a.RegionJoined ((insertPicture U P).comp b))) :=
    (a.comp ((insertPicture U P).comp b)).finite_region
  refine (@key a.Region (product U).Region P.Region b.Region _ _ _ _ _ _ _ hQ hR a.dots P.dots b.dots (Quot.mk _) (Quot.mk _) (a.plug b P).compOf C).trans ?_
  rw [plugDots, fiberSum_elim, outsideDots, fiberSum_fiberSum, fiberSum_elim, dotsOn, dotsOn,
    dotsOn, fiberSum_fiberSum, fiberSum_fiberSum, fiberSum_fiberSum]
  have h : ∀ {α : Type} (e : α → ℕ) (φ : α → a.Plug b P) (ψ : α → (a.plug b P).Component),
      (∀ x, φ x = a.plugEquiv b P (ψ x)) →
        fiberSum e φ (a.plugEquiv b P C) = fiberSum e ψ C :=
    fun e φ ψ h => fiberSum_read _ e φ ψ h C
  erw [h a.dots _ (fun r => (a.plug b P).compOf (Quot.mk _ (inl r))) fun _ => rfl,
    h b.dots _ (fun r => (a.plug b P).compOf (Quot.mk _ (inr (Quot.mk _ (inr r))))) fun _ => rfl,
    h P.dots _ (fun r => (a.plug b P).compOf (Quot.mk _ (inr (Quot.mk _ (inl (inr r))))))
      fun _ => rfl]
  ring!

/-- The weight of a plugged surface in terms of the picture and the outside. -/
theorem closedWeight_plug : (a.plug b P).closedWeight =
    componentsWeight (a.eulerChar + b.eulerChar + P.eulerChar) (a.plugDots b P) := by
  rw [closedWeight, show (a.plug b P).eulerChar = a.eulerChar + b.eulerChar + P.eulerChar by
    rw [plug, eulerChar_comp, eulerChar_comp, eulerChar_insertPicture]; ring]
  exact componentsWeight_equiv (a.plugEquiv b P) _ _ _ fun C => (a.dotsOn_plug b P C).symm

/-- The plugged surface obeys the bound. -/
theorem eulerChar_plug_le (P : DisorientedSurface M DisorientedSmoothing.empty) :
    a.eulerChar + b.eulerChar + P.eulerChar ≤ 2 * (Nat.card (a.Plug b P) : ℤ) := by
  have h := (a.plug b P).eulerChar_add_le
  have he : (a.plug b P).eulerChar = a.eulerChar + b.eulerChar + P.eulerChar := by
    rw [plug, eulerChar_comp, eulerChar_comp, eulerChar_insertPicture]; ring
  have hc := Nat.card_congr (a.plugEquiv b P)
  have hz : Nat.card DisorientedSmoothing.empty.EndCycle = 0 := Nat.card_eq_zero.2
    (.inl ⟨fun e => Quot.inductionOn e fun p => p.elim PEmpty.elim
      (Sum.elim PEmpty.elim PEmpty.elim)⟩)
  change (a.plug b P).eulerChar + _ + _ ≤
    2 * (Nat.card (a.plug b P).Component : ℤ) at h
  rw [he, hc, hz] at h
  simpa using h

end DisorientedSurface

end ClarkMorrisonWalker
