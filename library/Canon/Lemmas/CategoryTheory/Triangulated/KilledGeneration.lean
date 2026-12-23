import Canon.Lemmas.CategoryTheory.Triangulated.IsoLocus
import Canon.Lemmas.DerivedGeometry.SingularSupport.NilpotentCone
import Mathlib.CategoryTheory.Localization.Triangulated
import Mathlib.CategoryTheory.MorphismProperty.Retract

/-!
# Objects killed by a natural map with cones in a thick subcategory

Let `η : 𝟭 ⟶ shiftFunctor C a` be any natural map and `Q` a thick subcategory containing the
cones of `η` at all shifts of the objects of a class `S`. In the quotient by `Q` the objects at
whose shifts `η` is invertible form a thick subcategory by the five lemma, so it contains what
`S` generates; where `η` moreover vanishes the object is zero there, that is, it lies in `Q`.

## Main results

* `CategoryTheory.ShiftedEndomorphism.isTriangulated_coneLocus`: the subcategory.
* `CategoryTheory.ShiftedEndomorphism.prop_of_app_eq_zero`: the killed objects lie in `Q`.
* `CategoryTheory.ShiftedEndomorphism.prop_of_killed_steps`: finitely many maps in turn.
-/

namespace CategoryTheory.ShiftedEndomorphism

open Category Limits Pretriangulated ZeroObject

variable {C : Type*} [Category* C] [HasShift C ℤ] [HasZeroObject C] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [IsTriangulated C]
  (Q : ObjectProperty C) [Q.IsTriangulated] {a : ℤ} (η : 𝟭 C ⟶ shiftFunctor C a)

/-- The objects at all of whose shifts a natural map is invertible in the quotient by `Q`. -/
def coneLocus : ObjectProperty C := fun X => ∀ m : ℤ, IsIso (Q.trW.Q.map (η.app (X⟦m⟧)))

omit [IsTriangulated C] [Q.IsTriangulated] in
/-- The objects with all cones in `Q` lie in the locus. -/
theorem coneLocus_of_trW {X : C} (h : ∀ m : ℤ, Q.trW (η.app (X⟦m⟧))) : coneLocus Q η X :=
  fun m => Localization.inverts Q.trW.Q Q.trW _ (h m)

instance : (coneLocus Q η).IsClosedUnderIsomorphisms where
  of_iso e h m :=
    (NatTrans.isIso_app_iff_of_iso (Functor.whiskerRight η Q.trW.Q)
      ((shiftFunctor C m).mapIso e)).1 (h m)

/-- The locus is a triangulated subcategory. -/
instance isTriangulated_coneLocus : (coneLocus Q η).IsTriangulated where
  exists_zero := ⟨0, isZero_zero C, fun m =>
    ⟨0, (Q.trW.Q.map_isZero ((shiftFunctor C m).map_isZero (isZero_zero C))).eq_of_src _ _,
      (Q.trW.Q.map_isZero ((shiftFunctor C a).map_isZero
        ((shiftFunctor C m).map_isZero (isZero_zero C)))).eq_of_src _ _⟩⟩
  isStableUnderShiftBy m :=
    { le_shift := fun X h n => (NatTrans.isIso_app_iff_of_iso (Functor.whiskerRight η Q.trW.Q)
        ((shiftFunctorAdd C m n).app X)).1 (h (m + n)) }
  ext₂' T hT h₁ h₃ := ObjectProperty.le_isoClosure _ _ fun n => by
    let τ : Q.trW.Q ⟶ shiftFunctor C a ⋙ Q.trW.Q :=
      Q.trW.Q.leftUnitor.inv ≫ Functor.whiskerRight η Q.trW.Q
    have : Q.trW.Q.IsTriangulated := inferInstance
    have : Q.trW.Q.Additive := inferInstance
    have key : ∀ X, IsIso (τ.app X) ↔ IsIso (Q.trW.Q.map (η.app X)) := fun X => by
      simp [τ]
    have hG : ∀ T ∈ distTriang C, ∀ {Z : Q.trW.Localization}
        (g : Z ⟶ (shiftFunctor C a ⋙ Q.trW.Q).obj T.obj₂),
        g ≫ (shiftFunctor C a ⋙ Q.trW.Q).map T.mor₂ = 0 →
          ∃ h, g = h ≫ (shiftFunctor C a ⋙ Q.trW.Q).map T.mor₁ := by
      intro T hT Z g hg
      obtain ⟨h, hh⟩ := NatTrans.exists_lift_of_comp_map_eq_zero Q.trW.Q
        (Triangle.shift_distinguished T hT a) g (by
          change g ≫ Q.trW.Q.map ((a.negOnePow : ℤ) • T.mor₂⟦a⟧' ) = 0
          refine (congrArg (g ≫ ·) Q.trW.Q.map_zsmul).trans ?_
          exact (Preadditive.comp_zsmul _ _ _).trans (smul_eq_zero_of_right _ hg))
      refine ⟨(a.negOnePow : ℤ) • h, hh.trans ?_⟩
      change h ≫ Q.trW.Q.map ((a.negOnePow : ℤ) • T.mor₁⟦a⟧' ) = _
      refine (congrArg (h ≫ ·) Q.trW.Q.map_zsmul).trans ?_
      exact (Preadditive.comp_zsmul _ _ _).trans (Preadditive.zsmul_comp _ _ _).symm
    refine (key _).1 (τ.isIso_app_obj₂_of_exact
      (fun _ hT => NatTrans.exists_lift_of_comp_map_eq_zero Q.trW.Q hT) hG
      (Triangle.shift_distinguished T hT n) ?_ ((key _).2 (h₁ n)) ((key _).2 (h₃ n)) ?_)
    · exact (NatTrans.isIso_app_iff_of_iso τ ((shiftFunctorAdd C n (-1)).app _)).1
        ((key _).2 (h₃ _))
    · exact (NatTrans.isIso_app_iff_of_iso τ ((shiftFunctorAdd C n 1).app _)).1
        ((key _).2 (h₁ _))

instance : (coneLocus Q η).IsStableUnderRetracts where
  of_retract r h m := by
    have := h m
    exact MorphismProperty.IsStableUnderRetracts.of_retract
      (P := MorphismProperty.isomorphisms Q.trW.Localization)
      { i := Arrow.homMk (u := Q.trW.Q.map (r.i⟦m⟧' ))
          (v := Q.trW.Q.map (r.i⟦m⟧' ⟦a⟧' )) (by
            exact (Functor.whiskerRight η Q.trW.Q).naturality (r.i⟦m⟧' ))
        r := Arrow.homMk (u := Q.trW.Q.map (r.r⟦m⟧' ))
          (v := Q.trW.Q.map (r.r⟦m⟧' ⟦a⟧' )) (by
            exact (Functor.whiskerRight η Q.trW.Q).naturality (r.r⟦m⟧' ))
        retract := Arrow.hom_ext _ _ ((r.map (shiftFunctor C m)).map Q.trW.Q).retract
          (((r.map (shiftFunctor C m)).map (shiftFunctor C a)).map Q.trW.Q).retract } this

/-- An object of the locus at which the map vanishes lies in `Q`. -/
theorem prop_of_app_eq_zero [Q.IsStableUnderRetracts] {c : C} (hc : coneLocus Q η c)
    (h₀ : η.app c = 0) : Q c := by
  have := hc 0
  have : IsIso (Q.trW.Q.map (η.app c)) :=
    (NatTrans.isIso_app_iff_of_iso (Functor.whiskerRight η Q.trW.Q)
      ((shiftFunctorZero C ℤ).app c)).1 this
  rw [h₀, Functor.map_zero] at this
  have hz : Q.trW.Q.map (𝟙 c) = Q.trW.Q.map 0 := by
    rw [Functor.map_zero, ← cancel_mono (0 : Q.trW.Q.obj c ⟶ Q.trW.Q.obj (c⟦a⟧)), comp_zero,
      comp_zero]
  obtain ⟨Y, s, hs, e⟩ := (MorphismProperty.map_eq_iff_postcomp Q.trW.Q Q.trW _ _).1 hz
  rw [id_comp, zero_comp] at e
  subst e
  exact Q.prop_of_trW_zero hs

omit Q η in
/-- Let `c` be built from `G 0` and killed by natural maps `θ i` whose cones on `G i` are built
from `G (i + 1)`. Then `c` is built from the last class. -/
theorem prop_of_killed_steps {r : ℕ} {d : Fin r → ℤ} (θ : ∀ i, 𝟭 C ⟶ shiftFunctor C (d i))
    (G : ℕ → ObjectProperty C) {c : C} (h₀ : ∀ i, (θ i).app c = 0)
    (hc : ∀ (Q : ObjectProperty C) [Q.IsTriangulated] [Q.IsStableUnderRetracts], G 0 ≤ Q → Q c)
    (hstep : ∀ (i : Fin r) (Q : ObjectProperty C) [Q.IsTriangulated] [Q.IsStableUnderRetracts],
      G (i + 1) ≤ Q → ∀ X, G i X → ∀ m : ℤ, Q.trW ((θ i).app (X⟦m⟧)))
    (Q : ObjectProperty C) [Q.IsTriangulated] [Q.IsStableUnderRetracts] (hQ : G r ≤ Q) : Q c := by
  suffices h : ∀ s ≤ r, ∀ (Q : ObjectProperty C) [Q.IsTriangulated] [Q.IsStableUnderRetracts],
      G s ≤ Q → Q c from h r le_rfl Q hQ
  intro s hs
  induction s with
  | zero => exact hc
  | succ s ih =>
    intro Q _ _ hQ
    exact prop_of_app_eq_zero Q (θ ⟨s, hs⟩)
      (ih (by omega) (coneLocus Q (θ ⟨s, hs⟩))
        fun X hX => coneLocus_of_trW Q _ (hstep ⟨s, hs⟩ Q hQ X hX))
      (h₀ _)

end CategoryTheory.ShiftedEndomorphism
