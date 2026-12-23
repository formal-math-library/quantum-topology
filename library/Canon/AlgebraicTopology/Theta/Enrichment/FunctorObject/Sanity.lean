import Canon.AlgebraicTopology.Theta.Enrichment.FunctorObject
import Canon.AlgebraicTopology.Theta.Enrichment.Sanity
import Mathlib.AlgebraicTopology.SimplicialSet.NerveCodiscrete
import Mathlib.CategoryTheory.Limits.Shapes.FunctorToTypes
import Mathlib.CategoryTheory.Limits.Types.Pushouts
import Mathlib.CategoryTheory.Monad.Types

universe u

open CategoryTheory Limits Opposite Simplicial

namespace CategoryTheory

namespace NFoldSimplicialObject

variable (n : ℕ)

/-- `Fun_∗(C, ∗) = ∗` for every well-pointed `C`: both sides of the currying bijection are
singletons, since `Q` sends the terminal pointed object to one.
See more: Ayala–Francis, The cobordism hypothesis, §5.1, equation (21), p. 30.
Catalogue: qt-def-pointed-self-enrichment-of-pointed-n-k-categories-via-smash. -/
noncomputable def pointedFunctorCategoryToZero
    (C : Under (⊤_ (NFoldSimplicialObject n DeltaGenerated.{u}))) (hC : IsWellPointed C) :
    PointedFunctorCategory C (pointedZero n) hC where
  obj := pointedZero n
  obj_wellPointed := isWellPointed_pointedZero n
  curry K _ :=
    haveI := (pointedWeakEquivalences n).subsingleton_Q_hom_of_isTerminal
      (isTerminalPointedZero n) K
    haveI := (pointedWeakEquivalences n).subsingleton_Q_hom_of_isTerminal
      (isTerminalPointedZero n) (Under.smash.obj (K, C))
    { toFun := fun _ => (pointedWeakEquivalences n).Q.map ((isTerminalPointedZero n).from K)
      invFun := fun _ => (pointedWeakEquivalences n).Q.map
        ((isTerminalPointedZero n).from (Under.smash.obj (K, C)))
      left_inv := fun _ => Subsingleton.elim _ _
      right_inv := fun _ => Subsingleton.elim _ _ }
  curry_symm_comp _ K' _ _ _ _ := by
    have := (pointedWeakEquivalences n).subsingleton_Q_hom_of_isTerminal
      (isTerminalPointedZero n) (Under.smash.obj (K', C))
    exact Subsingleton.elim _ _

/-- Existence at the terminal target: `Fun_∗(C, ∗)` exists for every `n` and every well-pointed
`C`.
See more: Ayala–Francis, The cobordism hypothesis, §5.1, equation (21), p. 30.
Catalogue: qt-def-pointed-self-enrichment-of-pointed-n-k-categories-via-smash. -/
theorem nonempty_pointedFunctorCategory_pointedZero
    (C : Under (⊤_ (NFoldSimplicialObject n DeltaGenerated.{u}))) (hC : IsWellPointed C) :
    Nonempty (PointedFunctorCategory C (pointedZero n) hC) :=
  ⟨pointedFunctorCategoryToZero n C hC⟩

variable {n}

/-- Uniqueness at the terminal target: every `Fun_∗(C, ∗)` is the point in `Ho_∗`, since
`Ho_∗(Fun_∗(C, ∗), Fun_∗(C, ∗)) ≃ Ho_∗(Fun_∗(C, ∗) ∧ C, ∗)` is a singleton.
See more: Ayala–Francis, The cobordism hypothesis, §5.1, equation (21), p. 30.
Catalogue: qt-def-pointed-self-enrichment-of-pointed-n-k-categories-via-smash. -/
theorem PointedFunctorCategory.nonempty_iso_pointedZero
    {C : Under (⊤_ (NFoldSimplicialObject n DeltaGenerated.{u}))} {hC : IsWellPointed C}
    (P : PointedFunctorCategory C (pointedZero n) hC) :
    Nonempty ((pointedWeakEquivalences n).Q.obj P.obj ≅
      (pointedWeakEquivalences n).Q.obj (pointedZero n)) := by
  have := (pointedWeakEquivalences n).subsingleton_Q_hom_of_isTerminal
    (isTerminalPointedZero n) (Under.smash.obj (P.obj, C))
  have : Subsingleton ((pointedWeakEquivalences n).Q.obj P.obj ⟶
      (pointedWeakEquivalences n).Q.obj P.obj) :=
    (P.curry P.obj P.obj_wellPointed).symm.subsingleton
  have := (pointedWeakEquivalences n).subsingleton_Q_hom_of_isTerminal
    (isTerminalPointedZero n) (pointedZero n)
  exact ⟨{ hom := (pointedWeakEquivalences n).Q.map ((isTerminalPointedZero n).from P.obj)
           inv := (pointedWeakEquivalences n).Q.map ((isInitialPointedZero n).to P.obj)
           hom_inv_id := Subsingleton.elim _ _
           inv_hom_id := Subsingleton.elim _ _ }⟩

/-- A strict map `φ : Fun_∗(C, D) → Fun_∗'(C, D)` compatible with the two evaluations identifies
the two uncurryings of every strict map `u : K → Fun_∗(C, D)`.
See more: Ayala–Francis, The cobordism hypothesis, §5.1, equation (21), p. 30.
Catalogue: qt-def-pointed-self-enrichment-of-pointed-n-k-categories-via-smash. -/
theorem PointedFunctorCategory.curry_symm_map_comp
    {C D : Under (⊤_ (NFoldSimplicialObject n DeltaGenerated.{u}))} {hC : IsWellPointed C}
    (P P' : PointedFunctorCategory C D hC) (φ : P.obj ⟶ P'.obj)
    (hφ : (pointedWeakEquivalences n).Q.map
        (Under.smash.map (X := (P.obj, C)) (Y := (P'.obj, C)) (φ, 𝟙 C)) ≫
          (P'.curry P'.obj P'.obj_wellPointed).symm (𝟙 _) =
        (P.curry P.obj P.obj_wellPointed).symm (𝟙 _))
    {K : Under (⊤_ (NFoldSimplicialObject n DeltaGenerated.{u}))} (hK : IsWellPointed K)
    (u : K ⟶ P.obj) :
    (P'.curry K hK).symm ((pointedWeakEquivalences n).Q.map (u ≫ φ)) =
      (P.curry K hK).symm ((pointedWeakEquivalences n).Q.map u) := by
  have h' := P'.curry_symm_comp P'.obj_wellPointed hK (u ≫ φ) (𝟙 _)
  have h := P.curry_symm_comp P.obj_wellPointed hK u (𝟙 _)
  rw [Category.comp_id] at h' h
  rw [h', h, ← hφ, ← Category.assoc, ← Functor.map_comp, ← Functor.map_comp]
  rfl

end NFoldSimplicialObject

open NFoldSimplicialObject in
/-- Degenerate witness: `Fun_∗(∗, ∗) = ∗` for the zero pointed 0-fold space; both sides of the
currying bijection are singletons, since `Q` sends the terminal pointed object to one.
See more: Ayala–Francis, The cobordism hypothesis, §5.1, equation (21), p. 30.
Catalogue: qt-def-pointed-self-enrichment-of-pointed-n-k-categories-via-smash. -/
noncomputable def pointedFunctorCategoryZero :
    PointedFunctorCategory (pointedZero.{0} 0) (pointedZero.{0} 0)
      (isWellPointed_pointedZero 0) where
  obj := pointedZero 0
  obj_wellPointed := isWellPointed_pointedZero 0
  curry K _ :=
    haveI := (pointedWeakEquivalences 0).subsingleton_Q_hom_of_isTerminal
      (isTerminalPointedZero 0) K
    haveI := (pointedWeakEquivalences 0).subsingleton_Q_hom_of_isTerminal
      (isTerminalPointedZero 0) (Under.smash.obj (K, pointedZero 0))
    { toFun := fun _ => (pointedWeakEquivalences 0).Q.map ((isTerminalPointedZero 0).from K)
      invFun := fun _ => (pointedWeakEquivalences 0).Q.map
        ((isTerminalPointedZero 0).from (Under.smash.obj (K, pointedZero 0)))
      left_inv := fun _ => Subsingleton.elim _ _
      right_inv := fun _ => Subsingleton.elim _ _ }
  curry_symm_comp _ K' _ _ _ _ := by
    have := (pointedWeakEquivalences 0).subsingleton_Q_hom_of_isTerminal
      (isTerminalPointedZero 0) (Under.smash.obj (K', pointedZero 0))
    exact Subsingleton.elim _ _

namespace SmoothMultisimplicialPresheaf

variable {ι : Type}

/-- `Fun⊗_uple(X, Y)` is the Day internal hom from `X` into the replacement `R(Y)`, not into `Y`.
See more: Grady–Pavlov, Extended field theories are local, Definition 2.4.1, p. 12.
Catalogue: qt-def-uple-functor-object. -/
theorem upleFunctorObject_eq (X : SmoothMultisimplicialPresheaf ι)
    {Y : SmoothMultisimplicialPresheaf ι} (R : FibrantReplacement Y) :
    upleFunctorObject X R = ((internalHom ι).obj (op X)).obj R.obj :=
  rfl

/-- `Fun⊗_uple(X, Y)` depends on the replacement only through the fibrant object `R(Y)`.
See more: Grady–Pavlov, Extended field theories are local, Definition 2.4.1, p. 12.
Catalogue: qt-def-uple-functor-object. -/
theorem upleFunctorObject_congr (X : SmoothMultisimplicialPresheaf ι)
    {Y : SmoothMultisimplicialPresheaf ι} (R R' : FibrantReplacement Y) (h : R.obj = R'.obj) :
    upleFunctorObject X R = upleFunctorObject X R' := by
  rw [upleFunctorObject_eq, upleFunctorObject_eq, h]

/-- Identities are uple weak equivalences.
See more: Grady–Pavlov, Extended field theories are local, Definition 2.4.1, p. 12.
Catalogue: qt-def-uple-functor-object. -/
theorem upleWeakEquivalences_id (Y : SmoothMultisimplicialPresheaf ι) :
    upleWeakEquivalences ι (𝟙 Y) := fun Z _ => by
  have : SimplicialPresheaf.mappingSpacePrecomp (𝟙 Y) Z = 𝟙 _ :=
    Enriched.FunctorCategory.enriched_id_comp SSet.{0} _ _
  rw [this]
  intro _ _
  refine ⟨fun g => ⟨g, ?_⟩, fun h h' H => ?_⟩
  · simpa only [Category.id_comp] using
      (⟨SSet.RelativeMorphism.Homotopy.refl _⟩ : Nonempty (SSet.Homotopy g g))
  · simpa only [Category.id_comp] using H

/-- The identity replacement `Y → Y` of a uple-fibrant `Y`.
See more: Grady–Pavlov, Extended field theories are local, Definition 2.4.1, p. 12.
Catalogue: qt-def-uple-functor-object. -/
noncomputable def FibrantReplacement.ofFibrant {Y : SmoothMultisimplicialPresheaf ι}
    (hY : upleFibrations ι (terminal.from Y)) : FibrantReplacement Y where
  obj := Y
  map := 𝟙 Y
  weakEquivalence := upleWeakEquivalences_id Y
  fibrant := hY

/-- For uple-fibrant `Y`, the identity is a fibrant replacement and `Fun⊗_uple(X, Y) = Hom(X, Y)`.
See more: Grady–Pavlov, Extended field theories are local, Definition 2.4.1, p. 12.
Catalogue: qt-def-uple-functor-object. -/
theorem upleFunctorObject_ofFibrant (X : SmoothMultisimplicialPresheaf ι)
    {Y : SmoothMultisimplicialPresheaf ι} (hY : upleFibrations ι (terminal.from Y)) :
    upleFunctorObject X (FibrantReplacement.ofFibrant hY) = ((internalHom ι).obj (op X)).obj Y :=
  rfl

variable (ι) in
/-- The terminal presheaf is uple-fibrant, for every index type `ι`: every lifting problem
against `∗ → ∗` is solved by `∗`.
See more: Grady–Pavlov, Extended field theories are local, Definition 2.4.1, p. 12.
Catalogue: qt-def-uple-functor-object. -/
theorem upleFibrations_terminal :
    upleFibrations ι (terminal.from (⊤_ (SmoothMultisimplicialPresheaf ι))) := by
  intro _ _ _ _
  refine ⟨fun {_ _} _ => ?_⟩
  exact ⟨⟨{ l := terminal.from _
            fac_left := terminal.hom_ext _ _
            fac_right := terminal.hom_ext _ _ }⟩⟩

variable (ι) in
/-- The terminal witness for every index type `ι`: the terminal presheaf has a fibrant
replacement (itself, by the identity).
See more: Grady–Pavlov, Extended field theories are local, Definition 2.4.1, p. 12.
Catalogue: qt-def-uple-functor-object. -/
theorem nonempty_fibrantReplacement_terminal :
    Nonempty (FibrantReplacement (⊤_ (SmoothMultisimplicialPresheaf ι))) :=
  ⟨FibrantReplacement.ofFibrant (upleFibrations_terminal ι)⟩

end SmoothMultisimplicialPresheaf

/-- Degenerate witness: the terminal presheaf (`d = 1`) is its own fibrant replacement, by the
identity; it is uple-fibrant since every lifting problem against `∗ → ∗` is solved by `∗`.
See more: Grady–Pavlov, Extended field theories are local, Definition 2.4.1, p. 12.
Catalogue: qt-def-uple-functor-object. -/
noncomputable def fibrantReplacementTerminal :
    SmoothMultisimplicialPresheaf.FibrantReplacement
      (⊤_ (SmoothMultisimplicialPresheaf (Fin 1))) where
  obj := ⊤_ (SmoothMultisimplicialPresheaf (Fin 1))
  map := 𝟙 _
  weakEquivalence Z _ := by
    have : SimplicialPresheaf.mappingSpacePrecomp (𝟙 (⊤_ (SmoothMultisimplicialPresheaf (Fin 1))))
        Z = 𝟙 _ :=
      Enriched.FunctorCategory.enriched_id_comp SSet.{0} _ _
    rw [this]
    intro _ _
    refine ⟨fun g => ⟨g, ?_⟩, fun h h' H => ?_⟩
    · simpa only [Category.id_comp] using
        (⟨SSet.RelativeMorphism.Homotopy.refl _⟩ : Nonempty (SSet.Homotopy g g))
    · simpa only [Category.id_comp] using H
  fibrant := by
    intro _ _ _ _
    refine ⟨fun {_ _} _ => ?_⟩
    exact ⟨⟨{ l := terminal.from _
              fac_left := terminal.hom_ext _ _
              fac_right := terminal.hom_ext _ _ }⟩⟩

end CategoryTheory
