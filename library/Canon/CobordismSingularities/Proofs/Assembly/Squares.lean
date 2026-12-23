import Canon.CobordismLow.Structured.Proofs.Assembly.TwoMembers
import Canon.CobordismProgram.Retract.Proofs.Formal.Collapse
import Canon.Lemmas.CobordismProgram.Excision.HomotopyPullbackGap
import Canon.Lemmas.HigherCat.HomotopyPullbackPasting

/-!
# Cocartesian squares for a target

A square of diagrams is cocartesian for a target `C` when the square of the spaces of maps into
the replacement of `C` is a homotopy pullback square.  A pushout along a monomorphism with an
equivalence out of it is one; the notion is invariant under equivalences at the four corners, and
squares paste and cancel.

## Main definitions

* `CobordismSingularities.IsCocartesianFor C t l r b`: the notion, for `t : A ⟶ B`, `l : A ⟶ V`,
  `r : B ⟶ D` and `b : V ⟶ D`.

## Main results

* `CobordismSingularities.isCocartesianFor_iff_isEquivFor_gap`: squares out of pushouts.
* `CobordismSingularities.isCocartesianFor_iff_of_isEquivFor`: invariance.
* `CobordismSingularities.IsCocartesianFor.paste_iff`: pasting and cancellation.
* `CobordismSingularities.isCocartesianFor_iff_coherentNat`: in coherent transformations.
-/

open CategoryTheory Simplicial Opposite Limits HigherCat CobordismLow.Local HomotopicalAlgebra
open CobordismProgram.Retract (IsEquivFor)
open SSet.modelCategoryQuillen

noncomputable section

namespace CobordismSingularities

variable {N : ℕ} {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} N}
  {A B V D A' B' V' D' : Diagram N} {t : A ⟶ B} {l : A ⟶ V} {r : B ⟶ D} {b : V ⟶ D}

/-- **A square cocartesian for `C`.**  The square with top `t`, left side `l`, right side `r` and
bottom `b` is cocartesian for `C` when restriction makes the spaces of maps into the replacement
of `C` a homotopy pullback square. -/
def IsCocartesianFor (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} N) (t : A ⟶ B) (l : A ⟶ V)
    (r : B ⟶ D) (b : V ⟶ D) : Prop :=
  IsHomotopyPullback (Canon.mapSpace.precomp r (model C)) (Canon.mapSpace.precomp b (model C))
    (Canon.mapSpace.precomp t (model C)) (Canon.mapSpace.precomp l (model C))

/-- A commutative square of diagrams gives a commutative square of mapping spaces. -/
theorem precomp_comm (w : t ≫ r = l ≫ b) (Z : Diagram N) :
    Canon.mapSpace.precomp r Z ≫ Canon.mapSpace.precomp t Z =
      Canon.mapSpace.precomp b Z ≫ Canon.mapSpace.precomp l Z := by
  simp only [← Canon.mapSpace.precomp_comp, w]

/-- Restriction along an equivalence, as a weak equivalence of spaces. -/
theorem isWeakEquivalence_precomp_of_isEquivFor {f : A ⟶ B} (h : IsEquivFor C f) :
    IsWeakEquivalence (Canon.mapSpace.precomp f (model C)) :=
  (Bridge.isWeakEquivalence_iff _).1 h

/-- For a target the notion is that of the comparison map into the homotopy fibre product. -/
theorem isCocartesianFor_iff (hC : IsTarget C) (w : t ≫ r = l ≫ b) :
    IsCocartesianFor C t l r b ↔
      IsWeakEquivalence (hoPullback.lift (precomp_comm w (model C))) :=
  have := kanComplex_mapSpace_model hC A
  have := kanComplex_mapSpace_model hC B
  have := kanComplex_mapSpace_model hC V
  isHomotopyPullback_iff _

/-- The square read with rows and columns exchanged. -/
theorem isCocartesianFor_flip_iff :
    IsCocartesianFor C l t b r ↔ IsCocartesianFor C t l r b :=
  Pullback.isHomotopyPullback_flip_iff _ _ _ _

/-- The square read with rows and columns exchanged. -/
theorem IsCocartesianFor.flip (h : IsCocartesianFor C t l r b) : IsCocartesianFor C l t b r :=
  isCocartesianFor_flip_iff.2 h

/-! ### Pushouts and unions -/

/-- **Squares out of pushouts.**  A square whose left side is a monomorphism is cocartesian for a
target exactly when the map out of the pushout is an equivalence. -/
theorem isCocartesianFor_iff_isEquivFor_gap (hC : IsTarget C) {P : Diagram N} {c : B ⟶ P}
    {e : V ⟶ P} (sq : IsPushout t l c e) [Mono l] (g : P ⟶ D) (hr : c ≫ g = r)
    (hb : e ≫ g = b) : IsCocartesianFor C t l r b ↔ IsEquivFor C g := by
  have w : t ≫ r = l ≫ b := by rw [← hr, ← hb, reassoc_of% sq.w]
  have := kanComplex_mapSpace_model hC A
  have := kanComplex_mapSpace_model hC B
  have := kanComplex_mapSpace_model hC V
  have := fibration_precomp_model l hC
  have hP := (Canon.mapSpace.isPullback_precomp sq (model C)).flip
  have key : pullback.lift (Canon.mapSpace.precomp b (model C))
      (Canon.mapSpace.precomp r (model C)) (precomp_comm w.symm (model C)) =
        Canon.mapSpace.precomp g (model C) ≫ hP.isoPullback.hom := by
    apply pullback.hom_ext <;>
      simp only [Category.assoc, pullback.lift_fst, pullback.lift_snd,
        IsPullback.isoPullback_hom_fst, IsPullback.isoPullback_hom_snd,
        ← Canon.mapSpace.precomp_comp, hr, hb]
  have h₁ : IsCocartesianFor C l t b r ↔ IsWeakEquivalence
      (Canon.mapSpace.precomp g (model C) ≫ hP.isoPullback.hom) :=
    key ▸ CobordismProgram.isHomotopyPullback_iff_pullbackLift (precomp_comm w.symm (model C))
  refine isCocartesianFor_flip_iff.symm.trans (h₁.trans ?_)
  have hiso : Canon.IsWeakEquivalence hP.isoPullback.hom := Canon.IsWeakEquivalence.of_isIso _
  refine (Bridge.isWeakEquivalence_iff _).symm.trans ?_
  unfold IsEquivFor
  exact Canon.IsWeakEquivalence.comp_iff_left hiso

/-- A pushout along a monomorphism is cocartesian for every target. -/
theorem isCocartesianFor_of_isPushout (hC : IsTarget C) (sq : IsPushout t l r b) [Mono l] :
    IsCocartesianFor C t l r b :=
  (isCocartesianFor_iff_isEquivFor_gap hC sq (𝟙 D) (Category.comp_id _) (Category.comp_id _)).2
    (.of_isLocal (isLocal_of_isIso _) hC)

/-! ### Invariance -/

/-- **Invariance.**  A map of commutative squares which is an equivalence at the four corners. -/
theorem isCocartesianFor_iff_of_isEquivFor {t' : A' ⟶ B'} {l' : A' ⟶ V'} {r' : B' ⟶ D'}
    {b' : V' ⟶ D'} {α : A ⟶ A'} {β : B ⟶ B'} {ν : V ⟶ V'} {δ : D ⟶ D'}
    (hα : IsEquivFor C α) (hβ : IsEquivFor C β) (hν : IsEquivFor C ν) (hδ : IsEquivFor C δ)
    (ht : t ≫ β = α ≫ t') (hl : l ≫ ν = α ≫ l') (hr : r ≫ δ = β ≫ r') (hb : b ≫ δ = ν ≫ b')
    (w : t ≫ r = l ≫ b) (w' : t' ≫ r' = l' ≫ b') :
    IsCocartesianFor C t l r b ↔ IsCocartesianFor C t' l' r' b' := by
  refine (isHomotopyPullback_iff_of_isWeakEquivalence
    (isWeakEquivalence_precomp_of_isEquivFor hδ) (isWeakEquivalence_precomp_of_isEquivFor hβ)
    (isWeakEquivalence_precomp_of_isEquivFor hν) (isWeakEquivalence_precomp_of_isEquivFor hα)
    ?_ ?_ ?_ ?_ (precomp_comm w' _) (precomp_comm w _)).symm <;>
  simp only [← Canon.mapSpace.precomp_comp, ht, hl, hr, hb]

/-- With an equivalence on the left, cocartesian is the same as an equivalence on the right. -/
theorem isCocartesianFor_iff_right (hl : IsEquivFor C l) (w : t ≫ r = l ≫ b) :
    IsCocartesianFor C t l r b ↔ IsEquivFor C r := by
  refine (Pullback.isHomotopyPullback_iff_of_isWeakEquivalence_right _ _ _
    (isWeakEquivalence_precomp_of_isEquivFor hl)).trans ?_
  exact ⟨fun h ↦ (Bridge.isWeakEquivalence_iff _).2 h.2,
    fun h ↦ ⟨precomp_comm w _, isWeakEquivalence_precomp_of_isEquivFor h⟩⟩

/-- With an equivalence on top, cocartesian is the same as an equivalence at the bottom. -/
theorem isCocartesianFor_iff_bottom (ht : IsEquivFor C t) (w : t ≫ r = l ≫ b) :
    IsCocartesianFor C t l r b ↔ IsEquivFor C b :=
  isCocartesianFor_flip_iff.symm.trans (isCocartesianFor_iff_right ht w.symm)

/-- In a cocartesian square the side opposite to an equivalence on the left is one. -/
theorem IsCocartesianFor.isEquivFor_right (h : IsCocartesianFor C t l r b)
    (hl : IsEquivFor C l) : IsEquivFor C r :=
  (Bridge.isWeakEquivalence_iff _).2
    ((Pullback.isHomotopyPullback_iff_of_isWeakEquivalence_right _ _ _
    (isWeakEquivalence_precomp_of_isEquivFor hl)).1 h).2

/-! ### Pasting -/

/-- **Pasting and cancellation.**  After a cocartesian square, the square on its right is
cocartesian exactly when the composite is. -/
theorem IsCocartesianFor.paste_iff (h : IsCocartesianFor C t l r b) {B₂ D₂ : Diagram N}
    {t₂ : B ⟶ B₂} {r₂ : B₂ ⟶ D₂} {b₂ : D ⟶ D₂} (w : t₂ ≫ r₂ = r ≫ b₂) :
    IsCocartesianFor C t₂ r r₂ b₂ ↔ IsCocartesianFor C (t ≫ t₂) l r₂ (b ≫ b₂) := by
  simp only [IsCocartesianFor, Canon.mapSpace.precomp_comp]
  exact Pullback.isHomotopyPullback_paste_vert_iff h (precomp_comm w _)

/-- Cocartesian squares paste. -/
theorem IsCocartesianFor.paste (h : IsCocartesianFor C t l r b) {B₂ D₂ : Diagram N}
    {t₂ : B ⟶ B₂} {r₂ : B₂ ⟶ D₂} {b₂ : D ⟶ D₂} (w : t₂ ≫ r₂ = r ≫ b₂)
    (h₂ : IsCocartesianFor C t₂ r r₂ b₂) : IsCocartesianFor C (t ≫ t₂) l r₂ (b ≫ b₂) :=
  (h.paste_iff w).1 h₂

/-! ### Coherent transformations -/

/-- A commutative square of diagrams gives a commutative square of coherent transformations. -/
theorem coherentNat_precomp_comm (w : t ≫ r = l ≫ b) (Z : Diagram N) :
    coherentNat.precomp r Z ≫ coherentNat.precomp t Z =
      coherentNat.precomp b Z ≫ coherentNat.precomp l Z := by
  rw [← coherentNat.precomp_comp, ← coherentNat.precomp_comp, w]

/-- **In coherent transformations.**  For a target the square is cocartesian exactly when the
coherent transformations map by a weak equivalence into the homotopy fibre product. -/
theorem isCocartesianFor_iff_coherentNat (hC : IsTarget C) (w : t ≫ r = l ≫ b) :
    IsCocartesianFor C t l r b ↔ IsWeakEquivalence
      (hoPullback.lift (coherentNat_precomp_comm w (Functor.uncurry.obj C))) := by
  have := Bridge.kanComplex_coherentNat A hC.kan
  have := Bridge.kanComplex_coherentNat B hC.kan
  have := Bridge.kanComplex_coherentNat V hC.kan
  refine Iff.trans ?_ (isHomotopyPullback_iff (coherentNat_precomp_comm w _))
  exact (isHomotopyPullback_iff_of_isWeakEquivalence
    (isWeakEquivalence_of_isIso (Bridge.coherentNatIso D (Functor.uncurry.obj C)).hom)
    (isWeakEquivalence_of_isIso (Bridge.coherentNatIso B (Functor.uncurry.obj C)).hom)
    (isWeakEquivalence_of_isIso (Bridge.coherentNatIso V (Functor.uncurry.obj C)).hom)
    (isWeakEquivalence_of_isIso (Bridge.coherentNatIso A (Functor.uncurry.obj C)).hom)
    (Bridge.precomp_coherentNatIso r _) (Bridge.precomp_coherentNatIso b _)
    (Bridge.precomp_coherentNatIso t _) (Bridge.precomp_coherentNatIso l _)
    (coherentNat_precomp_comm w _) (precomp_comm w _)).symm

end CobordismSingularities
