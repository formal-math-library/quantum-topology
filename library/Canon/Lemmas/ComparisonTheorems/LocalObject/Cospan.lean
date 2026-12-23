import Canon.Lemmas.HigherCat.EmptySource
import Canon.Lemmas.SimplicialPresheaf.Cotensor
import Canon.Lemmas.SimplicialPresheaf.MappingSpaceInvariance

/-!
# A local object with too small strict mapping spaces

The cospan of simplicial sets with a point on each side and the indiscrete simplicial set on two
points in the corner, the sides being its two vertices. No map from the constant cospan at a point
goes to it. Its levels are weakly contractible, and the constant cospan at the corner is an
injectively fibrant replacement of it.
-/

open CategoryTheory Limits MonoidalCategory Opposite Simplicial
open CategoryTheory.SimplicialPresheaf

noncomputable section

namespace ComparisonTheorems.LocalObject.CospanExample

/-- The cospan `{false} ⟶ E ⟵ {true}` of simplicial sets, for the indiscrete simplicial set `E` on
the two points `false` and `true`. -/
def endPoints : WalkingCospan ⥤ SSet.{0} :=
  cospan (SSet.codisc.pt false) (SSet.codisc.pt true)

/-- The constant cospan at the indiscrete simplicial set on two points. -/
def segment : WalkingCospan ⥤ SSet.{0} :=
  (Functor.const WalkingCospan).obj (SSet.codisc Bool)

/-- The constant cospan at a point. -/
def point : WalkingCospan ⥤ SSet.{0} :=
  (Functor.const WalkingCospan).obj Δ[0]

/-- The inclusion of the two end points. -/
def incl : endPoints ⟶ segment where
  app
    | .left => SSet.codisc.pt false
    | .right => SSet.codisc.pt true
    | .one => 𝟙 _
  naturality := by
    rintro _ _ (_ | _ | _) <;> rfl

/-- A vertex of an indiscrete simplicial set is a weak equivalence. -/
theorem weakEquivalences_pt {T : Type} (t : T) : SSet.weakEquivalences (SSet.codisc.pt t) := by
  have : Nonempty T := ⟨t⟩
  have h := SemiCartesianMonoidalCategory.isTerminalTensorUnit (C := SSet.{0})
  exact SSet.KanHomotopy.weakEquivalences_of_section _
    (SSet.stdSimplex.isTerminalObj₀.from _ ≫
      (h.uniqueUpToIso SSet.stdSimplex.isTerminalObj₀).inv) (h.hom_ext _ _)
    (SSet.KanHomotopy.weakEquivalences_comp (SSet.MappingSpace.weakEquivalences_from_codisc T)
      (SSet.KanHomotopy.weakEquivalences_isIso _))

/-- The inclusion of the end points is a levelwise weak equivalence. -/
theorem injectiveWeakEquivalences_incl : injectiveWeakEquivalences _ incl := by
  rintro (_ | _ | _)
  · exact SSet.KanHomotopy.weakEquivalences_isIso (𝟙 (SSet.codisc Bool))
  · exact weakEquivalences_pt false
  · exact weakEquivalences_pt true

/-- The inclusion of the end points is a levelwise monomorphism. -/
theorem injectiveCofibrations_incl : injectiveCofibrations _ incl := by
  have h := SemiCartesianMonoidalCategory.isTerminalTensorUnit (C := SSet.{0})
  rintro (_ | _ | _)
  · exact inferInstanceAs (Mono (𝟙 (SSet.codisc Bool)))
  · exact h.mono_from _
  · exact h.mono_from _

/-- The corner is a terminal object of the index category of cospans. -/
def isTerminalOne : IsTerminal WalkingCospan.one :=
  IsTerminal.ofUniqueHom (fun j => match j with
    | .left => WalkingCospan.Hom.inl
    | .right => WalkingCospan.Hom.inr
    | .one => 𝟙 _) fun _ _ => Subsingleton.elim _ _

/-- The constant cospan at the indiscrete simplicial set is injectively fibrant. -/
theorem injectiveFibrations_segment : injectiveFibrations _ (terminal.from segment) :=
  SSet.MappingSpace.injectiveFibrations_const_codisc isTerminalOne Bool

/-- A cospan in which a vertex on the left and a vertex on the right have the same image has no map
to the cospan of the end points. -/
theorem isEmpty_hom {A : WalkingCospan ⥤ SSet.{0}} (x : (A.obj .left) _⦋0⦌)
    (y : (A.obj .right) _⦋0⦌)
    (h : (A.map WalkingCospan.Hom.inl).app _ x = (A.map WalkingCospan.Hom.inr).app _ y) :
    IsEmpty (A ⟶ endPoints) := by
  refine ⟨fun f => Bool.false_ne_true ?_⟩
  have e₁ := ConcreteCategory.congr_hom
    (NatTrans.congr_app (f.naturality WalkingCospan.Hom.inl) (op ⦋0⦌)) x
  have e₂ := ConcreteCategory.congr_hom
    (NatTrans.congr_app (f.naturality WalkingCospan.Hom.inr) (op ⦋0⦌)) y
  exact congrFun (e₁.symm.trans ((congrArg ((f.app .one).app (op ⦋0⦌)) h).trans e₂)) (0 : Fin 1)

/-- The cospan of the end points is not injectively fibrant: it would be a retract of the constant
cospan. -/
theorem not_injectiveFibrations_endPoints :
    ¬ injectiveFibrations _ (terminal.from endPoints) := fun h => by
  have := h incl ⟨injectiveCofibrations_incl, injectiveWeakEquivalences_incl⟩
  have sq : CommSq (𝟙 _) incl (terminal.from endPoints) (terminal.from segment) :=
    ⟨terminal.hom_ext _ _⟩
  exact (isEmpty_hom (A := segment) (SSet.codisc.mk fun _ => false) (SSet.codisc.mk fun _ => false)
    rfl).false sq.lift

/-- The strict mapping space from the constant cospan at a point is empty. -/
theorem isEmpty_mappingSpace : IsEmpty ((mappingSpace point endPoints) _⦋0⦌) := by
  let v : (Δ[0] ⊗ Δ[0] : SSet.{0}) _⦋0⦌ :=
    (SSet.stdSimplex.obj₀Equiv.symm 0, SSet.stdSimplex.obj₀Equiv.symm 0)
  exact ⟨fun s => (isEmpty_hom (A := point ⋙ tensorRight Δ[0]) v v rfl).false
    (homEquiv (SSet.yonedaEquiv.symm s))⟩

/-- Strict precomposition with the map from the initial object to the constant cospan at a point is
no weak equivalence of mapping spaces to the cospan of the end points. -/
theorem not_weakEquivalences_mappingSpacePrecomp :
    ¬ SSet.weakEquivalences (mappingSpacePrecomp (initial.to point) endPoints) := fun h => by
  have := isEmpty_mappingSpace
  let p : (⊥_ (WalkingCospan ⥤ SSet.{0})) ⋙ tensorRight Δ[0] ⟶ ⊥_ _ :=
    { app := fun _ => CartesianMonoidalCategory.fst _ _
      naturality := fun _ _ _ => CartesianMonoidalCategory.whiskerRight_fst _ _ }
  exact HigherCat.not_isWeakEquivalence_of_isEmpty _
    (SSet.yonedaEquiv (homEquiv.symm (p ≫ initial.to endPoints)))
    ((weakEquivalences_iff_isWeakEquivalence _).1 h)

end ComparisonTheorems.LocalObject.CospanExample
