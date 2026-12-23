import Canon.CobordismSingularities.Proofs.Assembly.SumSquares
import Canon.CobordismSingularities.Proofs.Structured.Assembly.OrbitCocartesian

/-!
# The square of the lifts, from its parts

A square whose corners are split, up to equivalence for a target, into the parts over pieces of the
base is cocartesian as soon as all the squares over the pieces are.  Where the links are empty the
lifts forget the strata below the deepest one: they factor through the orbits of a cocartesian
square of equivariant maps, and the square that they form is cocartesian when the orbits of the
collapsed diagrams model the targets.

## Main results

* `CobordismSingularities.Collar.isCocartesianFor_of_sum`: squares split into parts.
* `CobordismSingularities.Collar.isCocartesianFor_of_orbit_collapse`: lifts which collapse.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat CobordismLow
  CobordismLow.Local
open CobordismProgram.Retract (IsEquivFor)

noncomputable section

namespace CobordismSingularities.Collar

variable {N : ℕ} {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} N}
  {A B V D : Diagram N} {t : A ⟶ B} {l : A ⟶ V} {r : B ⟶ D} {b : V ⟶ D}

/-- **Squares split into parts.** A square whose corners are disjoint unions up to equivalence for
a target, compatibly with its four sides, is cocartesian when the squares of the parts are. -/
theorem isCocartesianFor_of_sum (hC : IsTarget C) {J : Type} {A' B' V' D' : J → Diagram N}
    {t' : ∀ j, A' j ⟶ B' j} {l' : ∀ j, A' j ⟶ V' j} {r' : ∀ j, B' j ⟶ D' j}
    {b' : ∀ j, V' j ⟶ D' j} (w' : ∀ j, t' j ≫ r' j = l' j ≫ b' j)
    (h : ∀ j, IsCocartesianFor C (t' j) (l' j) (r' j) (b' j))
    {α : ∀ j, A' j ⟶ A} {β : ∀ j, B' j ⟶ B} {ν : ∀ j, V' j ⟶ V} {δ : ∀ j, D' j ⟶ D}
    (hα : IsEquivFor C (sigmaDesc α)) (hβ : IsEquivFor C (sigmaDesc β))
    (hν : IsEquivFor C (sigmaDesc ν)) (hδ : IsEquivFor C (sigmaDesc δ))
    (ht : ∀ j, t' j ≫ β j = α j ≫ t) (hl : ∀ j, l' j ≫ ν j = α j ≫ l)
    (hr : ∀ j, r' j ≫ δ j = β j ≫ r) (hb : ∀ j, b' j ≫ δ j = ν j ≫ b)
    (w : t ≫ r = l ≫ b) : IsCocartesianFor C t l r b := by
  refine (isCocartesianFor_iff_of_isEquivFor hα hβ hν hδ ?_ ?_ ?_ ?_ (sigmaMap_square w') w).1
    (isCocartesianFor_sigmaMap hC w' h)
  all_goals refine sigma_hom_ext fun j ↦ ?_
  · exact ht j
  · exact hl j
  · exact hr j
  · exact hb j

variable {G S : SSet.{0}} [GrpObj G] [ModObj G S] [IsModHom G (𝟙 S)] {A₀ B₀ V₀ D₀ : Diagram N}
  [∀ d, ModObj G (A₀.obj d)] [∀ d, ModObj G (B₀.obj d)]
  [∀ d, ModObj G (V₀.obj d)] [∀ d, ModObj G (D₀.obj d)]
  [∀ (d d' : Local.Index N) (f : d ⟶ d'), IsModHom G (A₀.map f)]
  [∀ (d d' : Local.Index N) (f : d ⟶ d'), IsModHom G (B₀.map f)]
  [∀ (d d' : Local.Index N) (f : d ⟶ d'), IsModHom G (V₀.map f)]
  [∀ (d d' : Local.Index N) (f : d ⟶ d'), IsModHom G (D₀.map f)]

/-- **Lifts which collapse.** Lifts out of the orbits of two diagrams which factor through the
orbits of a cocartesian square of equivariant maps with a monomorphism on the left, the collapsed
corners modelling their targets, form a cocartesian square. -/
theorem isCocartesianFor_of_orbit_collapse (hC : IsTarget C)
    (hfree : ∀ (c : SimplexCategoryᵒᵖ) (s : S.obj c),
      Function.Injective fun g : G.obj c => smulApp G S g s)
    {t₀ : A₀ ⟶ B₀} {l₀ : A₀ ⟶ V₀} {r₀ : B₀ ⟶ D₀} {b₀ : V₀ ⟶ D₀}
    [∀ d, IsModHom G (t₀.app d)] [∀ d, IsModHom G (l₀.app d)]
    [∀ d, IsModHom G (r₀.app d)] [∀ d, IsModHom G (b₀.app d)] [Mono l₀]
    (w₀ : t₀ ≫ r₀ = l₀ ≫ b₀) (h : IsCocartesianFor C t₀ l₀ r₀ b₀)
    {L K : Diagram N} {p : PairOrbit.diagram G A₀ S ⟶ L} {q : PairOrbit.diagram G V₀ S ⟶ K}
    {i : L ⟶ K} {β : PairOrbit.diagram G B₀ S ⟶ L} {δ : PairOrbit.diagram G D₀ S ⟶ K}
    (hβ : IsEquivFor C β) (hδ : IsEquivFor C δ)
    (hp : PairOrbit.map (G := G) t₀ (𝟙 S) ≫ β = p) (hq : PairOrbit.map (G := G) b₀ (𝟙 S) ≫ δ = q)
    (hi : PairOrbit.map (G := G) r₀ (𝟙 S) ≫ δ = β ≫ i) :
    IsCocartesianFor C p (PairOrbit.map (G := G) l₀ (𝟙 S)) i q := by
  have hw : PairOrbit.map (G := G) t₀ (𝟙 S) ≫ PairOrbit.map (G := G) r₀ (𝟙 S) =
      PairOrbit.map (G := G) l₀ (𝟙 S) ≫ PairOrbit.map (G := G) b₀ (𝟙 S) := by
    refine NatTrans.ext (funext fun d => NatTrans.ext (funext fun c => ?_))
    ext z
    induction z using Quot.ind with
    | _ z => exact congrArg (fun φ : A₀ ⟶ D₀ => Quot.mk _ ((φ.app d).app c z.1, z.2)) w₀
  have hid : ∀ X : Diagram N, IsEquivFor C (𝟙 X) := fun _ =>
    .of_isLocal (isLocal_of_isIso _) hC
  have w : p ≫ i = PairOrbit.map (G := G) l₀ (𝟙 S) ≫ q := by
    rw [← hp, ← hq, Category.assoc, ← hi, ← Category.assoc, hw, Category.assoc]
  refine (isCocartesianFor_iff_of_isEquivFor (hid _) hβ (hid _) hδ ?_ ?_ hi ?_ hw w).1
    (isCocartesianFor_pairOrbit hfree hC t₀ l₀ r₀ b₀ w₀ h)
  · rw [hp, Category.id_comp]
  · rw [Category.comp_id, Category.id_comp]
  · rw [hq, Category.id_comp]

end CobordismSingularities.Collar
