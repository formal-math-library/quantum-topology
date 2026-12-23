import Canon.AlgebraicTopology.Quasicategory.Basic
import Canon.AlgebraicTopology.Quasicategory.Comma


universe u

open CategoryTheory SimplicialCategory MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Limits Simplicial

namespace SSet

/-- An initial object of an ∞-category `Q`: a vertex `v` such that, for every vertex `w`, the mapping
space `homSpace Q v w` is contractible, in the form that its map to the point is a trivial
fibration. In a quasicategory these are the vertices out of which all mapping spaces are weakly
contractible: `FurtherTheory.isHomInitial_iff_isWeakEquivalence`. Equivalently, every map
`∂Δ[n] ⟶ Q` with first vertex `v`, for `n ≥ 1`, extends to `Δ[n]`
(`InfinityCat.isHomInitial_iff_isStronglyInitial`), and in the nerve of a category they are the
initial objects (`SSet.isHomInitial_nerve_iff_isInitial`).

Convention: `Q` is any simplicial set; the source's ∞-categories are the quasi-categories among them, where `homSpace Q v w` is the Kan complex `Map_Q(v, w)` and a trivial fibration to the point is weak contractibility; for other `Q` the same condition is the default. -/
def IsHomInitial (Q : SSet.{u}) (v : Q _⦋0⦌) : Prop :=
  ∀ w : Q _⦋0⦌, trivialFibrations (toUnit (homSpace Q v w))

noncomputable def diagramVertex {K X : SSet.{u}} (p : K ⟶ X) : ((ihom K).obj X) _⦋0⦌ :=
  yonedaEquiv (curry (fst K Δ[0] ≫ p))

/-- The evaluation map `Fun(K, C) ⟶ C` at a vertex `k` of `K`: the internal hom is paired with the
constant map at `k` and sent to `C` by the counit of the exponential adjunction.  On a diagram
`p : K ⟶ C`, seen as a vertex of `Fun(K, C)`, it is the vertex `p k`.

See more: standard textbooks -/
noncomputable def evalAt {K : SSet.{u}} (C : SSet.{u}) (k : K _⦋0⦌) : (ihom K).obj C ⟶ C :=
  lift (const k) (𝟙 _) ≫ (ihom.ev K).app C

noncomputable abbrev coconeSpace {K X : SSet.{u}} (p : K ⟶ X) : SSet.{u} :=
  pullback (lift ((ihom K).map (X.evVertex 0)) ((ihom K).map (X.evVertex 1)))
    (lift (const (diagramVertex (p ≫ X.toEHomStdSimplexZero)))
      (curry (snd K X ≫ X.toEHomStdSimplexZero)))

noncomputable def coconeApex {K X : SSet.{u}} {p : K ⟶ X} (c : (coconeSpace p) _⦋0⦌) :
    X _⦋0⦌ := (pullback.snd _ _ : coconeSpace p ⟶ X).app _ c

noncomputable def coconeLegs {K X : SSet.{u}} {p : K ⟶ X} (c : (coconeSpace p) _⦋0⦌) :
    ((ihom K).obj (sHom Δ[1] X)) _⦋0⦌ := (pullback.fst _ _ : coconeSpace p ⟶ _).app _ c

/-- A colimit cocone of a diagram `p : K ⟶ X` in an ∞-category `X`: a cocone under `p` that is an
initial object of the ∞-category of cocones under `p`. An object of the slice `X_{p/}`, whose
`n`-simplices are the maps `K ⋆ Δ[n] ⟶ X` that are `p` on `K`, is initial exactly when its cocone
is a colimit cocone, by `SSet.isColimitCocone_iff_isColimitVertex`, and up to equivalence every
colimit cocone is of this form, by `SSet.isColimitCocone_iff_exists_isColimitVertex`.

Convention: `X` is any simplicial set, the source's ∞-categories being the quasi-categories among them; cocones under `p` are the vertices of the fat slice `coconeSpace p` (edges of `Fun(K, X)` from `p` to a constant diagram), which for quasi-categories is equivalent to the slice `X_{p/}`. -/
def IsColimitCocone {K X : SSet.{u}} {p : K ⟶ X} (c : (coconeSpace p) _⦋0⦌) : Prop :=
  IsHomInitial (coconeSpace p) c

def MapsToColimit {K X Y : SSet.{u}} (G : X ⟶ Y) {p : K ⟶ X} (c : (coconeSpace p) _⦋0⦌) :
    Prop :=
  ∃ c' : (coconeSpace (p ≫ G)) _⦋0⦌, coconeApex c' = G.app _ (coconeApex c) ∧
    coconeLegs c' = ((ihom K).map ((ihom Δ[1]).map G)).app _ (coconeLegs c) ∧ IsColimitCocone c'

inductive ColimitClosure (X : SSet.{u}) (S : X _⦋0⦌ → Prop) : X _⦋0⦌ → Prop
  | base (x : X _⦋0⦌) : S x → ColimitClosure X S x
  | colimit {K : SSet.{u}} (p : K ⟶ X) (c : (coconeSpace p) _⦋0⦌) :
      (∀ k : K _⦋0⦌, ColimitClosure X S (p.app _ k)) → IsColimitCocone c →
        ColimitClosure X S (coconeApex c)

end SSet
