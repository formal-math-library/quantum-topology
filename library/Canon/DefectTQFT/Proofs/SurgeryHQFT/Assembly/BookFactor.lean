/-
The product over the flips and the rim of an open book.
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Assembly.BindingClasses

/-!
# The factor of an open book

* `DefectTQFT.SurgeryHQFT.OpenBook.Presentation.bookFactor`: the product of the values of a function
  of the degrees at the diagonals of the flips and at the sides of the rim.
-/

open scoped Manifold ContDiff

universe w'' w' v'

noncomputable section

namespace DefectTQFT.SurgeryHQFT.OpenBook.Presentation

open TetraSystem Stages Layering

variable {G : Type w'} [Group G] {κ : Type w''} [CommMonoid κ]
  {X : Type v'} [TopologicalSpace X] {x : X}
  {φ : FundamentalGroup.Concat X x ≃* G} {M : Type} [TopologicalSpace M]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} [ChartedSpace H M] [IsManifold J ∞ M] {n : ℕ}
  {w : List (Fin (n - 1) × Bool)} {t : Fin n → G} {d : ReshetikhinTuraev.Component w → G}
  {o : Manifold.Orientation J M} {g : C(M, X)} [T2Space M] (P : Presentation φ w t d o g)
  {C : Fin (bookLayering w).flips → Set (page n)} {h : ℕ → page n → ℝ}
  (hh : IsHeights (fun k => (bookLayering w).quad k '' innerSquare) C h)

/-- The product over the flips and the sides of the rim. -/
def bookFactor (ρ : PathDegree M G) (f : G → κ) : κ :=
  (∏ k, f (((bookLayering w).withHeights hh).diagDegree P.isBookMap_bookMap ρ k)) *
    ∏ j, f (P.bindingDegree ρ (.inl j))

end DefectTQFT.SurgeryHQFT.OpenBook.Presentation

end
