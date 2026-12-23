import Canon.Lemmas.BordismPresentation.StringNet.Marked.ClosedEquiv

/-!
# Drawn string nets with marked points for a fusion category

For a fusion category the spaces of string nets in normal form on a surface with marked points are
the spaces of all coloured graphs that are drawn on it, modulo the local relations.

## Main results

* `BordismPresentation.StringNets.exists_extendedSpace_equiv`: off the vertices of a decomposition.
* `BordismPresentation.StringNets.exists_extendedClosedSpace_equiv`: on the whole surface.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory TensorCat Set
open _root_.BordismPresentation.StringNet
open _root_.StringNet (extendedSpace extendedMk extendedCrossRelations extendedClosedSpace
  discSource boundaryWord)
open scoped Manifold

universe w s v u t

variable {S : Type s} [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S}
  {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F}
  {base : {b : F → D // ∀ f, M.face (b f) = f}}

/-- **The string nets off the vertices**: for a cell decomposition `Δ` of a surface the string nets
in normal form are all coloured graphs which leave the marked points into their discs and miss the
other vertices, modulo the local relations in discs without vertices.  A string net in normal form
is the graph drawn dual to `Δ`. -/
theorem exists_extendedSpace_equiv (k : Type w) [Field k] {C : Type u} [Category.{v} C]
    [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
    [RightRigidCategory C] [PivotalCategoryB C] [IsFusion k C] {Y : F → Option (Center C)}
    (Δ : CellDecomposition σ M base) (o : _root_.StringNet.Orientation M)
    (hY : Function.Injective fun f : {f | (Y f).isSome} => M.vert (base.1 f)) :
    ∃ e : extendedSpace k C M o base.1 Y ≃ₗ[k]
        MarkedSpace k σ (range Δ.point) (markedArc Δ) (discColour Y),
      ∀ X ψ, e (extendedMk k M o base.1 Y X ψ) = markedDualMk k Δ o hY X (centreColour ψ) :=
  ⟨LinearEquiv.ofBijective _ (markedRealise_bijective hY
    (isUnitCentral_of_surjective k (IsFusion.unit_end (k := k) (C := C)).surjective)),
    markedRealise_mk Δ hY⟩

/-- **The string nets of an extended surface**: for a cell decomposition `Δ` with the marked points
among its vertices the string nets in normal form are all coloured graphs which leave the marked
points into their discs, modulo the null graphs in discs without marked points and the relation of
Figure 18.  The class of a string net in normal form is that of the graph drawn dual to `Δ`. -/
theorem exists_extendedClosedSpace_equiv (k : Type w) [Field k] [IsAlgClosed k] [CharZero k]
    {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C] [PivotalCategoryB C]
    [IsSpherical C] [IsFusion k C] {Y : F → Option (Center C)} (Δ : CellDecomposition σ M base)
    (o : _root_.StringNet.Orientation M)
    (hY : Function.Injective fun f : {f | (Y f).isSome} => M.vert (base.1 f)) :
    ∃ e : extendedClosedSpace k C M o base Y ≃ₗ[k]
        ExtendedSpace k σ (markedArc Δ) fun f : {f | (Y f).isSome} => (Y f).get f.2,
      ∀ (X : E → C) (ψ : ∀ f, discSource (Y f) ⟶ boundaryWord M o base.1 X f)
        (L : MarkedGraph σ (range fun f : {f | (Y f).isSome} => markedArc Δ f 0) (markedArc Δ)
          fun f : {f | (Y f).isSome} => ((Y f).get f.2).1),
        L.1.toGraphData = markedDualData Δ o X (discColour Y) (centreColour ψ) →
          e ((extendedCrossRelations k C M o base.1 Y).mkQ (extendedMk k M o base.1 Y X ψ)) =
            Submodule.Quotient.mk (markedMk k L) :=
  exists_extendedClosedEquiv Δ hY
    (isUnitCentral_of_surjective k (IsFusion.unit_end (k := k) (C := C)).surjective)

end BordismPresentation.StringNets
