import Canon.Lemmas.ComplementaryLemmas.AlgebraCoproducts.Proofs.TensorCoproduct
import Canon.Lemmas.InfinityCat.AlgebraPairing
import Canon.Lemmas.InfinityCat.CoproductCriterion
import Canon.Lemmas.InfinityCat.PresentableAlgebras.Quasicategories
import Canon.Lemmas.InfinityCat.Proofs.FreeFunctorsPrecomposition
import Canon.Lemmas.InfinityCat.SegalConservative

/-!
# Coproducts of commutative algebras are tensor products

Two maps of commutative algebras from `a` to `b` and the multiplication of `b` give a map from the
pair `(a, a)` to `b`.  If it is coCartesian then `b` is the coproduct of two copies of `a`; the
converse holds as soon as some coproduct arises in this way.  The same is true in a full subcategory
of algebras.

See more: Lurie, *Higher algebra*, Proposition 3.2.4.7.

## Main results

* `InfinityCat.IsAlgebraPairing.isCoCartesianEdge_of_isColimitCocone`
* `InfinityCat.IsAlgebraPairing.isCoCartesianEdge_iff`: in a full subcategory.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open SSet.Truncated (HomotopyCategory)

namespace InfinityCat

variable {V : SSet.{u}} {q : V ⟶ NFin.{u}} {a b b' : (commutativeAlgebras q) _⦋0⦌}

/-- A map of algebras is compatible with the maps in the algebras. -/
theorem homMk_algebraEdge_square [Quasicategory V] (g : Edge a b) {x y : NFin.{u} _⦋0⦌}
    (f : Edge x y) {gx : Edge ((algebraSection q a).app _ x) ((algebraSection q b).app _ x)}
    {gy : Edge ((algebraSection q a).app _ y) ((algebraSection q b).app _ y)}
    (hx : gx.edge = (evalVertex V x).app _ g.edge.1)
    (hy : gy.edge = (evalVertex V y).app _ g.edge.1) :
    HomotopyCategory.homMk gx.toTruncated ≫
        HomotopyCategory.homMk (f.map (algebraSection q b)).toTruncated =
      HomotopyCategory.homMk (f.map (algebraSection q a)).toTruncated ≫
        HomotopyCategory.homMk gy.toTruncated := by
  obtain ⟨h, h₀, h₁, hv⟩ := exists_homotopy_of_funEdge (E := ⟨V, inferInstance⟩)
    (g.map (operadAlgebras (𝟙 NFin.{u}) q).ι)
  have key := homMk_component_square (F := algebraSection q a) (G := algebraSection q b) h h₀ h₁ f
  have e (z : NFin.{u} _⦋0⦌)
      {gz : Edge ((algebraSection q a).app _ z) ((algebraSection q b).app _ z)}
      (hz : gz.edge = (evalVertex V z).app _ g.edge.1) :
      MapEdge.component (f := algebraSection q a) (g := algebraSection q b) h h₀ h₁ z = gz :=
    Edge.ext ((hv z).trans hz.symm)
  rwa [e x hx, e y hy] at key

/-- Composites of maps of algebras have composite values. -/
theorem homMk_algebraEdge_comp [Quasicategory V] [Quasicategory (commutativeAlgebras q)]
    {e : Edge a b'} {g : Edge b' b} {f : Edge a b}
    (h : HomotopyCategory.homMk e.toTruncated ≫ HomotopyCategory.homMk g.toTruncated =
      HomotopyCategory.homMk f.toTruncated) {x : NFin.{u} _⦋0⦌}
    {ex : Edge ((algebraSection q a).app _ x) ((algebraSection q b').app _ x)}
    {gx : Edge ((algebraSection q b').app _ x) ((algebraSection q b).app _ x)}
    {fx : Edge ((algebraSection q a).app _ x) ((algebraSection q b).app _ x)}
    (he : ex.edge = (evalVertex V x).app _ e.edge.1)
    (hg : gx.edge = (evalVertex V x).app _ g.edge.1)
    (hf : fx.edge = (evalVertex V x).app _ f.edge.1) :
    HomotopyCategory.homMk ex.toTruncated ≫ HomotopyCategory.homMk gx.toTruncated =
      HomotopyCategory.homMk fx.toTruncated := by
  obtain ⟨c⟩ := (TwoCells.nonempty_compStruct_iff e g f).2 h
  let c' := c.map ((operadAlgebras (𝟙 NFin.{u}) q).ι ≫ evalVertex V x)
  exact (TwoCells.nonempty_compStruct_iff ex gx fx).1
    ⟨Edge.CompStruct.mk c'.simplex (c'.d₂.trans he.symm) (c'.d₀.trans hg.symm)
      (c'.d₁.trans hf.symm)⟩

namespace IsAlgebraPairing

variable [IsSymmetricMonoidal q] {e : Fin 2 → Edge a b}
  {J : Edge ((algebraSection q a).app _ (NFin.pt 2)) ((algebraSection q b).app _ (NFin.pt 1))}

/-- **The tensor product of two copies of a commutative algebra is their coproduct.** -/
theorem isColimitCocone (h : IsAlgebraPairing e J) (hJ : IsCoCartesianEdge q J.edge) :
    IsColimitCocone (DiscreteDiagram.family fun k : ULift.{u} (Fin 2) => (e k.down).edge) b := by
  obtain ⟨s, ε, d, -, hε, hs, hb, ha⟩ := h
  exact ComplementaryLemmas.AlgebraCoproducts.isColimitCocone_of_isCoCartesianEdge e hε hs hb ha hJ

/-- **Coproducts of commutative algebras are determined by one of them**: for two coproducts of `a`
with itself, the map from the pair `(a, a)` is coCartesian for both as soon as it is for one. -/
theorem isCoCartesianEdge_of_isColimitCocone (h : IsAlgebraPairing e J)
    (he : IsColimitCocone (DiscreteDiagram.family fun k : ULift.{u} (Fin 2) => (e k.down).edge) b)
    {e' : Fin 2 → Edge a b'}
    {J' : Edge ((algebraSection q a).app _ (NFin.pt 2)) ((algebraSection q b').app _ (NFin.pt 1))}
    (h' : IsAlgebraPairing e' J') (hJ' : IsCoCartesianEdge q J'.edge) :
    IsCoCartesianEdge q J.edge := by
  have he' := h'.isColimitCocone hJ'
  obtain ⟨s, ε, d, hsq, hε, hs, hb, ha⟩ := h
  obtain ⟨s', ε', d', hsq', hε', hs', hb', ha'⟩ := h'
  have hq := ‹IsSymmetricMonoidal q›.isCoCartesianFibration.1
  have : Quasicategory V := (Checks.SymmetricMonoidalOperad.isInfinityOperad (p := q)).1
  have : Quasicategory (commutativeAlgebras q) := quasicategory_commutativeAlgebras
  obtain ⟨g, hg⟩ := DiscreteDiagram.exists_homMk_comp_eq he' fun k : ULift.{u} (Fin 2) => e k.down
  have hgi := (DiscreteDiagram.isColimitCocone_family_iff_isInvertibleEdge he' g hg).1 he
  obtain ⟨g₁, hg₁, -⟩ := exists_algebraEdge_value g (NFin.pt 1)
  obtain ⟨g₂, hg₂, hgq⟩ := exists_algebraEdge_value g (NFin.pt 2)
  obtain ⟨t, ⟨ht⟩⟩ := exists_compStruct s' g₂
  have ht' := (TwoCells.nonempty_compStruct_iff _ _ _).1 ⟨ht⟩
  have hts : HomotopyCategory.homMk t.toTruncated = HomotopyCategory.homMk s.toTruncated := by
    refine homMk_eq_of_rho (q := q) (app_algebraSection b _)
      (fun k => (NFin.rho 2 k).map (algebraSection q b))
      (fun k => ⟨app_algebraSection b _, isCoCartesianEdge_algebraSection_rho b 2 k⟩) ?_ fun k => ?_
    · exact (nerve_edge_eq_of_compStruct (D := FinPtd.{u}) (ht.map q) (.idCompId (NFin.pt 2)) hsq'
        hgq).trans hsq.symm
    · rw [← ht', Category.assoc, homMk_algebraEdge_square g (NFin.rho 2 k) hg₂ hg₁,
        ← Category.assoc, (TwoCells.nonempty_compStruct_iff _ _ _).1 (hb' k),
        ← (TwoCells.nonempty_compStruct_iff _ _ _).1 (ha' k), Category.assoc,
        homMk_algebraEdge_comp (hg ⟨k⟩) (hε' k) hg₁ (hε k),
        (TwoCells.nonempty_compStruct_iff _ _ _).1 (ha k),
        (TwoCells.nonempty_compStruct_iff _ _ _).1 (hb k)]
  obtain ⟨c⟩ := (TwoCells.nonempty_compStruct_iff J' g₁ J).2 (by
    rw [← (TwoCells.nonempty_compStruct_iff _ _ _).1 hs', Category.assoc,
      ← homMk_algebraEdge_square g (NFin.fold 2) hg₂ hg₁, ← Category.assoc, ht', hts,
      (TwoCells.nonempty_compStruct_iff _ _ _).1 hs])
  have hg₁c : IsCoCartesianEdge q g₁.edge := isCoCartesianEdge_of_isInvertibleEdge hq g₁ <|
    hg₁ ▸ LocalizationExistence.isInvertibleEdge_app
      ((operadAlgebras (𝟙 NFin.{u}) q).ι ≫ evalVertex V (NFin.pt 1)) hgi
  have key := IsCoCartesianEdge.long_of_triangle hq c.simplex (by rwa [c.d₂]) (by rwa [c.d₀])
  rwa [c.d₁] at key

/-- **Coproducts in a full subcategory of commutative algebras.**  If it contains an algebra `b'`
with a coCartesian map from the pair `(a, a)`, then two maps from `a` to `b` are a coproduct there
exactly when the map from the pair `(a, a)` to `b` is coCartesian. -/
theorem isCoCartesianEdge_iff {P : Set ((commutativeAlgebras q) _⦋0⦌)}
    {a b : (fullSubcomplex (commutativeAlgebras q) P : SSet.{u}) _⦋0⦌} {e : Fin 2 → Edge a b}
    {J : Edge ((algebraSection q a.1).app _ (NFin.pt 2)) ((algebraSection q b.1).app _ (NFin.pt 1))}
    (h : IsAlgebraPairing (fun k => (e k).map (fullSubcomplex (commutativeAlgebras q) P).ι) J)
    (hb' : b' ∈ P) {e' : Fin 2 → Edge a.1 b'}
    {J' : Edge ((algebraSection q a.1).app _ (NFin.pt 2)) ((algebraSection q b').app _ (NFin.pt 1))}
    (h' : IsAlgebraPairing e' J') (hJ' : IsCoCartesianEdge q J'.edge) :
    IsCoCartesianEdge q J.edge ↔
      IsColimitCocone (DiscreteDiagram.family fun k : ULift.{u} (Fin 2) => (e k.down).edge) b := by
  have := ‹IsSymmetricMonoidal q›.isCoCartesianFibration.1
  have : Quasicategory (commutativeAlgebras q) := quasicategory_commutativeAlgebras
  have key := isColimitCocone_comp_fullSubcomplex_ι_iff (P := P)
    (h := DiscreteDiagram.family fun k : ULift.{u} (Fin 2) => (e k.down).edge) (x := b)
    (h'.isColimitCocone hJ') hb' (by
      rw [DiscreteDiagram.family_comp]
      exact (DiscreteDiagram.ι₀_family fun k : ULift.{u} (Fin 2) => e' k.down).trans
        (DiscreteDiagram.ι₀_family fun k : ULift.{u} (Fin 2) =>
          (e k.down).map (fullSubcomplex (commutativeAlgebras q) P).ι).symm)
  rw [DiscreteDiagram.family_comp] at key
  exact ⟨fun hJ => key.1 (h.isColimitCocone hJ),
    fun he => h.isCoCartesianEdge_of_isColimitCocone (key.2 he) h' hJ'⟩

end IsAlgebraPairing

end InfinityCat
