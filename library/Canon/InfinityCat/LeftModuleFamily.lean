import Canon.InfinityCat.CommutativeModule
import Canon.InfinityCat.LeftModules

/-!
# Left modules in a module over a symmetric monoidal infinity-category

Let `(s, r)` be a module over a symmetric monoidal infinity-category `q : V ⟶ N(Fin_*)` and `A`
an associative algebra in `q`.  The infinity-category of left `A`-modules in the module is
again a module over `q`: an object over `{1, …, n}` is a family of objects `c` with a left
`A`-module `x`, recorded by the sections `[k] ↦ (c₁, …, cₙ, A, …, A, x)` of `s` over the disjoint
union of `{1, …, n}` and the `k` steps of `[k]`, with coCartesian edges to the algebra and to
`c` that forget the rest.  An object `c` acts by `x ↦ c ⊗ x`, the algebra acting through `x`.

## Main definitions

* `InfinityCat.leftModuleFamily q s r A`, with the two maps `leftModuleFamily.toBase` and
  `leftModuleFamily.toAlgebra`, and `leftModuleFamily.evaluation`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

/-- The map from the product of two nerves to the nerve of the product. -/
def nervePair (C D : Type u) [Category.{0} C] [Category.{0} D] :
    nerve C ⊗ nerve D ⟶ nerve (C × D) where
  app n := ↾fun x => x.1.prod' x.2
  naturality n m φ := by
    refine ConcreteCategory.hom_ext _ _ fun x => ?_
    rfl

/-- A natural transformation of functors out of `C × D` gives a map from the product of the
nerves, with the factors exchanged, to the simplicial set of edges. -/
noncomputable def nervePairArrow {C D E : Type u} [Category.{0} C] [Category.{0} D]
    [Category.{0} E] {F G : C × D ⥤ E} (α : F ⟶ G) :
    nerve D ⊗ nerve C ⟶ (ihom (Δ[1] : SSet.{u})).obj (nerve E) :=
  MonoidalClosed.curry
    (lift (snd _ _ ≫ lift (snd _ _) (fst _ _) ≫ nervePair C D) (fst _ _) ≫ nerveHomotopy α)

namespace MarkedFin

/-- The functor that adds to a set the steps of an interval `[k]`, glued at the marked point of
index `a`. -/
def addSteps {ι : Type} (a : ι) : MarkedFin.{u} ι × (DeltaN.{u} 1)ᵒᵖ ⥤ MarkedFin.{u} ι :=
  (Functor.id _).prod cut ⋙ sumInto a

/-- Forget the steps added to a set, natural in both. -/
def forgetSteps {ι : Type} (a : ι) :
    addSteps.{u} a ⋙ collapse ⟶ CategoryTheory.Prod.fst _ _ ⋙ collapse :=
  Functor.whiskerLeft ((Functor.id _).prod cut) (dropSecond a)

/-- Keep only the steps added to a set, natural in both. -/
def keepSteps {ι : Type} (a : ι) :
    addSteps.{u} a ⋙ collapse ⟶ CategoryTheory.Prod.snd _ _ ⋙ cut ⋙ collapse :=
  Functor.whiskerLeft ((Functor.id _).prod cut) (dropFirst a)

end MarkedFin

/-- A set goes to the functor `[k] ↦` its disjoint union with the steps of `[k]`. -/
noncomputable def NMarked.addSteps {ι : Type} (a : ι) :
    NMarked.{u} ι ⟶ (ihom (NDelta.{u} 1)).obj (NMarked.{u} ι) :=
  MonoidalClosed.curry
    (lift (snd _ _) (fst _ _) ≫ nervePair _ _ ≫ nerveMap (MarkedFin.addSteps a))

/-- The triples that an edge is compared with: a source, an edge of pointed finite sets and a
target. -/
noncomputable abbrev edgeBoundary (V : SSet.{u}) : SSet.{u} :=
  V ⊗ ((ihom (Δ[1] : SSet.{u})).obj NFin.{u} ⊗ V)

variable {V M : SSet.{u}} (q : V ⟶ NFin.{u}) (s : M ⟶ NMarked.{u} Unit) (r : M ⟶ V)
  (A : (algebraObjects (associativeMonoidal q)) _⦋0⦌)

/-- A coCartesian edge goes to its source, its image in pointed finite sets and its target. -/
noncomputable def edgeSides : (coCartesianArrows q : SSet.{u}) ⟶ edgeBoundary V :=
  (coCartesianArrows q).ι ≫
    lift (arrowEnd V 0) (lift ((ihom (Δ[1] : SSet.{u})).map q) (arrowEnd V 1))

/-- A vertex of the associative algebras in `q` as a map from `N(Δᵒᵖ)` to `V`. -/
noncomputable def algebraFamily : NDelta.{u} 1 ⟶ V :=
  (homVertexEquiv (NDelta.{u} 1) (associativeMonoidalTotal q)).symm A.1 ≫ pullback.fst _ _

/-- The families `[k] ↦ G k` of `s` over a set with the steps of `[k]` added. -/
noncomputable abbrev stepFamilies : SSet.{u} :=
  pullback ((ihom (NDelta.{u} 1)).map s) (NMarked.addSteps ())

/-- The set over which a family lies. -/
noncomputable def stepFamilies.set : stepFamilies s ⟶ NMarked.{u} Unit :=
  pullback.snd _ _

/-- The pairs of a family over a set with steps and an object of `q` over that set. -/
noncomputable abbrev stepSections : SSet.{u} :=
  pullback (stepFamilies.set s ≫ NMarked.collapse) q

namespace stepSections

/-- The family. -/
noncomputable def sections : stepSections q s ⟶ (ihom (NDelta.{u} 1)).obj M :=
  pullback.fst _ _ ≫ pullback.fst _ _

/-- The set. -/
noncomputable def set : stepSections q s ⟶ NMarked.{u} Unit :=
  pullback.fst _ _ ≫ stepFamilies.set s

/-- The object of `q`. -/
noncomputable def coefficient : stepSections q s ⟶ V :=
  pullback.snd _ _

/-- The sides that the two edges out of the image of a family are to have: one keeps only the
added steps and ends at the algebra, the other forgets them and ends at the object of `q`. -/
noncomputable def sides :
    NDelta.{u} 1 ⊗ stepSections q s ⟶ edgeBoundary V ⊗ edgeBoundary V :=
  lift
    (lift (MonoidalClosed.uncurry (sections q s) ≫ r)
      (lift ((NDelta.{u} 1 ◁ set q s) ≫ nervePairArrow (MarkedFin.keepSteps ()))
        (fst _ _ ≫ algebraFamily q A)))
    (lift (MonoidalClosed.uncurry (sections q s) ≫ r)
      (lift ((NDelta.{u} 1 ◁ set q s) ≫ nervePairArrow (MarkedFin.forgetSteps ()))
        (snd _ _ ≫ coefficient q s)))

end stepSections

/-- The families of `s` over sets with added steps, together with an object of `q` and the two
natural families of coCartesian edges. -/
noncomputable abbrev leftModuleData : SSet.{u} :=
  pullback ((ihom (NDelta.{u} 1)).map (edgeSides q ⊗ₘ edgeSides q))
    (MonoidalClosed.curry (stepSections.sides q s r A))

namespace leftModuleData

/-- The pair of a family and an object of `q`. -/
noncomputable def toSections : leftModuleData q s r A ⟶ stepSections q s :=
  pullback.snd _ _

/-- The two natural families of coCartesian edges. -/
noncomputable def edges : leftModuleData q s r A ⟶
    (ihom (NDelta.{u} 1)).obj ((coCartesianArrows q : SSet.{u}) ⊗ coCartesianArrows q) :=
  pullback.fst _ _

/-- The family of `s`. -/
noncomputable def sections : leftModuleData q s r A ⟶ (ihom (NDelta.{u} 1)).obj M :=
  toSections q s r A ≫ stepSections.sections q s

end leftModuleData

/-- The maps `s` and `r` are a *weak enrichment*, over the symmetric monoidal infinity-category `q`,
of the infinity-category of the objects over the set without points.  An object over `{1, …, n}` is
a pair of a family of `n` objects of `q`, its image under `r`, and an object over the set without
points: along a map that forgets points and is bijective on the others, an edge starts at every
object that is coCartesian, as is its image under `r`, such that a map into its source is a map into
its target and one into the image of its source under `r`; and every pair occurs. -/
def IsWeakEnrichment : Prop :=
  ∃ h : r ≫ q = s ≫ NMarked.collapse, IsSymmetricMonoidal q ∧
    IsIsofibration (pullback.lift r s h : M ⟶ pullback q NMarked.collapse) ∧
    (∀ (x : M _⦋0⦌) (g : (NMarked.{u} Unit) _⦋1⦌),
      NFin.IsInertEdge ((nerveMap MarkedFin.withMarked).app _ g) →
        (NMarked.{u} Unit).δ 1 g = s.app _ x → ∃ e : M _⦋1⦌, M.δ 1 e = x ∧ s.app _ e = g ∧
          IsCoCartesianEdge s e ∧ IsCoCartesianEdge q (r.app _ e) ∧
            IsCoCartesianEdge (opFunctor.map (pullback.lift r s h)) (opObjEquiv.symm e)) ∧
    ∀ (n : ℕ) (c : V _⦋0⦌) (x : M _⦋0⦌), q.app _ c = NFin.pt n → s.app _ x = NMarked.pt 0 →
      ∃ e : M _⦋1⦌, r.app _ (M.δ 1 e) = c ∧ M.δ 0 e = x ∧
        s.app _ e = (NMarked.forgetEdge Unit n).edge ∧ IsCoCartesianEdge s e

/-- For a weak enrichment `(s, r)`, the vertices of the data whose family sends the inclusions of
intervals keeping the last vertex to coCartesian edges, and the simplices on them. -/
noncomputable def leftModuleVertices : (leftModuleData q s r A).Subcomplex :=
  fullSubcomplex _ {x | IsWeakEnrichment q s r ∧ ∀ e, NDelta.IsLastVertexEdge e →
    IsCoCartesianEdge s
      (((homVertexEquiv (NDelta.{u} 1) M).symm
        ((leftModuleData.sections q s r A).app _ x)).app _ e)}

/-- For a module `(s, r)` over a symmetric monoidal infinity-category `q` and an associative
algebra `A` in `q`, the left `A`-modules in the module, tensored over `q` in turn: the objects over
the set without points form the infinity-category `LMod_A(M)`, and `q` acts by `x ↦ c ⊗ x`.

An object over a set of `n` points is a family `[k] ↦ G k` of `s` over its disjoint union with the
`k` steps of `[k]` that sends the inclusions of intervals keeping the last vertex to coCartesian
edges, with natural coCartesian edges from its image to `A` and to a family of `n` objects of `q`.
This is the fibre over `A` of the left modules, sets with a marked point taking the place of the
operad `RM`.  As there, `(s, r)` may be any weak enrichment over `q`.

See more: lurie-ha p.730 ; lurie-ha p.516 ; lurie-ha p.541
Convention: S a point; left modules where the source has right ones, over a commutative algebra, acting on the same side; form of 4.2.2.10: (1) holds as `A` is an algebra, (3) gives coCartesian edges to `A`, no strict identification, no transports; `RM` in one-colour form; empty if (s, r) is no weak enrichment. -/
noncomputable abbrev leftModuleFamily : SSet.{u} :=
  leftModuleVertices q s r A

namespace leftModuleFamily

/-- The family `[k] ↦ G k` of a left module in a module with its edges to the algebra and to its
objects of `q`: at each `[k]` the triple of the object of the module and the two edges of `V`.

See more: lurie-ha p.541 ; lurie-ha p.516
Convention: the source describes the infinity-category by such families through a universal property; this is its evaluation map, at each `[k]` with its two edges, on the objects of `RM` with one module colour, the form of tensored categories of HA 4.2.2.18. -/
noncomputable def evaluation : NDelta.{u} 1 ⊗ leftModuleFamily q s r A ⟶
    M ⊗ ((ihom (Δ[1] : SSet.{u})).obj V ⊗ (ihom (Δ[1] : SSet.{u})).obj V) :=
  (NDelta.{u} 1 ◁ (leftModuleVertices q s r A).ι) ≫
    lift (MonoidalClosed.uncurry (leftModuleData.sections q s r A))
      (MonoidalClosed.uncurry (leftModuleData.edges q s r A) ≫
        ((coCartesianArrows q).ι ⊗ₘ (coCartesianArrows q).ι))

/-- The map of left modules in a module to the marked sets: an object goes to the set it is
over.

See more: lurie-ha p.730 ; lurie-ha p.541
Convention: the source's map to `RM`, restricted to the left modules over the fixed algebra `A`; in the commutative model the map to sets with one marked point: only the objects of `RM` with one module colour occur, as in HA 4.2.2.18 for tensored categories. -/
noncomputable def toBase : leftModuleFamily q s r A ⟶ NMarked.{u} Unit :=
  (leftModuleVertices q s r A).ι ≫ leftModuleData.toSections q s r A ≫ stepSections.set q s

/-- The map of left modules in a module to `V`, the commutative algebra in infinity-categories that
acts on them: an object goes to its family `c` of acting objects of `q`, as under `r` for the module
`(s, r)` itself.  The associative algebra `A` in `q` is fixed and is not a value of this map.  It is
the structure map `r` of the module after the forgetful functor
(`InfinityCat.leftModuleFamily.IsUnderlyingFunctor.comp_algebra`; there is such a functor,
`InfinityCat.leftModuleFamily.exists_underlyingFunctor`).

See more: lurie-ha p.730 ; lurie-ha p.541 ; lurie-ha p.519
Convention: the component of the structure map at the colour of the acting objects of `q`, which the source's fixed base carries: the family `c` of objects, as the map to the algebra in the tensored model of 4.2.2.19; not the forgetful map to the module, which is `evaluation` at `[0]`. -/
noncomputable def toAlgebra : leftModuleFamily q s r A ⟶ V :=
  (leftModuleVertices q s r A).ι ≫ leftModuleData.toSections q s r A ≫
    stepSections.coefficient q s

/-- The two maps of left modules in a module lie over the same pointed sets. -/
theorem toAlgebra_comp : toAlgebra q s r A ≫ q = toBase q s r A ≫ NMarked.collapse := by
  simp only [toAlgebra, toBase, stepSections.coefficient, stepSections.set, Category.assoc,
    pullback.condition]

end leftModuleFamily

end InfinityCat
