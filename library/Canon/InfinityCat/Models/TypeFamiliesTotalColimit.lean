/-
Colimits of diagrams of finite families of types pushed forward to the underlying category.
-/
import Canon.InfinityCat.Models.TypeFamiliesCoCartesian
import Canon.Lemmas.InfinityCat.TypeFamiliesRelativeTensor
import Canon.Lemmas.InfinityCat.NerveColimit
import Canon.Lemmas.InfinityCat.NerveQCat

/-!
# Colimits of disjoint unions in the types with disjoint union

Let a cocone of finite families of types with vertex `Z` be given, in a pullback of the
symmetric monoidal infinity-category of finite families of types.  If it factors through
coCartesian edges into a cocone in the fibre over a vertex of the base over `⟨1⟩`, and the
latter is a colimit cocone, then `Z` is the colimit of the disjoint unions of the families of
the diagram: every point of `Z` is the image of a point of the diagram, and two points of the
diagram with the same image are joined by a chain of morphisms of the diagram.

## Main definitions and results

* `InfinityCat.TypeFam.TotalRel`: the relation between the points of the disjoint unions of a
  diagram of finite families of types given by the morphisms of the diagram.
* `InfinityCat.TypeFam.exists_eq_some_of_isColimitCocone`,
  `InfinityCat.TypeFam.eqvGen_totalRel_of_isColimitCocone`: the two properties of a cocone
  whose pushforward is a colimit cocone.
-/

open CategoryTheory SSet Simplicial Opposite Limits MonoidalCategory CartesianMonoidalCategory

namespace InfinityCat

namespace TypeFam

section Total

variable {J : Type 1} [Category.{0} J]

/-- The relation between the points of the disjoint unions of a diagram `X` of finite families
of types given by the morphisms of the diagram: the point `y` is related to the point `y'` if
the partial map of `X` at some morphism sends `y` to `y'`. -/
def TotalRel (X : J ⥤ TypeFam) (y y' : Σ j, (X.obj j).total) : Prop :=
  ∃ f : y.1 ⟶ y'.1, (X.map f).1.2 y.2 = some y'.2

/-- The point of the family with the one member `A` given by a point of `A`. -/
def singlePt {A : Type} (d : A) : (single.obj A).total :=
  ⟨(0 : Fin 1), d⟩

/-- Every point of the family with the one member `A` is given by a point of `A`. -/
theorem eq_singlePt {A : Type} (y : (single.obj A).total) : y = singlePt y.2 := by
  obtain ⟨i, d⟩ := y
  obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  rfl

variable {X : J ⥤ TypeFam} {D : J ⥤ Type} {c' : Cocone D} (a : X ⟶ D ⋙ single)

/-- The partial map of a natural transformation `a` to a diagram of types, followed by a leg
of a cocone `c'` of types, sends `x` to `z` exactly when `a` sends `x` to a point that the leg
sends to `z`. -/
theorem comp_mapCocone_eq_some_iff (j : J) (x : (X.obj j).total)
    (z : (single.obj c'.pt).total) :
    ((a ≫ (single.mapCocone c').ι).app j).1.2 x = some z ↔
      ∃ d : D.obj j, (a.app j).1.2 x = some (singlePt d) ∧ c'.ι.app j d = z.2 := by
  change ((a.app j).1.2 x).bind (fun y => some ⟨y.1, c'.ι.app j y.2⟩) = some z ↔ _
  rw [Option.bind_eq_some_iff, eq_singlePt z]
  constructor
  · rintro ⟨y, h1, h2⟩
    rw [eq_singlePt y] at h1
    exact ⟨y.2, h1, eq_of_heq (Sigma.mk.inj (Option.some.inj h2)).2⟩
  · rintro ⟨d, h1, h2⟩
    exact ⟨singlePt d, h1, congrArg (fun w => some (singlePt w)) h2⟩

variable (ha : ∀ j (y : (single.obj (D.obj j)).total), ∃! x, (a.app j).1.2 x = some y)

include ha in
/-- Let `a` be a natural transformation from a diagram of finite families of types to a
diagram of types whose partial maps are bijections onto the types, and `c'` a colimit cocone
of the diagram of types.  Then every point of the vertex of `c'` is the image of a point of
the disjoint unions of the families. -/
theorem exists_comp_mapCocone_eq_some (hc' : IsColimit c') (z : (single.obj c'.pt).total) :
    ∃ j x, ((a ≫ (single.mapCocone c').ι).app j).1.2 x = some z := by
  obtain ⟨j, d, hd⟩ := Types.jointly_surjective_of_isColimit hc' z.2
  obtain ⟨x, hx, -⟩ := ha j (singlePt d)
  exact ⟨j, x, (comp_mapCocone_eq_some_iff a j x z).2 ⟨d, hx, hd⟩⟩

include ha in
/-- Let `a` be a natural transformation from a diagram of finite families of types to a
diagram of types whose partial maps are bijections onto the types, and `c'` a colimit cocone
of the diagram of types.  Then two points of the disjoint unions of the families with the same
image in the vertex of `c'` are joined by a chain of morphisms of the diagram. -/
theorem eqvGen_totalRel_of_comp_mapCocone_eq_some (hc' : IsColimit c') {j j' : J}
    {x : (X.obj j).total} {x' : (X.obj j').total} {z : (single.obj c'.pt).total}
    (h : ((a ≫ (single.mapCocone c').ι).app j).1.2 x = some z)
    (h' : ((a ≫ (single.mapCocone c').ι).app j').1.2 x' = some z) :
    Relation.EqvGen (TotalRel X) ⟨j, x⟩ ⟨j', x'⟩ := by
  choose r hr hr' using ha
  -- a morphism of the diagram of types relates the preimages of a point and of its image
  have hrel : ∀ {j₁ j₂ : J} (f : j₁ ⟶ j₂) (d : D.obj j₁),
      TotalRel X ⟨j₁, r j₁ (singlePt d)⟩ ⟨j₂, r j₂ (singlePt (D.map f d))⟩ := by
    intro j₁ j₂ f d
    have h1 : ((X.map f ≫ a.app j₂).1.2 (r j₁ (singlePt d))) =
        some (singlePt (D.map f d)) := by
      rw [a.naturality f]
      change ((a.app j₁).1.2 (r j₁ (singlePt d))).bind _ = _
      rw [hr j₁ (singlePt d)]
      rfl
    change ((X.map f).1.2 (r j₁ (singlePt d))).bind (a.app j₂).1.2 = _ at h1
    obtain ⟨y, hy, hy'⟩ := Option.bind_eq_some_iff.1 h1
    exact ⟨f, hy.trans (congrArg some (hr' j₂ _ y hy'))⟩
  let s : Cocone D :=
    { pt := Prop
      ι :=
        { app := fun j₁ => ↾fun d =>
            Relation.EqvGen (TotalRel X) ⟨j₁, r j₁ (singlePt d)⟩ ⟨j, x⟩
          naturality := fun j₁ j₂ f => by
            refine ConcreteCategory.hom_ext _ _ fun d => ?_
            exact propext ⟨fun h2 => (Relation.EqvGen.rel _ _ (hrel f d)).trans _ _ _ h2,
              fun h2 => (Relation.EqvGen.rel _ _ (hrel f d)).symm.trans _ _ _ h2⟩ } }
  obtain ⟨d, hd, hd'⟩ := (comp_mapCocone_eq_some_iff a j x z).1 h
  obtain ⟨d', hd₂, hd₂'⟩ := (comp_mapCocone_eq_some_iff a j' x' z).1 h'
  have e1 : hc'.desc s (c'.ι.app j d) =
      Relation.EqvGen (TotalRel X) ⟨j, r j (singlePt d)⟩ ⟨j, x⟩ :=
    ConcreteCategory.congr_hom (hc'.fac s j) d
  have e2 : hc'.desc s (c'.ι.app j' d') =
      Relation.EqvGen (TotalRel X) ⟨j', r j' (singlePt d')⟩ ⟨j, x⟩ :=
    ConcreteCategory.congr_hom (hc'.fac s j') d'
  rw [hd', ← hd₂', e2, ← hr' j' _ x' hd₂] at e1
  have e3 : Relation.EqvGen (TotalRel X) ⟨j, r j (singlePt d)⟩ ⟨j, x⟩ := by
    rw [← hr' j _ x hd]
    exact Relation.EqvGen.refl _
  exact (e1.mpr e3).symm

end Total

section Prism

variable {B₀ : Type 1} [Category.{0} B₀] {Φ₀ : B₀ ⥤ FinPtd.{1}} {C : SSet.{1}}
  {t : C ⟶ nerve TypeFam} {p : C ⟶ nerve B₀} (sq : IsPullback t p proj (nerveMap Φ₀))
  {J : Type 1} [Category.{0} J] [Nonempty J] {X : J ⥤ TypeFam} {Z : TypeFam}
  (γ : X ⟶ (Functor.const J).obj Z) {v : (nerve B₀) _⦋0⦌}
  (hv : (nerveMap Φ₀).app _ v = NFin.pt 1)
  {G : nerve J ⊗ Δ[2] ⟶ C} {h : nerve J ⊗ Δ[1] ⟶ (fibre p v : SSet.{1})}
  {x : (fibre p v : SSet.{1}) _⦋0⦌}

include sq hv in
/-- **The colimit of a pushed forward diagram of finite families of types.**  In a pullback of
the finite families of types along the nerve of a functor to pointed finite sets, let `G` be a
map on the product with `Δ[2]` whose face opposite to the vertex `1` lies over a cocone `γ` of
finite families of types with vertex `Z`, whose face opposite to the vertex `2` consists of
coCartesian edges, and whose face opposite to the vertex `0` is a colimit cocone `h` in the
fibre over a vertex of the base that lies over `⟨1⟩`.  Then `Z` is the colimit of the disjoint
unions of the families of the diagram: every point of `Z` is the image under `γ` of a point of
the diagram, and two points of the diagram with the same image under `γ` are joined by a chain
of morphisms of the diagram. -/
theorem exists_and_eqvGen_totalRel_of_isColimitCocone
    (hG₁ : (nerve J ◁ stdSimplex.δ 1) ≫ G ≫ t = nerveHomotopy γ)
    (hG₂ : ∀ j, IsCoCartesianEdge p (yonedaEquiv (lift (const (nerveEquiv.symm j)) (𝟙 Δ[1]) ≫
      (nerve J ◁ stdSimplex.δ 2) ≫ G)))
    (hG₀ : (nerve J ◁ stdSimplex.δ 0) ≫ G = h ≫ (fibre p v).ι) (hcol : IsColimitCocone h x) :
    (∀ z : Z.total, ∃ j y, (γ.app j).1.2 y = some z) ∧
      ∀ (j j' : J) (y : (X.obj j).total) (y' : (X.obj j').total) (z : Z.total),
        (γ.app j).1.2 y = some z → (γ.app j').1.2 y' = some z →
          Relation.EqvGen (TotalRel X) ⟨j, y⟩ ⟨j', y'⟩ := by
  obtain ⟨e, he⟩ := exists_fibre_iso_of_isPullback sq hv
  have hcol' := (hcol.comp_iso e).comp_iso underlyingIso.symm
  obtain ⟨hx', -⟩ := id hcol'
  have hsingle : ((h ≫ e.hom) ≫ underlyingIso.symm.hom) ≫ nerveMap single =
      (nerve J ◁ stdSimplex.δ 0) ≫ G ≫ t := by
    have e1 : ((h ≫ e.hom) ≫ underlyingIso.symm.hom) ≫ underlyingIso.hom ≫
        (underlying proj).ι = h ≫ e.hom ≫ (underlying proj).ι := by
      simp
    exact e1.trans ((congrArg (h ≫ ·) he).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ t) hG₀.symm).trans (Category.assoc _ _ _))))
  generalize (h ≫ e.hom) ≫ underlyingIso.symm.hom = h' at hcol' hx' hsingle
  generalize underlyingIso.symm.hom.app (op ⦋0⦌) (e.hom.app (op ⦋0⦌) x) = x' at hcol' hx'
  have hD : nerveMap (functorOfNerveMap (ι₀ ≫ h')) = ι₀ ≫ h' := nerveMap_functorOfNerveMap _
  generalize functorOfNerveMap (ι₀ ≫ h') = D at hD
  obtain ⟨c', rfl, rfl⟩ := exists_nerveCocone_eq h' x' hD.symm hx'
  obtain ⟨hc'⟩ := (isColimitCocone_nerveCocone_iff c').1 hcol'
  have h0 : (nerve J ◁ stdSimplex.δ 0) ≫ G ≫ t = nerveHomotopy (single.mapCocone c').ι :=
    hsingle.symm.trans (nerveCocone_comp_nerveMap c' single)
  obtain rfl : Z = single.obj c'.pt := by
    have e1 : ι₁ ≫ nerveHomotopy γ = ι₁ ≫ nerveHomotopy (single.mapCocone c').ι :=
      (congrArg (ι₁ ≫ ·) hG₁).symm.trans ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ G ≫ t) (ι₁_whiskerLeft_δ_zero _).symm).trans
          ((Category.assoc _ _ _).trans (congrArg (ι₁ ≫ ·) h0))))
    rw [ι₁_nerveHomotopy, ι₁_nerveHomotopy] at e1
    obtain ⟨j₀⟩ := ‹Nonempty J›
    exact congrArg (fun φ : nerve J ⟶ nerve TypeFam =>
      nerveEquiv (φ.app (op ⦋0⦌) (nerveEquiv.symm j₀))) e1
  have ha₀ : ι₀ ≫ (nerve J ◁ stdSimplex.δ 2) ≫ G ≫ t = nerveMap X :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ G ≫ t) (ι₀_whiskerLeft_δ_two _)).trans
      ((Category.assoc _ _ _).trans ((congrArg (ι₀ ≫ ·) hG₁).trans (ι₀_nerveHomotopy γ))))
  have ha₁ : ι₁ ≫ (nerve J ◁ stdSimplex.δ 2) ≫ G ≫ t = nerveMap (D ⋙ single) :=
    (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ G ≫ t) (ι₀_whiskerLeft_δ_zero _).symm).trans
        ((Category.assoc _ _ _).trans ((congrArg (ι₀ ≫ ·) h0).trans
          (ι₀_nerveHomotopy (single.mapCocone c').ι))))
  have h2 := eq_nerveHomotopy _ ha₀ ha₁
  generalize homotopyTransformation _ ha₀ ha₁ = a at h2
  have hcomp : a ≫ (single.mapCocone c').ι = γ := comp_eq_of_prism (G ≫ t) h2 h0 hG₁
  have hbij : ∀ j (y : (single.obj (D.obj j)).total), ∃! x, (a.app j).1.2 x = some y := by
    intro j
    apply existsUnique_of_isCoCartesianEdge
    rw [← component_nerveHomotopy a j, ← h2]
    exact isCoCartesianEdge_app_of_isPullback sq (hG₂ j)
  rw [← hcomp]
  exact ⟨exists_comp_mapCocone_eq_some a hbij hc', fun j j' y y' z =>
    eqvGen_totalRel_of_comp_mapCocone_eq_some a hbij hc'⟩

end Prism

end TypeFam

end InfinityCat
