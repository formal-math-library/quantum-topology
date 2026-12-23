import Canon.AlgebraicTopology.Quasicategory.Colimit
import Mathlib.AlgebraicTopology.Quasicategory.InnerFibration
import Mathlib.AlgebraicTopology.Quasicategory.StrictBicategory
import Mathlib.AlgebraicTopology.SimplicialSet.HornColimits
import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic

/-!
# Beck–Chevalley fibrations

Fibres of a map of simplicial sets over a vertex and over an edge, Cartesian and cocartesian edges,
adjunctions between the fibres over the two ends of an edge, limit cones and pullback squares in a
simplicial set, and the Beck–Chevalley condition on a fibration.
-/

universe u

open CategoryTheory SimplicialCategory MonoidalCategory CartesianMonoidalCategory Limits Simplicial

namespace SSet

variable {C X : SSet.{u}}

/-- The fibre of a map `q : C ⟶ X` over the vertex `x`: the pullback of `q` along the map from the
point to `X` with value `x`. -/
noncomputable abbrev fiber (q : C ⟶ X) (x : X _⦋0⦌) : SSet.{u} :=
  pullback q (const (X := Δ[0]) x)

/-- The fibre of an inner fibration over the vertex `x`, as a quasi-category. -/
noncomputable abbrev fiberQCat (q : C ⟶ X) [InnerFibration q] (x : X _⦋0⦌) : QCat.{u} :=
  ⟨fiber q x, (quasicategory_iff_of_isTerminal (pullback.snd q (const x))
    stdSimplex.isTerminalObj₀).2
      ⟨MorphismProperty.pullback_snd (P := innerFibrations) _ _ (mem_innerFibrations q)⟩⟩

/-- An edge `e` of `C` is *`q`-cocartesian*, for a map `q : C ⟶ X`, if for every `n ≥ 2` each horn
`Λ[n, 0] ⟶ C` whose first edge, from the vertex `0` to the vertex `1`, is `e` extends to an
`n`-simplex of `C` over any prescribed simplex of `X` that it lies over. -/
def IsCocartesianEdge (q : C ⟶ X) (e : C _⦋1⦌) : Prop :=
  ∀ (n : ℕ) (σ : (Λ[n + 2, 0] : SSet.{u}) ⟶ C) (τ : Δ[n + 2] ⟶ X),
    σ.app _ (horn.edge (n + 2) 0 0 1 (Fin.zero_le _) (by
      rw [Finset.insert_eq_of_mem (Finset.mem_insert_self _ _)]
      exact Finset.card_le_two.trans (by omega))) = e →
    ∀ sq : CommSq σ Λ[n + 2, 0].ι q τ, sq.HasLift

/-- An edge `e` of `C` is *`q`-Cartesian*, for a map `q : C ⟶ X`, if for every `n ≥ 2` each horn
`Λ[n, n] ⟶ C` whose last edge, from the vertex `n - 1` to the vertex `n`, is `e` extends to an
`n`-simplex of `C` over any prescribed simplex of `X` that it lies over. This holds exactly when the
map of slices `C_{/e} ⟶ C_{/y} ×_{X_{/q y}} X_{/q e}`, with `y` the target of `e`, is a trivial Kan
fibration, as the source defines it
(`FoundationalLemmas.CoCartesianSlice.trivialFibrations_sliceMapOver_iff`).

See more: lurie-htt p.134 ; lurie-htt p.133
Convention: stated for every map `q`; for the inner fibrations of the source the horn-filling form is equivalent to its definition by slices. -/
def IsCartesianEdge (q : C ⟶ X) (e : C _⦋1⦌) : Prop :=
  ∀ (n : ℕ) (σ : (Λ[n + 2, Fin.last (n + 2)] : SSet.{u}) ⟶ C) (τ : Δ[n + 2] ⟶ X),
    σ.app _ (horn.edge (n + 2) (Fin.last (n + 2)) (Fin.last (n + 1)).castSucc (Fin.last (n + 2))
      (Fin.le_last _) (by
        rw [Finset.insert_eq_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))]
        exact Finset.card_le_two.trans (by omega))) = e →
    ∀ sq : CommSq σ Λ[n + 2, Fin.last (n + 2)].ι q τ, sq.HasLift


/-- Composition with `g : B ⟶ B'`, as a functor between the homotopy categories of the simplicial
sets of maps from `A` to `B` and from `A` to `B'`. -/
noncomputable abbrev hoPost (A : SSet.{u}) {B B' : SSet.{u}} (g : B ⟶ B') :
    hoFunctor.obj ((ihom A).obj B) ⥤ hoFunctor.obj ((ihom A).obj B') :=
  (hoFunctor.map ((ihom A).map g)).toFunctor

/-- Precomposition with `g : A' ⟶ A`, as a functor between the homotopy categories of the simplicial
sets of maps from `A` to `B` and from `A'` to `B`. -/
noncomputable abbrev hoPre {A A' : SSet.{u}} (g : A' ⟶ A) (B : SSet.{u}) :
    hoFunctor.obj ((ihom A).obj B) ⥤ hoFunctor.obj ((ihom A').obj B) :=
  (hoFunctor.map ((MonoidalClosed.pre g).app B)).toFunctor

/-- The morphism `P` of the homotopy category of the simplicial set of maps from `K` to `D` is the
class of the homotopy `H`, read as an edge of that simplicial set. -/
def IsHomotopyClass {K D : SSet.{u}} (H : K ⊗ Δ[1] ⟶ D) {a b : hoFunctor.obj ((ihom K).obj D)}
    (P : a ⟶ b) : Prop :=
  ∃ e : Truncated.Edge (X := (truncation 2).obj ((ihom K).obj D)) a.as.as b.as.as,
    e.edge = yonedaEquiv (MonoidalClosed.curry H) ∧ P = Truncated.HomotopyCategory.homMk e

theorem exists_isHomotopyClass {A B₀ B₁ : QCat.{u}} {D : SSet.{u}} (f₀ : A ⟶ B₀) (f₁ : A ⟶ B₁)
    (g₀ : B₀.obj ⟶ D) (g₁ : B₁.obj ⟶ D) (H : A.obj ⊗ Δ[1] ⟶ D)
    (h₀ : lift (𝟙 _) (const (stdSimplex.obj₀Equiv.symm 0)) ≫ H = f₀.hom ≫ g₀)
    (h₁ : lift (𝟙 _) (const (stdSimplex.obj₀Equiv.symm 1)) ≫ H = f₁.hom ≫ g₁) :
    ∃ P : (hoPost A.obj g₀).obj (CatEnrichedOrdinary.homEquiv f₀) ⟶
      (hoPost A.obj g₁).obj (CatEnrichedOrdinary.homEquiv f₁), IsHomotopyClass H P := by
  have key (i : Fin 2) (g : A.obj ⟶ D)
      (h : lift (𝟙 A.obj) (const (stdSimplex.obj₀Equiv.symm i)) ≫ H = g) :
      (stdSimplex.{u}.map (SimplexCategory.δ (1 - i)) : Δ[0] ⟶ Δ[1]) ≫ MonoidalClosed.curry H =
        MonoidalClosed.curry (fst A.obj Δ[0] ≫ g) := by
    rw [← MonoidalClosed.curry_natural_left, ← h, ← Category.assoc]
    refine congrArg (fun φ => MonoidalClosed.curry (φ ≫ H))
      (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
    · rw [whiskerLeft_fst, Category.assoc, lift_fst, Category.comp_id]
    · rw [whiskerLeft_snd, Category.assoc, lift_snd, comp_const]
      rw [← comp_const (snd A.obj Δ[0])]
      congr 1
      apply yonedaEquiv.injective
      rw [yonedaEquiv_map, yonedaEquiv_const]
      exact stdSimplex.ext _ _ fun j => by fin_cases i <;> fin_cases j <;> rfl
  exact ⟨Truncated.HomotopyCategory.homMk
    { edge := yonedaEquiv (MonoidalClosed.curry H)
      src_eq := congrArg yonedaEquiv (key 0 _ h₀)
      tgt_eq := congrArg yonedaEquiv (key 1 _ h₁) }, _, rfl, rfl⟩

theorem IsHomotopyClass.eq {K D : SSet.{u}} {H : K ⊗ Δ[1] ⟶ D}
    {a b : hoFunctor.obj ((ihom K).obj D)} {P P' : a ⟶ b} (hP : IsHomotopyClass H P)
    (hP' : IsHomotopyClass H P') : P = P' := by
  obtain ⟨e, he, rfl⟩ := hP
  obtain ⟨e', he', rfl⟩ := hP'
  rw [Truncated.Edge.ext (he.trans he'.symm)]

theorem IsHomotopyClass.hoPre {K K' D : SSet.{u}} {H : K ⊗ Δ[1] ⟶ D}
    {a b : hoFunctor.obj ((ihom K).obj D)} {Q : a ⟶ b} (g : K' ⟶ K)
    (hQ : IsHomotopyClass H Q) : IsHomotopyClass (g ▷ Δ[1] ≫ H) ((hoPre g D).map Q) := by
  obtain ⟨e, he, rfl⟩ := hQ
  refine ⟨_, ?_, rfl⟩
  change ((MonoidalClosed.pre g).app D).app _ e.edge = _
  rw [he, ← yonedaEquiv_comp, MonoidalClosed.curry_pre_app]
  rfl

theorem IsHomotopyClass.eqToHom_comp {K D : SSet.{u}} {H : K ⊗ Δ[1] ⟶ D}
    {a a' b : hoFunctor.obj ((ihom K).obj D)} {P : a ⟶ b} (h : a' = a)
    (hP : IsHomotopyClass H P) : IsHomotopyClass H (eqToHom h ≫ P) := by
  subst h
  rw [eqToHom_refl, Category.id_comp]
  exact hP

theorem base_eqToHom {A B : QCat.{u}} {f g : A ⟶ B} (h : f = g) :
    CatEnrichedOrdinary.Hom.base
        (@eqToHom (A ⟶ B) (Bicategory.homCategory A B).toCategoryStruct f g h) =
      eqToHom (congrArg CatEnrichedOrdinary.homEquiv h) := by
  subst h
  rfl

/-- The part of `C` over the edge `f` of `X`: the pullback of `q` along the map `Δ[1] ⟶ X` that is
`f`. -/
noncomputable abbrev overEdge (q : C ⟶ X) {x y : X _⦋0⦌} (f : Edge x y) : SSet.{u} :=
  pullback q (yonedaEquiv.symm f.edge)

/-- A homotopy `H` in `C` over the edge `f`, as a map into the part of `C` over `f`. -/
noncomputable def overEdgeLift (q : C ⟶ X) {x y : X _⦋0⦌} (f : Edge x y) {K : SSet.{u}}
    (H : K ⊗ Δ[1] ⟶ C) (hH : H ≫ q = snd _ _ ≫ yonedaEquiv.symm f.edge) :
    K ⊗ Δ[1] ⟶ overEdge q f :=
  pullback.lift H (snd _ _) hH

/-- The fibre over the source of the edge `f`, inside the part of `C` over `f`. -/
noncomputable def overEdgeSrc (q : C ⟶ X) {x y : X _⦋0⦌} (f : Edge x y) :
    fiber q x ⟶ overEdge q f :=
  pullback.lift (pullback.fst _ _) (const (stdSimplex.obj₀Equiv.symm 0)) (by
    rw [pullback.condition, comp_const, const_comp]
    congr 1
    change _ = X.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op f.edge
    rw [show SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 = SimplexCategory.δ 1 by decide]
    exact f.src_eq.symm)

/-- The fibre over the target of the edge `f`, inside the part of `C` over `f`. -/
noncomputable def overEdgeTgt (q : C ⟶ X) {x y : X _⦋0⦌} (f : Edge x y) :
    fiber q y ⟶ overEdge q f :=
  pullback.lift (pullback.fst _ _) (const (stdSimplex.obj₀Equiv.symm 1)) (by
    rw [pullback.condition, comp_const, const_comp]
    congr 1
    change _ = X.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op f.edge
    rw [show SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 = SimplexCategory.δ 0 by decide]
    exact f.tgt_eq.symm)

theorem overEdgeLift_zero (q : C ⟶ X) {x y : X _⦋0⦌} (f : Edge x y) {K : SSet.{u}}
    (H : K ⊗ Δ[1] ⟶ C) (hH : H ≫ q = snd _ _ ≫ yonedaEquiv.symm f.edge) (g : K ⟶ fiber q x)
    (h : lift (𝟙 _) (const (stdSimplex.obj₀Equiv.symm 0)) ≫ H = g ≫ pullback.fst _ _) :
    lift (𝟙 _) (const (stdSimplex.obj₀Equiv.symm 0)) ≫ overEdgeLift q f H hH =
      g ≫ overEdgeSrc q f := by
  apply pullback.hom_ext
  · rw [Category.assoc, overEdgeLift, pullback.lift_fst, h, Category.assoc, overEdgeSrc,
      pullback.lift_fst]
  · rw [Category.assoc, overEdgeLift, pullback.lift_snd, lift_snd, Category.assoc, overEdgeSrc,
      pullback.lift_snd, comp_const]

theorem overEdgeLift_one (q : C ⟶ X) {x y : X _⦋0⦌} (f : Edge x y) {K : SSet.{u}}
    (H : K ⊗ Δ[1] ⟶ C) (hH : H ≫ q = snd _ _ ≫ yonedaEquiv.symm f.edge) (g : K ⟶ fiber q y)
    (h : lift (𝟙 _) (const (stdSimplex.obj₀Equiv.symm 1)) ≫ H = g ≫ pullback.fst _ _) :
    lift (𝟙 _) (const (stdSimplex.obj₀Equiv.symm 1)) ≫ overEdgeLift q f H hH =
      g ≫ overEdgeTgt q f := by
  apply pullback.hom_ext
  · rw [Category.assoc, overEdgeLift, pullback.lift_fst, h, Category.assoc, overEdgeTgt,
      pullback.lift_fst]
  · rw [Category.assoc, overEdgeLift, pullback.lift_snd, lift_snd, Category.assoc, overEdgeTgt,
      pullback.lift_snd, comp_const]

theorem overEdgeLift_whisker (q : C ⟶ X) {x y : X _⦋0⦌} (f : Edge x y) {K K' : SSet.{u}}
    (g : K' ⟶ K) (H : K ⊗ Δ[1] ⟶ C) (hH : H ≫ q = snd _ _ ≫ yonedaEquiv.symm f.edge)
    (H' : K' ⊗ Δ[1] ⟶ C) (hH' : H' ≫ q = snd _ _ ≫ yonedaEquiv.symm f.edge)
    (h : H' = g ▷ Δ[1] ≫ H) :
    overEdgeLift q f H' hH' = g ▷ Δ[1] ≫ overEdgeLift q f H hH := by
  apply pullback.hom_ext
  · rw [overEdgeLift, pullback.lift_fst, Category.assoc, overEdgeLift, pullback.lift_fst, h]
  · rw [overEdgeLift, pullback.lift_snd, Category.assoc, overEdgeLift, pullback.lift_snd,
      whiskerRight_snd]

/-- An adjunction between the fibres of an inner fibration `q` over the two ends of an edge `f` from
`x` to `y`: a functor `push` with cocartesian edges over `f` from the objects to their images, a
functor `pull` with Cartesian edges over `f` from the images to the objects, and an adjunction of
`push` and `pull`. Its unit fits these edges: the edge from `c` to `push c` is, up to homotopy, the
unit at `c` followed by the edge from `pull (push c)` to `push c`, and this naturally in `c`. If `q`
has Cartesian and cocartesian lifts of edges, there is one along every edge of the base:
`ComplementaryLemmas.nonempty_fiberAdjunction`. -/
structure FiberAdjunction (q : C ⟶ X) [InnerFibration q] {x y : X _⦋0⦌} (f : Edge x y) where
  /-- The functor from the fibre over `x` to the fibre over `y`. -/
  push : fiberQCat q x ⟶ fiberQCat q y
  /-- The functor from the fibre over `y` to the fibre over `x`. -/
  pull : fiberQCat q y ⟶ fiberQCat q x
  /-- The edges over `f` from the objects of the fibre over `x` to their images under `push`. -/
  pushHomotopy : fiber q x ⊗ Δ[1] ⟶ C
  pushHomotopy_over : pushHomotopy ≫ q = snd _ _ ≫ yonedaEquiv.symm f.edge
  pushHomotopy_zero :
    lift (𝟙 _) (const (stdSimplex.obj₀Equiv.symm 0)) ≫ pushHomotopy = pullback.fst _ _
  pushHomotopy_one :
    lift (𝟙 _) (const (stdSimplex.obj₀Equiv.symm 1)) ≫ pushHomotopy = push.hom ≫ pullback.fst _ _
  pushHomotopy_cocartesian (c : (fiber q x) _⦋0⦌) :
    IsCocartesianEdge q (yonedaEquiv (lift (const c) (𝟙 Δ[1]) ≫ pushHomotopy))
  /-- The edges over `f` from the images under `pull` to the objects of the fibre over `y`. -/
  pullHomotopy : fiber q y ⊗ Δ[1] ⟶ C
  pullHomotopy_over : pullHomotopy ≫ q = snd _ _ ≫ yonedaEquiv.symm f.edge
  pullHomotopy_zero :
    lift (𝟙 _) (const (stdSimplex.obj₀Equiv.symm 0)) ≫ pullHomotopy = pull.hom ≫ pullback.fst _ _
  pullHomotopy_one :
    lift (𝟙 _) (const (stdSimplex.obj₀Equiv.symm 1)) ≫ pullHomotopy = pullback.fst _ _
  pullHomotopy_cartesian (d : (fiber q y) _⦋0⦌) :
    IsCartesianEdge q (yonedaEquiv (lift (const d) (𝟙 Δ[1]) ≫ pullHomotopy))
  /-- The functor `push` is left adjoint to `pull`. -/
  adj : Bicategory.Adjunction push pull
  unit_transport : ∃ (P : (hoPost (fiber q x) (overEdgeSrc q f)).obj
        (CatEnrichedOrdinary.homEquiv (𝟙 (fiberQCat q x))) ⟶
        (hoPost (fiber q x) (overEdgeTgt q f)).obj (CatEnrichedOrdinary.homEquiv push))
      (Q : (hoPost (fiber q y) (overEdgeSrc q f)).obj (CatEnrichedOrdinary.homEquiv pull) ⟶
        (hoPost (fiber q y) (overEdgeTgt q f)).obj
          (CatEnrichedOrdinary.homEquiv (𝟙 (fiberQCat q y)))),
    IsHomotopyClass (overEdgeLift q f pushHomotopy pushHomotopy_over) P ∧
      IsHomotopyClass (overEdgeLift q f pullHomotopy pullHomotopy_over) Q ∧
      P = (hoPost (fiber q x) (overEdgeSrc q f)).map adj.unit.base ≫
        (hoPre push.hom (overEdge q f)).map Q

/-- A terminal object of an ∞-category `Q`: a vertex `v` such that, for every vertex `w`, the
mapping space `homSpace Q w v` of maps from `w` to `v` is contractible, in the form that its map
to the point is a trivial fibration. In a quasi-category this says that these mapping spaces are
weakly contractible: `FurtherTheory.isHomTerminal_iff_isWeakEquivalence`. They are also the vertices
`v` such that every boundary of a simplex in `Q` with the last vertex `v` extends to the simplex,
the terminal objects of Joyal: `InfinityCat.isStronglyFinal_iff_isHomTerminal`.

See more: standard textbooks
Convention: `Q` is any simplicial set; in the source's setting, a quasi-category, the mapping spaces are Kan complexes, and for these a trivial fibration to the point is the same as weak contractibility; for other `Q` the same condition is the default. -/
def IsHomTerminal (Q : SSet.{u}) (v : Q _⦋0⦌) : Prop :=
  ∀ w : Q _⦋0⦌, trivialFibrations (toUnit (homSpace Q w v))

/-- The ∞-category of cones over a diagram `p : K ⟶ X`: the arrows of `Fun(K, X)` from a constant
diagram to `p`, formed as the pullback of the two evaluations `Fun(K, X^Δ¹) ⟶ Fun(K, X) × Fun(K, X)`
along the constant-diagram map and the constant map at `p`. -/
noncomputable abbrev coneSpace {K X : SSet.{u}} (p : K ⟶ X) : SSet.{u} :=
  pullback (lift ((ihom K).map (X.evVertex 0)) ((ihom K).map (X.evVertex 1)))
    (lift (MonoidalClosed.curry (snd K X ≫ X.toEHomStdSimplexZero))
      (const (diagramVertex (p ≫ X.toEHomStdSimplexZero))))

/-- The apex of a cone `c` over `p : K ⟶ X`, a vertex of `X`. -/
noncomputable def coneApex {K X : SSet.{u}} {p : K ⟶ X} (c : (coneSpace p) _⦋0⦌) : X _⦋0⦌ :=
  (pullback.snd _ _ : coneSpace p ⟶ X).app _ c

/-- The legs of a cone `c` over `p : K ⟶ X`: the natural transformation, a diagram of edges of `X`
indexed by `K`, from the constant diagram at the apex `coneApex c` to `p`. With the apex it makes
up the cone, an object of the ∞-category `coneSpace p` of cones over `p`; a limit of `p` is a
terminal object of it. By `SSet.existsUnique_coneApex_coneLegs_iff` the cones with apex `x` are
exactly the natural transformations from the constant diagram at `x` to `p`. The legs are an arrow
of the ∞-category `Fun(K, X)` from the constant diagram at the apex to `p`, and every such arrow is
that of exactly one cone with this apex: `SSet.existsUnique_coneApex_legsArrow_iff`.

See more: standard textbooks
Convention: `X` is any simplicial set; `Fun(K, X)` is the internal hom, and an arrow of it is taken as a diagram `K ⟶ X^Δ¹`, so that the cone category is the fat form of the slice over `p`. -/
noncomputable def coneLegs {K X : SSet.{u}} {p : K ⟶ X} (c : (coneSpace p) _⦋0⦌) :
    ((ihom K).obj (sHom Δ[1] X)) _⦋0⦌ :=
  (pullback.fst _ _ : coneSpace p ⟶ _).app _ c

/-- A cone over `p : K ⟶ X` is a *limit cone* if it is a terminal object of the simplicial set of
cones over `p`. -/
def IsLimitCone {K X : SSet.{u}} {p : K ⟶ X} (c : (coneSpace p) _⦋0⦌) : Prop :=
  IsHomTerminal (coneSpace p) c

/-- The square that a cone makes over an edge `e` of its diagram. It is the restriction along `e` of
the map on the cylinder that the cone is, by `InfinityCat.coneSquare_eq_coneCylinder`. -/
noncomputable def coneSquare {K X : SSet.{u}} {p : K ⟶ X} (c : (coneSpace p) _⦋0⦌)
    (e : Δ[1] ⟶ K) : Δ[1] ⊗ Δ[1] ⟶ X :=
  MonoidalClosed.uncurry
    (lift e (stdSimplex.isTerminalObj₀.from _) ≫
      MonoidalClosed.uncurry (yonedaEquiv.symm (coneLegs c)))

/-- Two edges `f` and `g` with the same target as a map from the horn `Λ[2, 2]`: its edge from `0`
to `2` goes to `f` and its edge from `1` to `2` to `g`. -/
noncomputable def hornCospan {X : SSet.{u}} {x y'' y : X _⦋0⦌} (f : Edge x y) (g : Edge y'' y) :
    (Λ[2, 2] : SSet.{u}) ⟶ X :=
  horn₂₂.isPushout.desc (yonedaEquiv.symm f.edge) (yonedaEquiv.symm g.edge) (by
    rw [stdSimplex.δ_comp_yonedaEquiv_symm, stdSimplex.δ_comp_yonedaEquiv_symm, f.tgt_eq,
      g.tgt_eq])

/-- Half of a square `s`: the triangle with the corners `(0, 0)`, `(1 - i, i)` and `(1, 1)`. -/
noncomputable def squareTriangle {X : SSet.{u}} (s : Δ[1] ⊗ Δ[1] ⟶ X) (i : Fin 2) : X _⦋2⦌ :=
  yonedaEquiv (lift
    (yonedaEquiv.symm (stdSimplex.triangle 0 (1 - i) 1 (Fin.zero_le _) (Fin.le_last _)))
    (yonedaEquiv.symm (stdSimplex.triangle 0 i 1 (Fin.zero_le _) (Fin.le_last _))) ≫ s)

/-- Two triangles `τ₁` and `τ₂` with the same long edge `h` make up a commutative square of `X`. It
is a *pullback square* if the cone over the cospan of `f` and `g` that it gives is a limit cone. In
an ∞-category `X` this says that the square, as a map on the join of a point with the cospan, is a
terminal object of the slice of `X` over the cospan:
`SSet.isPullbackSquare_iff_exists_sliceOver`. -/
def IsPullbackSquare {X : SSet.{u}} {x'' x y'' y : X _⦋0⦌} {f'' : Edge x'' y''} {g : Edge y'' y}
    {g'' : Edge x'' x} {f : Edge x y} {h : Edge x'' y} (τ₁ : Edge.CompStruct f'' g h)
    (τ₂ : Edge.CompStruct g'' f h) : Prop :=
  ∃ c : (coneSpace (hornCospan f g)) _⦋0⦌,
    squareTriangle (coneSquare c horn₂₂.ι₀₂) 0 = τ₂.simplex ∧
      squareTriangle (coneSquare c horn₂₂.ι₀₂) 1 = X.σ 0 h.edge ∧
    squareTriangle (coneSquare c horn₂₂.ι₁₂) 0 = τ₁.simplex ∧
      squareTriangle (coneSquare c horn₂₂.ι₁₂) 1 = X.σ 0 h.edge ∧
    IsLimitCone c

/-- The inner fibration `q` has a Cartesian edge over every edge of `X` with a given end over its
target and a cocartesian edge with a given end over its source, and it satisfies the Beck–Chevalley
condition for the commutative squares of `X` in the class `squares`. For a square with the edges
`f''` from `x''` to `y''`, `g` from `y''` to `y`, `g''` from `x''` to `x` and `f` from `x` to `y`
the condition is: take a Cartesian edge from `c''` to `c` over `g''`, a cocartesian edge from `c` to
`d` over `f`, a Cartesian edge from `e'` to `d` over `g` and a cocartesian edge from `c''` to `e`
over `f''`; then every edge from `e` to `e'` over `y''` that makes the diagram commute is
invertible. -/
def IsBeckChevalleyFibrationFor (q : C ⟶ X)
    (squares : ∀ ⦃x'' x y'' y : X _⦋0⦌⦄ ⦃f'' : Edge x'' y''⦄ ⦃g : Edge y'' y⦄ ⦃g'' : Edge x'' x⦄
      ⦃f : Edge x y⦄ ⦃h : Edge x'' y⦄, Edge.CompStruct f'' g h → Edge.CompStruct g'' f h → Prop) :
    Prop :=
  InnerFibration q ∧
  (∀ (c : C _⦋0⦌) (s : X _⦋1⦌), X.δ 0 s = q.app _ c →
    ∃ e : C _⦋1⦌, C.δ 0 e = c ∧ q.app _ e = s ∧ IsCartesianEdge q e) ∧
  (∀ (c : C _⦋0⦌) (s : X _⦋1⦌), X.δ 1 s = q.app _ c →
    ∃ e : C _⦋1⦌, C.δ 1 e = c ∧ q.app _ e = s ∧ IsCocartesianEdge q e) ∧
  ∀ ⦃x'' x y'' y : X _⦋0⦌⦄ ⦃f'' : Edge x'' y''⦄ ⦃g : Edge y'' y⦄ ⦃g'' : Edge x'' x⦄
    ⦃f : Edge x y⦄ ⦃h : Edge x'' y⦄ (τ₁ : Edge.CompStruct f'' g h) (τ₂ : Edge.CompStruct g'' f h),
    squares τ₁ τ₂ →
    ∀ ⦃c'' c d e e' : C _⦋0⦌⦄ ⦃a : Edge c'' c⦄ ⦃b' : Edge c d⦄ ⦃a' : Edge e' d⦄ ⦃b : Edge c'' e⦄
      ⦃v : Edge e e'⦄ ⦃w : Edge c'' e'⦄ ⦃k : Edge c'' d⦄ (T₁ : Edge.CompStruct a b' k)
      (T₂ : Edge.CompStruct w a' k) (T₃ : Edge.CompStruct b v w),
      IsCartesianEdge q a.edge → IsCocartesianEdge q b'.edge → IsCartesianEdge q a'.edge →
      IsCocartesianEdge q b.edge → q.app _ T₁.simplex = τ₂.simplex →
      q.app _ T₂.simplex = τ₁.simplex → q.app _ T₃.simplex = X.σ 1 f''.edge →
      Nonempty (Edge.InvStruct v)

/-- The inner fibration `q` has Cartesian and cocartesian edges over all edges of `X` and satisfies
the Beck–Chevalley condition for all pullback squares of `X`. -/
def IsBeckChevalleyFibration (q : C ⟶ X) : Prop :=
  IsBeckChevalleyFibrationFor q fun _ _ _ _ _ _ _ _ _ τ₁ τ₂ => IsPullbackSquare τ₁ τ₂

end SSet
