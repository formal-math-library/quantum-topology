import Canon.DerivedGeometry.DiscreteAlgebras.Sanity
import Canon.DerivedGeometry.LocallyAlmostFiniteType
import Canon.DerivedGeometry.Prestack.Sanity
import Canon.DerivedGeometry.RestrictedPoints
import Canon.Lemmas.DerivedGeometry.SlicePointEdges
import Canon.Lemmas.DerivedGeometry.SpecDiscretePoints
import Canon.Lemmas.InfinityCat.AugmentedSections
import Canon.Lemmas.InfinityCat.EquivalenceOverFibres
import Canon.Lemmas.InfinityCat.EquivalenceOverOfFibres
import Canon.Lemmas.InfinityCat.LeftStraighten.Formal.Point
import Canon.Lemmas.InfinityCat.LocalAlongExistence

/-!
# Tests for restrictions and spaces of points of prestacks

* The restriction along `g` is the pullback of the left fibration of `Y` along `g`, so it is again
  a left fibration, with value `Y(g(x))` at `x`, and restriction along the identity gives all of
  `Y`; restriction along the diagram of one algebra `A` gives `Y(A)`.
* The restriction to the `n`-truncated algebras consists of the points over these, and that of
  `Spec R` to the ordinary algebras is the functor of the maps out of `R`.
* A point of `Spec A` over `B` is a map of algebras from `A` to `B`; the final prestack has exactly
  one simplex in each degree over each algebra, its restriction along an endomorphism of the
  algebras is the graph, and its point over the zero algebra is not one over `ℚ`.
* The map of spaces of points of a map of prestacks applies the map, and preserves identities,
  composites and isomorphisms; every point over `A` is the value at the identity of a map from
  `Spec A`.
* The points of the constant prestack of a Kan complex `K` are `K`, and a map of Kan complexes acts
  on them as itself.
* A map of prestacks is an equivalence exactly when it is one on the points over each algebra.
* A map of affine prestacks acts on points by composition of maps of algebras: the endomorphism of
  the affine line that a polynomial `p` gives takes the point `b` to `p(b)` and to no other one.
-/

noncomputable section

namespace DerivedGeometry.RestrictedPointsSanity

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet Prestack

variable {k : Type u} [CommRing k]

/-- A restriction is the pullback of the left fibration of the prestack. -/
theorem isPullback_restrictedPoints (Y : Prestack k) {N : SSet.{u + 1}}
    (g : N ⟶ animatedAlgebras k) :
    IsPullback (restrictedPoints.point Y g) (restrictedPoints.base Y g) Y.proj g :=
  isPullback_fibreProduct Y.proj g

/-- A restriction is again a left fibration, a functor to spaces. -/
theorem leftFibrations_base (Y : Prestack k) {N : SSet.{u + 1}} (g : N ⟶ animatedAlgebras k) :
    SSet.leftFibrations (restrictedPoints.base Y g) :=
  MorphismProperty.of_isPullback (P := leftHornInclusions.rlp)
    (isPullback_restrictedPoints Y g) Y.property

/-- Restriction along the identity changes nothing. -/
theorem isIso_point_id (Y : Prestack k) :
    IsIso (restrictedPoints.point Y (𝟙 (animatedAlgebras k))) :=
  (isPullback_restrictedPoints Y (𝟙 _)).isIso_fst_of_isIso

/-- The value of a restriction at a vertex of the diagram is that of the prestack at its
algebra. -/
theorem exists_iso_fibre_base (Y : Prestack k) {N : SSet.{u + 1}} (g : N ⟶ animatedAlgebras k)
    (x : N _⦋0⦌) :
    ∃ e : (InfinityCat.fibre (restrictedPoints.base Y g) x : SSet.{u + 1}) ≅
        pointsAt Y (g.app _ x),
      e.hom ≫ (pointsAt Y (g.app _ x)).ι =
        (InfinityCat.fibre (restrictedPoints.base Y g) x).ι ≫ restrictedPoints.point Y g :=
  ⟨_, InfinityCat.fibreIsoOfIsPullback_hom_ι (isPullback_restrictedPoints Y g) x⟩

/-- The restriction to the `n`-truncated algebras consists of the points over these. -/
theorem range_point_truncated (Y : Prestack k) (n : ℕ) :
    Subcomplex.range (restrictedPoints.point Y (animatedAlgebras.truncated n).ι) =
      InfinityCat.fullSubcomplex Y.points
        {y | animatedAlgebras.IsTruncated n (Y.proj.app _ y)} := by
  ext d y
  constructor
  · rintro ⟨⟨⟨y, a⟩, h⟩, rfl⟩ v
    have h' : Y.proj.app _ y = a.1 := h
    change animatedAlgebras.IsTruncated n (Y.proj.app _ (Y.points.map v.op y))
    rw [NatTrans.naturality_apply, h']
    exact a.2 v
  · intro h
    refine ⟨⟨(y, ⟨Y.proj.app _ y, fun v => ?_⟩), rfl⟩, rfl⟩
    change animatedAlgebras.IsTruncated n _
    rw [← NatTrans.naturality_apply]
    exact h v

/-- The restriction of `Spec R` to the ordinary algebras, for an ordinary algebra `R`, is the
functor of the maps out of `R`. -/
theorem exists_restrictedPoints_spec_ordinary (R : CommAlgCat.{u} k) :
    ∃ e : (restrictedPoints (Spec ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)
        (ComposableArrows.mk₀ R))) (animatedAlgebras.ofAlgebraFunctor k) : SSet.{u + 1}) ⟶
          nerve (coyoneda.obj (op R)).Elements,
      trivialFibrations e ∧
        e ≫ nerveMap (CategoryOfElements.π (coyoneda.obj (op R))) = restrictedPoints.base _ _ := by
  let x : (restrictedPoints (Spec ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)
      (ComposableArrows.mk₀ R))) (animatedAlgebras.ofAlgebraFunctor k) : SSet.{u + 1}) _⦋0⦌ :=
    ⟨(Spec.identityPoint _, ComposableArrows.mk₀ R), Spec.proj_identityPoint _⟩
  obtain ⟨e, he, h, -⟩ := exists_trivialFibration_elements_of_isStronglyInitial
    (leftFibrations_base _ _) R (isStronglyInitial_specPoint x rfl) rfl
  exact ⟨e, he, h⟩

/-- A simplex of a point space lies over the degeneracy of the algebra. -/
theorem mem_pointsAt_iff (Y : Prestack k) (A : (animatedAlgebras k) _⦋0⦌) (d : SimplexCategoryᵒᵖ)
    (x : Y.points.obj d) :
    x ∈ (pointsAt Y A).obj d ↔ Y.proj.app d x = (SSet.const (X := Y.points) A).app d x := by
  change Y.proj.app d x ∈ (Subcomplex.ofSimplex A).obj d ↔ _
  rw [Subcomplex.mem_ofSimplex_obj_iff]
  constructor
  · rintro ⟨f, hf⟩
    rw [← hf, SimplexCategory.isTerminalZero.hom_ext f (SimplexCategory.const d.unop ⦋0⦌ 0)]
    rfl
  · intro h
    exact ⟨SimplexCategory.const _ ⦋0⦌ 0, h.symm⟩

/-- Restricting along the diagram of one algebra gives the space of points over it. -/
theorem range_point_const (Y : Prestack k) (A : (animatedAlgebras k) _⦋0⦌) :
    Subcomplex.range (restrictedPoints.point Y (SSet.const (X := Δ[0]) A)) = pointsAt Y A := by
  ext d x
  rw [mem_pointsAt_iff]
  constructor
  · rintro ⟨⟨⟨y, t⟩, h⟩, rfl⟩
    exact h
  · intro h
    exact ⟨⟨(x, (stdSimplex.isTerminalObj₀.from Y.points).app d x), h⟩, rfl⟩

/-- A point of `Spec A` over `B` is a map of algebras from `A` to `B`. -/
theorem nonempty_pointsAt_spec_iff (A B : (animatedAlgebras k) _⦋0⦌) :
    Nonempty ((pointsAt (Spec A) B : SSet.{u + 1}) _⦋0⦌) ↔ Nonempty (Edge A B) := by
  rw [← PrestackSanity.exists_point_over_iff]
  constructor
  · rintro ⟨⟨x, hx⟩⟩
    exact ⟨x, (InfinityCat.vertex_mem_fibre_iff _ _ _).1 hx⟩
  · rintro ⟨x, hx⟩
    exact ⟨⟨x, (InfinityCat.vertex_mem_fibre_iff _ _ _).2 hx⟩⟩

/-- The final prestack, with one point over each algebra. -/
def terminal : Prestack k :=
  ⟨Over.mk (𝟙 _), SSet.leftFibrations_id _⟩

/-- The final prestack has exactly one simplex in each degree over an algebra. -/
theorem existsUnique_pointsAt_terminal (A : (animatedAlgebras k) _⦋0⦌) (d : SimplexCategoryᵒᵖ) :
    ∃! x : (terminal (k := k)).points.obj d, x ∈ (pointsAt terminal A).obj d := by
  refine ⟨(animatedAlgebras k).map (SimplexCategory.const d.unop ⦋0⦌ 0).op A,
    (mem_pointsAt_iff _ _ _ _).2 rfl, fun x hx => ?_⟩
  exact (mem_pointsAt_iff _ _ _ _).1 hx

/-- The restriction of the final prestack along an endomorphism `g` of the algebras is the graph
of `g`: the one point at the index `a` is `g a`. -/
theorem existsUnique_restrictedPoints_terminal (g : animatedAlgebras k ⟶ animatedAlgebras k)
    (d : SimplexCategoryᵒᵖ) (a : (animatedAlgebras k).obj d) :
    ∃! x : (restrictedPoints terminal g : SSet.{u + 1}).obj d,
      (restrictedPoints.base terminal g).app d x = a ∧
        (restrictedPoints.point terminal g).app d x = g.app d a :=
  ⟨⟨(g.app d a, a), rfl⟩, ⟨rfl, rfl⟩, fun _ h => Subtype.ext (Prod.ext h.2 h.1)⟩

/-- The final prestack's point over the zero algebra is not a point over `ℚ`. -/
theorem not_mem_pointsAt_rationals :
    (animatedAlgebras.ofAlgebraFunctor ℚ).app (op ⦋0⦌) (ComposableArrows.mk₀
        (CommAlgCat.of ℚ PUnit.{1})) ∉
      (pointsAt (terminal (k := ℚ)) ((animatedAlgebras.ofAlgebraFunctor ℚ).app (op ⦋0⦌)
        (ComposableArrows.mk₀ (CommAlgCat.of ℚ ℚ)))).obj (op ⦋0⦌) := fun h =>
  DiscreteAlgebrasSanity.rationals_ne_zero_algebra
    (congrArg Subtype.val ((InfinityCat.vertex_mem_fibre_iff _ _ _).1 h)).symm

/-- The map of point spaces applies the map of prestacks. -/
theorem pointsAtMap_ι {Y Z : Prestack k} (f : Y ⟶ Z) (A : (animatedAlgebras k) _⦋0⦌) :
    pointsAtMap f A ≫ (pointsAt Z A).ι = (pointsAt Y A).ι ≫ Hom.points f :=
  Subcomplex.lift_ι _ _

/-- The identity acts as the identity. -/
theorem pointsAtMap_id (Y : Prestack k) (A : (animatedAlgebras k) _⦋0⦌) :
    pointsAtMap (𝟙 Y) A = 𝟙 _ := by
  rw [← cancel_mono (pointsAt Y A).ι, pointsAtMap_ι, Category.id_comp]
  exact Category.comp_id _

/-- Composites act as composites. -/
theorem pointsAtMap_comp {X Y Z : Prestack k} (f : X ⟶ Y) (g : Y ⟶ Z)
    (A : (animatedAlgebras k) _⦋0⦌) :
    pointsAtMap (f ≫ g) A = pointsAtMap f A ≫ pointsAtMap g A := by
  rw [← cancel_mono (pointsAt Z A).ι, pointsAtMap_ι, Category.assoc, pointsAtMap_ι,
    reassoc_of% (pointsAtMap_ι f A)]
  rfl

/-- An isomorphism of prestacks is one on all spaces of points. -/
theorem isIso_pointsAtMap {Y Z : Prestack k} (f : Y ⟶ Z) [IsIso f]
    (A : (animatedAlgebras k) _⦋0⦌) : IsIso (pointsAtMap f A) :=
  ⟨pointsAtMap (inv f) A, by rw [← pointsAtMap_comp, IsIso.hom_inv_id, pointsAtMap_id],
    by rw [← pointsAtMap_comp, IsIso.inv_hom_id, pointsAtMap_id]⟩

/-- The constant prestack of a Kan complex. -/
def constant (k : Type u) [CommRing k] (K : SSet.{u + 1}) [KanComplex K] : Prestack k :=
  ⟨Over.mk (fst (animatedAlgebras k) K),
    MorphismProperty.of_isPullback (P := leftHornInclusions.{u + 1}.rlp)
      (.flip (.of_is_product' (tensorProductIsBinaryProduct _ _) stdSimplex.isTerminalObj₀))
      (InfinityFoundations.leftFibrations_toPoint K)⟩

/-- The space of points of a constant prestack over any algebra is its value. -/
theorem isIso_pointsAt_constant (K : SSet.{u + 1}) [KanComplex K] (A : (animatedAlgebras k) _⦋0⦌) :
    IsIso ((pointsAt (constant k K) A).ι ≫ snd (animatedAlgebras k) K) := by
  refine (NatTrans.isIso_iff_isIso_app _).2 fun d => (isIso_iff_bijective _).2
    ⟨fun x y h => Subtype.ext (Prod.ext ?_ h), fun z => ⟨⟨((SSet.const (X := K) A).app d z, z),
      (mem_pointsAt_iff _ _ _ _).2 rfl⟩, rfl⟩⟩
  exact ((mem_pointsAt_iff _ _ _ _).1 x.2).trans ((mem_pointsAt_iff _ _ _ _).1 y.2).symm

/-- A map of Kan complexes acts on the points of the constant prestacks as itself. -/
theorem exists_pointsAtMap_constant {K L : SSet.{u + 1}} [KanComplex K] [KanComplex L] (φ : K ⟶ L) :
    ∃ f : constant k K ⟶ constant k L, ∀ A : (animatedAlgebras k) _⦋0⦌,
      pointsAtMap f A ≫ (pointsAt (constant k L) A).ι ≫ snd (animatedAlgebras k) L =
        (pointsAt (constant k K) A).ι ≫ snd (animatedAlgebras k) K ≫ φ :=
  ⟨ObjectProperty.homMk (Over.homMk (animatedAlgebras k ◁ φ) (whiskerLeft_fst _ _)), fun _ => rfl⟩

/-- Every point of `Y` over `A` is the value at the identity of a map `Spec A ⟶ Y`. -/
theorem exists_pointsAtMap_identityPoint (Y : Prestack k) (A : (animatedAlgebras k) _⦋0⦌)
    (y : (pointsAt Y A : SSet.{u + 1}) _⦋0⦌) :
    ∃ f : Spec A ⟶ Y, (pointsAtMap f A).app (op ⦋0⦌) ⟨Spec.identityPoint A,
      (InfinityCat.vertex_mem_fibre_iff _ _ _).2 (Spec.proj_identityPoint A)⟩ = y := by
  have := animatedAlgebras.quasicategory k
  obtain ⟨f, hf, hfy⟩ := Y.property.exists_map_of_isStronglyInitial (Spec A).proj
    (InfinityCat.HomInitial.isStronglyInitial_identity _) y.1
    (((InfinityCat.vertex_mem_fibre_iff _ _ _).1 y.2).trans (Spec.proj_identityPoint A).symm)
  exact ⟨ObjectProperty.homMk (Over.homMk f hf), Subtype.ext hfy⟩

/-- The map of constant prestacks that a map of Kan complexes gives. -/
def constantMap {K L : SSet.{u + 1}} [KanComplex K] [KanComplex L] (φ : K ⟶ L) :
    constant k K ⟶ constant k L :=
  ObjectProperty.homMk (Over.homMk (animatedAlgebras k ◁ φ) (whiskerLeft_fst _ _))

/-- The map of constant prestacks acts on the points over each algebra as the map of Kan complexes
itself, not only up to homotopy. -/
theorem pointsAtMap_constantMap {K L : SSet.{u + 1}} [KanComplex K] [KanComplex L] (φ : K ⟶ L)
    (A : (animatedAlgebras k) _⦋0⦌) :
    pointsAtMap (constantMap φ) A ≫ (pointsAt (constant k L) A).ι ≫ snd (animatedAlgebras k) L =
      (pointsAt (constant k K) A).ι ≫ snd (animatedAlgebras k) K ≫ φ :=
  rfl

/-- A map of prestacks is an equivalence exactly when it is one on the points over each algebra. -/
theorem isEquivalenceOver_iff_pointsAtMap {Y Z : Prestack k} (f : Y ⟶ Z) :
    InfinityCat.IsEquivalenceOver Y.proj Z.proj (Hom.points f) ↔
      ∀ A : (animatedAlgebras k) _⦋0⦌, InfinityCat.IsEquivalence (pointsAtMap f A) := by
  have := animatedAlgebras.quasicategory k
  have := Y.property.innerFibration
  have := Z.property.innerFibration
  refine ⟨fun h A => h.isEquivalence_fibreMap A, fun h =>
    InfinityCat.isEquivalenceOver_of_isWeakEquivalence_fibres Y.property Z.property f.hom
      fun A => ?_⟩
  let eY := (InfinityCat.isPullback_fibre_point Y.proj A).isoPullback
  let eZ := (InfinityCat.isPullback_fibre_point Z.proj A).isoPullback
  have e : overFibreMap f.hom A = eY.inv ≫ pointsAtMap f A ≫ eZ.hom := by
    rw [Iso.eq_inv_comp]
    refine Limits.pullback.hom_ext ?_ (stdSimplex.isTerminalObj₀.hom_ext _ _)
    simp [eY, eZ, InfinityCat.fibreMap]
  rw [e]
  exact (HigherCat.isWeakEquivalence_of_isIso _).comp
    ((h A).isWeakEquivalence.comp (HigherCat.isWeakEquivalence_of_isIso _))

/-- The point of `Spec A` over `B` that a map of algebras from `A` to `B` gives. -/
def specPoint {A B : (animatedAlgebras k) _⦋0⦌} (ψ : Edge A B) :
    (pointsAt (Spec A) B : SSet.{u + 1}) _⦋0⦌ :=
  ⟨slicePointOfEdge ψ, (InfinityCat.vertex_mem_fibre_iff _ _ _).2 (SSet.yonedaEquiv_const B)⟩

/-- A map of affine prestacks acts on points by composition of maps of algebras: if it takes the
identity of `A` to `φ`, it takes `ψ` to the composite of `φ` and `ψ`, up to an edge. -/
theorem nonempty_edge_pointsAtMap_spec {R A B : (animatedAlgebras k) _⦋0⦌} (f : Spec A ⟶ Spec R)
    {φ : Edge R A} (hf : (Hom.points f).app _ (Spec.identityPoint A) = (specPoint φ).1)
    {ψ : Edge A B} {χ : Edge R B} (c : Edge.CompStruct φ ψ χ) :
    Nonempty (Edge ((pointsAtMap f B).app _ (specPoint ψ)) (specPoint χ)) := by
  have := animatedAlgebras.quasicategory k
  let e₁ : Edge (specPoint φ).1 ((Hom.points f).app _ (specPoint ψ).1) :=
    ((sliceEdgeOfEdge ψ).map (Hom.points f)).ofEq hf rfl
  obtain ⟨e₂, h₂, -⟩ := (Spec R).property.exists_comparison (sliceEdgeOfEdge φ) (sliceEdgeOfEdge χ)
    (b := ψ.ofEq (SSet.yonedaEquiv_const A).symm (SSet.yonedaEquiv_const B).symm)
    (c.ofEq (forget_sliceEdgeOfEdge φ).symm rfl (forget_sliceEdgeOfEdge χ).symm)
  refine (Spec R).property.nonempty_edge_fibre e₁ e₂ (Eq.trans ?_ h₂.symm) _ _
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app (Hom.points_proj f) _) _).trans
    (forget_sliceEdgeOfEdge ψ)

/-- The map of animated algebras that a map of ordinary algebras gives. -/
def algebraMapEdge {R S : CommAlgCat.{u} k} (φ : R ⟶ S) :
    Edge ((animatedAlgebras.ofAlgebraFunctor k).app _ (nerveEquiv.symm R))
      ((animatedAlgebras.ofAlgebraFunctor k).app _ (nerveEquiv.symm S)) :=
  (nerve.edgeMk φ).map (animatedAlgebras.ofAlgebraFunctor k)

/-- An edge between points over one algebra lies over the degenerate edge. -/
theorem proj_edge {Y : Prestack k} {A : (animatedAlgebras k) _⦋0⦌}
    {x y : (pointsAt Y A : SSet.{u + 1}) _⦋0⦌} (e : Edge x y) :
    Y.proj.app _ (e.map (Subcomplex.ι _)).edge = (Edge.id A).edge :=
  ((mem_pointsAt_iff _ _ _ _).1 e.edge.2).trans (InfinityCat.const_app_edge _ _)

/-- Maps of ordinary algebras whose points are joined by an edge are equal. -/
theorem eq_of_edge_specPoint {R S : CommAlgCat.{u} k} {φ φ' : R ⟶ S}
    (e : Edge (specPoint (algebraMapEdge φ)) (specPoint (algebraMapEdge φ'))) : φ = φ' :=
  eq_of_edge_slicePointOfEdge (e.map (Subcomplex.ι _)) (proj_edge e)

/-- The affine line. -/
def line (k : Type u) [CommRing k] : Prestack k :=
  Spec ((animatedAlgebras.ofAlgebraFunctor k).app _
    (nerveEquiv.symm (CommAlgCat.of k (Polynomial k))))

/-- An element `b` of an algebra `B`, as a point of the affine line over `B`. -/
def linePoint {B : CommAlgCat.{u} k} (b : B) : (pointsAt (line k)
    ((animatedAlgebras.ofAlgebraFunctor k).app _ (nerveEquiv.symm B)) : SSet.{u + 1}) _⦋0⦌ :=
  specPoint (algebraMapEdge (CommAlgCat.ofHom (Polynomial.aeval b)))

/-- The endomorphism of the affine line that a polynomial `p` gives takes the point `b` to `p(b)`
and to no other one, up to an edge. -/
theorem exists_pointsAtMap_linePoint_iff (p : Polynomial k) :
    ∃ f : line k ⟶ line k, ∀ {B : CommAlgCat.{u} k} (b c : B),
      Nonempty (Edge ((pointsAtMap f _).app _ (linePoint b)) (linePoint c)) ↔
        Polynomial.aeval b p = c := by
  obtain ⟨f, hf⟩ := exists_pointsAtMap_identityPoint (line k) _
    (specPoint (algebraMapEdge (k := k) (CommAlgCat.ofHom (Polynomial.aeval p))))
  have h {B : CommAlgCat.{u} k} (b : B) : Nonempty (Edge
      ((pointsAtMap f _).app _ (linePoint b)) (linePoint (Polynomial.aeval b p))) := by
    obtain ⟨c⟩ := (nerve.nonempty_compStruct_iff (CommAlgCat.ofHom (Polynomial.aeval (R := k) p))
      (CommAlgCat.ofHom (Polynomial.aeval (R := k) b))
      (CommAlgCat.ofHom (Polynomial.aeval (R := k) (Polynomial.aeval b p)))).2 (by
        ext : 1
        exact Polynomial.algHom_ext (by simp))
    exact nonempty_edge_pointsAtMap_spec f (congrArg Subtype.val hf) (c.map _)
  refine ⟨f, fun {B} b c => ⟨fun ⟨e⟩ => ?_, fun hc => hc ▸ h b⟩⟩
  obtain ⟨e'⟩ := h b
  obtain ⟨e''⟩ := (line k).property.nonempty_edge_fibre (e'.map (Subcomplex.ι _))
    (e.map (Subcomplex.ι _)) ((proj_edge e').trans (proj_edge e).symm) (linePoint _).2
    (linePoint c).2
  have := congrArg (fun φ => φ.hom (Polynomial.X : Polynomial k)) (eq_of_edge_specPoint e'')
  simpa using this

end DerivedGeometry.RestrictedPointsSanity

end
