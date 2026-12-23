import Canon.Lemmas.DerivedGeometry.Cotangent.Components.RestrictionMaps
import Canon.Lemmas.DerivedGeometry.Cotangent.Formal.DerivationArrows
import Canon.Lemmas.InfinityCat.SolutionSet.UnderObjectsEdge
import Canon.Lemmas.InfinityCat.UniversalArrowEdges

/-!
# The universal property on components of a cotangent complex

The arrow from the triangle of a map to the square-zero triangle of a cotangent complex is
universal, and its components at the three vertices are the map of the algebras, the value of the
derivation and the identity.  So a natural map of components out of the pair of a cotangent
complex into an ordinary pair is the same as a map on the algebras with a compatible value on the
components of the algebra of that map.

## Main results

* `DerivedGeometry.Cotangent.existsUnique_componentsMap`.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial Opposite
  InfinityCat

noncomputable section

namespace DerivedGeometry.Cotangent

open Prism PolynomialModuleCat
open SSet.Truncated (HomotopyCategory)

attribute [local instance] SSet.quasicategory_infinityCategoryOfSpaces

variable {k : Type u} [CommRing k]

/-- The components of a diagram of functors on the prism along a vertical edge. -/
theorem componentsDiagram_column (d : (derivations k : SSet.{u + 1}) _⦋0⦌) (i : Fin 3) :
    (derivations.componentsDiagram d).app (op ⦋1⦌)
        (SSet.yonedaEquiv
          (lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) (𝟙 _) ≫ collapse.{u + 1})) =
      (derivations.componentsDiagram d).app (op ⦋1⦌)
        (ComposableArrows.mk₁ (derivations.arrow
          (monotone_vertexMap (le_refl i) (zero_le_one : (0 : Fin 2) ≤ 1)))) :=
  congrArg _ (shape_ext fun j => by fin_cases j <;> rfl)

variable {f : (animatedAlgebraMaps k) _⦋0⦌}

/-- The components of the triangle of the map of a derivation. -/
theorem componentsTriangle_topTriangle (d : (derivationsOf f) _⦋0⦌) :
    componentsTriangle (SSet.diagramVertex (topTriangle f)) =
      ComposableArrows.mk₂ (derivations.componentsBase d.1) (𝟙 _) := by
  have hd : (derivations.toMap k).app _ d.1 = f := (vertex_mem_fibre_iff _ _ _).1 d.2
  have e : componentsTriangle (SSet.diagramVertex (topTriangle f)) =
      (nerve ((PolynomialAlgebraCat k)ᵒᵖ ⥤ Type u) : SSet.{u + 1}).σ 1
        (ComposableArrows.mk₁ (derivations.componentsBase d.1)) := by
    unfold componentsTriangle
    rw [SSet.homOfVertex_diagramVertex_eq, topTriangle, Category.assoc]
    refine (SSet.stdSimplex.yonedaEquiv_σ_comp _ _).trans (congrArg _ ?_)
    refine Eq.trans ?_ (mk₁_conj _ _ _).symm
    refine Eq.trans ?_ (SSet.yonedaEquiv_comp _ _)
    exact congrArg (fun t : (animatedAlgebraMaps k) _⦋0⦌ =>
      SSet.yonedaEquiv (mapHom t ≫ componentsPresheaves (PolynomialAlgebraCat k))) hd.symm
  rw [e]
  refine ComposableArrows.ext₂ rfl rfl rfl ?_ ?_
  · exact ((Category.id_comp _).trans (Category.comp_id _)).symm
  · exact ((ComposableArrows.mk₁ (derivations.componentsBase d.1)).map_id (1 : Fin 2)).trans
      ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- The components of the vertex of an arrow given by a family of derivations. -/
theorem evalAt_of_prismFamily {d : (derivationsOf f) _⦋0⦌}
    {Y : (animatedModules k) _⦋0⦌}
    (e : SSet.Edge (SSet.diagramVertex (topTriangle f)) ((squareZeroTriangle k).app _ Y))
    {r : (Δ[0] : SSet.{u + 1}) ⟶ trianglesUnder f}
    (hh : underObjects.homotopy r = snd _ _ ≫ SSet.yonedaEquiv.symm e.edge)
    (hr : prismFamily r =
      collapse ▷ Δ[0] ≫ fst _ _ ≫ SSet.homOfVertex ((derivationData.diagram k).app _ d.1.1))
    (i : Fin 3) :
    (SSet.evalAt (algebraPresheaves k) (SSet.stdSimplex.obj₀Equiv.symm i)).app _ e.edge =
      (SSet.homOfVertex ((derivationData.diagram k).app _ d.1.1)).app _ (SSet.yonedaEquiv
        (lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) (𝟙 _) ≫ collapse.{u + 1})) := by
  let ψ : (Δ[1] : SSet.{u + 1}) ⟶ prism ⊗ (Δ[0] : SSet.{u + 1}) :=
    lift (lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) (𝟙 _))
      (SSet.stdSimplex.isTerminalObj₀.from _)
  have h : ψ ≫ prismFamily r =
      lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) (𝟙 _) ≫
        MonoidalClosed.uncurry (SSet.yonedaEquiv.symm e.edge) := by
    rw [prismFamily, hh, uncurry_natural_left, ← Category.assoc, ← Category.assoc]
    rfl
  rw [hr] at h
  rw [← SSet.yonedaEquiv_comp, ← Equiv.apply_symm_apply SSet.yonedaEquiv e.edge,
    ← SSet.yonedaEquiv_comp, comp_evalAt, ← h]
  refine congrArg SSet.yonedaEquiv ?_
  simp [ψ]

/-- The components at the last vertex of a vertical edge are the identity. -/
theorem componentsDiagram_last (d : (derivations k : SSet.{u + 1}) _⦋0⦌) :
    (derivations.componentsDiagram d).app (op ⦋1⦌)
        (ComposableArrows.mk₁ (derivations.arrow
          (monotone_vertexMap (le_refl (2 : Fin 3)) (zero_le_one : (0 : Fin 2) ≤ 1)))) =
      ComposableArrows.mk₁ (𝟙 ((zeroModule k).op ⋙
        animatedModules.components ((derivations.toPair k).app _ d))) := by
  let z := (nerve (ULift.{u + 1} DerivationShape) : SSet.{u + 1}).δ 0
    (ComposableArrows.mk₁ (derivations.arrow (x := .overBase true) (y := .target)
      (Or.inr (by decide))))
  have hv : (derivations.componentsDiagram d).app (op ⦋0⦌) z =
      ComposableArrows.mk₀ ((zeroModule k).op ⋙
        animatedModules.components ((derivations.toPair k).app _ d)) :=
    (NatTrans.naturality_apply (derivations.componentsDiagram d)
      (SimplexCategory.δ (0 : Fin 2)).op _).trans
        ((congrArg _ (derivations.arrow_target d)).trans (ComposableArrows.ext₀ rfl))
  have hz : (nerve (ULift.{u + 1} DerivationShape) : SSet.{u + 1}).map
      (SimplexCategory.σ (0 : Fin 1)).op z = ComposableArrows.mk₁ (derivations.arrow
        (monotone_vertexMap (le_refl (2 : Fin 3)) (zero_le_one : (0 : Fin 2) ≤ 1))) :=
    shape_ext fun j => by fin_cases j <;> rfl
  have h := NatTrans.naturality_apply (derivations.componentsDiagram d)
    (SimplexCategory.σ (0 : Fin 1)).op z
  rw [hz, hv] at h
  exact h.trans (nerve.σ₀_mk₀_eq _)

/-- The components of the universal arrow at a vertex, in the diagram of the derivation. -/
theorem triangleComponents_of_prismFamily {d : (derivationsOf f) _⦋0⦌}
    {Y : (animatedModules k) _⦋0⦌}
    (e : SSet.Edge (SSet.diagramVertex (topTriangle f)) ((squareZeroTriangle k).app _ Y))
    {r : (Δ[0] : SSet.{u + 1}) ⟶ trianglesUnder f}
    (hh : underObjects.homotopy r = snd _ _ ≫ SSet.yonedaEquiv.symm e.edge)
    (hr : prismFamily r =
      collapse ▷ Δ[0] ≫ fst _ _ ≫ SSet.homOfVertex ((derivationData.diagram k).app _ d.1.1))
    (i : Fin 3) :
    (triangleComponents (PolynomialAlgebraCat k)ᵒᵖ i).app _ e.edge =
      (derivations.componentsDiagram d.1).app (op ⦋1⦌)
        (ComposableArrows.mk₁ (derivations.arrow
          (monotone_vertexMap (le_refl i) (zero_le_one : (0 : Fin 2) ≤ 1)))) := by
  rw [← componentsDiagram_column, derivations.componentsDiagram, triangleComponents,
    NatTrans.comp_app_apply, NatTrans.comp_app_apply, evalAt_of_prismFamily e hh hr i]
  rfl

/-- **The arrow of a derivation.**  The vertex of a derivation among the objects under the
triangle of its map is that of an edge to the square-zero triangle of its pair, and at each
vertex of the triangle this edge is the vertical edge of the diagram of the derivation. -/
theorem exists_derivationArrow
    {R : (InfinityCat.fibre (derivations.toMap k) f : SSet.{u + 1}) ⟶ trianglesUnder f}
    (hR : ∀ {T : SSet.{u + 1}}
      (g : T ⟶ (InfinityCat.fibre (derivations.toMap k) f : SSet.{u + 1})),
      pairOf (g ≫ R) = fibrePair g ∧ prismFamily (g ≫ R) = collapse ▷ T ≫ fibreDiagram g)
    (d : (derivationsOf f) _⦋0⦌) :
    ∃ e : SSet.Edge (SSet.diagramVertex (topTriangle f))
        ((squareZeroTriangle k).app _ (derivationsOf.pair d)),
      underObjects.ofEdge e = R.app _ d ∧
        (∀ i, (SSet.evalAt (algebraPresheaves k) (SSet.stdSimplex.obj₀Equiv.symm i)).app _ e.edge =
          (SSet.homOfVertex ((derivationData.diagram k).app _ d.1.1)).app _ (SSet.yonedaEquiv
            (lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) (𝟙 _) ≫ collapse.{u + 1}))) ∧
        ∀ i, (triangleComponents (PolynomialAlgebraCat k)ᵒᵖ i).app _ e.edge =
          (derivations.componentsDiagram d.1).app (op ⦋1⦌)
            (ComposableArrows.mk₁ (derivations.arrow
              (monotone_vertexMap (le_refl i) (zero_le_one : (0 : Fin 2) ≤ 1)))) := by
  let g : (Δ[0] : SSet.{u + 1}) ⟶ (InfinityCat.fibre (derivations.toMap k) f : SSet.{u + 1}) :=
    SSet.yonedaEquiv.symm d
  have hg : R.app _ d = SSet.yonedaEquiv (g ≫ R) := by
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  obtain ⟨X, e, he⟩ := underObjects.exists_ofEdge_eq (SSet.yonedaEquiv (g ≫ R))
  obtain rfl : X = derivationsOf.pair d := by
    rw [← underObjects.base_ofEdge e, he, ← SSet.yonedaEquiv_comp]
    change SSet.yonedaEquiv (pairOf (g ≫ R)) = _
    rw [(hR g).1, fibrePair, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    rfl
  have hh : underObjects.homotopy (g ≫ R) = snd _ _ ≫ SSet.yonedaEquiv.symm e.edge := by
    rw [show g ≫ R = SSet.yonedaEquiv.symm (underObjects.ofEdge e) by
      rw [he, Equiv.symm_apply_apply], underObjects.ofEdge, Equiv.symm_apply_apply,
      underObjects.homotopy_mk]
  have hdiag : fibreDiagram g =
      fst _ _ ≫ SSet.homOfVertex ((derivationData.diagram k).app _ d.1.1) := by
    rw [fibreDiagram, SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_zero, uncurry_const]
    rfl
  have hr := (hR g).2
  rw [hdiag] at hr
  exact ⟨e, he.trans hg.symm, evalAt_of_prismFamily e hh hr,
    triangleComponents_of_prismFamily e hh hr⟩

/-- **The universal arrow of a cotangent complex.** -/
theorem exists_universalArrow
    {x : (trianglesUnder f) _⦋0⦌} (hx : IsStronglyInitial x)
    {d : (derivationsOf f) _⦋0⦌} (hd : IsCotangentComplex f d) :
    ∃ e : SSet.Edge (SSet.diagramVertex (topTriangle f))
        ((squareZeroTriangle k).app _ (derivationsOf.pair d)),
      IsUniversalArrow (squareZeroTriangle k) e ∧
        (triangleComponents (PolynomialAlgebraCat k)ᵒᵖ 0).app _ e.edge =
          ComposableArrows.mk₁ (derivations.componentsBase d.1) ∧
        (triangleComponents (PolynomialAlgebraCat k)ᵒᵖ 1).app _ e.edge =
          ComposableArrows.mk₁ (derivations.componentsValue d.1) ∧
        (triangleComponents (PolynomialAlgebraCat k)ᵒᵖ 2).app _ e.edge =
          ComposableArrows.mk₁ (𝟙 ((zeroModule k).op ⋙
            animatedModules.components (derivationsOf.pair d))) := by
  obtain ⟨R, -, hR⟩ := exists_toTrianglesUnder f
  obtain ⟨e, he, -, key⟩ := exists_derivationArrow hR d
  have hi := isStronglyInitial_toTrianglesUnder hx hR hd
  exact ⟨e, underObjects.isUniversalArrow_of_isStronglyInitial (he ▸ hi),
    (key 0).trans (derivations.arrow_base d.1 false),
    (key 1).trans (derivations.arrow_value d.1), (key 2).trans (componentsDiagram_last d.1)⟩

/-- Natural transformations between equal triangles, with the components kept. -/
theorem exists_hom_of_eq {B : Type*} [Category B] {s s' t t' : ComposableArrows B 2}
    (hs : s = s') (ht : t = t') (α : s' ⟶ t') :
    ∃ α' : s ⟶ t, ∀ i, ComposableArrows.mk₁ (α'.app i) = ComposableArrows.mk₁ (α.app i) := by
  subst hs ht
  exact ⟨α, fun _ => rfl⟩

variable {d : (derivationsOf f) _⦋0⦌} (B : Type u) [CommRing B] [Algebra k B] (N : Type u)
  [AddCommGroup N] [Module B N]

/-- The composite of an edge with the triangle of an edge of pairs. -/
theorem exists_composite {X Y : (animatedModules k) _⦋0⦌}
    {c : ((ihom (Δ[2] : SSet.{u + 1})).obj (algebraPresheaves k)) _⦋0⦌}
    (e : SSet.Edge c ((squareZeroTriangle k).app _ X)) (g : SSet.Edge X Y) :
    ∃ h, Nonempty (SSet.Edge.CompStruct e (g.map (squareZeroTriangle k)) h) := by
  obtain ⟨h, hh⟩ := TwoCells.exists_homMk_eq
    (E := (ihom (Δ[2] : SSet.{u + 1})).obj (algebraPresheaves k))
    (HomotopyCategory.homMk e.toTruncated ≫
      HomotopyCategory.homMk (g.map (squareZeroTriangle k)).toTruncated)
  exact ⟨h, (TwoCells.nonempty_compStruct_iff _ _ _).2 hh.symm⟩

/-- Arrows into the triangle of an ordinary pair with the same components are homotopic. -/
theorem homMk_eq_of_triangleComponents
    {c Z : ((ihom (Δ[2] : SSet.{u + 1})).obj (algebraPresheaves k)) _⦋0⦌}
    {s : ComposableArrows ((PolynomialAlgebraCat k)ᵒᵖ ⥤ Type u) 2}
    (hs : Z = triangleDiscrete (PolynomialAlgebraCat k)ᵒᵖ s) {h h' : SSet.Edge c Z}
    (H : ∀ i : Fin 3, (triangleComponents (PolynomialAlgebraCat k)ᵒᵖ i).app _ h.edge =
      (triangleComponents (PolynomialAlgebraCat k)ᵒᵖ i).app _ h'.edge) :
    HomotopyCategory.homMk h.toTruncated = HomotopyCategory.homMk h'.toTruncated := by
  subst hs
  exact hom_ext_triangle_components (U := c) fun i => indexFunctor_map_eq _ (H i)

/-- A map of triangles of components into those of the triangle of an ordinary pair comes from
an arrow. -/
theorem exists_edge_of_triangleComponents
    {c Z : ((ihom (Δ[2] : SSet.{u + 1})).obj (algebraPresheaves k)) _⦋0⦌}
    {s : ComposableArrows ((PolynomialAlgebraCat k)ᵒᵖ ⥤ Type u) 2}
    (hs : Z = triangleDiscrete (PolynomialAlgebraCat k)ᵒᵖ s)
    {C W : ComposableArrows ((PolynomialAlgebraCat k)ᵒᵖ ⥤ Type u) 2}
    (hc : componentsTriangle c = C) (hW : componentsTriangle Z = W) (α : C ⟶ W) :
    ∃ h : SSet.Edge c Z, ∀ i : Fin 3,
      (triangleComponents (PolynomialAlgebraCat k)ᵒᵖ i).app _ h.edge =
        ComposableArrows.mk₁ (α.app i) := by
  subst hs
  obtain ⟨α', hα⟩ := exists_hom_of_eq hc hW α
  obtain ⟨a, ha⟩ := exists_edge_triangle_components c s α'
  exact ⟨a, fun i => (ha i).trans (hα i)⟩

/-- The components of a composite with an arrow with the components of a derivation. -/
theorem components_composite {c : ((ihom (Δ[2] : SSet.{u + 1})).obj (algebraPresheaves k)) _⦋0⦌}
    {X Y : (animatedModules k) _⦋0⦌} {A₀ : (PolynomialAlgebraCat k)ᵒᵖ ⥤ Type u}
    {β : A₀ ⟶ (zeroModule k).op ⋙ animatedModules.components X}
    {v : (zeroModule k).op ⋙ animatedModules.components X ⟶
      (differentials k).op ⋙ animatedModules.components X}
    {e : SSet.Edge c ((squareZeroTriangle k).app _ X)}
    (e₀ : (triangleComponents (PolynomialAlgebraCat k)ᵒᵖ 0).app _ e.edge =
      ComposableArrows.mk₁ β)
    (e₁ : (triangleComponents (PolynomialAlgebraCat k)ᵒᵖ 1).app _ e.edge =
      ComposableArrows.mk₁ v)
    (e₂ : (triangleComponents (PolynomialAlgebraCat k)ᵒᵖ 2).app _ e.edge =
      ComposableArrows.mk₁ (𝟙 ((zeroModule k).op ⋙ animatedModules.components X)))
    {g : SSet.Edge X Y} {h : SSet.Edge c ((squareZeroTriangle k).app _ Y)}
    (σ : SSet.Edge.CompStruct e (g.map (squareZeroTriangle k)) h)
    {γ : animatedModules.components X ⟶ animatedModules.components Y}
    (hγ : (pairComponents k).app (op ⦋1⦌) g.edge = ComposableArrows.mk₁ γ) :
    (triangleComponents (PolynomialAlgebraCat k)ᵒᵖ 0).app _ h.edge =
        ComposableArrows.mk₁ (β ≫ Functor.whiskerLeft (zeroModule k).op γ) ∧
      (triangleComponents (PolynomialAlgebraCat k)ᵒᵖ 1).app _ h.edge =
        ComposableArrows.mk₁ (v ≫ Functor.whiskerLeft (differentials k).op γ) ∧
      (triangleComponents (PolynomialAlgebraCat k)ᵒᵖ 2).app _ h.edge =
        ComposableArrows.mk₁ (Functor.whiskerLeft (zeroModule k).op γ) := by
  refine ⟨comp_eq_mk₁_of_compStruct _ σ e₀ (triangleComponents_squareZeroTriangle 0 hγ),
    comp_eq_mk₁_of_compStruct _ σ e₁ (triangleComponents_squareZeroTriangle 1 hγ),
    (comp_eq_mk₁_of_compStruct _ σ e₂ (triangleComponents_squareZeroTriangle 2 hγ)).trans ?_⟩
  exact congrArg ComposableArrows.mk₁ (Category.id_comp _)

variable (d)

/-- **The universal property on components.**  A map of components out of the pair of a
cotangent complex into an ordinary pair is the same as its restriction to the algebras and its
composite with the value of the derivation. -/
theorem existsUnique_componentsMap {x : (trianglesUnder f) _⦋0⦌} (hx : IsStronglyInitial x)
    (hd : IsCotangentComplex f d)
    (φ₂ : (zeroModule k).op ⋙ animatedModules.components (derivationsOf.pair d) ⟶
      (zeroModule k).op ⋙ animatedModules.components (animatedModules.ofModule (k := k) B N))
    (φ₁ : (zeroModule k).op ⋙ animatedModules.components (derivationsOf.pair d) ⟶
      (differentials k).op ⋙ animatedModules.components (animatedModules.ofModule (k := k) B N))
    (h₀ : derivations.componentsBase d.1 ≫ φ₁ = derivations.componentsBase d.1 ≫ φ₂ ≫
      zeroSectionMap (animatedModules.components (animatedModules.ofModule (k := k) B N)))
    (h₁ : φ₁ ≫ squareZeroProjectionMap (animatedModules.components
      (animatedModules.ofModule (k := k) B N)) = φ₂) :
    ∃! γ : animatedModules.components (derivationsOf.pair d) ⟶
        animatedModules.components (animatedModules.ofModule (k := k) B N),
      Functor.whiskerLeft (zeroModule k).op γ = φ₂ ∧
        derivations.componentsValue d.1 ≫ Functor.whiskerLeft (differentials k).op γ = φ₁ := by
  obtain ⟨e, he, e₀, e₁, e₂⟩ := exists_universalArrow hx hd
  obtain ⟨s, hs⟩ := exists_squareZeroTriangle_ofModule (k := k) B N
  -- existence
  obtain ⟨h, hα⟩ := exists_edge_of_triangleComponents hs (componentsTriangle_topTriangle d)
    (componentsTriangle_squareZeroTriangle _)
    (ComposableArrows.homMk₂ (f := ComposableArrows.mk₂ (derivations.componentsBase d.1) (𝟙 _))
      (g := squareZeroMaps _) (derivations.componentsBase d.1 ≫ φ₂) φ₁ φ₂
      (h₀.trans (Category.assoc _ _ _).symm) ((Category.id_comp _).trans h₁.symm))
  obtain ⟨g, ⟨σ⟩⟩ := he.exists_compStruct h
  obtain ⟨γ, hγ⟩ := exists_pairComponents_eq g
  obtain ⟨-, c₁, c₂⟩ := components_composite e₀ e₁ e₂ σ hγ
  refine ⟨γ, ⟨mk₁_injective (c₂.symm.trans (hα 2)), mk₁_injective (c₁.symm.trans (hα 1))⟩,
    fun γ' ⟨h₂', h₁'⟩ => ?_⟩
  -- uniqueness
  obtain ⟨g', hγ'⟩ := exists_edge_pairComponents B N γ'
  obtain ⟨h', ⟨σ'⟩⟩ := exists_composite e g'
  obtain ⟨k₀, k₁, k₂⟩ := components_composite e₀ e₁ e₂ σ' hγ'
  rw [h₂'] at k₀ k₂
  replace k₁ := k₁.trans (congrArg ComposableArrows.mk₁ h₁')
  have hh : HomotopyCategory.homMk h'.toTruncated = HomotopyCategory.homMk h.toTruncated := by
    refine homMk_eq_of_triangleComponents hs fun i => ?_
    fin_cases i
    exacts [k₀.trans (hα 0).symm, k₁.trans (hα 1).symm, k₂.trans (hα 2).symm]
  have hg : HomotopyCategory.homMk g'.toTruncated = HomotopyCategory.homMk g.toTruncated := by
    refine he.homotopic (f := h) ((TwoCells.nonempty_compStruct_iff _ _ _).2 ?_) ⟨σ⟩
    exact (HomotopyCategory.homMk_comp_homMk σ'.toTruncated).trans hh
  exact mk₁_injective (hγ'.symm.trans ((app_edge_eq_of_homMk_eq _ hg).trans hγ))

end DerivedGeometry.Cotangent
