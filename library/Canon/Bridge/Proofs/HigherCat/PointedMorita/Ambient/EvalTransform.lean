import Canon.Bridge.Proofs.HigherCat.PointedMorita.Ambient.Grid
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Ambient.InvertingColimits
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Binding.SectionVertex
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.TrivialFibrationHomotopy

/-!
# Algebras of algebras of a shape, vertex by vertex

At a vertex of the shape over `y` a section of the grids of the algebras of the shape is a section
of the grids of `S` at the smash product with the tuples of edges of `y`. With good relative
tensor products a section is composite as soon as all these are, and along an inverted edge they
have colimit bar cylinders at the same time.

## Main definitions

* `Canon.SymmetricMonoidalQuasicategory.evalTransform`

## Main results

* `Canon.SymmetricMonoidalQuasicategory.isCompositeAlgebra_of_evalTransform`
* `Canon.NerveSection.isColimitCylinder_evalSpace_iff`
-/

open CategoryTheory MonoidalCategory Opposite Simplicial
open CartesianMonoidalCategory (fst snd lift)

universe u

namespace SSet

/-- Colimit cylinders are seen through isomorphisms. -/
theorem isColimitCylinder_comp_isIso_iff {K X Y : SSet.{u}} {k : K ⊗ Δ[1] ⟶ X} {z : X _⦋0⦌}
    (hk : ι₁ ≫ k = const z) (g : X ⟶ Y) [IsIso g] :
    IsColimitCylinder (k ≫ g) (g.app _ z) ↔ IsColimitCylinder k z :=
  isColimitCylinder_comp_iff_of_rlp (MorphismProperty.of_isIso _ g) (Homotopy.ofCylinder k rfl hk)

end SSet

namespace Canon

open MultiSimplex

namespace NerveSection

variable {I : Type} [SmallCategory I] {X : SSet.{0}} {p : X ⟶ nerve I} {F : I ⥤ SSet.{u}}
  {E : Set (X _⦋1⦌)}

/-- Along an inverted edge the values of a cylinder of inverting sections at the first vertex,
pushed forward, and at the second are colimit cylinders at the same time, also after any map. -/
theorem isColimitCylinder_evalSpace_iff (hF : ∀ c, SSet.Quasicategory (F.obj c)) {A : SSet.{u}}
    {k : A ⊗ Δ[1] ⟶ (invertingPart p F E : SSet.{u})} {z : (invertingPart p F E : SSet.{u}) _⦋0⦌}
    (hk₁ : SSet.ι₁ ≫ k = SSet.const z) {e : X _⦋1⦌} (he : e ∈ E) {Y : SSet.{u}}
    [SSet.Quasicategory Y] (g : F.obj (chain p e).right ⟶ Y) :
    SSet.IsColimitCylinder (k ≫ (invertingPart p F E).ι ≫
        evalSpace (X.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op e) ≫
          F.map (lastHom p (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op e) ≫ g)
        (((invertingPart p F E).ι ≫ evalSpace (X.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op e) ≫
          F.map (lastHom p (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op e) ≫ g).app _ z) ↔
      SSet.IsColimitCylinder (k ≫ (invertingPart p F E).ι ≫
        evalSpace (X.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op e) ≫
          F.map (lastHom p (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op e) ≫ g)
        (((invertingPart p F E).ι ≫ evalSpace (X.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op e) ≫
          F.map (lastHom p (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op e) ≫ g).app _ z) := by
  have := hF (chain p e).right
  let ev := evalSimplex (p := p) (F := F) e ≫ g
  let incl := (invertingPart p F E).ι
  let H := (k ≫ incl) ▷ Δ[1] ≫ ev
  have hends : ∀ i : Fin 2, lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) ≫ H =
      k ≫ incl ≫ evalSpace (X.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op e) ≫
        F.map (lastHom p (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op e) ≫ g := fun i ↦ by
    rw [← reassoc_of% evalSimplex_vertex (F := F) e i]
    exact SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ rfl
  let L : SSet.Homotopy
      (k ≫ incl ≫ evalSpace (X.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op e) ≫
        F.map (lastHom p (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op e) ≫ g)
      (k ≫ incl ≫ evalSpace (X.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op e) ≫
        F.map (lastHom p (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op e) ≫ g) :=
    SSet.Homotopy.ofCylinder H (hends 0) (hends 1)
  let w := ev.app (op ⦋1⦌) (((sectionSpace p F).σ 0 z.1, SSet.stdSimplex.objMk₁ 1) :
    (sectionSpace p F ⊗ Δ[1] : SSet.{u}) _⦋1⦌)
  let a₀ : SSet.Edge (Y.δ 1 w) (Y.δ 0 w) := SSet.Edge.mk' w
  have hδ : ∀ (i i' : Fin 2), (Δ[1] : SSet.{u}).δ i' (SSet.stdSimplex.objMk₁ 1) =
      SSet.stdSimplex.obj₀Equiv.symm i → Y.δ i' w =
        (incl ≫ evalSpace (X.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op e) ≫
          F.map (lastHom p (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op e) ≫ g).app _ z := by
    intro i i' hi
    refine ((NatTrans.naturality_apply ev (SimplexCategory.δ i').op _).symm.trans ?_).trans
      (show ev.app (op ⦋0⦌) ((z.1, SSet.stdSimplex.obj₀Equiv.symm i) :
        (sectionSpace p F ⊗ Δ[1] : SSet.{u}) _⦋0⦌) = _ from ?_)
    · refine congrArg (ev.app (op ⦋0⦌)) (Prod.ext ?_ hi)
      show (sectionSpace p F).δ i' ((sectionSpace p F).σ 0 z.1) = z.1
      fin_cases i'
      · exact (sectionSpace p F).δ_comp_σ_self_apply (i := 0) z.1
      · exact (sectionSpace p F).δ_comp_σ_succ_apply (i := 0) z.1
    · rw [← reassoc_of% evalSimplex_vertex (F := F) e i]
      exact congrArg (fun y ↦ ev.app (op ⦋0⦌) ((z.1, y) : (_ ⊗ Δ[1] : SSet.{u}) _⦋0⦌))
        ((Δ[1] : SSet.{u}).map_id_apply _ _).symm
  let a : SSet.Edge
      ((incl ≫ evalSpace (X.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op e) ≫
        F.map (lastHom p (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op e) ≫ g).app _ z)
      ((incl ≫ evalSpace (X.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op e) ≫
        F.map (lastHom p (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op e) ≫ g).app _ z) :=
    SSet.Edge.mk w
      (hδ 0 1 (SSet.stdSimplex.ext _ _ fun i ↦ by fin_cases i; rfl))
      (hδ 1 0 (SSet.stdSimplex.ext _ _ fun i ↦ by fin_cases i; rfl))
  have hinv : ∀ s : (invertingPart p F E : SSet.{u}) _⦋0⦌,
      SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (ev.app (op ⦋1⦌)
        (((sectionSpace p F).σ 0 s.1, SSet.stdSimplex.objMk₁ 1) :
          (sectionSpace p F ⊗ Δ[1] : SSet.{u}) _⦋1⦌))) := fun s ↦
    SSet.isEquivalenceEdge_mk'_app
      ((isEquivalenceEdge_evalSimplex_iff s.1 e).2 (mem_sectionPart_iff.1 s.2 _ e he)) g
  refine SSet.IsColimitCylinder.iff_of_homotopy L (fun x ↦ ?_) a
    (SSet.isEquivalenceEdge_of_edge_eq (e := SSet.Edge.mk' w) (e' := a) rfl (hinv z)) ?_
  · refine SSet.isEquivalenceEdge_of_edge_eq ?_ (hinv (k.app _ x))
    exact congrArg (fun y ↦ ev.app (op ⦋1⦌) ((y, _) : (_ ⊗ Δ[1] : SSet.{u}) _⦋1⦌))
      (NatTrans.naturality_apply (k ≫ incl) (SimplexCategory.σ 0).op x).symm
  · show SSet.ι₁ ▷ Δ[1] ≫ (k ≫ incl) ▷ Δ[1] ≫ ev = _
    rw [← comp_whiskerRight_assoc, reassoc_of% hk₁, SSet.const_comp]
    refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun ⟨x, t⟩ ↦ ?_
    obtain ⟨t, rfl⟩ := SSet.stdSimplex.objEquiv.symm.surjective t
    refine Eq.trans ?_ (NatTrans.naturality_apply ev t.op _)
    refine congrArg (ev.app m) (Prod.ext ?_ (SSet.stdSimplex.objEquiv.injective ?_))
    · exact (congrArg (fun g ↦ (sectionSpace p F).map (Quiver.Hom.op g) z.1)
        (Subsingleton.elim (m.unop.const ⦋0⦌ 0) (t ≫ SimplexCategory.σ 0))).trans
          ((sectionSpace p F).map_comp_apply _ _ z.1)
    · exact ((congrArg (t ≫ ·) (show
        SSet.stdSimplex.objEquiv.{u} (SSet.stdSimplex.objMk₁.{u} 1) = 𝟙 _ by
        ext i; fin_cases i <;> rfl)).trans (Category.comp_id t)).symm

/-- Evaluation of inverting sections is natural in the diagram. -/
theorem invertingMap_evalSpace {F' : I ⥤ SSet.{u}} (α : F ⟶ F') (v : X _⦋0⦌) {Y : SSet.{u}}
    (g : F'.obj (chain p v).right ⟶ Y) :
    invertingMap E α ≫ (invertingPart p F' E).ι ≫ evalSpace v ≫ g =
      (invertingPart p F E).ι ≫ evalSpace v ≫ α.app (chain p v).right ≫ g := by
  rw [← reassoc_of% pushSpace_evalSpace α v]
  rfl

/-- A cylinder of inverting sections is a colimit when at every vertex it is one, after every
arrow out of the vertex. -/
theorem isColimitCylinder_invertingPart_of_forall (hF : ∀ c, SSet.Quasicategory (F.obj c))
    {K : Type} [SmallCategory K]
    {k : SSet.uliftFunctor.{u, 0}.obj (nerve K) ⊗ Δ[1] ⟶ (invertingPart p F E : SSet.{u})}
    {z : (invertingPart p F E : SSet.{u}) _⦋0⦌} (hk₁ : SSet.ι₁ ≫ k = SSet.const z)
    (h : ∀ (v : X _⦋0⦌) (c : I) (h : (chain p v).right ⟶ c),
      SSet.IsColimitCylinder (k ≫ (invertingPart p F E).ι ≫ evalSpace v ≫ F.map h)
        (((invertingPart p F E).ι ≫ evalSpace v ≫ F.map h).app _ z)) :
    SSet.IsColimitCylinder k z := by
  have hd : HasPointwiseColimits ((SSet.ι₀ ≫ k) ≫ (invertingPart p F E).ι) :=
    fun v ↦ ⟨k ≫ (invertingPart p F E).ι ≫ evalSpace v,
      ((invertingPart p F E).ι ≫ evalSpace v).app _ z, by simp only [Category.assoc],
      by rw [← Category.assoc, hk₁, SSet.const_comp],
      fun c g ↦ by
        have := h v c g
        rw [Category.assoc, Category.assoc]
        exact this⟩
  refine isColimitCylinder_invertingPart hF hd hk₁ fun v c g ↦ ?_
  rw [Category.assoc]
  exact h v c g

end NerveSection

namespace SymmetricMonoidalQuasicategory

open NerveSection
open SegalGamma (gridsAt gridSplitIso gridSplitSwapIso)

variable (S : SymmetricMonoidalQuasicategory.{u}) {k r : ℕ} {j : SegalGamma} {X : SSet.{0}}
  {p : X ⟶ nerve (MultiSimplex r)ᵒᵖ}

variable (k r) in
/-- Grids of grids, with the two blocks exchanged. -/
noncomputable def gridSwapIso : SegalGamma.doubleGrids k r ≅ SegalGamma.doubleGridsSwap k r :=
  (gridSplitIso k r).symm ≪≫ gridSplitSwapIso k r

variable (j p) in
/-- The values at a vertex of the shape of the sections of grids of algebras of the shape. -/
noncomputable def evalTransform (v : X _⦋0⦌) :
    ((S.shapeAlgebras p).gridDiagram k).obj j ⟶ (S.gridDiagram k).obj
      (SegalGamma.smash.obj (j, (SegalGamma.ofSimplices r).obj (chain p v).right)) where
  app x := (invertingPart p ((gridsAt k j ⋙ S.gridDiagram r).obj x) (inertEdges p)).ι ≫
    evalSpace v ≫ S.diagram.map ((gridSwapIso k r).hom.app (j, (x, (chain p v).right)))
  naturality x x' f := by
    let y := (chain p v).right
    have h := congrArg S.diagram.map ((gridSwapIso k r).hom.naturality
      (CategoryTheory.Prod.mkHom (𝟙 j) (CategoryTheory.Prod.mkHom f (𝟙 y)) :
        (j, (x, y)) ⟶ (j, (x', y))))
    rw [S.diagram.map_comp, S.diagram.map_comp] at h
    let G := gridsAt k j ⋙ S.gridDiagram r
    have h₁ : ((S.gridDiagram r).map ((gridsAt k j).map f)).app y =
        S.diagram.map (((SegalGamma.doubleGrids k r).map (CategoryTheory.Prod.mkHom (𝟙 j)
          (CategoryTheory.Prod.mkHom f (𝟙 y)) : (j, (x, y)) ⟶ (j, (x', y))))) := rfl
    have h₂ : S.diagram.map (((SegalGamma.doubleGridsSwap k r).map (CategoryTheory.Prod.mkHom (𝟙 j)
          (CategoryTheory.Prod.mkHom f (𝟙 y)) : (j, (x, y)) ⟶ (j, (x', y))))) =
        ((S.gridDiagram k).obj (SegalGamma.smash.obj
          (j, (SegalGamma.ofSimplices r).obj y))).map f := by
      refine congrArg (fun a ↦ S.diagram.map (SegalGamma.smash.map a)) (Prod.ext ?_ rfl)
      refine Eq.trans (congrArg SegalGamma.smash.map ?_)
        (SegalGamma.smash.map_id (j, (SegalGamma.ofSimplices r).obj y))
      exact Prod.ext rfl ((SegalGamma.ofSimplices r).map_id y)
    refine (invertingMap_evalSpace (G.map f) v _).trans (Eq.trans ?_ (Eq.symm
      ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _)))))
    refine congrArg (fun a ↦ (invertingPart p (G.obj x) (inertEdges p)).ι ≫ evalSpace v ≫ a) ?_
    exact ((congrArg (· ≫ _) h₁).trans h).trans (congrArg (_ ≫ ·) h₂)

/-- Pushing the values at a vertex along an arrow out of it. -/
theorem evalTransform_app_map (v : X _⦋0⦌) {c : (MultiSimplex r)ᵒᵖ}
    (h : (chain p v).right ⟶ c) (x : (MultiSimplex k)ᵒᵖ) :
    (S.evalTransform j p v).app x ≫ ((S.gridDiagram k).map (SegalGamma.smash.map
      (CategoryTheory.Prod.mkHom (𝟙 j) ((SegalGamma.ofSimplices r).map h) :
        (j, _) ⟶ (j, _)))).app x =
      (invertingPart p ((gridsAt k j ⋙ S.gridDiagram r).obj x) (inertEdges p)).ι ≫
        evalSpace v ≫ ((gridsAt k j ⋙ S.gridDiagram r).obj x).map h ≫
          S.diagram.map ((gridSwapIso k r).hom.app (j, (x, c))) := by
  have hn := congrArg S.diagram.map ((gridSwapIso k r).hom.naturality
    (CategoryTheory.Prod.mkHom (𝟙 j) (CategoryTheory.Prod.mkHom (𝟙 x) h) :
      (j, (x, (chain p v).right)) ⟶ (j, (x, c))))
  rw [S.diagram.map_comp, S.diagram.map_comp] at hn
  refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
    (congrArg (_ ≫ ·) ?_)))
  refine Eq.trans ?_ (hn.symm.trans (congrArg (· ≫ _) ?_))
  · rfl
  · refine congrArg (fun a ↦ S.diagram.map (SegalGamma.smash.map a)) (Prod.ext ?_ rfl)
    refine Eq.trans (congrArg SegalGamma.smash.map ?_)
      (SegalGamma.smash.map_id (j, (SegalGamma.ofSimplices k).obj x))
    exact Prod.ext rfl ((SegalGamma.ofSimplices k).map_id x)

variable {a : MultiSimplex k}
  {s : NerveSection (nerveMap (Over.forget a).op) (((S.shapeAlgebras p).gridDiagram k).obj j)}

/-- With good relative tensor products, composite algebras stay composite when pushed along a map
of finite pointed sets, over the maps into any multi-simplex. -/
theorem isCompositeAlgebra_gridDiagram_map (hk : 1 ≤ k)
    (hgood : HasGoodEnRelativeTensorProducts (S.underlyingEn k)) {m m' : SegalGamma}
    {t : NerveSection (nerveMap (Over.forget a).op) ((S.gridDiagram k).obj m)}
    (halg : t.PreservesCocartesian (inert k)) (ht : IsCompositeAlgebra t) (f : m ⟶ m') :
    IsCompositeAlgebra (t.push ((S.gridDiagram k).map f)) := by
  obtain ⟨v, rfl⟩ : ∃ v, (firstIndices k).obj v = a :=
    ⟨fun i ↦ Fin.lastCases ⦋0⦌ a i, funext fun i ↦ by simp [firstIndices]⟩
  exact S.isCompositeAlgebra_push_of_good hk hgood halg ht f

/-- A section of grids of algebras of a shape is composite when it is at every vertex. -/
theorem isCompositeAlgebra_of_evalTransform (hk : 1 ≤ k)
    (hgood : HasGoodEnRelativeTensorProducts (S.underlyingEn k))
    (halg : s.PreservesCocartesian (inert k))
    (hs : ∀ v, IsCompositeAlgebra (s.push (S.evalTransform j p v))) :
    IsCompositeAlgebra s := by
  refine (isCompositeAlgebra_iff_cylinder s).2 fun φ z hz ↦ ?_
  let G := (gridsAt k j ⋙ S.gridDiagram r).obj (op (one k))
  refine NerveSection.isColimitCylinder_invertingPart_of_forall
    (F := G) (fun _ ↦ S.isQuasicategory _) hz fun v c h ↦ ?_
  let sw := S.diagram.map ((gridSwapIso k r).hom.app (j, (op (one k), c)))
  have hsw : IsIso sw := S.diagram.map_isIso _
  let R := (invertingPart p G (inertEdges p)).ι ≫ evalSpace v ≫ G.map h
  let f := SegalGamma.smash.map (CategoryTheory.Prod.mkHom (𝟙 j)
    ((SegalGamma.ofSimplices r).map h) :
      (j, (SegalGamma.ofSimplices r).obj (chain p v).right) ⟶ (j, _))
  have hc := S.isCompositeAlgebra_gridDiagram_map hk hgood (halg.push_map _) (hs v) f
  have e : barMap ((s.push (S.evalTransform j p v)).push ((S.gridDiagram k).map f)) φ =
      (barMap s φ ≫ R) ≫ sw := by
    refine (barMap_push _ _ φ).trans ((congrArg (· ≫ _) (barMap_push s _ φ)).trans ?_)
    refine (Category.assoc _ _ _).trans ((congrArg (barMap s φ ≫ ·)
      (S.evalTransform_app_map v h (op (one k)))).trans ?_)
    exact (congrArg (barMap s φ ≫ ·) ((congrArg ((invertingPart p G (inertEdges p)).ι ≫ ·)
      (Category.assoc _ _ _).symm).trans (Category.assoc _ _ _).symm)).trans
        (Category.assoc _ _ _).symm
  have hz' : SSet.ι₁ ≫ barMap s φ ≫ R = SSet.const (R.app _ z) :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ R) hz).trans (SSet.const_comp _ _))
  have hx := (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ sw) hz').trans (SSet.const_comp _ _))
  have hc' := (isCompositeAlgebra_iff_cylinder _).1 hc φ (sw.app _ (R.app _ z))
    ((congrArg (SSet.ι₁ ≫ ·) e).trans hx)
  rw [e] at hc'
  exact (@SSet.isColimitCylinder_comp_isIso_iff _ _ _ _ _ hz' sw hsw).1 hc'

end SymmetricMonoidalQuasicategory

end Canon
