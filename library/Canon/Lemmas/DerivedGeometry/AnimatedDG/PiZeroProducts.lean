import Canon.DerivedGeometry.HomotopyAlgebra
import Canon.Lemmas.DerivedGeometry.AnimatedDG.ProductValues
import Canon.Lemmas.DerivedGeometry.HomotopyGroups.InvariantProducts

/-!
# Invariants of products of animated algebras

The map of algebras of an invariant of spaces along an edge of animated algebras is the value of
the invariant at the component of the edge at one variable.  So the algebra of a product
invariant of a finite product is the product of the algebras of the factors; in particular this
holds for the algebra of components.

## Main results

* `DerivedGeometry.animatedAlgebras.invariantAlgebra_edge_heq`: the map of algebras of an edge.
* `DerivedGeometry.animatedAlgebras.bijective_invariantAlgebra_of_isLimit_fan`: product
  invariants preserve finite products.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial
  SimplicialCategory Limits Opposite SSet InfinityCat

noncomputable section

namespace InfinityCat.MapEdge

open InfinityCat.TwoCells (funSimplex δ_funSimplex funSimplex_injective)

variable {K D : SSet.{u}}

/-- A simplex of maps is the simplex of the map out of the product that it names. -/
theorem funSimplex_uncurry_yonedaEquiv_symm {n : ℕ} (s : (sHom K D) _⦋n⦌) :
    funSimplex (uncurry (SSet.yonedaEquiv.symm (s : ((ihom K).obj D) _⦋n⦌))) = s := by
  apply Functor.functorHom_ext
  intro d f
  ext x
  exact congrArg (fun φ => (s.app d φ) x) (Category.comp_id f)

/-- The ends of a homotopy whose simplex is an edge between two maps are those maps, and its
class is that of the edge. -/
theorem exists_cls_eq_of_funSimplex_eq {f g : K ⟶ D} (e : SSet.Edge (mapVertex f) (mapVertex g))
    (h : K ⊗ Δ[1] ⟶ D) (hh : funSimplex h = e.edge) :
    ∃ h₀ h₁, cls (f := f) (g := g) h h₀ h₁ = homotopyHom e := by
  have key : ∀ (i : Fin 2) (k : K ⟶ D), (sHom K D).δ i e.edge = mapVertex k →
      (K ◁ stdSimplex.δ i) ≫ h = fst K Δ[0] ≫ k := fun i k hk =>
    funSimplex_injective ((δ_funSimplex i h).symm.trans (by rw [hh]; exact hk))
  have h₀ : ι₀ ≫ h = f := by
    have e₀ : CartesianMonoidalCategory.lift (𝟙 K)
        (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫
        (K ◁ stdSimplex.δ (1 : Fin 2)) = ι₀ := by
      refine CartesianMonoidalCategory.hom_ext _ _ (by simp) ?_
      ext ⟨⟨d⟩⟩ p i
      rfl
    rw [← e₀, Category.assoc, key 1 f e.src_eq, lift_fst_assoc, Category.id_comp]
  have h₁ : ι₁ ≫ h = g := by
    have e₁ : CartesianMonoidalCategory.lift (𝟙 K)
        (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫
        (K ◁ stdSimplex.δ (0 : Fin 2)) = ι₁ := by
      refine CartesianMonoidalCategory.hom_ext _ _ (by simp) ?_
      ext ⟨⟨d⟩⟩ p i
      rfl
    rw [← e₁, Category.assoc, key 0 g e.tgt_eq, lift_fst_assoc, Category.id_comp]
  exact ⟨h₀, h₁, congrArg (fun d => Truncated.HomotopyCategory.homMk d)
    (Truncated.Edge.ext hh : (mapEdge h h₀ h₁).toTruncated = e.toTruncated)⟩

end InfinityCat.MapEdge

namespace DerivedGeometry

/-- The map to sets of an invariant takes the edge of a map to the value at the map. -/
theorem invariantMap_app_edgeOfHom {P : Kan.{u} ⥤ Type u}
    (hP : CoherentNerve.IsConstantOnEdges P) {X Y : Kan.{u}} (f : X ⟶ Y) :
    (invariantMap hP).app (op ⦋1⦌) (SpacesProduct.edgeOfHom f).edge =
      ComposableArrows.mk₁ (P.map f) :=
  (CoherentNerve.toNerveApp_ofOrderFunctor hP 1 _).trans
    (ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm)

end DerivedGeometry

namespace DerivedGeometry.animatedAlgebras

variable {k : Type u} [CommRing k]

/-- The vertex of the index that is one variable. -/
def oneVariable : (opIndex (PolynomialAlgebraCat k)) _⦋0⦌ :=
  nerveEquiv.symm ((AsSmall.up (C := (PolynomialAlgebraCat k)ᵒᵖ)).obj (op ⟨1⟩))

/-- The homotopy of functors to spaces that an edge of animated algebras is. -/
def edgeHomotopy {A B : (animatedAlgebras k) _⦋0⦌} (e : SSet.Edge A B) :
    opIndex (PolynomialAlgebraCat k) ⊗ Δ[1] ⟶ SSet.infinityCategoryOfSpaces.{u} :=
  uncurry (SSet.yonedaEquiv.symm e.edge.1)

/-- The homotopy of an edge runs between the functors of its ends and has the class of the
edge. -/
theorem exists_cls_edgeHomotopy {A B : (animatedAlgebras k) _⦋0⦌} (e : SSet.Edge A B) :
    ∃ h₀ h₁, MapEdge.cls (f := valuesMap A) (g := valuesMap B) (edgeHomotopy e) h₀ h₁ =
      valuesHom e :=
  MapEdge.exists_cls_eq_of_funSimplex_eq _ _ (MapEdge.funSimplex_uncurry_yonedaEquiv_symm _)

/-- Equal morphisms of algebras have equal maps of carriers. -/
private theorem hom_heq {R R' S S' : CommAlgCat.{u} k} (hR : R = R') (hS : S = S') {f : R ⟶ S}
    {f' : R' ⟶ S'} (h : f ≍ f') : (fun a => f.hom a) ≍ (fun a => f'.hom a) := by
  subst hR hS h
  rfl

/-- Equal morphisms of types are equal maps. -/
private theorem apply_heq {X X' Y Y' : Type u} (hX : X = X') (hY : Y = Y') {f : X ⟶ Y}
    {f' : X' ⟶ Y'} (h : f ≍ f') : (fun a => f a) ≍ (fun a => f' a) := by
  subst hX hY h
  rfl

/-- The morphism of the product of the interval and the index at one variable. -/
def variableHom : ((0 : Fin 2), (op ⟨1⟩ : (PolynomialAlgebraCat k)ᵒᵖ)) ⟶
    ((1 : Fin 2), (op ⟨1⟩ : (PolynomialAlgebraCat k)ᵒᵖ)) :=
  CategoryTheory.Prod.mkHom (homOfLE (Fin.zero_le 1)) (𝟙 _)

variable {P : Kan.{u} ⥤ Type u} (hP : IsProductInvariant P)

/-- The value of an edge at one variable is the value at its component there. -/
theorem valuesFunctor_map_variableHom {A B : (animatedAlgebras k) _⦋0⦌} (e : SSet.Edge A B)
    {X Y : Kan.{u}} (g : X ⟶ Y)
    (hg : (MapEdge.component (edgeHomotopy e) (exists_cls_edgeHomotopy e).choose
      (exists_cls_edgeHomotopy e).choose_spec.choose oneVariable).edge =
        (SpacesProduct.edgeOfHom g).edge) :
    ComposableArrows.mk₁ (P.map g) = ComposableArrows.mk₁
      ((valuesFunctor hP.constant (simplexValues e.edge)).map (variableHom (k := k))) := by
  refine Eq.trans (invariantMap_app_edgeOfHom hP.constant g).symm (Eq.trans ?_
    (FunctorNerve.edge_eq_mk₁ ((nerve.edgeMk ((AsSmall.up
      (C := Fin 2 × (PolynomialAlgebraCat k)ᵒᵖ)).map (variableHom (k := k)))).map
        (simplexValues e.edge ≫ invariantMap hP.constant))))
  refine congrArg ((invariantMap hP.constant).app (op ⦋1⦌)) (hg.symm.trans ?_)
  refine congrArg ((edgeHomotopy e).app (op ⦋1⦌)) (Prod.ext ?_ ?_)
  · exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
  · exact SSet.stdSimplex.ext _ _ fun i => by fin_cases i <;> rfl

/-- The map of algebras of an invariant along an edge is the map of values at one variable. -/
theorem modelChain_map_apply {A B : (animatedAlgebras k) _⦋0⦌} (e : SSet.Edge A B) :
    (fun a => ((valuesFunctor hP.constant (simplexValues e.edge)).map (variableHom (k := k))) a) ≍
      (fun a => ((modelChain hP e.edge ⋙ AlgebraPresheaf.toAlgebra k).map
        (homOfLE (Fin.zero_le (1 : Fin 2)))).hom a) :=
  HEq.rfl

/-- The map of algebras of an invariant along an edge of animated algebras is the value at its
component at one variable. -/
theorem invariantAlgebra_edge_heq {A B : (animatedAlgebras k) _⦋0⦌} (e : SSet.Edge A B)
    {X Y : Kan.{u}} (g : X ⟶ Y)
    (hg : (MapEdge.component (edgeHomotopy e) (exists_cls_edgeHomotopy e).choose
      (exists_cls_edgeHomotopy e).choose_spec.choose oneVariable).edge =
        (SpacesProduct.edgeOfHom g).edge) :
    P.obj X = (nerveEquiv ((invariantAlgebra hP).app _ A) : CommAlgCat.{u} k) ∧
      P.obj Y = (nerveEquiv ((invariantAlgebra hP).app _ B) : CommAlgCat.{u} k) ∧
      (fun a => P.map g a) ≍
        (fun a => (nerve.homEquiv (e.map (invariantAlgebra hP))).hom a) := by
  have hMg := valuesFunctor_map_variableHom hP e g hg
  have hC : modelChain hP e.edge ⋙ AlgebraPresheaf.toAlgebra k =
      ComposableArrows.mk₁ (nerve.homEquiv (e.map (invariantAlgebra hP))) :=
    FunctorNerve.edge_eq_mk₁ (e.map (invariantAlgebra hP))
  have p₀ := congrArg (fun z : ComposableArrows (Type u) 1 => z.obj 0) hMg
  have p₁ := congrArg (fun z : ComposableArrows (Type u) 1 => z.obj 1) hMg
  have q₀ := congrArg (fun z : ComposableArrows (CommAlgCat.{u} k) 1 => z.obj 0) hC
  have q₁ := congrArg (fun z : ComposableArrows (CommAlgCat.{u} k) 1 => z.obj 1) hC
  refine ⟨p₀.trans (congrArg (fun R : CommAlgCat.{u} k => (R : Type u)) q₀),
    p₁.trans (congrArg (fun R : CommAlgCat.{u} k => (R : Type u)) q₁), ?_⟩
  refine ((apply_heq p₀ p₁
    (congr_arg_heq (fun z : ComposableArrows (Type u) 1 => z.map' 0 1) hMg)).trans
      (modelChain_map_apply hP e)).trans ?_
  exact hom_heq q₀ q₁
    (congr_arg_heq (fun z : ComposableArrows (CommAlgCat.{u} k) 1 =>
      z.map (homOfLE (Fin.zero_le (1 : Fin 2)))) hC)

/-- Equal families of maps are bijective together. -/
private theorem bijective_pi_of_heq {X X' : Type u} {n : ℕ} {Y Y' : Fin n → Type u}
    (f : ∀ i, X → Y i) (f' : ∀ i, X' → Y' i) (hX : X = X') (hY : ∀ i, Y i = Y' i)
    (h : ∀ i, f i ≍ f' i) (hb : Function.Bijective fun a i => f i a) :
    Function.Bijective fun a i => f' i a := by
  subst hX
  obtain rfl : Y = Y' := funext hY
  obtain rfl : f = f' := funext fun i => eq_of_heq (h i)
  exact hb

/-- **Product invariants preserve finite products.** Edges of animated algebras that exhibit a
finite product in the homotopy category induce a bijection from the algebra of a product
invariant to the families of elements of its algebras at the factors. -/
theorem bijective_invariantAlgebra_of_isLimit_fan {n : ℕ} {A : (animatedAlgebras k) _⦋0⦌}
    {x : Fin n → (animatedAlgebras k) _⦋0⦌} (e : ∀ i, SSet.Edge A (x i))
    (he : Nonempty (IsLimit (Fan.mk _ fun i => homotopyHom (e i)))) :
    Function.Bijective fun (a : (nerveEquiv ((invariantAlgebra hP).app _ A) : CommAlgCat.{u} k)) i =>
      (nerve.homEquiv ((e i).map (invariantAlgebra hP))).hom a := by
  let t : (opIndex (PolynomialAlgebraCat k)) _⦋0⦌ := oneVariable
  have hα := fun i => (exists_cls_edgeHomotopy (e i)).choose_spec.choose_spec
  obtain ⟨X, hX⟩ := SpacesProduct.exists_vertexOf_eq ((valuesMap A).app _ t)
  choose Y hY using fun i => SpacesProduct.exists_vertexOf_eq ((valuesMap (x i)).app _ t)
  let c := fun i => MapEdge.component (edgeHomotopy (e i)) (exists_cls_edgeHomotopy (e i)).choose
    (exists_cls_edgeHomotopy (e i)).choose_spec.choose t
  choose g hg using fun i => SpacesProduct.exists_edgeOfHom_eq ((c i).ofEq hX.symm (hY i).symm)
  have hg' : ∀ i, (c i).edge = (SpacesProduct.edgeOfHom (g i)).edge := fun i =>
    (congrArg SSet.Edge.edge (hg i)).symm
  obtain ⟨g', hg''⟩ := SpacesProduct.exists_edgeOfHom_eq
    ((MapEdge.component (edgeHomotopy (SSet.Edge.id A))
      (exists_cls_edgeHomotopy (SSet.Edge.id A)).choose
      (exists_cls_edgeHomotopy (SSet.Edge.id A)).choose_spec.choose t).ofEq hX.symm hX.symm)
  have key := fun i => invariantAlgebra_edge_heq hP (e i) (g i) (hg' i)
  exact bijective_pi_of_heq _ _
    (invariantAlgebra_edge_heq hP (SSet.Edge.id A) g' (congrArg SSet.Edge.edge hg'').symm).1
    (fun i => (key i).2.1) (fun i => (key i).2.2)
    (hP.bijective_map_of_isLimit_fan g c hX hY hg' (nonempty_isLimit_fan_values e he _ _ _ hα t))

end DerivedGeometry.animatedAlgebras

end
