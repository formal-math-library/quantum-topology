import Canon.DerivedGeometry.DG.AlgebraOf
import Canon.Lemmas.DerivedGeometry.ClosedSupport.Points
import Canon.Lemmas.DerivedGeometry.HomotopyGroups.ToAnimatedHomology

/-!
# Equations of the loci of de Rham points

At a dg point of `X_dR` over an algebra `R`, finitely many cycles of degree zero of `R` cut out a
closed subset of the underlying scheme and its open complement: a point under it lies in the
closed locus exactly when their images are nilpotent in `H₀`, and in the open locus exactly when
their images generate the unit ideal of `H₀`.

## Main results

* `DerivedGeometry.ClosedSupport.edgeAlgebraMap`: the map of dg algebras of an edge.
* `DerivedGeometry.ClosedSupport.exists_locus_equations`: the equations.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory Limits SSet
  AlgebraicGeometry InfinityCat

noncomputable section

namespace DerivedGeometry.ClosedSupport

variable {k : Type u} [CommRing k]

open Prestack

/-! ### Maps of algebras of edges -/

/-- The map of dg algebras of an edge of `DGAlgebra k`. -/
def edgeAlgebraMap {R S : (DGAlgebra k) _⦋0⦌} (g : Edge R S) :
    (algebraOf R).1 ⟶ (algebraOf S).1 :=
  eqToHom (congrArg (fun v => (algebraOf v).1) g.src_eq.symm) ≫
    simplexMap g.edge (show (0 : Fin 2) ≤ 1 by decide) ≫
      eqToHom (congrArg (fun v => (algebraOf v).1) g.tgt_eq)

/-- The algebra of components of a vertex. -/
abbrev vertexPiZero (R : (DGAlgebra k) _⦋0⦌) : CommAlgCat.{u} k :=
  nerveEquiv ((animatedAlgebras.piZero k).app _ ((toAnimated k).app _ R))

/-- The map of algebras of components of an edge. -/
def edgePiZeroMap {R S : (DGAlgebra k) _⦋0⦌} (g : Edge R S) :
    vertexPiZero R ⟶ vertexPiZero S :=
  nerve.homEquiv ((g.map (toAnimated k)).map (animatedAlgebras.piZero k))

/-- The component of a cycle of degree zero of the algebra of a vertex. -/
abbrev vertexClass (R : (DGAlgebra k) _⦋0⦌) :
    CommDGAlgCat.zeroCycles (algebraOf R).1 →ₐ[k] vertexPiZero R :=
  piZeroClass R 0

/-- The morphism of an edge of a nerve, through the arrow that is the edge. -/
theorem homEquiv_eq_of_edge_eq {C : Type (u + 1)} [Category.{u} C]
    {a b : (nerve C : SSet.{u + 1}) _⦋0⦌} (e : Edge a b) (F : ComposableArrows C 1)
    (hF : e.edge = F) :
    ∃ (p : nerveEquiv a = F.obj 0) (q : F.obj 1 = nerveEquiv b),
      nerve.homEquiv e =
        eqToHom p ≫ F.map (homOfLE (show (0 : Fin 2) ≤ 1 by decide)) ≫ eqToHom q := by
  subst hF
  exact ⟨_, _, rfl⟩

/-- An identification of equal algebras keeps elements. -/
theorem eqToHom_apply_heq {A B : CommAlgCat.{u} k} (h : A = B) (x : A) :
    (eqToHom h).hom x ≍ x := by
  subst h
  rfl

/-- A map of algebras between copies of two algebras carries elements as the map does. -/
theorem transport_apply {A B C D : CommAlgCat.{u} k} (p : A = B) (M : B ⟶ C) (q : C = D)
    {x : A} {y : B} (hx : x ≍ y) {z : C} (hM : M.hom y = z) {w : D} (hw : w ≍ z) :
    (eqToHom p ≫ M ≫ eqToHom q).hom x = w := by
  subst p q
  obtain rfl := eq_of_heq hx
  obtain rfl := eq_of_heq hw
  simpa using hM

/-- The morphism of the image of an edge in a nerve of algebras carries elements as the arrow
does. -/
theorem homEquiv_map_map_apply {K L : SSet.{u + 1}} (f : K ⟶ L)
    (P : L ⟶ (nerve (CommAlgCat.{u} k) : SSet.{u + 1})) {R S : K _⦋0⦌} (g : Edge R S)
    {x : (nerveEquiv (P.app _ (f.app _ R)) : CommAlgCat.{u} k)}
    {y : ((P.app (op ⦋1⦌) (f.app (op ⦋1⦌) g.edge) : ComposableArrows (CommAlgCat.{u} k) 1).obj 0)}
    (hx : x ≍ y)
    {z : ((P.app (op ⦋1⦌) (f.app (op ⦋1⦌) g.edge) : ComposableArrows (CommAlgCat.{u} k) 1).obj 1)}
    (hM : ((P.app (op ⦋1⦌) (f.app (op ⦋1⦌) g.edge) : ComposableArrows (CommAlgCat.{u} k) 1).map
      (homOfLE (show (0 : Fin 2) ≤ 1 by decide))).hom y = z)
    {w : (nerveEquiv (P.app _ (f.app _ S)) : CommAlgCat.{u} k)} (hw : w ≍ z) :
    (nerve.homEquiv ((g.map f).map P)).hom x = w := by
  obtain ⟨p, q, hpq⟩ := homEquiv_eq_of_edge_eq ((g.map f).map P)
    (P.app (op ⦋1⦌) (f.app (op ⦋1⦌) g.edge)) rfl
  rw [hpq]
  exact transport_apply p _ q hx hM hw

/-- Components of equal cycles are equal. -/
theorem heq_component {R R' : CommDGAlgCat.{u} k} (h : R = R') {A A' : Type u}
    (x : CommDGAlgCat.zeroCycles R) (x' : CommDGAlgCat.zeroCycles R') (hx : x ≍ x')
    (c : A) (c' : A')
    (hc : c ≍ π₀.mk (componentPoint (a := ⟨1⟩)
      (MvPolynomial.aeval fun _ => x : MvPolynomial (Fin 1) k →ₐ[k] _)))
    (hc' : c' ≍ π₀.mk (componentPoint (a := ⟨1⟩)
      (MvPolynomial.aeval fun _ => x' : MvPolynomial (Fin 1) k →ₐ[k] _))) :
    c ≍ c' := by
  subst h
  obtain rfl := eq_of_heq hx
  exact hc.trans hc'.symm

/-- The algebra of a vertex of a simplex. -/
theorem simplexAlgebra_const {m : SimplexCategoryᵒᵖ} (σ : (DGAlgebra k).obj m)
    (i : Fin (m.unop.len + 1)) :
    algebraOf ((DGAlgebra k).map (SimplexCategory.const ⦋0⦌ m.unop i).op σ) = simplexAlgebra σ i :=
  rfl

/-- The component of a cycle at a vertex of a simplex is that at the vertex. -/
theorem vertexClass_heq {m : SimplexCategoryᵒᵖ} (σ : (DGAlgebra k).obj m)
    (i : Fin (m.unop.len + 1))
    (x : CommDGAlgCat.zeroCycles
      (algebraOf ((DGAlgebra k).map (SimplexCategory.const ⦋0⦌ m.unop i).op σ)).1)
    (a : CommDGAlgCat.zeroCycles (simplexAlgebra σ i).1) (h : x ≍ a) :
    vertexClass ((DGAlgebra k).map (SimplexCategory.const ⦋0⦌ m.unop i).op σ) x ≍
      piZeroClass σ i a := by
  refine heq_component (congrArg Subtype.val (simplexAlgebra_const σ i)) x a h _ _
    (heq_of_eq ?_) (heq_of_eq (piZeroClass_apply σ i a))
  exact piZeroClass_apply _ _ x

/-- The map of components of an edge, on the components of cycles along its simplex. -/
theorem edgePiZeroMap_piZeroClass (σ : (DGAlgebra k).obj (op ⦋1⦌))
    {R S : (DGAlgebra k) _⦋0⦌} (g : SSet.Edge R S) (hg : g.edge = σ)
    {x : vertexPiZero R}
    {w : vertexPiZero S} (a : CommDGAlgCat.zeroCycles (simplexAlgebra σ (0 : Fin 2)).1)
    (hx : x ≍ piZeroClass σ (0 : Fin 2) a)
    (hw : w ≍ piZeroClass σ (1 : Fin 2)
      (CommDGAlgCat.zeroCyclesMap (simplexMap σ (show (0 : Fin 2) ≤ 1 by decide)) a)) :
    (edgePiZeroMap g).hom x = w := by
  subst hg
  exact homEquiv_map_map_apply (toAnimated k) (animatedAlgebras.piZero k) g hx
    (piZeroChain_map_piZeroClass g.edge (show (0 : Fin 2) ≤ 1 by decide) a) hw

/-- The maps of components of edges are induced by their maps of algebras. -/
theorem edgePiZeroMap_vertexClass {R S : (DGAlgebra k) _⦋0⦌} (g : Edge R S)
    (a : CommDGAlgCat.zeroCycles (algebraOf R).1) :
    (edgePiZeroMap g).hom (vertexClass R a) =
      vertexClass S (CommDGAlgCat.zeroCyclesMap (edgeAlgebraMap g) a) := by
  obtain ⟨σ, h₁, h₂⟩ := g
  have e₁ : (DGAlgebra k).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op σ = R := by
    rw [← h₁]
    exact congrArg (fun θ => (DGAlgebra k).map θ σ) (congrArg Quiver.Hom.op
      (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun j => by
        fin_cases j; rfl))))
  have e₂ : (DGAlgebra k).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op σ = S := by
    rw [← h₂]
    exact congrArg (fun θ => (DGAlgebra k).map θ σ) (congrArg Quiver.Hom.op
      (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun j => by
        fin_cases j; rfl))))
  subst e₁ e₂
  let τ : (DGAlgebra k).obj (op ⦋1⦌) := σ
  exact edgePiZeroMap_piZeroClass τ ⟨σ, h₁, h₂⟩ rfl (a := a)
    (vertexClass_heq τ (0 : Fin 2) a a HEq.rfl)
    (vertexClass_heq τ (1 : Fin 2) _ _ HEq.rfl)

/-- Equal maps to a nerve give the same morphisms along edges. -/
theorem homEquiv_map_congr {K : SSet.{u + 1}} {C : Type (u + 1)} [Category.{u} C]
    {m m' : K ⟶ (nerve C : SSet.{u + 1})} (h : m = m') {a b : K _⦋0⦌} (g : Edge a b) :
    nerve.homEquiv (g.map m) = eqToHom (by rw [h]) ≫ nerve.homEquiv (g.map m') ≫
      eqToHom (by rw [h]) := by
  subst h
  simp

/-- The morphism of the image of an edge under a nerve of a functor. -/
theorem homEquiv_map_nerveMap {C D : Type (u + 1)} [Category.{u} C] [Category.{u} D] (F : C ⥤ D)
    {a b : (nerve C : SSet.{u + 1}) _⦋0⦌} (g : Edge a b) :
    nerve.homEquiv (g.map (nerveMap F)) = F.map (nerve.homEquiv g) := by
  obtain ⟨p, q, h⟩ := homEquiv_eq_of_edge_eq (g.map (nerveMap F))
    ((g.edge : ComposableArrows C 1) ⋙ F) rfl
  obtain ⟨p', q', h'⟩ := homEquiv_eq_of_edge_eq g (g.edge : ComposableArrows C 1) rfl
  rw [h, h', Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map]
  rfl

/-- Two factorisations of a map to a nerve give the same morphisms along an edge. -/
theorem map_homEquiv_congr {K L M : SSet.{u + 1}} {C C' D : Type (u + 1)} [Category.{u} C]
    [Category.{u} C'] [Category.{u} D] (m : K ⟶ (nerve C : SSet.{u + 1})) (F : C ⥤ D)
    (a : K ⟶ L) (f : L ⟶ M) (P : M ⟶ (nerve C' : SSet.{u + 1})) (R : C' ⥤ D)
    (h : m ≫ nerveMap F = a ≫ f ≫ P ≫ nerveMap R) {x y : K _⦋0⦌} (g : Edge x y)
    (p : F.obj (nerveEquiv (m.app _ x)) = R.obj (nerveEquiv (P.app _ (f.app _ (a.app _ x)))))
    (q : F.obj (nerveEquiv (m.app _ y)) = R.obj (nerveEquiv (P.app _ (f.app _ (a.app _ y))))) :
    F.map (nerve.homEquiv (g.map m)) =
      eqToHom p ≫ R.map (nerve.homEquiv (((g.map a).map f).map P)) ≫ eqToHom q.symm := by
  rw [← homEquiv_map_nerveMap, ← homEquiv_map_nerveMap]
  exact homEquiv_map_congr h g

/-- Quotient maps to reduced algebras are natural through identifications of algebras. -/
theorem toReduction_eqToHom_apply {A B : CommAlgCat.{u} k} (e : A ⟶ B) {A' B' : CommAlgCat.{u} k}
    (p : A' = (CommAlgCat.nilradicalReduction k).obj A)
    (q : B' = (CommAlgCat.nilradicalReduction k).obj B) {φ : A' ⟶ B'}
    (hφ : φ = eqToHom p ≫ (CommAlgCat.nilradicalReduction k).map e ≫ eqToHom q.symm) (x : A) :
    φ.hom (((CommAlgCat.toReduction k).app A ≫ eqToHom p.symm).hom x) =
      ((CommAlgCat.toReduction k).app B ≫ eqToHom q.symm).hom (e.hom x) := by
  subst p q hφ
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  exact (congrArg (fun t : A ⟶ _ => t.hom x) ((CommAlgCat.toReduction k).naturality e)).symm

/-- The map to the reduced quotient of an algebra, after a surjection, is surjective. -/
private theorem surjective_toReduction_comp {H : Type u} [Semiring H] [Algebra k H]
    {A B : CommAlgCat.{u} k} (p : (CommAlgCat.nilradicalReduction k).obj A = B) {φ : H →ₐ[k] A}
    (hφ : Function.Surjective φ) :
    Function.Surjective (((CommAlgCat.toReduction k).app A ≫ eqToHom p).hom.comp φ) := by
  subst p
  exact Ideal.Quotient.mk_surjective.comp hφ

/-- The map to the reduced quotient of an algebra, after an injection, reflects nilpotents. -/
private theorem isNilpotent_of_toReduction_comp {H : Type u} [Semiring H] [Algebra k H]
    {A B : CommAlgCat.{u} k} (p : (CommAlgCat.nilradicalReduction k).obj A = B) {φ : H →ₐ[k] A}
    (hφ : Function.Injective φ) {c : H}
    (h : IsNilpotent (((CommAlgCat.toReduction k).app A ≫ eqToHom p).hom.comp φ c)) :
    IsNilpotent c := by
  subst p
  obtain ⟨n, hn⟩ := h
  have h₁ : Ideal.Quotient.mk (nilradical A) (φ c ^ n) = 0 := (map_pow _ _ n).trans hn
  obtain ⟨m, hm⟩ := mem_nilradical.1 (Ideal.Quotient.eq_zero_iff_mem.1 h₁)
  exact ⟨n * m, hφ (by rw [map_pow, pow_mul, hm, map_zero])⟩

/-! ### Reduced classes at the points -/

variable {X : Prestack k} {X₀ : Over (Spec (CommRingCat.of k))}
  {eX : (classicalPoints X.obj).left ⟶ schemePointsNerve X₀}
  (hX : IsUnderlyingScheme X.obj X₀ eX)

/-- The point of the scheme under a dg point of `X_dR`. -/
abbrev schemeElement (eX : (classicalPoints X.obj).left ⟶ schemePointsNerve X₀)
    (b : (dgPoints (deRham X) : SSet.{u + 1}) _⦋0⦌) :
    ((Scheme.schemePoints (CommRingCat.of k)).obj X₀).Elements :=
  nerveEquiv ((dgClassicalPoint X ≫ eX).app _ b)

include hX in
/-- The algebras of points of the scheme are the reduced quotients of the components. -/
theorem schemeElement_algebra_map :
    (dgClassicalPoint X ≫ eX) ≫ schemePointsProjection X₀ =
      dgPoints.algebra (deRham X) ≫ dgReducedPiZero k := by
  rw [Category.assoc, hX.1]
  exact (isPullback_dgClassicalPoint X).w

include hX in
/-- The algebra of a point of the scheme is the reduced quotient of the components. -/
theorem schemeElement_fst (b : (dgPoints (deRham X) : SSet.{u + 1}) _⦋0⦌) :
    (schemeElement eX b).1 = (CommAlgCat.nilradicalReduction k).obj
      (vertexPiZero ((dgPoints.algebra (deRham X)).app _ b)) :=
  congrArg (fun m : (dgPoints (deRham X) : SSet.{u + 1}) ⟶ nerve (CommAlgCat.{u} k) =>
    nerveEquiv (m.app _ b)) (schemeElement_algebra_map hX)

/-- The value at the point of the scheme of a cycle of degree zero. -/
def pointClass (b : (dgPoints (deRham X) : SSet.{u + 1}) _⦋0⦌) :
    CommDGAlgCat.zeroCycles (algebraOf ((dgPoints.algebra (deRham X)).app _ b)).1 →ₐ[k]
      (schemeElement eX b).1 :=
  ((CommAlgCat.toReduction k).app _ ≫ eqToHom (schemeElement_fst hX b).symm).hom.comp
    (vertexClass _)

/-- Every function at a point is the value of a cycle of degree zero. -/
theorem surjective_pointClass (b : (dgPoints (deRham X) : SSet.{u + 1}) _⦋0⦌) :
    Function.Surjective (pointClass hX b) :=
  surjective_toReduction_comp _ (surjective_piZeroClass _ 0)

/-- The values at the points are natural along edges. -/
theorem pointClass_naturality {b y : (dgPoints (deRham X) : SSet.{u + 1}) _⦋0⦌} (g : Edge b y)
    (a : CommDGAlgCat.zeroCycles (algebraOf ((dgPoints.algebra (deRham X)).app _ b)).1) :
    (nerve.homEquiv (g.map (dgClassicalPoint X ≫ eX))).val.hom (pointClass hX b a) =
      pointClass hX y (CommDGAlgCat.zeroCyclesMap
        (edgeAlgebraMap (g.map (dgPoints.algebra (deRham X)))) a) := by
  have h := map_homEquiv_congr (dgClassicalPoint X ≫ eX) (CategoryOfElements.π _)
    (dgPoints.algebra (deRham X)) (toAnimated k) (animatedAlgebras.piZero k)
    (CommAlgCat.nilradicalReduction k) (schemeElement_algebra_map hX) g
    (schemeElement_fst hX b) (schemeElement_fst hX y)
  let e := edgePiZeroMap (g.map (dgPoints.algebra (deRham X)))
  have h' : (CategoryOfElements.π _).map (nerve.homEquiv (g.map (dgClassicalPoint X ≫ eX))) =
      eqToHom (schemeElement_fst hX b) ≫ (CommAlgCat.nilradicalReduction k).map e ≫
        eqToHom (schemeElement_fst hX y).symm := h
  have hx : ∀ (v : (dgPoints (deRham X) : SSet.{u + 1}) _⦋0⦌)
      (c : CommDGAlgCat.zeroCycles (algebraOf ((dgPoints.algebra (deRham X)).app _ v)).1),
      pointClass hX v c =
        ((CommAlgCat.toReduction k).app _ ≫ eqToHom (schemeElement_fst hX v).symm).hom
          (vertexClass _ c) := fun v c => rfl
  have h2 := toReduction_eqToHom_apply e (schemeElement_fst hX b) (schemeElement_fst hX y) h'
    (vertexClass _ a)
  rw [hx, hx]
  refine h2.trans ?_
  rw [edgePiZeroMap_vertexClass]

/-! ### The equations -/

variable [Algebra ℚ k]

/-- The value at the point of a class in `H₀`. -/
def homologyPointClass (b : (dgPoints (deRham X) : SSet.{u + 1}) _⦋0⦌) :
    (algebraOf ((dgPoints.algebra (deRham X)).app _ b)).1.zeroHomology →ₐ[k]
      (schemeElement eX b).1 :=
  ((CommAlgCat.toReduction k).app _ ≫ eqToHom (schemeElement_fst hX b).symm).hom.comp
    (zeroHomologyEquiv ((dgPoints.algebra (deRham X)).app _ b) 0).toAlgHom

/-- The value of a class is that of its cycle. -/
theorem homologyPointClass_toZeroHomology (b : (dgPoints (deRham X) : SSet.{u + 1}) _⦋0⦌)
    (a : CommDGAlgCat.zeroCycles (algebraOf ((dgPoints.algebra (deRham X)).app _ b)).1) :
    homologyPointClass hX b (CommDGAlgCat.toZeroHomology _ a) = pointClass hX b a :=
  rfl

/-- Only nilpotent classes have nilpotent values. -/
theorem isNilpotent_homologyPointClass_iff (b : (dgPoints (deRham X) : SSet.{u + 1}) _⦋0⦌)
    (c : (algebraOf ((dgPoints.algebra (deRham X)).app _ b)).1.zeroHomology) :
    IsNilpotent (homologyPointClass hX b c) ↔ IsNilpotent c :=
  ⟨isNilpotent_of_toReduction_comp _ (zeroHomologyEquiv _ 0).injective,
    fun h => h.map (homologyPointClass hX b)⟩

/-- A class in `H₀` is nilpotent exactly when its value at the point is. -/
theorem isNilpotent_toZeroHomology_iff (b : (dgPoints (deRham X) : SSet.{u + 1}) _⦋0⦌)
    (a : CommDGAlgCat.zeroCycles (algebraOf ((dgPoints.algebra (deRham X)).app _ b)).1) :
    IsNilpotent (CommDGAlgCat.toZeroHomology _ a) ↔ IsNilpotent (pointClass hX b a) :=
  (isNilpotent_homologyPointClass_iff hX b _).symm

/-- A map that reflects nilpotents reflects generation of the unit ideal. -/
theorem span_eq_top_of_span_image_eq_top {A B : Type u} [CommRing A] [CommRing B] (φ : A →+* B)
    (hs : Function.Surjective φ) (hn : ∀ x, IsNilpotent (φ x) → IsNilpotent x) {S : Set A}
    (h : Ideal.span (φ '' S) = ⊤) : Ideal.span S = ⊤ := by
  rw [← Ideal.map_span, Ideal.eq_top_iff_one, Ideal.mem_map_iff_of_surjective φ hs] at h
  obtain ⟨x, hx, hx1⟩ := h
  refine Ideal.eq_top_of_isUnit_mem _ hx ?_
  have h0 : IsNilpotent (1 - x) := hn _ (by rw [map_sub, map_one, hx1, sub_self]; exact .zero)
  simpa using h0.isUnit_one_sub

omit [Algebra ℚ k] in
/-- Under a surjection that reflects nilpotents, elements generate the unit ideal exactly when their
images do. -/
private theorem span_image_eq_top_iff {T A B : Type u} [CommRing A] [CommRing B] [Algebra k A]
    [Algebra k B] (φ : A →ₐ[k] B) (hs : Function.Surjective φ)
    (hn : ∀ x, IsNilpotent (φ x) → IsNilpotent x) (q : T → A) (t : Set T) :
    Ideal.span (q '' t) = ⊤ ↔ Ideal.span ((fun x => φ (q x)) '' t) = ⊤ := by
  rw [← Set.image_image φ q t]
  refine ⟨fun h => ?_, span_eq_top_of_span_image_eq_top φ.toRingHom hs hn⟩
  exact (Ideal.map_span φ _).symm.trans (by rw [h, Ideal.map_top])

/-- Classes generate the unit ideal of `H₀` exactly when their values at the point do. -/
theorem span_toZeroHomology_eq_top_iff (b : (dgPoints (deRham X) : SSet.{u + 1}) _⦋0⦌)
    (t : Set (CommDGAlgCat.zeroCycles (algebraOf ((dgPoints.algebra (deRham X)).app _ b)).1)) :
    Ideal.span (CommDGAlgCat.toZeroHomology _ '' t) = ⊤ ↔
      Ideal.span (pointClass hX b '' t) = ⊤ :=
  span_image_eq_top_iff (homologyPointClass hX b)
    (surjective_toReduction_comp _ (zeroHomologyEquiv _ 0).surjective)
    (fun c => (isNilpotent_homologyPointClass_iff hX b c).1) _ t

include hX in
/-- **Equations of the loci.**  For a separated scheme of finite type over a Noetherian ring and
an open subset `U`, each dg point `b` of `X_dR` has finitely many cycles of degree zero such
that, for every edge out of `b`, the target lies in the complement of `U` exactly when their
images are nilpotent in `H₀`, and in `U` exactly when their images generate the unit ideal. -/
theorem exists_locus_equations [IsNoetherianRing k] [IsSeparated X₀.hom]
    [LocallyOfFiniteType X₀.hom] [QuasiCompact X₀.hom] {U : Set X₀.left} (hU : IsOpen U)
    (b : (dgPoints (deRham X) : SSet.{u + 1}) _⦋0⦌) :
    ∃ (r : ℕ)
      (f : Fin r → CommDGAlgCat.zeroCycles (algebraOf ((dgPoints.algebra (deRham X)).app _ b)).1),
      ∀ (y : (dgPoints (deRham X) : SSet.{u + 1}) _⦋0⦌) (g : Edge b y),
        (y ∈ pointLocus eX Uᶜ ↔ ∀ i, IsNilpotent (CommDGAlgCat.toZeroHomology _
          (CommDGAlgCat.zeroCyclesMap (edgeAlgebraMap (g.map (dgPoints.algebra (deRham X))))
            (f i)))) ∧
        (y ∈ pointLocus eX U ↔ Ideal.span (Set.range fun i => CommDGAlgCat.toZeroHomology _
          (CommDGAlgCat.zeroCyclesMap (edgeAlgebraMap (g.map (dgPoints.algebra (deRham X))))
            (f i))) = ⊤) := by
  classical
  obtain ⟨t, ht⟩ := exists_finset_point_locus X₀.hom hU (CommRingCat.of (schemeElement eX b).1)
    ((schemeElement eX b).2 : _ ⟶ X₀).left
  choose F hF using surjective_pointClass hX b
  refine ⟨t.card, fun i => F (t.equivFin.symm i).1, fun y g => ?_⟩
  let γ := nerve.homEquiv (g.map (dgClassicalPoint X ≫ eX))
  have hy : dgPointRange eX y = Set.range
      (Spec.map (CommRingCat.ofHom γ.val.hom.toRingHom) ≫
        ((schemeElement eX b).2 : _ ⟶ X₀).left) := by
    rw [dgPointRange, pointRange]
    exact congrArg (fun s : _ ⟶ X₀ => Set.range s.left) γ.property.symm
  have hval : ∀ i, pointClass hX y
      (CommDGAlgCat.zeroCyclesMap (edgeAlgebraMap (g.map (dgPoints.algebra (deRham X))))
        (F (t.equivFin.symm i).1)) = γ.val.hom (t.equivFin.symm i).1 := fun i => by
    rw [← pointClass_naturality hX g, hF]
  obtain ⟨h₁, h₂⟩ := ht _ (CommRingCat.ofHom γ.val.hom.toRingHom)
  constructor
  · rw [mem_pointLocus_iff, hy, h₂]
    constructor
    · intro h i
      rw [isNilpotent_toZeroHomology_iff hX y, hval]
      exact h _ (t.equivFin.symm i).2
    · intro h a ha
      have := (isNilpotent_toZeroHomology_iff hX y _).1 (h (t.equivFin ⟨a, ha⟩))
      rw [hval, Equiv.symm_apply_apply] at this
      exact this
  · rw [mem_pointLocus_iff, hy, h₁]
    have hset : pointClass hX y '' (Set.range fun i => CommDGAlgCat.zeroCyclesMap
        (edgeAlgebraMap (g.map (dgPoints.algebra (deRham X)))) (F (t.equivFin.symm i).1)) =
        γ.val.hom '' (↑t : Set _) := by
      ext c
      simp only [Set.mem_image, Set.exists_range_iff, hval]
      exact ⟨fun ⟨i, e⟩ => ⟨_, (t.equivFin.symm i).2, e⟩,
        fun ⟨a, ha, e⟩ => ⟨t.equivFin ⟨a, ha⟩, by rw [Equiv.symm_apply_apply]; exact e⟩⟩
    rw [Set.range_comp' (CommDGAlgCat.toZeroHomology _), span_toZeroHomology_eq_top_iff hX y,
      hset]
    rfl

end DerivedGeometry.ClosedSupport

end
