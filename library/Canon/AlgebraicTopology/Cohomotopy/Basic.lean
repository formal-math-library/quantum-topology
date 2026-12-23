import Canon.Topology.CWComplex.Classical.Basic
import Canon.Topology.Homotopy.Basic
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.CategoryTheory.Category.Pointed
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
import Mathlib.Topology.Piecewise

universe u v

open CategoryTheory Set Topology

/-- `Δ^r`, the boundary of the standard `(r+1)`-simplex, Milnor–Stasheff's PL model of the
`r`-sphere: the points of the standard simplex `{x : ι → 𝕜 | x ≥ 0, ∑ x = 1}` with some
barycentric coordinate zero. The usual `Δ^r` is `stdSimplexBoundary ℝ (Fin (r + 2))`; the
boundary of a `0`-simplex (`ι` a point) is empty.

Original citation: Milnor, Stasheff, Characteristic Classes, §20.
See more: Friedl, Algebraic topology I-VI, §41.1, Definition (3).
Catalogue: ht-not-r-the-boundary-of-the-standard-r-1-simplex. -/
def stdSimplexBoundary (𝕜 : Type*) (ι : Type*) [Semiring 𝕜] [PartialOrder 𝕜] [Fintype ι] :
    Set (ι → 𝕜) :=
  {x | x ∈ stdSimplex 𝕜 ι ∧ ∃ i, x i = 0}

/-- The `k`-th *cohomotopy group* `π^k(X)`: the set of (free) homotopy classes of maps
`f : X → Sᵏ`, with `Sᵏ` the unit sphere of `ℝᵏ⁺¹`. It is defined for every space `X`.
Milnor–Stasheff take `X = Mⁿ` a compact manifold (or finite complex) with `n < 2k − 1`. The based
variant `[X, Sᵏ]_*` is `ht-def-cohomotopy-set`.

Original citation: Milnor, Stasheff, Characteristic Classes, §20.
See more: Friedman, Singular intersection homology (2019 manuscript), §9.4.1 (Cohomotopy).
Catalogue: ht-def-cohomotopy-group. -/
def Cohomotopy (X : Type u) [TopologicalSpace X] (k : ℕ) : Type u :=
  Quot fun f g : C(X, Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) ↦
    ContinuousMap.Homotopic f g

namespace ContinuousMap

variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y] [T1Space Y]

/-- The *fold map* `∇ : Y ∨ Y → Y` of a based space `(Y, y₀)`, with the wedge taken as the
subspace `(Y × {y₀}) ∪ ({y₀} × Y)` of `Y × Y`: the identity on each copy of `Y`. It is continuous
because `{y₀}` is closed (`Y` is `T₁`).

Original citation: Milnor, Stasheff, Characteristic Classes, §20.
See more: Friedman, Singular intersection homology, §9.4.3.
Catalogue: ht-con-group-operation-on-cohomotopy-classes-via-the-fold-map. -/
noncomputable def foldMap (y₀ : Y) : C({p : Y × Y // p.1 = y₀ ∨ p.2 = y₀}, Y) where
  toFun p := open Classical in if p.1.1 = y₀ then p.1.2 else p.1.1
  continuous_toFun := by
    classical
    refine Continuous.if (fun p hp ↦ ?_) (continuous_snd.comp continuous_subtype_val)
      (continuous_fst.comp continuous_subtype_val)
    have hc : IsClosed {p : {p : Y × Y // p.1 = y₀ ∨ p.2 = y₀} | p.1.1 = y₀} :=
      isClosed_singleton.preimage (continuous_fst.comp continuous_subtype_val)
    have hc' : IsClosed {p : {p : Y × Y // p.1 = y₀ ∨ p.2 = y₀} | p.1.2 = y₀} :=
      isClosed_singleton.preimage (continuous_snd.comp continuous_subtype_val)
    have h1 : p.1.1 = y₀ := hc.closure_subset (frontier_subset_closure hp)
    have h2 : p.1.2 = y₀ := by
      rw [← frontier_compl] at hp
      exact closure_minimal (fun q hq ↦ q.2.resolve_left hq) hc' (frontier_subset_closure hp)
    simp only [h1, h2]

/-- `h` represents the *fold-map sum* of `f` and `g` in `[X, Y]`: some map `φ : X → Y ∨ Y` into the
wedge is homotopic in `Y × Y` to `(f, g) : x ↦ (f x, g x)`, and `h ≃ ∇ ∘ φ`.

Original citation: Milnor, Stasheff, Characteristic Classes, §20.
See more: Friedman, Singular intersection homology, §9.4.3.
Catalogue: ht-con-group-operation-on-cohomotopy-classes-via-the-fold-map. -/
def IsFoldSum (y₀ : Y) (f g h : C(X, Y)) : Prop :=
  ∃ φ : C(X, {p : Y × Y // p.1 = y₀ ∨ p.2 = y₀}),
    (ContinuousMap.comp ⟨Subtype.val, continuous_subtype_val⟩ φ).Homotopic (f.prodMk g) ∧
      ((foldMap y₀).comp φ).Homotopic h

end ContinuousMap

namespace Cohomotopy

/-- The basepoint `e₀ = (1, 0, …, 0)` of the unit sphere `Sᵏ ⊆ ℝᵏ⁺¹`.

Original citation: Milnor, Stasheff, Characteristic Classes, §20.
See more: Friedman, Singular intersection homology, §9.4.3.
Catalogue: ht-con-group-operation-on-cohomotopy-classes-via-the-fold-map. -/
noncomputable def basepoint (k : ℕ) : Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 :=
  ⟨EuclideanSpace.single 0 1, by
    simp only [mem_sphere_zero_iff_norm, PiLp.norm_single, norm_one]⟩

/-- The class `[f] ∈ π^k(X)` of a map `f : X → Sᵏ`.

Original citation: Milnor, Stasheff, Characteristic Classes, §20.
See more: Friedman, Singular intersection homology (2019 manuscript), §9.4.1 (Cohomotopy).
Catalogue: ht-def-cohomotopy-group. -/
def mk {X : Type u} [TopologicalSpace X] {k : ℕ}
    (f : C(X, Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1)) : Cohomotopy X k :=
  Quot.mk _ f

/-- The pullback `φ^* : π^k(Y) → π^k(X)`, `[f] ↦ [f ∘ φ]`, along a map `φ : X → Y`: cohomotopy is
contravariant in the space. It is well defined because precomposition with `φ` preserves
homotopy.

Original citation: Milnor, Stasheff, Characteristic Classes, §20.
See more: Friedman, Singular intersection homology (2019 manuscript), §9.4.1 (Cohomotopy).
Catalogue: ht-def-cohomotopy-group. -/
def comap {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y] {k : ℕ}
    (φ : C(X, Y)) : Cohomotopy Y k → Cohomotopy X k :=
  Quot.map (·.comp φ) fun _ _ h ↦ h.comp (ContinuousMap.Homotopic.refl φ)

/-- `c = a + b` in `π^k(X)` by the fold-map construction: `c` is the class of a fold-map sum
(at the basepoint `e₀`) of representatives of `a` and `b`.

Original citation: Milnor, Stasheff, Characteristic Classes, §20.
See more: Friedman, Singular intersection homology, §9.4.3.
Catalogue: ht-con-group-operation-on-cohomotopy-classes-via-the-fold-map. -/
def IsFoldSum {X : Type u} [TopologicalSpace X] {k : ℕ} (a b c : Cohomotopy X k) : Prop :=
  ∃ f g h, Quot.mk _ f = a ∧ Quot.mk _ g = b ∧ Quot.mk _ h = c ∧
    ContinuousMap.IsFoldSum (basepoint k) f g h

end Cohomotopy

namespace PointedTopCat

/-- The category of *based CW complexes*: based spaces admitting a CW structure with the basepoint
a `0`-cell, and all basepoint-preserving maps.

See more: May, A Concise Course in Algebraic Topology.
Catalogue: ht-def-mayer-vietoris-axiom. -/
abbrev CWCat : Type (u + 1) :=
  ObjectProperty.FullSubcategory fun X : PointedTopCat.{u} ↦
    ∃ c : CWSpace X.right, letI := c;
      ∃ i, X.pt ∈ RelCWComplex.openCell (C := (univ : Set X.right)) 0 i

namespace CWCat

/-- The square `D → A, D → B, A → X, B → X` exhibits `X` as the union of subcomplexes `A` and `B`
with intersection `D`: for some CW structure on `X`, `iA` and `iB` are embeddings onto subcomplexes
covering `X`, and `D` maps homeomorphically onto `A ∩ B`.

See more: May, A Concise Course in Algebraic Topology.
Catalogue: ht-def-mayer-vietoris-axiom. -/
structure IsMayerVietorisSquare {X A B D : CWCat.{u}} (iA : A ⟶ X) (iB : B ⟶ X) (jA : D ⟶ A)
    (jB : D ⟶ B) : Prop where
  comm : jA ≫ iA = jB ≫ iB
  isEmbedding_left : IsEmbedding iA.hom.right.hom
  isEmbedding_right : IsEmbedding iB.hom.right.hom
  isEmbedding_inter : IsEmbedding (jA ≫ iA).hom.right.hom
  subcomplex : ∃ c : CWSpace X.obj.right, letI := c;
    ∃ EA EB : RelCWComplex.Subcomplex (univ : Set X.obj.right),
      (EA : Set X.obj.right) = range iA.hom.right.hom ∧
        (EB : Set X.obj.right) = range iB.hom.right.hom
  cover : range iA.hom.right.hom ∪ range iB.hom.right.hom = univ
  inter : range (jA ≫ iA).hom.right.hom = range iA.hom.right.hom ∩ range iB.hom.right.hom

/-- The *Mayer–Vietoris axiom* for a contravariant functor `h` to pointed sets from the based CW
complexes with a property `P`: whenever `X = A ∪ B` for subcomplexes `A`, `B` containing the
basepoint, with `X`, `A`, `B` and `A ∩ B` all in `P`, elements `a ∈ h(A)` and `b ∈ h(B)` with the
same restriction to `h(A ∩ B)` are the restrictions of some `x ∈ h(X)` (existence only).
`P = ⊤` gives all based CW complexes (the exactness lemma); `P` = connected gives the domain of
Hatcher's Theorem 4E.2 (Brown representability).

See more: May, A Concise Course in Algebraic Topology.
Catalogue: ht-def-mayer-vietoris-axiom. -/
def MayerVietorisAxiom (P : ObjectProperty CWCat.{u}) (h : P.FullSubcategoryᵒᵖ ⥤ Pointed.{v}) :
    Prop :=
  ∀ ⦃X A B D : P.FullSubcategory⦄ (iA : A ⟶ X) (iB : B ⟶ X) (jA : D ⟶ A) (jB : D ⟶ B),
    IsMayerVietorisSquare iA.hom iB.hom jA.hom jB.hom → ∀ (a : h.obj (.op A)) (b : h.obj (.op B)),
      (h.map jA.op).toFun a = (h.map jB.op).toFun b →
        ∃ x : h.obj (.op X), (h.map iA.op).toFun x = a ∧ (h.map iB.op).toFun x = b

end CWCat

end PointedTopCat
