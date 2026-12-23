import Canon.AlgebraicTopology.Theta.Delooping
import Canon.AlgebraicTopology.Theta.FactorizationHomology
import Canon.AlgebraicTopology.Theta.FlaggedTangle
import Canon.Topology.Stratified.VariFramed
import Mathlib.Analysis.Normed.Operator.Prod

universe u v

open CategoryTheory Limits Opposite Function

namespace Stratified

/-- A tangent functor `T : E → Vectinj` is pure of dimension `k`: every stratum has dimension
exactly `k` (for `E = Exit(X)`, `T = T_X`, a vari-framing of `X` is then a framing `ℝᵏ ≃ T_X`).
The empty stratified space is pure of every dimension.
See more: Ayala–Francis, The cobordism hypothesis, §4.2, p. 27, unnumbered.
Catalogue: qt-con-vari-framed-k-manifolds-with-pure-k-dimensional-strata-mfld. -/
def IsPureDimensional {E : Type} [EnrichedCategory SSet.{0} E]
    (T : EnrichedFunctor SSet.{0} E VectInj.Simplicial) (k : ℕ) : Prop :=
  ∀ x : E, ((stratumDimension T).obj x).val = k

/-- `Mfldᶠʳ_k ⊂ Mfd^{vfr,emb}_k`: the full subcategory of a category `M` of vari-framed stratified
manifolds (`X` with tangent functor `T X : E X → Vectinj`) on the objects pure of dimension `k`.
See more: Ayala–Francis, The cobordism hypothesis, §4.2, p. 27, unnumbered.
Catalogue: qt-con-vari-framed-k-manifolds-with-pure-k-dimensional-strata-mfld. -/
abbrev PureFramedManifolds {M : Type u} [Category.{v} M] (E : M → Type)
    [∀ X, EnrichedCategory SSet.{0} (E X)]
    (T : ∀ X, EnrichedFunctor SSet.{0} (E X) VectInj.Simplicial) (k : ℕ) : Type u :=
  ObjectProperty.FullSubcategory fun X : M => IsPureDimensional (T X) k

end Stratified

namespace VectInj

/-- The direct sum `ℝᵃ ⊕ ℝᵇ = ℝ^{a+b}`, coordinates of the first summand first.
See more: Ayala–Francis, The cobordism hypothesis, §5.3, p. 33, unnumbered.
Catalogue: qt-con-product-functor-on-solidly-framed-stratified-manifolds. -/
abbrev sum (V W : VectInj) : VectInj := ⟨V.dim + W.dim⟩

/-- The direct sum `(f, g) ↦ f ⊕ g` of linear injections, continuous on the hom-spaces of
`Vectinj`: the action on morphisms of `⊕ : Vectinj × Vectinj → Vectinj`.
See more: Ayala–Francis, The cobordism hypothesis, §5.3, p. 33, unnumbered.
Catalogue: qt-con-product-functor-on-solidly-framed-stratified-manifolds. -/
noncomputable def directSum {V V' W W' : VectInj} :
    C({f : V.space →L[ℝ] V'.space // Injective f} × {g : W.space →L[ℝ] W'.space // Injective g},
      {h : (sum V W).space →L[ℝ] (sum V' W').space // Injective h}) where
  toFun p := ⟨(EuclideanSpace.finAddEquivProd (𝕜 := ℝ)).symm.toContinuousLinearMap ∘L
      (p.1.1.prodMap p.2.1 ∘L (EuclideanSpace.finAddEquivProd (𝕜 := ℝ)).toContinuousLinearMap),
    (EuclideanSpace.finAddEquivProd (𝕜 := ℝ)).symm.injective.comp
      ((p.1.2.prodMap p.2.2).comp (EuclideanSpace.finAddEquivProd (𝕜 := ℝ)).injective)⟩
  continuous_toFun := (continuous_const.clm_comp
    (((ContinuousLinearMap.prodMapL ℝ _ _ _ _).continuous.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd))).clm_comp continuous_const)).subtype_mk _

/-- An object of `Vectinj_{/ℝᵏ}`: a vector space with a linear injection into `ℝᵏ` (at a point,
a solid `k`-framing `T_x X ↪ ℝᵏ`).
See more: Ayala–Francis, The cobordism hypothesis, §5.3, p. 33, unnumbered.
Catalogue: qt-con-product-functor-on-solidly-framed-stratified-manifolds. -/
structure OverEuclidean (k : ℕ) where
  /-- The vector space `V`. -/
  src : VectInj
  /-- The injection `V ↪ ℝᵏ`. -/
  incl : {f : src.space →L[ℝ] EuclideanSpace ℝ (Fin k) // Injective f}

/-- The product `Vectinj_{/ℝᵏ} × Vectinj_{/ℝⁿ} → Vectinj_{/ℝ^{k+n}}` on objects,
`(V ↪ ℝᵏ, W ↪ ℝⁿ) ↦ (V ⊕ W ↪ ℝ^{k+n})`: the product solid framing of `X × Y` at `(x, y)`.
See more: Ayala–Francis, The cobordism hypothesis, §5.3, p. 33, unnumbered.
Catalogue: qt-con-product-functor-on-solidly-framed-stratified-manifolds. -/
noncomputable def OverEuclidean.prod {k n : ℕ} (a : OverEuclidean k) (b : OverEuclidean n) :
    OverEuclidean (k + n) :=
  ⟨sum a.src b.src, directSum (V' := ⟨k⟩) (W' := ⟨n⟩) (a.incl, b.incl)⟩

end VectInj

namespace CategoryTheory

/-- The geometric enrichment `Tangᶠʳ_{n⊂n+k}(C) : Θ_{n,∅}ᵒᵖ → Spaces`, `T ↦ ∫_{ℝᵏ × j(T)} C`:
the composite functor of the cellular realization `j`, the product `P = ℝᵏ × −` and factorization
homology `∫(−) F` over the disks `D ⊂ Mfdˢᶠʳ_{n+k}` with coefficients `F` (the closed sheaf of
`C`), so a morphism of cells acts by the map of homotopy colimits along `Disk_{/P(j T)} →
Disk_{/P(j T')}`. All of `j`, `P`, `D` and `F` are inputs: the composite is the geometric
enrichment when they are the cellular realization, crossing with `ℝᵏ`, the disk category and the
closed sheaf of `C`, and for other inputs it is just this composite (a constant `P` gives a
constant functor).
See more: Ayala–Francis, The cobordism hypothesis, Definition 5.4, p. 33.
Catalogue: qt-def-geometric-enrichment-of-the-tangle-category-tang-fr-n-n-k-c. -/
noncomputable def Theta.geometricTangleEnrichment {n : ℕ} {N : Type*} [Category N]
    {M : Type u} [Category.{u} M] (j : (Theta.ZeroPointed n)ᵒᵖ ⥤ N) (P : N ⥤ M)
    (D : ObjectProperty M) (F : D.FullSubcategory ⥤ TopCat.{u}) :
    (Theta.ZeroPointed n)ᵒᵖ ⥤ TopCat.{u} :=
  j ⋙ P ⋙ D.factorizationHomologyFunctor F

namespace Theta

variable {n : ℕ}

/-- A univalent completion of the flagged (∞,n)-category `C` with a strict unit `C → Ĉ` (a Rezk
fibrant replacement), so that a pointing `x` of `C` gives the pointing `η x` of `Ĉ`.
See more: Ayala–Francis, The cobordism hypothesis, Definition 3.15, p. 23.
Catalogue: qt-def-pointed-n-k-category-of-framed-tangles. -/
structure UnivalentCompletion (C : ObjectProperty.FullSubcategory (IsSegalSheaf.{u} (n := n))) where
  /-- The univalent completion `Ĉ`. -/
  target : UnivalentSegalSheaf.{u} n
  /-- The unit `η : C → Ĉ`. -/
  unit : C.obj ⟶ target.obj
  /-- `η` is a univalent completion in the homotopy category: every map there from `C` to a
  univalent Segal sheaf factors uniquely through `η`. -/
  isCompletion : ∀ D : UnivalentSegalSheaf.{u} n,
    Bijective fun g : (levelwiseWeakEquivalences n).Q.obj target.obj ⟶
      (levelwiseWeakEquivalences n).Q.obj D.obj => (levelwiseWeakEquivalences n).Q.map unit ≫ g

/-- The pointed completion `(Ĉ, η x)` of a pointed flagged `(C, x)`; for `C = Tangᶠʳ_{n⊂n+k}`
(Corollary 3.12) pointed by the empty tangle, the pointed (∞,n+k)-category `\hat{Tang}ᶠʳ_{n⊂n+k}`.
See more: Ayala–Francis, The cobordism hypothesis, Definition 3.15, p. 23.
Catalogue: qt-def-pointed-n-k-category-of-framed-tangles. -/
abbrev UnivalentCompletion.pointed {C : ObjectProperty.FullSubcategory (IsSegalSheaf.{u} (n := n))} (c : UnivalentCompletion C)
    (x : objects C.obj) : PointedPresheaf.{u} n :=
  ⟨c.target.obj, c.unit.app _ x⟩

/-- The E_k-monoidal (∞,n)-category `Ω^k` of the pointed completion `(Ĉ, η x)` of any pointed
flagged `(C, x)`: the E_k-structures on `Ω^k_{η x} Ĉ` whose counit `B_k Ω^k Ĉ → Ĉ` is the
delooping counit. The tangle case, `C = Tangᶠʳ_{n⊂n+k}` pointed by the empty tangle, is
`FramedTangleCategory.ekLooping`.

See more: Ayala–Francis, The cobordism hypothesis, Definition 3.20, p. 24.
Catalogue: qt-def-ek-monoidal-category-of-framed-tangles. -/
abbrev UnivalentCompletion.EkLooping {k : ℕ} {C : ObjectProperty.FullSubcategory (IsSegalSheaf.{u} (n := n + k))}
    (c : UnivalentCompletion C) (x : objects C.obj) : Type (u + 1) :=
  {t : LoopingEkStructure k (c.pointed x).1 (c.pointed x).2 // t.IsDeloopingCounit}

variable (n) in
/-- A section (16) `ℕ → Alg_{E_•}(Cat_n)`, `k ↦ Ω^k C_k` of pointed (∞,n+k)-categories `C_k`
(for the tangle section, `C_k = \hat{Tang}ᶠʳ_{n⊂n+k}`), with E_k-structures given by delooping
counits and stabilizations `C_k → Ω C_{k+1}` inducing `Ω^k C_k → Ω^{k+1} C_{k+1}`.
See more: Ayala–Francis, The cobordism hypothesis, equation (16), §4.2, p. 27.
Catalogue: qt-con-section-of-the-ek-algebra-fibration-given-by-the-framed-tang. -/
structure LoopingSection where
  /-- The pointed (∞,n+k)-categories `C_k`. -/
  base (k : ℕ) : PointedPresheaf.{u} (n + k)
  /-- Each `C_k` is univalent. -/
  univalent (k : ℕ) : IsUnivalentSegalSheaf (base k).1
  /-- The E_k-structure on `Ω^k C_k`. -/
  ek (k : ℕ) : LoopingEkStructure k (base k).1 (base k).2
  /-- Its counit is the delooping counit. -/
  isCounit (k : ℕ) : (ek k).IsDeloopingCounit
  /-- The stabilizations `C_k → Ω C_{k+1}`. -/
  stab (k : ℕ) : base k ⟶ (loopFunctor (n + k)).obj (base (k + 1))

/-- The structure map `Ω^k C_k → Ω^{k+1} C_{k+1}` of a section.
See more: Ayala–Francis, The cobordism hypothesis, equation (16), §4.2, p. 27.
Catalogue: qt-con-section-of-the-ek-algebra-fibration-given-by-the-framed-tang. -/
def LoopingSection.map (S : LoopingSection.{u} n) (k : ℕ) :
    iteratedLooping k (S.base k).1 (S.base k).2 ⟶
      iteratedLooping (k + 1) (S.base (k + 1)).1 (S.base (k + 1)).2 :=
  iteratedLoopingMap k (S.stab k)

end Theta

end CategoryTheory

namespace CategoryTheory.FramedTangleCategory

variable {M : Type u} [Category.{v} M] (W₁ W₂ : MorphismProperty M) (R : M)

/-- The empty tangle `ℝᵏ → ∅ = ∅` in a manifold `E` (the empty one), a point of the moduli space
`Tangᶠʳ_{n⊂n+k}(E) = |N(Tangᶠʳ ×_M M_{/E})|`: the vertex of the tangle whose closed creation is
`c : ℝᵏ → E` and whose embedding is the identity of `E`, over the identity of `E`. In the source
`E = ∅` and `c` is the closed morphism `ℝᵏ → ∅`, so that this is the tangle with empty
submanifold; for free parameters it is the tangle whose submanifold is the whole of `E`. The
point of the realization is the vertex itself (the topological `0`-simplex is a point).

See more: Ayala–Francis, The cobordism hypothesis, proof of Proposition 3.22, p. 25.
Catalogue: qt-def-ek-monoidal-category-of-framed-tangles. -/
noncomputable def emptyTangle (E : M) (c : R ⟶ E) (hc : W₁ c) (hE : W₂ (𝟙 E)) :
    (classifyingFunctor W₁ W₂ R).obj E :=
  TopCat.toSSetObjEquiv _ _ ((sSetTopAdj.unit.app (nerve _)).app (op (SimplexCategory.mk 0))
    (ComposableArrows.mk₀ (CostructuredArrow.mk (Y := (⟨Arrow.mk
      (Under.homMk (𝟙 E) rfl : Under.mk c ⟶ Under.mk (c ≫ 𝟙 E)), hc, hE⟩ :
        FramedTangleCategory W₁ W₂ R)) (𝟙 E)))) (Classical.arbitrary _)

variable {n k : ℕ} {N : Type*} [Category N]

/-- The E_k-monoidal (∞,n)-category of framed tangles `Ω^k \hat{Tang}ᶠʳ_{n⊂n+k}`: `Ω^k` (with its
E_k-structures whose counit is the delooping counit) of the univalent completion `c` of the
flagged tangle category `Tangᶠʳ_{n⊂n+k}` of Corollary 3.12, pointed by the empty tangle
(`emptyTangle` in the manifold `U ⟨∅⟩` of the zero object, carried to the `0`-cell).
The category `M`, the classes of morphisms `W₁`, `W₂`, the object `R` and the functors `j`, `U` are
free inputs: this is the E_k-monoidal category of framed tangles when they are the solidly
`(n+k)`-framed manifolds, the closed and the embedding morphisms, `ℝᵏ`, the cellular realization
and the forgetful functor, and nothing here asserts that they are.
See more: Ayala–Francis, The cobordism hypothesis, Definition 3.20, p. 24.
See more: Ayala–Francis, The cobordism hypothesis, Definition 3.15, p. 23.
Catalogue: qt-def-ek-monoidal-category-of-framed-tangles. -/
abbrev ekLooping (j : (Theta.ZeroPointed (n + k))ᵒᵖ ⥤ N) (U : N ⥤ M)
    (hC : Theta.IsSegalSheaf (underlying W₁ W₂ R j U))
    (c : Theta.UnivalentCompletion ⟨underlying W₁ W₂ R j U, hC⟩)
    (cr : R ⟶ U.obj (j.obj (op WithZeroObject.zero))) (hcr : W₁ cr)
    (hid : W₂ (𝟙 (U.obj (j.obj (op WithZeroObject.zero))))) : Type (max u v + 1) :=
  c.EkLooping (basepoint W₁ W₂ R j U (emptyTangle W₁ W₂ R _ cr hcr hid))

end CategoryTheory.FramedTangleCategory
