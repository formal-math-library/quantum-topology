import Canon.AlgebraicGeometry.Perverse.SingularSupport.Betti.Compact
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.CategoryTheory.Triangulated.TStructure.Heart

universe w v u

open ComplementaryLemmas CategoryTheory Limits Opposite

noncomputable section

namespace AlgebraicGeometry

/-- `Shv^B_Λ(X)`, the compact Betti sheaves with singular support in a conical Lagrangian `Λ`: the
compact objects of the category `SHV^B_Λ(X)`, so that `SHV^B_Λ(X) ≃ Ind(Shv^B_Λ(X))`.
See more: ben-zvi-sakellaridis-venkatesh-relative, §B.4.3, unnumbered.
Catalogue: rt-def-compact-betti-sheaves-shv-b. -/
def BettiSheafTheory.compactWithSingSupp (e : Type) [Field e] {X : Over (Spec (.of ℂ))}
    [HasDerivedCategory.{w} (TopCat.Sheaf (ModuleCat.{0} e)
      (TopCat.of (Scheme.ComplexPoints (R := ℂ) X.left X.hom)))]
    (Λ : {Λ : Set (CotangentVector X) // MicrolocalSheafTheory.IsConicalLagrangian Λ}) :
    ObjectProperty (Scheme.AllSheaves.{w} e X.left X.hom) :=
  fun F => ∃ h : withSingSupp e Λ F,
    IsHomCoproductCompact (C := (withSingSupp e Λ).FullSubcategory) ⟨F, h⟩

namespace MicrolocalSheafTheory

variable {k : Type u} [Field k]

section Lagrangian

variable {Y : Over (Spec (.of k))}

/-- `N ⊆ T*Y` is half-dimensional/Lagrangian along the chart `i : U → Y`, `j : U → Y'`: the preimage
of `N|_U` along `dj* : U ×_{Y'} T*Y' → T*U`, viewed in `T*Y'`, is conical Lagrangian. The source
takes `i` an open embedding, `j` a closed embedding and `Y'` smooth; these hypotheses are not
imposed here (`IsLagrangian` imposes them).
See more: agkrrv-restricted-variation, §E.6.3, unnumbered.
Catalogue: rt-def-lagrangian-subset-cotangent-stack. -/
def IsLagrangianAlong {U Y' : Over (Spec (.of k))} (i : U ⟶ Y) (j : U ⟶ Y')
    (N : Set (CotangentVector Y)) : Prop :=
  IsConicalLagrangian
    (CotangentVectorAlong.vector (f := j) '' (CotangentVectorAlong.pullback ⁻¹' codiffImage i N))

/-- `N ⊆ T*Y` is half-dimensional/Lagrangian (`Y` possibly singular): every point has a Zariski open
neighbourhood `i : U → Y` with a closed embedding `j : U → Y'` into a smooth `Y'` along which `N` is
Lagrangian (`IsLagrangianAlong`).
See more: agkrrv-restricted-variation, §E.6.3, unnumbered.
Catalogue: rt-def-lagrangian-subset-cotangent-stack. -/
def IsLagrangian (N : Set (CotangentVector Y)) : Prop :=
  ∀ y : Y.left, ∃ (U Y' : Over (Spec (.of k))) (i : U ⟶ Y) (j : U ⟶ Y'),
    IsOpenImmersion i.left ∧ y ∈ Set.range i.left ∧ IsClosedImmersion j.left ∧ Smooth Y'.hom ∧
      IsLagrangianAlong i j N

end Lagrangian

/-- `Y_f ⊆ T*M × T*N` for `f : M ⟶ N`: the pairs `((m, α), (n, β))` with `n = f(m)`, `α = 0` and
`f*β = 0`, i.e. `Λ ∩ pr⁻¹(zero section of T*M)` for `Λ` the conormal of the graph of `f`.
See more: ginzburg-perverse-loop-group, §6.5, unnumbered, preceding Lemma 6.5.3 (p. 73, prose).
Catalogue: rt-con-subvariety-y-f-t-m-t-n-attached-morphism-f. -/
def criticalCorrespondence {M N : Over (Spec (.of k))} (f : M ⟶ N) :
    Set (CotangentVector M × CotangentVector N) :=
  (fun v : CotangentVectorAlong f => (v.pullback, v.vector)) ''
    (CotangentVectorAlong.pullback ⁻¹' CotangentVector.zeroSection M)

variable (P : MicrolocalSheafTheory.{w, v, u} k)

/-- The co-aisle `Shv(X)^{≥ n}` of the perverse t-structure on `Shv(X)`: the objects receiving
no nonzero map from a compact (constructible) object perverse-`≤ n - 1`.
See more: agkrrv-restricted-variation, §1.1.5, unnumbered.
Catalogue: rt-con-perverse-t-structure. -/
def perverseGE (X : Over (Spec (.of k))) (n : ℤ) : ObjectProperty (P.Shv X) := fun F =>
  ∀ ⦃G : P.Shv X⦄, IsHomCoproductCompact G → (P.tStructure X).le (n - 1) G → ∀ g : G ⟶ F, g = 0

/-- The aisle `Shv(X)^{≤ n}` of the perverse t-structure on `Shv(X)` (generated under colimits by
the constructible objects perverse-`≤ n`): the left orthogonal of `Shv(X)^{≥ n + 1}`.
See more: agkrrv-restricted-variation, §1.1.5, unnumbered.
Catalogue: rt-con-perverse-t-structure. -/
def perverseLE (X : Over (Spec (.of k))) (n : ℤ) : ObjectProperty (P.Shv X) := fun F =>
  ∀ ⦃G : P.Shv X⦄, P.perverseGE X (n + 1) G → ∀ g : F ⟶ G, g = 0

namespace SheavesOnStack

variable {P} [SheafFamily P] {𝒳 : ArtinStack (Spec (.of k))}

/-- `Perv_N(Y) = Shv_N(Y) ∩ Perv(Y)` for `Y = [U/R]` and `N ⊆ T*Y` conical Zariski-closed: the
constructible objects `F` of `Shv_N(Y)` with `f^!F[-d]` perverse (in the heart of the perverse
t-structure of `Shv(S)`) for every smooth affine chart `f : S → U` of pure relative dimension `d`
over `Y`.
See more: agkrrv-restricted-variation, §F.6.4.
Catalogue: rt-def-perverse-sheaves-singular-support-n-stack. -/
def perverseWithSingSupp (N : ArtinStack.ConicalSubset 𝒳) : ObjectProperty (P.SheavesOnStack 𝒳) :=
  withSingSupp N ⊓ constructible ⊓ fun F => ∀ (S : Over (Spec (.of k))) [IsAffine S.left]
    (f : S ⟶ ArtinStack.atlas 𝒳) (d : ℕ), Smooth f.left →
      SmoothOfRelativeDimension d (pullback.snd f.left 𝒳.tgt ≫ 𝒳.src) →
        (P.perverseLE S 0 ⊓ P.perverseGE S 0) (((upperShriek f).obj F)⟦-(d : ℤ)⟧)

end SheavesOnStack

end MicrolocalSheafTheory

/-- The quasi-compact open substacks of `Y = [U/R]`: the opens `V ⊆ U` that are `R`-invariant
(`src⁻¹V = tgt⁻¹V`) and quasi-compact modulo `R` (a quasi-compact open `W ⊆ V` meets the
`R`-orbit of every point of `V`).
See more: agkrrv-restricted-variation, §F.8.2–F.8.3.
Catalogue: rt-def-renormalized-accessible-singular-support-categories-non-quas. -/
def ArtinStack.QuasiCompactOpen {S : Scheme.{u}} (𝒳 : ArtinStack S) : Type u :=
  {V : 𝒳.obj.Opens // 𝒳.src ⁻¹' (V : Set 𝒳.obj) = 𝒳.tgt ⁻¹' (V : Set 𝒳.obj) ∧
    ∃ W : 𝒳.obj.Opens, W ≤ V ∧ IsCompact (W : Set 𝒳.obj) ∧
      ∀ x ∈ V, ∃ r : 𝒳.arr, 𝒳.src r ∈ W ∧ 𝒳.tgt r = x}

namespace MicrolocalSheafTheory.SheavesOnStack

variable {k : Type u} [Field k] {P : MicrolocalSheafTheory.{w, v, u} k} [SheafFamily P]
  {𝒳 : ArtinStack (Spec (.of k))}

variable (𝒳) in
/-- Presentations of the quasi-compact open substacks `Y_V` of `Y = [U/R]`: the atlas of `Y_V` is an
open immersion onto `V` and its groupoid is `R` restricted to `V` (an open immersion onto
`src⁻¹V ⊆ R`), so that `Y_V = [V/R|_V]`. The conical Zariski-closed subsets `N ⊆ T*Y` are restricted
to `N_V ⊆ T*Y_V` by pullback to the atlas.
See more: agkrrv-restricted-variation, §F.8.2–F.8.3.
Catalogue: rt-def-renormalized-accessible-singular-support-categories-non-quas. -/
structure QuasiCompactRestriction where
  /-- A presentation of the open substack `Y_V`. -/
  stack : 𝒳.QuasiCompactOpen → ArtinStack (Spec (.of k))
  /-- The inclusion `Y_V → Y`. -/
  incl (V : 𝒳.QuasiCompactOpen) : (stack V).Hom 𝒳
  /-- The atlas of `Y_V` is an open immersion into `U`. -/
  isOpenImmersion (V : 𝒳.QuasiCompactOpen) : IsOpenImmersion (incl V).obj
  /-- The atlas of `Y_V` is `V`. -/
  range_incl (V : 𝒳.QuasiCompactOpen) : Set.range (incl V).obj = (V.1 : Set 𝒳.obj)
  /-- The arrows of `Y_V` are an open immersion into `R`. -/
  isOpenImmersion_inclArr (V : 𝒳.QuasiCompactOpen) : IsOpenImmersion (incl V).arr
  /-- The arrows of `Y_V` are the arrows of `R` with source in `V` (`src⁻¹V = tgt⁻¹V`). -/
  range_inclArr (V : 𝒳.QuasiCompactOpen) :
    Set.range (incl V).arr = 𝒳.src ⁻¹' (V.1 : Set 𝒳.obj)
  /-- `Y_V` is quasi-compact. -/
  isQuasiCompact (V : 𝒳.QuasiCompactOpen) : (stack V).IsQuasiCompact
  /-- The restriction `N_V` of `N`. -/
  restrictCone (V : 𝒳.QuasiCompactOpen) :
    ArtinStack.ConicalSubset 𝒳 → ArtinStack.ConicalSubset (stack V)
  /-- `N_V` is the pullback of `N` to the atlas of `Y_V`. -/
  restrictCone_coe (V : 𝒳.QuasiCompactOpen) (N) :
    (restrictCone V N).1 = codiffImage (ArtinStack.atlasMap (incl V)) N.1

namespace QuasiCompactRestriction

variable (ρ : QuasiCompactRestriction 𝒳) (N : ArtinStack.ConicalSubset 𝒳)

/-- The restriction `Shv(Y) → Shv(Y_V)` to a quasi-compact open substack.
See more: agkrrv-restricted-variation, §F.8.1.
Catalogue: rt-def-singular-support-category-non-quasi-compact-stack. -/
abbrev restrict (V : 𝒳.QuasiCompactOpen) : P.SheavesOnStack 𝒳 ⥤ P.SheavesOnStack (ρ.stack V) :=
  pullback (ρ.incl V)

/-- `Shv_N(Y) = lim_U Shv_N(U)` for `Y` not necessarily quasi-compact, embedded in
`Shv(Y) = lim_U Shv(U)`: the objects whose restriction to every quasi-compact open substack `Y_V`
lies in `Shv_{N_V}(Y_V)`. The source's hypothesis that `Y` be locally of finite type is not
imposed.
See more: agkrrv-restricted-variation, §F.8.1.
Catalogue: rt-def-singular-support-category-non-quasi-compact-stack. -/
def withSingSupp : ObjectProperty (P.SheavesOnStack 𝒳) :=
  fun F => ∀ V, SheavesOnStack.withSingSupp (ρ.restrictCone V N) ((ρ.restrict V).obj F)

/-- `Shv_N(Y)^access = lim_U Shv_N(U)^access` for `Y` not necessarily quasi-compact, embedded in
`Shv_N(Y)` (F.16): the objects of `Shv_N(Y)` whose restriction to every quasi-compact open substack
`Y_V` lies in `Shv_{N_V}(Y_V)^access`.
See more: agkrrv-restricted-variation, §F.8.2–F.8.3.
Catalogue: rt-def-renormalized-accessible-singular-support-categories-non-quas. -/
def accessible : ObjectProperty (P.SheavesOnStack 𝒳) :=
  SheavesOnStack.withSingSupp N ⊓ fun F => ∀ V, SheavesOnStack.accessible (ρ.isQuasiCompact V)
    (ρ.restrictCone V N) ((ρ.restrict V).obj F)

variable (P) in
/-- A family `𝒰` of quasi-compact open substacks exhibits `Y` as `N`-truncatable: `𝒰` is
nonempty, directed and covers `Y`, and for `V ∈ 𝒰` and `F ∈ Shv_{N_V}(Y_V)^constr` the
`!`-extension `j_!F` (an object corepresenting `Hom(F, j^*(-))`) exists in `Shv_N(Y)^constr`.
See more: agkrrv-restricted-variation, §F.8.6.
Catalogue: rt-def-n-truncatable-stack. -/
def IsNTruncatableCover (𝒰 : Set 𝒳.QuasiCompactOpen) : Prop :=
  𝒰.Nonempty ∧ DirectedOn (fun V W : 𝒳.QuasiCompactOpen => V.1 ≤ W.1) 𝒰 ∧
    (∀ x : 𝒳.obj, ∃ V ∈ 𝒰, x ∈ V.1) ∧
    ∀ V ∈ 𝒰, ∀ F : P.SheavesOnStack (ρ.stack V),
      (constructible ⊓ SheavesOnStack.withSingSupp (ρ.restrictCone V N)) F →
        ∃ G : P.SheavesOnStack 𝒳, (constructible ⊓ ρ.withSingSupp N) G ∧
          Nonempty (coyoneda.obj (op G) ≅ ρ.restrict V ⋙ coyoneda.obj (op F))

variable (P) in
/-- `Y` is `N`-truncatable: it is a filtered union of quasi-compact open substacks `U_i` whose
`!`-extensions `Shv(U_i)^constr → Shv(Y)^constr` carry `Shv_N(U_i)^constr` into `Shv_N(Y)^constr`.
See more: agkrrv-restricted-variation, §F.8.6.
Catalogue: rt-def-n-truncatable-stack. -/
def IsNTruncatable : Prop :=
  ∃ 𝒰, ρ.IsNTruncatableCover P N 𝒰

end QuasiCompactRestriction

end MicrolocalSheafTheory.SheavesOnStack

end AlgebraicGeometry

namespace CategoryTheory.Triangulated.TStructure

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- `H^access ⊆ H` for a t-structure `t` on `H`: the subcategory generated under colimits by the
compact objects of `H` that lie in its heart `H_c ∩ H^♥`, i.e. the objects lying in every iso-closed
triangulated subcategory closed under coproducts containing the compact objects of the heart.
See more: agkrrv-restricted-variation, §1.7.5, unnumbered.
Catalogue: rt-def-accessible-subcategory-h-access. -/
def accessible (t : TStructure C) : ObjectProperty C :=
  sInf {Q | (t.heart ⊓ fun X => IsHomCoproductCompact X) ≤ Q ∧ Q.IsClosedUnderIsomorphisms ∧
    Q.IsTriangulated ∧ ∀ J : Type v, Q.IsClosedUnderColimitsOfShape (Discrete J)}

end CategoryTheory.Triangulated.TStructure
