import Canon.AlgebraicTopology.Quasicategory.Algebra.Associahedron
import Canon.AlgebraicTopology.Quasicategory.Operad.Algebra
import Canon.AlgebraicTopology.Quasicategory.Operad.Approximation
import Canon.AlgebraicTopology.Quasicategory.Operad.Tens
import Canon.AlgebraicTopology.Quasicategory.SimplicialTools

universe u

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Simplicial
  Opposite TensorProduct

namespace SemiSimplexCategory

/-- `f : [a] → [b]` is convex (inert): `f(x) = x + j`.
See more: Lurie, Higher Algebra, Proposition 4.1.5.8, statement.
Catalogue: qt-def-alg-pre-a-n-c-the-preliminary-a-n-algebra-objects-on-t-n. -/
def IsConvex {a b : SemiSimplexCategory} (f : a ⟶ b) : Prop :=
  ∃ j : ℕ, ∀ x, (homEquiv f x).val = x.val + j

end SemiSimplexCategory

namespace SSet

variable {C C' K O O' : SSet.{u}}

/-- The edge `ρⁱ : [n] → [1]` of `N(Δᵒᵖ)`, opposite to `{i, i + 1} ⊆ [n]`.
See more: Lurie, Higher Algebra, Definition 4.1.3.12.
Catalogue: qt-def-category-of-planar-operads. -/
abbrev deltaOpRho (n : ℕ) (i : Fin n) : deltaOpNerve.{u} _⦋1⦌ :=
  ULift.up (ComposableArrows.mk₁ (SimplexCategory.subinterval (n := n) i 1 (by omega)).op)

/-- `q : O → N(Δᵒᵖ)` is a *planar ∞-operad*: an inner fibration with coCartesian lifts of inert
edges, coCartesian lifts `x → xᵢ` of the `ρⁱ` forming `q`-limit cones, and such lifts for every
`c₁, …, cₙ` over `[1]`.
See more: Lurie, Higher Algebra, Definition 4.1.3.12.
Catalogue: qt-def-category-of-planar-operads. -/
def IsPlanarInfinityOperad (q : O ⟶ deltaOpNerve.{u}) : Prop :=
  innerFibrations q ∧
  (∀ (x : O _⦋0⦌) (g : deltaOpNerve.{u} _⦋1⦌), IsInertDeltaOpEdge g →
    deltaOpNerve.δ 1 g = q.app _ x →
      ∃ e : O _⦋1⦌, O.δ 1 e = x ∧ q.app _ e = g ∧ IsCocartesianEdge q e) ∧
  (∀ (n : ℕ) (x : O _⦋0⦌) (e : Fin n → O _⦋1⦌), q.app _ x = deltaOpVertex n →
    (∀ i, O.δ 1 (e i) = x ∧ q.app _ (e i) = deltaOpRho n i ∧ IsCocartesianEdge q (e i)) →
      IsDiscreteRelativeLimit q x e) ∧
  ∀ (n : ℕ) (c : Fin n → O _⦋0⦌), (∀ i, q.app _ (c i) = deltaOpVertex 1) →
    ∃ (x : O _⦋0⦌) (e : Fin n → O _⦋1⦌), q.app _ x = deltaOpVertex n ∧ ∀ i, O.δ 1 (e i) = x ∧
      O.δ 0 (e i) = c i ∧ q.app _ (e i) = deltaOpRho n i ∧ IsCocartesianEdge q (e i)

/-- A small planar ∞-operad `q : O → N(Δᵒᵖ)`, bundled: an object of `Op^pl_∞`.
This is the type of OBJECTS of `Op^pl_∞`, which Remark 4.1.3.13 identifies, by Proposition
4.1.3.10, with the small planar ∞-operads of Definition 4.1.3.2; it is not the ∞-category
`Op^pl_∞` itself (stood for by the localization `SSet.PlanarInfinityOperad.InfinityCategory`,
not claimed to be the printed nerve). The field `isPlanar` renders Definition 4.1.3.2 clause by
clause: the ∞-category `O` with functor `q` as `innerFibrations q`; (a) coCartesian lifts of the
inert morphisms of Definition 4.1.3.1; (b) the lifts over the `ρⁱ` form `q`-limit cones; (c) in
the strict form of essential surjectivity of `O_[n] → (O_[1])ⁿ`. Not claimed: that (b) with this
form of (c) gives the printed equivalence `O_[n] ≃ (O_[1])ⁿ`; that these objects are the fibrant
objects over `(N(Δᵒᵖ), M)`.
See more: Lurie, Higher Algebra, Definition 4.1.3.12.
See more: Lurie, Higher Algebra, Remark 4.1.3.13.
See more: Lurie, Higher Algebra, Proposition 4.1.3.10.
See more: Lurie, Higher Algebra, Definition 4.1.3.2.
See more: Lurie, Higher Algebra, Definition 4.1.3.1.
Catalogue: qt-def-category-of-planar-operads. -/
structure PlanarInfinityOperad where
  /-- The total simplicial set `O`. -/
  toSSet : SSet.{u}
  /-- The structure map `q : O → N(Δᵒᵖ)`. -/
  proj : toSSet ⟶ deltaOpNerve.{u}
  isPlanar : IsPlanarInfinityOperad proj

/-- Maps of planar ∞-operads: maps over `N(Δᵒᵖ)` carrying inert edges to inert edges.
An edge of `O` is inert when it is `q`-coCartesian over an inert edge of `N(Δᵒᵖ)` (Definition
4.1.3.9). This is the ordinary 1-category of planar ∞-operads and their morphisms, with strict
composition and discrete hom-sets; it is not `Op^pl_∞`, whose objects and morphisms these are
(Remark 4.1.3.13): the mapping spaces of Definition 4.1.3.12 are not carried here, and
`SSet.PlanarInfinityOperad.InfinityCategory` localizes its nerve at `IsPlanarOperadEquivalence`.
See more: Lurie, Higher Algebra, Definition 4.1.3.9.
See more: Lurie, Higher Algebra, Remark 4.1.3.13.
Catalogue: qt-def-category-of-planar-operads. -/
instance : Category PlanarInfinityOperad.{u} where
  Hom X Y := {f : X.toSSet ⟶ Y.toSSet // f ≫ Y.proj = X.proj ∧
    ∀ e, IsPlanarInertEdge X.proj e → IsPlanarInertEdge Y.proj (f.app _ e)}
  id X := ⟨𝟙 _, Category.id_comp _, fun _ h => h⟩
  comp f g := ⟨f.1 ≫ g.1, by rw [Category.assoc, g.2.1, f.2.1], fun e h => g.2.2 _ (f.2.2 e h)⟩
  id_comp f := Subtype.ext (Category.id_comp f.1)
  comp_id f := Subtype.ext (Category.comp_id f.1)
  assoc f g h := Subtype.ext (Category.assoc f.1 g.1 h.1)

/-- An edge of the nerve of planar ∞-operads is an equivalence: a categorical equivalence.
A device, not a printed definition: the class of weak equivalences at which
`SSet.PlanarInfinityOperad.InfinityCategory` localizes the nerve of the ordinary category of
planar ∞-operads. Not claimed: that these are the weak equivalences of `(POp∞)/(N(Δᵒᵖ), M)`
between its fibrant objects (HA 2.1.4.6), nor that the localization is the printed `Op^pl_∞`.
See more: Lurie, Higher Algebra, Definition 4.1.3.12 (auxiliary; the printed notion is `Op^pl_∞`).
Catalogue: qt-def-category-of-planar-operads. -/
def IsPlanarOperadEquivalence (e : (nerve PlanarInfinityOperad.{u}) _⦋1⦌) : Prop :=
  IsCategoricalEquivalence e.hom.1

/-- `Tens⊗_[k] = Tens⊗ ×_{N(Δ)ᵒᵖ} {[k]}`.
See more: Lurie, Higher Algebra, Notation 4.4.1.5.
Catalogue: qt-not-the-infinity-operad-tens-k. -/
noncomputable abbrev tensFiber (k : ℕ) : SSet.{u} := planarFiber tensTarget.{u} k

/-- The fibration `Tens⊗_[k] → Assoc⊗`.
See more: Lurie, Higher Algebra, Notation 4.4.1.5.
Catalogue: qt-not-the-infinity-operad-tens-k. -/
noncomputable def tensFiberToAss (k : ℕ) : tensFiber.{u} k ⟶ assNerve.{u} :=
  pullback.fst _ _ ≫ tensProj

/-- `(T°ₙ)ᵒᵖ ⊆ N(Δ_sᵒᵖ)`: simplices through `[m]`, `1 ≤ m ≤ n`, with no long edge `[1] → [n]`.
See more: Lurie, Higher Algebra, Proposition 4.1.5.8, proof.
Catalogue: qt-def-good-inclusion-of-simplicial-subsets-over-t-n. -/
def truncNerveCircOp (n : ℕ) : semiDeltaOpNerve.{u}.Subcomplex where
  obj _ := {σ | (∀ i, 1 ≤ (σ.down.obj i).unop.len ∧ (σ.down.obj i).unop.len ≤ n) ∧
    ∀ i j (g : i ⟶ j), ¬ SemiSimplexCategory.IsLongEdge n (σ.down.map g).unop}
  map _ _ hσ := ⟨fun _ => hσ.1 _, fun _ _ _ => hσ.2 _ _ _⟩

/-- An edge of `N(Δ_sᵒᵖ)` opposite to `[1] ≃ {i - 1, i} ⊆ [m]`.
See more: Lurie, Higher Algebra, Proposition 4.1.5.8, proof.
Catalogue: qt-def-good-inclusion-of-simplicial-subsets-over-t-n. -/
def IsSegalEdge (e : semiDeltaOpNerve.{u} _⦋1⦌) : Prop :=
  e.down.right.unop.len = 1 ∧ SemiSimplexCategory.IsConvex e.down.hom.unop

/-- `E_K ⊆ Fun_{N(Δ)ᵒᵖ}(Kᵒᵖ, C⊗)`: the maps carrying Segal edges to `q`-coCartesian edges.
See more: Lurie, Higher Algebra, Proposition 4.1.5.8, proof.
Catalogue: qt-def-good-inclusion-of-simplicial-subsets-over-t-n. -/
def segalSections (n : ℕ) (r : K.op ⟶ (truncNerveCircOp.{u} n : SSet.{u}))
    (q : C ⟶ deltaOpNerve.{u}) :
    (relativeSections (toUnit K.op) (r ≫ Subcomplex.ι _ ≫ semiDeltaOpInclusion) q).Subcomplex :=
  relativeSections.inertPreserving _ _ q (fun e => IsSegalEdge ((r ≫ Subcomplex.ι _).app _ e))
    (IsCocartesianEdge q)

/-- `L ⊆ K` is *good*: restriction `E_K → E_L` is a trivial Kan fibration.
See more: Lurie, Higher Algebra, Proposition 4.1.5.8, proof.
Catalogue: qt-def-good-inclusion-of-simplicial-subsets-over-t-n. -/
def IsGoodSubcomplex (n : ℕ) (r : K.op ⟶ (truncNerveCircOp.{u} n : SSet.{u}))
    (q : C ⟶ deltaOpNerve.{u}) (L : K.Subcomplex) : Prop :=
  ∃ f : (segalSections n r q : SSet.{u}) ⟶ (relativeSections.inertPreserving
      (opFunctor.map L.ι ≫ toUnit K.op) (opFunctor.map L.ι ≫ r ≫ Subcomplex.ι _ ≫
        semiDeltaOpInclusion) q (fun e => IsSegalEdge ((opFunctor.map L.ι ≫ r ≫
          Subcomplex.ι _).app _ e)) (IsCocartesianEdge q) : SSet.{u}),
    f ≫ Subcomplex.ι _ = Subcomplex.ι _ ≫ relativeSections.restrict (opFunctor.map L.ι) _ _ q ∧
      trivialFibrations f

/-- `Alg^pre_{A_n}(C)`: maps `(T°ₙ)ᵒᵖ → C⊗` over `N(Δ)ᵒᵖ` carrying inert edges to inert edges.
See more: Lurie, Higher Algebra, Proposition 4.1.5.8, statement.
Catalogue: qt-def-alg-pre-a-n-c-the-preliminary-a-n-algebra-objects-on-t-n. -/
def preAnAlgebras (n : ℕ) (q : C ⟶ deltaOpNerve.{u}) :
    (relativeSections (toUnit (truncNerveCircOp.{u} n : SSet.{u}))
      ((truncNerveCircOp n).ι ≫ semiDeltaOpInclusion) q).Subcomplex :=
  relativeSections.inertPreserving _ _ q
    (fun e => SemiSimplexCategory.IsConvex ((truncNerveCircOp n).ι.app _ e).down.hom.unop)
    (IsPlanarInertEdge q)

/-- The edge `Δ¹ → N(Δᵒᵖ)`, `[2] → [1]`, dual to `{0, 2} ⊆ [2]`.
See more: Lurie, Higher Algebra, §4.4.1, unnumbered, p. 557.
Catalogue: qt-def-bilinear-map-via-the-correspondence-tens-n-fin-x-delta-1. -/
noncomputable def tensCorrEdge : Δ[1] ⟶ deltaOpNerve.{u} :=
  yonedaEquiv.symm (ULift.up (ComposableArrows.mk₁ (SimplexCategory.δ (n := 1) 1).op))

/-- `Tens⊗_≻ = Tens⊗ ×_{N(Δ)ᵒᵖ} Δ¹`: a correspondence from `Tens⊗_[2]` (over `0`, the pair of
bimodules `M`, `N`) to `Tens⊗_[1]` (over `1`, the bimodule `X`).
See more: Lurie, Higher Algebra, §4.4.1, unnumbered, p. 557.
Catalogue: qt-def-bilinear-map-via-the-correspondence-tens-n-fin-x-delta-1. -/
noncomputable abbrev tensCorr : SSet.{u} := pullback tensTarget.{u} tensCorrEdge

/-- A *bilinear map* in `q : C⊗ → Assoc⊗`: a map `Tens⊗_≻ → C⊗` over `Assoc⊗` carrying inert edges
of `Tens⊗` to inert edges over `N(Fin∗)`.
See more: Lurie, Higher Algebra, §4.4.1, unnumbered, p. 557.
Catalogue: qt-def-bilinear-map-via-the-correspondence-tens-n-fin-x-delta-1. -/
def IsBilinearMap (q : C ⟶ assNerve.{u}) (F : tensCorr.{u} ⟶ C) : Prop :=
  F ≫ q = pullback.fst _ _ ≫ tensProj ∧
    ∀ e, IsInertTensEdge ((pullback.fst tensTarget.{u} tensCorrEdge).app _ e) →
      IsInertOver (q ≫ assProj) (F.app _ e)

/-- `K ⋆ g : K ⋆ B → K ⋆ B'`.
See more: Lurie, Higher Algebra, §3.1.4, unnumbered, p. 350.
Catalogue: qt-def-weak-operadic-colimit-diagram-indexed-by-k. -/
noncomputable abbrev joinRight (K : SSet.{u}) {B B' : SSet.{u}} (g : B ⟶ B') :
    join.obj (K, B) ⟶ join.obj (K, B') := join.map (X := (K, B)) (Y := (K, B')) (𝟙 K, g)

/-- `p : K▷ → C⊗_act` is a *weak operadic `q`-colimit*: `ψ : C^act_{p̄/} → C^act_{p/} ×
O^act_{qp/}` lifts against `∂Δⁿ ⊆ Δⁿ`, where `C^act_{p/} = C ×_{C⊗} (C⊗_act)_{p/}` (cones to the
underlying `C = C⊗_⟨1⟩`). So every `K ⋆ ∂Δ^{n+1} → C⊗_act` extending `p` on `K ⋆ {0}`, with the
face `Δⁿ = {1, …, n + 1}` over `⟨1⟩` (checked on vertices: an active edge `⟨1⟩ → ⟨1⟩` is the
identity, and `g` agrees with `q ∘ a` there), extends over any compatible `K ⋆ Δ^{n+1} → O⊗_act`.
See more: Lurie, Higher Algebra, §3.1.4, unnumbered, p. 350.
See more: Lurie, Higher Algebra, Definition 3.1.1.2.
Catalogue: qt-def-weak-operadic-colimit-diagram-indexed-by-k. -/
def IsWeakOperadicColimit (pO : O ⟶ finPointedNerve.{u}) (q : C ⟶ O)
    (p : rightCone K ⟶ (activeSubcategory (q ≫ pO) : SSet.{u})) : Prop :=
  ∀ (n : ℕ) (a : join.obj (K, (∂Δ[n + 1] : SSet.{u})) ⟶ (activeSubcategory (q ≫ pO) : SSet.{u}))
    (g : join.obj (K, Δ[n + 1]) ⟶ (activeSubcategory pO : SSet.{u})),
    (∀ i : Fin (n + 1), stdSimplex.isTerminalObj₀.from Δ[0] ≫ rightConePoint.app K ≫
      joinRight K (yonedaEquiv.symm (stdSimplex.obj₀Equiv.symm i) ≫ boundary.ι 0) ≫ a ≫
        Subcomplex.ι _ ≫ q ≫ pO = yonedaEquiv.symm (finStarVertex 1)) →
    joinRight K (yonedaEquiv.symm (stdSimplex.obj₀Equiv.symm 0) ≫ boundary.ι (Fin.last _)) ≫ a =
      p → joinRight K ∂Δ[n + 1].ι ≫ g ≫ Subcomplex.ι _ = a ≫ Subcomplex.ι _ ≫ q →
    ∃ F, joinRight K ∂Δ[n + 1].ι ≫ F = a ∧ F ≫ Subcomplex.ι _ ≫ q = g ≫ Subcomplex.ι _

/-- `α : K ⋄ Δ⁰ → C⊗_act` (a cocone `K × Δ¹ → C⊗_act` with apex `x`, so `K ⋄ Δ⁰ = ∅ ⋄ Δ⁰ = Δ⁰`
still has the vertex `x` when `K = ∅`) is a weak operadic `q`-colimit: it is equivalent in
`Fun(K ⋄ Δ⁰, C⊗_act)` to `π ∘ p''` with `p'' : K▷ → C⊗_act` one, the equivalence being `H` on
`K × Δ¹` and an invertible edge `h : x → p''(∞)` at the apex.
See more: Lurie, Higher Algebra, §3.1.4, unnumbered, p. 350.
Catalogue: qt-def-weak-operadic-colimit-diagram-indexed-by-k. -/
def IsWeakOperadicColimitFat (pO : O ⟶ finPointedNerve.{u}) (q : C ⟶ O)
    (α : K ⊗ Δ[1] ⟶ (activeSubcategory (q ≫ pO) : SSet.{u}))
    (x : (activeSubcategory (q ≫ pO) : SSet.{u}) _⦋0⦌) (_hα : ι₁ ≫ α = const x) : Prop :=
  ∃ (p'' : rightCone K ⟶ (activeSubcategory (q ≫ pO) : SSet.{u})) (π : K ⊗ Δ[1] ⟶ rightCone K)
    (H : (K ⊗ Δ[1]) ⊗ Δ[1] ⟶ (activeSubcategory (q ≫ pO) : SSet.{u}))
    (h : Δ[1] ⟶ (activeSubcategory (q ≫ pO) : SSet.{u})),
    ι₀ ≫ π = rightConeIncl.app K ∧ ι₁ ≫ π = stdSimplex.isTerminalObj₀.from K ≫
      rightConePoint.app K ∧ ι₀ ≫ H = α ∧ ι₁ ≫ H = π ≫ p'' ∧ ι₁ ▷ Δ[1] ≫ H = snd K Δ[1] ≫ h ∧
    (activeSubcategory (q ≫ pO) : SSet.{u}).δ 1 (yonedaEquiv h) = x ∧
    (activeSubcategory (q ≫ pO) : SSet.{u}).δ 0 (yonedaEquiv h) =
      yonedaEquiv (rightConePoint.app K ≫ p'') ∧ IsInvertibleEdge _ (yonedaEquiv h) ∧
    (∀ v, IsInvertibleEdge _ (natTransComponent H v)) ∧ IsWeakOperadicColimit pO q p''

/-- `A : C → O'⊗` is a `C`-algebra for a weak approximation `f : C → O⊗`: over `N(Fin∗)`, with
locally coCartesian lifts of the `ρⁱ` sent to inert edges.
See more: Lurie, Higher Algebra, p. 266, prose.
Catalogue: qt-def-alg-c-o-and-alg-c-loc-o-for-an-essential-weak-approximation. -/
def IsApproximationAlgebra (p : O ⟶ finPointedNerve.{u}) (f : C ⟶ O)
    (q : O' ⟶ finPointedNerve.{u}) (A : C ⟶ O') : Prop :=
  A ≫ q = f ≫ p ∧ ∀ (e : C _⦋1⦌) (n : ℕ) (i : Fin n), IsLocallyCocartesianEdge (f ≫ p) e →
    (f ≫ p).app _ e = finStarEdge (FinPointed.proj n i) → IsInertOver q (A.app _ e)

/-- `Alg_C(O')` (`P` the `C'`-algebras) or `Alg_C^loc(O')` (`P` the locally constant ones: every
edge of `C'` over `id_⟨1⟩` goes to an equivalence of `O'`, HA p. 265 (c)) for `C → C' → O⊗`: the
essential image of `{B | P B}` under `f' ^*`.
See more: Lurie, Higher Algebra, p. 266, prose.
See more: Lurie, Higher Algebra, p. 265, prose (c).
Catalogue: qt-def-alg-c-o-and-alg-c-loc-o-for-an-essential-weak-approximation. -/
noncomputable def essentialApproximationAlgebras (p : O ⟶ finPointedNerve.{u}) (f' : C ⟶ C')
    (f'' : C' ⟶ O) (_hf' : IsWeakCategoricalEquivalence f')
    (_hf'' : IsFibrantWeakApproximation p f'') (q : O' ⟶ finPointedNerve.{u}) (loc : Bool) :
    (relativeFunctorSpace (f' ≫ f'' ≫ p) q).Subcomplex :=
  fullSubcomplex _ fun v => ∃ (B : C' ⟶ O') (ε : (relativeFunctorSpace (f' ≫ f'' ≫ p) q) _⦋1⦌),
    IsApproximationAlgebra p f'' q B ∧ (loc → ∀ e, (f'' ≫ p).app _ e =
      finStarEdge (𝟙 (FinPointed.of 1)) → O'.IsInvertibleEdge (B.app _ e)) ∧
    (relativeFunctorSpace _ q).δ 1 ε = v ∧
    relativeFunctorSpace.toHom ((relativeFunctorSpace _ q).δ 0 ε) = f' ≫ B ∧ IsInvertibleEdge _ ε

end SSet

namespace Algebra

variable (k A : Type*) [CommRing k] [Ring A] [Algebra k A]

/-- `I = ker(A ⊗_k A → A)`.
See more: Lurie, Higher Algebra, §7.3.5, unnumbered, p. 1320.
Catalogue: qt-con-universal-derivation-ideal-i-and-its-universal-derivation. -/
def universalDerivationIdeal : Submodule k (A ⊗[k] A) := LinearMap.ker (LinearMap.mul' k A)

/-- The left action `a · (x ⊗ y) = ax ⊗ y` on `I`.
See more: Lurie, Higher Algebra, §7.3.5, unnumbered, p. 1320.
Catalogue: qt-con-universal-derivation-ideal-i-and-its-universal-derivation. -/
def universalDerivationIdeal.lmul (a : A) :
    universalDerivationIdeal k A →ₗ[k] universalDerivationIdeal k A :=
  (LinearMap.rTensor A (LinearMap.mulLeft k a)).restrict fun t ht => by
    have key : ∀ t, LinearMap.mul' k A (LinearMap.rTensor A (LinearMap.mulLeft k a) t) =
        a * LinearMap.mul' k A t := fun t => t.induction_on (by simp only [map_zero, mul_zero])
      (fun x y => by simp only [LinearMap.rTensor_tmul, LinearMap.mul'_apply,
        LinearMap.mulLeft_apply, mul_assoc])
      fun x y hx hy => by simp only [map_add, hx, hy, mul_add]
    simp only [universalDerivationIdeal, LinearMap.mem_ker] at ht ⊢
    all_goals rw [key, ht, mul_zero]

/-- The right action `(x ⊗ y) · b = x ⊗ yb` on `I`.
See more: Lurie, Higher Algebra, §7.3.5, unnumbered, p. 1320.
Catalogue: qt-con-universal-derivation-ideal-i-and-its-universal-derivation. -/
def universalDerivationIdeal.rmul (b : A) :
    universalDerivationIdeal k A →ₗ[k] universalDerivationIdeal k A :=
  (LinearMap.lTensor A (LinearMap.mulRight k b)).restrict fun t ht => by
    have key : ∀ t, LinearMap.mul' k A (LinearMap.lTensor A (LinearMap.mulRight k b) t) =
        LinearMap.mul' k A t * b := fun t => t.induction_on (by simp only [map_zero, zero_mul])
      (fun x y => by simp only [LinearMap.lTensor_tmul, LinearMap.mul'_apply,
        LinearMap.mulRight_apply, mul_assoc])
      fun x y hx hy => by simp only [map_add, hx, hy, add_mul]
    simp only [universalDerivationIdeal, LinearMap.mem_ker] at ht ⊢
    all_goals rw [key, ht, zero_mul]

/-- The universal derivation `d(a) = a ⊗ 1 - 1 ⊗ a : A → I`.
See more: Lurie, Higher Algebra, §7.3.5, unnumbered, p. 1320.
Catalogue: qt-con-universal-derivation-ideal-i-and-its-universal-derivation. -/
def universalDerivation : A →ₗ[k] universalDerivationIdeal k A :=
  LinearMap.codRestrict _ ((TensorProduct.mk k A A).flip 1 - TensorProduct.mk k A A 1) fun a => by
    simp only [universalDerivationIdeal, LinearMap.mem_ker, LinearMap.sub_apply,
      LinearMap.flip_apply, TensorProduct.mk_apply, map_sub, LinearMap.mul'_apply, mul_one,
      one_mul, sub_self]

end Algebra
