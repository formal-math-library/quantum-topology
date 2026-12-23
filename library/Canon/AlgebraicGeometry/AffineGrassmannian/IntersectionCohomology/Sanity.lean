import Canon.AlgebraicGeometry.AffineGrassmannian.IntersectionCohomology
import Canon.Lemmas.ComplementaryLemmas.AffineBundle
import Canon.Lemmas.ComplementaryLemmas.LocalOrientation.ComplexSpace
import Canon.Lemmas.ComplementaryLemmas.LocalOrientation.SimplexCycle
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.Algebra.Homology.SingleHomology
import Mathlib.CategoryTheory.Monoidal.FunctorCategory
import Mathlib.AlgebraicTopology.SimplicialSet.TopAdj
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

universe w u

open CategoryTheory Limits HopfAlgebra MonoidalCategory Topology

namespace AlgebraicTopology.BorelMooreExhaustion

variable {R : Type u} [CommRing R]

/-- Relative homology of a pair `(X, A)` with `A = X` vanishes. -/
lemma isZero_relHomology_of_eq_univ (X : TopCat.{u}) (A : Set X) (hA : A = Set.univ) (k : ℤ) :
    IsZero ((TopCat.relativeSingularHomologyFunctor R k).obj (TopCat.pair X A)) := by
  subst hA
  have : IsIso (TopCat.pair X Set.univ).hom :=
    ⟨TopCat.ofHom ⟨fun x => ⟨x, trivial⟩, continuous_id.subtype_mk _⟩, by ext; rfl, by ext; rfl⟩
  change IsZero ((HomologicalComplex.homologyFunctor _ _ k).obj
    (cokernel ((TopCat.normalizedSingularChainFunctor R).map (TopCat.pair X Set.univ).hom)))
  exact (HomologicalComplex.homologyFunctor _ _ k).map_isZero (isZero_cokernel_of_epi _)

/-- An element of a zero module is zero. -/
lemma eq_zero_of_isZero {X : ModuleCat.{u} R} (h : IsZero X) (x : X) : x = 0 :=
  congrArg (fun f : X ⟶ X => f.hom x) (h.eq_of_src (𝟙 _) 0)

end AlgebraicTopology.BorelMooreExhaustion

namespace CategoryTheory.ShriekSheafFormalism

variable {X : Type u} {F : ShriekSheafFormalism.{w} (Type u)} {perv : ObjectProperty (F.D X)}
  {Z U : Set X} {d : ℤ}

/-- The stalk of an intersection complex at a point `x ∈ U` is the stalk of `k_U[d]`. -/
def IntersectionComplex.stalkIso (P : F.IntersectionComplex perv Z U d) (x : X) (hx : x ∈ U) :
    (F.pull (TypeCat.ofHom fun _ : PUnit.{u + 1} => x)).obj P.obj ≅
      (F.pull (TypeCat.ofHom fun _ : PUnit.{u + 1} => (⟨x, hx⟩ : U))).obj
        ((shiftFunctor (F.D U) d).obj (𝟙_ (F.D U))) :=
  (F.pullComp (TypeCat.ofHom fun _ : PUnit.{u + 1} => (⟨x, hx⟩ : U))
      (TypeCat.ofHom (Subtype.val : U → X))).app P.obj ≪≫
    (F.pull (TypeCat.ofHom fun _ : PUnit.{u + 1} => (⟨x, hx⟩ : U))).mapIso P.restrictIso

/-- There is no intersection complex when a point of `U` lies off `Z` and `k_U[d]` has a nonzero
stalk there (`U ⊆ Z` is forced). -/
theorem IntersectionComplex.isEmpty_of_mem_of_notMem {x : X} (hx : x ∈ U) (hxZ : x ∉ Z)
    (hne : ¬ IsZero ((F.pull (TypeCat.ofHom fun _ : PUnit.{u + 1} => (⟨x, hx⟩ : U))).obj
      ((shiftFunctor (F.D U) d).obj (𝟙_ (F.D U))))) :
    IsEmpty (F.IntersectionComplex perv Z U d) :=
  ⟨fun P => hne ((P.isZero_stalk x hxZ).of_iso (P.stalkIso x hx).symm)⟩

/-- An intersection complex extending `k_U[d]` is zero when `k_U[d]` has zero stalks. -/
theorem IntersectionComplex.isZero_of_isZero_unit_stalk (P : F.IntersectionComplex perv Z U d)
    (h : ∀ x (hx : x ∈ U), IsZero ((F.pull (TypeCat.ofHom fun _ : PUnit.{u + 1} =>
      (⟨x, hx⟩ : U))).obj ((shiftFunctor (F.D U) d).obj (𝟙_ (F.D U))))) :
    IsZero (⟨P.obj, P.perv_obj⟩ : perv.FullSubcategory) :=
  P.isZero_of_mono _ (𝟙 _) fun x hx => (h x hx).of_iso (P.stalkIso x hx)

/-- The intersection complex extending from the empty open stratum is zero. -/
theorem IntersectionComplex.isZero_of_open_empty (P : F.IntersectionComplex perv Z ∅ d) :
    IsZero (⟨P.obj, P.perv_obj⟩ : perv.FullSubcategory) :=
  P.isZero_of_epi _ (𝟙 _) fun _ hx => by simp only [Set.mem_empty_iff_false] at hx

end CategoryTheory.ShriekSheafFormalism

namespace AlgebraicGeometry.AffineGrassmannian

variable {k : Type u} [CommRing k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {ι M N : Type*} [Finite ι] [AddCommGroup M] [AddCommGroup N] [Module.Finite ℤ M]
  [Module.Finite ℤ N]

/-- `(g, g t^µ) ∈ O²_µ` for every loop `g`: `O²_µ` is the `LG`-orbit of `(e, t^µ)`. -/
theorem mk_mem_pairOrbit_cartanOrbit (g : LoopGroup k H k) (mu : H →ₐc[k] LaurentPolynomial k) :
    ((QuotientGroup.mk g : AffineGrassmannian k H k),
      (QuotientGroup.mk (g * tPow k H mu) : AffineGrassmannian k H k)) ∈
      pairOrbit k H (cartanOrbit k H mu) :=
  ⟨(g, ⟨QuotientGroup.mk (tPow k H mu), 1, by simp only [map_one, one_mul]⟩), rfl⟩

/-- The fibre of `p₁ : O²_µ → Gr` over the base point is `O_µ`. -/
theorem mk_one_mem_pairOrbit_cartanOrbit_iff (mu : H →ₐc[k] LaurentPolynomial k)
    (y : AffineGrassmannian k H k) :
    ((QuotientGroup.mk 1 : AffineGrassmannian k H k), y) ∈ pairOrbit k H (cartanOrbit k H mu) ↔
      y ∈ cartanOrbit k H mu := by
  constructor
  · rintro ⟨⟨g, _, a, rfl⟩, hq⟩
    obtain ⟨h1, rfl⟩ := Prod.mk.inj hq
    obtain ⟨b, hb⟩ := QuotientGroup.eq.1 h1.symm
    refine ⟨b * a, ?_⟩
    simp only [map_mul, hb, inv_one, one_mul, mul_assoc, MulAction.Quotient.smul_mk, smul_eq_mul]
  · intro hy
    exact ⟨(1, ⟨y, hy⟩), Prod.ext rfl (one_smul (LoopGroup k H k) y)⟩

/-- `(t^λ, t^λ t^µ) ∈ O_{λ,µ}`. -/
theorem mk_mem_convolutionStratum (lam mu : H →ₐc[k] LaurentPolynomial k) :
    ((QuotientGroup.mk (tPow k H lam) : AffineGrassmannian k H k),
      (QuotientGroup.mk (tPow k H lam * tPow k H mu) : AffineGrassmannian k H k)) ∈
      convolutionStratum k H lam mu :=
  ⟨show _ ∈ cartanOrbit k H lam from ⟨1, by simp only [map_one, one_mul]⟩,
    mk_mem_pairOrbit_cartanOrbit _ _⟩

/-- `O_{ν,ρ} ⊆ \overline{O_{λ,µ}}` for dominant `ν ≤ λ` and `ρ ≤ µ`. -/
theorem convolutionStratum_subset_convolutionClosure (G : SplitReductiveGroup k H ι M N)
    (b : G.rootDatum.Base) {lam mu nu rho : N} (hlam' : lam ∈ b.dominantCoweights)
    (hmu' : mu ∈ b.dominantCoweights) (hnu : nu ∈ b.dominantCoweights)
    (hlam : lam - nu ∈ AddSubmonoid.closure (G.positiveCoroots b))
    (hrho : rho ∈ b.dominantCoweights)
    (hmu : mu - rho ∈ AddSubmonoid.closure (G.positiveCoroots b)) :
    convolutionStratum k H ((G.cocharacter nu).comp G.torus) ((G.cocharacter rho).comp G.torus) ⊆
      convolutionClosure G b lam mu hlam' hmu' := by
  rintro p ⟨hp, ⟨⟨g, ⟨y, hy⟩⟩, rfl⟩⟩
  exact ⟨Set.mem_iUnion₂.2 ⟨nu, ⟨hnu, hlam⟩, hp⟩,
    ⟨(g, ⟨y, Set.mem_iUnion₂.2 ⟨rho, ⟨hrho, hmu⟩, hy⟩⟩), rfl⟩⟩

/-- For dominant `λ, µ` the open stratum lies in the closure: `O_{λ,µ} ⊆ \overline{O_{λ,µ}}`. -/
theorem convolutionStratum_subset_convolutionClosure_self (G : SplitReductiveGroup k H ι M N)
    (b : G.rootDatum.Base) {lam mu : N} (hlam : lam ∈ b.dominantCoweights)
    (hmu : mu ∈ b.dominantCoweights) :
    convolutionStratum k H ((G.cocharacter lam).comp G.torus) ((G.cocharacter mu).comp G.torus) ⊆
      convolutionClosure G b lam mu hlam hmu :=
  convolutionStratum_subset_convolutionClosure G b hlam hmu hlam
    (by rw [sub_self]; exact zero_mem _) hmu (by rw [sub_self]; exact zero_mem _)

/-- The stalk of `IC_{λ,µ}` at `(t^λ, t^λ t^µ) ∈ O_{λ,µ}` is that of `k[⟨2ρ, λ⟩ + ⟨2ρ, µ⟩]`
(`dim O_λ + dim O_µ`). -/
theorem convolutionIC_stalk_tPow [Fintype ι] (F : ShriekSheafFormalism.{w} (Type u))
    (perv : ObjectProperty (F.D (AffineGrassmannian k H k × AffineGrassmannian k H k)))
    (G : SplitReductiveGroup k H ι M N) (b : G.rootDatum.Base) {lam mu : N}
    (hlam : lam ∈ b.dominantCoweights) (hmu : mu ∈ b.dominantCoweights)
    (P : convolutionIC F perv G b lam mu hlam hmu) :
    Nonempty ((F.pull (TypeCat.ofHom fun _ : PUnit.{u + 1} =>
        ((QuotientGroup.mk (tPow k H ((G.cocharacter lam).comp G.torus)) :
          AffineGrassmannian k H k),
        (QuotientGroup.mk (tPow k H ((G.cocharacter lam).comp G.torus) *
          tPow k H ((G.cocharacter mu).comp G.torus)) : AffineGrassmannian k H k)))).obj P.obj ≅
      (F.pull (TypeCat.ofHom fun _ : PUnit.{u + 1} =>
        (⟨_, mk_mem_convolutionStratum _ _⟩ : convolutionStratum k H
          ((G.cocharacter lam).comp G.torus) ((G.cocharacter mu).comp G.torus)))).obj
        ((shiftFunctor (F.D (convolutionStratum k H ((G.cocharacter lam).comp G.torus)
          ((G.cocharacter mu).comp G.torus)))
          (G.rootDatum.toLinearMap b.twoRho lam + G.rootDatum.toLinearMap b.twoRho mu)).obj
          (𝟙_ _))) := by
  rw [← map_add]
  exact ⟨P.stalkIso _ _⟩

/-- `IC_{λ,µ}` vanishes at pairs `(x, y)` with `x ∉ Gr_{≤λ}`. -/
theorem convolutionIC_isZero_stalk_of_fst_notMem [Fintype ι]
    (F : ShriekSheafFormalism.{w} (Type u))
    (perv : ObjectProperty (F.D (AffineGrassmannian k H k × AffineGrassmannian k H k)))
    (G : SplitReductiveGroup k H ι M N) (b : G.rootDatum.Base) {lam mu : N}
    (hlam : lam ∈ b.dominantCoweights) (hmu : mu ∈ b.dominantCoweights)
    (P : convolutionIC F perv G b lam mu hlam hmu)
    (p : AffineGrassmannian k H k × AffineGrassmannian k H k) (hp : p.1 ∉ orbitClosure G b lam) :
    IsZero ((F.pull (TypeCat.ofHom fun _ : PUnit.{u + 1} => p)).obj P.obj) :=
  P.isZero_stalk p fun h => hp h.1

end AlgebraicGeometry.AffineGrassmannian

namespace AlgebraicTopology.BorelMooreExhaustion

open TopCat

variable (R : Type) [CommRing R]

/-- The map of pairs `(X⁺, ∞) → (Y⁺, ∞)` extending `g : X → Y⁺`, `X` finite discrete. -/
def discreteCollapse {X Y : TopCat.{0}} [DiscreteTopology X] [Finite X] (g : X → OnePoint Y) :
    pair (of (OnePoint X)) {OnePoint.infty} ⟶ pair (of (OnePoint Y)) {OnePoint.infty} :=
  Arrow.homMk (ofHom ⟨fun _ => ⟨OnePoint.infty, rfl⟩, continuous_const⟩)
    (ofHom ⟨fun x => Option.elim x OnePoint.infty g, (OnePoint.continuous_iff_from_discrete _).2
      (by rw [Filter.cofinite_eq_bot]; exact Filter.tendsto_bot)⟩)
    (by
      ext ⟨x, hx⟩
      obtain rfl := Set.mem_singleton_iff.1 hx
      rfl)

lemma discreteCollapse_comp {X Y W : TopCat.{0}} [DiscreteTopology X] [Finite X]
    [DiscreteTopology Y] [Finite Y] (g : X → OnePoint Y) (g' : Y → OnePoint W) :
    discreteCollapse g ≫ discreteCollapse g' =
      discreteCollapse fun x => Option.elim (g x) OnePoint.infty g' :=
  Arrow.hom_ext _ _ (by ext ⟨x, hx⟩; rfl) (by ext x; induction x using OnePoint.rec <;> rfl)

lemma discreteCollapse_coe {X : TopCat.{0}} [DiscreteTopology X] [Finite X] :
    discreteCollapse (fun x : X => (x : OnePoint X)) = 𝟙 _ :=
  Arrow.hom_ext _ _ (by ext ⟨x, hx⟩; exact Subtype.ext (Set.mem_singleton_iff.1 hx).symm)
    (by ext x; induction x using OnePoint.rec <;> rfl)

/-- The stage `[0, n] ⊆ ℕ`. -/
abbrev natStage (n : ℕ) : Set (of ℕ) := Set.Iic n

instance (n : ℕ) : Finite (of (natStage n)) := (Set.finite_Iic n).to_subtype

instance (n : ℕ) : DiscreteTopology (of (natStage n)) :=
  inferInstanceAs (DiscreteTopology (Set.Iic n : Set ℕ))

/-- The collapse `[0, n'] → [0, n]⁺`, `(n, n'] ↦ ∞`. -/
def natCollapse (n n' : ℕ) (y : of (natStage n')) : OnePoint (of (natStage n)) :=
  if h : y.1 ≤ n then ((⟨y.1, h⟩ : natStage n) : OnePoint (natStage n)) else OnePoint.infty

/-- The transition `H^BM_{m'}([0, n']) → H^BM_m([0, n])` (`m = m' = 0 - i`). -/
noncomputable def natTrans (i n n' m m' : ℕ) (hm : m + i = 0) (hm' : m' + i = 0) :
    onePointBorelMoore R (of (natStage n')) m' ⟶ onePointBorelMoore R (of (natStage n)) m := by
  obtain rfl : m' = m := by omega
  exact (relativeSingularHomologyFunctor R m').map (discreteCollapse (natCollapse n n'))

/-- The compatible families of representatives. -/
noncomputable def natCompat (i : ℕ) :
    Submodule R (∀ q : {p : ℕ × ℕ // p.2 + i = 0},
      onePointBorelMoore R (of (natStage q.1.1)) q.1.2) where
  carrier := {x | ∀ n n' (_ : n ≤ n') m m' (hm : m + i = 0) (hm' : m' + i = 0),
    (natTrans R i n n' m m' hm hm').hom (x ⟨(n', m'), hm'⟩) = x ⟨(n, m), hm⟩}
  add_mem' {a b} ha hb n n' h m m' hm hm' := by
    simp only [Pi.add_apply, map_add, ha n n' h m m' hm hm', hb n n' h m m' hm hm']
  zero_mem' _ _ _ _ _ _ _ := map_zero _
  smul_mem' r a ha n n' h m m' hm hm' := by
    simp only [Pi.smul_apply, map_smul, ha n n' h m m' hm hm']

end AlgebraicTopology.BorelMooreExhaustion

noncomputable section

open Simplicial TopCat

namespace AlgebraicTopology.ZeroChains

open scoped TensorProduct

variable {R : Type} [CommRing R] {X Y : TopCat.{0}}

lemma chain_def {n : ℕ} (σ : (toSSet.obj X) _⦋n⦌) :
    normalizedSimplexChain R X σ =
      (((toSSet.obj X).normalizedChainComplex (ModuleCat.of R R)).extendXIso
        ComplexShape.embeddingDownNatToInt (i := n) rfl).inv.hom
        (((toSSet.obj X).ιNormalizedChainComplex (R := ModuleCat.of R R) σ).hom 1) := rfl

lemma chains_hom_ext {n : ℕ} {T : ModuleCat.{0} R}
    {f g : (normalizedSingularChains R X).X (n : ℕ) ⟶ T}
    (h : ∀ σ ∈ (toSSet.obj X).nonDegenerate n,
      f.hom (normalizedSimplexChain R X σ) = g.hom (normalizedSimplexChain R X σ)) : f = g := by
  let iso := ((toSSet.obj X).normalizedChainComplex (ModuleCat.of R R)).extendXIso
    ComplexShape.embeddingDownNatToInt (i := n) rfl
  have hiso : iso.inv ≫ f = iso.inv ≫ g :=
    SSet.normalizedChainComplex_hom_ext _ fun s hs => by
      ext
      exact h s hs
  exact (cancel_epi iso.inv).1 hiso

lemma chain_d {n : ℕ} (σ : (toSSet.obj X) _⦋n + 1⦌) :
    ((normalizedSingularChains R X).d ((n + 1 : ℕ) : ℤ) (n : ℕ)).hom
      (normalizedSimplexChain R X σ) =
      ∑ i : Fin (n + 2), ((-1 : ℤ) ^ i.val) •
        normalizedSimplexChain R X ((toSSet.obj X).δ i σ) := by
  let N := (toSSet.obj X).normalizedChainComplex (ModuleCat.of R R)
  have key : (N.extendXIso ComplexShape.embeddingDownNatToInt (i := n + 1) rfl).inv ≫
      (N.extend ComplexShape.embeddingDownNatToInt).d _ _ =
      N.d (n + 1) n ≫ (N.extendXIso ComplexShape.embeddingDownNatToInt (i := n) rfl).inv := by
    rw [HomologicalComplex.extend_d_eq _ ComplexShape.embeddingDownNatToInt (i := n + 1)
      (j := n) rfl rfl]
    simp only [Iso.inv_hom_id_assoc]
  have h1 := congrArg (fun φ => φ.hom 1) ((toSSet.obj X).ιNormalizedChainComplex σ ≫= key)
  simp only [N, SSet.ιNormalizedChainComplex_d_assoc] at h1
  rw [chain_def]
  refine h1.trans ?_
  simp only [Preadditive.sum_comp, Preadditive.zsmul_comp, ModuleCat.hom_sum, ModuleCat.hom_zsmul,
    LinearMap.sum_apply, LinearMap.smul_apply]
  rfl

lemma chain_map {n : ℕ} (f : X ⟶ Y) (σ : (toSSet.obj X) _⦋n⦌) :
    (((normalizedSingularChainFunctor R).map f).f (n : ℕ)).hom (normalizedSimplexChain R X σ) =
      normalizedSimplexChain R Y ((toSSet.map f).app _ σ) := by
  let N := (toSSet.obj X).normalizedChainComplex (ModuleCat.of R R)
  let N' := (toSSet.obj Y).normalizedChainComplex (ModuleCat.of R R)
  have key : (N.extendXIso ComplexShape.embeddingDownNatToInt (i := n) rfl).inv ≫
      ((normalizedSingularChainFunctor R).map f).f (n : ℕ) =
      (SSet.normalizedChainComplexMap (toSSet.map f) (ModuleCat.of R R)).f n ≫
        (N'.extendXIso ComplexShape.embeddingDownNatToInt (i := n) rfl).inv := by
    simp only [normalizedSingularChainFunctor, Functor.comp_map,
      ComplexShape.Embedding.extendFunctor_map]
    erw [HomologicalComplex.extendMap_f _ ComplexShape.embeddingDownNatToInt (i := n) rfl]
    exact Iso.inv_hom_id_assoc _ _
  have h1 := congrArg (fun φ => φ.hom 1) ((toSSet.obj X).ιNormalizedChainComplex σ ≫= key)
  erw [SSet.ι_normalizedChainComplexMap_f_assoc] at h1
  rw [chain_def, chain_def]
  exact h1

/-- The map out of `C_n(X; R)` sending a nondegenerate simplex `σ` to `f σ`. -/
def chainsDesc (n : ℕ) (T : ModuleCat.{0} R) (f : (toSSet.obj X) _⦋n⦌ → T) :
    (normalizedSingularChains R X).X (n : ℕ) ⟶ T :=
  (((toSSet.obj X).normalizedChainComplex (ModuleCat.of R R)).extendXIso
    ComplexShape.embeddingDownNatToInt (i := n) rfl).hom ≫
  Cofan.IsColimit.desc ((toSSet.obj X).isColimitCofanNormalizedChainComplex
    (ModuleCat.of R R) n) (fun σ => ModuleCat.ofHom (LinearMap.toSpanSingleton R T (f σ.1)))

lemma chainsDesc_chain {n : ℕ} {T : ModuleCat.{0} R} (f : (toSSet.obj X) _⦋n⦌ → T)
    (σ : (toSSet.obj X) _⦋n⦌) (hσ : σ ∈ (toSSet.obj X).nonDegenerate n) :
    (chainsDesc n T f).hom (normalizedSimplexChain R X σ) = f σ := by
  have hfac := Cofan.IsColimit.fac ((toSSet.obj X).isColimitCofanNormalizedChainComplex
    (ModuleCat.of R R) n) (fun σ => ModuleCat.ofHom (LinearMap.toSpanSingleton R T (f σ.1)))
    ⟨σ, hσ⟩
  have := congrArg (fun φ => φ.hom (1 : R)) hfac
  rw [chain_def, chainsDesc]
  erw [ModuleCat.comp_apply, Iso.inv_hom_id_apply]
  refine this.trans ?_
  exact T.isModule.one_smul _

/-- The point of a singular `0`-simplex. -/
def val0 (σ : (toSSet.obj X) _⦋0⦌) : X :=
  X.toSSetObjEquiv _ σ (stdSimplex.vertex 0)

lemma val0_δ (τ : (toSSet.obj X) _⦋1⦌) (i : Fin 2) :
    val0 ((toSSet.obj X).δ i τ) = X.toSSetObjEquiv _ τ (stdSimplex.vertex (i.succAbove 0)) := by
  change X.toSSetObjEquiv _ τ (stdSimplex.map i.succAbove (stdSimplex.vertex 0)) = _
  rw [stdSimplex.map_vertex]

/-- `1_S : C_0(X; R) → R`, `[x] ↦ 1_S(x)`. -/
def chi (S : Set X) : (normalizedSingularChains R X).X ((0 : ℕ) : ℤ) ⟶ ModuleCat.of R R :=
  chainsDesc 0 (ModuleCat.of R R) fun σ => S.indicator (fun _ => (1 : R)) (val0 σ)

lemma chi_chain (S : Set X) (σ : (toSSet.obj X) _⦋0⦌) :
    (chi S).hom (normalizedSimplexChain R X σ) = S.indicator (fun _ => (1 : R)) (val0 σ) :=
  chainsDesc_chain _ σ (by rw [SSet.nondegenerate_zero]; trivial)

/-- For a clopen `S`, `1_S` is a `0`-cocycle: a path has both endpoints in `S` or neither. -/
lemma d_chi {S : Set X} (hS : IsClopen S) :
    (normalizedSingularChains R X).d ((0 + 1 : ℕ) : ℤ) ((0 : ℕ) : ℤ) ≫ chi S = 0 := by
  refine chains_hom_ext (n := 0 + 1) fun τ _ => ?_
  change (chi S).hom (((normalizedSingularChains R X).d _ _).hom _) = 0
  rw [chain_d, Fin.sum_univ_two, map_add, map_zsmul, map_zsmul, chi_chain, chi_chain, val0_δ,
    val0_δ]
  have : PreconnectedSpace (stdSimplex ℝ (Fin 2)) :=
    Subtype.preconnectedSpace (convex_stdSimplex ℝ (Fin 2)).isPreconnected
  have hc := isClopen_iff.1 (hS.preimage (X.toSSetObjEquiv _ τ).continuous)
  have key : (X.toSSetObjEquiv _ τ (stdSimplex.vertex 1) ∈ S ↔
      X.toSSetObjEquiv _ τ (stdSimplex.vertex 0) ∈ S) := by
    rcases hc with h | h
    · simp only [Set.eq_empty_iff_forall_notMem, Set.mem_preimage] at h
      simp [h]
    · simp only [Set.eq_univ_iff_forall, Set.mem_preimage] at h
      simp [h]
  classical
  simp only [Set.indicator_apply]
  split_ifs with h1 h0 h0
  · simp
  · exact absurd (key.1 h1) h0
  · exact absurd (key.2 h0) h1
  · simp

/-- The chain `[σ]` of a `0`-simplex is determined by its point. -/
lemma val0_eq (σ : (toSSet.obj X) _⦋0⦌) : val0 σ = toSSetObj₀Equiv σ :=
  congrArg (X.toSSetObjEquiv _ σ) (Subsingleton.elim _ _)

lemma simplex0_ext {σ τ : (toSSet.obj X) _⦋0⦌} (h : val0 σ = val0 τ) : σ = τ :=
  toSSetObj₀Equiv.injective (by rw [← val0_eq, ← val0_eq, h])

lemma val0_map (h : X ⟶ Y) (σ : (toSSet.obj X) _⦋0⦌) :
    val0 ((toSSet.map h).app _ σ) = h (val0 σ) := rfl

/-- `1_S`, typed on the chains of the singular chain functor. -/
def chiF (S : Set X) :
    ((normalizedSingularChainFunctor R).obj X).X ((0 : ℕ) : ℤ) ⟶ ModuleCat.of R R :=
  chi S

lemma map_chi (h : X ⟶ Y) (T : Set Y) :
    ((normalizedSingularChainFunctor R).map h).f ((0 : ℕ) : ℤ) ≫ chiF T = chiF (h ⁻¹' T) := by
  refine chains_hom_ext (n := 0) fun σ _ => ?_
  change (chi T).hom ((((normalizedSingularChainFunctor R).map h).f ((0 : ℕ) : ℤ)).hom _) =
    (chi (h ⁻¹' T)).hom _
  rw [chain_map, chi_chain, chi_chain]
  rfl

lemma chiF_empty : chiF (R := R) (∅ : Set X) = 0 := by
  refine chains_hom_ext (n := 0) fun σ _ => ?_
  change (chi ∅).hom _ = 0
  rw [chi_chain]
  simp

/-- `1_T` as a chain map `C_*(Y; R) → R[0]`, for `T` clopen. -/
def chiChain {T : Set Y} (hT : IsClopen T) : (normalizedSingularChainFunctor R).obj Y ⟶
    (HomologicalComplex.single (ModuleCat.{0} R) (ComplexShape.down ℤ) ((0 : ℕ) : ℤ)).obj
      (ModuleCat.of R R) :=
  HomologicalComplex.mkHomToSingle (chiF T) fun i hi => by
    obtain rfl : i = ((0 + 1 : ℕ) : ℤ) := by simp at hi; omega
    exact d_chi hT

lemma incl_chiChain {P : Arrow TopCat.{0}} {T : Set P.right} (hT : IsClopen T)
    (hPT : P.hom ⁻¹' T = ∅) : (normalizedSingularChainFunctor R).map P.hom ≫ chiChain hT = 0 := by
  refine HomologicalComplex.to_single_hom_ext ?_
  refine (HomologicalComplex.comp_f _ _ _).trans ?_
  erw [HomologicalComplex.mkHomToSingle_f, ← Category.assoc, map_chi, hPT, chiF_empty]
  rfl

/-- The coefficient of `1_T`, `H_0(Y, B; R) → R`, for `T` clopen and disjoint from `B`. -/
def coeffRel {P : Arrow TopCat.{0}} {T : Set P.right} (hT : IsClopen T)
    (hPT : P.hom ⁻¹' T = ∅) :
    (cokernel ((normalizedSingularChainFunctor R).map P.hom)).homology ((0 : ℕ) : ℤ) ⟶
      ModuleCat.of R R :=
  HomologicalComplex.homologyMap (cokernel.desc _ (chiChain hT) (incl_chiChain hT hPT))
      ((0 : ℕ) : ℤ) ≫
    (HomologicalComplex.singleObjHomologySelfIso (ComplexShape.down ℤ) ((0 : ℕ) : ℤ)
      (ModuleCat.of R R)).hom

/-- On a relative `0`-cycle `[x]`, the coefficient is `1_T(x)`. -/
lemma coeffRel_apply {P : Arrow TopCat.{0}} {T : Set P.right} (hT : IsClopen T)
    (hPT : P.hom ⁻¹' T = ∅)
    (x : ((normalizedSingularChainFunctor R).obj P.right).X ((0 : ℕ) : ℤ))
    (c : (cokernel ((normalizedSingularChainFunctor R).map P.hom)).homology ((0 : ℕ) : ℤ))
    (h : IsCycleOfClass
      ((cokernel.π ((normalizedSingularChainFunctor R).map P.hom)).f _ x) c) :
    (coeffRel hT hPT).hom c = (chiF T).hom x := by
  obtain ⟨y, hy, rfl⟩ := h
  let D := (cokernel.desc _ (chiChain hT) (incl_chiChain hT hPT)).f ((0 : ℕ) : ℤ) ≫
    (HomologicalComplex.singleObjXSelf (ComplexShape.down ℤ) ((0 : ℕ) : ℤ)
      (ModuleCat.of R R)).hom
  have hπ : (cokernel.π ((normalizedSingularChainFunctor R).map P.hom)).f ((0 : ℕ) : ℤ) ≫ D =
      chiF T := by
    have h1 : (cokernel.π ((normalizedSingularChainFunctor R).map P.hom)).f ((0 : ℕ) : ℤ) ≫
        (cokernel.desc _ (chiChain hT) (incl_chiChain hT hPT)).f ((0 : ℕ) : ℤ) =
        chiF T ≫ (HomologicalComplex.singleObjXSelf (ComplexShape.down ℤ) ((0 : ℕ) : ℤ)
          (ModuleCat.of R R)).inv :=
      (HomologicalComplex.comp_f _ _ _).symm.trans
        ((congrArg (fun φ => HomologicalComplex.Hom.f φ ((0 : ℕ) : ℤ))
          (cokernel.π_desc _ _ _)).trans (HomologicalComplex.mkHomToSingle_f _ _))
    show _ ≫ (_ ≫ _) = _
    rw [← Category.assoc, h1, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have key : (cokernel ((normalizedSingularChainFunctor R).map P.hom)).homologyπ
      ((0 : ℕ) : ℤ) ≫ coeffRel hT hPT =
      (cokernel ((normalizedSingularChainFunctor R).map P.hom)).iCycles _ ≫ D := by
    rw [coeffRel, HomologicalComplex.homologyπ_naturality_assoc,
      HomologicalComplex.homologyπ_singleObjHomologySelfIso_hom,
      HomologicalComplex.singleObjCyclesSelfIso_hom, HomologicalComplex.cyclesMap_i_assoc]
  calc (coeffRel hT hPT).hom
        (((cokernel ((normalizedSingularChainFunctor R).map P.hom)).homologyπ _).hom y)
      = ((cokernel ((normalizedSingularChainFunctor R).map P.hom)).homologyπ
          ((0 : ℕ) : ℤ) ≫ coeffRel hT hPT).hom y := rfl
    _ = D.hom (((cokernel ((normalizedSingularChainFunctor R).map P.hom)).iCycles _).hom y) := by
        rw [key]; rfl
    _ = D.hom (((cokernel.π ((normalizedSingularChainFunctor R).map P.hom)).f _).hom x) :=
        congrArg D.hom hy
    _ = (chiF T).hom x := by rw [← hπ]; rfl

/-- The coefficient is natural for maps of pairs pulling `T'` back to `T`. -/
lemma map_coeffRel {P P' : Arrow TopCat.{0}} {T : Set P.right} {T' : Set P'.right}
    (hT : IsClopen T) (hPT : P.hom ⁻¹' T = ∅) (hT' : IsClopen T') (hPT' : P'.hom ⁻¹' T' = ∅)
    (φ : P ⟶ P') (hpre : φ.right ⁻¹' T' = T)
    (c : (relativeSingularHomologyFunctor R ((0 : ℕ) : ℤ)).obj P) :
    (coeffRel hT' hPT').hom (((relativeSingularHomologyFunctor R ((0 : ℕ) : ℤ)).map φ).hom c) =
      (coeffRel hT hPT).hom c := by
  subst hpre
  let F := normalizedSingularChainFunctor R
  have hw : F.map P.hom ≫ F.map φ.right ≫ cokernel.π (F.map P'.hom) = 0 := by
    rw [← F.map_comp_assoc, ← Arrow.w φ, F.map_comp_assoc, cokernel.condition, comp_zero]
  let A : cokernel (F.map P.hom) ⟶ cokernel (F.map P'.hom) := cokernel.desc _ _ hw
  have hAB : A ≫ cokernel.desc _ (chiChain hT') (incl_chiChain hT' hPT') =
      cokernel.desc _ (chiChain hT) (incl_chiChain hT hPT) := by
    refine coequalizer.hom_ext ?_
    change cokernel.π (F.map P.hom) ≫ A ≫ _ = cokernel.π (F.map P.hom) ≫ _
    rw [cokernel.π_desc_assoc, Category.assoc, cokernel.π_desc, cokernel.π_desc]
    refine HomologicalComplex.to_single_hom_ext ?_
    rw [HomologicalComplex.comp_f]
    simp only [chiChain, HomologicalComplex.mkHomToSingle_f]
    rw [← Category.assoc, map_chi]
  have hm : HomologicalComplex.homologyMap A ((0 : ℕ) : ℤ) ≫ coeffRel hT' hPT' =
      coeffRel hT hPT := by
    rw [coeffRel, coeffRel, ← Category.assoc, ← HomologicalComplex.homologyMap_comp, hAB]
  exact congrArg (fun f => f.hom c) hm

/-- Every relative `0`-chain is a cycle. -/
lemma exists_isCycleOfClass_zero {P : Arrow TopCat.{0}}
    (x : ((normalizedSingularChainFunctor R).obj P.right).X ((0 : ℕ) : ℤ)) :
    ∃ c, IsCycleOfClass
      ((cokernel.π ((normalizedSingularChainFunctor R).map P.hom)).f _ x) c := by
  let C := cokernel ((normalizedSingularChainFunctor R).map P.hom)
  let φ : ModuleCat.of R R ⟶ C.X ((0 : ℕ) : ℤ) :=
    ModuleCat.ofHom (LinearMap.toSpanSingleton R _ x) ≫
      (cokernel.π ((normalizedSingularChainFunctor R).map P.hom)).f _
  have hz : IsZero (((normalizedSingularChainFunctor R).obj P.right).X (-1)) :=
    HomologicalComplex.isZero_extend_X _ _ (-1) fun i h => by
      have : (i : ℤ) = -1 := h
      omega
  have hd : φ ≫ C.d ((0 : ℕ) : ℤ) (-1) = 0 := by
    simp only [φ, C, Category.assoc, HomologicalComplex.Hom.comm]
    rw [hz.eq_of_src ((cokernel.π ((normalizedSingularChainFunctor R).map P.hom)).f (-1)) 0,
      comp_zero, comp_zero]
  refine ⟨C.homologyπ _ ((C.liftCycles φ (-1) (by simp) hd).hom 1),
    (C.liftCycles φ (-1) (by simp) hd).hom 1, ?_, rfl⟩
  have := congrArg (fun f => f.hom (1 : R)) (C.liftCycles_i φ (-1) (by simp) hd)
  exact this.trans (congrArg _ (one_smul R x))

/-- A cycle has one class. -/
lemma IsCycleOfClass.unique {C : ChainComplex (ModuleCat.{0} R) ℤ} {k : ℤ} {x : C.X k}
    {c c' : C.homology k} (h : IsCycleOfClass x c)
    (h' : IsCycleOfClass x c') : c = c' := by
  obtain ⟨y, hy, rfl⟩ := h
  obtain ⟨y', hy', rfl⟩ := h'
  obtain rfl : y = y' := (ModuleCat.mono_iff_injective (C.iCycles k)).1 inferInstance
    (hy.trans hy'.symm)
  rfl

lemma IsCycleOfClass.smul {C : ChainComplex (ModuleCat.{0} R) ℤ} {k : ℤ} {x : C.X k}
    {c : C.homology k} (h : IsCycleOfClass x c) (r : R) :
    IsCycleOfClass (r • x) (r • c) := by
  obtain ⟨y, hy, rfl⟩ := h
  exact ⟨r • y, by rw [map_smul, hy], map_smul _ _ _⟩

/-- `H_p(C) = H_q(C)` for `p = q`. -/
def castHom (C : ChainComplex (ModuleCat.{0} R) ℤ) {p q : ℤ} (h : p = q) :
    C.homology p ⟶ C.homology q :=
  eqToHom (by rw [h])

lemma IsCycleOfClass.cast {C : ChainComplex (ModuleCat.{0} R) ℤ} {p q : ℤ} (h : p = q)
    {x : C.X p} {c : C.homology p} (hx : IsCycleOfClass x c) :
    IsCycleOfClass ((C.XIsoOfEq h).hom.hom x) ((castHom C h).hom c) := by
  subst h
  simpa [castHom] using hx

lemma castHom_homologyMap {C D : ChainComplex (ModuleCat.{0} R) ℤ} (φ : C ⟶ D) {p q : ℤ}
    (h : p = q) (c : C.homology p) :
    (castHom D h).hom ((HomologicalComplex.homologyMap φ p).hom c) =
      (HomologicalComplex.homologyMap φ q).hom ((castHom C h).hom c) := by
  subst h
  rfl

/-- `f ∩ [σ] = [back face] ⊗ f[front face]` on a nondegenerate simplex. -/
lemma cap_simplex (P : ModuleCat.{0} R) (p q : ℕ)
    (f : (normalizedSingularChains R X).X p →ₗ[R] P) (σ : (toSSet.obj X) _⦋p + q⦌)
    (hσ : σ ∈ (toSSet.obj X).nonDegenerate (p + q)) :
    singularCapProduct R X P p q f (normalizedSimplexChain R X σ) =
      normalizedSimplexChain R X
          ((toSSet.obj X).map (SimplexCategory.subinterval (n := p + q) p q le_rfl).op σ) ⊗ₜ[R]
        f (normalizedSimplexChain R X
          ((toSSet.obj X).map (SimplexCategory.subinterval (n := p + q) 0 p (by omega)).op
            σ)) := by
  let front := (SimplexCategory.subinterval (n := p + q) 0 p (by omega)).op
  let back := (SimplexCategory.subinterval (n := p + q) p q le_rfl).op
  let G : (toSSet.obj X).nonDegenerate (p + q) → (ModuleCat.of R R ⟶
      ModuleCat.of R (((normalizedSingularChains R X).X p →ₗ[R] P) →ₗ[R]
        ((normalizedSingularChains R X).X q ⊗[R] P))) := fun s =>
    ModuleCat.ofHom <| LinearMap.toSpanSingleton R _ <|
      TensorProduct.mk R _ P (normalizedSimplexChain R X ((toSSet.obj X).map back s.1)) ∘ₗ
        LinearMap.applyₗ (normalizedSimplexChain R X ((toSSet.obj X).map front s.1))
  have hfac := Cofan.IsColimit.fac ((toSSet.obj X).isColimitCofanNormalizedChainComplex
    (ModuleCat.of R R) (p + q)) G ⟨σ, hσ⟩
  have h := congrArg (fun φ => φ.hom (1 : R) f) hfac
  have e : (((toSSet.obj X).normalizedChainComplex (ModuleCat.of R R)).extendXIso
      ComplexShape.embeddingDownNatToInt (i := p + q) rfl).hom.hom
        (normalizedSimplexChain R X σ) =
      ((toSSet.obj X).ιNormalizedChainComplex (R := ModuleCat.of R R) σ).hom 1 :=
    congrArg (fun φ => ModuleCat.Hom.hom φ
      (((toSSet.obj X).ιNormalizedChainComplex (R := ModuleCat.of R R) σ).hom 1))
      (Iso.inv_hom_id (((toSSet.obj X).normalizedChainComplex (ModuleCat.of R R)).extendXIso
        ComplexShape.embeddingDownNatToInt (i := p + q) rfl))
  refine Eq.trans ?_ (h.trans ?_)
  · exact congrArg (fun v => ((Cofan.IsColimit.desc
      ((toSSet.obj X).isColimitCofanNormalizedChainComplex (ModuleCat.of R R) (p + q)) G).hom v)
        f) e
  · simp [G, front, back]

lemma subinterval_zero_self {n : ℕ} (h : 0 + n ≤ n) :
    SimplexCategory.subinterval (n := n) 0 n h = 𝟙 _ := by
  ext i
  simp [SimplexCategory.subinterval, SimplexCategory.mkHom]

/-- The back face `[0, q]` of a `(0 + q)`-simplex is the simplex itself. -/
lemma chain_subinterval_zero {n q : ℕ} (hn : n = q) (hle : 0 + q ≤ n)
    (σ : (toSSet.obj X) _⦋n⦌) :
    normalizedSimplexChain R X ((toSSet.obj X).map (SimplexCategory.subinterval 0 q hle).op σ) =
      ((normalizedSingularChains R X).XIsoOfEq (congrArg Nat.cast hn)).hom.hom
        (normalizedSimplexChain R X σ) := by
  subst hn
  rw [subinterval_zero_self, op_id, Functor.map_id_apply]
  simp

/-- Capping with a `0`-cochain that is constant on points is multiplication by the constant. -/
lemma rid_cap_const (l : ℕ) (a : R)
    (ζ : (normalizedSingularChains R X).X (0 : ℕ) →ₗ[R] ModuleCat.of R R)
    (hζ : ∀ τ : (toSSet.obj X) _⦋0⦌, ζ (normalizedSimplexChain R X τ) = a)
    (γ : (normalizedSingularChains R X).X ((0 + l : ℕ) : ℤ)) :
    TensorProduct.rid R _ (singularCapProduct R X (ModuleCat.of R R) 0 l ζ γ) =
      a • ((normalizedSingularChains R X).XIsoOfEq
        (congrArg Nat.cast (Nat.zero_add l))).hom.hom γ := by
  have := chains_hom_ext (n := 0 + l) (T := (normalizedSingularChains R X).X (l : ℕ))
    (f := ModuleCat.ofHom ((TensorProduct.rid R _).toLinearMap ∘ₗ
      singularCapProduct R X (ModuleCat.of R R) 0 l ζ))
    (g := ModuleCat.ofHom (a • ((normalizedSingularChains R X).XIsoOfEq
        (congrArg Nat.cast (Nat.zero_add l))).hom.hom)) fun σ hσ => by
      show TensorProduct.rid R _ (singularCapProduct R X (ModuleCat.of R R) 0 l ζ
        (normalizedSimplexChain R X σ)) = a • ((normalizedSingularChains R X).XIsoOfEq
          (congrArg Nat.cast (Nat.zero_add l))).hom.hom (normalizedSimplexChain R X σ)
      rw [cap_simplex _ 0 l ζ σ hσ, hζ, TensorProduct.rid_tmul,
        chain_subinterval_zero (Nat.zero_add l)]
  exact congrArg (fun φ => φ.hom γ) this

/-- `1_y(ζ ∩ μ) = ζ[y] · 1_y(μ)` for `0`-chains. -/
lemma chi_rid_cap_zero (y : X)
    (ζ : (normalizedSingularChains R X).X (0 : ℕ) →ₗ[R] ModuleCat.of R R)
    (μ : (normalizedSingularChains R X).X ((0 + 0 : ℕ) : ℤ)) :
    (chi {y}).hom (TensorProduct.rid R _ (singularCapProduct R X (ModuleCat.of R R) 0 0 ζ μ)) =
      ζ (normalizedSimplexChain R X (toSSetObj₀Equiv.symm y)) * (chi {y}).hom μ := by
  have := chains_hom_ext (n := 0 + 0) (T := ModuleCat.of R R)
    (f := ModuleCat.ofHom ((chi {y}).hom ∘ₗ (TensorProduct.rid R _).toLinearMap ∘ₗ
      singularCapProduct R X (ModuleCat.of R R) 0 0 ζ))
    (g := ModuleCat.ofHom (ζ (normalizedSimplexChain R X (toSSetObj₀Equiv.symm y)) •
      (chi {y}).hom)) fun σ hσ => by
      show (chi {y}).hom (TensorProduct.rid R _ (singularCapProduct R X (ModuleCat.of R R) 0 0 ζ
        (normalizedSimplexChain R X σ))) = ζ (normalizedSimplexChain R X (toSSetObj₀Equiv.symm y)) •
          (chi {y}).hom (normalizedSimplexChain R X σ)
      have h1 : SimplexCategory.subinterval (n := 0 + 0) 0 0 le_rfl = 𝟙 _ :=
        subinterval_zero_self _
      rw [cap_simplex _ 0 0 ζ σ hσ, h1, op_id, Functor.map_id_apply,
        TensorProduct.rid_tmul, map_smul, chi_chain, smul_eq_mul, smul_eq_mul]
      by_cases hv : val0 σ = y
      · have : σ = toSSetObj₀Equiv.symm y :=
          simplex0_ext (by rw [hv, val0_eq, Equiv.apply_symm_apply])
        rw [this]
      · rw [Set.indicator_of_notMem (by simpa using hv), mul_zero, mul_zero]
  exact congrArg (fun φ => φ.hom μ) this

end AlgebraicTopology.ZeroChains

namespace AlgebraicTopology.ZeroChains

variable {R : Type} [CommRing R] {X Y : TopCat.{0}}

/-- A chain map sends a cycle of a class to a cycle of the image class. -/
lemma IsCycleOfClass.map {C D : ChainComplex (ModuleCat.{0} R) ℤ} (φ : C ⟶ D) {k : ℤ}
    {x : C.X k} {c : C.homology k} (h : IsCycleOfClass x c) :
    IsCycleOfClass ((φ.f k).hom x) ((HomologicalComplex.homologyMap φ k).hom c) := by
  obtain ⟨y, hy, rfl⟩ := h
  refine ⟨(HomologicalComplex.cyclesMap φ k).hom y, ?_, ?_⟩
  · rw [← hy, ← ModuleCat.comp_apply, HomologicalComplex.cyclesMap_i, ModuleCat.comp_apply]
  · rw [← ModuleCat.comp_apply, ← HomologicalComplex.homologyπ_naturality, ModuleCat.comp_apply]

/-- The value of a chain map to `R[0]` on a class of `H_0`. -/
lemma homologyMap_single_apply {C : ChainComplex (ModuleCat.{0} R) ℤ}
    (φ : C ⟶ (HomologicalComplex.single (ModuleCat.{0} R) (ComplexShape.down ℤ)
      ((0 : ℕ) : ℤ)).obj (ModuleCat.of R R))
    {x : C.X ((0 : ℕ) : ℤ)} {c : C.homology ((0 : ℕ) : ℤ)} (h : IsCycleOfClass x c) :
    (HomologicalComplex.homologyMap φ ((0 : ℕ) : ℤ) ≫
      (HomologicalComplex.singleObjHomologySelfIso (ComplexShape.down ℤ) ((0 : ℕ) : ℤ)
        (ModuleCat.of R R)).hom).hom c =
      (φ.f ((0 : ℕ) : ℤ) ≫ (HomologicalComplex.singleObjXSelf (ComplexShape.down ℤ)
        ((0 : ℕ) : ℤ) (ModuleCat.of R R)).hom).hom x := by
  obtain ⟨y, hy, rfl⟩ := h
  have key : C.homologyπ ((0 : ℕ) : ℤ) ≫ HomologicalComplex.homologyMap φ ((0 : ℕ) : ℤ) ≫
      (HomologicalComplex.singleObjHomologySelfIso (ComplexShape.down ℤ) ((0 : ℕ) : ℤ)
        (ModuleCat.of R R)).hom =
      C.iCycles _ ≫ φ.f ((0 : ℕ) : ℤ) ≫ (HomologicalComplex.singleObjXSelf
        (ComplexShape.down ℤ) ((0 : ℕ) : ℤ) (ModuleCat.of R R)).hom := by
    rw [HomologicalComplex.homologyπ_naturality_assoc,
      HomologicalComplex.homologyπ_singleObjHomologySelfIso_hom,
      HomologicalComplex.singleObjCyclesSelfIso_hom, HomologicalComplex.cyclesMap_i_assoc]
  rw [← hy]
  exact congrArg (fun f => f.hom y) key

/-- The augmentation-type coefficient `H_0(Y; R) → R` of a clopen `T`. -/
def coeffAbs {T : Set Y} (hT : IsClopen T) :
    ((normalizedSingularChainFunctor R).obj Y).homology ((0 : ℕ) : ℤ) ⟶ ModuleCat.of R R :=
  HomologicalComplex.homologyMap (chiChain hT) ((0 : ℕ) : ℤ) ≫
    (HomologicalComplex.singleObjHomologySelfIso (ComplexShape.down ℤ) ((0 : ℕ) : ℤ)
      (ModuleCat.of R R)).hom

lemma coeffAbs_apply {T : Set Y} (hT : IsClopen T)
    {x : ((normalizedSingularChainFunctor R).obj Y).X ((0 : ℕ) : ℤ)}
    {c : ((normalizedSingularChainFunctor R).obj Y).homology ((0 : ℕ) : ℤ)}
    (h : IsCycleOfClass x c) : (coeffAbs hT).hom c = (chiF T).hom x := by
  refine (homologyMap_single_apply _ h).trans ?_
  change (chiF T ≫ (HomologicalComplex.singleObjXSelf (ComplexShape.down ℤ) ((0 : ℕ) : ℤ)
    (ModuleCat.of R R)).inv ≫ (HomologicalComplex.singleObjXSelf (ComplexShape.down ℤ)
      ((0 : ℕ) : ℤ) (ModuleCat.of R R)).hom).hom x = _
  rw [Iso.inv_hom_id, Category.comp_id]

lemma isZero_chains_neg_one (P : TopCat.{0}) :
    IsZero (((normalizedSingularChainFunctor R).obj P).X (-1)) :=
  HomologicalComplex.isZero_extend_X _ _ (-1) fun i h => by
    have : (i : ℤ) = -1 := h
    omega

lemma relD_zero (P : Arrow TopCat.{0}) :
    (cokernel.π ((normalizedSingularChainFunctor R).map P.hom)).f ((0 : ℕ) : ℤ) ≫
      (cokernel ((normalizedSingularChainFunctor R).map P.hom)).d ((0 : ℕ) : ℤ) (-1) = 0 := by
  rw [HomologicalComplex.Hom.comm, (isZero_chains_neg_one P.right).eq_of_src
    ((cokernel.π ((normalizedSingularChainFunctor R).map P.hom)).f (-1)) 0, comp_zero]

/-- The class in `H_0(X, A; R)` of a `0`-chain of `X`. -/
def cls0 (P : Arrow TopCat.{0}) :
    ((normalizedSingularChainFunctor R).obj P.right).X ((0 : ℕ) : ℤ) ⟶
      (relativeSingularHomologyFunctor R ((0 : ℕ) : ℤ)).obj P :=
  (cokernel ((normalizedSingularChainFunctor R).map P.hom)).liftCycles
    ((cokernel.π ((normalizedSingularChainFunctor R).map P.hom)).f ((0 : ℕ) : ℤ)) (-1)
    (by simp) (relD_zero P) ≫
  (cokernel ((normalizedSingularChainFunctor R).map P.hom)).homologyπ ((0 : ℕ) : ℤ)

lemma isCycleOfClass_cls0 (P : Arrow TopCat.{0})
    (x : ((normalizedSingularChainFunctor R).obj P.right).X ((0 : ℕ) : ℤ)) :
    IsCycleOfClass ((cokernel.π ((normalizedSingularChainFunctor R).map P.hom)).f _ x)
      ((cls0 P).hom x) :=
  ⟨_, congrArg (fun f => f.hom x) ((cokernel ((normalizedSingularChainFunctor R).map
    P.hom)).liftCycles_i _ (-1) (by simp) (relD_zero P)), rfl⟩

lemma cls0_eq_of_isCycleOfClass {P : Arrow TopCat.{0}}
    {x : ((normalizedSingularChainFunctor R).obj P.right).X ((0 : ℕ) : ℤ)}
    {c : (relativeSingularHomologyFunctor R ((0 : ℕ) : ℤ)).obj P}
    (h : IsCycleOfClass ((cokernel.π ((normalizedSingularChainFunctor R).map P.hom)).f _ x) c) :
    (cls0 P).hom x = c :=
  IsCycleOfClass.unique (isCycleOfClass_cls0 P x) h

instance (P : Arrow TopCat.{0}) :
    Epi ((cokernel.π ((normalizedSingularChainFunctor R).map P.hom)).f ((0 : ℕ) : ℤ)) :=
  inferInstance

lemma cls0_surjective (P : Arrow TopCat.{0}) : Function.Surjective (cls0 (R := R) P).hom := by
  intro c
  let C := cokernel ((normalizedSingularChainFunctor R).map P.hom)
  obtain ⟨y, rfl⟩ := (ModuleCat.epi_iff_surjective (C.homologyπ ((0 : ℕ) : ℤ))).1 inferInstance c
  obtain ⟨x, hx⟩ := (ModuleCat.epi_iff_surjective
    ((cokernel.π ((normalizedSingularChainFunctor R).map P.hom)).f ((0 : ℕ) : ℤ))).1
    inferInstance ((C.iCycles _).hom y)
  exact ⟨x, cls0_eq_of_isCycleOfClass ⟨y, hx.symm, rfl⟩⟩

end AlgebraicTopology.ZeroChains

namespace AlgebraicTopology.ZeroChains

variable {R : Type} [CommRing R] {X Y : TopCat.{0}}

/-- Two linear maps out of `H_0(X, A; R)` that agree on the classes of points agree. -/
lemma rel_hom_ext {P : Arrow TopCat.{0}} {T : Type} [AddCommGroup T] [Module R T]
    {φ ψ : (relativeSingularHomologyFunctor R ((0 : ℕ) : ℤ)).obj P →ₗ[R] T}
    (h : ∀ p : P.right, φ ((cls0 P).hom (normalizedSimplexChain R _ (toSSetObj₀Equiv.symm p))) =
      ψ ((cls0 P).hom (normalizedSimplexChain R _ (toSSetObj₀Equiv.symm p)))) : φ = ψ := by
  have h1 : φ ∘ₗ (cls0 P).hom = ψ ∘ₗ (cls0 P).hom := by
    have := chains_hom_ext (R := R) (X := P.right) (n := 0) (T := ModuleCat.of R T)
      (f := ModuleCat.ofHom (φ ∘ₗ (cls0 P).hom)) (g := ModuleCat.ofHom (ψ ∘ₗ (cls0 P).hom))
      fun σ _ => by
        have e : σ = toSSetObj₀Equiv.symm (toSSetObj₀Equiv σ) := (Equiv.symm_apply_apply _ _).symm
        rw [e]
        exact h _
    exact congrArg ModuleCat.Hom.hom this
  ext c
  obtain ⟨x, rfl⟩ := cls0_surjective P c
  exact LinearMap.congr_fun h1 x

/-- `cls0` is natural for maps of pairs. -/
lemma relMap_cls0 {P P' : Arrow TopCat.{0}} (φ : P ⟶ P')
    (x : ((normalizedSingularChainFunctor R).obj P.right).X ((0 : ℕ) : ℤ)) :
    ((relativeSingularHomologyFunctor R ((0 : ℕ) : ℤ)).map φ).hom ((cls0 P).hom x) =
      (cls0 P').hom ((((normalizedSingularChainFunctor R).map φ.right).f _).hom x) := by
  let F := normalizedSingularChainFunctor R
  have hw : F.map P.hom ≫ F.map φ.right ≫ cokernel.π (F.map P'.hom) = 0 := by
    rw [← F.map_comp_assoc, ← Arrow.w φ, F.map_comp_assoc, cokernel.condition, comp_zero]
  let A : cokernel (F.map P.hom) ⟶ cokernel (F.map P'.hom) := cokernel.desc _ _ hw
  have hA : (cokernel.π (F.map P.hom)).f ((0 : ℕ) : ℤ) ≫ A.f _ =
      (F.map φ.right).f _ ≫ (cokernel.π (F.map P'.hom)).f _ := by
    rw [← HomologicalComplex.comp_f, cokernel.π_desc, HomologicalComplex.comp_f]
  refine (cls0_eq_of_isCycleOfClass ?_).symm
  have := IsCycleOfClass.map A (isCycleOfClass_cls0 P x)
  rw [← ModuleCat.comp_apply, hA, ModuleCat.comp_apply] at this
  exact this

/-- The chain of the `0`-simplex at `p`. -/
abbrev pt (X : TopCat.{0}) (p : X) : ((normalizedSingularChainFunctor R).obj X).X ((0 : ℕ) : ℤ) :=
  normalizedSimplexChain R X (toSSetObj₀Equiv.symm p)

lemma map_pt (f : X ⟶ Y) (p : X) :
    (((normalizedSingularChainFunctor R).map f).f ((0 : ℕ) : ℤ)).hom (pt X p) =
      pt (R := R) Y (f p) := by
  rw [chain_map]
  congr 1

lemma chiF_pt (T : Set X) (p : X) :
    (chiF (R := R) T).hom (pt X p) = T.indicator (fun _ => (1 : R)) p := by
  change (chi T).hom _ = _
  rw [chi_chain, val0_eq, Equiv.apply_symm_apply]

/-- The coefficient at a point `p` (zero unless `{p}` is clopen and off the subspace). -/
def coeffAt (P : Arrow TopCat.{0}) (p : P.right) :
    (relativeSingularHomologyFunctor R ((0 : ℕ) : ℤ)).obj P →ₗ[R] R :=
  open Classical in
  if h : IsClopen ({p} : Set P.right) ∧ P.hom ⁻¹' {p} = ∅ then
    (show (relativeSingularHomologyFunctor R ((0 : ℕ) : ℤ)).obj P ⟶ ModuleCat.of R R from
      coeffRel h.1 h.2).hom else 0

lemma coeffAt_eq {P : Arrow TopCat.{0}} {p : P.right}
    (h : IsClopen ({p} : Set P.right) ∧ P.hom ⁻¹' {p} = ∅)
    (c : (relativeSingularHomologyFunctor R ((0 : ℕ) : ℤ)).obj P) :
    coeffAt P p c = (coeffRel h.1 h.2).hom c := by
  unfold coeffAt
  split_ifs
  rfl

lemma coeffAt_cls0 {P : Arrow TopCat.{0}} {p : P.right}
    (h : IsClopen ({p} : Set P.right) ∧ P.hom ⁻¹' {p} = ∅)
    (x : ((normalizedSingularChainFunctor R).obj P.right).X ((0 : ℕ) : ℤ)) :
    coeffAt P p ((cls0 P).hom x) = (chiF {p}).hom x := by
  rw [coeffAt_eq h]
  exact coeffRel_apply h.1 h.2 x _ (isCycleOfClass_cls0 P x)

lemma coeffAt_map {P P' : Arrow TopCat.{0}} (φ : P ⟶ P') {p : P.right} {p' : P'.right}
    (h : IsClopen ({p} : Set P.right) ∧ P.hom ⁻¹' {p} = ∅)
    (h' : IsClopen ({p'} : Set P'.right) ∧ P'.hom ⁻¹' {p'} = ∅)
    (hpre : φ.right ⁻¹' {p'} = {p}) (c : (relativeSingularHomologyFunctor R ((0 : ℕ) : ℤ)).obj P) :
    coeffAt P' p' (((relativeSingularHomologyFunctor R ((0 : ℕ) : ℤ)).map φ).hom c) =
      coeffAt P p c := by
  rw [coeffAt_eq h, coeffAt_eq h']
  exact map_coeffRel h.1 h.2 h'.1 h'.2 φ hpre c

lemma cls0_pt_of_mem_range {P : Arrow TopCat.{0}} (q : P.right) (hq : q ∈ Set.range P.hom) :
    (cls0 P).hom (pt (R := R) P.right q) = 0 := by
  obtain ⟨a, rfl⟩ := hq
  have h2 : ((normalizedSingularChainFunctor R).map P.hom).f ((0 : ℕ) : ℤ) ≫
      (cokernel.π ((normalizedSingularChainFunctor R).map P.hom)).f _ = 0 := by
    rw [← HomologicalComplex.comp_f, cokernel.condition, HomologicalComplex.zero_f]
  have h3 : (cokernel.π ((normalizedSingularChainFunctor R).map P.hom)).f ((0 : ℕ) : ℤ)
      (pt (R := R) P.right (P.hom a)) = 0 := by
    rw [← map_pt, ← ModuleCat.comp_apply, h2]
    rfl
  refine cls0_eq_of_isCycleOfClass ?_
  rw [h3]
  exact ⟨0, map_zero _, map_zero _⟩

/-- A class of `H_0(X, A; R)` is the sum of its coefficients at the finitely many points `s` off
`A` times their classes. -/
lemma eq_sum_coeffAt {P : Arrow TopCat.{0}} (s : Finset P.right)
    (hs : ∀ p ∈ s, IsClopen ({p} : Set P.right) ∧ P.hom ⁻¹' {p} = ∅)
    (hcov : ∀ q, q ∉ s → q ∈ Set.range P.hom)
    (c : (relativeSingularHomologyFunctor R ((0 : ℕ) : ℤ)).obj P) :
    c = ∑ p ∈ s, coeffAt P p c • (cls0 P).hom (pt P.right p) := by
  classical
  have key := rel_hom_ext (P := P) (φ := LinearMap.id)
    (ψ := ∑ p ∈ s, (coeffAt P p).smulRight ((cls0 P).hom (pt (R := R) P.right p))) fun q => by
      have hc : ∀ p ∈ s, coeffAt P p ((cls0 P).hom (pt (R := R) P.right q)) =
          if q = p then 1 else 0 := fun p hp => by
        rw [coeffAt_cls0 (hs p hp), chiF_pt]
        simp only [Set.indicator_apply, Set.mem_singleton_iff]
      simp only [LinearMap.id_apply, LinearMap.sum_apply, LinearMap.smulRight_apply]
      rw [Finset.sum_congr rfl fun p hp => by rw [hc p hp]]
      simp only [ite_smul, one_smul, zero_smul, Finset.sum_ite_eq]
      split_ifs with hq
      · rfl
      · exact cls0_pt_of_mem_range q (hcov q hq)
  exact (LinearMap.congr_fun key c).trans (by simp)

/-- Classes of `H_0(X, A; R)` with the same coefficients at the points `s` off `A` agree. -/
lemma ext_coeffAt {P : Arrow TopCat.{0}} (s : Finset P.right)
    (hs : ∀ p ∈ s, IsClopen ({p} : Set P.right) ∧ P.hom ⁻¹' {p} = ∅)
    (hcov : ∀ q, q ∉ s → q ∈ Set.range P.hom)
    {c c' : (relativeSingularHomologyFunctor R ((0 : ℕ) : ℤ)).obj P}
    (h : ∀ p ∈ s, coeffAt P p c = coeffAt P p c') : c = c' := by
  rw [eq_sum_coeffAt s hs hcov c, eq_sum_coeffAt s hs hcov c']
  exact Finset.sum_congr rfl fun p hp => by rw [h p hp]

end AlgebraicTopology.ZeroChains

end

noncomputable section

open Simplicial TopCat

namespace AlgebraicTopology.BorelMooreExhaustion

open TopCat ZeroChains

variable {R : Type} [CommRing R]

/-- Classes of `H_0(X, A; R)` with a single point `x` off `A`: `r ↦ r • [x]` is bijective. -/
lemma bijective_toSpanSingleton_cls0 {P : Arrow TopCat.{0}} (x : P.right)
    (hx : IsClopen ({x} : Set P.right) ∧ P.hom ⁻¹' {x} = ∅)
    (hcov : ∀ q, q ≠ x → q ∈ Set.range P.hom) :
    Function.Bijective (LinearMap.toSpanSingleton R _ ((cls0 P).hom (pt (R := R) P.right x))) := by
  have h1 : coeffAt P x ((cls0 P).hom (pt (R := R) P.right x)) = 1 := by
    rw [coeffAt_cls0 hx, chiF_pt, Set.indicator_of_mem (Set.mem_singleton x)]
  refine ⟨fun r r' h => ?_, fun c => ⟨coeffAt P x c, ?_⟩⟩
  · have := congrArg (coeffAt P x) h
    simpa only [LinearMap.toSpanSingleton_apply, map_smul, h1, smul_eq_mul, mul_one] using this
  · rw [LinearMap.toSpanSingleton_apply]
    refine (eq_sum_coeffAt {x} (fun p hp => by rw [Finset.mem_singleton.1 hp]; exact hx)
      (fun q hq => hcov q (by simpa using hq)) c).trans ?_ |>.symm
    rw [Finset.sum_singleton]

lemma isClopen_coe_singleton' {Y : TopCat.{0}} [DiscreteTopology Y] [Finite Y] (y : Y) :
    IsClopen ({(y : OnePoint Y)} : Set (OnePoint Y)) := by
  rw [← Set.image_singleton]
  exact ⟨OnePoint.isClosed_image_coe.2 ⟨isClosed_discrete _, isCompact_singleton⟩,
    OnePoint.isOpen_image_coe.2 (isOpen_discrete _)⟩

end AlgebraicTopology.BorelMooreExhaustion

namespace AlgebraicTopology.BorelMooreExhaustion

open TopCat ZeroChains

variable (R : Type) [CommRing R]

/-- The point `0` of the stage `[0, n]`. -/
def natPt0 (n : ℕ) : of (natStage n) := ⟨0, Nat.zero_le n⟩

/-- The class `[0] ∈ H^BM_0([0, n]) = H_0([0, n]⁺, ∞; R)` of the point `0`. -/
def natPtClass (n : ℕ) : onePointBorelMoore R (of (natStage n)) 0 :=
  (cls0 (pair (of (OnePoint (of (natStage n)))) {OnePoint.infty})).hom
    (pt _ ((natPt0 n : of (natStage n)) : OnePoint (of (natStage n))))

lemma natCollapse_natPt0 {n n' : ℕ} :
    natCollapse n n' (natPt0 n') = ((natPt0 n : of (natStage n)) : OnePoint (of (natStage n))) :=
  dif_pos (Nat.zero_le n)

/-- `ℂ^0` is a point. -/
abbrev uniqueComplexZero : Unique (EuclideanSpace ℂ (Fin 0)) :=
  ⟨⟨0⟩, fun _ => Subsingleton.elim _ _⟩

attribute [local instance] uniqueComplexZero

open scoped Manifold ContDiff in
/-- Every map from `ℂ^0` to a complex manifold of dimension `0` is an immersion. -/
lemma isImmersionAt_point {X : Type*} [TopologicalSpace X]
    [ChartedSpace (EuclideanSpace ℂ (Fin 0)) X]
    [IsManifold 𝓘(ℂ, EuclideanSpace ℂ (Fin 0)) ω X] (f : EuclideanSpace ℂ (Fin 0) → X) :
    Manifold.IsImmersionAt 𝓘(ℂ, EuclideanSpace ℂ (Fin 0)) 𝓘(ℂ, EuclideanSpace ℂ (Fin 0)) ω f 0 :=
  Manifold.IsImmersionAt.mk_of_continuousAt (F := EuclideanSpace ℂ (Fin 0))
    continuous_of_discreteTopology.continuousAt
    { toFun := Prod.fst, invFun := fun v => (v, 0), left_inv := fun _ => Subsingleton.elim _ _,
      right_inv := fun _ => rfl, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    (chartAt _ 0) (chartAt _ (f 0)) (mem_chart_source _ _) (mem_chart_source _ _)
    (IsManifold.chart_mem_maximalAtlas _) (IsManifold.chart_mem_maximalAtlas _)
    fun _ _ => Subsingleton.elim _ _

open scoped Manifold ContDiff in
/-- The complex orientation of a point is the class of the point. -/
theorem isComplexOrientationAt_zero_iff {R : Type} [CommRing R] {X : TopCat.{0}}
    [DiscreteTopology X] [ChartedSpace (EuclideanSpace ℂ (Fin 0)) X]
    [IsManifold 𝓘(ℂ, EuclideanSpace ℂ (Fin 0)) ω X] (Y : Set X) (y : Y)
    (o : (relativeSingularHomologyFunctor R ((0 : ℕ) : ℤ)).obj (pair (of Y) {y}ᶜ)) :
    ComplementaryLemmas.IsComplexOrientationAt R 0 Y y 0 o ↔
      o = (cls0 (pair (of Y) {y}ᶜ)).hom (pt (of Y) y) := by
  have hpt : ∀ τ : C(stdSimplex ℝ (Fin (0 + 1)), Y), (∀ t, τ t = y) →
      (toSSetObjEquiv (of Y) (.op (.mk 0))).symm τ = toSSetObj₀Equiv.symm (y : of Y) := fun τ hτ =>
    simplex0_ext (X := of Y) <| by
      rw [val0_eq (toSSetObj₀Equiv.symm _), Equiv.apply_symm_apply]
      exact (congrArg (fun f : C(stdSimplex ℝ (Fin (0 + 1)), Y) => f (stdSimplex.vertex 0))
        (Equiv.apply_symm_apply (toSSetObjEquiv (of Y) (.op (.mk 0))) τ)).trans (hτ _)
  constructor
  · rintro ⟨d, h, ψ, τ, hy, -, -, hτ, ho⟩
    obtain rfl : d = 0 := by omega
    rw [hpt τ fun t => ψ.injOn (hτ t).1 hy (Subsingleton.elim _ _)] at ho
    exact (cls0_eq_of_isCycleOfClass (P := pair (of Y) {y}ᶜ) ho).symm
  · rintro rfl
    refine ⟨0, rfl, .const (isOpen_discrete {y}) (isOpen_discrete {0}), .const _ y,
      Set.mem_singleton y, rfl, isImmersionAt_point _, fun t => ⟨Set.mem_singleton y,
        fun j => j.elim0⟩, ?_⟩
    rw [hpt _ fun _ => rfl]
    exact isCycleOfClass_cls0 (pair (of Y) {y}ᶜ) _

end AlgebraicTopology.BorelMooreExhaustion

namespace AlgebraicTopology.BorelMooreExhaustion

open TopCat ZeroChains

variable (R : Type) [CommRing R]

lemma relMap_pairRestrict_cls0 {X : TopCat.{0}} {A B : Set X} (h : A ⊆ B)
    (x : ((normalizedSingularChainFunctor R).obj X).X ((0 : ℕ) : ℤ)) :
    ((relativeSingularHomologyFunctor R ((0 : ℕ) : ℤ)).map (pairRestrict X h)).hom
      ((cls0 (pair X A)).hom x) = (cls0 (pair X B)).hom x := by
  refine (relMap_cls0 (R := R) (pairRestrict X h) x).trans ?_
  exact congrArg (cls0 (pair X B)).hom (congrArg (fun f : (normalizedSingularChainFunctor R).obj X
    ⟶ (normalizedSingularChainFunctor R).obj X => (f.f ((0 : ℕ) : ℤ)).hom x)
      ((normalizedSingularChainFunctor R).map_id X))

/-- The stage `[0, n] × ℝ ⊆ ℕ × ℝ`. -/
abbrev lineStage (n : ℕ) : Set (of (ℕ × ℝ)) := {p | p.1 ≤ n}

/-- The projection `[0, n] × ℝ → [0, n]`. -/
def lineProj (n : ℕ) : of (lineStage n) ⟶ of (natStage n) :=
  ofHom ⟨fun p => ⟨p.1.1, p.2⟩, (continuous_fst.comp continuous_subtype_val).subtype_mk _⟩

/-- The stage `[0, n] × ℝ` is a trivial bundle of lines over `[0, n]`. -/
def lineTrivialization (n : ℕ) : lineStage n ≃ₜ natStage n × (({0} : Set ℕ) → ℝ) where
  toFun p := (⟨p.1.1, p.2⟩, fun _ => p.1.2)
  invFun q := ⟨(q.1.1, q.2 ⟨0, rfl⟩), q.1.2⟩
  left_inv _ := rfl
  right_inv q := Prod.ext rfl (funext fun i => congrArg q.2 (Subsingleton.elim _ i))
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The `0`-chain `Σ_{y ≤ n} [y]` of `[0, n]`. -/
def natSum (n : ℕ) : ((normalizedSingularChainFunctor R).obj (of (natStage n))).X ((0 : ℕ) : ℤ) :=
  letI := Fintype.ofFinite (of (natStage n))
  ∑ y : of (natStage n), pt _ y

lemma chiF_natSum (n : ℕ) (x : of (natStage n)) :
    (chiF (R := R) ({x} : Set (of (natStage n)))).hom (natSum R n) = 1 := by
  rw [natSum, map_sum, Finset.sum_congr rfl fun y _ => chiF_pt (R := R) ({x} : Set _) y]
  simp only [Set.indicator_apply, Set.mem_singleton_iff, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]

lemma natOrientation_bijective (n : ℕ) (x : of (natStage n))
    (h : ((⊤ : TopologicalSpace.Opens (of (natStage n))) : Set (of (natStage n)))ᶜ ⊆ {x}ᶜ) :
    Function.Bijective (LinearMap.toSpanSingleton R _
      (((relativeSingularHomologyFunctor R ((0 : ℕ) : ℤ)).map (pairRestrict _ h)).hom
        ((cls0 (pair (of (natStage n))
          ((⊤ : TopologicalSpace.Opens (of (natStage n))) : Set (of (natStage n)))ᶜ)).hom
          (natSum R n)))) := by
  have hx : IsClopen ({x} : Set (of (natStage n))) ∧
      (pair (of (natStage n)) {x}ᶜ).hom ⁻¹' {x} = ∅ :=
    ⟨isClopen_discrete _, Set.eq_empty_iff_forall_notMem.2 fun q hq => q.2 hq⟩
  have e : (cls0 (pair (of (natStage n)) {x}ᶜ)).hom (natSum R n) =
      (cls0 (pair (of (natStage n)) {x}ᶜ)).hom (pt (of (natStage n)) x) := by
    refine ext_coeffAt (R := R) (P := pair (of (natStage n)) {x}ᶜ) {x}
      (fun p hp => by rw [Finset.mem_singleton.1 hp]; exact hx)
      (fun q hq => ⟨⟨q, Set.mem_compl_singleton_iff.2 fun e => hq (Finset.mem_singleton.2 e)⟩,
        rfl⟩) fun p hp => ?_
    rw [Finset.mem_singleton.1 hp]
    erw [coeffAt_cls0 hx, coeffAt_cls0 hx, chiF_natSum, chiF_pt]
    exact (Set.indicator_of_mem (Set.mem_singleton x) (fun _ => (1 : R))).symm
  have e' := (relMap_pairRestrict_cls0 R h (natSum R n)).trans e
  have hb := bijective_toSpanSingleton_cls0 (R := R) (P := pair (of (natStage n)) {x}ᶜ) x hx
    (fun q hq => ⟨⟨q, hq⟩, rfl⟩)
  erw [← e'] at hb
  exact hb

/-- The `+1` orientation of `[0, n]` in dimension `0`: the class `Σ_{y ≤ n} [y]`. -/
def natOrientation (n : ℕ) : ROrientation R (of (natStage n)) 0 where
  cover := {⊤}
  isCover _ := ⟨⊤, rfl, trivial⟩
  cls U _ := (cls0 (pair (of (natStage n)) (U : Set (of (natStage n)))ᶜ)).hom (natSum R n)
  isFundamental := by
    intro U hU x _
    obtain rfl : U = ⊤ := hU
    exact natOrientation_bijective R n x _
  compat U V hU hV _ := by
    obtain rfl : U = ⊤ := hU
    obtain rfl : V = ⊤ := hV
    rfl

end AlgebraicTopology.BorelMooreExhaustion

namespace AlgebraicTopology.BorelMooreExhaustion

open TopCat ZeroChains

variable (R : Type) [CommRing R]

/-- The inclusion `[0, n] → [0, n]⁺`. -/
abbrev natCoe (n : ℕ) : of (natStage n) ⟶ of (OnePoint (of (natStage n))) :=
  ofHom ⟨(↑), OnePoint.continuous_coe⟩

/-- The Borel–Moore fundamental chain `Σ_{y ≤ n} [y]` of `[0, n]` on `[0, n]⁺`. -/
def natFundChain (n : ℕ) :
    ((normalizedSingularChainFunctor R).obj (of (OnePoint (of (natStage n))))).X ((0 : ℕ) : ℤ) :=
  (((normalizedSingularChainFunctor R).map (natCoe n)).f _).hom (natSum R n)

lemma chiF_map_apply {X Y : TopCat.{0}} (h : X ⟶ Y) (T : Set Y)
    (x : ((normalizedSingularChainFunctor R).obj X).X ((0 : ℕ) : ℤ)) :
    (chiF (R := R) T).hom ((((normalizedSingularChainFunctor R).map h).f _).hom x) =
      (chiF (h ⁻¹' T)).hom x :=
  congrArg (fun f => f.hom x) (map_chi h T)

lemma natCoe_preimage (n : ℕ) (y : of (natStage n)) :
    (natCoe n) ⁻¹' {(y : OnePoint (of (natStage n)))} = {y} :=
  Set.ext fun _ => OnePoint.coe_eq_coe

lemma chiF_natFundChain (n : ℕ) (y : of (natStage n)) :
    (chiF (R := R) (X := of (OnePoint (of (natStage n))))
      {(y : OnePoint (of (natStage n)))}).hom (natFundChain R n) = 1 := by
  rw [natFundChain, chiF_map_apply, natCoe_preimage, chiF_natSum]

lemma natCollapse_preimage {n n' : ℕ} (h : n ≤ n') (y : of (natStage n)) :
    ((discreteCollapse (natCollapse n n')).right : of (OnePoint (of (natStage n'))) ⟶ _) ⁻¹'
      {(y : OnePoint (of (natStage n)))} =
      {((⟨y.1, y.2.trans h⟩ : of (natStage n')) : OnePoint (of (natStage n')))} := by
  ext x
  induction x using OnePoint.rec with
  | infty => exact iff_of_false (OnePoint.infty_ne_coe _) (OnePoint.infty_ne_coe _)
  | coe z =>
    change natCollapse n n' z = _ ↔ (z : OnePoint (of (natStage n'))) = _
    rw [OnePoint.coe_eq_coe]
    unfold natCollapse
    split_ifs with hz
    · rw [OnePoint.coe_eq_coe]
      simp only [Subtype.ext_iff]
    · refine iff_of_false (OnePoint.infty_ne_coe _) fun e => hz ?_
      rw [e]
      exact y.2

lemma natCoeff_hs (n : ℕ) (y : of (natStage n)) :
    IsClopen ({(y : OnePoint (of (natStage n)))} : Set (OnePoint (of (natStage n)))) ∧
      (pair (of (OnePoint (of (natStage n)))) {OnePoint.infty}).hom ⁻¹'
        {(y : OnePoint (of (natStage n)))} = ∅ :=
  ⟨isClopen_coe_singleton' y, Set.eq_empty_iff_forall_notMem.2 fun x hx =>
    OnePoint.infty_ne_coe y ((Set.mem_singleton_iff.1 x.2).symm.trans hx)⟩

/-- Classes of `H^BM_0([0, n])` are determined by their coefficients at the points of `[0, n]`. -/
lemma natStage_ext (n : ℕ) {c c' : onePointBorelMoore R (of (natStage n)) 0}
    (h : ∀ y : of (natStage n),
      coeffAt (pair (of (OnePoint (of (natStage n)))) {OnePoint.infty}) (y : OnePoint _) c =
      coeffAt (pair (of (OnePoint (of (natStage n)))) {OnePoint.infty}) (y : OnePoint _) c') :
    c = c' := by
  let := Fintype.ofFinite (of (natStage n))
  refine ext_coeffAt (R := R) (P := pair (of (OnePoint (of (natStage n)))) {OnePoint.infty})
    (Finset.univ.map ⟨((↑) : of (natStage n) → OnePoint (of (natStage n))),
      OnePoint.coe_injective⟩) (fun p hp => ?_) (fun q hq => ?_) fun p hp => ?_
  · obtain ⟨y, -, rfl⟩ := Finset.mem_map.1 hp
    exact natCoeff_hs n y
  · induction q using OnePoint.rec with
    | infty => exact ⟨⟨_, rfl⟩, rfl⟩
    | coe y => exact (hq (Finset.mem_map.2 ⟨y, Finset.mem_univ _, rfl⟩)).elim
  · obtain ⟨y, -, rfl⟩ := Finset.mem_map.1 hp
    exact h y

/-- The Borel–Moore fundamental class `[Σ_{y ≤ n} y] ∈ H^BM_0([0, n])`. -/
def natFundClass (n : ℕ) : onePointBorelMoore R (of (natStage n)) 0 :=
  (cls0 (pair (of (OnePoint (of (natStage n)))) {OnePoint.infty})).hom (natFundChain R n)

end AlgebraicTopology.BorelMooreExhaustion

namespace AlgebraicTopology.BorelMooreExhaustion

open TopCat ZeroChains

variable (R : Type) [CommRing R]

variable {R}

/-- The identity cast `C_p = C_p`. -/
lemma XIsoOfEq_self_apply (C : ChainComplex (ModuleCat.{0} R) ℤ) {p : ℤ} (h : p = p)
    (x : C.X p) : (C.XIsoOfEq h).hom.hom x = x := by
  rw [HomologicalComplex.XIsoOfEq_rfl]
  rfl

/-- A point `y ∈ K` of a discrete `Y` is clopen and off `Y - K`. -/
lemma pair_compl_hs {Y : TopCat.{0}} [DiscreteTopology Y] (K : Set Y) {y : Y} (hy : y ∈ K) :
    IsClopen ({y} : Set Y) ∧ (pair Y Kᶜ).hom ⁻¹' {y} = ∅ :=
  ⟨isClopen_discrete _, Set.eq_empty_iff_forall_notMem.2 fun q hq => q.2 (by
    have e : q.1 = y := hq
    rw [e]
    exact hy)⟩

/-- A point `y ∈ K` of a finite discrete `Y` is clopen in `Y⁺` and off `Y⁺ - K`. -/
lemma onePoint_compl_hs {Y : TopCat.{0}} [DiscreteTopology Y] [Finite Y] (K : Set Y) {y : Y}
    (hy : y ∈ K) : IsClopen ({(y : OnePoint Y)} : Set (OnePoint Y)) ∧
      (pair (of (OnePoint Y)) (((↑) : Y → OnePoint Y) '' K)ᶜ).hom ⁻¹' {(y : OnePoint Y)} = ∅ :=
  ⟨isClopen_coe_singleton' y, Set.eq_empty_iff_forall_notMem.2 fun q hq => q.2 (by
    have e : q.1 = (y : OnePoint Y) := hq
    rw [e]
    exact ⟨y, hy, rfl⟩)⟩

/-- A point `y` of a finite discrete `Y` is clopen in `Y⁺` and off `∞`. -/
lemma onePoint_infty_hs {Y : TopCat.{0}} [DiscreteTopology Y] [Finite Y] (y : Y) :
    IsClopen ({(y : OnePoint Y)} : Set (OnePoint Y)) ∧
      (pair (of (OnePoint Y)) {OnePoint.infty}).hom ⁻¹' {(y : OnePoint Y)} = ∅ :=
  ⟨isClopen_coe_singleton' y, Set.eq_empty_iff_forall_notMem.2 fun x hx =>
    OnePoint.infty_ne_coe y ((Set.mem_singleton_iff.1 x.2).symm.trans hx)⟩

lemma coe_preimage_singleton {Y : TopCat.{0}} (y : Y) :
    (ofHom ⟨((↑) : Y → OnePoint Y), OnePoint.continuous_coe⟩ : Y ⟶ of (OnePoint Y)) ⁻¹'
      {(y : OnePoint Y)} = {y} :=
  Set.ext fun _ => OnePoint.coe_eq_coe

/-- The coefficient at `y ∈ K` is preserved by `(Y, Y - K) → (Y⁺, Y⁺ - K)`. -/
lemma coeffAt_onePointOpenPairMap {Y : TopCat.{0}} [DiscreteTopology Y] [Finite Y] (K : Set Y)
    {y : Y} (hy : y ∈ K)
    (w : (relativeSingularHomologyFunctor R ((0 : ℕ) : ℤ)).obj (pair Y Kᶜ)) :
    coeffAt (pair (of (OnePoint Y)) (((↑) : Y → OnePoint Y) '' K)ᶜ) (y : OnePoint Y)
      (((relativeSingularHomologyFunctor R ((0 : ℕ) : ℤ)).map (onePointOpenPairMap Y K)).hom w) =
      coeffAt (pair Y Kᶜ) y w :=
  coeffAt_map _ (pair_compl_hs K hy) (onePoint_compl_hs K hy) (coe_preimage_singleton y) w

/-- The coefficient at `y ∈ K` is preserved by `(Y⁺, ∞) → (Y⁺, Y⁺ - K)`. -/
lemma coeffAt_pairRestrict_infty {Y : TopCat.{0}} [DiscreteTopology Y] [Finite Y] (K : Set Y)
    {y : Y} (hy : y ∈ K) (h : {OnePoint.infty} ⊆ (((↑) : Y → OnePoint Y) '' K)ᶜ)
    (c : (relativeSingularHomologyFunctor R ((0 : ℕ) : ℤ)).obj
      (pair (of (OnePoint Y)) {OnePoint.infty})) :
    coeffAt (pair (of (OnePoint Y)) (((↑) : Y → OnePoint Y) '' K)ᶜ) (y : OnePoint Y)
      (((relativeSingularHomologyFunctor R ((0 : ℕ) : ℤ)).map (pairRestrict _ h)).hom c) =
      coeffAt (pair (of (OnePoint Y)) {OnePoint.infty}) (y : OnePoint Y) c :=
  coeffAt_map _ (onePoint_infty_hs y) (onePoint_compl_hs K hy) (Set.ext fun _ => Iff.rfl) c

/-- The coefficient at `y ∈ K` of the class of `ζ ∩ ν` in `H_0(Y, Y - K)` is `ζ[y] · ν(y)`. -/
lemma coeffAt_cap_zero {Y : TopCat.{0}} [DiscreteTopology Y] (K : Set Y) {y : Y} (hy : y ∈ K)
    (ζ : ((normalizedSingularChainFunctor R).obj Y).X (0 : ℕ) →ₗ[R] R)
    (ν : ((normalizedSingularChainFunctor R).obj Y).X ((0 + 0 : ℕ) : ℤ))
    (w : (relativeSingularHomologyFunctor R ((0 : ℕ) : ℤ)).obj (pair Y Kᶜ))
    (hw : IsCycleOfClass ((cokernel.π ((normalizedSingularChainFunctor R).map
      (pair Y Kᶜ).hom)).f _ (TensorProduct.rid R ((normalizedSingularChains R Y).X (0 : ℕ))
        (singularCapProduct R Y (ModuleCat.of R R) 0 0 ζ ν))) w) :
    coeffAt (pair Y Kᶜ) y w = ζ (pt Y y) * (chiF {y}).hom ν := by
  refine ((coeffAt_eq (P := pair Y Kᶜ) (p := y) (pair_compl_hs K hy) w).trans
    (coeffRel_apply _ _ _ _ hw)).trans ?_
  exact chi_rid_cap_zero y ζ ν

/-- The coefficient at `y ∈ K` of the class in `H_0(Y⁺, Y⁺ - K)` of the image of a chain `ν`. -/
lemma coeffAt_coe_chain {Y : TopCat.{0}} [DiscreteTopology Y] [Finite Y] (K : Set Y) {y : Y}
    (hy : y ∈ K) (ν : ((normalizedSingularChainFunctor R).obj Y).X ((0 : ℕ) : ℤ))
    (c : (relativeSingularHomologyFunctor R ((0 : ℕ) : ℤ)).obj
      (pair (of (OnePoint Y)) (((↑) : Y → OnePoint Y) '' K)ᶜ))
    (hc : IsCycleOfClass ((cokernel.π ((normalizedSingularChainFunctor R).map
      (pair (of (OnePoint Y)) (((↑) : Y → OnePoint Y) '' K)ᶜ).hom)).f _
      ((((normalizedSingularChainFunctor R).map
        (ofHom ⟨((↑) : Y → OnePoint Y), OnePoint.continuous_coe⟩)).f _).hom ν)) c) :
    coeffAt (pair (of (OnePoint Y)) (((↑) : Y → OnePoint Y) '' K)ᶜ) (y : OnePoint Y) c =
      (chiF {y}).hom ν := by
  refine ((coeffAt_eq (P := pair (of (OnePoint Y)) (((↑) : Y → OnePoint Y) '' K)ᶜ)
    (p := (y : OnePoint Y)) (onePoint_compl_hs K hy) c).trans (coeffRel_apply _ _ _ _ hc)).trans ?_
  exact (chiF_map_apply (R := R) (ofHom ⟨((↑) : Y → OnePoint Y), OnePoint.continuous_coe⟩)
    {(y : OnePoint Y)} ν).trans
      (congrArg (fun T => (chiF (R := R) T).hom ν) (coe_preimage_singleton y))

end AlgebraicTopology.BorelMooreExhaustion

namespace AlgebraicTopology.BorelMooreExhaustion

open TopCat ZeroChains

variable (R : Type) [CommRing R]

lemma lineFundChain_isCycleOfClass_top (n : ℕ) : IsCycleOfClass
    ((cokernel.π ((normalizedSingularChainFunctor R).map (pair (of (OnePoint (of (natStage n))))
      (((↑) : of (natStage n) → OnePoint (of (natStage n))) ''
        ((⊤ : TopologicalSpace.Opens (of (natStage n))) : Set (of (natStage n))))ᶜ).hom)).f
        ((0 : ℕ) : ℤ) (natFundChain R n))
    (((relativeSingularHomologyFunctor R ((0 : ℕ) : ℤ)).map
      (onePointOpenPairMap (of (natStage n))
        ((⊤ : TopologicalSpace.Opens (of (natStage n))) : Set (of (natStage n))))).hom
        ((cls0 (pair (of (natStage n))
          ((⊤ : TopologicalSpace.Opens (of (natStage n))) : Set (of (natStage n)))ᶜ)).hom
          (natSum R n))) := by
  have h := relMap_cls0 (R := R) (onePointOpenPairMap (of (natStage n))
    ((⊤ : TopologicalSpace.Opens (of (natStage n))) : Set (of (natStage n)))) (natSum R n)
  have hr : (onePointOpenPairMap (of (natStage n))
    ((⊤ : TopologicalSpace.Opens (of (natStage n))) : Set (of (natStage n)))).right = natCoe n :=
    rfl
  rw [hr] at h
  have h1 := isCycleOfClass_cls0 (R := R) (pair (of (OnePoint (of (natStage n))))
      (((↑) : of (natStage n) → OnePoint (of (natStage n))) ''
        ((⊤ : TopologicalSpace.Opens (of (natStage n))) : Set (of (natStage n))))ᶜ)
      (natFundChain R n)
  unfold natFundChain at h1
  erw [h]
  exact h1

/-- The class of the `+1` fundamental chain on `(Y⁺, Y⁺ - K)`. -/
lemma natFundChain_isCycleOfClass_restrict (n : ℕ) (K : Set (of (natStage n)))
    (h : {OnePoint.infty} ⊆ (((↑) : of (natStage n) → OnePoint (of (natStage n))) '' K)ᶜ) :
    IsCycleOfClass ((cokernel.π ((normalizedSingularChainFunctor R).map
      (pair (of (OnePoint (of (natStage n)))) (((↑) : of (natStage n) → _) '' K)ᶜ).hom)).f _
        (natFundChain R n))
      (((relativeSingularHomologyFunctor R ((0 : ℕ) : ℤ)).map (pairRestrict _ h)).hom
        (natFundClass R n)) := by
  rw [natFundClass, relMap_pairRestrict_cls0]
  exact isCycleOfClass_cls0 _ _

end AlgebraicTopology.BorelMooreExhaustion

namespace AlgebraicTopology.BorelMooreExhaustion

open TopCat ZeroChains

/-- `[0, 0] = {0}`. -/
lemma natStage_zero_eq (y : of (natStage 0)) : y = natPt0 0 :=
  Subtype.ext (Nat.le_zero.1 y.2)

/-- The identity cast `H_p = H_p`. -/
lemma castHom_self_apply {R : Type} [CommRing R] (C : ChainComplex (ModuleCat.{0} R) ℤ) {p : ℤ}
    (h : p = p) (x : C.homology p) : (castHom C h).hom x = x := by
  simp only [castHom, eqToHom_refl, ModuleCat.id_apply]

variable {R : Type} [Field R]

end AlgebraicTopology.BorelMooreExhaustion

end

noncomputable section

namespace CategoryTheory.ShriekSheafFormalism.DiscreteSheaves

open CategoryTheory.ShriekSheafFormalism

/-- Sheaves of `ℚ`-vector spaces on the discrete space `X` (families `(M_x)_{x ∈ X}`, indexed
through `ULift` so that objects and morphisms live in one universe). -/
abbrev Sh (X : Type) : Type 1 := Discrete (ULift.{1} X) ⥤ ModuleCat.{0} ℚ

/-- The map of index categories induced by `f : X → Y`. -/
def pullIdx {X Y : Type} (f : X → Y) : Discrete (ULift.{1} X) ⥤ Discrete (ULift.{1} Y) :=
  Discrete.functor fun x => ⟨⟨f x.down⟩⟩

/-- `f^*M = M ∘ f`. -/
abbrev shPull {X Y : Type} (f : X → Y) : Sh Y ⥤ Sh X :=
  (Functor.whiskeringLeft _ _ _).obj (pullIdx f)

/-- `(f_!M)_y = ⊕_{f x = y} M_x`. -/
def shPush {X Y : Type} (f : X → Y) : Sh X ⥤ Sh Y where
  obj M := Discrete.functor fun y => ∐ fun x : {x : X // f x = y.down} => M.obj ⟨⟨x.1⟩⟩
  map α := Discrete.natTrans fun y => Limits.Sigma.map fun x => α.app ⟨⟨x.1⟩⟩
  map_id M := by
    ext y : 2
    exact Sigma.hom_ext _ _ fun x => by simp
  map_comp α β := by
    ext y : 2
    exact Sigma.hom_ext _ _ fun x => by simp

/-- The identity shift (only the heart of `D(X)` is modelled). -/
def trivialShift (X : Type) : ShiftMkCore (Sh X) ℤ where
  F _ := 𝟭 _
  zero := Iso.refl _
  add _ _ := (Functor.leftUnitor _).symm
  assoc_hom_app _ _ _ _ := by simp
  zero_add_hom_app _ _ := by simp
  add_zero_hom_app _ _ := by simp

/-- `(𝟙_! M)_y = ⊕_{x = y} M_x ≅ M_y`. -/
def pushIdIso {X : Type} (M : Sh X) (y : X) :
    ∐ (fun x : {x : X // x = y} => M.obj ⟨⟨x.1⟩⟩) ≅ M.obj ⟨⟨y⟩⟩ where
  hom := Sigma.desc fun x => M.map (Discrete.eqToHom (ULift.ext _ _ x.2))
  inv := Sigma.ι (fun x : {x : X // x = y} => M.obj ⟨⟨x.1⟩⟩) ⟨y, rfl⟩
  hom_inv_id := by
    refine Sigma.hom_ext _ _ fun ⟨x, hx⟩ => ?_
    subst hx
    rw [Sigma.ι_desc_assoc, show Discrete.eqToHom _ = 𝟙 _ from Subsingleton.elim _ _, M.map_id,
      Category.id_comp, Category.comp_id]
  inv_hom_id := by
    rw [Sigma.ι_desc, show Discrete.eqToHom _ = 𝟙 _ from Subsingleton.elim _ _, M.map_id]

lemma pushIdIso_inv_naturality {X : Type} {M N : Sh X} (α : M ⟶ N) (y : X) :
    α.app ⟨⟨y⟩⟩ ≫ (pushIdIso N y).inv =
      (pushIdIso M y).inv ≫ ((shPush fun x : X => x).map α).app ⟨⟨y⟩⟩ := by
  simp only [pushIdIso, shPush, Discrete.natTrans_app]
  exact (Sigma.ι_map (fun x : {x : X // x = y} => α.app ⟨⟨x.1⟩⟩) ⟨y, rfl⟩).symm

/-- The sheaf formalism of sheaves of `ℚ`-vector spaces on discrete spaces. -/
def shModel : ShriekSheafFormalism.{1} (Type) where
  D X := Sh X
  hasShift X := hasShiftMk _ _ (trivialShift X)
  pull f := shPull fun x => f x
  pushShriek f := shPush fun x => f x
  pullId X := NatIso.ofComponents (fun M => Discrete.natIso fun _ => Iso.refl _)
  pullComp f g := NatIso.ofComponents (fun M => Discrete.natIso fun _ => Iso.refl _)
  pushShriekId X := (NatIso.ofComponents
    (fun M => Discrete.natIso fun y => (pushIdIso M y.as.down).symm)
    (fun α => by
      ext y : 2
      exact pushIdIso_inv_naturality α y.as.down)).symm

/-- `D(X)`, the sheaves of `ℚ`-vector spaces on `X`, is abelian. -/
instance (X : Type) : Abelian (shModel.D X) := inferInstanceAs (Abelian (Sh X))

lemma isZero_sh_iff {X : Type} (M : shModel.D X) : IsZero M ↔ ∀ x : X, IsZero (M.obj ⟨⟨x⟩⟩) :=
  (show IsZero M ↔ IsZero (C := Sh X) M from Iff.rfl).trans
    ((Functor.isZero_iff (M : Sh X)).trans ⟨fun h _ => h _, fun h x => h x.as.down⟩)

/-- The stalk of `M` at `x` is zero iff its value at `x` is. -/
lemma isZero_stalk_iff {X : Type} (M : shModel.D X) (x : X) :
    IsZero ((shModel.pull (TypeCat.ofHom fun _ : PUnit.{1} => x)).obj M) ↔
      IsZero (M.obj ⟨⟨x⟩⟩) := by
  rw [isZero_sh_iff]
  exact ⟨fun h => h PUnit.unit, fun h _ => h⟩

/-- The constant sheaf `ℚ` on `Z` extended by zero. -/
def skyscraper {X : Type} (Z : Set X) : shModel.D X :=
  (Discrete.functor fun x => ModuleCat.of ℚ (PLift (x.down ∈ Z) → ℚ) : Sh X)

lemma isZero_skyscraper_iff {X : Type} (Z : Set X) (x : X) :
    IsZero ((skyscraper Z).obj ⟨⟨x⟩⟩) ↔ x ∉ Z := by
  change IsZero (ModuleCat.of ℚ (PLift (x ∈ Z) → ℚ)) ↔ _
  rw [ModuleCat.isZero_of_iff_subsingleton]
  constructor
  · intro hs h
    exact zero_ne_one (congrFun (hs.elim (fun _ => 0) (fun _ => 1)) ⟨h⟩)
  · intro hne
    exact ⟨fun _ _ => funext fun p => (hne p.down).elim⟩

/-- On `Z` the skyscraper is `ℚ`. -/
def skyscraperIso {X : Type} (Z : Set X) (x : X) (hx : x ∈ Z) :
    (skyscraper Z).obj ⟨⟨x⟩⟩ ≅ ModuleCat.of ℚ ℚ :=
  haveI : Unique (PLift (x ∈ Z)) := ⟨⟨⟨hx⟩⟩, fun _ => rfl⟩
  (LinearEquiv.funUnique (PLift (x ∈ Z)) ℚ ℚ).toModuleIso

/-- A morphism between sheaves with disjoint supports is zero. -/
lemma hom_eq_zero_of_disjoint {X : Type} {A B : Sh X} (f : A ⟶ B)
    (h : ∀ x : X, IsZero (A.obj ⟨⟨x⟩⟩) ∨ IsZero (B.obj ⟨⟨x⟩⟩)) : f = 0 := by
  ext ⟨⟨x⟩⟩ : 2
  rcases h x with h | h
  · exact h.eq_of_src _ _
  · exact h.eq_of_tgt _ _

/-- `IC` of `Z = {0, 1}` extending `ℚ` from the open stratum `U = {0}`: the skyscraper `ℚ` at `0`
(the boundary point `1 ∈ Z \ U` has zero stalk).
(degenerate: dimension `0`, `d = 0`, `perv = ⊤`, identity shift) -/
def boundaryIC : shModel.IntersectionComplex (⊤ : ObjectProperty (shModel.D (Fin 2)))
    Set.univ {0} 0 where
  obj := skyscraper {0}
  perv_obj := trivial
  restrictIso :=
    (Discrete.natIso fun u => skyscraperIso {0} u.as.down.1 u.as.down.2 :
        (shModel.pull (TypeCat.ofHom (Subtype.val : ({0} : Set (Fin 2)) → Fin 2))).obj
          (skyscraper {0}) ≅ 𝟙_ (shModel.D ({0} : Set (Fin 2)))) ≪≫
      (shiftFunctorZero (shModel.D ({0} : Set (Fin 2))) ℤ).symm.app _
  isZero_stalk x hx := (hx (Set.mem_univ x)).elim
  isZero_of_mono A f hm hA := by
    have hf : f = 0 := ObjectProperty.hom_ext _ (hom_eq_zero_of_disjoint f.hom fun x => by
      by_cases hx : x ∈ ({0} : Set (Fin 2))
      · exact Or.inl ((isZero_stalk_iff _ x).1 (hA x hx))
      · exact Or.inr ((isZero_skyscraper_iff _ x).2 hx))
    rw [hf] at hm
    exact IsZero.of_mono_zero A
      (⟨skyscraper {0}, trivial⟩ : (⊤ : ObjectProperty (shModel.D (Fin 2))).FullSubcategory)
  isZero_of_epi A f he hA := by
    have hf : f = 0 := ObjectProperty.hom_ext _ (hom_eq_zero_of_disjoint f.hom fun x => by
      by_cases hx : x ∈ ({0} : Set (Fin 2))
      · exact Or.inr ((isZero_stalk_iff _ x).1 (hA x hx))
      · exact Or.inl ((isZero_skyscraper_iff _ x).2 hx))
    rw [hf] at he
    exact IsZero.of_epi_zero
      (⟨skyscraper {0}, trivial⟩ : (⊤ : ObjectProperty (shModel.D (Fin 2))).FullSubcategory) A

/-- In `boundaryIC` the boundary point `1 ∈ Z \ U` has zero stalk. -/
theorem boundaryIC_isZero_stalk_one :
    IsZero ((shModel.pull (TypeCat.ofHom fun _ : PUnit.{1} => (1 : Fin 2))).obj
      boundaryIC.obj) :=
  (isZero_stalk_iff _ 1).2 ((isZero_skyscraper_iff _ 1).2 (by decide))

/-- The projection of the constant sheaf `ℚ_X` onto the skyscraper at `1`. -/
def constToOne : skyscraper (Set.univ : Set (Fin 2)) ⟶ skyscraper ({1} : Set (Fin 2)) :=
  Discrete.natTrans fun _ => ModuleCat.ofHom
    { toFun := fun v _ => v ⟨trivial⟩, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }

instance : Epi constToOne := by
  have : ∀ x, Epi (constToOne.app x) := fun x =>
    (ModuleCat.epi_iff_surjective _).2 fun u =>
      ⟨fun _ => if h : x.as.down ∈ ({1} : Set (Fin 2)) then u ⟨h⟩ else 0,
        funext fun p => dif_pos p.down⟩
  exact NatTrans.epi_of_epi_app _

/-- The constant sheaf `ℚ_X` on `X = {0, 1}` is not the intersection complex of `Z = X` extending
`ℚ` from `U = {0}`: its quotient, the skyscraper at `1`, has zero stalks on `U` and is nonzero. -/
theorem isEmpty_iso_constSheaf
    (P : shModel.IntersectionComplex (⊤ : ObjectProperty (shModel.D (Fin 2))) Set.univ {0} 0) :
    IsEmpty (P.obj ≅ skyscraper Set.univ) := by
  refine ⟨fun e => ?_⟩
  let f : (⟨P.obj, P.perv_obj⟩ : (⊤ : ObjectProperty (shModel.D (Fin 2))).FullSubcategory) ⟶
      ⟨skyscraper {1}, trivial⟩ := ObjectProperty.homMk (e.hom ≫ constToOne)
  have : Epi f := ⟨fun g h hgh => ObjectProperty.hom_ext _
    ((cancel_epi (e.hom ≫ constToOne)).1 (congrArg (fun k => k.hom) hgh))⟩
  have hz := P.isZero_of_epi _ f fun x hx => by
    rw [Set.mem_singleton_iff.1 hx]
    exact (isZero_stalk_iff _ 0).2 ((isZero_skyscraper_iff _ 0).2 (by decide))
  have h1 := (isZero_sh_iff _).1 ((ObjectProperty.ι _).map_isZero hz) 1
  exact ((isZero_skyscraper_iff _ 1).1 h1) rfl

end CategoryTheory.ShriekSheafFormalism.DiscreteSheaves

end

noncomputable section

namespace AlgebraicTopology.BorelMooreExhaustion

open TopCat

variable (R : Type) [CommRing R]

/-- The identity transition `H^BM_{m'}(ℂ^d) → H^BM_m(ℂ^d)` (`m' + i = 2d = m + i`). -/
def affineTrans (d i m m' : ℕ) (hm : m + i = 2 * d) (hm' : m' + i = 2 * d) :
    onePointBorelMoore R (of (EuclideanSpace ℂ (Fin d))) m' ⟶
      onePointBorelMoore R (of (EuclideanSpace ℂ (Fin d))) m :=
  eqToHom (by rw [show m' = m by omega])

/-- The compatible families of representatives of the constant stages `ℂ^d`. -/
def affineCompat (d i : ℕ) : Submodule R (∀ q : {p : ℕ × ℕ // p.2 + i = 2 * d},
    onePointBorelMoore R (of (EuclideanSpace ℂ (Fin d))) q.1.2) where
  carrier := {x | ∀ n n' (_ : n ≤ n') m m' (hm : m + i = 2 * d) (hm' : m' + i = 2 * d),
    (affineTrans R d i m m' hm hm').hom (x ⟨(n', m'), hm'⟩) = x ⟨(n, m), hm⟩}
  add_mem' {a b} ha hb n n' h m m' hm hm' := by
    simp only [Pi.add_apply, map_add, ha n n' h m m' hm hm', hb n n' h m m' hm hm']
  zero_mem' _ _ _ _ _ _ _ := map_zero _
  smul_mem' r a ha n n' h m m' hm hm' := by
    simp only [Pi.smul_apply, map_smul, ha n n' h m m' hm hm']

end AlgebraicTopology.BorelMooreExhaustion

namespace AlgebraicTopology.BorelMooreExhaustion

open TopCat ZeroChains

variable {R : Type} [CommRing R]

/-- The coefficient at a point of `Y` of the push-forward of a class of a subset `Y` of a finite
discrete space. -/
lemma coeffAt_onePointPairMap {X : TopCat.{0}} [DiscreteTopology X] [Finite X] (Y : Set X)
    (hY : IsClosed Y) (w : onePointBorelMoore R (of Y) 0) (y : Y) :
    coeffAt (pair (of (OnePoint X)) {OnePoint.infty}) ((y : X) : OnePoint X)
      (((relativeSingularHomologyFunctor R ((0 : ℕ) : ℤ)).map (onePointPairMap Y hY)).hom w) =
      coeffAt (pair (of (OnePoint Y)) {OnePoint.infty}) (y : OnePoint Y) w :=
  coeffAt_map (onePointPairMap Y hY) (onePoint_infty_hs (Y := of Y) y) (onePoint_infty_hs y.1)
    (Set.ext fun x => by
      induction x using OnePoint.rec with
      | infty => exact iff_of_false (OnePoint.infty_ne_coe _) (OnePoint.infty_ne_coe _)
      | coe a => exact OnePoint.coe_eq_coe.trans (Subtype.ext_iff.symm.trans
          (OnePoint.coe_eq_coe (X := Y)).symm)) w

/-- The coefficient of the push-forward at a point off `Y` vanishes. -/
lemma coeffAt_onePointPairMap_of_notMem {X : TopCat.{0}} [DiscreteTopology X] [Finite X]
    (Y : Set X) (hY : IsClosed Y) (w : onePointBorelMoore R (of Y) 0) {x : X} (hx : x ∉ Y) :
    coeffAt (pair (of (OnePoint X)) {OnePoint.infty}) (x : OnePoint X)
      (((relativeSingularHomologyFunctor R ((0 : ℕ) : ℤ)).map (onePointPairMap Y hY)).hom w) =
      0 := by
  have h := rel_hom_ext (P := pair (of (OnePoint Y)) {OnePoint.infty})
    (φ := coeffAt (pair (of (OnePoint X)) {OnePoint.infty}) (x : OnePoint X) ∘ₗ
      ((relativeSingularHomologyFunctor R ((0 : ℕ) : ℤ)).map (onePointPairMap Y hY)).hom)
    (ψ := 0) fun p => by
      refine (congrArg (coeffAt (pair (of (OnePoint X)) {OnePoint.infty}) (x : OnePoint X))
        (relMap_cls0 (R := R) (onePointPairMap Y hY) _)).trans ?_
      refine (coeffAt_cls0 (R := R) (onePoint_infty_hs x) _).trans ?_
      erw [map_pt]
      refine (chiF_pt _ _).trans (Set.indicator_of_notMem (fun e => ?_) _)
      induction p using OnePoint.rec with
      | infty => exact OnePoint.infty_ne_coe _ e
      | coe a => exact hx ((OnePoint.coe_injective e : a.1 = x) ▸ a.2)
  exact LinearMap.congr_fun h w

open scoped Manifold ContDiff in
/-- In dimension `0` a class restricts to the complex orientation at every point exactly when all
its coefficients are `1`. -/
lemma forall_isComplexOrientationAt_iff {X : TopCat.{0}} [DiscreteTopology X] [Finite X]
    [ChartedSpace (EuclideanSpace ℂ (Fin 0)) X]
    [IsManifold 𝓘(ℂ, EuclideanSpace ℂ (Fin 0)) ω X] (Y : Set X)
    (h : ∀ y : Y, {OnePoint.infty} ⊆ (((↑) : Y → OnePoint Y) '' {y})ᶜ)
    (w : onePointBorelMoore R (of Y) 0) :
    (∀ y o, ComplementaryLemmas.IsComplexOrientationAt R 0 Y y 0 o →
      ((relativeSingularHomologyFunctor R ((0 : ℕ) : ℤ)).map (pairRestrict _ (h y))).hom w =
        ((relativeSingularHomologyFunctor R ((0 : ℕ) : ℤ)).map
          (onePointOpenPairMap (of Y) {y})).hom o) ↔
      ∀ y : Y, coeffAt (pair (of (OnePoint Y)) {OnePoint.infty}) (y : OnePoint Y) w = 1 := by
  have h1 : ∀ y : Y, coeffAt (pair (of (OnePoint Y)) (((↑) : Y → OnePoint Y) '' {y})ᶜ)
      (y : OnePoint Y) (((relativeSingularHomologyFunctor R ((0 : ℕ) : ℤ)).map
        (onePointOpenPairMap (of Y) {y})).hom ((cls0 (pair (of Y) {y}ᶜ)).hom (pt (of Y) y))) =
      1 := fun y =>
    (coeffAt_onePointOpenPairMap (Y := of Y) {y} (Set.mem_singleton y) _).trans
      ((coeffAt_cls0 (pair_compl_hs (Y := of Y) {y} (Set.mem_singleton y)) _).trans
        ((chiF_pt _ _).trans (Set.indicator_of_mem (Set.mem_singleton _) _)))
  constructor
  · intro hw y
    exact (coeffAt_pairRestrict_infty (Y := of Y) {y} (Set.mem_singleton y) (h y) w).symm.trans
      ((congrArg _ (hw y _ ((isComplexOrientationAt_zero_iff Y y _).2 rfl))).trans (h1 y))
  · intro hw y o ho
    obtain rfl := (isComplexOrientationAt_zero_iff Y y o).1 ho
    refine ext_coeffAt (R := R) (P := pair (of (OnePoint Y)) (((↑) : Y → OnePoint Y) '' {y})ᶜ)
      {(y : OnePoint Y)} (fun p hp => ?_) (fun q hq => ⟨⟨q, ?_⟩, rfl⟩) fun p hp => ?_
    · rw [Finset.mem_singleton.1 hp]
      exact onePoint_compl_hs (Y := of Y) {y} (Set.mem_singleton y)
    · rintro ⟨a, rfl, ha⟩
      exact hq (Finset.mem_singleton.2 ha.symm)
    · rw [Finset.mem_singleton.1 hp]
      exact ((coeffAt_pairRestrict_infty (Y := of Y) {y} (Set.mem_singleton y) (h y) w).trans
        (hw y)).trans (h1 y).symm

end AlgebraicTopology.BorelMooreExhaustion

namespace AlgebraicTopology.BorelMooreExhaustion

open TopCat ZeroChains ComplementaryLemmas Published2.PairHomotopy

variable {R : Type} [CommRing R]

open scoped Manifold ContDiff in
/-- The complex orientation given by a chart is the class of the simplex in it. -/
theorem isComplexOrientationAt_iff {e m : ℕ} {X : TopCat.{0}}
    [ChartedSpace (EuclideanSpace ℂ (Fin e)) X] (Y : Set X) (y : Y)
    (o : (relativeSingularHomologyFunctor R m).obj (pair (of Y) {y}ᶜ)) :
    IsComplexOrientationAt R e Y y m o ↔ ∃ (d : ℕ) (_ : m = 2 * d)
      (ψ : OpenPartialHomeomorph Y (EuclideanSpace ℂ (Fin d)))
      (τ : C(stdSimplex ℝ (Fin (m + 1)), Y)), y ∈ ψ.source ∧ ψ y = 0 ∧
      Manifold.IsImmersionAt 𝓘(ℂ, EuclideanSpace ℂ (Fin d)) 𝓘(ℂ, EuclideanSpace ℂ (Fin e)) ω
        (fun v => (ψ.symm v : X)) 0 ∧
      (∀ t, τ t ∈ ψ.source ∧ ∀ j : Fin d,
        ψ (τ t) j = ⟨t ⟨2 * j + 1, by omega⟩ - t 0, t ⟨2 * j + 2, by omega⟩ - t 0⟩) ∧
      simplexClass R (X := of Y) {y}ᶜ τ = o := by
  refine exists_congr fun d => exists_congr fun h => exists_congr fun ψ => exists_congr fun τ =>
    and_congr_right fun h1 => and_congr_right fun h2 => and_congr_right fun h3 =>
    and_congr_right fun h4 => ?_
  have h5 : IsCycleOfClass _ (simplexClass R (X := of Y) {y}ᶜ τ) :=
    exists_cycles_simplexClass R (X := of Y) (mem_compl_of_complexChart h h2 h4)
  exact ⟨IsCycleOfClass.unique h5, fun ho => ho ▸ h5⟩

open scoped Manifold ContDiff in
/-- The complex orientation of a subset of a complex manifold at a point is unique. -/
theorem eq_of_isComplexOrientationAt {e m : ℕ} {X : TopCat.{0}}
    [ChartedSpace (EuclideanSpace ℂ (Fin e)) X] {Y : Set X} {y : Y}
    {o o' : (relativeSingularHomologyFunctor R m).obj (pair (of Y) {y}ᶜ)}
    (ho : IsComplexOrientationAt R e Y y m o) (ho' : IsComplexOrientationAt R e Y y m o') :
    o = o' := by
  obtain ⟨d, h, ψ, τ, h1, h2, h3, h4, rfl⟩ := (isComplexOrientationAt_iff Y y o).1 ho
  obtain ⟨d', h', ψ', τ', h1', h2', h3', h4', rfl⟩ := (isComplexOrientationAt_iff Y y o').1 ho'
  obtain rfl : d' = d := by omega
  exact simplexClass_eq_of_isImmersionAt R h h1 h2 h3 h4 h1' h2' h3' h4'

end AlgebraicTopology.BorelMooreExhaustion

end
