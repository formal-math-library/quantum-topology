/-
Maps of translation models.
-/
import Canon.Lemmas.FieldTheoryResults.BlobAction.TranslationModel

/-!
# Functoriality of the translation model

A continuous homomorphism `φ : G → G'` and a map `B ⟶ B'` equivariant along it induce a map of
translation models that commutes with the inclusions and with the actions.

## Main definitions

* `FieldTheoryResults.BlobAction.Translation.modelMap`: the map of translation models.

## Main results

* `FieldTheoryResults.BlobAction.Translation.incl_modelMap`, `FieldTheoryResults.BlobAction.Translation.act_modelMap`.
-/

open CategoryTheory MonoidalCategory Simplicial

universe u

noncomputable section

namespace FieldTheoryResults.BlobAction.Translation

open ChainFactorization

variable {R : Type u} [CommRing R] {G G' : Type u} [TopologicalSpace G] [Group G] [ContinuousMul G]
  [TopologicalSpace G'] [Group G'] [ContinuousMul G'] (φ : G →* G') (hφ : Continuous φ)

/-- A continuous homomorphism as a map of spaces. -/
def groupMapHom : TopCat.of G ⟶ TopCat.of G' :=
  TopCat.ofHom ⟨φ, hφ⟩

/-- The image of a simplex. -/
def mapSimplex {j : ℕ} (s : Simplex G j) : Simplex G' j :=
  (TopCat.toSSet.map (groupMapHom φ hφ)).app _ s

/-- The map of singular chains. -/
def mapChains : chains R G ⟶ chains R G' :=
  (TopCat.singularChainComplex R).map (groupMapHom φ hφ)

omit [ContinuousMul G] [ContinuousMul G'] in
/-- The image of the chain of a simplex. -/
theorem mapChains_simplexChain {j : ℕ} (s : Simplex G j) :
    (mapChains φ hφ).f j (TopCat.simplexChain R s) =
      TopCat.simplexChain R (mapSimplex φ hφ s) :=
  congr(ModuleCat.Hom.hom $(SSet.ι_chainComplexMap_f _ _ (TopCat.toSSet.map (groupMapHom φ hφ))
    (ModuleCat.of R R) s) (1 : R))

/-- The image of a translate. -/
theorem mapSimplex_translate {j : ℕ} (s : Simplex G j) (g : G) :
    mapSimplex φ hφ (translate s g) = translate (mapSimplex φ hφ s) (φ g) :=
  simplex_ext fun _ => map_mul φ _ _

/-- The image of a product of simplices. -/
theorem mapSimplex_simplexMul {j : ℕ} (s t : Simplex G j) :
    mapSimplex φ hφ (simplexMul s t) = simplexMul (mapSimplex φ hφ s) (mapSimplex φ hφ t) :=
  simplex_ext fun _ => map_mul φ _ _

omit [ContinuousMul G] [ContinuousMul G'] in
/-- The image of the constant simplex at `1`. -/
theorem mapSimplex_oneSimplex (j : ℕ) : mapSimplex φ hφ (oneSimplex G j) = oneSimplex G' j :=
  simplex_ext fun _ => map_one φ

/-- The map of chains is multiplicative. -/
theorem mapChains_pairing {p q n : ℕ} (h : p + q = n) (c : (chains R G).X p)
    (a : (chains R G).X q) :
    (mapChains φ hφ).f n (pairing (shuffleProduct R G) h c a) =
      pairing (shuffleProduct R G') h ((mapChains φ hφ).f p c) ((mapChains φ hφ).f q a) := by
  suffices key : (pairing (shuffleProduct R G) h).compr₂
        ((mapChains (R := R) φ hφ).f n).hom =
      ((pairing (shuffleProduct R G') h).compl₂ ((mapChains (R := R) φ hφ).f q).hom) ∘ₗ
        ((mapChains (R := R) φ hφ).f p).hom from congr($key c a)
  refine chain_ext (V := (chains R G).X q →ₗ[R] (chains R G').X n) fun s => ?_
  refine chain_ext fun t => ?_
  show ((mapChains (R := R) φ hφ).f n).hom
      (pairing (shuffleProduct R G) h (TopCat.simplexChain R s) (TopCat.simplexChain R t)) =
    pairing (shuffleProduct R G') h ((mapChains (R := R) φ hφ).f p (TopCat.simplexChain R s))
      ((mapChains (R := R) φ hφ).f q (TopCat.simplexChain R t))
  rw [mapChains_simplexChain, mapChains_simplexChain,
    show pairing (shuffleProduct R G') h (TopCat.simplexChain R (mapSimplex φ hφ s))
      (TopCat.simplexChain R (mapSimplex φ hφ t)) = _ from
        shuffleProduct_apply R h (mapSimplex φ hφ s) (mapSimplex φ hφ t),
    show pairing (shuffleProduct R G) h (TopCat.simplexChain R s) (TopCat.simplexChain R t) = _ from
        shuffleProduct_apply R h s t, map_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [map_zsmul, productTerm, productTerm]
  exact congrArg _ ((mapChains_simplexChain φ hφ _).trans
    (congrArg _ (mapSimplex_simplexMul φ hφ _ _)))

variable {B B' : ChainComplex (ModuleCat.{u} R) ℕ} (ρ : G →* End B) (ρ' : G' →* End B')
  (g : B ⟶ B') (hg : ∀ x, ρ x ≫ g = g ≫ ρ' (φ x))

/-- The map of translation models in one degree. -/
def modelMapLinear (n : ℕ) : Chains G B n →ₗ[R] Chains G' B' n :=
  DirectSum.toModule R _ _ fun x => Finsupp.lsum R fun s : Normal G x.1.1 =>
    clsChain B' ρ' x.2 (TopCat.simplexChain R (mapSimplex φ hφ s.1)) ∘ₗ (g.f x.1.2).hom

omit [ContinuousMul G] in
/-- The map on one normal simplex. -/
theorem modelMapLinear_single {j q n : ℕ} (h : j + q = n) (s : Normal G j) (b : B.X q) :
    modelMapLinear φ hφ ρ' g n (single B h s b) =
      clsChain B' ρ' h (TopCat.simplexChain R (mapSimplex φ hφ s.1)) (g.f q b) := by
  show modelMapLinear φ hφ ρ' g n (DirectSum.lof R {x : ℕ × ℕ // x.1 + x.2 = n}
    (fun x => Normal G x.1.1 →₀ B.X x.1.2) ⟨(j, q), h⟩ (Finsupp.single s b)) = _
  rw [modelMapLinear, DirectSum.toModule_lof, Finsupp.lsum_single]
  rfl

include hg in
/-- The map on the class of a chain. -/
theorem modelMapLinear_clsChain {j q n : ℕ} (h : j + q = n) (c : (chains R G).X j) (b : B.X q) :
    modelMapLinear φ hφ ρ' g n (clsChain B ρ h c b) =
      clsChain B' ρ' h ((mapChains φ hφ).f j c) (g.f q b) := by
  suffices key : (clsChain B ρ h).compr₂ (modelMapLinear φ hφ ρ' g n) =
      ((clsChain B' ρ' h).compl₂ (g.f q).hom) ∘ₗ ((mapChains (R := R) φ hφ).f j).hom from
    congr($key c b)
  refine chain_ext (V := B.X q →ₗ[R] Chains G' B' n) fun s => LinearMap.ext fun b => ?_
  simp only [LinearMap.compr₂_apply, LinearMap.comp_apply, LinearMap.compl₂_apply]
  rw [clsChain_simplexChain]
  show modelMapLinear φ hφ ρ' g n (single B h (normalise s) ((ρ (vertex s)).f q b)) = _
  rw [modelMapLinear_single]
  refine Eq.trans ?_ (congrArg (fun a => clsChain B' ρ' h a (g.f q b))
    (mapChains_simplexChain φ hφ s).symm)
  rw [clsChain_simplexChain, clsChain_simplexChain,
    show g.f q ((ρ (vertex s)).f q b) = (ρ' (φ (vertex s))).f q (g.f q b) from
      congr(ModuleCat.Hom.hom ($(hg (vertex s)).f q) b),
    ← cls_translate, ← mapSimplex_translate, translate_normalise]

include hg in
/-- The map on the class of a chain, in all degrees. -/
theorem modelMapLinear_clsZero (j q n : ℕ) (c : (chains R G).X j) (b : B.X q) :
    modelMapLinear φ hφ ρ' g n (clsZero B ρ j q n c b) =
      clsZero B' ρ' j q n ((mapChains φ hφ).f j c) (g.f q b) := by
  unfold clsZero
  split_ifs with h
  · exact modelMapLinear_clsChain φ hφ ρ ρ' g hg h c b
  · exact map_zero _

include hg in
/-- The map commutes with the differential. -/
theorem d_comp_modelMapLinear (n : ℕ) :
    d B' ρ' n ∘ₗ modelMapLinear φ hφ ρ' g (n + 1) = modelMapLinear φ hφ ρ' g n ∘ₗ d B ρ n := by
  refine chains_ext B fun {j q} h s b => ?_
  simp only [LinearMap.comp_apply, modelMapLinear_single, d_clsChain, d_single, map_add, map_smul,
    modelMapLinear_clsZero φ hφ ρ ρ' g hg]
  congr 1
  · rw [← mapChains_simplexChain]
    exact congrArg (fun a => clsZero B' ρ' (j - 1) q n a (g.f q b))
      congr(ModuleCat.Hom.hom $((mapChains (R := R) φ hφ).comm j (j - 1))
        (TopCat.simplexChain R s.1))
  · congr 1
    rw [mapChains_simplexChain]
    exact congrArg _ congr(ModuleCat.Hom.hom $(g.comm q (q - 1)) b)

include hg in
/-- The **map of translation models**. -/
def modelMap : model B ρ ⟶ model B' ρ' :=
  ChainComplex.ofHom (fun n => ModuleCat.ofHom (modelMapLinear φ hφ ρ' g n)) fun n => by
    simp only [model, ChainComplex.of_d]
    exact ModuleCat.hom_ext (d_comp_modelMapLinear φ hφ ρ ρ' g hg n)

/-- The map of translation models on the class of a chain. -/
theorem modelMap_clsChain {j q n : ℕ} (h : j + q = n) (c : (chains R G).X j) (b : B.X q) :
    (modelMap φ hφ ρ ρ' g hg).f n (clsChain B ρ h c b) =
      clsChain B' ρ' h ((mapChains φ hφ).f j c) (g.f q b) :=
  modelMapLinear_clsChain φ hφ ρ ρ' g hg h c b

/-- The map of translation models restricts to the given map. -/
theorem incl_modelMap : incl B ρ ≫ modelMap φ hφ ρ ρ' g hg = g ≫ incl B' ρ' := by
  ext n b
  show (modelMap φ hφ ρ ρ' g hg).f n ((incl B ρ).f n b) = (incl B' ρ').f n (g.f n b)
  rw [incl_apply, incl_apply, modelMap_clsChain, oneChain, mapChains_simplexChain,
    mapSimplex_oneSimplex]
  rfl

/-- The map of translation models commutes with the actions. -/
theorem act_modelMap :
    (mapChains φ hφ ⊗ₘ modelMap φ hφ ρ ρ' g hg) ≫ act B' ρ' =
      act B ρ ≫ modelMap φ hφ ρ ρ' g hg := by
  refine pairing_ext fun {p k n} h c x => ?_
  rw [pairing_tensorHom, pairing_comp, pairing_act, pairing_act]
  let f : Chains G B k →ₗ[R] Chains G' B' n :=
    actMap B' ρ' h ((mapChains φ hφ).f p c) ∘ₗ modelMapLinear φ hφ ρ' g k
  suffices key : f = modelMapLinear φ hφ ρ' g n ∘ₗ actMap B ρ h c from congr($key x)
  refine chains_ext B fun {j q} hk s b => ?_
  simp only [f, LinearMap.comp_apply]
  rw [← cls_normal B ρ hk s, ← clsChain_simplexChain B ρ hk s.1,
    modelMapLinear_clsChain φ hφ ρ ρ' g hg hk,
    actMap_clsChain B ρ h hk rfl (show p + j + q = n by omega),
    actMap_clsChain B' ρ' h hk rfl (show p + j + q = n by omega),
    modelMapLinear_clsChain φ hφ ρ ρ' g hg, mapChains_pairing]

end FieldTheoryResults.BlobAction.Translation

end
