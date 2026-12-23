/-
Singular chains on a group tensored over the discrete group with a complex it acts on.
-/
import Canon.ChainFactorization.ChainAlgebra
import Canon.Lemmas.FieldTheoryResults.BlobAction.Pairing

/-!
# The translation model of an action

A group `G` with continuous multiplication acts from the right on its singular simplices, and a
simplex is a translate of exactly one normal simplex, one whose vertex `0` is `1`.  For a complex
`B` on which the discrete group acts, the complex `C_*(G) ⊗_{G} B` has in bidegree `(j, q)` the
combinations of normal `j`-simplices with coefficients in `B_q`; it is a strict module over the
chains on `G` and contains `B` equivariantly.

## Main definitions

* `FieldTheoryResults.BlobAction.Translation.model`: the complex.
* `FieldTheoryResults.BlobAction.Translation.proj`: the map from `C_*(G) ⊗ B`.
* `FieldTheoryResults.BlobAction.Translation.incl`: the inclusion of `B`.
* `FieldTheoryResults.BlobAction.Translation.act`: the action of `C_*(G)`.
-/

open CategoryTheory Limits MonoidalCategory DirectSum Simplicial
open scoped TensorProduct MonObj

universe u

noncomputable section

namespace FieldTheoryResults.BlobAction.Translation

open ChainFactorization

variable {R : Type u} [CommRing R] {G : Type u} [TopologicalSpace G] [Group G] [ContinuousMul G]

variable (G) in
/-- The singular simplices of `G`. -/
abbrev Simplex (j : ℕ) : Type u := (TopCat.toSSet.obj (TopCat.of G)) _⦋j⦌

variable (R G) in
/-- The singular chains of `G`. -/
abbrev chains : ChainComplex (ModuleCat.{u} R) ℕ :=
  (TopCat.singularChainComplex R).obj (TopCat.of G)

/-- The constant simplex at a point. -/
def constSimplex (j : ℕ) (g : G) : Simplex G j :=
  (TopCat.toSSetObjEquiv _ _).symm (ContinuousMap.const _ g)

/-- The right translate of a simplex. -/
def translate {j : ℕ} (s : Simplex G j) (g : G) : Simplex G j :=
  simplexMul s (constSimplex j g)

/-- The value of a simplex at its vertex `0`. -/
def vertex {j : ℕ} (s : Simplex G j) : G :=
  TopCat.toSSetObjEquiv _ _ s (stdSimplex.vertex 0)

/-- The values of a product of simplices. -/
theorem simplexMul_value {j : ℕ} (s t : Simplex G j) (z : stdSimplex ℝ (Fin (j + 1))) :
    TopCat.toSSetObjEquiv _ _ (simplexMul s t) z =
      TopCat.toSSetObjEquiv _ _ s z * TopCat.toSSetObjEquiv _ _ t z := rfl

/-- The values of a translate. -/
theorem translate_value {j : ℕ} (s : Simplex G j) (g : G) (z : stdSimplex ℝ (Fin (j + 1))) :
    TopCat.toSSetObjEquiv _ _ (translate s g) z = TopCat.toSSetObjEquiv _ _ s z * g := rfl

omit [Group G] [ContinuousMul G] in
/-- Simplices with equal values are equal. -/
theorem simplex_ext {j : ℕ} {s t : Simplex G j}
    (h : ∀ z, TopCat.toSSetObjEquiv _ _ s z = TopCat.toSSetObjEquiv _ _ t z) : s = t :=
  (TopCat.toSSetObjEquiv _ _).injective (ContinuousMap.ext h)

/-- Translating twice. -/
theorem translate_translate {j : ℕ} (s : Simplex G j) (g h : G) :
    translate (translate s g) h = translate s (g * h) :=
  simplex_ext fun _ => mul_assoc _ _ _

/-- Translating by `1`. -/
theorem translate_one {j : ℕ} (s : Simplex G j) : translate s 1 = s :=
  simplex_ext fun _ => mul_one _

/-- A product with a translate is the translate of the product. -/
theorem simplexMul_translate {j : ℕ} (s t : Simplex G j) (g : G) :
    simplexMul s (translate t g) = translate (simplexMul s t) g :=
  simplex_ext fun _ => (mul_assoc _ _ _).symm

/-- Simplicial operators commute with translation. -/
theorem map_translate {j k : ℕ} (θ : ⦋k⦌ ⟶ ⦋j⦌) (s : Simplex G j) (g : G) :
    (TopCat.toSSet.obj (TopCat.of G)).map θ.op (translate s g) =
      translate ((TopCat.toSSet.obj (TopCat.of G)).map θ.op s) g :=
  simplex_ext fun _ => rfl

/-- The vertex of a translate. -/
theorem vertex_translate {j : ℕ} (s : Simplex G j) (g : G) :
    vertex (translate s g) = vertex s * g := rfl

/-- The translation of `G`, as a map of spaces. -/
def translateHom (g : G) : TopCat.of G ⟶ TopCat.of G :=
  TopCat.ofHom ⟨fun x => x * g, continuous_id.mul continuous_const⟩

/-- The translation on singular chains. -/
def translateChains (R : Type u) [CommRing R] (g : G) : chains R G ⟶ chains R G :=
  (TopCat.singularChainComplex R).map (translateHom g)

/-- The translation of the chain of a simplex. -/
theorem translateChains_simplexChain {j : ℕ} (s : Simplex G j) (g : G) :
    (translateChains R g).f j (TopCat.simplexChain R s) = TopCat.simplexChain R (translate s g) :=
  congr(ModuleCat.Hom.hom $(SSet.ι_chainComplexMap_f _ _ (TopCat.toSSet.map (translateHom g))
    (ModuleCat.of R R) s) (1 : R))

omit [Group G] [ContinuousMul G] in
/-- Linear maps out of the chains agree if they do on simplices. -/
theorem chain_ext {j : ℕ} {V : Type u} [AddCommGroup V] [Module R V]
    {f g : (chains R G).X j →ₗ[R] V}
    (h : ∀ s : Simplex G j, f (TopCat.simplexChain R s) = g (TopCat.simplexChain R s)) : f = g :=
  singularChain_ext R h

/-- The product of chains commutes with right translation. -/
theorem pairing_mul_translateChains {p q n : ℕ} (h : p + q = n) (g : G) (c : (chains R G).X p)
    (a : (chains R G).X q) :
    pairing (shuffleProduct R G) h c ((translateChains R g).f q a) =
      (translateChains R g).f n (pairing (shuffleProduct R G) h c a) := by
  suffices key : (pairing (shuffleProduct R G) h).compl₂ ((translateChains R g).f q).hom =
      (pairing (shuffleProduct R G) h).compr₂ ((translateChains R g).f n).hom from congr($key c a)
  apply chain_ext
  intro s
  refine chain_ext fun t => ?_
  have e : ∀ s t, pairing (shuffleProduct R G) h (TopCat.simplexChain R s)
      (TopCat.simplexChain R t) =
      ∑ S ∈ (Finset.range n).powersetCard p,
        EilenbergZilber.EZ.sgn p S • productTerm R s t S := fun s t => shuffleProduct_apply R h s t
  show pairing (shuffleProduct R G) h (TopCat.simplexChain R s)
      ((translateChains R g).f q (TopCat.simplexChain R t)) =
    ((translateChains R g).f n).hom
      (pairing (shuffleProduct R G) h (TopCat.simplexChain R s) (TopCat.simplexChain R t))
  rw [translateChains_simplexChain, e, e, map_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [map_zsmul, productTerm, productTerm, map_translate, simplexMul_translate]
  exact congrArg _ (translateChains_simplexChain _ g).symm

variable (G) in
/-- The normal simplices: those that take vertex `0` to `1`. -/
abbrev Normal (j : ℕ) : Type u := {s : Simplex G j // vertex s = 1}

/-- The normal translate of a simplex. -/
def normalise {j : ℕ} (s : Simplex G j) : Normal G j :=
  ⟨translate s (vertex s)⁻¹, by rw [vertex_translate, mul_inv_cancel]⟩

/-- A translate has the same normal translate. -/
theorem normalise_translate {j : ℕ} (s : Simplex G j) (g : G) :
    normalise (translate s g) = normalise s := by
  refine Subtype.ext ?_
  show translate (translate s g) (vertex (translate s g))⁻¹ = translate s (vertex s)⁻¹
  rw [translate_translate, vertex_translate, mul_inv_rev, ← mul_assoc, mul_inv_cancel, one_mul]

/-- A normal simplex is its own normal translate. -/
theorem normalise_normal {j : ℕ} (s : Normal G j) : normalise s.1 = s :=
  Subtype.ext (by show translate s.1 (vertex s.1)⁻¹ = s.1; rw [s.2, inv_one, translate_one])

/-- A simplex is the translate of its normal translate by its vertex. -/
theorem translate_normalise {j : ℕ} (s : Simplex G j) :
    translate (normalise s).1 (vertex s) = s := by
  show translate (translate s (vertex s)⁻¹) (vertex s) = s
  rw [translate_translate, inv_mul_cancel, translate_one]

variable (B : ChainComplex (ModuleCat.{u} R) ℕ)

variable (G) in
/-- The chains of bidegrees `(j, q)` with `j + q = n`. -/
abbrev Chains (n : ℕ) : Type u :=
  ⨁ x : {x : ℕ × ℕ // x.1 + x.2 = n}, (Normal G x.1.1 →₀ B.X x.1.2)

/-- One normal simplex with a coefficient. -/
def single {j q n : ℕ} (h : j + q = n) (s : Normal G j) : B.X q →ₗ[R] Chains G B n :=
  lof R {x : ℕ × ℕ // x.1 + x.2 = n} (fun x => Normal G x.1.1 →₀ B.X x.1.2) ⟨(j, q), h⟩ ∘ₗ
    Finsupp.lsingle s

omit [ContinuousMul G] in
/-- Linear maps out of the model agree if they do on single simplices. -/
theorem chains_ext {n : ℕ} {V : Type u} [AddCommGroup V] [Module R V]
    {f g : Chains G B n →ₗ[R] V}
    (h : ∀ {j q : ℕ} (hn : j + q = n) (s : Normal G j) (b : B.X q),
      f (single B hn s b) = g (single B hn s b)) : f = g :=
  DirectSum.linearMap_ext R fun x => Finsupp.lhom_ext fun s b => h x.2 s b

variable (ρ : G →* End B)

omit [TopologicalSpace G] [ContinuousMul G] in
/-- The action of a product. -/
theorem rho_mul_apply (g h : G) (q : ℕ) (b : B.X q) :
    (ρ (g * h)).f q b = (ρ g).f q ((ρ h).f q b) := by
  rw [map_mul]
  rfl

omit [TopologicalSpace G] [ContinuousMul G] in
/-- The action of `1`. -/
theorem rho_one_apply (q : ℕ) (b : B.X q) : (ρ (1 : G)).f q b = b := by
  rw [map_one]
  rfl

/-- The class of a simplex with a coefficient. -/
def cls {j q n : ℕ} (h : j + q = n) (s : Simplex G j) : B.X q →ₗ[R] Chains G B n :=
  single B h (normalise s) ∘ₗ ((ρ (vertex s)).f q).hom

/-- The class is balanced. -/
theorem cls_translate {j q n : ℕ} (h : j + q = n) (s : Simplex G j) (g : G) (b : B.X q) :
    cls B ρ h (translate s g) b = cls B ρ h s ((ρ g).f q b) := by
  show single B h (normalise (translate s g)) ((ρ (vertex (translate s g))).f q b) =
    single B h (normalise s) ((ρ (vertex s)).f q ((ρ g).f q b))
  rw [normalise_translate, vertex_translate, rho_mul_apply]

/-- The class of a normal simplex. -/
theorem cls_normal {j q n : ℕ} (h : j + q = n) (s : Normal G j) (b : B.X q) :
    cls B ρ h s.1 b = single B h s b := by
  show single B h (normalise s.1) ((ρ (vertex s.1)).f q b) = single B h s b
  rw [normalise_normal, s.2, rho_one_apply]

/-- The class of a simplex as a map out of the summand of the simplex. -/
def clsPoint {j q n : ℕ} (h : j + q = n) (s : Simplex G j) :
    ModuleCat.of R R ⟶ ModuleCat.of R (B.X q →ₗ[R] Chains G B n) :=
  ModuleCat.ofHom (LinearMap.toSpanSingleton R (B.X q →ₗ[R] Chains G B n) (cls B ρ h s))

/-- The class of a chain with a coefficient, in the degree `j + q` only. -/
def clsChain {j q n : ℕ} (h : j + q = n) : (chains R G).X j →ₗ[R] B.X q →ₗ[R] Chains G B n :=
  (Sigma.desc fun s : Simplex G j => clsPoint B ρ h s :
      (chains R G).X j ⟶ ModuleCat.of R (B.X q →ₗ[R] Chains G B n)).hom

/-- The class of the chain of a simplex. -/
theorem clsChain_simplexChain {j q n : ℕ} (h : j + q = n) (s : Simplex G j) :
    clsChain B ρ h (TopCat.simplexChain R s) = cls B ρ h s := by
  refine (congr(ModuleCat.Hom.hom $(Sigma.ι_desc (clsPoint B ρ h) s) (1 : R))).trans ?_
  exact LinearMap.toSpanSingleton_apply_one R _ _

/-- The class of a translated chain. -/
theorem clsChain_translateChains {j q n : ℕ} (h : j + q = n) (g : G) (c : (chains R G).X j)
    (b : B.X q) :
    clsChain B ρ h ((translateChains R g).f j c) b = clsChain B ρ h c ((ρ g).f q b) := by
  suffices key : (clsChain B ρ h) ∘ₗ ((translateChains R g).f j).hom =
      (clsChain B ρ h).compl₂ ((ρ g).f q).hom from congr($key c b)
  refine chain_ext (V := B.X q →ₗ[R] Chains G B n) fun s => ?_
  refine LinearMap.ext fun b => ?_
  simp only [LinearMap.comp_apply, LinearMap.compl₂_apply]
  erw [translateChains_simplexChain]
  rw [clsChain_simplexChain, clsChain_simplexChain, cls_translate]

/-- The class of a chain with a coefficient, zero outside the degree `j + q`. -/
def clsZero (j q n : ℕ) : (chains R G).X j →ₗ[R] B.X q →ₗ[R] Chains G B n :=
  if h : j + q = n then clsChain B ρ h else 0

/-- In the degree `j + q` it is the class. -/
theorem clsZero_of_eq {j q n : ℕ} (h : j + q = n) : clsZero B ρ j q n = clsChain B ρ h :=
  dif_pos h

/-- The differential of the model. -/
def d (n : ℕ) : Chains G B (n + 1) →ₗ[R] Chains G B n :=
  DirectSum.toModule R _ _ fun x => Finsupp.lsum R fun s : Normal G x.1.1 =>
    clsZero B ρ (x.1.1 - 1) x.1.2 n
        (((chains R G).d x.1.1 (x.1.1 - 1)).hom (TopCat.simplexChain R s.1)) +
      (-1 : R) ^ x.1.1 • (clsZero B ρ x.1.1 (x.1.2 - 1) n (TopCat.simplexChain R s.1) ∘ₗ
        (B.d x.1.2 (x.1.2 - 1)).hom)

/-- The differential on one normal simplex. -/
theorem d_single {j q n : ℕ} (h : j + q = n + 1) (s : Normal G j) (b : B.X q) :
    d B ρ n (single B h s b) =
      clsZero B ρ (j - 1) q n (((chains R G).d j (j - 1)).hom (TopCat.simplexChain R s.1)) b +
        (-1 : R) ^ j • clsZero B ρ j (q - 1) n (TopCat.simplexChain R s.1)
          ((B.d q (q - 1)).hom b) := by
  show d B ρ n (lof R {x : ℕ × ℕ // x.1 + x.2 = n + 1} (fun x => Normal G x.1.1 →₀ B.X x.1.2)
    ⟨(j, q), h⟩ (Finsupp.single s b)) = _
  rw [d, DirectSum.toModule_lof, Finsupp.lsum_single]
  rfl

/-- Translation commutes with the class of all degrees. -/
theorem clsZero_translateChains (j q n : ℕ) (g : G) (c : (chains R G).X j) (b : B.X q) :
    clsZero B ρ j q n ((translateChains R g).f j c) b = clsZero B ρ j q n c ((ρ g).f q b) := by
  unfold clsZero
  split_ifs with h
  · exact clsChain_translateChains B ρ h g c b
  · rfl

/-- The differential of the class of any chain. -/
theorem d_clsChain {j q n : ℕ} (h : j + q = n + 1) (c : (chains R G).X j) (b : B.X q) :
    d B ρ n (clsChain B ρ h c b) =
      clsZero B ρ (j - 1) q n (((chains R G).d j (j - 1)).hom c) b +
        (-1 : R) ^ j • clsZero B ρ j (q - 1) n c ((B.d q (q - 1)).hom b) := by
  suffices key : (clsChain B ρ h).compr₂ (d B ρ n) =
      clsZero B ρ (j - 1) q n ∘ₗ ((chains R G).d j (j - 1)).hom +
        (-1 : R) ^ j • (clsZero B ρ j (q - 1) n).compl₂ (B.d q (q - 1)).hom from congr($key c b)
  refine chain_ext (V := B.X q →ₗ[R] Chains G B n) fun s => ?_
  refine LinearMap.ext fun b => ?_
  simp only [LinearMap.compr₂_apply, LinearMap.add_apply, LinearMap.comp_apply,
    LinearMap.smul_apply, LinearMap.compl₂_apply]
  rw [clsChain_simplexChain]
  show d B ρ n (single B h (normalise s) ((ρ (vertex s)).f q b)) = _
  have hs : (translateChains R (vertex s)).f j (TopCat.simplexChain R (normalise s).1) =
      TopCat.simplexChain R s := by
    rw [translateChains_simplexChain, translate_normalise]
  have hd := congr(ModuleCat.Hom.hom $((translateChains R (vertex s)).comm j (j - 1))
    (TopCat.simplexChain R (normalise s).1))
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hd
  erw [hs] at hd
  rw [d_single]
  erw [hd, clsZero_translateChains]
  congr 1
  conv_rhs => rw [← hs]
  erw [clsZero_translateChains]
  congr 2
  exact congr(ModuleCat.Hom.hom $((ρ (vertex s)).comm q (q - 1)) b)

/-- The differential of the class in all degrees. -/
theorem d_clsZero (j q n : ℕ) (c : (chains R G).X j) (b : B.X q) :
    d B ρ n (clsZero B ρ j q (n + 1) c b) =
      clsZero B ρ (j - 1) q n (((chains R G).d j (j - 1)).hom c) b +
        (-1 : R) ^ j • clsZero B ρ j (q - 1) n c ((B.d q (q - 1)).hom b) := by
  by_cases h : j + q = n + 1
  · rw [clsZero_of_eq B ρ h, d_clsChain]
  · have h1 : clsZero B ρ (j - 1) q n (((chains R G).d j (j - 1)).hom c) = 0 := by
      rcases j with _ | j
      · rw [(chains R G).shape 0 0 (by simp)]
        simp
      · rw [clsZero, dif_neg (by omega), LinearMap.zero_apply]
    have h2 : clsZero B ρ j (q - 1) n c ((B.d q (q - 1)).hom b) = 0 := by
      rcases q with _ | q
      · rw [B.shape 0 0 (by simp)]
        simp
      · rw [clsZero, dif_neg (by omega), LinearMap.zero_apply, LinearMap.zero_apply]
    rw [h1, h2, clsZero, dif_neg h, LinearMap.zero_apply, LinearMap.zero_apply, map_zero,
      LinearMap.zero_apply, smul_zero, add_zero]

/-- The differential squares to zero. -/
theorem d_comp_d (n : ℕ) : d B ρ n ∘ₗ d B ρ (n + 1) = 0 := by
  refine chains_ext B fun {j q} hn s b => ?_
  simp only [LinearMap.comp_apply, LinearMap.zero_apply]
  rw [d_single, map_add, map_smul, d_clsZero, d_clsZero]
  have hdd : ∀ k, ((chains R G).d (j - 1) k).hom
      (((chains R G).d j (j - 1)).hom (TopCat.simplexChain R s.1)) = 0 := fun k => by
    rw [← ModuleCat.comp_apply, (chains R G).d_comp_d]
    rfl
  have hbb : ∀ k, (B.d (q - 1) k).hom ((B.d q (q - 1)).hom b) = 0 := fun k => by
    rw [← ModuleCat.comp_apply, B.d_comp_d]
    rfl
  rw [hdd, hbb]
  rcases j with _ | j
  · simp
  · simp only [map_zero, smul_zero, add_zero, zero_add, LinearMap.zero_apply,
      Nat.add_sub_cancel, pow_succ]
    rw [← add_smul, show (-1 : R) ^ j + (-1) ^ j * -1 = 0 by ring, zero_smul]

/-- The **translation model** `C_*(G) ⊗_G B`. -/
def model : ChainComplex (ModuleCat.{u} R) ℕ :=
  ChainComplex.of (fun n => ModuleCat.of R (Chains G B n)) (fun n => ModuleCat.ofHom (d B ρ n))
    fun n => ModuleCat.hom_ext (d_comp_d B ρ n)

/-- The differential of the model. -/
theorem model_d (n : ℕ) : ((model B ρ).d (n + 1) n).hom = d B ρ n := by
  simp [model, ChainComplex.of_d]
  rfl

/-- The map from `C_*(G) ⊗ B` onto the model. -/
def proj : chains R G ⊗ B ⟶ model B ρ :=
  pairingHom (Z := model B ρ) (fun h => clsChain B ρ h) fun {p q n m} h hm c b => by
    subst hm
    rw [model_d]
    refine (d_clsChain B ρ h c b).trans ?_
    unfold clsZero
    congr 1
    · split_ifs <;> rfl
    · congr 1
      split_ifs <;> rfl

/-- The pairing of the map onto the model. -/
theorem pairing_proj {j q n : ℕ} (h : j + q = n) (c : (chains R G).X j) (b : B.X q) :
    pairing (proj B ρ) h c b = clsChain B ρ h c b :=
  pairing_pairingHom (Z := model B ρ) _ _ h c b

/-- The inclusion of `B` by the point `1`. -/
def incl : B ⟶ model B ρ :=
  (λ_ B).inv ≫ (unitHom (oneChain R G) ▷ B) ≫ proj B ρ

/-- The inclusion on elements. -/
theorem incl_apply {n : ℕ} (b : B.X n) :
    (incl B ρ).f n b = clsChain B ρ (zero_add n) (oneChain R G) b := by
  rw [← pairing_proj]
  have h0 : (λ_ B).inv.f n = (HomologicalComplex.leftUnitor' B).inv n := rfl
  rw [incl, HomologicalComplex.comp_f, h0, HomologicalComplex.leftUnitor'_inv]
  have h1 : HomologicalComplex.ιTensorObj
      (HomologicalComplex.tensorUnit (ModuleCat.{u} R) (.down ℕ)) B 0 n n (zero_add n) ≫
        (unitHom (oneChain R G) ▷ B).f n =
      ((unitHom (oneChain R G)).f 0 ▷ B.X n) ≫
        HomologicalComplex.ιTensorObj (chains R G) B 0 n n (zero_add n) := by
    refine (HomologicalComplex.ι_mapBifunctorMap (unitHom (oneChain R G)) (𝟙 B) (curriedTensor _)
      (.down ℕ) 0 n n (zero_add n)).trans ?_
    simp
  simp only [HomologicalComplex.comp_f, Category.assoc]
  rw [reassoc_of% h1, ← comp_whiskerRight_assoc]
  simp [pairing_apply, unitHom]
  erw [LinearMap.toSpanSingleton_apply_one]

/-- Acting on one normal simplex with a coefficient. -/
def actMap {p k n : ℕ} (h : p + k = n) :
    (chains R G).X p →ₗ[R] Chains G B k →ₗ[R] Chains G B n :=
  LinearMap.flip (DirectSum.toModule R _ _ fun x => Finsupp.lsum R fun s : Normal G x.1.1 =>
    LinearMap.flip ((clsChain B ρ (show (p + x.1.1) + x.1.2 = n by have := x.2; omega)) ∘ₗ
      (pairing (shuffleProduct R G) (rfl : p + x.1.1 = p + x.1.1)).flip
        (TopCat.simplexChain R s.1)))

/-- Acting on one normal simplex. -/
theorem actMap_single {p j q k n : ℕ} (h : p + k = n) (hk : j + q = k) (s : Normal G j)
    (c : (chains R G).X p) (b : B.X q) :
    actMap B ρ h c (single B hk s b) = clsChain B ρ (show (p + j) + q = n by omega)
      (pairing (shuffleProduct R G) (rfl : p + j = p + j) c (TopCat.simplexChain R s.1)) b := by
  show actMap B ρ h c (lof R {x : ℕ × ℕ // x.1 + x.2 = k} (fun x => Normal G x.1.1 →₀ B.X x.1.2)
    ⟨(j, q), hk⟩ (Finsupp.single s b)) = _
  rw [actMap, LinearMap.flip_apply, DirectSum.toModule_lof, Finsupp.lsum_single]
  rfl

/-- Acting on the class of any chain. -/
theorem actMap_clsChain {p j q k n m : ℕ} (h : p + k = n) (hk : j + q = k) (hm : p + j = m)
    (hn : m + q = n) (c : (chains R G).X p) (a : (chains R G).X j) (b : B.X q) :
    actMap B ρ h c (clsChain B ρ hk a b) =
      clsChain B ρ hn (pairing (shuffleProduct R G) hm c a) b := by
  subst hm
  suffices key : (clsChain B ρ hk).compr₂ (actMap B ρ h c) =
      (clsChain B ρ hn) ∘ₗ (pairing (shuffleProduct R G) (rfl : p + j = p + j) c) from
    congr($key a b)
  refine chain_ext (V := B.X q →ₗ[R] Chains G B n) fun s => ?_
  refine LinearMap.ext fun b => ?_
  simp only [LinearMap.compr₂_apply, LinearMap.comp_apply]
  rw [clsChain_simplexChain]
  refine (actMap_single B ρ h hk (normalise s) c _).trans ?_
  refine (clsChain_translateChains B ρ hn (vertex s) _ b).symm.trans ?_
  refine congrArg (fun a => clsChain B ρ hn a b) ?_
  refine (pairing_mul_translateChains (R := R) rfl (vertex s) c _).symm.trans ?_
  exact congrArg (pairing (shuffleProduct R G) rfl c)
    ((translateChains_simplexChain (normalise s).1 (vertex s)).trans
      (congrArg _ (translate_normalise s)))

/-- Acting, zero outside the degree `p + k`. -/
def actZero (p k n : ℕ) : (chains R G).X p →ₗ[R] Chains G B k →ₗ[R] Chains G B n :=
  if h : p + k = n then actMap B ρ h else 0

/-- In the degree `p + k` it is the action. -/
theorem actZero_of_eq {p k n : ℕ} (h : p + k = n) : actZero B ρ p k n = actMap B ρ h :=
  dif_pos h

/-- Acting in all degrees on the class of a chain. -/
theorem actZero_clsChain {p j q k n m : ℕ} (hk : j + q = k) (hm : p + j = m)
    (c : (chains R G).X p) (a : (chains R G).X j) (b : B.X q) :
    actZero B ρ p k n c (clsChain B ρ hk a b) =
      clsZero B ρ m q n (pairing (shuffleProduct R G) hm c a) b := by
  by_cases h : p + k = n
  · rw [actZero_of_eq B ρ h, clsZero_of_eq B ρ (show m + q = n by omega),
      actMap_clsChain B ρ h hk hm (show m + q = n by omega)]
  · rw [actZero, dif_neg h, clsZero, dif_neg (by omega)]
    rfl

/-- The differential from degree `k` to `k - 1`. -/
def dPred (k : ℕ) : Chains G B k →ₗ[R] Chains G B (k - 1) :=
  ((model B ρ).d k (k - 1)).hom

/-- The differential from degree `k` of the class of a chain. -/
theorem dPred_clsChain {j q k : ℕ} (hk : j + q = k) (a : (chains R G).X j) (b : B.X q) :
    dPred B ρ k (clsChain B ρ hk a b) =
      clsZero B ρ (j - 1) q (k - 1) (((chains R G).d j (j - 1)).hom a) b +
        (-1 : R) ^ j • clsZero B ρ j (q - 1) (k - 1) a ((B.d q (q - 1)).hom b) := by
  rcases k with _ | k
  · obtain ⟨rfl, rfl⟩ : j = 0 ∧ q = 0 := by omega
    rw [(chains R G).shape 0 (0 - 1) (by simp), B.shape 0 (0 - 1) (by simp),
      dPred, (model B ρ).shape 0 (0 - 1) (by simp)]
    simp
    rfl
  · show ((model B ρ).d (k + 1) k).hom (clsChain B ρ hk a b) = _
    rw [model_d]
    exact d_clsChain B ρ hk a b

/-- The action is a chain map. -/
theorem d_actMap {p k n : ℕ} (h : p + k = n + 1) (c : (chains R G).X p) (x : Chains G B k) :
    d B ρ n (actMap B ρ h c x) =
      actZero B ρ (p - 1) k n (((chains R G).d p (p - 1)).hom c) x +
        (-1 : R) ^ p • actZero B ρ p (k - 1) n c (dPred B ρ k x) := by
  suffices key : d B ρ n ∘ₗ actMap B ρ h c =
      actZero B ρ (p - 1) k n (((chains R G).d p (p - 1)).hom c) +
        (-1 : R) ^ p • (actZero B ρ p (k - 1) n c ∘ₗ dPred B ρ k) from congr($key x)
  refine chains_ext B fun {j q} hk s b => ?_
  simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smul_apply]
  rw [← cls_normal B ρ hk s, ← clsChain_simplexChain B ρ hk s.1,
    actMap_clsChain B ρ h hk rfl (show p + j + q = n + 1 by omega), d_clsChain, dPred_clsChain]
  generalize TopCat.simplexChain R s.1 = a
  rw [map_add, map_smul, smul_add, smul_smul]
  -- the two terms of the differential of the product
  have hprod : clsZero B ρ (p + j - 1) q n (((chains R G).d (p + j) (p + j - 1)).hom
      (pairing (shuffleProduct R G) rfl c a)) b =
      actZero B ρ (p - 1) k n (((chains R G).d p (p - 1)).hom c) (clsChain B ρ hk a b) +
        (-1 : R) ^ p • actZero B ρ p (k - 1) n c
          (clsZero B ρ (j - 1) q (k - 1) (((chains R G).d j (j - 1)).hom a) b) := by
    obtain ⟨m, hm⟩ : ∃ m, p + j = m := ⟨_, rfl⟩
    rw [show pairing (shuffleProduct R G) (rfl : p + j = p + j) c a = _ from rfl]
    rcases m with _ | m
    · obtain ⟨rfl, rfl⟩ : p = 0 ∧ j = 0 := by omega
      simp
    · have e := pairing_leibniz (shuffleProduct R G) (rfl : p + j = p + j)
        (show p + j - 1 + 1 = p + j by omega) c a
      rw [show ((chains R G).d (p + j) (p + j - 1)).hom
        (pairing (shuffleProduct R G) rfl c a) = _ from e, map_add, map_smul, LinearMap.add_apply,
        LinearMap.smul_apply]
      congr 1
      · rcases p with _ | p
        · rw [(chains R G).shape 0 (0 - 1) (by simp)]
          simp
        · rw [dif_pos (show p + 1 - 1 + j = p + 1 + j - 1 by omega),
            actZero_clsChain B ρ hk]
      · congr 1
        rcases j with _ | j
        · rw [(chains R G).shape 0 (0 - 1) (by simp)]
          simp
        · rw [dif_pos (show p + (j + 1 - 1) = p + (j + 1) - 1 by omega),
            clsZero_of_eq B ρ (show j + 1 - 1 + q = k - 1 by omega), actZero_clsChain B ρ]
  rw [hprod, add_assoc]
  congr 2
  rw [← pow_add]
  congr 1
  rcases q with _ | q
  · rw [B.shape 0 (0 - 1) (by simp)]
    simp
  · rw [clsZero_of_eq B ρ (show j + (q + 1 - 1) = k - 1 by omega), actZero_clsChain B ρ]

/-- The action of `C_*(G)` on the model. -/
def act : chains R G ⊗ model B ρ ⟶ model B ρ :=
  pairingHom (Y := model B ρ) (Z := model B ρ) (fun h => actMap B ρ h)
    fun {p q n m} h hm c x => by
      subst hm
      rw [model_d]
      refine (d_actMap B ρ h c x).trans ?_
      unfold actZero
      congr 1
      · split_ifs <;> rfl
      · congr 1
        split_ifs <;> rfl

/-- The pairing of the action. -/
theorem pairing_act {p k n : ℕ} (h : p + k = n) (c : (chains R G).X p)
    (x : (model B ρ).X k) : pairing (act B ρ) h c x = actMap B ρ h c x :=
  pairing_pairingHom (Y := model B ρ) (Z := model B ρ) _ _ h c x

/-- The action is associative. -/
theorem act_assoc :
    ((shuffleProduct R G) ▷ model B ρ) ≫ act B ρ =
      (α_ _ _ _).hom ≫ (chains R G ◁ act B ρ) ≫ act B ρ := by
  rw [module_assoc_iff]
  intro p q r n h h' c c' x
  simp only [pairing_act]
  suffices key : actMap B ρ h (pairing (shuffleProduct R G) rfl c c') =
      (actMap B ρ h' c) ∘ₗ (actMap B ρ (rfl : q + r = q + r) c') by
    refine Eq.trans ?_ (pairing_act B ρ h' c _).symm
    exact congr($key x)
  refine chains_ext B fun {j k} hr s b => ?_
  rw [LinearMap.comp_apply, ← cls_normal B ρ hr s, ← clsChain_simplexChain,
    actMap_clsChain B ρ h hr rfl (show p + q + j + k = n by omega),
    actMap_clsChain B ρ rfl hr rfl (show q + j + k = q + r by omega),
    actMap_clsChain B ρ h' _ (show p + (q + j) = p + q + j by omega)
      (show p + q + j + k = n by omega)]
  congr 2
  exact degreeMul_assoc (shuffleProduct R G) (shuffleProduct_assoc R) rfl _ c c' _

end FieldTheoryResults.BlobAction.Translation

end
