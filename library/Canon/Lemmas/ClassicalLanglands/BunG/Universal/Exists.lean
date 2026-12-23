/-
Existence of the universal framed families.
-/
import Canon.Lemmas.ClassicalLanglands.BunG.Smooth.HomMaps
import Canon.Lemmas.ClassicalLanglands.BunG.Universal.FrameLocus
import Canon.Lemmas.ClassicalLanglands.BunG.Universal.GramRange
import Canon.Lemmas.ClassicalLanglands.BunG.Universal.Interface

/-!
# Existence of the universal framed families

The families without first cohomology at `m - 1` with a frame of `a` sections of the twist `m`
are, locally on the parameters, uniquely base changes of finitely many universal families: those
over the frame loci of the families with a given Gram matrix over the rank locus of the algebra
of twisted matrices.

* `ClassicalLanglands.BunG.IsGramFamily`: a universal family with a given Gram matrix.
* `ClassicalLanglands.BunG.exists_universalFrames`: finitely many universal families exist.
* `ClassicalLanglands.BunG.nonempty_universalFrames`: the universal families exist.
-/

noncomputable section

open TensorProduct Matrix RightComodule
open HopfAlgebra (IsSelfPairing)
open ClassicalLanglands.Picard (TwoChartCurve)

universe u

namespace ClassicalLanglands.BunG

open TwoChartTorsor

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {n a : ℕ} {c : Fin n → Fin n → H} {σ : Equiv.Perm (Fin n)} {C : TwoChartCurve k}

omit [Algebra.FiniteType k H] in
/-- A map of families whose parameters invert `g` factors through the base change to the
localisation at `g`. -/
theorem TwoChartTorsor.Hom.exists_hom_away {R R' : Type u} [CommRing R] [Algebra k R] [CommRing R']
    [Algebra k R'] {g : R} {T : TwoChartTorsor H C R} {V : TwoChartTorsor H C (Localization.Away g)}
    (hV : Hom (IsScalarTower.toAlgHom k R (Localization.Away g)) T V) {f : R →ₐ[k] R'}
    {T' : TwoChartTorsor H C R'} (h : Hom f T T') (hu : IsUnit (f g)) :
    ∃ (f' : Localization.Away g →ₐ[k] R') (h' : Hom f' V T'),
      f'.comp (IsScalarTower.toAlgHom k R (Localization.Away g)) = f ∧
        ∀ x : T.P₀.rows c × T.P₁.rows c, h'.mapPair (hV.mapPair x) = h.mapPair x := by
  let f' : Localization.Away g →ₐ[k] R' :=
    IsLocalization.liftAlgHom (M := Submonoid.powers g) (f := f)
      fun y ↦ by obtain ⟨y, j, rfl⟩ := y; simpa using hu.pow j
  have hf : f'.comp (IsScalarTower.toAlgHom k R (Localization.Away g)) = f :=
    AlgHom.ext fun x ↦ IsLocalization.lift_eq _ x
  obtain ⟨h', hh'⟩ := hV.exists_factor (χ := f') hf.symm h
  exact ⟨f', h', hf, fun x ↦ (Hom.mapPair_comp _ _ _).symm.trans (Hom.mapPair_congr hh' x)⟩

omit [Algebra.FiniteType k H] in
/-- The Gram matrices of the images of sections whose Gram matrices come from other parameters. -/
theorem TwoChartTorsor.IsGram.map_comp {P R R' : Type u} [CommRing P] [Algebra k P] [CommRing R]
    [Algebra k R] [CommRing R'] [Algebra k R'] {G₀ : Matrix (Fin a) (Fin a) (P ⊗[k] C.A₀)}
    {G₁ : Matrix (Fin a) (Fin a) (P ⊗[k] C.A₁)} {χ : P →ₐ[k] R} {f : R →ₐ[k] R'}
    {T : TwoChartTorsor H C R} {T' : TwoChartTorsor H C R'}
    {v : Fin a → T.P₀.rows c × T.P₁.rows c}
    (hG : T.IsGram σ v (G₀.map (Algebra.TensorProduct.map χ (AlgHom.id k C.A₀)))
      (G₁.map (Algebra.TensorProduct.map χ (AlgHom.id k C.A₁)))) (h : Hom f T T') :
    T'.IsGram σ (fun j ↦ h.mapPair (v j))
      (G₀.map (Algebra.TensorProduct.map (f.comp χ) (AlgHom.id k C.A₀)))
      (G₁.map (Algebra.TensorProduct.map (f.comp χ) (AlgHom.id k C.A₁))) := by
  convert hG.map h using 1
  all_goals
    exact Matrix.ext fun i j ↦ by
      rw [Matrix.map_apply, Matrix.map_apply, Matrix.map_apply, ← AlgHom.comp_apply,
        ← Algebra.TensorProduct.map_comp, AlgHom.comp_id]

section

omit [Algebra.FiniteType k H]

variable {P : Type u} [CommRing P] [Algebra k P] {m : ℤ}

/-- A family with generating sections whose Gram matrices come from `G₀`, `G₁` by parameters
inverting `g`, universal among these. -/
structure IsGramFamily (σ : Equiv.Perm (Fin n)) (m : ℤ)
    (G₀ : Matrix (Fin a) (Fin a) (P ⊗[k] C.A₀)) (G₁ : Matrix (Fin a) (Fin a) (P ⊗[k] C.A₁))
    (g : P) {B : Type u} [CommRing B] [Algebra k B] (κ : P →ₐ[k] B) (U : TwoChartTorsor H C B)
    (v : Fin a → U.P₀.rows c × U.P₁.rows c) : Prop where
  /-- The parameter is invertible. -/
  isUnit : IsUnit (κ g)
  /-- The members are sections of the twist. -/
  mem : ∀ i, v i ∈ U.sections c m
  /-- They generate. -/
  isGenerating : U.IsGenerating v
  /-- Their Gram matrices come from those over `P`. -/
  isGram : U.IsGram σ v (G₀.map (Algebra.TensorProduct.map κ (AlgHom.id k C.A₀)))
    (G₁.map (Algebra.TensorProduct.map κ (AlgHom.id k C.A₁)))
  /-- The family is universal. -/
  existsUnique : ∀ (S : Type u) [CommRing S] [Algebra k S] (χ : P →ₐ[k] S)
    (T : TwoChartTorsor H C S) (w : Fin a → T.P₀.rows c × T.P₁.rows c), IsUnit (χ g) →
    (∀ i, w i ∈ T.sections c m) → T.IsGenerating w →
    T.IsGram σ w (G₀.map (Algebra.TensorProduct.map χ (AlgHom.id k C.A₀)))
      (G₁.map (Algebra.TensorProduct.map χ (AlgHom.id k C.A₁))) →
    ∃! ψ : B →ₐ[k] S, ψ.comp κ = χ ∧ ∃ h : Hom ψ U T, ∀ i, h.mapPair (v i) = w i

variable {G₀ : Matrix (Fin a) (Fin a) (P ⊗[k] C.A₀)} {G₁ : Matrix (Fin a) (Fin a) (P ⊗[k] C.A₁)}
  {g : P} {B : Type u} [CommRing B] [Algebra k B] {κ : P →ₐ[k] B} {U : TwoChartTorsor H C B}
  {v : Fin a → U.P₀.rows c × U.P₁.rows c}
  (hext : ∀ (R : Type u) [CommRing R] [Algebra k R] (χ χ' : P →ₐ[k] R),
    G₀.map (Algebra.TensorProduct.map χ (AlgHom.id k C.A₀)) =
      G₀.map (Algebra.TensorProduct.map χ' (AlgHom.id k C.A₀)) →
    G₁.map (Algebra.TensorProduct.map χ (AlgHom.id k C.A₁)) =
      G₁.map (Algebra.TensorProduct.map χ' (AlgHom.id k C.A₁)) → χ = χ')
  (hU : IsGramFamily σ m G₀ G₁ g κ U v)

include hext hU

/-- The parameters of a map from the universal family are determined by the Gram matrices. -/
theorem IsGramFamily.comp_eq {R : Type u} [CommRing R] [Algebra k R] {ψ : B →ₐ[k] R}
    {T : TwoChartTorsor H C R} (h : Hom ψ U T) {w : Fin a → T.P₀.rows c × T.P₁.rows c}
    (hw : ∀ i, h.mapPair (v i) = w i) {χ : P →ₐ[k] R}
    (hG : T.IsGram σ w (G₀.map (Algebra.TensorProduct.map χ (AlgHom.id k C.A₀)))
      (G₁.map (Algebra.TensorProduct.map χ (AlgHom.id k C.A₁)))) : ψ.comp κ = χ := by
  obtain rfl : w = fun i ↦ h.mapPair (v i) := funext fun i ↦ (hw i).symm
  obtain ⟨e₀, e₁⟩ := (hU.isGram.map_comp h).unique hG
  exact hext R _ _ e₀ e₁

/-- Maps from the universal family with the same images of the sections lie over the same map of
parameters. -/
theorem IsGramFamily.eq_of_mapPair_eq (hc : FDComod.IsComatrix (k := k) c) {R : Type u}
    [CommRing R] [Algebra k R] {ψ ψ' : B →ₐ[k] R} {T : TwoChartTorsor H C R} (h : Hom ψ U T)
    (h' : Hom ψ' U T) (he : ∀ i, h.mapPair (v i) = h'.mapPair (v i)) : ψ = ψ' := by
  have hG := hU.isGram.map_comp h
  exact (hU.existsUnique R (ψ.comp κ) T (fun i ↦ h.mapPair (v i)) (hU.isUnit.map ψ)
    (fun i ↦ h.mapPair_mem_sections (hU.mem i)) (h.isGenerating hc hU.isGenerating) hG).unique
    ⟨rfl, h, fun _ ↦ rfl⟩ ⟨hU.comp_eq hext h' (fun i ↦ (he i).symm) hG, h', fun i ↦ (he i).symm⟩

/-- Over any family with generating sections of Gram matrices from `φ`, the locus where it comes
from the universal family with a parameter `g'` inverted is that of one parameter. -/
theorem IsGramFamily.exists_isUnit_iff (hc : FDComod.IsComatrix (k := k) c) {R : Type u}
    [CommRing R] [Algebra k R] {T : TwoChartTorsor H C R}
    {w : Fin a → T.P₀.rows c × T.P₁.rows c} (hw : ∀ i, w i ∈ T.sections c m)
    (hwgen : T.IsGenerating w) {φ : P →ₐ[k] R}
    (hG : T.IsGram σ w (G₀.map (Algebra.TensorProduct.map φ (AlgHom.id k C.A₀)))
      (G₁.map (Algebra.TensorProduct.map φ (AlgHom.id k C.A₁)))) (g' : B) :
    ∃ z : R, ∀ (R' : Type u) [CommRing R'] [Algebra k R'] (f : R →ₐ[k] R')
      (T' : TwoChartTorsor H C R') (h : Hom f T T'),
      IsUnit (f z) ↔ ∃ (ψ : B →ₐ[k] R') (h' : Hom ψ U T'),
        IsUnit (ψ g') ∧ ∀ i, h'.mapPair (v i) = h.mapPair (w i) := by
  let L := Localization.Away (φ g)
  let q : R →ₐ[k] L := IsScalarTower.toAlgHom k R L
  obtain ⟨W, ⟨hW⟩⟩ := T.exists_hom q
  obtain ⟨ψ, ⟨-, h₁, hh₁⟩, -⟩ := hU.existsUnique L (q.comp φ) W (fun i ↦ hW.mapPair (w i))
    (IsLocalization.Away.algebraMap_isUnit (φ g)) (fun i ↦ hW.mapPair_mem_sections (hw i))
    (hW.isGenerating hc hwgen) (hG.map_comp hW)
  obtain ⟨e, z, hz⟩ := IsLocalization.Away.surj (φ g) (ψ g')
  refine ⟨φ g * z, fun R' _ _ f T' h ↦ ?_⟩
  have key : IsUnit (f (φ g)) → ∃ (f' : L →ₐ[k] R') (h₀ : Hom (f'.comp ψ) U T'),
      (IsUnit (f z) ↔ IsUnit (f' (ψ g'))) ∧ ∀ i, h₀.mapPair (v i) = h.mapPair (w i) := by
    intro hu
    obtain ⟨f', e', hf', he⟩ := hW.exists_hom_away (c := c) h hu
    refine ⟨f', e'.comp h₁, ?_,
      fun i ↦ (Hom.mapPair_comp _ _ _).trans ((congrArg _ (hh₁ i)).trans (he (w i)))⟩
    have hz' := congrArg f' hz
    rw [map_mul, map_pow, ← IsScalarTower.toAlgHom_apply k R L (φ g),
      ← IsScalarTower.toAlgHom_apply k R L z, ← AlgHom.comp_apply f' q,
      ← AlgHom.comp_apply f' q, hf'] at hz'
    rw [← hz', IsUnit.mul_iff, and_iff_left (hu.pow _)]
  rw [map_mul, IsUnit.mul_iff]
  constructor
  · rintro ⟨hu, hu'⟩
    obtain ⟨f', h₀, hiff, hh₀⟩ := key hu
    exact ⟨_, h₀, hiff.1 hu', hh₀⟩
  · rintro ⟨ψ', h', hg', hh'⟩
    have hu : IsUnit (f (φ g)) := by
      rw [← AlgHom.comp_apply f φ, ← hU.comp_eq hext h' hh' (hG.map_comp h)]
      exact hU.isUnit.map ψ'
    obtain ⟨f', h₀, hiff, hh₀⟩ := key hu
    refine ⟨hu, hiff.2 ?_⟩
    rwa [← AlgHom.comp_apply f' ψ,
      hU.eq_of_mapPair_eq hext hc h₀ h' fun i ↦ (hh₀ i).trans (hh' i).symm]

/-- Over any family with generating sections of Gram matrices from `φ`, the locus where it comes
from the base change of the universal family inverting `g'` is that of one parameter. -/
theorem IsGramFamily.exists_isUnit_iff_away (hc : FDComod.IsComatrix (k := k) c) {g' : B}
    {V : TwoChartTorsor H C (Localization.Away g')}
    (hV : Hom (IsScalarTower.toAlgHom k B (Localization.Away g')) U V) {R : Type u}
    [CommRing R] [Algebra k R] {T : TwoChartTorsor H C R}
    {w : Fin a → T.P₀.rows c × T.P₁.rows c} (hw : ∀ i, w i ∈ T.sections c m)
    (hwgen : T.IsGenerating w) {φ : P →ₐ[k] R}
    (hG : T.IsGram σ w (G₀.map (Algebra.TensorProduct.map φ (AlgHom.id k C.A₀)))
      (G₁.map (Algebra.TensorProduct.map φ (AlgHom.id k C.A₁)))) :
    ∃ z : R, ∀ (R' : Type u) [CommRing R'] [Algebra k R'] (f : R →ₐ[k] R')
      (T' : TwoChartTorsor H C R') (h : Hom f T T'),
      (IsUnit (f z) ↔ ∃ (ψ : Localization.Away g' →ₐ[k] R') (h' : Hom ψ V T'),
        ∀ i, h'.mapPair (hV.mapPair (v i)) = h.mapPair (w i)) ∧
      ∀ (ψ₀ : B →ₐ[k] R') (h₀ : Hom ψ₀ U T'), IsUnit (ψ₀ g') →
        (∀ i, h₀.mapPair (v i) = h.mapPair (w i)) → IsUnit (f z) := by
  obtain ⟨z, hz⟩ := hU.exists_isUnit_iff hext hc hw hwgen hG g'
  refine ⟨z, fun R' _ _ f T' h ↦ ⟨?_, fun ψ₀ h₀ hu hh₀ ↦ (hz R' f T' h).2 ⟨ψ₀, h₀, hu, hh₀⟩⟩⟩
  rw [hz R' f T' h]
  constructor
  · rintro ⟨ψ₀, h₀, hu, hh₀⟩
    obtain ⟨ψ', h', -, hh'⟩ := hV.exists_hom_away (c := c) h₀ hu
    exact ⟨ψ', h', fun j ↦ (hh' _).trans (hh₀ j)⟩
  · rintro ⟨ψ', h', hh'⟩
    exact ⟨_, h'.comp hV, (IsLocalization.Away.algebraMap_isUnit g').map ψ',
      fun j ↦ (Hom.mapPair_comp _ _ _).trans (hh' j)⟩

/-- Maps from a base change of the universal family with the same images of the sections are
equal. -/
theorem IsGramFamily.eq_of_mapPair_eq_away (hc : FDComod.IsComatrix (k := k) c)
    (htop : Algebra.adjoin k (Set.range fun p : Fin n × Fin n ↦ c p.1 p.2) = ⊤) {g' : B}
    {V : TwoChartTorsor H C (Localization.Away g')}
    (hV : Hom (IsScalarTower.toAlgHom k B (Localization.Away g')) U V) {R : Type u}
    [CommRing R] [Algebra k R] {T : TwoChartTorsor H C R}
    {φ φ' : Localization.Away g' →ₐ[k] R} (h : Hom φ V T) (h' : Hom φ' V T)
    (he : ∀ i, h.mapPair (hV.mapPair (v i)) = h'.mapPair (hV.mapPair (v i))) :
    φ = φ' ∧ h.map₀ = h'.map₀ ∧ h.map₁ = h'.map₁ ∧ h.map = h'.map := by
  have e : φ = φ' :=
    IsLocalization.algHom_ext (Submonoid.powers g')
      (hU.eq_of_mapPair_eq hext hc (h.comp hV) (h'.comp hV) fun j ↦
        (Hom.mapPair_comp _ _ _).trans ((he j).trans (Hom.mapPair_comp _ _ _).symm))
  subst e
  rw [Hom.eq_of_mapPair_eq hc htop (hV.isGenerating hc hU.isGenerating) h h' he]
  exact ⟨rfl, rfl, rfl, rfl⟩

end

omit [Algebra.FiniteType k H] in
/-- Sections of a twist have Gram matrices coming from the algebra of twisted matrices with
vanishing minors of size `n + 1`. -/
theorem exists_isGram_point {P : Type u} [CommRing P] [Algebra k P]
    {G₀ : Matrix (Fin a) (Fin a) (P ⊗[k] C.A₀)} {G₁ : Matrix (Fin a) (Fin a) (P ⊗[k] C.A₁)}
    (hσ : IsSelfPairing c σ) {R : Type u} [CommRing R] [Algebra k R] {T : TwoChartTorsor H C R}
    {m : ℤ} {w : Fin a → T.P₀.rows c × T.P₁.rows c} (hw : ∀ i, w i ∈ T.sections c m)
    (huniv : ∀ (M₀ : Matrix (Fin a) (Fin a) (R ⊗[k] C.A₀))
      (M₁ : Matrix (Fin a) (Fin a) (R ⊗[k] C.A₁)), C.IsTwistedMatrix (2 * m) M₀ M₁ →
      (∀ f g : Fin (n + 1) → Fin a, (M₀.submatrix f g).det = 0 ∧ (M₁.submatrix f g).det = 0) →
      ∃! φ : P →ₐ[k] R, G₀.map (Algebra.TensorProduct.map φ (AlgHom.id k C.A₀)) = M₀ ∧
        G₁.map (Algebra.TensorProduct.map φ (AlgHom.id k C.A₁)) = M₁) :
    ∃ φ : P →ₐ[k] R, T.IsGram σ w (G₀.map (Algebra.TensorProduct.map φ (AlgHom.id k C.A₀)))
      (G₁.map (Algebra.TensorProduct.map φ (AlgHom.id k C.A₁))) := by
  obtain ⟨M₀, M₁, hM⟩ := exists_isGram T hσ w
  obtain ⟨φ, ⟨rfl, rfl⟩, -⟩ := huniv M₀ M₁ (hM.map_res hw) fun f f' ↦
    ⟨HopfAlgebra.AffineTorsor.det_gram_submatrix_eq_zero hM.1 f f',
      HopfAlgebra.AffineTorsor.det_gram_submatrix_eq_zero hM.2 f f'⟩
  exact ⟨φ, hM⟩

omit [Algebra.FiniteType k H] in
/-- Over a family with a frame the loci where it comes from the universal families are those of
parameters generating the unit ideal: at every closed point the rank and the frame locus are
met. -/
private theorem exists_cover (hc : FDComod.IsComatrix (k := k) c) {P : Type u} [CommRing P]
    [Algebra k P] {G₀ : Matrix (Fin a) (Fin a) (P ⊗[k] C.A₀)}
    {G₁ : Matrix (Fin a) (Fin a) (P ⊗[k] C.A₁)} {m : ℤ} {R : Type u} [CommRing R] [Algebra k R]
    {T : TwoChartTorsor H C R} {w : Fin a → T.P₀.rows c × T.P₁.rows c}
    (hTs : Function.Surjective (T.cech c (m - 1))) (hw : T.IsFrame c m w) {φ : P →ₐ[k] R}
    (hM : T.IsGram σ w (G₀.map (Algebra.TensorProduct.map φ (AlgHom.id k C.A₀)))
      (G₁.map (Algebra.TensorProduct.map φ (AlgHom.id k C.A₁)))) {s : Finset P}
    (hsK : ∀ (K : Type u) [Field K] [Algebra k K] (φ : P →ₐ[k] K),
      Ideal.span (Set.range fun fg : (Fin n → Fin a) × (Fin n → Fin a) ↦
        ((G₀.map (Algebra.TensorProduct.map φ (AlgHom.id k C.A₀))).submatrix fg.1 fg.2).det) = ⊤ →
      Ideal.span (Set.range fun fg : (Fin n → Fin a) × (Fin n → Fin a) ↦
        ((G₁.map (Algebra.TensorProduct.map φ (AlgHom.id k C.A₁))).submatrix fg.1 fg.2).det) = ⊤ →
      ∃ g ∈ s, φ g ≠ 0)
    {B : s → Type u} [∀ g, CommRing (B g)] [∀ g, Algebra k (B g)] {κ : ∀ g, P →ₐ[k] B g}
    {U : ∀ g, TwoChartTorsor H C (B g)} {v : ∀ g, Fin a → (U g).P₀.rows c × (U g).P₁.rows c}
    (hU : ∀ g, IsGramFamily σ m G₀ G₁ g.1 (κ g) (U g) (v g)) {t : ∀ g, Finset (B g)}
    (htK : ∀ g (K : Type u) [Field K] [Algebra k K] (f₀ : B g →ₐ[k] K)
      (T₀ : TwoChartTorsor H C K) (h₀ : Hom f₀ (U g) T₀),
      Function.Surjective (T₀.cech c (m - 1)) → T₀.IsFrame c m (h₀.mapPair ∘ v g) →
        ∃ g' ∈ t g, f₀ g' ≠ 0)
    (hext : ∀ (R : Type u) [CommRing R] [Algebra k R] (χ χ' : P →ₐ[k] R),
      G₀.map (Algebra.TensorProduct.map χ (AlgHom.id k C.A₀)) =
        G₀.map (Algebra.TensorProduct.map χ' (AlgHom.id k C.A₀)) →
      G₁.map (Algebra.TensorProduct.map χ (AlgHom.id k C.A₁)) =
        G₁.map (Algebra.TensorProduct.map χ' (AlgHom.id k C.A₁)) → χ = χ')
    {V : ∀ i : (g : s) × t g, TwoChartTorsor H C (Localization.Away (i.2 : B i.1))}
    (hV : ∀ i, Hom (IsScalarTower.toAlgHom k (B i.1) (Localization.Away (i.2 : B i.1))) (U i.1)
      (V i)) :
    ∃ z : (g : s) × t g → R, Ideal.span (Set.range z) = ⊤ ∧
      ∀ (i : (g : s) × t g) (R' : Type u) [CommRing R'] [Algebra k R'] (f : R →ₐ[k] R')
        (T' : TwoChartTorsor H C R') (h : Hom f T T'),
        IsUnit (f (z i)) ↔ ∃ (ψ : Localization.Away (i.2 : B i.1) →ₐ[k] R') (h' : Hom ψ (V i) T'),
          ∀ j, h'.mapPair ((hV i).mapPair (v i.1 j)) = h.mapPair (w j) := by
  have hwgen := isGenerating_of_isFrame hc hTs hw
  choose z hz using fun i : (g : s) × t g ↦
    (hU i.1).exists_isUnit_iff_away hext hc (hV i) hw.mem hwgen hM
  refine ⟨z, ?_, fun i R' _ _ f T' h ↦ (hz i R' f T' h).1⟩
  by_contra hne
  obtain ⟨p, hp, hle⟩ := Ideal.exists_le_maximal _ hne
  let := Ideal.Quotient.field p
  obtain ⟨T', ⟨h⟩⟩ := T.exists_hom (Ideal.Quotient.mkₐ k p)
  have hgen' := h.isGenerating hc hwgen
  have hG' := hM.map_comp h
  obtain ⟨g, hg, hgne⟩ := hsK (R ⧸ p) _
    (HopfAlgebra.AffineTorsor.span_det_gram_eq_top hG'.1 hc hgen'.1)
    (HopfAlgebra.AffineTorsor.span_det_gram_eq_top hG'.2 hc hgen'.2)
  obtain ⟨ψ₀, ⟨-, h₀, hh₀⟩, -⟩ := (hU ⟨g, hg⟩).existsUnique (R ⧸ p) _ T'
    (fun j ↦ h.mapPair (w j)) (IsUnit.mk0 _ hgne)
    (fun j ↦ h.mapPair_mem_sections (hw.mem j)) hgen' hG'
  obtain ⟨g', hg', hne'⟩ := htK ⟨g, hg⟩ (R ⧸ p) _ T' h₀ (h.surjective_cech hc hTs) (by
    rw [show h₀.mapPair ∘ v ⟨g, hg⟩ = h.mapPair ∘ w from funext hh₀]
    exact h.isFrame hc (surjective_cech_mono hTs (by omega)) hw)
  refine ((hz ⟨⟨g, hg⟩, g', hg'⟩ (R ⧸ p) _ T' h).2 ψ₀ h₀ (IsUnit.mk0 _ hne') hh₀).ne_zero ?_
  exact Ideal.Quotient.eq_zero_iff_mem.2 (hle (Ideal.subset_span ⟨_, rfl⟩))

/-- Finitely many universal framed families exist. -/
theorem exists_universalFrames (hσ : IsSelfPairing c σ) (hc : FDComod.IsComatrix (k := k) c)
    {μ : H →ₗ[k] k} (hμ : IsNormalizedIntegral μ)
    (htop : Algebra.adjoin k (Set.range fun p : Fin n × Fin n ↦ c p.1 p.2) = ⊤) (m : ℤ) (a : ℕ) :
    ∃ F : UniversalFrames C c m a, Finite F.ι := by
  classical
  obtain ⟨P, _, _, _, G₀, G₁, hG, hGn, huniv⟩ := C.exists_matrixAlgebra (2 * m) a (n + 1)
  have : IsNoetherianRing P := Algebra.FiniteType.isNoetherianRing k P
  have hext : ∀ (R : Type u) [CommRing R] [Algebra k R] (χ χ' : P →ₐ[k] R),
      G₀.map (Algebra.TensorProduct.map χ (AlgHom.id k C.A₀)) =
        G₀.map (Algebra.TensorProduct.map χ' (AlgHom.id k C.A₀)) →
      G₁.map (Algebra.TensorProduct.map χ (AlgHom.id k C.A₁)) =
        G₁.map (Algebra.TensorProduct.map χ' (AlgHom.id k C.A₁)) → χ = χ' := by
    intro R _ _ χ χ' e₀ e₁
    refine (huniv R _ _ (hG.map χ') fun f f' ↦ ⟨?_, ?_⟩).unique ⟨e₀, e₁⟩ ⟨rfl, rfl⟩ <;>
      rw [Matrix.submatrix_map, ← AlgHom.mapMatrix_apply, ← AlgHom.map_det]
    · rw [(hGn f f').1, map_zero]
    · rw [(hGn f f').2, map_zero]
  obtain ⟨s, hs, hsK⟩ := TwoChartCurve.exists_rankLocus hG n
  choose B cB aB κ U v hfp hκ hv hgen hgram hB using fun g : s ↦
    exists_gramAlgebra_away hσ hc hμ htop hG hGn (hs g g.2).1 (hs g g.2).2
  have hU : ∀ g, IsGramFamily σ m G₀ G₁ g.1 (κ g) (U g) (v g) := fun g ↦
    ⟨hκ g, hv g, hgen g, hgram g, hB g⟩
  have hN : ∀ g, IsNoetherianRing (B g) := fun g ↦
    haveI := hfp g
    Algebra.FiniteType.isNoetherianRing k (B g)
  choose t ht htK using fun g ↦
    @exists_frameLocus k H _ _ _ n a c C (B g) _ _ m (hN g) hc (U g) (v g) (hv g)
  have hfpL : ∀ i : (g : s) × t g,
      Algebra.FinitePresentation k (Localization.Away (i.2 : B i.1)) := fun i ↦
    haveI := hfp i.1
    inferInstance
  choose V hV' using fun i : (g : s) × t g ↦
    (U i.1).exists_hom (IsScalarTower.toAlgHom k (B i.1) (Localization.Away (i.2 : B i.1)))
  have hV := fun i ↦ (hV' i).some
  have hgood := fun i : (g : s) × t g ↦ ht i.1 i.2 i.2.2 _ _ (V i) (hV i)
    (IsLocalization.Away.algebraMap_isUnit _)
  refine ⟨{
    ι := (g : s) × t g
    B := fun i ↦ Localization.Away (i.2 : B i.1)
    finitePresentation := hfpL
    U := V
    v := fun i j ↦ (hV i).mapPair (v i.1 j)
    surjective_cech := fun i ↦ (hgood i).1
    isFrame := fun i ↦ (hgood i).2
    cover := ?_
    ext := ?_ }, (inferInstance : Finite ((g : s) × t g))⟩
  · intro R _ _ T w hTs hw
    have hgram' := exists_isGram_point (m := m) (P := P) (G₀ := G₀) (G₁ := G₁) (T := T) (w := w) hσ
    have hM' := hgram' hw.mem (huniv R)
    obtain ⟨φ, hM⟩ := hM'
    exact exists_cover hc hTs hw hM hsK hU htK hext hV
  · exact fun i R' _ _ T' φ φ' h h' he ↦
      (hU i.1).eq_of_mapPair_eq_away hext hc htop (hV i) h h' he

/-- The universal framed families exist. -/
theorem nonempty_universalFrames (hσ : IsSelfPairing c σ) (hc : FDComod.IsComatrix (k := k) c)
    {μ : H →ₗ[k] k} (hμ : IsNormalizedIntegral μ)
    (htop : Algebra.adjoin k (Set.range fun p : Fin n × Fin n ↦ c p.1 p.2) = ⊤) (m : ℤ) (a : ℕ) :
    Nonempty (UniversalFrames C c m a) :=
  ⟨(exists_universalFrames hσ hc hμ htop m a).choose⟩

end ClassicalLanglands.BunG
