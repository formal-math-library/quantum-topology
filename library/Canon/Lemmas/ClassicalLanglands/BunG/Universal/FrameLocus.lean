/-
Families over the rank locus and the locus of frames.
-/
import Canon.Lemmas.ClassicalLanglands.BunG.Universal.GeneralizedInverse
import Canon.Lemmas.ClassicalLanglands.BunG.Universal.Generation
import Canon.Lemmas.ClassicalLanglands.BunG.Universal.GramAlgebra
import Canon.Lemmas.ClassicalLanglands.BunG.Universal.RankLocus

/-!
# The rank locus and the frame locus

Over a basic open set of the rank locus of twisted matrices the families with generating sections
of this Gram matrix are represented by an algebra of finite presentation, and in a noetherian
family finitely many parameters cut out where given sections form a frame.

* `ClassicalLanglands.BunG.exists_gramAlgebra_away`: the families over the basic open set.
* `ClassicalLanglands.BunG.TwoChartTorsor.exists_frameLocus`: the locus of frames.
-/

noncomputable section

open TensorProduct Matrix RightComodule
open HopfAlgebra (IsSelfPairing)
open ClassicalLanglands.Picard (TwoChartCurve)

universe u

namespace ClassicalLanglands.Picard.TwoChartCurve

variable {k : Type u} [Field k] {C : TwoChartCurve k}

/-- A change of parameters carries twisted matrices to twisted matrices. -/
theorem IsTwistedMatrix.map {m : ℤ} {a : ℕ} {R R' : Type u} [CommRing R] [Algebra k R]
    [CommRing R'] [Algebra k R'] {G₀ : Matrix (Fin a) (Fin a) (R ⊗[k] C.A₀)}
    {G₁ : Matrix (Fin a) (Fin a) (R ⊗[k] C.A₁)} (h : C.IsTwistedMatrix m G₀ G₁)
    (f : R →ₐ[k] R') :
    C.IsTwistedMatrix m (G₀.map (Algebra.TensorProduct.map f (AlgHom.id k C.A₀)))
      (G₁.map (Algebra.TensorProduct.map f (AlgHom.id k C.A₁))) := fun i j ↦ by
  rw [Matrix.map_apply, Matrix.map_apply, ← BunG.TwoChartTorsor.map_res, h i j, map_mul,
    BunG.TwoChartTorsor.map_coord_zpow, BunG.TwoChartTorsor.map_res]

end ClassicalLanglands.Picard.TwoChartCurve

namespace ClassicalLanglands.BunG

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {n a : ℕ}
  {c : Fin n → Fin n → H} {σ : Equiv.Perm (Fin n)} {C : TwoChartCurve k} {R : Type u} [CommRing R]
  [Algebra k R] {m : ℤ}

/-- A map of families carries sections of a twist to sections. -/
theorem TwoChartTorsor.Hom.mapPair_mem_sections {R' : Type u} [CommRing R'] [Algebra k R']
    {f : R →ₐ[k] R'} {T : TwoChartTorsor H C R} {T' : TwoChartTorsor H C R'} (h : Hom f T T')
    {x : T.P₀.rows c × T.P₁.rows c} (hx : x ∈ T.sections c m) :
    h.mapPair x ∈ T'.sections c m := by
  rw [LinearMap.mem_ker] at hx ⊢
  rw [h.cech_mapPair, hx, map_zero]

/-- The Gram matrices of sections are unique. -/
theorem TwoChartTorsor.IsGram.unique {T : TwoChartTorsor H C R}
    {v : Fin a → T.P₀.rows c × T.P₁.rows c} {G₀ G₀' : Matrix (Fin a) (Fin a) (R ⊗[k] C.A₀)}
    {G₁ G₁' : Matrix (Fin a) (Fin a) (R ⊗[k] C.A₁)} (h : T.IsGram σ v G₀ G₁)
    (h' : T.IsGram σ v G₀' G₁') : G₀ = G₀' ∧ G₁ = G₁' := by
  have := T.P₀.isTorsor.faithfullyFlat
  have := T.P₁.isTorsor.faithfullyFlat
  exact ⟨Matrix.ext fun i j ↦ FaithfulSMul.algebraMap_injective (R ⊗[k] C.A₀) T.P₀
      ((h.1 i j).trans (h'.1 i j).symm),
    Matrix.ext fun i j ↦ FaithfulSMul.algebraMap_injective (R ⊗[k] C.A₁) T.P₁
      ((h.2 i j).trans (h'.2 i j).symm)⟩

/-- Over the part of the parameters of twisted matrices with vanishing minors of size `n + 1`
where a multiple `g` of the minors of size `n` on both charts is invertible, the families with
generating sections having these Gram matrices are represented by an algebra of finite
presentation over `k`. -/
theorem exists_gramAlgebra_away [Algebra.FiniteType k H] [Algebra.FinitePresentation k R]
    (hσ : IsSelfPairing c σ) (hc : FDComod.IsComatrix (k := k) c) {μ : H →ₗ[k] k}
    (hμ : IsNormalizedIntegral μ)
    (htop : Algebra.adjoin k (Set.range fun p : Fin n × Fin n ↦ c p.1 p.2) = ⊤)
    {G₀ : Matrix (Fin a) (Fin a) (R ⊗[k] C.A₀)} {G₁ : Matrix (Fin a) (Fin a) (R ⊗[k] C.A₁)}
    (hG : C.IsTwistedMatrix (2 * m) G₀ G₁)
    (hGn : ∀ f g : Fin (n + 1) → Fin a,
      (G₀.submatrix f g).det = 0 ∧ (G₁.submatrix f g).det = 0)
    {g : R} (hg₀ : algebraMap R (R ⊗[k] C.A₀) g ∈ Ideal.span (Set.range
      fun p : (Fin n → Fin a) × (Fin n → Fin a) ↦ (G₀.submatrix p.1 p.2).det))
    (hg₁ : algebraMap R (R ⊗[k] C.A₁) g ∈ Ideal.span (Set.range
      fun p : (Fin n → Fin a) × (Fin n → Fin a) ↦ (G₁.submatrix p.1 p.2).det)) :
    ∃ (B : Type u) (_ : CommRing B) (_ : Algebra k B) (κ : R →ₐ[k] B) (U : TwoChartTorsor H C B)
      (v : Fin a → U.P₀.rows c × U.P₁.rows c),
      Algebra.FinitePresentation k B ∧ IsUnit (κ g) ∧ (∀ i, v i ∈ U.sections c m) ∧
      U.IsGenerating v ∧
      U.IsGram σ v (G₀.map (Algebra.TensorProduct.map κ (AlgHom.id k C.A₀)))
        (G₁.map (Algebra.TensorProduct.map κ (AlgHom.id k C.A₁))) ∧
      ∀ (S : Type u) [CommRing S] [Algebra k S] (χ : R →ₐ[k] S) (T : TwoChartTorsor H C S)
        (w : Fin a → T.P₀.rows c × T.P₁.rows c), IsUnit (χ g) → (∀ i, w i ∈ T.sections c m) →
        T.IsGenerating w →
        T.IsGram σ w (G₀.map (Algebra.TensorProduct.map χ (AlgHom.id k C.A₀)))
          (G₁.map (Algebra.TensorProduct.map χ (AlgHom.id k C.A₁))) →
        ∃! ψ : B →ₐ[k] S, ψ.comp κ = χ ∧
          ∃ h : TwoChartTorsor.Hom ψ U T, ∀ i, h.mapPair (v i) = w i := by
  classical
  let L := Localization.Away g
  let loc : R →ₐ[k] L := IsScalarTower.toAlgHom k R L
  have hu : IsUnit (loc g) := IsLocalization.Away.algebraMap_isUnit g
  have key : ∀ {A : Type u} [CommRing A] [Algebra k A] (G : Matrix (Fin a) (Fin a) (R ⊗[k] A)),
      algebraMap R (R ⊗[k] A) g ∈ Ideal.span (Set.range
        fun p : (Fin n → Fin a) × (Fin n → Fin a) ↦ (G.submatrix p.1 p.2).det) →
      (∀ f f' : Fin (n + 1) → Fin a, (G.submatrix f f').det = 0) →
      ∃ K, G.map (Algebra.TensorProduct.map loc (AlgHom.id k A)) * K *
          G.map (Algebra.TensorProduct.map loc (AlgHom.id k A)) =
        G.map (Algebra.TensorProduct.map loc (AlgHom.id k A)) := by
    intro A _ _ G hgG hG0
    refine Matrix.exists_mul_mul_eq_self_of_minors _ n ?_ fun f f' ↦ ?_
    · refine Ideal.eq_top_of_isUnit_mem _ (x := algebraMap L (L ⊗[k] A) (loc g)) ?_
        (hu.map (algebraMap L (L ⊗[k] A)))
      have h := Ideal.mem_map_of_mem (Algebra.TensorProduct.map loc (AlgHom.id k A)) hgG
      rw [Ideal.map_span, ← Set.range_comp] at h
      show loc g ⊗ₜ[k] (1 : A) ∈ _
      simpa [Function.comp_def, AlgHom.map_det, Matrix.submatrix_map] using h
    · have h := congrArg (Algebra.TensorProduct.map loc (AlgHom.id k A)) (hG0 f f')
      rwa [map_zero, AlgHom.map_det, AlgHom.mapMatrix_apply, ← Matrix.submatrix_map] at h
  obtain ⟨K₀, hK₀⟩ := key G₀ hg₀ fun f f' ↦ (hGn f f').1
  obtain ⟨K₁, hK₁⟩ := key G₁ hg₁ fun f f' ↦ (hGn f f').2
  obtain ⟨B, _, _, _, _, U, v, hB, hv, hgen, hgram, huniv⟩ :=
    exists_gramAlgebra hσ hc hμ htop hK₀ hK₁ (hG.map loc)
  let ιB := IsScalarTower.toAlgHom k L B
  have hmap : ∀ {S : Type u} [CommRing S] [Algebra k S] (f : L →ₐ[k] S) {A : Type u} [CommRing A]
      [Algebra k A] (G : Matrix (Fin a) (Fin a) (R ⊗[k] A)),
      (G.map (Algebra.TensorProduct.map loc (AlgHom.id k A))).map
          (Algebra.TensorProduct.map f (AlgHom.id k A)) =
        G.map (Algebra.TensorProduct.map (f.comp loc) (AlgHom.id k A)) := fun f _ _ _ G ↦
    Matrix.ext fun i j ↦ by
      rw [Matrix.map_apply, Matrix.map_apply, Matrix.map_apply, ← AlgHom.comp_apply,
        ← Algebra.TensorProduct.map_comp, AlgHom.comp_id]
  rw [hmap, hmap] at hgram
  refine ⟨B, inferInstance, inferInstance, ιB.comp loc, U, v, .trans k L B, hu.map ιB, hv, hgen,
    hgram, fun S _ _ χ T w hχ hw hwgen hwG ↦ ?_⟩
  let χ' : L →ₐ[k] S := IsLocalization.liftAlgHom (M := Submonoid.powers g) (f := χ)
    fun y ↦ by obtain ⟨y, j, rfl⟩ := y; simpa using hχ.pow j
  have hχ' : χ'.comp loc = χ := AlgHom.ext fun x ↦ IsLocalization.lift_eq _ x
  let : Algebra L S := χ'.toRingHom.toAlgebra
  have : IsScalarTower k L S := IsScalarTower.of_algHom χ'
  have hto : IsScalarTower.toAlgHom k L S = χ' := AlgHom.ext fun _ ↦ rfl
  obtain ⟨ψ, ⟨h, hh⟩, huniq⟩ := huniv S T w hw hwgen (by rwa [hto, hmap, hmap, hχ'])
  refine ⟨ψ.restrictScalars k, ⟨?_, h, hh⟩, fun ψ' ⟨hψ', h', hh'⟩ ↦ ?_⟩
  · rw [← AlgHom.comp_assoc, show (ψ.restrictScalars k).comp ιB = χ' from AlgHom.ext ψ.commutes,
      hχ']
  · have e : ψ'.comp ιB = χ' :=
      IsLocalization.algHom_ext (Submonoid.powers g) (AlgHom.ext fun x ↦
        (AlgHom.congr_fun hψ' x).trans (IsLocalization.lift_eq _ x).symm)
    let ψL : B →ₐ[L] S := { ψ' with commutes' := fun x ↦ AlgHom.congr_fun e x }
    exact (AlgHom.ext fun _ ↦ rfl : ψ' = ψL.restrictScalars k).trans
      (congrArg (AlgHom.restrictScalars k) (huniq ψL ⟨h', hh'⟩))

/-- In a family over a noetherian ring finitely many parameters cut out where given sections of
the twist `m` form a frame without first cohomology at `m - 1`. -/
theorem TwoChartTorsor.exists_frameLocus [IsNoetherianRing R]
    (hc : FDComod.IsComatrix (k := k) c) {T : TwoChartTorsor H C R}
    {v : Fin a → T.P₀.rows c × T.P₁.rows c} (hv : ∀ i, v i ∈ T.sections c m) :
    ∃ s : Finset R,
      (∀ g ∈ s, ∀ (R' : Type u) [CommRing R'] [Algebra k R'] (f : R →ₐ[k] R')
        (T' : TwoChartTorsor H C R') (h : Hom f T T'), IsUnit (f g) →
          Function.Surjective (T'.cech c (m - 1)) ∧ T'.IsFrame c m (h.mapPair ∘ v)) ∧
      ∀ (K : Type u) [Field K] [Algebra k K] (f₀ : R →ₐ[k] K) (T₀ : TwoChartTorsor H C K)
        (h₀ : Hom f₀ T T₀), Function.Surjective (T₀.cech c (m - 1)) →
          T₀.IsFrame c m (h₀.mapPair ∘ v) → ∃ g ∈ s, f₀ g ≠ 0 := by
  let S : Set R := {g | ∀ (R' : Type u) [CommRing R'] [Algebra k R'] (f : R →ₐ[k] R')
    (T' : TwoChartTorsor H C R') (h : Hom f T T'), IsUnit (f g) →
      Function.Surjective (T'.cech c (m - 1)) ∧ T'.IsFrame c m (h.mapPair ∘ v)}
  obtain ⟨s, hsS, hs⟩ :=
    (Submodule.fg_span_iff_fg_span_finset_subset S).1 (IsNoetherian.noetherian (Ideal.span S))
  refine ⟨s, fun g hg ↦ hsS hg, fun K _ _ f₀ T₀ h₀ hT₀ hv₀ ↦ ?_⟩
  by_contra! h0
  obtain ⟨g, hg, hgood⟩ := TwoChartTorsor.exists_isFrame_of_field hc hv h₀ hT₀ hv₀
  refine hg ((?_ : Ideal.span S ≤ RingHom.ker f₀) (Ideal.subset_span fun R' _ _ f T' h hu ↦
    ⟨(hgood R' f T' h hu).1, (hgood R' f T' h hu).2.1⟩))
  rw [← Ideal.submodule_span_eq, hs]
  exact Ideal.span_le.2 h0

end ClassicalLanglands.BunG
