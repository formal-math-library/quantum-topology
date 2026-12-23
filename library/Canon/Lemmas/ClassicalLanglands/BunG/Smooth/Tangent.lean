/-
The dimension of the tangent spaces of the parameters of universal framed families.
-/
import Canon.Lemmas.ClassicalLanglands.BunG.Smooth.TangentMaps
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Tangent spaces of universal framed families

Suppose that at a point of the parameters of a universal framed family with `a` frame members the
deformations of the family `T₀` over `k ⊕ W` have classes in `W ⊗ Q`, naturally in `W` and zero
exactly for the trivial ones, and that the trivialisations of the trivial deformation over
`k ⊕ k` form a space `S`.  Then the point derivations, the frames at first order, `S` and `Q`
form an exact sequence `0 → S → gl_a → T → Q → 0`, so `dim T + dim S = a² + dim Q`.

* `ClassicalLanglands.BunG.UniversalFrames.finrank_derivation_add`: the dimension count.
-/

noncomputable section

open TensorProduct
open ClassicalLanglands.Picard (TwoChartCurve)

universe u

namespace ClassicalLanglands.BunG.UniversalFrames

open TwoChartTorsor

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H] {C : TwoChartCurve k}
  {n : ℕ} {c : Fin n → Fin n → H} {m : ℤ} {a : ℕ} (F : UniversalFrames C c m a) (i : F.ι)
  [Algebra (F.B i) k] [IsScalarTower k (F.B i) k] {T₀ : TwoChartTorsor H C k}
  {T₁ : TwoChartTorsor H C (TrivSqZeroExt k k)}
  {h₀ : TwoChartTorsor.Hom (IsScalarTower.toAlgHom k (F.B i) k) (F.U i) T₀}

/-- If the pullback along a derivation is trivial the derivation comes from frames. -/
theorem exists_eq_derivationOfFrames (hc : FDComod.IsComatrix (k := k) c)
    (s₁ : TwoChartTorsor.Hom (TrivSqZeroExt.inlAlgHom k k k) T₀ T₁)
    {ρ : Matrix (Fin a) (Fin a) k →ₗ[k] Derivation k (F.B i) k}
    (hρ : ∀ X, ∃ (ψ : F.B i →ₐ[k] TrivSqZeroExt k k) (h : TwoChartTorsor.Hom ψ (F.U i) T₁),
      (∀ x, (ψ x).snd = ρ X x) ∧ h.mapPair ∘ F.v i =
        T₁.twistFrame c (oneAddInr k X).1 (s₁.mapPair ∘ h₀.mapPair ∘ F.v i))
    {D : Derivation k (F.B i) k} {ψ : F.B i →ₐ[k] TrivSqZeroExt k k}
    (hD : ∀ x, (ψ x).snd = D x) {T : TwoChartTorsor H C (TrivSqZeroExt k k)}
    (hT : TwoChartTorsor.Hom ψ (F.U i) T)
    {r : TwoChartTorsor.Hom (TrivSqZeroExt.fstHom k k k) T T₀} (hr : (r.comp hT).maps = h₀.maps)
    {s : TwoChartTorsor.Hom (TrivSqZeroExt.inlAlgHom k k k) T₀ T}
    (hs : (r.comp s).maps = (Hom.id T₀).maps) : ∃ X, ρ X = D := by
  have hU := F.surjective_cech_twist i
  obtain ⟨X, hX, -⟩ := existsUnique_oneAddInr hc r s hs (h₀.surjective_cech hc hU)
    (h₀.isFrame hc hU (F.isFrame i)) (hT.isFrame hc hU (F.isFrame i))
    (Hom.mapPair_comp_eq hr (F.v i))
  obtain ⟨φ, h, hφ, hXv⟩ := hρ X
  obtain ⟨g, hg⟩ :=
    s₁.exists_factor (χ := AlgHom.id k (TrivSqZeroExt k k)) (AlgHom.id_comp _).symm s
  have heq := (F.maps_eq i (g.comp h) hT <|
    (Hom.mapPair_comp_eq (e := g.comp h) rfl (F.v i)).symm.trans <|
      ((congrArg (g.mapPair ∘ ·) hXv).trans (g.mapPair_twistFrame _ _)).trans <|
        (congrArg₂ (T.twistFrame c) (Matrix.map_id _) (Hom.mapPair_comp_eq hg _)).trans hX).1
  refine ⟨X, Derivation.ext fun x ↦ ?_⟩
  rw [← hD x, ← DFunLike.congr_fun heq x]
  exact (hφ x).symm

/-- The trivialisations of the trivial deformation are the frames with zero derivation. -/
theorem range_eq_ker_derivationOfFrames
    {r₁ : TwoChartTorsor.Hom (TrivSqZeroExt.fstHom k k k) T₁ T₀} {S : Type u} [AddCommGroup S]
    [Module k S] (e : S → TwoChartTorsor.Hom (TrivSqZeroExt.inlAlgHom k k k) T₀ T₁)
    (he_surj : ∀ s : TwoChartTorsor.Hom (TrivSqZeroExt.inlAlgHom k k k) T₀ T₁,
      (r₁.comp s).maps = (Hom.id T₀).maps → ∃ σ, (e σ).maps = s.maps)
    (he_inj : ∀ σ σ', (e σ).maps = (e σ').maps → σ = σ')
    {L : S →ₗ[k] Matrix (Fin a) (Fin a) k}
    (hL : ∀ σ X, L σ = X ↔ T₁.twistFrame c (oneAddInr k X).1
      ((e 0).mapPair ∘ h₀.mapPair ∘ F.v i) = (e σ).mapPair ∘ h₀.mapPair ∘ F.v i)
    {ρ : Matrix (Fin a) (Fin a) k →ₗ[k] Derivation k (F.B i) k}
    (hρ : ∀ X, ∃ (ψ : F.B i →ₐ[k] TrivSqZeroExt k k) (h : TwoChartTorsor.Hom ψ (F.U i) T₁),
      (TrivSqZeroExt.fstHom k k k).comp ψ = IsScalarTower.toAlgHom k (F.B i) k ∧
        (∀ x, (ψ x).snd = ρ X x) ∧ (r₁.comp h).maps = h₀.maps ∧ h.mapPair ∘ F.v i =
          T₁.twistFrame c (oneAddInr k X).1 ((e 0).mapPair ∘ h₀.mapPair ∘ F.v i)) :
    Function.Injective L ∧ LinearMap.range L = LinearMap.ker ρ := by
  have hcomp : ∀ σ, ((e σ).comp h₀).mapPair ∘ F.v i = (e σ).mapPair ∘ h₀.mapPair ∘ F.v i :=
    fun σ ↦ (Hom.mapPair_comp_eq (e := (e σ).comp h₀) rfl _).symm
  refine ⟨(injective_iff_map_eq_zero _).2 fun σ hσ ↦ ?_, le_antisymm ?_ fun X hX ↦ ?_⟩
  · have h₁ := (hL σ 0).1 hσ
    simp only [oneAddInr_zero, Units.val_one, twistFrame_one] at h₁
    exact he_inj σ 0 (h₀.maps_eq_of_comp rfl (F.maps_eq i ((e σ).comp h₀) ((e 0).comp h₀)
      ((hcomp σ).trans (h₁.symm.trans (hcomp 0).symm))).2)
  · rintro _ ⟨σ, rfl⟩
    obtain ⟨ψ, h, -, hψ, -, hX⟩ := hρ (L σ)
    have hh := (F.maps_eq i h ((e σ).comp h₀)
      (hX.trans (((hL σ _).1 rfl).trans (hcomp σ).symm))).1
    refine LinearMap.mem_ker.2 (Derivation.ext fun x ↦ ?_)
    rw [← hψ x, hh]
    rfl
  · obtain ⟨ψ, h, hπ, hψ, hr, hXv⟩ := hρ X
    have hψ' : ψ = (TrivSqZeroExt.inlAlgHom k k k).comp (IsScalarTower.toAlgHom k (F.B i) k) :=
      AlgHom.ext fun x ↦ TrivSqZeroExt.ext
        ((DFunLike.congr_fun hπ x).trans (TrivSqZeroExt.fst_inl k _).symm)
        ((hψ x).trans (by rw [LinearMap.mem_ker.1 hX]; rfl))
    obtain ⟨s, hs⟩ := h₀.exists_factor hψ' h
    have hrs : (r₁.comp s).maps = (Hom.id T₀).maps := by
      refine h₀.maps_eq_of_comp (e₁ := r₁.comp s) (e₂ := Hom.id T₀)
        (AlgHom.ext fun x ↦ by simp) ?_
      show ((r₁.comp s).comp h₀).maps = h₀.maps
      rw [← hr]
      exact Hom.maps_comp_congr (h₁ := s.comp h₀) (e₁ := r₁) hs rfl
    obtain ⟨σ, hσ⟩ := he_surj s hrs
    refine ⟨σ, (hL σ X).2 (hXv.symm.trans ?_)⟩
    rw [← Hom.mapPair_comp_eq hs]
    exact funext fun j ↦ Hom.mapPair_congr hσ.symm _

/-- Every deformation of the family at a point is a pullback of the universal family. -/
theorem exists_pullback_of_deformation (hc : FDComod.IsComatrix (k := k) c)
    (h₀ : TwoChartTorsor.Hom (IsScalarTower.toAlgHom k (F.B i) k) (F.U i) T₀)
    {T : TwoChartTorsor H C (TrivSqZeroExt k k)}
    (h : TwoChartTorsor.Hom (TrivSqZeroExt.fstHom k k k) T T₀) :
    ∃ (D : Derivation k (F.B i) k) (ψ : F.B i →ₐ[k] TrivSqZeroExt k k)
      (hψ : TwoChartTorsor.Hom ψ (F.U i) T), (h.comp hψ).maps = h₀.maps ∧
        (TrivSqZeroExt.fstHom k k k).comp ψ = IsScalarTower.toAlgHom k (F.B i) k ∧
        ∀ x, (ψ x).snd = D x := by
  have hsurj : Function.Surjective (TrivSqZeroExt.fstHom k k k) :=
    fun x ↦ ⟨TrivSqZeroExt.inl x, TrivSqZeroExt.fst_inl k x⟩
  have hnil : RingHom.ker (TrivSqZeroExt.fstHom k k k) ≤ nilradical _ := fun x hx ↦
    mem_nilradical.2 ⟨2, by
      have h0 : TrivSqZeroExt.fst x = 0 := hx
      ext <;> simp [pow_two, h0]⟩
  have hjac := hnil.trans Ideal.radical_le_jacobson
  have hs := h.surjective_cech_of_ker_le hc hsurj hjac
    (h₀.surjective_cech hc (F.surjective_cech i))
  obtain ⟨w, hw, hww⟩ := h.exists_frame_lift hc hsurj hjac (surjective_cech_mono hs (by omega))
    (h₀.isFrame hc (F.surjective_cech_twist i) (F.isFrame i))
  obtain ⟨ψ, hψ, -, hπ, hh⟩ := F.exists_extend i hsurj hnil hs hw h h₀ hww
  obtain ⟨ρ, hρ⟩ := exists_derivationFamily hπ (LinearMap.id : (k →ₗ[k] k) →ₗ[k] k →ₗ[k] k)
  exact ⟨ρ LinearMap.id, ψ, hψ, hh, hπ, fun x ↦ (hρ LinearMap.id x).symm⟩

/-- At a point of the parameters of a universal framed family, the point derivations and the
trivialisations of the trivial first-order deformation together have the dimension of the frames
at first order and the classes of deformations. -/
theorem finrank_derivation_add (hc : FDComod.IsComatrix (k := k) c)
    (h₀ : TwoChartTorsor.Hom (IsScalarTower.toAlgHom k (F.B i) k) (F.U i) T₀)
    {Q : Type u} [AddCommGroup Q] [Module k Q] [Module.Finite k Q]
    (cls : ∀ (W : Type u) [AddCommGroup W] [Module k W] [Module kᵐᵒᵖ W] [IsCentralScalar k W]
      [Module.Finite k W] (T : TwoChartTorsor H C (TrivSqZeroExt k W)),
        TwoChartTorsor.Hom (TrivSqZeroExt.fstHom k k W) T T₀ → W ⊗[k] Q)
    (cls_map : ∀ (W W' : Type u) [AddCommGroup W] [Module k W] [Module kᵐᵒᵖ W]
      [IsCentralScalar k W] [Module.Finite k W] [AddCommGroup W'] [Module k W'] [Module kᵐᵒᵖ W']
      [IsCentralScalar k W'] [Module.Finite k W'] (l : W →ₗ[k] W')
      (T : TwoChartTorsor H C (TrivSqZeroExt k W))
      (T' : TwoChartTorsor H C (TrivSqZeroExt k W'))
      (h : TwoChartTorsor.Hom (TrivSqZeroExt.fstHom k k W) T T₀)
      (h' : TwoChartTorsor.Hom (TrivSqZeroExt.fstHom k k W') T' T₀)
      (g : TwoChartTorsor.Hom (TrivSqZeroExt.map l) T T'), (h'.comp g).maps = h.maps →
        cls W' T' h' = l.rTensor Q (cls W T h))
    (cls_eq_zero : ∀ (T : TwoChartTorsor H C (TrivSqZeroExt k k))
      (h : TwoChartTorsor.Hom (TrivSqZeroExt.fstHom k k k) T T₀), cls k T h = 0 ↔
        ∃ s : TwoChartTorsor.Hom (TrivSqZeroExt.inlAlgHom k k k) T₀ T,
          (h.comp s).maps = (Hom.id T₀).maps)
    (cls_surjective : ∀ q : Q, ∃ (T : TwoChartTorsor H C (TrivSqZeroExt k k))
      (h : TwoChartTorsor.Hom (TrivSqZeroExt.fstHom k k k) T T₀), cls k T h = 1 ⊗ₜ q)
    (r₁ : TwoChartTorsor.Hom (TrivSqZeroExt.fstHom k k k) T₁ T₀) {S : Type u} [AddCommGroup S]
    [Module k S] (e : S → TwoChartTorsor.Hom (TrivSqZeroExt.inlAlgHom k k k) T₀ T₁)
    (he : ∀ σ, (r₁.comp (e σ)).maps = (Hom.id T₀).maps)
    (he_surj : ∀ s : TwoChartTorsor.Hom (TrivSqZeroExt.inlAlgHom k k k) T₀ T₁,
      (r₁.comp s).maps = (Hom.id T₀).maps → ∃ σ, (e σ).maps = s.maps)
    (he_inj : ∀ σ σ', (e σ).maps = (e σ').maps → σ = σ')
    (he_add : ∀ (σ σ' : S) (g : TwoChartTorsor.Hom (AlgHom.id k (TrivSqZeroExt k k)) T₁ T₁),
      (g.comp (e 0)).maps = (e σ).maps → (g.comp (e σ')).maps = (e (σ + σ')).maps)
    (he_smul : ∀ (t : k) (σ : S)
      (μ : TwoChartTorsor.Hom (TrivSqZeroExt.map (t • LinearMap.id : k →ₗ[k] k)) T₁ T₁),
      (μ.comp (e 0)).maps = (e 0).maps → (μ.comp (e σ)).maps = (e (t • σ)).maps) :
    Module.finrank k (Derivation k (F.B i) k) + Module.finrank k S =
      a ^ 2 + Module.finrank k Q := by
  have := F.finitePresentation i
  have := Derivation.finite_of_finiteType (k := k) (B := F.B i)
  obtain ⟨cl, hcl⟩ := exists_classOfDerivation h₀ cls cls_map
  obtain ⟨ρ, hρ⟩ := F.exists_derivationOfFrames i hc h₀ r₁ (e 0) (he 0)
  obtain ⟨L, hL⟩ := exists_framesOfTrivialisation hc
    (h₀.surjective_cech hc (F.surjective_cech_twist i))
    (h₀.isFrame hc (F.surjective_cech_twist i) (F.isFrame i)) r₁ e he he_add he_smul
  obtain ⟨hLinj, hLker⟩ := F.range_eq_ker_derivationOfFrames i e he_surj he_inj hL hρ
  have hclsurj : Function.Surjective cl := fun q ↦ by
    obtain ⟨T, h, hq⟩ := cls_surjective q
    obtain ⟨D, ψ, hψ, hh, hπ, hD⟩ := F.exists_pullback_of_deformation i hc h₀ h
    exact ⟨D, by rw [hcl D ψ T h hψ hh hπ hD, hq, TensorProduct.lid_tmul, one_smul]⟩
  have hexact : LinearMap.range ρ = LinearMap.ker cl := by
    refine le_antisymm ?_ fun D hD ↦ ?_
    · rintro _ ⟨X, rfl⟩
      obtain ⟨ψ, h, hπ, hψ, hr, -⟩ := hρ X
      rw [LinearMap.mem_ker, hcl (ρ X) ψ T₁ r₁ h hr hπ hψ, (cls_eq_zero T₁ r₁).2 ⟨e 0, he 0⟩,
        map_zero]
    · let ψ := pointAlgHom (IsScalarTower.toAlgHom k (F.B i) k) (D : F.B i →ₗ[k] k) fun x y ↦
        (D.leibniz x y).trans (by rw [Algebra.smul_def x, Algebra.smul_def y]; rfl)
      have hψ := pointAlgHom_apply (IsScalarTower.toAlgHom k (F.B i) k) (D : F.B i →ₗ[k] k)
        fun x y ↦ (D.leibniz x y).trans (by rw [Algebra.smul_def x, Algebra.smul_def y]; rfl)
      obtain ⟨T, ⟨hT⟩⟩ := (F.U i).exists_hom ψ
      obtain ⟨r, hr⟩ := hT.exists_factor (χ := TrivSqZeroExt.fstHom k k k)
        (AlgHom.ext fun x ↦ (hψ x).1.symm) h₀
      rw [LinearMap.mem_ker, hcl D ψ T r hT hr (AlgHom.ext fun x ↦ (hψ x).1) (fun x ↦ (hψ x).2),
        LinearEquiv.map_eq_zero_iff] at hD
      obtain ⟨s, hs⟩ := (cls_eq_zero T r).1 hD
      exact F.exists_eq_derivationOfFrames i hc (e 0) (fun X ↦ by
        obtain ⟨φ, h, -, hφ, -, h₁⟩ := hρ X
        exact ⟨φ, h, hφ, h₁⟩) (fun x ↦ (hψ x).2) hT hr hs
  have h₁ := cl.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.2 hclsurj, finrank_top, ← hexact] at h₁
  have h₂ := ρ.finrank_range_add_finrank_ker
  rw [← hLker, LinearMap.finrank_range_of_inj hLinj, Module.finrank_matrix] at h₂
  simp only [Fintype.card_fin, Module.finrank_self, mul_one] at h₂
  rw [sq]
  omega

end ClassicalLanglands.BunG.UniversalFrames
