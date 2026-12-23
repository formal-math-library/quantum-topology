import Canon.Lemmas.Bordism.Higher.EmbeddingImage
import Canon.Lemmas.Bordism.Higher.PBordSimplex
import Canon.Bordism.Higher.VerticalSpace
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Moving embedded bordisms along linear inclusions

A family of bordisms embedded in `ℝ^r × ℝ^d` is moved into `ℝ^r' × ℝ^d` by an injective linear
map of `ℝ^r` into `ℝ^r'`, the times and parameters kept.

## Main results

* `CobordismSingularities.exists_push`: the moved family, with its vertical tangent spaces.
-/

open HigherBord Filter Topology

namespace CobordismSingularities

variable {r r' n d l : ℕ} {K : Fin d → ℕ}

/-- An injective linear map `A` of `ℝ^r` into `ℝ^r'` moves a family of bordisms embedded in
`ℝ^r × ℝ^d` to one embedded in `ℝ^r' × ℝ^d`, whose vertical tangent vectors are the images of
those of the given family. -/
theorem exists_push (A : (Fin r → ℝ) →L[ℝ] (Fin r' → ℝ)) (hA : Function.Injective A)
    (σ : PBordSimplex r n d K l) :
    ∃ τ : PBordSimplex r' n d K l, τ.I = σ.I ∧
      τ.M = (fun x : Total r d l => ((A x.1, x.2) : Total r' d l)) '' σ.M ∧
      ∀ x ∈ σ.M, ∀ v : (Fin r' → ℝ) × (Fin d → ℝ),
        v ∈ verticalSpace τ.M (A x.1, x.2) ↔
          ∃ u ∈ verticalSpace σ.M x, (A u.1, u.2) = v := by
  let Φ : Total r d l → Total r' d l := fun x => (A x.1, x.2)
  let Ψ : Ambient r d l →L[ℝ] Ambient r' d l :=
    A.prodMap (ContinuousLinearMap.id ℝ ((Fin d → ℝ) × (Fin (l + 1) → ℝ)))
  have hΨinj : Function.Injective Ψ := fun a b h =>
    Prod.ext (hA (congrArg Prod.fst h :)) (congrArg Prod.snd h :)
  have hclosed : IsClosedEmbedding A :=
    A.toLinearMap.isClosedEmbedding_of_injective (LinearMap.ker_eq_bot.2 hA)
  have hΨclosed : IsClosedEmbedding Ψ :=
    Ψ.toLinearMap.isClosedEmbedding_of_injective (LinearMap.ker_eq_bot.2 hΨinj)
  have himage : Total.toAmbient '' (Φ '' σ.M) = Ψ '' (Total.toAmbient '' σ.M) := by
    rw [Set.image_image, Set.image_image]
    rfl
  have hd : ∀ e, fderiv ℝ (Ψ : Ambient r d l → Ambient r' d l) e = Ψ := fun e => Ψ.fderiv
  have h1 : ∀ e : Ambient r d l, ∀ᶠ z in 𝓝 e,
      z ∈ Total.toAmbient '' σ.M → Ψ z ∈ Total.toAmbient '' (Φ '' σ.M) := fun e =>
    Eventually.of_forall fun z hz => himage ▸ Set.mem_image_of_mem Ψ hz
  have h2 : ∀ e : Ambient r d l, ∀ W ∈ 𝓝 e, ∀ᶠ y in 𝓝 (Ψ e),
      y ∈ Total.toAmbient '' (Φ '' σ.M) → y ∈ Ψ '' (Total.toAmbient '' σ.M ∩ W) := by
    intro e W hW
    rw [hΨclosed.isInducing.nhds_eq_comap, mem_comap] at hW
    obtain ⟨V, hV, hVW⟩ := hW
    filter_upwards [hV] with y hy hyM
    rw [himage] at hyM
    obtain ⟨z, hz, rfl⟩ := hyM
    exact ⟨z, ⟨hz, hVW hy⟩, rfl⟩
  have hinjd : ∀ e, Function.Injective (fderiv ℝ (Ψ : Ambient r d l → Ambient r' d l) e) :=
    fun e => by rw [hd]; exact hΨinj
  refine ⟨{ I := σ.I
            M := Φ '' σ.M
            subset_box := ?_
            isBounded := ?_
            isClosed := ?_
            proper := ?_
            submersion := ?_
            cut_submersive := ?_ }, rfl, rfl, fun x hx v => ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact σ.subset_box x hx
  · rw [Set.image_image]
    show Bornology.IsBounded ((fun x : Total r d l => A x.1) '' σ.M)
    rw [show (fun x : Total r d l => A x.1) = A ∘ Prod.fst from rfl, Set.image_comp]
    exact A.lipschitz.isBounded_image σ.isBounded
  · intro y hy hbox
    have hemb : IsClosedEmbedding Φ := hclosed.prodMap IsClosedEmbedding.id
    rw [hemb.closure_image_eq] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    exact ⟨x, σ.isClosed x hx hbox, rfl⟩
  · intro K hK hKc
    have h : Φ '' σ.M ∩ Prod.snd ⁻¹' K = Φ '' (σ.M ∩ Prod.snd ⁻¹' K) := by
      exact (Set.image_inter_preimage Φ σ.M (Prod.snd ⁻¹' K)).symm
    rw [h]
    exact (σ.proper K hK hKc).image ((A.continuous.comp continuous_fst).prodMk continuous_snd)
  · rintro _ ⟨x, hx, rfl⟩
    exact (σ.submersion x hx).image Ψ.contDiff (hinjd _) (h1 _) (h2 _)
      (fun e => by rw [hd]; rfl)
  · rintro i j _ ⟨x, hx, rfl⟩ hlo hhi
    exact (σ.cut_submersive i j x hx hlo hhi).image Ψ.contDiff (hinjd _) (h1 _) (h2 _)
      (fun e => by rw [hd]; rfl)
  · obtain ⟨-, c, F, -, hF, -⟩ := σ.submersion x hx
    have ht : tangentSpace (Total.toAmbient '' (Φ '' σ.M)) (Ψ x.toAmbient) =
        (tangentSpace (Total.toAmbient '' σ.M) x.toAmbient).map
          (Ψ : Ambient r d l →ₗ[ℝ] Ambient r' d l) := by
      have := tangentSpace_image hF ⟨x, hx, rfl⟩ Ψ.contDiff (hinjd _) (h1 _) (h2 _)
      rwa [hd] at this
    show v ∈ verticalSpace (Φ '' σ.M) (Φ x) ↔ _
    unfold verticalSpace
    rw [Submodule.mem_comap, show (Φ x).toAmbient = Ψ x.toAmbient from rfl, ht]
    constructor
    · rintro ⟨e, he, hev⟩
      have h3 : e.2 = (v.2, 0) := congrArg Prod.snd hev
      have h4 : A e.1 = v.1 := congrArg (fun z : Ambient r' d l => z.1) hev
      have h5 : e.2.2 = 0 := congrArg Prod.snd h3
      refine ⟨(e.1, e.2.1), ?_, Prod.ext h4 (congrArg Prod.fst h3)⟩
      rw [Submodule.mem_comap]
      have : e = (e.1, e.2.1, 0) := Prod.ext rfl (Prod.ext rfl h5)
      exact this ▸ he
    · rintro ⟨u, hu, rfl⟩
      exact ⟨_, hu, rfl⟩

end CobordismSingularities
