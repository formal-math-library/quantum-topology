import Canon.Lemmas.Bordism.Higher.GaussStructure
import Mathlib.Analysis.Complex.Tietze

/-!
# Structures for the tautological bundles extend

Let `V` be a Euclidean space.  A structure for the tautological bundle over the Grassmannian of
`n`-planes of `V` is the same as a continuous map from the vertical tangent bundle of the family
to `V` that is linear and injective on every vertical tangent space: the plane over a point is the
image of the tangent space there.  A structure that is only given over a closed part of the family
therefore extends to the whole family, once `V` is replaced by the sum of `V` and of a Euclidean
space `V₀` that receives some structure of the family: the first component is an extension of the
given map by Tietze's theorem, no longer injective, and the second one is the map to `V₀` times a
function that vanishes on the closed part alone.

## Main definitions

* `HigherBord.StructureExtension.proj σ x`: the orthogonal projection to the vertical tangent space.
* `HigherBord.StructureExtension.strOfInjective σ φ hφ hc`: the structure given by a fibrewise
  injective map `φ` to `V`.
* `HigherBord.StructureExtension.vectorAt τ x`: the injective map to `V` given by a structure.

## Main results

* `HigherBord.StructureExtension.exists_extend`: the extension from finitely many closed sets.
-/

open Bundle Filter Module Topology

namespace HigherBord.StructureExtension

variable {r n d l : ℕ} {k : Fin d → ℕ}
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
variable {V₀ : Type} [NormedAddCommGroup V₀] [InnerProductSpace ℝ V₀] [FiniteDimensional ℝ V₀]

/-- The orthogonal projection of `ℝ^r × ℝ^d`, with its Euclidean scalar product, to the vertical
tangent space at a point of a family of embedded bordisms. -/
noncomputable def proj (σ : PBordSimplex r n d k l) (x : σ.M) :
    ((Fin r → ℝ) × (Fin d → ℝ)) →ₗ[ℝ] verticalSpace σ.M x :=
  LinearMap.codRestrict (verticalSpace σ.M x)
    ((euclid r d).symm.toLinearMap ∘ₗ ((σ.gauss x).1 : _ →ₗ[ℝ] _) ∘ₗ (euclid r d).toLinearMap)
    fun w => by
      have hm := RealGrassmannian.val_apply_mem (σ.gauss x) (euclid r d w)
      rwa [σ.toSubmodule_gauss, mem_verticalPlane_iff] at hm

/-- The projection to the vertical tangent space fixes the vertical tangent vectors. -/
theorem proj_apply (σ : PBordSimplex r n d k l) (x : σ.M)
    (v : verticalSpace σ.M x) : proj σ x v = v := by
  refine Subtype.ext ?_
  change (euclid r d).symm ((σ.gauss x).1 (euclid r d v)) = v
  have h : (σ.gauss x).1 (euclid r d v) = euclid r d v := by
    rw [RealGrassmannian.val_eq_starProjection, Submodule.starProjection_eq_self_iff,
      σ.toSubmodule_gauss, mem_verticalPlane_iff]
    simp
  rw [h]
  simp

/-- The projection of a vector to the vertical tangent space depends continuously on the point. -/
theorem continuous_proj (σ : PBordSimplex r n d k l)
    (w : (Fin r → ℝ) × (Fin d → ℝ)) :
    Continuous fun x : σ.M => ((proj σ x w : verticalSpace σ.M x) : (Fin r → ℝ) × (Fin d → ℝ)) :=
  (euclid r d).symm.continuous.comp
    ((continuous_subtype_val.comp σ.continuous_gauss).clm_apply continuous_const)

/-- The plane of `V` that is the image of the vertical tangent space at a point under an injective
linear map to `V`. -/
noncomputable def imagePlane (σ : PBordSimplex r n d k l)
    (φ : ∀ x : σ.M, verticalSpace σ.M x →ₗ[ℝ] V) (hφ : ∀ x, Function.Injective (φ x)) (x : σ.M) :
    RealGrassmannian n V :=
  RealGrassmannian.ofSubmodule (LinearMap.range (φ x)) <| by
    rw [LinearMap.finrank_range_of_inj (hφ x)]
    exact σ.finrank_verticalSpace x.2

/-- The images of the vertical tangent spaces under a continuous family of injective linear maps
form a continuous family of planes. -/
theorem continuous_imagePlane (σ : PBordSimplex r n d k l)
    (φ : ∀ x : σ.M, verticalSpace σ.M x →ₗ[ℝ] V) (hφ : ∀ x, Function.Injective (φ x))
    (hc : Continuous fun q : verticalBundle σ.M => φ ⟨q.1.1, q.2.1⟩ ⟨q.1.2, q.2.2⟩) :
    Continuous (imagePlane σ φ hφ) := by
  have : CompactSpace (RealGrassmannian n V) :=
    isCompact_iff_compactSpace.mp (StarProjection.isCompact_setOf_finrank_range_eq n)
  rw [continuous_iff_continuousAt]
  intro x₀
  rw [ContinuousAt, tendsto_iff_ultrafilter]
  intro 𝒰 h𝒰
  obtain ⟨Q, -, hQ⟩ := isCompact_univ.ultrafilter_le_nhds (𝒰.map (imagePlane σ φ hφ)) (by simp)
  have hQ' : Tendsto (fun y => (imagePlane σ φ hφ y).1) 𝒰 (𝓝 Q.1) :=
    (continuous_subtype_val.tendsto Q).comp hQ
  suffices h : imagePlane σ φ hφ x₀ = Q by
    rw [h]
    exact hQ
  refine RealGrassmannian.eq_of_toSubmodule_le ?_
  unfold imagePlane
  rw [RealGrassmannian.toSubmodule_ofSubmodule]
  rintro _ ⟨v, rfl⟩
  -- the image of `v` is the limit of the images of its projections to the nearby tangent spaces
  have h1 : Tendsto (fun y : σ.M => φ y (proj σ y v)) 𝒰 (𝓝 (φ x₀ v)) := by
    have hs : Continuous fun y : σ.M =>
        (⟨(y, proj σ y v), y.2, (proj σ y v).2⟩ : verticalBundle σ.M) :=
      Continuous.subtype_mk (continuous_subtype_val.prodMk (continuous_proj σ v)) _
    have h := ((hc.comp hs).tendsto x₀).mono_left h𝒰
    change Tendsto _ _ (𝓝 (φ x₀ (proj σ x₀ v))) at h
    rw [proj_apply] at h
    exact h
  have h2 : Tendsto (fun y : σ.M => (imagePlane σ φ hφ y).1 (φ y (proj σ y v))) 𝒰
      (𝓝 (Q.1 (φ x₀ v))) :=
    (isBoundedBilinearMap_apply.continuous.tendsto (Q.1, φ x₀ v)).comp (hQ'.prodMk_nhds h1)
  have h3 : ∀ y : σ.M, (imagePlane σ φ hφ y).1 (φ y (proj σ y v)) = φ y (proj σ y v) := by
    intro y
    rw [RealGrassmannian.val_eq_starProjection, Submodule.starProjection_eq_self_iff]
    unfold imagePlane
    rw [RealGrassmannian.toSubmodule_ofSubmodule]
    exact ⟨_, rfl⟩
  simp only [h3] at h2
  rw [tendsto_nhds_unique h1 h2]
  exact RealGrassmannian.val_apply_mem _ _

/-- The structure for the tautological bundle over the Grassmannian of `n`-planes of `V` given by
a continuous map from the vertical tangent bundle to `V` that is linear and injective on every
vertical tangent space: the plane over a point is the image of the tangent space there. -/
noncomputable def strOfInjective (σ : PBordSimplex r n d k l)
    (φ : ∀ x : σ.M, verticalSpace σ.M x →ₗ[ℝ] V) (hφ : ∀ x, Function.Injective (φ x))
    (hc : Continuous fun q : verticalBundle σ.M => φ ⟨q.1.1, q.2.1⟩ ⟨q.1.2, q.2.2⟩) :
    StrSimplex (EuclideanSpace ℝ (Fin n)) (RealGrassmannian.Tautological n V) r n d k l :=
  StrSimplex.ofContinuous σ (imagePlane σ φ hφ) (continuous_imagePlane σ φ hφ hc)
    (fun x => (LinearEquiv.ofInjective (φ x) (hφ x)).trans
      (LinearEquiv.ofEq _ _ (RealGrassmannian.toSubmodule_ofSubmodule _ _).symm)) <| by
    rw [RealGrassmannian.Tautological.continuous_iff]
    have h : Continuous fun p : verticalBundle σ.M => (⟨p.1.1, p.2.1⟩ : σ.M) :=
      Continuous.subtype_mk (continuous_fst.comp continuous_subtype_val) _
    exact ((continuous_imagePlane σ φ hφ hc).comp h).prodMk hc

/-- The linear map from the vertical tangent space at a point to `V` given by a structure for the
tautological bundle over the Grassmannian of `n`-planes of `V`. -/
noncomputable def vectorAt
    (τ : StrSimplex (EuclideanSpace ℝ (Fin n)) (RealGrassmannian.Tautological n V) r n d k l)
    (x : τ.M) : verticalSpace τ.M x →ₗ[ℝ] V :=
  (τ.base x).toSubmodule.subtype ∘ₗ ((τ.triv x).toLinearMap :
    verticalSpace τ.M x →ₗ[ℝ] RealGrassmannian.Tautological n V (τ.base x))

/-- The linear maps to `V` given by a structure are injective. -/
theorem vectorAt_injective
    (τ : StrSimplex (EuclideanSpace ℝ (Fin n)) (RealGrassmannian.Tautological n V) r n d k l)
    (x : τ.M) : Function.Injective (vectorAt τ x) :=
  Subtype.val_injective.comp (τ.triv x).injective

/-- The linear maps to `V` given by a structure form a continuous map from the vertical tangent
bundle to `V`. -/
theorem continuous_vectorAt
    (τ : StrSimplex (EuclideanSpace ℝ (Fin n)) (RealGrassmannian.Tautological n V) r n d k l) :
    Continuous fun q : verticalBundle τ.M => vectorAt τ ⟨q.1.1, q.2.1⟩ ⟨q.1.2, q.2.2⟩ :=
  (RealGrassmannian.Tautological.continuous_val _).comp τ.continuous_triv

/-- Continuous families of linear maps from the vertical tangent spaces to `V`, given over finitely
many closed sets and equal where two of these meet, are the restrictions of one continuous family
of linear maps over the whole family of bordisms. -/
theorem exists_linearMap {ι : Type*} [Finite ι] (σ : PBordSimplex r n d k l)
    (S : ι → Set σ.M) (hS : ∀ a, IsClosed (S a))
    (L : ∀ a (x : σ.M), x ∈ S a → verticalSpace σ.M x →ₗ[ℝ] V)
    (hL : ∀ a b (x : σ.M) (ha : x ∈ S a) (hb : x ∈ S b), L a x ha = L b x hb)
    (hLc : ∀ a w, Continuous fun x : S a => L a x.1 x.2 (proj σ x.1 w)) :
    ∃ φ : σ.M → ((Fin r → ℝ) × (Fin d → ℝ)) →ₗ[ℝ] V,
      (Continuous fun p : σ.M × ((Fin r → ℝ) × (Fin d → ℝ)) => φ p.1 p.2) ∧
        ∀ a (x : σ.M) (hx : x ∈ S a) (v : verticalSpace σ.M x), φ x v = L a x hx v := by
  classical
  let b := Module.finBasis ℝ ((Fin r → ℝ) × (Fin d → ℝ))
  let g : σ.M → Fin (finrank ℝ ((Fin r → ℝ) × (Fin d → ℝ))) → V := fun x j =>
    if h : ∃ a, x ∈ S a then L h.choose x h.choose_spec (proj σ x (b j)) else 0
  have hg : ∀ a (x : σ.M) (hx : x ∈ S a), g x = fun j => L a x hx (proj σ x (b j)) := by
    intro a x hx
    funext j
    have h : ∃ a, x ∈ S a := ⟨a, hx⟩
    simp only [g, dif_pos h]
    rw [hL _ a x h.choose_spec hx]
  have hgc : ContinuousOn g (⋃ a, S a) := by
    refine (locallyFinite_of_finite S).continuousOn_iUnion hS fun a => ?_
    rw [continuousOn_iff_continuous_domRestrict]
    have h : (S a).domRestrict g = fun x : S a => fun j => L a x.1 x.2 (proj σ x.1 (b j)) :=
      funext fun x => hg a x.1 x.2
    rw [h]
    exact continuous_pi fun j => hLc a (b j)
  have : TietzeExtension (Fin (finrank ℝ ((Fin r → ℝ) × (Fin d → ℝ))) → V) :=
    TietzeExtension.of_tvs ℝ
  obtain ⟨G, hG⟩ := ContinuousMap.exists_restrict_eq (isClosed_iUnion_of_finite hS)
    ⟨(⋃ a, S a).domRestrict g, hgc.domRestrict⟩
  refine ⟨fun x => b.constr ℝ (G x), ?_, fun a x hx v => ?_⟩
  · simp only [Module.Basis.constr_apply_fintype]
    refine continuous_finsetSum _ fun j _ => Continuous.smul ?_ ?_
    · exact ((b.coord j).continuous_of_finiteDimensional).comp continuous_snd
    · exact (continuous_apply j).comp (G.continuous.comp continuous_fst)
  · have hGx : G x = fun j => L a x hx (proj σ x (b j)) := by
      rw [← hg a x hx]
      exact congrArg (fun f : C(↥(⋃ a, S a), _) => f ⟨x, Set.mem_iUnion.2 ⟨a, hx⟩⟩) hG
    have h : b.constr ℝ (G x) = L a x hx ∘ₗ proj σ x :=
      b.ext fun j => by rw [b.constr_basis, hGx]; rfl
    change b.constr ℝ (G x) v = _
    rw [h, LinearMap.comp_apply, proj_apply]

/-- A structure for the tautological bundle over the Grassmannian of `n`-planes of `V ⊕ V₀` whose
second component is a multiple of a given structure, and whose first component is a given family
of linear maps that are injective where the factor vanishes. -/
theorem exists_prod
    (σ : StrSimplex (EuclideanSpace ℝ (Fin n)) (RealGrassmannian.Tautological n V₀) r n d k l)
    (φ : σ.M → ((Fin r → ℝ) × (Fin d → ℝ)) →ₗ[ℝ] V)
    (hφc : Continuous fun p : σ.M × ((Fin r → ℝ) × (Fin d → ℝ)) => φ p.1 p.2)
    (δ : σ.M → ℝ) (hδc : Continuous δ)
    (hφ : ∀ x, δ x = 0 → Function.Injective (φ x ∘ₗ (verticalSpace σ.M x).subtype)) :
    ∃ ρ : StrSimplex (EuclideanSpace ℝ (Fin n))
        (RealGrassmannian.Tautological n (WithLp 2 (V × V₀))) r n d k l,
      ρ.toPBordSimplex = σ.toPBordSimplex ∧
        ∀ q (hq : q ∈ verticalBundle ρ.M) (hq' : q ∈ verticalBundle σ.M),
          (ρ.total ⟨q, hq⟩).snd.val = WithLp.toLp 2 (φ ⟨q.1, hq'.1⟩ q.2,
            δ ⟨q.1, hq'.1⟩ • (σ.total ⟨q, hq'⟩).snd.val) := by
  let ψ : ∀ x : σ.M, verticalSpace σ.M x →ₗ[ℝ] WithLp 2 (V × V₀) := fun x =>
    (WithLp.linearEquiv 2 ℝ (V × V₀)).symm.toLinearMap ∘ₗ
      (φ x ∘ₗ (verticalSpace σ.M x).subtype).prod (δ x • vectorAt σ x)
  have hψ : ∀ x, Function.Injective (ψ x) := by
    intro x v w h
    have h' := (WithLp.linearEquiv 2 ℝ (V × V₀)).symm.injective h
    by_cases h0 : δ x = 0
    · exact hφ x h0 (congrArg Prod.fst h')
    · have h2 : δ x • vectorAt σ x v = δ x • vectorAt σ x w := congrArg Prod.snd h'
      exact vectorAt_injective σ x ((smul_right_inj h0).1 h2)
  have hψc : Continuous fun q : verticalBundle σ.M => ψ ⟨q.1.1, q.2.1⟩ ⟨q.1.2, q.2.2⟩ := by
    have h1 : Continuous fun q : verticalBundle σ.M => (⟨q.1.1, q.2.1⟩ : σ.M) :=
      Continuous.subtype_mk (continuous_fst.comp continuous_subtype_val) _
    have h2 := hφc.comp (h1.prodMk (continuous_snd.comp continuous_subtype_val))
    have h3 := (hδc.comp h1).smul (continuous_vectorAt σ)
    exact ((WithLp.prodContinuousLinearEquiv 2 ℝ V V₀).symm.continuous.comp
      (h2.prodMk h3)).congr fun q => rfl
  exact ⟨strOfInjective σ.toPBordSimplex ψ hψ hψc, rfl, fun q hq hq' => rfl⟩

/-- **Structures extend.**  Let `σ` be a family of bordisms with a structure for the tautological
bundle over the Grassmannian of `n`-planes of `V₀`.  Structures for the tautological bundle over
the Grassmannian of `n`-planes of `V` that are given over finitely many closed sets, and agree
where two of these meet, extend to a structure of the whole family for the Grassmannian of
`n`-planes of `V ⊕ V₀`: over the closed sets a tangent vector goes to the given vector of `V`. -/
theorem exists_extend {ι : Type*} [Finite ι]
    (σ : StrSimplex (EuclideanSpace ℝ (Fin n)) (RealGrassmannian.Tautological n V₀) r n d k l)
    (τ : ι → StrSimplex (EuclideanSpace ℝ (Fin n)) (RealGrassmannian.Tautological n V) r n d k l)
    (D : ι → Set (Total r d l)) (hD : ∀ a, IsClosed (D a))
    (hM : ∀ a q, q.1 ∈ D a → (q ∈ verticalBundle (τ a).M ↔ q ∈ verticalBundle σ.M))
    (hτ : ∀ a b q (ha : q ∈ verticalBundle (τ a).M) (hb : q ∈ verticalBundle (τ b).M),
      q.1 ∈ D a → q.1 ∈ D b → ((τ a).total ⟨q, ha⟩).snd.val = ((τ b).total ⟨q, hb⟩).snd.val) :
    ∃ ρ : StrSimplex (EuclideanSpace ℝ (Fin n))
        (RealGrassmannian.Tautological n (WithLp 2 (V × V₀))) r n d k l,
      ρ.toPBordSimplex = σ.toPBordSimplex ∧
        ∀ a q (hq : q ∈ verticalBundle ρ.M) (ha : q ∈ verticalBundle (τ a).M), q.1 ∈ D a →
          (ρ.total ⟨q, hq⟩).snd.val = WithLp.toLp 2 (((τ a).total ⟨q, ha⟩).snd.val, 0) := by
  classical
  have hS : ∀ a, IsClosed {x : σ.M | x.1 ∈ D a} := fun a => (hD a).preimage continuous_subtype_val
  have hvert : ∀ a (x : σ.M), x.1 ∈ D a → x.1 ∈ (τ a).M := fun a x hx =>
    ((hM a (x, 0) hx).2 ⟨x.2, Submodule.zero_mem _⟩).1
  have hle : ∀ a (x : σ.M), x.1 ∈ D a → verticalSpace σ.M x ≤ verticalSpace (τ a).M x :=
    fun a x hx v hv => ((hM a (x, v) hx).2 ⟨x.2, hv⟩).2
  have hcont : ∀ a w, Continuous fun x : {x : σ.M | x.1 ∈ D a} =>
      (vectorAt (τ a) ⟨x, hvert a x.1 x.2⟩ ∘ₗ Submodule.inclusion (hle a x.1 x.2))
        (proj σ.toPBordSimplex x.1 w) := by
    intro a w
    have h : Continuous fun x : {x : σ.M | x.1 ∈ D a} => (⟨(x.1.1, proj σ.toPBordSimplex x.1 w),
        hvert a x.1 x.2, hle a x.1 x.2 (proj σ.toPBordSimplex x.1 w).2⟩ : verticalBundle (τ a).M) :=
      Continuous.subtype_mk ((continuous_subtype_val.comp continuous_subtype_val).prodMk
        ((continuous_proj σ.toPBordSimplex w).comp continuous_subtype_val)) _
    exact ((continuous_vectorAt (τ a)).comp h).congr fun x => rfl
  obtain ⟨φ, hφc, hφ⟩ := exists_linearMap σ.toPBordSimplex (fun a => {x : σ.M | x.1 ∈ D a}) hS
    (fun a x hx => vectorAt (τ a) ⟨x, hvert a x hx⟩ ∘ₗ Submodule.inclusion (hle a x hx))
    (fun a b x ha hb => LinearMap.ext fun v =>
      hτ a b (x, v) ⟨hvert a x ha, hle a x ha v.2⟩ ⟨hvert b x hb, hle b x hb v.2⟩ ha hb) hcont
  obtain ⟨δ, hδc, hδ⟩ : ∃ δ : σ.M → ℝ, Continuous δ ∧ ∀ x, δ x = 0 ↔ ∃ a, x.1 ∈ D a := by
    rcases (⋃ a, {x : σ.M | x.1 ∈ D a}).eq_empty_or_nonempty with h | h
    · refine ⟨fun _ => 1, continuous_const, fun x => ⟨fun h => absurd h one_ne_zero, ?_⟩⟩
      rintro ⟨a, ha⟩
      have hx : x ∈ ⋃ a, {x : σ.M | x.1 ∈ D a} := Set.mem_iUnion.2 ⟨a, ha⟩
      rw [h] at hx
      exact hx.elim
    · refine ⟨fun x => Metric.infDist x (⋃ a, {x : σ.M | x.1 ∈ D a}),
        Metric.continuous_infDist_pt _, fun x => ?_⟩
      rw [← (isClosed_iUnion_of_finite hS).mem_iff_infDist_zero h, Set.mem_iUnion]
      rfl
  have hinj : ∀ x, δ x = 0 → Function.Injective (φ x ∘ₗ (verticalSpace σ.M x).subtype) := by
    intro x h0
    obtain ⟨a, ha⟩ := (hδ x).1 h0
    have h1 : φ x ∘ₗ (verticalSpace σ.M x).subtype =
        vectorAt (τ a) ⟨x, hvert a x ha⟩ ∘ₗ Submodule.inclusion (hle a x ha) :=
      LinearMap.ext fun v => hφ a x ha v
    rw [h1, LinearMap.coe_comp]
    exact (vectorAt_injective (τ a) _).comp (Submodule.inclusion_injective _)
  obtain ⟨ρ, hρ, hρv⟩ := exists_prod σ φ hφc δ hδc hinj
  refine ⟨ρ, hρ, fun a q hq ha hqa => ?_⟩
  have hq' : q ∈ verticalBundle σ.M := (hM a q hqa).1 ha
  have h0 : δ ⟨q.1, hq'.1⟩ = 0 := (hδ _).2 ⟨a, hqa⟩
  have h1 : φ ⟨q.1, hq'.1⟩ q.2 = ((τ a).total ⟨q, ha⟩).snd.val :=
    hφ a ⟨q.1, hq'.1⟩ hqa ⟨q.2, hq'.2⟩
  rw [hρv q hq hq', h0, zero_smul, h1]

end HigherBord.StructureExtension
