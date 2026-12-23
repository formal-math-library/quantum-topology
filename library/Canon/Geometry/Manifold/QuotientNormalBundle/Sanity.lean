import Canon.Geometry.Manifold.QuotientNormalBundle
import Canon.Geometry.Manifold.Submanifold.Normal
import Canon.Lemmas.Manifold.ImmersionNormalProjection
import Canon.Lemmas.Manifold.PullbackTangentModelSpace
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Tests for the normal bundle of a submanifold as a quotient bundle

The total space is the quotient of the total space of `i*(TM)` in which two vectors over `x` are
identified when they differ by the image of a tangent vector of `V` at `x`; its fibres are the
quotient vector spaces, of dimension `dim M - dim V` where the derivative of `i` is injective.
Near every point where the derivative of a map `i` of class `C¹` is injective the bundle is
locally trivial of rank `dim M - dim V`, with linear trivializations: the normal bundle of an
immersion is a vector bundle. For `M` in itself the fibres are zero. For an axis of the plane the
class of a vector is its second coordinate. For the unit sphere `Sᵏ ⊆ ℝᵏ⁺¹` the normal bundle is
the product `Sᵏ × ℝ`, by `[x, w] ↦ (x, ⟨x, w⟩)`. For a manifold in `ℝⁿ` the classes of the vectors
orthogonal to the tangent spaces give each point once: the normal bundle is the orthogonal
complement of `TV` in the restriction of the tangent bundle of `ℝⁿ`.
-/

namespace Manifold.quotientNormalBundle.Sanity

open Bundle Topology Metric
open scoped Manifold InnerProductSpace EuclideanSpace

section Fibres

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {V : Type*} [TopologicalSpace V] [ChartedSpace H V]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {G : Type*} [TopologicalSpace G]
  (J : ModelWithCorners ℝ F G) {M : Type*} [TopologicalSpace M] [ChartedSpace G M]
  [IsManifold J 1 M] (i : V → M)

/-- The total space of the normal bundle. -/
abbrev Total : Type _ :=
  Space J i (quotientNormalBundle I J i).1

/-- The class in the total space of a vector `w` of `T_{i x}M`. -/
noncomputable abbrev cls (x : V) (w : TangentSpace J (i x)) : Total I J i :=
  mk J i (quotientNormalBundle I J i).1 x w

/-- The fibre at `x` of the subbundle `TV` of `i*(TM)` consists of the images of the tangent
vectors of `V` at `x`. -/
theorem mem_subbundle_iff (x : V) (w : TangentSpace J (i x)) :
    w ∈ (quotientNormalBundle I J i).1 x ↔ ∃ u : TangentSpace I x, mfderiv I J i x u = w :=
  Iff.rfl

/-- Two vectors over `x` have the same class exactly when they differ by the image of a
tangent vector of `V` at `x`. -/
theorem mk_eq_mk_iff (x : V) (w w' : TangentSpace J (i x)) :
    cls I J i x w = cls I J i x w' ↔ ∃ u : TangentSpace I x, mfderiv I J i x u = w - w' := by
  constructor
  · intro h
    have h1 : (Submodule.Quotient.mk w : TangentSpace J (i x) ⧸ tangent I J i x) =
        Submodule.Quotient.mk w' := eq_of_heq (Sigma.mk.inj_iff.1 h).2
    exact (Submodule.Quotient.eq _).1 h1
  · rintro ⟨u, hu⟩
    exact congrArg (Sigma.mk x) ((Submodule.Quotient.eq _).2 ⟨u, hu⟩)

/-- The class map is the map `ofPullback` from the total space of `i*(TM)`. -/
theorem ofPullback_apply (p : TotalSpace F (i *ᵖ (TangentSpace J : M → Type _))) :
    ofPullback J i (quotientNormalBundle I J i).1 p = cls I J i p.1 p.2 :=
  rfl

/-- The operations of a fibre are those of the quotient vector space: the class of
`t₁ w₁ + t₂ w₂` is the combination of the classes. -/
theorem mk_add_smul (x : V) (w₁ w₂ : TangentSpace J (i x)) (t₁ t₂ : ℝ) :
    cls I J i x (t₁ • w₁ + t₂ • w₂) =
      ⟨x, t₁ • (Submodule.Quotient.mk w₁ :
          TangentSpace J (i x) ⧸ (quotientNormalBundle I J i).1 x) +
        t₂ • Submodule.Quotient.mk w₂⟩ :=
  rfl

/-- Where the derivative of `i` is injective, the fibre has dimension `dim M - dim V`. -/
theorem finrank_add_finrank [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] (x : V)
    (h : Function.Injective (mfderiv I J i x)) :
    Module.finrank ℝ (TangentSpace J (i x) ⧸ (quotientNormalBundle I J i).1 x) +
      Module.finrank ℝ E = Module.finrank ℝ F := by
  have h1 : Module.finrank ℝ ↥(tangent I J i x) = Module.finrank ℝ E :=
    LinearMap.finrank_range_of_inj h
  have : FiniteDimensional ℝ (TangentSpace J (i x)) := inferInstanceAs (FiniteDimensional ℝ F)
  have h2 := Submodule.finrank_quotient_add_finrank (tangent I J i x)
  rw [h1] at h2
  exact h2

/-- Where `i` is not differentiable, the classes are the vectors of `T_{i x}M`. -/
theorem mk_injective_of_not_mdifferentiableAt (x : V) (h : ¬ MDifferentiableAt I J i x) :
    Function.Injective (cls I J i x) := by
  intro w w' hw
  obtain ⟨u, hu⟩ := (mk_eq_mk_iff I J i x w w').1 hw
  rw [mfderiv_zero_of_not_mdifferentiableAt h] at hu
  exact sub_eq_zero.1 hu.symm

/-- The projection sends the class of a vector over `x` to `x`. -/
theorem projection_mk (x : V) (w : TangentSpace J (i x)) :
    (quotientNormalBundle I J i).2 (cls I J i x w) = x :=
  rfl

/-- Every point of the total space is the class of a vector over its image in `V`. -/
theorem exists_eq_mk (p : Total I J i) :
    ∃ w : TangentSpace J (i ((quotientNormalBundle I J i).2 p)),
      p = cls I J i ((quotientNormalBundle I J i).2 p) w := by
  obtain ⟨x, c⟩ := p
  obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  exact ⟨w, rfl⟩

/-- The fibre of the projection over `x` is the quotient vector space `T_{i x}M / Di_x(T_xV)`,
by the classes of the vectors over `x`. -/
theorem exists_equiv_fibre (x : V) :
    ∃ e : (TangentSpace J (i x) ⧸ (quotientNormalBundle I J i).1 x) ≃
        ↥((quotientNormalBundle I J i).2 ⁻¹' {x}),
      ∀ w : TangentSpace J (i x), (e (Submodule.Quotient.mk w) : Total I J i) = cls I J i x w := by
  refine ⟨⟨fun c => ⟨⟨x, c⟩, rfl⟩, fun p => ?_, fun c => ?_, fun p => ?_⟩, fun w => rfl⟩
  · obtain ⟨⟨y, c⟩, hy⟩ := p
    obtain rfl : y = x := hy
    exact c
  · rfl
  · obtain ⟨⟨y, c⟩, hy⟩ := p
    obtain rfl : y = x := hy
    rfl

/-- The class map from the total space of `i*(TM)` is a quotient map. -/
theorem isQuotientMap_mk : IsQuotientMap
    (fun p : TotalSpace F (i *ᵖ (TangentSpace J : M → Type _)) => cls I J i p.1 p.2) := by
  refine ⟨⟨rfl⟩, ?_⟩
  rintro ⟨x, c⟩
  obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  exact ⟨⟨x, w⟩, rfl⟩

/-- The zero section `x ↦ [x, 0]` is continuous, for a continuous map `i`. -/
theorem continuous_zeroSection (hi : Continuous i) :
    Continuous (fun x : V => cls I J i x 0) := by
  have h1 : Continuous (fun x : V =>
      (⟨x, 0⟩ : TotalSpace F (i *ᵖ (TangentSpace J : M → Type _)))) := by
    rw [(inducing_pullbackTotalSpaceEmbedding F (TangentSpace J) i).continuous_iff]
    exact continuous_id.prodMk
      ((Trivialization.continuous_zeroSection ℝ (F := F)
        (E := (TangentSpace J : M → Type _))).comp hi)
  exact (isQuotientMap_mk I J i).continuous.comp h1

end Fibres

/-! ### Local triviality -/

section LocalTriviality

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {V : Type*} [TopologicalSpace V] [ChartedSpace H V]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {G : Type*} [TopologicalSpace G]
  (J : ModelWithCorners ℝ F G) {M : Type*} [TopologicalSpace M] [ChartedSpace G M]
  [IsManifold J 1 M] [IsManifold I 1 V] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
  (i : V → M)

/-- The normal bundle is a vector bundle of rank `dim M - dim V` near every point `x₀` at which
the derivative of a map `i` of class `C¹` is injective, so over all of `V` for an immersion:
over an open neighbourhood `U` of `x₀` the total space is the product of `U` and a subspace `C`
of the model space of `M`, of dimension `dim M - dim V`, by a homeomorphism over `U` that is
linear on every fibre. -/
theorem exists_homeomorph_of_injective_mfderiv (hi : ContMDiff I J 1 i) (x₀ : V)
    (h₀ : Function.Injective (mfderiv I J i x₀)) :
    ∃ (C : Submodule ℝ F) (U : Set V)
      (Φ : ↥((quotientNormalBundle I J i).2 ⁻¹' U) ≃ₜ ↥U × ↥C),
      IsOpen U ∧ x₀ ∈ U ∧ Module.finrank ℝ C + Module.finrank ℝ E = Module.finrank ℝ F ∧
      (∀ p, ((Φ p).1 : V) = (quotientNormalBundle I J i).2 p) ∧
      ∀ (x : V) (hx : x ∈ U) (w₁ w₂ : TangentSpace J (i x)) (t₁ t₂ : ℝ),
        (Φ ⟨cls I J i x (t₁ • w₁ + t₂ • w₂), hx⟩).2 =
          t₁ • (Φ ⟨cls I J i x w₁, hx⟩).2 + t₂ • (Φ ⟨cls I J i x w₂, hx⟩).2 := by
  obtain ⟨C, U, φ, σ, hU, hxU, hdim, hφ, hσ, hprop⟩ := exists_normalProjection I J hi x₀ h₀
  let g : Total I J i → C := fun p => φ p.1 (Quotient.out p.2)
  have hg : ∀ x ∈ U, ∀ w, g (cls I J i x w) = φ x w := by
    intro x hx w
    have h1 : Quotient.out (Submodule.Quotient.mk w :
        TangentSpace J (i x) ⧸ (quotientNormalBundle I J i).1 x) - w ∈
        (quotientNormalBundle I J i).1 x := by
      rw [← Submodule.Quotient.eq]
      exact Submodule.Quotient.mk_out _
    obtain ⟨u, hu⟩ := h1
    have h2 : φ x (Quotient.out (Submodule.Quotient.mk w :
        TangentSpace J (i x) ⧸ (quotientNormalBundle I J i).1 x) - w) = 0 := by
      rw [← hu]
      exact (hprop x hx).1 u
    rwa [map_sub, sub_eq_zero] at h2
  have hS : IsOpen ((quotientNormalBundle I J i).2 ⁻¹' U) := hU.preimage (map_continuous _)
  have hgc : ContinuousOn g ((quotientNormalBundle I J i).2 ⁻¹' U) := by
    rw [(isQuotientMap_mk I J i).continuousOn_isOpen_iff hS]
    exact hφ.congr fun p hp => hg p.1 hp p.2
  refine ⟨C, U, ⟨⟨fun p => (⟨(quotientNormalBundle I J i).2 p.1, p.2⟩, g p.1),
    fun q => ⟨cls I J i q.1.1 (σ q.1.1 q.2), q.1.2⟩, ?_, ?_⟩, ?_, ?_⟩, hU, hxU, hdim,
    fun p => rfl, ?_⟩
  · rintro ⟨⟨x, c⟩, hx⟩
    obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ c
    have hx' : x ∈ U := hx
    refine Subtype.ext ?_
    change cls I J i x (σ x (g (cls I J i x w))) = cls I J i x w
    rw [hg x hx' w, mk_eq_mk_iff]
    obtain ⟨u, hu⟩ := (hprop x hx').2.2 w
    refine ⟨-u, ?_⟩
    calc mfderiv I J i x (-u) = -(mfderiv I J i x u) := map_neg _ _
      _ = σ x (φ x w) - (mfderiv I J i x u + σ x (φ x w)) := by abel
      _ = σ x (φ x w) - w := by rw [← hu]
  · rintro ⟨⟨x, hx⟩, c⟩
    refine Prod.ext rfl ?_
    change g (cls I J i x (σ x c)) = c
    rw [hg x hx]
    exact (hprop x hx).2.1 c
  · exact (((map_continuous _).comp continuous_subtype_val).subtype_mk _).prodMk
      (continuousOn_iff_continuous_domRestrict.1 hgc)
  · exact ((isQuotientMap_mk I J i).continuous.comp hσ).subtype_mk _
  · intro x hx w₁ w₂ t₁ t₂
    change g (cls I J i x (t₁ • w₁ + t₂ • w₂)) =
      t₁ • g (cls I J i x w₁) + t₂ • g (cls I J i x w₂)
    rw [hg x hx, hg x hx, hg x hx, map_add, map_smul, map_smul]

end LocalTriviality

/-! ### A manifold in itself -/

section Identity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M]

/-- The normal bundle of `M` in itself has zero fibres: its projection is a homeomorphism. -/
theorem exists_homeomorph_id :
    ∃ e : Total I I (id : M → M) ≃ₜ M, ∀ p, e p = (quotientNormalBundle I I id).2 p := by
  refine ⟨⟨⟨fun p => (quotientNormalBundle I I id).2 p, fun x => cls I I id x 0, fun p => ?_,
    fun x => rfl⟩, map_continuous _, continuous_zeroSection I I id continuous_id⟩, fun p => rfl⟩
  obtain ⟨w, hw⟩ := exists_eq_mk I I id p
  rw [hw]
  refine (mk_eq_mk_iff I I id _ _ _).2 ⟨-w, ?_⟩
  rw [mfderiv_id]
  exact (zero_sub w).symm

end Identity

/-! ### A manifold in Euclidean space -/

section Euclidean

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {V : Type*} [TopologicalSpace V] [ChartedSpace H V] {n : ℕ}
  (ι : V → EuclideanSpace ℝ (Fin n))

/-- The tangent space of `V` at `x` as a subspace of `ℝⁿ`: the image of the derivative of `ι`. -/
noncomputable abbrev euclideanTangent (x : V) : Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
  LinearMap.range (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ι x).toLinearMap

/-- For a manifold in `ℝⁿ` the normal bundle is the orthogonal complement of `TV` in the
restriction of the tangent bundle of `ℝⁿ`: the classes of the pairs `(x, v)` with `v`
orthogonal to the tangent space of `V` at `x` give each point of the total space once, and
the class depends continuously on the pair. -/
theorem exists_bijective_orthogonal_tangent (hι : Continuous ι) :
    ∃ f : C({p : V × EuclideanSpace ℝ (Fin n) // p.2 ∈ (euclideanTangent I ι p.1)ᗮ},
        Total I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ι),
      Function.Bijective f ∧ ∀ p, f p = cls I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ι p.1.1 p.1.2 ∧
        (quotientNormalBundle I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ι).2 (f p) = p.1.1 := by
  have hc : Continuous (fun p : {p : V × EuclideanSpace ℝ (Fin n) //
      p.2 ∈ (euclideanTangent I ι p.1)ᗮ} =>
      cls I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ι p.1.1 p.1.2) :=
    (isQuotientMap_mk I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ι).continuous.comp
      (continuous_pullback_tangentSpace_mk ι hι (continuous_fst.comp continuous_subtype_val)
        (continuous_snd.comp continuous_subtype_val))
  refine ⟨⟨_, hc⟩, ⟨?_, ?_⟩, fun p => ⟨rfl, rfl⟩⟩
  · rintro ⟨⟨x, v⟩, hv⟩ ⟨⟨y, v'⟩, hv'⟩ h
    obtain rfl : x = y := congrArg Sigma.fst h
    obtain ⟨u, hu⟩ := (mk_eq_mk_iff I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ι x v v').1 h
    have h1 : v - v' ∈ euclideanTangent I ι x := ⟨u, hu⟩
    have h2 : v - v' ∈ (euclideanTangent I ι x)ᗮ := Submodule.sub_mem _ hv hv'
    have h3 : v - v' = 0 := by
      have := Submodule.inner_right_of_mem_orthogonal h1 h2
      exact inner_self_eq_zero.1 this
    obtain rfl : v = v' := sub_eq_zero.1 h3
    rfl
  · rintro ⟨x, c⟩
    obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ c
    obtain ⟨a, ⟨u, hu⟩, b, hb, hab⟩ := Submodule.exists_add_mem_mem_orthogonal
      (K := euclideanTangent I ι x) (w : EuclideanSpace ℝ (Fin n))
    refine ⟨⟨(x, b), hb⟩, ?_⟩
    refine (mk_eq_mk_iff I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ι x b w).2 ⟨-u, ?_⟩
    have h1 : (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ι x (-u) : EuclideanSpace ℝ (Fin n)) =
        -a := by
      rw [← hu]
      exact map_neg _ u
    have hab' : (show EuclideanSpace ℝ (Fin n) from w) = a + b := hab
    have h2 : b - (show EuclideanSpace ℝ (Fin n) from w) = -a := by
      rw [hab']
      abel
    exact h1.trans h2.symm

end Euclidean

/-! ### The unit sphere -/

/-- A vector of `ℝᵏ⁺¹` is the image of a tangent vector of the unit sphere at `x` exactly when
it is orthogonal to `x`. -/
theorem mem_tangent_sphere_iff (k : ℕ) (x : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1)
    (w : EuclideanSpace ℝ (Fin (k + 1))) :
    w ∈ (quotientNormalBundle (𝓡 k) 𝓘(ℝ, EuclideanSpace ℝ (Fin (k + 1)))
        (Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 → _)).1 x ↔
      ⟪(x : EuclideanSpace ℝ (Fin (k + 1))), w⟫_ℝ = 0 := by
  have h : tangent (𝓡 k) 𝓘(ℝ, EuclideanSpace ℝ (Fin (k + 1)))
      (Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 → _) x =
      (ℝ ∙ (x : EuclideanSpace ℝ (Fin (k + 1))))ᗮ :=
    range_mvfderiv_subtypeVal (E := EuclideanSpace ℝ (Fin (k + 1))) (n := k) x
  change w ∈ tangent (𝓡 k) 𝓘(ℝ, EuclideanSpace ℝ (Fin (k + 1)))
    (Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 → _) x ↔ _
  rw [h]
  exact Submodule.mem_orthogonal_singleton_iff_inner_right

/-- The normal bundle of the unit sphere `Sᵏ ⊆ ℝᵏ⁺¹` is the product bundle `Sᵏ × ℝ`, by the
map `[x, w] ↦ (x, ⟨x, w⟩)`. -/
theorem exists_homeomorph_sphere (k : ℕ) :
    ∃ e : Total (𝓡 k) 𝓘(ℝ, EuclideanSpace ℝ (Fin (k + 1)))
        (Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 → _) ≃ₜ
      sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 × ℝ,
      ∀ (x : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1)
        (w : EuclideanSpace ℝ (Fin (k + 1))),
        e (cls (𝓡 k) 𝓘(ℝ, EuclideanSpace ℝ (Fin (k + 1))) Subtype.val x w) =
          (x, ⟪(x : EuclideanSpace ℝ (Fin (k + 1))), w⟫_ℝ) := by
  let S := sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1
  let ι : S → EuclideanSpace ℝ (Fin (k + 1)) := Subtype.val
  have hker : ∀ x : S, tangent (𝓡 k) 𝓘(ℝ, EuclideanSpace ℝ (Fin (k + 1))) ι x ≤
      LinearMap.ker (innerₛₗ ℝ (x : EuclideanSpace ℝ (Fin (k + 1)))) := fun x w hw =>
    (mem_tangent_sphere_iff k x w).1 hw
  let φ : Total (𝓡 k) 𝓘(ℝ, EuclideanSpace ℝ (Fin (k + 1))) ι → S × ℝ := fun p =>
    (p.1, (tangent (𝓡 k) 𝓘(ℝ, EuclideanSpace ℝ (Fin (k + 1))) ι p.1).liftQ
      (innerₛₗ ℝ (p.1 : EuclideanSpace ℝ (Fin (k + 1)))) (hker p.1) p.2)
  have hφ : ∀ (x : S) (w : EuclideanSpace ℝ (Fin (k + 1))),
      φ (cls (𝓡 k) 𝓘(ℝ, EuclideanSpace ℝ (Fin (k + 1))) ι x w) =
        (x, ⟪(x : EuclideanSpace ℝ (Fin (k + 1))), w⟫_ℝ) := fun x w => rfl
  have hxx : ∀ x : S, ⟪(x : EuclideanSpace ℝ (Fin (k + 1))), (x : EuclideanSpace ℝ (Fin (k + 1)))⟫_ℝ
      = 1 := fun x => by
    rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere]
    norm_num
  refine ⟨⟨⟨φ, fun q => cls (𝓡 k) 𝓘(ℝ, EuclideanSpace ℝ (Fin (k + 1))) ι q.1
      (q.2 • (q.1 : EuclideanSpace ℝ (Fin (k + 1)))), fun p => ?_, fun q => ?_⟩, ?_, ?_⟩, hφ⟩
  · obtain ⟨x, c⟩ := p
    obtain ⟨w, rfl⟩ : ∃ w : EuclideanSpace ℝ (Fin (k + 1)), Submodule.Quotient.mk w = c :=
      Submodule.Quotient.mk_surjective _ c
    have h1 : ⟪(x : EuclideanSpace ℝ (Fin (k + 1))), w⟫_ℝ • (x : EuclideanSpace ℝ (Fin (k + 1)))
        - w ∈ tangent (𝓡 k) 𝓘(ℝ, EuclideanSpace ℝ (Fin (k + 1))) ι x := by
      refine (mem_tangent_sphere_iff k x _).2 ?_
      rw [inner_sub_right, inner_smul_right, hxx]
      simp
    exact congrArg (Sigma.mk x) ((Submodule.Quotient.eq _).2 h1)
  · rw [hφ]
    refine Prod.ext rfl ?_
    change ⟪(q.1 : EuclideanSpace ℝ (Fin (k + 1))), q.2 • (q.1 : EuclideanSpace ℝ (Fin (k + 1)))⟫_ℝ
      = q.2
    rw [inner_smul_right, hxx]
    simp
  · refine (isQuotientMap_mk (𝓡 k) 𝓘(ℝ, EuclideanSpace ℝ (Fin (k + 1))) ι).continuous_iff.2 ?_
    exact (Pullback.continuous_proj _ _ ι).prodMk (continuous_inner.comp
      ((continuous_subtype_val.comp (Pullback.continuous_proj _ _ ι)).prodMk
        (continuous_pullback_tangentSpace_snd ι)))
  · exact (isQuotientMap_mk (𝓡 k) 𝓘(ℝ, EuclideanSpace ℝ (Fin (k + 1))) ι).continuous.comp
      (continuous_pullback_tangentSpace_mk ι continuous_subtype_val continuous_fst
        (continuous_snd.smul (continuous_subtype_val.comp continuous_fst)))

/-! ### An axis of the plane -/

/-- For the first axis of the plane, two vectors at a point have the same class exactly when
their second coordinates agree: the normal bundle of the axis is the product `ℝ × ℝ`. -/
theorem mk_axis_eq_mk_iff (x : ℝ) (w w' : ℝ × ℝ) :
    cls 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) (fun t : ℝ => ((t, 0) : ℝ × ℝ)) x w =
      cls 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) (fun t : ℝ => ((t, 0) : ℝ × ℝ)) x w' ↔ w.2 = w'.2 := by
  have hd : ∀ u : ℝ, (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) (fun t : ℝ => ((t, 0) : ℝ × ℝ)) x u : ℝ × ℝ) =
      (u, 0) := by
    intro u
    have h1 : HasFDerivAt (fun t : ℝ => ((t, 0) : ℝ × ℝ))
        ((ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] ℝ)) x :=
      (hasFDerivAt_id x).prodMk (hasFDerivAt_const (0 : ℝ) x)
    rw [mfderiv_eq_fderiv, h1.fderiv]
    rfl
  refine (mk_eq_mk_iff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) (fun t : ℝ => ((t, 0) : ℝ × ℝ)) x w w').trans ?_
  constructor
  · rintro ⟨u, hu⟩
    have h2 := congrArg Prod.snd ((hd u).symm.trans hu)
    have h3 : (0 : ℝ) = w.2 - w'.2 := h2
    linarith
  · intro h
    refine ⟨w.1 - w'.1, (hd _).trans ?_⟩
    exact Prod.ext rfl (sub_eq_zero.2 h).symm

end Manifold.quotientNormalBundle.Sanity
