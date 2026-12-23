import Canon.Lemmas.CobordismLow.CW.DiscLift
import Canon.Topology.ClassifyingReduction

/-!
# Extending and reducing the structure group of a principal bundle

Let `χ : G → H` be a homomorphism, `pr : P → X` a principal `G`-bundle and `π : Q → X` a principal
`H`-bundle. The structure group of `Q` reduces to `G` along `χ` when `Q` is the bundle
`(H × P)/G` that `P` and `χ` determine. Here this is compared with the form used in the
library, a continuous map `P → Q` over `X` that is equivariant along `χ`, and applied to the
orthonormal frames of the vector bundle of a classifying pair.

## Main definitions

* `Checks.FrameBundle.Extension χ P`: the space `(H × P)/G`, in which `(h, p)` and
  `(h * (χ g)⁻¹, g • p)` are one point, with `H` acting on the first factor.

## Main statements

* `Checks.FrameBundle.exists_homeomorph_extension`: a map `P → Q` over `X` that is equivariant
  along `χ` makes `Q` the extension of `P`.
* `Checks.FrameBundle.exists_map_iff_exists_extension`: such maps are the same as equivariant maps
  of the extension to `Q` over `X`, which are the reductions of the structure group in the sense of
  Davis and Kirk.
* `Checks.FrameBundle.exists_homeomorph_frames`: the orthonormal frames of the bundle of a
  classifying pair are `(O(n) × EG)/G`.
-/

open Topology

namespace Checks.FrameBundle

section Extension

variable {G H : Type*} [Group G] [Group H] (χ : G →* H) (P : Type*) [MulAction G P]

/-- The pairs `(h, p)` and `(h * (χ g)⁻¹, g • p)` are related. -/
def extensionSetoid : Setoid (H × P) where
  r a b := ∃ g : G, b = (a.1 * (χ g)⁻¹, g • a.2)
  iseqv :=
    { refl := fun a => ⟨1, by simp⟩
      symm := by
        rintro a _ ⟨g, rfl⟩
        exact ⟨g⁻¹, by simp⟩
      trans := by
        rintro a _ _ ⟨g, rfl⟩ ⟨k, rfl⟩
        exact ⟨k * g, by simp [mul_smul, mul_assoc]⟩ }

/-- The space `(H × P)/G` determined by a space `P` with an action of `G` and a homomorphism
`χ : G → H`. -/
def Extension : Type _ :=
  Quotient (extensionSetoid χ P)

namespace Extension

variable {χ P}

/-- The class of a pair. -/
def mk (h : H) (p : P) : Extension χ P :=
  Quotient.mk (extensionSetoid χ P) (h, p)

/-- The topology of the quotient. -/
instance [TopologicalSpace H] [TopologicalSpace P] : TopologicalSpace (Extension χ P) :=
  inferInstanceAs (TopologicalSpace (Quotient (extensionSetoid χ P)))

/-- An element of `G` moves from one factor to the other. -/
theorem mk_smul (h : H) (g : G) (p : P) : mk h (g • p) = (mk (h * χ g) p : Extension χ P) :=
  (Quotient.sound ⟨g, by simp⟩ : mk (h * χ g) p = mk h (g • p)).symm

end Extension

end Extension

section Principal

variable {G H P Q X : Type*} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
  [ContinuousMul H] [ContinuousInv H] [TopologicalSpace P] [MulAction G P] [TopologicalSpace Q]
  [MulAction H Q] [TopologicalSpace X] {pr : P → X} {π : Q → X} {χ : G →* H} {φ : P → Q}

omit [ContinuousMul H] [ContinuousInv H] [TopologicalSpace H] [Group H] in
/-- A principal bundle has a local section through every point. -/
theorem exists_local_section (hpr : IsPrincipalBundle G pr) (p₀ : P) :
    ∃ s : X → P, ContinuousAt s (pr p₀) ∧ s (pr p₀) = p₀ ∧ ∀ᶠ x in 𝓝 (pr p₀), pr (s x) = x := by
  obtain ⟨e, hx, -⟩ := hpr (pr p₀)
  have hp₀ : p₀ ∈ e.source := e.mem_source.2 hx
  have ht : (pr p₀, (e p₀).2) ∈ e.target := e.mem_target.2 hx
  have hcont : ContinuousAt (fun x : X => (x, (e p₀).2)) (pr p₀) :=
    continuousAt_id.prodMk continuousAt_const
  refine ⟨fun x => e.toOpenPartialHomeomorph.symm (x, (e p₀).2), ?_, ?_, ?_⟩
  · exact ContinuousAt.comp (g := e.toOpenPartialHomeomorph.symm)
      (e.toOpenPartialHomeomorph.symm.continuousAt ht) hcont
  · have h : (pr p₀, (e p₀).2) = e p₀ := by rw [← e.coe_fst hp₀]
    change e.toOpenPartialHomeomorph.symm (pr p₀, (e p₀).2) = p₀
    rw [h]
    exact e.toOpenPartialHomeomorph.left_inv hp₀
  · filter_upwards [e.open_baseSet.mem_nhds hx] with x hx'
    exact e.proj_symm_apply (e.mem_target.2 hx')

/-- The element of the group that carries one point of a fibre to another depends continuously on
the two points. -/
theorem exists_continuousAt_translation (hπ : IsPrincipalBundle H π) {f : Q → Q} {q₀ : Q}
    (hf : ContinuousAt f q₀) (hfπ : ∀ᶠ q in 𝓝 q₀, π (f q) = π q) :
    ∃ k : Q → H, ContinuousAt k q₀ ∧ ∀ᶠ q in 𝓝 q₀, q = k q • f q := by
  obtain ⟨e, hx, he⟩ := hπ.exists_leftChart (π q₀)
  have hq₀ : q₀ ∈ e.source := e.mem_source.2 hx
  have hfq₀ : f q₀ ∈ e.source := e.mem_source.2 (hfπ.self_of_nhds ▸ hx)
  have h1 : ContinuousAt (fun q => (e q).2) q₀ :=
    continuousAt_snd.comp (e.continuousAt hq₀)
  have h2 : ContinuousAt (fun q => (e (f q)).2) q₀ :=
    continuousAt_snd.comp (ContinuousAt.comp (g := e) (e.continuousAt hfq₀) hf)
  refine ⟨fun q => (e q).2 * ((e (f q)).2)⁻¹, h1.mul h2.inv, ?_⟩
  filter_upwards [e.open_source.mem_nhds hq₀, hf (e.open_source.mem_nhds hfq₀), hfπ]
    with q hq hfq hfπq
  obtain ⟨h3, h4⟩ := he (f q) hfq ((e q).2 * ((e (f q)).2)⁻¹)
  refine e.injOn hq h3 ?_
  change e q = e _
  rw [h4, inv_mul_cancel_right, e.coe_fst hfq, hfπq, e.mk_proj_snd hq]

variable (hpr : IsPrincipalBundle G pr) (hπ : IsPrincipalBundle H π) (hφ : Continuous φ)
  (hproj : ∀ p, π (φ p) = pr p) (hχ : ∀ (g : G) (p : P), φ (g • p) = χ g • φ p)

include hpr hπ hφ hproj in
/-- The map `(h, p) ↦ h • φ p` is an open quotient map. -/
theorem isOpenQuotientMap_smul : IsOpenQuotientMap fun a : H × P => a.1 • φ a.2 := by
  have hs : ContinuousSMul H Q := hπ.continuousSMul
  refine ⟨fun q => ?_, continuous_fst.smul (hφ.comp continuous_snd), ?_⟩
  · obtain ⟨p, hp⟩ := hpr.surjective (π q)
    obtain ⟨h, hq⟩ := hπ.exists_smul_eq (p := φ p) (q := q) ((hproj p).trans hp)
    exact ⟨(h, p), hq⟩
  · refine IsOpenMap.of_nhds_le ?_
    rintro ⟨h₀, p₀⟩
    set q₀ := h₀ • φ p₀ with hq₀
    have hπq₀ : π q₀ = pr p₀ := (hπ.map_smul _ _).trans (hproj p₀)
    obtain ⟨s, hs₁, hs₂, hs₃⟩ := exists_local_section hpr p₀
    rw [← hπq₀] at hs₁ hs₂ hs₃
    have hsπ : ContinuousAt (fun q => s (π q)) q₀ :=
      ContinuousAt.comp hs₁ hπ.continuous.continuousAt
    obtain ⟨k, hk₁, hk₂⟩ := exists_continuousAt_translation hπ (f := fun q => φ (s (π q)))
      (q₀ := q₀) (hφ.continuousAt.comp hsπ)
      ((hπ.continuous.continuousAt.eventually hs₃).mono fun q hq => (hproj _).trans hq)
    have hk₀ : k q₀ = h₀ := by
      have h : q₀ = k q₀ • φ (s (π q₀)) := hk₂.self_of_nhds
      rw [hs₂] at h
      exact CobordismLow.eq_of_smul_eq_smul hπ (h.symm.trans hq₀)
    have hσ : Filter.Tendsto (fun q => (k q, s (π q))) (𝓝 q₀) (𝓝 (h₀, p₀)) := by
      have h := hk₁.prodMk hsπ
      rwa [ContinuousAt, hk₀, hs₂] at h
    intro t ht
    filter_upwards [hσ ht, hk₂] with q hq hq'
    rw [hq']
    exact hq

include hpr hπ hproj hχ in
omit [ContinuousMul H] [ContinuousInv H] in
/-- Two pairs have the same image exactly when they are one point of the extension. -/
theorem smul_eq_smul_iff (a b : H × P) :
    a.1 • φ a.2 = b.1 • φ b.2 ↔ (extensionSetoid χ P).r a b := by
  obtain ⟨h, p⟩ := a
  obtain ⟨k, q⟩ := b
  constructor
  · intro e
    have hpq : pr p = pr q := by
      have := congrArg π e
      rwa [hπ.map_smul, hπ.map_smul, hproj, hproj] at this
    obtain ⟨g, rfl⟩ := hpr.exists_smul_eq hpq
    refine ⟨g, Prod.ext ?_ rfl⟩
    change h • φ p = k • φ (g • p) at e
    rw [hχ, ← mul_smul] at e
    exact eq_mul_inv_of_mul_eq (CobordismLow.eq_of_smul_eq_smul hπ e).symm
  · rintro ⟨g, e⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    change h • φ p = (h * (χ g)⁻¹) • φ (g • p)
    rw [hχ, ← mul_smul, inv_mul_cancel_right]

include hpr hπ hφ hproj hχ in
/-- **A map over the base that is equivariant along `χ` makes `Q` the extension of `P`**: the
class of `(h, p)` corresponds to `h • φ p`. -/
theorem exists_homeomorph_extension : ∃ r : Extension χ P ≃ₜ Q, ∀ h p, r (.mk h p) = h • φ p := by
  have hq := isOpenQuotientMap_smul hpr hπ hφ hproj
  have hiff := smul_eq_smul_iff hpr hπ hproj hχ
  let r : Extension χ P → Q := Quotient.lift (fun a : H × P => a.1 • φ a.2) fun a b e =>
    (hiff a b).2 e
  have hr : Function.Bijective r := by
    refine ⟨?_, fun q => ?_⟩
    · rintro ⟨a⟩ ⟨b⟩ e
      exact Quotient.sound ((hiff a b).1 e)
    · obtain ⟨a, ha⟩ := hq.surjective q
      exact ⟨.mk a.1 a.2, ha⟩
  have hopen : IsOpenMap r := fun U hU => by
    have h := hq.isOpenMap _ (hU.preimage continuous_quotient_mk')
    refine (congrArg IsOpen (Set.ext fun q => ?_)).mp h
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact ⟨_, ha, rfl⟩
    · rintro ⟨⟨a⟩, ha, rfl⟩
      exact ⟨a, ha, rfl⟩
  exact ⟨(Equiv.ofBijective r hr).toHomeomorphOfContinuousOpen (hq.continuous.quotient_lift _)
    hopen, fun _ _ => rfl⟩

include hpr hπ in
/-- **Reduction of the structure group.** There is a continuous map from `P` to `Q` over `X` that
is equivariant along `χ` exactly when there is a continuous equivariant map from the extension
`(H × P)/G` to `Q` over `X`. -/
theorem exists_map_iff_exists_extension :
    (∃ φ : P → Q, Continuous φ ∧ (∀ p, π (φ p) = pr p) ∧ ∀ (g : G) (p : P), φ (g • p) = χ g • φ p) ↔
      ∃ r : Extension χ P → Q, Continuous r ∧ (∀ h p, π (r (.mk h p)) = pr p) ∧
        ∀ k h p, r (.mk (k * h) p) = k • r (.mk h p) := by
  constructor
  · rintro ⟨φ, hφ, hproj, hχ⟩
    obtain ⟨r, hr⟩ := exists_homeomorph_extension hpr hπ hφ hproj hχ
    exact ⟨r, r.continuous, fun h p => by rw [hr, hπ.map_smul, hproj],
      fun k h p => by rw [hr, hr, mul_smul]⟩
  · rintro ⟨r, hr, hproj, hrk⟩
    refine ⟨fun p => r (.mk 1 p), ?_, fun p => hproj 1 p, fun g p => ?_⟩
    · exact hr.comp (continuous_quotient_mk'.comp (continuous_const.prodMk continuous_id))
    · change r (.mk 1 (g • p)) = χ g • r (.mk 1 p)
      rw [Extension.mk_smul, one_mul, ← hrk, mul_one]

end Principal

section Classifying

variable {G P X : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace P] [MulAction G P]
  [TopologicalSpace X] {n : ℕ} {E : X → Type*}
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (Bundle.TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin n)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) E]
  {χ : G →* Matrix.orthogonalGroup (Fin n) ℝ} {pr : P → X}
  {φ : P → (Bundle.orthonormalFrameBundle n E).TotalSpace}

/-- **The frames of the bundle determined by `χ` are `(O(n) × EG)/G`.** -/
theorem exists_homeomorph_frames (h : Bundle.IsClassifyingReduction χ pr φ) :
    ∃ r : Extension χ P ≃ₜ (Bundle.orthonormalFrameBundle n E).TotalSpace,
      ∀ k p, r (.mk k p) = k • φ p :=
  exists_homeomorph_extension h.1 (Bundle.orthonormalFrameBundle n E).isPrincipalBundle h.2.2.1
    h.2.2.2.1 h.2.2.2.2

end Classifying

end Checks.FrameBundle
