import Canon.Geometry.Manifold.Teichmuller.TwistFlow
import Canon.Models.TorusMeridianTwist
import Mathlib.Topology.ContinuousMap.Algebra

open scoped Manifold ContDiff

noncomputable section

attribute [local instance] CharacterVariety.homTopology

universe u

namespace SplitSurface.TwistFlowSanity

variable {S : Type u} [TopologicalSpace S] {α : Set S} (σ : SplitSurface S α) {x : S}

/-- The identity flow `Ξ_t = id` as a generalized twist flow (`g_t = 1`). -/
def idTwistFlow (G : Type*) [Group G] [TopologicalSpace G] : σ.GeneralizedTwistFlow x G where
  toFlow := Flow.id ℝ _
  isTrivialOn _ _ _ := ⟨1, fun t ℓ => by simp⟩

/-- The global conjugation flow `Ξ_tφ = h_t φ h_t⁻¹` by a continuous one-parameter subgroup `h` of
`G` is a generalized twist flow (with `g_t = h_t` on every component). -/
theorem exists_generalizedTwistFlow_conj {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (h : ℝ → G) (hc : Continuous h) (h0 : h 0 = 1)
    (hadd : ∀ s t, h (s + t) = h s * h t) :
    ∃ Ξ : σ.GeneralizedTwistFlow x G, ∀ t φ y, Ξ.toFlow t φ y = h t * φ y * (h t)⁻¹ := by
  refine ⟨{ toFlow :=
              { toFun := fun t φ => (MulAut.conj (h t)).toMonoidHom.comp φ
                cont' := ?_
                map_add' := fun s t φ => ?_
                map_zero' := fun φ => ?_ }
            isTrivialOn := fun φ c p => ⟨⟨h, hc⟩, fun t ℓ => rfl⟩ }, fun t φ y => rfl⟩
  · refine continuous_induced_rng.2 (continuous_pi fun y => ?_)
    have hy : Continuous fun φ : FundamentalGroup.Concat S x →* G => φ y :=
      (continuous_apply y).comp continuous_induced_dom
    exact ((hc.comp continuous_fst).mul (hy.comp continuous_snd)).mul (hc.comp continuous_fst).inv
  · ext y; simp [hadd, mul_assoc]
  · ext y; simp [h0]

/-- A single path `g_t` serves the whole of `π₁(C)`: if `φ(y) = φ(y')` for `y, y' ∈ π₁(C)`, then
`Ξ_tφ(y) = Ξ_tφ(y')`. -/
theorem apply_loopClass_eq {G : Type*} [Group G] [TopologicalSpace G]
    (Ξ : σ.GeneralizedTwistFlow x G) (φ : FundamentalGroup.Concat S x →* G) {c : σ.carrier}
    (p : Path x (σ.proj c)) (ℓ ℓ' : Path c c) (hφ : φ (σ.loopClass p ℓ) = φ (σ.loopClass p ℓ'))
    (t : ℝ) : Ξ.toFlow t φ (σ.loopClass p ℓ) = Ξ.toFlow t φ (σ.loopClass p ℓ') := by
  obtain ⟨g, hg⟩ := Ξ.isTrivialOn φ c p
  rw [hg t ℓ, hg t ℓ', hφ]

/-- For abelian `G`, a generalized twist flow leaves `φ` unchanged on each `π₁(C)`. -/
theorem apply_loopClass_of_comm {G : Type*} [CommGroup G] [TopologicalSpace G]
    (Ξ : σ.GeneralizedTwistFlow x G) (φ : FundamentalGroup.Concat S x →* G) {c : σ.carrier}
    (p : Path x (σ.proj c)) (ℓ : Path c c) (t : ℝ) :
    Ξ.toFlow t φ (σ.loopClass p ℓ) = φ (σ.loopClass p ℓ) := by
  obtain ⟨g, hg⟩ := Ξ.isTrivialOn φ c p
  rw [hg t ℓ, mul_inv_cancel_comm]

/-- On the chosen component `C₀` of a normalized twist flow, every conjugating path `g_t` of the
twist condition at `(basepoint, path)` centralizes `φ(π₁(C₀))`. -/
theorem normalized_isTrivialOn_commute {G : Type*} [Group G] [TopologicalSpace G]
    (N : σ.NormalizedGeneralizedTwistFlow x G) (φ : FundamentalGroup.Concat S x →* G)
    (g : C(ℝ, G)) (hg : ∀ (t : ℝ) (ℓ : Path N.basepoint N.basepoint),
      N.toFlow t φ (σ.loopClass N.path ℓ) = g t * φ (σ.loopClass N.path ℓ) * (g t)⁻¹)
    (t : ℝ) (ℓ : Path N.basepoint N.basepoint) :
    Commute (g t) (φ (σ.loopClass N.path ℓ)) := by
  have := hg t ℓ
  rw [N.map_loopClass] at this
  exact mul_inv_eq_iff_eq_mul.1 this.symm

/-- A normalized twist flow that is a global conjugation flow `h_t φ h_t⁻¹` conjugates by elements
centralizing `φ(π₁(C₀))`. -/
theorem normalized_conj_commute {G : Type*} [Group G] [TopologicalSpace G]
    (N : σ.NormalizedGeneralizedTwistFlow x G) (h : ℝ → G)
    (hN : ∀ t φ y, N.toFlow t φ y = h t * φ y * (h t)⁻¹) (t : ℝ)
    (φ : FundamentalGroup.Concat S x →* G) (ℓ : Path N.basepoint N.basepoint) :
    Commute (h t) (φ (σ.loopClass N.path ℓ)) := by
  have := N.map_loopClass t φ ℓ
  rw [hN] at this
  exact mul_inv_eq_iff_eq_mul.1 this

/-- The identity flow is a normalized twist flow for every choice of component `C₀` and path. -/
theorem exists_normalized_id (G : Type*) [Group G] [TopologicalSpace G] (c₀ : σ.carrier)
    (p₀ : Path x (σ.proj c₀)) :
    ∃ N : σ.NormalizedGeneralizedTwistFlow x G, N.basepoint = c₀ ∧ ∀ t φ, N.toFlow t φ = φ :=
  ⟨{ idTwistFlow σ G with basepoint := c₀, path := p₀, map_loopClass := fun _ _ _ => rfl },
    rfl, fun _ _ => rfl⟩

variable {E HG : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace HG]
  {I : ModelWithCorners ℝ E HG}

/-- The zero field is a generalized twist field (the field of the identity flow). -/
theorem isGeneralizedTwistField_zero (G : Type*) [Group G] [TopologicalSpace G]
    [ChartedSpace HG G] [LieGroup I ∞ G] :
    σ.IsGeneralizedTwistField (x := x) (I := I) (G := G) fun _ _ => 0 := by
  refine ⟨idTwistFlow σ G, fun φ y => ?_⟩
  have h0 : (1 : ℝ →L[ℝ] ℝ).smulRight (0 : GroupLieAlgebra I G) = 0 := by ext; simp
  exact (hasMFDerivAt_const (I := 𝓘(ℝ, ℝ)) (I' := I) (φ y * (φ y)⁻¹) (0 : ℝ)).congr_mfderiv
    h0.symm

/-- For abelian `G`, a generalized twist field vanishes on every `π₁(C)`. -/
theorem isGeneralizedTwistField_eq_zero_of_comm {G : Type*} [CommGroup G] [TopologicalSpace G]
    [ChartedSpace HG G] [LieGroup I ∞ G]
    {ξ : (FundamentalGroup.Concat S x →* G) → FundamentalGroup.Concat S x → GroupLieAlgebra I G}
    (hξ : σ.IsGeneralizedTwistField ξ) (φ : FundamentalGroup.Concat S x →* G) {c : σ.carrier}
    (p : Path x (σ.proj c)) (ℓ : Path c c) : ξ φ (σ.loopClass p ℓ) = 0 := by
  obtain ⟨Ξ, hΞ⟩ := hξ
  have h1 := hΞ φ (σ.loopClass p ℓ)
  have hconst : (fun t : ℝ => Ξ.toFlow t φ (σ.loopClass p ℓ) * (φ (σ.loopClass p ℓ))⁻¹) =
      fun _ => (1 : G) :=
    funext fun t => by rw [apply_loopClass_of_comm σ Ξ, mul_inv_cancel]
  rw [hconst] at h1
  have h2 := hasMFDerivAt_unique h1 (hasMFDerivAt_const (I := 𝓘(ℝ, ℝ)) (I' := I) (1 : G) (0 : ℝ))
  have h3 : ((1 : ℝ →L[ℝ] ℝ).smulRight (ξ φ (σ.loopClass p ℓ))) (1 : ℝ) =
      (0 : ℝ →L[ℝ] GroupLieAlgebra I G) (1 : ℝ) :=
    congrArg (fun L => L (1 : ℝ)) h2
  simpa using h3

end SplitSurface.TwistFlowSanity

namespace HNNExtension.TwistFlowSanity

/-- The symmetric group `S₃`. -/
abbrev P3 : Type := Equiv.Perm (Fin 3)

/-- The 3-cycle `0 ↦ 1 ↦ 2 ↦ 0`. -/
def c3 : P3 := Equiv.swap 0 1 * Equiv.swap 1 2

/-- The HNN extension of `P3` over the trivial subgroup, `P3 * ⟨t⟩`. -/
abbrev HP3 : Type := HNNExtension P3 (⊥ : Subgroup P3) ⊥ (MulEquiv.refl _)

/-- The representation `HP3 → P3`, identity on `P3` and `t ↦ c3`. -/
def φ3 : HP3 →* P3 :=
  lift (MonoidHom.id P3) c3 fun a => by simp [Subgroup.mem_bot.1 a.2]

lemma mem_centralizer_φ3 (g : P3) :
    g ∈ Subgroup.centralizer (((⊥ : Subgroup P3).map (φ3.comp of) : Subgroup P3) : Set P3) := by
  rw [Subgroup.map_bot]
  refine Subgroup.mem_centralizer_iff.2 fun h hh => ?_
  rw [SetLike.mem_coe, Subgroup.mem_bot] at hh
  simp [hh]

/-- Formula (4.6) on `π₁(S|α)`: the twisted homomorphism agrees with `φ` on the base group. -/
theorem twistHom_comp_of {K : Type*} [Group K] {A B : Subgroup K} {e : A ≃* B} {G : Type*}
    [Group G] (φ : HNNExtension K A B e →* G)
    (ζ : Subgroup.centralizer ((A.map (φ.comp of) : Subgroup G) : Set G)) :
    (twistHom φ ζ).comp of = φ.comp of := by
  ext g; simp [twistHom]

/-- On `HP3` with `φ(t) = c3` and `ζ = c3`, the twisted stable letter is
`φ(t) ζ = c3² = c3⁻¹`. -/
theorem twistHom_φ3_t : twistHom φ3 ⟨c3, mem_centralizer_φ3 c3⟩ t = c3⁻¹ := by
  simp only [twistHom, lift_t, φ3]
  decide

/-- The twist is a flow in `ζ`: twisting by `ζ₁` and then by `ζ₂` is twisting by `ζ₁ ζ₂`. -/
theorem twistHom_twistHom {K : Type*} [Group K] {A B : Subgroup K} {e : A ≃* B} {G : Type*}
    [Group G] (φ : HNNExtension K A B e →* G)
    (ζ₁ ζ₂ : Subgroup.centralizer ((A.map (φ.comp of) : Subgroup G) : Set G)) :
    twistHom (twistHom φ ζ₁) ⟨ζ₂, by rw [twistHom_comp_of]; exact ζ₂.2⟩ = twistHom φ (ζ₁ * ζ₂) := by
  apply hom_ext
  · ext g; simp [twistHom]
  · simp [twistHom, mul_assoc]
    rfl

/-- The twist by `ζ` fixes `φ` exactly when `ζ = 1`. -/
theorem twistHom_eq_self_iff {K : Type*} [Group K] {A B : Subgroup K} {e : A ≃* B} {G : Type*}
    [Group G] (φ : HNNExtension K A B e →* G)
    (ζ : Subgroup.centralizer ((A.map (φ.comp of) : Subgroup G) : Set G)) :
    twistHom φ ζ = φ ↔ ζ = 1 := by
  constructor
  · intro h
    have := congrArg (fun f => f t) h
    simp only [twistHom, lift_t] at this
    exact Subtype.ext (by simpa using this)
  · rintro rfl
    apply hom_ext
    · ext g; simp [twistHom]
    · simp [twistHom]

end HNNExtension.TwistFlowSanity

namespace Monoid.PushoutI.TwistFlowSanity

open HNNExtension.TwistFlowSanity

/-- The trivial maps `1 → P3`, two of them. -/
abbrev ψ2 : ∀ _ : Fin 2, Unit →* P3 := fun _ => 1

/-- The folding map `P3 * P3 → P3`, the identity on each factor. -/
def fold : PushoutI ψ2 →* P3 :=
  lift (fun _ => MonoidHom.id P3) 1 fun _ => by ext; simp

lemma mem_centralizer_fold (g : P3) :
    g ∈ Subgroup.centralizer ((fold.comp (base ψ2)).range : Set P3) := by
  refine Subgroup.mem_centralizer_iff.2 fun h hh => ?_
  obtain ⟨u, rfl⟩ := MonoidHom.mem_range.1 hh
  simp [fold]

/-- Test, formula (4.4) with `ζ = ![1, c3]`: the transposition `(0 1)` in the second factor is
sent to `c3 (0 1) c3⁻¹ = (1 2)`. -/
theorem twistHom_fold_of_one :
    twistHom fold (fun i => ⟨![1, c3] i, mem_centralizer_fold _⟩) (of 1 (Equiv.swap 0 1)) =
      Equiv.swap 1 2 := by
  simp only [twistHom, lift_of, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    MulAut.conj_apply, fold, MonoidHom.id_apply]
  decide

/-- For `ζ = 1` the separating twist returns `φ`. -/
theorem twistHom_one {ι : Type*} {K : ι → Type*} [∀ i, Group (K i)] {H : Type*} [Group H]
    {ψ : ∀ i, H →* K i} {G : Type*} [Group G] (φ : PushoutI ψ →* G) :
    twistHom φ (fun _ => 1) = φ := by
  apply hom_ext
  · intro i; ext g; simp [twistHom]
  · ext h; simp [twistHom]

/-- The separating twist fixes `φ` on the amalgamated subgroup `⟨α⟩`. -/
theorem twistHom_comp_base {ι : Type*} {K : ι → Type*} [∀ i, Group (K i)] {H : Type*} [Group H]
    {ψ : ∀ i, H →* K i} {G : Type*} [Group G] (φ : PushoutI ψ →* G)
    (ζ : ι → Subgroup.centralizer ((φ.comp (base ψ)).range : Set G)) :
    (twistHom φ ζ).comp (base ψ) = φ.comp (base ψ) := by
  ext h; simp [twistHom]

end Monoid.PushoutI.TwistFlowSanity

namespace SplitSurface.TwistFlowSanity

open Canon.Models.TorusMeridianTwist

/-- Goldman, *… surface group representations*, §4, Definition 4.2, printed p. 286, pdf p. 24:
defines a generalized twist flow as a flow whose deformation acts, on each component of `S|α`,
in the way the twist clause below describes (conjugation by a path `g_t`).
Theorem 4.7, printed p. 288, pdf p. 26, gives the flow used below, in terms of formula (4.6).
That it covers the Hamiltonian flow is not stated here.
The term: the flow of Theorem 4.7 (printed p. 288, pdf p. 26; formula (4.6) printed p. 287,
pdf p. 25), specialised by us (the pages print neither the torus nor `G = ℝ`) to the
nonseparating meridian `α` of the torus `T² = ℝ/ℤ × ℝ/ℤ`, cut along `α` into the closed annulus,
with `G = (ℝ, +)` and the invariant function `f(g) = g²/2`, variation taken as `F(g) = g`
(form `xy` on `𝔤 = ℝ`; §1 not quoted), `ζ_t = exp(tF(φ(α))) = t φ(α)`:
`Ξ_tφ = φ · (t φ(α)) w`, `w` the winding number across `α`. So `Ξ_tφ = φ` on the image of
`π₁(S|α)` (`G` is abelian, so the conjugating path is `g_t = 1` and the twist clause reads
`Ξ_tφ = φ` on `π₁(S|α)`; conjugation by a nontrivial `g_t` is not exercised) and
`Ξ_tφ(β) = φ(β) + t φ(α)` on the longitude `β`. -/
def goldmanTwistFlow : torusSplit.GeneralizedTwistFlow x0 (Multiplicative ℝ) where
  toFlow := goldmanFlow
  isTrivialOn φ c p := ⟨1, fun t ℓ => (goldmanTwist_mk_loop t φ (c := c) p ℓ).trans (by
    simp only [ContinuousMap.one_apply, one_mul, inv_one, mul_one]; rfl)⟩

/-- Goldman, §4.1, after Theorem 4.3, printed p. 286, pdf p. 24: for nonseparating `α`, a
generalized twist flow can be normalized, at a chosen component and path, so that it fixes `φ`
on `π₁(S|α)`.
The degenerate term (abelian `G`): in an abelian group every generalized twist flow is normalized
(`apply_loopClass_of_comm`), at every basepoint and path, so the normalization clause adds
nothing here. `goldmanTwistFlow`, with chosen component the connected annulus `S|α` through
`(0, 0)` and the constant path; `Ξ_tφ(y) = φ(y)` for every `y ∈ π₁(S|α)`. -/
def goldmanNormalizedTwistFlow :
    torusSplit.NormalizedGeneralizedTwistFlow x0 (Multiplicative ℝ) :=
  { goldmanTwistFlow with
    basepoint := basePt
    path := Path.refl x0
    map_loopClass := fun t φ ℓ => goldmanTwist_mk_loop t φ (c := basePt) (Path.refl x0) ℓ }

/-- Identification of the term: `Ξ_tφ(y) = φ(y) + t φ(α) w(y)` (written multiplicatively), with
`w` the winding number across the meridian. -/
theorem goldmanTwistFlow_apply (t : ℝ) (φ : FundamentalGroup.Concat Torus x0 →* Multiplicative ℝ)
    (y : FundamentalGroup.Concat Torus x0) :
    goldmanTwistFlow.toFlow t φ y =
      φ y * Multiplicative.ofAdd (t * Multiplicative.toAdd (φ meridianClass) * windDeg y) :=
  rfl

/-- The meridian class is the class of the loop `θ ↦ (θ, 0)` of the cut annulus. -/
theorem loopClass_meridianLoop :
    torusSplit.loopClass (Path.refl x0) meridianLoop = meridianClass :=
  rfl

/-- On the longitude (the stable letter `β`): `Ξ_tφ(β) = φ(β) + t φ(α)`, the first half of
Theorem 4.7 (printed p. 288, pdf p. 26) at the term, the Hamiltonian half not stated: formula (4.6)
with `ζ_t = t φ(α)`. -/
theorem goldmanTwistFlow_longitudeClass (t : ℝ)
    (φ : FundamentalGroup.Concat Torus x0 →* Multiplicative ℝ) :
    goldmanTwistFlow.toFlow t φ longitudeClass =
      φ longitudeClass * Multiplicative.ofAdd (t * Multiplicative.toAdd (φ meridianClass)) :=
  goldmanFlow_longitudeClass t φ

/-- The degenerate term: the identity flow on `Hom(π₁(T²), ℝ)` as a generalized twist flow about
the meridian (`g_t = 1`). -/
def idTwistFlowTorus : torusSplit.GeneralizedTwistFlow x0 (Multiplicative ℝ) :=
  idTwistFlow torusSplit (Multiplicative ℝ)

/-- The degenerate normalized term: the identity flow, normalized at the annulus through `(0, 0)`
with the constant path. -/
def idNormalizedTwistFlowTorus :
    torusSplit.NormalizedGeneralizedTwistFlow x0 (Multiplicative ℝ) :=
  { idTwistFlowTorus with
    basepoint := basePt
    path := Path.refl x0
    map_loopClass := fun _ _ _ => rfl }

/-- Separation from the degenerate term: the flow is not the identity flow `idTwistFlowTorus` of
the same cut torus; at `t = 1` it moves `φ₂ = deg ∘ pr₂` (with `φ₂(α) = 1`). -/
theorem goldmanTwistFlow_toFlow_ne_id : goldmanTwistFlow.toFlow ≠ idTwistFlowTorus.toFlow :=
  fun h => goldmanFlow_ne_id (congrArg
    (fun Ξ : Flow ℝ (FundamentalGroup.Concat Torus x0 →* Multiplicative ℝ) => Ξ 1 secondRep) h)

/-- The parent's separation restated (it reads none of `basepoint`, `path`, `map_loopClass`): the
flow differs from that of `idNormalizedTwistFlowTorus`; the underlying flow moves `φ₂` at
`t = 1`. It does not separate normalized from unnormalized flows. -/
theorem goldmanNormalizedTwistFlow_toFlow_ne_id :
    goldmanNormalizedTwistFlow.toFlow ≠ idNormalizedTwistFlowTorus.toFlow :=
  goldmanTwistFlow_toFlow_ne_id

/-- A failing competitor: the deformation `φ ↦ φ · φ₂` at time `1`, which moves `φ(α)`, is the
time-one map of no generalized twist flow about the meridian: the twist clause on the annulus
forces `Ξ_1φ(α) = φ(α)` in the abelian group `(ℝ, +)`. -/
theorem not_exists_generalizedTwistFlow_mul_secondRep :
    ¬ ∃ Ξ : torusSplit.GeneralizedTwistFlow x0 (Multiplicative ℝ),
      ∀ φ, Ξ.toFlow 1 φ = φ * secondRep := by
  rintro ⟨Ξ, hΞ⟩
  have h := apply_loopClass_of_comm torusSplit Ξ 1 (Path.refl x0) meridianLoop 1
  rw [hΞ] at h
  exact secondRep_mul_meridianClass_ne 1 h

/-- At `G = (ℝ, +)` every generalized twist flow about the meridian is normalized at the annulus
through `(0, 0)` with the constant path: the normalization clause is implied by the twist clause
at the abelian model. -/
theorem generalizedTwistFlow_real_map_loopClass
    (Ξ : torusSplit.GeneralizedTwistFlow x0 (Multiplicative ℝ)) (t : ℝ)
    (φ : FundamentalGroup.Concat Torus x0 →* Multiplicative ℝ) (ℓ : Path basePt basePt) :
    Ξ.toFlow t φ (torusSplit.loopClass (Path.refl x0) ℓ) =
      φ (torusSplit.loopClass (Path.refl x0) ℓ) :=
  apply_loopClass_of_comm torusSplit Ξ φ (Path.refl x0) ℓ t

end SplitSurface.TwistFlowSanity

namespace SplitSurface.TwistFlowSanity

open Canon.Models.TorusMeridianTwist

/-- The central twist flow about the meridian of the torus in the Heisenberg group,
`Ξ_tφ(y) = φ(y) z(t w(y))` with `z(s) = (0, 0, s)` central and `w` the winding number across `α`;
the twist clause holds with `g_t = 1`, since `w` vanishes on `π₁(S|α)`. -/
def heisTwistFlow : torusSplit.GeneralizedTwistFlow x0 Heis where
  toFlow := heisFlow
  isTrivialOn φ c p := ⟨1, fun t ℓ => (heisTwist_mk_loop t φ (c := c) p ℓ).trans (by
    simp only [ContinuousMap.one_apply, one_mul, inv_one, mul_one]; rfl)⟩

/-- The term: formula (4.6) (printed p. 287, pdf p. 25) about the nonseparating meridian of the
torus in the nonabelian Heisenberg group, with the central path `ζ_t = z(t)` in place of
`exp tF(φ(α))`, normalized on the annulus `S|α` through `(0, 0)` with the constant path:
`Ξ_tφ(y) = φ(y)` for `y ∈ π₁(S|α)`. In `Heis` the normalization clause is a constraint: a
conjugation flow satisfies the twist clause and fails it
(`exists_generalizedTwistFlow_heis_not_map_loopClass`, and at every chosen component and path
`not_exists_normalizedTwistFlow_heis_conj`). The torus, the group and `ζ_t` are
ours; the pages print none of them. -/
def heisNormalizedTwistFlow : torusSplit.NormalizedGeneralizedTwistFlow x0 Heis :=
  { heisTwistFlow with
    basepoint := basePt
    path := Path.refl x0
    map_loopClass := fun t φ ℓ => heisTwist_mk_loop t φ (c := basePt) (Path.refl x0) ℓ }

/-- Identification of the term: `Ξ_tφ(y) = φ(y) z(t w(y))`. -/
theorem heisNormalizedTwistFlow_apply (t : ℝ) (φ : FundamentalGroup.Concat Torus x0 →* Heis)
    (y : FundamentalGroup.Concat Torus x0) :
    heisNormalizedTwistFlow.toFlow t φ y = φ y * heisZ (t * windDeg y) :=
  rfl

/-- At the term, formula (4.6) on the stable letter: `Ξ_tφ(β) = φ(β) ζ_t` with `ζ_t = z(t)`, a
path from `1` in the centre (so the centralizer clause is idle, `heisZ_comm`; a noncentral `ζ_t`
is not built), while `Ξ_tφ(α) = φ(α)`. -/
theorem heisNormalizedTwistFlow_longitudeClass (t : ℝ)
    (φ : FundamentalGroup.Concat Torus x0 →* Heis) :
    heisNormalizedTwistFlow.toFlow t φ longitudeClass = φ longitudeClass * heisZ t ∧
      heisZ 0 = 1 ∧ Commute (heisZ t) (φ meridianClass) ∧
      heisNormalizedTwistFlow.toFlow t φ meridianClass = φ meridianClass :=
  ⟨heisFlow_longitudeClass t φ, heisZ_zero, heisZ_comm t _,
    heisNormalizedTwistFlow.map_loopClass t φ meridianLoop⟩

/-- The flow is not the identity: at `t = 1` it moves the trivial representation on `β` to
`z(1) ≠ 1`. -/
theorem heisNormalizedTwistFlow_toFlow_ne_id :
    heisNormalizedTwistFlow.toFlow 1 1 longitudeClass ≠ 1 := by
  rw [(heisNormalizedTwistFlow_longitudeClass 1 1).1, MonoidHom.one_apply, one_mul]
  exact heisZ_one_ne

/-- Separation, failing at the abelian model (`generalizedTwistFlow_real_map_loopClass`): in
`Heis` the conjugation flow by the noncentral `h_t = (t, 0, 0)` satisfies the twist clause but
not the normalization clause at the annulus through `(0, 0)` with the constant path; at
`φ = k ∘ φ₂`, `k(s) = (0, s, 0)`, and `t = 1` it moves `φ(α) = (0, 1, 0)`. -/
theorem exists_generalizedTwistFlow_heis_not_map_loopClass :
    ∃ Ξ : torusSplit.GeneralizedTwistFlow x0 Heis,
      ¬ ∀ (t : ℝ) (φ : FundamentalGroup.Concat Torus x0 →* Heis) (ℓ : Path basePt basePt),
        Ξ.toFlow t φ (torusSplit.loopClass (Path.refl x0) ℓ) =
          φ (torusSplit.loopClass (Path.refl x0) ℓ) := by
  obtain ⟨Ξ, hΞ⟩ := exists_generalizedTwistFlow_conj torusSplit (x := x0) heisH continuous_heisH
    heisH_zero heisH_add
  refine ⟨Ξ, fun h => heisH_one_not_commute ?_⟩
  have h1 := h 1 (heisK.comp secondRep) meridianLoop
  rw [hΞ, loopClass_meridianLoop, MonoidHom.comp_apply, secondRep_meridianClass] at h1
  exact mul_inv_eq_iff_eq_mul.1 h1

/-- A non-example: the conjugation flow by the noncentral `h_t = (t, 0, 0)` underlies no
normalized twist flow about the meridian in `Heis`, whatever the chosen component and path: by
`normalized_conj_commute`, `h_1` would commute with `φ(π₁(C₀))` for every `φ`, and it does not
commute with `(k ∘ φ₂)(ℓ) = k(1)` for the loop `ℓ` around the annulus at the chosen point. -/
theorem not_exists_normalizedTwistFlow_heis_conj :
    ¬ ∃ N : torusSplit.NormalizedGeneralizedTwistFlow x0 Heis,
      ∀ t φ y, N.toFlow t φ y = heisH t * φ y * (heisH t)⁻¹ := by
  rintro ⟨N, hN⟩
  have h := normalized_conj_commute torusSplit N heisH hN 1 (heisK.comp secondRep)
    (annulusLoop N.basepoint)
  have h2 : secondRep (torusSplit.loopClass N.path (annulusLoop N.basepoint)) =
      Multiplicative.ofAdd 1 :=
    secondRep_mk_annulusLoop N.path
  rw [MonoidHom.comp_apply, h2] at h
  exact heisH_one_not_commute h

/-- The term: a generalized twist flow about the meridian of the torus in the nonabelian
Heisenberg group with a nontrivial conjugating path, `Ξ_tφ(y) = h_t φ(y) z(t w(y)) h_t⁻¹` with
`h_t = (t, 0, 0)` noncentral: on `π₁(S|α)` the twist clause holds with `g_t = h_t`, not with
`g_t = 1`. The torus, the group and the flow are ours; the pages print none of them. -/
def heisConjTwistFlow : torusSplit.GeneralizedTwistFlow x0 Heis where
  toFlow := heisConjFlow
  isTrivialOn φ _ p := ⟨⟨heisH, continuous_heisH⟩, fun t ℓ => heisConjTwist_mk_loop t φ p ℓ⟩

/-- Identification of the term: `Ξ_tφ(y) = h_t φ(y) z(t w(y)) h_t⁻¹`. -/
theorem heisConjTwistFlow_apply (t : ℝ) (φ : FundamentalGroup.Concat Torus x0 →* Heis)
    (y : FundamentalGroup.Concat Torus x0) :
    heisConjTwistFlow.toFlow t φ y = heisH t * (φ y * heisZ (t * windDeg y)) * (heisH t)⁻¹ :=
  rfl

/-- At the term the conjugation is exercised: at `t = 1` and `φ = k ∘ φ₂` the flow moves the
meridian value `φ(α) = (0, 1, 0)`, which no generalized twist flow does at `G = (ℝ, +)`
(`generalizedTwistFlow_real_map_loopClass`). -/
theorem heisConjTwistFlow_meridianClass_ne :
    heisConjTwistFlow.toFlow 1 (heisK.comp secondRep) meridianClass ≠
      heisK.comp secondRep meridianClass := by
  intro h
  have e := heisConjTwist_mk_loop 1 (heisK.comp secondRep) (Path.refl x0) meridianLoop
  have h' : heisH 1 * (heisK.comp secondRep) meridianClass * (heisH 1)⁻¹ =
      (heisK.comp secondRep) meridianClass :=
    e.symm.trans h
  rw [MonoidHom.comp_apply, secondRep_meridianClass] at h'
  exact heisH_one_not_commute (mul_inv_eq_iff_eq_mul.1 h')

end SplitSurface.TwistFlowSanity

