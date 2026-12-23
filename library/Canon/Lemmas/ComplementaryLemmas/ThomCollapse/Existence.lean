import Canon.Lemmas.ComplementaryLemmas.ThomCollapse.AdjointThom
import Canon.Lemmas.ComplementaryLemmas.ThomCollapse.BallCollapse
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Existence of the collapse of Pontryagin and Thom

Let a compact group `G` of unitary elements act on a compact space `P`, and let the quotient of each
orbit by a subgroup `K` be embedded in a Euclidean space, such that the normal vectors up to a given
length form a tube around each orbit.  Then the collapse onto these tubes is a pointed map between
the suspensions of the Thom spaces of the adjoint bundles over `P/G` and `P/K`.

The map is continuous for two reasons.  Each point of a tube has a neighbourhood which is covered by
a compact set of normal vectors, as the nearest point of an orbit gives a normal vector.  And the
values tend to infinity with the coordinates, as a vector of the Lie algebra is determined by the
tangent vector of the orbit and its retraction to the Lie algebra of `K`.

## Main results

* `ComplementaryLemmas.ThomCollapse.continuous_of_exhaustion`: continuity by a compact exhaustion.
* `ComplementaryLemmas.ThomCollapse.exists_normal`: the nearest point of an orbit gives a normal vector.
* `ComplementaryLemmas.exists_adjointCollapse`: the collapse exists.
-/

universe t

open CategoryTheory Unitary Set Filter Topology OnePoint
open scoped unitInterval InnerProductSpace
open PointedTopCat (iteratedSuspension)
open FurtherProofs.ReflectionComparison (cubeSuspend cubeSuspend_eq_pt exists_cubeSuspend_eq)

noncomputable section

namespace ComplementaryLemmas

namespace ThomCollapse

variable {A : Type t} [NormedRing A]

section Star

variable [StarRing A]

/-- The adjoint is continuous on unitary elements, where it is the inverse. -/
theorem continuous_star_unitary : Continuous fun u : unitary A => star (u : A) := by
  rw [continuous_iff_continuousAt]
  intro u₀
  have hd : Continuous fun u : unitary A => ‖(u : A) - u₀‖ := by fun_prop
  have hd0 : Tendsto (fun u : unitary A => ‖(u : A) - u₀‖) (𝓝 u₀) (𝓝 0) := by
    have h := hd.tendsto u₀
    rwa [sub_self, norm_zero] at h
  have h1 : ∀ u : unitary A, ‖star (u : A) - star (u₀ : A)‖ ≤
      ‖star (u : A)‖ * (‖(u : A) - u₀‖ * ‖star (u₀ : A)‖) := fun u => by
    have h2 : star (u : A) - star (u₀ : A) = star (u : A) * ((u₀ - u) * star (u₀ : A)) := by
      rw [sub_mul, mul_sub, Unitary.mul_star_self_of_mem u₀.2, mul_one, ← mul_assoc,
        Unitary.star_mul_self_of_mem u.2, one_mul]
    rw [h2, norm_sub_rev (u : A)]
    exact (norm_mul_le _ _).trans (by gcongr; exact norm_mul_le _ _)
  have h2 : ∀ᶠ u : unitary A in 𝓝 u₀, ‖(u : A) - u₀‖ * ‖star (u₀ : A)‖ < 1 / 2 := by
    have h := hd0.mul_const ‖star (u₀ : A)‖
    rw [zero_mul] at h
    exact h.eventually (gt_mem_nhds one_half_pos)
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (.of_forall fun _ => norm_nonneg _)
    (h2.mono fun u hu => ?_) (g := fun u : unitary A =>
      2 * ‖star (u₀ : A)‖ * (‖(u : A) - u₀‖ * ‖star (u₀ : A)‖)) ?_)
  · have h3 := h1 u
    have h4 : ‖star (u : A)‖ ≤ ‖star (u₀ : A)‖ + ‖star (u : A) - star (u₀ : A)‖ := by
      have h := norm_add_le (star (u₀ : A)) (star (u : A) - star (u₀ : A))
      rwa [add_sub_cancel] at h
    have h5 : ‖star (u : A)‖ * (‖(u : A) - u₀‖ * ‖star (u₀ : A)‖) ≤ ‖star (u : A)‖ * (1 / 2) := by
      gcongr
    exact h3.trans (by gcongr; linarith)
  · have h := (hd0.mul_const ‖star (u₀ : A)‖).const_mul (2 * ‖star (u₀ : A)‖)
    simpa using h

end Star

section Action

variable [StarRing A] {G : Subgroup (unitary A)} (P : Action TopCat.{t} G)

theorem act_mul (g h : G) (x : P.V) : (P.ρ (g * h)).hom x = (P.ρ g).hom ((P.ρ h).hom x) := by
  rw [map_mul]
  rfl

theorem act_one (x : P.V) : (P.ρ 1).hom x = x := by
  rw [map_one]
  rfl

theorem act_inv_act (g : G) (x : P.V) : (P.ρ g⁻¹).hom ((P.ρ g).hom x) = x := by
  rw [← act_mul, inv_mul_cancel, act_one]

end Action

variable [NormedAlgebra ℝ A] [StarRing A] {G K : Subgroup (unitary A)}

/-- The adjoint action is continuous in both arguments together. -/
theorem continuous_adjointRep :
    Continuous fun q : G × lieAlgebra G => adjointRep G q.1 q.2 := by
  have h1 : Continuous fun q : G × lieAlgebra G => ((q.1 : unitary A) : A) := by fun_prop
  have h2 : Continuous fun q : G × lieAlgebra G => star ((q.1 : unitary A) : A) :=
    continuous_star_unitary.comp (by fun_prop)
  have h3 : Continuous fun q : G × lieAlgebra G => (q.2 : A) := by fun_prop
  exact continuous_induced_rng.2 (h1.mul (h3.mul h2))

theorem adjointRep_inv_apply (g : G) (X : lieAlgebra G) :
    adjointRep G g⁻¹ (adjointRep G g X) = X := by
  change (adjointRep G g⁻¹ * adjointRep G g) X = X
  rw [← map_mul, inv_mul_cancel, map_one]
  rfl

/-- The derivative of a conjugated curve. -/
theorem hasDerivAt_conj {γ : ℝ → G} {X : lieAlgebra G} (g : G)
    (hγ : HasDerivAt (fun t => ((γ t : unitary A) : A)) X 0) :
    HasDerivAt (fun t => (((g * γ t * g⁻¹ : G) : unitary A) : A)) (adjointRep G g X) 0 := by
  have h := (hγ.const_mul ((g : unitary A) : A)).mul_const (star ((g : unitary A) : A))
  rw [mul_assoc] at h
  exact h

/-- **Continuity by a compact exhaustion.**  Let a map `h` be given on the image of a map `Φ` by a
continuous map `F`, and be constant elsewhere.  If the points of the image have neighbourhoods
which are images of compact sets `D R`, and `F` tends to the constant value outside of these sets,
then `h` is continuous. -/
theorem continuous_of_exhaustion {T P S : Type*} [TopologicalSpace T] [TopologicalSpace P]
    [T2Space P] [TopologicalSpace S] {Φ : T → P} {F : T → S} {h : P → S} {D : ℝ → Set T} {s₀ : S}
    (hD : ∀ R, IsCompact (D R)) (hΦ : Continuous Φ) (hF : Continuous F)
    (hh : ∀ R, ∀ t ∈ D R, h (Φ t) = F t) (h0 : ∀ p, (∀ R, p ∉ Φ '' D R) → h p = s₀)
    (h1 : ∀ R, ∀ t ∈ D R, ∃ R', Φ '' D R' ∈ 𝓝 (Φ t))
    (h2 : ∀ W ∈ 𝓝 s₀, ∃ R, ∀ R', ∀ t ∈ D R', t ∉ D R → F t ∈ W) : Continuous h := by
  rw [continuous_iff_continuousAt]
  intro p
  by_cases hp : ∃ R, p ∈ Φ '' D R
  · obtain ⟨R, t, ht, rfl⟩ := hp
    obtain ⟨R', hR'⟩ := h1 R t ht
    refine ContinuousOn.continuousAt (continuousOn_iff_isClosed.2 fun C hC => ?_) hR'
    refine ⟨Φ '' (D R' ∩ F ⁻¹' C),
      (((hD R').inter_right (hC.preimage hF)).image hΦ).isClosed, ?_⟩
    ext q
    constructor
    · rintro ⟨hq, t, ht, rfl⟩
      exact ⟨⟨t, ⟨ht, by rwa [mem_preimage, ← hh R' t ht]⟩, rfl⟩, ⟨t, ht, rfl⟩⟩
    · rintro ⟨⟨t, ⟨ht, htC⟩, rfl⟩, hq⟩
      exact ⟨by rwa [mem_preimage, hh R' t ht], hq⟩
  · have hp' : ∀ R, p ∉ Φ '' D R := fun R hR => hp ⟨R, hR⟩
    intro W hW
    rw [h0 p hp'] at hW
    obtain ⟨R, hR⟩ := h2 W hW
    refine mem_map.2 (mem_of_superset
      (((hD R).image hΦ).isClosed.isOpen_compl.mem_nhds (hp' R)) fun q hq => ?_)
    by_cases hq' : ∃ R', q ∈ Φ '' D R'
    · obtain ⟨R', t, ht, rfl⟩ := hq'
      rw [mem_preimage, hh R' t ht]
      exact hR R' t ht fun h => hq ⟨t, h, rfl⟩
    · rw [mem_preimage, h0 q fun R' h => hq' ⟨R', h⟩]
      exact mem_of_mem_nhds hW

variable {hK : K ≤ G} {P : Action TopCat.{t} G} {N : ℕ}

/-- The points of the Thom space of the adjoint bundle for the subgroup. -/
def restrictedPoint (hK : K ≤ G) (P : Action TopCat.{t} G) (q : P.V × OnePoint (lieAlgebra K)) :
    (adjointThom K ((Action.res TopCat.{t} (Subgroup.inclusion hK)).obj P)).right :=
  Quot.mk _ (.inl q)

theorem continuous_restrictedPoint : Continuous (restrictedPoint hK P) :=
  continuous_quot_mk.comp continuous_inl

/-- The derivative of an invariant map along the orbits is invariant. -/
theorem deriv_act {emb : C(P.V, EuclideanSpace ℝ (Fin N))}
    (emb_smul : ∀ (k : K) (x : P.V), emb ((P.ρ (Subgroup.inclusion hK k)).hom x) = emb x)
    {deriv : P.V → lieAlgebra G →ₗ[ℝ] EuclideanSpace ℝ (Fin N)}
    (hasDerivAt : ∀ (x : P.V) (γ : ℝ → G) (X : lieAlgebra G), γ 0 = 1 →
      HasDerivAt (fun t => ((γ t : unitary A) : A)) X 0 →
        HasDerivAt (fun t => emb ((P.ρ (γ t)).hom x)) (deriv x X) 0)
    (k : K) (x : P.V) (X : lieAlgebra G) :
    deriv ((P.ρ (Subgroup.inclusion hK k)).hom x) (adjointRep G (Subgroup.inclusion hK k) X) =
      deriv x X := by
  obtain ⟨γ, h0, hγ⟩ := X.2
  have h1 := hasDerivAt x γ X h0 hγ
  have h2 := hasDerivAt ((P.ρ (Subgroup.inclusion hK k)).hom x)
    (fun t => Subgroup.inclusion hK k * γ t * (Subgroup.inclusion hK k)⁻¹) _
    (by rw [h0, mul_one, mul_inv_cancel]) (hasDerivAt_conj (Subgroup.inclusion hK k) hγ)
  have h3 : (fun t => emb ((P.ρ (Subgroup.inclusion hK k * γ t * (Subgroup.inclusion hK k)⁻¹)).hom
      ((P.ρ (Subgroup.inclusion hK k)).hom x))) = fun t => emb ((P.ρ (γ t)).hom x) :=
    funext fun t => by rw [act_mul, act_inv_act, act_mul, emb_smul]
  rw [h3] at h2
  exact h2.unique h1

/-- **Normal vectors.**  If a point has distance less than `r` from the image of an orbit, it is
the endpoint of a normal vector of length less than `r`. -/
theorem exists_normal [CompactSpace G] (hP : Continuous fun q : G × P.V => (P.ρ q.1).hom q.2)
    {emb : C(P.V, EuclideanSpace ℝ (Fin N))}
    {deriv : P.V → lieAlgebra G →ₗ[ℝ] EuclideanSpace ℝ (Fin N)}
    (hasDerivAt : ∀ (x : P.V) (γ : ℝ → G) (X : lieAlgebra G), γ 0 = 1 →
      HasDerivAt (fun t => ((γ t : unitary A) : A)) X 0 →
        HasDerivAt (fun t => emb ((P.ρ (γ t)).hom x)) (deriv x X) 0)
    {x : P.V} {z : EuclideanSpace ℝ (Fin N)} {r : ℝ} {g₀ : G}
    (h : ‖z - emb ((P.ρ g₀).hom x)‖ < r) :
    ∃ g : G, ‖z - emb ((P.ρ g).hom x)‖ < r ∧
      ∀ Y, ⟪deriv ((P.ρ g).hom x) Y, z - emb ((P.ρ g).hom x)⟫_ℝ = 0 := by
  have hc : Continuous fun g : G => ‖z - emb ((P.ρ g).hom x)‖ :=
    (continuous_const.sub (emb.continuous.comp (hP.comp
      (continuous_id.prodMk continuous_const)))).norm
  obtain ⟨g, -, hg⟩ := isCompact_univ.exists_isMinOn ⟨g₀, mem_univ g₀⟩ hc.continuousOn
  have hg' : ∀ g', ‖z - emb ((P.ρ g).hom x)‖ ≤ ‖z - emb ((P.ρ g').hom x)‖ := fun g' =>
    hg (mem_univ g')
  refine ⟨g, (hg' g₀).trans_lt h, fun Y => ?_⟩
  obtain ⟨γ, h0, hγ⟩ := Y.2
  have h1 := ((hasDerivAt ((P.ρ g).hom x) γ Y h0 hγ).const_sub z).norm_sq
  have h2 : IsLocalMin (fun t => ‖z - emb ((P.ρ (γ t)).hom ((P.ρ g).hom x))‖ ^ 2) 0 :=
    .of_forall fun t => by
      dsimp only
      rw [h0, act_one, ← act_mul]
      exact pow_le_pow_left₀ (norm_nonneg _) (hg' _) 2
  have h3 := IsLocalMin.hasDerivAt_eq_zero h2 h1
  rw [h0, act_one, inner_neg_right, real_inner_comm] at h3
  linarith

/-- Points of the suspension lie near the base point if their coordinates in the Euclidean space or
in the fibre of the bundle are large. -/
theorem exists_forall_norm_lt_or [CompactSpace P.V]
    {W : Set ((iteratedSuspension N).obj
      (adjointThom K ((Action.res TopCat.{t} (Subgroup.inclusion hK)).obj P))).right}
    (hW : W ∈ 𝓝 (PointedTopCat.pt _)) :
    ∃ R : ℝ, ∀ (x : P.V) (Z : lieAlgebra K) (y : EuclideanSpace ℝ (Fin N)), R < ‖y‖ ∨ R < ‖Z‖ →
      cubeSuspend _ N (toCube y, restrictedPoint hK P (x, Z)) ∈ W := by
  obtain ⟨R₁, hR₁⟩ := exists_forall_norm_lt (continuous_restrictedPoint (hK := hK) (P := P)) hW
  obtain ⟨W', hWW', hW', hpt⟩ := mem_nhds_iff.1 hW
  have hcont : Continuous fun p : ((Fin N → I) × P.V) × OnePoint (lieAlgebra K) =>
      cubeSuspend _ N (p.1.1, restrictedPoint hK P (p.1.2, p.2)) :=
    (cubeSuspend _ N).continuous.comp ((continuous_fst.comp continuous_fst).prodMk
      (continuous_restrictedPoint.comp
        ((continuous_snd.comp continuous_fst).prodMk continuous_snd)))
  obtain ⟨u, v, -, hv, hu, hi, huv⟩ := generalized_tube_lemma
    (isCompact_univ (X := (Fin N → I) × P.V)) (isCompact_singleton (x := (∞ : OnePoint _)))
    (hW'.preimage hcont) (by
      rintro ⟨⟨s, x⟩, _⟩ ⟨-, rfl⟩
      have h : cubeSuspend _ N (s, restrictedPoint hK P (x, ∞)) = PointedTopCat.pt _ :=
        cubeSuspend_eq_pt N s _ (Or.inr (adjointThom_infty (P :=
          (Action.res TopCat.{t} (Subgroup.inclusion hK)).obj P) x))
      rw [mem_preimage, h]
      exact hpt)
  obtain ⟨R₂, hR₂⟩ := ((OnePoint.isOpen_iff_of_mem
    (hi (mem_singleton _))).1 hv).2.isBounded.subset_closedBall 0
  refine ⟨max R₁ R₂, fun x Z y h => ?_⟩
  rcases h with h | h
  · exact hR₁ y ((le_max_left _ _).trans_lt h) (x, Z)
  · have hZ : (Z : OnePoint (lieAlgebra K)) ∈ v := by
      by_contra hZ
      exact ((le_max_right _ _).trans_lt h).not_ge (mem_closedBall_zero_iff.1 (hR₂ hZ))
    have hmem : ((toCube y, x), (Z : OnePoint (lieAlgebra K))) ∈ u ×ˢ v := ⟨hu (mem_univ _), hZ⟩
    exact hWW' (huv hmem)

/-- The derivative along the orbits and the retraction together are bounded below, if the elements
with derivative zero lie in the Lie algebra of the subgroup. -/
theorem exists_pos_mul_le [CompactSpace P.V] [FiniteDimensional ℝ (lieAlgebra G)]
    {deriv : P.V → lieAlgebra G →ₗ[ℝ] EuclideanSpace ℝ (Fin N)}
    (continuous_deriv : Continuous fun q : P.V × lieAlgebra G => deriv q.1 q.2)
    (mem_of_deriv : ∀ (x : P.V) (X : lieAlgebra G), deriv x X = 0 → (X : A) ∈ lieAlgebra K)
    {retract : lieAlgebra G →ₗ[ℝ] lieAlgebra K}
    (retract_of_mem : ∀ (X : lieAlgebra G) (h : (X : A) ∈ lieAlgebra K), retract X = ⟨X, h⟩) :
    ∃ δ > 0, ∀ x X, δ * ‖X‖ ≤ ‖deriv x X‖ + ‖retract X‖ := by
  have hc : Continuous fun q : P.V × lieAlgebra G => ‖deriv q.1 q.2‖ + ‖retract q.2‖ :=
    continuous_deriv.norm.add
      ((LinearMap.continuous_of_finiteDimensional retract).comp continuous_snd).norm
  obtain ⟨δ, hδ, h⟩ := ((isCompact_univ (X := P.V)).prod
    (isCompact_sphere (0 : lieAlgebra G) 1)).exists_forall_le' hc.continuousOn (a := 0) (by
      rintro ⟨x, X⟩ ⟨-, hX⟩
      by_contra h
      have h1 : deriv x X = 0 := norm_eq_zero.1 (le_antisymm
        (by linarith [norm_nonneg (retract X), not_lt.1 h]) (norm_nonneg _))
      have h2 : retract X = 0 := norm_eq_zero.1 (le_antisymm
        (by linarith [norm_nonneg (deriv x X), not_lt.1 h]) (norm_nonneg _))
      rw [retract_of_mem X (mem_of_deriv x X h1)] at h2
      have h3 : X = 0 := Subtype.ext (congrArg (Subtype.val : lieAlgebra K → A) h2)
      rw [mem_sphere_zero_iff_norm, h3, norm_zero] at hX
      exact zero_ne_one hX)
  refine ⟨δ, hδ, fun x X => ?_⟩
  by_cases hX : X = 0
  · rw [hX, map_zero, map_zero, norm_zero, norm_zero, norm_zero, mul_zero, add_zero]
  · have hX' : 0 < ‖X‖ := norm_pos_iff.2 hX
    have h1 := h (x, ‖X‖⁻¹ • X) ⟨mem_univ _, by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hX'.ne']⟩
    rw [map_smul, map_smul, norm_smul, norm_smul, norm_inv, norm_norm, ← mul_add,
      ← div_eq_inv_mul, le_div_iff₀ hX'] at h1
    exact h1

/-- The points of the ball around `c` are stretched along the lines through `c`. -/
theorem exists_univBall_eq (c : EuclideanSpace ℝ (Fin N)) {r : ℝ} (hr : 0 < r)
    (y : EuclideanSpace ℝ (Fin N)) :
    ∃ a : ℝ, a ≠ 0 ∧ OpenPartialHomeomorph.univBall c r y = c + a • y ∧ ‖a • y‖ < r := by
  have h : OpenPartialHomeomorph.univBall c r y = c + (r * (√(1 + ‖y‖ ^ 2))⁻¹) • y := by
    rw [univBall_apply c hr, OpenPartialHomeomorph.univUnitBall_apply, smul_smul]
  have h' := univBall_mem_ball c hr y
  rw [mem_ball_iff_norm, h, add_sub_cancel_left] at h'
  exact ⟨_, by positivity, h, h'⟩

/-- The points of a smaller ball are the images of vectors of bounded norm. -/
theorem exists_bound_univBall {r r' : ℝ} (hr : 0 < r) (hr' : r' < r) :
    ∃ C, ∀ c z : EuclideanSpace ℝ (Fin N), ‖z - c‖ < r' →
      ∃ y, OpenPartialHomeomorph.univBall c r y = z ∧ ‖y‖ ≤ C := by
  have h1 : r' / r < 1 := (div_lt_one hr).2 hr'
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin N))
    (r' / r)).exists_bound_of_continuousOn
      (OpenPartialHomeomorph.univUnitBall.continuousOn_symm.mono (Metric.closedBall_subset_ball h1))
  refine ⟨C, fun c z hz => ⟨OpenPartialHomeomorph.univUnitBall.symm (r⁻¹ • (z - c)), ?_, hC _ ?_⟩⟩
  · have h2 : r⁻¹ • (z - c) ∈ (OpenPartialHomeomorph.univUnitBall
        (E := EuclideanSpace ℝ (Fin N))).target := by
      refine mem_ball_zero_iff.2 ?_
      rw [norm_smul, norm_inv, Real.norm_of_nonneg hr.le, ← div_eq_inv_mul, div_lt_one hr]
      exact hz.trans hr'
    rw [univBall_apply c hr, OpenPartialHomeomorph.univUnitBall.right_inv h2,
      smul_inv_smul₀ hr.ne', add_sub_cancel]
  · rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg hr.le, ← div_eq_inv_mul]
    gcongr

end ThomCollapse

open ThomCollapse

/-- **The collapse of Pontryagin and Thom exists.**  Let a compact group `G` act on a compact space,
and let a map to a Euclidean space be constant on the orbits of a subgroup `K`, with a derivative
along the orbits of `G` that is continuous and vanishes on the Lie algebra of `K` only.  If the
normal vectors of length at most `r` at the points of one orbit of `G` have different endpoints for
different orbits of `K`, then there is a collapse with this map and this radius. -/
theorem exists_adjointCollapse {A : Type t} [NormedRing A] [NormedAlgebra ℝ A] [StarRing A]
    {G K : Subgroup (unitary A)} [CompactSpace G] [FiniteDimensional ℝ (lieAlgebra G)] (hK : K ≤ G)
    {P : Action TopCat.{t} G} [CompactSpace P.V] [T2Space P.V]
    (hP : Continuous fun q : G × P.V => (P.ρ q.1).hom q.2)
    {N : ℕ} (emb : C(P.V, EuclideanSpace ℝ (Fin N)))
    (emb_smul : ∀ (k : K) (x : P.V), emb ((P.ρ (Subgroup.inclusion hK k)).hom x) = emb x)
    (deriv : P.V → lieAlgebra G →ₗ[ℝ] EuclideanSpace ℝ (Fin N))
    (continuous_deriv : Continuous fun q : P.V × lieAlgebra G => deriv q.1 q.2)
    (hasDerivAt : ∀ (x : P.V) (γ : ℝ → G) (X : lieAlgebra G), γ 0 = 1 →
      HasDerivAt (fun t => ((γ t : unitary A) : A)) X 0 →
        HasDerivAt (fun t => emb ((P.ρ (γ t)).hom x)) (deriv x X) 0)
    (mem_of_deriv : ∀ (x : P.V) (X : lieAlgebra G), deriv x X = 0 → (X : A) ∈ lieAlgebra K)
    (retract : lieAlgebra G →ₗ[ℝ] lieAlgebra K)
    (retract_of_mem : ∀ (X : lieAlgebra G) (h : (X : A) ∈ lieAlgebra K), retract X = ⟨X, h⟩)
    (retract_adjointRep : ∀ (k : K) (X : lieAlgebra G),
      retract (adjointRep G (Subgroup.inclusion hK k) X) = adjointRep K k (retract X))
    {r : ℝ} (hr : 0 < r)
    (tube : ∀ (g : G) (x : P.V) (u v : EuclideanSpace ℝ (Fin N)), (∀ Y, ⟪deriv x Y, u⟫_ℝ = 0) →
      (∀ Y, ⟪deriv ((P.ρ g).hom x) Y, v⟫_ℝ = 0) → ‖u‖ ≤ r → ‖v‖ ≤ r →
        emb x + u = emb ((P.ρ g).hom x) + v → (g : unitary A) ∈ K) :
    ∃ c : AdjointCollapse hK P N,
      c.emb = emb ∧ c.deriv = deriv ∧ c.retract = retract ∧ c.radius = r := by
  let F : P.V × lieAlgebra G × EuclideanSpace ℝ (Fin N) → ((iteratedSuspension N).obj
      (adjointThom K ((Action.res TopCat.{t} (Subgroup.inclusion hK)).obj P))).right := fun a =>
    cubeSuspend _ N (toCube (deriv a.1 a.2.1 + a.2.2), restrictedPoint hK P (a.1, retract a.2.1))
  have hretract : Continuous retract := LinearMap.continuous_of_finiteDimensional retract
  have hF : Continuous F := by
    have h1 : Continuous fun a : P.V × lieAlgebra G × EuclideanSpace ℝ (Fin N) =>
        deriv a.1 a.2.1 + a.2.2 :=
      (continuous_deriv.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).add
        (continuous_snd.comp continuous_snd)
    have h2 : Continuous fun a : P.V × lieAlgebra G × EuclideanSpace ℝ (Fin N) =>
        ((a.1, retract a.2.1) : P.V × OnePoint (lieAlgebra K)) :=
      continuous_fst.prodMk (OnePoint.continuous_coe.comp (hretract.comp
        (continuous_fst.comp continuous_snd)))
    exact (cubeSuspend _ N).continuous.comp
      ((continuous_toCube.comp h1).prodMk (continuous_restrictedPoint.comp h2))
  let T := {a : P.V × lieAlgebra G × EuclideanSpace ℝ (Fin N) // ∀ Y, ⟪deriv a.1 Y, a.2.2⟫_ℝ = 0}
  let Ψ : T → (Fin N → I) × (adjointThom G P).right := fun a =>
    (toCube (OpenPartialHomeomorph.univBall (emb a.1.1) r a.1.2.2),
      adjointThomMk G a.1.1 a.1.2.1)
  have hfac : (fun a : T => F a.1).FactorsThrough Ψ := by
    rintro ⟨⟨x, X, y⟩, hy⟩ ⟨⟨x', X', y'⟩, hy'⟩ h
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
    obtain ⟨g, rfl, rfl⟩ := adjointThomMk_eq_iff.1 h2
    have h1' : OpenPartialHomeomorph.univBall (emb x) r y =
        OpenPartialHomeomorph.univBall (emb ((P.ρ g).hom x)) r y' := injective_toCube h1
    obtain ⟨a, -, ha, ha'⟩ := exists_univBall_eq (emb x) hr y
    obtain ⟨b, -, hb, hb'⟩ := exists_univBall_eq (emb ((P.ρ g).hom x)) hr y'
    have hg : (g : unitary A) ∈ K := tube g x (a • y) (b • y')
      (fun Y => by rw [inner_smul_right, hy Y, mul_zero])
      (fun Y => by rw [inner_smul_right, hy' Y, mul_zero]) ha'.le hb'.le (by rw [← ha, ← hb, h1'])
    have h3 : emb ((P.ρ g).hom x) = emb x := emb_smul ⟨g, hg⟩ x
    rw [h3] at h1'
    obtain rfl : y = y' := injective_univBall _ _ h1'
    have h4 : deriv ((P.ρ g).hom x) (adjointRep G g X) = deriv x X :=
      deriv_act emb_smul hasDerivAt ⟨g, hg⟩ x X
    have h5 : retract (adjointRep G g X) = adjointRep K ⟨g, hg⟩ (retract X) :=
      retract_adjointRep ⟨g, hg⟩ X
    have h6 : restrictedPoint hK P (x, retract X) =
        restrictedPoint hK P ((P.ρ g).hom x, adjointRep K ⟨g, hg⟩ (retract X)) :=
      Quot.sound (AdjointThomRel.act (G := K)
        (P := (Action.res TopCat.{t} (Subgroup.inclusion hK)).obj P) ⟨g, hg⟩ x (retract X))
    change cubeSuspend _ N (toCube (deriv x X + y), restrictedPoint hK P (x, retract X)) =
      cubeSuspend _ N (toCube (deriv ((P.ρ g).hom x) (adjointRep G g X) + y),
        restrictedPoint hK P ((P.ρ g).hom x, retract (adjointRep G g X)))
    rw [h4, h5, h6]
  let M : (Fin N → I) × (adjointThom G P).right → ((iteratedSuspension N).obj
      (adjointThom K ((Action.res TopCat.{t} (Subgroup.inclusion hK)).obj P))).right :=
    Function.extend Ψ (fun a : T => F a.1) fun _ => PointedTopCat.pt _
  have hMΨ : ∀ a : T, M (Ψ a) = F a.1 := hfac.extend_apply _
  have hM0 : ∀ p ∉ range Ψ, M p = PointedTopCat.pt _ := fun p hp =>
    Function.extend_apply' _ _ _ fun ⟨a, ha⟩ => hp ⟨a, ha⟩
  have hM : Continuous M := by
    refine isQuotientMap_quot_mk.continuous_lift_prod_right ?_
    let Φ : G × P.V × lieAlgebra G × EuclideanSpace ℝ (Fin N) →
        (Fin N → I) × ((P.V × OnePoint (lieAlgebra G)) ⊕ PUnit.{t + 1}) := fun b =>
      (toCube (OpenPartialHomeomorph.univBall (emb b.2.1) r b.2.2.2),
        .inl ((P.ρ b.1).hom b.2.1, (adjointRep G b.1 b.2.2.1 : OnePoint _)))
    let D : ℝ → Set (G × P.V × lieAlgebra G × EuclideanSpace ℝ (Fin N)) := fun R =>
      {b | ∀ Y, ⟪deriv b.2.1 Y, b.2.2.2⟫_ℝ = 0} ∩
        univ ×ˢ univ ×ˢ Metric.closedBall 0 R ×ˢ Metric.closedBall 0 R
    refine continuous_of_exhaustion (Φ := Φ) (F := fun b => F b.2) (D := D)
      (s₀ := PointedTopCat.pt _) (fun R => ?_) ?_ (hF.comp continuous_snd) (fun R b hb => ?_)
      (fun p hp => ?_) (fun R b hb => ?_) fun W hW => ?_
    · refine ((isCompact_univ.prod (isCompact_univ.prod ((isCompact_closedBall 0 R).prod
        (isCompact_closedBall 0 R))))).inter_left ?_
      rw [ofPred_forall]
      exact isClosed_iInter fun Y => isClosed_eq ((continuous_deriv.comp
        ((continuous_fst.comp continuous_snd).prodMk continuous_const)).inner
          (continuous_snd.comp (continuous_snd.comp continuous_snd))) continuous_const
    · refine (continuous_toCube.comp ((continuous_univBall emb.continuous hr).comp
        ((continuous_snd.comp (continuous_snd.comp continuous_snd)).prodMk
          (continuous_fst.comp continuous_snd)))).prodMk (continuous_inl.comp
            ((hP.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).prodMk
              (OnePoint.continuous_coe.comp (continuous_adjointRep.comp (continuous_fst.prodMk
                (continuous_fst.comp (continuous_snd.comp continuous_snd)))))))
    · have h : adjointThomMk G ((P.ρ b.1).hom b.2.1) (adjointRep G b.1 b.2.2.1) =
        adjointThomMk G b.2.1 b.2.2.1 := (adjointThomMk_eq_iff.2 ⟨b.1, rfl, rfl⟩).symm
      exact (congrArg (fun q => M (_, q)) h).trans (hMΨ ⟨b.2, hb.1⟩)
    · refine hM0 _ ?_
      rintro ⟨⟨⟨x, X, y⟩, hy⟩, h⟩
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
      obtain ⟨s, ⟨x', X'⟩ | _⟩ := p
      · induction X' using OnePoint.rec with
        | infty => exact adjointThomMk_ne_pt x X (h2.trans (adjointThom_infty x'))
        | coe X' =>
          obtain ⟨g, rfl, rfl⟩ := adjointThomMk_eq_iff.1 h2
          exact hp (max ‖X‖ ‖y‖) ⟨(g, x, X, y), ⟨hy, mem_univ _, mem_univ _,
            mem_closedBall_zero_iff.2 (le_max_left _ _),
            mem_closedBall_zero_iff.2 (le_max_right _ _)⟩, Prod.ext h1 rfl⟩
      · exact adjointThomMk_ne_pt x X h2
    · obtain ⟨g₀, x₀, X₀, y₀⟩ := b
      have hz := univBall_mem_ball (emb x₀) hr y₀
      obtain ⟨r', h1, h2⟩ := exists_between (mem_ball_iff_norm.1 hz)
      obtain ⟨C₁, hC₁⟩ := exists_bound_univBall (N := N) hr h2
      obtain ⟨C₂, hC₂⟩ := ((isCompact_univ (X := G)).prod (isCompact_closedBall (0 : lieAlgebra G)
        (‖adjointRep G g₀ X₀‖ + 1))).exists_bound_of_continuousOn continuous_adjointRep.continuousOn
      have hJ := isOpenEmbedding_toCube (N := N) |>.isOpenMap.prodMap
        ((isOpenMap_inl (Y := PUnit.{t + 1})).comp ((IsOpenMap.id (X := P.V)).prodMap
          (OnePoint.isOpenEmbedding_coe (X := lieAlgebra G)).isOpenMap))
      have hV : IsOpen {q : EuclideanSpace ℝ (Fin N) × P.V × lieAlgebra G |
          ‖q.1 - emb ((P.ρ g₀⁻¹).hom q.2.1)‖ < r' ∧ ‖q.2.2‖ < ‖adjointRep G g₀ X₀‖ + 1} :=
        (isOpen_lt (continuous_fst.sub (emb.continuous.comp ((P.ρ g₀⁻¹).hom.continuous.comp
          (continuous_fst.comp continuous_snd)))).norm continuous_const).inter
            (isOpen_lt (continuous_snd.comp continuous_snd).norm continuous_const)
      refine ⟨max C₂ C₁, mem_of_superset ((hJ _ hV).mem_nhds
        ⟨(_, (P.ρ g₀).hom x₀, adjointRep G g₀ X₀), ⟨?_, lt_add_one _⟩, rfl⟩) ?_⟩
      · rwa [act_inv_act]
      · rintro _ ⟨⟨z, x, X⟩, ⟨h3, h4⟩, rfl⟩
        obtain ⟨g, h5, h6⟩ := exists_normal (x := x) (z := z) hP hasDerivAt h3
        obtain ⟨y, rfl, hy⟩ := hC₁ _ z h5
        obtain ⟨a, ha, ha', -⟩ := exists_univBall_eq (emb ((P.ρ g).hom x)) hr y
        refine ⟨(g⁻¹, (P.ρ g).hom x, adjointRep G g X, y), ⟨fun Y => ?_, mem_univ _, mem_univ _,
          mem_closedBall_zero_iff.2 ((hC₂ (g, X) ⟨mem_univ _, mem_closedBall_zero_iff.2
            h4.le⟩).trans (le_max_left _ _)),
          mem_closedBall_zero_iff.2 (hy.trans (le_max_right _ _))⟩, ?_⟩
        · have h7 := h6 Y
          rw [ha', add_sub_cancel_left, inner_smul_right] at h7
          exact (mul_eq_zero.1 h7).resolve_left ha
        · refine Prod.ext rfl (congrArg Sum.inl (Prod.ext (act_inv_act P g x) ?_))
          exact congrArg OnePoint.some (adjointRep_inv_apply g X)
    · obtain ⟨R, hR⟩ := exists_forall_norm_lt_or hW
      obtain ⟨δ, hδ, h⟩ := exists_pos_mul_le continuous_deriv mem_of_deriv retract_of_mem
      refine ⟨max R (2 * R / δ), fun R' b hb hb' => hR _ _ _ ?_⟩
      obtain ⟨g, x, X, y⟩ := b
      by_contra hlt
      rw [not_or, not_lt, not_lt] at hlt
      have h1 := norm_add_sq_eq_norm_sq_add_norm_sq_real (hb.1 X)
      have h2 : ‖deriv x X‖ ≤ R :=
        (abs_le_of_sq_le_sq' (by nlinarith) (norm_nonneg _)).2.trans hlt.1
      have h3 : ‖y‖ ≤ R := (abs_le_of_sq_le_sq' (by nlinarith) (norm_nonneg _)).2.trans hlt.1
      refine hb' ⟨hb.1, mem_univ _, mem_univ _, mem_closedBall_zero_iff.2 (le_max_of_le_right ?_),
        mem_closedBall_zero_iff.2 (le_max_of_le_left h3)⟩
      rw [le_div_iff₀ hδ]
      linarith [h x X, hlt.2]
  obtain ⟨m, hm⟩ := exists_cubeSuspend_eq N ⟨M, hM⟩ fun s q h => hM0 _ <| by
    rintro ⟨a, ha⟩
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 ha
    rcases h with h | h
    · exact toCube_notMem_boundary _ ((show toCube _ = s from h1) ▸ h)
    · exact adjointThomMk_ne_pt _ _ ((show adjointThomMk G _ _ = q from h2).trans h)
  refine ⟨
    { emb := emb
      emb_smul := emb_smul
      deriv := deriv
      hasDerivAt := hasDerivAt
      retract := retract
      retract_of_mem := retract_of_mem
      retract_adjointRep := retract_adjointRep
      radius := r
      radius_pos := hr
      map := m
      map_tube x X y hy := (hm _ _).trans (hMΨ ⟨(x, X, y), hy⟩)
      map_outside x X z hz := (hm _ _).trans (hM0 _ ?_) }, rfl, rfl, rfl, rfl⟩
  rintro ⟨⟨⟨x', X', y⟩, hy⟩, h⟩
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
  obtain ⟨g, rfl, rfl⟩ := adjointThomMk_eq_iff.1 h2.symm
  exact hz g y hy (injective_toCube h1)

end ComplementaryLemmas
