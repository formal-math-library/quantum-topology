/-
Invariant maps that are homotopic to an embedding near a fixed point take all nearby values at
fixed points.
-/
import Canon.Lemmas.ComplementaryLemmas.Newman.FreePeriodic
import Canon.Lemmas.SingularHomology.ClassAlongCompact
import Canon.Lemmas.SingularHomology.RelativeHomotopy
import Mathlib.Dynamics.PeriodicPts.Lemmas

/-!
# Invariant maps take their values at fixed points

Let `f` be a map of an open piece `Y` of `ℝⁿ`, `n > 0`, with `f^p = id` for a prime `p`, that keeps
the local orientations modulo `p`, and let `Φ : Y → ℝⁿ` satisfy `Φ ∘ f = Φ`.  Suppose that `Φ` is
joined to an open embedding `g` by a homotopy which takes the value `g w` at the point `w` only, and
that the preimage under `Φ` of a closed ball about `g w` is compact.  Then every value in this ball
is taken at a fixed point of `f`.  Indeed, modulo `p` the degree of `Φ` over the ball is that of the
embedding, so it is not zero, and the points that `f` moves contribute zero.

## Main results

* `ComplementaryLemmas.Newman.exists_fixed_apply_eq`
-/

open AlgebraicTopology CategoryTheory Function Metric Set Topology

namespace ComplementaryLemmas.Newman

/-- A map of prime period has no shorter period at the points which it moves. -/
theorem iterate_ne_of_prime {X : Type*} {f : X → X} {p : ℕ} (hp : p.Prime) {x : X}
    (hper : f^[p] x = x) (hx : f x ≠ x) {i : ℕ} (hi : 0 < i) (hip : i < p) : f^[i] x ≠ x := by
  intro h
  have h1 : minimalPeriod f x ∣ Nat.gcd i p :=
    Nat.dvd_gcd (IsPeriodicPt.minimalPeriod_dvd h) (IsPeriodicPt.minimalPeriod_dvd hper)
  rw [Nat.coprime_comm.1 ((Nat.Prime.coprime_iff_not_dvd hp).2 (Nat.not_dvd_of_pos_of_lt hi hip)),
    Nat.dvd_one] at h1
  exact hx (minimalPeriod_eq_one_iff_isFixedPt.1 h1)

variable {p : ℕ} [Fact p.Prime] {d : ℕ} {Y : Type} [TopologicalSpace Y]

/-- **Invariant maps take their values at fixed points.** -/
theorem exists_fixed_apply_eq {g : C(Y, EuclideanSpace ℝ (Fin (d + 1)))} (hg : IsOpenEmbedding g)
    {f : C(Y, Y)} (hper : ∀ y, f^[p] y = y)
    {μ : ∀ y : Y, homologyAlong (ZMod p) ({y} : Set Y) (d + 1)}
    (hμ : IsLocallyConsistent (ZMod p) (d + 1) μ) (hμ0 : ∀ y, μ y ≠ 0)
    (hfμ : ∀ y (h : f ⁻¹' {f y} ⊆ {y}), push (ZMod p) f h (d + 1) (μ y) = μ (f y))
    {Φ : C(Y, EuclideanSpace ℝ (Fin (d + 1)))} (hΦ : ∀ y, Φ (f y) = Φ y) {w : Y}
    (hΦw : Φ w = g w)
    {H : C(Y × unitInterval, EuclideanSpace ℝ (Fin (d + 1)))} (hH0 : ∀ y, H (y, 0) = Φ y)
    (hH1 : ∀ y, H (y, 1) = g y) (hH : ∀ y, y ≠ w → ∀ t, H (y, t) ≠ g w) {ε : ℝ}
    (hK : IsCompact (Φ ⁻¹' closedBall (g w) ε)) {e : EuclideanSpace ℝ (Fin (d + 1))}
    (he : e ∈ closedBall (g w) ε) : ∃ y, f y = y ∧ Φ y = e := by
  by_contra! hcon
  have : T2Space Y := hg.isEmbedding.t2Space
  have : LocallyCompactSpace Y := hg.locallyCompactSpace
  have hε : 0 ≤ ε := dist_nonneg.trans (mem_closedBall.1 he)
  have hchart : ∀ y : Y, ∃ e : OpenPartialHomeomorph Y (EuclideanSpace ℝ (Fin (d + 1))),
      y ∈ e.source := fun y => by
    have : Nonempty Y := ⟨y⟩
    exact ⟨hg.toOpenPartialHomeomorph g, mem_univ y⟩
  have hdet : ∀ A : Set Y, IsCompact A → IsDetectedAlong (ZMod p) (d + 1) A := fun A hA =>
    isDetectedAlong_of_charts (ZMod p) hchart hA
  have hinj : Injective f := fun x y hxy => by
    have hp := (Fact.out : p.Prime).one_lt
    rw [← hper x, ← hper y, ← Nat.sub_add_cancel hp.le, iterate_succ_apply, iterate_succ_apply, hxy]
  have hsurj : Surjective f := fun y => ⟨f^[p - 1] y, by
    have hp := (Fact.out : p.Prime).one_lt
    rw [← iterate_succ_apply' f, Nat.succ_eq_add_one, Nat.sub_add_cancel hp.le, hper]⟩
  -- the class along the preimage of the ball
  set K : Set Y := Φ ⁻¹' closedBall (g w) ε with hKdef
  obtain ⟨α, hα⟩ := homologyAlong.exists_restrict_eq_of_isCompact hdet hK (fun y _ => μ y)
    fun y _ => by
      obtain ⟨U, hU, hyU, z, hz⟩ := hμ y
      obtain ⟨A, hA, hAc, hAU⟩ := exists_mem_nhds_isClosed_subset (hU.mem_nhds hyU)
      exact ⟨A, hA, hAc, (homologyAlong.restrict _ hAU (d + 1)).hom z, fun x hx _ => by
        rw [homologyAlong.restrict_restrict, hz x (hAU hx)]⟩
  have hfK : f ⁻¹' K ⊆ K := fun y hy => by
    rw [hKdef, mem_preimage, ← hΦ]
    exact hy
  have hfα : push (ZMod p) f hfK (d + 1) α = α := by
    refine sub_eq_zero.1 (hdet K hK _ fun y hy => ?_)
    obtain ⟨x, rfl⟩ := hsurj y
    have h1 : f ⁻¹' {f x} ⊆ ({x} : Set Y) := fun z hz => hinj hz
    rw [map_sub, restrict_push, ← push_restrict (ZMod p) (singleton_subset_iff.2 (hfK hy)) h1,
      hα x (hfK hy), hfμ, hα (f x) hy, sub_self]
  -- the degree over the value `g w` is that of the embedding
  have hgw : g w ∈ closedBall (g w) ε := mem_closedBall_self hε
  have hwK : w ∈ K := by
    rw [hKdef, mem_preimage, hΦw]
    exact hgw
  have hΦw' : Φ ⁻¹' {g w} ⊆ ({w} : Set Y) := fun y hy => by
    by_contra hyw
    exact hH y hyw 0 ((hH0 y).trans hy)
  have hgw' : ({w} : Set Y) = g ⁻¹' {g w} := by
    ext y
    exact ⟨fun h => congrArg g h, fun h => hg.injective h⟩
  have h1 : push (ZMod p) Φ hΦw' (d + 1) (μ w) = push (ZMod p) g hgw'.ge (d + 1) (μ w) :=
    congrArg (fun φ => φ.hom (μ w)) (relativeHomology.map_eq_of_homotopy (ZMod p) (f := Φ) (g := g)
      (B := {w}ᶜ) (B' := {g w}ᶜ) (fun _ hx hfx => hx (hΦw' hfx))
      (fun _ hx hfx => hx (hgw'.ge hfx)) H hH0 hH1 (fun y hy t => hH y hy t) (d + 1))
  have h2 : push (ZMod p) g hgw'.ge (d + 1) (μ w) ≠ 0 := fun h => hμ0 w
    ((bijective_push_of_isOpenEmbedding (ZMod p) hg isClosed_singleton
      (singleton_subset_iff.2 (mem_range_self w)) hgw' (d + 1)).1 (h.trans (map_zero _).symm))
  -- the degree over the value `e` vanishes
  have h3 : push (ZMod p) Φ (preimage_mono (singleton_subset_iff.2 he)) (d + 1) α = 0 := by
    have hK₁K : Φ ⁻¹' {e} ⊆ K := preimage_mono (singleton_subset_iff.2 he)
    have hK₁ : IsCompact (Φ ⁻¹' {e}) :=
      hK.of_isClosed_subset (isClosed_singleton.preimage Φ.continuous) hK₁K
    -- the points that `f` moves
    let T : Set Y := {y | f y ≠ y}
    have hT : IsOpen T := (isClosed_eq f.continuous continuous_id).isOpen_compl
    have hK₁T : Φ ⁻¹' {e} ⊆ T := fun y hy h => hcon y h hy
    let τ : C(T, Y) := ⟨Subtype.val, continuous_subtype_val⟩
    have hτ : IsOpenEmbedding τ := hT.isOpenEmbedding_subtypeVal
    have hfT : MapsTo f T T := fun y hy h => hy (hinj h)
    let fT : C(T, T) := ⟨hfT.restrict f T T, f.continuous.restrict hfT⟩
    have hiter : ∀ i (t : T), ((fT^[i] t : T) : Y) = f^[i] t := fun i t => by
      induction i with
      | zero => rfl
      | succ i ih => rw [iterate_succ_apply', iterate_succ_apply', ← ih]; rfl
    have hb := bijective_push_of_isOpenEmbedding (ZMod p) hτ hK₁.isClosed
      (hK₁T.trans_eq Subtype.range_val.symm) rfl (d + 1)
    obtain ⟨β, hβ⟩ := hb.2 ((homologyAlong.restrict (ZMod p) hK₁K (d + 1)).hom α)
    have hfK₁ : f ⁻¹' (Φ ⁻¹' {e}) ⊆ Φ ⁻¹' {e} := fun y hy => (hΦ y).symm.trans hy
    have hfT₁ : fT ⁻¹' (τ ⁻¹' (Φ ⁻¹' {e})) ⊆ τ ⁻¹' (Φ ⁻¹' {e}) := fun t ht => hfK₁ ht
    have hfβ : push (ZMod p) fT hfT₁ (d + 1) β = β := by
      refine hb.1 ?_
      rw [push_push (ZMod p) (f := fT) (g := τ) (k := f.comp τ) rfl,
        ← push_push (ZMod p) (f := τ) (g := f) rfl (Subset.refl _) hfK₁, hβ, push_restrict,
        ← restrict_push (ZMod p) hfK hK₁K, hfα]
    have h5 := push_eq_zero_of_free (hg.comp hτ) (f := fT) (K := τ ⁻¹' (Φ ⁻¹' {e}))
      (Φ := Φ.comp τ) (B := {e}) (fun t => Subtype.ext ((hiter p t).trans (hper t)))
      (fun t i hi hip h => iterate_ne_of_prime Fact.out (hper t) t.2 hi hip
        ((hiter i t).symm.trans (congrArg Subtype.val h)))
      ((hτ.isInducing.isCompact_preimage_iff (hK₁T.trans_eq Subtype.range_val.symm)).2 hK₁)
      _ hfβ (fun t => hΦ t) (Subset.refl _)
    rw [← push_restrict (ZMod p) hK₁K (Subset.refl _), ← hβ, push_push (ZMod p) rfl]
    exact h5
  -- the two degrees agree
  have h4 : push (ZMod p) Φ (Subset.refl K) (d + 1) α = 0 := by
    have := homologyAlong.isIso_restrict_closedBall_singleton (ZMod p) (g w) he (d + 1)
    refine (ConcreteCategory.bijective_of_isIso (homologyAlong.restrict (ZMod p)
      (singleton_subset_iff.2 he) (d + 1))).1 (Eq.trans ?_ (map_zero _).symm)
    exact (restrict_push (ZMod p) (Subset.refl K) (singleton_subset_iff.2 he) (d + 1) α).trans h3
  refine h2 ?_
  rw [← h1, ← hα w hwK, push_restrict, ← restrict_push (ZMod p) (Subset.refl K)
    (singleton_subset_iff.2 hgw), h4, map_zero]

end ComplementaryLemmas.Newman
