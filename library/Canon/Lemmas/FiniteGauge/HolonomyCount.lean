/-
The holonomy homomorphism of a path transport, and the integral over all flat bundles as a sum
over the homomorphisms of the fundamental group.
-/
import Canon.Lemmas.Covering.OrbitCount
import Canon.Lemmas.FiniteGauge.BundleIntegral

/-!
# Flat bundles and homomorphisms of the fundamental group

On a path-connected space the gauge classes of the path transports with values in a group `G`
are the conjugacy classes of the homomorphisms from the fundamental group to `G`, and the gauge
transformations which fix a path transport are the centraliser of its holonomy.  For a finite
group this turns the integral over the flat bundles, with the mass `1 / #Aut`, into a sum over
the homomorphisms divided by the order of the group.

## Main results

* `PathTransport.holonomyHom τ x`: the holonomy of a path transport at `x`, the homomorphism
  which sends the class of a loop to the inverse of its transport;
  `PathTransport.holonomyHom_gauge`: a gauge transformation conjugates it;
  `PathTransport.exists_holonomyHom_eq`: every homomorphism is a holonomy.
* `FiniteGauge.card_stabilizer_eq_card_centralizer`: the gauge transformations which fix a path
  transport correspond to the centraliser of its holonomy.
* `FiniteGauge.bundleIntegral_univ_eq_finsum_holonomy`: the integral over all flat bundles of a
  gauge invariant function is `|G|⁻¹` times its sum over the homomorphisms.
-/

open AlgebraicTopology

noncomputable section

namespace PathTransport

universe u

variable {X : Type*} [TopologicalSpace X] {G : Type*} [Group G]

/-- The holonomy of a path transport at a point `x`: the homomorphism from the fundamental
group at `x` which sends the class of a loop to the inverse of its transport. -/
def holonomyHom (τ : PathTransport X G) (x : X) : FundamentalGroup X x →* G where
  toFun c := Quotient.liftOn c (fun p : Path x x => (τ.toFun p)⁻¹)
    fun p q h => by rw [τ.map_homotopic h]
  map_one' := by
    change (τ.toFun (Path.refl x))⁻¹ = 1
    rw [τ.map_refl, inv_one]
  map_mul' a b := by
    induction a using Quotient.inductionOn with
    | _ p =>
      induction b using Quotient.inductionOn with
      | _ q =>
        change (τ.toFun (q.trans p))⁻¹ = (τ.toFun p)⁻¹ * (τ.toFun q)⁻¹
        rw [τ.map_trans, mul_inv_rev]

/-- The holonomy of a path transport on the class of a loop. -/
theorem holonomyHom_mk (τ : PathTransport X G) {x : X} (p : Path x x) :
    τ.holonomyHom x (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p)) =
      (τ.toFun p)⁻¹ :=
  rfl

/-- A homomorphism is the holonomy of a path transport exactly when it sends the class of
every loop to the inverse of the transport of the loop. -/
theorem eq_holonomyHom_iff (τ : PathTransport X G) {x : X} (γ : FundamentalGroup X x →* G) :
    γ = τ.holonomyHom x ↔ ∀ p : Path x x,
      γ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p)) = (τ.toFun p)⁻¹ := by
  constructor
  · rintro rfl p
    rfl
  · intro h
    refine MonoidHom.ext fun c => ?_
    induction c using Quotient.inductionOn with
    | _ p => exact h p

/-- The holonomy of a gauge transform is the conjugate of the holonomy by the value of the
gauge transformation at the base point. -/
theorem holonomyHom_gauge (τ : PathTransport X G) (k : X → G) (x : X)
    (c : FundamentalGroup X x) :
    (τ.gauge k).holonomyHom x c = (k x)⁻¹ * τ.holonomyHom x c * k x := by
  induction c using Quotient.inductionOn with
  | _ p =>
    change ((τ.gauge k).toFun p)⁻¹ = (k x)⁻¹ * (τ.toFun p)⁻¹ * k x
    rw [gauge_toFun]
    group

/-- **Every homomorphism is a holonomy.**  On a path-connected space every homomorphism from
the fundamental group at `x` to `G` is the holonomy of a path transport. -/
theorem exists_holonomyHom_eq {X : Type u} [TopologicalSpace X] [PathConnectedSpace X] (x : X)
    (γ : FundamentalGroup X x →* G) : ∃ τ : PathTransport X G, τ.holonomyHom x = γ := by
  let β : FundamentalGroup X x →* Gᵐᵒᵖ := (MulEquiv.inv' G).toMonoidHom.comp γ
  let s : Path.Homotopic.Quotient x x :=
    Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath x x)
  let c : G := loopValue β s
  refine ⟨(ofMonoidHom β).gauge fun _ => c, ((eq_holonomyHom_iff _ γ).2 fun p => ?_).symm⟩
  rw [gauge_toFun]
  change _ = (c⁻¹ * loopValue β (s.trans ((Path.Homotopic.Quotient.mk p).trans s.symm)) * c)⁻¹
  rw [loopValue_trans, loopValue_trans, loopValue_symm]
  have hp : loopValue β (Path.Homotopic.Quotient.mk p) =
      (γ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p)))⁻¹ := rfl
  have hc : loopValue β s = c := rfl
  rw [hp, hc]
  group

end PathTransport

namespace FiniteGauge

variable {G : Type*} [Group G] {X : Type} [TopologicalSpace X]

/-- On a path-connected space, the gauge transformations that leave a path transport unchanged
correspond to the elements of the group that commute with its holonomy at a point `x`, by
evaluation at `x`: the automorphisms of a flat bundle are the centraliser of its holonomy. -/
theorem card_stabilizer_eq_card_centralizer {X : Type*} [TopologicalSpace X]
    [PathConnectedSpace X] (ρ : PathTransport X G)
    (x : X) :
    Nat.card {k : X → G // (∀ y ∈ (∅ : Set X), k y = 1) ∧ ρ.gauge k = ρ} =
      Nat.card (Subgroup.centralizer (Set.range (ρ.holonomyHom x))) := by
  let q : ∀ y : X, Path x y := fun y => PathConnectedSpace.somePath x y
  have hcomm : ∀ g ∈ Subgroup.centralizer (Set.range (ρ.holonomyHom x)), ∀ ℓ : Path x x,
      g⁻¹ * ρ.toFun ℓ * g = ρ.toFun ℓ := by
    intro g hg ℓ
    have h := Subgroup.mem_centralizer_iff.1 hg _
      ⟨FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk ℓ), rfl⟩
    rw [PathTransport.holonomyHom_mk] at h
    have h' : ρ.toFun ℓ * g = g * ρ.toFun ℓ := by
      have e : ρ.toFun ℓ * g = ρ.toFun ℓ * ((ρ.toFun ℓ)⁻¹ * g) * ρ.toFun ℓ := by
        rw [h]
        group
      rw [e]
      group
    rw [mul_assoc, h']
    group
  refine Nat.card_congr
    { toFun := fun k => ⟨k.1 x, ?_⟩
      invFun := fun g => ⟨fun y => (ρ.toFun (q y))⁻¹ * g.1 * ρ.toFun (q y),
        fun y hy => absurd hy (Set.notMem_empty _), ?_⟩
      left_inv := fun k => ?_
      right_inv := fun g => ?_ }
  · rw [Subgroup.mem_centralizer_iff]
    rintro _ ⟨c, rfl⟩
    induction c using Quotient.inductionOn with
    | _ p =>
      change (ρ.toFun p)⁻¹ * k.1 x = k.1 x * (ρ.toFun p)⁻¹
      have h := congrArg (fun τ : PathTransport X G => τ.toFun p) k.2.2
      simp only [PathTransport.gauge_toFun] at h
      have h' : k.1 x * ρ.toFun p = ρ.toFun p * k.1 x := by
        have e : ρ.toFun p * k.1 x = k.1 x * ((k.1 x)⁻¹ * ρ.toFun p * k.1 x) := by group
        rw [e, h]
      have e : (ρ.toFun p)⁻¹ * k.1 x = (ρ.toFun p)⁻¹ * (k.1 x * ρ.toFun p) * (ρ.toFun p)⁻¹ := by
        group
      rw [e, h']
      group
  · refine PathTransport.ext' fun {a b} p => ?_
    rw [PathTransport.gauge_toFun]
    have hℓ := hcomm g.1 g.2 (((q a).trans p).trans (q b).symm)
    rw [ρ.map_trans, ρ.map_trans, PathTransport.toFun_symm] at hℓ
    have e : ((ρ.toFun (q a))⁻¹ * g.1 * ρ.toFun (q a))⁻¹ * ρ.toFun p *
        ((ρ.toFun (q b))⁻¹ * g.1 * ρ.toFun (q b)) =
        (ρ.toFun (q a))⁻¹ * (g.1⁻¹ * (ρ.toFun (q a) * ρ.toFun p * (ρ.toFun (q b))⁻¹) * g.1) *
          ρ.toFun (q b) := by group
    rw [e, hℓ]
    group
  · refine Subtype.ext (funext fun y => ?_)
    have h := congrArg (fun τ : PathTransport X G => τ.toFun (q y)) k.2.2
    simp only [PathTransport.gauge_toFun] at h
    change (ρ.toFun (q y))⁻¹ * k.1 x * ρ.toFun (q y) = k.1 y
    have e : k.1 y = (ρ.toFun (q y))⁻¹ * k.1 x * ((k.1 x)⁻¹ * ρ.toFun (q y) * k.1 y) := by group
    rw [e, h]
  · refine Subtype.ext ?_
    change (ρ.toFun (q x))⁻¹ * g.1 * ρ.toFun (q x) = g.1
    have hℓ := hcomm g.1 g.2 (q x)
    have e : (ρ.toFun (q x))⁻¹ * g.1 * ρ.toFun (q x) =
        (ρ.toFun (q x))⁻¹ * g.1 * (g.1⁻¹ * ρ.toFun (q x) * g.1) := by rw [hℓ]
    rw [e]
    group

/-- Two path transports on a path-connected space with the same holonomy at a point differ by
a gauge transformation. -/
theorem exists_eq_gauge_of_holonomyHom_eq {X : Type*} [TopologicalSpace X]
    [PathConnectedSpace X] (ρ ρ' : PathTransport X G)
    (x : X) (h : ρ'.holonomyHom x = ρ.holonomyHom x) : ∃ k : X → G, ρ' = ρ.gauge k := by
  obtain ⟨k, -, e⟩ := PathTransport.exists_eq_gauge_of_forall_loop ρ ρ' x fun p => by
    have h' := DFunLike.congr_fun h (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p))
    rw [PathTransport.holonomyHom_mk, PathTransport.holonomyHom_mk] at h'
    exact inv_injective h'
  exact ⟨k, e⟩

/-- **The integral over all flat bundles is a sum over the homomorphisms.**  On a
path-connected space, for a finite group `G`, the integral over the flat `G`-bundles of a gauge
invariant function `F`, each bundle with the mass `1 / #Aut`, is `1 / |G|` times the sum of
`F` over the homomorphisms `γ` from the fundamental group to `G`, the value at `γ` being taken
on a path transport `τ γ` with holonomy `γ`. -/
theorem bundleIntegral_univ_eq_finsum_holonomy [PathConnectedSpace X] [Finite G] (x : X)
    [Finite (FundamentalGroup X x →* G)] (F : PathTransport X G → ℂ)
    (hF : ∀ (ρ : PathTransport X G) (k : X → G), F (ρ.gauge k) = F ρ)
    (τ : (FundamentalGroup X x →* G) → PathTransport X G)
    (hτ : ∀ γ, (τ γ).holonomyHom x = γ) :
    bundleIntegral (∅ : Set X) Set.univ F =
      (Nat.card G : ℂ)⁻¹ * ∑ᶠ γ : FundamentalGroup X x →* G, F (τ γ) := by
  let _ := MonoidHom.conjMulAction (FundamentalGroup X x) G
  let f : (FundamentalGroup X x →* G) →
      Quotient (gaugeSetoid (G := G) (∅ : Set X) Set.univ) :=
    fun γ => Quotient.mk _ ⟨τ γ, Set.mem_univ _⟩
  have hout : ∀ γ, ∃ k : X → G, τ γ = (f γ).out.1.gauge k := by
    intro γ
    obtain ⟨k, -, e⟩ : (gaugeSetoid (G := G) (∅ : Set X) Set.univ).r (f γ).out
        ⟨τ γ, Set.mem_univ _⟩ := Quotient.exact (Quotient.out_eq (f γ))
    exact ⟨k, e⟩
  have hf : Function.Surjective f := by
    intro c
    induction c using Quotient.inductionOn with
    | _ ρ =>
      obtain ⟨k, e⟩ := exists_eq_gauge_of_holonomyHom_eq (τ (ρ.1.holonomyHom x)) ρ.1 x
        (hτ _).symm
      exact ⟨ρ.1.holonomyHom x, Quotient.sound
        ⟨k, fun y hy => absurd hy (Set.notMem_empty _), e⟩⟩
  have hfiber : ∀ γ γ' : FundamentalGroup X x →* G,
      f γ = f γ' ↔ γ ∈ MulAction.orbit G γ' := by
    intro γ γ'
    constructor
    · intro h
      obtain ⟨k, -, e⟩ : (gaugeSetoid (G := G) (∅ : Set X) Set.univ).r ⟨τ γ, Set.mem_univ _⟩
          ⟨τ γ', Set.mem_univ _⟩ := Quotient.exact h
      refine ⟨k x, MonoidHom.ext fun c => ?_⟩
      have h1 := PathTransport.holonomyHom_gauge (τ γ) k x c
      rw [← e, hτ, hτ] at h1
      change k x * γ' c * (k x)⁻¹ = γ c
      rw [h1]
      group
    · rintro ⟨g, rfl⟩
      obtain ⟨k, e⟩ := exists_eq_gauge_of_holonomyHom_eq ((τ (g • γ')).gauge fun _ => g)
        (τ γ') x (MonoidHom.ext fun c => by
          rw [PathTransport.holonomyHom_gauge, hτ, hτ]
          change γ' c = g⁻¹ * (g * γ' c * g⁻¹) * g
          group)
      rw [PathTransport.gauge_gauge] at e
      exact Quotient.sound ⟨_, fun y hy => absurd hy (Set.notMem_empty _), e⟩
  have hn : ∀ γ : FundamentalGroup X x →* G,
      Nat.card {k : X → G // (∀ y ∈ (∅ : Set X), k y = 1) ∧
        (f γ).out.1.gauge k = (f γ).out.1} = Nat.card (MulAction.stabilizer G γ) := by
    intro γ
    obtain ⟨k, e⟩ := hout γ
    rw [card_stabilizer_eq_card_centralizer _ x, ← MonoidHom.stabilizer_conjMulAction]
    have h1 : (f γ).out.1.holonomyHom x = k x • γ := MonoidHom.ext fun c => by
      have h2 := PathTransport.holonomyHom_gauge (f γ).out.1 k x c
      rw [← e, hτ] at h2
      change _ = k x * γ c * (k x)⁻¹
      rw [h2]
      group
    exact (Nat.card_congr (MulAction.stabilizerEquivStabilizer h1).toEquiv).symm
  have key := MulAction.finsum_div_eq_finsum_comp_div_card G (FundamentalGroup X x →* G) ℂ f hf
    hfiber (fun q => Nat.card {k : X → G // (∀ y ∈ (∅ : Set X), k y = 1) ∧
      q.out.1.gauge k = q.out.1}) hn (fun q => F q.out.1)
  unfold bundleIntegral
  rw [key, div_eq_inv_mul]
  congr 1
  refine finsum_congr fun γ => ?_
  obtain ⟨k, e⟩ := hout γ
  rw [e, hF]

end FiniteGauge
