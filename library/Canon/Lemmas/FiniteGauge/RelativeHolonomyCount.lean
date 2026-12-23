/-
The flat bundles on a connected space with a given restriction to a connected subspace are
counted by the extensions of the holonomy.
-/
import Canon.Lemmas.FiniteGauge.GaugeAction
import Canon.Lemmas.FiniteGauge.HolonomyCount

/-!
# Flat bundles with a given restriction and extensions of the holonomy

Let `ι : Y → X` be an injective continuous map of path-connected spaces and `τ'` a path
transport on `Y`.  The path transports on `X` which restrict to `τ'`, up to the gauge
transformations that are `1` on the image of `Y`, have no automorphisms, and their classes
correspond to the homomorphisms from the fundamental group of `X` at a point `ι y₀` which
extend the holonomy of `τ'` at `y₀`.  So the integral of the constant `1` over the flat bundles
on `X` with the restriction `τ'` is the number of these homomorphisms: for a connected manifold
with a non-empty connected boundary this is the count of Freed and Quinn for the untwisted
theory.

## Main results

* `FiniteGauge.eq_one_of_gauge_eq_self`: a gauge transformation of a path-connected space
  which fixes a path transport and is `1` at one point is `1`.
* `FiniteGauge.bundleIntegral_one_eq_card_extensions`: the count.
-/

open AlgebraicTopology

noncomputable section

namespace FiniteGauge

variable {G : Type*} [Group G] {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- A gauge transformation of a path-connected space which leaves a path transport unchanged
and is `1` at one point is `1` everywhere: a flat bundle on a connected space has no
automorphism, other than the identity, which is the identity over a point. -/
theorem eq_one_of_gauge_eq_self [PathConnectedSpace X] (ρ : PathTransport X G) (k : X → G)
    (x₀ : X) (h₀ : k x₀ = 1) (h : ρ.gauge k = ρ) (x : X) : k x = 1 := by
  have e := congrArg (fun σ : PathTransport X G => σ.toFun (PathConnectedSpace.somePath x₀ x)) h
  simp only [PathTransport.gauge_toFun, h₀, inv_one, one_mul] at e
  exact mul_left_cancel (a := ρ.toFun (PathConnectedSpace.somePath x₀ x)) (by rw [e, mul_one])

/-- The path transports on a path-connected space with a given restriction to a non-empty
subspace have no automorphisms that are `1` on the subspace, other than the identity. -/
theorem card_stabilizer_eq_one [PathConnectedSpace X] (ρ : PathTransport X G) {B : Set X}
    (hB : B.Nonempty) :
    Nat.card {k : X → G // (∀ x ∈ B, k x = 1) ∧ ρ.gauge k = ρ} = 1 := by
  obtain ⟨x₀, hx₀⟩ := hB
  have hu : Subsingleton {k : X → G // (∀ x ∈ B, k x = 1) ∧ ρ.gauge k = ρ} :=
    ⟨fun a b => Subtype.ext (funext fun x => by
      rw [eq_one_of_gauge_eq_self ρ a.1 x₀ (a.2.1 x₀ hx₀) a.2.2 x,
        eq_one_of_gauge_eq_self ρ b.1 x₀ (b.2.1 x₀ hx₀) b.2.2 x])⟩
  have hn : Nonempty {k : X → G // (∀ x ∈ B, k x = 1) ∧ ρ.gauge k = ρ} :=
    ⟨⟨fun _ => 1, fun _ _ => rfl, ρ.gauge_one⟩⟩
  exact Nat.card_unique

/-- **The flat bundles with a given restriction are counted by the extensions of the
holonomy.**  Let `ι : Y → X` be an injective continuous map of path-connected spaces, `y₀` a
point of `Y` and `τ'` a path transport on `Y`.  The integral of the constant `1` over the flat
bundles on `X` which restrict to `τ'`, with the gauge fixed on the image of `Y`, is the number
of the homomorphisms `γ` from the fundamental group of `X` at `ι y₀` to `G` which extend the
holonomy of `τ'`: `γ` sends the class of the image of a loop `p` of `Y` at `y₀` to the inverse
of the transport of `p`. -/
theorem bundleIntegral_one_eq_card_extensions [PathConnectedSpace X] [PathConnectedSpace Y]
    (ι : C(Y, X)) (hι : Function.Injective ι) (y₀ : Y) (τ' : PathTransport Y G) :
    bundleIntegral (Set.range ι) {ρ : PathTransport X G | ρ.comap ι = τ'} (fun _ => (1 : ℂ)) =
      (Nat.card {γ : FundamentalGroup X (ι y₀) →* G // ∀ p : Path y₀ y₀,
        γ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (p.map ι.continuous))) =
          (τ'.toFun p)⁻¹} : ℂ) := by
  classical
  set B : Set X := Set.range ι with hB
  set C : Set (PathTransport X G) := {ρ | ρ.comap ι = τ'} with hC
  have hBne : B.Nonempty := ⟨ι y₀, y₀, rfl⟩
  -- every class has mass one
  have h1 : bundleIntegral B C (fun _ => (1 : ℂ)) = ∑ᶠ _ : Quotient (gaugeSetoid B C), (1 : ℂ) := by
    unfold bundleIntegral
    refine finsum_congr fun c => ?_
    rw [card_stabilizer_eq_one c.out.1 hBne, Nat.cast_one, div_one]
  rw [h1, finsum_one_eq_natCard]
  -- the holonomy of a class
  let N := {γ : FundamentalGroup X (ι y₀) →* G // ∀ p : Path y₀ y₀,
    γ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (p.map ι.continuous))) =
      (τ'.toFun p)⁻¹}
  have hmem : ∀ ρ : C, ∀ p : Path y₀ y₀,
      ρ.1.holonomyHom (ι y₀)
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (p.map ι.continuous))) =
          (τ'.toFun p)⁻¹ := by
    intro ρ p
    rw [PathTransport.holonomyHom_mk]
    have e : ρ.1.comap ι = τ' := ρ.2
    rw [← e]
    rfl
  let hol : C → N := fun ρ => ⟨ρ.1.holonomyHom (ι y₀), hmem ρ⟩
  have hwd : ∀ ρ ρ' : C, (gaugeSetoid B C).r ρ ρ' → hol ρ = hol ρ' := by
    rintro ρ ρ' ⟨k, hk, e⟩
    refine Subtype.ext (MonoidHom.ext fun c => ?_)
    change ρ.1.holonomyHom (ι y₀) c = ρ'.1.holonomyHom (ι y₀) c
    rw [e, PathTransport.holonomyHom_gauge, hk (ι y₀) ⟨y₀, rfl⟩, inv_one, one_mul, mul_one]
  let Φ : Quotient (gaugeSetoid B C) → N := Quotient.lift hol hwd
  have hinj : Function.Injective Φ := by
    intro a b
    induction a using Quotient.inductionOn with
    | _ ρ =>
    induction b using Quotient.inductionOn with
    | _ ρ' =>
    intro hab
    have hh : ρ.1.holonomyHom (ι y₀) = ρ'.1.holonomyHom (ι y₀) := congrArg Subtype.val hab
    obtain ⟨k, hk₀, e⟩ := PathTransport.exists_eq_gauge_of_forall_loop ρ.1 ρ'.1 (ι y₀) fun p => by
      have h' := DFunLike.congr_fun hh (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p))
      rw [PathTransport.holonomyHom_mk, PathTransport.holonomyHom_mk] at h'
      exact (inv_injective h').symm
    refine Quotient.sound ⟨k, ?_, e⟩
    rintro _ ⟨y, rfl⟩
    -- the two path transports agree on the image of a path of `Y`
    let q : Path y₀ y := PathConnectedSpace.somePath y₀ y
    have e1 : ρ.1.toFun (q.map ι.continuous) = τ'.toFun q := by
      have e : ρ.1.comap ι = τ' := ρ.2
      rw [← e]
      rfl
    have e2 : ρ'.1.toFun (q.map ι.continuous) = τ'.toFun q := by
      have e : ρ'.1.comap ι = τ' := ρ'.2
      rw [← e]
      rfl
    have e3 := congrArg (fun σ : PathTransport X G => σ.toFun (q.map ι.continuous)) e
    simp only [PathTransport.gauge_toFun, hk₀, inv_one, one_mul] at e3
    rw [e2, e1] at e3
    exact mul_left_cancel (a := τ'.toFun q) (by rw [← e3, mul_one])
  have hsurj : Function.Surjective Φ := by
    rintro ⟨γ, hγ⟩
    obtain ⟨ρ₀, hρ₀⟩ := PathTransport.exists_holonomyHom_eq (ι y₀) γ
    -- the restriction of `ρ₀` has the holonomy of `τ'`
    obtain ⟨k₀, hk₀, e₀⟩ := PathTransport.exists_eq_gauge_of_forall_loop (ρ₀.comap ι) τ' y₀
      fun p => by
        have h' := hγ p
        rw [← hρ₀, PathTransport.holonomyHom_mk] at h'
        exact (inv_injective h').symm
    -- extend the gauge transformation by `1`
    let k : X → G := fun x => if h : x ∈ Set.range ι then k₀ h.choose else 1
    have hk : ∀ y, k (ι y) = k₀ y := by
      intro y
      have hy : ι y ∈ Set.range ι := ⟨y, rfl⟩
      change (if h : ι y ∈ Set.range ι then k₀ h.choose else 1) = k₀ y
      rw [dif_pos hy, hι hy.choose_spec]
    have hmemC : ρ₀.gauge k ∈ C := by
      change (ρ₀.gauge k).comap ι = τ'
      rw [PathTransport.comap_gauge, e₀]
      congr 1
      exact funext hk
    refine ⟨Quotient.mk _ ⟨ρ₀.gauge k, hmemC⟩, Subtype.ext (MonoidHom.ext fun c => ?_)⟩
    change (ρ₀.gauge k).holonomyHom (ι y₀) c = γ c
    rw [PathTransport.holonomyHom_gauge, hk, hk₀, inv_one, one_mul, mul_one, hρ₀]
  exact congrArg Nat.cast (Nat.card_congr (Equiv.ofBijective Φ ⟨hinj, hsurj⟩))

end FiniteGauge
