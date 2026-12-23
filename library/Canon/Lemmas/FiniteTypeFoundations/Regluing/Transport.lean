import Canon.Lemmas.Covering.GaugeClassesFinite
import Canon.Lemmas.Covering.TransportGluing
import Canon.Topology.PathTransport
import Mathlib.GroupTheory.Abelianization.Defs

/-!
# Abelian path transports with the same loops

A path transport with values in a commutative group is, up to gauge, a homomorphism on the first
homology.  Two transports are compared on loops only; on a union of two open sets with path
connected intersection such transports glue, and are determined by the two pieces.

## Main definitions

* `SameLoops τ τ'`: the two transports agree on every loop.

## Main results

* `exists_glue`: transports on two open sets with the same loops in the intersection glue;
* `sameLoops_of_cover`: the loops of the two open sets determine all loops;
* `sameLoops_comap_of_homotopic`: homotopic maps pull back to the same loops.
-/

open Set Topology

noncomputable section

namespace FiniteTypeFoundations.Regluing

universe u v

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] {G : Type v} [CommGroup G]

/-- Two transports agree on all loops. -/
def SameLoops (τ τ' : PathTransport X G) : Prop :=
  ∀ (x : X) (p : Path x x), τ.toFun p = τ'.toFun p

/-- The restriction of a transport to a subspace. -/
def restrict (τ : PathTransport X G) (U : Set X) : PathTransport U G :=
  τ.comap ⟨Subtype.val, continuous_subtype_val⟩

namespace SameLoops

variable {τ τ' τ'' : PathTransport X G}

/-- Agreement on loops is reflexive. -/
theorem refl (τ : PathTransport X G) : SameLoops τ τ := fun _ _ => rfl

/-- Agreement on loops is symmetric. -/
theorem symm (h : SameLoops τ τ') : SameLoops τ' τ := fun x p => (h x p).symm

/-- Agreement on loops is transitive. -/
theorem trans (h : SameLoops τ τ') (h' : SameLoops τ' τ'') : SameLoops τ τ'' :=
  fun x p => (h x p).trans (h' x p)

/-- Agreement on loops survives pulling back. -/
theorem comap (h : SameLoops τ τ') (f : C(Y, X)) : SameLoops (τ.comap f) (τ'.comap f) :=
  fun _ p => h _ (p.map f.continuous)

/-- Agreement on loops survives restriction. -/
theorem restrict (h : SameLoops τ τ') (U : Set X) :
    SameLoops (Regluing.restrict τ U) (Regluing.restrict τ' U) :=
  h.comap _

/-- A gauge transform has the same loops. -/
theorem gauge (τ : PathTransport X G) (k : X → G) : SameLoops τ (τ.gauge k) := fun x p => by
  rw [PathTransport.gauge_toFun, mul_comm (k x)⁻¹, inv_mul_cancel_right]

/-- Transports with the same loops differ by a gauge transformation. -/
theorem exists_gauge (h : SameLoops τ τ') : ∃ k : X → G, τ' = τ.gauge k := by
  let S := pathSetoid X
  let c : X → X := fun x => (Quotient.mk S x).out
  have hc : ∀ x, Joined (c x) x := fun x => Quotient.exact (Quotient.out_eq (Quotient.mk S x))
  let r : ∀ x, Path (c x) x := fun x => (hc x).somePath
  refine ⟨fun x => (τ.toFun (r x))⁻¹ * τ'.toFun (r x), PathTransport.ext' fun {x y} γ => ?_⟩
  have e : c x = c y := congrArg Quotient.out (Quotient.sound (show Joined x y from ⟨γ⟩))
  have key := h (c x) (((r x).trans γ).trans ((r y).cast e rfl).symm)
  have ec : ∀ σ : PathTransport X G, σ.toFun ((r y).cast e rfl) = σ.toFun (r y) := fun σ =>
    σ.toFun_congr _ _ fun _ => rfl
  simp only [PathTransport.map_trans, PathTransport.toFun_symm, ec] at key
  rw [PathTransport.gauge_toFun]
  have key' : τ'.toFun γ =
      (τ'.toFun (r x))⁻¹ * (τ.toFun (r x) * τ.toFun γ * (τ.toFun (r y))⁻¹) * τ'.toFun (r y) := by
    rw [key, mul_assoc (τ'.toFun (r x)), inv_mul_cancel_left, inv_mul_cancel_right]
  rw [key']
  simp only [mul_assoc, mul_left_comm, mul_comm, mul_inv_rev, inv_inv]

/-- Agreement on the loops at one point of a path connected space is agreement on all loops. -/
theorem of_base [PathConnectedSpace X] {x₀ : X}
    (h : ∀ p : Path x₀ x₀, τ.toFun p = τ'.toFun p) : SameLoops τ τ' := fun x p => by
  let r := PathConnectedSpace.somePath x₀ x
  have := h ((r.trans p).trans r.symm)
  simp only [PathTransport.map_trans, PathTransport.toFun_symm] at this
  rw [mul_comm (τ.toFun r), mul_inv_cancel_right, mul_comm (τ'.toFun r), mul_inv_cancel_right]
    at this
  exact this

end SameLoops

/-- Homotopic maps pull a transport back to transports with the same loops. -/
theorem sameLoops_comap_of_homotopic (τ : PathTransport X G) {f g : C(Y, X)}
    (h : f.Homotopic g) : SameLoops (τ.comap f) (τ.comap g) := by
  obtain ⟨F⟩ := h
  rw [PathTransport.comap_eq_gauge_of_homotopy τ F]
  exact SameLoops.gauge _ _

variable {U V : Set X}

/-- **Gluing.**  Transports on two open sets with path connected intersection and the same loops
there are, up to gauge, the restrictions of a transport on the union. -/
theorem exists_glue (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = univ)
    (σ : PathTransport U G) (σ' : PathTransport V G)
    (h : SameLoops (σ.comap ⟨inclusion inter_subset_left, continuous_inclusion _⟩)
      (σ'.comap ⟨inclusion inter_subset_right, continuous_inclusion _⟩ :
        PathTransport ↥(U ∩ V) G)) :
    ∃ τ : PathTransport X G, SameLoops (restrict τ U) σ ∧ SameLoops (restrict τ V) σ' := by
  classical
  obtain ⟨k, hk⟩ := h.exists_gauge
  let K : V → G := fun x => if hx : (x : X) ∈ U then (k ⟨x, hx, x.2⟩)⁻¹ else 1
  obtain ⟨τ, ⟨h1, h2⟩, -⟩ :=
    PathTransport.existsUnique_of_isOpen_union hU hV hUV σ (σ'.gauge K) fun {a b} p hp hp' => by
      have hm : ∀ t, p t ∈ U ∩ V := fun t => ⟨hp t, hp' t⟩
      let q := p.subtypeMk hm
      have e := congrArg (fun ρ : PathTransport ↥(U ∩ V) G => ρ.toFun q) hk
      simp only [PathTransport.gauge_toFun] at e
      have e1 : σ.toFun (p.subtypeMk hp) =
          (σ.comap ⟨inclusion inter_subset_left, continuous_inclusion _⟩ :
            PathTransport ↥(U ∩ V) G).toFun q := σ.toFun_congr _ _ fun _ => rfl
      have e2 : σ'.toFun (p.subtypeMk hp') =
          (σ'.comap ⟨inclusion inter_subset_right, continuous_inclusion _⟩ :
            PathTransport ↥(U ∩ V) G).toFun q := σ'.toFun_congr _ _ fun _ => rfl
      have ha : a ∈ U := by simpa using hp 0
      have hb : b ∈ U := by simpa using hp 1
      rw [PathTransport.gauge_toFun, e1, e2, e]
      simp only [K, dif_pos ha, dif_pos hb, inv_inv]
      rw [← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul, mul_inv_cancel_right]
  exact ⟨τ, h1 ▸ SameLoops.refl _,
    (show restrict τ V = σ'.gauge K from h2) ▸ (SameLoops.gauge σ' K).symm⟩

/-- **Determination.**  Transports with the same loops in two open sets covering the space, with
path connected intersection, have the same loops. -/
theorem sameLoops_of_cover (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = univ)
    (hc : IsPathConnected (U ∩ V)) {τ τ' : PathTransport X G}
    (h1 : SameLoops (restrict τ U) (restrict τ' U))
    (h2 : SameLoops (restrict τ V) (restrict τ' V)) : SameLoops τ τ' := by
  classical
  obtain ⟨k₁, hk₁⟩ := h1.exists_gauge
  obtain ⟨k₂, hk₂⟩ := h2.exists_gauge
  obtain ⟨w, hw, hjoin⟩ := hc
  let C : G := k₁ ⟨w, hw.1⟩ * (k₂ ⟨w, hw.2⟩)⁻¹
  let K : X → G := fun x =>
    if hx : x ∈ U then k₁ ⟨x, hx⟩ else k₂ ⟨x, (hUV.symm.subset (mem_univ x)).resolve_left hx⟩ * C
  have hcons : ∀ (x : X) (hxU : x ∈ U) (hxV : x ∈ V), k₁ ⟨x, hxU⟩ = k₂ ⟨x, hxV⟩ * C := by
    intro x hxU hxV
    obtain ⟨γ, hγ⟩ := hjoin ⟨hxU, hxV⟩
    have a := congrArg (fun ρ : PathTransport U G =>
      ρ.toFun (γ.subtypeMk fun t => (hγ t).1)) hk₁
    have b := congrArg (fun ρ : PathTransport V G =>
      ρ.toFun (γ.subtypeMk fun t => (hγ t).2)) hk₂
    simp only [PathTransport.gauge_toFun] at a b
    have ea : (restrict τ' U).toFun (γ.subtypeMk fun t => (hγ t).1) =
        (restrict τ' V).toFun (γ.subtypeMk fun t => (hγ t).2) :=
      τ'.toFun_congr _ _ fun _ => rfl
    have eb : (restrict τ U).toFun (γ.subtypeMk fun t => (hγ t).1) =
        (restrict τ V).toFun (γ.subtypeMk fun t => (hγ t).2) :=
      τ.toFun_congr _ _ fun _ => rfl
    rw [a, b, eb, mul_comm (k₁ ⟨w, hw.1⟩)⁻¹, mul_comm (k₂ ⟨w, hw.2⟩)⁻¹, mul_assoc, mul_assoc,
      mul_right_inj] at ea
    rw [← eq_inv_mul_iff_mul_eq.1 ea.symm]
    simp only [C, mul_assoc, mul_comm (k₂ ⟨x, hxV⟩)]
  obtain ⟨ρ, -, huniq⟩ := PathTransport.existsUnique_of_isOpen_union hU hV hUV (restrict τ' U)
    (restrict τ' V) fun p _ _ => τ'.toFun_congr _ _ fun _ => rfl
  have e : τ' = τ.gauge K := by
    refine (huniq τ' ⟨rfl, rfl⟩).trans (huniq (τ.gauge K) ⟨?_, ?_⟩).symm
    · refine Eq.trans (PathTransport.ext' fun {a b} γ => ?_) hk₁.symm
      show (K a)⁻¹ * _ * K b = (k₁ a)⁻¹ * _ * k₁ b
      simp only [K, dif_pos a.2, dif_pos b.2]
      rfl
    · refine Eq.trans (PathTransport.ext' fun {a b} γ => ?_) hk₂.symm
      have hK : ∀ x : V, K x = k₂ x * C := fun x => by
        by_cases hx : (x : X) ∈ U
        · simp only [K, dif_pos hx]
          exact hcons _ hx x.2
        · simp only [K, dif_neg hx]
      show (K a)⁻¹ * _ * K b = (k₂ a)⁻¹ * _ * k₂ b
      rw [hK, hK, mul_inv_rev, mul_comm C⁻¹]
      simp only [mul_assoc, mul_left_comm C⁻¹, inv_mul_cancel, mul_one]
      rfl
  rw [e]
  exact SameLoops.gauge _ _

/-- On a path connected space every homomorphism of abelianised loops is a transport. -/
theorem exists_transport_of_hom [PathConnectedSpace X] (x : X)
    (φ : Abelianization (FundamentalGroup X x) →* G) :
    ∃ τ : PathTransport X G, ∀ p : Path x x,
      τ.toFun p = φ (Abelianization.of
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p))) := by
  classical
  let r : ∀ y, Path x y := fun y => if h : y = x then (Path.refl x).cast rfl h
    else PathConnectedSpace.somePath x y
  let L : ∀ {a b : X}, Path a b → FundamentalGroup X x := fun {a b} p =>
    FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (((r a).trans p).trans (r b).symm))
  refine ⟨⟨fun p => φ (Abelianization.of (L p)), fun {a b d} p q => ?_,
    fun {a b γ γ'} h => ?_⟩, fun p => ?_⟩
  · have e : L (p.trans q) = L q * L p := by
      simp only [L]
      rw [FundamentalGroup.mul_def]
      simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
        Path.Homotopic.Quotient.trans_assoc]
      rw [← Path.Homotopic.Quotient.trans_assoc (Path.Homotopic.Quotient.symm _)
        (Path.Homotopic.Quotient.mk (r b)), Path.Homotopic.Quotient.symm_trans,
        Path.Homotopic.Quotient.refl_trans]
    rw [e, map_mul, map_mul, mul_comm]
  · simp only [L]
    rw [Path.Homotopic.Quotient.eq.2
      (((Path.Homotopic.refl (r a)).hcomp h).hcomp (Path.Homotopic.refl (r b).symm))]
  · have e : r x = Path.refl x := by simp [r]
    simp only [L, e, Path.refl_symm, Path.Homotopic.Quotient.mk_trans,
      Path.Homotopic.Quotient.mk_refl, Path.Homotopic.Quotient.refl_trans,
      Path.Homotopic.Quotient.trans_refl]

end FiniteTypeFoundations.Regluing

end
