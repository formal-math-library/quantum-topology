/-
Multiplicative values of path classes in a group.
-/
import Canon.Other.Proofs.Lemmas.Topology.InjectiveUnion
import Mathlib.GroupTheory.CoprodI

/-!
# Transports

A transport gives every class of paths of a space an element of a group, the product for
concatenation.  On the loops at a point it is a homomorphism of the fundamental group, and it is
determined by its values on the paths in the members of an open cover.

## Main definitions

* `CyclicSurgery.Compress.IsTransport`: multiplicative values of path classes.
* `CyclicSurgery.Compress.conjLoop`: a path closed up by two paths to a base point.
* `CyclicSurgery.Compress.pinValue`: the same in a free product of fundamental groups.

## Main results

* `CyclicSurgery.Compress.IsTransport.eq_of_cover`: agreement on a cover is agreement.
-/

open Set Topology Function
open scoped unitInterval
open Path.Homotopic (Quotient)
open Path.Homotopic.Quotient (mk mk_trans mk_symm mk_map refl_trans trans_refl trans_assoc
  symm_trans trans_symm)

noncomputable section

namespace CyclicSurgery.Compress

variable {X M : Type*} [TopologicalSpace X] [TopologicalSpace M] {G H : Type*} [Group G] [Group H]

/-- Values of path classes in a group, multiplicative for concatenation. -/
def IsTransport (Θ : ∀ ⦃a b : X⦄, Quotient a b → G) : Prop :=
  ∀ ⦃a b c : X⦄ (p : Quotient a b) (q : Quotient b c), Θ (p.trans q) = Θ p * Θ q

namespace IsTransport

variable {Θ Θ' : ∀ ⦃a b : X⦄, Quotient a b → G}

/-- The constant path has the value one. -/
theorem map_refl (h : IsTransport Θ) (a : X) : Θ (Quotient.refl a) = 1 := by
  have h1 := h (Quotient.refl a) (Quotient.refl a)
  rwa [refl_trans, left_eq_mul] at h1

/-- The reversed path has the inverse value. -/
theorem map_symm (h : IsTransport Θ) {a b : X} (p : Quotient a b) :
    Θ p.symm = (Θ p)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← h, symm_trans, h.map_refl]

/-- A homomorphism behind a transport gives a transport. -/
theorem comp (h : IsTransport Θ) (ψ : G →* H) : IsTransport fun _ _ p => ψ (Θ p) :=
  fun a b c p q => by simp only [h p q, map_mul]

/-- The homomorphism on the loops at a point. -/
def hom (h : IsTransport Θ) (x : X) : FundamentalGroup X x →* G where
  toFun g := (Θ (FundamentalGroup.toPath g))⁻¹
  map_one' := by rw [FundamentalGroup.one_def, h.map_refl, inv_one]
  map_mul' g g' := by
    show (Θ (Quotient.trans (FundamentalGroup.toPath g') (FundamentalGroup.toPath g)))⁻¹ = _
    rw [h, mul_inv_rev]

/-- Transports that agree on the paths in the members of an open cover agree. -/
theorem eq_of_cover {κ : Type*} (h : IsTransport Θ) (h' : IsTransport Θ') {A : κ → Set X}
    (hA : ∀ k, IsOpen (A k)) (hcov : ∀ x, ∃ k, x ∈ A k)
    (heq : ∀ k {a b : X} (γ : Path a b), range γ ⊆ A k → Θ (mk γ) = Θ' (mk γ))
    {a b : X} (p : Quotient a b) : Θ p = Θ' p := by
  induction p using Path.Homotopic.Quotient.ind with | mk γ => ?_
  obtain ⟨t, h0, hmono, ⟨N, hN⟩, ht⟩ := exists_monotone_Icc_subset_open_cover_unitInterval
    (c := fun k => γ ⁻¹' A k) (fun k => (hA k).preimage γ.continuous)
    (fun s _ => mem_iUnion.2 (hcov (γ s)))
  have key : ∀ n, Θ (mk (γ.subpath (t 0) (t n))) = Θ' (mk (γ.subpath (t 0) (t n))) := by
    intro n
    induction n with
    | zero =>
      rw [Path.subpath_self, Path.Homotopic.Quotient.mk_refl]
      exact (h.map_refl _).trans (h'.map_refl _).symm
    | succ n ih =>
      rw [← Path.Homotopic.Quotient.eq.2
        ⟨Path.Homotopy.subpathTransSubpath γ (t 0) (t n) (t (n + 1))⟩, mk_trans, h, h', ih]
      obtain ⟨k, hk⟩ := ht n
      refine congrArg _ (heq k _ ?_)
      rw [Path.range_subpath, uIcc_of_le (hmono (Nat.le_succ n))]
      exact image_subset_iff.2 hk
  have h1 := key N
  rw [hN N le_rfl, h0] at h1
  have hsub : ∀ s, γ.subpath 0 1 s = γ s := fun s => by simp
  have e : mk (γ.subpath 0 1) = (mk γ).cast γ.source γ.target := by
    rw [← Path.Homotopic.Quotient.mk_cast]
    exact congrArg mk (Path.ext (funext hsub))
  rw [e] at h1
  revert h1
  generalize mk γ = q
  generalize_proofs ha hb
  revert ha hb
  generalize γ 0 = a', γ 1 = b'
  rintro rfl rfl
  simp

end IsTransport

/-- A class of paths closed up by classes from a base point: the loop inverse to the one that runs
out along the first, along the path and back along the second. -/
def conjLoop {x₀ a b : X} (p : Quotient x₀ a) (γ : Quotient a b) (q : Quotient x₀ b) :
    FundamentalGroup X x₀ :=
  (FundamentalGroup.fromPath ((p.trans γ).trans q.symm))⁻¹

/-- Closing up is multiplicative. -/
theorem conjLoop_trans {x₀ a b c : X} (p : Quotient x₀ a) (γ : Quotient a b) (q : Quotient x₀ b)
    (δ : Quotient b c) (r : Quotient x₀ c) :
    conjLoop p (γ.trans δ) r = conjLoop p γ q * conjLoop q δ r := by
  rw [conjLoop, conjLoop, conjLoop, ← mul_inv_rev, FundamentalGroup.mul_def]
  congr 1
  show (p.trans (γ.trans δ)).trans r.symm =
    ((p.trans γ).trans q.symm).trans ((q.trans δ).trans r.symm)
  simp only [trans_assoc]
  rw [← trans_assoc q.symm q, symm_trans, refl_trans]

/-- Closing up with connecting classes is a transport. -/
theorem isTransport_conjLoop {x₀ : M} (f : C(X, M)) (k : ∀ a, Quotient x₀ (f a)) :
    IsTransport fun a b γ => conjLoop (k a) (γ.map f) (k b) := by
  intro a b c p q
  show conjLoop (k a) ((p.trans q).map f) (k c) = _
  induction p using Path.Homotopic.Quotient.ind with | mk p => ?_
  induction q using Path.Homotopic.Quotient.ind with | mk q => ?_
  rw [← mk_trans, ← mk_map, Path.map_trans, mk_trans, conjLoop_trans _ _ (k b), mk_map, mk_map]

variable {ι : Type*} (base : ι → X)

open Classical in
/-- A path closed up in the factor at the base point of both of its ends, in the free product of
the fundamental groups at the base points. -/
def pinValue {i j : ι} {a b : X} (p : Quotient (base i) a) (γ : Quotient a b)
    (q : Quotient (base j) b) : Monoid.CoprodI fun i => FundamentalGroup X (base i) :=
  if h : j = i then Monoid.CoprodI.of (M := fun i => FundamentalGroup X (base i))
    (conjLoop p γ (h ▸ q)) else 1

/-- With one index the value lies in that factor. -/
theorem pinValue_self {i : ι} {a b : X} (p : Quotient (base i) a) (γ : Quotient a b)
    (q : Quotient (base i) b) : pinValue base p γ q =
      Monoid.CoprodI.of (M := fun i => FundamentalGroup X (base i)) (conjLoop p γ q) := by
  rw [pinValue, dif_pos rfl]

/-- The value is multiplicative. -/
theorem pinValue_trans {i j k : ι} (hij : j = i) (hjk : k = j) {a b c : X}
    (p : Quotient (base i) a) (γ : Quotient a b) (q : Quotient (base j) b) (δ : Quotient b c)
    (r : Quotient (base k) c) :
    pinValue base p (γ.trans δ) r = pinValue base p γ q * pinValue base q δ r := by
  subst hij hjk
  rw [pinValue_self, pinValue_self, pinValue_self, conjLoop_trans _ _ q, map_mul]

end CyclicSurgery.Compress

end
