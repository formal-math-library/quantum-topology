/-
The domains and degrees of a vertex of the cube on the code with all strips.
-/
import Canon.Lemmas.FloerAnalysis.BDC.Gadget.Index

/-!
# The domains of a vertex

A choice of a resolution at every pair singles out the twisted domains whose excess at a pair is
twice the twist, with the sign of the resolution.  On them the twisted index is additive.  So it
gives relative degrees of generators, and one integer for two generators when the periodic domains
of the vertex have index zero.

## Main definitions

* `FloerAnalysis.Gadget.IsVertexDomain`: the twisted domains of a vertex.
* `FloerAnalysis.Gadget.HasDegree`: the relative degree given by such a domain.
* `FloerAnalysis.Gadget.IsTorsion`: periodic domains of the vertex have index zero at a generator.
* `FloerAnalysis.Gadget.periodicDomains`: the module of periodic domains of a vertex.

## Main results

* `FloerAnalysis.Gadget.HasDegree.add`, `FloerAnalysis.Gadget.HasDegree.symm`.
* `FloerAnalysis.Gadget.IsTorsion.unique`: degrees are single-valued at a torsion generator.
* `FloerAnalysis.Gadget.IsTorsion.of_hasDegree`: torsion is a property of the class.
-/

open Finset Function HeegaardFloer

namespace FloerAnalysis.Gadget

open CodeDarts (IsDartCode alternation cornerSum)

variable {m g : ℕ} {edge : Fin m × ZMod 4 → Fin m × ZMod 4} {circ : Fin m × Bool → Fin g}
  {P : Finset (Fin m × ZMod 4)} {ι : Type*} [Fintype ι] {a b : ι → Fin m} {s : ι → Bool}
  {f h : Fin m × ZMod 4 → ℤ} {x y z : Finset (Fin m)} {v w : ι → ℤ} {δ ε : ℤ}

/-- The sign of the excess in a resolution: the second resolution is `false`. -/
def bitSign (c : Bool) : ℤ :=
  if c then -2 else 2

/-- A twisted domain of a vertex: at every pair its excess is twice the twist with the sign of the
resolution. -/
def IsVertexDomain (edge : Fin m × ZMod 4 → Fin m × ZMod 4) (P : Finset (Fin m × ZMod 4))
    (a b : ι → Fin m) (s : ι → Bool) (f : Fin m × ZMod 4 → ℤ) (x y : Finset (Fin m))
    (w : ι → ℤ) : Prop :=
  IsTwisted edge P a b f x y w ∧ ∀ j, excess a b f x y j = bitSign (s j) * w j

/-- The generator `y` has degree `δ` relative to `x` in a vertex. -/
def HasDegree (hc : IsDartCode edge circ) (P : Finset (Fin m × ZMod 4)) (a b : ι → Fin m)
    (s : ι → Bool) (x y : Finset (Fin m)) (δ : ℤ) : Prop :=
  ∃ f w, IsVertexDomain edge P a b s f x y w ∧ twistedIndex hc a b f x y w = δ

/-- The periodic domains of a vertex have index zero at a generator. -/
def IsTorsion (hc : IsDartCode edge circ) (P : Finset (Fin m × ZMod 4)) (a b : ι → Fin m)
    (s : ι → Bool) (x : Finset (Fin m)) : Prop :=
  ∀ q c, IsVertexDomain edge P a b s q ∅ ∅ c → twistedIndex hc a b q x x c = 0

/-- The reverse of a twisted domain. -/
theorem IsTwisted.neg (hf : IsTwisted edge P a b f x y w) :
    IsTwisted edge P a b (-f) y x (-w) := by
  refine ⟨fun d => by simp [hf.1], fun d hd => by simp [hf.2.1 d hd], fun p => ?_⟩
  have e : alternation (-f) p = -alternation f p := by
    simp only [alternation, Pi.neg_apply]
    ring
  rw [e, hf.2.2]
  simp only [Pi.neg_apply, neg_mul, sum_neg_distrib]
  ring

omit [Fintype ι] in
/-- The excess of the reverse. -/
theorem excess_neg (f : Fin m × ZMod 4 → ℤ) (x y : Finset (Fin m)) (j : ι) :
    excess a b (-f) y x j = -excess a b f x y j := by
  simp only [excess, cornerSum, Pi.neg_apply]
  ring

/-- The index of the reverse. -/
theorem twistedIndex_neg (hc : IsDartCode edge circ) (f : Fin m × ZMod 4 → ℤ)
    (x y : Finset (Fin m)) (w : ι → ℤ) :
    twistedIndex hc a b (-f) y x (-w) = -twistedIndex hc a b f x y w := by
  simp only [twistedIndex, DartMap.indexSum, Pi.neg_apply, sum_neg_distrib, neg_mul, mul_add,
    sum_add_distrib]
  ring

/-- The composition of two domains of a vertex. -/
theorem IsVertexDomain.add (hf : IsVertexDomain edge P a b s f x y v)
    (hh : IsVertexDomain edge P a b s h y z w) :
    IsVertexDomain edge P a b s (f + h) x z (v + w) :=
  ⟨hf.1.add hh.1, fun j => by rw [excess_add f h x y z, hf.2, hh.2, Pi.add_apply, mul_add]⟩

/-- The reverse of a domain of a vertex. -/
theorem IsVertexDomain.neg (hf : IsVertexDomain edge P a b s f x y w) :
    IsVertexDomain edge P a b s (-f) y x (-w) :=
  ⟨hf.1.neg, fun j => by rw [excess_neg, hf.2, Pi.neg_apply, mul_neg]⟩

/-- A periodic domain of a vertex is a loop at every generator. -/
theorem IsVertexDomain.loop (hf : IsVertexDomain edge P a b s f ∅ ∅ w) (x : Finset (Fin m)) :
    IsVertexDomain edge P a b s f x x w :=
  ⟨hf.1.loop x, fun j => by rw [excess_self f x ∅]; exact hf.2 j⟩

/-- The difference of two domains of a vertex between the same generators is periodic. -/
theorem IsVertexDomain.sub (hf : IsVertexDomain edge P a b s f x y v)
    (hh : IsVertexDomain edge P a b s h x y w) :
    IsVertexDomain edge P a b s (f - h) ∅ ∅ (v - w) :=
  ⟨hf.1.sub hh.1, fun j => by rw [excess_sub f h x y ∅, hf.2, hh.2, Pi.sub_apply, mul_sub]⟩

/-- The form vanishes on the domains of one vertex. -/
theorem pairing_eq_zero {z' : Finset (Fin m)}
    (hf : ∀ j, excess a b f x y j = bitSign (s j) * v j)
    (hh : ∀ j, excess a b h z z' j = bitSign (s j) * w j) :
    pairing v (excess a b f x y) w (excess a b h z z') = 0 :=
  sum_eq_zero fun j _ => by rw [hf, hh]; ring

variable {hc : IsDartCode edge circ}

/-- **Relative degrees add up.** -/
theorem HasDegree.add (hf : HasDegree hc P a b s x y δ) (hh : HasDegree hc P a b s y z ε) :
    HasDegree hc P a b s x z (δ + ε) := by
  obtain ⟨f, v, hf, rfl⟩ := hf
  obtain ⟨h, w, hh, rfl⟩ := hh
  exact ⟨_, _, hf.add hh, by
    rw [twistedIndex_add hc hf.1 hh.1, pairing_eq_zero hf.2 hh.2, add_zero]⟩

/-- Relative degrees change sign with the direction. -/
theorem HasDegree.symm (hf : HasDegree hc P a b s x y δ) : HasDegree hc P a b s y x (-δ) := by
  obtain ⟨f, v, hf, rfl⟩ := hf
  exact ⟨_, _, hf.neg, twistedIndex_neg hc f x y v⟩

/-- **At a torsion generator the degree is single-valued.** -/
theorem IsTorsion.unique (hx : IsTorsion hc P a b s x) (hf : HasDegree hc P a b s x y δ)
    (hh : HasDegree hc P a b s x y ε) : δ = ε := by
  obtain ⟨f, v, hf, rfl⟩ := hf
  obtain ⟨h, w, hh, rfl⟩ := hh
  rw [twistedIndex_sub hc hf.1 hh.1, hx _ _ (hf.sub hh),
    pairing_eq_zero ((hf.sub hh).loop x).2 hh.2]
  ring

/-- **Torsion is a property of the class.** -/
theorem IsTorsion.of_hasDegree (hx : IsTorsion hc P a b s x)
    (hf : HasDegree hc P a b s x y δ) : IsTorsion hc P a b s y := by
  obtain ⟨f, v, hf, -⟩ := hf
  intro q c hq
  have e := twistedIndex_loop hc hf.1 hq.1
  rw [hx q c hq, pairing_eq_zero hf.2 (hq.loop x).2] at e
  linarith

variable (edge P a b s) in
/-- The periodic domains of a vertex with their twists. -/
def periodicDomains : Submodule ℤ ((Fin m × ZMod 4 → ℤ) × (ι → ℤ)) where
  carrier := {p | IsVertexDomain edge P a b s p.1 ∅ ∅ p.2}
  zero_mem' := ⟨⟨fun _ => rfl, fun _ _ => rfl, fun p => by simp [alternation]⟩,
    fun j => by simp [excess, cornerSum]⟩
  add_mem' := fun {p q} hp hq => hp.add hq
  smul_mem' := fun k p hp => by
    refine ⟨⟨fun d => by simp [hp.1.1], fun d hd => by simp [hp.1.2.1 d hd], fun r => ?_⟩,
      fun j => by
        rw [Prod.smul_fst, excess_smul, hp.2, Prod.smul_snd, Pi.smul_apply, smul_eq_mul]
        ring⟩
    have e : alternation (k • p.1) r = k * alternation p.1 r := by
      simp only [alternation, Pi.smul_apply, smul_eq_mul]
      ring
    rw [Prod.smul_fst, e, hp.1.2.2]
    simp [mul_sum, mul_assoc]

theorem mem_periodicDomains {p : (Fin m × ZMod 4 → ℤ) × (ι → ℤ)} :
    p ∈ periodicDomains edge P a b s ↔ IsVertexDomain edge P a b s p.1 ∅ ∅ p.2 :=
  Iff.rfl

/-! ### Without pairs -/

/-- Without pairs a domain of a vertex is a domain. -/
theorem isVertexDomain_iff_isDomain [IsEmpty ι] :
    IsVertexDomain edge P a b s f x y w ↔ IsDomain edge P f x y := by
  refine ⟨fun h => ⟨h.1.1, h.1.2.1, fun p => ?_⟩, fun h => ⟨?_, isEmptyElim⟩⟩
  · simpa [alternation] using h.1.2.2 p
  · rw [Subsingleton.elim w 0]
    exact isTwisted_of_isDomain h

/-- Without pairs the degree is the index sum of a domain. -/
theorem hasDegree_iff_of_isEmpty [IsEmpty ι] :
    HasDegree hc P a b s x y δ ↔ ∃ f, IsDomain edge P f x y ∧
      DartMap.indexSum (CodeDarts.codeMap hc) (fun d => d.1 ∈ x) (fun d => d.1 ∈ y) f = δ := by
  constructor
  · rintro ⟨f, w, hf, rfl⟩
    refine ⟨f, isVertexDomain_iff_isDomain.1 hf, ?_⟩
    rw [Subsingleton.elim w 0, twistedIndex_zero]
  · rintro ⟨f, hf, rfl⟩
    exact ⟨f, 0, isVertexDomain_iff_isDomain.2 hf, twistedIndex_zero hc a b⟩

/-- Without pairs a generator is torsion when periodic domains have index zero at it. -/
theorem isTorsion_iff_of_isEmpty [IsEmpty ι] :
    IsTorsion hc P a b s x ↔ ∀ f, IsDomain edge P f ∅ ∅ →
      DartMap.indexSum (CodeDarts.codeMap hc) (fun d => d.1 ∈ x) (fun d => d.1 ∈ x) f = 0 := by
  refine ⟨fun h f hf => ?_, fun h q c hq => ?_⟩
  · rw [← h f 0 (isVertexDomain_iff_isDomain.2 hf), twistedIndex_zero]
  · rw [Subsingleton.elim c 0, twistedIndex_zero]
    exact h q (isVertexDomain_iff_isDomain.1 hq)

end FloerAnalysis.Gadget
