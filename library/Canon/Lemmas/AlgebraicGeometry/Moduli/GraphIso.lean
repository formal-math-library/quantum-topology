/-
Isomorphisms of stable graphs and sums over isomorphism classes.
-/
import Canon.Lemmas.StableMappingClass.Recon.GraphCut.Incidence
import Mathlib.Data.Fintype.Perm
import Mathlib.LinearAlgebra.Complex.Module

/-!
# Isomorphism classes of stable graphs

A sum over numbered stable graphs `Γ` with the weights `1 / (V! E! 2^E)` is the sum over isomorphism
classes with the weights `1 / |Aut Γ|`, when the summand is the same for isomorphic graphs.

Route: the isomorphisms that start at a graph are its `V! E! 2^E` renumberings.

## Main definitions

* `StableGraph.Iso Γ Δ`: the isomorphisms of two stable graphs.
* `StableGraph.isoSetoid g n`: isomorphism of stable graphs.

## Main results

* `StableGraph.sum_weight_smul_eq_sum_classes`: the two sums.
-/

open StableMappingClass.Recon.Cut

noncomputable section

namespace StableGraph

variable {g n : ℕ}

/-- An **isomorphism of stable graphs**: bijections of the vertices and of the half-edges that keep
the genera, the legs, the vertices of the half-edges and the pairs of half-edges that form an edge.
The half-edges are mapped by a bijection of the edges, some of them being reversed. -/
@[ext] structure Iso (Γ Δ : StableGraph g n) where
  /-- The bijection of the vertices. -/
  vertex : Fin Γ.numVertices ≃ Fin Δ.numVertices
  /-- The bijection of the edges. -/
  edge : Fin Γ.numEdges ≃ Fin Δ.numEdges
  /-- The edges whose two half-edges are exchanged. -/
  isReversed : Fin Γ.numEdges → Bool
  genus_vertex (v : Fin Γ.numVertices) : Δ.genus (vertex v) = Γ.genus v
  endVertex_edge (e : Fin Γ.numEdges) (b : Bool) :
    Δ.endVertex (edge e) (xor (isReversed e) b) = vertex (Γ.endVertex e b)
  legVertex_eq (l : Fin n) : Δ.legVertex l = vertex (Γ.legVertex l)

namespace Iso

variable {Γ Δ Λ : StableGraph g n}

/-- The identity. -/
def refl (Γ : StableGraph g n) : Γ.Iso Γ where
  vertex := .refl _
  edge := .refl _
  isReversed _ := false
  genus_vertex _ := rfl
  endVertex_edge _ b := by simp
  legVertex_eq _ := rfl

/-- The inverse. -/
def symm (φ : Γ.Iso Δ) : Δ.Iso Γ where
  vertex := φ.vertex.symm
  edge := φ.edge.symm
  isReversed e := φ.isReversed (φ.edge.symm e)
  genus_vertex v := by simpa using (φ.genus_vertex (φ.vertex.symm v)).symm
  endVertex_edge e b := by
    have h := φ.endVertex_edge (φ.edge.symm e) (xor (φ.isReversed (φ.edge.symm e)) b)
    rw [Equiv.apply_symm_apply, ← Bool.xor_assoc, Bool.xor_self, Bool.false_xor] at h
    exact (φ.vertex.symm_apply_eq.2 h).symm
  legVertex_eq l := (φ.vertex.symm_apply_eq.2 (φ.legVertex_eq l)).symm

/-- The composition. -/
def trans (φ : Γ.Iso Δ) (ψ : Δ.Iso Λ) : Γ.Iso Λ where
  vertex := φ.vertex.trans ψ.vertex
  edge := φ.edge.trans ψ.edge
  isReversed e := xor (ψ.isReversed (φ.edge e)) (φ.isReversed e)
  genus_vertex v := (ψ.genus_vertex _).trans (φ.genus_vertex v)
  endVertex_edge e b := by
    simp [ψ.endVertex_edge, φ.endVertex_edge]
  legVertex_eq l := (ψ.legVertex_eq l).trans (congrArg ψ.vertex (φ.legVertex_eq l))

end Iso

/-- Isomorphism of stable graphs. -/
def isoSetoid (g n : ℕ) : Setoid (StableGraph g n) where
  r Γ Δ := Nonempty (Γ.Iso Δ)
  iseqv :=
    ⟨fun Γ => ⟨Iso.refl Γ⟩, fun ⟨φ⟩ => ⟨φ.symm⟩, fun ⟨φ⟩ ⟨ψ⟩ => ⟨φ.trans ψ⟩⟩

/-- A graph with its vertices and edges numbered otherwise, and some edges reversed. -/
def relabel (Γ : StableGraph g n) (x : Equiv.Perm (Fin Γ.numVertices) ×
    Equiv.Perm (Fin Γ.numEdges) × (Fin Γ.numEdges → Bool)) : StableGraph g n :=
  ofIncidence Γ.numVertices Γ.numEdges (fun v => Γ.genus (x.1.symm v))
    (fun e b => x.1 (Γ.endVertex (x.2.1.symm e) (xor (x.2.2 (x.2.1.symm e)) b)))
    (fun l => x.1 (Γ.legVertex l)) Γ.numVertices_pos
    (fun v w => by
      suffices h : ∀ a b, Relation.EqvGen (Adjacent fun e b => x.1 (Γ.endVertex (x.2.1.symm e)
          (xor (x.2.2 (x.2.1.symm e)) b))) (x.1 a) (x.1 b) by
        simpa using h (x.1.symm v) (x.1.symm w)
      refine fun a b => eqvGen_map x.1 ?_ (Γ.connected a b)
      rintro _ _ ⟨e, rfl, rfl⟩
      rcases he : x.2.2 e
      · exact .rel _ _ ⟨x.2.1 e, by simp [he], by simp [he]⟩
      · exact .symm _ _ (.rel _ _ ⟨x.2.1 e, by simp [he], by simp [he]⟩))
    (by rw [Equiv.sum_comp x.1.symm Γ.genus]; exact Γ.genus_eq)
    fun v => by
      have h := Γ.two_lt_valence (x.1.symm v)
      rw [valence_eq_card] at h
      refine h.trans_eq (congrArg _ (Fintype.card_congr ?_))
      refine Equiv.subtypeEquiv (Equiv.sumCongr (.refl _)
        { toFun := fun h => (x.2.1 h.1, xor (x.2.2 h.1) h.2)
          invFun := fun h => (x.2.1.symm h.1, xor (x.2.2 (x.2.1.symm h.1)) h.2)
          left_inv := fun h => by simp
          right_inv := fun h => by simp }) ?_
      rintro (l | ⟨e, b⟩) <;> simp [slotVertex, Equiv.eq_symm_apply]

/-- The isomorphisms that start at a graph are its renumberings. -/
theorem card_iso (Γ : StableGraph g n) :
    Nat.card (Σ Δ, Γ.Iso Δ) = Γ.numVertices.factorial * Γ.numEdges.factorial * 2 ^ Γ.numEdges := by
  have h : Function.Bijective fun x => (⟨relabel Γ x,
      { vertex := x.1
        edge := x.2.1
        isReversed := x.2.2
        genus_vertex := fun v => congrArg Γ.genus (x.1.symm_apply_apply v)
        endVertex_edge := fun e b => by
          change x.1 (Γ.endVertex (x.2.1.symm (x.2.1 e))
            (xor (x.2.2 (x.2.1.symm (x.2.1 e))) (xor (x.2.2 e) b))) = _
          exact congrArg x.1 (by simp)
        legVertex_eq := fun _ => rfl }⟩ : Σ Δ, Γ.Iso Δ) := by
    refine ⟨fun x y h => ?_, ?_⟩
    · have h₁ := congrArg (fun p : Σ Δ, Γ.Iso Δ => fun v => (p.2.vertex v : ℕ)) h
      have h₂ := congrArg (fun p : Σ Δ, Γ.Iso Δ => fun e => (p.2.edge e : ℕ)) h
      exact Prod.ext (Equiv.ext fun v => Fin.ext (congrFun h₁ v))
        (Prod.ext (Equiv.ext fun e => Fin.ext (congrFun h₂ e))
          (congrArg (fun p : Σ Δ, Γ.Iso Δ => p.2.isReversed) h))
    · rintro ⟨⟨V, E, genus, ends, legs, hV, hc, hg, hs⟩, σ, τ, ε, h₁, h₂, h₃⟩
      dsimp only at σ τ h₁ h₂ h₃
      obtain rfl : Γ.numVertices = V := by simpa using Fintype.card_congr σ
      obtain rfl : Γ.numEdges = E := by simpa using Fintype.card_congr τ
      obtain rfl : (fun v => Γ.genus (σ.symm v)) = genus := funext fun v => by
        rw [← h₁, Equiv.apply_symm_apply]
      obtain rfl : (fun e b => σ (Γ.endVertex (τ.symm e) (xor (ε (τ.symm e)) b))) = ends :=
        funext fun e => funext fun b => by
          rw [← h₂, Equiv.apply_symm_apply, ← Bool.xor_assoc, Bool.xor_self, Bool.false_xor]
      obtain rfl : (fun l => σ (Γ.legVertex l)) = legs := funext fun l => (h₃ l).symm
      exact ⟨(σ, τ, ε), rfl⟩
  rw [← Nat.card_congr (Equiv.ofBijective _ h), Nat.card_eq_fintype_card]
  simp [Fintype.card_perm, mul_assoc]

/-- The number of graphs isomorphic to `Γ`, times the number of automorphisms of `Γ`. -/
theorem card_isomorphic_mul_card_iso (Γ : StableGraph g n) :
    Nat.card {Δ // Nonempty (Γ.Iso Δ)} * Nat.card (Γ.Iso Γ) =
      Γ.numVertices.factorial * Γ.numEdges.factorial * 2 ^ Γ.numEdges := by
  rw [← card_iso, ← Nat.card_prod]
  exact Nat.card_congr
    { toFun := fun p => ⟨p.1.1, p.2.trans p.1.2.some⟩
      invFun := fun p => (⟨p.1, ⟨p.2⟩⟩, p.2.trans (Nonempty.intro p.2).some.symm)
      left_inv := fun p => Prod.ext rfl (by ext <;> simp [Iso.trans, Iso.symm])
      right_inv := fun p => Sigma.ext rfl (heq_of_eq (by ext <;> simp [Iso.trans, Iso.symm])) }

open Classical in
/-- **A weighted sum over numbered stable graphs is the sum over isomorphism classes** with the
weights `1 / |Aut Γ|`. -/
theorem sum_weight_smul_eq_sum_classes {W : Type*} [AddCommGroup W] [Module ℂ W]
    (f : Quotient (isoSetoid g n) → W) :
    ∑ Γ : StableGraph g n, (Γ.weight : ℂ) • f (Quotient.mk _ Γ) =
      ∑ c : Quotient (isoSetoid g n), (Nat.card (c.out.Iso c.out) : ℂ)⁻¹ • f c := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
    (g := Quotient.mk (isoSetoid g n)) fun _ _ => Finset.mem_univ _]
  refine Finset.sum_congr rfl fun c _ => ?_
  have hw : ∀ Γ : StableGraph g n, Quotient.mk (isoSetoid g n) Γ = c →
      Nonempty (c.out.Iso Γ) := fun Γ h => Quotient.exact ((Quotient.out_eq c).trans h.symm)
  have hweight : ∀ Γ : StableGraph g n, Quotient.mk (isoSetoid g n) Γ = c →
      Γ.weight = c.out.weight := fun Γ h => by
    obtain ⟨φ⟩ := hw Γ h
    have h₁ : c.out.numVertices = Γ.numVertices := by simpa using Fintype.card_congr φ.vertex
    have h₂ : c.out.numEdges = Γ.numEdges := by simpa using Fintype.card_congr φ.edge
    rw [weight, weight, h₁, h₂]
  have hcard : ((Finset.univ.filter fun Γ : StableGraph g n =>
      Quotient.mk (isoSetoid g n) Γ = c).card : ℚ) * c.out.weight =
        1 / Nat.card (c.out.Iso c.out) := by
    have h := card_isomorphic_mul_card_iso c.out
    rw [Nat.subtype_card (Finset.univ.filter fun Γ => Quotient.mk (isoSetoid g n) Γ = c) fun Γ => by
      rw [Finset.mem_filter, and_iff_right (Finset.mem_univ Γ)]
      exact ⟨hw Γ, fun h => (Quotient.sound (s := isoSetoid g n) h).symm.trans
        (Quotient.out_eq c)⟩] at h
    have h₀ : (Nat.card (c.out.Iso c.out) : ℚ) ≠ 0 := fun h₀ => by
      rw [Nat.cast_eq_zero.1 h₀, mul_zero] at h
      exact absurd h.symm (by positivity)
    rw [weight, ← h, Nat.cast_mul, mul_one_div, div_eq_div_iff (mul_ne_zero (fun h₁ => ?_) h₀) h₀,
      one_mul]
    rw [Nat.cast_eq_zero.1 h₁, zero_mul] at h
    exact absurd h.symm (by positivity)
  rw [Finset.sum_congr rfl fun Γ hΓ => by
    rw [hweight Γ (Finset.mem_filter.1 hΓ).2, (Finset.mem_filter.1 hΓ).2], Finset.sum_const,
    ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
  refine congrArg (· • f c) ?_
  have h := congrArg (Rat.cast : ℚ → ℂ) hcard
  push_cast at h
  rw [h, one_div]

end StableGraph

end
