/-
Euler's formula for the arcs of a connected sum of two diagram codes.
-/
import Canon.Lemmas.Diagram.ConnectSumArcs
import Canon.Lemmas.Diagram.Raw.Flows

/-!
# The arcs of a connected sum satisfy Euler's formula

The connected sum of two codes `D₁`, `D₂` cuts the arc of `D₁` through the dart `a` and the arc
of `D₂` through the dart `b` and joins the four ends crosswise.  On the sphere this is the
connected sum of two maps along discs centred on the two arcs, so the arcs of the sum satisfy
Euler's formula for the sphere when the arcs of both summands do.  The proof works with flows
(`Diagram.faceCount_eq_of_flows`): a flow on the sum restricts to a flow on each summand, because
the flow that leaves the first summand along the arc from `a` returns along the arc into `b`;
face potentials of the two restrictions, the second one shifted by a constant so that the two
agree on the face through `a` and `b`, fit together to a face potential on the sum.

Everything here is about the arcs `Diagram.PD.connectSumArcs` alone, so it is available before
the code `Diagram.PD.connectSum` is built.

## Main results

* `Diagram.PD.connectSumEdge_flow_inr_eq`: a flow on the arcs of a connected sum has the same
  value on the dart `b` of the second summand as on the dart `a` of the first.
* `Diagram.PD.exists_potential_connectSumArcs`: if every flow on each summand has a face
  potential, every flow on the arcs of the connected sum has one.
* `Diagram.PD.faceCount_connectSumArcs`: Euler's formula for the arcs of the connected sum.
-/

namespace Diagram

namespace PD

variable {D₁ D₂ : PD}

/-- On the arcs of a connected sum, a flow (an integer function on the darts that changes sign
along every arc and whose four values at each crossing of the second summand add up to zero)
takes the same value on the dart `b` of the second summand as on the dart `a` of the first
summand: what leaves the first summand along the arc from `a` comes back along the arc that ends
at `b`. -/
theorem connectSumEdge_flow_inr_eq (a : D₁.Dart) (b : D₂.Dart) (z : D₁.Dart ⊕ D₂.Dart → ℤ)
    (hz : ∀ x, z (connectSumEdge a b x) = -z x)
    (hc : ∀ c : D₂.Crossing, ∑ i : ZMod 4, z (Sum.inr (c, i)) = 0) :
    z (Sum.inr b) = z (Sum.inl a) := by
  classical
  have h0 : ∑ d : D₂.Dart, z (Sum.inr d) = 0 := by
    rw [Fintype.sum_prod_type]
    exact Finset.sum_eq_zero fun c _ => hc c
  have h1 : ∑ d : D₂.Dart, z (Sum.inr (D₂.edge d)) = 0 := by
    rw [← h0]
    exact Fintype.sum_equiv (Function.Involutive.toPerm D₂.edge D₂.edge_edge) _ _ (fun _ => rfl)
  have h2 : ∑ d : D₂.Dart, (z (Sum.inr d) + z (Sum.inr (D₂.edge d))) =
      (z (Sum.inr b) + z (Sum.inr (D₂.edge b))) +
        (z (Sum.inr (D₂.edge b)) + z (Sum.inr b)) := by
    have h := Finset.sum_eq_add_of_mem (s := Finset.univ)
      (f := fun d : D₂.Dart => z (Sum.inr d) + z (Sum.inr (D₂.edge d))) b (D₂.edge b)
      (Finset.mem_univ _) (Finset.mem_univ _) (D₂.edge_ne b).symm ?_
    · rw [h, D₂.edge_edge]
    · intro d _ hd
      have h' := hz (Sum.inr d)
      rw [connectSumEdge_inr_of_ne a b hd.1 hd.2] at h'
      rw [h', add_neg_cancel]
  rw [Finset.sum_add_distrib, h0, h1] at h2
  have h3 := hz (Sum.inr (D₂.edge b))
  rw [connectSumEdge_inr_edge] at h3
  omega

/-- If every integer flow on each of two codes is the coboundary of a rational function on its
faces, so is every integer flow on the arcs of their connected sum, on the darts of the two codes
side by side. -/
theorem exists_potential_connectSumEdge (a : D₁.Dart) (b : D₂.Dart)
    (h₁ : ∀ z : D₁.Dart → ℤ, (∀ d, z (D₁.edge d) = -z d) → (∀ c, ∑ i : ZMod 4, z (c, i) = 0) →
      ∃ g : D₁.Dart → ℚ, (∀ d, g ((D₁.edge d).1, (D₁.edge d).2 + 1) = g d) ∧
        ∀ d, (z d : ℚ) = g d - g (D₁.edge d))
    (h₂ : ∀ z : D₂.Dart → ℤ, (∀ d, z (D₂.edge d) = -z d) → (∀ c, ∑ i : ZMod 4, z (c, i) = 0) →
      ∃ g : D₂.Dart → ℚ, (∀ d, g ((D₂.edge d).1, (D₂.edge d).2 + 1) = g d) ∧
        ∀ d, (z d : ℚ) = g d - g (D₂.edge d))
    (z : D₁.Dart ⊕ D₂.Dart → ℤ) (hz : ∀ x, z (connectSumEdge a b x) = -z x)
    (hc₁ : ∀ c : D₁.Crossing, ∑ i : ZMod 4, z (Sum.inl (c, i)) = 0)
    (hc₂ : ∀ c : D₂.Crossing, ∑ i : ZMod 4, z (Sum.inr (c, i)) = 0) :
    ∃ g : D₁.Dart ⊕ D₂.Dart → ℚ,
      (∀ x, g (Sum.map (fun d : D₁.Dart => (d.1, d.2 + 1)) (fun d : D₂.Dart => (d.1, d.2 + 1))
        (connectSumEdge a b x)) = g x) ∧
        ∀ x, (z x : ℚ) = g x - g (connectSumEdge a b x) := by
  have hab := connectSumEdge_flow_inr_eq a b z hz hc₂
  -- the flow restricts to a flow on each summand
  have hflow₁ : ∀ d, z (Sum.inl (D₁.edge d)) = -z (Sum.inl d) := by
    intro d
    have hb := hz (Sum.inr b)
    rw [connectSumEdge_inr_self] at hb
    by_cases h1 : d = a
    · rw [h1, hb, hab]
    · by_cases h2 : d = D₁.edge a
      · rw [h2, D₁.edge_edge, hb, hab, neg_neg]
      · rw [← connectSumEdge_inl_of_ne a b h1 h2]
        exact hz _
  have hflow₂ : ∀ d, z (Sum.inr (D₂.edge d)) = -z (Sum.inr d) := by
    intro d
    have ha := hz (Sum.inl a)
    rw [connectSumEdge_inl_self] at ha
    by_cases h1 : d = b
    · rw [h1, ha, hab]
    · by_cases h2 : d = D₂.edge b
      · rw [h2, D₂.edge_edge, ha, hab, neg_neg]
      · rw [← connectSumEdge_inr_of_ne a b h1 h2]
        exact hz _
  obtain ⟨g₁, hg₁, hz₁⟩ := h₁ (fun d => z (Sum.inl d)) hflow₁ hc₁
  obtain ⟨g₂, hg₂, hz₂⟩ := h₂ (fun d => z (Sum.inr d)) hflow₂ hc₂
  -- the two potentials, the second one shifted so that they agree across the arc from `a`
  have hkey : g₂ (D₂.edge b) + (g₁ a - g₂ b) = g₁ (D₁.edge a) := by
    have e₁ := hz₁ a
    have e₂ := hz₂ b
    simp only [hab] at e₂
    linarith
  have hrot₁ : g₁ (a.1, a.2 + 1) = g₁ (D₁.edge a) := by
    have h := hg₁ (D₁.edge a)
    rwa [D₁.edge_edge] at h
  have hrot₂ : g₂ (b.1, b.2 + 1) = g₂ (D₂.edge b) := by
    have h := hg₂ (D₂.edge b)
    rwa [D₂.edge_edge] at h
  refine ⟨Sum.elim g₁ fun d => g₂ d + (g₁ a - g₂ b), ?_, ?_⟩
  · rintro (d | d)
    · by_cases h1 : d = a
      · rw [h1, connectSumEdge_inl_self]
        simp only [Sum.map_inr, Sum.elim_inr, Sum.elim_inl]
        rw [hg₂]
        ring
      · by_cases h2 : d = D₁.edge a
        · rw [h2, connectSumEdge_inl_edge]
          simp only [Sum.map_inr, Sum.elim_inr, Sum.elim_inl]
          rw [hrot₂, hkey]
        · rw [connectSumEdge_inl_of_ne a b h1 h2]
          simp only [Sum.map_inl, Sum.elim_inl]
          exact hg₁ d
    · by_cases h1 : d = b
      · rw [h1, connectSumEdge_inr_self]
        simp only [Sum.map_inl, Sum.elim_inr, Sum.elim_inl]
        rw [hg₁]
        ring
      · by_cases h2 : d = D₂.edge b
        · rw [h2, connectSumEdge_inr_edge]
          simp only [Sum.map_inl, Sum.elim_inr, Sum.elim_inl]
          rw [hrot₁, hkey]
        · rw [connectSumEdge_inr_of_ne a b h1 h2]
          simp only [Sum.map_inr, Sum.elim_inr]
          rw [hg₂]
  · rintro (d | d)
    · by_cases h1 : d = a
      · rw [h1, connectSumEdge_inl_self]
        simp only [Sum.elim_inr, Sum.elim_inl]
        rw [hkey]
        exact hz₁ a
      · by_cases h2 : d = D₁.edge a
        · have h := hz₁ (D₁.edge a)
          rw [D₁.edge_edge] at h
          rw [h2, connectSumEdge_inl_edge]
          simp only [Sum.elim_inr, Sum.elim_inl]
          linarith
        · rw [connectSumEdge_inl_of_ne a b h1 h2]
          simp only [Sum.elim_inl]
          exact hz₁ d
    · by_cases h1 : d = b
      · have h := hz₂ b
        rw [h1, connectSumEdge_inr_self]
        simp only [Sum.elim_inr, Sum.elim_inl]
        linarith
      · by_cases h2 : d = D₂.edge b
        · have h := hz₂ (D₂.edge b)
          rw [D₂.edge_edge] at h
          rw [h2, connectSumEdge_inr_edge]
          simp only [Sum.elim_inr, Sum.elim_inl]
          linarith
        · have h := hz₂ d
          rw [connectSumEdge_inr_of_ne a b h1 h2]
          simp only [Sum.elim_inr]
          linarith

/-- If every integer flow on each of two codes is the coboundary of a rational function on its
faces, so is every integer flow on the arcs of their connected sum. -/
theorem exists_potential_connectSumArcs (a : D₁.Dart) (b : D₂.Dart)
    (h₁ : ∀ z : D₁.Dart → ℤ, (∀ d, z (D₁.edge d) = -z d) → (∀ c, ∑ i : ZMod 4, z (c, i) = 0) →
      ∃ g : D₁.Dart → ℚ, (∀ d, g ((D₁.edge d).1, (D₁.edge d).2 + 1) = g d) ∧
        ∀ d, (z d : ℚ) = g d - g (D₁.edge d))
    (h₂ : ∀ z : D₂.Dart → ℤ, (∀ d, z (D₂.edge d) = -z d) → (∀ c, ∑ i : ZMod 4, z (c, i) = 0) →
      ∃ g : D₂.Dart → ℚ, (∀ d, g ((D₂.edge d).1, (D₂.edge d).2 + 1) = g d) ∧
        ∀ d, (z d : ℚ) = g d - g (D₂.edge d))
    (z : Fin (D₁.numCrossings + D₂.numCrossings) × ZMod 4 → ℤ)
    (hz : ∀ d, z (connectSumArcs a b d) = -z d) (hc : ∀ c, ∑ i : ZMod 4, z (c, i) = 0) :
    ∃ g : Fin (D₁.numCrossings + D₂.numCrossings) × ZMod 4 → ℚ,
      (∀ d, g ((connectSumArcs a b d).1, (connectSumArcs a b d).2 + 1) = g d) ∧
        ∀ d, (z d : ℚ) = g d - g (connectSumArcs a b d) := by
  obtain ⟨g, hg, hzg⟩ := exists_potential_connectSumEdge a b h₁ h₂ (fun x => z (sumDart D₁ D₂ x))
    (fun x => by rw [← connectSumArcs_sumDart]; exact hz _)
    (fun c => hc (Fin.castAdd D₂.numCrossings c)) (fun c => hc (Fin.natAdd D₁.numCrossings c))
  have hrot : ∀ y : D₁.Dart ⊕ D₂.Dart,
      (sumDart D₁ D₂).symm ((sumDart D₁ D₂ y).1, (sumDart D₁ D₂ y).2 + 1) =
        Sum.map (fun d : D₁.Dart => (d.1, d.2 + 1)) (fun d : D₂.Dart => (d.1, d.2 + 1)) y :=
    fun y => by
      rw [sumDart_symm_add]
      exact congrArg _ ((sumDart D₁ D₂).symm_apply_apply y)
  refine ⟨fun d => g ((sumDart D₁ D₂).symm d), fun d => ?_, fun d => ?_⟩
  · obtain ⟨x, rfl⟩ := (sumDart D₁ D₂).surjective d
    beta_reduce
    rw [connectSumArcs_sumDart, hrot, Equiv.symm_apply_apply]
    exact hg x
  · obtain ⟨x, rfl⟩ := (sumDart D₁ D₂).surjective d
    beta_reduce
    rw [connectSumArcs_sumDart, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    exact hzg x

/-- **Euler's formula for a connected sum.**  If the arcs of two codes satisfy Euler's formula
for the sphere, so do the arcs of their connected sum along any two arcs. -/
theorem faceCount_connectSumArcs (a : D₁.Dart) (b : D₂.Dart)
    (h₁ : faceCount D₁.edge D₁.edge_edge = D₁.numCrossings + 2 * pieceCount D₁.edge)
    (h₂ : faceCount D₂.edge D₂.edge_edge = D₂.numCrossings + 2 * pieceCount D₂.edge) :
    faceCount (connectSumArcs a b) (connectSumArcs_connectSumArcs a b) =
      D₁.numCrossings + D₂.numCrossings + 2 * pieceCount (connectSumArcs a b) :=
  faceCount_eq_of_flows _ _ (connectSumArcs_ne a b) fun z hz hc =>
    exists_potential_connectSumArcs a b
      (exists_flow_potential D₁.edge D₁.edge_edge D₁.edge_ne h₁)
      (exists_flow_potential D₂.edge D₂.edge_edge D₂.edge_ne h₂) z hz hc

end PD

end Diagram
