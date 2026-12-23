/-
The straight map of a piece, lifted to hyperbolic space.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.ConedLift
import Canon.Lemmas.LowDimensionalTopology.Tower.PieceLift
import Canon.Lemmas.LowDimensionalTopology.Tower.TruncatedCarrier

/-!
# The straight map of a piece, lifted

The simplices off the cone vertices lift to hyperbolic space and their straight maps change with
the lifts.  So, carried back by a homotopy inverse of the piece, they make one map of hyperbolic
space into the slice that commutes with the group and lies over the straight map.

## Main results

* `LowDimensionalTopology.Tower.IsConedLift.exists_lift`: the lift.
-/

open Hyperbolic Hyperbolic.UpperHalfSpace Manifold3.Straighten Set AbstractSimplicialComplex
open scoped MatrixGroups

noncomputable section

namespace LowDimensionalTopology.Tower

universe u

variable {X : Type u} [TopologicalSpace X] {S : CompleteStructure X} {k : ℕ}
  {C : CuspSystem S k} {q₀ : UpperHalfSpace} {R : ℝ} {n : ℕ}
  {K : AbstractSimplicialComplex (Fin n)} {A : Finset (Fin n)} {a : Fin k → Fin n}
  {j : (Fin n → ℝ) → X} {σ : Finset (Fin n) → (Fin n → ℝ) → UpperHalfSpace}
  {z : Finset (Fin n) → Fin n → Fin 4 → ℝ} {Cl : Set (Fin 4 → ℝ)} {q : Set S.Γ → Fin 4 → ℝ}

/-- **The straight map lifts to a map that commutes with the group.**  `ψ` lifts the straight map
`Φ` of the truncation simplex by simplex and `i` is inverse to the piece up to homotopy. -/
theorem IsConedLift.exists_lift (hl : IsConedLift C q₀ R K A a j σ z)
    (h : IsDeveloped (lorentzRep.comp S.Γ.subtype) (distanceForm S.Γ q₀) timeForm futureCone Cl q)
    [Fintype (ChainOrbit (labels (distanceForm S.Γ q₀) '' Cl))] {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) 1)
    {Φ : (Fin n → ℝ) → ChainOrbit (labels (distanceForm S.Γ q₀) '' Cl) → ℝ}
    {ψ : Finset (Fin n) → (Fin n → ℝ) → Fin 4 → ℝ}
    (hψ : ∀ s ∈ K.faces, ContinuousOn (ψ s) (closedFace s ∩ truncation K A c) ∧
      ∀ x ∈ closedFace s ∩ truncation K A c,
        ψ s x ∈ truncatedRegion (distanceForm S.Γ q₀) timeForm Cl q ∧
        developedPoint (distanceForm S.Γ q₀) timeForm Cl q (ψ s x) = Φ x ∧
        ∀ v ∈ A, x v = c → starWeight (distanceForm S.Γ q₀) timeForm Cl q
          (labels (distanceForm S.Γ q₀) (z s v)) (ψ s x) = 1 / 2)
    (hψglue : ∀ s ∈ K.faces, ∀ u ⊆ s, u.Nonempty → ∀ g : S.Γ,
      (∀ v ∈ u, z s v = lorentzRep g.1 (z u v)) → ∀ x ∈ closedFace u ∩ truncation K A c,
        ψ s x = actOnSlice (lorentzRep.comp S.Γ.subtype) timeForm g (ψ u x))
    (jP : C(↥(K.stdRealization ∩ {x | ∀ v ∈ A, x v = 0}), X)) (hjP : ∀ x, jP x = j x.1)
    (i : C(X, ↥(K.stdRealization ∩ {x | ∀ v ∈ A, x v = 0})))
    (hji : (ContinuousMap.id X).Homotopic (jP.comp i)) :
    ∃ lift : C(UpperHalfSpace, coneSlice timeForm futureCone),
      (∀ (γ : S.Γ) x, (lift (γ.1 x)).1 =
        actOnSlice (lorentzRep.comp S.Γ.subtype) timeForm γ (lift x).1) ∧
      ∀ x, developedPoint (distanceForm S.Γ q₀) timeForm Cl q (lift x).1 =
        Φ (i (S.proj x)).1 := by
  classical
  let ι := {s : Finset (Fin n) // s ∈ K.faces ∧ Disjoint s A}
  have hmem : ∀ (s : ι) (x : ((↑) : ↥(K.stdRealization ∩ {x | ∀ v ∈ A, x v = 0}) →
      Fin n → ℝ) ⁻¹' closedFace s.1),
      x.1.1 ∈ closedFace s.1 ∩ truncation K A c :=
    fun s x => ⟨x.2, x.1.2.1, fun v hv => (x.1.2.2 v hv).trans_le hc.1.le⟩
  have hcont : ∀ g : S.Γ, ContinuousOn (actOnSlice (lorentzRep.comp S.Γ.subtype) timeForm g)
      (truncatedRegion (distanceForm S.Γ q₀) timeForm Cl q) := fun g =>
    continuousOn_iff_continuous_domRestrict.2 (continuous_subtype_val.comp (h.continuous_act g))
  have hcov : ∀ x : ↥(K.stdRealization ∩ {x | ∀ v ∈ A, x v = 0}),
      ∃ s : ι, (x : Fin n → ℝ) ∈ closedFace s.1 := fun x => by
    obtain ⟨F, hF, hxF⟩ := mem_iUnion₂.1 x.2.1
    have hzero : ∀ v ∉ F \ A, x.1 v = 0 := fun v hv => by
      by_cases hvA : v ∈ A
      · exact x.2.2 v hvA
      · exact hxF.2 v fun hvF => hv (Finset.mem_sdiff.2 ⟨hvF, hvA⟩)
    have hne : (F \ A).Nonempty := by
      by_contra hempty
      have h0 := Finset.sum_eq_zero (s := Finset.univ) fun v _ =>
        hzero v fun hv => hempty ⟨v, hv⟩
      linarith [hxF.1.2]
    exact ⟨⟨F \ A, (K.isRelLowerSet_faces hF).2 Finset.sdiff_subset hne,
      Finset.sdiff_disjoint⟩, hxF.1, hzero⟩
  obtain ⟨L, hLR, hLg, hLe⟩ := exists_equivariantLift S
    (actOnSlice (lorentzRep.comp S.Γ.subtype) timeForm)
    (fun g x hx => h.act_mem_truncatedRegion g hx)
    (fun g g' x hx => h.act_mul hx.1 g g') hcont jP i hji (ι := ι)
    (Q := fun s => Subtype.val ⁻¹' closedFace s.1)
    (fun s => (isClosed_closedFace s.1).preimage continuous_subtype_val) hcov
    (fun s => ⟨fun x => σ s.1 x.1.1, (hl.continuousOn_section s.1 s.2.1 s.2.2).comp_continuous
      (continuous_subtype_val.comp continuous_subtype_val) fun x => x.2⟩)
    (fun s x => (hl.proj_section s.1 s.2.1 s.2.2 x.1.1 x.2).trans (hjP x.1).symm)
    (fun s => ⟨fun x => ψ s.1 x.1.1, (hψ s.1 s.2.1).1.comp_continuous
      (continuous_subtype_val.comp continuous_subtype_val) (hmem s)⟩)
    (fun s x => ((hψ s.1 s.2.1).2 _ (hmem s x)).1) (fun s t x hs ht g hg => by
      have hxu : x.1 ∈ closedFace (s.1 ∩ t.1) := ⟨hs.1, fun v hv => by
        by_cases hvs : v ∈ s.1
        · exact ht.2 v fun hvt => hv (Finset.mem_inter.2 ⟨hvs, hvt⟩)
        · exact hs.2 v hvs⟩
      have hxm : x.1 ∈ closedFace (s.1 ∩ t.1) ∩ truncation K A c :=
        ⟨hxu, (hmem s ⟨x, hs⟩).2⟩
      have hne : (s.1 ∩ t.1).Nonempty := by
        by_contra hempty
        have h0 := Finset.sum_eq_zero (s := Finset.univ) fun v _ =>
          hxu.2 v fun hv => hempty ⟨v, hv⟩
        linarith [hxu.1.2]
      have hsu := hl.apply_section s.2.1 t.2.1 s.2.2 t.2.2 Finset.inter_subset_left
        Finset.inter_subset_right hxu hg
      obtain ⟨g', hg'⟩ := hl.glue t.1 t.2.1 _ Finset.inter_subset_right hne
      show ψ s.1 x.1 = actOnSlice _ timeForm g (ψ t.1 x.1)
      rw [hψglue t.1 t.2.1 _ Finset.inter_subset_right hne g' hg' x.1 hxm,
        hψglue s.1 s.2.1 _ Finset.inter_subset_left hne (g * g') (fun v hv => by
          rw [hsu v hv, hg' v hv, Subgroup.coe_mul, map_mul]
          rfl) x.1 hxm]
      exact h.act_mul ((hψ _ ((K.isRelLowerSet_faces s.2.1).2 Finset.inter_subset_left hne)).2
        _ hxm).1.1 g g')
  refine ⟨⟨fun p => ⟨L p, h.mem_future_of_mem_truncatedRegion (hLR p), h.time_eq _ (hLR p).1⟩,
    L.continuous.subtype_mk _⟩, fun γ p => hLg γ p, fun p => ?_⟩
  obtain ⟨s, hs, g, he⟩ := hLe p
  obtain ⟨hreg, hdev, -⟩ := (hψ s.1 s.2.1).2 _ (hmem s ⟨_, hs⟩)
  show developedPoint _ timeForm Cl q (L p) = _
  rw [he]
  exact (h.developedPoint_act hreg.1 g).trans hdev

end LowDimensionalTopology.Tower

end
