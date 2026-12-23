/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.DefectTQFT.TrivialRT.Gauge.StateSum
import Canon.Lemmas.DefectTQFT.TrivialRT.Inv.BaseValue
import Canon.Lemmas.DefectTQFT.TrivialRT.Inv.Carried
import Canon.Lemmas.DefectTQFT.TrivialRT.Inv.NetCongr

/-!
# A decorated bordism carried by itself

With the vertices as their own carriers the values that a decorated bordism carries are its state
sums.

## Main results

* `DefectTQFT.netValue_bordismEnds`: the value of a decoration is its state sum;
* `DefectTQFT.isCarriedNet_self`: the bordism carries the state sum;
* `DefectTQFT.IsCarriedNet.exists_decoration`: it carries nothing else.
-/

universe u

open Finset

noncomputable section

namespace DefectTQFT

open StratifiedComplex

variable {k : Type u} [Field k]

namespace StratifiedComplex

variable {n : ℕ} {L : Fin (n + 1) → Type u} {K : StratifiedComplex L 0}

/-- A complex is carried by itself. -/
theorem isCarried_self (K : StratifiedComplex L 0) : K.IsCarried K fun x => {x} where
  biUnion_mem s hs := by rwa [biUnion_singleton_eq_self]
  label_eq s _ := by rw [biUnion_singleton_eq_self]
  card_le_biUnion s _ := by rw [biUnion_singleton_eq_self]

/-- The orientation of a complex is its own. -/
theorem isOrientedBy_self (K : StratifiedComplex L 0) : K.IsOrientedBy K fun x => {x} where
  connected t _ s _ s' _ hs _ hs' _ := by
    rw [biUnion_singleton_eq_self] at hs hs'
    rw [hs, hs']
  sum_hitSign t ht q hq y hy hy0 _ _ := by
    classical
    have htf : t ∈ K.faces := by
      obtain ⟨x, hx, -⟩ := ht
      exact mem_faces.2 (by rw [hx]; rfl)
    have hmem : ∀ s, s ∈ (K.finite_faces.toFinset.filter fun s =>
        s.biUnion (fun x => ({x} : Finset ℕ)) = t) ↔ s = t := fun s => by
      rw [mem_filter, biUnion_singleton_eq_self, K.finite_faces.mem_toFinset]
      exact ⟨fun h => h.2, fun h => ⟨h ▸ htf, h⟩⟩
    rw [sum_eq_single t (fun s hs hne => absurd ((hmem s).1 hs) hne)
      (fun h => absurd ((hmem t).2 rfl) h), dif_pos rfl]
    have hqv : ∀ i : Fin t.card, ∀ v,
        q (t.orderEmbOfFin rfl i) v = if v = t.orderEmbOfFin rfl i then 1 else 0 := by
      intro i v
      obtain ⟨h1, h0⟩ := hq _ (mem_vertices_of_mem htf (orderEmbOfFin_mem t rfl i))
      split_ifs with h
      · rw [h]
        simpa using h1
      · exact h0 v (by simpa using h)
    have hex : ∃ c : Fin t.card → ℝ,
        (∀ i, 0 < c i) ∧ ∑ i, c i • q (t.orderEmbOfFin rfl i) = y := by
      refine ⟨fun i => y (t.orderEmbOfFin rfl i), fun i => ?_, funext fun v => ?_⟩
      · refine lt_of_le_of_ne (hy0 _) (Ne.symm ?_)
        exact (hy _).2 (orderEmbOfFin_mem t rfl i)
      · simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hqv, mul_ite, mul_one,
          mul_zero]
        by_cases hv : v ∈ t
        · obtain ⟨j, rfl⟩ : ∃ j, t.orderEmbOfFin rfl j = v :=
            Set.mem_range.1 (by rw [range_orderEmbOfFin]; exact hv)
          rw [sum_eq_single j (fun i _ hij => if_neg fun h => hij
            ((t.orderEmbOfFin rfl).injective h).symm) (fun h => absurd (mem_univ j) h), if_pos rfl]
        · rw [sum_eq_zero fun i _ => if_neg fun h => hv
            (by rw [h]; exact orderEmbOfFin_mem t rfl i)]
          by_contra h
          exact hv ((hy v).1 (Ne.symm h))
    have hdet : frameDet t rfl (fun i => q (t.orderEmbOfFin rfl i)) = 1 := by
      rw [frameDet, show Matrix.of (fun i j => q (t.orderEmbOfFin rfl i) (t.orderEmbOfFin rfl j))
        = (1 : Matrix (Fin t.card) (Fin t.card) ℝ) from Matrix.ext fun i j => ?_, Matrix.det_one]
      rw [Matrix.of_apply, hqv, Matrix.one_apply]
      exact if_congr ⟨fun h => ((t.orderEmbOfFin rfl).injective h).symm, fun h => h ▸ rfl⟩ rfl rfl
    rw [hitSign, if_pos hex, hdet, sign_one]
    simp

end StratifiedComplex

variable {M N : DefectObj (trivialRTData k)} {W : Prebordism M N}
  {μ : ObjectMarking M.complex} {ν : ObjectMarking N.complex} (hW : W.IsDecorated)
  (hfac : W.complex.HasFacets
    ((·.image W.inMap) '' M.complex.faces ∪ (·.image W.outMap) '' N.complex.faces))
  {a : ObjectColouring M.complex} {b : ObjectColouring N.complex}

include hW hfac

/-- The value of a decorated bordism is its state sum. -/
theorem netValue_bordismEnds (d : Decoration W.complex W.inMap W.outMap μ ν) :
    GraphChoices.netValue d.1 (bordismEnds W μ ν a b) = d.1.stateSum W.inMap W.outMap a b :=
  netValue_eq_stateSum (fun _ => mem_bordismEnds_faces hfac) hW.injOn_in
    hW.injOn_out hW.label_in hW.label_out (fun _ hs _ ht => image_inMap_ne_image_outMap hW hs ht)
    hW.frontier (bordismEnds_letter_in μ ν hW) (bordismEnds_letter_out μ ν hW) d.1
    d.turn_isSymmetry (fun p _ => bordismEnds_point_in μ ν hW p)
    (fun p _ => bordismEnds_point_out μ ν hW p) (hW.isContractedOnce d.1)

omit hW in
/-- The data of the ends pulled back along the identity. -/
theorem pullback_bordismEnds_id :
    (bordismEnds W μ ν a b).pullback W.complex (fun x => {x}) id = bordismEnds W μ ν a b := by
  have hf : (faceFinset W.complex).filter (fun s => s ∈ (bordismEnds W μ ν a b).faces) =
      (bordismEnds W μ ν a b).faces := by
    ext s
    rw [mem_filter]
    exact and_iff_right_of_imp fun h =>
      mem_faceFinset.2 (hfac.subset ((mem_bordismEnds_faces hfac).1 h))
  simp only [NetEnds.pullback, biUnion_singleton_eq_self, sum_singleton, id_eq, if_pos]
  rw [hf]

/-- A decorated bordism is carried by itself with the value of its state sum. -/
theorem isCarriedNet_self (d : Decoration W.complex W.inMap W.outMap μ ν) :
    IsCarriedNet W.complex (bordismEnds W μ ν a b) (fun x => {x})
      (d.1.stateSum W.inMap W.outMap a b) W.complex where
  isCarried := isCarried_self _
  isOrientedBy := isOrientedBy_self _
  hasFacets := by
    rw [pullback_bordismEnds_id hfac]
    rw [show ((bordismEnds W μ ν a b).faces : Set (Finset ℕ)) =
      (·.image W.inMap) '' M.complex.faces ∪ (·.image W.outMap) '' N.complex.faces from
        Set.ext fun s => mem_bordismEnds_faces hfac]
    exact hfac
  exists_segments := ⟨id, fun ε hε hc =>
    ⟨hfac.subset ((mem_bordismEnds_faces hfac).1 hε), hc, biUnion_singleton_eq_self⟩⟩
  exists_value := by
    refine ⟨d.1, ?_, fun anc hanc g hg => ?_⟩
    · rw [pullback_bordismEnds_id hfac]
      exact isFitting_bordismEnds hW hfac d
    let d' : Decoration W.complex W.inMap W.outMap μ ν :=
      ⟨(d.1.1, d.1.2.1, anc, d.1.2.2.2), d.2.1, hanc, d.2.2.2⟩
    have hid := pullback_bordismEnds_id (μ := μ) (ν := ν) (a := a) (b := b) hfac
    set E := bordismEnds W μ ν a b
    have h1 : d'.1.netValue (E.pullback W.complex (fun x => {x}) g) = d'.1.netValue E := by
      refine GraphChoices.netValue_congr (K := W.complex) d'.1
        ((congrArg NetEnds.faces hid :)) (fun σ s hs hc => ?_) fun _ v _ _ =>
          congrFun (congrArg NetEnds.point hid :) v
      have hgs : g s = s := by simpa using (hg s hs hc).2.2
      simp only [NetEnds.pullback, biUnion_singleton_eq_self, hgs, if_pos]
    have h2 : d'.1.netValue E = d.1.stateSum W.inMap W.outMap a b :=
      (netValue_bordismEnds hW hfac d').trans (congrFun (congrFun
        (Decoration.stateSum_eq hW d' d) a) b)
    exact h1.trans h2

/-- A value carried by a bordism itself is a state sum. -/
theorem IsCarriedNet.exists_decoration {v : k}
    (h : IsCarriedNet W.complex (bordismEnds W μ ν a b) (fun x => {x}) v W.complex) :
    ∃ d : Decoration W.complex W.inMap W.outMap μ ν,
      d.1.stateSum W.inMap W.outMap a b = v := by
  obtain ⟨c, hc, hval⟩ := h.exists_value
  rw [pullback_bordismEnds_id hfac] at hc
  obtain ⟨d, rfl⟩ := exists_decoration_of_isFitting hW hfac hc
  refine ⟨d, ?_⟩
  rw [← netValue_bordismEnds hW hfac d,
    ← hval d.anchor d.anchor_mem id fun ε hε hc2 =>
      ⟨hfac.subset ((mem_bordismEnds_faces hfac).1 hε), hc2, biUnion_singleton_eq_self⟩,
    pullback_bordismEnds_id hfac]
  rfl

end DefectTQFT

end
