/-
The straight map of a coned piece with its lifts.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.LevelLift
import Canon.Diagram.MoveBound.Proofs.Tower.PieceConed
import Canon.Diagram.MoveBound.Proofs.Tower.PieceLabels
import Canon.Diagram.MoveBound.Proofs.Tower.PieceStraight

/-!
# The straight map of a coned piece

A coned piece with bounded labels goes by a straight map with boundedly many pieces into the
truncated model.  The map is covered by one map of hyperbolic space that commutes with the group,
and over a lift of a plane in a part to a horoball it has a lift at the level of that cusp.

## Main results

* `LowDimensionalTopology.Tower.IsConedPiece.exists_carrier`
-/

open Hyperbolic Hyperbolic.UpperHalfSpace Manifold3.Straighten Set
  AbstractSimplicialComplex Diagram
open scoped MatrixGroups

noncomputable section

namespace LowDimensionalTopology.Tower

universe u

variable {X : Type u} [TopologicalSpace X] {S : CompleteStructure X} {k : ℕ}
  {C : CuspSystem S k} {q₀ : UpperHalfSpace} {R : ℝ} {n : ℕ}
  {Q : Set (EuclideanSpace ℝ (Fin 3))} {T : Finset (Finset (EuclideanSpace ℝ (Fin 3)))}
  {jQ : C(↥Q, X)} {comp : Fin k → Set (EuclideanSpace ℝ (Fin 3))}
  {K : AbstractSimplicialComplex (Fin n)} {A : Finset (Fin n)}
  {vtx : Fin n → EuclideanSpace ℝ (Fin 3)} {a : Fin k → Fin n}
  {bary : EuclideanSpace ℝ (Fin 3) → Fin n → ℝ} {j : (Fin n → ℝ) → X}
  {σ : Finset (Fin n) → (Fin n → ℝ) → UpperHalfSpace}
  {z : Finset (Fin n) → Fin n → Fin 4 → ℝ} {Cl : Set (Fin 4 → ℝ)} {q : Set S.Γ → Fin 4 → ℝ}

/-- **The straight map of a coned piece.** -/
theorem IsConedPiece.exists_carrier (hp : IsConedPiece C q₀ R Q T jQ comp K A vtx a bary j σ z)
    (hg : ∀ c, ∃ g ∈ labels (distanceForm S.Γ q₀) (cuspVector (C.g c)), dist (g.1 q₀) q₀ ≤ R)
    (h : IsDeveloped (lorentzRep.comp S.Γ.subtype) (distanceForm S.Γ q₀) timeForm futureCone Cl q)
    (hne : Cl.Nonempty)
    (hall : ∀ c, (timeForm (cuspVector (C.g c)))⁻¹ • cuspVector (C.g c) ∈ Cl)
    [Fintype (ChainOrbit (labels (distanceForm S.Γ q₀) '' Cl))] {N : ℕ} (Fn : Finset S.Γ)
    (hFn : Fn.card ≤ N) (hcount : ∀ γ : S.Γ, dist (γ.1 q₀) q₀ ≤ 4 * R → γ ∈ Fn)
    (i : C(X, ↥Q)) (hji : (ContinuousMap.id X).Homotopic (jQ.comp i)) :
    ∃ (c : ℝ) (Φ : (Fin n → ℝ) → ChainOrbit (labels (distanceForm S.Γ q₀) '' Cl) → ℝ),
      c ∈ Ioo (0 : ℝ) 1 ∧ ContinuousOn Φ (truncation K A c) ∧
      MapsTo Φ (truncation K A c) (truncatedModel (labels (distanceForm S.Γ q₀) '' Cl)) ∧
      HasPiecesOn (iteratedExp 10 (n + N +
        Fintype.card (ChainOrbit (labels (distanceForm S.Γ q₀) '' Cl)) + 8)) Φ (truncation K A c) ∧
      (∃ lift : C(UpperHalfSpace, coneSlice timeForm futureCone),
        (∀ (γ : S.Γ) x, (lift (γ.1 x)).1 =
          actOnSlice (lorentzRep.comp S.Γ.subtype) timeForm γ (lift x).1) ∧
        ∀ x, developedPoint (distanceForm S.Γ q₀) timeForm Cl q (lift x).1 =
          Φ (bary (i (S.proj x)).1)) ∧
      ∀ (b : Fin k) (e : C(ℂ, EuclideanSpace ℝ (Fin 3))) (he : ∀ w, e w ∈ Q),
        (∀ w, e w ∈ comp b) → ∀ Lt : C(ℂ, UpperHalfSpace),
        (∀ w, S.proj (Lt w) = jQ ⟨e w, he w⟩) → ∀ δ : S.Γ,
        (∀ w, Lt w ∈ δ.1 '' highPart (C.g b) 1) →
        ∃ L : C(ℂ, Fin 4 → ℝ),
          (∀ w, (L w ∈ Cl ∧ L w ∈ futureCone) ∧ starWeight (distanceForm S.Γ q₀) timeForm Cl q
            (labels (distanceForm S.Γ q₀) (lorentzRep δ.1 (cuspVector (C.g b)))) (L w) = 1 / 2) ∧
          (∀ w, developedPoint (distanceForm S.Γ q₀) timeForm Cl q (L w) =
            Φ (c • Pi.single (a b) (1 : ℝ) + (1 - c) • bary (e w))) ∧
          ∀ v w (γ : S.Γ), e w = e v → Lt w = γ.1 (Lt v) →
            L w = actOnSlice (lorentzRep.comp S.Γ.subtype) timeForm γ (L v) := by
  classical
  have hl := hp.lift
  -- the cusps are in the model
  have hcusp : ∀ c (δ : S.Γ), (timeForm (lorentzRep δ.1 (cuspVector (C.g c))))⁻¹ •
      lorentzRep δ.1 (cuspVector (C.g c)) ∈ Cl := fun c δ => by
    have hm := h.act_mem δ _ (hall c)
    have ht : timeForm (cuspVector (C.g c)) ≠ 0 := fun h0 => by
      have := h.time_eq _ (hall c)
      rw [map_smul, h0, smul_eq_mul, mul_zero] at this
      exact zero_ne_one this
    rw [map_smul, map_smul, smul_eq_mul, mul_inv, inv_inv, smul_smul,
      show timeForm (cuspVector (C.g c)) *
        (timeForm ((lorentzRep.comp S.Γ.subtype) δ (cuspVector (C.g c))))⁻¹ *
          (timeForm (cuspVector (C.g c)))⁻¹ =
        (timeForm ((lorentzRep.comp S.Γ.subtype) δ (cuspVector (C.g c))))⁻¹ by field_simp] at hm
    exact hm
  obtain ⟨c, Φ, ψ, hc, hΦc, hΦm, hΦN, hψ, hψglue⟩ := h.exists_truncatedCarrier hne K A z
    hl.card_inter_le (fun s hs u hu hune => hl.glue s hs u hu hune)
    (fun s hs v hv hvA => hl.mem_futureCone hs hv hvA)
    (fun s hs v hv hvA => hl.cusp_mem hcusp hs hv hvA) (fun _ => Fn) (fun _ _ => hFn)
    fun s hs x hx hxA γ hγ => hcount γ (hl.dist_le_of_mem_labels hg hs hx hxA hγ)
  -- the piece in coordinates
  set P₀ := K.stdRealization ∩ {x | ∀ v ∈ A, x v = 0}
  let toP : C(↥Q, P₀) := ⟨fun y => ⟨bary y.1, hp.bijOn_bary.mapsTo y.2⟩,
    (hp.continuousOn_bary.domRestrict).subtype_mk _⟩
  let jP : C(P₀, X) := ⟨fun y => j y.1, hp.continuousOn_map.domRestrict⟩
  have hjQ : jQ = jP.comp toP := ContinuousMap.ext fun y => (hp.map_bary y).symm
  obtain ⟨lift, hlγ, hlΦ⟩ := hl.exists_lift h hc hψ hψglue jP (fun _ => rfl) (toP.comp i)
    (by rw [← ContinuousMap.comp_assoc, ← hjQ]; exact hji)
  refine ⟨c, Φ, hc, hΦc, hΦm, hΦN, ⟨lift, hlγ, hlΦ⟩, fun b e he heb Lt hLt δ hδ => ?_⟩
  let em : C(ℂ, Fin n → ℝ) := ⟨fun w => bary (e w),
    hp.continuousOn_bary.comp_continuous e.continuous he⟩
  obtain ⟨L, hL, hLΦ, hLγ⟩ := hl.exists_levelLift h hc hψ hψglue b em
    (fun w => (hp.mem_comp_iff b (e w) (he w)).1 (heb w)) Lt
    (fun w => (hLt w).trans (hp.map_bary ⟨e w, he w⟩).symm) hδ
  exact ⟨L, hL, hLΦ, fun v w γ hvw => hLγ v w γ (congrArg bary hvw)⟩

end LowDimensionalTopology.Tower

end
