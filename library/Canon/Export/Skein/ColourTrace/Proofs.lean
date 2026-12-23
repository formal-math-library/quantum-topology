/-
The quantum trace on coloured simple diagrams.
-/
import Canon.Bridge.Proofs.Export.Skein.ColourSigning
import Canon.Bridge.Proofs.Export.Skein.ColourTraceTransport
import Canon.Bridge.Proofs.Export.Skein.SimpleDiagramClass
import Canon.Bridge.Proofs.Export.Skein.SlidShift
import Canon.Bridge.Proofs.Export.Skein.TriangleModel
import Canon.Export.Skein.ColourTrace.Statements

/-!
# Proof of the theorem on the quantum trace of coloured simple diagrams
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Export

open Canon.MarkedSurface Canon.MarkedSurface.ShiftBoxes

/-- The negative places on a side as a set and as a filtered range. -/
lemma ncard_setOf_lt_and (n : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    {p | p < n ∧ P p}.ncard = ((Finset.range n).filter P).card := by
  rw [show {p | p < n ∧ P p} = ↑((Finset.range n).filter P) by ext p; simp, Set.ncard_coe_finset]

/-- **The quantum trace on coloured simple diagrams.**

Route: a model of the marked surface with a triangulation carried onto the given one; the quantum
trace of the model, whose values on lifts of diagrams with a normal colour have this leading term
and exponents; shifts, normal position, colourings and signings read through the model; the class
of the tangle of a simple diagram is a power of the parameter times that of a lift of its diagram.
-/
theorem exists_colourTrace_proved
    {S : Type*} [TopologicalSpace S] [T2Space S]
    [SecondCountableTopology S] [CompactSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
    [IsManifold (𝓡∂ 2) ∞ S] (U : TopologicalSpace.Opens S)
    (MS : Skein.MarkedSurface S (U : Set S)ᶜ) {F E : Type*} [Fintype F] [Fintype E]
    (Δ : Surface.IdealTriangulation U F E)
    (hΔ : Skein.MullerSkein.IsTriangulation MS.orientation Δ)
    (k : Type*) [CommRing k] (v : kˣ) :
    haveI : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2) := ⟨finrank_euclideanSpace_fin⟩
    ∃ μ : Skein.MullerSkein MS.orientation ((U : Set S)ᶜ) k (v ^ 2) →ₐ[k]
        Skein.ChekhovFock k v Δ.side,
      Function.Injective μ ∧ (∀ x, μ x ∈ Skein.ChekhovFock.balanced v Δ.side) ∧
      (∀ e x, Skein.MullerSkein.IsEdgeClass MS.orientation v Δ e x → ∃ z : ℤ,
        μ x = ((v ^ z : kˣ) : k) •
          Skein.ChekhovFock.monomial v Δ.side (shiftedEdgeExponent Δ e)) ∧
      ∀ (T : Skein.MarkedTangle (𝓡∂ 2) ((U : Set S)ᶜ)) (n : ℕ) (loop : Fin n → Bool)
        (x : Fin n → ℝ → S), IsSimpleDiagramTangle T loop x →
        (∃ y col, IsBoundaryShift Δ loop x y ∧ IsNormalColouring Δ loop y col) ∧
        ∀ y col, IsBoundaryShift Δ loop x y → IsNormalColouring Δ loop y col →
          ∃ r : (E → ℤ) →₀ k,
            μ (Skein.MullerSkein.mk MS.orientation ((U : Set S)ᶜ) k (v ^ 2) T) =
              r.sum (fun a z => z • Skein.ChekhovFock.monomial v Δ.side a) ∧
            (∃ z : ℤ, r (fun e => (col e : ℤ)) = ((v ^ z : kˣ) : k)) ∧
            (∀ a, r a ≠ 0 → (∀ e, a e ≤ col e) ∧
              ∃ (N : F → Fin 3 → ℕ → Prop) (m : E → ℕ),
                IsDominatedColourSigning Δ.side col N ∧ IsPositiveOnBoundary Δ.side col N ∧
                (∀ f j, m (Δ.side f j) = {p | p < col (Δ.side f j) ∧ N f j p}.ncard) ∧
                a = fun e => (col e : ℤ) - 2 * m e) ∧
            ∀ (R : Type*) [CommRing R] [CharZero R] (ψ : k →+* R), ψ v = 1 →
              ∀ (N : F → Fin 3 → ℕ → Prop) (m : E → ℕ), IsColourSigning Δ.side col N →
                IsPositiveOnBoundary Δ.side col N →
                (∀ f j, m (Δ.side f j) = {p | p < col (Δ.side f j) ∧ N f j p}.ncard) →
                ψ (r fun e => (col e : ℤ) - 2 * m e) ≠ 0 := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2) := ⟨finrank_euclideanSpace_fin⟩
  classical
  obtain ⟨M, hM, Φ, Δ₀, hj, hid, T₀, eE, eF, B, μ, -, himg, hside₀, hface₀, hside, hface, hedge,
    hμ, hbal, hclass, hlift⟩ := exists_colourTrace_transport MS Δ hΔ v
  have hmodel : IsTriangleModel T₀ Δ Φ.toHomeomorph eE eF :=
    { image_eq := himg
      face_eq := fun f p h => by
        rw [hface, Δ₀.markedFace_of_mem _ h]
        exact hface₀ _ _
      side_eq := hside
      edge_eq := fun i => by
        rw [hedge, image_image]
        ext s
        constructor
        · rintro ⟨_, ⟨f, j, x, hs, hx, rfl⟩, rfl⟩
          exact ⟨Δ.faceMap f x, ⟨f, j, x, hside₀ ▸ hs, hx, rfl⟩, (hface₀ f x).symm⟩
        · rintro ⟨_, ⟨f, j, x, hs, hx, rfl⟩, rfl⟩
          exact ⟨Δ₀.faceMap f x, ⟨f, j, x, hside₀.symm ▸ hs, hx, rfl⟩, hface₀ f x⟩ }
  refine ⟨μ, hμ, hbal, fun e x hx => ?_, fun T n loop x hT => ?_⟩
  · obtain ⟨z, hz⟩ := hclass e x hx
    exact ⟨z, hz⟩
  have hb := MS.subset_boundary
  obtain ⟨D, rfl, rfl, hD⟩ := hT.exists_curves
  obtain ⟨hd, z₀, hz₀⟩ :=
    hT.exists_eq_smul_liftValue hD hb hM Φ himg MS.orientation hj hid v
  have hirr := isIrreducible_pulledDiagram Φ himg hb hD
  set D₀ := pulledDiagram Φ himg hb hD
  refine ⟨?_, fun y col hy hcol => ?_⟩
  · obtain ⟨x, hx, hdx, hfx⟩ := exists_isShiftedCurve_hasFaceArcs (T := T₀) B hirr
    obtain ⟨y, hy, -, hpre⟩ := hmodel.isBoundaryShift (loop := fun i => (D i).loop)
      (g := fun i => (D i).toFun) hx hdx fun i hi => (D i).2.2.2.2.2.1 hi
    exact ⟨y, _, hy, (hmodel.hasFaceArcs_iff _).1 (hpre.symm ▸ hfx), fun e => rfl⟩
  obtain ⟨hnorm, hnum⟩ := hcol
  obtain ⟨hsc, hdis, hX⟩ := hmodel.isShiftedCurve hy
  obtain ⟨c, hc⟩ : ∃ c, B.HasNormalColour T₀ D₀ c := exists_hasNormalColour hirr
  have hsum : ∀ i, T₀.gluing.edgeSum (fun l => (c l : ℤ)) i = col (eE i) := fun i => by
    let : TopologicalSpace (FreeGroup (Fin T₀.numEdges)) := ⊥
    have : DiscreteTopology (FreeGroup (Fin T₀.numEdges)) := ⟨rfl⟩
    have h := edgeSum_eq_ncard hM hirr hc hsc hdis
      (hX.symm ▸ (hmodel.hasFaceArcs_iff _).2 hnorm :) i
    rw [h, ← hnum, ← hmodel.preimage_inter_inner _ i, ← hX]
    rfl
  have hcd := hc.isCornerData
  obtain ⟨hlead, hexp, hsign⟩ := hlift D₀ hd c hc
  set n₀ : E → ℤ := fun e => T₀.gluing.edgeSum (fun l => (c l : ℤ)) (eE.symm e)
  have hn : n₀ = fun e => (col e : ℤ) := funext fun e => by
    simp only [n₀, hsum, Equiv.apply_symm_apply]
  set b := Skein.QuantumTorus.basis v (Surface.edgeForm Δ.side)
  set r₀ := b.repr (μ (Skein.MullerSkein.map hj k (v ^ 2) (Skein.MullerSkein.map hid k (v ^ 2)
    (liftValue hM (Manifold.Orientation.ofOther M.orientation) v hd.flatLink))))
  have hr : ∀ a, b.repr (μ (Skein.MullerSkein.mk MS.orientation ((U : Set S)ᶜ) k (v ^ 2) T)) a =
      ((v ^ z₀ : kˣ) : k) * r₀ a := fun a => by
    rw [hz₀, map_smul, map_smul, Finsupp.smul_apply, smul_eq_mul]
  refine ⟨b.repr (μ (Skein.MullerSkein.mk MS.orientation ((U : Set S)ᶜ) k (v ^ 2) T)), ?_, ?_,
    fun a ha => ?_, fun R _ _ ψ hψ N m hN hP hm => ?_⟩
  · conv_lhs => rw [← b.linearCombination_repr
      (μ (Skein.MullerSkein.mk MS.orientation ((U : Set S)ᶜ) k (v ^ 2) T))]
    rw [Finsupp.linearCombination_apply]
    refine Finsupp.sum_congr fun a _ => ?_
    rw [Skein.ChekhovFock.monomial_eq_e, ← Skein.QuantumTorus.basis_apply]
  · obtain ⟨z, hz⟩ := hlead 1 (.inl rfl)
    refine ⟨z₀ + z, ?_⟩
    simp only [Units.val_one, one_mul, hn] at hz
    rw [hr, hz, ← Units.val_mul, ← zpow_add]
  · rw [hr] at ha
    obtain ⟨hle, K, K', m, ⟨hK, hchain⟩, hm, rfl⟩ := hexp a (right_ne_zero_of_mul ha)
    have hKN := isDominatedColourSigning_of_isDominatedSigning hside hcd hsum hK hchain
    rw [hn] at hle ⊢
    refine ⟨hle, fun f j => K (eF.symm f, j), fun e => m (eE.symm e),
      hKN.1, hKN.2, fun f j => ?_, rfl⟩
    obtain ⟨f, rfl⟩ := eF.surjective f
    rw [ncard_setOf_lt_and, col_side_eq_sideCount hside hcd hsum, ← hside]
    simpa using hm (f, j)
  · have hu : Units.map (ψ : k →* R) v = 1 := Units.ext hψ
    have hK := isSigning_of_isColourSigning hside hcd hsum hN hP
    have h := hsign R ψ hu _ (m ∘ eE) hK fun a => by
      show m (eE (T₀.gluing.side a.1 a.2)) = _
      rw [hside, hm, col_side_eq_sideCount hside hcd hsum, ncard_setOf_lt_and]
    have hv : ψ ((v ^ z₀ : kˣ) : k) = 1 := by
      have := congrArg Units.val (map_zpow (Units.map (ψ : k →* R)) v z₀)
      rw [hu, one_zpow, Units.val_one] at this
      exact this
    rw [hr, map_mul, hv, one_mul]
    simpa only [hn, Function.comp_apply, Equiv.apply_symm_apply] using h

end Export

end
