/-
The colour trace of a triangulated marked surface, by way of a model of the surface.
-/
import Canon.Bridge.Proofs.Export.Skein.ColourTraceModel

/-!
# The colour trace of a triangulated surface

A triangulated marked surface of any universe has a model on which diagrams, normal colourings
and lifts are defined.  The trace of the model passes to the surface: diagrams of the model are
read through the diffeomorphism, edges through their classes.

## Main results

* `Export.exists_colourTrace_transport`.
-/

noncomputable section

open scoped Manifold ContDiff

namespace Export

open Skein.MullerSkein Canon.MarkedSurface Canon.MarkedSurface.ShiftBoxes

open scoped Classical in
/-- **The colour trace of a triangulated marked surface.**  An injective map to the Chekhov–Fock
algebra with balanced values which sends each class of each edge to a power of the parameter
times the monomial of the shifted edge, and the class by lifts of each diagram of a model with a
normal colouring to an element with the colouring as greatest exponent and a power of the
parameter there, all exponents from dominated signings, and all signings present where the
parameter becomes one in characteristic zero. -/
theorem exists_colourTrace_transport {S : Type*} [TopologicalSpace S] [T2Space S]
    [SecondCountableTopology S] [CompactSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
    [IsManifold (𝓡∂ 2) ∞ S] {U : TopologicalSpace.Opens S}
    (MS : Skein.MarkedSurface S (U : Set S)ᶜ) {F E : Type*} [Fintype F] [Fintype E]
    (Δ : Surface.IdealTriangulation U F E) (hΔ : IsTriangulation MS.orientation Δ)
    {k : Type*} [CommRing k] (v : kˣ) :
    ∃ (M : Canon.MarkedSurface) (hM : M.BoundaryMarked)
      (Φ : M.carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ S)
      (Δ₀ : Surface.IdealTriangulation M.punctured F E)
      (hj : Skein.IsMarkedInclusion (Manifold.Orientation.ofOther M.orientation) MS.orientation
        (M.punctured : Set M.carrier)ᶜ (U : Set S)ᶜ Φ)
      (hid : Skein.IsMarkedInclusion (Manifold.Orientation.ofOther M.orientation)
        (Manifold.Orientation.ofOther M.orientation) (M.marked : Set M.carrier)
        (M.punctured : Set M.carrier)ᶜ id)
      (T : Canon.IdealTriangulation M) (eE : Fin T.numEdges ≃ E) (eF : Fin T.numFaces ≃ F)
      (B : ShiftBoxes M)
      (μ : Skein.MullerSkein MS.orientation ((U : Set S)ᶜ) k (v ^ 2) →ₐ[k]
        Skein.ChekhovFock k v Δ.side),
      (Manifold.Orientation.ofOther M.orientation).Preserves MS.orientation Φ ∧
      Φ '' (M.punctured : Set M.carrier) = U ∧
      Δ₀.side = Δ.side ∧ (∀ f x, Φ (Δ₀.faceMap f x) = Δ.faceMap f x) ∧
      (∀ f n, eE (T.gluing.side f n) = Δ.side (eF f) n) ∧
      (∀ f, T.face f = Δ₀.markedFace (eF f)) ∧
      (∀ i, (T.edge i).inner = Subtype.val '' Δ₀.edgeSet (eE i)) ∧
      Function.Injective μ ∧ (∀ x, μ x ∈ Skein.ChekhovFock.balanced v Δ.side) ∧
      (∀ e x, IsEdgeClass MS.orientation v Δ e x → ∃ z : ℤ,
        μ x = ((v ^ z : kˣ) : k) • Skein.ChekhovFock.monomial v Δ.side fun j =>
          (if e = j then 1 else 0) + (Set.ncard {p : (F × Fin 3) × (F × Fin 3) |
            Relation.ReflTransGen (fun a b => Surface.CornerGlued Δ.side b a) p.1 p.2 ∧
              Δ.side p.1.1 p.1.2 = e ∧ Δ.side p.2.1 (p.2.2 + 2) = j} : ℤ)) ∧
      ∀ (D : CurveDiagram M) (hD : D.IsCrossingless) c, B.HasNormalColour T D c →
        let r := (Skein.QuantumTorus.basis v (Surface.edgeForm Δ.side)).repr
          (μ (map hj k (v ^ 2) (map hid k (v ^ 2)
            (liftValue hM (Manifold.Orientation.ofOther M.orientation) v hD.flatLink))))
        let n : E → ℤ := fun e => T.gluing.edgeSum (fun l => (c l : ℤ)) (eE.symm e)
        (∀ ε : ℤˣ, (ε = 1 ∨ ∀ i, D.isArc i = false) →
          ∃ z : ℤ, r (fun e => (ε : ℤ) * n e) = ((v ^ z : kˣ) : k)) ∧
        (∀ a, r a ≠ 0 → a ≤ n ∧
          ∃ (K K' : Fin T.numFaces × Fin 3 → ℕ → Prop) (m : Fin T.numEdges → ℕ),
            (T.gluing.IsDominatedSigning c K K' ∧ ∀ l,
              Relation.ReflTransGen (IsSimplePositiveMove (Canon.TriangleGluing.sideCount c l))
                ((Finset.range (Canon.TriangleGluing.sideCount c l)).filter (K l))
                ((Finset.range (Canon.TriangleGluing.sideCount c l)).filter (K' l))) ∧
            (∀ h, m (T.gluing.side h.1 h.2) =
              ((Finset.range (Canon.TriangleGluing.sideCount c h)).filter (K h)).card) ∧
            a = fun e => n e - 2 * m (eE.symm e)) ∧
        ∀ (R' : Type*) [CommRing R'] [CharZero R'] (ψ : k →+* R'),
          Units.map (ψ : k →* R') v = 1 →
          ∀ (K : Fin T.numFaces × Fin 3 → ℕ → Prop) (m : Fin T.numEdges → ℕ),
            T.gluing.IsSigning c K →
            (∀ h, m (T.gluing.side h.1 h.2) =
              ((Finset.range (Canon.TriangleGluing.sideCount c h)).filter (K h)).card) →
            ψ (r fun e => n e - 2 * m (eE.symm e)) ≠ 0 := by
  obtain ⟨M, Φ, Δ₀, ho, himg, hM, hj, hinv, -, hside₀, hface₀⟩ :=
    exists_model_triangulation MS.orientation MS.finite MS.subset_boundary Δ
  have hΔ₀ := (isTriangulation_iff_of_diffeomorph Φ hj hinv ho himg hside₀ hface₀).2 hΔ
  obtain ⟨o', ho', hs⟩ := hΔ₀.2.2.2.1
  obtain ⟨T, eE, eF, hside, hface, hedge⟩ := Δ₀.exists_other ho' hs
  have hsideΔ : ∀ f n, eE (T.gluing.side f n) = Δ.side (eF f) n := fun f n => by
    rw [← hside₀]; exact hside f n
  obtain ⟨B⟩ := exists_shiftBoxes hM
  obtain ⟨μ, hμ, hbal, hcol, hlink⟩ := exists_colourTrace_model hM B T eE eF hsideΔ v
  have hc : (M.punctured : Set M.carrier)ᶜ = M.marked := compl_compl _
  obtain ⟨hid, hid'⟩ : Skein.IsMarkedInclusion (Manifold.Orientation.ofOther M.orientation)
        (Manifold.Orientation.ofOther M.orientation) (M.marked : Set M.carrier)
        (M.punctured : Set M.carrier)ᶜ id ∧
      Skein.IsMarkedInclusion (Manifold.Orientation.ofOther M.orientation)
        (Manifold.Orientation.ofOther M.orientation) (M.punctured : Set M.carrier)ᶜ
        (M.marked : Set M.carrier) id := by
    rw [hc, and_self_iff]
    exact ⟨contMDiff_id, Function.injective_id, fun x => Manifold.Orientation.preservesAt_id _ x,
      fun _ h => h, fun _ _ h => h, fun _ _ _ _ h => h⟩
  let Ψ := (map hj k (v ^ 2)).comp (map hid k (v ^ 2))
  have hΨ : Function.Bijective Ψ := show Function.Bijective
      (map hj k (v ^ 2) ∘ map hid k (v ^ 2)) from Function.Bijective.comp
    ⟨Function.LeftInverse.injective (map_leftInverse hj hinv Φ.symm_apply_apply (v ^ 2)),
      Function.LeftInverse.surjective (map_leftInverse hinv hj Φ.apply_symm_apply (v ^ 2))⟩
    ⟨Function.LeftInverse.injective (map_leftInverse hid hid' (fun _ => rfl) (v ^ 2)),
      Function.LeftInverse.surjective (map_leftInverse hid' hid (fun _ => rfl) (v ^ 2))⟩
  let μ' := μ.comp (AlgEquiv.ofBijective Ψ hΨ).symm.toAlgHom
  have hμ' : ∀ y, μ' (map hj k (v ^ 2) (map hid k (v ^ 2) y)) = μ y := fun y =>
    congrArg μ ((AlgEquiv.ofBijective Ψ hΨ).symm_apply_apply y)
  refine ⟨M, hM, Φ, Δ₀, hj, hid, T, eE, eF, B, μ', ho, himg, hside₀, hface₀, hsideΔ, hface,
    hedge, hμ.comp (AlgEquiv.ofBijective Ψ hΨ).symm.injective, fun x => hbal _,
    fun e x hx => ?_, fun D hD c hc => ?_⟩
  · obtain ⟨y, rfl⟩ : ∃ y, map hj k (v ^ 2) y = x :=
      Function.LeftInverse.surjective (map_leftInverse hinv hj Φ.apply_symm_apply (v ^ 2)) x
    rw [isEdgeClass_map_iff Φ hj hinv ho himg hside₀ hface₀] at hx
    obtain ⟨i, rfl⟩ := eE.surjective e
    obtain ⟨L, hL, rfl⟩ := Δ₀.exists_isEdgeLink_of_isEdgeClass hM ho' hs eE eF hside hface
      (hasLiftExchange hM v) hid (fun _ => rfl) hx
    obtain ⟨z, hz⟩ := hlink i
    refine ⟨z, ?_⟩
    rw [hμ', hz L hL, edgeVector_comp_symm T.gluing eE eF hsideΔ]
  · simp only [hμ']
    exact hcol D hD c hc

end Export

end
