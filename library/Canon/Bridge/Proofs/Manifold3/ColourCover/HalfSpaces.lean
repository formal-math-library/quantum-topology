/-
Each added half chamber is a half-space.
-/
import Canon.Bridge.Proofs.Manifold3.CoverIrreducible
import Canon.Bridge.Proofs.Manifold3.HalfSpaceBehindPlane
import Canon.Lemmas.Manifold3.ColourCover.Chambers.Attach
import Canon.Lemmas.Manifold3.ColourCover.Chambers.AttachSet
import Canon.Lemmas.Port.Topology.CoveringSecondCountable

/-!
# The half-spaces added by the chambers

The simply connected cover of a compact orientable irreducible manifold with boundary is
exhausted by balls.  The descents of an element are one lifted disc or two adjacent ones, so the
points of its half chamber on discs make a plane in the boundary, open in it, and the half
chamber is the half-space behind this plane.

## Main results

* `Manifold3.ColourPattern.hasHalfSpaces`
-/

attribute [-simp] CoxeterMatrix.toCoxeterSystem_simple

noncomputable section

open Set Topology TopManifold CoxeterExtension

namespace Manifold3.ColourPattern

variable {N W : Type} [TopologicalSpace N] [CompactSpace N] [ConnectedSpace N]
  [TopologicalSpace W] [SimplyConnectedSpace W] {P : ColourPattern N} {p : W → N}

/-- **Each added half chamber is a half-space.** -/
theorem hasHalfSpaces (hN : IsTopologicalManifold 3 N) (hor : Canon.IsOrientableManifold 3 N)
    (hirr : IsIrreducible N) (hp : IsCoveringMap p) (hps : Function.Surjective p)
    (hcol : ∀ b, ∃ f, P.colour f = b) : P.HasHalfSpaces p := by
  classical
  have := hN.t2Space
  have := hN.secondCountableTopology
  have := IsCoveringMap.t2Space hp
  have := Port.secondCountableTopology_of_isCoveringMap hp
  obtain ⟨f, -⟩ := hcol true
  obtain ⟨e, -, hef⟩ := P.exists_disc f
  have hbd : (boundary 3 N).Nonempty :=
    ⟨e ⟨0, by simp⟩, P.face_subset f (hef ▸ mem_range_self _)⟩
  have hW : IsTopologicalManifold 3 W := isTopologicalManifold_of_forall_exists_chart fun w => by
    obtain ⟨ε, hw, hε⟩ := hp.isLocalHomeomorph w
    obtain ⟨Φ, hΦ⟩ := hN.exists_halfSpace_chart (p w)
    exact ⟨ε.trans Φ, hw, show ε w ∈ Φ.source from congrFun hε w ▸ hΦ⟩
  have hex := isBallExhausted_of_simplyConnected_covering hN hor hirr hbd hp hps
  intro d hd
  set T := P.descents p d
  have hwall : P.wall p T = attachSet P p T :=
    Set.ext fun w => ⟨fun h => ⟨h.1.1, h.2, h.1.2⟩, fun h => ⟨⟨h.1, h.2.2⟩, h.2.1⟩⟩
  obtain ⟨O, hO, hOT⟩ := exists_isOpen_inter_boundary_eq_attachSet hp T
  have hsub : P.wall p T ⊆ boundary 3 W := hwall ▸ attachSet_subset_boundary hp T
  -- the points without discs and off the rest are those off the boundary
  have hhalf : (boundary 3 W)ᶜ ∪ P.wall p T = P.halfChamber p T := by
    refine Subset.antisymm (union_subset (fun w hw => ?_) fun w hw => hw.1) fun w hw => ?_
    · have hpw : p w ∉ boundary 3 N := fun h =>
        hw ((mem_boundary_iff_of_isLocalHomeomorph hp.isLocalHomeomorph w).1 h)
      have hcl : closure (boundary 3 N \ (P.colourSet true ∪ P.colourSet false)) ⊆ boundary 3 N :=
        (isClosed_boundary_of_forall_exists_chart fun x =>
          hN.exists_halfSpace_chart x).closure_subset_iff.2 sdiff_subset
      exact ⟨fun h => hpw (hcl h), fun u hu => (hpw (P.face_subset _ (u.mem_face hu))).elim⟩
    · rcases (mirrorsAt (P.mirrors p) w).eq_empty_or_nonempty with he | hne
      · refine Or.inl fun hb => ?_
        have hoff : ∀ b, p w ∉ P.colourSet b := fun b hc => by
          obtain ⟨g, -, hg⟩ := P.mem_colourSet.1 hc
          exact eq_empty_iff_forall_notMem.1 he (P.liftedFace g w hg) (P.mem_liftedFace hg)
        exact hw.1 (subset_closure
          ⟨(mem_boundary_iff_of_isLocalHomeomorph hp.isLocalHomeomorph w).2 hb,
            fun h => h.elim (hoff _) (hoff _)⟩)
      · exact Or.inr ⟨hw, hne⟩
  -- the wall is a plane
  obtain ⟨ψ⟩ : Nonempty (↥(P.wall p T) ≃ₜ EuclideanSpace ℝ (Fin 2)) := by
    rw [hwall]
    obtain ⟨u, hu⟩ := (P.faceGraph p).cox.exists_rightDescent_of_ne_one hd
    by_cases h : ∃ v ∈ T, v ≠ u
    · obtain ⟨v, hv, hvu⟩ := h
      have hadj := (P.faceGraph p).adj_of_isRightDescent hvu hv hu
      have hT : T = {v, u} := by
        refine Subset.antisymm (fun x hx => ?_) (insert_subset hv (singleton_subset_iff.2 hu))
        have hne := colour_ne_of_adj v u hadj
        rcases (show LiftedFace.colour P x = LiftedFace.colour P v ∨
            LiftedFace.colour P x = LiftedFace.colour P u by
          revert hne
          cases LiftedFace.colour P x <;> cases LiftedFace.colour P v <;>
            cases LiftedFace.colour P u <;> simp) with e | e
        · exact Or.inl (eq_of_isRightDescent hx hv e)
        · exact Or.inr (eq_of_isRightDescent hx hu e)
      rw [hT]
      exact nonempty_homeomorph_attachSet_pair hN hp hadj
    · push Not at h
      rw [show T = {u} from Subset.antisymm h (singleton_subset_iff.2 hu)]
      exact nonempty_homeomorph_attachSet_singleton hN hp u
  obtain ⟨H, hH⟩ := Manifold3.exists_homeomorph_halfSpace hW hex hsub
    ⟨O, hO, hOT.trans hwall.symm⟩ ψ
  exact ⟨H.trans (Homeomorph.setCongr hhalf), hH⟩

end Manifold3.ColourPattern

end
