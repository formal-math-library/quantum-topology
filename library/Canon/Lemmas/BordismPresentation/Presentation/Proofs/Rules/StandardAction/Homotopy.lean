/-
Homotopic isomorphisms of surfaces without ends.
-/
import Canon.Bridge.Proofs.Surface.HomeoComparison
import Canon.Lemmas.BordismPresentation.Generation.MappingClass.SplitPieces
import Canon.Lemmas.BordismPresentation.Generation.Proofs.ClosedMappingClass
import Canon.Lemmas.BordismPresentation.Generation.Translation.Laws
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.Homotopic

/-!
# Homotopic isomorphisms of surfaces without ends

Isomorphisms with one class of mapping cylinders are homotopic; a homotopy of maps into an open
and closed piece stays in the piece; and on a closed connected surface an isomorphism homotopic to
the identity has trivial mapping class.

## Main results

* `BordismPresentation.homotopic_of_class_eq`: one class gives homotopic maps.
* `BordismPresentation.mem_of_homotopic`, `BordismPresentation.homotopic_of_comp_embedding`:
  homotopies into a clopen piece.
* `BordismPresentation.mk_toMember_eq_one_of_homotopic`: the mapping class.
-/

open scoped Manifold ContDiff unitInterval
open CategoryTheory BordismB Set

noncomputable section

namespace BordismPresentation

open Generation
open TwoBordism (Class)

/-- A homotopy which starts in a clopen set stays in it. -/
theorem mem_of_homotopic {Z Y : Type*} [TopologicalSpace Z] [TopologicalSpace Y] {f f' : C(Z, Y)}
    (h : f.Homotopic f') {s : Set Y} (hs : IsClopen s) {z : Z} (hz : f z ∈ s) : f' z ∈ s := by
  obtain ⟨H⟩ := h
  have := (isPreconnected_range (H.continuous.comp (continuous_id.prodMk continuous_const :
    Continuous fun t : I => (t, z)))).subset_isClopen hs
      ⟨f z, ⟨(0 : I), H.map_zero_left z⟩, hz⟩
  exact this ⟨(1 : I), H.map_one_left z⟩

/-- Maps into an embedded open and closed piece which are homotopic in the whole space are
homotopic in the piece. -/
theorem homotopic_of_comp_embedding {Z X Y : Type*} [TopologicalSpace Z] [TopologicalSpace X]
    [TopologicalSpace Y] {j : C(X, Y)} (hj : Topology.IsEmbedding j) (hs : IsClopen (range j))
    {f f' : C(Z, X)} (h : (j.comp f).Homotopic (j.comp f')) : f.Homotopic f' := by
  obtain ⟨H⟩ := h
  have hm : ∀ p : I × Z, H p ∈ range j := fun p => by
    have := (isPreconnected_range (H.continuous.comp (continuous_id.prodMk continuous_const :
      Continuous fun t : I => (t, p.2)))).subset_isClopen hs
        ⟨j (f p.2), ⟨(0 : I), H.map_zero_left p.2⟩, mem_range_self _⟩
    exact this ⟨p.1, rfl⟩
  choose G hG using hm
  refine ⟨⟨⟨G, hj.isInducing.continuous_iff.2 ?_⟩, fun z => hj.injective ?_,
    fun z => hj.injective ?_⟩⟩
  · exact H.continuous.congr fun p => (hG p).symm
  · exact (hG _).trans (H.map_zero_left z)
  · exact (hG _).trans (H.map_one_left z)

variable {M N : ClosedOrientedManifold 1} [IsEmpty M.carrier] [IsEmpty N.carrier]
  {S T : BordismB M N}

/-- Isomorphisms with one class of mapping cylinders are homotopic. -/
theorem homotopic_of_class_eq {q q' : CollarDiffeo S T}
    (h : Class.ofDiffeo q = Class.ofDiffeo q') :
    (q.toDiffeomorph.toHomeomorph : C(S.carrier, T.carrier)).Homotopic
      q'.toDiffeomorph.toHomeomorph := by
  have hc : ∀ r : CollarDiffeo S T,
      collarDiffeo (surfaceDiffeo r) (preserves_surfaceDiffeo r) = r := fun r =>
    CollarDiffeo.ext fun x => by
      show (surfaceEquiv T).symm (surfaceDiffeo r (surfaceEquiv S x)) = r x
      simp [surfaceDiffeo]
  have e : Hom.ofDiffeo (surfaceDiffeo q) (preserves_surfaceDiffeo q) =
      Hom.ofDiffeo (surfaceDiffeo q') (preserves_surfaceDiffeo q') :=
    toClass_injective (by rw [toClass_ofDiffeo, toClass_ofDiffeo, hc, hc, h])
  have key := ((ContinuousMap.Homotopic.refl
    ((surfaceEquiv T).symm.toHomeomorph : C((toSurface T).carrier, T.carrier))).comp
      (homotopic_of_ofDiffeo_eq e)).comp (ContinuousMap.Homotopic.refl
        ((surfaceEquiv S).toHomeomorph : C(S.carrier, (toSurface S).carrier)))
  convert key using 1
  · exact ContinuousMap.ext fun x => congrArg (fun r : CollarDiffeo S T => r x) (hc q).symm
  · exact ContinuousMap.ext fun x => congrArg (fun r : CollarDiffeo S T => r x) (hc q').symm

omit [IsEmpty M.carrier] in
/-- The second piece of a gluing along a manifold without points is open and closed. -/
theorem isClopen_range_glueR {P : ClosedOrientedManifold 1} [IsEmpty P.carrier]
    (S : BordismB M N) (S' : BordismB N P) : IsClopen (range (glueR S S')) :=
  ⟨(isCompact_range (isLocalDiffeomorph_glueR S S').contMDiff.continuous).isClosed,
    (isLocalDiffeomorph_glueR S S').isOpenMap.isOpen_range⟩

/-- On a closed connected surface an isomorphism homotopic to the identity has trivial mapping
class. -/
theorem mk_toMember_eq_one_of_homotopic {g : ℕ} (hS : Surface.IsOfType S.carrier g 0 0)
    {a : CollarDiffeo S S} (h : (a.toDiffeomorph.toHomeomorph : C(S.carrier, S.carrier)).Homotopic
      (ContinuousMap.id _)) :
    (QuotientGroup.mk (toMember a) : Surface.Mod S.orientation (∅ : Set S.carrier)) = 1 := by
  rcases Nat.eq_zero_or_pos g with rfl | hg
  · exact (subsingleton_mod_of_isEmpty hS).elim _ _
  obtain ⟨X, _, _, _, _, Sg, Φ, hΦ⟩ := exists_closedOriented_model hS
  refine (Surface.modCongr Φ hΦ).injective ((Sg.bijective_toHomeoMod hg).1 ?_)
  rw [map_one, map_one, Surface.modCongr_mk, Surface.toHomeoMod_mk,
    ← QuotientGroup.mk_one]
  refine mk_eq_mk_of_homotopic Sg ?_
  have h' := ((ContinuousMap.Homotopic.refl (Φ.toHomeomorph : C(S.carrier, X))).comp h).comp
    (ContinuousMap.Homotopic.refl (Φ.toHomeomorph.symm : C(X, S.carrier)))
  convert h' using 1
  · exact ContinuousMap.ext fun z => rfl
  · exact ContinuousMap.ext fun z => (Φ.apply_symm_apply z).symm

end BordismPresentation
