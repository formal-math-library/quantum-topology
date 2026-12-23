/-
Diffeomorphisms with one class of mapping cylinders, and homotopic homeomorphisms of surfaces.
-/
import Canon.Bordism.OfDiffeo
import Canon.Bridge.Proofs.Surface.DehnNielsenBaer.Inner
import Canon.Bridge.Proofs.Surface.MappingClassPresentation.Isotopy
import Canon.Lemmas.Bordism.CylinderEnds
import Canon.Surface.NielsenThurstonTypes.Proofs.Baer.GenusZero

/-!
# Classes of diffeomorphisms determine mapping classes

Two diffeomorphisms whose mapping cylinders have one class are homotopic: the isomorphism of the
cylinders followed by the projection is a homotopy.  On a closed oriented connected surface
homotopic orientation-preserving homeomorphisms have one mapping class, by the theorem of Dehn,
Nielsen and Baer in positive genus and as there is only one class in genus zero.

## Main results

* `BordismPresentation.homotopic_of_ofDiffeo_eq`: one class of cylinders gives homotopic maps.
* `BordismPresentation.mk_eq_mk_of_homotopic`: homotopic maps of a connected surface have one
  mapping class.
-/

open scoped Manifold ContDiff
open BordismB

noncomputable section

namespace BordismPresentation

/-- An isomorphism of bordisms is a continuous map that respects the ends. -/
private theorem exists_continuousMap_of_equiv {m : ℕ} {M N : ClosedOrientedManifold m}
    {W W' : BordismB M N} (h : W.Equiv W') :
    ∃ ψ : C(W.carrier, W'.carrier), (∀ x, ψ (W.inEnd x) = W'.inEnd x) ∧
      ∀ y, ψ (W.outEnd y) = W'.outEnd y := by
  obtain ⟨ψ, -, ⟨ε, hε, hin⟩, ε', hε', hout⟩ := h
  have h₁ : ∀ x, ψ (W.inEnd x) = W'.inEnd x := fun x =>
    hin _ (by
      simpa [Manifold.halfLineMk] using hε)
  have h₂ : ∀ y, ψ (W.outEnd y) = W'.outEnd y := fun y =>
    hout _ (by
      simpa [Manifold.halfLineMk] using hε')
  exact ⟨⟨ψ, ψ.continuous⟩, h₁, h₂⟩

/-- Diffeomorphisms with the same class of mapping cylinders are homotopic. -/
theorem homotopic_of_ofDiffeo_eq {m : ℕ} {M N : ClosedOrientedManifold m}
    {f g : M.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ N.carrier} {hf : M.orientation.Preserves N.orientation f}
    {hg : M.orientation.Preserves N.orientation g}
    (h : (Hom.ofDiffeo f hf : Hom M N) = Hom.ofDiffeo g hg) :
    (f.toHomeomorph : C(M.carrier, N.carrier)).Homotopic g.toHomeomorph := by
  obtain ⟨ψ, hin, hout⟩ :=
    exists_continuousMap_of_equiv (W := (cylinder M).relabelOut f hf)
      (W' := (cylinder M).relabelOut g hg) (Quotient.exact h)
  -- the isomorphism, followed by the projection
  let Q : C((cylinder M).carrier, M.carrier) := (cylinderProj M).comp ⟨ψ, ψ.continuous⟩
  have hQin : Q.comp (cylinder M).inEnd = ContinuousMap.id _ := by
    refine ContinuousMap.ext fun x => ?_
    exact (congrArg (cylinderProj M) (hin x)).trans
      (DFunLike.congr_fun (cylinderProj_comp_inEnd M) x)
  have hQout : (Q.comp (cylinder M).outEnd).comp (f.toHomeomorph.symm : C(N.carrier, M.carrier)) =
      (g.toHomeomorph.symm : C(N.carrier, M.carrier)) := by
    refine ContinuousMap.ext fun y => ?_
    exact (congrArg (cylinderProj M) (hout y)).trans
      (congrArg Prod.snd (outEnd_cylinder_apply M _))
  have key := ((ContinuousMap.Homotopic.refl Q).comp (homotopic_inEnd_outEnd_cylinder M)).comp
    (ContinuousMap.Homotopic.refl (f.toHomeomorph.symm : C(N.carrier, M.carrier)))
  rw [hQin, hQout, ContinuousMap.id_comp] at key
  have h2 := ((ContinuousMap.Homotopic.refl (g.toHomeomorph : C(M.carrier, N.carrier))).comp
    key).comp (ContinuousMap.Homotopic.refl (f.toHomeomorph : C(M.carrier, N.carrier)))
  convert h2.symm using 1 <;> ext x <;> simp

section Surface

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] [T2Space S] {g : ℕ}

/-- An orientation-preserving homeomorphism of a closed connected surface which is homotopic to
the identity is isotopic to it through such homeomorphisms. -/
theorem isotopicThrough_one_of_homotopic (Sg : Surface.ClosedOriented S g) {f : S ≃ₜ S}
    (hf : f ∈ Surface.homeoGroup Sg.orientation (∅ : Set S))
    (h : (f : C(S, S)).Homotopic (ContinuousMap.id S)) :
    Homeomorph.IsotopicThrough (Surface.homeoGroup Sg.orientation (∅ : Set S)) f 1 := by
  rcases Nat.eq_zero_or_pos g with rfl | hg
  · exact Surface.isotopicThrough_homeoGroup_of_top (Sg.isotopicThrough_one_of_genus_zero hf.1)
  have := Sg.isOfType.connectedSpace
  obtain ⟨x⟩ : Nonempty S := ConnectedSpace.toNonempty
  obtain ⟨q, hq⟩ := Canon.exists_mulEquiv_of_homotopic h (x := x) rfl rfl
  refine Surface.isotopicThrough_homeoGroup_of_top
    (Sg.isOfType.isotopicThrough_one_of_conj hg f q 1 fun a => ?_)
  have hm : ∀ F : C(S, S), FundamentalGroup.mapOfEq F (rfl : F x = F x) a =
      FundamentalGroup.map F x a := fun F =>
    (FundamentalGroup.mapOfEq_apply _ _ _).trans (Path.Homotopic.Quotient.cast_rfl_rfl _)
  have h' := hq a
  rw [hm, hm] at h'
  simp only [map_one, MulAut.one_apply]
  exact h'.trans (Canon.fundamentalGroup_map_id a)

/-- Homotopic orientation-preserving homeomorphisms of a closed connected surface have one
mapping class. -/
theorem mk_eq_mk_of_homotopic (Sg : Surface.ClosedOriented S g)
    {f f' : Surface.homeoGroup Sg.orientation (∅ : Set S)}
    (h : ((f : S ≃ₜ S) : C(S, S)).Homotopic (f' : S ≃ₜ S)) :
    (QuotientGroup.mk f : Surface.HomeoMod Sg.orientation (∅ : Set S)) = QuotientGroup.mk f' := by
  rw [QuotientGroup.eq]
  refine Homeomorph.mem_isotopicToOne.2
    (isotopicThrough_one_of_homotopic Sg (f⁻¹ * f').2 ?_)
  have h1 := (ContinuousMap.Homotopic.refl
    (((f : S ≃ₜ S).symm : S ≃ₜ S) : C(S, S))).comp h.symm
  convert h1 using 1
  · exact ContinuousMap.ext fun x => rfl
  · exact ContinuousMap.ext fun x => ((f : S ≃ₜ S).symm_apply_apply x).symm

end Surface

end BordismPresentation
