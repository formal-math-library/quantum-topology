/-
The finger step from an insertion of a strand and a factorisation through caps.
-/
import Canon.DGGPR.Proofs.Spanning.Finger.Beside
import Canon.DGGPR.Proofs.Spanning.Reduction
import Canon.DGGPR.Proofs.Spanning.StrandAt
import Canon.Lemmas.Manifold.InteriorInfinite
import Canon.Other.Proofs.Lemmas.Manifold.ConnectedComponents

/-!
# The finger step

Let `G` be a projective colour.  Assume that the vector of every filling is a multiple of that of
a filling with a strand of colour `G` in the component of a given point of the surface, and that
a filling with a strand at the point of a site factors through the cap there.  Then every cap
spans beside every surface, and composing one cap for each component gives a spanning morphism
from a surface with a point of colour `G` in every component.

## Main results

* `DGGPR.Spanning.spansBeside_cap`.
* `DGGPR.Spanning.exists_finger_of_insertion`.
-/

open scoped Manifold ContDiff
open CategoryTheory MonoidalCategory DGGPR.Universal Canon.SpinTQFT Set

noncomputable section

universe w v u

namespace DGGPR.Spanning

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {L : CobordismLaws C} {k : Type w} [Field k]
  {τ : (𝟙_ (Cob L) ⟶ 𝟙_ (Cob L)) → k} {G : C}

/-- A filling with a strand at the point of a site in the first summand factors through the cap
beside the identity of the second summand. -/
theorem exists_comp_whiskerRight_cap
    (hfactor : ∀ (T : DecoratedSurface C) (σ : Finger.Site T)
      (W : DecoratedCobordism DecoratedSurface.empty T), W.IsAdmissible →
      W.HasStrandAt σ.spot.colour σ.spot.pt →
        ∃ (W' : DecoratedCobordism DecoratedSurface.empty σ.surface)
          (X : DecoratedCobordism DecoratedSurface.empty T),
          W'.IsAdmissible ∧ W'.IsGluing σ.cap X ∧ X.IsDiffeomorphic W)
    {S : DecoratedSurface C} (σ : Finger.Site S) (B : Cob L)
    {W : DecoratedCobordism DecoratedSurface.empty (S.sum B.surface)} (hW : W.IsAdmissible)
    (hs : W.HasStrandAt σ.spot.colour (Sum.inl σ.spot.pt)) :
    ∃ x, x ≫ Cob.homMk (S := (⟨σ.surface⟩ : Cob L)) (T := ⟨S⟩) σ.cap σ.isAdmissible_cap ▷ B =
      Cob.homMk (S := 𝟙_ (Cob L)) (T := (⟨S⟩ : Cob L) ⊗ B) W hW := by
  obtain ⟨m, ⟨D⟩⟩ := exists_markTubes B.surface
  obtain ⟨I, hIa, hI⟩ := DecoratedCobordism.exists_isMappingCylinder_refl B.surface
  obtain ⟨W', X, hW', hX, hXW⟩ := hfactor _ (σ.sumLeft D) W hW hs
  set g := σ.sumLeftIso D with hg
  have hN : ((σ.sumLeft D).cap.relabelIn g).IsAdmissible :=
    (σ.sumLeft D).isAdmissible_cap.relabelIn g
  have hid : 𝟙 B = Cob.homMk I hIa :=
    (Cob.ofIso_refl B).symm.trans (Cob.ofIso_eq_homMk (SurfaceIso.refl B.surface) hIa hI)
  refine ⟨Cob.homMk (S := 𝟙_ (Cob L)) (T := (⟨σ.surface⟩ : Cob L) ⊗ B)
    (W'.relabelOut g.symm) (hW'.relabelOut g.symm), ?_⟩
  have e : Cob.homMk (S := (⟨σ.surface⟩ : Cob L)) (T := ⟨S⟩) σ.cap σ.isAdmissible_cap ▷ B =
      Cob.homMk (S := (⟨σ.surface⟩ : Cob L) ⊗ B) (T := (⟨S⟩ : Cob L) ⊗ B)
        ((σ.sumLeft D).cap.relabelIn g) hN := by
    rw [← tensorHom_id, hid]
    exact Cob.homMk_tensor σ.isAdmissible_cap hIa hN (σ.isDisjointUnion_cap D hI)
  refine ((congrArg (CategoryStruct.comp
      (Cob.homMk (S := 𝟙_ (Cob L)) (T := (⟨σ.surface⟩ : Cob L) ⊗ B)
        (W'.relabelOut g.symm) (hW'.relabelOut g.symm))) e).trans
    (Cob.homMk_comp (hW'.relabelOut g.symm) hN (hX.isAdmissible hW'
      (σ.sumLeft D).isAdmissible_cap) (hX.relabel_middle g))).trans ?_
  exact Cob.homMk_congr _ _ hXW

/-- **A cap spans** beside every surface, where a strand can be inserted at its site. -/
theorem spansBeside_cap
    (hins : ∀ (T : Cob L) (W : DecoratedCobordism DecoratedSurface.empty T.surface)
      (hW : W.IsAdmissible) (y : T.surface.surface.carrier),
      ∃ (W' : DecoratedCobordism DecoratedSurface.empty T.surface) (hW' : W'.IsAdmissible)
        (a : k), Space.vector τ (Cob.homMk (S := 𝟙_ (Cob L)) W hW) =
          a • Space.vector τ (Cob.homMk (S := 𝟙_ (Cob L)) W' hW') ∧ W'.HasStrandAt G y)
    (hfactor : ∀ (T : DecoratedSurface C) (σ : Finger.Site T)
      (W : DecoratedCobordism DecoratedSurface.empty T), W.IsAdmissible →
      W.HasStrandAt σ.spot.colour σ.spot.pt →
        ∃ (W' : DecoratedCobordism DecoratedSurface.empty σ.surface)
          (X : DecoratedCobordism DecoratedSurface.empty T),
          W'.IsAdmissible ∧ W'.IsGluing σ.cap X ∧ X.IsDiffeomorphic W)
    {S : DecoratedSurface C} (σ : Finger.Site S) (hσ : σ.spot.colour = G) :
    SpansBeside τ fun _ : Unit =>
      Cob.homMk (S := (⟨σ.surface⟩ : Cob L)) (T := ⟨S⟩) σ.cap σ.isAdmissible_cap := by
  refine spansBeside_of_vector_mem fun B x => ?_
  obtain ⟨W, hW, rfl⟩ := Cob.exists_homMk x
  obtain ⟨W', hW', a, ha, hs⟩ := hins _ W hW (Sum.inl σ.spot.pt)
  obtain ⟨z, hz⟩ := exists_comp_whiskerRight_cap hfactor σ B hW' (hσ ▸ hs)
  refine Submodule.mem_iSup_of_mem () ⟨a • Space.vector τ z, ?_⟩
  rw [map_smul, Space.map_vector, hz]
  exact ha.symm

/-- **The finger step.** Where strands of a projective colour can be inserted and fillings with
strands factor through caps, every surface is spanned by one of the same shape with a projective
point in each component. -/
theorem exists_finger_of_insertion (hG : Projective G)
    (hins : ∀ (T : Cob L) (W : DecoratedCobordism DecoratedSurface.empty T.surface)
      (hW : W.IsAdmissible) (y : T.surface.surface.carrier),
      ∃ (W' : DecoratedCobordism DecoratedSurface.empty T.surface) (hW' : W'.IsAdmissible)
        (a : k), Space.vector τ (Cob.homMk (S := 𝟙_ (Cob L)) W hW) =
          a • Space.vector τ (Cob.homMk (S := 𝟙_ (Cob L)) W' hW') ∧ W'.HasStrandAt G y)
    (hfactor : ∀ (T : DecoratedSurface C) (σ : Finger.Site T)
      (W : DecoratedCobordism DecoratedSurface.empty T), W.IsAdmissible →
      W.HasStrandAt σ.spot.colour σ.spot.pt →
        ∃ (W' : DecoratedCobordism DecoratedSurface.empty σ.surface)
          (X : DecoratedCobordism DecoratedSurface.empty T),
          W'.IsAdmissible ∧ W'.IsGluing σ.cap X ∧ X.IsDiffeomorphic W)
    (S : DecoratedSurface C) :
    ∃ (R : DecoratedSurface C) (g : (⟨R⟩ : Cob L) ⟶ ⟨S⟩), HasProjectivePoints R ∧
      complexity R = complexity S ∧ SpansBeside τ fun _ : Unit => g := by
  classical
  have := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) S.surface.carrier
  have := Canon.finite_connectedComponents S.surface.carrier
  have := Fintype.ofFinite (ConnectedComponents S.surface.carrier)
  have hnew : ∀ (E : BordismB.ExtendedSurface) (m : Set (MarkedPoint C E.surface)), m.Finite →
      ∀ y : E.surface.carrier, ∃ x ∈ connectedComponent y, x ∉ MarkedPoint.pt '' m := by
    intro E m hm y
    have := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) E.surface.carrier
    obtain ⟨O, hO, ⟨a, ha⟩, hOt, hOm⟩ := (𝓡 2).exists_isOpen_symm_mem_interior y
      (isOpen_connectedComponent.mem_nhds mem_connectedComponent)
    have : (nhdsWithin a {a}ᶜ).NeBot :=
      Module.punctured_nhds_neBot ℝ (EuclideanSpace ℝ (Fin 2)) a
    have hinf : ((extChartAt (𝓡 2) y).symm '' O).Infinite :=
      (infinite_of_mem_nhds a (hO.mem_nhds ha)).image ((extChartAt (𝓡 2) y).symm.injOn.mono hOt)
    obtain ⟨x, ⟨b, hb, rfl⟩, hx⟩ := hinf.exists_notMem_finite (hm.image MarkedPoint.pt)
    exact ⟨_, (hOm b hb).1, hx⟩
  suffices key : ∀ c : Finset (ConnectedComponents S.surface.carrier),
      ∃ (m : Set (MarkedPoint C S.surface)) (hf : m.Finite) (hi : InjOn MarkedPoint.pt m)
        (g : (⟨⟨S.toExtendedSurface, m, hf, hi⟩⟩ : Cob L) ⟶ ⟨S⟩),
        (∀ y : S.surface.carrier, ConnectedComponents.mk y ∈ c →
          ∃ p ∈ m, p.pt ∈ connectedComponent y ∧ p.colour = G) ∧
        SpansBeside τ fun _ : Unit => g by
    obtain ⟨m, hf, hi, g, hm, hg⟩ := key Finset.univ
    refine ⟨_, g, fun y => ?_, rfl, hg⟩
    obtain ⟨p, hp, hpy, hpG⟩ := hm y (Finset.mem_univ _)
    exact ⟨p, hp, hpy, hpG ▸ hG⟩
  intro c
  induction c using Finset.induction_on with
  | empty => exact ⟨S.marks, S.finite_marks, S.injOn_pt, 𝟙 _, by simp, spansBeside_iso (Iso.refl _)⟩
  | insert i c _ ih =>
    obtain ⟨y₀, rfl⟩ := ConnectedComponents.surjective_coe i
    obtain ⟨m, hf, hi, g, hm, hg⟩ := ih
    obtain ⟨x, hxy, hx⟩ := hnew S.toExtendedSurface m hf y₀
    obtain ⟨σ, hσx, hσG⟩ :=
      Finger.exists_site (⟨S.toExtendedSurface, m, hf, hi⟩ : DecoratedSurface C) hx G
    refine ⟨σ.surface.marks, σ.surface.finite_marks, σ.surface.injOn_pt,
      Cob.homMk (S := (⟨σ.surface⟩ : Cob L)) σ.cap σ.isAdmissible_cap ≫ g, fun y hy => ?_, ?_⟩
    · rcases Finset.mem_insert.1 hy with hy₀ | hy₀
      · refine ⟨σ.mark true, σ.mem_marks_surface.2 (Or.inl ⟨true, rfl⟩), ?_, hσG⟩
        rw [← connectedComponent_eq (ConnectedComponents.coe_eq_coe'.1 hy₀),
          connectedComponent_eq hxy]
        exact hσx ▸ σ.plane_mem_component _
      · obtain ⟨p, hp, hpy, hpG⟩ := hm y hy₀
        exact ⟨p, σ.mem_marks_surface.2 (Or.inr hp), hpy, hpG⟩
    · exact (hg.comp (κ := fun _ : Unit => Unit) (Q := fun _ _ => (⟨σ.surface⟩ : Cob L))
        (H := fun _ _ => Cob.homMk (S := (⟨σ.surface⟩ : Cob L)) σ.cap σ.isAdmissible_cap)
        fun _ => spansBeside_cap hins hfactor σ hσG).reindex
          (Equiv.uniqueSigma (α := Unit) fun _ => Unit).symm

end DGGPR.Spanning

end
