import Canon.Lemmas.Topology.DiscCone
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.SphereSideExtension
import Canon.Other.Proofs.Lemmas.Floer.Heegaard.CutDiagram
import Canon.Other.Proofs.Lemmas.Manifold.LocalDiffeomorph
import Canon.Other.Proofs.Lemmas.Manifold.Surface.CircleCurve
import Canon.Other.Proofs.Lemmas.Manifold.ThickenedOrientation

/-!
# Extension over sides without given orientations

A surface with a collar in the three-sphere is orientable, and a loop null-homotopic in a subspace
bounds a disc map into it, so the older extension theorem over sides applies to unoriented
surfaces and to null-homotopic curves.

## Main results

* `Export.SideExtension.nonempty_orientation`
* `Export.SideExtension.exists_disc`
* `Export.SideExtension.exists_extension`
* `Export.SideExtension.exists_cutVertex`
-/

noncomputable section

open Set Function Topology Metric
open scoped Manifold ContDiff

namespace Export.SideExtension

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S]

/-- A surface whose product with the line maps locally diffeomorphically to the sphere is
orientable. -/
theorem nonempty_orientation {C : S × ℝ → Canon.SphereThree}
    (hC : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ C) :
    Nonempty (Canon.ManifoldOrientation (𝓡 2) S) := by
  have hf : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞
      (C ∘ Prod.map id (Subtype.val : Canon.openUnitInterval → ℝ)) :=
    hC.comp ((Diffeomorph.refl (𝓡 2) S ∞).isLocalDiffeomorph.prodMap
      Canon.openUnitInterval.isLocalDiffeomorph_val)
  let oc := (Canon.ManifoldOrientation.sphere 3).comap _ (hf.contMDiff.of_le (by simp))
    (fun p => (hf.mfderivToContinuousLinearEquiv (by simp) p).bijective)
  exact ⟨(Canon.Skein.exists_thickeningOrientation_eq oc).choose⟩

/-- A loop null-homotopic in a subspace is the rim of a disc map into the subspace. -/
theorem exists_disc {X : Type*} [TopologicalSpace X] {A : Set X} {f : C(Circle, A)}
    (hf : f.Nullhomotopic) :
    ∃ D : ℂ → X, ContinuousOn D (closedBall 0 1) ∧ (∀ z ∈ closedBall 0 1, D z ∈ A) ∧
      ∀ t : ℝ, D (Complex.exp (2 * Real.pi * Complex.I * t)) = f (Circle.exp (2 * Real.pi * t)) := by
  classical
  obtain ⟨F, hF⟩ := (Circle.nullhomotopic_iff_exists_extension_closedBall f).1 hf
  refine ⟨fun z => if h : z ∈ closedBall (0 : ℂ) 1 then (F ⟨z, h⟩ : X) else f 1, ?_, ?_, ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    convert continuous_subtype_val.comp F.continuous using 1
    funext z
    exact dif_pos z.2
  · intro z hz
    simp only [dif_pos hz]
    exact (F ⟨z, hz⟩).2
  · intro t
    have he : Complex.exp (2 * Real.pi * Complex.I * t) = (Circle.exp (2 * Real.pi * t) : ℂ) := by
      rw [Circle.coe_exp]
      push_cast
      ring_nf
    rw [he]
    exact (dif_pos (mem_closedBall_zero_iff.2 (Circle.norm_coe _).le)).trans
      (congrArg Subtype.val (hF (Circle.exp (2 * Real.pi * t))))

/-- Disjoint smooth circles whose complement is connected, to which no further circle can be
added keeping it so, are the curves of a maximal cut system of a surface with a collar in the
sphere, parametrised by `t ↦ exp (2πit)`. -/
theorem exists_cutVertex [T2Space S] {C : S × ℝ → Canon.SphereThree}
    (hC : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ C) {g : ℕ} {γ : Fin g → Circle → S}
    (hγ : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ (γ i))
    (hdisj : Pairwise (Disjoint on fun i => Set.range (γ i)))
    (hconn : IsConnected (⋃ i, Set.range (γ i))ᶜ)
    (hmax : ∀ δ : Circle → S, Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ δ →
      Disjoint (Set.range δ) (⋃ i, Set.range (γ i)) →
      ¬ IsConnected ((⋃ i, Set.range (γ i)) ∪ Set.range δ)ᶜ) :
    ∃ x : Canon.CutVertex g S, ∀ i t, x.curve i t = γ i (Circle.exp (2 * Real.pi * t)) := by
  obtain ⟨o⟩ := nonempty_orientation hC
  let c : Fin g → Canon.SimpleClosedCurve (𝓡 2) S := fun i =>
    Canon.SimpleClosedCurve.ofCircle (γ i) (hγ i)
  have hr : ∀ i, (c i).range = Set.range (γ i) := fun i =>
    Canon.SimpleClosedCurve.range_ofCircle (hγ i)
  have hcut : Canon.IsCutSystem c := by
    refine ⟨fun i j hij => ?_, ?_⟩
    · show Disjoint (c i).range (c j).range
      rw [hr, hr]
      exact hdisj hij
    · simpa only [hr] using hconn
  have hmax' : ∀ δ : Canon.SimpleClosedCurve (𝓡 2) S, (∀ i, Disjoint (c i).range δ.range) →
      ¬ IsPreconnected ((⋃ i, (c i).range)ᶜ \ δ.range) := by
    intro δ hδ hpre
    obtain ⟨f, hf, hfr⟩ := δ.exists_circle_range_eq o
    refine hmax f hf ?_ ?_
    · rw [hfr, Set.disjoint_iUnion_right]
      exact fun i => (hr i ▸ hδ i).symm
    · rw [Set.compl_union, hfr, ← Set.sdiff_eq, ← Set.iUnion_congr hr]
      refine ⟨?_, hpre⟩
      exact (δ.dense_compl_range o).inter_open_nonempty _
        (isClosed_iUnion_of_finite fun i => (c i).isCompact_range.isClosed).isOpen_compl
        hcut.2.nonempty
  exact ⟨⟨c, hcut, hmax'⟩, fun i t => rfl⟩

/-- A diffeomorphism of surfaces with collars in the sphere carrying a maximal cut system of
curves null-homotopic in one closed side to curves null-homotopic in the other extends over the
closed sides. -/
theorem exists_extension {S' : Type} [TopologicalSpace S']
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S'] [IsManifold (𝓡 2) ∞ S'] [T2Space S]
    [CompactSpace S] [ConnectedSpace S] [T2Space S'] [CompactSpace S'] [ConnectedSpace S']
    {C : S × ℝ → Canon.SphereThree} {C' : S' × ℝ → Canon.SphereThree}
    {V V' : Set Canon.SphereThree} (h : Canon.IsSideCollar C V) (h' : Canon.IsSideCollar C' V')
    (α : S ≃ₘ⟮𝓡 2, 𝓡 2⟯ S') {g : ℕ} (x : Canon.CutVertex g S)
    (hd : ∀ i, ∃ f : C(Circle, closure V), f.Nullhomotopic ∧
      ∀ t : ℝ, (f (Circle.exp (2 * Real.pi * t)) : Canon.SphereThree) = C (x.curve i t, 0))
    (hd' : ∀ i, ∃ f : C(Circle, closure V'), f.Nullhomotopic ∧
      ∀ t : ℝ, (f (Circle.exp (2 * Real.pi * t)) : Canon.SphereThree) =
        C' (α (x.curve i t), 0)) :
    ∃ (Ψ : PartialDiffeomorph (𝓡 3) (𝓡 3) Canon.SphereThree Canon.SphereThree ∞) (δ : ℝ), 0 < δ ∧
      closure V ⊆ Ψ.source ∧ Ψ '' closure V = closure V' ∧
      ∀ p t, |t| < δ → C (p, t) ∈ Ψ.source ∧ Ψ (C (p, t)) = C' (α p, t) := by
  obtain ⟨o⟩ := nonempty_orientation h.isLocalDiffeomorph
  obtain ⟨o'⟩ := nonempty_orientation h'.isLocalDiffeomorph
  let T : Canon.ClosedOrientedManifold 2 := { carrier := S, orientation := o }
  let T' : Canon.ClosedOrientedManifold 2 := { carrier := S', orientation := o' }
  have : ConnectedSpace T.carrier := ‹ConnectedSpace S›
  have : ConnectedSpace T'.carrier := ‹ConnectedSpace S'›
  refine Canon.IsSideCollar.exists_extension_sphere (S := T) (S' := T') h h' α x (fun i => ?_)
    fun i => ?_
  · obtain ⟨f, hf, hfx⟩ := hd i
    obtain ⟨D, hD, hDA, hDt⟩ := exists_disc hf
    exact ⟨D, hD, hDA, fun t => (hDt t).trans (hfx t)⟩
  · obtain ⟨f, hf, hfx⟩ := hd' i
    obtain ⟨D, hD, hDA, hDt⟩ := exists_disc hf
    exact ⟨D, hD, hDA, fun t => (hDt t).trans (hfx t)⟩

end Export.SideExtension

end
