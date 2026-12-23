/-
The zero surgery on a knot in the 3-sphere fibres over the circle exactly for fibred knots: the
fibres, proof.
-/
import Canon.Bridge.Proofs.Knot.SeifertPosition
import Canon.Bridge.Proofs.Manifold.Topological
import Canon.Bridge.Proofs.Surgery.CappedSurface
import Canon.Lemmas.FloerApplications.KnotFibred.Proofs.FibreGenus
import Canon.Lemmas.FloerApplications.KnotFibred.PageExtension
import Canon.Lemmas.Manifold3.SurgeryTransfer
import Canon.Lemmas.FurtherTheorems.ZeroSurgery.CappedFibre
import Canon.Lemmas.FurtherTheorems.ZeroSurgery.Proofs.FibreUnique
import Canon.Lemmas.FurtherTheorems.ZeroSurgery.Proofs.PageOfFibration
import Canon.Lemmas.FurtherTheorems.ZeroSurgery.Proofs.SurfaceType
import Canon.Lemmas.PlanarSpace.Proofs.FibreSurface
import Canon.FurtherNotions.ZeroSurgery.Proofs.Fibring
import Canon.FurtherNotions.ZeroSurgery.Proofs.Unknot
import Canon.FurtherNotions.ZeroSurgery.Statements

/-!
# The fibres of the zero surgery on a fibred knot: proof

The zero surgery on a knot fibres over the circle if and only if the knot is fibred, and its
connected fibres are the capped-off fibre surfaces of the knot.

## Main results

* `ComparisonTheorems.ZeroSurgery.isFiberBundle_cappedOff_proved`
-/

open Metric Set
open scoped Manifold

universe u

namespace ComparisonTheorems.ZeroSurgery

open Knot FurtherTheorems.ZeroSurgery

variable {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {T : Tube K}
  {W : Type u} [TopologicalSpace W]

/-- A capped-off Seifert surface of genus `g` is a closed surface of genus `g`. -/
theorem isOfType_of_isCappedOff (hW : Manifold3.IsDehnSurgery T (fun _ => 0) (fun _ => 1) W)
    {F : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} {S : Set W} {g : ℕ}
    (hg : Surface.IsOfType F g 1 0) (hS : Manifold3.IsCappedOff T F S) :
    Surface.IsOfType S g 0 0 := by
  obtain ⟨-, N, _, _, _, -, -, ⟨e⟩⟩ :=
    hW.exists_isOrientedDehnSurgery_knot (Manifold.sphereOrientation 3)
  exact (isOfType_of_isSurfaceOfType ((hS.image_of_homeomorph e).isSurfaceOfType hg)).of_homeomorph
    (e.image S).symm

/-- A fibre surface is a Seifert surface of least genus. -/
theorem isOfType_of_isFibreSurface {F : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (hF : IsFibreSurface K F) : Surface.IsOfType F (genus K) 1 0 := by
  obtain ⟨g, hg⟩ := hF.isSeifertSurface.exists_isOfType
  rwa [FarFloer.FibredDetection.genus_eq_of_isFibreSurface hF hg]

/-- The zero surgery on the unknot is fibred over the circle. -/
theorem isFibredOverCircle_of_isotopicB_unknot (h : K.IsotopicB unknot.toSphere)
    (hT : T.IsZeroFramed) (hW : Manifold3.IsDehnSurgery T (fun _ => 0) (fun _ => 1) W) :
    Manifold3.IsFibredOverCircle W := by
  obtain ⟨e⟩ := nonempty_homeomorph_circle_prod_sphere_of_isotopicB_unknot h hT hW
  have hc := isConnected_sphere (E := EuclideanSpace ℝ (Fin 3))
    (by rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) 0 zero_le_one
  have := isConnected_iff_connectedSpace.1 hc
  have hp : Bundle.IsFiberBundle (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
      (Prod.fst : Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → Circle) := fun b => by
    obtain ⟨t, ht⟩ := Bundle.Trivialization.exists_of_homeomorph
      (Homeomorph.refl (Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) fun _ => rfl
    exact ⟨t, ht ▸ mem_univ b⟩
  exact FurtherTheorems.ZeroSurgery.isFibredOverCircle_of_isFiberBundle
    TopManifold.isTopologicalManifold_sphere
    (p := ⟨fun w => (e w).1, continuous_fst.comp e.continuous⟩) (isFiberBundle_comp hp e)

/-- **The zero surgery on a fibred knot**: every fibre surface, capped off, is a fibre. -/
theorem exists_isFiberBundle_of_isFibreSurface (hT : T.IsZeroFramed)
    (hW : Manifold3.IsDehnSurgery T (fun _ => 0) (fun _ => 1) W)
    {F : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} {S : Set W}
    (hF : IsFibreSurface K F) (hS : Manifold3.IsCappedOff T F S) :
    ∃ (p : C(W, Circle)) (z : Circle), Bundle.IsFiberBundle S p ∧ p ⁻¹' {z} = S := by
  have hfib : Manifold3.IsFibredOverCircle W := by
    by_cases hK : K.IsotopicB unknot.toSphere
    · exact isFibredOverCircle_of_isotopicB_unknot hK hT hW
    · exact isFibredOverCircle_of_isFibred hK hT hW hF.isFibred
  obtain ⟨g, hg⟩ := exists_isPageFunction_of_isFibredOverCircle hT hW hfib hF.isSeifertSurface
    (isOfType_of_isFibreSurface hF)
  exact exists_isFiberBundle_of_isCappedOff hg hS

/-- **The zero surgery on a knot in the 3-sphere fibres over the circle exactly when the knot is
fibred**, and its connected fibres are the capped-off fibre surfaces of the knot.

Route: without foliations. For a fibred knot, and for any bundle over the circle, the commutator
subgroup of the group of `W` is finitely generated; for a nontrivial knot `W` is irreducible
(`Knot.isIrreducible_of_isDehnSurgery_proved`), so it fibres by Stallings' theorem with a closed
surface as fibre (`isFibredOverCircle_of_fg_commutator`). Then every Seifert surface of least genus
is a page (`FurtherTheorems.ZeroSurgery.exists_isPageFunction_of_isFibredOverCircle`): for the knot in
thin position a sutured hierarchy of the exterior is compared with the fillings of its pieces in
`W`. Pages extend over the new solid torus. A connected fibre is a surface, as a factor of a
3-manifold (`Bundle.IsFiberBundle.isTopologicalManifold_two`), and its type is determined by its
group, the commutator subgroup. -/
theorem isFiberBundle_cappedOff_proved
    (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (T : Tube K)
    (hT : T.IsZeroFramed) (W : Type u) [TopologicalSpace W]
    (hW : Manifold3.IsDehnSurgery T (fun _ => 0) (fun _ => 1) W) :
    ((IsFibred K → ∃ (F : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) (S : Set W),
        IsFibreSurface K F ∧ Manifold3.IsCappedOff T F S) ∧
      ∀ (F : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) (S : Set W),
        IsFibreSurface K F → Manifold3.IsCappedOff T F S →
          ∃ (p : C(W, Circle)) (z : Circle), Bundle.IsFiberBundle S p ∧ p ⁻¹' {z} = S) ∧
    (∀ (p : C(W, Circle)) (Φ : Type u) [TopologicalSpace Φ], Bundle.IsFiberBundle Φ p →
      IsFibred K ∧ (ConnectedSpace Φ → Surface.IsOfType Φ (genus K) 0 0 ∧
        ∀ (F : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) (S : Set W),
          IsFibreSurface K F → Manifold3.IsCappedOff T F S → Nonempty (Φ ≃ₜ S))) ∧
    (K.IsotopicB unknot.toSphere →
      (∃ F : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
        IsFibreSurface K F ∧ Surface.IsOfType F 0 1 0) ∧
      Nonempty (W ≃ₜ Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) := by
  -- a least Seifert surface that can be capped off is a fibre surface if the surgery fibres
  have key : Manifold3.IsFibredOverCircle W →
      ∃ (F : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) (S : Set W),
        IsFibreSurface K F ∧ Manifold3.IsCappedOff T F S := fun h => by
    obtain ⟨F, S, hF, hg, hS⟩ := hW.exists_isCappedOff hT
    obtain ⟨g, hg'⟩ := exists_isPageFunction_of_isFibredOverCircle hT hW h hF hg
    exact ⟨F, S, hg'.isFibreSurface hg, hS⟩
  have hfib : IsFibred K → Manifold3.IsFibredOverCircle W := fun h => by
    by_cases hK : K.IsotopicB unknot.toSphere
    · exact isFibredOverCircle_of_isotopicB_unknot hK hT hW
    · exact isFibredOverCircle_of_isFibred hK hT hW h
  refine ⟨⟨fun h => key (hfib h), fun F S hF hS => ?_⟩, fun p Φ _ hp => ?_, fun h =>
    ⟨exists_isFibreSurface_disc_of_isotopicB_unknot h,
      nonempty_homeomorph_circle_prod_sphere_of_isotopicB_unknot h hT hW⟩⟩
  · exact exists_isFiberBundle_of_isFibreSurface hT hW hF hS
  · have hfibW : Manifold3.IsFibredOverCircle W := by
      by_cases hK : K.IsotopicB unknot.toSphere
      · exact isFibredOverCircle_of_isotopicB_unknot hK hT hW
      · exact isFibredOverCircle_of_isFiberBundle hK hT hW hp
    obtain ⟨F₀, S₀, hF₀, hS₀⟩ := key hfibW
    refine ⟨hF₀.isFibred, fun _ => ?_⟩
    -- the fibre is a compact surface
    obtain ⟨_⟩ := hW.nonempty_chartedSpace
    obtain ⟨_, _⟩ := hW.compactSpace_and_t2Space
    have : SecondCountableTopology W :=
      ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) W
    have hΦ : TopManifold.IsTopologicalManifold 2 Φ := hp.isTopologicalManifold_two fun w =>
      ⟨chartAt (EuclideanSpace ℝ (Fin 3)) w, mem_chart_source _ w⟩
    obtain ⟨_, hf⟩ := hp.exists_isClosedEmbedding
    have := hf.compactSpace
    have hS : ∀ (F : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) (S : Set W),
        IsFibreSurface K F → Manifold3.IsCappedOff T F S → Nonempty (Φ ≃ₜ S) := fun F S hF hS => by
      obtain ⟨q, z, hq, -⟩ := exists_isFiberBundle_of_isFibreSurface hT hW hF hS
      have h := isOfType_of_isCappedOff hW (isOfType_of_isFibreSurface hF) hS
      have := h.compactSpace
      have := h.connectedSpace
      exact nonempty_homeomorph_of_isFiberBundle hT hW hΦ h.isTopologicalManifold hp hq
    obtain ⟨e⟩ := hS F₀ S₀ hF₀ hS₀
    exact ⟨(isOfType_of_isCappedOff hW (isOfType_of_isFibreSurface hF₀) hS₀).of_homeomorph e.symm,
      hS⟩

end ComparisonTheorems.ZeroSurgery
