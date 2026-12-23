/-
The mirror images of the tubes of a graph clasper are its tubes for the opposite orientation.
-/
import Canon.Clasper.Graph
import Canon.Lemmas.Clasper.GraphLink.Shrink
import Canon.Lemmas.Clasper.SurgeryTube
import Canon.Lemmas.Manifold.Orientation.Diffeomorph
import Canon.Lemmas.Manifold.Orientation.Frame
import Canon.Lemmas.Manifold.Orientation.Neg
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.Manifold3.SolidTorusOrientation

/-!
# The other sense of the clasps and of the Borromean rings

The framed link of a graph clasper is drawn once, in the standard model.  Its mirror image in the
plane of the surface has the opposite clasps and the opposite Borromean rings.  A star chart
composed with this reflection is a star chart for the opposite orientation of the manifold, so the
mirrored tubes of a graph clasper are its tubes in the manifold with the opposite orientation.

* `Checks.MirrorTubes.isAtlas_mirror`: the reflected atlas.
* `Checks.MirrorTubes.mirror`: the same surface in the manifold with the opposite orientation.
* `Checks.MirrorTubes.isSurgeryTube_mirror_iff`: its tubes are the mirrored ones.
-/

open Clasper Set
open scoped Manifold ContDiff

noncomputable section

namespace Checks.MirrorTubes

/-- The reflection in the plane of the disc is smooth. -/
theorem contDiff_mirrorHeight : ContDiff ℝ ∞ (mirrorHeight true) :=
  contDiff_fst.neg.prodMk contDiff_snd

/-- The reflection in the plane of the disc reverses orientation. -/
theorem preservesAt_mirrorHeight (p : ℝ × ℂ) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex).PreservesAt
      (-Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex)
      (mirrorHeight true) p := by
  let L : (ℝ × ℂ) ≃L[ℝ] ℝ × ℂ :=
    (ContinuousLinearEquiv.neg ℝ).prodCongr (ContinuousLinearEquiv.refl ℝ ℂ)
  have hL : ∀ q, L q = (-q.1, q.2) := fun q => rfl
  have hdet : Manifold3.realComplexBasis.det (fun i => L (Manifold3.realComplexBasis i)) < 0 := by
    rw [Module.Basis.det_apply, Matrix.det_fin_three]
    simp [hL, Module.Basis.toMatrix_apply, Manifold3.realComplexBasis_zero,
      Manifold3.realComplexBasis_one, Manifold3.realComplexBasis_two,
      Manifold3.realComplexBasis_repr_zero, Manifold3.realComplexBasis_repr_one,
      Manifold3.realComplexBasis_repr_two]
  refine Manifold.Orientation.preservesAt_neg_of_basis_det_neg
    Manifold3.finrank_real_prod_complex Manifold3.finrank_real_prod_complex
    Manifold3.realComplexBasis Manifold3.realComplexBasis
    Manifold3.stdOrientationRealComplex_eq Manifold3.stdOrientationRealComplex_eq ?_
  have e : mfderiv 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) (mirrorHeight true) p = (L : ℝ × ℂ →L[ℝ] ℝ × ℂ) :=
    mfderiv_eq_fderiv.trans L.fderiv
  erw [e]
  exact hdet

/-- The reflection in the plane of the disc preserves the domains of the star charts. -/
theorem mirrorHeight_mem_chartDomain {nl nd nn : ℕ} {c : Fin nl ⊕ Fin nd ⊕ Fin nn} {p : ℝ × ℂ}
    (hp : p ∈ chartDomain c) : mirrorHeight true p ∈ chartDomain c := by
  have key : ∀ q ∈ diskLeafDomain, mirrorHeight true q ∈ diskLeafDomain := fun q hq =>
    hq.imp (fun h => ⟨(abs_mirrorHeight_fst true q).1.trans_lt h.1, h.2⟩)
      fun h => ⟨(abs_mirrorHeight_fst true q).1.trans_lt h.1, h.2⟩
  rcases c with l | d | v
  · exact ⟨key p hp.1, hp.2⟩
  · exact key p hp
  · exact mirrorHeight_mem_nodeDomain true hp

/-- The reflection in the plane of the disc commutes with the symmetries of the bands. -/
theorem mirrorHeight_stdFlip (b : Bool) (p : ℝ × ℂ) :
    mirrorHeight true (stdFlip b p) = stdFlip b (mirrorHeight true p) := by
  cases b <;> simp [mirrorHeight, stdFlip]

/-- The points of the plane of the disc are their own mirror images. -/
theorem mirrorHeight_of_fst_eq_zero {p : ℝ × ℂ} (hp : p.1 = 0) : mirrorHeight true p = p :=
  Prod.ext (by simp [mirrorHeight, hp]) rfl

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {o : Manifold.Orientation I M} {γ : Set M}

/-- **The reflected star charts are an atlas for the opposite orientation.** -/
theorem isAtlas_mirror {nl nd nn ne : ℕ} {leaf : Fin nl → Set M} {diskLeaf : Fin nd → Set M}
    {node : Fin nn → Set M} {edge : Fin ne → Set M}
    {ends : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3 ≃ Fin ne × Bool} {twist : Fin ne → Bool}
    {χ : Fin nl ⊕ Fin nd ⊕ Fin nn → ℝ × ℂ → M}
    (h : IsAtlas o γ leaf diskLeaf node edge ends twist χ) :
    IsAtlas (-o) γ leaf diskLeaf node edge ends twist fun c => χ c ∘ mirrorHeight true := by
  obtain ⟨hs, ho, hl, hd, hv, he, hi, hlγ, hvγ, hdγ⟩ := h
  have himg : ∀ c (S : Set (ℝ × ℂ)), (∀ p ∈ S, p.1 = 0) →
      (χ c ∘ mirrorHeight true) '' S = χ c '' S := fun c S hS =>
    image_congr fun p hp => congrArg (χ c) (mirrorHeight_of_fst_eq_zero (hS p hp))
  refine ⟨fun c => (hs c).comp contDiff_mirrorHeight.contMDiff.contMDiffOn
      fun p hp => mirrorHeight_mem_chartDomain hp,
    fun c p hp => ⟨(ho c _ (mirrorHeight_mem_chartDomain hp)).1, ?_⟩,
    fun l => (hl l).trans (himg _ _ fun p hp => hp.1.1).symm,
    fun d => (hd d).trans (himg _ _ fun p hp => hp.1).symm,
    fun v => (hv v).trans (himg _ _ fun p hp => hp.1).symm,
    fun x => (he x).trans (himg _ _ ?_).symm, fun c c' p p' hp hp' => ?_,
    fun l p hp => hlγ l _ (mirrorHeight_mem_chartDomain (c := Sum.inl l) (nd := nd) (nn := nn) hp),
    fun v p hp => hvγ v _ (mirrorHeight_mem_nodeDomain true hp), fun d => ?_⟩
  · have hp' := mirrorHeight_mem_chartDomain hp
    exact Manifold.Orientation.PreservesAt.comp
      (Manifold.Orientation.preservesAt_neg_neg_iff.2 (ho c _ hp').2) (preservesAt_mirrorHeight p)
      (((hs c).contMDiffAt ((isOpen_chartDomain c).mem_nhds hp')).mdifferentiableAt (by simp))
      (contDiff_mirrorHeight.contMDiff.mdifferentiableAt (by simp))
  · rintro _ ⟨q, hq, rfl⟩
    exact hq.1
  · refine (hi c c' _ _ (mirrorHeight_mem_chartDomain hp) (mirrorHeight_mem_chartDomain hp')).trans
      (or_congr (and_congr_right fun _ => ?_) ?_)
    · exact (Function.LeftInverse.injective (mirrorHeight_mirrorHeight true)).eq_iff
    · refine exists_congr fun x => exists_congr fun y => and_congr_right fun _ =>
        and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => ?_
      have key : ∀ p p' : ℝ × ℂ, (∃ q ∈ stdOverlap, p = slotRot (endSlot x) q ∧
          p' = slotRot (endSlot y) (stdFlip (twist (ends x).1) q)) →
          ∃ q ∈ stdOverlap, mirrorHeight true p = slotRot (endSlot x) q ∧
            mirrorHeight true p' = slotRot (endSlot y) (stdFlip (twist (ends x).1) q) := by
        rintro _ _ ⟨q, ⟨h1, h2, h3, h4⟩, rfl, rfl⟩
        exact ⟨mirrorHeight true q, ⟨(abs_mirrorHeight_fst true q).1.trans_lt h1, h2, h3, h4⟩, rfl,
          by rw [mirrorHeight_slotRot, mirrorHeight_stdFlip]⟩
      exact ⟨fun h => by simpa only [mirrorHeight_mirrorHeight] using key _ _ h, key p p'⟩
  · obtain ⟨F, hF, h⟩ := hdγ d
    exact ⟨F, hF, fun p hp => h _ (mirrorHeight_mem_chartDomain (c := Sum.inr (Sum.inl d))
      (nl := nl) (nn := nn) hp)⟩

/-- A graph clasper in the manifold with the opposite orientation: the same surface. -/
def mirror (G : GraphClasper o γ) : GraphClasper (-o) γ where
  numLeaves := G.numLeaves
  numDiskLeaves := G.numDiskLeaves
  numNodes := G.numNodes
  numEdges := G.numEdges
  leaf := G.leaf
  diskLeaf := G.diskLeaf
  node := G.node
  edge := G.edge
  exists_atlas' := let ⟨ends, twist, _, h⟩ := G.exists_atlas'; ⟨ends, twist, _, isAtlas_mirror h⟩

/-- **The mirrored tubes of a graph clasper are its tubes for the opposite orientation**: the
other choice of the clasps and of the Borromean rings is that of the manifold reversed. -/
theorem isSurgeryTube_mirror_iff (G : GraphClasper o γ) (N : Set M)
    (κ : Fin G.numEdges × Bool → ℝ × ℂ → M) : (mirror G).IsSurgeryTube N κ ↔
      ∃ (ends : Fin G.numLeaves ⊕ Fin G.numDiskLeaves ⊕ Fin G.numNodes × Fin 3 ≃
          Fin G.numEdges × Bool) (twist : Fin G.numEdges → Bool)
        (χ : Fin G.numLeaves ⊕ Fin G.numDiskLeaves ⊕ Fin G.numNodes → ℝ × ℂ → M),
        IsAtlas o γ G.leaf G.diskLeaf G.node G.edge ends twist χ ∧
        N = ⋃ c, χ c '' chartDomain c ∧
        ∀ x t w, ‖w‖ ≤ 1 → κ (ends x) (t, w) =
          χ (endConstituent x) (slotRot (endSlot x) (mirrorHeight true (stdTube (t, w)))) := by
  have hN : ∀ (χ : Fin G.numLeaves ⊕ Fin G.numDiskLeaves ⊕ Fin G.numNodes → ℝ × ℂ → M),
      ⋃ c, (χ c ∘ mirrorHeight true) '' chartDomain c = ⋃ c, χ c '' chartDomain c := fun χ =>
    iUnion_congr fun c => by
      rw [image_comp]
      congr 1
      exact Subset.antisymm (image_subset_iff.2 fun p hp => mirrorHeight_mem_chartDomain hp)
        fun p hp => ⟨_, mirrorHeight_mem_chartDomain hp, mirrorHeight_mirrorHeight true p⟩
  constructor
  · rintro ⟨ends, twist, χ, h, rfl, hκ⟩
    have h' := isAtlas_mirror h
    rw [Manifold.Orientation.neg_neg] at h'
    refine ⟨ends, twist, fun c => χ c ∘ mirrorHeight true, h', (hN χ).symm,
      fun x t w hw => (hκ x t w hw).trans (congrArg (χ (endConstituent x)) ?_)⟩
    rw [mirrorHeight_slotRot, mirrorHeight_mirrorHeight]
    rfl
  · rintro ⟨ends, twist, χ, h, rfl, hκ⟩
    exact ⟨ends, twist, fun c => χ c ∘ mirrorHeight true, isAtlas_mirror h, (hN χ).symm, hκ⟩

end Checks.MirrorTubes

end
