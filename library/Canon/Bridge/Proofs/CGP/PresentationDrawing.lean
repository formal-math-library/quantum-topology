/-
The drawing of a ribbon graph that a surgery presentation gives.
-/
import Canon.Bridge.Proofs.CGP.Graph.WithoutAnnuli
import Canon.Bridge.Proofs.CGP.PresentationMeridian
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.RibbonGraph.InManifold

/-!
# The drawing of a presented graph

The rest of a surgery presentation, its ribbons off the link and its coupons, is a diagram off
the link; followed by the surgery map it is a drawing of the presented ribbon graph.

## Main definitions and results

* `CGP.IsSurgeryPresentation.rest`, `CGP.IsSurgeryPresentation.drawing`
* `CGP.IsSurgeryPresentation.drawing_graph`: it draws the presented graph.
* `CGP.IsSurgeryPresentation.image_union_rest`,
  `CGP.IsSurgeryPresentation.disjoint_image_rest`: the link and the rest make up the drawing.
-/

open CategoryTheory Set Function
open scoped Manifold ContDiff

noncomputable section

namespace CGP

open Metric

variable {C : Type*} [Category C] [MonoidalCategory C] [RightRigidCategory C]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {n : ℕ}
  {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {Tb : Knot.Tube L}
  {φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}
  {Λ : RibbonGraphB.Diagram (RibbonGraphB.Boundary.empty : RibbonGraphB.Boundary C)
    RibbonGraphB.Boundary.empty}
  {κ : Fin n → Fin Λ.graph.ribbons} {T : RibbonGraphB.InManifold C o}

/-- The annuli over the link are annuli. -/
theorem IsSurgeryPresentation.annular_of_mem (h : IsSurgeryPresentation Tb φ Λ κ T) :
    ∀ ρ ∈ Finset.univ.image κ, Λ.graph.annular ρ = true := fun ρ hρ => by
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hρ
  exact (h.2.2.1 i).1

/-- The rest of a presentation: the diagram without the annuli over the link. -/
def IsSurgeryPresentation.rest (h : IsSurgeryPresentation Tb φ Λ κ T) :
    RibbonGraphB.Diagram (RibbonGraphB.Boundary.empty : RibbonGraphB.Boundary C)
      RibbonGraphB.Boundary.empty :=
  Λ.withoutAnnuli h.annular_of_mem

/-- A point of the rest lies on none of the annuli over the link. -/
theorem IsSurgeryPresentation.ne_of_mem_rest (h : IsSurgeryPresentation Tb φ Λ κ T)
    {p : ℝ × ℝ × ℝ} (hp : p ∈ h.rest.support) (i : Fin n) (t : ℝ) :
    p ≠ Λ.strand (κ i) t := by
  have hκ : κ i ∈ Finset.univ.image κ := Finset.mem_image_of_mem κ (Finset.mem_univ i)
  rw [IsSurgeryPresentation.rest, RibbonGraphB.Diagram.support_withoutAnnuli] at hp
  rcases hp with hp | hp
  · simp only [mem_iUnion, Finset.mem_compl] at hp
    obtain ⟨ρ, hρ, s, hs, rfl⟩ := hp
    exact Λ.strand_ne_of_notMem h.annular_of_mem hρ hκ hs t
  · obtain ⟨c, q, hq, rfl⟩ := mem_iUnion.1 hp
    intro e
    rw [← Λ.strand_fract (h.2.2.1 i).1] at e
    obtain ⟨b, top, hl, -⟩ := Λ.strand_plaque _ c _ q
      ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩ hq e.symm
    exact Λ.graph.annular_not_leg _ _ _ _ (h.2.2.1 i).1 hl

/-- The link of the annuli misses the rest. -/
theorem IsSurgeryPresentation.disjoint_image_rest (h : IsSurgeryPresentation Tb φ Λ κ T) :
    Disjoint (Λ.annuliLink h.2.1 fun j => (h.2.2.1 j).1).toLink.image
      (Skein.ofCoords3 '' h.rest.support) := by
  rw [Set.disjoint_left]
  rintro x hx ⟨p, hp, rfl⟩
  obtain ⟨i, t, hit⟩ := mem_iUnion.1 hx
  exact h.ne_of_mem_rest hp i t (RibbonGraphB.injective_ofCoords3 hit).symm

/-- The link of the annuli and the rest make up the drawing. -/
theorem IsSurgeryPresentation.image_union_rest (h : IsSurgeryPresentation Tb φ Λ κ T) :
    (Λ.annuliLink h.2.1 fun j => (h.2.2.1 j).1).toLink.image ∪
      Skein.ofCoords3 '' h.rest.support = Skein.ofCoords3 '' Λ.support := by
  apply Subset.antisymm
  · refine union_subset (fun x hx => ?_) (image_mono fun p hp => ?_)
    · obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hx
      exact mem_image_of_mem _ (Λ.strand_mem_support_or _ (Or.inl (h.2.2.1 i).1))
    · rw [IsSurgeryPresentation.rest, RibbonGraphB.Diagram.support_withoutAnnuli] at hp
      rcases hp with hp | hp
      · simp only [mem_iUnion] at hp
        obtain ⟨ρ, -, hp⟩ := hp
        exact Or.inl (mem_iUnion.2 ⟨ρ, hp⟩)
      · exact Or.inr hp
  · rintro x ⟨p, hp, rfl⟩
    rcases hp with hp | hp
    · obtain ⟨ρ, s, hs, rfl⟩ := mem_iUnion.1 hp
      by_cases hρ : ρ ∈ Finset.univ.image κ
      · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hρ
        exact Or.inl (mem_iUnion.2 ⟨i, s, rfl⟩)
      · refine Or.inr (mem_image_of_mem _ ?_)
        rw [IsSurgeryPresentation.rest, RibbonGraphB.Diagram.support_withoutAnnuli]
        exact Or.inl (mem_iUnion₂.2 ⟨ρ, Finset.mem_compl.2 hρ, s, hs, rfl⟩)
    · refine Or.inr (mem_image_of_mem _ ?_)
      rw [IsSurgeryPresentation.rest, RibbonGraphB.Diagram.support_withoutAnnuli]
      exact Or.inr hp

/-- The rest lies off the link in the sphere. -/
theorem IsSurgeryPresentation.mem_complement_sphereChart (h : IsSurgeryPresentation Tb φ Λ κ T)
    {p : ℝ × ℝ × ℝ} (hp : p ∈ h.rest.support) : sphereChart p ∈ L.complement := fun hm => by
  rw [← h.sphereImage_eq, sphereChart_eq_stereoInv, ← Knot.toSphereThree_eq_stereoInv] at hm
  exact h.disjoint_image_rest.notMem_of_mem_right (mem_image_of_mem _ hp)
    (Canon.toSphereThree_injective.mem_set_image.1 hm)

/-- The inverse projection in coordinates, as a function. -/
private theorem sphereChart_eq : sphereChart = fun p => Knot.stereoInv (Skein.ofCoords3 p) :=
  funext sphereChart_eq_stereoInv

/-- The surgery map is smooth off the link and preserves orientation there. -/
private theorem preservesAt_of_notMem (h : IsSurgeryPresentation Tb φ Λ κ T)
    {q : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (hq : q ∈ L.complement) :
    ContMDiffAt (𝓡 3) (𝓡 3) ∞ φ q ∧ (Manifold.sphereOrientation 3).PreservesAt o φ q := by
  obtain ⟨-, -, -, -, -, -, hsm, ⟨oU, hoU, hoU'⟩, -⟩ := h.1
  have hat : ContMDiffAt (𝓡 3) (𝓡 3) ∞ φ q :=
    (contMDiffAt_subtype_iff (U := L.complement) (x := ⟨q, hq⟩)).1 (hsm _)
  exact ⟨hat, Manifold.Orientation.PreservesAt.of_comp_right
    (j := (Subtype.val : L.complement → _)) (hoU ⟨q, hq⟩) (hoU' ⟨q, hq⟩)
    (hat.mdifferentiableAt (by simp))
    ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))⟩

/-- **The drawing of the presented graph**: the rest, off the link, followed by the surgery
map. -/
def IsSurgeryPresentation.drawing (h : IsSurgeryPresentation Tb φ Λ κ T) :
    RibbonGraphB.InManifold.Drawing C o :=
  RibbonGraphB.InManifold.Drawing.mk h.rest (sphereChart ⁻¹' L.complement) (φ ∘ sphereChart)
    (L.complement.isOpen.preimage
      (sphereChart_eq ▸ RibbonGraphB.contMDiff_stereoInv_ofCoords3.continuous))
    (fun _ hp => h.mem_complement_sphereChart hp)
    (fun p hp => by
      refine ((preservesAt_of_notMem h hp).1.comp p ?_).contMDiffWithinAt
      rw [sphereChart_eq]
      exact RibbonGraphB.contMDiff_stereoInv_ofCoords3 p)
    (fun p hp q hq e => by
      have hpq := h.1.injOn hp hq e
      rw [sphereChart_eq] at hpq
      exact RibbonGraphB.injective_stereoInv_ofCoords3 hpq)
    (fun p hp => by
      refine ((preservesAt_of_notMem h hp).2).comp ?_
        ((preservesAt_of_notMem h hp).1.mdifferentiableAt (by simp)) ?_
      · rw [sphereChart_eq]
        exact RibbonGraphB.preserves_stereoInv_ofCoords3 p
      · rw [sphereChart_eq]
        exact (RibbonGraphB.contMDiff_stereoInv_ofCoords3 p).mdifferentiableAt (by simp))

/-- **The drawing draws the presented graph.** -/
theorem IsSurgeryPresentation.drawing_graph (h : IsSurgeryPresentation Tb φ Λ κ T) :
    h.drawing.graph = T := by
  refine RibbonGraphB.InManifold.ext_figure ?_
  rw [RibbonGraphB.InManifold.Drawing.figure_graph, h.2.2.2]
  show RibbonGraphB.Figure.image (𝓡 3) (φ ∘ sphereChart) (Λ.withoutAnnuli h.annular_of_mem).figure
    = _
  rw [RibbonGraphB.Diagram.figure_withoutAnnuli]
  refine congrArg (RibbonGraphB.Figure.image (𝓡 3) (φ ∘ sphereChart)) (Prod.ext ?_ rfl)
  refine Set.ext fun z => and_congr Iff.rfl ?_
  simp only [Finset.mem_image, Finset.mem_univ, true_and, forall_exists_index,
    forall_apply_eq_imp_iff]

end CGP
