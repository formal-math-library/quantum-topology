/-
A handlebody cut along discs with prescribed boundary curves.
-/
import Canon.Lemmas.BorderedFloer.Gluing.Proofs.CutBallHandlebody
import Canon.Lemmas.FurtherProofs.LensRecognition.Proofs.HandlebodyCurves

/-!
# Handlebodies cut along prescribed curves

Curves of the boundary of a handlebody which are null-homotopic in it, `g` of them with connected
complement, are the curves of a cut ball.

## Main results

* `BorderedFloer.Gluing.exists_isBallCut_of_loops`;
* `BorderedFloer.Gluing.exists_isBallCut_of_discs`: the same for curves bounding discs.
-/

noncomputable section

open Set Metric Function Topology

namespace BorderedFloer.Gluing

private abbrev E2 := EuclideanSpace ℝ (Fin 2)
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {Z Y : Type*} [TopologicalSpace Z] [TopologicalSpace Y] [T2Space Y] {φ : Z → Y}
  {A W C : Set Z} {W' : Set Y}

omit [TopologicalSpace Z] [TopologicalSpace Y] [T2Space Y] in
/-- A map injective on a set keeps its disjoint parts disjoint. -/
theorem disjoint_image_of_injOn {B : Set Z} (hφ : InjOn φ W) (hB : B ⊆ W) (hC : C ⊆ W)
    (h : Disjoint B C) : Disjoint (φ '' B) (φ '' C) := by
  rw [disjoint_left]
  rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, e⟩
  exact disjoint_left.1 h hx (hφ (hC hy) (hB hx) e ▸ hy)

/-- A map injective on a surface carries its simple closed curves to such curves of the image. -/
theorem isSimpleClosedCurve_image (hφc : ContinuousOn φ A) (hφi : InjOn φ A) (hWA : W ⊆ A)
    (hCW : C ⊆ W) (hφW : φ '' W = W')
    (h : Surface.IsSimpleClosedCurve (Subtype.val ⁻¹' C : Set W)) :
    Surface.IsSimpleClosedCurve (Subtype.val ⁻¹' (φ '' C) : Set W') := by
  obtain ⟨γ, hγ, hγr⟩ := h
  have hcc : Continuous fun u => φ (γ u) :=
    hφc.comp_continuous (continuous_subtype_val.comp hγ.continuous) fun u => hWA (γ u).2
  have hinj : Injective fun u => φ (γ u) := fun u v e =>
    hγ.injective (Subtype.ext (hφi (hWA (γ u).2) (hWA (γ v).2) e))
  refine ⟨fun u => ⟨φ (γ u), hφW ▸ mem_image_of_mem φ (γ u).2⟩, ?_, ?_⟩
  · exact IsEmbedding.subtypeVal.of_comp_iff.1 (hcc.isClosedEmbedding hinj).isEmbedding
  · ext ⟨y, hy⟩
    simp only [mem_range, mem_preimage, Subtype.mk.injEq]
    constructor
    · rintro ⟨u, rfl⟩
      exact mem_image_of_mem φ (hγr.le (mem_range_self u))
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨u, hu⟩ := hγr.ge (show (⟨z, hCW hz⟩ : W) ∈ _ from hz)
      exact ⟨u, by rw [hu]⟩

omit [T2Space Y] in
/-- A map injective on a surface keeps it connected off curves. -/
theorem isConnected_image_sdiff {κ : Sort*} {D : κ → Set Z} (hφc : ContinuousOn φ A)
    (hφi : InjOn φ A) (hWA : W ⊆ A) (hD : ∀ i, D i ⊆ W) (hφW : φ '' W = W')
    (h : IsConnected (W \ ⋃ i, D i)) : IsConnected (W' \ ⋃ i, φ '' D i) := by
  rw [← hφW, ← image_iUnion, ← (hφi.mono hWA).image_sdiff_subset (iUnion_subset hD)]
  exact h.image φ (hφc.mono (sdiff_subset.trans hWA))

/-- **A handlebody is cut into a ball along null-homotopic curves.** -/
theorem exists_isBallCut_of_loops {X : Type*} [TopologicalSpace X] [T2Space X] {ι : Type*} {g : ℕ}
    {U F : Set X} (hFU : F ⊆ U) (Φ : U ≃ₜ Manifold3.handlebody g)
    (hΦ : ∀ x : U, (x : X) ∈ F ↔ (Φ x : ℂ × ℝ) ∈ frontier (Manifold3.handlebody g))
    {c : ι → Set X} (σ : Fin g ≃ ι)
    (hloop : ∀ i, ∃ f : C(Circle, U), f.Nullhomotopic ∧ Injective f ∧ (∀ u, (f u : X) ∈ F) ∧
      (range fun u => (f u : X)) = c i)
    (hd : Pairwise fun i j => Disjoint (c i) (c j)) (hk : IsConnected (F \ ⋃ i, c i)) :
    ∃ (G : E3 → X) (d : ι × Bool → E2 → E3), IsBallCut U F c G d := by
  obtain ⟨P⟩ := FurtherProofs.nonempty_cuttingMap_of_curves hFU Φ hΦ (c := c ∘ σ)
    (fun i => by
      obtain ⟨f, -, -, hfF, hfc⟩ := hloop (σ i)
      exact hfc.ge.trans (range_subset_iff.2 hfF))
    (fun i => by
      obtain ⟨f, -, hfi, hfF, hfc⟩ := hloop (σ i)
      convert Surface.isSimpleClosedCurve_range_of_injective
        (⟨fun u => ⟨f u, hfF u⟩, by fun_prop⟩ : C(Circle, F))
        (fun u v h => hfi (Subtype.ext (congrArg Subtype.val h :))) using 1
      rw [comp_apply, ← hfc]
      ext x
      exact ⟨fun ⟨u, hu⟩ => ⟨u, Subtype.ext hu⟩, fun ⟨u, hu⟩ => ⟨u, congrArg Subtype.val hu⟩⟩)
    (fun i j hij => hd (σ.injective.ne hij))
    (by rwa [show (⋃ i, (c ∘ σ) i) = ⋃ i, c i from σ.surjective.iUnion_comp c])
    fun i => by
      obtain ⟨f, hf, hfi, -, hfc⟩ := hloop (σ i)
      exact ⟨f, hf, hfi, hfc.ge⟩
  obtain ⟨G, d, h⟩ : ∃ G d, IsBallCut U F ((c ∘ σ) ∘ σ.symm) G d :=
    ⟨_, _, (isBallCut_of_cuttingMap P).reindex σ.symm⟩
  rw [comp_assoc, σ.self_comp_symm, comp_id] at h
  exact ⟨G, d, h⟩

/-- The boundary circle of an embedded disc is null-homotopic. -/
theorem exists_loop_of_disc {X : Type*} [TopologicalSpace X] {U c : Set X}
    {D : closedBall (0 : ℂ) 1 → X} (hD : IsEmbedding D) (hDU : range D ⊆ U)
    (hDc : D '' {z | ‖(z : ℂ)‖ = 1} = c) :
    ∃ f : C(Circle, U), f.Nullhomotopic ∧ Injective f ∧ (range fun u => (f u : X)) = c := by
  let D' : C(closedBall (0 : ℂ) 1, U) := ⟨fun z => ⟨D z, hDU (mem_range_self z)⟩,
    hD.continuous.subtype_mk _⟩
  let k : C(Circle, closedBall (0 : ℂ) 1) := ⟨Circle.toClosedBall, by fun_prop⟩
  refine ⟨D'.comp k, (Circle.nullhomotopic_iff_exists_extension_closedBall _).2
    ⟨D', fun _ => rfl⟩, fun u v h => ?_, ?_⟩
  · exact Subtype.ext (congrArg Subtype.val (hD.injective (congrArg Subtype.val h)) :)
  · rw [← hDc]
    refine Subset.antisymm (range_subset_iff.2 fun u => ⟨k u, u.norm_coe, rfl⟩) ?_
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨⟨z, mem_sphere_zero_iff_norm.2 hz⟩, rfl⟩

/-- **A handlebody is cut into a ball along curves bounding discs.** -/
theorem exists_isBallCut_of_discs {X : Type*} [TopologicalSpace X] [T2Space X] {ι : Type*} {g : ℕ}
    {U F : Set X} (hFU : F ⊆ U) (Φ : U ≃ₜ Manifold3.handlebody g)
    (hΦ : ∀ x : U, (x : X) ∈ F ↔ (Φ x : ℂ × ℝ) ∈ frontier (Manifold3.handlebody g))
    {c : ι → Set X} (σ : Fin g ≃ ι)
    (hdisc : ∀ i, ∃ D : closedBall (0 : ℂ) 1 → X, IsEmbedding D ∧ range D ⊆ U ∧
      (∀ z, D z ∈ F ↔ ‖(z : ℂ)‖ = 1) ∧ D '' {z | ‖(z : ℂ)‖ = 1} = c i)
    (hd : Pairwise fun i j => Disjoint (c i) (c j)) (hk : IsConnected (F \ ⋃ i, c i)) :
    ∃ (G : E3 → X) (d : ι × Bool → E2 → E3), IsBallCut U F c G d :=
  exists_isBallCut_of_loops hFU Φ hΦ σ (fun i => by
    obtain ⟨D, hD, hDU, hDF, hDc⟩ := hdisc i
    obtain ⟨f, hf, hfi, hfc⟩ := exists_loop_of_disc hD hDU hDc
    refine ⟨f, hf, hfi, fun u => ?_, hfc⟩
    obtain ⟨z, hz, hzu⟩ := hDc.ge (hfc.le (mem_range_self u))
    exact hzu ▸ (hDF z).2 hz) hd hk

end BorderedFloer.Gluing
