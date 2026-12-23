import Canon.Bridge.Proofs.Surface.DehnNielsenBaer.Inner
import Canon.DefectTQFT.AGS.MappingClassAction
import Canon.DefectTQFT.AGS.MappingClassAction.Proofs.DiscComplement
import Canon.Lemmas.DefectTQFT.AGS.StandardModelGroup
import Canon.Lemmas.FurtherTheory.FatGraph.Plaquette
import Canon.Lemmas.Surface.TypeCompact

/-!
# The fundamental group of a closed surface with a fat graph

On a closed surface of positive genus with a fat graph there is a point and a disc around it such
that the loops of the graph, moved off the point, generate the group of the complement freely,
the loop around the cilium being, up to a path, the rim of the disc.  So in the surface they
generate with this one relation.

## Main results

* `DefectTQFT.AGS.exists_graphModel`: the point, the disc and the loops.
* `DefectTQFT.AGS.surjective_map_graphClassHom`, `DefectTQFT.AGS.ker_map_graphClassHom`: the
  group of the closed surface.
-/

open Set Function Metric Topology FactorizationHomology
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace DefectTQFT.AGS

/-- A homeomorphism induces a bijection of the fundamental groups. -/
theorem bijective_concat_map {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (h : X ≃ₜ Y)
    {x : X} {y : Y} (hxy : (h : C(X, Y)) x = y) :
    Bijective (FundamentalGroup.Concat.map (h : C(X, Y)) hxy) := by
  subst hxy
  have h1 : ∀ a : FundamentalGroup.Concat X x,
      FundamentalGroup.Concat.map (h : C(X, Y)) rfl a =
        MulOpposite.op (FundamentalGroup.map (h : C(X, Y)) x a.unop) := fun a => by
    induction a using MulOpposite.rec' with | _ a =>
    induction a using Quotient.inductionOn with | _ a =>
    exact map_concat_mk (h : C(X, Y)) a
  rw [show ⇑(FundamentalGroup.Concat.map (h : C(X, Y)) (rfl : (h : C(X, Y)) x = _)) =
    MulOpposite.op ∘ FundamentalGroup.map (h : C(X, Y)) x ∘ MulOpposite.unop from funext h1]
  exact MulOpposite.op_bijective.comp
    ((FundamentalGroup.map_homeomorph_bijective h x).comp MulOpposite.unop_bijective)

/-- The image of the class of a loop at the propositionally equal point. -/
theorem map_concat_mk_cast {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (φ : C(X, Y))
    {x : X} {y : Y} (h : φ x = y) (l : Path x x) :
    FundamentalGroup.Concat.map φ h (FundamentalGroup.Concat.mk l) =
      FundamentalGroup.Concat.mk ((l.map φ.continuous).cast h.symm h.symm) := by
  subst h
  rw [map_concat_mk]
  rfl

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S]
  [CompactSpace S] [T2Space S] {o : Manifold.Orientation (𝓡 2) S} {g : ℕ}

/-- **The loops of a fat graph off a point.** -/
theorem exists_graphModel (hg : 0 < g) (hS : Surface.IsOfType S g 0 0)
    (e : FatGraph (standardPattern g) o) :
    ∃ (D : EuclideanSpace ℝ (Fin 2) → S)
      (P : C(GluingPattern.Carrier.{0} (standardPattern g), ↥({D 0}ᶜ : Set S)))
      (x : ↥({D 0}ᶜ : Set S)) (w : Path (P (basePoint (standardPattern g))) x) (ℓ : Path x x)
      (hP : (P (basePoint (standardPattern g)) : S) = e.toMap (basePoint (standardPattern g))),
      IsOpenEmbedding D ∧
      (∀ t : I, (ℓ t : S) = D !₂[Real.cos (2 * Real.pi * t), Real.sin (2 * Real.pi * t)]) ∧
      Bijective ((FundamentalGroup.Concat.map P rfl).comp (graphClassHom (standardPattern g))) ∧
      FundamentalGroup.Concat.map P rfl (graphClassHom (standardPattern g) (boundaryWord g)) =
        FundamentalGroup.Concat.mk ((w.trans ℓ).trans w.symm) ∧
      (∀ a, FundamentalGroup.Concat.map ⟨Subtype.val, continuous_subtype_val⟩ hP
          (FundamentalGroup.Concat.map P rfl (graphClassHom (standardPattern g) a)) =
        FundamentalGroup.Concat.map e.toMap rfl (graphClassHom (standardPattern g) a)) ∧
      Surjective ((FundamentalGroup.Concat.map e.toMap rfl).comp
        (graphClassHom (standardPattern g))) ∧
      ((FundamentalGroup.Concat.map e.toMap rfl).comp (graphClassHom (standardPattern g))).ker =
        Subgroup.normalClosure {boundaryWord g} := by
  obtain ⟨D, J, J', hD, hJ, hJr, hfar, hJ', hbij, ⟨x, w, ℓ, hℓ, hR⟩, hsurj, hker⟩ :=
    exists_standardModel_group hg
  have := hS.connectedSpace
  obtain ⟨h₁⟩ := hS.nonempty_homeomorph_closedModel
  obtain ⟨h₂⟩ := Surface.nonempty_homeomorph_closedModel_standard g
  let hmodel : S ≃ₜ Surface.standard g := h₁.trans h₂
  have : CompactSpace (Surface.standard g) :=
    isCompact_iff_compactSpace.1 (Surface.isCompact_standard g)
  have : ConnectedSpace (Surface.standard g) := hmodel.surjective.connectedSpace hmodel.continuous
  have heo := e.isFatGraphEmbedding.1
  have hK := FurtherTheory.FatGraph.nonempty_compl_homeomorph hg e.isFatGraphEmbedding
  let b := basePoint (standardPattern g)
  let i₀ : Fin (2 * g) := ⟨0, by omega⟩
  have hfar2 : ∀ i t, J (handleLoop (standardPattern g) i t) ∉ D '' closedBall 0 2 := fun i t h =>
    hfar i t (image_mono (closedBall_subset_closedBall (by norm_num)) h)
  obtain ⟨Φ, hΦ⟩ := exists_homeomorph_of_compl_disc hD hJ hJr heo hK
    ((handleLoop (standardPattern g) i₀).map J'.continuous)
    (fun t => by rw [show (((handleLoop (standardPattern g) i₀).map J'.continuous) t :
      Surface.standard g) = J (handleLoop (standardPattern g) i₀ t) from hJ' _]; exact hfar2 _ t)
    (fun h => FreeGroup.of_ne_one i₀ (hbij.1 (by
      rw [map_one, MonoidHom.comp_apply, graphClassHom, FreeGroup.lift_apply_of, map_concat_mk]
      exact congrArg MulOpposite.op (Path.Homotopic.Quotient.eq.2 h))))
  have hloop : ∀ i t, Φ (J (handleLoop (standardPattern g) i t)) =
      e.toMap (handleLoop (standardPattern g) i t) := fun i t =>
    hΦ _ fun h => hfar2 i t (image_mono ball_subset_closedBall h)
  have hb : Φ (J b) = e.toMap b := by
    have := hloop i₀ 0
    rwa [(handleLoop (standardPattern g) i₀).source] at this
  let Φ' : ↥({D 0}ᶜ : Set (Surface.standard g)) ≃ₜ ↥({Φ (D 0)}ᶜ : Set S) :=
    (Φ.image {D 0}ᶜ).trans (Homeomorph.setCongr (by rw [Φ.image_compl, image_singleton]))
  let P : C(GluingPattern.Carrier.{0} (standardPattern g), ↥({Φ (D 0)}ᶜ : Set S)) :=
    (Φ' : C(↥({D 0}ᶜ : Set (Surface.standard g)), ↥({Φ (D 0)}ᶜ : Set S))).comp J'
  have hP : ∀ m, (P m : S) = Φ (J m) := fun m => congrArg Φ (hJ' m)
  have hfree : (FundamentalGroup.Concat.map P rfl).comp (graphClassHom (standardPattern g)) =
      (FundamentalGroup.Concat.map (Φ' : C(↥({D 0}ᶜ : Set (Surface.standard g)),
        ↥({Φ (D 0)}ᶜ : Set S))) rfl).comp ((FundamentalGroup.Concat.map J' rfl).comp
          (graphClassHom (standardPattern g))) := by
    refine FreeGroup.ext_hom _ _ fun i => ?_
    simp only [MonoidHom.comp_apply, graphClassHom, FreeGroup.lift_apply_of]
    rw [map_concat_mk, map_concat_mk, map_concat_mk]
    rfl
  have hclosed : (FundamentalGroup.Concat.map e.toMap rfl).comp
      (graphClassHom (standardPattern g)) =
      (FundamentalGroup.Concat.map (Φ : C(Surface.standard g, S)) hb).comp
        ((FundamentalGroup.Concat.map J rfl).comp (graphClassHom (standardPattern g))) := by
    refine FreeGroup.ext_hom _ _ fun i => ?_
    simp only [MonoidHom.comp_apply, graphClassHom, FreeGroup.lift_apply_of]
    rw [map_concat_mk, map_concat_mk, map_concat_mk_cast]
    refine congrArg FundamentalGroup.Concat.mk (Path.ext (funext fun t => ?_))
    exact (hloop i t).symm
  have hval : ((FundamentalGroup.Concat.map (⟨Subtype.val, continuous_subtype_val⟩ :
        C(↥({Φ (D 0)}ᶜ : Set S), S)) ((hP b).trans hb)).comp
      ((FundamentalGroup.Concat.map P rfl).comp (graphClassHom (standardPattern g)))) =
      (FundamentalGroup.Concat.map e.toMap rfl).comp (graphClassHom (standardPattern g)) := by
    refine FreeGroup.ext_hom _ _ fun i => ?_
    simp only [MonoidHom.comp_apply, graphClassHom, FreeGroup.lift_apply_of]
    rw [map_concat_mk, map_concat_mk, map_concat_mk_cast]
    refine congrArg FundamentalGroup.Concat.mk (Path.ext (funext fun t => ?_))
    exact (hP _).trans (hloop i t)
  refine ⟨Φ ∘ D, P, Φ' x, w.map Φ'.continuous, ℓ.map Φ'.continuous, (hP b).trans hb,
    Φ.isOpenEmbedding.comp hD, fun t => ?_, ?_, ?_, fun a => DFunLike.congr_fun hval a, ?_, ?_⟩
  · exact congrArg Φ (hℓ t)
  · rw [hfree, MonoidHom.coe_comp]
    exact (bijective_concat_map Φ' rfl).comp hbij
  · show ((FundamentalGroup.Concat.map P rfl).comp (graphClassHom (standardPattern g)))
      (boundaryWord g) = _
    rw [hfree, MonoidHom.comp_apply, MonoidHom.comp_apply, hR, map_concat_mk]
    refine congrArg FundamentalGroup.Concat.mk (Path.ext (funext fun t => ?_))
    simp only [Path.map_coe, Function.comp_apply, Path.trans_apply, Path.symm_apply]
    split_ifs <;> rfl
  · rw [hclosed, MonoidHom.coe_comp]
    exact (bijective_concat_map Φ hb).2.comp hsurj
  · rw [hclosed, ← hker]
    ext a
    rw [MonoidHom.mem_ker, MonoidHom.mem_ker, MonoidHom.comp_apply]
    exact map_eq_one_iff _ (bijective_concat_map Φ hb).1

/-- The loops of a fat graph generate the fundamental group of the closed surface. -/
theorem surjective_map_graphClassHom (hg : 0 < g) (hS : Surface.IsOfType S g 0 0)
    (e : FatGraph (standardPattern g) o) :
    Surjective ((FundamentalGroup.Concat.map e.toMap rfl).comp
      (graphClassHom (standardPattern g))) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, h, -⟩ := exists_graphModel hg hS e
  exact h

/-- The loop around the cilium gives all relations in the closed surface. -/
theorem ker_map_graphClassHom (hg : 0 < g) (hS : Surface.IsOfType S g 0 0)
    (e : FatGraph (standardPattern g) o) :
    ((FundamentalGroup.Concat.map e.toMap rfl).comp (graphClassHom (standardPattern g))).ker =
      Subgroup.normalClosure {boundaryWord g} := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, h⟩ := exists_graphModel hg hS e
  exact h

end DefectTQFT.AGS
