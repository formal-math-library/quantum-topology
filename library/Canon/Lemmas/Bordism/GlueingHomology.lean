/-
The Lagrangian subgroup of a glueing of a marked surface, in the first homology.
-/
import Canon.AlgebraicTopology.SingularChainComplex.Homology
import Canon.Lemmas.AlgebraicTopology.CapPush
import Canon.Lemmas.Bordism.PoincareDualityMap
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.CurveGlueing.Lagrangian
import Canon.Lemmas.MixedLemmas.Duality.Closed

/-!
# The Lagrangian subgroup of a glueing, in homology

Let the marked surface `S'` be the glueing of `S` at the marked points `p` and `q`, let `Σ'` be the
space in which `p` and `q` are one point, and let `n : Σ → Σ'` and `k : Σ_c → Σ'` be the natural
maps.  The Lagrangian subgroups of `S` and `S'` are subgroups of the first cohomology groups.
Their Poincaré duals `L ⊆ H₁(Σ; ℤ)` and `L_c ⊆ H₁(Σ_c; ℤ)` satisfy `L_c = (k_*)⁻¹(n_*(L))`.

The images in `Σ'` of the two fundamental cycles differ by a boundary and a chain near the double
point, where every class of `H¹(Σ'; ℤ)` has a cocycle that vanishes.  So the duals of `k^* b` and
`n^* b` have the same image in `Σ'`.  A class of `Σ_c` whose dual dies in `Σ'` is orthogonal to all
classes that come from `Σ'`, and so it is in the subgroup, as this is Lagrangian.

## Main results

* `BordismB.ClosedOrientedManifold.surjective_poincareDualMap`: the Poincaré duality map is onto.
* `BordismB.MarkedSurface.Glueing.duals_lagrangian_eq_preimage_image`: `L_c = (k_*)⁻¹(n_*(L))`.
* `BordismB.MarkedSurface.Glueing.exists_mem_lagrangian_isPoincareDual_map`: the classes of the seam
  lie in `L_c`.
-/

open AlgebraicTopology CategoryTheory Set
open FarTopology.ConformalBlocks
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace BordismB

namespace ClosedOrientedManifold

variable {q p : ℕ}

/-- **Poincaré duality is onto**: every integral homology class of a closed oriented manifold is the
Poincaré dual of a cohomology class. -/
theorem surjective_poincareDualMap [NeZero (q + p)] (M : ClosedOrientedManifold (q + p)) :
    Function.Surjective (M.poincareDualMap (q := q) (p := p)) := by
  intro y
  obtain ⟨μ⟩ := FundamentalCycle.nonempty M
  obtain ⟨d, rfl⟩ := (ModuleCat.epi_iff_surjective _).1
    (inferInstance : Epi ((singularChainComplexB ℤ M.carrier).homologyπ q)) y
  obtain ⟨hd, hdc⟩ := cycleClass_iCycles (singularChainComplexB ℤ M.carrier) q d
  have hz := singularChainBoundary_eq_zero_of_isCycle _ hd
  obtain ⟨α, hα, a, ha⟩ := MixedLemmas.Duality.exists_cocycle_capChain_sub_eq μ.isFundamentalCycle
    (q := p) rfl hz
  let α' : singularCocyclesB ℤ M.carrier ℤ p := ⟨α, mem_singularCocycles_iff.2 hα⟩
  refine ⟨Submodule.Quotient.mk α', (isPoincareDual_iff_poincareDualMap_eq.1
    ((isPoincareDual_mk_iff α' μ.isFundamentalCycle).2 rfl)).trans ?_⟩
  refine ((cycleClass_symm_eq_iff _ _ (singularChainBoundary_capChain_cocycle α'
    μ.isFundamentalCycle) hz).2 ⟨a, ha⟩).trans ?_
  rw [LinearEquiv.symm_apply_apply]
  exact hdc

/-- The image of the Poincaré dual of a pulled back class of a surface is the class of the cap
product with the image of a fundamental cycle. -/
theorem map_poincareDualMap_map (M : ClosedOrientedManifold 2) {Y : Type} [TopologicalSpace Y]
    (f : C(M.carrier, Y)) (α : singularCocyclesB ℤ Y ℤ 1) {μ : singularChain M.carrier 2}
    (hμ : Manifold.IsFundamentalCycle M.orientation μ) :
    ((singularHomologyB ℤ 1).map (TopCat.ofHom f)).hom
        (M.poincareDualMap (q := 1) (p := 1)
          (singularCohomologyB.map ℤ ℤ 1 f (Submodule.Quotient.mk α))) =
      cycleClass ℤ (singularChainComplexB ℤ Y) 1 ((singularChainLinearEquivFinsupp ℤ Y 1).symm
        (capChain 1 1 2 α.1 (singularChainPush 2 f μ))) := by
  have h := (isPoincareDual_mk_iff (q := 1) (p := 1) (singularCocycleMap ℤ ℤ 1 f α) hμ).1
    (isPoincareDual_poincareDualMap _)
  rw [singularCohomologyB.map_mk, h, capChain_singularChainPush]
  exact homologyMap_cycleClass_symm f _
    (singularChainBoundary_capChain_cocycle (q := 1) (p := 1) _ hμ)

end ClosedOrientedManifold

namespace MarkedSurface.Glueing

variable {S S' : MarkedSurface} {p q : S.points}
  {c : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
    Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))}

/-- The Poincaré duals of the two pull-backs of a class of the space in which the two points are one
have the same image in this space. -/
theorem map_poincareDualMap_eq (G : S.Glueing p q c S')
    (b : singularCohomologyB ℤ (Pinch (p : S.surface.carrier) q) ℤ 1) :
    ((singularHomologyB ℤ 1).map (TopCat.ofHom ⟨_, G.continuous_pinch⟩)).hom
        (S'.surface.poincareDualMap (q := 1) (p := 1)
          (singularCohomologyB.map ℤ ℤ 1 ⟨_, G.continuous_pinch⟩ b)) =
      ((singularHomologyB ℤ 1).map (TopCat.ofHom (pinchMap (p : S.surface.carrier) q))).hom
        (S.surface.poincareDualMap (q := 1) (p := 1)
          (singularCohomologyB.map ℤ ℤ 1 (pinchMap (p : S.surface.carrier) q) b)) := by
  set n := pinchMap (p : S.surface.carrier) q
  set k : C(S'.surface.carrier, Pinch (p : S.surface.carrier) q) := ⟨_, G.continuous_pinch⟩
  obtain ⟨W, K, hWo, hpW, hqW, hK0, hK1⟩ : ∃ (W : Set S.surface.carrier)
      (K : C(I × (n '' W), Pinch (p : S.surface.carrier) q)), IsOpen W ∧ ↑p ∈ W ∧ ↑q ∈ W ∧
        (∀ z, K (0, z) = n p) ∧ ∀ z : n '' W, K (1, z) = z :=
    exists_pinch_cone (E := EuclideanSpace ℝ (Fin 2)) fun h => G.isGlueingMap.1 (Subtype.ext h)
  obtain ⟨α, rfl, hα⟩ := exists_mk_eq_vanishing_of_cone K hK0 hK1 b
  obtain ⟨μ⟩ := FundamentalCycle.nonempty S.surface
  obtain ⟨μ'⟩ := FundamentalCycle.nonempty S'.surface
  have hout : ∀ x, n x ∉ n '' W → x ∈ ({(p : S.surface.carrier), ↑q} : Set S.surface.carrier)ᶜ := by
    rintro x hx (rfl | hm)
    · exact hx (mem_image_of_mem n hpW)
    · exact hx (mem_image_of_mem n (mem_singleton_iff.1 hm ▸ hqW))
  obtain ⟨w, u, hu, hw⟩ := exists_boundary_eq_push_sub n k G.collapse
    ⟨(range G.seam)ᶜ, G.isClosed_range_seam.isOpen_compl⟩ G.contMDiffOn_collapse
    (fun y hy => G.preservesAt_collapse y hy) (fun _ _ => rfl)
    (isOpen_image_pinchMap hWo (iff_of_true hpW hqW))
    (fun z hz => by
      show n (G.collapse z) ∈ n '' W
      rw [(G.mem_range_seam_iff z).1 (not_not.1 hz)]
      exact mem_image_of_mem n hpW)
    (fun x hx => by
      obtain ⟨z, hz, rfl⟩ := G.bijOn_collapse.surjOn (hout x hx)
      exact ⟨z, ⟨hz, rfl⟩, fun z' hz' => G.bijOn_collapse.injOn hz'.1 hz hz'.2⟩)
    μ.isFundamentalCycle μ'.isFundamentalCycle
  have hzero : capChain 1 1 2 α.1 u = 0 := by
    refine capChain_eq_zero_of_mem_singularChainsIn 1 1 2 α.1 (funext fun s => ?_) hu
    have h := hα (singularChainPush 1 ((ContinuousMap.id _).restrict _) (Finsupp.single s 1)) (by
      rw [singularChainsIn_eq_range_singularChainPush]
      exact ⟨_, rfl⟩)
    rwa [linearCombination_singularChainPush, Finsupp.linearCombination_single, one_smul] at h
  obtain ⟨a, ha⟩ := exists_singularChainBoundary_eq_capChain_sub_right 1 1 2 rfl α.1
    (mem_singularCocycles.1 α.2) (μ := singularChainPush 2 k μ'.chain - u)
    (μ' := singularChainPush 2 n μ.chain) ⟨w, by rw [hw]; abel⟩
  refine (S'.surface.map_poincareDualMap_map k α μ'.isFundamentalCycle).trans
    (Eq.trans ?_ (S.surface.map_poincareDualMap_map n α μ.isFundamentalCycle).symm)
  refine (cycleClass_symm_eq_iff _ _ ?_ ?_).2 ⟨a, ha.trans (by rw [map_sub, hzero, sub_zero])⟩
  · exact singularChainBoundary_capChain_eq_zero 1 1 2 rfl α.1 (mem_singularCocycles.1 α.2) _
      (by rw [singularChainBoundary_singularChainPush, μ'.isFundamentalCycle.boundary_eq_zero,
        map_zero])
  · exact singularChainBoundary_capChain_eq_zero 1 1 2 rfl α.1 (mem_singularCocycles.1 α.2) _
      (by rw [singularChainBoundary_singularChainPush, μ.isFundamentalCycle.boundary_eq_zero,
        map_zero])

/-- **The Lagrangian subgroup of a glueing, in homology**: the Poincaré duals of the classes of the
Lagrangian subgroup of the glued surface form the subgroup `(k_*)⁻¹(n_*(L))`, where `L` consists of
the Poincaré duals of the classes of the Lagrangian subgroup of `S`, and `n` and `k` are the natural
maps to the space in which the two points are one. -/
theorem duals_lagrangian_eq_preimage_image (G : S.Glueing p q c S') :
    {y | ∃ a ∈ S'.lagrangian, @ClosedOrientedManifold.IsPoincareDual 1 1 S'.surface a y} =
      ((singularHomologyB ℤ 1).map (TopCat.ofHom
          ⟨fun y => pinchMap p.1 q.1 (G.collapse y), G.continuous_pinch⟩)).hom ⁻¹'
        (((singularHomologyB ℤ 1).map (TopCat.ofHom (pinchMap p.1 q.1))).hom ''
          {x | ∃ b ∈ S.lagrangian, @ClosedOrientedManifold.IsPoincareDual 1 1 S.surface b x}) := by
  ext y
  constructor
  · rintro ⟨a, ha, hy⟩
    rw [G.lagrangian_eq] at ha
    obtain ⟨b, hb, rfl⟩ := ha
    obtain rfl := ClosedOrientedManifold.isPoincareDual_iff_poincareDualMap_eq.1 hy
    exact ⟨_, ⟨_, hb, ClosedOrientedManifold.isPoincareDual_poincareDualMap _⟩,
      (G.map_poincareDualMap_eq b).symm⟩
  · rintro ⟨_, ⟨l, hl, hx⟩, h⟩
    obtain rfl := ClosedOrientedManifold.isPoincareDual_iff_poincareDualMap_eq.1 hx
    obtain ⟨b, rfl⟩ := exists_map_pinchMap_eq G.isGlueingMap.1 l
    obtain ⟨a, rfl⟩ := S'.surface.surjective_poincareDualMap (q := 1) (p := 1) y
    refine ⟨a, ?_, ClosedOrientedManifold.isPoincareDual_poincareDualMap _⟩
    set k : C(S'.surface.carrier, Pinch (p : S.surface.carrier) q) := ⟨_, G.continuous_pinch⟩
    have hb : singularCohomologyB.map ℤ ℤ 1 k b ∈ S'.lagrangian :=
      G.lagrangian_eq.ge (Submodule.mem_map_of_mem hl)
    have h0 : ((singularHomologyB ℤ 1).map (TopCat.ofHom k)).hom (S'.surface.poincareDualMap
        (q := 1) (p := 1) (a - singularCohomologyB.map ℤ ℤ 1 k b)) = 0 := by
      rw [map_sub]
      exact (map_sub _ _ _).trans
        (sub_eq_zero.2 (h.symm.trans (G.map_poincareDualMap_eq b).symm))
    rw [← sub_add_cancel a (singularCohomologyB.map ℤ ℤ 1 k b)]
    refine add_mem (ClosedOrientedManifold.IsCupLagrangian.mem_of_forall_apply_eq_zero
      S'.isIntegralLagrangian S'.isCupPairing_cupForm fun x hx => ?_) hb
    obtain ⟨b', -, rfl⟩ := G.lagrangian_eq.le hx
    rw [ClosedOrientedManifold.IsCupPairing.apply_eq_neg_apply (S := S'.surface)
      S'.isCupPairing_cupForm, neg_eq_zero]
    refine (ClosedOrientedManifold.IsCupPairing.kronecker_poincareDualMap (M := S'.surface)
      (q := 1) (p := 1) S'.isCupPairing_cupForm _ _).symm.trans ?_
    exact (singularCohomologyB.kronecker_map ℤ k b' _).trans ((congrArg _ h0).trans (map_zero _))

/-- **The classes of the seam lie in `L_c`**: the image in `H₁(Σ_c; ℤ)` of a homology class of the
circle of rays is dual to a class of the Lagrangian subgroup. -/
theorem exists_mem_lagrangian_isPoincareDual_map (G : S.Glueing p q c S') {X : Type}
    [TopologicalSpace X] (f : C(X, S'.surface.carrier)) (hf : ∀ x, f x ∈ range G.seam)
    (z : (singularHomologyB ℤ 1).obj (TopCat.of X)) :
    ∃ a ∈ S'.lagrangian, @ClosedOrientedManifold.IsPoincareDual 1 1 S'.surface a
      (((singularHomologyB ℤ 1).map (TopCat.ofHom f)).hom z) := by
  obtain ⟨a, ha⟩ := S'.surface.surjective_poincareDualMap (q := 1) (p := 1)
    (((singularHomologyB ℤ 1).map (TopCat.ofHom f)).hom z)
  refine ⟨a, ClosedOrientedManifold.IsCupLagrangian.mem_of_forall_apply_eq_zero
      S'.isIntegralLagrangian S'.isCupPairing_cupForm fun x hx => ?_,
    ClosedOrientedManifold.isPoincareDual_iff_poincareDualMap_eq.2 ha⟩
  obtain ⟨b, -, rfl⟩ := G.lagrangian_eq.le hx
  set k : C(S'.surface.carrier, Pinch (p : S.surface.carrier) q) := ⟨_, G.continuous_pinch⟩
  rw [ClosedOrientedManifold.IsCupPairing.apply_eq_neg_apply (S := S'.surface)
    S'.isCupPairing_cupForm, neg_eq_zero]
  refine (ClosedOrientedManifold.IsCupPairing.kronecker_poincareDualMap (M := S'.surface)
    (q := 1) (p := 1) S'.isCupPairing_cupForm _ _).symm.trans ?_
  rw [ha]
  have h : singularCohomologyB.map ℤ ℤ 1 f (singularCohomologyB.map ℤ ℤ 1 k b) = 0 := by
    have hc : k.comp f = ContinuousMap.const X (pinchMap (p : S.surface.carrier) q p) :=
      ContinuousMap.ext fun x => congrArg (pinchMap (p : S.surface.carrier) q)
        ((G.mem_range_seam_iff _).1 (hf x))
    rw [← LinearMap.comp_apply, ← singularCohomologyB.map_comp, hc,
      singularCohomologyB.map_const ℤ ℤ one_ne_zero, LinearMap.zero_apply]
  refine (singularCohomologyB.kronecker_map ℤ f _ z).symm.trans ?_
  rw [h, map_zero]
  rfl

end MarkedSurface.Glueing

end BordismB

end
