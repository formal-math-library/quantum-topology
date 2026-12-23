/-
The second homology of the boundary of a solution dies in it, modulo two.
-/
import Canon.Bridge.Proofs.AlgebraicTopology.RelativeChainOther
import Canon.Bridge.Proofs.Manifold.Topological
import Canon.Bridge.Proofs.TopManifold.LefschetzModTwo
import Canon.Lemmas.Bordism.Lagrangian
import Canon.Lemmas.CyclicCover.GermChains
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.SphereParity

/-!
# Boundary classes of a solution

Let `W` be a compact 4-manifold whose boundary is a copy of `M` by a map that is bijective on
first integral homology.  Then the map is injective on first homology modulo two, so the second
homology of `W` surjects onto that of `(W, M)`.  By Lefschetz duality the two have the same
dimension, so every two-cycle of `M` bounds in `W` modulo two.

## Main results

* `TopManifold.singularCochainMap_mem_singularCoboundariesB_two`: every two-cocycle modulo two of
  `W` pulls back to a coboundary on `M`.
-/

noncomputable section

open CategoryTheory Simplicial Opposite Finsupp Set

namespace Canon

variable {X M : Type} [TopologicalSpace X] [TopologicalSpace M]

/-- A two-cycle modulo two of the boundary of a compact 4-manifold bounds in it, when first
homology modulo two of the boundary injects. -/
theorem IsTopologicalManifoldWithBoundary.exists_boundary_eq_pushTwisted_two
    (hX : IsTopologicalManifoldWithBoundary (2 + 2) X) [CompactSpace X] {i : C(M, X)}
    (hi : Topology.IsEmbedding i) (hr : range i = manifoldBoundary (2 + 2) X)
    (hinj : ∀ (c : TwistedChains M (ZMod 2) 1) (w : TwistedChains X (ZMod 2) 2),
      (EdgeTwist.trivial M (ZMod 2)).boundary 0 c = 0 →
      (EdgeTwist.trivial X (ZMod 2)).boundary 1 w =
        pushTwisted (X := M) (Y := X) (ZMod 2) i 1 c →
      ∃ v, (EdgeTwist.trivial M (ZMod 2)).boundary 1 v = c)
    {z : TwistedChains M (ZMod 2) 2} (hz : (EdgeTwist.trivial M (ZMod 2)).boundary 1 z = 0) :
    ∃ w, (EdgeTwist.trivial X (ZMod 2)).boundary 2 w = pushTwisted (ZMod 2) i 2 z := by
  set θ := EdgeTwist.trivial X (ZMod 2)
  set B := manifoldBoundary (2 + 2) X
  have hpush : ∀ {k} (c : TwistedChains M (ZMod 2) k),
      pushTwisted (ZMod 2) i k c ∈ twistedWithin (ZMod 2) B k := fun c =>
    pushTwisted_mem_within (A := univ) i (fun x _ => hr ▸ mem_range_self x)
      (by rw [twistedWithin_univ]; trivial)
  let q : θ.Homology univ 2 →ₗ[ZMod 2] θ.PairHomology univ B 2 :=
    relInclusion (fun _ => le_rfl) (fun _ => bot_le) 2
  have hsurj : Function.Surjective q := fun b => by
    obtain ⟨⟨c, hc⟩, rfl⟩ := relClass_surjective b
    obtain ⟨c₀, hc₀⟩ := exists_pushTwisted_eq_of_range hi
      (show θ.boundary 1 c ∈ twistedWithin (ZMod 2) (range i) 1 from hr.symm ▸ hc.2)
    have h0 : (EdgeTwist.trivial M (ZMod 2)).boundary 0 c₀ = 0 :=
      pushTwisted_injective hi.injective <| by
        refine (θ.boundary_pushTwisted i c₀).trans ?_
        rw [hc₀, θ.boundary_boundary, map_zero]
    obtain ⟨v, hv⟩ := hinj c₀ c h0 hc₀.symm
    have hcyc : c - pushTwisted (ZMod 2) i 2 v ∈
        relCycles θ.boundary (twistedWithin (ZMod 2) univ) (fun _ => ⊥) 2 := by
      refine ⟨by rw [twistedWithin_univ]; trivial, (Submodule.mem_bot (ZMod 2)).2 ?_⟩
      rw [map_sub, sub_eq_zero, ← hc₀, ← hv]
      exact θ.boundary_pushTwisted i v
    refine ⟨relClass _ _ _ 2 ⟨_, hcyc⟩, relClass_eq ⟨0, zero_mem _, ?_⟩⟩
    simpa using hpush v
  obtain ⟨hfin, hrank⟩ := hX.finite_and_finrank_pairHomology_modTwo
    (k := 2) (j := 2) (by norm_num)
  have := hX.finite_homology_modTwo 2
  have hqinj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hrank.symm).2 hsurj
  have hzc : pushTwisted (ZMod 2) i 2 z ∈
      relCycles θ.boundary (twistedWithin (ZMod 2) univ) (fun _ => ⊥) 2 := by
    refine ⟨by rw [twistedWithin_univ]; trivial, (Submodule.mem_bot (ZMod 2)).2 ?_⟩
    refine (θ.boundary_pushTwisted i z).symm.trans ?_
    exact (congrArg _ hz).trans (map_zero _)
  have h : relClass θ.boundary _ _ 2 ⟨_, hzc⟩ = 0 := hqinj <| by
    rw [map_zero]
    exact relClass_eq_zero.2 ⟨0, zero_mem _, by simpa using hpush z⟩
  obtain ⟨w, -, hw⟩ := relClass_eq_zero.1 h
  rw [Submodule.mem_bot, sub_eq_zero] at hw
  exact ⟨w, hw.symm⟩

/-- An integral chain of points twice which is a boundary is itself one. -/
theorem exists_boundary_eq_of_two_smul {d : TwistedChains X ℤ 0}
    {c : TwistedChains X ℤ 1} (h : (EdgeTwist.trivial X ℤ).boundary 0 c = (2 : ℤ) • d) :
    ∃ f, (EdgeTwist.trivial X ℤ).boundary 0 f = d := by
  classical
  have hj : ∀ x : X, Joined (Quotient.out (ZerothHomotopy.mk x)) x := fun x =>
    Quotient.exact (Quotient.out_eq (ZerothHomotopy.mk x))
  let p : ∀ x : X, Path (Quotient.out (ZerothHomotopy.mk x)) x := fun x => (hj x).somePath
  let pt : X → SingularSimplex X 0 := fun x => ContinuousMap.const _ x
  let base : SingularSimplex X 0 → TwistedChains X ℤ 0 := fun σ =>
    single (pt (Quotient.out (ZerothHomotopy.mk (σ (simplexVertex 0))))) 1
  let r := linearCombination ℤ base
  have hr : ∀ e : TwistedChains X ℤ 1, r ((EdgeTwist.trivial X ℤ).boundary 0 e) = 0 := fun e => by
    induction e using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb, add_zero]
    | single σ a =>
      have hj' : ZerothHomotopy.mk (σ (simplexVertex 0)) =
          ZerothHomotopy.mk (σ (simplexVertex 1)) :=
        ZerothHomotopy.sound ((PathConnectedSpace.somePath (simplexVertex 0)
          (simplexVertex (n := 1) 1)).map σ.continuous)
      simp [EdgeTwist.boundary, trivial_height, Fin.sum_univ_two, face_eq_const, r, base, pt,
        hj']
  have hP : ∀ σ : SingularSimplex X 0, ∃ f, (EdgeTwist.trivial X ℤ).boundary 0 f =
      single σ 1 - base σ := fun σ => by
    refine ⟨single (pathSimplex (p (σ (simplexVertex 0))).toContinuousMap) 1, ?_⟩
    simp [EdgeTwist.boundary, trivial_height, Fin.sum_univ_two, face_eq_const, base, pt,
      pathSimplex, simplexVertex]
    rw [← sub_eq_add_neg]
    exact congrArg (single · 1 - _) (eq_const_vertex σ).symm
  choose P hP using hP
  have hrd : r d = 0 := by
    have := congrArg r h
    rwa [hr, map_smul, eq_comm, smul_eq_zero, or_iff_right (by norm_num)] at this
  refine ⟨linearCombination ℤ P d, ?_⟩
  have key : ∀ e, (EdgeTwist.trivial X ℤ).boundary 0 (linearCombination ℤ P e) = e - r e :=
      fun e => by
    induction e using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb]; abel
    | single σ a =>
      simp only [linearCombination_single, map_smul, hP, r, smul_sub, smul_single_one]
  rw [key, hrd, sub_zero]

/-- An integral chain with zero reduction is twice a chain. -/
theorem exists_two_smul_eq_of_mapCoeffs_eq_zero {k : ℕ} {c : TwistedChains X ℤ k}
    (h : mapCoeffs (Int.castRingHom (ZMod 2)) k c = 0) : ∃ d, (2 : ℤ) • d = c := by
  refine ⟨Finsupp.mapRange (· / 2) (by simp) c, Finsupp.ext fun σ => ?_⟩
  have h2 : ((c σ : ℤ) : ZMod 2) = 0 := DFunLike.congr_fun h σ
  rw [Finsupp.smul_apply, Finsupp.mapRange_apply, smul_eq_mul]
  exact Int.mul_ediv_cancel' ((ZMod.intCast_zmod_eq_zero_iff_dvd (c σ) 2).1 h2)

/-- A map that is bijective on first integral homology is injective on first homology modulo
two. -/
theorem exists_boundary_eq_of_pushTwisted_one {i : C(M, X)}
    (hsurj : ∀ d, (EdgeTwist.trivial X ℤ).boundary 0 d = 0 → ∃ c w,
      (EdgeTwist.trivial M ℤ).boundary 0 c = 0 ∧
      (EdgeTwist.trivial X ℤ).boundary 1 w = d - pushTwisted ℤ i 1 c)
    (hinj : ∀ c w, (EdgeTwist.trivial M ℤ).boundary 0 c = 0 →
      (EdgeTwist.trivial X ℤ).boundary 1 w = pushTwisted ℤ i 1 c →
      ∃ v, (EdgeTwist.trivial M ℤ).boundary 1 v = c)
    (c : TwistedChains M (ZMod 2) 1) (w : TwistedChains X (ZMod 2) 2)
    (hc : (EdgeTwist.trivial M (ZMod 2)).boundary 0 c = 0)
    (hw : (EdgeTwist.trivial X (ZMod 2)).boundary 1 w = pushTwisted (ZMod 2) i 1 c) :
    ∃ v, (EdgeTwist.trivial M (ZMod 2)).boundary 1 v = c := by
  set φ := Int.castRingHom (ZMod 2)
  obtain ⟨c₁, rfl⟩ : ∃ c₁, mapCoeffs φ _ c₁ = c :=
    Finsupp.mapRange_surjective _ (map_zero _) ZMod.intCast_surjective c
  obtain ⟨w₁, rfl⟩ : ∃ w₁, mapCoeffs φ _ w₁ = w :=
    Finsupp.mapRange_surjective _ (map_zero _) ZMod.intCast_surjective w
  obtain ⟨d, hd⟩ := exists_two_smul_eq_of_mapCoeffs_eq_zero
    ((mapCoeffs_chainBoundary c₁).trans hc)
  obtain ⟨f, hf⟩ := exists_boundary_eq_of_two_smul hd.symm
  have hc₂ : (EdgeTwist.trivial M ℤ).boundary 0 (c₁ - (2 : ℤ) • f) = 0 := by
    rw [map_sub, map_smul, hf, hd, sub_self]
  have hred : ∀ {Y : Type} [TopologicalSpace Y] {k : ℕ} (e : TwistedChains Y ℤ k),
      mapCoeffs φ k ((2 : ℤ) • e) = 0 := fun e => by
    rw [map_smulₛₗ, show φ 2 = 0 from rfl, zero_smul]
  obtain ⟨g, hg⟩ := exists_two_smul_eq_of_mapCoeffs_eq_zero
    (c := pushTwisted ℤ i 1 (c₁ - (2 : ℤ) • f) - (EdgeTwist.trivial X ℤ).boundary 1 w₁) (by
      rw [map_sub, mapCoeffs_pushTwisted, map_sub, hred, sub_zero, ← hw, sub_eq_zero]
      exact (mapCoeffs_chainBoundary w₁).symm)
  have hg0 : (EdgeTwist.trivial X ℤ).boundary 0 g = 0 := by
    refine smul_right_injective _ (two_ne_zero (α := ℤ)) ?_
    dsimp only
    rw [smul_zero, ← map_smul, hg, map_sub, EdgeTwist.boundary_boundary, sub_zero,
      ← EdgeTwist.boundary_pushTwisted _ i]
    exact (congrArg _ hc₂).trans (map_zero _)
  obtain ⟨e, u, he, hu⟩ := hsurj g hg0
  obtain ⟨v, hv⟩ := hinj (c₁ - (2 : ℤ) • f - (2 : ℤ) • e) (w₁ + (2 : ℤ) • u)
    (by rw [map_sub, hc₂, map_smul, he, smul_zero, sub_zero]) (by
      rw [map_add, map_smul, hu, smul_sub, hg]
      simp only [map_sub, map_smul]
      abel)
  refine ⟨mapCoeffs φ 2 v, (mapCoeffs_chainBoundary v).symm.trans ?_⟩
  show mapCoeffs φ 1 ((EdgeTwist.trivial M ℤ).boundary 1 v) = _
  rw [hv, map_sub, map_sub, hred, hred, sub_zero, sub_zero]

end Canon

namespace AlgebraicTopology

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- A finite chain as one on maps of the standard simplex. -/
def chainOnMaps (n : ℕ) : singularChain X n ≃ₗ[ℤ] Canon.TwistedChains X ℤ n :=
  Finsupp.domLCongr (TopCat.toSSetObjEquiv (TopCat.of X) (op ⦋n⦌))

/-- The chain on maps of a simplex given by a map. -/
theorem chainOnMaps_single {n : ℕ} (σ : Canon.SingularSimplex X n) (a : ℤ) :
    chainOnMaps n (single (SingularSimplex.ofMap σ) a) = single σ a :=
  (Finsupp.domLCongr_single _ _ _).trans (congrArg (single · a) (Equiv.apply_symm_apply _ _))

/-- Passing to chains on maps commutes with the boundaries. -/
theorem chainOnMaps_boundary {n : ℕ} (z : singularChain X (n + 1)) :
    chainOnMaps n (singularChainBoundary X (n + 1) z) =
      (Canon.EdgeTwist.trivial X ℤ).boundary n (chainOnMaps (n + 1) z) := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single s a =>
    obtain ⟨σ, rfl⟩ : ∃ σ, SingularSimplex.ofMap σ = s := ⟨_, SingularSimplex.ofMap_toMap s⟩
    rw [singularChainBoundary_single_succ, chainOnMaps_single, ← Finsupp.smul_single_one σ a,
      map_smul, Canon.EdgeTwist.boundary, linearCombination_single, one_smul, map_sum,
      Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, SingularSimplex.δ_ofMap, chainOnMaps_single, Canon.trivial_height,
      Units.val_one, mul_one, Finsupp.smul_single, Finsupp.smul_single, Finsupp.smul_single]
    simp only [smul_eq_mul, mul_one]
    rw [mul_comm a]
    rfl

/-- Passing to chains on maps commutes with continuous maps. -/
theorem chainOnMaps_push {n : ℕ} (f : C(X, Y)) (z : singularChain X n) :
    chainOnMaps n (singularChainPush n f z) = Canon.pushTwisted ℤ f n (chainOnMaps n z) := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single s a =>
    obtain ⟨σ, rfl⟩ : ∃ σ, SingularSimplex.ofMap σ = s := ⟨_, SingularSimplex.ofMap_toMap s⟩
    rw [singularChainPush_single, chainOnMaps_single, Canon.pushTwisted_single,
      show singularSimplexMap n f (SingularSimplex.ofMap σ) =
        SingularSimplex.ofMap (f.comp σ) from SingularSimplex.ext_toMap fun t => rfl,
      chainOnMaps_single]

/-- The class of a boundary is zero. -/
theorem chainClass_singularChainBoundary {n : ℕ} (w : singularChain X (n + 1)) :
    chainClass X n (singularChainBoundary X (n + 1) w) = 0 := by
  unfold chainClass
  rw [singularChainLinearEquivFinsupp_symm_singularChainBoundary, cycleClass_d, map_zero]

/-- Every class is that of a cycle. -/
theorem exists_chainClass_eq {n : ℕ}
    (a : ((singularHomologyFunctor (ModuleCat.{0} ℤ) (n + 1)).obj (ModuleCat.of ℤ ℤ)).obj
      (TopCat.of X)) :
    ∃ z, singularChainBoundary X (n + 1) z = 0 ∧ chainClass X (n + 1) z = a := by
  obtain ⟨x, hx, h⟩ := exists_cycleClass ℤ (n + 1) ((chainHomologyEquiv X (n + 1)).symm a)
  refine ⟨singularChainLinearEquivFinsupp ℤ X (n + 1) x, ?_, ?_⟩
  · apply (singularChainLinearEquivFinsupp ℤ X n).symm.injective
    rw [singularChainLinearEquivFinsupp_symm_singularChainBoundary, LinearEquiv.symm_apply_apply,
      map_zero]
    exact (isCycle_succ_iff ℤ n x).1 hx
  · unfold chainClass
    rw [LinearEquiv.symm_apply_apply, h, AddEquiv.apply_symm_apply]

/-- A cycle on maps is a cycle. -/
theorem boundary_symm_chainOnMaps {n : ℕ} {c : Canon.TwistedChains X ℤ (n + 1)}
    (h : (Canon.EdgeTwist.trivial X ℤ).boundary n c = 0) :
    singularChainBoundary X (n + 1) ((chainOnMaps (n + 1)).symm c) = 0 :=
  (chainOnMaps n).injective
    (by rw [chainOnMaps_boundary, LinearEquiv.apply_symm_apply, h, map_zero])

end AlgebraicTopology

namespace TopManifold

open AlgebraicTopology

/-- **Boundary classes die.**  Every two-cocycle modulo two of a compact 4-manifold pulls back to
a coboundary on the boundary, when that is bijective on first integral homology. -/
theorem singularCochainMap_mem_singularCoboundariesB_two {M W : Type} [TopologicalSpace M]
    [TopologicalSpace W] [CompactSpace W] (hW : IsTopologicalManifold 4 W) {i : C(M, W)}
    (hi : Topology.IsEmbedding i) (hr : range i = boundary 4 W)
    (hH : Function.Bijective (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom i)))
    {β : singularCochain W (ZMod 2) 2} (hβ : β ∈ singularCocyclesB (ZMod 2) W (ZMod 2) 2) :
    singularCochainMap (ZMod 2) (ZMod 2) 2 i β ∈
      singularCoboundariesB (ZMod 2) M (ZMod 2) 2 := by
  have hX : Canon.IsTopologicalManifoldWithBoundary (2 + 2) W := hW.toOther
  have hr' : range i = Canon.manifoldBoundary (2 + 2) W := hr.trans hW.boundary_eq_other
  have : IsIso (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom i)) :=
    (ConcreteCategory.isIso_iff_bijective _).2 hH
  have := (NatIso.isIso_map_iff (intCoefficientIso 1) (TopCat.ofHom i)).2 this
  have hb := ConcreteCategory.bijective_of_isIso
    (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ ℤ)).map (TopCat.ofHom i))
  have hinj : ∀ c w, (Canon.EdgeTwist.trivial M ℤ).boundary 0 c = 0 →
      (Canon.EdgeTwist.trivial W ℤ).boundary 1 w = Canon.pushTwisted ℤ i 1 c →
      ∃ v, (Canon.EdgeTwist.trivial M ℤ).boundary 1 v = c := fun c w hc hw => by
    have hz := boundary_symm_chainOnMaps hc
    have h0 : chainClass W 1 (singularChainPush 1 i ((chainOnMaps 1).symm c)) = 0 := by
      suffices h : singularChainBoundary W 2 ((chainOnMaps 2).symm w) =
          singularChainPush 1 i ((chainOnMaps 1).symm c) by
        rw [← h, chainClass_singularChainBoundary]
      apply (chainOnMaps 1).injective
      rw [chainOnMaps_boundary, chainOnMaps_push, LinearEquiv.apply_symm_apply,
        LinearEquiv.apply_symm_apply, hw]
    obtain ⟨v, hv⟩ := exists_singularChainBoundary_eq_of_chainClass_eq_zero hz
      (hb.1 (((map_chainClass i hz).trans h0).trans (map_zero _).symm))
    exact ⟨chainOnMaps 2 v, by rw [← chainOnMaps_boundary, hv, LinearEquiv.apply_symm_apply]⟩
  have hsurj : ∀ d, (Canon.EdgeTwist.trivial W ℤ).boundary 0 d = 0 → ∃ c w,
      (Canon.EdgeTwist.trivial M ℤ).boundary 0 c = 0 ∧
      (Canon.EdgeTwist.trivial W ℤ).boundary 1 w = d - Canon.pushTwisted ℤ i 1 c := fun d hd => by
    obtain ⟨a, ha⟩ := hb.2 (chainClass W 1 ((chainOnMaps 1).symm d))
    obtain ⟨z, hz, rfl⟩ := exists_chainClass_eq a
    rw [map_chainClass i hz] at ha
    have hd' := boundary_symm_chainOnMaps hd
    have hpz : singularChainBoundary W 1 (singularChainPush 1 i z) = 0 := by
      rw [singularChainBoundary_singularChainPush, hz, map_zero]
    obtain ⟨u, hu⟩ := exists_singularChainBoundary_eq_of_chainClass_eq_zero
      (z := (chainOnMaps 1).symm d - singularChainPush 1 i z)
      (by rw [map_sub, hd', hpz, sub_zero])
      (by rw [chainClass_sub hd' hpz, ← ha, sub_self])
    refine ⟨chainOnMaps 1 z, chainOnMaps 2 u, ?_, ?_⟩
    · rw [← chainOnMaps_boundary, hz, map_zero]
    · rw [← chainOnMaps_boundary, hu, map_sub, chainOnMaps_push, LinearEquiv.apply_symm_apply]
  let β' : Canon.SingularSimplex W 2 → ZMod 2 := fun σ => β (SingularSimplex.ofMap σ)
  let γ : Canon.SingularSimplex M 2 → ZMod 2 := fun σ => β' (i.comp σ)
  have hβ' : (Canon.EdgeTwist.trivial W (ZMod 2)).coboundary 2 β' = 0 := by
    rw [coboundary_comp_ofMap]
    exact funext fun σ => congrFun (LinearMap.mem_ker.1 hβ) _
  have hpush : (fun σ : Canon.SingularSimplex M 2 =>
      singularCochainMap (ZMod 2) (ZMod 2) 2 i β (SingularSimplex.ofMap σ)) = γ := funext fun σ =>
    congrArg β (SingularSimplex.ext_toMap fun t => rfl)
  have hγ : (Canon.EdgeTwist.trivial M (ZMod 2)).coboundary 2 γ = 0 := by
    rw [← hpush, coboundary_comp_ofMap, ← singularCochainMap_singularCoboundary,
      LinearMap.mem_ker.1 hβ, map_zero]
    rfl
  have hev : ∀ z : Canon.TwistedChains M (ZMod 2) 2,
      linearCombination (ZMod 2) γ z =
        linearCombination (ZMod 2) β' (Canon.pushTwisted (ZMod 2) i 2 z) := fun z => by
    induction z using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb]
    | single σ a => simp [γ]
  obtain ⟨ψ, hψ⟩ := Canon.EdgeTwist.exists_coboundary_eq_of_cocycleEval
    (θ := Canon.EdgeTwist.trivial M (ZMod 2)) (F := ZMod 2)
    (ε := (LinearMap.id : ZMod 2 →ₗ[ZMod 2] ZMod 2)) (k := 1) (φ := ⟨γ, hγ⟩)
    (fun a ha => ⟨1, by rwa [LinearMap.id_apply, mul_one]⟩) fun a => by
      obtain ⟨⟨z, hz⟩, rfl⟩ := Canon.relClass_surjective a
      show linearCombination (ZMod 2) γ z = 0
      obtain ⟨w, hw⟩ := hX.exists_boundary_eq_pushTwisted_two hi hr'
        (Canon.exists_boundary_eq_of_pushTwisted_one hsurj hinj)
        ((Submodule.mem_bot (ZMod 2)).1 hz.2)
      rw [hev, ← hw]
      exact Canon.EdgeTwist.linearCombination_boundary_eq_zero _ hβ' w
  refine ⟨fun s => ψ (SingularSimplex.toMap s), funext fun s => ?_⟩
  obtain ⟨σ, rfl⟩ : ∃ σ, SingularSimplex.ofMap σ = s := ⟨_, SingularSimplex.ofMap_toMap s⟩
  have h := congrFun (coboundary_comp_ofMap (R := ZMod 2)
    (fun s => ψ (SingularSimplex.toMap s))) σ
  simp only [SingularSimplex.toMap_ofMap] at h
  rw [← h, show (Canon.EdgeTwist.trivial M (ZMod 2)).coboundary 1 (fun σ => ψ σ) = γ from hψ]
  exact (congrFun hpush σ).symm

end TopManifold

end
