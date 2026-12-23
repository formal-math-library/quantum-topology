/-
The essential system of an action in which only one slope of the boundary torus fixes a vertex.
-/
import Canon.Bridge.Proofs.CharacterVariety.BoundarySlope
import Canon.Bridge.Proofs.Manifold.Orientable
import Canon.Bridge.Proofs.Manifold3.BoundaryCircle
import Canon.Bridge.Proofs.Manifold3.EssentialSystem
import Canon.Bridge.Proofs.Manifold3.Irreducible
import Canon.Lemmas.FundamentalGroup.TorusFreeLoop
import Canon.Lemmas.Topology.TorusLoop
import Canon.Manifold3.BoundaryTori
import Canon.Other.Proofs.Lemmas.Knot.CompanionTorus.TorusSide
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.OfAction
import Canon.Other.Proofs.Lemmas.Manifold.Torus.Curve

/-!
# The surface of an action with one slope fixing a vertex

Let the fundamental group of an irreducible manifold bounded by one torus act on a tree so that an
element of the torus fixes a vertex only if it is a multiple of the slope `r` and so that every
normal subgroup with cyclic quotient moves every vertex.  The reduced surface of the action is
then an essential system that meets the torus, in curves of slope `r`, and whose components are
no fibres: no normal subgroup with cyclic quotient lies in the group of a component.

## Main result

* `Manifold3.CyclicSurgery.exists_essentialSystem_of_action`
-/

open Set Metric
open scoped Manifold ContDiff
open Path.Homotopic.Quotient renaming mk → qmk

noncomputable section

namespace Manifold3.CyclicSurgery

variable {M : Type*} [TopologicalSpace M] {x₀ : M}

/-- An element that runs along a path, round a loop of the labelled set and back fixes the label
of the path. -/
theorem act_label_eq {V : Type*} {act : FundamentalGroup M x₀ → V → V} {W : Set M}
    (L : Canon.Labelling act W) {w : M} (hw : w ∈ W) (γ : Path x₀ w) (η : Path w w)
    (hη : ∀ t, η t ∈ W) :
    act (FundamentalGroup.fundamentalGroupMulEquivOfPath γ.symm
        (FundamentalGroup.fromPath (qmk η)))⁻¹
      (L.toFun w hw (qmk γ)) = L.toFun w hw (qmk γ) := by
  rw [← L.map_loop, ← L.map_path w w hw hw (qmk γ) η hη]
  congr 1
  change (qmk (γ.symm.symm.trans (η.trans γ.symm))).trans (qmk γ) = _
  rw [Path.symm_symm]
  simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
    Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
    Path.Homotopic.Quotient.trans_refl]

section Circle

/-- A simple closed curve of the torus whose class at `(1, 1)` is a multiple of the primitive pair
`r` and which is essential is homotopic to the curve of `r` in one of its directions. -/
theorem homotopic_zpow_of_torusEquiv_eq (f : C(Circle, Circle × Circle))
    (hf : Function.Injective f) (hne : Canon.curveClass f ≠ 1) {r : ℤ × ℤ}
    (γ : Path ((1, 1) : Circle × Circle) (f 1)) {n : ℤ}
    (hn : FundamentalGroup.torusEquiv 1 1
        ((FundamentalGroup.fundamentalGroupMulEquivOfPath γ).symm (Canon.curveClass f)) =
      (Multiplicative.ofAdd (n * r.1), Multiplicative.ofAdd (n * r.2))) :
    f.Homotopic ⟨fun z => (z ^ r.1, z ^ r.2), by fun_prop⟩ ∨
      f.Homotopic ⟨fun z => (z ^ (-r.1), z ^ (-r.2)), by fun_prop⟩ := by
  set a := (FundamentalGroup.fundamentalGroupMulEquivOfPath γ).symm (Canon.curveClass f)
  let b := (FundamentalGroup.torusEquiv 1 1).symm
    (Multiplicative.ofAdd r.1, Multiplicative.ofAdd r.2)
  have hab : a = b ^ n := (FundamentalGroup.torusEquiv 1 1).injective (by
    rw [map_zpow, MulEquiv.apply_symm_apply, hn]
    exact Prod.ext (by rw [mul_comm, Int.ofAdd_mul]; rfl) (by rw [mul_comm, Int.ofAdd_mul]; rfl))
  have hn1 : n = 1 ∨ n = -1 := Canon.curveClass_torus_primitive f hf hne
    (FundamentalGroup.fundamentalGroupMulEquivOfPath γ b) n
    (by rw [← map_zpow, ← hab, MulEquiv.apply_symm_apply])
  have hrep : FundamentalGroup.RepresentsLoop a f :=
    ⟨γ, by rw [MulEquiv.apply_symm_apply]; rfl⟩
  obtain ⟨hw₁, hw₂⟩ := (Torus.representsLoop_iff f a).1 hrep
  have e₁ : Multiplicative.ofAdd (Torus.loopClass f 0) = Multiplicative.ofAdd (n * r.1) :=
    hw₁.symm.trans (congrArg Prod.fst hn)
  have e₂ : Multiplicative.ofAdd (Torus.loopClass f 1) = Multiplicative.ofAdd (n * r.2) :=
    hw₂.symm.trans (congrArg Prod.snd hn)
  obtain ⟨q, p, hpq'⟩ := Canon.exists_homotopic_torusCurve f
  have hpq : f.Homotopic ⟨fun z => (z ^ p, z ^ q), by fun_prop⟩ := hpq'
  have hcls : Torus.loopClass f = ![p, q] := (Torus.loopClass_eq_of_homotopic hpq).trans
    (congrArg₂ (fun a b => ![a, b]) (Circle.degree_zpow p) (Circle.degree_zpow q))
  have hp : p = n * r.1 := by
    rw [← Multiplicative.ofAdd.injective e₁, hcls]; rfl
  have hq : q = n * r.2 := by
    rw [← Multiplicative.ofAdd.injective e₂, hcls]; rfl
  rcases hn1 with rfl | rfl
  · left
    simpa [hp, hq] using hpq
  · right
    simpa [hp, hq] using hpq

end Circle

variable [T2Space M] [SecondCountableTopology M] [CompactSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

/-- **The surface of an action with one slope fixing a vertex.** -/
theorem exists_essentialSystem_of_action (hM : Manifold.IsOrientableB (𝓡∂ 3) M)
    (hirr : IsIrreducible M) (T : BoundaryTori M 1) {V : Type*}
    [MulAction (FundamentalGroup M (T.torus 0 (1, 1))) V] {G : SimpleGraph V} (hG : G.IsTree)
    (hadj : Canon.TreeSplitting.PreservesAdj (FundamentalGroup M (T.torus 0 (1, 1))) G)
    (hinv : Canon.TreeSplitting.NoInversion (FundamentalGroup M (T.torus 0 (1, 1))) G)
    (hfix : ∀ u : V, ∃ g : FundamentalGroup M (T.torus 0 (1, 1)), g • u ≠ u) {r : ℤ × ℤ}
    (hslope : ∀ a : FundamentalGroup (Circle × Circle) (1, 1),
      (∃ u : V, FundamentalGroup.map ⟨T.torus 0, (T.isEmbedding 0).continuous⟩ (1, 1) a • u = u) →
      ∃ n : ℤ, FundamentalGroup.torusEquiv 1 1 a =
        (Multiplicative.ofAdd (n * r.1), Multiplicative.ofAdd (n * r.2)))
    (hN : ∀ (N : Subgroup (FundamentalGroup M (T.torus 0 (1, 1)))) (_ : N.Normal),
      IsCyclic (FundamentalGroup M (T.torus 0 (1, 1)) ⧸ N) → ∀ u : V, ∃ g ∈ N, g • u ≠ u) :
    ∃ S : Set M, IsEssentialSystem S ∧ ∃ p : S, (p : M) ∈ range (T.torus 0) ∧
      (∀ f : C(Circle, Circle × Circle), Function.Injective f → (∀ z, T.torus 0 (f z) ∈ S) →
        f.Homotopic ⟨fun z => (z ^ r.1, z ^ r.2), by fun_prop⟩ ∨
          f.Homotopic ⟨fun z => (z ^ (-r.1), z ^ (-r.2)), by fun_prop⟩) ∧
      ∀ N : Subgroup (FundamentalGroup M p), ∀ _ : N.Normal,
        IsCyclic (FundamentalGroup M p ⧸ N) →
        ¬ N ≤ (FundamentalGroup.map
          (⟨Subtype.val, continuous_subtype_val⟩ : C(connectedComponentIn S (p : M), M))
          ⟨p, mem_connectedComponentIn p.2⟩).range := by
  have hirr' := hirr.toOther (.ofOther Canon.isTopologicalManifoldWithBoundary_of_chartedSpace)
  have hor := Bridge.isOrientableManifold_of_isOrientableB_halfSpace hM
  have hT : Nonempty (Canon.manifoldBoundary 3 M ≃ₜ Canon.Torus) :=
    BoundaryTori.nonempty_homeomorph_torus ⟨T⟩
  let ι : C(Circle × Circle, M) := ⟨T.torus 0, (T.isEmbedding 0).continuous⟩
  obtain ⟨S, hS, hne, -, ⟨hcomp, hinj⟩, hred⟩ := Canon.exists_reduced_surface_of_action hG hadj
    hinv (W₀ := ∅) { toFun := fun z hz => hz.elim, map_loop := fun z hz => hz.elim,
                     map_path := fun z _ hz => hz.elim } (Or.inl rfl) hfix
  have hess : IsEssentialSystem S := hS.smooth.isEssentialSystem hne hcomp hinj
    (fun z hz => ⟨fun e => (hred z hz).1 ⟨e⟩ (hirr'.2 _ ⟨e⟩ (hS.smooth.component z).isTwoSided)⟩)
    (fun z hz => (hred z hz).2) hirr' hor
  obtain ⟨Lc⟩ := hS.complement
  obtain ⟨Ls⟩ := hS.surface
  -- an element round a loop of the surface fixes an end of the label
  have hend : ∀ (w : M) (hw : w ∈ S) (γ : Path (T.torus 0 (1, 1)) w) (η : Path w w),
      (∀ t, η t ∈ S) → ∀ g, FundamentalGroup.fundamentalGroupMulEquivOfPath γ g =
        FundamentalGroup.fromPath (qmk η) →
        g • (Ls.toFun w hw (qmk γ)).1.1 = (Ls.toFun w hw (qmk γ)).1.1 := by
    intro w hw γ η hη g hg
    have hg' : FundamentalGroup.fundamentalGroupMulEquivOfPath γ.symm
        (FundamentalGroup.fromPath (qmk η)) = g := by
      rw [← hg, FundamentalGroup.fundamentalGroupMulEquivOfPath_symm_apply]
    have h := congrArg (fun e : {e : V × V // G.Adj e.1 e.2} => e.1.1)
      (act_label_eq Ls hw γ η hη)
    rw [hg'] at h
    exact eq_inv_smul_iff.1 h.symm
  -- the surface meets the torus
  obtain ⟨z₀, hz₀⟩ : ∃ z, T.torus 0 z ∈ S := by
    by_contra! hout
    have key : ∀ v : ℤ × ℤ, ∃ n : ℤ, v = (n * r.1, n * r.2) := by
      intro v
      let a := (FundamentalGroup.torusEquiv 1 1).symm
        (Multiplicative.ofAdd v.1, Multiplicative.ofAdd v.2)
      obtain ⟨η, hη⟩ : ∃ η, a = FundamentalGroup.fromPath (qmk η) := by
        obtain ⟨η, hη⟩ := Quotient.exists_rep a.toPath
        exact ⟨η, congrArg FundamentalGroup.fromPath hη.symm⟩
      have hmap : FundamentalGroup.map ι (1, 1) a =
          FundamentalGroup.fromPath (qmk (η.map ι.continuous)) := by rw [hη]; rfl
      have h := act_label_eq Lc (hout (1, 1)) (Path.refl _) (η.map ι.continuous)
        (fun t => hout _)
      rw [show FundamentalGroup.fundamentalGroupMulEquivOfPath (Path.refl (T.torus 0 (1, 1))).symm
          (FundamentalGroup.fromPath (qmk (η.map ι.continuous))) =
            FundamentalGroup.map ι (1, 1) a by
        rw [Path.refl_symm, FundamentalGroup.fundamentalGroupMulEquivOfPath_refl, hmap]] at h
      obtain ⟨n, hn⟩ := hslope a ⟨_, eq_inv_smul_iff.1 h.symm⟩
      rw [MulEquiv.apply_symm_apply, Prod.ext_iff] at hn
      exact ⟨n, Prod.ext (Multiplicative.ofAdd.injective hn.1)
        (Multiplicative.ofAdd.injective hn.2)⟩
    obtain ⟨n, hn⟩ := key (1, 0)
    obtain ⟨m, hm⟩ := key (0, 1)
    rw [Prod.ext_iff] at hn hm
    rcases mul_eq_zero.1 hn.2.symm with h | h
    · exact one_ne_zero (hn.1.trans (by rw [h, zero_mul]))
    · exact one_ne_zero (hm.2.trans (by rw [h, mul_zero]))
  refine ⟨S, hess, ⟨_, hz₀⟩, ⟨z₀, rfl⟩, fun f hf hfS => ?_, fun N hNn hcyc hle => ?_⟩
  · -- the slope of the curves
    let γ : Path ((1, 1) : Circle × Circle) (f 1) := PathConnectedSpace.somePath _ _
    set a := (FundamentalGroup.fundamentalGroupMulEquivOfPath γ).symm (Canon.curveClass f)
    have hfix' : FundamentalGroup.fundamentalGroupMulEquivOfPath (γ.map ι.continuous)
        (FundamentalGroup.map ι (1, 1) a) =
          FundamentalGroup.fromPath
            (qmk ((Canon.circlePath.map f.continuous).map ι.continuous)) := by
      rw [← Canon.map_equivOfPath, MulEquiv.apply_symm_apply]
      rfl
    obtain ⟨n, hn⟩ := hslope a ⟨_, hend _ (hfS 1) (γ.map ι.continuous)
      ((Canon.circlePath.map f.continuous).map ι.continuous) (fun t => hfS _) _ hfix'⟩
    refine homotopic_zpow_of_torusEquiv_eq f hf (fun h1 => ?_) γ hn
    have hmem : ∀ y, T.torus 0 y ∈ Canon.manifoldBoundary 3 M := fun y => by
      rw [Canon.manifoldBoundary_eq_boundary, ← T.iUnion_range]
      exact mem_iUnion_of_mem 0 (mem_range_self _)
    let g : C(Circle × Circle, Canon.manifoldBoundary 3 M) :=
      ⟨fun y => ⟨T.torus 0 y, hmem y⟩, ι.continuous.subtype_mk hmem⟩
    refine hess.curveClass_ne_one (.ofOther Canon.isTopologicalManifoldWithBoundary_of_chartedSpace)
      hirr' hT (g.comp f)
      (fun u v h => hf ((T.isEmbedding 0).injective (congrArg Subtype.val h))) hfS ?_
    rw [Canon.curveClass, Canon.fundamentalGroup_map_comp]
    exact (congrArg _ h1).trans (map_one _)
  · -- no fibre
    let γ : Path ((1, 1) : Circle × Circle) z₀ := PathConnectedSpace.somePath _ _
    let e := FundamentalGroup.fundamentalGroupMulEquivOfPath (γ.map ι.continuous)
    let ψ := (QuotientGroup.mk' N).comp e.toMonoidHom
    have hψ : Function.Surjective ψ := (QuotientGroup.mk'_surjective N).comp e.surjective
    have hker : ψ.ker = N.comap e.toMonoidHom := by
      rw [← MonoidHom.comap_ker, QuotientGroup.ker_mk']
    let u : V := (Ls.toFun _ hz₀ (qmk (γ.map ι.continuous))).1.1
    obtain ⟨g, hg, hgu⟩ := hN ψ.ker inferInstance
      (MulEquiv.isCyclic (QuotientGroup.quotientKerEquivOfSurjective ψ hψ) |>.2 hcyc) u
    rw [hker] at hg
    obtain ⟨l, hl⟩ := hle hg
    induction l using Path.Homotopic.Quotient.ind with
    | _ η =>
      exact hgu (hend _ hz₀ (γ.map ι.continuous) (η.map continuous_subtype_val)
        (fun t => connectedComponentIn_subset _ _ (η t).2) g hl.symm)

end Manifold3.CyclicSurgery
