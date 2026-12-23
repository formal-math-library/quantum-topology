import Canon.Bridge.Proofs.Surface.DehnNielsenBaer.Inducing
import Canon.DefectTQFT.AGS.MappingClassAction.Proofs.GraphMarking
import Canon.DefectTQFT.AGS.MappingClassAction.Proofs.MarkedTwists
import Canon.Surface.CutSystem.Action.Proofs.CurveHomotopy
import Canon.Surface.Wajnryb.Proofs.HomeoConjugation

/-!
# The standard surface carried to a surface with a fat graph

The standard surface and a closed surface with a fat graph have the same relations in their
markings by the loops of the standard graph, so by the theorem of Dehn, Nielsen and Baer a
diffeomorphism carries the one marking to the other, up to a change of base point.

## Main results

* `DefectTQFT.AGS.exists_diffeomorph_marking`: the diffeomorphism.
* `DefectTQFT.AGS.Induces.marking`: it carries induced automorphisms along.
-/

open Set Function
open FactorizationHomology hiding Surface
open scoped Manifold ContDiff
open Canon.HandlebodyProfile Canon.StandardSurface
open FundamentalGroup (fundamentalGroupMulEquivOfPath)

noncomputable section

namespace DefectTQFT.AGS

/-- An automorphism induced in a marking is induced in the marking moved along a path. -/
theorem induces_changeBase {X F : Type*} [TopologicalSpace X] [Group F] {x y : X}
    {θ : F →* FundamentalGroup X x} (p : Path x y) {f : X ≃ₜ X} {φ : MulAut F}
    (h : f.Induces θ φ) :
    f.Induces ((fundamentalGroupMulEquivOfPath p).toMonoidHom.comp θ) φ := by
  obtain ⟨q, hq⟩ := h
  refine ⟨(p.symm.map f.continuous).trans (q.trans p), fun z => ?_⟩
  show fundamentalGroupMulEquivOfPath p (θ (φ z)) = fundamentalGroupMulEquivOfPath _
    (FundamentalGroup.map (f : C(X, X)) y (fundamentalGroupMulEquivOfPath p (θ z)))
  rw [hq, FundamentalGroup.map_fundamentalGroupMulEquivOfPath]
  simp only [FundamentalGroup.fundamentalGroupMulEquivOfPath_trans]
  refine congrArg _ (congrArg _ ?_)
  rw [show (p.symm.map f.continuous) = (p.map f.continuous).symm from (Path.map_symm _ _).symm]
  exact (FundamentalGroup.fundamentalGroupMulEquivOfPath_symm_apply _ _).symm

/-- A change of base point after a composite, taken in two steps. -/
theorem equivOfPath_comp {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] (k : C(Y, Z)) (d : C(X, Y)) {x : X} {y : Y} {z : Z}
    (p : Path (d x) y) (q : Path (k y) z) (w : FundamentalGroup X x) :
    fundamentalGroupMulEquivOfPath ((p.map k.continuous).trans q)
        (FundamentalGroup.map (k.comp d) x w) =
      fundamentalGroupMulEquivOfPath q (FundamentalGroup.map k y
        (fundamentalGroupMulEquivOfPath p (FundamentalGroup.map d x w))) := by
  rw [FundamentalGroup.map_fundamentalGroupMulEquivOfPath, FundamentalGroup.map_comp_apply]
  exact FundamentalGroup.fundamentalGroupMulEquivOfPath_trans _ _ _

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] [CompactSpace S] [T2Space S] {o : Manifold.Orientation (𝓡 2) S} {g : ℕ}

/-- **The standard surface carried to the surface.**  A diffeomorphism carries the marking of
the standard surface to that of the surface, up to a change of base point. -/
theorem exists_diffeomorph_marking (hg : 0 < g) (hS : Surface.IsOfType S g 0 0)
    (e : FatGraph (standardPattern g) o) :
    ∃ (D : Surface g ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S)
      (p : Path (D (base g)) (e.toMap (basePoint (standardPattern g)))),
      graphMarking e.toMap = (fundamentalGroupMulEquivOfPath p).toMonoidHom.comp
        ((FundamentalGroup.map ⟨D, D.continuous⟩ (base g)).comp (modelMarking g)) := by
  have := hS.connectedSpace
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) S
  have : PathConnectedSpace S := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  set v := e.toMap (basePoint (standardPattern g))
  -- the isomorphism of the two groups through the markings
  let Φ : LoopGroup g ≃* FundamentalGroup S v :=
    ((QuotientGroup.quotientKerEquivOfSurjective _ surjective_modelMarking).symm.trans
      (QuotientGroup.quotientMulEquivOfEq
        (ker_modelMarking.trans (ker_graphMarking hg hS e).symm))).trans
      (QuotientGroup.quotientKerEquivOfSurjective _ (surjective_graphMarking hg hS e))
  have hΦ : ∀ z, Φ (modelMarking g z) = graphMarking e.toMap z := fun z => by
    have h : (QuotientGroup.quotientKerEquivOfSurjective _ surjective_modelMarking).symm
        (modelMarking g z) = (QuotientGroup.mk z : _ ⧸ (modelMarking g).ker) := by
      rw [MulEquiv.symm_apply_eq]
      rfl
    simp only [Φ, MulEquiv.trans_apply, h, QuotientGroup.quotientMulEquivOfEq_mk]
    rfl
  obtain ⟨D₀, -⟩ := (closedOriented g).exists_diffeomorph_preserves ⟨o, hS⟩
  let p₀ : Path (D₀ (base g)) v := PathConnectedSpace.somePath _ _
  let E : LoopGroup g ≃* FundamentalGroup S v :=
    (MulEquiv.ofBijective (FundamentalGroup.map (D₀.toHomeomorph : C(Surface g, S)) (base g))
      (FundamentalGroup.map_homeomorph_bijective D₀.toHomeomorph (base g))).trans
      (fundamentalGroupMulEquivOfPath p₀)
  obtain ⟨f, hx, b, hf⟩ := hS.exists_homeomorph_map_eq_conj hg (E.symm.trans Φ)
  obtain ⟨Ψ, G, hGc, hG0, hG1⟩ := Surface.exists_diffeomorph_isotopy f
  let H : ContinuousMap.Homotopy (f : C(S, S)) (Ψ.toHomeomorph : C(S, S)) :=
    { toFun := fun q => G q.1 (f q.2)
      continuous_toFun := hGc.comp (continuous_fst.prodMk (f.continuous.comp continuous_snd))
      map_zero_left := fun y => by simp [hG0]
      map_one_left := fun y => hG1 y }
  obtain ⟨l, hl⟩ := Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath b⁻¹)
  have hb : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk l) = b⁻¹ :=
    congrArg FundamentalGroup.fromPath hl
  refine ⟨D₀.trans Ψ, ((p₀.map Ψ.continuous).trans
    (((H.evalAt v).symm.trans ((Path.refl v).cast hx rfl)).trans l)), MonoidHom.ext fun z => ?_⟩
  refine Eq.trans ?_ (equivOfPath_comp (Ψ.toHomeomorph : C(S, S))
    (D₀.toHomeomorph : C(Surface g, S)) p₀
    (((H.evalAt v).symm.trans ((Path.refl v).cast hx rfl)).trans l) (modelMarking g z)).symm
  rw [FundamentalGroup.fundamentalGroupMulEquivOfPath_trans,
    FundamentalGroup.fundamentalGroupMulEquivOfPath_trans,
    FundamentalGroup.map_eq_mulEquivOfPath_evalAt H v,
    FundamentalGroup.fundamentalGroupMulEquivOfPath_symm_apply, ← mapOfEq_eq (f : C(S, S)) hx, hf,
    FundamentalGroup.fundamentalGroupMulEquivOfPath_loop, hb, MulEquiv.trans_apply,
    MulAut.conj_apply, MulAut.conj_apply]
  refine Eq.trans ?_ (congrArg (fun a => b⁻¹ * (b * Φ a * b⁻¹) * b⁻¹⁻¹)
    (E.symm_apply_apply (modelMarking g z)).symm)
  rw [hΦ]
  group

omit [IsManifold (𝓡 2) ∞ S] [CompactSpace S] [T2Space S] in
/-- A diffeomorphism that carries the one marking to the other carries induced automorphisms
along. -/
theorem Induces.marking {e : C(GluingPattern.Carrier.{0} (standardPattern g), S)}
    {D : Surface g ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S} {p : Path (D (base g)) (e (basePoint (standardPattern g)))}
    (hD : graphMarking e = (fundamentalGroupMulEquivOfPath p).toMonoidHom.comp
      ((FundamentalGroup.map ⟨D, D.continuous⟩ (base g)).comp (modelMarking g)))
    {F : Surface g ≃ₜ Surface g} {F' : S ≃ₜ S} (hF : ∀ y, F' (D y) = D (F y))
    {τ : MulAut (FreeGroup (Fin (2 * g)))} (h : F.Induces (modelMarking g) τ) :
    F'.Induces (graphMarking e) τ := by
  rw [hD]
  exact induces_changeBase p (h.push (k := ⟨D, D.continuous⟩) hF)

end DefectTQFT.AGS
