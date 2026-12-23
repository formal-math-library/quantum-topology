import Canon.Bridge.Proofs.Clasper.Surgery
import Canon.Bridge.Proofs.Manifold3.YFiltration.Classes
import Canon.Other.Proofs.Lemmas.Knot.TorusClass
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.SeifertTubeExists

/-!
# The two filtrations by algebraically split links

The bijection of the classes of homology spheres carries `Manifold3.asFiltration` to
`Canon.algebraicallySplitFiltration`: a link with a tube is a framed link on the circle, its
framing `k` says that the tube turned back by `k` is Seifert framed, and vanishing linking
numbers are null-homologous cores on both sides.

## Main results

* `Knot.Tube.hasFraming_iff_isSeifertFramedTube`
* `Knot.Tube.isUnitFramedSplitLink_circleTube_iff`
* `Manifold3.map_asFiltration_eq`
-/

open Set Topology
open scoped Manifold ContDiff

noncomputable section

namespace Canon

/-- The image of the standard loop of the circle under a curve is the class of any loop with the
same points. -/
theorem mapOfEq_circlePath_eq_fromPath {Y : Type*} [TopologicalSpace Y] (γ : C(Circle, Y)) {y : Y}
    (hy : γ 1 = y) (p : Path y y) (h : ∀ s, p s = γ (circlePath s)) :
    FundamentalGroup.mapOfEq γ hy (FundamentalGroup.fromPath ⟦circlePath⟧) =
      FundamentalGroup.fromPath ⟦p⟧ := by
  subst hy
  rw [show p = circlePath.map γ.continuous from Path.ext (funext h)]
  exact (FundamentalGroup.mapOfEq_apply _ _ _).trans (Path.Homotopic.Quotient.cast_rfl_rfl _)

end Canon

namespace Knot.Tube

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ}
  {L : Link (𝓡 3) M n}

/-- The torus about a component of a link, in the complement of that component. -/
def componentTorus (T : Tube L) (i : Fin n) (hc : Continuous (T.circleTube i)) :
    C(Canon.Torus, ↥(range (L i))ᶜ) :=
  ⟨fun p => ⟨T.circleTube i (p.1, (p.2 : ℂ)), T.apply_notMem_range i _ (Circle.coe_ne_zero _)⟩,
    (hc.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _⟩

variable [IsManifold (𝓡 3) ∞ M]

/-- A component of an orientation preserving tube has framing `k` exactly when the tube turned
back by `k` is Seifert framed. -/
theorem hasFraming_iff_isSeifertFramedTube (T : Tube L) {o : Manifold.Orientation (𝓡 3) M}
    (hT : T.PreservesOrientation o) (i : Fin n) (k : ℤ) :
    T.HasFraming i k ↔ Canon.IsSeifertFramedTube o.toOther (Canon.coreCircle (T.circleTube i))
      fun p => T.circleTube i (p.1, p.2 * ((p.1 ^ (-k) : Circle) : ℂ)) := by
  rw [T.coreCircle_circleTube i]
  have e : (fun p : Circle × ℂ => T.circleTube i (p.1, p.2 * ((p.1 ^ (-k) : Circle) : ℂ))) =
      T.circleTube i ∘ Canon.discTwist (-k) := funext fun p => by
    rw [Function.comp_apply, Canon.discTwist_apply, mul_comm]
  rw [e]
  have hτ := (T.isOrientedTube_circleTube hT i).comp_discTwist (-k)
  let F := T.componentTorus i (T.isOpenEmbedding_circleTube i).continuous
  have hb : F 1 = T.framingBase i := Subtype.ext (by
    show T.circleTube i (1, ((1 : Circle) : ℂ)) = T i (0, 1)
    rw [← Circle.exp_zero, T.circleTube_exp, Circle.exp_zero, Circle.coe_one])
  let G : FundamentalGroup Canon.Torus 1 →*
      Abelianization (FundamentalGroup ↥(range (L i))ᶜ (T.framingBase i)) :=
    Abelianization.of.comp (FundamentalGroup.mapOfEq F hb)
  have hG : ∀ (p q : ℤ) (γ : Path (T.framingBase i) (T.framingBase i)),
      (∀ s, γ s = F (Canon.torusCurve p q (Canon.circlePath s))) →
      G (Canon.torusBaseClass p q) =
        Abelianization.of (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) := by
    intro p q γ hγ
    have h1 : Canon.torusCurve p q 1 = 1 := by simp [Canon.torusCurve, Prod.ext_iff]
    refine congrArg Abelianization.of ?_
    rw [Canon.torusBaseClass]
    exact (Canon.mapOfEq_comp F (Canon.torusCurve p q) h1 hb
      (show (F.comp (Canon.torusCurve p q)) 1 = T.framingBase i by
        rw [ContinuousMap.comp_apply, h1, hb]) _).trans
      (Canon.mapOfEq_circlePath_eq_fromPath _ _ γ hγ)
  have hpar : G (Canon.torusBaseClass 0 1) = T.parallelHomology i :=
    hG 0 1 (T.parallelLoop i) fun s => Subtype.ext (by
      show T i (2 * Real.pi * s, 1) = T.circleTube i
        ((Canon.circlePath s) ^ (1 : ℤ), (((Canon.circlePath s) ^ (0 : ℤ) : Circle) : ℂ))
      rw [zpow_one, zpow_zero, Circle.coe_one]
      exact (T.circleTube_exp i _ _).symm)
  have hmer : G (Canon.torusBaseClass 1 0) = T.meridianHomology i :=
    hG 1 0 (T.meridianLoop i) fun s => Subtype.ext (by
      show T i (0, Complex.exp (2 * Real.pi * s * Complex.I)) = T.circleTube i
        ((Canon.circlePath s) ^ (0 : ℤ), (((Canon.circlePath s) ^ (1 : ℤ) : Circle) : ℂ))
      rw [zpow_one, zpow_zero]
      refine Eq.trans ?_ (congrArg (fun z => T.circleTube i (z, _)) Circle.exp_zero)
      rw [T.circleTube_exp]
      show _ = T i (0, (Circle.exp (2 * Real.pi * s) : ℂ))
      simp [Circle.coe_exp])
  have hpt : ∀ z, hτ.longitude z = F (Canon.torusCurve (-k) 1 z) := fun z => Subtype.ext (by
    show T.circleTube i (Canon.discTwist (-k) (z, 1)) =
      T.circleTube i (z ^ (1 : ℤ), ((z ^ (-k) : Circle) : ℂ))
    rw [Canon.discTwist_apply, zpow_one, mul_one])
  let γ : Path (T.framingBase i) (T.framingBase i) :=
    (Canon.circlePath.map hτ.longitude.continuous).cast
      (((congrArg F (by simp [Canon.torusCurve, Prod.ext_iff])).trans hb).symm.trans (hpt 1).symm)
      (((congrArg F (by simp [Canon.torusCurve, Prod.ext_iff])).trans hb).symm.trans (hpt 1).symm)
  have hnull : Canon.IsNullHomologousCurve hτ.longitude ↔
      G (Canon.torusBaseClass (-k) 1) = 1 := by
    rw [hG (-k) 1 γ fun s => hpt _]
    exact Iff.trans (b := Abelianization.of (FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.mk (Canon.circlePath.map hτ.longitude.continuous))) = 1) Iff.rfl
      (Knot.abelianization_fromPath_eq_one_congr _ γ fun s => rfl)
  have hk : G (Canon.torusBaseClass (-k) 1) = T.parallelHomology i / T.meridianHomology i ^ k := by
    rw [show Canon.torusBaseClass (-k) 1 =
        Canon.torusBaseClass 0 1 * (Canon.torusBaseClass 1 0 ^ k)⁻¹ by
      rw [Canon.torusBaseClass_zpow, ← Canon.torusBaseClass_neg, Canon.torusBaseClass_mul]
      congr 1 <;> ring, map_mul, map_inv, map_zpow, hpar, hmer, ← div_eq_mul_inv]
  constructor
  · intro h
    exact ⟨hτ, hnull.2 (by rw [hk, h, div_self'])⟩
  · rintro ⟨_, hn⟩
    exact div_eq_one.1 (hk ▸ hnull.1 hn)

/-- The circle form of an orientation preserving tube is an algebraically split unit-framed link
exactly when the linking classes of the components vanish and the tube is unit-framed. -/
theorem isUnitFramedSplitLink_circleTube_iff (T : Tube L) {o : Manifold.Orientation (𝓡 3) M}
    (hT : T.PreservesOrientation o) :
    Canon.IsUnitFramedSplitLink o.toOther T.circleTube ↔
      (∀ (i j : Fin n) (h : i ≠ j), Manifold3.linkingHomology L h = 1) ∧ T.HasUnitFraming := by
  have hcore : ∀ i, Canon.coreCircle (T.circleTube i) = range (L i) := T.coreCircle_circleTube
  constructor
  · rintro ⟨-, hu, hs⟩
    refine ⟨fun i j h => ?_, ?_⟩
    · obtain ⟨γ, hγ, hn⟩ := hs j i h.symm
      let ι : C(↥(Canon.coreCircle (T.circleTube i))ᶜ, ↥(range (L i))ᶜ) :=
        ⟨fun x => ⟨x, hcore i ▸ x.2⟩, continuous_subtype_val.subtype_mk _⟩
      exact (Knot.abelianization_fromPath_eq_one_congr
        (Canon.circlePath.map (ι.comp γ).continuous) (Manifold3.componentLoop L h) fun s =>
          Subtype.ext ((hγ _).trans ((T.circleTube_exp j _ _).trans (T.core j _)))).1 (hn.comp ι)
    · choose ε hε using hu
      exact ⟨ε, fun i => (T.hasFraming_iff_isSeifertFramedTube hT i _).2 (hε i)⟩
  · rintro ⟨hL, ε, hε⟩
    refine ⟨T.isFramedLinkTubes_circleTube hT,
      fun i => ⟨ε i, (T.hasFraming_iff_isSeifertFramedTube hT i _).1 (hε i)⟩, fun i j h => ?_⟩
    have hne : ∀ z, T.circleTube i (z, 0) ∈ (Canon.coreCircle (T.circleTube j))ᶜ := fun z => by
      rintro ⟨w, hw⟩
      exact disjoint_left.1 (T.disjoint_range_circleTube h) (mem_range_self (z, 0)) ⟨_, hw⟩
    let γ : C(Circle, ↥(Canon.coreCircle (T.circleTube j))ᶜ) :=
      ⟨fun z => ⟨_, hne z⟩,
        ((T.isOpenEmbedding_circleTube i).continuous.comp (by fun_prop)).subtype_mk _⟩
    refine ⟨γ, fun z => rfl, ?_⟩
    let ι : C(↥(range (L j))ᶜ, ↥(Canon.coreCircle (T.circleTube j))ᶜ) :=
      ⟨fun x => ⟨x, (hcore j).symm ▸ x.2⟩, continuous_subtype_val.subtype_mk _⟩
    let γ' : C(Circle, ↥(range (L j))ᶜ) :=
      ⟨fun z => ⟨γ z, hcore j ▸ (γ z).2⟩, (continuous_subtype_val.comp γ.continuous).subtype_mk _⟩
    have hn : Canon.IsNullHomologousCurve γ' :=
      (Knot.abelianization_fromPath_eq_one_congr
        (Canon.circlePath.map γ'.continuous) (Manifold3.componentLoop L h.symm) fun s =>
          Subtype.ext ((T.circleTube_exp i _ _).trans (T.core i _))).2 (hL j i h.symm)
    exact hn.comp ι

end Knot.Tube

namespace Manifold3

/-- **The two filtrations by algebraically split links agree.** -/
theorem map_asFiltration_eq (R : Type) [CommRing R] (d : ℕ) :
    (asFiltration R d).map (Finsupp.lmapDomain R R HomologySphereClass.otherEquiv) =
      Canon.algebraicallySplitFiltration R d := by
  classical
  rw [asFiltration, Submodule.map_span, Canon.algebraicallySplitFiltration]
  congr 1
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨_, ⟨M, L, T, hM, hL, hu, W, hW, hsurg, rfl⟩, rfl⟩
    have hT : T.PreservesOrientation M.orientation := fun i => by
      obtain ⟨c, e, L', T', hT', hS⟩ := hsurg Finset.univ
      have h := hS.2.1 (e.symm ⟨i, Finset.mem_univ i⟩)
      rwa [hT', e.apply_symm_apply] at h
    exact ⟨Canon.OrientedHomologySphere.ofBundled M hM, T.circleTube,
      fun s => Canon.OrientedHomologySphere.ofBundled (W s) (hW s),
      (T.isUnitFramedSplitLink_circleTube_iff hT).2 ⟨hL.2, hu⟩,
      fun s => (hsurg s).isFramedSurgery,
      HomologySphereClass.lmapDomain_otherEquiv_sum R W hW⟩
  · rintro _ ⟨P, τ, N, hτ, hsurg, rfl⟩
    let M := BordismB.ClosedOrientedManifold.ofOther P.toClosedOrientedManifold
    let W := fun s => BordismB.ClosedOrientedManifold.ofOther (N s).toClosedOrientedManifold
    have hM := Canon.OrientedHomologySphere.isIntegralHomologySphere_ofOther P
    have hW := fun s => Canon.OrientedHomologySphere.isIntegralHomologySphere_ofOther (N s)
    obtain ⟨L, T, hT, hTe, rfl⟩ :=
      Canon.IsFramedLinkTubes.exists_tube (o := M.orientation) hτ.1
    obtain ⟨hL, hu⟩ := (T.isUnitFramedSplitLink_circleTube_iff hT).1 hτ
    refine ⟨_, ⟨M, L, T, hM, ⟨hM, hL⟩, hu, W, hW, fun s => ?_, rfl⟩,
      HomologySphereClass.lmapDomain_otherEquiv_sum R W hW⟩
    simp only [hTe]
    exact Clasper.isTubeSurgery_of_isFramedSurgery (oM := M.orientation)
      (oN := (W s).orientation) (hsurg s)

end Manifold3

end
