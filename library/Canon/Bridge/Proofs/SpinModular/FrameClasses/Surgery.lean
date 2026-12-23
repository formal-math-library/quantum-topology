import Canon.Bridge.Proofs.SpinModular.FrameClasses.Gluing
import Canon.Bridge.Proofs.SpinModular.FrameClasses.SolidTorus
import Canon.Bridge.Proofs.SpinModular.FrameClasses.Exterior
import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.SublinkSpin

/-!
# Classes of frames of a surgery and their values on the meridians

Let `G` be an abelian group and `c` an element killed by two.  For a surgery on a framed link
`L` with linking matrix `l`, the classes on the positive frames of the manifold with values in `G`
that take the value `c` on a full turn correspond one to one to the families `v` of elements of
`G` with `∑ j, l i j • v j = l i i • c` for every component `i`.  The class of the family `v` has,
on the frames of a framed knot off the link, one more than the framing number times `c` plus the
combination of `v` by the linking numbers.  For `G = ℤ/2` and `c = 1` these are the spin
structures and the characteristic sublinks.

## Main definitions

* `SpinModular.HasSurgeryValues F ψ c s v`: the formula for framed knots off the link.

## Main results

* `SpinModular.hasSurgeryValues_iff`
* `SpinModular.existsUnique_surgeryValues`
* `SpinModular.existsUnique_class_surgeryValues`
-/

noncomputable section

open Module Set Function Metric
open scoped Manifold ContDiff Real

namespace SpinModular

open Canon
open Canon.SpinBall (PosMatrix rowVector matrixParity)
open Canon.Skein.FrameParity (E3)
open Canon.SpatialFramedLink

variable {M : Type} [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M]
  {o : ManifoldOrientation (𝓡 3) M} {G : Type*} [AddCommGroup G] {c : G}
  {F : SpatialFramedLink} {τ : Fin F.numComponents → ℝ × ℂ → E3} {ψ : SphereThree → M}
  {σ : Fin F.numComponents → ℝ × ℂ → M} {s : singularHomology 1 (PositiveFrames o 3) →+ G}
  {v : Fin F.numComponents → G}

/-- On the frames of every framed knot off the link, carried to the manifold by `ψ`, the class
`s` is one more than the framing number times `c`, plus the combination of `v` by the linking
numbers of the knot with the components. -/
def HasSurgeryValues (F : SpatialFramedLink) (ψ : SphereThree → M) (c : G)
    (s : singularHomology 1 (PositiveFrames o 3) →+ G) (v : Fin F.numComponents → G) : Prop :=
  ∀ (K : SpatialFramedLink) (i : Fin K.numComponents),
    (∀ t, K.curve i t ∉ F.toLink.image) →
    ∀ γ : C(Circle, PositiveFrames o 3), K.IsFrameCurve (ψ ∘ toSphereThree) i γ →
    ∀ lk : Fin F.numComponents → ℤ,
      (∀ j, (lk j : ℝ) = gaussLinkingIntegral (K.curve i) (F.curve j)) →
      s (closedCurveClass γ) = (1 + K.framingNumber i) • c + ∑ j, lk j • v j

/-- Along a framed knot off the link the parity of the frames of the knot over the coordinate
frame of the exterior is one more than the framing number. -/
theorem matrixParity_frameCurve (g : F.toLink.IsSurgeryGluing o τ ψ σ) (K : SpatialFramedLink)
    (i : Fin K.numComponents) (d : C(Circle, ↥F.toLink.complement))
    (hd : ∀ t, (d (Circle.exp (2 * π * t))).1 = K.curve i t)
    (γ : C(Circle, PositiveFrames o 3)) (hγ : K.IsFrameCurve (ψ ∘ toSphereThree) i γ) :
    ∃ R : C(Circle, PosMatrix), γ = PositiveFrames.combineMap R (g.exteriorFrame.comp d) ∧
      matrixParity (closedCurveClass R) = 1 + (K.framingNumber i : ZMod 2) := by
  have hfoot : ∀ z, PositiveFrames.foot o 3 ((g.exteriorFrame.comp d) z) =
      PositiveFrames.foot o 3 (γ z) := fun z => by
    obtain ⟨t, rfl⟩ := exists_exp_two_pi_eq z
    refine Eq.trans ?_ (PositiveFrames.proj_eq _ 0)
    rw [(hγ t).1]
    show ψ (toSphereThree (d _).1) = ψ (toSphereThree (K.curve i t))
    rw [hd]
  set R := PositiveFrames.ratioMap (g.exteriorFrame.comp d) γ hfoot with hR
  refine ⟨R, ContinuousMap.ext fun z => (PositiveFrames.combine_ratio _ _ (hfoot z)).symm, ?_⟩
  let a : C(Circle, E3) :=
    ⟨fun z => rowVector (R z).1 1, (SpinBall.continuous_rowVector 1).comp (by fun_prop)⟩
  let b : C(Circle, E3) :=
    ⟨fun z => rowVector (R z).1 0, (SpinBall.continuous_rowVector 0).comp (by fun_prop)⟩
  have ha : ∀ t, a (Circle.exp (2 * π * t)) = K.framing i t := fun t =>
    g.rowVector_ratio_exteriorFrame _ (γ _) (hfoot _) ((hγ t).2.trans (by rw [hd]))
  have hb : ∀ t, b (Circle.exp (2 * π * t)) = deriv (K.curve i) t := fun t =>
    g.rowVector_ratio_exteriorFrame _ (γ _) (hfoot _) ((hγ t).1.trans (by rw [hd]; rfl))
  let S : PosMatrix := ⟨!![0, 1, 0; 1, 0, 0; 0, 0, -1], by simp [Matrix.det_fin_three]⟩
  let R' : C(Circle, PosMatrix) := ⟨fun z => ⟨S.1 * (R z).1, by
    rw [Matrix.det_mul]
    exact mul_pos S.2 (R z).2⟩, by fun_prop⟩
  rw [closedCurveClass_eq_of_homotopic
    (SpinBall.homotopic_mul R R' S ⟨1, by simp⟩ fun z => (mul_one _).symm)]
  have h : ∀ z, LinearIndependent ℝ ![a z, b z] := fun z => by
    obtain ⟨t, rfl⟩ := exists_exp_two_pi_eq z
    rw [ha, hb]
    exact LinearIndependent.pair_symm_iff.1 (K.linearIndependent_deriv_framing i t)
  rw [matrixParity_eq_spacePairMap R' a b h
    (fun z => by ext j; simp [R', S, a, Matrix.vecMul, dotProduct, Fin.sum_univ_three])
    fun z => by ext j; simp [R', S, b, Matrix.vecMul, dotProduct, Fin.sum_univ_three]]
  obtain ⟨G, j, hG, hcurve, hfr, hn⟩ := K.exists_isKnot_component i
  rw [← hn]
  exact G.parity_frame_eq hG j a b h (fun t => (ha t).trans (congrFun hfr t).symm)
    fun t => (hb t).trans (by rw [hcurve])

variable (hc : c + c = 0)
  (hs : ∀ γ : C(Circle, PositiveFrames o 3), IsPlaneTurn γ → s (closedCurveClass γ) = c)

include hc hs in
/-- Along a framed knot off the link a class with the value `c` on turns is one more than the
framing number times `c`, plus its value on the coordinate frame of the exterior. -/
theorem apply_frameCurve (g : F.toLink.IsSurgeryGluing o τ ψ σ) (K : SpatialFramedLink)
    (i : Fin K.numComponents) (d : C(Circle, ↥F.toLink.complement))
    (hd : ∀ t, (d (Circle.exp (2 * π * t))).1 = K.curve i t)
    (γ : C(Circle, PositiveFrames o 3)) (hγ : K.IsFrameCurve (ψ ∘ toSphereThree) i γ) :
    s (closedCurveClass γ) = (1 + K.framingNumber i) • c +
      s (closedCurveClass (g.exteriorFrame.comp d)) := by
  obtain ⟨R, rfl, hR⟩ := matrixParity_frameCurve g K i d hd γ hγ
  rw [apply_combineMap hc hs, hR, ← twoTorsionHom_intCast hc (1 + K.framingNumber i)]
  push_cast
  rfl

include hc hs in
/-- The formula for framed knots off the link says that `v` are the linking coefficients of the
class on the coordinate frame of the exterior: the values on the meridians. -/
theorem hasSurgeryValues_iff (g : F.toLink.IsSurgeryGluing o τ ψ σ) :
    HasSurgeryValues F ψ c s v ↔
      HasLinkingValues F.toLink (s.comp (singularHomologyMap 1 g.exteriorFrame)) v := by
  constructor
  · intro h
    set α := s.comp (singularHomologyMap 1 g.exteriorFrame)
    obtain ⟨k, hk, -⟩ := existsUnique_linkingValues g.tubes α
    suffices v = k from this ▸ hk
    funext j
    obtain ⟨ε, hε, hlk⟩ := exists_meridianSign g.tubes j
    obtain ⟨K, i, hKi⟩ := g.tubes.exists_meridianKnot j
    have hK : ∀ t, K.curve i t ∉ F.toLink.image := fun t => by
      rw [hKi]
      exact g.tubes.apply_notMem_image _ (Circle.coe_ne_zero _)
    have hd : ∀ t, (g.tubes.discCircle j (Circle.exp (2 * π * t))).1 = K.curve i t := fun t => by
      rw [hKi]
      rfl
    obtain ⟨γ, hγ⟩ := exists_isFrameCurve g K i hK
    have e := h K i hK γ hγ
      (fun l => Canon.linkingNumber (g.tubes.areDisjointLoops_tubeMeridian j l)) fun l => by
        rw [linkingNumber_cast, hKi]
    rw [apply_frameCurve hc hs g K i _ hd γ hγ, add_right_inj, Finset.sum_eq_single j
      (fun l _ hl => by rw [hlk, if_neg hl, zero_smul]) fun hj => absurd (Finset.mem_univ j) hj,
      hlk, if_pos rfl] at e
    have e' : α (closedCurveClass (g.tubes.discCircle j)) = ε • v j := by
      rw [AddMonoidHom.comp_apply, singularHomologyMap_closedCurveClass]
      exact e
    simpa [smul_smul, hε] using congrArg (ε • ·) (e'.symm.trans (hk.apply_discCircle g.tubes hlk))
  · intro h K i hK γ hγ lk hlk
    obtain ⟨d, hd⟩ := K.exists_circleMap_complement i hK
    have hdis : ∀ j, AreDisjointLoops (K.curve i) (F.curve j) := fun j =>
      { contDiff_left := (K.smooth i).of_le (by simp)
        contDiff_right := (F.smooth j).of_le (by simp)
        periodic_left := K.periodic i
        periodic_right := F.periodic j
        apply_ne := fun a b h => hK a (mem_iUnion.2 ⟨j, b, h.symm⟩) }
    have hα := h d (K.curve i) hdis hd
    rw [AddMonoidHom.comp_apply, singularHomologyMap_closedCurveClass] at hα
    rw [apply_frameCurve hc hs g K i d hd γ hγ, hα]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by
      rw [linkingNumber_eq_of_eq_intCast (hdis j) (hlk j).symm]

/-- A class on the complement has on a longitude the combination of its linking coefficients by
the linking matrix. -/
theorem HasLinkingValues.apply_longitude {α : singularHomology 1 ↥F.toLink.complement →+ G}
    (hα : HasLinkingValues F.toLink α v) (hτ : F.toLink.HasTubeFramings τ F.framingNumber)
    (i : Fin F.numComponents) {r : ℝ} (hr : 0 < r) (d : C(Circle, ↥F.toLink.complement))
    (hd : ∀ t, (d (Circle.exp (2 * π * t))).1 = τ i (t, (r : ℂ))) :
    α (closedCurveClass d) = ∑ j, F.linkingMatrix i j • v j := by
  have h : ∀ j, AreDisjointLoops (fun t => τ i (t, (r : ℂ))) (F.curve j) := fun j =>
    { contDiff_left := ((hτ.1.smooth i).comp (contDiff_id.prodMk contDiff_const)).of_le (by simp)
      contDiff_right := (F.smooth j).of_le (by simp)
      periodic_left := fun t => hτ.1.periodic i t _
      periodic_right := F.periodic j
      apply_ne := fun s t e => hr.ne' (Complex.ofReal_eq_zero.1
        (hτ.1.eq_imp i j _ _ (e.trans (hτ.1.core j t).symm)).2.1) }
  rw [hα d _ h hd]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact congrArg (fun n : ℤ => n • v j)
    ((linkingNumber_comm (h j).symm).trans (linkingNumber_longitude_of_pos hτ i j hr (h j).symm))

include hc hs in
/-- A class with the value `c` on turns has unique values on the meridians, and they solve the
characteristic equations of the linking matrix. -/
theorem existsUnique_surgeryValues (hτ : F.toLink.HasTubeFramings τ F.framingNumber)
    (g : F.toLink.IsSurgeryGluing o τ ψ σ) :
    ∃! v : Fin F.numComponents → G, HasSurgeryValues F ψ c s v ∧
      ∀ i, ∑ j, F.linkingMatrix i j • v j = F.linkingMatrix i i • c := by
  obtain ⟨k, hk, huniq⟩ := existsUnique_linkingValues g.tubes
    (s.comp (singularHomologyMap 1 g.exteriorFrame))
  refine ⟨k, ⟨(hasSurgeryValues_iff hc hs g).2 hk, fun i => ?_⟩,
    fun w hw => huniq w ((hasSurgeryValues_iff hc hs g).1 hw.1)⟩
  obtain ⟨η, e, -, -, he⟩ := g.exists_solidFrame i
  obtain ⟨m, hm, hm0⟩ := g.exists_discBoundary i (r := 1 / 2) (by norm_num) (by norm_num)
  obtain ⟨d, A, hd, hA, -, hcomb⟩ :=
    g.exists_longitude hτ i e he (r := 1 / 2) (by norm_num) (by norm_num) m hm
  have h := congrArg (fun γ => s (closedCurveClass γ)) hcomb
  simp only [apply_combineMap hc hs, hA, twoTorsionHom_intCast,
    ← singularHomologyMap_closedCurveClass e, hm0, map_zero] at h
  have hsum := hk.apply_longitude hτ i (by norm_num) d hd
  rw [AddMonoidHom.comp_apply, singularHomologyMap_closedCurveClass] at hsum
  rw [hsum, ← show F.linkingMatrix i i = F.framingNumber i from dif_pos rfl] at h
  calc ∑ j, F.linkingMatrix i j • k j
      = -(F.linkingMatrix i i • c) := eq_neg_of_add_eq_zero_right h.symm
    _ = F.linkingMatrix i i • c := by rw [← smul_neg, neg_eq_of_add_eq_zero_left hc]

omit hs in
include hc in
/-- A solution of the characteristic equations is the family of values on the meridians of exactly
one class with the value `c` on turns. -/
theorem existsUnique_class_surgeryValues (hτ : F.toLink.HasTubeFramings τ F.framingNumber)
    (g : F.toLink.IsSurgeryGluing o τ ψ σ)
    (hv : ∀ i, ∑ j, F.linkingMatrix i j • v j = F.linkingMatrix i i • c) :
    ∃! s : singularHomology 1 (PositiveFrames o 3) →+ G,
      (∀ γ : C(Circle, PositiveFrames o 3), IsPlaneTurn γ → s (closedCurveClass γ) = c) ∧
        HasSurgeryValues F ψ c s v := by
  classical
  set U : Set M := range g.spatial
  have hU : IsOpen U := g.isOpenEmbedding_spatial.isOpen_range
  let hUhom : ↥F.toLink.complement ≃ₜ ↥U := g.isOpenEmbedding_spatial.isEmbedding.toHomeomorph
  let eU : C(↥U, PositiveFrames o 3) :=
    g.exteriorFrame.comp ⟨hUhom.symm, hUhom.symm.continuous⟩
  have heU : ∀ x, PositiveFrames.foot o 3 (eU x) = x := fun x => by
    show g.spatial (hUhom.symm x) = x.1
    exact congrArg Subtype.val (hUhom.apply_symm_apply x)
  obtain ⟨α, hα, hαuniq⟩ := existsUnique_hom_linkingValues hτ.1 v
  obtain ⟨u₀, ⟨hu₀, hu₀d⟩, -⟩ := existsUnique_hasTurnValue_of_field hc eU heU
    (α.comp (singularHomologyMap 1 ⟨hUhom.symm, hUhom.symm.continuous⟩))
  have hval : ∀ d : C(Circle, ↥F.toLink.complement),
      u₀ (closedCurveClass ((fieldLift eU heU).comp
        ((⟨hUhom, hUhom.continuous⟩ : C(↥F.toLink.complement, ↥U)).comp d))) =
      α (closedCurveClass d) := fun d => by
    rw [hu₀d, AddMonoidHom.comp_apply, singularHomologyMap_closedCurveClass]
    exact congrArg (fun d => α (closedCurveClass d))
      (ContinuousMap.ext fun z => hUhom.symm_apply_apply (d z))
  -- the pieces: the solid tori and a ball about the added point
  obtain ⟨W, hWo, hWd, hWs, hWU, hcover, eW, heW⟩ := g.exists_pointBall
  choose η e hη hfoot he using g.exists_solidFrame
  let P : Option (Fin F.numComponents) → Set M := fun a =>
    a.elim W (Link.IsSurgeryGluing.solidTorus σ)
  have hPo : ∀ a, IsOpen (P a) := fun a => by
    cases a
    exacts [hWo, g.isOpen_solidTorus _]
  have hdisj : Pairwise fun a b => Disjoint (P a) (P b) := fun a b hab => by
    cases a <;> cases b
    exacts [absurd rfl hab, hWd _, (hWd _).symm,
      g.disjoint_solidTorus fun h => hab (congrArg some h)]
  have hconn : ∀ a, IsPathConnected (U ∩ P a) := fun a => by
    cases a with
    | none => exact hWU.isPathConnected
    | some i =>
      rw [inter_comm]
      exact g.isPathConnected_inter_spatial (g.isOpen_solidTorus i)
        (Link.IsSurgeryGluing.isPreconnected_solidTorus_param.image _
          (g.continuous_solid i).continuousOn)
        ⟨σ i (0, 0), _, ⟨trivial, mem_ball_self one_pos⟩, rfl⟩
  have hpiece : ∀ a, ∃! u : singularHomology 1 ↥(framesOver o (P a)) →+ G, HasTurnValue c u ∧
      restrictHom (inter_subset_right (s := framesOver o U)) u =
        restrictHom inter_subset_left u₀ := fun a => by
    cases a with
    | none =>
      have := hWs.simplyConnectedSpace
      have := hWU.simplyConnectedSpace
      refine existsUnique_hasTurnValue_extension hc eW heW u₀ hu₀ ⟨0, ?_, fun β _ => ?_⟩
      · refine addMonoidHom_ext_closedCurveClass fun d => ?_
        have h0 : closedCurveClass (X := ↥(U ∩ W)) d = 0 := closedCurveClass_eq_zero d
        exact (congrArg _ h0).trans ((map_zero _).trans (((congrArg _ h0).trans (map_zero _)).symm))
      · exact addMonoidHom_ext_closedCurveClass fun d => by
          rw [closedCurveClass_eq_zero, map_zero, map_zero]
    | some i =>
      obtain ⟨Φ, hΦ⟩ := g.exists_solidTorusHomeomorph i
      obtain ⟨m, hm, -⟩ := g.exists_discBoundary i (r := 1 / 2) (by norm_num) (by norm_num)
      obtain ⟨d, A, hd, hA, hdm, hcomb⟩ :=
        g.exists_longitude hτ i (e i) (he i) (r := 1 / 2) (by norm_num) (by norm_num) m hm
      have hmU : ∀ z, (m z).1 ∈ U ∩ P (some i) := fun z => ⟨⟨d z, hdm z⟩, (m z).2⟩
      let m' : C(Circle, ↥(U ∩ P (some i))) := ⟨fun z => ⟨(m z).1, hmU z⟩, by fun_prop⟩
      refine existsUnique_hasTurnValue_extension hc (e i) (hfoot i) u₀ hu₀
        (existsUnique_hom_solidTorus inter_subset_right Φ (fun p => ?_) _ (r := 1 / 2)
          (by norm_num) (by norm_num) m' (fun z => ?_) ?_)
      · have h0 : ∀ a : Circle, ∀ w : ↥(ball (0 : ℂ) 1),
            Link.onSolidTorus (σ i) (a, w.1) = σ i (Complex.arg a / (2 * π), w.1) := fun _ _ => rfl
        constructor
        · intro hp hz
          have h1 : (Φ p).1 ∈ range g.spatial ∩ Link.IsSurgeryGluing.solidTorus σ i := hp
          rw [g.solidTorus_inter_spatial, hΦ, h0] at h1
          obtain ⟨q, ⟨-, -, hq⟩, hqe⟩ := h1
          exact hq ((g.solid_eq_imp hqe).2.1.symm.trans hz)
        · intro hz
          show (Φ p).1 ∈ range g.spatial ∩ Link.IsSurgeryGluing.solidTorus σ i
          rw [g.solidTorus_inter_spatial, hΦ, h0]
          exact mem_image_of_mem _ ⟨trivial, p.2.2, hz⟩
      · refine ⟨?_, (hm z).trans ?_⟩
        · rw [mem_ball_zero_iff, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real]
          norm_num
        · rw [hΦ]
          show _ = σ i (Complex.arg (((1 : Circle) : ℂ)) / (2 * π), _)
          simp
      · refine (congrArg u₀ (singularHomologyMap_closedCurveClass _ _)).trans ?_
        let dU : C(Circle, ↥U) :=
          (⟨hUhom, hUhom.continuous⟩ : C(↥F.toLink.complement, ↥U)).comp d
        refine (hu₀.apply_closedCurveClass hc eU heU _ dU A fun z => ?_).trans ?_
        · show (e i) (m z) = PositiveFrames.combine (A z) (g.exteriorFrame (hUhom.symm (dU z)))
          rw [show hUhom.symm (dU z) = d z from hUhom.symm_apply_apply (d z)]
          exact DFunLike.congr_fun hcomb z
        · rw [hval, hA, hα.apply_longitude hτ i (by norm_num) d hd, hv i,
            show F.linkingMatrix i i = F.framingNumber i from dif_pos rfl, twoTorsionHom_intCast,
            ← smul_add, hc, smul_zero]
  obtain ⟨s, ⟨hs, hsu⟩, huniq⟩ := existsUnique_class_of_pieces hU hPo hdisj
    (fun x => (hcover x).imp id fun h => h.elim (fun h => ⟨none, h⟩) fun ⟨j, h⟩ => ⟨some j, h⟩)
    eU heU hconn u₀ hu₀ hpiece
  have hext : ∀ (t : singularHomology 1 (PositiveFrames o 3) →+ G)
      (d : C(Circle, ↥F.toLink.complement)),
      t (closedCurveClass (g.exteriorFrame.comp d)) =
        (t.comp (singularHomologyMap 1 (subtypeInclusion (framesOver o U))))
          (closedCurveClass ((fieldLift eU heU).comp
            ((⟨hUhom, hUhom.continuous⟩ : C(↥F.toLink.complement, ↥U)).comp d))) := fun t d => by
    rw [AddMonoidHom.comp_apply, singularHomologyMap_closedCurveClass]
    exact congrArg (fun d => t (closedCurveClass d)) (ContinuousMap.ext fun z =>
      (congrArg g.exteriorFrame (hUhom.symm_apply_apply (d z))).symm)
  refine ⟨s, ⟨hs, (hasSurgeryValues_iff hc hs g).2 ?_⟩, fun t ht => huniq t ⟨ht.1, ?_⟩⟩
  · suffices s.comp (singularHomologyMap 1 g.exteriorFrame) = α by rwa [this]
    refine addMonoidHom_ext_closedCurveClass fun d => ?_
    rw [AddMonoidHom.comp_apply, singularHomologyMap_closedCurveClass, hext, hsu, hval]
  · have hα' : t.comp (singularHomologyMap 1 g.exteriorFrame) = α :=
      hαuniq _ ((hasSurgeryValues_iff hc ht.1 g).1 ht.2)
    refine (hasTurnValue_comp_subtypeInclusion ht.1 _).ext_of_field hc hu₀ eU heU fun d => ?_
    obtain ⟨d, rfl⟩ : ∃ d', (⟨hUhom, hUhom.continuous⟩ : C(↥F.toLink.complement, ↥U)).comp d' = d :=
      ⟨(⟨hUhom.symm, hUhom.symm.continuous⟩ : C(↥U, ↥F.toLink.complement)).comp d,
        ContinuousMap.ext fun z => hUhom.apply_symm_apply (d z)⟩
    rw [← hext, hval, ← hα', AddMonoidHom.comp_apply, singularHomologyMap_closedCurveClass]

end SpinModular

end
