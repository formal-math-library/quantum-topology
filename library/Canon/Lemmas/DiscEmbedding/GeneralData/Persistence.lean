/-
Transverse meetings of two families of maps persist under small changes of the parameter.
-/
import Canon.Lemmas.Manifold.Intersection
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-!
# Persistence of transverse meetings

Let `F : A × P → N` and `G : B × P → N` be families of maps of class `C¹` from manifolds of
complementary dimensions, depending on a parameter in a finite-dimensional space `P`.  Near a
transverse meeting of `F (·, w₀)` and `G (·, w₀)` there is, for every parameter near `w₀`, exactly
one meeting, and it is transverse and has the same sign.  So where the meetings stay in a compact
set their number and the sum of their signs do not change.

## Main results

* `DiscEmbedding.eventually_intersectionSign_eq`: the sign is locally constant.
* `DiscEmbedding.eventually_forall_meeting`: the meetings in a part of the product persist.
-/

open Set Function Filter Manifold Module
open scoped Manifold ContDiff Topology

noncomputable section

namespace DiscEmbedding

variable {EA : Type*} [NormedAddCommGroup EA] [NormedSpace ℝ EA] [FiniteDimensional ℝ EA]
  {HA : Type*} [TopologicalSpace HA] {IA : ModelWithCorners ℝ EA HA}
  {A : Type*} [TopologicalSpace A] [ChartedSpace HA A] [IsManifold IA 1 A]
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB 1 B]
  {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] [FiniteDimensional ℝ EN]
  {HN : Type*} [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN}
  {N : Type*} [TopologicalSpace N] [ChartedSpace HN N] [IsManifold IN 1 N]
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {F : A × P → N} {G : B × P → N}

omit [FiniteDimensional ℝ EA] in
/-- The change of coordinates at `x` from the chart at `y` to the chart at `x` undoes the one in
the other direction. -/
theorem tangentCoordChange_left_inv {x y : A} (hx : x ∈ (extChartAt IA y).source) (v : EA) :
    tangentCoordChange IA y x x (tangentCoordChange IA x y x v) = v := by
  rw [tangentCoordChange_comp ⟨⟨mem_extChartAt_source x, hx⟩, mem_extChartAt_source x⟩,
    tangentCoordChange_self (mem_extChartAt_source x)]

/-- **The sign of a transverse meeting is locally constant**: the meetings of two families near
a transverse one are transverse and have its sign. -/
theorem eventually_intersectionSign_eq (oA : Manifold.Orientation IA A)
    (oB : Manifold.Orientation IB B) (oN : Manifold.Orientation IN N)
    (hF : ContMDiff (IA.prod 𝓘(ℝ, P)) IN 1 F) (hG : ContMDiff (IB.prod 𝓘(ℝ, P)) IN 1 G)
    (hdim : finrank ℝ EA + finrank ℝ EB = finrank ℝ EN) {a : A} {b : B} {w₀ : P}
    (hab : F (a, w₀) = G (b, w₀))
    (ht : Surjective (sumDeriv IA IB IN (fun x => F (x, w₀)) (fun y => G (y, w₀)) a b)) :
    ∀ᶠ z in 𝓝 ((a, b), w₀), F (z.1.1, z.2) = G (z.1.2, z.2) →
      Surjective (sumDeriv IA IB IN (fun x => F (x, z.2)) (fun y => G (y, z.2)) z.1.1 z.1.2) ∧
      intersectionSign oA oB oN (fun x => F (x, z.2)) (fun y => G (y, z.2)) z.1.1 z.1.2 =
        intersectionSign oA oB oN (fun x => F (x, w₀)) (fun y => G (y, w₀)) a b := by
  classical
  set z₀ : (A × B) × P := ((a, b), w₀) with hz₀
  -- the two differentials in fixed coordinates depend continuously on the point
  have h1 : ContMDiffAt ((IA.prod IB).prod 𝓘(ℝ, P)) 𝓘(ℝ, EA →L[ℝ] EN) 0
      (inTangentCoordinates IA IN (fun z => z.1.1) (fun z => F (z.1.1, z.2))
        (fun z => mfderiv IA IN (fun x => F (x, z.2)) z.1.1) z₀) z₀ :=
    ContMDiffAt.mfderiv (fun (z : (A × B) × P) (x : A) => F (x, z.2)) (fun z => z.1.1)
      ((hF.comp (contMDiff_snd.prodMk (contMDiff_snd.comp contMDiff_fst))).contMDiffAt)
      (contMDiff_fst.comp contMDiff_fst).contMDiffAt (by simp)
  have h2 : ContMDiffAt ((IA.prod IB).prod 𝓘(ℝ, P)) 𝓘(ℝ, EB →L[ℝ] EN) 0
      (inTangentCoordinates IB IN (fun z => z.1.2) (fun z => G (z.1.2, z.2))
        (fun z => mfderiv IB IN (fun y => G (y, z.2)) z.1.2) z₀) z₀ :=
    ContMDiffAt.mfderiv (fun (z : (A × B) × P) (y : B) => G (y, z.2)) (fun z => z.1.2)
      ((hG.comp (contMDiff_snd.prodMk (contMDiff_snd.comp contMDiff_fst))).contMDiffAt)
      (contMDiff_snd.comp contMDiff_fst).contMDiffAt (by simp)
  set J : (A × B) × P → (EA × EB →L[ℝ] EN) := fun z =>
    (inTangentCoordinates IA IN (fun z => z.1.1) (fun z => F (z.1.1, z.2))
        (fun z => mfderiv IA IN (fun x => F (x, z.2)) z.1.1) z₀ z).comp
      (ContinuousLinearMap.fst ℝ EA EB) +
    (inTangentCoordinates IB IN (fun z => z.1.2) (fun z => G (z.1.2, z.2))
        (fun z => mfderiv IB IN (fun y => G (y, z.2)) z.1.2) z₀ z).comp
      (ContinuousLinearMap.snd ℝ EA EB) with hJ
  have hJc : ContinuousAt J z₀ := by
    have e1 := h1.continuousAt
    have e2 := h2.continuousAt
    exact (e1.clm_comp continuousAt_const).add (e2.clm_comp continuousAt_const)
  have hJap : ∀ (x : A) (y : B) (w : P), x ∈ (extChartAt IA a).source →
      y ∈ (extChartAt IB b).source → F (x, w) ∈ (extChartAt IN (F (a, w₀))).source →
      G (y, w) ∈ (extChartAt IN (G (b, w₀))).source → ∀ u : EA × EB, J ((x, y), w) u =
        tangentCoordChange IN (F (x, w)) (F (a, w₀)) (F (x, w))
            (mfderiv IA IN (fun x' => F (x', w)) x (tangentCoordChange IA a x x u.1)) +
          tangentCoordChange IN (G (y, w)) (G (b, w₀)) (G (y, w))
            (mfderiv IB IN (fun y' => G (y', w)) y (tangentCoordChange IB b y y u.2)) := by
    intro x y w hx hy hFx hGy u
    rw [extChartAt_source] at hx hy hFx hGy
    simp only [hJ, add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd']
    erw [inTangentCoordinates_eq (fun z : (A × B) × P => z.1.1) (fun z => F (z.1.1, z.2))
        (fun z => mfderiv IA IN (fun x' => F (x', z.2)) z.1.1) hx hFx,
      inTangentCoordinates_eq (fun z : (A × B) × P => z.1.2) (fun z => G (z.1.2, z.2))
        (fun z => mfderiv IB IN (fun y' => G (y', z.2)) z.1.2) hy hGy]
    rfl
  have hbij : Bijective (sumDeriv IA IB IN (fun x => F (x, w₀)) (fun y => G (y, w₀)) a b) :=
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by rw [finrank_prod, hdim])).2 ht, ht⟩
  set L₀ : (EA × EB) ≃ₗ[ℝ] EN := LinearEquiv.ofBijective _ hbij with hL₀
  have hJ0 : ∀ u, J z₀ u = L₀ u := fun u => by
    rw [hL₀, LinearEquiv.ofBijective_apply, sumDeriv_apply, hz₀,
      hJap a b w₀ (mem_extChartAt_source _) (mem_extChartAt_source _) (mem_extChartAt_source _)
        (mem_extChartAt_source _), tangentCoordChange_self (mem_extChartAt_source _),
      tangentCoordChange_self (mem_extChartAt_source _)]
    exact congrArg₂ (· + ·) (tangentCoordChange_self (mem_extChartAt_source _))
      (tangentCoordChange_self (mem_extChartAt_source _))
  set D : (A × B) × P → (EA × EB →L[ℝ] EA × EB) := fun z =>
    (LinearMap.toContinuousLinearMap L₀.symm.toLinearMap).comp (J z) with hD
  have hDc : ContinuousAt (fun z => (D z).det) z₀ :=
    ContinuousLinearMap.continuous_det.continuousAt.comp (continuousAt_const.clm_comp hJc)
  have hD0 : (D z₀).det = 1 := by
    have : (D z₀ : EA × EB →ₗ[ℝ] EA × EB) = LinearMap.id := LinearMap.ext fun u => by
      show L₀.symm (J z₀ u) = u
      rw [hJ0, L₀.symm_apply_apply]
    rw [ContinuousLinearMap.det, this, LinearMap.det_id]
  have hpos : ∀ᶠ z in 𝓝 z₀, 0 < (D z).det :=
    hDc.eventually (isOpen_Ioi.mem_nhds (by simp [hD0]))
  have hcA : ContinuousAt (fun z : (A × B) × P => z.1.1) z₀ := by fun_prop
  have hcB : ContinuousAt (fun z : (A × B) × P => z.1.2) z₀ := by fun_prop
  have hcN : ContinuousAt (fun z : (A × B) × P => F (z.1.1, z.2)) z₀ :=
    hF.continuous.continuousAt.comp (hcA.prodMk continuousAt_snd)
  filter_upwards [hpos, hcA.eventually (oA.locally_const a), hcB.eventually (oB.locally_const b),
    hcN.eventually (oN.locally_const (F (a, w₀))),
    hcA.preimage_mem_nhds (extChartAt_source_mem_nhds (I := IA) a),
    hcB.preimage_mem_nhds (extChartAt_source_mem_nhds (I := IB) b),
    hcN.preimage_mem_nhds (extChartAt_source_mem_nhds (I := IN) (F (a, w₀)))]
    with z hz hoa hob hon hsa hsb hsn hzeq
  rcases z with ⟨⟨x, y⟩, w⟩
  obtain ⟨Ca, hCa, hoa⟩ := hoa
  obtain ⟨Cb, hCb, hob⟩ := hob
  obtain ⟨Cn, hCn, hon⟩ := hon
  simp only at hzeq hsa hsb hsn hCa hCb hCn ⊢
  rw [mem_preimage] at hsa hsb hsn
  -- the map in fixed coordinates is an isomorphism with the orientation behaviour at the start
  have hdet : IsUnit (D ((x, y), w) : EA × EB →ₗ[ℝ] EA × EB) :=
    (LinearMap.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hz.ne')
  set Dz : (EA × EB) ≃ₗ[ℝ] (EA × EB) :=
    LinearEquiv.ofBijective _ ((Module.End.isUnit_iff _).1 hdet) with hDz
  set Jz : (EA × EB) ≃ₗ[ℝ] EN := Dz.trans L₀ with hJz
  have hJzapply : ∀ u, Jz u = J ((x, y), w) u := fun u => by
    show L₀ (L₀.symm (J ((x, y), w) u)) = _
    rw [L₀.apply_symm_apply]
  set L : (EA × EB) →ₗ[ℝ] EN :=
    sumDeriv IA IB IN (fun x' => F (x', w)) (fun y' => G (y', w)) x y with hL
  let Ca' : EA ≃ₗ[ℝ] EA := Ca
  let Cb' : EB ≃ₗ[ℝ] EB := Cb
  let Cn' : EN ≃ₗ[ℝ] EN := Cn
  have hkey : ∀ u, Cn' (L u) = Jz ((Ca'.prodCongr Cb') u) := fun u => by
    rw [hJzapply, hL, sumDeriv_apply, map_add, hJap x y w hsa hsb hsn
      (by rw [← hab, ← hzeq]; exact hsn)]
    show _ = tangentCoordChange IN _ _ _ (mfderiv IA IN _ x (tangentCoordChange IA a x x
        (Ca' u.1))) + tangentCoordChange IN _ _ _ (mfderiv IB IN _ y (tangentCoordChange IB b y y
        (Cb' u.2)))
    rw [show Ca' u.1 = tangentCoordChange IA x a x u.1 from hCa _,
      show Cb' u.2 = tangentCoordChange IB y b y u.2 from hCb _]
    refine congrArg₂ (· + ·) ?_ ?_
    · refine (hCn _).trans ?_
      exact congrArg (tangentCoordChange IN (F (x, w)) (F (a, w₀)) (F (x, w)))
        (congrArg (mfderiv IA IN (fun x' => F (x', w)) x)
          (tangentCoordChange_left_inv hsa u.1).symm)
    · refine (hCn _).trans ?_
      rw [hzeq, hab]
      exact congrArg (tangentCoordChange IN (G (y, w)) (G (b, w₀)) (G (y, w)))
        (congrArg (mfderiv IB IN (fun y' => G (y', w)) y)
          (tangentCoordChange_left_inv hsb u.2).symm)
  have hLbij : Bijective L := by
    have hLeq : (L : EA × EB → EN) = Cn'.symm ∘ Jz ∘ Ca'.prodCongr Cb' := funext fun u => by
      simp only [comp_apply]
      rw [← hkey, Cn'.symm_apply_apply]
    rw [hLeq]
    exact Cn'.symm.bijective.comp (Jz.bijective.comp (Ca'.prodCongr Cb').bijective)
  refine ⟨hLbij.surjective, ?_⟩
  set oa := (show _root_.Orientation ℝ EA (Fin (finrank ℝ EA)) from oA.toFun a)
  set ob := (show _root_.Orientation ℝ EB (Fin (finrank ℝ EB)) from oB.toFun b)
  set ox := (show _root_.Orientation ℝ EA (Fin (finrank ℝ EA)) from oA.toFun x)
  set oy := (show _root_.Orientation ℝ EB (Fin (finrank ℝ EB)) from oB.toFun y)
  set op := (show _root_.Orientation ℝ EN (Fin (finrank ℝ EN)) from oN.toFun (F (a, w₀)))
  set oq := (show _root_.Orientation ℝ EN (Fin (finrank ℝ EN)) from oN.toFun (F (x, w)))
  have ha' : _root_.Orientation.congr Ca' ox = oa :=
    (_root_.Orientation.congr_self _ _).trans hoa
  have hb' : _root_.Orientation.congr Cb' oy = ob :=
    (_root_.Orientation.congr_self _ _).trans hob
  have hn' : _root_.Orientation.congr Cn' oq = op :=
    (_root_.Orientation.congr_self _ _).trans hon
  have hfix : _root_.Orientation.congr Dz (_root_.Orientation.prod oa ob) =
      _root_.Orientation.prod oa ob := by
    rw [_root_.Orientation.congr_self]
    exact (_root_.Orientation.map_eq_iff_det_pos _ _ (Fintype.card_fin _)).2 hz
  have hcongr : _root_.Orientation.congr Cn'
      (_root_.Orientation.congr (LinearEquiv.ofBijective L hLbij)
        (_root_.Orientation.prod ox oy)) =
      _root_.Orientation.congr L₀ (_root_.Orientation.prod oa ob) := by
    rw [← _root_.Orientation.congr_trans_apply,
      show (LinearEquiv.ofBijective L hLbij).trans Cn' = (Ca'.prodCongr Cb').trans Jz from
        LinearEquiv.ext fun u => hkey u,
      _root_.Orientation.congr_trans_apply, _root_.Orientation.congr_prodCongr_prod, ha', hb',
      hJz, _root_.Orientation.congr_trans_apply, hfix]
  have hiff : _root_.Orientation.congr (LinearEquiv.ofBijective L hLbij)
      (_root_.Orientation.prod ox oy) = oq ↔
      _root_.Orientation.congr L₀ (_root_.Orientation.prod oa ob) = op := by
    rw [← hcongr, ← hn']
    exact (_root_.Orientation.congr Cn').injective.eq_iff.symm
  unfold intersectionSign
  rw [dif_pos ⟨hzeq, hLbij⟩, dif_pos ⟨hab, hbij⟩]
  exact ite_congr (propext hiff) (fun _ => rfl) fun _ => rfl

variable [IA.Boundaryless] [IB.Boundaryless]

omit [IsManifold IA 1 A] [IsManifold IB 1 B] [IsManifold IN 1 N] [FiniteDimensional ℝ EN]
  [IB.Boundaryless] [FiniteDimensional ℝ EA] [FiniteDimensional ℝ EB] in
/-- A family in charts is strictly differentiable, its derivative on the first factor being that
of the member. -/
theorem exists_hasStrictFDerivAt_family (hF : ContMDiff (IA.prod 𝓘(ℝ, P)) IN 1 F) (a : A)
    (w₀ : P) :
    ∃ D : EA × P →L[ℝ] EN,
      HasStrictFDerivAt
        (fun u : EA × P => extChartAt IN (F (a, w₀)) (F ((extChartAt IA a).symm u.1, u.2))) D
        (extChartAt IA a a, w₀) ∧
      ∀ v, D (v, 0) = (show EN from mfderiv IA IN (fun x => F (x, w₀)) a v) := by
  refine ⟨show EA × P →L[ℝ] EN from mfderiv (IA.prod 𝓘(ℝ, P)) IN F (a, w₀), ?_, fun v => ?_⟩
  · have h := hasStrictFDerivAt_writtenInExtChartAt (IA := IA.prod 𝓘(ℝ, P)) hF (a, w₀)
    simp only [extChartAt_prod, extChartAt_model_space_eq_id, writtenInExtChartAt] at h
    exact h
  · have hk : MDifferentiableAt IA (IA.prod 𝓘(ℝ, P)) (fun x : A => (x, w₀)) a :=
      (contMDiff_id.prodMk (contMDiff_const (c := w₀))).contMDiffAt.mdifferentiableAt
        (one_ne_zero : (1 : WithTop ℕ∞) ≠ 0)
    have hc := mfderiv_comp a ((hF (a, w₀)).mdifferentiableAt one_ne_zero) hk
    change _ = (show EN from mfderiv IA IN (F ∘ fun x => (x, w₀)) a v)
    rw [hc, mfderiv_prod_left]
    rfl

variable [FiniteDimensional ℝ P]

omit [IsManifold IA 1 A] [IsManifold IB 1 B] [IsManifold IN 1 N] in
/-- **Near a transverse meeting there is exactly one meeting for each parameter.** -/
theorem exists_meeting (hF : ContMDiff (IA.prod 𝓘(ℝ, P)) IN 1 F)
    (hG : ContMDiff (IB.prod 𝓘(ℝ, P)) IN 1 G)
    (hdim : finrank ℝ EA + finrank ℝ EB = finrank ℝ EN) {a : A} {b : B} {w₀ : P}
    (hab : F (a, w₀) = G (b, w₀))
    (ht : Surjective (sumDeriv IA IB IN (fun x => F (x, w₀)) (fun y => G (y, w₀)) a b)) :
    (∃ V ∈ 𝓝 (a, b), ∀ᶠ w in 𝓝 w₀, ∀ p ∈ V, ∀ q ∈ V,
      F (p.1, w) = G (p.2, w) → F (q.1, w) = G (q.2, w) → p = q) ∧
    ∀ V ∈ 𝓝 (a, b), ∀ᶠ w in 𝓝 w₀, ∃ p ∈ V, F (p.1, w) = G (p.2, w) := by
  obtain ⟨DF, hDF, hDF0⟩ := exists_hasStrictFDerivAt_family hF a w₀
  obtain ⟨DG, hDG, hDG0⟩ := exists_hasStrictFDerivAt_family hG b w₀
  set ψA := extChartAt IA a
  set ψB := extChartAt IB b
  set φ := extChartAt IN (F (a, w₀))
  set z₀ : (EA × EB) × P := ((ψA a, ψB b), w₀) with hz₀
  set Φ : (EA × EB) × P → EN × P := fun u =>
    (φ (F (ψA.symm u.1.1, u.2)) - φ (G (ψB.symm u.1.2, u.2)), u.2) with hΦ
  set πA : (EA × EB) × P →L[ℝ] EA × P :=
    ((ContinuousLinearMap.fst ℝ EA EB).comp (ContinuousLinearMap.fst ℝ (EA × EB) P)).prod
      (ContinuousLinearMap.snd ℝ (EA × EB) P) with hπA
  set πB : (EA × EB) × P →L[ℝ] EB × P :=
    ((ContinuousLinearMap.snd ℝ EA EB).comp (ContinuousLinearMap.fst ℝ (EA × EB) P)).prod
      (ContinuousLinearMap.snd ℝ (EA × EB) P) with hπB
  set D : (EA × EB) × P →L[ℝ] EN × P :=
    (DF.comp πA - DG.comp πB).prod (ContinuousLinearMap.snd ℝ (EA × EB) P) with hD
  have hΦD : HasStrictFDerivAt Φ D z₀ := by
    rw [← hab] at hDG
    exact ((hDF.comp z₀ πA.hasStrictFDerivAt).sub (hDG.comp z₀ πB.hasStrictFDerivAt)).prodMk
      hasStrictFDerivAt_snd
  have hker : ∀ z : (EA × EB) × P, D z = 0 → z = 0 := by
    rintro ⟨⟨u, v⟩, w⟩ hz
    obtain ⟨h1, rfl⟩ : DF (u, w) - DG (v, w) = 0 ∧ w = 0 := by
      simpa [hD, hπA, hπB, Prod.ext_iff] using hz
    have h3 : sumDeriv IA IB IN (fun x => F (x, w₀)) (fun y => G (y, w₀)) a b (u, -v) = 0 := by
      rw [sumDeriv_apply, ← hDF0, ← hDG0, show ((-v, 0) : EB × P) = -(v, 0) by simp, map_neg,
        ← sub_eq_add_neg, h1]
    have hinj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by rw [finrank_prod, hdim])).2 ht
    obtain ⟨rfl, hv⟩ := Prod.mk.inj (hinj (h3.trans (map_zero _).symm))
    rw [neg_eq_zero.1 hv]
    rfl
  have hinjD : Injective D.toLinearMap := LinearMap.ker_eq_bot.1 (LinearMap.ker_eq_bot'.2 hker)
  have hfin : finrank ℝ ((EA × EB) × P) = finrank ℝ (EN × P) := by
    simp [finrank_prod, hdim]
  let D' : ((EA × EB) × P) ≃L[ℝ] EN × P :=
    (LinearEquiv.ofBijective D.toLinearMap ⟨hinjD,
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).1
        hinjD⟩).toContinuousLinearEquiv
  have hΦD' : HasStrictFDerivAt Φ (D' : (EA × EB) × P →L[ℝ] EN × P) z₀ := by
    rwa [show (D' : (EA × EB) × P →L[ℝ] EN × P) = D from ContinuousLinearMap.ext fun _ => rfl]
  have : CompleteSpace ((EA × EB) × P) := FiniteDimensional.complete ℝ _
  set e := hΦD'.toOpenPartialHomeomorph Φ with he
  have hmem : z₀ ∈ e.source := hΦD'.mem_toOpenPartialHomeomorph_source
  have hψA : ψA.symm (ψA a) = a := ψA.left_inv (mem_extChartAt_source a)
  have hψB : ψB.symm (ψB b) = b := ψB.left_inv (mem_extChartAt_source b)
  have hΦ0 : Φ z₀ = (0, w₀) := by simp [hΦ, hz₀, hψA, hψB, hab]
  constructor
  · have hc : ContinuousAt (fun z : (A × B) × P => ((ψA z.1.1, ψB z.1.2), z.2))
        ((a, b), w₀) :=
      ((ContinuousAt.comp (g := ψA) (f := fun z : (A × B) × P => z.1.1) (x := ((a, b), w₀))
          (continuousAt_extChartAt a) (by fun_prop)).prodMk
        (ContinuousAt.comp (g := ψB) (f := fun z : (A × B) × P => z.1.2) (x := ((a, b), w₀))
          (continuousAt_extChartAt b) (by fun_prop))).prodMk continuousAt_snd
    obtain ⟨V, hV, W, hW, hVW⟩ := mem_nhds_prod_iff.1
      (hc.preimage_mem_nhds (e.open_source.mem_nhds hmem))
    refine ⟨V ∩ ψA.source ×ˢ ψB.source, inter_mem hV (prod_mem_nhds
      (extChartAt_source_mem_nhds a) (extChartAt_source_mem_nhds b)),
      mem_of_superset hW fun w hw p hp q hq hp' hq' => ?_⟩
    have heq := e.injOn (hVW (⟨hp.1, hw⟩ : (p, w) ∈ V ×ˢ W))
      (hVW (⟨hq.1, hw⟩ : (q, w) ∈ V ×ˢ W)) (by
        show Φ _ = Φ _
        simp only [hΦ, ψA.left_inv hp.2.1, ψB.left_inv hp.2.2, ψA.left_inv hq.2.1,
          ψB.left_inv hq.2.2, hp', hq', sub_self])
    simp only [Prod.mk.injEq, and_true] at heq
    exact Prod.ext (ψA.injOn hp.2.1 hq.2.1 heq.1) (ψB.injOn hp.2.2 hq.2.2 heq.2)
  · intro V hV
    have hc : ContinuousAt (fun u : (EA × EB) × P => (ψA.symm u.1.1, ψB.symm u.1.2)) z₀ :=
      (ContinuousAt.comp (g := ψA.symm) (f := fun u : (EA × EB) × P => u.1.1) (x := z₀)
        (continuousAt_extChartAt_symm a) (by fun_prop)).prodMk
        (ContinuousAt.comp (g := ψB.symm) (f := fun u : (EA × EB) × P => u.1.2) (x := z₀)
          (continuousAt_extChartAt_symm b) (by fun_prop))
    have hcF : ContinuousAt (fun u : (EA × EB) × P => F (ψA.symm u.1.1, u.2)) z₀ :=
      hF.continuous.continuousAt.comp (hc.fst.prodMk continuousAt_snd)
    have hcG : ContinuousAt (fun u : (EA × EB) × P => G (ψB.symm u.1.2, u.2)) z₀ :=
      hG.continuous.continuousAt.comp (hc.snd.prodMk continuousAt_snd)
    have hgood : ∀ᶠ u in 𝓝 z₀, (ψA.symm u.1.1, ψB.symm u.1.2) ∈ V ∧
        F (ψA.symm u.1.1, u.2) ∈ φ.source ∧ G (ψB.symm u.1.2, u.2) ∈ φ.source := by
      refine (hc.eventually_mem ?_).and ((hcF.eventually_mem ?_).and (hcG.eventually_mem ?_))
      · simpa [hz₀, hψA, hψB] using hV
      · simpa only [hz₀, hψA] using extChartAt_source_mem_nhds (I := IN) (F (a, w₀))
      · simpa only [hz₀, hψB, ← hab] using extChartAt_source_mem_nhds (I := IN) (F (a, w₀))
    have himg := image_mem_map (m := Φ) hgood
    rw [hΦD'.map_nhds_eq_of_equiv, hΦ0] at himg
    have hline : Tendsto (fun w : P => ((0 : EN), w)) (𝓝 w₀) (𝓝 (0, w₀)) :=
      (Continuous.prodMk_right (0 : EN)).tendsto w₀
    filter_upwards [hline.eventually himg] with w hw
    obtain ⟨u, ⟨huV, huF, huG⟩, hu⟩ := hw
    obtain ⟨hu1, rfl⟩ := Prod.mk.inj hu
    exact ⟨_, huV, φ.injOn huF huG (sub_eq_zero.1 hu1)⟩

/-- **Transverse meetings persist**: where the meetings of the families in the open set `O` stay
in the compact set `K`, for every parameter near `w₀` they are transverse, finite in number and
have the same sum of signs. -/
theorem eventually_forall_meeting [T2Space A] [T2Space B] [T2Space N]
    (oA : Manifold.Orientation IA A)
    (oB : Manifold.Orientation IB B) (oN : Manifold.Orientation IN N)
    (hF : ContMDiff (IA.prod 𝓘(ℝ, P)) IN 1 F) (hG : ContMDiff (IB.prod 𝓘(ℝ, P)) IN 1 G)
    (hdim : finrank ℝ EA + finrank ℝ EB = finrank ℝ EN) {w₀ : P} {O K : Set (A × B)}
    (hO : IsOpen O) (hK : IsCompact K) (hKO : K ⊆ O)
    (hmeet : ∀ᶠ w in 𝓝 w₀, ∀ p ∈ O, F (p.1, w) = G (p.2, w) → p ∈ K)
    (ht : ∀ p ∈ O, F (p.1, w₀) = G (p.2, w₀) →
      Surjective (sumDeriv IA IB IN (fun x => F (x, w₀)) (fun y => G (y, w₀)) p.1 p.2)) :
    ∀ᶠ w in 𝓝 w₀, {p ∈ O | F (p.1, w) = G (p.2, w)}.Finite ∧
      (∀ p ∈ O, F (p.1, w) = G (p.2, w) →
        Surjective (sumDeriv IA IB IN (fun x => F (x, w)) (fun y => G (y, w)) p.1 p.2)) ∧
      ∑ᶠ p ∈ O, intersectionSign oA oB oN (fun x => F (x, w)) (fun y => G (y, w)) p.1 p.2 =
        ∑ᶠ p ∈ O, intersectionSign oA oB oN (fun x => F (x, w₀)) (fun y => G (y, w₀)) p.1 p.2 := by
  classical
  set σ : P → A × B → ℤ := fun w p =>
    intersectionSign oA oB oN (fun x => F (x, w)) (fun y => G (y, w)) p.1 p.2 with hσ
  set S : P → Set (A × B) := fun w => {p ∈ O | F (p.1, w) = G (p.2, w)} with hS
  -- the meetings at `w₀` are finitely many
  have hS0K : S w₀ ⊆ K := fun p hp => hmeet.self_of_nhds p hp.1 hp.2
  have hcF : ∀ w, Continuous fun p : A × B => F (p.1, w) := fun w => by
    have := hF.continuous; fun_prop
  have hcG : ∀ w, Continuous fun p : A × B => G (p.2, w) := fun w => by
    have := hG.continuous; fun_prop
  have hS0c : IsCompact (S w₀) := by
    have : S w₀ = K ∩ {p | F (p.1, w₀) = G (p.2, w₀)} :=
      Subset.antisymm (fun p hp => ⟨hS0K hp, hp.2⟩) fun p hp => ⟨hKO hp.1, hp.2⟩
    rw [this]
    exact hK.inter_right (isClosed_eq (hcF w₀) (hcG w₀))
  have hS0fin : (S w₀).Finite := by
    choose! U hU hUeq using fun p (hp : p ∈ S w₀) =>
      (exists_meeting hF hG hdim hp.2 (ht p hp.1 hp.2)).1
    obtain ⟨t, htS, htc⟩ := hS0c.elim_nhds_subcover U fun p hp => hU p hp
    refine t.finite_toSet.subset fun q hq => ?_
    obtain ⟨p, hp, hqp⟩ := mem_iUnion₂.1 (htc hq)
    rw [(hUeq p (htS p hp)).self_of_nhds q hqp p (mem_of_mem_nhds (hU p (htS p hp))) hq.2
      (htS p hp).2]
    exact hp
  -- neighbourhoods with one meeting of constant sign
  obtain ⟨U, hU, hUd⟩ := hS0fin.t2_separation
  have hloc : ∀ p ∈ S w₀, ∃ V, IsOpen V ∧ p ∈ V ∧ V ⊆ U p ∧ V ⊆ O ∧ ∀ᶠ w in 𝓝 w₀,
      ∃ q ∈ V, F (q.1, w) = G (q.2, w) ∧
        Surjective (sumDeriv IA IB IN (fun x => F (x, w)) (fun y => G (y, w)) q.1 q.2) ∧
        σ w q = σ w₀ p ∧ ∀ r ∈ V, F (r.1, w) = G (r.2, w) → r = q := by
    rintro ⟨a, b⟩ hp
    obtain ⟨⟨V₁, hV₁, huniq⟩, hex⟩ := exists_meeting hF hG hdim hp.2 (ht _ hp.1 hp.2)
    obtain ⟨V₂, hV₂, W, hW, hsign⟩ := mem_nhds_prod_iff.1
      (eventually_intersectionSign_eq oA oB oN hF hG hdim hp.2 (ht _ hp.1 hp.2))
    have hV : (V₁ ∩ V₂ ∩ U (a, b) ∩ O : Set (A × B)) ∈ 𝓝 (a, b) :=
      inter_mem (inter_mem (inter_mem hV₁ hV₂) ((hU _).2.mem_nhds (hU _).1))
        (hO.mem_nhds hp.1)
    obtain ⟨V, hVsub, hVo, hpV⟩ := mem_nhds_iff.1 hV
    refine ⟨V, hVo, hpV, fun r hr => (hVsub hr).1.2, fun r hr => (hVsub hr).2, ?_⟩
    filter_upwards [huniq, hex V (hVo.mem_nhds hpV), hW] with w hu ⟨q, hqV, hq⟩ hwW
    obtain ⟨hs1, hs2⟩ := hsign (⟨(hVsub hqV).1.1.2, hwW⟩ : (q, w) ∈ V₂ ×ˢ W) hq
    exact ⟨q, hqV, hq, hs1, hs2, fun r hr hr' => hu r (hVsub hr).1.1.1 q (hVsub hqV).1.1.1 hr' hq⟩
  choose! V hVo hpV hVU hVO hev using hloc
  -- no other meetings nearby
  have hrest : ∀ᶠ w in 𝓝 w₀, ∀ p ∈ K \ ⋃ p ∈ S w₀, V p, F (p.1, w) ≠ G (p.2, w) := by
    refine IsCompact.eventually_forall_of_forall_eventually
      (hK.diff (isOpen_biUnion hVo)) fun p hp => ?_
    have hne : F (p.1, w₀) ≠ G (p.2, w₀) := fun h =>
      hp.2 (mem_biUnion (x := p) ⟨hKO hp.1, h⟩ (hpV p ⟨hKO hp.1, h⟩))
    have := hF.continuous
    have := hG.continuous
    exact (isOpen_ne_fun (by fun_prop : Continuous fun z : P × (A × B) => F (z.2.1, z.1))
      (by fun_prop : Continuous fun z : P × (A × B) => G (z.2.2, z.1))).mem_nhds hne
  filter_upwards [(Filter.eventually_all_finite hS0fin).2 hev, hrest, hmeet] with w hw hr hm
  choose! q hqV hq hqt hqσ hquniq using hw
  have hSw : S w = q '' S w₀ := by
    refine Subset.antisymm (fun r hr' => ?_) ?_
    · have hmem : r ∈ ⋃ p ∈ S w₀, V p := by
        by_contra hcon
        exact hr r ⟨hm r hr'.1 hr'.2, hcon⟩ hr'.2
      obtain ⟨p, hp, hrp⟩ := mem_iUnion₂.1 hmem
      exact ⟨p, hp, (hquniq p hp r hrp hr'.2).symm⟩
    · rintro - ⟨p, hp, rfl⟩
      exact ⟨hVO p hp (hqV p hp), hq p hp⟩
  have hinj : InjOn q (S w₀) := fun p hp p' hp' he => by
    by_contra hne
    exact (hUd hp hp' hne).le_bot ⟨hVU p hp (hqV p hp), hVU p' hp' (he ▸ hqV p' hp')⟩
  refine ⟨show (S w).Finite from hSw ▸ hS0fin.image q, fun r hrO hr' => ?_, ?_⟩
  · have hmem : r ∈ S w := ⟨hrO, hr'⟩
    rw [hSw] at hmem
    obtain ⟨p, hp, rfl⟩ := hmem
    exact hqt p hp
  · have hsum : ∀ v, ∑ᶠ p ∈ O, σ v p = ∑ᶠ p ∈ S v, σ v p := fun v => by
      refine finsum_mem_inter_support_eq' _ _ _ fun p hp => ⟨fun h => ⟨h, ?_⟩, fun h => h.1⟩
      exact (intersectionSign_ne_zero_iff.1 hp).1
    show ∑ᶠ p ∈ O, σ w p = ∑ᶠ p ∈ O, σ w₀ p
    rw [hsum, hsum, hSw, finsum_mem_image hinj]
    exact finsum_mem_congr rfl hqσ

end DiscEmbedding
