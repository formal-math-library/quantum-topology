/-
Dehn fillings along topological tubes about the components of a link.
-/
import Canon.Bridge.Proofs.Knot.OpenTube
import Canon.FiniteTypeFoundations.LMOFunctor.Proofs.Capping.TorusSlope
import Canon.Lemmas.Knot.TubeScale
import Canon.Lemmas.Manifold3.DehnSurgeryUnique
import Canon.Lemmas.Topology.NestedSolidTori
import Canon.Other.Proofs.Lemmas.Knot.CompanionTorus.NestedTubes
import Canon.Other.Proofs.Lemmas.Manifold.Smoothing.Straightening

/-!
# Topological tubes and smooth tubes with the same framing

Let `g` be a topological tube of a knot in the 3-sphere and `F` another whose direction `1`
points, near the core, to the same side as that of `g`.  The exterior of a thinning of `F` is
that of `g`, by a homeomorphism which is the identity away from `g` and carries the parallel of
`g` to a curve isotopic to the parallel of the thinning.  So a Dehn surgery along the parallels
of a smooth tube is a filling of the exterior of such topological tubes along their parallels.

## Main results

* `FiniteTypeFoundations.eventually_exists_homeomorph_parallel`.
* `FiniteTypeFoundations.exists_dehnFillingGluing_of_tubes`.
-/

open Set Metric Topology Function Filter
open scoped Manifold unitInterval

noncomputable section

namespace FiniteTypeFoundations

open Canon
open Manifold.CollaredDisc (direction coe_direction contMDiffOn_direction)

/-- The direction of a non-zero complex number with positive real part is the exponential of
its argument. -/
private theorem direction_eq_exp_arg {w : ℂ} (hw : 0 < w.re) :
    direction w = Circle.exp (Complex.arg w) := by
  have h0 : w ≠ 0 := fun e => by simp [e] at hw
  refine Circle.ext ?_
  rw [coe_direction h0, Circle.coe_exp, Complex.real_smul, Complex.ofReal_inv]
  rw [inv_mul_eq_iff_eq_mul₀ (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 h0))]
  exact (Complex.norm_mul_exp_arg_mul_I w).symm

/-- A point of the punctured tube in the coordinates of the torus. -/
private def torusPart (p : Circle × ℂ) : Torus :=
  (p.1, direction p.2)

/-- **Tubes with the same direction have the same parallels.** -/
theorem eventually_exists_homeomorph_parallel {g F : Circle × ℂ → SphereThree}
    (hg : IsOpenEmbedding g) (hF : IsOpenEmbedding F) (hcore : ∀ z, g (z, 0) = F (z, 0))
    {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (hdir : ∀ δ ∈ Ioc 0 δ₀, ∀ z, ∃ p, F p = g (z, (δ : ℂ)) ∧ 0 < p.2.re) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ f : Circle × ℂ → SphereThree, (∀ p, f p = F (p.1, (r : ℂ) * p.2)) →
      f '' (univ ×ˢ closedBall 0 1) ⊆ g '' (univ ×ˢ ball 0 1) ∧
      ∃ Ψ : ↥(g '' (univ ×ˢ ball 0 1))ᶜ ≃ₜ ↥(f '' (univ ×ˢ ball 0 1))ᶜ,
        (∀ x : ↥(g '' (univ ×ˢ ball 0 1))ᶜ,
          (x : SphereThree) ∉ g '' (univ ×ˢ closedBall 0 2) → (Ψ x : SphereThree) = x) ∧
        (∀ x, (Ψ x : SphereThree) ∈ f '' (univ ×ˢ sphere 0 1) ↔
          (x : SphereThree) ∈ g '' (univ ×ˢ sphere 0 1)) ∧
        ∃ (s : Circle ≃ₜ Circle) (H : I × Torus → Torus), Continuous H ∧
          (∀ t, Bijective fun x => H (t, x)) ∧ (∀ x, H (0, x) = x) ∧
          ∀ (u : Circle) hu, (Ψ ⟨g (u, ((1 : Circle) : ℂ)), hu⟩ : SphereThree) =
            f ((H (1, (s u, 1))).1, ((H (1, (s u, 1))).2 : ℂ)) := by
  obtain ⟨ε, ⟨hε, hε1⟩, hεF⟩ := exists_image_closedBall_subset hg.continuous hF.isOpen_range
    fun z => ⟨(z, 0), (hcore z).symm⟩
  obtain ⟨r₀, ⟨hr₀, -⟩, hr₀g⟩ := exists_image_closedBall_subset hF.continuous
    (hg.isOpenMap _ (isOpen_univ.prod (isOpen_ball (x := (0 : ℂ)) (ε := ε))))
    fun z => ⟨(z, 0), ⟨mem_univ _, mem_ball_self hε⟩, hcore z⟩
  filter_upwards [Ioc_mem_nhdsGT hr₀] with r hr f hf
  have hfa : f = fun p => F (p.1, (r : ℂ) * p.2) := funext hf
  have hfe : IsOpenEmbedding f := by
    rw [hfa]
    exact hF.comp (IsOpenEmbedding.id.prodMap
      (Homeomorph.mulLeft₀ (r : ℂ) (Complex.ofReal_ne_zero.2 hr.1.ne')).isOpenEmbedding)
  have hfε : f '' (univ ×ˢ closedBall 0 1) ⊆ g '' (univ ×ˢ ball 0 ε) := by
    rintro _ ⟨⟨z, w⟩, ⟨-, hw⟩, rfl⟩
    refine hr₀g ⟨(z, (r : ℂ) * w), ⟨mem_univ _, ?_⟩, (hf (z, w)).symm⟩
    rw [mem_closedBall_zero_iff] at hw ⊢
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1.le]
    exact (mul_le_of_le_one_right hr.1.le hw).trans hr.2
  have hsub : f '' (univ ×ˢ closedBall 0 1) ⊆ g '' (univ ×ˢ ball 0 1) :=
    hfε.trans (image_mono (prod_mono_right (ball_subset_ball hε1.le)))
  refine ⟨hsub, ?_⟩
  have hfc : ∀ z, f (z, 0) = g (z, 0) := fun z => by rw [hf, mul_zero, hcore]
  obtain ⟨h, hh, h0, h1, hr'⟩ := exists_product_of_nested_tubes Smoothing.handleStraightens hg hfe
    (congrArg range (funext hfc)) hsub
  obtain ⟨Ψ, hΨ, hΨu⟩ := exists_homeomorph_compl_solidTorus hg hh h0 hr' hsub
  -- the boundary torus goes onto the boundary torus
  have hfs : ∀ v : Torus, (v.1, (v.2 : ℂ)) ∈ univ ×ˢ sphere (0 : ℂ) 1 :=
    fun v => ⟨mem_univ _, mem_sphere_zero_iff_norm.2 v.2.norm_coe⟩
  choose q hq using fun u : Torus => h1 u
  have hqc : Continuous q := hfe.isEmbedding.continuous_iff.2
    ((hh.continuous.comp (continuous_id.prodMk continuous_const)).congr fun u => (hq u).2.symm)
  have hq1 : ∀ u, ‖(q u).2‖ = 1 := fun u => mem_sphere_zero_iff_norm.1 (hq u).1.2
  let Q : Torus → Torus := fun u => torusPart (q u)
  have hQ : ∀ u, ((Q u).1, ((Q u).2 : ℂ)) = q u := fun u => Prod.ext rfl (by
    show (direction (q u).2 : ℂ) = _
    rw [coe_direction (norm_ne_zero_iff.1 (by rw [hq1]; exact one_ne_zero)), hq1]
    simp)
  have hfQ : ∀ u, f ((Q u).1, ((Q u).2 : ℂ)) = h (u, 1) := fun u => by rw [hQ]; exact (hq u).2
  have hQc : Continuous Q := by
    refine (continuous_fst.comp hqc).prodMk (contMDiffOn_direction.continuousOn.comp_continuous
      (continuous_snd.comp hqc) fun u => ?_)
    exact norm_ne_zero_iff.1 (by rw [hq1]; exact one_ne_zero)
  have hQi : Injective Q := fun u v e => by
    have e1 : h (u, 1) = h (v, 1) := by rw [← hfQ u, ← hfQ v, e]
    exact congrArg Prod.fst (hh.injective e1)
  have hQs := surjective_of_injective_torus hQc hQi
  have hmemg : ∀ u : Torus, g (u.1, (u.2 : ℂ)) ∈ (g '' (univ ×ˢ ball 0 1))ᶜ := fun u => by
    rintro ⟨p, ⟨-, hp⟩, e⟩
    rw [hg.injective e] at hp
    simp [Circle.norm_coe] at hp
  have hΨg : ∀ u hu, (Ψ ⟨g (u.1, (u.2 : ℂ)), hu⟩ : SphereThree) =
      f ((Q u).1, ((Q u).2 : ℂ)) := fun u _ => (hΨu u _).trans (hfQ u).symm
  refine ⟨Ψ, fun x hx => hΨ _ hx, fun x => ⟨?_, ?_⟩, ?_⟩
  · rintro ⟨⟨z, w⟩, ⟨-, hw⟩, e⟩
    obtain ⟨u, hu⟩ := hQs (torusPart (z, w))
    have hw1 : ‖w‖ = 1 := mem_sphere_zero_iff_norm.1 hw
    have hzw : ((torusPart (z, w)).1, ((torusPart (z, w)).2 : ℂ)) = (z, w) := Prod.ext rfl (by
      show (direction w : ℂ) = w
      rw [coe_direction (norm_ne_zero_iff.1 (by rw [hw1]; exact one_ne_zero)), hw1]
      simp)
    have hx : x = ⟨g (u.1, (u.2 : ℂ)), hmemg u⟩ := Ψ.injective (Subtype.ext (by
      rw [hΨg, hu, hzw, e]))
    rw [hx]
    exact ⟨_, hfs u, rfl⟩
  · rintro ⟨⟨z, w⟩, ⟨-, hw⟩, e⟩
    let u : Torus := (z, ⟨w, mem_sphere_zero_iff_norm.2 (mem_sphere_zero_iff_norm.1 hw)⟩)
    rw [show x = ⟨g (u.1, (u.2 : ℂ)), hmemg u⟩ from Subtype.ext e.symm, hΨg]
    exact ⟨_, hfs _, rfl⟩
  -- the parallel
  let c : C(Circle, Torus) := ⟨fun z => Q (z, 1), hQc.comp (by fun_prop)⟩
  have hci : Injective c := fun a b e => congrArg Prod.fst (hQi e)
  let Eg := hg.isEmbedding.toHomeomorph
  let EF := hF.isEmbedding.toHomeomorph
  have hmem : ∀ x : Circle × I, h (((x.1, 1) : Torus), x.2) ∈ g '' (univ ×ˢ closedBall 0 1) ∧
      h (((x.1, 1) : Torus), x.2) ∉ f '' (univ ×ˢ ball 0 1) := fun x =>
    hr'.subset (mem_range_self _)
  let p : Circle × I → Circle × ℂ := fun x =>
    Eg.symm ⟨h (((x.1, 1) : Torus), x.2), image_subset_range _ _ (hmem x).1⟩
  have hp : ∀ x, g (p x) = h (((x.1, 1) : Torus), x.2) := fun x =>
    congrArg Subtype.val (Eg.apply_symm_apply _)
  have hpc : Continuous p :=
    Eg.symm.continuous.comp ((hh.continuous.comp (by fun_prop)).subtype_mk _)
  have hp1 : ∀ x, ‖(p x).2‖ ≤ 1 := fun x => by
    obtain ⟨p', ⟨-, hp'⟩, e⟩ := (hmem x).1
    rw [hg.injective (e.trans (hp x).symm)] at hp'
    exact mem_closedBall_zero_iff.1 hp'
  have hp0 : ∀ x, (p x).2 ≠ 0 := fun x e => (hmem x).2 ⟨((p x).1, 0),
    ⟨mem_univ _, mem_ball_self one_pos⟩, by rw [hfc, ← hp x, ← e]⟩
  set δ := min ε δ₀ with hδdef
  have hδ : 0 < δ := lt_min hε hδ₀
  -- a retraction of the punctured tube onto the torus
  let P : Set (Circle × ℂ) := univ ×ˢ (closedBall 0 ε \ {0})
  have hPF : ∀ y ∈ P, g y ∈ range F := fun y hy => hεF ⟨y, ⟨mem_univ _, hy.2.1⟩, rfl⟩
  let G : P → Circle × ℂ := fun y => EF.symm ⟨g y, hPF y y.2⟩
  have hG : ∀ y, F (G y) = g y := fun y => congrArg Subtype.val (EF.apply_symm_apply _)
  have hGc : Continuous G :=
    EF.symm.continuous.comp ((hg.continuous.comp continuous_subtype_val).subtype_mk _)
  have hG0 : ∀ y : P, (G y).2 ≠ 0 := fun y e => y.2.2.2 (by
    have e1 : g y = g ((G y).1, 0) := by rw [hcore, ← hG y, ← e]
    exact mem_singleton_iff.2 (congrArg Prod.snd (hg.injective e1)))
  let R : C(P, Torus) := ⟨fun y => torusPart (G y), (continuous_fst.comp hGc).prodMk
    (contMDiffOn_direction.continuousOn.comp_continuous (continuous_snd.comp hGc) hG0)⟩
  have hPmem : ∀ (z : Circle) (w : ℂ), w ≠ 0 → ‖w‖ ≤ ε → (z, w) ∈ P := fun z w h₁ h₂ =>
    ⟨mem_univ _, mem_closedBall_zero_iff.2 h₂, fun e => h₁ e⟩
  have hδP : ∀ x, ((p x).1, (δ : ℂ) * (p x).2) ∈ P := fun x =>
    hPmem _ _ (mul_ne_zero (Complex.ofReal_ne_zero.2 hδ.ne') (hp0 x)) (by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hδ.le]
      exact (mul_le_of_le_one_right hδ.le (hp1 x)).trans (min_le_left _ _))
  let A : C(Circle × I, Torus) := R.comp ⟨fun x => ⟨_, hδP x⟩, ((continuous_fst.comp hpc).prodMk
    (continuous_const.mul (continuous_snd.comp hpc))).subtype_mk _⟩
  have hend : ∀ z, g (p (z, 1)) = f ((c z).1, ((c z).2 : ℂ)) := fun z => (hp _).trans (hfQ _).symm
  have hsmall : ∀ z, ‖(p (z, 1)).2‖ ≤ ε := fun z => by
    obtain ⟨p', ⟨-, hp'⟩, e⟩ := hfε (mem_image_of_mem f
      (mk_mem_prod (mem_univ (c z).1) (mem_closedBall_zero_iff.2 (c z).2.norm_coe.le)))
    rw [hg.injective (e.trans (hend z).symm)] at hp'
    exact (mem_ball_zero_iff.1 hp').le
  let k : I × Circle → ℝ := fun x => (1 - (x.1 : ℝ)) * δ + x.1
  have hk : ∀ x, 0 < k x ∧ k x ≤ 1 := fun x => by
    have h0 := x.1.2.1
    have h1 := x.1.2.2
    have hd1 : δ ≤ 1 := (min_le_left _ _).trans hε1.le
    constructor
    · rcases h0.eq_or_lt with e | e
      · show 0 < (1 - (x.1 : ℝ)) * δ + x.1
        rw [← e]; linarith
      · show 0 < (1 - (x.1 : ℝ)) * δ + x.1
        nlinarith
    · show (1 - (x.1 : ℝ)) * δ + x.1 ≤ 1
      nlinarith
  have hkP : ∀ x : I × Circle, ((p (x.2, 1)).1, (k x : ℂ) * (p (x.2, 1)).2) ∈ P := fun x =>
    hPmem _ _ (mul_ne_zero (Complex.ofReal_ne_zero.2 (hk x).1.ne') (hp0 _)) (by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hk x).1.le]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hk x).2).trans (hsmall _))
  let B : C(I × Circle, Torus) := R.comp ⟨fun x => ⟨_, hkP x⟩, by
    have h2 : Continuous fun x : I × Circle => p (x.2, 1) := hpc.comp (by fun_prop)
    exact ((continuous_fst.comp h2).prodMk ((Complex.continuous_ofReal.comp (by fun_prop)).mul
      (continuous_snd.comp h2))).subtype_mk _⟩
  let l : C(Circle, Torus) := ⟨fun z => A (z, 0), A.continuous.comp (by fun_prop)⟩
  let m : C(Circle, Torus) := ⟨fun z => A (z, 1), A.continuous.comp (by fun_prop)⟩
  have hlm : l.Homotopic m := ⟨{ toFun := fun x => A (x.2, x.1)
                                 continuous_toFun := A.continuous.comp continuous_swap
                                 map_zero_left := fun _ => rfl
                                 map_one_left := fun _ => rfl }⟩
  have hmc : m.Homotopic c := ⟨{
    toFun := fun x => B x
    continuous_toFun := B.continuous
    map_zero_left := fun z => congrArg R (Subtype.ext (Prod.ext rfl (by simp [k])))
    map_one_left := fun z => by
      have e : (G ⟨_, hkP (1, z)⟩) = ((c z).1, (r : ℂ) * ((c z).2 : ℂ)) := hF.injective (by
        rw [hG, ← hf ((c z).1, ((c z).2 : ℂ))]
        show g ((p (z, 1)).1, _) = _
        simp only [k, Icc.coe_one, sub_self, zero_mul, zero_add, Complex.ofReal_one, one_mul]
        exact hend z)
      show torusPart (G ⟨_, hkP (1, z)⟩) = c z
      rw [e]
      refine Prod.ext rfl (Circle.ext ?_)
      have hc0 : ((c z).2 : ℂ) ≠ 0 := Circle.coe_ne_zero _
      rw [torusPart, coe_direction (mul_ne_zero (Complex.ofReal_ne_zero.2 hr.1.ne') hc0),
        norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1.le, Circle.norm_coe, mul_one,
        ← Complex.real_smul, inv_smul_smul₀ hr.1.ne'] }⟩
  -- its coordinates
  have hp00 : ∀ z, p (z, 0) = (z, 1) := fun z => hg.injective (by
    rw [hp, h0]; simp)
  have hl : ∀ z, ∃ y : P, (y : Circle × ℂ) = (z, (δ : ℂ)) ∧ l z = torusPart (G y) := fun z =>
    ⟨⟨_, hδP (z, 0)⟩, by simp [hp00], rfl⟩
  choose y hy hly using hl
  have hre : ∀ z, 0 < (G (y z)).2.re := fun z => by
    obtain ⟨p', hp', hpos⟩ := hdir δ ⟨hδ, min_le_right _ _⟩ z
    rwa [hF.injective (((hG (y z)).trans (congrArg g (hy z))).trans hp'.symm)]
  have hyc : Continuous fun z => G (y z) := hGc.comp
    (IsInducing.subtypeVal.continuous_iff.2 (by
      rw [show Subtype.val ∘ y = fun z => (z, (δ : ℂ)) from funext hy]; fun_prop))
  have hfst : (⟨fun z => (G (y z)).1, continuous_fst.comp hyc⟩ : C(Circle, Circle)).Homotopic
      (ContinuousMap.id Circle) := by
    have hsF : ∀ x : I × Circle, g (x.2, ((1 - (x.1 : ℝ)) * δ : ℝ)) ∈ range F := fun x =>
      hεF ⟨_, ⟨mem_univ _, mem_closedBall_zero_iff.2 (by
        rw [Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (by linarith [x.1.2.2]) hδ.le)]
        exact (mul_le_of_le_one_left hδ.le (by linarith [x.1.2.1])).trans (min_le_left _ _))⟩, rfl⟩
    refine ⟨{
      toFun := fun x => (EF.symm ⟨_, hsF x⟩).1
      continuous_toFun := continuous_fst.comp (EF.symm.continuous.comp
        ((hg.continuous.comp (by fun_prop)).subtype_mk _))
      map_zero_left := fun z => congrArg Prod.fst (hF.injective ?_)
      map_one_left := fun z => congrArg Prod.fst
        (a₂ := ((z, 0) : Circle × ℂ)) (hF.injective ?_) }⟩
    · rw [hG, hy]
      refine (congrArg Subtype.val (EF.apply_symm_apply _)).trans ?_
      simp
    · refine (congrArg Subtype.val (EF.apply_symm_apply _)).trans ?_
      simp [hcore]
  obtain ⟨α, n, hn⟩ := exists_eq_exp_mul_zpow ⟨fun z => (G (y z)).1, continuous_fst.comp hyc⟩
  have hn1 : n = 1 := Circle.eq_of_homotopic_zpow (f := ⟨fun z => z ^ n, by fun_prop⟩)
    (g := ⟨fun z => z ^ (1 : ℤ), by fun_prop⟩) (fun _ => rfl) (fun _ => rfl)
    ((homotopic_zpow_of_eq_exp_mul hn).symm.trans
      (hfst.trans (homotopic_zpow_of_eq_exp_mul (θ := 0) fun z => by simp)))
  let β : C(Circle, ℝ) := ⟨fun z => Complex.arg (G (y z)).2, continuous_iff_continuousAt.2
    fun z => ContinuousAt.comp (f := fun z => (G (y z)).2)
      (Complex.continuousAt_arg (Or.inl (hre z))) (continuous_snd.comp hyc).continuousAt⟩
  obtain ⟨s, H, hH, hb, hH0, hH1⟩ := exists_isotopy_longitude_of_homotopic hci
    ((hlm.trans hmc).symm) α β (fun z => by
      rw [hly z]
      simpa [hn1, torusPart] using hn z)
    (fun z => by rw [hly z]; exact direction_eq_exp_arg (hre z))
  refine ⟨s, H, hH, hb, hH0, fun u _ => ?_⟩
  rw [hH1 u]
  exact hΨg (u, 1) _

/-- The part of a solid torus over a set of discs, in circle coordinates. -/
theorem circleTube_image_prod {n : ℕ} {L : Knot.Link (𝓡 3) SphereThree n} (T : Knot.Tube L)
    (i : Fin n) (S : Set ℂ) : T.circleTube i '' (univ ×ˢ S) = T i '' (univ ×ˢ S) := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨⟨z, w⟩, ⟨-, hw⟩, rfl⟩
    exact ⟨(Complex.arg (z : ℂ), w), ⟨mem_univ _, hw⟩, rfl⟩
  · rintro _ ⟨⟨t, w⟩, ⟨-, hw⟩, rfl⟩
    exact ⟨(Circle.exp t, w), ⟨mem_univ _, hw⟩, T.circleTube_exp i t w⟩

/-- **Surgery along topological tubes.**  Disjoint topological tubes about the components of a
link whose direction `1` points to the side of that of a smooth tube leave a space which the
surgery along the parallels of a thinning of that tube fills along their parallels; away from
them this filling is that surgery. -/
theorem exists_dehnFillingGluing_of_tubes {n : ℕ} {L : Knot.Link (𝓡 3) SphereThree n}
    (T : Knot.Tube L) {g : Fin n → Circle × ℂ → SphereThree} (hg : ∀ i, IsOpenEmbedding (g i))
    (hd : Pairwise fun i j => Disjoint (range (g i)) (range (g j)))
    (hcore : ∀ i z, g i (z, 0) = T.circleTube i (z, 0))
    (hdir : ∀ i, ∃ δ₀ > (0 : ℝ), ∀ δ ∈ Ioc 0 δ₀, ∀ z,
      ∃ p, T.circleTube i p = g i (z, (δ : ℂ)) ∧ 0 < p.2.re) :
    ∃ (r : ℝ) (hr : r ≠ 0), 0 < r ∧
      (T.scale r hr).closedTube ⊆ (⋃ i, g i '' (univ ×ˢ closedBall 0 2)) ∧
      ∀ (W : Type) [TopologicalSpace W] (j : (T.scale r hr).exterior → W)
        (γ : Fin n → closedBall (0 : ℂ) 1 × Circle → W),
        Manifold3.IsDehnSurgeryVia (T.scale r hr) (fun _ => 0) (fun _ => 1) j γ →
        ∃ (k : ↥(⋃ i, g i '' (univ ×ˢ ball 0 1))ᶜ → W)
          (η : Fin n → closedBall (0 : ℂ) 1 × Circle → W)
          (c : Fin n → Circle → ↥(⋃ i, g i '' (univ ×ˢ ball 0 1))ᶜ),
          (∀ i u, (c i u : SphereThree) = g i (u, ((1 : Circle) : ℂ))) ∧
          Manifold3.IsDehnFillingGluing k η
            (fun i => Subtype.val ⁻¹' (g i '' (univ ×ˢ sphere 0 1))) c ∧
          ∀ x : ↥(⋃ i, g i '' (univ ×ˢ ball 0 1))ᶜ,
            (x : SphereThree) ∉ (⋃ i, g i '' (univ ×ˢ closedBall 0 2)) →
            ∀ hx, k x = j ⟨x, hx⟩ := by
  classical
  have hev : ∀ i, ∀ᶠ r : ℝ in 𝓝[>] 0, _ := fun i => by
    obtain ⟨δ, hδ, hp⟩ := hdir i
    exact eventually_exists_homeomorph_parallel (hg i) (T.isOpenEmbedding_circleTube i) (hcore i)
      hδ hp
  obtain ⟨r, hr, hr0⟩ := ((eventually_all.2 hev).and self_mem_nhdsWithin).exists
  refine ⟨r, ne_of_gt hr0, hr0, ?_⟩
  set T' := T.scale r (ne_of_gt hr0) with hT'
  choose hsub Ψ hΨ hΨt s H hH hHb hH0 hΨs using
    fun i => hr i (T'.circleTube i) fun p => rfl
  have hball : ∀ i, g i '' (univ ×ˢ ball 0 1) ⊆ range (g i) := fun i => image_subset_range _ _
  have hfg : ∀ i, T'.circleTube i '' (univ ×ˢ ball 0 1) ⊆ range (g i) := fun i =>
    ((image_mono (prod_mono_right ball_subset_closedBall)).trans (hsub i)).trans (hball i)
  have hopen : ∀ x, x ∈ T'.openTube ↔ ∃ i, x ∈ T'.circleTube i '' (univ ×ˢ ball 0 1) := fun x => by
    simp only [T'.openTube_eq_iUnion_circleTube, mem_iUnion]
  have htorus : ∀ i, T'.boundaryTorus i = T'.circleTube i '' (univ ×ˢ sphere 0 1) := fun i =>
    (circleTube_image_prod T' i _).symm
  refine ⟨fun x hx => ?_, fun W _ j γ hvia => ?_⟩
  · obtain ⟨i, hi⟩ := mem_iUnion.1 hx
    rw [← circleTube_image_prod] at hi
    exact mem_iUnion.2 ⟨i, image_mono (prod_mono_right
      (ball_subset_closedBall.trans (closedBall_subset_closedBall one_le_two))) (hsub i hi)⟩
  -- the homeomorphisms of the components, side by side
  let X : Set SphereThree := (⋃ i, g i '' (univ ×ˢ ball 0 1))ᶜ
  have hXi : ∀ (x : X) i, (x : SphereThree) ∈ (g i '' (univ ×ˢ ball 0 1))ᶜ :=
    fun x i h => x.2 (mem_iUnion.2 ⟨i, h⟩)
  have honly : ∀ {i j x}, x ∈ range (g i) → x ∈ range (g j) → i = j := fun {i j x} h h' => by
    by_contra hne
    exact disjoint_left.1 (hd hne) h h'
  have hfix : ∀ i (x : X), (x : SphereThree) ∉ range (g i) →
      (Ψ i ⟨x, hXi x i⟩ : SphereThree) = x := fun i x h =>
    hΨ i _ fun h' => h (image_subset_range _ _ h')
  have hin : ∀ i (x : X), (x : SphereThree) ∈ range (g i) →
      (Ψ i ⟨x, hXi x i⟩ : SphereThree) ∈ range (g i) := by
    intro i x hx
    by_contra hy
    let y' : ↥(g i '' (univ ×ˢ ball 0 1))ᶜ :=
      ⟨Ψ i ⟨x, hXi x i⟩, fun h => hy (hball i h)⟩
    have e : Ψ i y' = Ψ i ⟨x, hXi x i⟩ :=
      Subtype.ext (hΨ i y' fun h => hy (image_subset_range _ _ h))
    exact hy (by rw [← (congrArg Subtype.val ((Ψ i).injective e) : (y' : SphereThree) = x)] at hx
                 exact hx)
  let P : X → SphereThree := fun x =>
    if h : ∃ i, (x : SphereThree) ∈ range (g i) then Ψ h.choose ⟨x, hXi x _⟩ else x
  have hP : ∀ i (x : X), (x : SphereThree) ∈ range (g i) →
      P x = Ψ i ⟨x, hXi x i⟩ := fun i x hx => by
    have h : ∃ i, (x : SphereThree) ∈ range (g i) := ⟨i, hx⟩
    simp only [P, dif_pos h]
    rw [honly h.choose_spec hx]
  have hP0 : ∀ x : X, (x : SphereThree) ∉ (⋃ i, g i '' (univ ×ˢ closedBall 0 2)) → P x = x := by
    intro x hx
    by_cases h : ∃ i, (x : SphereThree) ∈ range (g i)
    · obtain ⟨i, hi⟩ := h
      rw [hP i x hi]
      exact hΨ i _ fun h' => hx (mem_iUnion.2 ⟨i, h'⟩)
    · simp only [P, dif_neg h]
  have hPr : ∀ i (x : X), (x : SphereThree) ∈ range (g i) ↔ P x ∈ range (g i) := by
    intro i x
    refine ⟨fun h => (hP i x h).symm ▸ hin i x h, fun h => ?_⟩
    by_cases h' : ∃ j, (x : SphereThree) ∈ range (g j)
    · obtain ⟨j, hj⟩ := h'
      rw [hP j x hj] at h
      rwa [honly h (hin j x hj)]
    · simp only [P, dif_neg h'] at h
      exact h
  have hPX : ∀ x : X, P x ∈ T'.exterior := by
    intro x h
    obtain ⟨i, hi⟩ := (hopen _).1 h
    rw [hP i x ((hPr i x).2 (hfg i hi))] at hi
    exact (Ψ i _).2 hi
  have hPc : Continuous P := by
    have hcl : IsClosed (⋃ i, g i '' (univ ×ˢ closedBall (0 : ℂ) 2)) := isClosed_iUnion_of_finite
      fun i => ((isCompact_univ.prod (isCompact_closedBall _ _)).image (hg i).continuous).isClosed
    refine continuous_iff_continuousAt.2 fun x => ?_
    by_cases h : ∃ i, (x : SphereThree) ∈ range (g i)
    · obtain ⟨i, hi⟩ := h
      refine ((continuous_subtype_val.comp ((Ψ i).continuous.comp
        (continuous_subtype_val.subtype_mk fun y : X => hXi y i))).continuousAt).congr ?_
      exact eventually_of_mem (((hg i).isOpen_range.preimage continuous_subtype_val).mem_nhds hi)
        fun y hy => (hP i y hy).symm
    · refine continuous_subtype_val.continuousAt.congr (eventually_of_mem
        ((hcl.isOpen_compl.preimage continuous_subtype_val).mem_nhds fun h' => ?_)
        fun y hy => (hP0 y hy).symm)
      obtain ⟨i, hi⟩ := mem_iUnion.1 h'
      exact h ⟨i, image_subset_range _ _ hi⟩
  let Φ : X → T'.exterior := fun x => ⟨P x, hPX x⟩
  have hΦi : Injective Φ := by
    intro x y e
    have e' : P x = P y := congrArg Subtype.val e
    by_cases h : ∃ i, (x : SphereThree) ∈ range (g i)
    · obtain ⟨i, hi⟩ := h
      have hy : (y : SphereThree) ∈ range (g i) := (hPr i y).2 (e' ▸ (hPr i x).1 hi)
      rw [hP i x hi, hP i y hy] at e'
      exact Subtype.ext (congrArg Subtype.val ((Ψ i).injective (Subtype.ext e')) :)
    · have hy : ¬∃ i, (y : SphereThree) ∈ range (g i) := fun ⟨i, hi⟩ =>
        h ⟨i, (hPr i x).2 (e'.symm ▸ (hPr i y).1 hi)⟩
      simp only [P, dif_neg h, dif_neg hy] at e'
      exact Subtype.ext e'
  have hΦs : Surjective Φ := by
    rintro ⟨y, hy⟩
    by_cases h : ∃ i, y ∈ range (g i)
    · obtain ⟨i, hi⟩ := h
      let x₀ := (Ψ i).symm ⟨y, fun h' => hy ((hopen y).2 ⟨i, h'⟩)⟩
      have hx0 : (Ψ i x₀ : SphereThree) = y := by simp [x₀]
      have hxi : (x₀ : SphereThree) ∈ range (g i) := by
        by_contra hn
        have := hΨ i x₀ fun h' => hn (image_subset_range _ _ h')
        rw [hx0] at this
        exact hn (this ▸ hi)
      have hxX : (x₀ : SphereThree) ∈ X := fun h' => by
        obtain ⟨j, hj⟩ := mem_iUnion.1 h'
        rw [honly (hball j hj) hxi] at hj
        exact x₀.2 hj
      exact ⟨⟨x₀, hxX⟩, Subtype.ext ((hP i _ hxi).trans hx0)⟩
    · have hX : y ∈ X := fun h' => h (by
        obtain ⟨j, hj⟩ := mem_iUnion.1 h'
        exact ⟨j, hball j hj⟩)
      exact ⟨⟨y, hX⟩, Subtype.ext (by simp only [Φ, P, dif_neg h])⟩
  have hΦT : ∀ i x, P x ∈ T'.boundaryTorus i ↔ (x : SphereThree) ∈ g i '' (univ ×ˢ sphere 0 1) := by
    intro i x
    rw [htorus]
    have hfr : T'.circleTube i '' (univ ×ˢ sphere 0 1) ⊆ range (g i) :=
      ((image_mono (prod_mono_right sphere_subset_closedBall)).trans (hsub i)).trans (hball i)
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rw [hP i x ((hPr i x).2 (hfr h))] at h
      exact (hΨt i _).1 h
    · rw [hP i x (image_subset_range _ _ h)]
      exact (hΨt i _).2 h
  have : CompactSpace X := isCompact_iff_compactSpace.1 (isOpen_iUnion fun i =>
    (hg i).isOpenMap _ (isOpen_univ.prod isOpen_ball)).isClosed_compl.isCompact
  let e : X ≃ₜ T'.exterior := Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective Φ ⟨hΦi, hΦs⟩) (hPc.subtype_mk _)
  -- the parallels
  obtain ⟨c₀, hc₀, hG⟩ := hvia
  have hgX : ∀ i (u : Circle), g i (u, ((1 : Circle) : ℂ)) ∈ X := fun i u h => by
    obtain ⟨j, hj⟩ := mem_iUnion.1 h
    obtain rfl := honly (hball j hj) (mem_range_self (u, ((1 : Circle) : ℂ)))
    simp [(hg j).injective.mem_set_image] at hj
  have hfm : ∀ i (v : Torus), T'.circleTube i (v.1, (v.2 : ℂ)) ∈ T'.boundaryTorus i :=
    fun i v => by
    rw [htorus]
    exact ⟨_, ⟨mem_univ _, mem_sphere_zero_iff_norm.2 v.2.norm_coe⟩, rfl⟩
  have hfe : ∀ i (v : Torus), T'.circleTube i (v.1, (v.2 : ℂ)) ∈ T'.exterior := fun i v h => by
    obtain ⟨j, hj⟩ := (hopen _).1 h
    obtain ⟨p, ⟨-, hp⟩, e⟩ := hj
    obtain rfl : j = i := by
      by_contra hne
      exact disjoint_left.1 (T'.disjoint_range_circleTube hne) ⟨p, e⟩ ⟨_, rfl⟩
    rw [T'.injective_circleTube j e] at hp
    simp [Circle.norm_coe] at hp
  let a₀ : ∀ i, Torus → (Subtype.val ⁻¹' T'.boundaryTorus i : Set T'.exterior) := fun i v =>
    ⟨⟨_, hfe i v⟩, hfm i v⟩
  have ha₀ : ∀ i, Continuous (a₀ i) := fun i => (Continuous.subtype_mk (Continuous.subtype_mk
    ((T'.isOpenEmbedding_circleTube i).continuous.comp (by fun_prop)) _) _)
  have ha₀b : ∀ i, Bijective (a₀ i) := fun i => ⟨fun v w e' => by
    have h' := T'.injective_circleTube i
      (congrArg (fun z => ((z.1 : T'.exterior) : SphereThree)) e')
    exact Prod.ext (Prod.ext_iff.1 h').1 (Circle.ext (Prod.ext_iff.1 h').2),
    fun ⟨⟨y, hy⟩, hy'⟩ => by
      obtain ⟨⟨z, w⟩, ⟨-, hw⟩, rfl⟩ := (htorus i).subset hy'
      exact ⟨(z, ⟨w, mem_sphere_zero_iff_norm.2 (mem_sphere_zero_iff_norm.1 hw)⟩), rfl⟩⟩
  let a : ∀ i, Torus ≃ₜ (Subtype.val ⁻¹' T'.boundaryTorus i : Set T'.exterior) := fun i =>
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective (a₀ i) (ha₀b i)) (ha₀ i)
  let c : Fin n → Circle → X := fun i u => ⟨_, hgX i u⟩
  have hslope : ∀ i u, ∃ y : (Subtype.val ⁻¹' T'.boundaryTorus i : Set T'.exterior),
      (y : T'.exterior) = c₀ i (s i u) ∧
        (a i (H i (1, (a i).symm y)) : T'.exterior) = e (c i u) := fun i u => by
    refine ⟨a i (s i u, 1), Subtype.ext ((hc₀ i (s i u)).trans ?_).symm, ?_⟩
    · show _ = T'.circleTube i (s i u, ((1 : Circle) : ℂ))
      simp [Manifold3.tubeCurve, Knot.Tube.circleTube]
    rw [Homeomorph.symm_apply_apply]
    refine Subtype.ext ?_
    show T'.circleTube i ((H i (1, (s i u, 1))).1, _) = P (c i u)
    rw [hP i _ (mem_range_self _)]
    exact (hΨs i u _).symm
  obtain ⟨η, hη⟩ := hG.exists_of_isotopy (c' := fun i u => e (c i u)) s
    (fun i p => a i (H i (p.1, (a i).symm p.2)))
    (fun i => (a i).continuous.comp ((hH i).comp
      (continuous_fst.prodMk ((a i).symm.continuous.comp continuous_snd))))
    (fun i t => (a i).bijective.comp ((hHb i t).comp (a i).symm.bijective))
    (fun i x => by simp [hH0]) hslope
  refine ⟨fun x => j (e x), η, c, fun i u => rfl, ?_, fun x hx h' =>
    congrArg j (Subtype.ext (hP0 x hx))⟩
  have hη' := hη.of_homeomorph e.symm
  have h1 : (fun i => e.symm '' (Subtype.val ⁻¹' T'.boundaryTorus i)) =
      fun i => (Subtype.val ⁻¹' (g i '' (univ ×ˢ sphere 0 1)) : Set X) := funext fun i => by
    rw [Homeomorph.image_symm]
    ext x
    exact hΦT i x
  have h2 : (fun i u => e.symm (e (c i u))) = c :=
    funext fun i => funext fun u => e.symm_apply_apply _
  rw [h1, h2] at hη'
  exact hη'

end FiniteTypeFoundations

end
