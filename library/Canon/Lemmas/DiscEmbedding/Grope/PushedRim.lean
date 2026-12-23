/-
Null-homotopic parallels of the boundary of a stage.
-/
import Canon.Lemmas.DiscEmbedding.Grope.PushedStage
import Canon.Lemmas.EilenbergMacLane.Filling

/-!
# The pushed rim of a stage

When a pushed copy of a stage lies in a set, and there the pushed parallel of one line of each
torus dies, then the pushed rim bounds a map of a disc there: the puncture loops die, so the
pushed feet of the tubes do, and the kept part extends over its holes. So the parallel of the
framed circle the stage stands on dies.

## Main results

* `DiscEmbedding.PlumbedDiscs.HasCollar.isNullIn_core`: a disc through a parallel kills it.
* `DiscEmbedding.TubedDiscs.exists_disc_pushed`: the pushed rim bounds a disc.
-/

open Set Metric Function Filter Complex Topology
open scoped Manifold ContDiff

noncomputable section

namespace DiscEmbedding

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {J : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]

/-- A disc through the parallel at `η` of the rim kills that parallel of the circle of the
collar. -/
theorem PlumbedDiscs.HasCollar.isNullIn_core {ι : Type*} {D : PlumbedDiscs J M ι} {i : ι}
    {C : ℂ × ℂ → M} (h : D.HasCollar i C) :
    ∃ δ > (0 : ℝ), ∀ η : ℝ, |η| < δ → ∀ {Y : Set M} (g : C(closedBall (0 : ℂ) 1, ↥Y)),
      (∀ x : sphere (0 : ℂ) 1,
        (g ⟨x, sphere_subset_closedBall x.2⟩ : M) = D.toFun i (x, (η : ℂ) * I)) →
      IsNullIn Y C 0 1 ((η : ℂ) * I) := by
  obtain ⟨δ, hδ, hC⟩ := h
  refine ⟨δ, hδ, fun η hη Y g hg => ?_⟩
  have hball : ContractibleSpace (closedBall (0 : ℂ) 1) :=
    (convex_closedBall (0 : ℂ) 1).contractibleSpace ⟨0, by simp⟩
  let e : C(Circle, closedBall (0 : ℂ) 1) :=
    ⟨fun u => ⟨u, mem_closedBall_zero_iff.2 (Circle.norm_coe u).le⟩,
      continuous_subtype_val.subtype_mk _⟩
  refine ⟨g.comp e, fun s => ?_, ((id_nullhomotopic _).comp_right g).comp_left e⟩
  have hs : ((Circle.exp (2 * Real.pi * s)) : ℂ) ∈ sphere (0 : ℂ) 1 :=
    mem_sphere_zero_iff_norm.2 (Circle.norm_coe _)
  have := hC s 0 ((η : ℂ) * I) (by simpa using hδ) (by simpa using hη)
  show (g ⟨_, _⟩ : M) = _
  rw [hg ⟨_, hs⟩, Circle.coe_exp]
  simpa [Complex.ext_iff, show (⟨s, 0⟩ : ℂ) = (s : ℂ) from rfl,
    show (⟨0, η⟩ : ℂ) = (η : ℂ) * I from Complex.ext (by simp) (by simp)] using this

namespace TubedDiscs

variable {ι : Type*} (T : TubedDiscs J M ι)

/-- **A map of the kept part extends over the disc** when the circles round its holes die. -/
theorem exists_extend_kept {Y : Type*} [TopologicalSpace Y] {i : ι} (φ : C(↥(T.kept i), Y))
    (h : ∀ pq ∈ T.pairs, pq.1.1 = i → ∀ b : C(Circle, Y),
      (∀ (u : Circle) (hu : pq.1.2 + T.tubeRadius • (u : ℂ) ∈ T.kept i), b u = φ ⟨_, hu⟩) →
        b.Nullhomotopic) :
    ∃ g : C(closedBall (0 : ℂ) 1, Y), ∀ x : ↥(T.kept i),
      g ⟨x, T.kept_subset_closedBall i x.2⟩ = φ x := by
  classical
  set r := T.tubeRadius with hrdef
  have hr : 0 < r := T.tubeRadius_pos.1
  set s : Finset ((ι × ℂ) × (ι × ℂ)) := T.pairs.filter fun pq => pq.1.1 = i with hs
  have hmem : ∀ {pq}, pq ∈ s → pq ∈ T.pairs ∧ pq.1.1 = i := fun h => Finset.mem_filter.1 (hs ▸ h)
  have hfoot : ∀ pq ∈ s, ∀ u : ℂ, ‖u‖ = 1 → pq.1.2 + r • u ∈ T.kept i := fun pq hpq u hu =>
    (hmem hpq).2 ▸ T.foot_mem_kept (hmem hpq).1
      (by rw [norm_smul, Real.norm_of_nonneg hr.le, hu, mul_one])
  have hext : ∀ pq : ↥s, ∃ g : C(closedBall (0 : ℂ) 1, Y), ∀ z : sphere (0 : ℂ) 1,
      g ⟨z, sphere_subset_closedBall z.2⟩ =
        φ ⟨pq.1.1.2 + r • (z : ℂ), hfoot pq pq.2 z (mem_sphere_zero_iff_norm.1 z.2)⟩ := by
    rintro ⟨pq, hpq⟩
    let b : C(Circle, Y) := ⟨fun z => φ ⟨pq.1.2 + r • (z : ℂ), hfoot pq hpq z (Circle.norm_coe z)⟩,
      φ.continuous.comp ((by fun_prop : Continuous fun z : Circle =>
        pq.1.2 + r • (z : ℂ)).subtype_mk _)⟩
    let e : C(sphere (0 : ℂ) 1, Circle) :=
      ⟨fun z => ⟨(z : ℂ), z.2⟩, continuous_subtype_val.subtype_mk _⟩
    obtain ⟨g, hg⟩ := ContinuousMap.exists_extend_closedBall_of_nullhomotopic
      ((h pq (hmem hpq).1 (hmem hpq).2 b fun u hu => rfl).comp_left e)
    exact ⟨g, fun z => hg z⟩
  choose g hg using hext
  let hole : ↥s → Set (closedBall (0 : ℂ) 1) := fun pq => {x | ‖(x : ℂ) - pq.1.1.2‖ ≤ r}
  have harg : ∀ (pq : ↥s) (x : closedBall (0 : ℂ) 1), x ∈ hole pq →
      r⁻¹ • ((x : ℂ) - pq.1.1.2) ∈ closedBall (0 : ℂ) 1 := fun pq x hx => by
    rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg hr.le,
      inv_mul_le_iff₀ hr, mul_one]
    exact hx
  have hout : ∀ x : closedBall (0 : ℂ) 1, (x : ℂ) ∉ T.kept i → ∃ pq : ↥s, x ∈ hole pq := by
    intro x hx
    simp only [kept, mem_ofPred_eq, not_and, not_forall, not_le] at hx
    obtain ⟨pq, h1, h2, hlt⟩ := hx (mem_closedBall_zero_iff.1 x.2)
    exact ⟨⟨pq, by simp [hs, h1, h2]⟩, hlt.le⟩
  have huniq : ∀ (pq pq' : ↥s) (x : closedBall (0 : ℂ) 1), x ∈ hole pq → x ∈ hole pq' →
      pq = pq' := fun pq pq' x hx hx' =>
    Subtype.ext (PlumbedDiscs.eq_of_norm_sub_lt (hmem pq.2).1 (hmem pq'.2).1
      ((hmem pq.2).2.trans (hmem pq'.2).2.symm)
      ((show _ ≤ r from hx).trans_lt T.tubeRadius_lt_radius)
      ((show _ ≤ r from hx').trans_lt T.tubeRadius_lt_radius))
  let ψ : closedBall (0 : ℂ) 1 → Y := fun x =>
    if h : (x : ℂ) ∈ T.kept i then φ ⟨x, h⟩
    else g (hout x h).choose ⟨_, harg _ x (hout x h).choose_spec⟩
  have hψhole : ∀ (pq : ↥s) (x : closedBall (0 : ℂ) 1) (hx : x ∈ hole pq),
      ψ x = g pq ⟨_, harg pq x hx⟩ := fun pq x hx => by
    simp only [ψ]
    split_ifs with hk
    · have hn : ‖(x : ℂ) - pq.1.1.2‖ = r := le_antisymm hx (hk.2 pq (hmem pq.2).1 (hmem pq.2).2)
      have hz : r⁻¹ • ((x : ℂ) - pq.1.1.2) ∈ sphere (0 : ℂ) 1 := by
        rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, Real.norm_of_nonneg hr.le, hn,
          inv_mul_cancel₀ hr.ne']
      refine ((hg pq ⟨_, hz⟩).trans (congrArg φ (Subtype.ext ?_))).symm
      simp [hr.ne']
    · obtain rfl := huniq _ pq x (hout x hk).choose_spec hx
      rfl
  have hψc : Continuous ψ := by
    let cover : Option ↥s → Set (closedBall (0 : ℂ) 1) := fun o =>
      o.elim (Subtype.val ⁻¹' T.kept i) hole
    refine (locallyFinite_of_finite cover).continuous ?_ ?_ ?_
    · refine eq_univ_iff_forall.2 fun x => ?_
      by_cases hx : (x : ℂ) ∈ T.kept i
      · exact mem_iUnion.2 ⟨none, hx⟩
      · obtain ⟨pq, hpq⟩ := hout x hx
        exact mem_iUnion.2 ⟨some pq, hpq⟩
    · rintro (_ | pq)
      exacts [(T.isCompact_kept i).isClosed.preimage continuous_subtype_val,
        isClosed_le (by fun_prop) continuous_const]
    · rintro (_ | pq)
      · rw [continuousOn_iff_continuous_domRestrict]
        exact (φ.continuous.comp
          ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk fun x => x.2)).congr
            fun x => (show ψ x.1 = φ ⟨(x.1 : ℂ), x.2⟩ from dif_pos x.2).symm
      · rw [continuousOn_iff_continuous_domRestrict]
        exact ((g pq).continuous.comp (Continuous.subtype_mk
          (f := fun x : ↥(hole pq) => r⁻¹ • (((x : closedBall (0 : ℂ) 1) : ℂ) - pq.1.1.2))
          (by fun_prop) fun x => harg pq x x.2)).congr fun x => (hψhole pq x x.2).symm
  exact ⟨⟨ψ, hψc⟩, fun x => dif_pos x.2⟩

/-- **The pushed rim bounds a disc.** The pushed stage lies in `Y`, and there the pushed parallels
of the second lines of its tori die. -/
theorem exists_disc_pushed (i : ι) {Y : Set M} {η : ℝ} (hη : |η| ≤ T.tubeRadius)
    (hkept : ∀ x ∈ T.kept i, T.toFun i (x, (η : ℂ) * I) ∈ Y)
    (htube : ∀ pq ∈ T.pairs, pq.1.1 = i → ∀ a : ℂ, ∀ t ∈ Icc 0 T.height, ‖a‖ = T.tubeRadius →
      T.toFun pq.1.1 (pq.1.2 + a, (t : ℂ) + η * I) ∈ Y)
    (hpunct : ∀ pq ∈ T.pairs, pq.1.1 = i → ∀ z ∈ puncturedPlane T.tubeRadius,
      T.torus pq (z, (η : ℂ) * I) ∈ Y)
    (hlines : ∀ pq ∈ T.pairs, pq.1.1 = i →
      IsNullIn Y (T.torus pq) (-(1 + I) / 2) I ((η : ℂ) * I))
    (hcont : ‖(η : ℂ) * I‖ < T.radius - T.height) :
    ∃ g : C(closedBall (0 : ℂ) 1, ↥Y), ∀ x : sphere (0 : ℂ) 1,
      (g ⟨x, sphere_subset_closedBall x.2⟩ : M) = T.toFun i (x, (η : ℂ) * I) := by
  classical
  set r := T.tubeRadius with hrdef
  have hr : 0 < r := T.tubeRadius_pos.1
  have hηT : ‖(η : ℂ) * I‖ ≤ r := (norm_ofReal_mul_I η).trans_le hη
  have hηr : ‖(η : ℂ) * I‖ < T.radius := hηT.trans_lt T.tubeRadius_lt_radius
  let φ : C(↥(T.kept i), ↥Y) := ⟨fun x => ⟨T.toFun i ((x : ℂ), (η : ℂ) * I), hkept x x.2⟩,
    ((T.continuousOn_toFun i).comp_continuous (by fun_prop) fun x =>
      T.mk_mem_domain (T.kept_subset_closedBall i x.2) hηr).subtype_mk _⟩
  suffices hb : ∀ pq ∈ T.pairs, pq.1.1 = i → ∀ b : C(Circle, ↥Y),
      (∀ (u : Circle) (hu : pq.1.2 + r • (u : ℂ) ∈ T.kept i), b u = φ ⟨_, hu⟩) → b.Nullhomotopic by
    obtain ⟨g, hg⟩ := T.exists_extend_kept φ hb
    refine ⟨g, fun x => ?_⟩
    exact congrArg Subtype.val (hg ⟨x, T.mem_kept_of_norm_eq_one (mem_sphere_zero_iff_norm.1 x.2)⟩)
  intro pq hpq hi b hb
  obtain ⟨v, hv, hnull⟩ := hlines pq hpq hi
  -- the puncture loop of the pushed torus
  set f : ℂ → ↥Y := fun z =>
    if hz : z ∈ puncturedPlane r then ⟨_, hpunct pq hpq hi z hz⟩ else v 1
  have hf : ∀ z, z ∈ puncturedPlane r → (f z : M) = T.torus pq (z, (η : ℂ) * I) := fun z hz => by
    simp [f, hz]
  have hfc : ContinuousOn f (puncturedPlane r) := by
    rw [continuousOn_iff_continuous_domRestrict, IsInducing.subtypeVal.continuous_iff]
    exact ((T.isTube_torus pq hpq).contMDiff.continuous.comp (by fun_prop :
      Continuous fun z : puncturedPlane r => ((z : ℂ), (η : ℂ) * I))).congr
        fun z => (hf z.1 z.2).symm
  have hper : ∀ z ∈ puncturedPlane r, ∀ l ∈ gaussLattice, f (z + l) = f z := fun z hz l hl => by
    have hz' : z + l ∈ puncturedPlane r := fun m hm => by
      simpa [sub_sub_eq_add_sub] using hz (m - l) (sub_mem hm hl)
    exact Subtype.ext (by rw [hf _ hz', hf _ hz, (T.isTube_torus pq hpq).apply_add hl])
  have hline : ∀ s : ℝ, -(1 + I) / 2 + (s : ℂ) * I ∈ puncturedPlane r := fun s l hl => by
    obtain ⟨⟨m, hm⟩, -⟩ := mem_gaussLattice.1 hl
    refine le_trans ?_ (Complex.abs_re_le_norm _)
    have hre : (-(1 + I) / 2 + (s : ℂ) * I - l).re = -(1 / 2) - (m : ℝ) := by
      simp [hm]; norm_num
    rw [hre]
    rcases le_or_gt 0 m with h0 | h0
    · have : (0 : ℝ) ≤ m := by exact_mod_cast h0
      rw [abs_of_neg (by linarith)]; linarith [T.tubeRadius_pos.2.2]
    · have : (m : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt h0
      rw [abs_of_pos (by linarith)]; linarith [T.tubeRadius_pos.2.2]
  have hcircle : ∀ u : Circle, (r : ℂ) * u ∈ puncturedPlane r := fun u => by
    refine mem_puncturedPlane T.tubeRadius_pos.2.2.le ?_ ?_ <;>
      rw [norm_mul, norm_real, Circle.norm_coe, mul_one, Real.norm_of_nonneg hr.le]
    linarith [T.tubeRadius_pos.2.2]
  let circ : C(Circle, ↥Y) := ⟨fun u => f ((r : ℂ) * u), hfc.comp_continuous (by fun_prop) hcircle⟩
  have hcirc : circ.Nullhomotopic := nullhomotopic_puncture hr T.tubeRadius_pos.2.2.le hfc hper
    (fun s => Subtype.ext ((hv s).trans (hf _ (hline s)).symm))
    (fun s => congrArg (fun w => f ((r : ℂ) * w)) (by rw [Circle.coe_exp]; rfl)) hnull
  -- slide it down the tube
  have hmem : ∀ p : unitInterval × Circle, T.toFun pq.1.1 (pq.1.2 + r • (p.2 : ℂ),
      (((p.1 : ℝ) * T.height : ℝ) : ℂ) + η * Complex.I) ∈ Y := fun p =>
    htube pq hpq hi _ _ ⟨by nlinarith [p.1.2.1, T.height_pos.1],
      by nlinarith [p.1.2.2, T.height_pos.1]⟩
      (by rw [norm_smul, Real.norm_of_nonneg hr.le, Circle.norm_coe, mul_one])
  have hfoot : ∀ u : Circle, pq.1.2 + r • (u : ℂ) ∈ T.kept i := fun u => hi ▸
    T.foot_mem_kept hpq (by rw [norm_smul, Real.norm_of_nonneg hr.le, Circle.norm_coe, mul_one])
  have hhom : b.Homotopic circ := by
    refine ⟨{ toFun := fun p => ⟨_, hmem p⟩
              continuous_toFun := ?_
              map_zero_left := fun u => Subtype.ext ?_
              map_one_left := fun u => Subtype.ext ?_ }⟩
    · refine Continuous.subtype_mk ((T.continuousOn_toFun _).comp_continuous (by fun_prop)
        fun p => T.mk_mem_domain (PlumbedDiscs.add_mem_closedBall_fst hpq ?_) ?_) _
      · rw [norm_smul, Real.norm_of_nonneg hr.le, Circle.norm_coe, mul_one]
        exact T.tubeRadius_lt_radius
      · refine (norm_add_le _ _).trans_lt ?_
        have h1 : ‖(((p.1 : ℝ) * T.height : ℝ) : ℂ)‖ ≤ T.height := by
          rw [norm_real, Real.norm_of_nonneg (by nlinarith [p.1.2.1, T.height_pos.1])]
          nlinarith [p.1.2.2, T.height_pos.1]
        linarith
    · rw [hb u (hfoot u)]
      simp [φ, hi]
    · show T.toFun pq.1.1 (pq.1.2 + r • (u : ℂ),
          ((((1 : unitInterval) : ℝ) * T.height : ℝ) : ℂ) + η * Complex.I) = (f ((r : ℂ) * u) : M)
      rw [hf _ (hcircle u), T.tube_eq_torus hpq
        (by rw [norm_smul, Real.norm_of_nonneg hr.le, Circle.norm_coe, mul_one])
        (by simpa using hηT)]
      simp [Complex.real_smul]
  obtain ⟨y, hy⟩ := hcirc
  exact ⟨y, hhom.trans hy⟩

end TubedDiscs

end DiscEmbedding
