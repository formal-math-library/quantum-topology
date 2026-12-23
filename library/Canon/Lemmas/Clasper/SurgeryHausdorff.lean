/-
The result of a surgery along framed solid tori on a Hausdorff manifold is Hausdorff.
-/
import Canon.Lemmas.Clasper.FramedTubes
import Canon.Lemmas.Manifold.InverseFunction
import Canon.Lemmas.Manifold3.OrientedSurgeryUnique

/-!
# The result of a surgery along framed solid tori is Hausdorff

Let an oriented manifold be presented as the result of a surgery on a Hausdorff manifold along
framed solid tori (`Clasper.IsFramedSurgery`), both manifolds being without boundary.  The map of
the presentation is open on the complement of the link and the new solid tori are open maps,
by the inverse function theorem; since the new solid tori are embedded up to the period of the
angle, the result is the union of open pieces which are Hausdorff, and a point of a new core is
separated from a point outside the new solid torus by a thinner new solid torus.

## Main results

* `Clasper.IsFramedSurgery.isOpen_image`, `Clasper.IsFramedSurgery.isOpen_image_newTube`: the
  map of a surgery carries open subsets of the complement of the link to open sets, and so do
  the new solid tori.
* `Clasper.IsFramedSurgery.t2Space`: the result of a surgery on a Hausdorff manifold is
  Hausdorff.
-/

open Set
open scoped Manifold ContDiff Topology

namespace Clasper

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E']
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace E' M'] [IsManifold 𝓘(ℝ, E') 1 M']
  {ι : Type*} {o : Manifold.Orientation 𝓘(ℝ, E) M} {o' : Manifold.Orientation 𝓘(ℝ, E') M'}
  {κ : ι → ℝ × ℂ → M} {f : M → M'} {ν : ι → ℝ × ℂ → M'}

/-- The map of a surgery carries open subsets of the complement of the link to open sets. -/
theorem IsFramedSurgery.isOpen_image (h : IsFramedSurgery o κ o' f ν) {U : Set M}
    (hU : IsOpen U) (hUc : U ⊆ (GraphClasper.tubeCores κ)ᶜ) : IsOpen (f '' U) := by
  have hc : IsClosed (GraphClasper.tubeCores κ) := h.1.isCompact_tubeCores.isClosed
  obtain ⟨-, hf, -, hor, -⟩ := h
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨p, hp, rfl⟩
  have hp' := hUc hp
  have h1 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E') 1 f p :=
    (hf.contMDiffAt (hc.isOpen_compl.mem_nhds hp')).of_le (by simp)
  rw [← Manifold.map_nhds_eq_of_bijective_mfderiv h1
    (Manifold3.SurgeryData.bijective_mfderiv_of_preservesAt (hor p hp'))]
  exact Filter.image_mem_map (hU.mem_nhds hp)

omit [CompleteSpace E] [T2Space M] in
/-- The new solid tori of a surgery carry open subsets of the open solid torus to open sets. -/
theorem IsFramedSurgery.isOpen_image_newTube (h : IsFramedSurgery o κ o' f ν) (x : ι)
    {W : Set (ℝ × ℂ)} (hW : IsOpen W) (hWb : W ⊆ univ ×ˢ Metric.ball (0 : ℂ) 1) :
    IsOpen (ν x '' W) := by
  obtain ⟨-, -, -, -, hν, hνor, -⟩ := h
  have hball : IsOpen ((univ : Set ℝ) ×ˢ Metric.ball (0 : ℂ) 1) :=
    isOpen_univ.prod Metric.isOpen_ball
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨q, hq, rfl⟩
  have hq' := hWb hq
  have h1 : ContMDiffAt 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, E') 1 (ν x) q :=
    ((hν x).contMDiffAt (hball.mem_nhds hq')).of_le (by simp)
  rw [← Manifold.map_nhds_eq_of_bijective_mfderiv h1
    (Manifold3.SurgeryData.bijective_mfderiv_of_preservesAt (hνor x q hq'))]
  exact Filter.image_mem_map (hW.mem_nhds hq)

/-- The result of a surgery along framed solid tori on a Hausdorff manifold is Hausdorff, the
manifolds being without boundary. -/
theorem IsFramedSurgery.t2Space (h : IsFramedSurgery o κ o' f ν) : T2Space M' := by
  have hκ := h.1
  have hc : IsClosed (GraphClasper.tubeCores κ) := hκ.isCompact_tubeCores.isClosed
  obtain ⟨-, -, hinj, -, -, -, hνinj, hcore, hcover, hswap⟩ := id h
  have hball : IsOpen ((univ : Set ℝ) ×ˢ Metric.ball (0 : ℂ) 1) :=
    isOpen_univ.prod Metric.isOpen_ball
  -- off its core, a new solid torus lies in the image of the complement of the link
  have hoff : ∀ x (s : ℝ) (v : ℂ), v ≠ 0 → ‖v‖ < 1 →
      f (κ x (v.arg, (‖v‖ : ℂ) * Complex.exp (((-s : ℝ) : ℂ) * Complex.I))) = ν x (s, v) ∧
        κ x (v.arg, (‖v‖ : ℂ) * Complex.exp (((-s : ℝ) : ℂ) * Complex.I)) ∉
          GraphClasper.tubeCores κ := by
    intro x s v hv0 hv1
    have hr : ‖v‖ ∈ Ioo (0 : ℝ) 1 := ⟨norm_pos_iff.2 hv0, hv1⟩
    refine ⟨?_, hκ.notMem_tubeCores x _ ?_ ?_⟩
    · rw [hswap x v.arg (-s) ‖v‖ hr, neg_neg, Complex.norm_mul_exp_arg_mul_I]
    · exact mul_ne_zero (Complex.ofReal_ne_zero.2 hr.1.ne') (Complex.exp_ne_zero _)
    · rw [norm_mul, Complex.norm_real, Complex.norm_exp_ofReal_mul_I, mul_one, norm_norm]
      exact hr.2.le
  -- two points of the new solid tori
  have caseV : ∀ x x', ∀ q ∈ (univ : Set ℝ) ×ˢ Metric.ball (0 : ℂ) 1,
      ∀ q' ∈ (univ : Set ℝ) ×ˢ Metric.ball (0 : ℂ) 1, ν x q ≠ ν x' q' →
      ∃ u v, IsOpen u ∧ IsOpen v ∧ ν x q ∈ u ∧ ν x' q' ∈ v ∧ Disjoint u v := by
    intro x x' q hq q' hq' hne
    by_cases hx : x = x'
    · subst hx
      let Φ : ℝ × ℂ → ℂ × ℂ := fun a => (Complex.exp ((a.1 : ℂ) * Complex.I), a.2)
      have hΦ : Continuous Φ :=
        (Complex.continuous_exp.comp
          ((Complex.continuous_ofReal.comp continuous_fst).mul continuous_const)).prodMk
          continuous_snd
      have hΦne : Φ q ≠ Φ q' := fun e =>
        hne ((hνinj x x q hq q' hq').2 ⟨rfl, (Prod.ext_iff.1 e).2, (Prod.ext_iff.1 e).1⟩)
      obtain ⟨A, A', hA, hA', hqA, hqA', hdis⟩ := t2_separation hΦne
      refine ⟨ν x '' (Φ ⁻¹' A ∩ univ ×ˢ Metric.ball (0 : ℂ) 1),
        ν x '' (Φ ⁻¹' A' ∩ univ ×ˢ Metric.ball (0 : ℂ) 1),
        h.isOpen_image_newTube x ((hA.preimage hΦ).inter hball) inter_subset_right,
        h.isOpen_image_newTube x ((hA'.preimage hΦ).inter hball) inter_subset_right,
        ⟨q, ⟨hqA, hq⟩, rfl⟩, ⟨q', ⟨hqA', hq'⟩, rfl⟩, ?_⟩
      rw [Set.disjoint_left]
      rintro _ ⟨a, ⟨haA, ha⟩, rfl⟩ ⟨a', ⟨haA', ha'⟩, e⟩
      obtain ⟨-, e2, e3⟩ := (hνinj x x a' ha' a ha).1 e
      have hΦa : Φ a' = Φ a := Prod.ext e3 e2
      have haA'' : Φ a ∈ A' := hΦa ▸ haA'
      exact Set.disjoint_left.1 hdis haA haA''
    · refine ⟨ν x '' (univ ×ˢ Metric.ball (0 : ℂ) 1), ν x' '' (univ ×ˢ Metric.ball (0 : ℂ) 1),
        h.isOpen_image_newTube x hball subset_rfl, h.isOpen_image_newTube x' hball subset_rfl,
        ⟨q, hq, rfl⟩, ⟨q', hq', rfl⟩, ?_⟩
      rw [Set.disjoint_left]
      rintro _ ⟨a, ha, rfl⟩ ⟨a', ha', e⟩
      exact hx ((hνinj x' x a' ha' a ha).1 e).1.symm
  -- two points of the image of the complement of the link
  have caseA : ∀ p ∈ (GraphClasper.tubeCores κ)ᶜ, ∀ p' ∈ (GraphClasper.tubeCores κ)ᶜ,
      f p ≠ f p' → ∃ u v, IsOpen u ∧ IsOpen v ∧ f p ∈ u ∧ f p' ∈ v ∧ Disjoint u v := by
    intro p hp p' hp' hne
    have hpp : p ≠ p' := fun e => hne (e ▸ rfl)
    obtain ⟨u, u', hu, hu', hpu, hpu', hdis⟩ := t2_separation hpp
    refine ⟨f '' (u ∩ (GraphClasper.tubeCores κ)ᶜ), f '' (u' ∩ (GraphClasper.tubeCores κ)ᶜ),
      h.isOpen_image (hu.inter hc.isOpen_compl) inter_subset_right,
      h.isOpen_image (hu'.inter hc.isOpen_compl) inter_subset_right,
      ⟨p, ⟨hpu, hp⟩, rfl⟩, ⟨p', ⟨hpu', hp'⟩, rfl⟩, ?_⟩
    rw [Set.disjoint_left]
    rintro _ ⟨a, ⟨hau, ha⟩, rfl⟩ ⟨a', ⟨hau', ha'⟩, e⟩
    have haa : a' = a := hinj ha' ha e
    exact Set.disjoint_left.1 hdis hau (haa ▸ hau')
  -- a point outside the new solid tori and a point of a new core
  have caseC : ∀ p ∈ (GraphClasper.tubeCores κ)ᶜ, ∀ x (s : ℝ),
      (∀ x', f p ∉ ν x' '' ((univ : Set ℝ) ×ˢ Metric.ball (0 : ℂ) 1)) →
      ∃ u v, IsOpen u ∧ IsOpen v ∧ f p ∈ u ∧ ν x (s, 0) ∈ v ∧ Disjoint u v := by
    intro p hp x s hpV
    set C : Set M := κ x '' (Icc (-Real.pi) Real.pi ×ˢ Metric.closedBall (0 : ℂ) (1 / 2))
      with hC
    have hCc : IsCompact C := by
      refine (isCompact_Icc.prod (isCompact_closedBall _ _)).image_of_continuousOn
        ((hκ.2.1 x).continuousOn.mono ?_)
      rintro ⟨t, w⟩ ⟨-, hw⟩
      exact ⟨mem_univ _, Metric.closedBall_subset_closedBall (by norm_num) hw⟩
    have hpC : p ∉ C := by
      rintro ⟨⟨t, w⟩, ⟨-, hw⟩, rfl⟩
      have hw' : ‖w‖ ≤ 1 / 2 := mem_closedBall_zero_iff.1 hw
      by_cases hw0 : w = 0
      · subst hw0
        exact hp (mem_iUnion.2 ⟨x, t, rfl⟩)
      · have hr : ‖w‖ ∈ Ioo (0 : ℝ) 1 := ⟨norm_pos_iff.2 hw0, by linarith⟩
        have h1 := hswap x t w.arg ‖w‖ hr
        rw [Complex.norm_mul_exp_arg_mul_I] at h1
        refine hpV x ⟨(-w.arg, (‖w‖ : ℂ) * Complex.exp ((t : ℂ) * Complex.I)),
          ⟨mem_univ _, ?_⟩, h1.symm⟩
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Complex.norm_exp_ofReal_mul_I,
          mul_one, norm_norm]
        exact hr.2
    have hO : IsOpen ((GraphClasper.tubeCores κ)ᶜ ∩ Cᶜ) :=
      hc.isOpen_compl.inter hCc.isClosed.isOpen_compl
    have hW : IsOpen ((univ : Set ℝ) ×ˢ Metric.ball (0 : ℂ) (1 / 2)) :=
      isOpen_univ.prod Metric.isOpen_ball
    refine ⟨f '' ((GraphClasper.tubeCores κ)ᶜ ∩ Cᶜ),
      ν x '' (univ ×ˢ Metric.ball (0 : ℂ) (1 / 2)), h.isOpen_image hO inter_subset_left,
      h.isOpen_image_newTube x hW (prod_mono subset_rfl (Metric.ball_subset_ball (by norm_num))),
      ⟨p, ⟨hp, hpC⟩, rfl⟩, ⟨(s, 0), ⟨mem_univ _, Metric.mem_ball_self (by norm_num)⟩, rfl⟩, ?_⟩
    rw [Set.disjoint_left]
    rintro _ ⟨a, ⟨ha, haC⟩, rfl⟩ ⟨⟨s', v'⟩, ⟨-, hv'⟩, e⟩
    have hv'' : ‖v'‖ < 1 / 2 := mem_ball_zero_iff.1 hv'
    by_cases hv0 : v' = 0
    · subst hv0
      exact hcore x s' ⟨a, ha, e.symm⟩
    · obtain ⟨h1, h2⟩ := hoff x s' v' hv0 (by linarith)
      have h3 := hinj ha h2 (e.symm.trans h1.symm)
      refine haC ⟨(v'.arg, (‖v'‖ : ℂ) * Complex.exp (((-s' : ℝ) : ℂ) * Complex.I)),
        ⟨⟨(Complex.neg_pi_lt_arg v').le, Complex.arg_le_pi v'⟩, ?_⟩, h3.symm⟩
      rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Complex.norm_exp_ofReal_mul_I,
        mul_one, norm_norm]
      exact hv''.le
  have hcov : ∀ z : M', z ∈ f '' (GraphClasper.tubeCores κ)ᶜ ∨
      ∃ x, z ∈ ν x '' ((univ : Set ℝ) ×ˢ Metric.ball (0 : ℂ) 1) := fun z => by
    rcases eq_univ_iff_forall.1 hcover z with hz | hz
    · exact Or.inl hz
    · exact Or.inr (mem_iUnion.1 hz)
  have hcorept : ∀ z, (∃ x, z ∈ ν x '' ((univ : Set ℝ) ×ˢ Metric.ball (0 : ℂ) 1)) →
      z ∉ f '' (GraphClasper.tubeCores κ)ᶜ → ∃ x s, z = ν x (s, 0) := by
    rintro _ ⟨x, ⟨s, v⟩, ⟨-, hv⟩, rfl⟩ hz
    by_cases hv0 : v = 0
    · subst hv0
      exact ⟨x, s, rfl⟩
    · obtain ⟨h1, h2⟩ := hoff x s v hv0 (mem_ball_zero_iff.1 hv)
      exact absurd ⟨_, h2, h1⟩ hz
  refine ⟨fun y y' hne => ?_⟩
  by_cases hQ : (∃ x, y ∈ ν x '' ((univ : Set ℝ) ×ˢ Metric.ball (0 : ℂ) 1)) ∧
      ∃ x', y' ∈ ν x' '' ((univ : Set ℝ) ×ˢ Metric.ball (0 : ℂ) 1)
  · obtain ⟨⟨x, q, hq, rfl⟩, x', q', hq', rfl⟩ := hQ
    exact caseV x x' q hq q' hq' hne
  by_cases hP : y ∈ f '' (GraphClasper.tubeCores κ)ᶜ ∧ y' ∈ f '' (GraphClasper.tubeCores κ)ᶜ
  · obtain ⟨⟨p, hp, rfl⟩, p', hp', rfl⟩ := hP
    exact caseA p hp p' hp' hne
  rcases hcov y with hy | hy
  · have hy'P : y' ∉ f '' (GraphClasper.tubeCores κ)ᶜ := fun h' => hP ⟨hy, h'⟩
    have hy'Q := (hcov y').resolve_left hy'P
    have hyQ : ¬ ∃ x, y ∈ ν x '' ((univ : Set ℝ) ×ˢ Metric.ball (0 : ℂ) 1) := fun h' =>
      hQ ⟨h', hy'Q⟩
    obtain ⟨x, s, rfl⟩ := hcorept y' hy'Q hy'P
    obtain ⟨p, hp, rfl⟩ := hy
    exact caseC p hp x s fun x' hx' => hyQ ⟨x', hx'⟩
  · have hy'Q : ¬ ∃ x, y' ∈ ν x '' ((univ : Set ℝ) ×ˢ Metric.ball (0 : ℂ) 1) := fun h' =>
      hQ ⟨hy, h'⟩
    have hy'P := (hcov y').resolve_right hy'Q
    have hyP : y ∉ f '' (GraphClasper.tubeCores κ)ᶜ := fun h' => hP ⟨h', hy'P⟩
    obtain ⟨x, s, rfl⟩ := hcorept y hy hyP
    obtain ⟨p, hp, rfl⟩ := hy'P
    obtain ⟨u, v, hu, hv, hpu, hqv, hdis⟩ := caseC p hp x s fun x' hx' => hy'Q ⟨x', hx'⟩
    exact ⟨v, u, hv, hu, hqv, hpu, hdis.symm⟩

end Clasper
