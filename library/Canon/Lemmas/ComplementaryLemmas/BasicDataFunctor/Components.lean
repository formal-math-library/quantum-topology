/-
The homeomorphisms of a disjoint union of standard surfaces.
-/
import Canon.Lemmas.ComplementaryLemmas.BasicDataFunctor.Circles
import Canon.Lemmas.ComplementaryLemmas.PositiveCharts.Components
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Homeomorphisms of a disjoint union of standard surfaces

Standard surfaces are connected. So a homeomorphism of a disjoint union of discs, annuli and pairs
of pants permutes these pieces, and it carries each piece to one with the same number of circles.

## Main results

* `ComplementaryLemmas.BasicDataFunctor.connectedSpace`: standard surfaces are connected.
* `ComplementaryLemmas.BasicDataFunctor.exists_components`: the parts of a homeomorphism on the pieces.
-/

open ExtendedSurface ModularFunctor ModularFunctor.LabelSet ModularFunctor.Reconstruction
open DijkgraafWitten (vtx)

noncomputable section

namespace ComplementaryLemmas.BasicDataFunctor

/-- The unit circle lies in the plane model of a sphere with holes. -/
theorem mem_modelSurface_of_norm {k : ℕ} {z : ℂ} (hz : ‖z‖ = 1) : z ∈ modelSurface (k + 1) := by
  refine ⟨hz.le, fun j hj => ?_⟩
  have h1 : (1 : ℝ) ≤ (j : ℕ) := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hj
  have h2 : ((j : ℕ) : ℝ) ≤ k := by exact_mod_cast Nat.lt_succ_iff.1 j.2
  have hk : (0 : ℝ) < (k + 1 : ℕ) := by positivity
  have hc : ‖modelCentre (k + 1) j‖ ≤ 1 - 2 * (1 / (k + 1 : ℕ)) := by
    rw [modelCentre, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hk, div_le_iff₀ hk,
      sub_mul, mul_assoc, one_div_mul_cancel hk.ne']
    push_cast
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have hr : modelRadius (k + 1) ≤ 2 * (1 / (k + 1 : ℕ)) := by
    rw [modelRadius, ← one_div_mul_one_div]
    exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  have := norm_sub_norm_le z (modelCentre (k + 1) j)
  linarith

/-- The plane model of a sphere with holes is connected: a vertical segment joins every point to the
unit circle. -/
theorem isConnected_modelSurface (k : ℕ) : IsConnected (modelSurface (k + 1)) := by
  have hS : IsPreconnected {z : ℂ | ‖z‖ = 1} := by
    simpa [Metric.sphere, dist_zero_right] using (isConnected_sphere (x := (0 : ℂ))
      (by simp [Complex.rank_real_complex]) (r := 1) zero_le_one).isPreconnected
  refine ⟨⟨1, mem_modelSurface_of_norm (by simp)⟩, isPreconnected_of_forall 1 fun z hz => ?_⟩
  have hz1 : z.re ^ 2 + z.im ^ 2 ≤ 1 := by
    have := pow_le_one₀ (n := 2) (norm_nonneg z) hz.1
    rwa [Complex.sq_norm, Complex.normSq_apply, ← sq, ← sq] at this
  obtain ⟨y, hy, hy'⟩ : ∃ y : ℝ, z.re ^ 2 + y ^ 2 = 1 ∧ 0 ≤ z.im * y := by
    have h : 0 ≤ 1 - z.re ^ 2 := by nlinarith [sq_nonneg z.im]
    rcases le_total 0 z.im with h0 | h0
    · exact ⟨√(1 - z.re ^ 2), by rw [Real.sq_sqrt h]; ring, mul_nonneg h0 (Real.sqrt_nonneg _)⟩
    · exact ⟨-√(1 - z.re ^ 2), by rw [neg_sq, Real.sq_sqrt h]; ring,
        mul_nonneg_of_nonpos_of_nonpos h0 (neg_nonpos.2 (Real.sqrt_nonneg _))⟩
  have hw : ‖(⟨z.re, y⟩ : ℂ)‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, Complex.sq_norm, Complex.normSq_apply]
    linear_combination hy
  refine ⟨segment ℝ z ⟨z.re, y⟩ ∪ {z | ‖z‖ = 1}, Set.union_subset ?_ fun z hz =>
    mem_modelSurface_of_norm hz, .inr (by simp), .inl (left_mem_segment ℝ _ _),
    (convex_segment _ _).isPreconnected.union _ (right_mem_segment ℝ _ _) hw hS⟩
  rintro _ ⟨a, b, ha, hb, hab, rfl⟩
  set u : ℂ := a • z + b • (⟨z.re, y⟩ : ℂ) with hu
  have hre : u.re = z.re := by
    simp only [hu, Complex.add_re, Complex.real_smul, Complex.re_ofReal_mul]
    linear_combination z.re * hab
  have him : u.im = a * z.im + b * y := by
    simp only [hu, Complex.add_im, Complex.real_smul, Complex.im_ofReal_mul]
  have h1 : |z.im| ≤ |y| := sq_le_sq.1 (by linarith)
  have h2 : z.im ^ 2 ≤ z.im * y := by
    rw [← abs_of_nonneg hy', abs_mul, ← sq_abs, sq]
    exact mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
  have h3 : z.im * y ≤ y ^ 2 := by
    rw [← abs_of_nonneg hy', abs_mul, ← sq_abs y, sq]
    exact mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
  have hab' := mul_nonneg ha hb
  obtain rfl : b = 1 - a := by linarith
  have h4 : z.im ^ 2 ≤ u.im ^ 2 := by
    rw [him]
    linarith [mul_nonneg hab' (sub_nonneg.2 h2), mul_nonneg (sq_nonneg (1 - a))
      (sub_nonneg.2 (h2.trans h3))]
  have h5 : u.im ^ 2 ≤ y ^ 2 := by
    rw [him]
    linarith [mul_nonneg hab' (sub_nonneg.2 h3), mul_nonneg (sq_nonneg a)
      (sub_nonneg.2 (h2.trans h3))]
  refine ⟨?_, fun j hj => (hz.2 j hj).trans ?_⟩
  · rw [← sq_le_sq₀ (norm_nonneg _) zero_le_one, Complex.sq_norm, Complex.normSq_apply, hre]
    linarith
  · rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm,
      Complex.normSq_apply, Complex.normSq_apply, Complex.sub_re, Complex.sub_re, Complex.sub_im,
      Complex.sub_im, hre, show (modelCentre (k + 1) j).im = 0 from Complex.ofReal_im _]
    linarith

/-- Standard surfaces are connected. -/
theorem connectedSpace {k : ℕ} (A : StandardSurface (k + 1)) : ConnectedSpace A.carrier :=
  have := isConnected_iff_connectedSpace.1 (isConnected_modelSurface k)
  A.chart.symm.surjective.connectedSpace A.chart.symm.continuous

variable {L : Type} [ModularFunctor.LabelSet L]
  {S : ∀ t : Fin 3, StandardSurface ((t : ℕ) + 1)} {n : Fin 3 → ℕ} {Qn : QSurface S n}

/-- The circles of the pieces, in their disjoint union. -/
theorem param_circle (c : QIndex n) (b : (S c.1).boundaryIndex) (t : stdPLCircle) :
    Qn.param (Qn.circle ⟨c, b⟩) t = Qn.split.symm ⟨c, (S c.1).param b t⟩ :=
  Qn.split.eq_symm_apply.2 (Qn.isSigmaUnionVia.1 c b t)

/-- A homeomorphism of a disjoint union of standard surfaces permutes the pieces. Each piece goes to
one of the same type, by a homeomorphism. -/
theorem exists_components (k : Homeo Qn.toExtendedSurface Qn.toExtendedSurface) :
    ∃ (σ : ∀ c : QIndex n, Fin (n c.1))
      (g : ∀ c : QIndex n, Homeo (S c.1).toExtendedSurface (S c.1).toExtendedSurface),
      Function.Bijective (fun c : QIndex n => (⟨c.1, σ c⟩ : QIndex n)) ∧
        ∀ c x, k.toHomeomorph (Qn.split.symm ⟨c, x⟩) =
          Qn.split.symm ⟨⟨c.1, σ c⟩, (g c).toHomeomorph x⟩ := by
  have h1 : ∀ c, ∃ c', ∀ x, ∃ y,
      k.toHomeomorph (Qn.split.symm ⟨c, x⟩) = Qn.split.symm ⟨c', y⟩ := fun c => by
    have := connectedSpace (S c.1)
    obtain ⟨c', t, -, ht⟩ := Sigma.isConnected_iff.1 (isConnected_range
      (f := fun x => Qn.split (k.toHomeomorph (Qn.split.symm ⟨c, x⟩)))
      (Qn.split.continuous.comp (k.toHomeomorph.continuous.comp
        (Qn.split.symm.continuous.comp continuous_sigmaMk))))
    refine ⟨c', fun x => ?_⟩
    obtain ⟨y, -, hy⟩ := ht ▸ Set.mem_range_self x
    exact ⟨y, Qn.split.eq_symm_apply.2 hy.symm⟩
  choose κ g hg using h1
  have hκ : Function.Bijective κ := by
    rw [← Finite.surjective_iff_bijective]
    intro c'
    obtain ⟨y⟩ := (connectedSpace (S c'.1)).toNonempty
    obtain ⟨⟨c, x⟩, hx⟩ := Qn.split.symm.surjective (k.toHomeomorph.symm (Qn.split.symm ⟨c', y⟩))
    exact ⟨c, congrArg Sigma.fst (Qn.split.symm.injective
      ((hg c x).symm.trans (k.toHomeomorph.eq_symm_apply.1 hx)))⟩
  have hinj : ∀ c, Function.Injective (g c) := fun c x y hxy => by
    have := Qn.split.symm.injective (k.toHomeomorph.injective
      ((hg c x).trans ((congrArg (fun z => Qn.split.symm ⟨κ c, z⟩) hxy).trans (hg c y).symm)))
    exact eq_of_heq (Sigma.mk.inj this).2
  have hb : ∀ c b, ∃ b', ∀ t, g c ((S c.1).param b t) = (S (κ c).1).param b' t := fun c b => by
    obtain ⟨j, hj⟩ := k.map_param (Qn.circle ⟨c, b⟩)
    obtain ⟨⟨c', b'⟩, rfl⟩ := Qn.circle.surjective j
    have h : ∀ t, (⟨κ c, g c ((S c.1).param b t)⟩ : Σ c : QIndex n, (S c.1).carrier) =
        ⟨c', (S c'.1).param b' t⟩ := fun t => Qn.split.symm.injective (by
      rw [← hg, ← param_circle, hj, param_circle])
    obtain rfl : κ c = c' := congrArg Sigma.fst (h (vtx 0))
    exact ⟨b', fun t => eq_of_heq (Sigma.mk.inj (h t)).2⟩
  choose β hβ using hb
  have hle : ∀ c, (c.1 : ℕ) ≤ (κ c).1 := fun c => by
    have h : Function.Injective fun j => (S (κ c).1).numbering.symm (β c ((S c.1).numbering j)) :=
      (Equiv.injective _).comp (Function.Injective.comp (fun b b' h =>
        (DijkgraafWitten.Fibres.param_eq (s := vtx 0) (t := vtx 0) (hinj c (by
          rw [hβ, hβ, h]))).1) (Equiv.injective _))
    simpa using Fintype.card_le_of_injective _ h
  have heq : ∀ c, (κ c).1 = c.1 := fun c => Fin.ext ((Finset.sum_eq_sum_iff_of_le
    fun c _ => hle c).1 (Equiv.sum_comp (Equiv.ofBijective κ hκ) fun c => (c.1 : ℕ)).symm c
      (Finset.mem_univ c)).symm
  have hσ : ∀ c, ∃ s : Fin (n c.1), κ c = ⟨c.1, s⟩ := fun c => by
    have := heq c
    rcases h : κ c with ⟨t, s⟩
    rw [h] at this
    obtain rfl : t = c.1 := this
    exact ⟨s, rfl⟩
  choose σ hσ using hσ
  obtain rfl : κ = fun c => ⟨c.1, σ c⟩ := funext hσ
  have hG : ∀ c, ∃ G : Homeo (S c.1).toExtendedSurface (S c.1).toExtendedSurface,
      ∀ x, G.toHomeomorph x = g c x := fun c => by
    have := connectedSpace (S c.1)
    have := (DijkgraafWitten.surfTop (S c.1).toExtendedSurface).1
    have := (DijkgraafWitten.surfTop (S c.1).toExtendedSurface).2.1
    have hc : Continuous (g c) := by
      refine (Topology.IsEmbedding.sigmaMk (σ := fun c : QIndex n => (S c.1).carrier)
        (i := ⟨c.1, σ c⟩)).continuous_iff.2 ?_
      refine (Qn.split.continuous.comp (k.toHomeomorph.continuous.comp
        (Qn.split.symm.continuous.comp (continuous_sigmaMk (i := c))))).congr fun x => ?_
      exact (congrArg Qn.split (hg c x)).trans (Qn.split.apply_symm_apply _)
    have hs : Function.Surjective (g c) := fun y => by
      obtain ⟨⟨c₁, x⟩, hx⟩ := Qn.split.symm.surjective
        (k.toHomeomorph.symm (Qn.split.symm ⟨⟨c.1, σ c⟩, y⟩))
      have h := Qn.split.symm.injective ((hg c₁ x).symm.trans (k.toHomeomorph.eq_symm_apply.1 hx))
      obtain rfl := hκ.1 (congrArg Sigma.fst h)
      exact ⟨x, eq_of_heq (Sigma.mk.inj h).2⟩
    let G : (S c.1).carrier ≃ₜ (S c.1).carrier :=
      Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective (g c) ⟨hinj c, hs⟩) hc
    refine ⟨⟨G, fun b => ⟨β c b, hβ c b⟩, ?_, fun x y => ?_⟩, fun x => rfl⟩
    · refine ComplementaryLemmas.PositiveCharts.isOrientationPreserving_of_comp
        (Qn.isSigmaUnionVia.2.2.1 c) (Qn.isSigmaUnionVia.2.2.1 ⟨c.1, σ c⟩)
        (Qn.split.symm.isEmbedding.comp .sigmaMk) ?_ k fun x => (hg c x).symm
      show IsClopen (Set.range (Qn.split.symm ∘ Sigma.mk (⟨c.1, σ c⟩ : QIndex n)))
      rw [Set.range_comp, Qn.split.symm.image_eq_preimage_symm]
      exact isClopen_range_sigmaMk.preimage Qn.split.continuous
    · rw [(S c.1).form_eq_zero]
      rfl
  choose G hG using hG
  exact ⟨σ, G, hκ, fun c x => by rw [hG, hg]⟩

end ComplementaryLemmas.BasicDataFunctor
