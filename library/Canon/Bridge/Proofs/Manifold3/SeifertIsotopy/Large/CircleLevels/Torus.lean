import Canon.Bridge.Proofs.Manifold3.SeifertIsotopy.Large.CircleLevels.Cylinder
import Canon.Other.Proofs.Lemmas.Knot.CompanionTorus.TorusCurve
import Canon.Other.Proofs.Lemmas.Manifold.Circle.Power
import Canon.Other.Proofs.Lemmas.Manifold.Smoothing.IsotopicRegular

/-!
# Isotopy of disjoint essential circles in the torus to levels

Disjoint embedded circles in `S¹ × S¹`, none of them null-homotopic and all with null-homotopic
second coordinate, are carried to levels by one isotopy: a curve homotopic to a power of the
longitude is isotopic to it, which puts one of them at the level `1`, and the others lie in the
open annulus off that level.

## Main results

* `Manifold3.SeifertIsotopy.exists_isIsotopic_torus_level`: one circle.
* `Manifold3.SeifertIsotopy.exists_isIsotopic_torus_levels`: finitely many disjoint circles.
-/

noncomputable section

open Set Function Topology
open scoped unitInterval

namespace Manifold3.SeifertIsotopy

/-- An essential circle in the torus whose second coordinate is null-homotopic is isotopic to the
level `1`. -/
theorem exists_isIsotopic_torus_level (J : C(Circle, Circle × Circle)) (hinj : Injective J)
    (hn : ¬ J.Nullhomotopic) (hs : (ContinuousMap.snd.comp J).Nullhomotopic) :
    ∃ φ : Circle × Circle ≃ₜ Circle × Circle, Canon.IsIsotopicToIdRel ∅ φ ∧
      φ '' range J = univ ×ˢ {1} := by
  obtain ⟨θ₁, n, h₁⟩ := Canon.exists_eq_exp_mul_zpow (ContinuousMap.fst.comp J)
  obtain ⟨θ₂, m, h₂⟩ := Canon.exists_eq_exp_mul_zpow (ContinuousMap.snd.comp J)
  have hm : m = 0 := by
    refine Circle.eq_zero_of_nullhomotopic_zpow
      (f := ⟨fun z => z ^ m, continuous_zpow m⟩) (fun _ => rfl) ?_
    obtain ⟨y, hy⟩ := hs
    refine ⟨y, ContinuousMap.Homotopic.trans ⟨⟨⟨fun x =>
      Circle.exp ((x.1 : ℝ) * θ₂ x.2) * x.2 ^ m, by fun_prop⟩, fun z => ?_, fun z => ?_⟩⟩ hy⟩
    · simp
    · simp [show (J z).2 = _ from h₂ z]
  subst hm
  have hn' : n ≠ 0 := by
    rintro rfl
    refine hn ⟨(1, 1), ⟨⟨⟨fun x => (Circle.exp ((1 - (x.1 : ℝ)) * θ₁ x.2),
      Circle.exp ((1 - (x.1 : ℝ)) * θ₂ x.2)), by fun_prop⟩, fun z => ?_, fun z => ?_⟩⟩⟩
    · exact Prod.ext (by simpa using (h₁ z).symm) (by simpa using (h₂ z).symm)
    · simp
  obtain ⟨-, h, ⟨F, hF, hF0, hF1⟩, hh⟩ :=
    Canon.areAmbientIsotopic_longitude J hinj (θ₂ := θ₂) hn' h₁ fun z =>
      (h₂ z).trans (by simp)
  refine ⟨h, ⟨F, hF, hF0, hF1, fun _ _ hx => absurd hx (notMem_empty _)⟩, hh.trans ?_⟩
  rw [Canon.range_torusCurve_zero_one]
  ext ⟨u, v⟩
  simp

/-- The circle less the point `1`, seen from the line. -/
theorem exists_isOpenEmbedding_real_circle :
    ∃ e : ℝ → Circle, IsOpenEmbedding e ∧ range e = {1}ᶜ := by
  have hpi := Real.pi_pos
  have hbd : ∀ t, Real.pi + 2 * Real.arctan t ∈ Ioo (0 : ℝ) (2 * Real.pi) := fun t =>
    ⟨by linarith [Real.neg_pi_div_two_lt_arctan t], by linarith [Real.arctan_lt_pi_div_two t]⟩
  have harc : IsOpenEmbedding Real.arctan :=
    ⟨Real.arctan_strictMono.isEmbedding_of_ordConnected
      (by rw [Real.range_arctan]; exact ordConnected_Ioo),
      by rw [Real.range_arctan]; exact isOpen_Ioo⟩
  let a : ℝ ≃ₜ ℝ := (Homeomorph.mulLeft₀ 2 two_ne_zero).trans (Homeomorph.addLeft Real.pi)
  have hsmall : ∀ {x y : ℝ}, x ∈ Ioo (0 : ℝ) (2 * Real.pi) → y ∈ Ico (0 : ℝ) (2 * Real.pi) →
      Circle.exp x = Circle.exp y → x = y := fun {x y} hx hy h => by
    obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 h
    have h₁ : (n : ℝ) < 1 := by nlinarith [hx.2, hy.1]
    have h₂ : (-1 : ℝ) < n := by nlinarith [hx.1, hy.2]
    have : n = 0 := by
      have : n < 1 := by exact_mod_cast h₁
      have : -1 < n := by exact_mod_cast h₂
      omega
    simpa [this] using hn
  refine ⟨fun t => Circle.exp (a (Real.arctan t)),
    .of_continuous_injective_isOpenMap (by fun_prop) (fun s t hst => ?_)
      (isLocalHomeomorph_circleExp.isOpenMap.comp (a.isOpenMap.comp harc.isOpenMap)),
    ext fun z => ⟨?_, fun hz => ?_⟩⟩
  · have := hsmall (hbd s) (Ioo_subset_Ico_self (hbd t)) hst
    exact Real.arctan_strictMono.injective (by linarith)
  · rintro ⟨t, rfl⟩ h
    exact (hbd t).1.ne' (hsmall (hbd t) ⟨le_rfl, by linarith⟩ (h.trans Circle.exp_zero.symm))
  · obtain ⟨θ, hθ, hθz⟩ : ∃ θ ∈ Ioo (0 : ℝ) (2 * Real.pi), Circle.exp θ = z := by
      rcases lt_trichotomy (Complex.arg z) 0 with h | h | h
      · exact ⟨Complex.arg z + 2 * Real.pi,
          ⟨by linarith [Complex.neg_pi_lt_arg (z : ℂ)], by linarith⟩,
          by rw [Circle.exp_add, Circle.exp_two_pi, mul_one, Circle.exp_arg]⟩
      · exact absurd ((Circle.exp_arg z).symm.trans (by rw [h, Circle.exp_zero])) hz
      · exact ⟨Complex.arg z, ⟨h, by linarith [Complex.arg_le_pi (z : ℂ)]⟩, Circle.exp_arg z⟩
    refine ⟨Real.tan ((θ - Real.pi) / 2), ?_⟩
    show Circle.exp (Real.pi + 2 * Real.arctan _) = z
    rw [Real.arctan_tan (by linarith [hθ.1]) (by linarith [hθ.2])]
    ring_nf
    exact hθz

/-- Disjoint essential circles in the torus with null-homotopic second coordinate are isotopic
to levels. -/
theorem exists_isIsotopic_torus_levels {ι : Type*} (s : Finset ι)
    (J : ι → C(Circle, Circle × Circle)) (hinj : ∀ i ∈ s, Injective (J i))
    (hn : ∀ i ∈ s, ¬ (J i).Nullhomotopic)
    (hs : ∀ i ∈ s, (ContinuousMap.snd.comp (J i)).Nullhomotopic)
    (hd : (s : Set ι).Pairwise fun i j => Disjoint (range (J i)) (range (J j))) :
    ∃ φ : Circle × Circle ≃ₜ Circle × Circle, Canon.IsIsotopicToIdRel ∅ φ ∧
      ∃ c : ι → Circle, ∀ i ∈ s, φ '' range (J i) = univ ×ˢ {c i} := by
  classical
  rcases s.eq_empty_or_nonempty with rfl | ⟨i₀, hi₀⟩
  · exact ⟨Homeomorph.refl _, Canon.isIsotopicToIdRel_refl _, fun _ => 1, by simp⟩
  obtain ⟨φ, hφ, hφJ⟩ :=
    exists_isIsotopic_torus_level (J i₀) (hinj i₀ hi₀) (hn i₀ hi₀) (hs i₀ hi₀)
  obtain ⟨e, he, her⟩ := exists_isOpenEmbedding_real_circle
  let E : Circle × ℝ → Circle × Circle := Prod.map id e
  have hE : IsOpenEmbedding E := IsOpenEmbedding.id.prodMap he
  have hEr : range E = (univ ×ˢ {(1 : Circle)})ᶜ := by
    rw [range_prodMap, range_id, her]
    ext x; simp
  have hmem : ∀ i ∈ s.erase i₀, ∀ u, φ (J i u) ∈ range E := fun i hi u => by
    rw [hEr, ← hφJ, mem_compl_iff, φ.injective.mem_set_image]
    exact disjoint_left.1 (hd (Finset.mem_of_mem_erase hi) hi₀ (Finset.ne_of_mem_erase hi))
      (mem_range_self u)
  let K : ι → C(Circle, Circle × ℝ) := fun i => if h : ∀ u, φ (J i u) ∈ range E then
    ⟨fun u => hE.isEmbedding.toHomeomorph.symm ⟨_, h u⟩, by fun_prop⟩ else Canon.circleAtLevel 0
  have hK : ∀ i ∈ s.erase i₀, ∀ u, E (K i u) = φ (J i u) := fun i hi u => by
    simp only [K, dif_pos (hmem i hi)]
    exact congrArg Subtype.val (hE.isEmbedding.toHomeomorph.apply_symm_apply ⟨_, hmem i hi u⟩)
  have hKr : ∀ i ∈ s.erase i₀, φ '' range (J i) = E '' range (K i) := fun i hi => by
    rw [← range_comp, ← range_comp]
    exact congrArg range (funext fun u => (hK i hi u).symm)
  obtain ⟨R, hR⟩ := ((s.erase i₀).finite_toSet.isCompact_biUnion fun i _ =>
    isCompact_range (f := fun u => (K i u).2) (by fun_prop)).isBounded.subset_closedBall 0
  have hKR : ∀ i ∈ s.erase i₀, ∀ u, (K i u).2 ∈ Ioo (-(|R| + 1)) (|R| + 1) := fun i hi u => by
    have h := hR (mem_biUnion (t := fun j => range fun u => (K j u).2) hi (mem_range_self u))
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_le] at h
    constructor <;> linarith [le_abs_self R]
  obtain ⟨ψ, hψ, c, hc⟩ := exists_isIsotopicToIdRel_levels
    (lo := -(|R| + 1)) (hi := |R| + 1) (by linarith [abs_nonneg R]) (s.erase i₀) K
    (fun i hi u v h => hinj i (Finset.mem_of_mem_erase hi) (φ.injective (by
      rw [← hK i hi, ← hK i hi, h]))) hKR
    (fun i hi h => hn i (Finset.mem_of_mem_erase hi) (by
      have := (h.comp_right ⟨E, hE.continuous⟩).comp_right
        (φ.symm : C(Circle × Circle, Circle × Circle))
      convert this using 1
      ext u : 1
      simp [hK i hi u]))
    (fun i hi j hj hij => (disjoint_image_iff hE.injective).1 (by
      rw [← hKr i hi, ← hKr j hj, disjoint_image_iff φ.injective]
      exact hd (Finset.mem_of_mem_erase hi) (Finset.mem_of_mem_erase hj) hij))
  obtain ⟨T, hT, hTE, hTout⟩ := hψ.exists_extend hE
    (D := univ ×ˢ Icc (-(|R| + 1)) (|R| + 1)) (isCompact_univ.prod isCompact_Icc)
    (compl_subset_compl.2 (prod_mono Subset.rfl Ioo_subset_Icc_self))
  refine ⟨φ.trans T, hφ.trans (hT.mono (empty_subset _)),
    fun i => if i = i₀ then 1 else e (c i), fun i hi => ?_⟩
  rw [show ⇑(φ.trans T) = T ∘ φ from rfl, image_comp]
  dsimp only
  split_ifs with h
  · subst h
    rw [hφJ]
    refine (image_congr fun y hy => hTout y ?_).trans (image_id _)
    exact fun h => (hEr ▸ image_subset_range E _ h) hy
  · have hi' : i ∈ s.erase i₀ := Finset.mem_erase.2 ⟨h, hi⟩
    rw [hKr i hi', ← image_comp, show T ∘ E = E ∘ ψ from funext hTE, image_comp, (hc i hi').2,
      prodMap_image_prod, image_id, image_singleton]

end Manifold3.SeifertIsotopy
