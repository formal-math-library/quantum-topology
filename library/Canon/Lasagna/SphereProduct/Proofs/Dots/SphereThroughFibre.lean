/-
A dotted sphere through two new points of the sphere of square zero.
-/
import Canon.Lasagna.SphereProduct.Proofs.Dots.DottedSphere
import Canon.Lemmas.Lasagna.Decomposition.FillingEuler
import Canon.Lemmas.Lasagna.Decomposition.FillingDegree
import Canon.Lemmas.Lasagna.SphereSquare.Dots.TubeSphere

/-!
# A dotted sphere through `{north} × S²`

A small dotted sphere is put round a new point of `{north} × S²`, flat near its two points there.
The filling stays normal, with two more discs through that sphere of opposite signs, and keeps
its bidegree and its class.

## Main results

* `Lasagna.SphereSquare.exists_normal_addDottedSphere`: the new filling.
* `Lasagna.SphereSquare.exists_dots_of_isDot`: the hypothesis of the vanishing argument.
-/

open scoped Manifold ContDiff
open Metric Set Function AlgebraicTopology

noncomputable section

namespace Lasagna.SphereSquare

open CapDiagram

namespace EndData

variable {k₁ k₂ : ℕ} (D : EndData k₁ k₂) {w ε R : ℝ}

/-- The data with two more discs, at `w ± ε / 2`, of opposite signs, and radius `R`. -/
def addPair (hR : D.radius ≤ R) (hε : 0 < ε) (hεw : ε ≤ w) (hwR : 4 * (w + ε + 1) < R)
    (hw : ∀ a, ‖D.fibre a‖ < w - ε) : EndData (k₁ + 2) k₂ where
  __ := D.withRadius hR
  fibre := Fin.append D.fibre fun j => discPlace w ε (![1, -1] j)
  fibreVec := Fin.append D.fibreVec fun j => ((-(![1, -1] j * ε) : ℝ) : ℂ)
  fibreSign := Fin.append D.fibreSign fun j => -![1, -1] j
  fibre_injective := by
    refine Fin.append_injective_iff.2 ⟨D.fibre_injective, fun i j h => ?_, fun a j h => ?_⟩
    · have h' := mul_right_cancel₀ (by positivity : (ε / 2) ≠ 0)
        (Complex.ofReal_injective (add_left_cancel h))
      fin_cases i <;> fin_cases j <;> first | rfl | (norm_num at h')
    · have h1 := hw a
      rw [h, discPlace, ← Complex.ofReal_add, Complex.norm_real, Real.norm_eq_abs] at h1
      have := le_abs_self (w + ![1, -1] j * (ε / 2))
      fin_cases j <;> simp at h1 this <;> linarith
  fibreVec_ne_zero a := by
    refine Fin.addCases (fun a => ?_) (fun j => ?_) a
    · simpa using D.fibreVec_ne_zero a
    · rw [Fin.append_right, Ne, Complex.ofReal_eq_zero]
      fin_cases j <;> simp [hε.ne']
  fibreSign_eq a := by
    refine Fin.addCases (fun a => ?_) (fun j => ?_) a
    · simpa using D.fibreSign_eq a
    · rw [Fin.append_right]
      fin_cases j <;> simp
  fibre_lt a := by
    refine Fin.addCases (fun a => ?_) (fun j => ?_) a
    · rw [Fin.append_left]
      exact (D.withRadius hR).fibre_lt a
    · rw [Fin.append_right]
      have h : ‖discPlace w ε (![1, -1] j)‖ ≤ w + ε := by
        rw [discPlace, ← Complex.ofReal_add, Complex.norm_real, Real.norm_eq_abs, abs_le]
        fin_cases j <;> constructor <;> simp <;> linarith
      show _ < R
      linarith

end EndData

variable {k : Type} [Field k] {A : Theory.{0} k 2}

/-- **A dotted sphere through two new points.**  Given a class of one dot, a normal filling can
be given two more discs through `{north} × S²`, keeping its bidegree and its class. -/
theorem exists_normal_addDottedSphere {x : A.space roundUnknot (0, ((2 : ℕ) : ℤ) - 1)}
    (hx : A.IsDot x) {k₁ k₂ : ℕ} (D : EndData k₁ k₂)
    (F : LabelledFilling A productOrientation (OrientedFramedLink.empty ((𝓡 2).prod (𝓡 2))
      (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)))
    (hF : D.IsNormalFilling F.filling) :
    ∃ (D' : EndData (k₁ + 2) k₂) (F' : LabelledFilling A productOrientation _),
      D'.IsNormalFilling F'.filling ∧ F'.degree = F.degree ∧
        SkeinModule.mk F' = SkeinModule.mk F := by
  have h4 := D.four_lt_radius
  set W₀ : ℝ := (∑ a, ‖D.fibre a‖) + 2
  have hW2 : 2 ≤ W₀ := by
    have : 0 ≤ ∑ a, ‖D.fibre a‖ := Finset.sum_nonneg fun a _ => norm_nonneg _
    linarith
  have hWa : ∀ a, ‖D.fibre a‖ + 2 ≤ W₀ := fun a => by
    have := Finset.single_le_sum (f := fun a => ‖D.fibre a‖) (fun a _ => norm_nonneg _)
      (Finset.mem_univ a)
    linarith
  set ε : ℝ := (4 * (D.radius + W₀))⁻¹ with hεdef
  have hε : 0 < ε := inv_pos.2 (by positivity)
  have hεmul : 4 * (D.radius + W₀) * ε = 1 := mul_inv_cancel₀ (by positivity)
  have hεR : ε < D.radius⁻¹ := inv_strictAnti₀ (by linarith) (by linarith)
  have hε1 : ε ≤ 1 / 24 := by nlinarith
  have hsmall : 2 * ε * (W₀ + 2 * ε) ≤ 1 := by nlinarith
  obtain ⟨σ, b, hσ, hb⟩ := exists_tubeBall (W₀ : ℂ) hε.ne'
  set R : ℝ := D.radius + 8 * (W₀ + 1) + 8 / ε
  have h8 : 0 < 8 / ε := by positivity
  have hDR : D.radius ≤ R := by linarith
  have hR8 : 8 * (W₀ + 1) < R := by linarith
  have hRinv : R⁻¹ < ε / 8 := by
    rw [show ε / 8 = (8 / ε)⁻¹ by rw [inv_div]]
    exact inv_strictAnti₀ h8 (by linarith)
  -- the ball avoids the filling
  have hout : ∀ X ∈ closedBall (0 : Space) 1,
      tubeMap (W₀ : ℂ) ε σ X ∉ plainChart '' {z | ‖z.1‖ ≤ D.radius ∧ ‖z.2‖ ≤ D.radius} :=
    fun X hX => tubeMap_notMem_closedBidisc (by linarith) hε hσ hsmall hεR hX
  have himg : ∀ p ∈ b.image, ∃ X ∈ closedBall (0 : Space) 1, tubeMap (W₀ : ℂ) ε σ X = p := by
    intro p hp
    obtain ⟨X, hX, rfl⟩ := hp
    exact ⟨X, hX, (congrFun hb X).symm⟩
  have hballs : ∀ i, Disjoint b.image (F.filling.ball i).image := fun i =>
    disjoint_left.2 fun p hp hi => by
      obtain ⟨X, hX, rfl⟩ := himg p hp
      obtain ⟨z, hz, he⟩ := hF.image_subset i hi
      exact hout X hX ⟨z, ⟨hz.1.le, hz.2.le⟩, he⟩
  have hsurf : Disjoint b.image F.filling.surface.carrier := disjoint_left.2 fun p hp hS => by
    obtain ⟨X, hX, rfl⟩ := himg p hp
    obtain ⟨h1, h2, -⟩ := tubeCoords_bounds (w := W₀) (by linarith) hε hσ hX
    rcases hF.carrier_diff.subset ⟨hS, hout X hX⟩ with hp' | hp'
    · obtain ⟨a, ⟨ξ, v⟩, ⟨-, hv⟩, he⟩ := mem_iUnion.1 hp'
      have hv' : v = D.fibre a := hv
      have e : v = (tubeCoords (W₀ : ℂ) ε σ X).2 := congrArg Prod.snd (fibreEndChart_injective he)
      rw [← e, hv'] at h2
      linarith [hWa a]
    · obtain ⟨a, ⟨s, v⟩, ⟨hs, -⟩, he⟩ := mem_iUnion.1 hp'
      have hs' : s = D.antidiag a := hs
      have e := cross_eq_of_spherePoint_eq (mk_one_ne_zero _) (one_mk_ne_zero _)
        (congrArg Prod.fst he : spherePoint (s, 1) =
          spherePoint (1, (tubeCoords (W₀ : ℂ) ε σ X).1))
      simp only [one_mul] at e
      have e' : ‖s‖ * ‖(tubeCoords (W₀ : ℂ) ε σ X).1‖ = 1 := by rw [← norm_mul, e, norm_one]
      rw [hs'] at e'
      nlinarith [D.antidiag_lt a, norm_nonneg (D.antidiag a),
        mul_le_mul_of_nonneg_left h1 (norm_nonneg (D.antidiag a))]
  -- the diagram and the filling
  obtain ⟨E, hE, hEc, hEball, hEaxis⟩ := exists_straightCap
  set D₁ : Diagram (fun _ : Fin 1 => roundUnknot) SphereLink.empty :=
    E.reindex (Equiv.ofUnique (Fin 1) Unit) with hD₁
  obtain ⟨F₂, G, hins, hF₂n, hF₂, hS, hGr, hGl⟩ :=
    Filling.exists_addDiagram F.filling D₁ b hballs hsurf
  have hun := hins.2.2
  obtain ⟨hGc, hGf, hGn⟩ := hun
  rw [hF₂n, hS, hb] at hGc hGf hGn
  have hw : ∀ a, ‖D.fibre a‖ < W₀ - ε := fun a => by linarith [hWa a]
  let D' := D.addPair hDR hε (by linarith) (show 4 * (W₀ + ε + 1) < R by linarith) hw
  have hD₀ : (D.withRadius hDR).IsNormalFilling F.filling := hF.withRadius hDR
  have hdiscL : ∀ a, D'.fibreDisc (Fin.castAdd 2 a) = (D.withRadius hDR).fibreDisc a := fun a => by
    simp [EndData.fibreDisc, D', EndData.addPair, EndData.withRadius]
  have hdiscR : ∀ j, D'.fibreDisc (Fin.natAdd k₁ j) =
      {z | ‖z.1‖ < R⁻¹ ∧ z.2 = discPlace W₀ ε (![1, -1] j)} := fun j => by
    simp [EndData.fibreDisc, D', EndData.addPair, EndData.withRadius]
  have hnormal : D'.IsNormalFilling G := by
    refine ⟨fun i => ?_, ?_, fun a => ?_, fun a => ?_,
      fun c z hz => hGf.symm ▸ Or.inl (hD₀.antidiag_frames c z hz),
      fun c z hz => hGn.symm ▸ Or.inl (hD₀.antidiag_normal c z hz)⟩
    · rcases i with j | i
      · rintro _ ⟨p, hp, rfl⟩
        rw [hGl, hb, comp_apply]
        have hXi : (D₁.ball j).toFun p ∈ (E.ball ()).image :=
          mem_image_of_mem (D₁.ball j).toFun hp
        exact tubeMap_capBall_subset (by linarith) hε hσ hsmall hRinv hR8 (by linarith)
          (ball_subset_closedBall (E.image_subset' () hXi)) (hEball _ hXi)
      · rw [hGr]
        exact hD₀.image_subset i
    · show G.surface.carrier \ plainChart '' {z | ‖z.1‖ ≤ R ∧ ‖z.2‖ ≤ R} =
        (⋃ a, fibreEndChart '' D'.fibreDisc a) ∪
          ⋃ c, sectionEndChart '' (D.withRadius hDR).antidiagDisc c
      have hold : F.filling.surface.carrier \ plainChart '' {z | ‖z.1‖ ≤ R ∧ ‖z.2‖ ≤ R} = _ :=
        hD₀.carrier_diff
      rw [hGc, show D₁.surface.carrier = range capDisc from hEc, union_sdiff_distrib, hold,
        tubeMap_image_sphere_diff (by linarith) hε hσ hsmall hRinv hR8 (by linarith),
        union_right_comm]
      refine congrArg₂ (· ∪ ·) ?_ rfl
      ext p
      simp only [mem_union, mem_iUnion]
      constructor
      · rintro (⟨a, ha⟩ | ⟨j, hj⟩)
        · exact ⟨Fin.castAdd 2 a, hdiscL a ▸ ha⟩
        · exact ⟨Fin.natAdd k₁ j, hdiscR j ▸ hj⟩
      · rintro ⟨a, ha⟩
        revert ha
        refine Fin.addCases (fun a ha => Or.inl ⟨a, hdiscL a ▸ ha⟩)
          (fun j hj => Or.inr ⟨j, hdiscR j ▸ hj⟩) a
    · refine Fin.addCases (fun a z hz => ?_) (fun j z hz => ?_) a
      · simp only [D', EndData.addPair, Fin.append_left]
        exact hGf.symm ▸ Or.inl (hD₀.fibre_frames a z (hdiscL a ▸ hz))
      · simp only [D', EndData.addPair, Fin.append_right]
        rw [hdiscR j] at hz
        exact hGf.symm ▸ Or.inr (tubeMap_frames_normal hEaxis hε hRinv j hz.1 hz.2).2
    · refine Fin.addCases (fun a z hz => ?_) (fun j z hz => ?_) a
      · simp only [D', EndData.addPair, Fin.append_left]
        exact hGn.symm ▸ Or.inl (hD₀.fibre_normal a z (hdiscL a ▸ hz))
      · simp only [D', EndData.addPair, Fin.append_right]
        rw [hdiscR j] at hz
        exact hGn.symm ▸ Or.inr (tubeMap_frames_normal hEaxis hε hRinv j hz.1 hz.2).1
  have hcap : (D₁.reindex (Equiv.ofUnique Unit (Fin 1))).IsCap := hE
  let _ := sumOrder (Fin 1) (Fin F.numBalls)
  refine ⟨D', _, ⟨fun i => hnormal.image_subset _, hnormal.carrier_diff, hnormal.fibre_frames,
    hnormal.fibre_normal, hnormal.antidiag_frames, hnormal.antidiag_normal⟩, ?_,
    SkeinModule.mk_addCap hx D₁ hcap F.filling F₂ hF₂ hS G hins F.labelDegree F.label⟩
  rw [degree_ofFilling, LabelledFilling.degree, Surface.degree, Surface.degree,
    Fintype.sum_sum_type, eulerCharacteristic_of_isInsertion D₁ F₂ G
      (by simp [OrientedFramedLink.carrier, OrientedFramedLink.empty]) hins
      (by simp [OrientedFramedLink.carrier, OrientedFramedLink.empty]), hS,
    show D₁.surface.carrier = range capDisc from hEc, eulerCharacteristic_range_capDisc]
  ext <;> simp
  ring

/-- A class of one dot gives the hypothesis on dotted spheres of
`Lasagna.SphereSquare.subsingleton_skeinModule_of_normal`. -/
theorem exists_dots_of_isDot {x : A.space roundUnknot (0, ((2 : ℕ) : ℤ) - 1)} (hx : A.IsDot x)
    (k₁ k₂ : ℕ) (D : EndData k₁ k₂)
    (F : LabelledFilling A productOrientation (OrientedFramedLink.empty ((𝓡 2).prod (𝓡 2))
      (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)))
    (hF : D.IsNormalFilling F.filling) :
    ∃ (D' : EndData (k₁ + 2) k₂) (F' : LabelledFilling A productOrientation _) (c : k),
      c ≠ 0 ∧ D'.IsNormalFilling F'.filling ∧ F'.degree = F.degree ∧
        SkeinModule.mk F' = c • SkeinModule.mk F := by
  obtain ⟨D', F', hn, hd, hm⟩ := exists_normal_addDottedSphere hx D F hF
  exact ⟨D', F', 1, one_ne_zero, hn, hd, hm.trans (one_smul k _).symm⟩

end Lasagna.SphereSquare

end
