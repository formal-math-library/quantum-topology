/-
Tests for Heegaard Floer homology over the integers.
-/
import Canon.HeegaardFloer.IntegralHomology
import Canon.HeegaardFloer.Holomorphic.AnalyticDiagram.Sanity
import Canon.HeegaardFloer.Holomorphic.Flavour.Sanity
import Canon.Lemmas.FloerAnalysis.Naturality.TorusNeck
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Assembly.Diagram
import Canon.Lemmas.HeegaardFloer.GenusZeroDiagram
import Canon.Lemmas.HeegaardFloer.PointOrientation
import Canon.Lemmas.HeegaardFloer.PolynomialHomology
import Canon.Models.FurtherTheory.OrientationSystems.SphereCircleHomology

/-!
# Tests for Heegaard Floer homology over the integers

* In the plane, with the real axis and the punctured circle, the bigon is counted at its
  multiplicity at the basepoint with its sign: the differential sends `[-1, i]` to `±[1, i - n]`.
  With the basepoint off it, a sign `±1` leaves nothing and a weight `2` leaves `2`-torsion;
  with the basepoint inside, `HF⁺` has a class killed by `U`.
* The 3-sphere, from the diagram of genus one and from that of genus zero: hat is `ℤ`, `-` is
  free of rank one over `ℤ[U]`, and every flavour has one copy of `ℤ` on each of its levels.
* Changing the signs by `σ(x)σ(y)`, as between equivalent systems, gives isomorphic homology.
* Modulo two the signed count is that of `HF` over the field with two elements, the hat complex
  is the signed complex of the classes avoiding the basepoint, so the hat group is its homology,
  `-` is a subcomplex of `∞` with quotient `+`, and `U` is a chain map: the exact
  triangle of `U` and Lemma 4.6 of the source hold over `ℤ[U]`.
* On the diagram of genus one of the 3-sphere the constant class is the only one from the
  generator to itself and it is periodic, so the default of genus one adds nothing there, and all
  systems of orientations are equivalent.
* Multiplying a system by `σ(x)σ(y)` gives an equivalent one with isomorphic homology.
* Equivalence of orientations is an equivalence relation and is weaker on fewer generators; the
  signs one and minus one do not agree.
* In positive genus two systems differ over each class by one sign, the opposites of the signs of a
  system are no system, a complete set of paths determines a system, there are `2 ^ b` systems up to
  equivalence, and equivalent systems have isomorphic homology in every flavour.
* On a diagram of `S² × S¹` whose two generators are joined by two bigons all signs over the bigons
  occur, and two systems are equivalent when they differ by one sign over both; the hat group is
  `ℤ²` for the systems of one class and `ℤ/2` for those of the other.
-/

namespace HeegaardFloer

namespace IntegralHomologySanity

open scoped Manifold ContDiff
open Set AnalyticDiagramSanity

section Bigon

open PlaneModel Complex AnalyticDiagram.integralHomology

variable (z : ℂ)

/-- The real axis, as a family of one curve. -/
abbrev axisFamily : Fin 1 → Set ℂ := fun _ => {w : ℂ | w.im = 0}

/-- The punctured circle, as a family of one curve. -/
abbrev circleFamily : Fin 1 → Set ℂ := fun _ => {w : ℂ | ‖w‖ = 1 ∧ w ≠ -I}

/-- The two generators of the model in the plane. -/
abbrev PlaneGen : Type :=
  ↥(torus.model (fun p : Fin 1 → ℂ => p) axisFamily ∩
    torus.model (fun p : Fin 1 → ℂ => p) circleFamily)

/-- Signs of the orbits of disks of the model in the plane. -/
abbrev PlaneSigns : Type :=
  ∀ x y : PlaneGen, WhitneyClass (torus.model (fun p : Fin 1 → ℂ => p) axisFamily)
    (torus.model (fun p : Fin 1 → ℂ => p) circleFamily) (x : Fin 1 → ℂ) y →
      Set C(Metric.closedBall (0 : ℂ) 1, Fin 1 → ℂ) → ℤ

/-- The bigon is counted at its multiplicity at the basepoint and only there. -/
theorem isCounted_bigonClass_iff {m : ℤ}
    (hz : ∀ k, HasClassMultiplicity (fun p : Fin 1 → ℂ => p) axisFamily circleFamily z bigonClass k
      ↔ k = m) (n : ℤ) :
    IsCounted (fun p : Fin 1 → ℂ => p) axisFamily circleFamily z bigonClass n ↔ n = m := by
  refine ⟨fun h => ((h.2 m).1 ((hz m).2 rfl)).symm, ?_⟩
  rintro rfl
  exact ⟨hasClassMaslovIndex_bigon_iff bigonClass, hz⟩

/-- A point inside the bigon: it is counted at one and at nothing else. -/
theorem isCounted_bigonClass_inside (n : ℤ) :
    IsCounted (fun p : Fin 1 → ℂ => p) axisFamily circleFamily (I / 2) bigonClass n ↔ n = 1 :=
  isCounted_bigonClass_iff _
    (fun _ => hasClassMultiplicity_bigonClass_iff_of_im_pos (by norm_num) (by norm_num)) n

/-- A class from a point to itself has index zero and is never counted. -/
theorem not_isCounted_same (x : ℂ)
    (φ : WhitneyClass realAxisTorus puncturedCircleTorus (fun _ => x) (fun _ => x)) (n : ℤ) :
    ¬ IsCounted (fun p : Fin 1 → ℂ => p) axisFamily circleFamily z φ n := fun h =>
  one_ne_zero ((hasClassMaslovIndex_same_iff x φ 1).1 ((h.1 1).2 rfl))

/-- The count from `-1` to `1` is the sign of the orbit of the bigon, at its multiplicity. -/
theorem count_bigon {m : ℤ} (hm : 0 ≤ m)
    (hz : ∀ k, HasClassMultiplicity (fun p : Fin 1 → ℂ => p) axisFamily circleFamily z bigonClass k
      ↔ k = m) (w : PlaneSigns) (n : ℤ) :
    count (fun p : Fin 1 → ℂ => p) axisFamily circleFamily z standardStructure
        (genMinus : Fin 1 → ℂ) (genPlus : Fin 1 → ℂ) (w genMinus genPlus) n =
      if n = m then w genMinus genPlus bigonClass {V | IsTranslate (planeDisk bigonDisk) V}
      else 0 := by
  unfold count
  by_cases hn : n < 0
  · rw [if_pos hn, if_neg (by omega)]
  rw [if_neg hn]
  refine (finsum_eq_single _ bigonClass fun φ hφ => ?_).trans ?_
  · split_ifs
    · have e : unparametrizedModuli 𝓘(ℝ, Fin 1 → ℂ) standardStructure
          (torus.model (fun p : Fin 1 → ℂ => p) axisFamily)
          (torus.model (fun p : Fin 1 → ℂ => p) circleFamily) (genMinus : Fin 1 → ℂ)
          (genPlus : Fin 1 → ℂ) φ = ∅ := unparametrizedModuli_eq_empty_of_ne_bigonClass hφ
      rw [e]
      exact finsum_mem_empty
    · rfl
  · have e : unparametrizedModuli 𝓘(ℝ, Fin 1 → ℂ) standardStructure
        (torus.model (fun p : Fin 1 → ℂ => p) axisFamily)
        (torus.model (fun p : Fin 1 → ℂ => p) circleFamily) (genMinus : Fin 1 → ℂ)
        (genPlus : Fin 1 → ℂ) bigonClass = {{V | IsTranslate (planeDisk bigonDisk) V}} :=
      unparametrizedModuli_bigonClass
    rw [e, finsum_mem_singleton]
    by_cases h : n = m
    · rw [if_pos h, if_pos ((isCounted_bigonClass_iff z hz n).2 h)]
    · rw [if_neg h, if_neg fun hc => h ((isCounted_bigonClass_iff z hz n).1 hc)]

/-- Nothing is counted from `1` to `-1`, where there is no disk. -/
theorem count_reversed (w : PlaneSigns) (n : ℤ) :
    count (fun p : Fin 1 → ℂ => p) axisFamily circleFamily z standardStructure
      (genPlus : Fin 1 → ℂ) (genMinus : Fin 1 → ℂ) (w genPlus genMinus) n = 0 := by
  unfold count
  split_ifs
  · rfl
  refine finsum_eq_zero_of_forall_eq_zero fun φ => ?_
  split_ifs
  · have e : unparametrizedModuli 𝓘(ℝ, Fin 1 → ℂ) standardStructure
        (torus.model (fun p : Fin 1 → ℂ => p) axisFamily)
        (torus.model (fun p : Fin 1 → ℂ => p) circleFamily) (genPlus : Fin 1 → ℂ)
        (genMinus : Fin 1 → ℂ) φ = ∅ := unparametrizedModuli_reversed_eq_empty φ
    rw [e]
    exact finsum_mem_empty
  · rfl

/-- Nothing is counted from a generator to itself. -/
theorem count_same (x : PlaneGen) (w : PlaneSigns) (n : ℤ) :
    count (fun p : Fin 1 → ℂ => p) axisFamily circleFamily z standardStructure
      (x : Fin 1 → ℂ) (x : Fin 1 → ℂ) (w x x) n = 0 := by
  unfold count
  split_ifs
  · rfl
  refine finsum_eq_zero_of_forall_eq_zero fun φ => ?_
  rw [if_neg]
  rcases eq_genMinus_or_eq_genPlus x with rfl | rfl <;> exact not_isCounted_same z _ φ n

/-- Values of the count: a negative sign stays negative, and the bigon counts at multiplicity
zero when the basepoint is off it. -/
theorem count_bigon_values :
    count (fun p : Fin 1 → ℂ => p) axisFamily circleFamily (I / 2) standardStructure
        (genMinus : Fin 1 → ℂ) (genPlus : Fin 1 → ℂ) (fun _ _ => -3) 1 = -3 ∧
      count (fun p : Fin 1 → ℂ => p) axisFamily circleFamily (2 * I) standardStructure
        (genMinus : Fin 1 → ℂ) (genPlus : Fin 1 → ℂ) (fun _ _ => 5) 0 = 5 :=
  ⟨(count_bigon (I / 2) zero_le_one
      (fun _ => hasClassMultiplicity_bigonClass_iff_of_im_pos (by norm_num) (by norm_num))
      (fun _ _ _ _ => -3) 1).trans (if_pos rfl),
    (count_bigon (2 * I) le_rfl
      (fun _ => hasClassMultiplicity_bigonClass_iff_of_off (Or.inr (by norm_num)))
      (fun _ _ _ _ => 5) 0).trans (if_pos rfl)⟩

/-- The differential sends `[-1, i]` to the sign of the bigon times `[1, i - m]`, for `m` its
multiplicity at the basepoint, and kills every `[1, i]`. -/
theorem differential_bigon {m : ℤ} (hm : 0 ≤ m)
    (hz : ∀ k, HasClassMultiplicity (fun p : Fin 1 → ℂ => p) axisFamily circleFamily z bigonClass k
      ↔ k = m) (w : PlaneSigns) (L : Set ℤ) (i j : L) (hj : (j : ℤ) = i - m) :
    differential (fun p : Fin 1 → ℂ => p) axisFamily circleFamily z standardStructure w L Set.univ
        (Finsupp.single (⟨genMinus, trivial⟩, i) 1) =
      Finsupp.single (⟨genPlus, trivial⟩, j)
        (w genMinus genPlus bigonClass {V | IsTranslate (planeDisk bigonDisk) V}) ∧
    differential (fun p : Fin 1 → ℂ => p) axisFamily circleFamily z standardStructure w L Set.univ
        (Finsupp.single (⟨genPlus, trivial⟩, i) 1) = 0 := by
  constructor
  · refine (FloerAnalysis.levelDifferential_single_of_forall _ _
      (⟨genPlus, trivial⟩ : ↥(Set.univ : Set PlaneGen)) i j 1 fun p hp => ?_).trans ?_
    · obtain ⟨⟨y, hy⟩, k⟩ := p
      rcases eq_genMinus_or_eq_genPlus y with rfl | rfl
      · exact count_same z genMinus w _
      · refine (count_bigon z hm hz w _).trans (if_neg fun e => hp ?_)
        have e' : (i : ℤ) - k = m := e
        exact Prod.ext rfl (Subtype.ext (show (k : ℤ) = j by omega))
    · rw [one_mul]
      exact congrArg (Finsupp.single _) ((count_bigon z hm hz w _).trans (if_pos (by omega)))
  · refine FloerAnalysis.levelDifferential_single_of_forall_eq_zero _ _ i 1 fun p => ?_
    obtain ⟨⟨y, hy⟩, k⟩ := p
    rcases eq_genMinus_or_eq_genPlus y with rfl | rfl
    · exact count_reversed z w _
    · exact count_same z genPlus w _

/-- A value: on all levels, a bigon of sign `-1` through the basepoint takes `[-1, 0]` to
`-[1, -1]`, and nothing leaves `[1, 0]`. -/
theorem differential_bigon_value :
    differential (fun p : Fin 1 → ℂ => p) axisFamily circleFamily (I / 2) standardStructure
        (fun _ _ _ _ => -1) Flavour.infinity.levels Set.univ
        (Finsupp.single (⟨genMinus, trivial⟩, ⟨0, trivial⟩) 1) =
      Finsupp.single (⟨genPlus, trivial⟩, ⟨-1, trivial⟩) (-1) ∧
    differential (fun p : Fin 1 → ℂ => p) axisFamily circleFamily (I / 2) standardStructure
        (fun _ _ _ _ => -1) Flavour.infinity.levels Set.univ
        (Finsupp.single (⟨genPlus, trivial⟩, ⟨0, trivial⟩) 1) = 0 :=
  differential_bigon (I / 2) zero_le_one
    (fun _ => hasClassMultiplicity_bigonClass_iff_of_im_pos (by norm_num) (by norm_num))
    (fun _ _ _ _ => -1) _ _ _ (by norm_num)

/-- A rescaling of the generators by signs gives isomorphic homology of levels. -/
theorem levelHomology_gauge {G : Type*} {L : Set ℤ} (c c' : G → G → ℤ → ℤ) (σ : G → ℤˣ)
    (h : ∀ x y n, c' x y n = σ x * σ y * c x y n) :
    Nonempty (levelHomology c L ≃ₗ[Polynomial ℤ] levelHomology c' L) := by
  classical
  let e₀ : Module.End ℤ (G × L →₀ ℤ) :=
    Finsupp.linearCombination ℤ fun p => Finsupp.single p (σ p.1 : ℤ)
  have he : ∀ v p, e₀ v p = σ p.1 * v p := fun v p => by
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => simp [ha, hb, mul_add]
    | single a r =>
      by_cases hap : a = p
      · subst hap; simp [e₀, mul_comm]
      · simp [e₀, Finsupp.single_eq_of_ne' hap]
  have hinv : ∀ v, e₀ (e₀ v) = v := fun v => Finsupp.ext fun p => by
    rw [he, he, ← mul_assoc, Int.units_coe_mul_self, one_mul]
  let e : (G × L →₀ ℤ) ≃ₗ[ℤ] (G × L →₀ ℤ) := LinearEquiv.ofLinearMap e₀ e₀
    (LinearMap.ext hinv) (LinearMap.ext hinv)
  have hs : ∀ p r, e₀ (Finsupp.single p r) = Finsupp.single p (σ p.1 * r) := fun p r => by
    simp [e₀, mul_comm]
  refine FloerAnalysis.nonempty_polynomialHomology_equiv e
    (fun v => LinearMap.congr_fun (f := e₀ ∘ₗ lowerLevel ℤ G L) (g := lowerLevel ℤ G L ∘ₗ e₀)
      (Finsupp.lhom_ext fun p r => ?_) v)
    (fun v => LinearMap.congr_fun (f := e₀ ∘ₗ levelDifferential c L)
      (g := levelDifferential c' L ∘ₗ e₀) (Finsupp.lhom_ext fun p r => ?_) v)
  · simp only [LinearMap.comp_apply, lowerLevel, Finsupp.linearCombination_single, hs, map_smul]
    by_cases hp : (p.2 : ℤ) - 1 ∈ L
    · rw [dif_pos hp, hs]
      simp [mul_comm]
    · simp [dif_neg hp]
  · simp only [LinearMap.comp_apply, levelDifferential, Finsupp.linearCombination_single, hs,
      map_smul]
    rw [show (e₀ (∑ᶠ p', Finsupp.single p' (c p.1 p'.1 ((p.2 : ℤ) - p'.2)))) =
        ∑ᶠ p', e₀ (Finsupp.single p' (c p.1 p'.1 ((p.2 : ℤ) - p'.2))) from
      e.toAddEquiv.toAddMonoidHom.map_finsum_of_injective e.injective _, smul_finsum, smul_finsum]
    refine finsum_congr fun p' => ?_
    rw [hs, h, Finsupp.smul_single, Finsupp.smul_single]
    congr 1
    have := Int.units_coe_mul_self (σ p.1)
    simp only [smul_eq_mul]
    linear_combination (-(σ p'.1 : ℤ) * c p.1 p'.1 ((p.2 : ℤ) - p'.2) * r) * this

/-- The signs `±1` of the bigon give the homology of an unsigned arrow. -/
theorem model_bigon_sign {m : ℤ} (hm : 0 ≤ m)
    (hz : ∀ k, HasClassMultiplicity (fun p : Fin 1 → ℂ => p) axisFamily circleFamily z bigonClass k
      ↔ k = m) (ε : ℤˣ) (f : Flavour) :
    ∃ c : ↥(Set.univ : Set PlaneGen) → ↥(Set.univ : Set PlaneGen) → ℤ → ℤ,
      FlavourSanity.IsArrow c ⟨genMinus, trivial⟩ ⟨genPlus, trivial⟩ m ∧
      c ⟨genMinus, trivial⟩ ⟨genPlus, trivial⟩ m = 1 ∧
      Nonempty (levelHomology c f.levels ≃ₗ[Polynomial ℤ]
        model (fun p : Fin 1 → ℂ => p) axisFamily circleFamily z standardStructure
          (fun _ _ _ _ => (ε : ℤ)) f Set.univ) := by
  classical
  let one : PlaneSigns := fun _ _ _ _ => 1
  let w : PlaneSigns := fun _ _ _ _ => (ε : ℤ)
  let c : ↥(Set.univ : Set PlaneGen) → ↥(Set.univ : Set PlaneGen) → ℤ → ℤ := fun x y =>
    count (fun p : Fin 1 → ℂ => p) axisFamily circleFamily z standardStructure
      (x.1 : Fin 1 → ℂ) (y.1 : Fin 1 → ℂ) (one x.1 y.1)
  refine ⟨c, ?_, (count_bigon z hm hz one m).trans (if_pos rfl),
    levelHomology_gauge c _ (fun x => if x.1 = genMinus then ε else 1) fun x y n => ?_⟩
  · rintro ⟨u, hu⟩ ⟨v, hv⟩ k hne
    rcases eq_genMinus_or_eq_genPlus u with rfl | rfl <;>
      rcases eq_genMinus_or_eq_genPlus v with rfl | rfl
    · exact absurd (count_same z genMinus one k) hne
    · refine ⟨rfl, rfl, ?_⟩
      by_contra hk
      exact hne ((count_bigon z hm hz one k).trans (if_neg hk))
    · exact absurd (count_reversed z one k) hne
    · exact absurd (count_same z genPlus one k) hne
  · obtain ⟨u, hu⟩ := x
    obtain ⟨v, hv⟩ := y
    rcases eq_genMinus_or_eq_genPlus u with rfl | rfl <;>
      rcases eq_genMinus_or_eq_genPlus v with rfl | rfl
    · rw [show c ⟨genMinus, hu⟩ ⟨genMinus, hv⟩ n = 0 from count_same z genMinus one n, mul_zero]
      exact count_same z genMinus w n
    · refine (count_bigon z hm hz w n).trans ?_
      rw [show c ⟨genMinus, hu⟩ ⟨genPlus, hv⟩ n = _ from count_bigon z hm hz one n]
      simp only [if_pos, if_neg genMinus_ne_genPlus.symm, w, one]
      split_ifs <;> simp
    · rw [show c ⟨genPlus, hu⟩ ⟨genMinus, hv⟩ n = 0 from count_reversed z one n, mul_zero]
      exact count_reversed z w n
    · rw [show c ⟨genPlus, hu⟩ ⟨genPlus, hv⟩ n = 0 from count_same z genPlus one n, mul_zero]
      exact count_same z genPlus w n

/-- Over the integers a bigon of sign `1` or `-1` off the basepoint leaves nothing in any
flavour. -/
theorem model_bigon_off (hz : ‖z‖ < 1 ∧ z.im < 0 ∨ 1 < ‖z‖ ∧ z.im ≠ 0) (ε : ℤˣ)
    (f : Flavour) :
    Subsingleton (model (fun p : Fin 1 → ℂ => p) axisFamily circleFamily z standardStructure
      (fun _ _ _ _ => (ε : ℤ)) f Set.univ) := by
  obtain ⟨c, hA, hc, ⟨e⟩⟩ := model_bigon_sign z le_rfl
    (fun _ => hasClassMultiplicity_bigonClass_iff_of_off hz) ε f
  have := FlavourSanity.arrow_zero hA hc (fun e => genMinus_ne_genPlus (congrArg Subtype.val e))
    (fun u => (eq_genMinus_or_eq_genPlus u.1).imp (fun e => Subtype.ext e) fun e => Subtype.ext e) f
  exact e.symm.toEquiv.subsingleton

/-- With the basepoint in the bigon, a sign `1` or `-1` leaves a class of `HF⁺` killed by `U`. -/
theorem model_bigon_inside (hn : ‖z‖ < 1) (him : 0 < z.im) (ε : ℤˣ) :
    ∃ v : model (fun p : Fin 1 → ℂ => p) axisFamily circleFamily z standardStructure
      (fun _ _ _ _ => (ε : ℤ)) Flavour.plus Set.univ,
      v ≠ 0 ∧ (Polynomial.X : Polynomial ℤ) • v = 0 := by
  obtain ⟨c, hA, hc, ⟨e⟩⟩ := model_bigon_sign z zero_le_one
    (fun _ => hasClassMultiplicity_bigonClass_iff_of_im_pos hn him) ε .plus
  obtain ⟨v, hv, hX⟩ :=
    (FlavourSanity.plus_arrow_one hA hc fun e => genMinus_ne_genPlus (congrArg Subtype.val e)).1
  exact ⟨e v, fun h => hv (e.map_eq_zero_iff.1 h), by rw [← map_smul, hX, map_zero]⟩

/-- Two disks counted with one sign leave torsion: with the weight `2` off the basepoint some
class of the hat flavour is not zero and twice it is zero. -/
theorem model_bigon_torsion (hz : ‖z‖ < 1 ∧ z.im < 0 ∨ 1 < ‖z‖ ∧ z.im ≠ 0) :
    ∃ v : model (fun p : Fin 1 → ℂ => p) axisFamily circleFamily z standardStructure
      (fun _ _ _ _ => 2) Flavour.hat Set.univ, v ≠ 0 ∧ v + v = 0 := by
  classical
  have hm := fun k => hasClassMultiplicity_bigonClass_iff_of_off (n := k) hz
  let w : PlaneSigns := fun _ _ _ _ => 2
  let δ := differential (fun p : Fin 1 → ℂ => p) axisFamily circleFamily z standardStructure w
    Flavour.hat.levels Set.univ
  have h : Commute (lowerLevel ℤ ↥(Set.univ : Set PlaneGen) Flavour.hat.levels) δ := by
    rw [FlavourSanity.lowerLevel_hat]
    exact Commute.zero_left _
  let i : Flavour.hat.levels := ⟨0, rfl⟩
  have hd := differential_bigon z le_rfl hm w Flavour.hat.levels i i (sub_zero _).symm
  let v₀ : ↥(Set.univ : Set PlaneGen) × Flavour.hat.levels →₀ ℤ :=
    Finsupp.single (⟨genPlus, trivial⟩, i) 1
  have hv₀ : δ v₀ = 0 := hd.2
  have hv₂ : δ (v₀ + v₀) = 0 := by rw [map_add, hv₀, add_zero]
  refine ⟨PolynomialHomology.cycleClass h v₀ hv₀, fun hv => ?_, ?_⟩
  · obtain ⟨u, hu⟩ := (PolynomialHomology.cycleClass_eq_zero h).1 hv
    have even : ∀ u, (2 : ℤ) ∣ δ u (⟨genPlus, trivial⟩, i) := fun u => by
      induction u using Finsupp.induction_linear with
      | zero => simp
      | add a b ha hb => rw [map_add]; exact dvd_add ha hb
      | single p r =>
        obtain ⟨⟨x, _⟩, k⟩ := p
        obtain rfl : k = i := Subtype.ext k.2
        have hs : ∀ q : ↥(Set.univ : Set PlaneGen) × Flavour.hat.levels,
            Finsupp.single q r = r • Finsupp.single q (1 : ℤ) := fun q => by simp
        rw [hs, map_smul]
        rcases eq_genMinus_or_eq_genPlus x with rfl | rfl
        · rw [show δ (Finsupp.single (⟨genMinus, trivial⟩, i) 1) = _ from hd.1,
            Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul]
          exact dvd_mul_left _ _
        · rw [show δ (Finsupp.single (⟨genPlus, trivial⟩, i) 1) = 0 from hd.2]
          simp
    have := hu ▸ even u
    simp only [v₀, Finsupp.single_eq_same] at this
    omega
  · have e : PolynomialHomology.cycleClass h v₀ hv₀ + PolynomialHomology.cycleClass h v₀ hv₀ =
        PolynomialHomology.cycleClass h (v₀ + v₀) hv₂ :=
      congrArg Submodule.Quotient.mk (Subtype.ext (map_add _ _ _).symm)
    refine e.trans ((PolynomialHomology.cycleClass_eq_zero h).2 ⟨_, hd.1.trans ?_⟩)
    rw [← Finsupp.single_add]
    rfl

end Bigon

section ThreeSphere

open AnalyticDiagram.integralHomology

/-- If no class has index one, nothing is counted. -/
theorem count_eq_zero_of_index {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {d : ℕ}
    {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
    [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {q : (Fin d → S) → X} {a b : Fin d → Set S} {z : S}
    {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {x y : X}
    {w : WhitneyClass (torus.model q a) (torus.model q b) x y →
      Set C(Metric.closedBall (0 : ℂ) 1, X) → ℤ}
    (h : ∀ φ, ¬ HasClassMaslovIndex q a b (x := x) (y := y) φ 1) (n : ℤ) :
    count q a b z J x y w n = 0 := by
  unfold count
  split_ifs
  · rfl
  exact finsum_eq_zero_of_forall_eq_zero fun φ => if_neg fun hc => h φ ((hc.1 1).2 rfl)

/-- Value (the 3-sphere, genus one): for every system of orientations and every path, each
flavour has one copy of `ℤ` on each of its levels, moved down by `U` and killed below the lowest
level; so hat is `ℤ`, and `-` is free of rank one over `ℤ[U]`. -/
theorem exists_integralHomology_sphere :
    ∃ D : AnalyticDiagram (Manifold.sphereOrientation 3), D.genus = 1 ∧
      ∀ (or : D.Orientations) (J : D.StructurePath),
        (∀ f : Flavour, ∃ Φ : D.integralHomology or J f Set.univ ≃+ (f.levels →₀ ℤ),
          ∀ v (i : f.levels),
            (∀ h : (i : ℤ) + 1 ∈ f.levels,
              Φ ((Polynomial.X : Polynomial ℤ) • v) i = Φ v ⟨(i : ℤ) + 1, h⟩) ∧
            ((i : ℤ) + 1 ∉ f.levels → Φ ((Polynomial.X : Polynomial ℤ) • v) i = 0)) ∧
        Nonempty (D.integralHomology or J .hat Set.univ ≃+ ℤ) ∧
        Nonempty (D.integralHomology or J .minus Set.univ ≃ₗ[Polynomial ℤ] Polynomial ℤ) := by
  obtain ⟨ι, -, -, -, hι, -⟩ := exists_isComplexHeegaardDiagram_clifford
  refine ⟨cliffordDiagram hι, rfl, fun or J => ?_⟩
  obtain ⟨u⟩ := nonempty_unique_generator hι
  let _ : Unique ↥(Set.univ : Set (cliffordDiagram hι).Generator) :=
    { default := ⟨u.default, trivial⟩, uniq := fun x => Subtype.ext (u.uniq x.1) }
  have hc : ∀ (x y : ↥(Set.univ : Set (cliffordDiagram hι).Generator)) (n : ℤ),
      count SymmetricProductSpace.mk (Set.range ∘ (cliffordDiagram hι).lower)
        (Set.range ∘ (cliffordDiagram hι).upper) (cliffordDiagram hι).basepoint J x.1.1 y.1.1
        (fun φ O => CoherentOrientation.diskSign or (x := x.1) (y := y.1) J φ O) n = 0 :=
    fun x y => count_eq_zero_of_index (not_hasClassMaslovIndex_one hι x.1 y.1)
  refine ⟨fun f => ?_, ?_, FlavourValues.exists_linearEquiv_minus
    (G := ↥(Set.univ : Set (cliffordDiagram hι).Generator)) hc⟩
  · obtain ⟨Φ, -, hX⟩ := FlavourValues.exists_addEquiv
      (G := ↥(Set.univ : Set (cliffordDiagram hι).Generator)) (L := f.levels) hc
    exact ⟨Φ, hX⟩
  · obtain ⟨Φ, -, -⟩ := FlavourValues.exists_addEquiv
      (G := ↥(Set.univ : Set (cliffordDiagram hι).Generator)) (L := Flavour.hat.levels) hc
    let _ : Unique Flavour.hat.levels :=
      { default := ⟨0, rfl⟩, uniq := fun i => Subtype.ext i.2 }
    exact ⟨Φ.trans (Finsupp.uniqueLinearEquiv ℤ ℤ default).toAddEquiv⟩

/-- In the first symmetric product of the torus of two angles there is one class of disks
between the tori of a meridian and a longitude with given ends. -/
theorem subsingleton_class_clifford {a b : Fin 1 → Set AngleTorus}
    (ha : a = TorusModel.meridian (Circle.exp Real.pi))
    (hb : b = TorusModel.longitude (Circle.exp Real.pi))
    (x y : SymmetricProductSpace AngleTorus 1) :
    Subsingleton (WhitneyClass (torus a) (torus b) x y) := by
  subst ha hb
  let e : SymmetricProductSpace AngleTorus 1 ≃ₜ AngleTorus :=
    TorusModel.symmDiffeomorph.toHomeomorph.symm.trans (Homeomorph.funUnique (Fin 1) AngleTorus)
  have he : ∀ p : Fin 1 → AngleTorus, e (SymmetricProductSpace.mk p) = p 0 := fun p =>
    congrFun (TorusModel.symmDiffeomorph.symm_apply_apply p) default
  have h₁ : ∀ γ : Fin 1 → Set AngleTorus, MapsTo e (torus γ) (γ 0) := by
    rintro γ _ ⟨p, hp, rfl⟩
    exact (he p).symm ▸ hp 0
  have h₂ : ∀ γ : Fin 1 → Set AngleTorus, MapsTo e.symm (γ 0) (torus γ) := fun γ q hq =>
    ⟨fun _ => q, fun k => by rwa [Subsingleton.elim k 0],
      e.eq_symm_apply.2 (he _)⟩
  have := TorusDisk.subsingleton_whitneyClass Real.pi Real.pi (e x) (e y)
  exact (PlaneModel.whitneyClassEquiv e (h₁ _) (h₁ _) (h₂ _) (h₂ _) rfl rfl).subsingleton

/-- Value (a rational homology sphere in genus one): on the diagram of the 3-sphere the only
class from the generator to itself is the constant one, and it is periodic; so the classes
compared by equivalence are exactly the periodic ones, as in genus greater than one. -/
theorem subsingleton_and_periodic_sphere :
    ∃ D : AnalyticDiagram (Manifold.sphereOrientation 3), D.genus = 1 ∧
      ∀ x : D.Generator,
        Subsingleton (WhitneyClass (torus (Set.range ∘ D.lower)) (torus (Set.range ∘ D.upper))
          (x : D.SymProduct) x) ∧
        ∀ φ : WhitneyClass (torus (Set.range ∘ D.lower)) (torus (Set.range ∘ D.upper))
            (x : D.SymProduct) x,
          (D.IsComparedClass x φ ↔ HasClassMultiplicity SymmetricProductSpace.mk
            (Set.range ∘ D.lower) (Set.range ∘ D.upper) D.basepoint φ 0) ∧
          HasClassMultiplicity SymmetricProductSpace.mk
            (Set.range ∘ D.lower) (Set.range ∘ D.upper) D.basepoint φ 0 := by
  obtain ⟨ι, -, -, -, hι, -⟩ := exists_isComplexHeegaardDiagram_clifford
  refine ⟨cliffordDiagram hι, rfl, fun x => ?_⟩
  have hS := subsingleton_class_clifford TorusSphereMaps.range_lowerCircle
    TorusSphereMaps.range_upperCircle
    (x.1 : SymmetricProductSpace AngleTorus 1) x.1
  refine ⟨hS, fun φ => ?_⟩
  let u : C(Metric.closedBall (0 : ℂ) 1, (cliffordDiagram hι).SymProduct) :=
    ContinuousMap.const _ x.1
  have hu : IsWhitneyDisk (torus (Set.range ∘ (cliffordDiagram hι).lower))
      (torus (Set.range ∘ (cliffordDiagram hι).upper)) x.1 x.1 u :=
    ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ => x.2.1, fun _ _ _ => x.2.2⟩
  have hm : HasClassMultiplicity SymmetricProductSpace.mk
      (Set.range ∘ (cliffordDiagram hι).lower) (Set.range ∘ (cliffordDiagram hι).upper)
      (cliffordDiagram hι).basepoint φ 0 := by
    refine ⟨u, hu, hS.elim _ _, ∅, 0, fun z _ => ⟨fun ⟨p, hp, k, hk⟩ => absurd hk ?_,
      fun h => absurd h (by simp)⟩, fun z h => absurd h (by simp), by simp⟩
    have hx : x.1 = SymmetricProductSpace.mk
        fun _ : Fin 1 => AngleTorus.mk (Circle.exp Real.pi) (Circle.exp Real.pi) := by
      have : (x.1 : SymmetricProductSpace AngleTorus 1) ∈
          torus (Set.range ∘ TorusSphereMaps.lowerCircle) ∩
            torus (Set.range ∘ TorusSphereMaps.upperCircle) := x.2
      rw [TorusSphereMaps.range_lowerCircle, TorusSphereMaps.range_upperCircle,
        TorusModel.torus_inter_torus] at this
      exact this
    have hpx : SymmetricProductSpace.mk p = x.1 := by
      rw [hp]
      unfold diskExtension
      split_ifs
      rfl
    rw [TorusModel.mk_injective (hpx.trans hx)]
    intro e
    have := congrArg (fun q : AngleTorus => (q.1 : ℂ).re) e
    simp [cliffordDiagram, AngleTorus.mk, Circle.coe_exp] at this
    norm_num at this
  exact ⟨⟨fun _ => hm, Or.inl⟩, hm⟩

end ThreeSphere

/-- In genus zero every class of disks is periodic: no tuple contains the basepoint. -/
theorem hasClassMultiplicity_zero_sphereDiagram {x : SphereDiagram.analyticDiagram.Generator}
    (φ : WhitneyClass (torus (Set.range ∘ SphereDiagram.analyticDiagram.lower))
      (torus (Set.range ∘ SphereDiagram.analyticDiagram.upper))
      (x : SphereDiagram.analyticDiagram.SymProduct) x) :
    HasClassMultiplicity SymmetricProductSpace.mk
      (Set.range ∘ SphereDiagram.analyticDiagram.lower)
      (Set.range ∘ SphereDiagram.analyticDiagram.upper)
      SphereDiagram.analyticDiagram.basepoint φ 0 := by
  obtain ⟨⟨u, hu⟩, rfl⟩ := Quot.exists_rep φ
  exact ⟨u, hu, rfl, ∅, 0, fun z _ => ⟨fun ⟨_, _, k, _⟩ => k.elim0, fun h => absurd h (by simp)⟩,
    fun z h => absurd h (by simp), by simp⟩

/-- Example: the diagram of genus zero of the sphere has a system of orientations, and equivalence
constrains the sign of some framed operator from the generator to itself, which is `1` or `-1`. -/
theorem exists_areEquivalent_sphereDiagram :
    ∃ (or : SphereDiagram.analyticDiagram.Orientations)
      (x : SphereDiagram.analyticDiagram.Generator)
      (φ : WhitneyClass (torus (Set.range ∘ SphereDiagram.analyticDiagram.lower))
        (torus (Set.range ∘ SphereDiagram.analyticDiagram.upper))
        (x : SphereDiagram.analyticDiagram.SymProduct) x)
      (J : SphereDiagram.analyticDiagram.StructurePath)
      (r : StripRep (SphereDiagram.analyticDiagram.genus + 1 - 1)
        SphereDiagram.analyticDiagram.SymProduct)
      (b : StripBorder (SphereDiagram.analyticDiagram.genus + 1 - 1)),
      HasClassMultiplicity SymmetricProductSpace.mk
          (Set.range ∘ SphereDiagram.analyticDiagram.lower)
          (Set.range ∘ SphereDiagram.analyticDiagram.upper)
          SphereDiagram.analyticDiagram.basepoint φ 0 ∧
      IsNearlySymmetricPathFor SymmetricProductSpace.mk SphereDiagram.analyticDiagram.nearDiagonal
          SphereDiagram.analyticDiagram.metric J ∧ r.IsOver φ ∧
        b.IsFraming (r.operator J) (stripSections (SphereDiagram.analyticDiagram.genus + 1 - 1))
          (stripTargets (SphereDiagram.analyticDiagram.genus + 1 - 1))
          (stripForms (SphereDiagram.analyticDiagram.genus + 1 - 1)) ∧
        SphereDiagram.analyticDiagram.AreEquivalent or or Set.univ := by
  have hS : Subsingleton SphereDiagram.analyticDiagram.SymProduct :=
    SphereDiagram.subsingleton_symmetricProduct (OnePoint ℂ)
  let x : SphereDiagram.analyticDiagram.Generator :=
    ⟨SymmetricProductSpace.mk fun k => k.elim0,
      ⟨fun k => k.elim0, fun k => k.elim0, hS.elim _ _⟩,
      fun k => k.elim0, fun k => k.elim0, hS.elim _ _⟩
  let J : SphereDiagram.analyticDiagram.StructurePath := fun _ _ =>
    ContinuousLinearMap.id ℝ (Fin 0 → ℂ)
  obtain ⟨φ, r, b, hr, hb⟩ := PointOrientation.exists_isFraming_zeroDim
    (d := SphereDiagram.analyticDiagram.genus + 1 - 1) rfl x J
  obtain ⟨or⟩ : Nonempty SphereDiagram.analyticDiagram.Orientations :=
    PointOrientation.nonempty_coherentOrientation_zeroDim
      (d := SphereDiagram.analyticDiagram.genus + 1 - 1) rfl _ _ _
  exact ⟨or, x, φ, J, r, b, hasClassMultiplicity_zero_sphereDiagram φ,
    PointOrientation.isNearlySymmetricPathFor_zeroDim
    (d := SphereDiagram.analyticDiagram.genus + 1 - 1) rfl _ _ _ J,
    hr, hb, fun _ _ _ _ _ _ _ _ _ _ => rfl⟩

/-- Failing case: on the diagram of genus zero of the sphere the signs one and minus one do not
agree, as the constant class is periodic and has a framed operator. -/
theorem not_agreeOnComparedClasses_one_neg_one :
    ¬ SphereDiagram.analyticDiagram.AgreeOnComparedClasses (fun _ _ _ _ _ _ => 1)
      (fun _ _ _ _ _ _ => -1) Set.univ := by
  intro h
  obtain ⟨-, x, φ, J, r, b, hm, hJ, hr, hb, -⟩ := exists_areEquivalent_sphereDiagram
  exact absurd (h x (mem_univ x) φ J r b (Or.inl hm) hJ hr hb) (by norm_num)

theorem eq_emptyBorder {b : StripBorder 0} (hm : b.m = 0) (hn : b.n = 0) :
    b = PointOrientation.emptyBorder := by
  obtain ⟨m, n, ψ, Q, A⟩ := b
  obtain rfl : m = 0 := hm
  obtain rfl : n = 0 := hn
  show (⟨0, 0, ψ, Q, A⟩ : StripBorder 0) = ⟨0, 0, Fin.elim0, fun _ => Fin.elim0, 0⟩
  rw [Subsingleton.elim ψ Fin.elim0, Subsingleton.elim Q (fun _ => Fin.elim0),
    Subsingleton.elim A 0]

theorem sign_eq_zeroDim {d : ℕ} (hd : d = 0) {X : Type} [TopologicalSpace X]
    [ChartedSpace (Fin d → ℂ) X] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [Subsingleton X]
    {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)} {Tα Tβ : Set X}
    (o o' : CoherentOrientation 𝒥 Tα Tβ) {x : ↥(Tα ∩ Tβ)}
    (φ : WhitneyClass Tα Tβ (x : X) x) (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)
    (r : StripRep d X) (b : StripBorder d) (hJ : J ∈ 𝒥) (hr : r.IsOver φ)
    (hb : b.IsFraming (r.operator J) (stripSections d) (stripTargets d) (stripForms d)) :
    o.sign φ J r b = o'.sign φ J r b := by
  subst hd
  have hS : Subsingleton (StripRep 0 X) := ⟨fun r r' =>
    Prod.ext (funext fun _ => Subsingleton.elim _ _) (Prod.ext
      (funext fun _ => Subsingleton.elim _ _)
      (Prod.ext (funext fun _ => Subsingleton.elim _ _) (funext fun _ => Subsingleton.elim _ _)))⟩
  have he : PointOrientation.emptyBorder.IsFraming (r.operator J) (stripSections 0)
      (stripTargets 0) (stripForms 0) :=
    PointOrientation.operator_eq r J ▸ PointOrientation.isFraming_empty
  have h1 : ∀ p : CoherentOrientation 𝒥 Tα Tβ, p.sign φ J r PointOrientation.emptyBorder = 1 := by
    intro p
    obtain ⟨T₀, hT⟩ := p.sign_glue φ φ J r r PointOrientation.emptyBorder
      PointOrientation.emptyBorder 0 hJ hr hr
      (fun _ _ _ _ _ _ => ⟨Subsingleton.elim _ _, Subsingleton.elim _ _, Subsingleton.elim _ _⟩)
      (fun _ _ _ _ _ _ => ⟨Subsingleton.elim _ _, Subsingleton.elim _ _, Subsingleton.elim _ _⟩)
      (fun _ _ => Subsingleton.elim _ _) he he
    have h := hT T₀ le_rfl φ (Subsingleton.elim r (r.glue r T₀) ▸ hr)
    rw [Subsingleton.elim (r.glue r T₀) r, PointOrientation.transport_eq,
      PointOrientation.transport_eq,
      eq_emptyBorder (b := SingularInstanton.Border.append _ _) rfl rfl] at h
    rcases p.sign_eq_one_or φ J r _ hJ hr he with h2 | h2
    · exact h2
    · rw [h2] at h
      norm_num at h
  rw [o.sign_mul_relSign φ J r _ b hJ hr he hb, o'.sign_mul_relSign φ J r _ b hJ hr he hb, h1, h1]

/-- Value: on the diagram of genus zero of the sphere there is only one class of systems of
orientations, as the classes of disks from the generator to itself reduce to the constant one. -/
theorem areEquivalent_sphereDiagram :
    ∀ or or' : SphereDiagram.analyticDiagram.Orientations,
      SphereDiagram.analyticDiagram.AreEquivalent or or' Set.univ := by
  intro or or' x _ φ J r b _ hJ hr hb
  have : Subsingleton SphereDiagram.analyticDiagram.SymProduct :=
    SphereDiagram.subsingleton_symmetricProduct (OnePoint ℂ)
  exact sign_eq_zeroDim (d := SphereDiagram.analyticDiagram.genus + 1 - 1) rfl or or' φ J r b
    hJ hr hb

/-- With no generator every flavour is zero. -/
theorem model_empty {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {d : ℕ} {X : Type*}
    [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]
    (q : (Fin d → S) → X) (a b : Fin d → Set S) (z : S)
    (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)
    (w : ∀ x y : ↥(torus.model q a ∩ torus.model q b),
      WhitneyClass (torus.model q a) (torus.model q b) (x : X) y →
        Set C(Metric.closedBall (0 : ℂ) 1, X) → ℤ) (f : Flavour) :
    Subsingleton (AnalyticDiagram.integralHomology.model q a b z J w f ∅) := by
  refine subsingleton_of_forall_eq 0 fun v => ?_
  obtain ⟨⟨a, ha⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ v
  obtain ⟨u, rfl⟩ := (Module.AEval'.of _).surjective a
  obtain rfl : u = 0 := Finsupp.ext fun p => absurd p.1.2 (Set.notMem_empty _)
  exact (Submodule.Quotient.mk_eq_zero _).2 (by simp [Submodule.submoduleOf])

/-- In dimension zero no orbit has a sign. -/
theorem diskSign_zeroDim {d : ℕ} (hd : d = 0) {X : Type*} [TopologicalSpace X]
    [ChartedSpace (Fin d → ℂ) X] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]
    {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)} {Tα Tβ : Set X}
    (o : CoherentOrientation 𝒥 Tα Tβ) {x y : ↥(Tα ∩ Tβ)}
    (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) (φ : WhitneyClass Tα Tβ (x : X) y)
    (O : Set C(Metric.closedBall (0 : ℂ) 1, X)) : o.diskSign J φ O = 0 := by
  subst hd
  simp [CoherentOrientation.diskSign, PointOrientation.not_hasDiskSign]

/-- Nothing is counted on the diagram of genus zero: the symmetric product is a point. -/
theorem count_sphereDiagram (or : SphereDiagram.analyticDiagram.Orientations)
    (J : SphereDiagram.analyticDiagram.StructurePath)
    (x y : SphereDiagram.analyticDiagram.Generator) (n : ℤ) :
    AnalyticDiagram.integralHomology.count SymmetricProductSpace.mk
      (Set.range ∘ SphereDiagram.analyticDiagram.lower)
      (Set.range ∘ SphereDiagram.analyticDiagram.upper) SphereDiagram.analyticDiagram.basepoint J
      (x : SphereDiagram.analyticDiagram.SymProduct) y
      (fun φ O => CoherentOrientation.diskSign or (x := x) (y := y) J φ O) n = 0 := by
  unfold AnalyticDiagram.integralHomology.count
  split_ifs
  · rfl
  refine finsum_eq_zero_of_forall_eq_zero fun φ => ?_
  split_ifs
  · exact finsum_mem_eq_zero_of_forall_eq_zero fun O _ =>
      diskSign_zeroDim (d := SphereDiagram.analyticDiagram.genus + 1 - 1) rfl or J φ O
  · rfl

/-- Values (genus zero): there is a system of orientations, and for it hat is `ℤ`, `-` is free of
rank one over `ℤ[U]`, and with no generator every flavour is zero. -/
theorem integralHomology_sphereDiagram_values :
    ∃ or : SphereDiagram.analyticDiagram.Orientations,
      ∀ J : SphereDiagram.analyticDiagram.StructurePath,
        Nonempty (SphereDiagram.analyticDiagram.integralHomology or J .hat Set.univ ≃+ ℤ) ∧
        Nonempty (SphereDiagram.analyticDiagram.integralHomology or J .minus Set.univ
          ≃ₗ[Polynomial ℤ] Polynomial ℤ) ∧
        ∀ f, Subsingleton (SphereDiagram.analyticDiagram.integralHomology or J f ∅) := by
  obtain ⟨or⟩ : Nonempty SphereDiagram.analyticDiagram.Orientations :=
    PointOrientation.nonempty_coherentOrientation_zeroDim
      (d := SphereDiagram.analyticDiagram.genus + 1 - 1) rfl _ _ _
  refine ⟨or, fun J => ?_⟩
  have hS : Subsingleton SphereDiagram.analyticDiagram.SymProduct :=
    SphereDiagram.subsingleton_symmetricProduct (OnePoint ℂ)
  let _ : Unique ↥(Set.univ : Set SphereDiagram.analyticDiagram.Generator) :=
    { default := ⟨⟨SymmetricProductSpace.mk fun k => k.elim0,
        ⟨fun k => k.elim0, fun k => k.elim0, hS.elim _ _⟩,
        fun k => k.elim0, fun k => k.elim0, hS.elim _ _⟩, trivial⟩
      uniq := fun x => Subtype.ext (Subtype.ext (hS.elim _ _)) }
  have hc : ∀ (x y : ↥(Set.univ : Set SphereDiagram.analyticDiagram.Generator)) (n : ℤ),
      AnalyticDiagram.integralHomology.count SymmetricProductSpace.mk
        (Set.range ∘ SphereDiagram.analyticDiagram.lower)
        (Set.range ∘ SphereDiagram.analyticDiagram.upper) SphereDiagram.analyticDiagram.basepoint J
        x.1.1 y.1.1 (fun φ O => CoherentOrientation.diskSign or (x := x.1) (y := y.1) J φ O) n
          = 0 :=
    fun x y => count_sphereDiagram or J x.1 y.1
  refine ⟨?_, FlavourValues.exists_linearEquiv_minus
    (G := ↥(Set.univ : Set SphereDiagram.analyticDiagram.Generator)) hc, fun f => ?_⟩
  · obtain ⟨Φ, -, -⟩ := FlavourValues.exists_addEquiv
      (G := ↥(Set.univ : Set SphereDiagram.analyticDiagram.Generator))
      (L := Flavour.hat.levels) hc
    let _ : Unique Flavour.hat.levels :=
      { default := ⟨0, rfl⟩, uniq := fun i => Subtype.ext i.2 }
    exact ⟨Φ.trans (Finsupp.uniqueLinearEquiv ℤ ℤ default).toAddEquiv⟩
  · exact model_empty _ _ _ _ _ _ f

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {D : AnalyticDiagram o}

open AnalyticDiagram.integralHomology in
/-- Systems whose signs of rigid disks differ by `σ(x)σ(y)`, as do equivalent systems, have
isomorphic homology over `ℤ[U]`. -/
theorem integralHomology_gauge (or or' : D.Orientations) (J : D.StructurePath) (f : Flavour)
    (G : Set D.Generator) (σ : D.Generator → ℤˣ)
    (h : ∀ (x y : D.Generator) φ O, CoherentOrientation.diskSign or' (x := x) (y := y) J φ O =
      σ x * σ y * CoherentOrientation.diskSign or (x := x) (y := y) J φ O) :
    Nonempty (D.integralHomology or J f G ≃ₗ[Polynomial ℤ] D.integralHomology or' J f G) := by
  refine levelHomology_gauge _ _ (fun x => σ x.1) fun x y n => ?_
  simp only [count]
  split_ifs
  · rw [mul_zero]
  rw [mul_finsum]
  refine finsum_congr fun φ => ?_
  split_ifs
  · rw [mul_finsum_mem]
    exact finsum_mem_congr rfl fun O _ => h x.1 y.1 φ O
  · rw [mul_zero]

open AnalyticDiagram.integralHomology in
/-- Modulo two the signed count is the count over the field with two elements, when each disk
has a sign and finitely many classes have disks. -/
theorem count_cast_eq_levelCount (or : D.Orientations) (J : D.StructurePath)
    (x y : D.Generator) (n : ℤ)
    (hs : ∀ φ, ∀ O ∈ unparametrizedModuli 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) J
      (torus (Set.range ∘ D.lower)) (torus (Set.range ∘ D.upper)) (x : D.SymProduct) y φ,
      CoherentOrientation.diskSign or (x := x) (y := y) J φ O = 1 ∨
        CoherentOrientation.diskSign or (x := x) (y := y) J φ O = -1)
    (hfin : {φ : WhitneyClass (torus (Set.range ∘ D.lower)) (torus (Set.range ∘ D.upper))
      (x : D.SymProduct) y | (unparametrizedModuli 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) J
        (torus (Set.range ∘ D.lower)) (torus (Set.range ∘ D.upper)) (x : D.SymProduct) y
          φ).Nonempty}.Finite) :
    ((count SymmetricProductSpace.mk (Set.range ∘ D.lower) (Set.range ∘ D.upper) D.basepoint J
        (x : D.SymProduct) y (fun φ O => CoherentOrientation.diskSign or J φ O) n : ℤ) : ZMod 2) =
      levelCount SymmetricProductSpace.mk (Set.range ∘ D.lower) (Set.range ∘ D.upper) D.basepoint J
        (x : D.SymProduct) y n := by
  classical
  unfold count levelCount diskCount
  by_cases hn : n < 0
  · simp [hn]
  rw [if_neg hn, if_neg hn]
  refine ((Int.castAddHom (ZMod 2)).map_finsum (hfin.subset fun φ hφ => ?_)).trans
    (finsum_congr fun φ => ?_)
  · by_contra he
    apply hφ
    simp only [Set.mem_ofPred_eq, Set.not_nonempty_iff_eq_empty] at he
    split_ifs
    · exact finsum_mem_eq_zero_of_forall_eq_zero fun O hO =>
        absurd hO (Set.eq_empty_iff_forall_notMem.1 he O)
    · rfl
  have hP : IsCounted SymmetricProductSpace.mk (Set.range ∘ D.lower) (Set.range ∘ D.upper)
        D.basepoint φ n ↔
      HasClassMaslovIndex SymmetricProductSpace.mk (Set.range ∘ D.lower) (Set.range ∘ D.upper) φ 1 ∧
        (∀ μ, HasClassMaslovIndex SymmetricProductSpace.mk (Set.range ∘ D.lower)
          (Set.range ∘ D.upper) φ μ → μ = 1) ∧
        ∀ k, HasClassMultiplicity SymmetricProductSpace.mk (Set.range ∘ D.lower)
          (Set.range ∘ D.upper) D.basepoint φ k ↔ k = n :=
    ⟨fun h => ⟨(h.1 1).2 rfl, fun μ => (h.1 μ).1, h.2⟩,
      fun h => ⟨fun μ => ⟨h.2.1 μ, fun e => e ▸ h.1⟩, h.2.2⟩⟩
  by_cases hc : IsCounted SymmetricProductSpace.mk (Set.range ∘ D.lower) (Set.range ∘ D.upper)
      D.basepoint φ n
  swap
  · rw [if_neg hc, if_neg fun h => hc (hP.2 h)]
    simp
  rw [if_pos hc, if_pos (hP.1 hc), Int.coe_castAddHom]
  set M := unparametrizedModuli 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) J
    (torus.model SymmetricProductSpace.mk (Set.range ∘ D.lower))
    (torus.model SymmetricProductSpace.mk (Set.range ∘ D.upper)) (x : D.SymProduct) y φ with hM
  rcases M.finite_or_infinite with hf | hf
  · beta_reduce
    rw [finsum_mem_eq_finite_toFinset_sum _ hf, Int.cast_sum,
      Finset.sum_congr rfl (g := fun _ => (1 : ZMod 2)) fun O hO => ?_, Finset.sum_const,
      nsmul_one, Set.ncard_eq_toFinset_card M hf]
    rcases hs φ O (hf.mem_toFinset.1 hO) with e | e <;> rw [e] <;> decide
  · beta_reduce
    rw [hf.ncard, finsum_mem_eq_zero_of_infinite, Int.cast_zero, Nat.cast_zero]
    refine hf.mono fun O hO => ⟨hO, ?_⟩
    rcases hs φ O hO with e | e <;> simp [Function.mem_support, e]

open AnalyticDiagram.integralHomology in
/-- The hat complex is the signed complex of the classes of index one that avoid the
basepoint, `[x, 0]` standing for `x`; stated in any model of the symmetric product. -/
theorem differential_hat_eq_signedDifferential {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
    [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] (q : (Fin d → S) → X) (a b : Fin d → Set S) (z : S)
    {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)}
    (or : CoherentOrientation 𝒥 (torus.model q a) (torus.model q b))
    (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) (G : Set ↥(torus.model q a ∩ torus.model q b))
    (E : ((↥G × Flavour.hat.levels) →₀ ℤ) ≃ₗ[ℤ] (↥G →₀ ℤ))
    (hE : ∀ x i, E (Finsupp.single (x, i) 1) = Finsupp.single x 1) (v) :
    E (differential q a b z J (fun _ _ φ O => or.diskSign J φ O) Flavour.hat.levels G v) =
      or.signedDifferential J (fun _ _ φ => IsCounted q a b z φ 0) G (E v) := by
  classical
  have hs : ∀ p r, E (Finsupp.single p r) = Finsupp.single p.1 r := fun p r => by
    rw [show Finsupp.single p r = r • Finsupp.single p (1 : ℤ) by simp, map_smul, hE]
    simp
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single p r =>
    simp only [differential, levelDifferential, CoherentOrientation.signedDifferential, hs,
      Finsupp.linearCombination_single, map_smul]
    congr 1
    rw [show E (∑ᶠ p', Finsupp.single p' _) = ∑ᶠ p', E (Finsupp.single p' _) from
      E.toAddEquiv.toAddMonoidHom.map_finsum_of_injective E.injective _]
    let i₀ : Flavour.hat.levels := ⟨0, rfl⟩
    let e : ↥G ≃ ↥G × Flavour.hat.levels :=
      ⟨fun y => (y, i₀), Prod.fst, fun _ => rfl, fun q => Prod.ext rfl (Subtype.ext q.2.2.symm)⟩
    refine (finsum_comp_equiv e).symm.trans (finsum_congr fun y => ?_)
    change E (Finsupp.single (y, i₀) _) = _
    rw [hs]
    congr 1
    have h0 : ((p.2 : ℤ) - ((e y).2 : ℤ)) = 0 := by rw [show (p.2 : ℤ) = 0 from p.2.2]; rfl
    rw [h0]
    exact if_neg (lt_irrefl 0)

open AnalyticDiagram.integralHomology in
/-- In any model of the symmetric product, the homology of the hat flavour is that of the signed
complex of the classes of index one that avoid the basepoint. -/
theorem model_hat_equiv_signedHomology {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
    [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] (q : (Fin d → S) → X) (a b : Fin d → Set S) (z : S)
    {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)}
    (or : CoherentOrientation 𝒥 (torus.model q a) (torus.model q b))
    (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) (G : Set ↥(torus.model q a ∩ torus.model q b)) :
    Nonempty (model q a b z J (fun _ _ φ O => or.diskSign J φ O) Flavour.hat G ≃+
      or.signedHomology J (fun _ _ φ => IsCounted q a b z φ 0) G) := by
  classical
  let i₀ : Flavour.hat.levels := ⟨0, rfl⟩
  let p : ↥G × Flavour.hat.levels ≃ ↥G :=
    ⟨Prod.fst, fun y => (y, i₀), fun q => Prod.ext rfl (Subtype.ext q.2.2.symm), fun _ => rfl⟩
  let E : (↥G × Flavour.hat.levels →₀ ℤ) ≃ₗ[ℤ] (↥G →₀ ℤ) := Finsupp.domLCongr p
  let δ := differential q a b z J (fun _ _ φ O => or.diskSign J φ O) Flavour.hat.levels G
  let δ' := or.signedDifferential J (fun _ _ φ => IsCounted q a b z φ 0) G
  have hE : ∀ v, E (δ v) = δ' (E v) := differential_hat_eq_signedDifferential q a b z or J G E
    fun x i => Finsupp.domLCongr_single p (x, i) 1
  have h : Commute (lowerLevel ℤ G Flavour.hat.levels) δ := by
    rw [FlavourSanity.lowerLevel_hat]
    exact Commute.zero_left _
  have hz : ∀ v : LinearMap.ker δ', δ (E.symm v) = 0 := fun v => E.injective (by
    rw [hE, E.apply_symm_apply, v.2, map_zero])
  let F : ↥(LinearMap.ker δ') →+ polynomialHomology (lowerLevel ℤ G Flavour.hat.levels) δ :=
    AddMonoidHom.mk' (fun v => PolynomialHomology.cycleClass h (E.symm v) (hz v)) fun u v =>
      congrArg Submodule.Quotient.mk (Subtype.ext
        ((congrArg _ (map_add E.symm _ _)).trans (map_add _ _ _)))
  have hk : ∀ v : LinearMap.ker δ', F v = 0 ↔ (v : ↥G →₀ ℤ) ∈ LinearMap.range δ' := fun v => by
    refine (PolynomialHomology.cycleClass_eq_zero h (hv := hz v)).trans ⟨fun ⟨u, hu⟩ => ⟨E u, ?_⟩,
      fun ⟨u, hu⟩ => ⟨E.symm u, E.injective ?_⟩⟩
    · rw [← hE, hu, E.apply_symm_apply]
    · rw [hE, E.apply_symm_apply, E.apply_symm_apply, hu]
  let K : ↥(LinearMap.ker δ') ⧸ (LinearMap.range δ').submoduleOf (LinearMap.ker δ') →ₗ[ℤ]
      polynomialHomology (lowerLevel ℤ G Flavour.hat.levels) δ :=
    Submodule.liftQ _ F.toIntLinearMap fun v hv => (hk v).2 hv
  refine ⟨(AddEquiv.ofBijective K.toAddMonoidHom ⟨?_, fun c => ?_⟩).symm⟩
  · refine (injective_iff_map_eq_zero _).2 fun c hc => ?_
    obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ c
    exact (Submodule.Quotient.mk_eq_zero _).2 ((hk v).1 hc)
  · obtain ⟨v, hv, rfl⟩ := PolynomialHomology.exists_cycleClass_eq h c
    refine ⟨Submodule.Quotient.mk ⟨E v, ?_⟩, ?_⟩
    · rw [LinearMap.mem_ker, ← hE, hv, map_zero]
    · exact congrArg Submodule.Quotient.mk (Subtype.ext
        (congrArg (Module.AEval'.of _) (E.symm_apply_apply v)))

open AnalyticDiagram.integralHomology in
/-- The hat group of the diagram is the homology of the signed complex on the generators. -/
theorem integralHomology_hat_equiv_signedHomology (or : D.Orientations) (J : D.StructurePath)
    (G : Set D.Generator) :
    Nonempty (D.integralHomology or J .hat G ≃+ CoherentOrientation.signedHomology or J
      (fun _ _ φ => IsCounted SymmetricProductSpace.mk (Set.range ∘ D.lower) (Set.range ∘ D.upper)
        D.basepoint φ 0) G) :=
  model_hat_equiv_signedHomology _ _ _ _ or J G

/-- A disk has for the changed system the sign it had times `σ x * σ y`. -/
theorem hasDiskSign_gauge_iff (or : D.Orientations) (σ : D.Generator → ℤˣ) (J : D.StructurePath)
    {x y : D.Generator}
    (φ : WhitneyClass (torus (Set.range ∘ D.lower)) (torus (Set.range ∘ D.upper))
      (x : D.SymProduct) y) (O) (ε : ℤ) :
    CoherentOrientation.HasDiskSign (FloerAnalysis.Orientation.changeAtGenerators or σ) J φ O
      (σ x * σ y * ε) ↔ CoherentOrientation.HasDiskSign or J φ O ε := by
  refine and_congr Iff.rfl (and_congr Iff.rfl (exists_congr fun u => and_congr Iff.rfl
    (exists_congr fun r => exists_congr fun b => and_congr Iff.rfl (and_congr Iff.rfl
      (and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl
        (and_congr Iff.rfl ?_)))))))))
  change ((σ x * σ y : ℤˣ) : ℤ) * CoherentOrientation.sign or φ J r b = σ x * σ y * ε ↔ _
  rw [← Units.val_mul]
  exact mul_right_inj' (Units.ne_zero _)

/-- Lemma 4.16 for these systems: the changed system is equivalent to the given one and, as an
orbit has one sign only (`FloerAnalysis.Orientation.hasDiskSign_unique`), its homology over `ℤ[U]`
is isomorphic. -/
theorem areEquivalent_and_integralHomology_gauge (or : D.Orientations) (J : D.StructurePath)
    (f : Flavour) (G : Set D.Generator) (σ : D.Generator → ℤˣ) :
    D.AreEquivalent or (FloerAnalysis.Orientation.changeAtGenerators or σ) G ∧
      Nonempty (D.integralHomology or J f G ≃ₗ[Polynomial ℤ]
        D.integralHomology (FloerAnalysis.Orientation.changeAtGenerators or σ) J f G) := by
  refine ⟨fun x _ φ J' r b _ _ _ _ => ?_,
    integralHomology_gauge or _ J f G σ fun x y φ O => ?_⟩
  · exact (FloerAnalysis.Orientation.changeAtGenerators_sign_self or σ φ J' r b).symm
  · have h₁ := hasDiskSign_gauge_iff or σ J φ O 1
    have h₂ := hasDiskSign_gauge_iff or σ J φ O (-1)
    have hu : ¬ (CoherentOrientation.HasDiskSign or (x := x) (y := y) J φ O 1 ∧
        CoherentOrientation.HasDiskSign or (x := x) (y := y) J φ O (-1)) := fun h =>
      absurd (FloerAnalysis.Orientation.hasDiskSign_unique (d := D.genus + 1 - 1) or h.1 h.2)
        (by norm_num)
    rcases Int.units_eq_one_or (σ x) with e | e <;>
      rcases Int.units_eq_one_or (σ y) with e' | e' <;>
      simp only [e, e', Units.val_one, Units.val_neg, one_mul, mul_one, neg_neg, mul_neg]
        at h₁ h₂ ⊢ <;>
      by_cases p : CoherentOrientation.HasDiskSign or (x := x) (y := y) J φ O 1 <;>
      by_cases m : CoherentOrientation.HasDiskSign or (x := x) (y := y) J φ O (-1) <;>
      simp_all [CoherentOrientation.diskSign]

section LevelShift

open AnalyticDiagram.integralHomology

variable {R : Type*} [CommRing R] {G : Type*} {L L' : Set ℤ} {c : G → G → ℤ → R}

variable (R G) in
open Classical in
/-- The map that sends `[x, i]` to `[x, i + e]`, or to zero when that is no level of the target. -/
private noncomputable def levelShift (e : ℤ) (L L' : Set ℤ) : (G × L →₀ R) →ₗ[R] (G × L' →₀ R) :=
  Finsupp.linearCombination R fun p : G × L =>
    if h : (p.2 : ℤ) + e ∈ L' then Finsupp.single (p.1, ⟨(p.2 : ℤ) + e, h⟩) 1 else 0

open Classical in
/-- A coordinate of a shifted chain. -/
private theorem levelShift_apply (e : ℤ) (v : G × L →₀ R) (x : G) (k : L') :
    levelShift R G e L L' v (x, k) =
      if h : (k : ℤ) - e ∈ L then v (x, ⟨(k : ℤ) - e, h⟩) else 0 := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, Finsupp.add_apply, ha, hb]; split_ifs <;> simp
  | single p r =>
    obtain ⟨u, i⟩ := p
    simp only [levelShift, Finsupp.linearCombination_single]
    by_cases he : (i : ℤ) + e = k
    · have hk : (k : ℤ) - e ∈ L := by rw [← he, add_sub_cancel_right]; exact i.2
      have hi : (i : ℤ) + e ∈ L' := he ▸ k.2
      have e₁ : (⟨(i : ℤ) + e, hi⟩ : L') = k := Subtype.ext he
      have e₂ : (⟨(k : ℤ) - e, hk⟩ : L) = i := Subtype.ext (show (k : ℤ) - e = i by omega)
      rw [dif_pos hi, dif_pos hk, e₁, e₂, Finsupp.smul_single, smul_eq_mul, mul_one]
      simp [Finsupp.single_apply]
    · have hL : (if h : (k : ℤ) - e ∈ L then Finsupp.single (u, i) r (x, ⟨(k : ℤ) - e, h⟩)
          else 0) = 0 := by
        split_ifs with h
        · refine Finsupp.single_eq_of_ne fun h' => he ?_
          have : (k : ℤ) - e = i := congrArg (fun p : G × L => (p.2 : ℤ)) h'
          omega
        · rfl
      rw [hL]
      split_ifs with h
      · rw [Finsupp.smul_single, Finsupp.single_eq_of_ne]
        exact fun h' => he (congrArg (fun p : G × L' => (p.2 : ℤ)) h').symm
      · simp

/-- `U` is the shift by minus one. -/
private theorem lowerLevel_eq : lowerLevel R G L = levelShift R G (-1) L L := by
  refine Finsupp.lhom_ext fun p r => ?_
  simp only [lowerLevel, levelShift, Finsupp.linearCombination_single]
  by_cases h : (p.2 : ℤ) - 1 ∈ L
  · rw [dif_pos h, dif_pos (show (p.2 : ℤ) + -1 ∈ L by rwa [← sub_eq_add_neg])]
    rfl
  · rw [dif_neg h, dif_neg (show (p.2 : ℤ) + -1 ∉ L by rwa [← sub_eq_add_neg])]

/-- A coordinate of the differential on a generator. -/
private theorem levelDifferential_single_apply [Finite G]
    (hfin : ∀ x y, ∀ i ∈ L, {k | k ∈ L ∧ c x y (i - k) ≠ 0}.Finite) (x : G) (i : L) (r : R)
    (y : G) (k : L) :
    levelDifferential c L (Finsupp.single (x, i) r) (y, k) = r * c x y ((i : ℤ) - k) := by
  have hs : (Function.support fun p : G × L =>
      Finsupp.single p (c x p.1 ((i : ℤ) - p.2))).Finite := by
    refine Set.Finite.subset ((((Set.finite_univ (α := G)).prod
      (Set.finite_iUnion fun y => hfin x y i i.2))).preimage
        (f := fun p : G × L => (p.1, (p.2 : ℤ))) ?_) fun p hp =>
      ⟨trivial, Set.mem_iUnion.2 ⟨p.1, p.2.2, fun e => hp (by simp [e])⟩⟩
    exact fun p _ q _ e => Prod.ext (congrArg Prod.fst e :) (Subtype.ext (congrArg Prod.snd e :))
  simp only [levelDifferential, Finsupp.linearCombination_single, Finsupp.smul_apply, smul_eq_mul]
  congr 1
  have := (Finsupp.applyAddHom (y, k)).map_finsum hs
  simp only [Finsupp.applyAddHom_apply] at this
  rw [this, finsum_eq_single _ (y, k) fun p hp => Finsupp.single_eq_of_ne hp.symm,
    Finsupp.single_eq_same]

/-- Finitely many multiplicities make the sums of the differential finite on any levels. -/
private theorem finite_of_finite (hf : ∀ x y, {n | c x y n ≠ 0}.Finite) (L : Set ℤ) (x y : G)
    (i : ℤ) : {k | k ∈ L ∧ c x y (i - k) ≠ 0}.Finite :=
  ((hf x y).image fun n => i - n).subset fun k hk => ⟨i - k, hk.2, sub_sub_cancel _ _⟩

/-- On the levels of a flavour `U` commutes with the differential. -/
private theorem commute_lowerLevel [Finite G] (f : Flavour)
    (hfin : ∀ x y, ∀ i ∈ f.levels, {k | k ∈ f.levels ∧ c x y (i - k) ≠ 0}.Finite)
    (hneg : ∀ x y n, n < 0 → c x y n = 0) :
    Commute (lowerLevel R G f.levels) (levelDifferential c f.levels) := by
  have hL : f.levels.OrdConnected := by
    rcases f.levels_eq with h | h | h | h <;> rw [h] <;> infer_instance
  have h : levelShift R G (-1) f.levels f.levels ∘ₗ levelDifferential c f.levels =
      levelDifferential c f.levels ∘ₗ levelShift R G (-1) f.levels f.levels := by
    refine Finsupp.lhom_ext fun p r => Finsupp.ext fun q => ?_
    obtain ⟨x, i⟩ := p
    obtain ⟨y, k⟩ := q
    rw [LinearMap.comp_apply, LinearMap.comp_apply, levelShift_apply]
    by_cases hi : (i : ℤ) + -1 ∈ f.levels
    · have hs : levelShift R G (-1) f.levels f.levels (Finsupp.single (x, i) r) =
          Finsupp.single (x, ⟨(i : ℤ) + -1, hi⟩) r := by
        simp only [levelShift, Finsupp.linearCombination_single]
        rw [dif_pos hi, Finsupp.smul_single, smul_eq_mul, mul_one]
      by_cases hk : (k : ℤ) - -1 ∈ f.levels
      · rw [dif_pos hk, hs, levelDifferential_single_apply (c := c) hfin,
          levelDifferential_single_apply (c := c) hfin]
        exact congrArg (fun n => r * c x y n)
          (show (i : ℤ) - ((k : ℤ) - -1) = (i : ℤ) + -1 - (k : ℤ) by omega)
      · have hlt : (i : ℤ) + -1 - (k : ℤ) < 0 := by
          by_contra hge
          exact hk (hL.out k.2 i.2 ⟨by omega, by omega⟩)
        rw [dif_neg hk, hs, levelDifferential_single_apply (c := c) hfin]
        exact (mul_eq_zero_of_right r (hneg x y _ hlt)).symm
    · have hs : levelShift R G (-1) f.levels f.levels (Finsupp.single (x, i) r) = 0 := by
        simp only [levelShift, Finsupp.linearCombination_single]
        rw [dif_neg hi, smul_zero]
      by_cases hk : (k : ℤ) - -1 ∈ f.levels
      · have hlt : (i : ℤ) - ((k : ℤ) - -1) < 0 := by
          by_contra hge
          exact hi (hL.out k.2 i.2 ⟨by omega, by omega⟩)
        rw [dif_pos hk, hs, LinearMap.map_zero, Finsupp.zero_apply,
          levelDifferential_single_apply (c := c) hfin]
        exact mul_eq_zero_of_right r (hneg x y _ hlt)
      · rw [dif_neg hk, hs, LinearMap.map_zero, Finsupp.zero_apply]
  rw [lowerLevel_eq]
  exact h

end LevelShift

open AnalyticDiagram.integralHomology in
/-- With finitely many generators and nonzero counts, the levels of `-` span a subcomplex of the
`∞` complex, those of `+` the quotient, and `U` is a chain map in every flavour. -/
theorem minus_infinity_plus (or : D.Orientations) (J : D.StructurePath) (G : Set D.Generator)
    [Finite G] (hf : ∀ x y : D.Generator, {n | count SymmetricProductSpace.mk
      (Set.range ∘ D.lower) (Set.range ∘ D.upper) D.basepoint J (x : D.SymProduct) y
      (fun φ O => CoherentOrientation.diskSign or J φ O) n ≠ 0}.Finite) :
    let δ := fun L => differential SymmetricProductSpace.mk (Set.range ∘ D.lower)
      (Set.range ∘ D.upper) D.basepoint J (fun _ _ φ O => CoherentOrientation.diskSign or J φ O) L G
    levelShift ℤ G 0 Flavour.minus.levels Flavour.infinity.levels ∘ₗ δ Flavour.minus.levels =
      δ Flavour.infinity.levels ∘ₗ
        levelShift ℤ G 0 Flavour.minus.levels Flavour.infinity.levels ∧
    levelShift ℤ G 0 Flavour.infinity.levels Flavour.plus.levels ∘ₗ δ Flavour.infinity.levels =
      δ Flavour.plus.levels ∘ₗ
        levelShift ℤ G 0 Flavour.infinity.levels Flavour.plus.levels ∧
    ∀ f : Flavour, Commute (lowerLevel ℤ G f.levels) (δ f.levels) := by
  intro δ
  let c : G → G → ℤ → ℤ := fun x y => count SymmetricProductSpace.mk (Set.range ∘ D.lower)
    (Set.range ∘ D.upper) D.basepoint J (x.1 : D.SymProduct) y.1
    fun φ O => CoherentOrientation.diskSign or J φ O
  have hc : ∀ x y : G, {n | c x y n ≠ 0}.Finite := fun x y => hf x.1 y.1
  have hneg : ∀ (x y : G) n, n < 0 → c x y n = 0 := fun x y n hn => if_pos hn
  obtain ⟨h1, h2, -⟩ := FlavourSanity.shortExact_minus_infinity_plus c hc hneg
  exact ⟨h1, h2, fun f =>
    commute_lowerLevel (c := c) f (fun x y i _ => finite_of_finite hc f.levels x y i) hneg⟩

open AnalyticDiagram.integralHomology in
/-- The differential of the complex of flavour `f` of the diagram, spanned by the pairs `[x, i]`
with `x` in `G`. -/
noncomputable abbrev flavourDifferential (or : D.Orientations) (J : D.StructurePath) (f : Flavour)
    (G : Set D.Generator) : Module.End ℤ (G × f.levels →₀ ℤ) :=
  differential SymmetricProductSpace.mk (Set.range ∘ D.lower) (Set.range ∘ D.upper) D.basepoint J
    (fun _ _ φ O => CoherentOrientation.diskSign or J φ O) f.levels G

open Polynomial in
/-- **The exact triangle `ĤF → HF⁺ → HF⁺ → ĤF`** over `ℤ[U]`, the map in the middle being `U`, where
the differential of `CF⁺` squares to zero: the long exact sequence of `0 → ĈF → CF⁺ → CF⁺ → 0`. -/
theorem integralHomology_exact_hat_plus (or : D.Orientations) (J : D.StructurePath)
    (G : Set D.Generator) [Finite G]
    (hsq : flavourDifferential or J .plus G ∘ₗ flavourDifferential or J .plus G = 0) :
    ∃ (i : D.integralHomology or J .hat G →ₗ[ℤ[X]] D.integralHomology or J .plus G)
      (k : D.integralHomology or J .plus G →ₗ[ℤ[X]] D.integralHomology or J .hat G),
      Function.Exact i (fun v => (X : ℤ[X]) • v) ∧ Function.Exact (fun v => (X : ℤ[X]) • v) k ∧
        Function.Exact k i :=
  FloerAnalysis.FlavourLevels.exists_exact_hat_plus (G := G) (fun _ _ _ hn => if_pos hn) hsq

open AnalyticDiagram.integralHomology Polynomial in
/-- **Lemma 4.6**: for all large `n` the kernel of `U ^ n` on `HF⁻` is that of the map to `HF^∞`,
and the image of `U ^ n` on `HF⁺` is that of the map from `HF^∞`, where the differential of `CF^∞`
squares to zero; the maps are those of the exact triangle of `0 → CF⁻ → CF^∞ → CF⁺ → 0`. -/
theorem integralHomology_kernel_and_image_of_pow (or : D.Orientations) (J : D.StructurePath)
    (G : Set D.Generator) [Finite G] (hf : ∀ x y : D.Generator, {n | count SymmetricProductSpace.mk
      (Set.range ∘ D.lower) (Set.range ∘ D.upper) D.basepoint J (x : D.SymProduct) y
      (fun φ O => CoherentOrientation.diskSign or J φ O) n ≠ 0}.Finite)
    (hsq : flavourDifferential or J .infinity G ∘ₗ flavourDifferential or J .infinity G = 0) :
    ∃ (i : D.integralHomology or J .minus G →ₗ[ℤ[X]] D.integralHomology or J .infinity G)
      (p : D.integralHomology or J .infinity G →ₗ[ℤ[X]] D.integralHomology or J .plus G)
      (k : D.integralHomology or J .plus G →ₗ[ℤ[X]] D.integralHomology or J .minus G) (N : ℕ),
      Function.Exact i p ∧ Function.Exact p k ∧ Function.Exact k i ∧
        ∀ n ≥ N, (∀ v, (X : ℤ[X]) ^ n • v = 0 ↔ i v = 0) ∧
          (∀ w, (∃ v, (X : ℤ[X]) ^ n • v = w) ↔ ∃ u, p u = w) :=
  FloerAnalysis.FlavourLevels.exists_reduced (G := G) (fun x y => hf x.1 y.1)
    (fun _ _ _ hn => if_pos hn) hsq

/-- Equivalence is an equivalence relation. -/
theorem areEquivalent_equivalence (G : Set D.Generator) :
    Equivalence fun or or' : D.Orientations => D.AreEquivalent or or' G :=
  ⟨fun _ _ _ _ _ _ _ _ _ _ _ => rfl,
    fun h x hx φ J r b h0 h1 h2 h3 => (h x hx φ J r b h0 h1 h2 h3).symm,
    fun h h' x hx φ J r b h0 h1 h2 h3 =>
      (h x hx φ J r b h0 h1 h2 h3).trans (h' x hx φ J r b h0 h1 h2 h3)⟩

/-- Equivalence on more generators gives equivalence on fewer. -/
theorem AreEquivalent.mono {G G' : Set D.Generator} (h : G' ⊆ G) {or or' : D.Orientations}
    (he : D.AreEquivalent or or' G) : D.AreEquivalent or or' G' :=
  fun x hx => he x (h hx)

/-- Outside genus one the compared classes are exactly the periodic ones, as in the source. -/
theorem isComparedClass_iff_of_genus_ne_one (hg : D.genus ≠ 1) {x : D.Generator}
    (φ : WhitneyClass (torus (Set.range ∘ D.lower)) (torus (Set.range ∘ D.upper))
      (x : D.SymProduct) x) :
    D.IsComparedClass x φ ↔ HasClassMultiplicity SymmetricProductSpace.mk (Set.range ∘ D.lower)
      (Set.range ∘ D.upper) D.basepoint φ 0 :=
  or_iff_left hg

/-- In genus one every class from a generator to itself is compared, also one through the
basepoint, as on a diagram of `S¹ × S²` with the basepoint in a bigon. -/
theorem isComparedClass_of_genus_eq_one (hg : D.genus = 1) {x : D.Generator}
    (φ : WhitneyClass (torus (Set.range ∘ D.lower)) (torus (Set.range ∘ D.upper))
      (x : D.SymProduct) x) : D.IsComparedClass x φ :=
  Or.inr hg

/-- Changing the orientations at the generators gives an equivalent system, which differs from the
first on the classes between two distinct generators. -/
theorem AreEquivalent.exists_reversed (or : D.Orientations) {x y : D.Generator} (hxy : x ≠ y) :
    ∃ or' : D.Orientations, (∀ G, D.AreEquivalent or or' G) ∧
      ∀ (φ : WhitneyClass (torus (Set.range ∘ D.lower)) (torus (Set.range ∘ D.upper))
          (x : D.SymProduct) y) J r b,
        CoherentOrientation.sign or' φ J r b = -CoherentOrientation.sign or φ J r b := by
  classical
  refine ⟨FloerAnalysis.Orientation.changeAtGenerators or fun z => if z = x then -1 else 1,
    fun G z _ φ J r b _ _ _ _ =>
      (FloerAnalysis.Orientation.changeAtGenerators_sign_self or _ φ J r b).symm,
    fun φ J r b => ?_⟩
  simp [FloerAnalysis.Orientation.changeAtGenerators, hxy.symm]

/-- Systems that differ on some framed operator of a periodic class are inequivalent. -/
theorem not_areEquivalent {G : Set D.Generator} {or or' : D.Orientations} {x : D.Generator}
    (hx : x ∈ G) {φ : WhitneyClass (torus (Set.range ∘ D.lower)) (torus (Set.range ∘ D.upper))
      (x : D.SymProduct) x} {J : D.StructurePath}
    {r : StripRep (D.genus + 1 - 1) D.SymProduct} {b : StripBorder (D.genus + 1 - 1)}
    (hφ : HasClassMultiplicity SymmetricProductSpace.mk (Set.range ∘ D.lower)
      (Set.range ∘ D.upper) D.basepoint φ 0)
    (hJ : IsNearlySymmetricPathFor SymmetricProductSpace.mk D.nearDiagonal D.metric J)
    (hr : r.IsOver φ)
    (hb : b.IsFraming (r.operator J) (stripSections (D.genus + 1 - 1))
      (stripTargets (D.genus + 1 - 1)) (stripForms (D.genus + 1 - 1)))
    (h : CoherentOrientation.sign or' φ J r b = -CoherentOrientation.sign or φ J r b) :
    ¬ D.AreEquivalent or or' G := by
  intro he
  have e := he x hx φ J r b (Or.inl hφ) hJ hr hb
  rw [h] at e
  rcases CoherentOrientation.sign_eq_one_or or φ J r b hJ hr hb with s | s <;> omega

/-- Twisting by a character of the classes that is `-1` at a periodic class with a framed operator
gives an inequivalent system; by one that is `1` at every class from a generator to itself, an
equivalent one. -/
theorem areEquivalent_twist_iff (or : D.Orientations)
    (χ : ∀ ⦃x y : D.Generator⦄, WhitneyClass (torus (Set.range ∘ D.lower))
      (torus (Set.range ∘ D.upper)) (x : D.SymProduct) y → ℤˣ) (hglue hsphere)
    (G : Set D.Generator) :
    D.AreEquivalent or (FloerAnalysis.Orientation.twist or χ hglue hsphere) G ↔
      ∀ x ∈ G, ∀ (φ : WhitneyClass (torus (Set.range ∘ D.lower)) (torus (Set.range ∘ D.upper))
          (x : D.SymProduct) x),
        D.IsComparedClass x φ →
        (∃ (J : D.StructurePath) (r : StripRep (D.genus + 1 - 1) D.SymProduct)
          (b : StripBorder (D.genus + 1 - 1)),
          IsNearlySymmetricPathFor SymmetricProductSpace.mk D.nearDiagonal D.metric J ∧
            r.IsOver φ ∧ b.IsFraming (r.operator J) (stripSections (D.genus + 1 - 1))
              (stripTargets (D.genus + 1 - 1)) (stripForms (D.genus + 1 - 1))) →
        χ φ = 1 := by
  refine ⟨fun h x hx φ hφ ⟨J, r, b, hJ, hr, hb⟩ => ?_, fun h x hx φ J r b hφ hJ hr hb => ?_⟩
  · have e : CoherentOrientation.sign or φ J r b =
        χ φ * CoherentOrientation.sign or φ J r b := h x hx φ J r b hφ hJ hr hb
    rcases Int.units_eq_one_or (χ φ) with h1 | h1
    · exact h1
    · rw [h1] at e
      rcases CoherentOrientation.sign_eq_one_or or φ J r b hJ hr hb with s | s <;> simp [s] at e
  · change _ = (χ φ : ℤ) * CoherentOrientation.sign or φ J r b
    rw [h x hx φ hφ ⟨J, r, b, hJ, hr, hb⟩]
    simp

section PositiveGenus

open FloerAnalysis FurtherTheory.OrientationSystems

variable {N : Type} [TopologicalSpace N] [T2Space N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
  {o : Manifold.Orientation (𝓡 3) N} {D : AnalyticDiagram o} {or or' : D.Orientations}

/-- The second system differs from the first over the class `φ` by the sign `ε`: on the framed
operators of all nearly symmetric paths and representatives. -/
def DiffersBy (or or' : D.Orientations) {x y : D.Generator}
    (φ : WhitneyClass (torus (Set.range ∘ D.lower)) (torus (Set.range ∘ D.upper))
      (x : D.SymProduct) y) (ε : ℤˣ) : Prop :=
  ∀ (J : D.StructurePath) (r : StripRep (D.genus + 1 - 1) D.SymProduct)
    (b : StripBorder (D.genus + 1 - 1)),
    IsNearlySymmetricPathFor SymmetricProductSpace.mk D.nearDiagonal D.metric J → r.IsOver φ →
    b.IsFraming (r.operator J) (stripSections (D.genus + 1 - 1))
      (stripTargets (D.genus + 1 - 1)) (stripForms (D.genus + 1 - 1)) →
    CoherentOrientation.sign or' φ J r b = ε * CoherentOrientation.sign or φ J r b

/-- The same, by the ratio of the two systems. -/
theorem differsBy_iff (hg : 0 < D.genus) {x y : D.Generator}
    {φ : WhitneyClass (torus (Set.range ∘ D.lower)) (torus (Set.range ∘ D.upper))
      (x : D.SymProduct) y} {ε : ℤˣ} : DiffersBy or or' φ ε ↔ ratio or or' φ = ε :=
  ⟨fun h => ratio_eq hg fun J r hJ hr b hb => h J r b hJ hr hb,
    fun h J r b hJ hr hb => h ▸ hasSignRatio_ratio hg or or' φ J r hJ hr b hb⟩

/-- **Two systems differ over each class by one sign.** -/
theorem existsUnique_differsBy (hg : 0 < D.genus) (or or' : D.Orientations) {x y : D.Generator}
    (φ : WhitneyClass (torus (Set.range ∘ D.lower)) (torus (Set.range ∘ D.upper))
      (x : D.SymProduct) y) : ∃! ε : ℤˣ, DiffersBy or or' φ ε := by
  simp only [differsBy_iff hg]
  exact existsUnique_eq'

/-- **Coherence excludes signs**: the opposites of the signs of a system are no system, as signs
multiply when disks are glued. -/
theorem not_exists_opposite (hg : 0 < D.genus) (or : D.Orientations) (x : D.Generator) :
    ¬ ∃ or' : D.Orientations, ∀ φ : WhitneyClass (torus (Set.range ∘ D.lower))
      (torus (Set.range ∘ D.upper)) (x : D.SymProduct) x, DiffersBy or or' φ (-1) := by
  rintro ⟨or', h⟩
  exact FurtherTheory.OrientationSystems.not_exists_opposite hg or x
    ⟨or', fun φ J r hJ hr b hb => h φ J r b hJ hr hb⟩

/-- **A complete set of paths determines a system** (Definition 3.12): two systems that are
equivalent at a generator `x₀` and agree over one class from it to each generator in `G` agree over
all classes between generators in `G`. -/
theorem differsBy_one_of_paths (hg : 0 < D.genus) {x₀ : D.Generator} {G : Set D.Generator}
    (h : D.AreEquivalent or or' {x₀})
    (θ : ∀ y : D.Generator, y ∈ G → WhitneyClass (torus (Set.range ∘ D.lower))
      (torus (Set.range ∘ D.upper)) (x₀ : D.SymProduct) y)
    (hθ : ∀ y hy, DiffersBy or or' (θ y hy) 1) {x y : D.Generator} (hx : x ∈ G) (hy : y ∈ G)
    (φ : WhitneyClass (torus (Set.range ∘ D.lower)) (torus (Set.range ∘ D.upper))
      (x : D.SymProduct) y) : DiffersBy or or' φ 1 := by
  simp only [differsBy_iff hg] at hθ ⊢
  obtain ⟨ψ, -, hψ⟩ := exists_inverse hg (θ y hy)
  have e := (areEquivalent_iff_ratio hg).1 h x₀ rfl
    (juxtapose (juxtapose (θ x hx) φ) ψ)
  rwa [ratio_juxtapose hg (x := x₀) (y := y) (z := x₀),
    ratio_juxtapose hg (x := x₀) (y := x) (z := y), hψ, hθ, hθ, one_mul, mul_one] at e

/-- **There are `2 ^ b` systems up to equivalence** when the periodic domains have a basis of `b`
elements, as `H¹(Y; ℤ)` has for a manifold `Y` with first Betti number `b`. -/
theorem card_quot_areEquivalent (hg : 0 < D.genus) {b : ℕ} {P : Fin b → D.Surface → ℤ}
    (hP : IsPeriodicBasis D P) {G : Set D.Generator} (hG : G.Nonempty)
    (hjoin : ∀ x ∈ G, ∀ y ∈ G, Nonempty (WhitneyClass (torus (Set.range ∘ D.lower))
      (torus (Set.range ∘ D.upper)) (x : D.SymProduct) y)) :
    Nat.card (Quot fun or or' : D.Orientations => D.AreEquivalent or or' G) = 2 ^ b :=
  FurtherTheory.OrientationSystems.card_quot_areEquivalent hg hP hG hjoin

/-- **Lemma 4.16**: equivalent systems have isomorphic homology over `ℤ[U]`, in every flavour, on
generators that are joined by classes, as those of a `Spin^c` structure are. -/
theorem AreEquivalent.nonempty_equiv (hg : 0 < D.genus) {G : Set D.Generator}
    (hjoin : ∀ x ∈ G, ∀ y ∈ G, Nonempty (WhitneyClass (torus (Set.range ∘ D.lower))
      (torus (Set.range ∘ D.upper)) (x : D.SymProduct) y))
    (h : D.AreEquivalent or or' G) (J : D.StructurePath) (f : Flavour) :
    Nonempty (D.integralHomology or J f G ≃ₗ[Polynomial ℤ] D.integralHomology or' J f G) :=
  nonempty_integralHomology_equiv hg hjoin h J f

/-- If only one class goes from each generator to itself, all systems are equivalent. -/
theorem areEquivalent_of_subsingleton (hg : 0 < D.genus) (or or' : D.Orientations)
    (h : ∀ x : D.Generator, Subsingleton (WhitneyClass (torus (Set.range ∘ D.lower))
      (torus (Set.range ∘ D.upper)) (x : D.SymProduct) x)) : D.AreEquivalent or or' Set.univ := by
  refine (areEquivalent_iff_ratio hg).2 fun x _ φ => ?_
  have e := ratio_juxtapose hg (or := or) (or₂ := or') (x := x) (y := x) (z := x) φ φ
  rw [show juxtapose φ φ = φ from (h x).elim _ _] at e
  exact mul_eq_left.1 e.symm

/-- **Value** (the 3-sphere, genus one): all systems on the standard diagram are equivalent, as only
the constant class goes from the generator to itself. -/
theorem areEquivalent_cliffordDiagram {ι} (hι)
    (or or' : (cliffordDiagram (ι := ι) hι).Orientations) :
    (cliffordDiagram hι).AreEquivalent or or' Set.univ :=
  areEquivalent_of_subsingleton Nat.one_pos or or' fun x =>
    subsingleton_class_clifford TorusSphereMaps.range_lowerCircle TorusSphereMaps.range_upperCircle
      (x.1 : SymmetricProductSpace AngleTorus 1) x.1

/-- The same with the basepoint `(1, 1)`. -/
theorem areEquivalent_cliffordBase (or or' : StabilisationExample.cliffordBase.Orientations) :
    StabilisationExample.cliffordBase.AreEquivalent or or' Set.univ :=
  areEquivalent_of_subsingleton Nat.one_pos or or' fun x =>
    subsingleton_class_clifford TorusSphereMaps.range_lowerCircle TorusSphereMaps.range_upperCircle
      (x.1 : SymmetricProductSpace AngleTorus 1) x.1

end PositiveGenus

section SphereCircle

open FloerAnalysis FurtherTheory.OrientationSystems FurtherTheory.OrientationSystems.SphereCircle

attribute [local instance] SphereCircleModel.fact_finrank SphereCircleModel.chartedSpace
  SphereCircleModel.isManifold

/-- The diagram of genus one of `S² × S¹` with two generators, joined by two bigons, and the
basepoint outside the bigons. -/
noncomputable abbrev sphereCircle : AnalyticDiagram SphereCircleModel.orientation :=
  SphereCircleFinger.diagram SphereCircleFinger.inclusion_torusBasepoint_mem

/-- The class of one of the two bigons of this diagram. -/
noncomputable abbrev bigonOf (s : Bool) :
    WhitneyClass (torus (Set.range ∘ sphereCircle.lower)) (torus (Set.range ∘ sphereCircle.upper))
      (source SphereCircleFinger.inclusion_torusBasepoint_mem : sphereCircle.SymProduct)
      (target SphereCircleFinger.inclusion_torusBasepoint_mem) :=
  theta SphereCircleFinger.inclusion_torusBasepoint_mem s

/-- **The systems on `S² × S¹`**: given one system, all signs over the two bigons occur, and they
determine the system. -/
theorem sphereCircle_orientations (or : sphereCircle.Orientations) (ε : Bool → ℤˣ) :
    (∃ or' : sphereCircle.Orientations, ∀ s, DiffersBy or or' (bigonOf s) (ε s)) ∧
      ∀ or' or'' : sphereCircle.Orientations, (∀ s, DiffersBy or or' (bigonOf s) (ε s)) →
        (∀ s, DiffersBy or or'' (bigonOf s) (ε s)) → ∀ (x y : sphereCircle.Generator)
          (φ : WhitneyClass (torus (Set.range ∘ sphereCircle.lower))
            (torus (Set.range ∘ sphereCircle.upper)) (x : sphereCircle.SymProduct) y),
          DiffersBy or' or'' φ 1 := by
  have hg : 0 < sphereCircle.genus := Nat.one_pos
  simp only [differsBy_iff hg]
  refine ⟨exists_ratio_theta_eq or ε, fun or' or'' h h' x y φ =>
    ratio_eq_one_of_theta (fun s => ?_) φ⟩
  have e := ratio_mul_ratio hg or or' or'' (bigonOf s)
  rw [h, h'] at e
  exact mul_eq_left.1 e

/-- **Equivalence on `S² × S¹`**: the systems that differ by one sign over both bigons. -/
theorem sphereCircle_areEquivalent_iff (or or' : sphereCircle.Orientations) :
    sphereCircle.AreEquivalent or or' Set.univ ↔ ∃ ε, ∀ s, DiffersBy or or' (bigonOf s) ε := by
  simp only [differsBy_iff (D := sphereCircle) Nat.one_pos]
  exact areEquivalent_iff_ratio_theta.trans ⟨fun h => ⟨_, fun s => by cases s; exacts [rfl, h]⟩,
    fun ⟨ε, h⟩ => (h true).trans (h false).symm⟩

/-- **The homology depends on the system**: at the complex structure the hat group of `S² × S¹` is
`ℤ²` for the systems of one class and `ℤ/2` for those of the other. -/
theorem sphereCircle_hat :
    (∀ or or' : sphereCircle.Orientations, sphereCircle.AreEquivalent or or' Set.univ ↔
      Nonempty (hatGroup _ or ≃+ hatGroup _ or')) ∧
    (∃ or : sphereCircle.Orientations, Nonempty (hatGroup _ or ≃+ ℤ × ℤ)) ∧
    ∃ or : sphereCircle.Orientations, Nonempty (hatGroup _ or ≃+ ZMod 2) :=
  areEquivalent_iff_nonempty_hat_equiv _ FloerTheory.SphereCircleVertex.torusBasepoint_notMem.1
    FloerTheory.SphereCircleVertex.torusBasepoint_notMem.2

/-- **There are two systems up to equivalence** on the diagram of `S² × S¹`, for every basepoint,
also for one inside a bigon, where only the constant class avoids the basepoint. -/
theorem sphereCircle_card {z : AngleTorus} (hz) :
    Nat.card (Quot fun or or' : (SphereCircleFinger.diagram (z := z) hz).Orientations =>
      (SphereCircleFinger.diagram hz).AreEquivalent or or' Set.univ) = 2 := by
  have hg : 0 < (SphereCircleFinger.diagram hz).genus := Nat.one_pos
  obtain ⟨or⟩ : Nonempty (SphereCircleFinger.diagram hz).Orientations :=
    (SphereCircleFinger.diagram hz).nonempty_orientations
  have hu : ∀ a b c d : ℤˣ, c = d ↔ a * c * (b * d) = a * b := fun a b c d => by
    rw [mul_mul_mul_comm, mul_eq_left, mul_eq_one_iff_eq_inv, Int.units_inv_eq_self]
  let F : (SphereCircleFinger.diagram hz).Orientations → ℤˣ := fun or' =>
    ratio or or' (theta hz true) * ratio or or' (theta hz false)
  have hF : ∀ or' or'' : (SphereCircleFinger.diagram hz).Orientations,
      (SphereCircleFinger.diagram hz).AreEquivalent or' or'' Set.univ ↔ F or'' = F or' := by
    intro or' or''
    refine areEquivalent_iff_ratio_theta.trans ?_
    change _ ↔ ratio or or'' (theta hz true) * ratio or or'' (theta hz false) = _
    rw [← ratio_mul_ratio hg or or' or'' (theta hz true),
      ← ratio_mul_ratio hg or or' or'' (theta hz false)]
    exact hu _ _ _ _
  refine (Nat.card_eq_of_bijective
    (Quot.lift F fun or' or'' h => ((hF or' or'').1 h).symm) ⟨?_, fun ε => ?_⟩).trans
      (by rw [Nat.card_eq_fintype_card, Fintype.card_units_int])
  · rintro ⟨o₁⟩ ⟨o₂⟩ h
    exact Quot.sound ((hF o₁ o₂).2 h.symm)
  · obtain ⟨o₁, h⟩ := exists_ratio_theta_eq or fun s => cond s ε 1
    exact ⟨Quot.mk _ o₁, (congrArg₂ (· * ·) (h true) (h false)).trans (mul_one ε)⟩

end SphereCircle

end IntegralHomologySanity

end HeegaardFloer
