/-
Tests of the signs of curves pushed into the first handlebody of a Heegaard splitting.
-/
import Canon.Export.TQFT.CollarSign
import Canon.Lemmas.Export.TQFT.CollarSignExamples
import Canon.Lemmas.Surface.LevelLink
import Canon.Lemmas.Topology.InvarianceOfDomainPlane
import Canon.Lemmas.WRT.CliffordSplitting
import Canon.Lemmas.WRT.HeegaardConstruction
import Canon.Surface.Torus

/-!
# Tests for `Export.collarSign`

* The empty system has the sign `1`, and so has every system at a constant map.
* The signs depend on the map only up to homotopy and are multiplicative in it.
* The sign of a system is the product of the signs of its curves, and sees neither their
  directions nor the height of the push.
* On the Clifford torus the longitude of the first solid torus has the sign `-1` at some map and
  the meridian has the sign `1` there; so have two parallel longitudes.
-/

noncomputable section

namespace Export.CollarSignSanity

open scoped Manifold ContDiff

variable {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  {G₀ : Type*} [TopologicalSpace G₀] {J : ModelWithCorners ℝ E₀ G₀}
  {F : Type*} [TopologicalSpace F] [ChartedSpace G₀ F] [IsManifold J ∞ F]
  {oF : Manifold.Orientation J F} {g n : ℕ}

/-- The empty system of curves has the sign `1`. -/
theorem collarSign_empty (s : WRT.HeegaardSplitting oF g) (C : Knot.Link J F 0)
    (f : C(s.lower, Circle)) : collarSign s C f = 1 :=
  Export.collarSign_of_isEmpty s C f

/-- At a constant map every system of curves has the sign `1`. -/
theorem collarSign_const (s : WRT.HeegaardSplitting oF g) (C : Knot.Link J F n) (c : Circle) :
    collarSign s C (ContinuousMap.const _ c) = 1 :=
  Export.collarSign_const s C c

/-- The sign depends on the map only up to homotopy. -/
theorem collarSign_eq_of_homotopic (s : WRT.HeegaardSplitting oF g) (C : Knot.Link J F n)
    {f f' : C(s.lower, Circle)} (h : f.Homotopic f') : collarSign s C f = collarSign s C f' :=
  Export.collarSign_eq_of_homotopic s C h

/-- The sign is multiplicative in the map. -/
theorem collarSign_mul (s : WRT.HeegaardSplitting oF g) (C : Knot.Link J F n)
    (f f' : C(s.lower, Circle)) :
    collarSign s C (f * f') = collarSign s C f * collarSign s C f' :=
  Export.collarSign_mul s C f f'

/-- The sign of a system is the product of the signs of its curves. -/
theorem collarSign_eq_prod (s : WRT.HeegaardSplitting oF g) (C : Knot.Link J F n)
    (f : C(s.lower, Circle)) : collarSign s C f = ∏ i, collarSign s (C.component i) f := by
  have h : ∀ i, collarSign s (C.component i) f =
      (-1) ^ Circle.degree (f.comp (pushedLoop s C i)) := fun i => by
    rw [collarSign, Fin.sum_univ_one]
    rfl
  simp only [h]
  exact map_sum (AddMonoidHom.mk' (fun k : ℤ => Additive.ofMul ((-1 : ℤˣ) ^ k))
    fun a b => congrArg Additive.ofMul (zpow_add _ a b)) _ _

/-- The sign does not see the directions of the curves. -/
theorem collarSign_eq_of_reverse (s : WRT.HeegaardSplitting oF g) (C C' : Knot.Link J F n)
    (f : C(s.lower, Circle)) (h : ∀ i, (∀ t, C' i t = C i t) ∨ ∀ t, C' i t = C i (-t)) :
    collarSign s C' f = collarSign s C f :=
  Export.collarSign_eq_of_reverse s C C' f h

/-- The sign does not depend on the negative height of the push. -/
theorem collarSign_eq_of_height (s : WRT.HeegaardSplitting oF g) (C : Knot.Link J F n)
    (f : C(s.lower, Circle)) {τ : ℝ} (hτ : τ < 0) (ℓ : Fin n → C(Circle, s.lower))
    (hℓ : ∀ i t, (ℓ i (Circle.exp t) : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
      s.bicollar (C i t, τ)) :
    collarSign s C f = (-1) ^ ∑ i, Circle.degree (f.comp (ℓ i)) :=
  Export.collarSign_eq_of_height s C f hτ ℓ hℓ

section Clifford

open WRT

/-- Exchanging the factors of the torus has injective differentials. -/
theorem injective_mfderiv_swap (x : Circle × Circle) :
    Function.Injective (mfderiv ((𝓡 1).prod (𝓡 1)) ((𝓡 1).prod (𝓡 1))
      (Prod.swap : Circle × Circle → Circle × Circle) x) := by
  have h : ContMDiff ((𝓡 1).prod (𝓡 1)) ((𝓡 1).prod (𝓡 1)) ∞
      (Prod.swap : Circle × Circle → Circle × Circle) := contMDiff_snd.prodMk contMDiff_fst
  have hm := mfderiv_comp x ((h.mdifferentiable (by simp)) x.swap)
    ((h.mdifferentiable (by simp)) x)
  rw [show (Prod.swap ∘ Prod.swap : Circle × Circle → Circle × Circle) = id from
    funext Prod.swap_swap, mfderiv_id] at hm
  intro v w hvw
  have := congrArg (fun L => (L v, L w)) hm
  simp only [ContinuousLinearMap.comp_apply, hvw] at this
  exact (congrArg Prod.fst this).trans (congrArg Prod.snd this).symm

/-- The longitude of the first solid torus on the Clifford torus. -/
def longitude (a : Circle) : Knot.Link ((𝓡 1).prod (𝓡 1)) (Circle × Circle) 1 :=
  Surface.LevelLink.levelLink (𝓡 1) (fun _ => a) (Function.injective_of_subsingleton _)

/-- The meridian of the first solid torus on the Clifford torus. -/
def meridian (a : Circle) : Knot.Link ((𝓡 1).prod (𝓡 1)) (Circle × Circle) 1 :=
  (longitude a).map Prod.swap (contMDiff_snd.prodMk contMDiff_fst) Prod.swap_injective
    injective_mfderiv_swap

/-- A Heegaard splitting with the first solid torus and the collar of the Clifford torus. -/
theorem exists_clifford : ∃ s : HeegaardSplitting Surface.torusOrientation 1,
    s.lower = Clifford.lower ∧ s.bicollar = Clifford.bicollar := by
  obtain ⟨oN, hoN⟩ := Clifford.exists_preserves_bicollar Surface.torusOrientation
  exact ⟨HeegaardSplitting.ofIsHeegaardSplitting oN Clifford.lower Clifford.upper Clifford.bicollar
    Clifford.isHeegaardSplitting Clifford.isLocalDiffeomorph_bicollar Clifford.injective_bicollar
    hoN Clifford.image_bicollar_zero
    (fun p t ht => (Clifford.bicollar_mem_lower_iff (p, t)).2 ht)
    fun p t ht => (Clifford.bicollar_mem_upper_iff (p, t)).2 ht, rfl, rfl⟩

/-- At some map the longitude has the sign `-1` and the meridian the sign `1`; there two
parallel longitudes have the sign `1`. -/
theorem exists_collarSign_longitude (s : HeegaardSplitting Surface.torusOrientation 1)
    (hl : s.lower = Clifford.lower) (hb : s.bicollar = Clifford.bicollar) (a b : Circle)
    (hab : a ≠ b) :
    ∃ f : C(s.lower, Circle), collarSign s (longitude a) f = -1 ∧
      collarSign s (meridian a) f = 1 ∧
      collarSign s (Surface.LevelLink.levelLink (𝓡 1) ![a, b]
        (Surface.LevelLink.injective_pair hab)) f = 1 := by
  have hne : ∀ x : s.lower,
      Clifford.coord₁ ((x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
        EuclideanSpace ℝ (Fin 4)) ≠ 0 := fun x => by
    rw [← Clifford.normSq₁_pos_iff]
    have hx : (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∈ Clifford.lower := hl ▸ x.2
    change Clifford.normSq₂ _ < Clifford.normSq₁ _ at hx
    exact lt_of_le_of_lt (by unfold Clifford.normSq₂; positivity) hx
  let f : C(s.lower, Circle) := Circle.unitDirection
    ⟨fun x => Clifford.coord₁ ((x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
      EuclideanSpace ℝ (Fin 4)), (Complex.equivRealProdCLM.symm.continuous.comp
        ((PiLp.continuous_apply 2 (fun _ : Fin 4 => ℝ) 0).prodMk
          (PiLp.continuous_apply 2 (fun _ : Fin 4 => ℝ) 1))).comp
      (continuous_subtype_val.comp continuous_subtype_val)⟩ hne
  have hval : ∀ (q : Circle × Circle) (h : s.bicollar (q, -1 / 2) ∈ s.lower),
      f ⟨s.bicollar (q, -1 / 2), h⟩ = q.1 := fun q h => by
    have hw : 0 < √(1 - Clifford.weight (-1 / 2)) :=
      Real.sqrt_pos.2 (by linarith [Clifford.weight_lt_one (-1 / 2)])
    apply Circle.ext
    show Clifford.coord₁ (s.bicollar (q, -1 / 2) : EuclideanSpace ℝ (Fin 4)) /
      (‖Clifford.coord₁ (s.bicollar (q, -1 / 2) : EuclideanSpace ℝ (Fin 4))‖ : ℂ) = _
    rw [hb, Clifford.coord₁_bicollar, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
      Real.norm_of_nonneg hw.le]
    rw [mul_div_right_comm, div_self (by exact_mod_cast hw.ne'), one_mul]
  have hdeg : ∀ (m : ℕ) (C : Knot.Link ((𝓡 1).prod (𝓡 1)) (Circle × Circle) m) (i : Fin m)
      (φ : C(Circle, Circle)), (∀ t, (C i t).1 = φ (Circle.exp t)) →
      Circle.degree (f.comp (pushedLoop s C i)) = Circle.degree φ := fun m C i φ hφ => by
    refine congrArg Circle.degree (ContinuousMap.ext fun z => ?_)
    obtain ⟨t, rfl⟩ := Knot.exists_exp_eq z
    rw [ContinuousMap.comp_apply, pushedLoop]
    exact (congrArg f (Knot.curveLoop_exp _ _ _ t)).trans ((hval _ _).trans (hφ t))
  refine ⟨f, ?_, ?_, ?_⟩
  · simp only [collarSign, Fin.sum_univ_one,
      hdeg 1 (longitude a) 0 (ContinuousMap.id Circle) (fun t => rfl), Circle.degree_id, zpow_one]
  · simp only [collarSign, Fin.sum_univ_one,
      hdeg 1 (meridian a) 0 (ContinuousMap.const Circle a) (fun t => rfl), Circle.degree_const,
      zpow_zero]
  · simp only [collarSign, Fin.sum_univ_two,
      hdeg 2 (Surface.LevelLink.levelLink (𝓡 1) ![a, b] (Surface.LevelLink.injective_pair hab)) 0
        (ContinuousMap.id Circle) (fun t => rfl),
      hdeg 2 (Surface.LevelLink.levelLink (𝓡 1) ![a, b] (Surface.LevelLink.injective_pair hab)) 1
        (ContinuousMap.id Circle) (fun t => rfl), Circle.degree_id]
    rfl

/-- Some map gives a longitude of the first solid torus the sign `-1`. -/
theorem exists_collarSign_longitude_eq_neg_one
    (s : HeegaardSplitting Surface.torusOrientation 1) (hl : s.lower = Clifford.lower)
    (hb : s.bicollar = Clifford.bicollar) (a : Circle) :
    ∃ f : C(s.lower, Circle), collarSign s (Surface.LevelLink.levelLink (𝓡 1) (fun _ : Fin 1 => a)
      (Function.injective_of_subsingleton _)) f = -1 := by
  obtain ⟨f, h1, -⟩ := exists_collarSign_longitude s hl hb a (a * Circle.exp Real.pi) fun h => by
    have h1 : Circle.exp Real.pi = 1 := mul_left_cancel (h.symm.trans (mul_one a).symm)
    have h2 := congrArg Subtype.val h1
    norm_num [Circle.coe_exp, Complex.exp_pi_mul_I] at h2
  exact ⟨f, h1⟩

/-- The sign tells curves of different classes apart. -/
theorem collarSign_longitude_ne_meridian (a : Circle) :
    ∃ s : HeegaardSplitting Surface.torusOrientation 1,
      collarSign s (longitude a) ≠ collarSign s (meridian a) := by
  obtain ⟨s, hl, hb⟩ := exists_clifford
  obtain ⟨b, hb'⟩ : ∃ b : Circle, a ≠ b :=
    ⟨a * Circle.exp Real.pi, fun h => by
      have h1 : Circle.exp Real.pi = 1 := mul_left_cancel (h.symm.trans (mul_one a).symm)
      have h2 := congrArg Subtype.val h1
      norm_num [Circle.coe_exp, Complex.exp_pi_mul_I] at h2⟩
  obtain ⟨f, h1, h2, -⟩ := exists_collarSign_longitude s hl hb a b hb'
  exact ⟨s, fun h => by simpa [h1, h2] using congrFun h f⟩

/-- At the square of a map at which the longitude has the sign `-1` it has the sign `1`. -/
theorem collarSign_longitude_square (a : Circle) :
    ∃ (s : HeegaardSplitting Surface.torusOrientation 1) (f : C(s.lower, Circle)),
      collarSign s (longitude a) f = -1 ∧ collarSign s (longitude a) (f * f) = 1 := by
  obtain ⟨s, hl, hb⟩ := exists_clifford
  obtain ⟨f, hf⟩ := exists_collarSign_longitude_eq_neg_one s hl hb a
  refine ⟨s, f, hf, ?_⟩
  rw [collarSign_mul, show collarSign s (longitude a) f = -1 from hf]
  rfl

end Clifford

end Export.CollarSignSanity

end
