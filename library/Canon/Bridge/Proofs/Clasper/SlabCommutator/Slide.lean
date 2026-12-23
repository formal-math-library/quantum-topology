/-
Tangles slid through zigzags, towards Habiro's Theorem 5.12 on pure braid commutators.
-/
import Canon.Bridge.Proofs.Clasper.SlabCommutator.Plug
import Canon.Bridge.Proofs.Clasper.SlabCommutator.SleeveMap

/-!
# A tangle slid through a zigzag

A tangle of a sleeve lies above a tangle plugged into a zigzag that runs in the domain of the
sleeve.  It slides down through the zigzag to a place in the box, above what is plugged in, where
it has become the tangle of the passes carried along the sleeve.  In the same way a tangle below
slides up to below what is plugged in.

## Main definitions

* `Canon.SlabTangle.bandChart`: the chart of a box of vertical passes;
* `Canon.SlabTangle.IsZigzagBox`: a tangle with nothing but its passes in the heights of the box;
* `Canon.SlabTangle.sleeveTangle`, `Canon.SlabTangle.cableTangle`: the straight lines and the
  passes carried along a sleeve.

## Main results

* `Canon.SlabTangle.IsZigzagBox.stackOn_plug_isIsotopic`
* `Canon.SlabTangle.IsZigzagBox.plug_stackOn_isIsotopic`
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Function Filter
open Real (smoothTransition)

namespace Canon.SlabTangle

/-- Three-space. -/
private abbrev V := EuclideanSpace ℝ (Fin 3)

/-- Diffeomorphisms of the plane. -/
abbrev PlaneDiffeo : Type :=
  (ℝ × ℝ) ≃ₘ⟮𝓘(ℝ, ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ)⟯ (ℝ × ℝ)

variable {m n : ℕ}

/-- A map of the plane applied at every height. -/
def planarMap (f : ℝ × ℝ → ℝ × ℝ) (x : V) : V := !₂[(f (x 0, x 1)).1, (f (x 0, x 1)).2, x 2]

theorem planarMap_planarMap (f g : ℝ × ℝ → ℝ × ℝ) (x : V) :
    planarMap f (planarMap g x) = planarMap (f ∘ g) x := by
  simp [planarMap]

theorem planarMap_id (x : V) : planarMap id x = x := by
  ext j
  fin_cases j <;> simp [planarMap]

theorem contDiff_planarMap (π : PlaneDiffeo) : ContDiff ℝ ∞ (planarMap π) := by
  have hp : ∀ j : Fin 3, ContDiff ℝ ∞ fun x : V => x j := fun j =>
    (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff
  have hπ := π.contMDiff.contDiff.comp ((hp 0).prodMk (hp 1))
  refine contDiff_euclidean.2 fun j => ?_
  fin_cases j <;> simp [planarMap]
  exacts [hπ.fst, hπ.snd, hp 2]

theorem planarMap_symm_apply (π : PlaneDiffeo) (x : V) :
    planarMap π.symm (planarMap π x) = x := by
  rw [planarMap_planarMap, show (π.symm : ℝ × ℝ → ℝ × ℝ) ∘ π = id from funext π.symm_apply_apply,
    planarMap_id]

theorem planarMap_apply_symm (π : PlaneDiffeo) (x : V) :
    planarMap π (planarMap π.symm x) = x := by
  rw [planarMap_planarMap, show (π : ℝ × ℝ → ℝ × ℝ) ∘ π.symm = id from funext π.apply_symm_apply,
    planarMap_id]

theorem injective_fderiv_planarMap (π : PlaneDiffeo) (x : V) :
    Injective (fderiv ℝ (planarMap π) x) :=
  injective_fderiv_of_leftInverse ((contDiff_planarMap π).differentiable (by simp) _)
    ((contDiff_planarMap π.symm).differentiable (by simp) _) (planarMap_symm_apply π)

/-- The vertical line of the slot `p` carried by a map of the plane. -/
theorem planarMap_slot (f : ℝ × ℝ → ℝ × ℝ) (p : Fin m) (t : ℝ) :
    planarMap f !₂[(p : ℝ) + 1, 0, t] =
      !₂[(f ((p : ℝ) + 1, 0)).1, (f ((p : ℝ) + 1, 0)).2, t] := by
  simp [planarMap]

/-! ### Sleeves -/

/-- A sleeve seen in other coordinates of the plane. -/
theorem IsSlabMove.conj {W : Set (ℝ × ℝ)} {R : V → V} (hR : IsSlabMove (cylinder W) R)
    (π : PlaneDiffeo) :
    IsSlabMove (planarMap π ⁻¹' cylinder W) (planarMap π.symm ∘ R ∘ planarMap π) where
  isOpen := hR.isOpen.preimage (contDiff_planarMap π).continuous
  smooth := (contDiff_planarMap π.symm).comp_contDiffOn
    (hR.smooth.comp (contDiff_planarMap π).contDiffOn Subset.rfl)
  injOn x hx y hy e := (LeftInverse.injective (planarMap_symm_apply π))
    (hR.injOn hx hy (LeftInverse.injective (planarMap_apply_symm π) e))
  injective_fderiv x hx := by
    have h1 := (contDiff_planarMap π).differentiable (by simp) x
    have h2 : DifferentiableAt ℝ R (planarMap π x) :=
      (hR.smooth.contDiffAt (hR.isOpen.mem_nhds hx)).differentiableAt (by simp)
    rw [fderiv_comp x ((contDiff_planarMap π.symm).differentiable (by simp) _) (h2.comp x h1),
      fderiv_comp x h2 h1]
    exact (injective_fderiv_planarMap π.symm _).comp
      ((hR.injective_fderiv _ hx).comp (injective_fderiv_planarMap π x))
  mapsTo x hx hz := by
    have h := hR.mapsTo _ hx (by simpa [planarMap] using hz)
    simpa [planarMap] using h
  fixed := by
    obtain ⟨δ, hδ, hfix⟩ := hR.fixed
    refine ⟨δ, hδ, fun x hx hz => ?_⟩
    rw [comp_apply, comp_apply, hfix _ hx (by simpa [planarMap] using hz), planarMap_symm_apply]

/-- The straight lines carried along a sleeve. -/
def sleeveTangle {W : Set (ℝ × ℝ)} {R : V → V} (hR : IsSlabMove (cylinder W) R)
    (hline : ∀ i : Fin n, ((i : ℝ) + 1, (0 : ℝ)) ∈ W) : SlabTangle n 0 :=
  (straight n 0).moved hR fun i t => by simpa [cylinder] using hline i

/-- The passes at the places of the slots carried along a sleeve, seen in the box. -/
def cableTangle {W : Set (ℝ × ℝ)} {R : V → V} (hR : IsSlabMove (cylinder W) R) (π : PlaneDiffeo)
    (hplace : ∀ p : Fin m, π ((p : ℝ) + 1, 0) ∈ W) : SlabTangle m 0 :=
  (straight m 0).moved (hR.conj π) fun p t => by simpa [cylinder, planarMap] using hplace p

theorem cableTangle_toFun {W : Set (ℝ × ℝ)} {R : V → V} (hR : IsSlabMove (cylinder W) R)
    (π : PlaneDiffeo) (hplace : ∀ p : Fin m, π ((p : ℝ) + 1, 0) ∈ W) (p : Fin m) (t : ℝ) :
    (cableTangle hR π hplace).toFun p t =
      planarMap π.symm (R !₂[(π ((p : ℝ) + 1, 0)).1, (π ((p : ℝ) + 1, 0)).2, t]) := by
  simp [cableTangle, planarMap_slot]

/-! ### Sleeves drawn into the column -/

/-- The plane drawn towards the column of a box, to the degree `a x₂`. -/
private def colMove (m : ℕ) (a : ℝ → ℝ) (x : V) : V :=
  !₂[(1 - a (x 2)) * x 0 + a (x 2) * columnX m (x 0),
    (1 - a (x 2)) * x 1 + a (x 2) * columnY m (x 1), x 2]

private theorem deriv_mix {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (hd : ∀ t, 0 < deriv g t) {a : ℝ}
    (ha : a ∈ Icc (0 : ℝ) 1) (u : ℝ) :
    HasDerivAt (fun u => (1 - a) * u + a * g u) ((1 - a) + a * deriv g u) u ∧
      0 < (1 - a) + a * deriv g u := by
  have h := ((hasDerivAt_id u).const_mul (1 - a)).fun_add
    ((hg.differentiable (by simp) u).hasDerivAt.const_mul a)
  refine ⟨by simpa using h, ?_⟩
  rcases eq_or_lt_of_le ha.1 with h | h
  · simp [← h]
  · nlinarith [ha.2, mul_pos h (hd u)]

private theorem colMove_spec {a : ℝ → ℝ} (has : ContDiff ℝ ∞ a) (ha : ∀ z, a z ∈ Icc (0 : ℝ) 1) :
    ContDiff ℝ ∞ (colMove m a) ∧ Injective (colMove m a) ∧
      ∀ x, Injective (fderiv ℝ (colMove m a) x) := by
  obtain ⟨hX, hY, hXd, hYd, -, -, -, -⟩ := column_spec m
  have hp : ∀ j : Fin 3, ContDiff ℝ ∞ fun x : V => x j := fun j =>
    (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff
  have hs : ContDiff ℝ ∞ (colMove m a) := contDiff_euclidean.2 fun j => by
    fin_cases j <;> simp [colMove]
    exacts [((contDiff_const.sub (has.comp (hp 2))).mul (hp 0)).add
        ((has.comp (hp 2)).mul (hX.comp (hp 0))),
      ((contDiff_const.sub (has.comp (hp 2))).mul (hp 1)).add
        ((has.comp (hp 2)).mul (hY.comp (hp 1))), hp 2]
  have hmono : ∀ {g : ℝ → ℝ}, ContDiff ℝ ∞ g → (∀ t, 0 < deriv g t) → ∀ z : ℝ,
      StrictMono fun u => (1 - a z) * u + a z * g u := fun {g} hg hd z =>
    strictMono_of_deriv_pos fun u => by
      rw [(deriv_mix hg hd (ha z) u).1.deriv]
      exact (deriv_mix hg hd (ha z) u).2
  refine ⟨hs, fun x y e => ?_, fun x => (injective_iff_map_eq_zero _).2 fun v hv => ?_⟩
  · have e2 : x 2 = y 2 := by simpa [colMove] using congrArg (fun w : V => w 2) e
    have e0 := congrArg (fun w : V => w 0) e
    have e1 := congrArg (fun w : V => w 1) e
    simp [colMove, ← e2] at e0 e1
    ext j
    fin_cases j
    exacts [(hmono hX hXd _).injective e0, (hmono hY hYd _).injective e1, e2]
  · have hx : DifferentiableAt ℝ (colMove m a) x := hs.differentiable (by simp) x
    have hline : HasDerivAt (fun u : ℝ => x + u • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
    have hd : HasDerivAt (fun u : ℝ => colMove m a (x + u • v)) 0 0 := by
      have := (hx.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hline (by simp))
      rwa [hv] at this
    have h2 : v 2 = 0 := by
      have := hasDerivAt_coord hd 2
      simp only [colMove] at this
      simpa using ((((hasDerivAt_id (0 : ℝ)).mul_const (v 2)).const_add (x 2)).unique
        (by simpa using this))
    have key : ∀ (j : Fin 3) (g : ℝ → ℝ), ContDiff ℝ ∞ g → (∀ t, 0 < deriv g t) →
        (∀ u : ℝ, colMove m a (x + u • v) j =
          (1 - a (x 2)) * (x j + u * v j) + a (x 2) * g (x j + u * v j)) → v j = 0 := by
      intro j g hg hd' he
      have h := ((deriv_mix hg hd' (ha (x 2)) (x j + 0 * v j)).1.comp (0 : ℝ)
        (((hasDerivAt_id (0 : ℝ)).mul_const (v j)).const_add (x j)))
      have := (hasDerivAt_coord hd j).congr_of_eventuallyEq
        (.of_forall fun u => (he u).symm) |>.unique h
      simpa [(deriv_mix hg hd' (ha (x 2)) _).2.ne'] using this.symm
    ext j
    fin_cases j
    · exact key 0 _ hX hXd fun u => by simp [colMove, h2]
    · exact key 1 _ hY hYd fun u => by simp [colMove, h2]
    · exact h2

/-- A sleeve is joined to one that draws the passes into the column of the box. -/
theorem exists_squeezed_sleeve {W : Set (ℝ × ℝ)} {R : V → V} (hR : IsSlabMove (cylinder W) R)
    (π : PlaneDiffeo) (hplace : ∀ p : Fin m, π ((p : ℝ) + 1, 0) ∈ W) :
    ∃ R' : ℝ → V → V, (∀ s, IsSlabMove (cylinder W) (R' s)) ∧
      ContDiffOn ℝ ∞ (fun q : ℝ × V => R' q.1 q.2) (univ ×ˢ cylinder W) ∧
      (∃ δ > (0 : ℝ), ∀ s, ∀ x ∈ cylinder W, x 2 < δ ∨ 1 - δ < x 2 → R' s x = x) ∧
      (∀ x, R' 0 x = R x) ∧
      ∀ (p : Fin m) (t : ℝ), R' 1 !₂[(π ((p : ℝ) + 1, 0)).1, (π ((p : ℝ) + 1, 0)).2, t] =
        planarMap π
        !₂[columnX m ((cableTangle hR π hplace).toFun p t 0),
          columnY m ((cableTangle hR π hplace).toFun p t 1),
          (cableTangle hR π hplace).toFun p t 2] := by
  obtain ⟨ε, hε, hfix⟩ := hR.fixed
  obtain ⟨δ₀, hδ₀, hδ₀ε, hδ₀h⟩ : ∃ δ₀ > (0 : ℝ), δ₀ ≤ ε ∧ δ₀ ≤ 1 / 2 :=
    ⟨min ε (1 / 2), lt_min hε one_half_pos, min_le_left _ _, min_le_right _ _⟩
  set D := cableTangle hR π hplace with hD
  -- the heights of the passes between the ends
  obtain ⟨η, hη, hηle, hηD⟩ : ∃ η > (0 : ℝ), η ≤ δ₀ ∧
      ∀ p, ∀ t ∈ Icc δ₀ (1 - δ₀), D.toFun p t 2 ∈ Icc η (1 - η) := by
    have hcont : Continuous fun q : Fin m × ℝ => D.toFun q.1 q.2 2 :=
      continuous_prod_of_discrete_left.2 fun p => (contDiff_euclidean.1 (D.smooth p) 2).continuous
    have hmem : ∀ q ∈ (univ : Set (Fin m)) ×ˢ Icc δ₀ (1 - δ₀),
        (0 : ℝ) < min (D.toFun q.1 q.2 2) (1 - D.toFun q.1 q.2 2) := fun q hq => by
      have := D.mem_slab q.1 q.2 ⟨hδ₀.trans_le hq.2.1, by linarith [hq.2.2]⟩
      exact lt_min this.1 (by linarith [this.2])
    obtain ⟨η, hη, hle⟩ := (isCompact_univ.prod isCompact_Icc).exists_forall_le'
      (hcont.min (continuous_const.sub hcont)).continuousOn hmem
    refine ⟨min η δ₀, lt_min hη hδ₀, min_le_right _ _, fun p t ht => ?_⟩
    have h : η ≤ D.toFun p t 2 ∧ η ≤ 1 - D.toFun p t 2 := le_min_iff.1 (hle (p, t) ⟨mem_univ _, ht⟩)
    exact ⟨(min_le_left _ _).trans h.1, by linarith [min_le_left η δ₀, h.2]⟩
  set χ : ℝ → ℝ := fun z =>
    smoothTransition (2 * z / η - 1) * smoothTransition (2 * (1 - z) / η - 1)
    with hχ
  have hχs : ContDiff ℝ ∞ χ :=
    (smoothTransition.contDiff.comp (by fun_prop)).mul
      (smoothTransition.contDiff.comp (by fun_prop))
  have hχI : ∀ z, χ z ∈ Icc (0 : ℝ) 1 := fun z =>
    ⟨mul_nonneg (smoothTransition.nonneg _) (smoothTransition.nonneg _),
      mul_le_one₀ (smoothTransition.le_one _) (smoothTransition.nonneg _)
        (smoothTransition.le_one _)⟩
  have hχ0 : ∀ z, z < η / 2 ∨ 1 - η / 2 < z → χ z = 0 := fun z hz => by
    rcases hz with hz | hz <;> simp only [hχ]
    · rw [smoothTransition.zero_of_nonpos (x := 2 * z / η - 1), zero_mul]
      linarith [(div_le_one hη).2 (show 2 * z ≤ η by linarith)]
    · rw [smoothTransition.zero_of_nonpos (x := 2 * (1 - z) / η - 1), mul_zero]
      linarith [(div_le_one hη).2 (show 2 * (1 - z) ≤ η by linarith)]
  have hχ1 : ∀ z ∈ Icc η (1 - η), χ z = 1 := fun z hz => by
    simp only [hχ]
    rw [smoothTransition.one_of_one_le, smoothTransition.one_of_one_le, one_mul]
    · linarith [(le_div_iff₀ hη).2 (show 2 * η ≤ 2 * (1 - z) by linarith [hz.2])]
    · linarith [(le_div_iff₀ hη).2 (show 2 * η ≤ 2 * z by linarith [hz.1])]
  set a : ℝ → ℝ → ℝ := fun s z => smoothTransition s * χ z with ha
  have haI : ∀ s z, a s z ∈ Icc (0 : ℝ) 1 := fun s z =>
    ⟨mul_nonneg (smoothTransition.nonneg _) (hχI z).1,
      mul_le_one₀ (smoothTransition.le_one _) (hχI z).1 (hχI z).2⟩
  set C : ℝ → V → V := fun s x => planarMap π (colMove m (a s) (planarMap π.symm x)) with hC
  have hspec : ∀ s, ContDiff ℝ ∞ (colMove m (a s)) ∧ Injective (colMove m (a s)) ∧
      ∀ x, Injective (fderiv ℝ (colMove m (a s)) x) := fun s =>
    colMove_spec (contDiff_const.mul hχs) (haI s)
  have hCs : ∀ s, ContDiff ℝ ∞ (C s) := fun s =>
    (contDiff_planarMap π).comp ((hspec s).1.comp (contDiff_planarMap π.symm))
  have hC2 : ∀ s x, C s x 2 = x 2 := fun s x => by simp [hC, planarMap, colMove]
  have hC0 : ∀ s x, a s (x 2) = 0 → C s x = x := fun s x h => by
    have h' : a s (planarMap π.symm x 2) = 0 := by simpa [planarMap] using h
    have e : colMove m (a s) (planarMap π.symm x) = planarMap π.symm x := by
      ext j
      fin_cases j <;> simp [colMove, h']
    simp only [hC, e, planarMap_apply_symm]
  have hfixed : ∀ s, ∀ x ∈ cylinder W, x 2 < η / 2 ∨ 1 - η / 2 < x 2 → C s (R x) = x :=
    fun s x hx hz => by
      rw [hfix x hx (hz.imp (fun h => by linarith) fun h => by linarith), hC0]
      simp [ha, hχ0 _ hz]
  refine ⟨fun s x => C s (R x), fun s => ?_, ?_, ⟨η / 2, half_pos hη, hfixed⟩, fun x => hC0 0 _
    (by simp [ha]), fun p t => ?_⟩
  · refine ⟨hR.isOpen, (hCs s).comp_contDiffOn hR.smooth, fun x hx y hy e => hR.injOn hx hy
      ((LeftInverse.injective (planarMap_apply_symm π))
        ((hspec s).2.1 ((LeftInverse.injective (planarMap_symm_apply π)) e))), fun x hx => ?_,
      fun x hx hz => (hC2 s (R x)).symm ▸ hR.mapsTo x hx hz, η / 2, half_pos hη, hfixed s⟩
    have hd : DifferentiableAt ℝ R x :=
      (hR.smooth.contDiffAt (hR.isOpen.mem_nhds hx)).differentiableAt (by simp)
    show Injective (fderiv ℝ (planarMap π ∘ colMove m (a s) ∘ planarMap π.symm ∘ R) x)
    rw [fderiv_comp x ((contDiff_planarMap π).differentiable (by simp) _)
        (((hspec s).1.differentiable (by simp) _).comp x
          (((contDiff_planarMap π.symm).differentiable (by simp) _).comp x hd)),
      fderiv_comp x ((hspec s).1.differentiable (by simp) _)
        (((contDiff_planarMap π.symm).differentiable (by simp) _).comp x hd),
      fderiv_comp x ((contDiff_planarMap π.symm).differentiable (by simp) _) hd]
    exact (injective_fderiv_planarMap π _).comp (((hspec s).2.2 _).comp
      ((injective_fderiv_planarMap π.symm _).comp (hR.injective_fderiv x hx)))
  · have hp : ∀ j : Fin 3, ContDiff ℝ ∞ fun q : ℝ × V => planarMap π.symm q.2 j := fun j =>
      (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp
        ((contDiff_planarMap π.symm).comp contDiff_snd)
    obtain ⟨hX, hY, -⟩ := column_spec m
    have has : ContDiff ℝ ∞ fun q : ℝ × V => a q.1 (planarMap π.symm q.2 2) :=
      (smoothTransition.contDiff.comp contDiff_fst).mul (hχs.comp (hp 2))
    have hjoint : ContDiff ℝ ∞ fun q : ℝ × V => C q.1 q.2 :=
      (contDiff_planarMap π).comp (contDiff_euclidean.2 fun j => by
        fin_cases j <;> simp [colMove]
        exacts [((contDiff_const.sub has).mul (hp 0)).add (has.mul (hX.comp (hp 0))),
          ((contDiff_const.sub has).mul (hp 1)).add (has.mul (hY.comp (hp 1))), hp 2])
    exact hjoint.comp_contDiffOn (f := fun q : ℝ × V => (q.1, R q.2))
      (contDiff_fst.contDiffOn.prodMk
        (hR.smooth.comp contDiff_snd.contDiffOn fun q hq => (mem_prod.1 hq).2))
  · set y := R !₂[(π ((p : ℝ) + 1, 0)).1, (π ((p : ℝ) + 1, 0)).2, t] with hy
    have hDy : D.toFun p t = planarMap π.symm y := cableTangle_toFun hR π hplace p t
    rw [hDy]
    show planarMap π (colMove m (a 1) (planarMap π.symm y)) = _
    refine congrArg (planarMap π) ?_
    by_cases ht : t ∈ Icc δ₀ (1 - δ₀)
    · have h1 : χ (planarMap π.symm y 2) = 1 := hχ1 _ (hDy ▸ hηD p t ht)
      ext j
      fin_cases j <;> simp [colMove, ha, h1]
    · have hz : t < ε ∨ 1 - ε < t := by
        simp only [mem_Icc, not_and_or, not_le] at ht
        exact ht.imp (fun h => h.trans_le hδ₀ε) fun h => by linarith
      have hy' : y = planarMap π !₂[(p : ℝ) + 1, 0, t] := by
        rw [hy, hfix _ (by simpa [cylinder] using hplace p) (by simpa using hz), planarMap_slot]
      obtain ⟨-, -, -, -, -, -, hXp, hY0⟩ := column_spec m
      rw [hy', planarMap_symm_apply]
      ext j
      fin_cases j <;> simp [colMove, hXp, hY0]
      ring

/-! ### Zigzags -/

/-- The chart of a box of passes over the places of `π`, in the heights from `lo` to `hi`. -/
def bandChart (π : PlaneDiffeo) (lo hi : ℝ) (x : V) : V :=
  !₂[(π (x 0, x 1)).1, (π (x 0, x 1)).2, lo + (hi - lo) * ((x 2 + 1) / 3)]

/-- The tangle crosses the box of passes, and has nothing else in the heights of the box. -/
structure IsZigzagBox (π : PlaneDiffeo) (lo hi : ℝ) (m : ℕ) (Γ : SlabTangle n 0) : Prop where
  lt : lo < hi
  crosses : Crosses (bandChart π lo hi) (∅ : Finset (Fin m)) Γ
  mem_box : ∀ i t, Γ.toFun i t 2 ∈ Ioo lo hi →
    Γ.toFun i t ∈ bandChart π lo hi '' slotBox m

namespace IsZigzagBox

variable {π : PlaneDiffeo} {lo hi : ℝ} {Γ : SlabTangle n 0}

theorem bandChart_slotLine (p : Fin m) (z : ℝ) :
    bandChart π lo hi (slotLine p z) = !₂[(π ((p : ℝ) + 1, 0)).1, (π ((p : ℝ) + 1, 0)).2,
      lo + (hi - lo) * ((z + 1) / 3)] := by
  simp [bandChart, slotLine_eq]

theorem zero_lt (hz : IsZigzagBox π lo hi m Γ) : 0 < lo := by
  have hm : (!₂[0, 0, -1] : V) ∈ slotBox m := by
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> simp <;> first | positivity | norm_num
  simpa [bandChart] using (hz.crosses.height _ hm).1

theorem lt_one (hz : IsZigzagBox π lo hi m Γ) : hi < 1 := by
  have hm : (!₂[0, 0, 2] : V) ∈ slotBox m := by
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> simp <;> first | positivity | norm_num
  have h := (hz.crosses.height _ hm).2
  simp [bandChart] at h
  norm_num at h
  exact h

/-- The places of the passes are over any domain that contains the tangle. -/
theorem place_mem (hz : IsZigzagBox π lo hi m Γ) {W : Set (ℝ × ℝ)}
    (hΓ : ∀ i t, Γ.toFun i t ∈ cylinder W) (p : Fin m) : π ((p : ℝ) + 1, 0) ∈ W := by
  have hs : bandChart π lo hi (slotLine p (-1)) ∈ bandChart π lo hi '' ⋃ q ∉ (∅ : Finset (Fin m)),
      slot q := mem_image_of_mem _ (mem_iUnion₂.2 ⟨p, by simp, -1, by norm_num, rfl⟩)
  rw [← hz.crosses.straight] at hs
  obtain ⟨i, t, -, he⟩ := mem_iUnion.1 hs.1
  have h := hΓ i t
  rw [he] at h
  simpa [cylinder, bandChart_slotLine] using h

/-- A plugged tangle runs over the domain of the tangle, or inside the box over no pass. -/
theorem plug_cases (hz : IsZigzagBox π lo hi m Γ) (Z : SlabTangle m 0) (i : Fin n) (t : ℝ) :
    ((hz.crosses.plug Z).toFun i t = Γ.toFun i t ∧
        Γ.toFun i t ∉ bandChart π lo hi '' slotBox m) ∨
      ∃ p, ∃ z ∈ Icc (-1 : ℝ) 2, Γ.toFun i t = bandChart π lo hi (slotLine p z) ∧
        (hz.crosses.plug Z).toFun i t = bandChart π lo hi (plugArcs Z p z) := by
  rw [Crosses.plug_toFun]
  by_cases hb : Γ.toFun i t ∈ bandChart π lo hi '' slotBox m
  · obtain ⟨p, -, z, hzI, he⟩ :=
      hz.crosses.exists_slot (Ioo_subset_Icc_self (hz.crosses.time_mem hb)) hb
    exact .inr ⟨p, z, hzI, he, by rw [he, hz.crosses.replaceSlots_slot _ p hzI]⟩
  · exact .inl ⟨replaceSlots_of_notMem _ hb, hb⟩

/-- Off the box a tangle is off the open band. -/
theorem notMem_Ioo (hz : IsZigzagBox π lo hi m Γ) {i : Fin n} {t : ℝ}
    (hb : Γ.toFun i t ∉ bandChart π lo hi '' slotBox m) :
    Γ.toFun i t 2 ≤ lo ∨ hi ≤ Γ.toFun i t 2 := by
  by_contra hcon
  push Not at hcon
  exact hb (hz.mem_box i t hcon)

theorem joined_const {W : Set (ℝ × ℝ)} (hW : IsOpen W) (Δ : SlabTangle n 0) {R : ℝ → V → V}
    (hR : ∀ s, IsSlabMove (cylinder W) (R s))
    (hRs : ContDiffOn ℝ ∞ (fun q : ℝ × V => R q.1 q.2) (univ ×ˢ cylinder W))
    (hRv : ∃ δ > (0 : ℝ), ∀ s, ∀ x ∈ cylinder W, x 2 < δ ∨ 1 - δ < x 2 → R s x = x)
    {c r : ℝ} (hc : 0 ≤ c) (hr : 0 < r) (hcr : c + r ≤ 1)
    (hmem : ∀ i t, Δ.toFun i t ∈ bandOpen W c r) :
    Joined (Δ.moved (isSlabMove_bandMove hW (hR 0) hc hr hcr) hmem)
      (Δ.moved (isSlabMove_bandMove hW (hR 1) hc hr hcr) hmem) := by
  obtain ⟨δ, hδ, hv⟩ := Δ.vertical
  obtain ⟨ε, hε, hfix⟩ := hRv
  exact joined_bandMove hW (Ψ := fun _ => Δ) hR hRs contDiff_const contDiff_const hr
    (fun _ => le_rfl) (fun _ => hc) (fun _ => hcr) (fun i => (Δ.smooth i).comp contDiff_snd)
    (lt_min hδ hε)
    (fun _ i t ht => hv i t (ht.imp (fun h => h.trans_le (min_le_left _ _))
      fun h => by linarith [min_le_left δ ε]))
    (fun s x hx hz => hfix s x hx (hz.imp (fun h => h.trans_le (min_le_right _ _))
      fun h => by linarith [min_le_right δ ε]))
    fun _ => hmem

/-- A tangle of a sleeve above a tangle plugged into a zigzag over the domain of the sleeve slides
into the box. -/
theorem stackOn_plug_isIsotopic (hz : IsZigzagBox π lo hi m Γ) {W : Set (ℝ × ℝ)} (hW : IsOpen W)
    {R : V → V} (hR : IsSlabMove (cylinder W) R) (hΓ : ∀ i t, Γ.toFun i t ∈ cylinder W)
    (hline : ∀ i : Fin n, ((i : ℝ) + 1, (0 : ℝ)) ∈ W) (X : SlabTangle m 0) :
    ((sleeveTangle hR hline).stackOn (hz.crosses.plug X)).IsIsotopic
      (hz.crosses.plug ((cableTangle hR π (hz.place_mem hΓ)).stackOn X)) := by
  set Y := sleeveTangle hR hline
  set D := cableTangle hR π (hz.place_mem hΓ)
  set Δ := hz.crosses.plug ((straight m 0).stackOn X) with hΔ
  set mid := (lo + hi) / 2 with hmid
  have h0 := hz.zero_lt
  have h1 := hz.lt_one
  have hlt := hz.lt
  -- above the middle of the box there are passes only
  have hsafe : ∀ i t, Δ.toFun i t ∈ cylinder W ∨ Δ.toFun i t 2 < mid := fun i t => by
    rcases hz.plug_cases ((straight m 0).stackOn X) i t with ⟨e, -⟩ | ⟨p, z, hzI, -, e⟩ <;> rw [e]
    · exact .inl (hΓ i t)
    rcases lt_or_ge z (1 / 2) with hh | hh
    · right
      rw [plugArcs_stackOn_of_le _ _ p hh.le]
      have := (plugArcs_two_bounds X p (2 * z + 1)).1 (by linarith)
      simp [bandChart, lowerHalf_apply, hmid]
      nlinarith
    · left
      rw [plugArcs_stackOn_of_ge _ _ p hh, plugArcs_straight, strand_nil_upperHalf,
        bandChart_slotLine]
      simpa [cylinder] using hz.place_mem hΓ p
  have hmemD : ∀ i t, Δ.toFun i t ∈ bandOpen W mid (hi - mid) := fun i t =>
    (hsafe i t).imp id Or.inl
  have hmid0 : 0 ≤ mid := by linarith
  have hw : 0 < hi - mid := by linarith
  -- squeeze the tangle below and move the band above it
  set f : ℝ → ℝ := fun s => smoothTransition s with hf
  have hfI : ∀ s, 0 ≤ f s ∧ f s ≤ 1 := fun s =>
    ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩
  set c : ℝ → ℝ := fun s => (1 - f s) * mid + f s / 2 with hc
  set r : ℝ → ℝ := fun s => (1 - f s) * (hi - mid) + f s / 2 with hr
  set q : ℝ → ℝ := fun s => 1 - f s / 2 with hq
  have hqI : ∀ s, 1 / 2 ≤ q s ∧ q s ≤ 1 := fun s => by
    simp only [hq]; constructor <;> linarith [hfI s]
  let Ψ : ℝ → SlabTangle n 0 := fun s =>
    squeezeTangle 0 (q s) le_rfl (by linarith [(hqI s).1]) (by linarith [(hqI s).2]) Δ
  have hmemΨ : ∀ s i t, (Ψ s).toFun i t ∈ bandOpen W (c s) (r s) := fun s i t => by
    simp only [Ψ, squeezeTangle_toFun, squeezeArc]
    rcases hsafe i ((t - 0) / q s) with h | h
    · left
      simpa [cylinder] using h
    · right; left
      simp only [sub_zero, hq] at h
      simp [hc, hq]
      nlinarith [hfI s, mul_lt_mul_of_pos_left h (show (0 : ℝ) < 1 - f s / 2 by
        linarith [hfI s])]
  obtain ⟨δ, hδ, hv⟩ := Δ.vertical
  obtain ⟨ε, hε, hfix⟩ := hR.fixed
  have hfs : ContDiff ℝ ∞ f := smoothTransition.contDiff
  have hqs : ContDiff ℝ ∞ q := contDiff_const.sub (hfs.div_const _)
  have hA := joined_bandMove hW (Ψ := Ψ) (c := c) (r := r) (fun _ => hR)
    (hR.smooth.comp contDiff_snd.contDiffOn fun p hp => (mem_prod.1 hp).2)
    (((contDiff_const.sub hfs).mul contDiff_const).add (hfs.div_const _))
    (((contDiff_const.sub hfs).mul contDiff_const).add (hfs.div_const _))
    (lt_min hw (one_half_pos (α := ℝ)))
    (fun s => by
      simp only [hr]
      nlinarith [hfI s, min_le_left (hi - mid) (1 / 2), min_le_right (hi - mid) (1 / 2)])
    (fun s => by simp only [hc]; nlinarith [hfI s])
    (fun s => by simp only [hc, hr]; nlinarith [hfI s])
    (fun i => contDiff_squeezeArc contDiff_const (hqs.comp contDiff_fst)
      (fun p => (lt_of_lt_of_le one_half_pos (hqI p.1).1).ne') contDiff_snd
      ((Δ.smooth i).comp contDiff_snd))
    (lt_min (half_pos hδ) hε)
    (fun s i t ht => squeezeArc_of_vertical (by linarith [(hqI s).1]) (hv i _ (by
      have := (hqI s).1
      rcases ht with ht | ht
      · left
        rw [div_lt_iff₀ (by linarith)]
        nlinarith [min_le_left (δ / 2) ε]
      · right
        rw [lt_div_iff₀ (by linarith)]
        nlinarith [min_le_left (δ / 2) ε, (hqI s).2])))
    (fun _ x hx hx' => hfix x hx (hx'.imp (fun h => h.trans_le (min_le_right _ _))
      fun h => by linarith [min_le_right (δ / 2) ε]))
    hmemΨ
  obtain ⟨R', hR', hR's, hR'v, hR'0, hR'1⟩ := exists_squeezed_sleeve hR π (hz.place_mem hΓ)
  have hB := joined_const hW Δ hR' hR's hR'v hmid0 hw (by linarith) hmemD
  have hf0 : f 0 = 0 := smoothTransition.zero
  have hf1 : f 1 = 1 := smoothTransition.one
  refine .trans _ _ _ (IsIsotopic.stackOn (.refl Y)
    (hz.crosses.plug_isIsotopic (.symm _ _ (straight_stackOn X)))) ?_
  refine .trans _ ((Ψ 0).moved (isSlabMove_bandMove hW hR (by simp [hc, hf0]; linarith)
    (by simp [hr, hf0]; linarith) (by simp [hc, hr, hf0]; linarith)) (hmemΨ 0)) _ ?_ ?_
  · refine .trans _ _ _ ?_ (.symm _ _ (.rel _ _ hA))
    refine isIsotopic_of_image_eq fun i => image_congr fun t _ => ?_
    simp only [moved_toFun, Ψ, squeezeTangle_toFun, stackOn, stackAt_toFun, stackAtArc, hc, hr,
      hq, hf1]
    norm_num
    rcases lt_or_ge t (1 / 2) with ht | ht
    · rw [if_pos ht, bandMove_eq_self hR (by norm_num) (.inl ?_)]
      · rfl
      · have hle : Δ.toFun i (t / (1 / 2)) 2 ≤ 1 := by
          by_cases hu : t / (1 / 2) ∈ Ioo (0 : ℝ) 1
          · exact (Δ.mem_slab i _ hu).2.le
          · rw [Δ.toFun_of_notMem_Ioo i hu]
            simp
            linarith
        simp [squeezeArc] at hle ⊢
        linarith
    · rw [if_neg (not_lt.2 ht), squeezeArc_of_notMem Δ (by norm_num) i
          (fun h => absurd h.2 (by linarith)),
        bandMove, if_pos (by simpa [cylinder] using hline i)]
      ext j
      fin_cases j <;> simp [squeezeArc, Y, sleeveTangle]; ring_nf
  refine .trans _ _ _ (isIsotopic_of_image_eq fun i => image_congr fun t _ => ?_)
    (.trans _ _ _ (.rel _ _ hB) (isIsotopic_of_image_eq fun i => image_congr fun t _ => ?_))
  · simp only [moved_toFun, Ψ, squeezeTangle_toFun, hc, hr, hq, hf0]
    have e : squeezeArc 0 (1 - (0 : ℝ) / 2) (Δ.toFun i) t = Δ.toFun i t := by
      ext j
      fin_cases j <;> simp [squeezeArc]
    rw [e]
    simp only [bandMove, hR'0]
    norm_num
  · simp only [moved_toFun]
    rcases hz.plug_cases ((straight m 0).stackOn X) i t with ⟨e, hb⟩ | ⟨p, z, hzI, he, e⟩
    · rw [e, Crosses.plug_toFun, replaceSlots_of_notMem _ hb, bandMove_eq_self (hR' 1) hw]
      exact (hz.notMem_Ioo hb).imp (fun h => by linarith) fun h => by linarith
    rw [e, Crosses.plug_toFun, he, hz.crosses.replaceSlots_slot _ p hzI]
    rcases lt_or_ge z (1 / 2) with hh | hh
    · rw [plugArcs_stackOn_of_le _ _ p hh.le, plugArcs_stackOn_of_le _ _ p hh.le,
        bandMove_eq_self (hR' 1) hw (.inl ?_)]
      have := (plugArcs_two_bounds X p (2 * z + 1)).1 (by linarith)
      simp [bandChart, lowerHalf_apply, hmid]
      nlinarith
    · rw [plugArcs_stackOn_of_ge _ _ p hh, plugArcs_stackOn_of_ge _ _ p hh, plugArcs_straight,
        strand_nil_upperHalf, bandChart_slotLine, bandMove,
        if_pos (by simpa [cylinder] using hz.place_mem hΓ p)]
      have hu : ((lo + (hi - lo) * ((1 / 2 * (2 * z - 2) + 1 + 1) / 3)) - mid) / (hi - mid) =
          (2 * z - 1) / 3 := by
        rw [div_eq_iff hw.ne', hmid]
        ring
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hu]
      rw [hR'1]
      ext j
      fin_cases j <;>
        simp [planarMap, bandChart, upperHalf_apply, plugArcs, columnMap, D,
          show (2 * z - 2 + 1) / 3 = (2 * z - 1) / 3 by ring]
      rw [hmid]
      ring

/-- A tangle of a sleeve below a tangle plugged into a zigzag over the domain of the sleeve slides
into the box. -/
theorem plug_stackOn_isIsotopic (hz : IsZigzagBox π lo hi m Γ) {W : Set (ℝ × ℝ)} (hW : IsOpen W)
    {R : V → V} (hR : IsSlabMove (cylinder W) R) (hΓ : ∀ i t, Γ.toFun i t ∈ cylinder W)
    (hline : ∀ i : Fin n, ((i : ℝ) + 1, (0 : ℝ)) ∈ W) (X : SlabTangle m 0) :
    ((hz.crosses.plug X).stackOn (sleeveTangle hR hline)).IsIsotopic
      (hz.crosses.plug (X.stackOn (cableTangle hR π (hz.place_mem hΓ)))) := by
  set Y := sleeveTangle hR hline
  set D := cableTangle hR π (hz.place_mem hΓ)
  set Δ := hz.crosses.plug (X.stackOn (straight m 0)) with hΔ
  set mid := (lo + hi) / 2 with hmid
  have h0 := hz.zero_lt
  have h1 := hz.lt_one
  have hlt := hz.lt
  -- below the middle of the box there are passes only
  have hsafe : ∀ i t, Δ.toFun i t ∈ cylinder W ∨ mid < Δ.toFun i t 2 := fun i t => by
    rcases hz.plug_cases (X.stackOn (straight m 0)) i t with ⟨e, -⟩ | ⟨p, z, hzI, -, e⟩ <;> rw [e]
    · exact .inl (hΓ i t)
    rcases le_or_gt z (1 / 2) with hh | hh
    · left
      rw [plugArcs_stackOn_of_le _ _ p hh, plugArcs_straight, strand_nil_lowerHalf,
        bandChart_slotLine]
      simpa [cylinder] using hz.place_mem hΓ p
    · right
      rw [plugArcs_stackOn_of_ge _ _ p hh.le]
      have := (plugArcs_two_bounds X p (2 * z - 2)).2 (by linarith)
      simp [bandChart, upperHalf_apply, hmid]
      nlinarith
  have hw : 0 < mid - lo := by linarith
  have hmemD : ∀ i t, Δ.toFun i t ∈ bandOpen W lo (mid - lo) := fun i t =>
    (hsafe i t).imp id fun h => Or.inr (show lo + (mid - lo) < _ by linarith)
  -- squeeze the tangle above and move the band below it
  set f : ℝ → ℝ := fun s => smoothTransition s with hf
  have hfI : ∀ s, 0 ≤ f s ∧ f s ≤ 1 := fun s =>
    ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩
  set c : ℝ → ℝ := fun s => (1 - f s) * lo with hc
  set r : ℝ → ℝ := fun s => (1 - f s) * (mid - lo) + f s / 2 with hr
  set q : ℝ → ℝ := fun s => 1 - f s / 2 with hq
  set d : ℝ → ℝ := fun s => f s / 2 with hd
  have hqI : ∀ s, 1 / 2 ≤ q s ∧ q s ≤ 1 := fun s => by
    simp only [hq]; constructor <;> linarith [hfI s]
  let Ψ : ℝ → SlabTangle n 0 := fun s =>
    squeezeTangle (d s) (q s) (by simp only [hd]; linarith [hfI s]) (by linarith [(hqI s).1])
      (by simp [hd, hq]) Δ
  have hmemΨ : ∀ s i t, (Ψ s).toFun i t ∈ bandOpen W (c s) (r s) := fun s i t => by
    simp only [Ψ, squeezeTangle_toFun, squeezeArc]
    rcases hsafe i ((t - d s) / q s) with h | h
    · left
      simpa [cylinder] using h
    · right; right
      simp [hc, hr, hq, hd]
      nlinarith [hfI s, mul_lt_mul_of_pos_left h (show (0 : ℝ) < 1 - f s / 2 by linarith [hfI s])]
  obtain ⟨δ, hδ, hv⟩ := Δ.vertical
  obtain ⟨ε, hε, hfix⟩ := hR.fixed
  have hfs : ContDiff ℝ ∞ f := smoothTransition.contDiff
  have hqs : ContDiff ℝ ∞ q := contDiff_const.sub (hfs.div_const _)
  have hA := joined_bandMove hW (Ψ := Ψ) (c := c) (r := r) (fun _ => hR)
    (hR.smooth.comp contDiff_snd.contDiffOn fun p hp => (mem_prod.1 hp).2)
    ((contDiff_const.sub hfs).mul contDiff_const)
    (((contDiff_const.sub hfs).mul contDiff_const).add (hfs.div_const _))
    (lt_min hw (one_half_pos (α := ℝ)))
    (fun s => by
      simp only [hr]
      nlinarith [hfI s, min_le_left (mid - lo) (1 / 2), min_le_right (mid - lo) (1 / 2)])
    (fun s => by simp only [hc]; nlinarith [hfI s])
    (fun s => by simp only [hc, hr]; nlinarith [hfI s])
    (fun i => contDiff_squeezeArc ((hfs.div_const _).comp contDiff_fst) (hqs.comp contDiff_fst)
      (fun p => (lt_of_lt_of_le one_half_pos (hqI p.1).1).ne') contDiff_snd
      ((Δ.smooth i).comp contDiff_snd))
    (lt_min (half_pos hδ) hε)
    (fun s i t ht => squeezeArc_of_vertical (by linarith [(hqI s).1]) (hv i _ (by
      have := (hqI s).1
      rcases ht with ht | ht
      · left
        rw [div_lt_iff₀ (by linarith)]
        simp only [hd]
        nlinarith [min_le_left (δ / 2) ε, hfI s]
      · right
        rw [lt_div_iff₀ (by linarith)]
        simp only [hd, hq] at *
        nlinarith [min_le_left (δ / 2) ε, hfI s])))
    (fun _ x hx hx' => hfix x hx (hx'.imp (fun h => h.trans_le (min_le_right _ _))
      fun h => by linarith [min_le_right (δ / 2) ε]))
    hmemΨ
  obtain ⟨R', hR', hR's, hR'v, hR'0, hR'1⟩ := exists_squeezed_sleeve hR π (hz.place_mem hΓ)
  have hB := joined_const hW Δ hR' hR's hR'v h0.le hw (by linarith) hmemD
  have hf0 : f 0 = 0 := smoothTransition.zero
  have hf1 : f 1 = 1 := smoothTransition.one
  refine .trans _ _ _ (IsIsotopic.stackOn
    (hz.crosses.plug_isIsotopic (.symm _ _ (stackOn_straight X))) (.refl Y)) ?_
  refine .trans _ ((Ψ 0).moved (isSlabMove_bandMove hW hR (by simp [hc, hf0]; linarith)
    (by simp [hr, hf0]; linarith) (by simp [hc, hr, hf0]; linarith)) (hmemΨ 0)) _ ?_ ?_
  · refine .trans _ _ _ ?_ (.symm _ _ (.rel _ _ hA))
    refine isIsotopic_of_image_eq fun i => image_congr fun t _ => ?_
    simp only [moved_toFun, Ψ, squeezeTangle_toFun, stackOn, stackAt_toFun, stackAtArc, hc, hr,
      hq, hd, hf1]
    norm_num
    rcases lt_or_ge t (1 / 2) with ht | ht
    · rw [if_pos ht,
        squeezeArc_of_notMem Δ (by norm_num) i (fun h => absurd h.1 (not_lt.2 ht.le)),
        bandMove, if_pos (by simpa [cylinder] using hline i)]
      ext j
      fin_cases j <;> simp [squeezeArc, Y, sleeveTangle]
    · rw [if_neg (not_lt.2 ht), bandMove_eq_self hR (by norm_num) (.inr ?_)]
      · rfl
      · have hge : 0 ≤ Δ.toFun i ((t - 1 / 2) / (1 / 2)) 2 := by
          by_cases hu : (t - 1 / 2) / (1 / 2) ∈ Ioo (0 : ℝ) 1
          · exact (Δ.mem_slab i _ hu).1.le
          · rw [Δ.toFun_of_notMem_Ioo i hu]
            simp
            linarith
        simp [squeezeArc] at hge ⊢
        linarith
  refine .trans _ _ _ (isIsotopic_of_image_eq fun i => image_congr fun t _ => ?_)
    (.trans _ _ _ (.rel _ _ hB) (isIsotopic_of_image_eq fun i => image_congr fun t _ => ?_))
  · simp only [moved_toFun, Ψ, squeezeTangle_toFun, hc, hr, hq, hd, hf0]
    have e : squeezeArc ((0 : ℝ) / 2) (1 - (0 : ℝ) / 2) (Δ.toFun i) t = Δ.toFun i t := by
      ext j
      fin_cases j <;> simp [squeezeArc]
    rw [e]
    simp only [bandMove, hR'0]
    norm_num
  · simp only [moved_toFun]
    rcases hz.plug_cases (X.stackOn (straight m 0)) i t with ⟨e, hb⟩ | ⟨p, z, hzI, he, e⟩
    · rw [e, Crosses.plug_toFun, replaceSlots_of_notMem _ hb, bandMove_eq_self (hR' 1) hw]
      exact (hz.notMem_Ioo hb).imp (fun h => by linarith) fun h => by linarith
    rw [e, Crosses.plug_toFun, he, hz.crosses.replaceSlots_slot _ p hzI]
    rcases le_or_gt z (1 / 2) with hh | hh
    · rw [plugArcs_stackOn_of_le _ _ p hh, plugArcs_stackOn_of_le _ _ p hh, plugArcs_straight,
        strand_nil_lowerHalf, bandChart_slotLine, bandMove,
        if_pos (by simpa [cylinder] using hz.place_mem hΓ p)]
      have hu : ((lo + (hi - lo) * ((1 / 2 * (2 * z + 1) + -1 / 2 + 1) / 3)) - lo) / (mid - lo) =
          (2 * z + 2) / 3 := by
        rw [div_eq_iff hw.ne', hmid]
        ring
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hu]
      rw [hR'1]
      ext j
      fin_cases j <;>
        simp [planarMap, bandChart, lowerHalf_apply, plugArcs, columnMap, D,
          show (2 * z + 1 + 1) / 3 = (2 * z + 2) / 3 by ring]
      rw [hmid]
      ring
    · rw [plugArcs_stackOn_of_ge _ _ p hh.le, plugArcs_stackOn_of_ge _ _ p hh.le,
        bandMove_eq_self (hR' 1) hw (.inr ?_)]
      have := (plugArcs_two_bounds X p (2 * z - 2)).2 (by linarith)
      simp [bandChart, upperHalf_apply, hmid]
      nlinarith

end IsZigzagBox

end Canon.SlabTangle

end
