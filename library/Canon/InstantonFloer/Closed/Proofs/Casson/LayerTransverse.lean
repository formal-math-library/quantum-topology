/-
Small layer times count the intersection number of a splitting pair.
-/
import Canon.InstantonFloer.Closed.Proofs.Casson.SmallIsotopy
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Casson.TwistWord

/-!
# Layers with small generic times

A word of twist layers whose base times act as the identity gives an equivariant family of
injections of tuples, keeping the relator and the trivial tuple, with a smooth extension to all
tuples of matrices.  If at every irreducible meeting the velocities in the times fill the kernel
of the differential of the relator, small generic times make the two handlebodies transverse and
their signs count the intersection number.

## Main results

* `FarTopology.InstantonClosed.Casson.exists_layerWord_extension`
* `FarTopology.InstantonClosed.Casson.exists_smallTransverse_layerWord`
-/

noncomputable section

open Set Filter Topology Function MeasureTheory Matrix SU2Rep
open Canon.CassonHeegaard Canon.CassonHeegaard.Transverse
open scoped ContDiff

namespace FarTopology.InstantonClosed.Casson

variable {g N : ℕ}

/-- The one-parameter subgroup through a smooth value, at the time of the family, is smooth. -/
theorem isSmoothValue_twistPower {κ : Type*} [Fintype κ] {φ : ℝ → SUTwoTuple κ → SUTwoGroup}
    (hφ : IsSmoothValue φ) : IsSmoothValue fun t u => twistPower t (φ t u) := by
  obtain ⟨G, hG, hGφ⟩ := hφ
  let := Matrix.linftyOpNormedRing (n := Fin 2) (α := ℂ)
  let := Matrix.linftyOpNormedAlgebra (R := ℝ) (n := Fin 2) (α := ℂ)
  let := Matrix.linftyOpNormedAlgebra (R := ℂ) (n := Fin 2) (α := ℂ)
  let m : ℝ × (κ → Fin 2 → Fin 2 → ℂ) → Matrix (Fin 2) (Fin 2) ℂ := fun z =>
    ∑ i, ∑ j, ((z.1 / 2 : ℝ) • (G z i j - (starRingEnd ℂ) (G z j i))) • Matrix.single i j (1 : ℂ)
  have hent : ∀ i j, ContDiff ℝ ∞ fun z => G z i j := fun i j =>
    contDiff_pi.1 (contDiff_pi.1 hG i) j
  have hm : ContDiff ℝ ∞ m := ContDiff.sum fun i _ => ContDiff.sum fun j _ =>
    ((contDiff_fst.div_const 2).smul ((hent i j).sub
      (Complex.conjCLE.contDiff.comp (hent j i)))).smul contDiff_const
  have hexp : ContDiff ℝ ∞ (NormedSpace.exp : Matrix (Fin 2) (Fin 2) ℂ → _) :=
    AnalyticOnNhd.contDiff fun z _ => NormedSpace.exp_analytic z
  refine ⟨fun z r c => NormedSpace.exp (m z) r c,
    contDiff_pi.2 fun r => contDiff_pi.2 fun c => (LinearMap.toContinuousLinearMap
      ({ toFun := fun A => A r c, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl } :
        Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℝ] ℂ)).contDiff.comp (hexp.comp hm), fun t u r c => ?_⟩
  have e : m (t, entries u) = (t / 2 : ℝ) • ((φ t u).1 - star (φ t u).1) := by
    conv_rhs => rw [Matrix.matrix_eq_sum_single ((t / 2 : ℝ) • ((φ t u).1 - star (φ t u).1))]
    simp [m, hGφ, Matrix.smul_single, Matrix.star_apply]
  simp only [e]
  rfl

/-- A twist flow extends smoothly, in the time and the entries. -/
theorem isSmoothFamily_twistFlow (T : TwistCurve g) :
    IsSmoothFamily fun t x => twistFlow T t x := by
  have ha : ∀ k : Fin g × Fin 2, IsSmoothValue fun _ (x : SUTwoTuple (Fin g × Fin 2)) => x k :=
    isSmoothValue_apply
  cases T with
  | first i =>
    have hi := (isSmoothValue_twistPower (ha (i, 0))).inv
    intro k
    simp only [twistFlow, twistMove, curveValue, Function.update_apply]
    split_ifs
    exacts [(ha _).mul hi, ha _]
  | second i =>
    have hi := (isSmoothValue_twistPower (ha (i, 1))).inv
    intro k
    simp only [twistFlow, twistMove, curveValue, Function.update_apply]
    split_ifs
    exacts [(ha _).mul hi, ha _]
  | mix i j hij =>
    have hc := isSmoothValue_twistPower
      ((ha (i, 1)).inv.mul (((ha (j, 0)).mul (ha (j, 1))).mul (ha (j, 0)).inv))
    intro k
    simp only [twistFlow, twistMove, curveValue, mixValue, Function.update_apply]
    split_ifs
    exacts [hc.mul (ha _), (hc.mul (ha _)).mul hc.inv, (ha _).mul hc.inv, ha _]

/-- A word of layers extends smoothly, in the times and the entries. -/
theorem exists_layerWord_extension (T : Fin N → TwistCurve g) :
    ∃ F : (Fin N → ℝ) × Entries g → Entries g, ContDiff ℝ ∞ F ∧
      ∀ s x, F (s, entries x) = entries (layerWord T s x) := by
  induction N with
  | zero => exact ⟨fun z => z.2, contDiff_snd, fun s x => by rw [layerWord_nil]⟩
  | succ N ih =>
    obtain ⟨F, hF, hFx⟩ := ih fun i : Fin N => T i.succ
    obtain ⟨G, hG, hGx⟩ := isSmoothFamily_iff.1 (isSmoothFamily_twistFlow (T 0))
    refine ⟨fun z => F (fun i : Fin N => z.1 i.succ, G (z.1 0) z.2),
      hF.comp ((contDiff_pi.2 fun i : Fin N => (contDiff_apply ℝ ℝ i.succ).comp contDiff_fst).prodMk
        (hG.comp (((contDiff_apply ℝ ℝ (0 : Fin (N + 1))).comp contDiff_fst).prodMk contDiff_snd))),
      fun s x => ?_⟩
    simp only [hGx, hFx]
    rw [← layerWord_succ]

/-- Words of layers are injective. -/
theorem injective_layerWord (T : Fin N → TwistCurve g) (s : Fin N → ℝ) :
    Injective (layerWord T s) :=
  (LeftInverse.injective (g := layerWord (T ∘ Fin.rev) (-(s ∘ Fin.rev))) (layerWord_rev T s))

/-- Twist flows fix the trivial tuple. -/
theorem twistFlow_one (T : TwistCurve g) (t : ℝ) :
    twistFlow T t (1 : SUTwoTuple (Fin g × Fin 2)) = 1 := by
  have h : twistPower t (1 : SUTwoGroup) = 1 :=
    Subtype.ext (by simp [twistPower, NormedSpace.exp_zero])
  have hv : curveValue T (1 : SUTwoTuple (Fin g × Fin 2)) = 1 := by
    cases T <;> simp [curveValue, mixValue]
  rw [twistFlow, hv, h, twistMove_one]

/-- Words of layers fix the trivial tuple. -/
theorem layerWord_one (T : Fin N → TwistCurve g) (s : Fin N → ℝ) :
    layerWord T s (1 : SUTwoTuple (Fin g × Fin 2)) = 1 := by
  induction N with
  | zero => exact layerWord_nil _ _ _
  | succ N ih => rw [layerWord_succ, twistFlow_one, ih]

/-- The product of all commutators of the free generators is the relator of the surface. -/
theorem relator_of_eq_orientableWord (g : ℕ) :
    WittenVolume.relator (FreeGroup.of : Fin g × Fin 2 → _) g =
      Canon.SurfaceWord.orientableWord g := by
  rw [WittenVolume.relator, List.take_of_length_le (by simp), Canon.SurfaceWord.orientableWord]
  congr 2

/-- The product of all commutators of a tuple is its value of the relator. -/
theorem relator_eq_relatorValue (x : SUTwoTuple (Fin g × Fin 2)) :
    WittenVolume.relator x g = relatorValue x := by
  rw [WittenVolume.relator, List.take_of_length_le (by simp), relatorValue,
    Canon.SurfaceWord.orientableWord, map_list_prod, List.map_ofFn]
  congr 2
  funext i
  simp [WittenVolume.handle, commutatorElement_def]

/-- A velocity killed by the differential of the relator is, in the coordinates translated on
the right, a tangent with vanishing crossed homomorphism at the relator; its curve and every
curve with the same such velocity have the same derivative of entries. -/
theorem exists_chartVelocity {x : SUTwoTuple (Fin g × Fin 2)}
    {w : (Fin g × Fin 2) × Fin 3 → ℝ} (hw : relatorDifferential x *ᵥ w = 0) :
    ∃ u, freeCocycle (FreeGroup.lift x) (su2Family _ u)
        (WittenVolume.relator FreeGroup.of g) = 0 ∧
      ∀ d : ℝ → SUTwoTuple (Fin g × Fin 2), d 0 = x → ContinuousAt d 0 →
        HasDerivAt (fun t => tupleChart x (d t)) u 0 →
          HasDerivAt (fun t => entries (d t)) (tangentEntries (entries x) w) 0 := by
  obtain ⟨hct, hcv⟩ := hasTangents_chart x w
  set c := fun t : ℝ => chart x (t • w) with hc
  have hc0 : c 0 = x := by simp only [hc, zero_smul, chart_zero]
  have hde := hasDerivAt_entries hct
  rw [hc0, hcv] at hde
  have hγ := hasDerivAt_tupleChart (c := c) (D := fun r => of (tangentEntries (entries x) w r))
    fun r p q => hasDerivAt_pi.1 (hasDerivAt_pi.1 (hasDerivAt_pi.1 hde r) p) q
  rw [hc0] at hγ
  set u : (Fin g × Fin 2) × Fin 3 → ℝ :=
    fun k => su2Coord (of (tangentEntries (entries x) w k.1) * ((x k.1)⁻¹).1) k.2 with hu
  have hcont : ∀ {d : ℝ → SUTwoTuple (Fin g × Fin 2)}, HasTangents d → ContinuousAt d 0 :=
    fun {d} hd => continuousAt_pi.2 fun i => Topology.IsInducing.subtypeVal.continuousAt_iff.2
      (continuousAt_pi.2 fun r => continuousAt_pi.2 fun s => (hd.hasVelocity i r s).continuousAt)
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), genFamily x (tupleChart x (c t)) = c t := by
    have h := genFamily_tupleChart_eventually (hcont hct)
    rwa [hc0] at h
  refine ⟨u, ?_, fun d hd0 hdc hd => ?_⟩
  · -- the relator has velocity zero along `c`
    obtain ⟨E, hE⟩ := hasTangents_wordMap (fun _ : Unit => Canon.SurfaceWord.orientableWord g)
      hct ()
    have hv := velocity_wordMap (fun _ : Unit => Canon.SurfaceWord.orientableWord g) hc0 hct
    have hzero : Canon.CharacterVariety.toCoords
        (star (relatorValue x : Matrix (Fin 2) (Fin 2) ℂ) * E) = 0 := by
      funext l
      have h1 := velocity_eq (c := fun t => wordMap
        (fun _ : Unit => Canon.SurfaceWord.orientableWord g) (c t)) (D := fun _ => E)
        (fun _ => hE) () l
      rw [hv, hcv] at h1
      have h2 := congrFun hw l
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, relatorDifferential, Matrix.of_apply]
        at h1 h2
      simp only [hc0, wordMap] at h1
      exact h1.symm.trans h2
    have hE0 : E = 0 := by
      have h := hE.ofCoords_toCoords
      simp only [wordMap, hc0] at h
      rw [show (FreeGroup.lift x) (Canon.SurfaceWord.orientableWord g) = relatorValue x from rfl,
        hzero, Canon.CharacterVariety.ofCoords_zero] at h
      have h' := congrArg ((relatorValue x : Matrix (Fin 2) (Fin 2) ℂ) * ·) h
      simpa [← mul_assoc, Canon.CharacterVariety.self_mul_star_suTwo] using h'.symm
    have hlift : ∀ p q, HasDerivAt
        (fun t => (wordFamily x (tupleChart x (c t)) (Canon.SurfaceWord.orientableWord g)).1 p q)
        ((0 : Matrix (Fin 2) (Fin 2) ℂ) p q) 0 := fun p q => by
      rw [← hE0]
      exact (hE p q).congr_of_eventuallyEq (hev.mono fun t ht => by
        simp only [wordFamily, ht]
        rfl)
    rw [relator_of_eq_orientableWord]
    have hkey := Matrix.ext fun p q => (hasDerivAt_lift_genFamily x hγ
      (by rw [hc0, tupleChart_self]) (Canon.SurfaceWord.orientableWord g) p q).unique (hlift p q)
    have h' := congrArg (· * star (FreeGroup.lift x (Canon.SurfaceWord.orientableWord g)).1) hkey
    simpa [mul_assoc, Canon.CharacterVariety.self_mul_star_suTwo] using h'
  · have hΨ : DifferentiableAt ℝ (fun v => entries (genFamily x v)) 0 :=
      differentiableAt_pi.2 fun r => differentiableAt_pi.2 fun p => differentiableAt_pi.2 fun q =>
        ((contDiffOn_univ.1 (contDiffOn_genFamily x contDiffOn_id r p q)).differentiable
          (by simp)) _
    have h1 := hΨ.hasFDerivAt.comp_hasDerivAt_of_eq 0 hγ (by rw [hc0, tupleChart_self])
    have h2 := hΨ.hasFDerivAt.comp_hasDerivAt_of_eq 0 hd (by rw [hd0, tupleChart_self])
    have hd' : ∀ᶠ t in 𝓝 (0 : ℝ), genFamily x (tupleChart x (d t)) = d t := by
      have h := genFamily_tupleChart_eventually hdc
      rwa [hd0] at h
    have e := (h1.congr_of_eventuallyEq (hev.mono fun t ht => by
      simp only [Function.comp_apply, ht])).unique hde
    rw [← e]
    exact h2.congr_of_eventuallyEq (hd'.mono fun t ht => by simp only [Function.comp_apply, ht])

/-- **Small generic layer times.**  For a splitting pair and a word of layers with base times
acting as the identity, whose velocities span the tangents of the surface at every irreducible
meeting, all small times give irreducible or trivial meetings and almost all give transverse ones
whose signs count the intersection number. -/
theorem exists_smallTransverse_layerWord {wU wV : Fin g × Fin 2 → FreeGroup (Fin g)}
    (hp : IsSplittingPair wU wV) (T : Fin N → TwistCurve g) (s₀ : Fin N → ℝ)
    (hid : ∀ x, layerWord T s₀ x = x)
    (hspan : ∀ u v, IsIrreducibleTuple u → IsIrreducibleTuple v →
      restriction wU u = restriction wV v → ∀ ξ,
        freeCocycle (FreeGroup.lift (restriction wU u)) (su2Family _ ξ)
          (WittenVolume.relator FreeGroup.of g) = 0 →
        ∃ σ : Fin N → ℝ, HasDerivAt (fun t : ℝ => tupleChart (restriction wU u)
          (layerWord T (s₀ + t • σ) (restriction wU u))) ξ 0) :
    ∃ δ > (0 : ℝ),
      (∀ p, ‖p‖ < δ → ∀ u v, layerWord T (s₀ + p) (restriction wU u) = restriction wV v →
        (IsIrreducibleTuple u ∧ IsIrreducibleTuple v) ∨ (u = 1 ∧ v = 1)) ∧
      ∃ B : Set (Fin N → ℝ), volume B = 0 ∧ ∀ p, ‖p‖ < δ → p ∉ B →
        ∃ (R : Finset (SUTwoTuple (Fin g) × SUTwoTuple (Fin g)))
          (s : SUTwoTuple (Fin g) × SUTwoTuple (Fin g) → ℤ),
          (∀ y ∈ R, IsIrreducibleTuple y.1 ∧ IsIrreducibleTuple y.2 ∧
            HasLocalSign (layerWord T (s₀ + p) ∘ restriction wU) (restriction wV) y.1 y.2 (s y)) ∧
          (∀ u v, IsIrreducibleTuple u → IsIrreducibleTuple v →
            layerWord T (s₀ + p) (restriction wU u) = restriction wV v →
              ∃! y, y ∈ R ∧ ∃ k, conjugate k y.1 = u ∧ conjugate k y.2 = v) ∧
          ∀ Φ n, HasIntersectionNumber wU wV Φ n →
            n = (homologyMatrix wU wV).det.sign * ∑ y ∈ R, s y := by
  obtain ⟨G, hG, hGx⟩ := exists_layerWord_extension T
  let F : (Fin N → ℝ) × Entries g → Entries g := fun z => G (s₀ + z.1, z.2)
  have hF : ContDiff ℝ ∞ F := hG.comp ((contDiff_const.add contDiff_fst).prodMk contDiff_snd)
  refine exists_smallTransverse hp (F := F) hF (fun p x => hGx _ x)
    (fun p => injective_layerWord T _)
    (fun p x => by rw [← relator_eq_relatorValue, relator_layerWord, relator_eq_relatorValue])
    (fun p x k => layerWord_conj T _ k x) (fun x => by rw [add_zero, hid])
    (fun p => layerWord_one T _) fun u v hu hv he w hw => ?_
  set x := restriction wU u
  obtain ⟨ξ, hξ, hcurve⟩ := exists_chartVelocity hw
  obtain ⟨σ, hσ⟩ := hspan u v hu hv he ξ hξ
  refine ⟨σ, ?_⟩
  have hd : HasDerivAt (fun t : ℝ => F (t • σ, entries x))
      (fderiv ℝ F (0, entries x) (σ, 0)) 0 := by
    have := ((hF.differentiable (by simp)) (0, entries x)).hasFDerivAt.comp_hasDerivAt_of_eq 0
      (((hasDerivAt_id (0 : ℝ)).smul_const σ).prodMk (hasDerivAt_const 0 (entries x))) (by simp)
    simpa [Function.comp_def] using this
  simp only [F, hGx] at hd
  have hcont : ContinuousAt (fun t : ℝ => layerWord T (s₀ + t • σ) x) 0 :=
    continuousAt_pi.2 fun i => Topology.IsInducing.subtypeVal.continuousAt_iff.2
      (continuousAt_pi.2 fun r => continuousAt_pi.2 fun s =>
        (hasDerivAt_pi.1 (hasDerivAt_pi.1 (hasDerivAt_pi.1 hd i) r) s).continuousAt)
  exact hd.unique (hcurve _ (by simp [hid]) hcont hσ)

end FarTopology.InstantonClosed.Casson

end
