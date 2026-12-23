/-
The tube run backwards, with the real axis of its discs turned round.
-/
import Canon.Lasagna.SphereProduct.Proofs.Shapes.BareMap
import Canon.Lasagna.SphereProduct.Proofs.Shapes.StraightEnds
import Canon.Lemmas.Knot.TubePreserves

/-!
# Reversed tubes

The tube `(t, z) ↦ T i (-t, -conj z)` runs along the reversed components and keeps the vector `I`
of the discs.  Its cable with exchanged numbers of copies is the cable of the tube, and its bare
annuli are bare annuli of the tube.

## Main results

* `Lasagna.Reversal.cable_swap`: the cables.
* `Lasagna.Reversal.injective_bareMap`: injective bare annuli pass to the tube.
-/

open scoped Manifold ContDiff DirectSum ComplexConjugate
open Metric Set

noncomputable section

namespace Lasagna.Reversal

/-- The space `ℝ⁴` of the diagrams. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- The disc with the real axis turned round. -/
def place : ℂ →L[ℝ] ℂ := -(Complex.conjCLE : ℂ →L[ℝ] ℂ)

theorem place_apply (z : ℂ) : place z = -conj z := rfl

theorem place_place (z : ℂ) : place (place z) = z := by simp [place_apply]

theorem place_I : place Complex.I = Complex.I := by simp [place_apply]

/-- The parameters of the reversed tube. -/
def param : ℝ × ℂ →L[ℝ] ℝ × ℂ :=
  (-ContinuousLinearMap.fst ℝ ℝ ℂ).prod (place.comp (ContinuousLinearMap.snd ℝ ℝ ℂ))

theorem param_apply (q : ℝ × ℂ) : param q = (-q.1, place q.2) := rfl

theorem param_param (q : ℝ × ℂ) : param (param q) = q := by simp [param_apply, place_place]

variable {m : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : E4) 1) m} {T : Knot.Tube L}
  {L' : Knot.Link (𝓡 3) (sphere (0 : E4) 1) m} {T' : Knot.Tube L'}

/-- **Reversed tubes exist.** -/
theorem exists_reversed (T : Knot.Tube L) :
    ∃ (L' : Knot.Link (𝓡 3) (sphere (0 : E4) 1) m) (T' : Knot.Tube L'),
      ∀ i q, T' i q = T i (param q) := by
  have hp : ∀ i (t : ℝ) (z : ℂ), T i (-(t + 2 * Real.pi), z) = T i (-t, z) := fun i t z => by
    have h : Function.Periodic (fun u => T i (u, z)) (2 * Real.pi) := fun u => T.periodic i u z
    rw [neg_add, ← sub_eq_add_neg]
    exact h.sub_eq (-t)
  have hinj : ∀ i j s t z w, T i (param (s, z)) = T j (param (t, w)) →
      i = j ∧ z = w ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi) := fun i j s t z w h => by
    obtain ⟨h1, h2, n, hn⟩ := T.injective h
    have h2' : place z = place w := h2
    have hn' : -s - -t = n * (2 * Real.pi) := hn
    exact ⟨h1, by simpa only [place_place] using congrArg place h2', -n, by push_cast; linarith⟩
  have hsm : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (T i ∘ param) := fun i =>
    (T.contMDiff_self i).comp param.contDiff.contMDiff
  refine ⟨{ toFun := fun i t => T i (param (t, 0))
            contMDiff' := fun i => Knot.Tube.contMDiff_comp_curve (c₁ := fun t : ℝ => -t)
              (T.contMDiff i) contDiff_neg (contDiff_const (c := place 0))
            periodic' := fun i t => by simpa only [param_apply] using hp i t (place 0)
            mfderiv_ne_zero' := fun i t => Knot.Tube.mfderiv_comp_ne_zero (T.contMDiff i)
              (hasDerivAt_id t).neg (hasDerivAt_const t (place 0))
              (Or.inl (by norm_num)) (T.mfderiv_injective _ _)
            injective' := fun i j s t h => ⟨(hinj i j s t 0 0 h).1, (hinj i j s t 0 0 h).2.2⟩ },
    { toFun := fun i q => T i (param q)
      contMDiff' := fun i => by
        rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
        exact hsm i
      periodic' := fun i t z => by simpa only [param_apply] using hp i t (place z)
      mfderiv_injective' := fun i q => by
        rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
        change Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i ∘ param) q)
        rw [mfderiv_comp q ((T.contMDiff_self i).mdifferentiableAt (by simp))
          param.differentiableAt.mdifferentiableAt, param.hasFDerivAt.hasMFDerivAt.mfderiv]
        exact (T.mfderiv_self_injective _ _).comp
          fun (u v : ℝ × ℂ) (h : param u = param v) =>
            show u = v from (param_param u).symm.trans ((congrArg param h).trans (param_param v))
      injective' := hinj
      core' := fun i t => rfl }, fun i q => rfl⟩

/-- The strands of the exchanged cable are those of the cable. -/
def swapStrand (k : (Fin m → ℕ) × (Fin m → ℕ)) : Strand k.swap ≃ Strand k :=
  Equiv.sigmaCongrRight fun _ => Equiv.sumComm _ _

theorem swapStrand_spec (k : (Fin m → ℕ) × (Fin m → ℕ)) (a : Strand k.swap) :
    (swapStrand k a).1 = a.1 ∧ (swapStrand k a).point = place a.point ∧
      (swapStrand k a).direction = -a.direction := by
  obtain ⟨i, x | x⟩ := a
  · refine ⟨rfl, ?_, rfl⟩
    show -(copyRadius x : ℂ) = -conj (copyRadius x : ℂ)
    rw [Complex.conj_ofReal]
  · refine ⟨rfl, ?_, (neg_neg _).symm⟩
    show (copyRadius x : ℂ) = -conj (-(copyRadius x : ℂ))
    rw [map_neg, Complex.conj_ofReal, neg_neg]

variable (hR : ∀ i q, T' i q = T i (param q))
include hR

/-- The parallel fields of the reversed tube. -/
theorem parallelField_eq (i : Fin m) (t : ℝ) (z : ℂ) :
    T'.parallelField z Complex.I i t = T.parallelField (place z) Complex.I i (-t) := by
  have e : mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T' i) (t, z) ((0 : ℝ), Complex.I) =
      mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) (param (t, z)) ((0 : ℝ), Complex.I) := by
    rw [show T' i = T i ∘ param from funext (hR i), mfderiv_comp (t, z)
      ((T.contMDiff_self i).mdifferentiableAt (by simp)) param.differentiableAt.mdifferentiableAt,
      param.hasFDerivAt.hasMFDerivAt.mfderiv]
    have hI : param ((0 : ℝ), Complex.I) = ((0 : ℝ), Complex.I) := by simp [param_apply, place_I]
    exact congrArg (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) (param (t, z))) hI
  rw [Knot.Tube.parallelField, Knot.Tube.parallelField, tangentMap, tangentMap,
    ← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
  exact Bundle.TotalSpace.ext (hR i _) (heq_of_eq e)

/-- **The exchanged cable of the reversed tube is the cable.** -/
theorem cable_swap (k : (Fin m → ℕ) × (Fin m → ℕ)) : cable T' k.swap = cable T k := by
  have hc : ∀ a : Strand k.swap, strandCurve T' a = strandCurve T (swapStrand k a) := fun a =>
    funext fun t => by
      obtain ⟨h1, h2, h3⟩ := swapStrand_spec k a
      rw [strandCurve, strandCurve, hR, param_apply, h1, h2, h3, neg_mul]
  refine OrientedFramedLink.ext ?_ ?_
  · ext v
    constructor
    · rintro ⟨a, t, c, hc0, rfl⟩
      exact ⟨swapStrand k a, t, c, hc0, by rw [← hc a, congrFun (hc a) t]⟩
    · rintro ⟨a, t, c, hc0, rfl⟩
      obtain ⟨a, rfl⟩ := (swapStrand k).surjective a
      exact ⟨a, t, c, hc0, by rw [← hc a, congrFun (hc a) t]⟩
  · ext v
    constructor
    · rintro ⟨a, t, rfl⟩
      exact ⟨swapStrand k a, -t, by
        rw [parallelField_eq hR, (swapStrand_spec k a).2.1, (swapStrand_spec k a).1]⟩
    · rintro ⟨a, t, rfl⟩
      obtain ⟨a, rfl⟩ := (swapStrand k).surjective a
      exact ⟨a, -t, by
        rw [parallelField_eq hR, (swapStrand_spec k a).2.1, (swapStrand_spec k a).1, neg_neg]⟩

/-- The shell coordinates of the reversed tube. -/
theorem shellMap_eq (i : Fin m) (q : ℝ × ℝ × ℂ) :
    shellMap T' i q = shellMap T i (q.1, -q.2.1, place q.2.2) := by
  simp only [shellMap, BraidShell.chart, hR]
  rfl

/-- Their vectors. -/
theorem shellVector_eq (i : Fin m) (p : ℝ × ℂ) (t : ℝ) (w : ℝ × ℝ × ℂ) :
    shellVector T' i p t w = shellVector T i (p.1, place p.2) (-t) (w.1, -w.2.1, place w.2.2) := by
  let Ψ : ℝ × ℝ × ℂ →L[ℝ] ℝ × ℝ × ℂ :=
    (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℂ)).prod (param.comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℂ)))
  have hc := (((contDiff_shellMap T i).differentiable (by simp)) (Ψ (p.1, t, p.2))).hasFDerivAt
  have he : shellMap T' i = shellMap T i ∘ Ψ := funext (shellMap_eq hR i)
  refine Bundle.TotalSpace.ext (shellMap_eq hR i _) (heq_of_eq ?_)
  show fderiv ℝ (shellMap T' i) _ w = _
  rw [he, (hc.comp _ Ψ.hasFDerivAt).fderiv]
  rfl

omit hR

/-- The shape of the tube with the points of a shape of the reversed one. -/
def reverseShape (s : Shape m) : Shape m :=
  (fun q => (q.1, (q.2.1.1, place q.2.1.2), (-q.2.2.1, -place q.2.2.2))) '' s

include hR

/-- **Shapes of the reversed tube are shapes of the tube.** -/
theorem hasShape_reverse {S : Surface (𝓡 4) E4} {s : Shape m} (hS : S.HasShape T' s) :
    S.HasShape T (reverseShape s) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [hS.carrier_eq]
    ext x
    constructor
    · rintro ⟨i, p, v, hp, t, rfl⟩
      exact ⟨_, _, _, ⟨(i, p, v), hp, rfl⟩, -t, shellMap_eq hR i _⟩
    · rintro ⟨_, _, _, ⟨⟨i, p, v⟩, hp, e⟩, t, rfl⟩
      cases e
      exact ⟨i, p, v, hp, -t, by rw [shellMap_eq hR, neg_neg]⟩
  · rw [hS.frames_eq]
    have key : ∀ i (p v : ℝ × ℂ) (t a b : ℝ),
        shellVector T' i p t (a * v.1, b, a • v.2) = shellVector T i (p.1, place p.2) (-t)
          (-a * -v.1, -b, (-a) • -place v.2) := fun i p v t a b => by
      rw [shellVector_eq hR, map_smul, neg_mul_neg, neg_smul_neg]
    ext x
    constructor
    · rintro ⟨i, p, v, hp, t, a, b, c, e, hd, rfl⟩
      exact ⟨_, _, _, ⟨(i, p, v), hp, rfl⟩, -t, -a, -b, -c, -e, hd.trans_eq (by ring),
        Prod.ext (key i p v t a b) (key i p v t c e)⟩
    · rintro ⟨_, _, _, ⟨⟨i, p, v⟩, hp, eq⟩, t, a, b, c, e, hd, rfl⟩
      cases eq
      refine ⟨i, p, v, hp, -t, -a, -b, -c, -e, hd.trans_eq (by ring), ?_⟩
      rw [key, key]
      simp only [neg_neg]
  · rw [hS.normal_eq]
    have key : ∀ i (p : ℝ × ℂ) t, shellVector T' i p t (0, 0, Complex.I) =
        shellVector T i (p.1, place p.2) (-t) (0, 0, Complex.I) := fun i p t => by
      rw [shellVector_eq hR, neg_zero, place_I]
    ext x
    constructor
    · rintro ⟨i, p, v, hp, t, rfl⟩
      exact ⟨_, _, _, ⟨(i, p, v), hp, rfl⟩, -t, key i p t⟩
    · rintro ⟨_, _, _, ⟨⟨i, p, v⟩, hp, e⟩, t, rfl⟩
      cases e
      exact ⟨i, p, v, hp, -t, by rw [key, neg_neg]⟩

omit hR

/-- The arc of the exchanged cable is the arc run backwards. -/
theorem place_bornArc (k : (Fin m → ℕ) × (Fin m → ℕ)) (i : Fin m) (s : ℝ) :
    place (bornArc k.swap i s) = bornArc k i (1 - s) := by
  rw [bornArc, bornArc, place_apply, map_mul, Complex.conj_ofReal, ← Complex.exp_conj,
    map_mul, Complex.conj_I, Complex.conj_ofReal, Prod.fst_swap, Prod.snd_swap,
    show ((Real.pi * (1 - s) : ℝ) : ℂ) * Complex.I =
      Real.pi * Complex.I + (Real.pi * s : ℝ) * -Complex.I by push_cast; ring,
    Complex.exp_add, Complex.exp_pi_mul_I]
  push_cast
  ring

/-- The parameter of the arc is symmetric. -/
theorem bornTime_one_sub {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1 / 4) (s : ℝ) :
    bornTime ε (1 - s) = 1 - bornTime ε s := by
  have hst : ∀ x, Real.smoothTransition (1 - x) = 1 - Real.smoothTransition x := fun x => by
    have := Real.smoothTransition.pos_denom x
    simp only [Real.smoothTransition, sub_sub_cancel]
    rw [add_comm (expNegInvGlue (1 - x)), eq_sub_iff_add_eq, ← add_div, add_comm, div_self this.ne']
  have e₁ : (1 - s - (1 - 2 * ε)) / ε = 1 - (s - ε) / ε := by
    field_simp
    ring
  have e₂ : (1 - s - ε) / ε = 1 - (s - (1 - 2 * ε)) / ε := by
    field_simp
    ring
  rw [bornTime, bornTime, e₁, e₂, hst, hst]
  rcases le_or_gt (s - (1 - 2 * ε)) 0 with h | h
  · rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg h hε.le)]
    ring
  · rw [Real.smoothTransition.one_of_one_le (x := (s - ε) / ε)
      ((one_le_div hε).2 (by linarith))]
    ring

/-- **The bare annulus of the exchanged cable is that of the cable.** -/
theorem reverseShape_bareShape (k : (Fin m → ℕ) × (Fin m → ℕ)) (i : Fin m) {ε : ℝ} (hε : 0 < ε)
    (hε' : ε < 1 / 4) (r : ℝ) :
    reverseShape (Shape.bareShape k.swap i ε r) = Shape.bareShape k i ε r := by
  rw [Shape.bareShape, Shape.bareShape, reverseShape, image_union]
  congr 1
  · have key : ∀ (a : Strand k.swap) (ρ c : ℝ),
        ((a.1, (ρ, place a.point),
          (-((c * a.direction) • ((1 : ℝ), deriv (Shape.constPath k.swap a) ρ)).1,
            -place ((c * a.direction) • ((1 : ℝ), deriv (Shape.constPath k.swap a) ρ)).2)) :
            Fin m × (ℝ × ℂ) × (ℝ × ℂ)) =
          ((swapStrand k a).1, (ρ, Shape.constPath k (swapStrand k a) ρ),
            (c * (swapStrand k a).direction) •
              ((1 : ℝ), deriv (Shape.constPath k (swapStrand k a)) ρ)) := fun a ρ c => by
      obtain ⟨h1, h2, h3⟩ := swapStrand_spec k a
      unfold Shape.constPath
      simp [h1, h2, h3, deriv_const]
    ext x
    constructor
    · rintro ⟨_, ⟨a, ρ, hρ, c, hc, rfl⟩, rfl⟩
      exact ⟨swapStrand k a, ρ, hρ, c, hc, key a ρ c⟩
    · rintro ⟨a, ρ, hρ, c, hc, rfl⟩
      obtain ⟨a, rfl⟩ := (swapStrand k).surjective a
      exact ⟨_, ⟨a, ρ, hρ, c, hc, rfl⟩, key a ρ c⟩
  · set M := bornCurve k i ε 1
    set M' := bornCurve k.swap i ε 1
    let R : ℝ × ℂ →L[ℝ] ℝ × ℂ :=
      (ContinuousLinearMap.fst ℝ ℝ ℂ).prod (place.comp (ContinuousLinearMap.snd ℝ ℝ ℂ))
    have hM : ∀ u, R (M' u) = M (1 - u) := fun u => by
      show (1 * bornHeight (1 - u), place (bornArc k.swap i (bornTime ε (1 - u)))) =
        (1 * bornHeight (1 - (1 - u)), bornArc k i (bornTime ε (1 - (1 - u))))
      rw [place_bornArc, sub_sub_cancel, bornHeight_one_sub, bornTime_one_sub hε hε',
        sub_sub_cancel]
    have hd : Differentiable ℝ M' :=
      (contDiff_bornCurve k.swap i ε 1).differentiable (by simp)
    have hder : ∀ u, R (deriv M' u) = -deriv M (1 - u) := fun u => by
      have h := ((R.hasFDerivAt).comp_hasDerivAt u (hd u).hasDerivAt).deriv
      rw [show R ∘ M' = fun v => M (1 - v) from funext hM, deriv_comp_const_sub] at h
      exact h.symm
    have key : ∀ u c : ℝ, ((i, ((M' u).1, place (M' u).2),
        (-(c • deriv M' u).1, -place (c • deriv M' u).2)) : Fin m × (ℝ × ℂ) × (ℝ × ℂ)) =
          (i, M (1 - u), c • deriv M (1 - u)) := fun u c => by
      refine Prod.ext rfl (Prod.ext (hM u) ?_)
      show -R (c • deriv M' u) = _
      rw [map_smul, hder, smul_neg, neg_neg]
    have hmem : ∀ u, u ∈ Shape.bornInterval 1 → 1 - u ∈ Shape.bornInterval 1 := fun u hu =>
      ⟨by linarith [hu.2], by linarith [hu.1]⟩
    ext x
    constructor
    · rintro ⟨_, ⟨u, hu, c, hc, rfl⟩, rfl⟩
      exact ⟨1 - u, hmem u hu, c, hc, key u c⟩
    · rintro ⟨u, hu, c, hc, rfl⟩
      exact ⟨_, ⟨1 - u, hmem u hu, c, hc, rfl⟩, (key (1 - u) c).trans (by rw [sub_sub_cancel])⟩

variable {F : Type} [CommRing F] {N : ℕ} {A : Theory.{0} F N}

include hR

/-- **Injective bare annuli pass from the reversed tube to the tube.** -/
theorem injective_bareMap {k : (Fin m → ℕ) × (Fin m → ℕ)} {i : Fin m}
    (h : Function.Injective (A.bareMap T' k.swap i)) : Function.Injective (A.bareMap T k i) := by
  set ε := min (Shape.endWidth T k i) (Shape.endWidth T' k.swap i) / 2 with hεdef
  have h1 := Shape.endWidth_spec T k i
  have h2 := Shape.endWidth_spec T' k.swap i
  have hm := lt_min h1.1 h2.1
  have hε : 0 < ε := half_pos hm
  have hεT : ε < Shape.endWidth T k i := (half_lt_self hm).trans_le (min_le_left _ _)
  have hεT' : ε < Shape.endWidth T' k.swap i := (half_lt_self hm).trans_le (min_le_right _ _)
  have hε' : ε < 1 / 4 := hεT.trans_le h1.2
  obtain ⟨D, hb, hS⟩ := Shape.exists_bareLayer T' k.swap i hε hε'
  have hD : Function.Injective (A.totalMap D) := by
    rw [A.totalMap_eq_bareMap ⟨hε, hεT'⟩ D hb hS]
    exact h
  have hS' := hasShape_reverse hR hS
  rw [reverseShape_bareShape k i hε hε'] at hS'
  have key : ∀ K K' : SphereLink, cable T' k.swap = K → cable T' (addPair k.swap i) = K' →
      ∃ E : Diagram (fun _ : Unit => K) K', (∀ x, (E.ball ()).toFun x = (1 / 2 : ℝ) • x) ∧
        E.surface.HasShape T (Shape.bareShape k i ε (1 / 2)) ∧
        Function.Injective (A.totalMap E) := fun K K' e e' => by
    subst e; subst e'; exact ⟨D, hb, hS', hD⟩
  obtain ⟨E, hEb, hES, hE⟩ :=
    key _ _ (cable_swap hR k) (cable_swap hR (addPair k i))
  rw [← A.totalMap_eq_bareMap ⟨hε, hεT⟩ E hEb hES]
  exact hE

end Lasagna.Reversal

end
