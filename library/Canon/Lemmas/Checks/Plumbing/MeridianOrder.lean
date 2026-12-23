/-
Meridians added to a link of the 3-sphere one after the other.
-/
import Canon.Lemmas.Knot.SpherePlaneRotation
import Canon.Lemmas.Manifold3.SlamDunk.MeridianCarrier
import Canon.Lemmas.Manifold3.SlamDunk.MeridianUnique
import Canon.Lemmas.FurtherProofs.IntegralGamma.Meridian

/-!
# The order of meridians

A meridian of a component is added to a link of the 3-sphere.  Up to isotopy the new link depends
on the old link and on the component only, and of two meridians either can be added first.  An
unknot and its meridian form a Hopf link, so they can be exchanged.

## Main results

* `Checks.Plumbing.EndsInMeridian.isotopicB`: uniqueness.
* `Checks.Plumbing.EndsInMeridian.swap`: of two meridians either can be added first.
* `Checks.Plumbing.EndsInMeridian.isotopicB_swap`: an unknot and its meridian can be exchanged.
-/

open scoped Manifold ContDiff
open Metric Knot

noncomputable section

namespace Checks.Plumbing

section Rings

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ}
  {L : Link (𝓡 3) M n}

/-- The circle of the solid torus `ℝ × ℂ` around the point `p` of the core, at the distance `r`. -/
def ringCurve (p r t : ℝ) : ℝ × ℂ := (p, r • Complex.exp (t * Complex.I))

/-- The link `L` with two circles around the component `j` added, at the parameters `p` and `p'` of
this component and at the distances `r` and `r'` from it. -/
def twoRings (T : Tube L) (j : Fin n) (p r p' r' : ℝ) (hr : 0 < r) (hr' : 0 < r')
    (h : ∀ k : ℤ, p - p' = k * (2 * Real.pi) → r ≠ r') : Link (𝓡 3) M (n + 2) where
  isManifold := L.isManifold
  t2Space := L.t2Space
  toFun := Fin.lastCases (T j ∘ ringCurve p' r') (Fin.lastCases (T j ∘ ringCurve p r) fun a => L a)
  contMDiff' a := by
    have key : ∀ p r, ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ (T j ∘ ringCurve p r) := fun p r =>
      Tube.contMDiff_comp_curve (T.contMDiff j) contDiff_const
        (Tube.contDiff_cexp_mul_I.const_smul r)
    induction a using Fin.lastCases with
    | last => simpa using key p' r'
    | cast a =>
      induction a using Fin.lastCases with
      | last => simpa using key p r
      | cast a => simpa using L.contMDiff a
  periodic' a := by
    have key : ∀ p r, Function.Periodic (T j ∘ ringCurve p r) (2 * Real.pi) := fun p r t => by
      have h : Complex.exp (((t + 2 * Real.pi : ℝ) : ℂ) * Complex.I) =
          Complex.exp ((t : ℂ) * Complex.I) := by
        push_cast
        rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
      simp only [ringCurve, Function.comp_apply, h]
    induction a using Fin.lastCases with
    | last => simpa using key p' r'
    | cast a =>
      induction a using Fin.lastCases with
      | last => simpa using key p r
      | cast a => simpa using L.periodic a
  mfderiv_ne_zero' a t := by
    have key : ∀ p r : ℝ, 0 < r → mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (T j ∘ ringCurve p r) t ≠ 0 := fun p r hr =>
      Tube.mfderiv_comp_ne_zero (T.contMDiff j) (hasDerivAt_const t p)
        ((Tube.hasDerivAt_cexp_mul_I t).const_smul r)
        (Or.inr (smul_ne_zero hr.ne' (mul_ne_zero (Complex.exp_ne_zero _) Complex.I_ne_zero)))
        (T.mfderiv_injective j _)
    induction a using Fin.lastCases with
    | last => rw [Fin.lastCases_last]; exact key p' r' hr'
    | cast a =>
      rw [Fin.lastCases_castSucc]
      induction a using Fin.lastCases with
      | last => rw [Fin.lastCases_last]; exact key p r hr
      | cast a => rw [Fin.lastCases_castSucc]; exact L.mfderiv_ne_zero a t
  injective' a b s t he := by
    have hexp : ∀ p r : ℝ, 0 < r → (T j ∘ ringCurve p r) s = (T j ∘ ringCurve p r) t →
        ∃ k : ℤ, s - t = k * (2 * Real.pi) := fun p r hr e =>
      ((T.meridian j).injective (i := 0) (j := 0) (congrArg (fun w => T j (0, w))
        (smul_right_injective ℂ hr.ne' (T.disc_eq_of_apply_eq e)))).2
    have hcore : ∀ (a : Fin n) (p r s t : ℝ), 0 < r → L a s ≠ (T j ∘ ringCurve p r) t :=
      fun a p r s t hr e => by
        rw [← T.core] at e
        exact smul_ne_zero hr.ne' (Complex.exp_ne_zero _) (T.injective e).2.1.symm
    have hring : ∀ s t, (T j ∘ ringCurve p r) s ≠ (T j ∘ ringCurve p' r') t := fun s t e => by
      obtain ⟨-, hw, k, hk⟩ := T.injective e
      refine h k hk ?_
      simpa [abs_of_pos hr, abs_of_pos hr', Complex.norm_exp_ofReal_mul_I] using congrArg norm hw
    induction a using Fin.lastCases <;> induction b using Fin.lastCases <;>
      simp only [Fin.lastCases_last, Fin.lastCases_castSucc] at he
    · exact ⟨rfl, hexp p' r' hr' he⟩
    · rename_i b
      induction b using Fin.lastCases <;>
        simp only [Fin.lastCases_last, Fin.lastCases_castSucc] at he
      · exact absurd he.symm (hring _ _)
      · exact absurd he.symm (hcore _ _ _ _ _ hr')
    · rename_i a
      induction a using Fin.lastCases <;>
        simp only [Fin.lastCases_last, Fin.lastCases_castSucc] at he
      · exact absurd he (hring _ _)
      · exact absurd he (hcore _ _ _ _ _ hr')
    · rename_i a b
      induction a using Fin.lastCases <;> induction b using Fin.lastCases <;>
        simp only [Fin.lastCases_last, Fin.lastCases_castSucc] at he
      · exact ⟨rfl, hexp p r hr he⟩
      · exact absurd he.symm (hcore _ _ _ _ _ hr)
      · exact absurd he (hcore _ _ _ _ _ hr)
      · exact ⟨by rw [(L.injective he).1], (L.injective he).2⟩

variable (T : Tube L) (j : Fin n) {p r p' r' : ℝ} (hr : 0 < r) (hr' : 0 < r')
  (h : ∀ k : ℤ, p - p' = k * (2 * Real.pi) → r ≠ r')

/-- The last component is the second circle. -/
theorem twoRings_last (t : ℝ) :
    twoRings T j p r p' r' hr hr' h (Fin.last _) t = T j (ringCurve p' r' t) :=
  congrFun (Fin.lastCases_last (motive := fun _ => ℝ → M)) t

/-- The component before the last one is the first circle. -/
theorem twoRings_castSucc_last (t : ℝ) :
    twoRings T j p r p' r' hr hr' h (Fin.last n).castSucc t = T j (ringCurve p r t) :=
  (congrFun (Fin.lastCases_castSucc (motive := fun _ => ℝ → M) _) t).trans
    (congrFun (Fin.lastCases_last (motive := fun _ => ℝ → M)) t)

/-- The other components are those of the link. -/
theorem twoRings_castSucc_castSucc (a : Fin n) (t : ℝ) :
    twoRings T j p r p' r' hr hr' h a.castSucc.castSucc t = L a t :=
  (congrFun (Fin.lastCases_castSucc (motive := fun _ => ℝ → M) _) t).trans
    (congrFun (Fin.lastCases_castSucc (motive := fun _ => ℝ → M) _) t)

/-- **Two circles around a component can be exchanged**: the link with a narrow and a wide circle is
isotopic to the link with a wide and a narrow one. -/
theorem isotopicB_twoRings (h : r ≠ r') :
    (twoRings T j 0 r 0 r' hr hr' fun _ _ => h).IsotopicB
      (twoRings T j 0 r' 0 r hr' hr fun _ _ => h.symm) := by
  have hπ : (2 : ℝ) < 2 * Real.pi := by linarith [Real.pi_gt_three]
  have hpos : ∀ {a b : ℝ}, 0 < a → 0 < b → ∀ u : ℝ,
      0 < (a + b) / 2 + (a - b) / 2 * Real.cos (Real.pi * u) := by
    intro a b ha hb u
    have h1 := Real.neg_one_le_cos (Real.pi * u)
    have h2 := Real.cos_le_one (Real.pi * u)
    rcases le_total 0 (Real.cos (Real.pi * u)) with hc | hc <;> nlinarith
  have hne : ∀ (u : ℝ) (k : ℤ), Real.sin (Real.pi * u) - -Real.sin (Real.pi * u) =
      k * (2 * Real.pi) → (r + r') / 2 + (r - r') / 2 * Real.cos (Real.pi * u) ≠
        (r' + r) / 2 + (r' - r) / 2 * Real.cos (Real.pi * u) := by
    intro u k hk e
    have hs1 := Real.neg_one_le_sin (Real.pi * u)
    have hs2 := Real.sin_le_one (Real.pi * u)
    have hk0 : k = 0 := by
      by_contra hk0
      have h1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk0
      have h2 : |(k : ℝ)| * (2 * Real.pi) ≤ 2 := by
        rw [← abs_of_pos (zero_lt_two.trans hπ), ← abs_mul, ← hk, abs_le]
        constructor <;> linarith
      nlinarith
    have hs : Real.sin (Real.pi * u) = 0 := by
      rw [hk0] at hk
      push_cast at hk
      linarith
    have hc : (r - r') * Real.cos (Real.pi * u) = 0 := by linarith
    rcases mul_eq_zero.1 hc with hc | hc
    · exact h (sub_eq_zero.1 hc)
    · have := Real.sin_sq_add_cos_sq (Real.pi * u)
      rw [hs, hc] at this
      norm_num at this
  refine ⟨fun u => twoRings T j (Real.sin (Real.pi * u))
    ((r + r') / 2 + (r - r') / 2 * Real.cos (Real.pi * u)) (-Real.sin (Real.pi * u))
    ((r' + r) / 2 + (r' - r) / 2 * Real.cos (Real.pi * u)) (hpos hr hr' u) (hpos hr' hr u)
    (hne u), fun a => ?_, ?_, ?_⟩
  · have key : ∀ p s : ℝ → ℝ, ContDiff ℝ ∞ p → ContDiff ℝ ∞ s →
        ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ fun x : ℝ × ℝ =>
          T j (ringCurve (p x.1) (s x.1) x.2) := fun p s hp hs =>
      (T.contMDiff_self j).comp ((hp.contMDiff.comp contMDiff_fst).prodMk_space
        ((hs.contMDiff.comp contMDiff_fst).smul
          (Tube.contDiff_cexp_mul_I.contMDiff.comp contMDiff_snd)))
    have hs : ContDiff ℝ ∞ fun u : ℝ => Real.sin (Real.pi * u) :=
      Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)
    have hc : ∀ a b : ℝ, ContDiff ℝ ∞ fun u : ℝ => a + b * Real.cos (Real.pi * u) := fun a b =>
      contDiff_const.add (contDiff_const.mul
        (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)))
    induction a using Fin.lastCases with
    | last =>
      refine (key _ _ hs.neg (hc ((r' + r) / 2) ((r' - r) / 2))).congr fun x => ?_
      exact twoRings_last T j _ _ _ _
    | cast a =>
      induction a using Fin.lastCases with
      | last =>
        refine (key _ _ hs (hc ((r + r') / 2) ((r - r') / 2))).congr fun x => ?_
        exact twoRings_castSucc_last T j _ _ _ _
      | cast a =>
        refine ((L.contMDiff a).comp contMDiff_snd).congr fun x => ?_
        exact twoRings_castSucc_castSucc T j _ _ _ _ _
  · dsimp only
    congr 1 <;> norm_num <;> ring
  · dsimp only
    congr 1 <;> norm_num <;> ring

end Rings

section Sphere

variable {n : ℕ} {L L' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (n + 1)} {j : Fin n}

/-- Up to isotopy, the last component of the link `L` is the meridian of the component `j`, run
through counterclockwise, in a tube around the other components. -/
def EndsInMeridian (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (n + 1)) (j : Fin n) :
    Prop :=
  ∃ (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) (T : Tube K),
    T.PreservesOrientation (Manifold.sphereOrientation 3) ∧ L.IsotopicB (T.withMeridianLink j)

/-- The link with a meridian added ends in this meridian. -/
theorem endsInMeridian_withMeridianLink
    {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {T : Tube K}
    (hT : T.PreservesOrientation (Manifold.sphereOrientation 3)) (j : Fin n) :
    EndsInMeridian (T.withMeridianLink j) j :=
  ⟨K, T, hT, Link.IsotopicB.refl _⟩

/-- Ending in a meridian is a property of the isotopy class. -/
theorem EndsInMeridian.of_isotopicB (h : EndsInMeridian L j) (hL : L'.IsotopicB L) :
    EndsInMeridian L' j := by
  obtain ⟨K, T, hT, hK⟩ := h
  exact ⟨K, T, hT, hL.trans hK⟩

/-- The last component is a meridian if it has the image of one and links its component once. -/
theorem endsInMeridian_of_carrier_eq (T : Tube (L.sublink Fin.castSuccEmb))
    (hc : (L.component (Fin.last n)).carrier = (T.meridian j).carrier)
    (hlk : L.sphereLinkingNumber j.castSucc (Fin.last n) = 1) : EndsInMeridian L j := by
  obtain ⟨K, K', hK, ⟨hK', U, hU, hm⟩, hL⟩ := Link.exists_hasMeridian_of_carrier_eq T j hc hlk
  have h3 : ∀ _ : Fin n, (0 : ℝ) ≤ 3 := fun _ => by norm_num
  refine ⟨_, U.squash (fun _ => 3) h3, Tube.squash_preservesOrientation hU _ h3,
    hL.symm.trans (Link.IsotopicB.of_eq (Link.ext fun a t => ?_))⟩
  induction a using Fin.lastCases with
  | last =>
    rw [Tube.withMeridianLink_last, Tube.squash_apply, Tube.radialShrink_three_exp, ← hm]
    rfl
  | cast a =>
    rw [Tube.withMeridianLink_castSucc, Link.toSphere_apply, hK']
    rfl

/-- A link that ends in a meridian comes from a link of space with a meridian added. -/
theorem EndsInMeridian.exists_hasMeridian (h : EndsInMeridian L j) :
    ∃ (K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n)
      (K' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (n + 1)),
      K.toSphere.IsotopicB (L.sublink Fin.castSuccEmb) ∧ K.HasMeridian j K' ∧
        K'.toSphere.IsotopicB L := by
  obtain ⟨R, T, hT, hL⟩ := h
  obtain ⟨K, K', hK, hm, hK'⟩ := Link.exists_hasMeridian_of_carrier_eq
    (L := T.withMeridianLink j) (T.copy _ fun a t => T.withMeridianLink_castSucc j a t) j
    (Set.iUnion_congr fun a => congrArg Set.range (funext fun t => T.withMeridianLink_last j t))
    ((Tube.sphereLinkingNumber_withMeridianLink hT j j).trans (if_pos rfl))
  exact ⟨K, K', hK.trans (hL.sublink _).symm, hm, hK'.trans hL.symm⟩

/-- **Uniqueness.**  Links that end in a meridian of the same component are isotopic if they are
without it. -/
theorem EndsInMeridian.isotopicB (h : EndsInMeridian L j) (h' : EndsInMeridian L' j)
    (hL : (L.sublink Fin.castSuccEmb).IsotopicB (L'.sublink Fin.castSuccEmb)) :
    L.IsotopicB L' := by
  obtain ⟨K₀, K, h0, hK, h1⟩ := h.exists_hasMeridian
  obtain ⟨K₀', K', h0', hK', h1'⟩ := h'.exists_hasMeridian
  have := hK.isotopicB (Link.isotopic_of_isotopic_toSphere ((h0.trans hL).trans h0'.symm)) hK'
  exact (h1.symm.trans this.toSphere).trans h1'

/-- Other components can be left out or renumbered. -/
theorem EndsInMeridian.sublink (h : EndsInMeridian L j) {m : ℕ} {i : Fin m}
    (g : Fin (m + 1) ↪ Fin (n + 1)) (hlast : g (Fin.last m) = Fin.last n)
    (hi : g i.castSucc = j.castSucc) : EndsInMeridian (L.sublink g) i := by
  obtain ⟨K, T, hT, hL⟩ := h
  have hne : ∀ a : Fin m, g a.castSucc ≠ Fin.last n := fun a e =>
    (Fin.castSucc_lt_last a).ne (g.injective (e.trans hlast.symm))
  let f : Fin m ↪ Fin n := ⟨fun a => (g a.castSucc).castPred (hne a), fun a b e =>
    Fin.castSucc_injective _ (g.injective (Fin.castPred_inj.1 e))⟩
  have hf : ∀ a, (f a).castSucc = g a.castSucc := fun a =>
    Fin.castSucc_castPred _ (hne a)
  refine ⟨K.sublink f, T.sublink f, fun a => hT (f a),
    (hL.sublink g).trans (Link.IsotopicB.of_eq (Link.ext fun a t => ?_))⟩
  rw [Link.sublink_apply]
  induction a using Fin.lastCases with
  | last =>
    rw [hlast, Tube.withMeridianLink_last, Tube.withMeridianLink_last]
    exact congrArg (fun a => T a (0, _)) (Fin.castSucc_injective _ (hi.symm.trans (hf i).symm))
  | cast a =>
    rw [← hf, Tube.withMeridianLink_castSucc, Tube.withMeridianLink_castSucc]
    rfl

/-- The permutation that exchanges the last two numbers. -/
def swapLast (n : ℕ) : Fin (n + 2) ↪ Fin (n + 2) :=
  (Equiv.swap (Fin.last n).castSucc (Fin.last (n + 1))).toEmbedding

/-- The last number goes to the one before it. -/
theorem swapLast_last (n : ℕ) : swapLast n (Fin.last (n + 1)) = (Fin.last n).castSucc :=
  Equiv.swap_apply_right _ _

/-- The last number but one goes to the last one. -/
theorem swapLast_castSucc_last (n : ℕ) : swapLast n (Fin.last n).castSucc = Fin.last (n + 1) :=
  Equiv.swap_apply_left _ _

/-- The other numbers stay. -/
theorem swapLast_castSucc_castSucc (a : Fin n) :
    swapLast n a.castSucc.castSucc = a.castSucc.castSucc :=
  Equiv.swap_apply_of_ne_of_ne (fun e => (Fin.castSucc_lt_last a).ne (Fin.castSucc_injective _ e))
    (Fin.castSucc_lt_last _).ne

/-- **Of two meridians either can be added first.**  If the last component of a link is a meridian
of the component `i`, and the one before it is a meridian of the component `j` without the last one,
then it is a meridian of `j` also in the presence of the last one. -/
theorem EndsInMeridian.swap {L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (n + 2)}
    {i j : Fin n} (h : EndsInMeridian L i.castSucc)
    (h' : EndsInMeridian (L.sublink Fin.castSuccEmb) j) :
    EndsInMeridian (L.sublink (swapLast n)) j.castSucc := by
  obtain ⟨K, T, hT, hL'⟩ := h'
  set U := T.splitTube j 0 hT
  have hU : U.PreservesOrientation (Manifold.sphereOrientation 3) :=
    T.preservesOrientation_splitTube j 0 hT
  set V := T.splitTube i 0 hT
  have hV : V.PreservesOrientation (Manifold.sphereOrientation 3) :=
    T.preservesOrientation_splitTube i 0 hT
  have hL : L.IsotopicB (U.withMeridianLink i.castSucc) :=
    h.isotopicB (endsInMeridian_withMeridianLink hU _) (hL'.trans (Link.IsotopicB.of_eq
      (Link.ext fun a t => (U.withMeridianLink_castSucc _ a t).symm)))
  refine (endsInMeridian_withMeridianLink hV j.castSucc).of_isotopicB
    ((hL.sublink (swapLast n)).trans ?_)
  rcases eq_or_ne i j with rfl | hij
  · set q : ℝ := (√(1 + 16 * 1))⁻¹
    have hq : ∀ t : ℝ, U i.castSucc (0, Complex.exp (t * Complex.I)) = T i (ringCurve 0 q t) := by
      intro t
      have h1 : Complex.normSq (Complex.exp (t * Complex.I)) = 1 := by
        rw [Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I, one_pow]
      rw [Tube.splitTube_castSucc, Tube.splitBase_self, quarterShrink, radialShrink, h1]
      simp [ringCurve, q]
    have h1 : ∀ t : ℝ, T i (0, Complex.exp (t * Complex.I)) = T i (ringCurve 0 1 t) :=
      fun t => by rw [ringCurve, one_smul]
    have hq0 : 0 < q := by positivity
    have hq1 : q ≠ 1 := by
      rw [Ne, inv_eq_one, Real.sqrt_eq_one]
      norm_num
    refine (Link.IsotopicB.of_eq ?_).trans ((isotopicB_twoRings T i hq0 one_pos hq1).trans
      (Link.IsotopicB.of_eq ?_))
    · refine Link.ext fun a t => ?_
      rw [Link.sublink_apply]
      induction a using Fin.lastCases with
      | last =>
        rw [swapLast_last, Tube.withMeridianLink_castSucc, Tube.withMeridianLink_last,
          twoRings_last, h1]
      | cast a =>
        induction a using Fin.lastCases with
        | last =>
          rw [swapLast_castSucc_last, Tube.withMeridianLink_last, twoRings_castSucc_last, hq]
        | cast a => rw [swapLast_castSucc_castSucc, Tube.withMeridianLink_castSucc,
            Tube.withMeridianLink_castSucc, twoRings_castSucc_castSucc]
    · refine Link.ext fun a t => ?_
      induction a using Fin.lastCases with
      | last => rw [Tube.withMeridianLink_last, twoRings_last, hq]
      | cast a =>
        induction a using Fin.lastCases with
        | last => rw [Tube.withMeridianLink_castSucc, Tube.withMeridianLink_last,
            twoRings_castSucc_last, h1]
        | cast a => rw [Tube.withMeridianLink_castSucc,
            Tube.withMeridianLink_castSucc, twoRings_castSucc_castSucc]
  · refine Link.IsotopicB.of_eq (Link.ext fun a t => ?_)
    rw [Link.sublink_apply]
    induction a using Fin.lastCases with
    | last =>
      rw [swapLast_last, Tube.withMeridianLink_castSucc, Tube.withMeridianLink_last,
        Tube.withMeridianLink_last, Tube.splitTube_castSucc, Tube.splitBase_of_ne _ _ _ hij.symm]
    | cast a =>
      induction a using Fin.lastCases with
      | last =>
        rw [swapLast_castSucc_last, Tube.withMeridianLink_last, Tube.withMeridianLink_castSucc,
          Tube.withMeridianLink_last, Tube.splitTube_castSucc, Tube.splitBase_of_ne _ _ _ hij]
      | cast a => rw [swapLast_castSucc_castSucc, Tube.withMeridianLink_castSucc,
          Tube.withMeridianLink_castSucc, Tube.withMeridianLink_castSucc,
          Tube.withMeridianLink_castSucc]

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ in
/-- **An unknot and its meridian can be exchanged.** -/
theorem EndsInMeridian.isotopicB_swap
    {L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2} (h : EndsInMeridian L 0)
    (h0 : (L.component 0).IsotopicB unknot.toSphere) :
    L.IsotopicB (L.reindex (Equiv.swap 0 1)) := by
  obtain ⟨K, K', hK, hm, hK'⟩ := h.exists_hasMeridian
  have hunknot : K.IsotopicB unknot := Link.isotopic_of_isotopic_toSphere
    ((hK.trans (Link.IsotopicB.of_eq (Link.ext fun a t => by
      rw [Fin.fin_one_eq_zero a]; rfl))).trans h0)
  have hL : L.IsotopicB Kirby.complexHopf := hK'.symm.trans (hm.isotopicB_complexHopf hunknot)
  refine (hL.trans ?_).trans (hL.sublink (Equiv.swap 0 1).toEmbedding).symm
  -- three turns in coordinate planes exchange the circles of the Hopf link
  let R := fun (i j : Fin 4) (h : i ≠ j) (φ : ℝ) => InnerProductGeometry.coordRotation i j h φ
  let A := (Kirby.complexHopf.rotate (R 0 2 (by decide) (Real.pi / 2))).rotate
    (R 1 3 (by decide) (Real.pi / 2))
  refine ((Kirby.complexHopf.isotopic_rotate_coordRotation _ _).trans
    (Link.isotopic_rotate_coordRotation _ _ _)).trans
      ((Link.isotopic_rotate_coordRotation A (by decide : (0 : Fin 4) ≠ 1) Real.pi).trans
        (Link.IsotopicB.of_eq (Link.ext fun i t => Subtype.ext ?_)))
  fin_cases i <;> ext k <;> fin_cases k <;>
    simp [A, R, Link.coe_rotate_apply, InnerProductGeometry.coordRotation_apply,
      Kirby.coe_complexHopf_zero, Kirby.coe_complexHopf_one]

end Sphere

end Checks.Plumbing
