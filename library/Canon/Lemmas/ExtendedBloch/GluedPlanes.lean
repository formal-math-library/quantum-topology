/-
The space of flattenings, glued from copies of the split plane.
-/
import Canon.Lemmas.ContinuousLog.Annulus
import Canon.Lemmas.ExtendedBloch.FlatteningSpace

/-!
# The space of flattenings as an identification space

Neumann makes his cover of `ℂ ∖ {0, 1}` from copies `P × {(p, q)}` of the plane split along the rays
`(-∞, 0)` and `(1, ∞)`, by gluing them along the two sides of the slits. The space that results is
that of the flattenings with the topology given by the log-parameters.

## Main results

* `FlattenedBloch.Flattening.exists_homeomorph_gluedPlanes`: the space of flattenings is the
  identification space, the flattening `(z; p, q)` being the class of `(z, p, q)`.
-/

namespace FlattenedBloch

open Complex ContinuousLog Filter PreBloch Topology
open scoped Real ComplexConjugate

/-- Copies of a closed set of shapes map properly to the flattenings when their log-parameters are
continuous functions of the shape, shifted by the multiples of `π i`. -/
theorem isProperMap_of_logParam {S : Set Shape} (hS : IsClosed S) {a b : S → ℂ} (ha : Continuous a)
    (hb : Continuous b) (f : S × ℤ × ℤ → Flattening) (hz : ∀ x, (f x).z = x.1)
    (h₀ : ∀ x, (f x).logParam 0 = a x.1 + x.2.1 * π * I)
    (h₁ : ∀ x, (f x).logParam 1 = b x.1 + x.2.2 * π * I) : IsProperMap f := by
  have hf : Continuous f := continuous_induced_rng.2 <| by
    have hc : Continuous ((↑) : ℤ → ℂ) := continuous_of_discreteTopology
    simp only [Function.comp_def, h₀, h₁]
    fun_prop
  have hπ : (π : ℂ) * I ≠ 0 := mul_ne_zero (ofReal_ne_zero.2 Real.pi_ne_zero) I_ne_zero
  have : T2Space Flattening := .of_injective_continuous (fun G H h =>
    FurtherTheory.FlattenedBlochGroup.logParam_injective <| funext fun k => by
      obtain ⟨h₀, h₁⟩ := Prod.mk.inj h
      fin_cases k
      exacts [h₀, h₁, congrArg₂ (fun a b => -a - b) h₀ h₁]) continuous_induced_dom
  -- integers whose multiples of `π i` converge are constant in the end
  have hint : ∀ (u : Ultrafilter (S × ℤ × ℤ)) (n : S × ℤ × ℤ → ℤ) (c : ℂ),
      Tendsto (fun x => (n x : ℂ) * π * I) u (𝓝 c) → ∃ m, Tendsto n u (𝓝 m) := fun u n c h => by
    have h' : Tendsto (fun x => (n x : ℝ)) u (𝓝 (c / (π * I)).re) :=
      ((continuous_re.tendsto _).comp (h.div_const (π * I))).congr fun x => by
        simp [mul_assoc, hπ]
    obtain ⟨m, -, hm⟩ := (isProperMap_iff_ultrafilter.1
      Int.isClosedEmbedding_coe_real.isProperMap).2 (𝒰 := u.map n) h'
    exact ⟨m, hm⟩
  refine isProperMap_iff_ultrafilter.2 ⟨hf, fun u F hF => ?_⟩
  have hs : Tendsto (fun x : S × ℤ × ℤ => (x.1 : Shape)) u (𝓝 F.z) :=
    (((continuous_shape.subtype_mk fun F => F.z.2).tendsto F).comp hF).congr hz
  have hFS : F.z ∈ S := hS.mem_of_tendsto hs (.of_forall fun x => x.1.2)
  have hs' : Tendsto (fun x : S × ℤ × ℤ => x.1) u (𝓝 ⟨F.z, hFS⟩) := tendsto_subtype_rng.2 hs
  have hw : Tendsto (fun x => ((f x).logParam 0, (f x).logParam 1)) u
      (𝓝 (F.logParam 0, F.logParam 1)) := (continuous_induced_dom.tendsto F).comp hF
  obtain ⟨p, hp⟩ := hint u (fun x => x.2.1) _ ((hw.fst_nhds.sub ((ha.tendsto _).comp hs')).congr
    fun x => by simp [h₀])
  obtain ⟨q, hq⟩ := hint u (fun x => x.2.2) _ ((hw.snd_nhds.sub ((hb.tendsto _).comp hs')).congr
    fun x => by simp [h₁])
  have hx : (u : Filter (S × ℤ × ℤ)) ≤ 𝓝 (⟨F.z, hFS⟩, p, q) := hs'.prodMk_nhds (hp.prodMk_nhds hq)
  exact ⟨_, tendsto_nhds_unique ((hf.tendsto _).mono_left hx) hF, hx⟩

/-- The logarithm of the closed lower half plane in the principal logarithm. -/
theorem logLower_zero_eq_ite {z : ℂ} (hz : z ≠ 0) [Decidable (z ∈ slitPlane)] :
    logLower 0 z = if z ∈ slitPlane then log z else log z - 2 * π * I := by
  simp only [logLower, sub_zero, log_conj_eq_ite, mem_slitPlane_iff_arg, hz, ne_eq,
    not_false_eq_true, and_true, ite_not]
  split_ifs with h
  · refine Complex.ext (by simp) ?_
    simp [log_im, h]
    ring
  · exact conj_conj _

/-- **The space of flattenings is Neumann's identification space.** Let `P` be `ℂ ∖ {0, 1}` split
along the rays `(-∞, 0)` and `(1, ∞)`: the closed upper and the closed lower half plane without `0`
and `1`, joined along `(0, 1)`, so that a real number `x` outside `[0, 1]` occurs twice, as `x + 0i`
and `x - 0i`. In `P × ℤ × ℤ` one identifies `(x + 0i, p, q)` with `(x - 0i, p + 2, q)` for `x < 0`
and with `(x - 0i, p, q + 2)` for `1 < x`. The topology of the flattenings is that of the quotient,
and `(z; p, q)` is the class of `(z, p, q)`, over a slit from above if `z < 0` and from below if
`1 < z`. -/
theorem Flattening.exists_homeomorph_gluedPlanes :
    ∃ e : Quot (fun a b : Quot (fun u v : {z : Shape // 0 ≤ z.1.im} ⊕ {z : Shape // z.1.im ≤ 0} =>
          ∃ x h h', x.1.re ∈ Set.Ioo 0 1 ∧ u = .inl ⟨x, h⟩ ∧ v = .inr ⟨x, h'⟩) × ℤ × ℤ =>
        ∃ x h h' p q, a = (.mk _ (.inl ⟨x, h⟩), p, q) ∧
          (x.1.re < 0 ∧ b = (.mk _ (.inr ⟨x, h'⟩), p + 2, q) ∨
            1 < x.1.re ∧ b = (.mk _ (.inr ⟨x, h'⟩), p, q + 2))) ≃ Flattening,
      Flattening.instTopologicalSpace = .coinduced e inferInstance ∧ ∀ z p q,
        (∀ h, (z.1.im = 0 → z.1.re < 1) → e (.mk _ (.mk _ (.inl ⟨z, h⟩), p, q)) = ⟨z, p, q⟩) ∧
          ∀ h, (z.1.im = 0 → 0 < z.1.re) → e (.mk _ (.mk _ (.inr ⟨z, h⟩), p, q)) = ⟨z, p, q⟩ := by
  classical
  let f : {z : Shape // 0 ≤ z.1.im} × ℤ × ℤ → Flattening := fun x =>
    ⟨x.1.1, x.2.1, if 1 - x.1.1.1 ∈ slitPlane then x.2.2 else x.2.2 + 2⟩
  let g : {z : Shape // z.1.im ≤ 0} × ℤ × ℤ → Flattening := fun x =>
    ⟨x.1.1, if x.1.1.1 ∈ slitPlane then x.2.1 else x.2.1 - 2, x.2.2⟩
  have h₁ : ∀ z : Shape, 1 - z.1 ≠ 0 := fun z => sub_ne_zero.2 z.2.2.symm
  have hf : IsProperMap f := by
    have hc : Continuous fun z : {z : Shape // 0 ≤ z.1.im} => logLower 0 (1 - z.1.1) :=
      (continuousOn_logLower 0).comp_continuous (by fun_prop) fun z => ⟨by simpa using z.2, h₁ _⟩
    refine isProperMap_of_logParam (S := {z : Shape | 0 ≤ z.1.im})
      (isClosed_le continuous_const (continuous_im.comp continuous_subtype_val))
      (continuousOn_log_upper.comp_continuous (by fun_prop) fun z => ⟨z.2, z.1.2.1⟩) hc.neg f
      (fun _ => rfl) (fun _ => rfl) fun x => ?_
    simp only [f, Flattening.logParam, Matrix.cons_val, Pi.neg_apply, logLower_zero_eq_ite (h₁ _)]
    split_ifs
    · rfl
    · push_cast
      ring
  have hg : IsProperMap g := by
    have hc : Continuous fun z : {z : Shape // z.1.im ≤ 0} => log (1 - z.1.1) :=
      continuousOn_log_upper.comp_continuous (by fun_prop) fun z => ⟨by simpa using z.2, h₁ _⟩
    refine isProperMap_of_logParam (S := {z : Shape | z.1.im ≤ 0})
      (isClosed_le (continuous_im.comp continuous_subtype_val) continuous_const)
      ((continuousOn_logLower 0).comp_continuous (by fun_prop) fun z =>
        ⟨(congrArg im (sub_zero _)).trans_le z.2, z.1.2.1⟩) hc.neg g (fun _ => rfl) (fun x => ?_)
      fun _ => rfl
    simp only [g, Flattening.logParam, Matrix.cons_val, Function.comp_apply,
      logLower_zero_eq_ite x.1.1.2.1]
    split_ifs
    · rfl
    · push_cast
      ring
  have hs : ∀ x : Shape, x.1.im = 0 → (x.1 ∈ slitPlane ↔ 0 < x.1.re) := fun x h => by
    simp [mem_slitPlane_iff, h]
  have hs' : ∀ x : Shape, x.1.im = 0 → (1 - x.1 ∈ slitPlane ↔ x.1.re < 1) := fun x h => by
    simp [mem_slitPlane_iff, h]
  -- the two half planes for each pair of integers, and the map from the identification space
  let k : ℤ × ℤ → {z : Shape // 0 ≤ z.1.im} ⊕ {z : Shape // z.1.im ≤ 0} → Flattening := fun n =>
    Sum.elim (fun z => f (z, n)) fun z => g (z, n)
  let r := fun u v : {z : Shape // 0 ≤ z.1.im} ⊕ {z : Shape // z.1.im ≤ 0} =>
    ∃ x h h', x.1.re ∈ Set.Ioo 0 1 ∧ u = .inl ⟨x, h⟩ ∧ v = .inr ⟨x, h'⟩
  let R : Quot r × ℤ × ℤ → Quot r × ℤ × ℤ → Prop := fun a b =>
    ∃ x h h' p q, a = (.mk _ (.inl ⟨x, h⟩), p, q) ∧
      (x.1.re < 0 ∧ b = (.mk _ (.inr ⟨x, h'⟩), p + 2, q) ∨
        1 < x.1.re ∧ b = (.mk _ (.inr ⟨x, h'⟩), p, q + 2))
  have hkr : ∀ n a b, r a b → k n a = k n b := by
    rintro n _ _ ⟨y, h, h', hy, rfl, rfl⟩
    simp [k, f, g, hs y (h'.antisymm h), hs' y (h'.antisymm h), hy.1, hy.2]
  let φ : Quot r × ℤ × ℤ → Flattening := fun x => x.1.lift (k x.2) (hkr x.2)
  have hφR : ∀ a b, R a b → φ a = φ b := by
    rintro _ _ ⟨y, h, h', p, q, rfl, ⟨hy, rfl⟩ | ⟨hy, rfl⟩⟩ <;>
      simp [φ, k, f, g, hs y (h'.antisymm h), hs' y (h'.antisymm h), hy.not_gt]
    exacts [hy.trans one_pos, fun h => absurd (one_pos.trans hy) h.not_gt]
  let ψ : Quot R → Flattening := Quot.lift φ hφR
  have hψ : Continuous ψ := continuous_quot_lift _ <| continuous_prod_of_discrete_right.2 fun n =>
    show Continuous (Quot.lift (k n) (hkr n)) from continuous_quot_lift _
      ((hf.continuous.comp (.prodMk_left n)).sumElim (hg.continuous.comp (.prodMk_left n)))
  -- it is closed, as it is so on the two half planes
  have hclosed : IsClosedMap ψ := fun C hC => by
    have hA : Continuous fun x : {z : Shape // 0 ≤ z.1.im} × ℤ × ℤ =>
        (Quot.mk _ (.mk _ (.inl x.1), x.2) : Quot R) := continuous_quot_mk.comp
      (((continuous_quot_mk.comp continuous_inl).comp continuous_fst).prodMk continuous_snd)
    have hB : Continuous fun x : {z : Shape // z.1.im ≤ 0} × ℤ × ℤ =>
        (Quot.mk _ (.mk _ (.inr x.1), x.2) : Quot R) := continuous_quot_mk.comp
      (((continuous_quot_mk.comp continuous_inr).comp continuous_fst).prodMk continuous_snd)
    convert (hf.isClosedMap _ (hC.preimage hA)).union (hg.isClosedMap _ (hC.preimage hB))
    ext F
    constructor
    · rintro ⟨⟨⟨z | z⟩, n⟩, hx, rfl⟩
      exacts [.inl ⟨(z, n), hx, rfl⟩, .inr ⟨(z, n), hx, rfl⟩]
    · rintro (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
      exacts [⟨_, hx, rfl⟩, ⟨_, hx, rfl⟩]
  -- its inverse
  let χ : Flattening → Quot R := fun F => if h : 0 ≤ F.z.1.im then
    .mk _ (.mk _ (.inl ⟨F.z, h⟩), F.p, if 1 - F.z.1 ∈ slitPlane then F.q else F.q - 2)
    else .mk _ (.mk _ (.inr ⟨F.z, (not_le.1 h).le⟩), F.p, F.q)
  have hχψ : Function.LeftInverse χ ψ := by
    rintro ⟨⟨⟨z, h⟩ | ⟨z, h⟩⟩, p, q⟩
    · show χ (f (⟨z, h⟩, p, q)) = _
      simp only [χ, f, dif_pos h]
      split_ifs <;> simp
    · show χ (g (⟨z, h⟩, p, q)) = _
      by_cases hz : 0 ≤ z.1.im
      · have hz₀ : z.1.im = 0 := h.antisymm hz
        simp only [χ, g, dif_pos hz, hs z hz₀, hs' z hz₀]
        rcases lt_trichotomy z.1.re 0 with h₀ | h₀ | h₀
        · rw [if_neg h₀.not_gt, if_pos (h₀.trans one_pos)]
          exact Quot.sound ⟨z, hz, h, p - 2, q, rfl, .inl ⟨h₀, by rw [sub_add_cancel]⟩⟩
        · exact absurd (Complex.ext h₀ hz₀) z.2.1
        · rw [if_pos h₀]
          rcases lt_trichotomy z.1.re 1 with h₁ | h₁ | h₁
          · rw [if_pos h₁]
            exact congrArg (fun a => Quot.mk _ (a, p, q))
              (Quot.sound ⟨z, hz, h, ⟨h₀, h₁⟩, rfl, rfl⟩)
          · exact absurd (Complex.ext h₁ hz₀) z.2.2
          · rw [if_neg h₁.not_gt]
            exact Quot.sound ⟨z, hz, h, p, q - 2, rfl, .inr ⟨h₁, by rw [sub_add_cancel]⟩⟩
      · simp only [χ, g, dif_neg hz, mem_slitPlane_iff, (not_le.1 hz).ne, ne_eq, not_false_eq_true,
          or_true, if_true]
  have hψχ : Function.RightInverse χ ψ := fun F => by
    by_cases h : 0 ≤ F.z.1.im
    · simp only [χ, dif_pos h]
      show f (⟨F.z, h⟩, F.p, _) = F
      simp only [f]
      split_ifs <;> simp
    · simp only [χ, dif_neg h]
      show g (⟨F.z, _⟩, F.p, F.q) = F
      simp [g, mem_slitPlane_iff, (not_le.1 h).ne]
  refine ⟨⟨ψ, χ, hχψ, hψχ⟩, (hclosed.isQuotientMap hψ hψχ.surjective).eq_coinduced, fun z p q =>
    ⟨fun h hz => show f (⟨z, h⟩, p, q) = _ from ?_, fun h hz => show g (⟨z, h⟩, p, q) = _ from ?_⟩⟩
  · have : 1 - z.1 ∈ slitPlane := by
      by_cases h₀ : z.1.im = 0
      exacts [(hs' z h₀).2 (hz h₀), mem_slitPlane_iff.2 (.inr (by simpa using h₀))]
    simp [f, this]
  · have : z.1 ∈ slitPlane := by
      by_cases h₀ : z.1.im = 0
      exacts [(hs z h₀).2 (hz h₀), mem_slitPlane_iff.2 (.inr h₀)]
    simp [g, this]

end FlattenedBloch
