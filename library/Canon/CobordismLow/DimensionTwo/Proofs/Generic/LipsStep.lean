import Canon.CobordismLow.DimensionTwo.Proofs.Generic.LipsShift
import Canon.Lemmas.CobordismLow.Generic.SimplexBoundary
import Canon.Other.Proofs.Lemmas.Analysis.Fragmentation

/-!
# One step at the lips

At a critical point of a time function on the plane at which `∂_v f` and its differential vanish
the second derivative along the first coordinate should be positive.  In a family over a simplex,
a small change of times achieves this in a window, over the parameters where a cut-off is one,
and keeps it on a compact set where it held: small polynomials first leave finitely many lips,
then windows open the critical ones.  Nothing changes over the boundary of the simplex, where it
holds in the window, and outside a neighbourhood of the support of the cut-off.

## Main results

* `CobordismLow.DimensionTwo.exists_finiteLipsShift`: finitely many lips.
* `CobordismLow.DimensionTwo.exists_lipsStep`: the step.
-/

open Set Filter Topology Function Canon.Bordism
open scoped ContDiff

noncomputable section

namespace CobordismLow.DimensionTwo

/-- The derivative along the second coordinate of monomials integrated along it is the
polynomial. -/
theorem mixedPartial_integrated {M : ℕ} (d : JetIndex M → ℝ) (c : ℕ × ℕ → ℝ)
    (hd : ∀ a : JetIndex M, c a.exponents = d a) :
    (mixedPartial 0 1 fun e : ℝ × ℝ => ∑ a : JetIndex M, d a * (((a.exponents.2 : ℝ) + 1)⁻¹ *
      monomialValue e (a.exponents.1, a.exponents.2 + 1))) = jetPolynomial M c := by
  have hmono : ∀ a : JetIndex M, ContDiff ℝ ∞ fun e : ℝ × ℝ =>
      d a * (((a.exponents.2 : ℝ) + 1)⁻¹ * monomialValue e (a.exponents.1, a.exponents.2 + 1)) :=
    fun a => contDiff_const.mul (contDiff_const.mul
      ((contDiff_fst.pow _).mul (contDiff_snd.pow _)))
  rw [mixedPartial_sum _ hmono]
  funext z
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [← mul_assoc]
  rw [mixedPartial_monomialValue, hd]
  simp only [Nat.descFactorial_zero, Nat.descFactorial_one, Nat.sub_zero, Nat.add_sub_cancel,
    Nat.cast_one, Nat.cast_add, one_mul]
  have : ((a.exponents.2 : ℝ) + 1) ≠ 0 := by positivity
  field_simp

/-- Near a point where a change is the integrated polynomial, the jet of the changed derivative
along the second coordinate is that of the derivative moved by the polynomial. -/
theorem jetAt_mixedPartial_add_integrated {r : ℕ} {f g : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) (c : JetSpace r) {z : ℝ × ℝ}
    (hnear : g =ᶠ[𝓝 z] fun e => ∑ a : JetIndex (jetOrder r + 1),
      c a * (((a.exponents.2 : ℝ) + 1)⁻¹ * monomialValue e (a.exponents.1, a.exponents.2 + 1))) :
    jetAt (mixedPartial 0 1 fun e => f e + g e) z = jetAt (fun y =>
      mixedPartial 0 1 f y + jetPolynomial (jetOrder r + 1) (jetCoeff c) y) z := by
  have hpoly := mixedPartial_integrated (M := jetOrder r + 1) (fun a => c a) (jetCoeff c)
    fun a => by
      rw [jetCoeff, dif_pos (show a.exponents.1 + a.exponents.2 ≤ jetOrder r + 1 from a.2)]
      rfl
  have hone : mixedPartial 0 1 (fun e => f e + g e) =ᶠ[𝓝 z] fun y =>
      mixedPartial 0 1 f y + jetPolynomial (jetOrder r + 1) (jetCoeff c) y := by
    filter_upwards [mixedPartial_eventuallyEq hnear 0 1] with y hy
    rw [mixedPartial_add hf hg, hy, hpoly]
  exact funext fun q => by simp only [jetAt, (mixedPartial_eventuallyEq hone q.1 q.2).eq_of_nhds]

/-- On a compact set the condition at the lips survives small changes. -/
theorem exists_isLipsValid_add {P : Type*} [TopologicalSpace P] {f : (ℝ × ℝ) × P → ℝ}
    (hf : IsSmoothAlongFibres f univ) {M : Set (P × (ℝ × ℝ))} (hM : IsCompact M)
    (hvalid : ∀ y ∈ M, IsLipsValid (fun e => f (e, y.1)) y.2) :
    ∃ η > 0, ∀ g : ℝ × ℝ → ℝ, ContDiff ℝ ∞ g → ∀ y ∈ M,
      (∀ i j, i ≤ 2 → j ≤ 2 → |mixedPartial i j g y.2| ≤ η) →
        IsLipsValid (fun e => f (e, y.1) + g e) y.2 := by
  obtain ⟨η, hη, hm⟩ := exists_pos_lt_max_of_isLipsValid hf hM hvalid
  refine ⟨η, hη, fun g hg y hy hb hlips hT => ?_⟩
  have hfy : ContDiff ℝ ∞ fun e => f (e, y.1) :=
    hf.contDiff_fibre y.1
  simp only [lipsJet, mixedPartial_add hfy hg, Prod.mk_eq_zero] at hlips
  rw [mixedPartial_add hfy hg] at hT ⊢
  have hneg : ∀ {a b : ℝ}, a + b = 0 → |b| ≤ η → |a| ≤ η := fun h hb => by
    rwa [eq_neg_of_add_eq_zero_left h, abs_neg]
  have hJ : ‖lipsJet (fun e => f (e, y.1)) y.2‖ ≤ η := by
    simp only [lipsJet, Prod.norm_def, Real.norm_eq_abs, max_le_iff]
    exact ⟨hneg hlips.1 (hb 0 1 (by omega) (by omega)),
      hneg hlips.2.1 (hb 1 1 (by omega) (by omega)), hneg hlips.2.2 (hb 0 2 (by omega) le_rfl)⟩
  have hc : η < mixedPartial 2 0 (fun e => f (e, y.1)) y.2 :=
    (lt_max_iff.1 (hm y hy)).resolve_left (not_lt.2 (max_le hJ
      (hneg hT (hb 1 0 (by omega) (by omega)))))
  linarith [neg_abs_le (mixedPartial 2 0 g y.2), hb 2 0 le_rfl (by omega)]

/-- A small change of times by polynomials, cut off in the plane and in the parameters, leaves
finitely many lips in a compact window over the parameters of a closed set away from a
neighbourhood of the boundary. -/
theorem exists_finiteLipsShift {l : ℕ} {f : (ℝ × ℝ) × stdSimplex ℝ (Fin (l + 1)) → ℝ}
    (hf : IsSmoothAlongFibres f univ) {W U : Set (ℝ × ℝ)} (hW : IsCompact W) (hU : IsOpen U)
    (hWU : W ⊆ U) {P₁ K O : Set (stdSimplex ℝ (Fin (l + 1)))} (hP₁ : IsOpen P₁) (hK : IsClosed K)
    (hKP : K ⊆ P₁) (hO : IsOpen O) (hbdO : ∀ p, (∃ j, p j = 0) → p ∈ O) {ε : ℝ} (hε : 0 < ε) :
    ∃ h : (ℝ × ℝ) × stdSimplex ℝ (Fin (l + 1)) → ℝ, IsSmoothAlongFibres h univ ∧
      (∀ p, (∃ j, p j = 0) ∨ p ∉ P₁ → ∀ z, h (z, p) = 0) ∧
      (∃ S, IsCompact S ∧ S ⊆ U ∧ ∀ z ∉ S, ∀ p, h (z, p) = 0) ∧
      (∀ p z i j, i ≤ 2 → j ≤ 3 → |mixedPartial i j (fun e => h (e, p)) z| ≤ ε) ∧
      ∀ p ∈ K, p ∉ O → {z | z ∈ W ∧ lipsJet (fun e => f (e, p) + h (e, p)) z = 0}.Finite := by
  classical
  set r := l + 4
  -- cut-offs in the plane and in the parameter
  obtain ⟨W', hW'c, hWW', hW'U⟩ := exists_compact_between hW hU hWU
  obtain ⟨ρ, hρd, -, hρs, hρ1⟩ := Canon.exists_bumps_sum_eq_one (n := 1) hW'c
    (W := fun _ => U) (fun _ => hU) fun z hz => mem_iUnion.2 ⟨0, hW'U hz⟩
  have hρone : ∀ z ∈ W', ρ 0 z = 1 := fun z hz => by simpa using hρ1 z hz
  obtain ⟨χ₁, hχ₁0, hχ₁1, hχ₁01⟩ := exists_continuous_zero_one_of_isClosed hP₁.isClosed_compl
    hK (Set.disjoint_compl_left_iff_subset.2 hKP)
  -- the polynomials, integrated along the second coordinate and cut off
  let b : JetIndex (jetOrder r + 1) → ℝ × ℝ → ℝ := fun a z => ρ 0 z *
    (((a.exponents.2 : ℝ) + 1)⁻¹ * monomialValue z (a.exponents.1, a.exponents.2 + 1))
  have hb : ∀ a, ContDiff ℝ ∞ (b a) := fun a =>
    (hρd 0).mul (contDiff_const.mul ((contDiff_fst.pow _).mul (contDiff_snd.pow _)))
  have hbs : ∀ a, tsupport (b a) ⊆ tsupport (ρ 0) := fun a =>
    tsupport_mul_subset_left
  obtain ⟨τ, hτ, hτe⟩ := exists_abs_mixedPartial_sum_le hb
    (fun a => (hρs 0).1.of_isClosed_subset (isClosed_tsupport _) (hbs a)) 2 3 hε
  obtain ⟨c, hc0, hcτ, hflat⟩ := exists_forall_not_isFlatJet (r := r) (by omega)
    (isSmoothAlongFibres_mixedPartial hf 0 1 : IsSmoothAlongFibres
      (fun q : (ℝ × ℝ) × stdSimplex ℝ (Fin (l + 1)) =>
        mixedPartial 0 1 (fun e => f (e, q.2)) q.1) univ)
    hW hτ hO fun s hs => hbdO s hs
  let h₁ : (ℝ × ℝ) × stdSimplex ℝ (Fin (l + 1)) → ℝ := fun q =>
    ∑ a, (χ₁ q.2 * c q.2 a) * b a q.1
  have hh₁ : IsSmoothAlongFibres h₁ univ :=
    isSmoothAlongFibres_sum_mul (a := fun a p => χ₁ p * c p a) (fun a => by fun_prop) hb
  refine ⟨h₁, hh₁, fun p hp z => Finset.sum_eq_zero fun a _ => ?_,
    ⟨tsupport (ρ 0), (hρs 0).1, (hρs 0).2, fun z hz p => Finset.sum_eq_zero fun a _ =>
      mul_eq_zero_of_right _ (image_eq_zero_of_notMem_tsupport fun h' => hz (hbs a h'))⟩,
    fun p => hτe (fun a => χ₁ p * c p a) fun a => ?_, fun p hp hpO => ?_⟩
  · rcases hp with hp | hp
    · simp [hc0 p hp]
    · simp [hχ₁0 hp]
  · rw [abs_mul, abs_of_nonneg (hχ₁01 p).1]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hχ₁01 p).2).trans
      ((norm_le_pi_norm (c p) a).trans (hcτ p).le)
  -- the jets in the window are those of the moved derivative
  refine finite_setOf_lipsJet_eq_zero (r := r)
    ((hf.add hh₁).contDiff_fibre p) hW fun z hz => ?_
  have hnear : (fun e => h₁ (e, p)) =ᶠ[𝓝 z] fun e => ∑ a : JetIndex (jetOrder r + 1),
      c p a * (((a.exponents.2 : ℝ) + 1)⁻¹ *
        monomialValue e (a.exponents.1, a.exponents.2 + 1)) := by
    filter_upwards [isOpen_interior.mem_nhds (hWW' hz)] with y hy
    simp only [h₁, b, hρone y (interior_subset hy), hχ₁1 hp, Pi.one_apply, one_mul]
  exact fun hflat' => hflat p hpO z hz
    (jetAt_mixedPartial_add_integrated (hf.contDiff_fibre p) (hh₁.contDiff_fibre p) (c p) hnear ▸
      hflat')

/-- **One step at the lips.** -/
theorem exists_lipsStep {l : ℕ} {f : (ℝ × ℝ) × stdSimplex ℝ (Fin (l + 1)) → ℝ}
    (hf : IsSmoothAlongFibres f univ) {W W₀ U : Set (ℝ × ℝ)} (hW : IsCompact W)
    (hW₀ : IsClosed W₀) (hW₀W : W₀ ⊆ interior W) (hU : IsOpen U) (hWU : W ⊆ U)
    {V : Set (stdSimplex ℝ (Fin (l + 1)) × (ℝ × ℝ))} (hV : IsCompact V)
    (χ : C(stdSimplex ℝ (Fin (l + 1)), ℝ)) (hχ : ∀ p, χ p ∈ Icc (0 : ℝ) 1)
    {P₁ : Set (stdSimplex ℝ (Fin (l + 1)))} (hP₁ : IsOpen P₁) (hχP₁ : tsupport χ ⊆ P₁)
    (hvalid : ∀ p z, (p, z) ∈ V ∨ ((∃ j, p j = 0) ∧ z ∈ W₀) →
      IsLipsValid (fun e => f (e, p)) z) {ε : ℝ} (hε : 0 < ε) :
    ∃ h : (ℝ × ℝ) × stdSimplex ℝ (Fin (l + 1)) → ℝ, IsSmoothAlongFibres h univ ∧
      (∀ p, (∃ j, p j = 0) ∨ p ∉ P₁ → ∀ z, h (z, p) = 0) ∧
      (∃ S, IsCompact S ∧ S ⊆ U ∧ ∀ z ∉ S, ∀ p, h (z, p) = 0) ∧
      (∀ p z i j, i ≤ 1 → j ≤ 3 → |mixedPartial i j (fun e => h (e, p)) z| ≤ ε) ∧
      ∀ p z, (p, z) ∈ V ∨ (z ∈ W₀ ∧ χ p = 1) →
        IsLipsValid (fun e => f (e, p) + h (e, p)) z := by
  -- a neighbourhood of the boundary where nothing is to do
  have hW₀W' : W₀ ⊆ W := hW₀W.trans interior_subset
  have hW₀c : IsCompact W₀ := hW.of_isClosed_subset hW₀ hW₀W'
  obtain ⟨O, hO, hbdO, hOgood⟩ := normal_exists_closure_subset
    isClosed_setOf_exists_eq_zero (isOpen_setOf_forall_isLipsValid hf hW₀c)
    fun p hp z hz => hvalid p z (.inr ⟨hp, hz⟩)
  let M : Set (stdSimplex ℝ (Fin (l + 1)) × (ℝ × ℝ)) := V ∪ closure O ×ˢ W₀
  obtain ⟨η, hη, hηM⟩ := exists_isLipsValid_add hf (M := M)
    (hV.union (isClosed_closure.isCompact.prod hW₀c)) fun y hy => hy.elim
      (fun h => hvalid y.1 y.2 (.inl h)) fun h => hOgood h.1 y.2 h.2
  -- finitely many lips away from the boundary
  obtain ⟨h₁, hh₁, hzero₁, ⟨S₁, hS₁, hS₁U, hout₁⟩, hbound₁, hfin₁⟩ :=
    exists_finiteLipsShift hf hW hU hWU hP₁ (isClosed_tsupport χ) hχP₁ hO (fun p hp => hbdO hp)
      (lt_min (half_pos hε) hη)
  let g : (ℝ × ℝ) × stdSimplex ℝ (Fin (l + 1)) → ℝ := fun q => f q + h₁ q
  have hgs : IsSmoothAlongFibres g univ := hf.add hh₁
  have hh₁p : ∀ p, ContDiff ℝ ∞ fun e => h₁ (e, p) := fun p =>
    hh₁.contDiff_fibre p
  have hfin : ∀ p ∈ closure (closure O)ᶜ ∩ tsupport χ,
      {z | z ∈ W ∧ lipsJet (fun e => g (e, p)) z = 0}.Finite := fun p hp =>
    hfin₁ p hp.2 fun hpO => by
      obtain ⟨y, hy, hy'⟩ := mem_closure_iff_nhds.1 hp.1 O (hO.mem_nhds hpO)
      exact hy' (subset_closure hy)
  have hvalid₁ : ∀ y ∈ M, IsLipsValid (fun e => g (e, y.1)) y.2 := fun y hy =>
    hηM _ (hh₁p y.1) y hy fun i j hi hj =>
      (hbound₁ y.1 y.2 i j hi (by omega)).trans (min_le_right _ _)
  -- windows
  obtain ⟨h₂, hh₂, hzero₂, ⟨S₂, hS₂, hS₂U, hout₂⟩, hbound₂, hval₂⟩ :=
    exists_lipsShift hgs hW hW₀ isOpen_interior hW₀W hW₀W' isClosed_closure
      (A := closure O) (V := V) hV.isClosed χ hχ hfin
      (fun p z _ hpz => hvalid₁ (p, z) (hpz.elim Or.inl fun h => Or.inr h)) (half_pos hε)
  refine ⟨fun q => h₁ q + h₂ q, hh₁.add hh₂, fun p hp z => ?_,
    ⟨S₁ ∪ S₂, hS₁.union hS₂, union_subset hS₁U ((hS₂U.trans interior_subset).trans hWU),
      fun z hz p => by simp [hout₁ z (fun h => hz (.inl h)), hout₂ z (fun h => hz (.inr h))]⟩,
    fun p z i j hi hj => ?_, fun p z hpz => ?_⟩
  · show h₁ (z, p) + h₂ (z, p) = 0
    rw [hzero₁ p hp z, hzero₂ p (hp.elim (fun h => .inl (subset_closure (hbdO h))) fun h =>
      .inr (image_eq_zero_of_notMem_tsupport fun h' => h (hχP₁ h'))) z, add_zero]
  · have hh₂p : ContDiff ℝ ∞ fun e => h₂ (e, p) :=
      hh₂.contDiff_fibre p
    rw [mixedPartial_add (hh₁p p) hh₂p]
    refine (abs_add_le _ _).trans ?_
    linarith [(hbound₁ p z i j (by omega) hj).trans (min_le_left _ _), hbound₂ p z i j hi hj]
  · have hassoc : (fun e => f (e, p) + (h₁ (e, p) + h₂ (e, p))) =
        fun e => g (e, p) + h₂ (e, p) := funext fun e => (add_assoc _ _ _).symm
    show IsLipsValid (fun e => f (e, p) + (h₁ (e, p) + h₂ (e, p))) z
    rw [hassoc]
    by_cases hzW : z ∈ W
    · exact fun hl => (hval₂ p z hzW hl).2 hpz
    · have hpV : (p, z) ∈ V := hpz.resolve_right fun h => hzW (hW₀W' h.1)
      have he : (fun e => g (e, p) + h₂ (e, p)) =ᶠ[𝓝 z] fun e => g (e, p) := by
        filter_upwards [hS₂.isClosed.isOpen_compl.mem_nhds
          (fun h => hzW (interior_subset (hS₂U h)))] with y hy
        simp [hout₂ y hy p]
      exact (hvalid₁ (p, z) (.inl hpV)).congr he

end CobordismLow.DimensionTwo
