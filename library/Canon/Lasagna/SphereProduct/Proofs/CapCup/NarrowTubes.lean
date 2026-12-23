/-
The cobordism that caps a pair of parallels off and bears it anew, in narrow tubes.
-/
import Canon.FoamCategories.Kirby.ColouredHomology.Proofs.Periodicity.SaddleLocal.SubBirth
import Canon.Lasagna.SphereProduct.Proofs.CapCup.Fold
import Canon.Lasagna.SphereProduct.Proofs.Shapes.Operators

/-!
# Cup after cap in narrow tubes

The strands of a cable of narrow tubes move within the discs of the tube to the strands of a cable
of the tube.  The map of this motion carries permutations to permutations, and the cobordism
`⌣ ∘ ⌢` of the last pair of parallels of a narrow tube to that of the last pair of its component.

## Main definitions and results

* `Lasagna.Shape.isBornMotion_linePath`: parallels moving below an arc that moves above the axis.
* `Lasagna.SubTube.IsNarrowMotion`: the motions.
* `Lasagna.SubTube.IsNarrowMotion.comp_permMap`: their maps and permutations.
* `Lasagna.SubTube.exists_capCup_square`: their maps and the cobordism `⌣ ∘ ⌢`.
-/

open scoped Manifold ContDiff DirectSum
open Metric Set

noncomputable section

namespace Lasagna

/-- The space `ℝ⁴` of the diagrams. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

variable {m : ℕ}

/-- **Parallels that move below the axis and an arc that moves above it**, from one arc along
segments to another, both run from the right to the left. -/
theorem Shape.isBornMotion_linePath {σ : Type} {cmp : σ → Fin m} {dir : σ → ℝ}
    {q₀ q₁ lam : σ → ℝ} {i : Fin m} {B₀ B₁ : ℝ → ℂ}
    (hW : IsMotion cmp dir (linePath q₀ q₁ lam)) (hlam : ∀ a, 0 < lam a)
    (h₀ : ContDiff ℝ ∞ B₀) (h₁ : ContDiff ℝ ∞ B₁)
    (him₀ : ∀ u ∈ Icc (0 : ℝ) 1, 0 ≤ (B₀ u).im) (him₁ : ∀ u ∈ Icc (0 : ℝ) 1, 0 ≤ (B₁ u).im)
    (hne₀ : ∀ a, cmp a = i → ∀ u ∈ Icc (0 : ℝ) 1, B₀ u ≠ q₀ a)
    (hne₁ : ∀ a, cmp a = i → ∀ u ∈ Icc (0 : ℝ) 1, B₁ u ≠ q₁ a)
    (hre₀ : ∀ u ∈ Ico (0 : ℝ) (1 / 2), (B₀ (1 - u)).re < (B₀ u).re)
    (hre₁ : ∀ u ∈ Ico (0 : ℝ) (1 / 2), (B₁ (1 - u)).re < (B₁ u).re)
    (hmid₀ : (deriv B₀ (1 / 2)).re < 0) (hmid₁ : (deriv B₁ (1 / 2)).re < 0) :
    IsBornMotion cmp dir (linePath q₀ q₁ lam) i (fun t u => (1 - t) • B₀ u + t • B₁ u) 0 := by
  have mix : ∀ {t x y x' y' : ℝ}, t ∈ Icc (0 : ℝ) 1 → x < y → x' < y' →
      (1 - t) * x + t * x' < (1 - t) * y + t * y' := fun {t x y x' y'} ht h h' => by
    rcases ht.1.eq_or_lt with rfl | h₀
    · linarith
    · nlinarith [mul_le_mul_of_nonneg_left h.le (sub_nonneg.2 ht.2), mul_pos h₀ (sub_pos.2 h')]
  refine ⟨hW, ((contDiff_const.sub contDiff_fst).smul (h₀.comp contDiff_snd)).add
    (contDiff_fst.smul (h₁.comp contDiff_snd)), fun a ha t ht u hu e => ?_, fun t ht u hu e => ?_,
    fun t ht e => ?_⟩
  · rcases ht.1.eq_or_lt with rfl | h₀
    · exact hne₀ a ha u hu (by simpa [linePath_zero] using e)
    rcases ht.2.eq_or_lt with rfl | h₁
    · exact hne₁ a ha u hu (by simpa [linePath_one] using e)
    · have := congrArg Complex.im e
      simp only [Complex.add_im, Complex.smul_im, smul_eq_mul] at this
      linarith [(im_linePath_le (q₀ := q₀) (q₁ := q₁) a (hlam a) ht).2 ⟨h₀, h₁⟩,
        mul_nonneg (sub_nonneg.2 ht.2) (him₀ u hu), mul_nonneg ht.1 (him₁ u hu)]
  · have := congrArg Complex.re e
    simp only [Complex.add_re, Complex.smul_re, smul_eq_mul] at this
    exact (mix ht (hre₀ u hu) (hre₁ u hu)).ne' this
  · have := congrArg Complex.re (((((h₀.differentiable (by simp)) _).hasDerivAt.const_smul
      (1 - t)).add (((h₁.differentiable (by simp)) (1 / 2)).hasDerivAt.const_smul
        t)).deriv.symm.trans e)
    simp only [Complex.add_re, Complex.smul_re, smul_eq_mul, Complex.zero_re] at this
    have := mix ht hmid₀ hmid₁
    linarith

namespace SubTube

variable {N : ℕ} {k : (Fin m → ℕ) × (Fin m → ℕ)} {k₀ : (Fin N → ℕ) × (Fin N → ℕ)}

/-- **A motion of the strands of narrow tubes** within the discs of the tube, to the strands of a
cable of the tube. -/
structure IsNarrowMotion (ε : ℝ) (c : Fin N → Fin m) (δ p : Fin N → ℝ) (f : Strand k₀ ≃ Strand k)
    (P : Strand k₀ → ℝ → ℂ) : Prop where
  /-- It keeps components and directions. -/
  target : ∀ a, (f a).1 = c a.1 ∧ (f a).direction = δ a.1 * a.direction
  /-- It is a motion. -/
  motion : Shape.IsMotion (fun a : Strand k₀ => c a.1) (fun a => δ a.1 * a.direction) P
  /-- It starts at the strands of the narrow tubes. -/
  apply_zero : ∀ a, P a 0 = place ε (δ a.1) (p a.1) a.point
  /-- It ends at the strands of the tube. -/
  apply_one : ∀ a, P a 1 = (f a).point
  /-- It stays in the open disc. -/
  norm_lt : ∀ a, ∀ s ∈ Icc (0 : ℝ) 1, ‖P a s‖ < 1

variable {L : Knot.Link (𝓡 3) (sphere (0 : E4) 1) m} {T : Knot.Tube L}
  {L' : Knot.Link (𝓡 3) (sphere (0 : E4) 1) N} {T' : Knot.Tube L'} {ε : ℝ} {c : Fin N → Fin m}
  {δ p : Fin N → ℝ} {R : Type} [Field R] {A : Theory.{0} R 2} {f g : Strand k₀ ≃ Strand k}
  {P Q : Strand k₀ → ℝ → ℂ}

/-- **A permutation of the strands is the map of a motion** close to the axis. -/
theorem exists_permMotion (hfac : ∀ q, A.FactorsThroughSymmetricGroups T q) (π : CablePerm k)
    {η : ℝ} (hη : 0 < η) : ∃ Q : Strand k → ℝ → ℂ,
      Shape.IsMotion (fun a : Strand k => a.1) Strand.direction Q ∧ (∀ a, Q a 0 = a.point) ∧
      (∀ a, Q a 1 = (π.onStrands a).point) ∧ (∀ a, ∀ s ∈ Icc (0 : ℝ) 1, |(Q a s).im| ≤ η) ∧
      A.IsMotionMap (fun a : Strand k => a.1) Strand.direction Q T 0 1 (A.permMap (hfac k) π) := by
  have hpl := Shape.isPlaced_cable T k
  obtain ⟨C, hC, hCle⟩ := exists_norm_point_le (k := k)
  obtain ⟨lam, hlam, hlam'⟩ := Shape.exists_bends (σ := Strand k) (η := min η ((1 - C) / 2))
    (lt_min hη (by linarith))
  let Q := Shape.linePath (fun a : Strand k => a.point.re) (fun a => (π.onStrands a).point.re) lam
  have hreal : ∀ a : Strand k, (a.point.re : ℂ) = a.point := fun a =>
    Complex.ext rfl (by simp [Shape.point_im])
  have hπ := BraidShell.onStrands_fst π
  have Q0 : ∀ a, Q a 0 = a.point := fun a => (Shape.linePath_zero _ _ _ a).trans (hreal a)
  have Q1 : ∀ a, Q a 1 = (π.onStrands a).point := fun a =>
    (Shape.linePath_one _ _ _ a).trans (hreal _)
  have hQ : Shape.IsMotion (fun a : Strand k => a.1) Strand.direction Q := by
    refine Shape.isMotion_linePath hpl.dir_sq hlam (fun a b h e => ?_) fun a b h e => ?_
    · exact Strand.point_injective h ((hreal a).symm.trans ((congrArg _ e).trans (hreal b)))
    · exact π.onStrands.injective (Strand.point_injective (((hπ a).1.trans h).trans (hπ b).1.symm)
        ((hreal _).symm.trans ((congrArg _ e).trans (hreal _))))
  have hball : ∀ a, ∀ s ∈ Icc (0 : ℝ) 1, ‖Q a s‖ < 1 := fun a s hs =>
    Shape.norm_linePath_lt a (C := C) (η := (1 - C) / 2)
      ((Complex.abs_re_le_norm _).trans (hCle a)) ((Complex.abs_re_le_norm _).trans (hCle _))
      (hlam' a).1 ((hlam' a).2.trans (min_le_right _ _)) (by linarith) hs
  have hQ₀ : Shape.IsPlaced T (cable T k) (fun a : Strand k => a.1) (fun a => Q a 0)
      Strand.direction := by
    simpa only [Q0] using hpl
  obtain ⟨q, hq, -⟩ := A.exists_motionEquiv hQ hQ₀ (K' := cable T k)
    (hpl.reindex π.onStrands (fun a => (hπ a).1.symm) Q1 fun a => (hπ a).2.symm)
  obtain ⟨hstill, hid⟩ := A.isMotionMap_still hpl.dir_sq
    (fun a b h e => Strand.point_injective h e) hpl
  obtain ⟨b, E, hE, hb, hmap⟩ := A.exists_braid_motionMap hQ hstill Q0
    (fun a t ht => ⟨hball a t ht, (hCle a).trans_lt hC⟩) hQ₀ π.onStrands (Equiv.refl _)
    (fun a => ⟨⟨(hπ a).1, (hπ a).2, Q1 a⟩, rfl, rfl, rfl⟩) hq hid
  refine ⟨Q, hQ, Q0, Q1, fun a s hs => ?_, ?_⟩
  · show |-(lam a * (s * (1 - s)))| ≤ η
    rw [abs_neg, abs_of_nonneg (mul_nonneg (hlam' a).1.le (mul_nonneg hs.1 (by linarith [hs.2])))]
    exact (mul_le_of_le_one_right (hlam' a).1.le (by nlinarith [hs.1, hs.2])).trans
      ((hlam' a).2.trans (min_le_left _ _))
  · rw [← CablePerm.ext_onStrands hb, ← Theory.totalMap_eq_permMap hfac hE]
    rw [LinearMap.comp_id] at hmap
    rwa [hmap]

/-- The strands of the narrow tubes are where the motion starts. -/
theorem IsNarrowMotion.isPlaced_start (h : IsSubTube T T' ε c δ p)
    (hP : IsNarrowMotion ε c δ p f P) :
    Shape.IsPlaced T (cable T' k₀) (fun a : Strand k₀ => c a.1) (fun a => P a 0)
      fun a => δ a.1 * a.direction := by
  simpa only [hP.apply_zero] using isPlaced_push h (Shape.isPlaced_cable T' k₀)

/-- The strands of the tube are where it ends. -/
theorem IsNarrowMotion.isPlaced_end (T : Knot.Tube L) (hP : IsNarrowMotion ε c δ p f P) :
    Shape.IsPlaced T (cable T k) (fun a : Strand k₀ => c a.1) (fun a => P a 1)
      fun a => δ a.1 * a.direction :=
  (Shape.isPlaced_cable T k).reindex f (fun a => (hP.target a).1.symm) hP.apply_one
    fun a => (hP.target a).2.symm

/-- **Their maps differ by permutations.** -/
theorem IsNarrowMotion.eq_permMap_comp (hfac : ∀ q, A.FactorsThroughSymmetricGroups T q)
    (h : IsSubTube T T' ε c δ p) (hP : IsNarrowMotion ε c δ p f P)
    (hQ : IsNarrowMotion ε c δ p g Q) (π : CablePerm k) (hπ : ∀ a, π.onStrands (f a) = g a)
    {e e' : (⨁ d, A.space (cable T' k₀) d) →ₗ[R] ⨁ d, A.space (cable T k) d}
    (he : A.IsMotionMap (fun a : Strand k₀ => c a.1) (fun a => δ a.1 * a.direction) P T 0 1 e)
    (he' : A.IsMotionMap (fun a : Strand k₀ => c a.1) (fun a => δ a.1 * a.direction) Q T 0 1 e') :
    e' = A.permMap (hfac k) π ∘ₗ e := by
  obtain ⟨b, E, hE, hb, hmap⟩ := A.exists_braid_motionMap hQ.motion hP.motion
    (fun a => (hQ.apply_zero a).trans (hP.apply_zero a).symm)
    (fun a s hs => ⟨hQ.norm_lt a s hs, hP.norm_lt a s hs⟩) (hQ.isPlaced_start h) g f
    (fun a => ⟨⟨(hQ.target a).1, (hQ.target a).2, hQ.apply_one a⟩, (hP.target a).1,
      (hP.target a).2, hP.apply_one a⟩) he' he
  have hbπ : b.perm = π := CablePerm.ext_onStrands fun a => by
    obtain ⟨a, rfl⟩ := f.surjective a
    rw [hb, hπ]
  rw [← hmap, Theory.totalMap_eq_permMap hfac hE, hbπ]

/-- Places in narrow discs stay close to their middles. -/
theorem abs_re_place_le {ε δ p : ℝ} (hε : 0 < ε) (hδ : δ * δ = 1) (z : ℂ) :
    |(place ε δ p z).re| ≤ |p| + 2 * ε := by
  have h : |Real.arctan z.re| ≤ 2 :=
    (abs_le.2 ⟨(Real.neg_pi_div_two_lt_arctan _).le, (Real.arctan_lt_pi_div_two _).le⟩).trans
      (by linarith [Real.pi_le_four])
  have hd : |δ| = 1 := by rcases mul_self_eq_one_iff.1 hδ with e | e <;> simp [e]
  rw [re_place]
  refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
  rw [abs_mul, hd, one_mul, abs_mul, abs_of_pos hε, mul_comm 2 ε]
  exact mul_le_mul_of_nonneg_left h hε.le

/-- **Their maps carry permutations to permutations.** -/
theorem IsNarrowMotion.comp_permMap (hfac : ∀ q, A.FactorsThroughSymmetricGroups T q)
    (hfac' : ∀ q, A.FactorsThroughSymmetricGroups T' q) (h : IsSubTube T T' ε c δ p) {C : ℝ}
    (hC : C < 1) (hroom : ∀ j, |p j| + 2 * ε ≤ C) (hP : IsNarrowMotion ε c δ p f P)
    {e : (⨁ d, A.space (cable T' k₀) d) →ₗ[R] ⨁ d, A.space (cable T k) d}
    (he : A.IsMotionMap (fun a : Strand k₀ => c a.1) (fun a => δ a.1 * a.direction) P T 0 1 e)
    (π₀ : CablePerm k₀) (π : CablePerm k)
    (hπ : ∀ a, π.onStrands (f a) = f (π₀.onStrands a)) :
    e ∘ₗ A.permMap (hfac' k₀) π₀ = A.permMap (hfac k) π ∘ₗ e := by
  obtain ⟨Q, hQ, Q0, Q1, hQim, hq⟩ := exists_permMotion hfac' π₀ (half_pos (sub_pos.2 hC))
  have hπ₀ := BraidShell.onStrands_fst π₀
  have hpl := Shape.isPlaced_cable T' k₀
  have hQ₀ : Shape.IsPlaced T' (cable T' k₀) (fun a : Strand k₀ => a.1) (fun a => Q a 0)
      Strand.direction := by
    simpa only [Q0] using hpl
  have hc : (fun a => c (π₀.onStrands a).1) = fun a : Strand k₀ => c a.1 :=
    funext fun a => by rw [(hπ₀ a).1]
  have hd : (fun a => δ (π₀.onStrands a).1 * (π₀.onStrands a).direction) =
      fun a : Strand k₀ => δ a.1 * a.direction := funext fun a => by rw [(hπ₀ a).1, (hπ₀ a).2]
  have hP' := hP.motion.reindex π₀.onStrands
  have he' := he.reindex π₀.onStrands
  simp only [Function.comp_def, hc, hd] at hP' he'
  have hK := (hP.isPlaced_start h).reindex (K := cable T' k₀) π₀.onStrands
    (fun a => by rw [(hπ₀ a).1]) (fun _ => rfl) fun a => by rw [(hπ₀ a).1, (hπ₀ a).2]
  obtain ⟨P₂, hP₂, h0, h1, hball, he₂⟩ := A.exists_glued_motionMap (isMotion_push h hQ) hP'
    (fun a => by rw [Q1, hP.apply_zero, (hπ₀ a).1])
    (fun a s hs => ⟨(Complex.norm_le_abs_re_add_abs_im _).trans_lt (by
      rw [im_place]
      linarith [hQim a s hs, hroom a.1,
        abs_re_place_le (p := p a.1) h.pos (h.dir_sq a.1) (Q a s)]), hP.norm_lt _ s hs⟩)
    (isPlaced_push h hQ₀) hK (K'' := cable T k)
    ((hP.isPlaced_end T).reindex π₀.onStrands (fun a => by rw [(hπ₀ a).1]) (fun _ => rfl)
      fun a => by rw [(hπ₀ a).1, (hπ₀ a).2])
    (isMotionMap_push h hQ hQ₀ (hpl.reindex π₀.onStrands (fun a => (hπ₀ a).1.symm) Q1
      fun a => (hπ₀ a).2.symm) hq) he'
  have hP₃ : IsNarrowMotion ε c δ p (π₀.onStrands.trans f) P₂ :=
    ⟨fun a => by rw [Equiv.trans_apply, (hP.target _).1, (hP.target _).2, (hπ₀ a).1, (hπ₀ a).2]
                 exact ⟨rfl, rfl⟩,
      hP₂, fun a => by rw [h0, Q0], fun a => (h1 a).trans (hP.apply_one _), hball⟩
  exact hP.eq_permMap_comp hfac h hP₃ π hπ he he₂

/-- **The cobordism `⌣ ∘ ⌢` of a narrow tube is a fold of the tube.** -/
theorem carrier_capCup (h : IsSubTube T T' ε c δ p) {j₀ : Fin N} {i : Fin m} (hi : c j₀ = i)
    {E : Diagram (fun _ : Unit => cable T' (addPair k₀ j₀)) (cable T' (addPair k₀ j₀))}
    (hE : StatementNotions.IsCapCup T' j₀ E) {W : Strand k₀ → ℝ → ℂ} {Γ : ℝ → ℝ → ℂ} {s : ℝ}
    (hW : ∀ a, W a s = place ε (δ a.1) (p a.1) a.point)
    (hΓ : Γ s = fun u => place ε (δ j₀) (p j₀) (bornArc k₀ j₀ (orientTime (δ j₀) u))) :
    E.surface.carrier = Shape.carrier T (Shape.ofCurves (Shape.pairComp (fun a => c a.1) i)
      (Shape.foldCurve W (fun a => δ a.1 * a.direction) Γ fun _ => s)) := by
  subst hi
  have hδ := h.dir_sq
  have hd : ∀ a : Strand k₀, a.direction * a.direction = 1 := (Shape.isPlaced_cable T' k₀).dir_sq
  have hmem : ∀ j (t : ℝ) (z : ℂ), (T' j (t, z) : E4) =
      T (c j) (δ j * t, place ε (δ j) (p j) z) := fun j t z => by rw [h.eq]; rfl
  have hδt : ∀ j (t : ℝ), δ j * (δ j * t) = t := fun j t => by rw [← mul_assoc, hδ, one_mul]
  have htime : ∀ b u, orientTime (δ j₀) (Shape.foldTime b u) =
      Shape.foldTime b (orientTime (δ j₀) u) ∧
        Shape.foldRadius b (orientTime (δ j₀) u) = Shape.foldRadius b u := fun b u => by
    rcases mul_self_eq_one_iff.1 (hδ j₀) with e | e
    · simp [orientTime, e]
    · have e' : ∀ u, orientTime (δ j₀) u = 1 - u := fun u => by
        simp only [orientTime, e]
        ring
      rw [e', e', Shape.foldTime_one_sub, Shape.foldRadius_eq, Shape.foldRadius_eq, mul_sub,
        mul_one, Real.sin_pi_sub]
      exact ⟨rfl, rfl⟩
  have hinv : ∀ u, orientTime (δ j₀) (orientTime (δ j₀) u) = u := fun u => by
    simp only [orientTime]
    linear_combination (u - 1 / 2) * hδ j₀
  have hΓ' := congrFun hΓ
  rw [hE.carrier_eq_fold (cmp := fun a => a.1) (W := fun a _ => a.point)
    (Γ := fun _ => bornArc k₀ j₀) (s := 0) hd (Equiv.refl _) (fun _ => rfl) (fun _ => rfl) rfl]
  ext z
  rw [Shape.mem_carrier_stillFold hd, Shape.mem_carrier_stillFold fun a => by
    rw [mul_mul_mul_comm, hδ, hd, one_mul]]
  refine or_congr ⟨?_, ?_⟩ ⟨?_, ?_⟩
  · rintro ⟨a, t, ρ, hρ, rfl⟩
    exact ⟨a, δ a.1 * t, ρ, hρ, by rw [hW, hmem]⟩
  · rintro ⟨a, t, ρ, hρ, rfl⟩
    exact ⟨a, δ a.1 * t, ρ, hρ, by rw [hW, hmem, hδt]⟩
  · rintro ⟨b, t, u, hu, rfl⟩
    exact ⟨b, δ j₀ * t, orientTime (δ j₀) u, orientTime_mem (hδ j₀) hu, by
      rw [hΓ', hmem, (htime b u).2, ← (htime b u).1, hinv]⟩
  · rintro ⟨b, t, u, hu, rfl⟩
    exact ⟨b, δ j₀ * t, orientTime (δ j₀) u, orientTime_mem (hδ j₀) hu, by
      rw [hΓ', hmem, (htime b u).2, ← (htime b u).1, hδt]⟩

/-- **The cobordism `⌣ ∘ ⌢` in a narrow tube and in the tube.** -/
theorem exists_capCup_square (hI : ∀ K : SphereLink, A.IgnoresFraming K)
    (h : IsSubTube T T' ε c δ p) {C : ℝ} (hC : C < 1) (hroom : ∀ j, |p j| + 2 * ε ≤ C)
    (α : Strand k₀ ≃ Strand k)
    (hα : ∀ a, (α a).1 = c a.1 ∧ (α a).direction = δ a.1 * a.direction)
    {j₀ : Fin N} {i : Fin m} (hi : c j₀ = i) {s : Bool} (hs : δ j₀ = if s then 1 else -1) :
    ∃ (P : Strand (addPair k₀ j₀) → ℝ → ℂ) (e : (⨁ d, A.space (cable T' (addPair k₀ j₀)) d) ≃ₗ[R]
        ⨁ d, A.space (cable T (addPair k i)) d),
      IsNarrowMotion ε c δ p (birthImage α j₀ i s) P ∧
      A.IsMotionMap (fun a : Strand (addPair k₀ j₀) => c a.1) (fun a => δ a.1 * a.direction) P T
        0 1 e.toLinearMap ∧
      ∀ (E₀ : Diagram (fun _ : Unit => cable T' (addPair k₀ j₀)) (cable T' (addPair k₀ j₀)))
        (E : Diagram (fun _ : Unit => cable T (addPair k i)) (cable T (addPair k i))),
        StatementNotions.IsCapCup T' j₀ E₀ → StatementNotions.IsCapCup T i E →
          e.toLinearMap ∘ₗ A.totalMap E₀ = A.totalMap E ∘ₗ e.toLinearMap := by
  have hδ : δ j₀ * δ j₀ = 1 := h.dir_sq j₀
  have hreal : ∀ (l : (Fin m → ℕ) × (Fin m → ℕ)) (a : Strand l), (a.point.re : ℂ) = a.point :=
    fun l a => Complex.ext rfl (by simp [Shape.point_im])
  have hreal₀ : ∀ a : Strand k₀, ((place ε (δ a.1) (p a.1) a.point).re : ℂ) =
      place ε (δ a.1) (p a.1) a.point := fun a =>
    Complex.ext rfl (by rw [Complex.ofReal_im, im_place, Shape.point_im])
  obtain ⟨C', hC', hCle⟩ := exists_norm_point_le (k := addPair k i)
  set D := max C C'
  have hD : D < 1 := max_lt hC hC'
  obtain ⟨lam, hlam, hlam'⟩ :=
    Shape.exists_bends (σ := Strand k₀) (η := (1 - D) / 2) (by linarith)
  -- the parallels
  set q₀ : Strand k₀ → ℝ := fun a => (place ε (δ a.1) (p a.1) a.point).re with hq₀
  set q₁ : Strand k₀ → ℝ := fun a => (α a).point.re with hq₁
  have hW : Shape.IsMotion (fun a : Strand k₀ => c a.1) (fun a => δ a.1 * a.direction)
      (Shape.linePath q₀ q₁ lam) := by
    refine Shape.isMotion_linePath (fun a => ?_) hlam (fun a b hc e => ?_) fun a b hc e => ?_
    · rw [mul_mul_mul_comm, h.dir_sq, (Shape.isPlaced_cable T' k₀).dir_sq, one_mul]
    · obtain ⟨e₁, e₂⟩ := h.place_injective hc ((hreal₀ a).symm.trans
        ((congrArg _ e).trans (hreal₀ b)))
      exact Strand.point_injective e₁ e₂
    · exact α.injective (Strand.point_injective (((hα a).1.trans hc).trans (hα b).1.symm)
        ((hreal _ _).symm.trans ((congrArg _ e).trans (hreal _ _))))
  -- the arc
  set B : ℝ → ℂ := fun u => place ε (δ j₀) (p j₀) (bornArc k₀ j₀ (orientTime (δ j₀) u))
  have hB : ContDiff ℝ ∞ B := (contDiff_place _ _ _).comp ((contDiff_bornArc k₀ j₀).comp
    (contDiff_const.add (contDiff_const.mul contDiff_id)))
  have hborn := Shape.isBornMotion_linePath (i := i) hW (fun a => (hlam' a).1) hB
    (contDiff_bornArc k i)
    (fun u hu => by rw [im_place]; exact bornArc_im_nonneg (orientTime_mem hδ hu) j₀)
    (fun u hu => bornArc_im_nonneg hu i)
    (fun a ha u hu e => by
      obtain ⟨hj, e'⟩ := h.place_injective (hi.trans ha.symm) (e.trans (hreal₀ a))
      exact Shape.bornArc_ne_point k₀ j₀ a hj.symm (orientTime_mem hδ hu) e')
    (fun a ha u hu e => Shape.bornArc_ne_point k i (α a) ((hα a).1.trans ha) hu
      (e.trans (hreal _ _)))
    (fun u hu => by
      obtain ⟨r₁, r₂⟩ := re_placeArc (k₀ := k₀) (p := p j₀) h.pos hδ j₀ hu
      exact r₂.trans r₁)
    (fun u hu => ((bornArc_re k i (s := 1 - u) ⟨by linarith [hu.2], by linarith [hu.1]⟩).2
      (by linarith [hu.2])).trans ((bornArc_re k i ⟨hu.1, by linarith [hu.2]⟩).1 hu.2))
    (re_deriv_placeArc h.pos hδ j₀) (deriv_bornArc_half_re k i)
  set W := Shape.linePath q₀ q₁ lam
  set Γ : ℝ → ℝ → ℂ := fun t u => (1 - t) • B u + t • bornArc k i u
  have W0 : ∀ a, W a 0 = place ε (δ a.1) (p a.1) a.point := fun a =>
    (Shape.linePath_zero _ _ _ a).trans (hreal₀ a)
  have W1 : ∀ a, W a 1 = (α a).point := fun a =>
    (Shape.linePath_one _ _ _ a).trans (hreal _ _)
  have Γ0 : Γ 0 = B := funext fun u => by simp [Γ]
  have Γ1 : Γ 1 = bornArc k i := funext fun u => by simp [Γ]
  -- the strands after the birth
  set G := birthImage α j₀ i s
  set Φ := birthIndex k₀ j₀ s
  have hΦ : ∀ a, Shape.pairComp (fun a : Strand k₀ => c a.1) i (Φ a) = c a.1 ∧
      Shape.pairDir (fun a : Strand k₀ => δ a.1 * a.direction) (Φ a) = δ a.1 * a.direction ∧
      Shape.pairPath W Γ (Φ a) 0 = place ε (δ a.1) (p a.1) a.point ∧
      Shape.pairPath W Γ (Φ a) 1 = (G a).point := fun a => by
    rcases Strand.old_or_born a with ⟨a, rfl⟩ | ⟨b, rfl⟩
    · rw [birthIndex_old, birthImage_old, Strand.point_old, Strand.point_old]
      simp [Shape.pairComp, Shape.pairDir, Shape.pairPath, W0, W1]
    · rw [birthIndex_born, birthImage_born, Strand.point_born, Strand.point_born,
        Strand.direction_born]
      simp only [Shape.pairComp, Shape.pairDir, Shape.pairPath, Sum.elim_inr, Strand.fst_born,
        Γ0, Γ1, hi, hs, true_and, and_true, B]
      cases b <;> cases s <;> norm_num [orientTime]
  have hG : ∀ a, (G a).1 = c a.1 ∧ (G a).direction = δ a.1 * a.direction := fun a => by
    rcases Strand.old_or_born a with ⟨a, rfl⟩ | ⟨b, rfl⟩
    · rw [birthImage_old]
      simpa using hα a
    · rw [birthImage_born]
      simp only [Strand.fst_born, Strand.direction_born, hi, hs, true_and]
      cases b <;> cases s <;> norm_num
  let P : Strand (addPair k₀ j₀) → ℝ → ℂ := fun a => Shape.pairPath W Γ (Φ a)
  have hup : Shape.IsMotion (Shape.pairComp (fun a : Strand k₀ => c a.1) i)
      (Shape.pairDir fun a => δ a.1 * a.direction) (Shape.pairPath W Γ) := by
    simpa using hborn.isMotion_pairPath (left_mem_Icc.2 zero_le_one)
  have hcomp : (fun a => Shape.pairComp (fun a : Strand k₀ => c a.1) i (Φ a)) =
      fun a : Strand (addPair k₀ j₀) => c a.1 := funext fun a => (hΦ a).1
  have hdir : (fun a => Shape.pairDir (fun a : Strand k₀ => δ a.1 * a.direction) (Φ a)) =
      fun a : Strand (addPair k₀ j₀) => δ a.1 * a.direction := funext fun a => (hΦ a).2.1
  have hP : IsNarrowMotion ε c δ p G P := by
    refine ⟨hG, ?_, fun a => (hΦ a).2.2.1, fun a => (hΦ a).2.2.2, fun a t ht => ?_⟩
    · have := hup.reindex Φ
      simp only [Function.comp_def, hcomp, hdir] at this
      exact this
    · have h₀ : |(P a 0).re| ≤ D := by
        rw [show P a 0 = _ from (hΦ a).2.2.1]
        exact ((abs_re_place_le h.pos (h.dir_sq _) _).trans (hroom _)).trans (le_max_left _ _)
      have h₁ : |(P a 1).re| ≤ D := by
        rw [show P a 1 = _ from (hΦ a).2.2.2]
        exact ((Complex.abs_re_le_norm _).trans (hCle _)).trans (le_max_right _ _)
      have i₀ : (P a 0).im = 0 := by rw [show P a 0 = _ from (hΦ a).2.2.1, im_place, Shape.point_im]
      have i₁ : (P a 1).im = 0 := by rw [show P a 1 = _ from (hΦ a).2.2.2, Shape.point_im]
      simp only [P] at h₀ h₁ i₀ i₁ ⊢
      generalize Φ a = x at h₀ h₁ i₀ i₁ ⊢
      rcases x with b | b
      · refine Shape.norm_linePath_lt b (C := D) (η := (1 - D) / 2) ?_ ?_ (hlam' b).1 (hlam' b).2
          (by linarith) ht
        · rwa [Shape.pairPath, Sum.elim_inl, W0] at h₀
        · rwa [Shape.pairPath, Sum.elim_inl, W1] at h₁
      · simp only [Shape.pairPath, Sum.elim_inr, Γ0, Γ1] at h₀ h₁ i₀ i₁ ⊢
        refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_
        simp only [Γ, Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im,
          smul_eq_mul, i₀, i₁, mul_zero, add_zero, abs_zero]
        rw [abs_le] at h₀ h₁
        refine lt_of_le_of_lt (abs_le.2 ⟨?_, ?_⟩) hD <;> nlinarith [ht.1, ht.2]
  have hKm : Shape.IsPlaced T (cable T' (addPair k₀ j₀))
      (Shape.pairComp (fun a : Strand k₀ => c a.1) i) (fun a => Shape.pairPath W Γ a 0)
      (Shape.pairDir fun a : Strand k₀ => δ a.1 * a.direction) :=
    (hP.isPlaced_start h).reindex Φ.symm (fun a => by rw [← (hΦ _).1, Φ.apply_symm_apply])
      (fun a => by simp only [P, Φ.apply_symm_apply])
      fun a => by rw [← (hΦ _).2.1, Φ.apply_symm_apply]
  have hKp : Shape.IsPlaced T (cable T (addPair k i))
      (Shape.pairComp (fun a : Strand k₀ => c a.1) i) (fun a => Shape.pairPath W Γ a 1)
      (Shape.pairDir fun a : Strand k₀ => δ a.1 * a.direction) :=
    (hP.isPlaced_end T).reindex Φ.symm (fun a => by rw [← (hΦ _).1, Φ.apply_symm_apply])
      (fun a => by simp only [P, Φ.apply_symm_apply])
      fun a => by rw [← (hΦ _).2.1, Φ.apply_symm_apply]
  obtain ⟨e, he, -⟩ := A.exists_motionEquiv hup hKm hKp
  refine ⟨P, e, hP, ?_, fun E₀ E hE₀ hE => ?_⟩
  · have := Theory.IsMotionMap.reindex Φ he
    simp only [Function.comp_def, hcomp, hdir] at this
    exact this
  · refine Theory.totalMap_fold_comm hI hborn ?_ ?_ hKm hKp he E₀ E hE₀.1 hE.1
      (carrier_capCup h hi hE₀ W0 Γ0)
      (hE.carrier_eq_fold hW.dir_sq α (fun a => (hα a).1) W1 Γ1)
    · rw [Γ0]; exact (re_deriv_placeArc h.pos hδ j₀).ne
    · rw [Γ1]; exact (deriv_bornArc_half_re k i).ne

end SubTube

end Lasagna

end
