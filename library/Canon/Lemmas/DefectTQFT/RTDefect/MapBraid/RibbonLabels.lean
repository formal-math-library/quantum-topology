/-
Ribbon maps of decorated spheres keep the labels near the punctures.
-/
import Canon.Lemmas.ComplementaryLemmas.RTDefect.WallPieces
import Canon.Lemmas.DefectTQFT.RTDefect.MapBraid.Labels
import Canon.Lemmas.DefectTQFT.RTDefect.MapBraid.RibbonMap

/-!
# Ribbon maps and labels

A ribbon braid that carries the punctures to like punctures and turns their strands comes from a map
of the decorated sphere, as soon as it is corrected so that walls come to walls.

## Main results

* `DefectTQFT.RTDefect.IsRibbonMap.mem_decoratedGroup`
-/

open CategoryTheory hiding IsPreconnected
open Set Filter Topology DefectTQFT.StratifiedComplex Homeomorph ComplementaryLemmas.RTDefect
open FurtherNotions.RTDefect FurtherTheory FurtherTheory.RTDefect MonoidalCategory TensorCat
open scoped OnePoint
open Braid (BraidGroup)

noncomputable section

universe v

namespace DefectTQFT.RTDefect

variable {k : Type v} [Field k] {ι : Type (v + 1)} {C : ι → Type (v + 1)}
  [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)]
  [∀ i, MonoidalCategory (C i)] [∀ i, BraidedCategory (C i)] {θ : ∀ i, 𝟭 (C i) ≅ 𝟭 (C i)}
  {P : ∀ i j, FoldedProduct k (θ i) (θ j)}
  {E : ∀ {n : ℕ} (f : Fin n → ι), RegionProduct k fun a => θ (f a)}

/-- The walls at a strand are the same after a turn. -/
theorem StrandLabel.IsTurn.getElem?_walls {I : Finset ι} {X : StrandLabel P E I} {r : ℤ}
    {ρ : X.obj ≅ X.obj} (h : X.IsTurn r ρ) (hX : 0 < X.walls.length) (m : ℤ) :
    X.walls[((m + r) % X.walls.length).toNat]? = X.walls[(m % X.walls.length).toNat]? := by
  match X with
  | .inl x =>
    obtain ⟨p, c, rfl, -, h', -⟩ := h
    have hl : (StrandLabel.walls (.inl x : StrandLabel P E I)).length = x.1.size :=
      List.length_ofFn
    rw [hl] at hX ⊢
    have h0 := Int.emod_nonneg m (by omega : (x.1.size : ℤ) ≠ 0)
    have h1 := Int.emod_lt_of_pos m (by omega : (0 : ℤ) < x.1.size)
    obtain ⟨j, hj⟩ : ∃ j : Fin x.1.size, m % x.1.size = (j : ℕ) :=
      ⟨⟨(m % x.1.size).toNat, by omega⟩, (Int.toNat_of_nonneg h0).symm⟩
    have h1 : (m + (p + c * x.1.size)) % x.1.size = ((finRotate x.1.size ^ p) j : ℕ) := by
      rw [val_finRotate_pow, ← add_assoc, Int.add_mul_emod_self_right, Int.add_emod, hj]
      push_cast
      rw [Int.add_emod_emod]
    rw [h1, hj, Int.toNat_natCast, Int.toNat_natCast, StrandLabel.walls, List.getElem?_ofFn,
      List.getElem?_ofFn, dif_pos (Fin.is_lt _), dif_pos (Fin.is_lt _)]
    exact congrArg (fun w => some (w.1.1, w.2)) (h' j)
  | .inr w =>
    obtain ⟨c, rfl, -⟩ := h
    have hl : ((StrandLabel.walls (.inr w : StrandLabel P E I)).length : ℤ) = 2 := rfl
    rw [hl, Int.add_mul_emod_self_right]

/-- At a strand without walls there is one region. -/
theorem strandRegion_eq_of_length_eq_zero {I : Finset ι} {X : StrandLabel P E I}
    (hX : X.walls.length = 0) (i j : ℕ) : strandRegion X i = strandRegion X j := by
  match X with
  | .inl x =>
    have hx : x.1.size = 0 := List.length_ofFn.symm.trans hX
    exact congrArg x.1.region (Fin.ext (by omega))
  | .inr w => exact absurd hX (by simp [StrandLabel.walls])

/-- The regions at a strand are the same after a turn. -/
theorem StrandLabel.IsTurn.strandRegion_eq {I : Finset ι} {X : StrandLabel P E I} {r : ℤ}
    {ρ : X.obj ≅ X.obj} (h : X.IsTurn r ρ) (m : ℤ) :
    strandRegion X ((m + r) % X.walls.length).toNat =
      strandRegion X (m % X.walls.length).toNat := by
  rcases X.walls.length.eq_zero_or_pos with hX | hX
  · exact strandRegion_eq_of_length_eq_zero hX _ _
  · have h1 := h.getElem?_walls hX m
    obtain ⟨w, hw⟩ : ∃ w, X.walls[(m % X.walls.length).toNat]? = some w := by
      have h2 := Int.emod_lt_of_pos m (by omega : (0 : ℤ) < X.walls.length)
      exact ⟨_, List.getElem?_eq_getElem (by omega)⟩
    rw [(region_of_walls hw).1, (region_of_walls (h1.trans hw)).1]

@[simp]
private theorem sideAngle_sideAngle (b : Bool) (φ : ℝ) : sideAngle b (sideAngle b φ) = φ := by
  cases b <;> simp [sideAngle]

/-- Directions are the same up to full turns. -/
private theorem exists_eq_add_of_exp_eq {b : Bool} {φ φ' : ℝ}
    (h : Complex.exp (sideAngle b φ * Complex.I) = Complex.exp (sideAngle b φ' * Complex.I)) :
    ∃ j : ℤ, φ' = φ + j * (2 * Real.pi) := by
  obtain ⟨j, hj⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
  have h1 : sideAngle b φ = sideAngle b φ' + j * (2 * Real.pi) := by
    have h2 := congrArg Complex.im hj
    simpa using h2
  cases b
  · exact ⟨j, by simp only [sideAngle, Bool.false_eq_true, if_false] at h1; linarith⟩
  · exact ⟨-j, by simp only [sideAngle, if_true] at h1; push_cast; linarith⟩

variable {d : SphereDrawing P E} {left right : ℕ} {back : ∀ b, Fin (d.marks b).length → ℕ}

private theorem IsWallAngles.add_int_mul {q : Puncture d.marks} {t : ℤ → ℝ}
    (h : IsWallAngles back q t) (m j : ℤ) :
    t (m + j * (d.around q.1 q.2).length) = t m + j * (2 * Real.pi) := by
  induction j using Int.induction_on with
  | zero => simp
  | succ i ih => rw [add_mul, one_mul, ← add_assoc, h.add, ih]; push_cast; ring
  | pred i ih =>
    have h1 := h.add (m + (-i - 1) * (d.around q.1 q.2).length)
    rw [show m + (-i - 1) * ((d.around q.1 q.2).length : ℤ) + (d.around q.1 q.2).length =
      m + -i * (d.around q.1 q.2).length by ring, ih] at h1
    push_cast at h1 ⊢
    linarith

/-- The point at the distance `ρ` from the puncture `q` in the direction `φ`. -/
private def ray (q : Puncture d.marks) (ρ φ : ℝ) : OnePoint ℂ :=
  ((place q + ρ * Complex.exp (sideAngle q.1 φ * Complex.I) : ℂ) : OnePoint ℂ)

variable {h : IsEquator d left right back} {c : d.sphere.Space ≃ₜ OnePoint ℂ}
  {t : Puncture d.marks → ℤ → ℝ} {ε : ℝ}

/-- The regions between the walls in a radial chart. -/
private theorem IsRadialChart.labelAt_ray (hc : IsRadialChart h c t ε) {q : Puncture d.marks}
    {m : ℤ} {ρ φ : ℝ} (hρ : ρ ∈ Ioc 0 ε)
    (hφ : 0 < (d.around q.1 q.2).length → t q (m - 1) < φ ∧ φ < t q m) :
    d.sphere.labelAt (c.symm (ray q ρ φ)) =
      some ⟨3, (strandRegion (d.strand q.1 q.2) (m % (d.around q.1 q.2).length).toNat : ι)⟩ := by
  obtain ⟨x, hx⟩ : ∃ x, c.symm (ray q ρ φ) = x := ⟨_, rfl⟩
  have hcx : c x = ray q ρ φ := by rw [← hx, c.apply_symm_apply]
  have hn (ρ : ℝ) (h0 : 0 ≤ ρ) (φ : ℝ) : ‖(ρ * Complex.exp (φ * Complex.I) : ℂ)‖ = ρ := by
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg h0]
  have hz : ‖(place q + ρ * Complex.exp (sideAngle q.1 φ * Complex.I) : ℂ) - place q‖ = ρ := by
    rw [add_sub_cancel_left, hn _ hρ.1.le]
  have hcancel {φ' : ℝ} (h' : (ρ * Complex.exp (sideAngle q.1 φ * Complex.I) : ℂ) =
      ρ * Complex.exp (sideAngle q.1 φ' * Complex.I)) : ∃ j : ℤ, φ' = φ + j * (2 * Real.pi) :=
    exists_eq_add_of_exp_eq (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hρ.1.ne') h')
  rw [hx]
  by_cases hl : ∃ l, d.sphere.labelAt x = some ⟨3, l⟩
  · obtain ⟨l, hl⟩ := hl
    obtain ⟨m', φ', h1, h2, rfl⟩ := hc.region q x _ l hcx (hz.le.trans hρ.2) hl
    rw [hl]
    suffices e : strandRegion (d.strand q.1 q.2) (m' % (d.around q.1 q.2).length).toNat =
        strandRegion (d.strand q.1 q.2) (m % (d.around q.1 q.2).length).toNat by rw [e]
    rcases (d.around q.1 q.2).length.eq_zero_or_pos with hT | hT
    · exact strandRegion_eq_of_length_eq_zero
        ((d.isPuncture q.1 q.2).label_ends.length_eq.symm.trans hT) _ _
    have ha := hc.angles q hT
    rw [hz, add_sub_cancel_left] at h1
    obtain ⟨j, rfl⟩ := hcancel h1
    have h3 := h2 hT
    have h4 := hφ hT
    have h5 : m' - 1 < m + j * (d.around q.1 q.2).length := ha.strictMono.lt_iff_lt.1 (by
      rw [ha.add_int_mul]
      linarith)
    have h6 : m - 1 + j * (d.around q.1 q.2).length < m' := ha.strictMono.lt_iff_lt.1 (by
      rw [ha.add_int_mul]
      linarith)
    rw [show m' = m + j * (d.around q.1 q.2).length by omega, Int.add_mul_emod_self_right]
  · rw [not_exists] at hl
    exfalso
    rcases hc.near q x _ hcx (hz.le.trans hρ.2) hl with hs | ⟨u, hu, hs, hxu⟩
    · have h1 := OnePoint.coe_injective (hcx.symm.trans (hc.isEquatorChart.2.2.1 x q hs))
      rw [h1, sub_self, norm_zero] at hz
      exact hρ.1.ne hz
    obtain ⟨n, hn', rfl⟩ := List.mem_iff_getElem.1 hu
    have hT : 0 < (d.around q.1 q.2).length := by omega
    have ha := hc.angles q hT
    have h1 := OnePoint.coe_injective (hcx.symm.trans (hc.radius q n _ x (by
      rw [Int.emod_eq_of_lt (by omega) (by omega), Int.toNat_natCast,
        List.getElem?_eq_getElem hn']) hs hxu))
    have h2 : x.1 (d.around q.1 q.2)[n] = ρ := by
      rw [h1, add_sub_cancel_left, hn _ (x.2.1 _)] at hz
      exact hz
    rw [h2] at h1
    obtain ⟨j, hj⟩ := hcancel (add_left_cancel h1)
    have h3 := hφ hT
    have h4 : t q (n - j * (d.around q.1 q.2).length) = φ := by
      have h5 := ha.add_int_mul n (-j)
      rw [neg_mul, ← sub_eq_add_neg] at h5
      rw [h5, hj]
      push_cast
      ring
    rw [← h4, ha.strictMono.lt_iff_lt, ha.strictMono.lt_iff_lt] at h3
    omega

/-- The walls at a puncture. -/
private theorem wall_of_getElem? (q : Puncture d.marks) {n u : ℕ}
    (hu : (d.around q.1 q.2)[n]? = some u) : (d.marks q.1)[q.2] ≠ u ∧
      ∃ w, (d.strand q.1 q.2).walls[n]? = some w ∧
        d.sphere.label {(d.marks q.1)[q.2], u} = some ⟨2, w.1⟩ ∧
          (IsInward d.sphere (d.marks q.1)[q.2] u ↔ w.2 = if q.1 then 1 else -1) := by
  have h := d.isPuncture q.1 q.2
  have h1 := (isInward_of_getElem? q hu).1.1
  obtain ⟨hn, rfl⟩ := List.getElem?_eq_some_iff.1 hu
  have hn' : n < (d.strand q.1 q.2).walls.length := h.label_ends.length_eq ▸ hn
  exact ⟨h1, _, List.getElem?_eq_getElem hn', h.label_ends.get hn hn'⟩

/-- The points of a connected part of the regions have one label. -/
private theorem labelAt_eq_of_isPreconnected_region {L : Fin 4 → Type*} {S : StratifiedComplex L 1}
    (hF : S.Frontier) {C : Set S.Space} (hC : IsPreconnected C)
    (hCR : ∀ x ∈ C, ∃ l, S.labelAt x = some ⟨3, l⟩) {x y : S.Space} (hx : x ∈ C) (hy : y ∈ C) :
    S.labelAt x = S.labelAt y := by
  refine hC.induction₂' (fun x y => S.labelAt x = S.labelAt y) (fun x hx => ?_)
    (fun _ _ _ _ _ _ => Eq.trans) hx hy
  obtain ⟨l, hl⟩ := hCR x hx
  filter_upwards [nhdsWithin_le_nhds (eventually_labelAt_eq hF hl)] with y hy
  exact ⟨hl.trans hy.symm, hy.trans hl.symm⟩

private theorem continuous_ray (q : Puncture d.marks) :
    Continuous fun p : ℝ × ℝ => ray q p.1 p.2 := by
  have h : Continuous (sideAngle q.1) := by
    unfold sideAngle
    cases q.1 <;> simp <;> fun_prop
  exact OnePoint.continuous_coe.comp (by fun_prop)

/-- **Ribbon maps keep labels.**  Let a map of the plane move the punctures by a ribbon braid, to
like punctures and by turns of their strands.  Followed by a map `G` that keeps the ends of the
walls at the punctures and a point between any two of them, it is a map of the decorated sphere if
it carries walls to walls. -/
theorem IsRibbonMap.mem_decoratedGroup {β : BraidGroup (size d.marks)}
    {π : Equiv.Perm (Puncture d.marks)} {r : Puncture d.marks → ℤ} {F G : OnePoint ℂ ≃ₜ OnePoint ℂ}
    {ψ : Puncture d.marks → ℝ ≃o ℝ} {g : C(Unmarked (size d.marks), Unmarked (size d.marks))}
    {η : Path.Homotopic.Quotient (above _) (g (above _))} (hF : IsRibbonMap t ε β π r F ψ g η)
    (hc : IsRadialChart h c t ε)
    (hπ : ∀ q, (π q).1 = q.1 ∧ d.strand (π q).1 (π q).2 = d.strand q.1 q.2)
    (hr : ∀ b i, ∃ ρ, (d.strand b i).IsTurn (r ⟨b, i⟩) ρ)
    (hG₀ : ∀ q : Puncture d.marks, G ((place q : ℂ) : OnePoint ℂ) = ((place q : ℂ) : OnePoint ℂ))
    (hG : ∀ (q : Puncture d.marks) (m : ℤ), 0 < (d.around q.1 q.2).length →
      let R := (fun ρ : ℝ => ((place q + ρ * Complex.exp (sideAngle q.1 (t q m) * Complex.I) : ℂ) :
        OnePoint ℂ)) '' Icc 0 (ε / 3)
      G '' R = R)
    (hG' : ∀ (q : Puncture d.marks) (m : ℤ), ∃ φ : ℝ,
      (0 < (d.around q.1 q.2).length → t q (m - 1) < φ ∧ φ < t q m) ∧
        let z : OnePoint ℂ :=
          ((place q + (ε / 3 : ℝ) * Complex.exp (sideAngle q.1 φ * Complex.I) : ℂ) : OnePoint ℂ)
        G z = z)
    (hW : ∀ x, (∀ l, d.sphere.labelAt (c.symm (G (F (c x)))) ≠ some ⟨3, l⟩) ↔
      ∀ l, d.sphere.labelAt x ≠ some ⟨3, l⟩) :
    (c.trans (F.trans G)).trans c.symm ∈ decoratedGroup d.sphere := by
  have hL (q : Puncture d.marks) :
      (d.around q.1 q.2).length = (d.strand q.1 q.2).walls.length :=
    (d.isPuncture q.1 q.2).label_ends.length_eq
  have hT (q : Puncture d.marks) :
      (d.around (π q).1 (π q).2).length = (d.around q.1 q.2).length := by
    rw [hL, hL, (hπ q).2]
  have hε := hc.pos
  have hε3 : ε / 3 ≤ ε := by linarith
  -- the map `F` on the discs at the punctures
  obtain ⟨τ, hτ⟩ : ∃ τ : Puncture d.marks → ℝ → ℝ, ∀ q φ,
      τ q φ = sideAngle q.1 (ψ q (sideAngle q.1 φ)) := ⟨_, fun _ _ => rfl⟩
  have hFr (q : Puncture d.marks) {ρ φ : ℝ} (hρ : ρ ∈ Icc 0 ε) :
      F (ray q ρ φ) = ray (π q) ρ (τ q φ) := by
    rw [ray, hF.disc q ρ _ hρ.1 hρ.2, ray, (hπ q).1, hτ, sideAngle_sideAngle]
  have hτm (q : Puncture d.marks) : StrictMono (τ q) := fun a b hab => by
    rw [hτ, hτ]
    cases q.1
    · simp only [sideAngle, Bool.false_eq_true, if_false]
      have := (ψ q).strictMono (by linarith : Real.pi - b < Real.pi - a)
      linarith
    · exact (ψ q).strictMono hab
  have hτs (q : Puncture d.marks) (φ : ℝ) : ∃ φ₀, τ q φ₀ = φ :=
    ⟨sideAngle q.1 ((ψ q).symm (sideAngle q.1 φ)), by
      rw [hτ, sideAngle_sideAngle, OrderIso.apply_symm_apply, sideAngle_sideAngle]⟩
  have hτt (q : Puncture d.marks) (hq : 0 < (d.around q.1 q.2).length) (m : ℤ) :
      τ q (t q m) = t (π q) (m + r q) := by
    rw [hτ, hF.turn q hq, sideAngle_sideAngle]
  set f := (c.trans (F.trans G)).trans c.symm with hf
  have hfc (x) : c (f x) = G (F (c x)) := c.apply_symm_apply _
  -- the regions
  have hregion (q : Puncture d.marks) (m : ℤ) {ρ φ : ℝ} (hρ : ρ ∈ Ioc 0 (ε / 3))
      (hφ : 0 < (d.around q.1 q.2).length → t q (m - 1) < φ ∧ φ < t q m) :
      d.sphere.labelAt (f (c.symm (ray q ρ φ))) = d.sphere.labelAt (c.symm (ray q ρ φ)) := by
    let A : Set (ℝ × ℝ) := Ioc 0 (ε / 3) ×ˢ
      {φ | 0 < (d.around q.1 q.2).length → t q (m - 1) < φ ∧ φ < t q m}
    have hA : IsPreconnected A := isPreconnected_Ioc.prod (by
      rcases (d.around q.1 q.2).length.eq_zero_or_pos with h0 | h0
      · simpa [h0] using isPreconnected_univ
      · simp only [h0, true_imp_iff]
        exact isPreconnected_Ioo)
    have hlab {p : ℝ × ℝ} (hp : p ∈ A) := hc.labelAt_ray (q := q) (m := m) (ρ := p.1) (φ := p.2)
      ⟨hp.1.1, hp.1.2.trans hε3⟩ hp.2
    obtain ⟨φ₁, h1, h2⟩ := hG' (π q) (m + r q)
    obtain ⟨φ₀, rfl⟩ := hτs q φ₁
    have h3 : ((ε / 3, φ₀) : ℝ × ℝ) ∈ A := ⟨⟨by positivity, le_rfl⟩, fun h0 => by
      have h4 := h1 (by rwa [hT])
      rw [← hτt q h0, show m + r q - 1 = m - 1 + r q by ring, ← hτt q h0, (hτm q).lt_iff_lt,
        (hτm q).lt_iff_lt] at h4
      exact h4⟩
    have h5 := labelAt_eq_of_isPreconnected_region (frontier_sphere d)
      (hA.image (fun p : ℝ × ℝ => f (c.symm (ray q p.1 p.2)))
        (f.continuous.comp (c.symm.continuous.comp (continuous_ray q))).continuousOn) (by
          rintro _ ⟨p, hp, rfl⟩
          by_contra! hn
          exact (hW _).1 (by simpa [hf] using hn) _ (hlab hp)) (mem_image_of_mem _ (⟨hρ, hφ⟩ :
            ((ρ, φ) : ℝ × ℝ) ∈ A)) (mem_image_of_mem _ h3)
    have h6 : f (c.symm (ray q (ε / 3) φ₀)) = c.symm (ray (π q) (ε / 3) (τ q φ₀)) := by
      refine c.injective ?_
      rw [hfc, c.apply_symm_apply, c.apply_symm_apply, hFr q ⟨by positivity, hε3⟩]
      exact h2
    refine h5.trans ((congrArg _ h6).trans ?_)
    obtain ⟨σ, hσ⟩ := hr q.1 q.2
    rw [hc.labelAt_ray (m := m + r q) ⟨by positivity, hε3⟩ h1, hlab (p := (ρ, φ)) ⟨hρ, hφ⟩, hT,
      (hπ q).2, hL, hσ.strandRegion_eq]
  -- the punctures
  choose pt hpt using exists_support_eq_mark d
  have hcpt (q) : c (pt q) = ((place q : ℂ) : OnePoint ℂ) := hc.isEquatorChart.2.2.1 _ q (hpt q)
  have hfpt (q) : f (pt q) = pt (π q) := c.injective (by
    have h1 := hF.disc q 0 0 le_rfl hε.le
    simp only [Complex.ofReal_zero, zero_mul, add_zero] at h1
    rw [hfc, hcpt, hcpt, h1, hG₀])
  have hmark (q : Puncture d.marks) : d.sphere.label {(d.marks (π q).1)[(π q).2]} =
      d.sphere.label {(d.marks q.1)[q.2]} := by
    have h1 := (hπ q).2
    rcases label_mark d q with ⟨x, hx, h2, -⟩ | ⟨x, hx, h2⟩ <;>
    rcases label_mark d (π q) with ⟨y, hy, h3, -⟩ | ⟨y, hy, h3⟩ <;>
    rw [hx, hy] at h1
    · rw [h2, h3, Sum.inl_injective h1]
    · exact absurd h1 (by simp)
    · exact absurd h1 (by simp)
    · rw [h2, h3, Sum.inr_injective h1]
  -- the walls
  have hwall (q : Puncture d.marks) {n u : ℕ} (hu : (d.around q.1 q.2)[n]? = some u) :
      ∃ u', (d.around (π q).1 (π q).2)[((n + r q) % (d.around q.1 q.2).length).toNat]? = some u' ∧
        ∀ x, d.sphere.support x.1 ⊆ {(d.marks q.1)[q.2], u} → x.1 u ≤ ε / 3 → x ≠ pt q →
          d.sphere.support x.1 = {(d.marks q.1)[q.2], u} ∧
            d.sphere.support (f x).1 = {(d.marks (π q).1)[(π q).2], u'} := by
    have hn : n < (d.around q.1 q.2).length := (List.getElem?_eq_some_iff.1 hu).1
    have hj := Int.emod_lt_of_pos (n + r q) (by omega : (0 : ℤ) < (d.around q.1 q.2).length)
    have hj' : ((n + r q) % (d.around q.1 q.2).length).toNat <
        (d.around (π q).1 (π q).2).length := by
      rw [hT]
      omega
    have hu' := List.getElem?_eq_getElem hj'
    refine ⟨_, hu', fun x hs hxu hxp => ?_⟩
    obtain ⟨hqu, -⟩ := wall_of_getElem? q hu
    obtain ⟨hqu', w', -, hw', -⟩ := wall_of_getElem? (π q) hu'
    have hface : {(d.marks (π q).1)[(π q).2], (d.around (π q).1 (π q).2)[_]'hj'} ∈
        d.sphere.faces := mem_faces.2 (by rw [hw']; rfl)
    have h1 : c x = ray q (x.1 u) (t q n) := hc.radius q n u x (by
      rwa [Int.emod_eq_of_lt (by omega) (by omega), Int.toNat_natCast]) hs (hxu.trans hε3)
    have h2 := add_eq_one_of_support_subset hqu hs
    have h3 := hc.le
    obtain ⟨ρ, hρ, h4⟩ : c (f x) ∈ (fun ρ : ℝ => ray (π q) ρ (t (π q) (n + r q))) ''
        Icc 0 (ε / 3) := by
      refine (hG (π q) (n + r q) (by omega)).subset ⟨_, ⟨x.1 u, ⟨x.2.1 u, hxu⟩, rfl⟩, ?_⟩
      rw [hfc, h1, hFr q ⟨x.2.1 u, hxu.trans hε3⟩, hτt q (by omega)]
      rfl
    have hρ0 : ρ ≠ 0 := by
      rintro rfl
      refine hxp (f.injective (c.injective ?_))
      rw [← h4, hfpt, hcpt]
      simp [ray]
    have hρ' : ρ ∈ Ioo (0 : ℝ) 1 := ⟨hρ.1.lt_of_ne' hρ0, by linarith [hρ.2]⟩
    have h5 := support_edgePoint hface hqu' hρ'
    have h6 : f x = edgePoint hface ρ := c.injective (by
      have h6 := edgePoint_right hface hqu' (Ioo_subset_Icc_self hρ')
      rw [← h4, hc.radius (π q) (n + r q) _ _ (by rw [hT]; exact hu') h5.subset
        (by rw [h6]; linarith [hρ.2]), h6]
      rfl)
    have h7 : (d.marks q.1)[q.2] ∈ d.sphere.support x.1 :=
      (ne_zero_iff_mem_support x _).1 (by linarith)
    refine ⟨Finset.Subset.antisymm hs (Finset.insert_subset h7 (Finset.singleton_subset_iff.2 ?_)),
      by rw [h6, h5]⟩
    by_contra hux
    refine hxp (eq_of_support_eq_singleton
      (Finset.eq_singleton_iff_unique_mem.2 ⟨h7, fun v hv => ?_⟩) (hpt q))
    rcases Finset.mem_insert.1 (hs hv) with h8 | h8
    · exact h8
    · exact absurd (Finset.mem_singleton.1 h8 ▸ hv) hux
  -- corresponding walls are alike
  have hlike (q : Puncture d.marks) {n u u' : ℕ} (hu : (d.around q.1 q.2)[n]? = some u)
      (hu' : (d.around (π q).1 (π q).2)[((n + r q) % (d.around q.1 q.2).length).toNat]? =
        some u') : d.sphere.label {(d.marks (π q).1)[(π q).2], u'} =
          d.sphere.label {(d.marks q.1)[q.2], u} ∧
      (IsInward d.sphere (d.marks (π q).1)[(π q).2] u' ↔
        IsInward d.sphere (d.marks q.1)[q.2] u) := by
    have hn : n < (d.around q.1 q.2).length := (List.getElem?_eq_some_iff.1 hu).1
    obtain ⟨-, w, hw, h1, h2⟩ := wall_of_getElem? q hu
    obtain ⟨-, w', hw', h1', h2'⟩ := wall_of_getElem? (π q) hu'
    obtain ⟨σ, hσ⟩ := hr q.1 q.2
    have h3 := hσ.getElem?_walls (by rw [← hL]; omega) n
    rw [← hL, Int.emod_eq_of_lt (a := n) (by omega) (by omega), Int.toNat_natCast, hw,
      ← (hπ q).2] at h3
    replace h3 := Option.some.inj (hw'.symm.trans h3)
    rw [h1, h1', h2, h2', h3, (hπ q).1]
    exact ⟨rfl, Iff.rfl⟩
  -- the labels near the punctures
  have hnear (q : Puncture d.marks) : ∀ᶠ x in 𝓝 (pt q),
      ∃ z : ℂ, c x = z ∧ ‖z - place q‖ ≤ ε / 3 := by
    have hU : ((↑) : ℂ → OnePoint ℂ) '' Metric.ball (place q : ℂ) (ε / 3) ∈ 𝓝 (c (pt q)) := by
      rw [hcpt]
      exact (OnePoint.isOpenEmbedding_coe.isOpenMap _ Metric.isOpen_ball).mem_nhds
        ⟨_, Metric.mem_ball_self (by positivity), rfl⟩
    refine (c.continuous.continuousAt.eventually hU).mono ?_
    rintro x ⟨z, hz, hz'⟩
    exact ⟨z, hz'.symm, by simpa [dist_eq_norm] using (Metric.mem_ball.1 hz).le⟩
  have hlabel (q : Puncture d.marks) : ∀ᶠ x in 𝓝 (pt q),
      d.sphere.labelAt (f x) = d.sphere.labelAt x := by
    filter_upwards [hnear q] with x ⟨z, hz, hzε⟩
    by_cases hxp : x = pt q
    · rw [hxp, hfpt, labelAt, labelAt, hpt, hpt, hmark]
    by_cases hl : ∃ l, d.sphere.labelAt x = some ⟨3, l⟩
    · obtain ⟨l, hl⟩ := hl
      obtain ⟨m, φ, h1, h2, -⟩ := hc.region q x z l hz (hzε.trans hε3) hl
      have h0 : z ≠ place q := fun h0 => hxp (c.injective (by rw [hz, h0, hcpt]))
      have hx : x = c.symm (ray q ‖z - place q‖ φ) := by
        rw [ray, ← h1, add_sub_cancel, ← hz, c.symm_apply_apply]
      rw [hx]
      exact hregion q m ⟨norm_pos_iff.2 (sub_ne_zero.2 h0), hzε⟩ h2
    · rw [not_exists] at hl
      rcases hc.near q x z hz (hzε.trans hε3) hl with hs | ⟨u, hu, hs, hxu⟩
      · exact absurd (eq_of_support_eq_singleton hs (hpt q)) hxp
      obtain ⟨n, hn, rfl⟩ := List.mem_iff_getElem.1 hu
      have hu := List.getElem?_eq_getElem hn
      obtain ⟨u', hu', h1⟩ := hwall q hu
      have h2 := OnePoint.coe_injective (hz.symm.trans (hc.radius q n _ x (by
        rwa [Int.emod_eq_of_lt (by omega) (by omega), Int.toNat_natCast]) hs hxu))
      rw [h2, add_sub_cancel_left, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
        Complex.norm_real, Real.norm_of_nonneg (x.2.1 _)] at hzε
      obtain ⟨h3, h4⟩ := h1 x hs hzε hxp
      rw [labelAt, labelAt, h3, h4, (hlike q hu hu').1]
  have hpt' {q : Puncture d.marks} {x} (hx : d.sphere.support x.1 = {(d.marks q.1)[q.2]}) :
      x = pt q := eq_of_support_eq_singleton hx (hpt q)
  refine DefectTQFT.RTDefect.mem_decoratedGroup (π := π) (fun x => hW x)
    (fun q => ⟨(hπ q).1, fun x hx => by rw [hpt' hx, hfpt, hpt]⟩) fun q x hx => ?_
  obtain rfl := hpt' hx
  refine ⟨hlabel q, fun u hu => ?_⟩
  obtain ⟨n, hn, rfl⟩ := List.mem_iff_getElem.1 ((mem_ends_iff (d.isPuncture q.1 q.2) u).2 hu)
  have hu' := List.getElem?_eq_getElem hn
  obtain ⟨u', h1, h2⟩ := hwall q hu'
  refine ⟨u', (isInward_of_getElem? (π q) h1).1, (hlike q hu' h1).2, ?_⟩
  have h3 : (pt q).1 (d.around q.1 q.2)[n] = 0 :=
    eq_zero_of_support_subset _ (hpt q).subset (by simpa using hu.1.symm)
  have h5 : Continuous fun x : d.sphere.Space => x.1 (d.around q.1 q.2)[n] :=
    (continuous_apply _).comp continuous_subtype_val
  filter_upwards [h5.continuousAt.eventually_lt_const (h3.trans_lt (by positivity : 0 < ε / 3))]
    with x hx hs
  refine (h2 x hs.subset hx.le ?_).2
  rintro rfl
  have h4 := congrArg Finset.card (hs.symm.trans (hpt q))
  rw [Finset.card_pair hu.1, Finset.card_singleton] at h4
  omega

end DefectTQFT.RTDefect
