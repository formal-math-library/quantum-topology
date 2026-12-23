/-
Changes of the chart of a drawn sphere.
-/
import Canon.Lemmas.DefectTQFT.RTDefect.MapBraid.Symmetry
import Canon.Lemmas.DefectTQFT.RTDefect.MapBraid.Transfer

/-!
# Changes of charts

Two charts in which the equator of a drawn sphere is the real line differ by a map that keeps the
marked points and both half planes.  Such a map carries a path through an interval between marked
points to a path through this interval.

## Main results

* `DefectTQFT.RTDefect.IsEquatorChart.keepsMarks`: the change of the chart.
* `DefectTQFT.RTDefect.KeepsMarks.map_wordPath`, `DefectTQFT.RTDefect.KeepsMarks.isTurned`: what it
  does to loops around the punctures and to paths to the walls.
-/

open CategoryTheory DefectTQFT.StratifiedComplex ComplementaryLemmas.RTDefect FurtherNotions.RTDefect
open FurtherTheory FurtherTheory.RTDefect
open scoped OnePoint unitInterval

noncomputable section

universe v

namespace DefectTQFT.RTDefect

section Plane

variable {N : ℕ}

/-- The homeomorphism `τ` of the sphere keeps infinity, the marked points and both half planes. -/
structure KeepsMarks (N : ℕ) (τ : OnePoint ℂ ≃ₜ OnePoint ℂ) : Prop where
  infty : τ ∞ = ∞
  natCast (j : Fin N) : τ ((j : ℂ) : OnePoint ℂ) = ((j : ℂ) : OnePoint ℂ)
  halfPlane (x : OnePoint ℂ) (up : Bool) : τ x ∈ halfPlane up ↔ x ∈ halfPlane up

namespace KeepsMarks

variable {τ : OnePoint ℂ ≃ₜ OnePoint ℂ} (hτ : KeepsMarks N τ)

include hτ

/-- On the real line `τ` is an increasing function that keeps the marked points. -/
theorem exists_strictMono (hN : 2 ≤ N) : ∃ ρ : ℝ → ℝ, StrictMono ρ ∧
    (∀ x : ℝ, τ ((x : ℂ) : OnePoint ℂ) = ((ρ x : ℂ) : OnePoint ℂ)) ∧ ∀ j < N, ρ j = j := by
  have hreal (x : ℝ) : ∃ y : ℝ, τ ((x : ℂ) : OnePoint ℂ) = ((y : ℂ) : OnePoint ℂ) := by
    obtain ⟨w, hw⟩ : ∃ w : ℂ, τ ((x : ℂ) : OnePoint ℂ) = (w : OnePoint ℂ) := by
      rcases h : τ ((x : ℂ) : OnePoint ℂ) with _ | w
      · exact (OnePoint.coe_ne_infty _ (τ.injective (h.trans hτ.infty.symm))).elim
      · exact ⟨w, rfl⟩
    have him (up : Bool) : ((x : ℂ) : OnePoint ℂ) ∉ RTDefect.halfPlane up := by
      rintro ⟨z, hz, hz'⟩
      obtain rfl := OnePoint.coe_injective hz
      simp at hz'
    refine ⟨w.re, hw.trans (congrArg _ (Complex.ext rfl ?_))⟩
    rcases lt_trichotomy w.im 0 with h | h | h
    · exact (him false ((hτ.halfPlane _ _).1 ⟨w, hw, by simpa using h⟩)).elim
    · exact h
    · exact (him true ((hτ.halfPlane _ _).1 ⟨w, hw, by simpa using h⟩)).elim
  choose ρ hρ using hreal
  have hnat (j : ℕ) (hj : j < N) : ρ j = j := by
    have := (hρ j).symm.trans (by simpa using hτ.natCast ⟨j, hj⟩)
    exact_mod_cast OnePoint.coe_injective this
  refine ⟨ρ, ?_, hρ, hnat⟩
  have hc : Continuous ρ := by
    refine Complex.isometry_ofReal.isEmbedding.continuous_iff.2
      ((OnePoint.isOpenEmbedding_coe (X := ℂ)).isEmbedding.continuous_iff.2 ?_)
    exact (τ.continuous.comp (OnePoint.continuous_coe.comp Complex.continuous_ofReal)).congr hρ
  have hinj : Function.Injective ρ := fun x y h => by
    have := τ.injective ((hρ x).trans ((h ▸ rfl : _ = _).trans (hρ y).symm))
    exact_mod_cast OnePoint.coe_injective this
  refine (hc.strictMono_of_inj hinj).resolve_right fun h => ?_
  have := h (show (0 : ℝ) < 1 by norm_num)
  rw [show (0 : ℝ) = (0 : ℕ) by simp, show (1 : ℝ) = (1 : ℕ) by simp, hnat 0 (by omega),
    hnat 1 (by omega)] at this
  norm_num at this

/-- Points on the real line stay between the same marked points. -/
theorem exists_mem_gapPlane (hN : 2 ≤ N) {i : ℕ} (hi : i ≤ N) {x : OnePoint ℂ} (hx : x ∈ slit i) :
    ∃ w ∈ gapPlane N i, τ x = (w : ℂ) := by
  obtain ⟨ρ, hmono, hρ, hnat⟩ := hτ.exists_strictMono hN
  obtain ⟨z, rfl, hz⟩ := hx
  by_cases him : z.im = 0
  · obtain ⟨h₁, h₂⟩ := hz him
    have hz' : z = (z.re : ℂ) := Complex.ext rfl (by simp [him])
    refine ⟨ρ z.re, fun _ => ⟨fun h => ?_, fun h => ?_⟩, hz' ▸ hρ _⟩
    · have := hmono h₁
      have e : (i : ℝ) - 1 = (i - 1 : ℕ) := by rw [Nat.cast_sub h]; simp
      rw [e, hnat _ (by omega)] at this
      simpa [e] using this
    · have := hmono h₂
      rw [hnat _ h] at this
      simpa using this
  · obtain ⟨w, hw, hw'⟩ : τ z ∈ RTDefect.halfPlane (decide (0 < z.im)) :=
      (hτ.halfPlane _ _).2 ⟨z, rfl, by
        rcases lt_or_gt_of_ne him with h | h
        · simp [h, h.not_gt]
        · simp [h]⟩
    refine ⟨w, fun h => ?_, hw⟩
    rw [h] at hw'
    simp at hw'

/-- A path from `i` through an interval, moved by `τ`, after a path above the real line. -/
theorem isThrough (hN : 2 ≤ N) {i : ℕ} (hi : i ≤ N) {t : C(Unmarked N, Unmarked N)}
    (ht : ∀ a, (t a : OnePoint ℂ) = τ a) {κ : Path.Homotopic.Quotient (above N) (t (above N))}
    (hκ : IsOff κ) {a : Unmarked N} {γ : Path.Homotopic.Quotient (above N) a} (hγ : IsThrough i γ)
    {z : ℂ} (ha : (t a : OnePoint ℂ) = z) (hz : z.im ≠ 0) : IsThrough i (κ.trans (γ.map t)) := by
  obtain ⟨_, hδ⟩ := exists_isThrough i ha hz
  obtain ⟨q, rfl, hq⟩ := id hδ
  obtain ⟨p₀, rfl, hp₀⟩ := hκ
  obtain ⟨p, rfl, hp⟩ := hγ
  have e : Path.Homotopic.Quotient.mk (p₀.trans (p.map t.continuous)) = .mk q := by
    refine mk_eq_of_gapPlane (i := i) (fun s => ?_) fun s => mem_gapPlane_of_mem_slit (hq s)
    rw [Path.trans_apply]
    split_ifs
    · obtain ⟨w, hw, hw'⟩ := hp₀ ⟨2 * s, _⟩
      exact ⟨w, fun h => (hw' h).elim, hw⟩
    · obtain ⟨w, hw, hw'⟩ := hτ.exists_mem_gapPlane hN hi (hp ⟨2 * s - 1, _⟩)
      exact ⟨w, hw, (ht _).trans hw'⟩
  exact (congrArg (IsThrough i) e).mpr hδ

/-- The loops around the marked points do not change. -/
theorem map_wordPath (hN : 2 ≤ N) {t : C(Unmarked N, Unmarked N)}
    (ht : ∀ a, (t a : OnePoint ℂ) = τ a) {κ : Path.Homotopic.Quotient (above N) (t (above N))}
    (hκ : IsOff κ) (w : FreeGroup (Fin N)) :
    κ.trans ((wordPath N w).map t) = (wordPath N w).trans κ := by
  obtain ⟨z, hz, hz'⟩ : (t (below N) : OnePoint ℂ) ∈ RTDefect.halfPlane false := by
    rw [ht, hτ.halfPlane]
    exact ⟨_, rfl, by simp⟩
  obtain ⟨κ₁, hκ₁⟩ := exists_isOff (a := below N) (b := t (below N)) (z := -Complex.I) rfl hz
    (by simpa using hz')
  have hsymm {a b a' b' : Unmarked N} {γ : Path.Homotopic.Quotient a b}
      {γ' : Path.Homotopic.Quotient a' b'} {α : Path.Homotopic.Quotient a a'}
      {β : Path.Homotopic.Quotient b b'} (h : α.trans γ' = γ.trans β) :
      β.trans γ'.symm = γ.symm.trans α := by
    rw [← Path.Homotopic.Quotient.trans_refl (γ.symm.trans α),
      ← Path.Homotopic.Quotient.trans_symm γ', Path.Homotopic.Quotient.trans_assoc,
      ← Path.Homotopic.Quotient.trans_assoc α, h, Path.Homotopic.Quotient.trans_assoc γ,
      ← Path.Homotopic.Quotient.trans_assoc γ.symm, Path.Homotopic.Quotient.symm_trans,
      Path.Homotopic.Quotient.refl_trans]
  have hmap {a b : Unmarked N} (γ : Path.Homotopic.Quotient a b) :
      γ.symm.map t = (γ.map t).symm := by
    induction γ using Path.Homotopic.Quotient.ind with | mk p => rfl
  have key {i : ℕ} (hi : i ≤ N) : κ.trans ((Path.Homotopic.Quotient.mk (crossing N i)).map t) =
      (Path.Homotopic.Quotient.mk (crossing N i)).trans κ₁ :=
    (hτ.isThrough hN hi ht hκ (isThrough_crossing i) hz (by simpa using hz'.ne)).eq
      ((isThrough_crossing i).trans (hκ₁.isThrough i))
  induction w using FreeGroup.induction_on with
  | C1 =>
    rw [wordPath_one, Path.Homotopic.Quotient.refl_trans]
    exact Path.Homotopic.Quotient.trans_refl κ
  | of j =>
    rw [wordPath_of, map_trans, hmap, ← Path.Homotopic.Quotient.trans_assoc, key j.2.le,
      Path.Homotopic.Quotient.trans_assoc, hsymm (key j.2), Path.Homotopic.Quotient.trans_assoc]
  | inv_of j h => rw [wordPath_inv, hmap, hsymm h]
  | mul v w hv hw =>
    rw [wordPath_mul, map_trans, ← Path.Homotopic.Quotient.trans_assoc, hv,
      Path.Homotopic.Quotient.trans_assoc, hw, Path.Homotopic.Quotient.trans_assoc]

end KeepsMarks

theorem isPreconnected_halfPlane (up : Bool) : IsPreconnected (halfPlane up) := by
  have h : halfPlane up = ((↑) : ℂ → OnePoint ℂ) '' {z | if up then 0 < z.im else z.im < 0} := by
    ext x
    exact exists_congr fun z => ⟨fun h => ⟨h.2, h.1.symm⟩, fun h => ⟨h.2.symm, h.1⟩⟩
  rw [h]
  refine IsPreconnected.image ?_ _ OnePoint.continuous_coe.continuousOn
  cases up
  · exact (convex_halfSpace_im_lt 0).isPreconnected
  · exact (convex_halfSpace_im_gt 0).isPreconnected

theorem mem_halfPlane_not {x : OnePoint ℂ} {up : Bool} : x ∈ halfPlane (!up) ↔
    (∃ z : ℂ, x = z ∧ z.im ≠ 0) ∧ x ∉ halfPlane up := by
  constructor
  · rintro ⟨z, rfl, hz⟩
    refine ⟨⟨z, rfl, ?_⟩, ?_⟩
    · cases up
      · exact hz.ne'
      · exact hz.ne
    · rintro ⟨w, hw, hw'⟩
      obtain rfl := OnePoint.coe_injective hw
      cases up
      · exact lt_asymm hz hw'
      · exact lt_asymm hz hw'
  · rintro ⟨⟨z, rfl, hz⟩, h⟩
    refine ⟨z, rfl, ?_⟩
    cases up
    · exact hz.lt_or_gt.resolve_left fun hz => h ⟨z, rfl, hz⟩
    · exact hz.lt_or_gt.resolve_right fun hz => h ⟨z, rfl, hz⟩

end Plane

variable {k : Type v} [Field k] {ι : Type (v + 1)} {C : ι → Type (v + 1)}
  [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)]
  [∀ i, MonoidalCategory (C i)] [∀ i, BraidedCategory (C i)] {θ : ∀ i, 𝟭 (C i) ≅ 𝟭 (C i)}
  {P : ∀ i j, FoldedProduct k (θ i) (θ j)}
  {E : ∀ {n : ℕ} (f : Fin n → ι), RegionProduct k fun a => θ (f a)} {d : SphereDrawing P E}
  {left right : ℕ} {back : ∀ b, Fin (d.marks b).length → ℕ} {h : IsEquator d left right back}
  {c c' : d.sphere.Space ≃ₜ OnePoint ℂ}

/-- The upper half plane is the same half of the sphere in all charts. -/
theorem IsEquatorChart.mem_halfPlane_iff (hc : IsEquatorChart h c) (hc' : IsEquatorChart h c')
    (hN : 0 < size d.marks) (x : d.sphere.Space) (up : Bool) :
    c x ∈ halfPlane up ↔ c' x ∈ halfPlane up := by
  obtain ⟨u, w, t, δ, huw, ht⟩ : ∃ u w t δ, IsEquatorEdge left right d u w ∧
      IsTri d.sphere δ u w t := by
    obtain ⟨b, hb⟩ : ∃ b, 0 < (d.marks b).length := by
      rcases Nat.eq_zero_or_pos (d.marks true).length with h | h
      · exact ⟨false, by rwa [size, h, add_zero] at hN⟩
      · exact ⟨true, h⟩
    obtain ⟨t, ht⟩ := exists_isTri_left h.toEquatorialSphere hb true
    have hr := infix_row h.toEquatorialSphere b ⟨0, hb⟩
    cases b
    · exact ⟨_, _, _, _,
        isEquatorEdge_iff.2 (.inr ((List.IsPrefix.isInfix ⟨[_], rfl⟩).trans hr)), ht⟩
    · exact ⟨_, _, _, _, isEquatorEdge_iff.2 (.inl ((List.IsPrefix.isInfix ⟨[_], rfl⟩).trans hr)),
        ht.swap.rotate⟩
  obtain ⟨x₀, hx₀⟩ := exists_support_eq (P := d.sphere) ht.2.1
  have h₀ := hc.mem_halfPlane_of_isTri huw ht hx₀
  have h₀' := hc'.mem_halfPlane_of_isTri huw ht hx₀
  generalize decide (δ = 1) = up₀ at h₀ h₀'
  have key {c c' : d.sphere.Space ≃ₜ OnePoint ℂ} (hc : IsEquatorChart h c)
      (hc' : IsEquatorChart h c') (h₀ : c x₀ ∈ halfPlane up₀) (h₀' : c' x₀ ∈ halfPlane up₀)
      (hx : c x ∈ halfPlane up₀) : c' x ∈ halfPlane up₀ := by
    have := isPreconnected_iff_preconnectedSpace.1 (isPreconnected_halfPlane up₀)
    have h₁ := RTDefect.mem_halfPlane_iff (X := halfPlane up₀) (f := fun y => c' (c.symm y))
      (by fun_prop) (fun y => (hc'.1 _).2 ((hc.1 _).1 (by
        obtain ⟨_, z, rfl, hz⟩ := y
        refine ⟨z, c.apply_symm_apply _, ?_⟩
        cases up₀
        exacts [hz.ne, hz.ne']))) ⟨c x₀, h₀⟩ ⟨c x, hx⟩ up₀
    simp only [Homeomorph.symm_apply_apply] at h₁
    exact h₁.1 h₀'
  have h₁ : c x ∈ halfPlane up₀ ↔ c' x ∈ halfPlane up₀ := ⟨key hc hc' h₀ h₀', key hc' hc h₀' h₀⟩
  rcases Bool.eq_or_eq_not up up₀ with rfl | rfl
  · exact h₁
  · rw [mem_halfPlane_not, mem_halfPlane_not, h₁]
    exact and_congr_left' ((hc.1 x).trans (hc'.1 x).symm)

/-- Two charts differ by a map that keeps the marked points. -/
theorem IsEquatorChart.keepsMarks (hc : IsEquatorChart h c) (hc' : IsEquatorChart h c')
    (hN : 0 < size d.marks) : KeepsMarks (size d.marks) (c.symm.trans c') where
  infty := by
    obtain ⟨_, hr⟩ := h.2.1 right (by simp)
    obtain ⟨x, hx⟩ := exists_support_eq (P := d.sphere) (s := {right}) (mem_faces.2 (by simp [hr]))
    exact (congrArg c' (c.symm_apply_eq.2 (hc.2.1 x hx).symm)).trans (hc'.2.1 x hx)
  natCast j := by
    obtain ⟨q, rfl⟩ := place_surjective _ j
    obtain ⟨x, hx⟩ := exists_support_eq_mark d q
    exact (congrArg c' (c.symm_apply_eq.2 (hc.2.2.1 x q hx).symm)).trans (hc'.2.2.1 x q hx)
  halfPlane x up := by
    rw [Homeomorph.trans_apply, ← hc.mem_halfPlane_iff hc' hN, c.apply_symm_apply]

/-- A path that turns at a puncture, moved by a map that keeps the marked points, after a path above
the real line. -/
theorem KeepsMarks.isTurned {τ : OnePoint ℂ ≃ₜ OnePoint ℂ} (hτ : KeepsMarks (size d.marks) τ)
    (hN : 2 ≤ size d.marks) {t : C(Unmarked (size d.marks), Unmarked (size d.marks))}
    (ht : ∀ a, (t a : OnePoint ℂ) = τ a) {κ : Path.Homotopic.Quotient (above _) (t (above _))}
    (hκ : IsOff κ) {q : Puncture d.marks} {m : ℤ} {a : Unmarked (size d.marks)}
    {γ : Path.Homotopic.Quotient (above _) a} (hγ : IsTurned q m γ) {z : ℂ}
    (ha : (t a : OnePoint ℂ) = z) (hz : z.im ≠ 0) : IsTurned q m (κ.trans (γ.map t)) := by
  obtain ⟨δ, hδ, rfl⟩ := hγ
  refine ⟨κ.trans (δ.map t), hτ.isThrough hN ?_ ht hκ hδ ha hz, ?_⟩
  · have := (place q).isLt
    split_ifs <;> omega
  · rw [map_trans, ← Path.Homotopic.Quotient.trans_assoc, hτ.map_wordPath hN ht hκ,
      Path.Homotopic.Quotient.trans_assoc]

end DefectTQFT.RTDefect

end
