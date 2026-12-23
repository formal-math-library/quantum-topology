/-
Dots next to the ends of a plane picture.
-/
import Canon.FoamCategories.Kirby.ColouredHomology.Proofs.Relations.BirthDeath
import Canon.FoamCategories.Kirby.ColouredHomology.Proofs.Relations.Dots

/-!
# Dots next to ends

A picture whose curves run straight on beyond their upper ends has a straight picture stacked on
top of it.  So a dot on the sheet of a curve that ends above at a parallel is the map of the
picture followed by the dot of that parallel; below, the dot of the parallel comes first.

## Main results

* `FoamCat.KirbyColour.IsPlanar.exists_isStacked_above`: the stack.
* `FoamCat.KirbyColour.IsPlanar.dotMap_eq_of_outer`: dots next to the upper ends.
* `FoamCat.KirbyColour.IsPlanar.dotMap_eq_of_inner`: dots next to the lower ends.
-/

open scoped Manifold ContDiff Topology DirectSum
open Set Function
open Lasagna (copyRadius)

noncomputable section

namespace FoamCat.KirbyColour

attribute [local instance] Lasagna.optionOrder

variable {n : ℕ} {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {m m' : Fin n → ℕ}
  {κ : Type} {comp : κ → Fin n} {d : ℝ} {P : κ → ℝ → ℝ × ℝ}

/-- **A straight picture above** a picture whose curves go on straight beyond the upper ends. -/
theorem IsPlanar.exists_isStacked_above (hP : IsPlanar d m m' comp P) (hd : 0 < d)
    {f : Parallel m' → κ} (hf : ∀ a, comp (f a) = a.1)
    (hext : ∀ (a : Parallel m') u, 1 ≤ orient a.2 u → P (f a) u = straightCurve d a u) :
    ∃ c φ ψ, IsStacked d 1 comp comp Sigma.fst c P (straightCurve 1) id φ f ψ := by
  have hτ : (0 : ℝ) < 1 / d := one_div_pos.2 hd
  set lo : κ → ℝ := fun α => if (P α 0).1 = d then -(1 / d) else 0 with hlodef
  set hi : κ → ℝ := fun α => if (P α 1).1 = d then 1 + 1 / d else 1 with hhidef
  have hlo : ∀ α, lo α ≤ 0 := fun α => by
    simp only [hlodef]; split <;> linarith
  have hhi : ∀ α, 1 ≤ hi α := fun α => by
    simp only [hhidef]; split <;> linarith
  have hlen : ∀ α, 0 < hi α - lo α := fun α => by linarith [hlo α, hhi α]
  set φ : κ → ℝ → ℝ := fun α v => (v - lo α) / (hi α - lo α) with hφdef
  set ψ : Parallel m' → ℝ → ℝ := fun a v => φ (f a) (orient a.2 (1 + orient a.2 v / d)) with hψdef
  set c : κ → ℝ → ℝ × ℝ := fun α u => P α (lo α + (hi α - lo α) * u) with hcdef
  have hcφ : ∀ α v, c α (φ α v) = P α v := fun α v => by
    simp only [hcdef, hφdef]
    rw [mul_div_cancel₀ _ (hlen α).ne', add_sub_cancel]
  have dφ : ∀ α v, HasDerivAt (φ α) (1 / (hi α - lo α)) v := fun α v =>
    ((hasDerivAt_id' v).sub_const (lo α)).div_const _
  have dψ : ∀ a v, HasDerivAt (ψ a) (1 / (hi (f a) - lo (f a)) * (1 / d)) v := fun a v => by
    have h := (dφ (f a) _).comp v ((hasDerivAt_orient a.2 _).comp v
      (((hasDerivAt_orient a.2 v).div_const d).const_add 1))
    refine (show HasDerivAt (ψ a) _ v from h).congr_deriv ?_
    field_simp
    rw [sq, parallelSign_mul_self]
  have hend : ∀ a : Parallel m', P (f a) (orient a.2 1) = (d, copyRadius a.2) := fun a => by
    rw [hext a _ (by rw [orient_orient]), straightCurve, orient_orient, mul_one]
  -- an upper end is that of its parallel
  have htop : ∀ α, ∀ u : ℝ, u = 0 ∨ u = 1 → (P α u).1 = d →
      ∃ a : Parallel m', f a = α ∧ orient a.2 1 = u := by
    intro α u hu e
    rcases hP.exists_end α u hu with ⟨a, ha, ea, -⟩ | ⟨a, ha, ea, -⟩
    · rw [ea] at e; exact absurd e hd.ne
    · have hu' : u ∈ Icc (0 : ℝ) 1 := by rcases hu with rfl | rfl <;> simp
      obtain ⟨h1, h2⟩ := hP.injective (f a) α _ (orient_mem a.2 (by simp)) u hu'
        ((hf a).trans ha.symm) ((hend a).trans ea.symm)
      exact ⟨a, h1, h2⟩
  have hmem : ∀ α, ∀ w ∈ Icc (lo α) (hi α), φ α w ∈ Icc (0 : ℝ) 1 := fun α w hw =>
    ⟨div_nonneg (by linarith [hw.1]) (hlen α).le, (div_le_one (hlen α)).2 (by linarith [hw.2])⟩
  have hinner : ∀ α, ∀ u : ℝ, u = 0 ∨ u = 1 → (P α u).1 = d → φ α u ∈ Ioo (0 : ℝ) 1 := by
    intro α u hu e
    have h : lo α < u ∧ u < hi α := by
      rcases hu with rfl | rfl
      · exact ⟨by simp [hlodef, e, hd], by linarith [hhi α]⟩
      · exact ⟨by linarith [hlo α], by simp [hhidef, e, hd]⟩
    exact ⟨div_pos (sub_pos.2 h.1) (hlen α), (div_lt_one (hlen α)).2 (by linarith [h.2])⟩
  refine ⟨c, φ, ψ, ⟨fun α => (hP.contDiff α).comp
    (contDiff_const.add (contDiff_const.mul contDiff_id)), fun _ => rfl, hf,
    fun α v => (dφ α v).differentiableAt, fun a v => (dψ a v).differentiableAt,
    fun α v => (dφ α v).deriv ▸ one_div_pos.2 (hlen α),
    fun a v => (dψ a v).deriv ▸ mul_pos (one_div_pos.2 (hlen _)) hτ,
    fun α v hv => hmem α v ⟨(hlo α).trans hv.1, hv.2.trans (hhi α)⟩,
    fun a v hv => hmem _ _ ?_, fun α v _ => hcφ α v, fun a v hv => ?_, fun α u hu => ?_,
    fun α v hv e => ?_, fun a v hv e => ?_, fun α v hv e => hinner α v hv e,
    fun a v hv e => ?_, fun α a v w hv hw hc e e' e'' => ?_⟩⟩
  · obtain ⟨h0, h1⟩ := orient_mem a.2 hv
    have h2 : orient a.2 v / d ≤ 1 / d := by gcongr
    have h3 : 0 ≤ orient a.2 v / d := div_nonneg h0 hd.le
    have he := hend a
    rcases parallelSign_eq_one_or a.2 with hs | hs
    · rw [show orient a.2 1 = 1 by norm_num [orient, hs]] at he
      rw [show orient a.2 (1 + orient a.2 v / d) = 1 + orient a.2 v / d by
        generalize 1 + orient a.2 v / d = x
        rw [orient, hs]; ring]
      refine ⟨by linarith [hlo (f a)], ?_⟩
      simp only [hhidef, he, if_true]
      linarith
    · rw [show orient a.2 1 = 0 by norm_num [orient, hs]] at he
      rw [show orient a.2 (1 + orient a.2 v / d) = -(orient a.2 v / d) by
        generalize orient a.2 v / d = x
        rw [orient, hs]; ring]
      refine ⟨?_, by linarith [hhi (f a)]⟩
      simp only [hlodef, he, if_true]
      linarith
  · rw [hψdef, hcφ, hext a _ (by
      rw [orient_orient]; linarith [div_nonneg (orient_mem a.2 hv).1 hd.le])]
    simp only [straightCurve, orient_orient, one_mul]
    rw [mul_add, mul_one, mul_div_cancel₀ _ hd.ne']
  · set w := lo α + (hi α - lo α) * u with hwdef
    have hφw : φ α w = u := by
      simp only [hφdef, hwdef]
      rw [add_sub_cancel_left, mul_div_cancel_left₀ _ (hlen α).ne']
    have hw : w ∈ Icc (lo α) (hi α) := by
      constructor <;> nlinarith [hlen α, hu.1, hu.2]
    rcases lt_or_ge w 0 with h0 | h0
    · have e : (P α 0).1 = d := by
        by_contra e
        simp only [hlodef, e, if_false] at hw
        linarith [hw.1]
      obtain ⟨a, rfl, ha⟩ := htop α 0 (.inl rfl) e
      simp only [hlodef, e, if_true] at hw
      have hs : parallelSign a.2 = -1 := by
        rcases parallelSign_eq_one_or a.2 with hs | hs
        · norm_num [orient, hs] at ha
        · exact hs
      refine .inr ⟨a, orient a.2 (-w * d), orient_mem _ ⟨by nlinarith, ?_⟩, rfl, ?_⟩
      · have := mul_le_mul_of_nonneg_right (neg_le.1 hw.1) hd.le
        rwa [div_mul_cancel₀ _ hd.ne'] at this
      · rw [hψdef]
        simp only [orient_orient, mul_div_cancel_right₀ _ hd.ne']
        rw [show orient a.2 (1 + -w) = w by rw [orient, hs]; ring, hφw]
    rcases lt_or_ge 1 w with h1 | h1
    · have e : (P α 1).1 = d := by
        by_contra e
        simp only [hhidef, e, if_false] at hw
        linarith [hw.2]
      obtain ⟨a, rfl, ha⟩ := htop α 1 (.inr rfl) e
      simp only [hhidef, e, if_true] at hw
      have hs : parallelSign a.2 = 1 := by
        rcases parallelSign_eq_one_or a.2 with hs | hs
        · exact hs
        · norm_num [orient, hs] at ha
      refine .inr ⟨a, orient a.2 ((w - 1) * d), orient_mem _ ⟨by nlinarith, ?_⟩, rfl, ?_⟩
      · have := mul_le_mul_of_nonneg_right (sub_le_iff_le_add'.2 hw.2) hd.le
        rwa [div_mul_cancel₀ _ hd.ne'] at this
      · rw [hψdef]
        simp only [orient_orient, mul_div_cancel_right₀ _ hd.ne', add_sub_cancel]
        rw [show orient a.2 w = w by rw [orient, hs]; ring, hφw]
    exact .inl ⟨α, w, ⟨h0, h1⟩, rfl, hφw⟩
  · have h0 : ∀ u : ℝ, (P α u).1 = 0 → (P α u).1 ≠ d := fun u h => h ▸ hd.ne
    rcases hv with rfl | rfl
    · simp only [hφdef, hlodef, if_neg (h0 0 e), sub_zero, zero_div]
    · simp only [hφdef, hhidef, if_neg (h0 1 e)]
      exact div_self (by simpa [hhidef, if_neg (h0 1 e)] using (hlen α).ne')
  · have hv1 : orient a.2 v = 1 := by simpa [straightCurve] using e
    have hva : v = orient a.2 1 := eq_orient_of_orient_eq hv1
    have he := hend a
    simp only [hψdef, hφdef, hv1]
    rcases parallelSign_eq_one_or a.2 with hs | hs
    · rw [show orient a.2 1 = 1 by norm_num [orient, hs]] at he hva
      rw [hva, show orient a.2 (1 + 1 / d) = 1 + 1 / d by rw [orient, hs]; ring,
        show hi (f a) = 1 + 1 / d by simp [hhidef, he]]
      exact div_self (by linarith [hlo (f a)])
    · rw [show orient a.2 1 = 0 by norm_num [orient, hs]] at he hva
      rw [hva, show orient a.2 (1 + 1 / d) = -(1 / d) by rw [orient, hs]; ring,
        show lo (f a) = -(1 / d) by simp [hlodef, he], sub_self, zero_div]
  · have hv0 : orient a.2 v = 0 := by simpa [straightCurve] using e
    simp only [hψdef, hv0, zero_div, add_zero]
    exact hinner _ _ (orient_end _ (.inr rfl)) (by rw [hend a])
  · have hw0 : orient a.2 w = 0 := by simpa [straightCurve] using e'
    obtain ⟨h1, h2⟩ := hP.injective α (f a) v (by rcases hv with rfl | rfl <;> simp)
      (orient a.2 1) (orient_mem _ (by simp)) (hc.trans (hf a).symm)
      ((Prod.ext e (by simpa [straightCurve] using e'') : P α v = (d, copyRadius a.2)).trans
        (hend a).symm)
    exact ⟨h1, by simp only [hψdef, hw0, zero_div, add_zero, ← h2, h1]⟩

variable [Finite κ] (T : Knot.Tube L) {R : Type} [CommRing R] {N : ℕ}
  (A : Lasagna.Theory.{0} R N) {p : ℤ × ℤ}

/-- **A dot next to an upper end** is the dot of that parallel after the picture. -/
theorem IsPlanar.dotMap_eq_of_outer (hP : IsPlanar d m m' comp P) (hd : 0 < d)
    {f : Parallel m' → κ} (hf : ∀ a, comp (f a) = a.1)
    (hext : ∀ (a : Parallel m') u, 1 ≤ orient a.2 u → P (f a) u = straightCurve d a u)
    {a : Parallel m'} {F : Lasagna.Diagram (fun b : Option Unit => b.elim Lasagna.roundUnknot
      fun _ => framedCable T m) (framedCable T m')}
    (hF : IsSheetDotting T d comp P (f a) F) (hp : Even p.1)
    (x : A.space Lasagna.roundUnknot p) :
    A.dotMap F x = parallelDot T A a x ∘ₗ hP.map A T hd := by
  obtain ⟨c, φ, ψ, s⟩ := hP.exists_isStacked_above hd hf hext
  have hQ := isPlanar_straight (m := m') (one_pos (α := ℝ))
  obtain ⟨G, hG, e⟩ := s.exists_dot_lower A hP hQ hd one_pos hF
  obtain ⟨F', hF', e'⟩ := exists_sheetDotting A T a
  obtain ⟨G', hG', g⟩ := s.exists_dot_upper A hP hQ hd one_pos hF'
  rw [e', g hp, ← LinearMap.id_comp (A.dotMap F x), ← map_straight A T one_pos, e]
  exact (s.isPlanar hP hQ hd one_pos).dotMap_eq_of_sheet A hG hG' x

/-- **A dot next to a lower end** is the picture after the dot of that parallel. -/
theorem IsPlanar.dotMap_eq_of_inner (hP : IsPlanar d m m' comp P) (hd : 0 < d)
    {f : Parallel m → κ} (hf : ∀ a, comp (f a) = a.1)
    (hext : ∀ (a : Parallel m) u, orient a.2 u ≤ 0 → P (f a) u = straightCurve d a u)
    {a : Parallel m} {F : Lasagna.Diagram (fun b : Option Unit => b.elim Lasagna.roundUnknot
      fun _ => framedCable T m) (framedCable T m')}
    (hF : IsSheetDotting T d comp P (f a) F) (hp : Even p.1)
    (x : A.space Lasagna.roundUnknot p) :
    A.dotMap F x = hP.map A T hd ∘ₗ parallelDot T A a x := by
  obtain ⟨c, φ, ψ, s₀⟩ := hP.flip.exists_isStacked_above hd hf fun b u hu => by
    rw [flipCurve, hext b (1 - u) (by rw [orient_one_sub]; linarith)]
    simp only [straightCurve, orient_one_sub]
    exact Prod.ext (by simp only; ring) rfl
  have s := s₀.flip
  simp only [flipCurve_straightCurve, flipCurve_flipCurve] at s
  have hS := isPlanar_straight (m := m) (one_pos (α := ℝ))
  obtain ⟨G, hG, e⟩ := s.exists_dot_upper A hS hP one_pos hd hF
  obtain ⟨F', hF', e'⟩ := exists_sheetDotting A T a
  obtain ⟨G', hG', g⟩ := s.exists_dot_lower A hS hP one_pos hd hF'
  rw [e', g, ← LinearMap.comp_id (A.dotMap F x), ← map_straight A T one_pos, e hp]
  exact (s.isPlanar hS hP one_pos hd).dotMap_eq_of_sheet A hG hG' x

end FoamCat.KirbyColour

end
