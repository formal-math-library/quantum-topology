/-
The straight traces of placed patterns and their translates.
-/
import Canon.Bridge.Proofs.EquivariantSphere.Places
import Canon.Bridge.Proofs.SmithConjecture.Engine.Touching
import Canon.Lemmas.Manifold3.EquivariantSphere.Translate

/-!
# Straight traces

An inner point of a chord has the three vertices of its triangle as support and a place those of
its edge. So two straight traces meet only at common places and crossings. The straight trace of a
carried pattern is the translated straight trace.

## Main results

* `EquivariantSphere.disjoint_chordSet`: traces without common places and crossings are disjoint.
* `EquivariantSphere.chordSet_carry`: the trace of a carried pattern.
-/

open Set

noncomputable section

namespace EquivariantSphere

open Canon Canon.TetraComplex SmithConjecture.Engine

variable {V : Type*} [LinearOrder V] {K L : TetraComplex V} {P Q : K.Pattern}
  {t s : Finset V × ℤ → ℝ} {F : Finset V} {x z : Finset V × ℤ}

/-- Equal places of two placed patterns are common places. -/
theorem place_eq_iff (ht : IsPlacing P t) (hs : IsPlacing Q s) (hx : x ∈ P.pts) (hz : z ∈ Q.pts) :
    place t x = place s z ↔ x.1 = z.1 ∧ t x = s z := by
  refine ⟨fun h => ?_, fun h => by rw [place, place, h.1, h.2]⟩
  have he : x.1 = z.1 := Finset.eq_of_subset_of_card_le
    (subset_of_place_mem_cell ht hx (h ▸ place_mem_cell hs hz))
    (by rw [P.card_fst hx, Q.card_fst hz])
  refine ⟨he, ?_⟩
  obtain ⟨a, b, hab, hab'⟩ := exists_lt_of_card_two (P.card_fst hx)
  have := congrFun h b
  rwa [place, place, ← he, hab', location_upper hab, location_upper hab] at this

/-- A point of a chord is an end or an inner point, whose support is the triangle. -/
theorem mem_chord_cases (ht : IsPlacing P t) (hR : HasNoReturn P) (hx : P.IsIncidence F x)
    {w : V → ℝ} (hw : w ∈ segment ℝ (place t x) (place t (P.partner F x))) :
    (w = place t x ∨ w = place t (P.partner F x)) ∨
      ((∀ v, w v ≠ 0 ↔ v ∈ F) ∧ ∃ a : ℝ, 0 < a ∧ a < 1 ∧
        ∀ v, w v = (1 - a) * place t x v + a * place t (P.partner F x) v) := by
  rw [segment_eq_image] at hw
  obtain ⟨a, ⟨ha₀, ha₁⟩, rfl⟩ := hw
  rcases ha₀.lt_or_eq with h₀ | rfl
  swap
  · exact Or.inl (Or.inl (by simp))
  rcases ha₁.lt_or_eq with h₁ | rfl
  swap
  · exact Or.inl (Or.inr (by simp))
  refine Or.inr ⟨fun v => ?_, a, h₀, h₁, fun v => rfl⟩
  have hy := hx.partner
  have p₀ := (place_mem_cell ht hx.2.1).2.1 v
  have p₁ := (place_mem_cell ht hy.2.1).2.1 v
  constructor
  · intro h
    by_contra hv
    refine h ?_
    simp [(place_eq_zero_iff ht hx.2.1).2 fun h => hv (hx.2.2 h),
      (place_eq_zero_iff ht hy.2.1).2 fun h => hv (hy.2.2 h)]
  · intro hv h
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h
    obtain ⟨e₀, e₁⟩ := (add_eq_zero_iff_of_nonneg (mul_nonneg (sub_nonneg.2 ha₁) p₀)
      (mul_nonneg ha₀ p₁)).1 h
    have n₀ := (place_eq_zero_iff ht hx.2.1).1
      ((mul_eq_zero.1 e₀).resolve_left (sub_pos.2 h₁).ne')
    have n₁ := (place_eq_zero_iff ht hy.2.1).1 ((mul_eq_zero.1 e₁).resolve_left h₀.ne')
    have sub : ∀ {e : Finset V}, e ⊆ F → e.card = 2 → v ∉ e → e = F.erase v := fun he he2 hve =>
      Finset.eq_of_subset_of_card_le
        (fun w hw => Finset.mem_erase.2 ⟨fun e => hve (e ▸ hw), he hw⟩)
        (by rw [Finset.card_erase_of_mem hv, card_of_mem_triangles hx.1, he2])
    exact hR.partner_fst_ne hx ((sub hy.2.2 (P.card_fst hy.2.1) n₁).trans
      (sub hx.2.2 (P.card_fst hx.2.1) n₀).symm)

/-- **Traces without common places and crossings are disjoint.** -/
theorem disjoint_chordSet (ht : IsPlacing P t) (hs : IsPlacing Q s) (hR : HasNoReturn P)
    (hR' : HasNoReturn Q) (hno : NoCommonPlace P t Q s)
    (hX : ∀ F x z q, ¬ Crosses P t Q s F x z q) :
    Disjoint (chordSet P t) (chordSet Q s) := by
  rw [Set.disjoint_left]
  intro w hw hw'
  simp only [chordSet, mem_iUnion] at hw hw'
  obtain ⟨⟨F, x⟩, hi, hw⟩ := hw
  obtain ⟨⟨G, z⟩, hj, hw'⟩ := hw'
  have hx := Pattern.mem_incidences.1 hi
  have hz := Pattern.mem_incidences.1 hj
  have ends : ∀ {R : K.Pattern} {r : Finset V × ℤ → ℝ}, IsPlacing R r → ∀ {y}, y ∈ R.pts →
      w = place r y → ∀ {H : Finset V}, H.card = 3 → (∀ v, w v ≠ 0 ↔ v ∈ H) → False := by
    rintro R r hr y hy rfl H hH hsupp
    have : H = y.1 := Finset.ext fun v => by
      rw [← hsupp v, ne_eq, place_eq_zero_iff hr hy, not_not]
    rw [this, R.card_fst hy] at hH
    omega
  rcases mem_chord_cases ht hR hx hw with e | ⟨hF, a, a₀, a₁, ea⟩ <;>
    rcases mem_chord_cases hs hR' hz hw' with e' | ⟨hG, b, b₀, b₁, eb⟩
  · obtain ⟨p, hp, ep⟩ : ∃ p ∈ P.pts, w = place t p :=
      e.elim (fun h => ⟨x, hx.2.1, h⟩) fun h => ⟨_, hx.partner.2.1, h⟩
    obtain ⟨q, hq, eq'⟩ : ∃ q ∈ Q.pts, w = place s q :=
      e'.elim (fun h => ⟨z, hz.2.1, h⟩) fun h => ⟨_, hz.partner.2.1, h⟩
    obtain ⟨he, hts⟩ := (place_eq_iff ht hs hp hq).1 (ep.symm.trans eq')
    exact hno p hp q hq he hts
  · rcases e with e | e
    exacts [ends ht hx.2.1 e (card_of_mem_triangles hz.1) hG,
      ends ht hx.partner.2.1 e (card_of_mem_triangles hz.1) hG]
  · rcases e' with e | e
    exacts [ends hs hz.2.1 e (card_of_mem_triangles hx.1) hF,
      ends hs hz.partner.2.1 e (card_of_mem_triangles hx.1) hF]
  · obtain rfl : F = G := Finset.ext fun v => (hF v).symm.trans (hG v)
    exact hX F x z w ⟨hx, hz, ⟨a, a₀, a₁, fun v _ => ea v⟩, b, b₀, b₁, fun v _ => eb v⟩

/-- Equal placed patterns have one trace. -/
theorem chordSet_eq_of_isSamePlaced (h : IsSamePlaced P t Q s) :
    chordSet P t = chordSet Q s := by
  obtain ⟨φ, hφ, hplace, hcomm⟩ := h
  have e : ∀ x ∈ P.pts, place s (φ x) = place t x := fun x hx => by
    rw [place, place, (hplace x hx).1, (hplace x hx).2]
  apply Subset.antisymm <;> intro w hw <;> simp only [chordSet, mem_iUnion] at hw ⊢ <;>
    obtain ⟨⟨F, x⟩, hi, hw⟩ := hw <;> have hi' := Pattern.mem_incidences.1 hi
  · refine ⟨(F, φ x), Pattern.mem_incidences.2
      ⟨hi'.1, hφ.mapsTo hi'.2.1, (hplace x hi'.2.1).1 ▸ hi'.2.2⟩, ?_⟩
    rwa [← hcomm F x hi', e x hi'.2.1, e _ hi'.partner.2.1]
  · obtain ⟨y, hy, rfl⟩ := hφ.surjOn hi'.2.1
    have hiy : P.IsIncidence F y := ⟨hi'.1, hy, (hplace y hy).1 ▸ hi'.2.2⟩
    refine ⟨(F, y), Pattern.mem_incidences.2 hiy, ?_⟩
    rwa [← hcomm F y hiy, e y hy, e _ hiy.partner.2.1] at hw

variable {L : TetraComplex V} {f : V ≃ V}

/-- A carried pattern has no returns if the pattern has none. -/
theorem hasNoReturn_carry (hR : HasNoReturn P) (h : Fits P L f) : HasNoReturn (carry h) := by
  intro G y hy
  obtain ⟨F, x, hi, rfl, rfl⟩ := h.exists_incidence hy.2.1 hy.1 hy.2.2
  rw [h.partner_carry, movePoint_fst, movePoint_fst]
  exact fun e => hR.partner_fst_ne hi (f.finsetCongr.injective e)

/-- The place of a carried point is translated. -/
theorem place_movePoint (hx : P.IsIncidence F x) (h : Fits P L f) (u : Finset V × ℤ → ℝ) :
    place (u ∘ (movePoint f).symm) (movePoint f x) = translate f (place u x) := by
  funext v
  obtain ⟨v, rfl⟩ := f.surjective v
  rw [translate_apply_apply, place, Function.comp_apply, Equiv.symm_apply_apply,
    h.location_carry hx]
  rfl

/-- **The trace of a carried pattern** is translated. -/
theorem chordSet_carry (h : Fits P L f) (u : Finset V × ℤ → ℝ) :
    chordSet (carry h) (u ∘ (movePoint f).symm) = translate f '' chordSet P u := by
  have seg : ∀ F x, P.IsIncidence F x →
      translate f '' segment ℝ (place u x) (place u (P.partner F x)) =
        segment ℝ (place (u ∘ (movePoint f).symm) (movePoint f x))
          (place (u ∘ (movePoint f).symm)
            ((carry h).partner (f.finsetCongr F) (movePoint f x))) := fun F x hx => by
    rw [h.partner_carry, place_movePoint hx h, place_movePoint hx.partner h, segment_eq_image,
      segment_eq_image, image_image]
    refine image_congr fun a _ => funext fun v => ?_
    obtain ⟨v, rfl⟩ := f.surjective v
    simp [translate_apply_apply]
  rw [chordSet, chordSet, image_iUnion₂]
  apply Subset.antisymm <;> refine iUnion₂_subset fun i hi => ?_ <;> obtain ⟨G, y⟩ := i <;>
    have hi' := Pattern.mem_incidences.1 hi
  · obtain ⟨F, x, hx, rfl, rfl⟩ := h.exists_incidence hi'.2.1 hi'.1 hi'.2.2
    intro w hw
    refine mem_iUnion₂.2 ⟨(F, x), Pattern.mem_incidences.2 hx, ?_⟩
    rwa [seg F x hx]
  · intro w hw
    rw [seg G y hi'] at hw
    exact mem_iUnion₂.2 ⟨(f.finsetCongr G, movePoint f y),
      Pattern.mem_incidences.2 (h.isIncidence_carry_iff.2 hi'), hw⟩

end EquivariantSphere

end
