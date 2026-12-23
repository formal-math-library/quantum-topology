import Canon.Lyubashenko.Proofs.Bichrome.CutWord

/-!
# The coupons of equivalent words

Equivalent words have coupons with the same labels.

## Main results

* `Canon.SlicedTangle.exists_hasCoupon_iff_of_equivalent`
-/

namespace Canon.SlicedTangle

universe w v

variable {κ : Type w} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}

/-- The coupon of a generator, if it is one, has the property `p`. -/
def Generator.HasCoupon (p : ∀ s t : List (TangleEnd κ), Coupon s t → Prop) :
    Generator κ Coupon → Prop
  | @Generator.coupon _ _ s t box => p s t box
  | _ => False

variable (p : ∀ s t : List (TangleEnd κ), Coupon s t → Prop)

theorem not_hasCoupon_of_mem_passRight (x : TangleEnd κ) (o : Bool) :
    ∀ {s : List (TangleEnd κ)}, ∀ y ∈ passRight x o s, ¬ Generator.HasCoupon p y.gen
  | [], _, h => by simp [passRight] at h
  | a :: s, y, h => by
    rcases List.mem_cons.1 h with rfl | h
    · exact _root_.id
    · obtain ⟨z, hz, rfl⟩ := List.mem_map.1 h
      exact not_hasCoupon_of_mem_passRight x o z hz

theorem not_hasCoupon_of_mem_cupsWord :
    ∀ {s : List (TangleEnd κ)}, ∀ y ∈ cupsWord s, ¬ Generator.HasCoupon p y.gen
  | [], _, h => by simp [cupsWord] at h
  | a :: s, y, h => by
    rcases List.mem_cons.1 h with rfl | h
    · exact _root_.id
    · obtain ⟨z, hz, rfl⟩ := List.mem_map.1 h
      exact not_hasCoupon_of_mem_cupsWord z hz

theorem not_hasCoupon_of_mem_capsWord :
    ∀ {s : List (TangleEnd κ)}, ∀ y ∈ capsWord s, ¬ Generator.HasCoupon p y.gen
  | [], _, h => by simp [capsWord] at h
  | a :: s, y, h => by
    rcases List.mem_append.1 h with h | h
    · obtain ⟨z, hz, rfl⟩ := List.mem_map.1 h
      exact not_hasCoupon_of_mem_capsWord z hz
    · obtain rfl := List.mem_singleton.1 h
      exact _root_.id

/-- The words of a move have the same coupons. -/
theorem exists_hasCoupon_iff_of_isotopyMove {w w' : List (Slice κ Coupon)}
    (h : IsotopyMove w w') :
    (∃ x ∈ w, Generator.HasCoupon p x.gen) ↔ ∃ x ∈ w', Generator.HasCoupon p x.gen := by
  rcases h with h | ⟨s, t, box, x, o, rfl, rfl⟩ | ⟨s, t, box, rfl, rfl⟩
  · cases h with
    | interchange g h m => simp [or_comm]
    | _ => simp [Generator.HasCoupon]
  · have h₁ := not_hasCoupon_of_mem_passRight p x o (s := s)
    have h₂ := not_hasCoupon_of_mem_passRight p x o (s := t)
    simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false, or_and_right, exists_or,
      exists_eq_left]
    exact ⟨fun h => .inr (h.resolve_right fun ⟨y, hy, h⟩ => h₂ y hy h),
      fun h => .inl (h.resolve_left fun ⟨y, hy, h⟩ => h₁ y hy h)⟩
  · have h₁ : ∀ {u l r : List (TangleEnd κ)} {y : Slice κ Coupon},
        y ∈ (cupsWord u).map (Slice.whisker · l r) → ¬ Generator.HasCoupon p y.gen := fun hy => by
      obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy
      exact not_hasCoupon_of_mem_cupsWord p z hz
    have h₂ : ∀ {u l r : List (TangleEnd κ)} {y : Slice κ Coupon},
        y ∈ (capsWord u).map (Slice.whisker · l r) → ¬ Generator.HasCoupon p y.gen := fun hy => by
      obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy
      exact not_hasCoupon_of_mem_capsWord p z hz
    simp only [List.mem_append, List.mem_cons, or_and_right, exists_or, exists_eq_left]
    constructor
    all_goals
      rintro (⟨y, hy, h⟩ | h | ⟨y, hy, h⟩)
      · exact absurd h (h₁ hy)
      · exact .inr (.inl h)
      · exact absurd h (h₂ hy)

/-- **Equivalent words have the same coupons.** -/
theorem exists_hasCoupon_iff_of_equivalent {s t : List (TangleEnd κ)}
    {d d' : SlicedTangle κ Coupon s t} (h : Equivalent d d') :
    (∃ x ∈ d.slices, Generator.HasCoupon p x.gen) ↔
      ∃ x ∈ d'.slices, Generator.HasCoupon p x.gen := by
  induction h with
  | rel d d' h =>
    obtain ⟨b, a, u, u', l, r, hm, hd, hd'⟩ := h
    have key : ∀ v : List (Slice κ Coupon), (∃ x ∈ v.map (Slice.whisker · l r),
        Generator.HasCoupon p x.gen) ↔ ∃ x ∈ v, Generator.HasCoupon p x.gen := fun v =>
      ⟨fun ⟨_, hx, h⟩ => by obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx; exact ⟨y, hy, h⟩,
        fun ⟨_, hy, h⟩ => ⟨_, List.mem_map_of_mem hy, h⟩⟩
    rw [hd, hd']
    simp only [List.mem_append, or_and_right, exists_or, key,
      exists_hasCoupon_iff_of_isotopyMove p hm]
  | refl d => rfl
  | symm d d' _ ih => exact ih.symm
  | trans d d' d'' _ _ ih ih' => exact ih.trans ih'

end Canon.SlicedTangle
