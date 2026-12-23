/-
Tests for the connected sum of chord diagrams.
-/
import Canon.ChordDiagram.Product
import Canon.Lemmas.ChordDiagram.Functional

/-!
# Tests for the connected sum of chord diagrams

* Gauss codes of connected sums, by evaluation.
* The connected sum of the classes of two diagrams is the class of the diagram obtained by
  writing the word of the first into the `i`-th word of the second, at any place and for any
  Gauss codes: the result does not depend on where the circles are cut.
* Values: the one-chord diagram times itself is the diagram of two parallel chords, which is not
  zero and is not the diagram of two crossing chords; joining a diagram to the first or to the
  second of two circles gives different results; two diagrams written with the same chord names
  are joined without confusing their chords.
* Before the four-term relations are divided out, cutting a circle at two places can give two
  different diagrams; both represent the connected sum.
* The diagram without chords is a unit, the connected sum is associative, commutative on one
  circle, sums along two circles commute, and orders add.
* The connected sum of unframed diagrams is the image of the framed one; the diagram of two
  crossing chords survives there, while the one-chord diagram acts by zero.
-/

namespace ChordDiagram

namespace ProductSanity

open Finsupp

variable {k : ℕ} {R : Type*} [CommRing R]

/-! ### Gauss codes -/

/-- The Gauss code of the connected sum of the diagram of two crossing chords with the one-chord
diagram: the chords of the first get the names `1` and `3`, the chord of the second the name `0`,
and the word of the first comes first. -/
theorem sumWords_cross_chord :
    sumWords 0 ![[0, 1, 0, 1]] ![[0, 0]] = ![[1, 3, 1, 3, 0, 0]] := by
  decide

/-- Joining two crossing chords to the second of two circles that carry three chords joining
them: only the second word changes. -/
theorem sumWords_second_circle :
    sumWords (1 : Fin 2) ![[0, 1, 0, 1]] ![[0, 1, 2], [0, 1, 2]]
      = ![[0, 2, 4], [1, 3, 1, 3, 0, 2, 4]] := by
  decide

/-- Two codes that use the same names for their chords are spliced into a Gauss code: the chords
of the two diagrams stay different. -/
theorem isCode_sumWords_same_names : IsCode (sumWords 0 ![[0, 1, 0, 1]] ![[0, 1, 1, 0]]) := by
  decide

/-! ### Values on diagrams -/

/-- The connected sum of the classes of two diagrams is the class of the spliced Gauss codes, for
any Gauss codes of the two diagrams. -/
theorem connectedSum_of_words (i : Fin k) {u : Fin 1 → List ℕ} {w : Fin k → List ℕ}
    (hu : IsCode u) (hw : IsCode w) :
    Space.connectedSum i (Space.of R (OnCircles.mk u hu)) (Space.of R (OnCircles.mk w hw))
      = Space.ofWords R (sumWords i u w) :=
  Space.liftQ₂OrZero_splice_of_mk R injective_two_mul_add_one injective_two_mul
    two_mul_add_one_ne_two_mul i _ (fun _ _ => rfl) hu hw

/-- The connected sum of the classes of two diagrams whose Gauss codes have no chord name in
common is the class of the diagram in whose code the word of the first diagram stands in front
of the `i`-th word of the second. -/
theorem connectedSum_of_mk (i : Fin k) {u : Fin 1 → List ℕ} {w : Fin k → List ℕ}
    (hu : IsCode u) (hw : IsCode w) (hd : ∀ a ∈ u 0, ∀ c, a ∉ w c) :
    ∃ h : IsCode (Function.update w i (u 0 ++ w i)),
      Space.connectedSum i (Space.of R (OnCircles.mk u hu)) (Space.of R (OnCircles.mk w hw))
        = Space.of R (OnCircles.mk (Function.update w i (u 0 ++ w i)) h) := by
  classical
  have hinj : Function.Injective fun a => if a ∈ u 0 then 2 * a + 1 else 2 * a := by
    intro a b hab
    simp only at hab
    split_ifs at hab <;> omega
  have hsum : sumWords i u w = fun c => (Function.update w i (u 0 ++ w i) c).map
      fun a => if a ∈ u 0 then 2 * a + 1 else 2 * a := by
    funext c
    unfold sumWords spliceWords
    by_cases hc : c = i
    · subst hc
      rw [prependAt_self, Function.update_self, List.map_append]
      congr 1
      · exact List.map_congr_left fun a ha => by rw [if_pos ha]
      · exact List.map_congr_left fun a ha => by rw [if_neg fun h' => hd a h' c ha]
    · rw [prependAt_of_ne _ hc, Function.update_of_ne hc]
      exact List.map_congr_left fun a ha => by rw [if_neg fun h' => hd a h' c ha]
  have hcode : IsCode (Function.update w i (u 0 ++ w i)) := by
    have h1 : IsCode (sumWords i u w) := IsCode.spliceWords injective_two_mul_add_one
      injective_two_mul two_mul_add_one_ne_two_mul i hu hw
    rw [hsum] at h1
    exact (isCode_map_iff fun a _ b _ hab => hinj hab).mp h1
  refine ⟨hcode, ?_⟩
  rw [connectedSum_of_words, hsum, Space.ofWords_map R _ _ fun a _ b _ hab => hinj hab,
    Space.ofWords_of_isCode R hcode]

/-- The connected sum does not depend on where the `i`-th circle is cut: the word of the first
diagram may be written into the `i`-th word of the second at any place. -/
theorem connectedSum_cut_anywhere (i : Fin k) {u : Fin 1 → List ℕ} {w : Fin k → List ℕ}
    (hu : IsCode u) (hw : IsCode w) (hd : ∀ a ∈ u 0, ∀ c, a ∉ w c) (l₁ l₂ : List ℕ)
    (hl : w i = l₁ ++ l₂) :
    ∃ h : IsCode (Function.update w i (l₁ ++ u 0 ++ l₂)),
      Space.connectedSum i (Space.of R (OnCircles.mk u hu)) (Space.of R (OnCircles.mk w hw))
        = Space.of R (OnCircles.mk (Function.update w i (l₁ ++ u 0 ++ l₂)) h) := by
  have hrot : ∀ c, w c ~r Function.update w i (l₂ ++ l₁) c := by
    intro c
    by_cases hc : c = i
    · subst hc
      rw [Function.update_self, hl]
      exact ⟨l₁.length, List.rotate_append_length_eq l₁ l₂⟩
    · rw [Function.update_of_ne hc]
  have hw' : IsCode (Function.update w i (l₂ ++ l₁)) := hw.of_isRotated hrot
  have hd' : ∀ a ∈ u 0, ∀ c, a ∉ Function.update w i (l₂ ++ l₁) c := fun a ha c hc =>
    hd a ha c ((hrot c).mem_iff.mpr hc)
  obtain ⟨h1, h2⟩ := connectedSum_of_mk (R := R) i hu hw' hd'
  have hrot' : ∀ c, Function.update (Function.update w i (l₂ ++ l₁)) i
      (u 0 ++ Function.update w i (l₂ ++ l₁) i) c
        ~r Function.update w i (l₁ ++ u 0 ++ l₂) c := by
    intro c
    by_cases hc : c = i
    · subst hc
      rw [Function.update_self, Function.update_self, Function.update_self]
      refine ⟨(u 0 ++ l₂).length, ?_⟩
      rw [← List.append_assoc, List.rotate_append_length_eq, List.append_assoc]
    · rw [Function.update_of_ne hc, Function.update_of_ne hc, Function.update_of_ne hc]
  refine ⟨h1.of_isRotated hrot', ?_⟩
  rw [← OnCircles.mk_eq_of_isRotated hw hw' hrot, h2,
    OnCircles.mk_eq_of_isRotated h1 (h1.of_isRotated hrot') hrot']

/-- The one-chord diagram times itself is the diagram of two chords that do not cross. -/
theorem chord_sum_chord :
    Space.connectedSum 0 (Space.of R (OnCircles.mk ![[0, 0]] (by decide)))
        (Space.of R (OnCircles.mk ![[0, 0]] (by decide)))
      = Space.of R (OnCircles.mk ![[0, 0, 1, 1]] (by decide)) := by
  rw [connectedSum_of_words, Space.ofWords_of_isCode R (by decide)]
  congr 1
  decide

/-- Joining the diagram of two crossing chords to the one-chord diagram. -/
theorem cross_sum_chord :
    Space.connectedSum 0 (Space.of R (OnCircles.mk ![[0, 1, 0, 1]] (by decide)))
        (Space.of R (OnCircles.mk ![[0, 0]] (by decide)))
      = Space.of R (OnCircles.mk ![[0, 1, 0, 1, 2, 2]] (by decide)) := by
  rw [connectedSum_of_words, Space.ofWords_of_isCode R (by decide)]
  congr 1
  decide

/-- Joining the diagram of two crossing chords to the diagram of three chords in a row, both
written with the chord names `0, 1, ..`: in the Gauss code of the result the chords of the two
diagrams have different names, and the connected sum is the class of that code. -/
theorem cross_sum_three_chords :
    sumWords 0 ![[0, 1, 0, 1]] ![[0, 0, 1, 1, 2, 2]] = ![[1, 3, 1, 3, 0, 0, 2, 2, 4, 4]] ∧
    Space.connectedSum 0 (Space.of R (OnCircles.mk ![[0, 1, 0, 1]] (by decide)))
        (Space.of R (OnCircles.mk ![[0, 0, 1, 1, 2, 2]] (by decide)))
      = Space.of R (OnCircles.mk ![[1, 3, 1, 3, 0, 0, 2, 2, 4, 4]] (by decide)) := by
  refine ⟨by decide, ?_⟩
  rw [connectedSum_of_words, Space.ofWords_of_isCode R (by decide)]
  congr 1
  decide

/-- Before the four-term relations are divided out the result depends on the cuts: the one-chord
diagram written in front of two chords in a row, or between the two feet of the first of them,
gives two different diagrams.  Both represent the connected sum. -/
theorem connectedSum_two_cuts :
    OnCircles.mk ![[2, 2, 0, 0, 1, 1]] (by decide)
      ≠ OnCircles.mk ![[0, 2, 2, 0, 1, 1]] (by decide) ∧
    Space.connectedSum 0 (Space.of R (OnCircles.mk ![[2, 2]] (by decide)))
        (Space.of R (OnCircles.mk ![[0, 0, 1, 1]] (by decide)))
      = Space.of R (OnCircles.mk ![[2, 2, 0, 0, 1, 1]] (by decide)) ∧
    Space.connectedSum 0 (Space.of R (OnCircles.mk ![[2, 2]] (by decide)))
        (Space.of R (OnCircles.mk ![[0, 0, 1, 1]] (by decide)))
      = Space.of R (OnCircles.mk ![[0, 2, 2, 0, 1, 1]] (by decide)) := by
  refine ⟨by decide, ?_, ?_⟩
  · obtain ⟨h, e⟩ := connectedSum_cut_anywhere (R := R) (0 : Fin 1) (u := ![[2, 2]])
      (w := ![[0, 0, 1, 1]]) (by decide) (by decide) (by decide) [] [0, 0, 1, 1] rfl
    rw [e]
    exact congrArg (Space.of R) (Subtype.ext (show codes _ = codes _ by decide))
  · obtain ⟨h, e⟩ := connectedSum_cut_anywhere (R := R) (0 : Fin 1) (u := ![[2, 2]])
      (w := ![[0, 0, 1, 1]]) (by decide) (by decide) (by decide) [0] [0, 1, 1] rfl
    rw [e]
    exact congrArg (Space.of R) (Subtype.ext (show codes _ = codes _ by decide))

/-- Joining the one-chord diagram to the first of two circles without chords puts the chord on
the first circle. -/
theorem connectedSum_chord_first_circle :
    Space.connectedSum (0 : Fin 2) (Space.of R (OnCircles.mk ![[0, 0]] (by decide)))
        (Space.of R (OnCircles.mk ![[], []] (by decide)))
      = Space.of R (OnCircles.mk ![[0, 0], []] (by decide)) := by
  rw [connectedSum_of_words, Space.ofWords_of_isCode R (by decide)]
  congr 1
  decide

/-- Joining the one-chord diagram to the second of two circles without chords puts the chord on
the second circle. -/
theorem connectedSum_chord_second_circle :
    Space.connectedSum (1 : Fin 2) (Space.of R (OnCircles.mk ![[0, 0]] (by decide)))
        (Space.of R (OnCircles.mk ![[], []] (by decide)))
      = Space.of R (OnCircles.mk ![[], [0, 0]] (by decide)) := by
  rw [connectedSum_of_words, Space.ofWords_of_isCode R (by decide)]
  congr 1
  decide

/-- The square of the one-chord diagram is not zero in the space of chord diagrams. -/
theorem chord_sum_chord_ne_zero [Nontrivial R] :
    Space.connectedSum 0 (Space.of R (OnCircles.mk ![[0, 0]] (by decide)))
        (Space.of R (OnCircles.mk ![[0, 0]] (by decide))) ≠ 0 := by
  rw [chord_sum_chord]
  obtain ⟨ε, hε⟩ := Space.exists_linearMap_of_feet R (k := 1) fun _ => (1 : R)
  intro h
  have h1 := hε ![[0, 0, 1, 1]] (by decide)
  rw [h, map_zero] at h1
  exact zero_ne_one h1

/-- The square of the one-chord diagram is not the diagram of two crossing chords. -/
theorem chord_sum_chord_ne_cross [Nontrivial R] :
    Space.connectedSum 0 (Space.of R (OnCircles.mk ![[0, 0]] (by decide)))
        (Space.of R (OnCircles.mk ![[0, 0]] (by decide)))
      ≠ Space.of R (OnCircles.mk ![[0, 1, 0, 1]] (by decide)) := by
  rw [chord_sum_chord]
  obtain ⟨ε, hε⟩ := Space.exists_linearMap_cross R (0 : Fin 1)
  intro h
  have h1 := hε ![[0, 0, 1, 1]] (by decide)
  rw [h, hε ![[0, 1, 0, 1]] (by decide), if_pos (by decide), if_neg (by decide)] at h1
  exact one_ne_zero h1

/-- Joining a diagram to the first or to the second of two circles gives different results. -/
theorem first_circle_ne_second_circle [Nontrivial R] :
    Space.connectedSum (0 : Fin 2) (Space.of R (OnCircles.mk ![[0, 0]] (by decide)))
        (Space.of R (OnCircles.mk ![[], []] (by decide)))
      ≠ Space.connectedSum (1 : Fin 2) (Space.of R (OnCircles.mk ![[0, 0]] (by decide)))
        (Space.of R (OnCircles.mk ![[], []] (by decide))) := by
  rw [connectedSum_chord_first_circle, connectedSum_chord_second_circle]
  obtain ⟨ε, hε⟩ := Space.exists_linearMap_of_feet R (k := 2)
    fun p => if p 0 = 2 then (1 : R) else 0
  intro h
  have h1 := hε ![[0, 0], []] (by decide)
  rw [h, hε ![[], [0, 0]] (by decide), if_neg (by decide), if_pos (by decide)] at h1
  exact zero_ne_one h1

/-! ### Identities -/

/-- Two linear maps on the space of chord diagrams that agree on the classes of the diagrams are
equal; the identities below are checked on diagrams and extended by this. -/
theorem space_hom_ext {N : Type*} [AddCommGroup N] [Module R N] {φ ψ : Space R k →ₗ[R] N}
    (h : ∀ D : OnCircles k, φ (Space.of R D) = ψ (Space.of R D)) : φ = ψ := by
  refine LinearMap.ext fun x => ?_
  obtain ⟨y, rfl⟩ := Space.mkQ_surjective R x
  induction y using Finsupp.induction_linear with
  | zero => rw [map_zero, map_zero, map_zero]
  | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
  | single D r =>
    have h1 : Space.mkQ R k (single D r) = r • Space.of R D := by
      rw [Space.of_eq_mkQ, ← map_smul, Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [h1, map_smul, map_smul, h D]

/-- The spliced code of two Gauss codes is a Gauss code. -/
theorem isCode_sumWords (i : Fin k) {u : Fin 1 → List ℕ} {w : Fin k → List ℕ} (hu : IsCode u)
    (hw : IsCode w) : IsCode (sumWords i u w) :=
  IsCode.spliceWords injective_two_mul_add_one injective_two_mul two_mul_add_one_ne_two_mul i
    hu hw

/-- The connected sum of the classes of two diagrams is the class of a diagram. -/
theorem connectedSum_of_words_eq_of (i : Fin k) {u : Fin 1 → List ℕ} {w : Fin k → List ℕ}
    (hu : IsCode u) (hw : IsCode w) :
    Space.connectedSum i (Space.of R (OnCircles.mk u hu)) (Space.of R (OnCircles.mk w hw))
      = Space.of R (OnCircles.mk (sumWords i u w) (isCode_sumWords i hu hw)) := by
  rw [connectedSum_of_words, Space.ofWords_of_isCode]

/-- The class of the diagram without chords is a unit for the connected sum. -/
theorem connectedSum_empty (i : Fin k) (x : Space R k) :
    Space.connectedSum i (Space.of R (OnCircles.mk (fun _ => []) isCode_empty)) x = x := by
  have h : Space.connectedSum i (Space.of R (OnCircles.mk (fun _ => []) isCode_empty))
      = (LinearMap.id : Space R k →ₗ[R] Space R k) := by
    refine space_hom_ext fun D => ?_
    obtain ⟨w, hw, rfl⟩ := D.exists_mk
    rw [connectedSum_of_words, LinearMap.id_apply]
    unfold sumWords
    rw [Space.ofWords_spliceWords_nil R _ injective_two_mul, Space.ofWords_of_isCode]
  rw [h, LinearMap.id_apply]

/-- The connected sum is associative: joining `a` to `b` and the result to `x` along the `i`-th
circle is joining `b` to `x` and then `a` to the result. -/
theorem connectedSum_assoc (i : Fin k) (a b : Space R 1) (x : Space R k) :
    Space.connectedSum i (Space.connectedSum 0 a b) x
      = Space.connectedSum i a (Space.connectedSum i b x) := by
  have h3 : ∀ (A B : OnCircles 1) (x : Space R k),
      Space.connectedSum i (Space.connectedSum 0 (Space.of R A) (Space.of R B)) x
        = Space.connectedSum i (Space.of R A) (Space.connectedSum i (Space.of R B) x) := by
    intro A B x
    have h : Space.connectedSum i (Space.connectedSum 0 (Space.of R A) (Space.of R B))
        = (Space.connectedSum i (Space.of R A)).comp (Space.connectedSum i (Space.of R B)) := by
      refine space_hom_ext fun D => ?_
      obtain ⟨u, hu, rfl⟩ := A.exists_mk
      obtain ⟨v, hv, rfl⟩ := B.exists_mk
      obtain ⟨w, hw, rfl⟩ := D.exists_mk
      rw [LinearMap.comp_apply, connectedSum_of_words_eq_of, connectedSum_of_words,
        connectedSum_of_words_eq_of, connectedSum_of_words]
      exact Space.ofWords_spliceWords_assoc R injective_two_mul_add_one injective_two_mul
        two_mul_add_one_ne_two_mul i u v w
    exact LinearMap.congr_fun h x
  have h2 : ∀ (A : OnCircles 1) (b : Space R 1) (x : Space R k),
      Space.connectedSum i (Space.connectedSum 0 (Space.of R A) b) x
        = Space.connectedSum i (Space.of R A) (Space.connectedSum i b x) := by
    intro A b x
    have h : ((Space.connectedSum i).flip x).comp (Space.connectedSum 0 (Space.of R A))
        = (Space.connectedSum i (Space.of R A)).comp ((Space.connectedSum i).flip x) :=
      space_hom_ext fun B => h3 A B x
    exact LinearMap.congr_fun h b
  have h1 : ((Space.connectedSum i).flip x).comp ((Space.connectedSum 0).flip b)
      = (Space.connectedSum i).flip (Space.connectedSum i b x) :=
    space_hom_ext fun A => h2 A b x
  exact LinearMap.congr_fun h1 a

/-- The connected sum of chord diagrams on one circle is commutative. -/
theorem connectedSum_comm (a b : Space R 1) :
    Space.connectedSum 0 a b = Space.connectedSum 0 b a := by
  have h2 : ∀ (A : OnCircles 1) (b : Space R 1),
      Space.connectedSum 0 (Space.of R A) b = Space.connectedSum 0 b (Space.of R A) := by
    intro A b
    have h : Space.connectedSum 0 (Space.of R A)
        = (Space.connectedSum 0).flip (Space.of R A) := by
      refine space_hom_ext fun B => ?_
      obtain ⟨u, hu, rfl⟩ := A.exists_mk
      obtain ⟨v, hv, rfl⟩ := B.exists_mk
      rw [LinearMap.flip_apply, connectedSum_of_words, connectedSum_of_words]
      exact Space.ofWords_spliceWords_comm R injective_two_mul_add_one injective_two_mul
        two_mul_add_one_ne_two_mul u v
    exact LinearMap.congr_fun h b
  have h1 : (Space.connectedSum 0).flip b = Space.connectedSum 0 b :=
    space_hom_ext fun A => h2 A b
  exact LinearMap.congr_fun h1 a

/-- Connected sums along two different circles commute. -/
theorem connectedSum_connectedSum_of_ne {i j : Fin k} (hij : i ≠ j) (a b : Space R 1)
    (x : Space R k) :
    Space.connectedSum i a (Space.connectedSum j b x)
      = Space.connectedSum j b (Space.connectedSum i a x) := by
  have h3 : ∀ (A B : OnCircles 1) (x : Space R k),
      Space.connectedSum i (Space.of R A) (Space.connectedSum j (Space.of R B) x)
        = Space.connectedSum j (Space.of R B) (Space.connectedSum i (Space.of R A) x) := by
    intro A B x
    have h : (Space.connectedSum i (Space.of R A)).comp (Space.connectedSum j (Space.of R B))
        = (Space.connectedSum j (Space.of R B)).comp (Space.connectedSum i (Space.of R A)) := by
      refine space_hom_ext fun D => ?_
      obtain ⟨u, hu, rfl⟩ := A.exists_mk
      obtain ⟨v, hv, rfl⟩ := B.exists_mk
      obtain ⟨w, hw, rfl⟩ := D.exists_mk
      rw [LinearMap.comp_apply, LinearMap.comp_apply, connectedSum_of_words_eq_of,
        connectedSum_of_words, connectedSum_of_words_eq_of, connectedSum_of_words]
      exact Space.ofWords_spliceWords_spliceWords_of_ne R injective_two_mul_add_one
        injective_two_mul two_mul_add_one_ne_two_mul hij u v w
    exact LinearMap.congr_fun h x
  have h2 : ∀ (A : OnCircles 1) (b : Space R 1) (x : Space R k),
      Space.connectedSum i (Space.of R A) (Space.connectedSum j b x)
        = Space.connectedSum j b (Space.connectedSum i (Space.of R A) x) := by
    intro A b x
    have h : (Space.connectedSum i (Space.of R A)).comp ((Space.connectedSum j).flip x)
        = (Space.connectedSum j).flip (Space.connectedSum i (Space.of R A) x) :=
      space_hom_ext fun B => h3 A B x
    exact LinearMap.congr_fun h b
  have h1 : (Space.connectedSum i).flip (Space.connectedSum j b x)
      = (Space.connectedSum j b).comp ((Space.connectedSum i).flip x) :=
    space_hom_ext fun A => h2 A b x
  exact LinearMap.congr_fun h1 a

/-- Orders add under the connected sum: the sum of an element of degree `p` and an element of
degree `q` has degree `p + q`. -/
theorem connectedSum_mem_degree (i : Fin k) {p q : ℕ} {a : Space R 1} {x : Space R k}
    (ha : a ∈ Space.degree R 1 p) (hx : x ∈ Space.degree R k q) :
    Space.connectedSum i a x ∈ Space.degree R k (p + q) := by
  have h1 : ∀ A : OnCircles 1, A.order = p → Space.degree R k q
      ≤ (Space.degree R k (p + q)).comap (Space.connectedSum i (Space.of R A)) := by
    intro A hA
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨D, hD, rfl⟩
    show Space.connectedSum i (Space.of R A) (Space.of R D) ∈ Space.degree R k (p + q)
    obtain ⟨u, hu, rfl⟩ := A.exists_mk
    obtain ⟨w, hw, rfl⟩ := D.exists_mk
    have hD' : (OnCircles.mk w hw).order = q := hD
    rw [connectedSum_of_words_eq_of, ← hA, ← hD',
      ← OnCircles.order_mk_spliceWords i hu hw (isCode_sumWords i hu hw)]
    exact Space.of_mem_degree R _
  have h2 : Space.degree R 1 p
      ≤ (Space.degree R k (p + q)).comap ((Space.connectedSum i).flip x) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨A, hA, rfl⟩
    exact h1 A hA hx
  exact h2 ha

/-! ### Unframed chord diagrams -/

/-- The connected sum of the classes of two unframed diagrams is the class of the spliced Gauss
codes, for any Gauss codes of the two diagrams. -/
theorem reduced_connectedSum_of_words (i : Fin k) {u : Fin 1 → List ℕ} {w : Fin k → List ℕ}
    (hu : IsCode u) (hw : IsCode w) :
    ReducedSpace.connectedSum i (ReducedSpace.of R (OnCircles.mk u hu))
        (ReducedSpace.of R (OnCircles.mk w hw))
      = ReducedSpace.ofWords R (sumWords i u w) :=
  ReducedSpace.liftQ₂OrZero_splice_of_mk R injective_two_mul_add_one injective_two_mul
    two_mul_add_one_ne_two_mul i _ (fun _ _ => rfl) hu hw

/-- The projection from chord diagrams to unframed chord diagrams carries the connected sum to
the connected sum. -/
theorem toReduced_connectedSum (i : Fin k) (a : Space R 1) (x : Space R k) :
    Space.toReduced R k (Space.connectedSum i a x)
      = ReducedSpace.connectedSum i (Space.toReduced R 1 a) (Space.toReduced R k x) := by
  have h1 : ∀ A : OnCircles 1, (Space.toReduced R k).comp (Space.connectedSum i (Space.of R A))
      = (ReducedSpace.connectedSum i (ReducedSpace.of R A)).comp (Space.toReduced R k) := by
    intro A
    refine space_hom_ext fun D => ?_
    obtain ⟨u, hu, rfl⟩ := A.exists_mk
    obtain ⟨w, hw, rfl⟩ := D.exists_mk
    rw [LinearMap.comp_apply, LinearMap.comp_apply, connectedSum_of_words,
      Space.toReduced_ofWords, Space.toReduced_of, reduced_connectedSum_of_words]
  have h2 : ((Space.toReduced R k).comp ((Space.connectedSum i).flip x))
      = ((ReducedSpace.connectedSum i).flip (Space.toReduced R k x)).comp
          (Space.toReduced R 1) :=
    space_hom_ext fun A => LinearMap.congr_fun (h1 A) x
  exact LinearMap.congr_fun h2 a

/-- The connected sum of unframed diagrams does not depend on where the `i`-th circle is cut
either: the word of the first diagram may be written into the `i`-th word of the second at any
place. -/
theorem reduced_connectedSum_cut_anywhere (i : Fin k) {u : Fin 1 → List ℕ}
    {w : Fin k → List ℕ} (hu : IsCode u) (hw : IsCode w) (hd : ∀ a ∈ u 0, ∀ c, a ∉ w c)
    (l₁ l₂ : List ℕ) (hl : w i = l₁ ++ l₂) :
    ∃ h : IsCode (Function.update w i (l₁ ++ u 0 ++ l₂)),
      ReducedSpace.connectedSum i (ReducedSpace.of R (OnCircles.mk u hu))
          (ReducedSpace.of R (OnCircles.mk w hw))
        = ReducedSpace.of R (OnCircles.mk (Function.update w i (l₁ ++ u 0 ++ l₂)) h) := by
  obtain ⟨h, e⟩ := connectedSum_cut_anywhere (R := R) i hu hw hd l₁ l₂ hl
  refine ⟨h, ?_⟩
  rw [← Space.toReduced_of, ← Space.toReduced_of, ← toReduced_connectedSum, e,
    Space.toReduced_of]

/-- Joining the diagram of two crossing chords to the first of two circles without chords puts
the two chords on the first circle. -/
theorem reduced_connectedSum_cross_first_circle :
    ReducedSpace.connectedSum (0 : Fin 2)
        (ReducedSpace.of R (OnCircles.mk ![[0, 1, 0, 1]] (by decide)))
        (ReducedSpace.of R (OnCircles.mk ![[], []] (by decide)))
      = ReducedSpace.of R (OnCircles.mk ![[0, 1, 0, 1], []] (by decide)) := by
  rw [reduced_connectedSum_of_words, ReducedSpace.ofWords_of_isCode R (by decide)]
  congr 1
  decide

/-- Joining the diagram of two crossing chords to the second of two circles without chords puts
the two chords on the second circle. -/
theorem reduced_connectedSum_cross_second_circle :
    ReducedSpace.connectedSum (1 : Fin 2)
        (ReducedSpace.of R (OnCircles.mk ![[0, 1, 0, 1]] (by decide)))
        (ReducedSpace.of R (OnCircles.mk ![[], []] (by decide)))
      = ReducedSpace.of R (OnCircles.mk ![[], [0, 1, 0, 1]] (by decide)) := by
  rw [reduced_connectedSum_of_words, ReducedSpace.ofWords_of_isCode R (by decide)]
  congr 1
  decide

/-- For unframed diagrams too, joining a diagram to the first or to the second of two circles
gives different results, and neither is zero. -/
theorem reduced_first_circle_ne_second_circle [Nontrivial R] :
    ReducedSpace.connectedSum (0 : Fin 2)
        (ReducedSpace.of R (OnCircles.mk ![[0, 1, 0, 1]] (by decide)))
        (ReducedSpace.of R (OnCircles.mk ![[], []] (by decide)))
      ≠ ReducedSpace.connectedSum (1 : Fin 2)
        (ReducedSpace.of R (OnCircles.mk ![[0, 1, 0, 1]] (by decide)))
        (ReducedSpace.of R (OnCircles.mk ![[], []] (by decide))) := by
  rw [reduced_connectedSum_cross_first_circle, reduced_connectedSum_cross_second_circle]
  obtain ⟨ε, hε⟩ := ReducedSpace.exists_linearMap_cross R (0 : Fin 2)
  intro h
  have h1 := hε ![[0, 1, 0, 1], []] (by decide)
  rw [h, hε ![[], [0, 1, 0, 1]] (by decide), if_neg (by decide), if_pos (by decide)] at h1
  exact zero_ne_one h1

/-- The class of the diagram without chords is a unit for the connected sum of unframed
diagrams. -/
theorem reduced_connectedSum_empty (i : Fin k) (x : ReducedSpace R k) :
    ReducedSpace.connectedSum i (ReducedSpace.of R (OnCircles.mk (fun _ => []) isCode_empty)) x
      = x := by
  obtain ⟨x, rfl⟩ := Space.toReduced_surjective R x
  rw [← Space.toReduced_of, ← toReduced_connectedSum, connectedSum_empty]

/-- The diagram of two crossing chords, joined to the circle without chords, is itself, and it is
not zero in the space of unframed chord diagrams. -/
theorem reduced_cross_sum_empty_ne_zero [Nontrivial R] :
    ReducedSpace.connectedSum 0 (ReducedSpace.of R (OnCircles.mk ![[0, 1, 0, 1]] (by decide)))
        (ReducedSpace.of R (OnCircles.mk ![[]] (by decide)))
      = ReducedSpace.of R (OnCircles.mk ![[0, 1, 0, 1]] (by decide)) ∧
    ReducedSpace.of R (OnCircles.mk ![[0, 1, 0, 1]] (by decide)) ≠ 0 := by
  constructor
  · rw [reduced_connectedSum_of_words, ReducedSpace.ofWords_of_isCode R (by decide)]
    congr 1
    decide
  · obtain ⟨ε, hε⟩ := ReducedSpace.exists_linearMap_cross R (0 : Fin 1)
    intro h
    have h1 := hε ![[0, 1, 0, 1]] (by decide)
    rw [h, map_zero, if_pos (by decide)] at h1
    exact zero_ne_one h1

/-- The one-chord diagram has an isolated chord, so it acts by zero on unframed diagrams, while
its square is not zero among framed diagrams (`chord_sum_chord_ne_zero`). -/
theorem reduced_chord_sum_eq_zero (i : Fin k) (x : ReducedSpace R k) :
    ReducedSpace.connectedSum i (ReducedSpace.of R (OnCircles.mk ![[0, 0]] (by decide))) x
      = 0 := by
  rw [ReducedSpace.of_eq_zero_of_hasIsolatedChord R (by decide), map_zero,
    LinearMap.zero_apply]

/-- The connected sum of unframed chord diagrams is associative. -/
theorem reduced_connectedSum_assoc (i : Fin k) (a b : ReducedSpace R 1)
    (x : ReducedSpace R k) :
    ReducedSpace.connectedSum i (ReducedSpace.connectedSum 0 a b) x
      = ReducedSpace.connectedSum i a (ReducedSpace.connectedSum i b x) := by
  obtain ⟨a, rfl⟩ := Space.toReduced_surjective R a
  obtain ⟨b, rfl⟩ := Space.toReduced_surjective R b
  obtain ⟨x, rfl⟩ := Space.toReduced_surjective R x
  rw [← toReduced_connectedSum, ← toReduced_connectedSum, ← toReduced_connectedSum,
    ← toReduced_connectedSum, connectedSum_assoc]

/-- The connected sum of unframed chord diagrams on one circle is commutative. -/
theorem reduced_connectedSum_comm (a b : ReducedSpace R 1) :
    ReducedSpace.connectedSum 0 a b = ReducedSpace.connectedSum 0 b a := by
  obtain ⟨a, rfl⟩ := Space.toReduced_surjective R a
  obtain ⟨b, rfl⟩ := Space.toReduced_surjective R b
  rw [← toReduced_connectedSum, ← toReduced_connectedSum, connectedSum_comm]

/-- Orders add under the connected sum of unframed chord diagrams. -/
theorem reduced_connectedSum_mem_degree (i : Fin k) {p q : ℕ} {a : ReducedSpace R 1}
    {x : ReducedSpace R k} (ha : a ∈ ReducedSpace.degree R 1 p)
    (hx : x ∈ ReducedSpace.degree R k q) :
    ReducedSpace.connectedSum i a x ∈ ReducedSpace.degree R k (p + q) := by
  have hmap : ∀ (m n : ℕ), ReducedSpace.degree R m n
      = (Space.degree R m n).map (Space.toReduced R m) := by
    intro m n
    unfold ReducedSpace.degree Space.degree
    rw [Submodule.map_span, Set.image_image]
    rfl
  rw [hmap] at ha hx ⊢
  obtain ⟨a, ha, rfl⟩ := ha
  obtain ⟨x, hx, rfl⟩ := hx
  rw [← toReduced_connectedSum]
  exact Submodule.mem_map_of_mem (connectedSum_mem_degree i ha hx)

end ProductSanity

end ChordDiagram
