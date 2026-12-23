/-
Embedded discs and counted polygons in terms of their pattern of corners at each crossing.
-/
import Canon.Lemmas.BorderedFloer.LoopExchange.Code

/-!
# Embedded discs crossing by crossing

A union of faces is an embedded disc when a sum of terms, one for each crossing and depending only
on the pattern of its four corners there, has the right value, every pattern is that of a surface,
and the union is connected.  So discs of different codes can be compared crossing by crossing.
Counting corners face by face, the defects `4 - k` of the faces with `k` corners of a disc add up
to four less the number of crossings with a single corner.

## Main definitions

* `BorderedFloer.GeometricTwist.pattern`: the corners of a set at a crossing.
* `BorderedFloer.GeometricTwist.eulerWeight`: the term of a crossing.
* `BorderedFloer.GeometricTwist.IsFacewiseConnected`: connected unions of faces.

## Main results

* `BorderedFloer.GeometricTwist.isEmbeddedDisc_iff`: the criterion.
* `BorderedFloer.GeometricTwist.sum_defect`: the sum of the defects.
* `BorderedFloer.GeometricTwist.sum_faceUnions`: sums over sets of faces as sums over unions.
-/

noncomputable section

namespace BorderedFloer.GeometricTwist

open Function HeegaardFloer

variable {m : ℕ} {edge : Fin m × ZMod 4 → Fin m × ZMod 4}

/-- The corners of a set at a crossing. -/
def pattern (S : Finset (Fin m × ZMod 4)) (p : Fin m) (j : ZMod 4) : Bool :=
  decide ((p, j) ∈ S)

/-- The number of corners of a pattern. -/
def patternCount (B : ZMod 4 → Bool) : ℕ :=
  (Finset.univ.filter fun j => B j).card

/-- The Euler term of a pattern: twice the crossing, if it is touched, less the touched ends. -/
def eulerWeight (B : ZMod 4 → Bool) : ℤ :=
  (if ∃ j, B j then 2 else 0) - ((Finset.univ.filter fun j => B j ∨ B (j - 1)).card : ℤ)

/-- A pattern of a surface: two opposite corners come with one between them. -/
def IsSurfacePattern (B : ZMod 4 → Bool) : Prop :=
  ∀ j, B j → B (j + 2) → B (j + 1) ∨ B (j + 3)

instance (B : ZMod 4 → Bool) : Decidable (IsSurfacePattern B) := by
  unfold IsSurfacePattern
  infer_instance

theorem cornerCount_eq_patternCount (S : Finset (Fin m × ZMod 4)) (p : Fin m) :
    cornerCount S p = patternCount (pattern S p) := by
  simp [cornerCount, patternCount, pattern]

/-- A set of corners `U` is closed in the union of faces `S`: it is a union of faces holding with
a corner its neighbours in `S` at the same crossing. -/
def IsClosedIn (edge : Fin m × ZMod 4 → Fin m × ZMod 4) (S U : Finset (Fin m × ZMod 4)) : Prop :=
  U ⊆ S ∧ (∀ x ∈ S, (x.1, x.2 + 1) ∈ U ∨ (x.1, x.2 - 1) ∈ U → x ∈ U) ∧
    ∀ x, faceNext edge x ∈ U ↔ x ∈ U

/-- A nonempty union of faces with no closed part but itself. -/
def IsFacewiseConnected (edge : Fin m × ZMod 4 → Fin m × ZMod 4)
    (S : Finset (Fin m × ZMod 4)) : Prop :=
  S.Nonempty ∧ ∀ U, IsClosedIn edge S U → U.Nonempty → U = S

variable (hedge : ∀ d, edge (edge d) = d)

include hedge

/-- A corner lies on its circuit. -/
theorem self_mem_faceOf (d : Fin m × ZMod 4) : d ∈ faceOf edge d :=
  (mem_faceOf_iff hedge).2 ⟨0, rfl⟩

/-- The corners of a circuit have that circuit. -/
theorem faceOf_eq_of_mem {d x : Fin m × ZMod 4} (h : x ∈ faceOf edge d) :
    faceOf edge x = faceOf edge d := by
  have key : ∀ {a b : Fin m × ZMod 4}, b ∈ faceOf edge a → faceOf edge b ⊆ faceOf edge a := by
    intro a b hab c hc
    obtain ⟨i, rfl⟩ := (mem_faceOf_iff hedge).1 hab
    obtain ⟨j, rfl⟩ := (mem_faceOf_iff hedge).1 hc
    exact (mem_faceOf_iff hedge).2 ⟨j + i, iterate_add_apply _ _ _ _⟩
  exact (key h).antisymm (key ((mem_faceOf_comm hedge).1 h))

/-- A union of faces holds the circuit of each of its corners. -/
theorem faceOf_subset {S : Finset (Fin m × ZMod 4)} (hS : ∀ d, faceNext edge d ∈ S ↔ d ∈ S)
    {d : Fin m × ZMod 4} (hd : d ∈ S) : faceOf edge d ⊆ S := by
  intro x hx
  obtain ⟨i, rfl⟩ := (mem_faceOf_iff hedge).1 hx
  induction i with
  | zero => exact hd
  | succ i ih =>
    rw [iterate_succ_apply']
    exact (hS _).2 (ih ((mem_faceOf_iff hedge).2 ⟨i, rfl⟩))

/-- A circuit is closed under passing to the next corner. -/
theorem faceNext_mem_faceOf (d x : Fin m × ZMod 4) :
    faceNext edge x ∈ faceOf edge d ↔ x ∈ faceOf edge d := by
  have hx : faceNext edge x ∈ faceOf edge x := (mem_faceOf_iff hedge).2 ⟨1, rfl⟩
  constructor <;> intro h
  · rw [← faceOf_eq_of_mem hedge h, faceOf_eq_of_mem hedge hx]
    exact self_mem_faceOf hedge x
  · rw [← faceOf_eq_of_mem hedge h]
    exact hx

/-- The search of a disc finds a connected union of faces. -/
theorem exists_iterate_grow_iff {S : Finset (Fin m × ZMod 4)}
    (hS : ∀ d, faceNext edge d ∈ S ↔ d ∈ S) :
    (∃ d ∈ S, (grow edge S)^[S.card] {d} = S) ↔ IsFacewiseConnected edge S := by
  constructor
  · rintro ⟨d, hd, h⟩
    rw [iterate_grow_eq_iff hd] at h
    refine ⟨⟨d, hd⟩, fun U ⟨hU, hN, hF⟩ hne => ?_⟩
    by_cases hdU : d ∈ U
    · exact h U hU hdU ((grow_subset_iff hedge hS hU).2 ⟨hN, hF⟩)
    -- otherwise the rest of the union is closed and holds `d`
    have := h (S \ U) Finset.sdiff_subset (Finset.mem_sdiff.2 ⟨hd, hdU⟩)
      ((grow_subset_iff hedge hS Finset.sdiff_subset).2 ⟨fun x hx hn => Finset.mem_sdiff.2
        ⟨hx, fun hxU => ?_⟩, fun x => by simp [hS, hF]⟩)
    · exact absurd (Finset.sdiff_eq_self_iff_disjoint.1 this)
        fun hdis => by
          obtain ⟨x, hx⟩ := hne
          exact Finset.disjoint_left.1 hdis (hU hx) hx
    · rcases hn with hn | hn <;> obtain ⟨hnS, hnU⟩ := Finset.mem_sdiff.1 hn
      · exact hnU (hN _ hnS (.inr (by simpa using hxU)))
      · exact hnU (hN _ hnS (.inl (by simpa using hxU)))
  · rintro ⟨⟨d, hd⟩, h⟩
    refine ⟨d, hd, (iterate_grow_eq_iff hd).2 fun U hU hdU hc => ?_⟩
    obtain ⟨hN, hF⟩ := (grow_subset_iff hedge hS hU).1 hc
    exact h U ⟨hU, hN, hF⟩ ⟨d, hdU⟩

omit hedge in
/-- The crossings and the ends of a set of corners, counted crossing by crossing. -/
theorem two_mul_card_sub_card (S : Finset (Fin m × ZMod 4)) :
    2 * ((S.image Prod.fst).card : ℤ) -
        (Finset.univ.filter fun d : Fin m × ZMod 4 => d ∈ S ∨ (d.1, d.2 - 1) ∈ S).card =
      ∑ p, eulerWeight (pattern S p) := by
  have h1 : ((S.image Prod.fst).card : ℤ) =
      ∑ p, if ∃ j, pattern S p j then 1 else 0 := by
    rw [Finset.sum_boole]
    congr 2
    ext p
    simp [pattern]
  have h2 : ((Finset.univ.filter fun d : Fin m × ZMod 4 =>
      d ∈ S ∨ (d.1, d.2 - 1) ∈ S).card : ℤ) =
        ∑ p, ((Finset.univ.filter fun j => pattern S p j ∨ pattern S p (j - 1)).card : ℤ) := by
    rw [Finset.card_filter, Fintype.sum_prod_type]
    push_cast
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.card_filter]
    simp [pattern]
  rw [h1, h2, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp only [eulerWeight, mul_ite, mul_one, mul_zero]

/-- **An embedded disc crossing by crossing.** -/
theorem isEmbeddedDisc_iff {S : Finset (Fin m × ZMod 4)}
    (hS : ∀ d, faceNext edge d ∈ S ↔ d ∈ S) :
    IsEmbeddedDisc edge S ↔
      2 * ((S.image (faceOf edge)).card : ℤ) + ∑ p, eulerWeight (pattern S p) = 2 ∧
        (∀ p, IsSurfacePattern (pattern S p)) ∧ IsFacewiseConnected edge S := by
  rw [IsEmbeddedDisc, exists_iterate_grow_iff hedge hS]
  refine and_congr ?_ (and_congr_left' ?_)
  · rw [← two_mul_card_sub_card S]
    omega
  · simp [IsSurfacePattern, pattern]

/-- The corners of a union of faces, face by face. -/
theorem card_eq_sum_card {S : Finset (Fin m × ZMod 4)}
    (hS : ∀ d, faceNext edge d ∈ S ↔ d ∈ S) :
    S.card = ∑ f ∈ S.image (faceOf edge), f.card := by
  rw [Finset.card_eq_sum_card_image (faceOf edge) S]
  refine Finset.sum_congr rfl fun f hf => ?_
  obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 hf
  congr 1
  ext x
  simp only [Finset.mem_filter]
  exact ⟨fun h => h.2 ▸ self_mem_faceOf hedge x,
    fun h => ⟨faceOf_subset hedge hS hd h, faceOf_eq_of_mem hedge h⟩⟩

/-- **The defects of the faces of a disc** add up to four less the number of single corners. -/
theorem sum_defect {S : Finset (Fin m × ZMod 4)} (hS : ∀ d, faceNext edge d ∈ S ↔ d ∈ S)
    (h : IsEmbeddedDisc edge S) (h3 : ∀ p, cornerCount S p ≠ 3) :
    ∑ f ∈ S.image (faceOf edge), (4 - (f.card : ℤ)) =
      4 - (Finset.univ.filter fun p => cornerCount S p = 1).card := by
  obtain ⟨hE, hsurf, -⟩ := (isEmbeddedDisc_iff hedge hS).1 h
  have key : ∀ B : ZMod 4 → Bool, IsSurfacePattern B → patternCount B ≠ 3 →
      2 * eulerWeight B + patternCount B = if patternCount B = 1 then 1 else 0 := by
    unfold IsSurfacePattern patternCount eulerWeight
    decide
  have hsum : ∀ p, 2 * eulerWeight (pattern S p) + (cornerCount S p : ℤ) =
      if cornerCount S p = 1 then 1 else 0 := fun p => by
    rw [cornerCount_eq_patternCount]
    exact key _ (hsurf p) (cornerCount_eq_patternCount S p ▸ h3 p)
  have hcard : (S.card : ℤ) = ∑ p, (cornerCount S p : ℤ) := by
    rw [← Nat.cast_sum, Nat.cast_inj]
    simp only [cornerCount, Finset.card_filter]
    rw [← Fintype.sum_prod_type (fun d : Fin m × ZMod 4 => if d ∈ S then 1 else 0),
      Finset.sum_boole]
    simp
  have htot := Finset.sum_congr (s₁ := Finset.univ) rfl fun p _ => hsum p
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← hcard, Finset.sum_boole] at htot
  have hfaces : (S.card : ℤ) = ∑ f ∈ S.image (faceOf edge), (f.card : ℤ) := by
    rw [card_eq_sum_card hedge hS, Nat.cast_sum]
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← hfaces]
  linarith

open Classical in
/-- **Sums over sets of faces away from the base region are sums over their unions.** -/
theorem sum_faceUnions {P : Finset (Fin m × ZMod 4)}
    (hP : ∀ d, faceNext edge d ∈ P ↔ d ∈ P) {R : Type*} [AddCommMonoid R]
    (C : Finset (Fin m × ZMod 4) → Prop) [DecidablePred C]
    (f : Finset (Fin m × ZMod 4) → R) :
    ∑ F ∈ (faces edge P).powerset.filter (fun F => C (F.biUnion id)), f (F.biUnion id) =
      ∑ S ∈ Finset.univ.filter
        (fun S => (∀ d, faceNext edge d ∈ S ↔ d ∈ S) ∧ Disjoint S P ∧ C S), f S := by
  refine Finset.sum_nbij' (fun F => F.biUnion id) (fun S => S.image (faceOf edge))
    (fun F hF => ?_) (fun S hS => ?_) (fun F hF => ?_) (fun S hS => ?_) fun F _ => rfl
  · rw [Finset.mem_filter, Finset.mem_powerset] at hF
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _,
      LoopExchange.faceNext_mem_iff_of_faces hedge hF.1,
      Finset.disjoint_left.2 fun x hx hxP => ?_, hF.2⟩
    obtain ⟨F₀, hF₀, hx⟩ := Finset.mem_biUnion.1 hx
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 (hF.1 hF₀)
    exact (Finset.mem_filter.1 hd).2
      (faceOf_subset hedge hP hxP ((mem_faceOf_comm hedge).1 hx))
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
    obtain ⟨hclosed, hdis, hC⟩ := hS
    have he : (S.image (faceOf edge)).biUnion id = S := by
      rw [Finset.image_biUnion]
      exact (Finset.biUnion_subset.2 fun d hd => faceOf_subset hedge hclosed hd).antisymm
        fun x hx => Finset.mem_biUnion.2 ⟨x, hx, self_mem_faceOf hedge x⟩
    exact Finset.mem_filter.2 ⟨Finset.mem_powerset.2 fun F₀ hF₀ => by
      obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 hF₀
      exact Finset.mem_image_of_mem _
        (Finset.mem_filter.2 ⟨Finset.mem_univ d, Finset.disjoint_left.1 hdis hd⟩),
      by rwa [he]⟩
  · rw [Finset.mem_filter, Finset.mem_powerset] at hF
    ext F₀
    simp only [Finset.mem_image, Finset.mem_biUnion, id_eq]
    constructor
    · rintro ⟨x, ⟨F₁, hF₁, hx⟩, rfl⟩
      obtain ⟨d, -, rfl⟩ := Finset.mem_image.1 (hF.1 hF₁)
      rwa [faceOf_eq_of_mem hedge hx]
    · intro hF₀
      obtain ⟨d, -, rfl⟩ := Finset.mem_image.1 (hF.1 hF₀)
      exact ⟨d, ⟨_, hF₀, self_mem_faceOf hedge d⟩, rfl⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
    show (S.image (faceOf edge)).biUnion id = S
    rw [Finset.image_biUnion]
    exact (Finset.biUnion_subset.2 fun d hd => faceOf_subset hedge hS.1 hd).antisymm
      fun x hx => Finset.mem_biUnion.2 ⟨x, hx, self_mem_faceOf hedge x⟩

end BorderedFloer.GeometricTwist
