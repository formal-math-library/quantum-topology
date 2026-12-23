/-
The vacuum representation of a conformal net on a circle.
-/
import Canon.ConformalNet.MuIndex
import Canon.ConformalNet.Sector
import Canon.Lemmas.ConformalNet.Gluing
import Canon.Lemmas.VonNeumann.StandardForm.Uniqueness

/-!
# Representations of a conformal net on the circle of length four

The circle is `ℝ / 4ℤ`: a representation of a net on it gives every interval of length less than
four an action, compatibly with inclusions and with the translation by four, so that intervals
with disjoint interiors on the circle commute. The vacuum representation lives on a standard form
of the algebra of the upper half `[-1, 1]`: an interval inside a half `[2 j - 1, 2 j + 1]` acts
from the left when `j` is even and, reflected, from the right when `j` is odd. Intervals shorter
than two lie in one of the doubles of the vacuum sector axioms, and longer ones are glued from two
of these.

## Main definitions

* `ConformalNet.Net.CircleRep`: representations on the circle.
* `ConformalNet.Net.CircleRep.IsVacuum`: the vacuum representations.

## Main results

* `ConformalNet.Net.IsConformal.exists_vacuum`: a conformal net has a vacuum representation.
-/

open Set VonNeumannAlgebra

noncomputable section

namespace ConformalNet

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar instHomCoe instElementsCoe instElementsRepCoe

namespace Net

variable {A : Net}

/-- The lower half of the circle. -/
def lowerHalf : Interval := ⟨1, 3, by norm_num⟩

/-- The reflection of the upper half onto the lower half, about `1`. -/
def toLowerHalf : Interval.Emb upperHalf lowerHalf :=
  Interval.Emb.reflect 2 (by norm_num [upperHalf, lowerHalf]) (by norm_num [upperHalf, lowerHalf])

/-- The upper half is shorter than the circle. -/
theorem upperHalf_length : upperHalf.hi - upperHalf.lo < 4 := by norm_num [upperHalf]

/-- The lower half is shorter than the circle. -/
theorem lowerHalf_length : lowerHalf.hi - lowerHalf.lo < 4 := by norm_num [lowerHalf]

set_option genInjectivity false in
set_option genSizeOfSpec false in
/-- A representation of a net on the circle `ℝ / 4ℤ`. -/
structure CircleRep (A : Net) where
  /-- The Hilbert space. -/
  space : Type
  [normedAddCommGroup : NormedAddCommGroup space]
  [innerProductSpace : InnerProductSpace ℂ space]
  [completeSpace : CompleteSpace space]
  /-- The action of an arc. -/
  act : ∀ J : Interval, J.hi - J.lo < 4 → ((A.alg J).Elements →⋆ₐ[ℂ] (space →L[ℂ] space))
  /-- The actions are normal. -/
  act_normal : ∀ J h, IsNormalMap fun x => act J h x
  /-- Isotony. -/
  act_incl : ∀ {J K : Interval} (hJ : J.hi - J.lo < 4) (hK : K.hi - K.lo < 4)
    (f : Interval.Emb J K), (∀ t, (f t : ℝ) = t) → ∀ x, act K hK (A.map f x) = act J hJ x
  /-- Periodicity. -/
  act_translate : ∀ {J K : Interval} (hJ : J.hi - J.lo < 4) (hK : K.hi - K.lo < 4)
    (f : Interval.Emb J K), (∀ t, (f t : ℝ) = t + 4) → ∀ x, act K hK (A.map f x) = act J hJ x
  /-- Locality. -/
  act_comm : ∀ {J K : Interval} (hJ : J.hi - J.lo < 4) (hK : K.hi - K.lo < 4),
    J.hi ≤ K.lo → K.hi ≤ J.lo + 4 → ∀ x y, Commute (act J hJ x) (act K hK y)

/-- The norm of the space of a representation. -/
instance (C : CircleRep A) : NormedAddCommGroup C.space := C.normedAddCommGroup

/-- The inner product of the space of a representation. -/
instance (C : CircleRep A) : InnerProductSpace ℂ C.space := C.innerProductSpace

/-- The completeness of the space of a representation. -/
instance (C : CircleRep A) : CompleteSpace C.space := C.completeSpace

/-- A vacuum representation: the upper half in standard form, the lower half the right action. -/
def CircleRep.IsVacuum (C : CircleRep A) : Prop :=
  ∃ (S : StandardForm (A.alg upperHalf).alg) (U : S.space ≃ₗᵢ[ℂ] C.space),
    (∀ x v, U (S.rep x v) = C.act upperHalf upperHalf_length x (U v)) ∧
      ∀ x v, U ((S.right x).unop v) =
        C.act lowerHalf lowerHalf_length (A.map toLowerHalf x) (U v)

/-- A property of intervals that holds inside the halves and passes to a union of two neighbours
holds of every interval. -/
theorem induction_halves (J : Interval) {P : Interval → Prop}
    (base : ∀ (K : Interval) (j : ℤ), J.lo ≤ K.lo → K.hi ≤ J.hi → 2 * (j : ℝ) - 1 ≤ K.lo →
      K.hi ≤ 2 * (j : ℝ) + 1 → P K)
    (step : ∀ (K : Interval) (m : ℝ) (h₁ : K.lo < m) (h₂ : m < K.hi),
      J.lo ≤ K.lo → K.hi ≤ J.hi → P (K.initial h₁) → P (K.final h₂) → P K) : P J := by
  suffices key : ∀ (n : ℕ) (K : Interval) (j : ℤ), J.lo ≤ K.lo → K.hi ≤ J.hi →
      2 * (j : ℝ) - 1 ≤ K.lo → K.hi ≤ 2 * (j : ℝ) + 1 + 2 * (n : ℝ) → P K by
    obtain ⟨n, hn⟩ := exists_nat_ge (J.hi - J.lo)
    refine key n J ⌊(J.lo + 1) / 2⌋ le_rfl le_rfl ?_ ?_
    · linarith [Int.floor_le ((J.lo + 1) / 2)]
    · linarith [Int.lt_floor_add_one ((J.lo + 1) / 2), J.lt]
  intro n
  induction n with
  | zero => exact fun K j h₁ h₂ h₃ h₄ => base K j h₁ h₂ h₃ (by simpa using h₄)
  | succ n ih =>
    intro K j h₁ h₂ h₃ h₄
    rcases le_or_gt K.hi (2 * (j : ℝ) + 1) with h | h
    · exact base K j h₁ h₂ h₃ h
    rcases le_or_gt (2 * (j : ℝ) + 1) K.lo with h' | h'
    · exact ih K (j + 1) h₁ h₂ (by push_cast; linarith) (by push_cast at h₄ ⊢; linarith)
    · refine step K _ h' h h₁ h₂ (base _ j h₁ (le_trans h.le h₂) h₃ le_rfl)
        (ih (K.final h) (j + 1) (h₁.trans h'.le) h₂ ?_ ?_)
      · show 2 * ((j + 1 : ℤ) : ℝ) - 1 ≤ 2 * (j : ℝ) + 1
        push_cast; linarith
      · show K.hi ≤ 2 * ((j + 1 : ℤ) : ℝ) + 1 + 2 * (n : ℝ)
        push_cast at h₄ ⊢; linarith

section Construction

variable (S : StandardForm (A.alg upperHalf).alg) {J K L : Interval} {j : ℤ}

/-- The right action through an orientation reversing embedding. -/
def rightRep (f : Interval.Emb K upperHalf) (hf : ¬ f.IsPreserving) :
    (A.alg K).Elements →⋆ₐ[ℂ] (S.space →L[ℂ] S.space) where
  toFun x := (S.right (A.map f x)).unop
  map_one' := by rw [A.map_one, _root_.map_one, MulOpposite.unop_one]
  map_mul' x y := by rw [A.map_mul_rev f hf, _root_.map_mul, MulOpposite.unop_mul]
  map_zero' := by rw [_root_.map_zero, _root_.map_zero, MulOpposite.unop_zero]
  map_add' x y := by rw [_root_.map_add, _root_.map_add, MulOpposite.unop_add]
  commutes' c := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, _root_.map_smul, A.map_one,
      _root_.map_smul, _root_.map_one, MulOpposite.unop_smul, MulOpposite.unop_one]
  map_star' x := by rw [A.map_star, StarHomClass.map_star, MulOpposite.unop_star]

/-- A subinterval of an even half, in the upper half. -/
def evenToHalf (h₁ : 2 * (j : ℝ) - 1 ≤ K.lo) (h₂ : K.hi ≤ 2 * (j : ℝ) + 1) :
    Interval.Emb K upperHalf :=
  Interval.Emb.shift (-(2 * (j : ℝ))) (by simp only [upperHalf]; linarith)
    (by simp only [upperHalf]; linarith)

/-- A subinterval of an odd half, in the upper half. -/
def oddToHalf (h₁ : 2 * (j : ℝ) - 1 ≤ K.lo) (h₂ : K.hi ≤ 2 * (j : ℝ) + 1) :
    Interval.Emb K upperHalf :=
  Interval.Emb.reflect (2 * (j : ℝ)) (by simp only [upperHalf]; linarith)
    (by simp only [upperHalf]; linarith)

/-- The action of an interval inside the half `[2 j - 1, 2 j + 1]`. -/
def halfAct (j : ℤ) (h₁ : 2 * (j : ℝ) - 1 ≤ K.lo) (h₂ : K.hi ≤ 2 * (j : ℝ) + 1) :
    (A.alg K).Elements →⋆ₐ[ℂ] (S.space →L[ℂ] S.space) :=
  if Even j then S.rep.comp (A.mapHom (evenToHalf h₁ h₂) (Interval.Emb.isPreserving_shift _ _ _))
  else rightRep S (oddToHalf h₁ h₂) (Interval.Emb.not_isPreserving_reflect _ _ _)

/-- An even half acts from the left. -/
theorem halfAct_of_even (hj : Even j) (h₁ : 2 * (j : ℝ) - 1 ≤ K.lo)
    (h₂ : K.hi ≤ 2 * (j : ℝ) + 1) (f : Interval.Emb K upperHalf)
    (hf : ∀ t, (f t : ℝ) = t - 2 * (j : ℝ)) (x : (A.alg K).Elements) :
    halfAct S j h₁ h₂ x = S.rep (A.map f x) := by
  rw [halfAct, if_pos hj]
  exact congrArg S.rep (A.map_congr (fun t => by
    rw [hf]
    exact (sub_eq_add_neg _ _).symm) x)

/-- An odd half acts from the right. -/
theorem halfAct_of_odd (hj : ¬ Even j) (h₁ : 2 * (j : ℝ) - 1 ≤ K.lo)
    (h₂ : K.hi ≤ 2 * (j : ℝ) + 1) (f : Interval.Emb K upperHalf)
    (hf : ∀ t, (f t : ℝ) = 2 * (j : ℝ) - t) (x : (A.alg K).Elements) :
    halfAct S j h₁ h₂ x = (S.right (A.map f x)).unop := by
  rw [halfAct, if_neg hj]
  show (S.right (A.map (oddToHalf h₁ h₂) x)).unop = _
  rw [A.map_congr (f := oddToHalf h₁ h₂) (g := f) (fun t => (hf t).symm) x]

/-- The action of a half is normal. -/
theorem isNormalMap_halfAct (h₁ : 2 * (j : ℝ) - 1 ≤ K.lo) (h₂ : K.hi ≤ 2 * (j : ℝ) + 1) :
    IsNormalMap fun x => halfAct S j h₁ h₂ x := by
  unfold halfAct
  split
  · exact S.rep_normal.comp (A.normalMapHom _ (Interval.Emb.isPreserving_shift _ _ _))
  · exact isNormalMap_comp (φ := fun x => A.map (oddToHalf h₁ h₂) x)
      (π := fun z => (S.right z).unop) (A.map_normal _) S.right_normal

/-- The actions of halves are compatible with translations by the circle and with inclusions. -/
theorem halfAct_map (j' : ℤ) (i : ℤ) (hj : j' = j + 2 * i) (h₁ : 2 * (j : ℝ) - 1 ≤ K.lo)
    (h₂ : K.hi ≤ 2 * (j : ℝ) + 1) (h₁' : 2 * (j' : ℝ) - 1 ≤ L.lo) (h₂' : L.hi ≤ 2 * (j' : ℝ) + 1)
    (f : Interval.Emb K L) (hf : ∀ t, (f t : ℝ) = t + 4 * (i : ℝ)) (x : (A.alg K).Elements) :
    halfAct S j' h₁' h₂' (A.map f x) = halfAct S j h₁ h₂ x := by
  have hcast : (j' : ℝ) = j + 2 * i := by rw [hj]; push_cast; ring
  by_cases h : Even j
  · have h' : Even j' := hj ▸ h.add (even_two_mul i)
    rw [halfAct_of_even S h' h₁' h₂' (evenToHalf h₁' h₂') (fun t => (sub_eq_add_neg _ _).symm),
      ← A.map_comp, halfAct_of_even S h h₁ h₂ _ fun t => ?_]
    show (f t : ℝ) + -(2 * (j' : ℝ)) = _
    rw [hf, hcast]; ring
  · have h' : ¬ Even j' := fun e => h (by
      have := e.sub (even_two_mul i)
      rwa [hj, add_sub_cancel_right] at this)
    rw [halfAct_of_odd S h' h₁' h₂' (oddToHalf h₁' h₂') (fun t => rfl),
      ← A.map_comp, halfAct_of_odd S h h₁ h₂ _ fun t => ?_]
    show 2 * (j' : ℝ) - (f t : ℝ) = _
    rw [hf, hcast]; ring

/-- A representation of the algebra of `J` that is the action of the halves on their pieces. -/
structure IsCompatible (J : Interval)
    (π : (A.alg J).Elements →⋆ₐ[ℂ] (S.space →L[ℂ] S.space)) : Prop where
  /-- It is normal. -/
  normal : IsNormalMap fun x => π x
  /-- Its restriction to a piece inside a half. -/
  map_half : ∀ (K : Interval) (j : ℤ) (h₁ : 2 * (j : ℝ) - 1 ≤ K.lo)
    (h₂ : K.hi ≤ 2 * (j : ℝ) + 1) (f : Interval.Emb K J),
    (∀ t, (f t : ℝ) = t) → ∀ x, π (A.map f x) = halfAct S j h₁ h₂ x

variable {S}

/-- An embedding that fixes the coordinate is increasing. -/
theorem isPreserving_of_forall_eq {f : Interval.Emb J K} (hf : ∀ t, (f t : ℝ) = t) :
    f.IsPreserving := fun a b hab => by
  show (f a : ℝ) < f b
  rw [hf, hf]; exact hab

/-- A subinterval lies between the ends. -/
theorem bounds_of_forall_eq {f : Interval.Emb J K} (hf : ∀ t, (f t : ℝ) = t) :
    K.lo ≤ J.lo ∧ J.hi ≤ K.hi := by
  have h₁ := (f ⟨J.lo, J.lo_mem⟩).2.1
  have h₂ := (f ⟨J.hi, J.hi_mem⟩).2.2
  rw [hf] at h₁ h₂
  exact ⟨h₁, h₂⟩

/-- The restriction of a compatible representation is compatible. -/
theorem IsCompatible.restrict {π : (A.alg K).Elements →⋆ₐ[ℂ] (S.space →L[ℂ] S.space)}
    (hπ : IsCompatible S K π) (f : Interval.Emb J K) (hf : ∀ t, (f t : ℝ) = t) :
    IsCompatible S J (π.comp (A.mapHom f (isPreserving_of_forall_eq hf))) :=
  ⟨hπ.normal.comp (A.normalMapHom f (isPreserving_of_forall_eq hf)), fun L j h₁ h₂ g hg x => by
    show π (A.map f (A.map g x)) = _
    rw [← A.map_comp]
    exact hπ.map_half L j h₁ h₂ _ (fun t => (hf _).trans (hg t)) x⟩

/-- Compatible representations of an interval are equal. -/
theorem IsCompatible.eq (hA : A.IsConformal)
    {π π' : (A.alg J).Elements →⋆ₐ[ℂ] (S.space →L[ℂ] S.space)}
    (h : IsCompatible S J π) (h' : IsCompatible S J π') : π = π' := by
  suffices key : ∀ (f : Interval.Emb J J), (∀ t, (f t : ℝ) = t) →
      ∀ x, π (A.map f x) = π' (A.map f x) by
    refine StarAlgHom.ext fun x => ?_
    have := key (Interval.Emb.id J) (fun _ => rfl) x
    rwa [A.map_id] at this
  refine induction_halves J (P := fun K => ∀ (f : Interval.Emb K J), (∀ t, (f t : ℝ) = t) →
    ∀ x, π (A.map f x) = π' (A.map f x)) (fun K j _ _ h₁ h₂ f hf x => ?_)
    fun K m h₁ h₂ _ _ hl hr f hf x => ?_
  · rw [h.map_half K j h₁ h₂ f hf, h'.map_half K j h₁ h₂ f hf]
  · have hfp := isPreserving_of_forall_eq hf
    refine congrFun (congrArg DFunLike.coe (hA.rep_ext
      (Interval.Emb.incl (I := K.initial h₁) (J := K) (le_refl K.lo) h₂.le)
      (Interval.Emb.incl (I := K.final h₂) (J := K) h₁.le (le_refl K.hi)) ?_
      (π.comp (A.mapHom f hfp)) (π'.comp (A.mapHom f hfp)) (h.normal.comp (A.normalMapHom f hfp))
      (h'.normal.comp (A.normalMapHom f hfp)) (fun y => ?_) fun y => ?_)) x
    · rw [range_eq_Icc_of_forall_eq _ (fun _ => rfl), range_eq_Icc_of_forall_eq _ (fun _ => rfl)]
      exact Icc_union_Icc_eq_Icc h₁.le h₂.le
    · show π (A.map f (A.map _ y)) = π' (A.map f (A.map _ y))
      rw [← A.map_comp]
      exact hl _ (fun t => hf _) y
    · show π (A.map f (A.map _ y)) = π' (A.map f (A.map _ y))
      rw [← A.map_comp]
      exact hr _ (fun t => hf _) y

/-- Operators commuting with a compatible representation on the pieces inside halves commute
with all of it. -/
theorem IsCompatible.commute_of_halves (hA : A.IsConformal)
    {π : (A.alg J).Elements →⋆ₐ[ℂ] (S.space →L[ℂ] S.space)} (h : IsCompatible S J π)
    {T : Set (S.space →L[ℂ] S.space)} (hT : ∀ t ∈ T, star t ∈ T)
    (hc : ∀ (K : Interval) (j : ℤ) (h₁ : 2 * (j : ℝ) - 1 ≤ K.lo)
      (h₂ : K.hi ≤ 2 * (j : ℝ) + 1), J.lo ≤ K.lo → K.hi ≤ J.hi →
        ∀ x, ∀ t ∈ T, Commute t (halfAct S j h₁ h₂ x))
    (x : (A.alg J).Elements) : ∀ t ∈ T, Commute t (π x) := by
  suffices key : ∀ (f : Interval.Emb J J), (∀ t, (f t : ℝ) = t) →
      ∀ x, ∀ t ∈ T, Commute t (π (A.map f x)) by
    intro t ht
    have := key (Interval.Emb.id J) (fun _ => rfl) x t ht
    rwa [A.map_id] at this
  refine induction_halves J (P := fun K => ∀ (f : Interval.Emb K J), (∀ t, (f t : ℝ) = t) →
    ∀ x, ∀ t ∈ T, Commute t (π (A.map f x))) (fun K j hl hr h₁ h₂ f hf x t ht => ?_)
    fun K m h₁ h₂ _ _ hl hr f hf x t ht => ?_
  · rw [h.map_half K j h₁ h₂ f hf]
    exact hc K j h₁ h₂ hl hr x t ht
  · have hfp := isPreserving_of_forall_eq hf
    refine hA.commute_of_pieces
      (Interval.Emb.incl (I := K.initial h₁) (J := K) (le_refl K.lo) h₂.le)
      (Interval.Emb.incl (I := K.final h₂) (J := K) h₁.le (le_refl K.hi)) ?_
      (π.comp (A.mapHom f hfp)) (h.normal.comp (A.normalMapHom f hfp)) hT (fun y s hs => ?_)
      (fun y s hs => ?_) x t ht
    · rw [range_eq_Icc_of_forall_eq _ (fun _ => rfl), range_eq_Icc_of_forall_eq _ (fun _ => rfl)]
      exact Icc_union_Icc_eq_Icc h₁.le h₂.le
    · show Commute s (π (A.map f (A.map _ y)))
      rw [← A.map_comp]
      exact hl _ (fun t => hf _) y s hs
    · show Commute s (π (A.map f (A.map _ y)))
      rw [← A.map_comp]
      exact hr _ (fun t => hf _) y s hs

/-- Pieces of halves with disjoint interiors on the circle commute. -/
theorem IsConformal.commute_halfAct (hA : A.IsConformal) {i j : ℤ}
    (h₁ : 2 * (i : ℝ) - 1 ≤ J.lo) (h₂ : J.hi ≤ 2 * (i : ℝ) + 1)
    (h₃ : 2 * (j : ℝ) - 1 ≤ K.lo) (h₄ : K.hi ≤ 2 * (j : ℝ) + 1)
    (hJK : J.hi ≤ K.lo) (hKJ : K.hi ≤ J.lo + 4) (x : (A.alg J).Elements)
    (y : (A.alg K).Elements) : Commute (halfAct S i h₁ h₂ x) (halfAct S j h₃ h₄ y) := by
  have hij : i ≤ j := by
    have : (i : ℝ) < ((j + 1 : ℤ) : ℝ) := by push_cast; linarith [J.lt, K.lt]
    have := Int.cast_lt.1 this
    omega
  have hji : j ≤ i + 2 := by
    have : (j : ℝ) < ((i + 3 : ℤ) : ℝ) := by push_cast; linarith [J.lt, K.lt]
    have := Int.cast_lt.1 this
    omega
  have hsame : (Even i ↔ Even j) → j = i ∨ j = i + 2 := fun h => by
    rcases (show j = i ∨ j = i + 1 ∨ j = i + 2 by omega) with h' | h' | h'
    · exact .inl h'
    · subst h'
      rw [Int.even_add_one] at h
      tauto
    · exact .inr h'
  by_cases hi : Even i <;> by_cases hj : Even j
  · rw [halfAct_of_even S hi h₁ h₂ (evenToHalf h₁ h₂) (fun t => (sub_eq_add_neg _ _).symm),
      halfAct_of_even S hj h₃ h₄ (evenToHalf h₃ h₄) (fun t => (sub_eq_add_neg _ _).symm)]
    refine Commute.map (hA.locality _ _ ?_ x y) S.rep
    rw [show (evenToHalf h₁ h₂).range = Icc (J.lo - 2 * (i : ℝ)) (J.hi - 2 * (i : ℝ)) from ?_,
      show (evenToHalf h₃ h₄).range = Icc (K.lo - 2 * (j : ℝ)) (K.hi - 2 * (j : ℝ)) from ?_,
      interior_Icc, interior_Icc]
    · refine Set.disjoint_left.2 fun t hs hs' => ?_
      obtain h | h := hsame (iff_of_true hi hj) <;>
        (rw [h] at hs'; push_cast at hs'; linarith [hs.1, hs.2, hs'.1, hs'.2])
    · show Set.range (fun t : K.carrier => (t : ℝ) + -(2 * (j : ℝ))) = _
      rw [show (fun t : K.carrier => (t : ℝ) + -(2 * (j : ℝ))) =
        (fun t => t + -(2 * (j : ℝ))) ∘ Subtype.val from rfl, Set.range_comp, Subtype.range_coe]
      simp [Interval.carrier, ← sub_eq_add_neg]
    · show Set.range (fun t : J.carrier => (t : ℝ) + -(2 * (i : ℝ))) = _
      rw [show (fun t : J.carrier => (t : ℝ) + -(2 * (i : ℝ))) =
        (fun t => t + -(2 * (i : ℝ))) ∘ Subtype.val from rfl, Set.range_comp, Subtype.range_coe]
      simp [Interval.carrier, ← sub_eq_add_neg]
  · rw [halfAct_of_even S hi h₁ h₂ (evenToHalf h₁ h₂) (fun t => (sub_eq_add_neg _ _).symm),
      halfAct_of_odd S hj h₃ h₄ (oddToHalf h₃ h₄) (fun t => rfl)]
    exact ContinuousLinearMap.ext fun v => S.rep_right_comm _ _ v
  · rw [halfAct_of_odd S hi h₁ h₂ (oddToHalf h₁ h₂) (fun t => rfl),
      halfAct_of_even S hj h₃ h₄ (evenToHalf h₃ h₄) (fun t => (sub_eq_add_neg _ _).symm)]
    exact (ContinuousLinearMap.ext fun v => S.rep_right_comm _ _ v : Commute _ _).symm
  · rw [halfAct_of_odd S hi h₁ h₂ (oddToHalf h₁ h₂) (fun t => rfl),
      halfAct_of_odd S hj h₃ h₄ (oddToHalf h₃ h₄) (fun t => rfl)]
    refine (Commute.map (show Commute (A.map (oddToHalf h₁ h₂) x) (A.map (oddToHalf h₃ h₄) y) from
      hA.locality _ _ ?_ x y) S.right).unop
    rw [show (oddToHalf h₁ h₂).range = Icc (2 * (i : ℝ) - J.hi) (2 * (i : ℝ) - J.lo) from ?_,
      show (oddToHalf h₃ h₄).range = Icc (2 * (j : ℝ) - K.hi) (2 * (j : ℝ) - K.lo) from ?_,
      interior_Icc, interior_Icc]
    · refine Set.disjoint_left.2 fun t hs hs' => ?_
      obtain h | h := hsame (iff_of_false hi hj) <;>
        (rw [h] at hs'; push_cast at hs'; linarith [hs.1, hs.2, hs'.1, hs'.2])
    · show Set.range (fun t : K.carrier => 2 * (j : ℝ) - t) = _
      rw [show (fun t : K.carrier => 2 * (j : ℝ) - t) =
        (fun t => 2 * (j : ℝ) - t) ∘ Subtype.val from rfl, Set.range_comp, Subtype.range_coe]
      simp [Interval.carrier]
    · show Set.range (fun t : J.carrier => 2 * (i : ℝ) - t) = _
      rw [show (fun t : J.carrier => 2 * (i : ℝ) - t) =
        (fun t => 2 * (i : ℝ) - t) ∘ Subtype.val from rfl, Set.range_comp, Subtype.range_coe]
      simp [Interval.carrier]

/-- Compatible representations of intervals with disjoint interiors on the circle commute. -/
theorem IsCompatible.commute (hA : A.IsConformal)
    {π : (A.alg J).Elements →⋆ₐ[ℂ] (S.space →L[ℂ] S.space)}
    {π' : (A.alg K).Elements →⋆ₐ[ℂ] (S.space →L[ℂ] S.space)}
    (h : IsCompatible S J π) (h' : IsCompatible S K π') (hJK : J.hi ≤ K.lo)
    (hKJ : K.hi ≤ J.lo + 4) (x : (A.alg J).Elements) (y : (A.alg K).Elements) :
    Commute (π x) (π' y) := by
  refine (h.commute_of_halves hA (T := Set.range fun y => π' y) ?_ (fun J₁ i h₁ h₂ hl hr z => ?_)
    x _ ⟨y, rfl⟩).symm
  · rintro _ ⟨w, rfl⟩
    exact ⟨star w, StarHomClass.map_star π' w⟩
  rintro _ ⟨w, rfl⟩
  exact (h'.commute_of_halves hA (T := Set.range fun z => halfAct S i h₁ h₂ z)
    (by rintro _ ⟨z, rfl⟩; exact ⟨star z, StarHomClass.map_star (halfAct S i h₁ h₂) z⟩)
    (fun K₁ j h₃ h₄ hl' hr' u t ht => by
      obtain ⟨z, rfl⟩ := ht
      exact hA.commute_halfAct h₁ h₂ h₃ h₄ (by linarith) (by linarith) z u)
    w _ ⟨z, rfl⟩).symm

variable (S)

/-- The doubles of the vacuum sector axioms, on the standard form `S`. -/
theorem IsConformal.exists_double_rep (hA : A.IsConformal) {m : ℝ} (h₁ : upperHalf.lo < m)
    (h₂ : m < upperHalf.hi) :
    (∃ Φ : (A.alg (upperHalf.final h₂).doubleHi).Elements →⋆ₐ[ℂ] (S.space →L[ℂ] S.space),
      IsNormalMap (fun z => Φ z) ∧
      (∀ x, Φ (A.map (Interval.Emb.incl (I := upperHalf.final h₂)
          (J := (upperHalf.final h₂).doubleHi) (le_refl m)
          (by simp only [Interval.doubleHi, Interval.final]; linarith)) x) =
        S.rep (A.map (Interval.Emb.incl (I := upperHalf.final h₂) (J := upperHalf) h₁.le
          (le_refl upperHalf.hi)) x)) ∧
      ∀ x, Φ (A.map (upperHalf.final h₂).reflectHi x) =
        (S.right (A.map (Interval.Emb.incl (I := upperHalf.final h₂) (J := upperHalf) h₁.le
          (le_refl upperHalf.hi)) x)).unop) ∧
    ∃ Φ : (A.alg (upperHalf.initial h₁).doubleLo).Elements →⋆ₐ[ℂ] (S.space →L[ℂ] S.space),
      IsNormalMap (fun z => Φ z) ∧
      (∀ x, Φ (A.map (Interval.Emb.incl (I := upperHalf.initial h₁)
          (J := (upperHalf.initial h₁).doubleLo)
          (by simp only [Interval.doubleLo, Interval.initial]; linarith) (le_refl m)) x) =
        S.rep (A.map (Interval.Emb.incl (I := upperHalf.initial h₁) (J := upperHalf)
          (le_refl upperHalf.lo) h₂.le) x)) ∧
      ∀ x, Φ (A.map (upperHalf.initial h₁).reflectLo x) =
        (S.right (A.map (Interval.Emb.incl (I := upperHalf.initial h₁) (J := upperHalf)
          (le_refl upperHalf.lo) h₂.le) x)).unop := by
  constructor
  · obtain ⟨S', Φ, hn, hσ, hτ⟩ := hA.vacuumSectorHi upperHalf h₂ h₁
    obtain ⟨U, hU, -, hR, -⟩ := S'.exists_unitary S
    refine ⟨(conjRep (IsNormalMap.range Φ hn) U).comp (IsNormalMap.toRange Φ hn).toStarAlgHom,
      (isNormalMap_conjRep _ U).comp (IsNormalMap.toRange Φ hn), fun x => ?_, fun x => ?_⟩
    · refine ContinuousLinearMap.ext fun v => ?_
      show U (Φ _ (U.symm v)) = _
      rw [hσ, hU, U.apply_symm_apply]
    · refine ContinuousLinearMap.ext fun v => ?_
      show U (Φ _ (U.symm v)) = _
      rw [hτ, hR, U.apply_symm_apply]
  · obtain ⟨S', Φ, hn, hσ, hτ⟩ := hA.vacuumSectorLo upperHalf h₁ h₂
    obtain ⟨U, hU, -, hR, -⟩ := S'.exists_unitary S
    refine ⟨(conjRep (IsNormalMap.range Φ hn) U).comp (IsNormalMap.toRange Φ hn).toStarAlgHom,
      (isNormalMap_conjRep _ U).comp (IsNormalMap.toRange Φ hn), fun x => ?_, fun x => ?_⟩
    · refine ContinuousLinearMap.ext fun v => ?_
      show U (Φ _ (U.symm v)) = _
      rw [hσ, hU, U.apply_symm_apply]
    · refine ContinuousLinearMap.ext fun v => ?_
      show U (Φ _ (U.symm v)) = _
      rw [hτ, hR, U.apply_symm_apply]

/-- An interval inside a window `(2 k - 1, 2 k + 3)` has a compatible representation. -/
theorem IsConformal.exists_compatible_window (hA : A.IsConformal) (k : ℤ)
    (hk₁ : 2 * (k : ℝ) - 1 < J.lo) (hk₂ : J.hi < 2 * (k : ℝ) + 3) :
    ∃ π, IsCompatible S J π := by
  have hlt := J.lt
  have hcases : ∀ (K : Interval) (j : ℤ), 2 * (j : ℝ) - 1 ≤ K.lo → K.hi ≤ 2 * (j : ℝ) + 1 →
      J.lo ≤ K.lo → K.hi ≤ J.hi → j = k ∨ j = k + 1 := by
    intro K j h₁ h₂ h₃ h₄
    have e₁ : (j : ℝ) < ((k + 2 : ℤ) : ℝ) := by push_cast; linarith [K.lt]
    have e₂ : (k : ℝ) < ((j + 1 : ℤ) : ℝ) := by push_cast; linarith [K.lt]
    have := Int.cast_lt.1 e₁
    have := Int.cast_lt.1 e₂
    omega
  by_cases hk : Even k
  · set μ := min (min (J.lo - 2 * (k : ℝ)) (2 * (k : ℝ) + 2 - J.hi)) 0
    have hμ : -1 < μ := lt_min (lt_min (by linarith) (by linarith)) (by norm_num)
    have hμ₁ : μ ≤ J.lo - 2 * (k : ℝ) := (min_le_left _ _).trans (min_le_left _ _)
    have hμ₂ : μ ≤ 2 * (k : ℝ) + 2 - J.hi := (min_le_left _ _).trans (min_le_right _ _)
    have h₁ : upperHalf.lo < μ := hμ
    have h₂ : μ < upperHalf.hi := lt_of_le_of_lt (min_le_right _ _) (by norm_num [upperHalf])
    obtain ⟨Φ, hn, hσ, hτ⟩ := (hA.exists_double_rep S h₁ h₂).1
    let f : Interval.Emb J (upperHalf.final h₂).doubleHi :=
      Interval.Emb.shift (-(2 * (k : ℝ))) (show μ ≤ J.lo + -(2 * (k : ℝ)) by linarith)
        (show J.hi + -(2 * (k : ℝ)) ≤ 2 * 1 - μ by linarith)
    refine ⟨Φ.comp (A.mapHom f (Interval.Emb.isPreserving_shift _ _ _)),
      hn.comp (A.normalMapHom f (Interval.Emb.isPreserving_shift _ _ _)),
      fun K j hj₁ hj₂ g hg x => ?_⟩
    show Φ (A.map f (A.map g x)) = _
    have hgJ := bounds_of_forall_eq hg
    rcases hcases K j hj₁ hj₂ hgJ.1 hgJ.2 with rfl | rfl
    · let e : Interval.Emb K (upperHalf.final h₂) := Interval.Emb.shift (-(2 * (j : ℝ)))
        (show μ ≤ K.lo + -(2 * (j : ℝ)) by linarith [hgJ.1])
        (show K.hi + -(2 * (j : ℝ)) ≤ 1 by linarith)
      rw [A.map_map_eq f g ((Interval.Emb.incl (I := upperHalf.final h₂)
          (J := (upperHalf.final h₂).doubleHi) (le_refl μ)
          (by simp only [Interval.doubleHi, Interval.final]; linarith)).comp e) (fun t => by
        show (g t : ℝ) + -(2 * (j : ℝ)) = (t : ℝ) + -(2 * (j : ℝ))
        rw [hg]), A.map_comp, hσ, ← A.map_comp]
      exact (halfAct_of_even S hk hj₁ hj₂ _ (fun t => (sub_eq_add_neg _ _).symm) x).symm
    · have hk' : ¬ Even (k + 1) := fun h => (Int.even_add_one.1 h) hk
      push_cast at hj₁ hj₂
      let e : Interval.Emb K (upperHalf.final h₂) := Interval.Emb.reflect (2 * (k : ℝ) + 2)
        (show μ ≤ 2 * (k : ℝ) + 2 - K.hi by linarith [hgJ.2])
        (show 2 * (k : ℝ) + 2 - K.lo ≤ 1 by linarith)
      rw [A.map_map_eq f g ((upperHalf.final h₂).reflectHi.comp e) (fun t => by
        show (g t : ℝ) + -(2 * (k : ℝ)) = 2 * 1 - (2 * (k : ℝ) + 2 - (t : ℝ))
        rw [hg]; ring), A.map_comp, hτ, ← A.map_comp]
      refine (halfAct_of_odd S hk' _ _ _ (fun t => ?_) x).symm
      show 2 * (k : ℝ) + 2 - (t : ℝ) = _
      push_cast; ring
  · set μ := max (max (J.hi - (2 * (k : ℝ) + 2)) (2 * (k : ℝ) - J.lo)) 0
    have hμ : μ < 1 := max_lt (max_lt (by linarith) (by linarith)) (by norm_num)
    have hμ₁ : J.hi - (2 * (k : ℝ) + 2) ≤ μ := (le_max_left _ _).trans (le_max_left _ _)
    have hμ₂ : 2 * (k : ℝ) - J.lo ≤ μ := (le_max_right _ _).trans (le_max_left _ _)
    have h₂ : μ < upperHalf.hi := hμ
    have h₁ : upperHalf.lo < μ := lt_of_lt_of_le (by norm_num [upperHalf]) (le_max_right _ _)
    obtain ⟨Φ, hn, hσ, hτ⟩ := (hA.exists_double_rep S h₁ h₂).2
    let f : Interval.Emb J (upperHalf.initial h₁).doubleLo :=
      Interval.Emb.shift (-(2 * (k : ℝ) + 2))
        (show 2 * (-1) - μ ≤ J.lo + -(2 * (k : ℝ) + 2) by linarith)
        (show J.hi + -(2 * (k : ℝ) + 2) ≤ μ by linarith)
    refine ⟨Φ.comp (A.mapHom f (Interval.Emb.isPreserving_shift _ _ _)),
      hn.comp (A.normalMapHom f (Interval.Emb.isPreserving_shift _ _ _)),
      fun K j hj₁ hj₂ g hg x => ?_⟩
    show Φ (A.map f (A.map g x)) = _
    have hgJ := bounds_of_forall_eq hg
    rcases hcases K j hj₁ hj₂ hgJ.1 hgJ.2 with rfl | rfl
    · let e : Interval.Emb K (upperHalf.initial h₁) := Interval.Emb.reflect (2 * (j : ℝ))
        (show -1 ≤ 2 * (j : ℝ) - K.hi by linarith)
        (show 2 * (j : ℝ) - K.lo ≤ μ by linarith [hgJ.1])
      rw [A.map_map_eq f g ((upperHalf.initial h₁).reflectLo.comp e) (fun t => by
        show (g t : ℝ) + -(2 * (j : ℝ) + 2) = 2 * (-1) - (2 * (j : ℝ) - (t : ℝ))
        rw [hg]; ring), A.map_comp, hτ, ← A.map_comp]
      exact (halfAct_of_odd S hk hj₁ hj₂ _ (fun t => rfl) x).symm
    · have hk' : Even (k + 1) := Int.even_add_one.2 hk
      push_cast at hj₁ hj₂
      let e : Interval.Emb K (upperHalf.initial h₁) := Interval.Emb.shift (-(2 * (k : ℝ) + 2))
        (show -1 ≤ K.lo + -(2 * (k : ℝ) + 2) by linarith)
        (show K.hi + -(2 * (k : ℝ) + 2) ≤ μ by linarith [hgJ.2])
      rw [A.map_map_eq f g ((Interval.Emb.incl (I := upperHalf.initial h₁)
          (J := (upperHalf.initial h₁).doubleLo)
          (by simp only [Interval.doubleLo, Interval.initial]; linarith) (le_refl μ)).comp e)
          (fun t => by
        show (g t : ℝ) + -(2 * (k : ℝ) + 2) = (t : ℝ) + -(2 * (k : ℝ) + 2)
        rw [hg]), A.map_comp, hσ, ← A.map_comp]
      refine (halfAct_of_even S hk' _ _ _ (fun t => ?_) x).symm
      show (t : ℝ) + -(2 * (k : ℝ) + 2) = _
      push_cast; ring

/-- An interval shorter than two lies in a window. -/
theorem IsConformal.exists_compatible_short (hA : A.IsConformal) (hJ : J.hi - J.lo < 2) :
    ∃ π, IsCompatible S J π := by
  refine hA.exists_compatible_window S (⌈(J.lo + 1) / 2⌉ - 1) ?_ ?_
  · push_cast
    linarith [Int.ceil_lt_add_one ((J.lo + 1) / 2)]
  · push_cast
    linarith [Int.le_ceil ((J.lo + 1) / 2)]

/-- Every arc has a compatible representation. -/
theorem IsConformal.exists_compatible (hA : A.IsConformal) (hJ : J.hi - J.lo < 4) :
    ∃ π, IsCompatible S J π := by
  have hlt := J.lt
  obtain ⟨ε, hε, hε₁, hε₂⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ (J.hi - J.lo) / 4 ∧
      ε ≤ (4 - (J.hi - J.lo)) / 2 :=
    ⟨min ((J.hi - J.lo) / 4) ((4 - (J.hi - J.lo)) / 2),
      lt_min (by linarith) (by linarith), min_le_left _ _, min_le_right _ _⟩
  set c := (J.lo + J.hi + ε) / 2
  have hc : c = (J.lo + J.hi + ε) / 2 := rfl
  let I₁ : Interval := ⟨J.lo, c + ε / 4, by linarith⟩
  let I₂ : Interval := ⟨c - ε / 4, J.hi + ε, by linarith⟩
  let L : Interval := ⟨J.lo, c - ε / 4, by linarith⟩
  let M : Interval := ⟨c - ε / 4, c + ε / 4, by linarith⟩
  obtain ⟨π₁, hπ₁⟩ := hA.exists_compatible_short S (J := I₁)
    (show c + ε / 4 - J.lo < 2 by linarith)
  obtain ⟨π₂, hπ₂⟩ := hA.exists_compatible_short S (J := I₂)
    (show J.hi + ε - (c - ε / 4) < 2 by linarith)
  let l : Interval.Emb L I₁ := Interval.Emb.incl le_rfl (show c - ε / 4 ≤ c + ε / 4 by linarith)
  let m₁ : Interval.Emb M I₁ := Interval.Emb.incl (show J.lo ≤ c - ε / 4 by linarith) le_rfl
  let m₂ : Interval.Emb M I₂ := Interval.Emb.incl le_rfl (show c + ε / 4 ≤ J.hi + ε by linarith)
  obtain ⟨π, hπn, hπl, hπr⟩ := hA.exists_glue_right (I₁ := I₁) (I₂ := I₂) (K := J) (L := L)
    (M := M) π₁ hπ₁.normal π₂ (show J.lo < c - ε / 4 by linarith)
    (show c - ε / 4 < c + ε / 4 by linarith) rfl (show c + ε / 4 ≤ J.hi by linarith)
    (show J.hi < J.hi + ε by linarith) rfl rfl rfl rfl l (fun _ => rfl) m₁ (fun _ => rfl) m₂
    (fun _ => rfl)
    (fun z => congrFun (congrArg DFunLike.coe
      ((hπ₁.restrict m₁ fun _ => rfl).eq hA (hπ₂.restrict m₂ fun _ => rfl))) z)
    (fun x y => (hπ₁.restrict l fun _ => rfl).commute hA hπ₂ (le_refl (c - ε / 4))
      (show J.hi + ε ≤ J.lo + 4 by linarith) x y)
  let k : Interval.Emb I₁ J := Interval.Emb.incl le_rfl (show c + ε / 4 ≤ J.hi by linarith)
  refine ⟨π, hπn, fun K j h₁ h₂ g hg x => ?_⟩
  have hK := bounds_of_forall_eq hg
  have left : ∀ (K' : Interval) (h₁' : 2 * (j : ℝ) - 1 ≤ K'.lo) (h₂' : K'.hi ≤ 2 * (j : ℝ) + 1)
      (g' : Interval.Emb K' J), (∀ t, (g' t : ℝ) = t) → J.lo ≤ K'.lo → K'.hi ≤ c + ε / 4 →
      ∀ y, π (A.map g' y) = halfAct S j h₁' h₂' y := by
    intro K' h₁' h₂' g' hg' hlo hhi y
    let e : Interval.Emb K' I₁ := Interval.Emb.incl hlo hhi
    rw [A.map_congr (g := k.comp e) (fun t => hg' t) y, A.map_comp, hπl k (fun _ => rfl)]
    exact hπ₁.map_half K' j h₁' h₂' e (fun _ => rfl) y
  have right : ∀ (K' : Interval) (h₁' : 2 * (j : ℝ) - 1 ≤ K'.lo) (h₂' : K'.hi ≤ 2 * (j : ℝ) + 1)
      (g' : Interval.Emb K' J), (∀ t, (g' t : ℝ) = t) → c - ε / 4 ≤ K'.lo → K'.hi ≤ J.hi →
      ∀ y, π (A.map g' y) = halfAct S j h₁' h₂' y := by
    intro K' h₁' h₂' g' hg' hlo hhi y
    let e : Interval.Emb K' I₂ := Interval.Emb.incl hlo (hhi.trans (by show J.hi ≤ J.hi + ε; linarith))
    rw [hπr K' g' e hg' (fun _ => rfl) y]
    exact hπ₂.map_half K' j h₁' h₂' e (fun _ => rfl) y
  rcases le_or_gt K.hi (c + ε / 4) with h | h
  · exact left K h₁ h₂ g hg hK.1 h x
  rcases le_or_gt (c - ε / 4) K.lo with h' | h'
  · exact right K h₁ h₂ g hg h' hK.2 x
  have hm : c - ε / 4 < K.hi := by linarith
  set i₁ : Interval.Emb (K.initial h') K := Interval.Emb.incl (le_refl K.lo) hm.le
  set i₂ : Interval.Emb (K.final hm) K := Interval.Emb.incl h'.le (le_refl K.hi)
  have hgp := isPreserving_of_forall_eq hg
  refine congrFun (congrArg DFunLike.coe (hA.rep_ext i₁ i₂ ?_ (π.comp (A.mapHom g hgp))
    (halfAct S j h₁ h₂) (hπn.comp (A.normalMapHom g hgp)) (isNormalMap_halfAct S h₁ h₂)
    (fun y => ?_) fun y => ?_)) x
  · rw [range_eq_Icc_of_forall_eq _ (fun _ => rfl), range_eq_Icc_of_forall_eq _ (fun _ => rfl)]
    exact Icc_union_Icc_eq_Icc h'.le hm.le
  · show π (A.map g (A.map i₁ y)) = halfAct S j h₁ h₂ (A.map i₁ y)
    have a₁ : 2 * (j : ℝ) - 1 ≤ (K.initial h').lo := h₁
    have a₂ : (K.initial h').hi ≤ 2 * (j : ℝ) + 1 := hm.le.trans h₂
    rw [← A.map_comp, left _ a₁ a₂ _ (fun t => hg _) hK.1
      (show c - ε / 4 ≤ c + ε / 4 by linarith) y]
    exact (halfAct_map S j 0 (by ring) a₁ a₂ h₁ h₂ i₁ (fun t => by simp [i₁, Interval.Emb.incl]) y).symm
  · show π (A.map g (A.map i₂ y)) = halfAct S j h₁ h₂ (A.map i₂ y)
    have a₁ : 2 * (j : ℝ) - 1 ≤ (K.final hm).lo := h₁.trans h'.le
    have a₂ : (K.final hm).hi ≤ 2 * (j : ℝ) + 1 := h₂
    rw [← A.map_comp, right _ a₁ a₂ _ (fun t => hg _) le_rfl hK.2 y]
    exact (halfAct_map S j 0 (by ring) a₁ a₂ h₁ h₂ i₂ (fun t => by simp [i₂, Interval.Emb.incl]) y).symm

/-- The translate by four of a compatible representation is compatible. -/
theorem IsCompatible.translate {π : (A.alg K).Elements →⋆ₐ[ℂ] (S.space →L[ℂ] S.space)}
    (hπ : IsCompatible S K π) (f : Interval.Emb J K) (hf : ∀ t, (f t : ℝ) = t + 4) :
    ∃ π', IsCompatible S J π' ∧ ∀ x, π' x = π (A.map f x) := by
  have hfp : f.IsPreserving := fun a b hab => by
    show (f a : ℝ) < f b
    rw [hf, hf]; linarith [show (a : ℝ) < b from hab]
  refine ⟨π.comp (A.mapHom f hfp), ⟨hπ.normal.comp (A.normalMapHom f hfp),
    fun L j h₁ h₂ g hg x => ?_⟩, fun x => rfl⟩
  show π (A.map f (A.map g x)) = _
  let L' : Interval := ⟨L.lo + 4, L.hi + 4, by linarith [L.lt]⟩
  have hl := (f (g ⟨L.lo, L.lo_mem⟩)).2.1
  have hh := (f (g ⟨L.hi, L.hi_mem⟩)).2.2
  rw [hf, hg] at hl hh
  let s : Interval.Emb L L' := Interval.Emb.shift 4 le_rfl le_rfl
  let e : Interval.Emb L' K := Interval.Emb.incl hl hh
  have a₁ : 2 * ((j + 2 : ℤ) : ℝ) - 1 ≤ L'.lo := by
    show _ ≤ L.lo + 4
    push_cast; linarith
  have a₂ : L'.hi ≤ 2 * ((j + 2 : ℤ) : ℝ) + 1 := by
    show L.hi + 4 ≤ _
    push_cast; linarith
  rw [← A.map_comp, A.map_congr (g := e.comp s) (fun t => by
      show (f (g t) : ℝ) = (t : ℝ) + 4
      rw [hf, hg]) x, A.map_comp, hπ.map_half L' (j + 2) a₁ a₂ e (fun _ => rfl)]
  exact halfAct_map S (j + 2) 1 (by ring) h₁ h₂ a₁ a₂ s
    (fun t => by simp [s, Interval.Emb.shift, Interval.Emb.ofFun]) x

end Construction

/-- **The vacuum representation of a conformal net on the circle exists**, on any standard form of
the algebra of the upper half. -/
theorem IsConformal.exists_vacuum (hA : A.IsConformal)
    (S : StandardForm (A.alg upperHalf).alg) : ∃ C : CircleRep A, C.IsVacuum := by
  choose act hact using fun (J : Interval) (h : J.hi - J.lo < 4) => hA.exists_compatible S h
  let C : CircleRep A :=
    { space := S.space
      act := act
      act_normal := fun J h => (hact J h).normal
      act_incl := fun {J K} hJ hK f hf x => congrFun (congrArg DFunLike.coe
        (((hact K hK).restrict f hf).eq hA (hact J hJ))) x
      act_translate := fun {J K} hJ hK f hf x => by
        obtain ⟨π', hπ', hx⟩ := (hact K hK).translate S f hf
        rw [← hx, hπ'.eq hA (hact J hJ)]
      act_comm := fun {J K} hJ hK h₁ h₂ x y => (hact J hJ).commute hA (hact K hK) h₁ h₂ x y }
  refine ⟨C, S, LinearIsometryEquiv.refl ℂ _, fun x v => ?_, fun x v => ?_⟩
  · have h := (hact upperHalf upperHalf_length).map_half upperHalf 0
      (by norm_num [upperHalf]) (by norm_num [upperHalf]) (Interval.Emb.id _) (fun _ => rfl) x
    rw [A.map_id, halfAct_of_even S Even.zero _ _ (Interval.Emb.id _)
      (fun t => by simp [Interval.Emb.id]) x, A.map_id] at h
    exact congrArg (fun T : S.space →L[ℂ] S.space => T v) h.symm
  · have h := (hact lowerHalf lowerHalf_length).map_half lowerHalf 1
      (by norm_num [lowerHalf]) (by norm_num [lowerHalf]) (Interval.Emb.id _) (fun _ => rfl)
      (A.map toLowerHalf x)
    rw [A.map_id, halfAct_of_odd S (by decide) _ _ (oddToHalf (j := 1)
      (by norm_num [lowerHalf]) (by norm_num [lowerHalf])) (fun t => rfl), ← A.map_comp,
      A.map_congr (g := Interval.Emb.id upperHalf) (fun t => by
        show 2 * ((1 : ℤ) : ℝ) - (2 - (t : ℝ)) = t
        push_cast; ring) x, A.map_id] at h
    exact congrArg (fun T : S.space →L[ℂ] S.space => T v) h.symm

end Net

end ConformalNet
