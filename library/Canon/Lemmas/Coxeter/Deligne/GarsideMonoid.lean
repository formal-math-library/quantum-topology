import Canon.Lemmas.Coxeter.Deligne.WeakOrder
import Mathlib.Algebra.Group.Opposite
import Mathlib.Algebra.Group.End
import Mathlib.Algebra.PresentedMonoid.Basic

/-!
# The Garside monoid of a finite Coxeter group

The monoid `G` is presented by the elements of `W`, with `[1] = 1` and `[u] [v] = [u v]` when the
lengths add.  It acts on pairs `(a, r)` in `W × G` by
`[u] (a, r) = (u v, [v⁻¹ a] r)`, `v` the meet of `a` and `u⁻¹ w₀`; applied to `(1, 1)` this gives
the greedy form `(head m, tail m)` of `m = [head m] tail m`, so `m` is determined by `[u] m`.
The inversion of `W` gives an anti-automorphism, so `G` is cancellative on both sides, and the
square of `[w₀]` is central and a multiple of every generator.

* `CoxeterMatrix.GarsideMonoid`, `CoxeterMatrix.garsideSimple`: the monoid and its generators.
* `CoxeterMatrix.greedy`: the action on pairs.
* `CoxeterMatrix.garside_mul_left_cancel`: cancellation.
* `CoxeterMatrix.garsideRev`: the anti-automorphism.
* `CoxeterMatrix.garsideCentral`: the central element.
-/

namespace CoxeterMatrix

variable {B : Type*} (M : CoxeterMatrix B)

/-- The relations of the Garside monoid: the identity is neutral and products with additive
lengths are products in `W`. -/
def garsideRel (x y : FreeMonoid M.Group) : Prop :=
  (x = FreeMonoid.of 1 ∧ y = 1) ∨ ∃ u v : M.Group,
    M.toCoxeterSystem.length (u * v) =
      M.toCoxeterSystem.length u + M.toCoxeterSystem.length v ∧
    x = FreeMonoid.of u * FreeMonoid.of v ∧ y = FreeMonoid.of (u * v)

/-- The Garside monoid. -/
abbrev GarsideMonoid := PresentedMonoid M.garsideRel

/-- The generator of the Garside monoid of an element of `W`. -/
def garsideSimple (u : M.Group) : M.GarsideMonoid := PresentedMonoid.of M.garsideRel u

/-- The generator of the identity is the identity. -/
theorem garsideSimple_one : M.garsideSimple 1 = 1 :=
  PresentedMonoid.mk_eq_mk_of_rel (Or.inl ⟨rfl, rfl⟩)

/-- Generators multiply when the lengths add. -/
theorem garsideSimple_mul {u v : M.Group}
    (h : M.toCoxeterSystem.length (u * v) =
      M.toCoxeterSystem.length u + M.toCoxeterSystem.length v) :
    M.garsideSimple u * M.garsideSimple v = M.garsideSimple (u * v) :=
  (map_mul (PresentedMonoid.mk M.garsideRel) _ _).symm.trans
    (PresentedMonoid.mk_eq_mk_of_rel (Or.inr ⟨u, v, h, rfl, rfl⟩))

/-- The generators generate. -/
theorem garside_induction {p : M.GarsideMonoid → Prop} (one : p 1)
    (mul : ∀ u m, p m → p (M.garsideSimple u * m)) (m : M.GarsideMonoid) : p m :=
  Submonoid.closure_induction_left (motive := fun x _ => p x) one
    (fun _ hx y _ hy => by obtain ⟨u, rfl⟩ := hx; exact mul u y hy)
    (show m ∈ Submonoid.closure (Set.range (PresentedMonoid.of M.garsideRel)) by simp)

/-- A left descent splits off a generator. -/
theorem garsideSimple_of_isLeftDescent {u : M.Group} {s : B}
    (hs : M.toCoxeterSystem.IsLeftDescent u s) :
    M.garsideSimple u = M.garsideSimple (M.simple s) * M.garsideSimple (M.simple s * u) := by
  have h := M.toCoxeterSystem.isLeftDescent_iff.1 hs
  have hl := M.toCoxeterSystem.length_simple s
  rw [M.toCoxeterSystem_simple] at h hl
  have hss : M.simple s * (M.simple s * u) = u := by
    simpa using M.toCoxeterSystem.simple_mul_simple_cancel_left (w := u) s
  rw [M.garsideSimple_mul (by rw [hss]; omega), hss]

/-- An element with a prefix splits. -/
theorem garsideSimple_mul_of_isPrefix {v u : M.Group} (h : M.IsPrefix v u) :
    M.garsideSimple v * M.garsideSimple (v⁻¹ * u) = M.garsideSimple u := by
  rw [M.garsideSimple_mul (by simpa using h.symm), mul_inv_cancel_left]

/-- Prefixes are antisymmetric. -/
theorem IsPrefix.antisymm {u v : M.Group} (h : M.IsPrefix u v) (h' : M.IsPrefix v u) : u = v :=
  IsPrefix.eq_of_length_le M h (by unfold IsPrefix at h'; omega)

variable {M} in
/-- A common prefix can be removed. -/
theorem IsPrefix.inv_mul {v x y : M.Group} (hvx : M.IsPrefix v x) (hxy : M.IsPrefix x y) :
    M.IsPrefix (v⁻¹ * x) (v⁻¹ * y) := by
  have h3 : M.IsPrefix v y := hvx.trans M hxy
  have he : (v⁻¹ * x)⁻¹ * (v⁻¹ * y) = x⁻¹ * y := by group
  unfold IsPrefix at *
  rw [he]
  omega

variable {M} in
/-- A common prefix can be added. -/
theorem IsPrefix.mul {v x y : M.Group} (hvy : M.IsPrefix v y) (h : M.IsPrefix x (v⁻¹ * y)) :
    M.IsPrefix v (v * x) ∧ M.IsPrefix (v * x) y := by
  have he : (v * x)⁻¹ * y = x⁻¹ * (v⁻¹ * y) := by group
  have h1 := M.toCoxeterSystem.length_mul_le v x
  have h2 := M.toCoxeterSystem.length_mul_le (v * x) ((v * x)⁻¹ * y)
  rw [mul_inv_cancel_left] at h2
  unfold IsPrefix at *
  rw [he] at h2 ⊢
  rw [inv_mul_cancel_left]
  omega

variable [Fintype B] [DecidableEq B] [Finite M.Group]

/-- The meet in the weak order. -/
noncomputable def prefixMeet (y z : M.Group) : M.Group := (M.exists_meet y z).choose

/-- The meet is a prefix of the first element. -/
theorem prefixMeet_left (y z : M.Group) : M.IsPrefix (M.prefixMeet y z) y :=
  (M.exists_meet y z).choose_spec.1

/-- The meet is a prefix of the second element. -/
theorem prefixMeet_right (y z : M.Group) : M.IsPrefix (M.prefixMeet y z) z :=
  (M.exists_meet y z).choose_spec.2.1

/-- The meet is the greatest common prefix. -/
theorem isPrefix_prefixMeet {v y z : M.Group} (hy : M.IsPrefix v y) (hz : M.IsPrefix v z) :
    M.IsPrefix v (M.prefixMeet y z) :=
  (M.exists_meet y z).choose_spec.2.2 v hy hz

/-- The step of the greedy form. -/
noncomputable def greedyStep (u : M.Group) : Function.End (M.Group × M.GarsideMonoid) := fun p =>
  (u * M.prefixMeet p.1 (u⁻¹ * M.longest),
    M.garsideSimple ((M.prefixMeet p.1 (u⁻¹ * M.longest))⁻¹ * p.1) * p.2)

/-- The step of the identity is the identity. -/
theorem greedyStep_one : M.greedyStep 1 = 1 := by
  funext p
  obtain ⟨a, r⟩ := p
  have ha : M.prefixMeet a M.longest = a :=
    IsPrefix.antisymm M (M.prefixMeet_left _ _)
      (M.isPrefix_prefixMeet (M.isPrefix_refl a) (M.isPrefix_longest a))
  change M.greedyStep 1 (a, r) = (a, r)
  simp [greedyStep, ha, garsideSimple_one]

/-- The steps multiply when the lengths add. -/
theorem greedyStep_mul {u v : M.Group}
    (h : M.toCoxeterSystem.length (u * v) =
      M.toCoxeterSystem.length u + M.toCoxeterSystem.length v) :
    M.greedyStep u * M.greedyStep v = M.greedyStep (u * v) := by
  funext p
  obtain ⟨a, r⟩ := p
  set c := M.prefixMeet a (v⁻¹ * M.longest)
  have hv : M.IsPrefix v (u⁻¹ * M.longest) := (M.isPrefix_inv_mul_longest_iff u v).2 h
  have he : v⁻¹ * (u⁻¹ * M.longest) = (u * v)⁻¹ * M.longest := by group
  have hq : M.IsPrefix ((u * v)⁻¹ * M.longest) (v⁻¹ * M.longest) := by
    refine (M.isPrefix_inv_mul_longest_iff v _).2 ?_
    have h1 := M.length_inv_mul_longest u
    have h2 := M.length_inv_mul_longest (u * v)
    rw [← he, mul_inv_cancel_left, he]
    omega
  have hvc : M.IsPrefix v (v * c) := M.isPrefix_mul
    ((M.isPrefix_inv_mul_longest_iff v c).1 (M.prefixMeet_right _ _))
  set d := M.prefixMeet (v * c) (u⁻¹ * M.longest)
  set d' := M.prefixMeet a ((u * v)⁻¹ * M.longest)
  have hd'c : M.IsPrefix d' c :=
    M.isPrefix_prefixMeet (M.prefixMeet_left _ _) ((M.prefixMeet_right _ _).trans M hq)
  have hvd : M.IsPrefix v d := M.isPrefix_prefixMeet hvc hv
  have hd : d = v * d' := by
    refine IsPrefix.antisymm M ?_ ?_
    · have h1 : M.IsPrefix (v⁻¹ * d) c := by
        simpa using hvd.inv_mul (M.prefixMeet_left (v * c) (u⁻¹ * M.longest))
      have h2 : M.IsPrefix (v⁻¹ * d) ((u * v)⁻¹ * M.longest) := by
        rw [← he]
        exact hvd.inv_mul (M.prefixMeet_right _ _)
      have h3 : M.IsPrefix (v⁻¹ * d) d' :=
        M.isPrefix_prefixMeet (h1.trans M (M.prefixMeet_left _ _)) h2
      have h4 : M.IsPrefix v (v * d') :=
        (hv.mul (he.symm ▸ M.prefixMeet_right a ((u * v)⁻¹ * M.longest))).1
      simpa using (h4.mul (x := v⁻¹ * d) (by simpa using h3)).2
    · exact M.isPrefix_prefixMeet (hvc.mul (by simpa using hd'c)).2
        (hv.mul (he.symm ▸ M.prefixMeet_right a ((u * v)⁻¹ * M.longest))).2
  have hsplit : M.toCoxeterSystem.length (d'⁻¹ * a) =
      M.toCoxeterSystem.length (d'⁻¹ * c) + M.toCoxeterSystem.length (c⁻¹ * a) := by
    have h1 := hd'c
    have h2 : M.IsPrefix c a := M.prefixMeet_left _ _
    have h3 : M.IsPrefix d' a := M.prefixMeet_left _ _
    unfold IsPrefix at h1 h2 h3
    omega
  change M.greedyStep u (M.greedyStep v (a, r)) = M.greedyStep (u * v) (a, r)
  change (u * d, M.garsideSimple (d⁻¹ * (v * c)) * (M.garsideSimple (c⁻¹ * a) * r)) =
    (u * v * d', M.garsideSimple (d'⁻¹ * a) * r)
  rw [hd, show (v * d')⁻¹ * (v * c) = d'⁻¹ * c by group, ← mul_assoc u, ← mul_assoc,
    M.garsideSimple_mul (by rw [show d'⁻¹ * c * (c⁻¹ * a) = d'⁻¹ * a by group]; exact hsplit),
    show d'⁻¹ * c * (c⁻¹ * a) = d'⁻¹ * a by group]

/-- The greedy action. -/
noncomputable def greedy : M.GarsideMonoid →* Function.End (M.Group × M.GarsideMonoid) :=
  PresentedMonoid.lift M.greedyStep fun x y h => by
    obtain ⟨rfl, rfl⟩ | ⟨u, v, huv, rfl, rfl⟩ := h
    · simp [M.greedyStep_one]
    · simp [M.greedyStep_mul huv]

/-- The greedy action preserves the product of a pair. -/
theorem greedy_prod (m : M.GarsideMonoid) (p : M.Group × M.GarsideMonoid) :
    M.garsideSimple (M.greedy m p).1 * (M.greedy m p).2 = m * (M.garsideSimple p.1 * p.2) := by
  induction m using M.garside_induction generalizing p with
  | one => simp only [map_one, one_mul]; rfl
  | mul u m ih =>
    rw [map_mul, mul_assoc, ← ih p]
    change M.garsideSimple (M.greedyStep u (M.greedy m p)).1 *
      (M.greedyStep u (M.greedy m p)).2 = _
    obtain ⟨a, r⟩ := M.greedy m p
    set d := M.prefixMeet a (u⁻¹ * M.longest)
    change M.garsideSimple (u * d) * (M.garsideSimple (d⁻¹ * a) * r) =
      M.garsideSimple u * (M.garsideSimple a * r)
    rw [← M.garsideSimple_mul ((M.isPrefix_inv_mul_longest_iff u d).1 (M.prefixMeet_right _ _)),
      mul_assoc, ← mul_assoc (M.garsideSimple d),
      M.garsideSimple_mul_of_isPrefix (M.prefixMeet_left _ _)]

/-- The head of the greedy form. -/
noncomputable def garsideHead (m : M.GarsideMonoid) : M.Group := (M.greedy m (1, 1)).1

/-- The head is a left divisor. -/
theorem garsideSimple_head_mul (m : M.GarsideMonoid) :
    M.garsideSimple (M.garsideHead m) * (M.greedy m (1, 1)).2 = m := by
  simpa [garsideHead, garsideSimple_one] using M.greedy_prod m (1, 1)

/-- The head of a product with a generator. -/
theorem garsideHead_simple_mul (u : M.Group) (m : M.GarsideMonoid) :
    M.garsideHead (M.garsideSimple u * m) =
      u * M.prefixMeet (M.garsideHead m) (u⁻¹ * M.longest) := by
  rw [garsideHead, map_mul]
  rfl

/-- A generator can be cancelled on the left. -/
theorem garsideSimple_mul_left_cancel {u : M.Group} {m m' : M.GarsideMonoid}
    (h : M.garsideSimple u * m = M.garsideSimple u * m') : m = m' := by
  suffices H : ∀ n, n = M.garsideSimple (u⁻¹ * (M.greedy (M.garsideSimple u * n) (1, 1)).1) *
      (M.greedy (M.garsideSimple u * n) (1, 1)).2 by rw [H m, h, ← H m']
  intro n
  rw [map_mul]
  change n = M.garsideSimple (u⁻¹ * (u * _)) * (M.garsideSimple _ * _)
  rw [inv_mul_cancel_left, ← mul_assoc,
    M.garsideSimple_mul_of_isPrefix (M.prefixMeet_left _ _)]
  exact (M.garsideSimple_head_mul n).symm

/-- The Garside monoid is left cancellative. -/
theorem garside_mul_left_cancel {x m m' : M.GarsideMonoid} (h : x * m = x * m') : m = m' := by
  induction x using M.garside_induction generalizing m m' with
  | one => simpa using h
  | mul u x ih => exact ih (M.garsideSimple_mul_left_cancel (by simpa [mul_assoc] using h))

omit [Fintype B] [DecidableEq B] [Finite M.Group] in
/-- The anti-automorphism that inverts the generators. -/
def garsideRev : M.GarsideMonoid →* M.GarsideMonoidᵐᵒᵖ :=
  PresentedMonoid.lift (fun u => MulOpposite.op (M.garsideSimple u⁻¹)) fun x y h => by
    obtain ⟨rfl, rfl⟩ | ⟨u, v, huv, rfl, rfl⟩ := h
    · simp [garsideSimple_one]
    · simp only [map_mul, FreeMonoid.lift_eval_of, ← MulOpposite.op_mul, mul_inv_rev]
      rw [M.garsideSimple_mul]
      simpa [← mul_inv_rev, add_comm] using huv

omit [Fintype B] [DecidableEq B] [Finite M.Group] in
/-- The anti-automorphism on a generator. -/
theorem garsideRev_simple (u : M.Group) :
    (M.garsideRev (M.garsideSimple u)).unop = M.garsideSimple u⁻¹ := rfl

omit [Fintype B] [DecidableEq B] [Finite M.Group] in
/-- The anti-automorphism is an involution. -/
theorem garsideRev_rev (m : M.GarsideMonoid) :
    (M.garsideRev (M.garsideRev m).unop).unop = m := by
  induction m using M.garside_induction with
  | one => simp
  | mul u m ih =>
    rw [map_mul, MulOpposite.unop_mul, map_mul, MulOpposite.unop_mul, ih, garsideRev_simple,
      garsideRev_simple, inv_inv]

/-- The square of the generator of the longest element. -/
noncomputable def garsideCentral : M.GarsideMonoid :=
  M.garsideSimple M.longest * M.garsideSimple M.longest

/-- The conjugate of an element by the longest one has the same length. -/
theorem length_longest_conj (u : M.Group) :
    M.toCoxeterSystem.length (M.longest * u * M.longest) = M.toCoxeterSystem.length u := by
  have h1 := M.length_inv_mul_longest u
  have h2 := M.length_inv_mul_longest (M.longest * u)⁻¹
  rw [inv_inv, M.toCoxeterSystem.length_inv, ← M.toCoxeterSystem.length_inv (M.longest * u)] at h2
  rw [mul_inv_rev, longest_inv] at h2
  omega

/-- The longest generator passes the others. -/
theorem garsideSimple_mul_longest (u : M.Group) :
    M.garsideSimple u * M.garsideSimple M.longest =
      M.garsideSimple M.longest * M.garsideSimple (M.longest * u * M.longest) := by
  have h1 := M.length_inv_mul_longest u
  have h2 := M.length_longest_conj u
  have e : u⁻¹ * M.longest * (M.longest * u * M.longest) = M.longest := by
    have hl : M.longest * M.longest = 1 := by
      conv_lhs => arg 1; rw [← longest_inv]
      exact inv_mul_cancel _
    calc _ = u⁻¹ * (M.longest * M.longest) * u * M.longest := by group
      _ = M.longest := by rw [hl]; simp
  have h3 : M.garsideSimple (u⁻¹ * M.longest) * M.garsideSimple (M.longest * u * M.longest) =
      M.garsideSimple M.longest := by
    rw [M.garsideSimple_mul (by rw [e]; omega), e]
  rw [← h3, ← mul_assoc, M.garsideSimple_mul (by rw [mul_inv_cancel_left]; omega),
    mul_inv_cancel_left]
  rw [h3]

/-- The central element is central. -/
theorem garsideCentral_comm (m : M.GarsideMonoid) :
    M.garsideCentral * m = m * M.garsideCentral := by
  induction m using M.garside_induction with
  | one => simp
  | mul u m ih =>
    have e : M.longest * (M.longest * u * M.longest) * M.longest = u := by
      have hl : M.longest * M.longest = 1 := by
        conv_lhs => arg 1; rw [← longest_inv]
        exact inv_mul_cancel _
      calc _ = (M.longest * M.longest) * u * (M.longest * M.longest) := by group
        _ = u := by rw [hl]; simp
    have hu : M.garsideSimple u * M.garsideCentral = M.garsideCentral * M.garsideSimple u := by
      rw [garsideCentral, ← mul_assoc, M.garsideSimple_mul_longest, mul_assoc,
        M.garsideSimple_mul_longest, e, mul_assoc]
    rw [← mul_assoc, ← hu, mul_assoc, ih, mul_assoc]

/-- The central element is a right multiple of every generator. -/
theorem exists_garsideSimple_mul_eq_central (u : M.Group) :
    ∃ r, M.garsideSimple u * r = M.garsideCentral :=
  ⟨M.garsideSimple (u⁻¹ * M.longest) * M.garsideSimple M.longest, by
    rw [← mul_assoc, M.garsideSimple_mul_of_isPrefix (M.isPrefix_longest u), garsideCentral]⟩

/-- The central element is a left multiple of every generator. -/
theorem exists_mul_garsideSimple_eq_central (u : M.Group) :
    ∃ r, r * M.garsideSimple u = M.garsideCentral := by
  refine ⟨M.garsideSimple M.longest * M.garsideSimple (M.longest * u⁻¹), ?_⟩
  have h1 := M.length_inv_mul_longest u⁻¹
  rw [inv_inv, M.toCoxeterSystem.length_inv, ← M.toCoxeterSystem.length_inv (u * M.longest),
    mul_inv_rev, longest_inv] at h1
  rw [mul_assoc, M.garsideSimple_mul (by rw [inv_mul_cancel_right]; omega), inv_mul_cancel_right,
    garsideCentral]

end CoxeterMatrix
