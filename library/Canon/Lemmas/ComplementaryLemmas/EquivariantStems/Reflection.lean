import Canon.Lemmas.ComplementaryLemmas.EquivariantStems.Homotopy

/-!
# Reflections and the order of coordinates

The reflection of a coordinate does not depend, up to homotopy, on the coordinate, and it is also
homotopic to the exchange of two neighbouring coordinates. It commutes with every stable map up to
homotopy, and a stable map of degree `a + b σ` differs from its suspension by the trivial (or sign)
representation by the `a`-th (or `b`-th) power of the reflection.
-/

open Topology OnePoint Set

namespace ComplementaryLemmas.EquivariantStems

open BasedMap

variable {g : Bool} {d e f : ℤ × ℤ} {F F' G G' : BasedMap Coordinates Coordinates}

/-- A single stable map. -/
abbrev IsStableMap (g : Bool) (d : ℤ × ℤ) (F : BasedMap Coordinates Coordinates) : Prop :=
  IsStable g d fun _ : Unit => F

lemma Htp.mul (h : d + e = f) (hF : Htp g d F F') (hG : Htp g e G G') :
    Htp g f (F * G) (F' * G') := by
  obtain ⟨H, hH, rfl, rfl⟩ := hF
  obtain ⟨K, hK, rfl, rfl⟩ := hG
  exact ⟨fun t => H t * K t, hH.mul h hK, rfl, rfl⟩

lemma IsStable.refl (h : IsStableMap g d F) : Htp g d F F :=
  ⟨fun _ => F, h.reparam (u := fun _ => ()) continuous_const, rfl, rfl⟩

lemma Htp.left (h : Htp g d F G) : IsStableMap g d F := by
  obtain ⟨H, hH, rfl, rfl⟩ := h
  exact hH.reparam continuous_const

lemma Htp.right (h : Htp g d F G) : IsStableMap g d G := h.symm.left

lemma Htp.tail (h : Htp g d F G) (P : ℕ × ℕ) : Htp g d (tail P F) (tail P G) := by
  obtain ⟨H, hH, rfl, rfl⟩ := h
  exact ⟨fun t => EquivariantStems.tail P (H t), hH.tail P, rfl, rfl⟩

/-- Splitting off the first coordinate with trivial action (`false`) or with sign (`true`). -/
def dir : Bool → (ℝ × Coordinates ≃ₜ Coordinates)
  | false => trivDir
  | true => signDir

/-- The unit vector of a direction. -/
def unit : Bool → ℕ × ℕ
  | false => (1, 0)
  | true => (0, 1)

lemma tail_unit (b : Bool) (G : BasedMap Coordinates Coordinates) :
    tail (unit b) G = shift (dir b) G := by
  cases b
  exacts [tail_triv G, tail_sign G]

/-- The component of a level in one of the two directions. -/
def comp (b : Bool) (P : ℕ × ℕ) : ℕ := match b with
  | false => P.1
  | true => P.2

lemma flip_double_sign (p : ℝ × ℝ) (e : Coordinates) :
    flip (double signDir (p, e)) = double signDir (-p, (e.1, -e.2)) := by
  refine congrArg OnePoint.some (Prod.ext rfl (funext fun n => ?_))
  rcases n with _ | _ | n <;> rfl

/-- An odd map of the plane, acting on two coordinates of the same kind, commutes with the
involution. -/
lemma flip_plane (b : Bool) {k : ℝ × ℝ → ℝ × ℝ} (hk : ∀ p, k (-p) = -k p) :
    flip * first (double (dir b)) (ofFun k) = first (double (dir b)) (ofFun k) * flip := by
  cases b
  · have h : flip = shift (double trivDir) flip := by
      rw [shift_double]
      exact flip_eq_shiftTriv.trans (congrArg shiftTriv flip_eq_shiftTriv)
    have h' := first_comm_shift (double trivDir) flip (ofFun k)
    rw [← h] at h'
    exact h'.symm
  · refine ext_along (double signDir) fun p e => ?_
    rw [mul_apply, mul_apply, flip_double_sign]
    change flip.extend (first (double signDir) (ofFun k) (double signDir (p, e))) =
      first (double signDir) (ofFun k) (double signDir (-p, (e.1, -e.2)))
    rw [first_coe (k := ofFun k) rfl, first_coe (k := ofFun k) rfl, extend_coe, flip_double_sign,
      hk]

variable {T : Type*} [TopologicalSpace T] [T2Space T] [CompactSpace T]

lemma isStable_plane (b : Bool) {k : T → ℝ × ℝ → ℝ × ℝ} (h : IsFamily fun t => ofFun (k t))
    (hk : ∀ t p, k t (-p) = -k t p) :
    IsStable g 0 fun t => first (double (dir b)) (ofFun (k t)) where
  family := h.first _
  level := ⟨unit b + unit b, unit b + unit b, ⟨by simp, by simp⟩, fun t K => by
    rw [tail_add, tail_unit, tail_unit, ← shift_double]
    exact first_comm_shift _ K _⟩
  equivariant _ t := flip_plane b (hk t)

/-- The reflection of the first coordinate of one kind. -/
def reflect (b : Bool) : BasedMap Coordinates Coordinates := first (dir b) (ofFun fun s => -s)

/-- The exchange of the first two coordinates of one kind. -/
def exchange (b : Bool) : BasedMap Coordinates Coordinates :=
  first (double (dir b)) (ofFun Prod.swap)

lemma reflect_mul_reflect (b : Bool) : reflect b * reflect b = 1 := by
  rw [reflect, ← map_mul]
  have : (ofFun fun s : ℝ => -s) * (ofFun fun s : ℝ => -s) = 1 :=
    BasedMap.ext fun s => congrArg OnePoint.some (neg_neg s)
  rw [this, map_one]

lemma first_double_fst (c : ℝ × Coordinates ≃ₜ Coordinates) (k : ℝ → ℝ) :
    first (double c) (ofFun fun p => (k p.1, p.2)) = first c (ofFun k) :=
  ext_along (double c) fun p e => by
    rw [first_coe (k := ofFun fun p : ℝ × ℝ => (k p.1, p.2)) rfl, double_apply, double_apply,
      first_coe (k := ofFun k) rfl]

lemma first_double_snd (c : ℝ × Coordinates ≃ₜ Coordinates) (k : ℝ → ℝ) :
    first (double c) (ofFun fun p => (p.1, k p.2)) = shift c (first c (ofFun k)) :=
  ext_along (double c) fun p e => by
    rw [first_coe (k := ofFun fun p : ℝ × ℝ => (p.1, k p.2)) rfl, double_apply, double_apply,
      shift_coe (first_coe (k := ofFun k) rfl e)]

lemma isStable_reflect (b : Bool) : IsStable g 0 fun _ : T => reflect b := by
  have h := isStable_plane (g := g) (T := T) b (k := fun _ p => (-p.1, p.2))
    (isFamily_ofFun_of_leftInverse (g := fun _ p => (-p.1, p.2)) (by fun_prop) (by fun_prop)
      fun _ p => by simp) fun _ p => rfl
  exact (funext fun _ => first_double_fst (dir b) fun s => -s :
    (fun _ : T => first (double (dir b)) (ofFun fun p => (-p.1, p.2))) = fun _ => reflect b) ▸ h

/-- A quarter turn is homotopic to the identity. -/
lemma htp_rotate (b : Bool) :
    Htp g 0 (first (double (dir b)) (ofFun fun p => (p.2, -p.1))) 1 := by
  refine Htp.symm ⟨fun t => first (double (dir b)) (ofFun (rotate t)),
    isStable_plane b isFamily_rotate fun t p => ?_, ?_, ?_⟩
  · refine Prod.ext ?_ ?_ <;> simp [rotate] <;> ring
  · change first (double (dir b)) (ofFun (rotate 0)) = 1
    rw [rotate_zero]
    exact map_one (first (double (dir b)))
  · simp only [funext rotate_one]

lemma htp_exchange_reflect (b : Bool) : Htp g 0 (exchange b * reflect b) 1 := by
  refine (?_ : exchange b * reflect b = _) ▸ htp_rotate b
  rw [reflect, ← first_double_fst, exchange, ← map_mul]
  rfl

lemma htp_tail_reflect_exchange (b : Bool) :
    Htp g 0 (tail (unit b) (reflect b) * exchange b) 1 := by
  refine (?_ : tail (unit b) (reflect b) * exchange b = _) ▸ htp_rotate b
  rw [reflect, tail_unit, ← first_double_snd, exchange, ← map_mul]
  rfl

lemma htp_exchange (b : Bool) : Htp g 0 (exchange b) (reflect b) := by
  have h := (htp_exchange_reflect (g := g) b).mul (add_zero 0) (isStable_reflect (T := Unit) b).refl
  rwa [mul_assoc, reflect_mul_reflect, mul_one, one_mul] at h

lemma htp_tail_unit_reflect (b : Bool) : Htp g 0 (tail (unit b) (reflect b)) (reflect b) := by
  have h1 := ((isStable_reflect (g := g) (T := Unit) b).tail (unit b)).refl.mul (add_zero 0)
    (htp_exchange_reflect b)
  have h2 := (htp_tail_reflect_exchange (g := g) b).mul (add_zero 0)
    (isStable_reflect (T := Unit) b).refl
  rw [mul_one] at h1
  rw [mul_assoc, one_mul] at h2
  exact h1.symm.trans h2

/-- The map that puts `s` in front of the coordinates of one kind. -/
def place (b : Bool) (s : ℝ) : BasedMap Coordinates Coordinates := ofFun fun e => dir b (s, e)

lemma shift_mul_place (b : Bool) (s : ℝ) (G : BasedMap Coordinates Coordinates) :
    shift (dir b) G * place b s = place b s * G := BasedMap.ext fun e => by
  change shift (dir b) G (dir b (s, e)) = (place b s).extend (G e)
  obtain h | ⟨e', h⟩ := G.eq_infty_or e
  · rw [shift_infty h, h]; rfl
  · rw [shift_coe h, h]; rfl

lemma ext_place (b : Bool) (h : ∀ s, F * place b s = G * place b s) : F = G :=
  ext_along (dir b) fun s e => congrArg (fun K : BasedMap Coordinates Coordinates => K e) (h s)

lemma exchange_mul_place (b : Bool) (s : ℝ) :
    exchange b * place b s = shift (dir b) (place b s) := by
  refine ext_along (dir b) fun u e => ?_
  change first (double (dir b)) (ofFun Prod.swap) (double (dir b) ((s, u), e)) = _
  rw [first_coe (k := ofFun Prod.swap) rfl, shift_coe (G := place b s) rfl]
  rfl

lemma shift_not_along (b : Bool) (k : BasedMap ℝ ℝ) (G : BasedMap Coordinates Coordinates) :
    shift (dir !b) (along (dir b) k G) = along (dir b) k (shift (dir !b) G) := by
  cases b
  · exact (along_along splits _ _ _).symm
  · exact along_along splits _ _ _

lemma shift_not_place (b : Bool) (s : ℝ) : shift (dir !b) (place b s) = place b s := by
  cases b
  · refine ext_along signDir fun u e => ?_
    exact shift_coe (c := signDir) (G := place false s) rfl u
  · refine ext_along trivDir fun u e => ?_
    exact shift_coe (c := trivDir) (G := place true s) rfl u

/-- Suspension in one direction, as an endomorphism. -/
def shiftDir (b : Bool) : Monoid.End (BasedMap Coordinates Coordinates) := shift (dir b)

lemma tail_of_shift_not {b : Bool} {G : BasedMap Coordinates Coordinates}
    (h : ∀ p, shiftDir (!b) ((shiftDir b ^ p) G) = (shiftDir b ^ p) G) (P : ℕ × ℕ) :
    tail P G = (shiftDir b ^ comp b P) G := by
  have h' (p q : ℕ) : (shiftDir (!b) ^ q) ((shiftDir b ^ p) G) = (shiftDir b ^ p) G := by
    induction q with
    | zero => rfl
    | succ q ih => rw [pow_succ]; exact (congrArg _ (h p)).trans ih
  cases b
  · change (shiftTriv ^ P.1 * shiftSign ^ P.2) G = _
    rw [(commute_shift.pow_pow _ _).eq]
    exact h' P.1 P.2
  · exact h' P.2 P.1

lemma shift_not_pow {b : Bool} {G : BasedMap Coordinates Coordinates}
    (h : shiftDir (!b) G = G) (p : ℕ) :
    shiftDir (!b) ((shiftDir b ^ p) G) = (shiftDir b ^ p) G := by
  have hc : Commute (shiftDir !b) (shiftDir b) := by
    cases b
    exacts [commute_shift.symm, commute_shift]
  change (shiftDir (!b) * shiftDir b ^ p) G = _
  rw [(hc.pow_right p).eq]
  exact congrArg (shiftDir b ^ p) h

lemma tail_place (b : Bool) (s : ℝ) (P : ℕ × ℕ) :
    tail P (place b s) = (shiftDir b ^ comp b P) (place b s) :=
  tail_of_shift_not (shift_not_pow (shift_not_place b s)) P

lemma tail_reflect (b : Bool) (P : ℕ × ℕ) :
    tail P (reflect b) = (shiftDir b ^ comp b P) (reflect b) := by
  refine tail_of_shift_not (shift_not_pow ?_) P
  refine (shift_not_along b _ 1).trans ?_
  rw [map_one]
  rfl

/-- The map that moves the first coordinate of one kind behind the next `p` ones. -/
def insert (b : Bool) : ℕ → BasedMap Coordinates Coordinates
  | 0 => 1
  | p + 1 => (shiftDir b ^ p) (exchange b) * insert b p

lemma insert_mul_place (b : Bool) (s : ℝ) (p : ℕ) :
    insert b p * place b s = (shiftDir b ^ p) (place b s) := by
  induction p with
  | zero => exact one_mul _
  | succ p ih =>
    rw [insert, mul_assoc, ih, ← map_mul, exchange_mul_place, pow_succ]
    rfl

/-- A stable map carries the insertion of a coordinate behind those on which it acts to such an
insertion. -/
lemma IsLevel.mul_insert {P N : ℕ × ℕ} (h : IsLevel P N F) (b : Bool) :
    F * insert b (comp b P) = insert b (comp b N) * shift (dir b) F := by
  refine ext_place b fun s => ?_
  rw [mul_assoc, insert_mul_place, ← tail_place, h, tail_place, ← insert_mul_place, mul_assoc,
    mul_assoc, shift_mul_place]

lemma shiftDir_pow (b : Bool) (p : ℕ) : ∃ P, ∀ G, (shiftDir b ^ p) G = tail P G := by
  induction p with
  | zero => exact ⟨0, fun G => (tail_zero G).symm⟩
  | succ p ih =>
    obtain ⟨P, hP⟩ := ih
    refine ⟨unit b + P, fun G => ?_⟩
    rw [tail_add, tail_unit, ← hP, pow_succ']
    rfl

lemma htp_shiftDir_pow (b : Bool) {F G : BasedMap Coordinates Coordinates} (h : Htp g d F G)
    (p : ℕ) : Htp g d ((shiftDir b ^ p) F) ((shiftDir b ^ p) G) := by
  obtain ⟨P, hP⟩ := shiftDir_pow b p
  rw [hP, hP]
  exact h.tail P

lemma htp_pow_reflect (b : Bool) (p : ℕ) : Htp g 0 ((shiftDir b ^ p) (reflect b)) (reflect b) := by
  induction p with
  | zero => exact (isStable_reflect (T := Unit) b).refl
  | succ p ih =>
    have h := htp_shiftDir_pow (g := g) b (htp_tail_unit_reflect b) p
    rw [tail_unit] at h
    rw [pow_succ]
    exact h.trans ih

lemma htp_insert (b : Bool) (p : ℕ) : Htp g 0 (insert b p) (reflect b ^ p) := by
  induction p with
  | zero => exact (isStable_one (T := Unit)).refl
  | succ p ih =>
    rw [pow_succ', insert]
    exact ((htp_shiftDir_pow b (htp_exchange b) p).trans (htp_pow_reflect b p)).mul (add_zero 0) ih

/-- The reflection of a coordinate commutes with stable maps. -/
lemma htp_reflect_comm (b : Bool) (h : IsStableMap g d F) :
    Htp g d (F * reflect b) (reflect b * F) := by
  obtain ⟨P, N, -, hP⟩ := h.level
  have h1 := (h.refl.mul (add_zero d) (htp_pow_reflect b (comp b P))).symm
  have h2 := (htp_pow_reflect (g := g) b (comp b N)).mul (zero_add d) h.refl
  rw [← tail_reflect, hP ()] at h1
  rw [← tail_reflect] at h2
  exact h1.trans h2

end ComplementaryLemmas.EquivariantStems
