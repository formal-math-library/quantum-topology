import Canon.Lemmas.ComplementaryLemmas.EquivariantStems.Levels
import Canon.Lemmas.ComplementaryLemmas.EquivariantStems.StemRing

/-!
# Geometric fixed points of stable maps

An equivariant stable map restricts to the fixed points of the involution, which are the points with
vanishing second sequence. The restriction, extended by the identity on the second sequence, is a
stable map of degree `a` if the given one has degree `a + b σ`.
-/

open Topology OnePoint Set

namespace ComplementaryLemmas.EquivariantStems

open BasedMap

variable {g : Bool} {d e f : ℤ × ℤ} {F G : BasedMap Coordinates Coordinates}

/-- The restriction to the fixed points, as a based map of the space of the first sequences. -/
def restrict (F : BasedMap Coordinates Coordinates) : BasedMap (ℕ → ℝ) (ℕ → ℝ) :=
  ⟨fun x => (F (x, 0)).elim ∞ fun e => e.1⟩

/-- The geometric fixed points of a map: the restriction to the fixed points, extended by the
identity on the second sequence. -/
def fixed (F : BasedMap Coordinates Coordinates) : BasedMap Coordinates Coordinates :=
  (restrict F).smash 1

/-- Equivariant maps preserve the fixed points. -/
lemma snd_eq_zero (h : flip * F = F * flip) {x : ℕ → ℝ} {e : Coordinates} (he : F (x, 0) = e) :
    e.2 = 0 := by
  have h1 := congrArg (fun G : BasedMap Coordinates Coordinates => G (x, 0)) h
  simp only [mul_apply, he, extend_coe] at h1
  have h2 : flip (x, 0) = ((x, 0) : Coordinates) := congrArg OnePoint.some (by simp)
  rw [h2, extend_coe, he] at h1
  have h3 := congrArg Prod.snd (coe_injective h1)
  exact self_eq_neg.1 h3.symm

lemma restrict_eq_iff (h : flip * F = F * flip) {x y : ℕ → ℝ} :
    restrict F x = y ↔ F (x, 0) = ((y, 0) : Coordinates) := by
  change (F (x, 0)).elim ∞ (fun e => ((e.1 : ℕ → ℝ) : OnePoint (ℕ → ℝ))) = y ↔ _
  obtain h0 | ⟨e, h0⟩ := F.eq_infty_or (x, 0)
  · simp [h0]
  · rw [h0, OnePoint.elim_some, coe_eq_coe, coe_eq_coe]
    exact ⟨fun h1 => Prod.ext h1 (snd_eq_zero h h0), fun h1 => congrArg Prod.fst h1⟩

lemma restrict_infty {x : ℕ → ℝ} (h : F (x, 0) = ∞) : restrict F x = ∞ := by
  change (F (x, 0)).elim ∞ (fun e => ((e.1 : ℕ → ℝ) : OnePoint (ℕ → ℝ))) = ∞
  rw [h]; rfl

lemma fixed_coe {x y z : ℕ → ℝ} {z' : ℕ → ℝ} (h : F (x, 0) = ((z, z') : Coordinates)) :
    fixed F (x, y) = ((z, y) : Coordinates) := by
  refine smash_apply_coe ?_ rfl
  change (F (x, 0)).elim ∞ (fun e => ((e.1 : ℕ → ℝ) : OnePoint (ℕ → ℝ))) = z
  rw [h]; rfl

lemma fixed_infty {x : ℕ → ℝ} (y : ℕ → ℝ) (h : F (x, 0) = ∞) : fixed F (x, y) = ∞ :=
  smash_apply_left _ _ (restrict_infty h)

lemma fixed_mul (hG : flip * G = G * flip) : fixed (F * G) = fixed F * fixed G := by
  refine BasedMap.ext fun ⟨x, y⟩ => ?_
  obtain h | ⟨⟨z, z'⟩, h⟩ := G.eq_infty_or (x, 0)
  · rw [mul_apply, fixed_infty y h, fixed_infty y (by rw [mul_apply, h]; rfl)]; rfl
  obtain rfl : z' = 0 := snd_eq_zero hG h
  rw [mul_apply, fixed_coe h, extend_coe]
  obtain h' | ⟨⟨u, u'⟩, h'⟩ := F.eq_infty_or (z, 0)
  · rw [fixed_infty y h', fixed_infty y (by rw [mul_apply, h, extend_coe, h'])]
  · rw [fixed_coe h', fixed_coe (z' := u') (by rw [mul_apply, h, extend_coe, h'])]

lemma fixed_one : fixed 1 = 1 := BasedMap.ext fun ⟨_, _⟩ => fixed_coe rfl

lemma fixed_union (h : Disj F G) : fixed (F.union G) = (fixed F).union (fixed G) := by
  refine BasedMap.ext fun ⟨x, y⟩ => ?_
  have key {F G : BasedMap Coordinates Coordinates} (h : F (x, 0) = G (x, 0)) :
      fixed F (x, y) = fixed G (x, y) := by
    obtain h' | ⟨⟨z, z'⟩, h'⟩ := G.eq_infty_or (x, 0)
    · rw [fixed_infty y h', fixed_infty y (h.trans h')]
    · rw [fixed_coe h', fixed_coe (h.trans h')]
  rcases h (x, 0) with h | h
  · rw [union_of_left (fixed_infty y h), key (union_of_left h)]
  · rw [union_of_right (fixed_infty y h), key (union_of_right h)]

lemma isFamily_restrict {T : Type*} [TopologicalSpace T] [T2Space T] [CompactSpace T]
    {H : T → BasedMap Coordinates Coordinates} (hH : IsFamily H)
    (h : ∀ t, flip * H t = H t * flip) :
    IsFamily fun t => restrict (H t) := by
  have e (S : Set Coordinates) : {p : T × (ℕ → ℝ) | restrict (H p.1) p.2 ∈
      ((↑) '' ((fun x : ℕ → ℝ => ((x, 0) : Coordinates)) ⁻¹' S) : Set (OnePoint (ℕ → ℝ)))} =
        (fun p : T × (ℕ → ℝ) => ((p.1, (p.2, 0)) : T × Coordinates)) ⁻¹'
          {p : T × Coordinates | H p.1 p.2 ∈ ((↑) '' S : Set (OnePoint Coordinates))} := by
    ext ⟨t, x⟩
    constructor
    · rintro ⟨y, hy, hy'⟩
      exact ⟨(y, 0), hy, ((restrict_eq_iff (h t)).1 hy'.symm).symm⟩
    · rintro ⟨⟨y, z⟩, hy, hy'⟩
      obtain rfl : z = 0 := snd_eq_zero (h t) hy'.symm
      exact ⟨y, hy, ((restrict_eq_iff (h t)).2 hy'.symm).symm⟩
  rw [isFamily_iff] at hH ⊢
  refine ⟨fun U hU => ?_, fun K hK => ?_⟩
  · have := e (Prod.fst ⁻¹' U)
    rw [preimage_preimage, preimage_id'] at this
    rw [this]
    exact (hH.1 _ (hU.preimage continuous_fst)).preimage (by fun_prop)
  · have := e (K ×ˢ {0})
    rw [(by ext; simp : (fun x : ℕ → ℝ => ((x, 0) : Coordinates)) ⁻¹' (K ×ˢ {0}) = K)] at this
    rw [this]
    have hi : IsClosedEmbedding fun p : T × (ℕ → ℝ) => ((p.1, (p.2, 0)) : T × Coordinates) :=
      Function.LeftInverse.isClosedEmbedding (f := fun p : T × Coordinates => (p.1, p.2.1))
        (fun _ => rfl) (by fun_prop) (by fun_prop)
    exact hi.isCompact_preimage (hH.2 _ (hK.prod isCompact_singleton))

lemma flip_place_false (s : ℝ) : flip * place false s = place false s * flip := rfl

lemma flip_place_true (s : ℝ) : flip * place true s = place true (-s) * flip := by
  refine BasedMap.ext fun e => congrArg OnePoint.some (Prod.ext rfl (funext fun n => ?_))
  cases n <;> rfl

lemma flip_places (l l' : List ℝ) :
    flip * places l l' = places l (l'.map fun s => -s) * flip := by
  induction l with
  | nil =>
    induction l' with
    | nil => simp [places_nil]
    | cons s l' ih =>
      rw [places_cons_right, ← mul_assoc, flip_place_true, mul_assoc, ih, ← mul_assoc,
        List.map_cons, places_cons_right]
  | cons s l ih =>
    rw [places_cons_left, ← mul_assoc, flip_place_false, mul_assoc, ih, ← mul_assoc,
      places_cons_left]

/-- A list in front of a sequence. -/
def append (l : List ℝ) (x : ℕ → ℝ) : ℕ → ℝ := l.foldr (fun s x => cons (s, x)) x

lemma places_apply (l l' : List ℝ) (x y : ℕ → ℝ) :
    places l l' (x, y) = ((append l x, append l' y) : Coordinates) := by
  induction l with
  | nil =>
    induction l' with
    | nil => rw [places_nil]; rfl
    | cons s l' ih => rw [places_cons_right, mul_apply, ih]; rfl
  | cons s l ih => rw [places_cons_left, mul_apply, ih]; rfl

lemma eq_replicate_of_append {l : List ℝ} (h : append l 0 = 0) : l = .replicate l.length 0 := by
  induction l with
  | nil => rfl
  | cons s l ih =>
    have h0 : s = 0 := congrFun h 0
    have h1 : append l 0 = 0 := funext fun n => congrFun h (n + 1)
    rw [List.length_cons, List.replicate_succ, h0, ← ih h1]

lemma append_replicate (q : ℕ) : append (.replicate q 0) 0 = 0 := by
  induction q with
  | zero => rfl
  | succ q ih =>
    rw [List.replicate_succ]
    change cons (0, append _ 0) = 0
    rw [ih]
    exact funext fun n => by cases n <;> rfl

/-- At the points where the first coordinates with sign vanish, an equivariant map of a level only
changes the first coordinates with trivial action. -/
lemma mul_places_replicate {P N : ℕ × ℕ} (h : IsLevel P N F) (hF : flip * F = F * flip)
    {l : List ℝ} (hl : l.length = P.1) :
    (F * places l (.replicate P.2 0) = 0 ∧ fixed F * places l [] = 0) ∨
      ∃ m : List ℝ, m.length = N.1 ∧ F * places l (.replicate P.2 0) = places m (.replicate N.2 0) ∧
        fixed F * places l [] = places m [] := by
  have e (x : ℕ → ℝ) : F (append l x, 0) = (F * places l (.replicate P.2 0)) (x, 0) := by
    rw [mul_apply, places_apply, append_replicate]; rfl
  obtain h0 | ⟨m, m', h1, h2, h3⟩ := IsLevel.mul_places (l := l) (l' := .replicate P.2 0)
    (N := N) (F := F) (by rwa [hl, List.length_replicate])
  · refine Or.inl ⟨h0, BasedMap.ext fun ⟨x, y⟩ => ?_⟩
    rw [mul_apply, places_apply, extend_coe]
    exact fixed_infty _ ((e x).trans (by rw [h0]; rfl))
  · have h4 : append m' 0 = 0 := snd_eq_zero hF ((e 0).trans (by rw [h3, places_apply]))
    have h5 : m' = .replicate N.2 0 := h2 ▸ eq_replicate_of_append h4
    subst h5
    refine Or.inr ⟨m, h1, h3, BasedMap.ext fun ⟨x, y⟩ => ?_⟩
    rw [mul_apply, places_apply, extend_coe, places_apply]
    exact fixed_coe ((e x).trans (by rw [h3, places_apply]))

lemma isLevel_fixed {P N : ℕ × ℕ} (h : IsLevel P N F) (hF : flip * F = F * flip) :
    IsLevel (P.1, 0) (N.1, 0) (fixed F) := fun K => by
  refine ext_places (P.1, 0) fun l l' h1 h2 => ?_
  obtain rfl := List.eq_nil_of_length_eq_zero h2
  have e1 := tail_mul_places K l []
  rw [List.length_nil, h1] at e1
  rw [mul_assoc, e1, ← mul_assoc, mul_assoc (tail _ _)]
  obtain ⟨-, h0⟩ | ⟨m, h3, -, h0⟩ := mul_places_replicate h hF h1
  · rw [h0, mul_def, mul_def, zero_comp, comp_zero]
  · have e2 := tail_mul_places K m []
    rw [List.length_nil, h3] at e2
    rw [h0, e2]

/-- An equivariant map of a level is given by its geometric fixed points after composition with the
inclusion of the points whose first coordinates with sign vanish, a power of the Euler class. -/
lemma mul_zeros {P N : ℕ × ℕ} (h : IsLevel P N F) (hF : flip * F = F * flip) :
    F * places [] (.replicate P.2 0) = places [] (.replicate N.2 0) * fixed F := by
  have comm (l l' : List ℝ) : places [] l' * places l [] = places l l' :=
    BasedMap.ext fun ⟨x, y⟩ => by
      rw [mul_apply, places_apply, extend_coe, places_apply, places_apply]; rfl
  refine ext_places (P.1, 0) fun l l' h1 h2 => ?_
  obtain rfl := List.eq_nil_of_length_eq_zero h2
  rw [mul_assoc, mul_assoc, comm]
  obtain ⟨h3, h0⟩ | ⟨m, h4, h3, h0⟩ := mul_places_replicate h hF h1
  · rw [h0, h3, mul_def, comp_zero]
  · rw [h0, h3, comm]

lemma isStable_fixed {T : Type*} [TopologicalSpace T] [T2Space T] [CompactSpace T]
    {H : T → BasedMap Coordinates Coordinates} (h : IsStable true d H) :
    IsStable g (d.1, 0) fun t => fixed (H t) where
  family := (isFamily_restrict h.family (h.equivariant rfl)).smash isFamily_one
  level := by
    obtain ⟨P, N, hd, hP⟩ := h.level
    exact ⟨(P.1, 0), (N.1, 0), ⟨hd.1, by simp⟩, fun t => isLevel_fixed (hP t) (h.equivariant rfl t)⟩
  equivariant _ t := by
    have e : flip = (1 : BasedMap (ℕ → ℝ) (ℕ → ℝ)).smash (ofFun fun y => -y) := rfl
    rw [e, mul_def, mul_def, fixed, ← smash_comp, ← smash_comp]
    congr 1
    exact (one_mul (restrict (H t))).trans (mul_one (restrict (H t))).symm

lemma fixed_first (k : BasedMap ℝ ℝ) : fixed (first trivDir k) = first trivDir k := by
  refine ext_along trivDir fun s ⟨x, y⟩ => ?_
  obtain h | ⟨u, h⟩ := k.eq_infty_or s
  · rw [first_infty h]
    exact fixed_infty (F := first trivDir k) (x := cons (s, x)) y
      (first_infty (c := trivDir) h (x, 0))
  · rw [first_coe h]
    exact fixed_coe (F := first trivDir k) (x := cons (s, x)) (y := y)
      (first_coe (c := trivDir) h (x, 0))

lemma fixed_reflect_true : fixed (reflect true) = 1 := BasedMap.ext fun ⟨x, y⟩ => by
  have h : reflect true (x, 0) = ((x, 0) : Coordinates) := by
    have h0 : ((x, 0) : Coordinates) = signDir (0, (x, 0)) :=
      Prod.ext rfl (funext fun n => by cases n <;> rfl)
    rw [h0]
    exact first_coe (c := signDir) (k := ofFun fun s => -s) (congrArg OnePoint.some neg_zero) (x, 0)
  exact fixed_coe h

lemma fixed_signs (k : ℤ × ℤ) : fixed (signs k) = signs (k.1, 0) := by
  have h1 : fixed (sgn false k.1) = sgn false k.1 := by
    unfold sgn
    split_ifs
    exacts [fixed_one, fixed_first _]
  have h2 : fixed (sgn true k.2) = 1 := by
    unfold sgn
    split_ifs
    exacts [fixed_one, fixed_reflect_true]
  rw [signs, fixed_mul ((isStable_sgn (g := true) true k.2).equivariant rfl ()), h1, h2, signs,
    sgn_of_even (n := ((k.1, 0) : ℤ × ℤ).2) ⟨0, rfl⟩]

/-- The geometric fixed points of a class of equivariant stable maps. -/
def Stem.fixed : Stem true d → Stem false (d.1, 0) :=
  Quotient.map (fun F => ⟨EquivariantStems.fixed F.1, isStable_fixed F.2⟩) fun _ _ h => by
    obtain ⟨H, hH, h0, h1⟩ := h
    exact ⟨fun t => EquivariantStems.fixed (H t), isStable_fixed hH, congrArg _ h0, congrArg _ h1⟩

namespace Stem

lemma fixed_comp (h : d + e = f) (h' : ((d.1, 0) : ℤ × ℤ) + (e.1, 0) = (f.1, 0)) (x : Stem true d)
    (y : Stem true e) : (comp h x y).fixed = comp h' x.fixed y.fixed := by
  induction x using Stem.ind with | h F hF => ?_
  induction y using Stem.ind with | h G hG => ?_
  exact mk_congr (fixed_mul (hG.equivariant rfl ()))

lemma fixed_one (h : d = 0) : (one true h).fixed = one false (by rw [h]; rfl) :=
  mk_congr EquivariantStems.fixed_one

lemma fixed_cast (h : d = e) (x : Stem true d) : (cast h x).fixed = cast (by rw [h]) x.fixed := by
  subst h; simp

lemma fixed_twist (k : ℤ × ℤ) (x : Stem true d) : (twist k x).fixed = twist (k.1, 0) x.fixed := by
  induction x using Stem.ind with | h F hF => ?_
  refine mk_congr ?_
  change EquivariantStems.fixed (F * signs k) = EquivariantStems.fixed F * signs (k.1, 0)
  rw [fixed_mul ((isStable_signs (g := true) k).equivariant rfl ()), fixed_signs]

lemma fixed_add (x y : Stem true d) : (x + y).fixed = x.fixed + y.fixed := by
  induction x using Stem.ind with | h F hF => ?_
  induction y using Stem.ind with | h G hG => ?_
  refine mk_congr ?_
  change EquivariantStems.fixed (sumAlong pinch₁ pinch₂ F G) =
    sumAlong pinch₁ pinch₂ (EquivariantStems.fixed F) (EquivariantStems.fixed G)
  have h1 : flip * pinch₁ = pinch₁ * flip := (isStable_pinch₁ (g := true)).equivariant rfl ()
  have h2 : flip * pinch₂ = pinch₂ * flip := (isStable_pinch₂ (g := true)).equivariant rfl ()
  have h3 : Disj (F * pinch₁) (G * pinch₂) := pinch_disj'.comp_left F G
  rw [sumAlong, fixed_union h3, fixed_mul h1, fixed_mul h2]
  congr 2
  · exact fixed_first _
  · exact fixed_first _

end Stem

end ComplementaryLemmas.EquivariantStems
