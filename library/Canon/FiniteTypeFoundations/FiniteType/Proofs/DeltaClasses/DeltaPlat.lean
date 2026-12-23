/-
Cups side by side: which pure braids only change their curls.
-/
import Canon.FiniteTypeFoundations.FiniteType.Proofs.DeltaClasses.DeltaAction

/-!
# Pure braids on cups side by side

The plat of a list of integers is that many cups side by side, with so many curls on their first
legs.  Modulo delta moves a pure braid on a plat in which any two cups cross, with signs and
directions, in total zero times only changes the curls: a strand passes around both legs of a cup
for nothing, and a full twist of the two legs of one cup is two negative curls.

## Main results

* `FiniteTypeFoundations.DeltaTangle.braidAction_plat`: the reduction of pure braids.
-/

open TangleB Autonomous.WordCat
open Canon (BraidGroup BraidWord IsBand bandElement)
open Canon.BraidGroup (σ left right toPerm ofWord pureBraidGroup crossingCount)

noncomputable section

namespace Canon.BraidGroup

open BraidWord

variable {n : ℕ} {κ : Type*} {G : κ → κ → ℤ}

/-- The sum over the crossings of a braid of the sign times a weight of the labels of the two
strands, read at the top. -/
def weightSum (G : κ → κ → ℤ) (β : BraidGroup n) (f : Fin n → κ) : ℤ :=
  crossingLabelSum G (ofWord_surjective β).choose f

variable (hG : ∀ x y, G x y = G y x)
include hG

/-- The sum may be taken on any word. -/
theorem weightSum_ofWord (w : BraidWord n) (f : Fin n → κ) :
    weightSum G (ofWord w) f = crossingLabelSum G w f :=
  crossingLabelSum_eq_of_ofWord_eq hG (ofWord_surjective (ofWord w)).choose_spec f

theorem weightSum_one (f : Fin n → κ) : weightSum G 1 f = 0 :=
  weightSum_ofWord hG [] f

theorem weightSum_mul (β γ : BraidGroup n) (f : Fin n → κ) :
    weightSum G (β * γ) f = weightSum G β f + weightSum G γ (f ∘ toPerm β) := by
  obtain ⟨u, rfl⟩ := ofWord_surjective β
  obtain ⟨v, rfl⟩ := ofWord_surjective γ
  rw [← ofWord_append, weightSum_ofWord hG, weightSum_ofWord hG, weightSum_ofWord hG,
    crossingLabelSum_append]

theorem weightSum_coe_mul (p q : pureBraidGroup n) (f : Fin n → κ) :
    weightSum G ((p * q : pureBraidGroup n) : BraidGroup n) f =
      weightSum G (p : BraidGroup n) f + weightSum G (q : BraidGroup n) f := by
  rw [Subgroup.coe_mul, weightSum_mul hG, show toPerm (p : BraidGroup n) = 1 from p.2,
    Equiv.Perm.coe_one, Function.comp_id]

theorem weightSum_coe_inv (p : pureBraidGroup n) (f : Fin n → κ) :
    weightSum G ((p⁻¹ : pureBraidGroup n) : BraidGroup n) f =
      -weightSum G (p : BraidGroup n) f := by
  have h := weightSum_coe_mul hG p⁻¹ p f
  rw [inv_mul_cancel, Subgroup.coe_one, weightSum_one hG] at h
  omega

/-- A band turns its two strands twice. -/
theorem weightSum_band {a b : Fin n} {g : pureBraidGroup n} (h : IsBand a b g)
    (f : Fin n → κ) : weightSum G (g : BraidGroup n) f = 2 * G (f a) (f b) := by
  obtain ⟨h0, u, rfl, ha, hb⟩ := h.exists_first
  show weightSum G (u * σ ⟨0, h0⟩ ^ 2 * u⁻¹) f = _
  have hsq : weightSum G (σ ⟨0, h0⟩ ^ 2) (f ∘ toPerm u) = 2 * G (f a) (f b) := by
    rw [show σ (n := n) ⟨0, h0⟩ ^ 2 = ofWord [(⟨0, h0⟩, true), (⟨0, h0⟩, true)] by simp [pow_two],
      weightSum_ofWord hG]
    simp only [crossingLabelSum, labelBelow, if_true, one_smul, add_zero, Function.comp_apply,
      Equiv.swap_apply_left, Equiv.swap_apply_right, ha, hb]
    rw [hG (f b)]
    ring
  have h1 := weightSum_mul hG u u⁻¹ f
  rw [mul_inv_cancel, weightSum_one hG] at h1
  rw [weightSum_mul hG (u * σ ⟨0, h0⟩ ^ 2), weightSum_mul hG u, map_mul, toPerm_sq, mul_one, hsq]
  omega

end Canon.BraidGroup

namespace FiniteTypeFoundations

namespace DeltaTangle

theorem curl_cup_of_lt {i j : ℕ} {x : DeltaTangle} (h : i < j) (hj : j ≤ x.top.length) (n : ℤ)
    (s : Bool) : curl i n (cup j s x) = cup j s (curl i n x) := by
  obtain ⟨l', r, hx, hl⟩ : ∃ l r, x.top = l ++ r ∧ l.length = j :=
    ⟨_, _, (List.take_append_drop j x.top).symm, by simp [hj]⟩
  obtain ⟨l, m', e, hi⟩ : ∃ l m', l' = l ++ m' ∧ l.length = i :=
    ⟨l'.take i, l'.drop i, (List.take_append_drop i l').symm, by simp; omega⟩
  match m', e with
  | [], e => subst e; simp at hl; omega
  | t :: m, e =>
    subst e
    have hx' : x.top = l ++ t :: (m ++ r) := by simp [hx]
    have hc : (cup j s x).top = l ++ t :: (m ++ s :: (!s) :: r) := by simp [top_cup hx hl s]
    have p1 : IsPath x.1 [(⟨l ++ t :: m, .cup s, r⟩ : Slab RibbonCat.sig)]
        (l ++ t :: (m ++ s :: (!s) :: r)) :=
      ⟨hx, by simp [IsPath, Slab.tgt, Gen.cod]⟩
    have p2 : IsPath (l ++ t :: (m ++ s :: (!s) :: r))
        (twistSlabs n t l (m ++ s :: (!s) :: r)) (l ++ t :: (m ++ s :: (!s) :: r)) :=
      RibbonCat.isPath_twistSlabs_iff.2 ⟨rfl, fun _ => rfl⟩
    rw [curl_eq hc hi, cup_eq hx hl,
      cup_eq (x := curl i n x) (l := l ++ t :: m) (r := r) (by rw [top_curl]; exact hx) hl,
      curl_eq hx' hi, push_push p1 p2, push_push (isPath_curl hx' n) p1]
    exact (push_congr ((isPath_curl hx' n).append p1) (p1.append p2)
      (RibbonCat.ofWord_twist_left n t l m r (.cup s) _ _)).symm

/-- Cups side by side, each with the given number of curls on its first leg. -/
def plat : List ℤ → DeltaTangle
  | [] => empty
  | t :: ts => curl 0 t (cup 0 true (plat ts))

/-- The signs at the top of a plat. -/
theorem top_plat : ∀ ts : List ℤ, (plat ts).top = ts.flatMap fun _ => [true, false]
  | [] => rfl
  | t :: ts => by
    rw [plat, top_curl, top_cup (l := []) (r := (plat ts).top) (i := 0) rfl rfl, top_plat ts]
    rfl

theorem length_plat (ts : List ℤ) : (plat ts).top.length = 2 * ts.length := by
  induction ts with
  | nil => rfl
  | cons t ts ih => rw [plat, top_curl, length_cup, ih, List.length_cons]; ring

/-- A cup of a plat, taken out. -/
theorem plat_insert (ts ts' : List ℤ) (t : ℤ) :
    plat (ts ++ t :: ts') = curl (2 * ts.length) t (cup (2 * ts.length) true (plat (ts ++ ts'))) := by
  induction ts with
  | nil => rfl
  | cons a ts ih =>
    have hlen : 2 * ts.length ≤ (plat (ts ++ ts')).top.length := by
      rw [length_plat, List.length_append]; omega
    have hlen' : 2 * ts.length < (cup (2 * ts.length) true (plat (ts ++ ts'))).top.length := by
      rw [length_cup]; omega
    rw [List.cons_append, plat, ih, ← curl_cup_zero hlen', curl_comm, ← cup_cup_zero hlen,
      curl_cup_of_lt (x := cup 0 true (plat (ts ++ ts'))) (by omega)
        (by rw [length_cup]; omega)]
    rfl

/-- A full twist of the legs of a cup is two negative curls. -/
theorem cross_sq_cup {i : ℕ} {x : DeltaTangle} (hi : i ≤ x.top.length) (s : Bool) :
    cross i true (cross i true (cup i s x)) = curl i (-2) (cup i s x) := by
  have h := cup_flip hi (!s)
  rw [Bool.not_not, cup_flip hi s] at h
  have hlen : i + 1 < (cup i s x).top.length := by rw [length_cup]; omega
  have hlen' : i + 1 < (curl i 1 (cup i s x)).top.length := by rw [top_curl]; exact hlen
  have hlen'' : i + 1 < (cross i true (cup i s x)).top.length := by rwa [length_cross]
  have e1 : cross i true (curl i 1 (cup i s x)) = curl (i + 1) 1 (cross i true (cup i s x)) := by
    simpa using cross_curl hlen (i + 1) true 1
  rw [e1] at h
  have e2 : curl i 1 (curl (i + 1) 1 (cross i true (cup i s x))) =
      cross i true (curl (i + 1) 1 (curl i 1 (cup i s x))) := by
    rw [← e1]
    have a := cross_curl hlen' i true 1
    rw [Equiv.swap_apply_left] at a
    exact a.symm
  rw [e2, curl_comm, ← curl_cup hi, curl_curl] at h
  have e3 : cross i true (cross i true (curl i (1 + 1) (cup i s x))) =
      curl i (1 + 1) (cross i true (cross i true (cup i s x))) := by
    have a := cross_curl hlen (i + 1) true (1 + 1)
    rw [Equiv.swap_apply_right] at a
    rw [a]
    have b := cross_curl hlen'' i true (1 + 1)
    rwa [Equiv.swap_apply_left] at b
  rw [e3] at h
  conv_rhs => rw [h, curl_curl]
  norm_num [curl_zero]

/-- The slide of a cup from `k` to `i` as a braid. -/
theorem exists_slide {n : ℕ} (y : Level n) {i k : ℕ} (hi : i ≤ n) (hk : k ≤ n) :
    ∃ u : BraidGroup (n + 2),
      (braidAction (n + 2) u ⟨cup k true y.1, by rw [length_cup, y.2]⟩).1 = cup i true y.1 ∧
      ∀ p q : Fin (n + 2), ((p : ℕ) = k ∧ (q : ℕ) = i) ∨ ((p : ℕ) = k + 1 ∧ (q : ℕ) = i + 1) ∨
        (∃ r, (p : ℕ) = (if r < k then r else r + 2) ∧ (q : ℕ) = if r < i then r else r + 2) →
          toPerm u p = q := by
  wlog h : i ≤ k generalizing i k
  · obtain ⟨u, hu, hp⟩ := this hk hi (le_of_not_ge h)
    refine ⟨u⁻¹, ?_, fun p q hpq => ?_⟩
    · rw [map_inv]
      have hu' : braidAction (n + 2) u ⟨cup i true y.1, by rw [length_cup, y.2]⟩ =
          ⟨cup k true y.1, by rw [length_cup, y.2]⟩ := Subtype.ext hu
      rw [← hu', Equiv.Perm.inv_def, Equiv.symm_apply_apply]
    · rw [map_inv, Equiv.Perm.inv_def, Equiv.symm_apply_eq]
      refine (hp q p ?_).symm
      rcases hpq with ⟨a, b⟩ | ⟨a, b⟩ | ⟨r, a, b⟩
      · exact .inl ⟨b, a⟩
      · exact .inr (.inl ⟨b, a⟩)
      · exact .inr (.inr ⟨r, b, a⟩)
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  induction d with
  | zero =>
    refine ⟨1, by simp, fun p q hpq => ?_⟩
    rw [map_one, Equiv.Perm.one_apply]
    rcases hpq with ⟨a, b⟩ | ⟨a, b⟩ | ⟨r, a, b⟩ <;> refine Fin.ext ?_
    · omega
    · omega
    · rw [add_zero] at a
      omega
  | succ d ih =>
    obtain ⟨u, hu, hp⟩ := ih (Nat.le_of_succ_le hk) (Nat.le_add_right i d)
    let a : Fin (n + 2 - 1) := ⟨i + d, by omega⟩
    let b : Fin (n + 2 - 1) := ⟨i + d + 1, by omega⟩
    refine ⟨u * (σ b * σ a), ?_, fun p q hpq => ?_⟩
    · rw [map_mul, Equiv.Perm.mul_apply]
      have e : braidAction (n + 2) (σ b * σ a)
          ⟨cup (i + (d + 1)) true y.1, by rw [length_cup, y.2]⟩ =
          ⟨cup (i + d) true y.1, by rw [length_cup, y.2]⟩ := by
        simp only [map_mul, Equiv.Perm.mul_apply, braidAction, Canon.BraidGroup.lift_σ]
        exact Subtype.ext (cup_right (i := i + d)
          (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (hk.trans y.2.ge)) true)
      rw [e]
      exact hu
    · rw [map_mul, map_mul, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, Canon.BraidGroup.toPerm_σ,
        Canon.BraidGroup.toPerm_σ]
      refine hp _ q ?_
      have hsw : ∀ (j : Fin (n + 2 - 1)) (z : Fin (n + 2)),
          ((Equiv.swap (left j) (right j) z : Fin (n + 2)) : ℕ) =
            Equiv.swap (j : ℕ) ((j : ℕ) + 1) (z : ℕ) := fun j z => by
        simp only [Equiv.swap_apply_def, Fin.ext_iff, left, right]
        split_ifs <;> rfl
      rw [hsw, hsw]
      simp only [a, b, Equiv.swap_apply_def]
      rcases hpq with ⟨x, z⟩ | ⟨x, z⟩ | ⟨r, x, z⟩
      · refine .inl ⟨?_, z⟩
        repeat' split_ifs
        all_goals omega
      · refine .inr (.inl ⟨?_, z⟩)
        repeat' split_ifs
        all_goals omega
      · refine .inr (.inr ⟨r, ?_, z⟩)
        clear z hp hu
        repeat' split_ifs at *
        all_goals omega

/-- Pure braids commute with curls. -/
theorem braidAction_curl {n : ℕ} (β : BraidGroup n) (j : Fin n) (t : ℤ) (x : Level n) :
    (braidAction n β ⟨curl j t x.1, by rw [top_curl]; exact x.2⟩).1 =
      curl (toPerm β j) t (braidAction n β x).1 := by
  have step : ∀ (i : Fin (n - 1)) (p : Bool) (j : Fin n) (z : Level n),
      cross i p (curl j t z.1) = curl (Equiv.swap (left i) (right i) j) t (cross i p z.1) := by
    intro i p j z
    have e : ((Equiv.swap (left i) (right i) j : Fin n) : ℕ) =
        Equiv.swap (i : ℕ) ((i : ℕ) + 1) j := by
      simp only [Equiv.swap_apply_def, Fin.ext_iff, left, right]
      split_ifs <;> rfl
    rw [e]
    conv_lhs => rw [← Equiv.swap_apply_self (i : ℕ) ((i : ℕ) + 1) (j : ℕ)]
    exact cross_curl (by have := z.2; omega) _ p t
  induction β using Canon.BraidGroup.induction_on with
  | one => simp
  | σ_mul i β ih =>
    simp only [map_mul, Equiv.Perm.mul_apply, braidAction, Canon.BraidGroup.lift_σ,
      Canon.BraidGroup.toPerm_σ]
    simp only [braidAction] at ih
    exact (congrArg (cross i true) ih).trans (step i true _ _)
  | inv_σ_mul i β ih =>
    simp only [map_mul, map_inv, Equiv.Perm.mul_apply, braidAction, Canon.BraidGroup.lift_σ,
      Canon.BraidGroup.toPerm_σ, Equiv.swap_inv]
    simp only [braidAction] at ih
    exact (congrArg (cross i false) ih).trans (step i false _ _)

/-- The plat of `N` cups, on `2 * N` strands. -/
def platLevel {N : ℕ} (t : Fin N → ℤ) : Level (2 * N) :=
  ⟨plat (List.ofFn t), by rw [length_plat, List.length_ofFn]⟩

/-- The cup and the leg at a position of a plat. -/
def platLabel {N : ℕ} (p : Fin (2 * N)) : Fin N × Bool :=
  (⟨p / 2, by omega⟩, decide ((p : ℕ) % 2 = 0))

/-- The indicator of an unordered pair of cups. -/
def cupPair {N : ℕ} (a b : Fin N) (c d : Fin N) : ℤ :=
  if s(c, d) = s(a, b) then 1 else 0

/-- The signed crossings of two cups in a pure braid on a plat. -/
def cupCrossings {N : ℕ} (a b : Fin N) (q : pureBraidGroup (2 * N)) : ℤ :=
  Canon.BraidGroup.weightSum (dirWeight (cupPair a b)) (q : BraidGroup (2 * N)) platLabel

theorem cupPair_symm {N : ℕ} (a b c d : Fin N) : cupPair a b c d = cupPair a b d c := by
  rw [cupPair, cupPair, Sym2.eq_swap]

theorem cupCrossings_mul {N : ℕ} (a b : Fin N) (p q : pureBraidGroup (2 * N)) :
    cupCrossings a b (p * q) = cupCrossings a b p + cupCrossings a b q :=
  Canon.BraidGroup.weightSum_coe_mul (dirWeight_symm (cupPair_symm a b)) p q _

theorem cupCrossings_inv {N : ℕ} (a b : Fin N) (p : pureBraidGroup (2 * N)) :
    cupCrossings a b p⁻¹ = -cupCrossings a b p :=
  Canon.BraidGroup.weightSum_coe_inv (dirWeight_symm (cupPair_symm a b)) p _

theorem cupCrossings_band {N : ℕ} (a b : Fin N) {p r : Fin (2 * N)}
    {g : pureBraidGroup (2 * N)} (hg : IsBand p r g) :
    cupCrossings a b g = 2 * dirWeight (cupPair a b) (platLabel p) (platLabel r) :=
  Canon.BraidGroup.weightSum_band (dirWeight_symm (cupPair_symm a b)) hg _

/-- The pure braids that only change the curls of a plat: the different cups cross zero times in
total, and the curls change by the crossings of each cup with itself. -/
def OnlyCurls {N : ℕ} (q : pureBraidGroup (2 * N)) : Prop :=
  (∀ t : Fin N → ℤ, braidAction (2 * N) q (platLevel t) =
      platLevel fun j => t j + cupCrossings j j q) ∧
    ∀ a b : Fin N, a ≠ b → cupCrossings a b q = 0

theorem onlyCurls_one {N : ℕ} : OnlyCurls (1 : pureBraidGroup (2 * N)) := by
  have h0 : ∀ a b : Fin N, cupCrossings a b 1 = 0 := fun a b =>
    Canon.BraidGroup.weightSum_one (dirWeight_symm (cupPair_symm a b)) _
  exact ⟨fun t => by simp [h0], fun a b _ => h0 a b⟩

theorem OnlyCurls.mul {N : ℕ} {p q : pureBraidGroup (2 * N)} (hp : OnlyCurls p)
    (hq : OnlyCurls q) : OnlyCurls (p * q) := by
  refine ⟨fun t => ?_, fun a b hab => by rw [cupCrossings_mul, hp.2 a b hab, hq.2 a b hab, add_zero]⟩
  rw [Subgroup.coe_mul, map_mul, Equiv.Perm.mul_apply, hq.1, hp.1]
  exact congrArg platLevel (funext fun j => by rw [cupCrossings_mul]; ring)

theorem OnlyCurls.inv {N : ℕ} {p : pureBraidGroup (2 * N)} (hp : OnlyCurls p) :
    OnlyCurls p⁻¹ := by
  refine ⟨fun t => ?_, fun a b hab => by rw [cupCrossings_inv, hp.2 a b hab, neg_zero]⟩
  rw [Subgroup.coe_inv, map_inv, Equiv.Perm.inv_def, Equiv.symm_apply_eq, hp.1]
  exact congrArg platLevel (funext fun j => by rw [cupCrossings_inv]; ring)

/-- Whether a pure braid only changes curls depends on its image and its crossings alone. -/
theorem OnlyCurls.of_eq {N : ℕ} {p q : pureBraidGroup (2 * N)} (hp : OnlyCurls p)
    (e : braidAction (2 * N) p = braidAction (2 * N) q)
    (h : ∀ a b, cupCrossings a b p = cupCrossings a b q) : OnlyCurls q :=
  ⟨fun t => by rw [← e, hp.1]; exact congrArg platLevel (funext fun j => by rw [h]),
    fun a b hab => by rw [← h, hp.2 a b hab]⟩

private theorem ofFn_insert {N : ℕ} (t : Fin N → ℤ) (c : Fin N) (d : ℤ) :
    ∃ ts ts', ts.length = (c : ℕ) ∧ List.ofFn t = ts ++ t c :: ts' ∧
      List.ofFn (fun j => if j = c then d else t j) = ts ++ d :: ts' := by
  refine ⟨(List.ofFn t).take c, (List.ofFn t).drop (c + 1), by simp, ?_, ?_⟩
  · conv_lhs => rw [← List.take_append_drop c (List.ofFn t)]
    rw [List.drop_eq_getElem_cons (by simp)]
    simp
  · refine List.ext_getElem? fun i => ?_
    rcases lt_trichotomy i (c : ℕ) with h | h | h
    · rw [List.getElem?_append_left (by simp; omega), List.getElem?_take_of_lt h]
      rw [List.getElem?_ofFn, List.getElem?_ofFn]
      split_ifs with h1 h2
      · exact absurd (congrArg Fin.val h2) h.ne
      all_goals rfl
    · subst h
      simp
    · rw [List.getElem?_append_right (by simp; omega)]
      obtain ⟨e, rfl⟩ : ∃ e, i = (c : ℕ) + 1 + e := ⟨i - (c + 1), by omega⟩
      rw [show (c : ℕ) + 1 + e - ((List.ofFn t).take c).length = e + 1 by simp; omega,
        List.getElem?_cons_succ, List.getElem?_drop, List.getElem?_ofFn, List.getElem?_ofFn]
      split_ifs with h1 h2
      · exact absurd (congrArg Fin.val h2) (by simp only; omega)
      all_goals rfl

/-- The full twist of the two legs of one cup only changes curls. -/
theorem onlyCurls_twist {N : ℕ} (c : Fin N) {p r : Fin (2 * N)} (hp : (p : ℕ) = 2 * c)
    (hr : (r : ℕ) = 2 * c + 1) {g : pureBraidGroup (2 * N)} (hg : IsBand p r g) : OnlyCurls g := by
  have hl : platLabel p = (c, true) ∧ platLabel r = (c, false) := by
    refine ⟨Prod.ext (Fin.ext ?_) ?_, Prod.ext (Fin.ext ?_) ?_⟩ <;> simp [platLabel, hp, hr] <;>
      omega
  have hw : ∀ a b, cupCrossings a b g = if s(c, c) = s(a, b) then -2 else 0 := fun a b => by
    rw [cupCrossings_band a b hg, hl.1, hl.2]
    simp only [dirWeight, cupPair, Bool.true_eq_false, if_false]
    split_ifs <;> rfl
  refine ⟨fun t => ?_, fun a b hab => by
    rw [hw, if_neg fun e => hab ?_]
    rcases Sym2.eq_iff.1 e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl⟩
  have hi : 2 * (c : ℕ) < 2 * N - 1 := by omega
  have e : IsBand p r (bandElement (1 : BraidGroup (2 * N)) ⟨2 * c, hi⟩) := by
    refine ⟨1, _, rfl, ?_⟩
    rw [map_one]
    exact congrArg₂ (fun a b => s(a, b)) (Fin.ext hp.symm) (Fin.ext hr.symm)
  rw [Canon.BraidGroup.map_band_eq_of_delta (respectsDelta_braidAction _) hg e]
  obtain ⟨ts, ts', hlen, et, et'⟩ := ofFn_insert t c (t c + -2)
  refine Subtype.ext ?_
  simp only [bandElement, inv_one, mul_one, one_mul, braidAction, pow_two]
  show cross (2 * (c : ℕ)) true (cross (2 * c) true (plat (List.ofFn t))) =
    plat (List.ofFn fun j => t j + cupCrossings j j g)
  have hd : (fun j => t j + cupCrossings j j g) = fun j => if j = c then t c + -2 else t j := by
    funext j
    rw [hw]
    split_ifs with h1 h2 h2
    · subst h2; rfl
    · exact absurd (Sym2.eq_iff.1 h1) (by simp [Ne.symm h2])
    · subst h2; exact absurd rfl h1
    · simp
  rw [hd, et, et', plat_insert, plat_insert, hlen]
  have hlen' : 2 * (c : ℕ) + 1 < (cup (2 * (c : ℕ)) true (plat (ts ++ ts'))).top.length := by
    have := congrArg List.length et
    simp only [List.length_ofFn, List.length_append, List.length_cons] at this
    rw [length_cup, length_plat, List.length_append]
    omega
  have a := cross_curl hlen' (2 * (c : ℕ) + 1) true (t c)
  rw [Equiv.swap_apply_right] at a
  rw [a]
  have b := cross_curl (x := cross (2 * (c : ℕ)) true (cup (2 * (c : ℕ)) true (plat (ts ++ ts'))))
    (by rwa [length_cross]) (2 * (c : ℕ)) true (t c)
  rw [Equiv.swap_apply_left] at b
  rw [b, cross_sq_cup (by rw [length_plat]; simp only [List.length_append]; omega), curl_curl,
    add_comm]

/-- A strand passing around both legs of a cup does nothing. -/
theorem onlyCurls_around {N : ℕ} (c : Fin N) {p r x : Fin (2 * N)} (hp : (p : ℕ) = 2 * c)
    (hr : (r : ℕ) = 2 * c + 1) (hxp : x ≠ p) (hxr : x ≠ r) {g g' : pureBraidGroup (2 * N)}
    (hg : IsBand p x g) (hg' : IsBand r x g') : OnlyCurls (g * g') := by
  have hxc : (x : ℕ) / 2 ≠ c := by
    simp only [ne_eq, Fin.ext_iff] at hxp hxr
    omega
  have hl : platLabel p = (c, true) ∧ platLabel r = (c, false) := by
    refine ⟨Prod.ext (Fin.ext ?_) ?_, Prod.ext (Fin.ext ?_) ?_⟩ <;> simp [platLabel, hp, hr] <;>
      omega
  have hw : ∀ a b, cupCrossings a b (g * g') = 0 := fun a b => by
    rw [cupCrossings_mul, cupCrossings_band a b hg, cupCrossings_band a b hg', hl.1, hl.2]
    rcases platLabel x with ⟨d, ε⟩
    cases ε <;> simp [dirWeight]
  refine ⟨fun t => ?_, fun a b _ => hw a b⟩
  simp only [hw, add_zero]
  obtain ⟨ts, ts', hlen, et, -⟩ := ofFn_insert t c 0
  -- the plat without the cup
  have hN : (ts ++ ts').length + 1 = N := by
    have := congrArg List.length et
    simp only [List.length_ofFn, List.length_append, List.length_cons] at this ⊢
    omega
  obtain ⟨n, hn⟩ : ∃ n, 2 * N = n + 2 := ⟨2 * N - 2, by omega⟩
  let y : Level n := ⟨plat (ts ++ ts'), by rw [length_plat]; omega⟩
  have key : ∀ {m : ℕ} (hm : m = n + 2) (p r x : Fin m) (g g' : pureBraidGroup m),
      (p : ℕ) = 2 * c → (r : ℕ) = 2 * c + 1 → x ≠ p → x ≠ r → IsBand p x g → IsBand r x g' →
      (h : (cup (2 * (c : ℕ)) true y.1).top.length = m) →
      (braidAction m (g * g' : pureBraidGroup m) ⟨_, h⟩).1 = cup (2 * (c : ℕ)) true y.1 := by
    rintro _ rfl p r x g g' hp hr hxp hxr hg hg' h
    simp only [ne_eq, Fin.ext_iff] at hxp hxr
    obtain ⟨k, hk, hkx⟩ : ∃ k < n, (x : ℕ) = if k < 2 * (c : ℕ) then k else k + 2 := by
      by_cases hx : (x : ℕ) < 2 * c
      · exact ⟨x, by omega, by rw [if_pos hx]⟩
      · exact ⟨x - 2, by omega, by rw [if_neg (by omega)]; omega⟩
    obtain ⟨u, hu, hup⟩ := exists_slide y (i := 2 * (c : ℕ)) (k := k) (by omega) (by omega)
    let a : Fin (n + 2 - 1) := ⟨k, by omega⟩
    let b : Fin (n + 2 - 1) := ⟨k + 1, by omega⟩
    have up : toPerm u (left a) = p := hup _ _ (.inl ⟨rfl, hp⟩)
    have ur : toPerm u (left b) = r := hup _ _ (.inr (.inl ⟨rfl, hr⟩))
    have ux : toPerm u (right b) = x :=
      hup _ _ (.inr (.inr ⟨k, by rw [if_neg (lt_irrefl k)]; rfl, hkx⟩))
    have f1 : IsBand p x (bandElement (u * σ b) a) := by
      refine ⟨_, _, rfl, ?_⟩
      have e1 : Equiv.swap (left b) (right b) (left a) = left a := by
        apply Equiv.swap_apply_of_ne_of_ne <;> simp [a, b, left, right, Fin.ext_iff]; omega
      have e2 : Equiv.swap (left b) (right b) (right a) = right b := by
        rw [show right a = left b from Fin.ext rfl, Equiv.swap_apply_left]
      rw [map_mul, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, Canon.BraidGroup.toPerm_σ, e1, e2,
        up, ux]
    have f2 : IsBand r x (bandElement u b) := ⟨_, _, rfl, by rw [ur, ux]⟩
    rw [Subgroup.coe_mul, map_mul,
      Canon.BraidGroup.map_band_eq_of_delta (respectsDelta_braidAction _) hg f1,
      Canon.BraidGroup.map_band_eq_of_delta (respectsDelta_braidAction _) hg' f2, ← map_mul,
      show ((bandElement (u * σ b) a : pureBraidGroup (n + 2)) : BraidGroup (n + 2)) *
          (bandElement u b : pureBraidGroup (n + 2)) = u * (σ b * σ a * σ a * σ b) * u⁻¹ by
        simp only [bandElement, pow_two]; group,
      map_mul, map_mul, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
    have hback : braidAction (n + 2) u⁻¹ ⟨cup (2 * (c : ℕ)) true y.1, h⟩ =
        ⟨cup k true y.1, by rw [length_cup, y.2]⟩ := by
      rw [map_inv, Equiv.Perm.inv_def, Equiv.symm_apply_eq]
      exact Subtype.ext hu.symm
    have hloop : braidAction (n + 2) (σ b * σ a * σ a * σ b)
        ⟨cup k true y.1, by rw [length_cup, y.2]⟩ = ⟨cup k true y.1, by rw [length_cup, y.2]⟩ := by
      simp only [map_mul, Equiv.Perm.mul_apply, braidAction, Canon.BraidGroup.lift_σ]
      refine Subtype.ext ?_
      show cross (k + 1) true (cross k true (cross k true (cross (k + 1) true (cup k true y.1)))) =
        cup k true y.1
      rw [cup_left (by rw [y.2]; omega), cup_right (by rw [y.2]; omega)]
    rw [hback, hloop, hu]
  have hlev : (cup (2 * (c : ℕ)) true y.1).top.length = 2 * N := by rw [length_cup, y.2]; omega
  have h1 := key hn p r x g g' hp hr hxp hxr hg hg' hlev
  refine Subtype.ext ?_
  have e0 : platLevel t = ⟨curl (p : ℕ) (t c) (cup (2 * (c : ℕ)) true y.1),
      by rw [top_curl]; exact hlev⟩ :=
    Subtype.ext (by
      show plat (List.ofFn t) = _
      rw [et, plat_insert, hlen, hp])
  conv_lhs => rw [e0]
  rw [braidAction_curl _ p (t c) ⟨_, hlev⟩, h1,
    show toPerm ((g * g' : pureBraidGroup (2 * N)) : BraidGroup (2 * N)) = 1 from (g * g').2,
    Equiv.Perm.one_apply]
  exact (congrArg Subtype.val e0).symm

/-- The bands between first legs of cups. -/
def firstLegBands (N : ℕ) : Set (pureBraidGroup (2 * N)) :=
  {g | ∃ p r : Fin (2 * N), (p : ℕ) % 2 = 0 ∧ (r : ℕ) % 2 = 0 ∧ IsBand p r g}

private theorem exists_firstLegs {N : ℕ} (q : pureBraidGroup (2 * N)) :
    ∃ f ∈ Subgroup.closure (firstLegBands N), OnlyCurls (f⁻¹ * q) := by
  have comm := Canon.BraidGroup.commute_map_pure_of_delta (respectsDelta_braidAction (2 * N))
  induction (Canon.closure_bands (2 * N) ▸ Subgroup.mem_top q : q ∈ Subgroup.closure _)
    using Subgroup.closure_induction with
  | one => exact ⟨1, one_mem _, by simpa using onlyCurls_one⟩
  | mul a b _ _ ha hb =>
    obtain ⟨f, hf, hf'⟩ := ha
    obtain ⟨e, he, he'⟩ := hb
    refine ⟨f * e, mul_mem hf he, (hf'.mul he').of_eq ?_ fun x y => ?_⟩
    · simp only [Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_inv, mul_inv_rev]
      rw [mul_assoc, ← mul_assoc (braidAction _ (a : BraidGroup (2 * N))),
        ((comm e a).inv_left.symm).eq]
      simp only [mul_assoc]
      rw [← mul_assoc (braidAction _ (f : BraidGroup (2 * N)))⁻¹,
        ((comm e f).inv_left.inv_right.symm).eq]
      simp only [mul_assoc]
    · simp only [cupCrossings_mul, cupCrossings_inv]
      ring
  | inv a _ ha =>
    obtain ⟨f, hf, hf'⟩ := ha
    refine ⟨f⁻¹, inv_mem hf, hf'.inv.of_eq ?_ fun x y => ?_⟩
    · simp only [Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_inv, mul_inv_rev, inv_inv]
      exact ((comm f a).inv_right).eq.symm
    · simp only [cupCrossings_mul, cupCrossings_inv]
      ring
  | mem g hg =>
    obtain ⟨p, r, hg⟩ := hg
    -- a band from a second leg is the inverse of the band from its first leg
    have slide : ∀ {a x : Fin (2 * N)} {g : pureBraidGroup (2 * N)}, (a : ℕ) % 2 = 1 →
        IsBand a x g → (x : ℕ) / 2 ≠ (a : ℕ) / 2 →
        ∃ (a' : Fin (2 * N)) (g' : pureBraidGroup (2 * N)), (a' : ℕ) = (a : ℕ) - 1 ∧
          IsBand a' x g' ∧ OnlyCurls (g' * g) := by
      intro a x g ha hg hx
      have hne : (⟨(a : ℕ) - 1, by omega⟩ : Fin (2 * N)) ≠ x := by
        intro e; subst e; simp only at hx; omega
      obtain ⟨g', hg'⟩ := Canon.exists_isBand hne
      refine ⟨_, g', rfl, hg', onlyCurls_around ⟨(a : ℕ) / 2, by omega⟩
        (by simp only; omega) (by simp only; omega) hne.symm ?_ hg' hg⟩
      exact fun e => hx (by rw [e])
    by_cases hsame : (p : ℕ) / 2 = (r : ℕ) / 2
    · refine ⟨1, one_mem _, ?_⟩
      rw [inv_one, one_mul]
      have hne := Fin.val_ne_of_ne hg.ne
      by_cases hp : (p : ℕ) % 2 = 0
      · exact onlyCurls_twist ⟨(p : ℕ) / 2, by omega⟩ (by simp only; omega) (by simp only; omega) hg
      · exact onlyCurls_twist ⟨(p : ℕ) / 2, by omega⟩ (by simp only; omega) (by simp only; omega)
          hg.symm
    by_cases hp : (p : ℕ) % 2 = 0 <;> by_cases hr : (r : ℕ) % 2 = 0
    · exact ⟨g, Subgroup.subset_closure ⟨p, r, hp, hr, hg⟩, by simpa using onlyCurls_one⟩
    · obtain ⟨a', g', ha', hg', hK⟩ := slide (by omega) hg.symm hsame
      exact ⟨g'⁻¹, inv_mem (Subgroup.subset_closure ⟨a', p, by omega, hp, hg'⟩), by rwa [inv_inv]⟩
    · obtain ⟨a', g', ha', hg', hK⟩ := slide (by omega) hg (Ne.symm hsame)
      exact ⟨g'⁻¹, inv_mem (Subgroup.subset_closure ⟨a', r, by omega, hr, hg'⟩), by rwa [inv_inv]⟩
    · obtain ⟨a', g', ha', hg', hK⟩ := slide (by omega) hg (Ne.symm hsame)
      obtain ⟨b', g'', hb', hg'', hK'⟩ := slide (by omega) hg'.symm (by rw [ha']; omega)
      refine ⟨g'', Subgroup.subset_closure ⟨b', a', by omega, by omega, hg''⟩,
        (hK.mul hK'.inv).of_eq ?_ fun x y => ?_⟩
      · simp only [Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_inv, mul_inv_rev]
        rw [(comm g' g).eq, mul_assoc, mul_inv_cancel_left, ((comm g g'').inv_right).eq]
      · simp only [cupCrossings_mul, cupCrossings_inv]
        ring

private theorem firstLegs_counts {N : ℕ} {f : pureBraidGroup (2 * N)}
    (hf : f ∈ Subgroup.closure (firstLegBands N)) :
    (∀ p r : Fin (2 * N), p ≠ r → (p : ℕ) % 2 = 1 →
        crossingCount (f : BraidGroup (2 * N)) id s(p, r) = 0) ∧
      ∀ p r : Fin (2 * N), p ≠ r → (p : ℕ) % 2 = 0 → (r : ℕ) % 2 = 0 →
        cupCrossings (platLabel p).1 (platLabel r).1 f =
          crossingCount (f : BraidGroup (2 * N)) id s(p, r) := by
  induction hf using Subgroup.closure_induction with
  | one =>
    have e : ∀ z, crossingCount ((1 : pureBraidGroup (2 * N)) : BraidGroup (2 * N)) id z = 0 :=
      fun z => congrArg Multiplicative.toAdd
        (map_one (Canon.BraidGroup.pureCrossingCount id z))
    refine ⟨fun p r _ _ => e _, fun p r _ _ _ => ?_⟩
    rw [e]
    exact Canon.BraidGroup.weightSum_one (dirWeight_symm (cupPair_symm _ _)) _
  | mul a b _ _ ha hb =>
    refine ⟨fun p r h h' => ?_, fun p r h h' h'' => ?_⟩
    · rw [Canon.BraidGroup.crossingCount_coe_mul, ha.1 p r h h', hb.1 p r h h', add_zero]
    · rw [Canon.BraidGroup.crossingCount_coe_mul, cupCrossings_mul, ha.2 p r h h' h'',
        hb.2 p r h h' h'']
  | inv a _ ha =>
    refine ⟨fun p r h h' => ?_, fun p r h h' h'' => ?_⟩
    · rw [Canon.BraidGroup.crossingCount_coe_inv, ha.1 p r h h', neg_zero]
    · rw [Canon.BraidGroup.crossingCount_coe_inv, cupCrossings_inv, ha.2 p r h h' h'']
  | mem g hg =>
    obtain ⟨a, b, ha, hb, hg⟩ := hg
    refine ⟨fun p r _ h' => ?_, fun p r _ h' h'' => ?_⟩
    · rw [Canon.BraidGroup.crossingCount_band hg, if_neg]
      intro e
      rcases Sym2.eq_iff.1 e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
    · rw [Canon.BraidGroup.crossingCount_band hg, cupCrossings_band _ _ hg]
      have inj : ∀ x y : Fin (2 * N), (x : ℕ) % 2 = 0 → (y : ℕ) % 2 = 0 →
          ((platLabel x).1 = (platLabel y).1 ↔ x = y) := fun x y hx hy => by
        simp only [platLabel, Fin.ext_iff]; omega
      simp only [dirWeight, cupPair, platLabel, ha, hb, decide_true, if_true]
      simp only [platLabel] at inj
      simp only [Sym2.eq_iff, inj a p ha h', inj b r hb h'', inj a r ha h'', inj b p hb h']
      split_ifs <;> rfl

/-- **Modulo delta moves a pure braid on a plat without crossings, counted with signs, between
different cups only changes the curls.** -/
theorem braidAction_plat {N : ℕ} (q : pureBraidGroup (2 * N))
    (h : ∀ a b : Fin N, a ≠ b → cupCrossings a b q = 0) (t : Fin N → ℤ) :
    braidAction (2 * N) q (platLevel t) = platLevel fun j => t j + cupCrossings j j q := by
  obtain ⟨f, hf, hK⟩ := exists_firstLegs q
  obtain ⟨h1, h2⟩ := firstLegs_counts hf
  have hz : ∀ z : Sym2 (Fin (2 * N)), ¬z.IsDiag →
      crossingCount (f : BraidGroup (2 * N)) id z = 0 := by
    intro z hz
    induction z using Sym2.ind with
    | _ p r =>
      have hpr : p ≠ r := by simpa using hz
      by_cases hp : (p : ℕ) % 2 = 0
      · by_cases hr : (r : ℕ) % 2 = 0
        · rw [← h2 p r hpr hp hr]
          have hne : (platLabel p).1 ≠ (platLabel r).1 := by
            simp only [ne_eq, platLabel, Fin.ext_iff]
            have := Fin.val_ne_of_ne hpr
            omega
          have e := hK.2 _ _ hne
          rw [cupCrossings_mul, cupCrossings_inv, h _ _ hne] at e
          omega
        · rw [Sym2.eq_swap, h1 r p hpr.symm (by omega)]
      · exact h1 p r hpr (by omega)
  have hA := Canon.BraidGroup.map_eq_one_of_crossingCount_eq_zero (respectsDelta_braidAction _) f hz
  have hd : ∀ j, cupCrossings j j f = 0 := by
    intro j
    clear h1 h2 hz hA hK
    induction hf using Subgroup.closure_induction with
    | one => exact Canon.BraidGroup.weightSum_one (dirWeight_symm (cupPair_symm _ _)) _
    | mul a b _ _ ha hb => rw [cupCrossings_mul, ha, hb, add_zero]
    | inv a _ ha => rw [cupCrossings_inv, ha, neg_zero]
    | mem g hg =>
      obtain ⟨a, b, ha, hb, hg⟩ := hg
      rw [cupCrossings_band _ _ hg]
      have hne := Fin.val_ne_of_ne hg.ne
      have : ¬(s((platLabel a).1, (platLabel b).1) = s(j, j)) := by
        simp only [Sym2.eq_iff, platLabel, Fin.ext_iff]
        omega
      simp [dirWeight, cupPair, this]
  have := hK.1 t
  simp only [Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_inv, hA, inv_one, one_mul,
    cupCrossings_mul, cupCrossings_inv, hd, neg_zero, zero_add] at this
  exact this

end DeltaTangle

end FiniteTypeFoundations

end
