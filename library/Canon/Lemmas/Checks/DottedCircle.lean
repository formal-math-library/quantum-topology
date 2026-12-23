/-
Dotted circles in the dotted Temperley–Lieb category over rings in which two is no unit.
-/
import Canon.Lemmas.FoamCategories.Kirby.DottedTLLift
import Canon.Lemmas.FoamCategories.Kirby.PolValues

/-!
# Dotted circles

In the dotted Temperley–Lieb category twice a circle with a dot is zero. The circle itself vanishes
when two is a unit of the ground ring and in no other case. The category acts on the vectors of its
polynomial representation that the sum of all dots carries to even vectors; there a cap that leaves
no strand has a second value, the coefficient of the state with all strands dotted, modulo two.

## Main results

* `Checks.DottedCircle.dotted_circle_eq_zero_iff`: a dotted circle is zero exactly when two is a
  unit.
-/

noncomputable section

namespace Checks.DottedCircle

open CategoryTheory FoamCat FoamCat.DottedTL

variable (k : Type) [CommRing k]

/-- The vectors of the polynomial representation on `n` strands. -/
abbrev Vec (n : ℕ) : Type := (pol k).obj (obj k n)

/-- The even numbers of the ground ring. -/
def evens : Submodule k k := Submodule.span k {2}

/-- The even vectors on `n` strands. -/
def doubled (n : ℕ) : Submodule k (Vec k n) := LinearMap.range (LinearMap.lsmul k (Vec k n) 2)

/-- The sum of the dots on `n` strands. -/
def dots : ∀ n, Vec k n →ₗ[k] Vec k n
  | 0 => 0
  | n + 1 =>
    let part (b : Bool) : (Bool → Vec k n) →ₗ[k] Vec k n := LinearMap.proj b
    LinearMap.pi fun b => dots n ∘ₗ part b + if b then part false else 0

/-- The coefficient of the state with all strands dotted. -/
def top (n : ℕ) : Vec k n →ₗ[k] k := LinearMap.proj (fun _ => true) ∘ₗ flat n

variable {k}

/-- The sum of the dots by the state of the first strand. -/
theorem slice_dots {n : ℕ} (f : Vec k (n + 1)) (b : Bool) :
    slice (dots k (n + 1) f) b = dots k n (slice f b) + if b then slice f false else 0 := by
  cases b <;> rfl

/-- One more strand. -/
theorem top_succ {n : ℕ} (f : Vec k (n + 1)) : top k (n + 1) f = top k n (slice f true) := rfl

/-- A vector is even when its two parts are. -/
theorem mem_doubled_succ {n : ℕ} {f : Vec k (n + 1)} (h : ∀ b, slice f b ∈ doubled k n) :
    f ∈ doubled k (n + 1) := by
  choose u hu using h
  exact ⟨(u : Bool → Vec k n), slice_ext hu⟩

/-- The sum of the dots commutes with a generator up to even vectors. -/
theorem dots_gen_sub_mem (g : DottedTLGen) : ∀ (a b : ℕ) {n m : ℕ} (hn : a + g.dom + b = n)
    (hm : a + g.cod + b = m) (f : Vec k n),
    dots k m ((pol k).map (gen g a b hn hm) f) - (pol k).map (gen g a b hn hm) (dots k n f) ∈
      doubled k m
  | a + 1, b, n, m, hn, hm, f => by
    obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨a + g.dom + b, by omega⟩
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨a + g.cod + b, by omega⟩
    refine mem_doubled_succ fun s => ?_
    have h₁ : a + g.dom + b = n := by omega
    have h₂ : a + g.cod + b = m := by omega
    convert dots_gen_sub_mem g a b h₁ h₂ (slice f s) using 1
    have e : ∀ x y : Vec k (m + 1), slice (x - y) s = slice x s - slice y s := fun _ _ => rfl
    simp only [e, slice_dots, slice_gen_succ g a b h₁ h₂, map_add]
    cases s
    · simp
    · simp
  | 0, b, n, m, hn, hm, f => by
    have e : ∀ {l : ℕ} (x y : Vec k (l + 1)) (s : Bool), slice (x - y) s = slice x s - slice y s :=
      fun _ _ _ => rfl
    have e' : ∀ {l : ℕ} (x y : Vec k (l + 1)) (s : Bool), slice (x + y) s = slice x s + slice y s :=
      fun _ _ _ => rfl
    rcases g with u | _ | _
    · cases u
      obtain rfl : n = b + 1 := by simp [DottedTLGen.dom] at hn; omega
      obtain rfl : m = b + 1 := by simp [DottedTLGen.cod] at hm; omega
      refine mem_doubled_succ fun s => ?_
      cases s <;> simp [e, slice_dots, slice_dot_zero]
    · obtain rfl : n = b := by simp [DottedTLGen.dom] at hn; omega
      obtain rfl : m = n + 1 + 1 := by simp [DottedTLGen.cod] at hm; omega
      refine mem_doubled_succ fun s => mem_doubled_succ fun t => ?_
      cases s <;> cases t <;> simp [e, e', slice_dots, slice_cup_zero]
      exact ⟨f, two_smul k f⟩
    · obtain rfl : m = b := by simp [DottedTLGen.cod] at hm; omega
      obtain rfl : n = m + 1 + 1 := by simp [DottedTLGen.dom] at hn; omega
      refine ⟨-slice (slice f false) false, ?_⟩
      simp [pol_cap_zero, slice_dots, e', two_smul]
      abel

variable (k) in
/-- The vectors on `n` strands with an even sum of dots, with one more number modulo two when there
are no strands. -/
def states (n : ℕ) : Submodule k (Vec k n × (k ⧸ evens k)) :=
  ((doubled k n).comap (dots k n)).prod (if n = 0 then ⊤ else ⊥)

variable (k) in
/-- The action of a generator: that of the polynomial representation, and when no strand is left the
last coefficient modulo two. -/
def act (g : DottedTLGen) (a b : ℕ) {n m : ℕ} (hn : a + g.dom + b = n) (hm : a + g.cod + b = m) :
    states k n →ₗ[k] states k m :=
  ((((pol k).map (gen g a b hn hm)).hom.prod (if m = 0 then (evens k).mkQ ∘ₗ top k n else 0)) ∘ₗ
    LinearMap.fst k _ _).restrict fun x ⟨⟨u, hu⟩, _⟩ => by
    constructor
    · change dots k m ((pol k).map (gen g a b hn hm) x.1) ∈ doubled k m
      refine (Submodule.sub_mem_iff_left _ ?_).1 (dots_gen_sub_mem g a b hn hm x.1)
      exact ⟨(pol k).map (gen g a b hn hm) u, by rw [← hu]; exact (map_smul _ _ _).symm⟩
    · dsimp only
      split_ifs with h
      · trivial
      · simp

/-- The first value of a generator is that of the polynomial representation. -/
theorem act_fst (g : DottedTLGen) (a b : ℕ) {n m : ℕ} (hn : a + g.dom + b = n)
    (hm : a + g.cod + b = m) (x : states k n) :
    (act k g a b hn hm x).1.1 = (pol k).map (gen g a b hn hm) x.1.1 := rfl

/-- The second value of a generator. -/
theorem act_snd (g : DottedTLGen) (a b : ℕ) {n m : ℕ} (hn : a + g.dom + b = n)
    (hm : a + g.cod + b = m) (x : states k n) :
    (act k g a b hn hm x).1.2 = if m = 0 then (evens k).mkQ (top k n x.1.1) else 0 := by
  rw [act]
  split_ifs <;> simp [LinearMap.restrict_apply]

/-- Twice a number is zero modulo two. -/
theorem two_smul_eq_zero (y : k ⧸ evens k) : (2 : k) • y = 0 := by
  obtain ⟨y, rfl⟩ := (evens k).mkQ_surjective y
  rw [← map_smul]
  exact (Submodule.Quotient.mk_eq_zero _).2
    (Submodule.mem_span_singleton.2 ⟨y, mul_comm _ _⟩)

/-- The last coefficient of the sum of the dots is even. -/
theorem mkQ_top_dots {n : ℕ} (x : states k n) : (evens k).mkQ (top k n (dots k n x.1.1)) = 0 := by
  obtain ⟨u, hu⟩ := x.2.1
  rw [← hu]
  change (evens k).mkQ (top k n ((2 : k) • u)) = 0
  rw [map_smul, map_smul, two_smul_eq_zero]

/-- Modulo two a number is its own negative. -/
theorem eq_of_add_eq_zero {y z : k ⧸ evens k} (h : y + z = 0) : y = z :=
  (eq_neg_of_add_eq_zero_left h).trans
    (neg_eq_of_add_eq_zero_left ((two_smul k z).symm.trans (two_smul_eq_zero z)))

/-- Two caps side by side that leave no strand have the same last coefficient modulo two. -/
theorem mkQ_top_cap (x : states k 4) (h₁ : 0 + DottedTLGen.cap.dom + 2 = 4)
    (h₂ : 0 + DottedTLGen.cap.cod + 2 = 2) (h₃ : 2 + DottedTLGen.cap.dom + 0 = 4)
    (h₄ : 2 + DottedTLGen.cap.cod + 0 = 2) :
    (evens k).mkQ (top k 2 ((pol k).map (gen .cap 0 2 h₁ h₂) x.1.1)) =
      (evens k).mkQ (top k 2 ((pol k).map (gen .cap 2 0 h₃ h₄) x.1.1)) := by
  have h := mkQ_top_dots x
  have h₅ := slice_gen_succ (k := k) .cap 0 0 (n := 2) (m := 0) rfl rfl rfl rfl
  have h₇ := pol_cap_zero (k := k) 0 rfl rfl
  simp only [zero_add] at h₅ h₇
  have h₆ : dots k 0 = 0 := rfl
  simp only [top_succ, slice_dots, ↓reduceIte, map_add, pol_cap_zero,
    slice_gen_succ .cap 1 0 (n := 3) (m := 1) rfl rfl, h₅, h₆, h₇, LinearMap.zero_apply,
    zero_add] at h ⊢
  refine eq_of_add_eq_zero ?_
  rw [← h]
  abel

/-- Dots on the two strands have the same last coefficient modulo two. -/
theorem mkQ_top_dot (x : states k 2) (h₁ : 0 + DottedTLGen.dot.dom + 1 = 2)
    (h₂ : 0 + DottedTLGen.dot.cod + 1 = 2) (h₃ : 1 + DottedTLGen.dot.dom + 0 = 2)
    (h₄ : 1 + DottedTLGen.dot.cod + 0 = 2) :
    (evens k).mkQ (top k 2 ((pol k).map (gen .dot 0 1 h₁ h₂) x.1.1)) =
      (evens k).mkQ (top k 2 ((pol k).map (gen .dot 1 0 h₃ h₄) x.1.1)) := by
  have h := mkQ_top_dots x
  have h₅ := slice_gen_succ (k := k) .dot 0 0 (n := 1) (m := 1) rfl rfl rfl rfl
  have h₇ := slice_dot_zero (k := k) (n := 0) 0 rfl rfl
  simp only [zero_add] at h₅ h₇
  have h₆ : dots k 0 = 0 := rfl
  simp only [top_succ, slice_dots, slice_dot_zero, h₅, h₆, h₇, ↓reduceIte, map_add,
    LinearMap.zero_apply, zero_add] at h ⊢
  refine eq_of_add_eq_zero ?_
  rw [← h]
  abel

/-- Two vectors with equal first values are equal when there are strands. -/
theorem states_ext {n : ℕ} {x y : states k n} (h₁ : x.1.1 = y.1.1) (h₂ : n = 0 → x.1.2 = y.1.2) :
    x = y := by
  refine Subtype.ext (Prod.ext h₁ ?_)
  by_cases h : n = 0
  · exact h₂ h
  · have hz : ∀ z : states k n, z.1.2 = 0 := fun z => by simpa [h] using z.2.2
    rw [hz, hz]

variable (k) in
/-- The values of the representation on generators. -/
def values : DottedTLValues k (ModuleCat.{0} k) where
  obj _ n := ModuleCat.of k (states k n)
  gen g _ _ a b _ _ hn hm _ := ModuleCat.ofHom (act k g a b hn hm)
  interchange g g' p q r t s s' u n m m' l hn hm hn' hm' hm₂ hl hm₃ hl' _ _ _ _ := by
    refine ModuleCat.hom_ext (LinearMap.ext fun x => states_ext ?_ fun h0 => ?_)
    · have h := ConcreteCategory.congr_hom (congrArg (pol k).map (gen_interchange (k := k) g g' q r
        rfl rfl rfl rfl rfl rfl rfl hn hm hm₂ hl hn' hm' hm₃ hl')) x.1.1
      rw [(pol k).map_comp, (pol k).map_comp] at h
      exact h
    · obtain ⟨rfl, rfl, rfl⟩ : p = 0 ∧ q = 0 ∧ r = 0 := by omega
      have hl₀ := hl
      rcases g with _ | _ | _ <;> rcases g' with _ | _ | _ <;>
        simp only [DottedTLGen.cod] at hl₀ <;> try omega
      obtain rfl : n = 4 := hn.symm
      obtain rfl : m = 2 := hm.symm
      obtain rfl : m' = 2 := hm'.symm
      change (act k _ _ _ hm₂ hl (act k _ _ _ hn hm x)).1.2 =
        (act k _ _ _ hm₃ hl' (act k _ _ _ hn' hm' x)).1.2
      rw [act_snd, act_snd, if_pos h0, if_pos h0]
      exact mkQ_top_cap x _ _ _ _
  zigzag t a b n m h₁ h₂ h₃ h₄ := by
    refine ModuleCat.hom_ext (LinearMap.ext fun x => states_ext ?_ fun h0 => ?_)
    · have h := ConcreteCategory.congr_hom (congrArg (pol k).map (cup_cap_left (k := k) rfl
        (Nat.add_comm _ _) h₁ h₂ h₃ h₄)) x.1.1
      rw [(pol k).map_comp, (pol k).map_id] at h
      exact h
    · omega
  zigzag' t a b n m h₁ h₂ h₃ h₄ := by
    refine ModuleCat.hom_ext (LinearMap.ext fun x => states_ext ?_ fun h0 => ?_)
    · have h := ConcreteCategory.congr_hom (congrArg (pol k).map (cup_cap_right (k := k) rfl
        (Nat.add_comm _ _) h₁ h₂ h₃ h₄)) x.1.1
      rw [(pol k).map_comp, (pol k).map_id] at h
      exact h
    · omega
  dotCap t s a b n m h₁ h₁' h₂ h₂' h₃ h₄ _ := by
    refine ModuleCat.hom_ext (LinearMap.ext fun x => states_ext ?_ fun h0 => ?_)
    · have h := ConcreteCategory.congr_hom (congrArg (pol k).map (dot_slide_cap (k := k) rfl
        (Nat.add_comm _ _) rfl rfl h₁ h₁' h₂ h₂' h₃ h₄)) x.1.1
      rw [(pol k).map_comp, (pol k).map_comp] at h
      exact h
    · obtain ⟨rfl, rfl⟩ : a = 0 ∧ b = 0 := by omega
      obtain rfl : n = 2 := h₃.symm
      change (act k _ _ _ h₃ h₄ (act k _ _ _ h₁ h₁' x)).1.2 =
        (act k _ _ _ h₃ h₄ (act k _ _ _ h₂ h₂' x)).1.2
      rw [act_snd, act_snd, if_pos h0, if_pos h0]
      exact mkQ_top_dot x _ _ _ _
  dotCup t s a b n m h₁ h₁' h₂ h₂' h₃ h₄ _ := by
    refine ModuleCat.hom_ext (LinearMap.ext fun x => states_ext ?_ fun h0 => ?_)
    · have h := ConcreteCategory.congr_hom (congrArg (pol k).map (dot_slide_cup (k := k) rfl
        (Nat.add_comm _ _) rfl rfl h₁ h₁' h₂ h₂' h₃ h₄)) x.1.1
      rw [(pol k).map_comp, (pol k).map_comp] at h
      exact h
    · omega
  circle t a b n m h₁ h₂ h₃ h₄ := by
    refine ModuleCat.hom_ext (LinearMap.ext fun x => states_ext ?_ fun h0 => ?_)
    · have h := ConcreteCategory.congr_hom (congrArg (pol k).map (cup_cap_self (k := k) rfl rfl
        h₁ h₂ h₃ h₄)) x.1.1
      rw [(pol k).map_comp, Functor.map_smul, (pol k).map_id] at h
      exact h
    · obtain ⟨rfl, rfl⟩ : a = 0 ∧ b = 0 := by omega
      obtain rfl : m = 2 := h₂.symm
      change (act k _ _ _ h₃ h₄ (act k _ _ _ h₁ h₂ x)).1.2 = (2 : k) • x.1.2
      subst h0
      rw [act_snd, if_pos rfl, two_smul_eq_zero, act_fst, top_succ, top_succ,
        slice_cup_zero (k := k) 0 h₁ h₂, if_pos rfl, map_zero, map_zero]
  dotSq t s u a b n h₁ h₂ _ _ := by
    refine ModuleCat.hom_ext (LinearMap.ext fun x => states_ext ?_ fun h0 => ?_)
    · have h := ConcreteCategory.congr_hom
        (congrArg (pol k).map (dot_dot_self (k := k) h₁ h₂)) x.1.1
      rw [(pol k).map_comp, (pol k).map_zero] at h
      exact h
    · simp [DottedTLGen.dom] at h₁; omega
  neck t s a b n m h₁ h₁' h₂ h₂' h₃ h₄ h₅ h₆ _ := by
    refine ModuleCat.hom_ext (LinearMap.ext fun x => states_ext ?_ fun h0 => ?_)
    · have h := ConcreteCategory.congr_hom (congrArg (pol k).map (neck_cut (k := k) rfl
        (Nat.add_comm _ _) rfl rfl h₁ h₁' h₂ h₂' h₃ h₄ h₅ h₆)) x.1.1
      simp only [(pol k).map_comp, (pol k).map_add] at h
      exact h
    · omega

section

variable (h₁ : 0 + DottedTLGen.cup.dom + 0 = 0) (h₂ : 0 + DottedTLGen.cup.cod + 0 = 2)
  (h₃ : 0 + DottedTLGen.dot.dom + 1 = 2) (h₄ : 0 + DottedTLGen.dot.cod + 1 = 2)
  (h₅ : 0 + DottedTLGen.cap.dom + 0 = 2) (h₆ : 0 + DottedTLGen.cap.cod + 0 = 0)

/-- Twice a dotted circle is zero. -/
theorem two_smul_dotted_circle :
    (2 : k) • (gen (k := k) .cup 0 0 h₁ h₂ ≫ gen .dot 0 1 h₃ h₄ ≫ gen .cap 0 0 h₅ h₆) = 0 := by
  have h₇ : 1 + DottedTLGen.dot.dom + 0 = 2 := rfl
  have h₈ : 1 + DottedTLGen.dot.cod + 0 = 2 := rfl
  have hs := dot_slide_cap (k := k) rfl (Nat.add_comm _ _) rfl rfl h₃ h₄ h₇ h₈ h₅ h₆
  have hc := cup_cap_self (k := k) rfl rfl h₁ h₂ h₅ h₆
  have h := congrArg (fun f => gen (k := k) .cup 0 0 h₁ h₂ ≫ f ≫ gen .cap 0 0 h₅ h₆)
    (neck_cut rfl (Nat.add_comm _ _) rfl rfl h₃ h₄ h₇ h₈ h₅ h₆ h₁ h₂)
  simp only [Preadditive.add_comp, Preadditive.comp_add, Category.assoc, hc, ← hs,
    reassoc_of% hc, Linear.comp_smul, Linear.smul_comp, Category.comp_id, Category.id_comp] at h
  rw [two_smul] at h ⊢
  exact add_eq_left.1 h.symm

/-- A dotted circle vanishes exactly when two is a unit. -/
theorem dotted_circle_eq_zero_iff :
    gen (k := k) .cup 0 0 h₁ h₂ ≫ gen .dot 0 1 h₃ h₄ ≫ gen .cap 0 0 h₅ h₆ = 0 ↔
      IsUnit (2 : k) := by
  constructor
  · intro h
    have d₁ : DottedTLGen.cup.degree = (2 : ℤ) - 2 := rfl
    have d₂ : DottedTLGen.dot.degree = (2 : ℤ) - 0 := rfl
    have d₃ : DottedTLGen.cap.degree = (0 : ℤ) - 0 := rfl
    have h' : ShiftedDottedTL.gen (k := k) .cup 0 0 h₁ h₂ d₁ ≫
        ShiftedDottedTL.gen .dot 0 1 h₃ h₄ d₂ ≫ ShiftedDottedTL.gen .cap 0 0 h₅ h₆ d₃ = 0 :=
      Subtype.ext h
    have hv := congrArg (values k).lift.map h'
    rw [Functor.map_comp, Functor.map_comp, DottedTLValues.lift_map_gen,
      DottedTLValues.lift_map_gen, DottedTLValues.lift_map_gen, Functor.map_zero] at hv
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
      Preadditive.IsIso.comp_left_eq_zero] at hv
    simp only [← Category.assoc, Preadditive.IsIso.comp_right_eq_zero] at hv
    let x : states k 0 := ⟨((1 : k), 0), ⟨0, map_zero _⟩, trivial⟩
    have hx := congrArg (fun y : states k 0 => y.1.2) (ConcreteCategory.congr_hom hv x)
    change (act k _ _ _ h₅ h₆ (act k _ _ _ h₃ h₄ (act k _ _ _ h₁ h₂ x))).1.2 = 0 at hx
    rw [act_snd, if_pos rfl, act_fst, act_fst, top_succ, slice_dot_zero, if_pos rfl, top_succ,
      slice_cup_zero (k := k) 0 h₁ h₂, if_neg Bool.false_ne_true] at hx
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 ((Submodule.Quotient.mk_eq_zero _).1 hx)
    exact IsUnit.of_mul_eq_one c ((mul_comm _ _).trans hc)
  · rintro ⟨u, hu⟩
    rw [← one_smul k (gen .cup 0 0 h₁ h₂ ≫ gen .dot 0 1 h₃ h₄ ≫ gen .cap 0 0 h₅ h₆),
      ← Units.inv_mul u, hu, mul_smul, two_smul_dotted_circle, smul_zero]

end

end Checks.DottedCircle
