/-
Box products of three bimodules do not depend on the bracketing.
-/
import Canon.Lemmas.BorderedKnot.BoxBimodule
import Canon.Lemmas.BorderedKnot.Invariance.Equivalence

/-!
# Associativity of box products

Iterating the operations of a product of two bimodules is iterating the operations of each.  So
the two products of three bimodules differ only by the names of their generators, when all four
pairs are settled and the outer bimodule reads boundedly many outputs of the middle one, however
many steps the innermost takes.  The last hypothesis holds when the outer bimodule has operations
of bounded length.

This file contains lemmas and auxiliary definitions for them only.

## Main results

* `BorderedKnot.Coefficients.eventually_sum_nested`: iterates of a product.
* `BorderedKnot.DAOperations.box_assoc`: the two bracketings.
* `BorderedKnot.DAOperations.box_assoc_of_length`: the case of operations of bounded length.
-/

open Finsupp Filter Finset

namespace BorderedKnot.Coefficients

variable {α β γ δ G G' H H' C : Type*}

/-- Eventually constant partial sums have eventually vanishing terms. -/
theorem eventually_eq_zero_of_sum {M : Type*} [AddCommGroup M] {f : ℕ → M} {s : M}
    (h : ∀ᶠ N in atTop, s = ∑ n ∈ range N, f n) : ∀ᶠ n in atTop, f n = 0 := by
  obtain ⟨N₀, hN⟩ := eventually_atTop.1 h
  refine eventually_atTop.2 ⟨N₀, fun n hn => ?_⟩
  have := (hN n hn).symm.trans (hN (n + 1) (Nat.le_succ_of_le hn))
  rwa [Finset.sum_range_succ, left_eq_add] at this

/-- Eventually vanishing terms have an eventual sum. -/
theorem exists_eventually_sum {M : Type*} [AddCommMonoid M] {f : ℕ → M}
    (h : ∀ᶠ n in atTop, f n = 0) : ∃ s, ∀ᶠ N in atTop, s = ∑ n ∈ range N, f n := by
  obtain ⟨N₀, hN⟩ := eventually_atTop.1 h
  refine ⟨∑ n ∈ range N₀, f n, eventually_atTop.2 ⟨N₀, fun N hN' => ?_⟩⟩
  exact Finset.sum_subset (Finset.range_mono hN') fun n _ hn => hN n (by simpa using hn)

/-- Parts of a product change with the names of the generators of the outer factor. -/
theorem term_map_outer (e : G → G') {x' : G' → List β → γ × G' →₀ ZMod 2}
    {x : G → List β → γ × G →₀ ZMod 2}
    (h : ∀ g l, x' (e g) l = mapDomain (fun q => (q.1, e q.2)) (x g l))
    (y : H → List α → β × H →₀ ZMod 2) (n : ℕ) (g : G) (c : H) (as : List α) :
    term x' y n (e g, c) as =
      mapDomain (fun q => (q.1, (e q.2.1, q.2.2))) (term x y n (g, c) as) := by
  simp only [term, mapDomain_spread]
  refine spread_congr fun p _ => ?_
  simp only [thenOp, h, ← mapDomain_comp, Function.comp_def]

/-- Iterates change with the names of the generators. -/
theorem iterate_map (e : H → H') {y' : H' → List α → β × H' →₀ ZMod 2}
    {y : H → List α → β × H →₀ ZMod 2}
    (h : ∀ g l, y' (e g) l = mapDomain (fun q => (q.1, e q.2)) (y g l)) (n : ℕ) (g : H)
    (as : List α) :
    iterate y' n (e g) as = mapDomain (fun q => (q.1, e q.2)) (iterate y n g as) := by
  induction n generalizing g as with
  | zero => by_cases has : as = [] <;> simp [iterate, has]
  | succ n ih =>
    simp only [iterate_succ, mapDomain_splitSum, mapDomain_spread]
    refine splitSum_congr as fun u v => ?_
    rw [h, spread_mapDomain]
    refine spread_congr fun p _ => ?_
    simp only [prepend, ih, ← mapDomain_comp, Function.comp_def, consFst]

/-- Parts of a product change with the names of the generators of the inner factor. -/
theorem term_map_inner (e : H → H') (x : G → List β → γ × G →₀ ZMod 2)
    {y' : H' → List α → β × H' →₀ ZMod 2} {y : H → List α → β × H →₀ ZMod 2}
    (h : ∀ g l, y' (e g) l = mapDomain (fun q => (q.1, e q.2)) (y g l)) (n : ℕ) (g : G) (c : H)
    (as : List α) :
    term x y' n (g, e c) as =
      mapDomain (fun q => (q.1, (q.2.1, e q.2.2))) (term x y n (g, c) as) := by
  simp only [term, iterate_map e h, spread_mapDomain, mapDomain_spread]
  refine spread_congr fun p _ => ?_
  simp only [thenOp, ← mapDomain_comp, Function.comp_def]

/-- A triple bracketed to the right. -/
def bracket (q : γ × ((G × H) × C)) : γ × (G × (H × C)) :=
  (q.1, (q.2.1.1, (q.2.1.2, q.2.2)))

variable (x : G → List β → γ × G →₀ ZMod 2) (p : H → List α → β × H →₀ ZMod 2)
  (a : C → List δ → α × C →₀ ZMod 2)

/-- The middle bimodule acts `k` times on the outputs of `N` steps of the innermost one. -/
noncomputable def nested (k N : ℕ) (hc : H × C) (ds : List δ) : List β × (H × C) →₀ ZMod 2 :=
  spread (fun q => mapDomain (fun r => (r.1, (r.2, q.2))) (iterate p k hc.1 q.1))
    (iterate a N hc.2 ds)

/-- One more step of the middle bimodule. -/
theorem nested_succ (k N : ℕ) (hc : H × C) (ds : List δ) :
    nested p a (k + 1) N hc ds = ∑ ij ∈ antidiagonal N, splitSum (fun u v =>
      spread (fun w => mapDomain (consFst w.1) (nested p a k ij.2 w.2 v))
        (term p a ij.1 hc u)) ds := by
  have h : ∀ q : List α × C,
      mapDomain (fun r => (r.1, (r.2, q.2))) (iterate p (k + 1) hc.1 q.1) =
        splitSum (fun u v => spread (fun r => mapDomain (fun w => (r.1 :: w.1, (w.2, q.2)))
          (iterate p k r.2 v)) (p hc.1 u)) q.1 := fun q => by
    rw [iterate_succ, mapDomain_splitSum]
    refine splitSum_congr q.1 fun u v => ?_
    simp only [mapDomain_spread, prepend, ← mapDomain_comp, Function.comp_def, consFst]
  rw [nested, spread_congr fun q _ => h q, iterate_split a N hc.2 ds fun u v c =>
    spread (fun r => mapDomain (fun w => (r.1 :: w.1, (w.2, c))) (iterate p k r.2 v)) (p hc.1 u)]
  refine Finset.sum_congr rfl fun ij _ => splitSum_congr ds fun u v => ?_
  simp only [term, thenOp, spread_spread, spread_mapDomain]
  refine spread_congr fun s _ => ?_
  rw [spread_comm]
  refine spread_congr fun r _ => ?_
  simp only [nested, mapDomain_spread, ← mapDomain_comp, Function.comp_def, consFst]

variable {p a}

/-- Iterated operations of a product are the nested iterates. -/
theorem eventually_sum_nested {y : H × C → List δ → β × (H × C) →₀ ZMod 2}
    (hy : ∀ hc u, ∀ᶠ M in atTop, y hc u = ∑ n ∈ range M, term p a n hc u) (k : ℕ) (hc : H × C)
    (ds : List δ) :
    ∀ᶠ M in atTop, ∑ N ∈ range M, nested p a k N hc ds = iterate y k hc ds := by
  classical
  induction k generalizing hc ds with
  | zero =>
    refine eventually_atTop.2 ⟨1, fun M hM => ?_⟩
    rw [Finset.sum_eq_single 0]
    · by_cases has : ds = [] <;> simp [nested, iterate, has]
    · intro N _ hN
      refine spread_eq_zero fun q hq => ?_
      have hl := length_of_mem_iterate a N hc.2 ds q hq
      simp [iterate, show q.1 ≠ [] by rintro h; simp [h] at hl; omega]
    · exact fun h => absurd (Finset.mem_range.2 hM) h
  | succ k ih =>
    have key : ∀ u v, ∀ᶠ M in atTop, ∑ N ∈ range M, ∑ ij ∈ antidiagonal N,
        spread (fun w => mapDomain (consFst w.1) (nested p a k ij.2 w.2 v))
          (term p a ij.1 hc u) = spread (prepend y k v) (y hc u) := fun u v => by
      have hz : ∀ hc' v', ∀ᶠ j in atTop, nested p a k j hc' v' = 0 := fun hc' v' =>
        eventually_eq_zero_of_sum (s := iterate y k hc' v') ((ih hc' v').mono fun M h => h.symm)
      have hK := eventually_sum_antidiagonal (fun i j => spread (fun w =>
        mapDomain (consFst w.1) (nested p a k j w.2 v)) (term p a i hc u))
        ((eventually_eq_zero_of_sum (hy hc u)).mono fun i hi j => by simp [hi])
        (fun i => ((term p a i hc u).support.eventually_all.2 fun w _ => hz w.2 v).mono
          fun j hj => spread_eq_zero fun w hw => by simp [hj w hw])
      obtain ⟨K, hK, hyK, hvK⟩ := (hK.and ((hy hc u).and
        ((y hc u).support.eventually_all.2 fun w _ => ih w.2 v))).exists
      filter_upwards [hK] with M hM
      rw [hM, spread_congr (f := prepend y k v) (g := fun w => mapDomain (consFst w.1)
        (∑ j ∈ range K, nested p a k j w.2 v)) fun w hw => by rw [hvK w hw]; rfl]
      simp only [Finsupp.mapDomain_finsetSum, sum_spread]
      rw [hyK, Finset.sum_comm]
      simp only [map_sum]
    filter_upwards [eventually_splitSum _ _ key ds] with M hM
    simp only [nested_succ, ← splitSum_sum]
    exact hM

variable (p a)

/-- The outer bimodule on nested iterates is the iterated product. -/
theorem spread_thenOp_nested (k N : ℕ) (g : G) (h : H) (c : C) (ds : List δ) :
    spread (thenOp x g) (nested p a k N (h, c) ds) =
      mapDomain bracket (term (term x p k) a N ((g, h), c) ds) := by
  simp only [term, nested, spread_spread, spread_mapDomain, mapDomain_spread]
  refine spread_congr fun q _ => ?_
  simp only [thenOp, term, mapDomain_spread, ← mapDomain_comp, Function.comp_def, bracket]

/-- The two products of three bimodules agree. -/
theorem bracket_assoc {z : G × H → List α → γ × (G × H) →₀ ZMod 2}
    (hz : ∀ gh bs, ∀ᶠ M in atTop, z gh bs = ∑ n ∈ range M, term x p n gh bs)
    {y : H × C → List δ → β × (H × C) →₀ ZMod 2}
    (hy : ∀ hc u, ∀ᶠ M in atTop, y hc u = ∑ n ∈ range M, term p a n hc u)
    (g : G) (h : H) (c : C) (ds : List δ) {l : γ × ((G × H) × C) →₀ ZMod 2}
    (hl : ∀ᶠ M in atTop, l = ∑ n ∈ range M, term z a n ((g, h), c) ds)
    {r : γ × (G × (H × C)) →₀ ZMod 2}
    (hr : ∀ᶠ M in atTop, r = ∑ n ∈ range M, term x y n (g, (h, c)) ds)
    (hj : ∃ K, ∀ k ≥ K, ∀ N, term (term x p k) a N ((g, h), c) ds = 0) :
    mapDomain bracket l = r := by
  classical
  obtain ⟨K₀, hK₀⟩ := hj
  obtain ⟨K, hK, hrK⟩ := ((eventually_ge_atTop K₀).and hr).exists
  obtain ⟨M, hlM, hyM⟩ := (hl.and ((range K).eventually_all.2 fun k _ =>
    eventually_sum_nested (p := p) (a := a) hy k (h, c) ds)).exists
  obtain ⟨L, hL, hzL⟩ := ((eventually_ge_atTop K).and ((range M).eventually_all.2 fun N _ =>
    (iterate a N c ds).support.eventually_all.2 fun q _ => hz (g, h) q.1)).exists
  have hstep : ∀ N ∈ range M, term z a N ((g, h), c) ds =
      ∑ k ∈ range K, term (term x p k) a N ((g, h), c) ds := fun N hN => by
    rw [Finset.sum_subset (Finset.range_mono hL) fun k _ hk =>
      hK₀ k (hK.trans (by simpa using hk)) N]
    simp only [term]
    rw [← sum_spread]
    refine spread_congr fun q hq => ?_
    simp only [thenOp, hzL N hN q hq, Finsupp.mapDomain_finsetSum]
  rw [hrK, hlM, Finset.sum_congr rfl hstep, Finset.sum_comm, Finsupp.mapDomain_finsetSum]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Finsupp.mapDomain_finsetSum, show term x y k (g, (h, c)) ds =
    spread (thenOp x g) (iterate y k (h, c) ds) from rfl, ← hyM k hk, map_sum]
  exact Finset.sum_congr rfl fun N _ => (spread_thenOp_nested x p a k N g h c ds).symm

end BorderedKnot.Coefficients

namespace BorderedKnot.DAOperations

open Coefficients SliceAlgebra

variable {m₄ k₄ m₃ k₃ m₂ k₂ m₁ k₁ : ℕ} {S₄ S₃ S₂ S₁ : Finset ℕ}
  {X : DAOperations m₄ k₄ S₄ m₃ k₃ S₃} {P : DAOperations m₃ k₃ S₃ m₂ k₂ S₂}
  {A : DAOperations m₂ k₂ S₂ m₁ k₁ S₁}

/-- A triple of generators, bracketed either way. -/
def assocEquiv : ((X.box P).box A).Gen ≃ (X.box (P.box A)).Gen where
  toFun g := ⟨(g.1.1.1.1, ⟨(g.1.1.1.2, g.1.2), g.2⟩), g.1.1.2⟩
  invFun g := ⟨(⟨(g.1.1, g.1.2.1.1), g.2⟩, g.1.2.1.2), g.1.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The box product of three bimodules does not depend on the bracketing, when all pairs are
settled and only boundedly many steps of the middle bimodule reach the outer one. -/
theorem box_assoc (hX : X.IsDABimodule) (hP : P.IsDABimodule) (hA : A.IsDABimodule)
    (hXP : Settled X P) (hPA : Settled P A) (hleft : Settled (X.box P) A)
    (hright : Settled X (P.box A))
    (hj : ∀ g h c as, ∃ K, ∀ k ≥ K, ∀ N,
      term (term X.opSum P.opSum k) A.opSum N ((g, h), c) as = 0) :
    ((X.box P).box A).IsRelabelledTo (X.box (P.box A)) := by
  classical
  choose z hz using fun gh as =>
    exists_eventually_sum (hXP.finiteOn.eventually_term gh as)
  choose y hy using fun gh as =>
    exists_eventually_sum (hPA.finiteOn.eventually_term gh as)
  choose w hw using fun gh as =>
    exists_eventually_sum (hleft.finiteOn.eventually_term gh as)
  choose v hv using fun gh as =>
    exists_eventually_sum (hright.finiteOn.eventually_term gh as)
  have hzmap := hXP.mapDomain_box_opSum hX.incoming hP.outgoing z hz
  have hymap := hPA.mapDomain_box_opSum hP.incoming hA.outgoing y hy
  have hwmap := hleft.mapDomain_box_opSum (hXP.isDABimodule_box hX hP).incoming hA.outgoing w hw
  have hvmap := hright.mapDomain_box_opSum hX.incoming (hPA.isDABimodule_box hP hA).outgoing v hv
  refine ⟨assocEquiv, ⟨fun _ => rfl, fun _ => rfl, fun g => (add_assoc _ _ _).symm,
    fun g => (add_assoc _ _ _).symm, fun g as g' => ?_⟩⟩
  obtain ⟨⟨⟨⟨x, h⟩, e⟩, c⟩, e'⟩ := g
  let e₁ : PureElement m₄ k₄ S₄ × ((X.box P).Gen × A.Gen) →
      PureElement m₄ k₄ S₄ × ((X.Gen × P.Gen) × A.Gen) := fun q => (q.1, (q.2.1.1, q.2.2))
  let e₂ : PureElement m₄ k₄ S₄ × (X.Gen × (P.box A).Gen) →
      PureElement m₄ k₄ S₄ × (X.Gen × (P.Gen × A.Gen)) := fun q => (q.1, (q.2.1, q.2.2.1))
  have h1 : mapDomain bracket (mapDomain e₁ (w (⟨(x, h), e⟩, c) as)) =
      mapDomain e₂ (v (x, ⟨(h, c), e'⟩) as) := by
    refine (bracket_assoc X.opSum P.opSum A.opSum hz hy x h c as ?_ ?_ (hj x h c as))
    · filter_upwards [hw (⟨(x, h), e⟩, c) as] with M hM
      rw [hM, Finsupp.mapDomain_finsetSum]
      exact Finset.sum_congr rfl fun n _ => (term_map_outer (fun g : (X.box P).Gen => g.1)
        (fun g l => (hzmap g l).symm) A.opSum n ⟨(x, h), e⟩ c as).symm
    · filter_upwards [hv (x, ⟨(h, c), e'⟩) as] with M hM
      rw [hM, Finsupp.mapDomain_finsetSum]
      exact Finset.sum_congr rfl fun n _ => (term_map_inner (fun g : (P.box A).Gen => g.1) X.opSum
        (fun g l => (hymap g l).symm) n x ⟨(h, c), e'⟩ as).symm
  rw [← hwmap ⟨(⟨(x, h), e⟩, c), e'⟩ as, ← hvmap ⟨(x, ⟨(h, c), e'⟩), e⟩ as] at h1
  let E : PureElement m₄ k₄ S₄ × (X.box (P.box A)).Gen →
      PureElement m₄ k₄ S₄ × (X.Gen × (P.Gen × A.Gen)) := fun q => (q.1, (q.2.1.1, q.2.1.2.1))
  have hE : Function.Injective E := fun a b hab => by
    simp only [E, Prod.mk.injEq] at hab
    exact Prod.ext hab.1 (Subtype.ext (Prod.ext hab.2.1 (Subtype.ext hab.2.2)))
  have h2 : mapDomain (fun q => (q.1, assocEquiv q.2))
      (((X.box P).box A).opSum ⟨(⟨(x, h), e⟩, c), e'⟩ as) =
        (X.box (P.box A)).opSum ⟨(x, ⟨(h, c), e'⟩), e⟩ as := by
    refine Finsupp.mapDomain_injective hE ?_
    simp only [← mapDomain_comp] at h1 ⊢
    exact h1
  refine toFinsupp.injective ?_
  refine ((sliceAt_opSum (X.box (P.box A)) _ as _).symm.trans
    (congrArg (sliceAt (assocEquiv g')) h2.symm)).trans (Eq.trans ?_ (sliceAt_opSum _ _ as g'))
  simp only [opSum, Finsupp.mapDomain_finsetSum, ← mapDomain_comp, map_sum, Function.comp_def,
    sliceAt_mapDomain, assocEquiv.injective.eq_iff]

/-- An outer bimodule with operations of bounded length. -/
theorem box_assoc_of_length (L : ℕ) (hL : ∀ g as g', L < as.length → X.op g as g' = 0)
    (hX : X.IsDABimodule) (hP : P.IsDABimodule) (hA : A.IsDABimodule) (hPA : Settled P A)
    (hleft : Settled (X.box P) A) :
    ((X.box P).box A).IsRelabelledTo (X.box (P.box A)) := by
  refine box_assoc hX hP hA (settled_of_length L hL) hPA hleft (settled_of_length L hL)
    fun g h c as => ⟨L + 1, fun k hk N => spread_eq_zero fun q _ => ?_⟩
  simp only [thenOp]
  rw [term, spread_eq_zero fun r hr => ?_, mapDomain_zero]
  simp only [thenOp]
  rw [opSum_eq_zero fun g' => hL g _ g' ?_, mapDomain_zero]
  have := length_of_mem_iterate _ _ _ _ r hr
  omega

end BorderedKnot.DAOperations
