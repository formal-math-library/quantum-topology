/-
An element fixes at most one plane once strips separate the planes it fixes.
-/
import Canon.Lemmas.TorusTheorem.Strip.Flux
import Canon.Lemmas.GroupTheory.JumpSum
import Canon.Lemmas.GroupTheory.ShiftedSides
import Canon.Bridge.Proofs.TorusTheorem.Fibre.GroupCut

/-!
# Separated planes

Let `g` fix two planes.  In a finitely generated subgroup centralising `g`, taken modulo the
powers of `g`, the classes of elements independent of `g` are those of infinite order and each
fixes one plane.  The strip between two planes gives there a function that tells them apart, so
these planes fall into finitely many orbits and there is a cut with infinite sides.  An optimal
cut is nested with its translates and its shifting elements fix one plane, which all of the
subgroup then fixes.  So the two planes agree.

Route: functions of strips, the sum of their jumps and optimal cuts, in place of the geometry of
the piece that would contain both planes.

## Main results

* `TorusTheorem.eq_of_smul_eq_of_isStrip`: a nontrivial element fixes at most one plane.
-/

open Set Canon.OptimalCut

namespace TorusTheorem

variable {G W : Type*} [Group G] [MulAction G W]

/-- The products of powers of two commuting elements make up the subgroup they generate. -/
theorem exists_zpow_mul_zpow {x y z : G} (h : Commute x y)
    (hz : z ∈ Subgroup.zpowers x ⊔ Subgroup.zpowers y) : ∃ i j : ℤ, z = x ^ i * y ^ j := by
  have hc : ∀ m n : Multiplicative ℤ, Commute (zpowersHom G x m) (zpowersHom G y n) :=
    fun m n => by simpa using h.zpow_zpow m.toAdd n.toAdd
  rw [← Subgroup.range_zpowersHom x, ← Subgroup.range_zpowersHom y,
    ← MonoidHom.noncommCoprod_range (f := zpowersHom G x) (g := zpowersHom G y) (comm := hc)] at hz
  obtain ⟨⟨m, n⟩, rfl⟩ := hz
  exact ⟨m.toAdd, n.toAdd, by simp⟩

/-- An element independent of a nontrivial one, commuting with it, makes a framed subgroup. -/
theorem nonempty_frame_sup (htf : ∀ x : G, x ≠ 1 → ¬ IsOfFinOrder x) {g a : G} (hg : g ≠ 1)
    (h : Commute g a) (ha : Independent g a) :
    Nonempty (Frame (Subgroup.zpowers g ⊔ Subgroup.zpowers a)) :=
  ⟨{ a := g
     b := a
     a_mem := Subgroup.mem_sup_left (Subgroup.mem_zpowers g)
     b_mem := Subgroup.mem_sup_right (Subgroup.mem_zpowers a)
     comm := h
     exists_eq := fun _ hx => exists_zpow_mul_zpow h hx
     unique := fun i j e => by
       have hj : j = 0 := ha j (Subgroup.mem_zpowers_iff.2
         ⟨-i, by rw [zpow_neg, ← eq_inv_of_mul_eq_one_right e]⟩)
       subst hj
       refine ⟨by_contra fun hi => htf g hg ?_, rfl⟩
       exact isOfFinOrder_iff_zpow_eq_one.2 ⟨i, hi, by simpa using e⟩ }⟩

section Centralised

variable (hS : IsPlaneSystem G W) {g : G} (hg : g ≠ 1) {L : Subgroup G}
  {Q : Type*} [Group Q] (π : L →* Q) (hπ : Function.Surjective π)
  (hker : ∀ l : L, π l = 1 ↔ (l : G) ∈ Subgroup.zpowers g)
include hker

/-- The classes of infinite order are those of the elements independent of `g`. -/
theorem not_isOfFinOrder_map_iff (l : L) :
    ¬ IsOfFinOrder (π l) ↔ Independent g (l : G) := by
  simp only [isOfFinOrder_iff_zpow_eq_one, not_exists, not_and, ← map_zpow, hker,
    SubgroupClass.coe_zpow, Independent]
  exact ⟨fun h n hn => by_contra fun hn' => h n hn' hn, fun h n hn' hn => hn' (h n hn)⟩

/-- Finitely many cosets of the powers of `g` have finitely many classes. -/
theorem finite_image_of_cosetFinite (hgL : g ∈ L) {S : Set G}
    (hfin : CosetFinite (Subgroup.zpowers g) S) : (π '' {l : L | (l : G) ∈ S}).Finite := by
  obtain ⟨F, hF⟩ := hfin
  refine ((F.finite_toSet.preimage Subtype.val_injective.injOn).image π).subset ?_
  rintro _ ⟨l, hl, rfl⟩
  obtain ⟨f, hf, hlf⟩ := hF _ hl
  have hfL : f ∈ L := by
    have := L.mul_mem (L.inv_mem (Subgroup.zpowers_le.2 hgL hlf)) l.2
    simpa using this
  refine ⟨⟨f, hfL⟩, hf, Eq.symm ?_⟩
  rw [← mul_inv_eq_one, ← map_inv, ← map_mul, hker]
  exact hlf

include hS hg hπ

/-- A strip gives a function on the classes which tells its two planes apart. -/
theorem exists_tellsApart [MulAction Q {w : W // g • w = w}]
    (hact : ∀ (l : L) t, ((π l • t : {w : W // g • w = w}) : W) = (l : G) • (t : W))
    (hgL : g ∈ L) {ν : G → ℚ} {Φ : W → ℚ} {P R : {w : W // g • w = w}}
    (h : IsStrip g {(P : W), (R : W)} ν Φ)
    (hne : ∃ u v, u ∉ ({(P : W), (R : W)} : Set W) ∧ v ∉ ({(P : W), (R : W)} : Set W) ∧
      Φ u ≠ Φ v) :
    ∃ νQ : Q → ℚ, JumpSum.TellsApart νQ P R := by
  let νQ : Q → ℚ := fun x => ν ((Function.surjInv hπ x : L) : G)
  have hν : ∀ l : L, νQ (π l) = ν l := fun l => by
    obtain ⟨i, hi⟩ := Subgroup.mem_zpowers_iff.1 ((hker (l * (Function.surjInv hπ (π l))⁻¹)).1
      (by rw [map_mul, map_inv, Function.surjInv_eq hπ, mul_inv_cancel]))
    show ν _ = ν _
    rw [← h.map_zpow_mul i]
    congr 1
    rw [hi]
    simp
  refine ⟨νQ, fun s => ?_, fun x r hx hxr => ?_⟩
  · obtain ⟨m, rfl⟩ := hπ s
    refine (finite_image_of_cosetFinite π hker hgL (h.jump m)).subset fun x hx => ?_
    obtain ⟨l, rfl⟩ := hπ x
    refine ⟨l, ?_, rfl⟩
    rwa [Set.mem_ofPred_eq, ← map_mul, hν, hν] at hx
  · obtain ⟨l, rfl⟩ := hπ x
    have hl : Independent g (l : G) := (not_isOfFinOrder_map_iff π hker l).1 hx
    have hlr : (l : G) • (r : W) = r := by rw [← hact, hxr]
    have hpow : ∀ n : ℤ, νQ (π l ^ n) = ν ((l : G) ^ n) := fun n => by
      rw [← map_zpow, hν, SubgroupClass.coe_zpow]
    have hpair : ∀ {c d : ℚ} {N M : ℤ}, (∀ n, N ≤ n → ν ((l : G) ^ n) = c) →
        (∀ n, M ≤ n → ν ((l : G)⁻¹ ^ n) = d) →
        ∀ n, max N M ≤ n → νQ (π l ^ n) = c ∧ νQ (π l ^ (-n)) = d := fun hc hd n hn =>
      ⟨(hpow n).trans (hc n (le_of_max_le_left hn)),
        (hpow (-n)).trans (by rw [← inv_zpow']; exact hd n (le_of_max_le_right hn))⟩
    obtain ⟨c, N, hc⟩ := h.exists_eventually_eq hl
    obtain ⟨d, M, hd⟩ := h.exists_eventually_eq hl.inv
    refine ⟨c, d, max N M, hpair hc hd, ?_⟩
    by_cases hr : r = P ∨ r = R
    · refine iff_of_true ?_ hr
      have hd' : ∀ n, max N M ≤ n → ν ((l : G) ^ (-n)) = d := fun n hn => by
        rw [← inv_zpow']; exact hd n (le_of_max_le_right hn)
      have hc' : ∀ n, max N M ≤ n → ν ((l : G) ^ n) = c := fun n hn =>
        hc n (le_of_max_le_left hn)
      rcases hr with rfl | rfl
      · rw [Set.pair_comm] at h hne
        exact h.flux_ne hS hg hne hlr hl hc' hd'
      · exact h.flux_ne hS hg hne hlr hl hc' hd'
    · refine iff_of_false (not_not.2 ?_) hr
      have hrE : (r : W) ∉ ({(P : W), (R : W)} : Set W) := by
        simpa [Subtype.coe_inj] using hr
      have key : ∀ {x : G} {e : ℚ} {K : ℤ}, Independent g x → x • (r : W) = r →
          (∀ n, K ≤ n → ν (x ^ n) = e) → e = Φ r := fun {x e K} hx hxr he => by
        obtain ⟨B, hB⟩ := (h.finite_ne_val hx hxr hrE).bddAbove
        by_contra hne'
        have := hB (show ν (x ^ max K (B + 1)) ≠ Φ r by rw [he _ (le_max_left _ _)]; exact hne')
        omega
      rw [key hl hlr hc, key hl.inv (inv_smul_eq_iff.2 hlr.symm) hd]

end Centralised

/-- **An element fixes at most one plane.**  If planes with commensurable stabilisers agree,
each free abelian subgroup of rank two fixes a plane and two planes fixed by an element are the
ends of a strip on which not all other planes look the same, then these two planes agree. -/
theorem eq_of_smul_eq_of_isStrip (hS : IsPlaneSystem G W)
    (hnv : ∀ p q : W, (MulAction.stabilizer G p).relIndex (MulAction.stabilizer G q) ≠ 0 → p = q)
    (hper : ∀ A : Subgroup G, Nonempty (A ≃* Multiplicative (ℤ × ℤ)) →
      ∃ w : W, ∀ a ∈ A, a • w = w)
    (hstrip : ∀ (g : G) (p q : W), g ≠ 1 → g • p = p → g • q = q → p ≠ q →
      ∃ ν Φ, IsStrip g {p, q} ν Φ ∧
        ∃ u v, u ∉ ({p, q} : Set W) ∧ v ∉ ({p, q} : Set W) ∧ Φ u ≠ Φ v)
    {g : G} (hg : g ≠ 1) {p q : W} (hp : g • p = p) (hq : g • q = q) : p = q := by
  by_contra hpq
  obtain ⟨a, hap, ha⟩ := exists_independent hS hp
  obtain ⟨b, hbq, hb⟩ := exists_independent hS hq
  let L : Subgroup G := Subgroup.closure {g, a, b}
  have hgL : g ∈ L := Subgroup.subset_closure (by simp)
  have hL : ∀ l : L, Commute (l : G) g := fun l =>
    Subgroup.mem_centralizer_singleton_iff.1 <| (Subgroup.closure_le
      (Subgroup.centralizer {g})).2 (by
        rintro x (rfl | rfl | rfl) <;> rw [SetLike.mem_coe, Subgroup.mem_centralizer_singleton_iff]
        exacts [commute_of_smul_eq hS hap hp, commute_of_smul_eq hS hbq hq]) l.2
  -- the quotient and its action on the planes fixed by `g`
  let Z : Subgroup L := (Subgroup.zpowers g).subgroupOf L
  have : Z.Normal := ⟨fun z hz l => by
    obtain ⟨i, hi⟩ := Subgroup.mem_zpowers_iff.1 (Subgroup.mem_subgroupOf.1 hz)
    have e : (l : G) * z * (l : G)⁻¹ = z := by
      rw [← hi, ((hL l).zpow_right i).eq, mul_inv_cancel_right]
    simpa [Z, Subgroup.mem_subgroupOf, e] using hz⟩
  let T := {w : W // g • w = w}
  let act : MulAction L T :=
    { smul := fun l t => ⟨(l : G) • (t : W), by rw [smul_smul, ← (hL l).eq, mul_smul, t.2]⟩
      one_smul := fun t => Subtype.ext (one_smul G (t : W))
      mul_smul := fun l m t => Subtype.ext (mul_smul (l : G) m (t : W)) }
  let φ : L →* Equiv.Perm T := @MulAction.toPermHom L T _ act
  have hφ : Z ≤ φ.ker := fun z hz => by
    obtain ⟨i, hi⟩ := Subgroup.mem_zpowers_iff.1 (Subgroup.mem_subgroupOf.1 hz)
    refine MonoidHom.mem_ker.2 (Equiv.ext fun t => Subtype.ext ?_)
    show (z : G) • (t : W) = t
    rw [← hi]
    exact (MulAction.stabilizer G (t : W)).zpow_mem t.2 i
  let : MulAction (L ⧸ Z) T := MulAction.compHom T (QuotientGroup.lift Z φ hφ)
  let π : L →* L ⧸ Z := QuotientGroup.mk' Z
  have hπ : Function.Surjective π := QuotientGroup.mk'_surjective Z
  have hker : ∀ l : L, π l = 1 ↔ (l : G) ∈ Subgroup.zpowers g := fun l =>
    (QuotientGroup.eq_one_iff l).trans Subgroup.mem_subgroupOf
  have hact : ∀ (l : L) (t : T), ((π l • t : T) : W) = (l : G) • (t : W) := fun _ _ => rfl
  have hfg : Group.FG L := (Group.fg_iff_subgroup_fg L).2 ⟨_, by
    rw [Set.Finite.coe_toFinset (s := {g, a, b}) (Set.toFinite _)]⟩
  have : Group.FG (L ⧸ Z) := Group.fg_of_surjective hπ
  have hfix : ∀ x : L ⧸ Z, ¬ IsOfFinOrder x → ∃! t : T, x • t = t := fun x hx => by
    obtain ⟨l, rfl⟩ := hπ x
    have hl := (not_isOfFinOrder_map_iff π hker l).1 hx
    obtain ⟨F⟩ := nonempty_frame_sup hS.torsion_free hg (hL l).symm hl
    obtain ⟨w, hw⟩ := hper _ F.nonempty_mulEquiv
    have hgw := hw _ (Subgroup.mem_sup_left (Subgroup.mem_zpowers g))
    have hlw := hw _ (Subgroup.mem_sup_right (Subgroup.mem_zpowers (l : G)))
    refine ⟨⟨w, hgw⟩, Subtype.ext ((hact l _).trans hlw), fun t ht => Subtype.ext ?_⟩
    exact eq_of_independent hS hnv hg t.2 ((hact l t).symm.trans (congrArg Subtype.val ht))
      hgw hlw hl
  have hcomm : ∀ (r : T) (x y : L ⧸ Z), x • r = r → y • r = r → Commute x y :=
    fun r x y hx hy => by
      obtain ⟨l, rfl⟩ := hπ x
      obtain ⟨m, rfl⟩ := hπ y
      refine Commute.map (Subtype.ext (commute_of_smul_eq hS (p := (r : W)) ?_ ?_).eq) π
      · rw [← hact, hx]
      · rw [← hact, hy]
  have hpow : ∀ (t : T) (h u : L ⧸ Z), h • t = t → u • t = t → ¬IsOfFinOrder h →
      ¬IsOfFinOrder u → ∃ i j : ℤ, i ≠ 0 ∧ j ≠ 0 ∧ h ^ i = u ^ j := fun t x y hxt hyt hx hy => by
    obtain ⟨l, rfl⟩ := hπ x
    obtain ⟨m, rfl⟩ := hπ y
    have hl := (not_isOfFinOrder_map_iff π hker l).1 hx
    obtain ⟨n, hn, -, hmem⟩ := Subgroup.exists_pow_mem_of_index_ne_zero
      (relIndex_ne_zero_of_independent hS hg t.2
        (show (l : G) • (t : W) = t by rw [← hact, hxt]) hl)
      (⟨m, show (m : G) • (t : W) = t by rw [← hact, hyt]⟩ : MulAction.stabilizer G (t : W))
    obtain ⟨i, j, hij⟩ := exists_zpow_mul_zpow (hL l).symm (Subgroup.mem_subgroupOf.1 hmem)
    have he : π l ^ j = π m ^ (n : ℤ) := by
      rw [← map_zpow, ← map_zpow, eq_comm, ← mul_inv_eq_one, ← map_inv, ← map_mul, hker]
      refine Subgroup.mem_zpowers_iff.2 ⟨i, ?_⟩
      simp only [Subgroup.coe_mul, Subgroup.coe_inv, SubgroupClass.coe_zpow, zpow_natCast]
      rw [eq_mul_inv_iff_mul_eq, ← hij]
      rfl
    refine ⟨j, n, fun hj => hy ?_, by omega, he⟩
    rw [hj, zpow_zero] at he
    exact isOfFinOrder_iff_zpow_eq_one.2 ⟨n, by omega, he.symm⟩
  have htells : ∀ P R : T, P ≠ R → ∃ νQ : L ⧸ Z → ℚ, JumpSum.TellsApart νQ P R := fun P R hPR => by
    obtain ⟨ν, Φ, h, hne⟩ := hstrip g _ _ hg P.2 R.2 fun e => hPR (Subtype.ext e)
    exact exists_tellsApart hS hg π hπ hker hact hgL h hne
  -- the cut of a strip
  obtain ⟨ν, hν⟩ := htells ⟨p, hp⟩ ⟨q, hq⟩ fun e => hpq (congrArg Subtype.val e)
  let B : L := ⟨b, Subgroup.subset_closure (by simp)⟩
  have hB : ¬ IsOfFinOrder (π B) := (not_isOfFinOrder_map_iff π hker B).2 hb
  obtain ⟨c, d, N, hN, hiff⟩ := hν.ends (π B) ⟨q, hq⟩ hB (Subtype.ext ((hact B _).trans hbq))
  have hinj := injective_zpow_iff_not_isOfFinOrder.2 hB
  have hSinf : {x | ν x = c}.Infinite := Set.infinite_of_injective_forall_mem
    (f := fun n : ℕ => π B ^ (N + n)) (fun m n e => by simpa using hinj e)
    fun n => (hN _ (by omega)).1
  have hSinf' : {x | ν x = c}ᶜ.Infinite := Set.infinite_of_injective_forall_mem
    (f := fun n : ℕ => π B ^ (-(N + n))) (fun m n e => by simpa using hinj e)
    fun n e => (hiff.2 (Or.inr rfl)) (e.symm.trans (hN _ (by omega)).2)
  obtain ⟨C, hC, hC', hCj, hnest⟩ := exists_isNested_of_jumpGroup hSinf hSinf'
    (top_le_iff.1 fun s _ => (hν.jump s).subset fun x hx e => hx (by simp [e]))
  obtain ⟨t, ht⟩ := ShiftedSides.exists_forall_smul_eq_self C hC hC' hnest
    (finite_separating_translates hCj) hfix hpow (JumpSum.finite_orbits hcomm htells)
  let A : L := ⟨a, Subgroup.subset_closure (by simp)⟩
  have hA : ¬ IsOfFinOrder (π A) := (not_isOfFinOrder_map_iff π hker A).2 ha
  refine hpq (congrArg Subtype.val (show (⟨p, hp⟩ : T) = ⟨q, hq⟩ from ?_))
  rw [(hfix _ hA).unique (Subtype.ext ((hact A ⟨p, hp⟩).trans hap)) (ht _),
    (hfix _ hB).unique (Subtype.ext ((hact B ⟨q, hq⟩).trans hbq)) (ht _)]

end TorusTheorem
