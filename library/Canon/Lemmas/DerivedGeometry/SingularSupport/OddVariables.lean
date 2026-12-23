import Canon.Lemmas.DerivedGeometry.SingularSupport.CellSubcomplex

/-!
# Bounded homology after killing finitely many elements of degree zero

Adjoining odd generators `y_l` with `d y_l = g_l` is an iterated cone of multiplication by the
`g_l`: it raises an upper bound on the homology of a semifree module by their number.

* `DerivedGeometry.CellExtension.homologyVanishes_baseChange_odd`: the bound.
-/

universe u

open CategoryTheory DirectSum

namespace DerivedGeometry.CellExtension

attribute [local instance] CellExtension.order

open FreeExtension (monomialsIn monomial)

variable {k : Type u} [CommRing k] [Algebra ℚ k] {B : CommDGAlgCat.{u} k} {E : CellExtension B}
  {F : SemifreeModule B.obj}

variable (hn : ∀ i, E.degree i = 1)
include hn

/-- An element in the monomials of `insert l s` is `p + y q` with `p`, `q` in those of `s`. -/
theorem exists_add_gen_mul {l : E.Index} {s : Set E.Index} {N : ℤ}
    {x : FreeExtension B E.degree} (hx : x ∈ monomialsIn B E.degree (insert l s))
    (hxN : x ∈ FreeExtension.deg B E.degree N) :
    ∃ p ∈ monomialsIn B E.degree s, ∃ q ∈ monomialsIn B E.degree s,
      p ∈ FreeExtension.deg B E.degree N ∧ q ∈ FreeExtension.deg B E.degree (N - 1) ∧
        x = p + FreeExtension.gen B E.degree l * q := by
  let M : Submodule k (FreeExtension B E.degree) :=
    (monomialsIn B E.degree s ⊓ FreeExtension.deg B E.degree N) ⊔
      (monomialsIn B E.degree s ⊓ FreeExtension.deg B E.degree (N - 1)).map
        (LinearMap.mulLeft k (FreeExtension.gen B E.degree l))
  suffices hM : x ∈ M by
    obtain ⟨p, hp, r, ⟨q, hq, rfl⟩, rfl⟩ := Submodule.mem_sup.1 hM
    exact ⟨p, hp.1, q, hq.1, hp.2, hq.2, rfl⟩
  have h : (x : FreeExtension.Exponent E.degree →₀ B.obj.carrier).sum Finsupp.single = x :=
    Finsupp.sum_single (x : FreeExtension.Exponent E.degree →₀ B.obj.carrier)
  rw [← h]
  refine Finset.sum_induction _ (· ∈ M) (fun _ _ => add_mem) (zero_mem _) fun e he => ?_
  have ha := hxN e
  have hes : ↑e.1.support ⊆ insert l s := (Finsupp.mem_supported _ _).1 hx he
  obtain ⟨a, hxe⟩ : ∃ a,
      DFunLike.coe (F := FreeExtension.Exponent E.degree →₀ B.obj.carrier) x e = a := ⟨_, rfl⟩
  rw [hxe, ← FreeExtension.monomial_coe]
  change FreeExtension.coeff e x ∈ _ at ha
  rw [show FreeExtension.coeff e x = a from hxe] at ha
  by_cases hl : l ∈ e.1.support
  · obtain ⟨c, hc⟩ := FreeExtension.monomial_eq_gen_mul hl ha
    rw [hc]
    refine zsmul_mem (Submodule.mem_sup_right (Submodule.mem_map_of_mem
      (f := LinearMap.mulLeft k (FreeExtension.gen B E.degree l)) (Submodule.mem_inf.2 ⟨?_, ?_⟩))) c
    · refine FreeExtension.monomial_mem_monomialsIn (fun z hz => ?_) a
      rcases hes (Finsupp.support_tsub hz) with rfl | h'
      · exfalso
        have h1 : e.1 z ≤ 1 := e.2 z (by rw [hn z]; exact odd_one)
        rw [Finset.mem_coe, Finsupp.mem_support_iff, Finsupp.tsub_apply,
          Finsupp.single_eq_same] at hz
        omega
      · exact h'
    · refine FreeExtension.monomial_mem_deg ha ?_
      have hle : Finsupp.single l 1 ≤ e.1 := Finsupp.single_le_iff.2
        (Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 hl))
      have hw := congrArg (FreeExtension.weight E.degree) (tsub_add_cancel_of_le hle :
        e.1 - Finsupp.single l 1 + Finsupp.single l 1 = e.1)
      rw [FreeExtension.weight_add, FreeExtension.weight_single, hn l, one_mul] at hw
      omega
  · refine Submodule.mem_sup_left ⟨FreeExtension.monomial_mem_monomialsIn (fun z hz => ?_) a,
      FreeExtension.monomial_mem_deg ha (sub_add_cancel _ _)⟩
    rcases hes hz with rfl | h'
    exacts [absurd hz hl, h']

/-- The two parts of such a decomposition are unique. -/
theorem eq_zero_of_add_gen_mul {l : E.Index} {s : Set E.Index} (hl : l ∉ s)
    {p q : FreeExtension B E.degree} (hp : p ∈ monomialsIn B E.degree s)
    (hq : q ∈ monomialsIn B E.degree s) (h : p - FreeExtension.gen B E.degree l * q = 0) :
    p = 0 ∧ q = 0 := by
  classical
  let v : E.Index → FreeExtension B E.degree := fun i => if i = l then 1 else 0
  have hv : ∀ i, v i ∈ FreeExtension.deg B E.degree ((E.degree i : ℤ) - 1) := fun i => by
    dsimp only [v]
    split_ifs
    · rw [hn i, Nat.cast_one, sub_self]
      exact SetLike.one_mem_graded _
    · exact zero_mem _
  have hs : ∀ i ∈ s, v i = 0 := fun i hi => if_neg fun (e : i = l) => hl (e ▸ hi)
  have h' := congrArg (FreeExtension.contraction hv) h
  rw [map_sub, FreeExtension.contraction_eq_zero hv hs hp,
    FreeExtension.contraction_mul hv q (FreeExtension.gen_mem l),
    FreeExtension.contraction_eq_zero hv hs hq, mul_zero, smul_zero, add_zero,
    FreeExtension.contraction_gen, show v l = 1 from if_pos rfl, one_mul, zero_sub, map_zero,
    neg_eq_zero] at h'
  exact ⟨by rwa [h', mul_zero, sub_zero] at h, h'⟩

variable (g : E.Index → B.obj.carrier)
  (hval : ∀ i, E.val i = monomial B E.degree 0 (g i))
include hval

/-- **Killing elements of degree zero.** -/
theorem homologyVanishes_baseChange_odd [Finite E.Index] {c : ℤ}
    (hF : ∀ m, c < m → F.toDGModule.HomologyVanishes m) {m : ℤ} (hm : c + Nat.card E.Index < m) :
    (F.baseChange E.incl.hom).toDGModule.HomologyVanishes m := by
  classical
  have := Fintype.ofFinite E.Index
  have hval' : ∀ i, E.val i ∈ monomialsIn B E.degree ∅ := fun i => by
    rw [hval i]
    exact FreeExtension.monomial_mem_monomialsIn (by simp) _
  let T := (F.baseChange E.incl.hom).toDGModule
  suffices key : ∀ (t : Finset E.Index) (m : ℤ), c + t.card < m → ∀ x ∈ E.moduleIn F (t : Set E.Index),
      x ∈ T.deg m → T.d x = 0 → ∃ w ∈ E.moduleIn F (t : Set E.Index), w ∈ T.deg (m + 1) ∧ T.d w = x by
    intro x hx
    obtain ⟨w, -, hw, hdw⟩ := key Finset.univ m (by rwa [Finset.card_univ, ← Nat.card_eq_fintype_card])
      x (by rw [Finset.coe_univ]; exact mem_moduleIn_univ x) (AddSubgroup.mem_inf.1 hx).1
      (AddSubgroup.mem_inf.1 hx).2
    exact ⟨w, hw, hdw⟩
  intro t
  induction t using Finset.induction_on with
  | empty =>
    intro m hm x hx hxm hdx
    rw [Finset.coe_empty] at hx ⊢
    exact exists_primitive_moduleIn_empty (hF m (by simpa using hm)) hx hxm hdx
  | @insert l t hlt ih =>
    intro m hm x hx hxm hdx
    rw [Finset.coe_insert] at hx ⊢
    rw [Finset.card_insert_of_notMem hlt] at hm
    push_cast at hm
    let y : E.total.obj.carrier := E.gen l
    have hy : y ∈ E.total.obj.deg 1 := by
      have := E.gen_mem l
      rwa [hn l, Nat.cast_one] at this
    let x' : F.basis →₀ E.total.obj.carrier := x
    choose p hp q hq hpd hqd hpq using fun i : F.basis =>
      exists_add_gen_mul hn (hx i) (hxm i)
    let q' : F.basis → E.total.obj.carrier := fun i => if x' i = 0 then 0 else q i
    let xq' : F.basis →₀ E.total.obj.carrier := Finsupp.onFinset x'.support q'
      fun i hi => Finsupp.mem_support_iff.2 fun h => hi (if_pos h)
    let xq : T.carrier := xq'
    let x₀ : T.carrier := x - y • xq
    have h₀ : ∀ i, x' i = 0 → q' i = 0 := fun i h => if_pos h
    have h₁ : ∀ i, x' i ≠ 0 → q' i = q i := fun i h => if_neg h
    have hxq : xq ∈ E.moduleIn F (t : Set E.Index) := fun i => by
      change q' i ∈ monomialsIn B E.degree (t : Set E.Index)
      by_cases h : x' i = 0
      · rw [h₀ i h]; exact zero_mem (monomialsIn B E.degree (t : Set E.Index))
      · rw [h₁ i h]; exact hq i
    have hxqm : xq ∈ T.deg (m - 1) := fun i => by
      change q' i ∈ E.total.obj.deg (m - 1 - F.degree i)
      by_cases h : x' i = 0
      · rw [h₀ i h]; exact zero_mem (E.total.obj.deg (m - 1 - F.degree i))
      · rw [h₁ i h, show m - 1 - F.degree i = m - F.degree i - 1 by ring]
        exact hqd i
    have hx₀ : x₀ ∈ E.moduleIn F (t : Set E.Index) := fun i => by
      change (x' i - y * q' i : E.total.obj.carrier) ∈ monomialsIn B E.degree (t : Set E.Index)
      by_cases h : x' i = 0
      · rw [h₀ i h, h, mul_zero, sub_zero]
        exact zero_mem (monomialsIn B E.degree (t : Set E.Index))
      · have e : x' i - y * (show E.total.obj.carrier from q i) =
            (show E.total.obj.carrier from p i) :=
          sub_eq_of_eq_add (show x' i = (show E.total.obj.carrier from p i) +
            y * (show E.total.obj.carrier from q i) from hpq i)
        rw [h₁ i h, e]
        exact hp i
    have hx₀m : x₀ ∈ T.deg m := by
      have h := T.smul_mem hy hxqm
      rw [show (1 : ℤ) + (m - 1) = m by ring] at h
      exact sub_mem hxm h
    have hdy : E.total.obj.d y = E.incl.hom.toAlgHom (g l) := (E.d_gen l).trans (hval l)
    have hdsmul : ∀ z : T.carrier, T.d (y • z) = E.incl.hom.toAlgHom (g l) • z - y • T.d z := by
      intro z
      rw [T.d_smul z hy, hdy, Int.negOnePow_one, Units.val_neg, Units.val_one, neg_smul, one_smul,
        sub_eq_add_neg]
    -- the two parts of `d x = 0`
    have hA : T.d x₀ + E.incl.hom.toAlgHom (g l) • xq ∈ E.moduleIn F (t : Set E.Index) :=
      add_mem (d_mem_moduleIn hval' hx₀) (smul_mem_moduleIn (incl_mem_monomialsIn _) hxq)
    have hB : T.d xq ∈ E.moduleIn F (t : Set E.Index) := d_mem_moduleIn hval' hxq
    have hAB : T.d x₀ + E.incl.hom.toAlgHom (g l) • xq - y • T.d xq = 0 := by
      rw [add_sub_assoc, ← hdsmul, ← map_add, sub_add_cancel, hdx]
    let A' : F.basis →₀ E.total.obj.carrier := T.d x₀ + E.incl.hom.toAlgHom (g l) • xq
    let B' : F.basis →₀ E.total.obj.carrier := T.d xq
    have hz : ∀ i, A' i = 0 ∧ B' i = 0 := fun i => by
      refine eq_zero_of_add_gen_mul hn (fun h => hlt (Finset.mem_coe.1 h)) (hA i) (hB i) ?_
      let C' : F.basis →₀ E.total.obj.carrier :=
        (T.d x₀ + E.incl.hom.toAlgHom (g l) • xq - y • T.d xq : T.carrier)
      exact DFunLike.congr_fun (show C' = 0 from hAB) i
    have hdq : T.d xq = 0 := show B' = 0 from Finsupp.ext fun i => (hz i).2
    have hdx₀ : T.d x₀ + E.incl.hom.toAlgHom (g l) • xq = 0 :=
      show A' = 0 from Finsupp.ext fun i => (hz i).1
    obtain ⟨w, hw, hwm, hdw⟩ := ih (m - 1) (by omega) _ hxq hxqm hdq
    rw [sub_add_cancel] at hwm
    have hg : E.incl.hom.toAlgHom (g l) ∈ E.total.obj.deg 0 := by
      have := E.total.obj.d_mem hy
      rwa [hdy, sub_self] at this
    let z : T.carrier := x₀ + E.incl.hom.toAlgHom (g l) • w
    have hdz : T.d z = 0 := by
      have hdg : E.total.obj.d (E.incl.hom.toAlgHom (g l)) = 0 := by rw [← hdy, E.total.obj.d_d]
      rw [map_add, T.d_smul w hg, hdg, zero_smul, zero_add, Int.negOnePow_zero, Units.val_one,
        one_smul, hdw, hdx₀]
    obtain ⟨v, hv, hvm, hdv⟩ := ih m (by omega) z
      (add_mem hx₀ (smul_mem_moduleIn (incl_mem_monomialsIn _) hw))
      (add_mem hx₀m (by simpa using T.smul_mem hg hwm)) hdz
    refine ⟨v - y • w, ?_, sub_mem hvm (by simpa [add_comm] using T.smul_mem hy hwm), ?_⟩
    · intro i
      refine sub_mem (FreeExtension.monomialsIn_mono (Set.subset_insert _ _) (hv i)) ?_
      refine FreeExtension.mul_mem_monomialsIn
        (FreeExtension.monomial_mem_monomialsIn (fun a ha => ?_) 1)
        (FreeExtension.monomialsIn_mono (Set.subset_insert _ _) (hw i))
      exact Or.inl (Finset.mem_singleton.1 (Finsupp.support_single_subset (Finset.mem_coe.1 ha)))
    · rw [map_sub, hdv, hdsmul, hdw]
      simp only [z, x₀]
      abel

end DerivedGeometry.CellExtension
