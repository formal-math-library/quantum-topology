import Canon.HigherCat.PointedMorita.Witnesses.LabelledCells
import Canon.InfinityCat.SymmetricMonoidal.Sanity
import Canon.Lemmas.InfinityCat.LabelledPushforward

/-!
# Chains of families as families of chains

A chain of morphisms of families of numbers with labelled equalities is, at each member, a
starting number and one step for each morphism: a difference and, where this is zero and the
number is not, a label.  Steps add up by adding differences and labels, the labels being
forgotten where the sum of the differences is positive, and pushforward of chains is this sum.

## Main definitions and results

* `InfinityCat.LabFam.Step A`, `InfinityCat.LabFam.steps A p`: the monoid of chains of `p`
  morphisms of one number.
* `InfinityCat.LabFam.chainsIso`: the chains of families are the families of these chains,
  naturally in pointed finite sets.
-/

open CategoryTheory SSet Simplicial Opposite

namespace InfinityCat

namespace LabFam

variable {A : Type} [AddCommMonoid A]

/-- A step of one number: a difference, with a label allowed only if it is zero. -/
@[ext]
structure Step (A : Type) [AddCommMonoid A] : Type where
  /-- The difference. -/
  gap : ℕ
  /-- The label. -/
  lab : A
  /-- A positive difference has no label. -/
  supp : gap ≠ 0 → lab = 0

namespace Step

/-- The step without difference or label. -/
instance : Zero (Step A) := ⟨⟨0, 0, fun _ => rfl⟩⟩

/-- Steps add up by adding differences and labels, forgetting the labels of a positive sum. -/
instance : Add (Step A) :=
  ⟨fun x y => ⟨x.gap + y.gap, if x.gap + y.gap = 0 then x.lab + y.lab else 0, fun h => if_neg h⟩⟩

theorem gap_add (x y : Step A) : (x + y).gap = x.gap + y.gap := rfl

theorem lab_add (x y : Step A) :
    (x + y).lab = if x.gap + y.gap = 0 then x.lab + y.lab else 0 := rfl

/-- The steps form a commutative monoid. -/
instance : AddCommMonoid (Step A) where
  add_assoc x y z := by
    refine Step.ext (add_assoc _ _ _) ?_
    simp only [lab_add, gap_add]
    split_ifs <;> first | rfl | omega | exact add_assoc _ _ _
  zero_add x := by
    refine Step.ext (zero_add _) ?_
    rw [lab_add]
    split_ifs with h
    · exact zero_add _
    · exact (x.supp (fun h' => h (by rw [h']; rfl))).symm
  add_zero x := by
    refine Step.ext (add_zero _) ?_
    rw [lab_add]
    split_ifs with h
    · exact add_zero _
    · exact (x.supp (fun h' => h (by rw [h']; rfl))).symm
  add_comm x y := by
    refine Step.ext (add_comm _ _) ?_
    rw [lab_add, lab_add, add_comm x.gap, add_comm x.lab]
  nsmul := nsmulRec

/-- The difference of a sum of steps. -/
theorem gap_sum {ι : Type*} (s : Finset ι) (f : ι → Step A) :
    (∑ i ∈ s, f i).gap = ∑ i ∈ s, (f i).gap := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, gap_add, ih]

/-- The label of a sum of steps. -/
theorem lab_sum {ι : Type*} (s : Finset ι) (f : ι → Step A) :
    (∑ i ∈ s, f i).lab = if ∑ i ∈ s, (f i).gap = 0 then ∑ i ∈ s, (f i).lab else 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.sum_insert ha, lab_add, gap_sum, ih]
    split_ifs <;> first | rfl | omega

end Step

/-- The number of a chain after `r` steps. -/
def chainValue {p : ℕ} (x : ℕ × (Fin p → Step A)) (r : ℕ) : ℕ :=
  x.1 + ∑ i : Fin p, if (i : ℕ) < r then (x.2 i).gap else 0

variable (A) in
/-- The chains of `p` morphisms of one number. -/
def steps (p : ℕ) : AddSubmonoid (ℕ × (Fin p → Step A)) where
  carrier := {x | ∀ r : Fin p, chainValue x r = 0 → (x.2 r).lab = 0}
  zero_mem' _ _ := rfl
  add_mem' {x y} hx hy r h := by
    have h' : chainValue x r + chainValue y r = 0 := by
      refine Eq.trans ?_ h
      simp only [chainValue, Prod.fst_add, Prod.snd_add, Pi.add_apply, Step.gap_add]
      rw [add_add_add_comm, ← Finset.sum_add_distrib]
      congr 1
      exact Finset.sum_congr rfl fun i _ => by split_ifs <;> rfl
    obtain ⟨h₁, h₂⟩ := Nat.add_eq_zero_iff.1 h'
    rw [Prod.snd_add, Pi.add_apply, Step.lab_add, hx r h₁, hy r h₂]
    exact ite_eq_right_iff.2 fun _ => add_zero _ |>.trans rfl

variable {N p : ℕ}

/-- The step at a member of a morphism. -/
def homStep {x y : Fibre A N} (f : x ⟶ y) (a : Fin N) : Step A where
  gap := y.mem a - x.mem a
  lab := f.1.lab a
  supp h := f.1.supp a fun hc => h (by
    have h1 := hc.1
    rw [f.2, SumFam.push_some] at h1
    exact Nat.sub_eq_zero_of_le h1.ge)

/-- A morphism between families raises every member. -/
theorem mem_le {x y : Fibre A N} (f : x ⟶ y) (a : Fin N) : x.mem a ≤ y.mem a := by
  have h := f.1.push_le a
  rw [f.2, SumFam.push_some] at h
  exact h

/-- The chain at a member. -/
def chainAt (x : ComposableArrows (Fibre A N) p) (a : Fin N) : ℕ × (Fin p → Step A) :=
  ((x.obj 0).mem a, fun r => homStep (x.map' r (r + 1)) a)

/-- The number of a chain at a member after `r` steps. -/
theorem chainValue_chainAt (x : ComposableArrows (Fibre A N) p) (a : Fin N) (r : ℕ)
    (hr : r ≤ p) :
    chainValue (chainAt x a) r = (x.obj ⟨r, Nat.lt_succ_of_le hr⟩).mem a := by
  induction r with
  | zero => simp [chainValue, chainAt]
  | succ r ih =>
    have hle := mem_le (x.map' r (r + 1)) a
    have hs : chainValue (chainAt x a) (r + 1) =
        chainValue (chainAt x a) r + ((chainAt x a).2 ⟨r, hr⟩).gap := by
      simp only [chainValue]
      rw [add_assoc, ← Fintype.sum_ite_eq' (⟨r, hr⟩ : Fin p) fun i => ((chainAt x a).2 i).gap,
        ← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Fin.ext_iff]
      split_ifs <;> omega
    rw [hs, ih (Nat.le_of_succ_le hr)]
    change _ + ((x.obj ⟨r + 1, _⟩).mem a - (x.obj ⟨r, _⟩).mem a) = _
    exact Nat.add_sub_cancel' hle

/-- The chains at the members are chains of one number. -/
theorem chainAt_mem (x : ComposableArrows (Fibre A N) p) (a : Fin N) :
    chainAt x a ∈ steps A p := fun r h => by
  refine (x.map' r (r + 1)).1.supp a fun hc => hc.2 ?_
  have h1 := hc.1
  rw [(x.map' r.1 (r.1 + 1)).2, SumFam.push_some] at h1
  exact h1.symm.trans ((chainValue_chainAt x a r r.2.le).symm.trans h)

/-- The labels of a chain made of given morphisms. -/
theorem lab_mkOfObjOfMapSucc (o : Fin (p + 1) → Fibre A N)
    (g : ∀ r : Fin p, o r.castSucc ⟶ o r.succ) (r : ℕ) (hr : r < p) :
    ((ComposableArrows.mkOfObjOfMapSucc o g).map' r (r + 1)).1.lab = (g ⟨r, hr⟩).1.lab :=
  congrArg (fun f : o ⟨r, Nat.lt_succ_of_lt hr⟩ ⟶ o ⟨r + 1, Nat.succ_lt_succ hr⟩ => f.1.lab)
    (ComposableArrows.mkOfObjOfMapSucc_map_succ o g r hr)

variable (A) in
/-- The members of a chain as chains of one number. -/
noncomputable def chainsEquiv (p N : ℕ) :
    ComposableArrows (Fibre A N) p ≃ (Fin N → Multiplicative (steps A p)) :=
  Equiv.ofBijective (fun x a => Multiplicative.ofAdd ⟨chainAt x a, chainAt_mem x a⟩)
    ⟨fun x y h => by
      have h' : ∀ a, chainAt x a = chainAt y a := fun a =>
        congrArg (fun z => (Multiplicative.toAdd z).1) (congrFun h a)
      refine chain_ext (fun r => funext fun a => ?_) fun r hr => funext fun a =>
        congrArg (fun c => (c.2 ⟨r, hr⟩).lab) (h' a)
      exact (chainValue_chainAt x a r (Nat.le_of_lt_succ r.2)).symm.trans
        ((congrArg (chainValue · r) (h' a)).trans
          (chainValue_chainAt y a r (Nat.le_of_lt_succ r.2))),
    fun z => by
      let v (r : ℕ) (a : Fin N) : ℕ := chainValue (Multiplicative.toAdd (z a)).1 r
      let s (r : Fin p) (a : Fin N) : Step A := (Multiplicative.toAdd (z a)).1.2 r
      have hv : ∀ (r : Fin p) a, v (r + 1) a = v r a + (s r a).gap := fun r a => by
        simp only [v, s, chainValue]
        rw [add_assoc, ← Fintype.sum_ite_eq' r fun i => ((Multiplicative.toAdd (z a)).1.2 i).gap,
          ← Finset.sum_add_distrib]
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [Fin.ext_iff]
        split_ifs <;> omega
      let o (r : Fin (p + 1)) : Fibre A N := ⟨v r⟩
      let g : ∀ r : Fin p, o r.castSucc ⟶ o r.succ := fun r =>
        ⟨⟨some, fun a => (congrFun (SumFam.push_some _) a).le.trans
          ((Nat.le_add_right _ _).trans (hv r a).ge), fun a => (s r a).lab, fun a ha => by
            by_cases hg : (s r a).gap = 0
            · refine (Multiplicative.toAdd (z a)).2 r ?_
              by_contra h0
              have e : v (r + 1) a = v r a := by rw [hv, hg, add_zero]
              exact ha ⟨(congrFun (SumFam.push_some _) a).trans e.symm,
                (e.trans_ne h0 : v (r + 1) a ≠ 0)⟩
            · exact (s r a).supp hg⟩, rfl⟩
      let x : ComposableArrows (Fibre A N) p := ComposableArrows.mkOfObjOfMapSucc o g
      refine ⟨x, funext fun a => Multiplicative.toAdd.injective (Subtype.ext
        (Prod.ext ?_ (funext fun r => Step.ext ?_ ?_)))⟩
      · change v 0 a = _
        simp [v, chainValue]
      · change v (r + 1) a - v r a = _
        rw [hv, Nat.add_sub_cancel_left]
      · change (x.map' r.1 (r.1 + 1)).1.lab a = _
        rw [show (x.map' r.1 (r.1 + 1)).1.lab = (g r).1.lab from lab_mkOfObjOfMapSucc o g r.1 r.2]⟩

/-- Pushforward of chains is the sum of their chains of one number. -/
theorem chainAt_pushFunctor {M : ℕ} (α : FinPtd.of.{0} N ⟶ FinPtd.of M)
    (x : ComposableArrows (Fibre A N) p) (b : Fin M) :
    chainAt (x ⋙ pushFunctor α) b = ∑ a with α a = some b, chainAt x a := by
  refine Prod.ext ?_ (funext fun r => Step.ext ?_ ?_)
  · refine Eq.trans ?_ (map_sum (AddMonoidHom.fst ℕ (Fin p → Step A)) _ _).symm
    rw [Finset.sum_filter]
    rfl
  all_goals
    refine Eq.trans ?_ (congrArg _ ((congrFun (map_sum (AddMonoidHom.snd ℕ (Fin p → Step A))
      _ _) r).trans (Finset.sum_apply r _ _)).symm)
    simp only [AddMonoidHom.coe_snd]
    have hg : ∑ a with α a = some b, ((chainAt x a).2 r).gap =
        SumFam.push α (x.obj r.succ).mem b - SumFam.push α (x.obj r.castSucc).mem b := by
      refine Nat.eq_sub_of_add_eq ?_
      rw [Finset.sum_filter, SumFam.push, SumFam.push, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun a _ => by
        split_ifs
        · exact Nat.sub_add_cancel (mem_le (x.map' r.val (r.val + 1)) a)
        · rfl
  · rw [Step.gap_sum, hg]
    rfl
  · rw [Step.lab_sum, hg]
    let f := x.map' r.val (r.val + 1)
    change (if CanLabel (fun a => (f.1.map a).bind α) (x.obj r.castSucc).mem
      (SumFam.push α (x.obj r.succ).mem) b then 0 + SumFam.push α f.1.lab b else 0) = _
    have hle := SumFam.push_mono α (mem_le f) b
    rw [f.2, zero_add, Finset.sum_filter]
    split_ifs with h h' h'
    · rfl
    · exact absurd (Nat.sub_eq_zero_of_le h.1.ge) h'
    · refine (Finset.sum_eq_zero fun a _ => ?_).symm
      split_ifs with hab
      · have e : SumFam.push α (x.obj r.castSucc).mem b = SumFam.push α (x.obj r.succ).mem b :=
          le_antisymm hle (Nat.sub_eq_zero_iff_le.1 h')
        have h0 : SumFam.push α (x.obj r.succ).mem b = 0 := by
          by_contra h0
          exact h ⟨e, h0⟩
        refine f.1.lab_eq_zero (Nat.le_zero.1 (le_trans ?_ h0.le))
        exact le_trans (le_of_eq (if_pos hab).symm) (Finset.single_le_sum
          (f := fun i => if α i = some b then (x.obj r.succ).mem i else 0)
          (fun i _ => Nat.zero_le _) (Finset.mem_univ a))
      · rfl
    · rfl

/-- The chains of families are the families of chains of one number. -/
noncomputable def chainsIso (l : SimplexCategoryᵒᵖ) (p : ℕ) :
    fibreNerve.obj l ⋙ (evaluation SimplexCategoryᵒᵖ Type).obj (op ⦋p⦌) ≅
      SymmetricMonoidalSanity.monoidFunctor (Multiplicative (steps (Differences l.unop) p)) :=
  NatIso.ofComponents (fun a => (chainsEquiv (Differences l.unop) p a.card).toIso)
    fun {a b} α => by
    ext x
    funext j
    refine Multiplicative.toAdd.injective (Subtype.ext ?_)
    let x' : ComposableArrows (Fibre (Differences l.unop) a.card) p := x
    let e (i : Fin a.card) : Multiplicative (steps (Differences l.unop) p) :=
      chainsEquiv (Differences l.unop) p a.card x' i
    refine Eq.trans ?_ (congrArg Subtype.val (toAdd_prod
      (Finset.univ.filter fun i => α i = some j) e)).symm
    refine Eq.trans ?_ (AddSubmonoid.coe_finsetSum _ _ _).symm
    exact chainAt_pushFunctor α x' j

end LabFam

end InfinityCat
