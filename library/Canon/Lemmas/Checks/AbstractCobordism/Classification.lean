/-
Abstract cobordisms are classified by their records.
-/
import Canon.Lemmas.Checks.AbstractCobordism.Record
import Canon.Lemmas.OpenClosedTFT.Marked.Classification
import Canon.Lemmas.OpenClosedTFT.Marked.PieceMaps
import Canon.Lemmas.OpenClosedTFT.Marked.WordUnique
import Mathlib.Data.Multiset.Fintype

/-!
# Abstract cobordisms are classified by their records

Every cobordism between two smoothings has exactly one record, and two cobordisms between the same
curves are diffeomorphic relative to their ends exactly when their records agree.

## Main results

* `Checks.AbstractCobordism.existsUnique_isRecord`: the record exists and is unique.
* `Checks.AbstractCobordism.equiv_iff_of_isRecord`: the record classifies.
-/

open Set Function

noncomputable section

namespace Checks.AbstractCobordism

open BarNatan OpenClosedTFT

variable {k : ℕ} {O O' : Smoothing k} {d d' : Datum O O'} {C : Cobordism O O'}

/-- The vertical line over a boundary point joins the arcs of `O` and of `O'` there. -/
theorem intv_arcAt (h : d.succ = sideSucc O O') (i : Fin k) :
    d.intv (.inl (arcAt O i)) = d.intv (.inr (arcAt O' i)) := by
  by_cases hi : Even (i : ℕ)
  · rw [← d.intv_succ (.inr (arcAt O' i)), h]
    exact congrArg (fun a => d.intv (.inl a))
      ((arcAt_coe O ⟨i, hi⟩).trans (arcAt_coe O' ⟨i, hi⟩).symm)
  · rw [← d.intv_succ (.inl (arcAt O i)), h, sideSucc_arcAt hi]

/-- The boundary point at which an arc starts. -/
def num (x : Start k ⊕ Start k) : Fin k := Sum.elim Subtype.val Subtype.val x

/-- The component of an arc is that of the port at its start. -/
theorem intv_eq_portComp (h : d.succ = sideSucc O O') (x : Start k ⊕ Start k) :
    d.intv x = portComp d (.inl (num x)) := by
  rcases x with a | a
  · exact congrArg (fun b => d.intv (.inl b)) (arcAt_coe O a).symm
  · exact (congrArg (fun b => d.intv (.inr b)) (arcAt_coe O' a).symm).trans (intv_arcAt h a).symm

/-- A datum in which the vertical lines follow the arcs, without windows, is described by a
record. -/
theorem exists_describes_of_succ (h : d.succ = sideSucc O O') (hw : ∀ p, d.windows p = 0) :
    ∃ C : Cobordism O O', Describes C d := by
  classical
  have := Fintype.ofFinite d.Comp
  have hpair : ∀ i, portComp d (.inl (O.pair i)) = portComp d (.inl i) := fun i =>
    congrArg (fun a => d.intv (.inl a)) (arcAt_pair O i)
  have hpair' : ∀ i, portComp d (.inl (O'.pair i)) = portComp d (.inl i) := fun i =>
    (intv_arcAt h _).trans ((congrArg (fun a => d.intv (.inr a)) (arcAt_pair O' i)).trans
      (intv_arcAt h i).symm)
  refine ⟨{ rel := Setoid.ker (portComp d)
            decRel := fun _ _ => Classical.dec _
            rel_pair := fun i => (hpair i).symm
            rel_pair' := fun i => (hpair' i).symm
            genus := fun x => d.genus (portComp d x)
            genus_congr := fun _ _ h => congrArg d.genus h
            closed := (Finset.univ.filter fun p => p ∉ range (portComp d)).val.map d.genus },
    h, hw, fun _ _ => Iff.rfl, fun _ => rfl, fun g => ?_⟩
  rw [Multiset.count_map, ← Finset.filter_val, Finset.card_val, Finset.filter_filter,
    Nat.card_eq_fintype_card, Fintype.card_subtype]
  simp only [eq_comm]

/-- Two finite sets over the same ports, with a label for every element, are renamings of each other
if the ports are identified in the same way and have the same labels, and every label occurs equally
often away from the ports. -/
theorem exists_equiv_of_ports {S A B ι : Type} [Finite A] [Finite B] {p : S → A} {q : S → B}
    {f : A → ι} {g : B → ι} (hpq : ∀ x y, p x = p y ↔ q x = q y) (hfg : ∀ x, f (p x) = g (q x))
    (h : ∀ n, Nat.card {a // a ∉ range p ∧ f a = n} = Nat.card {b // b ∉ range q ∧ g b = n}) :
    ∃ e : A ≃ B, (∀ x, e (p x) = q x) ∧ ∀ a, g (e a) = f a := by
  classical
  let φ : range p ≃ range q := (Setoid.quotientKerEquivRange p).symm.trans
    ((Quotient.congrRight hpq).trans (Setoid.quotientKerEquivRange q))
  have hφ : ∀ x, φ ⟨p x, x, rfl⟩ = ⟨q x, x, rfl⟩ := fun x =>
    congrArg (fun y => Setoid.quotientKerEquivRange q (Quotient.congrRight hpq y))
      ((Setoid.quotientKerEquivRange p).symm_apply_eq.2
        (rfl : _ = Setoid.quotientKerEquivRange p (Quotient.mk _ x)))
  obtain ⟨ψ, hψ⟩ : ∃ ψ : {a // a ∉ range p} ≃ {b // b ∉ range q}, ∀ a, g (ψ a) = f a :=
    ⟨_, Equiv.ofFiberEquiv_map (f := fun a : {a // a ∉ range p} => f a)
      (g := fun b : {b // b ∉ range q} => g b) fun n =>
        (Equiv.subtypeSubtypeEquivSubtypeInter _ fun a => f a = n).trans
          (((Finite.equivFinOfCardEq (h n)).trans (Finite.equivFin _).symm).trans
            (Equiv.subtypeSubtypeEquivSubtypeInter _ fun b => g b = n).symm)⟩
  let E : A ≃ B := (Equiv.sumCompl (· ∈ range p)).symm.trans
    ((φ.sumCongr ψ).trans (Equiv.sumCompl (· ∈ range q)))
  have hE : ∀ x, E (p x) = q x := fun x => by
    simp only [E, Equiv.trans_apply]
    rw [Equiv.sumCompl_symm_apply_of_pos ⟨x, rfl⟩]
    exact congrArg Subtype.val (hφ x)
  refine ⟨E, hE, fun a => ?_⟩
  by_cases ha : a ∈ range p
  · obtain ⟨x, rfl⟩ := ha
    rw [hE, hfg]
  · refine Eq.trans (congrArg g ?_) (hψ ⟨a, ha⟩)
    simp only [E, Equiv.trans_apply]
    rw [Equiv.sumCompl_symm_apply_of_neg ha]
    rfl

/-- A renaming of the components which respects the ports and the genera is an isomorphism of the
data of cobordisms between smoothings. -/
def isoOfPorts (h : d.succ = sideSucc O O') (hw : ∀ p, d.windows p = 0)
    (h' : d'.succ = sideSucc O O') (hw' : ∀ p, d'.windows p = 0) (E : d.Comp ≃ d'.Comp)
    (hE : ∀ x, E (portComp d x) = portComp d' x) (hg : ∀ p, d'.genus (E p) = d.genus p) :
    d.Iso d' where
  compEquiv := E
  circ_eq c := hE (.inr c)
  intv_eq a := by rw [intv_eq_portComp h, hE, intv_eq_portComp h']
  succ_eq := h.trans h'.symm
  windows_eq p := (hw' _).trans (hw p).symm
  genus_eq := hg

/-- Two data described by the same record are isomorphic. -/
theorem Describes.nonempty_iso (h : Describes C d) (h' : Describes C d') :
    Nonempty (d.Iso d') := by
  obtain ⟨E, hE, hg⟩ := exists_equiv_of_ports
    (fun x y => (h.rel_iff x y).symm.trans (h'.rel_iff x y))
    (fun x => (h.genus_eq x).trans (h'.genus_eq x).symm)
    fun n => (h.closed_eq n).symm.trans (h'.closed_eq n)
  exact ⟨isoOfPorts h.succ_eq h.windows_eq h'.succ_eq h'.windows_eq E hE hg⟩

/-- Every record describes a datum. -/
theorem exists_describes (C : Cobordism O O') : ∃ d, Describes C d := by
  classical
  have hpair : ∀ i, C.rel.r (.inl (O'.pair (O.pair i))) (.inl i) := fun i =>
    C.rel.symm (C.rel.trans (C.rel_pair i) (C.rel_pair' _))
  let d : Datum O O' :=
    { Comp := Quotient C.rel ⊕ C.closed.ToType
      circ := fun l => .inl (Quotient.mk _ (.inr l))
      intv := fun a => .inl (Quotient.mk _ (.inl (num a)))
      succ := sideSucc O O'
      intv_succ := by
        rintro (a | a)
        · exact congrArg Sum.inl (Quotient.sound (hpair a))
        · rfl
      windows := fun _ => 0
      genus := Sum.elim (Quotient.lift C.genus C.genus_congr) Sigma.fst }
  have hd : ∀ x, portComp d x = .inl (Quotient.mk _ x) := by
    rintro (i | l)
    · refine congrArg Sum.inl (Quotient.sound ?_)
      by_cases hi : Even (i : ℕ)
      · exact congrArg (fun a : Start k => (Sum.inl a.1 : Port O O')) (arcAt_coe O ⟨i, hi⟩) ▸
          C.rel.refl _
      · show C.rel.r (.inl (arcAt O i : Fin k)) (.inl i)
        rw [arcAt_of_not_even O hi]
        exact C.rel.symm (C.rel_pair i)
    · rfl
  refine ⟨d, rfl, fun _ => rfl, fun x y => ?_, fun x => ?_, fun g => ?_⟩
  · rw [hd, hd]
    exact ⟨fun h => congrArg Sum.inl (Quotient.sound h), fun h => Quotient.exact (Sum.inl.inj h)⟩
  · rw [hd]
    rfl
  · have hr : ∀ p, (Sum.inr p : Quotient C.rel ⊕ C.closed.ToType) ∉ range (portComp d) := by
      rintro p ⟨x, hx⟩
      exact Sum.inl_ne_inr ((hd x).symm.trans hx)
    refine (Nat.card_fin _).symm.trans (Nat.card_congr (Equiv.ofBijective
      (fun i : Fin (C.closed.count g) => ⟨.inr ⟨g, i⟩, hr _, rfl⟩) ⟨fun i j h => ?_, ?_⟩))
    · exact eq_of_heq (Sigma.mk.inj (Sum.inr.inj (congrArg Subtype.val h))).2
    · rintro ⟨p | ⟨n, i⟩, hp, hg⟩
      · obtain ⟨x, rfl⟩ := Quotient.exists_rep p
        exact absurd ⟨x, hd x⟩ hp
      · obtain rfl : n = g := hg
        exact ⟨i, rfl⟩

section Surface

variable {X Y : CompactOrientedCurve} {P : Drawing O X} {Q : Drawing O' Y}
  {W W' : OpenClosedBordism X Y}

/-- **Every cobordism has exactly one record.** -/
theorem existsUnique_isRecord (h : HasSides W P Q) : ∃! C, IsRecord W P Q C := by
  obtain ⟨d, hd⟩ := (MarkedSurface.ofBordism W P Q.reverse).exists_hasDatum
  obtain ⟨h1, h2⟩ := (hasSides_iff hd).1 h
  obtain ⟨C, hC⟩ := exists_describes_of_succ h1 h2
  exact ⟨C, ((hasSides_and_isRecord_iff hd).2 hC).2, fun _ hD =>
    hD.unique ((hasSides_and_isRecord_iff hd).2 hC).2⟩

/-- **The record classifies.**  Two cobordisms between the same curves are diffeomorphic relative
to their ends, with orientations, exactly when they have the same record. -/
theorem equiv_iff_of_isRecord {C' : Cobordism O O'} (h : HasSides W P Q) (h' : HasSides W' P Q)
    (hC : IsRecord W P Q C) (hC' : IsRecord W' P Q C') : W.Equiv W' ↔ C = C' := by
  obtain ⟨d, hd⟩ := (MarkedSurface.ofBordism W P Q.reverse).exists_hasDatum
  have hCd := (hasSides_and_isRecord_iff hd).1 ⟨h, hC⟩
  constructor
  · intro hW
    have hd' := hd.of_equiv (MarkedSurface.ofBordism_equiv P Q.reverse hW)
    exact ((hasSides_and_isRecord_iff hd').2 hCd).2.unique hC'
  · rintro rfl
    obtain ⟨d', hd'⟩ := (MarkedSurface.ofBordism W' P Q.reverse).exists_hasDatum
    obtain ⟨f⟩ := ((hasSides_and_isRecord_iff hd').1 ⟨h', hC'⟩).nonempty_iso hCd
    exact MarkedSurface.equiv_of_ofBordism (hd.equiv (hd'.of_iso f))

end Surface

end Checks.AbstractCobordism
