/-
The differential algebra of a pointed matched circle.
-/
import Canon.BorderedFloer.PointedMatchedCircle
import Canon.Lemmas.BorderedFloer.StrandsDifferential
import Canon.Lemmas.BorderedFloer.StrandsHorizontal
import Mathlib.Algebra.Algebra.NonUnitalSubalgebra

/-!
# The algebra of a pointed matched circle

A diagram on the `4k` points of a pointed matched circle is a section when it takes at most one
point of each pair at either end.  The algebra `A(Z)` consists of those combinations of sections
whose coefficients do not change when a horizontal strand moves to the other point of its pair.

## Main definitions

* `BorderedFloer.MatchedAlgebra Z`: the algebra `A(Z)`, a ring with a differential.
* `BorderedFloer.MatchedAlgebra.idempotent`: the idempotent `I(s)`.
* `BorderedFloer.MatchedAlgebra.chordElement`: the element `a(ρ)` of a set of Reeb chords.
* `BorderedFloer.MatchedAlgebra.coeffAt`: the coefficient of `I(s) a(ρ)` in an element.
-/

namespace BorderedFloer

open Finset Strand

namespace PointedMatchedCircle

variable {k : ℕ} (Z : PointedMatchedCircle k)

/-- A diagram takes at most one point of each pair at each of its two ends. -/
def IsSection (f : Strand (4 * k)) : Prop :=
  Set.InjOn Z.matching f.source ∧ Set.InjOn Z.matching f.target

/-- An element is supported on sections, and its coefficients do not change when a horizontal
strand moves to the other point of its pair. -/
def IsMatched (a : StrandsAlgebra (4 * k)) : Prop :=
  (∀ f, a f ≠ 0 → Z.IsSection f) ∧
    ∀ f q, Z.IsSection f → f.1 q = some q → a (f.exchange q (Z.partner q)) = a f

variable {Z}

/-- The partner of a horizontal point of a section is free at both ends. -/
theorem IsSection.partner_notMem {f : Strand (4 * k)} (hf : Z.IsSection f) {q : Fin (4 * k)}
    (hq : f.1 q = some q) : Z.partner q ∉ f.source ∧ Z.partner q ∉ f.target :=
  ⟨fun h => Z.partner_ne q (hf.1 h (mem_source.2 ⟨q, hq⟩) (Z.matching_partner q)),
    fun h => Z.partner_ne q (hf.2 h (mem_target.2 ⟨q, hq⟩) (Z.matching_partner q))⟩

/-- Moving a horizontal strand to the other point of its pair gives a section again. -/
theorem IsSection.exchange {f : Strand (4 * k)} (hf : Z.IsSection f) {q : Fin (4 * k)}
    (hq : f.1 q = some q) : Z.IsSection (f.exchange q (Z.partner q)) := by
  obtain ⟨hs, ht⟩ := hf.partner_notMem hq
  obtain ⟨-, -, -, es, et⟩ := exchange_spec hq hs ht
  have key : ∀ S : Finset (Fin (4 * k)), Set.InjOn Z.matching S → q ∈ S →
      Set.InjOn Z.matching ↑(insert (Z.partner q) (S.erase q)) := fun S hS hqS a ha b hb h => by
    simp only [Finset.coe_insert, Finset.coe_erase, Set.mem_insert_iff, Set.mem_sdiff,
      Finset.mem_coe, Set.mem_singleton_iff] at ha hb
    rcases ha with rfl | ⟨ha, ha'⟩ <;> rcases hb with rfl | ⟨hb, hb'⟩
    · rfl
    · exact absurd (hS hb hqS (h.symm.trans (Z.matching_partner q))) hb'
    · exact absurd (hS ha hqS (h.trans (Z.matching_partner q))) ha'
    · exact hS ha hb h
  exact ⟨es ▸ key _ hf.1 (mem_source.2 ⟨q, hq⟩), et ▸ key _ hf.2 (mem_target.2 ⟨q, hq⟩)⟩

/-- A composite is a section when its two ends are. -/
theorem isSection_comp_iff {f g : Strand (4 * k)} (h : f.target = g.source) :
    Z.IsSection (f.comp g) ↔
      Set.InjOn Z.matching f.source ∧ Set.InjOn Z.matching g.target := by
  rw [IsSection, (target_comp h).1, (target_comp h).2]

/-- Matched elements are closed under products. -/
theorem IsMatched.mul {a b : StrandsAlgebra (4 * k)} (ha : Z.IsMatched a) (hb : Z.IsMatched b) :
    Z.IsMatched (a * b) := by
  refine ⟨fun h hh => ?_, fun h q hsec hq => ?_⟩
  · rw [StrandsAlgebra.mul_apply] at hh
    obtain ⟨f, -, hf⟩ := Finset.exists_ne_zero_of_sum_ne_zero hh
    obtain ⟨g, -, hg⟩ := Finset.exists_ne_zero_of_sum_ne_zero hf
    rw [ne_eq, ite_eq_right_iff, Classical.not_imp] at hg
    obtain ⟨⟨hc, rfl⟩, hne⟩ := hg
    exact (isSection_comp_iff hc.1).2
      ⟨(ha.1 f (left_ne_zero_of_mul hne)).1, (hb.1 g (right_ne_zero_of_mul hne)).2⟩
  · let S : Strand (4 * k) → Finset (Strand (4 * k) × Strand (4 * k)) := fun h =>
      univ.filter fun p => (Composable p.1 p.2 ∧ p.1.comp p.2 = h) ∧ a p.1 * b p.2 ≠ 0
    have hsum : ∀ h, (a * b) h = ∑ p ∈ S h, a p.1 * b p.2 := fun h => by
      rw [StrandsAlgebra.mul_apply, ← Fintype.sum_prod_type']
      simp only [S, Finset.sum_filter]
      refine Finset.sum_congr rfl fun p _ => ?_
      split_ifs <;> simp_all
      tauto
    have fwd : ∀ h' r, h'.1 r = some r → ∀ p ∈ S h',
        (p.1.exchange r (Z.partner r), p.2.exchange r (Z.partner r)) ∈
            S (h'.exchange r (Z.partner r)) ∧
          (p.1.exchange r (Z.partner r)).exchange (Z.partner r) r = p.1 ∧
          (p.2.exchange r (Z.partner r)).exchange (Z.partner r) r = p.2 ∧
          a (p.1.exchange r (Z.partner r)) * b (p.2.exchange r (Z.partner r)) = a p.1 * b p.2 := by
      rintro h' r hr ⟨f, g⟩ hp
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      obtain ⟨⟨hc, rfl⟩, hne⟩ := hp
      have hsf := ha.1 f (left_ne_zero_of_mul hne)
      have hsg := hb.1 g (right_ne_zero_of_mul hne)
      obtain ⟨hf, hg⟩ := horizontal_of_comp hr
      obtain ⟨s₁, t₁⟩ := hsf.partner_notMem hf
      obtain ⟨s₂, t₂⟩ := hsg.partner_notMem hg
      obtain ⟨e, ec⟩ := exchange_comp hf hg hc.1 s₁ t₁ t₂
      have hval := congrArg₂ (· * ·) (ha.2 f r hsf hf) (hb.2 g r hsg hg)
      exact ⟨⟨⟨ec hc, e⟩, hval.symm ▸ hne⟩, (exchange_spec hf s₁ t₁).2.2.1,
        (exchange_spec hg s₂ t₂).2.2.1, hval⟩
    have hq' : (h.exchange q (Z.partner q)).1 (Z.partner q) = some (Z.partner q) :=
      if_pos rfl
    obtain ⟨hs, ht⟩ := hsec.partner_notMem hq
    have hback : (h.exchange q (Z.partner q)).exchange (Z.partner q) (Z.partner (Z.partner q))
        = h := by rw [Z.partner_partner]; exact (exchange_spec hq hs ht).2.2.1
    rw [hsum, hsum]
    refine Eq.symm (Finset.sum_nbij'
      (fun p => (p.1.exchange q (Z.partner q), p.2.exchange q (Z.partner q)))
      (fun p => (p.1.exchange (Z.partner q) (Z.partner (Z.partner q)),
        p.2.exchange (Z.partner q) (Z.partner (Z.partner q))))
      (fun p hp => (fwd h q hq p hp).1) (fun p hp => ?_) (fun p hp => ?_) (fun p hp => ?_)
      fun p hp => (fwd h q hq p hp).2.2.2.symm)
    · exact hback ▸ (fwd _ _ hq' p hp).1
    · rw [Z.partner_partner]
      exact Prod.ext (fwd h q hq p hp).2.1 (fwd h q hq p hp).2.2.1
    · obtain ⟨-, e1, e2, -⟩ := fwd _ _ hq' p hp
      rw [Z.partner_partner] at e1 e2 ⊢
      exact Prod.ext e1 e2

/-- Matched elements are closed under the differential. -/
theorem IsMatched.differential {a : StrandsAlgebra (4 * k)} (ha : Z.IsMatched a) :
    Z.IsMatched (StrandsAlgebra.differential a) := by
  have eq : ∀ {f h : Strand (4 * k)} {σ} (hσ : σ ∈ inversions f.value),
      (fun m => f.1 (Equiv.swap σ.1 σ.2 m)) = h.1 → f.smooth σ hσ = h :=
    fun _ e => Subtype.ext e
  refine ⟨fun h hh => ?_, fun h q hsec hq => ?_⟩
  · rw [StrandsAlgebra.differential_apply] at hh
    obtain ⟨f, -, hf⟩ := Finset.exists_ne_zero_of_sum_ne_zero hh
    obtain ⟨σ, hσ, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hf
    rw [ne_eq, ite_eq_right_iff, Classical.not_imp] at hne
    obtain ⟨hs, ht⟩ := smooth_source_target f hσ
    rw [← eq hσ hne.1.1]
    exact ⟨hs ▸ (ha.1 f hne.2).1, ht ▸ (ha.1 f hne.2).2⟩
  · let S : Strand (4 * k) → Finset (Strand (4 * k) × (Fin (4 * k) × Fin (4 * k))) := fun h =>
      univ.filter fun p => p.2 ∈ inversions p.1.value ∧
        (fun m => p.1.1 (Equiv.swap p.2.1 p.2.2 m)) = h.1 ∧ h.inv + 1 = p.1.inv ∧ a p.1 ≠ 0
    have hsum : ∀ h, StrandsAlgebra.differential a h = ∑ p ∈ S h, a p.1 := fun h => by
      simp only [S]
      rw [StrandsAlgebra.differential_apply, Finset.sum_filter, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [← Finset.sum_filter, ← Finset.sum_filter]
      refine (Finset.sum_subset (fun σ hσ => ?_) (fun σ hσ hσ' => ?_)).symm
      · rw [Finset.mem_filter] at hσ ⊢
        exact ⟨hσ.2.1, hσ.2.2.1, hσ.2.2.2.1⟩
      · rw [Finset.mem_filter] at hσ hσ'
        exact of_not_not fun hne => hσ' ⟨Finset.mem_univ _, hσ.1, hσ.2.1, hσ.2.2, hne⟩
    have fwd : ∀ h' r, h'.1 r = some r → ∀ p ∈ S h',
        (p.1.exchange r (Z.partner r), p.2) ∈ S (h'.exchange r (Z.partner r)) ∧
          (p.1.exchange r (Z.partner r)).exchange (Z.partner r) r = p.1 ∧
          a (p.1.exchange r (Z.partner r)) = a p.1 := by
      rintro h' r hr ⟨f, σ⟩ hp
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      obtain ⟨hσ, he, hd, hne⟩ := hp
      have hsf := ha.1 f hne
      have hfix : f.1 (Equiv.swap σ.1 σ.2 r) = some r := (congrFun he r).trans hr
      have hne' := ne_of_isInversion hσ hfix
      have hf : f.1 r = some r := by
        rwa [Equiv.swap_apply_of_ne_of_ne hne'.1.symm hne'.2.symm] at hfix
      obtain ⟨s₁, t₁⟩ := hsf.partner_notMem hf
      obtain ⟨hσ', e, ed⟩ := exchange_smooth hσ hf hne' s₁ t₁
      rw [eq hσ he] at e ed
      exact ⟨⟨hσ', congrArg Subtype.val e, ed hd, (ha.2 f r hsf hf).symm ▸ hne⟩,
        (exchange_spec hf s₁ t₁).2.2.1, ha.2 f r hsf hf⟩
    have hq' : (h.exchange q (Z.partner q)).1 (Z.partner q) = some (Z.partner q) :=
      if_pos rfl
    obtain ⟨hs, ht⟩ := hsec.partner_notMem hq
    have hback : (h.exchange q (Z.partner q)).exchange (Z.partner q) (Z.partner (Z.partner q))
        = h := by rw [Z.partner_partner]; exact (exchange_spec hq hs ht).2.2.1
    rw [hsum, hsum]
    refine Eq.symm (Finset.sum_nbij' (fun p => (p.1.exchange q (Z.partner q), p.2))
      (fun p => (p.1.exchange (Z.partner q) (Z.partner (Z.partner q)), p.2))
      (fun p hp => (fwd h q hq p hp).1) (fun p hp => ?_) (fun p hp => ?_) (fun p hp => ?_)
      fun p hp => (fwd h q hq p hp).2.2.symm)
    · exact hback ▸ (fwd _ _ hq' p hp).1
    · rw [Z.partner_partner]
      exact Prod.ext (fwd h q hq p hp).2.1 rfl
    · obtain ⟨-, e1, -⟩ := fwd _ _ hq' p hp
      rw [Z.partner_partner] at e1 ⊢
      exact Prod.ext e1 rfl

variable (Z) in
/-- The elements of `A(Z)` among those of the strands algebra. -/
def matchedSubalgebra : NonUnitalSubalgebra (ZMod 2) (StrandsAlgebra (4 * k)) where
  carrier := {a | Z.IsMatched a}
  zero_mem' := ⟨fun _ h => absurd rfl h, fun _ _ _ _ => rfl⟩
  add_mem' {a b} ha hb := by
    refine ⟨fun f hf => ?_, fun f q hs hq => congrArg₂ (· + ·) (ha.2 f q hs hq) (hb.2 f q hs hq)⟩
    by_cases h : a f = 0
    · exact hb.1 f (by simpa [h] using hf)
    · exact ha.1 f h
  mul_mem' := IsMatched.mul
  smul_mem' c a ha :=
    ⟨fun f hf => ha.1 f (right_ne_zero_of_mul hf),
      fun f q hs hq => congrArg (c * ·) (ha.2 f q hs hq)⟩

end PointedMatchedCircle

/-- The *algebra* `A(Z)` of a pointed matched circle: the combinations of sections in
`⊕ᵢ A(4k, i)` whose coefficients do not change when a horizontal strand moves to the other point
of its pair.

See more: lot-bordered-heegaard-floer p.31
Convention: all summands `A(Z, i)` together, with the maximal idempotent the sum of `I(s)` over all sets `s` of pairs, of any size. -/
def MatchedAlgebra {k : ℕ} (Z : PointedMatchedCircle k) : Type :=
  ↥Z.matchedSubalgebra

namespace MatchedAlgebra

open PointedMatchedCircle

variable {k : ℕ} {Z : PointedMatchedCircle k}

instance : NonUnitalRing (MatchedAlgebra Z) :=
  inferInstanceAs (NonUnitalRing ↥Z.matchedSubalgebra)

instance : Module (ZMod 2) (MatchedAlgebra Z) :=
  inferInstanceAs (Module (ZMod 2) ↥Z.matchedSubalgebra)

/-- An element of `A(Z)` as an element of the strands algebra. -/
def toStrands (a : MatchedAlgebra Z) : StrandsAlgebra (4 * k) :=
  Subtype.val a

/-- An element is determined by its coefficients. -/
theorem toStrands_injective :
    Function.Injective (toStrands : MatchedAlgebra Z → StrandsAlgebra (4 * k)) :=
  Subtype.val_injective

/-- The coefficients of an element are matched. -/
theorem isMatched (a : MatchedAlgebra Z) : Z.IsMatched a.toStrands :=
  a.2

/-- Making an element of `A(Z)`. -/
def mk (a : StrandsAlgebra (4 * k)) (h : Z.IsMatched a) : MatchedAlgebra Z :=
  ⟨a, h⟩

/-- The indicator of an invariant set of sections is matched. -/
theorem isMatched_indicator {P : Strand (4 * k) → Prop} [DecidablePred P]
    (hP : ∀ f, P f → Z.IsSection f)
    (hinv : ∀ f q, Z.IsSection f → f.1 q = some q → (P (f.exchange q (Z.partner q)) ↔ P f)) :
    Z.IsMatched fun f => if P f then 1 else 0 :=
  ⟨fun f hf => hP f (by by_contra h; exact hf (if_neg h)),
    fun f q hs hq => if_congr (hinv f q hs hq) rfl rfl⟩

/-- An exchange in a section keeps the moving strands. -/
theorem moving_exchange {f : Strand (4 * k)} (hf : Z.IsSection f) {q : Fin (4 * k)}
    (hq : f.1 q = some q) : (f.exchange q (Z.partner q)).moving = f.moving :=
  exchange_moving hq (hf.partner_notMem hq).1 (hf.partner_notMem hq).2

open Classical in
/-- The element `a(ρ)` of a set `ρ` of Reeb chords, given by their two ends: the sum of the
sections whose moving strands are exactly these chords.

See more: lot-bordered-heegaard-floer p.31
Convention: the sum over all numbers of strands, as for the maximal idempotent; it is zero if a pair in `ρ` is no chord because it does not go up. -/
noncomputable def chordElement (Z : PointedMatchedCircle k)
    (ρ : Finset (Fin (4 * k) × Fin (4 * k))) : MatchedAlgebra Z :=
  mk (fun f => if Z.IsSection f ∧ f.moving = ρ then 1 else 0)
    (isMatched_indicator (fun _ h => h.1) fun f q hs hq => by
      simp [hs, hs.exchange hq, moving_exchange hs hq])

noncomputable instance : One (MatchedAlgebra Z) :=
  ⟨chordElement Z ∅⟩

/-- An exchange in a section keeps the pairs at the initial end. -/
theorem image_exchange {f : Strand (4 * k)} (hf : Z.IsSection f) {q : Fin (4 * k)}
    (hq : f.1 q = some q) :
    (f.exchange q (Z.partner q)).source.image Z.matching = f.source.image Z.matching := by
  obtain ⟨-, -, -, es, -⟩ := exchange_spec hq (hf.partner_notMem hq).1 (hf.partner_notMem hq).2
  rw [es, Finset.image_insert, Z.matching_partner, ← Finset.image_insert,
    Finset.insert_erase (mem_source.2 ⟨q, hq⟩)]

open Classical in
/-- The idempotent `I(s)`: the sum of the horizontal diagrams on the sections over `s`.

See more: lot-bordered-heegaard-floer p.31 -/
noncomputable def idempotent (Z : PointedMatchedCircle k) (s : Finset (Fin (2 * k))) :
    MatchedAlgebra Z :=
  mk (fun f => if Z.IsSection f ∧ f.IsHorizontal ∧ f.source.image Z.matching = s then 1 else 0)
    (isMatched_indicator (fun _ h => h.1) fun f q hs hq => by
      simp [hs, hs.exchange hq, image_exchange hs hq, ← moving_eq_empty, moving_exchange hs hq])

/-- The horizontal sections are a left unit. -/
protected theorem one_mul' (a : MatchedAlgebra Z) : 1 * a = a := by
  classical
  apply toStrands_injective
  refine Eq.trans ?_ (_root_.one_mul a.toStrands)
  change (1 : MatchedAlgebra Z).toStrands * a.toStrands = _
  ext h
  simp only [StrandsAlgebra.mul_apply]
  refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun g _ => ?_
  split_ifs with hc
  · by_cases hg : a.toStrands g = 0
    · simp [hg]
    · refine congrArg (· * _) (if_congr ?_ rfl rfl)
      rw [moving_eq_empty]
      refine ⟨And.right, fun hf => ⟨?_, hf⟩⟩
      have hsg := ((isMatched a).1 g hg).1
      rw [← hc.1.1, hf.eq_idStrand, (target_idStrand _).1] at hsg
      rw [hf.eq_idStrand, IsSection, (target_idStrand _).1, (target_idStrand _).2.1]
      exact ⟨hsg, hsg⟩
  · rfl

/-- The horizontal sections are a right unit. -/
protected theorem mul_one' (a : MatchedAlgebra Z) : a * 1 = a := by
  classical
  apply toStrands_injective
  refine Eq.trans ?_ (_root_.mul_one a.toStrands)
  change a.toStrands * (1 : MatchedAlgebra Z).toStrands = _
  ext h
  simp only [StrandsAlgebra.mul_apply]
  refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun g _ => ?_
  split_ifs with hc
  · by_cases hf : a.toStrands f = 0
    · simp [hf]
    · refine congrArg (_ * ·) (if_congr ?_ rfl rfl)
      rw [moving_eq_empty]
      refine ⟨And.right, fun hg => ⟨?_, hg⟩⟩
      have hsf := ((isMatched a).1 f hf).2
      rw [hc.1.1, hg.eq_idStrand, (target_idStrand _).2.1] at hsf
      rw [hg.eq_idStrand, IsSection, (target_idStrand _).1, (target_idStrand _).2.1]
      exact ⟨hsf, hsf⟩
  · rfl

noncomputable instance : Ring (MatchedAlgebra Z) :=
  { (inferInstance : NonUnitalRing (MatchedAlgebra Z)),
    (inferInstance : One (MatchedAlgebra Z)) with
    one_mul := MatchedAlgebra.one_mul'
    mul_one := MatchedAlgebra.mul_one' }

noncomputable instance : Algebra (ZMod 2) (MatchedAlgebra Z) :=
  Algebra.ofModule
    (fun c a b => toStrands_injective (smul_mul_assoc c a.toStrands b.toStrands))
    fun c a b => toStrands_injective (mul_smul_comm c a.toStrands b.toStrands)

/-- The differential of `A(Z)`: that of the strands algebra, which preserves it.

See more: lot-bordered-heegaard-floer p.31 -/
def differential : MatchedAlgebra Z →ₗ[ZMod 2] MatchedAlgebra Z where
  toFun a := mk (StrandsAlgebra.differential a.toStrands) (isMatched a).differential
  map_add' a b := toStrands_injective (map_add StrandsAlgebra.differential a.toStrands b.toStrands)
  map_smul' c a := toStrands_injective (map_smul StrandsAlgebra.differential c a.toStrands)

/-- The differential squares to zero. -/
theorem differential_differential (a : MatchedAlgebra Z) : differential (differential a) = 0 :=
  toStrands_injective (StrandsAlgebra.differential_differential a.toStrands)

/-- The differential is a derivation. -/
theorem differential_mul (a b : MatchedAlgebra Z) :
    differential (a * b) = differential a * b + a * differential b :=
  toStrands_injective (StrandsAlgebra.differential_mul a.toStrands b.toStrands)

open Classical in
/-- The coefficient of `I(s) a(ρ)` in an element: its coefficient at any section over `s` at the
initial end whose moving strands are the chords of `ρ`, and zero when there is none. -/
noncomputable def coeffAt (a : MatchedAlgebra Z) (s : Finset (Fin (2 * k)))
    (ρ : Finset (Fin (4 * k) × Fin (4 * k))) : ZMod 2 :=
  if h : ∃ f, Z.IsSection f ∧ f.moving = ρ ∧ f.source.image Z.matching = s then
    a.toStrands h.choose
  else 0

/-- The coefficient does not depend on the section chosen. -/
theorem apply_eq_apply (a : MatchedAlgebra Z) {f g : Strand (4 * k)} (hf : Z.IsSection f)
    (hg : Z.IsSection g) (hm : f.moving = g.moving)
    (hs : f.source.image Z.matching = g.source.image Z.matching) :
    a.toStrands f = a.toStrands g := by
  have hmov : ∀ i j, i ≠ j → (f.1 i = some j ↔ g.1 i = some j) := fun i j hij => by
    simpa [moving, hij] using congrArg (fun S => (i, j) ∈ S) hm
  generalize hd : (univ.filter fun q => f.1 q = some q ∧ g.1 q ≠ some q).card = d
  induction d using Nat.strong_induction_on generalizing f with
  | _ d ih =>
    by_cases hD : ∃ q, f.1 q = some q ∧ g.1 q ≠ some q
    · obtain ⟨q, hq, hgq⟩ := hD
      obtain ⟨p, hp, hpq⟩ := Finset.mem_image.1
        (hs ▸ Finset.mem_image_of_mem _ (mem_source.2 ⟨q, hq⟩))
      obtain ⟨j, hj⟩ := mem_source.1 hp
      obtain ⟨hfs, hft⟩ := hf.partner_notMem hq
      have hpp : p = Z.partner q := by
        refine (Z.eq_or_eq_partner hpq).resolve_left ?_
        rintro rfl
        by_cases e : p = j
        · exact hgq (e ▸ hj)
        · exact e (Option.some.inj (hq.symm.trans ((hmov p j e).2 hj)))
      subst hpp
      have hgp : g.1 (Z.partner q) = some (Z.partner q) := by
        by_cases e : Z.partner q = j
        · rwa [← e] at hj
        · exact absurd (mem_source.2 ⟨j, (hmov _ j e).2 hj⟩) hfs
      rw [← (isMatched a).2 f q hf hq]
      refine ih _ ?_ (hf.exchange hq) ((moving_exchange hf hq).trans hm)
        ((image_exchange hf hq).trans hs) (fun i j hij => ?_) rfl
      · rw [← hd]
        refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun m hm' => ?_).2
          ⟨q, by simp [hq, hgq], ?_⟩)
        · rw [Finset.mem_filter] at hm' ⊢
          simp only [Finset.mem_univ, true_and, exchange_apply] at hm' ⊢
          obtain ⟨h1, h2⟩ := hm'
          split_ifs at h1 with e1 e2
          · exact absurd (e1 ▸ hgp) h2
          · exact ⟨h1, h2⟩
        · rw [Finset.mem_filter]
          simp [exchange_apply, (Z.partner_ne q).symm]
      · simpa [moving, hij] using congrArg (fun S => (i, j) ∈ S)
          ((moving_exchange hf hq).trans hm)
    · push Not at hD
      have hle : ∀ i j, f.1 i = some j → g.1 i = some j := fun i j h => by
        by_cases e : i = j
        · subst e; exact hD i h
        · exact (hmov i j e).1 h
      refine congrArg a.toStrands (Strand.ext fun i => ?_)
      rcases h : f.1 i with _ | j
      · rcases h' : g.1 i with _ | j'
        · rfl
        · obtain ⟨i', hi', he⟩ := Finset.mem_image.1
            (hs.symm ▸ Finset.mem_image_of_mem _ (mem_source.2 ⟨j', h'⟩))
          obtain ⟨j'', hj''⟩ := mem_source.1 hi'
          obtain rfl := hg.1 (mem_source.2 ⟨j'', hle _ _ hj''⟩) (mem_source.2 ⟨j', h'⟩) he
          simp [h] at hj''
      · exact (hle i j h).symm

/-- The coefficient of `I(s) a(ρ)` is the coefficient at any such section. -/
theorem coeffAt_eq (a : MatchedAlgebra Z) {f : Strand (4 * k)} (hf : Z.IsSection f) :
    a.coeffAt (f.source.image Z.matching) f.moving = a.toStrands f := by
  have h : ∃ g, Z.IsSection g ∧ g.moving = f.moving ∧
      g.source.image Z.matching = f.source.image Z.matching := ⟨f, hf, rfl, rfl⟩
  rw [coeffAt, dif_pos h]
  exact apply_eq_apply a h.choose_spec.1 hf h.choose_spec.2.1 h.choose_spec.2.2

end MatchedAlgebra

end BorderedFloer
