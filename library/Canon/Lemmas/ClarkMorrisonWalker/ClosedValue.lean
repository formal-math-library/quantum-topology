/-
Disoriented cobordisms do not vanish modulo the local relations.
-/
import Canon.ClarkMorrisonWalker.Category
import Canon.Lemmas.ClarkMorrisonWalker.PluggedPicture

/-!
# The value of closed disoriented surfaces modulo two

Over a ring mapping to the field with two elements a closed surface has the value one if each of its components,
seams forgotten, is a sphere with one dot, and zero otherwise.  This kills every local relation put
anywhere, so the empty surface does not vanish in the disoriented cobordism category, and it is no
combination of cobordisms of nonzero degree.

## Main results

* `ClarkMorrisonWalker.DisCob.ofCobordism_notMem_ofDegree`;
* `ClarkMorrisonWalker.DisCob.id_empty_notMem_ofDegree`, `DisCob.id_empty_ne_zero`.
-/

namespace ClarkMorrisonWalker

open Sum CategoryTheory LocalPicture

namespace DisorientedSurface

variable {U M : DisorientedSmoothing}
  (a : DisorientedSurface DisorientedSmoothing.empty (U.disjointUnion M))
  (b : DisorientedSurface U DisorientedSmoothing.empty) (P : DisorientedSurface M DisorientedSmoothing.empty)

/-- The weight of a plugged surface, read on any model of its components. -/
theorem closedWeight_plug_eq {G : Type} (π : a.Outside b ⊕ P.Component → G)
    (hπ : ∀ e, π (inl (a.outsideAt b e)) = π (inr (P.lowerPoint e))) (σ : G → a.Plug b P)
    (h₁ : ∀ p, σ (π p) = Quot.mk _ p)
    (h₂ : ∀ g, Quot.lift π (by rintro _ _ ⟨e, rfl, rfl⟩; exact hπ e) (σ g) = g) :
    (a.plug b P).closedWeight = componentsWeight (a.eulerChar + b.eulerChar + P.eulerChar)
      (fiberSum (Sum.elim (a.outsideDots b) P.dotsOn) π) := by
  rw [a.closedWeight_plug b P]
  let e : a.Plug b P ≃ G :=
    ⟨Quot.lift π (by rintro _ _ ⟨e, rfl, rfl⟩; exact hπ e), σ,
      fun c => Quot.inductionOn c h₁, h₂⟩
  exact componentsWeight_equiv e _ _ _ fun c => fiberSum_read e _ π (Quot.mk _) (fun _ => rfl) c

/-- Connected pictures of one Euler characteristic and number of dots plug alike. -/
theorem closedWeight_plug_congr {P' : DisorientedSurface M DisorientedSmoothing.empty}
    [Subsingleton P.Component] [Subsingleton P'.Component] [Nonempty P.Component]
    [Nonempty P'.Component] (hχ : P.eulerChar = P'.eulerChar)
    (hd : ∑ᶠ r, P.dots r = ∑ᶠ r, P'.dots r) :
    (a.plug b P).closedWeight = (a.plug b P').closedWeight := by
  rw [a.closedWeight_plug b P, a.closedWeight_plug b P', hχ]
  let f : P.Component ≃ P'.Component :=
    ⟨fun _ => Classical.arbitrary _, fun _ => Classical.arbitrary _,
      fun _ => Subsingleton.elim _ _, fun _ => Subsingleton.elim _ _⟩
  let e : a.Plug b P ≃ a.Plug b P' := Quot.congr ((Equiv.refl _).sumCongr f) fun p q => by
    constructor
    · rintro ⟨e, rfl, rfl⟩
      exact ⟨e, rfl, congrArg inr (Subsingleton.elim _ _)⟩
    · rintro ⟨e, hp, hq⟩
      exact ⟨e, ((Equiv.refl _).sumCongr f).injective (hp.trans rfl),
        ((Equiv.refl _).sumCongr f).injective (hq.trans (congrArg inr (Subsingleton.elim _ _)))⟩
  refine componentsWeight_equiv e _ _ _ fun c => ?_
  rw [plugDots, plugDots, ← fiberSum_equiv ((Equiv.refl _).sumCongr f) e
    (Sum.elim (a.outsideDots b) P'.dotsOn) (Quot.mk _) (Quot.mk _) (fun _ => rfl) c]
  refine congrArg (fun d => fiberSum d _ c) (funext ?_)
  rintro (k | k)
  · rfl
  · show P'.dotsOn (f k) = P.dotsOn k
    have h₁ : ∀ r, P.compOf r = k := fun r => Subsingleton.elim _ _
    have h₂ : ∀ r, P'.compOf r = f k := fun r => Subsingleton.elim _ _
    simp only [dotsOn, fiberSum, h₁, h₂, if_true, hd]

end DisorientedSurface

namespace ClosedValue

open DisorientedSurface

variable {U : DisorientedSmoothing}

/-- A surface whose regions are all one has one component. -/
theorem subsingleton_component {S T : DisorientedSmoothing} (Y : DisorientedSurface S T)
    [Subsingleton Y.Region] : Subsingleton Y.Component :=
  ⟨fun p q => Quot.inductionOn p fun x => Quot.inductionOn q fun y =>
    congrArg _ (Subsingleton.elim x y)⟩

/-- Discs are components of their own. -/
def discsComponent (C : Type) [Finite C] (d : C → ℕ) :
    ((discs C).withDots d).Component ≃ C where
  toFun := Quot.lift id fun _ _ h => h.choose.elim
  invFun := Quot.mk _
  left_inv c := Quot.inductionOn c fun _ => rfl
  right_inv _ := rfl

/-- Discs plugged in only move the dots to the components outside. -/
theorem closedWeight_plug_discs {C : Type} [Finite C]
    (a : DisorientedSurface DisorientedSmoothing.empty (U.disjointUnion (DisorientedSmoothing.ofCircles C)))
    (b : DisorientedSurface U DisorientedSmoothing.empty) (d : C → ℕ) :
    (a.plug b ((discs C).withDots d)).closedWeight =
      componentsWeight (a.eulerChar + b.eulerChar + Nat.card C) fun k =>
        a.outsideDots b k + fiberSum d (fun c => a.outsideAt b (inl c)) k := by
  let P := ((discs C).withDots d)
  let π : a.Outside b ⊕ P.Component → a.Outside b :=
    Sum.elim id fun c => a.outsideAt b (inl (discsComponent C d c))
  have hχ : P.eulerChar = Nat.card C := by
    rw [eulerChar, natCard_entry]
    have := Fintype.ofFinite C
    show ∑ᶠ _r : C, (1 : ℤ) - ((Nat.card PEmpty + Nat.card PEmpty : ℕ) : ℤ) = _
    simp [finsum_eq_sum_of_fintype]
  have hπ : ∀ e, π (inl (a.outsideAt b e)) = π (inr (P.lowerPoint e)) := by
    rintro (c | m)
    · rfl
    · exact m.elim PEmpty.elim PEmpty.elim
  rw [a.closedWeight_plug_eq b P π hπ (fun k => Quot.mk _ (inl k)) ?_ fun k => rfl, hχ]
  · refine congrArg (componentsWeight _) (funext fun k => ?_)
    rw [fiberSum_elim]
    refine congrArg₂ (· + ·) (fiberSum_equiv_self' _ (Equiv.refl _) k) ?_
    refine (fiberSum_fiberSum d P.compOf (π ∘ inr) k).trans ?_
    rfl
  · rintro (k | c)
    · rfl
    · induction c using Quot.ind with
      | mk c => exact Quot.sound ⟨inl c, rfl, rfl⟩

/-- A sphere plugged in keeps the weight if it has one dot and kills it otherwise. -/
theorem closedWeight_plug_sphere
    (a : DisorientedSurface DisorientedSmoothing.empty (U.disjointUnion DisorientedSmoothing.empty))
    (b : DisorientedSurface U DisorientedSmoothing.empty) (d : ℕ) :
    (a.plug b (sphere.withDots fun _ => d)).closedWeight =
      if d = 1 then (a.plug b (DisorientedSurface.product _)).closedWeight
      else 0 := by
  classical
  let P := (sphere.withDots fun _ => d)
  let Q := (DisorientedSurface.product DisorientedSmoothing.empty)
  have hM : IsEmpty DisorientedSmoothing.empty.Point :=
    ⟨fun p => p.elim PEmpty.elim (Sum.elim PEmpty.elim PEmpty.elim)⟩
  have hQ : IsEmpty Q.Component :=
    ⟨fun c => Quot.inductionOn c fun r => r.elim PEmpty.elim fun x => x.1.elim⟩
  rw [a.closedWeight_plug_eq b Q (Sum.elim id isEmptyElim) isEmptyElim
    (fun k => Quot.mk _ (inl k)) (by rintro (k | c); · rfl
                                     exact isEmptyElim c) fun k => rfl,
    a.closedWeight_plug_eq b P (id : a.Outside b ⊕ P.Component → _) isEmptyElim (Quot.mk _)
      (fun _ => rfl) fun _ => rfl]
  have hP : P.eulerChar = 2 := by
    rw [eulerChar, natCard_entry]
    show ∑ᶠ _r : Unit, (2 : ℤ) - ((Nat.card PEmpty + Nat.card PEmpty : ℕ) : ℤ) = 2
    simp [finsum_eq_sum_of_fintype]
  have hQ' : Q.eulerChar = 0 := eulerChar_product _
  let u : P.Component := P.compOf ()
  have hu : ∀ c, c = u := fun c => Quot.inductionOn c fun _ => rfl
  have hcard : Nat.card (a.Outside b ⊕ P.Component) = Nat.card (a.Outside b) + 1 := by
    rw [Nat.card_sum, Nat.card_eq_one_iff_exists.2 ⟨u, hu⟩]
  have hdu : P.dotsOn u = d := by
    show fiberSum (fun _ : Unit => d) P.compOf u = d
    simp [fiberSum, hu, finsum_eq_sum_of_fintype]
  have f₁ : ∀ k, fiberSum (Sum.elim (a.outsideDots b) P.dotsOn)
      (id : a.Outside b ⊕ P.Component → _) k = Sum.elim (a.outsideDots b) P.dotsOn k := fun k =>
    fiberSum_equiv_self' _ (Equiv.refl _) k
  have f₂ : ∀ k, fiberSum (Sum.elim (a.outsideDots b) Q.dotsOn) (Sum.elim id isEmptyElim) k =
      a.outsideDots b k := fun k => by
    rw [fiberSum_elim]
    refine (congrArg₂ (· + ·) (fiberSum_equiv_self' _ (Equiv.refl _) k) ?_).trans (add_zero _)
    exact finsum_eq_zero_of_forall_eq_zero fun c => hQ.elim c
  unfold componentsWeight
  simp only [hP, hQ', f₁, f₂, hcard]
  split_ifs with hA hd hB hd hB <;> try rfl
  · exact absurd ⟨by have := hA.1; push_cast at this; omega, fun k => hA.2 (inl k)⟩ hB
  · exact absurd ((hdu.symm.trans (hA.2 (inr u)))) hd
  · refine absurd ⟨by have := hB.1; push_cast; omega, ?_⟩ hA
    rintro (k | c)
    · exact hB.2 k
    · rw [hu c]
      exact hdu.trans hd

/-- A disc with two dots plugged in kills. -/
theorem closedWeight_plug_twoDots
    (a : DisorientedSurface DisorientedSmoothing.empty
      (U.disjointUnion (DisorientedSmoothing.ofCircles Unit)))
    (b : DisorientedSurface U DisorientedSmoothing.empty) :
    (a.plug b ((discs Unit).withDots fun _ => 2)).closedWeight = 0 := by
  classical
  erw [closedWeight_plug_discs (C := Unit) a b fun _ => 2]
  refine if_neg fun h => ?_
  have := h.2 (a.outsideAt b (inl ()))
  beta_reduce at this
  rw [show fiberSum (fun _ : Unit => 2) (fun c => a.outsideAt b (inl c))
    (a.outsideAt b (inl ())) = 2 by simp [fiberSum, finsum_eq_sum_of_fintype]] at this
  omega

/-- A tube plugged in weighs as the two ways of dotting one of two discs. -/
theorem closedWeight_plug_tube
    (a : DisorientedSurface DisorientedSmoothing.empty
      (U.disjointUnion (DisorientedSmoothing.ofCircles Bool)))
    (b : DisorientedSurface U DisorientedSmoothing.empty) :
    (a.plug b tube).closedWeight =
      (a.plug b ((discs Bool).withDots fun r : Bool => if r then 1 else 0)).closedWeight +
      (a.plug b ((discs Bool).withDots fun r : Bool => if r then 0 else 1)).closedWeight := by
  classical
  have := Fintype.ofFinite (a.Outside b)
  let k₁ := a.outsideAt b (inl true)
  let k₂ := a.outsideAt b (inl false)
  have htube : tube.eulerChar = 0 := by
    rw [eulerChar, natCard_entry]
    show ∑ᶠ _r : Unit, (0 : ℤ) - ((Nat.card PEmpty + Nat.card PEmpty : ℕ) : ℤ) = 0
    simp [finsum_eq_sum_of_fintype]
  have hdots : ∀ c, tube.dotsOn c = 0 := fun c =>
    (fiberSum_zero _ _ : fiberSum (fun _ : Unit => (0 : ℕ)) tube.compOf c = 0)
  have bound : a.eulerChar + b.eulerChar + 2 ≤ 2 * (Nat.card (a.Outside b) : ℤ) := by
    have h := a.eulerChar_plug_le b (discs Bool)
    have hd : (discs Bool).eulerChar = 2 := by
      rw [eulerChar, natCard_entry]
      show ∑ᶠ _r : Bool, (1 : ℤ) - ((Nat.card PEmpty + Nat.card PEmpty : ℕ) : ℤ) = 2
      simp [finsum_eq_sum_of_fintype]
    have hle : Nat.card (a.Plug b (discs Bool)) ≤ Nat.card (a.Outside b) := by
      refine Nat.card_le_card_of_surjective (fun k => Quot.mk _ (inl k)) fun q => ?_
      induction q using Quot.ind with
      | mk q =>
        rcases q with k | c
        · exact ⟨k, rfl⟩
        · induction c using Quot.ind with
          | mk c => exact ⟨a.outsideAt b (inl c), Quot.sound ⟨inl c, rfl, rfl⟩⟩
    omega
  rw [closedWeight_plug_discs, closedWeight_plug_discs]
  have fB : ∀ (d : Bool → ℕ) k, fiberSum d (fun c => a.outsideAt b (inl c)) k =
      (if k₁ = k then d true else 0) + if k₂ = k then d false else 0 := fun d k => by
    simp [fiberSum, finsum_eq_sum_of_fintype, k₁, k₂]
  by_cases hk : k₁ = k₂
  · -- both ends on one component: the tube is a handle
    have hsum : ∀ x : ZMod 2, x + x = 0 := CharTwo.add_self_eq_zero
    have hsame : (fun k => a.outsideDots b k +
        fiberSum (fun r : Bool => if r then 0 else 1) (fun c => a.outsideAt b (inl c)) k) =
          fun k => a.outsideDots b k +
            fiberSum (fun r : Bool => if r then 1 else 0) (fun c => a.outsideAt b (inl c)) k := by
      funext k
      simp [fB, hk, add_comm]
    rw [hsame, hsum]
    rw [a.closedWeight_plug_eq b _ (Sum.elim id fun _ => k₁) ?_ (fun k => Quot.mk _ (inl k)) ?_
      fun k => rfl, htube]
    · exact if_neg fun h => by have := h.1; omega
    · rintro ((_ | _) | m)
      · exact hk.symm
      · rfl
      · exact m.elim PEmpty.elim PEmpty.elim
    · rintro (k | c)
      · rfl
      · induction c using Quot.ind with
        | mk r => exact Quot.sound ⟨inl true, rfl, rfl⟩
  · -- two components become one
    let π : a.Outside b → {k : a.Outside b // k ≠ k₂} := fun k =>
      if h : k = k₂ then ⟨k₁, hk⟩ else ⟨k, h⟩
    have hπ₂ : π k₂ = ⟨k₁, hk⟩ := dif_pos rfl
    have hπ : ∀ g : {k : a.Outside b // k ≠ k₂}, π g = g := fun g => dif_neg g.2
    rw [a.closedWeight_plug_eq b _ (Sum.elim π fun _ => ⟨k₁, hk⟩) ?_
      (fun g => Quot.mk _ (inl g.1)) ?_ fun g => hπ g, htube]
    · have hA : ∀ g : {k : a.Outside b // k ≠ k₂},
          fiberSum (Sum.elim (a.outsideDots b) tube.dotsOn)
            (Sum.elim π fun _ => ⟨k₁, hk⟩) g =
          a.outsideDots b g + if k₁ = g.1 then a.outsideDots b k₂ else 0 := fun g => by
        rw [fiberSum_elim, show tube.dotsOn = fun _ => 0 from funext hdots,
          fiberSum_zero, add_zero]
        simp only [fiberSum, Function.comp_def, Sum.elim_inl, finsum_eq_sum_of_fintype]
        rw [← (Equiv.optionSubtypeNe k₂).sum_comp, Fintype.sum_option]
        simp only [Equiv.optionSubtypeNe_none, Equiv.optionSubtypeNe_some, hπ₂, hπ]
        rw [Finset.sum_ite_eq' Finset.univ g, if_pos (Finset.mem_univ _), add_comm]
        simp [Subtype.ext_iff]
      have hcard : Nat.card (a.Outside b) = Nat.card {k : a.Outside b // k ≠ k₂} + 1 := by
        rw [← Finite.card_option]
        exact Nat.card_congr (Equiv.optionSubtypeNe k₂).symm
      unfold componentsWeight
      simp only [hA, fB, hcard, Nat.card_eq_fintype_card, Fintype.card_bool]
      let δ := a.outsideDots b
      have h12 : ¬k₂ = k₁ := Ne.symm hk
      by_cases hχ : a.eulerChar + b.eulerChar + 2 =
          2 * ((Fintype.card {k : a.Outside b // k ≠ k₂} + 1 : ℕ) : ℤ)
      swap
      · rw [if_neg, if_neg, if_neg, add_zero] <;> intro h <;>
          exact hχ (by have := h.1; push_cast at this ⊢; omega)
      by_cases hrest : ∀ k, k ≠ k₁ → k ≠ k₂ → δ k = 1
      swap
      · rw [if_neg, if_neg, if_neg, add_zero] <;> intro h <;> refine hrest fun k h₁ h₂ => ?_
        · simpa [Ne.symm h₁, Ne.symm h₂] using h.2 k
        · simpa [Ne.symm h₁, Ne.symm h₂] using h.2 k
        · simpa [Ne.symm h₁] using h.2 ⟨k, h₂⟩
      have c₁ : ∀ p q : ℕ, (∀ k, δ k + ((if k₁ = k then p else 0) + if k₂ = k then q else 0) = 1) ↔
          δ k₁ + p = 1 ∧ δ k₂ + q = 1 := fun p q => by
        refine ⟨fun h => ⟨by simpa [h12] using h k₁, by simpa [hk] using h k₂⟩, fun h k => ?_⟩
        by_cases h₁ : k₁ = k
        · subst h₁; simpa [h12] using h.1
        by_cases h₂ : k₂ = k
        · subst h₂; simpa [hk] using h.2
        simpa [h₁, h₂] using hrest k (Ne.symm h₁) (Ne.symm h₂)
      have c₃ : (∀ g : {k : a.Outside b // k ≠ k₂}, (δ g + if k₁ = g.1 then δ k₂ else 0) = 1) ↔
          δ k₁ + δ k₂ = 1 := by
        refine ⟨fun h => by simpa using h ⟨k₁, hk⟩, fun h g => ?_⟩
        by_cases h₁ : k₁ = g.1
        · rw [if_pos h₁, ← h₁]; exact h
        · rw [if_neg h₁, add_zero]; exact hrest g.1 (Ne.symm h₁) g.2
      simp only [c₁, c₃, δ] at *
      push_cast at hχ ⊢
      by_cases h : a.outsideDots b k₁ + a.outsideDots b k₂ = 1
      · rw [if_pos ⟨by omega, h⟩]
        rcases Nat.eq_zero_or_pos (a.outsideDots b k₁) with h₀ | h₀
        · rw [if_pos ⟨by omega, by simp [h₀], by simp; omega⟩, if_neg, add_zero]
          rintro ⟨-, h', -⟩
          simp [h₀] at h'
        · rw [if_neg, if_pos ⟨by omega, by omega, by omega⟩, zero_add]
          rintro ⟨-, h', -⟩
          omega
      · rw [if_neg (fun h' => h h'.2), if_neg, if_neg, add_zero] <;>
          rintro ⟨-, h', h''⟩ <;> (try simp at h' h'') <;> omega
    · rintro ((_ | _) | m)
      · exact hπ₂
      · exact dif_neg hk
      · exact m.elim PEmpty.elim PEmpty.elim
    · rintro (k | c)
      · by_cases h : k = k₂
        · subst h
          rw [show (Sum.elim π (fun _ => ⟨k₁, hk⟩) (inl k₂) : {k : a.Outside b // k ≠ k₂}) =
            ⟨k₁, hk⟩ from hπ₂]
          exact (Quot.sound ⟨inl true, rfl, rfl⟩).trans
            (Quot.sound ⟨inl false, rfl, rfl⟩).symm
        · show Quot.mk _ (inl (π k).1) = _
          rw [show π k = ⟨k, h⟩ from dif_neg h]
      · induction c using Quot.ind with
        | mk r => exact Quot.sound ⟨inl true, rfl, rfl⟩

section value

variable {R : Type} [CommRing R] [Algebra R (ZMod 2)]

/-- Units act as one modulo two. -/
theorem unit_smul (u : Rˣ) (x : ZMod 2) : (u : R) • x = x := by
  have h : ∀ v : (ZMod 2)ˣ, (v : ZMod 2) = 1 := by decide
  rw [Algebra.smul_def]
  exact (congrArg (· * x) (h (Units.map (algebraMap R (ZMod 2)).toMonoidHom u))).trans (one_mul x)

/-- The weights of the pictures of a local relation, plugged anywhere, add up to zero. -/
theorem linearCombination_relation (ω : Rˣ) {r : LocalCombination R}
    (hr : r ∈ localRelations R ω) {U : DisorientedSmoothing}
    (a : DisorientedSurface DisorientedSmoothing.empty (U.disjointUnion r.1))
    (b : DisorientedSurface U DisorientedSmoothing.empty) :
    Finsupp.linearCombination R
      (fun P : DisorientedSurface r.1 DisorientedSmoothing.empty =>
        (a.plug b P).closedWeight) r.2 = 0 := by
  have sdc : ∀ (inward : Bool) (d : Bool → ℕ),
      Subsingleton ((seamDisc inward).withDots d).Component := fun inward d => by
    refine ⟨fun p q => Quot.inductionOn p fun x => Quot.inductionOn q fun y => ?_⟩
    have e : Quot.mk ((seamDisc inward).withDots d).Adjacent (true == inward) =
        Quot.mk _ (false == inward) := Quot.sound ⟨(), rfl, rfl⟩
    cases inward <;> cases x <;> cases y <;> first | rfl | exact e | exact e.symm
  have sdd : ∀ (inward : Bool),
      Subsingleton (seamDisc inward).Component := fun inward => sdc inward fun _ => 0
  have sdχ : ∀ inward, (seamDisc inward).eulerChar = 1 := fun inward => by
    rw [eulerChar, natCard_entry]
    show ∑ᶠ r : Bool, (if r then (1 : ℤ) else 0) -
      ((Nat.card PEmpty + Nat.card PEmpty : ℕ) : ℤ) = 1
    simp [finsum_eq_sum_of_fintype]
  have dχ : disc.eulerChar = 1 := by
    rw [eulerChar, natCard_entry]
    show ∑ᶠ _r : Unit, (1 : ℤ) - ((Nat.card PEmpty + Nat.card PEmpty : ℕ) : ℤ) = 1
    simp [finsum_eq_sum_of_fintype]
  have two : ∀ x : ZMod 2, x - x = 0 := sub_self
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp only [Finsupp.linearCombination_single, one_smul]
    exact (closedWeight_plug_sphere a b 0).trans (if_neg (by omega))
  · simp only [map_sub, Finsupp.linearCombination_single, one_smul]
    rw [closedWeight_plug_sphere a b 1, if_pos rfl]
    exact two _
  · simp only [Finsupp.linearCombination_single, one_smul]
    exact closedWeight_plug_twoDots a b
  · simp only [map_sub, Finsupp.linearCombination_single, one_smul]
    rw [closedWeight_plug_tube a b]
    simp only [discPair]
    rw [add_sub_cancel_left]
    exact two _
  all_goals
    simp only [map_sub, Finsupp.linearCombination_single, sq, mul_smul, unit_smul, one_smul]
  · have := sdd true
    have := @subsingleton_component _ _ disc (inferInstanceAs (Subsingleton Unit))
    have : Nonempty (seamDisc true).Component := ⟨Quot.mk _ true⟩
    have : Nonempty disc.Component := ⟨Quot.mk _ ()⟩
    rw [a.closedWeight_plug_congr b _ ((sdχ true).trans dχ.symm)
      (show ∑ᶠ _r : Bool, 0 = ∑ᶠ _r : Unit, 0 by simp)]
    exact two _
  · have := sdd false
    have := @subsingleton_component _ _ disc (inferInstanceAs (Subsingleton Unit))
    have : Nonempty (seamDisc false).Component := ⟨Quot.mk _ true⟩
    have : Nonempty disc.Component := ⟨Quot.mk _ ()⟩
    rw [a.closedWeight_plug_congr b _ ((sdχ false).trans dχ.symm)
      (show ∑ᶠ _r : Bool, 0 = ∑ᶠ _r : Unit, 0 by simp)]
    exact two _
  · have hf : ∀ z, Quot.mk facingSeams.Adjacent none =
        Quot.mk _ (some z) := fun z => Quot.sound ⟨z, rfl, rfl⟩
    have ht : ∀ z, Quot.mk turnedSeams.Adjacent none =
        Quot.mk _ (some z) := fun z => (Quot.sound ⟨z, rfl, rfl⟩).symm
    have : Subsingleton facingSeams.Component :=
      ⟨fun p q => Quot.inductionOn p fun x => Quot.inductionOn q fun y => by
        cases x <;> cases y <;>
          first | rfl | exact hf _ | exact (hf _).symm | exact (hf _).symm.trans (hf _)⟩
    have : Subsingleton turnedSeams.Component :=
      ⟨fun p q => Quot.inductionOn p fun x => Quot.inductionOn q fun y => by
        cases x <;> cases y <;>
          first | rfl | exact ht _ | exact (ht _).symm | exact (ht _).symm.trans (ht _)⟩
    have : Nonempty facingSeams.Component := ⟨Quot.mk _ none⟩
    have : Nonempty turnedSeams.Component := ⟨Quot.mk _ none⟩
    exact sub_eq_zero.2 (a.closedWeight_plug_congr b _ rfl rfl)
  all_goals
    have := sdc true fun r : Bool => if r then 1 else 0
    have := sdc true fun r : Bool => if r then 0 else 1
    have := sdc false fun r : Bool => if r then 1 else 0
    have := sdc false fun r : Bool => if r then 0 else 1
    have n : ∀ (i : Bool) (d : Bool → ℕ),
        Nonempty ((seamDisc i).withDots d).Component := fun i d => ⟨Quot.mk _ true⟩
    have := n true fun r : Bool => if r then 1 else 0
    have := n true fun r : Bool => if r then 0 else 1
    have := n false fun r : Bool => if r then 1 else 0
    have := n false fun r : Bool => if r then 0 else 1
    refine sub_eq_zero.2 (a.closedWeight_plug_congr b _ rfl ?_)
    show ∑ᶠ r : Bool, _ = ∑ᶠ r : Bool, _
    simp [finsum_eq_sum_of_fintype, DisorientedSurface.withDots]

/-- The value of a closed cobordism. -/
noncomputable def cobordismValue :
    DisorientedCobordism DisorientedSmoothing.empty DisorientedSmoothing.empty → ZMod 2 :=
  Quotient.lift (fun Y => Y.closedWeight) fun _ _ h => h.closedWeight_eq

/-- The value of a combination of closed cobordisms. -/
noncomputable def combinationValue :
    (Free.of R DisorientedSmoothing.empty ⟶ Free.of R DisorientedSmoothing.empty)
      →ₗ[R] ZMod 2 :=
  Finsupp.linearCombination R cobordismValue

/-- A combination of cobordisms as a morphism of the linear completion. -/
abbrev hom {S T : DisorientedSmoothing} (z : DisorientedCobordism S T →₀ R) :
    Free.of R S ⟶ Free.of R T :=
  z

omit [Algebra R (ZMod 2)] in
/-- Three cobordisms compose as they are glued. -/
theorem single_comp_single₃ {S T V W : DisorientedSmoothing} (A : DisorientedCobordism S T)
    (X : DisorientedCobordism T V) (B : DisorientedCobordism V W) (c e d : R) :
    hom (Finsupp.single A c) ≫ hom (Finsupp.single X e) ≫ hom (Finsupp.single B d) =
      hom (Finsupp.single (A.comp (X.comp B)) (c * (e * d))) :=
  (congrArg (hom (Finsupp.single A c) ≫ ·) (Free.single_comp_single ..)).trans
    (Free.single_comp_single ..)

/-- The value vanishes on what vanishes modulo the relations. -/
theorem combinationValue_eq_zero {ω : Rˣ}
    {z : Free.of R DisorientedSmoothing.empty ⟶ Free.of R DisorientedSmoothing.empty}
    (hz : z ∈ relationSpan (localRelations R ω) _ _) : combinationValue z = 0 := by
  induction hz using Submodule.span_induction with
  | zero => exact map_zero _
  | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
  | smul c x _ hx => rw [map_smul, hx, smul_zero]
  | mem z hz =>
    obtain ⟨⟨M, q⟩, hr, U, f, g, rfl⟩ := hz
    induction f using Finsupp.induction_linear with
    | zero => rw [Limits.zero_comp, map_zero]
    | add f f' hf hf' => rw [Preadditive.add_comp, map_add, hf, hf', add_zero]
    | single A c =>
      induction g using Finsupp.induction_linear with
      | zero => rw [Limits.comp_zero, Limits.comp_zero, map_zero]
      | add g g' hg hg' => rw [Preadditive.comp_add, Preadditive.comp_add, map_add, hg, hg',
          add_zero]
      | single B d =>
        induction A using Quotient.ind with | _ A => ?_
        induction B using Quotient.ind with | _ B => ?_
        have key := linearCombination_relation ω hr A B
        refine Eq.trans ?_ ((congrArg ((c * d) • ·) key).trans (smul_zero _))
        clear key hr
        show combinationValue (_ ≫ glueRelation U ⟨M, q⟩ ≫ _) = (c * d) • _
        unfold glueRelation
        induction q using Finsupp.induction_linear with
        | zero => simp
        | add q q' hq hq' =>
          rw [Finsupp.mapDomain_add]
          erw [Preadditive.add_comp, Preadditive.comp_add]
          rw [map_add, hq, hq', map_add, smul_add]
        | single P e =>
          rw [Finsupp.mapDomain_single, Finsupp.linearCombination_single]
          refine (congrArg combinationValue (single_comp_single₃ _ _ _ c e d)).trans ?_
          refine (Finsupp.linearCombination_single _ _ _).trans ?_
          rw [mul_comm e d, ← mul_assoc c, mul_smul]
          rfl

/-- The value of closed cobordisms is multiplicative. -/
theorem cobordismValue_comp
    (f g : DisorientedCobordism DisorientedSmoothing.empty DisorientedSmoothing.empty) :
    cobordismValue (f.comp g) = cobordismValue f * cobordismValue g := by
  classical
  induction f using Quotient.ind with | _ Y => ?_
  induction g using Quotient.ind with | _ Z => ?_
  have hT : IsEmpty DisorientedSmoothing.empty.EndCycle :=
    ⟨fun e => Quot.inductionOn e fun p => p.elim PEmpty.elim (Sum.elim PEmpty.elim PEmpty.elim)⟩
  let e : (Y.comp Z).Component ≃ Y.Component ⊕ Z.Component := (Y.componentComp Z).trans
    ⟨Quot.lift id fun _ _ h => hT.elim h.choose, Quot.mk _,
      fun c => Quot.inductionOn c fun _ => rfl, fun _ => rfl⟩
  have hd : ∀ c, (Y.comp Z).dotsOn c = Sum.elim Y.dotsOn Z.dotsOn (e c) := by
    intro c
    refine (fiberSum_fiberSum (Sum.elim Y.dots Z.dots) (Quot.mk (Y.RegionJoined Z))
      (Y.comp Z).compOf c).trans ?_
    refine (fiberSum_read e _ _ _ (fun _ => rfl) c).symm.trans ?_
    rw [fiberSum_elim]
    rcases e c with k | k
    · refine (congrArg₂ (· + ·) ?_ ?_).trans (add_zero (Y.dotsOn k))
      · exact finsum_congr fun r => by
          by_cases h : Y.compOf r = k
          · rw [if_pos h]; exact if_pos (congrArg inl h)
          · rw [if_neg h]; exact if_neg fun h' => h (inl.inj h')
      · exact finsum_eq_zero_of_forall_eq_zero fun r => if_neg Sum.inr_ne_inl
    · refine (congrArg₂ (· + ·) ?_ ?_).trans (zero_add (Z.dotsOn k))
      · exact finsum_eq_zero_of_forall_eq_zero fun r => if_neg Sum.inl_ne_inr
      · exact finsum_congr fun r => by
          by_cases h : Z.compOf r = k
          · rw [if_pos h]; exact if_pos (congrArg inr h)
          · rw [if_neg h]; exact if_neg fun h' => h (inr.inj h')
  show (Y.comp Z).closedWeight = Y.closedWeight * Z.closedWeight
  rw [closedWeight, closedWeight, closedWeight,
    componentsWeight_equiv e _ _ _ fun c => (hd c).symm, DisorientedSurface.eulerChar_comp]
  have bY := Y.eulerChar_add_le
  have bZ := Z.eulerChar_add_le
  simp only [componentsWeight, Nat.card_sum, Sum.forall, Sum.elim_inl, Sum.elim_inr,
    Nat.card_of_isEmpty (α := DisorientedSmoothing.empty.EndCycle)] at bY bZ ⊢
  rw [ite_zero_mul_ite_zero, one_mul]
  refine if_congr ⟨fun h => ⟨⟨?_, h.2.1⟩, ?_, h.2.2⟩, fun h => ⟨?_, h.1.2, h.2.2⟩⟩ rfl rfl
  · have := h.1; push_cast at this bY bZ; omega
  · have := h.1; push_cast at this bY bZ; omega
  · have := h.1.1; have := h.2.1; push_cast; omega

/-- The value is multiplicative. -/
theorem combinationValue_comp
    (a b : Free.of R DisorientedSmoothing.empty ⟶ Free.of R DisorientedSmoothing.empty) :
    combinationValue (a ≫ b) = combinationValue a * combinationValue b := by
  induction a using Finsupp.induction_linear with
  | zero => rw [Limits.zero_comp, map_zero, zero_mul]
  | add a a' ha ha' => rw [Preadditive.add_comp, map_add, map_add, ha, ha', add_mul]
  | single f c =>
    induction b using Finsupp.induction_linear with
    | zero => rw [Limits.comp_zero, map_zero, mul_zero]
    | add b b' hb hb' => rw [Preadditive.comp_add, map_add, map_add, hb, hb', mul_add]
    | single g d =>
      refine (congrArg combinationValue (Free.single_comp_single ..)).trans ?_
      refine (Finsupp.linearCombination_single _ _ _).trans ?_
      refine Eq.trans ?_ (congrArg₂ (· * ·) (Finsupp.linearCombination_single _ _ _)
        (Finsupp.linearCombination_single _ _ _)).symm
      show (c * d) • cobordismValue (DisorientedCobordism.comp f g) = _
      exact (congrArg ((c * d) • ·) (cobordismValue_comp f g)).trans (smul_mul_smul_comm c _ d _).symm

end value

end ClosedValue

namespace DisCob

open ClosedValue

variable {R : Type} [CommRing R] [Algebra R (ZMod 2)] (ω : Rˣ)

/-- A closed cobordism of value one is no combination of cobordisms of nonzero degree. -/
theorem ofCobordism_notMem_ofDegree {n : ℤ} (hn : n ≠ 0)
    (f : DisorientedCobordism DisorientedSmoothing.empty DisorientedSmoothing.empty)
    (hf : cobordismValue f = 1) :
    (ofCobordism f : (of DisorientedSmoothing.empty : DisCob R ω) ⟶ _) ∉
      ofDegree R ω n DisorientedSmoothing.empty DisorientedSmoothing.empty := fun h => by
  have key : ∀ x ∈ ofDegree R ω n DisorientedSmoothing.empty DisorientedSmoothing.empty,
      ∃ z, x = (classFunctor R ω).map z ∧ combinationValue z = 0 := by
    intro x hx
    induction hx using Submodule.span_induction with
    | zero => exact ⟨0, ((classFunctor R ω).map_zero _ _).symm, map_zero _⟩
    | add x y _ _ hx hy =>
      obtain ⟨z, rfl, hz⟩ := hx
      obtain ⟨w, rfl, hw⟩ := hy
      exact ⟨z + w, ((classFunctor R ω).map_add).symm, by rw [map_add, hz, hw, add_zero]⟩
    | smul c x _ hx =>
      obtain ⟨z, rfl, hz⟩ := hx
      exact ⟨c • z, rfl, by rw [map_smul, hz, smul_zero]⟩
    | mem x hx =>
      obtain ⟨g, hg, rfl⟩ := hx
      refine ⟨Finsupp.single g 1, rfl, (Finsupp.linearCombination_single _ _ _).trans ?_⟩
      induction g using Quotient.ind with | _ Y => ?_
      rw [one_smul]
      refine if_neg fun h => hn (hg.symm.trans ?_)
      show Y.eulerChar - 2 * ∑ᶠ r, (Y.dots r : ℤ) = 0
      classical
      have := Fintype.ofFinite Y.Region
      have := Fintype.ofFinite Y.Component
      have hd : (∑ r, Y.dots r) = Nat.card Y.Component := by
        rw [← finsum_eq_sum_of_fintype, ← DisorientedSurface.finsum_fiberSum Y.dots Y.compOf,
          finsum_eq_sum_of_fintype]
        refine (Finset.sum_congr rfl fun c _ => h.2 c).trans ?_
        simp [Nat.card_eq_fintype_card]
      rw [h.1, finsum_eq_sum_of_fintype, ← Nat.cast_sum, hd, sub_self]
  obtain ⟨z, hz, hz0⟩ := key _ h
  let s₁ : Free.of R DisorientedSmoothing.empty ⟶
      Free.of R DisorientedSmoothing.empty := Finsupp.single f 1
  have hs : (classFunctor R ω).map s₁ = (classFunctor R ω).map z := hz
  have h1 : combinationValue (s₁ - z) = 0 := combinationValue_eq_zero (ω := ω)
    ((CategoryTheory.Quotient.functor_map_eq_iff (relationRel ω)
      s₁ z).1 hs)
  rw [map_sub, hz0, sub_zero] at h1
  have h2 := h1.symm.trans ((Finsupp.linearCombination_single _ _ _).trans
    ((one_smul _ _).trans hf))
  exact zero_ne_one h2

/-- The empty surface has no nonzero degree. -/
theorem id_empty_notMem_ofDegree {n : ℤ} (hn : n ≠ 0) :
    𝟙 (of DisorientedSmoothing.empty : DisCob R ω) ∉
      ofDegree R ω n DisorientedSmoothing.empty DisorientedSmoothing.empty := by
  rw [← ofSurface_product]
  refine ofCobordism_notMem_ofDegree ω hn _ (if_pos ⟨?_, ?_⟩)
  · have : IsEmpty (DisorientedSurface.product DisorientedSmoothing.empty).Component :=
      ⟨fun c => Quot.inductionOn c fun r => r.elim PEmpty.elim fun x => x.1.elim⟩
    rw [Nat.card_of_isEmpty]
    exact (DisorientedSurface.eulerChar_product _).trans (mul_zero _).symm
  · exact fun c => Quot.inductionOn c fun r => r.elim PEmpty.elim fun x => x.1.elim

/-- The disoriented cobordism category is not trivial. -/
theorem id_empty_ne_zero : 𝟙 (of DisorientedSmoothing.empty : DisCob R ω) ≠ 0 := fun h =>
  id_empty_notMem_ofDegree ω one_ne_zero (h ▸ Submodule.zero_mem _)

end DisCob

/-- The map of the Gaussian integers to the field with two elements, with `i ↦ 1`. -/
def gaussianModTwo : GaussianInt →+* ZMod 2 := Zsqrtd.lift ⟨1, by decide⟩

end ClarkMorrisonWalker
