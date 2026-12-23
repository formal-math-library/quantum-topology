import Canon.HigherCat.Gamma
import Canon.Lemmas.CobordismProgram.HalfDualizable.OrderedNerveSegal
import Mathlib.Data.ZMod.Basic

/-!
# Tuples of even and odd lines

A tuple of lines has a parity for every set of its colours, additive on disjoint sets, and for
every two disjoint sets the sign that compares the product of their lines, taken in this order,
with the line of the union.  Exchanging the two sets costs the Koszul sign.  An isomorphism of
tuples has a sign for every set, compatible with these comparisons, and is determined by those of
the single colours.  Forgetting or identifying colours takes preimages of sets, so the tuples
depend strictly functorially on the pointed set of colours.

## Main definitions and results

* `CobordismProgram.HalfDualizableTarget.LineTuple m`: the groupoid of tuples.
* `CobordismProgram.HalfDualizableTarget.lineTupleGamma`: the functor from Segal's category, with
  the discrete order of morphisms.
* `CobordismProgram.HalfDualizableTarget.isSymmetricMonoidal_lineTupleGamma`
-/

open CategoryTheory Finset HigherCat

namespace CobordismProgram.HalfDualizableTarget

/-- A set of colours other than `0`, by its characteristic function. -/
abbrev ColourSet (m : ℕ) : Type := {S : Fin (m + 1) → Bool // S 0 = false}

namespace ColourSet

variable {m n : ℕ}

/-- `U` is the disjoint union of `S` and `T`. -/
def Splits (U S T : ColourSet m) : Prop :=
  ∀ j, U.1 j = (S.1 j || T.1 j) ∧ (S.1 j && T.1 j) = false

instance (U S T : ColourSet m) : Decidable (Splits U S T) :=
  inferInstanceAs (Decidable (∀ _, _))

/-- The union does not depend on the order of the sets. -/
theorem Splits.symm {U S T : ColourSet m} (h : Splits U S T) : Splits U T S := fun j => by
  rw [Bool.or_comm, Bool.and_comm]
  exact h j

/-- The preimage along a map of colours. -/
def preimage (φ : Fin (m + 1) → Fin (n + 1)) (hφ : φ 0 = 0) (S : ColourSet n) : ColourSet m :=
  ⟨fun j => S.1 (φ j), (congrArg S.1 hφ).trans S.2⟩

/-- Preimages of disjoint unions are disjoint unions. -/
theorem Splits.preimage {U S T : ColourSet n} (h : Splits U S T) (φ : Fin (m + 1) → Fin (n + 1))
    (hφ : φ 0 = 0) : Splits (preimage φ hφ U) (preimage φ hφ S) (preimage φ hφ T) :=
  fun j => h (φ j)

/-- The empty set. -/
def empty : ColourSet m := ⟨fun _ => false, rfl⟩

/-- The set of one colour other than `0`. -/
def single (j : Fin m) : ColourSet m :=
  ⟨fun i => decide (i = j.succ), decide_eq_false (Fin.succ_ne_zero j).symm⟩

/-- A function of sets that is additive on disjoint unions up to `D`. -/
def IsAdditiveUpTo (D : ColourSet m → ColourSet m → ZMod 2) (f : ColourSet m → ZMod 2) : Prop :=
  ∀ U S T, Splits U S T → f U = f S + f T + D S T

/-- Such functions are determined by their values at single colours. -/
theorem IsAdditiveUpTo.eq {D : ColourSet m → ColourSet m → ZMod 2} {f g : ColourSet m → ZMod 2}
    (hf : IsAdditiveUpTo D f) (hg : IsAdditiveUpTo D g)
    (h : ∀ j, f (single j) = g (single j)) : f = g := by
  have h0 : ∀ j, empty.1 j = ((empty : ColourSet m).1 j || (empty : ColourSet m).1 j) ∧
      ((empty : ColourSet m).1 j && (empty : ColourSet m).1 j) = false := fun _ => ⟨rfl, rfl⟩
  suffices ∀ A : Finset (Fin (m + 1)), ∀ S : ColourSet m, (∀ j, S.1 j → j ∈ A) → f S = g S from
    funext fun S => this univ S fun j _ => mem_univ j
  intro A
  induction A using Finset.induction_on with
  | empty =>
    intro S hS
    obtain rfl : S = empty := Subtype.ext (funext fun j => Bool.eq_false_iff.2 fun e =>
      notMem_empty j (hS j e))
    have e : ∀ a d : ZMod 2, a = a + a + d → a = d := by decide
    rw [e _ _ (hf _ _ _ h0), e _ _ (hg _ _ _ h0)]
  | insert a A _ ih =>
    intro S hS
    by_cases ha : S.1 a = false
    · exact ih S fun j hj => (mem_insert.1 (hS j hj)).resolve_left fun e => by simp [e, ha] at hj
    · obtain ⟨i, rfl⟩ : ∃ i, Fin.succ i = a :=
        Fin.exists_succ_eq.2 fun e => ha (e ▸ S.2)
      let S' : ColourSet m := ⟨fun j => S.1 j && !decide (j = i.succ), by simp [S.2]⟩
      have hs : Splits S S' (single i) := fun j => by
        by_cases hj : j = i.succ
        · subst hj
          simp_all [S', single]
        · simp [S', single, hj]
      rw [hf _ _ _ hs, hg _ _ _ hs, h, ih S' fun j hj => ?_]
      simp only [S', Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hj
      exact (mem_insert.1 (hS j hj.1)).resolve_left hj.2

end ColourSet

open ColourSet

/-- An `m`-tuple of lines: the parities of the sets of colours and the signs that compare the
products of disjoint sets with the unions. -/
@[ext]
structure LineTuple (m : ℕ) where
  /-- The parity of a set. -/
  parity : ColourSet m → ZMod 2
  /-- The sign of two sets in this order. -/
  cross : ColourSet m → ColourSet m → ZMod 2
  /-- Parities add. -/
  parity_split : IsAdditiveUpTo 0 parity
  /-- The signs add in the first set. -/
  cross_split : ∀ {U S T V W : ColourSet m}, Splits U S T → Splits W U V →
    cross U V = cross S V + cross T V
  /-- Exchanging two disjoint sets costs the Koszul sign. -/
  cross_comm : ∀ {U S T : ColourSet m}, Splits U S T →
    cross S T + cross T S = parity S * parity T

namespace LineTuple

variable {m n : ℕ} {c d e : LineTuple m}

/-- An isomorphism of tuples: the same parities and a sign for every set, compatible with the
comparisons. -/
@[ext]
structure Hom (c d : LineTuple m) where
  /-- The sign on the line of a set. -/
  sign : ColourSet m → ZMod 2
  /-- The parities agree. -/
  parity_eq : c.parity = d.parity
  /-- The signs are compatible with the comparisons. -/
  sign_split : IsAdditiveUpTo (fun S T => c.cross S T + d.cross S T) sign

instance (m : ℕ) : SmallCategory (LineTuple m) where
  Hom := Hom
  id c :=
    { sign := 0
      parity_eq := rfl
      sign_split := fun _ S T _ => by simp [CharTwo.add_self_eq_zero] }
  comp {c d e} f g :=
    { sign := f.sign + g.sign
      parity_eq := f.parity_eq.trans g.parity_eq
      sign_split := fun U S T h => by
        simp only [Pi.add_apply, f.sign_split U S T h, g.sign_split U S T h]
        generalize f.sign S = a, f.sign T = a', g.sign S = b, g.sign T = b', c.cross S T = x,
          d.cross S T = y, e.cross S T = z
        revert a a' b b' x y z
        decide }
  id_comp f := Hom.ext (zero_add f.sign)
  comp_id f := Hom.ext (add_zero f.sign)
  assoc f g h := Hom.ext (add_assoc f.sign g.sign h.sign)

/-- All morphisms of tuples are invertible. -/
def isoOfHom (f : c ⟶ d) : c ≅ d where
  hom := f
  inv :=
    { sign := f.sign
      parity_eq := f.parity_eq.symm
      sign_split := fun U S T h => (f.sign_split U S T h).trans (by simp only [add_comm]) }
  hom_inv_id := Hom.ext (funext fun _ => CharTwo.add_self_eq_zero _)
  inv_hom_id := Hom.ext (funext fun _ => CharTwo.add_self_eq_zero _)

/-- Tuples with the same parities have morphisms with any signs at the single colours. -/
theorem exists_hom (h : c.parity = d.parity) (v : Fin m → ZMod 2) :
    ∃ f : c ⟶ d, ∀ j, f.sign (ColourSet.single j) = v j := by
  let D : ColourSet m → ColourSet m → ZMod 2 := fun S T => c.cross S T + d.cross S T
  have hsym : ∀ {U S T}, Splits U S T → D S T = D T S := fun {U S T} hs => by
    have h₁ := c.cross_comm hs
    have h₂ := d.cross_comm hs
    rw [h] at h₁
    simp only [D]
    generalize c.cross S T = a, c.cross T S = b, d.cross S T = a', d.cross T S = b',
      d.parity S * d.parity T = p at *
    revert a b a' b' p
    decide
  have hadd : ∀ {U S T V W}, Splits U S T → Splits W U V → D U V = D S V + D T V :=
    fun h₁ h₂ => by simp only [D, c.cross_split h₁ h₂, d.cross_split h₁ h₂, add_add_add_comm]
  suffices ∀ A : Finset (Fin (m + 1)), ∃ f : ColourSet m → ZMod 2,
      (∀ U S T, Splits U S T → (∀ j, U.1 j → j ∈ A) → f U = f S + f T + D S T) ∧
        ∀ j, j.succ ∈ A → f (ColourSet.single j) = v j by
    obtain ⟨f, hf, hv⟩ := this univ
    exact ⟨⟨f, h, fun U S T hs => hf U S T hs fun j _ => mem_univ j⟩, fun j => hv j (mem_univ _)⟩
  intro A
  induction A using Finset.induction_on with
  | empty =>
    refine ⟨0, fun U S T hs hU => ?_, fun j hj => absurd hj (notMem_empty _)⟩
    have he : ∀ {R : ColourSet m}, (∀ j, R.1 j → U.1 j) → R = ColourSet.empty := fun {R} hR =>
      Subtype.ext (funext fun j => Bool.eq_false_iff.2 fun e => notMem_empty j (hU j (hR j e)))
    obtain rfl : S = ColourSet.empty := he fun j e => by simp [(hs j).1, e]
    obtain rfl : T = ColourSet.empty := he fun j e => by simp [(hs j).1, e]
    obtain rfl : U = ColourSet.empty := he fun _ e => e
    have := hadd hs hs
    simp only [Pi.zero_apply, zero_add]
    generalize D ColourSet.empty ColourSet.empty = a at *
    revert a
    decide
  | insert a A ha ih =>
    obtain ⟨f, hf, hv⟩ := ih
    rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨i, rfl⟩
    · exact ⟨f, fun U S T hs hU => hf U S T hs fun j hj => (mem_insert.1 (hU j hj)).resolve_left
        fun e => by simp [e, U.2] at hj, fun j hj => hv j ((mem_insert.1 hj).resolve_left
          (Fin.succ_ne_zero j))⟩
    · let drop : ColourSet m → ColourSet m := fun S =>
        ⟨fun j => S.1 j && !decide (j = i.succ), by simp [S.2]⟩
      have hdrop : ∀ {S : ColourSet m}, S.1 i.succ = false → drop S = S := fun {S} hS =>
        Subtype.ext (funext fun j => by by_cases hj : j = i.succ <;> simp [drop, hj, hS])
      have hmem : ∀ {S : ColourSet m}, (∀ j, S.1 j → j ∈ insert i.succ A) →
          ∀ j, (drop S).1 j → j ∈ A := fun {S} hS j hj => by
        simp only [drop, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hj
        exact (mem_insert.1 (hS j hj.1)).resolve_left hj.2
      let g : ColourSet m → ZMod 2 := fun S =>
        f (drop S) + if S.1 i.succ then v i + D (drop S) (ColourSet.single i) else 0
      have key : ∀ U S T, Splits U S T → (∀ j, U.1 j → j ∈ insert i.succ A) →
          T.1 i.succ = false → g U = g S + g T + D S T := fun U S T hs hU hT => by
        have hs' : Splits (drop U) (drop S) T := fun j => by
          by_cases hj : j = i.succ
          · subst hj
            simp [drop, hT]
          · simpa [drop, hj] using hs j
        have h₀ := hf _ _ _ hs' (hmem hU)
        simp only [g, h₀, hdrop hT, hT, Bool.false_eq_true, if_false, add_zero]
        by_cases hS : S.1 i.succ = false
        · have hU' : U.1 i.succ = false := by rw [(hs _).1, hS, hT]; rfl
          simp [hS, hU', hdrop hS]
        · simp only [Bool.not_eq_false] at hS
          have hU' : U.1 i.succ = true := by rw [(hs _).1, hS]; rfl
          have e₁ : Splits S (drop S) (ColourSet.single i) := fun j => by
            by_cases hj : j = i.succ
            · subst hj
              simp [drop, ColourSet.single, hS]
            · simp [drop, ColourSet.single, hj]
          have e₂ : Splits U (drop U) (ColourSet.single i) := fun j => by
            by_cases hj : j = i.succ
            · subst hj
              simp [drop, ColourSet.single, hU']
            · simp [drop, ColourSet.single, hj]
          let R : ColourSet m := ⟨fun j => decide (j = i.succ) || T.1 j, by
            simp [T.2, (Fin.succ_ne_zero i).symm]⟩
          have e₃ : Splits R (ColourSet.single i) T := fun j => by
            by_cases hj : j = i.succ
            · subst hj
              simp [R, ColourSet.single, hT]
            · simp [R, ColourSet.single, hj]
          simp only [hS, hU', if_true, hadd e₁ hs, hadd hs' e₂, ← hsym e₃]
          generalize f (drop S) = a, f T = b, v i = c, D (drop S) T = x,
            D (drop S) (ColourSet.single i) = y, D (ColourSet.single i) T = z
          revert a b c x y z
          decide
      refine ⟨g, fun U S T hs hU => ?_, fun j hj => ?_⟩
      · by_cases hT : T.1 i.succ = false
        · exact key U S T hs hU hT
        · have hS : S.1 i.succ = false := by
            simpa [Bool.eq_true_of_not_eq_false hT] using (hs i.succ).2
          rw [key U T S hs.symm hU hS, hsym hs, add_comm (g T)]
      · by_cases hj' : j = i
        · subst hj'
          have e : drop (ColourSet.single j) = ColourSet.empty :=
            Subtype.ext (funext fun k => by simp [drop, ColourSet.single, ColourSet.empty])
          have h0 : Splits (m := m) ColourSet.empty ColourSet.empty ColourSet.empty :=
            fun _ => ⟨rfl, rfl⟩
          have hD : D ColourSet.empty (ColourSet.single j) = 0 := by
            have := hadd (V := ColourSet.single j) (W := ColourSet.single j) h0 fun k => by
              simp [ColourSet.empty]
            generalize D ColourSet.empty (ColourSet.single j) = x at *
            revert x
            decide
          have hf0 : f ColourSet.empty = 0 := by
            have h₁ := hf _ _ _ h0 fun k hk => by simp [ColourSet.empty] at hk
            have h₂ := hadd h0 h0
            generalize f ColourSet.empty = x, D ColourSet.empty ColourSet.empty = y at *
            revert x y
            decide
          simp [g, e, hD, hf0, show (ColourSet.single j).1 j.succ = true by simp [ColourSet.single]]
        · have : (ColourSet.single j).1 i.succ = false := by
            simp [ColourSet.single, Ne.symm hj']
          simpa [g, this, hdrop this] using
            hv j ((mem_insert.1 hj).resolve_left fun e => hj' (Fin.succ_injective _ e))

/-- The tuple with given parities of the colours and the signs of their increasing order. -/
def ofParities (p : Fin (m + 1) → ZMod 2) : LineTuple m where
  parity S := ∑ j, if S.1 j then p j else 0
  cross S T := ∑ s, ∑ t, if s < t ∧ S.1 s ∧ T.1 t then p s * p t else 0
  parity_split U S T h := by
    simp only [Pi.zero_apply, add_zero, ← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    obtain ⟨h₁, h₂⟩ := h j
    cases hS : S.1 j <;> cases hT : T.1 j <;> simp_all
  cross_split {U S T V W} h _ := by
    simp only [← sum_add_distrib]
    refine sum_congr rfl fun s _ => sum_congr rfl fun t _ => ?_
    obtain ⟨h₁, h₂⟩ := h s
    cases hS : S.1 s <;> cases hT : T.1 s <;> simp_all
  cross_comm {U S T} h := by
    conv_lhs => arg 2; rw [sum_comm]
    rw [sum_mul_sum]
    simp only [← sum_add_distrib]
    refine sum_congr rfl fun s _ => sum_congr rfl fun t _ => ?_
    obtain ⟨-, h₂⟩ := h s
    rcases lt_trichotomy s t with hst | rfl | hst
    · cases S.1 s <;> cases T.1 t <;> simp [hst, hst.not_gt, mul_comm]
    · cases hS : S.1 s <;> cases hT : T.1 s <;> simp_all
    · cases S.1 s <;> cases T.1 t <;> simp [hst, hst.not_gt, mul_comm]

/-- The discretely ordered groupoid of `m`-tuples. -/
abbrev ordered (m : ℕ) : OrderedCat where
  α := LineTuple m
  order c d :=
    { le := Eq
      le_refl := fun _ => rfl
      le_trans := fun _ _ _ => Eq.trans
      le_antisymm := fun _ _ h _ => h }
  comp_le h h' := congrArg₂ (· ≫ ·) h h'

section Push

variable (φ : Fin (m + 1) → Fin (n + 1)) (hφ : φ 0 = 0)

/-- The tuple of the products along a map of colours. -/
def push (c : LineTuple m) : LineTuple n where
  parity S := c.parity (ColourSet.preimage φ hφ S)
  cross S T := c.cross (ColourSet.preimage φ hφ S) (ColourSet.preimage φ hφ T)
  parity_split _ _ _ h := c.parity_split _ _ _ (h.preimage φ hφ)
  cross_split h h' := c.cross_split (h.preimage φ hφ) (h'.preimage φ hφ)
  cross_comm h := c.cross_comm (h.preimage φ hφ)

/-- Taking products along a map of colours, as a monotone functor. -/
def pushFunctor : ordered m ⟶ ordered n where
  functor :=
    { obj := push φ hφ
      map := fun {c d} f =>
        { sign := fun S => f.sign (ColourSet.preimage φ hφ S)
          parity_eq := funext fun S => congrFun f.parity_eq _
          sign_split := fun _ _ _ h => f.sign_split _ _ _ (h.preimage φ hφ) }
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  map_le := by
    rintro c d f g rfl
    rfl

end Push

end LineTuple

/-- The functor from Segal's category: tuples of lines, with products along maps of colours. -/
def lineTupleGamma : SegalGamma ⥤ OrderedCat where
  obj m := LineTuple.ordered (m : ℕ)
  map φ := LineTuple.pushFunctor φ.hom.toFun φ.hom.map_point
  map_id _ := OrderedCat.Hom.ext (CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ _ =>
    ((Category.id_comp _).trans (Category.comp_id _)).symm)
  map_comp _ _ := OrderedCat.Hom.ext (CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ _ =>
    ((Category.id_comp _).trans (Category.comp_id _)).symm)

namespace LineTuple

variable {m : ℕ}

/-- The `m` lines of a tuple. -/
abbrev segalFunctor (m : ℕ) : LineTuple m ⥤ (Fin m → LineTuple 1) :=
  Functor.pi' fun β => (pushFunctor (n := 1) (SegalGamma.segalMorphism m β).hom.toFun
    (SegalGamma.segalMorphism m β).hom.map_point).functor

/-- The colour `1` comes from one colour of a tuple. -/
theorem preimage_single (β : Fin m) :
    ColourSet.preimage (n := 1) (SegalGamma.segalMorphism m β).hom.toFun
      (SegalGamma.segalMorphism m β).hom.map_point (ColourSet.single 0) = ColourSet.single β :=
  Subtype.ext (funext fun j => by
    change decide ((if j.val = β.succ.val then (1 : Fin 2) else 0) = Fin.succ 0) = _
    split_ifs with hj <;> simp_all [ColourSet.single, Fin.ext_iff])

/-- The parity of a single colour of a standard tuple. -/
theorem parity_ofParities_single (p : Fin (m + 1) → ZMod 2) (β : Fin m) :
    (ofParities p).parity (ColourSet.single β) = p β.succ := by
  simp [ofParities, ColourSet.single]

/-- **The Segal condition.** -/
theorem isEquivalence_segalFunctor (m : ℕ) : (segalFunctor m).IsEquivalence where
  faithful := ⟨fun {c d} f g h => Hom.ext (f.sign_split.eq g.sign_split fun j => by
    have := congrFun (congrArg Hom.sign (congrFun h j)) (ColourSet.single 0)
    change f.sign _ = g.sign _ at this
    rwa [preimage_single] at this)⟩
  full := ⟨fun {c d} g => by
    have hp : c.parity = d.parity := c.parity_split.eq d.parity_split fun j => by
      have := congrFun (g j).parity_eq (ColourSet.single 0)
      change c.parity _ = d.parity _ at this
      rwa [preimage_single] at this
    obtain ⟨f, hf⟩ := exists_hom hp fun j => (g j).sign (ColourSet.single 0)
    refine ⟨f, funext fun j => Hom.ext (Hom.sign_split _ |>.eq (g j).sign_split fun i => ?_)⟩
    obtain rfl : i = 0 := Subsingleton.elim i 0
    change f.sign (ColourSet.preimage _ _ _) = _
    rw [preimage_single, hf]⟩
  essSurj := ⟨fun Y => by
    let c : LineTuple m :=
      ofParities (Fin.cons 0 fun j => (Y j).parity (ColourSet.single 0))
    have hp : ∀ j, ((segalFunctor m).obj c j).parity = (Y j).parity := fun j =>
      ((segalFunctor m).obj c j).parity_split.eq (Y j).parity_split fun i => by
        obtain rfl : i = 0 := Subsingleton.elim i 0
        change c.parity _ = _
        rw [preimage_single, parity_ofParities_single, Fin.cons_succ]
    exact ⟨c, ⟨CategoryTheory.Pi.isoMk fun j => isoOfHom (exists_hom (hp j) 0).choose⟩⟩⟩

end LineTuple

/-- **The target of lines is symmetric monoidal.** -/
theorem isSymmetricMonoidal_lineTupleGamma :
    IsSymmetricMonoidal (lineTupleGamma ⋙ orderedNerve) :=
  isSymmetricMonoidal_orderedNerve lineTupleGamma fun m b =>
    isEquivalence_pi_chainMap _ (LineTuple.isEquivalence_segalFunctor m)
      (fun _ _ _ _ h => (LineTuple.isEquivalence_segalFunctor m).faithful.map_injective (funext h))
      b

end CobordismProgram.HalfDualizableTarget
