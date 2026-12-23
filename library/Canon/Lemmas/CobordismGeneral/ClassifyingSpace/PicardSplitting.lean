import Canon.Lemmas.CobordismGeneral.ClassifyingSpace.Translation
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Group.Hom.Basic

/-!
# Splitting a Picard groupoid with components the integers

A Picard groupoid whose components are the integers has one obstruction to being the product of
the integers and a one-object groupoid: the loop at the unit given by exchanging two copies of
the generator.  After a homomorphism killing this loop there is a map to the cocycle groupoids
that restricts to the homomorphism on the loops at the unit, strictly natural on Segal's category.

## Main definitions

* `CobordismGeneral.GradedPicard.weight π`: a function of morphisms extending the translation.

## Main results

* `CobordismGeneral.GradedPicard.exists_cocycleFunctor`: the map to the cocycle groupoids.
-/

open CategoryTheory HigherCat

namespace CobordismGeneral

/-- Every function on the integers has a primitive for the difference operator. -/
theorem exists_int_sub_eq {Q : Type*} [AddCommGroup Q] (f : ℤ → Q) :
    ∃ S : ℤ → Q, S 0 = 0 ∧ ∀ b, S (b + 1) = S b + f b := by
  refine ⟨fun b => if 0 ≤ b then ∑ i ∈ Finset.range b.toNat, f i
    else -∑ i ∈ Finset.range (-b).toNat, f (-(i : ℤ) - 1), by simp, fun b => ?_⟩
  dsimp only
  obtain ⟨n, rfl | rfl⟩ := b.eq_nat_or_neg
  · rw [if_pos (by omega), if_pos (by omega), show ((n : ℤ) + 1).toNat = n + 1 by omega,
      Int.toNat_natCast, Finset.sum_range_succ]
  · rcases n with _ | _ | n
    · simp
    · simp
    · rw [if_neg (by omega), if_neg (by omega),
        show (-(-((n + 1 + 1 : ℕ) : ℤ) + 1)).toNat = n + 1 by omega,
        show (- -((n + 1 + 1 : ℕ) : ℤ)).toNat = n + 1 + 1 by omega,
        Finset.sum_range_succ _ (n + 1), neg_add,
        show -((n + 1 + 1 : ℕ) : ℤ) = -((n + 1 : ℕ) : ℤ) - 1 by omega]
      abel

/-- On the integers every function satisfying the pentagon identity is a coboundary. -/
theorem exists_int_coboundary {Q : Type*} [AddCommGroup Q] (κ : ℤ → ℤ → ℤ → Q)
    (pentagon : ∀ a b c d : ℤ,
      κ (a + b) c d + κ a b (c + d) = κ a b c + κ a (b + c) d + κ b c d) :
    ∃ K : ℤ → ℤ → Q, ∀ a b c, κ a b c = K a b + K (a + b) c - K b c - K a (b + c) := by
  choose S hS₀ hS using fun a => exists_int_sub_eq fun b => κ a b 1
  let K : ℤ → ℤ → Q := fun a b => κ a 0 1 - S a b
  let δ : ℤ → ℤ → ℤ → Q := fun a b c => K a b + K (a + b) c - K b c - K a (b + c)
  have hK1 : ∀ a, K a 1 = 0 := fun a => by
    have h := hS a 0
    rw [zero_add, hS₀ a, zero_add] at h
    simp only [K, h, sub_self]
  have hδ1 : ∀ a b, κ a b 1 - δ a b 1 = 0 := fun a b => by
    simp only [δ, hK1, K, hS a b]
    abel
  have step : ∀ a b c, κ a b (c + 1) - δ a b (c + 1) = κ a b c - δ a b c := by
    intro a b c
    have p := pentagon a b c 1
    have p' : δ (a + b) c 1 + δ a b (c + 1) = δ a b c + δ a (b + c) 1 + δ b c 1 := by
      simp only [δ, add_assoc]
      abel
    have h₁ := sub_eq_zero.1 (hδ1 (a + b) c)
    have h₂ := sub_eq_zero.1 (hδ1 a (b + c))
    have h₃ := sub_eq_zero.1 (hδ1 b c)
    rw [h₁, h₂, h₃] at p
    rw [← sub_eq_zero]
    refine Eq.trans ?_ (sub_eq_zero.2 (congrArg₂ (· - ·) p p'))
    abel
  have hzero : ∀ a b c, κ a b c = δ a b c := by
    intro a b c
    have h : ∀ c : ℤ, κ a b c - δ a b c = κ a b 0 - δ a b 0 := fun c => by
      induction c using Int.induction_on with
      | zero => rfl
      | succ i ih => rw [step]; exact ih
      | pred i ih =>
        have h' := step a b (-(i : ℤ) - 1)
        rw [sub_add_cancel] at h'
        rw [← h']
        exact ih
    exact sub_eq_zero.1 ((h c).trans ((h 1).symm.trans (hδ1 a b)))
  exact ⟨K, hzero⟩

namespace GradedPicard

open GammaHom

variable (P : GradedPicard) {m k : ℕ}

/-- A chosen object of given degree. -/
noncomputable def rep (d : ℤ) : P.Carrier 1 := (P.deg_surjective d).choose

/-- A chosen morphism to the chosen object of the same degree. -/
noncomputable def toRep (x : P.Carrier 1) (d : ℤ) (h : P.deg x = d) : x ⟶ P.rep d :=
  ((P.deg_eq_iff x (P.rep d)).2 (h.trans (P.deg_surjective d).choose_spec.symm)).some

section Weight

variable {P} {Q : Type} [AddCommGroup Q] (π : P.Loops →+ Q)

/-- The weight of a morphism: the translated loop that it makes with the chosen morphisms. -/
noncomputable def weight {x y : P.Carrier 1} (f : x ⟶ y) : Q :=
  π (P.translate (P.rep (P.deg x)) (Groupoid.inv (P.toRep x _ rfl) ≫ f ≫
    P.toRep y _ ((P.deg_eq_iff x y).1 ⟨f⟩).symm))

/-- The weight computed at the common degree. -/
theorem weight_eq {x y : P.Carrier 1} (f : x ⟶ y) (d : ℤ) (hx : P.deg x = d) (hy : P.deg y = d) :
    weight π f =
      π (P.translate (P.rep d) (Groupoid.inv (P.toRep x d hx) ≫ f ≫ P.toRep y d hy)) := by
  subst hx
  rfl

/-- The weight of a composite is the sum. -/
theorem weight_comp {x y w : P.Carrier 1} (f : x ⟶ y) (g : y ⟶ w) :
    weight π (f ≫ g) = weight π f + weight π g := by
  have hy : P.deg y = P.deg x := ((P.deg_eq_iff x y).1 ⟨f⟩).symm
  have hw : P.deg w = P.deg x := ((P.deg_eq_iff x w).1 ⟨f ≫ g⟩).symm
  rw [weight_eq π (f ≫ g) _ rfl hw, weight_eq π f _ rfl hy, weight_eq π g _ hy hw, ← map_add,
    ← P.translate_comp]
  simp

/-- Identities have weight zero. -/
theorem weight_id (x : P.Carrier 1) : weight π (𝟙 x) = 0 := by
  simpa using weight_comp π (𝟙 x) (𝟙 x)

/-- Transports along equalities have weight zero. -/
theorem weight_eqToHom {x y : P.Carrier 1} (h : x = y) : weight π (eqToHom h) = 0 := by
  subst h
  exact weight_id π x

/-- The weight of an inverse is the negative. -/
theorem weight_inv {x y : P.Carrier 1} (f : x ⟶ y) :
    weight π (Groupoid.inv f) = -weight π f := by
  rw [eq_neg_iff_add_eq_zero, ← weight_comp, Groupoid.inv_comp, weight_id]

/-- The weight of a loop is its translate. -/
theorem weight_loop {x : P.Carrier 1} (e : x ⟶ x) : weight π e = π (P.translate x e) := by
  rw [weight_eq π e _ rfl rfl, P.translate_conj]

/-- The weight of a morphism pushed twice is that of the push along the composite. -/
theorem weight_push_push (f : GammaHom m k) (g : GammaHom k 1) {u v : P.Carrier m} (e : u ⟶ v) :
    weight π ((P.push g).map ((P.push f).map e)) = weight π ((P.push (f ≫ g)).map e) := by
  rw [P.push_map_push f g rfl, weight_comp, weight_comp, weight_eqToHom, weight_eqToHom,
    zero_add, add_zero]

/-- The weights of a morphism over `⟨m⟩` at all the parts. -/
noncomputable def weights {u v : P.Carrier m} (e : u ⟶ v) (s : GammaHom m 1) : Q :=
  weight π ((P.push s).map e)

/-- The failure of additivity of the weight on a morphism over `⟨2⟩`. -/
noncomputable def excess {u v : P.Carrier 2} (e : u ⟶ v) : Q :=
  defect (weights π e) (𝟙 _)

/-- The excess of a composite is the sum. -/
theorem excess_comp {u v w : P.Carrier 2} (e : u ⟶ v) (e' : v ⟶ w) :
    excess π (e ≫ e') = excess π e + excess π e' := by
  simp only [excess, ← defect_add]
  congr 1
  funext s
  exact (congrArg (weight π) ((P.push s).map_comp e e')).trans (weight_comp π _ _)

/-- Loops have no excess. -/
theorem excess_loop {u : P.Carrier 2} (e : u ⟶ u) : excess π e = 0 := by
  show weights π e (𝟙 _ ≫ _) - weights π e (𝟙 _ ≫ _) - weights π e (𝟙 _ ≫ _) = 0
  erw [Category.id_comp, Category.id_comp, Category.id_comp]
  simp only [weights, weight_loop]
  rw [P.translate_fold e, map_add]
  abel

/-- The excess of a pushed morphism is the defect of its weights. -/
theorem excess_push (g : GammaHom m 2) {u v : P.Carrier m} (e : u ⟶ v) :
    excess π ((P.push g).map e) = defect (weights π e) g := by
  simp only [excess, defect, weights]
  erw [Category.id_comp, Category.id_comp, Category.id_comp]
  simp only [weight_push_push]

/-- The excess is the difference of a function of objects. -/
theorem exists_potential :
    ∃ D : P.Carrier 2 → Q, ∀ {u v : P.Carrier 2} (e : u ⟶ v), excess π e = D v - D u := by
  choose R hR₀ hR₁ using fun ab : ℤ × ℤ => P.exists_deg_eq_two ab.1 ab.2
  have hR : ∀ u : P.Carrier 2,
      Nonempty (R (P.deg ((P.entry 0).obj u), P.deg ((P.entry 1).obj u)) ⟶ u) := fun u =>
    P.nonempty_hom (Fin.cases (hR₀ _) (Fin.cases (hR₁ _) fun i => i.elim0))
  refine ⟨fun u => excess π (hR u).some, fun {u v} e => ?_⟩
  have h : R (P.deg ((P.entry 0).obj v), P.deg ((P.entry 1).obj v)) =
      R (P.deg ((P.entry 0).obj u), P.deg ((P.entry 1).obj u)) := by
    rw [((P.deg_eq_iff _ _).1 ⟨(P.entry 0).map e⟩), ((P.deg_eq_iff _ _).1 ⟨(P.entry 1).map e⟩)]
  have key : excess π ((hR u).some ≫ e) = excess π (eqToHom h.symm ≫ (hR v).some) := by
    have h' : (hR u).some ≫ e = ((hR u).some ≫ e ≫ Groupoid.inv (eqToHom h.symm ≫ (hR v).some)) ≫
        eqToHom h.symm ≫ (hR v).some := by
      simp
    rw [h', excess_comp, excess_loop, zero_add]
  have h0 : ∀ {a b : P.Carrier 2} (hab : a = b), excess π (eqToHom hab) = 0 := fun hab => by
    subst hab
    exact excess_loop π _
  rw [excess_comp, excess_comp, h0, zero_add] at key
  exact eq_sub_of_add_eq' key

variable {π}

/-- The expression that vanishes for a cocycle, at an object over `⟨3⟩`. -/
noncomputable def associativity (D : P.Carrier 2 → Q) (w : P.Carrier 3) : Q :=
  D ((P.push keepLeft).obj w) + D ((P.push joinLeft).obj w) - D ((P.push keepRight).obj w) -
    D ((P.push joinRight).obj w)

/-- The cocycle expression is the same on connected objects. -/
theorem associativity_congr {D : P.Carrier 2 → Q}
    (hD : ∀ {u v : P.Carrier 2} (e : u ⟶ v), excess π e = D v - D u) {w w' : P.Carrier 3}
    (e : w ⟶ w') : associativity D w = associativity D w' := by
  have h : ∀ g : GammaHom 3 2,
      D ((P.push g).obj w') = D ((P.push g).obj w) + defect (weights π e) g := fun g => by
    rw [← excess_push, hD, add_sub_cancel]
  have e₁ : (keepLeft : GammaHom 3 2) ≫ SegalGamma.fold =
      joinLeft ≫ SegalGamma.segalMorphism 2 0 := SegalGamma.hom_ext (by decide)
  have e₂ : (joinLeft : GammaHom 3 2) ≫ SegalGamma.fold = joinRight ≫ SegalGamma.fold :=
    SegalGamma.hom_ext (by decide)
  have e₃ : (keepLeft : GammaHom 3 2) ≫ SegalGamma.segalMorphism 2 0 =
      joinRight ≫ SegalGamma.segalMorphism 2 0 := SegalGamma.hom_ext (by decide)
  have e₄ : (keepLeft : GammaHom 3 2) ≫ SegalGamma.segalMorphism 2 1 =
      keepRight ≫ SegalGamma.segalMorphism 2 0 := SegalGamma.hom_ext (by decide)
  have e₅ : (joinLeft : GammaHom 3 2) ≫ SegalGamma.segalMorphism 2 1 =
      keepRight ≫ SegalGamma.segalMorphism 2 1 := SegalGamma.hom_ext (by decide)
  have e₆ : (keepRight : GammaHom 3 2) ≫ SegalGamma.fold =
      joinRight ≫ SegalGamma.segalMorphism 2 1 := SegalGamma.hom_ext (by decide)
  simp only [associativity, h, defect, e₁, e₂, e₃, e₄, e₅, e₆]
  abel

/-- The cocycle expression satisfies the pentagon identity at every object over `⟨4⟩`. -/
theorem associativity_pentagon (D : P.Carrier 2 → Q) (v : P.Carrier 4) :
    associativity D ((P.push (SegalGamma.ofFun ![1, 1, 2, 3])).obj v) +
        associativity D ((P.push (SegalGamma.ofFun ![1, 2, 3, 3])).obj v) =
      associativity D ((P.push (SegalGamma.ofFun ![1, 2, 3, 0])).obj v) +
        associativity D ((P.push (SegalGamma.ofFun ![1, 2, 2, 3])).obj v) +
          associativity D ((P.push (SegalGamma.ofFun ![0, 1, 2, 3])).obj v) := by
  have c₁ : (SegalGamma.ofFun ![1, 1, 2, 3] : GammaHom 4 3) ≫ keepLeft =
      SegalGamma.ofFun ![1, 1, 2, 0] := SegalGamma.hom_ext (by decide)
  have c₂ : (SegalGamma.ofFun ![1, 1, 2, 3] : GammaHom 4 3) ≫ joinLeft =
      SegalGamma.ofFun ![1, 1, 1, 2] := SegalGamma.hom_ext (by decide)
  have c₃ : (SegalGamma.ofFun ![1, 1, 2, 3] : GammaHom 4 3) ≫ keepRight =
      SegalGamma.ofFun ![0, 0, 1, 2] := SegalGamma.hom_ext (by decide)
  have c₄ : (SegalGamma.ofFun ![1, 1, 2, 3] : GammaHom 4 3) ≫ joinRight =
      SegalGamma.ofFun ![1, 1, 2, 2] := SegalGamma.hom_ext (by decide)
  have c₅ : (SegalGamma.ofFun ![1, 2, 3, 3] : GammaHom 4 3) ≫ keepLeft =
      SegalGamma.ofFun ![1, 2, 0, 0] := SegalGamma.hom_ext (by decide)
  have c₆ : (SegalGamma.ofFun ![1, 2, 3, 3] : GammaHom 4 3) ≫ joinLeft =
      SegalGamma.ofFun ![1, 1, 2, 2] := SegalGamma.hom_ext (by decide)
  have c₇ : (SegalGamma.ofFun ![1, 2, 3, 3] : GammaHom 4 3) ≫ keepRight =
      SegalGamma.ofFun ![0, 1, 2, 2] := SegalGamma.hom_ext (by decide)
  have c₈ : (SegalGamma.ofFun ![1, 2, 3, 3] : GammaHom 4 3) ≫ joinRight =
      SegalGamma.ofFun ![1, 2, 2, 2] := SegalGamma.hom_ext (by decide)
  have c₉ : (SegalGamma.ofFun ![1, 2, 3, 0] : GammaHom 4 3) ≫ keepLeft =
      SegalGamma.ofFun ![1, 2, 0, 0] := SegalGamma.hom_ext (by decide)
  have d₁ : (SegalGamma.ofFun ![1, 2, 3, 0] : GammaHom 4 3) ≫ joinLeft =
      SegalGamma.ofFun ![1, 1, 2, 0] := SegalGamma.hom_ext (by decide)
  have d₂ : (SegalGamma.ofFun ![1, 2, 3, 0] : GammaHom 4 3) ≫ keepRight =
      SegalGamma.ofFun ![0, 1, 2, 0] := SegalGamma.hom_ext (by decide)
  have d₃ : (SegalGamma.ofFun ![1, 2, 3, 0] : GammaHom 4 3) ≫ joinRight =
      SegalGamma.ofFun ![1, 2, 2, 0] := SegalGamma.hom_ext (by decide)
  have d₄ : (SegalGamma.ofFun ![1, 2, 2, 3] : GammaHom 4 3) ≫ keepLeft =
      SegalGamma.ofFun ![1, 2, 2, 0] := SegalGamma.hom_ext (by decide)
  have d₅ : (SegalGamma.ofFun ![1, 2, 2, 3] : GammaHom 4 3) ≫ joinLeft =
      SegalGamma.ofFun ![1, 1, 1, 2] := SegalGamma.hom_ext (by decide)
  have d₆ : (SegalGamma.ofFun ![1, 2, 2, 3] : GammaHom 4 3) ≫ keepRight =
      SegalGamma.ofFun ![0, 1, 1, 2] := SegalGamma.hom_ext (by decide)
  have d₇ : (SegalGamma.ofFun ![1, 2, 2, 3] : GammaHom 4 3) ≫ joinRight =
      SegalGamma.ofFun ![1, 2, 2, 2] := SegalGamma.hom_ext (by decide)
  have d₈ : (SegalGamma.ofFun ![0, 1, 2, 3] : GammaHom 4 3) ≫ keepLeft =
      SegalGamma.ofFun ![0, 1, 2, 0] := SegalGamma.hom_ext (by decide)
  have d₉ : (SegalGamma.ofFun ![0, 1, 2, 3] : GammaHom 4 3) ≫ joinLeft =
      SegalGamma.ofFun ![0, 1, 1, 2] := SegalGamma.hom_ext (by decide)
  have f₁ : (SegalGamma.ofFun ![0, 1, 2, 3] : GammaHom 4 3) ≫ keepRight =
      SegalGamma.ofFun ![0, 0, 1, 2] := SegalGamma.hom_ext (by decide)
  have f₂ : (SegalGamma.ofFun ![0, 1, 2, 3] : GammaHom 4 3) ≫ joinRight =
      SegalGamma.ofFun ![0, 1, 2, 2] := SegalGamma.hom_ext (by decide)
  simp only [associativity, P.push_obj_push _ _ c₁, P.push_obj_push _ _ c₂,
    P.push_obj_push _ _ c₃, P.push_obj_push _ _ c₄, P.push_obj_push _ _ c₅,
    P.push_obj_push _ _ c₆, P.push_obj_push _ _ c₇, P.push_obj_push _ _ c₈,
    P.push_obj_push _ _ c₉, P.push_obj_push _ _ d₁, P.push_obj_push _ _ d₂,
    P.push_obj_push _ _ d₃, P.push_obj_push _ _ d₄, P.push_obj_push _ _ d₅,
    P.push_obj_push _ _ d₆, P.push_obj_push _ _ d₇, P.push_obj_push _ _ d₈,
    P.push_obj_push _ _ d₉, P.push_obj_push _ _ f₁, P.push_obj_push _ _ f₂]
  abel

/-- The degree of the union of two parts is the sum. -/
theorem deg_push_fold (g : GammaHom m 2) {c a b : GammaHom m 1} (hc : g ≫ SegalGamma.fold = c)
    (ha : g ≫ SegalGamma.segalMorphism 2 0 = a) (hb : g ≫ SegalGamma.segalMorphism 2 1 = b)
    (z : P.Carrier m) :
    P.deg ((P.push c).obj z) = P.deg ((P.push a).obj z) + P.deg ((P.push b).obj z) := by
  rw [← P.push_obj_push g _ hc, ← P.push_obj_push g _ ha, ← P.push_obj_push g _ hb]
  exact P.deg_fold _

/-- The degree of an entry of a pushed object. -/
theorem deg_entry_push (h : GammaHom m k) (β : Fin k) {c : GammaHom m 1}
    (hc : h ≫ SegalGamma.segalMorphism k β = c) (z : P.Carrier m) :
    P.deg ((P.entry β).obj ((P.push h).obj z)) = P.deg ((P.push c).obj z) :=
  congrArg P.deg (P.push_obj_push h _ hc z)

/-- A potential can be corrected to satisfy the cocycle equation. -/
theorem exists_associative_potential {D : P.Carrier 2 → Q}
    (hD : ∀ {u v : P.Carrier 2} (e : u ⟶ v), excess π e = D v - D u) :
    ∃ K : ℤ → ℤ → Q, ∀ w : P.Carrier 3,
      associativity (fun u => D u - K (P.deg ((P.entry 0).obj u)) (P.deg ((P.entry 1).obj u))) w
        = 0 := by
  choose W hW using fun a : ℤ × ℤ × ℤ => P.exists_deg_eq (m := 3) ![a.1, a.2.1, a.2.2]
  let κ : ℤ → ℤ → ℤ → Q := fun a b c => associativity D (W (a, b, c))
  have hκ : ∀ (w : P.Carrier 3) (a b c : ℤ), P.deg ((P.entry 0).obj w) = a →
      P.deg ((P.entry 1).obj w) = b → P.deg ((P.entry 2).obj w) = c →
        associativity D w = κ a b c := by
    intro w a b c ha hb hc
    obtain ⟨e⟩ := P.nonempty_hom (u := w) (v := W (a, b, c))
      (Fin.cases (ha.trans (hW (a, b, c) 0).symm) (Fin.cases (hb.trans (hW (a, b, c) 1).symm)
        (Fin.cases (hc.trans (hW (a, b, c) 2).symm) fun i => i.elim0)))
    exact associativity_congr hD e
  have pentagon : ∀ a b c d : ℤ,
      κ (a + b) c d + κ a b (c + d) = κ a b c + κ a (b + c) d + κ b c d := by
    intro a b c d
    obtain ⟨v, hv⟩ := P.exists_deg_eq (m := 4) ![a, b, c, d]
    have hv0 : P.deg ((P.push (SegalGamma.segalMorphism 4 0)).obj v) = a := hv 0
    have hv1 : P.deg ((P.push (SegalGamma.segalMorphism 4 1)).obj v) = b := hv 1
    have hv2 : P.deg ((P.push (SegalGamma.segalMorphism 4 2)).obj v) = c := hv 2
    have hv3 : P.deg ((P.push (SegalGamma.segalMorphism 4 3)).obj v) = d := hv 3
    have hv01 : P.deg ((P.push (SegalGamma.ofFun ![1, 1, 0, 0])).obj v) = a + b := by
      rw [deg_push_fold (SegalGamma.ofFun ![1, 2, 0, 0])
        (a := SegalGamma.segalMorphism 4 0) (b := SegalGamma.segalMorphism 4 1)
        (SegalGamma.hom_ext (by decide)) (SegalGamma.hom_ext (by decide))
        (SegalGamma.hom_ext (by decide)), hv0, hv1]
    have hv12 : P.deg ((P.push (SegalGamma.ofFun ![0, 1, 1, 0])).obj v) = b + c := by
      rw [deg_push_fold (SegalGamma.ofFun ![0, 1, 2, 0])
        (a := SegalGamma.segalMorphism 4 1) (b := SegalGamma.segalMorphism 4 2)
        (SegalGamma.hom_ext (by decide)) (SegalGamma.hom_ext (by decide))
        (SegalGamma.hom_ext (by decide)), hv1, hv2]
    have hv23 : P.deg ((P.push (SegalGamma.ofFun ![0, 0, 1, 1])).obj v) = c + d := by
      rw [deg_push_fold (SegalGamma.ofFun ![0, 0, 1, 2])
        (a := SegalGamma.segalMorphism 4 2) (b := SegalGamma.segalMorphism 4 3)
        (SegalGamma.hom_ext (by decide)) (SegalGamma.hom_ext (by decide))
        (SegalGamma.hom_ext (by decide)), hv2, hv3]
    rw [← hκ ((P.push (SegalGamma.ofFun ![1, 1, 2, 3])).obj v) (a + b) c d
        ((deg_entry_push _ _ (SegalGamma.hom_ext (by decide)) v).trans hv01)
        ((deg_entry_push _ _ (SegalGamma.hom_ext (by decide)) v).trans hv2)
        ((deg_entry_push _ _ (SegalGamma.hom_ext (by decide)) v).trans hv3),
      ← hκ ((P.push (SegalGamma.ofFun ![1, 2, 3, 3])).obj v) a b (c + d)
        ((deg_entry_push _ _ (SegalGamma.hom_ext (by decide)) v).trans hv0)
        ((deg_entry_push _ _ (SegalGamma.hom_ext (by decide)) v).trans hv1)
        ((deg_entry_push _ _ (SegalGamma.hom_ext (by decide)) v).trans hv23),
      ← hκ ((P.push (SegalGamma.ofFun ![1, 2, 3, 0])).obj v) a b c
        ((deg_entry_push _ _ (SegalGamma.hom_ext (by decide)) v).trans hv0)
        ((deg_entry_push _ _ (SegalGamma.hom_ext (by decide)) v).trans hv1)
        ((deg_entry_push _ _ (SegalGamma.hom_ext (by decide)) v).trans hv2),
      ← hκ ((P.push (SegalGamma.ofFun ![1, 2, 2, 3])).obj v) a (b + c) d
        ((deg_entry_push _ _ (SegalGamma.hom_ext (by decide)) v).trans hv0)
        ((deg_entry_push _ _ (SegalGamma.hom_ext (by decide)) v).trans hv12)
        ((deg_entry_push _ _ (SegalGamma.hom_ext (by decide)) v).trans hv3),
      ← hκ ((P.push (SegalGamma.ofFun ![0, 1, 2, 3])).obj v) b c d
        ((deg_entry_push _ _ (SegalGamma.hom_ext (by decide)) v).trans hv1)
        ((deg_entry_push _ _ (SegalGamma.hom_ext (by decide)) v).trans hv2)
        ((deg_entry_push _ _ (SegalGamma.hom_ext (by decide)) v).trans hv3)]
    exact associativity_pentagon D v
  obtain ⟨K, hzero⟩ := exists_int_coboundary κ pentagon
  refine ⟨K, fun w => ?_⟩
  have hl0 := deg_entry_push (P := P) keepLeft 0 (c := SegalGamma.segalMorphism 3 0)
    (SegalGamma.hom_ext (by decide)) w
  have hl1 := deg_entry_push (P := P) keepLeft 1 (c := SegalGamma.segalMorphism 3 1)
    (SegalGamma.hom_ext (by decide)) w
  have hr0 := deg_entry_push (P := P) keepRight 0 (c := SegalGamma.segalMorphism 3 1)
    (SegalGamma.hom_ext (by decide)) w
  have hr1 := deg_entry_push (P := P) keepRight 1 (c := SegalGamma.segalMorphism 3 2)
    (SegalGamma.hom_ext (by decide)) w
  have hL1 := deg_entry_push (P := P) joinLeft 1 (c := SegalGamma.segalMorphism 3 2)
    (SegalGamma.hom_ext (by decide)) w
  have hR0 := deg_entry_push (P := P) joinRight 0 (c := SegalGamma.segalMorphism 3 0)
    (SegalGamma.hom_ext (by decide)) w
  have hL0 : P.deg ((P.entry 0).obj ((P.push joinLeft).obj w)) =
      P.deg ((P.entry 0).obj w) + P.deg ((P.entry 1).obj w) :=
    (deg_entry_push (P := P) joinLeft 0 rfl w).trans
      (deg_push_fold keepLeft (SegalGamma.hom_ext (by decide))
        (SegalGamma.hom_ext (by decide)) (SegalGamma.hom_ext (by decide)) w)
  have hR1 : P.deg ((P.entry 1).obj ((P.push joinRight).obj w)) =
      P.deg ((P.entry 1).obj w) + P.deg ((P.entry 2).obj w) :=
    (deg_entry_push (P := P) joinRight 1 rfl w).trans
      (deg_push_fold keepRight (SegalGamma.hom_ext (by decide))
        (SegalGamma.hom_ext (by decide)) (SegalGamma.hom_ext (by decide)) w)
  have h := (hκ w _ _ _ rfl rfl rfl).trans (hzero _ _ _)
  refine Eq.trans ?_ (sub_eq_zero.2 h)
  simp only [associativity, hl0, hl1, hr0, hr1, hL0, hL1, hR0, hR1]
  abel

/-- For an associative potential its change under the exchange is additive in the first part. -/
theorem sub_exchange_joinLeft {D : P.Carrier 2 → Q} (hA : ∀ w, associativity D w = 0)
    (w : P.Carrier 3) :
    D ((P.push joinLeft).obj w) - D ((P.push exchange).obj ((P.push joinLeft).obj w)) =
      (D ((P.push (SegalGamma.ofFun ![1, 0, 2])).obj w) -
          D ((P.push exchange).obj ((P.push (SegalGamma.ofFun ![1, 0, 2])).obj w))) +
        (D ((P.push keepRight).obj w) -
          D ((P.push exchange).obj ((P.push keepRight).obj w))) := by
  have a₁ := hA w
  have a₂ := hA ((P.push (SegalGamma.ofFun ![2, 3, 1])).obj w)
  have a₃ := hA ((P.push (SegalGamma.ofFun ![1, 3, 2])).obj w)
  have t₁ : (joinLeft : GammaHom 3 2) ≫ exchange = SegalGamma.ofFun ![2, 2, 1] :=
    SegalGamma.hom_ext (by decide)
  have t₂ : (SegalGamma.ofFun ![1, 0, 2] : GammaHom 3 2) ≫ exchange =
      SegalGamma.ofFun ![2, 0, 1] := SegalGamma.hom_ext (by decide)
  have t₃ : (keepRight : GammaHom 3 2) ≫ exchange = SegalGamma.ofFun ![0, 2, 1] :=
    SegalGamma.hom_ext (by decide)
  have c₁ : (SegalGamma.ofFun ![2, 3, 1] : GammaHom 3 3) ≫ keepLeft =
      SegalGamma.ofFun ![2, 0, 1] := SegalGamma.hom_ext (by decide)
  have c₂ : (SegalGamma.ofFun ![2, 3, 1] : GammaHom 3 3) ≫ joinLeft =
      SegalGamma.ofFun ![1, 2, 1] := SegalGamma.hom_ext (by decide)
  have c₃ : (SegalGamma.ofFun ![2, 3, 1] : GammaHom 3 3) ≫ keepRight =
      SegalGamma.ofFun ![1, 2, 0] := SegalGamma.hom_ext (by decide)
  have c₄ : (SegalGamma.ofFun ![2, 3, 1] : GammaHom 3 3) ≫ joinRight =
      SegalGamma.ofFun ![2, 2, 1] := SegalGamma.hom_ext (by decide)
  have c₅ : (SegalGamma.ofFun ![1, 3, 2] : GammaHom 3 3) ≫ keepLeft =
      SegalGamma.ofFun ![1, 0, 2] := SegalGamma.hom_ext (by decide)
  have c₆ : (SegalGamma.ofFun ![1, 3, 2] : GammaHom 3 3) ≫ joinLeft =
      SegalGamma.ofFun ![1, 2, 1] := SegalGamma.hom_ext (by decide)
  have c₇ : (SegalGamma.ofFun ![1, 3, 2] : GammaHom 3 3) ≫ keepRight =
      SegalGamma.ofFun ![0, 2, 1] := SegalGamma.hom_ext (by decide)
  have c₈ : (SegalGamma.ofFun ![1, 3, 2] : GammaHom 3 3) ≫ joinRight =
      SegalGamma.ofFun ![1, 2, 2] := SegalGamma.hom_ext (by decide)
  simp only [associativity, P.push_obj_push _ _ t₁, P.push_obj_push _ _ t₂,
    P.push_obj_push _ _ t₃, P.push_obj_push _ _ c₁, P.push_obj_push _ _ c₂,
    P.push_obj_push _ _ c₃, P.push_obj_push _ _ c₄, P.push_obj_push _ _ c₅,
    P.push_obj_push _ _ c₆, P.push_obj_push _ _ c₇, P.push_obj_push _ _ c₈]
    at a₁ a₂ a₃ ⊢
  rw [← sub_eq_zero]
  refine Eq.trans ?_ (show _ - 0 = (0 : Q) from (sub_zero _).trans
    (congrArg₂ (· + ·) (congrArg₂ (· + ·) a₁ a₂) (congrArg Neg.neg a₃) |>.trans (by simp)))
  abel

/-- The change of a potential under the exchange is the same on connected objects. -/
theorem sub_exchange_congr {D : P.Carrier 2 → Q}
    (hD : ∀ {u v : P.Carrier 2} (e : u ⟶ v), excess π e = D v - D u) {u v : P.Carrier 2}
    (e : u ⟶ v) :
    D v - D ((P.push exchange).obj v) = D u - D ((P.push exchange).obj u) := by
  have e₁ : (exchange : GammaHom 2 2) ≫ SegalGamma.fold = SegalGamma.fold :=
    SegalGamma.hom_ext (by decide)
  have e₂ : (exchange : GammaHom 2 2) ≫ SegalGamma.segalMorphism 2 0 =
      SegalGamma.segalMorphism 2 1 := SegalGamma.hom_ext (by decide)
  have e₃ : (exchange : GammaHom 2 2) ≫ SegalGamma.segalMorphism 2 1 =
      SegalGamma.segalMorphism 2 0 := SegalGamma.hom_ext (by decide)
  have h' := (excess_push (π := π) exchange e).symm.trans (hD _)
  have h'' : excess π e = D v - D u := hD e
  simp only [excess, defect, e₁, e₂, e₃] at h' h''
  erw [Category.id_comp, Category.id_comp, Category.id_comp] at h''
  rw [← sub_eq_zero]
  refine Eq.trans ?_ (sub_eq_zero.2 (congrArg₂ (· - ·) h' h''))
  abel

/-- A corrected potential is symmetric when exchanging two copies of the generator is killed. -/
theorem potential_exchange {D : P.Carrier 2 → Q}
    (hD : ∀ {u v : P.Carrier 2} (e : u ⟶ v), excess π e = D v - D u)
    (hA : ∀ w, associativity D w = 0)
    (h₁ : ∃ z : P.Carrier 2, P.deg ((P.entry 0).obj z) = 1 ∧ P.deg ((P.entry 1).obj z) = 1 ∧
      D ((P.push exchange).obj z) = D z) (u : P.Carrier 2) :
    D ((P.push exchange).obj u) = D u := by
  choose R hR₀ hR₁ using fun ab : ℤ × ℤ => P.exists_deg_eq_two ab.1 ab.2
  let σ : ℤ → ℤ → Q := fun a b => D (R (a, b)) - D ((P.push exchange).obj (R (a, b)))
  have e₂ : (exchange : GammaHom 2 2) ≫ SegalGamma.segalMorphism 2 0 =
      SegalGamma.segalMorphism 2 1 := SegalGamma.hom_ext (by decide)
  have e₃ : (exchange : GammaHom 2 2) ≫ SegalGamma.segalMorphism 2 1 =
      SegalGamma.segalMorphism 2 0 := SegalGamma.hom_ext (by decide)
  have hσ : ∀ (z : P.Carrier 2) (a b : ℤ), P.deg ((P.entry 0).obj z) = a →
      P.deg ((P.entry 1).obj z) = b → D z - D ((P.push exchange).obj z) = σ a b := by
    intro z a b ha hb
    obtain ⟨e⟩ := P.nonempty_hom (u := R (a, b)) (v := z)
      (Fin.cases ((hR₀ (a, b)).trans ha.symm) (Fin.cases ((hR₁ (a, b)).trans hb.symm)
        fun i => i.elim0))
    exact sub_exchange_congr hD e
  have hadd : ∀ a b c, σ (a + b) c = σ a c + σ b c := by
    intro a b c
    obtain ⟨w, hw⟩ := P.exists_deg_eq (m := 3) ![a, b, c]
    have hw0 : P.deg ((P.push (SegalGamma.segalMorphism 3 0)).obj w) = a := hw 0
    have hw1 : P.deg ((P.push (SegalGamma.segalMorphism 3 1)).obj w) = b := hw 1
    have hw2 : P.deg ((P.push (SegalGamma.segalMorphism 3 2)).obj w) = c := hw 2
    have hw01 : P.deg ((P.push (SegalGamma.ofFun ![1, 1, 0])).obj w) = a + b := by
      rw [deg_push_fold keepLeft (a := SegalGamma.segalMorphism 3 0)
        (b := SegalGamma.segalMorphism 3 1) (SegalGamma.hom_ext (by decide))
        (SegalGamma.hom_ext (by decide)) (SegalGamma.hom_ext (by decide)) w, hw0, hw1]
    have s₁ := hσ ((P.push joinLeft).obj w) (a + b) c
      ((deg_entry_push _ _ (SegalGamma.hom_ext (by decide)) w).trans hw01)
      ((deg_entry_push _ _ (SegalGamma.hom_ext (by decide)) w).trans hw2)
    have s₂ := hσ ((P.push (SegalGamma.ofFun ![1, 0, 2])).obj w) a c
      ((deg_entry_push _ _ (SegalGamma.hom_ext (by decide)) w).trans hw0)
      ((deg_entry_push _ _ (SegalGamma.hom_ext (by decide)) w).trans hw2)
    have s₃ := hσ ((P.push keepRight).obj w) b c
      ((deg_entry_push _ _ (SegalGamma.hom_ext (by decide)) w).trans hw1)
      ((deg_entry_push _ _ (SegalGamma.hom_ext (by decide)) w).trans hw2)
    rw [← s₁, ← s₂, ← s₃]
    exact sub_exchange_joinLeft hA w
  have hid : ∀ z : P.Carrier 2, (P.push exchange).obj ((P.push exchange).obj z) = z := fun z =>
    (P.push_obj_push exchange exchange (c := 𝟙 _) (SegalGamma.hom_ext (by decide)) z).trans
      (P.push_obj_id z)
  have hanti : ∀ a b, σ b a = -σ a b := by
    intro a b
    rw [← hσ ((P.push exchange).obj (R (a, b))) b a ((deg_entry_push _ _ e₂ _).trans (hR₁ (a, b)))
      ((deg_entry_push _ _ e₃ _).trans (hR₀ (a, b))), hid]
    simp only [σ, neg_sub]
  obtain ⟨z, hz₀, hz₁, hz⟩ := h₁
  have h11 : σ 1 1 = 0 := by rw [← hσ z 1 1 hz₀ hz₁, hz, sub_self]
  have hlin : ∀ a b, σ a b = a • σ 1 b := fun a b => by
    simpa using map_zsmul (AddMonoidHom.mk' (fun a => σ a b) fun x y => hadd x y b) a 1
  have h := hσ u _ _ rfl rfl
  rw [hlin, hanti (P.deg ((P.entry 1).obj u)) 1, hlin, h11, smul_zero, neg_zero, smul_zero,
    sub_eq_zero] at h
  exact h.symm

/-- A symmetric associative potential gives a natural map to the cocycle groupoids. -/
theorem exists_cocycleFunctor_of_potential {D' : P.Carrier 2 → Q}
    (hD' : ∀ {u v : P.Carrier 2} (e : u ⟶ v), excess π e = D' v - D' u)
    (hK : ∀ w, associativity D' w = 0) (hsymm : ∀ u, D' ((P.push exchange).obj u) = D' u) :
    ∃ F : P.toFunctor ⟶ cocycleGamma Q, ∀ l : P.unit ⟶ P.unit,
      CocyclePoint.Hom.val ((F.app (1 : ℕ)).map l) (SegalGamma.segalMorphism 1 0) = π l := by
  let φ : ∀ (m : ℕ), P.Carrier m → CocyclePoint Q m := fun m u =>
    ⟨fun g => D' ((P.push g).obj u),
      fun g => by rw [← P.push_obj_push g exchange rfl u]; exact hsymm _,
      fun h => by
        have h' := hK ((P.push h).obj u)
        change associativity D' _ = 0 at h'
        simp only [associativity, P.push_obj_push h _ rfl] at h'
        rw [← sub_eq_zero]
        refine Eq.trans ?_ h'
        abel⟩
  let A : ∀ m : ℕ, P.Carrier m ⥤ CocyclePoint Q m := fun m =>
    { obj := φ m
      map := fun e => ⟨weights π e, fun g => by
        rw [← excess_push, hD']
        exact (add_sub_cancel _ _).symm⟩
      map_id := fun u => CocyclePoint.hom_ext (funext fun s =>
        (congrArg (weight π) ((P.push s).map_id u)).trans (weight_id π _))
      map_comp := fun e e' => CocyclePoint.hom_ext (funext fun s =>
        (congrArg (weight π) ((P.push s).map_comp e e')).trans (weight_comp π _ _)) }
  refine ⟨{ app := fun m => A m, naturality := fun m m' h => ?_ }, fun l => ?_⟩
  · refine CategoryTheory.Functor.ext (fun u => CocyclePoint.ext (funext fun g =>
      congrArg D' (P.push_obj_push h g rfl u))) fun u v e => CocyclePoint.hom_ext ?_
    refine Eq.trans ?_ (CocyclePoint.val_conj _ _ ((CocyclePoint.push h).map ((A m).map e))).symm
    exact funext fun s => weight_push_push π h s e
  · change weight π ((P.push (SegalGamma.segalMorphism 1 0)).map l) = π l
    have h1 : (SegalGamma.segalMorphism 1 0 : GammaHom 1 1) = 𝟙 _ :=
      SegalGamma.hom_ext (by decide)
    rw [h1, P.push_map_id, weight_comp, weight_comp, weight_eqToHom, weight_eqToHom, zero_add,
      add_zero, weight_loop, P.translate_unit]

end Weight

/-- A special graded functor maps to the cocycle groupoids of every abelian group that receives
its loops with the exchange of two generators killed, by the given homomorphism on loops. -/
theorem exists_cocycleFunctor (P : GradedPicard) :
    ∃ η : P.Loops, η + η = 0 ∧ ∀ {Q : Type} [AddCommGroup Q] (π : P.Loops →+ Q), π η = 0 →
      ∃ F : P.toFunctor ⟶ cocycleGamma Q, ∀ l : P.unit ⟶ P.unit,
        CocyclePoint.Hom.val ((F.app (1 : ℕ)).map l) (SegalGamma.segalMorphism 1 0) = π l := by
  obtain ⟨z, hz₀, hz₁⟩ := P.exists_deg_eq_two 1 1
  obtain ⟨g⟩ := (P.deg_eq_iff ((P.entry 0).obj z) ((P.entry 1).obj z)).2 (hz₀.trans hz₁.symm)
  have e₁ : (exchange : GammaHom 2 2) ≫ SegalGamma.fold = SegalGamma.fold :=
    SegalGamma.hom_ext (by decide)
  have e₂ : (exchange : GammaHom 2 2) ≫ SegalGamma.segalMorphism 2 0 =
      SegalGamma.segalMorphism 2 1 := SegalGamma.hom_ext (by decide)
  have e₃ : (exchange : GammaHom 2 2) ≫ SegalGamma.segalMorphism 2 1 =
      SegalGamma.segalMorphism 2 0 := SegalGamma.hom_ext (by decide)
  obtain ⟨f, hf₀, hf₁⟩ := P.exists_hom_two (u := z) (v := (P.push exchange).obj z)
    (g ≫ eqToHom (P.push_obj_push _ _ e₂ z).symm)
    (Groupoid.inv g ≫ eqToHom (P.push_obj_push _ _ e₃ z).symm)
  let L : (P.push SegalGamma.fold).obj z ⟶ (P.push SegalGamma.fold).obj z :=
    (P.push SegalGamma.fold).map f ≫ eqToHom (P.push_obj_push _ _ e₁ z)
  have hid : (P.push exchange).obj ((P.push exchange).obj z) = z :=
    (P.push_obj_push exchange exchange (c := 𝟙 _) (SegalGamma.hom_ext (by decide)) z).trans
      (P.push_obj_id z)
  have hff : f ≫ (P.push exchange).map f ≫ eqToHom hid = 𝟙 z := by
    refine P.hom_ext_two ?_ ?_
    · simp [hf₀, eqToHom_map, P.push_map_push _ _ e₂,
        show (P.push (SegalGamma.segalMorphism 2 1)).map f = _ from hf₁]
    · simp [hf₁, eqToHom_map, P.push_map_push _ _ e₃,
        show (P.push (SegalGamma.segalMorphism 2 0)).map f = _ from hf₀]
  have hLL : L ≫ L = 𝟙 _ := by
    have h := congrArg (P.push SegalGamma.fold).map hff
    simp [eqToHom_map, P.push_map_push _ _ e₁] at h
    simpa [L] using h
  refine ⟨P.translate _ L, ?_, fun {Q} _ π hπ => ?_⟩
  · rw [← P.translate_comp, hLL]
    simpa using P.translate_comp (𝟙 ((P.push SegalGamma.fold).obj z)) (𝟙 _)
  obtain ⟨D, hD⟩ := exists_potential π
  obtain ⟨K, hK⟩ := exists_associative_potential hD
  let D' : P.Carrier 2 → Q := fun u =>
    D u - K (P.deg ((P.entry 0).obj u)) (P.deg ((P.entry 1).obj u))
  have hD' : ∀ {u v : P.Carrier 2} (e : u ⟶ v), excess π e = D' v - D' u := fun {u v} e => by
    rw [hD e]
    simp only [D', (P.deg_eq_iff _ _).1 ⟨(P.entry 0).map e⟩,
      (P.deg_eq_iff _ _).1 ⟨(P.entry 1).map e⟩, sub_sub_sub_cancel_right]
  have hsymm : ∀ u, D' ((P.push exchange).obj u) = D' u :=
    potential_exchange hD' hK ⟨z, hz₀, hz₁, by
      rw [← sub_eq_zero, ← hD' f]
      simp only [excess, defect, weights]
      erw [Category.id_comp, Category.id_comp, Category.id_comp]
      have hL : weight π ((P.push SegalGamma.fold).map f) = 0 := by
        have h := weight_comp π ((P.push SegalGamma.fold).map f)
          (eqToHom (P.push_obj_push _ _ e₁ z))
        rw [weight_eqToHom, add_zero, weight_loop] at h
        exact h.symm.trans hπ
      rw [hL, show (P.push (SegalGamma.segalMorphism 2 0)).map f = _ from hf₀,
        show (P.push (SegalGamma.segalMorphism 2 1)).map f = _ from hf₁, weight_comp, weight_comp,
        weight_eqToHom, weight_eqToHom, weight_inv]
      abel⟩
  exact exists_cocycleFunctor_of_potential hD' hK hsymm

end GradedPicard

end CobordismGeneral
