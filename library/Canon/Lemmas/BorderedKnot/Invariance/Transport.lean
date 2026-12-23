/-
Equivalences pass through box products on either side.
-/
import Canon.Lemmas.BorderedKnot.BoxBimodule
import Canon.Lemmas.BorderedKnot.Invariance.Equivalence
import Canon.Lemmas.BorderedKnot.MinimumBimodule

/-!
# Box products of equivalences

A box product with three copies of a cone, on either side, is three copies of the cone of the
box products, up to the names of the generators: the operations stay within a part, pass by an
identity to the next copy, or go forward.  So an equivalence passes to box products as soon as
the box product of the three copies is again a graded bimodule.

This file contains lemmas and auxiliary definitions for them only.

## Main results

* `BorderedKnot.DAOperations.IsEquivalentAlong.box_outer`: box with a fixed inner bimodule.
* `BorderedKnot.DAOperations.IsEquivalentAlong.box_inner`: box with a fixed outer bimodule.
* `BorderedKnot.DAOperations.IsEquivalentD.box_inner`: a bimodule below equivalent structures.
-/

namespace BorderedKnot.DAOperations

open SliceAlgebra

attribute [local instance] Classical.propDecidable

variable {m₃ k₃ m₂ k₂ m₁ k₁ : ℕ} {S₃ S₂ S₁ : Finset ℕ}

/-- A renaming keeps the grading by a one-manifold. -/
theorem IsRelabelling.isGradedBy {P Q : DAOperations m₂ k₂ S₂ m₁ k₁ S₁} {e : P.Gen ≃ Q.Gen}
    (he : IsRelabelling P Q e) {W : ℕ ⊕ ℕ → ℕ ⊕ ℕ} (hP : P.IsGradedBy W) : Q.IsGradedBy W := by
  obtain ⟨hW, hM, gr, h1, h2, h3⟩ := hP
  refine ⟨hW, fun x as y b hb => ?_, fun x => gr (e.symm x), fun x => h1 _, fun x => ?_,
    fun x as y b hb => ?_⟩
  · obtain ⟨x, rfl⟩ := e.surjective x
    obtain ⟨y, rfl⟩ := e.surjective y
    rw [he.op] at hb
    rw [he.maslov, he.maslov]
    exact hM x as y b hb
  · obtain ⟨x, rfl⟩ := e.surjective x
    rw [he.alexander]
    simp only [e.symm_apply_apply]
    exact h2 x
  · obtain ⟨x, rfl⟩ := e.surjective x
    obtain ⟨y, rfl⟩ := e.surjective y
    rw [he.op] at hb
    simp only [e.symm_apply_apply]
    exact h3 x as y b hb

/-- A renaming keeps the laws. -/
theorem IsRelabelling.isDABimodule {P Q : DAOperations m₂ k₂ S₂ m₁ k₁ S₁} {e : P.Gen ≃ Q.Gen}
    (he : IsRelabelling P Q e) (hP : P.IsDABimodule) : Q.IsDABimodule :=
  hP.of_equiv e he.left he.right he.maslov he.alexander he.op

section Copies

variable {C : DAOperations m₂ k₂ S₂ m₁ k₁ S₁}
  {H : C.Gen → List (PureElement m₁ k₁ S₁) → C.Gen → SliceAlgebra m₂ k₂ S₂}

/-- Operations never lead to an earlier copy. -/
theorem threeCopies_copy_le {g h : (threeCopies C H).Gen} {as : List (PureElement m₁ k₁ S₁)}
    (hne : (threeCopies C H).op g as h ≠ 0) : (g.2 : ℕ) ≤ h.2 :=
  not_lt.1 fun hlt => hne (threeCopies_op_back hlt as)

/-- A path never leads to an earlier copy. -/
theorem threeCopies_path_copy_le {steps : List (threeCopies C H).Step}
    {g h : (threeCopies C H).Gen} (hp : (threeCopies C H).pathCoeff g steps h ≠ 0) :
    (g.2 : ℕ) ≤ h.2 :=
  path_induction (fun (g : (threeCopies C H).Gen) _ _ h => (g.2 : ℕ) ≤ h.2) (fun _ => le_rfl)
    (fun _ _ _ _ _ _ _ hb hle => (threeCopies_copy_le fun h0 => hb (by rw [h0]; rfl)).trans hle)
    steps g h hp

/-- A path to the next copy has a step that is an identity. -/
theorem threeCopies_exists_idem_step :
    ∀ (steps : List (threeCopies C H).Step) (g h : (threeCopies C H).Gen),
      (threeCopies C H).pathCoeff g steps h ≠ 0 → (g.2 : ℕ) + 1 = h.2 →
        ∃ z : (threeCopies C H).Gen,
          (([], PureElement.idem (C.left z.1), z) : (threeCopies C H).Step) ∈ steps ∧
            (steps.length = 1 → g.1 = h.1 ∧ z = h)
  | [], g, h, hp, hgh => by
    simp only [pathCoeff] at hp
    split_ifs at hp with e
    · subst e; omega
    · exact absurd rfl hp
  | (u, b, z) :: r, g, h, hp, hgh => by
    simp only [pathCoeff] at hp
    obtain ⟨hb, hr⟩ := mul_ne_zero_iff.1 hp
    have h1 := threeCopies_copy_le (g := g) (h := z) (as := u) fun h0 => hb (by rw [h0]; rfl)
    have h2 := threeCopies_path_copy_le hr
    by_cases hz : (z.2 : ℕ) = g.2
    · obtain ⟨z', hz', -⟩ := threeCopies_exists_idem_step r z h hr (by omega)
      refine ⟨z', List.mem_cons_of_mem _ hz', fun hl => ?_⟩
      have := List.length_pos_of_mem hz'
      simp only [List.length_cons] at hl
      omega
    · rw [threeCopies_op_next (by omega : (g.2 : ℕ) + 1 = z.2)] at hb
      split_ifs at hb with hu
      · obtain ⟨rfl, hgz⟩ := hu
        have hbi : b = PureElement.idem (C.left g.1) := by
          by_contra hne
          exact hb (Finsupp.single_eq_of_ne hne)
        refine ⟨z, List.mem_cons.2 (Or.inl (by rw [hbi, hgz])), fun hl => ?_⟩
        obtain rfl : r = [] := List.length_eq_zero_iff.1 (by simp at hl; simpa using hl)
        simp only [pathCoeff] at hr
        split_ifs at hr with e
        · exact ⟨hgz.trans (congrArg Prod.fst e), e⟩
        · exact absurd rfl hr
      · exact absurd rfl hb

end Copies

/-- The multiplicities between generators of one part of a bimodule are those of that part. -/
theorem multiplicity_part {Y Y' : DAOperations m₂ k₂ S₂ m₁ k₁ S₁} (ι : Y.Gen → Y'.Gen)
    (hι : Function.Injective ι) (hop : ∀ a as b, Y'.op (ι a) as (ι b) = Y.op a as b)
    (ρ : Y'.Gen → ℕ) (r : ℕ) (hmono : ∀ g as h, Y'.op g as h ≠ 0 → ρ g ≤ ρ h)
    (hfib : ∀ g, ρ g = r ↔ ∃ a, ι a = g) (a b : Y.Gen) (as : List (PureElement m₁ k₁ S₁))
    (bs : List (PureElement m₂ k₂ S₂)) :
    Y'.multiplicity (ι a) as bs (ι b) = Y.multiplicity a as bs b := by
  let e : List Y.Step → List Y'.Step := List.map fun s => (s.1, s.2.1, ι s.2.2)
  have he : Function.Injective e := List.map_injective_iff.2 fun s t hst => by
    simp only [Prod.mk.injEq] at hst
    exact Prod.ext hst.1 (Prod.ext hst.2.1 (hι hst.2.2))
  have hpath : ∀ (steps : List Y.Step) c d,
      Y'.pathCoeff (ι c) (e steps) (ι d) = Y.pathCoeff c steps d := by
    intro steps
    induction steps with
    | nil =>
      intro c d
      exact if_congr ⟨fun h => hι h, congrArg ι⟩ rfl rfl
    | cons s t ih =>
      obtain ⟨u, v, w⟩ := s
      intro c d
      show coeff (Y'.op (ι c) u (ι w)) v * Y'.pathCoeff (ι w) (e t) (ι d) = _
      rw [hop, ih]
      rfl
  have hrange : ∀ (steps : List Y'.Step) c d, Y'.pathCoeff (ι c) steps (ι d) ≠ 0 →
      steps ∈ Set.range e := by
    intro steps
    induction steps with
    | nil => exact fun _ _ _ => ⟨[], rfl⟩
    | cons s t ih =>
      obtain ⟨u, v, w⟩ := s
      intro c d hp
      simp only [pathCoeff] at hp
      obtain ⟨hb, ht⟩ := mul_ne_zero_iff.1 hp
      have h1 := hmono _ _ _ fun h0 => hb (show coeff (Y'.op (ι c) u w) v = 0 by rw [h0]; rfl)
      have h2 : ρ w ≤ ρ (ι d) := path_induction (fun g _ _ h => ρ g ≤ ρ h) (fun _ => le_rfl)
        (fun _ _ _ _ _ _ _ hb hle => (hmono _ _ _ fun h0 => hb (by rw [h0]; rfl)).trans hle)
        t w (ι d) ht
      rw [(hfib _).2 ⟨c, rfl⟩] at h1
      rw [(hfib _).2 ⟨d, rfl⟩] at h2
      obtain ⟨w', rfl⟩ := (hfib w).1 (le_antisymm h2 h1)
      obtain ⟨t', rfl⟩ := ih w' d ht
      exact ⟨(u, v, w') :: t', rfl⟩
  let F : List Y'.Step → ZMod 2 := fun steps =>
    if (steps.map fun s => s.1).flatten = as ∧ (steps.map fun s => s.2.1) = bs then
      Y'.pathCoeff (ι a) steps (ι b)
    else 0
  calc Y'.multiplicity (ι a) as bs (ι b) = ∑ᶠ steps ∈ Set.range e, F steps := by
        refine (finsum_mem_univ _).symm.trans ?_
        refine finsum_mem_inter_support_eq' _ _ _ fun steps hs => iff_of_true trivial ?_
        rw [Function.mem_support] at hs
        split_ifs at hs with hfl
        · exact hrange steps a b hs
        · exact absurd rfl hs
    _ = ∑ᶠ steps, F (e steps) := finsum_mem_range he
    _ = _ := finsum_congr fun steps => by
        have h1 : (e steps).map (fun s => s.1) = steps.map fun s => s.1 := by
          simp [e, List.map_map, Function.comp_def]
        have h2 : (e steps).map (fun s => s.2.1) = steps.map fun s => s.2.1 := by
          simp [e, List.map_map, Function.comp_def]
        simp only [F, h1, h2, hpath]

section Blocks

variable {P Q : DAOperations m₂ k₂ S₂ m₁ k₁ S₁}
  {F : P.Gen → List (PureElement m₁ k₁ S₁) → Q.Gen → SliceAlgebra m₂ k₂ S₂}
  {H : (coneOf P Q F).Gen → List (PureElement m₁ k₁ S₁) → (coneOf P Q F).Gen →
    SliceAlgebra m₂ k₂ S₂}

/-- The multiplicities within one copy are those of the cone. -/
theorem multiplicity_copy {C : DAOperations m₂ k₂ S₂ m₁ k₁ S₁}
    {H' : C.Gen → List (PureElement m₁ k₁ S₁) → C.Gen → SliceAlgebra m₂ k₂ S₂}
    (a b : C.Gen) (as : List (PureElement m₁ k₁ S₁)) (bs : List (PureElement m₂ k₂ S₂))
    (i : Fin 3) :
    (threeCopies C H').multiplicity (a, i) as bs (b, i) = C.multiplicity a as bs b :=
  multiplicity_part (Y := C) (Y' := threeCopies C H') (fun a => (a, i))
    (fun _ _ e => congrArg Prod.fst e) (fun a as b => threeCopies_op_self a b as i)
    (fun z => (z.2 : ℕ)) i (fun _ _ _ => threeCopies_copy_le)
    (fun z => ⟨fun h => ⟨z.1, Prod.ext rfl (Fin.ext h).symm⟩, by rintro ⟨c, rfl⟩; rfl⟩)
    a b as bs

/-- The side of a cone a generator lies on. -/
def coneSide {A B : Type} : A ⊕ B → ℕ :=
  Sum.elim (fun _ => 0) fun _ => 1

/-- Operations never lead back to the source of a cone. -/
theorem coneSide_le {g h : (coneOf P Q F).Gen} {as : List (PureElement m₁ k₁ S₁)}
    (hne : (coneOf P Q F).op g as h ≠ 0) : coneSide g ≤ coneSide h := by
  rcases g with x | x <;> rcases h with y | y <;>
    first
      | exact absurd rfl hne
      | simp [coneSide]

/-- The generators of a box product with three copies of a cone on the left. -/
def outerEquiv {T : Type} {A : DAOperations m₁ k₁ S₁ m₃ k₃ S₃}
    (P Q : DAOperations m₂ k₂ S₂ m₁ k₁ S₁) :
    {p : ((P.Gen ⊕ Q.Gen) × T) × A.Gen // Sum.elim P.right Q.right p.1.1 = A.left p.2} ≃
      ({p : P.Gen × A.Gen // P.right p.1 = A.left p.2} ⊕
        {p : Q.Gen × A.Gen // Q.right p.1 = A.left p.2}) × T where
  toFun p :=
    match p with
    | ⟨((.inl x, i), a), h⟩ => (.inl ⟨(x, a), h⟩, i)
    | ⟨((.inr x, i), a), h⟩ => (.inr ⟨(x, a), h⟩, i)
  invFun q :=
    match q with
    | (.inl ⟨(x, a), h⟩, i) => ⟨((.inl x, i), a), h⟩
    | (.inr ⟨(x, a), h⟩, i) => ⟨((.inr x, i), a), h⟩
  left_inv := by rintro ⟨⟨⟨x | x, i⟩, a⟩, h⟩ <;> rfl
  right_inv := by rintro ⟨⟨⟨x, a⟩, h⟩ | ⟨⟨x, a⟩, h⟩, i⟩ <;> rfl

/-- The generators of a box product with three copies of a cone on the right. -/
def innerEquiv {T : Type} {X : DAOperations m₃ k₃ S₃ m₂ k₂ S₂}
    (P Q : DAOperations m₂ k₂ S₂ m₁ k₁ S₁) :
    {p : X.Gen × ((P.Gen ⊕ Q.Gen) × T) // X.right p.1 = Sum.elim P.left Q.left p.2.1} ≃
      ({p : X.Gen × P.Gen // X.right p.1 = P.left p.2} ⊕
        {p : X.Gen × Q.Gen // X.right p.1 = Q.left p.2}) × T where
  toFun p :=
    match p with
    | ⟨(g, (.inl x, i)), h⟩ => (.inl ⟨(g, x), h⟩, i)
    | ⟨(g, (.inr x, i)), h⟩ => (.inr ⟨(g, x), h⟩, i)
  invFun q :=
    match q with
    | (.inl ⟨(g, x), h⟩, i) => ⟨(g, (.inl x, i)), h⟩
    | (.inr ⟨(g, x), h⟩, i) => ⟨(g, (.inr x, i)), h⟩
  left_inv := by rintro ⟨⟨g, x | x, i⟩, h⟩ <;> rfl
  right_inv := by rintro ⟨⟨⟨g, x⟩, h⟩ | ⟨⟨g, x⟩, h⟩, i⟩ <;> rfl

/-- Three copies of a cone with a bimodule inside, renamed. -/
theorem exists_relabelling_box_outer {m k : ℕ} {S : Finset ℕ}
    (A : DAOperations m₁ k₁ S₁ m k S) :
    ∃ F' H', IsRelabelling ((threeCopies (coneOf P Q F) H).box A)
      (threeCopies (coneOf (P.box A) (Q.box A) F') H') (outerEquiv P Q) := by
  let C := coneOf P Q F
  let T := threeCopies C H
  let F' : (P.box A).Gen → List (PureElement m k S) → (Q.box A).Gen → SliceAlgebra m₂ k₂ S₂ :=
    fun g as h => (C.box A).op ⟨(.inl g.1.1, g.1.2), g.2⟩ as ⟨(.inr h.1.1, h.1.2), h.2⟩
  let C' := coneOf (P.box A) (Q.box A) F'
  let toT : C'.Gen → Fin 3 → (T.box A).Gen := fun g i =>
    match g with
    | .inl ⟨(x, a), h⟩ => ⟨((.inl x, i), a), h⟩
    | .inr ⟨(x, a), h⟩ => ⟨((.inr x, i), a), h⟩
  let H' : C'.Gen → List (PureElement m k S) → C'.Gen → SliceAlgebra m₂ k₂ S₂ :=
    fun g as h => (T.box A).op (toT g 0) as (toT h 2)
  refine ⟨F', H', ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨⟨⟨x | x, i⟩, a⟩, h⟩ <;> rfl
  · rintro ⟨⟨⟨x | x, i⟩, a⟩, h⟩ <;> rfl
  · rintro ⟨⟨⟨x | x, i⟩, a⟩, h⟩
    · show P.maslov x + A.maslov a + 1 + (2 - ((i : ℕ) : ℤ)) =
        P.maslov x + 1 + (2 - ((i : ℕ) : ℤ)) + A.maslov a
      ring
    · show Q.maslov x + A.maslov a + (2 - ((i : ℕ) : ℤ)) =
        Q.maslov x + (2 - ((i : ℕ) : ℤ)) + A.maslov a
      ring
  · rintro ⟨⟨⟨x | x, i⟩, a⟩, h⟩ <;> rfl
  rintro ⟨⟨⟨x, i⟩, a⟩, hx⟩ as ⟨⟨⟨y, j⟩, b⟩, hy⟩
  show _ = (T.box A).op ⟨((x, i), a), hx⟩ as ⟨((y, j), b), hy⟩
  by_cases hij : i = j
  · subst hij
    rw [show (T.box A).op ⟨((x, i), a), hx⟩ as ⟨((y, i), b), hy⟩ =
        ∑ᶠ bs, A.multiplicity a as bs b • C.op x bs y from
      finsum_congr fun bs => congrArg _ (threeCopies_op_self (C := C) (H := H) x y bs i)]
    rcases x with x | x <;> rcases y with y | y <;>
      refine (threeCopies_op_self (C := C') (H := H') _ _ as i).trans ?_
    · rfl
    · rfl
    · exact (finsum_eq_zero_of_forall_eq_zero fun bs => by simp [C, coneOf]).symm
    · rfl
  by_cases hnext : (i : ℕ) + 1 = j
  · have hg : ((outerEquiv P Q ⟨((x, i), a), hx⟩).2 : ℕ) + 1 =
        (outerEquiv P Q ⟨((y, j), b), hy⟩).2 := by
      rcases x with x | x <;> rcases y with y | y <;> exact hnext
    refine (threeCopies_op_next (C := C') (H := H') hg as).trans ?_
    rw [box_op_eq_boxTerm T (p := ⟨((x, i), a), hx⟩) (q := ⟨((y, j), b), hy⟩) ([] : List A.Step)
      fun steps hne => ?_]
    · simp only [boxTerm, List.map_nil, List.flatten_nil, pathCoeff]
      rw [threeCopies_op_next (C := C) (H := H) (g := (x, i)) (h := (y, j)) hnext]
      have key : (outerEquiv P Q ⟨((x, i), a), hx⟩).1 = (outerEquiv P Q ⟨((y, j), b), hy⟩).1 ↔
          x = y ∧ a = b := by
        rcases x with x | x <;> rcases y with y | y <;> refine ⟨fun h => ?_, fun h => ?_⟩ <;>
          simp_all [outerEquiv, Subtype.ext_iff, Prod.ext_iff] <;> rfl
      have hl : C'.left (outerEquiv P Q ⟨((x, i), a), hx⟩).1 = C.left x := by
        rcases x with x | x <;> rfl
      by_cases hc : as = [] ∧ x = y ∧ a = b
      · obtain ⟨rfl, rfl, rfl⟩ := hc
        rw [if_pos ⟨rfl, key.2 ⟨rfl, rfl⟩⟩, hl, if_pos rfl, if_pos rfl, if_pos ⟨rfl, rfl⟩,
          one_smul]
      · rw [if_neg fun h => hc ⟨h.1, key.1 h.2⟩]
        by_cases has : as = []
        · by_cases hab : a = b
          · rw [if_neg (show ¬ ([] = [] ∧ x = y) from fun h => hc ⟨has, h.2, hab⟩), smul_zero,
              ite_self]
          · rw [if_neg hab, zero_smul, ite_self]
        · rw [if_neg (Ne.symm has)]
    · rw [boxTerm]
      split_ifs
      · rw [threeCopies_op_next (C := C) (H := H) (g := (x, i)) (h := (y, j)) hnext,
          if_neg fun hc => hne (List.map_eq_nil_iff.1 hc.1), smul_zero]
      · rfl
  by_cases hfar : i = 0 ∧ j = 2
  · obtain ⟨rfl, rfl⟩ := hfar
    rcases x with x | x <;> rcases y with y | y <;>
      exact threeCopies_op_far (C := C') (H := H') _ _ as
  · have hlt : (j : ℕ) < i := by
      have h1 : (i : ℕ) ≠ j := fun e => hij (Fin.ext e)
      have h2 : ¬ ((i : ℕ) = 0 ∧ (j : ℕ) = 2) := fun e => hfar ⟨Fin.ext e.1, Fin.ext e.2⟩
      have := i.2
      have := j.2
      omega
    have hback : ∀ steps, boxTerm T A ((x, i), a) as ((y, j), b) steps = 0 := fun steps => by
      rw [boxTerm, threeCopies_op_back (C := C) (H := H) (g := (x, i)) (h := (y, j)) hlt, smul_zero,
        ite_self]
    rw [box_op_eq_zero_of_forall T (p := ⟨((x, i), a), hx⟩) (q := ⟨((y, j), b), hy⟩) hback]
    refine threeCopies_op_back (C := C') (H := H') ?_ as
    rcases x with x | x <;> rcases y with y | y <;> exact hlt

/-- A bimodule with three copies of a cone inside, renamed. -/
theorem exists_relabelling_box_inner {X : DAOperations m₃ k₃ S₃ m₂ k₂ S₂}
    (hX : X.IsDABimodule) :
    ∃ F' H', IsRelabelling (X.box (threeCopies (coneOf P Q F) H))
      (threeCopies (coneOf (X.box P) (X.box Q) F') H') (innerEquiv P Q) := by
  let C := coneOf P Q F
  let T := threeCopies C H
  let F' : (X.box P).Gen → List (PureElement m₁ k₁ S₁) → (X.box Q).Gen →
      SliceAlgebra m₃ k₃ S₃ :=
    fun g as h => (X.box C).op ⟨(g.1.1, .inl g.1.2), g.2⟩ as ⟨(h.1.1, .inr h.1.2), h.2⟩
  let C' := coneOf (X.box P) (X.box Q) F'
  let toT : C'.Gen → Fin 3 → (X.box T).Gen := fun g i =>
    match g with
    | .inl ⟨(x, a), h⟩ => ⟨(x, (.inl a, i)), h⟩
    | .inr ⟨(x, a), h⟩ => ⟨(x, (.inr a, i)), h⟩
  let H' : C'.Gen → List (PureElement m₁ k₁ S₁) → C'.Gen → SliceAlgebra m₃ k₃ S₃ :=
    fun g as h => (X.box T).op (toT g 0) as (toT h 2)
  refine ⟨F', H', ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨⟨g, x | x, i⟩, h⟩ <;> rfl
  · rintro ⟨⟨g, x | x, i⟩, h⟩ <;> rfl
  · rintro ⟨⟨g, x | x, i⟩, h⟩
    · show X.maslov g + P.maslov x + 1 + (2 - ((i : ℕ) : ℤ)) =
        X.maslov g + (P.maslov x + 1 + (2 - ((i : ℕ) : ℤ)))
      ring
    · show X.maslov g + Q.maslov x + (2 - ((i : ℕ) : ℤ)) =
        X.maslov g + (Q.maslov x + (2 - ((i : ℕ) : ℤ)))
      ring
  · rintro ⟨⟨g, x | x, i⟩, h⟩ <;> rfl
  rintro ⟨⟨g, x, i⟩, hx⟩ as ⟨⟨g', y, j⟩, hy⟩
  show _ = (X.box T).op ⟨(g, (x, i)), hx⟩ as ⟨(g', (y, j)), hy⟩
  have hpath : ∀ steps, boxTerm X T (g, (x, i)) as (g', (y, j)) steps ≠ 0 →
      (steps.map fun s => s.1).flatten = as ∧ T.pathCoeff (x, i) steps (y, j) ≠ 0 :=
    fun steps hs => by
    rw [boxTerm] at hs
    split_ifs at hs with hfl
    · exact ⟨hfl, fun h0 => hs (by rw [h0, zero_smul])⟩
    · exact absurd rfl hs
  by_cases hij : i = j
  · subst hij
    rw [show (X.box T).op ⟨(g, (x, i)), hx⟩ as ⟨(g', (y, i)), hy⟩ =
        ∑ᶠ bs, C.multiplicity x as bs y • X.op g bs g' from
      finsum_congr fun bs => congrArg (· • _) (multiplicity_copy (C := C) (H' := H) x y as bs i)]
    rcases x with x | x <;> rcases y with y | y <;>
      refine (threeCopies_op_self (C := C') (H := H') _ _ as i).trans ?_
    · exact (finsum_congr fun bs => congrArg (· • _) (multiplicity_part (Y := P) (Y' := C)
        Sum.inl Sum.inl_injective (fun _ _ _ => rfl) coneSide 0 (fun _ _ _ => coneSide_le)
        (fun z => by
          rcases z with z | z <;> simp [coneSide]
          exact ⟨z, rfl⟩) x y as bs)).symm
    · rfl
    · refine (finsum_eq_zero_of_forall_eq_zero fun bs => ?_).symm
      by_cases h0 : C.multiplicity (.inr x) as bs (.inl y) = 0
      · rw [h0, zero_smul]
      · obtain ⟨steps, -, -, hc⟩ := exists_steps_of_multiplicity_ne_zero h0
        have := path_induction (Y := C) (fun g _ _ h => coneSide g ≤ coneSide h) (fun _ => le_rfl)
          (fun _ _ _ _ _ _ _ hb hle => (coneSide_le fun h0 => hb (by rw [h0]; rfl)).trans hle)
          steps _ _ hc
        simp [coneSide] at this
    · exact (finsum_congr fun bs => congrArg (· • _) (multiplicity_part (Y := Q) (Y' := C)
        Sum.inr Sum.inr_injective (fun _ _ _ => rfl) coneSide 1 (fun _ _ _ => coneSide_le)
        (fun z => by
          rcases z with z | z <;> simp [coneSide]
          exact ⟨z, rfl⟩) x y as bs)).symm
  by_cases hnext : (i : ℕ) + 1 = j
  · have hg : ((innerEquiv P Q ⟨(g, (x, i)), hx⟩).2 : ℕ) + 1 =
        (innerEquiv P Q ⟨(g', (y, j)), hy⟩).2 := by
      rcases x with x | x <;> rcases y with y | y <;> exact hnext
    refine (threeCopies_op_next (C := C') (H := H') hg as).trans ?_
    let one : T.Step := ([], PureElement.idem (C.left y), (y, j))
    have hterm : ∀ steps, steps ≠ [one] → boxTerm X T (g, (x, i)) as (g', (y, j)) steps = 0 :=
      fun steps hne => by
        by_contra hs
        obtain ⟨hfl, hp⟩ := hpath steps hs
        obtain ⟨z, hz, hone⟩ := threeCopies_exists_idem_step steps _ _ hp hnext
        rw [boxTerm, if_pos hfl] at hs
        by_cases hl : steps.length = 1
        · obtain ⟨-, rfl⟩ := hone hl
          obtain ⟨s, rfl⟩ := List.length_eq_one_iff.1 hl
          exact hne (by rw [← List.mem_singleton.1 hz])
        · refine hs (smul_eq_zero_of_right _ (hX.unit_among _ _ _ ?_
            ⟨C.left z.1, List.mem_map.2 ⟨_, hz, rfl⟩⟩))
          rw [List.length_map]
          have := List.length_pos_of_mem hz
          omega
    rw [box_op_eq_boxTerm X (p := ⟨(g, (x, i)), hx⟩) (q := ⟨(g', (y, j)), hy⟩) [one] hterm]
    have hp : T.pathCoeff (x, i) [one] (y, j) = if x = y then 1 else 0 := by
      show coeff (T.op (x, i) [] (y, j)) (PureElement.idem (C.left y)) *
        T.pathCoeff (y, j) [] (y, j) = _
      rw [threeCopies_op_next (C := C) (H := H) (g := (x, i)) (h := (y, j)) hnext,
        show T.pathCoeff (y, j) [] (y, j) = 1 from if_pos rfl, mul_one]
      by_cases hxy : x = y
      · subst hxy
        rw [if_pos rfl, if_pos ⟨rfl, rfl⟩]
        exact Finsupp.single_eq_same
      · rw [if_neg hxy, if_neg fun h => hxy h.2]
        rfl
    have key : (innerEquiv P Q ⟨(g, (x, i)), hx⟩).1 = (innerEquiv P Q ⟨(g', (y, j)), hy⟩).1 ↔
        g = g' ∧ x = y := by
      rcases x with x | x <;> rcases y with y | y <;> refine ⟨fun h => ?_, fun h => ?_⟩ <;>
        simp_all [innerEquiv, Subtype.ext_iff, Prod.ext_iff] <;> rfl
    have hl : C'.left (innerEquiv P Q ⟨(g, (x, i)), hx⟩).1 = X.left g := by
      rcases x with x | x <;> rfl
    rw [boxTerm, hp]
    show _ = if ([] : List (PureElement m₁ k₁ S₁)) = as then
      (if x = y then (1 : ZMod 2) else 0) • X.op g [PureElement.idem (C.left y)] g' else 0
    by_cases hc : as = [] ∧ x = y
    · obtain ⟨rfl, rfl⟩ := hc
      rw [if_pos (rfl : ([] : List (PureElement m₁ k₁ S₁)) = []), if_pos (rfl : x = x), one_smul,
        show C.left x = X.right g from hx.symm]
      by_cases hgg : g = g'
      · subst hgg
        rw [hX.unit_self, if_pos ⟨rfl, key.2 ⟨rfl, rfl⟩⟩, hl]
      · rw [hX.unit_other g g' hgg, if_neg fun h => hgg (key.1 h.2).1]
    · rw [if_neg fun h => hc ⟨h.1, (key.1 h.2).2⟩]
      by_cases has : as = []
      · rw [if_neg (show ¬ x = y from fun h => hc ⟨has, h⟩), zero_smul, ite_self]
      · rw [if_neg (Ne.symm has)]
  by_cases hfar : i = 0 ∧ j = 2
  · obtain ⟨rfl, rfl⟩ := hfar
    rcases x with x | x <;> rcases y with y | y <;>
      exact threeCopies_op_far (C := C') (H := H') _ _ as
  · have hlt : (j : ℕ) < i := by
      have h1 : (i : ℕ) ≠ j := fun e => hij (Fin.ext e)
      have h2 : ¬ ((i : ℕ) = 0 ∧ (j : ℕ) = 2) := fun e => hfar ⟨Fin.ext e.1, Fin.ext e.2⟩
      have := i.2
      have := j.2
      omega
    rw [show (X.box T).op ⟨(g, (x, i)), hx⟩ as ⟨(g', (y, j)), hy⟩ = 0 from
      finsum_eq_zero_of_forall_eq_zero fun bs => smul_eq_zero_of_left (by_contra fun h0 => by
        obtain ⟨steps, -, -, hc⟩ := exists_steps_of_multiplicity_ne_zero h0
        exact absurd (threeCopies_path_copy_le hc) (not_le.2 hlt)) _]
    refine threeCopies_op_back (C := C') (H := H') ?_ as
    rcases x with x | x <;> rcases y with y | y <;> exact hlt

end Blocks

/-- An equivalence passes to box products with a fixed inner bimodule. -/
theorem IsEquivalentAlong.box_outer {m k : ℕ} {S : Finset ℕ}
    {P Q : DAOperations m₂ k₂ S₂ m₁ k₁ S₁} {W W' : ℕ ⊕ ℕ → ℕ ⊕ ℕ}
    (h : P.IsEquivalentAlong W Q) (A : DAOperations m₁ k₁ S₁ m k S)
    (hA : ∀ T : DAOperations m₂ k₂ S₂ m₁ k₁ S₁, T.IsDABimodule → T.IsGradedBy W →
      (T.box A).IsDABimodule ∧ (T.box A).IsGradedBy W') :
    (P.box A).IsEquivalentAlong W' (Q.box A) := by
  obtain ⟨F, H, hD, hW⟩ := h
  obtain ⟨F', H', he⟩ := exists_relabelling_box_outer (P := P) (Q := Q) (F := F) (H := H) A
  exact ⟨F', H', he.isDABimodule (hA _ hD hW).1, he.isGradedBy (hA _ hD hW).2⟩

/-- An equivalence passes to box products with a fixed outer bimodule. -/
theorem IsEquivalentAlong.box_inner {P Q : DAOperations m₂ k₂ S₂ m₁ k₁ S₁}
    {W W' : ℕ ⊕ ℕ → ℕ ⊕ ℕ} (h : P.IsEquivalentAlong W Q)
    {X : DAOperations m₃ k₃ S₃ m₂ k₂ S₂} (hX : X.IsDABimodule)
    (hXT : ∀ T : DAOperations m₂ k₂ S₂ m₁ k₁ S₁, T.IsDABimodule → T.IsGradedBy W →
      (X.box T).IsDABimodule ∧ (X.box T).IsGradedBy W') :
    (X.box P).IsEquivalentAlong W' (X.box Q) := by
  obtain ⟨F, H, hD, hW⟩ := h
  obtain ⟨F', H', he⟩ :=
    exists_relabelling_box_inner (P := P) (Q := Q) (F := F) (H := H) hX
  exact ⟨F', H', he.isDABimodule (hXT _ hD hW).1, he.isGradedBy (hXT _ hD hW).2⟩

/-- A renaming of the inner bimodule renames the box product. -/
theorem IsRelabelling.box_inner {P Q : DAOperations m₂ k₂ S₂ m₁ k₁ S₁} {e : P.Gen ≃ Q.Gen}
    (he : IsRelabelling P Q e) (X : DAOperations m₃ k₃ S₃ m₂ k₂ S₂) :
    ∃ e' : (X.box P).Gen ≃ (X.box Q).Gen, IsRelabelling (X.box P) (X.box Q) e' ∧
      ∀ p, (e' p).1 = (p.1.1, e p.1.2) := by
  refine ⟨{
    toFun := fun p => ⟨(p.1.1, e p.1.2), p.2.trans (he.left _).symm⟩
    invFun := fun p => ⟨(p.1.1, e.symm p.1.2), by
      have := he.left (e.symm p.1.2)
      rw [e.apply_symm_apply] at this
      exact p.2.trans this⟩
    left_inv := fun p => Subtype.ext (Prod.ext rfl (e.symm_apply_apply _))
    right_inv := fun p => Subtype.ext (Prod.ext rfl (e.apply_symm_apply _)) },
    ⟨fun _ => rfl, fun p => he.right _, fun p => congrArg (X.maslov p.1.1 + ·) (he.maslov _),
      fun p => congrArg (X.alexander p.1.1 + ·) (he.alexander _), fun p as q => ?_⟩, fun _ => rfl⟩
  exact finsum_congr fun bs => congrArg (· • _) (multiplicity_part (Y := P) (Y' := Q) e e.injective
    (fun a as b => he.op a as b) (fun _ => 0) 0 (fun _ _ _ _ => le_rfl)
    (fun z => iff_of_true rfl ⟨e.symm z, e.apply_symm_apply z⟩) p.1.2 q.1.2 as bs)

/-- Renamed inner bimodules give renamed box products. -/
theorem IsRelabelledTo.box_inner {P Q : DAOperations m₂ k₂ S₂ m₁ k₁ S₁}
    (h : P.IsRelabelledTo Q) (X : DAOperations m₃ k₃ S₃ m₂ k₂ S₂) :
    (X.box P).IsRelabelledTo (X.box Q) :=
  let ⟨_, he⟩ := h
  let ⟨e, he, _⟩ := he.box_inner X
  ⟨e, he⟩

/-- A bimodule below equivalent type D structures gives equivalent ones. -/
theorem IsEquivalentD.box_inner {m k : ℕ} {S : Finset ℕ} {f f' : ℕ → ℕ}
    {P Q : DAOperations m k S 0 0 ∅} (h : IsEquivalentD f P Q)
    {X : DAOperations m₂ k₂ S₂ m k S} (hX : X.IsDABimodule)
    (hXT : ∀ T : DAOperations m k S 0 0 ∅, T.IsDABimodule → T.IsGradedBy (Sum.map f id) →
      (X.box T).IsDABimodule ∧ (X.box T).IsGradedBy (Sum.map f' id)) :
    IsEquivalentD f' (X.box P) (X.box Q) := by
  induction h with
  | rel P Q h =>
    exact Relation.EqvGen.rel _ _
      (h.imp (fun h => h.box_inner hX hXT) fun h => h.box_inner X)
  | refl P => exact Relation.EqvGen.refl _
  | symm P Q _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans P Q R _ _ ih ih' => exact Relation.EqvGen.trans _ _ _ ih ih'

end BorderedKnot.DAOperations
