/-
The matrix entries of Khovanov's topological field theory on dotted cobordisms.
-/
import Canon.Lemmas.BarNatan.Degree
import Canon.Lemmas.BarNatan.DottedComp
import Canon.Lemmas.BarNatan.KhovanovMatrix

/-!
# The matrices of Khovanov's topological field theory on dotted cobordisms

Khovanov's topological field theory extends to dotted cobordisms: a dot acts on its component as
multiplication by the vector `v₋`, which is half of what a handle does.  In the basis of the
states, the matrix of a dotted cobordism is a product over its components: a component of genus
`g` with `d` dots and `m` marked boundary loops contributes `2 ^ g` if `g + d + m = 1` and `0`
otherwise.

The gluing law is deduced from the gluing law for cobordisms: replacing every dot by a handle
multiplies every matrix entry by `2` to the number of dots, and the number of dots is additive
under composition, because the degree is.  The number of dots is written out here, as the sum
of the dots of the components with boundary, each component counted once, and of the dots of
the components without boundary: this file lies below the one that names it.

## Main definitions and results

* `BarNatan.DottedCobordism.dottedEntry`: the matrix entry of a dotted cobordism between two
  states.
* `BarNatan.DottedCobordism.sum_dots_comp`: the number of dots of a dotted cobordism is
  additive under composition.
* `BarNatan.DottedCobordism.dottedEntry_comp`, `BarNatan.DottedCobordism.dottedEntry_id`: the
  matrices are functorial.
* `BarNatan.DottedCobordism.dottedEntry_ofCobordism`: on a cobordism without dots these are the
  matrices of `BarNatan.Cobordism.khovanovEntry`.
-/

namespace BarNatan

namespace DottedCobordism

open Finset

section Dots

variable {k : ℕ} {O O' O'' : Smoothing k}

/-- The degree of the cobordism obtained by replacing every dot by `N` handles: each dot lowers
the degree by `2 * N`.  The dots are those of the components with boundary, each component
counted once, and those of the components without boundary. -/
theorem degree_weigh (N : ℕ) (C : DottedCobordism O O') :
    (C.weigh N).degree = C.toCobordism.degree -
      2 * N * ((∑ r ∈ univ.image C.toCobordism.cls, r.sup C.dots +
        (C.closed.map Prod.snd).sum : ℕ) : ℤ) := by
  have h1 : ∀ r ∈ univ.image C.toCobordism.cls,
      partWeight O O' (r.sup (C.weigh N).genus) r =
        partWeight O O' (r.sup C.toCobordism.genus) r - 2 * N * (r.sup C.dots : ℕ) := by
    intro r hr
    obtain ⟨p, -, rfl⟩ := mem_image.1 hr
    exact partWeight_weigh N C p
  have h2 : ∀ s : Multiset (ℕ × ℕ),
      ((s.map fun c => c.1 + N * c.2).map fun g : ℕ => 2 - 2 * (g : ℤ)).sum =
        ((s.map Prod.fst).map fun g : ℕ => 2 - 2 * (g : ℤ)).sum -
          2 * N * ((s.map Prod.snd).sum : ℕ) := by
    intro s
    induction s using Multiset.induction with
    | empty => simp
    | cons c s ih =>
      simp only [Multiset.map_cons, Multiset.sum_cons, ih]
      push_cast
      ring
  change ∑ r ∈ univ.image C.toCobordism.cls, partWeight O O' (r.sup (C.weigh N).genus) r +
    ((C.closed.map fun c => c.1 + N * c.2).map fun g : ℕ => 2 - 2 * (g : ℤ)).sum =
    ∑ r ∈ univ.image C.toCobordism.cls, partWeight O O' (r.sup C.toCobordism.genus) r +
      ((C.closed.map Prod.fst).map fun g : ℕ => 2 - 2 * (g : ℤ)).sum - _
  rw [sum_congr rfl h1, sum_sub_distrib, ← mul_sum, h2]
  push_cast
  ring

/-- **The number of dots is additive under composition.** -/
theorem sum_dots_comp (C : DottedCobordism O O') (C' : DottedCobordism O' O'') :
    ∑ r ∈ univ.image (C.comp C').toCobordism.cls, r.sup (C.comp C').dots +
        ((C.comp C').closed.map Prod.snd).sum =
      ∑ r ∈ univ.image C.toCobordism.cls, r.sup C.dots + (C.closed.map Prod.snd).sum +
        (∑ r ∈ univ.image C'.toCobordism.cls, r.sup C'.dots + (C'.closed.map Prod.snd).sum) := by
  have h1 := degree_weigh 1 (C.comp C')
  have h2 : (C.comp C').toCobordism.degree = C.toCobordism.degree + C'.toCobordism.degree := by
    rw [toCobordism_comp, Cobordism.degree_comp]
  rw [weigh_comp, Cobordism.degree_comp, degree_weigh, degree_weigh, h2] at h1
  omega

/-- A cobordism without dots has no dots. -/
theorem sum_dots_ofCobordism (C : Cobordism O O') :
    ∑ r ∈ univ.image (ofCobordism C).toCobordism.cls, r.sup (ofCobordism C).dots +
      ((ofCobordism C).closed.map Prod.snd).sum = 0 := by
  have h1 := degree_weigh 1 (ofCobordism C)
  have h2 : (ofCobordism C).toCobordism.degree = C.degree := by
    rw [← weigh_zero, weigh_ofCobordism]
  rw [weigh_ofCobordism, h2] at h1
  omega

end Dots

variable {O O' O'' : Smoothing 0}

/-- The factor that a component of genus `g` with `d` dots and `m` marks contributes to a matrix
entry of Khovanov's topological field theory: `2 ^ g` if `g + d + m = 1`, and `0` otherwise. -/
def dotFactor (g d m : ℕ) : ℤ := if g + d + m = 1 then 2 ^ g else 0

/-- The matrix entry of Khovanov's topological field theory on the dotted cobordism `C` between
two smoothings without boundary points.  A state of a smoothing is the set of its loops that
carry the basis vector `v₋`, the other loops carrying `v₊`; the entry from the state `S` of the
bottom to the state `S'` of the top is the product of the factors of the components of `C`. -/
def dottedEntry (C : DottedCobordism O O') (S : Finset O.Loop) (S' : Finset O'.Loop) : ℤ :=
  (∏ r ∈ univ.image C.toCobordism.cls,
      dotFactor (r.sup C.genus) (r.sup C.dots) (Cobordism.markCount S S' r)) *
    (C.closed.map fun c => dotFactor c.1 c.2 0).prod

/-- A component with `d` dots replaced by handles contributes `2 ^ d` times what the dotted
component contributes: a dot is half a handle. -/
theorem markFactor_add (g d m : ℕ) :
    Cobordism.markFactor (g + d) m = 2 ^ d * dotFactor g d m := by
  unfold Cobordism.markFactor dotFactor
  by_cases h : g + d + m = 1
  · rw [if_pos h, if_pos h, pow_add, mul_comm]
  · rw [if_neg h, if_neg h, mul_zero]

/-- **A dot is half a handle**: replacing every dot of a dotted cobordism by a handle multiplies
its matrix entries by `2` to the number of dots. -/
theorem khovanovEntry_weigh_one (C : DottedCobordism O O') (S : Finset O.Loop)
    (S' : Finset O'.Loop) :
    Cobordism.khovanovEntry (C.weigh 1) S S' =
      2 ^ (∑ r ∈ univ.image C.toCobordism.cls, r.sup C.dots + (C.closed.map Prod.snd).sum) *
        C.dottedEntry S S' := by
  have h1 : ∀ r ∈ univ.image C.toCobordism.cls,
      Cobordism.markFactor (r.sup (C.weigh 1).genus) (Cobordism.markCount S S' r) =
        2 ^ r.sup C.dots *
          dotFactor (r.sup C.genus) (r.sup C.dots) (Cobordism.markCount S S' r) := by
    intro r hr
    obtain ⟨p, -, rfl⟩ := mem_image.1 hr
    have hg : (C.toCobordism.cls p).sup (C.weigh 1).genus =
        (C.toCobordism.cls p).sup C.genus + (C.toCobordism.cls p).sup C.dots := by
      rw [sup_dots_cls]
      exact ((C.weigh 1).sup_genus_cls p).trans
        ((congrArg (C.genus p + ·) (one_mul (C.dots p))).trans
          (congrArg (· + C.dots p) (C.toCobordism.sup_genus_cls p).symm))
    rw [hg, markFactor_add]
  have h2 : ∀ s : Multiset (ℕ × ℕ),
      ((s.map fun c => c.1 + 1 * c.2).map fun g => Cobordism.markFactor g 0).prod =
        2 ^ (s.map Prod.snd).sum * (s.map fun c => dotFactor c.1 c.2 0).prod := by
    intro s
    induction s using Multiset.induction with
    | empty => simp
    | cons c s ih =>
      rw [Multiset.map_cons, Multiset.map_cons, Multiset.prod_cons, Multiset.map_cons,
        Multiset.sum_cons, Multiset.map_cons, Multiset.prod_cons, ih, one_mul, markFactor_add,
        pow_add]
      ring
  unfold dottedEntry
  change (∏ r ∈ univ.image C.toCobordism.cls,
      Cobordism.markFactor (r.sup (C.weigh 1).genus) (Cobordism.markCount S S' r)) *
    ((C.closed.map fun c => c.1 + 1 * c.2).map fun g => Cobordism.markFactor g 0).prod = _
  rw [prod_congr rfl h1, prod_mul_distrib, prod_pow_eq_pow_sum, h2, pow_add]
  ring

/-- **The gluing law of Khovanov's topological field theory on dotted cobordisms**: the matrix
of a composite of two dotted cobordisms is the product of their matrices. -/
theorem dottedEntry_comp (C : DottedCobordism O O') (C' : DottedCobordism O' O'')
    (S : Finset O.Loop) (S'' : Finset O''.Loop) :
    (C.comp C').dottedEntry S S'' =
      ∑ S' : Finset O'.Loop, C.dottedEntry S S' * C'.dottedEntry S' S'' := by
  have key : ∀ (x y e : ℤ) (f g : Finset O'.Loop → ℤ), x ≠ 0 → y ≠ 0 →
      ∑ S', x * f S' * (y * g S') = x * y * e → e = ∑ S', f S' * g S' := by
    intro x y e f g hx hy he
    refine mul_left_cancel₀ (mul_ne_zero hx hy) ?_
    rw [← he, mul_sum]
    exact sum_congr rfl fun S' _ => by ring
  have h := khovanovEntry_weigh_one (C.comp C') S S''
  rw [weigh_comp, Cobordism.khovanovEntry_comp, sum_dots_comp, pow_add,
    sum_congr rfl fun S' _ => congrArg₂ (· * ·) (khovanovEntry_weigh_one C S S')
      (khovanovEntry_weigh_one C' S' S'')] at h
  exact key _ _ _ _ _ (pow_ne_zero _ two_ne_zero) (pow_ne_zero _ two_ne_zero) h

/-- On a cobordism without dots the matrix entries are those of Khovanov's topological field
theory on cobordisms. -/
theorem dottedEntry_ofCobordism (C : Cobordism O O') (S : Finset O.Loop) (S' : Finset O'.Loop) :
    (ofCobordism C).dottedEntry S S' = C.khovanovEntry S S' := by
  have h := khovanovEntry_weigh_one (ofCobordism C) S S'
  rw [weigh_ofCobordism, sum_dots_ofCobordism, pow_zero, one_mul] at h
  exact h.symm

/-- The matrix of the product cobordism is the identity matrix. -/
theorem dottedEntry_id (O : Smoothing 0) (S S' : Finset O.Loop) :
    (DottedCobordism.id O).dottedEntry S S' = if S = S' then 1 else 0 :=
  (dottedEntry_ofCobordism (Cobordism.id O) S S').trans (Cobordism.khovanovEntry_id O S S')

/-! ### The local relations -/

/-- Relation (a) for the matrices: the matrix of a dotted cobordism with a closed sphere
without dots is zero. -/
theorem dottedEntry_eq_zero_of_mem_closed (C : DottedCobordism O O') (h : (0, 0) ∈ C.closed)
    (S : Finset O.Loop) (S' : Finset O'.Loop) : C.dottedEntry S S' = 0 :=
  mul_eq_zero_of_right _ (Multiset.prod_eq_zero (Multiset.mem_map.2 ⟨(0, 0), h, rfl⟩))

/-- One more closed component of genus `g` with `d` dots multiplies the matrix of a dotted
cobordism by the value of that closed surface: by `1` for a sphere with one dot, by `2` for a
torus without dots, and by `0` otherwise. -/
theorem dottedEntry_addClosed (C : DottedCobordism O O') (g d : ℕ) (S : Finset O.Loop)
    (S' : Finset O'.Loop) :
    (C.addClosed g d).dottedEntry S S' = dotFactor g d 0 * C.dottedEntry S S' := by
  change (∏ r ∈ univ.image C.toCobordism.cls,
      dotFactor (r.sup C.genus) (r.sup C.dots) (Cobordism.markCount S S' r)) *
    (((g, d) ::ₘ C.closed).map fun c => dotFactor c.1 c.2 0).prod = _
  rw [Multiset.map_cons, Multiset.prod_cons, dottedEntry]
  ring

/-- Relation (b) for the matrices: a closed sphere with one dot may be deleted. -/
theorem dottedEntry_addClosed_zero_one (C : DottedCobordism O O') (S : Finset O.Loop)
    (S' : Finset O'.Loop) : (C.addClosed 0 1).dottedEntry S S' = C.dottedEntry S S' := by
  rw [dottedEntry_addClosed]
  exact one_mul _

/-- Relation (c) for the matrices, for a component with boundary: the matrix of a dotted
cobordism with two dots on one component is zero. -/
theorem dottedEntry_eq_zero_of_two_le_dots (C : DottedCobordism O O') (x : Port O O')
    (h : 2 ≤ C.dots x) (S : Finset O.Loop) (S' : Finset O'.Loop) : C.dottedEntry S S' = 0 := by
  refine mul_eq_zero_of_left (prod_eq_zero (mem_image_of_mem _ (mem_univ x)) ?_) _
  rw [sup_dots_cls]
  exact if_neg (by omega)

/-- Relation (c) for the matrices, for a closed component: the matrix of a dotted cobordism
with two dots on one closed component is zero. -/
theorem dottedEntry_eq_zero_of_two_le_closed (C : DottedCobordism O O') (c : ℕ × ℕ)
    (hc : c ∈ C.closed) (h : 2 ≤ c.2) (S : Finset O.Loop) (S' : Finset O'.Loop) :
    C.dottedEntry S S' = 0 :=
  mul_eq_zero_of_right _ (Multiset.prod_eq_zero
    (Multiset.mem_map.2 ⟨c, hc, if_neg (by omega)⟩))

/-! ### Cobordisms given by a labelling of their ports -/

/-- The matrix entries of a dotted cobordism whose components are the fibres of a labelling `f`
of its ports, the component with label `c` having genus `g c` and `d c` dots. -/
theorem dottedEntry_eq_prod_label {L : Type*} [DecidableEq L] (C : DottedCobordism O O')
    (f : Port O O' → L) (g d : L → ℕ) (hf : ∀ x y, C.rel.r x y ↔ f x = f y)
    (hg : ∀ x, C.genus x = g (f x)) (hd : ∀ x, C.dots x = d (f x)) (S : Finset O.Loop)
    (S' : Finset O'.Loop) :
    C.dottedEntry S S' =
      (∏ c ∈ univ.image f, dotFactor (g c) (d c)
        (#{l ∈ S | f (Sum.inr (Sum.inl l)) = c} + #{l ∈ S'ᶜ | f (Sum.inr (Sum.inr l)) = c})) *
        (C.closed.map fun c => dotFactor c.1 c.2 0).prod := by
  have hcls : ∀ x, C.toCobordism.cls x = univ.filter fun y => f y = f x :=
    Cobordism.cls_eq_filter_of_label C.toCobordism f hf
  have himg : univ.image C.toCobordism.cls =
      (univ.image f).image fun c => univ.filter fun y => f y = c := by
    rw [image_image]
    exact image_congr fun x _ => hcls x
  have hinj : Set.InjOn (fun c => univ.filter fun y => f y = c) (univ.image f : Finset L) := by
    intro c hc c' _ h
    obtain ⟨x, -, rfl⟩ := mem_image.1 hc
    have hx : x ∈ univ.filter fun y => f y = c' := by
      rw [← show (univ.filter fun y => f y = f x) = univ.filter fun y => f y = c' from h]
      exact mem_filter.2 ⟨mem_univ _, rfl⟩
    exact (mem_filter.1 hx).2
  rw [dottedEntry, himg, prod_image hinj]
  congr 1
  refine prod_congr rfl fun c hc => ?_
  obtain ⟨x, -, rfl⟩ := mem_image.1 hc
  rw [← hcls x, sup_dots_cls, hd, Cobordism.markCount]
  have hsup : (C.toCobordism.cls x).sup C.genus = g (f x) :=
    (C.toCobordism.sup_genus_cls x).trans (hg x)
  rw [hsup]
  congr 2
  · refine congrArg card (filter_congr fun l _ => ?_)
    rw [hcls, mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨mem_univ _, h⟩⟩
  · refine congrArg card (filter_congr fun l _ => ?_)
    rw [hcls, mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨mem_univ _, h⟩⟩

/-! ### Formal combinations of dotted cobordisms -/

section Matrix

variable (R : Type*) [CommRing R]

/-- The matrix, over a commutative ring `R`, of Khovanov's topological field theory on a formal
`R`-linear combination of dotted cobordisms between two smoothings without boundary points. -/
noncomputable def dottedMatrix (O O' : Smoothing 0) :
    (DottedCobordism O O' →₀ R) →ₗ[R] Matrix (Finset O.Loop) (Finset O'.Loop) R :=
  Finsupp.linearCombination R fun C : DottedCobordism O O' =>
    Matrix.of fun S S' => ((C.dottedEntry S S' : ℤ) : R)

/-- The matrix of a multiple of a dotted cobordism. -/
theorem dottedMatrix_single (C : DottedCobordism O O') (r : R) :
    dottedMatrix R O O' (Finsupp.single C r) =
      r • Matrix.of fun S S' => ((C.dottedEntry S S' : ℤ) : R) :=
  Finsupp.linearCombination_single R r C

/-- The entries of the matrix of a multiple of a dotted cobordism. -/
theorem dottedMatrix_single_apply (C : DottedCobordism O O') (r : R) (S : Finset O.Loop)
    (S' : Finset O'.Loop) :
    dottedMatrix R O O' (Finsupp.single C r) S S' = r * ((C.dottedEntry S S' : ℤ) : R) := by
  rw [dottedMatrix_single]
  rfl

/-- The matrix of a composite of formal combinations of dotted cobordisms is the product of
their matrices. -/
theorem dottedMatrix_comp (f : DottedCobordism O O' →₀ R) (g : DottedCobordism O' O'' →₀ R) :
    dottedMatrix R O O''
        (f.sum fun C r => g.sum fun C' s => Finsupp.single (C.comp C') (r * s)) =
      dottedMatrix R O O' f * dottedMatrix R O' O'' g := by
  induction f using Finsupp.induction_linear with
  | zero => rw [Finsupp.sum_zero_index, map_zero, map_zero, Matrix.zero_mul]
  | add f₁ f₂ h₁ h₂ =>
    rw [Finsupp.sum_add_index' (fun C => by simp) (fun C r₁ r₂ => by
      simp only [add_mul, Finsupp.single_add]
      exact Finsupp.sum_add), map_add, map_add, Matrix.add_mul, h₁, h₂]
  | single C r =>
    rw [Finsupp.sum_single_index (by simp)]
    induction g using Finsupp.induction_linear with
    | zero => rw [Finsupp.sum_zero_index, map_zero, map_zero, Matrix.mul_zero]
    | add g₁ g₂ h₁ h₂ =>
      rw [Finsupp.sum_add_index' (fun C' => by simp) (fun C' s₁ s₂ => by
        rw [mul_add, Finsupp.single_add]), map_add, map_add, Matrix.mul_add, h₁, h₂]
    | single C' s =>
      rw [Finsupp.sum_single_index (by simp), dottedMatrix_single, dottedMatrix_single,
        dottedMatrix_single, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      congr 1
      ext S S''
      rw [Matrix.mul_apply]
      change ((((C.comp C').dottedEntry S S'' : ℤ)) : R) =
        ∑ S' : Finset O'.Loop, ((C.dottedEntry S S' : ℤ) : R) * ((C'.dottedEntry S' S'' : ℤ) : R)
      rw [dottedEntry_comp, Int.cast_sum]
      exact sum_congr rfl fun S' _ => Int.cast_mul _ _

/-- The matrix of a product cobordism is the identity matrix. -/
theorem dottedMatrix_single_id (O : Smoothing 0) :
    dottedMatrix R O O (Finsupp.single (DottedCobordism.id O) 1) = 1 := by
  rw [dottedMatrix_single, one_smul]
  ext S S'
  rw [Matrix.one_apply]
  change (((DottedCobordism.id O).dottedEntry S S' : ℤ) : R) = _
  rw [dottedEntry_id]
  split_ifs <;> simp

end Matrix

end DottedCobordism

end BarNatan
