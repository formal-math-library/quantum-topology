import Canon.ChainFactorization.CalabiYau.AssociatedCategory
import Canon.ChainFactorization.CalabiYau.Extended.Sanity
import Canon.ChainFactorization.CalabiYau.Hochschild.Sanity
import Canon.Lemmas.FurtherTheory.Costello.NormalisedHochschild

/-!
# The A∞ category of an extended Calabi–Yau category: tests and examples

In low length the operations are the differential and the product of the extended category; for
the category with all morphism modules the ground ring they are the multiplication of the ring.
Thus the Hochschild complex of an extended category starts with the differential of the category
and the two cyclic products.  It is quasi-isomorphic to its normalised quotient, and for the ground
field its homology is the field in degree zero.
-/

namespace ChainFactorization.AssociatedCategorySanity

universe w u

open CategoryTheory GradedLinearQuiver Quiver UnitalExtendedCalabiYau
open scoped TensorProduct

noncomputable section

variable {K : Type w} [CommRing K] {Λ : Type u} {dim : ℤ}
  {Φ : UnitalExtendedCalabiYau.{w, u, u} K Λ dim}

/-- Cohomological degree `n` is homological degree `-n` at one interval. -/
theorem mem_homDeg_iff (a b : Φ.intervalQuiver.Obj) (n : ℤ) (x : Φ.intervalQuiver.Hom a b) :
    x ∈ Φ.intervalQuiver.homDeg a b n ↔
      (x : Φ.obj ([(a, b)] : List (Λ × Λ))) ∈ Φ.deg ([(a, b)] : List (Λ × Λ)) (-n) :=
  Iff.rfl

/-- The operation on one morphism is the differential at its interval. -/
theorem mu_one {X Y : Φ.intervalQuiver.Obj} (e : X ⟶ Y) :
    ((toAInfinityCategory Φ).μ (Path.nil.cons e) : Φ.obj ([(X, Y)] : List (Λ × Λ))) =
      Φ.toComplexFamily.d _ (e.2 : Φ.intervalQuiver.Hom X Y) := by
  change ((weight (Path.nil.cons e)).negOnePow : ℤ) • keller (Path.nil.cons e) = _
  have h : (weight (Path.nil.cons e)).negOnePow = 1 := by simp [weight, pathDeg]
  rw [h, Units.val_one, one_smul]
  refine valueIncl_injective (Φ := Φ) _ ?_
  rw [valueIncl_keller]
  exact dValues_incl _

/-- The operation on two morphisms is the multiplication disc on their product, with the sign of
the degree of the first. -/
theorem mu_two {X Y Z : Φ.intervalQuiver.Obj} (a : X ⟶ Y) (b : Y ⟶ Z) :
    ((toAInfinityCategory Φ).μ ((Path.nil.cons a).cons b) :
        Φ.obj ([(X, Z)] : List (Λ × Λ))) =
      (a.1.negOnePow : ℤ) •
        (Φ.act (.mult ([X, Y, Z] : List Λ) (Nat.le_refl 3)) []
          (Φ.comparison ([(X, Y)] : List (Λ × Λ)) ([(Y, Z)] : List (Λ × Λ))
            ((a.2 : Φ.intervalQuiver.Hom X Y) ⊗ₜ[K] (b.2 : Φ.intervalQuiver.Hom Y Z))) :
          Φ.obj ([(X, Z)] : List (Λ × Λ))) := by
  change ((weight ((Path.nil.cons a).cons b)).negOnePow : ℤ) •
    keller ((Path.nil.cons a).cons b) = _
  have h : weight ((Path.nil.cons a).cons b) = a.1 := by simp [weight, pathDeg]
  rw [h]
  refine congrArg _ (valueIncl_injective (Φ := Φ) _ ?_)
  rw [valueIncl_keller, opValue_of_two_le _ (by simp) (L := ([X, Y, Z] : List Λ))
    (Nat.le_refl 3) rfl]
  refine Eq.trans (congrArg _ ?_) (discValues_mult_incl ([X, Y, Z] : List Λ) (Nat.le_refl 3) _)
  exact mulValues_incl _ _

/-- The operations vanish on higher paths when the higher discs act by zero. -/
theorem mu_eq_zero (h : ∀ (L : List Λ) (hL : 3 ≤ L.length), 4 ≤ L.length →
    ∀ α, Φ.act (.mult L hL) α = 0) {X Y : Φ.intervalQuiver.Obj} (t : Path X Y)
    (ht : 3 ≤ t.length) : (toAInfinityCategory Φ).μ t = 0 := by
  change ((weight t).negOnePow : ℤ) • keller t = (0 : Φ.obj ([(X, Y)] : List (Λ × Λ)))
  refine (congrArg _ (valueIncl_injective (Φ := Φ) _ ?_)).trans (smul_zero _)
  rw [valueIncl_keller, map_zero]
  have hL : 3 ≤ (pathObjs t).length := by rw [length_pathObjs]; omega
  obtain ⟨x, -, hx⟩ := (isValue_pathValue t (by omega)).congr
    (show pathArcs t = [] ++ (Disc.mult (pathObjs t) hL).source from (arcs_pathObjs t).symm) rfl
  rw [opValue_of_two_le t (by omega) hL rfl, hx, discValues_incl,
    h (pathObjs t) hL (by rw [length_pathObjs]; omega), LinearMap.zero_apply, map_zero]

/-- The unit disc applied to a class `x` of the empty sequence, as an endomorphism of degree
zero. -/
def unitArrow (Y : Φ.intervalQuiver.Obj) (x : Φ.obj ([] : List (Λ × Λ)))
    (hx : x ∈ Φ.deg ([] : List (Λ × Λ)) 0) : Y ⟶ Y :=
  ⟨0, (Φ.act (.unit (Y : Λ)) [] x : Φ.obj ([(Y, Y)] : List (Λ × Λ))),
    show (Φ.act (.unit (Y : Λ)) [] x : Φ.obj ([(Y, Y)] : List (Λ × Λ))) ∈
      Φ.deg ([(Y, Y)] : List (Λ × Λ)) (-(0 : ℤ)) by
    have h := Φ.act_mem (.unit (Y : Λ)) [] hx
    have e : (0 : ℤ) + 0 = -(0 : ℤ) := by simp
    exact (congrArg (fun n : ℤ => (Φ.act (.unit (Y : Λ)) [] x) ∈
      Φ.deg (([] : List (Λ × Λ)) ++ Disc.target (Disc.unit (Λ := Λ) Y)) n) e).mp h⟩

/-- Multiplying with the unit disc on the right is the comparison with the class at the empty
sequence, so the associated category is unital exactly as far as that class is neutral. -/
theorem mu_two_unit {X Y : Φ.intervalQuiver.Obj} (a : X ⟶ Y)
    (x : Φ.obj ([] : List (Λ × Λ))) (hx : x ∈ Φ.deg ([] : List (Λ × Λ)) 0) :
    ((toAInfinityCategory Φ).μ ((Path.nil.cons a).cons (unitArrow Y x hx)) :
        Φ.obj ([(X, Y)] : List (Λ × Λ))) =
      (a.1.negOnePow : ℤ) • (Φ.perm (IntervalPerm.ofEq (List.append_nil [(X, Y)]))
        (Φ.comparison ([(X, Y)] : List (Λ × Λ)) []
          ((a.2 : Φ.intervalQuiver.Hom X Y) ⊗ₜ[K] x)) : Φ.obj ([(X, Y)] : List (Λ × Λ))) := by
  refine (mu_two a _).trans (congrArg _ ?_)
  have ha : ((a.2 : Φ.intervalQuiver.Hom X Y) : Φ.obj ([(X, Y)] : List (Λ × Λ))) ∈
      Φ.deg ([(X, Y)] : List (Λ × Λ)) (-a.1) := a.2.2
  have h := Φ.act_comparison (.unit (Y : Λ)) ([(X, Y)] : List (Λ × Λ)) [] (p := -a.1) x ha
  have h' := Φ.mult_unit_right (X : Λ) (Y : Λ) []
    (Φ.perm (IntervalPerm.ofEq (List.append_nil [(X, Y)]))
      (Φ.comparison ([(X, Y)] : List (Λ × Λ)) [] ((a.2 : Φ.intervalQuiver.Hom X Y) ⊗ₜ[K] x)))
  refine Eq.trans ?_ h'
  refine congrArg (Φ.act (.mult ([X, Y, Y] : List Λ) (Nat.le_refl 3)) []) ?_
  simp only [Disc.deg, mul_zero, Int.negOnePow_zero, one_smul] at h
  refine h.trans ?_
  have r : ∀ (δ : List (Λ × Λ)) (e : δ = δ) (z : Φ.obj δ),
      Φ.perm (IntervalPerm.ofEq e) z = z := fun δ e z =>
    (congrArg (fun σ => Φ.perm σ z) (IntervalPerm.ext (Equiv.ext fun _ => rfl) :
      IntervalPerm.ofEq e = IntervalPerm.refl δ)).trans (Φ.perm_refl δ z)
  refine (r _ _ _).trans (Eq.trans ?_ (r _ _ _).symm)
  refine congrArg (Φ.act (.unit (Y : Λ)) ([(X, Y)] : List (Λ × Λ))) ?_
  exact ((r _ _ _).trans ((r _ _ _).symm.trans (r _ _ _).symm))

/-- On the left the unit disc acts by the comparison too, without a sign. -/
theorem mu_two_unit_left {X Y : Φ.intervalQuiver.Obj} (a : X ⟶ Y)
    (x : Φ.obj ([] : List (Λ × Λ))) (hx : x ∈ Φ.deg ([] : List (Λ × Λ)) 0) :
    ((toAInfinityCategory Φ).μ ((Path.nil.cons (unitArrow X x hx)).cons a) :
        Φ.obj ([(X, Y)] : List (Λ × Λ))) =
      Φ.comparison [] ([(X, Y)] : List (Λ × Λ)) (x ⊗ₜ[K] (a.2 : Φ.intervalQuiver.Hom X Y)) := by
  refine (mu_two (unitArrow X x hx) a).trans ?_
  have h0 : (((unitArrow X x hx).1).negOnePow : ℤ) = 1 := by simp [unitArrow]
  rw [h0, one_smul]
  have hy : ((a.2 : Φ.intervalQuiver.Hom X Y) : Φ.obj ([(X, Y)] : List (Λ × Λ))) ∈
      Φ.deg ([(X, Y)] : List (Λ × Λ)) (-a.1) := a.2.2
  have h := actBetween_comparison (Φ := Φ) (.unit (X : Λ)) [] ([(X, Y)] : List (Λ × Λ))
    (z := x) hx hy
  have h' := Φ.mult_unit_left (X : Λ) (Y : Λ) []
    (Φ.comparison [] ([(X, Y)] : List (Λ × Λ)) (x ⊗ₜ[K] (a.2 : Φ.intervalQuiver.Hom X Y)))
  refine Eq.trans ?_ h'
  refine congrArg (Φ.act (.mult ([X, X, Y] : List Λ) (Nat.le_refl 3)) []) ?_
  have r : ∀ (δ : List (Λ × Λ)) (e : δ = δ) (z : Φ.obj δ),
      Φ.perm (IntervalPerm.ofEq e) z = z := fun δ e z =>
    (congrArg (fun σ => Φ.perm σ z) (IntervalPerm.ext (Equiv.ext fun _ => rfl) :
      IntervalPerm.ofEq e = IntervalPerm.refl δ)).trans (Φ.perm_refl δ z)
  refine h.symm.trans (Eq.trans ?_ (r _ _ _).symm)
  simp only [IntervalFunctor.actBetween, IntervalFunctor.unitAfter, LinearMap.comp_apply]
  refine congrArg (Φ.perm _) (congrArg (Φ.act _ _) ?_)
  refine Eq.trans ?_ (r _ _ _).symm
  have e' : IntervalPerm.swapLast ([] : List (Λ × Λ)) [] [(X, Y)] =
      IntervalPerm.refl ([(X, Y)] : List (Λ × Λ)) :=
    IntervalPerm.ext_pos fun ⟨i, hi⟩ => by
      rcases i with _ | i <;> first | rfl | (simp at hi)
  exact (congrArg (fun σ => Φ.perm σ _) e').trans (Φ.perm_refl _ _)

/-- A morphism as a chain with one factor. -/
abbrev word {X Y : Φ.intervalQuiver.Obj} (v : Φ.intervalQuiver.Hom X Y) :
    TensorAlgebra K (Arrows Φ.intervalQuiver) :=
  letter Φ.intervalQuiver X Y v

/-- The product of two morphisms under the disc with two inputs, with the sign of the degree of the
first. -/
def discProduct {X Y Z : Φ.intervalQuiver.Obj} (a : X ⟶ Y) (b : Y ⟶ Z) :
    Φ.intervalQuiver.Hom X Z :=
  show Φ.obj ([(X, Z)] : List (Λ × Λ)) from (a.1.negOnePow : ℤ) •
    Φ.act (.mult ([X, Y, Z] : List Λ) (Nat.le_refl 3)) []
      (Φ.comparison ([(X, Y)] : List (Λ × Λ)) ([(Y, Z)] : List (Λ × Λ)) (a.2.1 ⊗ₜ[K] b.2.1))

/-- In the Hochschild complex of `Φ` a single loop goes to its differential. -/
theorem hochschildComplex_d_loop {m : ℤ} {X : Φ.intervalQuiver.Obj} (a : X ⟶ X)
    (hc : pathWord (Path.nil.cons a) ∈ hochschildChains Φ.intervalQuiver (m + 1)) :
    ((Φ.hochschildComplex.d (m + 1) m).hom ⟨pathWord (Path.nil.cons a), hc⟩).1 =
      word (Φ.toComplexFamily.d _ (a.2 : Φ.intervalQuiver.Hom X X)) :=
  (HochschildSanity.d_loop _ a hc).trans (congrArg _ (mu_one a))

/-- Two morphisms go to the differential of either and to their two products under the disc with
two inputs, with the Koszul signs. -/
theorem hochschildComplex_d_pair {m : ℤ} {X Y : Φ.intervalQuiver.Obj} (a : X ⟶ Y) (b : Y ⟶ X)
    (hc : pathWord ((Path.nil.cons a).cons b) ∈ hochschildChains Φ.intervalQuiver (m + 1)) :
    ((Φ.hochschildComplex.d (m + 1) m).hom ⟨pathWord ((Path.nil.cons a).cons b), hc⟩).1 =
      word (Φ.toComplexFamily.d _ (a.2 : Φ.intervalQuiver.Hom X Y)) * word b.2.1 +
        ((a.1 - 1).negOnePow : ℤ) •
          (word a.2.1 * word (Φ.toComplexFamily.d _ (b.2 : Φ.intervalQuiver.Hom Y X))) +
        word (discProduct a b) +
        (((b.1 - 1) * (a.1 - 1)).negOnePow : ℤ) • word (discProduct b a) := by
  refine (HochschildSanity.d_pair _ a b hc).trans ?_
  exact congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·)
    (congrArg (fun z => letter Φ.intervalQuiver X Y z * _) (mu_one a))
    (congrArg (fun z => _ • (_ * letter Φ.intervalQuiver Y X z)) (mu_one b)))
    (congrArg _ (mu_two a b))) (congrArg (fun z => _ • letter Φ.intervalQuiver Y Y z) (mu_two b a))

section GroundRing

variable (R : Type u) [CommRing R] (ι : Type u)

/-- The example with all morphism modules the ground ring. -/
abbrev groundCategory : AInfinityCategory (ExtendedSanity.ground ι R).intervalQuiver :=
  toAInfinityCategory (ExtendedSanity.ground ι R)

/-- A scalar as a morphism of degree zero. -/
def scalar (X Y : (ExtendedSanity.ground ι R).intervalQuiver.Obj) (r : R) : X ⟶ Y :=
  ⟨0, r, show r ∈ (if -(0 : ℤ) = 0 then (⊤ : Submodule R R) else ⊥) by simp⟩

/-- A scalar as a chain with one factor. -/
abbrev scalarWord (X Y : (ExtendedSanity.ground ι R).intervalQuiver.Obj) (r : R) :
    TensorAlgebra R (Arrows (ExtendedSanity.ground ι R).intervalQuiver) :=
  letter (ExtendedSanity.ground ι R).intervalQuiver X Y r

/-- Composition is multiplication in the ring. -/
theorem mu_two_scalar (X Y Z : (ExtendedSanity.ground ι R).intervalQuiver.Obj) (r s : R) :
    ((groundCategory R ι).μ ((Path.nil.cons (scalar R ι X Y r)).cons (scalar R ι Y Z s)) : R) =
      r * s := by
  refine (mu_two (scalar R ι X Y r) (scalar R ι Y Z s)).trans ?_
  change ((0 : ℤ).negOnePow : ℤ) • ((r * s) * (1 : R)) = r * s
  simp

/-- The differential and the higher operations vanish. -/
theorem mu_eq_zero_ground {X Y : (ExtendedSanity.ground ι R).intervalQuiver.Obj} (t : Path X Y)
    (ht : t.length ≠ 2) : (groundCategory R ι).μ t = 0 := by
  rcases Nat.lt_or_ge t.length 3 with h | h
  · rcases t with _ | ⟨_ | ⟨t, a⟩, b⟩
    · exact (groundCategory R ι).μ_nil _
    · exact mu_one b
    · simp at h ht; omega
  · refine mu_eq_zero (fun L hL h4 α => ?_) t h
    refine LinearMap.ext fun x => ?_
    change (show R from x) * (if L.length = 3 then (1 : R) else 0) = (0 : R)
    rw [if_neg (show L.length ≠ 3 by omega)]
    exact mul_zero (M₀ := R) _

/-- Two scalars in opposite directions are a chain of degree one; it goes to their product at
either end, with opposite signs. -/
theorem hochschildComplex_d_scalar (X Y : (ExtendedSanity.ground ι R).intervalQuiver.Obj)
    (r s : R) :
    ∃ hc : pathWord ((Path.nil.cons (scalar R ι X Y r)).cons (scalar R ι Y X s)) ∈
        hochschildChains _ ((0 : ℤ) + 1),
      (((ExtendedSanity.ground ι R).hochschildComplex.d ((0 : ℤ) + 1) 0).hom
          ⟨pathWord ((Path.nil.cons (scalar R ι X Y r)).cons (scalar R ι Y X s)), hc⟩).1 =
        scalarWord R ι X X (r * s) - scalarWord R ι Y Y (s * r) := by
  refine ⟨Submodule.subset_span ⟨X, _, by simp, by simp [pathDeg, scalar], rfl⟩, ?_⟩
  refine (HochschildSanity.d_pair _ _ _ _).trans ?_
  have h0 : ∀ (U V : (ExtendedSanity.ground ι R).intervalQuiver.Obj) (e : U ⟶ V),
      letter _ U V ((groundCategory R ι).μ (Path.nil.cons e)) = 0 := fun U V e =>
    (congrArg _ (mu_eq_zero_ground R ι (Path.nil.cons e) (by simp))).trans (map_zero _)
  erw [h0, h0, mu_two_scalar R ι X Y X r s, mu_two_scalar R ι Y X Y s r]
  simp [scalar, sub_eq_add_neg]

/-- Between different objects that boundary is not zero. -/
theorem hochschildComplex_d_scalar_ne_zero [Nontrivial R]
    {X Y : (ExtendedSanity.ground ι R).intervalQuiver.Obj} (h : X ≠ Y) :
    scalarWord R ι X X (1 * 1) - scalarWord R ι Y Y (1 * 1) ≠ 0 := by
  classical
  intro e
  let c := DirectSum.component R _
    (fun p => (ExtendedSanity.ground ι R).intervalQuiver.Hom p.1 p.2) (X, X)
  have key : ∀ v w, c (arrowsIncl _ X X v) = c (arrowsIncl _ Y Y w) → v = 0 := fun v w => by
    simp [c, arrowsIncl, DirectSum.component.of, Ne.symm h]
  exact one_ne_zero (α := R) ((mul_one (1 : R)).symm.trans (key _ _ (congrArg c
    ((TensorAlgebra.ι_leftInverse (R := R)
      (M := Arrows (ExtendedSanity.ground ι R).intervalQuiver)).injective (sub_eq_zero.1 e)))))

/-- Hence with two objects the differential of the complex is not zero. -/
theorem hochschildComplex_d_ne_zero [Nontrivial R] [Nontrivial ι] :
    (ExtendedSanity.ground ι R).hochschildComplex.d ((0 : ℤ) + 1) 0 ≠ 0 := by
  obtain ⟨X, Y, h⟩ := exists_pair_ne ι
  obtain ⟨hc, e⟩ := hochschildComplex_d_scalar R ι X Y 1 1
  intro z
  rw [z] at e
  exact hochschildComplex_d_scalar_ne_zero R ι h e.symm

/-- Three scalars are a chain of degree two; its boundary is the formula for algebras, the last
product around the end. -/
theorem hochschildComplex_d_scalar_three (X Y Z : (ExtendedSanity.ground ι R).intervalQuiver.Obj)
    (r s t : R) :
    ∃ hc : pathWord (((Path.nil.cons (scalar R ι X Y r)).cons (scalar R ι Y Z s)).cons
        (scalar R ι Z X t)) ∈ hochschildChains _ ((1 : ℤ) + 1),
      (((ExtendedSanity.ground ι R).hochschildComplex.d ((1 : ℤ) + 1) 1).hom
          ⟨pathWord (((Path.nil.cons (scalar R ι X Y r)).cons (scalar R ι Y Z s)).cons
            (scalar R ι Z X t)), hc⟩).1 =
        scalarWord R ι X Z (r * s) * scalarWord R ι Z X t -
          scalarWord R ι X Y r * scalarWord R ι Y X (s * t) +
          scalarWord R ι Z Y (t * r) * scalarWord R ι Y Z s := by
  refine ⟨Submodule.subset_span ⟨X, _, by simp, by simp [pathDeg, scalar], rfl⟩, ?_⟩
  refine ((HochschildSanity.d_pathWord _ _ (by simp) _).trans
    (HochschildSanity.boundary_three_arrows _ _ _ _)).trans ?_
  have h0 : ∀ (U V : (ExtendedSanity.ground ι R).intervalQuiver.Obj) (e : Path U V),
      e.length ≠ 2 → letter _ U V ((groundCategory R ι).μ e) = 0 := fun U V e he =>
    (congrArg _ (mu_eq_zero_ground R ι e he)).trans (map_zero _)
  erw [h0 _ _ (Path.nil.cons (scalar R ι X Y r)) (by simp),
    h0 _ _ (Path.nil.cons (scalar R ι Y Z s)) (by simp),
    h0 _ _ (Path.nil.cons (scalar R ι Z X t)) (by simp),
    h0 _ _ (((Path.nil.cons (scalar R ι X Y r)).cons (scalar R ι Y Z s)).cons (scalar R ι Z X t))
      (by simp),
    h0 _ _ (((Path.nil.cons (scalar R ι Z X t)).cons (scalar R ι X Y r)).cons (scalar R ι Y Z s))
      (by simp),
    h0 _ _ (((Path.nil.cons (scalar R ι Y Z s)).cons (scalar R ι Z X t)).cons (scalar R ι X Y r))
      (by simp),
    mu_two_scalar R ι X Y Z r s, mu_two_scalar R ι Y Z X s t, mu_two_scalar R ι Z X Y t r]
  simp [scalar, sub_eq_add_neg]

end GroundRing

section Circle

open CircleCohomology

variable (R : Type u) [CommRing R] (ι' : Type u) (X : (circle R ι').intervalQuiver.Obj)

/-- The generator of the circle example as a loop of cohomological degree one. -/
def circleGen : X ⟶ X :=
  ⟨1, (ExteriorAlgebra.ι R (gen R [((X : ι'), (X : ι'))] 0) : Value R [((X : ι'), (X : ι'))]),
    show (ExteriorAlgebra.ι R (gen R [((X : ι'), (X : ι'))] 0) : Value R [((X : ι'), (X : ι'))]) ∈
      degree [((X : ι'), (X : ι'))] (-(1 : ℤ)) from mem_degree_of_mem (k := 1) (by
        show _ ∈ LinearMap.range (ExteriorAlgebra.ι R) ^ 1
        rw [pow_one]; exact ⟨_, rfl⟩)⟩

/-- The unit of the circle example as a loop of degree zero. -/
def circleOne : X ⟶ X :=
  ⟨0, (1 : Value R [((X : ι'), (X : ι'))]),
    show (1 : Value R [((X : ι'), (X : ι'))]) ∈ degree [((X : ι'), (X : ι'))] (-(0 : ℤ)) from
      mem_degree_of_mem (k := 0) (by simp [pow_zero])⟩

/-- `ε ⊗ 1` is a Hochschild cycle of the circle: the product with the sign of the odd degree of
`ε` cancels the product around the end. -/
theorem hochschildComplex_circle_cycle :
    ∃ hc : pathWord ((Path.nil.cons (circleGen R ι' X)).cons (circleOne R ι' X)) ∈
        hochschildChains _ ((-1 : ℤ) + 1),
      (((circle R ι').hochschildComplex.d ((-1 : ℤ) + 1) (-1)).hom
          ⟨pathWord ((Path.nil.cons (circleGen R ι' X)).cons (circleOne R ι' X)), hc⟩).1 = 0 := by
  refine ⟨Submodule.subset_span ⟨X, _, by simp, by simp [pathDeg, circleGen, circleOne], rfl⟩, ?_⟩
  refine (hochschildComplex_d_pair _ _ _).trans ?_
  let p : ι' × ι' := ((X : ι'), (X : ι'))
  have hl : ((circle R ι').comparison [p] [p]
      ((circleGen R ι' X).2.1 ⊗ₜ[R] (circleOne R ι' X).2.1) : Value R [p, p]) =
      ExteriorAlgebra.ι R (gen R [p, p] 0) := by
    change product [p] [p]
      (ExteriorAlgebra.ι R (gen R [p] 0) ⊗ₜ[R] (1 : Value R [p])) = _
    rw [product_tmul, map_one, mul_one]
    erw [ExteriorAlgebra.map_apply_ι, push_gen]
    simp [p]
  have hr : ((circle R ι').comparison [p] [p]
      ((circleOne R ι' X).2.1 ⊗ₜ[R] (circleGen R ι' X).2.1) : Value R [p, p]) =
      ExteriorAlgebra.ι R (gen R [p, p] 1) := by
    change product [p] [p]
      ((1 : Value R [p]) ⊗ₜ[R] ExteriorAlgebra.ι R (gen R [p] 0)) = _
    rw [product_tmul, map_one, one_mul]
    erw [ExteriorAlgebra.map_apply_ι, push_gen]
    simp [p]
  have hm : ∀ i < 2, ((circle R ι').act (.mult [(X : ι'), (X : ι'), (X : ι')] (Nat.le_refl 3)) []
      (ExteriorAlgebra.ι R (gen R [p, p] i) : Value R [p, p]) : Value R [p]) =
      ExteriorAlgebra.ι R (gen R [p] 0) := fun i hi => by
    show act (.mult [(X : ι'), (X : ι'), (X : ι')] _) [] _ = _
    rw [act_mult_of_eq _ _ rfl]
    erw [AlgHom.toLinearMap_apply, ExteriorAlgebra.map_apply_ι, push_gen]
    simp only [p, List.length_nil, Nat.min_zero, List.nil_append]
    rw [if_pos (by simpa [Disc.source, arcs] using hi)]
    rfl
  have h0 : ∀ (e : X ⟶ X), letter (circle R ι').intervalQuiver X X
      ((circle R ι').toComplexFamily.d _ (e.2 : (circle R ι').intervalQuiver.Hom X X)) = 0 :=
    fun e => map_zero _
  simp only [word, discProduct]
  erw [h0, hl, hr, hm 0 (by omega), hm 1 (by omega)]
  simp [circleGen, circleOne]
  refine ((map_add (letter (circle R ι').intervalQuiver X X) _ _).symm.trans
    (congrArg _ ?_)).trans (map_zero _)
  change (-1 : ℤ) • (ExteriorAlgebra.ι R (gen R [p] 0) : Value R [p]) +
    (1 : ℤ) • ExteriorAlgebra.ι R (gen R [p] 0) = 0
  rw [neg_one_zsmul, one_zsmul, neg_add_cancel]

end Circle

section Normalised

open FurtherTheory.Costello

variable {K : Type u} [Field K] {Λ : Type u} {dim : ℤ}

/-- The complex may be normalised: it is quasi-isomorphic to its quotient by the words with a unit
off the first place. -/
theorem isHomologyIso_hochschildComplex_normalised (Φ : UnitalExtendedCalabiYau.{u, u, u} K Λ dim) :
    IsHomologyIso (ClosedSector.totalDiff Φ.hochschildComplex) (normalisedBoundary Φ)
      (normalise Φ) :=
  isHomologyIso_normalise Φ

variable (K) in
/-- The Hochschild homology of the ground field, as a category with one object, is the field in
degree zero. -/
theorem homology_hochschildComplex_ground :
    Nonempty ((ExtendedSanity.ground PUnit.{u + 1} K).hochschildComplex.homology 0 ≅
        ModuleCat.of K K) ∧
      ∀ m ≠ 0,
        Subsingleton ((ExtendedSanity.ground PUnit.{u + 1} K).hochschildComplex.homology m) := by
  have key := nonempty_homology_hochschildComplex_iso (ExtendedSanity.ground PUnit.{u + 1} K)
    PUnit.unit (fun α x => ⟨x, mul_one (M := K) x⟩)
  have h0 : (ExtendedSanity.ground PUnit.{u + 1} K).deg [(PUnit.unit, PUnit.unit)] 0 = ⊤ :=
    show (if (0 : ℤ) = 0 then (⊤ : Submodule K K) else ⊥) = ⊤ from if_pos rfl
  obtain ⟨⟨e⟩, h⟩ := homology_degree_zero (ExtendedSanity.ground PUnit.{u + 1} K).toComplexFamily
    [(PUnit.unit, PUnit.unit)] h0 rfl
  refine ⟨(key 0).map fun i => i ≪≫ e, fun m hm => ?_⟩
  obtain ⟨i⟩ := key m
  have := h m hm
  exact i.toLinearEquiv.toEquiv.subsingleton

end Normalised

end

end ChainFactorization.AssociatedCategorySanity
