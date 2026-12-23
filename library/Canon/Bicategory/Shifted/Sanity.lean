/-
Tests for the bicategory of shifted 1-morphisms.
-/
import Canon.Bicategory.Shifted
import Canon.KacMoody.Grading.Sanity
import Canon.KacMoody.TwoCategory
import Canon.Lemmas.Bicategory.Decategorification
import Canon.Lemmas.Bicategory.Preadditive
import Canon.Lemmas.Bicategory.ProjectiveLine
import Canon.Lemmas.Bicategory.ShiftedAdjunction
import Canon.Lemmas.Bicategory.ShiftedFormalSums
import Canon.Lemmas.Bicategory.ShiftedMatLinear
import Canon.Lemmas.Bicategory.ShiftedTranslated
import Canon.Bicategory.Graded.Sanity
import Mathlib.CategoryTheory.Preadditive.Mat

namespace CategoryTheory.Bicategory

universe w v u

open Bicategory

section Objects

/-- The objects of the bicategory of shifted 1-morphisms of the 2-category `U` of Khovanov and
Lauda are the weights, each once: sending an object to the weight it stands for is a bijection
onto the weight lattice.  Grading shifts are attached to the 1-morphisms and not to the
objects. -/
theorem shifted_kacMoody_weight_bijective {I : Type u} {X : Type v} [AddCommGroup X]
    (k : Type w) [CommRing k] (α : I → X) (h : I → X →+ ℤ)
    (Q : I → I → MvPolynomial (Fin 2) k) (c : X → I → kˣ)
    [Fact (KacMoody.IsBubbleCompatible α h Q c)] :
    Function.Bijective fun x : Shifted (KacMoody.U k α h Q c) =>
      PresentedBicategory.as x.as :=
  ⟨fun x y e => by
    obtain ⟨⟨a⟩⟩ := x
    obtain ⟨⟨b⟩⟩ := y
    cases e
    rfl, fun lam => ⟨⟨KacMoody.U.obj k α h Q c lam⟩, rfl⟩⟩

/-- The bicategory of shifted 1-morphisms of the one-object bicategory of a ring `R` has only
one object, as the bicategory of `R` has. -/
theorem shifted_ringBicat_eq (R : Type u) (x y : Shifted (RingBicat R)) : x = y := by
  obtain ⟨⟨⟩⟩ := x
  obtain ⟨⟨⟩⟩ := y
  rfl

end Objects

section General

variable {B : Type u} [Bicategory.{w, v} B] [∀ a b : B, Preadditive (a ⟶ b)] [Grading B]

omit [Bicategory.{w, v} B] [∀ a b : B, Preadditive (a ⟶ b)] [Grading B] in
/-- The objects of `Shifted B` correspond to the objects of `B`. -/
theorem shifted_as_bijective : Function.Bijective (Shifted.as : Shifted B → B) :=
  ⟨fun a b h => by
    cases a
    cases b
    cases h
    rfl, fun b => ⟨⟨b⟩, rfl⟩⟩

/-- A shifted 1-morphism is determined by its underlying 1-morphism and its shift, and every
pair of a 1-morphism and an integer occurs. -/
theorem shifted_hom_bijective (a b : Shifted B) :
    Function.Bijective (fun f : a ⟶ b => ((f.hom, f.shift) : (a.as ⟶ b.as) × ℤ)) :=
  ⟨fun _ _ h => Shifted.Hom.ext (Prod.mk.inj h).1 (Prod.mk.inj h).2,
    fun p => ⟨Shifted.Hom.mk p.1 p.2, rfl⟩⟩

/-- The identity 1-morphism of `Shifted B` is the identity of `B` with shift zero. -/
theorem shifted_id_eq (a : Shifted B) : (𝟙 a : a ⟶ a) = Shifted.Hom.mk (𝟙 a.as) 0 :=
  rfl

/-- Composition of shifted 1-morphisms composes the 1-morphisms and adds the shifts. -/
theorem shifted_comp_eq {a b c : Shifted B} (f : a ⟶ b) (g : b ⟶ c) :
    f ≫ g = Shifted.Hom.mk (f.hom ≫ g.hom) (f.shift + g.shift) :=
  rfl

/-- A 2-morphism from `f{t}` to `g{t'}` is a 2-morphism from `f` to `g` of degree `t - t'`. -/
theorem shifted_hom₂_val_mem {a b : Shifted B} {f g : a ⟶ b} (η : f ⟶ g) :
    η.1 ∈ Grading.deg f.hom g.hom (f.shift - g.shift) :=
  η.2

/-- Every 2-morphism from `f` to `g` of degree `t - t'` is a 2-morphism from `f{t}` to
`g{t'}`, in exactly one way. -/
theorem shifted_hom₂_existsUnique {a b : Shifted B} {f g : a ⟶ b} (θ : f.hom ⟶ g.hom)
    (hθ : θ ∈ Grading.deg f.hom g.hom (f.shift - g.shift)) : ∃! η : f ⟶ g, η.1 = θ :=
  ⟨⟨θ, hθ⟩, rfl, fun _ h => Subtype.ext h⟩

/-- A 2-morphism of degree `n` from `f` to `g` is a 2-morphism from `f{t + n}` to `g{t}`. -/
theorem shifted_hom₂_of_mem_deg {a b : Shifted B} {f g : a.as ⟶ b.as} (t n : ℤ) (θ : f ⟶ g)
    (hθ : θ ∈ Grading.deg f g n) :
    ∃ η : (Shifted.Hom.mk f (t + n) : a ⟶ b) ⟶ Shifted.Hom.mk g t, η.1 = θ :=
  ⟨⟨θ, Grading.mem_of_eq (by ring) hθ⟩, rfl⟩

/-- The identity 2-morphisms of `Shifted B` are those of `B`. -/
theorem shifted_id₂_val {a b : Shifted B} (f : a ⟶ b) : (𝟙 f : f ⟶ f).1 = 𝟙 f.hom :=
  rfl

/-- Vertical composition in `Shifted B` is that of `B`. -/
theorem shifted_comp₂_val {a b : Shifted B} {f g h : a ⟶ b} (η : f ⟶ g) (θ : g ⟶ h) :
    (η ≫ θ).1 = η.1 ≫ θ.1 :=
  rfl

/-- Addition of 2-morphisms in `Shifted B` is that of `B`. -/
theorem shifted_add₂_val {a b : Shifted B} {f g : a ⟶ b} (η θ : f ⟶ g) :
    (η + θ).1 = η.1 + θ.1 :=
  rfl

/-- Left whiskering in `Shifted B` is that of `B`. -/
theorem shifted_whiskerLeft_val {a b c : Shifted B} (f : a ⟶ b) {g h : b ⟶ c} (η : g ⟶ h) :
    (f ◁ η).1 = f.hom ◁ η.1 :=
  rfl

/-- Right whiskering in `Shifted B` is that of `B`. -/
theorem shifted_whiskerRight_val {a b c : Shifted B} {f g : a ⟶ b} (η : f ⟶ g) (h : b ⟶ c) :
    (η ▷ h).1 = η.1 ▷ h.hom :=
  rfl

/-- The associativity and unit constraints of `Shifted B` are those of `B`. -/
theorem shifted_constraints_val {a b c d : Shifted B} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    (α_ f g h).hom.1 = (α_ f.hom g.hom h.hom).hom ∧ (λ_ f).hom.1 = (λ_ f.hom).hom ∧
      (ρ_ f).hom.1 = (ρ_ f.hom).hom :=
  ⟨rfl, rfl, rfl⟩

/-- Shifting a 1-morphism by `t` is composing it with the identity shifted by `t`. -/
theorem shifted_comp_idShift {a b : Shifted B} (f : a ⟶ b) (t : ℤ) :
    Nonempty (f ≫ (Shifted.Hom.mk (𝟙 b.as) t : b ⟶ b) ≅
      (Shifted.Hom.mk f.hom (f.shift + t) : a ⟶ b)) :=
  ⟨Shifted.compIdShift f t⟩

/-- Every shift of an identity 1-morphism is invertible, and its inverse is again a shift of the
identity: the shift by `t` is undone by the shift by `-t`. -/
theorem shifted_exists_comp_iso_id {a : Shifted B} (u : a ⟶ a) (h : u.hom = 𝟙 a.as) :
    ∃ v : a ⟶ a, v.hom = 𝟙 a.as ∧ Nonempty (u ≫ v ≅ 𝟙 a) := by
  refine ⟨Shifted.Hom.mk (𝟙 a.as) (-u.shift), rfl,
    ⟨(Shifted.compIdShift u (-u.shift)).trans (eqToIso ?_)⟩⟩
  rw [h, add_neg_cancel]
  rfl

/-- Horizontal composition in `Shifted B` is additive in each variable, as it is in `B`. -/
theorem shifted_locallyPreadditive : LocallyPreadditive (Shifted B) :=
  inferInstance

end General

section Shift

variable {B : Type u} [Bicategory.{w, v} B] [∀ a b : B, Preadditive (a ⟶ b)] [Grading B]

/-- The shifted 1-morphism `f{t}` is the pair of `f` and `t`: its underlying 1-morphism is `f`
and its shift is `t`. -/
theorem shift_hom_and_shift {a b : B} (f : a ⟶ b) (t : ℤ) :
    (Shifted.shift f t).hom = f ∧ (Shifted.shift f t).shift = t :=
  ⟨rfl, rfl⟩

/-- Every 1-morphism of `Shifted B` is a shifted 1-morphism `f{t}`, for exactly one `f` and
one `t`. -/
theorem shift_bijective (a b : B) :
    Function.Bijective fun p : (a ⟶ b) × ℤ => Shifted.shift p.1 p.2 :=
  ⟨fun _ _ h => h, fun g => ⟨g, rfl⟩⟩

/-- The identity 1-morphism of `Shifted B` is the identity without shift. -/
theorem shift_id_zero (a : B) : Shifted.shift (𝟙 a) 0 = 𝟙 (Shifted.mk a) :=
  rfl

/-- The composite of `f{s}` and `g{t}` is `(f ≫ g){s + t}`. -/
theorem shift_comp_shift {a b c : B} (f : a ⟶ b) (s : ℤ) (g : b ⟶ c) (t : ℤ) :
    Shifted.shift f s ≫ Shifted.shift g t = Shifted.shift (f ≫ g) (s + t) :=
  rfl

/-- A 2-morphism from `f{t}` to `g{t'}` is a 2-morphism from `f` to `g` of degree `t - t'`. -/
theorem shift_hom₂_val_mem {a b : B} {f g : a ⟶ b} (t t' : ℤ)
    (η : Shifted.shift f t ⟶ Shifted.shift g t') : η.1 ∈ Grading.deg f g (t - t') :=
  η.2

/-- Every 2-morphism from `f` to `g` of degree `t - t'` is a 2-morphism from `f{t}` to `g{t'}`,
in exactly one way. -/
theorem shift_hom₂_existsUnique {a b : B} {f g : a ⟶ b} (t t' : ℤ) (θ : f ⟶ g)
    (hθ : θ ∈ Grading.deg f g (t - t')) :
    ∃! η : Shifted.shift f t ⟶ Shifted.shift g t', η.1 = θ :=
  ⟨⟨θ, hθ⟩, rfl, fun _ h => Subtype.ext h⟩

/-- A 2-morphism of degree `n` from `f` to `g` is a 2-morphism from `f{t + n}` to `g{t}`. -/
theorem shift_hom₂_of_mem_deg {a b : B} {f g : a ⟶ b} (t n : ℤ) (θ : f ⟶ g)
    (hθ : θ ∈ Grading.deg f g n) :
    ∃ η : Shifted.shift f (t + n) ⟶ Shifted.shift g t, η.1 = θ :=
  ⟨⟨θ, Grading.mem_of_eq (by ring) hθ⟩, rfl⟩

end Shift

section Trivial

variable {B : Type u} [Bicategory.{w, v} B] [∀ a b : B, Preadditive (a ⟶ b)]
  [LocallyPreadditive B]

attribute [local instance] trivialGrading

/-- For the grading concentrated in degree zero, there are no nonzero 2-morphisms between
1-morphisms with different shifts. -/
theorem trivial_shifted_hom₂_eq_zero {a b : Shifted B} {f g : a ⟶ b} (h : f.shift ≠ g.shift)
    (η : f ⟶ g) : η.1 = 0 := by
  have h1 := (trivialGrading_deg B f.hom g.hom (f.shift - g.shift) η.1).1 η.2
  rcases h1 with h1 | h1
  · omega
  · exact h1

/-- For the grading concentrated in degree zero, the 2-morphisms between 1-morphisms with the
same shift are all the 2-morphisms of `B`. -/
theorem trivial_shifted_hom₂_exists {a b : Shifted B} {f g : a ⟶ b} (h : f.shift = g.shift)
    (θ : f.hom ⟶ g.hom) : ∃ η : f ⟶ g, η.1 = θ :=
  ⟨⟨θ, (trivialGrading_deg B f.hom g.hom (f.shift - g.shift) θ).2 (Or.inl (by omega))⟩, rfl⟩

end Trivial

section Poly

attribute [local instance] polyGrading

/-- The variable `X` of the polynomial ring is a 2-morphism from the 1-morphism shifted by `1`
to the 1-morphism without shift. -/
theorem poly_X_shifted :
    ∃ η : (Shifted.Hom.mk (RingBicat.one _) 1 :
        (⟨RingBicat.star (AddMonoidAlgebra ℤ ℕ)⟩ : Shifted _) ⟶ ⟨RingBicat.star _⟩) ⟶
        Shifted.Hom.mk (RingBicat.one _) 0,
      η.1 = RingBicat.cell (AddMonoidAlgebra.single 1 1) := by
  refine ⟨⟨RingBicat.cell (AddMonoidAlgebra.single 1 1), ?_⟩, rfl⟩
  exact AddMonoidAlgebra.single_mem_gradeBy (Nat.castAddMonoidHom ℤ) 1 1

/-- In the one-object bicategory of the polynomial ring there is no nonzero 2-morphism from a
shifted 1-morphism to one with a larger shift: such a 2-morphism would be a polynomial of
negative degree. -/
theorem poly_shifted_eq_zero
    (X Y : (Shifted.mk (RingBicat.star (AddMonoidAlgebra ℤ ℕ)) :
      Shifted (RingBicat (AddMonoidAlgebra ℤ ℕ))) ⟶ Shifted.mk (RingBicat.star _))
    (h : X.shift < Y.shift) (η : X ⟶ Y) : η = 0 :=
  Subtype.ext (RingBicat.eq_zero_of_mem_polyGrading_deg (n := X.shift - Y.shift) (by omega)
    η.1 η.2)

/-- The variable `X` of the polynomial ring, of degree `1`, is a 2-morphism from the
1-morphism shifted by `1` to the 1-morphism without shift. -/
theorem poly_X_shift :
    ∃ η : Shifted.shift (RingBicat.one (AddMonoidAlgebra ℤ ℕ)) 1 ⟶
        Shifted.shift (RingBicat.one (AddMonoidAlgebra ℤ ℕ)) 0,
      η.1 = RingBicat.cell (AddMonoidAlgebra.single 1 1) := by
  refine ⟨⟨RingBicat.cell (AddMonoidAlgebra.single 1 1), ?_⟩, rfl⟩
  exact AddMonoidAlgebra.single_mem_gradeBy (Nat.castAddMonoidHom ℤ) 1 1

/-- In the one-object bicategory of the polynomial ring there is no nonzero 2-morphism from
the 1-morphism shifted by `t` to the 1-morphism shifted by a larger `t'`: it would be a
polynomial of negative degree.  So the shifts of one 1-morphism are not all the same. -/
theorem poly_shift_eq_zero (t t' : ℤ) (h : t < t')
    (η : Shifted.shift (RingBicat.one (AddMonoidAlgebra ℤ ℕ)) t ⟶
      Shifted.shift (RingBicat.one (AddMonoidAlgebra ℤ ℕ)) t') : η = 0 :=
  Subtype.ext (RingBicat.eq_zero_of_mem_polyGrading_deg (n := t - t') (by omega) η.1 η.2)

/-- In the one-object bicategory of the polynomial ring there is a nonzero 2-morphism from the
1-morphism shifted by `1` to the 1-morphism without shift: the variable `X`. -/
theorem poly_shift_exists_ne_zero :
    ∃ η : Shifted.shift (RingBicat.one (AddMonoidAlgebra ℤ ℕ)) 1 ⟶
        Shifted.shift (RingBicat.one (AddMonoidAlgebra ℤ ℕ)) 0, η ≠ 0 := by
  obtain ⟨η, hη⟩ := poly_X_shift
  refine ⟨η, fun h => ?_⟩
  have h1 : (AddMonoidAlgebra.single 1 1 : AddMonoidAlgebra ℤ ℕ) = 0 := by
    rw [h] at hη
    exact hη.symm
  have h2 := congrArg (fun p : AddMonoidAlgebra ℤ ℕ => p.coeff 1) h1
  simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same, AddMonoidAlgebra.coeff_zero,
    Finsupp.zero_apply] at h2
  exact one_ne_zero h2

/-- In the one-object bicategory of the polynomial ring the shifts of the 1-morphism by
different integers are not isomorphic: one of the two 2-morphisms of an isomorphism would be a
polynomial of negative degree. -/
theorem poly_shift_isEmpty_iso (t t' : ℤ) (h : t ≠ t') :
    IsEmpty (Shifted.shift (RingBicat.one (AddMonoidAlgebra ℤ ℕ)) t ≅
      Shifted.shift (RingBicat.one (AddMonoidAlgebra ℤ ℕ)) t') := by
  refine ⟨fun e => ?_⟩
  have key : ∀ (s s' : ℤ), s < s' →
      ∀ (x : Shifted.shift (RingBicat.one (AddMonoidAlgebra ℤ ℕ)) s ⟶
          Shifted.shift (RingBicat.one (AddMonoidAlgebra ℤ ℕ)) s')
        (y : Shifted.shift (RingBicat.one (AddMonoidAlgebra ℤ ℕ)) s' ⟶
          Shifted.shift (RingBicat.one (AddMonoidAlgebra ℤ ℕ)) s), x ≫ y = 𝟙 _ → False := by
    intro s s' hs x y hxy
    rw [poly_shift_eq_zero s s' hs x, Limits.zero_comp] at hxy
    have h1 : (0 : AddMonoidAlgebra ℤ ℕ) = 1 := congrArg Subtype.val hxy
    exact zero_ne_one h1
  rcases lt_or_gt_of_ne h with h1 | h1
  · exact key t t' h1 e.hom e.inv e.hom_inv_id
  · exact key t' t h1 e.inv e.hom e.inv_hom_id

end Poly

section Flag

attribute [local instance] dualNumberGrading

/-- The graded ring `H = ℤ[ε] / (ε²)` with `ε` in degree `2` is the cohomology ring of the
projective line, the ring of the middle object of the flag 2-category of two steps; the shifts
of the 1-morphism of its one-object bicategory are the shifts `H{t}` of `H` as a bimodule over
itself. The element `ε` is a nonzero 2-morphism from `H{2}` to `H`. -/
theorem flag_eps_shift :
    ∃ η : Shifted.shift (RingBicat.one (DualNumber ℤ)) 2 ⟶
        Shifted.shift (RingBicat.one (DualNumber ℤ)) 0,
      η.1 = RingBicat.cell DualNumber.eps ∧ η ≠ 0 := by
  refine ⟨⟨RingBicat.cell DualNumber.eps, eps_mem_dualNumberGrade⟩, rfl, fun h => ?_⟩
  have h1 : (DualNumber.eps : DualNumber ℤ) = 0 := congrArg Subtype.val h
  have h2 := congrArg TrivSqZeroExt.snd h1
  simp at h2

/-- For the cohomology ring of the projective line, a 2-morphism from `H{t}` to `H{t'}` is zero
unless `t - t'` is `0` or `2`: the ring lives in the degrees `0` and `2` only. -/
theorem flag_shift_eq_zero (t t' : ℤ) (h0 : t - t' ≠ 0) (h2 : t - t' ≠ 2)
    (η : Shifted.shift (RingBicat.one (DualNumber ℤ)) t ⟶
      Shifted.shift (RingBicat.one (DualNumber ℤ)) t') : η = 0 :=
  Subtype.ext (RingBicat.eq_zero_of_mem_dualNumberGrading_deg h0 h2 η.1 η.2)

/-- For the cohomology ring of the projective line, the 2-endomorphisms of `H{t}` are the
integers, the part of degree zero of the ring. -/
theorem flag_shift_end (t : ℤ)
    (η : Shifted.shift (RingBicat.one (DualNumber ℤ)) t ⟶
      Shifted.shift (RingBicat.one (DualNumber ℤ)) t) :
    ∃ n : ℤ, η.1 = RingBicat.cell (TrivSqZeroExt.inl n) := by
  have h : (η.1 : DualNumber ℤ) ∈ dualNumberGrade (t - t) := η.2
  refine ⟨(η.1 : DualNumber ℤ).fst, ?_⟩
  exact TrivSqZeroExt.ext (TrivSqZeroExt.fst_inl _ _).symm
    ((h.2 (by omega)).trans (TrivSqZeroExt.snd_inl _ _).symm)

/-- For the cohomology ring of the projective line, the composite of `ε` from `H{4}` to `H{2}`
and `ε` from `H{2}` to `H` is zero: `ε² = 0`, whereas the square of the variable of the
polynomial ring is not zero. -/
theorem flag_eps_comp_eps :
    ∃ (η : Shifted.shift (RingBicat.one (DualNumber ℤ)) 4 ⟶
        Shifted.shift (RingBicat.one (DualNumber ℤ)) 2)
      (θ : Shifted.shift (RingBicat.one (DualNumber ℤ)) 2 ⟶
        Shifted.shift (RingBicat.one (DualNumber ℤ)) 0),
      η.1 = RingBicat.cell DualNumber.eps ∧ θ.1 = RingBicat.cell DualNumber.eps ∧ η ≫ θ = 0 :=
  ⟨⟨RingBicat.cell DualNumber.eps, eps_mem_dualNumberGrade⟩,
    ⟨RingBicat.cell DualNumber.eps, eps_mem_dualNumberGrade⟩, rfl, rfl,
    flag_shift_eq_zero 4 0 (by decide) (by decide) _⟩

/-- For the cohomology ring of the projective line, the shifts `H{t}` for different `t` are not
isomorphic: one of the two 2-morphisms of an isomorphism would have a degree other than `0` and
`2`. -/
theorem flag_shift_isEmpty_iso (t t' : ℤ) (h : t ≠ t') :
    IsEmpty (Shifted.shift (RingBicat.one (DualNumber ℤ)) t ≅
      Shifted.shift (RingBicat.one (DualNumber ℤ)) t') := by
  refine ⟨fun e => ?_⟩
  have h01 : (0 : DualNumber ℤ) ≠ 1 := fun h1 => by
    have h2 := congrArg TrivSqZeroExt.fst h1
    simp at h2
  by_cases h2 : t - t' = 2
  · have hinv := e.inv_hom_id
    rw [flag_shift_eq_zero t' t (by omega) (by omega) e.inv, Limits.zero_comp] at hinv
    exact h01 (congrArg Subtype.val hinv)
  · have hhom := e.hom_inv_id
    rw [flag_shift_eq_zero t t' (by omega) h2 e.hom, Limits.zero_comp] at hhom
    exact h01 (congrArg Subtype.val hhom)

end Flag

section Sums

open Limits

variable {B : Type u} [Bicategory.{w, v} B] [∀ a b : B, Preadditive (a ⟶ b)] [Grading B]

/-- Formal finite direct sums of shifted 1-morphisms are formed in the matrix category
`Mat_ (a ⟶ b)` of a category of 1-morphisms of `Shifted B`: the object with the summands
`f i`, whatever their shifts are, is the direct sum of the `f i` there. -/
theorem shifted_mat_mk_iso_biproduct {a b : Shifted B} {ι : Type} [Fintype ι]
    (f : ι → (a ⟶ b)) :
    Nonempty ((Mat_.mk ι f : Mat_ (a ⟶ b)) ≅ ⨁ fun i => (Mat_.embedding (a ⟶ b)).obj (f i)) :=
  ⟨Mat_.isoBiproductEmbedding _⟩

/-- A 2-morphism between formal direct sums of shifted 1-morphisms is a matrix of 2-morphisms
of `B`: its entry from the summand `fᵢ{tᵢ}` to the summand `gⱼ{t'ⱼ}` is homogeneous of degree
`tᵢ - t'ⱼ`. -/
theorem shifted_mat_hom_apply_mem {a b : Shifted B} {M N : Mat_ (a ⟶ b)} (η : M ⟶ N)
    (i : M.ι) (j : N.ι) :
    (η i j).1 ∈ Grading.deg (M.X i).hom (N.X j).hom ((M.X i).shift - (N.X j).shift) :=
  (η i j).2

/-- Every matrix of 2-morphisms of `B` whose entry from the summand `fᵢ{tᵢ}` to the summand
`gⱼ{t'ⱼ}` is homogeneous of degree `tᵢ - t'ⱼ` is a 2-morphism between the formal direct sums,
in exactly one way. -/
theorem shifted_mat_hom_existsUnique {a b : Shifted B} (M N : Mat_ (a ⟶ b))
    (θ : ∀ (i : M.ι) (j : N.ι), (M.X i).hom ⟶ (N.X j).hom)
    (hθ : ∀ i j, θ i j ∈ Grading.deg (M.X i).hom (N.X j).hom ((M.X i).shift - (N.X j).shift)) :
    ∃! η : M ⟶ N, ∀ i j, (η i j).1 = θ i j :=
  ⟨fun i j => ⟨θ i j, hθ i j⟩, fun _ _ => rfl,
    fun _ h => Mat_.hom_ext _ _ fun i j => Subtype.ext (h i j)⟩

/-- The 2-morphisms between two shifted 1-morphisms are the same in `Shifted B` and between
the formal direct sums with one summand. -/
theorem shifted_mat_embedding_map_bijective {a b : Shifted B} (f g : a ⟶ b) :
    Function.Bijective fun η : f ⟶ g => (Mat_.embedding (a ⟶ b)).map η :=
  ⟨fun _ _ h => (Mat_.embedding (a ⟶ b)).map_injective h,
    fun θ => (Mat_.embedding (a ⟶ b)).map_surjective θ⟩

/-- The formal direct sum `f{t} ⊕ g{t'}` of two shifted 1-morphisms, such as
`E_i 1_λ{1} ⊕ E_i 1_λ{-1}`, is an object of the matrix category of the category of 1-morphisms
of `Shifted B`, and it is the direct sum of `f{t}` and `g{t'}` there. -/
theorem shift_mat_mk_iso_biproduct {a b : B} (f g : a ⟶ b) (t t' : ℤ) :
    Nonempty ((Mat_.mk Bool fun i => if i then Shifted.shift f t else Shifted.shift g t' :
        Mat_ ((Shifted.mk a : Shifted B) ⟶ Shifted.mk b)) ≅
      ⨁ fun i : Bool =>
        (Mat_.embedding _).obj (if i then Shifted.shift f t else Shifted.shift g t')) :=
  shifted_mat_mk_iso_biproduct _

end Sums

section PolySums

attribute [local instance] polyGrading

/-- In the one-object bicategory of the polynomial ring the shifts of the 1-morphism by
different integers stay different as formal direct sums with one summand. -/
theorem poly_shift_mat_isEmpty_iso (t t' : ℤ) (h : t ≠ t') :
    IsEmpty ((Mat_.embedding _).obj (Shifted.shift (RingBicat.one (AddMonoidAlgebra ℤ ℕ)) t) ≅
      (Mat_.embedding _).obj (Shifted.shift (RingBicat.one (AddMonoidAlgebra ℤ ℕ)) t')) :=
  ⟨fun e => (poly_shift_isEmpty_iso t t' h).false ((Mat_.embedding _).preimageIso e)⟩

/-- In the one-object bicategory of the polynomial ring the formal direct sums `1{0} ⊕ 1{0}`
and `1{1} ⊕ 1{0}` are not isomorphic: a 2-morphism from the first to the second has the
entries zero that go to the summand `1{1}`, since they would be polynomials of degree `-1`. -/
theorem poly_shift_mat_isEmpty_iso_sum :
    IsEmpty ((Mat_.mk Bool fun _ => Shifted.shift (RingBicat.one (AddMonoidAlgebra ℤ ℕ)) 0 :
        Mat_ (Shifted.mk (RingBicat.star (AddMonoidAlgebra ℤ ℕ)) ⟶ Shifted.mk (RingBicat.star _))) ≅
      Mat_.mk Bool fun i => Shifted.shift (RingBicat.one (AddMonoidAlgebra ℤ ℕ))
        (if i then 1 else 0)) := by
  refine ⟨fun e => ?_⟩
  have h0 : ∀ i, e.hom i true = 0 := fun i => poly_shift_eq_zero 0 1 (by decide) (e.hom i true)
  have h1 := Mat_.id_apply_self (Mat_.mk Bool fun i =>
    Shifted.shift (RingBicat.one (AddMonoidAlgebra ℤ ℕ)) (if i then 1 else 0)) true
  rw [← e.inv_hom_id, Mat_.comp_apply] at h1
  simp only [h0, Limits.comp_zero, Finset.sum_const_zero] at h1
  have h2 : (0 : AddMonoidAlgebra ℤ ℕ) = 1 := congrArg Subtype.val h1
  exact zero_ne_one h2

end PolySums

section Translation

variable {B : Type u} [Bicategory.{w, v} B] [∀ a b : B, Preadditive (a ⟶ b)] [Grading B]

/-- The translate of `f{t}` by `s` is `f{t + s}`. -/
theorem shift_translate {a b : B} (f : a ⟶ b) (t s : ℤ) :
    Shifted.translate (Shifted.shift f t) s = Shifted.shift f (t + s) :=
  rfl

/-- Translating a shifted 1-morphism by zero does nothing, and translating it by `s` and then
by `t` translates it by `s + t`. -/
theorem shifted_translate_zero_and_add {a b : Shifted B} (x : a ⟶ b) (s t : ℤ) :
    Shifted.translate x 0 = x ∧
      Shifted.translate (Shifted.translate x s) t = Shifted.translate x (s + t) :=
  ⟨Shifted.translate_zero x, Shifted.translate_translate x s t⟩

/-- Translating a shifted 1-morphism by `s` is composing it with the identity shifted by
`s`. -/
theorem shifted_translate_iso_comp_idShift {a b : Shifted B} (x : a ⟶ b) (s : ℤ) :
    Nonempty (Shifted.translate x s ≅ x ≫ Shifted.idShift b s) :=
  ⟨(Shifted.compIdShift x s).symm⟩

/-- Translation acts on 2-morphisms too: each 2-morphism `x ⟶ y` gives a 2-morphism
`x{s} ⟶ y{s}` over the same 2-morphism of `B`, and every 2-morphism `x{s} ⟶ y{s}` arises so,
exactly once. -/
theorem shifted_translateMap_bijective {a b : Shifted B} (x y : a ⟶ b) (s : ℤ) :
    Function.Bijective (Shifted.translateMap (x := x) (y := y) s) ∧
      ∀ η : x ⟶ y, (Shifted.translateMap s η).1 = η.1 :=
  ⟨Shifted.translateMap_bijective s, fun _ => rfl⟩

/-- The translation by `s` is an equivalence from the category of shifted 1-morphisms from
`a` to `b` to itself. -/
theorem shifted_translation_isEquivalence (a b : Shifted B) (s : ℤ) :
    (Shifted.translation a b s).IsEquivalence :=
  Shifted.translation_isEquivalence a b s

/-- The shifted 1-morphisms `f{s}` and `g{t}` are isomorphic exactly when `f` and `g` are
isomorphic in `B` by an isomorphism that is homogeneous of degree `s - t`.  In particular
`f{s}` is isomorphic to `f` only if `f` has an invertible 2-endomorphism of degree `s`. -/
theorem shift_nonempty_iso_iff {a b : B} (f g : a ⟶ b) (s t : ℤ) :
    Nonempty (Shifted.shift f s ≅ Shifted.shift g t) ↔
      ∃ e : f ≅ g, e.hom ∈ Grading.deg f g (s - t) :=
  Shifted.nonempty_iso_shift_iff f g s t

end Translation

section EnrichedHom

variable {B : Type u} [Bicategory.{w, v} B] [∀ a b : B, Preadditive (a ⟶ b)] [Grading B]

/-- The enriched hom: the direct sum over all integers `s` of the groups of 2-morphisms from
the translate `x{s}` to `y` is the group of all 2-morphisms of `B` between the 1-morphisms
under `x` and `y`.  So the groups of 2-morphisms of `B`, with their gradings, are recovered
from `Shifted B`. -/
theorem shifted_enrichedHom_bijective {a b : Shifted B} (x y : a ⟶ b) :
    Function.Bijective (Shifted.enrichedHom x y) :=
  Shifted.enrichedHom_bijective x y

/-- The enriched hom takes a 2-morphism from `x{s}` to `y`, in the summand of `s`, to its
underlying 2-morphism of `B`, which has degree `s + t - t'` when `x` and `y` have the shifts
`t` and `t'`. -/
theorem shifted_enrichedHom_of {a b : Shifted B} (x y : a ⟶ b) (s : ℤ)
    (η : Shifted.translate x s ⟶ y) :
    Shifted.enrichedHom x y (DirectSum.of (fun s => (Shifted.translate x s ⟶ y)) s η) = η.1 ∧
      η.1 ∈ Grading.deg x.hom y.hom (x.shift + s - y.shift) :=
  ⟨Shifted.enrichedHom_of x y s η, η.2⟩

end EnrichedHom

section PolyEnrichedHom

attribute [local instance] polyGrading

/-- The enriched endomorphisms of the 1-morphism of the one-object bicategory of the polynomial
ring `ℤ[X]` are the polynomials: the monomial `X ^ n` is the image of a 2-morphism in the
summand of `n`, from the 1-morphism translated by `n` to the 1-morphism. -/
theorem poly_enrichedHom_monomial (n : ℕ) :
    ∃ η : Shifted.translate (Shifted.shift (RingBicat.one (AddMonoidAlgebra ℤ ℕ)) 0) n ⟶
        Shifted.shift (RingBicat.one (AddMonoidAlgebra ℤ ℕ)) 0,
      Shifted.enrichedHom (Shifted.shift (RingBicat.one (AddMonoidAlgebra ℤ ℕ)) 0)
          (Shifted.shift (RingBicat.one (AddMonoidAlgebra ℤ ℕ)) 0)
          (DirectSum.of (fun s : ℤ => (Shifted.translate
            (Shifted.shift (RingBicat.one (AddMonoidAlgebra ℤ ℕ)) 0) s ⟶
              Shifted.shift (RingBicat.one (AddMonoidAlgebra ℤ ℕ)) 0)) n η) =
        RingBicat.cell (AddMonoidAlgebra.single n 1) := by
  refine ⟨⟨RingBicat.cell (AddMonoidAlgebra.single n 1), ?_⟩, Shifted.enrichedHom_of _ _ _ _⟩
  have h := AddMonoidAlgebra.single_mem_gradeBy (Nat.castAddMonoidHom ℤ) n (1 : ℤ)
  have e : ((Nat.castAddMonoidHom ℤ) n : ℤ) = 0 + n - 0 := by simp
  exact e ▸ h

end PolyEnrichedHom

section FlagEnrichedHom

attribute [local instance] dualNumberGrading

/-- The enriched endomorphisms of the 1-morphism `H` of the one-object bicategory of the
cohomology ring `H = ℤ[ε] / (ε²)` of the projective line are the ring `H` itself: the element
`ε`, of degree `2`, is the image of a 2-morphism in the summand of `2`, from `H{2}` to `H`. -/
theorem flag_enrichedHom_eps :
    ∃ η : Shifted.translate (Shifted.shift (RingBicat.one (DualNumber ℤ)) 0) 2 ⟶
        Shifted.shift (RingBicat.one (DualNumber ℤ)) 0,
      Shifted.enrichedHom (Shifted.shift (RingBicat.one (DualNumber ℤ)) 0)
          (Shifted.shift (RingBicat.one (DualNumber ℤ)) 0)
          (DirectSum.of (fun s : ℤ => (Shifted.translate
            (Shifted.shift (RingBicat.one (DualNumber ℤ)) 0) s ⟶
              Shifted.shift (RingBicat.one (DualNumber ℤ)) 0)) 2 η) =
        RingBicat.cell DualNumber.eps :=
  ⟨⟨RingBicat.cell DualNumber.eps, eps_mem_dualNumberGrade⟩, Shifted.enrichedHom_of _ _ _ _⟩

end FlagEnrichedHom

section TranslationClosure

variable {B : Type u} [Bicategory.{w, v} B] [∀ a b : B, Preadditive (a ⟶ b)] [Grading B]

/-- The inclusion of `Shifted B` into the translation closure of `B`, whose 2-morphisms from
`f{t}` to `g{t'}` are all the 2-morphisms from `f` to `g`, does nothing on objects and on
1-morphisms. -/
theorem toTranslated_obj_and_map {a b : Shifted B} (x : a ⟶ b) :
    ((Shifted.toTranslated B).obj a).as = a.as ∧
      (Shifted.toTranslated B).map x = Translated.shift x.hom x.shift :=
  ⟨rfl, rfl⟩

/-- The inclusion of `Shifted B` into the translation closure is injective on 2-morphisms. -/
theorem toTranslated_map₂_injective {a b : Shifted B} (x y : a ⟶ b) :
    Function.Injective fun η : x ⟶ y => (Shifted.toTranslated B).map₂ η :=
  Shifted.toTranslated_map₂_injective x y

/-- The 2-morphisms of `Shifted B` are the 2-morphisms of degree zero of the translation
closure of `B`. -/
theorem toTranslated_map₂_mem_deg_zero_iff {a b : Shifted B} (x y : a ⟶ b)
    (θ : Translated.shift x.hom x.shift ⟶ Translated.shift y.hom y.shift) :
    θ ∈ (Translated.grading (B := B)).deg (Translated.shift x.hom x.shift)
        (Translated.shift y.hom y.shift) 0 ↔
      ∃ η : x ⟶ y, (Shifted.toTranslated B).map₂ η = θ :=
  Shifted.toTranslated_map₂_mem_iff x y θ

/-- The 2-morphisms of degree `s` of the translation closure from `x` to `y` are the
2-morphisms from the translate `x{s}` to `y` in `Shifted B`: the graded group of 2-morphisms
of the translation closure is the enriched hom of `Shifted B`. -/
theorem translated_mem_deg_iff {a b : Shifted B} (x y : a ⟶ b) (s : ℤ)
    (θ : Translated.shift x.hom x.shift ⟶ Translated.shift y.hom y.shift) :
    θ ∈ (Translated.grading (B := B)).deg (Translated.shift x.hom x.shift)
        (Translated.shift y.hom y.shift) s ↔
      ∃ η : Shifted.translate x s ⟶ y, η.1 = θ :=
  Shifted.mem_translated_deg_iff x y s θ

/-- In the translation closure every shifted 1-morphism `x` is isomorphic to each of its
translates `x{s}`, by an isomorphism of degree `s` whose inverse has degree `-s`: the identity
2-morphism of `B`.  In `Shifted B` itself the two need not be isomorphic. -/
theorem translated_iso_translate {a b : Shifted B} (x : a ⟶ b) (s : ℤ) :
    ∃ e : Translated.shift x.hom x.shift ≅ Translated.shift x.hom (x.shift + s),
      e.hom ∈ (Translated.grading (B := B)).deg _ _ s ∧
        e.inv ∈ (Translated.grading (B := B)).deg _ _ (-s) :=
  Shifted.exists_iso_toTranslated_translate x s

end TranslationClosure

section Bimodules

variable {R : Type u} [CommRing R] {σ : Type*} [SetLike σ R] [AddSubgroupClass σ R]
  (𝒜 : ℤ → σ) [GradedRing 𝒜]

/-- For a graded commutative ring `R` write `R{t}` for `R` with the part of degree `n - t` of
`R` in degree `n`, a graded bimodule over `R`.  The maps of bimodules from `R{t}` to `R{t'}`
that preserve the degree are the 2-morphisms from the 1-morphism shifted by `t` to the
1-morphism shifted by `t'` of the one-object bicategory of `R`: a linear map `φ` from `R` to
`R`, which multiplies by `φ 1`, preserves the degree exactly when `φ 1` is such a
2-morphism. -/
theorem gradedRing_shift_hom₂_iff (t t' : ℤ) (φ : R →ₗ[R] R) :
    letI := gradingOfGradedRing 𝒜
    (∀ (n : ℤ) (m : R), m ∈ 𝒜 (n - t) → φ m ∈ 𝒜 (n - t')) ↔
      ∃ η : Shifted.shift (RingBicat.one R) t ⟶ Shifted.shift (RingBicat.one R) t',
        η.1 = RingBicat.cell (φ 1) := by
  rw [GradedRing.forall_mem_sub_iff_apply_one_mem 𝒜 t t' φ]
  refine ⟨fun h => ⟨⟨RingBicat.cell (φ 1), h⟩, rfl⟩, fun ⟨η, h⟩ => ?_⟩
  have h2 := η.2
  rw [h] at h2
  exact h2

/-- In the bicategory of the shifted copies `R{n}` of a graded commutative ring `R`, with all
maps of bimodules as 2-morphisms, the formal shift of `R{m}` by `t` is isomorphic to `R{m + t}`
without shift: for graded bimodules the formal shifts are the shifts of the grading. -/
theorem shiftBicat_shift_iso (m t : ℤ) :
    letI := shiftGradingOfGradedRing 𝒜
    Nonempty (Shifted.shift (ShiftBicat.mor R 0 m) t ≅
      Shifted.shift (ShiftBicat.mor R 0 (m + t)) 0) := by
  obtain ⟨e, he, -⟩ := shiftGradingOfGradedRing_translation 𝒜 m (m + t)
  exact (@Shifted.nonempty_iso_shift_iff _ _ _ (shiftGradingOfGradedRing 𝒜) _ _ _ _ _ _).2
    ⟨e, (show m + t - m = t - 0 by ring) ▸ he⟩

end Bimodules

section KacMoody

/-- The grading of the 2-category `U` of Khovanov and Lauda for `sl₂` over the rational
numbers, with the integers as weights, the simple root `2`, the identity as simple coroot and
the bubble parameters `1`. -/
@[instance_reducible]
noncomputable def kacMoodySl2Grading :
    Grading (KacMoody.U ℚ (fun _ : Unit => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) (fun _ _ => 0)
      (fun _ _ => 1)) :=
  KacMoody.U.grading ℚ (fun _ : Unit => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) (fun _ _ => 0)
    (fun _ _ => 1) KacMoody.Sanity.sl2Datum (fun _ _ => rfl) (fun _ => rfl)
    (fun i j hij => absurd (Subsingleton.elim i j) hij)

attribute [local instance] kacMoodySl2Grading

/-- In the 2-category `U` of Khovanov and Lauda for `sl₂` over the rational numbers, the dot on
`E 1_{-1}`, a generating 2-morphism of degree `2`, is a 2-morphism from `E 1_{-1}{t}` to
`E 1_{-1}{t'}` of the bicategory of shifted 1-morphisms exactly when `t - t' = 2`. -/
theorem kacMoody_sl2_dot_shift_iff (t t' : ℤ) :
    (∃ η : Shifted.shift (KacMoody.U.E ℚ (fun _ : Unit => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ)
          (fun _ _ => 0) (fun _ _ => 1) () (-1) (-1 + 2) rfl) t ⟶
        Shifted.shift (KacMoody.U.E ℚ (fun _ : Unit => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ)
          (fun _ _ => 0) (fun _ _ => 1) () (-1) (-1 + 2) rfl) t',
      η.1 = KacMoody.U.dot ℚ (fun _ : Unit => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ)
        (fun _ _ => 0) (fun _ _ => 1) () (-1)) ↔ t - t' = 2 := by
  constructor
  · rintro ⟨η, hη⟩
    have h := η.2
    rw [hη] at h
    exact (KacMoody.Sanity.U_dot_mem_deg_iff (t - t')).1 h
  · intro h
    exact ⟨⟨_, (KacMoody.Sanity.U_dot_mem_deg_iff (t - t')).2 h⟩, rfl⟩

/-- In the 2-category `U` of Khovanov and Lauda for `sl₂` over the rational numbers, the
1-morphisms `E 1_{-1}{t}` and `E 1_{-1}{t'}` have the dot as a 2-morphism between them for
`t = t' + 2` only: so the dot is not a 2-endomorphism of `E 1_{-1}{t}`. -/
theorem kacMoody_sl2_dot_not_end (t : ℤ) :
    ¬∃ η : Shifted.shift (KacMoody.U.E ℚ (fun _ : Unit => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ)
          (fun _ _ => 0) (fun _ _ => 1) () (-1) (-1 + 2) rfl) t ⟶
        Shifted.shift (KacMoody.U.E ℚ (fun _ : Unit => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ)
          (fun _ _ => 0) (fun _ _ => 1) () (-1) (-1 + 2) rfl) t,
      η.1 = KacMoody.U.dot ℚ (fun _ : Unit => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ)
        (fun _ _ => 0) (fun _ _ => 1) () (-1) := fun h => by
  have h2 := (kacMoody_sl2_dot_shift_iff t t).1 h
  omega

end KacMoody

section FormalSums

open Limits

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

variable {B : Type u} [Bicategory.{w, v} B] [∀ a b : B, Preadditive (a ⟶ b)] [Grading B]

/-- When `B` is graded over a commutative ring `k`, so that each homogeneous part is a
`k`-submodule and whiskering commutes with scalars, the shifted 2-category is `k`-linear: its
categories of 1-morphisms are `k`-linear with the scalars of `B`, and whiskering on either side
commutes with them. -/
theorem shifted_exists_linear {k : Type*} [CommRing k] [∀ a b : B, Linear k (a ⟶ b)]
    (hdeg : ∀ {a b : B} {f g : a ⟶ b} {n : ℤ} (r : k) {x : f ⟶ g},
      x ∈ Grading.deg f g n → r • x ∈ Grading.deg f g n)
    (hl : ∀ {a b c : B} (f : a ⟶ b) {g g' : b ⟶ c} (r : k) (η : g ⟶ g'),
      f ◁ (r • η) = r • f ◁ η)
    (hr : ∀ {a b c : B} {f f' : a ⟶ b} (r : k) (η : f ⟶ f') (g : b ⟶ c),
      (r • η) ▷ g = r • η ▷ g) :
    ∃ _ : ∀ a b : Shifted B, Linear k (a ⟶ b),
      (∀ {a b : Shifted B} {f g : a ⟶ b} (r : k) (η : f ⟶ g), (r • η).1 = r • η.1) ∧
      (∀ {a b c : Shifted B} (f : a ⟶ b) {g g' : b ⟶ c} (r : k) (η : g ⟶ g'),
        f ◁ (r • η) = r • f ◁ η) ∧
      ∀ {a b c : Shifted B} {f f' : a ⟶ b} (r : k) (η : f ⟶ f') (g : b ⟶ c),
        (r • η) ▷ g = r • η ▷ g :=
  ⟨fun a b => Shifted.homLinear hdeg a b, fun _ _ => rfl,
    fun f _ _ r η => Shifted.whiskerLeft_smul hdeg hl f r η,
    fun r η g => Shifted.smul_whiskerRight hdeg hr r η g⟩

/-- The first component of `Shifted.bicategory` is the bicategory structure of `Shifted B`, and
the second is that of `FormalSums (Shifted B)`. -/
theorem shifted_bicategory_eq :
    (Shifted.bicategory B).1 = Shifted.instBicategory B ∧
      (Shifted.bicategory B).2.1 = Shifted.instBicategoryFormalSums B :=
  ⟨rfl, rfl⟩

/-- The translation by `s` of `Shifted.bicategory` takes `f{t}` to `f{t + s}`, keeps the
underlying 2-morphisms of `B` and respects their addition. -/
theorem shifted_bicategory_translation (a b : Shifted B) (s : ℤ) (f : a.as ⟶ b.as) (t : ℤ)
    {x y : a ⟶ b} (η θ : x ⟶ y) :
    (((Shifted.bicategory B).2.2 a b).2.2.1 s).obj (Shifted.Hom.mk f t) =
        Shifted.Hom.mk f (t + s) ∧
      ((((Shifted.bicategory B).2.2 a b).2.2.1 s).map (η + θ)).1 = η.1 + θ.1 :=
  ⟨rfl, rfl⟩

/-- The translation by `s` of `Shifted.bicategory` on formal direct sums translates every
summand and keeps the entries of the matrices. -/
theorem shifted_bicategory_translation_sums (a b : Shifted B) (s : ℤ)
    {F G : Mat_ (Shifted.Hom a b)} (φ : F ⟶ G) (i : F.ι) (j : G.ι) :
    ((((Shifted.bicategory B).2.2 a b).2.2.2 s).obj F).X i =
        Shifted.Hom.mk (F.X i).hom ((F.X i).shift + s) ∧
      (((((Shifted.bicategory B).2.2 a b).2.2.2 s).map φ) i j).1 = (φ i j).1 :=
  ⟨rfl, rfl⟩

/-- The addition of 2-morphisms in `Shifted.bicategory` is that of `B`, entry by entry for the
formal direct sums. -/
theorem shifted_bicategory_add (a b : Shifted B) {x y : a ⟶ b} (η θ : x ⟶ y)
    {F G : Mat_ (Shifted.Hom a b)} (φ ψ : F ⟶ G) (i : F.ι) (j : G.ι) :
    (((((Shifted.bicategory B).2.2 a b).1.homGroup x y).add η θ : x ⟶ y)).1 = η.1 + θ.1 ∧
      (((((Shifted.bicategory B).2.2 a b).2.1.homGroup F G).add φ ψ : F ⟶ G) i j).1 =
        (φ i j).1 + (ψ i j).1 :=
  ⟨rfl, rfl⟩

/-- The categories of 1-morphisms of the second component are the categories of formal direct
sums over the categories of 1-morphisms of the first: the tests on `Mat_ (a ⟶ b)` above are
tests on the second component. -/
theorem formalSums_hom_eq (a b : FormalSums (Shifted B)) : (a ⟶ b) = Mat_ (a.as ⟶ b.as) :=
  rfl

/-- A 1-morphism of the second component is a finite family of shifted 1-morphisms, and every
finite family of shifted 1-morphisms is one. -/
theorem formalSums_exists_hom {a b : FormalSums (Shifted B)} {n : ℕ}
    (X : Fin n → (a.as ⟶ b.as)) : ∃ (F : a ⟶ b) (e : F.ι ≃ Fin n), ∀ i, F.X i = X (e i) :=
  ⟨⟨Fin n, X⟩, Equiv.refl _, fun _ => rfl⟩

/-- The entries of a 2-morphism between two formal direct sums are 2-morphisms of `B` between
the summands that preserve the degree: the entry from `f{t}` to `g{t'}` has degree
`t - t'`. -/
theorem formalSums_hom₂_val_mem {a b : FormalSums (Shifted B)} {F G : a ⟶ b} (φ : F ⟶ G)
    (i : F.ι) (j : G.ι) :
    (φ i j).1 ∈ Grading.deg (F.X i).hom (G.X j).hom ((F.X i).shift - (G.X j).shift) :=
  (φ i j).2

/-- Every matrix of 2-morphisms of `B` between the summands, the entry from `f{t}` to `g{t'}`
of degree `t - t'`, is a 2-morphism between the two formal direct sums, in exactly one way. -/
theorem formalSums_hom₂_existsUnique {a b : FormalSums (Shifted B)} {F G : a ⟶ b}
    (θ : ∀ (i : F.ι) (j : G.ι), (F.X i).hom ⟶ (G.X j).hom)
    (hθ : ∀ i j, θ i j ∈ Grading.deg (F.X i).hom (G.X j).hom ((F.X i).shift - (G.X j).shift)) :
    ∃! φ : F ⟶ G, ∀ i j, (φ i j).1 = θ i j :=
  ⟨fun i j => ⟨θ i j, hθ i j⟩, fun _ _ => rfl, fun φ h => by
    funext i j
    exact Subtype.ext (h i j)⟩

/-- Vertical composition of 2-morphisms between formal direct sums is the matrix product. -/
theorem formalSums_comp₂_val {a b : FormalSums (Shifted B)} {F G H : a ⟶ b} (φ : F ⟶ G)
    (ψ : G ⟶ H) (i : F.ι) (k : H.ι) : ((φ ≫ ψ) i k).1 = ∑ j, (φ i j).1 ≫ (ψ j k).1 := by
  have h : (φ ≫ ψ) i k = ∑ j, φ i j ≫ ψ j k := Mat_.comp_apply φ ψ i k
  rw [h]
  exact AddSubmonoidClass.coe_finsetSum _ _

/-- The identity 1-morphism of the second component is the formal direct sum with the one
summand `𝟙{0}`. -/
theorem formalSums_id_eq (a : FormalSums (Shifted B)) :
    (𝟙 a : a ⟶ a) = Shifted.oneSum (Shifted.Hom.mk (𝟙 a.as.as) 0) :=
  rfl

/-- The composite of two formal direct sums is indexed by the pairs of indices, and its summands
are the composites of the summands: the composite of `f{s}` and `g{t}` is `(f ≫ g){s + t}`. -/
theorem formalSums_comp_eq {a b c : FormalSums (Shifted B)} (F : a ⟶ b) (G : b ⟶ c) :
    F ≫ G = ⟨F.ι × G.ι, fun p => Shifted.Hom.mk ((F.X p.1).hom ≫ (G.X p.2).hom)
      ((F.X p.1).shift + (G.X p.2).shift)⟩ :=
  rfl

/-- Whiskering on the left by a formal direct sum `F`: the entries between equal indices of
`F` are the whiskered entries, by the summand of `F`, and the other entries are zero. -/
theorem formalSums_whiskerLeft_apply {a b c : FormalSums (Shifted B)} (F : a ⟶ b) {G H : b ⟶ c}
    (ψ : G ⟶ H) (i i' : F.ι) (j : G.ι) (k : H.ι) :
    ((F ◁ ψ) (i, j) (i, k)).1 = (F.X i).hom ◁ (ψ j k).1 ∧
      (i ≠ i' → (F ◁ ψ) (i, j) (i', k) = 0) := by
  refine ⟨?_, fun h => ?_⟩
  · show (hcomp₂B ((𝟙 F : F ⟶ F) i i) (ψ j k)).1 = _
    rw [Mat_.id_apply_self, hcomp₂_id_whiskerLeft]
    rfl
  · show hcomp₂B ((𝟙 F : F ⟶ F) i i') (ψ j k) = 0
    rw [Mat_.id_apply_of_ne _ _ _ h, hcomp₂_zero_left]

/-- Whiskering on the right by a formal direct sum `H`: the entries between equal indices of
`H` are the whiskered entries, by the summand of `H`, and the other entries are zero. -/
theorem formalSums_whiskerRight_apply {a b c : FormalSums (Shifted B)} {F G : a ⟶ b}
    (φ : F ⟶ G) (H : b ⟶ c) (i : F.ι) (j : G.ι) (k k' : H.ι) :
    ((φ ▷ H) (i, k) (j, k)).1 = (φ i j).1 ▷ (H.X k).hom ∧
      (k ≠ k' → (φ ▷ H) (i, k) (j, k') = 0) := by
  refine ⟨?_, fun h => ?_⟩
  · show (hcomp₂B (φ i j) ((𝟙 H : H ⟶ H) k k)).1 = _
    rw [Mat_.id_apply_self, hcomp₂_whiskerRight_id]
    rfl
  · show hcomp₂B (φ i j) ((𝟙 H : H ⟶ H) k k') = 0
    rw [Mat_.id_apply_of_ne _ _ _ h, hcomp₂_zero_right]

/-- The associativity constraint of formal direct sums has the associativity constraints of
`B` on the summands as its entries between equal triples of indices. -/
theorem formalSums_associator_apply {a b c d : FormalSums (Shifted B)} (F : a ⟶ b) (G : b ⟶ c)
    (H : c ⟶ d) (i : F.ι) (j : G.ι) (k : H.ι) :
    ((α_ F G H).hom ((i, j), k) (i, (j, k))).1 =
      (α_ (F.X i).hom (G.X j).hom (H.X k).hom).hom := by
  show (hcomp₂B (hcomp₂B ((𝟙 F : F ⟶ F) i i) ((𝟙 G : G ⟶ G) j j)) ((𝟙 H : H ⟶ H) k k) ≫
    (α_ _ _ _).hom).1 = _
  rw [Mat_.id_apply_self, Mat_.id_apply_self, Mat_.id_apply_self, hcomp₂_idB, hcomp₂_idB,
    Category.id_comp]
  rfl

/-- The unit constraints of formal direct sums have the unit constraints of `B` on the summands
as their entries between equal indices. -/
theorem formalSums_unitors_apply {a b : FormalSums (Shifted B)} (F : a ⟶ b) (i : F.ι) :
    ((λ_ F).hom (PUnit.unit, i) i).1 = (λ_ (F.X i).hom).hom ∧
      ((ρ_ F).hom (i, PUnit.unit) i).1 = (ρ_ (F.X i).hom).hom := by
  refine ⟨?_, ?_⟩
  · show ((λ_ _).hom ≫ (𝟙 F : F ⟶ F) i i).1 = _
    rw [Mat_.id_apply_self, Category.comp_id]
    rfl
  · show ((ρ_ _).hom ≫ (𝟙 F : F ⟶ F) i i).1 = _
    rw [Mat_.id_apply_self, Category.comp_id]
    rfl

/-- The categories of 1-morphisms of the second component have a zero object and finite direct
sums; those of the first in general have neither. -/
theorem formalSums_hasZeroObject (a b : FormalSums (Shifted B)) :
    HasZeroObject (a ⟶ b) ∧ HasFiniteBiproducts (a ⟶ b) :=
  ⟨hasZeroObject_of_hasFiniteBiproducts _, inferInstance⟩

/-- The formal direct sum without summands is a zero object of the category of 1-morphisms of
the second component. -/
theorem formalSums_isZero_empty (a b : FormalSums (Shifted B)) :
    IsZero (⟨PEmpty, fun x => x.elim⟩ : a ⟶ b) := by
  rw [IsZero.iff_id_eq_zero]
  funext i
  exact i.elim

/-- Every 1-morphism of the second component is the direct sum, in its category of
1-morphisms, of its summands, each taken as a formal direct sum with one summand. -/
theorem formalSums_nonempty_iso_biproduct {a b : FormalSums (Shifted B)} (F : a ⟶ b) :
    Nonempty (F ≅ ⨁ fun i : F.ι => Shifted.oneSum (F.X i)) :=
  ⟨Mat_.isoBiproductEmbedding F⟩

/-- Composition of 1-morphisms of the second component distributes over direct sums, in each
variable. -/
theorem formalSums_comp_biprod {a b c : FormalSums (Shifted B)} (F F' : a ⟶ b) (G G' : b ⟶ c) :
    Nonempty ((F ⊞ F') ≫ G ≅ (F ≫ G) ⊞ (F' ≫ G)) ∧
      Nonempty (F ≫ (G ⊞ G') ≅ (F ≫ G) ⊞ (F ≫ G')) := by
  have h := locallyPreadditive_iff_additive.1
    (inferInstance : LocallyPreadditive (FormalSums (Shifted B)))
  have h₁ := h.2 a G
  have h₂ := h.1 F c
  have h₃ := preservesBinaryBiproducts_of_preservesBiproducts (postcomp a G)
  have h₄ := preservesBinaryBiproducts_of_preservesBiproducts (precomp c F)
  exact ⟨⟨(postcomp a G).mapBiprod F F'⟩, ⟨(precomp c F).mapBiprod G G'⟩⟩

/-- The composite of two formal direct sums with one summand is, up to isomorphism, the formal
direct sum with the one summand that is the composite of the two summands. -/
theorem formalSums_oneSum_comp {a b c : FormalSums (Shifted B)} (f : a.as ⟶ b.as)
    (g : b.as ⟶ c.as) :
    Nonempty (Shifted.oneSum f ≫ Shifted.oneSum g ≅ Shifted.oneSum (f ≫ g)) := by
  refine ⟨⟨fun _ _ => 𝟙 (f ≫ g), fun _ _ => 𝟙 (f ≫ g), ?_, ?_⟩⟩
  · funext x y
    show ∑ _z : PUnit, 𝟙 (f ≫ g) ≫ 𝟙 (f ≫ g) = _
    rw [Fintype.sum_unique, Category.id_comp]
    obtain ⟨⟨⟩, ⟨⟩⟩ := x
    obtain ⟨⟨⟩, ⟨⟩⟩ := y
    exact (Mat_.id_apply_self (Shifted.oneSum f ≫ Shifted.oneSum g)
      (PUnit.unit, PUnit.unit)).symm
  · funext x y
    show ∑ _z : PUnit × PUnit, 𝟙 (f ≫ g) ≫ 𝟙 (f ≫ g) = _
    rw [Fintype.sum_prod_type, Fintype.sum_unique, Fintype.sum_unique, Category.id_comp]
    exact (matOf_id_apply (f ≫ g) x y).symm

/-- Two shifted 1-morphisms are isomorphic as formal direct sums with one summand exactly when
they are isomorphic in `Shifted B`: the first component is a full sub-2-category of the
second. -/
theorem formalSums_oneSum_nonempty_iso_iff {a b : FormalSums (Shifted B)} (f g : a.as ⟶ b.as) :
    Nonempty (Shifted.oneSum f ≅ Shifted.oneSum g) ↔ Nonempty (f ≅ g) :=
  ⟨fun ⟨e⟩ => ⟨(Mat_.embedding (a.as ⟶ b.as)).preimageIso e⟩,
    fun ⟨e⟩ => ⟨(Mat_.embedding (a.as ⟶ b.as)).mapIso e⟩⟩

/-- The shifted 1-morphisms from `a` to `b` are, with the same 2-morphisms, the formal direct
sums with one summand: these form the image on objects of a fully faithful functor from the
category of 1-morphisms of the first component to that of the second. -/
theorem formalSums_exists_functor_oneSum (a b : FormalSums (Shifted B)) :
    ∃ F : (a.as ⟶ b.as) ⥤ (a ⟶ b), F.Full ∧ F.Faithful ∧ ∀ f, F.obj f = Shifted.oneSum f :=
  ⟨Mat_.embedding (a.as ⟶ b.as), (inferInstance : (Mat_.embedding (a.as ⟶ b.as)).Full),
    (inferInstance : (Mat_.embedding (a.as ⟶ b.as)).Faithful), fun _ => rfl⟩

/-- Composing a formal direct sum with the identity shifted by `s` shifts each of its summands
by `s`, up to isomorphism: this is the grading shift of the second component. -/
theorem formalSums_comp_idShift {a b : FormalSums (Shifted B)} (F : a ⟶ b) (s : ℤ) (i : F.ι) :
    Nonempty ((F ≫ Shifted.oneSum (Shifted.idShift b.as s)).X (i, PUnit.unit) ≅
      Shifted.translate (F.X i) s) :=
  ⟨Shifted.compIdShift (F.X i) s⟩

end FormalSums

section PolyFormalSums

attribute [local instance] polyGrading

/-- In the second component for the polynomial ring, the row with the entries `X` and `X²` is
a 2-morphism from the formal direct sum `1{1} ⊕ 1{2}` to the formal direct sum with the one
summand `1{0}`. -/
theorem poly_formalSums_exists_row :
    ∃ φ : (⟨Bool, fun i => Shifted.shift (RingBicat.one (AddMonoidAlgebra ℤ ℕ))
          (if i then 2 else 1)⟩ :
        FormalSums.of (Shifted.mk (RingBicat.star (AddMonoidAlgebra ℤ ℕ))) ⟶
          FormalSums.of (Shifted.mk (RingBicat.star _))) ⟶
        Shifted.oneSum (Shifted.shift (RingBicat.one (AddMonoidAlgebra ℤ ℕ)) 0),
      (φ false PUnit.unit).1 = RingBicat.cell (AddMonoidAlgebra.single 1 1) ∧
        (φ true PUnit.unit).1 = RingBicat.cell (AddMonoidAlgebra.single 2 1) := by
  refine ⟨fun i _ => ⟨RingBicat.cell (AddMonoidAlgebra.single (if i then 2 else 1) 1), ?_⟩,
    rfl, rfl⟩
  cases i
  · exact AddMonoidAlgebra.single_mem_gradeBy (Nat.castAddMonoidHom ℤ) 1 1
  · exact AddMonoidAlgebra.single_mem_gradeBy (Nat.castAddMonoidHom ℤ) 2 1

/-- In the second component for the polynomial ring, there is no nonzero 2-morphism from a
formal direct sum of copies of `1{0}` to the formal direct sum with the one summand `1{1}`: its
entries would be polynomials of degree `-1`. -/
theorem poly_formalSums_eq_zero (n : ℕ)
    (φ : (⟨Fin n, fun _ => Shifted.shift (RingBicat.one (AddMonoidAlgebra ℤ ℕ)) 0⟩ :
        FormalSums.of (Shifted.mk (RingBicat.star (AddMonoidAlgebra ℤ ℕ))) ⟶
          FormalSums.of (Shifted.mk (RingBicat.star _))) ⟶
      Shifted.oneSum (Shifted.shift (RingBicat.one (AddMonoidAlgebra ℤ ℕ)) 1)) : φ = 0 := by
  funext i j
  exact poly_shift_eq_zero 0 1 (by decide) (φ i j)

/-- In the second component for the polynomial ring, any two 2-morphisms from the formal direct
sum with the one summand `1{t}` to the formal direct sum with the one summand `1{t'}` are equal
when `t < t'`: their entry is a polynomial of the negative degree `t - t'`. -/
theorem poly_formalSums_oneSum_hom_eq (t t' : ℤ) (h : t < t')
    (φ ψ : (Shifted.oneSum (Shifted.shift (RingBicat.one (AddMonoidAlgebra ℤ ℕ)) t) :
        FormalSums.of (Shifted.mk (RingBicat.star (AddMonoidAlgebra ℤ ℕ))) ⟶
          FormalSums.of (Shifted.mk (RingBicat.star _))) ⟶
      Shifted.oneSum (Shifted.shift (RingBicat.one (AddMonoidAlgebra ℤ ℕ)) t')) : φ = ψ := by
  funext i j
  exact (poly_shift_eq_zero t t' h (φ i j)).trans (poly_shift_eq_zero t t' h (ψ i j)).symm

/-- In the second component for the polynomial ring, the formal direct sums with the one
summand `1{t}` are pairwise not isomorphic. -/
theorem poly_formalSums_isEmpty_iso (t t' : ℤ) (h : t ≠ t') :
    IsEmpty ((Shifted.oneSum (Shifted.shift (RingBicat.one (AddMonoidAlgebra ℤ ℕ)) t) :
        FormalSums.of (Shifted.mk (RingBicat.star (AddMonoidAlgebra ℤ ℕ))) ⟶
          FormalSums.of (Shifted.mk (RingBicat.star _))) ≅
      Shifted.oneSum (Shifted.shift (RingBicat.one (AddMonoidAlgebra ℤ ℕ)) t')) :=
  ⟨fun e => (poly_shift_isEmpty_iso t t' h).false
    ((formalSums_oneSum_nonempty_iso_iff _ _).1 ⟨e⟩).some⟩

end PolyFormalSums

section Adjunction

variable {B : Type u} [Bicategory.{w, v} B] [∀ a b : B, Preadditive (a ⟶ b)] [Grading B]

/-- Adjoints up to shift: the shifted 1-morphism `g{t}` is a right adjoint of `f{s}` in the
bicategory of shifted 1-morphisms exactly when `g` is a right adjoint of `f` in `B` by an
adjunction whose unit has degree `-(s + t)` and whose counit has degree `s + t`.  So a unit of
degree `n` and a counit of degree `-n` make `g{-n - s}` a right adjoint of `f{s}`. -/
theorem shift_nonempty_adjunction_iff {a b : B} (f : a ⟶ b) (g : b ⟶ a) (s t : ℤ) :
    Nonempty (Adjunction (Shifted.shift f s) (Shifted.shift g t)) ↔
      ∃ adj : Adjunction f g, adj.unit ∈ Grading.deg (𝟙 a) (f ≫ g) (-(s + t)) ∧
        adj.counit ∈ Grading.deg (g ≫ f) (𝟙 b) (s + t) :=
  Shifted.nonempty_adjunction_shift_iff

end Adjunction

section PolyAdjunction

attribute [local instance] polyGrading

/-- In the one-object bicategory of the polynomial ring, the 1-morphism shifted by `t` is a right
adjoint of the 1-morphism shifted by `s` exactly when `s + t = 0`: the unit and the counit are
polynomials of the degrees `-(s + t)` and `s + t` whose product is `1`. -/
theorem poly_shift_adjunction_iff (s t : ℤ) :
    Nonempty (Adjunction (Shifted.shift (RingBicat.one (AddMonoidAlgebra ℤ ℕ)) s)
      (Shifted.shift (RingBicat.one (AddMonoidAlgebra ℤ ℕ)) t)) ↔ s + t = 0 := by
  refine ⟨fun ⟨adj⟩ => ?_, fun h => ⟨Shifted.adjunction (n := 0) (Adjunction.id (RingBicat.star _))
    (Grading.rightUnitor_inv_mem _) (Grading.rightUnitor_hom_mem _) h⟩⟩
  by_contra hne
  have h0 : leftZigzag adj.unit adj.counit = 0 := by
    rw [leftZigzag, bicategoricalComp]
    rcases lt_or_gt_of_ne hne with h | h
    · rw [show _ ◁ adj.counit = 0 from Subtype.ext (RingBicat.eq_zero_of_mem_polyGrading_deg
        (n := t + s - 0) (by omega) _ adj.counit.2), Limits.comp_zero, Limits.comp_zero]
    · rw [show adj.unit ▷ _ = 0 from Subtype.ext (RingBicat.eq_zero_of_mem_polyGrading_deg
        (n := 0 - (s + t)) (by omega) _ adj.unit.2), Limits.zero_comp]
  have h1 : (0 : AddMonoidAlgebra ℤ ℕ) = 1 * 1 :=
    congrArg Subtype.val (h0.symm.trans adj.left_triangle)
  exact zero_ne_one (h1.trans (one_mul 1))

end PolyAdjunction

section KacMoodyAdjunction

attribute [local instance] kacMoodySl2Grading

/-- Almost biadjointness in the 2-category `U` of Khovanov and Lauda for `sl₂` over the
rational numbers: for all integers `n` and `s`, the shifted 1-morphism `F 1_{n+2}{-n - 1 - s}`
is a right adjoint of `E 1_n{s}` in the bicategory of shifted 1-morphisms.  The cup and the cap
have the degrees `1 + n` and `-(1 + n)`, which the shift of `F` absorbs. -/
theorem kacMoody_sl2_shift_E_adjunction (n s : ℤ) :
    Nonempty (Adjunction
      (Shifted.shift (KacMoody.U.E ℚ (fun _ : Unit => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ)
        (fun _ _ => 0) (fun _ _ => 1) () n (n + 2) rfl) s)
      (Shifted.shift (KacMoody.U.F ℚ (fun _ : Unit => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ)
        (fun _ _ => 0) (fun _ _ => 1) () (n + 2) n (add_sub_cancel_right n 2)) (-n - 1 - s))) := by
  refine ⟨Shifted.adjunction (n := 1 + n) (KacMoody.Sanity.U_adjunction ℚ
    (fun _ : Unit => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) (fun _ _ => 0) (fun _ _ => 1) () n)
    (Grading.mem_of_eq ?_ (KacMoody.Sanity.U_unit_mem_deg ℚ (fun _ : Unit => (2 : ℤ))
      (fun _ => AddMonoidHom.id ℤ) (fun _ _ => 0) (fun _ _ => 1) KacMoody.Sanity.sl2Datum
      (fun _ _ => rfl) (fun _ => rfl) (fun i j hij => absurd (Subsingleton.elim i j) hij) () n))
    (Grading.mem_of_eq ?_ (KacMoody.Sanity.U_counit_mem_deg ℚ (fun _ : Unit => (2 : ℤ))
      (fun _ => AddMonoidHom.id ℤ) (fun _ _ => 0) (fun _ _ => 1) KacMoody.Sanity.sl2Datum
      (fun _ _ => rfl) (fun _ => rfl) (fun i j hij => absurd (Subsingleton.elim i j) hij) ()
      (n + 2))) (by ring)⟩
  · simp [KacMoody.Sanity.sl2Datum]
  · simp [KacMoody.Sanity.sl2Datum]
    ring

/-- The other adjunction of the almost biadjoint pair: for all integers `n` and `s`, the
shifted 1-morphism `F 1_{n+2}{n + 1 - s}` is a left adjoint of `E 1_n{s}` in the bicategory of
shifted 1-morphisms of `U` for `sl₂`.  The two adjoints of `E 1_n{s}` differ by the shift
`2 (n + 1)`. -/
theorem kacMoody_sl2_shift_F_adjunction (n s : ℤ) :
    Nonempty (Adjunction
      (Shifted.shift (KacMoody.U.F ℚ (fun _ : Unit => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ)
        (fun _ _ => 0) (fun _ _ => 1) () (n + 2) n (add_sub_cancel_right n 2)) (n + 1 - s))
      (Shifted.shift (KacMoody.U.E ℚ (fun _ : Unit => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ)
        (fun _ _ => 0) (fun _ _ => 1) () n (n + 2) rfl) s)) := by
  refine ⟨Shifted.adjunction (n := -(1 + n)) (KacMoody.Sanity.U_adjunction' ℚ
    (fun _ : Unit => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) (fun _ _ => 0) (fun _ _ => 1) () n)
    (Grading.mem_of_eq ?_ (KacMoody.Sanity.U_lunit_mem_deg ℚ (fun _ : Unit => (2 : ℤ))
      (fun _ => AddMonoidHom.id ℤ) (fun _ _ => 0) (fun _ _ => 1) KacMoody.Sanity.sl2Datum
      (fun _ _ => rfl) (fun _ => rfl) (fun i j hij => absurd (Subsingleton.elim i j) hij) ()
      (n + 2)))
    (Grading.mem_of_eq ?_ (KacMoody.Sanity.U_lcounit_mem_deg ℚ (fun _ : Unit => (2 : ℤ))
      (fun _ => AddMonoidHom.id ℤ) (fun _ _ => 0) (fun _ _ => 1) KacMoody.Sanity.sl2Datum
      (fun _ _ => rfl) (fun _ => rfl) (fun i j hij => absurd (Subsingleton.elim i j) hij) () n))
    (by ring)⟩
  · simp [KacMoody.Sanity.sl2Datum]
    ring
  · simp [KacMoody.Sanity.sl2Datum]

end KacMoodyAdjunction

end CategoryTheory.Bicategory
