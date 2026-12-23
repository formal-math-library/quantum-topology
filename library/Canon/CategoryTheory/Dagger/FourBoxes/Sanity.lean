import Canon.CategoryTheory.Dagger.FourBoxes
import Canon.CategoryTheory.Dagger.Pivotal.Sanity
import Canon.Lemmas.CategoryTheory.Dagger.GradedLinesPivotal

/-!
# Tests for the four boxes of a morphism

The wires of the four boxes, the laws of rotating and mirroring (mirroring twice gives the box
back, rotating and mirroring commute, rotating twice gives the box back up to the pivotal
structure), the boxes of identities and composites, the boxes of a scalar in the dagger pivotal
category of graded lines, and candidates that are none of the four boxes.
-/

namespace CategoryTheory.FourBoxesSanity

open MonoidalCategory PivotalCategory

universe v u

section Laws

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [DaggerCategory C]
  [LeftRigidCategory C] [PivotalCategory C] [IsDaggerPivotal C] {A B D : C}

/-- The source's list: the four boxes of `f` are `f`, `f*`, `f†` and `f†*`; the last one is
stated here as the adjoint mate of the adjoint, so rotating and mirroring may be done in either
order. -/
theorem fourBoxes_eq_mk (f : A ⟶ B) :
    fourBoxes f false false = Arrow.mk f ∧ fourBoxes f true false = Arrow.mk (ᘁf) ∧
      fourBoxes f false true = Arrow.mk f† ∧ fourBoxes f true true = Arrow.mk (ᘁ(f†)) :=
  ⟨rfl, rfl, rfl, congrArg Arrow.mk (DaggerPivotalSanity.dagger_leftAdjointMate_agreement f)⟩

/-- The input wires of the four boxes of `f : A ⟶ B` are `A`, `B*`, `B` and `A*`. -/
theorem fourBoxes_left (f : A ⟶ B) :
    (fourBoxes f false false).left = A ∧ (fourBoxes f true false).left = (ᘁB) ∧
      (fourBoxes f false true).left = B ∧ (fourBoxes f true true).left = (ᘁA) :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- The output wires of the four boxes of `f : A ⟶ B` are `B`, `A*`, `A` and `B*`. -/
theorem fourBoxes_right (f : A ⟶ B) :
    (fourBoxes f false false).right = B ∧ (fourBoxes f true false).right = (ᘁA) ∧
      (fourBoxes f false true).right = A ∧ (fourBoxes f true true).right = (ᘁB) :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Mirroring is an involution on the four boxes: the mirror image of a box of `f` is the box
of `f` with the opposite mirror flag, and mirroring twice gives the box back. -/
theorem fourBoxes_mirror (f : A ⟶ B) (r m m' : Bool) :
    fourBoxes (fourBoxes f r m).hom false m' = fourBoxes f r (xor m m') := by
  cases r <;> cases m <;> cases m'
  · rfl
  · rfl
  · rfl
  · exact congrArg Arrow.mk (DaggerCategory.dagger_dagger f)
  · rfl
  · rfl
  · rfl
  · exact congrArg Arrow.mk (DaggerCategory.dagger_dagger (ᘁf))

/-- Rotating and mirroring commute: the rotated box of a box of `f` that is not rotated is the
box of `f` with the same mirror flag and rotated. -/
theorem fourBoxes_rotate (f : A ⟶ B) (m : Bool) :
    fourBoxes (fourBoxes f false m).hom true false = fourBoxes f true m := by
  cases m
  · rfl
  · exact congrArg Arrow.mk (DaggerPivotalSanity.dagger_leftAdjointMate_agreement f).symm

/-- Rotating twice, a full turn, gives the box of `f` back up to the pivotal structure: the
arrow is `A** ≅ A ⟶ B ≅ B**`. -/
theorem fourBoxes_rotate_rotate (f : A ⟶ B) :
    fourBoxes (fourBoxes f true false).hom true false =
      Arrow.mk ((pivot A).inv ≫ f ≫ (pivot B).hom) := by
  refine congrArg Arrow.mk ?_
  change (ᘁ(ᘁf)) = (pivot A).inv ≫ f ≫ (pivot B).hom
  rw [pivot_naturality, Iso.inv_hom_id_assoc]

/-- A full turn of the box of `f` is isomorphic to the box of `f`, as an arrow. -/
theorem nonempty_iso_fourBoxes_rotate_rotate (f : A ⟶ B) :
    Nonempty (fourBoxes f false false ≅ fourBoxes (fourBoxes f true false).hom true false) :=
  ⟨Arrow.isoMk (pivot A) (pivot B) (pivot_naturality f).symm⟩

/-- The boxes of an identity are identities. -/
theorem fourBoxes_id (A : C) (m : Bool) :
    fourBoxes (𝟙 A) false m = Arrow.mk (𝟙 A) ∧ fourBoxes (𝟙 A) true m = Arrow.mk (𝟙 (ᘁA)) := by
  cases m
  · exact ⟨rfl, congrArg Arrow.mk leftAdjointMate_id⟩
  · refine ⟨congrArg Arrow.mk (DaggerCategory.dagger_id A), congrArg Arrow.mk ?_⟩
    rw [leftAdjointMate_id, DaggerCategory.dagger_id]

/-- Rotating and mirroring reverse the order of a composite, and doing both keeps it. -/
theorem fourBoxes_comp (f : A ⟶ B) (g : B ⟶ D) :
    fourBoxes (f ≫ g) true false = Arrow.mk ((ᘁg) ≫ (ᘁf)) ∧
      fourBoxes (f ≫ g) false true = Arrow.mk (g† ≫ f†) ∧
      fourBoxes (f ≫ g) true true = Arrow.mk ((ᘁf)† ≫ (ᘁg)†) := by
  refine ⟨congrArg Arrow.mk comp_leftAdjointMate, congrArg Arrow.mk
    (DaggerCategory.dagger_comp f g), congrArg Arrow.mk ?_⟩
  rw [comp_leftAdjointMate, DaggerCategory.dagger_comp]

/-- The mirror image of a unitary box is its inverse. -/
theorem fourBoxes_mirrored_of_isUnitary (f : A ⟶ B) [IsUnitary f] :
    f ≫ (fourBoxes f false true).hom = 𝟙 A ∧ (fourBoxes f false true).hom ≫ f = 𝟙 B :=
  ⟨IsUnitary.hom_dagger_id (f := f), IsUnitary.dagger_hom_id (f := f)⟩

end Laws

section GradedLines

open RibbonBalancedSanity

variable {G : Type} [AddCommGroup G]

/-- In graded lines the box of a scalar `z` from degree `a` to degree `b` goes from degree `a`
to degree `b` and has scalar `z`. -/
theorem fourBoxes_ln (X Y : Ln G) (f : X ⟶ Y) :
    (fourBoxes f false false).left.as = X.as ∧ (fourBoxes f false false).right.as = Y.as ∧
      RibbonBalancedSanity.v (fourBoxes f false false).hom = RibbonBalancedSanity.v f :=
  ⟨rfl, rfl, rfl⟩

/-- In graded lines the rotated box of a scalar `z` from degree `a` to degree `b` goes from
degree `-b` to degree `-a` and has scalar `z`. -/
theorem fourBoxes_ln_rotated (X Y : Ln G) (f : X ⟶ Y) :
    (fourBoxes f true false).left.as = -Y.as ∧ (fourBoxes f true false).right.as = -X.as ∧
      RibbonBalancedSanity.v (fourBoxes f true false).hom = RibbonBalancedSanity.v f :=
  ⟨rfl, rfl, v_leftAdjointMate f⟩

/-- In graded lines the mirrored box of a scalar `z` from degree `a` to degree `b` goes from
degree `b` to degree `a` and has the conjugate scalar. -/
theorem fourBoxes_ln_mirrored (X Y : Ln G) (f : X ⟶ Y) :
    (fourBoxes f false true).left.as = Y.as ∧ (fourBoxes f false true).right.as = X.as ∧
      RibbonBalancedSanity.v (fourBoxes f false true).hom = star (RibbonBalancedSanity.v f) :=
  ⟨rfl, rfl, rfl⟩

/-- In graded lines the rotated and mirrored box of a scalar `z` from degree `a` to degree `b`
goes from degree `-a` to degree `-b` and has the conjugate scalar. -/
theorem fourBoxes_ln_rotated_mirrored (X Y : Ln G) (f : X ⟶ Y) :
    (fourBoxes f true true).left.as = -X.as ∧ (fourBoxes f true true).right.as = -Y.as ∧
      RibbonBalancedSanity.v (fourBoxes f true true).hom = star (RibbonBalancedSanity.v f) :=
  ⟨rfl, rfl, congrArg star (v_leftAdjointMate f)⟩

/-- The four boxes of the scalar `i` on the line of degree `1` are four different arrows: the
rotated ones are on the line of degree `-1`, the mirrored ones have scalar `-i`. -/
theorem fourBoxes_ln_injective (r m r' m' : Bool)
    (h : fourBoxes (ofEq rfl Complex.I : (⟨1⟩ : Ln ℤ) ⟶ ⟨1⟩) r m =
      fourBoxes (ofEq rfl Complex.I : (⟨1⟩ : Ln ℤ) ⟶ ⟨1⟩) r' m') :
    r = r' ∧ m = m' := by
  have hI : star Complex.I ≠ Complex.I := by
    rw [Complex.star_def, Complex.conj_I]
    intro h0
    have := congrArg Complex.im h0
    norm_num at this
  have key1 : ∀ r m : Bool, (fourBoxes (ofEq rfl Complex.I : (⟨1⟩ : Ln ℤ) ⟶ ⟨1⟩) r m).left.as =
      if r then -1 else 1 := by
    intro r m
    cases r <;> cases m <;> rfl
  have key2 : ∀ r m : Bool, RibbonBalancedSanity.v
      (fourBoxes (ofEq rfl Complex.I : (⟨1⟩ : Ln ℤ) ⟶ ⟨1⟩) r m).hom =
      if m then star Complex.I else Complex.I := by
    intro r m
    cases r <;> cases m
    · rfl
    · rfl
    · exact v_leftAdjointMate _
    · exact congrArg star (v_leftAdjointMate _)
  have h1 : (if r then (-1 : ℤ) else 1) = if r' then -1 else 1 := by
    rw [← key1 r m, ← key1 r' m', h]
  have h2 : (if m then star Complex.I else Complex.I) =
      if m' then star Complex.I else Complex.I := by
    rw [← key2 r m, ← key2 r' m', h]
  constructor
  · cases r <;> cases r' <;> first | rfl | exact absurd h1 (by norm_num)
  · cases m <;> cases m' <;> first | rfl | exact absurd h2 hI | exact absurd h2.symm hI

/-- Non-example: the mirror image stands for the adjoint, not for the inverse. The inverse
`1 / 2` of the scalar `2` on the line of degree `1` is none of the four boxes of `2`. -/
theorem fourBoxes_ln_ne_inv (r m : Bool) :
    fourBoxes (ofEq rfl 2 : (⟨1⟩ : Ln ℤ) ⟶ ⟨1⟩) r m ≠
      Arrow.mk (ofEq rfl 2⁻¹ : (⟨1⟩ : Ln ℤ) ⟶ ⟨1⟩) := by
  intro h
  have h2 := congrArg (fun a : Arrow (Ln ℤ) => RibbonBalancedSanity.v a.hom) h
  have e1 := fourBoxes_ln ⟨1⟩ ⟨1⟩ (ofEq rfl 2 : (⟨1⟩ : Ln ℤ) ⟶ ⟨1⟩)
  have e2 := fourBoxes_ln_rotated ⟨1⟩ ⟨1⟩ (ofEq rfl 2 : (⟨1⟩ : Ln ℤ) ⟶ ⟨1⟩)
  have e3 := fourBoxes_ln_mirrored ⟨1⟩ ⟨1⟩ (ofEq rfl 2 : (⟨1⟩ : Ln ℤ) ⟶ ⟨1⟩)
  have e4 := fourBoxes_ln_rotated_mirrored ⟨1⟩ ⟨1⟩ (ofEq rfl 2 : (⟨1⟩ : Ln ℤ) ⟶ ⟨1⟩)
  rw [v_ofEq] at e1 e2 e3 e4
  have hs : star (2 : ℂ) = 2 := by simp
  have h3 : RibbonBalancedSanity.v
      (fourBoxes (ofEq rfl 2 : (⟨1⟩ : Ln ℤ) ⟶ ⟨1⟩) r m).hom = 2⁻¹ := h2
  cases r <;> cases m <;> simp only [e1.2.2, e2.2.2, e3.2.2, e4.2.2, hs] at h3 <;>
    norm_num at h3

end GradedLines

section GradedLinesWithCups

open DaggerPivotalSanity

attribute [local instance] isDaggerPivotal_pTwo

/-- A second model, graded lines whose cups have scalar `2 ^ a` in degree `a`, a dagger pivotal
category by `isDaggerPivotal_pTwo`: the rotated box of a scalar `z` is again `z`, the cup and
the cap cancelling, and both mirrored boxes have the conjugate scalar. -/
theorem fourBoxes_gl_pTwo (X Y : GL pTwo) (f : X ⟶ Y) (r m : Bool) :
    GL.v (fourBoxes f r m).hom = if m then star (GL.v f) else GL.v f := by
  obtain ⟨a⟩ := X
  obtain ⟨b⟩ := Y
  obtain rfl : a = b := GL.v_eq f
  have h2 : ((2 : ℂ) ^ a) ≠ 0 := zpow_ne_zero a two_ne_zero
  have hm : GL.v (ᘁf) = GL.v f := by
    rw [GL.v_leftAdjointMate, GL.v_coev, GL.v_ev, pTwo_r]
    field_simp
  cases r <;> cases m
  · rfl
  · rfl
  · exact hm
  · exact congrArg star hm

/-- In that model the rotated boxes of a scalar on the line of degree `a` are on the line of
degree `-a`. -/
theorem fourBoxes_gl_pTwo_left (X Y : GL pTwo) (f : X ⟶ Y) (m : Bool) :
    (fourBoxes f false m).left.as = X.as ∧ (fourBoxes f true m).left.as = -X.as := by
  have h := GL.v_eq f
  cases m
  · exact ⟨rfl, congrArg Neg.neg h.symm⟩
  · exact ⟨h.symm, rfl⟩

end GradedLinesWithCups

end CategoryTheory.FourBoxesSanity
