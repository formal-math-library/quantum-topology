import Canon.CobordismLow.DimensionOne
import Canon.CobordismProgram.HalfDualizable
import Canon.HigherCat.HoMonoidal.Sanity
import Canon.Lemmas.CobordismLow.DimensionOne.BarArrows
import Canon.Lemmas.CobordismLow.DimensionOne.OrderedMonoid
import Canon.Lemmas.CobordismProgram.HalfDualizable.Delooping
import Canon.Lemmas.CobordismProgram.HalfDualizable.Endomorphism
import Canon.Lemmas.CobordismProgram.HalfDualizable.IsoInvariance
import Canon.Lemmas.CobordismProgram.HalfDualizable.MaxPlusComponents
import Canon.Lemmas.CobordismProgram.HalfDualizable.OddLine
import Canon.Lemmas.CobordismProgram.HalfDualizable.OneSidedPairing
import Canon.Lemmas.CobordismProgram.HalfDualizable.OrderedInvariance
import Canon.Lemmas.CobordismProgram.HalfDualizable.OrderedNerveComplete
import Canon.Lemmas.CobordismProgram.HalfDualizable.Parallel
import Canon.Lemmas.CobordismProgram.HalfDualizable.SelfAdjoint
import Canon.Lemmas.CobordismProgram.HalfDualizable.Structure
import Canon.Lemmas.CobordismProgram.HalfDualizable.Target
import Canon.Lemmas.CobordismProgram.HalfDualizable.TwoObjectsSegal
import Canon.Lemmas.CobordismProgram.LineTarget
import Canon.Lemmas.CobordismProgram.MonotoneSquareHo
import Canon.Lemmas.CobordismProgram.TwoObjectsLevels
import Canon.Lemmas.CobordismProgram.TwoObjectsMapSpace
import Canon.Lemmas.CobordismProgram.TwoObjectsObjects
import Canon.Lemmas.HigherCat.AdjunctionUnit
import Canon.Lemmas.HigherCat.GammaMonoidComplete
import Canon.Lemmas.HigherCat.HoCatMonoid

/-!
# Tests for half dualizable objects

The two test targets are the symmetric monoidal 2-categories with the two objects `1` and `Z`,
truth values as 1-morphisms and 2-morphisms in one direction only
(`Canon.Lemmas.CobordismProgram.MonotoneSquare`).  In both `Z` is its own dual and the mate of
every 1-morphism `1 ⟶ Z ⊗ Z` is an identity.  With the 2-morphisms going upwards the evaluation
has a right adjoint and `Z` is half dualizable; with the 2-morphisms going downwards it has only
a left adjoint, and `Z` is dualizable but not half dualizable.

* The vertices of the space of half dualizable objects are the half dualizable objects.
* Example: `Z` in the first target; non-example: `Z` in the second, dualizable all the same.
* In the first target `Z ⟶ 1` is left adjoint to `1 ⟶ Z`, in the second it is left adjoint to
  nothing.
* A half dualizable object is dualizable in the homotopy category; half dualizability says that
  some right adjoint of the evaluation has invertible endomorphism under the duality, and also
  that some coevaluation is right adjoint to some evaluation.
* Half is less than fully: in the first target the evaluation of `Z` has no left adjoint.
* A unit and a counit are not enough: among graded lines there are two 2-morphisms from every
  line to itself and a unit and a counit for all pairs of degrees, and the line of degree `1` in
  `ℕ` is not left adjoint to that of degree `0`.
* In the bar construction of a symmetric monoidal Segal space an arrow is right adjoint to another
  exactly when the two objects are duals: so a unit with a counit for each triangle identity is
  enough, right adjoints are unique up to isomorphism, and in an ordered monoid exactly the
  arrows of units have one, for example not the arrow of `1` in the natural numbers.
* A right adjoint of the evaluation is not enough: in the max-plus target the three-point space is
  not half dualizable, as the endomorphism of that adjoint is not invertible.
* In any 2-uple simplicial space the arrows between two labels are those between the objects
  with these labels, and over a Segal space both Segal conditions hold; the spaces of objects
  are weakly equivalent to the discrete space of the two labels.
* In targets given by ordered hom-sets a class is right adjoint to a class exactly when the two
  inequalities of an adjunction hold; right adjoints are unique, and that of an isomorphism is
  its inverse.
* The identity of an object of any 2-uple simplicial space is right adjoint to itself, and among
  lines graded by any monoid the right adjoint of a degree is its inverse.
* An invertible evaluation in an ordered target makes the object half dualizable, whereas the
  coevaluation of the same pairing is right adjoint to it only in dimension one; the odd line,
  exchanged with itself by a sign, is half dualizable and has no pairing of that kind.
* The two labels being all objects, the full sub-(∞,2)-category on them is the whole target; two
  labels of one object stay two objects.
* In targets given by ordered hom-sets, such as the max-plus target with its space of objects
  that is not discrete, the half dualizable part is a union of path components.
* In the discrete 2-category of a commutative monoid the half dualizable objects are the
  invertible elements: every integer, and no natural number but zero.
* A map into the space of objects lands in the half dualizable part exactly when it does so on
  vertices.
* The chosen symmetric monoidal structure does not matter: in every target the condition reads the
  same in every structure induced by the `Γ`-object, as right adjoints may be conjugated by
  isomorphisms of their ends.
-/

namespace CobordismProgram.HalfDualizableSanity

open CategoryTheory Simplicial Opposite MonoidalCategory HigherCat HigherCat.monotoneSquareHo
open HigherCat.NUpleSimplicialSpace (truncation objMap)

/-- The vertices of the space of half dualizable objects are the half dualizable objects. -/
theorem mem_halfDualizableCore_vertex_iff {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}
    (hC : IsSymmetricMonoidalComplete C) (x : (C.obj (1 : ℕ)).Obj) :
    x ∈ (halfDualizableCore hC).obj (op ⦋0⦌) ↔ IsHalfDualizable hC x := by
  constructor
  · intro h
    have h' := h (𝟙 _)
    rwa [op_id, CategoryTheory.Functor.map_id] at h'
  · intro h v
    obtain rfl : v = 𝟙 _ := Subsingleton.elim _ _
    rwa [op_id, CategoryTheory.Functor.map_id]

/-- A half dualizable object is dualizable in the truncation. -/
theorem isDualizable_of_isHalfDualizable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}
    (hC : IsSymmetricMonoidalComplete C) {x : (C.obj (1 : ℕ)).Obj} (h : IsHalfDualizable hC x) :
    CobordismLow.IsDualizable (C := C ⋙ truncation 1 1) (isSymmetricMonoidal_truncationOne hC.1)
      (toTruncObj (C.obj (1 : ℕ)) x) := by
  let _ := (hoSymmMonoidal (isSymmetricMonoidal_truncationOne hC.1)).1
  let _ := (hoSymmMonoidal (isSymmetricMonoidal_truncationOne hC.1)).2
  obtain ⟨y, P, -, -⟩ := h
  exact ⟨{ rightDual := y, exact := P }⟩

/-- A map into the space of objects lands in the half dualizable part exactly when all its values
at vertices are half dualizable. -/
theorem range_le_halfDualizableCore_iff {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}
    (hC : IsSymmetricMonoidalComplete C) {K : SSet.{0}} (f : K ⟶ (C.obj (1 : ℕ)).core) :
    SSet.Subcomplex.range f ≤ halfDualizableCore hC ↔
      ∀ v : K _⦋0⦌, IsHalfDualizable hC (f.app (op ⦋0⦌) v) := by
  constructor
  · intro h v
    exact (mem_halfDualizableCore_vertex_iff hC _).1 (h _ ⟨v, rfl⟩)
  · rintro h Δ _ ⟨s, rfl⟩ v
    have h' := h (K.map v.op s)
    rwa [NatTrans.naturality_apply] at h'

/-- The source's clause (2): an object is half dualizable exactly when, for some dual, a
coevaluation is right adjoint to an evaluation, the two not necessarily paired by the triangle
identities. -/
theorem isHalfDualizable_iff_coev_rightAdjoint {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}
    (hC : IsSymmetricMonoidalComplete C) (x : (C.obj (1 : ℕ)).Obj) :
    letI := (hoSymmMonoidal (isSymmetricMonoidal_truncationOne hC.1)).1
    letI := (hoSymmMonoidal (isSymmetricMonoidal_truncationOne hC.1)).2
    let x' : hoCat ((C ⋙ truncation 1 1).obj (1 : ℕ)) :=
      hoCat.mk (toTruncObj (C.obj (1 : ℕ)) x)
    IsHalfDualizable hC x ↔
      ∃ (y : hoCat ((C ⋙ truncation 1 1).obj (1 : ℕ))) (p q : ExactPairing x' y),
        IsRightAdjointHom (C.obj (1 : ℕ)) ((β_ x' y).hom ≫ p.evaluation') q.coevaluation' :=
  isHalfDualizable_iff_coevaluation hC x

/-- The form with the endomorphism under the duality: an object is half dualizable exactly when,
for some dual, the evaluation has a right adjoint `f` such that the endomorphism of the object
corresponding to `f` is invertible. -/
theorem isHalfDualizable_iff_rightAdjoint_isIso {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}
    (hC : IsSymmetricMonoidalComplete C) (x : (C.obj (1 : ℕ)).Obj) :
    letI := (hoSymmMonoidal (isSymmetricMonoidal_truncationOne hC.1)).1
    letI := (hoSymmMonoidal (isSymmetricMonoidal_truncationOne hC.1)).2
    let x' : hoCat ((C ⋙ truncation 1 1).obj (1 : ℕ)) :=
      hoCat.mk (toTruncObj (C.obj (1 : ℕ)) x)
    IsHalfDualizable hC x ↔
      ∃ (y : hoCat ((C ⋙ truncation 1 1).obj (1 : ℕ))) (_ : ExactPairing x' y)
        (f : 𝟙_ _ ⟶ x' ⊗ y),
        IsRightAdjointHom (C.obj (1 : ℕ)) ((β_ x' y).hom ≫ ε_ x' y) f ∧
          IsIso ((λ_ x').inv ≫ (tensorRightHomEquiv (𝟙_ _) x' y x').symm f) :=
  isHalfDualizable_iff_mate hC x

/-! ### The symmetric monoidal structure -/

/-- **The choice is harmless.** In every symmetric monoidal complete 2-fold Segal space half
dualizability is the condition read in any symmetric monoidal structure that the `Γ`-object induces
on the homotopy category. -/
theorem isHalfDualizable_iff_induced {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}
    (hC : IsSymmetricMonoidalComplete C)
    [MonoidalCategory (hoCat ((C ⋙ truncation 1 1).obj (1 : ℕ)))]
    [SymmetricCategory (hoCat ((C ⋙ truncation 1 1).obj (1 : ℕ)))]
    (h : Nonempty (InducedComparisons (C ⋙ truncation 1 1))) (x : (C.obj (1 : ℕ)).Obj) :
    let x' : hoCat ((C ⋙ truncation 1 1).obj (1 : ℕ)) := hoCat.mk (toTruncObj (C.obj (1 : ℕ)) x)
    IsHalfDualizable hC x ↔
      ∃ (y : hoCat ((C ⋙ truncation 1 1).obj (1 : ℕ))) (p : ExactPairing x' y) (S : x' ≅ x'),
        IsRightAdjointHom (C.obj (1 : ℕ)) ((β_ x' y).hom ≫ p.evaluation')
          (p.coevaluation' ≫ S.hom ▷ y) :=
  CobordismProgram.isHalfDualizable_iff_induced hC h x

/-- **The choice is harmless.** If conjugating by isomorphisms of the ends takes right adjoints to
right adjoints (the hypothesis `hinv`, verified below for targets with ordered hom-sets), half
dualizability is the condition read in any symmetric monoidal structure induced by the
`Γ`-object. -/
theorem isHalfDualizable_iff_inducedComparisons {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}
    (hC : IsSymmetricMonoidalComplete C)
    (hinv : ∀ {a b a' b' : hoCat ((C ⋙ truncation 1 1).obj (1 : ℕ))} (i : a' ≅ a) (j : b ≅ b')
      {f : a ⟶ b} {g : b ⟶ a}, IsRightAdjointHom (C.obj (1 : ℕ)) f g →
      IsRightAdjointHom (C.obj (1 : ℕ)) (i.hom ≫ f ≫ j.hom) (j.inv ≫ g ≫ i.inv))
    [MonoidalCategory (hoCat ((C ⋙ truncation 1 1).obj (1 : ℕ)))]
    [SymmetricCategory (hoCat ((C ⋙ truncation 1 1).obj (1 : ℕ)))]
    (h : Nonempty (InducedComparisons (C ⋙ truncation 1 1))) (x : (C.obj (1 : ℕ)).Obj) :
    let x' : hoCat ((C ⋙ truncation 1 1).obj (1 : ℕ)) := hoCat.mk (toTruncObj (C.obj (1 : ℕ)) x)
    IsHalfDualizable hC x ↔
      ∃ (y : hoCat ((C ⋙ truncation 1 1).obj (1 : ℕ))) (p : ExactPairing x' y) (S : x' ≅ x'),
        IsRightAdjointHom (C.obj (1 : ℕ)) ((β_ x' y).hom ≫ p.evaluation')
          (p.coevaluation' ≫ S.hom ▷ y) :=
  isHalfDualizable_iff_of_inducedComparisons hC hinv h x

/-- In every target given by categories with ordered hom-sets, the max-plus target and the graded
lines among them, half dualizability is the condition read in any induced structure. -/
theorem isHalfDualizable_iff_inducedComparisons_ordered
    {G : SegalGamma ⥤ HalfDualizableTarget.OrderedCat}
    (hC : IsSymmetricMonoidalComplete (G ⋙ HalfDualizableTarget.orderedNerve))
    [MonoidalCategory
      (hoCat (((G ⋙ HalfDualizableTarget.orderedNerve) ⋙ truncation 1 1).obj (1 : ℕ)))]
    [SymmetricCategory
      (hoCat (((G ⋙ HalfDualizableTarget.orderedNerve) ⋙ truncation 1 1).obj (1 : ℕ)))]
    (h : Nonempty (InducedComparisons ((G ⋙ HalfDualizableTarget.orderedNerve) ⋙ truncation 1 1)))
    (x : ((G ⋙ HalfDualizableTarget.orderedNerve).obj (1 : ℕ)).Obj) :
    let x' : hoCat (((G ⋙ HalfDualizableTarget.orderedNerve) ⋙ truncation 1 1).obj (1 : ℕ)) :=
      hoCat.mk (toTruncObj _ x)
    IsHalfDualizable hC x ↔
      ∃ (y : hoCat (((G ⋙ HalfDualizableTarget.orderedNerve) ⋙ truncation 1 1).obj (1 : ℕ)))
        (p : ExactPairing x' y) (S : x' ≅ x'),
        IsRightAdjointHom _ ((β_ x' y).hom ≫ p.evaluation') (p.coevaluation' ≫ S.hom ▷ y) :=
  isHalfDualizable_iff_inducedComparisons hC
    (fun {_ _ _ _} i j {_ _} hfg =>
      HalfDualizableTarget.isRightAdjointHom_conj_iso (G.obj (1 : ℕ)) i j hfg) h x

/-! ### The targets -/

/-- The object of the truncation with a given truth value. -/
theorem truth_toTruncObj {up : Bool} (z : Bool) :
    truth (toTruncObj (target up) (object up z)) = z := by
  cases up <;> cases z <;> decide

variable {up : Bool}

/-! ### The sub-(∞,2)-category on the two objects -/

/-- The mapping spaces are those of the surrounding 2-uple simplicial space: the arrows with the
labels `i` and `j` at their ends are the fibre over that pair of labels, and in every degree `b`
of the second direction this fibre is the space of arrows from `x i` to `x j`, by the map that
keeps the arrow and its two paths. -/
theorem isPullback_twoObjectsHom (X : NUpleSimplicialSpace.{0} 2) (x : Fin 2 → X.Obj)
    (i j : Fin 2) (b : SimplexCategory) :
    IsPullback (twoObjectsHom X x i j b) (hoPullback.snd _ _) (twoObjectsLabels X x b)
        (labelPair i j) ∧
      twoObjectsHom X x i j b ≫ ((twoObjectsFst X x).app (op ⦋1⦌)).app (op b) =
        hoPullback.fst _ _ ∧
      ∀ {b' : SimplexCategory} (θ : b' ⟶ b),
        twoObjectsHom X x i j b ≫ ((twoObjects X x) _⦋1⦌).map θ.op =
          (X.homSpace (x i) (x j)).map (Quiver.Hom.op fun _ : Fin 1 => θ) ≫
            twoObjectsHom X x i j b' := by
  refine ⟨CobordismProgram.isPullback_twoObjectsHom X x i j b, ?_,
    fun θ => CobordismProgram.twoObjectsHom_naturality X x i j θ⟩
  rw [twoObjectsFst_app_app]
  exact (hoPullback.map_fst _ _ _ _ _).trans (Category.comp_id _)

/-- Over a 2-uple Segal space the sub-(∞,2)-category satisfies the Segal condition in both
directions. -/
theorem isSegalSpace_twoObjects (X : NUpleSimplicialSpace.{0} 2) (hX : IsNUpleSegal X)
    (x : Fin 2 → X.Obj) :
    (∀ a, IsSegalSpace ((twoObjects X x).obj a)) ∧
      ∀ b, IsSegalSpace ((twoObjects X x).flip.obj b) :=
  ⟨isSegalSpace_twoObjects_obj hX x, isSegalSpace_twoObjects_flip_obj hX x⟩

/-- In any 2-uple simplicial space the objects of the sub-(∞,2)-category are the two labels, with
no loops: at every level with first index `0` forgetting the point and the path is a weak
equivalence onto the discrete space of labels. -/
theorem isWeakEquivalence_twoObjects_labels (X : NUpleSimplicialSpace.{0} 2) (x : Fin 2 → X.Obj)
    (b : SimplexCategory) : IsWeakEquivalence (twoObjectsLabel X x b) :=
  CobordismProgram.isWeakEquivalence_twoObjects_labels X x b

/-- The levels of a target are its double nerve. -/
noncomputable def pairLevelsIso (up : Bool) : pairLevels (target up) ≅ monotoneSquareNerve up :=
  NatIso.ofComponents (fun _ => NatIso.ofComponents (fun _ => Iso.refl _)
    (fun _ => rfl)) (fun _ => rfl)

/-- When the two labels are different they are all the objects, and the sub-(∞,2)-category on
them is the target. -/
theorem isIso_twoObjectsFst_target (x : Fin 2 → (truncTarget up).Obj)
    (h₀ : truth (x 0) = false) (h₁ : truth (x 1) = true) :
    IsIso (twoObjectsFst (target up) fun p => ofTruncObj (target up) (x p)) := by
  refine isIso_twoObjectsFst _ _ (fun k => hasConstantPaths_discrete _) fun k => ?_
  have : ∀ d, IsIso (((labelPoints (target up) fun p => ofTruncObj (target up) (x p)).app k).app
      d) := fun d => by
    refine (isIso_iff_bijective _).2 ⟨fun i j hij => ?_, fun c => ?_⟩
    · have hv := congrArg (fun z : MonoidChain (monotoneSquares up 0 (k.unop 0).len) 1 =>
        (z.1 0 1).1.val 0 0 0 0) hij
      revert hv
      exact (show ∀ i j : Fin 2, truth (x i) = truth (x j) → i = j by
        intro i j hv
        fin_cases i <;> fin_cases j <;> simp_all) i j
    · let z := ((show MonoidChain (monotoneSquares up 0 (k.unop 0).len) 1 from c).1 0 1)
      refine ⟨(if z.1.val 0 0 0 0 then 1 else 0 : Fin 2), ?_⟩
      refine MonoidChain.ext_one (M := monotoneSquares up 0 (k.unop 0).len)
        (monotoneSquares.ext_of_zero ?_)
      change truth (x (if z.1.val 0 0 0 0 then 1 else 0)) = z.1.val 0 0 0 0
      cases z.1.val 0 0 0 0 <;> simp [h₀, h₁]
  exact NatIso.isIso_of_isIso_app _

/-- An arrow between two labels, without the labels, is the arrow. -/
theorem square_labelledArrow (x : Fin 2 → (truncTarget up).Obj) (i j : Fin 2)
    (f : ((truncTarget up).homSpace (x i) (x j)).Obj) (a b : Fin 2) :
    (monotoneSquareNerve.square ((((twoObjectsFst (target up) _ ≫ (pairLevelsIso up).hom).app
      (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) (labelledArrow (target up) x i j f))).val a b 0 0 =
        (arrowSquare f).val a b 0 0 :=
  congrArg (fun c : MonoidChain (monotoneSquares up 1 0) 1 => (c.1 0 1).1.val a b 0 0)
    (twoObjectsFst_labelledArrow (target up) x i j f)

/-- With the 2-morphisms going upwards the arrow from `Z` to the unit is left adjoint to the
one back. -/
theorem isRightAdjointArrow {a b : (truncTarget true).Obj} (ha : truth a = false)
    (hb : truth b = true) (f : ((truncTarget true).homSpace a b).Obj)
    (g : ((truncTarget true).homSpace b a).Obj) :
    IsRightAdjointArrow (target true) f g := by
  have := isIso_twoObjectsFst_target (up := true) ![a, b] ha hb
  have key : ∀ (i j : Fin 2) (x y : Bool) (l : ((truncTarget true).homSpace (![a, b] i)
      (![a, b] j)).Obj), truth (![a, b] i) = x → truth (![a, b] j) = y → x ≠ y →
      ((((pairLevelsIso true).inv ≫ inv (twoObjectsFst (target true) fun p =>
        ofTruncObj (target true) (![a, b] p))).app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌)
          (monotoneSquareNerve.chainPoint true (ZeroLineChain.alternating 1 x y false)) =
        labelledArrow (target true) ![a, b] i j l := by
    intro i j x y l hi hj hne
    apply ((isIso_iff_bijective ((((twoObjectsFst (target true) _ ≫
      (pairLevelsIso true).hom).app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌))).1 inferInstance).1
    simp only [← NatTrans.comp_app_apply, ← NatTrans.comp_app, Category.assoc,
      IsIso.inv_hom_id_assoc, Iso.inv_hom_id]
    refine monotoneSquareNerve.ext_val fun p q u v => ?_
    obtain rfl : u = 0 := Fin.fin_one_eq_zero u
    obtain rfl : v = 0 := Fin.fin_one_eq_zero v
    refine Eq.trans ?_ (square_labelledArrow ![a, b] i j l p q).symm
    have e := arrowSquare_eq_false l (by cases x <;> cases y <;> simp_all)
    obtain ⟨e₀, e₁⟩ := arrowSquare_ends l
    fin_cases p <;> fin_cases q
    · refine Eq.trans ?_ (e₀.trans hi).symm
      cases x <;> cases y <;> rfl
    · refine Eq.trans ?_ e.symm
      cases x <;> cases y <;> rfl
    · refine Eq.trans ?_ (((arrowSquare l).symm₁ 1 0 0 0).trans e).symm
      cases x <;> cases y <;> rfl
    · refine Eq.trans ?_ (e₁.trans hj).symm
      cases x <;> cases y <;> rfl
  have h := CobordismLow.DualLink.isAdjointPair_map ((pairLevelsIso true).inv ≫ inv (twoObjectsFst
    (target true) fun p => ofTruncObj (target true) (![a, b] p)))
    monotoneSquareNerve.isAdjointPair
  rw [key 0 1 false true f ha hb (by decide), key 1 0 true false g hb ha (by decide)] at h
  exact h

/-- With the 2-morphisms going downwards no arrow from `Z` to the unit has a right adjoint. -/
theorem not_isRightAdjointArrow {a b : (truncTarget false).Obj} (ha : truth a = false)
    (hb : truth b = true) (f : ((truncTarget false).homSpace a b).Obj)
    (g : ((truncTarget false).homSpace b a).Obj) :
    ¬ IsRightAdjointArrow (target false) f g := fun h => by
  refine monotoneSquareNerve.not_isAdjointPair ?_ ?_
    (CobordismLow.DualLink.isAdjointPair_map
      (twoObjectsFst (target false) _ ≫ (pairLevelsIso false).hom) h)
  · exact (square_labelledArrow ![a, b] 0 1 f 0 0).trans ((arrowSquare_ends f).1.trans ha)
  · exact (square_labelledArrow ![a, b] 0 1 f 1 1).trans ((arrowSquare_ends f).2.trans hb)

/-- The side matters: with the 2-morphisms going upwards no arrow from the unit to `Z` has a
right adjoint. -/
theorem not_isRightAdjointArrow_up {a b : (truncTarget true).Obj} (ha : truth a = true)
    (hb : truth b = false) (f : ((truncTarget true).homSpace a b).Obj)
    (g : ((truncTarget true).homSpace b a).Obj) :
    ¬ IsRightAdjointArrow (target true) f g := fun h => by
  refine monotoneSquareNerve.not_isAdjointPair_up ?_ ?_
    (CobordismLow.DualLink.isAdjointPair_map
      (twoObjectsFst (target true) _ ≫ (pairLevelsIso true).hom) h)
  · exact (square_labelledArrow ![a, b] 0 1 f 0 0).trans ((arrowSquare_ends f).1.trans ha)
  · exact (square_labelledArrow ![a, b] 0 1 f 1 1).trans ((arrowSquare_ends f).2.trans hb)

/-- Two labels of one object stay two objects: relabelling the ends of an arrow changes it. -/
theorem labelledArrow_ne (x : (truncTarget up).Obj) (f : ((truncTarget up).homSpace x x).Obj) :
    labelledArrow (target up) (fun _ => x) 0 1 f ≠
      labelledArrow (target up) (fun _ => x) 1 1 f := by
  intro h
  have key : ∀ i j : Fin 2, (hoPullback.snd _ _).app (op ⦋0⦌)
      (labelledArrow (target up) (fun _ => x) i j f) = (fun v => ![i, j] v : Fin 2 → Fin 2) := by
    intro i j
    refine (NatTrans.comp_app_apply ..).symm.trans ?_
    erw [hoPullback.map_snd]
    rfl
  have e := (key 0 1).symm.trans ((congrArg _ h).trans (key 1 1))
  exact absurd (congrFun e 0) (by decide)

/-- With the 2-morphisms going upwards the morphism from `Z` to the unit of the homotopy category
is left adjoint to the one back. -/
theorem isRightAdjointHom {a b : hoCat (truncTarget true)} (ha : truth a.as = false)
    (hb : truth b.as = true) (f : a ⟶ b) (g : b ⟶ a) : IsRightAdjointHom (target true) f g := by
  obtain ⟨l⟩ := exists_arrow a.as b.as
  obtain ⟨r⟩ := exists_arrow b.as a.as
  exact ⟨l, r, hom_unique (Or.inl ha) _ _, hom_unique (Or.inr ha) _ _,
    isRightAdjointArrow ha hb l r⟩

/-- With the 2-morphisms going downwards no morphism from `Z` to the unit of the homotopy
category has a right adjoint. -/
theorem not_isRightAdjointHom {a b : hoCat (truncTarget false)} (ha : truth a.as = false)
    (hb : truth b.as = true) (f : a ⟶ b) (g : b ⟶ a) :
    ¬ IsRightAdjointHom (target false) f g := fun ⟨l, r, _, _, h⟩ =>
  not_isRightAdjointArrow ha hb l r h

/-! ### The triangle identities -/

/-- The levels of the 2-category of graded lines are its double nerve. -/
noncomputable def lineLevelsIso (A : Type) [Monoid A] : pairLevels (lineTarget A) ≅ lineNerve A :=
  NatIso.ofComponents (fun _ => NatIso.ofComponents (fun _ => Iso.refl _)
    (fun _ => rfl)) (fun _ => rfl)

/-- A unit and a counit do not make an adjunction: between the lines graded by `ℕ` there are zero
maps for any pair of degrees, but the line of degree `1` is not left adjoint to that of degree
`0`, as no zero map satisfies a triangle identity. -/
theorem not_isRightAdjointArrow_line :
    ¬ IsRightAdjointArrow (lineTarget (Multiplicative ℕ))
      (lineHom (Multiplicative.ofAdd 1)) (lineHom (Multiplicative.ofAdd 0)) := fun h => by
  obtain ⟨ω, hω, he, he'⟩ := CobordismLow.DualLink.isAdjointPair_map
    (twoObjectsFst (lineTarget (Multiplicative ℕ)) _ ≫ (lineLevelsIso _).hom) h
  have key := ((lineNerve.exists_simplex_edges_iff
    (fun ω => (unitCounitCell_iff_adjunctionArrows ω).trans (lineNerve.cell_iff ω)) _ _).1
      ⟨ω, hω, he, he'⟩).1
  have hd : ∀ (z : Fin 2 → ((truncation 1 1).obj (lineTarget (Multiplicative ℕ))).Obj)
      (i j : Fin 2) (f : (((truncation 1 1).obj (lineTarget (Multiplicative ℕ))).homSpace
        (z i) (z j)).Obj),
      lineNerve.entry ((((twoObjectsFst (lineTarget (Multiplicative ℕ)) _ ≫
        (lineLevelsIso _).hom).app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌)
          (labelledArrow (lineTarget (Multiplicative ℕ)) z i j f)) 0 1 =
        (show LineCell (Multiplicative ℕ) 1 0 from (hoPullback.fst _ _).app (op ⦋0⦌) f).obj 0 1 0 :=
    fun z i j f => congrArg (fun c : LineCell (Multiplicative ℕ) 1 0 => c.obj 0 1 0)
      (twoObjectsFst_labelledArrow (lineTarget (Multiplicative ℕ)) z i j f)
  erw [hd ![lineObj _, lineObj _] 0 1 (lineHom (Multiplicative.ofAdd 1)),
    hd ![lineObj _, lineObj _] 1 0 (lineHom (Multiplicative.ofAdd 0))] at key
  have hx : ∀ x : Multiplicative ℕ, (show LineCell (Multiplicative ℕ) 1 0 from
      (hoPullback.fst _ _).app (op ⦋0⦌) (lineHom x)).obj 0 1 0 = x := fun x =>
    (congrArg (fun c : LineCell (Multiplicative ℕ) 1 0 => c.obj 0 1 0)
      (hoPullback.fst_app_vertex ..)).trans (lineNerve.entry_arrow x)
  erw [hx, hx] at key
  exact absurd key (by decide)

/-- The triangle identities have content among graded lines: from each labelled line to itself
there are two different 2-morphisms, and for any two degrees there are a unit and a counit on the
labelled lines, although only inverse degrees are adjoint. -/
theorem parallel_and_unit_counit_line {A : Type} [Monoid A] (x y : A) :
    let Y := twoObjects (lineTarget A) fun p => ofTruncObj (lineTarget A)
      (![lineObj A, lineObj A] p)
    (∃ u v : HoArrow (Y _⦋1⦌),
      u.src = labelledArrow (lineTarget A) ![lineObj A, lineObj A] 0 1 (lineHom x) ∧
        u.tgt = labelledArrow (lineTarget A) ![lineObj A, lineObj A] 0 1 (lineHom x) ∧
        v.src = u.src ∧ v.tgt = u.tgt ∧ u ≠ v) ∧
      (∃ (ω : ((Y _⦋4⦌) _⦋0⦌) _⦋0⦌) (η ε : HoArrow (Y _⦋1⦌)),
        edgeOf Y ω 1 2 = labelledArrow (lineTarget A) ![lineObj A, lineObj A] 0 1 (lineHom x) ∧
          edgeOf Y ω 2 3 = labelledArrow (lineTarget A) ![lineObj A, lineObj A] 1 0 (lineHom y) ∧
          η.src = edgeOf Y ω 1 1 ∧ η.tgt = edgeOf Y ω 1 3 ∧
          ε.src = edgeOf Y ω 0 2 ∧ ε.tgt = edgeOf Y ω 2 2) ∧
      (IsRightAdjointArrow (lineTarget A) (lineHom x) (lineHom y) ↔ x * y = 1 ∧ y * x = 1) :=
  ⟨exists_ne_parallel_lineHom x, exists_unit_counit_lineHom x y,
    CobordismProgram.isRightAdjointArrow_lineHom_iff x y⟩

/-! ### Duals are adjoints -/

/-- The source's dictionary between monoidal categories and 2-categories with one object: in the
bar construction of a symmetric monoidal Segal space the arrow of `x` has the arrow of `y` as
right adjoint exactly when `x` and `y` have an exact pairing in the homotopy category, and every
object is the object of an arrow. -/
theorem isRightAdjointArrow_iff_exactPairing {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 1}
    (hC : IsSymmetricMonoidal C) (h : ∀ k d, Subsingleton (((C.obj (0 : ℕ)).obj k).obj d))
    {a : ((truncation 1 1).obj (deloopingSpace C)).Obj} :
    letI := (hoSymmMonoidal hC).1
    (∀ f g : (((truncation 1 1).obj (deloopingSpace C)).homSpace a a).Obj,
      IsRightAdjointArrow (deloopingSpace C) f g ↔
        Nonempty (ExactPairing (hoCat.mk (arrowObject C f)) (hoCat.mk (arrowObject C g)))) ∧
      ∀ x, ∃ f : (((truncation 1 1).obj (deloopingSpace C)).homSpace a a).Obj,
        arrowObject C f = x :=
  ⟨isRightAdjointArrow_deloopingSpace_iff hC h, exists_arrowObject_eq C h a⟩

/-- The source's lemma on compatible counits, read in a bar construction: an arrow is right
adjoint to another as soon as one unit has a counit for each of the two triangle identities. -/
theorem isRightAdjointArrow_iff_one_sided {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 1}
    (hC : IsSymmetricMonoidal C) (h : ∀ k d, Subsingleton (((C.obj (0 : ℕ)).obj k).obj d))
    {a : ((truncation 1 1).obj (deloopingSpace C)).Obj}
    (f g : (((truncation 1 1).obj (deloopingSpace C)).homSpace a a).Obj) :
    letI := (hoSymmMonoidal hC).1
    let x := hoCat.mk (arrowObject C f)
    let y := hoCat.mk (arrowObject C g)
    IsRightAdjointArrow (deloopingSpace C) f g ↔
      ∃ (η : 𝟙_ _ ⟶ x ⊗ y) (ε ε' : y ⊗ x ⟶ 𝟙_ _),
        η ▷ x ≫ (α_ x y x).hom ≫ x ◁ ε = (λ_ x).hom ≫ (ρ_ x).inv ∧
          y ◁ η ≫ (α_ y x y).inv ≫ ε' ▷ y = (ρ_ y).hom ≫ (λ_ y).inv :=
  let _ := (hoSymmMonoidal hC).1
  ((isRightAdjointArrow_iff_exactPairing hC h).1 f g).trans nonempty_exactPairing_iff_one_sided

/-- A right adjoint in a bar construction is unique up to isomorphism. -/
theorem nonempty_iso_of_isRightAdjointArrow {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 1}
    (hC : IsSymmetricMonoidal C) (h : ∀ k d, Subsingleton (((C.obj (0 : ℕ)).obj k).obj d))
    {a : ((truncation 1 1).obj (deloopingSpace C)).Obj}
    {f g g' : (((truncation 1 1).obj (deloopingSpace C)).homSpace a a).Obj}
    (hg : IsRightAdjointArrow (deloopingSpace C) f g)
    (hg' : IsRightAdjointArrow (deloopingSpace C) f g') :
    Nonempty (hoCat.mk (arrowObject C g) ≅ hoCat.mk (arrowObject C g')) := by
  let _ := (hoSymmMonoidal hC).1
  obtain ⟨p⟩ := ((isRightAdjointArrow_iff_exactPairing hC h).1 f g).1 hg
  obtain ⟨p'⟩ := ((isRightAdjointArrow_iff_exactPairing hC h).1 f g').1 hg'
  exact ⟨rightDualIso p p'⟩

/-- The ordered monoids have one point at `⟨0⟩`. -/
theorem subsingleton_orderedGamma_zero {M : Type} [CommMonoid M] [Preorder M] [MulLeftMono M]
    (k : (Fin 1 → SimplexCategory)ᵒᵖ) (d : SimplexCategoryᵒᵖ) :
    Subsingleton ((((orderedGamma M).obj (0 : ℕ)).obj k).obj d) :=
  ⟨fun s t => OrderHom.ext (show Fin ((k.unop 0).len + 1) →o MonoidChain M 0 from s)
    (show Fin ((k.unop 0).len + 1) →o MonoidChain M 0 from t)
    (funext fun _ => MonoidChain.eq_of_eq_zero rfl _ _)⟩

/-- In the bar construction of an ordered monoid the arrow of `x` has a right adjoint exactly
when `x` is invertible: so all arrows have one for the integers and, for the natural numbers,
that of `1` has none. -/
theorem exists_isRightAdjointArrow_orderedGamma_iff {M : Type} [CommMonoid M] [PartialOrder M]
    [MulLeftMono M] {a : ((truncation 1 1).obj (deloopingSpace (orderedGamma M))).Obj}
    (f : (((truncation 1 1).obj (deloopingSpace (orderedGamma M))).homSpace a a).Obj) :
    (∃ g, IsRightAdjointArrow (deloopingSpace (orderedGamma M)) f g) ↔
      IsUnit (orderedGamma.element (arrowObject (orderedGamma M) f)) := by
  let hM := isSymmetricMonoidal_orderedGamma M
  let _ := (hoSymmMonoidal hM).1
  let _ := (hoSymmMonoidal hM).2
  obtain ⟨hiff, hsur⟩ := isRightAdjointArrow_iff_exactPairing hM
    (fun k d => subsingleton_orderedGamma_zero k d) (a := a)
  have key := CobordismLow.nonempty_hasRightDual_orderedGamma_partialOrder_iff
    (hoSymmMonoidal_nonempty_comparisons hM) (orderedGamma.element (arrowObject (orderedGamma M) f))
  rw [orderedGamma.object_element] at key
  refine Iff.trans ⟨fun ⟨g, hg⟩ => ?_, fun ⟨d⟩ => ?_⟩ key
  · obtain ⟨p⟩ := (hiff f g).1 hg
    exact ⟨{ rightDual := _, exact := p }⟩
  · obtain ⟨z, hz⟩ := hoCat.mk_bijective.2 d.rightDual
    obtain ⟨g, hg⟩ := hsur z
    refine ⟨g, (hiff f g).2 ⟨?_⟩⟩
    rw [hg, hz]
    exact d.exact

/-- For the natural numbers under addition some arrow has no right adjoint, and the arrow of the
unit has one. -/
theorem exists_not_isRightAdjointArrow_nat
    (a : ((truncation 1 1).obj (deloopingSpace (orderedGamma (Multiplicative ℕ)))).Obj) :
    ∃ f e, (∀ g, ¬ IsRightAdjointArrow (deloopingSpace (orderedGamma (Multiplicative ℕ)))
        (a := a) (b := a) f g) ∧
      ∃ g, IsRightAdjointArrow (deloopingSpace (orderedGamma (Multiplicative ℕ)))
        (a := a) (b := a) e g := by
  obtain ⟨f, hf⟩ := exists_arrowObject_eq (orderedGamma (Multiplicative ℕ))
    (fun k d => subsingleton_orderedGamma_zero k d) a (orderedGamma.object (Multiplicative.ofAdd 1))
  obtain ⟨e, he⟩ := exists_arrowObject_eq (orderedGamma (Multiplicative ℕ))
    (fun k d => subsingleton_orderedGamma_zero k d) a (orderedGamma.object 1)
  refine ⟨f, e, fun g hg => ?_, (exists_isRightAdjointArrow_orderedGamma_iff e).2 ?_⟩
  · have h := (exists_isRightAdjointArrow_orderedGamma_iff f).1 ⟨g, hg⟩
    rw [hf, orderedGamma.element_object, isUnit_iff_eq_one, ofAdd_eq_one] at h
    exact one_ne_zero h
  · rw [he, orderedGamma.element_object]
    exact isUnit_one

/-! ### Half dualizable objects -/

/-- In the nerve of a category with ordered hom-sets the right adjoint classes are the
adjunctions of the order, whichever arrows are chosen in the classes. -/
theorem isRightAdjointHom_orderedNerve_iff (C : HalfDualizableTarget.OrderedCat) {a b : C}
    (l : a ⟶ b) (r : b ⟶ a) :
    IsRightAdjointHom (HalfDualizableTarget.orderedNerve.obj C)
        ((HalfDualizableTarget.orderedHoFunctor C).map l)
        ((HalfDualizableTarget.orderedHoFunctor C).map r) ↔
      𝟙 a ≤ l ≫ r ∧ r ≫ l ≤ 𝟙 b :=
  ⟨HalfDualizableTarget.le_of_isRightAdjointHom,
    fun h => HalfDualizableTarget.isRightAdjointHom_of_le h.1 h.2⟩

/-- The identity of an object is right adjoint to itself, in every 2-uple simplicial space and
with the same object at both ends. -/
theorem isRightAdjointArrow_idHom (X : NUpleSimplicialSpace.{0} 2)
    (a : ((truncation 1 1).obj X).Obj) :
    IsRightAdjointArrow X (((truncation 1 1).obj X).idHom a)
      (((truncation 1 1).obj X).idHom a) :=
  CobordismProgram.isRightAdjointArrow_idHom X a

/-- Among lines graded by a monoid a line is right adjoint to another exactly when their degrees
are inverse to each other, as for the invertible morphisms of any 2-category. -/
theorem isRightAdjointArrow_lineHom_iff {A : Type} [Monoid A] (x y : A) :
    IsRightAdjointArrow (lineTarget A) (lineHom x) (lineHom y) ↔ x * y = 1 ∧ y * x = 1 :=
  CobordismProgram.isRightAdjointArrow_lineHom_iff x y

/-- In an ordered target there is at most one right adjoint. -/
theorem isRightAdjointHom_unique (C : HalfDualizableTarget.OrderedCat)
    {a b : hoCat ((truncation 1 1).obj (HalfDualizableTarget.orderedNerve.obj C))} {f : a ⟶ b}
    {g g' : b ⟶ a} (h : IsRightAdjointHom (HalfDualizableTarget.orderedNerve.obj C) f g)
    (h' : IsRightAdjointHom (HalfDualizableTarget.orderedNerve.obj C) f g') : g = g' := by
  obtain ⟨a, rfl⟩ := (HalfDualizableTarget.orderedHoFunctor_obj_bijective C).2 a
  obtain ⟨b, rfl⟩ := (HalfDualizableTarget.orderedHoFunctor_obj_bijective C).2 b
  obtain ⟨l, rfl⟩ := (HalfDualizableTarget.orderedHoFunctor C).map_surjective f
  obtain ⟨r, rfl⟩ := (HalfDualizableTarget.orderedHoFunctor C).map_surjective g
  obtain ⟨r', rfl⟩ := (HalfDualizableTarget.orderedHoFunctor C).map_surjective g'
  have key : ∀ {r r' : b ⟶ a}, r ≫ l ≤ 𝟙 b → 𝟙 a ≤ l ≫ r' → r ≤ r' := fun {r r'} hc hu => by
    simpa using (C.comp_le (le_refl r) hu).trans
      ((Category.assoc r l r').ge.trans (C.comp_le hc (le_refl r')))
  obtain ⟨hu, hc⟩ := (isRightAdjointHom_orderedNerve_iff C l r).1 h
  obtain ⟨hu', hc'⟩ := (isRightAdjointHom_orderedNerve_iff C l r').1 h'
  rw [le_antisymm (key hc hu') (key hc' hu)]

/-- In an ordered target the right adjoint of an isomorphism is its inverse. -/
theorem isRightAdjointHom_iso_iff (C : HalfDualizableTarget.OrderedCat)
    {a b : hoCat ((truncation 1 1).obj (HalfDualizableTarget.orderedNerve.obj C))} (i : a ≅ b)
    (g : b ⟶ a) :
    IsRightAdjointHom (HalfDualizableTarget.orderedNerve.obj C) i.hom g ↔ g = i.inv := by
  have h : IsRightAdjointHom (HalfDualizableTarget.orderedNerve.obj C) i.hom i.inv := by
    obtain ⟨a, rfl⟩ := (HalfDualizableTarget.orderedHoFunctor_obj_bijective C).2 a
    obtain ⟨b, rfl⟩ := (HalfDualizableTarget.orderedHoFunctor_obj_bijective C).2 b
    obtain ⟨j, rfl⟩ : ∃ j, (HalfDualizableTarget.orderedHoFunctor C).mapIso j = i :=
      ⟨(HalfDualizableTarget.orderedHoFunctor C).preimageIso i, by ext; simp⟩
    exact (isRightAdjointHom_orderedNerve_iff C j.hom j.inv).2
      ⟨j.hom_inv_id.ge, j.inv_hom_id.le⟩
  exact ⟨fun h' => isRightAdjointHom_unique C h' h, fun e => e ▸ h⟩

/-- An invertible evaluation makes the object half dualizable, but the coevaluation of the same
pairing is right adjoint to it only when the circle they make is the identity: so in framed form
the two pairings cannot be asked to agree. -/
theorem isHalfDualizable_of_isIso_evaluation {G : SegalGamma ⥤ HalfDualizableTarget.OrderedCat}
    (hC : IsSymmetricMonoidalComplete (G ⋙ HalfDualizableTarget.orderedNerve))
    (x : ((G ⋙ HalfDualizableTarget.orderedNerve).obj (1 : ℕ)).Obj) :
    letI := (hoSymmMonoidal (isSymmetricMonoidal_truncationOne hC.1)).1
    letI := (hoSymmMonoidal (isSymmetricMonoidal_truncationOne hC.1)).2
    let x' : hoCat (((G ⋙ HalfDualizableTarget.orderedNerve) ⋙ truncation 1 1).obj (1 : ℕ)) :=
      hoCat.mk (toTruncObj _ x)
    ∀ (y : hoCat (((G ⋙ HalfDualizableTarget.orderedNerve) ⋙ truncation 1 1).obj (1 : ℕ)))
      (p : ExactPairing x' y), IsIso p.evaluation' →
      IsHalfDualizable hC x ∧
        (IsRightAdjointHom _ ((β_ x' y).hom ≫ p.evaluation') p.coevaluation' ↔
          p.coevaluation' ≫ (β_ x' y).hom ≫ p.evaluation' = 𝟙 _) := by
  let _ := (hoSymmMonoidal (isSymmetricMonoidal_truncationOne hC.1)).1
  let _ := (hoSymmMonoidal (isSymmetricMonoidal_truncationOne hC.1)).2
  intro x' y p hp
  let i : x' ⊗ y ≅ 𝟙_ _ := β_ x' y ≪≫ asIso p.evaluation'
  refine ⟨(isHalfDualizable_iff_mate hC x).2
    ⟨y, p, i.inv, (isRightAdjointHom_iso_iff _ i i.inv).2 rfl, ?_⟩, ?_⟩
  · show IsIso ((λ_ x').inv ≫ i.inv ▷ x' ≫ (α_ x' y x').hom ≫ x' ◁ p.evaluation' ≫ (ρ_ x').hom)
    infer_instance
  · exact (isRightAdjointHom_iso_iff _ i _).trans (Iso.comp_hom_eq_id i).symm

/-- **Example.** The odd line is half dualizable, and for no pairing is the coevaluation right
adjoint to the evaluation of that same pairing: its dimension is a sign, not one. -/
theorem oddLine_isHalfDualizable_and_no_compatible_pairing :
    letI := (hoSymmMonoidal (isSymmetricMonoidal_truncationOne
      HalfDualizableTarget.isSymmetricMonoidal_lineTupleGamma)).1
    letI := (hoSymmMonoidal (isSymmetricMonoidal_truncationOne
      HalfDualizableTarget.isSymmetricMonoidal_lineTupleGamma)).2
    let x' : hoCat (((HalfDualizableTarget.lineTupleGamma ⋙ HalfDualizableTarget.orderedNerve) ⋙
        truncation 1 1).obj (1 : ℕ)) := hoCat.mk (toTruncObj _ HalfDualizableTarget.oddLine)
    IsHalfDualizable HalfDualizableTarget.isSymmetricMonoidalComplete_lineTupleGamma
        HalfDualizableTarget.oddLine ∧
      ∀ (y : hoCat (((HalfDualizableTarget.lineTupleGamma ⋙ HalfDualizableTarget.orderedNerve) ⋙
        truncation 1 1).obj (1 : ℕ))) (p : ExactPairing x' y),
        ¬ IsRightAdjointHom _ ((β_ x' y).hom ≫ p.evaluation') p.coevaluation' := by
  let hC := HalfDualizableTarget.isSymmetricMonoidalComplete_lineTupleGamma
  let hA := isSymmetricMonoidal_truncationOne hC.1
  let _ := (hoSymmMonoidal hA).1
  let _ := (hoSymmMonoidal hA).2
  intro x'
  obtain ⟨y₀, p₀, hp₀⟩ := HalfDualizableTarget.exists_exactPairing_oddLine_isIso_evaluation
  exact ⟨(isHalfDualizable_of_isIso_evaluation hC _ y₀ p₀ hp₀).1, fun y q hq =>
    HalfDualizableTarget.circle_oddLine_ne_id y q
      ((isHalfDualizable_of_isIso_evaluation hC _ y q
        (HalfDualizableTarget.isIso_lineHom _)).2.1 hq)⟩

/-- **Example.** With the 2-morphisms going upwards `Z` is half dualizable. -/
theorem isHalfDualizable_object_Z :
    IsHalfDualizable (isSymmetricMonoidalComplete_monotoneSquareGamma true)
      (object true false) := by
  let hA := isSymmetricMonoidal_truncationOne (isSymmetricMonoidal_monotoneSquareGamma true)
  let _ := (hoSymmMonoidal hA).1
  let _ := (hoSymmMonoidal hA).2
  have h := hoSymmMonoidal_nonempty_comparisons hA
  let x : hoCat (truncTarget true) := hoCat.mk (toTruncObj (target true) (object true false))
  have hx : truth x.as = false := truth_toTruncObj false
  have ht : truth (x ⊗ x).as = false := by rw [truth_tensor h, hx, Bool.false_and]
  have hu := truth_unit h
  obtain ⟨P⟩ := nonempty_exactPairing h hx
  obtain ⟨l⟩ := exists_arrow (x ⊗ x).as (𝟙_ (hoCat (truncTarget true))).as
  obtain ⟨r⟩ := exists_arrow (𝟙_ (hoCat (truncTarget true))).as (x ⊗ x).as
  refine (isHalfDualizable_iff_mate _ _).2
    ⟨x, P, hoCat.homMk r, ⟨l, r, hom_unique (Or.inl ht) _ _, rfl,
    isRightAdjointArrow ht hu l r⟩, ?_⟩
  refine ⟨⟨𝟙 x, hom_unique (Or.inl hx) _ _, hom_unique (Or.inl hx) _ _⟩⟩

/-- Half dualizable is less than fully dualizable: although `Z` is half dualizable in the first
target, no morphism from the unit to `Z ⊗ y` is left adjoint to an evaluation there. -/
theorem not_leftAdjoint_evaluation
    (y : hoCat (truncTarget true)) :
    let _ := (hoSymmMonoidal (isSymmetricMonoidal_truncationOne
      (isSymmetricMonoidal_monotoneSquareGamma true))).1
    let x : hoCat (truncTarget true) := hoCat.mk (toTruncObj (target true) (object true false))
    ∀ (e : x ⊗ y ⟶ 𝟙_ _) (f : 𝟙_ _ ⟶ x ⊗ y), ¬ IsRightAdjointHom (target true) f e := by
  let hA := isSymmetricMonoidal_truncationOne (isSymmetricMonoidal_monotoneSquareGamma true)
  let _ := (hoSymmMonoidal hA).1
  let _ := (hoSymmMonoidal hA).2
  have h := hoSymmMonoidal_nonempty_comparisons hA
  intro _ x e f
  rintro ⟨l, r, -, -, hlr⟩
  refine not_isRightAdjointArrow_up (truth_unit h) ?_ l r hlr
  rw [truth_tensor h]
  exact (congrArg (· && _) (truth_toTruncObj false)).trans (Bool.false_and _)

/-- `Z` is dualizable in both targets. -/
theorem nonempty_hasRightDual_Z (up : Bool) :
    let _ := (hoSymmMonoidal (isSymmetricMonoidal_truncationOne
      (isSymmetricMonoidal_monotoneSquareGamma up))).1
    Nonempty (HasRightDual
      (hoCat.mk (toTruncObj (target up) (object up false)) : hoCat (truncTarget up))) :=
  let hA := isSymmetricMonoidal_truncationOne (isSymmetricMonoidal_monotoneSquareGamma up)
  let _ := (hoSymmMonoidal hA).1
  let _ := (hoSymmMonoidal hA).2
  (nonempty_exactPairing (hoSymmMonoidal_nonempty_comparisons hA)
    (p := hoCat.mk (toTruncObj (target up) (object up false))) (truth_toTruncObj false)).map
      fun P => { rightDual := _, exact := P }

/-- **Non-example.** With the 2-morphisms going downwards `Z` is not half dualizable, although
it is dualizable (`nonempty_hasRightDual_Z`): the evaluation has no right adjoint. -/
theorem not_isHalfDualizable_object_Z :
    ¬ IsHalfDualizable (isSymmetricMonoidalComplete_monotoneSquareGamma false)
      (object false false) := by
  let hA := isSymmetricMonoidal_truncationOne (isSymmetricMonoidal_monotoneSquareGamma false)
  let _ := (hoSymmMonoidal hA).1
  let _ := (hoSymmMonoidal hA).2
  have h := hoSymmMonoidal_nonempty_comparisons hA
  rintro ⟨y, -, -, l, r, -, -, hlr⟩
  refine not_isRightAdjointArrow ?_ (truth_unit h) l r hlr
  rw [truth_tensor h]
  exact (congrArg (· && _) (truth_toTruncObj false)).trans (Bool.false_and _)

/-- **Non-example.** A dual and a right adjoint of the evaluation are not enough: the three-point
space of the max-plus target has both, and the endomorphism of the adjoint is not invertible. -/
theorem not_isHalfDualizable_threePoints :
    ¬ IsHalfDualizable HalfDualizableTarget.isSymmetricMonoidalComplete_maxPlusGamma
      HalfDualizableTarget.threePoints :=
  HalfDualizableTarget.not_isHalfDualizable_threePoints

/-- In every target given by categories with ordered hom-sets the space of half dualizable
objects is a union of path components: a simplex lies in it as soon as one of its vertices is half
dualizable.  The space of objects there is the nerve of the groupoid of invertible morphisms. -/
theorem mem_halfDualizableCore_iff_exists
    {G : SegalGamma ⥤ HalfDualizableTarget.OrderedCat}
    (hC : IsSymmetricMonoidalComplete (G ⋙ HalfDualizableTarget.orderedNerve))
    {Δ : SimplexCategoryᵒᵖ}
    (s : ((G ⋙ HalfDualizableTarget.orderedNerve).obj (1 : ℕ)).core.obj Δ) :
    s ∈ (halfDualizableCore hC).obj Δ ↔ ∃ v : ⦋0⦌ ⟶ Δ.unop, IsHalfDualizable hC
      (((G ⋙ HalfDualizableTarget.orderedNerve).obj (1 : ℕ)).core.map v.op s) :=
  HalfDualizableTarget.mem_halfDualizableCore_iff_exists_ordered hC s

/-- The max-plus target is such a target. -/
theorem isSymmetricMonoidalComplete_maxPlusGamma :
    IsSymmetricMonoidalComplete
      (HalfDualizableTarget.colouringGamma ⋙ HalfDualizableTarget.orderedNerve) :=
  HalfDualizableTarget.isSymmetricMonoidalComplete_maxPlusGamma

/-- The component of the three-point space has more than one object. -/
theorem exists_ne_π₀_eq_threePoints :
    ∃ z : (HalfDualizableTarget.maxPlusGamma.obj (1 : ℕ)).core _⦋0⦌,
      z ≠ HalfDualizableTarget.threePoints ∧
      SSet.π₀.mk z = SSet.π₀.mk (show
        (HalfDualizableTarget.maxPlusGamma.obj (1 : ℕ)).core _⦋0⦌ from
          HalfDualizableTarget.threePoints) :=
  HalfDualizableTarget.exists_ne_π₀_eq_threePoints

/-- No object in the path component of the three-point space lies in the space of half dualizable
objects. -/
theorem not_mem_halfDualizableCore_of_π₀_eq_threePoints
    {z : (HalfDualizableTarget.maxPlusGamma.obj (1 : ℕ)).core _⦋0⦌}
    (h : SSet.π₀.mk z = SSet.π₀.mk (show
      (HalfDualizableTarget.maxPlusGamma.obj (1 : ℕ)).core _⦋0⦌ from
        HalfDualizableTarget.threePoints)) :
    z ∉ (halfDualizableCore
      HalfDualizableTarget.isSymmetricMonoidalComplete_maxPlusGamma).obj (op ⦋0⦌) := fun hz =>
  not_isHalfDualizable_threePoints
    ((HalfDualizableTarget.isHalfDualizable_iff_of_π₀_eq_ordered
      (G := HalfDualizableTarget.colouringGamma)
      HalfDualizableTarget.isSymmetricMonoidalComplete_maxPlusGamma h).1
      ((mem_halfDualizableCore_vertex_iff
        HalfDualizableTarget.isSymmetricMonoidalComplete_maxPlusGamma z).1 hz))

/-- An identification of two objects is left adjoint to the one back. -/
theorem isRightAdjointHom_eqToHom (X : NUpleSimplicialSpace.{0} 2)
    {a b : hoCat ((truncation 1 1).obj X)} (h : a = b) :
    IsRightAdjointHom X (eqToHom h) (eqToHom h.symm) := by
  subst h
  exact ⟨_, _, hoCat.homMk_idHom .., hoCat.homMk_idHom .., isRightAdjointArrow_idHom X a.as⟩

/-- **Example.** In the discrete 2-category of a commutative monoid an object is half dualizable
exactly when it is invertible: every integer is, with its negative as dual, and no natural number
but zero. -/
theorem isHalfDualizable_gammaConst_iff (M : Type) [AddCommMonoid M] (a : M) :
    IsHalfDualizable (isSymmetricMonoidalComplete_gammaConst 2 M) (fun _ => a) ↔ IsAddUnit a := by
  let hA : IsSymmetricMonoidal (gammaOne M) := isSymmetricMonoidal_gammaOne M
  let _ := (hoSymmMonoidal hA).1
  let _ := (hoSymmMonoidal hA).2
  have h2 := hoSymmMonoidal_gammaOne M
  have thin := hoCat.subsingleton_hom_of_discrete (Fin 1 → M)
  let x' : hoCat ((gammaOne M).obj (1 : ℕ)) := hoCat.mk fun _ => a
  constructor
  · rintro ⟨y, p, -, -⟩
    obtain ⟨t, rfl⟩ := hoCat.mk_bijective.2 y
    obtain ⟨key, -⟩ := hoCat.exists_eq_eqToHom_of_discrete (Fin 1 → M) p.coevaluation'
    have ht : t = fun _ => t 0 := funext fun j => by rw [Subsingleton.elim j 0]
    rw [ht] at key
    exact IsAddUnit.of_add_eq_zero (t 0)
      (congrFun (hoCat.mk_bijective.1 (h2.2.symm.trans (key.trans (h2.1 a (t 0))))) 0).symm
  · intro ha
    obtain ⟨b, hb⟩ := isAddUnit_iff_exists_neg.1 ha
    let y : hoCat ((gammaOne M).obj (1 : ℕ)) := hoCat.mk fun _ => b
    have e : 𝟙_ _ = x' ⊗ y :=
      h2.2.trans ((congrArg (fun t => hoCat.mk (X := (gammaOne M).obj (1 : ℕ)) fun _ => t)
        hb).symm.trans (h2.1 a b).symm)
    have e' : y ⊗ x' = 𝟙_ _ :=
      (h2.1 b a).trans ((congrArg (fun t => hoCat.mk (X := (gammaOne M).obj (1 : ℕ)) fun _ => t)
        ((add_comm b a).trans hb)).trans h2.2.symm)
    let p : ExactPairing x' y :=
      { coevaluation' := eqToHom e
        evaluation' := eqToHom e'
        coevaluation_evaluation' := (thin _ _).elim _ _
        evaluation_coevaluation' := (thin _ _).elim _ _ }
    refine ⟨y, p, Iso.refl x', ?_⟩
    have h₁ : (β_ x' y).hom ≫ p.evaluation' = eqToHom e.symm := (thin _ _).elim _ _
    have h₂ : p.coevaluation' ≫ (Iso.refl x').hom ▷ y = eqToHom e := (thin _ _).elim _ _
    exact h₁ ▸ h₂ ▸ isRightAdjointHom_eqToHom _ e.symm

/-- The integer `1` is half dualizable and the natural number `1` is not. -/
theorem isHalfDualizable_one_int_and_not_nat :
    IsHalfDualizable (isSymmetricMonoidalComplete_gammaConst 2 ℤ) (fun _ => (1 : ℤ)) ∧
      ¬ IsHalfDualizable (isSymmetricMonoidalComplete_gammaConst 2 ℕ) (fun _ => (1 : ℕ)) := by
  refine ⟨(isHalfDualizable_gammaConst_iff ℤ 1).2 (AddGroup.isAddUnit 1), fun h => ?_⟩
  exact one_ne_zero (isAddUnit_iff_eq_zero.1 ((isHalfDualizable_gammaConst_iff ℕ 1).1 h))

/-- The space of half dualizable objects contains `Z` in the first target. -/
theorem object_Z_mem_halfDualizableCore :
    object true false ∈ (halfDualizableCore
      (isSymmetricMonoidalComplete_monotoneSquareGamma true)).obj (op ⦋0⦌) :=
  (mem_halfDualizableCore_vertex_iff _ _).2 isHalfDualizable_object_Z

/-- The space of half dualizable objects is not everything in the second target. -/
theorem halfDualizableCore_ne_top :
    halfDualizableCore (isSymmetricMonoidalComplete_monotoneSquareGamma false) ≠ ⊤ := fun h =>
  not_isHalfDualizable_object_Z ((mem_halfDualizableCore_vertex_iff
    (isSymmetricMonoidalComplete_monotoneSquareGamma false) _).1 (h ▸ trivial))

end CobordismProgram.HalfDualizableSanity
