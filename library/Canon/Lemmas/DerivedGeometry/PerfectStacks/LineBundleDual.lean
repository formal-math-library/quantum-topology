import Canon.DerivedGeometry.AmpleSheaf
import Canon.Lemmas.CategoryTheory.TensorInverse
import Canon.Lemmas.InfinityCat.Operators.Dualisable

/-!
# Line bundles are dualisable

Tensor products given by coCartesian edges are the tensor products of the monoidal homotopy
category. An object with an inverse for them is invertible there, so it has a dual.

## Main results

* `InfinityCat.Operators.nonempty_iso_tensor_of_isTensorOf`: the comparison for two factors.
* `InfinityCat.Operators.nonempty_iso_unit_of_isTensorOf`: the comparison for no factor.
* `InfinityCat.Operators.isDualisable_of_isTensorOf`: invertible objects are dualisable.
* `InfinityCat.Operators.isDualisable_of_isTensorOf_dualisable`: so are tensor products of
  dualisable objects.
* `DerivedGeometry.Prestack.IsLineBundle.isDualisable`: line bundles are dualisable, and so are
  their powers (`IsLineBundle.isDualisable_of_isPowerOf`).
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory InfinityCat InfinityCat.Operators

namespace InfinityCat.Operators

variable {C : SymmetricMonoidalInfinityCategory.{u}}

/-- A coCartesian edge over the edge of a pointed map has a strongly coCartesian class over
it. -/
theorem isStronglyCocartesian_edgeClass {n : ℕ} (φ : FinPtd.of.{u} n ⟶ FinPtd.of 1)
    {a b : C.total _⦋0⦌} (e : Edge a b) (he : IsCoCartesianEdge C.proj e.edge)
    (hφ : C.proj.app _ e.edge = (nerve.edgeMk φ).edge) :
    (homotopyIndex C.proj).IsStronglyCocartesian φ (edgeClass C e) := by
  have hsrc : C.proj.app _ a = nerveEquiv.symm (FinPtd.of.{u} n) :=
    (e.map C.proj).src_eq.symm.trans ((congrArg _ hφ).trans (nerve.edgeMk φ).src_eq)
  have htgt : C.proj.app _ b = nerveEquiv.symm (FinPtd.of.{u} 1) :=
    (e.map C.proj).tgt_eq.symm.trans ((congrArg _ hφ).trans (nerve.edgeMk φ).tgt_eq)
  refine (isUniversalArrow_edgeClass C (e := e) he).isStronglyCocartesian
    (IsHomLift.of_fac' _ _ _ ((congrArg nerveEquiv hsrc).trans (nerveEquiv.apply_symm_apply _))
      ((congrArg nerveEquiv htgt).trans (nerveEquiv.apply_symm_apply _)) ?_)
  refine (homotopyIndex_map_edgeClass C e).trans ?_
  have key : ∀ (p q p' q' : (nerve FinPtd.{u}) _⦋0⦌) (E : Edge p q) (E' : Edge p' q')
      (hp : p = p') (hq : q = q'), E.edge = E'.edge →
        nerve.homEquiv E = eqToHom (congrArg nerveEquiv hp) ≫ nerve.homEquiv E' ≫
          eqToHom (congrArg nerveEquiv hq).symm := by
    intro p q p' q' E E' hp hq hE
    subst hp hq
    rw [Edge.ext hE, eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  refine (key _ _ _ _ (e.map (projNerve C)) (nerve.edgeMk φ) hsrc htgt hφ).trans ?_
  exact congrArg₂ (fun s t => s ≫ t ≫ _) rfl (nerve.homEquiv_edgeMk φ)

/-- The colour of an object of the underlying infinity-category. -/
noncomputable abbrev underlyingColour (x : (underlying C.proj : SSet.{u}) _⦋0⦌) :
    Colours (isOperatorCategory_homotopyIndex C) :=
  (underlyingToColours C).obj (Truncated.HomotopyCategory.mk x)

/-- The colour of an object of the total space over `{*, 1}`. -/
noncomputable abbrev colourMk (t : C.total _⦋0⦌)
    (ht : (homotopyIndex C.proj).obj (Truncated.HomotopyCategory.mk t) = FinPtd.of 1) :
    Colours (isOperatorCategory_homotopyIndex C) :=
  ⟨Truncated.HomotopyCategory.mk t, ht⟩

/-- A tensor product of two objects is their tensor product in the monoidal homotopy
category. -/
theorem nonempty_iso_tensor_of_isTensorOf {x y : (underlying C.proj : SSet.{u}) _⦋0⦌}
    {t : C.total _⦋0⦌} (h : IsTensorOf C.proj ![x.1, y.1] t)
    (ht : (homotopyIndex C.proj).obj (Truncated.HomotopyCategory.mk t) = FinPtd.of 1) :
    Nonempty (colourMk t ht ≅ underlyingColour x ⊗ underlyingColour y) := by
  obtain ⟨w, hw, e, he, hpe⟩ := h
  obtain ⟨e₀, he₀, hpe₀⟩ := hw 0
  obtain ⟨e₁, he₁, hpe₁⟩ := hw 1
  have h₀ := isStronglyCocartesian_edgeClass (FinPtd.rho.{u} 2 0) e₀ he₀ hpe₀
  have h₁ := isStronglyCocartesian_edgeClass (FinPtd.rho.{u} 2 1) e₁ he₁ hpe₁
  have h' := isStronglyCocartesian_edgeClass (FinPtd.fold.{u} 2) e he hpe
  let X : Colour (homotopyIndex C.proj) := underlyingColour x
  let Y : Colour (homotopyIndex C.proj) := underlyingColour y
  let T : Colour (homotopyIndex C.proj) := ⟨Truncated.HomotopyCategory.mk t, ht⟩
  let π₀ : Truncated.HomotopyCategory.mk (V := (truncation 2).obj C.total) w ⟶ X.1 :=
    edgeClass C e₀
  let π₁ : Truncated.HomotopyCategory.mk (V := (truncation 2).obj C.total) w ⟶ Y.1 :=
    edgeClass C e₁
  let c : Truncated.HomotopyCategory.mk (V := (truncation 2).obj C.total) w ⟶ T.1 :=
    edgeClass C e
  have s₀ := selection_of_isHomLift π₀ h₀.toIsHomLift
  have s₁ := selection_of_isHomLift π₁ h₁.toIsHomLift
  have sc := selection_of_isHomLift c h'.toIsHomLift
  have H : InfinityCat.Operators.Disjoint (selection π₀) (selection π₁) := by
    rw [s₀, s₁]; exact (disjoint_rho (by decide)).comp _
  refine ⟨descIso (f := c) (g := combine (isOperatorCategory_homotopyIndex C) π₀ π₁ H)
    (isUniversalArrow_of_isStronglyCocartesian h')
    (isUniversalArrow_combine (isOperatorCategory_homotopyIndex C) H
      (isUniversalArrow_of_isStronglyCocartesian h₀)
      (isUniversalArrow_of_isStronglyCocartesian h₁)) ?_⟩
  refine sc.trans (Eq.trans ?_
    (selection_combine (isOperatorCategory_homotopyIndex C) π₀ π₁ H).symm)
  rw [s₀, s₁, ← comp_union, ← fold_two]

/-- A tensor product of no object is the unit of the monoidal homotopy category. -/
theorem nonempty_iso_unit_of_isTensorOf {t : C.total _⦋0⦌} (h : IsTensorOf C.proj ![] t)
    (ht : (homotopyIndex C.proj).obj (Truncated.HomotopyCategory.mk t) = FinPtd.of 1) :
    Nonempty (colourMk t ht ≅ 𝟙_ _) := by
  obtain ⟨w, -, e, he, hpe⟩ := h
  have h' := isStronglyCocartesian_edgeClass (FinPtd.fold.{u} 0) e he hpe
  let T : Colour (homotopyIndex C.proj) := ⟨Truncated.HomotopyCategory.mk t, ht⟩
  let c : Truncated.HomotopyCategory.mk (V := (truncation 2).obj C.total) w ⟶ T.1 :=
    edgeClass C e
  have := h'.toIsHomLift
  have hw := IsHomLift.domain_eq (homotopyIndex C.proj) (FinPtd.fold.{u} 0) (edgeClass C e)
  refine ⟨descIso (f := c) (g := unitOp (isOperatorCategory_homotopyIndex C) _)
    (isUniversalArrow_of_isStronglyCocartesian h') (isUniversalArrow_unitOp _ _) ?_⟩
  rw [selection_unitOp]
  funext k
  exact (Fin.cast (congrArg FinPtd.card hw) k).elim0

/-- For objects with duals and operations out of one object that pick single points, each subset
of the points is picked by a universal operation into an object with a dual. -/
theorem exists_universal_dual {E : Type*} [Category E] {P : E ⥤ FinPtd.{u}}
    (hP : IsOperatorCategory P) {n : ℕ} {a : E} (ha : P.obj a = FinPtd.of n)
    (x : Fin n → Colours hP) (π : ∀ i, a ⟶ (x i).1) (hπ : ∀ i, IsUniversalArrow P (π i))
    (hs : ∀ i, selection (π i) = eqToHom ha ≫ FinPtd.rho.{u} n i)
    (hx : ∀ i, ∃ y, Nonempty (ExactPairing (x i) y)) (S : Finset (Fin n)) :
    ∃ (T : Colours hP) (f : a ⟶ T.1), IsUniversalArrow P f ∧
      selection f = eqToHom ha ≫ (fun j => if j ∈ S then some (0 : Fin 1) else none :
        FinPtd.of.{u} n ⟶ FinPtd.of 1) ∧ ∃ y, Nonempty (ExactPairing T y) := by
  induction S using Finset.induction with
  | empty =>
    refine ⟨unitColour hP, unitOp hP a, isUniversalArrow_unitOp hP a, ?_, 𝟙_ (Colours hP),
      ⟨exactPairingUnit (C := Colours hP)⟩⟩
    rw [selection_unitOp]
    funext k
    change (none : Option (Fin 1)) = (eqToHom ha k).bind _
    simp
  | @insert i S hi ih =>
    obtain ⟨T, f, hf, hsf, y, ⟨p⟩⟩ := ih
    obtain ⟨z, ⟨p'⟩⟩ := hx i
    have H : InfinityCat.Operators.Disjoint (selection f) (selection (π i)) := by
      rw [hsf, hs i]
      refine Disjoint.comp (fun k => ?_) _
      change (if k ∈ S then some (0 : Fin 1) else none) = none ∨
        (if k = i then some (0 : Fin 1) else none) = none
      grind
    refine ⟨tensorColour hP T (x i), combine hP f (π i) H,
      isUniversalArrow_combine hP H hf (hπ i), ?_, _, ⟨@ExactPairing.tensor (Colours hP) _ _
        T (x i) y z p p'⟩⟩
    refine (selection_combine hP f (π i) H).trans ?_
    rw [hsf, hs i, ← comp_union]
    refine congrArg (eqToHom ha ≫ ·) (funext fun k => ?_)
    change Option.or (if k ∈ S then some (0 : Fin 1) else none)
      (if k = i then some (0 : Fin 1) else none) = if k ∈ insert i S then some 0 else none
    grind

/-- A tensor product of dualisable objects is dualisable. -/
theorem isDualisable_of_isTensorOf_dualisable {n : ℕ}
    {x : Fin n → (underlying C.proj : SSet.{u}) _⦋0⦌} {t : (underlying C.proj : SSet.{u}) _⦋0⦌}
    (h : IsTensorOf C.proj (fun i => (x i).1) t.1) (hx : ∀ i, IsDualisable C.proj (x i)) :
    IsDualisable C.proj t := by
  obtain ⟨w, hw, e, he, hpe⟩ := h
  choose e' he' hpe' using hw
  have h' := isStronglyCocartesian_edgeClass (FinPtd.fold.{u} n) e he hpe
  have hi := fun i => isStronglyCocartesian_edgeClass (FinPtd.rho.{u} n i) (e' i) (he' i) (hpe' i)
  have := h'.toIsHomLift
  have ha := IsHomLift.domain_eq (homotopyIndex C.proj) (FinPtd.fold.{u} n) (edgeClass C e)
  let c : Truncated.HomotopyCategory.mk (V := (truncation 2).obj C.total) w ⟶
      (underlyingColour t).1 :=
    edgeClass C e
  let π : ∀ i, Truncated.HomotopyCategory.mk (V := (truncation 2).obj C.total) w ⟶
      (underlyingColour (x i)).1 := fun i => edgeClass C (e' i)
  obtain ⟨T, f, hf, hsf, y, ⟨p⟩⟩ := exists_universal_dual (isOperatorCategory_homotopyIndex C) ha
    (fun i => underlyingColour (x i)) π (fun i => isUniversalArrow_of_isStronglyCocartesian (hi i))
    (fun i => selection_of_isHomLift (π i) (hi i).toIsHomLift)
    (fun i => isDualisable_iff_exactPairing.1 (hx i)) Finset.univ
  let T' : Colour (homotopyIndex C.proj) := underlyingColour t
  let g : T' ≅ T := descIso (f := c) (g := f) (isUniversalArrow_of_isStronglyCocartesian h') hf
    ((selection_of_isHomLift c h'.toIsHomLift).trans (Eq.trans
      (congrArg (eqToHom ha ≫ ·) (funext fun k => (if_pos (Finset.mem_univ k)).symm)) hsf.symm))
  exact isDualisable_iff_exactPairing.2 ⟨y, ⟨exactPairingCongrLeft g⟩⟩

/-- An object with an inverse for the tensor product is dualisable. -/
theorem isDualisable_of_isTensorOf {x y : (underlying C.proj : SSet.{u}) _⦋0⦌}
    {t : C.total _⦋0⦌} (h : IsTensorOf C.proj ![x.1, y.1] t) (h₁ : IsTensorOf C.proj ![] t) :
    IsDualisable C.proj x := by
  obtain ⟨w, -, e, he, hpe⟩ := id h₁
  have := (isStronglyCocartesian_edgeClass (FinPtd.fold.{u} 0) e he hpe).toIsHomLift
  have ht := IsHomLift.codomain_eq (homotopyIndex C.proj) (FinPtd.fold.{u} 0) (edgeClass C e)
  obtain ⟨a⟩ := nonempty_iso_tensor_of_isTensorOf h ht
  obtain ⟨b⟩ := nonempty_iso_unit_of_isTensorOf h₁ ht
  obtain ⟨p, -, -⟩ := ExactPairing.exists_of_tensorIso (b.symm ≪≫ a)
    (β_ (underlyingColour y) (underlyingColour x) ≪≫ a.symm ≪≫ b)
  exact isDualisable_iff_exactPairing.2 ⟨_, ⟨p⟩⟩

end InfinityCat.Operators

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] [Algebra ℚ k]

/-- A line bundle is dualisable. -/
theorem IsLineBundle.isDualisable {Y : Prestack k}
    (hY : IsSymmetricMonoidal (Prestack.qcohProj Y))
    {L : (QCoh Y : SSet.{u + 1}) _⦋0⦌} (hL : IsLineBundle Y L) :
    InfinityCat.IsDualisable (qcohProj Y) L := by
  obtain ⟨-, L', -, t, h, h₁⟩ := hL
  exact isDualisable_of_isTensorOf
    (C := ⟨(QCohTensor Y : SSet.{u + 1}), qcohProj Y, hY⟩) (x := L) (y := L') h h₁

/-- The powers of a line bundle are dualisable. -/
theorem IsLineBundle.isDualisable_of_isPowerOf {Y : Prestack k}
    (hY : IsSymmetricMonoidal (Prestack.qcohProj Y))
    {L t : (QCoh Y : SSet.{u + 1}) _⦋0⦌} (hL : IsLineBundle Y L) {n : ℕ}
    (ht : InfinityCat.IsPowerOf (qcohProj Y) n L.1 t.1) :
    InfinityCat.IsDualisable (qcohProj Y) t :=
  isDualisable_of_isTensorOf_dualisable
    (C := ⟨(QCohTensor Y : SSet.{u + 1}), qcohProj Y, hY⟩) (x := fun _ => L) (t := t) ht
    fun _ => hL.isDualisable hY

end DerivedGeometry.Prestack
