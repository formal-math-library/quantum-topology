/-
The belt of a torus inserted in the closed row of tori.
-/
import Canon.Lemmas.BordismPresentation.Generation.Handle.Standard.GenusBelt
import Canon.Lemmas.BordismPresentation.Presentation.MappingClass.Insertion
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Action.RowPieces

/-!
# The belt of an inserted torus

For an input of the circle the insertion of a torus into the closed row is `ε†` whiskered between
two bordisms and read through isomorphisms of source and target which carry the new handle to its
copy in the row.  So it is a handle of index one whose belt is the longitude of that copy.  Its
time reversal removes the torus again.

## Main definitions

* `BordismPresentation.Action.insertCell`, `removeCell`: the two cells of the closed row.

## Main results

* `BordismPresentation.Action.hasBelt_insertCell`: the belt of an inserted torus.
* `BordismPresentation.Action.classTimeReverse_insertCell`: reversed, it is the removal.
-/

open Set CategoryTheory Bicategory
open scoped ContDiff

noncomputable section

namespace BordismPresentation.Action

open BordismB BordismB.TwoBordism Oriented Oriented.CobBicat
open BordismPresentation.Model BordismPresentation.MappingClass
open BordismPresentation.Generation (handleLongitude toSurface toClass)

section Bicategory

variable {B : Type*} [Bicategory B] {a b c : B}

/-- A cell inserted at the first place of a row, read after the row is split there. -/
theorem whiskered_insert {T R : b ⟶ b} (h : a ⟶ b) (e : b ⟶ c) (x : 𝟙 b ⟶ T) :
    h ◁ (((λ_ R).inv ≫ x ▷ R) ▷ e) = ((ρ_ h).inv ▷ (R ≫ e)) ≫ (h ◁ x) ▷ (R ≫ e) ≫
      ((α_ h T (R ≫ e)).hom ≫ h ◁ (α_ T R e).inv) := by
  bicategory

/-- A cell after the first torus of a row, read with that torus before the row. -/
theorem whiskered_shift {T R R' : b ⟶ b} (h : a ⟶ b) (e : b ⟶ c) (y : R ⟶ R') :
    h ◁ ((T ◁ y) ▷ e) = (h ◁ (α_ T R e).hom ≫ (α_ h T (R ≫ e)).inv) ≫
      (h ≫ T) ◁ (y ▷ e) ≫ ((α_ h T (R' ≫ e)).hom ≫ h ◁ (α_ T R' e).inv) := by
  bicategory

end Bicategory

section Shift

variable {X Y Z : CobBicat 1} (h : X ⟶ Y) (T R : Y ⟶ Y) (e : Y ⟶ Z)

/-- The first 1-cell of a row taken into the part before it. -/
abbrev shiftDiffeo : CollarDiffeo ((h ≫ T) ≫ (R ≫ e)) (h ≫ ((T ≫ R) ≫ e)) :=
  (assocDiffeo h T (R ≫ e)).trans (glueDiffeo (CollarDiffeo.refl h) (assocDiffeo T R e).symm)

/-- The first 1-cell keeps its place. -/
theorem shiftDiffeo_first (w : BordismB.carrier T) :
    shiftDiffeo h T R e (glueL (glue h T) (glue R e) (glueR h T w)) =
      glueR h (glue (glue T R) e) (glueL (glue T R) e (glueL T R w)) := by
  refine (congrArg _ (assocDiffeo_middle h T (R ≫ e) w)).trans
    ((glueDiffeo_glueR _ _ _).trans (congrArg _ ?_))
  exact (congrArg _ (assocDiffeo_left T R e w).symm).trans (CollarDiffeo.symm_apply_apply _ _)

/-- The rest of the row keeps its place. -/
theorem shiftDiffeo_rest (z : BordismB.carrier R) :
    shiftDiffeo h T R e (glueR (glue h T) (glue R e) (glueL R e z)) =
      glueR h (glue (glue T R) e) (glueL (glue T R) e (glueR T R z)) := by
  refine (congrArg _ (assocDiffeo_right h T (R ≫ e) (glueL R e z))).trans
    ((glueDiffeo_glueR _ _ _).trans (congrArg _ ?_))
  exact (congrArg _ (assocDiffeo_middle T R e z).symm).trans (CollarDiffeo.symm_apply_apply _ _)

/-- The mapping cylinder of the shift is the composite of the two associators. -/
theorem mapCyl_shiftDiffeo :
    (α_ h T (R ≫ e)).hom ≫ h ◁ (α_ T R e).inv = (mapCyl (shiftDiffeo h T R e)).hom :=
  (congrArg ((α_ h T (R ≫ e)).hom ≫ ·)
    (mapCyl_whiskerLeft h (assocDiffeo T R e).symm)).trans (mapCyl_trans_hom _ _)

variable {T R}

/-- A cell inserted at the first place is the cell whiskered. -/
theorem insert_first_eq (x : 𝟙 Y ⟶ T) :
    h ◁ (((λ_ R).inv ≫ x ▷ R) ▷ e) =
      Class.vcomp (Class.ofDiffeo (glueDiffeo
          (rightUnitDiffeo (M := X.as) (N := Y.as) h 1 one_pos).symm (CollarDiffeo.refl (R ≫ e))))
        (Class.vcomp (Class.hglue (Class.hglue (Class.id h) x) (Class.id (R ≫ e)))
          (Class.ofDiffeo (shiftDiffeo h T R e))) :=
  (whiskered_insert h e x).trans (congrArg₂
    (fun u v => Class.vcomp u (Class.vcomp
      (Class.hglue (Class.hglue (Class.id h) x) (Class.id (R ≫ e))) v))
    (mapCyl_whiskerRight _ _) (mapCyl_shiftDiffeo h T R e))

variable {R' : Y ⟶ Y}

/-- A whiskered cell after the first 1-cell is whiskered with that 1-cell before it. -/
theorem shift_step_eq (y : R ⟶ R') {A B : BordismB X.as Z.as}
    {p : CollarDiffeo ((h ≫ T) ≫ (R ≫ e)) A} {M : Class A B}
    {q : CollarDiffeo B ((h ≫ T) ≫ (R' ≫ e))}
    (hy : (h ≫ T) ◁ (y ▷ e) = Class.vcomp (Class.ofDiffeo p) (Class.vcomp M (Class.ofDiffeo q))) :
    h ◁ ((T ◁ y) ▷ e) = Class.vcomp (Class.ofDiffeo ((shiftDiffeo h T R e).symm.trans p))
      (Class.vcomp M (Class.ofDiffeo (q.trans (shiftDiffeo h T R' e)))) := by
  have hA : h ◁ (α_ T R e).hom ≫ (α_ h T (R ≫ e)).inv = (mapCyl (shiftDiffeo h T R e)).inv := by
    have : mapCyl (shiftDiffeo h T R e) =
        α_ h T (R ≫ e) ≪≫ whiskerLeftIso h (α_ T R e).symm :=
      Iso.ext (mapCyl_shiftDiffeo h T R e).symm
    rw [this]
    rfl
  refine (whiskered_shift h e y).trans ?_
  rw [hA, hy, mapCyl_shiftDiffeo]
  show Class.vcomp (Class.ofDiffeo (shiftDiffeo h T R e).symm)
    (Class.vcomp (Class.vcomp (Class.ofDiffeo p) (Class.vcomp M (Class.ofDiffeo q)))
      (Class.ofDiffeo (shiftDiffeo h T R' e))) = _
  rw [← Class.vcomp_ofDiffeo (shiftDiffeo h T R e).symm p,
    ← Class.vcomp_ofDiffeo q (shiftDiffeo h T R' e)]
  simp only [Class.vcomp_assoc]

end Shift

variable {I : BuildInput} {X Z : (BordismBicat 1).carrier}

/-- **An insertion is `ε†` whiskered**: read through isomorphisms of source and target, the one of
the target carrying the new handle to its copy. -/
theorem exists_insertAt_eq (e : I.data.obj ⟶ Z) :
    ∀ (g i : ℕ) (hi : i ≤ g) (h : X ⟶ I.data.obj),
    ∃ (h' : BordismB X.as circle) (l : BordismB circle Z.as)
      (p : CollarDiffeo (glue h (glue (towerValue I.data g) e))
        (glue (glue h' (BordismB.cylinder circle)) l))
      (q : CollarDiffeo (glue (glue h' (torusValue I.data)) l)
        (glue h (glue (towerValue I.data (g + 1)) e))),
      h ◁ (insertAt I.data g i ▷ e) = Class.vcomp (Class.ofDiffeo p)
          (Class.vcomp (Class.hglue (Class.hglue (Class.id h') (classTimeReverse I.epsilon))
            (Class.id l)) (Class.ofDiffeo q)) ∧
        ∀ w, q (glueL (glue h' (torusValue I.data)) l (glueR h' (torusValue I.data) w)) =
          glueR h (glue (towerValue I.data (g + 1)) e) (glueL (towerValue I.data (g + 1)) e
            (towerHandle I.data (g + 1) ⟨i, Nat.lt_succ_of_le hi⟩ w))
  | g, 0, _, h =>
    ⟨h, glue (towerValue I.data g) e, _, _,
      insert_first_eq h e I.data.epsilonDagger, fun w => shiftDiffeo_first h _ _ e w⟩
  | g + 1, i + 1, hi, h => by
    obtain ⟨h', l, p, q, hpq, hq⟩ := exists_insertAt_eq e g i (Nat.succ_le_succ_iff.1 hi)
      (h ≫ torus I.data)
    exact ⟨h', l, _, _, shift_step_eq h e (insertAt I.data g i) hpq,
      fun w => (congrArg (shiftDiffeo h (torus I.data) (tower I.data (g + 1)) e) (hq w)).trans
        (shiftDiffeo_rest h _ _ e _)⟩
termination_by structural _ i => i

variable (I)

/-- A torus inserted in the closed row after the first `i`. -/
abbrev insertCell (g i : ℕ) : Class (surfaceValue I.data g) (surfaceValue I.data (g + 1)) :=
  I.data.unit ◁ (insertAt I.data g i ▷ I.data.counit)

/-- The torus `i + 1` of the closed row removed. -/
abbrev removeCell (g i : ℕ) : Class (surfaceValue I.data (g + 1)) (surfaceValue I.data g) :=
  I.data.unit ◁ (removeAt I.data g i ▷ I.data.counit)

variable {I}

/-- **The belt of an inserted torus** is the longitude of its copy in the closed row. -/
theorem hasBelt_insertCell (hI : I.IsCircleInput) {ι : I.mul.carrier → ℂ}
    (hW : IsStandardPants (I.mul : BordismB (circle.sum circle) circle) ι) {g i : ℕ} (hi : i ≤ g)
    {W : BordismB (toSurface (surfaceValue I.data g)) (toSurface (surfaceValue I.data (g + 1)))}
    (hWc : toClass (Hom.mk W) = insertCell I g i) :
    Handle.HasBelt W (Generation.surfaceEquiv (surfaceValue I.data (g + 1)) ''
      (surfaceHandle I.data (g + 1) ⟨i, Nat.lt_succ_of_le hi⟩ '' handleLongitude I.mul ι)) := by
  obtain ⟨h', l, p, q, hpq, hq⟩ := exists_insertAt_eq I.data.counit g i hi I.data.unit
  refine Eq.mp ?_ (Generation.hasBelt_epsilonDagger hI hW h' l p q (hWc.trans hpq))
  refine congrArg (fun c => Handle.HasBelt W (Generation.surfaceEquiv _ '' c)) ?_
  refine (congrArg _ (image_image _ _ _)).trans ((image_image _ _ _).trans ?_)
  exact image_congr fun w _ => hq w

/-- **An insertion reversed** is the removal. -/
theorem cellReverse_insertAt (hI : I.IsCircleInput) :
    ∀ {g i : ℕ}, i ≤ g → cellReverse (insertAt I.data g i) = removeAt I.data g i
  | g, 0, _ => by
    refine (cellReverse_comp _ _).trans (congrArg₂ Class.vcomp ?_
      (cellReverse_inv ((cellReversal 1).rev_leftUnitor _)))
    exact (cellReverse_whiskerRight _ _).trans
      (congrArg (· ▷ tower I.data g) (I.isReversedData hI.rev_assoc hI.rev_twist).rev_epsilonDagger)
  | g + 1, i + 1, hi =>
    (cellReverse_whiskerLeft _ _).trans
      (congrArg (torus I.data ◁ ·) (cellReverse_insertAt hI (Nat.succ_le_succ_iff.1 hi)))

/-- **The inserted torus reversed** is the removed one. -/
theorem classTimeReverse_insertCell (hI : I.IsCircleInput) {g i : ℕ} (hi : i ≤ g) :
    classTimeReverse (insertCell I g i) = removeCell I g i :=
  (cellReverse_whiskerLeft I.data.unit _).trans (congrArg (I.data.unit ◁ ·)
    ((cellReverse_whiskerRight _ _).trans
      (congrArg (· ▷ I.data.counit) (cellReverse_insertAt hI hi))))

end BordismPresentation.Action
