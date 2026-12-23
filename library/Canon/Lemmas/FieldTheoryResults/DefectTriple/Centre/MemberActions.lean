/-
Pointed actions on two parts glue over their intersection.
-/
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Centre.ArrowActions
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Centre.MemberGlue

/-!
# Pointed actions on two parts

Let pointed actions be pushed along all edges of the parameters.  If families of pointed actions
on two parts extend to a part that contains both and all of them on the intersection are final,
final ones on the large part are those that are final on the two parts, once these have finals.

## Main results

* `FieldTheoryResults.DefectTriple.PartActions.isStronglyFinal_of_two`.
* `FieldTheoryResults.DefectTriple.PartActions.exists_isStronglyFinal_two`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Opposite InfinityCat ChainFactorization

noncomputable section

namespace FieldTheoryResults.DefectTriple.PartActions

open Squares (classSections)

variable {E D V K : SSet.{u}} (p : E ⟶ NFin.{u}) (q : V ⟶ NFin.{u}) (t₀ : D ⟶ E) (B : E ⟶ V)
  (π : K ⟶ D)

/-- Being a pointed action on a part. -/
abbrev IsActionOn (L : K.Subcomplex) (g : nerve SmallFamily.{u} ⊗ (L : SSet.{u}) ⟶ V) : Prop :=
  IsPointedAction q (inertOver p ((L.ι ≫ π) ≫ t₀)) Set.univ g

/-- The pointed actions on a part. -/
abbrev actions (L : K.Subcomplex) :
    ((ihom (nerve SmallFamily.{u} ⊗ (L : SSet.{u}))).obj V).Subcomplex :=
  classSections (nerve SmallFamily.{u} ◁ t₀ ≫ smashProj smallEnvelope p) q
    (nerveEquiv.symm smallModule.{u}) (t₀ ≫ B) (L.ι ≫ π) (IsActionOn p q t₀ π L)

variable {p q t₀ B π}

local instance : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))

/-- Naturally equivalent maps are pointed actions together. -/
theorem isPointedAction_of_areNaturallyEquivalent {L : SSet.{u}} [InnerFibration q]
    {N M : Set (L _⦋1⦌)} (g g' : nerve SmallFamily.{u} ⊗ L ⟶ V) (h : AreNaturallyEquivalent g g')
    (hg : IsPointedAction q N M g) : IsPointedAction q N M g' :=
  ⟨fun e l hl he => IsCoCartesianEdge.of_areNaturallyEquivalent inferInstance h (hg.1 e l hl he),
    fun x hx l hl => IsCoCartesianEdge.of_areNaturallyEquivalent inferInstance h (hg.2 x hx l hl)⟩

/-- Pointed actions restrict to smaller parts. -/
theorem isActionOn_restrict {L L' : K.Subcomplex} (hle : L ≤ L')
    (g : nerve SmallFamily.{u} ⊗ (L' : SSet.{u}) ⟶ V) (hg : IsActionOn p q t₀ π L' g) :
    IsActionOn p q t₀ π L (nerve SmallFamily.{u} ◁ Subcomplex.homOfLE hle ≫ g) :=
  hg.comp _ (fun _ hl => hl) fun _ _ => trivial

/-- Restriction of pointed actions to smaller parts. -/
abbrev restrict {L L' : K.Subcomplex} (hle : L ≤ L') :
    (actions p q t₀ B π L' : SSet.{u}) ⟶ (actions p q t₀ B π L : SSet.{u}) :=
  classRestrict (Subcomplex.homOfLE hle) rfl fun g _ hg => isActionOn_restrict hle g hg

/-- Pointed actions on each of two parts. -/
abbrev IsActionOnBoth (A₁ A₂ : K.Subcomplex)
    (g : nerve SmallFamily.{u} ⊗ ((A₁ ⊔ A₂ : K.Subcomplex) : SSet.{u}) ⟶ V) : Prop :=
  IsActionOn p q t₀ π A₁ (nerve SmallFamily.{u} ◁ Subcomplex.homOfLE le_sup_left ≫ g) ∧
    IsActionOn p q t₀ π A₂ (nerve SmallFamily.{u} ◁ Subcomplex.homOfLE le_sup_right ≫ g)

/-- Trivial fibrations are surjective on vertices. -/
theorem exists_vertex_of_trivialFibration {X S : SSet.{u}} {f : X ⟶ S}
    (hf : SSet.trivialFibrations f) (b : S _⦋0⦌) : ∃ a : X _⦋0⦌, f.app _ a = b := by
  obtain ⟨r, hr⟩ := exists_section_of_trivialFibrations hf
  exact ⟨r.app _ b, ConcreteCategory.congr_hom (NatTrans.congr_app hr _) b⟩

variable [InnerFibration q] (hB : B ≫ q = p) {A A₁ A₂ : K.Subcomplex} (h₁ : A₁ ≤ A) (h₂ : A₂ ≤ A)
  (hext : HasExtensions q
    (nerve SmallFamily.{u} ◁ (A.ι ≫ π) ≫ nerve SmallFamily.{u} ◁ t₀ ≫
      smashProj smallEnvelope p)
    (nerve SmallFamily.{u} ◁ Subcomplex.homOfLE (sup_le h₁ h₂)) (IsActionOn p q t₀ π A)
    (IsActionOnBoth (p := p) (q := q) (t₀ := t₀) (π := π) A₁ A₂)
    (lift (SSet.const (nerveEquiv.symm smallModule.{u})) (𝟙 _))
    (lift (SSet.const (nerveEquiv.symm smallModule.{u})) (𝟙 _))
    (Subcomplex.homOfLE (sup_le h₁ h₂)) ((A.ι ≫ π) ≫ t₀ ≫ B))
  (hzero : ∀ v : (actions p q t₀ B π (A₁ ⊓ A₂) : SSet.{u}) _⦋0⦌, IsStronglyFinal v)

omit [InnerFibration q] in
/-- Pointed actions on a part give pointed actions on both parts. -/
theorem isActionOnBoth_restrict (g : nerve SmallFamily.{u} ⊗ (A : SSet.{u}) ⟶ V)
    (hg : IsActionOn p q t₀ π A g) :
    IsActionOnBoth (p := p) (q := q) (t₀ := t₀) (π := π) A₁ A₂
      (nerve SmallFamily.{u} ◁ Subcomplex.homOfLE (sup_le h₁ h₂) ≫ g) := by
  refine ⟨?_, ?_⟩
  · rw [← MonoidalCategory.whiskerLeft_comp_assoc, Subcomplex.homOfLE_comp]
    exact isActionOn_restrict h₁ g hg
  · rw [← MonoidalCategory.whiskerLeft_comp_assoc, Subcomplex.homOfLE_comp]
    exact isActionOn_restrict h₂ g hg

omit [InnerFibration q] in
/-- Restriction to a part factors through both parts. -/
theorem lift_restrict_eq {L L' L'' : K.Subcomplex}
    {P' : (nerve SmallFamily.{u} ⊗ (L' : SSet.{u}) ⟶ V) → Prop}
    {P'' : (nerve SmallFamily.{u} ⊗ (L : SSet.{u}) ⟶ V) → Prop}
    (hle : L ≤ L') (hle' : L' ≤ L'') (hP') (hP'')
    (w : (actions p q t₀ B π L'' : SSet.{u}) _⦋0⦌) :
    lift (𝟙 _) (SSet.const ((restrict (hle.trans hle')).app _ w)) ≫ uncurry (Subcomplex.ι _) =
      lift (𝟙 _) (SSet.const ((classRestrict (P' := P'') (t' := L.ι ≫ π) (Subcomplex.homOfLE hle) rfl
        hP'').app _
        ((classRestrict (P' := P') (t' := L'.ι ≫ π) (Subcomplex.homOfLE hle') rfl hP').app _ w))) ≫
        uncurry (Subcomplex.ι _) := by
  refine (lift_classRestrict _ _ _ _).trans (Eq.symm ?_)
  refine (lift_classRestrict _ _ _ _).trans ((congrArg (_ ◁ _ ≫ ·)
    (lift_classRestrict _ _ _ _)).trans ?_)
  rw [← MonoidalCategory.whiskerLeft_comp_assoc, Subcomplex.homOfLE_comp]

omit [InnerFibration q] in
include hB in
/-- The algebra lies over the index at the module colour. -/
theorem comp_eq_lift_smashProj : (t₀ ≫ B) ≫ q =
    lift (SSet.const (nerveEquiv.symm smallModule.{u})) (𝟙 D) ≫
      nerve SmallFamily.{u} ◁ t₀ ≫ smashProj smallEnvelope p := by
  rw [Category.assoc, hB, lift_whiskerLeft_assoc, Category.id_comp]
  conv_lhs => rw [← smallModule_comp_smashProj p]
  rw [comp_lift_assoc, Category.comp_id]
  exact congrArg (fun a => lift a t₀ ≫ smashProj smallEnvelope p) (comp_const _ _)

include hB hext hzero in
/-- **A pointed action is final when it is on both parts.** -/
theorem isStronglyFinal_of_two (w : (actions p q t₀ B π A : SSet.{u}) _⦋0⦌)
    (hw₁ : IsStronglyFinal ((restrict h₁).app _ w))
    (hw₂ : IsStronglyFinal ((restrict h₂).app _ w)) : IsStronglyFinal w := by
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  have hr := trivialFibrations_classRestrict (m := nerveEquiv.symm smallModule.{u})
    (B := t₀ ≫ B) (u := nerve SmallFamily.{u} ◁ t₀ ≫ smashProj smallEnvelope p) (q := q)
    (P := IsActionOn p q t₀ π A) (P' := IsActionOnBoth (p := p) (q := q) (t₀ := t₀) (π := π) A₁ A₂)
    (Subcomplex.homOfLE (sup_le h₁ h₂)) (t := A.ι ≫ π) (t' := (A₁ ⊔ A₂).ι ≫ π) rfl
    (fun g _ hg => isActionOnBoth_restrict h₁ h₂ g hg) hext
  refine IsStronglyFinal.of_trivialFibration hr (isStronglyFinal_of_pieces (fun _ _ h => h.1)
    (fun _ _ h => h.2) (fun g _ hg => isActionOn_restrict inf_le_left g hg)
    (fun g _ hg => isActionOn_restrict inf_le_right g hg) (fun g a b => ⟨a, b⟩)
    (comp_eq_lift_smashProj hB) hzero _ ?_ ?_)
  · exact (congrArg IsStronglyFinal (relativeSections_ext
      (lift_restrict_eq le_sup_left (sup_le h₁ h₂) _ _ w))).mp hw₁
  · exact (congrArg IsStronglyFinal (relativeSections_ext
      (lift_restrict_eq le_sup_right (sup_le h₁ h₂) _ _ w))).mp hw₂

include hB hext hzero in
/-- **Finals on both parts give one on the large part, and its finals are final on both.** -/
theorem exists_isStronglyFinal_two
    (h : ∃ w : (actions p q t₀ B π A₁ : SSet.{u}) _⦋0⦌, IsStronglyFinal w)
    (h' : ∃ w : (actions p q t₀ B π A₂ : SSet.{u}) _⦋0⦌, IsStronglyFinal w) :
    (∃ w : (actions p q t₀ B π A : SSet.{u}) _⦋0⦌, IsStronglyFinal w) ∧
      ∀ w : (actions p q t₀ B π A : SSet.{u}) _⦋0⦌, IsStronglyFinal w →
        IsStronglyFinal ((restrict h₁).app _ w) ∧ IsStronglyFinal ((restrict h₂).app _ w) := by
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  have hr := trivialFibrations_classRestrict (m := nerveEquiv.symm smallModule.{u})
    (B := t₀ ≫ B) (u := nerve SmallFamily.{u} ◁ t₀ ≫ smashProj smallEnvelope p) (q := q)
    (P := IsActionOn p q t₀ π A) (P' := IsActionOnBoth (p := p) (q := q) (t₀ := t₀) (π := π) A₁ A₂)
    (Subcomplex.homOfLE (sup_le h₁ h₂)) (t := A.ι ≫ π) (t' := (A₁ ⊔ A₂).ι ≫ π) rfl
    (fun g _ hg => isActionOnBoth_restrict h₁ h₂ g hg) hext
  refine ⟨?_, fun w hw => ?_⟩
  · obtain ⟨v, hv, -⟩ := exists_isStronglyFinal_of_pieces (π := π)
      (Q := IsActionOnBoth (p := p) (q := q) (t₀ := t₀) (π := π) A₁ A₂)
      (fun _ _ h => h.1) (fun _ _ h => h.2)
      (fun g _ hg => isActionOn_restrict inf_le_left g hg)
      (fun g _ hg => isActionOn_restrict inf_le_right g hg) (fun g a b => ⟨a, b⟩)
      (comp_eq_lift_smashProj hB) hzero isPointedAction_of_areNaturallyEquivalent h h'
    obtain ⟨w, hw⟩ := exists_vertex_of_trivialFibration hr v
    exact ⟨w, IsStronglyFinal.of_trivialFibration hr (hw.symm ▸ hv)⟩
  · obtain ⟨a, b⟩ := isStronglyFinal_pieces (fun _ _ h => h.1) (fun _ _ h => h.2)
      (fun g _ hg => isActionOn_restrict inf_le_left g hg)
      (fun g _ hg => isActionOn_restrict inf_le_right g hg) (fun g a b => ⟨a, b⟩)
      (comp_eq_lift_smashProj hB) hzero isPointedAction_of_areNaturallyEquivalent h h'
      (hw.app_of_trivialFibration hr)
    exact ⟨(congrArg IsStronglyFinal (relativeSections_ext
      (lift_restrict_eq le_sup_left (sup_le h₁ h₂) _ _ w))).mpr a,
      (congrArg IsStronglyFinal (relativeSections_ext
      (lift_restrict_eq le_sup_right (sup_le h₁ h₂) _ _ w))).mpr b⟩

end FieldTheoryResults.DefectTriple.PartActions

end
