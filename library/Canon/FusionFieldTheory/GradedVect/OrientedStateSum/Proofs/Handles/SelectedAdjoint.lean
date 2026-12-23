/-
The selected label at the regular bimodule category is right adjoint to the disc of its cap.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.SelectedLabels
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Normalisation.SphereValue
import Canon.Lemmas.FusionFieldTheory.Boundary.LinearHoms
import Canon.Lemmas.TensorCat.ModuleAdjoint.AdjointChain
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.TensorAdjunction

/-!
# The two halves of a disc at the selected label

The cap of a selection by loops gives a label `s` of the disc out of the vector spaces. The
selected label, transposed to a label `t` into the vector spaces, has non-zero value after `s`, so
there is a non-zero transformation to it from a right adjoint of `s`. As both have only scalar
transformations of themselves, `t` is right adjoint to `s`: the two halves of a disc.

## Main results

* `FusionFieldTheory.Handles.finrank_hom_of_adjunction`: transformations out of a right adjoint.
* `FusionFieldTheory.Handles.nonempty_adjunction_of_scalar`: a right adjoint from scalar
  transformations.
* `FusionFieldTheory.Handles.exists_disc_adjunction`: **the halves of a disc.**
* `FusionFieldTheory.Handles.exists_adjunction_transpose_label`: **at the transpose of the selected
  label.**
-/

open CategoryTheory Module MonoidalCategory TensorCat TensorCat.FinBimodCat TensorCat.VecG
open scoped Bicategory

noncomputable section

namespace FusionFieldTheory.Handles

open Boundary

open TensorCat.FinTensorCat (vect)

universe w₁ v₁ u₁

variable {k : Type} [Field k] {Q : FinBimodCat k (vect k) (vect k)}
  {s : regular (vect k) ⟶ Q} {t : Q ⟶ regular (vect k)}

/-- The transformations out of a right adjoint of `s` are the values at the unit after `s`. -/
theorem finrank_hom_of_adjunction (a : Bicategory.Adjunction s t) (b : Q ⟶ regular (vect k)) :
    finrank k (t ⟶ b) = finrank k ((show FGModuleCat.{0} k from
      (s ≫ b).toFunctor.obj (𝟙_ (FGModuleCat.{0} k)))) := by
  let o : FinBimodCat k (vect k) (vect k) := regular (vect k)
  let V : FGModuleCat.{0} k := (s ≫ b).toFunctor.obj (𝟙_ (FGModuleCat.{0} k))
  let F := evalUnit (k := k) o
  have := isEquivalence_evalUnit_vect (k := k) o
  have : F.Additive := ⟨rfl⟩
  have : F.Linear k := ⟨fun _ _ => rfl⟩
  let e₁ : (t ⟶ b) ≃ₗ[k] (t ≫ 𝟙 o ⟶ b) :=
    Linear.homCongr k (Bicategory.rightUnitor t).symm (Iso.refl b)
  let e₂ : (t ≫ 𝟙 o ⟶ b) ≃ₗ[k] (𝟙 o ⟶ s ≫ b) :=
    { a.homEquiv₁.symm with
      map_add' := fun x y => by
        have h : s ◁ (x + y) = (s ◁ x + s ◁ y : s ≫ t ≫ 𝟙 o ⟶ s ≫ b) :=
          (Bicategory.precomp o s).map_add (f := x) (g := y)
        simp only [Equiv.toFun_as_coe, Bicategory.Adjunction.homEquiv₁_symm_apply, h,
          Preadditive.comp_add]
      map_smul' := fun r x => by
        have h : s ◁ (r • x) = r • (s ◁ x : s ≫ t ≫ 𝟙 o ⟶ s ≫ b) :=
          (Bicategory.precomp o s).map_smul (f := x) r
        simp only [Equiv.toFun_as_coe, Bicategory.Adjunction.homEquiv₁_symm_apply, h,
          Linear.comp_smul, RingHom.id_apply] }
  let e₃ : (𝟙 o ⟶ s ≫ b) ≃ₗ[k] (𝟙_ (FGModuleCat.{0} k) ⟶ V) :=
    LinearEquiv.ofBijective (F.mapLinearMap k (X := 𝟙 o) (Y := s ≫ b))
      ⟨F.map_injective, F.map_surjective⟩
  let e₄ : ∀ W : FGModuleCat.{0} k, (𝟙_ (FGModuleCat.{0} k) ⟶ W) ≃ₗ[k] W := fun W =>
    { toFun := fun f => f.hom.hom (1 : k)
      invFun := fun v => FGModuleCat.ofHom (LinearMap.toSpanSingleton k W v)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun f => FGModuleCat.hom_ext (LinearMap.ext_ring (one_smul k _))
      right_inv := fun v => one_smul k v }
  exact (e₁.trans (e₂.trans (e₃.trans (e₄ V)))).finrank_eq

/-- A functor with scalar transformations of itself which has a non-zero one from the right
adjoint of `s`, itself with a line of them, is right adjoint to `s`. -/
theorem nonempty_adjunction_of_scalar [PerfectField k] [IsSemisimple Q.carrier]
    {t' : Q ⟶ regular (vect k)}
    (a : Bicategory.Adjunction s t') (h₁ : finrank k (t' ⟶ t') = 1)
    (h₂ : finrank k (t' ⟶ t) ≠ 0) (hend : ∀ x : t ⟶ t, ∃ r : k, x = r • 𝟙 t) :
    Nonempty (Bicategory.Adjunction s t) := by
  have : IsSemisimple (regular (vect k)).carrier :=
    (FinTensorCat.isSeparable_vect (k := k)).2.1.toIsSemisimple
  obtain ⟨x, hx⟩ : ∃ x : t' ⟶ t, x ≠ 0 := by
    by_contra! hx
    have : Subsingleton (t' ⟶ t) := ⟨fun u v => (hx u).trans (hx v).symm⟩
    exact h₂ Module.finrank_zero_of_subsingleton
  obtain ⟨g, hg⟩ := Dualizable.exists_bimodule_regular FinTensorCat.isSeparable_vect
    FinTensorCat.isSeparable_vect x
  obtain ⟨α, hα⟩ := (finrank_eq_one_iff_of_nonzero' (𝟙 t') fun h0 => hx (by
    rw [← Category.id_comp x, h0, Limits.zero_comp])).1 h₁ (x ≫ g)
  obtain ⟨β, hβ⟩ := hend (g ≫ x)
  have hα₁ : α = 1 := smul_left_injective k hx (show α • x = (1 : k) • x by
    calc α • x = (α • 𝟙 t') ≫ x := by rw [Linear.smul_comp, Category.id_comp]
      _ = x := by rw [hα, Category.assoc, hg]
      _ = (1 : k) • x := (one_smul k x).symm)
  have hβ₁ : β = 1 := smul_left_injective k hx (show β • x = (1 : k) • x by
    calc β • x = x ≫ (β • 𝟙 t) := by rw [Linear.comp_smul, Category.comp_id]
      _ = x := by rw [← hβ, hg]
      _ = (1 : k) • x := (one_smul k x).symm)
  let j : t' ≅ t := ⟨x, g, by rw [← hα, hα₁, one_smul], by rw [hβ, hβ₁, one_smul]⟩
  exact ⟨Canon.BicatAdjunction.ofIsoRight a j⟩

variable [IsAlgClosed k] [CharZero k] {G : Type} [Group G] [Finite G]
  {ω : groupCohomology.mulCocycles₃ G kˣ} {E : FinTensorCat.{0, 0, 1} k}
  {B : Type u₁} [Bicategory.{w₁, v₁} B]
  {P : FinTensorCat.Product (VecG.finTensorCat k ω) (VecG.finTensorCat k ω).mop E}
  {R : Dualizable.TCReading k B} {c : FinBimodCat k (vect k) E}
  {adj : R.one c ⊣ R.one P.evaluation} {X : R.pt (vect k) ⟶ R.pt E} {φ : R.one c ⟶ X}
  {ε : X ≫ R.one P.evaluation ⟶ 𝟙 (R.pt (vect k))} {h : CircleHalves P R adj φ ε}
  {A : G → (h.left ≫ h.right ⟶ h.left ≫ h.right)}

/-- **The halves of a disc.** The selected label, read as a label into the vector spaces with only
scalar transformations of itself, is right adjoint to the label of the disc of the cap. -/
theorem exists_disc_adjunction (S : Boundary.LoopSelection h A) (cQ : Composite c P.evaluation Q)
    (ht : R.two S.label ▷ R.one P.evaluation ≫ h.adj'.counit =
      (R.comp cQ).hom ≫ R.two t ≫ (R.unit (vect k)).hom)
    (hend : ∀ x : t ⟶ t, ∃ a : k, x = a • 𝟙 t) :
    ∃ s : regular (vect k) ⟶ Q, R.two s = (R.unit _).hom ≫ S.cap.unit ≫ (R.comp cQ).hom ∧
      Nonempty (Bicategory.Adjunction s t) := by
  have hV := Dualizable.isSplitSeparable_finTensorCat_vecG (k := k) ω
  have : IsSemisimple (VecG.finTensorCat k ω).carrier := hV.separable.2.1.toIsSemisimple
  have := Boundary.simple_unit_vecG (k := k) ω
  have hE : IsSeparable k E.carrier :=
    Separable.isSeparable_product P hV.separable (FinTensorCat.isSeparable_mop _ hV.separable)
  have hs := Dualizable.exists_eq_smul_id_product P hV.scalar
    (Dualizable.exists_eq_smul_id_mop hV.scalar)
  obtain ⟨s, hs'⟩ := R.exists_two ((R.unit _).hom ≫ S.cap.unit ≫ (R.comp cQ).hom)
  have := Boundary.isSemisimple_composite_evaluation P R S.cap hE hs hV.scalar cQ
  have : IsSemisimple (regular (vect k)).carrier :=
    (FinTensorCat.isSeparable_vect (k := k)).2.1.toIsSemisimple
  obtain ⟨t', ⟨a⟩⟩ := FinBimodCat.exists_rightAdjoint_of_isSemisimple s
  have h₁ : finrank k (t' ⟶ t') = 1 := (finrank_hom_of_adjunction a t').trans
    (Normalisation.finrank_comp_unit_label_rightAdjoint P R hE hs hV.scalar S.cap cQ hs' a)
  -- the value of the selected label after the disc
  obtain ⟨i⟩ : Nonempty (s ≫ t ≅ S.value) := R.two_eq_iff.1 (by
    rw [R.two_comp, hs', Category.assoc, Category.assoc, ← cancel_epi (R.unit _).inv,
      ← cancel_mono (R.unit _).hom, Category.assoc, Category.assoc, Category.assoc,
      Category.assoc, Iso.inv_hom_id_assoc, ← ht, S.cap_label, Category.assoc])
  have h₂ : finrank k (t' ⟶ t) ≠ 0 := by
    rw [finrank_hom_of_adjunction a t]
    exact fun h0 => S.finrank_value ((FGModuleCat.isoToLinearEquiv
      ((evalUnit (regular (vect k))).mapIso i)).finrank_eq.symm.trans h0)
  exact ⟨s, hs', nonempty_adjunction_of_scalar a h₁ h₂ hend⟩

/-- **The halves of a disc at the transpose of the selected label**, for every transposition into
the regular bimodule category along the counit of the halves. -/
theorem exists_adjunction_transpose_label (S : Boundary.LoopSelection h A)
    (cQ : Composite c P.evaluation Q) (T : (c ⟶ c) ≌ (Q ⟶ regular (vect k)))
    [T.functor.Linear k]
    (hTR : ∀ Y, R.two Y ▷ R.one P.evaluation ≫ h.adj'.counit =
      (R.comp cQ).hom ≫ R.two (T.functor.obj Y) ≫ (R.unit (vect k)).hom) :
    ∃ s : regular (vect k) ⟶ Q, R.two s = (R.unit _).hom ≫ S.cap.unit ≫ (R.comp cQ).hom ∧
      Nonempty (Bicategory.Adjunction s (T.functor.obj S.label)) := by
  obtain ⟨T', -, hT', -, hsel, -⟩ := exists_regular_selected_label S cQ
  obtain ⟨σ, r, -, hr, hspan, -⟩ := hsel (Iso.refl _)
  have : T'.functor.Linear k := hT'
  refine exists_disc_adjunction S cQ (hTR _) fun x => ?_
  obtain ⟨y, rfl⟩ := T.functor.map_surjective x
  obtain ⟨a, ha⟩ := hspan (T'.functor.map y ≫ σ)
  have hy : T'.functor.map y = T'.functor.map (a • 𝟙 S.label) := by
    rw [Functor.map_smul, T'.functor.map_id, ← Category.comp_id (T'.functor.map y), ← hr,
      ← Category.assoc, ha, Linear.smul_comp]
  exact ⟨a, by rw [T'.functor.map_injective hy, Functor.map_smul, T.functor.map_id]⟩

end FusionFieldTheory.Handles
