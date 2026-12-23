/-
The two sides of the selected circle.
-/
import Canon.FusionFieldTheory.Proofs.Boundary.SelectedCounit
import Canon.FusionFieldTheory.Proofs.Extension.ConjugateCounit

/-!
# The sides of the selected circle

Let a pseudofunctor take `f` and `g` to conjugates of `c` and of the evaluation in a reading, a
counit of `g ⊣ f` to the conjugate of one of `ev ⊣ c`, and a cell `ψ` to the conjugate of the
circle. A counit of `g ⊣ f` moved by a symmetry of `ψ` is then over the conjugate of the functional
of the selected endomorphism as soon as it has the property which selects it. When that
endomorphism is a retract of one whose functional is the circle, and a unit of `c ⊣ ev` closes the
circle to the identity, a cell over the conjugate of this unit followed by the moved counit is the
identity.

* `FusionFieldTheory.Boundary.unit_comp_functional_eq_id`: the value of the selection.
* `FusionFieldTheory.Boundary.map₂_movedCounit_eq_of_selected`: **the selected upper side.**
* `FusionFieldTheory.Boundary.unit_comp_movedCounit_eq_id`: **the sides are inverse.**
-/

open CategoryTheory CategoryTheory.Limits Module TensorCat TensorCat.FinBimodCat
open scoped Bicategory

noncomputable section

namespace FusionFieldTheory.Boundary

open TensorCat.FinTensorCat (vect)
open MonoidalCategoryStruct (tensorUnit)

universe w₁ v₁ u₁ w₂ v₂ u₂

variable {k : Type} [Field k] {B : Type u₁} [Bicategory.{w₁, v₁} B] (R : Dualizable.TCReading k B)

/-- **The value of the selection.** A retract with non-zero value of an endomorphism whose value
is the identity has the identity as value. -/
theorem unit_comp_functional_eq_id [PerfectField k] {E : FinTensorCat.{0, 0, 1} k}
    {c : FinBimodCat k (vect k) E} {e : FinBimodCat k E (vect k)}
    {η : 𝟙 (R.pt (vect k)) ⟶ R.one c ≫ R.one e} {ε : R.one c ≫ R.one e ⟶ 𝟙 (R.pt (vect k))}
    {j Y : c ⟶ c} (σ : j ⟶ Y) [IsSplitMono σ] (hY : η ≫ R.two Y ▷ R.one e ≫ ε = 𝟙 _)
    {f₀ : regular (vect k) ⟶ regular (vect k)}
    (h₀ : η ≫ R.two j ▷ R.one e ≫ ε = (R.unit _).inv ≫ R.two f₀ ≫ (R.unit _).hom)
    (hne : finrank k ((show FGModuleCat.{0} k from
      f₀.toFunctor.obj (tensorUnit (FGModuleCat.{0} k)))) ≠ 0) :
    η ≫ R.two j ▷ R.one e ≫ ε = 𝟙 _ := by
  have h1 : finrank k ((show FGModuleCat.{0} k from
      BimoduleFunctor.toFunctor (𝟙 (regular (vect k))) |>.obj
        (tensorUnit (FGModuleCat.{0} k)))) = 1 :=
    Module.finrank_self k
  have hle := finrank_value_le R η ε σ h₀ (g := 𝟙 _) (by simp [hY, R.two_id])
  have := isEquivalence_evalUnit_vect (regular (vect k))
  obtain ⟨i⟩ := (fgModuleCat_nonempty_iso_iff_finrank_eq
    (show FGModuleCat.{0} k from f₀.toFunctor.obj (tensorUnit (FGModuleCat.{0} k)))
    (show FGModuleCat.{0} k from (BimoduleFunctor.toFunctor (𝟙 (regular (vect k)))).obj
      (tensorUnit (FGModuleCat.{0} k)))).2
      (le_antisymm hle (h1.trans_le (Nat.one_le_iff_ne_zero.2 hne)))
  rw [h₀, R.two_eq_iff.2 ⟨(evalUnit (regular (vect k))).preimageIso (X := f₀) (Y := 𝟙 _) i⟩,
    R.two_id]
  simp

variable {E : FinTensorCat.{0, 0, 1} k} {c : FinBimodCat k (vect k) E}
  {G : Type} [Group G] [Finite G] [PerfectField k]
  {ω : groupCohomology.mulCocycles₃ G kˣ} [IsSemisimple (VecG.finTensorCat k ω).carrier]
  (P : FinTensorCat.Product (VecG.finTensorCat k ω) (VecG.finTensorCat k ω).mop E)
  {C : Type u₂} [Bicategory.{w₂, v₂} C] (F : C ⥤ᵖ B) {x y : C} {f : x ⟶ y} {g : y ⟶ x}
  (e₀ : Bicategory.Equivalence (F.obj x) (R.pt (vect k)))
  (e₁ : Bicategory.Equivalence (F.obj y) (R.pt E))
  (i₁ : F.map f ≅ (e₀.hom ≫ R.one c) ≫ e₁.inv)
  (i₂ : F.map g ≅ e₁.hom ≫ R.one P.evaluation ≫ e₀.inv)

/-- **The selected upper side.** -/
theorem map₂_movedCounit_eq_of_selected (hE : IsSeparable k E.carrier)
    (hs : ∀ S : E.carrier, Simple S → ∀ x : S ⟶ S, ∃ a : k, x = a • 𝟙 S)
    (hC : ∀ S : (VecG.finTensorCat k ω).carrier, Simple S → ∀ x : S ⟶ S, ∃ a : k, x = a • 𝟙 S)
    (adj : R.one c ⊣ R.one P.evaluation) (adj' : R.one P.evaluation ⊣ R.one c)
    {V : R.one c ≫ R.one P.evaluation ⟶ 𝟙 (R.pt (vect k))}
    (hone : ∀ adj₁ : R.one c ⊣ R.one P.evaluation,
      (∀ f : regular (vect k) ⟶ regular (vect k),
        adj₁.unit ≫ V = (R.unit (vect k)).inv ≫ R.two f ≫ (R.unit (vect k)).hom →
          finrank k ((show FGModuleCat.{0} k from f.toFunctor.obj
            (tensorUnit (FGModuleCat.{0} k)))) ≠ 0) →
      adj₁.unit ≫ V = 𝟙 _)
    {Fixed : (c ⟶ c) → Prop} {j : c ⟶ c}
    (huniq : ∀ (l : c ⟶ c) (η : 𝟙 (R.pt (vect k)) ⟶ R.one c ≫ R.one P.evaluation),
      (∀ {Y : c ⟶ c} (τ : l ⟶ Y), τ ≠ 0 → IsSplitMono τ) →
      (∀ f : regular (vect k) ⟶ regular (vect k),
        η ≫ R.two l ▷ R.one P.evaluation ≫ adj'.counit =
            (R.unit (vect k)).inv ≫ R.two f ≫ (R.unit (vect k)).hom →
          finrank k ((show FGModuleCat.{0} k from f.toFunctor.obj
            (tensorUnit (FGModuleCat.{0} k)))) ≠ 0) →
      (∀ f : regular (vect k) ⟶ regular (vect k),
        η ≫ V = (R.unit (vect k)).inv ≫ R.two f ≫ (R.unit (vect k)).hom →
          finrank k ((show FGModuleCat.{0} k from f.toFunctor.obj
            (tensorUnit (FGModuleCat.{0} k)))) ≤ 1) →
      Fixed l → Nonempty (l ≅ j))
    {adj₁ : g ⊣ f}
    (h₁ : F.map₂ adj₁.counit = (conjugateMapCompIso F e₀ e₁ i₁ i₂).hom ≫
      e₀.hom ◁ (adj'.counit ▷ e₀.inv ≫ (λ_ e₀.inv).hom) ≫ e₀.unit.inv ≫ (F.mapId x).inv)
    {x' : x ⟶ x} {ψ : f ≫ g ⟶ x'} (t : F.map x' ≅ e₀.hom ≫ 𝟙 _ ≫ e₀.inv)
    (hψ : F.map₂ ψ ≫ t.hom =
      (conjugateMapCompIso F e₀ e₁ i₁ i₂).hom ≫ e₀.hom ◁ (V ▷ e₀.inv))
    (θ : f ≫ g ⟶ f ≫ g) [IsIso θ] (hθ : θ ≫ ψ = ψ) (adj₂ : g ⊣ f)
    (hfix : ∀ l : c ⟶ c, F.map₂ (θ ≫ adj₂.counit) = (conjugateMapCompIso F e₀ e₁ i₁ i₂).hom ≫
      e₀.hom ◁ ((R.two l ▷ R.one P.evaluation ≫ adj'.counit) ▷ e₀.inv ≫ (λ_ e₀.inv).hom) ≫
        e₀.unit.inv ≫ (F.mapId x).inv → Fixed l) :
    F.map₂ (θ ≫ adj₂.counit) = (conjugateMapCompIso F e₀ e₁ i₁ i₂).hom ≫
      e₀.hom ◁ ((R.two j ▷ R.one P.evaluation ≫ adj'.counit) ▷ e₀.inv ≫
        (λ_ e₀.inv).hom) ≫ e₀.unit.inv ≫ (F.mapId x).inv := by
  obtain ⟨θ', φ, hθ', hmoved⟩ := exists_movedCounit_conjugate F e₀ e₁ i₁ i₂ h₁ adj₂ θ
  obtain ⟨m, hm⟩ := R.exists_two φ.hom
  obtain ⟨m', h, h'⟩ := (R.isIso_two_iff m).1 (hm ▸ inferInstance)
  rw [← hm] at hmoved
  rw [hmoved, movedCounit_eq_of_selected R P hE hs hC adj adj' hone huniq θ'.hom
    (comp_eq_of_conjugate F e₀ e₁ i₁ i₂ hθ' t hψ hθ) h h'
    (fun l hl => hfix l (by rw [hmoved, hl]))]

omit [IsSemisimple (VecG.finTensorCat k ω).carrier] [PerfectField k] in
/-- **The sides are inverse.** A cell over the conjugate of a unit of `c ⊣ ev` whose value at `j`
is the identity, followed by one over the conjugate of the functional of `j`, is the identity. -/
theorem unit_comp_movedCounit_eq_id [(F.mapFunctor x x).Faithful]
    {adj : R.one c ⊣ R.one P.evaluation} {adj' : R.one P.evaluation ⊣ R.one c} {j : c ⟶ c}
    (hj : adj.unit ≫ R.two j ▷ R.one P.evaluation ≫ adj'.counit = 𝟙 _) {η : 𝟙 x ⟶ f ≫ g}
    (hη : F.map₂ η ≫ (conjugateMapCompIso F e₀ e₁ i₁ i₂).hom =
      (F.mapId x).hom ≫ e₀.unit.hom ≫ e₀.hom ◁ ((λ_ e₀.inv).inv ≫ adj.unit ▷ e₀.inv))
    {ε : f ≫ g ⟶ 𝟙 x}
    (hε : F.map₂ ε = (conjugateMapCompIso F e₀ e₁ i₁ i₂).hom ≫
      e₀.hom ◁ ((R.two j ▷ R.one P.evaluation ≫ adj'.counit) ▷ e₀.inv ≫ (λ_ e₀.inv).hom) ≫
        e₀.unit.inv ≫ (F.mapId x).inv) :
    η ≫ ε = 𝟙 (𝟙 x) := by
  apply (F.mapFunctor x x).map_injective
  change F.map₂ (η ≫ ε) = F.map₂ (𝟙 (𝟙 x))
  rw [PrelaxFunctor.map₂_comp, hε, reassoc_of% hη, PrelaxFunctor.map₂_id,
    ← Bicategory.whiskerLeft_comp_assoc, Category.assoc, ← Bicategory.comp_whiskerRight_assoc, hj]
  simp

end FusionFieldTheory.Boundary
