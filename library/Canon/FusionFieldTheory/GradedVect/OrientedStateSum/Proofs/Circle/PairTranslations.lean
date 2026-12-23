/-
Invertible cells of two regular boundaries are determined by their tensor product.
-/
import Canon.FusionFieldTheory.Proofs.Boundary.MiddleConjugates
import Canon.FusionFieldTheory.Proofs.Boundary.SelectedPairLoops

/-!
# Pairs of translations

An invertible cell of the regular boundary of `Vec_G^ω` is the translation by a line, and
external products of lines have one pair of degrees.  So, when the tensor product of two
boundaries that are regular up to invertible 1-morphisms is the regular boundary of the product
compatibly with the translations of either one, two invertible cells of these boundaries are
determined by their tensor product.

## Main results

* `FusionFieldTheory.Boundary.eq_of_tensor_map_eq`: **a pair of invertible cells is determined by
  its tensor product.**
-/

open CategoryTheory TensorCat TensorCat.FinBimodCat TensorCat.VecG
  CobordismLow.DimensionTwo.DualPart HigherCat
open scoped Bicategory

noncomputable section

namespace FusionFieldTheory.Boundary

open TensorCat.FinTensorCat (vect)

variable {T : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2} {hT : IsSymmetricMonoidalComplete T}

/-- Pairs of cells with equal tensor products have horizontal composites with equal tensor
products. -/
theorem tensor_map_pairComp_eq {a b c a' b' c' a'' b'' c'' : LabelBicat hT oneLabel}
    (w : TensorObj hT a b c) (w' : TensorObj hT a' b' c') (w'' : TensorObj hT a'' b'' c'')
    {x : (a ⟶ a') × (b ⟶ b')} {y : (a' ⟶ a'') × (b' ⟶ b'')} {A A' : x ⟶ x} {B B' : y ⟶ y}
    (hA : (TensorObj.tensor w w').map A = (TensorObj.tensor w w').map A')
    (hB : (TensorObj.tensor w' w'').map B = (TensorObj.tensor w' w'').map B') :
    (TensorObj.tensor w w'').map (TensorObj.pairComp.map (Prod.mkHom A B)) =
      (TensorObj.tensor w w'').map (TensorObj.pairComp.map (Prod.mkHom A' B')) := by
  refine (cancel_epi ((TensorObj.interchange w w' w'').hom.app (x, y))).1 ?_
  refine ((TensorObj.interchange w w' w'').hom.naturality (Prod.mkHom A B)).symm.trans
    (Eq.trans ?_ ((TensorObj.interchange w w' w'').hom.naturality (Prod.mkHom A' B')))
  simp only [Functor.comp_map, Functor.prod_map, hA, hB]

/-- Pairs of cells with equal tensor products have whiskerings on the right with equal tensor
products. -/
theorem tensor_map_whiskerRight_eq {a b c a' b' c' a'' b'' c'' : LabelBicat hT oneLabel}
    (w : TensorObj hT a b c) (w' : TensorObj hT a' b' c') (w'' : TensorObj hT a'' b'' c'')
    {f : a ⟶ a'} {g : b ⟶ b'} (U : a' ⟶ a'') (V : b' ⟶ b'') {η η' : f ⟶ f} {θ θ' : g ⟶ g}
    (h : (TensorObj.tensor w w').map (Prod.mkHom η θ) =
      (TensorObj.tensor w w').map (Prod.mkHom η' θ')) :
    (TensorObj.tensor w w'').map (Prod.mkHom (η ▷ U) (θ ▷ V)) =
      (TensorObj.tensor w w'').map (Prod.mkHom (η' ▷ U) (θ' ▷ V)) := by
  have e : ∀ (η : f ⟶ f) (θ : g ⟶ g), TensorObj.pairComp.map
      (Prod.mkHom (Prod.mkHom η θ) (𝟙 (U, V))) = Prod.mkHom (η ▷ U) (θ ▷ V) := fun η θ ↦
    Prod.ext
      (by simp [TensorObj.pairComp, Bicategory.compFunctor, Bicategory.precomposing]
          exact Category.comp_id _)
      (by simp [TensorObj.pairComp, Bicategory.compFunctor, Bicategory.precomposing]
          exact Category.comp_id _)
  rw [← e η θ, ← e η' θ']
  exact tensor_map_pairComp_eq w w' w'' h rfl

/-- Pairs of cells with equal tensor products have whiskerings on the left with equal tensor
products. -/
theorem tensor_map_whiskerLeft_eq {a b c a' b' c' a'' b'' c'' : LabelBicat hT oneLabel}
    (w : TensorObj hT a b c) (w' : TensorObj hT a' b' c') (w'' : TensorObj hT a'' b'' c'')
    (U : a ⟶ a') (V : b ⟶ b') {f : a' ⟶ a''} {g : b' ⟶ b''} {η η' : f ⟶ f} {θ θ' : g ⟶ g}
    (h : (TensorObj.tensor w' w'').map (Prod.mkHom η θ) =
      (TensorObj.tensor w' w'').map (Prod.mkHom η' θ')) :
    (TensorObj.tensor w w'').map (Prod.mkHom (U ◁ η) (V ◁ θ)) =
      (TensorObj.tensor w w'').map (Prod.mkHom (U ◁ η') (V ◁ θ')) := by
  have e : ∀ (η : f ⟶ f) (θ : g ⟶ g), TensorObj.pairComp.map
      (Prod.mkHom (𝟙 (U, V)) (Prod.mkHom η θ)) = Prod.mkHom (U ◁ η) (V ◁ θ) := fun η θ ↦
    Prod.ext
      (by simp [TensorObj.pairComp, Bicategory.compFunctor, Bicategory.precomposing]
          exact Category.id_comp _)
      (by simp [TensorObj.pairComp, Bicategory.compFunctor, Bicategory.precomposing]
          exact Category.id_comp _)
  rw [← e η θ, ← e η' θ']
  exact tensor_map_pairComp_eq w w' w'' rfl h

variable {k : Type} [Field k] (R : Dualizable.TCReading k (LabelBicat hT oneLabel))
  {G : Type} [Group G] [Finite G] {ω : groupCohomology.mulCocycles₃ G kˣ}
  {E : FinTensorCat.{0, 0, 1} k}
  (P : FinTensorCat.Product (VecG.finTensorCat k ω) (VecG.finTensorCat k ω).mop E)
  (ue : TensorObj hT (R.pt (vect k)) (R.pt (vect k)) (R.pt (vect k)))
  (wm : TensorObj hT (R.pt (VecG.finTensorCat k ω)) (R.pt (VecG.finTensorCat k ω).mop) (R.pt E))

/-- **A pair of invertible cells is determined by its tensor product.** Let two boundaries be the
regular boundaries between invertible 1-morphisms, the tensor product of the latter being the
regular boundary of the product compatibly with the translations of either one. Two invertible
cells of the boundaries are determined by their tensor product. -/
theorem eq_of_tensor_map_eq {c₁ c' c₂ d₁ d' d₂ : LabelBicat hT oneLabel}
    (wp : TensorObj hT c₁ c' c₂) (wq : TensorObj hT d₁ d' d₂) {y₁ : c₁ ⟶ d₁} {y₂ : c' ⟶ d'}
    {U₀ : R.pt (vect k) ⟶ c₁} {U₁ : d₁ ⟶ R.pt (VecG.finTensorCat k ω)}
    (hU₀ : IsInvertible U₀) (hU₁ : IsInvertible U₁)
    (iu : U₀ ≫ y₁ ≫ U₁ ≅ R.one (vectRegular (VecG.finTensorCat k ω)))
    {V₀ : R.pt (vect k) ⟶ c'} {V₁ : d' ⟶ R.pt (VecG.finTensorCat k ω).mop}
    (hV₀ : IsInvertible V₀) (hV₁ : IsInvertible V₁)
    (iv : V₀ ≫ y₂ ≫ V₁ ≅ R.one (vectRegular (VecG.finTensorCat k ω).mop))
    (ju : (TensorObj.tensor ue wm).obj (R.one (vectRegular (VecG.finTensorCat k ω)),
      R.one (vectRegular (VecG.finTensorCat k ω).mop)) ≅ R.one (vectRegular E))
    (hju : ∀ (h : vectRegular (VecG.finTensorCat k ω) ⟶ vectRegular (VecG.finTensorCat k ω))
      (a : (VecG.finTensorCat k ω).carrier),
      Nonempty (h.toFunctor.obj (MonoidalCategoryStruct.tensorUnit
        (VecG.finTensorCat k ω).carrier) ≅ a) →
        ∃ F : vectRegular E ⟶ vectRegular E,
          (TensorObj.tensor ue wm).map (Prod.mkHom (R.two h) (𝟙 _)) ≫ ju.hom =
              ju.hom ≫ R.two F ∧
            Nonempty (F.toFunctor.obj (MonoidalCategoryStruct.tensorUnit E.carrier) ≅
              P.functor.obj (a, MonoidalCategoryStruct.tensorUnit _)))
    (jv : (TensorObj.tensor ue wm).obj (R.one (vectRegular (VecG.finTensorCat k ω)),
      R.one (vectRegular (VecG.finTensorCat k ω).mop)) ≅ R.one (vectRegular E))
    (hjv : ∀ (h : vectRegular (VecG.finTensorCat k ω).mop ⟶
        vectRegular (VecG.finTensorCat k ω).mop) (b : (VecG.finTensorCat k ω).mop.carrier),
      Nonempty (h.toFunctor.obj (MonoidalCategoryStruct.tensorUnit
        (VecG.finTensorCat k ω).mop.carrier) ≅ b) →
        ∃ F : vectRegular E ⟶ vectRegular E,
          (TensorObj.tensor ue wm).map (Prod.mkHom (𝟙 _) (R.two h)) ≫ jv.hom =
              jv.hom ≫ R.two F ∧
            Nonempty (F.toFunctor.obj (MonoidalCategoryStruct.tensorUnit E.carrier) ≅
              P.functor.obj (MonoidalCategoryStruct.tensorUnit _, b)))
    {a a' : y₁ ⟶ y₁} {b b' : y₂ ⟶ y₂} [IsIso a] [IsIso a'] [IsIso b] [IsIso b']
    (h : (TensorObj.tensor wp wq).map (Prod.mkHom a b) =
      (TensorObj.tensor wp wq).map (Prod.mkHom a' b')) :
    a = a' ∧ b = b' := by
  -- the cells moved to the pair of regular boundaries
  have h₂ := tensor_map_whiskerLeft_eq ue wp wm U₀ V₀
    (tensor_map_whiskerRight_eq wp wq wm U₁ V₁ h)
  let M (α : y₁ ⟶ y₁) := iu.inv ≫ U₀ ◁ α ▷ U₁ ≫ iu.hom
  let N (β : y₂ ⟶ y₂) := iv.inv ≫ V₀ ◁ β ▷ V₁ ≫ iv.hom
  have h₃ : (TensorObj.tensor ue wm).map (Prod.mkHom (M a) (N b)) =
      (TensorObj.tensor ue wm).map (Prod.mkHom (M a') (N b')) := by
    have e : ∀ α β, Prod.mkHom (M α) (N β) = Prod.mkHom iu.inv iv.inv ≫
        Prod.mkHom (U₀ ◁ α ▷ U₁) (V₀ ◁ β ▷ V₁) ≫ Prod.mkHom iu.hom iv.hom :=
      fun α β ↦ Prod.ext rfl rfl
    rw [e, e, Functor.map_comp, Functor.map_comp, Functor.map_comp, Functor.map_comp, h₂]
  -- the translations of the two boundaries, and of the product
  obtain ⟨Φu, hiffu, hsurju, hu₁, hmulu, hkeyu⟩ :=
    exists_translationClasses R (VecG.finTensorCat k ω)
  obtain ⟨Φv, hiffv, hsurjv, hv₁, hmulv, hkeyv⟩ :=
    exists_translationClasses R (VecG.finTensorCat k ω).mop
  obtain ⟨Φe, hiffe, -, -, -, hkeye⟩ := exists_translationClasses R E
  have := simple_unit_vecG (k := k) ω
  have : Simple (MonoidalCategoryStruct.tensorUnit (VecG.finTensorCat k ω).mop.carrier) :=
    simple_unit_mop
  have := simple_unit_product P (Dualizable.exists_eq_smul_id_vecG ω)
  obtain ⟨i, hi⟩ := exists_pairLabel R P (TensorObj.tensor ue wm) Φv Φu ju
    (fun s ↦ by
      obtain ⟨f, hf⟩ := exists_obj_unit (N := vectRegular (VecG.finTensorCat k ω)) s
      rw [← hkeyu f s hf]
      exact hju f s hf)
    jv
    (fun s ↦ by
      obtain ⟨f, hf⟩ := exists_obj_unit (N := vectRegular (VecG.finTensorCat k ω).mop) s
      rw [← hkeyv f s hf]
      exact hjv f s hf)
    (exists_invertible_factor P (exists_inverse_of_simple_vecG ω)
      (Dualizable.exists_eq_smul_id_mop (Dualizable.exists_eq_smul_id_vecG ω)))
  -- invertible cells are translations by lines
  have hlu : ∀ α : y₁ ⟶ y₁, IsIso α → ∃ s : G, M α = Φu (single k ω s) := fun α _ ↦ by
    obtain ⟨x, hx⟩ := hsurju (M α)
    obtain ⟨x', hx'⟩ := hsurju (inv (M α))
    obtain ⟨e⟩ : Nonempty (MonoidalCategoryStruct.tensorObj x' x ≅
        MonoidalCategoryStruct.tensorUnit (VecG.finTensorCat k ω).carrier) :=
      (hiffu _ _).1 (by rw [← hmulu, hu₁, hx, hx', IsIso.hom_inv_id])
    obtain ⟨-, s, -, hs, -⟩ := exists_iso_single_of_tensor_iso_unit (k := k) (ω := ω) e
    exact ⟨s, hx.symm.trans ((hiffu _ _).2 hs)⟩
  have hlv : ∀ β : y₂ ⟶ y₂, IsIso β →
      ∃ t : G, N β = Φv (MonoidalOpposite.mop (single k ω t)) := fun β _ ↦ by
    obtain ⟨x, hx⟩ := hsurjv (N β)
    obtain ⟨x', hx'⟩ := hsurjv (inv (N β))
    obtain ⟨e⟩ : Nonempty (MonoidalCategoryStruct.tensorObj x' x ≅
        MonoidalCategoryStruct.tensorUnit (VecG.finTensorCat k ω).mop.carrier) :=
      (hiffv _ _).1 (by rw [← hmulv, hv₁, hx, hx', IsIso.hom_inv_id])
    obtain ⟨t, -, ⟨et⟩, -, -⟩ := exists_iso_single_of_tensor_iso_unit
      (show MonoidalCategoryStruct.tensorObj (MonoidalOpposite.unmop x)
          (MonoidalOpposite.unmop x') ≅ MonoidalCategoryStruct.tensorUnit (VecG k ω) from
        (MonoidalOpposite.unmopEquiv (VecG k ω)).functor.mapIso e)
    exact ⟨t, hx.symm.trans ((hiffv _ _).2 ⟨et.mop⟩)⟩
  obtain ⟨s, hs⟩ := hlu a inferInstance
  obtain ⟨s', hs'⟩ := hlu a' inferInstance
  obtain ⟨t, ht⟩ := hlv b inferInstance
  obtain ⟨t', ht'⟩ := hlv b' inferInstance
  obtain ⟨F, hF, hF₀⟩ := hi (single k ω s) (MonoidalOpposite.mop (single k ω t))
  obtain ⟨F', hF', hF₀'⟩ := hi (single k ω s') (MonoidalOpposite.mop (single k ω t'))
  have hFF : R.two F = R.two F' := by
    rw [← cancel_epi i.hom, ← hF, ← hF', ← hs, ← hs', ← ht, ← ht', h₃]
  rw [hkeye F _ hF₀, hkeye F' _ hF₀', hiffe] at hFF
  obtain ⟨rfl, rfl⟩ := eq_of_iso_pair P hFF.some
  exact ⟨whiskerRight_injective hU₁ (whiskerLeft_injective hU₀
      ((cancel_mono iu.hom).1 ((cancel_epi iu.inv).1 (hs.trans hs'.symm)))),
    whiskerRight_injective hV₁ (whiskerLeft_injective hV₀
      ((cancel_mono iv.hom).1 ((cancel_epi iv.inv).1 (ht.trans ht'.symm))))⟩

end FusionFieldTheory.Boundary
