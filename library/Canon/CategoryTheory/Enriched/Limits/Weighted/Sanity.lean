import Canon.CategoryTheory.Enriched.Limits.Weighted
import Mathlib.CategoryTheory.Limits.Opposites
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Algebra.Group.Action.End
import Mathlib.Algebra.Group.Action.Prod
import Mathlib.Algebra.Module.NatInt
import Mathlib.CategoryTheory.Monoidal.Closed.Types
import Mathlib.Data.Nat.Cast.Basic
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.CategoryTheory.Limits.Shapes.IsTerminal

universe w u u₁ u₂ v₁

namespace CategoryTheory.Enriched.Sanity

open MonoidalCategory Opposite Limits

attribute [local instance] MonoidalClosed.enrichedCategorySelf

section Helpers

variable (V : Type u) [Category.{w} V] [MonoidalCategory V]

/-- The empty `V`-category. -/
instance emptyEnrichedCategory : EnrichedCategory V PEmpty.{u₂ + 1} where
  Hom x := x.elim
  id x := x.elim
  comp x := x.elim
  id_comp x := x.elim
  comp_id x := x.elim
  assoc x := x.elim

/-- The empty `V`-functor out of the empty `V`-category. -/
def emptyFunctor (E : Type u₁) [EnrichedCategory V E] : EnrichedFunctor V PEmpty.{u₂ + 1} E where
  obj x := x.elim
  map x := x.elim
  map_id x := x.elim
  map_comp x := x.elim

/-- The empty `V`-functor out of the opposite of the empty `V`-category. -/
def emptyOpFunctor [BraidedCategory V] (E : Type u₁) [EnrichedCategory V E] :
    EnrichedFunctor V PEmpty.{u₂ + 1}ᵒᵖ E where
  obj x := x.unop.elim
  map x := x.unop.elim
  map_id x := x.unop.elim
  map_comp x := x.unop.elim

end Helpers

section Weighted

variable {V : Type u} [Category.{w} V] [MonoidalCategory V] [MonoidalClosed V]
  {M : Type u₁} [EnrichedCategory V M]

/-- A weighted limit over the empty `V`-category is `V`-terminal: every `M(x, L)` is terminal
in `V`. -/
theorem isTerminal_of_isLimit_empty {W : EnrichedFunctor V PEmpty.{u₂ + 1} V}
    {F : EnrichedFunctor V PEmpty.{u₂ + 1} M} {c : WeightedCone W F} (hc : c.IsLimit) (x : M) :
    Nonempty (IsTerminal (x ⟶[V] c.pt)) := by
  have h := fun A : V ↦ hc A x (fun d ↦ d.elim) (fun d ↦ d.elim)
  exact ⟨IsTerminal.ofUniqueHom (fun A ↦ (h A).exists.choose)
    (fun A g ↦ (h A).unique (fun d ↦ d.elim) (h A).exists.choose_spec)⟩

/-- In Kelly's notation, `M(x, {W, F}ᵥ)` is terminal in `V` when the indexing is empty. -/
theorem isTerminal_hom_weightedLimit_empty (W : EnrichedFunctor V PEmpty.{u₂ + 1} V)
    (F : EnrichedFunctor V PEmpty.{u₂ + 1} M) [h : HasWeightedLimit W F] (x : M) :
    Nonempty (IsTerminal (x ⟶[V] {W, F}ᵥ)) :=
  isTerminal_of_isLimit_empty h.exists_isLimit.choose_spec x

/-- A `V`-complete `V`-category has a `V`-terminal object. -/
theorem exists_terminal_of_hasWeightedLimits [HasWeightedLimits V M] :
    ∃ L : M, ∀ x : M, Nonempty (IsTerminal (x ⟶[V] L)) := by
  have := HasWeightedLimits.hasWeightedLimit (V := V) (M := M) PEmpty.{w + 1}
    (emptyFunctor V V) (emptyFunctor V M)
  exact ⟨_, isTerminal_hom_weightedLimit_empty (emptyFunctor V V) (emptyFunctor V M)⟩

variable [BraidedCategory V]

/-- A weighted colimit over the empty `V`-category is `V`-initial: every `M(L, x)` is terminal
in `V`. -/
theorem isTerminal_of_isColimit_empty {W : EnrichedFunctor V PEmpty.{u₂ + 1}ᵒᵖ V}
    {F : EnrichedFunctor V PEmpty.{u₂ + 1} M} {c : WeightedCocone W F} (hc : c.IsColimit)
    (x : M) : Nonempty (IsTerminal (c.pt ⟶[V] x)) := by
  have h := fun A : V ↦ hc A x (fun d ↦ d.elim) (fun d ↦ d.elim)
  exact ⟨IsTerminal.ofUniqueHom (fun A ↦ (h A).exists.choose)
    (fun A g ↦ (h A).unique (fun d ↦ d.elim) (h A).exists.choose_spec)⟩

/-- In Kelly's notation, `M(W ⋆ᵥ F, x)` is terminal in `V` when the indexing is empty. -/
theorem isTerminal_hom_weightedColimit_empty (W : EnrichedFunctor V PEmpty.{u₂ + 1}ᵒᵖ V)
    (F : EnrichedFunctor V PEmpty.{u₂ + 1} M) [h : HasWeightedColimit W F] (x : M) :
    Nonempty (IsTerminal ((W ⋆ᵥ F) ⟶[V] x)) :=
  isTerminal_of_isColimit_empty h.exists_isColimit.choose_spec x

/-- A `V`-cocomplete `V`-category has a `V`-initial object. -/
theorem exists_initial_of_hasWeightedColimits [HasWeightedColimits V M] :
    ∃ I : M, ∀ x : M, Nonempty (IsTerminal (I ⟶[V] x)) := by
  have := HasWeightedColimits.hasWeightedColimit (V := V) (M := M) PEmpty.{w + 1}
    (emptyOpFunctor V V) (emptyFunctor V M)
  exact ⟨_, isTerminal_hom_weightedColimit_empty (emptyOpFunctor V V) (emptyFunctor V M)⟩

end Weighted

section Point

variable {V : Type u} [Category.{w} V] [MonoidalCategory V]

/-- The unit `V`-category on one object: `Hom = 𝟙_ V`, composition the left unitor. -/
instance unitEnrichedCategory : EnrichedCategory V PUnit.{u₂ + 1} where
  Hom _ _ := 𝟙_ V
  id _ := 𝟙 _
  comp _ _ _ := (λ_ _).hom
  id_comp _ _ := by simp
  comp_id _ _ := by simp [unitors_equal]
  assoc _ _ _ _ := by simp [unitors_equal]

/-- The `V`-functor out of the unit `V`-category at the object `e`. -/
def pointDiagram {E : Type u₁} [EnrichedCategory V E] (e : E) :
    EnrichedFunctor V PUnit.{u₂ + 1} E where
  obj _ := e
  map _ _ := eId V e
  map_id _ := Category.id_comp _
  map_comp _ _ _ := by
    show (λ_ _).hom ≫ eId V e = (eId V e ⊗ₘ eId V e) ≫ eComp V e e e
    rw [tensorHom_def', Category.assoc, ← cancel_epi (λ_ _).inv]
    simp

/-- The `V`-functor out of the opposite of the unit `V`-category at the object `e`. -/
def pointOpDiagram [BraidedCategory V] {E : Type u₁} [EnrichedCategory V E] (e : E) :
    EnrichedFunctor V PUnit.{u₂ + 1}ᵒᵖ E where
  obj _ := e
  map _ _ := eId V e
  map_id _ := Category.id_comp _
  map_comp _ _ _ := by
    show ((β_ _ _).hom ≫ (λ_ _).hom) ≫ eId V e = (eId V e ⊗ₘ eId V e) ≫ eComp V e e e
    rw [tensorHom_def', Category.assoc, ← cancel_epi (λ_ _).inv]
    simp
    rw [← unitors_equal, Iso.inv_hom_id_assoc]

variable [MonoidalClosed V] {M : Type u₁} [EnrichedCategory V M]

/-- Test (Riehl Ex. 7.4.3): for the one-point weight at `v` (with action `MonoidalClosed.id v`)
on the unit `V`-category and the diagram at `m`, a weighted cone is a weighted limit iff its leg
exhibits its vertex as the cotensor `{v, m}`. -/
theorem isLimit_point_iff_isCotensor (v : V) (m : M)
    (c : WeightedCone (pointDiagram.{w, u, u, u₂} v) (pointDiagram.{w, u, u₁, u₂} m)) :
    c.IsLimit ↔ IsCotensor v m c.pt (c.π PUnit.unit) := by
  have nat : ∀ (A : V) (x : M) (μ : A ⊗ v ⟶ (x ⟶[V] m)),
      (α_ A v (𝟙_ V)).hom ≫ A ◁ MonoidalClosed.uncurry (MonoidalClosed.id v) ≫ μ =
        (μ ⊗ₘ eId V m) ≫ eComp V x m m := by
    intro A x μ
    rw [MonoidalClosed.id_eq, MonoidalClosed.uncurry_curry, tensorHom_def, Category.assoc,
      ← cancel_epi (ρ_ _).inv]
    simp
  constructor
  · intro hc A x μ
    obtain ⟨g, hg, hu⟩ := hc A x (fun _ ↦ μ) (fun _ _ ↦ nat A x μ)
    exact ⟨g, hg PUnit.unit, fun g' h' ↦ hu g' (fun _ ↦ h')⟩
  · intro hc A x μ _
    obtain ⟨g, hg, hu⟩ := hc A x (μ PUnit.unit)
    exact ⟨g, fun _ ↦ hg, fun g' h' ↦ hu g' (h' PUnit.unit)⟩

/-- Test (Riehl Ex. 7.4.3, dual): for the one-point weight at `v` on the opposite of the unit
`V`-category and the diagram at `m`, a weighted cocone is a weighted colimit iff its leg exhibits
its vertex as the tensor `v ⊙ m`. -/
theorem isColimit_point_iff_isTensor [BraidedCategory V] (v : V) (m : M)
    (c : WeightedCocone (pointOpDiagram.{w, u, u, u₂} v) (pointDiagram.{w, u, u₁, u₂} m)) :
    c.IsColimit ↔ IsTensor v m c.pt (c.ι PUnit.unit) := by
  have nat : ∀ (A : V) (x : M) (μ : v ⊗ A ⟶ (m ⟶[V] x)),
      (α_ (𝟙_ V) v A).inv ≫ ((β_ v (𝟙_ V)).inv ≫
        MonoidalClosed.uncurry (MonoidalClosed.id v)) ▷ A ≫ μ =
        (eId V m ⊗ₘ μ) ≫ eComp V m m x := by
    intro A x μ
    rw [MonoidalClosed.id_eq, MonoidalClosed.uncurry_curry, tensorHom_def', Category.assoc,
      ← cancel_epi (λ_ _).inv]
    simp
  constructor
  · intro hc A x μ
    obtain ⟨g, hg, hu⟩ := hc A x (fun _ ↦ μ) (fun _ _ ↦ nat A x μ)
    exact ⟨g, hg PUnit.unit, fun g' h' ↦ hu g' (fun _ ↦ h')⟩
  · intro hc A x μ _
    obtain ⟨g, hg, hu⟩ := hc A x (μ PUnit.unit)
    exact ⟨g, fun _ ↦ hg, fun g' h' ↦ hu g' (h' PUnit.unit)⟩

end Point

section Conical

variable {V : Type u} [Category.{w} V] [MonoidalCategory V] {C : Type u₁} [Category.{v₁} C]
  [EnrichedOrdinaryCategory V C]

/-- A conical terminal object `L` has `M(X, L)` terminal in `V` for every `X`. -/
theorem isTerminal_hom_conicalLimit_empty (F : Discrete PEmpty.{1} ⥤ C) [HasConicalLimit V F]
    (X : C) : Nonempty (IsTerminal (X ⟶[V] limit F)) :=
  ⟨isLimitChangeEmptyCone V (isLimitOfPreserves (eCoyoneda V X) (limit.isLimit F)) _
    (Iso.refl _)⟩

variable [BraidedCategory V]

/-- A conical initial object `I` has `M(I, X)` terminal in `V` for every `X`. -/
theorem isTerminal_hom_conicalColimit_empty (F : Discrete PEmpty.{1} ⥤ C)
    [HasConicalColimit V F] (X : C) : Nonempty (IsTerminal ((limit F.op).unop ⟶[V] X)) := by
  have hl := isLimitOfPreserves (eCoyoneda V (op X)) (limit.isLimit F.op)
  exact ⟨IsTerminal.ofUniqueHom
    (fun A ↦ hl.lift { pt := A, π := { app j := j.unop.as.elim, naturality j := j.unop.as.elim } })
    (fun _ _ ↦ hl.hom_ext (fun j ↦ j.unop.as.elim))⟩

/-- A conical colimit is in particular a colimit in the underlying category. -/
theorem hasColimit_of_hasConicalColimit {J : Type u₂} [Category.{v₁} J] (F : J ⥤ C)
    [HasConicalColimit V F] : HasColimit F :=
  hasColimit_of_hasLimit_op F

end Conical

section Bicomplete

variable {V : Type u} [Category.{w} V] [MonoidalCategory V] {M : Type u₁} [EnrichedCategory V M]

/-- The cotensor of `m` by the unit is `m` itself, exhibited by the identity `eId m`. -/
theorem isCotensor_unit (m : M) : IsCotensor (𝟙_ V) m m (eId V m) := by
  intro A x μ
  have key : ∀ g : A ⟶ (x ⟶[V] m), (g ⊗ₘ eId V m) ≫ eComp V x m m = (ρ_ A).hom ≫ g := by
    intro g
    have h : (x ⟶[V] m) ◁ eId V m ≫ eComp V x m m = (ρ_ _).hom := by
      rw [← cancel_epi (ρ_ (x ⟶[V] m)).inv]; simp
    rw [tensorHom_def, Category.assoc, h, rightUnitor_naturality]
  refine ⟨(ρ_ A).inv ≫ μ, by dsimp only; rw [key]; simp, fun g hg ↦ ?_⟩
  dsimp only at hg
  rw [key] at hg
  rw [← hg]; simp

/-- The tensor of the unit with `m` is `m` itself, exhibited by the identity `eId m`. -/
theorem isTensor_unit (m : M) : IsTensor (𝟙_ V) m m (eId V m) := by
  intro A x μ
  have key : ∀ g : A ⟶ (m ⟶[V] x), (eId V m ⊗ₘ g) ≫ eComp V m m x = (λ_ A).hom ≫ g := by
    intro g
    have h : eId V m ▷ (m ⟶[V] x) ≫ eComp V m m x = (λ_ _).hom := by
      rw [← cancel_epi (λ_ (m ⟶[V] x)).inv]; simp
    rw [tensorHom_def', Category.assoc, h, leftUnitor_naturality]
  refine ⟨(λ_ A).inv ≫ μ, by dsimp only; rw [key]; simp, fun g hg ↦ ?_⟩
  dsimp only at hg
  rw [key] at hg
  rw [← hg]; simp

variable (V : Type u) [Category.{w} V] [MonoidalCategory V] [MonoidalClosed V]

/-- In `V` itself the tensor `v ⊙ m` is `m ⊗ v`, exhibited by the coevaluation
`curry (𝟙 _) : v → [m, m ⊗ v]` (isomorphic to `v ⊗ m` by the braiding when there is one). -/
theorem isTensor_tensorObj (v m : V) :
    IsTensor v m (m ⊗ v) (MonoidalClosed.curry (𝟙 _)) := by
  intro A x μ
  have key : ∀ g : A ⟶ (ihom (m ⊗ v)).obj x,
      MonoidalClosed.uncurry ((MonoidalClosed.curry (𝟙 (m ⊗ v)) ⊗ₘ g) ≫
        eComp V m (m ⊗ v) x) = (α_ m v A).inv ≫ MonoidalClosed.uncurry g := by
    intro g
    rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.enrichedCategorySelf_comp,
      MonoidalClosed.comp, MonoidalClosed.uncurry_curry, MonoidalClosed.compTranspose,
      MonoidalClosed.uncurry_eq g]
    simp only [tensorHom_def, MonoidalCategory.whiskerLeft_comp, Category.assoc]
    rw [associator_inv_naturality_right_assoc, associator_inv_naturality_middle_assoc,
      ← whisker_exchange_assoc, ← comp_whiskerRight_assoc,
      MonoidalClosed.whiskerLeft_curry_ihom_ev_app, id_whiskerRight, Category.id_comp]
  refine ⟨MonoidalClosed.curry ((α_ m v A).hom ≫ MonoidalClosed.uncurry μ), ?_,
    fun g hg ↦ ?_⟩
  · apply MonoidalClosed.uncurry_injective
    rw [key]
    simp
  · apply MonoidalClosed.uncurry_injective
    rw [← hg, key]
    simp

variable [SymmetricCategory V]

/-- In `V` itself the cotensor `{v, m}` is the internal hom `ihom v m`, exhibited by the
curried braided evaluation `v → [[v, m], m]`. -/
theorem isCotensor_ihom (v m : V) :
    IsCotensor v m ((ihom v).obj m)
      (MonoidalClosed.curry ((β_ ((ihom v).obj m) v).hom ≫ (ihom.ev v).app m)) := by
  intro A x μ
  have key : ∀ g : A ⟶ (ihom x).obj ((ihom v).obj m),
      MonoidalClosed.uncurry ((g ⊗ₘ MonoidalClosed.curry
        ((β_ ((ihom v).obj m) v).hom ≫ (ihom.ev v).app m)) ≫ eComp V x ((ihom v).obj m) m) =
        (α_ x A v).inv ≫ (β_ (x ⊗ A) v).hom ≫
          MonoidalClosed.uncurry (MonoidalClosed.uncurry g) := by
    intro g
    rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.enrichedCategorySelf_comp,
      MonoidalClosed.comp, MonoidalClosed.uncurry_curry, MonoidalClosed.compTranspose,
      MonoidalClosed.uncurry_eq (MonoidalClosed.uncurry g), MonoidalClosed.uncurry_eq g]
    simp only [tensorHom_def, MonoidalCategory.whiskerLeft_comp, Category.assoc]
    erw [associator_inv_naturality_right_assoc]
    rw [associator_inv_naturality_middle_assoc, ← whisker_exchange_assoc]
    simp only [Functor.id_obj]
    rw [← comp_whiskerRight_assoc, whisker_exchange_assoc,
      MonoidalClosed.whiskerLeft_curry_ihom_ev_app,
      BraidedCategory.braiding_naturality_left_assoc]
    simp
  refine ⟨MonoidalClosed.curry (MonoidalClosed.curry ((β_ (x ⊗ A) v).inv ≫ (α_ x A v).hom ≫
    MonoidalClosed.uncurry μ)), ?_, fun g hg ↦ ?_⟩
  · apply MonoidalClosed.uncurry_injective
    rw [key]
    simp
  · apply MonoidalClosed.uncurry_injective
    apply MonoidalClosed.uncurry_injective
    rw [← hg, key]
    simp

attribute [local instance] MonoidalClosed.enrichedOrdinaryCategorySelf in
/-- A closed symmetric monoidal `V` with all small limits and colimits is `V`-bicomplete
over itself (cotensor `ihom v m`, tensor `m ⊗ v`, underlying category `V` via
`ForgetEnrichment.equiv`). -/
theorem bicomplete_self [HasLimits V] [HasColimits V] : Bicomplete V V where
  cotensored v m := ⟨_, _, isCotensor_ihom V v m⟩
  tensored v m := ⟨_, _, isTensor_tensorObj V v m⟩
  hasLimits := Adjunction.has_limits_of_equivalence (ForgetEnrichment.equiv V (D := V)).functor
  hasColimits :=
    Adjunction.has_colimits_of_equivalence (ForgetEnrichment.equiv V (D := V)).functor

end Bicomplete

section Kan

variable {V : Type u} [Category.{w} V] [MonoidalCategory V] {C : Type u₂} [EnrichedCategory V C]
  {M : Type u₁} [EnrichedCategory V M]

/-- The cocone `ιc = F.map c d : C(c, d) → M(Fc, Fd)` under `F` weighted by `C(-, d)`. -/
def idLanCocone (F : EnrichedFunctor V C M) (d : C) :
    LanCocone (EnrichedFunctor.id V C) F d where
  pt := F.obj d
  ι c := F.map c d
  naturality c c' := by
    show 𝟙 (c ⟶[V] c') ▷ (c' ⟶[V] d) ≫ eComp V c c' d ≫ F.map c d = _
    rw [id_whiskerRight, Category.id_comp]
    exact F.map_comp c c' d

/-- Enriched Yoneda: `Lan_id F (d) = F d`, i.e. `idLanCocone F d` is a weighted colimit. -/
theorem isColimit_idLanCocone (F : EnrichedFunctor V C M) (d : C) :
    (idLanCocone F d).IsColimit := by
  show ∀ (A : V) (m : M) (ν : ∀ c : C, (c ⟶[V] d) ⊗ A ⟶ (F.obj c ⟶[V] m)),
    (∀ c c' : C, (α_ (c ⟶[V] c') (c' ⟶[V] d) A).inv ≫ (𝟙 _ ▷ _ ≫ eComp V c c' d) ▷ A ≫ ν c =
      (F.map c c' ⊗ₘ ν c') ≫ eComp V (F.obj c) (F.obj c') m) →
    ∃! g : A ⟶ (F.obj d ⟶[V] m), ∀ c : C, (F.map c d ⊗ₘ g) ≫ eComp V (F.obj c) (F.obj d) m = ν c
  intro A m ν hν
  simp only [id_whiskerRight, Category.id_comp] at hν
  refine ⟨(λ_ A).inv ≫ eId V d ▷ A ≫ ν d, fun c ↦ ?_, fun g' hg' ↦ ?_⟩
  · show (F.map c d ⊗ₘ ((λ_ A).inv ≫ eId V d ▷ A ≫ ν d)) ≫ eComp V (F.obj c) (F.obj d) m = ν c
    have h := hν c d
    have e1 : (c ⟶[V] d) ◁ eId V d ≫ eComp V c d d = (ρ_ _).hom := by
      rw [← cancel_epi (ρ_ _).inv]; simp
    calc _ = (c ⟶[V] d) ◁ ((λ_ A).inv ≫ eId V d ▷ A) ≫ (F.map c d ⊗ₘ ν d) ≫
          eComp V (F.obj c) (F.obj d) m := by
          simp only [tensorHom_def', MonoidalCategory.whiskerLeft_comp, Category.assoc]
      _ = ν c := by
          rw [← h]
          simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc,
            associator_inv_naturality_middle_assoc]
          rw [← comp_whiskerRight_assoc, e1]
          simp
  · have h : eId V (F.obj d) ▷ (F.obj d ⟶[V] m) ≫ eComp V (F.obj d) (F.obj d) m =
        (λ_ _).hom := by
      rw [← cancel_epi (λ_ _).inv]; simp
    have hd : (F.map d d ⊗ₘ g') ≫ eComp V (F.obj d) (F.obj d) m = ν d := hg' d
    rw [← hd]
    simp only [tensorHom_def, Category.assoc]
    rw [← comp_whiskerRight_assoc, EnrichedFunctor.map_id, ← whisker_exchange_assoc, h,
      leftUnitor_naturality, Iso.inv_hom_id_assoc]

/-- An enriched left Kan extension of the empty diagram is `V`-initial at every `d`. -/
theorem isTerminal_of_isColimit_lanCocone_empty {D : Type u₂} [EnrichedCategory V D]
    {K : EnrichedFunctor V PEmpty.{w + 1} D} {F : EnrichedFunctor V PEmpty.{w + 1} M} {d : D}
    {s : LanCocone K F d} (hs : s.IsColimit) (x : M) : Nonempty (IsTerminal (s.pt ⟶[V] x)) := by
  have h := fun A : V ↦ hs A x (fun c ↦ c.elim) (fun c ↦ c.elim)
  exact ⟨IsTerminal.ofUniqueHom (fun A ↦ (h A).exists.choose)
    (fun A g ↦ (h A).unique (fun c ↦ c.elim) (h A).exists.choose_spec)⟩

end Kan

section Structure

variable {V : Type u} [Category.{w} V] [MonoidalCategory V] [MonoidalClosed V]
  {M : Type u₁} [EnrichedCategory V M]

/-- A weighted cone is a vertex `L` together with legs `πd : Wd → M(L, Fd)` and a proof of their
`V`-naturality; `WeightedCone.mk` returns the legs it was given. Catches a `WeightedCone` that
drops the `V`-naturality of its legs (then `mk` takes no naturality datum).
Catalogue: ht-def-weighted-limit-and-weighted-colimit. -/
theorem weightedCone_mk_π {D : Type u₂} [EnrichedCategory V D] {W : EnrichedFunctor V D V}
    {F : EnrichedFunctor V D M} (L : M) (π : ∀ d : D, W.obj d ⟶ (L ⟶[V] F.obj d))
    (nat : ∀ d d' : D, MonoidalClosed.uncurry (W.map d d') ≫ π d' =
      (π d ⊗ₘ F.map d d') ≫ eComp V L (F.obj d) (F.obj d')) (d : D) :
    (WeightedCone.mk L π nat).π d = π d :=
  rfl

/-- In a `V`-complete `M` the weighted limit `{W, F}ᵥ` exists for EVERY small `D` (finite or
not) and is the vertex of a weighted limit cone. Catches a `HasWeightedLimits` that only asks for
weighted limits over finite `D`.
Catalogue: ht-def-enriched-completeness-and-cocompleteness. -/
theorem exists_isLimit_weightedLimit_of_hasWeightedLimits [h : HasWeightedLimits V M]
    (D : Type w) [EnrichedCategory V D] (W : EnrichedFunctor V D V) (F : EnrichedFunctor V D M) :
    ∃ c : WeightedCone W F, c.IsLimit ∧ c.pt = (haveI := h.hasWeightedLimit D W F; {W, F}ᵥ) :=
  ⟨_, (h.hasWeightedLimit D W F).exists_isLimit.choose_spec, rfl⟩

end Structure

section BicompleteTensor

variable {V : Type u} [Category.{w} V] [MonoidalCategory V] {M : Type u₁} [EnrichedCategory V M]

/-- A `V`-bicomplete `M` is tensored: the witness of the `tensored` axiom exhibits a tensor
`v ⊙ m` for every `v : V` and `m : M`. Catches a `Bicomplete` that forgets tensors.
Catalogue: ht-def-v-bicomplete-category. -/
theorem isTensor_of_bicomplete [h : Bicomplete V M] (v : V) (m : M) :
    IsTensor v m (h.tensored v m).choose (h.tensored v m).choose_spec.choose :=
  (h.tensored v m).choose_spec.choose_spec

end BicompleteTensor

section ExtendScalars

open scoped ChangeOfRings TensorProduct

set_option backward.isDefEq.respectTransparency false in
/-- Agreement (extension of scalars): Mathlib's `ModuleCat.extendScalars f` sends an `R`-module
`M` to the tensor product `S ⊗_R M` (with `S` an `R`-module through `f`), with `S` acting on the
left factor, `s • (s' ⊗ m) = (s s') ⊗ m`, and a linear map `g` to `s ⊗ m ↦ s ⊗ g m`.
Catalogue: ht-con-extension-of-scalars. -/
theorem extendScalars_agreement {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S)
    (M : ModuleCat.{v₁} R) :
    (ModuleCat.extendScalars f).obj M =
        ModuleCat.of S (TensorProduct R ((ModuleCat.restrictScalars f).obj (ModuleCat.of S S)) M) ∧
      (∀ (s s' : S) (m : M),
        s • (s' ⊗ₜ[R,f] m : (ModuleCat.extendScalars f).obj M) = (s * s') ⊗ₜ[R,f] m) ∧
      ∀ {M' : ModuleCat.{v₁} R} (g : M ⟶ M') (s : S) (m : M),
        (ModuleCat.extendScalars f).map g (s ⊗ₜ[R,f] m) = s ⊗ₜ[R,f] g m :=
  ⟨rfl, fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩

end ExtendScalars

end CategoryTheory.Enriched.Sanity

namespace CategoryTheory.Enriched.Sanity.PrepWitness

open MonoidalCategory Opposite

/-- Evaluate an element of the internal hom of `Type`. -/
abbrev ev {X Y : Type} (f : (ihom X).obj Y) (x : X) : Y :=
  TypeCat.homEquiv (X := X) (Y := Y) f x

/-- Elements of the internal hom of `Type` are determined by their values. -/
lemma ihom_ext {X Y : Type} {f g : (ihom X).obj Y} (h : ∀ x, ev f x = ev g x) : f = g :=
  TypeCat.homEquiv.injective (funext h)

/-- An element of the internal hom of `Type` from a function. -/
abbrev lam {X Y : Type} (f : X → Y) : (ihom X).obj Y := TypeCat.homEquiv.symm f

end CategoryTheory.Enriched.Sanity.PrepWitness

namespace CategoryTheory.Enriched.Sanity.PrepWitness

open MonoidalCategory Opposite

attribute [local instance] MonoidalClosed.enrichedCategorySelf

section Limit

variable {D : Type} [EnrichedCategory Type D] (W F : EnrichedFunctor Type D Type)

/-- The weighted limit in `Type`: families `xd : Wd → Fd`, `V`-natural in `d`. -/
def LimPt : Type :=
  { x : ∀ d, W.obj d → F.obj d // ∀ (d d' : D) (f : EnrichedCategory.Hom (V := Type) d d')
      (w : W.obj d), x d' (ev (W.map d d' f) w) = ev (F.map d d' f) (x d w) }

/-- The weighted limit cone in `Type`, with legs the evaluations. -/
def limCone : WeightedCone W F where
  pt := LimPt W F
  π d := ↾fun w ↦ lam fun x ↦ x.1 d w
  naturality d d' := by
    ext ⟨w, f⟩
    exact ihom_ext fun x ↦ x.2 d d' f w

/-- The cone of `V`-natural families is a weighted limit in `Type`. -/
theorem isLimit_limCone : (limCone W F).IsLimit := by
  intro A m μ hμ
  have hμ' : ∀ d d' f a w x, ev (μ d' (a, ev (W.map d d' f) w)) x =
      ev (F.map d d' f) (ev (μ d (a, w)) x) := fun d d' f a w x ↦
    congrArg (fun φ ↦ ev (φ ((a, w), f)) x) (hμ d d')
  refine ⟨↾fun a ↦ lam fun x ↦ (⟨fun d w ↦ ev (μ d (a, w)) x,
    fun d d' f w ↦ hμ' d d' f a w x⟩ : LimPt W F), fun d ↦ ?_, fun g hg ↦ ?_⟩
  · ext ⟨a, w⟩
    exact ihom_ext fun x ↦ rfl
  · ext a
    refine ihom_ext fun x ↦ Subtype.ext (funext fun d ↦ funext fun w ↦ ?_)
    exact congrArg (fun φ ↦ ev (φ (a, w)) x) (hg d)

end Limit

/-- `Type` is `Type`-complete: every weighted limit over a small `Type`-category exists.
Catalogue: ht-def-enriched-completeness-and-cocompleteness. -/
theorem hasWeightedLimits_type_prepWitness : HasWeightedLimits Type Type :=
  ⟨fun _ _ W F ↦ ⟨⟨limCone W F, isLimit_limCone W F⟩⟩⟩

section Colimit

variable {D : Type} [EnrichedCategory Type D] (W : EnrichedFunctor Type Dᵒᵖ Type)
  (F : EnrichedFunctor Type D Type)

/-- The relation `(f^* w', x) ~ (w', f_* x)` generating the weighted colimit in `Type`. -/
inductive ColimRel : (Σ d : D, W.obj (op d) × F.obj d) → (Σ d : D, W.obj (op d) × F.obj d) →
    Prop
  | mk (d d' : D) (f : EnrichedCategory.Hom (V := Type) d d') (w : W.obj (op d'))
      (x : F.obj d) :
      ColimRel ⟨d, ev (W.map (op d') (op d) f) w, x⟩ ⟨d', w, ev (F.map d d' f) x⟩

/-- The weighted colimit in `Type`: `Σ d, W d × F d` modulo the `D`-action. -/
def ColimPt : Type := Quot (ColimRel W F)

/-- The weighted colimit cocone in `Type`, with legs the quotient map. -/
def colimCocone : WeightedCocone W F where
  pt := ColimPt W F
  ι d := ↾fun w ↦ lam fun x ↦ Quot.mk _ ⟨d, w, x⟩
  naturality d d' := by
    ext ⟨f, w⟩
    exact ihom_ext fun x ↦ Quot.sound (ColimRel.mk d d' f w x)

/-- The quotient cocone is a weighted colimit in `Type`. -/
theorem isColimit_colimCocone : (colimCocone W F).IsColimit := by
  intro A m ν hν
  have hν' : ∀ d d' f w a x, ev (ν d (ev (W.map (op d') (op d) f) w, a)) x =
      ev (ν d' (w, a)) (ev (F.map d d' f) x) := fun d d' f w a x ↦
    congrArg (fun φ ↦ ev (φ (f, (w, a))) x) (hν d d')
  refine ⟨↾fun a ↦ lam (Quot.lift (fun p ↦ ev (ν p.1 (p.2.1, a)) p.2.2) ?_),
    fun d ↦ ?_, fun g hg ↦ ?_⟩
  · rintro _ _ ⟨d, d', f, w, x⟩
    exact hν' d d' f w a x
  · ext ⟨w, a⟩
    exact ihom_ext fun x ↦ rfl
  · ext a
    refine ihom_ext (Quot.ind fun ⟨d, w, x⟩ ↦ ?_)
    exact congrArg (fun φ ↦ ev (φ (w, a)) x) (hg d)

end Colimit

/-- `Type` is `Type`-cocomplete: every weighted colimit over a small `Type`-category exists.
Catalogue: ht-def-enriched-completeness-and-cocompleteness. -/
theorem hasWeightedColimits_type_prepWitness : HasWeightedColimits Type Type :=
  ⟨fun _ _ W F ↦ ⟨⟨colimCocone W F, isColimit_colimCocone W F⟩⟩⟩

section Kan

variable {C E : Type} [EnrichedCategory Type C] [EnrichedCategory Type E]
  (K : EnrichedFunctor Type C E) (F : EnrichedFunctor Type C Type) (e : E)

/-- The relation `(φ ∘ Kf, x) ~ (φ, Ff x)` generating `E(K-, e) ⊗_C F` in `Type`. -/
inductive LanRel : (Σ c : C, EnrichedCategory.Hom (V := Type) (K.obj c) e × F.obj c) →
    (Σ c : C, EnrichedCategory.Hom (V := Type) (K.obj c) e × F.obj c) → Prop
  | mk (c c' : C) (f : EnrichedCategory.Hom (V := Type) c c')
      (φ : EnrichedCategory.Hom (V := Type) (K.obj c') e) (x : F.obj c) :
      LanRel ⟨c, eComp Type (K.obj c) (K.obj c') e (K.map c c' f, φ), x⟩
        ⟨c', φ, ev (F.map c c' f) x⟩

/-- The value `Lan_K F (e) = E(K-, e) ⊗_C F` in `Type`, as a cocone. -/
def lanCoconeType : LanCocone K F e where
  pt := Quot (LanRel K F e)
  ι c := ↾fun φ ↦ lam fun x ↦ Quot.mk _ ⟨c, φ, x⟩
  naturality c c' := by
    ext ⟨f, φ⟩
    exact ihom_ext fun x ↦ Quot.sound (LanRel.mk c c' f φ x)

/-- The cocone `E(K-, e) ⊗_C F` is the weighted colimit in `Type`. -/
theorem isColimit_lanCoconeType : (lanCoconeType K F e).IsColimit := by
  intro A m ν hν
  have hν' : ∀ c c' f φ a x,
      ev (ν c (eComp Type (K.obj c) (K.obj c') e (K.map c c' f, φ), a)) x =
        ev (ν c' (φ, a)) (ev (F.map c c' f) x) := fun c c' f φ a x ↦
    congrArg (fun ψ ↦ ev (ψ (f, (φ, a))) x) (hν c c')
  refine ⟨↾fun a ↦ lam (Quot.lift (fun p ↦ ev (ν p.1 (p.2.1, a)) p.2.2) ?_),
    fun c ↦ ?_, fun g hg ↦ ?_⟩
  · rintro _ _ ⟨c, c', f, φ, x⟩
    exact hν' c c' f φ a x
  · ext ⟨φ, a⟩
    exact ihom_ext fun x ↦ rfl
  · ext a
    refine ihom_ext (Quot.ind fun ⟨c, φ, x⟩ ↦ ?_)
    exact congrArg (fun ψ ↦ ev (ψ (φ, a)) x) (hg c)

/-- Every enriched left Kan extension into `Type` along a `Type`-functor exists. -/
theorem hasEnrichedLeftKanExtension_type : HasEnrichedLeftKanExtension K F :=
  ⟨fun e ↦ ⟨lanCoconeType K F e, isColimit_lanCoconeType K F e⟩⟩

end Kan

section Deloop

/-- The delooping `BG` of a monoid `G`: the one-object `Type`-category with hom-set `G`. -/
def Deloop (G : Type) [Monoid G] : Type := Unit

/-- The object of `BG`. -/
def Deloop.star (G : Type) [Monoid G] : Deloop G := ()

/-- `BG` as a `Type`-category: composite of `g` then `h` is `h * g`. -/
instance deloopEnrichedCategory (G : Type) [Monoid G] : EnrichedCategory Type (Deloop G) where
  Hom _ _ := G
  id _ := ↾fun _ ↦ (1 : G)
  comp _ _ _ := ↾fun p ↦ p.2 * p.1
  id_comp _ _ := by ext g; exact mul_one g
  comp_id _ _ := by ext g; exact one_mul g
  assoc _ _ _ _ := by ext ⟨f, g, h⟩; exact (mul_assoc h g f).symm

/-- A `G`-set `X` as a `Type`-functor `BG ⇒ Type`. -/
def actionFunctor (G X : Type) [Monoid G] [MulAction G X] :
    EnrichedFunctor Type (Deloop G) Type where
  obj _ := X
  map _ _ := ↾fun g ↦ lam fun x ↦ (g : G) • x
  map_id _ := by ext u; exact ihom_ext fun x ↦ one_smul G x
  map_comp _ _ _ := by ext ⟨f, g⟩; exact ihom_ext fun x ↦ mul_smul (g : G) (f : G) x

/-- A monoid map `φ : H →* G` as a `Type`-functor `BH ⇒ BG`. -/
def deloopMap {H G : Type} [Monoid H] [Monoid G] (φ : H →* G) :
    EnrichedFunctor Type (Deloop H) (Deloop G) where
  obj _ := ()
  map _ _ := ↾fun h ↦ (φ (h : H) : G)
  map_id _ := by ext u; exact φ.map_one
  map_comp _ _ _ := by ext ⟨f, g⟩; exact φ.map_mul (g : H) (f : H)

/-- The weight constant at the point, on any `Type`-category (the conical weight). -/
def pointWeight (E : Type) [EnrichedCategory Type E] : EnrichedFunctor Type E Type where
  obj _ := PUnit
  map _ _ := ↾fun _ ↦ lam id
  map_id _ := by ext u; exact ihom_ext fun x ↦ rfl
  map_comp _ _ _ := by ext ⟨f, g⟩; exact ihom_ext fun x ↦ rfl

end Deloop

/-- The swap group `S₂ = Perm Bool` acting diagonally on `Bool × Bool`, as `BS₂ ⇒ Type`. -/
abbrev swapSquare : EnrichedFunctor Type (Deloop (Equiv.Perm Bool)) Type :=
  actionFunctor (Equiv.Perm Bool) (Bool × Bool)

/-- Fixed points as a weighted limit (Riehl, §7.1): the cone over the `S₂`-set `Bool × Bool`
weighted by the point, with vertex the families fixed by the action (the diagonal).
Catalogue: ht-def-weighted-limit-and-weighted-colimit. -/
def fixedPointsCone_prepWitness :
    WeightedCone (pointWeight (Deloop (Equiv.Perm Bool))) swapSquare :=
  limCone _ _

/-- The fixed points of `S₂` on `Bool × Bool` form the point-weighted limit. -/
theorem isLimit_fixedPointsCone_prepWitness : fixedPointsCone_prepWitness.IsLimit :=
  isLimit_limCone _ _

/-- The point-weighted limit (fixed points) of the `S₂`-set `Bool × Bool` exists.
Catalogue: ht-def-weighted-limit-and-weighted-colimit. -/
theorem hasWeightedLimit_fixedPoints_prepWitness :
    HasWeightedLimit (pointWeight (Deloop (Equiv.Perm Bool))) swapSquare :=
  ⟨⟨fixedPointsCone_prepWitness, isLimit_fixedPointsCone_prepWitness⟩⟩

/-- Orbits as a weighted colimit (Riehl, §7.1): the cocone under the `S₂`-set `Bool × Bool`
weighted by the point, with vertex the orbit set (diagonal and off-diagonal).
Catalogue: ht-def-weighted-limit-and-weighted-colimit. -/
def orbitsCocone_prepWitness :
    WeightedCocone (pointWeight (Deloop (Equiv.Perm Bool))ᵒᵖ) swapSquare :=
  colimCocone _ _

/-- The orbits of `S₂` on `Bool × Bool` form the point-weighted colimit. -/
theorem isColimit_orbitsCocone_prepWitness : orbitsCocone_prepWitness.IsColimit :=
  isColimit_colimCocone _ _

/-- The point-weighted colimit (orbits) of the `S₂`-set `Bool × Bool` exists.
Catalogue: ht-def-weighted-limit-and-weighted-colimit. -/
theorem hasWeightedColimit_orbits_prepWitness :
    HasWeightedColimit (pointWeight (Deloop (Equiv.Perm Bool))ᵒᵖ) swapSquare :=
  ⟨⟨orbitsCocone_prepWitness, isColimit_orbitsCocone_prepWitness⟩⟩

/-- `Type` (sets) is `Type`-bicomplete: cotensor `X^V`, tensor `X × V`, complete, cocomplete.
Catalogue: ht-def-v-bicomplete-category. -/
theorem bicomplete_type_prepWitness : Bicomplete Type Type := bicomplete_self Type

/-- The inclusion `(ℕ, ·) → (ℤ, ·)` of multiplicative monoids, as `Bℕ ⇒ Bℤ`. -/
abbrev natToInt : EnrichedFunctor Type (Deloop ℕ) (Deloop ℤ) :=
  deloopMap (Nat.castRingHom ℤ : ℕ →* ℤ)

/-- `ℤ` with `(ℕ, ·)` acting by scaling, as `Bℕ ⇒ Type`. -/
abbrev intScaling : EnrichedFunctor Type (Deloop ℕ) Type := actionFunctor ℕ ℤ

/-- The enriched left Kan extension (induction) of the `(ℕ, ·)`-set `ℤ` along `Bℕ → Bℤ` at the
object of `Bℤ`: the cocone with vertex `Bℤ(K-, ⋆) ⊗_{Bℕ} ℤ = ℤ ×_ℕ ℤ`.
Catalogue: ht-def-left-kan-extension-3. -/
def inductionCocone_prepWitness : LanCocone natToInt intScaling (Deloop.star ℤ) :=
  lanCoconeType _ _ _

/-- `ℤ ×_ℕ ℤ` is the weighted colimit `Bℤ(K-, ⋆) ⊗_{Bℕ} ℤ`. -/
theorem isColimit_inductionCocone_prepWitness : inductionCocone_prepWitness.IsColimit :=
  isColimit_lanCoconeType _ _ _

/-- The enriched left Kan extension of the `(ℕ, ·)`-set `ℤ` along `Bℕ → Bℤ` exists.
Catalogue: ht-def-left-kan-extension-3. -/
theorem hasEnrichedLeftKanExtension_induction_prepWitness :
    HasEnrichedLeftKanExtension natToInt intScaling :=
  hasEnrichedLeftKanExtension_type _ _

end CategoryTheory.Enriched.Sanity.PrepWitness

namespace LimitsWeightedModels

open CategoryTheory CategoryTheory.Enriched MonoidalCategory Opposite
open CategoryTheory.Enriched.Sanity CategoryTheory.Enriched.Sanity.PrepWitness

attribute [local instance] MonoidalClosed.enrichedCategorySelf

section Yoneda

/-- Unit law of a `Type`-category on elements: composing `g` with the identity of its target
gives `g` (`1_e ∘ g = g`). -/
theorem eComp_eId {D : Type} [EnrichedCategory Type D] {d e : D}
    (g : d ⟶[Type] e) : eComp Type d e e (g, eId Type e PUnit.unit) = g :=
  ConcreteCategory.congr_hom (e_comp_id Type d e) g

/-- Unit law of a `Type`-category on elements: composing the identity of the source with `g`
gives `g` (`g ∘ 1_d = g`). -/
theorem eId_eComp {D : Type} [EnrichedCategory Type D] {d e : D}
    (g : d ⟶[Type] e) : eComp Type d d e (eId Type d PUnit.unit, g) = g :=
  ConcreteCategory.congr_hom (e_id_comp Type d e) g

/-- Associativity of a `Type`-category on elements. -/
theorem eComp_assoc {D : Type} [EnrichedCategory Type D] {a b c e : D}
    (f : a ⟶[Type] b) (g : b ⟶[Type] c) (h : c ⟶[Type] e) :
    eComp Type a c e (eComp Type a b c (f, g), h) = eComp Type a b e (f, eComp Type b c e (g, h)) :=
  ConcreteCategory.congr_hom (e_assoc Type a b c e)
    ((f, (g, h)) : (a ⟶[Type] b) × ((b ⟶[Type] c) × (c ⟶[Type] e)))

/-- The representable `Type`-functor `D(d, -) : D ⇒ Type`, acting by postcomposition. -/
def representable {D : Type} [EnrichedCategory Type D] (d : D) :
    EnrichedFunctor Type D Type where
  obj e := d ⟶[Type] e
  map e e' := ↾fun f ↦ lam fun g ↦ eComp Type d e e' (g, f)
  map_id e := by
    ext ⟨⟩
    exact ihom_ext fun g ↦ eComp_eId g
  map_comp e e' e'' := by
    ext ⟨f, f'⟩
    exact ihom_ext fun g ↦ (eComp_assoc g f f').symm

/-- The corepresentable weight `D(-, d) : Dᵒᵖ ⇒ Type`, acting by precomposition. -/
def coRepresentable {D : Type} [EnrichedCategory Type D] (d : D) :
    EnrichedFunctor Type Dᵒᵖ Type where
  obj e := e.unop ⟶[Type] d
  map e e' := ↾fun f ↦ lam fun φ ↦ eComp Type e'.unop e.unop d (f, φ)
  map_id e := by
    ext ⟨⟩
    exact ihom_ext fun φ ↦ eId_eComp φ
  map_comp e e' e'' := by
    ext ⟨f, f'⟩
    exact ihom_ext fun φ ↦
      eComp_assoc (D := D) (a := e''.unop) (b := e'.unop) (c := e.unop) f' f φ

/-- The Yoneda cone: vertex `F d`, legs `F_{d,e} : D(d, e) → [F d, F e]`. -/
def yonedaCone {D : Type} [EnrichedCategory Type D] (F : EnrichedFunctor Type D Type) (d : D) :
    WeightedCone (representable d) F where
  pt := F.obj d
  π e := F.map d e
  naturality e e' := by
    have h : MonoidalClosed.uncurry ((representable d).map e e') = eComp Type d e e' := by
      ext ⟨g, f⟩
      rfl
    rw [h]
    exact F.map_comp d e e'

/-- Riehl, Ex. 7.4.4 (limits): the Yoneda cone is a weighted limit, `lim_{D(d,-)} F ≅ F d`. -/
theorem isLimit_yonedaCone {D : Type} [EnrichedCategory Type D]
    (F : EnrichedFunctor Type D Type) (d : D) : (yonedaCone F d).IsLimit := by
  intro A m μ hμ
  have key : ∀ (e : D) (a : A) (f : d ⟶[Type] e) (x : m),
      ev (μ e (a, f)) x = ev (F.map d e f) (ev (μ d (a, eId Type d PUnit.unit)) x) := by
    intro e a f x
    have h : ev (μ e (a, eComp Type d d e (eId Type d PUnit.unit, f))) x =
        ev (F.map d e f) (ev (μ d (a, eId Type d PUnit.unit)) x) :=
      congrArg (fun φ ↦ ev (φ ((a, eId Type d PUnit.unit), f)) x) (hμ d e)
    rwa [eId_eComp] at h
  refine ⟨↾fun a ↦ μ d (a, eId Type d PUnit.unit), fun e ↦ ?_, fun g hg ↦ ?_⟩
  · ext ⟨a, f⟩
    exact ihom_ext fun x ↦ (key e a f x).symm
  · ext a
    refine ihom_ext fun x ↦ ?_
    have h : ev (F.map d d (eId Type d PUnit.unit)) (ev (g a) x) =
        ev (μ d (a, eId Type d PUnit.unit)) x :=
      congrArg (fun φ ↦ ev (φ (a, eId Type d PUnit.unit)) x) (hg d)
    have hid : F.map d d (eId Type d PUnit.unit) = eId Type (F.obj d) PUnit.unit :=
      ConcreteCategory.congr_hom (F.map_id d) PUnit.unit
    rw [hid] at h
    exact h

/-- The co-Yoneda cocone: vertex `F d`, legs `F_{e,d} : D(e, d) → [F e, F d]`. -/
def coYonedaCocone {D : Type} [EnrichedCategory Type D] (F : EnrichedFunctor Type D Type)
    (d : D) : WeightedCocone (coRepresentable d) F where
  pt := F.obj d
  ι e := F.map e d
  naturality e e' := by
    ext ⟨f, φ⟩
    exact ConcreteCategory.congr_hom (F.map_comp e e' d)
      ((f, φ) : (e ⟶[Type] e') × (e' ⟶[Type] d))

/-- Riehl, Ex. 7.4.4 (colimits): the co-Yoneda cocone is a weighted colimit,
`colim_{D(-,d)} F ≅ F d`. -/
theorem isColimit_coYonedaCocone {D : Type} [EnrichedCategory Type D]
    (F : EnrichedFunctor Type D Type) (d : D) : (coYonedaCocone F d).IsColimit := by
  intro A m ν hν
  have key : ∀ (e : D) (φ : e ⟶[Type] d) (a : A) (x : F.obj e),
      ev (ν e (φ, a)) x = ev (ν d (eId Type d PUnit.unit, a)) (ev (F.map e d φ) x) := by
    intro e φ a x
    have h : ev (ν e (eComp Type e d d (φ, eId Type d PUnit.unit), a)) x =
        ev (ν d (eId Type d PUnit.unit, a)) (ev (F.map e d φ) x) :=
      congrArg (fun ψ ↦ ev (ψ (φ, (eId Type d PUnit.unit, a))) x) (hν e d)
    rwa [eComp_eId] at h
  refine ⟨↾fun a ↦ ν d (eId Type d PUnit.unit, a), fun e ↦ ?_, fun g hg ↦ ?_⟩
  · ext ⟨φ, a⟩
    exact ihom_ext fun x ↦ (key e φ a x).symm
  · ext a
    refine ihom_ext fun x ↦ ?_
    have h : ev (g a) (ev (F.map d d (eId Type d PUnit.unit)) x) =
        ev (ν d (eId Type d PUnit.unit, a)) x :=
      congrArg (fun ψ ↦ ev (ψ (eId Type d PUnit.unit, a)) x) (hg d)
    have hid : F.map d d (eId Type d PUnit.unit) = eId Type (F.obj d) PUnit.unit :=
      ConcreteCategory.congr_hom (F.map_id d) PUnit.unit
    rw [hid] at h
    exact h

end Yoneda

section Model

/-- The cone over the `S₃`-set `Fin 3` (as `BS₃ ⇒ Type`) weighted by the representable
`BS₃(⋆, -)`, the regular `S₃`-set: vertex `Fin 3`, legs the action maps `g ↦ (x ↦ g • x)`
(Riehl, *Categorical homotopy theory*, Ex. 7.4.4). Witness: uncited. -/
def representableCone : WeightedCone (representable (Deloop.star (Equiv.Perm (Fin 3))))
    (actionFunctor (Equiv.Perm (Fin 3)) (Fin 3)) :=
  yonedaCone _ _

/-- Riehl, Ex. 7.4.4 at the witness: the representable-weighted cone is a weighted limit,
`lim_{BS₃(⋆,-)} Fin 3 ≅ Fin 3`. -/
theorem representableCone_first : representableCone.IsLimit :=
  isLimit_yonedaCone _ _

/-- The weight is the regular `S₃`-set, not the point: it has two distinct elements. -/
theorem representableCone_sep_weight :
    ∃ g h : (representable (Deloop.star (Equiv.Perm (Fin 3)))).obj (Deloop.star _), g ≠ h :=
  ⟨(1 : Equiv.Perm (Fin 3)), (Equiv.swap 0 1 : Equiv.Perm (Fin 3)), fun h ↦
    absurd (congrArg (fun σ : Equiv.Perm (Fin 3) ↦ σ 0) h) (by decide)⟩

/-- The vertex is the three-point set `Fin 3`. -/
theorem representableCone_sep_pt : Nonempty (representableCone.pt ≃ Fin 3) :=
  ⟨Equiv.refl _⟩

/-- The leg at the transposition `(0 1)` moves `0` to `1`: the legs are not constant. -/
theorem representableCone_sep_leg :
    ev (representableCone.π (Deloop.star _) (Equiv.swap 0 1 : Equiv.Perm (Fin 3)))
      (0 : Fin 3) = (1 : Fin 3) :=
  rfl

/-- No point of the vertex is fixed by every leg, so the vertex is not the conical limit (the
fixed points, which are empty here). -/
theorem representableCone_sep_noFixed : ∀ x : Fin 3,
    ∃ g : Equiv.Perm (Fin 3), ev (representableCone.π (Deloop.star _) g) x ≠ x := by
  have h : ∀ x : Fin 3, ∃ g : Equiv.Perm (Fin 3), g x ≠ x := by decide
  exact h

/-- The `BS₃(⋆, -)`-weighted limit of the `S₃`-set `Fin 3` exists in `Type`.
Witness: uncited. -/
theorem hasWeightedLimit_representable :
    HasWeightedLimit (representable (Deloop.star (Equiv.Perm (Fin 3))))
      (actionFunctor (Equiv.Perm (Fin 3)) (Fin 3)) :=
  ⟨⟨_, representableCone_first⟩⟩

/-- Riehl, Ex. 7.4.4 at the witness: the weighted limit can be taken to be `Fin 3`, the value
of the diagram at the representing object. -/
theorem hasWeightedLimit_representable_first :
    ∃ c : WeightedCone (representable (Deloop.star (Equiv.Perm (Fin 3))))
      (actionFunctor (Equiv.Perm (Fin 3)) (Fin 3)), c.IsLimit ∧ c.pt = Fin 3 :=
  ⟨_, representableCone_first, rfl⟩

/-- Every weighted limit cone of the witness has two distinct points in its vertex: `Fin 3`
embeds in it through the universal property. -/
theorem hasWeightedLimit_representable_sep :
    ∀ c : WeightedCone (representable (Deloop.star (Equiv.Perm (Fin 3))))
      (actionFunctor (Equiv.Perm (Fin 3)) (Fin 3)), c.IsLimit → ∃ x y : c.pt, x ≠ y := by
  intro c hc
  let F := actionFunctor (Equiv.Perm (Fin 3)) (Fin 3)
  let μ : ∀ e, PUnit ⊗ (representable (Deloop.star (Equiv.Perm (Fin 3)))).obj e ⟶
      EnrichedCategory.Hom (V := Type) (Fin 3) (F.obj e) := fun e ↦ ↾fun p ↦ F.map _ e p.2
  obtain ⟨g, hg, -⟩ := hc PUnit (Fin 3) μ (fun e e' ↦ by
    ext ⟨⟨u, f⟩, f'⟩
    exact ConcreteCategory.congr_hom (F.map_comp _ e e')
      ((f, f') : Equiv.Perm (Fin 3) × Equiv.Perm (Fin 3)))
  have key : ∀ x : Fin 3, ev (c.π (Deloop.star _) (1 : Equiv.Perm (Fin 3)))
      (ev (g PUnit.unit) x) = x := fun x ↦
    (congrArg (fun φ ↦ ev (φ ((PUnit.unit, (1 : Equiv.Perm (Fin 3))) :
      PUnit × Equiv.Perm (Fin 3))) x) (hg (Deloop.star _))).trans (one_smul (Equiv.Perm (Fin 3)) x)
  refine ⟨ev (g PUnit.unit) 0, ev (g PUnit.unit) 1, fun h ↦ ?_⟩
  have h01 := (key 0).symm.trans ((congrArg _ h).trans (key 1))
  have h01' : (0 : Fin 3) = 1 := h01
  exact absurd h01' (by decide)

/-- The cocone under the `S₃`-set `Fin 3` (as `BS₃ ⇒ Type`) weighted by the corepresentable
`BS₃(-, ⋆)`: vertex `Fin 3`, legs the action maps (Riehl, *Categorical homotopy theory*,
Ex. 7.4.4, the colimit half). Witness: uncited. -/
def coRepresentableCocone :
    WeightedCocone (coRepresentable (Deloop.star (Equiv.Perm (Fin 3))))
      (actionFunctor (Equiv.Perm (Fin 3)) (Fin 3)) :=
  coYonedaCocone _ _

/-- Riehl, Ex. 7.4.4 at the witness: the corepresentable-weighted cocone is a weighted colimit,
`colim_{BS₃(-,⋆)} Fin 3 ≅ Fin 3`. -/
theorem coRepresentableCocone_first : coRepresentableCocone.IsColimit :=
  isColimit_coYonedaCocone _ _

/-- The vertex is the three-point set `Fin 3`. -/
theorem coRepresentableCocone_sep_pt : Nonempty (coRepresentableCocone.pt ≃ Fin 3) :=
  ⟨Equiv.refl _⟩

/-- The leg at the transposition `(0 1)` moves `0` to `1`: the legs are not constant. -/
theorem coRepresentableCocone_sep_leg :
    ev (coRepresentableCocone.ι (Deloop.star _) (Equiv.swap 0 1 : Equiv.Perm (Fin 3)))
      (0 : Fin 3) = (1 : Fin 3) :=
  rfl

/-- The vertex is not the conical colimit (the single orbit): the legs separate points. -/
theorem coRepresentableCocone_sep_orbit :
    ev (coRepresentableCocone.ι (Deloop.star _) (1 : Equiv.Perm (Fin 3))) (0 : Fin 3) ≠
      ev (coRepresentableCocone.ι (Deloop.star _) (1 : Equiv.Perm (Fin 3))) (1 : Fin 3) :=
  (by decide : (0 : Fin 3) ≠ 1)

/-- The `BS₃(-, ⋆)`-weighted colimit of the `S₃`-set `Fin 3` exists in `Type`.
Witness: uncited. -/
theorem hasWeightedColimit_coRepresentable :
    HasWeightedColimit (coRepresentable (Deloop.star (Equiv.Perm (Fin 3))))
      (actionFunctor (Equiv.Perm (Fin 3)) (Fin 3)) :=
  ⟨⟨_, coRepresentableCocone_first⟩⟩

/-- Riehl, Ex. 7.4.4 at the witness: the weighted colimit can be taken to be `Fin 3`. -/
theorem hasWeightedColimit_coRepresentable_first :
    ∃ c : WeightedCocone (coRepresentable (Deloop.star (Equiv.Perm (Fin 3))))
      (actionFunctor (Equiv.Perm (Fin 3)) (Fin 3)), c.IsColimit ∧ c.pt = Fin 3 :=
  ⟨_, coRepresentableCocone_first, rfl⟩

/-- A weighted colimit cocone of the witness whose vertex has two distinct points. -/
theorem hasWeightedColimit_coRepresentable_sep :
    ∃ c : WeightedCocone (coRepresentable (Deloop.star (Equiv.Perm (Fin 3))))
      (actionFunctor (Equiv.Perm (Fin 3)) (Fin 3)), c.IsColimit ∧ ∃ x y : c.pt, x ≠ y :=
  ⟨_, coRepresentableCocone_first, (0 : Fin 3), (1 : Fin 3),
    (by decide : (0 : Fin 3) ≠ 1)⟩

/-- Every weighted colimit cocone of the witness has two distinct points in its vertex: the leg
at `1` embeds `Fin 3` in it, split by the universal property. -/
theorem hasWeightedColimit_coRepresentable_sep_all :
    ∀ c : WeightedCocone (coRepresentable (Deloop.star (Equiv.Perm (Fin 3))))
      (actionFunctor (Equiv.Perm (Fin 3)) (Fin 3)), c.IsColimit → ∃ x y : c.pt, x ≠ y := by
  intro c hc
  let F := actionFunctor (Equiv.Perm (Fin 3)) (Fin 3)
  let ν : ∀ e, (coRepresentable (Deloop.star (Equiv.Perm (Fin 3)))).obj (op e) ⊗ PUnit ⟶
      EnrichedCategory.Hom (V := Type) (F.obj e) (Fin 3) := fun e ↦ ↾fun p ↦ F.map e _ p.1
  obtain ⟨g, hg, -⟩ := hc PUnit (Fin 3) ν (fun e e' ↦ by
    ext ⟨f, ⟨φ, u⟩⟩
    exact ConcreteCategory.congr_hom (F.map_comp e e' _)
      ((f, φ) : Equiv.Perm (Fin 3) × Equiv.Perm (Fin 3)))
  have key : ∀ x : Fin 3, ev (g PUnit.unit)
      (ev (c.ι (Deloop.star _) (1 : Equiv.Perm (Fin 3))) x) = x := fun x ↦
    (congrArg (fun φ ↦ ev (φ (((1 : Equiv.Perm (Fin 3)), PUnit.unit) :
      Equiv.Perm (Fin 3) × PUnit)) x) (hg (Deloop.star _))).trans
        (one_smul (Equiv.Perm (Fin 3)) x)
  refine ⟨ev (c.ι (Deloop.star _) (1 : Equiv.Perm (Fin 3))) (0 : Fin 3),
    ev (c.ι (Deloop.star _) (1 : Equiv.Perm (Fin 3))) (1 : Fin 3), fun h ↦ ?_⟩
  have h01 := (key 0).symm.trans ((congrArg _ h).trans (key 1))
  have h01' : (0 : Fin 3) = 1 := h01
  exact absurd h01' (by decide)

/-- Sets are complete over themselves: the weighted limit of `F` by `W` is the set of
`V`-natural families `Wd → Fd` (`limCone`). Witness: uncited. -/
theorem hasWeightedLimits_type : HasWeightedLimits Type Type :=
  ⟨fun _ _ W F ↦ ⟨⟨limCone W F, isLimit_limCone W F⟩⟩⟩

/-- Riehl, Thm. 7.6.3 (the forward direction, cotensor half and the empty conical limit) at the
witness, derived from `hasWeightedLimits_type`: `Type` has every cotensor `{v, m}` (one-point
weights, Ex. 7.4.3) and a `Type`-terminal object. -/
theorem hasWeightedLimits_type_first :
    (∀ v m : Type, ∃ (c : Type) (e : v ⟶ EnrichedCategory.Hom (V := Type) c m),
      IsCotensor v m c e) ∧
    ∃ L : Type, ∀ x : Type,
      Nonempty (Limits.IsTerminal (EnrichedCategory.Hom (V := Type) x L)) := by
  refine ⟨fun v m ↦ ?_, ?_⟩
  · obtain ⟨c, hc⟩ := (hasWeightedLimits_type.hasWeightedLimit PUnit (pointDiagram v)
      (pointDiagram m)).exists_isLimit
    exact ⟨c.pt, c.π PUnit.unit, (isLimit_point_iff_isCotensor v m c).1 hc⟩
  · have := hasWeightedLimits_type
    exact exists_terminal_of_hasWeightedLimits (V := Type) (M := Type)

/-- The completeness of `Type` yields the representable-weighted limit of the `S₃`-set
`Fin 3`, and it is not a one-point set. -/
theorem hasWeightedLimits_type_sep_representable :
    ∃ c : WeightedCone (representable (Deloop.star (Equiv.Perm (Fin 3))))
      (actionFunctor (Equiv.Perm (Fin 3)) (Fin 3)), c.IsLimit ∧ ∃ x y : c.pt, x ≠ y := by
  obtain ⟨c, hc⟩ := (hasWeightedLimits_type.hasWeightedLimit _
    (representable (Deloop.star (Equiv.Perm (Fin 3))))
    (actionFunctor (Equiv.Perm (Fin 3)) (Fin 3))).exists_isLimit
  exact ⟨c, hc, hasWeightedLimit_representable_sep c hc⟩

/-- Sets are cocomplete over themselves: the weighted colimit of `F` by `W` is
`Σ d, W d × F d` modulo the `D`-action (`colimCocone`). Witness: uncited. -/
theorem hasWeightedColimits_type : HasWeightedColimits Type Type :=
  ⟨fun _ _ W F ↦ ⟨⟨colimCocone W F, isColimit_colimCocone W F⟩⟩⟩

/-- Riehl, Thm. 7.6.3 (dual, forward direction: tensor half and the empty conical colimit) at the
witness, derived from `hasWeightedColimits_type`: `Type` has every tensor `v ⊙ m` (one-point
weights, Ex. 7.4.3) and a `Type`-initial object. -/
theorem hasWeightedColimits_type_first :
    (∀ v m : Type, ∃ (t : Type) (e : v ⟶ EnrichedCategory.Hom (V := Type) m t),
      IsTensor v m t e) ∧
    ∃ I : Type, ∀ x : Type,
      Nonempty (Limits.IsTerminal (EnrichedCategory.Hom (V := Type) I x)) := by
  refine ⟨fun v m ↦ ?_, ?_⟩
  · obtain ⟨c, hc⟩ := (hasWeightedColimits_type.hasWeightedColimit PUnit (pointOpDiagram v)
      (pointDiagram m)).exists_isColimit
    exact ⟨c.pt, c.ι PUnit.unit, (isColimit_point_iff_isTensor v m c).1 hc⟩
  · have := hasWeightedColimits_type
    exact exists_initial_of_hasWeightedColimits (V := Type) (M := Type)

/-- The cocompleteness of `Type` yields the corepresentable-weighted colimit of the `S₃`-set
`Fin 3`, and every such colimit has two distinct points. -/
theorem hasWeightedColimits_type_sep_coRepresentable :
    ∃ c : WeightedCocone (coRepresentable (Deloop.star (Equiv.Perm (Fin 3))))
      (actionFunctor (Equiv.Perm (Fin 3)) (Fin 3)), c.IsColimit ∧ ∃ x y : c.pt, x ≠ y := by
  obtain ⟨c, hc⟩ := (hasWeightedColimits_type.hasWeightedColimit _
    (coRepresentable (Deloop.star (Equiv.Perm (Fin 3))))
    (actionFunctor (Equiv.Perm (Fin 3)) (Fin 3))).exists_isColimit
  exact ⟨c, hc, hasWeightedColimit_coRepresentable_sep_all c hc⟩

/-- Two tensors `v ⊙ m` in `Type` are in bijection (uniqueness of the universal property). -/
theorem isTensor_equiv {v m t t' : Type} {e : v ⟶ EnrichedCategory.Hom (V := Type) m t}
    {e' : v ⟶ EnrichedCategory.Hom (V := Type) m t'} (he : IsTensor v m t e)
    (he' : IsTensor v m t' e') : Nonempty (t ≃ t') := by
  obtain ⟨g, hg, -⟩ := he PUnit t' (↾fun p ↦ e' p.1)
  obtain ⟨g', hg', -⟩ := he' PUnit t (↾fun p ↦ e p.1)
  have k : ∀ w y, ev (g PUnit.unit) (ev (e w) y) = ev (e' w) y := fun w y ↦
    congrArg (fun φ ↦ ev (φ ((w, PUnit.unit) : v × PUnit)) y) hg
  have k' : ∀ w y, ev (g' PUnit.unit) (ev (e' w) y) = ev (e w) y := fun w y ↦
    congrArg (fun φ ↦ ev (φ ((w, PUnit.unit) : v × PUnit)) y) hg'
  have u := (he PUnit t (↾fun p ↦ e p.1)).unique
    (y₁ := ↾fun _ ↦ lam fun z ↦ ev (g' PUnit.unit) (ev (g PUnit.unit) z))
    (y₂ := ↾fun _ ↦ lam id)
    (by ext ⟨w, _⟩; exact ihom_ext fun y ↦ (congrArg _ (k w y)).trans (k' w y))
    (by ext ⟨w, _⟩; exact ihom_ext fun y ↦ rfl)
  have u' := (he' PUnit t' (↾fun p ↦ e' p.1)).unique
    (y₁ := ↾fun _ ↦ lam fun z ↦ ev (g PUnit.unit) (ev (g' PUnit.unit) z))
    (y₂ := ↾fun _ ↦ lam id)
    (by ext ⟨w, _⟩; exact ihom_ext fun y ↦ (congrArg _ (k' w y)).trans (k w y))
    (by ext ⟨w, _⟩; exact ihom_ext fun y ↦ rfl)
  exact ⟨⟨ev (g PUnit.unit), ev (g' PUnit.unit),
    fun z ↦ congrArg (fun φ ↦ ev (φ PUnit.unit) z) u,
    fun z ↦ congrArg (fun φ ↦ ev (φ PUnit.unit) z) u'⟩⟩

/-- Two cotensors `{v, m}` in `Type` are in bijection (uniqueness of the universal property). -/
theorem isCotensor_equiv {v m c c' : Type} {e : v ⟶ EnrichedCategory.Hom (V := Type) c m}
    {e' : v ⟶ EnrichedCategory.Hom (V := Type) c' m} (he : IsCotensor v m c e)
    (he' : IsCotensor v m c' e') : Nonempty (c ≃ c') := by
  obtain ⟨g, hg, -⟩ := he' PUnit c (↾fun p ↦ e p.2)
  obtain ⟨g', hg', -⟩ := he PUnit c' (↾fun p ↦ e' p.2)
  have k : ∀ w y, ev (e' w) (ev (g PUnit.unit) y) = ev (e w) y := fun w y ↦
    congrArg (fun φ ↦ ev (φ ((PUnit.unit, w) : PUnit × v)) y) hg
  have k' : ∀ w y, ev (e w) (ev (g' PUnit.unit) y) = ev (e' w) y := fun w y ↦
    congrArg (fun φ ↦ ev (φ ((PUnit.unit, w) : PUnit × v)) y) hg'
  have u := (he PUnit c (↾fun p ↦ e p.2)).unique
    (y₁ := ↾fun _ ↦ lam fun z ↦ ev (g' PUnit.unit) (ev (g PUnit.unit) z))
    (y₂ := ↾fun _ ↦ lam id)
    (by ext ⟨_, w⟩; exact ihom_ext fun y ↦ (k' w _).trans (k w y))
    (by ext ⟨_, w⟩; exact ihom_ext fun y ↦ rfl)
  have u' := (he' PUnit c' (↾fun p ↦ e' p.2)).unique
    (y₁ := ↾fun _ ↦ lam fun z ↦ ev (g PUnit.unit) (ev (g' PUnit.unit) z))
    (y₂ := ↾fun _ ↦ lam id)
    (by ext ⟨_, w⟩; exact ihom_ext fun y ↦ (k w _).trans (k' w y))
    (by ext ⟨_, w⟩; exact ihom_ext fun y ↦ rfl)
  exact ⟨⟨ev (g PUnit.unit), ev (g' PUnit.unit),
    fun z ↦ congrArg (fun φ : PUnit ⟶ EnrichedCategory.Hom (V := Type) c c ↦ ev (φ PUnit.unit) z) u,
    fun z ↦ congrArg (fun φ : PUnit ⟶ EnrichedCategory.Hom (V := Type) c' c' ↦
      ev (φ PUnit.unit) z) u'⟩⟩

/-- Witness: uncited. -/
theorem bicomplete_type : Bicomplete Type Type :=
  bicomplete_self Type

/-- Riehl, p. 91 prose following Cor. 7.6.4, at the witness: the tensors and cotensors supplied
by the bicompleteness of `Type` are the products `m × v` and the function sets `v → m`. -/
theorem bicomplete_type_first : ∀ v m : Type,
    Nonempty ((bicomplete_type.tensored v m).choose ≃ (m ⊗ v)) ∧
      Nonempty ((bicomplete_type.cotensored v m).choose ≃ (ihom v).obj m) := fun v m ↦
  ⟨isTensor_equiv (bicomplete_type.tensored v m).choose_spec.choose_spec
      (isTensor_tensorObj Type v m),
    isCotensor_equiv (bicomplete_type.cotensored v m).choose_spec.choose_spec
      (isCotensor_ihom Type v m)⟩

section EndFormula

/-- The cotensor `{Wd, Fd}` that the bicompleteness of `Type` supplies. -/
noncomputable def cot {D : Type} [EnrichedCategory Type D]
    (W F : EnrichedFunctor Type D Type) (d : D) : Type :=
  (bicomplete_type.cotensored (W.obj d) (F.obj d)).choose

/-- Its counit `Wd → [{Wd, Fd}, Fd]`. -/
noncomputable def cotUnit {D : Type} [EnrichedCategory Type D]
    (W F : EnrichedFunctor Type D Type) (d : D) :
    W.obj d ⟶ EnrichedCategory.Hom (V := Type) (cot W F d) (F.obj d) :=
  (bicomplete_type.cotensored (W.obj d) (F.obj d)).choose_spec.choose

/-- The counit exhibits the cotensor. -/
theorem isCotensor_cotUnit {D : Type} [EnrichedCategory Type D]
    (W F : EnrichedFunctor Type D Type) (d : D) :
    IsCotensor (W.obj d) (F.obj d) (cot W F d) (cotUnit W F d) :=
  (bicomplete_type.cotensored (W.obj d) (F.obj d)).choose_spec.choose_spec

/-- A point of `{Wd, Fd}` read as a map `Wd → Fd` through the counit. -/
noncomputable def cotRead {D : Type} [EnrichedCategory Type D]
    (W F : EnrichedFunctor Type D Type) (d : D) (c : cot W F d) (w : W.obj d) : F.obj d :=
  ev (cotUnit W F d w) c

/-- Reading points of the cotensor as maps is a bijection. -/
theorem cotRead_bijective {D : Type} [EnrichedCategory Type D]
    (W F : EnrichedFunctor Type D Type) (d : D) : Function.Bijective (cotRead W F d) := by
  constructor
  · intro c c' h
    have u := (isCotensor_cotUnit W F d PUnit PUnit
      (↾fun p ↦ lam fun _ ↦ cotRead W F d c p.2)).unique
      (y₁ := ↾fun _ ↦ lam fun _ ↦ c) (y₂ := ↾fun _ ↦ lam fun _ ↦ c')
      (by ext ⟨_, w⟩; exact ihom_ext fun _ ↦ rfl)
      (by ext ⟨_, w⟩; exact ihom_ext fun _ ↦ congrFun h.symm w)
    exact congrArg (fun φ : PUnit ⟶ EnrichedCategory.Hom (V := Type) PUnit (cot W F d) ↦
      ev (φ PUnit.unit) PUnit.unit) u
  · intro φ
    obtain ⟨g, hg, -⟩ := isCotensor_cotUnit W F d PUnit PUnit (↾fun p ↦ lam fun _ ↦ φ p.2)
    exact ⟨ev (g PUnit.unit) PUnit.unit, funext fun w ↦
      congrArg (fun ψ ↦ ev (ψ ((PUnit.unit, w) : PUnit × W.obj d)) PUnit.unit) hg⟩

/-- The equalizer of `Π_d {Wd, Fd} ⇉ Π_{d,d'} {D(d,d') ⊗ Wd, Fd'}` in `Type`, built from the
supplied cotensors. -/
def EndPt {D : Type} [EnrichedCategory Type D]
    (W F : EnrichedFunctor Type D Type) : Type :=
  { x : ∀ d, cot W F d // ∀ (d d' : D) (f : EnrichedCategory.Hom (V := Type) d d')
      (w : W.obj d), cotRead W F d' (x d') (ev (W.map d d' f) w) =
        ev (F.map d d' f) (cotRead W F d (x d) w) }

/-- The weighted cone on the equalizer of cotensors. -/
noncomputable def endCone {D : Type} [EnrichedCategory Type D]
    (W F : EnrichedFunctor Type D Type) : WeightedCone W F where
  pt := EndPt W F
  π d := ↾fun w ↦ lam fun x ↦ cotRead W F d (x.1 d) w
  naturality d d' := by
    ext ⟨w, f⟩
    exact ihom_ext fun x ↦ x.2 d d' f w

/-- The equalizer of the supplied cotensors is the weighted limit `lim_W F` (the end formula
`lim_W F = ∫_d {Wd, Fd}` of Riehl's proof of Thm. 7.6.3, in `Type`). -/
theorem isLimit_endCone {D : Type} [EnrichedCategory Type D]
    (W F : EnrichedFunctor Type D Type) : (endCone W F).IsLimit := by
  intro A m μ hμ
  have hμ' : ∀ d d' f a w x, ev (μ d' (a, ev (W.map d d' f) w)) x =
      ev (F.map d d' f) (ev (μ d (a, w)) x) := fun d d' f a w x ↦
    congrArg (fun φ ↦ ev (φ ((a, w), f)) x) (hμ d d')
  let inv := fun d ↦ Function.surjInv (cotRead_bijective W F d).2
  have hinv : ∀ d φ, cotRead W F d (inv d φ) = φ := fun d ↦
    Function.surjInv_eq (cotRead_bijective W F d).2
  refine ⟨↾fun a ↦ lam fun x ↦ (⟨fun d ↦ inv d fun w ↦ ev (μ d (a, w)) x,
    fun d d' f w ↦ ?_⟩ : EndPt W F), fun d ↦ ?_, fun g hg ↦ ?_⟩
  · rw [hinv, hinv]
    exact hμ' d d' f a w x
  · ext ⟨a, w⟩
    exact ihom_ext fun x ↦ congrFun (hinv d _) w
  · ext a
    refine ihom_ext fun x ↦ Subtype.ext (funext fun d ↦ ?_)
    refine (cotRead_bijective W F d).1 ?_
    refine funext fun w ↦ ?_
    show cotRead W F d ((ev (g a) x).1 d) w = cotRead W F d (inv d _) w
    rw [hinv]
    exact congrArg (fun φ ↦ ev (φ (a, w)) x) (hg d)

end EndFormula

/-- Riehl, Cor. 7.6.4 (limit half) at the witness: `Type`-completeness derived from the
cotensors supplied by `bicomplete_type`, every `lim_W F` being the equalizer of cotensors
`endCone W F`. -/
theorem bicomplete_type_first_complete : HasWeightedLimits Type Type :=
  ⟨fun _ _ W F ↦ ⟨⟨endCone W F, isLimit_endCone W F⟩⟩⟩

section CoendFormula

/-- The tensor `W(op d) ⊙ Fd` that the bicompleteness of `Type` supplies. -/
noncomputable def ten {D : Type} [EnrichedCategory Type D]
    (W : EnrichedFunctor Type Dᵒᵖ Type) (F : EnrichedFunctor Type D Type) (d : D) : Type :=
  (bicomplete_type.tensored (W.obj (op d)) (F.obj d)).choose

/-- Its unit `W(op d) → [Fd, W(op d) ⊙ Fd]`. -/
noncomputable def tenUnit {D : Type} [EnrichedCategory Type D]
    (W : EnrichedFunctor Type Dᵒᵖ Type) (F : EnrichedFunctor Type D Type) (d : D) :
    W.obj (op d) ⟶ EnrichedCategory.Hom (V := Type) (F.obj d) (ten W F d) :=
  (bicomplete_type.tensored (W.obj (op d)) (F.obj d)).choose_spec.choose

/-- The unit exhibits the tensor. -/
theorem isTensor_tenUnit {D : Type} [EnrichedCategory Type D]
    (W : EnrichedFunctor Type Dᵒᵖ Type) (F : EnrichedFunctor Type D Type) (d : D) :
    IsTensor (W.obj (op d)) (F.obj d) (ten W F d) (tenUnit W F d) :=
  (bicomplete_type.tensored (W.obj (op d)) (F.obj d)).choose_spec.choose_spec

/-- The map `W(op d) × Fd → W(op d) ⊙ Fd` given by the unit. -/
noncomputable def tenRead {D : Type} [EnrichedCategory Type D]
    (W : EnrichedFunctor Type Dᵒᵖ Type) (F : EnrichedFunctor Type D Type) (d : D)
    (p : W.obj (op d) × F.obj d) : ten W F d :=
  ev (tenUnit W F d p.1) p.2

/-- The unit map `W(op d) × Fd → W(op d) ⊙ Fd` is a bijection. -/
theorem tenRead_bijective {D : Type} [EnrichedCategory Type D]
    (W : EnrichedFunctor Type Dᵒᵖ Type) (F : EnrichedFunctor Type D Type) (d : D) :
    Function.Bijective (tenRead W F d) := by
  constructor
  · obtain ⟨g, hg, -⟩ := isTensor_tenUnit W F d PUnit (W.obj (op d) × F.obj d)
      (↾fun p ↦ lam fun y ↦ (p.1, y))
    intro p q h
    have k : ∀ r : W.obj (op d) × F.obj d, ev (g PUnit.unit) (tenRead W F d r) = r :=
      fun r ↦ congrArg (fun φ ↦ ev (φ ((r.1, PUnit.unit) : W.obj (op d) × PUnit)) r.2) hg
    rw [← k p, h, k q]
  · have u := (isTensor_tenUnit W F d PUnit Prop (↾fun _ ↦ lam fun _ ↦ True)).unique
      (y₁ := ↾fun _ ↦ lam fun _ ↦ True)
      (y₂ := ↾fun _ ↦ lam fun t ↦ ∃ p, tenRead W F d p = t)
      (by ext ⟨w, _⟩; exact ihom_ext fun _ ↦ rfl)
      (by ext ⟨w, _⟩; exact ihom_ext fun y ↦ eq_true ⟨(w, y), rfl⟩)
    intro t
    have ht := congrArg (fun φ : PUnit ⟶ EnrichedCategory.Hom (V := Type) (ten W F d) Prop ↦
      ev (φ PUnit.unit) t) u
    exact (cast ht trivial : ∃ p, tenRead W F d p = t)

/-- The relation `(d, f^* w ⊙ x) ~ (d', w ⊙ f_* x)` of the coequalizer of tensors. -/
inductive CoendRel {D : Type} [EnrichedCategory Type D]
    (W : EnrichedFunctor Type Dᵒᵖ Type) (F : EnrichedFunctor Type D Type) :
    (Σ d : D, ten W F d) → (Σ d : D, ten W F d) → Prop
  /-- `f : d → d'` identifies `f^* w ⊙ x` at `d` with `w ⊙ f_* x` at `d'`. -/
  | mk (d d' : D) (f : EnrichedCategory.Hom (V := Type) d d') (w : W.obj (op d'))
      (x : F.obj d) :
      CoendRel W F ⟨d, tenRead W F d (ev (W.map (op d') (op d) f) w, x)⟩
        ⟨d', tenRead W F d' (w, ev (F.map d d' f) x)⟩

/-- The weighted cocone on the coequalizer of the supplied tensors. -/
noncomputable def coendCocone {D : Type} [EnrichedCategory Type D]
    (W : EnrichedFunctor Type Dᵒᵖ Type) (F : EnrichedFunctor Type D Type) : WeightedCocone W F where
  pt := Quot (CoendRel W F)
  ι d := ↾fun w ↦ lam fun x ↦ Quot.mk _ ⟨d, tenRead W F d (w, x)⟩
  naturality d d' := by
    ext ⟨f, w⟩
    exact ihom_ext fun x ↦ Quot.sound (CoendRel.mk d d' f w x)

/-- The coequalizer of the supplied tensors is the weighted colimit `colim_W F` (the coend
formula `W ⊗_D F = ∫^d W(op d) ⊙ Fd`, in `Type`). -/
theorem isColimit_coendCocone {D : Type} [EnrichedCategory Type D]
    (W : EnrichedFunctor Type Dᵒᵖ Type) (F : EnrichedFunctor Type D Type) :
    (coendCocone W F).IsColimit := by
  intro A m ν hν
  have hν' : ∀ d d' f w a x, ev (ν d (ev (W.map (op d') (op d) f) w, a)) x =
      ev (ν d' (w, a)) (ev (F.map d d' f) x) := fun d d' f w a x ↦
    congrArg (fun φ ↦ ev (φ (f, (w, a))) x) (hν d d')
  let e := fun d ↦ Equiv.ofBijective _ (tenRead_bijective W F d)
  have hs : ∀ d p, (e d).symm (tenRead W F d p) = p := fun d p ↦ (e d).symm_apply_apply p
  refine ⟨↾fun a ↦ lam (Quot.lift (fun p ↦ ev (ν p.1 (((e p.1).symm p.2).1, a))
    ((e p.1).symm p.2).2) ?_), fun d ↦ ?_, fun g hg ↦ ?_⟩
  · rintro _ _ ⟨d, d', f, w, x⟩
    simp only [hs]
    exact hν' d d' f w a x
  · ext ⟨w, a⟩
    refine ihom_ext fun x ↦ ?_
    show ev (ν d (((e d).symm (tenRead W F d (w, x))).1, a))
      ((e d).symm (tenRead W F d (w, x))).2 = _
    rw [hs]
    rfl
  · ext a
    refine ihom_ext (Quot.ind ?_)
    rintro ⟨d, t⟩
    obtain ⟨⟨w, x⟩, rfl⟩ := (tenRead_bijective W F d).2 t
    show _ = ev (ν d (((e d).symm (tenRead W F d (w, x))).1, a))
      ((e d).symm (tenRead W F d (w, x))).2
    rw [hs]
    exact congrArg (fun φ ↦ ev (φ (w, a)) x) (hg d)

end CoendFormula

/-- Riehl, Cor. 7.6.4 (colimit half) at the witness: `Type`-cocompleteness derived from the
tensors supplied by `bicomplete_type`, every `colim_W F` being the coequalizer of tensors
`coendCocone W F`. -/
theorem bicomplete_type_first_cocomplete : HasWeightedColimits Type Type :=
  ⟨fun _ _ W F ↦ ⟨⟨coendCocone W F, isColimit_coendCocone W F⟩⟩⟩

/-- The weighted limits that Cor. 7.6.4 builds from the supplied cotensors are not degenerate: the
equalizer of cotensors computing `lim_{BS₃(⋆,-)} Fin 3` has two distinct points. -/
theorem bicomplete_type_sep_endCone :
    (endCone (representable (Deloop.star (Equiv.Perm (Fin 3))))
      (actionFunctor (Equiv.Perm (Fin 3)) (Fin 3))).IsLimit ∧
    ∃ x y : (endCone (representable (Deloop.star (Equiv.Perm (Fin 3))))
      (actionFunctor (Equiv.Perm (Fin 3)) (Fin 3))).pt, x ≠ y :=
  ⟨isLimit_endCone _ _, hasWeightedLimit_representable_sep _ (isLimit_endCone _ _)⟩

/-- The weighted colimits that Cor. 7.6.4 builds from the supplied tensors are not degenerate:
the coequalizer of tensors computing `colim_{BS₃(-,⋆)} Fin 3` has two distinct points. -/
theorem bicomplete_type_sep_coendCocone :
    ∃ x y : (coendCocone (coRepresentable (Deloop.star (Equiv.Perm (Fin 3))))
      (actionFunctor (Equiv.Perm (Fin 3)) (Fin 3))).pt, x ≠ y :=
  hasWeightedColimit_coRepresentable_sep_all _ (isColimit_coendCocone _ _)

/-- The tensor of `Fin 3` with `Fin 3` in `Type` is the nine-point product, not a point. -/
theorem bicomplete_type_sep_tensor :
    IsTensor (Fin 3) (Fin 3) (Fin 3 ⊗ Fin 3) (MonoidalClosed.curry (𝟙 _)) ∧
      ∃ x y : Fin 3 ⊗ Fin 3, x ≠ y :=
  ⟨isTensor_tensorObj Type _ _, ((0 : Fin 3), (0 : Fin 3)), ((0 : Fin 3), (1 : Fin 3)),
    (by decide : ((0 : Fin 3), (0 : Fin 3)) ≠ ((0 : Fin 3), (1 : Fin 3)))⟩

/-- Every tensor `Fin 3 ⊙ Fin 3` in `Type` has two distinct points: the unit separates the
points of `Fin 3`. -/
theorem isTensor_fin3_nontrivial :
    ∀ (t : Type) (e : Fin 3 ⟶ EnrichedCategory.Hom (V := Type) (Fin 3) t),
      IsTensor (Fin 3) (Fin 3) t e → ∃ x y : t, x ≠ y := by
  intro t e he
  obtain ⟨g, hg, -⟩ := he PUnit (Fin 3) (↾fun p ↦ lam fun _ ↦ p.1)
  have key : ∀ v : Fin 3, ev (g PUnit.unit) (ev (e v) 0) = v := fun v ↦
    congrArg (fun φ ↦ ev (φ ((v, PUnit.unit) : Fin 3 × PUnit)) (0 : Fin 3)) hg
  refine ⟨ev (e 0) 0, ev (e 1) 0, fun h ↦ ?_⟩
  have h01 : (0 : Fin 3) = 1 := (key 0).symm.trans ((congrArg _ h).trans (key 1))
  exact absurd h01 (by decide)

/-- The tensor `Fin 3 ⊙ Fin 3` that the bicompleteness of `Type` provides is not a point. -/
theorem bicomplete_type_sep_tensored :
    ∃ x y : (bicomplete_type.tensored (Fin 3) (Fin 3)).choose, x ≠ y :=
  isTensor_fin3_nontrivial _ _ (bicomplete_type.tensored (Fin 3) (Fin 3)).choose_spec.choose_spec

/-- The cotensor `{Fin 3, Fin 3}` that the bicompleteness of `Type` provides is not a point: it
is in bijection with the maps `Fin 3 → Fin 3`, among them the identity and a constant map. -/
theorem bicomplete_type_sep_cotensored :
    ∃ x y : (bicomplete_type.cotensored (Fin 3) (Fin 3)).choose, x ≠ y := by
  obtain ⟨eqv⟩ := (bicomplete_type_first (Fin 3) (Fin 3)).2
  refine ⟨eqv.symm (lam id), eqv.symm (lam fun _ ↦ 0), fun h ↦ ?_⟩
  have h1 := congrArg (fun f ↦ ev f (1 : Fin 3)) (eqv.symm.injective h)
  exact absurd h1 (by decide)

/-- The stabiliser `H ≅ S₂` of `2 : Fin 3` in `S₃`. -/
abbrev stab2 : Subgroup (Equiv.Perm (Fin 3)) :=
  MulAction.stabilizer (Equiv.Perm (Fin 3)) (2 : Fin 3)

/-- The inclusion `BH → BS₃` of the stabiliser of `2`. -/
abbrev inclStab : EnrichedFunctor Type (Deloop stab2) (Deloop (Equiv.Perm (Fin 3))) :=
  deloopMap stab2.subtype

/-- The trivial `H`-set (the point), as `BH ⇒ Type`. -/
abbrev pointStab : EnrichedFunctor Type (Deloop stab2) Type := pointWeight _

/-- An arrow of `BS₃` read as a permutation. -/
abbrev asPerm {x y : Deloop (Equiv.Perm (Fin 3))} (φ : x ⟶[Type] y) : Equiv.Perm (Fin 3) := φ

/-- The enriched left Kan extension of the trivial `H`-set along `BH → BS₃` at `⋆` (induction
`S₃ ×_H ⋆`, Riehl eq. (7.6.7)): the cocone with vertex `BS₃(K-, ⋆) ⊗_{BH} ⋆`, legs the quotient
maps. Witness: uncited. -/
def lanCoconeInduced : LanCocone inclStab pointStab (Deloop.star _) :=
  lanCoconeType _ _ _

/-- Riehl eq. (7.6.7) at the witness: the cocone is the weighted colimit `BS₃(K-, ⋆) ⊗_{BH} ⋆`,
and this coend is the coset set `S₃/H ≅ Fin 3` (through `σ ↦ σ 2`). -/
theorem lanCoconeInduced_first : lanCoconeInduced.IsColimit ∧
    Nonempty (lanCoconeInduced.pt ≃ Fin 3) := by
  refine ⟨isColimit_lanCoconeType _ _ _, ⟨?_⟩⟩
  refine
    { toFun := Quot.lift (fun p ↦ asPerm p.2.1 2) ?_
      invFun := fun i ↦ Quot.mk _ ⟨Deloop.star _, (Equiv.swap 2 i : Equiv.Perm (Fin 3)),
        PUnit.unit⟩
      left_inv := ?_
      right_inv := fun i ↦ Equiv.swap_apply_left 2 i }
  · rintro _ _ ⟨c, c', f, φ, x⟩
    show (asPerm φ * ((show stab2 from f) : Equiv.Perm (Fin 3))) 2 = asPerm φ 2
    exact congrArg (asPerm φ) (show stab2 from f).2
  · refine Quot.ind ?_
    rintro ⟨c, φ, x⟩
    have hh : ((Equiv.swap 2 (asPerm φ 2))⁻¹ * asPerm φ : Equiv.Perm (Fin 3)) ∈ stab2 := by
      show ((Equiv.swap 2 (asPerm φ 2))⁻¹ * asPerm φ) 2 = 2
      simp [Equiv.swap_apply_right]
    have h := Quot.sound (LanRel.mk (K := inclStab) (F := pointStab) (e := Deloop.star _)
      c (Deloop.star _) ⟨_, hh⟩ (Equiv.swap 2 (asPerm φ 2)) x)
    refine h.symm.trans ?_
    congr 2
    exact Prod.ext (mul_inv_cancel_left (Equiv.swap 2 (asPerm φ 2)) (asPerm φ)) rfl

/-- Every left Kan extension cocone of the witness at `⋆` receives an injection of `Fin 3`: the
legs at the transpositions `(2 i)` give three points, separated by `σ ↦ σ 2`; so the value is
neither a point nor the value `F ⋆ = ⋆` of the diagram. -/
theorem lanCoconeInduced_sep_all :
    ∀ s : LanCocone inclStab pointStab (Deloop.star _), s.IsColimit →
      ∃ f : Fin 3 → s.pt, Function.Injective f := by
  intro s hs
  let ν : ∀ c : Deloop stab2, EnrichedCategory.Hom (V := Type) (inclStab.obj c)
      (Deloop.star (Equiv.Perm (Fin 3))) ⊗ PUnit ⟶
      EnrichedCategory.Hom (V := Type) (pointStab.obj c) (Fin 3) :=
    fun c ↦ ↾fun p ↦ lam fun _ ↦ asPerm p.1 2
  obtain ⟨g, hg, -⟩ := hs PUnit (Fin 3) ν (fun c c' ↦ by
    ext ⟨f, ⟨φ, u⟩⟩
    exact ihom_ext fun _ ↦ congrArg (asPerm φ) (show stab2 from f).2)
  have key : ∀ σ : Equiv.Perm (Fin 3),
      ev (g PUnit.unit) (ev (s.ι (Deloop.star _) σ) PUnit.unit) = σ 2 := fun σ ↦
    congrArg (fun φ ↦ ev (φ ((σ, PUnit.unit) : Equiv.Perm (Fin 3) × PUnit)) PUnit.unit)
      (hg (Deloop.star _))
  refine ⟨fun i ↦ ev (s.ι (Deloop.star _) (Equiv.swap 2 i : Equiv.Perm (Fin 3))) PUnit.unit,
    fun i j h ↦ ?_⟩
  have h' := (key (Equiv.swap 2 i)).symm.trans ((congrArg _ h).trans (key (Equiv.swap 2 j)))
  simpa [Equiv.swap_apply_left] using h'

/-- The enriched left Kan extension of the trivial `H`-set along `BH → BS₃` (induction from the
stabiliser `H` of `2`) exists, with value `BS₃(K-, d) ⊗_{BH} ⋆` (`lanCoconeType`).
Witness: uncited. -/
theorem hasEnrichedLeftKanExtension_induced :
    HasEnrichedLeftKanExtension inclStab pointStab :=
  ⟨fun e ↦ ⟨lanCoconeType _ _ e, isColimit_lanCoconeType _ _ e⟩⟩

/-- Riehl eq. (7.6.7) at the witness: `Lan_K ⋆ (⋆)` is a weighted colimit in bijection with the
coset set `S₃/H ≅ Fin 3`. -/
theorem hasEnrichedLeftKanExtension_induced_first :
    ∃ s : LanCocone inclStab pointStab (Deloop.star _), s.IsColimit ∧ Nonempty (s.pt ≃ Fin 3) :=
  ⟨lanCoconeInduced, lanCoconeInduced_first⟩

/-- The chosen value `Lan_K ⋆ (⋆)` receives an injection of `Fin 3`. -/
theorem hasEnrichedLeftKanExtension_induced_sep_chosen :
    ∃ f : Fin 3 → enrichedLeftKanExtensionObj (h := hasEnrichedLeftKanExtension_induced)
      inclStab pointStab (Deloop.star _), Function.Injective f :=
  lanCoconeInduced_sep_all _ (hasEnrichedLeftKanExtension_induced.exists_isColimit _).choose_spec

end Model

/-- The chosen weighted limit `{BS₃(⋆, -), Fin 3}ᵥ` has two distinct points. -/
theorem hasWeightedLimit_representable_sep_chosen :
    ∃ x y : @weightedLimit _ _ _ _ _ _ _ _ _ _ hasWeightedLimit_representable, x ≠ y :=
  hasWeightedLimit_representable_sep _ hasWeightedLimit_representable.exists_isLimit.choose_spec

/-- The chosen weighted colimit `BS₃(-, ⋆) ⋆ᵥ Fin 3` has two distinct points. -/
theorem hasWeightedColimit_coRepresentable_sep_chosen :
    ∃ x y : @weightedColimit _ _ _ _ _ _ _ _ _ _ _ hasWeightedColimit_coRepresentable, x ≠ y :=
  hasWeightedColimit_coRepresentable_sep_all _
    hasWeightedColimit_coRepresentable.exists_isColimit.choose_spec

end LimitsWeightedModels

