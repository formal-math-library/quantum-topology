import Canon.Lemmas.CategoryTheory.Monoidal.BaseChange
import Canon.Lemmas.CategoryTheory.UniversalArrowSquare

/-!
# Couniversal arrows out of tensor products with pullbacks

Let `F` be a monoidal functor and `c` an object of its target.  An arrow `v : F h ⊗ c ⟶ M` is
couniversal if maps `Z ⟶ h` are the same as maps `F Z ⊗ c ⟶ M`.  Then `X ⊗ h` with the action of
`F X` on `v` is couniversal for `F X ⊗ M`, if `X` is dualisable or a colimit of dualisable objects.
So for a square of monoidal functors, whose rows are pullbacks along affine maps with such a sheaf
`X` of functions, the image of a couniversal arrow in the square is couniversal.

## Main definitions and results

* `CategoryTheory.tensorArrow`: the action of `F X` on `v`.
* `CategoryTheory.bijective_tensorArrow_of_exactPairing`,
  `CategoryTheory.bijective_tensorArrow_of_isColimit`: dualisable objects and their colimits.
* `CategoryTheory.baseChangeArrow`: the image of `v` in a square.
* `CategoryTheory.bijective_baseChangeArrow`: it is couniversal on images.
* `CategoryTheory.bijective_baseChangeArrow_comp`: composition of squares.
* `CategoryTheory.bijective_counit_tensor`: tensor products with the functions on an affine map.
-/

open CategoryTheory Limits MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal
  Functor.Monoidal

noncomputable section

namespace CategoryTheory

section Acted

variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
  (F : C ⥤ D) [F.Monoidal] {h : C} {c M : D}

/-- An arrow out of a tensor product with `c`, tensored with the image of an object. -/
def tensorArrow (X : C) (v : F.obj h ⊗ c ⟶ M) : F.obj (X ⊗ h) ⊗ c ⟶ F.obj X ⊗ M :=
  δ F X h ▷ c ≫ (α_ _ _ _).hom ≫ F.obj X ◁ v

/-- Tensoring an arrow with the image of an object is natural in the object. -/
theorem map_comp_tensorArrow {X X' : C} (f : X ⟶ X') (v : F.obj h ⊗ c ⟶ M) :
    F.map (f ▷ h) ▷ c ≫ tensorArrow F X' v = tensorArrow F X v ≫ F.map f ▷ M := by
  rw [tensorArrow, tensorArrow, Category.assoc, Category.assoc, whisker_exchange,
    ← associator_naturality_left_assoc, ← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc,
    δ_natural_left]

variable {F} {v : F.obj h ⊗ c ⟶ M}

/-- **Tensoring with an object that has a dual keeps couniversal arrows.** -/
theorem bijective_tensorArrow_of_exactPairing (hv : ∀ Z, Function.Bijective fun f : Z ⟶ h =>
    F.map f ▷ c ≫ v) (X X' : C) [ExactPairing X X'] (Z : C) :
    Function.Bijective fun f : Z ⟶ X ⊗ h => F.map f ▷ c ≫ tensorArrow F X v := by
  let _ := Functor.Monoidal.mapExactPairing F X X'
  let i : F.obj (X' ⊗ Z) ⊗ c ≅ F.obj X' ⊗ F.obj Z ⊗ c :=
    whiskerRightIso (μIso F X' Z).symm c ≪≫ α_ _ _ _
  refine (Function.Bijective.of_comp_iff _ (tensorLeftHomEquiv Z X X' h).bijective).1 ?_
  refine Eq.mp (congrArg Function.Bijective (funext fun g => ?_))
    ((tensorLeftHomEquiv (F.obj Z ⊗ c) (F.obj X) (F.obj X') M).bijective.comp
      (i.homFromEquiv.bijective.comp (hv (X' ⊗ Z))))
  change (λ_ _).inv ≫ (ε F ≫ F.map (η_ X X') ≫ δ F X X') ▷ (F.obj Z ⊗ c) ≫ (α_ _ _ _).hom ≫
    F.obj X ◁ (i.inv ≫ F.map g ▷ c ≫ v) = F.map ((λ_ _).inv ≫ η_ X X' ▷ Z ≫ (α_ _ _ _).hom ≫
      X ◁ g) ▷ c ≫ tensorArrow F X v
  simp only [tensorArrow, i, Functor.map_comp, map_leftUnitor_inv, map_whiskerRight, map_associator,
    map_whiskerLeft, Category.assoc, μ_δ_assoc, comp_whiskerRight]
  rw [← comp_whiskerRight_assoc (μ F X h), μ_δ, id_whiskerRight, Category.id_comp]
  simp only [Iso.trans_inv, whiskerRightIso_inv, Iso.symm_inv, μIso_hom]
  monoidal

variable (F v) {R : D ⥤ C} (adj : F ⋙ tensorRight c ⊣ R)

/-- The adjuncts of the actions on an arrow. -/
def tensorNatTrans : tensorRight h ⟶ F ⋙ tensorRight M ⋙ R where
  app X := adj.homEquiv _ _ (tensorArrow F X v)
  naturality X X' f := by
    refine (adj.homEquiv_naturality_left _ _).symm.trans (Eq.trans ?_
      (adj.homEquiv_naturality_right _ _))
    exact congrArg _ (map_comp_tensorArrow F f v)

theorem isIso_tensorNatTrans_iff (X : C) : IsIso ((tensorNatTrans F v adj).app X) ↔
    ∀ Z, Function.Bijective fun f : Z ⟶ X ⊗ h => F.map f ▷ c ≫ tensorArrow F X v := by
  have e (Z) : (fun f : Z ⟶ X ⊗ h => F.map f ▷ c ≫ tensorArrow F X v) =
      (adj.homEquiv _ _).symm ∘ fun f : Z ⟶ X ⊗ h => f ≫ (tensorNatTrans F v adj).app X :=
    funext fun f => ((adj.homEquiv_naturality_left_symm _ _).trans
      (congrArg (_ ≫ ·) (Equiv.symm_apply_apply _ _))).symm
  refine ⟨fun h Z => ?_, fun h => isIso_of_yoneda_map_bijective _ fun Z => ?_⟩
  · rw [e]
    exact (adj.homEquiv _ _).symm.bijective.comp
      (asIso ((tensorNatTrans F v adj).app X)).homToEquiv.bijective
  · have := h Z
    rw [e] at this
    exact (Function.Bijective.of_comp_iff' (adj.homEquiv _ _).symm.bijective _).1 this

include adj in
/-- **The action of a colimit of dualisable objects** on a couniversal arrow is couniversal. -/
theorem bijective_tensorArrow_of_isColimit (hv : ∀ Z, Function.Bijective fun f : Z ⟶ h =>
    F.map f ▷ c ≫ v) {J : Type*} [Category* J] {K : J ⥤ C} {a : Cocone K} (ha : IsColimit a)
    [PreservesColimit K (tensorRight h)] [PreservesColimit K (F ⋙ tensorRight M ⋙ R)]
    (hK : ∀ j, ∃ X', Nonempty (ExactPairing (K.obj j) X')) (Z : C) :
    Function.Bijective fun f : Z ⟶ a.pt ⊗ h => F.map f ▷ c ≫ tensorArrow F a.pt v := by
  have _ j : IsIso ((Functor.whiskerLeft K (tensorNatTrans F v adj)).app j) := by
    obtain ⟨X', ⟨_⟩⟩ := hK j
    exact (isIso_tensorNatTrans_iff F v adj _).2 (bijective_tensorArrow_of_exactPairing hv _ X')
  have := NatIso.isIso_of_isIso_app (Functor.whiskerLeft K (tensorNatTrans F v adj))
  exact (isIso_tensorNatTrans_iff F v adj _).1
    (isIso_app_coconePt_of_preservesColimit K (tensorNatTrans F v adj) a ha) Z

end Acted

section Square

variable {C D C' D' : Type*} [Category* C] [Category* D] [Category* C'] [Category* D']
  [MonoidalCategory C] [MonoidalCategory D] [MonoidalCategory C'] [MonoidalCategory D']
  {F : C ⥤ D} {F' : C' ⥤ D'} {s : C ⥤ C'} {t : D ⥤ D'} [F.Monoidal] [F'.Monoidal] [s.Monoidal]
  [t.Monoidal] (e : F ⋙ t ≅ s ⋙ F') [NatTrans.IsMonoidal e.hom] {h : C} {c M : D}
  (v : F.obj h ⊗ c ⟶ M)

/-- The image in a square of an arrow out of a tensor product with a pullback. -/
def baseChangeArrow : F'.obj (s.obj h) ⊗ t.obj c ⟶ t.obj M :=
  e.inv.app h ▷ t.obj c ≫ μ t (F.obj h) c ≫ t.map v

omit [MonoidalCategory C] [MonoidalCategory C'] [F.Monoidal] [F'.Monoidal] [s.Monoidal]
  [NatTrans.IsMonoidal e.hom] in
/-- **The image of a couniversal arrow in a square** is couniversal on an object with a universal
arrow that the square keeps. -/
theorem bijective_baseChangeArrow_of_isUniversalArrowTo {N : C'} {N' : C} {u : N ⟶ s.obj N'}
    (hu : s.IsUniversalArrowTo u) (ht : t.IsUniversalArrowTo
      ((F'.map u ≫ e.inv.app N') ▷ t.obj c ≫ μ t (F.obj N') c))
    (hv : Function.Bijective fun f : N' ⟶ h => F.map f ▷ c ≫ v) :
    Function.Bijective fun g : N ⟶ s.obj h => F'.map g ▷ t.obj c ≫ baseChangeArrow e v := by
  refine (Function.Bijective.of_comp_iff _ (hu h)).1 (Eq.mp (congrArg Function.Bijective
    (funext fun f => ?_)) ((ht M).comp hv))
  have he := e.inv.naturality f
  dsimp only [Functor.comp_map, Functor.comp_obj] at he
  simp only [Function.comp_apply, baseChangeArrow, Functor.map_comp, comp_whiskerRight,
    Category.assoc]
  rw [← comp_whiskerRight_assoc (F'.map (s.map f)), he, comp_whiskerRight_assoc,
    μ_natural_left_assoc]

variable {A : C} (ω : s.obj A ⟶ 𝟙_ C')

theorem hom_app_map_counit : e.hom.app (A ⊗ h) ≫ F'.map (δ s A h ≫ ω ▷ s.obj h ≫ (λ_ _).hom) =
    t.map (δ F A h) ≫ δ t (F.obj A) (F.obj h) ≫ (e.hom.app A ≫ F'.map ω ≫ η F') ▷ _ ≫
      (λ_ _).hom ≫ e.hom.app h := by
  have he := NatTrans.IsMonoidal.tensor (τ := e.hom) A h
  rw [comp_μ, comp_μ] at he
  have h₁ : e.hom.app (A ⊗ h) = t.map (δ F A h) ≫ δ t (F.obj A) (F.obj h) ≫
      (e.hom.app A ⊗ₘ e.hom.app h) ≫ μ F' (s.obj A) (s.obj h) ≫ F'.map (μ s A h) := by
    rw [← he]
    simp
  rw [h₁, tensorHom_def]
  simp only [Functor.map_comp, map_whiskerRight, map_leftUnitor, Category.assoc, μ_δ_assoc,
    comp_whiskerRight]
  rw [← F'.map_comp_assoc, μ_δ, F'.map_id, Category.id_comp, μ_δ_assoc]
  dsimp only [Functor.comp_obj]
  rw [whisker_exchange_assoc, whisker_exchange_assoc, leftUnitor_naturality]

theorem map_comp_baseChangeArrow {Z : C} (f : Z ⟶ A ⊗ h) :
    (δ t (F.obj Z) c ≫ e.hom.app Z ▷ t.obj c) ≫ F'.map (s.map f ≫ δ s A h ≫ ω ▷ s.obj h ≫
      (λ_ _).hom) ▷ t.obj c ≫ baseChangeArrow e v =
      t.map (F.map f ▷ c ≫ tensorArrow F A v) ≫ δ t (F.obj A) M ≫
        (e.hom.app A ≫ F'.map ω ≫ η F') ▷ t.obj M ≫ (λ_ _).hom := by
  have hf := e.hom.naturality f
  have hω := hom_app_map_counit (F := F) (h := h) e ω
  have he := e.hom_inv_id_app h
  dsimp only [Functor.comp_map, Functor.comp_obj] at hf hω he ⊢
  obtain ⟨κ, hκ⟩ : ∃ κ : t.obj (F.obj A) ⟶ 𝟙_ D', e.hom.app A ≫ F'.map ω ≫ η F' = κ := ⟨_, rfl⟩
  rw [hκ] at hω ⊢
  rw [baseChangeArrow, Category.assoc, ← comp_whiskerRight_assoc, Functor.map_comp,
    ← reassoc_of% hf, hω, tensorArrow]
  simp only [Functor.map_comp, map_whiskerRight, map_whiskerLeft, map_associator, Category.assoc,
    μ_δ_assoc, comp_whiskerRight]
  rw [← comp_whiskerRight_assoc (e.hom.app h), he, whisker_exchange_assoc, whisker_exchange_assoc,
    leftUnitor_naturality, leftUnitor_naturality_assoc]
  monoidal

/-- **The image of a couniversal arrow in a square** is couniversal on images, if so are its
products with an object `A` of functions. -/
theorem bijective_baseChangeArrow (h₁ : ∀ Z, Function.Bijective fun f : Z ⟶ A ⊗ h =>
      s.map f ≫ δ s A h ≫ ω ▷ s.obj h ≫ (λ_ _).hom)
    (h₂ : ∀ Z, Function.Bijective fun f : Z ⟶ F.obj A ⊗ M =>
      t.map f ≫ δ t (F.obj A) M ≫ (e.hom.app A ≫ F'.map ω ≫ η F') ▷ t.obj M ≫ (λ_ _).hom)
    (h₃ : ∀ Z, Function.Bijective fun f : Z ⟶ A ⊗ h => F.map f ▷ c ≫ tensorArrow F A v) (Z : C) :
    Function.Bijective fun g : s.obj Z ⟶ s.obj h => F'.map g ▷ t.obj c ≫ baseChangeArrow e v := by
  let i : t.obj (F.obj Z ⊗ c) ≅ F'.obj (s.obj Z) ⊗ t.obj c :=
    (μIso t (F.obj Z) c).symm ≪≫ whiskerRightIso (e.app Z) (t.obj c)
  refine (Function.Bijective.of_comp_iff _ (h₁ Z)).1 (Eq.mp (congrArg Function.Bijective
    (funext fun f => ?_)) (i.homFromEquiv.bijective.comp ((h₂ (F.obj Z ⊗ c)).comp (h₃ Z))))
  exact (Iso.inv_comp_eq i).2 (map_comp_baseChangeArrow e v ω f).symm

omit [MonoidalCategory C] [MonoidalCategory D] [F.Monoidal] [s.Monoidal] [t.Monoidal]
  [NatTrans.IsMonoidal e.hom] in
/-- Functions on the base change of an affine map are the pullback of functions. -/
theorem isIso_homEquiv_baseChange {G : C' ⥤ C} {G' : D' ⥤ D} (adj : s ⊣ G) (adj' : t ⊣ G')
    (hω : IsIso (adj.homEquiv _ _ ω)) (hE : IsIso (adj.exchangeMap adj' e.hom (𝟙_ C'))) :
    IsIso (adj'.homEquiv _ _ (e.hom.app A ≫ F'.map ω ≫ η F')) := by
  have h : e.hom.app A ≫ F'.map ω ≫ η F' = t.map (F.map (adj.homEquiv _ _ ω)) ≫
      (e.hom.app _ ≫ F'.map (adj.counit.app _)) ≫ η F' := by
    have hn := e.hom.naturality (adj.homEquiv _ _ ω)
    dsimp only [Functor.comp_map] at hn
    conv_lhs => rw [← (adj.homEquiv _ _).symm_apply_apply ω, adj.homEquiv_counit, F'.map_comp]
    simp only [Category.assoc]
    rw [reassoc_of% hn]
  rw [h, adj'.homEquiv_naturality_left, adj'.homEquiv_naturality_right]
  change IsIso (_ ≫ adj.exchangeMap adj' e.hom _ ≫ _)
  infer_instance

end Square

section Paste

variable {C D C₁ D₁ C₂ D₂ : Type*} [Category* C] [Category* D] [Category* C₁] [Category* D₁]
  [Category* C₂] [Category* D₂] [MonoidalCategory D] [MonoidalCategory D₁] [MonoidalCategory D₂]
  {F : C ⥤ D} {F₁ : C₁ ⥤ D₁} {F₂ : C₂ ⥤ D₂} {s₁ : C ⥤ C₁} {t₁ : D ⥤ D₁} {s₂ : C₁ ⥤ C₂}
  {t₂ : D₁ ⥤ D₂} {s : C ⥤ C₂} {t : D ⥤ D₂} [t₁.Monoidal] [t₂.Monoidal] [t.Monoidal]
  (e₁ : F ⋙ t₁ ≅ s₁ ⋙ F₁) (e₂ : F₁ ⋙ t₂ ≅ s₂ ⋙ F₂) (e : F ⋙ t ≅ s ⋙ F₂) (σ : s₁ ⋙ s₂ ≅ s)
  (τ : t₁ ⋙ t₂ ≅ t) [NatTrans.IsMonoidal τ.hom] {h : C} {c M : D} (v : F.obj h ⊗ c ⟶ M)

/-- **The image in a composite square** is couniversal if the image of the image is. -/
theorem bijective_baseChangeArrow_comp
    (w : ∀ A, τ.hom.app (F.obj A) ≫ e.hom.app A =
      t₂.map (e₁.hom.app A) ≫ e₂.hom.app (s₁.obj A) ≫ F₂.map (σ.hom.app A)) {N : C₂}
    (H : Function.Bijective fun g : N ⟶ s₂.obj (s₁.obj h) =>
      F₂.map g ▷ t₂.obj (t₁.obj c) ≫ baseChangeArrow e₂ (baseChangeArrow e₁ v)) :
    Function.Bijective fun g : N ⟶ s.obj h => F₂.map g ▷ t.obj c ≫ baseChangeArrow e v := by
  have h₁ := e₁.inv_hom_id_app h
  have h₂ := e₂.inv_hom_id_app (s₁.obj h)
  have h₃ := e.inv_hom_id_app h
  have hw : F₂.map (σ.hom.app h) ≫ e.inv.app h =
      e₂.inv.app (s₁.obj h) ≫ t₂.map (e₁.inv.app h) ≫ τ.hom.app (F.obj h) := by
    dsimp only [Functor.comp_obj] at h₁ h₂ h₃ w ⊢
    rw [← cancel_mono (e.hom.app h), Category.assoc, h₃, Category.assoc, Category.assoc, w,
      ← t₂.map_comp_assoc, h₁, t₂.map_id, Category.id_comp, reassoc_of% h₂, Category.comp_id]
  have hτ := NatTrans.IsMonoidal.tensor (τ := τ.hom) (F.obj h) c
  have hv := τ.hom.naturality v
  rw [comp_μ, Category.assoc] at hτ
  dsimp only [Functor.comp_map, Functor.comp_obj] at hτ hv hw
  let α := whiskerLeftIso (F₂.obj N) (τ.app c)
  refine (Function.Bijective.of_comp_iff' (α.homFromEquiv (Z := t.obj M)).symm.bijective _).1
    ((Function.Bijective.of_comp_iff _ (σ.app h).homToEquiv.bijective).1 (Eq.mp
      (congrArg Function.Bijective (funext fun g => ?_)) ((τ.app M).homToEquiv.bijective.comp H)))
  simp only [Function.comp_apply, Iso.homToEquiv_apply, Iso.homFromEquiv_symm_apply, Iso.app_hom,
    Category.assoc, α, whiskerLeftIso_hom, baseChangeArrow, Functor.map_comp, map_whiskerRight]
  dsimp only [Functor.comp_obj]
  rw [μ_δ_assoc, hv, reassoc_of% hτ, tensorHom_def, whisker_exchange_assoc,
    whisker_exchange_assoc, Category.assoc]
  simp only [← comp_whiskerRight_assoc, Category.assoc, hw]

/-- The same for squares that identify objects. -/
theorem bijective_baseChangeArrow_comp_of_eqToHom (he₁ : ∀ A, ∃ h, e₁.hom.app A = eqToHom h)
    (he₂ : ∀ A, ∃ h, e₂.hom.app A = eqToHom h) (he : ∀ A, ∃ h, e.hom.app A = eqToHom h)
    (hσ : ∀ A, ∃ h, σ.hom.app A = eqToHom h) (hτ : ∀ A, ∃ h, τ.hom.app A = eqToHom h) {N : C₂}
    (H : Function.Bijective fun g : N ⟶ s₂.obj (s₁.obj h) =>
      F₂.map g ▷ t₂.obj (t₁.obj c) ≫ baseChangeArrow e₂ (baseChangeArrow e₁ v)) :
    Function.Bijective fun g : N ⟶ s.obj h => F₂.map g ▷ t.obj c ≫ baseChangeArrow e v := by
  refine bijective_baseChangeArrow_comp e₁ e₂ e σ τ v (fun A => ?_) H
  obtain ⟨_, h₁⟩ := he₁ A
  obtain ⟨_, h₂⟩ := he₂ (s₁.obj A)
  obtain ⟨_, h₃⟩ := he A
  obtain ⟨_, h₄⟩ := hσ A
  obtain ⟨_, h₅⟩ := hτ (F.obj A)
  rw [h₁, h₂, h₃, h₄, h₅, eqToHom_map, eqToHom_map]
  simp only [eqToHom_trans]

end Paste

section Projection

variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
  {F : C ⥤ D} [F.Monoidal] {G : D ⥤ C} (adj : F ⊣ G)

/-- By the projection formula maps to the tensor product with the functions are maps of images. -/
theorem bijective_counit_tensor {A : C} {ω : F.obj A ⟶ 𝟙_ D} (hω : IsIso (adj.homEquiv _ _ ω))
    (h : C) (hp : IsIso (adj.projectionMapRight (𝟙_ D) h)) (Z : C) :
    Function.Bijective fun f : Z ⟶ A ⊗ h => F.map f ≫ δ F A h ≫ ω ▷ F.obj h ≫ (λ_ _).hom := by
  let i : A ⊗ h ≅ G.obj (𝟙_ D ⊗ F.obj h) :=
    whiskerRightIso (@asIso _ _ _ _ _ hω) h ≪≫ @asIso _ _ _ _ _ hp
  refine Eq.mp (congrArg Function.Bijective (funext fun f => ?_))
    ((λ_ (F.obj h)).homToEquiv.bijective.comp
      ((adj.homEquiv _ _).symm.bijective.comp i.homToEquiv.bijective))
  have hω' : F.map (adj.homEquiv _ _ ω) ≫ adj.counit.app _ = ω := by
    simpa [adj.homEquiv_counit] using (adj.homEquiv _ _).symm_apply_apply ω
  have hp' : F.map (adj.projectionMapRight (𝟙_ D) h) ≫ adj.counit.app _ =
      δ F (G.obj (𝟙_ D)) h ≫ adj.counit.app (𝟙_ D) ▷ F.obj h :=
    (adj.homEquiv_counit _ _ _).symm.trans ((adj.homEquiv _ _).symm_apply_apply _)
  simp only [i, Function.comp_apply, Iso.homToEquiv_apply, Iso.trans_hom, asIso_hom,
    whiskerRightIso_hom, adj.homEquiv_counit, Functor.map_comp, Category.assoc]
  rw [reassoc_of% hp', ← δ_natural_left_assoc, ← comp_whiskerRight_assoc, hω']

end Projection

end CategoryTheory

end
