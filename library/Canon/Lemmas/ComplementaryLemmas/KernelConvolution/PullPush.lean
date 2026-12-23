import Canon.Lemmas.ComplementaryLemmas.KernelConvolution.BaseChange
import Canon.Lemmas.ComplementaryLemmas.KernelConvolution.Units

/-!
# The action of kernels by inverse and direct images

Under base change and the projection formula, inverse image, tensor product and direct image give an
action of kernels, and the direct image of the structure sheaf along the diagonal is its unit.
-/

universe v u v₁ u₁

open CategoryTheory MonoidalCategory Functor.OplaxMonoidal AlgebraicGeometry Limits

noncomputable section

namespace ComplementaryLemmas.KernelConvolution

variable {C : Type u} [Category.{v} C] [HasPullbacks C] {X S : C} {f : X ⟶ S}
  {F : SheafFormalism.{v, u, v₁, u₁} C} {W Q : C} {a : W ⟶ X} {b : W ⟶ Q} {g : Q ⟶ S}

section Evaluation

variable {Y : C} {p : Y ⟶ pullback f f} {q m : Y ⟶ W}
  {k : F.D (pullback f f) ⥤ F.D Y} (i : k ≅ F.pull p) {T : C} {t : T ⟶ Y} {u : T ⟶ pullback f f}
  {w' w : T ⟶ W} (hu : t ≫ p = u) (hw' : t ≫ q = w') (hw : t ≫ m = w)

/-- The restriction of `K` to `T`, in two steps. -/
def restrictIso (K : F.D (pullback f f)) : (F.pull t).obj (k.obj K) ≅ (F.pull u).obj K :=
  (F.pull t).mapIso (i.app K) ≪≫ (pullIso F hu K).symm

/-- The restriction of `K` to `T` is natural. -/
@[reassoc]
lemma restrictIso_naturality {K K' : F.D (pullback f f)} (x : K ⟶ K') :
    (F.pull t).map (k.map x) ≫ (restrictIso i hu K').hom =
      (restrictIso i hu K).hom ≫ (F.pull u).map x := by
  have e := i.hom.naturality x
  rw [← cancel_mono (pullIso F hu K').hom]
  simp [restrictIso, pullIso_naturality, ← Functor.map_comp, e]

/-- The map from the restriction of the direct image `m_* (K ⊗ G)` to the restriction of `K ⊗ G`. -/
def evaluation (K : F.D (pullback f f)) (G : F.D W) :
    (F.pull w).obj ((F.push m).obj (k.obj K ⊗ (F.pull q).obj G)) ⟶
      (F.pull u).obj K ⊗ (F.pull w').obj G :=
  (pullIso F hw _).hom ≫ (F.pull t).map ((F.adj m).counit.app _) ≫ δ (F.pull t) _ _ ≫
    ((restrictIso i hu K).hom ⊗ₘ (pullIso F hw' G).inv)

/-- The map to `K ⊗ G` is natural. -/
lemma evaluation_natural {K K' : F.D (pullback f f)} {G G' : F.D W} (x : K ⟶ K') (y : G ⟶ G') :
    (F.pull w).map ((F.push m).map (k.map x ⊗ₘ (F.pull q).map y)) ≫ evaluation i hu hw' hw K' G' =
      evaluation i hu hw' hw K G ≫ ((F.pull u).map x ⊗ₘ (F.pull w').map y) := by
  have e₁ := δ_natural (F.pull t) (k.map x) ((F.pull q).map y)
  have e₃ : (F.pull t).map ((F.pull q).map y) ≫ (pullIso F hw' G').inv =
      (pullIso F hw' G).inv ≫ (F.pull w').map y := by
    rw [Iso.eq_inv_comp, ← pullIso_naturality_assoc, Iso.hom_inv_id, Category.comp_id]
  have e₄ := (F.adj m).counit.naturality (k.map x ⊗ₘ (F.pull q).map y)
  have e₅ := restrictIso_naturality (t := t) i hu x
  dsimp at e₄
  rw [evaluation, evaluation, pullIso_naturality_assoc, ← Functor.map_comp_assoc, e₄,
    Functor.map_comp_assoc, ← reassoc_of% e₁]
  simp only [Category.assoc, tensorHom_comp_tensorHom, e₃, e₅]

variable {T' : C} {φ : T' ⟶ T} {t' : T' ⟶ Y} {u₁ : T' ⟶ pullback f f} {w₁' w₁ : T' ⟶ W}
  (ht : φ ≫ t = t') (hu₁ : t' ≫ p = u₁) (hw₁' : t' ≫ q = w₁') (hw₁ : t' ≫ m = w₁) (hφu : φ ≫ u = u₁)
  (hφw' : φ ≫ w' = w₁') (hφw : φ ≫ w = w₁)

include ht

/-- The restriction of `K` is compatible with a change of `T`. -/
lemma restrictIso_pull (K : F.D (pullback f f)) :
    (restrictIso i hu₁ K).hom ≫ (pullIso F hφu K).hom =
      (pullIso F ht _).hom ≫ (F.pull φ).map (restrictIso i hu K).hom := by
  have e := pullIso_inv_hom F hu ht hu₁ hφu K
  simp only [restrictIso, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Category.assoc,
    Functor.map_comp, e]
  rw [pullIso_naturality_assoc]

/-- The map to `K ⊗ G` is compatible with a change of `T`. -/
lemma evaluation_pull (K : F.D (pullback f f)) (G : F.D W) :
    evaluation i hu₁ hw₁' hw₁ K G ≫ ((pullIso F hφu K).hom ⊗ₘ (pullIso F hφw' G).hom) =
      (pullIso F hφw _).hom ≫ (F.pull φ).map (evaluation i hu hw' hw K G) ≫ δ (F.pull φ) _ _ := by
  have e₁ := restrictIso_pull i hu ht hu₁ hφu K
  have e₂ := pullIso_inv_hom F hw' ht hw₁' hφw' G
  have e₃ := pullIso_tensor F ht (k.obj K) ((F.pull q).obj G)
  have e₄ := pullIso_assoc F hw ht hw₁ hφw ((F.push m).obj (k.obj K ⊗ (F.pull q).obj G))
  have e₅ := δ_natural (F.pull φ) (restrictIso i hu K).hom (pullIso F hw' G).inv
  simp only [evaluation, Category.assoc, tensorHom_comp_tensorHom, e₁, e₂, Functor.map_comp]
  have e₆ := pullIso_naturality F ht ((F.adj m).counit.app (k.obj K ⊗ (F.pull q).obj G))
  dsimp only [Functor.id_obj, Functor.comp_obj] at e₆
  rw [← tensorHom_comp_tensorHom, ← reassoc_of% e₃, ← reassoc_of% e₄, ← e₅, reassoc_of% e₆]

end Evaluation

section Construction

variable {Y : C} {p : Y ⟶ pullback f f} {q m : Y ⟶ W}
  {k : F.D (pullback f f) ⥤ F.D Y} (i : k ≅ F.pull p)

/-- `Y` is universal. -/
lemma exists_lift_kernel (hW : IsPullback a b f g) (hY : IsComposite f a b p q m)
    (sq : IsPullback m (p ≫ pullback.snd f f) (a ≫ f) f) {T : C} {u : T ⟶ pullback f f}
    {w' w : T ⟶ W} (h : IsComposite f a b u w' w) :
    ∃ t : T ⟶ Y, t ≫ p = u ∧ t ≫ q = w' ∧ t ≫ m = w := by
  obtain ⟨t, h₁, h₂, h₃⟩ := exists_lift (w := 𝟙 W) hW (by simpa using hY) (by simpa using sq) w
    (by simpa using h)
  exact ⟨t, h₂, h₃, h₁⟩

/-- If `T` is the universal triple product, then `m_* (K ⊗ G)` is the direct image. -/
lemma isUniversal_evaluation {T : C} {t : T ⟶ Y} [IsIso t] {u : T ⟶ pullback f f} {w' w : T ⟶ W}
    (hu : t ≫ p = u) (hw' : t ≫ q = w') (hw : t ≫ m = w) (K : F.D (pullback f f)) (G : F.D W) :
    IsUniversal F w (evaluation i hu hw' hw K G) := by
  have e := ((isUniversal_counit F m (k.obj K ⊗ (F.pull q).obj G)).comp
    (isUniversal_id t _) hw).comp_iso
      (δ (F.pull t) _ _ ≫ ((restrictIso i hu K).hom ⊗ₘ (pullIso F hw' G).inv))
  rwa [Category.comp_id, Category.assoc] at e

/-- The direct image `m_* (K ⊗ G)` commutes with base change and tensor products. -/
lemma isStable_evaluation {P : MorphismProperty C} (hF : HasBaseChange F P) (hm : P m) {T' T : C}
    {φ : T' ⟶ T} {t : T' ⟶ Y} {w : T ⟶ W} (sq : IsPullback t φ m w) {u : T' ⟶ pullback f f}
    {w' : T' ⟶ W} (hu : t ≫ p = u) (hw' : t ≫ q = w') (M : F.D T) (K : F.D (pullback f f))
    (G : F.D W) :
    IsUniversal F φ (δ (F.pull φ) M ((F.pull w).obj ((F.push m).obj
      (k.obj K ⊗ (F.pull q).obj G))) ≫
        (𝟙 ((F.pull φ).obj M) ⊗ₘ ((pullIso F rfl _).inv ≫ evaluation i hu hw' sq.w K G))) := by
  refine hF.isUniversal_tensor ?_ M
  have e := (hF.isUniversal_pull sq (Or.inl hm) rfl sq.w (k.obj K ⊗ (F.pull q).obj G)).comp_iso
    (δ (F.pull t) _ _ ≫ ((restrictIso i hu K).hom ⊗ₘ (pullIso F hw' G).inv))
  rwa [Category.assoc, Category.assoc] at e

/-- The action that is given by inverse image, tensor product and direct image. -/
def Action.ofKernel (hW : IsPullback a b f g) (hY : IsComposite f a b p q m)
    (sq : IsPullback m (p ≫ pullback.snd f f) (a ≫ f) f) {P : MorphismProperty C}
    (hF : HasBaseChange F P) (hm : P m) : Action f a b F where
  act := k ⋙ F.tensor Y ⋙ (Functor.whiskeringLeft _ _ _).obj (F.pull q) ⋙
    (Functor.whiskeringRight _ _ _).obj (F.push m)
  ev h K G := evaluation i (exists_lift_kernel hW hY sq h).choose_spec.1
    (exists_lift_kernel hW hY sq h).choose_spec.2.1
    (exists_lift_kernel hW hY sq h).choose_spec.2.2 K G
  ev_natural h K K' G G' x y := by
    have e := evaluation_natural i (exists_lift_kernel hW hY sq h).choose_spec.1
      (exists_lift_kernel hW hY sq h).choose_spec.2.1
      (exists_lift_kernel hW hY sq h).choose_spec.2.2 x y
    rw [tensorHom_def, Functor.map_comp] at e
    exact e
  ev_pull φ u w' w h K G := by
    refine evaluation_pull i _ _ _ ?_ _ _ _ rfl rfl rfl K G
    obtain ⟨h₁, -, h₂⟩ := (exists_lift_kernel hW hY sq h).choose_spec
    obtain ⟨h₃, -, h₄⟩ := (exists_lift_kernel hW hY sq (h.pull φ)).choose_spec
    refine sq.hom_ext ?_ ?_
    · rw [h₄, Category.assoc, h₂]
    · rw [reassoc_of% h₃, Category.assoc, reassoc_of% h₁]
  isUniversal h sq' K G := by
    obtain ⟨h₁, h₂, h₃⟩ := (exists_lift_kernel hW hY sq h).choose_spec
    have : IsIso (exists_lift_kernel hW hY sq h).choose := by
      refine ⟨sq'.lift m (p ≫ pullback.snd f f) sq.w, sq'.hom_ext ?_ ?_, sq.hom_ext ?_ ?_⟩
      · simp [h₃]
      · simp [reassoc_of% h₁]
      · simp [h₃]
      · simp [reassoc_of% h₁]
    exact isUniversal_evaluation i h₁ h₂ h₃ K G
  isStable {T' T φ u w' w} h sq' M K G := by
    obtain ⟨h₁, h₂, h₃⟩ := (exists_lift_kernel hW hY sq h).choose_spec
    have e : IsPullback ((exists_lift_kernel hW hY sq h).choose ≫ p ≫ pullback.snd f f) φ f
        (w ≫ a ≫ f) := by
      rw [reassoc_of% h₁]
      exact sq'.flip
    exact isStable_evaluation i hF hm (IsPullback.of_right e h₃ sq.flip) h₁ h₂ M K G

end Construction

section Unit

variable (f F) in
/-- The map from the restriction of `Δ_* 𝒪` to the structure sheaf. -/
def unitEvaluation {T : C} {t : T ⟶ X} {u : T ⟶ pullback f f} (h : t ≫ pullback.diagonal f = u) :
    (F.pull u).obj ((F.push (pullback.diagonal f)).obj (𝟙_ (F.D X))) ⟶ 𝟙_ (F.D T) :=
  (pullIso F h _).hom ≫ (F.pull t).map ((F.adj (pullback.diagonal f)).counit.app _) ≫ η (F.pull t)

/-- The map to the structure sheaf is compatible with a change of `T`. -/
lemma unitEvaluation_pull {T' T : C} {φ : T' ⟶ T} {t : T ⟶ X} {t' : T' ⟶ X}
    {u : T ⟶ pullback f f} {u' : T' ⟶ pullback f f} (h : t ≫ pullback.diagonal f = u)
    (h' : t' ≫ pullback.diagonal f = u') (ht : φ ≫ t = t') (hu : φ ≫ u = u') :
    unitEvaluation f F h' =
      (pullIso F hu _).hom ≫ (F.pull φ).map (unitEvaluation f F h) ≫ η (F.pull φ) := by
  have e₁ := pullIso_assoc F h ht h' hu ((F.push (pullback.diagonal f)).obj (𝟙_ (F.D X)))
  have e₂ := pullIso_naturality F ht ((F.adj (pullback.diagonal f)).counit.app (𝟙_ (F.D X)))
  dsimp only [Functor.id_obj, Functor.comp_obj] at e₂
  simp only [unitEvaluation, Functor.map_comp, Category.assoc]
  rw [← reassoc_of% e₁, ← reassoc_of% e₂, pullIso_unit]

/-- A point of the diagonal. -/
lemma diagonal_fst {T : C} {u : T ⟶ pullback f f}
    (h : u ≫ pullback.fst f f = u ≫ pullback.snd f f) :
    (u ≫ pullback.fst f f) ≫ pullback.diagonal f = u :=
  pullback.hom_ext (by simp) (by simp [h])

/-- The sheaf `Δ_* 𝒪` is a unit. -/
def unitKernel {P : MorphismProperty C} (hF : HasBaseChange F P) : UnitKernel f F P where
  obj := (F.push (pullback.diagonal f)).obj (𝟙_ (F.D X))
  ev h := unitEvaluation f F (diagonal_fst h)
  ev_pull φ _ _ hu _ _ := unitEvaluation_pull _ _ (by simp [← hu]) _
  isStable {T' T φ y u} hu sq u' h h' M := by
    refine hF.isUniversal_tensor ?_ M
    have hy : y ≫ pullback.diagonal f = u' := sq.w.symm.trans h
    have e : ∀ {t : T' ⟶ X} (ht : t ≫ pullback.diagonal f = u') (_ : y = t),
        IsUniversal F φ ((pullIso F h _).inv ≫ unitEvaluation f F ht) := by
      rintro _ ht rfl
      have e₁ := (hF.isUniversal_pull sq.flip (Or.inr hu) h hy (𝟙_ (F.D X))).comp_iso
        (η (F.pull y))
      rwa [Category.assoc, Category.assoc] at e₁
    exact e _ (by simp [← hy])

end Unit

end ComplementaryLemmas.KernelConvolution
