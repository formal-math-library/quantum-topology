/-
The maps from `V* ⊗ V` into the image of the internal endomorphisms of the unit object under the
tensor product functor: their product and their universal property.
-/
import Canon.Lemmas.CoendAlgebra.Closed
import Canon.Lemmas.CoendAlgebra.Evaluation
import Canon.Lemmas.Checks.CoendAlgebra.UnitEnd
import Mathlib.CategoryTheory.Monoidal.NaturalTransformation

/-!
# The coend maps of `T (End(1))`

Let `A` be a braided category, and let `⊠ : A × A ⥤ P` and `T : P ⥤ A` be monoidal functors with
`T (X ⊠ Y) ≅ X ⊗ Y`, monoidally for the structure that the braiding gives the tensor product functor
of `A`. Let `E` in `P` be the algebra of internal endomorphisms of the unit object of `A`, with
evaluation `ev : T E ⟶ 1` (`IsUnitEnd`).

* `IsUnitEnd.leg`: the map `V* ⊗ V ⟶ T E` of an object `V` with a dual, the image under `T` of the
  map `V* ⊠ V ⟶ E` that corresponds to the evaluation `V* ⊗ V ⟶ 1`.
* `IsUnitEnd.leg_dinatural`, `IsUnitEnd.leg_mul`, `IsUnitEnd.leg_one`: these maps are dinatural, and
  the algebra `T E` multiplies them by the braid of the coend algebra.
* `IsUnitEnd.leg_desc`, `IsUnitEnd.ext_of_separating`: a map out of `T E` with given restrictions
  along these maps, and its uniqueness.
-/

namespace Checks.InternalEnd

open CategoryTheory MonoidalCategory BraidedCategory MonObj Functor.OplaxMonoidal

universe v u u'

variable {A : Type u} [Category.{v} A] [MonoidalCategory A]
  {P : Type u'} [Category.{v} P] [MonoidalCategory P]

/-- The map `V ⟶ V ⊗ M` of a map `V* ⊗ V ⟶ M`: the coevaluation of `V`, then the given map. -/
def coaction {V V' M : A} [ExactPairing V V'] (g : V' ⊗ V ⟶ M) : V ⟶ V ⊗ M :=
  (λ_ V).inv ≫ η_ V V' ▷ V ≫ (α_ V V' V).hom ≫ V ◁ g

/-- The given map is the coaction followed by the evaluation. -/
theorem coaction_evaluation {V V' M : A} [ExactPairing V V'] (g : V' ⊗ V ⟶ M) :
    V' ◁ coaction g ≫ (α_ V' V M).inv ≫ ε_ V V' ▷ M ≫ (λ_ M).hom = g := by
  calc _ = 𝟙 _ ⊗≫ V' ◁ (η_ V V' ▷ V) ⊗≫ ((V' ⊗ V) ◁ g ≫ ε_ V V' ▷ M) ⊗≫ 𝟙 _ := by
        simp only [coaction]; monoidal
    _ = 𝟙 _ ⊗≫ (V' ◁ η_ V V' ≫ (α_ V' V V').inv ≫ ε_ V V' ▷ V') ▷ V ⊗≫ g := by
        rw [whisker_exchange]; monoidal
    _ = _ := by rw [ExactPairing.coevaluation_evaluation]; monoidal

/-- A map `X ⊗ V ⟶ 1` is the evaluation of `V` after a map `X ⟶ V*`. -/
theorem exists_whiskerRight_evaluation {X V V' : A} [ExactPairing V V'] (f : X ⊗ V ⟶ 𝟙_ A) :
    ∃ f' : X ⟶ V', f' ▷ V ≫ ε_ V V' = f := by
  refine ⟨tensorRightHomEquiv X V V' (𝟙_ A) f ≫ (λ_ V').hom, ?_⟩
  have key : ∀ a : X ⟶ V', (tensorRightHomEquiv X V V' (𝟙_ A)).symm (a ≫ (λ_ V').inv) =
      a ▷ V ≫ ε_ V V' := fun a => by simp [tensorRightHomEquiv, ← unitors_equal]
  rw [← key, Category.assoc, Iso.hom_inv_id, Category.comp_id, Equiv.symm_apply_apply]

variable [BraidedCategory A]

/-- The interchange of the tensor product functor, followed by the braiding of the first pair, is
the braid of the coend algebra. -/
theorem tensorμ_comp_braiding (a b c d : A) :
    tensorμ a b c d ≫ (β_ a c).hom ▷ (b ⊗ d) = coendBraid a b c d := by
  simp only [tensorμ, coendBraid, BraidedCategory.braiding_tensor_left_hom]
  monoidal

/-- The evaluation of `V ⊗ W` after the braid of the coend algebra is the product of the two
evaluations. -/
theorem coendBraid_evaluation (V V' W W' : A) [ExactPairing V V'] [ExactPairing W W'] :
    coendBraid V' V W' W ≫ @ExactPairing.evaluation A _ _ (V ⊗ W) (W' ⊗ V') ExactPairing.tensor =
      (ε_ V V' ⊗ₘ ε_ W W') ≫ (λ_ (𝟙_ A)).hom := by
  let _ : HasRightDual V := ⟨V'⟩
  let _ : HasRightDual W := ⟨W'⟩
  exact ((rightEvaluation_mul V W).trans (coendBraid_comp _).symm).symm

namespace IsUnitEnd

variable {T : P ⥤ A} [T.Monoidal] {E : P} [MonObj E] {ev : T.obj E ⟶ 𝟙_ A}
  (h : IsUnitEnd T E ev) {box : A × A ⥤ P} (e : box ⋙ T ≅ tensor A)

omit [BraidedCategory A] in
include h in
/-- A map into `E` is determined by its evaluation. -/
theorem hom_ext {p : P} {f g : p ⟶ E} (hfg : T.map f ≫ ev = T.map g ≫ ev) : f = g :=
  (h.existsUnique (T.map g ≫ ev)).unique hfg rfl

/-- The map `V* ⊠ V ⟶ E` that corresponds to the evaluation `V* ⊗ V ⟶ 1`. -/
noncomputable def coev (V V' : A) [ExactPairing V V'] : box.obj (V', V) ⟶ E :=
  (h.existsUnique (e.hom.app (V', V) ≫ ε_ V V')).choose

omit [BraidedCategory A] in
/-- The evaluation of the map `V* ⊠ V ⟶ E` is the evaluation of `V`. -/
theorem map_coev (V V' : A) [ExactPairing V V'] :
    T.map (h.coev e V V') ≫ ev = e.hom.app (V', V) ≫ ε_ V V' :=
  (h.existsUnique (e.hom.app (V', V) ≫ ε_ V V')).choose_spec.1

/-- The map `V* ⊗ V ⟶ T E` of an object `V` with a dual. -/
noncomputable def leg (V V' : A) [ExactPairing V V'] : V' ⊗ V ⟶ T.obj E :=
  e.inv.app (V', V) ≫ T.map (h.coev e V V')

omit [BraidedCategory A] in
/-- The maps `V* ⊠ V ⟶ E` are dinatural. -/
theorem coev_dinatural {V V' W W' : A} [ExactPairing V V'] [ExactPairing W W'] (f : V ⟶ W)
    (f' : W' ⟶ V') (hf : f' ▷ V ≫ ε_ V V' = W' ◁ f ≫ ε_ W W') :
    box.map ((f', 𝟙 V) : (W', V) ⟶ (V', V)) ≫ h.coev e V V' =
      box.map ((𝟙 _, f) : (W', V) ⟶ (W', W)) ≫ h.coev e W W' := by
  apply h.hom_ext
  rw [Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc, map_coev, map_coev]
  have h₁ := e.hom.naturality ((f', 𝟙 V) : (W', V) ⟶ (V', V))
  have h₂ := e.hom.naturality ((𝟙 _, f) : (W', V) ⟶ (W', W))
  simp only [Functor.comp_map, tensor_map, tensorHom_id, id_tensorHom] at h₁ h₂
  rw [reassoc_of% h₁, reassoc_of% h₂, hf]

omit [BraidedCategory A] in
/-- The maps `V* ⊗ V ⟶ T E` are dinatural. -/
theorem leg_dinatural {V V' W W' : A} [ExactPairing V V'] [ExactPairing W W'] (f : V ⟶ W)
    (f' : W' ⟶ V') (hf : f' ▷ V ≫ ε_ V V' = W' ◁ f ≫ ε_ W W') :
    f' ▷ V ≫ h.leg e V V' = W' ◁ f ≫ h.leg e W W' := by
  have h₁ := e.inv.naturality ((f', 𝟙 V) : (W', V) ⟶ (V', V))
  have h₂ := e.inv.naturality ((𝟙 _, f) : (W', V) ⟶ (W', W))
  simp only [Functor.comp_map, tensor_map, tensorHom_id, id_tensorHom] at h₁ h₂
  rw [leg, leg, reassoc_of% h₁, reassoc_of% h₂, ← T.map_comp, ← T.map_comp,
    h.coev_dinatural e f f' hf]

omit [BraidedCategory A] in
/-- For a natural map `σ : T p ⟶ T p ⊗ M` that is given on `V* ⊠ V` by the coaction of
`g : V* ⊗ V ⟶ M`, the map `T E ⟶ T E ⊗ M ⟶ M` restricts to `g` along the map of `V`. -/
theorem leg_desc {M : A} (σ : T ⟶ T ⋙ tensorRight M) {V V' : A} [ExactPairing V V']
    (g : V' ⊗ V ⟶ M) (hσ : σ.app (box.obj (V', V)) =
      e.hom.app (V', V) ≫ V' ◁ coaction g ≫ (α_ V' V M).inv ≫ e.inv.app (V', V) ▷ M) :
    h.leg e V V' ≫ σ.app E ≫ ev ▷ M ≫ (λ_ M).hom = g := by
  have h₁ := σ.naturality (h.coev e V V')
  change _ = _ ≫ T.map (h.coev e V V') ▷ M at h₁
  have h₂ : ∀ {Z : A} (f : V' ⊗ V ⟶ Z), e.inv.app (V', V) ≫ e.hom.app (V', V) ≫ f = f := fun f =>
    e.inv_hom_id_app_assoc (V', V) f
  rw [leg, Category.assoc, reassoc_of% h₁, hσ, ← comp_whiskerRight_assoc, map_coev]
  simp only [Category.assoc]
  rw [← comp_whiskerRight_assoc, h₂, h₂, coaction_evaluation]

omit [BraidedCategory A] in
/-- A map `X ⊠ V ⟶ E` with `V` dualisable is the map of `V` after a map `X ⟶ V*`. -/
theorem exists_map_comp_coev {X V V' : A} [ExactPairing V V'] (u : box.obj (X, V) ⟶ E) :
    ∃ f' : X ⟶ V', box.map ((f', 𝟙 V) : (X, V) ⟶ (V', V)) ≫ h.coev e V V' = u := by
  obtain ⟨f', hf⟩ := exists_whiskerRight_evaluation (V' := V') (e.inv.app (X, V) ≫ T.map u ≫ ev)
  refine ⟨f', h.hom_ext ?_⟩
  have h₁ := e.hom.naturality ((f', 𝟙 V) : (X, V) ⟶ (V', V))
  simp only [Functor.comp_map, tensor_map, tensorHom_id] at h₁
  rw [T.map_comp, Category.assoc, map_coev, reassoc_of% h₁, hf]
  exact e.hom_inv_id_app_assoc (X, V) _

omit [BraidedCategory A] in
/-- Where the objects `X ⊠ V` with `V` dualisable detect maps out of `T E`, the maps `V* ⊗ V ⟶ T E`
do. -/
theorem ext_of_separating {Z : A} {a b : T.obj E ⟶ Z} (hsep : (∀ (X V V' : A) [ExactPairing V V']
      (u : box.obj (X, V) ⟶ E), T.map u ≫ a = T.map u ≫ b) → a = b)
    (hab : ∀ (V V' : A) [ExactPairing V V'], h.leg e V V' ≫ a = h.leg e V V' ≫ b) : a = b := by
  refine hsep fun X V V' _ u => ?_
  obtain ⟨f', rfl⟩ := h.exists_map_comp_coev e (V' := V') u
  have h₁ : T.map (h.coev e V V') ≫ a = T.map (h.coev e V V') ≫ b := by
    have := hab V V'
    rw [leg, Category.assoc, Category.assoc] at this
    exact (cancel_epi (e.inv.app (V', V))).1 this
  rw [T.map_comp, Category.assoc, Category.assoc, h₁]

variable [box.Monoidal] [NatTrans.IsMonoidal e.hom]

omit [MonObj E] in
/-- The monoidal isomorphism `T (X ⊠ Y) ≅ X ⊗ Y` and the tensorator of `⊠`. -/
theorem map_μ_comp (X Y : A × A) :
    T.map (Functor.LaxMonoidal.μ box X Y) ≫ e.hom.app (X ⊗ Y) =
      δ T (box.obj X) (box.obj Y) ≫ (e.hom.app X ⊗ₘ e.hom.app Y) ≫ tensorμ X.1 X.2 Y.1 Y.2 := by
  have h := NatTrans.IsMonoidal.tensor (τ := e.hom) X Y
  rw [Functor.LaxMonoidal.comp_μ, tensor_μ, Category.assoc] at h
  rw [← h, Functor.Monoidal.δ_μ_assoc]

omit [MonObj E] in
/-- The inverse of the monoidal isomorphism `T (X ⊠ Y) ≅ X ⊗ Y` and the tensorator of `⊠`. -/
theorem inv_μ_comp (X Y : A × A) :
    (e.inv.app X ⊗ₘ e.inv.app Y) ≫ Functor.LaxMonoidal.μ T (box.obj X) (box.obj Y) ≫
      T.map (Functor.LaxMonoidal.μ box X Y) = tensorμ X.1 X.2 Y.1 Y.2 ≫ e.inv.app (X ⊗ Y) := by
  have h := NatTrans.IsMonoidal.tensor (τ := e.hom) X Y
  rw [Functor.LaxMonoidal.comp_μ, tensor_μ, Category.assoc] at h
  rw [← cancel_mono (e.hom.app (X ⊗ Y)), Category.assoc, Category.assoc, h,
    tensorHom_comp_tensorHom_assoc, Category.assoc]
  simp

/-- The product in `E` of the maps `V* ⊠ V ⟶ E` and `W* ⊠ W ⟶ E` is the map of `V ⊗ W` after the
braiding of `V*` and `W*`. -/
theorem coev_mul (V V' W W' : A) [ExactPairing V V'] [ExactPairing W W'] :
    letI : ExactPairing (V ⊗ W) (W' ⊗ V') := ExactPairing.tensor
    (h.coev e V V' ⊗ₘ h.coev e W W') ≫ μ[E] = Functor.LaxMonoidal.μ box (V', V) (W', W) ≫
      box.map (((β_ V' W').hom, 𝟙 (V ⊗ W)) : (V' ⊗ W', V ⊗ W) ⟶ (W' ⊗ V', V ⊗ W)) ≫
        h.coev e (V ⊗ W) (W' ⊗ V') := by
  let _ : ExactPairing (V ⊗ W) (W' ⊗ V') := ExactPairing.tensor
  apply h.hom_ext
  have h₁ := e.hom.naturality
    (((β_ V' W').hom, 𝟙 (V ⊗ W)) : (V' ⊗ W', V ⊗ W) ⟶ (W' ⊗ V', V ⊗ W))
  simp only [Functor.comp_map, tensor_map, tensorHom_id] at h₁
  have h₂ := map_μ_comp e (V', V) (W', W)
  have h₂' := fun {Z : A} (f : _ ⟶ Z) => (reassoc_of% h₂) f
  have h₃ := coendBraid_evaluation V V' W W'
  rw [← tensorμ_comp_braiding, Category.assoc] at h₃
  rw [Functor.map_comp, Category.assoc, h.mul_ev, ← δ_natural_assoc, tensorHom_comp_tensorHom_assoc,
    map_coev, map_coev, Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc,
    map_coev, reassoc_of% h₁, ← tensorHom_comp_tensorHom_assoc, ← h₃]
  exact (h₂' _).symm

/-- The product of the algebra `T E` on the maps of `V` and `W` is the map of `V ⊗ W` after the
braid of the coend algebra. -/
theorem leg_mul (V V' W W' : A) [ExactPairing V V'] [ExactPairing W W'] :
    letI : ExactPairing (V ⊗ W) (W' ⊗ V') := ExactPairing.tensor
    (h.leg e V V' ⊗ₘ h.leg e W W') ≫ Functor.LaxMonoidal.μ T E E ≫ T.map μ[E] =
      coendBraid V' V W' W ≫ h.leg e (V ⊗ W) (W' ⊗ V') := by
  let _ : ExactPairing (V ⊗ W) (W' ⊗ V') := ExactPairing.tensor
  have h₁ := e.inv.naturality
    (((β_ V' W').hom, 𝟙 (V ⊗ W)) : (V' ⊗ W', V ⊗ W) ⟶ (W' ⊗ V', V ⊗ W))
  simp only [Functor.comp_map, tensor_map, tensorHom_id] at h₁
  have h₂ := inv_μ_comp e (V', V) (W', W)
  have h₂' := fun {Z : A} (f : _ ⟶ Z) => (reassoc_of% h₂) f
  rw [leg, leg, ← tensorHom_comp_tensorHom_assoc, Functor.LaxMonoidal.μ_natural_assoc, ← T.map_comp,
    coev_mul, T.map_comp, h₂', T.map_comp, leg, ← tensorμ_comp_braiding, Category.assoc,
    reassoc_of% h₁]
  rfl

/-- The unit of the algebra `T E` is the map of the unit object. -/
theorem leg_one :
    letI : ExactPairing (𝟙_ A) (𝟙_ A) := exactPairingUnit
    Functor.LaxMonoidal.ε T ≫ T.map η[E] = (λ_ (𝟙_ A)).inv ≫ h.leg e (𝟙_ A) (𝟙_ A) := by
  let _ : ExactPairing (𝟙_ A) (𝟙_ A) := exactPairingUnit
  have h₁ := NatTrans.IsMonoidal.unit (τ := e.hom)
  rw [Functor.LaxMonoidal.comp_ε, tensor_ε, Category.assoc] at h₁
  have h₁' : T.map (Functor.LaxMonoidal.ε box) ≫ e.hom.app (𝟙_ (A × A)) =
      Functor.OplaxMonoidal.η T ≫ (λ_ (𝟙_ A)).inv := by
    rw [← h₁, Functor.Monoidal.η_ε_assoc]
  have h₂ : η[E] = Functor.LaxMonoidal.ε box ≫ h.coev e (𝟙_ A) (𝟙_ A) := by
    apply h.hom_ext
    rw [h.one_ev, T.map_comp, Category.assoc, map_coev]
    refine Eq.trans ?_ (congrArg (· ≫ (ρ_ (𝟙_ A)).hom) h₁').symm |>.trans (Category.assoc _ _ _)
    rw [Category.assoc, unitors_equal.symm, Iso.inv_hom_id, Category.comp_id]
  have h₃ : Functor.LaxMonoidal.ε T ≫ T.map (Functor.LaxMonoidal.ε box) =
      (λ_ (𝟙_ A)).inv ≫ e.inv.app (𝟙_ (A × A)) := by
    rw [← cancel_mono (e.hom.app (𝟙_ (A × A))), Category.assoc, h₁]
    simp
  rw [h₂, T.map_comp, leg]
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ T.map (h.coev e (𝟙_ A) (𝟙_ A))) h₃).trans
    (Category.assoc _ _ _))

end IsUnitEnd

end Checks.InternalEnd
