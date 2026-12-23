import Canon.Lemmas.CategoryTheory.FiberedCategory.SquareMap
import Canon.Lemmas.DerivedGeometry.SupportConditions.CartesianHom.HomColimit

/-!
# Base change of maps along cocartesian arrows

Let rings act on the sources `a` and `b` of maps in two fibres, compatibly along a ring map and a
strongly cocartesian arrow `a ⟶ b`.  The maps of targets completing squares form a semilinear map
from the maps out of `a` to the maps out of `b`.  It is a base change exactly when transport is
one on these maps, with the action on the transport of `a` carried over by the comparison.

## Main definitions and results

* `CategoryTheory.Iso.conjScalars`: an action carried over by an isomorphism.
* `CategoryTheory.Functor.IsFibreModel.squareHom`: the semilinear map.
* `CategoryTheory.Functor.IsFibreModel.isHomBaseChange_iff_squareHom`: the comparison.
-/

universe v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

namespace CategoryTheory

/-- An action of a ring on an object, carried over by an isomorphism. -/
def Iso.conjScalars {C : Type*} [Category C] [Preadditive C] {B₀ : Type*} [CommRing B₀] {X Y : C}
    (c : X ≅ Y) (β : B₀ →+* End Y) : B₀ →+* End X where
  toFun s := c.hom ≫ β s ≫ c.inv
  map_one' := by
    show c.hom ≫ β 1 ≫ c.inv = 𝟙 X
    rw [map_one, End.one_def, Category.id_comp, Iso.hom_inv_id]
  map_mul' s t := by
    simp [End.mul_def]
  map_zero' := by
    show c.hom ≫ β 0 ≫ c.inv = 0
    rw [map_zero]
    exact (congrArg (c.hom ≫ ·) Limits.zero_comp).trans Limits.comp_zero
  map_add' s t := by
    show c.hom ≫ β (s + t) ≫ c.inv = c.hom ≫ β s ≫ c.inv + c.hom ≫ β t ≫ c.inv
    rw [map_add]
    exact (congrArg (c.hom ≫ ·) (Preadditive.add_comp _ _ _ (β s) (β t) c.inv)).trans
      (Preadditive.comp_add _ _ _ _ _ _)

namespace Functor.IsFibreModel

variable {𝒮 : Type u₁} [Category.{v₁} 𝒮] {𝒳 : Type u₂} [Category.{v₂} 𝒳] {π : 𝒳 ⥤ 𝒮}
  {R S : 𝒮} {A : Type u₃} [Category.{v₃} A] [Preadditive A] {ι : A ⥤ 𝒳} {B : Type u₄}
  [Category.{v₄} B] [Preadditive B] {κ : B ⥤ 𝒳} (hι : π.IsFibreModel R ι)
  (hκ : π.IsFibreModel S κ) {a a' : A} {b b' : B} (e : ι.obj a ⟶ κ.obj b)
  (e' : ι.obj a' ⟶ κ.obj b') (f : R ⟶ S) [π.IsStronglyCocartesian f e] [π.IsHomLift f e']
  {A₀ B₀ : Type*} [CommRing A₀] [CommRing B₀] (φ : A₀ →+* B₀) (α : A₀ →+* End a)
  (β : B₀ →+* End b) (hαβ : ∀ r, ι.map (α r) ≫ e = e ≫ κ.map (β (φ r)))
  (hadd : ∀ g g' : a ⟶ a', hι.squareMap hκ e e' f (g + g') =
    hι.squareMap hκ e e' f g + hι.squareMap hκ e e' f g')

/-- The maps of targets completing squares, as a semilinear map. -/
noncomputable def squareHom :
    letI := homModule α a'
    letI := homModule β b'
    (a ⟶ a') →ₛₗ[φ] (b ⟶ b') :=
  letI := homModule α a'
  letI := homModule β b'
  { toFun := hι.squareMap hκ e e' f
    map_add' := hadd
    map_smul' := fun r g => by
      refine (hι.squareMap_comp hκ e e f e' (α r) g).trans ?_
      rw [hι.squareMap_eq_of_square hκ e e f (hαβ r)]
      rfl }

variable {G : A ⥤ B} [G.Additive] (τ : ∀ y, ι.obj y ⟶ κ.obj (G.obj y))
  [∀ y, π.IsStronglyCocartesian f (τ y)]
  (hτ : ∀ {y y' : A} (m : y ⟶ y'), ι.map m ≫ τ y' = τ y ≫ κ.map (G.map m))
  (c : G.obj a ≅ b) (hc : τ a ≫ κ.map c.hom = e)

include f hκ hτ hc hαβ in
omit [π.IsStronglyCocartesian f e] [G.Additive] in
/-- Transport takes the action on `a` to the carried over action. -/
theorem map_eq_conjScalars (r : A₀) : G.map (α r) = c.conjScalars β (φ r) := by
  refine hκ.map_injective ((cancel_mono (κ.map c.hom)).1 ?_)
  have := hκ.isHomLift (G.map (α r) ≫ c.hom)
  have := hκ.isHomLift (c.conjScalars β (φ r) ≫ c.hom)
  rw [← Functor.map_comp, ← Functor.map_comp]
  refine Functor.IsCocartesian.ext π f (τ a) _ _ ?_
  rw [Functor.map_comp, ← Category.assoc, ← hτ, Category.assoc, hc, hαβ, ← hc, Category.assoc,
    ← Functor.map_comp]
  exact congrArg (fun m => τ a ≫ κ.map m) (by simp [Iso.conjScalars])

include hτ hc in
/-- **Base change by squares and by transport.** -/
theorem isHomBaseChange_iff_squareHom (d : G.obj a' ≅ b') (hd : τ a' ≫ κ.map d.hom = e') :
    letI := homModule α a'
    letI := homModule β b'
    IsHomBaseChange G φ α (c.conjScalars β) (hκ.map_eq_conjScalars e f φ α β hαβ τ hτ c hc) a' ↔
      (hι.squareHom hκ e e' f φ α β hαβ hadd).IsSemilinearBaseChange := by
  let := homModule α a'
  let := homModule β b'
  let := homModule (c.conjScalars β) (G.obj a')
  let E : (G.obj a ⟶ G.obj a') ≃+ (b ⟶ b') :=
    { toFun := fun g => c.inv ≫ g ≫ d.hom
      invFun := fun g => c.hom ≫ g ≫ d.inv
      left_inv := fun g => by simp
      right_inv := fun g => by simp
      map_add' := fun g g' => by simp }
  have hsq : ∀ g : a ⟶ a', hι.squareMap hκ e e' f g = E (G.map g) := fun g =>
    hι.squareMap_eq hκ e e' f τ hτ c hc d.hom hd g
  have hE : ∀ (s : B₀) (g : G.obj a ⟶ G.obj a'),
      E (c.conjScalars β s ≫ g) = β s ≫ E g := fun s g => by
    show c.inv ≫ ((c.hom ≫ β s ≫ c.inv) ≫ g) ≫ d.hom = β s ≫ c.inv ≫ g ≫ d.hom
    simp
  constructor
  · intro h
    exact LinearMap.IsSemilinearBaseChange.of_equiv h _ (RingHom.id _) (RingHom.id _)
      (AddMonoidHom.id _) E.toAddMonoidHom Function.surjective_id Function.surjective_id
      E.bijective (fun _ => rfl) (fun _ _ => rfl) hE fun g => (hsq g).symm
  · intro h
    refine LinearMap.IsSemilinearBaseChange.of_equiv h _ (RingHom.id _) (RingHom.id _)
      (AddMonoidHom.id _) E.symm.toAddMonoidHom Function.surjective_id Function.surjective_id
      E.symm.bijective (fun _ => rfl) (fun _ _ => rfl) (fun s g => ?_) fun g => ?_
    · exact E.symm_apply_eq.2 ((congrArg (β s ≫ ·) (E.apply_symm_apply g).symm).trans
        (hE s (E.symm g)).symm)
    · exact E.symm_apply_eq.2 (hsq g)

/-- An action carried over by an isomorphism is intertwined by it. -/
theorem _root_.CategoryTheory.Iso.conjScalars_comp_hom {C : Type*} [Category C] [Preadditive C]
    {B₀ : Type*} [CommRing B₀] {X Y : C} (c : X ≅ Y) (β : B₀ →+* End Y) (s : B₀) :
    c.conjScalars β s ≫ c.hom = c.hom ≫ β s :=
  show (c.hom ≫ β s ≫ c.inv) ≫ c.hom = c.hom ≫ β s by simp

variable {a₁ a₁' : A} {b₁ b₁' : B} (e₁ : ι.obj a₁ ⟶ κ.obj b₁) (e₁' : ι.obj a₁' ⟶ κ.obj b₁')
  [π.IsStronglyCocartesian f e₁] [π.IsHomLift f e₁']

omit [G.Additive] in
/-- **Isomorphic squares.**  Base change by squares is invariant under isomorphisms of the arrows
that carry the actions over. -/
theorem isSemilinearBaseChange_squareHom_congr (u : a₁ ≅ a) (v : a₁' ≅ a') (s : b₁ ≅ b)
    (t : b₁' ≅ b') (hu : ι.map u.hom ≫ e = e₁ ≫ κ.map s.hom)
    (hv : ι.map v.hom ≫ e' = e₁' ≫ κ.map t.hom) (α₁ : A₀ →+* End a₁) (β₁ : B₀ →+* End b₁)
    (hα : ∀ r, α₁ r ≫ u.hom = u.hom ≫ α r) (hβ : ∀ r, β₁ r ≫ s.hom = s.hom ≫ β r)
    (hαβ₁ : ∀ r, ι.map (α₁ r) ≫ e₁ = e₁ ≫ κ.map (β₁ (φ r)))
    (hadd₁ : ∀ g g' : a₁ ⟶ a₁', hι.squareMap hκ e₁ e₁' f (g + g') =
      hι.squareMap hκ e₁ e₁' f g + hι.squareMap hκ e₁ e₁' f g')
    (h : letI := homModule α a'
      letI := homModule β b'
      (hι.squareHom hκ e e' f φ α β hαβ hadd).IsSemilinearBaseChange) :
    letI := homModule α₁ a₁'
    letI := homModule β₁ b₁'
    (hι.squareHom hκ e₁ e₁' f φ α₁ β₁ hαβ₁ hadd₁).IsSemilinearBaseChange := by
  let := homModule α a'
  let := homModule β b'
  let := homModule α₁ a₁'
  let := homModule β₁ b₁'
  have hv' : ι.map v.inv ≫ e₁' = e' ≫ κ.map t.inv := by
    rw [← cancel_mono (κ.map t.hom), Category.assoc, ← hv, Category.assoc, ← κ.map_comp,
      t.inv_hom_id, κ.map_id, Category.comp_id, ← Category.assoc, ← ι.map_comp, v.inv_hom_id,
      ι.map_id, Category.id_comp]
  refine h.of_equiv _ (RingHom.id _) (RingHom.id _)
    ((Preadditive.leftComp a₁' u.hom).comp (Preadditive.rightComp a v.inv))
    ((Preadditive.leftComp b₁' s.hom).comp (Preadditive.rightComp b t.inv))
    Function.surjective_id (fun g => ⟨u.inv ≫ g ≫ v.hom, ?_⟩)
    ⟨fun g g' hg => ?_, fun g => ⟨s.inv ≫ g ≫ t.hom, ?_⟩⟩
    (fun _ => rfl) (fun r g => ?_) (fun r g => ?_) fun g => ?_
  · show u.hom ≫ (u.inv ≫ g ≫ v.hom) ≫ v.inv = g
    simp
  · exact (cancel_mono t.inv).1 ((cancel_epi s.hom).1 hg)
  · show s.hom ≫ (s.inv ≫ g ≫ t.hom) ≫ t.inv = g
    simp
  · show u.hom ≫ (α r ≫ g) ≫ v.inv = α₁ r ≫ u.hom ≫ g ≫ v.inv
    rw [← Category.assoc (α₁ r), hα, Category.assoc, Category.assoc]
  · show s.hom ≫ (β r ≫ g) ≫ t.inv = β₁ r ≫ s.hom ≫ g ≫ t.inv
    rw [← Category.assoc (β₁ r), hβ, Category.assoc, Category.assoc]
  · refine (hι.squareMap_eq_of_square hκ e₁ e₁' f ?_).symm
    show ι.map (u.hom ≫ g ≫ v.inv) ≫ e₁' =
      e₁ ≫ κ.map (s.hom ≫ hι.squareMap hκ e e' f g ≫ t.inv)
    rw [Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc, hv',
      ← Category.assoc (ι.map g), hι.map_comp_eq hκ e e' f g, Category.assoc,
      ← Category.assoc, hu, Category.assoc, Functor.map_comp, Functor.map_comp]

omit [Preadditive A] [Preadditive B] [G.Additive] [π.IsStronglyCocartesian f e] in
include f hκ hτ hc in
/-- An isomorphism of the sources of two strongly cocartesian arrows gives one of the targets. -/
theorem exists_iso_square (u : a₁ ≅ a) :
    ∃ s : b₁ ≅ b, ι.map u.hom ≫ e = e₁ ≫ κ.map s.hom := by
  obtain ⟨c₁, hc₁⟩ := hκ.exists_comparison e₁ f τ
  refine ⟨c₁.symm ≪≫ G.mapIso u ≪≫ c, ?_⟩
  rw [← hc, ← hc₁, ← Category.assoc, hτ, Category.assoc, Category.assoc, ← Functor.map_comp,
    ← Functor.map_comp]
  simp

omit [Preadditive A] [Preadditive B] [G.Additive] in
include hι hκ in
/-- A map out of the target of a strongly cocartesian arrow turns it into any arrow. -/
theorem exists_map_of_iso (u : a₁ ≅ a) (e₂ : ι.obj a₁ ⟶ κ.obj b₁) [π.IsHomLift f e₂] :
    ∃ m : b ⟶ b₁, e₂ = ι.map u.hom ≫ e ≫ κ.map m := by
  have := hι.isHomLift u.inv
  obtain ⟨m, hm⟩ := hκ.exists_map_eq (Functor.IsCocartesian.map π f e (ι.map u.inv ≫ e₂))
    inferInstance
  refine ⟨m, ?_⟩
  rw [hm, Functor.IsCocartesian.fac, ← Category.assoc, ← Functor.map_comp, u.hom_inv_id,
    Functor.map_id, Category.id_comp]

omit [G.Additive] in
include hι hκ hαβ in
/-- **Actions along arrows.**  Actions that commute with all maps correspond along every arrow
between objects isomorphic to those acted on. -/
theorem map_conjScalars_comp_of_comm {b₂ : B} (β₂ : B₀ →+* End b₂) (u : a₁ ≅ a) (w : b₁ ≅ b₂)
    (e₂ : ι.obj a₁ ⟶ κ.obj b₁) [π.IsHomLift f e₂]
    (hcomm : ∀ s (n : b ⟶ b₂), β s ≫ n = n ≫ β₂ s) (r : A₀) :
    ι.map (u.conjScalars α r) ≫ e₂ = e₂ ≫ κ.map (w.conjScalars β₂ (φ r)) := by
  obtain ⟨m, rfl⟩ := hι.exists_map_of_iso hκ e f u e₂
  have h : β (φ r) ≫ m = m ≫ w.conjScalars β₂ (φ r) := by
    refine (cancel_mono w.hom).1 ?_
    rw [Category.assoc, hcomm, Category.assoc, Category.assoc, w.conjScalars_comp_hom]
  rw [← Category.assoc, ← Functor.map_comp, u.conjScalars_comp_hom, Functor.map_comp,
    Category.assoc, ← Category.assoc (ι.map (α r)), hαβ, Category.assoc, ← Functor.map_comp, h,
    Functor.map_comp, Category.assoc, Category.assoc]

omit [G.Additive] in
/-- Actions commuting with all maps commute with maps out of an isomorphic object. -/
theorem _root_.CategoryTheory.Iso.conjScalars_comp_of_comm {C : Type*} [Category C] [Preadditive C]
    {B₀ : Type*} [CommRing B₀] {X Y W : C} (c : X ≅ Y) {β : B₀ →+* End Y} {γ : End W} {s : B₀}
    (hcomm : ∀ n : Y ⟶ W, β s ≫ n = n ≫ γ) (m : X ⟶ W) : c.conjScalars β s ≫ m = m ≫ γ := by
  show (c.hom ≫ β s ≫ c.inv) ≫ m = m ≫ γ
  rw [Category.assoc, Category.assoc, hcomm, ← Category.assoc c.hom, c.hom_inv_id_assoc]

end Functor.IsFibreModel

end CategoryTheory
