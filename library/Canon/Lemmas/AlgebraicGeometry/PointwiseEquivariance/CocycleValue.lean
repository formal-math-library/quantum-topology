import Canon.Lemmas.AlgebraicGeometry.PointwiseEquivariance.SectionValue

/-!
# Values of morphisms between inverse images

Let `σ` and `π` be two morphisms from `Y` to `X`. A morphism `σ^* E ⟶ π^* E` gives for each section
`s` of `π` a semilinear map on the sections of `E`. The cocycle law turns products into composites.

## Main results

* `AlgebraicGeometry.Scheme.Modules.sectionAction`: the map given by a section of `π`.
* `AlgebraicGeometry.Scheme.Modules.valueAtSection_cocycleLeft`,
  `AlgebraicGeometry.Scheme.Modules.valueAtSection_cocycleRight`: the values of the two sides of the
  cocycle law.
-/

universe u

open CategoryTheory

noncomputable section

namespace AlgebraicGeometry.Scheme.Modules

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {W X Y Z : Scheme.{u}} (E : X.Modules)

/-- The values of a composite. -/
private theorem comp_app_value {M N P : X.Modules} (f : M ⟶ N) (g : N ⟶ P) {U : X.Opens}
    (x : Γ(M, U)) :
    (f ≫ g).app U x = g.app U (f.app U x) :=
  rfl

/-- The canonical map between inverse images along one morphism is the identity. -/
theorem congrHom_rfl_apply (g : Y ⟶ X) {V : Y.Opens} (y : Γ((pullback g).obj E, V)) :
    (congrHom E (rfl : g = g)).app V y = y :=
  rfl

/-- The canonical map to the inverse image of an inverse image. -/
def compInvHom (h : W ⟶ Y) (g : Y ⟶ X) :
    (pullback (h ≫ g)).obj E ⟶ (pullback h).obj ((pullback g).obj E) :=
  (pullbackComp h g).inv.app E

theorem compInvHom_pullbackSection (h : W ⟶ Y) (g : Y ⟶ X) {U : X.Opens} {V : Y.Opens}
    {V' : W.Opens} (hV : V' ≤ h ⁻¹ᵁ V) (hU : V ≤ g ⁻¹ᵁ U) (hW : V' ≤ (h ≫ g) ⁻¹ᵁ U)
    (x : Γ(E, U)) :
    (compInvHom E h g).app V' (pullbackSectionHom (h ≫ g) E hW x) =
      pullbackSectionHom h _ hV (pullbackSectionHom g E hU x) := by
  have h₁ : compHom E h g ≫ compInvHom E h g = 𝟙 _ := (pullbackComp h g).hom_inv_id_app E
  rw [← compHom_pullbackSection E h g hV hU hW, ← comp_app_value, h₁]
  rfl

variable {E} (h : W ⟶ Y) {f g : Y ⟶ X} (φ : (pullback f).obj E ⟶ (pullback g).obj E)

/-- The inverse image along `h` of a morphism between two inverse images of one module. -/
def pullbackHomComp : (pullback (h ≫ f)).obj E ⟶ (pullback (h ≫ g)).obj E :=
  compInvHom E h f ≫ (pullback h).map φ ≫ compHom E h g

theorem pullbackHomComp_pullbackSection {g' : W ⟶ X} (e : h ≫ g = g') {U : X.Opens}
    {V : Y.Opens} {V' : W.Opens} (hV : V' ≤ h ⁻¹ᵁ V) (hU : V ≤ f ⁻¹ᵁ U)
    (hW : V' ≤ (h ≫ f) ⁻¹ᵁ U) (x : Γ(E, U)) :
    (congrHom E e).app V'
        ((pullbackHomComp h φ).app V' (pullbackSectionHom (h ≫ f) E hW x)) =
      pullbackAlong E h e hV (φ.app V (pullbackSectionHom f E hU x)) := by
  rw [pullbackHomComp, comp_app_value, comp_app_value, compInvHom_pullbackSection E h f hV hU hW,
    pullbackSection_naturality, pullbackAlong_apply]

variable (E) in
/-- Inverse images along two morphisms and then a value. -/
theorem valueAtSection_pullbackAlong [E.IsQuasicoherent] {s : X ⟶ W} {h : W ⟶ Y} {p : Y ⟶ X}
    {p' : W ⟶ X} (e : h ≫ p = p') (e' : s ≫ p' = 𝟙 X) (e'' : (s ≫ h) ≫ p = 𝟙 X) {U : X.Opens}
    (hU : IsAffineOpen U) {V : Y.Opens} (hVa : IsAffineOpen V) (hVU : V ≤ p ⁻¹ᵁ U) {V' : W.Opens}
    (hV : V' ≤ h ⁻¹ᵁ V) (hs : U ≤ s ⁻¹ᵁ V') (hs' : U ≤ (s ≫ h) ⁻¹ᵁ V)
    (y : Γ((pullback p).obj E, V)) :
    valueAtSection E e' hs (pullbackAlong E h e hV y) = valueAtSection E e'' hs' y := by
  refine eq_of_pullbackSection E hU hVa hVU (((s ≫ h).appLE V U hs').hom)
    (f := (valueAtSection E e' hs).comp (pullbackAlong E h e hV))
    (fun r y => ?_) (fun r y => ?_) (fun x => ?_) y
  · rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, pullbackAlong_smul, valueAtSection_smul,
      ← Scheme.Hom.appLE_comp_appLE s h V V' U hV hs]
    rfl
  · exact valueAtSection_smul _ _ _ _ _
  · rw [AddMonoidHom.comp_apply, pullbackAlong_pullbackSection E h e hV hVU
      (le_preimage_comp e hV hVU), valueAtSection_pullbackSection E e' hs _ le_rfl,
      valueAtSection_pullbackSection E e'' hs' _ le_rfl]

/-! ### The map given by a section -/

section Cocycle

variable {σ π : Y ⟶ X} (φ : (pullback σ).obj E ⟶ (pullback π).obj E) {a b c : Z ⟶ Y}
  {U : X.Opens} {V : Y.Opens} {V' : Z.Opens}

/-- The semilinear map on the sections of `E` given by a section of `π`. -/
def sectionAction {s : X ⟶ Y} (e : s ≫ π = 𝟙 X) (hσ : V ≤ σ ⁻¹ᵁ U) (hs : U ≤ s ⁻¹ᵁ V) :
    Γ(E, U) →+ Γ(E, U) :=
  (valueAtSection E e hs).comp ((pullbackSectionHom σ E hσ).followedBy (φ.app V))

theorem sectionAction_apply {s : X ⟶ Y} (e : s ≫ π = 𝟙 X) (hσ : V ≤ σ ⁻¹ᵁ U) (hs : U ≤ s ⁻¹ᵁ V)
    (m : Γ(E, U)) :
    sectionAction φ e hσ hs m = valueAtSection E e hs (φ.app V (pullbackSectionHom σ E hσ m)) := by
  rw [sectionAction, AddMonoidHom.comp_apply, AddMonoidHom.followedBy_apply]

theorem sectionAction_smul {s : X ⟶ Y} (e : s ≫ π = 𝟙 X) (hσ : V ≤ σ ⁻¹ᵁ U) (hs : U ≤ s ⁻¹ᵁ V)
    (h : U ≤ (s ≫ σ) ⁻¹ᵁ U) (r : Γ(X, U)) (m : Γ(E, U)) :
    sectionAction φ e hσ hs (r • m) = (s ≫ σ).appLE U U h r • sectionAction φ e hσ hs m := by
  rw [sectionAction_apply, sectionAction_apply, pullbackSection_smul, Hom.app_smul,
    valueAtSection_smul, ← Scheme.Hom.appLE_comp_appLE s σ U V U hσ hs]
  rfl

/-- The map depends on the section only. -/
theorem sectionAction_congr {s s' : X ⟶ Y} (h : s = s') (e : s ≫ π = 𝟙 X) (e' : s' ≫ π = 𝟙 X)
    (hσ : V ≤ σ ⁻¹ᵁ U) (hs : U ≤ s ⁻¹ᵁ V) (hs' : U ≤ s' ⁻¹ᵁ V) :
    sectionAction φ e hσ hs = sectionAction φ e' hσ hs' := by
  subst h
  rfl

variable [E.IsQuasicoherent] {p : Z ⟶ X} {s : X ⟶ Z} (e : s ≫ p = 𝟙 X) (hs : U ≤ s ⁻¹ᵁ V')
  (hU : IsAffineOpen U) (hV : IsAffineOpen V)

include hU hV in
/-- The value of the left-hand side of the cocycle law. -/
theorem valueAtSection_cocycleLeft (ea : a ≫ π = p) (e' : (s ≫ a) ≫ π = 𝟙 X) (ha : V' ≤ a ⁻¹ᵁ V)
    (hσ : V ≤ σ ⁻¹ᵁ U) (hπ : V ≤ π ⁻¹ᵁ U) (hsa : U ≤ (s ≫ a) ⁻¹ᵁ V) (haσ : V' ≤ (a ≫ σ) ⁻¹ᵁ U)
    (m : Γ(E, U)) :
    valueAtSection E e hs ((congrHom E ea).app V'
        ((pullbackHomComp a φ).app V' (pullbackSectionHom (a ≫ σ) E haσ m))) =
      sectionAction φ e' hσ hsa m := by
  rw [pullbackHomComp_pullbackSection a φ ea ha hσ haσ m,
    valueAtSection_pullbackAlong E ea e e' hU hV hπ ha hs hsa, sectionAction_apply]

include hU hV in
/-- The value of the right-hand side of the cocycle law. -/
theorem valueAtSection_cocycleRight (h₁ : a ≫ σ = b ≫ σ) (h₂ : b ≫ π = c ≫ σ) (h₃ : c ≫ π = p)
    (hb : V' ≤ b ⁻¹ᵁ V) (hc : V' ≤ c ⁻¹ᵁ V) (hσ : V ≤ σ ⁻¹ᵁ U) (hπ : V ≤ π ⁻¹ᵁ U) {s₁ : X ⟶ Y}
    (e₁ : s₁ ≫ π = 𝟙 X) (hs₁ : U ≤ s₁ ⁻¹ᵁ V) (e' : (s ≫ c) ≫ π = 𝟙 X)
    (hsb : s ≫ b = ((s ≫ c) ≫ σ) ≫ s₁) (hsc : U ≤ (s ≫ c) ⁻¹ᵁ V) (haσ : V' ≤ (a ≫ σ) ⁻¹ᵁ U)
    (m : Γ(E, U)) :
    valueAtSection E e hs ((congrHom E h₁ ≫ pullbackHomComp b φ ≫ congrHom E h₂ ≫
        pullbackHomComp c φ ≫ congrHom E h₃).app V' (pullbackSectionHom (a ≫ σ) E haσ m)) =
      sectionAction φ e' hσ hsc (sectionAction φ e₁ hσ hs₁ m) := by
  have hbσ : V' ≤ (b ≫ σ) ⁻¹ᵁ U := le_preimage_comp rfl hb hσ
  have hcσ : V' ≤ (c ≫ σ) ⁻¹ᵁ U := le_preimage_comp rfl hc hσ
  rw [comp_app_value, comp_app_value, comp_app_value, comp_app_value,
    congrHom_pullbackSection E h₁ haσ hbσ, pullbackHomComp_pullbackSection b φ h₂ hb hσ hbσ m,
    sectionAction_apply φ e₁]
  have key := eq_of_pullbackSection E hU hV hπ
    ((s ≫ b).appLE V U (le_preimage_comp rfl hs hb)).hom
    (f := (valueAtSection E e hs).comp (((pullbackAlong E b h₂ hb).followedBy
      ((pullbackHomComp c φ).app V')).followedBy ((congrHom E h₃).app V')))
    (g := (sectionAction φ e' hσ hsc).comp (valueAtSection E e₁ hs₁))
    (fun r y => ?_) (fun r y => ?_) (fun x => ?_) (φ.app V (pullbackSectionHom σ E hσ m))
  · rwa [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, AddMonoidHom.followedBy_apply,
      AddMonoidHom.followedBy_apply] at key
  · rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, AddMonoidHom.followedBy_apply,
      AddMonoidHom.followedBy_apply, AddMonoidHom.followedBy_apply, AddMonoidHom.followedBy_apply,
      pullbackAlong_smul, Hom.app_smul, Hom.app_smul, valueAtSection_smul,
      ← Scheme.Hom.appLE_comp_appLE s b V V' U hb hs]
    rfl
  · have hsσ : U ≤ ((s ≫ c) ≫ σ) ⁻¹ᵁ U := le_preimage_comp rfl hsc hσ
    rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, valueAtSection_smul,
      sectionAction_smul φ e' hσ hsc hsσ]
    congr 1
    have h : (s ≫ b).appLE V U (le_preimage_comp rfl hs hb) =
        (((s ≫ c) ≫ σ) ≫ s₁).appLE V U (le_preimage_comp hsb hs hb) := by
      simp only [hsb]
    rw [h, ← Scheme.Hom.appLE_comp_appLE ((s ≫ c) ≫ σ) s₁ V U U hs₁ hsσ]
    rfl
  · rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, AddMonoidHom.followedBy_apply,
      AddMonoidHom.followedBy_apply, pullbackAlong_pullbackSection E b h₂ hb hπ hcσ,
      pullbackHomComp_pullbackSection c φ h₃ hc hσ hcσ x,
      valueAtSection_pullbackAlong E h₃ e e' hU hV hπ hc hs hsc,
      valueAtSection_pullbackSection E e₁ hs₁ hπ le_rfl, res_self, sectionAction_apply]

end Cocycle

end AlgebraicGeometry.Scheme.Modules
