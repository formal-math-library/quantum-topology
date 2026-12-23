import Canon.AlgebraicGeometry.GIT.Stability
import Canon.Lemmas.AlgebraicGeometry.PointwiseEquivariance.CocycleValue
import Canon.Lemmas.FurtherNotions.QuasicoherentCharts.Pullback

/-!
# The cocycle law at points

Let `σ` be an action of a group scheme on a scheme `X`. A morphism `σ^* E ⟶ π^* E` satisfies the
cocycle law of an equivariant structure if and only if the maps that it gives at the points of the
group satisfy the group law.

## Main results

* `AlgebraicGeometry.Scheme.Modules.CocycleLaw`: the cocycle law.
* `AlgebraicGeometry.Scheme.Modules.CocycleLaw.sectionAction_mul`,
  `AlgebraicGeometry.Scheme.Modules.CocycleLaw.of_valueAtSection`: the law at points.
-/

universe u

open CategoryTheory Limits

noncomputable section

namespace AlgebraicGeometry.Scheme.Modules

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Sections over `G × U` with the same values at enough points of `G` are equal. -/
theorem eq_of_valueAtSection {X Y : Scheme.{u}} {E : X.Modules} [E.IsQuasicoherent]
    {S G : Scheme.{u}} {q : Y ⟶ G} {p : Y ⟶ X} {a : G ⟶ S} {b : X ⟶ S} (H : IsPullback q p a b)
    [IsAffine S] [IsAffine G] (hS : IsField Γ(S, ⊤)) {I : Type*} {t : I → (S ⟶ G)}
    (ht : ∀ f, (∀ i, (t i).appTop f = 0) → f = 0) {s : I → (X ⟶ Y)} (hp : ∀ i, s i ≫ p = 𝟙 X)
    (hq : ∀ i, s i ≫ q = b ≫ t i) {U : X.Opens} (hU : IsAffineOpen U) {V : Y.Opens}
    (hV : V = p ⁻¹ᵁ U) (hs : ∀ i, U ≤ s i ⁻¹ᵁ V) {y y' : Γ((pullback p).obj E, V)}
    (hy : ∀ i, valueAtSection E (hp i) (hs i) y = valueAtSection E (hp i) (hs i) y') : y = y' :=
  sub_eq_zero.1 (eq_zero_of_valueAtSection E H hS ht hp hq hU hV hs fun i =>
    ((valueAtSection E (hp i) (hs i)).map_sub y y').trans (sub_eq_zero.2 (hy i)))

variable {X Y Z : Scheme.{u}} {E : X.Modules} {σ π : Y ⟶ X} {a b c : Z ⟶ Y}

/-- The cocycle law for a morphism `φ : σ^* E ⟶ π^* E`, along the three maps `a`, `b` and `c` that
send a point `(g, h, x)` to `(g h, x)`, `(g, h x)` and `(h, x)`. -/
def CocycleLaw (h₁ : a ≫ σ = b ≫ σ) (h₂ : b ≫ π = c ≫ σ) (h₃ : c ≫ π = a ≫ π)
    (φ : (pullback σ).obj E ⟶ (pullback π).obj E) : Prop :=
  pullbackHomComp a φ = congrHom E h₁ ≫ pullbackHomComp b φ ≫ congrHom E h₂ ≫
    pullbackHomComp c φ ≫ congrHom E h₃

theorem pullbackIsoComp_hom (φ : (pullback σ).obj E ≅ (pullback π).obj E) :
    (pullbackIsoComp a φ).hom = pullbackHomComp a φ.hom :=
  rfl

theorem pullbackCongr_app_hom {f g : Y ⟶ X} (e : f = g) :
    ((pullbackCongr e).app E).hom = congrHom E e := by
  subst e
  rfl

variable {h₁ : a ≫ σ = b ≫ σ} {h₂ : b ≫ π = c ≫ σ} {h₃ : c ≫ π = a ≫ π}

theorem CocycleLaw.eq {φ : (pullback σ).obj E ⟶ (pullback π).obj E} (h : CocycleLaw h₁ h₂ h₃ φ) :
    pullbackHomComp a φ = congrHom E h₁ ≫ pullbackHomComp b φ ≫ congrHom E h₂ ≫
      pullbackHomComp c φ ≫ congrHom E h₃ :=
  h

variable (h₁ h₂ h₃) in
/-- The cocycle law for an isomorphism. -/
theorem cocycleLaw_hom_iff (φ : (pullback σ).obj E ≅ (pullback π).obj E) :
    CocycleLaw h₁ h₂ h₃ φ.hom ↔ pullbackIsoComp a φ = (pullbackCongr h₁).app E ≪≫
      pullbackIsoComp b φ ≪≫ (pullbackCongr h₂).app E ≪≫ pullbackIsoComp c φ ≪≫
        (pullbackCongr h₃).app E := by
  rw [Iso.ext_iff, Iso.trans_hom, Iso.trans_hom, Iso.trans_hom, Iso.trans_hom, pullbackIsoComp_hom,
    pullbackIsoComp_hom, pullbackIsoComp_hom, pullbackCongr_app_hom, pullbackCongr_app_hom,
    pullbackCongr_app_hom, CocycleLaw]

variable [E.IsQuasicoherent] {φ : (pullback σ).obj E ⟶ (pullback π).obj E}

/-- The values of the left-hand side of the cocycle law. -/
theorem valueAtSection_pullbackHomComp {U : X.Opens} {V : Y.Opens} {V' : Z.Opens}
    (hU : IsAffineOpen U) (hV : IsAffineOpen V) (hσ : V ≤ σ ⁻¹ᵁ U) (hπ : V ≤ π ⁻¹ᵁ U)
    (ha : V' ≤ a ⁻¹ᵁ V) {s : X ⟶ Z} (hs : s ≫ a ≫ π = 𝟙 X) (hsV : U ≤ s ⁻¹ᵁ V') {r : X ⟶ Y}
    (hr : r ≫ π = 𝟙 X) (hrV : U ≤ r ⁻¹ᵁ V) (hsa : s ≫ a = r) (haσ : V' ≤ (a ≫ σ) ⁻¹ᵁ U)
    (m : Γ(E, U)) :
    valueAtSection E hs hsV ((pullbackHomComp a φ).app V' (pullbackSectionHom (a ≫ σ) E haσ m)) =
      sectionAction φ hr hσ hrV m := by
  subst hsa
  rw [← valueAtSection_cocycleLeft φ hs hsV hU hV rfl hr ha hσ hπ hrV haσ m, congrHom_rfl_apply]

/-- The values of the right-hand side of the cocycle law. -/
theorem valueAtSection_cocycle {U : X.Opens} {V : Y.Opens} {V' : Z.Opens} (hU : IsAffineOpen U)
    (hV : IsAffineOpen V) (hσ : V ≤ σ ⁻¹ᵁ U) (hπ : V ≤ π ⁻¹ᵁ U) (hb : V' ≤ b ⁻¹ᵁ V)
    (hc : V' ≤ c ⁻¹ᵁ V) {s : X ⟶ Z} (hs : s ≫ a ≫ π = 𝟙 X) (hsV : U ≤ s ⁻¹ᵁ V') {r t : X ⟶ Y}
    (hr : r ≫ π = 𝟙 X) (hrV : U ≤ r ⁻¹ᵁ V) (ht : t ≫ π = 𝟙 X) (htV : U ≤ t ⁻¹ᵁ V)
    (hsc : s ≫ c = t) (hsb : s ≫ b = (t ≫ σ) ≫ r) (haσ : V' ≤ (a ≫ σ) ⁻¹ᵁ U) (m : Γ(E, U)) :
    valueAtSection E hs hsV ((congrHom E h₁ ≫ pullbackHomComp b φ ≫ congrHom E h₂ ≫
        pullbackHomComp c φ ≫ congrHom E h₃).app V' (pullbackSectionHom (a ≫ σ) E haσ m)) =
      sectionAction φ ht hσ htV (sectionAction φ hr hσ hrV m) := by
  subst hsc
  exact valueAtSection_cocycleRight φ hs hsV hU hV h₁ h₂ h₃ hb hc hσ hπ hr hrV ht hsb htV haσ m

/-- The cocycle law turns products into composites. -/
theorem CocycleLaw.sectionAction_mul (h : CocycleLaw h₁ h₂ h₃ φ) {U : X.Opens} {V : Y.Opens}
    {V' : Z.Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen V) (hσ : V ≤ σ ⁻¹ᵁ U)
    (hπ : V ≤ π ⁻¹ᵁ U) (ha : V' ≤ a ⁻¹ᵁ V) (hb : V' ≤ b ⁻¹ᵁ V) (hc : V' ≤ c ⁻¹ᵁ V) {s : X ⟶ Z}
    (hs : s ≫ a ≫ π = 𝟙 X) (hsV : U ≤ s ⁻¹ᵁ V') {r t rt : X ⟶ Y} (hr : r ≫ π = 𝟙 X)
    (hrV : U ≤ r ⁻¹ᵁ V) (ht : t ≫ π = 𝟙 X) (htV : U ≤ t ⁻¹ᵁ V) (hrt : rt ≫ π = 𝟙 X)
    (hrtV : U ≤ rt ⁻¹ᵁ V) (hsa : s ≫ a = rt) (hsc : s ≫ c = t) (hsb : s ≫ b = (t ≫ σ) ≫ r)
    (m : Γ(E, U)) :
    sectionAction φ hrt hσ hrtV m = sectionAction φ ht hσ htV (sectionAction φ hr hσ hrV m) := by
  have haσ : V' ≤ (a ≫ σ) ⁻¹ᵁ U := le_preimage_comp rfl ha hσ
  rw [← valueAtSection_pullbackHomComp hU hV hσ hπ ha hs hsV hrt hrtV hsa haσ, h.eq,
    valueAtSection_cocycle hU hV hσ hπ hb hc hs hsV hr hrV ht htV hsc hsb haσ]

/-- **The cocycle law can be checked at points.** -/
theorem CocycleLaw.of_valueAtSection {κ : Type u} {U : κ → X.Opens} {V' : κ → Z.Opens}
    (hU : ∀ k, IsAffineOpen (U k)) (hcov : ∀ x, ∃ k, x ∈ U k)
    (haσ : ∀ k, V' k = (a ≫ σ) ⁻¹ᵁ U k) (haπ : ∀ k, V' k = (a ≫ π) ⁻¹ᵁ U k) {S H : Scheme.{u}}
    {q : Z ⟶ H} {α : H ⟶ S} {β : X ⟶ S} (hH : IsPullback q (a ≫ π) α β) [IsAffine S] [IsAffine H]
    (hS : IsField Γ(S, ⊤)) {I : Type*} {x : I → (S ⟶ H)}
    (hx : ∀ f, (∀ i, (x i).appTop f = 0) → f = 0) {s : I → (X ⟶ Z)}
    (hs : ∀ i, s i ≫ a ≫ π = 𝟙 X) (hsx : ∀ i, s i ≫ q = β ≫ x i) (hsV : ∀ k i, U k ≤ s i ⁻¹ᵁ V' k)
    (h : ∀ k i m, valueAtSection E (hs i) (hsV k i)
        ((pullbackHomComp a φ).app (V' k) (pullbackSectionHom (a ≫ σ) E (haσ k).le m)) =
      valueAtSection E (hs i) (hsV k i) ((congrHom E h₁ ≫ pullbackHomComp b φ ≫ congrHom E h₂ ≫
        pullbackHomComp c φ ≫ congrHom E h₃).app (V' k)
          (pullbackSectionHom (a ≫ σ) E (haσ k).le m))) :
    CocycleLaw h₁ h₂ h₃ φ :=
  QuasicoherentCharts.pullback_hom_ext (a ≫ σ) hU hcov haσ fun k m =>
    eq_of_valueAtSection hH hS hx hs hsx (hU k) (haπ k) (hsV k) fun i => h k i m

end AlgebraicGeometry.Scheme.Modules
