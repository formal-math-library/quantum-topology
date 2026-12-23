import Canon.Lemmas.ClassicalLanglands.Coherent.Approximation.ModuleModel
import Canon.Lemmas.ClassicalLanglands.DetCohomology.Sheaf.PullbackComp
import Canon.Lemmas.ClassicalLanglands.Picard.Descent.ModuleDescent
import Canon.Lemmas.ClassicalLanglands.SquareRoot.PullbackComparisons

/-!
# Inverse images around a commutative square

For a commutative square of schemes with sides `i : Z → Y`, `i' : Z' → Y'`, `q : Z' → Z` and
`p : Y' → Y`, a map `p^* E → E'` gives a map `q^* i^* E → i'^* E'`, and a map `q^* N → N'` gives a
map `p^* i_* N → i'_* N'`.

## Main definitions

* `AlgebraicGeometry.Scheme.Modules.squareMap`.
* `AlgebraicGeometry.Scheme.Modules.pushSquareMap`.

## Main statements

* `AlgebraicGeometry.Scheme.Modules.homEquiv_comp_pushSquareMap`: the two maps are compatible with
  maps `E → i_* N` and `E' → i'_* N'`.
* `AlgebraicGeometry.Scheme.Modules.isPullbackComp_squareMap`: the maps of squares compose.
-/

noncomputable section

universe u

open CategoryTheory

namespace AlgebraicGeometry.Scheme.Modules

/-- The two ways to write a pulled back section. -/
theorem pullbackSec_eq {Y Z : Scheme.{u}} (g : Y ⟶ Z) (M : Z.Modules) (U : Z.Opens) (x : Γ(M, U)) :
    pullbackSec g M U x = pullbackSectionHom g M (le_refl (g ⁻¹ᵁ U)) x :=
  unit_app_eq_pullbackSection g M U x

variable {Z Z' Y Y' : Scheme.{u}} {i : Z ⟶ Y} {i' : Z' ⟶ Y'} {q : Z' ⟶ Z} {p : Y' ⟶ Y}
  (w : q ≫ i = i' ≫ p) {E : Y.Modules} {E' : Y'.Modules} (u : (pullback p).obj E ⟶ E')
  {N : Z.Modules} {N' : Z'.Modules} (κ : (pullback q).obj N ⟶ N')

/-- A map out of an inverse image along the right side of a square gives a map out of the inverse
image along the left side. -/
def squareMap : (pullback q).obj ((pullback i).obj E) ⟶ (pullback i').obj E' :=
  (pullbackCompCongrIso w E).hom ≫ (pullbackCompCongrIso rfl E).inv ≫ (pullback i').map u

/-- The values of `squareMap` on sections pulled back twice. -/
theorem squareMap_app {U : Y.Opens} {V : Z.Opens} {U' : Y'.Opens} {V' : Z'.Opens}
    (h₁ : V ≤ i ⁻¹ᵁ U) (h₂ : V' ≤ q ⁻¹ᵁ V) (h₃ : U' ≤ p ⁻¹ᵁ U) (h₄ : V' ≤ i' ⁻¹ᵁ U')
    (x : Γ(E, U)) :
    (squareMap w u).app V' (pullbackSectionHom q _ h₂ (pullbackSectionHom i E h₁ x)) =
      pullbackSectionHom i' E' h₄ (u.app U' (pullbackSectionHom p E h₃ x)) := by
  have h : V' ≤ (i' ≫ p) ⁻¹ᵁ U := h₄.trans (i'.preimage_mono h₃)
  rw [squareMap, comp_app_apply, comp_app_apply,
    pullbackCompCongr_app_pullbackSection w E h₁ h₂ h x,
    pullbackCompCongrIso_inv_app rfl E h₃ h₄ h x, pullbackSection_naturality]

theorem isIso_squareMap [IsIso u] : IsIso (squareMap w u) := by
  rw [squareMap]
  infer_instance

/-- A map out of an inverse image along the left side of a square gives a map out of the inverse
image along the right side of a direct image. -/
def pushSquareMap (w' : i' ≫ p = q ≫ i) :
    (pullback p).obj ((pushforward i).obj N) ⟶ (pushforward i').obj N' :=
  (pullbackPushforwardAdjunction i').homEquiv _ _
    (squareMap w' (((pullbackPushforwardAdjunction i).homEquiv _ N).symm (𝟙 _)) ≫ κ)

/-- The values on sections of a map that corresponds to a map out of an inverse image. -/
theorem res_homEquiv_app {M : Y'.Modules} (f : (pullback i').obj M ⟶ N') {U' : Y'.Opens}
    {V' : Z'.Opens} (h : V' ≤ i' ⁻¹ᵁ U') (m : Γ(M, U')) :
    N'.res h (((pullbackPushforwardAdjunction i').homEquiv _ _ f).app U' m) =
      f.app V' (pullbackSectionHom i' M h m) := by
  rw [Adjunction.homEquiv_unit, comp_app_apply]
  exact res_app f h _

/-- The values of `pushSquareMap` on pulled back sections. -/
theorem res_pushSquareMap_app (w' : i' ≫ p = q ≫ i) {U : Y.Opens} {U' : Y'.Opens} {V' : Z'.Opens}
    (h : U' ≤ p ⁻¹ᵁ U) (h₁ : V' ≤ i' ⁻¹ᵁ U') (h₂ : V' ≤ q ⁻¹ᵁ (i ⁻¹ᵁ U))
    (n : Γ((pushforward i).obj N, U)) :
    N'.res h₁ ((pushSquareMap κ w').app U' (pullbackSectionHom p _ h n)) =
      κ.app V' (pullbackSectionHom q N h₂ n) := by
  rw [pushSquareMap, res_homEquiv_app, comp_app_apply]
  refine congrArg (κ.app V') ((squareMap_app w' _ h h₁ (le_refl (i ⁻¹ᵁ U)) h₂ n).trans ?_)
  rw [homEquiv_symm_app_pullbackSection]
  exact congrArg (pullbackSectionHom q N h₂) (res_self n)

/-- The maps of inverse and direct images around a square are compatible with maps to direct images
that correspond to one another. -/
theorem homEquiv_comp_pushSquareMap (w' : i' ≫ p = q ≫ i) {β : (pullback i).obj E ⟶ N}
    {β' : (pullback i').obj E' ⟶ N'} (h : (pullback q).map β ≫ κ = squareMap w u ≫ β') :
    (pullback p).map ((pullbackPushforwardAdjunction i).homEquiv _ _ β) ≫ pushSquareMap κ w' =
      u ≫ (pullbackPushforwardAdjunction i').homEquiv _ _ β' := by
  refine ((pullbackPushforwardAdjunction i').homEquiv_naturality_left _ _).symm.trans
    (Eq.trans ?_ ((pullbackPushforwardAdjunction i').homEquiv_naturality_left u β'))
  refine congrArg ((pullbackPushforwardAdjunction i').homEquiv _ _)
    (pullback_pullback_hom_ext_of_le (W₀ := ⊤) le_top fun {U} _ {V'} hV x => ?_)
  have h₂ : V' ≤ q ⁻¹ᵁ (i ⁻¹ᵁ U) := by
    rwa [← Scheme.Hom.comp_preimage, w, Scheme.Hom.comp_preimage]
  rw [comp_app_apply, comp_app_apply, comp_app_apply, pullbackSection_naturality,
    pullbackSection_naturality, pullbackSection_naturality,
    squareMap_app w' _ _ hV (le_refl (i ⁻¹ᵁ U)) h₂, homEquiv_symm_app_pullbackSection,
    ← squareMap_app w u (le_refl (i ⁻¹ᵁ U)) h₂ _ hV, ← comp_app_apply (squareMap w u),
    ← h, comp_app_apply, pullbackSection_naturality]
  refine congrArg (fun y => κ.app V' (pullbackSectionHom q N h₂ y)) ?_
  exact res_homEquiv_app β le_rfl x

/-- Maps that compose on pulled back sections. -/
theorem IsPullbackComp.app_pullbackSection {W X X₁ : Scheme.{u}} {g : W ⟶ X} {g' : X ⟶ X₁}
    {g'' : W ⟶ X₁} {e : g ≫ g' = g''} {M : X₁.Modules} {M' : X.Modules} {M'' : W.Modules}
    {a' : (pullback g').obj M ⟶ M'} {a : (pullback g).obj M' ⟶ M''}
    {a'' : (pullback g'').obj M ⟶ M''} (h : IsPullbackComp g g' e a' a a'') {U : X₁.Opens}
    {V : X.Opens} {V' : W.Opens} (h₁ : V ≤ g' ⁻¹ᵁ U) (h₂ : V' ≤ g ⁻¹ᵁ V) (h₃ : V' ≤ g'' ⁻¹ᵁ U)
    (x : Γ(M, U)) :
    a.app V' (pullbackSectionHom g M' h₂ (a'.app V (pullbackSectionHom g' M h₁ x))) =
      a''.app V' (pullbackSectionHom g'' M h₃ x) := by
  rw [← pullbackSection_naturality, ← comp_app_apply, h, comp_app_apply,
    pullbackCompCongr_app_pullbackSection e M h₁ h₂ h₃ x]

/-- Maps out of three inverse images in turn agree if they agree on sections pulled back three times
to smaller opens. -/
theorem pullback₃_hom_ext_of_le {W X X₁ X₂ : Scheme.{u}} {g₁ : W ⟶ X} {g₂ : X ⟶ X₁} {g₃ : X₁ ⟶ X₂}
    {M : X₂.Modules} {N : W.Modules}
    {φ ψ : (pullback g₁).obj ((pullback g₂).obj ((pullback g₃).obj M)) ⟶ N}
    (h : ∀ {U : X₂.Opens} (x : Γ(M, U)) {V₁ : X₁.Opens} {V₂ : X.Opens} {V₃ : W.Opens}
      (h₁ : V₁ ≤ g₃ ⁻¹ᵁ U) (h₂ : V₂ ≤ g₂ ⁻¹ᵁ V₁) (h₃ : V₃ ≤ g₁ ⁻¹ᵁ V₂),
      φ.app V₃ (pullbackSectionHom g₁ _ h₃
          (pullbackSectionHom g₂ _ h₂ (pullbackSectionHom g₃ M h₁ x))) =
        ψ.app V₃ (pullbackSectionHom g₁ _ h₃
          (pullbackSectionHom g₂ _ h₂ (pullbackSectionHom g₃ M h₁ x)))) : φ = ψ := by
  refine pullback₃_hom_ext g₁ g₂ g₃ fun U x => ?_
  rw [pullbackSec_eq, pullbackSec_eq, pullbackSec_eq]
  exact h x le_rfl le_rfl le_rfl

/-- The maps of squares that lie beside one another compose. -/
theorem isPullbackComp_squareMap {Z'' Y'' : Scheme.{u}} {i'' : Z'' ⟶ Y''} {q' : Z'' ⟶ Z'}
    {p' : Y'' ⟶ Y'} {q'' : Z'' ⟶ Z} {p'' : Y'' ⟶ Y} (w' : q' ≫ i' = i'' ≫ p')
    (w'' : q'' ≫ i = i'' ≫ p'') (e : q' ≫ q = q'') {ep : p' ≫ p = p''} {E'' : Y''.Modules}
    {u' : (pullback p').obj E' ⟶ E''} {u'' : (pullback p'').obj E ⟶ E''}
    (h : IsPullbackComp p' p ep u u' u'') :
    IsPullbackComp q' q e (squareMap w u) (squareMap w' u') (squareMap w'' u'') := by
  refine pullback₃_hom_ext_of_le fun {U} x {V₁} {V₂} {V₃} h₁ h₂ h₃ => ?_
  have h₄ : V₂ ≤ i' ⁻¹ᵁ (p ⁻¹ᵁ U) := by
    refine (h₂.trans (q.preimage_mono h₁)).trans_eq ?_
    rw [← Scheme.Hom.comp_preimage, w, Scheme.Hom.comp_preimage]
  have h₅ : V₃ ≤ i'' ⁻¹ᵁ (p' ⁻¹ᵁ (p ⁻¹ᵁ U)) := by
    refine (h₃.trans (q'.preimage_mono h₄)).trans_eq ?_
    rw [← Scheme.Hom.comp_preimage, w', Scheme.Hom.comp_preimage]
  have h₆ : V₃ ≤ q'' ⁻¹ᵁ V₁ := by
    rw [← e, Scheme.Hom.comp_preimage]
    exact h₃.trans (q'.preimage_mono h₂)
  have h₇ : p' ⁻¹ᵁ (p ⁻¹ᵁ U) ≤ p'' ⁻¹ᵁ U := by rw [← ep, Scheme.Hom.comp_preimage]
  rw [comp_app_apply, comp_app_apply, pullbackSection_naturality,
    squareMap_app w u h₁ h₂ le_rfl h₄, squareMap_app w' u' h₄ h₃ le_rfl h₅,
    pullbackCompCongr_app_pullbackSection e _ h₂ h₃ h₆,
    squareMap_app w'' u'' h₁ h₆ h₇ h₅, h.app_pullbackSection le_rfl le_rfl h₇]

end AlgebraicGeometry.Scheme.Modules
