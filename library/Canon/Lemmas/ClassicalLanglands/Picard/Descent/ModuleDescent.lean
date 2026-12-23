import Canon.Lemmas.ClassicalLanglands.Picard.Descent.PullbackGlue

/-!
# Descent data of invertible modules

Let `F` be a functor to schemes and `f i : X i ⟶ S` maps that `F` takes to open immersions covering
`F S`. Invertible modules on the `F (X i)` with compatible maps between their inverse images on all
objects over two of the `X i` come from an invertible module on `F S`.

## Main results

* `AlgebraicGeometry.Scheme.Modules.exists_hom_descended`: morphisms descend.
* `AlgebraicGeometry.Scheme.Modules.DescentMaps.exists_descended`: invertible modules descend.
-/

universe w v t u

open CategoryTheory Limits TopologicalSpace Opposite

noncomputable section

namespace AlgebraicGeometry.Scheme.Modules

section Scheme

variable {X Y Z : Scheme.{u}}

theorem comp_app_apply {L M N : X.Modules} (φ : L ⟶ M) (ψ : M ⟶ N) (U : X.Opens) (x : Γ(L, U)) :
    (φ ≫ ψ).app U x = ψ.app U (φ.app U x) :=
  rfl

theorem inv_app_hom_app {L M : X.Modules} (e : L ≅ M) (U : X.Opens) (x : Γ(L, U)) :
    e.inv.app U (e.hom.app U x) = x := by
  rw [← comp_app_apply, e.hom_inv_id]
  rfl

theorem hom_app_inv_app {L M : X.Modules} (e : L ≅ M) (U : X.Opens) (x : Γ(M, U)) :
    e.hom.app U (e.inv.app U x) = x :=
  inv_app_hom_app e.symm U x

/-- A section pulled back along a composite, under the comparison with two inverse images in
turn. -/
theorem pullbackCompCongrIso_inv_app {g₁ : X ⟶ Y} {g₂ : Y ⟶ Z} {g₃ : X ⟶ Z} (e : g₁ ≫ g₂ = g₃)
    (M : Z.Modules) {U : Z.Opens} {V : Y.Opens} {V' : X.Opens} (h₂ : V ≤ g₂ ⁻¹ᵁ U)
    (h₁ : V' ≤ g₁ ⁻¹ᵁ V) (h₃ : V' ≤ g₃ ⁻¹ᵁ U) (x : Γ(M, U)) :
    (pullbackCompCongrIso e M).inv.app V' (pullbackSectionHom g₃ M h₃ x) =
      pullbackSectionHom g₁ _ h₁ (pullbackSectionHom g₂ M h₂ x) := by
  rw [← pullbackCompCongr_app_pullbackSection e M h₂ h₁ h₃ x, inv_app_hom_app]

/-- The inverse image of a map between inverse images takes pulled back values. -/
theorem app_pullHom {X' : Scheme.{u}} {g : X' ⟶ X} {a : X ⟶ Y} {b : X ⟶ Z} {a' : X' ⟶ Y}
    {b' : X' ⟶ Z} (ha : g ≫ a = a') (hb : g ≫ b = b') {L : Y.Modules} {M : Z.Modules}
    (φ : (pullback a).obj L ⟶ (pullback b).obj M) {U : Y.Opens} {U' : Z.Opens} {V : X.Opens}
    {V' : X'.Opens} (h₁ : V ≤ a ⁻¹ᵁ U) (h₂ : V ≤ b ⁻¹ᵁ U') (hV : V' ≤ g ⁻¹ᵁ V)
    (h₁' : V' ≤ a' ⁻¹ᵁ U) (h₂' : V' ≤ b' ⁻¹ᵁ U') {s : Γ(L, U)} {t : Γ(M, U')}
    (h : φ.app V (pullbackSectionHom a L h₁ s) = pullbackSectionHom b M h₂ t) :
    ((pullbackCompCongrIso ha L).inv ≫ (pullback g).map φ ≫ (pullbackCompCongrIso hb M).hom).app V'
        (pullbackSectionHom a' L h₁' s) = pullbackSectionHom b' M h₂' t := by
  rw [comp_app_apply, comp_app_apply, pullbackCompCongrIso_inv_app ha L h₁ hV h₁' s,
    pullbackSection_naturality φ hV, h, pullbackCompCongr_app_pullbackSection hb M h₂ hV h₂' t]

/-- Pulling back sections of a direct image is semilinear. -/
theorem pullbackSectionHom_smul_pushforward {a : Y ⟶ Z} {g : Z ⟶ X} {k : Y ⟶ X} (e : a ≫ g = k)
    (M : Z.Modules) {W : X.Opens} {V : Y.Opens} (h : V ≤ a ⁻¹ᵁ g ⁻¹ᵁ W) (h' : V ≤ k ⁻¹ᵁ W)
    (r : Γ(X, W)) (s : Γ((pushforward g).obj M, W)) :
    pullbackSectionHom a M h (r • s : Γ((pushforward g).obj M, W)) =
      k.appLE W V h' r • pullbackSectionHom a M h s := by
  subst e
  rw [Scheme.Hom.comp_appLE]
  exact pullbackSection_smul M h (g.app W r) s

/-- Over an open covered by an open subscheme the sections are those of the inverse image. -/
theorem bijective_pullbackSectionHom_preimage {a : Y ⟶ Z} {g : Z ⟶ X} [IsOpenImmersion g]
    [IsOpenImmersion (a ≫ g)] (M : Z.Modules) {W : X.Opens} (hW : W ≤ (a ≫ g).opensRange) :
    Function.Bijective (pullbackSectionHom a M (le_refl (a ⁻¹ᵁ g ⁻¹ᵁ W))) := by
  have : IsOpenImmersion a := .of_comp a g
  refine bijective_pullbackSectionHom (fun z hz ↦ ?_) le_rfl le_rfl
  obtain ⟨y, hy⟩ := hW hz
  exact ⟨y, g.isOpenEmbedding.injective ((Scheme.Hom.comp_apply _ _ _).symm.trans hy)⟩

/-- Maps out of two inverse images in turn agree if they agree on sections pulled back twice from
opens in one through which the composite factors. -/
theorem pullback_pullback_hom_ext_of_le {g₁ : X ⟶ Y} {g₂ : Y ⟶ Z} {W₀ : Z.Opens}
    (h₀ : ⊤ ≤ g₁ ⁻¹ᵁ g₂ ⁻¹ᵁ W₀) {M : Z.Modules} {N : X.Modules}
    {φ ψ : (pullback g₁).obj ((pullback g₂).obj M) ⟶ N}
    (h : ∀ {W : Z.Opens} (_ : W ≤ W₀) {V : X.Opens} (hV : V ≤ g₁ ⁻¹ᵁ g₂ ⁻¹ᵁ W) (x : Γ(M, W)),
      φ.app V (pullbackSectionHom g₁ _ hV (pullbackSectionHom g₂ M (le_refl (g₂ ⁻¹ᵁ W)) x)) =
        ψ.app V (pullbackSectionHom g₁ _ hV (pullbackSectionHom g₂ M (le_refl (g₂ ⁻¹ᵁ W)) x))) :
    φ = ψ := by
  refine pullback_pullback_hom_ext g₁ g₂ fun U x ↦ ?_
  have hV : g₁ ⁻¹ᵁ g₂ ⁻¹ᵁ U ≤ g₁ ⁻¹ᵁ g₂ ⁻¹ᵁ (U ⊓ W₀) := fun y hy ↦ ⟨hy, h₀ trivial⟩
  have e : pullbackSec g₁ _ _ (pullbackSec g₂ M U x) = pullbackSectionHom g₁ _ hV
      (pullbackSectionHom g₂ M (le_refl (g₂ ⁻¹ᵁ (U ⊓ W₀))) (M.res inf_le_left x)) := by
    rw [pullbackSection_res, ← res_pullbackSection M le_rfl (g₂.preimage_mono inf_le_left),
      pullbackSection_res]
    exact (unit_app_eq_pullbackSection g₁ _ _ _).trans
      (congrArg _ (unit_app_eq_pullbackSection g₂ M U x))
  rw [e]
  exact h inf_le_right hV _

/-- Two maps out of the inverse images of a module compared on a section pulled back twice. -/
theorem map_comp_app_pullbackSectionHom {Y' : Scheme.{u}} {a : X ⟶ Y} {g : Y ⟶ Z} {b : X ⟶ Y'}
    {g' : Y' ⟶ Z} {k : X ⟶ Z} (ha : a ≫ g = k) (hb : b ≫ g' = k) {G : Z.Modules} {L : Y.Modules}
    {L' : Y'.Modules} (e : (pullback g).obj G ⟶ L) (e' : (pullback g').obj G ⟶ L')
    (φ : (pullback a).obj L ⟶ (pullback b).obj L') {W : Z.Opens} {V : X.Opens}
    (hV : V ≤ a ⁻¹ᵁ g ⁻¹ᵁ W) (hV' : V ≤ b ⁻¹ᵁ g' ⁻¹ᵁ W) (x : Γ(G, W))
    (h : φ.app V
        (pullbackSectionHom a L hV (e.app _ (pullbackSectionHom g G (le_refl (g ⁻¹ᵁ W)) x))) =
      pullbackSectionHom b L' hV' (e'.app _ (pullbackSectionHom g' G (le_refl (g' ⁻¹ᵁ W)) x))) :
    ((pullback a).map e ≫ φ).app V
        (pullbackSectionHom a _ hV (pullbackSectionHom g G (le_refl (g ⁻¹ᵁ W)) x)) =
      ((pullbackCompCongrIso ha G).hom ≫ (pullbackCompCongrIso hb G).inv ≫
        (pullback b).map e').app V
          (pullbackSectionHom a _ hV (pullbackSectionHom g G (le_refl (g ⁻¹ᵁ W)) x)) := by
  have hk : V ≤ k ⁻¹ᵁ W := by rwa [← ha]
  rw [comp_app_apply, comp_app_apply, comp_app_apply,
    pullbackCompCongr_app_pullbackSection ha G (le_refl (g ⁻¹ᵁ W)) hV hk x,
    pullbackCompCongrIso_inv_app hb G (le_refl (g' ⁻¹ᵁ W)) hV' hk x, pullbackSection_naturality,
    pullbackSection_naturality, h]

/-- Values of compatible maps between inverse images on pulled back sections agree. -/
theorem pullbackSectionHom_eq_of_comp_eq {Y' : Scheme.{u}} {a : X ⟶ Y} {g : Y ⟶ Z} {b : X ⟶ Y'}
    {g' : Y' ⟶ Z} {k : X ⟶ Z} (ha : a ≫ g = k) (hb : b ≫ g' = k) {M N : Z.Modules}
    {φ : (pullback g).obj M ⟶ (pullback g).obj N} {φ' : (pullback g').obj M ⟶ (pullback g').obj N}
    (h : (pullback a).map φ ≫ (pullbackCompCongrIso ha N).hom ≫ (pullbackCompCongrIso hb N).inv =
      (pullbackCompCongrIso ha M).hom ≫ (pullbackCompCongrIso hb M).inv ≫ (pullback b).map φ')
    {W : Z.Opens} {V : X.Opens} (hk : V ≤ k ⁻¹ᵁ W) {x : Γ(M, W)} {y z : Γ(N, W)}
    (hy : φ.app (g ⁻¹ᵁ W) (pullbackSectionHom g M (le_refl (g ⁻¹ᵁ W)) x) =
      pullbackSectionHom g N (le_refl (g ⁻¹ᵁ W)) y)
    (hz : φ'.app (g' ⁻¹ᵁ W) (pullbackSectionHom g' M (le_refl (g' ⁻¹ᵁ W)) x) =
      pullbackSectionHom g' N (le_refl (g' ⁻¹ᵁ W)) z) :
    pullbackSectionHom k N hk y = pullbackSectionHom k N hk z := by
  have hV : V ≤ a ⁻¹ᵁ g ⁻¹ᵁ W := by rwa [← Scheme.Hom.comp_preimage, ha]
  have hV' : V ≤ b ⁻¹ᵁ g' ⁻¹ᵁ W := by rwa [← Scheme.Hom.comp_preimage, hb]
  have h' : (pullback a).map φ ≫ (pullbackCompCongrIso ha N).hom =
      (pullbackCompCongrIso ha M).hom ≫ (pullbackCompCongrIso hb M).inv ≫ (pullback b).map φ' ≫
        (pullbackCompCongrIso hb N).hom := by
    rw [← cancel_mono (pullbackCompCongrIso hb N).inv]
    simpa only [Category.assoc, Iso.hom_inv_id, Category.comp_id] using h
  have e : ((pullback a).map φ ≫ (pullbackCompCongrIso ha N).hom).app V
      (pullbackSectionHom a _ hV (pullbackSectionHom g M (le_refl (g ⁻¹ᵁ W)) x)) =
        pullbackSectionHom k N hk y := by
    rw [comp_app_apply, pullbackSection_naturality, hy,
      pullbackCompCongr_app_pullbackSection ha N (le_refl (g ⁻¹ᵁ W)) hV hk y]
  rw [← e, h', comp_app_apply, comp_app_apply, comp_app_apply,
    pullbackCompCongr_app_pullbackSection ha M (le_refl (g ⁻¹ᵁ W)) hV hk x,
    pullbackCompCongrIso_inv_app hb M (le_refl (g' ⁻¹ᵁ W)) hV' hk x, pullbackSection_naturality, hz,
    pullbackCompCongr_app_pullbackSection hb N (le_refl (g' ⁻¹ᵁ W)) hV' hk z]

end Scheme

variable {C : Type w} [Category.{v} C] {F : C ⥤ Scheme.{u}} {S : C}

/-- The fibre product of two objects that `F` takes to open subschemes is taken to their
intersection. -/
theorem isOpenImmersion_map_fst_comp {Y₁ Y₂ : C} (q₁ : Y₁ ⟶ S) (q₂ : Y₂ ⟶ S) [HasPullback q₁ q₂]
    [PreservesLimit (cospan q₁ q₂) F] [IsOpenImmersion (F.map q₁)] [IsOpenImmersion (F.map q₂)]
    {W : (F.obj S).Opens} (h₁ : W ≤ (F.map q₁).opensRange) (h₂ : W ≤ (F.map q₂).opensRange) :
    ∃ _ : IsOpenImmersion (F.map (pullback.fst q₁ q₂ ≫ q₁)),
      W ≤ (F.map (pullback.fst q₁ q₂ ≫ q₁)).opensRange := by
  have hP := (IsPullback.of_hasPullback q₁ q₂).map F
  have e : F.map (pullback.fst q₁ q₂ ≫ q₁) =
      hP.isoPullback.hom ≫ pullback.fst (F.map q₁) (F.map q₂) ≫ F.map q₁ := by
    rw [F.map_comp, ← Category.assoc, hP.isoPullback_hom_fst]
  rw [e]
  refine ⟨inferInstance, fun x hx ↦ ?_⟩
  have hx' : x ∈ Set.range (pullback.fst (F.map q₁) (F.map q₂) ≫ F.map q₁) := by
    rw [IsOpenImmersion.range_pullback_to_base_of_left]
    exact ⟨h₁ hx, h₂ hx⟩
  obtain ⟨y, rfl⟩ := hx'
  obtain ⟨z, rfl⟩ := hP.isoPullback.hom.surjective y
  exact ⟨z, Scheme.Hom.comp_apply _ _ _⟩

variable {ι : Type t} {X : ι → C}

/-- **Morphisms descend**: compatible maps between the inverse images of two modules on the members
of a Zariski cover come from a map of modules. -/
theorem exists_hom_descended {f : ∀ i, X i ⟶ S} [HasPullbacks C]
    [PreservesLimitsOfShape WalkingCospan F] [∀ i, IsOpenImmersion (F.map (f i))]
    (hcov : ⨆ i, (F.map (f i)).opensRange = ⊤) {M N : (F.obj S).Modules}
    (φ : ∀ i, (pullback (F.map (f i))).obj M ⟶ (pullback (F.map (f i))).obj N)
    (h : ∀ {Y : C} {i j : ι} (a : Y ⟶ X i) (b : Y ⟶ X j) {k : F.obj Y ⟶ F.obj S}
      (ha : F.map a ≫ F.map (f i) = k) (hb : F.map b ≫ F.map (f j) = k), a ≫ f i = b ≫ f j →
        (pullback (F.map a)).map (φ i) ≫ (pullbackCompCongrIso ha N).hom ≫
            (pullbackCompCongrIso hb N).inv =
          (pullbackCompCongrIso ha M).hom ≫ (pullbackCompCongrIso hb M).inv ≫
            (pullback (F.map b)).map (φ j)) :
    ∃ ψ : M ⟶ N, ∀ i, (pullback (F.map (f i))).map ψ = φ i := by
  refine exists_hom_of_forall_pullback _ hcov φ fun i j W hi hj x y z hy hz ↦ ?_
  obtain ⟨_, hW⟩ := isOpenImmersion_map_fst_comp (F := F) (f i) (f j) hi hj
  refine (bijective_pullbackSectionHom hW (le_refl _) (le_refl _)).1 ?_
  exact pullbackSectionHom_eq_of_comp_eq (F.map_comp _ _).symm
    ((F.map_comp _ _).symm.trans (congrArg F.map pullback.condition.symm))
    (h (pullback.fst (f i) (f j)) (pullback.snd (f i) (f j)) _ _ pullback.condition) _ hy hz

/-- Maps between the inverse images of modules `L i` on `F (X i)` on all objects over two of the
`X i`, compatible with inverse images and with composites. -/
structure DescentMaps (F : C ⥤ Scheme.{u}) (f : ∀ i, X i ⟶ S)
    (L : ∀ i, (F.obj (X i)).Modules) where
  /-- The map between the inverse images. -/
  hom {Y : C} {i j : ι} (a : Y ⟶ X i) (b : Y ⟶ X j) (w : a ≫ f i = b ≫ f j) :
    (pullback (F.map a)).obj (L i) ⟶ (pullback (F.map b)).obj (L j)
  pullHom_hom {Y' Y : C} (g : Y' ⟶ Y) {i j : ι} (a : Y ⟶ X i) (b : Y ⟶ X j)
    (w : a ≫ f i = b ≫ f j) (w' : (g ≫ a) ≫ f i = (g ≫ b) ≫ f j) :
    hom (g ≫ a) (g ≫ b) w' = (pullbackCompCongrIso (F.map_comp g a).symm (L i)).inv ≫
      (pullback (F.map g)).map (hom a b w) ≫
        (pullbackCompCongrIso (F.map_comp g b).symm (L j)).hom
  hom_self {Y : C} {i : ι} (a : Y ⟶ X i) : hom a a rfl = 𝟙 _
  hom_comp {Y : C} {i j l : ι} (a : Y ⟶ X i) (b : Y ⟶ X j) (c : Y ⟶ X l)
    (w : a ≫ f i = b ≫ f j) (w' : b ≫ f j = c ≫ f l) :
    hom a b w ≫ hom b c w' = hom a c (w.trans w')

namespace DescentMaps

variable {f : ∀ i, X i ⟶ S} {L : ∀ i, (F.obj (X i)).Modules} (D : DescentMaps F f L)

theorem app_comp_hom {Y' Y : C} (g : Y' ⟶ Y) {i j : ι} (a : Y ⟶ X i) (b : Y ⟶ X j)
    (w : a ≫ f i = b ≫ f j) (w' : (g ≫ a) ≫ f i = (g ≫ b) ≫ f j) {U : (F.obj (X i)).Opens}
    {U' : (F.obj (X j)).Opens} {V : (F.obj Y).Opens} {V' : (F.obj Y').Opens}
    (h₁ : V ≤ F.map a ⁻¹ᵁ U) (h₂ : V ≤ F.map b ⁻¹ᵁ U') (hV : V' ≤ F.map g ⁻¹ᵁ V)
    (h₁' : V' ≤ F.map (g ≫ a) ⁻¹ᵁ U) (h₂' : V' ≤ F.map (g ≫ b) ⁻¹ᵁ U') {s : Γ(L i, U)}
    {t : Γ(L j, U')} (h : (D.hom a b w).app V (pullbackSectionHom (F.map a) (L i) h₁ s) =
      pullbackSectionHom (F.map b) (L j) h₂ t) :
    (D.hom (g ≫ a) (g ≫ b) w').app V' (pullbackSectionHom (F.map (g ≫ a)) (L i) h₁' s) =
      pullbackSectionHom (F.map (g ≫ b)) (L j) h₂' t := by
  rw [D.pullHom_hom g a b w]
  exact app_pullHom (F.map_comp g a).symm (F.map_comp g b).symm _ h₁ h₂ hV h₁' h₂' h

section Transition

variable [HasPullbacks C] [PreservesLimitsOfShape WalkingCospan F]
  [∀ i, IsOpenImmersion (F.map (f i))] {i j l : ι} {W : (F.obj S).Opens}

/-- The maps of inverse images come from a map between sections over an overlap. -/
theorem exists_transition (hi : W ≤ (F.map (f i)).opensRange) (hj : W ≤ (F.map (f j)).opensRange) :
    ∃ t : Γ((pushforward (F.map (f i))).obj (L i), W) →ₗ[Γ(F.obj S, W)]
        Γ((pushforward (F.map (f j))).obj (L j), W),
      ∀ {Y : C} (a : Y ⟶ X i) (b : Y ⟶ X j) (w : a ≫ f i = b ≫ f j) {V : (F.obj Y).Opens}
        (h₁ : V ≤ F.map a ⁻¹ᵁ F.map (f i) ⁻¹ᵁ W) (h₂ : V ≤ F.map b ⁻¹ᵁ F.map (f j) ⁻¹ᵁ W)
        (s : Γ((pushforward (F.map (f i))).obj (L i), W)),
        (D.hom a b w).app V (pullbackSectionHom (F.map a) (L i) h₁ s) =
          pullbackSectionHom (F.map b) (L j) h₂ (t s) := by
  obtain ⟨_, hW⟩ := isOpenImmersion_map_fst_comp (F := F) (f i) (f j) hi hj
  let p := pullback.fst (f i) (f j)
  let q := pullback.snd (f i) (f j)
  have w : p ≫ f i = q ≫ f j := pullback.condition
  have ep : F.map p ≫ F.map (f i) = F.map (p ≫ f i) := (F.map_comp _ _).symm
  have eq : F.map q ≫ F.map (f j) = F.map (p ≫ f i) := by rw [w, F.map_comp]
  have : IsOpenImmersion (F.map q ≫ F.map (f j)) := by rwa [eq]
  have B := bijective_pullbackSectionHom_preimage (a := F.map q) (g := F.map (f j)) (L j)
    (W := W) (by simpa only [eq] using hW)
  have h₀ : F.map q ⁻¹ᵁ F.map (f j) ⁻¹ᵁ W ≤ F.map p ⁻¹ᵁ F.map (f i) ⁻¹ᵁ W := by
    rw [← Scheme.Hom.comp_preimage, ← Scheme.Hom.comp_preimage, ep, eq]
  have hV : F.map q ⁻¹ᵁ F.map (f j) ⁻¹ᵁ W ≤ F.map (p ≫ f i) ⁻¹ᵁ W := by
    rw [← Scheme.Hom.comp_preimage, eq]
  choose t₀ ht₀ using fun s : Γ((pushforward (F.map (f i))).obj (L i), W) ↦
    B.2 ((D.hom p q w).app _ (pullbackSectionHom (F.map p) (L i) h₀ s))
  refine ⟨{ toFun := t₀, map_add' := fun s s' ↦ B.1 ?_, map_smul' := fun r s ↦ B.1 ?_ },
    fun a b w' V h₁ h₂ s ↦ ?_⟩
  · refine ((ht₀ _).trans ?_).trans (map_add (pullbackSectionHom (F.map q) (L j) _) _ _).symm
    rw [ht₀, ht₀, ← map_add]
    exact congrArg ((D.hom p q w).app _) (map_add (pullbackSectionHom (F.map p) (L i) h₀) _ _)
  · refine (ht₀ _).trans ?_
    rw [pullbackSectionHom_smul_pushforward ep (L i) h₀ hV, Hom.app_smul, ← ht₀]
    exact (pullbackSectionHom_smul_pushforward eq (L j) le_rfl hV r (t₀ s)).symm
  · obtain ⟨g, rfl, rfl⟩ : ∃ g, g ≫ p = a ∧ g ≫ q = b :=
      ⟨pullback.lift a b w', pullback.lift_fst _ _ _, pullback.lift_snd _ _ _⟩
    refine D.app_comp_hom g p q w w' h₀ le_rfl ?_ h₁ h₂ (ht₀ s).symm
    rwa [← Scheme.Hom.comp_preimage, ← F.map_comp]

/-- The map between sections over an overlap. -/
def transition (hi : W ≤ (F.map (f i)).opensRange) (hj : W ≤ (F.map (f j)).opensRange) :
    Γ((pushforward (F.map (f i))).obj (L i), W) →ₗ[Γ(F.obj S, W)]
      Γ((pushforward (F.map (f j))).obj (L j), W) :=
  (D.exists_transition hi hj).choose

theorem app_hom (hi : W ≤ (F.map (f i)).opensRange) (hj : W ≤ (F.map (f j)).opensRange) {Y : C}
    (a : Y ⟶ X i) (b : Y ⟶ X j) (w : a ≫ f i = b ≫ f j) {V : (F.obj Y).Opens}
    (h₁ : V ≤ F.map a ⁻¹ᵁ F.map (f i) ⁻¹ᵁ W) (h₂ : V ≤ F.map b ⁻¹ᵁ F.map (f j) ⁻¹ᵁ W)
    (s : Γ((pushforward (F.map (f i))).obj (L i), W)) :
    (D.hom a b w).app V (pullbackSectionHom (F.map a) (L i) h₁ s) =
      pullbackSectionHom (F.map b) (L j) h₂ (D.transition hi hj s) :=
  (D.exists_transition hi hj).choose_spec a b w h₁ h₂ s

omit [HasPullbacks C] [PreservesLimitsOfShape WalkingCospan F] in
/-- Sections with equal inverse images on an object over a large enough open are equal. -/
theorem eq_of_pullbackSectionHom_eq {Y : C} (b : Y ⟶ X j) [IsOpenImmersion (F.map (b ≫ f j))]
    (hW : W ≤ (F.map (b ≫ f j)).opensRange) {x y : Γ((pushforward (F.map (f j))).obj (L j), W)}
    (h : pullbackSectionHom (F.map b) (L j) (le_refl (F.map b ⁻¹ᵁ F.map (f j) ⁻¹ᵁ W)) x =
      pullbackSectionHom (F.map b) (L j) le_rfl y) : x = y := by
  have e : F.map b ≫ F.map (f j) = F.map (b ≫ f j) := (F.map_comp _ _).symm
  have : IsOpenImmersion (F.map b ≫ F.map (f j)) := by rwa [e]
  exact (bijective_pullbackSectionHom_preimage (L j) (by simpa only [e] using hW)).1 h

theorem transition_self (hi : W ≤ (F.map (f i)).opensRange)
    (s : Γ((pushforward (F.map (f i))).obj (L i), W)) : D.transition hi hi s = s := by
  have e : F.map (𝟙 (X i) ≫ f i) = F.map (f i) := by rw [Category.id_comp]
  have : IsOpenImmersion (F.map (𝟙 (X i) ≫ f i)) := by rw [e]; infer_instance
  refine eq_of_pullbackSectionHom_eq (𝟙 (X i)) (by simpa only [e] using hi) ?_
  rw [← D.app_hom hi hi (𝟙 _) (𝟙 _) rfl le_rfl le_rfl s, D.hom_self]
  rfl

theorem transition_transition (hi : W ≤ (F.map (f i)).opensRange)
    (hj : W ≤ (F.map (f j)).opensRange) (hl : W ≤ (F.map (f l)).opensRange)
    (s : Γ((pushforward (F.map (f i))).obj (L i), W)) :
    D.transition hj hl (D.transition hi hj s) = D.transition hi hl s := by
  obtain ⟨_, hW⟩ := isOpenImmersion_map_fst_comp (F := F) (f i) (f j) hi hj
  let q := pullback.fst (f i) (f j) ≫ f i
  obtain ⟨_, hW'⟩ := isOpenImmersion_map_fst_comp (F := F) q (f l) hW hl
  let a := pullback.fst q (f l) ≫ pullback.fst (f i) (f j)
  let b := pullback.fst q (f l) ≫ pullback.snd (f i) (f j)
  let c := pullback.snd q (f l)
  have w₁ : a ≫ f i = b ≫ f j := by simp only [a, b, Category.assoc, pullback.condition]
  have w₂ : a ≫ f i = c ≫ f l := (Category.assoc _ _ _).trans pullback.condition
  have e : F.map (c ≫ f l) = F.map (pullback.fst q (f l) ≫ q) :=
    congrArg F.map pullback.condition.symm
  have : IsOpenImmersion (F.map (c ≫ f l)) := by rwa [e]
  refine eq_of_pullbackSectionHom_eq c (by simpa only [e] using hW') ?_
  have hb : F.map c ⁻¹ᵁ F.map (f l) ⁻¹ᵁ W ≤ F.map b ⁻¹ᵁ F.map (f j) ⁻¹ᵁ W := by
    simp only [← Scheme.Hom.comp_preimage, ← F.map_comp, ← w₁, w₂, le_refl]
  have ha : F.map c ⁻¹ᵁ F.map (f l) ⁻¹ᵁ W ≤ F.map a ⁻¹ᵁ F.map (f i) ⁻¹ᵁ W := by
    simp only [← Scheme.Hom.comp_preimage, ← F.map_comp, w₂, le_refl]
  rw [← D.app_hom hj hl b c (w₁.symm.trans w₂) hb le_rfl, ← D.app_hom hi hj a b w₁ ha hb,
    ← D.app_hom hi hl a c w₂ ha le_rfl, ← D.hom_comp a b c w₁ (w₁.symm.trans w₂)]
  rfl

theorem res_transition (hi : W ≤ (F.map (f i)).opensRange) (hj : W ≤ (F.map (f j)).opensRange)
    {W' : (F.obj S).Opens} (h : W' ≤ W) (s : Γ((pushforward (F.map (f i))).obj (L i), W)) :
    ((pushforward (F.map (f j))).obj (L j)).res h (D.transition hi hj s) =
      D.transition (h.trans hi) (h.trans hj)
        (((pushforward (F.map (f i))).obj (L i)).res h s) := by
  obtain ⟨_, hW⟩ := isOpenImmersion_map_fst_comp (F := F) (f i) (f j) (h.trans hi) (h.trans hj)
  let a := pullback.fst (f i) (f j)
  let b := pullback.snd (f i) (f j)
  have w : a ≫ f i = b ≫ f j := pullback.condition
  have e : F.map (b ≫ f j) = F.map (a ≫ f i) := congrArg F.map w.symm
  have : IsOpenImmersion (F.map (b ≫ f j)) := by rwa [e]
  refine eq_of_pullbackSectionHom_eq b (by simpa only [e] using hW) ?_
  have ha : F.map b ⁻¹ᵁ F.map (f j) ⁻¹ᵁ W' ≤ F.map a ⁻¹ᵁ F.map (f i) ⁻¹ᵁ W' := by
    simp only [← Scheme.Hom.comp_preimage, ← F.map_comp, w, le_refl]
  have hj' := (F.map (f j)).preimage_mono h
  have hi' := (F.map (f i)).preimage_mono h
  rw [← D.app_hom (h.trans hi) (h.trans hj) a b w ha le_rfl]
  refine (pullbackSection_res (L j) _ hj' _).trans ?_
  refine Eq.trans ?_ (congrArg ((D.hom a b w).app _) (pullbackSection_res (L i) ha hi' _)).symm
  exact (D.app_hom hi hj a b w _ _ s).symm

end Transition

/-- **Invertible modules descend**: compatible maps between the inverse images of invertible modules
on the members of a Zariski cover are those of an invertible module on the covered scheme. -/
theorem exists_descended {ι : Type u} {X : ι → C} {f : ∀ i, X i ⟶ S}
    {L : ∀ i, (F.obj (X i)).Modules} (D : DescentMaps F f L) [HasPullbacks C]
    [PreservesLimitsOfShape WalkingCospan F] [∀ i, IsOpenImmersion (F.map (f i))]
    (hcov : ⨆ i, (F.map (f i)).opensRange = ⊤) (hL : ∀ i, IsInvertible (L i)) :
    ∃ (G : (F.obj S).Modules) (_ : IsInvertible G)
      (e : ∀ i, (pullback (F.map (f i))).obj G ≅ L i),
      ∀ {Y : C} {i j : ι} (a : Y ⟶ X i) (b : Y ⟶ X j) (w : a ≫ f i = b ≫ f j)
        {k : F.obj Y ⟶ F.obj S} (ha : F.map a ≫ F.map (f i) = k) (hb : F.map b ≫ F.map (f j) = k),
        (pullback (F.map a)).map (e i).hom ≫ D.hom a b w =
          (pullbackCompCongrIso ha G).hom ≫ (pullbackCompCongrIso hb G).inv ≫
            (pullback (F.map b)).map (e j).hom := by
  obtain ⟨G, hG, e, he⟩ := exists_glued_pullback hcov hL (fun i j W ↦ D.transition)
    (fun hi hj h x ↦ D.res_transition hi hj h x) (fun hi x ↦ D.transition_self hi x)
    (fun hi hj hl x ↦ D.transition_transition hi hj hl x)
  refine ⟨G, hG, e, fun {Y i j} a b w k ha hb ↦ ?_⟩
  refine pullback_pullback_hom_ext_of_le (W₀ := (F.map (f i)).opensRange ⊓ (F.map (f j)).opensRange)
    (fun y _ ↦ ⟨⟨_, rfl⟩, ⟨F.map b y, ?_⟩⟩) fun {W} hW {V} hV x ↦ ?_
  · exact (Scheme.Hom.comp_apply _ _ _).symm.trans ((congrArg (fun g : F.obj Y ⟶ F.obj S ↦ g y)
      (hb.trans ha.symm)).trans (Scheme.Hom.comp_apply _ _ _))
  · have hV' : V ≤ F.map b ⁻¹ᵁ F.map (f j) ⁻¹ᵁ W := by
      rwa [← Scheme.Hom.comp_preimage, hb, ← ha]
    have hi := hW.trans inf_le_left
    have hj := hW.trans inf_le_right
    exact map_comp_app_pullbackSectionHom ha hb (e i).hom (e j).hom (D.hom a b w) hV hV' x
      ((D.app_hom hi hj a b w hV hV' _).trans (congrArg _ (he i j W hi hj x)))

end DescentMaps

end AlgebraicGeometry.Scheme.Modules
