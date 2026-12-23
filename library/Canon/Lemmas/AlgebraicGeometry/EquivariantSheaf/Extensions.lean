/-
Morphisms between extensions of modules on a diagram of graded rings.
-/
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.Coherent
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.SectionHom

/-!
# Morphisms between extensions of equivariant modules

Let two extensions of `N` by `M` be given and assume that everywhere some function kills `N` and is
regular on `M`, as for the two components of the crossing of Cautis and Kamnitzer.  Then a morphism
of extensions multiplying `M` by a number is determined by that number and may be given chart by
chart: it exists as soon as every local section has an image.  A chart has such images when one
section `e` with `s e` in `M` generates modulo `M` and the classes of `s e` in the two extensions
are proportional by the number modulo `s`.  So a nonsplit extension with classes proportional to
those of another is isomorphic to it.

## Main definitions

* `AlgebraicGeometry.GradedRingDiagram.IsExtensionImage`: images under a morphism of extensions.

## Main results

* `AlgebraicGeometry.GradedRingDiagram.exists_extensionHom`: local images give a morphism.
* `AlgebraicGeometry.GradedRingDiagram.exists_isExtensionImage`: the images in one chart.
* `AlgebraicGeometry.GradedRingDiagram.nonempty_iso_of_extensionImage`
-/

open CategoryTheory Limits

noncomputable section

namespace AlgebraicGeometry.GradedRingDiagram

variable {P : Type} [Preorder P] {X : GradedRingDiagram P} {M N E E' : X.Modules}

/-- `y'` may be the image of `y` under a morphism of extensions multiplying `M` by `c`: it has the
same image in `N`, and arrows killing `N` act on the two accordingly. -/
def IsExtensionImage (f : M ⟶ E) (g : E ⟶ N) (f' : M ⟶ E') (g' : E' ⟶ N) (c : ℂ) {A : X.Site}
    (y : E.obj.obj A) (y' : E'.obj.obj A) : Prop :=
  g'.hom.app A y' = g.hom.app A y ∧
    ∀ (B : X.Site) (t : A ⟶ B), (∀ z : N.obj.obj A, N.obj.map t z = 0) →
      ∀ m : M.obj.obj B, E.obj.map t y = f.hom.app B m →
        E'.obj.map t y' = f'.hom.app B (c • m)

variable {f : M ⟶ E} {g : E ⟶ N} {f' : M ⟶ E'} {g' : E' ⟶ N} {w : f ≫ g = 0} {w' : f' ≫ g' = 0}
  {c : ℂ}

theorem exists_eq_map_of_kill (hS : (ShortComplex.mk f g w).ShortExact) {A B : X.Site} (t : A ⟶ B)
    (ht : ∀ z : N.obj.obj A, N.obj.map t z = 0) (y : E.obj.obj A) :
    ∃ m : M.obj.obj B, E.obj.map t y = f.hom.app B m := by
  obtain ⟨m, hm⟩ := exists_of_exact hS.exact B (E.obj.map t y) (by
    show g.hom.app B (E.obj.map t y) = 0
    rw [app_map, ht])
  exact ⟨m, hm.symm⟩

/-- An arrow kills a section of an extension if it kills its image in `N` and, after an arrow `u`
regular on `M`, factors through one carrying the section into `M` and then kills what it gives. -/
theorem map_eq_zero_of_comp (hS : (ShortComplex.mk f g w).ShortExact) {A B D D' : X.Site}
    {r : A ⟶ B} {u : B ⟶ D'} {s : A ⟶ D} {r' : D ⟶ D'} (heq : r ≫ u = s ≫ r')
    (hinj : Function.Injective (M.obj.map u)) {y : E.obj.obj A}
    (hy : N.obj.map r (g.hom.app A y) = 0) {k : M.obj.obj D}
    (hs : E.obj.map s y = f.hom.app D k) (hk : M.obj.map r' k = 0) : E.obj.map r y = 0 := by
  have : Mono f := hS.mono_f
  obtain ⟨m, hm⟩ := exists_of_exact hS.exact B (E.obj.map r y) (by
    show g.hom.app B (E.obj.map r y) = 0
    rw [app_map, hy])
  replace hm : f.hom.app B m = E.obj.map r y := hm
  have hm0 : m = 0 := hinj <| app_injective f D' <| by
    rw [app_map, hm, map_comp_elem, heq, ← map_comp_elem, hs, ← app_map, hk, map_zero, map_zero,
      map_zero]
  rw [← hm, hm0, map_zero]

/-- Images are unique. -/
theorem IsExtensionImage.unique (hS : (ShortComplex.mk f g w).ShortExact)
    (hS' : (ShortComplex.mk f' g' w').ShortExact)
    (hreg : ∀ A : X.Site, ∃ (B : X.Site) (s : A ⟶ B),
      (∀ y : N.obj.obj A, N.obj.map s y = 0) ∧ Function.Injective (M.obj.map s))
    {A : X.Site} {y : E.obj.obj A} {y₁ y₂ : E'.obj.obj A}
    (h₁ : IsExtensionImage f g f' g' c y y₁) (h₂ : IsExtensionImage f g f' g' c y y₂) :
    y₁ = y₂ := by
  have : Mono f' := hS'.mono_f
  obtain ⟨k, hk⟩ := exists_of_exact hS'.exact A (y₁ - y₂) (by
    show g'.hom.app A (y₁ - y₂) = 0
    rw [map_sub, h₁.1, h₂.1, sub_self])
  replace hk : f'.hom.app A k = y₁ - y₂ := hk
  obtain ⟨B, s, hs, hinj⟩ := hreg A
  obtain ⟨m, hm⟩ := exists_eq_map_of_kill hS s hs y
  have h0 : f'.hom.app B (M.obj.map s k) = 0 := by
    rw [app_map, hk, map_sub, h₁.2 B s hs m hm, h₂.2 B s hs m hm, sub_self]
  have hk0 : k = 0 := hinj <| by
    rw [app_injective f' B (h0.trans (map_zero _).symm), map_zero]
  rwa [hk0, map_zero, eq_comm, sub_eq_zero] at hk

theorem IsExtensionImage.add (hS : (ShortComplex.mk f g w).ShortExact) {A : X.Site}
    {y₁ y₂ : E.obj.obj A} {z₁ z₂ : E'.obj.obj A} (h₁ : IsExtensionImage f g f' g' c y₁ z₁)
    (h₂ : IsExtensionImage f g f' g' c y₂ z₂) :
    IsExtensionImage f g f' g' c (y₁ + y₂) (z₁ + z₂) := by
  refine ⟨by rw [map_add, map_add, h₁.1, h₂.1], fun B t ht m hm => ?_⟩
  obtain ⟨m₁, hm₁⟩ := exists_eq_map_of_kill hS t ht y₁
  obtain ⟨m₂, hm₂⟩ := exists_eq_map_of_kill hS t ht y₂
  have : Mono f := hS.mono_f
  obtain rfl : m = m₁ + m₂ :=
    app_injective f B (by rw [← hm, map_add, map_add, hm₁, hm₂])
  rw [map_add, h₁.2 B t ht m₁ hm₁, h₂.2 B t ht m₂ hm₂, smul_add, map_add]

theorem IsExtensionImage.smul (hS : (ShortComplex.mk f g w).ShortExact) {A : X.Site}
    {y : E.obj.obj A} {z : E'.obj.obj A} (h : IsExtensionImage f g f' g' c y z) (r : ℂ) :
    IsExtensionImage f g f' g' c (r • y) (r • z) := by
  refine ⟨by rw [map_smul, map_smul, h.1], fun B t ht m hm => ?_⟩
  obtain ⟨m₁, hm₁⟩ := exists_eq_map_of_kill hS t ht y
  have : Mono f := hS.mono_f
  obtain rfl : m = r • m₁ := app_injective f B (by rw [← hm, map_smul, map_smul, hm₁])
  simp only [map_smul, h.2 B t ht m₁ hm₁, smul_comm c r]

theorem IsExtensionImage.map {A B : X.Site} {y : E.obj.obj A} {z : E'.obj.obj A}
    (h : IsExtensionImage f g f' g' c y z) (u : A ⟶ B) :
    IsExtensionImage f g f' g' c (E.obj.map u y) (E'.obj.map u z) := by
  refine ⟨by rw [app_map, app_map, h.1], fun D t ht m hm => ?_⟩
  rw [map_comp_elem] at hm ⊢
  exact h.2 D (u ≫ t) (fun x => by rw [← map_comp_elem, ht]) m hm

theorem IsExtensionImage.of_mem (hS : (ShortComplex.mk f g w).ShortExact) (w' : f' ≫ g' = 0)
    {A : X.Site} (m : M.obj.obj A) :
    IsExtensionImage f g f' g' c (f.hom.app A m) (f'.hom.app A (c • m)) := by
  refine ⟨?_, fun B t _ m' hm' => ?_⟩
  · exact (app_comp_eq_zero (S := .mk f' g' w') A (c • m)).trans
      (app_comp_eq_zero (S := .mk f g w) A m).symm
  · have : Mono f := hS.mono_f
    obtain rfl : m' = M.obj.map t m := app_injective f B (by rw [← hm', app_map])
    rw [← app_map, map_smul (M.obj.map t).hom]

/-- **Local images give a morphism of extensions.** -/
theorem exists_extensionHom (hS : (ShortComplex.mk f g w).ShortExact)
    (hS' : (ShortComplex.mk f' g' w').ShortExact)
    (hreg : ∀ A : X.Site, ∃ (B : X.Site) (s : A ⟶ B),
      (∀ y : N.obj.obj A, N.obj.map s y = 0) ∧ Function.Injective (M.obj.map s))
    (H : ∀ (A : X.Site) (y : E.obj.obj A), ∃ y', IsExtensionImage f g f' g' c y y') :
    ∃ h : E ⟶ E', f ≫ h = c • f' ∧ h ≫ g' = g := by
  choose φ hφ using H
  have huniq : ∀ {A : X.Site} {y : E.obj.obj A} {z : E'.obj.obj A},
      IsExtensionImage f g f' g' c y z → φ A y = z := fun h => (hφ _ _).unique hS hS' hreg h
  let l (A : X.Site) : E.obj.obj A →ₗ[ℂ] E'.obj.obj A :=
    { toFun := φ A
      map_add' := fun y₁ y₂ => huniq ((hφ A y₁).add hS (hφ A y₂))
      map_smul' := fun r y => huniq ((hφ A y).smul hS r) }
  let h : E ⟶ E' := ObjectProperty.homMk
    { app := fun A => ModuleCat.ofHom (l A)
      naturality := fun A B u => ModuleCat.hom_ext <| LinearMap.ext fun y =>
        huniq ((hφ A y).map u) }
  refine ⟨h, ?_, ?_⟩
  · ext A m
    exact (huniq (.of_mem hS w' m)).trans (map_smul (f'.hom.app A).hom c m)
  · ext A y
    exact (hφ A y).1

/-- **The images in one chart.**  Let `e`, `e'` lift a section generating `N` on the chart with
`s e` and `s e'` in `M` of classes `c₀`, `c • c₀ + s a`, and let the arrows killing the generator
be multiples of `s` up to arrows killing `M`.  Then every section has an image. -/
theorem exists_isExtensionImage (hS : (ShortComplex.mk f g w).ShortExact)
    (hS' : (ShortComplex.mk f' g' w').ShortExact) {A₀ B₀ : X.Site} (s : A₀ ⟶ B₀)
    {e : E.obj.obj A₀} {e' : E'.obj.obj A₀} {c₀ : M.obj.obj B₀} {a : M.obj.obj A₀}
    (he' : g'.hom.app A₀ e' = g.hom.app A₀ e) (hc : E.obj.map s e = f.hom.app B₀ c₀)
    (hc' : E'.obj.map s e' = f'.hom.app B₀ (c • c₀ + M.obj.map s a))
    {A : X.Site} (hgen : ∀ z : N.obj.obj A, ∃ r : A₀ ⟶ A, N.obj.map r (g.hom.app A₀ e) = z)
    (hann : ∀ (B : X.Site) (r : A₀ ⟶ B), N.obj.map r (g.hom.app A₀ e) = 0 →
      ∃ (q : B₀ ⟶ B) (D : X.Site) (t : B ⟶ D) (r' : B₀ ⟶ D),
        (r - s ≫ q) ≫ t = s ≫ r' ∧ Function.Injective (M.obj.map t) ∧
          ∀ m : M.obj.obj B₀, M.obj.map r' m = 0)
    (y : E.obj.obj A) : ∃ y', IsExtensionImage f g f' g' c y y' := by
  let e'' : E'.obj.obj A₀ := e' - f'.hom.app A₀ a
  have he'' : g'.hom.app A₀ e'' = g.hom.app A₀ e := by
    show g'.hom.app A₀ (e' - f'.hom.app A₀ a) = _
    rw [map_sub, he', show g'.hom.app A₀ (f'.hom.app A₀ a) = 0 from
      app_comp_eq_zero (S := .mk f' g' w') A₀ a, sub_zero]
  have hc'' : E'.obj.map s e'' = f'.hom.app B₀ (c • c₀) := by
    show E'.obj.map s (e' - f'.hom.app A₀ a) = _
    rw [map_sub, hc', ← app_map, map_add, add_sub_cancel_right]
  have hsub : ∀ (F : X.Modules) {A B : X.Site} (u v : A ⟶ B) (x : F.obj.obj A),
      F.obj.map (u - v) x = F.obj.map u x - F.obj.map v x := fun F A B u v x => by
    rw [Functor.map_sub]
    rfl
  -- an arrow killing the generator carries both lifts to corresponding elements of `M`
  have key : ∀ (B : X.Site) (r : A₀ ⟶ B), N.obj.map r (g.hom.app A₀ e) = 0 →
      ∃ m : M.obj.obj B, E.obj.map r e = f.hom.app B m ∧
        E'.obj.map r e'' = f'.hom.app B (c • m) := by
    intro B r hr
    obtain ⟨q, D, t, r', heq, hinj, hkill⟩ := hann B r hr
    have hsN : N.obj.map s (g.hom.app A₀ e) = 0 := by
      rw [← app_map, hc]
      exact app_comp_eq_zero (S := .mk f g w) B₀ c₀
    have hxN : N.obj.map (r - s ≫ q) (g.hom.app A₀ e) = 0 := by
      rw [hsub, hr, ← map_comp_elem, hsN,
        map_zero, sub_zero]
    have zero : ∀ {F : X.Modules} {i : M ⟶ F} {p : F ⟶ N} {z : i ≫ p = 0},
        (ShortComplex.mk i p z).ShortExact → ∀ {x : F.obj.obj A₀} {k : M.obj.obj B₀},
          p.hom.app A₀ x = g.hom.app A₀ e → F.obj.map s x = i.hom.app B₀ k →
            F.obj.map (r - s ≫ q) x = 0 := fun hF _ _ hx hk =>
      map_eq_zero_of_comp hF heq hinj (by rw [hx, hxN]) hk (hkill _)
    refine ⟨M.obj.map q c₀, ?_, ?_⟩
    · have h0 := zero hS rfl hc
      rw [hsub, sub_eq_zero] at h0
      rw [h0, ← map_comp_elem, hc, app_map]
    · have h0 := zero hS' he'' hc''
      rw [hsub, sub_eq_zero] at h0
      rw [h0, ← map_comp_elem, hc'', ← app_map, map_smul (M.obj.map q).hom]
  obtain ⟨r, hr⟩ := hgen (g.hom.app A y)
  obtain ⟨m₁, hm₁⟩ := exists_of_exact hS.exact A (y - E.obj.map r e) (by
    show g.hom.app A (y - E.obj.map r e) = 0
    rw [map_sub, app_map, hr, sub_self])
  replace hm₁ : f.hom.app A m₁ = y - E.obj.map r e := hm₁
  refine ⟨f'.hom.app A (c • m₁) + E'.obj.map r e'', ?_⟩
  rw [← sub_add_cancel y (E.obj.map r e), ← hm₁]
  refine IsExtensionImage.add hS (.of_mem hS w' m₁) ⟨by rw [app_map, app_map, he''],
    fun B t ht m hm => ?_⟩
  obtain ⟨m', hm', hm''⟩ := key B (r ≫ t) (by rw [← map_comp_elem, hr, ht])
  rw [map_comp_elem] at hm ⊢
  have : Mono f := hS.mono_f
  obtain rfl : m = m' := app_injective f B (hm.symm.trans hm')
  exact hm''

/-- **A nonsplit extension with local images from another is isomorphic to it.** -/
theorem nonempty_iso_of_extensionImage (hS : (ShortComplex.mk f g w).ShortExact)
    (hS' : (ShortComplex.mk f' g' w').ShortExact)
    (hreg : ∀ A : X.Site, ∃ (B : X.Site) (s : A ⟶ B),
      (∀ y : N.obj.obj A, N.obj.map s y = 0) ∧ Function.Injective (M.obj.map s))
    (hns : IsEmpty (ShortComplex.mk f' g' w').Splitting)
    (H : ∃ c : ℂ, ∀ (A : X.Site) (y : E.obj.obj A), ∃ y', IsExtensionImage f g f' g' c y y') :
    Nonempty (E ≅ E') := by
  obtain ⟨c, H⟩ := H
  obtain ⟨h, h₁, h₂⟩ := exists_extensionHom hS hS' hreg H
  rcases eq_or_ne c 0 with rfl | hc
  · -- the morphism then factors through `N` and is a section
    refine hns.elim ?_
    have : Epi g := hS.epi_g
    let t : N ⟶ E' := hS.exact.desc h (h₁.trans (zero_smul ℂ f'))
    have ht : t ≫ g' = 𝟙 N := by
      rw [← cancel_epi g, ← Category.assoc, show g ≫ t = h from hS.exact.g_desc h _, h₂,
        Category.comp_id]
    exact ShortComplex.Splitting.ofExactOfSection _ hS'.exact t ht hS'.mono_f
  · let i : M ≅ M := ⟨c • 𝟙 M, c⁻¹ • 𝟙 M, by simp [smul_smul, hc], by simp [smul_smul, hc]⟩
    let φ : ShortComplex.mk f g w ⟶ ShortComplex.mk f' g' w' :=
      ShortComplex.homMk i.hom h (𝟙 N) (by simp [i, h₁]) (by simp [h₂])
    have : IsIso φ.τ₁ := i.isIso_hom
    have : IsIso φ.τ₃ := inferInstanceAs (IsIso (𝟙 N))
    have : IsIso h := ShortComplex.isIso₂_of_shortExact_of_isIso₁₃ φ hS hS'
    exact ⟨asIso h⟩

end AlgebraicGeometry.GradedRingDiagram
