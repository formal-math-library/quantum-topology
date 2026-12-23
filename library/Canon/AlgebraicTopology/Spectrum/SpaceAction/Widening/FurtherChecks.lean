import Canon.AlgebraicTopology.Spectrum.SpaceAction.Sanity

universe u v v' v'' w

open CategoryTheory OnePoint Topology

namespace CoordinateFree.ShiftDesuspensionAdjunction

open CoordinateFree.Sanity

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U]

/-- For every prespectrum `Y`, a map `g : (Σ^∞_V X)_pre → Y` is the same as a based map
`X → Y_V`: the forward map is `g ↦ (x ↦ g_V(0, x))`, the inverse `φ ↦ ((a, x) ↦ i_{V,W}(φ x, a))`.
Catalogue: ht-def-shift-desuspension-functor. -/
noncomputable def homEquivBasedMap {A : IndexingSet U} (V : A) {X : Type v} [TopologicalSpace X]
    (x₀ : X) (Y : Prespectrum.{u, w} A) :
    ShiftDesuspensionHom V x₀ Y ≃ ContinuousMap.BasedMap x₀ (Y.base V) where
  toFun g := ⟨(g.map V le_rfl).comp
      ⟨fun x => (OnePoint.some 0, x), continuous_const.prodMk continuous_id⟩,
    g.map_base V le_rfl _⟩
  invFun φ := shiftDesuspensionOfMap Y V φ
  left_inv g := ShiftDesuspensionHom.ext_level fun x =>
    Y.structureMap_self V (g.map V le_rfl (OnePoint.some 0, x))
  right_inv φ := Subtype.ext (ContinuousMap.ext fun x => Y.structureMap_self V (φ.1 x))

/-- The forward map of `homEquivBasedMap` at a point: `x ↦ g_V(0, x)`.
Catalogue: ht-def-shift-desuspension-functor. -/
theorem homEquivBasedMap_apply {A : IndexingSet U} {V : A} {X : Type v} [TopologicalSpace X]
    {x₀ : X} {Y : Prespectrum.{u, w} A} (g : ShiftDesuspensionHom V x₀ Y) (x : X) :
    (homEquivBasedMap V x₀ Y g).1 x = g.map V le_rfl (OnePoint.some 0, x) :=
  rfl

/-- The inverse map of `homEquivBasedMap` at a point: `(a, x) ↦ i_{V,W}(φ x, a)`.
Catalogue: ht-def-shift-desuspension-functor. -/
theorem homEquivBasedMap_symm_apply {A : IndexingSet U} {V : A} {X : Type v}
    [TopologicalSpace X] {x₀ : X} {Y : Prespectrum.{u, w} A}
    (φ : ContinuousMap.BasedMap x₀ (Y.base V)) (W : A) (h : V.1 ≤ W.1)
    (p : OnePoint ↥(W.1 ⊓ V.1ᗮ) × X) :
    ((homEquivBasedMap V x₀ Y).symm φ).map W h p = Y.structureMap V W h (φ.1 p.2, p.1) :=
  rfl

/-- `homEquivBasedMap` is natural in the prespectrum `Y`: for `f : Y → Z`, the based map of
`f ∘ g` is `f_V` composed with the based map of `g`.
Catalogue: ht-def-shift-desuspension-functor. -/
theorem homEquivBasedMap_comp {A : IndexingSet U} {V : A} {X : Type v} [TopologicalSpace X]
    {x₀ : X} {Y Z : Prespectrum.{u, w} A} (g : ShiftDesuspensionHom V x₀ Y) (f : Y ⟶ Z) :
    (homEquivBasedMap V x₀ Z (shiftDesuspensionComp g f)).1 =
      (f.map V).comp (homEquivBasedMap V x₀ Y g).1 :=
  rfl

/-- The inverse of `homEquivBasedMap` is natural in the prespectrum `Y`: for `f : Y → Z` and a
based map `φ : X → Y_V`, the map of `f_V ∘ φ` is `f` composed with the map of `φ`.
Catalogue: ht-def-shift-desuspension-functor. -/
theorem homEquivBasedMap_symm_comp {A : IndexingSet U} {V : A} {X : Type v}
    [TopologicalSpace X] {x₀ : X} {Y Z : Prespectrum.{u, w} A}
    (φ : ContinuousMap.BasedMap x₀ (Y.base V)) (f : Y ⟶ Z) :
    (homEquivBasedMap V x₀ Z).symm ⟨(f.map V).comp φ.1, by
        rw [ContinuousMap.comp_apply, φ.2, f.map_base]⟩ =
      shiftDesuspensionComp ((homEquivBasedMap V x₀ Y).symm φ) f := by
  rw [Equiv.symm_apply_eq]
  exact Subtype.ext (homEquivBasedMap_comp ((homEquivBasedMap V x₀ Y).symm φ) f ▸
    congrArg (fun ψ : ContinuousMap.BasedMap x₀ (Y.base V) => (f.map V).comp ψ.1)
      ((homEquivBasedMap V x₀ Y).apply_symm_apply φ).symm)

/-- `Σ^∞_V` is left adjoint to `Y ↦ Y_V` at the value `X`: for a model `E` of `Σ^∞_V X` and
every spectrum `Y`, `f ↦ f_V ∘ η_V(0, -)` is a bijection `SA(Σ^∞_V X, Y) ≃ map_*(X, Y_V)`.
Catalogue: ht-def-shift-desuspension-functor. -/
noncomputable def spectrumHomEquiv {A : IndexingSet U} {V : A} {X : Type v} [TopologicalSpace X]
    {x₀ : X} (E : ShiftDesuspension.{u, v, w} V x₀) (Y : Spectrum.{u, w} A) :
    (E.spectrum ⟶ Y) ≃ ContinuousMap.BasedMap x₀ (Y.obj.base V) :=
  Equiv.ofBijective _ (ShiftDesuspension.bijective_eval E Y)

/-- `spectrumHomEquiv` at a point: `x ↦ f_V(η_V(0, x))`.
Catalogue: ht-def-shift-desuspension-functor. -/
theorem spectrumHomEquiv_apply {A : IndexingSet U} {V : A} {X : Type v} [TopologicalSpace X]
    {x₀ : X} (E : ShiftDesuspension.{u, v, w} V x₀) {Y : Spectrum.{u, w} A}
    (f : E.spectrum ⟶ Y) (x : X) :
    (spectrumHomEquiv E Y f).1 x = f.hom.map V (E.unit.map V le_rfl (OnePoint.some 0, x)) :=
  rfl

/-- `spectrumHomEquiv` is `homEquivBasedMap` after precomposition with the unit `η`.
Catalogue: ht-def-shift-desuspension-functor. -/
theorem spectrumHomEquiv_eq {A : IndexingSet U} {V : A} {X : Type v} [TopologicalSpace X]
    {x₀ : X} (E : ShiftDesuspension.{u, v, w} V x₀) {Y : Spectrum.{u, w} A}
    (f : E.spectrum ⟶ Y) :
    spectrumHomEquiv E Y f = homEquivBasedMap V x₀ Y.obj (shiftDesuspensionComp E.unit f.hom) :=
  rfl

/-- `spectrumHomEquiv` is natural in the spectrum `Y`: for `k : Y → Z`, the based map of
`k ∘ f` is `k_V` composed with the based map of `f`.
Catalogue: ht-def-shift-desuspension-functor. -/
theorem spectrumHomEquiv_comp {A : IndexingSet U} {V : A} {X : Type v} [TopologicalSpace X]
    {x₀ : X} (E : ShiftDesuspension.{u, v, w} V x₀) {Y Z : Spectrum.{u, w} A}
    (f : E.spectrum ⟶ Y) (k : Y ⟶ Z) :
    (spectrumHomEquiv E Z (f ≫ k)).1 = (k.hom.map V).comp (spectrumHomEquiv E Y f).1 :=
  rfl

/-- Precomposition of `g : (Σ^∞_V X')_pre → Y` with a based map `φ : X → X'`:
`(p, x) ↦ g_W(p, φ x)`.
Catalogue: ht-def-shift-desuspension-functor. -/
def precompBasedMap {A : IndexingSet U} {V : A} {X : Type v} [TopologicalSpace X] {x₀ : X}
    {X' : Type v'} [TopologicalSpace X'] {x₀' : X'} {Y : Prespectrum.{u, w} A}
    (g : ShiftDesuspensionHom V x₀' Y) (φ : C(X, X')) (hφ : φ x₀ = x₀') :
    ShiftDesuspensionHom V x₀ Y where
  map W h := (g.map W h).comp ((ContinuousMap.id _).prodMap φ)
  map_infty W h x := g.map_infty W h (φ x)
  map_base W h p := by
    show g.map W h (p, φ x₀) = Y.base W
    rw [hφ]
    exact g.map_base W h p
  map_structureMap W W' h h' p a x := g.map_structureMap W W' h h' p a (φ x)

/-- A based map `φ : X → X'` induces exactly one map `f : Σ^∞_V X → Σ^∞_V X'` of the given
models with `f ∘ η = η' ∘ (1 × φ)`.
Catalogue: ht-def-shift-desuspension-functor. -/
theorem ShiftDesuspension.existsUnique_map {A : IndexingSet U} {V : A} {X : Type v}
    [TopologicalSpace X] {x₀ : X} {X' : Type v'} [TopologicalSpace X'] {x₀' : X'}
    (E : ShiftDesuspension.{u, v, w} V x₀) (E' : ShiftDesuspension.{u, v', w} V x₀')
    (φ : C(X, X')) (hφ : φ x₀ = x₀') :
    ∃! f : E.spectrum ⟶ E'.spectrum, ∀ W h,
      (f.hom.map W).comp (E.unit.map W h) =
        (E'.unit.map W h).comp ((ContinuousMap.id _).prodMap φ) :=
  E.universal E'.spectrum (precompBasedMap E'.unit φ hφ)

/-- The map `Σ^∞_V φ : Σ^∞_V X → Σ^∞_V X'` of a based map `φ : X → X'`, between given models.
Catalogue: ht-def-shift-desuspension-functor. -/
noncomputable def ShiftDesuspension.map {A : IndexingSet U} {V : A} {X : Type v}
    [TopologicalSpace X] {x₀ : X} {X' : Type v'} [TopologicalSpace X'] {x₀' : X'}
    (E : ShiftDesuspension.{u, v, w} V x₀) (E' : ShiftDesuspension.{u, v', w} V x₀')
    (φ : C(X, X')) (hφ : φ x₀ = x₀') : E.spectrum ⟶ E'.spectrum :=
  (ShiftDesuspension.existsUnique_map E E' φ hφ).exists.choose

/-- `Σ^∞_V φ ∘ η = η' ∘ (1 × φ)`.
Catalogue: ht-def-shift-desuspension-functor. -/
theorem ShiftDesuspension.map_unit {A : IndexingSet U} {V : A} {X : Type v}
    [TopologicalSpace X] {x₀ : X} {X' : Type v'} [TopologicalSpace X'] {x₀' : X'}
    (E : ShiftDesuspension.{u, v, w} V x₀) (E' : ShiftDesuspension.{u, v', w} V x₀')
    (φ : C(X, X')) (hφ : φ x₀ = x₀') (W : A) (h : V.1 ≤ W.1) :
    ((ShiftDesuspension.map E E' φ hφ).hom.map W).comp (E.unit.map W h) =
      (E'.unit.map W h).comp ((ContinuousMap.id _).prodMap φ) :=
  (ShiftDesuspension.existsUnique_map E E' φ hφ).exists.choose_spec W h

/-- `Σ^∞_V` preserves identities: the map of `1_X` from a model to itself is the identity.
Catalogue: ht-def-shift-desuspension-functor. -/
theorem ShiftDesuspension.map_id {A : IndexingSet U} {V : A} {X : Type v}
    [TopologicalSpace X] {x₀ : X} (E : ShiftDesuspension.{u, v, w} V x₀) :
    ShiftDesuspension.map E E (ContinuousMap.id X) rfl = 𝟙 E.spectrum :=
  (ShiftDesuspension.existsUnique_map E E (ContinuousMap.id X) rfl).unique
    (ShiftDesuspension.map_unit E E _ rfl) fun _ _ => ContinuousMap.ext fun _ => rfl

/-- `Σ^∞_V` preserves composites: `Σ^∞_V (ψ ∘ φ) = Σ^∞_V ψ ∘ Σ^∞_V φ`.
Catalogue: ht-def-shift-desuspension-functor. -/
theorem ShiftDesuspension.map_comp {A : IndexingSet U} {V : A} {X : Type v}
    [TopologicalSpace X] {x₀ : X} {X' : Type v'} [TopologicalSpace X'] {x₀' : X'}
    {X'' : Type v''} [TopologicalSpace X''] {x₀'' : X''}
    (E : ShiftDesuspension.{u, v, w} V x₀) (E' : ShiftDesuspension.{u, v', w} V x₀')
    (E'' : ShiftDesuspension.{u, v'', w} V x₀'') (φ : C(X, X')) (hφ : φ x₀ = x₀')
    (ψ : C(X', X'')) (hψ : ψ x₀' = x₀'') :
    ShiftDesuspension.map E E'' (ψ.comp φ) ((congrArg ψ hφ).trans hψ) =
      ShiftDesuspension.map E E' φ hφ ≫ ShiftDesuspension.map E' E'' ψ hψ := by
  have hψφ : (ψ.comp φ) x₀ = x₀'' := (congrArg ψ hφ).trans hψ
  refine (ShiftDesuspension.existsUnique_map E E'' (ψ.comp φ) hψφ).unique
    (ShiftDesuspension.map_unit E E'' _ hψφ) fun W h => ContinuousMap.ext fun px => ?_
  obtain ⟨p, x⟩ := px
  have h₁ := DFunLike.congr_fun (ShiftDesuspension.map_unit E E' φ hφ W h) (p, x)
  have h₂ := DFunLike.congr_fun (ShiftDesuspension.map_unit E' E'' ψ hψ W h) (p, φ x)
  show (ShiftDesuspension.map E' E'' ψ hψ).hom.map W
      ((ShiftDesuspension.map E E' φ hφ).hom.map W (E.unit.map W h (p, x))) =
    E''.unit.map W h (p, ψ (φ x))
  exact (congrArg _ h₁).trans h₂

/-- A model of `Σ^∞_V X` exists over every one-member indexing set: the spectrum with every level
`X`. The general case (the spectrification of `(Σ^∞_V X)_pre`) is not claimed here.
Catalogue: ht-def-shift-desuspension-functor. -/
theorem nonempty_of_subsingleton {A : IndexingSet U} [Subsingleton A] (V : A) {X : Type v}
    [TopologicalSpace X] (x₀ : X) : Nonempty (ShiftDesuspension.{u, v, v} V x₀) :=
  ⟨PrepWitness.shiftDesuspensionOfPointed x₀ V⟩

end CoordinateFree.ShiftDesuspensionAdjunction
