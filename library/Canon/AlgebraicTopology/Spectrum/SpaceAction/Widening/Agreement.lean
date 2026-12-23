import Canon.AlgebraicTopology.Spectrum.SpaceAction

universe u v w

open CategoryTheory OnePoint

noncomputable section

namespace CoordinateFree

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U]

namespace ShiftDesuspensionHom

variable {A : IndexingSet U} {V : A} {X : Type v} [TopologicalSpace X] {x₀ : X}
  {Y Z : Prespectrum.{u, w} A}

/-- The based map `x ↦ g_V(0, x)` of a map `g : (Σ^∞_V X)_pre → Y`, `0` being the non-base point
of `S^{V-V} = S⁰`. -/
def levelMap (g : ShiftDesuspensionHom V x₀ Y) : ContinuousMap.BasedMap x₀ (Y.base V) :=
  ⟨(g.map V le_rfl).comp ⟨fun x => (OnePoint.some 0, x), continuous_const.prodMk continuous_id⟩,
    g.map_base V le_rfl _⟩

/-- The map `(Σ^∞_V X)_pre → Y` of a based map `φ : X → Y_V`: `g_W(p, x) = i_{V,W}(φ x, p)`. -/
def ofBasedMap (φ : ContinuousMap.BasedMap x₀ (Y.base V)) : ShiftDesuspensionHom V x₀ Y where
  map W h := ⟨fun p => Y.structureMap V W h (φ.1 p.2, p.1),
    (Y.structureMap V W h).continuous.comp
      ((φ.1.continuous.comp continuous_snd).prodMk continuous_fst)⟩
  map_infty W h x := Y.structureMap_infty V W h _
  map_base W h p := by
    show Y.structureMap V W h (φ.1 x₀, p) = Y.base W
    rw [φ.2]
    exact Y.structureMap_base V W h p
  map_structureMap W W' h h' p a x := (Y.structureMap_trans V W W' h h' (φ.1 x) p a).symm

/-- Postcomposition of `g : (Σ^∞_V X)_pre → Y` with a map of prespectra `f : Y → Z`. -/
def postcomp (g : ShiftDesuspensionHom V x₀ Y) (f : Y ⟶ Z) : ShiftDesuspensionHom V x₀ Z where
  map W h := (f.map W).comp (g.map W h)
  map_infty W h x := by simp [g.map_infty, f.map_base]
  map_base W h p := by simp [g.map_base, f.map_base]
  map_structureMap W W' h h' p a x :=
    (congrArg (f.map W') (g.map_structureMap W W' h h' p a x)).trans
      (f.map_structureMap W W' h' _)

/-- A map `(Σ^∞_V X)_pre → Y` is determined by its based map `x ↦ g_V(0, x)`. -/
theorem eq_of_levelMap_eq {g₁ g₂ : ShiftDesuspensionHom V x₀ Y}
    (h : ∀ x, g₁.map V le_rfl (OnePoint.some 0, x) = g₂.map V le_rfl (OnePoint.some 0, x)) :
    g₁ = g₂ := by
  ext W hW ⟨p, x⟩
  induction p using OnePoint.rec with
  | infty => rw [g₁.map_infty, g₂.map_infty]
  | coe p =>
    have key : ∀ g : ShiftDesuspensionHom V x₀ Y, g.map W hW (OnePoint.some p, x) =
        Y.structureMap V W hW (g.map V le_rfl (OnePoint.some 0, x), OnePoint.some p) := fun g => by
      convert g.map_structureMap V W le_rfl hW 0 p x using 4
      exact Subtype.ext (zero_add p.1).symm
    rw [key g₁, key g₂, h]

/-- For every prespectrum `Y`, `g ↦ (x ↦ g_V(0, x))` is a bijection from maps
`(Σ^∞_V X)_pre → Y` onto based maps `(X, x₀) → (Y_V, *)`, with inverse
`φ ↦ ((p, x) ↦ i_{V,W}(φ x, p))` (see `equivBasedMap_apply`, `equivBasedMap_symm_apply`). -/
def equivBasedMap : ShiftDesuspensionHom V x₀ Y ≃ ContinuousMap.BasedMap x₀ (Y.base V) where
  toFun := levelMap
  invFun := ofBasedMap
  left_inv _ := eq_of_levelMap_eq fun _ => Y.structureMap_self V _
  right_inv φ := Subtype.ext (ContinuousMap.ext fun x => Y.structureMap_self V (φ.1 x))

/-- The bijection `equivBasedMap` sends `g` to `x ↦ g_V(0, x)`. -/
theorem equivBasedMap_apply (g : ShiftDesuspensionHom V x₀ Y) (x : X) :
    (equivBasedMap g).1 x = g.map V le_rfl (OnePoint.some 0, x) :=
  rfl

/-- The inverse of `equivBasedMap` sends `φ` to `(W, h, (p, x)) ↦ i_{V,W}(φ x, p)`. -/
theorem equivBasedMap_symm_apply (φ : ContinuousMap.BasedMap x₀ (Y.base V)) (W : A)
    (h : V.1 ≤ W.1) (p : OnePoint ↥(W.1 ⊓ V.1ᗮ)) (x : X) :
    (equivBasedMap.symm φ).map W h (p, x) = Y.structureMap V W h (φ.1 x, p) :=
  rfl

/-- For every prespectrum `Y`, `g ↦ (x ↦ g_V(0, x))` is a bijection from maps
`(Σ^∞_V X)_pre → Y` onto based maps `(X, x₀) → (Y_V, *)`. -/
theorem bijective_levelMap :
    Function.Bijective (levelMap : ShiftDesuspensionHom V x₀ Y → _) :=
  equivBasedMap.bijective

end ShiftDesuspensionHom

variable {A : IndexingSet U} {X : Type v} [TopologicalSpace X]

/-- Postcomposition of a based map `φ : X → Y_V` with the level `g_V` of a map of spectra
`g : Y → Y'`. -/
def levelPostcomp (V : A) {x₀ : X} {Y Y' : Spectrum.{u, w} A} (g : Y ⟶ Y')
    (φ : ContinuousMap.BasedMap x₀ (Y.obj.base V)) : ContinuousMap.BasedMap x₀ (Y'.obj.base V) :=
  ⟨(g.hom.map V).comp φ.1, (congrArg (g.hom.map V) φ.2).trans (g.hom.map_base V)⟩

/-- The shift desuspension at one based space. For an indexing space `V` of the universe,
`Σ^U_V` is a functor from based spaces to spectra, left adjoint to evaluation at `V`. At one
based space `(X, x₀)` this says that the spectrum `S = Σ^U_V X` comes with bijections
`SA(S, Y) ≃ map_*(X, Y_V)` natural in the spectrum `Y`. A left adjoint exists exactly when every
based space has such a value, and its action on maps is then determined.

This predicate asserts that `S` is such a value: there are bijections `(S ⟶ Y) ≃ map_*(X, Y_V)`
for every spectrum `Y`, compatible with postcomposition by maps `Y ⟶ Y'`.

See more: Mandell–May, Equivariant orthogonal spectra and S-modules, §6 (p. 18). -/
def IsShiftDesuspensionValue (V : A) (x₀ : X) (S : Spectrum.{u, w} A) : Prop :=
  ∃ e : ∀ Y : Spectrum.{u, w} A, (S ⟶ Y) ≃ ContinuousMap.BasedMap x₀ (Y.obj.base V),
    ∀ (Y Y' : Spectrum.{u, w} A) (f : S ⟶ Y) (g : Y ⟶ Y'),
      e Y' (f ≫ g) = levelPostcomp V g (e Y f)

namespace ShiftDesuspension

variable {V : A} {x₀ : X}

/-- Maps of spectra `Σ^∞_V X → Y` correspond to maps `(Σ^∞_V X)_pre → Y`, `f ↦ f ∘ η`. -/
noncomputable def homEquivHom (E : ShiftDesuspension.{u, v, w} V x₀) (Y : Spectrum.{u, w} A) :
    (E.spectrum ⟶ Y) ≃ ShiftDesuspensionHom V x₀ Y.obj :=
  Equiv.ofBijective (fun f => E.unit.postcomp f.hom)
    ⟨fun f₁ f₂ hf => by
      obtain ⟨f, -, huniq⟩ := E.universal Y (E.unit.postcomp f₁.hom)
      exact (huniq f₁ fun W h => rfl).trans
        (huniq f₂ fun W h => (congrArg (fun k => k.map W h) hf).symm).symm,
    fun g => by
      obtain ⟨f, hf, -⟩ := E.universal Y g
      exact ⟨f, ShiftDesuspensionHom.ext (funext fun W => funext fun h => hf W h)⟩⟩

/-- `Σ^∞_V` is left adjoint to `Y ↦ Y_V` at `X`: for every spectrum `Y`,
`f ↦ f_V ∘ η_V(0, -)` is a bijection `SA(Σ^∞_V X, Y) ≃ map_*(X, Y_V)` (natural in `Y` by
`homEquiv_comp`). -/
noncomputable def homEquiv (E : ShiftDesuspension.{u, v, w} V x₀) (Y : Spectrum.{u, w} A) :
    (E.spectrum ⟶ Y) ≃ ContinuousMap.BasedMap x₀ (Y.obj.base V) :=
  (E.homEquivHom Y).trans ShiftDesuspensionHom.equivBasedMap

/-- The bijection `homEquiv` is `f ↦ f_V ∘ η_V ∘ (x ↦ (0, x))`. -/
theorem homEquiv_apply (E : ShiftDesuspension.{u, v, w} V x₀) (Y : Spectrum.{u, w} A)
    (f : E.spectrum ⟶ Y) :
    E.homEquiv Y f =
      ⟨(f.hom.map V).comp ((E.unit.map V le_rfl).comp
          ⟨fun x => (OnePoint.some 0, x), continuous_const.prodMk continuous_id⟩),
        by simp [E.unit.map_base, f.hom.map_base]⟩ :=
  rfl

/-- For every spectrum `Y`, `f ↦ f_V ∘ η_V(0, -)` is a bijection from `SA(Σ^∞_V X, Y)` onto
based maps `(X, x₀) → (Y_V, *)`. -/
theorem bijective_homEquiv (E : ShiftDesuspension.{u, v, w} V x₀) (Y : Spectrum.{u, w} A) :
    Function.Bijective (E.homEquiv Y) :=
  (E.homEquiv Y).bijective

/-- The bijection `homEquiv` is natural in the spectrum `Y`: for `g : Y → Y'`,
`(f ≫ g)_V ∘ η_V(0, -) = g_V ∘ (f_V ∘ η_V(0, -))`. -/
theorem homEquiv_comp (E : ShiftDesuspension.{u, v, w} V x₀) {Y Y' : Spectrum.{u, w} A}
    (f : E.spectrum ⟶ Y) (g : Y ⟶ Y') :
    E.homEquiv Y' (f ≫ g) = levelPostcomp V g (E.homEquiv Y f) :=
  rfl

/-- A spectrum `S` carries the structure `ShiftDesuspension V x₀` (a unit through which every map
to a spectrum factors uniquely) if and only if it is the value at `(X, x₀)` of a left adjoint to
evaluation at `V`: bijections `SA(S, Y) ≃ map_*(X, Y_V)` natural in the spectrum `Y`. -/
theorem exists_spectrum_eq_iff (S : Spectrum.{u, w} A) :
    (∃ E : ShiftDesuspension.{u, v, w} V x₀, E.spectrum = S) ↔
      IsShiftDesuspensionValue V x₀ S := by
  constructor
  · rintro ⟨E, rfl⟩
    exact ⟨E.homEquiv, fun Y Y' f g => E.homEquiv_comp f g⟩
  · rintro ⟨e, he⟩
    let η : ShiftDesuspensionHom V x₀ S.obj := ShiftDesuspensionHom.ofBasedMap (e S (𝟙 S))
    have key : ∀ (Y : Spectrum.{u, w} A) (f : S ⟶ Y),
        ShiftDesuspensionHom.equivBasedMap (η.postcomp f.hom) = e Y f := fun Y f => by
      rw [← Category.id_comp f, he S Y (𝟙 S) f]
      exact Subtype.ext (ContinuousMap.ext fun x =>
        congrArg (f.hom.map V) (S.obj.structureMap_self V ((e S (𝟙 S)).1 x)))
    refine ⟨⟨S, η, fun Y g => ?_⟩, rfl⟩
    have hpost : ∀ f : S ⟶ Y, (∀ W h, (f.hom.map W).comp (η.map W h) = g.map W h) ↔
        η.postcomp f.hom = g := fun f =>
      ⟨fun hf => ShiftDesuspensionHom.ext (funext fun W => funext fun h => hf W h),
        fun hf W h => congrArg (fun k => k.map W h) hf⟩
    refine ⟨(e Y).symm (ShiftDesuspensionHom.equivBasedMap g), (hpost _).2 ?_, fun f hf => ?_⟩
    · apply ShiftDesuspensionHom.equivBasedMap.injective
      rw [key, Equiv.apply_symm_apply]
    · rw [Equiv.eq_symm_apply, ← key, (hpost f).1 hf]

end ShiftDesuspension

end CoordinateFree

end
