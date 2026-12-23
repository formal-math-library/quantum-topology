/-
Equivariant spectra on which the linear isometries of the universe act.
-/
import Canon.AlgebraicTopology.Spectrum.ChangeOfUniverse.Equivariant
import Canon.AlgebraicTopology.Spectrum.LSpectrum.LSpace

/-!
# Equivariant spectra with an action of the linear isometries

For a `G`-universe `U` let `𝓛(1)` be the space of linear isometries `U → U`, none of which need be
equivariant. An `𝕃`-prespectrum is a `G`-prespectrum `X` with maps `X_V → X_W`, one for each linear
isometry `f` with `f(V) ⊆ W` and each vector `w` of `W` orthogonal to `f(V)`. An `𝕃`-spectrum is an
`𝕃`-prespectrum that is a spectrum.

The pairs `(f, w)` are the points other than `∞` of the Thom spaces of Mandell and May, and they
compose as the morphisms of a category.

## Main definitions

* `ComplementaryLemmas.ThomPoint`: the pairs `(f, w)`, with their composition.
* `ComplementaryLemmas.GLPrespectrum`: the `𝕃`-prespectra, with nonequivariant maps as morphisms.
* `ComplementaryLemmas.GLSpectrum`: the `𝕃`-spectra.
-/

open CategoryTheory CoordinateFree OnePoint
open scoped InnerProductSpace
open WithLp (toLp)

noncomputable section

namespace ComplementaryLemmas

section ThomPoint

variable {E F H : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- A point `(f, w)` other than `∞` of the Thom space `T_{V,W}`: a linear isometry `f : E → F` with
`f(V) ⊆ W` and a vector `w` of `W` that is orthogonal to `f(V)`.
See more: Mandell–May, Definition I.6.9. -/
structure ThomPoint (V : Submodule ℝ E) (W : Submodule ℝ F) where
  /-- The linear isometry `f`. -/
  isometry : LinearIsometrySpace E F
  /-- The vector `w`. -/
  vector : F
  map_mem : ∀ v ∈ V, isometry v ∈ W
  vector_mem : vector ∈ W
  inner_eq_zero : ∀ v ∈ V, ⟪isometry v, vector⟫_ℝ = 0

namespace ThomPoint

variable {V : Submodule ℝ E} {W : Submodule ℝ F} {Z : Submodule ℝ H}

@[ext]
theorem ext {p q : ThomPoint V W} (h : ∀ x, p.isometry x = q.isometry x)
    (h' : p.vector = q.vector) : p = q := by
  obtain ⟨⟨f⟩, w, _, _, _⟩ := p
  obtain ⟨⟨g⟩, _, _, _, _⟩ := q
  obtain rfl : w = _ := h'
  obtain rfl : f = g := LinearIsometry.ext h
  rfl

/-- The topology of `T_{V,W}` away from `∞`, that of a subspace of the pairs `(f, w)`. -/
instance : TopologicalSpace (ThomPoint V W) :=
  .induced (fun p => (p.isometry, p.vector)) inferInstance

/-- The composition `(g, y) ∘ (f, w) = (g ∘ f, g w + y)`.
See more: Mandell–May, Definition I.6.9. -/
def comp (q : ThomPoint W Z) (p : ThomPoint V W) : ThomPoint V Z where
  isometry := ⟨q.isometry.toLinearIsometry.comp p.isometry.toLinearIsometry⟩
  vector := q.isometry p.vector + q.vector
  map_mem v hv := q.map_mem _ (p.map_mem v hv)
  vector_mem := add_mem (q.map_mem _ p.vector_mem) q.vector_mem
  inner_eq_zero v hv := by
    rw [inner_add_right]
    exact (congrArg₂ (· + ·) ((q.isometry.toLinearIsometry.inner_map_map _ _).trans
      (p.inner_eq_zero v hv)) (q.inner_eq_zero _ (p.map_mem v hv))).trans (add_zero 0)

/-- The pair `(id, a)`, for `V ⊆ W` and a vector `a` of the complement of `V` in `W`. -/
def translation {V W : Submodule ℝ E} (h : V ≤ W) (a : ↥(W ⊓ Vᗮ)) : ThomPoint V W where
  isometry := ⟨.id⟩
  vector := a
  map_mem _ hv := h hv
  vector_mem := a.2.1
  inner_eq_zero v hv := a.2.2 v hv

/-- The conjugate `(g f g⁻¹, g w)` of `(f, w)`, for a group that acts on `E` and `F` by linear
isometries and under which `V` and `W` are invariant. -/
def conj {G : Type} [Group G] (α : G →* (E ≃ₗᵢ[ℝ] E)) (β : G →* (F ≃ₗᵢ[ℝ] F))
    (hV : ∀ g, ∀ v ∈ V, α g v ∈ V) (hW : ∀ g, ∀ w ∈ W, β g w ∈ W) (g : G) (p : ThomPoint V W) :
    ThomPoint V W where
  isometry := ⟨(β g).toLinearIsometry.comp
    (p.isometry.toLinearIsometry.comp (α g⁻¹).toLinearIsometry)⟩
  vector := β g p.vector
  map_mem v hv := hW g _ (p.map_mem _ (hV g⁻¹ v hv))
  vector_mem := hW g _ p.vector_mem
  inner_eq_zero v hv := ((β g).inner_map_map _ _).trans (p.inner_eq_zero _ (hV g⁻¹ v hv))

end ThomPoint

section Sum

variable {V₁ V₂ W₁ W₂ : Submodule ℝ E}

/-- The subspace `V₁ ⊕ V₂` of `E ⊕ E`. -/
def sumSubspace (V₁ V₂ : Submodule ℝ E) : Submodule ℝ (PiLp 2 fun _ : Fin 2 => E) where
  carrier := {x | x 0 ∈ V₁ ∧ x 1 ∈ V₂}
  add_mem' hx hy := ⟨add_mem hx.1 hy.1, add_mem hx.2 hy.2⟩
  zero_mem' := ⟨zero_mem V₁, zero_mem V₂⟩
  smul_mem' c _ hx := ⟨V₁.smul_mem c hx.1, V₂.smul_mem c hx.2⟩

end Sum

/-- A family of maps `k_p : T → Y`, `p ∈ T_{V,W}`, that is continuous on the Thom spaces: for a
compact set `K` of linear isometries, `(p, t) ↦ k_p(t)` is continuous on the product of `T` and the
part of the Thom space over `K`, with `∞` going to the base point. -/
def IsThomContinuous {V : Submodule ℝ E} {W : Submodule ℝ F} {T Y : Type} [TopologicalSpace T]
    [TopologicalSpace Y] (y₀ : Y) (k : ThomPoint V W → T → Y) : Prop :=
  ∀ K : Set (LinearIsometrySpace E F), IsCompact K →
    Continuous fun q : OnePoint {p : ThomPoint V W // p.isometry ∈ K} × T =>
      q.1.elim y₀ fun p => k p.1 q.2

end ThomPoint

variable {G : Type} [Group G] [TopologicalSpace G]
  {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℝ U]

/-- The diagonal action of `G` on `Uⁿ`. -/
def diagonalAct (𝒰 : GUniverse G U) (n : ℕ) :
    G →* ((PiLp 2 fun _ : Fin n => U) ≃ₗᵢ[ℝ] PiLp 2 fun _ : Fin n => U) where
  toFun g := LinearIsometryEquiv.piLpCongrRight 2 fun _ => 𝒰.act g
  map_one' := LinearIsometryEquiv.ext fun x => PiLp.ext fun i =>
    congrArg (fun e : U ≃ₗᵢ[ℝ] U => e (x i)) (map_one 𝒰.act)
  map_mul' g h := LinearIsometryEquiv.ext fun x => PiLp.ext fun i =>
    congrArg (fun e : U ≃ₗᵢ[ℝ] U => e (x i)) (map_mul 𝒰.act g h)

/-- An `𝕃`-prespectrum: a `G`-prespectrum `X` with an action of the linear isometries `U → U`. A pair
`(f, w)` gives a map `X_V → X_W`, the structure map at `w` after the action of `f`. The action is
associative, extends the structure maps, is continuous, and is equivariant for the conjugation of
linear isometries by `G`.
See more: Mandell–May, Definition I.7.4.
See more: Mandell–May, §IV.5, prose (p. 68).
Catalogue: ht-con-equivariant-l-prespectra-and-l-spectra-the-categories-p-g-l. -/
structure GLPrespectrum (𝒰 : GUniverse G U) extends GPrespectrum.{0, 0, 0} 𝒰 where
  /-- The map `X_V → X_W` of `(f, w)`. -/
  isom : ∀ {V W : 𝒰.indexingSet}, ThomPoint V.1 W.1 → space V → space W
  isom_base : ∀ {V W : 𝒰.indexingSet} (p : ThomPoint V.1 W.1), isom p (base V) = base W
  isom_translation : ∀ {V W : 𝒰.indexingSet} (h : V.1 ≤ W.1) (a : ↥(W.1 ⊓ V.1ᗮ)) x,
    isom (.translation h a) x = structureMap V W h (x, .some a)
  isom_comp : ∀ {V W Z : 𝒰.indexingSet} (q : ThomPoint W.1 Z.1) (p : ThomPoint V.1 W.1) x,
    isom (q.comp p) x = isom q (isom p x)
  isom_conj : ∀ {V W : 𝒰.indexingSet} (g : G) (p : ThomPoint V.1 W.1) x,
    isom (p.conj 𝒰.act 𝒰.act V.2.2 W.2.2 g) (act V g x) = act W g (isom p x)
  continuous_isom : ∀ V W : 𝒰.indexingSet,
    IsThomContinuous (base W) fun (p : ThomPoint V.1 W.1) (x : space V) => isom p x

namespace GLPrespectrum

variable {𝒰 : GUniverse G U}

/-- A map of `𝕃`-prespectra, nonequivariant: a map of prespectra that commutes with the linear
isometries. -/
@[ext]
structure Hom (X Y : GLPrespectrum 𝒰) where
  /-- The underlying map of prespectra. -/
  toHom : X.toPrespectrum ⟶ Y.toPrespectrum
  map_isom : ∀ {V W : 𝒰.indexingSet} (p : ThomPoint V.1 W.1) x,
    toHom.map W (X.isom p x) = Y.isom p (toHom.map V x)

/-- The category `𝒫_G[𝕃]` of `𝕃`-prespectra and nonequivariant maps.
See more: Mandell–May, §IV.5, prose (p. 68).
Catalogue: ht-con-equivariant-l-prespectra-and-l-spectra-the-categories-p-g-l. -/
instance : Category (GLPrespectrum 𝒰) where
  Hom := Hom
  id X := ⟨𝟙 X.toPrespectrum, fun _ _ => rfl⟩
  comp f g := ⟨f.toHom ≫ g.toHom, fun {V W} p x =>
    (congrArg (g.toHom.map W) (f.map_isom p x)).trans (g.map_isom p _)⟩

end GLPrespectrum

variable {𝒰 : GUniverse G U}

variable (𝒰) in
/-- The category `𝒮_G[𝕃]` of `𝕃`-spectra and nonequivariant maps: an `𝕃`-spectrum is an
`𝕃`-prespectrum that is a spectrum.
See more: Mandell–May, Lemma I.7.5.
See more: Mandell–May, §IV.5, prose (p. 68).
Catalogue: ht-con-equivariant-l-prespectra-and-l-spectra-the-categories-p-g-l. -/
abbrev GLSpectrum : Type 1 :=
  ObjectProperty.FullSubcategory fun X : GLPrespectrum 𝒰 => Prespectrum.IsSpectrum X.toPrespectrum

end ComplementaryLemmas
