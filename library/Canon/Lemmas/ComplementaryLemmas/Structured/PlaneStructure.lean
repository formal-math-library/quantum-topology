import Canon.Lemmas.ComplementaryLemmas.Structured.Constant
import Canon.Lemmas.ComplementaryLemmas.Structured.Plane
import Canon.Lemmas.Manifold.InclusionSite

/-!
# Constant structures on neighbourhoods in the plane

Halations in the plane `ℝ × ℝ`, their constant structures, and the identifications of these along
diffeomorphisms of the plane.

* `planeStructure`: the constant structure with value `c` on a halation in the plane.
* `planeRestriction`: its identification, by an isomorphism of `C`, with the restriction of another
  one along a germ that is given by a diffeomorphism of the plane.
* `agreeOn_plane`, `factors_plane`: composites of such identifications agree when the
  diffeomorphisms do near the manifold and the isomorphisms do in `C`.
-/

open CategoryTheory Opposite SmoothManifoldCat SmoothManifoldCat.CoorientedHalation Set Manifold
open TopologicalSpace
open scoped ContDiff Topology

universe v u

noncomputable section

namespace ComplementaryLemmas.Structured

/-- The plane `ℝ × ℝ` as a smooth manifold. -/
abbrev planeCat : SmoothManifoldCat := ⟨ℝ × ℝ, ℝ × ℝ, 𝓘(ℝ, ℝ × ℝ), ℝ × ℝ⟩

/-- The plane as a `2`-manifold without boundary. -/
def plane : ManifoldWithInclusions.{0} 2 := ⟨EuclideanSpace ℝ (Fin 2)⟩

/-- The coordinates of the plane. -/
def coordinates : (ℝ × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm.trans (EuclideanSpace.equiv (Fin 2) ℝ).symm

/-- A diffeomorphism of `ℝ × ℝ` as a morphism of the plane. -/
def planeHom (Φ : Diffeomorph 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) (ℝ × ℝ) ∞) : plane ⟶ plane :=
  let Ψ : Diffeomorph (𝓡 2) (𝓡 2) (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) ∞ :=
    (coordinates.symm.toDiffeomorph.trans Φ).trans coordinates.toDiffeomorph
  ⟨Ψ, Ψ.toHomeomorph.isOpenEmbedding, Ψ.isLocalDiffeomorph⟩

theorem planeHom_apply (Φ : Diffeomorph 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) (ℝ × ℝ) ∞) (y : ℝ × ℝ) :
    ManifoldWithInclusions.Hom.toFun (planeHom Φ) (coordinates y) = coordinates (Φ y) :=
  congrArg (fun z => coordinates (Φ z)) (coordinates.symm_apply_apply y)

variable {C : Type u} [Category.{v} C] {X X₀ X₁ X₂ X₃ : SmoothManifoldCat}

/-- The halation of `X` in the plane that a cooriented embedding in it gives. -/
abbrev planeHalation (e : InteriorEmbedding X planeCat) (hd : e.dim = 2) (o : e.Coorientation) :
    X.CoorientedHalation 2 :=
  ⟨planeCat, e, hd, o⟩

/-- The constant structure with value `c` on a halation in the plane. -/
def planeStructure (e : InteriorEmbedding X planeCat) (hd : e.dim = 2) (o : e.Coorientation)
    (c : C) : (planeHalation e hd o).FStructure (constant 2 C) where
  M := plane
  s := c
  toFun x := coordinates (e.toFun x)
  germ := ⟨⟨⊤, subset_univ _, by simp [ModelWithCorners.interior_eq_univ]⟩,
    ⟨fun y => coordinates y, isSmoothEmbedding_diffeomorph_of_equiv coordinates ⊤
      coordinates.toDiffeomorph, by simp [ModelWithCorners.interior_eq_univ]⟩, fun _ => rfl⟩

variable {e₀ : InteriorEmbedding X₀ planeCat} {hd₀ : e₀.dim = 2} {o₀ : e₀.Coorientation}
  {e₁ : InteriorEmbedding X₁ planeCat} {hd₁ : e₁.dim = 2} {o₁ : e₁.Coorientation}
  {e₂ : InteriorEmbedding X₂ planeCat} {hd₂ : e₂.dim = 2} {o₂ : e₂.Coorientation}
  {e₃ : InteriorEmbedding X₃ planeCat} {hd₃ : e₃.dim = 2} {o₃ : e₃.Coorientation}

/-- The constant structure `c` is by `p` the restriction of the constant structure `c'` along a
germ that is given by a diffeomorphism of the plane. -/
def planeRestriction {φ : X₀.M → X₁.M}
    {g : (planeHalation e₀ hd₀ o₀).Germ planeCat (e₁.toFun ∘ φ)}
    (Φ : Diffeomorph 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) (ℝ × ℝ) ∞)
    (hg : ∀ y, g.toEmb.toFun y = Φ y.1) {c c' : C} (p : c ≅ c') :
    FStructure.Restriction (planeStructure e₀ hd₀ o₀ c) (planeStructure e₁ hd₁ o₁ c') g where
  U := plane
  i := 𝟙 plane
  j := planeHom Φ
  range_subset := fun y _ => ⟨y, rfl⟩
  germ_comm := by
    intro u y _ h₂ _ h
    obtain rfl : u = coordinates y := h
    exact (planeHom_apply Φ y).trans (congrArg coordinates (hg ⟨y, h₂⟩).symm)
  iso := p

/-- An open subset of `ℝ × ℝ`, in the plane. -/
def planeOpens (V : Opens (ℝ × ℝ)) : Opens plane :=
  ⟨coordinates.symm ⁻¹' V, V.isOpen.preimage coordinates.symm.continuous⟩

theorem coordinates_mem_planeOpens {V : Opens (ℝ × ℝ)} {y : ℝ × ℝ} :
    (coordinates y : plane) ∈ planeOpens V ↔ y ∈ V := by
  change coordinates.symm (coordinates y) ∈ V ↔ y ∈ V
  rw [coordinates.symm_apply_apply]

theorem ofOpensHom_comp_ext {V : Opens (ℝ × ℝ)} {f f' : plane ⟶ plane}
    (h : ∀ y ∈ V, ManifoldWithInclusions.Hom.toFun f (coordinates y) =
      ManifoldWithInclusions.Hom.toFun f' (coordinates y)) :
    ManifoldWithInclusions.ofOpensHom plane (planeOpens V) ≫ f =
      ManifoldWithInclusions.ofOpensHom plane (planeOpens V) ≫ f' := by
  refine ManifoldWithInclusions.Hom.ext (funext fun ⟨y, hy⟩ => ?_)
  obtain ⟨z, rfl⟩ := coordinates.surjective y
  exact h z (coordinates_mem_planeOpens.1 hy)

theorem planeHom_comp_apply (Φ Ψ : Diffeomorph 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) (ℝ × ℝ) ∞)
    (y : ℝ × ℝ) :
    ManifoldWithInclusions.Hom.toFun (planeHom Φ ≫ planeHom Ψ) (coordinates y) =
      coordinates (Ψ (Φ y)) :=
  (congrArg _ (planeHom_apply Φ y)).trans (planeHom_apply Ψ (Φ y))

/-- Two ways to compose identifications along diffeomorphisms of the plane agree when the
diffeomorphisms do near the manifold and the isomorphisms do in `C`. -/
theorem agreeOn_plane {φ₁ : X₀.M → X₁.M} {φ₂ : X₀.M → X₂.M} {ψ₁ : X₁.M → X₃.M} {ψ₂ : X₂.M → X₃.M}
    {g₁ : (planeHalation e₀ hd₀ o₀).Germ planeCat (e₁.toFun ∘ φ₁)}
    {g₂ : (planeHalation e₀ hd₀ o₀).Germ planeCat (e₂.toFun ∘ φ₂)}
    {χ₁ : (planeHalation e₁ hd₁ o₁).Germ planeCat (e₃.toFun ∘ ψ₁)}
    {χ₂ : (planeHalation e₂ hd₂ o₂).Germ planeCat (e₃.toFun ∘ ψ₂)}
    {Φ₁ Ψ₁ Φ₂ Ψ₂ : Diffeomorph 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) (ℝ × ℝ) ∞}
    {hg₁ : ∀ y, g₁.toEmb.toFun y = Φ₁ y.1} {hχ₁ : ∀ y, χ₁.toEmb.toFun y = Ψ₁ y.1}
    {hg₂ : ∀ y, g₂.toEmb.toFun y = Φ₂ y.1} {hχ₂ : ∀ y, χ₂.toEmb.toFun y = Ψ₂ y.1}
    {a b b' c : C} {p₁ : a ≅ b} {q₁ : b ≅ c} {p₂ : a ≅ b'} {q₂ : b' ≅ c}
    (V : Opens (ℝ × ℝ)) (hV : range e₀.toFun ⊆ V) (h : ∀ y ∈ V, Ψ₁ (Φ₁ y) = Ψ₂ (Φ₂ y))
    (hp : p₁ ≪≫ q₁ = p₂ ≪≫ q₂) :
    FStructure.Restriction.AgreeOn
      (planeRestriction (hd₀ := hd₀) (o₀ := o₀) (hd₁ := hd₁) (o₁ := o₁) Φ₁ hg₁ p₁)
      (planeRestriction (hd₁ := hd₃) (o₁ := o₃) Ψ₁ hχ₁ q₁)
      (planeRestriction (hd₁ := hd₂) (o₁ := o₂) Φ₂ hg₂ p₂)
      (planeRestriction Ψ₂ hχ₂ q₂) := by
  let k := ManifoldWithInclusions.ofOpensHom plane (planeOpens V)
  refine agreeOn_of_eq k (k ≫ planeHom Φ₁) k (k ≫ planeHom Φ₂) (Category.comp_id _).symm
    (Category.comp_id _).symm rfl (ofOpensHom_comp_ext (f := planeHom Φ₁ ≫ planeHom Ψ₁)
      (f' := planeHom Φ₂ ≫ planeHom Ψ₂) fun y hy => ?_) ?_ hp
  · rw [planeHom_comp_apply, planeHom_comp_apply, h y hy]
  rintro _ ⟨x, rfl⟩
  exact ⟨⟨coordinates (e₀.toFun x), coordinates_mem_planeOpens.2 (hV ⟨x, rfl⟩)⟩, rfl⟩

/-- An identification along a diffeomorphism of the plane is the composite of two others when the
diffeomorphism is near the manifold and the isomorphism is in `C`. -/
theorem factors_plane {φ : X₀.M → X₁.M} {ψ : X₁.M → X₂.M} {θ : X₀.M → X₂.M}
    {g : (planeHalation e₀ hd₀ o₀).Germ planeCat (e₁.toFun ∘ φ)}
    {χ : (planeHalation e₁ hd₁ o₁).Germ planeCat (e₂.toFun ∘ ψ)}
    {κ : (planeHalation e₀ hd₀ o₀).Germ planeCat (e₂.toFun ∘ θ)}
    {Φ Ψ Ω : Diffeomorph 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) (ℝ × ℝ) ∞}
    {hg : ∀ y, g.toEmb.toFun y = Φ y.1} {hχ : ∀ y, χ.toEmb.toFun y = Ψ y.1}
    {hκ : ∀ y, κ.toEmb.toFun y = Ω y.1} {a b c : C} {p : a ≅ b} {q : b ≅ c} {r : a ≅ c}
    (V : Opens (ℝ × ℝ)) (hV : range e₀.toFun ⊆ V) (h : ∀ y ∈ V, Ψ (Φ y) = Ω y)
    (hp : p ≪≫ q = r) :
    FStructure.Restriction.Factors
      (planeRestriction (hd₀ := hd₀) (o₀ := o₀) (hd₁ := hd₁) (o₁ := o₁) Φ hg p)
      (planeRestriction (hd₁ := hd₂) (o₁ := o₂) Ψ hχ q) (planeRestriction Ω hκ r) := by
  let k := ManifoldWithInclusions.ofOpensHom plane (planeOpens V)
  refine factors_of_eq k (k ≫ planeHom Φ) k (Category.comp_id _).symm rfl
    (ofOpensHom_comp_ext (f := planeHom Φ ≫ planeHom Ψ) (f' := planeHom Ω) fun y hy => ?_) ?_ hp
  · rw [planeHom_comp_apply, planeHom_apply, h y hy]
  rintro _ ⟨x, rfl⟩
  exact ⟨⟨coordinates (e₀.toFun x), coordinates_mem_planeOpens.2 (hV ⟨x, rfl⟩)⟩, rfl⟩

end ComplementaryLemmas.Structured
