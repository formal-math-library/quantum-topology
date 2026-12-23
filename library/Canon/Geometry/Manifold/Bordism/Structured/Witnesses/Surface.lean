import Canon.Geometry.Manifold.Bordism.Haloed.Witnesses.Surface
import Canon.Geometry.Manifold.Bordism.Structured.Witnesses.Flat

/-!
# Flat bundles around manifolds in a surface

Every manifold in a surface `Y` without boundary has the trivial flat `G`-bundle on `Y` as a
structure on its halation. Over the germ of a diffeomorphism of `Y` the elements of `G` identify
these bundles.
-/

open Set Topology Manifold CategoryTheory TopologicalSpace Opposite SmoothManifoldCat
open SmoothManifoldCat.CoorientedHalation AdditionalLemmas.FlatBundle
open scoped ContDiff

noncomputable section

namespace AdditionalLemmas.HaloSurface

variable {G : Type} [Group G] {Y : SmoothManifoldCat} (S : HaloSurface Y)
  {X₀ X₁ X₂ X₃ : SmoothManifoldCat} {e₀ : InteriorEmbedding X₀ Y} {e₁ : InteriorEmbedding X₁ Y}
  {e₂ : InteriorEmbedding X₂ Y} {e₃ : InteriorEmbedding X₃ Y} {hd₀ : e₀.dim = 2} {hd₁ : e₁.dim = 2}
  {hd₂ : e₂.dim = 2} {hd₃ : e₃.dim = 2} {co₀ : e₀.Coorientation} {co₁ : e₁.Coorientation}
  {co₂ : e₂.Coorientation} {co₃ : e₃.Coorientation} {φ₁ : X₀.M → X₁.M} {φ₂ : X₀.M → X₂.M}
  {ψ₁ : X₁.M → X₃.M} {ψ₂ : X₂.M → X₃.M} {θ : X₀.M → X₃.M}

/-- The trivial flat `G`-bundle on the surface around a manifold in it. -/
def bundle (G : Type) [Group G] {X : SmoothManifoldCat} (e : InteriorEmbedding X Y)
    (hd : e.dim = 2) (co : e.Coorientation) :
    (⟨Y, e, hd, co⟩ : X.CoorientedHalation 2).FStructure (bundles G 2) where
  M := S.M
  s := trivial G _
  toFun x := S.toDiffeo (e.toFun x)
  germ := ⟨⟨⊤, subset_univ _, fun y _ => S.mem_interior y⟩, S.emb, fun _ => S.emb_apply _⟩

/-- The map of trivial bundles over the germ of a diffeomorphism `D` that is given by the element
`a` of `G`. -/
def along (g : (⟨Y, e₀, hd₀, co₀⟩ : X₀.CoorientedHalation 2).Germ Y (e₁.toFun ∘ φ₁))
    (D : Diffeomorph Y.I Y.I Y.M Y.M ∞)
    (hg : ∀ (y : Y.M) (h : y ∈ g.nbhd.1), g.toEmb.toFun ⟨y, h⟩ = D y) (a : G) :
    (S.bundle G e₀ hd₀ co₀).Restriction
      (h' := (⟨Y, e₁, hd₁, co₁⟩ : X₁.CoorientedHalation 2)) (S.bundle G e₁ hd₁ co₁) g where
  U := S.M
  i := 𝟙 _
  j := S.move D
  range_subset := fun x _ => ⟨x, rfl⟩
  germ_comm u y h₁ h₂ _ hu := by
    have hu' : u = S.toDiffeo y := hu.trans (S.emb_apply ⟨y, h₁⟩)
    refine Eq.trans ?_ (S.emb_apply _).symm
    change S.toDiffeo (D (S.toDiffeo.symm u)) = S.toDiffeo (g.toEmb.toFun ⟨y, h₂⟩)
    rw [hu', hg, Diffeomorph.symm_apply_apply]
  iso := const _ a

/-- Two ways round a square of diffeomorphisms agree when the diffeomorphisms do near the manifold
and the elements of `G` do. -/
theorem agreeOn_along
    (g₁ : (⟨Y, e₀, hd₀, co₀⟩ : X₀.CoorientedHalation 2).Germ Y (e₁.toFun ∘ φ₁))
    (g₂ : (⟨Y, e₀, hd₀, co₀⟩ : X₀.CoorientedHalation 2).Germ Y (e₂.toFun ∘ φ₂))
    (χ₁ : (⟨Y, e₁, hd₁, co₁⟩ : X₁.CoorientedHalation 2).Germ Y (e₃.toFun ∘ ψ₁))
    (χ₂ : (⟨Y, e₂, hd₂, co₂⟩ : X₂.CoorientedHalation 2).Germ Y (e₃.toFun ∘ ψ₂))
    {C₁ C₂ D₁ D₂ : Diffeomorph Y.I Y.I Y.M Y.M ∞} {a₁ a₂ b₁ b₂ : G}
    (hg₁ : ∀ (y : Y.M) (h : y ∈ g₁.nbhd.1), g₁.toEmb.toFun ⟨y, h⟩ = C₁ y)
    (hg₂ : ∀ (y : Y.M) (h : y ∈ g₂.nbhd.1), g₂.toEmb.toFun ⟨y, h⟩ = C₂ y)
    (hχ₁ : ∀ (y : Y.M) (h : y ∈ χ₁.nbhd.1), χ₁.toEmb.toFun ⟨y, h⟩ = D₁ y)
    (hχ₂ : ∀ (y : Y.M) (h : y ∈ χ₂.nbhd.1), χ₂.toEmb.toFun ⟨y, h⟩ = D₂ y)
    (O : Opens Y.M) (hO : range e₀.toFun ⊆ O) (hc : ∀ y ∈ O, D₁ (C₁ y) = D₂ (C₂ y))
    (ha : b₁ * a₁ = b₂ * a₂) :
    FStructure.Restriction.AgreeOn (S.along (hd₁ := hd₁) (co₁ := co₁) g₁ C₁ hg₁ a₁)
      (S.along (hd₁ := hd₃) (co₁ := co₃) χ₁ D₁ hχ₁ b₁)
      (S.along (hd₁ := hd₂) (co₁ := co₂) g₂ C₂ hg₂ a₂)
      (S.along (hd₁ := hd₃) (co₁ := co₃) χ₂ D₂ hχ₂ b₂) :=
  agreeOn_of_value (U := S.region O) (S.regionHom O) (S.regionHom O ≫ S.move C₁) (S.regionHom O)
    (S.regionHom O ≫ S.move C₂) rfl rfl rfl (S.regionHom_comp_eq hc)
    (fun _ ⟨x, hx⟩ => hx ▸ S.mem_range_regionHom (hO ⟨x, rfl⟩)) fun _ => ha

/-- The map of bundles over a composite of diffeomorphisms is the composite when the diffeomorphisms
agree near the manifold and the elements of `G` multiply. -/
theorem factors_along
    (g : (⟨Y, e₀, hd₀, co₀⟩ : X₀.CoorientedHalation 2).Germ Y (e₁.toFun ∘ φ₁))
    (χ : (⟨Y, e₁, hd₁, co₁⟩ : X₁.CoorientedHalation 2).Germ Y (e₃.toFun ∘ ψ₁))
    (κ : (⟨Y, e₀, hd₀, co₀⟩ : X₀.CoorientedHalation 2).Germ Y (e₃.toFun ∘ θ))
    {C D E : Diffeomorph Y.I Y.I Y.M Y.M ∞} {a b c : G}
    (hg : ∀ (y : Y.M) (h : y ∈ g.nbhd.1), g.toEmb.toFun ⟨y, h⟩ = C y)
    (hχ : ∀ (y : Y.M) (h : y ∈ χ.nbhd.1), χ.toEmb.toFun ⟨y, h⟩ = D y)
    (hκ : ∀ (y : Y.M) (h : y ∈ κ.nbhd.1), κ.toEmb.toFun ⟨y, h⟩ = E y)
    (O : Opens Y.M) (hO : range e₀.toFun ⊆ O) (hc : ∀ y ∈ O, D (C y) = E y) (ha : b * a = c) :
    (S.along (hd₁ := hd₁) (co₁ := co₁) g C hg a).Factors
      (S.along (hd₁ := hd₃) (co₁ := co₃) χ D hχ b)
      (S.along (hd₁ := hd₃) (co₁ := co₃) κ E hκ c) :=
  factors_of_value (U := S.region O) (S.regionHom O) (S.regionHom O ≫ S.move C) (S.regionHom O) rfl
    rfl (S.regionHom_comp_eq_move hc)
    (fun _ ⟨x, hx⟩ => hx ▸ S.mem_range_regionHom (hO ⟨x, rfl⟩)) fun _ => ha

end AdditionalLemmas.HaloSurface
