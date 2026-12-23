import Canon.Geometry.Manifold.Bordism.Haloed.Witnesses.Square
import Canon.Geometry.Manifold.Bordism.Haloed.Witnesses.Surface
import Canon.Geometry.Manifold.Bordism.Structured
import Mathlib.CategoryTheory.Bicategory.Functor.LocallyDiscrete
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-!
# Framings around manifolds in the plane

A framing of a `d`-manifold gives the coordinates of its tangent vectors. It is restricted along
inclusions. On the plane there are the constant framings, one for each linear automorphism, and an
affine map takes one of them to another. Every manifold in the plane has the constant framings as
structures on its halation.
-/

open Set Topology Manifold CategoryTheory TopologicalSpace Opposite SmoothManifoldCat
open SmoothManifoldCat.CoorientedHalation HaloedBordism.PointInterval
open scoped ContDiff

noncomputable section

namespace AdditionalLemmas.Framed

variable {d : ℕ}

/-- A framing of a manifold without boundary: the coordinates of its tangent vectors. -/
@[ext]
structure Framing (M : ManifoldWithInclusions.{0} d) where
  coord : TangentBundle (𝓡 d) M → EuclideanSpace ℝ (Fin d)
  contMDiff : ContMDiff (𝓡 d).tangent 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) ∞ coord
  exists_equiv : ∀ x : M, ∃ L : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d),
    ∀ v : EuclideanSpace ℝ (Fin d), coord ⟨x, v⟩ = L v

/-- The restriction of a framing. -/
def Framing.restrict {U M : ManifoldWithInclusions.{0} d} (i : U ⟶ M) (θ : Framing M) :
    Framing U where
  coord := θ.coord ∘ tangentMap (𝓡 d) (𝓡 d) (ManifoldWithInclusions.Hom.toFun i)
  contMDiff := θ.contMDiff.comp (ContMDiff.contMDiff_tangentMap (n := ∞)
    (ManifoldWithInclusions.Hom.isLocalDiffeomorph i).contMDiff le_rfl)
  exists_equiv x := by
    obtain ⟨L, hL⟩ := θ.exists_equiv (ManifoldWithInclusions.Hom.toFun i x)
    have hi := ManifoldWithInclusions.Hom.isLocalDiffeomorph i x
    exact ⟨(hi.mfderivToContinuousLinearEquiv (by simp)).trans L, fun v => hL _⟩

/-- The restriction of a framing along the identity. -/
theorem Framing.restrict_id {M : ManifoldWithInclusions.{0} d} (θ : Framing M) :
    θ.restrict (𝟙 M) = θ :=
  Framing.ext (congrArg (θ.coord ∘ ·) (tangentMap_id (I := 𝓡 d) (M := M)))

/-- The presheaf of framings. -/
def framings (d : ℕ) : (ManifoldWithInclusions.{0} d)ᵒᵖ ⥤ Type where
  obj M := Framing M.unop
  map i := ↾Framing.restrict i.unop
  map_id M := by
    ext θ : 3
    exact θ.restrict_id
  map_comp i j := by
    ext θ : 3
    have h {U M : ManifoldWithInclusions.{0} d} (i : U ⟶ M) :
        MDifferentiable (𝓡 d) (𝓡 d) (ManifoldWithInclusions.Hom.toFun i) :=
      (ManifoldWithInclusions.Hom.isLocalDiffeomorph i).contMDiff.mdifferentiable (by simp)
    exact Framing.ext (congrArg (θ.coord ∘ ·) (tangentMap_comp (h i.unop) (h j.unop)))

/-- Framings as structures on manifolds. -/
abbrev framed (d : ℕ) :
    Pseudofunctor (LocallyDiscrete (ManifoldWithInclusions.{0} d)ᵒᵖ) Cat.{0, 0} :=
  (framings d ⋙ typeToCat).toPseudofunctor'

section Agree

variable {X₀ X₁ X₂ X₃ : SmoothManifoldCat} {h₀ : X₀.CoorientedHalation d}
  {h₁ : X₁.CoorientedHalation d} {h₂ : X₂.CoorientedHalation d} {h₃ : X₃.CoorientedHalation d}
  {φ₁ : X₀.M → X₁.M} {φ₂ : X₀.M → X₂.M} {ψ₁ : X₁.M → X₃.M} {ψ₂ : X₂.M → X₃.M} {θ : X₀.M → X₃.M}
  {ρ : h₀.FStructure (framed d)} {σ₁ : h₁.FStructure (framed d)} {σ₂ : h₂.FStructure (framed d)}
  {τ : h₃.FStructure (framed d)} {g₁ : h₀.Germ h₁.Y (h₁.emb.toFun ∘ φ₁)}
  {g₂ : h₀.Germ h₂.Y (h₂.emb.toFun ∘ φ₂)} {χ₁ : h₁.Germ h₃.Y (h₃.emb.toFun ∘ ψ₁)}
  {χ₂ : h₂.Germ h₃.Y (h₃.emb.toFun ∘ ψ₂)} {κ : h₀.Germ h₃.Y (h₃.emb.toFun ∘ θ)}

/-- Maps of framings are determined by the maps of halations beneath them. -/
theorem agreeOn (s₁ : ρ.Restriction σ₁ g₁) (r₁ : σ₁.Restriction τ χ₁) (s₂ : ρ.Restriction σ₂ g₂)
    (r₂ : σ₂.Restriction τ χ₂) {U : ManifoldWithInclusions.{0} d} (k₁ : U ⟶ s₁.U) (k₂ : U ⟶ r₁.U)
    (k₃ : U ⟶ s₂.U) (k₄ : U ⟶ r₂.U) (e₁ : k₁ ≫ s₁.j = k₂ ≫ r₁.i) (e₂ : k₃ ≫ s₂.j = k₄ ≫ r₂.i)
    (eρ : k₁ ≫ s₁.i = k₃ ≫ s₂.i) (eτ : k₂ ≫ r₁.j = k₄ ≫ r₂.j)
    (hU : range ρ.toFun ⊆ range (ManifoldWithInclusions.Hom.toFun (k₁ ≫ s₁.i))) :
    FStructure.Restriction.AgreeOn s₁ r₁ s₂ r₂ :=
  ⟨U, k₁, k₂, k₃, k₄, e₁, e₂, eρ, eτ, hU, Iso.ext (Pseudofunctor.typeToCat_hom_eq _ _)⟩

/-- A map of framings factors as soon as the map of halations beneath it does. -/
theorem factors (s : ρ.Restriction σ₁ g₁) (r : σ₁.Restriction τ χ₁) (t : ρ.Restriction τ κ)
    {U : ManifoldWithInclusions.{0} d} (k₁ : U ⟶ s.U) (k₂ : U ⟶ r.U) (k₃ : U ⟶ t.U)
    (e : k₁ ≫ s.j = k₂ ≫ r.i) (eρ : k₁ ≫ s.i = k₃ ≫ t.i) (eτ : k₂ ≫ r.j = k₃ ≫ t.j)
    (hU : range ρ.toFun ⊆ range (ManifoldWithInclusions.Hom.toFun (k₁ ≫ s.i))) : s.Factors r t :=
  ⟨U, k₁, k₂, k₃, e, eρ, eτ, hU, Iso.ext (Pseudofunctor.typeToCat_hom_eq _ _)⟩

end Agree

section Plane

/-- The constant framing of the plane with the coordinates `R`. -/
def constant (R : (ℝ × ℝ) ≃L[ℝ] ℝ × ℝ) : Framing plane.M where
  coord p := planeCoord (R (planeCoord.symm p.2))
  contMDiff := ((planeCoord.symm.trans R).trans planeCoord).contDiff.contMDiff.comp
    (contMDiff_snd_tangentBundle_modelSpace (EuclideanSpace ℝ (Fin 2)) (𝓡 2))
  exists_equiv _ := ⟨(planeCoord.symm.trans R).trans planeCoord, fun _ => rfl⟩

/-- An affine map of the plane with linear part `A` takes the constant framing with the coordinates
`R ∘ A` to that with the coordinates `R`. -/
theorem restrict_constant {D : Diffeomorph 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) (ℝ × ℝ) ∞}
    {A : (ℝ × ℝ) ≃L[ℝ] ℝ × ℝ} {c : ℝ × ℝ} (hD : ∀ y, D y = A y + c) (R : (ℝ × ℝ) ≃L[ℝ] ℝ × ℝ) :
    (constant R).restrict (plane.move D) = constant (A.trans R) := by
  refine Framing.ext (funext fun p => ?_)
  let L : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (planeCoord.symm.trans A).trans planeCoord
  have h : ManifoldWithInclusions.Hom.toFun (plane.move D) = fun x => L x + planeCoord c :=
    funext fun x => (congrArg planeCoord (hD _)).trans (map_add _ _ _)
  have h' (x v : EuclideanSpace ℝ (Fin 2)) :
      (mfderiv (𝓡 2) (𝓡 2) (fun x => L x + planeCoord c) x :
        EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) v = L v := by
    rw [mfderiv_eq_fderiv, fderiv_add_const, ContinuousLinearEquiv.fderiv]
    rfl
  refine (congrArg (fun f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) =>
    planeCoord (R (planeCoord.symm ((mfderiv (𝓡 2) (𝓡 2) f p.1 :
      EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) p.2)))) h).trans ?_
  exact congrArg (fun v => planeCoord (R v)) ((congrArg planeCoord.symm (h' p.1 p.2)).trans
    (planeCoord.symm_apply_apply _))

variable {X₀ X₁ X₂ X₃ : SmoothManifoldCat} {e₀ : InteriorEmbedding X₀ (vecCat (ℝ × ℝ))}
  {e₁ : InteriorEmbedding X₁ (vecCat (ℝ × ℝ))} {e₂ : InteriorEmbedding X₂ (vecCat (ℝ × ℝ))}
  {e₃ : InteriorEmbedding X₃ (vecCat (ℝ × ℝ))} {hd₀ : e₀.dim = 2} {hd₁ : e₁.dim = 2}
  {hd₂ : e₂.dim = 2} {hd₃ : e₃.dim = 2} {co₀ : e₀.Coorientation} {co₁ : e₁.Coorientation}
  {co₂ : e₂.Coorientation} {co₃ : e₃.Coorientation} {φ₁ : X₀.M → X₁.M} {φ₂ : X₀.M → X₂.M}
  {ψ₁ : X₁.M → X₃.M} {ψ₂ : X₂.M → X₃.M} {θ : X₀.M → X₃.M} {R₀ R₁ R₂ R₃ : (ℝ × ℝ) ≃L[ℝ] ℝ × ℝ}

/-- The constant framing around a manifold in the plane. -/
def around (R : (ℝ × ℝ) ≃L[ℝ] ℝ × ℝ) {X : SmoothManifoldCat}
    (e : InteriorEmbedding X (vecCat (ℝ × ℝ))) (hd : e.dim = 2) (co : e.Coorientation) :
    (⟨vecCat (ℝ × ℝ), e, hd, co⟩ : X.CoorientedHalation 2).FStructure (framed 2) where
  M := plane.M
  s := ⟨constant R⟩
  toFun x := plane.toDiffeo (e.toFun x)
  germ := ⟨⟨⊤, subset_univ _, fun y _ => plane.mem_interior y⟩, plane.emb,
    fun _ => plane.emb_apply _⟩

/-- The map of constant framings over the germ of a diffeomorphism `D` that takes one to the
other. -/
def along (g : (⟨vecCat (ℝ × ℝ), e₀, hd₀, co₀⟩ : X₀.CoorientedHalation 2).Germ (vecCat (ℝ × ℝ))
      (e₁.toFun ∘ φ₁)) (D : Diffeomorph 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) (ℝ × ℝ) ∞)
    (hg : ∀ (y : ℝ × ℝ) (h : y ∈ g.nbhd.1), g.toEmb.toFun ⟨y, h⟩ = D y)
    (hD : (constant R₁).restrict (plane.move D) = constant R₀) :
    (around R₀ e₀ hd₀ co₀).Restriction
      (h' := (⟨vecCat (ℝ × ℝ), e₁, hd₁, co₁⟩ : X₁.CoorientedHalation 2)) (around R₁ e₁ hd₁ co₁)
      g where
  U := plane.M
  i := 𝟙 _
  j := plane.move D
  range_subset := fun x _ => ⟨x, rfl⟩
  germ_comm u y h₁ h₂ _ hu := by
    have hu' : u = plane.toDiffeo y := hu.trans (plane.emb_apply ⟨y, h₁⟩)
    refine Eq.trans ?_ (plane.emb_apply _).symm
    change plane.toDiffeo (D (plane.toDiffeo.symm u)) = plane.toDiffeo (g.toEmb.toFun ⟨y, h₂⟩)
    rw [hu', hg, Diffeomorph.symm_apply_apply]
  iso := eqToIso (congrArg (Discrete.mk (α := Framing plane.M))
    ((constant R₀).restrict_id.trans hD.symm))

/-- Two ways round a square of maps of framings agree when the diffeomorphisms beneath them do. -/
theorem agreeOn_along
    (g₁ : (⟨vecCat (ℝ × ℝ), e₀, hd₀, co₀⟩ : X₀.CoorientedHalation 2).Germ (vecCat (ℝ × ℝ))
      (e₁.toFun ∘ φ₁))
    (g₂ : (⟨vecCat (ℝ × ℝ), e₀, hd₀, co₀⟩ : X₀.CoorientedHalation 2).Germ (vecCat (ℝ × ℝ))
      (e₂.toFun ∘ φ₂))
    (χ₁ : (⟨vecCat (ℝ × ℝ), e₁, hd₁, co₁⟩ : X₁.CoorientedHalation 2).Germ (vecCat (ℝ × ℝ))
      (e₃.toFun ∘ ψ₁))
    (χ₂ : (⟨vecCat (ℝ × ℝ), e₂, hd₂, co₂⟩ : X₂.CoorientedHalation 2).Germ (vecCat (ℝ × ℝ))
      (e₃.toFun ∘ ψ₂))
    {C₁ C₂ D₁ D₂ : Diffeomorph 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) (ℝ × ℝ) ∞}
    (hg₁ : ∀ (y : ℝ × ℝ) (h : y ∈ g₁.nbhd.1), g₁.toEmb.toFun ⟨y, h⟩ = C₁ y)
    (hg₂ : ∀ (y : ℝ × ℝ) (h : y ∈ g₂.nbhd.1), g₂.toEmb.toFun ⟨y, h⟩ = C₂ y)
    (hχ₁ : ∀ (y : ℝ × ℝ) (h : y ∈ χ₁.nbhd.1), χ₁.toEmb.toFun ⟨y, h⟩ = D₁ y)
    (hχ₂ : ∀ (y : ℝ × ℝ) (h : y ∈ χ₂.nbhd.1), χ₂.toEmb.toFun ⟨y, h⟩ = D₂ y)
    (hC₁ : (constant R₁).restrict (plane.move C₁) = constant R₀)
    (hC₂ : (constant R₂).restrict (plane.move C₂) = constant R₀)
    (hD₁ : (constant R₃).restrict (plane.move D₁) = constant R₁)
    (hD₂ : (constant R₃).restrict (plane.move D₂) = constant R₂)
    (hc : ∀ y, D₁ (C₁ y) = D₂ (C₂ y)) :
    FStructure.Restriction.AgreeOn (along (hd₁ := hd₁) (co₁ := co₁) g₁ C₁ hg₁ hC₁)
      (along (hd₁ := hd₃) (co₁ := co₃) χ₁ D₁ hχ₁ hD₁)
      (along (hd₁ := hd₂) (co₁ := co₂) g₂ C₂ hg₂ hC₂)
      (along (hd₁ := hd₃) (co₁ := co₃) χ₂ D₂ hχ₂ hD₂) :=
  agreeOn _ _ _ _ (U := plane.region ⊤) (plane.regionHom ⊤) (plane.regionHom ⊤ ≫ plane.move C₁)
    (plane.regionHom ⊤) (plane.regionHom ⊤ ≫ plane.move C₂) rfl rfl rfl
    (plane.regionHom_comp_eq fun y _ => hc y) fun _ ⟨_, hx⟩ => hx ▸ plane.mem_range_regionHom ⟨⟩

/-- A map of framings factors when the diffeomorphism beneath it does. -/
theorem factors_along
    (g : (⟨vecCat (ℝ × ℝ), e₀, hd₀, co₀⟩ : X₀.CoorientedHalation 2).Germ (vecCat (ℝ × ℝ))
      (e₁.toFun ∘ φ₁))
    (χ : (⟨vecCat (ℝ × ℝ), e₁, hd₁, co₁⟩ : X₁.CoorientedHalation 2).Germ (vecCat (ℝ × ℝ))
      (e₃.toFun ∘ ψ₁))
    (κ : (⟨vecCat (ℝ × ℝ), e₀, hd₀, co₀⟩ : X₀.CoorientedHalation 2).Germ (vecCat (ℝ × ℝ))
      (e₃.toFun ∘ θ))
    {C D E : Diffeomorph 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) (ℝ × ℝ) ∞}
    (hg : ∀ (y : ℝ × ℝ) (h : y ∈ g.nbhd.1), g.toEmb.toFun ⟨y, h⟩ = C y)
    (hχ : ∀ (y : ℝ × ℝ) (h : y ∈ χ.nbhd.1), χ.toEmb.toFun ⟨y, h⟩ = D y)
    (hκ : ∀ (y : ℝ × ℝ) (h : y ∈ κ.nbhd.1), κ.toEmb.toFun ⟨y, h⟩ = E y)
    (hC : (constant R₁).restrict (plane.move C) = constant R₀)
    (hD : (constant R₃).restrict (plane.move D) = constant R₁)
    (hE : (constant R₃).restrict (plane.move E) = constant R₀) (hc : ∀ y, D (C y) = E y) :
    (along (hd₁ := hd₁) (co₁ := co₁) g C hg hC).Factors
      (along (hd₁ := hd₃) (co₁ := co₃) χ D hχ hD)
      (along (hd₁ := hd₃) (co₁ := co₃) κ E hκ hE) :=
  factors _ _ _ (U := plane.region ⊤) (plane.regionHom ⊤) (plane.regionHom ⊤ ≫ plane.move C)
    (plane.regionHom ⊤) rfl rfl (plane.regionHom_comp_eq_move fun y _ => hc y)
    fun _ ⟨_, hx⟩ => hx ▸ plane.mem_range_regionHom ⟨⟩

end Plane

section Affine

open HaloedSquare

variable (R : (ℝ × ℝ) ≃L[ℝ] ℝ × ℝ)

/-- Translations preserve the constant framings. -/
theorem restrict_shift (c : ℝ × ℝ) : (constant R).restrict (plane.move (shift c)) = constant R :=
  restrict_constant (A := .refl ℝ _) (fun _ => rfl) R

/-- A quarter turn followed by a translation turns the constant framings. -/
theorem restrict_turn (c : ℝ × ℝ) :
    (constant R).restrict (plane.move (quarterTurn.toDiffeomorph.trans (shift c))) =
      constant (quarterTurn.trans R) :=
  restrict_constant (fun _ => rfl) R

/-- A quarter turn back followed by a translation turns the constant framings back. -/
theorem restrict_turn_symm (c : ℝ × ℝ) : (constant (quarterTurn.trans R)).restrict
    (plane.move (quarterTurn.symm.toDiffeomorph.trans (shift c))) = constant R :=
  (restrict_constant (A := quarterTurn.symm) (fun _ => rfl) _).trans (congrArg constant
    (ContinuousLinearEquiv.ext (funext fun v => congrArg R (quarterTurn.apply_symm_apply v))))

end Affine

end AdditionalLemmas.Framed
