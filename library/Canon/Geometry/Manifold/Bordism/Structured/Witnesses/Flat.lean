import Canon.Geometry.Manifold.Bordism.Structured
import Canon.Lemmas.Bordism.FlatBundleStack

/-!
# Identifications of flat bundles

An identification of two flat `G`-bundles acts at every point by an element of `G`. For a structure
on a haloed manifold `X₀` the elements at the points of `X₀` matter, and they are constant along
paths.
-/

open Set Topology Manifold CategoryTheory TopologicalSpace Opposite SmoothManifoldCat
open SmoothManifoldCat.CoorientedHalation

noncomputable section

namespace AdditionalLemmas.FlatBundle

variable {G : Type} [Group G] {d : ℕ} {X₀ X₁ X₂ X₃ : SmoothManifoldCat}
  {h₀ : X₀.CoorientedHalation d} {h₁ : X₁.CoorientedHalation d} {h₂ : X₂.CoorientedHalation d}
  {h₃ : X₃.CoorientedHalation d}

section Clutch

variable {φ : X₀.M → X₁.M} {ψ : X₁.M → X₂.M} {θ : X₀.M → X₂.M} {ρ : h₀.FStructure (bundles G d)}
  {σ : h₁.FStructure (bundles G d)} {τ : h₂.FStructure (bundles G d)}
  {g : h₀.Germ h₁.Y (h₁.emb.toFun ∘ φ)} {g' : h₁.Germ h₂.Y (h₂.emb.toFun ∘ ψ)}
  {g'' : h₀.Germ h₂.Y (h₂.emb.toFun ∘ θ)}

/-- The point over `x` of the manifold on which two bundles are identified. -/
def pointOver (r : ρ.Restriction σ g) (x : X₀.M) : r.U :=
  (r.range_subset ⟨x, rfl⟩).choose

/-- `pointOver r x` lies over `x`. -/
theorem i_pointOver (r : ρ.Restriction σ g) (x : X₀.M) :
    ManifoldWithInclusions.Hom.toFun r.i (pointOver r x) = ρ.toFun x :=
  (r.range_subset ⟨x, rfl⟩).choose_spec

/-- The element of `G` by which an identification of two bundles acts over `x`. -/
def clutch (r : ρ.Restriction σ g) (x : X₀.M) : G :=
  value r.iso.hom (pointOver r x)

/-- The identification `r` acts by `clutch r x` at the point over `x`. -/
theorem value_eq_clutch (r : ρ.Restriction σ g) {x : X₀.M} {u : r.U}
    (hu : ManifoldWithInclusions.Hom.toFun r.i u = ρ.toFun x) : value r.iso.hom u = clutch r x :=
  congrArg (value r.iso.hom) (r.i.isOpenEmbedding.injective (hu.trans (i_pointOver r x).symm))

/-- On a smaller manifold an identification acts as before. -/
theorem value_pull (r : ρ.Restriction σ g) {U : ManifoldWithInclusions.{0} d} (k : U ⟶ r.U)
    (u : U) : value (r.pull k).hom u = value r.iso.hom (ManifoldWithInclusions.Hom.toFun k u) := by
  refine (congrArg₂ (· * ·) (congrArg₂ (· * ·) (value_mapComp'_inv r.j k rfl σ.s u)
    (value_map k r.iso.hom u)) (value_mapComp'_hom r.i k rfl ρ.s u)).trans ?_
  exact (mul_one _).trans (one_mul _)

/-- Two identifications after each other act by the product. -/
theorem value_compOver (s : ρ.Restriction σ g) (r : σ.Restriction τ g')
    {U : ManifoldWithInclusions.{0} d} (k₁ : U ⟶ s.U) (k₂ : U ⟶ r.U) (e : k₁ ≫ s.j = k₂ ≫ r.i)
    (u : U) : value (s.compOver r k₁ k₂ e).hom u =
      value r.iso.hom (ManifoldWithInclusions.Hom.toFun k₂ u) *
        value s.iso.hom (ManifoldWithInclusions.Hom.toFun k₁ u) := by
  have he : ((bundles G d).map (k₁ ≫ s.j).op.toLoc).toFunctor.obj σ.s =
      ((bundles G d).map (k₂ ≫ r.i).op.toLoc).toFunctor.obj σ.s := by rw [e]
  refine (congrArg₂ (· * ·) (congrArg₂ (· * ·) (value_pull r k₂ u) (value_eqToHom he u))
    (value_pull s k₁ u)).trans ?_
  exact congrArg (· * _) (mul_one _)

/-- The point over `x` also lies over the image of `x`. -/
theorem j_pointOver (r : ρ.Restriction σ g) {x : X₀.M} {u : r.U}
    (hu : ManifoldWithInclusions.Hom.toFun r.i u = ρ.toFun x) :
    ManifoldWithInclusions.Hom.toFun r.j u = σ.toFun (φ x) := by
  have h₁ := ρ.germ.apply_emb x
  have h₂ := g.apply_emb x
  have h₃ := σ.germ.apply_emb (φ x)
  have h₄ : g.toEmb.toFun ⟨h₀.emb.toFun x, g.nbhd.2.1 ⟨x, rfl⟩⟩ ∈ σ.germ.nbhd.1 := by
    rw [h₂]
    exact σ.germ.nbhd.2.1 ⟨φ x, rfl⟩
  rw [r.germ_comm u (h₀.emb.toFun x) (ρ.germ.nbhd.2.1 ⟨x, rfl⟩) (g.nbhd.2.1 ⟨x, rfl⟩) h₄
    (hu.trans h₁.symm), ← h₃]
  exact congrArg σ.germ.toEmb.toFun (Subtype.ext h₂)

/-- If `t` is `s` followed by `r`, it acts by the product. -/
theorem clutch_eq_mul {s : ρ.Restriction σ g} {r : σ.Restriction τ g'}
    {t : ρ.Restriction τ g''} (h : s.Factors r t) (x : X₀.M) :
    clutch t x = clutch r (φ x) * clutch s x := by
  obtain ⟨U, k₁, k₂, k₃, e, eρ, eτ, hU, h⟩ := h
  obtain ⟨u, hu⟩ := hU ⟨x, rfl⟩
  have hs : ManifoldWithInclusions.Hom.toFun s.i (ManifoldWithInclusions.Hom.toFun k₁ u) =
      ρ.toFun x := hu
  have hr : ManifoldWithInclusions.Hom.toFun r.i (ManifoldWithInclusions.Hom.toFun k₂ u) =
      σ.toFun (φ x) :=
    (congrFun (congrArg ManifoldWithInclusions.Hom.toFun e) u).symm.trans (j_pointOver s hs)
  have ht : ManifoldWithInclusions.Hom.toFun t.i (ManifoldWithInclusions.Hom.toFun k₃ u) =
      ρ.toFun x := (congrFun (congrArg ManifoldWithInclusions.Hom.toFun eρ) u).symm.trans hs
  have h' := congrArg (fun f => value f.hom u) h
  rw [← value_eq_clutch s hs, ← value_eq_clutch r hr, ← value_eq_clutch t ht, ← value_pull,
    ← value_compOver s r k₁ k₂ e]
  exact (value_eqToIso_trans _ _ u).symm.trans (h'.symm.trans (value_trans_eqToIso _ _ u))

/-- The identification `t` is `s` followed by `r` if it acts by the product at every point. -/
theorem factors_of_value {s : ρ.Restriction σ g} {r : σ.Restriction τ g'}
    {t : ρ.Restriction τ g''} {U : ManifoldWithInclusions.{0} d} (k₁ : U ⟶ s.U) (k₂ : U ⟶ r.U)
    (k₃ : U ⟶ t.U) (e : k₁ ≫ s.j = k₂ ≫ r.i) (eρ : k₁ ≫ s.i = k₃ ≫ t.i) (eτ : k₂ ≫ r.j = k₃ ≫ t.j)
    (hU : range ρ.toFun ⊆ range (ManifoldWithInclusions.Hom.toFun (k₁ ≫ s.i)))
    (h : ∀ u : U, value r.iso.hom (ManifoldWithInclusions.Hom.toFun k₂ u) *
        value s.iso.hom (ManifoldWithInclusions.Hom.toFun k₁ u) =
      value t.iso.hom (ManifoldWithInclusions.Hom.toFun k₃ u)) : s.Factors r t :=
  ⟨U, k₁, k₂, k₃, e, eρ, eτ, hU, iso_ext fun u => (value_trans_eqToIso _ _ u).trans
    (((value_compOver s r k₁ k₂ e u).trans ((h u).trans (value_pull t k₃ u).symm)).trans
      (value_eqToIso_trans _ _ u).symm)⟩

/-- Embeddings of manifolds are continuous. -/
theorem continuous_toFun {X Y : SmoothManifoldCat} (e : InteriorEmbedding X Y) :
    Continuous e.toFun :=
  e.isSmoothEmbedding.isEmbedding.continuous

/-- An identification of bundles with trivial parallel transport acts by the same element over
points that are joined by a path. -/
theorem clutch_eq_of_joined (r : ρ.Restriction σ g) (hρ : ρ.s = trivial G ρ.M)
    (hσ : σ.s = trivial G σ.M) {x y : X₀.M} (h : Joined x y) : clutch r x = clutch r y := by
  have hc : Continuous (pointOver r) := by
    rw [r.i.isOpenEmbedding.isInducing.continuous_iff]
    have h₁ : ManifoldWithInclusions.Hom.toFun r.i ∘ pointOver r = ρ.toFun :=
      funext (i_pointOver r)
    have h₂ : ρ.toFun = fun x => ρ.germ.toEmb.toFun ⟨h₀.emb.toFun x, ρ.germ.nbhd.2.1 ⟨x, rfl⟩⟩ :=
      funext fun x => (ρ.germ.apply_emb x).symm
    rw [h₁, h₂]
    exact (continuous_toFun ρ.germ.toEmb).comp ((continuous_toFun h₀.emb).subtype_mk _)
  obtain ⟨p⟩ := h
  obtain ⟨U, i, j, hU, hg, e⟩ := r
  obtain ⟨M, s, f, k⟩ := ρ
  obtain ⟨N, t, f', k'⟩ := σ
  obtain rfl : s = trivial G M := hρ
  obtain rfl : t = trivial G N := hσ
  have h := value_transport e.hom (p.map hc)
  exact ((one_mul _).symm.trans h.symm).trans (mul_one _)

end Clutch

section Agree

variable {φ₁ : X₀.M → X₁.M} {φ₂ : X₀.M → X₂.M} {ψ₁ : X₁.M → X₃.M} {ψ₂ : X₂.M → X₃.M}
  {ρ : h₀.FStructure (bundles G d)} {σ₁ : h₁.FStructure (bundles G d)}
  {σ₂ : h₂.FStructure (bundles G d)} {τ : h₃.FStructure (bundles G d)}
  {g₁ : h₀.Germ h₁.Y (h₁.emb.toFun ∘ φ₁)} {g₂ : h₀.Germ h₂.Y (h₂.emb.toFun ∘ φ₂)}
  {χ₁ : h₁.Germ h₃.Y (h₃.emb.toFun ∘ ψ₁)} {χ₂ : h₂.Germ h₃.Y (h₃.emb.toFun ∘ ψ₂)}
  {s₁ : ρ.Restriction σ₁ g₁} {r₁ : σ₁.Restriction τ χ₁} {s₂ : ρ.Restriction σ₂ g₂}
  {r₂ : σ₂.Restriction τ χ₂}

/-- Two ways round a square of identifications that agree act by the same product. -/
theorem clutch_mul_eq (h : FStructure.Restriction.AgreeOn s₁ r₁ s₂ r₂) (x : X₀.M) :
    clutch r₁ (φ₁ x) * clutch s₁ x = clutch r₂ (φ₂ x) * clutch s₂ x := by
  obtain ⟨U, k₁, k₂, k₃, k₄, e₁, e₂, eρ, eτ, hU, h⟩ := h
  obtain ⟨u, hu⟩ := hU ⟨x, rfl⟩
  have hs₁ : ManifoldWithInclusions.Hom.toFun s₁.i (ManifoldWithInclusions.Hom.toFun k₁ u) =
      ρ.toFun x := hu
  have hs₂ : ManifoldWithInclusions.Hom.toFun s₂.i (ManifoldWithInclusions.Hom.toFun k₃ u) =
      ρ.toFun x := (congrFun (congrArg ManifoldWithInclusions.Hom.toFun eρ) u).symm.trans hs₁
  have hr₁ : ManifoldWithInclusions.Hom.toFun r₁.i (ManifoldWithInclusions.Hom.toFun k₂ u) =
      σ₁.toFun (φ₁ x) :=
    (congrFun (congrArg ManifoldWithInclusions.Hom.toFun e₁) u).symm.trans (j_pointOver s₁ hs₁)
  have hr₂ : ManifoldWithInclusions.Hom.toFun r₂.i (ManifoldWithInclusions.Hom.toFun k₄ u) =
      σ₂.toFun (φ₂ x) :=
    (congrFun (congrArg ManifoldWithInclusions.Hom.toFun e₂) u).symm.trans (j_pointOver s₂ hs₂)
  have h' := congrArg (fun f => value f.hom u) h
  rw [← value_eq_clutch s₁ hs₁, ← value_eq_clutch r₁ hr₁, ← value_eq_clutch s₂ hs₂,
    ← value_eq_clutch r₂ hr₂, ← value_compOver s₁ r₁ k₁ k₂ e₁, ← value_compOver s₂ r₂ k₃ k₄ e₂]
  exact (value_trans_eqToIso _ _ u).symm.trans (h'.trans (value_eqToIso_trans _ _ u))

/-- Two ways round a square of identifications agree if they act by the same product at every
point. -/
theorem agreeOn_of_value {U : ManifoldWithInclusions.{0} d} (k₁ : U ⟶ s₁.U) (k₂ : U ⟶ r₁.U)
    (k₃ : U ⟶ s₂.U) (k₄ : U ⟶ r₂.U) (e₁ : k₁ ≫ s₁.j = k₂ ≫ r₁.i) (e₂ : k₃ ≫ s₂.j = k₄ ≫ r₂.i)
    (eρ : k₁ ≫ s₁.i = k₃ ≫ s₂.i) (eτ : k₂ ≫ r₁.j = k₄ ≫ r₂.j)
    (hU : range ρ.toFun ⊆ range (ManifoldWithInclusions.Hom.toFun (k₁ ≫ s₁.i)))
    (h : ∀ u : U, value r₁.iso.hom (ManifoldWithInclusions.Hom.toFun k₂ u) *
        value s₁.iso.hom (ManifoldWithInclusions.Hom.toFun k₁ u) =
      value r₂.iso.hom (ManifoldWithInclusions.Hom.toFun k₄ u) *
        value s₂.iso.hom (ManifoldWithInclusions.Hom.toFun k₃ u)) :
    FStructure.Restriction.AgreeOn s₁ r₁ s₂ r₂ :=
  ⟨U, k₁, k₂, k₃, k₄, e₁, e₂, eρ, eτ, hU, iso_ext fun u => (value_trans_eqToIso _ _ u).trans
    (((value_compOver s₁ r₁ k₁ k₂ e₁ u).trans ((h u).trans
      (value_compOver s₂ r₂ k₃ k₄ e₂ u).symm)).trans (value_eqToIso_trans _ _ u).symm)⟩

end Agree

end AdditionalLemmas.FlatBundle
