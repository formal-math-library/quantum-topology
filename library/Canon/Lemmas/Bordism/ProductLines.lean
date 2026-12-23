/-
Products among bordisms, and the lines of a product.
-/
import Canon.Lemmas.Bordism.Lines
import Canon.Lemmas.Bordism.Cylinder
import Canon.Lemmas.Bordism.ProductCollar

/-!
# Products and their lines

The cylinder and the bordism of a diffeomorphism are products; a bordism is a product in at most
one way, so the lines of a product are the segments of its chart.

## Main results

* `BordismB.isProduct_cylinderChart`, `BordismB.isProduct_ofDiffeoChart`: the two products.
* `BordismB.IsProduct.unique`, `BordismB.IsProduct.productLines_iff`: uniqueness and the lines.
* `BordismB.IsProduct.of_collars`: a product pulled back by a diffeomorphism which carries collars
  to collars.
* `BordismB.isLineMap_of_chart`: a map which is the identity in the charts of two products over
  one map follows the lines.
-/

open scoped Manifold ContDiff

noncomputable section

namespace BordismB

variable {m : ℕ} {M N : ClosedOrientedManifold m}

/-- The cylinder over `M` is the product `[0, 1] × M`, with the outgoing end read through the
identity. -/
theorem isProduct_cylinderChart (M : ClosedOrientedManifold m) :
    IsProduct (cylinder M) id (cylinderDiffeomorph M).symm := by
  refine ⟨preserves_cylinderDiffeomorph_symm M, fun t x u hu => ?_, fun t x u hu => ?_⟩
  · have h : cylinderInCollar M.carrier (t, x) = (u, x) :=
      Prod.ext (Subtype.ext (by rw [cylinderInCollar_fst, hu]; rfl)) rfl
    exact congrArg (cylinderDiffeomorph M).symm h
  · have h : cylinderOutCollar M.carrier (t, x) = (u, x) :=
      Prod.ext (Subtype.ext (by rw [cylinderOutCollar_fst, hu]; rfl)) rfl
    exact congrArg (cylinderDiffeomorph M).symm h

/-- The bordism attached to an orientation-preserving diffeomorphism `f : M ≃ N` is the product
`[0, 1] × M`, with the outgoing end read through `f`. -/
theorem isProduct_ofDiffeoChart (f : M.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ N.carrier)
    (hf : M.orientation.Preserves N.orientation f) :
    IsProduct (ofDiffeo f hf) f (cylinderDiffeomorph M).symm := by
  refine ⟨preserves_cylinderDiffeomorph_symm M, fun t x u hu => ?_, fun t x u hu => ?_⟩
  · have h : cylinderInCollar M.carrier (t, x) = (u, x) :=
      Prod.ext (Subtype.ext (by rw [cylinderInCollar_fst, hu]; rfl)) rfl
    exact congrArg (cylinderDiffeomorph M).symm h
  · have h : cylinderOutCollar M.carrier (t, f.symm (f x)) = (u, x) :=
      Prod.ext (Subtype.ext (by rw [cylinderOutCollar_fst, hu]; rfl)) (f.symm_apply_apply x)
    exact congrArg (cylinderDiffeomorph M).symm h

/-- In a product, the two collars are the collars of the cylinder, read in the chart. -/
theorem IsProduct.collars_eq {S : BordismB M N} {f : M.carrier → N.carrier}
    {c : (Set.Icc (0 : ℝ) 1 × M.carrier) ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡 m), 𝓡∂ (m + 1)⟯ S.carrier}
    (h : IsProduct S f c) :
    (∀ p, S.inCollar p = c (cylinderInCollar M.carrier p)) ∧
      ∀ t x, S.outCollar (t, f x) = c (cylinderOutCollar M.carrier (t, x)) :=
  ⟨fun p => h.2.1 p.1 p.2 (cylinderInCollar M.carrier p).1 (cylinderInCollar_fst p),
    fun t x => h.2.2 t x (cylinderOutCollar M.carrier (t, x)).1 (cylinderOutCollar_fst (t, x))⟩

section Chart

variable {S T : BordismB M N} {f f' : M.carrier → N.carrier}
  {c : (Set.Icc (0 : ℝ) 1 × M.carrier) ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡 m), 𝓡∂ (m + 1)⟯ S.carrier}
  {c' : (Set.Icc (0 : ℝ) 1 × M.carrier) ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡 m), 𝓡∂ (m + 1)⟯ T.carrier}

/-- A bordism is a product in at most one way. -/
theorem IsProduct.unique (h : IsProduct S f c)
    {c₁ : (Set.Icc (0 : ℝ) 1 × M.carrier) ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡 m), 𝓡∂ (m + 1)⟯ S.carrier}
    (h₁ : IsProduct S f' c₁) : f = f' ∧ c = c₁ :=
  productChart_unique h.collars_eq.1 h.collars_eq.2 h₁.collars_eq.1 h₁.collars_eq.2

/-- The lines through a point of a product are those of the ends of its segment. -/
theorem IsProduct.productLines_iff (h : IsProduct S f c) (u : Set.Icc (0 : ℝ) 1) (x : M.carrier)
    (e : M.carrier ⊕ N.carrier) :
    productLines (c (u, x)) e ↔ e = Sum.inl x ∨ e = Sum.inr (f x) := by
  refine ⟨?_, fun he => ⟨f, c, u, x, h, rfl, he⟩⟩
  rintro ⟨f₁, c₁, u₁, x₁, h₁, hp, he⟩
  obtain ⟨rfl, rfl⟩ := h.unique h₁
  obtain ⟨-, rfl⟩ := Prod.ext_iff.1 (c.injective hp)
  exact he

/-- The point `(u, x)` of a product is on the line entering at `x'` exactly when `x' = x`. -/
theorem IsProduct.productLines_inl_iff (h : IsProduct S f c) (u : Set.Icc (0 : ℝ) 1)
    (x x' : M.carrier) : productLines (c (u, x)) (Sum.inl x') ↔ x' = x := by
  rw [h.productLines_iff]
  simp

/-- The point `(u, x)` of a product is on the line leaving at `y` exactly when `y = f x`. -/
theorem IsProduct.productLines_inr_iff (h : IsProduct S f c) (u : Set.Icc (0 : ℝ) 1)
    (x : M.carrier) (y : N.carrier) : productLines (c (u, x)) (Sum.inr y) ↔ y = f x := by
  rw [h.productLines_iff]
  simp

/-- A bordism with an orientation-preserving diffeomorphism onto a product which carries collars
to collars is a product. -/
theorem IsProduct.of_collars (h : IsProduct T f c')
    (p : S.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ T.carrier)
    (hp : S.orientation.Preserves T.orientation p) (hi : ∀ q, p (S.inCollar q) = T.inCollar q)
    (ho : ∀ q, p (S.outCollar q) = T.outCollar q) : IsProduct S f (c'.trans p.symm) :=
  ⟨h.1.diffeomorph_trans hp.diffeomorph_symm,
    fun t x u hu => (p.symm_apply_apply _).symm.trans
      (congrArg p.symm ((hi _).trans (h.2.1 t x u hu))),
    fun t x u hu => (p.symm_apply_apply _).symm.trans
      (congrArg p.symm ((ho _).trans (h.2.2 t x u hu)))⟩

/-- A map between two products over one map which is the identity in the charts follows the
lines. -/
theorem isLineMap_of_chart (h : IsProduct S f c) (h' : IsProduct T f c')
    (Θ : S.carrier → T.carrier) (hΘ : ∀ q, Θ (c q) = c' q) :
    IsLineMap (productLines (S := S)) (productLines (S := T)) Θ := by
  intro p e hp
  obtain ⟨⟨u, x⟩, rfl⟩ := c.surjective p
  change productLines (Θ (c (u, x))) e
  rw [hΘ, h'.productLines_iff]
  exact (h.productLines_iff u x e).1 hp

end Chart

end BordismB
