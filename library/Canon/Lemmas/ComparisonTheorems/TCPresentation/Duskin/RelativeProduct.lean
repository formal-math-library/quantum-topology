/-
Relative products in the Duskin nerve over the nerve of a category.
-/
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Duskin.NormalForms
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Duskin.CoCartesian
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Duskin.Coskeletal
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Duskin.Faces

/-!
# Relative products in the Duskin nerve

Let `p` be a map from the Duskin nerve of a bicategory to the nerve of a category.  The edges of
1-cells `e i` with a common source exhibit it as a product of their targets relative to `p` if
composition with the `e i` is an equivalence from the 1-cells over an arrow to the families of
1-cells over its composites with the arrows of the `e i`.

* `ComparisonTheorems.TCPresentation.IsProductCone`: the condition on the 1-cells.
* `ComparisonTheorems.TCPresentation.IsProductCone.isRelativeProduct`: their edges exhibit a relative
  product.
-/

open CategoryTheory Simplicial SSet Bicategory Opposite InfinityCat Published2.DuskinNerve

universe u v w w'

namespace ComparisonTheorems.TCPresentation

section Cone

variable {B : Type v} [Bicategory.{w, w'} B] {D : Type u} [Category.{0} D] {π₀ : B → D}
  (π : ∀ {x y : B}, (x ⟶ y) → (π₀ x ⟶ π₀ y)) {n : ℕ} {x : B} {z : Fin n → B}

/-- The 1-cells `e i` exhibit their source as a *product* of their targets relative to a functor `π`
to a category if composition with them is an equivalence from the category of the 1-cells over an
arrow `b` to the families of 1-cells over the arrows `b ≫ π (e i)`. -/
structure IsProductCone (e : ∀ i, x ⟶ z i) : Prop where
  exists_comp_iso {y : B} (b : π₀ y ⟶ π₀ x) (h : ∀ i, y ⟶ z i) :
    (∀ i, b ≫ π (e i) = π (h i)) → ∃ g : y ⟶ x, π g = b ∧ ∀ i, Nonempty (g ≫ e i ≅ h i)
  bijective {y : B} (g g' : y ⟶ x) :
    π g = π g' → Function.Bijective fun (θ : g ⟶ g') i => θ ▷ e i

variable {π} {e : ∀ i, x ⟶ z i}

/-- Invertible 2-cells between the composites with the 1-cells of a product come from an invertible
2-cell. -/
theorem IsProductCone.exists_iso (he : IsProductCone π e) {y : B} {g g' : y ⟶ x} (h : π g = π g')
    (κ : ∀ i, g ≫ e i ≅ g' ≫ e i) : ∃ θ : g ≅ g', ∀ i, whiskerRightIso θ (e i) = κ i := by
  obtain ⟨θ, hθ⟩ := (he.bijective g g' h).2 fun i => (κ i).hom
  obtain ⟨θ', hθ'⟩ := (he.bijective g' g h.symm).2 fun i => (κ i).inv
  have hθ := congrFun hθ
  have hθ' := congrFun hθ'
  simp only at hθ hθ'
  refine ⟨⟨θ, θ', (he.bijective g g rfl).1 (funext fun i => ?_),
    (he.bijective g' g' rfl).1 (funext fun i => ?_)⟩, fun i => Iso.ext (hθ i)⟩
  · simp only [comp_whiskerRight, id_whiskerRight, hθ, hθ', Iso.hom_inv_id]
  · simp only [comp_whiskerRight, id_whiskerRight, hθ, hθ', Iso.inv_hom_id]

end Cone

section Fillers

variable {B : Type v} [Bicategory.{w, w'} B] {D : Type (max v w w')} [Category.{0} D]
  {p : duskinNerve B ⟶ nerve D} {π₀ : B → D} {π : ∀ {x y : B}, (x ⟶ y) → (π₀ x ⟶ π₀ y)}
  (hπ : ∀ {x y : B} (f : x ⟶ y), p.app _ (cellEdge f) = ComposableArrows.mk₁ (π f))
  {n : ℕ} {x : B} {z : Fin n → B} {e : ∀ i, x ⟶ z i} (he : IsProductCone π e)

include hπ in
/-- The object of the nerve below the vertex of an object. -/
theorem app_cellVertex_obj (y : B) :
    (p.app _ (cellVertex y) : ComposableArrows D 0).obj 0 = π₀ y := by
  have h := (SSet.δ_naturality_apply p 1 (cellEdge (𝟙 y))).trans
    (congrArg ((nerve D).δ 1) (hπ (𝟙 y)))
  exact congrArg (fun s : ComposableArrows D 0 => s.obj 0) h

include hπ he in
/-- The 1-cell to a product with given components. -/
theorem IsProductCone.exists_edge {y : B} {T : Fin n → (duskinNerve B) _⦋1⦌}
    (hT₁ : ∀ i, (duskinNerve B).δ 1 (T i) = cellVertex y)
    (hT₀ : ∀ i, (duskinNerve B).δ 0 (T i) = cellVertex (z i)) {t₀ : (nerve D) _⦋1⦌}
    (ht₁ : (nerve D).δ 1 t₀ = p.app _ (cellVertex y))
    (ht₀ : (nerve D).δ 0 t₀ = p.app _ (cellVertex x)) {t : Fin n → (nerve D) _⦋2⦌}
    (h₂ : ∀ i, (nerve D).δ 2 (t i) = t₀) (h₀ : ∀ i, (nerve D).δ 0 (t i) = p.app _ (cellEdge (e i)))
    (h₁ : ∀ i, (nerve D).δ 1 (t i) = p.app _ (T i)) :
    ∃ w : (duskinNerve B) _⦋1⦌, (duskinNerve B).δ 0 w = cellVertex x ∧
      (duskinNerve B).δ 1 w = cellVertex y ∧ p.app _ w = t₀ ∧ ∀ i, ∃ S : (duskinNerve B) _⦋2⦌,
        (duskinNerve B).δ 0 S = cellEdge (e i) ∧ (duskinNerve B).δ 1 S = T i ∧
          (duskinNerve B).δ 2 S = w := by
  choose h hh using fun i => exists_cellEdge_eq (hT₁ i) (hT₀ i)
  obtain ⟨b, rfl⟩ := exists_eq_mk₁ (D := D) t₀
    ((congrArg (fun s : ComposableArrows D 0 => s.obj 0) ht₁).trans (app_cellVertex_obj hπ y))
    ((congrArg (fun s : ComposableArrows D 0 => s.obj 0) ht₀).trans (app_cellVertex_obj hπ x))
  obtain ⟨g, hg, hi⟩ := he.exists_comp_iso b h fun i => comp_eq_of_faces (h₂ i)
    ((h₀ i).trans (hπ _)) ((h₁ i).trans ((congrArg (p.app _) (hh i).symm).trans (hπ _)))
  refine ⟨cellEdge g, δ_zero_cellEdge g, δ_one_cellEdge g,
    (hπ g).trans (congrArg ComposableArrows.mk₁ hg), fun i => ?_⟩
  obtain ⟨θ⟩ := hi i
  obtain ⟨k₂, k₀, k₁⟩ := δ_cellTriangle θ
  exact ⟨cellTriangle θ, k₀, k₁.trans (hh i), k₂⟩

/-- The third edge of a triangle whose first two edges are 1-cells is a 1-cell. -/
theorem exists_cellEdge_eq_δ_one {a b c : B} {f : a ⟶ b} {g : b ⟶ c} {T : (duskinNerve B) _⦋2⦌}
    (h₂ : (duskinNerve B).δ 2 T = cellEdge f) (h₀ : (duskinNerve B).δ 0 T = cellEdge g) :
    ∃ h : a ⟶ c, cellEdge h = (duskinNerve B).δ 1 T :=
  exists_cellEdge_eq
    ((SSet.δ_comp_δ_apply (i := 1) (j := 1) le_rfl T).symm.trans
      ((congrArg ((duskinNerve B).δ 1) h₂).trans (δ_one_cellEdge f)))
    ((SSet.δ_comp_δ_apply (i := 0) (j := 0) le_rfl T).trans
      ((congrArg ((duskinNerve B).δ 0) h₀).trans (δ_zero_cellEdge g)))

include hπ he in
/-- The 2-cell between 1-cells to a product with given components. -/
theorem IsProductCone.exists_triangle {y₀ y₁ : B} {a : y₀ ⟶ y₁} {g₁ : y₁ ⟶ x} {g₀ : y₀ ⟶ x}
    (h : π a ≫ π g₁ = π g₀) {T₀ T₁ T₂ : Fin n → (duskinNerve B) _⦋2⦌}
    (h₀₂ : ∀ i, (duskinNerve B).δ 2 (T₀ i) = cellEdge g₁)
    (h₁₂ : ∀ i, (duskinNerve B).δ 2 (T₁ i) = cellEdge g₀)
    (h₂₂ : ∀ i, (duskinNerve B).δ 2 (T₂ i) = cellEdge a)
    (h₀₀ : ∀ i, (duskinNerve B).δ 0 (T₀ i) = cellEdge (e i))
    (h₁₀ : ∀ i, (duskinNerve B).δ 0 (T₁ i) = cellEdge (e i))
    (h₂₀ : ∀ i, (duskinNerve B).δ 0 (T₂ i) = (duskinNerve B).δ 1 (T₀ i))
    (h₂₁ : ∀ i, (duskinNerve B).δ 1 (T₂ i) = (duskinNerve B).δ 1 (T₁ i)) :
    ∃ τ : a ≫ g₁ ≅ g₀, ∀ i, ∃ S : (duskinNerve B) _⦋3⦌, (duskinNerve B).δ 0 S = T₀ i ∧
      (duskinNerve B).δ 1 S = T₁ i ∧ (duskinNerve B).δ 2 S = T₂ i ∧
        (duskinNerve B).δ 3 S = cellTriangle τ := by
  choose r₁ hr₁ using fun i => exists_cellEdge_eq_δ_one (h₀₂ i) (h₀₀ i)
  choose r₀ hr₀ using fun i => exists_cellEdge_eq_δ_one (h₁₂ i) (h₁₀ i)
  choose θ₀ hθ₀ using fun i => exists_cellTriangle_eq (h₀₂ i) (h₀₀ i) (hr₁ i).symm
  choose θ₁ hθ₁ using fun i => exists_cellTriangle_eq (h₁₂ i) (h₁₀ i) (hr₀ i).symm
  choose θ₂ hθ₂ using fun i => exists_cellTriangle_eq (h₂₂ i) ((h₂₀ i).trans (hr₁ i).symm)
    ((h₂₁ i).trans (hr₀ i).symm)
  obtain ⟨τ, hτ⟩ := he.exists_iso (g := a ≫ g₁) (g' := g₀)
    ((comp_eq_of_iso hπ (Iso.refl _)).symm.trans h)
    fun i => α_ _ _ _ ≪≫ whiskerLeftIso a (θ₀ i) ≪≫ θ₂ i ≪≫ (θ₁ i).symm
  refine ⟨τ, fun i => ?_⟩
  have ht : IsTetrahedron τ (θ₁ i) (θ₀ i) (θ₂ i) := by
    have h' := congrArg Iso.hom (hτ i)
    simp only [whiskerRightIso_hom, Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_hom] at h'
    rw [IsTetrahedron, h']
    simp
  obtain ⟨S, k₃, k₁, k₀, k₂⟩ := ht.exists_simplex
  exact ⟨S, k₀.trans (hθ₀ i), k₁.trans (hθ₁ i), k₂.trans (hθ₂ i), k₃⟩

include hπ he in
/-- The equation of a tetrahedron whose last vertex is a product holds if it holds after composition
with the 1-cells of the product. -/
theorem IsProductCone.isTetrahedron {a b c : B} {ab : a ⟶ b} {bc : b ⟶ c} {cx : c ⟶ x} {ac : a ⟶ c}
    {bx : b ⟶ x} {ax : a ⟶ x} {t₃ : ab ≫ bc ≅ ac} {t₁ : ac ≫ cx ≅ ax} {t₀ : bc ≫ cx ≅ bx}
    {t₂ : ab ≫ bx ≅ ax}
    (h : ∀ i, ∃ T₀ T₁ T₂ T₃ : (duskinNerve B) _⦋3⦌, (duskinNerve B).δ 3 T₀ = cellTriangle t₀ ∧
      (duskinNerve B).δ 3 T₁ = cellTriangle t₁ ∧ (duskinNerve B).δ 3 T₂ = cellTriangle t₂ ∧
      (duskinNerve B).δ 3 T₃ = cellTriangle t₃ ∧
      (duskinNerve B).δ 0 ((duskinNerve B).δ 0 T₀) = cellEdge (e i) ∧
      (duskinNerve B).δ 0 T₁ = (duskinNerve B).δ 0 T₀ ∧
      (duskinNerve B).δ 0 T₂ = (duskinNerve B).δ 1 T₀ ∧
      (duskinNerve B).δ 0 T₃ = (duskinNerve B).δ 2 T₀ ∧
      (duskinNerve B).δ 1 T₂ = (duskinNerve B).δ 1 T₁ ∧
      (duskinNerve B).δ 1 T₃ = (duskinNerve B).δ 2 T₁ ∧
      (duskinNerve B).δ 2 T₃ = (duskinNerve B).δ 2 T₂) : IsTetrahedron t₃ t₁ t₀ t₂ := by
  refine (he.bijective _ _ (eq_of_iso hπ (whiskerRightIso t₃ cx ≪≫ t₁))).1 (funext fun i => ?_)
  obtain ⟨T₀, T₁, T₂, T₃, h₀, h₁, h₂, h₃, he₀, f₀₁, f₀₂, f₀₃, f₁₂, f₁₃, f₂₃⟩ := h i
  obtain ⟨p₀₂, p₀₀, p₀₁⟩ := δ_cellTriangle t₀
  obtain ⟨p₁₂, p₁₀, p₁₁⟩ := δ_cellTriangle t₁
  obtain ⟨p₂₂, p₂₀, p₂₁⟩ := δ_cellTriangle t₂
  let N := duskinNerve B
  -- the edges of the triangles at the last edge
  have a₂₂ : N.δ 2 (N.δ 0 T₀) = cellEdge cx :=
    (SSet.δ_comp_δ_apply (i := 0) (j := 2) (by decide) T₀).symm.trans
      ((congrArg (N.δ 0) h₀).trans p₀₀)
  have a₁₂ : N.δ 2 (N.δ 1 T₀) = cellEdge bx :=
    (SSet.δ_comp_δ_apply (i := 1) (j := 2) (by decide) T₀).symm.trans
      ((congrArg (N.δ 1) h₀).trans p₀₁)
  have a₁₀ : N.δ 0 (N.δ 1 T₀) = cellEdge (e i) :=
    (SSet.δ_comp_δ_apply (i := 0) (j := 0) le_rfl T₀).trans he₀
  have a₀₂ : N.δ 2 (N.δ 1 T₁) = cellEdge ax :=
    (SSet.δ_comp_δ_apply (i := 1) (j := 2) (by decide) T₁).symm.trans
      ((congrArg (N.δ 1) h₁).trans p₁₁)
  have a₀₀ : N.δ 0 (N.δ 1 T₁) = cellEdge (e i) :=
    (SSet.δ_comp_δ_apply (i := 0) (j := 0) le_rfl T₁).trans ((congrArg (N.δ 0) f₀₁).trans he₀)
  obtain ⟨r₂, hr₂⟩ := exists_cellEdge_eq_δ_one a₂₂ he₀
  obtain ⟨r₁, hr₁⟩ := exists_cellEdge_eq_δ_one a₁₂ a₁₀
  obtain ⟨r₀, hr₀⟩ := exists_cellEdge_eq_δ_one a₀₂ a₀₀
  obtain ⟨v₂, hv₂⟩ := exists_cellTriangle_eq a₂₂ he₀ hr₂.symm
  obtain ⟨v₁, hv₁⟩ := exists_cellTriangle_eq a₁₂ a₁₀ hr₁.symm
  obtain ⟨v₀, hv₀⟩ := exists_cellTriangle_eq a₀₂ a₀₀ hr₀.symm
  -- the triangles opposite to the product
  obtain ⟨u₁₂, hu₁₂⟩ := exists_cellTriangle_eq (f := bc) (g := r₂) (h := r₁) (T := N.δ 2 T₀)
    ((SSet.δ_comp_δ_apply (i := 2) (j := 2) le_rfl T₀).symm.trans ((congrArg (N.δ 2) h₀).trans p₀₂))
    ((SSet.δ_comp_δ_apply (i := 0) (j := 1) (by decide) T₀).trans hr₂.symm)
    ((SSet.δ_comp_δ_apply (i := 1) (j := 1) le_rfl T₀).trans hr₁.symm)
  obtain ⟨u₀₂, hu₀₂⟩ := exists_cellTriangle_eq (f := ac) (g := r₂) (h := r₀) (T := N.δ 2 T₁)
    ((SSet.δ_comp_δ_apply (i := 2) (j := 2) le_rfl T₁).symm.trans ((congrArg (N.δ 2) h₁).trans p₁₂))
    ((SSet.δ_comp_δ_apply (i := 0) (j := 1) (by decide) T₁).trans
      ((congrArg (N.δ 1) f₀₁).trans hr₂.symm))
    ((SSet.δ_comp_δ_apply (i := 1) (j := 1) le_rfl T₁).trans hr₀.symm)
  obtain ⟨u₀₁, hu₀₁⟩ := exists_cellTriangle_eq (f := ab) (g := r₁) (h := r₀) (T := N.δ 2 T₂)
    ((SSet.δ_comp_δ_apply (i := 2) (j := 2) le_rfl T₂).symm.trans ((congrArg (N.δ 2) h₂).trans p₂₂))
    ((SSet.δ_comp_δ_apply (i := 0) (j := 1) (by decide) T₂).trans
      ((congrArg (N.δ 1) f₀₂).trans hr₁.symm))
    ((SSet.δ_comp_δ_apply (i := 1) (j := 1) le_rfl T₂).trans
      ((congrArg (N.δ 1) f₁₂).trans hr₀.symm))
  exact IsTetrahedron.whiskerRight_abcd
    (isTetrahedron_of_faces h₃ (f₁₃.trans hu₀₂.symm) (f₀₃.trans hu₁₂.symm) (f₂₃.trans hu₀₁.symm))
    (isTetrahedron_of_faces h₂ (f₁₂.trans hv₀.symm) (f₀₂.trans hv₁.symm) hu₀₁.symm)
    (isTetrahedron_of_faces h₁ hv₀.symm (f₀₁.trans hv₂.symm) hu₀₂.symm)
    (isTetrahedron_of_faces h₀ hv₁.symm hv₂.symm hu₁₂.symm)

/-- A map from the last horn of dimension at least four and a simplex on the missing face extend to
a simplex of the Duskin nerve. -/
theorem exists_simplex_of_horn {k : ℕ} (hk : 2 ≤ k)
    {ω : (∂Δ[k + 1] : SSet.{max v w w'}) ⟶ duskinNerve B}
    {σ : (Λ[k + 2, Fin.last (k + 2)] : SSet.{max v w w'}) ⟶ duskinNerve B}
    (h : ∀ d (s : (∂Δ[k + 1] : SSet.{max v w w'}).obj d)
      (t : (Λ[k + 2, Fin.last (k + 2)] : SSet.{max v w w'}).obj d),
      t.1 = (stdSimplex.δ (Fin.last (k + 2))).app d s.1 → σ.app d t = ω.app d s)
    {s : (duskinNerve B) _⦋k + 1⦌} (hs : ∀ j, (duskinNerve B).δ j s = boundaryFace ω j) :
    ∃ S : (duskinNerve B) _⦋k + 2⦌, (∀ j hj, (duskinNerve B).δ j S = hornFace σ j hj) ∧
      (duskinNerve B).δ (Fin.last (k + 2)) S = s := by
  obtain ⟨φ, hφ, hφ'⟩ := exists_boundary_of_horn h s hs
  obtain ⟨ψ, hψ⟩ := exists_boundary_extension (by omega) φ
  have H := (boundary_ι_comp_eq_iff _ _).1 hψ
  exact ⟨SSet.yonedaEquiv ψ, fun j hj => (H j).trans (hφ j hj), (H _).trans hφ'⟩

/-- The faces of a boundary as values. -/
theorem boundaryFace_eq {X : SSet.{u}} {m : ℕ} (ω : (∂Δ[m + 1] : SSet.{u}) ⟶ X) (j : Fin (m + 2)) :
    boundaryFace ω j = ω.app _ (SSet.yonedaEquiv (boundary.ι j)) :=
  SSet.yonedaEquiv_comp _ _

/-- The faces of a horn as values. -/
theorem hornFace_eq {X : SSet.{u}} {m : ℕ} {q : Fin (m + 2)} (σ : (Λ[m + 1, q] : SSet.{u}) ⟶ X)
    (j : Fin (m + 2)) (hj : j ≠ q) :
    hornFace σ j hj = σ.app _ (SSet.yonedaEquiv (horn.ι q j hj)) :=
  SSet.yonedaEquiv_comp _ _

include hπ he in
/-- The 1-cells of a product exhibit a relative product. -/
theorem IsProductCone.isRelativeProduct :
    IsRelativeProduct p (cellVertex x) fun i => cellEdge (e i) := by
  intro k ω₀ σ τ₀ τ hx he' hσ hτ₀ hτ hττ₀
  have hA : ∀ j, (nerve D).δ j (SSet.yonedaEquiv τ₀) = p.app _ (boundaryFace ω₀ j) := fun j => by
    rw [(boundary_ι_comp_eq_iff _ _).1 hτ₀ j, ← Category.assoc, SSet.yonedaEquiv_comp]
    rfl
  have hB : ∀ i j (hj : j ≠ Fin.last (k + 2)),
      (nerve D).δ j (SSet.yonedaEquiv (τ i)) = p.app _ (hornFace (σ i) j hj) := fun i j hj => by
    rw [δ_eq_hornFace (hτ i) j hj, hornFace, ← Category.assoc, SSet.yonedaEquiv_comp]
    rfl
  have hC : ∀ i, (nerve D).δ (Fin.last (k + 2)) (SSet.yonedaEquiv (τ i)) = SSet.yonedaEquiv τ₀ :=
    fun i => by rw [← yonedaEquiv_δ_comp, hττ₀]
  have hD := fun i => δ_last_hornFace (hσ i)
  suffices H : ∃ s : (duskinNerve B) _⦋k + 1⦌, (∀ j, (duskinNerve B).δ j s = boundaryFace ω₀ j) ∧
      p.app _ s = SSet.yonedaEquiv τ₀ ∧ ∀ i, ∃ S : (duskinNerve B) _⦋k + 2⦌,
        (∀ j hj, (duskinNerve B).δ j S = hornFace (σ i) j hj) ∧
          (duskinNerve B).δ (Fin.last (k + 2)) S = s by
    obtain ⟨s, hs, hps, hS⟩ := H
    refine ⟨SSet.yonedaEquiv.symm s, boundary_ι_comp_eq hs, SSet.yonedaEquiv.injective ?_,
      fun i => ?_⟩
    · rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, hps]
    · obtain ⟨S, hS, hS'⟩ := hS i
      refine ⟨SSet.yonedaEquiv.symm S, horn_ι_comp_eq hS, SSet.yonedaEquiv.injective ?_,
        SSet.yonedaEquiv.injective ?_⟩
      · rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
        refine nerve_ext_of_faces fun j => (SSet.δ_naturality_apply p j S).symm.trans ?_
        by_cases hj : j = Fin.last (k + 2)
        · subst hj
          rw [hS', hC, hps]
        · rw [hS j hj, hB i j hj]
      · rw [yonedaEquiv_δ_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply, hS']
  match k with
  | 0 =>
    have hx₀ : boundaryFace ω₀ 0 = cellVertex x := (boundaryFace_eq ω₀ 0).trans
      (hx _ (stdSimplex.ext _ _ fun q => by fin_cases q; rfl))
    obtain ⟨y, hy⟩ := exists_cellVertex_eq (boundaryFace ω₀ 1)
    have he₀ : ∀ i, hornFace (σ i) 0 (by decide) = cellEdge (e i) := fun i =>
      ((hornFace_eq (σ i) 0 (by decide)).trans (congrArg ((σ i).app _)
        (Subtype.ext (stdSimplex.ext _ _ fun q => by fin_cases q <;> rfl)))).trans (he' i)
    obtain ⟨s, hs₀, hs₁, hps, hS⟩ := he.exists_edge hπ (y := y)
      (T := fun i => hornFace (σ i) 1 (by decide)) (fun i => (hD i 1).trans hy.symm)
      (fun i => (δ_hornFace (σ i) (a := 0) (b := 0) le_rfl (by decide) (by decide)).trans
        ((congrArg ((duskinNerve B).δ 0) (he₀ i)).trans (δ_zero_cellEdge _)))
      (t₀ := SSet.yonedaEquiv τ₀) ((hA 1).trans (congrArg (p.app _) hy.symm))
      ((hA 0).trans (congrArg (p.app _) hx₀)) (t := fun i => SSet.yonedaEquiv (τ i)) hC
      (fun i => (hB i 0 (by decide)).trans (congrArg (p.app _) (he₀ i)))
      (fun i => hB i 1 (by decide))
    refine ⟨s, fun j => ?_, hps, fun i => ?_⟩
    · fin_cases j
      · exact hs₀.trans hx₀.symm
      · exact hs₁.trans hy
    · obtain ⟨S, hS₀, hS₁, hS₂⟩ := hS i
      refine ⟨S, fun j hj => ?_, hS₂⟩
      fin_cases j
      · exact hS₀.trans (he₀ i).symm
      · exact hS₁
      · exact absurd rfl hj
  | 1 =>
    have hx₀ : (duskinNerve B).δ 0 (boundaryFace ω₀ 0) = cellVertex x := by
      rw [boundaryFace_eq, ← SSet.δ_naturality_apply]
      exact hx _ (stdSimplex.ext _ _ fun q => by fin_cases q; rfl)
    have he₀ : ∀ i, (duskinNerve B).δ 0 (hornFace (σ i) 0 (by decide)) = cellEdge (e i) :=
      fun i => by
        rw [hornFace_eq, ← SSet.δ_naturality_apply]
        exact (congrArg ((σ i).app _)
          (Subtype.ext (stdSimplex.ext _ _ fun q => by fin_cases q <;> rfl))).trans (he' i)
    obtain ⟨y₀, y₁, a, ha⟩ : ∃ (y₀ y₁ : B) (a : y₀ ⟶ y₁), cellEdge a = boundaryFace ω₀ 2 :=
      ⟨_, _, _, cellEdge_map _⟩
    obtain ⟨g₁, hg₁⟩ := exists_cellEdge_eq (E := boundaryFace ω₀ 0)
      ((δ_boundaryFace ω₀ (a := 0) (b := 1) (by decide)).symm.trans
        ((congrArg ((duskinNerve B).δ 0) ha.symm).trans (δ_zero_cellEdge a))) hx₀
    obtain ⟨g₀, hg₀⟩ := exists_cellEdge_eq (E := boundaryFace ω₀ 1)
      ((δ_boundaryFace ω₀ (a := 1) (b := 1) le_rfl).symm.trans
        ((congrArg ((duskinNerve B).δ 1) ha.symm).trans (δ_one_cellEdge a)))
      ((δ_boundaryFace ω₀ (a := 0) (b := 0) le_rfl).trans hx₀)
    obtain ⟨θ, hθ⟩ := he.exists_triangle hπ (a := a) (g₁ := g₁) (g₀ := g₀)
      (comp_eq_of_faces (t := SSet.yonedaEquiv τ₀)
        ((hA 2).trans ((congrArg (p.app _) ha.symm).trans (hπ a)))
        ((hA 0).trans ((congrArg (p.app _) hg₁.symm).trans (hπ g₁)))
        ((hA 1).trans ((congrArg (p.app _) hg₀.symm).trans (hπ g₀))))
      (T₀ := fun i => hornFace (σ i) 0 (by decide)) (T₁ := fun i => hornFace (σ i) 1 (by decide))
      (T₂ := fun i => hornFace (σ i) 2 (by decide)) (fun i => (hD i 0).trans hg₁.symm)
      (fun i => (hD i 1).trans hg₀.symm) (fun i => (hD i 2).trans ha.symm) he₀
      (fun i => (δ_hornFace (σ i) (a := 0) (b := 0) le_rfl (by decide) (by decide)).trans (he₀ i))
      (fun i => δ_hornFace (σ i) (a := 0) (b := 1) (by decide) (by decide) (by decide))
      (fun i => δ_hornFace (σ i) (a := 1) (b := 1) le_rfl (by decide) (by decide))
    obtain ⟨k₂, k₀, k₁⟩ := δ_cellTriangle θ
    have hs : ∀ j, (duskinNerve B).δ j (cellTriangle θ) = boundaryFace ω₀ j := fun j => by
      fin_cases j
      · exact k₀.trans hg₁
      · exact k₁.trans hg₀
      · exact k₂.trans ha
    refine ⟨cellTriangle θ, hs, nerve_ext_of_faces fun j =>
      (SSet.δ_naturality_apply p j _).symm.trans ((congrArg (p.app _) (hs j)).trans (hA j).symm),
        fun i => ?_⟩
    obtain ⟨S, h₀, h₁, h₂, h₃⟩ := hθ i
    refine ⟨S, fun j hj => ?_, h₃⟩
    fin_cases j
    · exact h₀
    · exact h₁
    · exact h₂
    · exact absurd rfl hj
  | 2 =>
    have hx₀ : (duskinNerve B).δ 0 ((duskinNerve B).δ 0 (boundaryFace ω₀ 0)) = cellVertex x := by
      rw [boundaryFace_eq, ← SSet.δ_naturality_apply, ← SSet.δ_naturality_apply]
      exact hx _ (stdSimplex.ext _ _ fun q => by fin_cases q; rfl)
    have he₀ : ∀ i, (duskinNerve B).δ 0 ((duskinNerve B).δ 0 (hornFace (σ i) 0 (by decide))) =
        cellEdge (e i) := fun i => by
      rw [hornFace_eq, ← SSet.δ_naturality_apply, ← SSet.δ_naturality_apply]
      exact (congrArg ((σ i).app _)
        (Subtype.ext (stdSimplex.ext _ _ fun q => by fin_cases q <;> rfl))).trans (he' i)
    obtain ⟨a, b, c, ab, bc, ac, t₃, h₃⟩ : ∃ (a b c : B) (ab : a ⟶ b) (bc : b ⟶ c) (ac : a ⟶ c)
        (t₃ : ab ≫ bc ≅ ac), cellTriangle t₃ = boundaryFace ω₀ 3 :=
      ⟨_, _, _, _, _, _, _, cellTriangle_comp _⟩
    obtain ⟨k₂, k₀, k₁⟩ := δ_cellTriangle t₃
    have h₀₂ : (duskinNerve B).δ 2 (boundaryFace ω₀ 0) = cellEdge bc :=
      (δ_boundaryFace ω₀ (a := 0) (b := 2) (by decide)).symm.trans
        ((congrArg ((duskinNerve B).δ 0) h₃.symm).trans k₀)
    have h₁₂ : (duskinNerve B).δ 2 (boundaryFace ω₀ 1) = cellEdge ac :=
      (δ_boundaryFace ω₀ (a := 1) (b := 2) (by decide)).symm.trans
        ((congrArg ((duskinNerve B).δ 1) h₃.symm).trans k₁)
    have h₂₂ : (duskinNerve B).δ 2 (boundaryFace ω₀ 2) = cellEdge ab :=
      (δ_boundaryFace ω₀ (a := 2) (b := 2) le_rfl).symm.trans
        ((congrArg ((duskinNerve B).δ 2) h₃.symm).trans k₂)
    obtain ⟨cx, hcx⟩ := exists_cellEdge_eq (E := (duskinNerve B).δ 0 (boundaryFace ω₀ 0))
      ((SSet.δ_comp_δ_apply (i := 0) (j := 1) (by decide) _).symm.trans
        ((congrArg ((duskinNerve B).δ 0) h₀₂).trans (δ_zero_cellEdge bc))) hx₀
    have h₁₀ := (δ_boundaryFace ω₀ (a := 0) (b := 0) le_rfl).trans hcx.symm
    obtain ⟨bx, hbx⟩ := exists_cellEdge_eq_δ_one h₀₂ hcx.symm
    obtain ⟨ax, hax⟩ := exists_cellEdge_eq_δ_one h₁₂ h₁₀
    obtain ⟨t₀, h₀⟩ := exists_cellTriangle_eq h₀₂ hcx.symm hbx.symm
    obtain ⟨t₁, h₁⟩ := exists_cellTriangle_eq h₁₂ h₁₀ hax.symm
    obtain ⟨t₂, h₂⟩ := exists_cellTriangle_eq h₂₂
      ((δ_boundaryFace ω₀ (a := 0) (b := 1) (by decide)).trans hbx.symm)
      ((δ_boundaryFace ω₀ (a := 1) (b := 1) le_rfl).trans hax.symm)
    obtain ⟨s, s₃, s₁, s₀, s₂⟩ := (he.isTetrahedron hπ (t₃ := t₃) (t₁ := t₁) (t₀ := t₀) (t₂ := t₂)
      fun i => ⟨hornFace (σ i) 0 (by decide), hornFace (σ i) 1 (by decide),
        hornFace (σ i) 2 (by decide), hornFace (σ i) 3 (by decide), (hD i 0).trans h₀.symm,
        (hD i 1).trans h₁.symm, (hD i 2).trans h₂.symm, (hD i 3).trans h₃.symm, he₀ i,
        δ_hornFace (σ i) (a := 0) (b := 0) le_rfl (by decide) (by decide),
        δ_hornFace (σ i) (a := 0) (b := 1) (by decide) (by decide) (by decide),
        δ_hornFace (σ i) (a := 0) (b := 2) (by decide) (by decide) (by decide),
        δ_hornFace (σ i) (a := 1) (b := 1) le_rfl (by decide) (by decide),
        δ_hornFace (σ i) (a := 1) (b := 2) (by decide) (by decide) (by decide),
        δ_hornFace (σ i) (a := 2) (b := 2) le_rfl (by decide) (by decide)⟩).exists_simplex
    have hs : ∀ j, (duskinNerve B).δ j s = boundaryFace ω₀ j := fun j => by
      fin_cases j
      · exact s₀.trans h₀
      · exact s₁.trans h₁
      · exact s₂.trans h₂
      · exact s₃.trans h₃
    exact ⟨s, hs, nerve_ext_of_faces fun j => (SSet.δ_naturality_apply p j s).symm.trans
      ((congrArg (p.app _) (hs j)).trans (hA j).symm),
        fun i => exists_simplex_of_horn le_rfl (hσ i) hs⟩
  | k + 3 =>
    obtain ⟨ω, hω⟩ := exists_boundary_extension (by omega) ω₀
    have hs := (boundary_ι_comp_eq_iff _ _).1 hω
    refine ⟨SSet.yonedaEquiv ω, hs, nerve_ext_of_faces fun j => ?_,
      fun i => exists_simplex_of_horn (by omega) (hσ i) hs⟩
    exact (SSet.δ_naturality_apply p j _).symm.trans ((congrArg (p.app _) (hs j)).trans (hA j).symm)

end Fillers

end ComparisonTheorems.TCPresentation
