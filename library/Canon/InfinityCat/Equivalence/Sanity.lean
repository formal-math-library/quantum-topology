import Canon.InfinityCat.Equivalence
import Canon.InfinityCat.FinPointed
import Canon.Lemmas.InfinityCat.Cylinder
import Canon.Lemmas.InfinityCat.TwoCells
import Mathlib.AlgebraicTopology.Quasicategory.Nerve
import Mathlib.AlgebraicTopology.SimplicialSet.HornColimits
import Mathlib.AlgebraicTopology.SimplicialSet.KanComplex
import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
import Mathlib.AlgebraicTopology.SimplicialSet.NerveAdjunction
import Mathlib.CategoryTheory.CodiscreteCategory
import Mathlib.CategoryTheory.Equivalence

/-!
# Tests for equivalences of infinity-categories

Invertible edges of the nerve of a category are the isomorphisms, and every edge of a Kan
complex is invertible; a natural isomorphism of functors gives a natural equivalence of their
nerves; isomorphisms of quasicategories and nerves of equivalences of categories are
equivalences; an equivalence is essentially surjective, so that no map from the nerve of a
one-object category to the nerve of `{0 < 1}` is an equivalence.

Equivalences are maps of quasicategories: between quasicategories the notion is the existence
of an inverse up to invertible natural transformations, and the identity of the horn `Λ[2, 1]`,
which is not a quasicategory, is not an equivalence.

Conversely, a map from the cylinder on a nerve to a nerve is given on the edges `{c} × Δ[1]`
by a natural transformation, so that the nerves of two functors are naturally equivalent
exactly when the functors are naturally isomorphic, and a functor between small categories is
an equivalence of categories exactly when its nerve is an equivalence.  No map from the nerve
of `{0 < 1}` to a point is an equivalence; the nerve of the functor from the category with
two uniquely isomorphic objects to a point is an equivalence and not an isomorphism.

The equivalences between quasicategories are the equivalences of Mathlib's bicategory of
quasicategories.
-/

namespace InfinityCat

namespace EquivalenceSanity

universe v u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

variable {K X Y : SSet.{u}}

/-- Degenerate edges are invertible. -/
theorem isInvertibleEdge_id (x : X _⦋0⦌) : IsInvertibleEdge (Edge.id x) :=
  ⟨Edge.id x, Edge.id x, ⟨Edge.CompStruct.idCompId x⟩, ⟨Edge.CompStruct.idCompId x⟩⟩

/-- An edge with an inverse in the sense of Mathlib is invertible. -/
theorem isInvertibleEdge_of_invStruct {x y : X _⦋0⦌} {f : Edge x y} (I : Edge.InvStruct f) :
    IsInvertibleEdge f :=
  ⟨I.inv, I.inv, ⟨I.homInvId⟩, ⟨I.invHomId⟩⟩

/-- Invertibility of an edge only depends on the underlying `1`-simplex. -/
theorem isInvertibleEdge_of_edge_eq {x y x' y' : X _⦋0⦌} {f : Edge x y} {f' : Edge x' y'}
    (h : f.edge = f'.edge) (hf : IsInvertibleEdge f) : IsInvertibleEdge f' := by
  obtain rfl : x = x' := by rw [← f.src_eq, h, f'.src_eq]
  obtain rfl : y = y' := by rw [← f.tgt_eq, h, f'.tgt_eq]
  obtain rfl : f = f' := Edge.ext h
  exact hf

/-- A map of simplicial sets sends invertible edges to invertible edges. -/
theorem isInvertibleEdge_map {x y : X _⦋0⦌} {f : Edge x y} (hf : IsInvertibleEdge f)
    (φ : X ⟶ Y) : IsInvertibleEdge (f.map φ) := by
  obtain ⟨g, l, ⟨c⟩, ⟨d⟩⟩ := hf
  exact ⟨g.map φ, l.map φ, ⟨(c.map φ).ofEq rfl rfl (Edge.ext_iff.mp (Edge.map_id _ _))⟩,
    ⟨(d.map φ).ofEq rfl rfl (Edge.ext_iff.mp (Edge.map_id _ _))⟩⟩

/-- In the nerve of a category, the edge of a morphism is invertible exactly when the morphism
is an isomorphism. -/
theorem isInvertibleEdge_nerve_iff {C : Type u} [Category.{v} C] {x y : C} (f : x ⟶ y) :
    IsInvertibleEdge (nerve.edgeMk f) ↔ IsIso f := by
  constructor
  · rintro ⟨g, l, ⟨c⟩, ⟨d⟩⟩
    obtain ⟨g', rfl⟩ := nerve.edgeMk_surjective g
    obtain ⟨l', rfl⟩ := nerve.edgeMk_surjective l
    rw [← nerve.edgeMk_id] at c d
    have h1 : f ≫ g' = 𝟙 x := (nerve.nonempty_compStruct_iff _ _ _).1 ⟨c⟩
    have h2 : l' ≫ f = 𝟙 y := (nerve.nonempty_compStruct_iff _ _ _).1 ⟨d⟩
    have h3 : l' = g' := by
      calc l' = l' ≫ (f ≫ g') := by rw [h1, Category.comp_id]
        _ = g' := by rw [← Category.assoc, h2, Category.id_comp]
    exact ⟨g', h1, h3 ▸ h2⟩
  · intro hf
    have h1 := (nerve.nonempty_compStruct_iff f (inv f) (𝟙 x)).2 (IsIso.hom_inv_id f)
    have h2 := (nerve.nonempty_compStruct_iff (inv f) f (𝟙 y)).2 (IsIso.inv_hom_id f)
    rw [nerve.edgeMk_id] at h1 h2
    exact ⟨nerve.edgeMk (inv f), nerve.edgeMk (inv f), h1, h2⟩

/-- The edge from `0` to `1` of the nerve of the ordered set `{0 < 1}` is not invertible. -/
theorem not_isInvertibleEdge_zero_one :
    ¬ IsInvertibleEdge (nerve.edgeMk (homOfLE (show (0 : Fin 2) ≤ 1 by decide))) := by
  rw [isInvertibleEdge_nerve_iff]
  intro h
  exact absurd (leOfHom (inv (homOfLE (show (0 : Fin 2) ≤ 1 by decide)))) (by decide)

/-- In the nerve of the category of pointed finite sets, the edge from `{*}` to `{*, 1}` is not
invertible, although it is followed by an edge back to `{*}` with which it composes to the
identity. -/
theorem not_isInvertibleEdge_zero_to_one :
    ¬ IsInvertibleEdge
      (nerve.edgeMk (show FinPtd.of.{0} 0 ⟶ FinPtd.of 1 from fun i => i.elim0)) := by
  rw [isInvertibleEdge_nerve_iff]
  rintro ⟨g, -, hg⟩
  have h0 := congr_fun hg (0 : Fin 1)
  have hg0 : g (0 : Fin 1) = none := by
    cases h : g (0 : Fin 1) with
    | none => rfl
    | some a => exact a.elim0
  change (g (0 : Fin 1)).bind _ = some 0 at h0
  rw [hg0] at h0
  exact absurd h0 (by simp)

/-- Every edge of a Kan complex is invertible: a Kan complex is an infinity-groupoid. -/
theorem isInvertibleEdge_of_kanComplex [KanComplex X] {x y : X _⦋0⦌} (f : Edge x y) :
    IsInvertibleEdge f := by
  have h₀ : stdSimplex.δ (1 : Fin 2) ≫ yonedaEquiv.symm f.edge =
      stdSimplex.δ (1 : Fin 2) ≫ yonedaEquiv.symm (Edge.id x).edge := by
    rw [stdSimplex.δ_comp_yonedaEquiv_symm, stdSimplex.δ_comp_yonedaEquiv_symm, f.src_eq,
      (Edge.id x).src_eq]
  have h₂ : stdSimplex.δ (0 : Fin 2) ≫ yonedaEquiv.symm (Edge.id y).edge =
      stdSimplex.δ (0 : Fin 2) ≫ yonedaEquiv.symm f.edge := by
    rw [stdSimplex.δ_comp_yonedaEquiv_symm, stdSimplex.δ_comp_yonedaEquiv_symm, f.tgt_eq,
      (Edge.id y).tgt_eq]
  obtain ⟨σ, hσ⟩ := KanComplex.hornFilling (horn₂₀.isPushout.desc _ _ h₀)
  obtain ⟨τ, hτ⟩ := KanComplex.hornFilling (horn₂₂.isPushout.desc _ _ h₂)
  have σ₂ : X.δ 2 (yonedaEquiv σ) = f.edge := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, ← horn.ι_ι_assoc (0 : Fin 3) 2 (by simp), ← hσ]
    exact yonedaEquiv.symm.injective
      ((yonedaEquiv.symm_apply_apply _).trans (horn₂₀.isPushout.inl_desc _ _ h₀))
  have σ₁ : X.δ 1 (yonedaEquiv σ) = (Edge.id x).edge := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, ← horn.ι_ι_assoc (0 : Fin 3) 1 (by simp), ← hσ]
    exact yonedaEquiv.symm.injective
      ((yonedaEquiv.symm_apply_apply _).trans (horn₂₀.isPushout.inr_desc _ _ h₀))
  have τ₁ : X.δ 1 (yonedaEquiv τ) = (Edge.id y).edge := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, ← horn.ι_ι_assoc (2 : Fin 3) 1 (by simp), ← hτ]
    exact yonedaEquiv.symm.injective
      ((yonedaEquiv.symm_apply_apply _).trans (horn₂₂.isPushout.inl_desc _ _ h₂))
  have τ₀ : X.δ 0 (yonedaEquiv τ) = f.edge := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, ← horn.ι_ι_assoc (2 : Fin 3) 0 (by simp), ← hτ]
    exact yonedaEquiv.symm.injective
      ((yonedaEquiv.symm_apply_apply _).trans (horn₂₂.isPushout.inr_desc _ _ h₂))
  have gs : X.δ 1 (X.δ 0 (yonedaEquiv σ)) = y := by
    rw [← f.tgt_eq, ← σ₂]
    exact (δ_comp_δ_apply (S := X) (i := 0) (j := 1) (by decide) (yonedaEquiv σ)).symm
  have gt : X.δ 0 (X.δ 0 (yonedaEquiv σ)) = x := by
    rw [← (Edge.id x).tgt_eq, ← σ₁]
    exact δ_comp_δ_self_apply (S := X) (i := 0) (yonedaEquiv σ)
  have ls : X.δ 1 (X.δ 2 (yonedaEquiv τ)) = y := by
    rw [← (Edge.id y).src_eq, ← τ₁]
    exact (δ_comp_δ_self_apply (S := X) (i := 1) (yonedaEquiv τ)).symm
  have lt : X.δ 0 (X.δ 2 (yonedaEquiv τ)) = x := by
    rw [← f.src_eq, ← τ₀]
    exact δ_comp_δ_apply (S := X) (i := 0) (j := 1) (by decide) (yonedaEquiv τ)
  exact ⟨Edge.mk _ gs gt, Edge.mk _ ls lt, ⟨Edge.CompStruct.mk (yonedaEquiv σ) σ₂ rfl σ₁⟩,
    ⟨Edge.CompStruct.mk (yonedaEquiv τ) rfl τ₀ τ₁⟩⟩

/-- Every map is naturally equivalent to itself, through the constant homotopy. -/
theorem areNaturallyEquivalent_refl (f : X ⟶ Y) : AreNaturallyEquivalent f f := by
  refine ⟨fst X Δ[1] ≫ f, by rw [ι₀_fst_assoc], by rw [ι₁_fst_assoc], fun k => ?_⟩
  exact isInvertibleEdge_of_edge_eq (f := Edge.id (f.app _ k))
    (component_fst_comp f k).symm (isInvertibleEdge_id _)

/-- If two maps are naturally equivalent, then their values at each vertex are joined by an
invertible edge. -/
theorem exists_invertible_edge_of_areNaturallyEquivalent {f g : X ⟶ Y}
    (h : AreNaturallyEquivalent f g) (k : X _⦋0⦌) :
    ∃ e : Edge (f.app _ k) (g.app _ k), IsInvertibleEdge e := by
  obtain ⟨h, rfl, rfl, hh⟩ := h
  exact ⟨Edge.mk _ (δ_one_component h k) (δ_zero_component h k),
    isInvertibleEdge_of_edge_eq (f := Edge.mk' _) rfl (hh k)⟩

/-- A natural isomorphism between two functors gives a natural equivalence between their
nerves. -/
theorem areNaturallyEquivalent_nerveMap {C D : Type u} [Category.{v} C] [Category.{v} D]
    {F G : C ⥤ D} (e : F ≅ G) : AreNaturallyEquivalent (nerveMap F) (nerveMap G) := by
  refine ⟨nerveHomotopy e.hom, ι₀_nerveHomotopy _, ι₁_nerveHomotopy _, fun k => ?_⟩
  obtain ⟨j, rfl⟩ := nerveEquiv.symm.surjective k
  exact isInvertibleEdge_of_edge_eq (f := nerve.edgeMk (e.hom.app j))
    (component_nerveHomotopy e.hom j).symm ((isInvertibleEdge_nerve_iff _).2 inferInstance)

/-- The source and the target of an equivalence are quasicategories. -/
theorem quasicategory_of_isEquivalence {F : X ⟶ Y} (hF : IsEquivalence F) :
    Quasicategory X ∧ Quasicategory Y :=
  ⟨hF.1, hF.2.1⟩

/-- Between quasicategories, a map is an equivalence exactly when it has an inverse up to
invertible natural transformations, from the identity of the source to the round trip and
from the round trip on the target to its identity. -/
theorem isEquivalence_iff_of_quasicategory [Quasicategory X] [Quasicategory Y] (F : X ⟶ Y) :
    IsEquivalence F ↔
      ∃ G : Y ⟶ X, AreNaturallyEquivalent (𝟙 X) (F ≫ G) ∧ AreNaturallyEquivalent (G ≫ F) (𝟙 Y) :=
  ⟨fun h => h.2.2, fun h => ⟨inferInstance, inferInstance, h⟩⟩

/-- An isomorphism of quasicategories is an equivalence. -/
theorem isEquivalence_of_iso [Quasicategory X] [Quasicategory Y] (e : X ≅ Y) :
    IsEquivalence e.hom := by
  refine ⟨inferInstance, inferInstance, e.inv, ?_, ?_⟩
  · rw [e.hom_inv_id]
    exact areNaturallyEquivalent_refl _
  · rw [e.inv_hom_id]
    exact areNaturallyEquivalent_refl _

/-- The identity of a quasicategory is an equivalence. -/
theorem isEquivalence_id (X : SSet.{u}) [Quasicategory X] : IsEquivalence (𝟙 X) :=
  isEquivalence_of_iso (Iso.refl X)

/-- The nerve of an equivalence of categories is an equivalence. -/
theorem isEquivalence_nerveMap {C D : Type u} [Category.{v} C] [Category.{v} D] (e : C ≌ D) :
    IsEquivalence (nerveMap e.functor) :=
  ⟨inferInstance, inferInstance, nerveMap e.inverse, areNaturallyEquivalent_nerveMap e.unitIso,
    areNaturallyEquivalent_nerveMap e.counitIso⟩

/-- An equivalence is essentially surjective: every vertex of the target receives an
invertible edge from the image of a vertex of the source. -/
theorem exists_invertible_edge_of_isEquivalence {F : X ⟶ Y} (hF : IsEquivalence F)
    (y : Y _⦋0⦌) : ∃ (x : X _⦋0⦌) (e : Edge (F.app _ x) y), IsInvertibleEdge e := by
  obtain ⟨-, -, G, -, hk⟩ := hF
  exact ⟨G.app _ y, exists_invertible_edge_of_areNaturallyEquivalent hk y⟩

/-- An invertible edge of the nerve of a preorder joins two elements that are below each
other. -/
theorem le_of_isInvertibleEdge {P : Type u} [Preorder P] {a b : (nerve P) _⦋0⦌}
    {e : Edge a b} (he : IsInvertibleEdge e) : nerveEquiv b ≤ nerveEquiv a := by
  obtain ⟨g, -, -, -⟩ := he
  exact leOfHom (nerve.homEquiv g)

/-- No map from the nerve of the one-element ordered set to the nerve of `{0 < 1}` is an
equivalence. -/
theorem not_isEquivalence_point_interval (F : nerve (Fin 1) ⟶ nerve (Fin 2)) :
    ¬ IsEquivalence F := by
  intro hF
  obtain ⟨x, e, he⟩ := exists_invertible_edge_of_isEquivalence hF (nerveEquiv.symm 1)
  obtain ⟨x', e', -⟩ := exists_invertible_edge_of_isEquivalence hF (nerveEquiv.symm 0)
  obtain rfl : x = x' := nerveEquiv.injective (Subsingleton.elim _ _)
  have h1 : (1 : Fin 2) ≤ nerveEquiv (F.app _ x) := le_of_isInvertibleEdge he
  have h2 : nerveEquiv (F.app _ x) ≤ (0 : Fin 2) := leOfHom (nerve.homEquiv e')
  exact absurd (h1.trans h2) (by decide)

/-- The upper triangle of the square `e × Δ[1]` of the cylinder on `X`, for an edge `e` of `X`:
its vertices are `(e 0, 0)`, `(e 1, 0)` and `(e 1, 1)`. -/
noncomputable def upperTriangle (e : X _⦋1⦌) : (X ⊗ Δ[1]) _⦋2⦌ :=
  (X.σ 1 e, (Δ[1] : SSet.{u}).σ 0 (yonedaEquiv (𝟙 Δ[1])))

/-- The lower triangle of the square `e × Δ[1]` of the cylinder on `X`, for an edge `e` of `X`:
its vertices are `(e 0, 0)`, `(e 0, 1)` and `(e 1, 1)`. -/
noncomputable def lowerTriangle (e : X _⦋1⦌) : (X ⊗ Δ[1]) _⦋2⦌ :=
  (X.σ 0 e, (Δ[1] : SSet.{u}).σ 1 (yonedaEquiv (𝟙 Δ[1])))

theorem δ_one_upperTriangle (e : X _⦋1⦌) :
    (X ⊗ Δ[1]).δ 1 (upperTriangle e) = (X ⊗ Δ[1]).δ 1 (lowerTriangle e) := by
  refine Prod.ext ?_ ?_
  · exact (δ_comp_σ_self_apply (S := X) 1 e).trans (δ_comp_σ_succ_apply (S := X) 0 e).symm
  · exact (δ_comp_σ_succ_apply (S := Δ[1]) 0 _).trans (δ_comp_σ_self_apply (S := Δ[1]) 1 _).symm

theorem δ_two_upperTriangle (e : X _⦋1⦌) :
    (X ⊗ Δ[1]).δ 2 (upperTriangle e) = ι₀.app _ e := by
  refine Prod.ext ?_ ?_
  · exact δ_comp_σ_succ_apply (S := X) 1 e
  · apply stdSimplex.objEquiv.injective
    ext i
    fin_cases i <;> rfl

theorem δ_zero_lowerTriangle (e : X _⦋1⦌) :
    (X ⊗ Δ[1]).δ 0 (lowerTriangle e) = ι₁.app _ e := by
  refine Prod.ext ?_ ?_
  · exact δ_comp_σ_self_apply (S := X) 0 e
  · apply stdSimplex.objEquiv.injective
    ext i
    fin_cases i <;> rfl

theorem δ_zero_upperTriangle (e : X _⦋1⦌) :
    (X ⊗ Δ[1]).δ 0 (upperTriangle e) =
      (lift (const (X.δ 0 e)) (𝟙 Δ[1])).app _ (yonedaEquiv (𝟙 (Δ[1] : SSet.{u}))) := by
  refine Prod.ext ?_ ?_
  · refine (δ_comp_σ_of_le_apply (S := X) (i := 0) (j := 0) le_rfl e).trans ?_
    change X.map _ _ = X.map _ _
    have : (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) = SimplexCategory.σ 0 := Subsingleton.elim _ _
    rw [this]
  · exact δ_comp_σ_self_apply (S := Δ[1]) 0 _

theorem δ_two_lowerTriangle (e : X _⦋1⦌) :
    (X ⊗ Δ[1]).δ 2 (lowerTriangle e) =
      (lift (const (X.δ 1 e)) (𝟙 Δ[1])).app _ (yonedaEquiv (𝟙 (Δ[1] : SSet.{u}))) := by
  refine Prod.ext ?_ ?_
  · refine (δ_comp_σ_of_gt_apply (S := X) (i := 1) (j := 0) (by decide) e).trans ?_
    change X.map _ _ = X.map _ _
    have : (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) = SimplexCategory.σ 0 := Subsingleton.elim _ _
    rw [this]
  · exact δ_comp_σ_succ_apply (S := Δ[1]) 1 _

/-- A `2`-simplex whose faces opposite `2` and `0` are two given edges exhibits its face
opposite `1` as a composite of these edges. -/
theorem exists_compStruct_of_simplex {v₀ v₁ v₂ : Y _⦋0⦌} (a : Edge v₀ v₁) (b : Edge v₁ v₂)
    (x : Y _⦋2⦌) (h₂ : Y.δ 2 x = a.edge) (h₀ : Y.δ 0 x = b.edge) :
    ∃ c : Edge v₀ v₂, c.edge = Y.δ 1 x ∧ Nonempty (Edge.CompStruct a b c) := by
  have hs : Y.δ 1 (Y.δ 1 x) = v₀ := by
    rw [← a.src_eq, ← h₂]
    exact δ_comp_δ_self_apply (S := Y) (i := 1) x
  have ht : Y.δ 0 (Y.δ 1 x) = v₂ := by
    rw [← b.tgt_eq, ← h₀]
    exact (δ_comp_δ_self_apply (S := Y) (i := 0) x).symm
  exact ⟨Edge.mk (Y.δ 1 x) hs ht, rfl, ⟨Edge.CompStruct.mk x h₂ h₀ rfl⟩⟩

section Nerve

variable {C D : Type u} [Category.{v} C] [Category.{v} D]

/-- A map from the cylinder on the nerve of `C` to the nerve of `D` that restricts to the
nerves of two functors over the vertices `0` and `1` of `Δ[1]` is given on the edges
`{c} × Δ[1]` by the components of a natural transformation between these functors. -/
theorem exists_natTrans_of_homotopy {F G : C ⥤ D} (h : nerve C ⊗ Δ[1] ⟶ nerve D)
    (h₀ : ι₀ ≫ h = nerveMap F) (h₁ : ι₁ ≫ h = nerveMap G) :
    ∃ α : F ⟶ G, ∀ c : C, yonedaEquiv (lift (const (nerveEquiv.symm c)) (𝟙 Δ[1]) ≫ h) =
      ComposableArrows.mk₁ (α.app c) := by
  let η : ∀ c : C, Edge ((nerveMap F).app _ (nerveEquiv.symm c))
      ((nerveMap G).app _ (nerveEquiv.symm c)) := fun c =>
    Edge.mk (yonedaEquiv (lift (const (nerveEquiv.symm c)) (𝟙 Δ[1]) ≫ h))
      ((δ_one_component h _).trans (by rw [h₀])) ((δ_zero_component h _).trans (by rw [h₁]))
  have nat : ∀ {c c' : C} (f : c ⟶ c'),
      F.map f ≫ nerve.homEquiv (η c') = nerve.homEquiv (η c) ≫ G.map f := by
    intro c c' f
    have hc : (nerve C).δ 1 (ComposableArrows.mk₁ f) = nerveEquiv.symm c :=
      ComposableArrows.ext₀ rfl
    have hc' : (nerve C).δ 0 (ComposableArrows.mk₁ f) = nerveEquiv.symm c' :=
      ComposableArrows.ext₀ rfl
    have hu₂ : (nerve D).δ 2 (h.app _ (upperTriangle (ComposableArrows.mk₁ f))) =
        ((nerve.edgeMk f).map (nerveMap F)).edge :=
      (δ_naturality_apply h 2 _).symm.trans ((congrArg (h.app _) (δ_two_upperTriangle _)).trans
        (congrArg (fun φ : nerve C ⟶ nerve D => φ.app (op ⦋1⦌) (ComposableArrows.mk₁ f)) h₀))
    have hu₀ : (nerve D).δ 0 (h.app _ (upperTriangle (ComposableArrows.mk₁ f))) =
        (η c').edge :=
      (δ_naturality_apply h 0 _).symm.trans ((congrArg (h.app _) (δ_zero_upperTriangle _)).trans
        (by rw [hc']; rfl))
    have hl₂ : (nerve D).δ 2 (h.app _ (lowerTriangle (ComposableArrows.mk₁ f))) =
        (η c).edge :=
      (δ_naturality_apply h 2 _).symm.trans ((congrArg (h.app _) (δ_two_lowerTriangle _)).trans
        (by rw [hc]; rfl))
    have hl₀ : (nerve D).δ 0 (h.app _ (lowerTriangle (ComposableArrows.mk₁ f))) =
        ((nerve.edgeMk f).map (nerveMap G)).edge :=
      (δ_naturality_apply h 0 _).symm.trans ((congrArg (h.app _) (δ_zero_lowerTriangle _)).trans
        (congrArg (fun φ : nerve C ⟶ nerve D => φ.app (op ⦋1⦌) (ComposableArrows.mk₁ f)) h₁))
    obtain ⟨d, hd, ⟨cu⟩⟩ := exists_compStruct_of_simplex _ _ _ hu₂ hu₀
    obtain ⟨d', hd', ⟨cl⟩⟩ := exists_compStruct_of_simplex _ _ _ hl₂ hl₀
    obtain rfl : d = d' := by
      refine Edge.ext (hd.trans (Eq.trans ?_ hd'.symm))
      exact (δ_naturality_apply h 1 _).symm.trans
        ((congrArg (h.app _) (δ_one_upperTriangle _)).trans (δ_naturality_apply h 1 _))
    have e₁ := nerve.homEquiv_comp cu
    have e₂ := nerve.homEquiv_comp cl
    rw [nerve.homEquiv_edgeMk_map_nerveMap] at e₁ e₂
    exact e₁.trans e₂.symm
  refine ⟨{ app := fun c => nerve.homEquiv (η c), naturality := fun c c' f => nat f }, fun c => ?_⟩
  exact ((nerve.mk₁_homEquiv_apply (η c)).trans (ComposableArrows.mk₁_hom _)).symm

/-- The nerves of two functors are naturally equivalent exactly when the functors are
naturally isomorphic. -/
theorem areNaturallyEquivalent_nerveMap_iff {F G : C ⥤ D} :
    AreNaturallyEquivalent (nerveMap F) (nerveMap G) ↔ Nonempty (F ≅ G) := by
  refine ⟨?_, fun ⟨e⟩ => areNaturallyEquivalent_nerveMap e⟩
  rintro ⟨h, h₀, h₁, hh⟩
  obtain ⟨α, hα⟩ := exists_natTrans_of_homotopy h h₀ h₁
  have : ∀ c, IsIso (α.app c) := fun c =>
    (isInvertibleEdge_nerve_iff _).1
      (isInvertibleEdge_of_edge_eq (f := Edge.mk' _) (f' := nerve.edgeMk (α.app c)) (hα c)
        (hh (nerveEquiv.symm c)))
  have : IsIso α := NatIso.isIso_of_isIso_app α
  exact ⟨asIso α⟩

end Nerve

/-- A functor between small categories is an equivalence of categories exactly when its nerve
is an equivalence. -/
theorem isEquivalence_nerveMap_iff {C D : Type u} [Category.{u} C] [Category.{u} D]
    (F : C ⥤ D) : IsEquivalence (nerveMap F) ↔ F.IsEquivalence := by
  refine ⟨?_, fun _ => isEquivalence_nerveMap F.asEquivalence⟩
  rintro ⟨-, -, G', h₁, h₂⟩
  obtain ⟨G, rfl⟩ := nerveFunctor.{u, u}.map_surjective (X := Cat.of D) (Y := Cat.of C) G'
  obtain ⟨e₁⟩ := (areNaturallyEquivalent_nerveMap_iff (F := 𝟭 C) (G := F ⋙ G.toFunctor)).1 h₁
  obtain ⟨e₂⟩ := (areNaturallyEquivalent_nerveMap_iff (F := G.toFunctor ⋙ F) (G := 𝟭 D)).1 h₂
  exact (CategoryTheory.Equivalence.mk F G.toFunctor e₁ e₂).isEquivalence_functor

/-- No map from the nerve of `{0 < 1}` to the nerve of the one-element ordered set is an
equivalence, although each such map has a section. -/
theorem not_isEquivalence_interval_point (F : nerve (Fin 2) ⟶ nerve (Fin 1)) :
    ¬ IsEquivalence F := by
  rintro ⟨-, -, G, hG, -⟩
  obtain ⟨e₀, he₀⟩ := exists_invertible_edge_of_areNaturallyEquivalent hG (nerveEquiv.symm 0)
  obtain ⟨e₁, -⟩ := exists_invertible_edge_of_areNaturallyEquivalent hG (nerveEquiv.symm 1)
  have hF : F.app (op ⦋0⦌) (nerveEquiv.symm (0 : Fin 2)) =
      F.app (op ⦋0⦌) (nerveEquiv.symm (1 : Fin 2)) :=
    nerveEquiv.injective (Subsingleton.elim _ _)
  have h0 : nerveEquiv ((F ≫ G).app (op ⦋0⦌) (nerveEquiv.symm (0 : Fin 2))) ≤ (0 : Fin 2) :=
    le_of_isInvertibleEdge he₀
  have h1 : (1 : Fin 2) ≤ nerveEquiv ((F ≫ G).app (op ⦋0⦌) (nerveEquiv.symm (1 : Fin 2))) :=
    leOfHom (nerve.homEquiv e₁)
  have h : (F ≫ G).app (op ⦋0⦌) (nerveEquiv.symm (0 : Fin 2)) =
      (F ≫ G).app (op ⦋0⦌) (nerveEquiv.symm (1 : Fin 2)) :=
    congrArg (G.app _) hF
  rw [h] at h0
  exact absurd (h1.trans h0) (by decide)

/-- The functor from the category with two objects and exactly one morphism between any two
of them to the one-element ordered set. -/
def codiscreteToPoint : Codiscrete Bool ⥤ Fin 1 := (Functor.const _).obj 0

/-- The functor from the category with two uniquely isomorphic objects to the one-element
ordered set is an equivalence of categories. -/
def codiscreteEquivalence : Codiscrete Bool ≌ Fin 1 where
  functor := codiscreteToPoint
  inverse := (Functor.const _).obj ⟨false⟩
  unitIso := NatIso.ofComponents (fun _ => Codiscrete.iso _ _) (fun _ => rfl)
  counitIso := NatIso.ofComponents (fun _ => eqToIso (Subsingleton.elim _ _))
    (fun _ => Subsingleton.elim _ _)
  functor_unitIso_comp _ := Subsingleton.elim _ _

/-- The nerve of the functor from the category with two uniquely isomorphic objects to the
one-element ordered set is an equivalence. -/
theorem isEquivalence_nerveMap_codiscreteToPoint : IsEquivalence (nerveMap codiscreteToPoint) :=
  isEquivalence_nerveMap codiscreteEquivalence

/-- The nerve of the functor from the category with two uniquely isomorphic objects to the
one-element ordered set is not an isomorphism of simplicial sets: an equivalence need not be
an isomorphism. -/
theorem not_isIso_nerveMap_codiscreteToPoint : ¬ IsIso (nerveMap codiscreteToPoint) := by
  intro h
  have h₁ : (nerveMap codiscreteToPoint).app (op ⦋0⦌) (nerveEquiv.symm ⟨false⟩) =
      (nerveMap codiscreteToPoint).app (op ⦋0⦌) (nerveEquiv.symm ⟨true⟩) :=
    nerveEquiv.injective (Subsingleton.elim _ _)
  have h₂ := congrArg ((inv (nerveMap codiscreteToPoint)).app (op ⦋0⦌)) h₁
  have h₃ : ∀ x, (inv (nerveMap codiscreteToPoint)).app (op ⦋0⦌)
      ((nerveMap codiscreteToPoint).app (op ⦋0⦌) x) = x := fun x => by
    change (nerveMap codiscreteToPoint ≫ inv (nerveMap codiscreteToPoint)).app (op ⦋0⦌) x = x
    rw [IsIso.hom_inv_id]
    rfl
  have h₄ := congrArg (fun x => (nerveEquiv x).as) ((h₃ _).symm.trans (h₂.trans (h₃ _)))
  exact absurd h₄ (by decide)

/-! ### A simplicial set that is not a quasicategory -/

/-- The vertex at the place `i` of a simplex `x` of the standard simplex is the vertex
`x i`. -/
theorem stdSimplex_map_const_apply {n d : ℕ} (x : (Δ[n] : SSet.{u}) _⦋d⦌) (i : Fin (d + 1)) :
    (Δ[n] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋d⦌ i).op x =
      stdSimplex.obj₀Equiv.symm (x i) := by
  apply stdSimplex.ext
  intro j
  fin_cases j
  rfl

/-- The horn `Λ[2, 1]`, two edges `0 ⟶ 1 ⟶ 2` with no composite, is not a quasicategory: a
retraction of the triangle onto it would send the edge from `0` to `2` of the triangle to an
edge of the horn with the same end points, and there is none. -/
theorem not_quasicategory_horn_two_one : ¬ Quasicategory (Λ[2, 1] : SSet.{u}) := by
  intro h
  obtain ⟨σ, hσ⟩ := h.hornFilling' (n := 0) (i := 1) (𝟙 _) (by decide) (by decide)
  have hv : ∀ v : (Δ[2] : SSet.{u}) _⦋0⦌, (σ.app _ v).1 = v := fun v => by
    have hmem : v ∈ (Λ[2, 1] : (Δ[2] : SSet.{u}).Subcomplex).obj (op ⦋0⦌) := by
      rw [horn_obj_zero]
      trivial
    exact (congrArg (fun φ => (φ.app (op ⦋0⦌) ⟨v, hmem⟩).1) hσ).symm
  let E : (Δ[2] : SSet.{u}) _⦋1⦌ := stdSimplex.edge 2 0 2 (by decide)
  have hE : (σ.app _ E).1 = E := by
    apply stdSimplex.ext
    intro j
    have nat : (Δ[2] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op (σ.app _ E).1 =
        (σ.app _ ((Δ[2] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op E)).1 := by
      have := NatTrans.naturality_apply σ (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op E
      exact (congrArg Subtype.val this).symm
    rw [stdSimplex_map_const_apply E j, hv, stdSimplex_map_const_apply (σ.app _ E).1 j] at nat
    exact stdSimplex.obj₀Equiv.symm.injective nat
  have hmem : E ∈ (Λ[2, 1] : (Δ[2] : SSet.{u}).Subcomplex).obj (op ⦋1⦌) := hE ▸ (σ.app _ E).2
  rw [mem_horn_iff_notMem_range] at hmem
  obtain ⟨j, hj, hj'⟩ := hmem
  fin_cases j
  · exact hj' ⟨0, rfl⟩
  · exact hj rfl
  · exact hj' ⟨1, rfl⟩

/-- The identity of the horn `Λ[2, 1]` is not an equivalence, although it is its own inverse
and is naturally equivalent to itself: the horn is not a quasicategory. -/
theorem not_isEquivalence_id_horn_two_one : ¬ IsEquivalence (𝟙 (Λ[2, 1] : SSet.{u})) :=
  fun h => not_quasicategory_horn_two_one h.1

/-- The identity of the horn `Λ[2, 1]` is naturally equivalent to itself. -/
theorem areNaturallyEquivalent_id_horn_two_one :
    AreNaturallyEquivalent (𝟙 (Λ[2, 1] : SSet.{u})) (𝟙 (Λ[2, 1] : SSet.{u})) :=
  areNaturallyEquivalent_refl _

attribute [local instance] TwoCells.homCategoryQCat in
/-- Link with Mathlib. A functor of quasicategories is an equivalence exactly when it is the functor
of an equivalence in Mathlib's bicategory of quasicategories, whose 2-cells are the homotopy classes
of natural transformations. -/
theorem isEquivalence_iff_exists_equivalence_hom_eq {C D : SSet.QCat.{u}} (F : C ⟶ D) :
    IsEquivalence F.hom ↔ ∃ e : Bicategory.Equivalence C D, e.hom = F := by
  constructor
  · rintro ⟨-, -, G, ⟨a, a₀, a₁, ha⟩, b, b₀, b₁, hb⟩
    let G' : D ⟶ C := ObjectProperty.homMk G
    let η : 𝟙 C ≅ F ≫ G' :=
      @asIso _ _ _ _ (TwoCells.twoCell a a₀ a₁) (TwoCells.isIso_twoCell a a₀ a₁ ha)
    let ε : G' ≫ F ≅ 𝟙 D :=
      @asIso _ _ _ _ (TwoCells.twoCell b b₀ b₁) (TwoCells.isIso_twoCell b b₀ b₁ hb)
    exact ⟨Bicategory.Equivalence.mkOfAdjointifyCounit η ε, rfl⟩
  · rintro ⟨e, rfl⟩
    have key : ∀ {A B : SSet.QCat.{u}} {f g : A ⟶ B}, (f ≅ g) →
        AreNaturallyEquivalent f.hom g.hom := fun i ↦ by
      obtain ⟨h, h₀, h₁, hh⟩ := TwoCells.exists_twoCell_eq i.hom
      have : IsIso (TwoCells.twoCell h h₀ h₁) := hh ▸ i.isIso_hom
      exact ⟨h, h₀, h₁, TwoCells.isInvertibleTransformation_of_isIso_twoCell h h₀ h₁⟩
    exact ⟨C.property, D.property, e.inv.hom, key e.unit, key e.counit⟩

end EquivalenceSanity

end InfinityCat
