import Canon.InfinityCat.SymmetricMonoidal
import Canon.InfinityCat.FinPointed.Sanity
import Canon.InfinityCat.FullSubcomplex.Sanity
import Canon.InfinityCat.Models.ThickPoint
import Canon.Lemmas.InfinityCat.TruthValuesMonoidal
import Canon.Lemmas.InfinityCat.CoCartesian
import Canon.Lemmas.InfinityCat.NerveElements
import Canon.Lemmas.InfinityCat.SymmetricMonoidal
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.AlgebraicTopology.Quasicategory.Nerve

/-!
# Tests for symmetric monoidal infinity-categories

The maps `ρ^i` and the fold maps are given by the expected formulas.  The identity of
`N(Fin_*)` is a symmetric monoidal infinity-category, with one object, while the inclusions of
the empty simplicial subset and of the vertex `{*}` are not; every fibre of a symmetric
monoidal infinity-category has an object.  Symmetric monoidal functors contain the identities
and are closed under composition, and a map over `N(Fin_*)` need not be one.  The vertices of
the simplicial set of symmetric monoidal functors are exactly the symmetric monoidal functors,
and its edges are the natural transformations between them that lie over `N(Fin_*)`.
A commutative monoid gives a symmetric monoidal infinity-category whose underlying
infinity-category has the elements of the monoid as objects and whose tensor product is the
multiplication; homomorphisms of monoids give symmetric monoidal functors.  More generally,
the nerve of the category of elements of a functor from pointed finite sets to sets is a
symmetric monoidal infinity-category exactly when the functor satisfies Segal's condition;
the constant functor at a set with two elements and the functor of pointed maps out of
`{*, 1}` do not.  The truth values
with disjunction form a symmetric monoidal infinity-category whose underlying infinity-category
is the nerve of the ordered set of propositions; replacing every proposition by the false one
is a symmetric monoidal functor of it, while replacing every proposition by the true one is a
map over `N(Fin_*)` that is not.

The Segal maps are equivalences and need not be isomorphisms, and coCartesian lifts need not be
unique: the product of `N(Fin_*)` with the nerve of the category with two objects and exactly
one morphism between any two objects is a symmetric monoidal infinity-category; its Segal map
over `{*}` is an equivalence from an infinity-category with two objects to a point, and every
edge of `N(Fin_*)` has two different coCartesian lifts with the same source.
-/

namespace InfinityCat

namespace SymmetricMonoidalSanity

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

variable {C D E : SSet.{u}}

/-- The map `ρ^i` sends the point `i` to the point `1` of `{*, 1}` and every other point to the
base point. -/
theorem rho_apply (n : ℕ) (i j : Fin n) :
    (FinPointedSanity.toPointed.map (FinPtd.rho.{u} n i)).toFun (some j) =
      if j = i then some 0 else none :=
  rfl

/-- The map `ρ^i` sends the point `i` to the point other than the base point. -/
theorem rho_apply_self (n : ℕ) (i : Fin n) : FinPtd.rho.{u} n i i = some 0 :=
  if_pos rfl

/-- The map `ρ^i` sends a point `j` other than `i` to the base point. -/
theorem rho_apply_of_ne (n : ℕ) (i j : Fin n) (h : j ≠ i) : FinPtd.rho.{u} n i j = none :=
  if_neg h

/-- The fold map sends every point other than the base point to the point `1` of `{*, 1}`. -/
theorem fold_apply (n : ℕ) (j : Fin n) :
    (FinPointedSanity.toPointed.map (FinPtd.fold.{u} n)).toFun (some j) = some 0 :=
  rfl

/-- The map `ρ^0` out of `{*, 1}` is the identity. -/
theorem rho_one : FinPtd.rho.{u} 1 0 = 𝟙 _ := by
  funext j
  obtain rfl : j = 0 := Subsingleton.elim _ _
  rfl

/-- The two maps `ρ^0` and `ρ^1` out of `{*, 1, 2}` are different. -/
theorem rho_two_ne : FinPtd.rho.{u} 2 0 ≠ FinPtd.rho 2 1 := by
  intro h
  have := congr_fun h 0
  revert this
  decide

/-- The edge `ρ^i` of the nerve is the one given by the morphism `ρ^i`. -/
theorem homEquiv_rho (n : ℕ) (i : Fin n) :
    nerve.homEquiv (NFin.rho.{u} n i) = FinPtd.rho n i :=
  nerve.homEquiv.apply_symm_apply _

/-- The fold edge of the nerve is the one given by the fold map. -/
theorem homEquiv_fold (n : ℕ) : nerve.homEquiv (NFin.fold.{u} n) = FinPtd.fold n :=
  nerve.homEquiv.apply_symm_apply _

/-! ### Symmetric monoidal infinity-categories -/

/-- The identity of `N(Fin_*)` is a symmetric monoidal infinity-category: every edge is
coCartesian, each fibre is a point, and so is each product of fibres. -/
theorem isSymmetricMonoidal_id : IsSymmetricMonoidal (𝟙 NFin.{u}) :=
  inferInstance

/-- Every fibre of a symmetric monoidal infinity-category has an object: the fibre over `{*}`
is equivalent to a point, and an object there can be pushed forward along the edge from `{*}`
to `{*, 1, …, n}`.  For `n = 1` this is a unit object of the underlying infinity-category. -/
theorem exists_vertex_over_pt (p : C ⟶ NFin.{u}) [h : IsSymmetricMonoidal p] (n : ℕ) :
    ∃ x : C _⦋0⦌, p.app _ x = NFin.pt n := by
  obtain ⟨F, -, -, -, G, -, -⟩ := h.segal 0
  let z : Δ[0] ⟶ ∏ᶜ fun _ : Fin 0 => (fibre p (NFin.pt 1) : SSet.{u}) :=
    Pi.lift fun i => i.elim0
  let x₀ : (fibre p (NFin.pt 0) : SSet.{u}) _⦋0⦌ := yonedaEquiv (z ≫ G)
  have hx₀ : p.app _ x₀.1 = NFin.pt 0 := (vertex_mem_fibre_iff p _ _).1 x₀.2
  let f : Edge (NFin.pt.{u} 0) (NFin.pt n) :=
    nerve.edgeMk (show FinPtd.of.{u} 0 ⟶ FinPtd.of n from fun i => i.elim0)
  obtain ⟨e, -, hpe, -⟩ := h.isCoCartesianFibration.2 x₀.1 f.edge (f.src_eq.trans hx₀.symm)
  exact ⟨C.δ 0 e, by rw [δ_naturality_apply, hpe, f.tgt_eq]⟩

/-- The inclusion of the empty simplicial subset of `N(Fin_*)` is not a symmetric monoidal
infinity-category: its fibre over `{*}` is empty, not equivalent to a point. -/
theorem not_isSymmetricMonoidal_bot : ¬ IsSymmetricMonoidal (⊥ : NFin.{u}.Subcomplex).ι := by
  intro h
  obtain ⟨x, -⟩ := exists_vertex_over_pt (⊥ : NFin.{u}.Subcomplex).ι 0
  exact x.2

/-- The inclusion of the vertex `{*}` of `N(Fin_*)` is not a symmetric monoidal
infinity-category: the edge from `{*}` to `{*, 1}` has no lift. -/
theorem not_isSymmetricMonoidal_ofSimplex_pt_zero :
    ¬ IsSymmetricMonoidal (Subcomplex.ofSimplex (NFin.pt.{u} 0)).ι := by
  intro h
  obtain ⟨x, hx⟩ := exists_vertex_over_pt (Subcomplex.ofSimplex (NFin.pt.{u} 0)).ι 1
  have h0 := vertex_of_mem_ofSimplex_vertex (NFin.pt.{u} 0) x.2 (𝟙 _)
  rw [op_id, Functor.map_id_apply] at h0
  exact absurd (NFin.pt_injective (hx.symm.trans h0)) (by decide)

/-- A symmetric monoidal infinity-category is an inner fibration over `N(Fin_*)`. -/
theorem innerFibration (p : C ⟶ NFin.{u}) [IsSymmetricMonoidal p] : InnerFibration p :=
  inferInstance

/-! ### The underlying infinity-category -/

/-- The objects of the underlying infinity-category are the vertices lying over `{*, 1}`. -/
theorem vertex_mem_underlying_iff (p : C ⟶ NFin.{u}) (x : C _⦋0⦌) :
    x ∈ (underlying p).obj (op ⦋0⦌) ↔ p.app _ x = NFin.pt 1 :=
  vertex_mem_fibre_iff p _ x

/-- The vertex `{*, 1}` is an object of the underlying infinity-category of the identity of
`N(Fin_*)`. -/
theorem pt_one_mem_underlying_id :
    NFin.pt.{u} 1 ∈ (underlying (𝟙 NFin.{u})).obj (op ⦋0⦌) :=
  (vertex_mem_underlying_iff _ _).2 rfl

/-- The vertex `{*}` is not an object of the underlying infinity-category of the identity of
`N(Fin_*)`. -/
theorem pt_zero_notMem_underlying_id :
    NFin.pt.{u} 0 ∉ (underlying (𝟙 NFin.{u})).obj (op ⦋0⦌) := fun h =>
  absurd (NFin.pt_injective ((vertex_mem_underlying_iff _ _).1 h)) (by decide)

/-- The underlying infinity-category of the identity of `N(Fin_*)` is the point `{*, 1}`. -/
theorem underlying_id : underlying (𝟙 NFin.{u}) = Subcomplex.ofSimplex (NFin.pt 1) :=
  rfl

/-- The underlying infinity-category of a symmetric monoidal infinity-category is a
quasicategory. -/
theorem quasicategory_underlying (p : C ⟶ NFin.{u}) [IsSymmetricMonoidal p] :
    Quasicategory (underlying p : SSet.{u}) :=
  inferInstance

/-! ### Symmetric monoidal functors -/

/-- The identity is a symmetric monoidal functor. -/
theorem isSymMonFunctor_id (p : C ⟶ NFin.{u}) : IsSymMonFunctor p p (𝟙 C) :=
  ⟨Category.id_comp p, fun _ he => he⟩

/-- Symmetric monoidal functors are closed under composition. -/
theorem isSymMonFunctor_comp {p : C ⟶ NFin.{u}} {q : D ⟶ NFin.{u}} {r : E ⟶ NFin.{u}}
    {F : C ⟶ D} {G : D ⟶ E} (hF : IsSymMonFunctor p q F) (hG : IsSymMonFunctor q r G) :
    IsSymMonFunctor p r (F ≫ G) :=
  ⟨by rw [Category.assoc, hG.1, hF.1], fun e he => hG.2 _ (hF.2 e he)⟩

/-- The only symmetric monoidal functor from the identity of `N(Fin_*)` to itself is the
identity. -/
theorem isSymMonFunctor_id_id_iff (F : NFin.{u} ⟶ NFin.{u}) :
    IsSymMonFunctor (𝟙 NFin.{u}) (𝟙 NFin.{u}) F ↔ F = 𝟙 NFin.{u} :=
  ⟨fun h => (Category.comp_id F).symm.trans h.1, by rintro rfl; exact isSymMonFunctor_id _⟩

/-- A symmetric monoidal functor sends the underlying infinity-category of its source into
the underlying infinity-category of its target. -/
theorem app_mem_underlying {p : C ⟶ NFin.{u}} {q : D ⟶ NFin.{u}} {F : C ⟶ D}
    (h : IsSymMonFunctor p q F) {Δ : SimplexCategoryᵒᵖ} {x : C.obj Δ}
    (hx : x ∈ (underlying p).obj Δ) : F.app Δ x ∈ (underlying q).obj Δ := by
  change q.app Δ (F.app Δ x) ∈ (Subcomplex.ofSimplex (NFin.pt 1)).obj Δ
  rw [← h.1] at hx
  exact hx

/-- A map compatible with the maps to `N(Fin_*)` need not be a symmetric monoidal functor.
Let `A` be the full simplicial subset of `N(Fin_*)` on the vertices `{*}` and `{*, 1, 2}`, and
`B` its union with the edge from `{*}` to `{*, 1}`.  Every edge of `A` is coCartesian for the
inclusion of `A`, but the edge from `{*}` to `{*, 1, 2}` is not coCartesian for the inclusion
of `B`, so that the inclusion of `A` into `B` is not a symmetric monoidal functor. -/
theorem not_isSymMonFunctor_homOfLE :
    ¬ IsSymMonFunctor (fullSubcomplex NFin.{u} {NFin.pt 0, NFin.pt 2}).ι
      (fullSubcomplex NFin.{u} {NFin.pt 0, NFin.pt 2} ⊔
        Subcomplex.ofSimplex (NFin.fold.{u} 0).edge).ι
      (Subcomplex.homOfLE le_sup_left) := by
  rintro ⟨-, h⟩
  obtain ⟨e, he⟩ := exists_edge_not_isCoCartesianEdge_sup (NFin.fold.{u} 0).edge
    (NFin.fold 0).src_eq (NFin.fold 0).tgt_eq
  exact he (h e (isCoCartesianEdge_fullSubcomplex_ι _ e))

/-! ### The simplicial set of symmetric monoidal functors -/

/-- The bijection between maps and vertices of the simplicial set of maps is compatible with
composition: the map of simplicial sets of maps induced by `q` sends the vertex of `F` to the
vertex of `F ≫ q`. -/
theorem ihom_map_homVertexEquiv (q : D ⟶ E) (F : C ⟶ D) :
    ((ihom C).map q).app (op ⦋0⦌) (homVertexEquiv C D F) = homVertexEquiv C E (F ≫ q) :=
  rfl

/-- The vertices of the simplicial set of symmetric monoidal functors are exactly the
symmetric monoidal functors. -/
theorem vertex_mem_funTensor_iff (p : C ⟶ NFin.{u}) (q : D ⟶ NFin.{u}) (F : C ⟶ D) :
    homVertexEquiv C D F ∈ (FunTensor p q).obj (op ⦋0⦌) ↔ IsSymMonFunctor p q F := by
  constructor
  · rintro ⟨-, h⟩
    have h' : IsSymMonFunctor p q ((homVertexEquiv C D).symm (homVertexEquiv C D F)) :=
      (vertex_mem_fullSubcomplex_iff _).1 h
    rwa [Equiv.symm_apply_apply] at h'
  · intro h
    refine ⟨?_, (vertex_mem_fullSubcomplex_iff _).2 ?_⟩
    · rw [vertex_mem_fibre_iff, ihom_map_homVertexEquiv, h.1]
    · change IsSymMonFunctor p q ((homVertexEquiv C D).symm (homVertexEquiv C D F))
      rwa [Equiv.symm_apply_apply]

/-- The simplicial set of symmetric monoidal functors from the identity of `N(Fin_*)` to
itself has exactly one vertex, the identity. -/
theorem vertex_mem_funTensor_id_iff (x : ((ihom NFin.{u}).obj NFin.{u}) _⦋0⦌) :
    x ∈ (FunTensor (𝟙 NFin.{u}) (𝟙 NFin.{u})).obj (op ⦋0⦌) ↔
      x = homVertexEquiv NFin.{u} NFin.{u} (𝟙 NFin.{u}) := by
  obtain ⟨F, rfl⟩ := (homVertexEquiv NFin.{u} NFin.{u}).surjective x
  rw [vertex_mem_funTensor_iff, isSymMonFunctor_id_id_iff, Equiv.apply_eq_iff_eq]

/-- The inclusion of the full simplicial subset `A` of `N(Fin_*)` on `{*}` and `{*, 1, 2}`
into its union `B` with the edge from `{*}` to `{*, 1}` is compatible with the maps to
`N(Fin_*)` but is not a vertex of the simplicial set of symmetric monoidal functors. -/
theorem homVertexEquiv_homOfLE_notMem_funTensor :
    homVertexEquiv _ _ (Subcomplex.homOfLE (le_sup_left :
        fullSubcomplex NFin.{u} {NFin.pt 0, NFin.pt 2} ≤
          fullSubcomplex NFin.{u} {NFin.pt 0, NFin.pt 2} ⊔
            Subcomplex.ofSimplex (NFin.fold.{u} 0).edge)) ∉
      (FunTensor (fullSubcomplex NFin.{u} {NFin.pt 0, NFin.pt 2}).ι
        (fullSubcomplex NFin.{u} {NFin.pt 0, NFin.pt 2} ⊔
          Subcomplex.ofSimplex (NFin.fold.{u} 0).edge).ι).obj (op ⦋0⦌) := fun h =>
  not_isSymMonFunctor_homOfLE ((vertex_mem_funTensor_iff _ _ _).1 h)

/-- The vertex of the simplicial set of maps given by a map `F` is the vertex corresponding
to the map `C ⊗ Δ[0] ⟶ D` given by `F`. -/
theorem homVertexEquiv_eq_yonedaEquiv_curry (F : C ⟶ D) :
    homVertexEquiv C D F = yonedaEquiv (MonoidalClosed.curry (fst C Δ[0] ≫ F)) := by
  apply Functor.functorHom_ext
  intro Y f
  rfl

/-- The inclusion of the vertex `0` of `Δ[1]`, times `C`. -/
theorem whiskerLeft_δ_one : C ◁ stdSimplex.δ (1 : Fin 2) = fst C Δ[0] ≫ ι₀ := by
  apply CartesianMonoidalCategory.hom_ext
  · rw [whiskerLeft_fst, Category.assoc, ι₀_fst, Category.comp_id]
  · rw [whiskerLeft_snd, Category.assoc, ι₀_snd, comp_const, ← stdSimplex_δ_one_id,
      ← stdSimplex.yonedaEquiv_δ_comp, Category.comp_id]
    have h : (stdSimplex.δ (1 : Fin 2) : Δ[0] ⟶ (Δ[1] : SSet.{u})) =
        const (yonedaEquiv (stdSimplex.δ (1 : Fin 2))) :=
      (yonedaEquiv.symm_apply_apply _).symm.trans (yonedaEquiv_symm_zero _)
    exact (congrArg (fun φ => snd C Δ[0] ≫ φ) h).trans (comp_const _ _)

/-- The inclusion of the vertex `1` of `Δ[1]`, times `C`. -/
theorem whiskerLeft_δ_zero : C ◁ stdSimplex.δ (0 : Fin 2) = fst C Δ[0] ≫ ι₁ := by
  apply CartesianMonoidalCategory.hom_ext
  · rw [whiskerLeft_fst, Category.assoc, ι₁_fst, Category.comp_id]
  · rw [whiskerLeft_snd, Category.assoc, ι₁_snd, comp_const, ← stdSimplex_δ_zero_id,
      ← stdSimplex.yonedaEquiv_δ_comp, Category.comp_id]
    have h : (stdSimplex.δ (0 : Fin 2) : Δ[0] ⟶ (Δ[1] : SSet.{u})) =
        const (yonedaEquiv (stdSimplex.δ (0 : Fin 2))) :=
      (yonedaEquiv.symm_apply_apply _).symm.trans (yonedaEquiv_symm_zero _)
    exact (congrArg (fun φ => snd C Δ[0] ≫ φ) h).trans (comp_const _ _)

/-- The source of the edge of the simplicial set of maps given by `H : C ⊗ Δ[1] ⟶ D` is the
vertex of the restriction of `H` to the vertex `0` of `Δ[1]`. -/
theorem δ_one_yonedaEquiv_curry (H : C ⊗ Δ[1] ⟶ D) :
    ((ihom C).obj D).δ 1 (yonedaEquiv (MonoidalClosed.curry H)) =
      homVertexEquiv C D (ι₀ ≫ H) := by
  rw [← stdSimplex.yonedaEquiv_δ_comp, ← MonoidalClosed.curry_natural_left,
    homVertexEquiv_eq_yonedaEquiv_curry, whiskerLeft_δ_one, Category.assoc]

/-- The target of the edge of the simplicial set of maps given by `H : C ⊗ Δ[1] ⟶ D` is the
vertex of the restriction of `H` to the vertex `1` of `Δ[1]`. -/
theorem δ_zero_yonedaEquiv_curry (H : C ⊗ Δ[1] ⟶ D) :
    ((ihom C).obj D).δ 0 (yonedaEquiv (MonoidalClosed.curry H)) =
      homVertexEquiv C D (ι₁ ≫ H) := by
  rw [← stdSimplex.yonedaEquiv_δ_comp, ← MonoidalClosed.curry_natural_left,
    homVertexEquiv_eq_yonedaEquiv_curry, whiskerLeft_δ_zero, Category.assoc]

/-- The edge of the simplicial set of maps given by `H : C ⊗ Δ[1] ⟶ D` lies in the fibre of
composition with `q` over the vertex of `p` exactly when `H ≫ q` is `p` on the factor `C`. -/
theorem yonedaEquiv_curry_mem_fibre_iff (p : C ⟶ E) (q : D ⟶ E) (H : C ⊗ Δ[1] ⟶ D) :
    yonedaEquiv (MonoidalClosed.curry H) ∈
      (fibre ((ihom C).map q) (homVertexEquiv C E p)).obj (op ⦋1⦌) ↔
        H ≫ q = fst C Δ[1] ≫ p := by
  change yonedaEquiv (MonoidalClosed.curry H ≫ (ihom C).map q) ∈
    (Subcomplex.ofSimplex (homVertexEquiv C E p)).obj (op ⦋1⦌) ↔ _
  rw [← MonoidalClosed.curry_natural_right, Subcomplex.mem_ofSimplex_obj_iff,
    homVertexEquiv_eq_yonedaEquiv_curry]
  have key : ∀ f : ⦋1⦌ ⟶ ⦋0⦌, ((ihom C).obj E).map f.op
      (yonedaEquiv (MonoidalClosed.curry (fst C Δ[0] ≫ p))) =
        yonedaEquiv (MonoidalClosed.curry (fst C Δ[1] ≫ p)) := by
    intro f
    rw [yonedaEquiv_naturality, ← MonoidalClosed.curry_natural_left, whiskerLeft_fst_assoc]
  constructor
  · rintro ⟨f, hf⟩
    have h := yonedaEquiv.injective ((key f).symm.trans hf)
    exact (MonoidalClosed.curry_injective h).symm
  · intro h
    exact ⟨SimplexCategory.σ 0, (key _).trans (by rw [h])⟩

/-- The edges of the simplicial set of symmetric monoidal functors: the edge of the
simplicial set of maps given by `H : C ⊗ Δ[1] ⟶ D`, a natural transformation from `ι₀ ≫ H`
to `ι₁ ≫ H`, lies in it exactly when `H` lies over `p` and `ι₀ ≫ H`, `ι₁ ≫ H` are
symmetric monoidal functors. -/
theorem edge_mem_funTensor_iff (p : C ⟶ NFin.{u}) (q : D ⟶ NFin.{u}) (H : C ⊗ Δ[1] ⟶ D) :
    yonedaEquiv (MonoidalClosed.curry H) ∈ (FunTensor p q).obj (op ⦋1⦌) ↔
      H ≫ q = fst C Δ[1] ≫ p ∧ IsSymMonFunctor p q (ι₀ ≫ H) ∧
        IsSymMonFunctor p q (ι₁ ≫ H) := by
  have h2 : yonedaEquiv (MonoidalClosed.curry H) ∈ (fullSubcomplex ((ihom C).obj D)
      {x | IsSymMonFunctor p q ((homVertexEquiv C D).symm x)}).obj (op ⦋1⦌) ↔
        IsSymMonFunctor p q (ι₀ ≫ H) ∧ IsSymMonFunctor p q (ι₁ ≫ H) := by
    rw [FullSubcomplexSanity.edge_mem_iff, δ_one_yonedaEquiv_curry, δ_zero_yonedaEquiv_curry]
    simp only [Set.mem_ofPred_eq, Equiv.symm_apply_apply]
  exact (and_congr (yonedaEquiv_curry_mem_fibre_iff p q H) h2)

/-- The natural transformation from the identity functor of the category of pointed finite
sets to itself whose components send every point to the base point. -/
def zeroTransformation : 𝟭 FinPtd.{u} ⟶ 𝟭 FinPtd.{u} where
  app _ := fun _ => none
  naturality _ _ f := by
    funext i
    change (f i).bind (fun _ => none) = none
    cases f i <;> rfl

/-- The map `N(Fin_*) ⊗ Δ[1] ⟶ N(Fin_*)` given by the natural transformation from the identity
functor of pointed finite sets to itself by the maps to the base point. -/
def zeroHomotopy : NFin.{u} ⊗ Δ[1] ⟶ NFin.{u} :=
  nerveHomotopy zeroTransformation.{u}

/-- The two ends of the natural transformation by the maps to the base point are the identity
of `N(Fin_*)`, a symmetric monoidal functor. -/
theorem ι_comp_zeroHomotopy :
    ι₀ ≫ zeroHomotopy.{u} = 𝟙 NFin.{u} ∧ ι₁ ≫ zeroHomotopy.{u} = 𝟙 NFin.{u} :=
  ⟨ι₀_nerveHomotopy _, ι₁_nerveHomotopy _⟩

/-- An edge of the simplicial set of maps whose two ends are symmetric monoidal functors need
not be an edge of the simplicial set of symmetric monoidal functors: the natural
transformation from the identity of `N(Fin_*)` to itself by the maps to the base point does
not lie over the identity of `N(Fin_*)`. -/
theorem yonedaEquiv_curry_zeroHomotopy_notMem_funTensor :
    yonedaEquiv (MonoidalClosed.curry zeroHomotopy.{u}) ∉
      (FunTensor (𝟙 NFin.{u}) (𝟙 NFin.{u})).obj (op ⦋1⦌) := by
  rw [edge_mem_funTensor_iff]
  rintro ⟨h, -, -⟩
  have h1 := congrArg (fun φ => yonedaEquiv (lift (const (NFin.pt.{u} 1)) (𝟙 Δ[1]) ≫ φ)) h
  have h2 : ComposableArrows.mk₁ (zeroTransformation.{u}.app (FinPtd.of 1)) =
      ComposableArrows.mk₁ (𝟙 (FinPtd.of.{u} 1)) :=
    (component_nerveHomotopy zeroTransformation.{u} (FinPtd.of 1)).symm.trans
      ((h1.trans (component_fst_comp (𝟙 NFin.{u}) (NFin.pt 1))).trans
        (ComposableArrows.ext₁ rfl rfl rfl))
  obtain ⟨_, _, h3⟩ := (mk₁_eq_mk₁_iff _ _).1 h2
  have h4 : (none : Option (Fin 1)) = some 0 := congrFun h3 (0 : Fin 1)
  exact absurd h4 (by simp)

/-- The constant natural transformation of a symmetric monoidal functor `F` is an edge of the
simplicial set of symmetric monoidal functors. -/
theorem yonedaEquiv_curry_fst_comp_mem_funTensor (p : C ⟶ NFin.{u}) (q : D ⟶ NFin.{u})
    (F : C ⟶ D) (hF : IsSymMonFunctor p q F) :
    yonedaEquiv (MonoidalClosed.curry (fst C Δ[1] ≫ F)) ∈
      (FunTensor p q).obj (op ⦋1⦌) := by
  rw [edge_mem_funTensor_iff, Category.assoc, hF.1, ← Category.assoc, ι₀_fst,
    ← Category.assoc, ι₁_fst, Category.id_comp]
  exact ⟨rfl, hF, hF⟩

/-- The simplicial set of symmetric monoidal functors into a symmetric monoidal
infinity-category is a quasicategory. -/
theorem quasicategory_funTensor (p : C ⟶ NFin.{u}) (q : D ⟶ NFin.{u}) [IsSymmetricMonoidal q] :
    Quasicategory (FunTensor p q : SSet.{u}) :=
  inferInstance

/-! ### The symmetric monoidal infinity-category of a commutative monoid -/

/-- The functor from pointed finite sets to sets given by a commutative monoid `M`: it sends
`{*, 1, …, n}` to `M^n`, and a pointed map `f` to the map that multiplies, for each point `j`
of the target other than the base point, the entries at the points that `f` sends to `j`. -/
def monoidFunctor (M : Type u) [CommMonoid M] : FinPtd.{u} ⥤ Type u where
  obj n := Fin n.card → M
  map {m n} f := ↾fun x j => ∏ i with f i = some j, x i
  map_id n := by
    ext x j
    change ∏ i with some i = some j, x i = x j
    simp [Finset.filter_eq']
  map_comp {l m n} f g := by
    ext x k
    change ∏ i with (f i).bind g = some k, x i =
      ∏ j with g j = some k, ∏ i with f i = some j, x i
    calc ∏ i with (f i).bind g = some k, x i
        = ∏ i, ∏ j, if g j = some k ∧ f i = some j then x i else 1 := by
          rw [Finset.prod_filter]
          refine Finset.prod_congr rfl fun i _ => ?_
          cases hfi : f i with
          | none => simp
          | some j₀ =>
            simp only [Option.bind_some, Option.some.injEq]
            rw [Finset.prod_eq_single j₀ (fun j _ hj => if_neg fun h => hj h.2.symm)
              (fun h => absurd (Finset.mem_univ _) h)]
            simp
      _ = ∏ j, ∏ i, if g j = some k ∧ f i = some j then x i else 1 := Finset.prod_comm
      _ = ∏ j with g j = some k, ∏ i with f i = some j, x i := by
          rw [Finset.prod_filter]
          refine Finset.prod_congr rfl fun j _ => ?_
          rw [Finset.prod_filter]
          split_ifs with h <;> simp [h]

/-- The map of the functor of a commutative monoid induced by `ρ^i` is the projection onto the
entry of index `i`. -/
theorem monoidFunctor_map_rho (M : Type u) [CommMonoid M] (n : ℕ) (i : Fin n)
    (x : Fin n → M) (j : Fin 1) :
    (monoidFunctor M).map (FinPtd.rho.{u} n i) x j = x i := by
  change ∏ k with (if k = i then some (0 : Fin 1) else none) = some j, x k = x i
  obtain rfl : j = 0 := Subsingleton.elim _ _
  rw [Finset.prod_eq_single_of_mem i (by simp) (fun k hk hki => by simp [hki] at hk)]

/-- The map of the functor of a commutative monoid induced by the fold map out of
`{*, 1, 2}` is the multiplication of `M`. -/
theorem monoidFunctor_map_fold_two (M : Type u) [CommMonoid M] (x : Fin 2 → M) (j : Fin 1) :
    (monoidFunctor M).map (FinPtd.fold.{u} 2) x j = x 0 * x 1 := by
  change ∏ k with (some (0 : Fin 1)) = some j, x k = x 0 * x 1
  obtain rfl : j = 0 := Subsingleton.elim _ _
  simp [Fin.prod_univ_two]

/-- A functor `F` from pointed finite sets to sets such that the maps induced by the `ρ^i`
identify the value at `{*, 1, …, n}` with the `n`-th power of the value at `{*, 1}` gives a
symmetric monoidal infinity-category: the nerve of its category of elements. -/
theorem isSymmetricMonoidal_nerveMap_π (F : FinPtd.{u} ⥤ Type u)
    (hF : ∀ n : ℕ, Function.Bijective
      fun (a : F.obj (FinPtd.of n)) (i : Fin n) => F.map (FinPtd.rho n i) a) :
    IsSymmetricMonoidal (C := nerve F.Elements) (nerveMap (CategoryOfElements.π F)) where
  isCoCartesianFibration := isCoCartesianFibration_nerveMap_π F
  segal n := by
    have hiso := isIso_pi_lift_fibreElementsMap F (FinPtd.rho.{u} n) (hF n)
    exact ⟨fun i => fibreElementsMap F (FinPtd.rho n i),
      fun i => isAssociatedFunctor_fibreElementsMap F (FinPtd.rho n i),
      @isEquivalence_of_isIso _ _ _ hiso
        (@quasicategory_fibre _ _ _ (isCoCartesianFibration_nerveMap_π F).1 _)⟩

/-- A commutative monoid `M` gives a symmetric monoidal infinity-category: the nerve of the
category of elements of the functor `{*, 1, …, n} ↦ M^n`, over the nerve of the category of
pointed finite sets. -/
theorem isSymmetricMonoidal_monoid (M : Type u) [CommMonoid M] :
    IsSymmetricMonoidal (C := nerve (monoidFunctor M).Elements)
      (nerveMap (CategoryOfElements.π (monoidFunctor M))) := by
  refine isSymmetricMonoidal_nerveMap_π _ fun n =>
    ⟨fun x y h => ?_, fun y => ⟨fun i => y i 0, ?_⟩⟩
  · funext i
    exact (monoidFunctor_map_rho M n i x 0).symm.trans
      ((congrFun (congrFun h i) 0).trans (monoidFunctor_map_rho M n i y 0))
  · funext i j
    obtain rfl : j = 0 := Subsingleton.elim _ _
    exact monoidFunctor_map_rho M n i _ 0

/-- The simplices of the underlying infinity-category of the symmetric monoidal
infinity-category of a commutative monoid `M`, in every dimension, are the elements of `M`. -/
def underlyingMonoidEquiv (M : Type u) [CommMonoid M] (Δ : SimplexCategoryᵒᵖ) :
    ((underlying (C := nerve (monoidFunctor M).Elements)
      (nerveMap (CategoryOfElements.π (monoidFunctor M))) : SSet.{u}).obj Δ) ≃ M :=
  (fibreElementsEquiv (monoidFunctor M) (FinPtd.of 1) Δ).trans (Equiv.funUnique (Fin 1) M)

/-- In the symmetric monoidal infinity-category of a commutative monoid `M`, the map from the
fibre over `{*, 1, 2}` to the underlying infinity-category induced by the multiplication of
`M` is a functor associated to the fold edge: the tensor product is the multiplication. -/
theorem isAssociatedFunctor_fold_monoid (M : Type u) [CommMonoid M] :
    IsAssociatedFunctor (X := nerve (monoidFunctor M).Elements)
      (nerveMap (CategoryOfElements.π (monoidFunctor M))) (NFin.fold 2)
      (fibreElementsMap (monoidFunctor M) (FinPtd.fold 2)) :=
  isAssociatedFunctor_fibreElementsMap (monoidFunctor M) (FinPtd.fold 2)

/-- The functor associated to the fold edge in the symmetric monoidal infinity-category of a
commutative monoid sends the simplex attached to the pair `x` to the simplex attached to the
product `x 0 * x 1`. -/
theorem underlyingMonoidEquiv_fold (M : Type u) [CommMonoid M] (Δ : SimplexCategoryᵒᵖ)
    (x : Fin 2 → M) :
    underlyingMonoidEquiv M Δ ((fibreElementsMap (monoidFunctor M) (FinPtd.fold 2)).app Δ
      ((fibreElementsEquiv (monoidFunctor M) (FinPtd.of 2) Δ).symm x)) = x 0 * x 1 := by
  refine (congrArg (underlyingMonoidEquiv M Δ)
    (fibreElementsMap_app_symm (monoidFunctor M) (FinPtd.fold 2) Δ x)).trans ?_
  refine (congrArg (Equiv.funUnique (Fin 1) M) (Equiv.apply_symm_apply
    (fibreElementsEquiv (monoidFunctor M) (FinPtd.of 1) Δ) _)).trans ?_
  exact monoidFunctor_map_fold_two M x 0

/-! ### The symmetric monoidal infinity-category of truth values -/

/-- The truth values, ordered by implication and with disjunction as tensor product, form a
symmetric monoidal infinity-category: the nerve of the category of finite families of
propositions, over the nerve of the category of pointed finite sets. -/
theorem isSymmetricMonoidal_truthValues : IsSymmetricMonoidal PropFam.proj.{u} :=
  inferInstance

/-- The objects of the underlying infinity-category of the symmetric monoidal
infinity-category of truth values are the truth values. -/
theorem bijective_val : Function.Bijective PropFam.val.{u} := by
  refine ⟨fun c c' h => PropFam.vertex_ext (iff_of_eq h), fun P => ?_⟩
  refine ⟨(PropFam.lift (X := Δ[0]) (fun _ => P) (fun _ h => h)).app _
    (stdSimplex.obj₀Equiv.symm 0), propext ?_⟩
  exact PropFam.val_lift_app (X := Δ[0]) (fun _ => P) (fun _ h => h) _

/-- The object of the fibre over `{*, 1, …, n}` of the symmetric monoidal infinity-category
of truth values given by a family of `n` propositions. -/
noncomputable def familyVertex {n : ℕ} (p : Fin n → Prop) :
    (fibre PropFam.proj.{u} (NFin.pt n) : SSet.{u}) _⦋0⦌ :=
  (PropFam.fibreIso n).hom.app _ (nerveEquiv.symm ⟨p⟩)

/-- The object given by a family of propositions is that family, as a vertex of the nerve of
the category of finite families of propositions. -/
theorem familyVertex_val {n : ℕ} (p : Fin n → Prop) :
    (familyVertex.{u} p).1 = nerveEquiv.symm (PropFam.of p) :=
  rfl

/-- The truth value of the object given by a family of one proposition is that
proposition. -/
theorem val_familyVertex (p : Fin 1 → Prop) : PropFam.val (familyVertex.{u} p) ↔ p 0 := by
  change (∃ a : Fin 1, p a) ↔ p 0
  refine ⟨fun ⟨a, h⟩ => ?_, fun h => ⟨0, h⟩⟩
  obtain rfl : a = 0 := Subsingleton.elim _ _
  exact h

/-- In the symmetric monoidal infinity-category of truth values, pushforward of families along
a pointed map is a functor associated to the edge of that map. -/
theorem isAssociatedFunctor_pushMap_truthValues {m k : ℕ} (α : FinPtd.of.{u} m ⟶ FinPtd.of k) :
    IsAssociatedFunctor PropFam.proj.{u} (nerve.edgeMk α) (PropFam.pushMap α) :=
  PropFam.isAssociatedFunctor_pushMap α

/-- Pushforward along a pointed map `α` sends the object given by a family `p` to the object
given by the family whose member at `b` is the disjunction of the `p a` with `α a = b`. -/
theorem pushMap_app_familyVertex {m k : ℕ} (α : Fin m → Option (Fin k)) (p : Fin m → Prop) :
    (PropFam.pushMap.{u} α).app _ (familyVertex p) =
      familyVertex fun b => ∃ a, α a = some b ∧ p a := by
  have h : (PropFam.fibreIso.{u} m).hom ≫ PropFam.pushMap α =
      nerveMap (PropFam.pushFunctor α) ≫ (PropFam.fibreIso k).hom :=
    Iso.hom_inv_id_assoc _ _
  exact congrArg (fun φ => φ.app (op ⦋0⦌) (nerveEquiv.symm (⟨p⟩ : PropFam.Fibre.{u} m))) h

/-- The tensor product of the symmetric monoidal infinity-category of truth values is the
disjunction: the functor associated to the edge that sends the points `1` and `2` to `1`
sends the object given by a pair of propositions to their disjunction. -/
theorem val_pushMap_fold (p : Fin 2 → Prop) :
    PropFam.val ((PropFam.pushMap.{u} (m := 2) (k := 1) (FinPtd.fold.{u} 2)).app _
      (familyVertex p)) ↔ p 0 ∨ p 1 := by
  rw [pushMap_app_familyVertex, val_familyVertex]
  constructor
  · rintro ⟨a, -, ha⟩
    fin_cases a
    · exact Or.inl ha
    · exact Or.inr ha
  · rintro (h | h)
    · exact ⟨0, rfl, h⟩
    · exact ⟨1, rfl, h⟩

/-- The unit object of the symmetric monoidal infinity-category of truth values is the false
proposition: the functor associated to the edge from `{*}` to `{*, 1}` sends the only object of
the fibre over `{*}` to it. -/
theorem not_val_pushMap_zero (p : Fin 0 → Prop) :
    ¬ PropFam.val ((PropFam.pushMap.{u} (m := 0) (k := 1) (FinPtd.fold.{u} 0)).app _
      (familyVertex p)) := by
  rw [pushMap_app_familyVertex, val_familyVertex]
  rintro ⟨a, -⟩
  exact a.elim0

/-- The functor from the category of finite families of propositions to itself that replaces
every member of a family by the proposition `P`.  It commutes with the functors to pointed
finite sets. -/
def constFamily (P : Prop) : PropFam.{u} ⥤ PropFam.{u} where
  obj X := PropFam.of fun _ : Fin X.card => P
  map f := ⟨f.1, fun _ _ _ h => h⟩

/-- The nerve of the functor replacing every member of a family by a fixed proposition is a map
over the nerve of pointed finite sets. -/
theorem nerveMap_constFamily_comp_proj (P : Prop) :
    nerveMap (constFamily.{u} P) ≫ PropFam.proj = PropFam.proj :=
  rfl

/-- The functor replacing every member of a family by the false proposition, the unit of the
disjunction, is a symmetric monoidal functor from the truth values to themselves. -/
theorem isSymMonFunctor_nerveMap_constFamily_false :
    IsSymMonFunctor PropFam.proj.{u} PropFam.proj (nerveMap (constFamily False)) := by
  refine ⟨rfl, fun e he => ?_⟩
  obtain ⟨X, Y, f, rfl⟩ := ComposableArrows.mk₁_surjective e
  rw [nerveMap_app_mk₁, PropFam.isCoCartesianEdge_iff]
  exact fun b => ⟨fun h => h.elim, fun ⟨_, _, h⟩ => h⟩

/-- The functor replacing every member of a family by the true proposition is a map over the
nerve of pointed finite sets that is not a symmetric monoidal functor: it does not preserve
the unit, the false proposition. -/
theorem not_isSymMonFunctor_nerveMap_constFamily_true :
    ¬ IsSymMonFunctor PropFam.proj.{u} PropFam.proj (nerveMap (constFamily True)) := by
  intro h
  have he := h.2 _ (PropFam.isCoCartesianEdge_toPush.{u} (m := 0) (k := 1) (fun a => a.elim0)
    fun a => a.elim0)
  rw [nerveMap_app_mk₁, PropFam.isCoCartesianEdge_iff] at he
  obtain ⟨a, -⟩ := (he (0 : Fin 1)).1 trivial
  exact a.elim0

/-- The symmetric monoidal functor replacing every member of a family by the false proposition
is a vertex of the simplicial set of symmetric monoidal functors from the truth values to
themselves; the map replacing every member by the true proposition is not. -/
theorem homVertexEquiv_nerveMap_constFamily_mem_funTensor_iff (P : Prop) :
    homVertexEquiv _ _ (nerveMap (constFamily.{u} P)) ∈
      (FunTensor PropFam.proj.{u} PropFam.proj).obj (op ⦋0⦌) ↔ ¬ P := by
  rw [vertex_mem_funTensor_iff]
  by_cases hP : P
  · obtain rfl : P = True := eq_true hP
    exact iff_of_false not_isSymMonFunctor_nerveMap_constFamily_true (not_not.2 trivial)
  · obtain rfl : P = False := eq_false hP
    exact iff_of_true isSymMonFunctor_nerveMap_constFamily_false not_false

/-! ### Homomorphisms of commutative monoids as symmetric monoidal functors -/

section MonoidHom

variable {M N : Type u} [CommMonoid M] [CommMonoid N]

/-- The natural transformation between the functors of two commutative monoids given by a
homomorphism of monoids `f`: it applies `f` to every entry. -/
def monoidFunctorMap (f : M →* N) : monoidFunctor M ⟶ monoidFunctor N where
  app n := ↾fun x i => f (x i)
  naturality m n g := by
    ext x
    funext j
    change f (∏ i with g i = some j, x i) = ∏ i with g i = some j, f (x i)
    exact map_prod f _ _

/-- A homomorphism of commutative monoids gives a symmetric monoidal functor between their
symmetric monoidal infinity-categories. -/
theorem isSymMonFunctor_monoidHom (f : M →* N) :
    IsSymMonFunctor (C := nerve (monoidFunctor M).Elements)
      (D := nerve (monoidFunctor N).Elements) (nerveMap (CategoryOfElements.π (monoidFunctor M)))
      (nerveMap (CategoryOfElements.π (monoidFunctor N)))
      (nerveMap (CategoryOfElements.map (monoidFunctorMap f))) :=
  ⟨rfl, fun _ _ => isCoCartesianEdge_nerveMap_π _ _⟩

/-- The symmetric monoidal functor of a homomorphism `f` of commutative monoids sends the
object given by a tuple of elements to the object given by the tuple of their images. -/
theorem nerveMap_monoidFunctorMap_app (f : M →* N) (n : ℕ) (x : Fin n → M) :
    (nerveMap (CategoryOfElements.map (monoidFunctorMap f))).app (op ⦋0⦌)
      (nerveEquiv.symm ((monoidFunctor M).elementsMk (FinPtd.of n) x)) =
      nerveEquiv.symm ((monoidFunctor N).elementsMk (FinPtd.of n) fun i => f (x i)) :=
  rfl

end MonoidHom

/-! ### Segal's condition for functors from pointed finite sets to sets -/

/-- Segal's condition.  For a functor `F` from pointed finite sets to sets, the nerve of the
category of elements of `F` is a symmetric monoidal infinity-category over the nerve of
pointed finite sets exactly when, for every `n`, the maps induced by the `ρ^i` identify the
value of `F` at `{*, 1, …, n}` with the `n`-th power of its value at `{*, 1}`. -/
theorem isSymmetricMonoidal_nerveMap_π_iff (F : FinPtd.{u} ⥤ Type u) :
    IsSymmetricMonoidal (C := nerve F.Elements) (nerveMap (CategoryOfElements.π F)) ↔
      ∀ n : ℕ, Function.Bijective
        fun (a : F.obj (FinPtd.of n)) (i : Fin n) => F.map (FinPtd.rho n i) a :=
  ⟨fun h n => by
    obtain ⟨G, hG, hE⟩ := h.segal n
    exact bijective_of_isEquivalence_pi_lift F (FinPtd.rho.{u} n) G hG hE,
   isSymmetricMonoidal_nerveMap_π F⟩

/-- The nerve of the category of elements of the constant functor at a set with two elements
is a coCartesian fibration over the nerve of pointed finite sets, but not a symmetric monoidal
infinity-category: the value of the functor at `{*}` has two elements, and the empty power of
its value at `{*, 1}` has one. -/
theorem isCoCartesianFibration_and_not_isSymmetricMonoidal_const :
    IsCoCartesianFibration
        (X := nerve ((Functor.const FinPtd.{u}).obj (ULift.{u} Bool)).Elements)
        (nerveMap (CategoryOfElements.π _)) ∧
      ¬ IsSymmetricMonoidal
        (C := nerve ((Functor.const FinPtd.{u}).obj (ULift.{u} Bool)).Elements)
        (nerveMap (CategoryOfElements.π _)) := by
  refine ⟨isCoCartesianFibration_nerveMap_π _, fun h => ?_⟩
  have h0 := ((isSymmetricMonoidal_nerveMap_π_iff _).1 h 0).1
  exact absurd (congrArg ULift.down (@h0 ⟨true⟩ ⟨false⟩ (funext fun i => i.elim0))) (by simp)

/-- The functor from pointed finite sets to sets that sends `{*, 1, …, n}` to the set of
pointed maps from `{*, 1}` to it. -/
def pointsFunctor : FinPtd.{u} ⥤ Type u :=
  coyoneda.obj (op (FinPtd.of.{u} 1)) ⋙ uliftFunctor.{u, 0}

/-- The nerve of the category of elements of the functor of pointed maps out of `{*, 1}` is
a coCartesian fibration over the nerve of pointed finite sets, but not a symmetric monoidal
infinity-category: the value of the functor at `{*, 1, 2}` has three elements, and the square
of its value at `{*, 1}` has four. -/
theorem isCoCartesianFibration_and_not_isSymmetricMonoidal_points :
    IsCoCartesianFibration (X := nerve pointsFunctor.{u}.Elements)
        (nerveMap (CategoryOfElements.π _)) ∧
      ¬ IsSymmetricMonoidal (C := nerve pointsFunctor.{u}.Elements)
        (nerveMap (CategoryOfElements.π _)) := by
  refine ⟨isCoCartesianFibration_nerveMap_π _, fun h => ?_⟩
  have h2 := (isSymmetricMonoidal_nerveMap_π_iff _).1 h 2
  have e1 : pointsFunctor.{u}.obj (FinPtd.of 2) ≃ (Fin 1 → Option (Fin 2)) := Equiv.ulift
  have e2 : (Fin 2 → pointsFunctor.{u}.obj (FinPtd.of 1)) ≃ (Fin 2 → Fin 1 → Option (Fin 1)) :=
    Equiv.piCongrRight fun _ => Equiv.ulift
  have hc := Fintype.card_congr ((e1.symm.trans (Equiv.ofBijective _ h2)).trans e2)
  simp at hc

/-! ### The underlying infinity-category of truth values -/

/-- The functor from families of one proposition to the ordered set of propositions taking the
member of a family. -/
def fibreOneToProp : PropFam.Fibre.{0} 1 ⥤ Prop where
  obj p := p.mem 0
  map f := homOfLE (f.down 0)

/-- The functor from the ordered set of propositions to families of one proposition. -/
def propToFibreOne : Prop ⥤ PropFam.Fibre.{0} 1 where
  obj P := ⟨fun _ => P⟩
  map f := ⟨fun _ => leOfHom f⟩

/-- Taking the member of a family of one proposition and then the family of that member gives
the family back. -/
theorem fibreOneToProp_comp_propToFibreOne :
    fibreOneToProp ⋙ propToFibreOne = 𝟭 (PropFam.Fibre.{0} 1) :=
  CategoryTheory.Functor.ext
    (fun p => PropFam.Fibre.ext (funext fun a => by rw [Subsingleton.elim a 0]; rfl))
    (fun _ _ _ => Subsingleton.elim _ _)

/-- The member of the family of one proposition given by `P` is `P`. -/
theorem propToFibreOne_comp_fibreOneToProp : propToFibreOne ⋙ fibreOneToProp = 𝟭 Prop :=
  CategoryTheory.Functor.ext (fun _ => rfl) (fun _ _ _ => Subsingleton.elim _ _)

/-- The underlying infinity-category of the symmetric monoidal infinity-category of truth
values is the nerve of the ordered set of propositions, an object corresponding to its truth
value. -/
theorem exists_underlying_truthValues_iso :
    ∃ e : (underlying PropFam.proj.{0} : SSet.{0}) ≅ nerve Prop,
      ∀ x, nerveEquiv (e.hom.app (op ⦋0⦌) x) ↔ PropFam.val x := by
  let e' : nerve (PropFam.Fibre.{0} 1) ≅ nerve Prop :=
    { hom := nerveMap fibreOneToProp
      inv := nerveMap propToFibreOne
      hom_inv_id := congrArg nerveMap fibreOneToProp_comp_propToFibreOne
      inv_hom_id := congrArg nerveMap propToFibreOne_comp_fibreOneToProp }
  refine ⟨(PropFam.fibreIso.{0} 1).symm ≪≫ e', fun x => ?_⟩
  obtain ⟨y, rfl⟩ : ∃ y, (PropFam.fibreIso.{0} 1).hom.app (op ⦋0⦌) y = x :=
    ⟨(PropFam.fibreIso.{0} 1).inv.app (op ⦋0⦌) x,
      congrArg (fun φ => φ.app (op ⦋0⦌) x) (PropFam.fibreIso.{0} 1).inv_hom_id⟩
  obtain ⟨p, rfl⟩ := nerveEquiv.symm.surjective y
  have h₁ : ((PropFam.fibreIso.{0} 1).symm ≪≫ e').hom.app (op ⦋0⦌)
      ((PropFam.fibreIso.{0} 1).hom.app (op ⦋0⦌) (nerveEquiv.symm p)) =
      (nerveMap fibreOneToProp).app (op ⦋0⦌) (nerveEquiv.symm p) :=
    congrArg (fun φ => φ.app (op ⦋0⦌) (nerveEquiv.symm p))
      (Iso.hom_inv_id_assoc (PropFam.fibreIso.{0} 1) e'.hom)
  rw [h₁]
  exact (val_familyVertex.{0} p.mem).symm

/-! ### A real example whose Segal maps are not isomorphisms -/

section Thick

/-- A real example whose Segal maps are equivalences and not isomorphisms: the product of
`N(Fin_*)` with the nerve of the category with objects the elements of a nonempty type `A` and
exactly one morphism between any two objects is a symmetric monoidal infinity-category.  Its
underlying infinity-category is equivalent to a point and has the elements of `A` as
objects. -/
theorem isSymmetricMonoidal_fst_nerve_codiscrete (A : Type u) [Nonempty A] :
    IsSymmetricMonoidal (fst NFin.{u} (nerve (Codiscrete A))) := by
  have := HigherCat.kanComplex_nerve_codiscrete A
  exact isSymmetricMonoidal_fst _ fun _ => ThickPoint.isEquivalence_pi_lift_id _ A

/-- For the product of `N(Fin_*)` with the nerve of the category with objects the elements of
`A` and exactly one morphism between any two objects, where `A` has two elements, the Segal
map over `{*}` is an equivalence and not an isomorphism: its source has the elements of `A` as
objects, and its target, a product of no factors, is a point. -/
theorem isEquivalence_segal_zero_and_not_isIso (A : Type u) [Nontrivial A]
    (F : Fin 0 → ((fibre (fst NFin.{u} (nerve (Codiscrete A))) (NFin.pt 0) : SSet.{u}) ⟶
      fibre (fst NFin.{u} (nerve (Codiscrete A))) (NFin.pt 1))) :
    IsEquivalence (Pi.lift F) ∧ ¬ IsIso (Pi.lift F) := by
  refine ⟨?_, fun hiso => ThickPoint.not_injective_pi_lift_of_isEmpty _ A _ _ F ?_⟩
  · obtain ⟨F', -, hF'⟩ := (isSymmetricMonoidal_fst_nerve_codiscrete A).segal 0
    rwa [show F = F' from funext fun c => c.elim0]
  · have : IsIso ((Pi.lift F).app (op ⦋0⦌)) := inferInstance
    exact ((isIso_iff_bijective _).1 this).injective

/-- In the product of `N(Fin_*)` with the nerve of the category with objects the elements of
`A` and exactly one morphism between any two objects, where `A` has two elements, coCartesian
lifts are not unique: every edge of `N(Fin_*)` has two different coCartesian lifts with the
same source. -/
theorem exists_ne_isCoCartesianEdge_fst_nerve_codiscrete (A : Type u) [Nontrivial A]
    (f : NFin.{u} _⦋1⦌) :
    ∃ e e' : (NFin.{u} ⊗ nerve (Codiscrete A) : SSet.{u}) _⦋1⦌, e ≠ e' ∧
      (NFin.{u} ⊗ nerve (Codiscrete A)).δ 1 e = (NFin.{u} ⊗ nerve (Codiscrete A)).δ 1 e' ∧
      (fst NFin.{u} (nerve (Codiscrete A))).app _ e = f ∧
      (fst NFin.{u} (nerve (Codiscrete A))).app _ e' = f ∧
      IsCoCartesianEdge (fst NFin.{u} (nerve (Codiscrete A))) e ∧
      IsCoCartesianEdge (fst NFin.{u} (nerve (Codiscrete A))) e' :=
  ThickPoint.exists_ne_isCoCartesianEdge_fst _ A f

end Thick

end SymmetricMonoidalSanity

end InfinityCat
