import Canon.AlgebraicTopology.Quasicategory.Comma.Sanity
import Canon.CategoryTheory.InfinityTwo.Basic
import Canon.CategoryTheory.InfinityTwo.Basic.Widening.CheckInvertiblePoints
import Canon.CategoryTheory.InfinityTwo.UnderlyingOneCat
import Canon.InfinityCat.ClassifyingDiagram
import Canon.InfinityCat.Equivalence
import Canon.Lemmas.InfinityCat.InvertibleEdge
import Canon.Lemmas.InfinityTwo.MonoidChainNerve
import Mathlib.AlgebraicTopology.SimplicialSet.PiZero

/-!
# Tests for invertible edges and cores

Invertible edges of a simplicial set (`SSet.IsInvertibleEdge`) are computed in nerves of
categories, where they are the isomorphisms, and compared in a quasicategory with the
isomorphisms of the homotopy category and with the edges having a left and a right inverse. The
subcomplex `SSet.isoSubcomplex` is computed
on vertices and edges; the core of the nerve of a groupoid is everything and that of the
walking arrow is not.

Two vertices are `SSet.VertexIso` when they are isomorphic in the homotopy category: in the
nerve of a category this is isomorphism of objects, the ends of an invertible edge are so
related, and the two vertices of the walking arrow are not.

The invertible edges give the underlying `(∞,1)`-category of an `(∞,2)`-category: the functor
`SimplicialObject.underlyingOneCatFunctor` keeps in every level exactly the simplices all of
whose edges are invertible, in an `(∞,2)`-category these levels are the cores of the levels, and
every map from a simplicial object of Kan complexes factors exactly once through it, which is the
universal property of the right adjoint of the inclusion of `(∞,1)`-categories. Simplicial
objects of Kan complexes are left unchanged, and in the example of the natural numbers the edge
`1 ≤ 2` of the level `1` is lost while both of its ends are kept.

The remaining tests use the strings of composable 1-morphisms of the 2-category with one object
given by a partially ordered commutative monoid `M` (`HigherCat.monoidChainNerve M`): its
1-morphisms are the elements of `M`, composed by multiplication, with a 2-morphism `a ⟶ b` when
`a ≤ b`. Its invertible points, and the vertices of `SimplicialObject.invertibleOneMorphisms`,
are the units of `M`; it is an `(∞,2)`-category (`SimplicialObject.IsInfinityTwoCategory`)
exactly when `1` is the only unit. So the natural numbers under multiplication give an
`(∞,2)`-category whose quasicategory of 1-morphisms is not a Kan complex, and the integers under
addition do not give one. In an `(∞,2)`-category every invertible 1-morphism is `VertexIso` to an
identity, composable 1-morphisms have a composite, and the object of objects is a Kan complex.
For every simplicial object, invertibility of a point of the level `1` depends only on its class
under `VertexIso`, so on its connected component when the level is a Kan complex; an invertible
point has an inverse going from its target to its source, up to `VertexIso` in the level `0`;
and a point with an inverse on the nose is invertible.
-/

namespace SSet.Sanity

open CategoryTheory Simplicial Opposite HigherCat MonoidalCategory CartesianMonoidalCategory
  SimplicialCategory

universe v u

/-! ### Invertible edges -/

/-- A degenerate edge is invertible. -/
theorem isInvertibleEdge_σ (X : SSet.{u}) (x : X _⦋0⦌) : X.IsInvertibleEdge (X.σ 0 x) :=
  ⟨(Edge.InvStruct.invStructId x).ofEq rfl⟩

/-- The source of the degenerate edge at a vertex `x` is `x`. -/
theorem δ_one_σ_zero (X : SSet.{u}) (x : X _⦋0⦌) : X.δ 1 (X.σ 0 x) = x :=
  SSet.δ_comp_σ_succ_apply (0 : Fin 1) x

/-- In the nerve of a category the edge of a morphism `f` is invertible exactly when `f` is an
isomorphism. -/
theorem isInvertibleEdge_nerve_iff {C : Type u} [Category.{v} C] {x y : C} (f : x ⟶ y) :
    (nerve C).IsInvertibleEdge (nerve.edgeMk f).edge ↔ IsIso f := by
  constructor
  · rintro ⟨I⟩
    let I' : Edge.InvStruct (nerve.edgeMk f) := I.ofEq rfl
    have h1 := nerve.homEquiv_comp I'.homInvId
    have h2 := nerve.homEquiv_comp I'.invHomId
    rw [nerve.homEquiv_edgeMk, nerve.homEquiv_id] at h1 h2
    exact ⟨nerve.homEquiv I'.inv, h1, h2⟩
  · intro hf
    obtain ⟨c1⟩ := (nerve.nonempty_compStruct_iff f (inv f) (𝟙 x)).2 (IsIso.hom_inv_id f)
    obtain ⟨c2⟩ := (nerve.nonempty_compStruct_iff (inv f) f (𝟙 y)).2 (IsIso.inv_hom_id f)
    rw [nerve.edgeMk_id] at c1 c2
    exact ⟨(⟨nerve.edgeMk (inv f), c1, c2⟩ : Edge.InvStruct (nerve.edgeMk f)).ofEq rfl⟩

open Truncated in
/-- In a quasicategory an edge is invertible exactly when it has a left inverse and a right
inverse, possibly different. -/
theorem isInvertibleEdge_iff_left_right_inverse {E : SSet.{u}} [Quasicategory E] {x y : E _⦋0⦌}
    (e : Edge x y) :
    E.IsInvertibleEdge e.edge ↔ ∃ g h : Edge y x,
      Nonempty (Edge.CompStruct e g (Edge.id x)) ∧ Nonempty (Edge.CompStruct h e (Edge.id y)) :=
  ⟨fun hI => by
    obtain ⟨e, rfl, rfl⟩ := e
    obtain ⟨I⟩ := hI
    exact ⟨I.inv, I.inv, ⟨I.homInvId⟩, ⟨I.invHomId⟩⟩,
    fun ⟨_, _, ⟨s⟩, ⟨t⟩⟩ => isInvertibleEdge_of_left_right e s t⟩

open Truncated in
/-- In a quasicategory an edge is invertible exactly when it becomes an isomorphism in the
homotopy category. -/
theorem isInvertibleEdge_iff_isIso_homotopyCategory {E : SSet.{u}} [Quasicategory E]
    {x y : E _⦋0⦌} (e : Edge x y) :
    E.IsInvertibleEdge e.edge ↔ IsIso (HomotopyCategory.homMk e.toTruncated) :=
  isInvertibleEdge_iff_isIso_homMk e

/-- In a quasicategory the invertible edges are those of `InfinityCat.IsInvertibleEdge`, which
asks for a right and a left inverse. -/
theorem isInvertibleEdge_iff_infinityCat {E : SSet.{u}} [Quasicategory E] {x y : E _⦋0⦌}
    (e : Edge x y) : E.IsInvertibleEdge e.edge ↔ InfinityCat.IsInvertibleEdge e :=
  isInvertibleEdge_iff_left_right_inverse e

/-- Every edge of the nerve of a category is the edge of a morphism. -/
theorem exists_edgeMk_eq {C : Type u} [Category.{v} C] (τ : (nerve C) _⦋1⦌) :
    ∃ (x y : C) (f : x ⟶ y), (nerve.edgeMk f).edge = τ := by
  obtain ⟨f, hf⟩ := nerve.edgeMk_surjective
    (x := nerveEquiv ((nerve C).δ 1 τ)) (y := nerveEquiv ((nerve C).δ 0 τ))
    (Edge.mk τ (nerveEquiv.symm_apply_apply _).symm (nerveEquiv.symm_apply_apply _).symm)
  exact ⟨_, _, f, congrArg Edge.edge hf⟩

/-- The edge `0 ⟶ 1` of the nerve of the walking arrow is not invertible. -/
theorem not_isInvertibleEdge_walkingArrow :
    ¬ (nerve (Fin 2)).IsInvertibleEdge
      (nerve.edgeMk (homOfLE (Fin.zero_le 1) : (0 : Fin 2) ⟶ 1)).edge := by
  rw [isInvertibleEdge_nerve_iff]
  intro h
  exact absurd (leOfHom (inv (homOfLE (Fin.zero_le 1) : (0 : Fin 2) ⟶ 1))) (by decide)

/-- Every edge of the nerve of a groupoid is invertible. -/
theorem isInvertibleEdge_nerve_of_groupoid {G : Type u} [Groupoid.{v} G] (τ : (nerve G) _⦋1⦌) :
    (nerve G).IsInvertibleEdge τ := by
  obtain ⟨x, y, f, rfl⟩ := exists_edgeMk_eq τ
  exact (isInvertibleEdge_nerve_iff f).2 inferInstance

/-! ### The subcomplex of invertible edges -/

/-- A vertex lies in `X.isoSubcomplex P` exactly when it satisfies `P`. -/
theorem mem_isoSubcomplex_zero_iff (X : SSet.{u}) (P : X _⦋0⦌ → Prop) (x : X _⦋0⦌) :
    x ∈ (X.isoSubcomplex P).obj (op ⦋0⦌) ↔ P x := by
  have key : ∀ f : ⦋1⦌ ⟶ ⦋0⦌, X.map f.op x = X.σ 0 x := fun f => by
    rw [Subsingleton.elim f (SimplexCategory.σ 0)]
    rfl
  constructor
  · intro h
    have h1 := (h (SimplexCategory.σ 0)).1
    rwa [key, δ_one_σ_zero] at h1
  · intro h f
    rw [key]
    exact ⟨by rwa [δ_one_σ_zero], isInvertibleEdge_σ X x⟩

/-- The three maps `⦋1⦌ ⟶ ⦋1⦌`: the identity and the two constant maps. -/
theorem hom_one_one (f : ⦋1⦌ ⟶ ⦋1⦌) :
    f = 𝟙 _ ∨ f = SimplexCategory.σ 0 ≫ SimplexCategory.δ 1 ∨
      f = SimplexCategory.σ 0 ≫ SimplexCategory.δ 0 := by
  have h := f.toOrderHom.monotone (Fin.zero_le (1 : Fin 2))
  have key : ∀ g : ⦋1⦌ ⟶ ⦋1⦌, f.toOrderHom 0 = g.toOrderHom 0 →
      f.toOrderHom 1 = g.toOrderHom 1 → f = g := by
    intro g h0 h1
    ext i
    fin_cases i
    · exact congrArg Fin.val h0
    · exact congrArg Fin.val h1
  generalize ha : f.toOrderHom 0 = a at h
  generalize hb : f.toOrderHom 1 = b at h
  fin_cases a <;> fin_cases b
  · exact Or.inr (Or.inl (key _ ha hb))
  · exact Or.inl (key _ ha hb)
  · exact absurd h (by decide)
  · exact Or.inr (Or.inr (key _ ha hb))

/-- An edge lies in `X.isoSubcomplex P` exactly when it is invertible and both its ends satisfy
`P`. -/
theorem mem_isoSubcomplex_one_iff (X : SSet.{u}) (P : X _⦋0⦌ → Prop) (e : X _⦋1⦌) :
    e ∈ (X.isoSubcomplex P).obj (op ⦋1⦌) ↔
      P (X.δ 1 e) ∧ P (X.δ 0 e) ∧ X.IsInvertibleEdge e := by
  have k1 : X.map (SimplexCategory.σ 0 ≫ SimplexCategory.δ 1).op e = X.σ 0 (X.δ 1 e) := by
    rw [op_comp, Functor.map_comp_apply]
    rfl
  have k0 : X.map (SimplexCategory.σ 0 ≫ SimplexCategory.δ 0).op e = X.σ 0 (X.δ 0 e) := by
    rw [op_comp, Functor.map_comp_apply]
    rfl
  have kid : X.map (𝟙 ⦋1⦌).op e = e := by
    rw [op_id, Functor.map_id_apply]
  constructor
  · intro h
    have h1 := h (𝟙 _)
    have h2 := (h (SimplexCategory.σ 0 ≫ SimplexCategory.δ 0)).1
    rw [kid] at h1
    rw [k0, δ_one_σ_zero] at h2
    exact ⟨h1.1, h2, h1.2⟩
  · rintro ⟨h1, h2, h3⟩ f
    rcases hom_one_one f with rfl | rfl | rfl
    · rw [kid]
      exact ⟨h1, h3⟩
    · rw [k1]
      exact ⟨by rwa [δ_one_σ_zero], isInvertibleEdge_σ X _⟩
    · rw [k0]
      exact ⟨by rwa [δ_one_σ_zero], isInvertibleEdge_σ X _⟩

/-- The core of the nerve of a groupoid, its subcomplex of invertible edges with no condition
on the vertices, is the whole nerve. -/
theorem core_nerve_of_groupoid {G : Type u} [Groupoid.{v} G] :
    (nerve G).isoSubcomplex (fun _ => True) = ⊤ := by
  ext U σ
  simp only [Subfunctor.top_obj, Set.top_eq_univ, Set.mem_univ, iff_true]
  exact fun f => ⟨trivial, isInvertibleEdge_nerve_of_groupoid _⟩

/-- With a condition `P` on the vertices: in the nerve of a groupoid the subcomplex
`isoSubcomplex P` is the whole nerve exactly when every object satisfies `P`. -/
theorem isoSubcomplex_nerve_eq_top_iff {G : Type u} [Groupoid.{v} G]
    (P : (nerve G) _⦋0⦌ → Prop) : (nerve G).isoSubcomplex P = ⊤ ↔ ∀ x, P x := by
  constructor
  · intro h x
    refine (mem_isoSubcomplex_zero_iff _ P x).1 ?_
    rw [h]
    trivial
  · intro h
    ext U σ
    simp only [Subfunctor.top_obj, Set.top_eq_univ, Set.mem_univ, iff_true]
    exact fun f => ⟨h _, isInvertibleEdge_nerve_of_groupoid _⟩

/-- The core of the nerve of the walking arrow is not the whole nerve: it misses the edge
`0 ⟶ 1`. -/
theorem core_nerve_walkingArrow_ne_top :
    (nerve (Fin 2)).isoSubcomplex (fun _ => True) ≠ ⊤ := by
  intro h
  have h1 : (nerve.edgeMk (homOfLE (Fin.zero_le 1) : (0 : Fin 2) ⟶ 1)).edge ∈
      ((nerve (Fin 2)).isoSubcomplex fun _ => True).obj (op ⦋1⦌) := by
    rw [h]
    trivial
  exact not_isInvertibleEdge_walkingArrow ((mem_isoSubcomplex_one_iff _ _ _).1 h1).2.2

/-- On a quasicategory the core is `InfinityCat.core`. -/
theorem isoCore_eq_infinityCat_core (X : SSet.{u}) [X.Quasicategory] :
    X.isoCore = InfinityCat.core X :=
  Subfunctor.ext (funext fun _ => Set.ext fun _ => forall_congr' fun _ =>
    (and_iff_right trivial).trans
      (isInvertibleEdge_iff_infinityCat (Edge.mk' _)))

/-- The core is maximal: every map from a Kan complex lands in it, so it contains every Kan
subcomplex. -/
theorem range_subset_core {K X : SSet.{u}} [K.KanComplex] (g : K ⟶ X) {U : SimplexCategoryᵒᵖ}
    (σ : K.obj U) : g.app U σ ∈ (X.isoSubcomplex fun _ => True).obj U := by
  intro f
  obtain ⟨I⟩ := isInvertibleEdge_of_kanComplex K (K.map f.op σ)
  exact ⟨trivial, ⟨(I.map g).ofEq (NatTrans.naturality_apply g f.op σ)⟩⟩

/-! ### The underlying `(∞,1)`-category -/

/-- In the nerve of a partially ordered set an invertible edge is a loop. -/
theorem δ_eq_of_isInvertibleEdge_nerve {C : Type u} [PartialOrder C] (τ : (nerve C) _⦋1⦌)
    (h : (nerve C).IsInvertibleEdge τ) : (nerve C).δ 1 τ = (nerve C).δ 0 τ := by
  obtain ⟨x, y, f, rfl⟩ := exists_edgeMk_eq τ
  have hf : IsIso f := (isInvertibleEdge_nerve_iff f).1 h
  obtain rfl : x = y := le_antisymm (leOfHom f) (leOfHom (inv f))
  exact (nerve.edgeMk f).src_eq.trans (nerve.edgeMk f).tgt_eq.symm

/-! ### Vertices up to isomorphism in the homotopy category -/

/-- Every vertex is isomorphic to itself. -/
theorem vertexIso_refl (X : SSet.{u}) (a : X _⦋0⦌) : X.VertexIso a a :=
  ⟨Iso.refl _⟩

/-- `VertexIso` is symmetric. -/
theorem vertexIso_symm {X : SSet.{u}} {a b : X _⦋0⦌} (h : X.VertexIso a b) : X.VertexIso b a :=
  h.map Iso.symm

/-- `VertexIso` is transitive. -/
theorem vertexIso_trans {X : SSet.{u}} {a b c : X _⦋0⦌} (h : X.VertexIso a b)
    (h' : X.VertexIso b c) : X.VertexIso a c :=
  Nonempty.map2 Iso.trans h h'

/-- A map of simplicial sets preserves `VertexIso`. -/
theorem vertexIso_map {X Y : SSet.{u}} (f : X ⟶ Y) {a b : X _⦋0⦌} (h : X.VertexIso a b) :
    Y.VertexIso (f.app (op ⦋0⦌) a) (f.app (op ⦋0⦌) b) :=
  nonempty_hoIso_map f h

/-- In the nerve of a category, two vertices are `VertexIso` exactly when the objects are
isomorphic. -/
theorem vertexIso_nerve_iff {C : Type u} [SmallCategory C] (x y : C) :
    (nerve C).VertexIso (nerveEquiv.symm x) (nerveEquiv.symm y) ↔ Nonempty (x ≅ y) :=
  nonempty_hoIso_nerve_iff x y

/-- In the nerve of the walking arrow the two vertices are not `VertexIso`: the arrow `0 ⟶ 1`
gives a morphism of the homotopy category, not an isomorphism. -/
theorem not_vertexIso_walkingArrow :
    ¬ (nerve (Fin 2)).VertexIso (nerveEquiv.symm 0) (nerveEquiv.symm 1) := by
  rw [vertexIso_nerve_iff]
  rintro ⟨e⟩
  exact absurd (leOfHom e.inv) (by decide)

/-- The two ends of an invertible edge are `VertexIso`: the edge and its inverse give inverse
morphisms of the homotopy category. -/
theorem vertexIso_of_isInvertibleEdge (X : SSet.{u}) (e : X _⦋1⦌) (h : X.IsInvertibleEdge e) :
    X.VertexIso (X.δ 1 e) (X.δ 0 e) := by
  obtain ⟨I⟩ := h
  exact ⟨⟨Truncated.HomotopyCategory.homMk (Edge.mk e rfl rfl).toTruncated,
    Truncated.HomotopyCategory.homMk I.inv.toTruncated,
    (Truncated.HomotopyCategory.homMk_comp_homMk I.homInvId.toTruncated).trans
      (Truncated.HomotopyCategory.homMk_id _),
    (Truncated.HomotopyCategory.homMk_comp_homMk I.invHomId.toTruncated).trans
      (Truncated.HomotopyCategory.homMk_id _)⟩⟩

/-! ### Invertible points -/

/-- A vertex of the level `1` lies in `invertibleOneMorphisms` exactly when it is an invertible
point. -/
theorem mem_invertibleOneMorphisms_zero_iff (E : SimplicialObject SSet.{u})
    (α : (E _⦋1⦌) _⦋0⦌) :
    α ∈ E.invertibleOneMorphisms.obj (op ⦋0⦌) ↔ E.IsInvertiblePoint α :=
  mem_isoSubcomplex_zero_iff _ _ α

section MonoidChain

variable {M : Type u} [CommMonoid M] [PartialOrder M]

/-- In a level of the strings of a partially ordered monoid, two vertices are `VertexIso`
exactly when the strings are equal. -/
theorem vertexIso_monoidChainNerve_iff {n : ℕ} (c c' : MonoidChain M n) :
    ((monoidChainNerve M) _⦋n⦌).VertexIso (monoidChainNerve.vertex c)
      (monoidChainNerve.vertex c') ↔ c = c' :=
  monoidChainNerve.nonempty_hoIso_vertex_iff c c'

/-- In the 2-category with one object of a partially ordered commutative monoid, the invertible
1-morphisms are the units of the monoid. -/
theorem isInvertiblePoint_monoidChainNerve_iff (c : MonoidChain M 1) :
    (monoidChainNerve M).IsInvertiblePoint (monoidChainNerve.vertex c) ↔ IsUnit (c.1 0 1) := by
  constructor
  · rintro ⟨β, σ, τ, x, y, h1, -, h3, -, -, -⟩
    obtain ⟨m, rfl⟩ := monoidChainNerve.exists_vertex_eq σ
    obtain ⟨c₀, rfl⟩ := monoidChainNerve.exists_vertex_eq x
    rw [monoidChainNerve.δ_vertex, vertexIso_monoidChainNerve_iff] at h1
    rw [monoidChainNerve.δ_vertex, monoidChainNerve.σ_vertex, vertexIso_monoidChainNerve_iff] at h3
    have e1 : m.1 0 1 = c.1 0 1 := congrArg (fun d : MonoidChain M 1 => d.1 0 1) h1
    have e3 : m.1 0 2 = 1 :=
      (congrArg (fun d : MonoidChain M 1 => d.1 0 1) h3).trans (MonoidChain.ofList_one_entry 1)
    refine isUnit_iff_exists_inv.2 ⟨m.1 1 2, ?_⟩
    rw [← e1, m.2.2 0 1 2 (by decide) (by decide), e3]
  · intro h
    obtain ⟨b, hb⟩ := isUnit_iff_exists_inv.1 h
    have hb' : b * c.1 0 1 = 1 := (mul_comm _ _).trans hb
    obtain ⟨h1, h2, h3⟩ := MonoidChain.ofList_two_entries (c.1 0 1) b
    obtain ⟨k1, k2, k3⟩ := MonoidChain.ofList_two_entries b (c.1 0 1)
    refine ⟨monoidChainNerve.vertex (MonoidChain.ofList [b] 1),
      monoidChainNerve.vertex (MonoidChain.ofList [c.1 0 1, b] 2),
      monoidChainNerve.vertex (MonoidChain.ofList [b, c.1 0 1] 2),
      monoidChainNerve.vertex (MonoidChain.ofList [] 0),
      monoidChainNerve.vertex (MonoidChain.ofList [] 0), ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [monoidChainNerve.δ_vertex, vertexIso_monoidChainNerve_iff]
      exact MonoidChain.ext_one h1
    · rw [monoidChainNerve.δ_vertex, vertexIso_monoidChainNerve_iff]
      exact MonoidChain.ext_one (h2.trans (MonoidChain.ofList_one_entry b).symm)
    · rw [monoidChainNerve.δ_vertex, monoidChainNerve.σ_vertex, vertexIso_monoidChainNerve_iff]
      exact MonoidChain.ext_one ((h3.trans hb).trans (MonoidChain.ofList_one_entry 1).symm)
    · rw [monoidChainNerve.δ_vertex, vertexIso_monoidChainNerve_iff]
      exact MonoidChain.ext_one (k1.trans (MonoidChain.ofList_one_entry b).symm)
    · rw [monoidChainNerve.δ_vertex, vertexIso_monoidChainNerve_iff]
      exact MonoidChain.ext_one k2
    · rw [monoidChainNerve.δ_vertex, monoidChainNerve.σ_vertex, vertexIso_monoidChainNerve_iff]
      exact MonoidChain.ext_one ((k3.trans hb').trans (MonoidChain.ofList_one_entry 1).symm)

/-- The vertices of `invertibleOneMorphisms` for the strings of a partially ordered commutative
monoid are the units of the monoid. -/
theorem vertex_mem_invertibleOneMorphisms_iff (c : MonoidChain M 1) :
    monoidChainNerve.vertex c ∈ (monoidChainNerve M).invertibleOneMorphisms.obj (op ⦋0⦌) ↔
      IsUnit (c.1 0 1) :=
  (mem_invertibleOneMorphisms_zero_iff _ _).trans (isInvertiblePoint_monoidChainNerve_iff c)

end MonoidChain

/-- In the 2-category with one object of a partially ordered monoid that need not be commutative,
an invertible 1-morphism has an inverse on both sides: an element with a right inverse only is not
invertible. -/
theorem isUnit_of_isInvertiblePoint_monoidChainNerve {M : Type u} [Monoid M] [PartialOrder M]
    (c : MonoidChain M 1)
    (hc : (monoidChainNerve M).IsInvertiblePoint (monoidChainNerve.vertex c)) :
    IsUnit (c.1 0 1) := by
  obtain ⟨β, σ, τ, x, y, h1, h2, h3, h4, h5, h6⟩ := hc
  obtain ⟨b, rfl⟩ := monoidChainNerve.exists_vertex_eq β
  obtain ⟨m, rfl⟩ := monoidChainNerve.exists_vertex_eq σ
  obtain ⟨m', rfl⟩ := monoidChainNerve.exists_vertex_eq τ
  obtain ⟨x, rfl⟩ := monoidChainNerve.exists_vertex_eq x
  obtain ⟨y, rfl⟩ := monoidChainNerve.exists_vertex_eq y
  rw [monoidChainNerve.δ_vertex] at h1 h2 h3 h4 h5 h6
  rw [monoidChainNerve.σ_vertex] at h3 h6
  have key {d d' : MonoidChain M 1} (h : ((monoidChainNerve M) _⦋1⦌).VertexIso
      (monoidChainNerve.vertex d) (monoidChainNerve.vertex d')) : d.1 0 1 = d'.1 0 1 :=
    congrArg (fun d => d.1 0 1) ((monoidChainNerve.nonempty_hoIso_vertex_iff d d').1 h)
  have one := MonoidChain.ofList_one_entry (1 : M)
  exact ⟨⟨c.1 0 1, b.1 0 1,
    (congrArg₂ (· * ·) (key h1) (key h2)).symm.trans
      ((m.2.2 0 1 2 (by decide) (by decide)).trans ((key h3).trans one)),
    (congrArg₂ (· * ·) (key h4) (key h5)).symm.trans
      ((m'.2.2 0 1 2 (by decide) (by decide)).trans ((key h6).trans one))⟩, rfl⟩

section PreorderedMonoidChain

variable {M : Type u} [Monoid M] [Preorder M]

/-- In a level of the strings of a preordered monoid, two vertices are `VertexIso` as soon as
each string is below the other; the strings need not be equal. -/
theorem vertexIso_monoidChainNerve_of_le {n : ℕ} {c c' : MonoidChain M n} (h : c ≤ c')
    (h' : c' ≤ c) :
    ((monoidChainNerve M) _⦋n⦌).VertexIso (monoidChainNerve.vertex c)
      (monoidChainNerve.vertex c') :=
  (vertexIso_nerve_iff c c').2
    ⟨⟨homOfLE h, homOfLE h', Subsingleton.elim _ _, Subsingleton.elim _ _⟩⟩

/-- In the 2-category with one object of a preordered monoid, an inverse up to equivalence is
enough: if `a * b` and `b * a` are equivalent to `1` in the preorder, the string of `a` is a vertex
of `invertibleOneMorphisms`, the two composites being only `VertexIso` to the degenerate point
and in general not equal to it. -/
theorem vertex_mem_invertibleOneMorphisms_of_mul_equiv_one (a b : M)
    (h₁ : a * b ≤ 1) (h₁' : 1 ≤ a * b) (h₂ : b * a ≤ 1) (h₂' : 1 ≤ b * a) :
    monoidChainNerve.vertex (MonoidChain.ofList [a] 1) ∈
      (monoidChainNerve M).invertibleOneMorphisms.obj (op ⦋0⦌) := by
  rw [mem_invertibleOneMorphisms_zero_iff]
  obtain ⟨k1, k2, k3⟩ := MonoidChain.ofList_two_entries a b
  obtain ⟨l1, l2, l3⟩ := MonoidChain.ofList_two_entries b a
  have one_le : ∀ {c c' : MonoidChain M 1}, c.1 0 1 ≤ c'.1 0 1 → c ≤ c' := by
    intro c c' h i j
    by_cases hji : j ≤ i
    · exact (c.2.1 i j hji).le.trans (c'.2.1 i j hji).ge
    · rw [Fin.le_def, not_le] at hji
      obtain rfl : i = 0 := Fin.ext (show (i : ℕ) = 0 by omega)
      obtain rfl : j = 1 := Fin.ext (show (j : ℕ) = 1 by omega)
      exact h
  have eσ₂ : MonoidChain.face 2 (MonoidChain.ofList [a, b] 2) = MonoidChain.ofList [a] 1 :=
    MonoidChain.ext_one (k1.trans (MonoidChain.ofList_one_entry a).symm)
  have eσ₀ : MonoidChain.face 0 (MonoidChain.ofList [a, b] 2) = MonoidChain.ofList [b] 1 :=
    MonoidChain.ext_one (k2.trans (MonoidChain.ofList_one_entry b).symm)
  have eτ₂ : MonoidChain.face 2 (MonoidChain.ofList [b, a] 2) = MonoidChain.ofList [b] 1 :=
    MonoidChain.ext_one (l1.trans (MonoidChain.ofList_one_entry b).symm)
  have eτ₀ : MonoidChain.face 0 (MonoidChain.ofList [b, a] 2) = MonoidChain.ofList [a] 1 :=
    MonoidChain.ext_one (l2.trans (MonoidChain.ofList_one_entry a).symm)
  refine ⟨monoidChainNerve.vertex (MonoidChain.ofList [b] 1),
    monoidChainNerve.vertex (MonoidChain.ofList [a, b] 2),
    monoidChainNerve.vertex (MonoidChain.ofList [b, a] 2),
    monoidChainNerve.vertex (MonoidChain.ofList [] 0),
    monoidChainNerve.vertex (MonoidChain.ofList [] 0), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [monoidChainNerve.δ_vertex, eσ₂]
    exact vertexIso_refl _ _
  · rw [monoidChainNerve.δ_vertex, eσ₀]
    exact vertexIso_refl _ _
  · rw [monoidChainNerve.δ_vertex, monoidChainNerve.σ_vertex]
    exact vertexIso_monoidChainNerve_of_le
      (one_le ((k3.trans_le h₁).trans (MonoidChain.ofList_one_entry 1).ge))
      (one_le ((MonoidChain.ofList_one_entry 1).le.trans (h₁'.trans k3.ge)))
  · rw [monoidChainNerve.δ_vertex, eτ₂]
    exact vertexIso_refl _ _
  · rw [monoidChainNerve.δ_vertex, eτ₀]
    exact vertexIso_refl _ _
  · rw [monoidChainNerve.δ_vertex, monoidChainNerve.σ_vertex]
    exact vertexIso_monoidChainNerve_of_le
      (one_le ((l3.trans_le h₂).trans (MonoidChain.ofList_one_entry 1).ge))
      (one_le ((MonoidChain.ofList_one_entry 1).le.trans (h₂'.trans l3.ge)))

end PreorderedMonoidChain

/-- In the constant simplicial object at the nerve of a groupoid, a Segal space whose arrows are
all identities, every point is invertible and `invertibleOneMorphisms` is everything. -/
theorem invertibleOneMorphisms_const_nerve_of_groupoid {G : Type u} [Groupoid.{u} G] :
    SimplicialObject.invertibleOneMorphisms
      ((Functor.const SimplexCategoryᵒᵖ).obj (nerve G)) = ⊤ := by
  ext U σ
  simp only [Subfunctor.top_obj, Set.top_eq_univ, Set.mem_univ, iff_true]
  exact fun f => ⟨⟨_, _, _, _, _, vertexIso_refl _ _, vertexIso_refl _ _, vertexIso_refl _ _,
    vertexIso_refl _ _, vertexIso_refl _ _, vertexIso_refl _ _⟩,
    isInvertibleEdge_nerve_of_groupoid _⟩

/-- `invertibleOneMorphisms` keeps only invertible edges: for the integers under addition with
their order every 1-morphism is invertible, yet the 2-morphism `0 ≤ 1` between two of them is
not an edge of `invertibleOneMorphisms`. -/
theorem edge_not_mem_invertibleOneMorphisms_int
    (h : MonoidChain.ofList [Multiplicative.ofAdd (0 : ℤ)] 1 ≤
      MonoidChain.ofList [Multiplicative.ofAdd (1 : ℤ)] 1) :
    (nerve.edgeMk (homOfLE h)).edge ∉
      (monoidChainNerve (Multiplicative ℤ)).invertibleOneMorphisms.obj (op ⦋1⦌) := by
  intro hmem
  have hinv : (nerve (MonoidChain (Multiplicative ℤ) 1)).IsInvertibleEdge
      (nerve.edgeMk (homOfLE h)).edge := ((mem_isoSubcomplex_one_iff _ _ _).1 hmem).2.2
  rw [isInvertibleEdge_nerve_iff] at hinv
  have h10 := (MonoidChain.le_iff_one _ _).1 (leOfHom (inv (homOfLE h)))
  rw [MonoidChain.ofList_one_entry, MonoidChain.ofList_one_entry] at h10
  exact absurd h10 (by decide)

/-! ### Invertible points: invariance, and the inverse in the fibre -/

/-- Whether a point of the level `1` is invertible depends only on its class under `VertexIso`,
for every simplicial object: the faces of the two triangles are only asked to be `VertexIso` to
the point. A definition asking for a triangle whose face is equal to the point would not have
this property. -/
theorem isInvertiblePoint_iff_of_vertexIso {E : SimplicialObject SSet.{u}}
    {α α' : (E _⦋1⦌) _⦋0⦌} (h : (E _⦋1⦌).VertexIso α α') :
    E.IsInvertiblePoint α ↔ E.IsInvertiblePoint α' := by
  constructor
  · rintro ⟨β, σ, τ, x, y, h1, h2, h3, h4, h5, h6⟩
    exact ⟨β, σ, τ, x, y, vertexIso_trans h1 h, h2, h3, h4, vertexIso_trans h5 h, h6⟩
  · rintro ⟨β, σ, τ, x, y, h1, h2, h3, h4, h5, h6⟩
    exact ⟨β, σ, τ, x, y, vertexIso_trans h1 (vertexIso_symm h), h2, h3, h4,
      vertexIso_trans h5 (vertexIso_symm h), h6⟩

/-- The vertices of `invertibleOneMorphisms` are closed under `VertexIso` in the level `1`, for
every simplicial object. -/
theorem mem_invertibleOneMorphisms_iff_of_vertexIso {E : SimplicialObject SSet.{u}}
    {α α' : (E _⦋1⦌) _⦋0⦌} (h : (E _⦋1⦌).VertexIso α α') :
    α ∈ E.invertibleOneMorphisms.obj (op ⦋0⦌) ↔ α' ∈ E.invertibleOneMorphisms.obj (op ⦋0⦌) := by
  rw [mem_invertibleOneMorphisms_zero_iff, mem_invertibleOneMorphisms_zero_iff]
  exact isInvertiblePoint_iff_of_vertexIso h

/-- Two vertices of a Kan complex in the same connected component are `VertexIso`: every edge
of a Kan complex is invertible. -/
theorem vertexIso_of_π₀_mk_eq {X : SSet.{u}} [X.KanComplex] {a b : X _⦋0⦌}
    (h : π₀.mk a = π₀.mk b) : X.VertexIso a b := by
  rw [π₀.mk_eq_mk_iff] at h
  induction h with
  | rel a b hab =>
    obtain ⟨e⟩ := hab
    have := vertexIso_of_isInvertibleEdge X e.edge (isInvertibleEdge_of_kanComplex X e.edge)
    rwa [e.src_eq, e.tgt_eq] at this
  | refl a => exact vertexIso_refl X a
  | symm a b _ ih => exact vertexIso_symm ih
  | trans a b c _ _ ih₁ ih₂ => exact vertexIso_trans ih₁ ih₂

/-- Vertices that are `VertexIso` lie in the same connected component, in every simplicial set: a
morphism of the homotopy category is a composite of edges. -/
theorem π₀_mk_eq_of_vertexIso {X : SSet.{u}} {a b : X _⦋0⦌} (h : X.VertexIso a b) :
    π₀.mk a = π₀.mk b := by
  obtain ⟨i⟩ := h
  let F : ((truncation 2).obj X).HomotopyCategory ⥤ Discrete (π₀ X) :=
    Truncated.HomotopyCategory.lift (fun x => ⟨π₀.mk x⟩)
      (fun e => Discrete.eqToHom (π₀.sound (Edge.ofTruncated e)))
      (fun _ => Subsingleton.elim _ _) (fun _ => Subsingleton.elim _ _)
  exact Discrete.eq_of_hom (F.map i.hom)

/-- Whether a point of the level `1` is invertible depends only on the connected component of
the level `1` that contains it, when that level is a Kan complex, as the levels of a Segal
space are. -/
theorem mem_invertibleOneMorphisms_iff_of_π₀_mk_eq {E : SimplicialObject SSet.{u}}
    [(E _⦋1⦌).KanComplex] {α α' : (E _⦋1⦌) _⦋0⦌} (h : π₀.mk α = π₀.mk α') :
    α ∈ E.invertibleOneMorphisms.obj (op ⦋0⦌) ↔ α' ∈ E.invertibleOneMorphisms.obj (op ⦋0⦌) :=
  mem_invertibleOneMorphisms_iff_of_vertexIso (vertexIso_of_π₀_mk_eq h)

/-- When the level `1` is a Kan complex, as in a Segal space, `invertibleOneMorphisms` is the full
subspace on the invertible points: a simplex belongs to it exactly when all its vertices are
invertible. -/
theorem mem_invertibleOneMorphisms_iff_vertices {E : SimplicialObject SSet.{u}}
    [(E _⦋1⦌).KanComplex] {U : SimplexCategoryᵒᵖ} (σ : (E _⦋1⦌).obj U) :
    σ ∈ E.invertibleOneMorphisms.obj U ↔
      ∀ i : ⦋0⦌ ⟶ U.unop, E.IsInvertiblePoint ((E _⦋1⦌).map i.op σ) := by
  constructor
  · intro h i
    exact (mem_invertibleOneMorphisms_zero_iff E _).1 (E.invertibleOneMorphisms.map i.op h)
  · intro h f
    refine ⟨?_, isInvertibleEdge_of_kanComplex _ _⟩
    have := h (SimplexCategory.δ 1 ≫ f)
    rwa [op_comp, Functor.map_comp_apply] at this

/-- An invertible point `α` has an inverse `β` in the fibre over the ends of `α` exchanged, up to
`VertexIso` in the level `0`: the source of `β` is the target of `α`, the target of `β` is the
source of `α`, and `β` is invertible, by the same two triangles in the other order. -/
theorem exists_inverse_of_mem_invertibleOneMorphisms {E : SimplicialObject SSet.{u}}
    {α : (E _⦋1⦌) _⦋0⦌} (hα : α ∈ E.invertibleOneMorphisms.obj (op ⦋0⦌)) :
    ∃ β ∈ E.invertibleOneMorphisms.obj (op ⦋0⦌),
      (E _⦋0⦌).VertexIso ((E.δ 1).app (op ⦋0⦌) β) ((E.δ 0).app (op ⦋0⦌) α) ∧
      (E _⦋0⦌).VertexIso ((E.δ 0).app (op ⦋0⦌) β) ((E.δ 1).app (op ⦋0⦌) α) := by
  obtain ⟨β, σ, τ, x, y, h1, h2, h3, h4, h5, h6⟩ := (mem_invertibleOneMorphisms_zero_iff E α).1 hα
  refine ⟨β, (mem_invertibleOneMorphisms_zero_iff E β).2 ⟨α, τ, σ, y, x, h4, h5, h6, h1, h2, h3⟩,
    ?_, ?_⟩
  · -- the source of `β` is the source of the face `δ 0 σ`, the target of the face `δ 2 σ`
    have e : (E.δ 1).app (op ⦋0⦌) ((E.δ 0).app (op ⦋0⦌) σ) =
        (E.δ 0).app (op ⦋0⦌) ((E.δ 2).app (op ⦋0⦌) σ) :=
      (congrArg (fun f : E _⦋2⦌ ⟶ E _⦋0⦌ => f.app (op ⦋0⦌) σ)
        (E.δ_comp_δ (n := 0) (i := 0) (j := 1) (by decide))).symm
    have a := vertexIso_map (E.δ 1) (vertexIso_symm h2)
    have b := vertexIso_map (E.δ 0) h1
    rw [e] at a
    exact vertexIso_trans a b
  · -- the target of `β` and the source of `α` are both the vertex `x`
    have e₀ : (E.δ 0).app (op ⦋0⦌) ((E.δ 0).app (op ⦋0⦌) σ) =
        (E.δ 0).app (op ⦋0⦌) ((E.δ 1).app (op ⦋0⦌) σ) :=
      (congrArg (fun f : E _⦋2⦌ ⟶ E _⦋0⦌ => f.app (op ⦋0⦌) σ)
        (E.δ_comp_δ (n := 0) (i := 0) (j := 0) (by decide))).symm
    have e₁ : (E.δ 1).app (op ⦋0⦌) ((E.δ 2).app (op ⦋0⦌) σ) =
        (E.δ 1).app (op ⦋0⦌) ((E.δ 1).app (op ⦋0⦌) σ) :=
      congrArg (fun f : E _⦋2⦌ ⟶ E _⦋0⦌ => f.app (op ⦋0⦌) σ)
        (E.δ_comp_δ (n := 0) (i := 1) (j := 1) (by decide))
    have s₀ : (E.δ 0).app (op ⦋0⦌) ((E.σ 0).app (op ⦋0⦌) x) = x :=
      congrArg (fun f : E _⦋0⦌ ⟶ E _⦋0⦌ => f.app (op ⦋0⦌) x) (E.δ_comp_σ_self (n := 0) (i := 0))
    have s₁ : (E.δ 1).app (op ⦋0⦌) ((E.σ 0).app (op ⦋0⦌) x) = x :=
      congrArg (fun f : E _⦋0⦌ ⟶ E _⦋0⦌ => f.app (op ⦋0⦌) x) (E.δ_comp_σ_succ (n := 0) (i := 0))
    have a := vertexIso_map (E.δ 0) (vertexIso_symm h2)
    have b := vertexIso_map (E.δ 0) h3
    have c := vertexIso_map (E.δ 1) (vertexIso_symm h3)
    have d := vertexIso_map (E.δ 1) h1
    rw [e₀] at a
    rw [s₀] at b
    rw [s₁] at c
    rw [← e₁] at c
    exact vertexIso_trans a (vertexIso_trans b (vertexIso_trans c d))

/-- The triangles `σ` and `τ` make the front face of `σ` invertible with an inverse on the nose:
`τ` has the two outer faces of `σ` in the other order, and the middle face of each triangle is
`VertexIso` to a degenerate point. -/
structure AreInverseTriangles (E : SimplicialObject SSet.{u}) (σ τ : (E _⦋2⦌) _⦋0⦌) : Prop where
  front : (E.δ 2).app (op ⦋0⦌) τ = (E.δ 0).app (op ⦋0⦌) σ
  back : (E.δ 0).app (op ⦋0⦌) τ = (E.δ 2).app (op ⦋0⦌) σ
  exists_vertexIso : ∃ x : (E _⦋0⦌) _⦋0⦌,
    (E _⦋1⦌).VertexIso ((E.δ 1).app (op ⦋0⦌) σ) ((E.σ 0).app (op ⦋0⦌) x)
  exists_vertexIso' : ∃ y : (E _⦋0⦌) _⦋0⦌,
    (E _⦋1⦌).VertexIso ((E.δ 1).app (op ⦋0⦌) τ) ((E.σ 0).app (op ⦋0⦌) y)

/-- A point with an inverse on the nose is invertible: two triangles `σ` and `τ` whose outer
faces are a point and a second one, in the two orders, and whose middle faces are `VertexIso`
to degenerate points, make the front face of `σ` a vertex of `invertibleOneMorphisms`. -/
theorem δ_two_mem_invertibleOneMorphisms_of_triangles {E : SimplicialObject SSet.{u}}
    {σ τ : (E _⦋2⦌) _⦋0⦌} (h : AreInverseTriangles E σ τ) :
    (E.δ 2).app (op ⦋0⦌) σ ∈ E.invertibleOneMorphisms.obj (op ⦋0⦌) := by
  obtain ⟨x, hx⟩ := h.exists_vertexIso
  obtain ⟨y, hy⟩ := h.exists_vertexIso'
  exact (mem_invertibleOneMorphisms_zero_iff E _).2
    ⟨(E.δ 0).app (op ⦋0⦌) σ, σ, τ, x, y, vertexIso_refl _ _, vertexIso_refl _ _, hx,
      h.front ▸ vertexIso_refl _ _, h.back ▸ vertexIso_refl _ _, hy⟩

/-! ### `(∞,2)`-categories -/

/-- In an `(∞,2)`-category every invertible 1-morphism is equivalent to an identity: every
invertible point of the level `1` is `VertexIso` to a degenerate one. This is what completeness
says on vertices. -/
theorem exists_vertexIso_σ_of_isInvertiblePoint {E : SimplicialObject SSet.{u}}
    (hE : E.IsInfinityTwoCategory) (α : (E _⦋1⦌) _⦋0⦌) (hα : E.IsInvertiblePoint α) :
    ∃ x : (E _⦋0⦌) _⦋0⦌, (E _⦋1⦌).VertexIso ((E.σ 0).app (op ⦋0⦌) x) α := by
  obtain ⟨g, hg, hge⟩ := hE.complete
  obtain ⟨x, hx⟩ := exists_hoIso_of_isEquivalence_hoEHomMap g (hge Δ[0])
    ⟨α, (mem_invertibleOneMorphisms_zero_iff E α).2 hα⟩
  refine ⟨x, ?_⟩
  rw [← hg]
  exact vertexIso_map E.invertibleOneMorphisms.ι hx

/-- The front face of a triangle, as the Segal condition names it. -/
theorem mkHom_castLE_eq_δ_two :
    SimplexCategory.mkHom (⟨Fin.castLE (by omega), fun _ _ h => h⟩ :
      Fin (1 + 1) →o Fin (1 + 1 + 1)) = SimplexCategory.δ 2 := by
  ext i : 3
  fin_cases i <;> rfl

/-- The back face of a triangle, as the Segal condition names it. -/
theorem mkHom_natAdd_eq_δ_zero :
    SimplexCategory.mkHom (⟨Fin.natAdd 1, fun _ _ h => Nat.add_le_add_left h _⟩ :
      Fin (1 + 1) →o Fin (1 + 1 + 1)) = SimplexCategory.δ 0 := by
  ext i : 3
  fin_cases i <;> rfl

/-- In an `(∞,2)`-category composable 1-morphisms have a composite: if the target of `α` is the
source of `β`, some point of the level `2` has front face `VertexIso` to `α` and back face
`VertexIso` to `β`. This is what the Segal condition for a string of two steps says on
vertices. -/
theorem exists_composite_of_isInfinityTwoCategory {E : SimplicialObject SSet.{u}}
    (hE : E.IsInfinityTwoCategory) (α β : (E _⦋1⦌) _⦋0⦌)
    (h : (E.δ 0).app (op ⦋0⦌) α = (E.δ 1).app (op ⦋0⦌) β) :
    ∃ σ : (E _⦋2⦌) _⦋0⦌, (E _⦋1⦌).VertexIso ((E.δ 2).app (op ⦋0⦌) σ) α ∧
      (E _⦋1⦌).VertexIso ((E.δ 0).app (op ⦋0⦌) σ) β := by
  obtain ⟨s, h1, -, h3⟩ := hE.segal 1 1
  have hp : E.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ (Fin.last 1)).op = E.δ 0 := by
    have : SimplexCategory.const ⦋0⦌ ⦋1⦌ (Fin.last 1) = SimplexCategory.δ 0 := by
      ext i : 3
      fin_cases i
      rfl
    rw [this]
    rfl
  have hq : E.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op = E.δ 1 := by
    have : SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 = SimplexCategory.δ 1 := by
      ext i : 3
      fin_cases i
      rfl
    rw [this]
    rfl
  obtain ⟨w, ⟨hw, -⟩, -⟩ := CommaSanity.comma_vertex_existsUnique
    (E.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ (Fin.last 1)).op)
    (E.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op) α β
    (const ((E.δ 0).app (op ⦋0⦌) α))
    (by rw [const_app_vertex, hp]) (by rw [const_app_vertex, hq, h])
  obtain ⟨σ, hσ⟩ := exists_hoIso_of_isEquivalence_hoEHomMap s (h3 Δ[0]) w
  have k := vertexIso_map (SSet.comma.toProd _ _) hσ
  rw [mkHom_castLE_eq_δ_two, mkHom_natAdd_eq_δ_zero] at h1
  have e : (SSet.comma.toProd _ _).app (op ⦋0⦌) (s.app (op ⦋0⦌) σ) =
      (lift (E.δ 2) (E.δ 0)).app (op ⦋0⦌) σ :=
    congrArg (fun φ => φ.app (op ⦋0⦌) σ) h1
  rw [e, hw] at k
  exact ⟨σ, vertexIso_map (fst _ _) k, vertexIso_map (snd _ _) k⟩

/-- The object of objects of an `(∞,2)`-category is a Kan complex: the constant simplicial
object at the nerve of the walking arrow is not an `(∞,2)`-category. -/
theorem not_isInfinityTwoCategory_const_walkingArrow :
    ¬ SimplicialObject.IsInfinityTwoCategory
      ((Functor.const SimplexCategoryᵒᵖ).obj (nerve (Fin 2))) := by
  intro hE
  have hK : (nerve (Fin 2)).KanComplex := hE.kanComplex_zero
  exact not_isInvertibleEdge_walkingArrow (isInvertibleEdge_of_kanComplex (nerve (Fin 2)) _)

section MonoidChainTwo

variable (M : Type u) [CommMonoid M] [PartialOrder M] [MulLeftMono M]

/-- The strings of composable 1-morphisms of the 2-category with one object given by a partially
ordered commutative monoid `M` (1-morphisms the elements of `M`, a 2-morphism `a ⟶ b` when
`a ≤ b`) form an `(∞,2)`-category exactly when `1` is the only unit of `M`: the Segal conditions
always hold, and completeness says that the invertible 1-morphisms are identities. -/
theorem isInfinityTwoCategory_monoidChainNerve_iff :
    (monoidChainNerve M).IsInfinityTwoCategory ↔ ∀ a : M, IsUnit a → a = 1 := by
  constructor
  · intro hE a ha
    have hα : (monoidChainNerve M).IsInvertiblePoint
        (monoidChainNerve.vertex (MonoidChain.ofList [a] 1)) :=
      (isInvertiblePoint_monoidChainNerve_iff _).2
        ((MonoidChain.ofList_one_entry a).symm ▸ ha)
    obtain ⟨x, hx⟩ := exists_vertexIso_σ_of_isInvertiblePoint hE _ hα
    obtain ⟨c₀, rfl⟩ := monoidChainNerve.exists_vertex_eq x
    rw [monoidChainNerve.σ_vertex, vertexIso_monoidChainNerve_iff] at hx
    exact ((MonoidChain.ofList_one_entry a).symm.trans
      (congrArg (fun d : MonoidChain M 1 => d.1 0 1) hx.symm)).trans
        (MonoidChain.ofList_one_entry 1)
  · intro hM
    have hmem : ∀ (U : SimplexCategoryᵒᵖ) (x : ((monoidChainNerve M) _⦋0⦌).obj U),
        ((monoidChainNerve M).σ 0).app U x ∈ (monoidChainNerve M).invertibleOneMorphisms.obj U := by
      intro U x f
      have hx : ((monoidChainNerve M) _⦋0⦌).map f.op x = ((monoidChainNerve M) _⦋0⦌).σ 0
          (monoidChainNerve.vertex (MonoidChain.ofList [] 0)) :=
        (subsingleton_monoidChainNerve_zero_obj M _).elim _ _
      have h1 : ((monoidChainNerve M) _⦋1⦌).map f.op (((monoidChainNerve M).σ 0).app U x) =
          ((monoidChainNerve M) _⦋1⦌).σ 0 (monoidChainNerve.vertex (MonoidChain.ofList [1] 1)) := by
        rw [← NatTrans.naturality_apply ((monoidChainNerve M).σ 0) f.op x, hx,
          ← monoidChainNerve.σ_vertex (MonoidChain.ofList [] 0)]
        exact NatTrans.naturality_apply ((monoidChainNerve M).σ 0) (SimplexCategory.σ 0).op _
      rw [h1, δ_one_σ_zero]
      exact ⟨(isInvertiblePoint_monoidChainNerve_iff _).2
        ((MonoidChain.ofList_one_entry (1 : M)).symm ▸ isUnit_one), isInvertibleEdge_σ _ _⟩
    have hsub : ∀ U : SimplexCategoryᵒᵖ,
        Subsingleton ((monoidChainNerve M).invertibleOneMorphisms.toSSet.obj U) := by
      intro U
      have key : ∀ t : ((monoidChainNerve M) _⦋1⦌).obj U,
          t ∈ (monoidChainNerve M).invertibleOneMorphisms.obj U →
            ∀ i : Fin (U.unop.len + 1), t.obj i = MonoidChain.ofList [1] 1 := by
        intro t ht i
        have ht' : ((monoidChainNerve M) _⦋1⦌).map (SimplexCategory.const ⦋0⦌ U.unop i).op t ∈
            (monoidChainNerve M).invertibleOneMorphisms.obj (op ⦋0⦌) :=
          (monoidChainNerve M).invertibleOneMorphisms.map (SimplexCategory.const ⦋0⦌ U.unop i).op ht
        rw [monoidChainNerve.map_const, vertex_mem_invertibleOneMorphisms_iff] at ht'
        exact MonoidChain.ext_one ((hM _ ht').trans (MonoidChain.ofList_one_entry 1).symm)
      exact ⟨fun t t' => Subtype.ext (nerve.ext_of_isThin
        (funext fun i => (key t.1 t.2 i).trans (key t'.1 t'.2 i).symm))⟩
    refine ⟨monoidChainNerve_quasicategory M, monoidChainNerve_kanComplex_zero M,
      monoidChainNerve_segal M, ?_⟩
    have hiso := isIso_of_subsingleton_obj
      (SSet.Subcomplex.lift ((monoidChainNerve M).σ 0)
        (by rintro U _ ⟨x, rfl⟩; exact hmem U x))
      (subsingleton_monoidChainNerve_zero_obj M) (nonempty_monoidChainNerve_zero_obj M) hsub
    exact ⟨_, SSet.Subcomplex.lift_ι _ _, isEquivalence_hoEHomMap_of_isIso _⟩

end MonoidChainTwo

/-- The natural numbers under multiplication, with their order, are an `(∞,2)`-category with one
object whose quasicategory of 1-morphisms is not a Kan complex: the 2-morphism `1 ≤ 2` is not
invertible. -/
theorem isInfinityTwoCategory_monoidChainNerve_nat :
    (monoidChainNerve ℕ).IsInfinityTwoCategory ∧ ¬ ((monoidChainNerve ℕ) _⦋1⦌).KanComplex := by
  refine ⟨(isInfinityTwoCategory_monoidChainNerve_iff ℕ).2 fun a ha => Nat.isUnit_iff.1 ha, ?_⟩
  intro hK
  have hle : MonoidChain.ofList [1] 1 ≤ MonoidChain.ofList [2] 1 :=
    (MonoidChain.le_iff_one _ _).2 (by
      rw [MonoidChain.ofList_one_entry, MonoidChain.ofList_one_entry]; decide)
  have hinv : (nerve (MonoidChain ℕ 1)).IsInvertibleEdge (nerve.edgeMk (homOfLE hle)).edge :=
    isInvertibleEdge_of_kanComplex (X := (monoidChainNerve ℕ) _⦋1⦌) _
  rw [isInvertibleEdge_nerve_iff] at hinv
  have h21 := (MonoidChain.le_iff_one _ _).1 (leOfHom (inv (homOfLE hle)))
  rw [MonoidChain.ofList_one_entry, MonoidChain.ofList_one_entry] at h21
  exact absurd h21 (by decide)

/-- The integers under addition, with their order, are not an `(∞,2)`-category with one object:
every 1-morphism is invertible, and only `0` is the identity. -/
theorem not_isInfinityTwoCategory_monoidChainNerve_int :
    ¬ (monoidChainNerve (Multiplicative ℤ)).IsInfinityTwoCategory := by
  rw [isInfinityTwoCategory_monoidChainNerve_iff]
  intro h
  exact absurd (h (Multiplicative.ofAdd 1) (Group.isUnit _)) (by decide)

/-! ### Levelwise cores are the right adjoint of the inclusion of `(∞,1)`-categories -/

/-- The underlying `(∞,1)`-category comes with maps to the simplicial object which are natural
in it and monomorphisms in every level, whose images consist of the simplices all of whose edges
are invertible; a map from a simplicial object of Kan complexes factors exactly once through
them. This is the universal property of the right adjoint of the inclusion of
`(∞,1)`-categories into `(∞,2)`-categories. -/
theorem exists_rightAdjoint_universal_property :
    ∃ ε : ∀ E : SimplicialObject SSet.{u},
        SimplicialObject.underlyingOneCatFunctor.obj E ⟶ E,
      (∀ (E E' : SimplicialObject SSet.{u}) (f : E ⟶ E'),
        SimplicialObject.underlyingOneCatFunctor.map f ≫ ε E' = ε E ≫ f) ∧
      ∀ E : SimplicialObject SSet.{u},
        (∀ (n U : SimplexCategoryᵒᵖ) (σ : (E.obj n).obj U),
          (∃ τ, ((ε E).app n).app U τ = σ) ↔
            ∀ f : ⦋1⦌ ⟶ U.unop, (E.obj n).IsInvertibleEdge ((E.obj n).map f.op σ)) ∧
        (∀ n, Mono ((ε E).app n)) ∧
        ∀ K : SimplicialObject SSet.{u}, (∀ n, (K.obj n).KanComplex) → ∀ g : K ⟶ E,
          ∃! h : K ⟶ SimplicialObject.underlyingOneCatFunctor.obj E, h ≫ ε E = g := by
  refine ⟨fun E => { app := fun n => ((E.obj n).isoCore).ι, naturality := fun _ _ _ => rfl },
    fun E E' f => rfl, fun E => ⟨fun n U σ => ?_,
      fun n => inferInstanceAs (Mono ((E.obj n).isoCore).ι), fun K hK g => ?_⟩⟩
  · exact ⟨by rintro ⟨τ, rfl⟩ f; exact (τ.2 f).2,
      fun h => ⟨⟨σ, fun f => ⟨trivial, h f⟩⟩, rfl⟩⟩
  · have hg : ∀ n, Subcomplex.range (g.app n) ≤ (E.obj n).isoCore := by
      rintro n U _ ⟨x, rfl⟩
      have := hK n
      exact range_subset_core (g.app n) x
    refine ⟨{ app := fun n => Subcomplex.lift (g.app n) (hg n)
              naturality := fun m n θ =>
                (cancel_mono ((E.obj n).isoCore).ι).1 (g.naturality θ) },
      NatTrans.ext (funext fun n => rfl), fun h hh => ?_⟩
    exact NatTrans.ext (funext fun n =>
      (cancel_mono ((E.obj n).isoCore).ι).1 (NatTrans.congr_app hh n))

/-- An edge of a level of a simplicial object is invertible exactly when it is an edge of that
level of the underlying `(∞,1)`-category. -/
theorem isInvertibleEdge_iff_exists_underlyingOneCat (E : SimplicialObject SSet.{u})
    (n : SimplexCategoryᵒᵖ) (e : (E.obj n) _⦋1⦌) :
    (E.obj n).IsInvertibleEdge e ↔
      ∃ τ : ((SimplicialObject.underlyingOneCatFunctor.obj E).obj n) _⦋1⦌, τ.1 = e :=
  ⟨fun h => ⟨⟨e, (mem_isoSubcomplex_one_iff _ _ _).2 ⟨trivial, trivial, h⟩⟩, rfl⟩,
    fun ⟨τ, hτ⟩ => hτ ▸ ((mem_isoSubcomplex_one_iff _ _ _).1 τ.2).2.2⟩

/-- For an `(∞,2)`-category the levels of the underlying `(∞,1)`-category are the cores of the
levels, which are quasicategories. -/
theorem isoCore_eq_core_of_isInfinityTwoCategory (E : SimplicialObject SSet.{u})
    (hE : E.IsInfinityTwoCategory) (n : SimplexCategoryᵒᵖ) :
    (E.obj n).isoCore = InfinityCat.core (E.obj n) := by
  have := hE.quasicategory n
  exact isoCore_eq_infinityCat_core _

/-- A simplicial object of Kan complexes, an `(∞,1)`-category, keeps all of its simplices. -/
theorem isoCore_eq_top_of_forall_kanComplex (K : SimplicialObject SSet.{u})
    (hK : ∀ n, (K.obj n).KanComplex) (n : SimplexCategoryᵒᵖ) : (K.obj n).isoCore = ⊤ := by
  have := hK n
  ext U σ
  simp only [Subfunctor.top_obj, Set.top_eq_univ, Set.mem_univ, iff_true]
  exact fun f => ⟨trivial, isInvertibleEdge_of_kanComplex _ _⟩

/-- For the natural numbers under multiplication, an `(∞,2)`-category, there is an edge of the
level `1`, the 2-morphism `1 ≤ 2`, which is not invertible and hence is no edge of the underlying
`(∞,1)`-category, while both of its ends are vertices there. -/
theorem exists_edge_lost_in_underlyingOneCat :
    (monoidChainNerve ℕ).IsInfinityTwoCategory ∧ ∃ e : ((monoidChainNerve ℕ) _⦋1⦌) _⦋1⦌,
      ¬ ((monoidChainNerve ℕ) _⦋1⦌).IsInvertibleEdge e ∧
      (¬ ∃ τ : ((SimplicialObject.underlyingOneCatFunctor.obj (monoidChainNerve ℕ)) _⦋1⦌) _⦋1⦌,
        τ.1 = e) ∧
      ∀ i : Fin 2, ∃ v : ((SimplicialObject.underlyingOneCatFunctor.obj
          (monoidChainNerve ℕ)) _⦋1⦌) _⦋0⦌, v.1 = ((monoidChainNerve ℕ) _⦋1⦌).δ i e := by
  have hle : MonoidChain.ofList [1] 1 ≤ MonoidChain.ofList [2] 1 :=
    (MonoidChain.le_iff_one _ _).2 (by
      rw [MonoidChain.ofList_one_entry, MonoidChain.ofList_one_entry]; decide)
  have hne : ¬ (nerve (MonoidChain ℕ 1)).IsInvertibleEdge (nerve.edgeMk (homOfLE hle)).edge := by
    rw [isInvertibleEdge_nerve_iff]
    intro h
    have h21 := (MonoidChain.le_iff_one _ _).1 (leOfHom (inv (homOfLE hle)))
    rw [MonoidChain.ofList_one_entry, MonoidChain.ofList_one_entry] at h21
    exact absurd h21 (by decide)
  refine ⟨isInfinityTwoCategory_monoidChainNerve_nat.1, (nerve.edgeMk (homOfLE hle)).edge, hne,
    fun h => hne ((isInvertibleEdge_iff_exists_underlyingOneCat _ _ _).2 h), fun i => ?_⟩
  exact ⟨⟨_, (mem_isoSubcomplex_zero_iff _ _ _).2 trivial⟩, rfl⟩

end SSet.Sanity
