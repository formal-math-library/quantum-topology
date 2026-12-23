import Canon.AlgebraicTopology.SimplicialCategory.DuggerSpivak
import Canon.AlgebraicTopology.SimplicialCategory.DuggerSpivak.Wedge
import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal
import Mathlib.SetTheory.Cardinal.Finite

universe u

open CategoryTheory Limits MonoidalCategory Simplicial

attribute [local simp] pushout.inl_desc pushout.inr_desc pushout.inl_desc_assoc
  pushout.inr_desc_assoc

namespace SSet

namespace Bipointed

/-- The edge `Δ¹` bipointed by `0` and `1`, built directly rather than via `simplex`. -/
noncomputable def edge01 : Bipointed.{u} :=
  ⟨Δ[1], stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0),
    stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)⟩

/-- `Δ²` maps to the edge `(Δ¹, 0, 1)` as a bipointed simplicial set (by `σ₀`): the basepoints of
`Δⁿ` are its initial and final vertices, in that order. -/
theorem nonempty_simplex_two_hom_edge01 : Nonempty (simplex.{u} 2 ⟶ edge01.{u}) :=
  ⟨Hom.mk (stdSimplex.map (SimplexCategory.σ 0))
    rfl rfl⟩

/-- There is no bipointed map from the unit `Δ⁰` to `Δ¹`: the two basepoints of `Δ¹` differ. -/
theorem isEmpty_unit_hom_simplex_one : IsEmpty (𝟙_ Bipointed.{u} ⟶ simplex.{u} 1) := by
  refine ⟨fun f => ?_⟩
  have h : stdSimplex.{u}.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) =
      stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) :=
    f.source_comp.symm.trans f.target_comp
  have h' := congrArg (fun g => g.toOrderHom 0) (stdSimplex.{u}.map_injective h)
  exact absurd h' (by decide)

/-- The spine `Δ¹ ∨ Δ¹ → Δ²` (edges `δ₂` and `δ₀`) is a bipointed map: the wedge glues the final
vertex of the first edge to the initial vertex of the second and is bipointed by the outer ends. -/
theorem nonempty_wedge_simplex_one_hom_simplex_two :
    Nonempty (simplex.{u} 1 ⊗ simplex.{u} 1 ⟶ simplex.{u} 2) :=
  ⟨Hom.mk (pushout.desc (stdSimplex.map (SimplexCategory.δ 2))
      (stdSimplex.map (SimplexCategory.δ 0))
      rfl)
    ((Category.assoc _ _ _).trans
      ((congrArg ((simplex.{u} 1).source ≫ ·) (pushout.inl_desc _ _ _)).trans rfl))
    ((Category.assoc _ _ _).trans
      ((congrArg ((simplex.{u} 1).target ≫ ·) (pushout.inr_desc _ _ _)).trans rfl))⟩

end Bipointed

/-- The one-bead necklace `Δ¹` (joins `{0, 1}`). -/
def edgeNecklace : Necklace := ⟨1, Finset.univ, Finset.mem_univ _, Finset.mem_univ _⟩

/-- `C_nec(Δ¹)(0, 1)` has a vertex: the one-bead necklace `Δ¹ ⊆ Δ¹`, from `0` to `1`. -/
theorem nonempty_necklaceOver_stdSimplex_one :
    Nonempty (NecklaceOver (Δ[1] : SSet.{u}) (stdSimplex.const 1 0 _) (stdSimplex.const 1 1 _)) :=
  ⟨{ left := edgeNecklace, right := ⟨⟨⟩⟩
     hom := Bipointed.Hom.mk (Subcomplex.ι _)
      ((const_comp _ _).trans rfl)
      ((const_comp _ _).trans rfl) }⟩

/-- The identity of `C_nec(X)` at `x` is the necklace `Δ⁰`: its bipointed simplicial set is
isomorphic to the monoidal unit `Δ⁰`. -/
theorem nonempty_necklaceOverId_iso_unit (X : SSet.{u}) (x : X _⦋0⦌) :
    Nonempty ((inducedFunctor Necklace.toBipointed.{u}).obj (NecklaceOver.id X x).left ≅
      𝟙_ Bipointed.{u}) := by
  have hT : ∀ {A : SSet.{u}} (f g : A ⟶ Δ[0]), f = g :=
    fun f g => stdSimplex.isTerminalObj₀.hom_ext f g
  exact ⟨{ hom := Bipointed.Hom.mk (Subcomplex.ι _) (hT _ _) (hT _ _)
           inv := Bipointed.Hom.mk (const (Necklace.vertex _ 0)) (Category.id_comp _)
             (Category.id_comp _)
           hom_inv_id := Bipointed.Hom.ext ((cancel_mono (Subcomplex.ι _)).1 (hT _ _))
           inv_hom_id := Bipointed.Hom.ext (hT _ _) }⟩

/-- In any necklace rigidification `C_nec(X)`, the map `T ∨ U → X` of the composite of `(T, f)`
and `(U, g)` restricts to `f` on the first necklace `T`. -/
theorem DuggerSpivakRigidification.inl_comp_hom {X : SSet.{u}} (R : DuggerSpivakRigidification X)
    {x y z : X _⦋0⦌} (a : NecklaceOver X x y) (b : NecklaceOver X y z) :
    pushout.inl _ _ ≫ ((R.compIso x y z).inv.app (a, b)).hom ≫
      ((R.comp x y z).obj (a, b)).hom.hom = a.hom.hom := by
  have h₁ := congrArg Bipointed.Hom.hom (R.comp_hom x y z a b)
  have h₂ := congrArg Bipointed.Hom.hom (Iso.inv_hom_id_app_assoc (R.compIso x y z) (a, b)
    ((a.hom ⊗ₘ b.hom) ≫ Bipointed.fold X x y z))
  exact ((congrArg (fun t ↦ pushout.inl _ _ ≫ ((R.compIso x y z).inv.app (a, b)).hom ≫ t)
    h₁.symm).trans (congrArg (pushout.inl _ _ ≫ ·) h₂)).trans
    ((pushout.inl_desc_assoc _ _ _ _).trans ((Category.assoc _ _ _).trans
      ((congrArg (a.hom.hom ≫ ·) (pushout.inl_desc _ _ _)).trans (Category.comp_id _))))

/-- The one-bead necklace `Δⁿ` (joins `{0, n}`), the whole of `Δⁿ`. -/
def oneBeadNecklace (n : ℕ) : Necklace :=
  ⟨n, {0, Fin.last n}, Finset.mem_insert_self _ _,
    Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩

/-- `Nec/(Δⁿ, 0, n)` has a terminal object, the one-bead necklace `Δⁿ` with the identity
`Subcomplex.ι` (every necklace over `Δⁿ` from `0` to `n` maps uniquely to it). -/
theorem hasTerminal_necklaceOver_stdSimplex (n : ℕ) :
    HasTerminal (NecklaceOver (Δ[n] : SSet.{u}) (stdSimplex.const n 0 _)
      (stdSimplex.const n (Fin.last n) _)) := by
  let t : NecklaceOver (Δ[n] : SSet.{u}) (stdSimplex.const n 0 _)
      (stdSimplex.const n (Fin.last n) _) :=
    { left := oneBeadNecklace n, right := ⟨⟨⟩⟩
      hom := Bipointed.Hom.mk (Subcomplex.ι _) ((const_comp _ _).trans rfl)
        ((const_comp _ _).trans rfl) }
  refine IsTerminal.hasTerminal (X := t) (IsTerminal.ofUniqueHom (fun a ↦ ?_) fun a f ↦ ?_)
  · refine CostructuredArrow.homMk (InducedCategory.homMk (Bipointed.Hom.mk
      (Subcomplex.lift a.hom.hom (by
        rintro _ _ _ c hc _ _ h
        rcases Finset.mem_insert.1 hc with rfl | hc
        · exact Fin.not_lt_zero _ h.1
        · exact (Finset.mem_singleton.1 hc ▸ not_lt.2 (Fin.le_last _)) h.2)) ?_ ?_)) ?_
    · exact (cancel_mono (Subcomplex.ι _)).1 ((Category.assoc _ _ _).trans
        (a.hom.source_comp.trans t.hom.source_comp.symm))
    · exact (cancel_mono (Subcomplex.ι _)).1 ((Category.assoc _ _ _).trans
        (a.hom.target_comp.trans t.hom.target_comp.symm))
    · exact Bipointed.Hom.ext rfl
  · exact CostructuredArrow.hom_ext _ _ (InducedCategory.hom_ext (Bipointed.Hom.ext
      ((cancel_mono (Subcomplex.ι _)).1
        ((congrArg Bipointed.Hom.hom (CostructuredArrow.w f)).trans rfl))))

namespace Bipointed

/-- The triangle `Δ²` bipointed by its initial vertex `0` and its final vertex `2` (`simplex 2`):
the second bipointed simplex of the source, a rank-2 sibling of the edge `edge01`. -/
noncomputable def simplexTwo : Bipointed.{u} := simplex 2

/-- The long edge `d₁ : Δ¹ → Δ²` (the face `δ 1`, skipping the middle vertex) as a bipointed map
`(Δ¹, 0, 1) → (Δ², 0, 2)`: a non-identity morphism of `sSet_{*,*}`; the face maps of beads are
among the source's generating morphisms of necklaces. -/
noncomputable def longEdge : Hom edge01.{u} simplexTwo.{u} :=
  Hom.mk (stdSimplex.map (SimplexCategory.δ 1)) rfl rfl

/-- The degeneracy `σ₀ : Δ² → Δ¹` as a bipointed map `(Δ², 0, 2) → (Δ¹, 0, 1)`: a non-identity,
non-injective morphism of `sSet_{*,*}`; a degeneracy map of a bead. -/
noncomputable def degeneracyTwoOne : Hom simplexTwo.{u} edge01.{u} :=
  Hom.mk (stdSimplex.map (SimplexCategory.σ 0)) rfl rfl

/-- The long edge is not the map `Δ¹ → Δ²` constant at the vertex `0`: it sends the vertex `1` to
`2`, so the model `longEdge` is a genuine (non-constant) bipointed map. -/
theorem longEdge_hom_ne_const :
    longEdge.{u}.hom ≠ stdSimplex.map (SimplexCategory.const ⦋1⦌ ⦋2⦌ 0) := by
  intro h
  have h' := congrArg (fun g => g.toOrderHom 1) (stdSimplex.{u}.map_injective h)
  exact absurd h' (by decide)

end Bipointed

/-- The necklace rigidification `C_nec(Δ¹)` of the edge: objects the two vertices of `Δ¹`,
`C_nec(Δ¹)(0, 1)` the nerve of `Nec/(Δ¹, 0, 1)` (which has the one-bead necklace `Δ¹` as
terminal object, `hasTerminal_necklaceOver_stdSimplex 1`), composition the wedge of necklaces. -/
noncomputable def rigidificationEdge : DuggerSpivakRigidification (Δ[1] : SSet.{u}) :=
  necklaceRigidification _

/-- The necklace rigidification `C_nec(Δ²)` of the triangle: three objects, the composite of the
edge necklaces `0 → 1` and `1 → 2` is the two-bead necklace `Δ¹ ∨ Δ¹ → Δ²` (the spine). -/
noncomputable def rigidificationTriangle : DuggerSpivakRigidification (Δ[2] : SSet.{u}) :=
  necklaceRigidification _

end SSet

namespace SSet

/-- The inverse of `nerveProdIso (Fin 2) (Fin 2)` sends the pair of vertices `(0, 1)` to the
vertex `(0, 1)` of `N(Fin 2 × Fin 2)`, and the forward map sends the vertex `(0, 1)` to a pair
whose second vertex is `1`: the factors are paired in order, so the value is neither a constant
map nor the swap of the two factors.
Catalogue: qt-def-dugger-spivak-rigidification. -/
theorem nerveProdIso_fin_two_vertex :
    Functor.obj ((nerveProdIso (Fin 2) (Fin 2)).inv.app (Opposite.op ⦋0⦌)
      (ComposableArrows.mk₀ (0 : Fin 2), ComposableArrows.mk₀ (1 : Fin 2))) 0 =
        ((0, 1) : Fin 2 × Fin 2) ∧
    Functor.obj (Prod.snd ((nerveProdIso (Fin 2) (Fin 2)).hom.app (Opposite.op ⦋0⦌)
      (ComposableArrows.mk₀ (C := Fin 2 × Fin 2) (0, 1)))) 0 = (1 : Fin 2) :=
  ⟨rfl, rfl⟩

/-- Test object: the edge necklace `Δ¹` over `Δ²` from `0` to `1` (the face `δ 2`).
Catalogue: qt-def-dugger-spivak-rigidification. -/
noncomputable def triangleEdge01 :
    NecklaceOver (Δ[2] : SSet.{u}) (stdSimplex.const 2 0 _) (stdSimplex.const 2 1 _) :=
  { left := edgeNecklace, right := ⟨⟨⟩⟩
    hom := Bipointed.Hom.mk (Subcomplex.ι _ ≫ stdSimplex.map (SimplexCategory.δ 2))
      ((const_comp _ _).trans (congrArg const (stdSimplex.obj₀Equiv.injective rfl)))
      ((const_comp _ _).trans (congrArg const (stdSimplex.obj₀Equiv.injective rfl))) }

/-- Test object: the edge necklace `Δ¹` over `Δ²` from `1` to `2` (the face `δ 0`).
Catalogue: qt-def-dugger-spivak-rigidification. -/
noncomputable def triangleEdge12 :
    NecklaceOver (Δ[2] : SSet.{u}) (stdSimplex.const 2 1 _) (stdSimplex.const 2 2 _) :=
  { left := edgeNecklace, right := ⟨⟨⟩⟩
    hom := Bipointed.Hom.mk (Subcomplex.ι _ ≫ stdSimplex.map (SimplexCategory.δ 0))
      ((const_comp _ _).trans (congrArg const (stdSimplex.obj₀Equiv.injective rfl)))
      ((const_comp _ _).trans (congrArg const (stdSimplex.obj₀Equiv.injective rfl))) }

/-- In `C_nec(Δ²)`, `compMap` sends the pair of vertices (edge necklace `0 → 1`, edge necklace
`1 → 2`) to the two-bead spine `Δ¹ ∨ Δ¹`: dimension `2` with three joins `{0, 1, 2}`. This rules
out a composition returning the one-bead necklace `Δ²` (joins `{0, 2}`, the terminal object of
`Nec/(Δ², 0, 2)`) or the unit necklace `Δ⁰` (dimension `0`).
Catalogue: qt-def-dugger-spivak-rigidification. -/
theorem compMap_triangle_spine :
    (Functor.obj ((DuggerSpivakRigidification.compMap rigidificationTriangle.{u}
      (stdSimplex.const 2 0 _) (stdSimplex.const 2 1 _) (stdSimplex.const 2 2 _)).app
        (Opposite.op ⦋0⦌) (ComposableArrows.mk₀ triangleEdge01,
          ComposableArrows.mk₀ triangleEdge12)) 0).left.N = 2 ∧
    (Functor.obj ((DuggerSpivakRigidification.compMap rigidificationTriangle.{u}
      (stdSimplex.const 2 0 _) (stdSimplex.const 2 1 _) (stdSimplex.const 2 2 _)).app
        (Opposite.op ⦋0⦌) (ComposableArrows.mk₀ triangleEdge01,
          ComposableArrows.mk₀ triangleEdge12)) 0).left.joins.card = 3 :=
  ⟨rfl, rfl⟩

/-- The object type of `C_nec(Δ²)` has exactly three elements, the vertices of `Δ²`: it is
neither the empty type nor the one-point type.
Catalogue: qt-def-dugger-spivak-rigidification. -/
theorem card_obj_rigidificationTriangle :
    Nat.card (DuggerSpivakRigidification.Obj rigidificationTriangle.{u}) = 3 := by
  change Nat.card ((Δ[2] : SSet.{u}) _⦋0⦌) = 3
  rw [Nat.card_congr stdSimplex.obj₀Equiv]
  simp

end SSet
