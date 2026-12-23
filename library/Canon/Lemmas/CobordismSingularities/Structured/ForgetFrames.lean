import Canon.Lemmas.CobordismLow.Equivariant.Target
import Canon.Lemmas.CobordismLurie.Equivariant.Kan
import Canon.Lemmas.HigherCat.DiscretePullback
import Canon.Lemmas.HigherCat.EquivariantEquivalence
import Canon.Lemmas.HigherCat.KanEdge

/-!
# Forgetting a structure on the source of equivariant maps

Let a simplicial group `G` act freely on `P`, and let `v : P' ⟶ P` be equivariant, as for the map
from smoothed frames to frames. Restriction along `v` of the equivariant maps to any `Y` is a weak
homotopy equivalence when `v` is one and `P'` and `P` are Kan complexes: an equivariant homotopy
inverse of `v` comes from the invariance in the target. No condition on the orbits is needed
(for the maps of orbits see `CobordismSingularities.Collar.isWeakEquivalence_orbitMap`).

## Main results

* `CobordismSingularities.Structured.isWeakEquivalence_precomp_of_free`: restriction along an
  equivariant weak homotopy equivalence of free Kan complexes is one.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  HomotopicalAlgebra Opposite HigherCat

open scoped SSet.modelCategoryQuillen

namespace CobordismSingularities.Structured

open CobordismLow (equivariantVertex equivariantPostcomp orbitMap liftSpace app_smulApp
  isModHom_id range_le_liftSpace)

variable {G P P' : SSet.{u}} [GrpObj G] [ModObj G P] [ModObj G P']

/-- An equivariant map into a free simplicial set has a free source. -/
theorem smulApp_injective_of_equivariant (v : P' ⟶ P) [IsModHom G v]
    (hfree : ∀ (c : SimplexCategoryᵒᵖ) (p : P.obj c),
      Function.Injective fun g : G.obj c => smulApp G P g p)
    (c : SimplexCategoryᵒᵖ) (p : P'.obj c) :
    Function.Injective fun g : G.obj c => smulApp G P' g p := fun g g' h =>
  hfree c (v.app c p)
    (((app_smulApp v g p).symm.trans (congrArg (v.app c) h)).trans (app_smulApp v g' p))

/-- Composing an equivariant map with `v` is restricting `v` along it. -/
theorem equivariantPostcomp_app_vertex (v : P' ⟶ P) [IsModHom G v] {Q : SSet.{u}} [ModObj G Q]
    (u : (equivariantHom G Q P').toSSet _⦋0⦌) :
    (equivariantPostcomp (G := G) Q v).app (op ⦋0⦌) u =
      (equivariantHom.precomp u).app (op ⦋0⦌) (equivariantVertex v) := by
  refine Subtype.ext (Functor.HomObj.ext (funext fun c => funext fun b => ?_))
  ext p
  show v.app c (u.1.app c b p) =
    v.app c (u.1.app c (((op ⦋0⦌).unop.const ⦋0⦌ 0).op ≫ b) p)
  rw [Subsingleton.elim ((op ⦋0⦌).unop.const ⦋0⦌ 0) (𝟙 _), op_id, Category.id_comp]

/-- An equivariant weak homotopy equivalence of free Kan complexes has an inverse up to
equivariant homotopy. -/
theorem exists_equivariant_inverse (v : P' ⟶ P) [IsModHom G v]
    (hfree : ∀ (c : SimplexCategoryᵒᵖ) (p : P.obj c),
      Function.Injective fun g : G.obj c => smulApp G P g p)
    [SSet.KanComplex P] [SSet.KanComplex P'] (hv : IsWeakEquivalence v) :
    ∃ u : (equivariantHom G P P').toSSet _⦋0⦌,
      Nonempty (SSet.Edge ((equivariantHom.precomp u).app (op ⦋0⦌) (equivariantVertex v))
        (equivariantHom.idVertex G P)) ∧
      Nonempty (SSet.Edge ((equivariantHom.precomp (equivariantVertex v)).app (op ⦋0⦌) u)
        (equivariantHom.idVertex G P')) := by
  have hfree' := smulApp_injective_of_equivariant v hfree
  have := CobordismLurie.Equivariant.kanComplex_equivariantHom (Y := P) hfree
  have := CobordismLurie.Equivariant.kanComplex_equivariantHom (Y := P') hfree'
  have hT := CobordismLow.isWeakEquivalence_equivariantPostcomp (P := P) hfree v hv
  have hT' := CobordismLow.isWeakEquivalence_equivariantPostcomp (P := P') hfree' v hv
  obtain ⟨q, hq⟩ := hT.bijective_mapπ₀.2 (SSet.π₀.mk (equivariantHom.idVertex G P))
  obtain ⟨u, rfl⟩ := SSet.π₀.mk_surjective q
  rw [SSet.mapπ₀_mk, equivariantPostcomp_app_vertex] at hq
  refine ⟨u, nonempty_edge_of_π₀_mk_eq _ hq, nonempty_edge_of_π₀_mk_eq _ ?_⟩
  refine hT'.bijective_mapπ₀.1 ?_
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk]
  have h := congrArg
    (SSet.mapπ₀ (equivariantHom.precomp (Y := P) (equivariantVertex (G := G) v))) hq
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk] at h
  have h₁ := congrArg (fun φ => φ.app (op ⦋0⦌) (equivariantVertex (G := G) v))
    (equivariantHom.precomp_comp (Y := P) u (equivariantVertex (G := G) v))
  refine Eq.trans (congrArg SSet.π₀.mk ?_) (h.trans (congrArg SSet.π₀.mk ?_))
  · exact (equivariantPostcomp_app_vertex v _).trans h₁.symm
  · rw [equivariantPostcomp_app_vertex, equivariantHom.precomp_idVertex]
    refine Subtype.ext (Functor.HomObj.ext (funext fun c => funext fun b => ?_))
    ext p
    rfl

/-- **Restriction of equivariant maps along an equivariant weak homotopy equivalence of free Kan
complexes is a weak homotopy equivalence**, whatever the target. -/
theorem isWeakEquivalence_precomp_of_free (v : P' ⟶ P) [IsModHom G v]
    (hfree : ∀ (c : SimplexCategoryᵒᵖ) (p : P.obj c),
      Function.Injective fun g : G.obj c => smulApp G P g p)
    [SSet.KanComplex P] [SSet.KanComplex P'] (hv : IsWeakEquivalence v)
    (Y : SSet.{u}) [ModObj G Y] :
    IsWeakEquivalence (equivariantHom.precomp (Y := Y) (equivariantVertex (G := G) v)) := by
  obtain ⟨u, ⟨e⟩, ⟨e'⟩⟩ := exists_equivariant_inverse v hfree hv
  refine isWeakEquivalence_of_homotopyInverse _ (equivariantHom.precomp u) ?_ ?_
  · exact ((congrArg HomotopyClass.mk (equivariantHom.precomp_comp _ u)).trans
      (equivariantHom.mk_precomp_eq e)).trans
      (congrArg HomotopyClass.mk equivariantHom.precomp_idVertex)
  · exact ((congrArg HomotopyClass.mk (equivariantHom.precomp_comp u _)).trans
      (equivariantHom.mk_precomp_eq e')).trans
      (congrArg HomotopyClass.mk equivariantHom.precomp_idVertex)

end CobordismSingularities.Structured
