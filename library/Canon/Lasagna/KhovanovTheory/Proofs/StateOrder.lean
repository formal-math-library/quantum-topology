/-
The orders of the states do not matter to Khovanov homology and its cobordism maps.
-/
import Canon.Lasagna.KhovanovTheory.Proofs.IntegralFunctor
import Canon.Lemmas.BarNatan.BracketReorder
import Canon.Lemmas.BarNatan.MovieMapDegree

/-!
# The orders of the states

The reordering isomorphisms of brackets give isomorphisms of Khovanov homology for two choices of
orders, which carry quantum parts onto quantum parts and movie maps to movie maps.

## Main definitions and results

* `Lasagna.khReorder`: the isomorphism.
* `Lasagna.map_khReorder_khovanovHomologyPart`: it keeps the bidegree.
* `Lasagna.homologyMap_khReorder`: it commutes with the maps of movies.
* `Lasagna.DrawnRecord.exists_sign_khReorder_value`: the map of a cobordism for one choice of
  orders is a sign times that of a presenting movie for another.
-/

noncomputable section

open CategoryTheory BarNatan

namespace Lasagna

variable (so so' : StateOrders)

/-- Khovanov homology for one choice of orders of the states, read for another. -/
def khReorder (D : OrientedTangleDiagram []) (r : ℤ) :
    khTotal so D r ≃ₗ[ℤ] khTotal so' D r :=
  ((homology khFunctor r).mapIso ((KomH.quotient (Mat_ (Cob3l 0))).mapIso
    (bracketMapReorderIso D (so D) (so' D)))).toLinearEquiv

/-- Reordering back undoes reordering. -/
theorem khReorder_symm (D : OrientedTangleDiagram []) (r : ℤ) :
    (khReorder so so' D r).symm = khReorder so' so D r :=
  LinearEquiv.ext fun _ => rfl

/-- Reordering carries each bidegree into itself. -/
theorem map_khReorder_khovanovHomologyPart_le (D : OrientedTangleDiagram []) (r j : ℤ) :
    (khovanovHomologyPart D Fin.instLinearOrder (so D) r j).map
        (khReorder so so' D r).toLinearMap ≤
      khovanovHomologyPart D Fin.instLinearOrder (so' D) r j := by
  have h := homologyPart_map_le_of_homogeneous (bracketMapReorderIso D (so D) (so' D)).hom _
    (bracketMap_f_mem_homogeneous (so D) (so' D) _ (isChainMap_cubeDelta_self D) 0 fun a a' =>
      (add_zero (LocalEquiv.grade D a - LocalEquiv.grade D a')).symm ▸ (by
        rcases eq_or_ne a a' with rfl | hne
        · rw [sub_self]
          exact cubeDelta_mem_homogeneous D.toTangleDiagram a a
        · rw [cubeDelta_of_ne _ hne]
          exact zero_mem _)) r
    (j - (r + (D.numPositive : ℤ) - D.numNegative))
  rw [sub_self, add_zero, add_zero] at h
  exact h

/-- Reordering keeps the bidegree. -/
theorem map_khReorder_khovanovHomologyPart (D : OrientedTangleDiagram []) (r j : ℤ) :
    (khovanovHomologyPart D Fin.instLinearOrder (so D) r j).map
        (khReorder so so' D r).toLinearMap =
      khovanovHomologyPart D Fin.instLinearOrder (so' D) r j := by
  refine le_antisymm (map_khReorder_khovanovHomologyPart_le so so' D r j) fun y hy =>
    ⟨(khReorder so so' D r).symm y, ?_, (khReorder so so' D r).apply_symm_apply y⟩
  rw [khReorder_symm]
  exact map_khReorder_khovanovHomologyPart_le so' so D r j ⟨y, hy, rfl⟩

/-- Reordering commutes with the maps of movies. -/
theorem homologyMap_khReorder {X Y : OrientedTangleDiagram []} (m : Movie X Y) (r : ℤ)
    (x : khTotal so X r) :
    (m.homologyMap khFunctor so' r).hom (khReorder so so' X r x) =
      khReorder so so' Y r ((m.homologyMap khFunctor so r).hom x) := by
  have h : m.map so' =
      (bracketMapReorderIso X (so X) (so' X)).inv ≫ m.map so ≫
        (bracketMapReorderIso Y (so Y) (so' Y)).hom := Movie.map_reorder so so' m
  have h' : (bracketMapReorderIso X (so X) (so' X)).hom ≫ m.map so' =
      m.map so ≫ (bracketMapReorderIso Y (so Y) (so' Y)).hom := by
    rw [h, Iso.hom_inv_id_assoc]
  have e := congrArg (fun f => (homology khFunctor r).map
    ((KomH.quotient (Mat_ (Cob3l 0))).map f)) h'
  simp only [Functor.map_comp] at e
  exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom e) x

/-- Read for other orders, the map of a cobordism is a sign times that of a presenting movie. -/
theorem DrawnRecord.exists_sign_khReorder_value {X Y : DrawnRecord}
    {S S' : Knot.LinkCobordism X.link Y.link} {m : Movie X.diagram Y.diagram}
    {J : List (Σ Z : Σ P : _root_.Diagram.PD, P.Orientation, Knot.Frame Z)}
    (hm : m.toKnot.Represents X.frame J Y.frame S') (hS : S'.IsotopicB S) :
    ∃ ε : ℤˣ, ∀ r (x : khTotal so X.diagram r),
      khReorder so so' Y.diagram r (DrawnRecord.value so X Y S r x) =
        (ε : ℤ) • (m.homologyMap khFunctor so' r).hom (khReorder so so' X.diagram r x) := by
  obtain ⟨ε, hε⟩ := DrawnRecord.exists_sign_value so hm hS
  refine ⟨ε, fun r x => ?_⟩
  refine Eq.trans ?_ (congrArg ((ε : ℤ) • ·) (homologyMap_khReorder so so' m r x)).symm
  rw [hε r]
  exact map_zsmul (khReorder so so' Y.diagram r) (ε : ℤ) _

end Lasagna

end
