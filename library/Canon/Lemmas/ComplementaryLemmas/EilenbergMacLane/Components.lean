import Canon.Lemmas.ComplementaryLemmas.EilenbergMacLane.CupMap
import Canon.Lemmas.ComplementaryLemmas.EilenbergMacLane.DoldKan

/-!
# The components of Eilenberg–MacLane spaces

The homotopy classes of maps from a point to the Eilenberg–MacLane space `K(A, d)` are the elements
of `A` for `d = 0`.  For `d > 0` there is only one.

## Main results

* `ComplementaryLemmas.EilenbergMacLane.bijective_pointClass`: the components of `K(A, 0)`.
* `ComplementaryLemmas.EilenbergMacLane.nonempty_unique_hom`: `K(A, d)` is connected for `d > 0`.
-/

open CategoryTheory Limits Simplicial AlgebraicTopology AlgebraicTopology.DoldKan Opposite
open InfinityCat
open DerivedGeometry (homotopyHom_edgeOfHom_eq_iff)

noncomputable section

namespace ComplementaryLemmas.EilenbergMacLane

variable {A : AddCommGrpCat.{0}} {P : InfinityCat.Kan.{0}}

/-- The constant cocycle of degree zero. -/
theorem sum_const (a : A) : ∑ i : Fin 2, (-1 : ℤ) ^ (i : ℕ) • a = 0 := by
  simp [Fin.sum_univ_two]

/-- The map to `K(A, 0)` with the value `a`. -/
def constMap (X : SSet.{0}) (a : A) : X ⟶ shiftedSpace A 0 :=
  (exists_universalCocycle_eq (X := X) (d := 0) (fun _ => a) fun _ => sum_const a).choose

/-- The cocycle of the map to `K(A, 0)` with the value `a` is constant. -/
theorem universalCocycle_constMap (X : SSet.{0}) (a : A) (x : X _⦋0⦌) :
    universalCocycle A 0 ((constMap X a).app _ x) = a :=
  (exists_universalCocycle_eq (X := X) (d := 0) (fun _ => a) fun _ => sum_const a).choose_spec x

/-- The class of the map from a space to `K(A, 0)` with the value `a`. -/
def pointClass (P : InfinityCat.Kan.{0}) (a : A) :
    homotopyObj (CoherentNerve.vertexOf P) ⟶
      homotopyObj (CoherentNerve.vertexOf (spaceKan (shifted A 0))) :=
  mapClass (Y := spaceKan (shifted A 0)) (constMap P.obj a)

/-- Homotopic maps to `K(A, 0)` are equal. -/
theorem eq_of_homotopy_zero {X : SSet.{0}} {f g : X ⟶ shiftedSpace A 0} (h : SSet.Homotopy f g) :
    f = g := by
  obtain ⟨h'⟩ := (nonempty_homotopy_iff ((adj.homEquiv _ _).symm f) ((adj.homEquiv _ _).symm g)).1
    ⟨by rwa [Equiv.apply_symm_apply, Equiv.apply_symm_apply]⟩
  exact (adj.homEquiv _ _).symm.injective (cocycle_injective (cocycle_eq_of_homotopy h'))

/-- The components of `K(A, 0)` are the elements of `A`. -/
theorem bijective_pointClass (hP : IsTerminal P.obj) :
    Function.Bijective (pointClass (A := A) P) := by
  have hx (x y : P.obj _⦋0⦌) : x = y :=
    SSet.yonedaEquiv.symm.injective (hP.hom_ext _ _)
  let x₀ : P.obj _⦋0⦌ := SSet.yonedaEquiv (hP.from Δ[0])
  refine ⟨fun a b h => ?_, fun c => ?_⟩
  · obtain ⟨H⟩ := (homotopyHom_edgeOfHom_eq_iff _ _).1 h
    rw [← universalCocycle_constMap P.obj a x₀, ← universalCocycle_constMap P.obj b x₀]
    exact congrArg (fun f : P.obj ⟶ shiftedSpace A 0 => universalCocycle A 0 (f.app _ x₀))
      (eq_of_homotopy_zero H)
  · obtain ⟨f, rfl⟩ := exists_mapClass_eq c
    refine ⟨universalCocycle A 0 (f.app _ x₀), congrArg (mapClass (Y := spaceKan (shifted A 0))) ?_⟩
    exact hom_ext_universalCocycle fun x => (universalCocycle_constMap _ _ x).trans
      (congrArg (fun y => universalCocycle A 0 (f.app _ y)) (hx x₀ x))

/-- The Dold–Kan simplicial set `K(A, d)` has one vertex for `d > 0`. -/
theorem subsingleton_eilenbergMacLane_zero (A : AddCommGrpCat.{0}) {d : ℕ} (hd : 0 < d) :
    Subsingleton ((SSet.eilenbergMacLane A d) _⦋0⦌) := by
  let L := (HomologicalComplex.single AddCommGrpCat.{0} (.down ℕ) d).obj A
  have h : IsZero ((Γ₀.obj L).obj (op ⦋0⦌)) := by
    rw [IsZero.iff_id_eq_zero]
    refine Sigma.hom_ext _ _ fun B => ?_
    have hB : B.1.unop.len = 0 := Nat.le_zero.1 (SimplexCategory.len_le_of_epi B.e)
    have : IsZero (L.X B.1.unop.len) :=
      HomologicalComplex.isZero_single_obj_X _ _ _ _ (by omega)
    exact this.eq_of_src _ _
  exact AddCommGrpCat.subsingleton_of_isZero h

/-- `K(A, d)` is connected for `d > 0`. -/
theorem nonempty_unique_hom (hP : IsTerminal P.obj) {d : ℕ} (hd : 0 < d) :
    Nonempty (Unique (homotopyObj (CoherentNerve.vertexOf P) ⟶
      homotopyObj (CoherentNerve.vertexOf (spaceKan (shifted A d))))) := by
  let L := (HomologicalComplex.single AddCommGrpCat.{0} (.down ℕ) d).obj A
  have hK : (SSet.eilenbergMacLane A d).KanComplex :=
    DerivedGeometry.kanComplex_simplicialAddCommGrp (Γ₀.obj L)
  let K : InfinityCat.Kan.{0} := ⟨SSet.eilenbergMacLane A d, hK⟩
  obtain ⟨e⟩ := nonempty_iso_eilenbergMacLane A d hK
  have := subsingleton_eilenbergMacLane_zero A hd
  have hf (f g : P.obj ⟶ K.obj) : f = g := by
    let p := hP.uniqueUpToIso SSet.stdSimplex.isTerminalObj₀
    exact (cancel_epi p.inv).1 (SSet.yonedaEquiv.injective (Subsingleton.elim _ _))
  have hs : Subsingleton (homotopyObj (CoherentNerve.vertexOf P) ⟶
      homotopyObj (CoherentNerve.vertexOf K)) := ⟨fun a b => by
    obtain ⟨f, rfl⟩ := exists_mapClass_eq a
    obtain ⟨g, rfl⟩ := exists_mapClass_eq b
    exact congrArg mapClass (hf f g)⟩
  exact ⟨{
    default := mapClass (Y := spaceKan (shifted A d)) (adj.homEquiv _ _ 0)
    uniq := fun a => (cancel_mono e.inv).1 (Subsingleton.elim _ _) }⟩

end ComplementaryLemmas.EilenbergMacLane
