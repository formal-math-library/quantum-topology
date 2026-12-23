import Canon.AlgebraicTopology.Operad.Basic
import Canon.GroupTheory.Perm.Word
import Mathlib.Data.Fintype.Perm
import Mathlib.Topology.Connected.LocallyPathConnected


universe u v w

open scoped BigOperators

namespace Operad.Data

variable (C : Operad.Data.{v})

def pointOrUnit : (b : Bool) → C.ops (cond b 0 1)
  | true => (default : C.ops 0)
  | false => C.one

end Operad.Data

def DiscreteZerothHomotopy (X : Type u) [TopologicalSpace X] : Type u :=
  ZerothHomotopy X

instance DiscreteZerothHomotopy.instTopologicalSpace (X : Type u) [TopologicalSpace X] :
    TopologicalSpace (DiscreteZerothHomotopy X) :=
  ⊥

instance DiscreteZerothHomotopy.instDiscreteTopology (X : Type u) [TopologicalSpace X] :
    DiscreteTopology (DiscreteZerothHomotopy X) :=
  ⟨rfl⟩

namespace Operad.Data

variable (C : Operad.Data.{v})

noncomputable def pathComponents : Operad.Data.{v} where
  ops n := DiscreteZerothHomotopy (C.ops n)
  top _ := inferInstance
  uniqueZero := ⟨⟨.mk default⟩, fun a => (ZerothHomotopy.mk_surjective a).elim
    fun c hc => hc.symm.trans (congrArg _ (Subsingleton.elim c default))⟩
  one := .mk C.one
  relabel e a := .mk (C.relabel e (Quotient.out (s := pathSetoid _) a))
  comp js a b := .mk (C.comp js (Quotient.out (s := pathSetoid _) a)
    fun i => Quotient.out (s := pathSetoid _) (b i))
  continuous_relabel _ := continuous_of_discreteTopology
  continuous_comp _ := continuous_of_discreteTopology

def toPathComponents {j : ℕ} (c : C.ops j) : C.pathComponents.ops j :=
  ZerothHomotopy.mk c

end Operad.Data

namespace Operad

noncomputable def pathComponents (C : Operad.{v}) : Operad.{v} :=
  have relabel_mk : ∀ {m n : ℕ} (e : Fin m ≃ Fin n) (c : C.ops m),
      C.toData.pathComponents.relabel e (ZerothHomotopy.mk c) =
        ZerothHomotopy.mk (C.relabel e c) := fun e c =>
    Quotient.sound (s := pathSetoid _)
      ((Quotient.mk_out (s := pathSetoid _) c).map (C.continuous_relabel e))
  have comp_mk : ∀ {k : ℕ} (js : Fin k → ℕ) (c : C.ops k) (d : ∀ i, C.ops (js i)),
      C.toData.pathComponents.comp js (ZerothHomotopy.mk c) (fun i => ZerothHomotopy.mk (d i)) =
        ZerothHomotopy.mk (C.comp js c d) := fun js c d =>
    Quotient.sound (s := pathSetoid _)
      ((Joined.prod (Quotient.mk_out (s := pathSetoid _) c)
        (Joined.pi fun i => Quotient.mk_out (s := pathSetoid _) (d i))).map
          (C.continuous_comp js))
  { toData := C.toData.pathComponents
    relabel_refl := fun a => by
      obtain ⟨c, rfl⟩ := ZerothHomotopy.mk_surjective a
      rw [relabel_mk, C.relabel_refl]
    relabel_trans := fun e f a => by
      obtain ⟨c, rfl⟩ := ZerothHomotopy.mk_surjective a
      simp only [relabel_mk, C.relabel_trans]
      rfl
    one_comp := fun a => by
      obtain ⟨c, rfl⟩ := ZerothHomotopy.mk_surjective a
      exact (comp_mk _ C.one fun _ => c).trans
        ((congrArg ZerothHomotopy.mk (C.one_comp c)).trans (relabel_mk _ c).symm)
    comp_one := fun a => by
      obtain ⟨c, rfl⟩ := ZerothHomotopy.mk_surjective a
      exact (comp_mk _ c fun _ => C.one).trans
        ((congrArg ZerothHomotopy.mk (C.comp_one c)).trans (relabel_mk _ c).symm)
    comp_assoc := fun js ls a d e => by
      obtain ⟨c, rfl⟩ := ZerothHomotopy.mk_surjective a
      obtain ⟨d, rfl⟩ : ∃ d' : ∀ i, C.ops (js i), (fun i => ZerothHomotopy.mk (d' i)) = d :=
        ⟨fun i => Quotient.out (s := pathSetoid _) (d i), funext fun i => Quotient.out_eq _⟩
      obtain ⟨e, rfl⟩ : ∃ e' : ∀ m, C.ops (ls m), (fun m => ZerothHomotopy.mk (e' m)) = e :=
        ⟨fun m => Quotient.out (s := pathSetoid _) (e m), funext fun m => Quotient.out_eq _⟩
      simp only [comp_mk, relabel_mk, C.comp_assoc]
      rfl
    comp_relabel_left := fun e js a d => by
      obtain ⟨c, rfl⟩ := ZerothHomotopy.mk_surjective a
      obtain ⟨d, rfl⟩ : ∃ d' : ∀ i, C.ops (js i), (fun i => ZerothHomotopy.mk (d' i)) = d :=
        ⟨fun i => Quotient.out (s := pathSetoid _) (d i), funext fun i => Quotient.out_eq _⟩
      simp only [comp_mk, relabel_mk, C.comp_relabel_left]
      rfl
    comp_relabel_right := fun js js' τ a d => by
      obtain ⟨c, rfl⟩ := ZerothHomotopy.mk_surjective a
      obtain ⟨d, rfl⟩ : ∃ d' : ∀ i, C.ops (js i), (fun i => ZerothHomotopy.mk (d' i)) = d :=
        ⟨fun i => Quotient.out (s := pathSetoid _) (d i), funext fun i => Quotient.out_eq _⟩
      simp only [comp_mk, relabel_mk, C.comp_relabel_right]
      rfl }

def toPathComponentsHom (C : Operad.{v}) [∀ n, LocallyPathConnectedSpace (C.ops n)] :
    C.Hom C.pathComponents where
  app n := ⟨ZerothHomotopy.mk, by
    have : DiscreteTopology (C.pathComponents.ops n) :=
      inferInstanceAs (DiscreteTopology (DiscreteZerothHomotopy (C.ops n)))
    refine continuous_discrete_rng.2 fun b => ?_
    obtain ⟨x, rfl⟩ := ZerothHomotopy.mk_surjective b
    exact (ZerothHomotopy.preimage_singleton_eq_pathComponent x).symm ▸ IsOpen.pathComponent x⟩
  map_one := rfl
  map_relabel e c := (Quotient.sound (s := pathSetoid _)
    ((Quotient.mk_out (s := pathSetoid _) c).map (C.continuous_relabel e))).symm
  map_comp js c d := (Quotient.sound (s := pathSetoid _)
    ((Joined.prod (Quotient.mk_out (s := pathSetoid _) c)
      (Joined.pi fun i => Quotient.mk_out (s := pathSetoid _) (d i))).map
        (C.continuous_comp js))).symm

/-- The associative operad `M`: `M(n)` is the symmetric group on `n` letters with the discrete
topology, and `γ(o; p)` puts the blocks in the order of `o` and keeps the order of `p i` inside
the `i`-th block, so that composites of identities are identities and both equivariance laws hold.

See more: may-geometry-iterated-loop-spaces p.15
Convention: `o` is recorded by its word `o 0 ⋯ o (n-1)`, the inverse of May's permutation. So renaming letters by `e` is `e * o`, and May's right action `τ ↦ τσ` is `relabel σ⁻¹` on these inverses, right multiplication again. -/
def associative : Operad.{0} where
  ops n := Equiv.Perm (Fin n)
  top _ := ⊥
  one := 1
  relabel e o := Equiv.Perm.ofWord _ ((List.isWord_ofFn o).map e)
  comp js o p := Equiv.Perm.ofWord _
    ((List.isWord_ofFn o).wordComp js fun i => List.isWord_ofFn (p i))
  continuous_relabel _ := by
    let _ : ∀ n, TopologicalSpace (Equiv.Perm (Fin n)) := fun _ => ⊥
    have : ∀ n, DiscreteTopology (Equiv.Perm (Fin n)) := fun _ => ⟨rfl⟩
    exact continuous_of_discreteTopology
  continuous_comp _ := by
    let _ : ∀ n, TopologicalSpace (Equiv.Perm (Fin n)) := fun _ => ⊥
    have : ∀ n, DiscreteTopology (Equiv.Perm (Fin n)) := fun _ => ⟨rfl⟩
    exact continuous_of_discreteTopology
  relabel_refl _ := Equiv.Perm.ext_ofFn (by
    simp only [Equiv.Perm.ofFn_ofWord, Equiv.coe_refl, List.map_id])
  relabel_trans _ _ _ := Equiv.Perm.ext_ofFn (by
    simp only [Equiv.Perm.ofFn_ofWord, Equiv.coe_trans, List.map_map])
  one_comp _ := Equiv.Perm.ext_ofFn (by
    rw [Equiv.Perm.ofFn_ofWord, Equiv.Perm.ofFn_ofWord]
    simp only [List.wordComp, List.map_ofFn, Equiv.Perm.coe_one, List.ofFn_succ, Fin.isValue,
      id_eq, List.ofFn_zero, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      Equiv.coe_trans]
    rfl)
  comp_one _ := Equiv.Perm.ext_ofFn (by
    rw [Equiv.Perm.ofFn_ofWord, Equiv.Perm.ofFn_ofWord]
    simp only [List.wordComp, Equiv.Perm.coe_one, List.ofFn_succ, Fin.isValue, id_eq,
      List.ofFn_zero, List.map_cons, List.map_nil, Equiv.coe_trans]
    rw [← List.map_eq_flatMap, List.map_ofFn, List.map_ofFn]
    rfl)
  comp_assoc _ _ _ _ _ := Equiv.Perm.ext_ofFn (by
    simp only [Equiv.Perm.ofFn_ofWord, List.wordComp, List.flatMap_assoc, List.flatMap_map,
      List.map_flatMap, List.map_map]
    refine List.flatMap_congr fun i _ => List.flatMap_congr fun l _ => ?_
    refine List.map_congr_left fun t _ => ?_
    simp only [Function.comp_apply, Equiv.coe_trans, Equiv.symm_apply_apply,
      Equiv.sigmaCongrRight_apply, Equiv.sigmaCongrLeft_apply]
    rfl)
  comp_relabel_left _ _ _ _ := Equiv.Perm.ext_ofFn (by
    simp only [Equiv.Perm.ofFn_ofWord, List.wordComp, List.flatMap_map, List.map_flatMap,
      List.map_map]
    refine List.flatMap_congr fun i _ => List.map_congr_left fun t _ => ?_
    simp only [Function.comp_apply, Equiv.coe_trans, Equiv.symm_apply_apply,
      Equiv.sigmaCongrLeft_apply])
  comp_relabel_right _ _ _ _ _ := Equiv.Perm.ext_ofFn (by
    simp only [Equiv.Perm.ofFn_ofWord, List.wordComp, List.map_flatMap, List.map_map]
    refine List.flatMap_congr fun i _ => List.map_congr_left fun t _ => ?_
    simp only [Function.comp_apply, Equiv.coe_trans, Equiv.symm_apply_apply,
      Equiv.sigmaCongrRight_apply])

instance associative.instGroupOps (n : ℕ) : Group (associative.ops n) :=
  inferInstanceAs (Group (Equiv.Perm (Fin n)))

instance associative.instEquivLikeOps (n : ℕ) : EquivLike (associative.ops n) (Fin n) (Fin n) :=
  inferInstanceAs (EquivLike (Equiv.Perm (Fin n)) (Fin n) (Fin n))

instance associative.instDecidableEqOps (n : ℕ) : DecidableEq (associative.ops n) :=
  inferInstanceAs (DecidableEq (Equiv.Perm (Fin n)))

instance associative.instFintypeOps (n : ℕ) : Fintype (associative.ops n) :=
  inferInstanceAs (Fintype (Equiv.Perm (Fin n)))

def comm : Operad.{0} where
  ops _ := PUnit
  one := PUnit.unit
  relabel _ _ := PUnit.unit
  comp _ _ _ := PUnit.unit
  continuous_relabel _ := continuous_const
  continuous_comp _ := continuous_const
  relabel_refl _ := rfl
  relabel_trans _ _ _ := rfl
  one_comp _ := rfl
  comp_one _ := rfl
  comp_assoc _ _ _ _ _ := rfl
  comp_relabel_left _ _ _ _ := rfl
  comp_relabel_right _ _ _ _ _ := rfl

end Operad
