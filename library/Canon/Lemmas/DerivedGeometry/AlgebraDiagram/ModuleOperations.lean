import Canon.Lemmas.DerivedGeometry.AlgebraDiagram.ModuleComplexes
import Canon.Lemmas.DerivedGeometry.VectRigid.FreeOperators
import Mathlib.LinearAlgebra.Multilinear.Basic

/-!
# Multilinear maps of modules as maps of tuples of complexes

Over a field a family of multilinear maps of modules, one for each position of the target of a
pointed map, is a map of the tuples of their complexes.

## Main definitions and results

* `DerivedGeometry.moduleTuple`, `DerivedGeometry.moduleTupleHom`
-/

universe u

open CategoryTheory InfinityCat DerivedGeometry.Koszul

namespace DerivedGeometry

variable {k : Type u} [Field k]

/-- A tuple of modules, as a tuple of complexes. -/
noncomputable abbrev moduleTuple (n : ℕ) (V : Fin n → ModuleCat.{u} k) :
    SemifreeOperators (groundAlgebra k) :=
  ⟨FinPtd.of.{u} n, fun a => moduleComplex (V a)⟩

/-- A homogeneous element of nonzero degree of the complex of a module vanishes. -/
theorem moduleComplex_val_eq_zero {V : ModuleCat.{u} k}
    {z : (moduleComplex V).toDGModule.Homog} (h : z.degree ≠ 0) : z.val = 0 :=
  eq_zero_of_mem_moduleComplex h z.mem

section Map

variable {p : ℕ} {V : Fin p → ModuleCat.{u} k} {W : ModuleCat.{u} k} {S : Finset (Fin p)}

/-- The elements listed by a tuple at the positions of `S`. -/
noncomputable def inputs (S : Finset (Fin p))
    (x : ∀ a, (moduleComplex (V a)).toDGModule.Homog) (a : S) : V a :=
  moduleOfCoords (V a) (x a).val

theorem inputs_slot {a : Fin p} (ha : a ∈ S) (x : ∀ b, (moduleComplex (V b)).toDGModule.Homog)
    (z : (moduleComplex (V a)).toDGModule.Homog) :
    inputs S (DGModule.slot x a z) =
      Function.update (inputs S x) ⟨a, ha⟩ (moduleOfCoords (V a) z.val) := by
  funext b
  by_cases hb : b = ⟨a, ha⟩
  · subst hb
    rw [Function.update_self]
    exact congrArg (fun y => moduleOfCoords (V a) (DGModule.Homog.val y)) (Function.update_self a z x)
  · rw [Function.update_of_ne hb]
    refine congrArg (fun y => moduleOfCoords (V b) (DGModule.Homog.val y)) ?_
    exact Function.update_of_ne (fun h => hb (Subtype.ext h)) z x

theorem multilinear_inputs_eq_zero (m : _root_.MultilinearMap k (fun a : S => V a) W) {a : Fin p}
    (ha : a ∈ S) {x : ∀ b, (moduleComplex (V b)).toDGModule.Homog} (h : (x a).degree ≠ 0) :
    m (inputs S x) = 0 :=
  m.map_coord_zero ⟨a, ha⟩ (by
    change moduleOfCoords (V a) (x a).val = 0
    rw [moduleComplex_val_eq_zero h, map_zero])

/-- A multilinear map of modules, as one of their complexes. -/
noncomputable def complexMap (m : _root_.MultilinearMap k (fun a : S => V a) W) :
    MultilinearMap (𝟙 (groundAlgebra k).obj) (fun a => (moduleComplex (V a)).toDGModule) S
      (moduleComplex W).toDGModule where
  toFun x := moduleToCoords W (m (inputs S x))
  mem' x := by
    by_cases h : ∃ a ∈ S, (x a).degree ≠ 0
    · obtain ⟨a, ha, h⟩ := h
      rw [multilinear_inputs_eq_zero m ha h, map_zero]
      exact zero_mem _
    · push Not at h
      rw [Finset.sum_eq_zero h]
      exact mem_moduleComplex_zero W _
  congr' h := congrArg (fun t => moduleToCoords W (m t)) (funext fun b =>
    congrArg (fun y => moduleOfCoords (V b) (DGModule.Homog.val y)) (h b b.2))
  map_add' {a} ha x n u v hu hv := by
    simp only [inputs_slot ha, map_add, m.map_update_add]
  map_smul' {a} ha x e r hr := by
    rw [inputs_slot ha]
    rcases eq_or_ne e 0 with rfl | he
    · rw [zero_mul, Int.negOnePow_zero, Units.val_one, one_smul]
      refine Eq.trans (congrArg (fun t => moduleToCoords W (m (Function.update (inputs S x)
        ⟨a, ha⟩ t))) (moduleOfCoords_smul (V a) (show k from r)
          (show Module.Free.ChooseBasisIndex k (V a) →₀ k from (x a).val))) ?_
      rw [m.map_update_smul]
      refine (congrArg (fun t => moduleToCoords W ((show k from r) • m t))
        (Function.update_eq_self (⟨a, ha⟩ : S) (inputs S x))).trans ?_
      exact map_smul (Module.Free.chooseBasis k W).repr (show k from r) _
    · have hr0 : r = 0 := eq_zero_of_mem_groundDeg k he hr
      subst hr0
      refine Eq.trans (?_ : _ = (0 : (moduleComplex W).toDGModule.carrier)) ?_
      · rw [m.map_coord_zero ⟨a, ha⟩, map_zero]
        rw [Function.update_self]
        exact (moduleOfCoords_smul (V a) (0 : k) _).trans (zero_smul k _)
      · exact (smul_zero _).symm.trans (congrArg (_ • ·)
          (zero_smul k (show Module.Free.ChooseBasisIndex k W →₀ k from
            moduleToCoords W (m (inputs S x)))).symm)
  d_apply' x := by
    rw [moduleComplex_d]
    refine (Finset.sum_eq_zero fun a ha => ?_).symm
    rw [inputs_slot ha, DGModule.Homog.boundary_val, moduleComplex_d, map_zero,
      m.map_update_zero, map_zero, smul_zero]

@[simp]
theorem complexMap_toFun (m : _root_.MultilinearMap k (fun a : S => V a) W)
    (x : ∀ a, (moduleComplex (V a)).toDGModule.Homog) :
    (complexMap m).toFun x = moduleToCoords W (m (inputs S x)) :=
  rfl

/-- A sign does not change a value that vanishes outside degree zero. -/
theorem crossing_smul_eq {q : ℕ} {G : Type*} [AddCommGroup G] (α : Fin p → Option (Fin q))
    (d : Fin p → ℤ) (z : G) (h : ∀ a ∈ S, d a ≠ 0 → z = 0) :
    ((crossing α S d).negOnePow : ℤ) • z = z := by
  by_cases h' : ∃ a ∈ S, d a ≠ 0
  · obtain ⟨a, ha, h'⟩ := h'
    rw [h a ha h', smul_zero]
  · push Not at h'
    rw [show crossing α S d = 0 from Finset.sum_eq_zero fun a ha =>
      Finset.sum_eq_zero fun b _ => by simp [h' a ha]]
    simp

end Map

section Hom

variable {n m : ℕ} {V : Fin n → ModuleCat.{u} k} {W : Fin m → ModuleCat.{u} k}
  (α : FinPtd.of.{u} n ⟶ FinPtd.of m)

/-- A family of multilinear maps of modules over a pointed map, as a map of tuples. -/
noncomputable def moduleTupleHom
    (μ : ∀ j, _root_.MultilinearMap k (fun a : fibre α j => V a) (W j)) :
    moduleTuple n V ⟶ moduleTuple m W :=
  ⟨{ algHom := 𝟙 _, indexHom := α, maps := fun j => complexMap (μ j) }, rfl⟩

@[simp]
theorem moduleTupleHom_toFun
    (μ : ∀ j, _root_.MultilinearMap k (fun a : fibre α j => V a) (W j)) (j : Fin m)
    (x : ∀ a, (moduleComplex (V a)).toDGModule.Homog) :
    ((moduleTupleHom α μ).1.maps j).toFun x = moduleToCoords (W j) (μ j (inputs _ x)) :=
  rfl

end Hom

/-- Maps of tuples of modules over one pointed map agree if their multilinear maps do. -/
theorem moduleTupleHom_congr {n m : ℕ} {V : Fin n → ModuleCat.{u} k}
    {W : Fin m → ModuleCat.{u} k} {α : FinPtd.of.{u} n ⟶ FinPtd.of m}
    {μ μ' : ∀ j, _root_.MultilinearMap k (fun a : fibre α j => V a) (W j)}
    (h : ∀ j v, μ j v = μ' j v) : moduleTupleHom α μ = moduleTupleHom α μ' :=
  congrArg (moduleTupleHom α) (funext fun j => _root_.MultilinearMap.ext (h j))

/-- The composite of maps of tuples, on a tuple, up to the sign of regrouping. -/
theorem moduleTuple_comp_toFun {X Y Z : SemifreeOperators (groundAlgebra k)} (F : X ⟶ Y)
    (G : Y ⟶ Z) (l : Fin Z.index.card) (x : ∀ a, ((X.obj a).toDGModule).Homog) :
    ((F ≫ G).1.maps l).toFun x =
      ((crossing F.1.indexHom (fibre (F.1.indexHom ≫ G.1.indexHom : X.index ⟶ Z.index) l)
        fun a => (x a).degree).negOnePow : ℤ) •
          (G.1.maps l).toFun fun b => (F.1.maps b).value x :=
  comp_maps_eq F G l x _ fun _ _ => ⟨rfl, rfl⟩

/-- **The composite of maps of tuples of modules** has the composite multilinear maps. -/
theorem moduleTupleHom_comp {n m l : ℕ} {V : Fin n → ModuleCat.{u} k}
    {W : Fin m → ModuleCat.{u} k} {Z : Fin l → ModuleCat.{u} k} {α : FinPtd.of.{u} n ⟶ FinPtd.of m}
    {β : FinPtd.of.{u} m ⟶ FinPtd.of l}
    (μ : ∀ j, _root_.MultilinearMap k (fun a : fibre α j => V a) (W j))
    (μ' : ∀ i, _root_.MultilinearMap k (fun b : fibre β i => W b) (Z i))
    (ν : ∀ i, _root_.MultilinearMap k (fun a : fibre (α ≫ β : FinPtd.of.{u} n ⟶ FinPtd.of l) i =>
      V a) (Z i))
    (h : ∀ i (v : ∀ a, V a), μ' i (fun b => μ b fun a => v a) = ν i fun a => v a) :
    moduleTupleHom α μ ≫ moduleTupleHom β μ' = moduleTupleHom (α ≫ β) ν := by
  refine Subtype.ext (ModuleTuple.Hom.ext (Category.id_comp _) rfl fun i x => ?_)
  refine (moduleTuple_comp_toFun (moduleTupleHom α μ) (moduleTupleHom β μ') i x).trans ?_
  have e : (fun b : fibre β i => moduleOfCoords (W b)
      (moduleToCoords (W b) (μ b (inputs (fibre α b) x)))) =
        fun b : fibre β i => μ b fun a => moduleOfCoords (V a.1) (x a.1).val :=
    funext fun b => moduleOfCoords_toCoords (W b) _
  change ((crossing α _ _).negOnePow : ℤ) • moduleToCoords (Z i) (μ' i fun b : fibre β i =>
      moduleOfCoords (W b) (moduleToCoords (W b) (μ b (inputs (fibre α b) x)))) =
    moduleToCoords (Z i) (ν i (inputs _ x))
  rw [e, h i fun a => moduleOfCoords (V a) (x a).val]
  exact crossing_smul_eq α _ _ fun a ha hne => by
    change moduleToCoords (Z i) (ν i (inputs _ x)) = 0
    rw [multilinear_inputs_eq_zero (ν i) ha hne, map_zero]

/-- The composite over a named composite of pointed maps. -/
theorem moduleTupleHom_comp_eq {n m l : ℕ} {V : Fin n → ModuleCat.{u} k}
    {W : Fin m → ModuleCat.{u} k} {Z : Fin l → ModuleCat.{u} k} {α : FinPtd.of.{u} n ⟶ FinPtd.of m}
    {β : FinPtd.of.{u} m ⟶ FinPtd.of l} {γ : FinPtd.of.{u} n ⟶ FinPtd.of l} (hγ : α ≫ β = γ)
    (μ : ∀ j, _root_.MultilinearMap k (fun a : fibre α j => V a) (W j))
    (μ' : ∀ i, _root_.MultilinearMap k (fun b : fibre β i => W b) (Z i))
    (ν : ∀ i, _root_.MultilinearMap k (fun a : fibre γ i => V a) (Z i))
    (h : ∀ i (v : ∀ a, V a), μ' i (fun b => μ b fun a => v a) = ν i fun a => v a) :
    moduleTupleHom α μ ≫ moduleTupleHom β μ' = moduleTupleHom γ ν := by
  subst hγ
  exact moduleTupleHom_comp μ μ' ν h

/-- A map of modules after a map of tuples to one module. -/
theorem moduleTupleHom_comp_moduleHomTuple {n : ℕ} {V : Fin n → ModuleCat.{u} k}
    {W W' : ModuleCat.{u} k} {α : FinPtd.of.{u} n ⟶ FinPtd.of 1}
    (μ : ∀ j : Fin 1, _root_.MultilinearMap k (fun a : fibre α j => V a) W) (f : W ⟶ W') :
    moduleTupleHom (W := fun _ => W) α μ ≫ moduleHomTuple f =
      moduleTupleHom (W := fun _ => W') α fun j => f.hom.compMultilinearMap (μ j) := by
  refine Subtype.ext (ModuleTuple.Hom.ext (Category.id_comp _) (Category.comp_id _) fun j x => ?_)
  refine (moduleTuple_comp_toFun (moduleTupleHom (W := fun _ => W) α μ) (moduleHomTuple f) j x).trans ?_
  change ((crossing α _ _).negOnePow : ℤ) • moduleToCoords W' (f.hom (moduleOfCoords W
      (moduleToCoords W (μ j (inputs (fibre α j) x))))) =
    moduleToCoords W' (f.hom (μ j (inputs (fibre α j) x)))
  rw [moduleOfCoords_toCoords]
  exact crossing_smul_eq _ _ _ fun a ha hne => by
    rw [multilinear_inputs_eq_zero (μ j) (S := fibre α j) ?_ hne, map_zero, map_zero]
    exact (congrArg (fun β => a ∈ fibre β j) (Category.comp_id α)).mp ha

end DerivedGeometry
