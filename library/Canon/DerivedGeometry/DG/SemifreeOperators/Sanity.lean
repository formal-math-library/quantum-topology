import Canon.DerivedGeometry.DG.GroundAlgebra
import Canon.DerivedGeometry.DG.SemifreeOperators
import Canon.Lemmas.DerivedGeometry.DG.SemifreeTensorLift
import Canon.Lemmas.DerivedGeometry.DGModule.BaseChangeQuasiIso
import Canon.Lemmas.DerivedGeometry.DGModule.StrictPairs
import Canon.Lemmas.DerivedGeometry.DGModule.TupleTwoOutOfThree

/-!
# Checks of the operator category of semifree modules

* A map from a tuple to one module is a map out of the tensor product of the modules at the
  positions that it keeps, and a map into a tuple is a family of maps into its modules.
* Composites have Koszul signs: exchanging two odd generators changes the sign of a product.
* Over the ground ring the multiplication of two copies of the unit is a map to one copy along the
  fold of two points, which takes the generators to the generator.
* Quasi-isomorphisms satisfy two out of three.  The zero endomorphism of a contractible module is
  one without being an isomorphism, and that of the unit is none.
-/

namespace DerivedGeometry.SemifreeOperatorsSanity

universe u

open CategoryTheory Simplicial Opposite InfinityCat

variable (k : Type u) [CommRing k]

/-- The tuple of `m` copies of a semifree module over the ground ring. -/
abbrev copies (M : SemifreeModule (groundAlgebra k).obj) (m : ℕ) :
    SemifreeOperators (groundAlgebra k) :=
  ⟨FinPtd.of m, fun _ => M⟩

/-- The unit over the ground ring. -/
noncomputable abbrev unitModule : SemifreeModule (groundAlgebra k).obj :=
  SemifreeModule.unit (groundAlgebra k).obj

/-- The zero module over the ground ring: semifree on no generator. -/
noncomputable abbrev zeroModule : SemifreeModule (groundAlgebra k).obj :=
  SemifreeModule.free (groundAlgebra k).obj fun i : PEmpty.{u + 1} => i.elim

/-- A free module with zero differential over the ground ring has no differential. -/
theorem free_d_eq_zero {ι : Type u} (deg : ι → ℤ)
    (x : (SemifreeModule.free (groundAlgebra k).obj deg).toDGModule.carrier) :
    (SemifreeModule.free (groundAlgebra k).obj deg).toDGModule.d x = 0 := by
  show SemifreeModule.extendD _ _ (x : ι →₀ k) = 0
  induction (x : ι →₀ k) using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => exact (map_add _ x y).trans (by rw [hx, hy, add_zero])
  | single i c =>
    refine (SemifreeModule.extendD_single _ i c).trans ?_
    rw [show (groundAlgebra k).obj.d c = 0 from rfl]
    exact Finsupp.ext fun j => show (Finsupp.single i (0 : k)) j + _ * (0 : k) = 0 by simp

/-- The coefficient of the generator in an element of the unit. -/
noncomputable def coeff (x : (unitModule k).toDGModule.Homog) : k :=
  (show PUnit.{u + 1} →₀ k from x.val) PUnit.unit

/-- An element of the unit over the ground ring outside degree zero is zero. -/
theorem coeff_eq_zero {x : (unitModule k).toDGModule.Homog} (h : x.degree ≠ 0) :
    coeff k x = 0 :=
  eq_zero_of_mem_groundDeg k (show x.degree - 0 ≠ 0 by simpa using h) (x.mem PUnit.unit)

/-- The multiplication of two elements of the unit. -/
noncomputable def product : MultilinearMap (𝟙 (groundAlgebra k).obj)
    (fun _ : Fin 2 => (unitModule k).toDGModule) Finset.univ (unitModule k).toDGModule where
  toFun x := Finsupp.single PUnit.unit (coeff k (x 0) * coeff k (x 1) : k)
  mem' x := (unitModule k).single_mem (m := ∑ a, (x a).degree)
    (SetLike.GradedMul.mul_mem (show coeff k (x 0) ∈ groundDeg k (x 0).degree from
      (sub_zero (x 0).degree) ▸ (x 0).mem PUnit.unit)
      (show coeff k (x 1) ∈ groundDeg k (x 1).degree from
      (sub_zero (x 1).degree) ▸ (x 1).mem PUnit.unit) |>
        fun h => (Fin.sum_univ_two fun a => (x a).degree) ▸ h) (add_zero _)
  congr' h := by rw [h 0 (Finset.mem_univ _), h 1 (Finset.mem_univ _)]
  map_add' {a} _ x n u v hu hv := by
    refine Eq.trans (congrArg (Finsupp.single PUnit.unit) ?_) (Finsupp.single_add _ _ _)
    fin_cases a
    · simp [coeff, DGModule.slot]; exact add_mul _ _ _
    · simp [coeff, DGModule.slot]; exact mul_add _ _ _
  map_smul' {a} _ x e r hr := by
    by_cases he : e = 0
    · subst he
      rw [zero_mul, Int.negOnePow_zero, Units.val_one, one_smul]
      refine Eq.trans ?_ ((Finsupp.smul_single (R := k) (M := k) r PUnit.unit _).symm)
      refine congrArg (Finsupp.single PUnit.unit) ?_
      fin_cases a
      · simp [coeff, DGModule.slot]; exact mul_assoc (r : k) _ _
      · simp [coeff, DGModule.slot]; exact mul_left_comm (coeff k (x 0)) (r : k) _
    · have h0 : (r : k) = 0 := eq_zero_of_mem_groundDeg k he hr
      have hz : coeff k ((x a).smul r hr) = 0 := by
        show (r : k) * _ = 0
        rw [h0, zero_mul]
      refine Eq.trans (Eq.trans (congrArg (Finsupp.single PUnit.unit) (show _ = (0 : k) from ?_))
        (Finsupp.single_zero _)) (Finsupp.ext fun i => ?_).symm
      · fin_cases a <;> simp_all [DGModule.slot]
      · refine Eq.trans (congrArg
          (((e * Koszul.before Finset.univ a fun b => (x b).degree).negOnePow : ℤ) • ·)
          (show (r : k) * _ = (0 : k) by rw [h0, zero_mul])) ?_
        exact smul_zero _
  d_apply' x := by
    refine (free_d_eq_zero k _ _).trans (Finset.sum_eq_zero fun a _ => ?_).symm
    have hz : coeff k (x a).boundary = 0 := by
      show (show PUnit.{u + 1} →₀ k from (unitModule k).toDGModule.d (x a).val) PUnit.unit = 0
      exact congrArg (fun y : PUnit.{u + 1} →₀ k => y PUnit.unit) (free_d_eq_zero k _ (x a).val)
    have h0 : coeff k (DGModule.slot x a (x a).boundary 0) *
        coeff k (DGModule.slot x a (x a).boundary 1) = 0 := by
      fin_cases a <;> simp_all [DGModule.slot]
    rw [h0]
    refine Finsupp.ext fun i => ?_
    show ((Koszul.before Finset.univ a fun b => (x b).degree).negOnePow : ℤ) •
      (Finsupp.single PUnit.unit (0 : k)) i = (0 : k)
    simp
    rfl

/-- The multiplication of two copies of the unit, along the fold of two points. -/
noncomputable def productHom : copies k (unitModule k) 2 ⟶ copies k (unitModule k) 1 :=
  ⟨⟨𝟙 _, FinPtd.fold.{u} 2, fun j => (fibre_fold.{u} 2 j).symm ▸ product k⟩, rfl⟩

/-- The product of the generator with itself is the generator. -/
theorem productHom_gen (j : Fin 1) : ((productHom k).1.maps j).toFun
    (fun _ : Fin 2 => (unitModule k).gen PUnit.unit) = ((unitModule k).gen PUnit.unit).val := by
  refine (congrFun (MultilinearMap.toFun_eqRec (fibre_fold.{u} 2 j).symm (product k)) _).trans ?_
  have h : coeff k ((unitModule k).gen PUnit.unit) = 1 := Finsupp.single_eq_same
  exact congrArg (Finsupp.single PUnit.unit) ((congrArg₂ (· * ·) h h).trans (one_mul 1))

/-- A tuple lies over the pointed set of its positions. -/
theorem toNFin_vertex {R : CommDGAlgCat.{u} k} (X : SemifreeOperators R) :
    (SemifreeOperators.toNFin R).app (op ⦋0⦌) (ComposableArrows.mk₀ X) =
      NFin.pt.{u + 1} X.index.card :=
  ComposableArrows.ext₀ rfl

/-- The multiplication lies over the fold of two points, and not over a projection. -/
theorem toNFin_product :
    (SemifreeOperators.toNFin (groundAlgebra k)).app (op ⦋1⦌)
        (ComposableArrows.mk₁ (productHom k)) =
      ComposableArrows.mk₁ (X₀ := FinPtd.of.{u + 1} 2) (X₁ := FinPtd.of.{u + 1} 1)
        (fun _ => some 0) := by
  refine ComposableArrows.ext₁ rfl rfl ?_
  exact ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- The identity of a tuple is a quasi-isomorphism. -/
theorem id_mem_quasiIsos {R : CommDGAlgCat.{u} k} (X : SemifreeOperators R) :
    ComposableArrows.mk₁ (𝟙 X) ∈ SemifreeOperators.quasiIsos R := by
  show ModuleTuple.IsQuasiIso (𝟙 X.toModuleTuple)
  refine ⟨inferInstanceAs (IsIso (𝟙 X.index)), fun a j h n => ?_⟩
  obtain rfl : a = j := Option.some_injective _ h
  have hs : ∀ (x : (X.toModuleTuple.obj a).carrier) (hx : x ∈ (X.toModuleTuple.obj a).deg n),
      MultilinearMap.single ((𝟙 X.toModuleTuple : X.toModuleTuple ⟶ _).maps a) a n x hx = x :=
    fun x hx => by
      exact congrArg (DGModule.Homog.val (M := X.toModuleTuple.obj a))
        (Function.update_self (β := fun b => (X.toModuleTuple.obj b).Homog) a ⟨n, x, hx⟩ _)
  refine ⟨fun y hy => ⟨y, hy, ?_⟩, fun x hx hx' => ?_⟩
  · rw [hs, sub_self]
    exact zero_mem _
  · rwa [hs] at hx'

/-- The endomorphism of a tuple that is zero at every position. -/
noncomputable def zeroEnd {R : CommDGAlgCat.{u} k} (X : SemifreeOperators R) : X ⟶ X :=
  ⟨{ algHom := 𝟙 _
     indexHom := 𝟙 _
     maps := fun _ =>
      { toFun := fun _ => 0
        mem' := fun _ => zero_mem _
        congr' := fun _ => rfl
        map_add' := fun _ _ _ _ _ _ _ => (add_zero _).symm
        map_smul' := fun _ _ _ _ _ => by simp
        d_apply' := fun _ => by simp } }, rfl⟩

/-- The zero endomorphism of the zero module is a quasi-isomorphism. -/
theorem zeroEnd_zero_mem_quasiIsos :
    ComposableArrows.mk₁ (zeroEnd k (copies k (zeroModule k) 1)) ∈
      SemifreeOperators.quasiIsos (groundAlgebra k) := by
  have hs : ∀ x : PEmpty.{u + 1} →₀ k, x = 0 := fun x => Finsupp.ext fun i => i.elim
  show ModuleTuple.IsQuasiIso (zeroEnd k (copies k (zeroModule k) 1)).1
  refine ⟨inferInstanceAs (IsIso (𝟙 (FinPtd.of 1 : FinPtd.{u}))), fun _ _ _ n =>
    ⟨fun y hy => ⟨0, zero_mem _, ?_⟩, fun x _ _ => ?_⟩⟩
  · obtain rfl := hs y
    show (0 : PEmpty.{u + 1} →₀ k) - 0 ∈ _
    rw [sub_zero]
    exact zero_mem _
  · obtain rfl := hs x
    exact zero_mem _

/-- The zero endomorphism of the unit over a nonzero ground ring is no quasi-isomorphism. -/
theorem zeroEnd_unit_not_mem_quasiIsos [Nontrivial k] :
    ComposableArrows.mk₁ (zeroEnd k (copies k (unitModule k) 1)) ∉
      SemifreeOperators.quasiIsos (groundAlgebra k) := by
  intro h'
  have h := (show ModuleTuple.IsQuasiIso (zeroEnd k (copies k (unitModule k) 1)).1 from h').2
  have hy : (Finsupp.single PUnit.unit (1 : k) : (unitModule k).toDGModule.carrier) ∈
      (unitModule k).toDGModule.cycles 0 :=
    ⟨(unitModule k).single_mem (show (1 : k) ∈ groundDeg k 0 by simp [groundDeg]) (add_zero _),
      free_d_eq_zero k _ _⟩
  obtain ⟨x, hx, y, -, e⟩ := (h (0 : Fin 1) (0 : Fin 1) rfl 0).1 _ hy
  have e' : (0 : PUnit.{u + 1} →₀ k) = 0 - Finsupp.single PUnit.unit (1 : k) :=
    (free_d_eq_zero k _ y).symm.trans e
  simp at e'

/-- The map from two zero modules to one that forgets the second. -/
noncomputable def forget : copies k (zeroModule k) 2 ⟶ copies k (zeroModule k) 1 :=
  ⟨{ algHom := 𝟙 _
     indexHom := fun a : Fin 2 => if a = 0 then some (0 : Fin 1) else none
     maps := fun _ =>
      { toFun := fun _ => 0
        mem' := fun _ => zero_mem _
        congr' := fun _ => rfl
        map_add' := fun _ _ _ _ _ _ _ => (add_zero _).symm
        map_smul' := fun _ _ _ _ _ => by simp
        d_apply' := fun _ => by simp } }, rfl⟩

/-- A map may forget a position: some map of two zero modules to one keeps the first alone. -/
theorem exists_map_forgetting :
    ∃ G : copies k (zeroModule k) 2 ⟶ copies k (zeroModule k) 1,
      ((SemifreeOperators.toFinPtd (groundAlgebra k)).map G :
        Fin 2 → Option (Fin 1)) (1 : Fin 2) = none :=
  ⟨forget k, rfl⟩

/-- Forgetting a position is no quasi-isomorphism, even between zero modules. -/
theorem forget_not_mem_quasiIsos :
    ComposableArrows.mk₁ (forget k) ∉ SemifreeOperators.quasiIsos (groundAlgebra k) := by
  intro h'
  obtain ⟨g, hg, -⟩ := (show ModuleTuple.IsQuasiIso (forget k).1 from h').1
  have h := congrFun hg (1 : Fin 2)
  simp [CategoryStruct.comp, CategoryStruct.id, forget] at h

/-- The empty tuple, the unit of the tensor product, is an object. -/
theorem exists_index_card_eq_zero (R : CommDGAlgCat.{u} k) :
    ∃ X : SemifreeOperators R, X.index.card = 0 :=
  ⟨⟨FinPtd.of 0, fun a => Fin.elim0 (show Fin 0 from a)⟩, rfl⟩

section Laws

variable {k} {R : CommDGAlgCat.{u} k}

/-- A map from a tuple to one module is a map out of the tensor product of the modules at the
positions that it does not forget. -/
theorem existsUnique_tensor {X : SemifreeOperators R} {N : SemifreeModule R.obj}
    (F : X ⟶ ⟨FinPtd.of 1, fun _ => N⟩) :
    ∃! f : (semifreeTensor (𝟙 R.obj) X.obj (Koszul.fibre F.1.indexHom (0 : Fin 1))).toDGModule ⟶
        N.toDGModule,
      ∀ x, (F.1.maps (0 : Fin 1)).toFun x = f.toLinearMap ((semifreeTensorMap _ _ _).toFun x) := by
  obtain ⟨⟨φ, α, maps⟩, h⟩ := F
  obtain rfl : φ = 𝟙 R := h
  obtain ⟨f, hf⟩ := exists_semifreeTensor_liftAlong (φ := 𝟙 R.obj) (M := X.obj) (maps (0 : Fin 1))
  exact ⟨f, fun x => (hf x).symm, fun g hg =>
    semifreeTensor_hom_ext_genTuple fun i => (hg _).symm.trans (hf _).symm⟩

/-- Quasi-isomorphisms satisfy two out of three. -/
theorem quasiIsos_twoOutOfThree {X Y Z : SemifreeOperators R} (F : X ⟶ Y) (G : Y ⟶ Z) :
    (ComposableArrows.mk₁ F ∈ SemifreeOperators.quasiIsos R →
      ComposableArrows.mk₁ G ∈ SemifreeOperators.quasiIsos R →
        ComposableArrows.mk₁ (F ≫ G) ∈ SemifreeOperators.quasiIsos R) ∧
    (ComposableArrows.mk₁ F ∈ SemifreeOperators.quasiIsos R →
      ComposableArrows.mk₁ (F ≫ G) ∈ SemifreeOperators.quasiIsos R →
        ComposableArrows.mk₁ G ∈ SemifreeOperators.quasiIsos R) ∧
    (ComposableArrows.mk₁ G ∈ SemifreeOperators.quasiIsos R →
      ComposableArrows.mk₁ (F ≫ G) ∈ SemifreeOperators.quasiIsos R →
        ComposableArrows.mk₁ F ∈ SemifreeOperators.quasiIsos R) :=
  ⟨fun hF hG => ModuleTuple.IsQuasiIso.comp hF hG F.2 G.2,
    fun hF hFG => ModuleTuple.IsQuasiIso.of_precomp hF hFG F.2 G.2,
    fun hG hFG => ModuleTuple.IsQuasiIso.of_postcomp hG hFG F.2 G.2⟩

variable (R) in
/-- The cone of the identity of the unit, with generators `a` and `b` and `d b = a`. -/
noncomputable abbrev contractible : SemifreeModule R.obj :=
  SemifreeModule.cone (𝟙 (SemifreeModule.unit R.obj).toDGModule)

/-- It has a non-zero differential. -/
theorem d_contractible_gen :
    (contractible R).toDGModule.d ((contractible R).gen (.inr PUnit.unit)).val =
      ((contractible R).gen (.inl PUnit.unit)).val := by
  let U := SemifreeModule.unit R.obj
  refine (SemifreeModule.d_gen (M := contractible R) _).trans ?_
  exact (congrArg₂ (fun a b : U.basis ⊕ U.basis →₀ R.obj.carrier => a - b)
    Finsupp.mapDomain_single (map_zero SemifreeModule.coneShift)).trans (sub_zero _)

/-- A quasi-isomorphism need not be an isomorphism: the zero map of a contractible module. -/
theorem exists_quasiIso_not_isIso [Nontrivial R.obj.carrier] :
    ∃ (X : SemifreeOperators R) (F : X ⟶ X),
      ComposableArrows.mk₁ F ∈ SemifreeOperators.quasiIsos R ∧ ¬ IsIso F := by
  let C := contractible R
  let X : SemifreeOperators R := ⟨FinPtd.of 1, fun _ => C⟩
  have hb (n : ℤ) (z : C.toDGModule.carrier) (hz : z ∈ C.toDGModule.cycles n) :
      z ∈ C.toDGModule.boundaries n :=
    SemifreeModule.mem_boundaries_cone _
      (DGModule.quasiIsomorphisms_of_bijective Function.bijective_id fun _ y hy => ⟨y, hy, rfl⟩) hz
  refine ⟨X, zeroEnd k X, ⟨inferInstanceAs (IsIso (𝟙 X.index)), fun _ _ _ n =>
    ⟨fun y hy => ⟨0, zero_mem _, hb n _ (sub_mem (zero_mem _) hy)⟩, fun x hx _ => hb n x hx⟩⟩,
    fun h => ?_⟩
  let x : ∀ _ : Fin 1, C.toDGModule.Homog := fun _ => C.gen (.inl PUnit.unit)
  have e : ((inv (zeroEnd k X) ≫ zeroEnd k X).1.maps (0 : Fin 1)).toFun x = (x 0).val :=
    congrArg (fun F : X ⟶ X => (F.1.maps (0 : Fin 1)).toFun x) (IsIso.inv_hom_id (zeroEnd k X))
  have e₀ : (0 : C.basis →₀ R.obj.carrier) = Finsupp.single (.inl PUnit.unit) 1 :=
    (smul_zero (A := C.toDGModule.carrier) _).symm.trans e
  exact one_ne_zero (α := R.obj.carrier) ((Finsupp.single_eq_zero.1 e₀.symm))

end Laws

section Tuples

variable {k : Type u} [CommRing k] {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}

/-- Inert maps: a map into a tuple is a family of maps, one into each of its modules. -/
theorem existsUnique_components {X Y : SemifreeOperators R.1} (α : X.index ⟶ Y.index)
    (F : ∀ j, X ⟶ oneOperators R (Y.obj j))
    (hF : ∀ j, (F j).1.indexHom = α ≫ FinPtd.rho.{u} Y.index.card j) :
    ∃! G : X ⟶ Y, G.1.indexHom = α ∧ ∀ j, G ≫ tupleProjection Y j = F j := by
  refine ⟨tupleHom α F hF, ⟨rfl, tupleHom_comp_tupleProjection α F hF⟩, fun G hG => ?_⟩
  refine Subtype.ext (ModuleTuple.Hom.ext G.2 hG.1 fun j x => ?_)
  refine (comp_tupleProjection_maps G j x).symm.trans (Eq.trans ?_ (tupleHom_maps α F hF j x).symm)
  rw [hG.2 j]

/-- The free module on one generator of degree one. -/
noncomputable abbrev oddModule (R : CommDGAlgCat.{u} k) : SemifreeModule R.obj :=
  SemifreeModule.free R.obj fun _ : PUnit.{u + 1} => 1

/-- Composites have Koszul signs: exchanging two odd generators changes the sign of a product. -/
theorem swap_comp_odd {N : SemifreeModule R.1.obj}
    (F : pairTuple (oddModule R.1) (oddModule R.1) ⟶ oneOperators R N)
    (hF : F.1.indexHom = FinPtd.fold.{u} 2)
    (x : ∀ c, ((pairTuple (oddModule R.1) (oddModule R.1)).obj c).toDGModule.Homog)
    (h₀ : x 0 = (oddModule R.1).gen PUnit.unit) (h₁ : x 1 = (oddModule R.1).gen PUnit.unit) :
    ((swapPairHom _ _ ≫ F).1.maps (0 : Fin 1)).toFun x = -(F.1.maps (0 : Fin 1)).toFun x := by
  refine (swapPairHom_comp_apply _ _ F hF x PUnit.unit PUnit.unit h₀ h₁).trans ?_
  have h := genTuple_pairGens (oddModule R.1) (oddModule R.1) PUnit.unit PUnit.unit
    (Finset.mem_univ (0 : Fin 2)) (Finset.mem_univ 1)
  rw [show x = genTuple (pairGens _ _ PUnit.unit PUnit.unit Finset.univ) from
    funext (Fin.cases (h₀.trans h.1.symm) (Fin.cases (h₁.trans h.2.symm) fun c => c.elim0))]
  exact (congrArg (fun z : ℤ => z • _) (show (((1 * 1 : ℤ).negOnePow : ℤˣ) : ℤ) = -1 by simp)).trans
    (neg_one_smul ℤ _)

end Tuples

end DerivedGeometry.SemifreeOperatorsSanity
