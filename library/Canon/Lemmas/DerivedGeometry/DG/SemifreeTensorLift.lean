import Canon.Lemmas.DerivedGeometry.DG.SemifreeTensorQuasiIso
import Canon.Lemmas.DerivedGeometry.DGModule.DerivedBaseChange

/-!
# Maps out of tensor products of base changes

A multilinear map of semifree modules along a map of algebras factors through the tensor product
of their base changes, and maps out of that tensor product are determined by their values on the
tuples of generators.

## Main results

* `DerivedGeometry.exists_semifreeTensor_liftAlong`: the factorisation.
* `DerivedGeometry.semifreeTensor_hom_ext_genTuple`: uniqueness.
* `DerivedGeometry.MultilinearMap.exists_precompHom`: maps of modules before a multilinear map.
* `DerivedGeometry.exists_tensorBaseChangeComparison`: base change of tensor products.
-/

universe u v

open CategoryTheory DerivedGeometry.Koszul

namespace DerivedGeometry

variable {k : Type v} [CommRing k] {A B : CommDGAlgCat.{u} k} {φ : A.obj ⟶ B.obj} {p : ℕ}
  {M : Fin p → SemifreeModule A.obj} {S : Finset (Fin p)} {Q : DGModule B.obj}

/-- A multilinear map preceded by maps of dg modules in each input. -/
theorem MultilinearMap.exists_precompHom {N N' : Fin p → DGModule A.obj} {Q : DGModule B.obj}
    (f : MultilinearMap φ N S Q) (g : ∀ a, N' a ⟶ N a) :
    ∃ f' : MultilinearMap φ N' S Q, ∀ x, f'.toFun x =
      f.toFun (mapTuple (fun a => (g a).toLinearMap.toAddMonoidHom)
        (fun a _ _ h => (g a).map_mem h) x) := by
  have h := f.isGradedMultilinear.precomp (χ := 𝟙 A.obj) (M' := N')
    (fun a => (g a).toLinearMap.toAddMonoidHom) (fun a _ _ h => (g a).map_mem h)
    fun a r u => (g a).toLinearMap.map_smul r u
  rw [Category.id_comp] at h
  refine ⟨h.toMultilinearMap fun x => ?_, fun _ => rfl⟩
  refine (f.d_apply' _).trans (Finset.sum_congr rfl fun a _ => ?_)
  refine congrArg (fun z => _ • f.toFun z) ?_
  refine Eq.trans ?_ (mapTuple_slot (M := N) (M' := N') _ _ x a (x a).boundary).symm
  exact congrArg (DGModule.slot _ a) (DGModule.Homog.ext rfl ((g a).map_d (x a).val).symm)

/-- Maps out of the tensor product that agree on the generators are equal. -/
theorem semifreeTensor_hom_ext_genTuple {L L' : (semifreeTensor φ M S).toDGModule ⟶ Q}
    (h : ∀ i : Gens M S, L.toLinearMap ((semifreeTensorMap φ M S).toFun (genTuple i)) =
      L'.toLinearMap ((semifreeTensorMap φ M S).toFun (genTuple i))) : L = L' :=
  SemifreeModule.hom_ext _ fun i => by
    have e := semifreeTensorMap_genTuple φ M S i
    rw [← e]
    exact h i

/-- A multilinear map along `φ` factors through the tensor product of the base changes. -/
theorem exists_semifreeTensor_liftAlong (f : MultilinearMap φ (fun a => (M a).toDGModule) S Q) :
    ∃ L : (semifreeTensor φ M S).toDGModule ⟶ Q,
      ∀ x, L.toLinearMap ((semifreeTensorMap φ M S).toFun x) = f.toFun x := by
  let T := semifreeTensor φ M S
  let v : T.basis → Q.carrier := fun i => f.toFun (genTuple i)
  have hv : ∀ i, v i ∈ Q.deg (T.degree i) := fun i =>
    (congrArg (fun n => v i ∈ Q.deg n) (sum_degree_genTuple i)).mp (f.mem' _)
  let L₀ : T.toDGModule.carrier →ₗ[B.obj.carrier] Q.carrier := T.extend Q v
  have hL₀ : ∀ x, L₀ ((semifreeTensorMap φ M S).toFun x) = f.toFun x := fun x => by
    have h' := (semifreeTensorMap φ M S).isGradedMultilinear.postcomp (χ := 𝟙 B.obj)
      (N' := Q) L₀.toAddMonoidHom (T.extend_mem hv) fun r w => L₀.map_smul r w
    rw [Category.comp_id] at h'
    refine sub_eq_zero.1 ((h'.sub f.isGradedMultilinear).eq_zero (fun i => sub_eq_zero.2 ?_) x)
    exact (congrArg L₀ (semifreeTensorMap_genTuple _ _ _ i)).trans
      ((Finsupp.linearCombination_single _ _ _).trans (one_smul _ _))
  refine ⟨T.lift v hv fun i => ?_, hL₀⟩
  have h : L₀ (T.toDGModule.d (T.gen i).val) = Q.d (v i) := by
    rw [← semifreeTensorMap_genTuple φ M S i, MultilinearMap.d_apply', map_sum]
    refine Eq.trans ?_ (f.d_apply' (genTuple i)).symm
    exact Finset.sum_congr rfl fun a _ => (map_zsmul L₀ _ _).trans (by rw [hL₀])
  exact h.symm.trans (congrArg L₀ (T.d_gen i))

end DerivedGeometry

namespace DerivedGeometry

section BaseChange

variable {k : Type u} [CommRing k] {A B A' B' : CommDGAlgCat.{u} k} {φ : A.obj ⟶ B.obj} {p : ℕ}
  {S : Finset (Fin p)} {α : A'.obj ⟶ A.obj} {β : B'.obj ⟶ B.obj}
  {φ' : A'.obj ⟶ B'.obj}

/-- The base change of a tensor product is the tensor product of the base changes, on generators. -/
theorem exists_tensorBaseChangeComparison (sq : φ' ≫ β = α ≫ φ)
    (R : Fin p → SemifreeModule A'.obj) :
    ∃ e : ((semifreeTensor φ' R S).baseChange β).toDGModule ⟶
        (semifreeTensor φ (fun a => (R a).baseChange α) S).toDGModule,
      (∀ i : Gens R S, e.toLinearMap (((semifreeTensor φ' R S).baseChange β).gen i).val =
        ((semifreeTensor φ (fun a => (R a).baseChange α) S).gen i).val) ∧
      DGModule.quasiIsomorphisms B.obj e := by
  classical
  let T := semifreeTensor φ (fun a => (R a).baseChange α) S
  let τ := semifreeTensorMap φ (fun a => (R a).baseChange α) S
  let L : ∀ a, (R a).toDGModule.carrier →+ ((R a).baseChange α).toDGModule.carrier :=
    fun a => (R a).toBaseChange α
  let hL : ∀ (a : Fin p) {n : ℤ} {u : (R a).toDGModule.carrier}, u ∈ (R a).toDGModule.deg n →
      L a u ∈ ((R a).baseChange α).toDGModule.deg n :=
    fun a {_ _} hu => (R a).toBaseChange_mem α hu
  have hτ := τ.isGradedMultilinear.precomp (χ := α) (M' := fun a => (R a).toDGModule) L hL
    fun a r u => (R a).toBaseChange_smul α r u
  rw [← sq] at hτ
  have hres : IsGradedMultilinear φ' (fun a => (R a).toDGModule) S
      (T.toDGModule.restrictScalars β) 0 0 (fun x => τ.toFun (mapTuple L hL x)) :=
    ⟨hτ.mem, hτ.congr, hτ.map_add, hτ.map_smul⟩
  let F := hres.toMultilinearMap fun x => by
    refine (τ.d_apply' (mapTuple L hL x)).trans (Finset.sum_congr rfl fun a _ => ?_)
    refine congrArg (fun z => _ • τ.toFun z) ?_
    refine Eq.trans ?_ (mapTuple_slot L hL x a (x a).boundary).symm
    exact congrArg (DGModule.slot _ a) (DGModule.Homog.ext rfl ((R a).toBaseChange_d α (x a).val).symm)
  obtain ⟨g, hg⟩ := exists_semifreeTensor_liftAlong F
  have hgen : ∀ i : Gens R S,
      g.toLinearMap ((semifreeTensor φ' R S).gen i).val = (T.gen i).val := fun i => by
    rw [← semifreeTensorMap_genTuple φ' R S i]
    refine (hg _).trans ((τ.congr' fun a ha => ?_).trans (semifreeTensorMap_genTuple φ (fun a => (R a).baseChange α) S i))
    have hM := genTuple_of_mem (M := fun a => (R a).baseChange α) i ha
    refine DGModule.Homog.ext ?_ ?_
    · exact (congrArg DGModule.Homog.degree (genTuple_of_mem i ha)).trans
        (congrArg DGModule.Homog.degree hM).symm
    · exact ((congrArg (L a) (congrArg DGModule.Homog.val (genTuple_of_mem i ha))).trans
        ((R a).toBaseChange_gen α _)).trans (congrArg DGModule.Homog.val hM).symm
  let Q := (semifreeTensor φ' R S).baseChange β
  let e := DGModule.baseChangeLift β g
  have he : ∀ i : Gens R S, e.toLinearMap (Q.gen i).val = (T.gen i).val := fun i =>
    (DGModule.baseChangeLift_gen β g i).trans (hgen i)
  have hid : ∀ x : Gens R S →₀ B.obj.carrier, e.toLinearMap x = x := fun x => by
    induction x using Finsupp.induction_linear with
    | zero => exact map_zero e.toLinearMap
    | add x y hx hy => exact (map_add e.toLinearMap x y).trans (congrArg₂ (· + ·) hx hy)
    | single i r =>
      have h : Finsupp.single i r = r • Finsupp.single i (1 : B.obj.carrier) := by
        rw [Finsupp.smul_single, smul_eq_mul, mul_one]
      rw [h]
      exact (e.toLinearMap.map_smul r _).trans (congrArg (r • ·) (he i))
  exact ⟨e, he, DGModule.quasiIsomorphisms_of_bijective
    ⟨fun x y h => ((hid x).symm.trans h).trans (hid y), fun y => ⟨y, hid y⟩⟩
    fun n y hy => ⟨y, hy, hid y⟩⟩

end BaseChange

end DerivedGeometry
