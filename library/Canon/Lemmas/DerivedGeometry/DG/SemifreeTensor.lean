import Canon.DerivedGeometry.DG.TensorProduct
import Canon.Lemmas.DerivedGeometry.DG.GradedMultilinearComp
import Canon.Lemmas.DerivedGeometry.DG.SemifreeInduction

/-!
# Tensor products of semifree modules

The tensor product of the base changes along `φ : A → B` of finitely many semifree `A`-modules is
semifree on the tuples of their generators.  Its differential is forced by the rule for the
differential of the universal multilinear map, which sends a tuple of generators to that
generator.

## Main definitions and results

* `DerivedGeometry.semifreeTensor φ M S`: the tensor product.
* `DerivedGeometry.semifreeTensorMap φ M S`: the universal multilinear map.
* `DerivedGeometry.semifreeTensorMap_genTuple`: its values on tuples of generators.
-/

universe u v

open CategoryTheory DerivedGeometry.Koszul DerivedGeometry.SemifreeModule

namespace DerivedGeometry

variable {k : Type v} [CommRing k] {A B : CommDGAlgCat.{u} k} (φ : A.obj ⟶ B.obj) {p : ℕ}
  (M : Fin p → SemifreeModule A.obj) (S : Finset (Fin p))

/-- The free module on the tuples of generators, without differential. -/
noncomputable abbrev freeOnGens : SemifreeModule B.obj :=
  SemifreeModule.free B.obj (ι := Gens M S) fun i => ∑ a : S, (M a.1).degree (i a)

/-- The multilinear map to the free module on the tuples of generators that sends a tuple to its
generator, apart from the differentials. -/
noncomputable def tensorGradedMap : (∀ a, ((M a).toDGModule).Homog) →
    (freeOnGens (B := B) M S).toDGModule.carrier :=
  (exists_isGradedMultilinear φ S (freeOnGens (B := B) M S).toDGModule 0
    (fun i => ((freeOnGens (B := B) M S).gen i).val)
    fun i => by rw [add_zero]; exact ((freeOnGens (B := B) M S).gen i).mem).choose

/-- The map to the free module on the tuples of generators is graded multilinear with the given
values. -/
lemma tensorGradedMap_spec :
    IsGradedMultilinear φ (fun a => (M a).toDGModule) S (freeOnGens (B := B) M S).toDGModule 0 0
        (tensorGradedMap φ M S) ∧
      ∀ i, tensorGradedMap φ M S (genTuple i) = ((freeOnGens (B := B) M S).gen i).val :=
  (exists_isGradedMultilinear φ S (freeOnGens (B := B) M S).toDGModule 0
    (fun i => ((freeOnGens (B := B) M S).gen i).val)
    fun i => by rw [add_zero]; exact ((freeOnGens (B := B) M S).gen i).mem).choose_spec

/-- The differential of a tuple of generators in the tensor product. -/
noncomputable def tensorDifferential (i : Gens M S) : Gens M S →₀ B.obj.carrier :=
  prescribedBoundary (tensorGradedMap φ M S) i

/-- The differential only involves tuples of smaller rank. -/
lemma tensorDifferential_rank_lt (i j : Gens M S) (h : tensorDifferential φ M S i j ≠ 0) :
    Gens.rank j < Gens.rank i := by
  classical
  by_contra hr
  let F := freeOnGens (B := B) M S
  let L₀ : (Gens M S →₀ B.obj.carrier) →+ (Gens M S →₀ B.obj.carrier) :=
    Finsupp.filterAddHom fun l : Gens M S => Gens.rank i ≤ Gens.rank l
  have happ : ∀ w l, L₀ w l = if Gens.rank i ≤ Gens.rank l then w l else 0 := fun w l =>
    Finsupp.filter_apply (fun l : Gens M S => Gens.rank i ≤ Gens.rank l) w l
  let L : F.toDGModule.carrier →+ F.toDGModule.carrier := L₀
  have hmem : ∀ {n : ℤ} {v : F.toDGModule.carrier},
      v ∈ F.toDGModule.deg n → L v ∈ F.toDGModule.deg n := by
    intro n v hv (l : Gens M S)
    let w : Gens M S →₀ B.obj.carrier := v
    refine (congrArg (fun z => z ∈ B.obj.deg (n - F.degree l)) (happ w l)).mpr ?_
    split
    exacts [hv l, zero_mem _]
  have hsmul : ∀ (r : B.obj.carrier) (v : F.toDGModule.carrier),
      L (r • v) = (𝟙 B.obj : B.obj ⟶ B.obj).toAlgHom r • L v := fun r v => by
    let w : Gens M S →₀ B.obj.carrier := v
    change L₀ (r • w) = r • L₀ w
    ext l
    rw [happ, Finsupp.smul_apply, Finsupp.smul_apply, happ]
    split <;> simp
  have hf := (tensorGradedMap_spec φ M S).1.postcomp (χ := 𝟙 B.obj) (N' := F.toDGModule) L hmem
    hsmul
  rw [Category.comp_id] at hf
  have hlow : ∀ l : Gens M S, Gens.rank l < Gens.rank i →
      L (tensorGradedMap φ M S (genTuple l)) = 0 := fun l hl => by
    rw [(tensorGradedMap_spec φ M S).2 l]
    change L₀ (Finsupp.single l (1 : B.obj.carrier)) = 0
    ext l'
    rw [happ, Finsupp.zero_apply]
    split_ifs with h'
    · exact Finsupp.single_eq_of_ne fun e => (not_le.2 hl) (e ▸ h')
    · rfl
  have h0 : prescribedBoundary (fun x => L (tensorGradedMap φ M S x)) i = 0 :=
    Finset.sum_eq_zero fun a ha =>
      (congrArg _ (hf.slot_boundary_eq_zero i hlow ha)).trans (smul_zero _)
  have h1 : L (prescribedBoundary (tensorGradedMap φ M S) i) = 0 := by
    refine Eq.trans ?_ h0
    simp only [prescribedBoundary, map_sum, map_zsmul]
  refine h ?_
  have h2 := congrArg (fun v : Gens M S →₀ B.obj.carrier => v j) h1
  change L₀ (tensorDifferential φ M S i) j = 0 at h2
  rwa [happ, if_pos (not_lt.1 hr)] at h2

/-- The tensor product of the base changes of semifree modules along `φ`. -/
noncomputable def semifreeTensor : SemifreeModule B.obj where
  basis := Gens M S
  degree i := ∑ a : S, (M a.1).degree (i a)
  rank := Gens.rank
  differential := tensorDifferential φ M S
  differential_mem i := (tensorGradedMap_spec φ M S).1.prescribedBoundary_mem i
  rank_lt := tensorDifferential_rank_lt φ M S
  differential_sq i := by
    let F := freeOnGens (B := B) M S
    let dN : F.toDGModule.carrier →+ F.toDGModule.carrier :=
      extendD B.obj (tensorDifferential φ M S)
    refine (tensorGradedMap_spec φ M S).1.map_prescribedBoundary_eq_zero dN ?_ ?_ i
      fun j _ => ?_
    · intro n v hv
      change extendD B.obj (tensorDifferential φ M S) (v : Gens M S →₀ B.obj.carrier) ∈
        F.degSubgroup (n - 1)
      let w : Gens M S →₀ B.obj.carrier := v
      refine (congrArg (fun z => extendD B.obj (tensorDifferential φ M S) z ∈ F.degSubgroup (n - 1))
        w.sum_single).mp ?_
      change extendD B.obj (tensorDifferential φ M S)
        (∑ l ∈ w.support, Finsupp.single l (w l)) ∈ _
      rw [map_sum]
      refine sum_mem fun l _ => ?_
      rw [extendD_single]
      refine add_mem (F.single_mem (B.obj.d_mem (hv l)) (by ring)) fun l' => ?_
      change Twist.twist B.obj (w l) * tensorDifferential φ M S l l' ∈ _
      have h := SetLike.GradedMul.mul_mem (Twist.twist_mem (hv l))
        ((tensorGradedMap_spec φ M S).1.prescribedBoundary_mem l l')
      refine (congrArg (fun z => Twist.twist B.obj (w l) * tensorDifferential φ M S l l' ∈
        B.obj.deg z) ?_).mp h
      change n - F.degree l + (F.degree l - 1 - F.degree l') = n - 1 - F.degree l'
      ring
    · intro m b v hb
      let w : Gens M S →₀ B.obj.carrier := v
      refine (extendD_smul (tensorDifferential φ M S) b w).trans ?_
      rw [Twist.twist_apply hb, smul_assoc]
      rfl
    · rw [(tensorGradedMap_spec φ M S).2 j]
      change extendD B.obj (tensorDifferential φ M S) (Finsupp.single j 1) = _
      rw [extendD_single, show B.obj.d 1 = 0 from DGAlgCat.d_unit B.obj, Finsupp.single_zero,
        zero_add, Twist.twist_apply SetLike.GradedOne.one_mem, Int.negOnePow_zero, Units.val_one,
        one_smul, one_smul]
      rfl

/-- The universal multilinear map to the tensor product. -/
noncomputable def semifreeTensorMap :
    MultilinearMap φ (fun a => (M a).toDGModule) S (semifreeTensor φ M S).toDGModule :=
  let f : (∀ a, ((M a).toDGModule).Homog) → (semifreeTensor φ M S).toDGModule.carrier :=
    tensorGradedMap φ M S
  have hf : IsGradedMultilinear φ (fun a => (M a).toDGModule) S
      (semifreeTensor φ M S).toDGModule 0 0 f :=
    ⟨(tensorGradedMap_spec φ M S).1.mem, (tensorGradedMap_spec φ M S).1.congr,
      (tensorGradedMap_spec φ M S).1.map_add, (tensorGradedMap_spec φ M S).1.map_smul⟩
  hf.toMultilinearMap fun x => sub_eq_zero.1
    ((hf.multilinearDefect _ (semifreeTensor φ M S).toDGModule.d_mem
      (semifreeTensor φ M S).toDGModule.d_smul).eq_zero (fun i => sub_eq_zero.2 (by
        change (semifreeTensor φ M S).toDGModule.d (tensorGradedMap φ M S (genTuple i)) = _
        rw [(tensorGradedMap_spec φ M S).2 i]
        exact SemifreeModule.d_gen (M := semifreeTensor φ M S) i)) x)

/-- The universal map sends a tuple of generators to the generator of that tuple. -/
theorem semifreeTensorMap_genTuple (i : Gens M S) :
    (semifreeTensorMap φ M S).toFun (genTuple i) = ((semifreeTensor φ M S).gen i).val :=
  (tensorGradedMap_spec φ M S).2 i

end DerivedGeometry
