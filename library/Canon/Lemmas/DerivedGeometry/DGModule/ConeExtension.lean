import Canon.Lemmas.DerivedGeometry.DGModule.CellQuotient
import Canon.Lemmas.DerivedGeometry.DGModule.Cone
import Canon.Lemmas.DerivedGeometry.DGModule.HeartObstruction
import Canon.Lemmas.DerivedGeometry.DGModule.SemifreeShift
import Canon.Lemmas.DerivedGeometry.SingularSupport.ConeSupport

/-!
# Maps of cones of identities

The quotient of the cone of the identity of a semifree module by the cells of the module is the
shift by one.  A null homotopy `t` of a map `g : L ⟶ K` followed by a map `q : K ⟶ P` that kills `g`
is a map from the shift of `L` to `P`.  So maps of modules and base change extend to the cones of
the identities, with the shifts as quotients.

## Main results

* `DerivedGeometry.SemifreeModule.exists_coneExtension`: the map of quotients of a null homotopy.
* `DerivedGeometry.SemifreeModule.exists_coneMap`: maps of modules.
* `DerivedGeometry.SemifreeModule.exists_coneBaseChange`: base change.
-/

universe u

open CategoryTheory DerivedGeometry.DGModule

noncomputable section

namespace DerivedGeometry.SemifreeModule

variable {k : Type u} [CommRing k] {A : DGAlgCat.{u} k} {L : SemifreeModule A}

/-- The value of a map of degree one, from its values on generators. -/
theorem linearCombination_mapRange_twist {K : DGModule A} {t : L.toDGModule.carrier →+ K.carrier}
    (ht : t ∈ gradedHom L.toDGModule K 1) (x : L.basis →₀ A.carrier) :
    Finsupp.linearCombination A.carrier (fun i => t (L.gen i).val)
      (x.mapRange (Twist.twist A) (map_zero _)) = t x := by
  rw [apply_eq_sum ht, Finsupp.linearCombination_apply,
    Finsupp.sum_mapRange_index (h := fun i (a : A.carrier) => a • t (L.gen i).val)
      fun _ => zero_smul A.carrier _, Finsupp.sum]
  exact Finset.sum_congr rfl fun i _ => by rw [Twist.twist_eq_twistPow]

/-- A null homotopy of a map extends it to the cone, and gives a map out of the shift to any
quotient that kills the map. -/
theorem exists_coneExtension {K P : DGModule A} {g : L.toDGModule ⟶ K} {q : K ⟶ P}
    (hgq : g ≫ q = 0) {t : L.toDGModule.carrier →+ K.carrier}
    (ht : t ∈ gradedHom L.toDGModule K 1)
    (hd : ∀ i, K.d (t (L.gen i).val) + t (L.toDGModule.d (L.gen i).val) =
      g.toLinearMap (L.gen i).val)
    {π : (cone (𝟙 L.toDGModule)).toDGModule ⟶ (L.shift 1).toDGModule}
    (hπ : IsCellQuotient (coneIncl (𝟙 L.toDGModule)) π Sum.inl
      fun p => (Sum.inr p : L.basis ⊕ L.basis)) :
    ∃ (b : (cone (𝟙 L.toDGModule)).toDGModule ⟶ K) (c : (L.shift 1).toDGModule ⟶ P),
      coneIncl (𝟙 L.toDGModule) ≫ b = g ∧ π ≫ c = b ≫ q ∧
        ∀ i, c.toLinearMap ((L.shift 1).gen i).val = q.toLinearMap (t (L.gen i).val) := by
  have hh : IsNullHomotopy (𝟙 L.toDGModule) g fun i => t (L.gen i).val := by
    refine ⟨fun i => ht.1 (L.gen_mem i), fun i => ?_⟩
    rw [linearCombination_mapRange_twist ht, ← L.d_gen]
    exact hd i
  have hb := coneIncl_coneLift (𝟙 L.toDGModule) g _ hh
  obtain ⟨c, hc, -⟩ := hπ.existsUnique_desc (coneLift (𝟙 L.toDGModule) g _ hh ≫ q) (by
    rw [← Category.assoc, hb, hgq])
  refine ⟨_, c, hb, hc, fun i => ?_⟩
  refine (congrArg c.toLinearMap (hπ.proj_gen i).symm).trans ?_
  refine (congrArg (fun f : (cone (𝟙 L.toDGModule)).toDGModule ⟶ P => f.toLinearMap
    ((cone (𝟙 L.toDGModule)).gen (Sum.inr i : L.basis ⊕ L.basis)).val) hc).trans ?_
  exact congrArg q.toLinearMap ((cone (𝟙 L.toDGModule)).lift_gen _ _ _
    (Sum.inr i : L.basis ⊕ L.basis))

variable (L) in
/-- The null homotopy of the inclusion in the cone of the identity. -/
def coneHomotopy : L.toDGModule.carrier →+ (cone (𝟙 L.toDGModule)).toDGModule.carrier :=
  coneShift (N := L)

theorem coneHomotopy_mem :
    L.coneHomotopy ∈ gradedHom L.toDGModule (cone (𝟙 L.toDGModule)).toDGModule 1 := by
  refine ⟨fun {n} (x : L.basis →₀ A.carrier) hx => ?_, fun {e a} ha x => ?_⟩
  · rintro (i | i)
    · exact (congrArg (· ∈ A.deg _) (show coneShift (N := L) x (Sum.inl i) = 0 from
        Finsupp.mapDomain_of_notMem_range _ _ (by simp))).mpr (zero_mem _)
    · have h := Twist.twist_mem (hx i)
      rw [show n - L.degree i = n + 1 - (L.degree i + 1) by omega] at h
      refine (congrArg (· ∈ A.deg (n + 1 - (L.degree i + 1)))
        (show coneShift (N := L) x (Sum.inr i) = Twist.twist A (x i) from ?_)).mpr h
      simp [coneShift, Finsupp.mapDomain_apply Sum.inr_injective]
  · refine (coneShift_smul (N := L) a x).trans ?_
    rw [Twist.twist_apply ha, one_mul, smul_assoc]
    rfl

theorem d_coneHomotopy (x : L.basis →₀ A.carrier) :
    (cone (𝟙 L.toDGModule)).toDGModule.d (L.coneHomotopy x) + L.coneHomotopy (L.toDGModule.d x) =
      (coneIncl (𝟙 L.toDGModule)).toLinearMap x := by
  refine (congrArg (fun y : L.basis ⊕ L.basis →₀ A.carrier => y + coneShift (N := L)
    (extendD A L.differential x)) (extendD_coneShift (𝟙 L.toDGModule) x)).trans ?_
  refine (sub_add_cancel _ _).trans ?_
  exact (mapBasis_apply (M := L) (M' := cone (𝟙 L.toDGModule)) _ _ _ x).symm

theorem coneHomotopy_gen (i : L.basis) : L.coneHomotopy (L.gen i).val =
    ((cone (𝟙 L.toDGModule)).gen (Sum.inr i : L.basis ⊕ L.basis)).val := by
  refine (coneShift_single (N := L) i 1).trans ?_
  rw [Twist.twist_apply (SetLike.one_mem_graded A.deg), Int.negOnePow_zero, Units.val_one,
    one_smul]
  rfl

/-- The quotient of the cone by the module takes the null homotopy to the suspension. -/
theorem IsCellQuotient.proj_coneHomotopy
    {π : (cone (𝟙 L.toDGModule)).toDGModule ⟶ (L.shift 1).toDGModule}
    (hπ : IsCellQuotient (coneIncl (𝟙 L.toDGModule)) π Sum.inl
      fun p => (Sum.inr p : L.basis ⊕ L.basis)) (x : L.basis →₀ A.carrier) :
    π.toLinearMap (L.coneHomotopy x) = L.suspend 1 x :=
  apply_eq_of_support (n := 1) (f := π.toLinearMap.toAddMonoidHom.comp L.coneHomotopy)
    (g := (L.toShift 1).1)
    (by simpa using comp_mem_gradedHom (toAddMonoidHom_mem_homCycles π).1 L.coneHomotopy_mem)
    (L.toShift 1).2.1 x fun i _ => (congrArg π.toLinearMap (coneHomotopy_gen i)).trans
      ((hπ.proj_gen i).trans (L.suspend_gen 1 i).symm)

section Maps

variable {π : (cone (𝟙 L.toDGModule)).toDGModule ⟶ (L.shift 1).toDGModule}
  (hπ : IsCellQuotient (coneIncl (𝟙 L.toDGModule)) π Sum.inl
    fun p => (Sum.inr p : L.basis ⊕ L.basis))

include hπ

/-- A map of modules extends to the cones of the identities, with the shift as quotient. -/
theorem exists_coneMap {N : SemifreeModule A} (f : L.toDGModule ⟶ N.toDGModule)
    {π' : (cone (𝟙 N.toDGModule)).toDGModule ⟶ (N.shift 1).toDGModule}
    (hπ' : IsCellQuotient (coneIncl (𝟙 N.toDGModule)) π' Sum.inl
      fun p => (Sum.inr p : N.basis ⊕ N.basis)) :
    ∃ b : (cone (𝟙 L.toDGModule)).toDGModule ⟶ (cone (𝟙 N.toDGModule)).toDGModule,
      coneIncl (𝟙 L.toDGModule) ≫ b = f ≫ coneIncl (𝟙 N.toDGModule) ∧
        π ≫ shiftHom 1 f = b ≫ π' := by
  obtain ⟨b, c, hb, hc, hgen⟩ := exists_coneExtension (g := f ≫ coneIncl (𝟙 N.toDGModule))
    (q := π') (by rw [Category.assoc, hπ'.incl_comp_proj, Limits.comp_zero])
    (t := N.coneHomotopy.comp (homCycleOfHom f).1)
    (by simpa using comp_mem_gradedHom coneHomotopy_mem (homCycleOfHom f).2.1)
    (fun i => by
      refine Eq.trans ?_ (d_coneHomotopy (f.toLinearMap (L.gen i).val))
      exact congrArg (fun y => _ + N.coneHomotopy y) (f.map_d (L.gen i).val)) hπ
  obtain rfl : c = shiftHom 1 f := (L.shift 1).hom_ext fun i => by
    refine (hgen i).trans ((hπ'.proj_coneHomotopy _).trans ?_)
    exact congrArg (fun y => N.suspend 1 (f.toLinearMap y)) (L.suspend_gen 1 i).symm
  exact ⟨b, hb, hc⟩

/-- The cone of the identity of a base change maps to the base change of the cone, with the
identification of the shifts as quotient. -/
theorem exists_coneBaseChange {B : DGAlgCat.{u} k} (φ : A ⟶ B)
    {π' : (cone (𝟙 (L.baseChange φ).toDGModule)).toDGModule ⟶
      ((L.baseChange φ).shift 1).toDGModule}
    (hπ' : IsCellQuotient (coneIncl (𝟙 (L.baseChange φ).toDGModule)) π' Sum.inl
      fun p => (Sum.inr p : L.basis ⊕ L.basis)) :
    ∃ (b : (cone (𝟙 (L.baseChange φ).toDGModule)).toDGModule ⟶
        ((cone (𝟙 L.toDGModule)).baseChange φ).toDGModule)
      (c : ((L.baseChange φ).shift 1).toDGModule ⟶ ((L.shift 1).baseChange φ).toDGModule),
      coneIncl (𝟙 (L.baseChange φ).toDGModule) ≫ b =
        baseChangeHom φ (coneIncl (𝟙 L.toDGModule)) ∧ π' ≫ c = b ≫ baseChangeHom φ π ∧
        ∀ i, c.toLinearMap (((L.baseChange φ).shift 1).gen i).val =
          (((L.shift 1).baseChange φ).gen i).val := by
  let K := cone (𝟙 L.toDGModule)
  let t : (L.baseChange φ).toDGModule.carrier →+ (K.baseChange φ).toDGModule.carrier :=
    homBaseChange (F := L) (G := K) φ 1 L.coneHomotopy
  have ht : ∀ x, t (L.toBaseChange φ x) = K.toBaseChange φ (L.coneHomotopy x) := fun x =>
    homBaseChange_toBaseChange coneHomotopy_mem x
  have hd : ∀ x, (K.baseChange φ).toDGModule.d (t (L.toBaseChange φ x)) +
      t ((L.baseChange φ).toDGModule.d (L.toBaseChange φ x)) =
        (baseChangeHom φ (coneIncl (𝟙 L.toDGModule))).toLinearMap (L.toBaseChange φ x) := by
    intro x
    refine (congrArg₂ (fun y z => (K.baseChange φ).toDGModule.d y + t z) (ht x)
      (L.toBaseChange_d φ x).symm).trans ?_
    refine (congrArg₂ (fun y z : L.basis ⊕ L.basis →₀ B.carrier => y + z)
      (K.toBaseChange_d φ (L.coneHomotopy x)).symm (ht (L.toDGModule.d x))).trans ?_
    refine (map_add (K.toBaseChange φ) _ _).symm.trans ?_
    exact (congrArg (K.toBaseChange φ) (d_coneHomotopy x)).trans
      (baseChangeHom_toBaseChange φ (coneIncl (𝟙 L.toDGModule)) x).symm
  have hgen₀ : ∀ i : L.basis, ((L.baseChange φ).gen i).val = L.toBaseChange φ (L.gen i).val :=
    fun i => (toBaseChange_gen φ i).symm
  obtain ⟨b, c, hb, hc, hgen⟩ := exists_coneExtension (L := L.baseChange φ)
    (g := baseChangeHom φ (coneIncl (𝟙 L.toDGModule))) (q := baseChangeHom φ π)
    (by
      rw [← baseChangeHom_comp, hπ.incl_comp_proj]
      exact (L.baseChange φ).hom_ext fun i =>
        (baseChangeHom_gen φ 0 i).trans (map_zero ((L.shift 1).toBaseChange φ)))
    (t := t) (homBaseChange_mem coneHomotopy_mem) (fun i => by rw [hgen₀ i]; exact hd _) hπ'
  refine ⟨b, c, hb, hc, fun (i : L.basis) => (hgen i).trans ?_⟩
  refine (congrArg (fun y => (baseChangeHom φ π).toLinearMap (t y)) (hgen₀ i)).trans ?_
  refine (congrArg (baseChangeHom φ π).toLinearMap (ht _)).trans ?_
  refine (baseChangeHom_toBaseChange φ π _).trans ?_
  refine (congrArg ((L.shift 1).toBaseChange φ) ((hπ.proj_coneHomotopy _).trans
    (L.suspend_gen 1 i))).trans ?_
  exact toBaseChange_gen (M := L.shift 1) φ i

end Maps

end DerivedGeometry.SemifreeModule
