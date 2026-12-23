import Canon.DerivedGeometry.SupportedCoherent
import Canon.Lemmas.DerivedGeometry.EtaleLift.HomologyClass
import Canon.Lemmas.DerivedGeometry.FreeFamilySheaf

/-!
# The homology in degree zero of a free module on generators of degree zero

It is free on the classes of the generators, so it has one generator exactly when the module has.

## Main results

* `DerivedGeometry.exists_generator_free_iff`
* `DerivedGeometry.Prestack.tupleOf_sectionValue_freeFamilySheaf`: the values of a free sheaf.
-/

universe u

open CategoryTheory Simplicial Opposite SSet

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k] (A : CommDGAlgCat.{u} k) (ι : Type u)

/-- The free module on generators of degree zero. -/
abbrev freeZero : SemifreeModule A.obj :=
  SemifreeModule.free A.obj fun _ : ι => 0

variable {A ι}

/-- A coordinate of a cycle of degree zero. -/
def coordinate (i : ι) : (freeZero A ι).toDGModule.cycles 0 →+ CommDGAlgCat.zeroCycles A where
  toFun x := ⟨(show ι →₀ A.obj.carrier from x.1) i, by
    have h : (show ι →₀ A.obj.carrier from x.1) i ∈ A.obj.deg (0 - 0) := x.2.1 i
    rwa [sub_zero] at h, d_apply_of_mem_cycles (fun _ : ι => 0) x.2 i⟩
  map_zero' := rfl
  map_add' _ _ := rfl

/-- A coordinate of a class of degree zero. -/
def coordinateClass (i : ι) : (freeZero A ι).toDGModule.homology 0 →+ A.zeroHomology :=
  QuotientAddGroup.lift _ ((CommDGAlgCat.toZeroHomology A).toAddMonoidHom.comp (coordinate i)) (by
    rintro x ⟨y, hy, e⟩
    refine Ideal.Quotient.eq_zero_iff_mem.2 ⟨(show ι →₀ A.obj.carrier from y) i, ?_, ?_⟩
    · have h : (show ι →₀ A.obj.carrier from y) i ∈ A.obj.deg (0 + 1 - 0) := hy i
      rwa [zero_add, sub_zero] at h
    · exact (free_d_apply (fun _ : ι => 0) y i).symm.trans
        (congrArg (fun z : ι →₀ A.obj.carrier => z i) e))

/-- It is linear. -/
theorem coordinateClass_smul (i : ι) (a : A.zeroHomology)
    (ξ : (freeZero A ι).toDGModule.homology 0) :
    coordinateClass i (a • ξ) = a * coordinateClass i ξ := by
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective ξ
  exact map_mul (CommDGAlgCat.toZeroHomology A) r (coordinate i x)

/-- The class of a generator. -/
def generatorClass (i : ι) : (freeZero A ι).toDGModule.homology 0 :=
  QuotientAddGroup.mk ⟨(Finsupp.single i (1 : A.obj.carrier) : ι →₀ A.obj.carrier),
    single_mem_deg_free _ (by rw [sub_zero]; exact SetLike.one_mem_graded A.obj.deg),
    (free_d_single _ i 1).trans
      ((congrArg _ (DGAlgCat.d_unit A.obj)).trans (Finsupp.single_zero _))⟩

open Classical in
/-- The coordinates of the classes of the generators. -/
theorem coordinateClass_generatorClass (i j : ι) :
    coordinateClass (A := A) i (generatorClass j) = if j = i then 1 else 0 := by
  refine (congrArg (CommDGAlgCat.toZeroHomology A) (a₂ := if j = i then 1 else 0)
    (Subtype.ext ?_)).trans ?_
  · refine (Finsupp.single_apply (M := A.obj.carrier)).trans ?_
    split <;> rfl
  · split <;> simp

/-- **The homology in degree zero of a free module has one generator exactly when the module
has.** -/
theorem exists_generator_free_iff [Nontrivial A.zeroHomology] :
    (∃ ξ : (freeZero A ι).toDGModule.homology 0, ξ ≠ 0 ∧
      Submodule.span A.zeroHomology {ξ} = ⊤) ↔ Nonempty (Unique ι) := by
  classical
  constructor
  · rintro ⟨ξ, hξ, h⟩
    have hspan : ∀ i, ∃ a : A.zeroHomology, a • ξ = generatorClass i := fun i =>
      Submodule.mem_span_singleton.1 (h ▸ Submodule.mem_top)
    have hone : ∀ i, ∃ a : A.zeroHomology, ∀ j,
        a * coordinateClass j ξ = if i = j then 1 else 0 := fun i => by
      obtain ⟨a, ha⟩ := hspan i
      exact ⟨a, fun j => by rw [← coordinateClass_smul, ha, coordinateClass_generatorClass]⟩
    have hne : Nonempty ι := by
      by_contra hι
      rw [not_nonempty_iff] at hι
      obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective ξ
      exact hξ (congrArg QuotientAddGroup.mk (Subtype.ext
        (Finsupp.ext fun i : ι => hι.elim i) : x = 0))
    obtain ⟨i⟩ := hne
    refine ⟨⟨⟨i⟩, fun j => by_contra fun hj => ?_⟩⟩
    obtain ⟨a, ha⟩ := hone i
    obtain ⟨b, hb⟩ := hone j
    have h1 := ha i
    have h2 := ha j
    have h3 := hb j
    rw [if_pos rfl] at h1 h3
    rw [if_neg fun e => hj e.symm] at h2
    have : a = 0 := by
      rw [← mul_one a, ← h3, mul_left_comm, h2, mul_zero]
    rw [this, zero_mul] at h1
    exact zero_ne_one h1
  · rintro ⟨_⟩
    refine ⟨generatorClass default, fun h => ?_, eq_top_iff.2 fun ζ _ => ?_⟩
    · have := congrArg (coordinateClass default) h
      rw [coordinateClass_generatorClass, if_pos rfl, map_zero] at this
      exact one_ne_zero this
    · obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective ζ
      refine Submodule.mem_span_singleton.2
        ⟨CommDGAlgCat.toZeroHomology A (coordinate default x), congrArg QuotientAddGroup.mk
          (Subtype.ext ?_ : (⟨_, _⟩ : (freeZero A ι).toDGModule.cycles 0) = x)⟩
      exact (Finsupp.smul_single' _ _ _).trans ((congrArg (Finsupp.single default)
        (mul_one _)).trans (Finsupp.unique_single (show ι →₀ A.obj.carrier from x.1)).symm)

/-- The value of a free sheaf at a dg point. -/
theorem Prestack.tupleOf_sectionValue_freeFamilySheaf {k : Type u} [CommRing k] [Algebra ℚ k]
    (deg : ι → ℤ) (Y : Prestack k) (y : (Prestack.dgPoints Y : SSet.{u + 1}) _⦋0⦌) :
    tupleOf (Prestack.sectionValue Y (Prestack.freeFamilySheaf deg Y) y) =
      freeSectionTuple deg (algebraOf ((Prestack.dgPoints.algebra Y).app _ y)) :=
  congrArg tupleOf (congrArg
    (fun s : (Prestack.dgPoints Y : SSet.{u + 1}) ⟶ moduleFamily k => s.app (op ⦋0⦌) y)
      ((InfinityCat.homVertexEquiv _ _).symm_apply_apply
        (Prestack.dgPoints.algebra Y ≫ freeSection deg)))

end DerivedGeometry

end
