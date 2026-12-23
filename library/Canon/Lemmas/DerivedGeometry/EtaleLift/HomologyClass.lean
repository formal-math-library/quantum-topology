import Canon.DerivedGeometry.DG.FaithfullyFlat
import Canon.Lemmas.DerivedGeometry.EtaleLift.CellHomology

/-!
# Homology classes of homogeneous cycles

The class of a homogeneous cycle in `Hₙ(A)` vanishes exactly when the cycle bounds homogeneously,
and a cycle of degree zero acts through its class in `H₀(A)`.
-/

universe u v

open CategoryTheory DirectSum

namespace CommDGAlgCat

variable {k : Type u} [CommRing k] {A B : CommDGAlgCat.{v} k}

/-- A homogeneous cycle lies in the algebra of cycles. -/
theorem mem_cycles_of_homogeneous {q : ℤ} {z : A.obj.carrier}
    (hz : z ∈ homogeneousCycles A q) : z ∈ A.obj.cycles :=
  Submodule.mem_iSup_of_mem (p := fun n => A.obj.deg n ⊓ LinearMap.ker A.obj.d) q hz

/-- A boundary that is homogeneous of degree `q` bounds an element of degree `q + 1`. -/
theorem homogeneous_of_mem_boundaries {q : ℤ} {z : A.obj.carrier} (hz : z ∈ A.obj.boundaries)
    (hq : z ∈ A.obj.deg q) : z ∈ homogeneousBoundaries A q := by
  suffices h : ((decompose A.obj.deg z q : A.obj.deg q) : A.obj.carrier) ∈
      homogeneousBoundaries A q by
    rwa [decompose_of_mem_same _ hq] at h
  clear hq
  unfold DGAlgCat.boundaries at hz
  induction hz using Submodule.iSup_induction' with
  | mem m x hx =>
    obtain ⟨w, hw, rfl⟩ := hx
    by_cases hm : m - 1 = q
    · subst hm
      rw [decompose_of_mem_same _ (A.obj.d_mem hw)]
      exact ⟨w, by simpa using hw, rfl⟩
    · rw [decompose_of_mem_ne _ (A.obj.d_mem hw) hm]
      exact zero_mem _
  | zero => simp
  | add x y _ _ hx hy => simpa [decompose_add] using add_mem hx hy

/-- The class of a homogeneous cycle in homology. -/
noncomputable def homologyClass (A : CommDGAlgCat.{v} k) (q : ℤ) :
    homogeneousCycles A q →ₗ[k] A.obj.homology :=
  (RingCon.mkₐ k A.obj.homologyIdeal.ringCon).toLinearMap ∘ₗ
    ((homogeneousCycles A q).subtype.codRestrict (Subalgebra.toSubmodule A.obj.cycles)
      fun z => mem_cycles_of_homogeneous z.2)

theorem homologyClass_apply (q : ℤ) (z : homogeneousCycles A q) :
    homologyClass A q z = RingCon.mkₐ k A.obj.homologyIdeal.ringCon
      ⟨z.1, mem_cycles_of_homogeneous z.2⟩ :=
  rfl

/-- The class of a cycle has its degree. -/
theorem homologyClass_mem (q : ℤ) (z : homogeneousCycles A q) :
    homologyClass A q z ∈ A.obj.homologyDeg q :=
  ⟨⟨z.1, mem_cycles_of_homogeneous z.2⟩, z.2.1, rfl⟩

/-- The class of a cycle of degree `q` in `H_q(A)`. -/
noncomputable def toHomologyModule (A : CommDGAlgCat.{v} k) (q : ℤ) :
    homogeneousCycles A q →+ A.homologyModule q where
  toFun z := ⟨homologyClass A q z, homologyClass_mem q z⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' _ _ := Subtype.ext (map_add _ _ _)

theorem coe_toHomologyModule (q : ℤ) (z : homogeneousCycles A q) :
    (toHomologyModule A q z : A.obj.homology) = homologyClass A q z :=
  rfl

/-- Every class has a homogeneous representative. -/
theorem toHomologyModule_surjective (q : ℤ) :
    Function.Surjective (toHomologyModule A q) := by
  rintro ⟨h, z, hz, rfl⟩
  refine ⟨⟨z.1, hz, ?_⟩, rfl⟩
  have hc := z.2
  show A.obj.d z.1 = 0
  refine Submodule.iSup_induction _ (motive := fun x => A.obj.d x = 0) hc (fun n x hx => hx.2)
    (map_zero _) fun x y hx hy => by rw [map_add, hx, hy, add_zero]

/-- A class vanishes exactly when the cycle bounds in its degree. -/
theorem homologyClass_eq_zero_iff {q : ℤ} (z : homogeneousCycles A q) :
    homologyClass A q z = 0 ↔ z.1 ∈ homogeneousBoundaries A q := by
  rw [homologyClass_apply]
  refine Iff.trans ?_ (show z.1 ∈ A.obj.boundaries ↔ _ from
    ⟨fun h => homogeneous_of_mem_boundaries h z.2.1,
      fun h => le_iSup (fun n => (A.obj.deg n).map A.obj.d) (q + 1) h⟩)
  have h0 : (0 : A.obj.homology) = RingCon.mkₐ k A.obj.homologyIdeal.ringCon 0 := (map_zero _).symm
  rw [h0]
  refine (RingCon.eq _).trans ?_
  rw [TwoSidedIdeal.rel_iff, sub_zero]
  unfold DGAlgCat.homologyIdeal
  rw [TwoSidedIdeal.mem_mk']
  rfl

theorem toHomologyModule_eq_zero_iff {q : ℤ} (z : homogeneousCycles A q) :
    toHomologyModule A q z = 0 ↔ z.1 ∈ homogeneousBoundaries A q := by
  rw [← homologyClass_eq_zero_iff, Subtype.ext_iff]
  rfl

/-- A cycle of degree zero, as a homogeneous cycle. -/
def homogeneousOfZero (c : zeroCycles A) : homogeneousCycles A 0 :=
  ⟨c.1, c.2⟩

variable (A) in
/-- The class of a cycle of degree zero. -/
noncomputable def zeroCycleClass : zeroCycles A →+* A.homologyZero where
  toFun c := ⟨homologyClass A 0 (homogeneousOfZero c), homologyClass_mem 0 _⟩
  map_one' := Subtype.ext (map_one (RingCon.mkₐ k A.obj.homologyIdeal.ringCon))
  map_mul' c c' := Subtype.ext (map_mul (RingCon.mkₐ k A.obj.homologyIdeal.ringCon)
    ⟨c.1, mem_cycles_of_homogeneous c.2⟩ ⟨c'.1, mem_cycles_of_homogeneous c'.2⟩)
  map_zero' := Subtype.ext (map_zero (RingCon.mkₐ k A.obj.homologyIdeal.ringCon))
  map_add' c c' := Subtype.ext (map_add (RingCon.mkₐ k A.obj.homologyIdeal.ringCon)
    ⟨c.1, mem_cycles_of_homogeneous c.2⟩ ⟨c'.1, mem_cycles_of_homogeneous c'.2⟩)

/-- Every class of degree zero is that of a cycle. -/
theorem zeroCycleClass_surjective : Function.Surjective (zeroCycleClass A) := by
  rintro ⟨h, hh⟩
  obtain ⟨z, hz⟩ := toHomologyModule_surjective (A := A) 0 (⟨h, hh⟩ : A.homologyModule 0)
  exact ⟨⟨z.1, z.2⟩, Subtype.ext (congrArg Subtype.val hz)⟩

set_option synthInstance.maxHeartbeats 100000 in
/-- A cycle of degree zero acts on homology through its class. -/
theorem toHomologyModule_mul (q : ℤ) (z : homogeneousCycles A q) (c : zeroCycles A) :
    toHomologyModule A q ⟨z.1 * c.1, mul_zeroCycle_mem_cycles z.2 c⟩ =
      zeroCycleClass A c • toHomologyModule A q z := by
  refine Subtype.ext ?_
  show homologyClass A q _ = (zeroCycleClass A c : A.obj.homology) * homologyClass A q z
  refine Eq.trans ?_ (homologyDeg_zero_commute (homologyClass_mem 0 (homogeneousOfZero c))
    (homologyClass_mem q z)).symm
  exact map_mul (RingCon.mkₐ k A.obj.homologyIdeal.ringCon)
    ⟨z.1, mem_cycles_of_homogeneous z.2⟩ ⟨c.1, mem_cycles_of_homogeneous (homogeneousOfZero c).2⟩

/-- Maps of algebras preserve classes. -/
theorem homologyModuleMap_toHomologyModule (f : A ⟶ B) (q : ℤ) (z : homogeneousCycles A q) :
    homologyModuleMap f q (toHomologyModule A q z) =
      toHomologyModule B q ⟨f.hom.toAlgHom z.1, map_mem_cycles f z.2⟩ :=
  rfl

/-- Maps of algebras preserve classes of degree zero. -/
theorem homologyZeroMap_zeroCycleClass (f : A ⟶ B) (c : zeroCycles A) :
    homologyZeroMap f (zeroCycleClass A c) = zeroCycleClass B (zeroCyclesMap f c) :=
  rfl

end CommDGAlgCat
