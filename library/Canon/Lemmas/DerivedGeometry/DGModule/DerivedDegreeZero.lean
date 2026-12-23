import Canon.Lemmas.DerivedGeometry.DGModule.HeartObjects
import Canon.Lemmas.DerivedGeometry.DGModule.QuasiIso
import Canon.Lemmas.DerivedGeometry.DGModule.Recursion
import Canon.DerivedGeometry.DG.RestrictScalars

/-!
# Base change to homology in degree zero

For a commutative dg algebra `R` without elements of negative degree `H₀(R)` is a dg algebra in
degree zero with a map from `R`.  When the homology of `R` vanishes outside degree zero the map
from a semifree module to its base change along this map is an acyclic surjection.

## Main definitions and results

* `DerivedGeometry.zeroHomologyAlgebra R`, with `toZeroHomologyHom`;
* `DerivedGeometry.DGModule.toBaseChangeHom`: `m ↦ 1 ⊗ m` as a map of dg modules;
* `DerivedGeometry.isAcyclicSurjection_toBaseChangeHom`.
-/

universe u v

open CategoryTheory DirectSum

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

section Algebra

variable (R : CommDGAlgCat.{u} k)

/-- The pieces of `H₀(R)` in degree zero. -/
noncomputable def zeroHomologyDeg (n : ℤ) : Submodule k (CommDGAlgCat.zeroHomology R) :=
  if n = 0 then ⊤ else ⊥

theorem mem_zeroHomologyDeg_zero (x : CommDGAlgCat.zeroHomology R) :
    x ∈ zeroHomologyDeg R 0 := by
  simp [zeroHomologyDeg]

theorem eq_zero_of_mem_zeroHomologyDeg {n : ℤ} (hn : n ≠ 0) {x : CommDGAlgCat.zeroHomology R}
    (hx : x ∈ zeroHomologyDeg R n) : x = 0 := by
  simpa [zeroHomologyDeg, hn] using hx

instance zeroHomologyDeg.gradedMonoid : SetLike.GradedMonoid (zeroHomologyDeg R) where
  one_mem := mem_zeroHomologyDeg_zero R 1
  mul_mem i j a b ha hb := by
    by_cases hi : i = 0
    · by_cases hj : j = 0
      · simp [zeroHomologyDeg, hi, hj]
      · simp [eq_zero_of_mem_zeroHomologyDeg R hj hb]
    · simp [eq_zero_of_mem_zeroHomologyDeg R hi ha]

theorem isInternal_zeroHomologyDeg : DirectSum.IsInternal (zeroHomologyDeg R) := by
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top (fun i => ?_)
    (eq_top_iff.2 (le_iSup_of_le 0 (by simp [zeroHomologyDeg])))
  by_cases hi : i = 0
  · subst hi
    have : ⨆ (j : ℤ) (_ : j ≠ 0), zeroHomologyDeg R j = ⊥ := by
      simp only [iSup_eq_bot]
      intro j hj
      simp [zeroHomologyDeg, hj]
    simp [this]
  · simp [zeroHomologyDeg, hi]

noncomputable instance zeroHomologyDeg.gradedAlgebra : GradedAlgebra (zeroHomologyDeg R) :=
  { zeroHomologyDeg.gradedMonoid R with
    toDecomposition := (isInternal_zeroHomologyDeg R).chooseDecomposition }

/-- `H₀(R)` in degree zero, as a dg algebra. -/
noncomputable abbrev zeroHomologyAlgebra : DGAlgCat.{u} k where
  carrier := CommDGAlgCat.zeroHomology R
  deg := zeroHomologyDeg R
  d := 0
  d_mem _ := zero_mem _
  d_d _ := rfl
  d_mul _ _ := by simp

variable {R} (hA : ∀ m < 0, R.obj.deg m = ⊥)

/-- The projection to homology in degree zero, as a map of dg algebras. -/
noncomputable def toZeroHomologyHom : R.obj ⟶ zeroHomologyAlgebra R where
  toAlgHom := { toZeroHomology hA with
    commutes' := fun c =>
      (toZeroHomology_coe hA (algebraMap k (CommDGAlgCat.zeroCycles R) c)).trans
        ((CommDGAlgCat.toZeroHomology R).commutes c) }
  map_mem {n x} hx := by
    rcases eq_or_ne n 0 with rfl | hn
    · exact mem_zeroHomologyDeg_zero R _
    · show toZeroHomology hA x ∈ zeroHomologyDeg R n
      rw [toZeroHomology_of_ne hA hn hx]
      exact zero_mem _
  map_d x := by
    show toZeroHomology hA (R.obj.d x) = 0
    induction x using DirectSum.Decomposition.inductionOn R.obj.deg with
    | zero => simp
    | add x y hx hy => simp [hx, hy]
    | @homogeneous m a => exact toZeroHomology_d hA a.2

/-- The projection is onto, from the elements of degree zero. -/
theorem exists_mem_zero_toZeroHomologyHom_eq (b : (zeroHomologyAlgebra R).carrier) :
    ∃ a ∈ R.obj.deg 0, (toZeroHomologyHom hA).toAlgHom a = b := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective b
  exact ⟨a.1, a.2.1, toZeroHomology_coe hA a⟩

/-- The projection is onto in each degree. -/
theorem exists_mem_toZeroHomologyHom_eq {n : ℤ} {b : (zeroHomologyAlgebra R).carrier}
    (hb : b ∈ (zeroHomologyAlgebra R).deg n) :
    ∃ a ∈ R.obj.deg n, (toZeroHomologyHom hA).toAlgHom a = b := by
  rcases eq_or_ne n 0 with rfl | hn
  · exact exists_mem_zero_toZeroHomologyHom_eq hA b
  · exact ⟨0, zero_mem _, (map_zero _).trans (eq_zero_of_mem_zeroHomologyDeg R hn hb).symm⟩

/-- The kernel of the projection is acyclic when the homology vanishes outside degree zero. -/
theorem exists_primitive_toZeroHomologyHom
    (hR : ∀ i : ℤ, i ≠ 0 → (DGModule.self R.obj).HomologyVanishes i) {m : ℤ}
    {a : R.obj.carrier} (ha : a ∈ R.obj.deg (m - 1))
    (ha₀ : (toZeroHomologyHom hA).toAlgHom a = 0) (hda : R.obj.d a = 0) :
    ∃ c ∈ R.obj.deg m, (toZeroHomologyHom hA).toAlgHom c = 0 ∧ R.obj.d c = a := by
  have hπ : ∀ {c}, c ∈ R.obj.deg m → m ≠ 0 → (toZeroHomologyHom hA).toAlgHom c = 0 :=
    fun hc h => toZeroHomology_of_ne hA h hc
  rcases eq_or_ne (m - 1) 0 with h | h
  · obtain rfl : m = 1 := by omega
    let z : CommDGAlgCat.zeroCycles R := ⟨a, by simpa using ha, hda⟩
    obtain ⟨c, hc, e⟩ : z ∈ CommDGAlgCat.zeroBoundaries R :=
      Ideal.Quotient.eq_zero_iff_mem.1 ((toZeroHomology_coe hA z).symm.trans ha₀)
    exact ⟨c, hc, hπ hc one_ne_zero, e⟩
  · obtain ⟨c, hc, e⟩ := hR (m - 1) h (show a ∈ (DGModule.self R.obj).cycles (m - 1) from
      ⟨ha, hda⟩)
    have hc' : c ∈ R.obj.deg m := by
      have : c ∈ R.obj.deg (m - 1 + 1) := hc
      simpa using this
    rcases eq_or_ne m 0 with rfl | hm
    · refine ⟨0, zero_mem _, map_zero _, ?_⟩
      rw [map_zero, ((Submodule.mem_bot k).1 (hA (0 - 1) (by omega) ▸ ha) : a = 0)]
    · exact ⟨c, hc', hπ hc' hm, e⟩

end Algebra

namespace DGModule

variable {A B : DGAlgCat.{u} k} (φ : A ⟶ B) (M : SemifreeModule A)

/-- The map `m ↦ 1 ⊗ m` into the restriction of the base change. -/
noncomputable def toBaseChangeHom :
    M.toDGModule ⟶ (M.baseChange φ).toDGModule.restrictScalars φ where
  toLinearMap :=
    { toFun := fun x => M.toBaseChange φ x
      map_add' := (M.toBaseChange φ).map_add
      map_smul' := fun a x => M.toBaseChange_smul φ a x }
  map_mem hx := M.toBaseChange_mem φ hx
  map_d x := M.toBaseChange_d φ x

end DGModule

variable {R : CommDGAlgCat.{u} k} (hA : ∀ m < 0, R.obj.deg m = ⊥)

/-- A semifree module maps by an acyclic surjection to its base change to homology in degree
zero, if that is all the homology of the algebra. -/
theorem isAcyclicSurjection_toBaseChangeHom
    (hR : ∀ i : ℤ, i ≠ 0 → (DGModule.self R.obj).HomologyVanishes i)
    (M : SemifreeModule R.obj) :
    DGModule.IsAcyclicSurjection (DGModule.toBaseChangeHom (toZeroHomologyHom hA) M) := by
  let π := toZeroHomologyHom hA
  refine ⟨fun n y hy => ?_, fun n x hx hπ hd => ?_⟩
  · let y' : M.basis →₀ (zeroHomologyAlgebra R).carrier := y
    choose a ha he using fun i : M.basis =>
      exists_mem_toZeroHomologyHom_eq hA (b := y' i) (n := n - M.degree i) (hy i)
    let x : M.basis →₀ R.obj.carrier := ∑ i ∈ y'.support, Finsupp.single i (a i)
    refine ⟨x, sum_mem fun i _ => M.single_mem (ha i) (sub_add_cancel _ _), ?_⟩
    show M.toBaseChange π (∑ i ∈ y'.support, Finsupp.single i (a i)) = y'
    rw [map_sum]
    conv_rhs => rw [← y'.sum_single]
    exact Finset.sum_congr rfl fun i _ => (Finsupp.mapRange.addMonoidHom_apply _ _).trans
      ((Finsupp.mapRange_single (hf := map_zero π.toAlgHom.toRingHom.toAddMonoidHom)).trans
        (congrArg _ (he i)))
  · have hx' : x ∈ M.degSubgroup (n + 1 - 1) := by rw [add_sub_cancel_right]; exact hx
    obtain ⟨y, hy, hy₀, hdy⟩ := M.exists_kernel_primitive (B := fun _ : PUnit.{1} => _)
      (fun _ => π) (fun m a ha h₀ hda => by
        obtain ⟨c, hc, hc₀, e⟩ :=
          exists_primitive_toZeroHomologyHom hA hR ha (h₀ PUnit.unit) hda
        exact ⟨c, hc, fun _ => hc₀, e⟩)
      hx' (fun i _ => congrArg (fun w : M.basis →₀ (zeroHomologyAlgebra R).carrier => w i) hπ) hd
    exact ⟨y, hy, Finsupp.ext fun i => hy₀ i PUnit.unit, hdy⟩

end DerivedGeometry
