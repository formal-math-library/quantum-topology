import Canon.DerivedGeometry.DG.SingularSupport

/-!
# Homogeneous elements of the singularity ring as natural shifted endomorphisms

An element of degree `2k` of the singularity ring, that is one in the `k`-th power of the classes
of degree two, acts on the graded maps out of a semifree module by precomposition with one class
of endomorphisms of degree `-2k` of that module, and these classes commute with all classes of
maps. So it is a natural shifted endomorphism of semifree modules, and being killed by its powers
is a matter of these classes alone.

## Main results

* `DerivedGeometry.DG.exists_natural_class`: the natural family of classes.
* `DerivedGeometry.DG.forall_smul_eq_zero_iff`: an element kills every map out of `F` as soon as
  it kills the identity of `F`.
-/

universe u

open CategoryTheory DirectSum DerivedGeometry.DGModule

namespace DerivedGeometry.DG

variable {k : Type u} [CommRing k] {R : CommDGAlgCat.{u} k}

/-- The classes of degree two in the singularity ring, as a submodule. -/
noncomputable abbrev degreeTwoPart (R : CommDGAlgCat.{u} k) [Fact (IsSemifree R)] :
    Submodule (CommDGAlgCat.zeroHomology R) (SingularityRing R) :=
  LinearMap.range (SymmetricAlgebra.ι (CommDGAlgCat.zeroHomology R) (DegreeTwoClass R))

/-- If `x` acts by precomposition with a natural family of classes of degree `e`, then its product
with a class `ξ` of degree two does so with one of degree `-2 + e`. -/
lemma exists_natural_class_mul [Fact (IsSemifree R)] (ξ : DegreeTwoClass R) {x : SingularityRing R}
    {e : ℤ} (θ : ∀ F : SemifreeModule R.obj, homHomology F.toDGModule F.toDGModule e)
    (hθ : ∀ (F G : SemifreeModule R.obj) (n l : ℤ) (h₁ : n + e = l) (h₂ : e + n = l)
        (y : homHomology F.toDGModule G.toDGModule n),
      homComp h₁ (θ G) y = homComp h₂ y (θ F))
    (hθ' : ∀ (F G : SemifreeModule R.obj) (n l : ℤ) (h₂ : e + n = l)
        (y : homHomology F.toDGModule G.toDGModule n),
      x • DirectSum.of (fun m => homHomology F.toDGModule G.toDGModule m) n y =
        DirectSum.of _ l (homComp h₂ y (θ F))) :
    ∃ φ : ∀ F : SemifreeModule R.obj, homHomology F.toDGModule F.toDGModule (-2 + e),
      (∀ (F G : SemifreeModule R.obj) (n l : ℤ) (h₁ : n + (-2 + e) = l) (h₂ : -2 + e + n = l)
          (y : homHomology F.toDGModule G.toDGModule n),
        homComp h₁ (φ G) y = homComp h₂ y (φ F)) ∧
      ∀ (F G : SemifreeModule R.obj) (n l : ℤ) (h₂ : -2 + e + n = l)
          (y : homHomology F.toDGModule G.toDGModule n),
        (SymmetricAlgebra.ι (CommDGAlgCat.zeroHomology R) (DegreeTwoClass R) ξ * x) •
            DirectSum.of (fun m => homHomology F.toDGModule G.toDGModule m) n y =
          DirectSum.of _ l (homComp h₂ y (φ F)) := by
  refine ⟨fun F => homComp rfl (θ F) (contractAtiyah F ξ), fun F G n l h₁ h₂ z => ?_,
    fun F G n l h₂ z => ?_⟩
  · have c₁ : n + -2 = n - 2 := rfl
    have c₂ : n - 2 + e = l := by omega
    have c₃ : -2 + n = n - 2 := by omega
    have c₄ : n + e = l + 2 := by omega
    have c₅ : e + n = l + 2 := by omega
    have c₆ : -2 + (l + 2) = l := by omega
    rw [← homComp_assoc c₁ rfl c₂ h₁, contractAtiyah_natural c₁ c₃ ξ z,
      homComp_assoc c₃ c₄ c₂ c₆, hθ F G n (l + 2) c₄ c₅ z, ← homComp_assoc rfl c₅ h₂ c₆]
  · have c₅ : e + n = n + e := add_comm e n
    rw [mul_smul, hθ' F G n (n + e) c₅ z, ι_smul_of]
    obtain rfl : n + e - 2 = l := by omega
    exact congrArg (DirectSum.of _ _) (homComp_assoc rfl c₅ h₂ (by omega) _ _ _).symm

/-- An element `f` of degree `2j` acts by precomposition with a natural family of classes of
degree `-2j`. -/
theorem exists_natural_class [Fact (IsSemifree R)] {j : ℕ} {f : SingularityRing R}
    (hf : f ∈ degreeTwoPart R ^ j) {d : ℤ} (hd : d = -2 * j) :
    ∃ θ : ∀ F : SemifreeModule R.obj, homHomology F.toDGModule F.toDGModule d,
      (∀ (F G : SemifreeModule R.obj) (n l : ℤ) (h₁ : n + d = l) (h₂ : d + n = l)
          (y : homHomology F.toDGModule G.toDGModule n),
        homComp h₁ (θ G) y = homComp h₂ y (θ F)) ∧
      ∀ (F G : SemifreeModule R.obj) (n l : ℤ) (h₂ : d + n = l)
          (y : homHomology F.toDGModule G.toDGModule n),
        f • DirectSum.of (fun m => homHomology F.toDGModule G.toDGModule m) n y =
          DirectSum.of _ l (homComp h₂ y (θ F)) := by
  induction hf using Submodule.pow_induction_on_left' generalizing d with
  | algebraMap r =>
    obtain rfl : d = 0 := by simpa using hd
    obtain ⟨a, rfl⟩ := toZeroHomology_surjective r
    refine ⟨fun F => homClass (scalarCycle F.toDGModule a), fun F G n l h₁ h₂ y => ?_,
      fun F G n l h₂ y => ?_⟩
    · obtain rfl : n = l := by simpa using h₁
      exact (scalarCycle_comm a y).symm
    · obtain rfl : n = l := by simpa using h₂
      change singularityAction F G _ _ = _
      rw [AlgHom.commutes, Module.algebraMap_end_apply, ← DirectSum.of_smul, smul_homHomology,
        ← scalarCycle_comm]
  | add x y i _ _ ihx ihy =>
    obtain ⟨θ, hθ, hθ'⟩ := ihx hd
    obtain ⟨φ, hφ, hφ'⟩ := ihy hd
    refine ⟨fun F => θ F + φ F, fun F G n l h₁ h₂ z => ?_, fun F G n l h₂ z => ?_⟩
    · rw [map_add, AddMonoidHom.add_apply, map_add, hθ F G n l h₁ h₂, hφ F G n l h₁ h₂]
    · rw [add_smul, hθ' F G n l h₂, hφ' F G n l h₂, map_add, map_add]
  | mem_mul m hm i x _ ih =>
    obtain ⟨ξ, rfl⟩ := hm
    obtain ⟨e, rfl⟩ : ∃ e, d = -2 + e := ⟨d + 2, by omega⟩
    have he : e = -2 * (i : ℤ) := by
      push_cast at hd
      omega
    exact Exists.elim (ih he) fun θ h => exists_natural_class_mul ξ θ h.1 h.2

/-- An element that kills the identity of `F` in the graded endomorphisms kills all graded maps
out of `F`. -/
theorem forall_smul_eq_zero_iff [Fact (IsSemifree R)] {j : ℕ} {f : SingularityRing R}
    (hf : f ∈ degreeTwoPart R ^ j) (F : SemifreeModule R.obj) :
    f • DirectSum.of (fun m => homHomology F.toDGModule F.toDGModule m) 0
        (homId F.toDGModule) = 0 ↔
      ∀ (G : SemifreeModule R.obj) (y : TotalHom F G), f • y = 0 := by
  refine ⟨fun h G y => ?_, fun h => h F _⟩
  obtain ⟨θ, -, hθ⟩ := exists_natural_class hf rfl
  have hid : ∀ (d : ℤ) (c : homHomology F.toDGModule F.toDGModule d),
      homComp (add_zero d) (homId F.toDGModule) c = c := fun d c => by
    induction c using QuotientAddGroup.induction_on with
    | H g => exact congrArg homClass (Subtype.ext (AddMonoidHom.ext fun x => rfl))
  have hF : θ F = 0 := by
    rw [hθ F F 0 _ (add_zero _), hid] at h
    exact DirectSum.of_injective (β := fun m => homHomology F.toDGModule F.toDGModule m) _
      (h.trans (map_zero _).symm)
  induction y using DirectSum.induction_on with
  | zero => exact smul_zero f
  | of n y => rw [hθ F G n _ rfl, hF, map_zero, map_zero]
  | add a b ha hb => rw [smul_add, ha, hb, add_zero]

end DerivedGeometry.DG
