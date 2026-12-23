/-
First properties of the torsion of a representation on the generators of a splitting.
-/
import Canon.Bridge.Proofs.Gauge.SplittingTorsion.Marking
import Canon.Lemmas.Gauge.SplittingTorsion.PairInvariance
import Canon.Other.Proofs.Lemmas.Manifold.BasePointPath

/-!
# Generators of a splitting and changes of them

The words of generators of a splitting satisfy the relation of the surface and the two
representations agree on the surface.  The torsion does not depend on the path from the base
point, nor on the generators as long as those of the surface differ by an automorphism of the
free group that keeps the relator up to inversion and conjugation.

* `Gauge.SplittingTorsion.SplittingGenerators.torsion_eq_of_path`.
* `Gauge.SplittingTorsion.SplittingGenerators.torsion_eq_of_generators`.
-/

open Set Topology Matrix FundamentalGroup Canon
open scoped Manifold

noncomputable section

namespace Gauge.SplittingTorsion.SplittingGenerators

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {g : ℕ} {U V : Set M} (S : SplittingGenerators g U V)

/-- The inclusion of the surface in the first handlebody. -/
abbrev inclLeft (U V : Set M) : C(↥(U ∩ V), U) :=
  ⟨Set.inclusion inter_subset_left, continuous_inclusion inter_subset_left⟩

/-- The inclusion of the surface in the second handlebody. -/
abbrev inclRight (U V : Set M) : C(↥(U ∩ V), V) :=
  ⟨Set.inclusion inter_subset_right, continuous_inclusion inter_subset_right⟩

/-- The inclusion of the surface in the manifold. -/
abbrev inclSurface (U V : Set M) : C(↥(U ∩ V), M) := ⟨Subtype.val, continuous_subtype_val⟩

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] in
theorem lift_leftWord : FreeGroup.lift S.leftWord =
    (S.freeLeft.symm.toMonoidHom.comp (FundamentalGroup.map (inclLeft U V) S.base)).comp
      (FreeGroup.lift S.generator) :=
  FreeGroup.ext_hom _ _ fun j => by simp [leftWord]

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] in
theorem lift_rightWord : FreeGroup.lift S.rightWord =
    (S.freeRight.symm.toMonoidHom.comp (FundamentalGroup.map (inclRight U V) S.base)).comp
      (FreeGroup.lift S.generator) :=
  FreeGroup.ext_hom _ _ fun j => by simp [rightWord]

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] in
theorem lift_generator_orientableWord :
    FreeGroup.lift S.generator (SurfaceWord.orientableWord g) = 1 := by
  have h : SurfaceWord.orientableWord g ∈
      (FreeGroup.lift fun p : Fin g × Fin 2 => ![S.a p.1, S.b p.1] p.2).ker :=
    S.generators.ker_eq ▸ Subgroup.subset_normalClosure rfl
  exact h

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] in
theorem lift_leftWord_orientableWord :
    FreeGroup.lift S.leftWord (SurfaceWord.orientableWord g) = 1 := by
  rw [lift_leftWord, MonoidHom.comp_apply, lift_generator_orientableWord, map_one]

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] in
theorem lift_rightWord_orientableWord :
    FreeGroup.lift S.rightWord (SurfaceWord.orientableWord g) = 1 := by
  rw [lift_rightWord, MonoidHom.comp_apply, lift_generator_orientableWord, map_one]

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] in
/-- On the surface the loops of the first handlebody are those of the surface. -/
theorem leftLoops_comp_lift_leftWord :
    S.leftLoops.comp (FreeGroup.lift S.leftWord) =
      (FundamentalGroup.map (inclSurface U V) S.base).comp (FreeGroup.lift S.generator) := by
  refine FreeGroup.ext_hom _ _ fun j => ?_
  simp only [MonoidHom.comp_apply, FreeGroup.lift_apply_of, leftWord, leftLoops,
    MulEquiv.coe_toMonoidHom, MulEquiv.apply_symm_apply]
  exact (fundamentalGroup_map_comp _ (inclLeft U V) (S.generator j)).symm

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] in
/-- On the surface the loops of the second handlebody are those of the surface. -/
theorem rightLoops_comp_lift_rightWord :
    S.rightLoops.comp (FreeGroup.lift S.rightWord) =
      (FundamentalGroup.map (inclSurface U V) S.base).comp (FreeGroup.lift S.generator) := by
  refine FreeGroup.ext_hom _ _ fun j => ?_
  simp only [MonoidHom.comp_apply, FreeGroup.lift_apply_of, rightWord, rightLoops,
    MulEquiv.coe_toMonoidHom, MulEquiv.apply_symm_apply]
  exact (fundamentalGroup_map_comp _ (inclRight U V) (S.generator j)).symm

variable {n : Type} [Fintype n] [DecidableEq n] {x₀ : M}
  (ρ : FundamentalGroup M x₀ →* specialOrthogonalGroup n ℝ) (q : Path x₀ (S.base : M))

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] in
theorem det_matrixRep (x : FundamentalGroup M S.base) : (S.matrixRep ρ q x).det = 1 :=
  (mem_specialOrthogonalGroup_iff.1
    (ρ ((fundamentalGroupMulEquivOfPath q).symm x)).2).2

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] in
theorem matrixRep_comp_agree :
    ((S.matrixRep ρ q).comp S.leftLoops).comp (FreeGroup.lift S.leftWord) =
      ((S.matrixRep ρ q).comp S.rightLoops).comp (FreeGroup.lift S.rightWord) := by
  rw [MonoidHom.comp_assoc, MonoidHom.comp_assoc, leftLoops_comp_lift_leftWord,
    rightLoops_comp_lift_rightWord]

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] in
/-- The torsion does not depend on the path from the base point. -/
theorem torsion_eq_of_path (q' : Path x₀ (S.base : M)) : S.torsion ρ q' = S.torsion ρ q := by
  set l : FundamentalGroup M x₀ := fromPath ⟦q'.trans q.symm⟧
  have key : ∀ x, fundamentalGroupMulEquivOfPath (q'.trans q.symm)
      ((fundamentalGroupMulEquivOfPath q').symm x) = (fundamentalGroupMulEquivOfPath q).symm x :=
    fun x => by rw [equivOfPath_trans, MulEquiv.apply_symm_apply, equivOfPath_symm]
  set h : Matrix n n ℝ := (ρ l⁻¹ : Matrix n n ℝ)
  have hc : ∀ x, S.matrixRep ρ q' x * h = h * S.matrixRep ρ q x := fun x => by
    have hx := key x
    rw [equivOfPath_loop] at hx
    show (ρ ((fundamentalGroupMulEquivOfPath q').symm x) : Matrix n n ℝ) * h =
      h * (ρ ((fundamentalGroupMulEquivOfPath q).symm x) : Matrix n n ℝ)
    rw [← hx, ← Submonoid.coe_mul, ← Submonoid.coe_mul, ← map_mul, ← map_mul]
    congr 2
    simp only [l]
    group
  exact pairTorsion_conj S.lift_leftWord_orientableWord S.lift_rightWord_orientableWord
    (S.matrixRep_comp_agree ρ q)
    (by rw [(mem_specialOrthogonalGroup_iff.1 (ρ l⁻¹).2).2, one_pow]) (fun _ => hc _) fun _ => hc _

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] in
/-- **Changes of generators.**  Generators of one splitting whose surface generators differ,
along a path, by an automorphism that keeps the relator up to inversion and conjugation give the
same torsion. -/
theorem torsion_eq_of_generators (S' : SplittingGenerators g U V)
    (s : FreeGroup (Fin g × Fin 2) ≃* FreeGroup (Fin g × Fin 2)) {c : FreeGroup (Fin g × Fin 2)}
    (hs : s (SurfaceWord.orientableWord g) = c * SurfaceWord.orientableWord g * c⁻¹ ∨
      s (SurfaceWord.orientableWord g) = c * (SurfaceWord.orientableWord g)⁻¹ * c⁻¹)
    (p : Path S.base S'.base)
    (h : ∀ j, S'.generator j =
      fundamentalGroupMulEquivOfPath p (FreeGroup.lift S.generator (s (FreeGroup.of j))))
    (q' : Path x₀ (S'.base : M)) : S'.torsion ρ q' = S.torsion ρ q := by
  let α := (S.freeLeft.trans (fundamentalGroupMulEquivOfPath
    (p.map (inclLeft U V).continuous))).trans S'.freeLeft.symm
  let β := (S.freeRight.trans (fundamentalGroupMulEquivOfPath
    (p.map (inclRight U V).continuous))).trans S'.freeRight.symm
  have hl : S'.leftWord = fun j => α (FreeGroup.lift S.leftWord (s (FreeGroup.of j))) := by
    funext j
    rw [S.lift_leftWord, leftWord, h]
    simp only [α, MulEquiv.trans_apply, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
      MulEquiv.apply_symm_apply]
    exact congrArg S'.freeLeft.symm (map_equivOfPath (inclLeft U V) p _)
  have hr : S'.rightWord = fun j => β (FreeGroup.lift S.rightWord (s (FreeGroup.of j))) := by
    funext j
    rw [S.lift_rightWord, rightWord, h]
    simp only [β, MulEquiv.trans_apply, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
      MulEquiv.apply_symm_apply]
    exact congrArg S'.freeRight.symm (map_equivOfPath (inclRight U V) p _)
  let pM : Path (S.base : M) (S'.base : M) := p.map continuous_subtype_val
  rw [S'.torsion_eq_of_path ρ (q.trans pM) q']
  have hrep : ∀ x, S'.matrixRep ρ (q.trans pM) (fundamentalGroupMulEquivOfPath pM x) =
      S.matrixRep ρ q x := fun x => by
    show (ρ ((fundamentalGroupMulEquivOfPath (q.trans pM)).symm
      (fundamentalGroupMulEquivOfPath pM x)) : Matrix n n ℝ) =
        (ρ ((fundamentalGroupMulEquivOfPath q).symm x) : Matrix n n ℝ)
    congr 2
    rw [MulEquiv.symm_apply_eq, equivOfPath_trans, MulEquiv.apply_symm_apply]
  have hu : ((S.matrixRep ρ q).comp S.leftLoops).comp α.symm.toMonoidHom =
      (S'.matrixRep ρ (q.trans pM)).comp S'.leftLoops := MonoidHom.ext fun w => by
    obtain ⟨x, rfl⟩ := α.surjective w
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply]
    rw [← hrep]
    congr 1
    simp only [leftLoops, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, α, MulEquiv.trans_apply,
      MulEquiv.apply_symm_apply]
    exact (map_equivOfPath (⟨Subtype.val, continuous_subtype_val⟩ : C(↥U, M))
      (p.map (inclLeft U V).continuous) (S.freeLeft x)).symm
  have hv : ((S.matrixRep ρ q).comp S.rightLoops).comp β.symm.toMonoidHom =
      (S'.matrixRep ρ (q.trans pM)).comp S'.rightLoops := MonoidHom.ext fun w => by
    obtain ⟨x, rfl⟩ := β.surjective w
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply]
    rw [← hrep]
    congr 1
    simp only [rightLoops, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, β, MulEquiv.trans_apply,
      MulEquiv.apply_symm_apply]
    exact (map_equivOfPath (⟨Subtype.val, continuous_subtype_val⟩ : C(↥V, M))
      (p.map (inclRight U V).continuous) (S.freeRight x)).symm
  rw [torsion, torsion, ← hu, ← hv, hl, hr]
  exact pairTorsion_changeGenerators (fun _ => S.det_matrixRep ρ q _)
    (fun _ => S.det_matrixRep ρ q _) S.lift_leftWord_orientableWord
    S.lift_rightWord_orientableWord (S.matrixRep_comp_agree ρ q) α.symm β.symm s hs

end Gauge.SplittingTorsion.SplittingGenerators
