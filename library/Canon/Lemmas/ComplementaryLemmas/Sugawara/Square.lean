import Canon.Lemmas.ComplementaryLemmas.Sugawara.Extension
import Canon.Lemmas.ComplementaryLemmas.Sugawara.Level
import Canon.RepresentationTheory.GeometricLanglands.CriticalLevel.VacuumCenter

/-!
# A Segal–Sugawara element outside the square of the kernel

Let `I` be the ideal of the central elements that act by zero on the vacuum module `V`.  The square
of `I` kills every extension of `V` by `V`, but at the critical level the Segal–Sugawara operator of
index two does not kill the extension given by the vector field `t⁻¹ ∂ₜ`.

## Main results

* `ComplementaryLemmas.Sugawara.app_vacuumExtension_eq_zero`: the square of `I` kills this extension.
* `ComplementaryLemmas.Sugawara.notMem_sq_ker`: the Segal–Sugawara element of index two is not in it.
-/

universe u v w

open scoped TensorProduct IsMulCommutative ModuleCat
open CategoryTheory LieAlgebra FormalAffineKacMoody LieModule.Cohomology

noncomputable section

namespace ComplementaryLemmas.Sugawara

variable {k : Type u} [Field k] [CharZero k] {g : Type v} [LieRing g] [LieAlgebra k g]
  {κ : LinearMap.BilinForm k g} {hκ : κ.lieInvariant g} {hκs : κ.IsSymm}

variable (κ hκ hκs) in
/-- The extension of the vacuum module by itself, as a smooth module. -/
abbrev vacuumExtension : SmoothModule.{u, v, max u v} k g κ hκ hκs :=
  ⟨ModuleCat.of _ (PoleExtension (VacuumModule k g κ hκ hκs)),
    PoleExtension.isSmooth (isSmooth_vacuumModule κ hκ hκs)⟩

/-- A central element that kills the vacuum module kills the submodule of the extension, and it maps
the extension to the submodule. -/
theorem app_vacuumExtension {z : CompletedCenter k g κ hκ hκs}
    (hz : z ∈ RingHom.ker (centerToVacuumEnd k g κ hκ hκs)) :
    (∀ v, (z.app (vacuumExtension κ hκ hκs)).hom.hom (PoleExtension.pair 0 v) = 0) ∧
      ∀ m, ∃ v, (z.app (vacuumExtension κ hκ hκs)).hom.hom m = PoleExtension.pair 0 v := by
  let V : SmoothModule.{u, v, max u v} k g κ hκ hκs :=
    ⟨ModuleCat.of _ (VacuumModule k g κ hκ hκs), isSmooth_vacuumModule κ hκ hκs⟩
  have hV (v : VacuumModule k g κ hκ hκs) : (z.app V).hom.hom v = 0 :=
    LinearMap.congr_fun (RingHom.mem_ker.1 hz) v
  let i : V ⟶ vacuumExtension κ hκ hκs :=
    ObjectProperty.homMk (ModuleCat.ofHom (PoleExtension.inclusion κ hκ hκs _))
  let p : vacuumExtension κ hκ hκs ⟶ V :=
    ObjectProperty.homMk (ModuleCat.ofHom (PoleExtension.projection κ hκ hκs _))
  refine ⟨fun v ↦ ?_, fun m ↦ ⟨((z.app (vacuumExtension κ hκ hκs)).hom.hom m).2, Prod.ext ?_ rfl⟩⟩
  · have h := congrArg (fun f ↦ f.hom.hom v) (z.naturality i)
    exact h.trans ((congrArg _ (hV v)).trans (map_zero (PoleExtension.inclusion κ hκ hκs _)))
  · have h := congrArg (fun f ↦ f.hom.hom m) (z.naturality p)
    exact h.symm.trans (hV _)

/-- **The square of the kernel kills the extension** of the vacuum module by itself. -/
theorem app_vacuumExtension_eq_zero {z : CompletedCenter k g κ hκ hκs}
    (hz : z ∈ RingHom.ker (centerToVacuumEnd k g κ hκ hκs) ^ 2)
    (m : PoleExtension (VacuumModule k g κ hκ hκs)) :
    (z.app (vacuumExtension κ hκ hκs)).hom.hom m = 0 := by
  let K : Ideal (CompletedCenter k g κ hκ hκs) :=
    { carrier := {z | ∀ m, (z.app (vacuumExtension κ hκ hκs)).hom.hom m = 0}
      add_mem' := fun {a b} ha hb m ↦ (congrArg₂ (· + ·) (ha m) (hb m)).trans (add_zero _)
      zero_mem' := fun m ↦ rfl
      smul_mem' := fun a b hb m ↦
        (congrArg _ (hb m)).trans (a.app (vacuumExtension κ hκ hκs)).hom.hom.map_zero }
  suffices h : RingHom.ker (centerToVacuumEnd k g κ hκ hκs) ^ 2 ≤ K from h hz m
  rw [pow_two, Ideal.mul_le]
  intro a ha b hb m
  obtain ⟨v, hv⟩ := (app_vacuumExtension hb).2 m
  exact (congrArg _ hv).trans ((app_vacuumExtension ha).1 v)

/-- The Segal–Sugawara operator of index two on a vector that is killed by all modes of non-negative
index other than one. -/
theorem sugawaraSum_two_apply {M : Type*} [AddCommGroup M] [Module k M] {ℓ : k} (J : Currents κ ℓ M)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (h : κ.Nondegenerate) (b : Module.Basis ι k g)
    (hs : κ.IsSymm) {v : M} (hv : ∀ m, 0 ≤ m → m ≠ 1 → ∀ x, J.mode m x v = 0) :
    J.sugawaraSum h b hs 2 v = ∑ i, J.mode 1 (b i) (J.mode 1 (κ.dualBasis h b i) v) := by
  rw [J.sugawaraSum_apply_eq_sum h b hs 2 (N := 2) (a := 0) (c := 2) (by norm_num)
    (fun m hm ↦ hv m (by omega) (by omega)) le_rfl le_rfl, Finset.sum_eq_single_of_mem 1 (by simp)]
  · rw [Currents.orderedPair, Currents.orderConstant, if_neg (by norm_num), zero_smul, sub_zero,
      Currents.pairMode, LinearMap.sum_apply]
    rfl
  · intro p hp hp1
    rw [Currents.orderedPair, Currents.orderConstant, if_neg (by norm_num), zero_smul, sub_zero]
    rw [Finset.mem_Icc] at hp
    exact J.pairMode_apply_eq_zero h b (hv _ (by omega) (by omega))

/-- The product of a mode of index one and a mode of index minus one multiplies the vacuum vector by
the value of the form. -/
theorem mode_one_smul_mode_neg_one_smul_vacuum (x y : g) :
    loop k g κ hκ hκs (FormalLoopAlgebra.mode k x 1) •
        loop k g κ hκ hκs (FormalLoopAlgebra.mode k y (-1)) • vacuum k g κ hκ hκs =
      algebraMap k (Enveloping k g κ hκ hκs) (κ x y) • vacuum k g κ hκ hκs := by
  have h := congrArg (· • vacuum k g κ hκ hκs) (loop_mul_loop_sub κ hκ hκs
    (FormalLoopAlgebra.mode k x 1) (FormalLoopAlgebra.mode k y (-1)))
  simp only [sub_smul, mul_smul, add_smul, lie_mode, cocycleMap_mode] at h
  have h₁ : loop k g κ hκ hκs (FormalLoopAlgebra.mode k x 1) • vacuum k g κ hκ hκs = 0 :=
    loop_smul_vacuum (mode_mem_congruence x (by norm_num))
  have h₂ : loop k g κ hκ hκs (FormalLoopAlgebra.mode k ⁅x, y⁆ (1 + -1)) •
      vacuum k g κ hκ hκs = 0 := loop_smul_vacuum (mode_mem_congruence _ (by norm_num))
  rwa [h₁, h₂, smul_zero, sub_zero, zero_add, if_pos (by norm_num), Int.cast_one, one_mul] at h

/-- The modes on the vector over the vacuum vector. -/
theorem mode_smul_pair_vacuum (x : g) {m : ℤ} (hm : 0 ≤ m) :
    loop k g κ hκ hκs (FormalLoopAlgebra.mode k x m) •
        PoleExtension.pair (vacuum k g κ hκ hκs) 0 =
      PoleExtension.inclusion κ hκ hκs _ (-(loop k g κ hκ hκs
        ((m : k) • FormalLoopAlgebra.mode k x (m - 2)) • vacuum k g κ hκ hκs)) := by
  rw [PoleExtension.loop_smul, loop_smul_vacuum (mode_mem_congruence x (by exact_mod_cast hm)),
    smul_zero, zero_sub, poleField_mode, PoleExtension.inclusion_apply]

variable (κ hκ hκs) in
/-- The product of the modes of index one of two elements on the vector over the vacuum vector. -/
theorem mode_one_smul_mode_one_smul_pair (x y : g) :
    loop k g κ hκ hκs (FormalLoopAlgebra.mode k x 1) •
        loop k g κ hκ hκs (FormalLoopAlgebra.mode k y 1) •
          PoleExtension.pair (vacuum k g κ hκ hκs) 0 =
      PoleExtension.inclusion κ hκ hκs _
        (-(algebraMap k (Enveloping k g κ hκ hκs) (κ x y) • vacuum k g κ hκ hκs)) := by
  have h : ((1 : ℤ) : k) • FormalLoopAlgebra.mode k y (1 - 2) =
      FormalLoopAlgebra.mode k y (-1) := by
    rw [Int.cast_one, one_smul]
    norm_num
  rw [mode_smul_pair_vacuum y zero_le_one, h]
  refine ((PoleExtension.inclusion κ hκ hκs _).map_smul _ _).symm.trans (congrArg _ ?_)
  rw [smul_neg, mode_one_smul_mode_neg_one_smul_vacuum]

variable [FiniteDimensional k g] [IsKilling k g] {hκ : (kacMoodyForm k g).lieInvariant g}
  {hκs : (kacMoodyForm k g).IsSymm}

/-- The Segal–Sugawara operator of index two does not kill the extension of the vacuum module. -/
theorem sugawaraSum_two_ne_zero [Nontrivial g]
    (hc : kacMoodyForm k g = (1 : k) • kacMoodyForm k g) {W : Type w} [AddCommGroup W] [Module k W]
    [Module (Enveloping k g (kacMoodyForm k g) hκ hκs) W]
    [IsScalarTower k (Enveloping k g (kacMoodyForm k g) hκ hκs) W]
    (hW : IsSmooth k g (kacMoodyForm k g) hκ hκs W)
    (f : PoleExtension (VacuumModule k g (kacMoodyForm k g) hκ hκs)
      →ₗ[Enveloping k g (kacMoodyForm k g) hκ hκs] W) (hf : Function.Injective f) :
    (levelCurrents hc hW).sugawaraSum kacMoodyForm_nondegenerate (Module.finBasis k g)
      (kacMoodyForm_isSymm k g) 2 (f (PoleExtension.pair (vacuum k g _ hκ hκs) 0)) ≠ 0 := by
  have hJ (m : ℤ) (x : g) (v) : (levelCurrents hc hW).mode m x (f v) =
      f (loop k g _ hκ hκs (FormalLoopAlgebra.mode k x m) • v) := (f.map_smul _ _).symm
  have hv (m : ℤ) (hm : 0 ≤ m) (hm1 : m ≠ 1) (x : g) : (levelCurrents hc hW).mode m x
      (f (PoleExtension.pair (vacuum k g _ hκ hκs) 0)) = 0 := by
    have h : (m : k) • FormalLoopAlgebra.mode k x (m - 2) ∈ FormalLoopAlgebra.congruence k g 0 := by
      rcases eq_or_ne m 0 with rfl | h0
      · rw [Int.cast_zero, zero_smul]
        exact zero_mem _
      · exact Submodule.smul_mem _ _ (mode_mem_congruence x (by norm_num; omega))
    rw [hJ, mode_smul_pair_vacuum x hm, loop_smul_vacuum h, neg_zero, map_zero, map_zero]
  have hb (i) : (levelCurrents hc hW).mode 1 (Module.finBasis k g i) ((levelCurrents hc hW).mode 1
      ((kacMoodyForm k g).dualBasis kacMoodyForm_nondegenerate (Module.finBasis k g) i)
        (f (PoleExtension.pair (vacuum k g _ hκ hκs) 0))) =
          f (PoleExtension.inclusion _ hκ hκs _ (-vacuum k g _ hκ hκs)) := by
    refine (congrArg _ (hJ _ _ _)).trans ((hJ _ _ _).trans (congrArg f ?_))
    refine (mode_one_smul_mode_one_smul_pair _ _ _ _ _).trans (congrArg _ (congrArg _ ?_))
    rw [(kacMoodyForm_isSymm k g).eq, LinearMap.BilinForm.apply_dualBasis_left, if_pos rfl, map_one,
      one_smul]
  intro h0
  rw [sugawaraSum_two_apply _ _ _ _ hv, Finset.sum_congr rfl fun i _ ↦ hb i, Finset.sum_const,
    ← Nat.cast_smul_eq_nsmul k] at h0
  have h1 := hf (((smul_eq_zero.1 h0).resolve_left (Nat.cast_ne_zero.2 ?_)).trans f.map_zero.symm)
  · exact vacuum_ne_zero _ _ _ (neg_eq_zero.1 (congrArg Prod.snd h1))
  · rw [Finset.card_univ, Fintype.card_fin]
    exact Module.finrank_pos.ne'

/-- **The Segal–Sugawara element of index two is not in the square of the kernel** of the map from
the centre to the endomorphisms of the vacuum module. -/
theorem notMem_sq_ker [Nontrivial g] (hc : kacMoodyForm k g = (1 : k) • kacMoodyForm k g)
    {z : CompletedCenter k g (kacMoodyForm k g) hκ hκs}
    (hz : ∀ (M : SmoothModule.{u, v, max u v} k g (kacMoodyForm k g) hκ hκs) (v : M.obj),
      (z.app M).hom.hom v = (2 : k)⁻¹ • (levelCurrents hc M.property).sugawaraSum
        kacMoodyForm_nondegenerate (Module.finBasis k g) (kacMoodyForm_isSymm k g) 2 v) :
    z ∉ RingHom.ker (centerToVacuumEnd k g (kacMoodyForm k g) hκ hκs) ^ 2 := by
  intro hz'
  obtain ⟨M, f, hf, h⟩ : ∃ (M : SmoothModule.{u, v, max u v} k g (kacMoodyForm k g) hκ hκs)
      (f : PoleExtension (VacuumModule k g (kacMoodyForm k g) hκ hκs)
        →ₗ[Enveloping k g (kacMoodyForm k g) hκ hκs] M.obj), Function.Injective f ∧
          ∀ m, (z.app M).hom.hom (f m) = 0 :=
    ⟨vacuumExtension _ hκ hκs, LinearMap.id, Function.injective_id,
      app_vacuumExtension_eq_zero hz'⟩
  exact sugawaraSum_two_ne_zero hc M.property f hf
    ((smul_eq_zero.1 ((hz M _).symm.trans (h _))).resolve_left (inv_ne_zero two_ne_zero))

end ComplementaryLemmas.Sugawara
