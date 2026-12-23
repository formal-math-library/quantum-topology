import Mathlib.Algebra.Ring.Action.Group
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.Topology.Algebra.Group.GroupTopology
import Mathlib.Topology.Algebra.MulAction
import Mathlib.Topology.Algebra.Ring.Basic
import Mathlib.Topology.ContinuousMap.Algebra

/-!
# The natural topology of a ring with an inverted element

For a topological ring `A` and `p ∈ A`, the ring `A[1/p]` gets the finest group topology for which
all the maps `A → A[1/p]`, `a ↦ a / pⁿ`, are continuous. Multiplication on `A[1/p]` is continuous
in each variable, but `A[1/p]` need not be a topological ring.
-/

namespace ComplementaryLemmas.PhiGamma

variable {A : Type*} [CommRing A]

/-- The ring `A[1/p]`, to be given its natural topology. -/
def Fractions (p : A) : Type _ :=
  Localization.Away p

namespace Fractions

section Algebra

variable (p : A)

noncomputable instance : CommRing (Fractions p) :=
  inferInstanceAs (CommRing (Localization.Away p))

noncomputable instance : Algebra A (Fractions p) :=
  inferInstanceAs (Algebra A (Localization.Away p))

instance : IsLocalization.Away p (Fractions p) :=
  inferInstanceAs (IsLocalization.Away p (Localization.Away p))

/-- The map `A → A[1/p]`, `a ↦ a / pⁿ`. -/
noncomputable def divPow (n : ℕ) : A →+ Fractions p :=
  (AddMonoidHom.mulLeft (IsLocalization.Away.invSelf p ^ n)).comp
    (algebraMap A (Fractions p)).toAddMonoidHom

theorem divPow_apply (n : ℕ) (a : A) :
    divPow p n a = IsLocalization.Away.invSelf p ^ n * algebraMap A (Fractions p) a :=
  rfl

/-- Every element of `A[1/p]` is of the form `a / pⁿ`. -/
theorem exists_divPow_eq (x : Fractions p) : ∃ n a, divPow p n a = x := by
  obtain ⟨n, a, h⟩ := IsLocalization.Away.surj p x
  refine ⟨n, a, ?_⟩
  rw [divPow_apply, ← h, mul_comm x, ← mul_assoc, ← mul_pow, mul_comm _ (algebraMap A _ p),
    IsLocalization.Away.mul_invSelf, one_pow, one_mul]

theorem divPow_mul_divPow (m n : ℕ) (a b : A) :
    divPow p m a * divPow p n b = divPow p (m + n) (a * b) := by
  simp only [divPow_apply, map_mul, pow_add]
  ring

end Algebra

section Action

variable (p : ℕ)

/-- The endomorphism of `A[1/p]` induced by an endomorphism of `A`. -/
noncomputable def map (σ : A →+* A) : Fractions (p : A) →+* Fractions (p : A) :=
  IsLocalization.Away.lift (p : A) (g := (algebraMap A (Fractions (p : A))).comp σ) (by
    rw [RingHom.comp_apply, map_natCast]
    exact IsLocalization.Away.algebraMap_isUnit (p : A))

theorem map_algebraMap (σ : A →+* A) (a : A) :
    map p σ (algebraMap A _ a) = algebraMap A _ (σ a) :=
  IsLocalization.Away.lift_eq _ _ _

theorem map_divPow (σ : A →+* A) (n : ℕ) (a : A) :
    map p σ (divPow (p : A) n a) = divPow (p : A) n (σ a) := by
  have h : map p σ (IsLocalization.Away.invSelf (p : A)) = IsLocalization.Away.invSelf (p : A) := by
    have h1 := IsLocalization.Away.mul_invSelf (S := Fractions (p : A)) (p : A)
    have h2 := congrArg (map p σ) h1
    rw [map_mul, map_one, map_algebraMap, map_natCast] at h2
    exact (IsLocalization.Away.algebraMap_isUnit (p : A)).mul_left_cancel (h2.trans h1.symm)
  rw [divPow_apply, map_mul, map_pow, h, map_algebraMap, divPow_apply]

variable {Γ : Type*} [Group Γ] [MulSemiringAction Γ A]

/-- The action on `A[1/p]` of a group that acts on `A`. -/
noncomputable instance : MulSemiringAction Γ (Fractions (p : A)) where
  smul g := map p (MulSemiringAction.toRingHom Γ A g)
  one_smul x := by
    obtain ⟨n, a, rfl⟩ := exists_divPow_eq (p : A) x
    exact (map_divPow p _ n a).trans (congrArg _ (one_smul Γ a))
  mul_smul g h x := by
    obtain ⟨n, a, rfl⟩ := exists_divPow_eq (p : A) x
    refine (map_divPow p _ n a).trans ((congrArg _ (mul_smul g h a)).trans (Eq.symm ?_))
    exact (congrArg (map p _) (map_divPow p _ n a)).trans (map_divPow p _ n _)
  smul_zero g := map_zero (map p _)
  smul_add g := map_add (map p _)
  smul_one g := map_one (map p _)
  smul_mul g := map_mul (map p _)

theorem smul_divPow (g : Γ) (n : ℕ) (a : A) : g • divPow (p : A) n a = divPow (p : A) n (g • a) :=
  map_divPow p _ n a

theorem smul_algebraMap (g : Γ) (a : A) :
    g • algebraMap A (Fractions (p : A)) a = algebraMap A _ (g • a) :=
  map_algebraMap p _ a

/-- The endomorphism of `A[1/p]` commutes with a group if the endomorphism of `A` does. -/
theorem map_smul_of_commutes {σ : A →+* A} (hσ : ∀ (g : Γ) (a : A), σ (g • a) = g • σ a) (g : Γ)
    (x : Fractions (p : A)) : map p σ (g • x) = g • map p σ x := by
  obtain ⟨n, a, rfl⟩ := exists_divPow_eq (p : A) x
  rw [smul_divPow, map_divPow, map_divPow, smul_divPow, hσ]

end Action

section Topology

variable [TopologicalSpace A]

/-- The natural topology of `A[1/p]`: the finest group topology for which all the maps
`a ↦ a / pⁿ` are continuous. -/
noncomputable def naturalTopology (p : A) : AddGroupTopology (Fractions p) :=
  ⨆ n, AddGroupTopology.coinduced (divPow p n)

noncomputable instance (p : A) : TopologicalSpace (Fractions p) :=
  (naturalTopology p).toTopologicalSpace

instance (p : A) : IsTopologicalAddGroup (Fractions p) :=
  (naturalTopology p).toIsTopologicalAddGroup

theorem continuous_divPow (p : A) (n : ℕ) : Continuous (divPow p n) :=
  continuous_le_rng (AddGroupTopology.toTopologicalSpace_le.2
    (le_iSup (fun n => AddGroupTopology.coinduced (divPow p n)) n))
    (AddGroupTopology.coinduced_continuous _)

/-- A homomorphism from `A[1/p]` to a topological group is continuous if all its composites with
the maps `a ↦ a / pⁿ` are. -/
theorem continuous_of_divPow {p : A} {C : Type*} [AddCommGroup C] [TopologicalSpace C]
    [IsTopologicalAddGroup C] (g : Fractions p →+ C)
    (h : ∀ n, Continuous fun a => g (divPow p n a)) : Continuous g := by
  rw [continuous_iff_le_induced]
  let t : AddGroupTopology (Fractions p) :=
    ⟨.induced g inferInstance, topologicalAddGroup_induced g⟩
  refine (AddGroupTopology.toTopologicalSpace_le (y := t)).2 (iSup_le fun n => sInf_le ?_)
  show TopologicalSpace.coinduced (divPow p n) _ ≤ .induced g _
  rw [← continuous_iff_coinduced_le, continuous_induced_rng]
  exact h n

/-- Multiplication on `A[1/p]` is continuous in each variable. -/
instance [ContinuousMul A] (p : A) : SeparatelyContinuousMul (Fractions p) := by
  have key (x : Fractions p) : Continuous (x * ·) := by
    obtain ⟨m, a, rfl⟩ := exists_divPow_eq p x
    refine continuous_of_divPow (AddMonoidHom.mulLeft (divPow p m a)) fun n => ?_
    simp only [AddMonoidHom.coe_mulLeft, divPow_mul_divPow]
    exact (continuous_divPow p _).comp (continuous_const.mul continuous_id)
  exact ⟨key _, (key _).congr fun _ => mul_comm _ _⟩

/-- A locally compact group that acts continuously on `A` acts continuously on `A[1/p]`. -/
instance (p : ℕ) {Γ : Type*} [Group Γ] [MulSemiringAction Γ A] [TopologicalSpace Γ]
    [LocallyCompactSpace Γ] [ContinuousSMul Γ A] : ContinuousSMul Γ (Fractions (p : A)) where
  continuous_smul := by
    have hact (x : Fractions (p : A)) : Continuous fun g : Γ => g • x := by
      obtain ⟨n, a, rfl⟩ := exists_divPow_eq (p : A) x
      simp only [smul_divPow]
      exact (continuous_divPow _ n).comp (continuous_id.smul continuous_const)
    let F : Fractions (p : A) →+ C(Γ, Fractions (p : A)) :=
      { toFun := fun x => ⟨fun g => g • x, hact x⟩
        map_zero' := ContinuousMap.ext fun g => smul_zero g
        map_add' := fun x y => ContinuousMap.ext fun g => smul_add g x y }
    have hF : Continuous F := continuous_of_divPow F fun n => by
      refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
      show Continuous fun q : A × Γ => q.2 • divPow (p : A) n q.1
      simp only [smul_divPow]
      exact (continuous_divPow _ n).comp (continuous_snd.smul continuous_fst)
    exact ContinuousEval.continuous_eval.comp
      ((hF.comp continuous_snd).prodMk continuous_fst)

end Topology

end Fractions

end ComplementaryLemmas.PhiGamma
