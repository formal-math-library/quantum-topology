import Canon.AlgebraicTopology.Spectrum.Orthogonal.Borel
import Canon.AlgebraicTopology.Spectrum.ContinuousFunctor

/-!
# Tests of the global Borel theory

The maps fixed by `O(n)` are the equivariant ones, the map `R → bR` is a homotopy equivalence on
every level, and the global Borel theory of the sphere spectrum has more fixed points than the
sphere spectrum.
-/

namespace ComplementaryLemmas.BorelSanity

open Matrix RealInfinity GlobalBorel OnePoint
open scoped RealInfinity

universe u

/-- The points of `(bE)(ℝⁿ)` fixed by `O(n)` are the equivariant maps `L(ℝⁿ, ℝ^∞) → E(ℝⁿ)`. -/
theorem forall_act_eq_self_iff (E : OrthogonalSpectrum.{u}) (n : ℕ)
    (f : C(OrthonormalFrames n, E.X n)) :
    (∀ A, (borelSpectrum E).act n A f = f) ↔ ∀ A v, f (A • v) = E.act n A (f v) := by
  refine ⟨fun h A v => ?_, fun h A => ContinuousMap.ext fun v => ?_⟩
  · have h' : conj E A f (A • v) = f (A • v) := congrArg (fun g : C(_, _) => g (A • v)) (h A)
    rw [← h', conj_apply, inv_smul_smul]
  · exact (h A _).symm.trans (by rw [smul_inv_smul])

/-- The points of `bR` that come from `R` are the constant maps. -/
theorem mem_range_toBorelTheory_iff (R : OrthogonalRingSpectrum.{u}) (n : ℕ)
    (f : C(OrthonormalFrames n, R.X n)) :
    f ∈ Set.range ((toBorelTheory R).f n) ↔ ∀ v w, f v = f w := by
  refine ⟨?_, fun h => ?_⟩
  · rintro ⟨x, rfl⟩ v w
    rfl
  · obtain ⟨v⟩ : Nonempty (OrthonormalFrames n) := inferInstance
    exact ⟨f v, ContinuousMap.ext fun w => h v w⟩

/-- The map `R → bR` is a homotopy equivalence on every level, without regard to the actions. -/
theorem exists_homotopyEquiv (R : OrthogonalRingSpectrum.{u}) (n : ℕ) :
    ∃ e : ContinuousMap.HomotopyEquiv (R.X n) ((borelTheory R).X n),
      ∀ x, e.toFun x = (toBorelTheory R).f n x := by
  obtain ⟨v, ⟨H⟩⟩ := id_nullhomotopic (OrthonormalFrames n)
  let i : C(R.X n, C(OrthonormalFrames n, R.X n)) := ⟨ContinuousMap.const _,
    ContinuousMap.continuous_const'⟩
  let r : C(C(OrthonormalFrames n, R.X n), R.X n) := ⟨fun f => f v, continuous_eval_const v⟩
  let F : ContinuousMap.Homotopy (.id C(OrthonormalFrames n, R.X n)) (i.comp r) :=
    { toFun := fun p => p.2.comp ⟨fun w => H (p.1, w), H.continuous.comp (.prodMk_right p.1)⟩
      continuous_toFun := continuous_of_compact fun K _ => by
        exact (continuous_apply_comp (K := unitInterval × K) (r := fun p => H (p.1, p.2))
          (H.continuous.comp (continuous_fst.prodMk (continuous_subtype_val.comp
            continuous_snd)))).comp₂ continuous_fst.snd (continuous_fst.fst.prodMk continuous_snd)
      map_zero_left := fun f => ContinuousMap.ext fun w => congrArg f (H.map_zero_left w)
      map_one_left := fun f => ContinuousMap.ext fun w => congrArg f (H.map_one_left w) }
  exact ⟨⟨i, r, .refl _, ⟨F.symm⟩⟩, fun _ => rfl⟩

/-- The embedding of `ℝⁿ` in `ℝ^∞` as the coordinates from the place `k` on. -/
noncomputable def coordinateFrame (n k : ℕ) : OrthonormalFrames n :=
  ⟨fun i => (Finsupp.single (i + k : ℕ) 1 : ℕ →₀ ℝ), fun i j => by
    refine (Finsupp.sum_single_index (a := (i + k : ℕ)) (b := (1 : ℝ))
      (h := fun l a => a * (Finsupp.single (j + k : ℕ) (1 : ℝ) : ℕ →₀ ℝ) l) (zero_mul _)).trans ?_
    rw [one_mul, Finsupp.single_apply]
    simp only [Fin.ext_iff, add_left_inj, eq_comm]⟩

/-- The first coordinates of the images of the basis vectors: a map `L(ℝⁿ, ℝ^∞) → Sⁿ`. -/
noncomputable def firstCoordinates (n : ℕ) :
    C(OrthonormalFrames n, (MatrixGroupSpectrum.sphere ℝ).X n) :=
  ⟨fun v => ((fun i => v.1 i 0 : Fin n → ℝ) : OnePoint (Fin n → ℝ)), continuous_coe.comp
    (continuous_pi fun i => (continuous_linearMap (Finsupp.lapply (R := ℝ) (0 : ℕ))).comp
      ((continuous_apply i).comp GlobalBorel.continuous_coe))⟩

/-- For `n ≥ 1` the global Borel theory of the sphere spectrum has points that are fixed by `O(n)`
and do not come from the sphere spectrum: they are not constant. -/
theorem exists_fixed_not_constant (n : ℕ) :
    ∃ f : C(OrthonormalFrames (n + 1), (MatrixGroupSpectrum.sphere ℝ).X (n + 1)),
      (∀ A, (borelSpectrum (MatrixGroupSpectrum.sphere ℝ)).act (n + 1) A f = f) ∧
        ¬ ∀ v w, f v = f w := by
  refine ⟨firstCoordinates (n + 1), ?_, fun h => ?_⟩
  · rw [forall_act_eq_self_iff]
    refine fun A v => congrArg OnePoint.some (funext fun i => ?_)
    rw [OrthonormalFrames.smul_apply]
    exact (map_sum (Finsupp.lapply (R := ℝ) (0 : ℕ)) (fun j => (A : Matrix _ _ ℝ) i j • v.1 j)
      Finset.univ).trans rfl
  · have h' := congrFun
      (coe_injective (h (coordinateFrame (n + 1) 0) (coordinateFrame (n + 1) 1))) 0
    exact one_ne_zero ((Finsupp.single_eq_same (a := (0 : ℕ)) (b := (1 : ℝ))).symm.trans (h'.trans
      (Finsupp.single_eq_of_ne (by simp))))

end ComplementaryLemmas.BorelSanity
