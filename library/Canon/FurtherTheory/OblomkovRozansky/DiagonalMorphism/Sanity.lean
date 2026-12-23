import Canon.FurtherTheory.OblomkovRozansky.DiagonalMorphism
import Canon.OblomkovRozansky.ClosurePullback
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Examples of closure maps

* The closure map `(X, g, Y) ↦ (X, g, Y, g, Y)` from `𝒳_1` to `𝒳_2`, on whose image the potential
  vanishes, and the closure map `(X, Y) ↦ (X, 1, Y)` to the reduced space.
* Maps from `𝒳_1` to `𝒳_2` that are no closure maps: one that sends the second frame to `1`, one
  that keeps only one entry of `Y` and so is equivariant for the tori alone, one that moves `X` by a
  scalar matrix and so is not equivariant for `T_sc`, and one that is not regular.
* Complex conjugation is no part in `G` of a closure map, as it is not regular.
-/

noncomputable section

open Matrix OblomkovRozansky
open FurtherTheory (DiagonalMorphism reducedSpace ReducedPoint)
open LinearAlgebraicGroup (regularFunctions)

namespace MatrixFactorization.DiagonalMorphismSanity

variable {n : ℕ}

/-- Property. An invariant function pulls back to an invariant function. -/
theorem comp_invariant {G G' : Type} [Group G] [Group G'] {R₀ : Subalgebra ℂ (G → ℂ)}
    {R₀' : Subalgebra ℂ (G' → ℂ)} {S' : BorelSpace G' R₀' n 1} {S : BorelSpace G R₀ n 2}
    (φ : DiagonalMorphism S' S) {a : S.Point → ℂ}
    (ha : ∀ (h : EquivGroup G n 2) (x : S.Point), a (h • x) = a x) (h : EquivGroup G' n 1)
    (z : S'.Point) : a (φ.toFun (h • z)) = a (φ.toFun z) := by
  rw [φ.map_smul, ha]

/-! ### The closure map from `𝒳_1` to `𝒳_2` -/

/-- The closure map `(X, g, Y) ↦ (X, g, Y, g, Y)`. -/
def closureMap (n : ℕ) :
    DiagonalMorphism (configurationSpace n 1) (configurationSpace n 2) where
  toFun := fun z : ConfigPoint n 1 =>
    (⟨z.X, fun _ => z.g 0, fun _ => z.Y 0, fun _ => z.Y_strict 0⟩ : ConfigPoint n 2)
  hom := MonoidHom.fst _ _
  regular a ha := by
    change a ∈ configRing n 2 at ha
    show _ ∈ configRing n 1
    induction ha using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with ((⟨p, rfl⟩ | ⟨p, rfl⟩) | ⟨k, rfl⟩) | ⟨p, rfl⟩
      · exact X_mem_configRing p.1 p.2
      · exact g_mem_configRing 0 p.2.1 p.2.2
      · exact detInv_mem_configRing 0
      · exact Y_mem_configRing 0 p.2.1 p.2.2
    | algebraMap c => exact Subalgebra.algebraMap_mem _ c
    | add x y _ _ hx hy => exact add_mem hx hy
    | mul x y _ _ hx hy => exact mul_mem hx hy
  regular_hom a ha := Algebra.subset_adjoin (Or.inl (Or.inl (Or.inl ⟨a, ha, rfl⟩)))
  map_smul _ _ := rfl

/-- Example. The map `(X, g, Y) ↦ (X, g, Y, g, Y)` is a closure map. -/
theorem exists_closureMap (n : ℕ) :
    ∃ φ : DiagonalMorphism (configurationSpace n 1) (configurationSpace n 2),
      ∀ z : ConfigPoint n 1, φ.toFun z =
        (⟨z.X, fun _ => z.g 0, fun _ => z.Y 0, fun _ => z.Y_strict 0⟩ : ConfigPoint n 2) :=
  ⟨closureMap n, fun _ => rfl⟩

/-- Property. The potential of `𝒳_2` vanishes on its image. -/
theorem potential_closureMap (z : ConfigPoint n 1) : potential n ((closureMap n).toFun z) = 0 := by
  simp [potential, closureMap]

section Equivariance

variable (φ : DiagonalMorphism (configurationSpace n 1) (configurationSpace n 2))
  (h : EquivGroup (GL (Fin n) ℂ) n 1) (z : ConfigPoint n 1) (k : Fin 2)

theorem map_smul_X : ConfigPoint.X (φ.toFun (h • z : ConfigPoint n 1)) =
    ((h.2.2.1⁻¹ ^ 2 : ℂˣ) : ℂ) • ((φ.hom h).val * ConfigPoint.X (φ.toFun z) * ((φ.hom h)⁻¹).val) :=
  congrArg (fun w : ConfigPoint n 2 => w.X) (φ.map_smul h z)

theorem map_smul_g : ConfigPoint.g (φ.toFun (h • z : ConfigPoint n 1)) k =
    φ.hom h * ConfigPoint.g (φ.toFun z) k * (h.2.1 0 : GL (Fin n) ℂ)⁻¹ :=
  congrArg (fun w : ConfigPoint n 2 => w.g k) (φ.map_smul h z)

theorem map_smul_Y : ConfigPoint.Y (φ.toFun (h • z : ConfigPoint n 1)) k =
    ((h.2.2.1 ^ 2 * h.2.2.2 ^ 2 : ℂˣ) : ℂ) • ((h.2.1 0 : GL (Fin n) ℂ).val *
      ConfigPoint.Y (φ.toFun z) k * ((h.2.1 0 : GL (Fin n) ℂ)⁻¹).val) :=
  congrArg (fun w : ConfigPoint n 2 => w.Y k) (φ.map_smul h z)

end Equivariance

/-- Property. A map that keeps the first frame has only one part in `G`, the projection. -/
theorem hom_eq_fst
    (φ : DiagonalMorphism (configurationSpace n 1) (configurationSpace n 2))
    (hφ : ∀ z : ConfigPoint n 1, ConfigPoint.g (φ.toFun z) 0 = z.g 0)
    (h : EquivGroup (GL (Fin n) ℂ) n 1) : φ.hom h = h.1 := by
  have e := map_smul_g φ h ⟨0, 1, 0, fun _ _ _ _ => rfl⟩ 0
  rw [hφ, hφ] at e
  simpa [smul_g] using e.symm

/-! ### The closure map to the reduced space -/

/-- The closure map `(X, Y, v) ↦ (X, 1, Y)` of the reduced spaces. -/
def reducedClosure (n : ℕ) : DiagonalMorphism (freeTripleSpace n) (reducedSpace n) where
  toFun := FurtherTheory.closureMap n
  hom := 1
  regular _ := FurtherTheory.comp_unitPoint_mem
  regular_hom a _ := Subalgebra.algebraMap_mem _ (a ())
  map_smul := FurtherTheory.unitPoint_smul

/-- Example. The map `(X, Y, v) ↦ (X, 1, Y)` is a closure map. -/
theorem exists_reducedClosure (n : ℕ) :
    ∃ φ : DiagonalMorphism (freeTripleSpace n) (reducedSpace n), ∀ p : FreeTriple n,
      φ.toFun p = ReducedPoint.mk p.X 1 p.Y p.upper fun _ _ h => p.strictlyUpper h :=
  ⟨reducedClosure n, fun _ => rfl⟩

/-! ### Maps that are no closure maps -/

/-- Example. A map that keeps the first frame and sends the second to `1` is no closure map. -/
theorem not_exists_unit_frame :
    ¬ ∃ φ : DiagonalMorphism (configurationSpace 1 1) (configurationSpace 1 2),
      ∀ z : ConfigPoint 1 1, ConfigPoint.g (φ.toFun z) 0 = z.g 0 ∧
        ConfigPoint.g (φ.toFun z) 1 = 1 := by
  rintro ⟨φ, hφ⟩
  let b : borelSubgroup 1 := borelDiag fun _ => Units.mk0 2 two_ne_zero
  let h : EquivGroup (GL (Fin 1) ℂ) 1 1 := (1, fun _ => b, 1)
  have e := map_smul_g φ h ⟨0, 1, 0, fun _ _ _ _ => rfl⟩ 1
  rw [(hφ _).2, (hφ _).2, hom_eq_fst φ (fun z => (hφ z).1), one_mul, one_mul, eq_comm,
    inv_eq_one] at e
  have := congrArg (fun g : GL (Fin 1) ℂ => g.val 0 0) e
  simp [h, b] at this

/-- Example. The map that keeps `X`, the frames and of `Y` only the entry in the first row and the
second column commutes with the tori, but is no closure map. -/
theorem not_exists_one_entry :
    ¬ ∃ φ : DiagonalMorphism (configurationSpace 3 1) (configurationSpace 3 2),
      ∀ z : ConfigPoint 3 1, ConfigPoint.g (φ.toFun z) 0 = z.g 0 ∧
        ConfigPoint.Y (φ.toFun z) 0 = Matrix.single 0 1 (z.Y 0 0 1) := by
  rintro ⟨φ, hφ⟩
  let h : EquivGroup (GL (Fin 3) ℂ) 3 1 := rootSubgroup ⟨0, 1, 2, by decide⟩ 1
  let z : ConfigPoint 3 1 := ⟨0, 1, fun _ => Matrix.single 0 1 1, fun _ i j hij => by
    fin_cases i <;> fin_cases j <;> simp at hij ⊢⟩
  have hb : ((h.2.1 0 : GL (Fin 3) ℂ)⁻¹).val = transvection 1 2 (-1) := by
    simp only [h, rootSubgroup, Function.update_self]
    rfl
  have e := map_smul_Y φ h z 0
  rw [(hφ _).2, (hφ _).2, hb] at e
  have e' := congrFun (congrFun e 0) 2
  simp [h, z, rootSubgroup, Matrix.mul_apply, Fin.sum_univ_three, transvection] at e'

/-- Example. The map that adds a scalar matrix to `X` is not equivariant for `T_sc`. -/
theorem not_exists_translation :
    ¬ ∃ φ : DiagonalMorphism (configurationSpace 2 1) (configurationSpace 2 2),
      ∀ z : ConfigPoint 2 1, ConfigPoint.X (φ.toFun z) = z.X + 1 := by
  rintro ⟨φ, hφ⟩
  let h : EquivGroup (GL (Fin 2) ℂ) 2 1 := (1, 1, Units.mk0 2 two_ne_zero, 1)
  have e := map_smul_X φ h ⟨0, 1, 0, fun _ _ _ _ => rfl⟩
  rw [hφ, hφ] at e
  have e' := congrFun (congrFun e 0) 0
  simp [h, smul_X, -coe_units_inv] at e'
  norm_num at e'

/-- Example. The map that replaces a matrix `X` of determinant zero by zero is not regular. -/
theorem not_exists_cutoff :
    ¬ ∃ φ : DiagonalMorphism (configurationSpace 2 1) (configurationSpace 2 2),
      ∀ z : ConfigPoint 2 1, ConfigPoint.X (φ.toFun z) = if z.X.det = 0 then 0 else z.X := by
  rintro ⟨φ, hφ⟩
  let c : ℂ → ConfigPoint 2 1 := fun t => ⟨diagonal ![1, t], 1, 0, fun _ _ _ _ => rfl⟩
  have hc : ∀ a ∈ configRing 2 1, Continuous fun t => a (c t) := by
    intro a ha
    induction ha using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with ((⟨⟨i, j⟩, rfl⟩ | ⟨q, rfl⟩) | ⟨k, rfl⟩) | ⟨q, rfl⟩
      · fin_cases i <;> fin_cases j <;> simp [c] <;> fun_prop
      · exact continuous_const (y := (1 : Matrix (Fin 2) (Fin 2) ℂ) q.2.1 q.2.2)
      · exact continuous_const (y := ((1 : Matrix (Fin 2) (Fin 2) ℂ).det)⁻¹)
      · exact continuous_const (y := (0 : ℂ))
    | algebraMap r => exact continuous_const
    | add x y _ _ hx hy => exact hx.add hy
    | mul x y _ _ hx hy => exact hx.mul hy
  have hlim := ((hc _ (φ.regular _ (X_mem_configRing 0 0))).tendsto 0).mono_left
    (nhdsWithin_le_nhds (s := {(0 : ℂ)}ᶜ))
  have hv : ∀ t, ConfigPoint.X (φ.toFun (c t)) 0 0 = if t = 0 then 0 else 1 := fun t => by
    rw [hφ]
    by_cases ht : t = 0 <;> simp [c, ht]
  rw [hv, if_pos rfl] at hlim
  exact zero_ne_one (tendsto_nhds_unique hlim (Filter.Tendsto.congr'
    (eventually_nhdsWithin_of_forall fun t (ht : t ≠ 0) => by simp [hv, ht])
    tendsto_const_nhds))

/-- A point, with the group `GL_1` and `ℓ` copies of `B`. -/
def pointSpace (ℓ : ℕ) : BorelSpace (GL (Fin 1) ℂ) (regularFunctions (Fin 1) ℂ) 1 ℓ where
  Point := Unit
  action := { smul := fun _ _ => (), one_smul := fun _ => rfl, mul_smul := fun _ _ _ => rfl }
  ring := ⊤
  regular_inv _ := regularFunctions_inv_mem
  regular_smul a _ := Subalgebra.algebraMap_mem _ (a ())

/-- Example. Although the groups act trivially on the points, complex conjugation is no part in `G`
of a closure map. -/
theorem not_exists_conjugate :
    ¬ ∃ φ : DiagonalMorphism (pointSpace 1) (pointSpace 2),
      ∀ h : EquivGroup (GL (Fin 1) ℂ) 1 1, (φ.hom h).val 0 0 = starRingEnd ℂ (h.1.val 0 0) := by
  rintro ⟨φ, hφ⟩
  let c : ℂ → EquivGroup (GL (Fin 1) ℂ) 1 1 := fun t =>
    (GeneralLinearGroup.mkOfDetNeZero !![Complex.exp t] (by simp), 1, 1)
  have hc : ∀ a ∈ equivGroupRing (regularFunctions (Fin 1) ℂ) 1 1,
      DifferentiableAt ℂ (fun t => a (c t)) 0 := by
    intro a ha
    induction ha using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with ((⟨f, hf, rfl⟩ | ⟨p, rfl⟩) | ⟨p, rfl⟩) | hx
      · induction hf using Algebra.adjoin_induction with
        | mem u hu =>
          rcases hu with ⟨⟨i, j⟩, rfl⟩ | rfl
          · fin_cases i
            fin_cases j
            exact Complex.differentiableAt_exp
          · simp [c]
        | algebraMap r => exact differentiableAt_const (c := r)
        | add x y _ _ hx hy => exact hx.add hy
        | mul x y _ _ hx hy => exact hx.mul hy
      · exact differentiableAt_const (c := (1 : Matrix (Fin 1) (Fin 1) ℂ) p.2.1 p.2.2)
      · exact differentiableAt_const (c := ((1 : Matrix (Fin 1) (Fin 1) ℂ) p.2 p.2)⁻¹)
      · rcases hx with rfl | rfl | rfl | rfl
        exacts [differentiableAt_const (c := (1 : ℂ)), differentiableAt_const (c := (1 : ℂ)⁻¹),
          differentiableAt_const (c := (1 : ℂ)), differentiableAt_const (c := (1 : ℂ)⁻¹)]
    | algebraMap r => exact differentiableAt_const (c := r)
    | add x y _ _ hx hy => exact hx.add hy
    | mul x y _ _ hx hy => exact hx.mul hy
  have hd := hc _ (φ.regular_hom _ (Algebra.subset_adjoin (Or.inl ⟨(0, 0), rfl⟩)))
  obtain ⟨d, hd⟩ : ∃ d, HasDerivAt (fun t => starRingEnd ℂ (Complex.exp t)) d 0 :=
    ⟨_, (hd.congr_of_eventuallyEq (.of_forall fun t => (hφ (c t)).symm)).hasDerivAt⟩
  have key (v : ℂ) : d * v = starRingEnd ℂ v := by
    have hl : HasDerivAt (fun t : ℂ => t * v) v ((0 : ℝ) : ℂ) := by
      simpa using (hasDerivAt_id ((0 : ℝ) : ℂ)).mul_const v
    have he := (Complex.hasDerivAt_exp 0).comp_of_eq _ hl (by simp)
    exact (hd.comp_of_eq _ hl (by simp)).comp_ofReal.unique
      (by simpa using HasDerivAt.star he.comp_ofReal)
  have hI := key Complex.I
  rw [show d = 1 by simpa using key 1, one_mul, Complex.conj_I] at hI
  exact Complex.I_ne_zero (self_eq_neg.1 hI)

end MatrixFactorization.DiagonalMorphismSanity

end
