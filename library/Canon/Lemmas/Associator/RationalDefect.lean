import Canon.Lemmas.Associator.RationalForm
import Canon.Lemmas.Associator.Infinitesimal
import Canon.Lemmas.StrandChord.DrinfeldSeries

/-!
# The failure of a Drinfeld associator to be rational

Let `Φ` be a Drinfeld associator over `L` whose terms of degree less than `n` are rational.  The
difference between the rational part of its term of degree `n` and that term is an infinitesimal
symmetry of degree `n`: the relations are rational, and in degree `n`, and for the relation
`[ψ(A, B), A] = [ψ(B, C), C]` in degree `n + 1`, their failures add up along products.

## Main definitions

* `Associator.defect ρ c J n f`: the rational part of the coefficient of degree `n` of a series
  minus that coefficient.

## Main statements

* `Associator.IsDrinfeldAssociator.isInfinitesimalSymmetry_defect`.
-/

open TensorProduct PowerSeries

attribute [local instance] LieRing.ofAssociativeRing

namespace Associator

section Defect

variable {L : Type*} [CommRing L] [Algebra ℚ L] {S : Type*} [Ring S] [Algebra L S] [Algebra ℚ S]
  [IsScalarTower ℚ L S] {S₀ : Type*} [Ring S₀] [Algebra ℚ S₀]

/-- A series with constant term `1` whose terms of degree less than `n` are rational. -/
structure IsRationalBelow (c : S₀ →ₐ[ℚ] S) (n : ℕ) (f : PowerSeries S) : Prop where
  /-- The constant term is `1`. -/
  coeff_zero : coeff 0 f = 1
  /-- The terms of low degree are rational. -/
  mem : ∀ j < n, coeff j f ∈ c.range

/-- Products keep rationality below a degree. -/
theorem IsRationalBelow.mul {c : S₀ →ₐ[ℚ] S} {n : ℕ} {f g : PowerSeries S}
    (hf : IsRationalBelow c n f) (hg : IsRationalBelow c n g) : IsRationalBelow c n (f * g) := by
  refine ⟨?_, fun j hj => ?_⟩
  · rw [coeff_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton, hf.coeff_zero,
      hg.coeff_zero, one_mul]
  · rw [coeff_mul]
    refine Subalgebra.sum_mem _ fun p hp => ?_
    rw [Finset.mem_antidiagonal] at hp
    exact Subalgebra.mul_mem _ (hf.mem _ (by omega)) (hg.mem _ (by omega))

omit [Algebra ℚ S] in
/-- The coefficient of degree one of a product of series with constant term `1`. -/
theorem coeff_one_mul_of_coeff_zero {f g : PowerSeries S} (hf : coeff 0 f = 1)
    (hg : coeff 0 g = 1) : coeff 1 (f * g) = coeff 1 f + coeff 1 g := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_succ]
  simp [hf, hg, add_comm]

variable (ρ : L →ₗ[ℚ] ℚ) (c : S₀ →ₐ[ℚ] S) (J : S →ₐ[L] L ⊗[ℚ] S₀)

/-- The rational part of the coefficient of degree `n` minus that coefficient. -/
noncomputable def defect (n : ℕ) (f : PowerSeries S) : S :=
  ratPart ρ c J (coeff n f) - coeff n f

variable {ρ c J} (h : IsRationalForm c J) (hρ : ρ 1 = 1)
include h hρ

/-- A rational coefficient has no defect. -/
theorem defect_eq_zero {n : ℕ} {f : PowerSeries S} (hf : coeff n f ∈ c.range) :
    defect ρ c J n f = 0 := by
  rw [defect, h.ratPart_of_mem hρ hf, sub_self]

/-- The series `1` has no defect. -/
theorem defect_one (n : ℕ) : defect ρ c J n (1 : PowerSeries S) = 0 := by
  refine defect_eq_zero h hρ ?_
  rw [coeff_one]
  split_ifs
  · exact Subalgebra.one_mem _
  · exact Subalgebra.zero_mem _

/-- In the first irrational degree the defect is additive along products. -/
theorem defect_mul {n : ℕ} (hn : 1 ≤ n) {f g : PowerSeries S} (hf : IsRationalBelow c n f)
    (hg : IsRationalBelow c n g) :
    defect ρ c J n (f * g) = defect ρ c J n f + defect ρ c J n g := by
  simp only [defect]
  rw [coeff_mul, map_sum, ← Finset.sum_sub_distrib,
    Finset.sum_eq_add ((0, n) : ℕ × ℕ) (n, 0) (by simp; omega) ?_ (by simp) (by simp)]
  · dsimp only
    rw [hf.coeff_zero, hg.coeff_zero, one_mul, mul_one, add_comm]
  · intro p hp hne
    rw [Finset.mem_antidiagonal] at hp
    obtain ⟨i, j⟩ := p
    simp only [ne_eq, Prod.mk.injEq, not_and] at hne hp ⊢
    rw [h.ratPart_of_mem hρ (Subalgebra.mul_mem _ (hf.mem i (by omega)) (hg.mem j (by omega))),
      sub_self]

/-- The defect in the degree after the first irrational one along products. -/
theorem defect_succ_mul {n : ℕ} (hn : 2 ≤ n) {f g : PowerSeries S} (hf : IsRationalBelow c n f)
    (hg : IsRationalBelow c n g) :
    defect ρ c J (n + 1) (f * g) = defect ρ c J (n + 1) f + defect ρ c J (n + 1) g +
      (coeff 1 f * defect ρ c J n g + defect ρ c J n f * coeff 1 g) := by
  simp only [defect]
  rw [coeff_mul, map_sum, ← Finset.sum_sub_distrib]
  rw [← Finset.sum_subset (s₁ := ({(n + 1, 0), (0, n + 1), (1, n), (n, 1)} : Finset (ℕ × ℕ)))
    (fun p hp => by
      rw [Finset.mem_antidiagonal]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl <;> simp [add_comm])
    (fun p hp hne => ?_)]
  · rw [Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega),
      Finset.sum_insert (by simp; omega), Finset.sum_singleton]
    dsimp only
    rw [hf.coeff_zero, hg.coeff_zero, one_mul, mul_one,
      h.ratPart_mul_left (hf.mem 1 (by omega)), h.ratPart_mul_right _ (hg.mem 1 (by omega)),
      mul_sub, sub_mul]
    abel
  · rw [Finset.mem_antidiagonal] at hp
    obtain ⟨i, j⟩ := p
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hne hp ⊢
    rw [h.ratPart_of_mem hρ (Subalgebra.mul_mem _ (hf.mem i (by omega)) (hg.mem j (by omega))),
      sub_self]

omit hρ in
/-- Algebra maps between rational forms carry defects to defects. -/
theorem map_defect {S' : Type*} [Ring S'] [Algebra L S'] [Algebra ℚ S'] [IsScalarTower ℚ L S']
    {S₀' : Type*} [Ring S₀'] [Algebra ℚ S₀'] {c' : S₀' →ₐ[ℚ] S'} {J' : S' →ₐ[L] L ⊗[ℚ] S₀'}
    (h' : IsRationalForm c' J') (g : S →ₐ[L] S') (hg : ∀ x, g (c x) ∈ c'.range) (n : ℕ)
    (f : PowerSeries S) :
    defect ρ c' J' n (PowerSeries.map g.toRingHom f) = g (defect ρ c J n f) := by
  rw [defect, defect, map_sub, h.map_ratPart h' g hg, coeff_map]
  rfl

end Defect

variable {L : Type*} [CommRing L] [Algebra ℚ L] {ρ : L →ₗ[ℚ] ℚ}
  {Φ : GradedCompletion (FreeAlgebra.gradedPart L (Fin 2))} {n : ℕ}

section Eval

variable {S : Type*} [Ring S] [Algebra L S] [Algebra ℚ S] [IsScalarTower ℚ L S] {S₀ : Type*}
  [Ring S₀] [Algebra ℚ S₀] {c : S₀ →ₐ[ℚ] S} {J : S →ₐ[L] L ⊗[ℚ] S₀}

/-- A value at rational elements of a series rational below `n` is rational below `n`. -/
theorem IsDrinfeldAssociator.isRationalBelow_eval (hΦ : IsDrinfeldAssociator (1 : L) Φ)
    (hrat : ∀ j < n, GradedCompletion.component (FreeAlgebra.gradedPart L (Fin 2)) j Φ ∈
      (freeCast L (Fin 2)).range) {a b : S} (ha : a ∈ c.range) (hb : b ∈ c.range) :
    IsRationalBelow c n (eval Φ a b) := by
  refine ⟨hΦ.coeff_zero_eval a b, fun j hj => ?_⟩
  obtain ⟨a, rfl⟩ := ha
  obtain ⟨b, rfl⟩ := hb
  obtain ⟨x, hx⟩ := hrat j hj
  rw [coeff_eval, ← hx]
  exact ⟨_, (lift_freeCast c a b x).symm⟩

/-- The exponential of half a rational element is rational. -/
theorem coeff_expSeries_half_mem {a : S} (ha : a ∈ c.range) (j : ℕ) :
    coeff j (expSeries ((2⁻¹ : ℚ) • (1 : L)) a) ∈ c.range := by
  rw [expSeries, coeff_mk, ← Algebra.algebraMap_eq_smul_one, ← map_pow, ← map_mul,
    IsScalarTower.algebraMap_smul]
  exact Subalgebra.smul_mem _ (Subalgebra.pow_mem _ ha j) _

/-- The exponential of half a rational element is rational below every degree. -/
theorem isRationalBelow_expSeries {a : S} (ha : a ∈ c.range) (n : ℕ) :
    IsRationalBelow c n (expSeries ((2⁻¹ : ℚ) • (1 : L)) a) :=
  ⟨by simp [expSeries], fun j _ => coeff_expSeries_half_mem ha j⟩

/-- The defect of a value at rational elements is the value of the defect. -/
theorem defect_eval (h : IsRationalForm c J) {a b : S} (ha : a ∈ c.range) (hb : b ∈ c.range)
    (m : ℕ) :
    defect ρ c J m (eval Φ a b) = FreeAlgebra.lift L ![a, b]
      (defect ρ (freeCast L (Fin 2)) (freeCoord L (Fin 2)) m
        (Φ : PowerSeries (FreeAlgebra L (Fin 2)))) := by
  obtain ⟨a, rfl⟩ := ha
  obtain ⟨b, rfl⟩ := hb
  exact map_defect (isRationalForm_free L (Fin 2)) h _
    (fun x => ⟨_, (lift_freeCast c a b x).symm⟩) m _

omit [Algebra ℚ S] [IsScalarTower ℚ L S] in
/-- A Drinfeld associator has values without terms of degree one. -/
theorem IsDrinfeldAssociator.coeff_one_eval (hΦ : IsDrinfeldAssociator (1 : L) Φ) (a b : S) :
    coeff 1 (eval Φ a b) = 0 := by
  rw [coeff_eval, hΦ.component_one, map_zero]

end Eval

/-- The defect in degree `n` of a Drinfeld associator rational below degree `n` is an
infinitesimal symmetry. -/
theorem IsDrinfeldAssociator.isInfinitesimalSymmetry_defect
    [Algebra ℚ (ChordDiagram.HorizontalAlgebra L 4)]
    [IsScalarTower ℚ L (ChordDiagram.HorizontalAlgebra L 4)] (hρ : ρ 1 = 1)
    (hΦ : IsDrinfeldAssociator (1 : L) Φ) (hn : 2 ≤ n)
    (hrat : ∀ j < n, GradedCompletion.component (FreeAlgebra.gradedPart L (Fin 2)) j Φ ∈
      (freeCast L (Fin 2)).range) :
    IsInfinitesimalSymmetry n (defect ρ (freeCast L (Fin 2)) (freeCoord L (Fin 2)) n
      (Φ : PowerSeries (FreeAlgebra L (Fin 2)))) := by
  have hn1 : 1 ≤ n := by omega
  have hf := isRationalForm_free L (Fin 2)
  set ψ := defect ρ (freeCast L (Fin 2)) (freeCoord L (Fin 2)) n
    (Φ : PowerSeries (FreeAlgebra L (Fin 2))) with hψ
  set ψ' := defect ρ (freeCast L (Fin 2)) (freeCoord L (Fin 2)) (n + 1)
    (Φ : PowerSeries (FreeAlgebra L (Fin 2))) with hψ'
  set A := FreeAlgebra.ι L (0 : Fin 2) with hA
  set B := FreeAlgebra.ι L (1 : Fin 2) with hB
  have mA : A ∈ (freeCast L (Fin 2)).range := ⟨_, freeCast_ι L (Fin 2) 0⟩
  have mB : B ∈ (freeCast L (Fin 2)).range := ⟨_, freeCast_ι L (Fin 2) 1⟩
  have mC : -A - B ∈ (freeCast L (Fin 2)).range :=
    Subalgebra.sub_mem _ (Subalgebra.neg_mem _ mA) mB
  have hid : FreeAlgebra.lift L ![A, B] = AlgHom.id L (FreeAlgebra L (Fin 2)) := by
    refine FreeAlgebra.hom_ext (funext fun i => ?_)
    fin_cases i <;> simp [A, B]
  have hAB : ∀ x, FreeAlgebra.lift L ![A, B] x = x := fun x => by rw [hid]; rfl
  have dev : ∀ {a b : FreeAlgebra L (Fin 2)}, a ∈ (freeCast L (Fin 2)).range →
      b ∈ (freeCast L (Fin 2)).range →
      defect ρ (freeCast L (Fin 2)) (freeCoord L (Fin 2)) n (eval Φ a b) =
          FreeAlgebra.lift L ![a, b] ψ ∧
        defect ρ (freeCast L (Fin 2)) (freeCoord L (Fin 2)) (n + 1) (eval Φ a b) =
          FreeAlgebra.lift L ![a, b] ψ' ∧
        IsRationalBelow (freeCast L (Fin 2)) n (eval Φ a b) ∧ coeff 1 (eval Φ a b) = 0 :=
    fun ha hb => ⟨defect_eval hf ha hb n, defect_eval hf ha hb (n + 1),
      hΦ.isRationalBelow_eval hrat ha hb, hΦ.coeff_one_eval _ _⟩
  have dexp : ∀ {a : FreeAlgebra L (Fin 2)}, a ∈ (freeCast L (Fin 2)).range →
      (∀ m, defect ρ (freeCast L (Fin 2)) (freeCoord L (Fin 2)) m
        (expSeries ((2⁻¹ : ℚ) • (1 : L)) a) = 0) ∧
      IsRationalBelow (freeCast L (Fin 2)) n (expSeries ((2⁻¹ : ℚ) • (1 : L)) a) ∧
      coeff 1 (expSeries ((2⁻¹ : ℚ) • (1 : L)) a) = algebraMap ℚ L 2⁻¹ • a :=
    fun {a} ha => ⟨fun m => defect_eq_zero hf hρ (coeff_expSeries_half_mem ha m),
      isRationalBelow_expSeries ha n, by
        simp [expSeries, Algebra.algebraMap_eq_smul_one]⟩
  obtain ⟨dBA, dBA', rBA, oBA⟩ := dev mB mA
  obtain ⟨dAB, dAB', rAB, oAB⟩ := dev mA mB
  obtain ⟨dCA, dCA', rCA, oCA⟩ := dev mC mA
  obtain ⟨dBC, dBC', rBC, oBC⟩ := dev mB mC
  obtain ⟨eA, reA, oeA⟩ := dexp mA
  obtain ⟨eB, reB, oeB⟩ := dexp mB
  obtain ⟨eC, reC, oeC⟩ := dexp mC
  -- the two-cycle relation in degrees `n` and `n + 1`
  have sw : FreeAlgebra.lift L ![B, A] ψ + ψ = 0 := by
    have e := congrArg (defect ρ (freeCast L (Fin 2)) (freeCoord L (Fin 2)) n) hΦ.swap_mul
    rw [defect_mul hf hρ hn1 rBA rAB, defect_one hf hρ, dBA, dAB, hAB] at e
    exact e
  have sw' : FreeAlgebra.lift L ![B, A] ψ' + ψ' = 0 := by
    have e := congrArg (defect ρ (freeCast L (Fin 2)) (freeCoord L (Fin 2)) (n + 1)) hΦ.swap_mul
    rw [defect_succ_mul hf hρ hn rBA rAB, defect_one hf hρ, oBA, oAB, zero_mul, mul_zero,
      add_zero, add_zero, dBA', dAB', hAB] at e
    exact e
  -- the hexagon relation in degree `n`
  have cy : FreeAlgebra.lift L ![-A - B, A] ψ + FreeAlgebra.lift L ![B, -A - B] ψ + ψ = 0 := by
    have e := congrArg (defect ρ (freeCast L (Fin 2)) (freeCoord L (Fin 2)) n) hΦ.hexagon
    rw [defect_mul hf hρ hn1 ((((reA.mul rCA).mul reC).mul rBC).mul reB) rAB,
      defect_mul hf hρ hn1 (((reA.mul rCA).mul reC).mul rBC) reB,
      defect_mul hf hρ hn1 ((reA.mul rCA).mul reC) rBC,
      defect_mul hf hρ hn1 (reA.mul rCA) reC, defect_mul hf hρ hn1 reA rCA, defect_one hf hρ,
      eA, eB, eC, dCA, dBC, dAB, hAB] at e
    rw [← e]
    abel
  -- the hexagon relation in degree `n + 1`
  have cy' : FreeAlgebra.lift L ![-A - B, A] ψ' + FreeAlgebra.lift L ![B, -A - B] ψ' + ψ' +
      algebraMap ℚ L 2⁻¹ •
        (A * FreeAlgebra.lift L ![-A - B, A] ψ + FreeAlgebra.lift L ![-A - B, A] ψ * (-A - B) +
          (A + (-A - B)) * FreeAlgebra.lift L ![B, -A - B] ψ +
          (FreeAlgebra.lift L ![-A - B, A] ψ + FreeAlgebra.lift L ![B, -A - B] ψ) * B +
          (A + (-A - B) + B) * ψ) = 0 := by
    have e := congrArg (defect ρ (freeCast L (Fin 2)) (freeCoord L (Fin 2)) (n + 1)) hΦ.hexagon
    rw [defect_succ_mul hf hρ hn ((((reA.mul rCA).mul reC).mul rBC).mul reB) rAB,
      defect_succ_mul hf hρ hn (((reA.mul rCA).mul reC).mul rBC) reB,
      defect_succ_mul hf hρ hn ((reA.mul rCA).mul reC) rBC,
      defect_succ_mul hf hρ hn (reA.mul rCA) reC, defect_succ_mul hf hρ hn reA rCA,
      defect_mul hf hρ hn1 (((reA.mul rCA).mul reC).mul rBC) reB,
      defect_mul hf hρ hn1 ((reA.mul rCA).mul reC) rBC,
      defect_mul hf hρ hn1 (reA.mul rCA) reC, defect_mul hf hρ hn1 reA rCA,
      coeff_one_mul_of_coeff_zero (((reA.mul rCA).mul reC).mul rBC).coeff_zero reB.coeff_zero,
      coeff_one_mul_of_coeff_zero ((reA.mul rCA).mul reC).coeff_zero rBC.coeff_zero,
      coeff_one_mul_of_coeff_zero (reA.mul rCA).coeff_zero reC.coeff_zero,
      coeff_one_mul_of_coeff_zero reA.coeff_zero rCA.coeff_zero, defect_one hf hρ,
      eA, eA, eB, eB, eC, eC, oCA, oBC, oAB, oeA, oeB, oeC, dCA', dBC', dAB', dCA, dBC, dAB,
      hAB, hAB] at e
    rw [← e]
    simp only [smul_add, add_mul, smul_mul_assoc, mul_smul_comm, mul_zero, add_zero, zero_add]
    abel
  refine ⟨?_, hn, ?_, sw, cy, ?_, ?_⟩
  · exact Submodule.sub_mem _
      (freeCast_mem_gradedPart (Fin 2) (ratRetract_mem_gradedPart (Fin 2) (Φ.2 n))) (Φ.2 n)
  · -- `ψ` is primitive
    have hs := isRationalForm_square L (Fin 2)
    set iL := (Algebra.TensorProduct.includeLeft :
      FreeAlgebra L (Fin 2) →ₐ[L] FreeAlgebra L (Fin 2) ⊗[L] FreeAlgebra L (Fin 2))
    set iR := (Algebra.TensorProduct.includeRight :
      FreeAlgebra L (Fin 2) →ₐ[L] FreeAlgebra L (Fin 2) ⊗[L] FreeAlgebra L (Fin 2))
    have hL : ∀ x, iL (freeCast L (Fin 2) x) ∈ (squareCast L (Fin 2)).range := fun x =>
      ⟨x ⊗ₜ 1, by simp [iL]⟩
    have hR : ∀ x, iR (freeCast L (Fin 2) x) ∈ (squareCast L (Fin 2)).range := fun x =>
      ⟨1 ⊗ₜ x, by simp [iR]⟩
    have hrb : ∀ (g : FreeAlgebra L (Fin 2) →ₐ[L] FreeAlgebra L (Fin 2) ⊗[L] FreeAlgebra L (Fin 2)),
        (∀ x, g (freeCast L (Fin 2) x) ∈ (squareCast L (Fin 2)).range) →
        IsRationalBelow (squareCast L (Fin 2)) n
          (PowerSeries.map g.toRingHom (Φ : PowerSeries (FreeAlgebra L (Fin 2)))) := by
      intro g hg
      refine ⟨?_, fun j hj => ?_⟩
      · rw [coeff_map]
        exact (congrArg g hΦ.groupLike.component_zero).trans (map_one g)
      · obtain ⟨x, hx⟩ := hrat j hj
        rw [coeff_map]
        have : g (freeCast L (Fin 2) x) = g (coeff j (Φ : PowerSeries (FreeAlgebra L (Fin 2)))) :=
          congrArg g hx
        exact this ▸ hg x
    have hΔ : PowerSeries.map (freeComul L (Fin 2)).toRingHom
          (Φ : PowerSeries (FreeAlgebra L (Fin 2))) =
        PowerSeries.map iL.toRingHom Φ * PowerSeries.map iR.toRingHom Φ := by
      refine PowerSeries.ext fun j => ?_
      rw [coeff_map, coeff_mul]
      refine (hΦ.groupLike.comul_component j).trans (Finset.sum_congr rfl fun p _ => ?_)
      simp [iL, iR, GradedCompletion.component_apply]
    have e := congrArg (defect ρ (squareCast L (Fin 2)) (squareCoord L (Fin 2)) n) hΔ
    rw [defect_mul hs hρ hn1 (hrb iL hL) (hrb iR hR), map_defect hf hs iL hL,
      map_defect hf hs iR hR,
      map_defect hf hs (freeComul L (Fin 2))
        (fun x => ⟨_, (freeComul_freeCast L (Fin 2) x).symm⟩)] at e
    exact e
  · -- `[ψ(A, B), A] = [ψ(B, C), C]`
    have e2 := congrArg (FreeAlgebra.lift L ![B, A]) cy'
    have swAB : ∀ x y : FreeAlgebra L (Fin 2),
        FreeAlgebra.lift L ![y, x] ψ' + FreeAlgebra.lift L ![x, y] ψ' = 0 := fun x y => by
      simpa [IsInfinitesimalSymmetry.map_lift, A, B] using
        congrArg (FreeAlgebra.lift L ![x, y]) sw'
    have swψ : ∀ x y : FreeAlgebra L (Fin 2),
        FreeAlgebra.lift L ![y, x] ψ = -FreeAlgebra.lift L ![x, y] ψ := fun x y => by
      refine eq_neg_of_add_eq_zero_left ?_
      simpa [IsInfinitesimalSymmetry.map_lift, A, B] using
        congrArg (FreeAlgebra.lift L ![x, y]) sw
    simp only [map_add, map_smul, map_mul, map_sub, map_neg, map_zero,
      IsInfinitesimalSymmetry.map_lift, A, B, FreeAlgebra.lift_ι_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one] at e2
    rw [← hA, ← hB, show -B - A = -A - B by abel, swψ A B, swψ B (-A - B), swψ (-A - B) A,
      hAB] at e2
    set p := FreeAlgebra.lift L ![-A - B, A] ψ with hp
    set q := FreeAlgebra.lift L ![B, -A - B] ψ with hq
    have hp' : p = -q - ψ := by linear_combination (norm := abel) cy
    have hsum := swAB B (-A - B)
    have hsum2 := swAB (-A - B) A
    have hX : algebraMap ℚ L 2⁻¹ • ((2 : ℤ) • (⁅ψ, A⁆ - ⁅q, -A - B⁆)) = 0 := by
      have e3 := congrArg₂ (· + ·) cy' e2
      simp only [add_zero] at e3
      rw [hp'] at e3
      rw [← e3]
      simp only [Ring.lie_def, smul_add, smul_sub, smul_neg, two_smul, add_mul, sub_mul, mul_sub,
        neg_mul, mul_neg, neg_add_rev, neg_neg, neg_sub]
      linear_combination (norm := abel) -hsum - hsum2 - sw'
    have hu : IsUnit (algebraMap ℚ L 2⁻¹) := (IsUnit.mk0 _ (by norm_num)).map _
    have hX2 := hu.smul_eq_zero.1 hX
    have hu2 : IsUnit (algebraMap ℚ L 2) := (IsUnit.mk0 _ (by norm_num)).map _
    rw [← Int.cast_smul_eq_zsmul L] at hX2
    rw [Int.cast_ofNat, ← map_ofNat (algebraMap ℚ L) 2] at hX2
    exact sub_eq_zero.1 (hu2.smul_eq_zero.1 hX2)
  · -- the pentagon
    have hc := isRationalForm_chord L 4
    have mc : ∀ (i j : Fin 4) (hij : i ≠ j),
        ChordDiagram.HorizontalAlgebra.chord L i j hij ∈ (chordCast L 4).range :=
      fun i j hij => ⟨_, chordCast_chord L 4 i j hij⟩
    have m01 := mc 0 1 (by decide)
    have m02 := mc 0 2 (by decide)
    have m12 := mc 1 2 (by decide)
    have m13 := mc 1 3 (by decide)
    have m23 := mc 2 3 (by decide)
    have r : ∀ {a b : ChordDiagram.HorizontalAlgebra L 4}, a ∈ (chordCast L 4).range →
        b ∈ (chordCast L 4).range → IsRationalBelow (chordCast L 4) n (eval Φ a b) :=
      fun ha hb => hΦ.isRationalBelow_eval hrat ha hb
    have e := congrArg (defect ρ (chordCast L 4) (chordCoord L 4) n) hΦ.pentagon
    rw [defect_mul hc hρ hn1 (r m01 (Subalgebra.add_mem _ m12 m13))
        (r (Subalgebra.add_mem _ m02 m12) m23),
      defect_mul hc hρ hn1 ((r m12 m23).mul (r (Subalgebra.add_mem _ m01 m02)
        (Subalgebra.add_mem _ m13 m23))) (r m01 m12),
      defect_mul hc hρ hn1 (r m12 m23) (r (Subalgebra.add_mem _ m01 m02)
        (Subalgebra.add_mem _ m13 m23)),
      defect_eval hc m01 (Subalgebra.add_mem _ m12 m13),
      defect_eval hc (Subalgebra.add_mem _ m02 m12) m23, defect_eval hc m12 m23,
      defect_eval hc (Subalgebra.add_mem _ m01 m02) (Subalgebra.add_mem _ m13 m23),
      defect_eval hc m01 m12] at e
    exact e

end Associator
