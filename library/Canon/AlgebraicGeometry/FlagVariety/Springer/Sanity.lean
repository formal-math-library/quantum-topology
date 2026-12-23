import Canon.AlgebraicGeometry.FlagVariety.Springer
import Mathlib.LinearAlgebra.Projectivization.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

open Matrix Pointwise

attribute [local instance] LieRing.ofAssociativeRing

section NilpotentCone

variable (K : Type*) [Field K]

/-- The identity of `𝔤𝔩₂` is not in the nilpotent cone (although `ad 1 = 0` is nilpotent). -/
theorem LieSubalgebra.one_notMem_nilpotentCone_top :
    (1 : Matrix (Fin 2) (Fin 2) K) ∉
      (⊤ : LieSubalgebra K (Matrix (Fin 2) (Fin 2) K)).nilpotentCone :=
  fun h => not_isNilpotent_one h.2

/-- The elementary matrix `e = E₁₂` lies in the nilpotent cone of `𝔤𝔩₂`. -/
theorem LieSubalgebra.e_mem_nilpotentCone_top :
    !![(0 : K), 1; 0, 0] ∈ (⊤ : LieSubalgebra K (Matrix (Fin 2) (Fin 2) K)).nilpotentCone :=
  ⟨LieSubalgebra.mem_top _, 2, by
    ext i j; fin_cases i <;> fin_cases j <;> simp [sq, Matrix.mul_apply, Fin.sum_univ_two]⟩

/-- The nilpotent cone of the zero Lie algebra is `{0}`. -/
theorem LieSubalgebra.nilpotentCone_bot {A : Type*} [Ring A] [Algebra K A] :
    (⊥ : LieSubalgebra K A).nilpotentCone = {0} := by
  ext x
  simp only [LieSubalgebra.nilpotentCone, Set.mem_ofPred_eq, LieSubalgebra.mem_bot,
    Set.mem_singleton_iff]
  exact ⟨And.left, fun h => ⟨h, h ▸ IsNilpotent.zero⟩⟩

end NilpotentCone

section Springer

/-- At the base point of `G/B`, `B` the stabiliser of `𝔟`, the fibre of `Ñ → G/B` is `𝔟 ∩ 𝒩`. -/
theorem FlagVariety.one_mem_springerResolution_iff {G 𝔤 : Type*} [Group G] [MulAction G 𝔤]
    (𝔟 𝒩 : Set 𝔤) (x : 𝔤) :
    (((1 : G) : FlagVariety (MulAction.stabilizer G 𝔟)), x) ∈
      FlagVariety.springerResolution (MulAction.stabilizer G 𝔟) 𝔟 𝒩 ↔ x ∈ 𝔟 ∧ x ∈ 𝒩 := by
  constructor
  · rintro ⟨⟨g, hg, hx⟩, hN⟩
    refine ⟨?_, hN⟩
    have hgB : g ∈ MulAction.stabilizer G 𝔟 := by
      simpa using inv_mem (QuotientGroup.eq.mp hg)
    have h : g • g⁻¹ • x ∈ g • 𝔟 := Set.smul_mem_smul_set hx
    rwa [smul_inv_smul, MulAction.mem_stabilizer_iff.mp hgB] at h
  · rintro ⟨hb, hN⟩
    exact ⟨⟨1, rfl, by rwa [inv_one, one_smul]⟩, hN⟩

variable (K : Type*) [Field K]

/-- The upper triangular matrices: the Borel subalgebra `𝔟 ⊆ 𝔤𝔩₂(K)`. -/
def upperTriangular : Set (Matrix (Fin 2) (Fin 2) K) := {x | x 1 0 = 0}

/-- The Borel subgroup of `GL₂(K)`, acting on `𝔤𝔩₂(K)` by conjugation: the stabiliser of `𝔟`. -/
abbrev upperBorel : Subgroup (ConjAct (Matrix (Fin 2) (Fin 2) K)ˣ) :=
  MulAction.stabilizer _ (upperTriangular K)

/-- `(B, f) ∉ Ñ`: the nilpotent `f = E₂₁` is not in the Borel subalgebra `𝔟` of the base point. -/
theorem FlagVariety.one_f_notMem_springerResolution :
    (((1 : ConjAct (Matrix (Fin 2) (Fin 2) K)ˣ) : FlagVariety (upperBorel K)),
      !![(0 : K), 0; 1, 0]) ∉ springerResolution (upperBorel K) (upperTriangular K)
        (⊤ : LieSubalgebra K (Matrix (Fin 2) (Fin 2) K)).nilpotentCone := fun h => by
  have := ((one_mem_springerResolution_iff _ _ _).1 h).1
  simp [upperTriangular] at this

/-- `(B, 1) ∉ Ñ`: `1 ∈ 𝔟` is not nilpotent. -/
theorem FlagVariety.one_one_notMem_springerResolution :
    (((1 : ConjAct (Matrix (Fin 2) (Fin 2) K)ˣ) : FlagVariety (upperBorel K)),
      (1 : Matrix (Fin 2) (Fin 2) K)) ∉ springerResolution (upperBorel K) (upperTriangular K)
        (⊤ : LieSubalgebra K (Matrix (Fin 2) (Fin 2) K)).nilpotentCone := fun h =>
  LieSubalgebra.one_notMem_nilpotentCone_top K ((one_mem_springerResolution_iff _ _ _).1 h).2

/-- The Springer fibre over `0` is the whole flag variety. -/
theorem FlagVariety.zero_mem_springerResolution (y : FlagVariety (upperBorel K)) :
    (y, 0) ∈ springerResolution (upperBorel K) (upperTriangular K)
      (⊤ : LieSubalgebra K (Matrix (Fin 2) (Fin 2) K)).nilpotentCone := by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective y
  exact ⟨⟨g, rfl, by simp [upperTriangular]⟩, LieSubalgebra.mem_top _,
    IsNilpotent.zero⟩

end Springer

section OrbitBundle

variable (K : Type*) {G L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L] [Group G]

/-- For the zero cocharacter (`z = 0`) the part `𝔤²` is zero. -/
theorem LieAlgebra.gradedAtLeastTwo_zero : LieAlgebra.gradedAtLeastTwo K (0 : L) = ⊥ := by
  refine iSup_eq_bot.2 fun m => eq_bot_iff.2 fun x hx => ?_
  rw [Module.End.mem_eigenspace_iff, map_zero, LinearMap.zero_apply, eq_comm, smul_eq_zero] at hx
  rw [Submodule.mem_bot]
  refine hx.resolve_left ?_
  have : ((m + 2 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  push_cast at this
  exact this

/-- `e ∉ 𝔤²` for `z = diag(1, 0)`: `e` has degree `1`, so `𝔤² ≠ 𝔤^{>0}`. -/
theorem LieAlgebra.e_notMem_gradedAtLeastTwo :
    !![(0 : K), 1; 0, 0] ∉ LieAlgebra.gradedAtLeastTwo K !![(1 : K), 0; 0, 0] := by
  intro h
  set z := !![(1 : K), 0; 0, 0]
  set e := !![(0 : K), 1; 0, 0]
  have h1 : e ∈ Module.End.eigenspace (ad K _ z) 1 := by
    rw [Module.End.mem_eigenspace_iff, ad_apply, Ring.lie_def, one_smul]
    ext i j; fin_cases i <;> fin_cases j <;> simp [z, e]
  have h2 : LieAlgebra.gradedAtLeastTwo K z ≤
      ⨆ μ ∈ ({1}ᶜ : Set K), Module.End.eigenspace (ad K _ z) μ := by
    refine iSup_le fun m => le_biSup (fun μ => Module.End.eigenspace (ad K _ z) μ) ?_
    rw [Set.mem_compl_singleton_iff]
    intro hm
    exact Nat.cast_add_one_ne_zero (R := K) m (by linear_combination hm)
  have hd := (Module.End.eigenspaces_iSupIndep (ad K _ z)).disjoint_biSup
    (x := 1) (y := {1}ᶜ) (by simp)
  have h0 := (Submodule.mem_bot K).1 (hd.le_bot (Submodule.mem_inf.2 ⟨h1, h2 h⟩))
  have := congrArg (fun M : Matrix (Fin 2) (Fin 2) K => M 0 1) h0
  simp [e] at this

/-- `e ∈ 𝔤²` for `z = diag(1, -1)`: `[z, e] = 2e`, so `e` has degree `2`. -/
theorem LieAlgebra.e_mem_gradedAtLeastTwo :
    !![(0 : K), 1; 0, 0] ∈ LieAlgebra.gradedAtLeastTwo K !![(1 : K), 0; 0, -1] := by
  refine Submodule.mem_iSup_of_mem 0 ?_
  rw [Module.End.mem_eigenspace_iff, LieAlgebra.ad_apply, Ring.lie_def]
  ext i j; fin_cases i <;> fin_cases j <;> norm_num

/-- For `z = 0` the bundle `Õ` is the zero section `{(y, 0)}`. -/
theorem FlagVariety.mem_orbitBundle_zero [DistribMulAction G L] (P : Subgroup G)
    (q : FlagVariety P × L) : q ∈ orbitBundle K P (0 : L) ↔ q.2 = 0 := by
  constructor
  · rintro ⟨g, -, hx⟩
    rwa [LieAlgebra.gradedAtLeastTwo_zero, Submodule.bot_coe, Set.mem_singleton_iff,
      smul_eq_zero_iff_eq] at hx
  · intro hx
    obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective q.1
    refine ⟨g, hg, ?_⟩
    rw [hx, smul_zero]
    exact Submodule.zero_mem _

/-- For `n ∈ 𝔤²` the map (D.3) `Õ° → O` is surjective: `(gP, g·n)` lies over `g·n`. -/
theorem FlagVariety.orbitBundleMap_surjective [MulAction G L] (P : Subgroup G) (z n : L)
    (hn : n ∈ LieAlgebra.gradedAtLeastTwo K z) :
    Function.Surjective (orbitBundleMap (K := K) (P := P) (z := z) (n := n)) := by
  rintro ⟨x, g, rfl⟩
  refine ⟨⟨((g : FlagVariety P), g • n), ⟨g, rfl, ?_⟩, ⟨g, rfl, ?_⟩⟩, rfl⟩
  · simpa using hn
  · simp

/-- For a linear action and `n ≠ 0`, the point `(P, 0)` of `Õ` is not in `Õ°`. -/
theorem FlagVariety.one_zero_notMem_orbitBundleOpen [DistribMulAction G L] (P : Subgroup G)
    (z n : L) (hn : n ≠ 0) :
    (((1 : G) : FlagVariety P), (0 : L)) ∉ orbitBundleOpen K P z n := by
  rintro ⟨-, g, -, p, hp⟩
  rw [smul_zero] at hp
  exact hn ((smul_eq_zero_iff_eq (p : G)).1 hp)

/-- `Õ°` is `G`-invariant: `q ∈ Õ°` implies `g • q ∈ Õ°`, so (D.3) `Õ° → O` is `G`-equivariant. -/
theorem FlagVariety.smul_mem_orbitBundleOpen [MulAction G L] (P : Subgroup G) (z n : L) (g : G)
    {q : FlagVariety P × L} (hq : q ∈ orbitBundleOpen K P z n) :
    (g • q.1, g • q.2) ∈ orbitBundleOpen K P z n := by
  obtain ⟨⟨h, hh, hx⟩, h', hh', hx'⟩ := hq
  refine ⟨⟨g * h, ?_, ?_⟩, g * h', ?_, ?_⟩
  · rw [← hh]; rfl
  · rwa [_root_.mul_inv_rev, mul_smul, inv_smul_smul]
  · rw [← hh']; rfl
  · rwa [_root_.mul_inv_rev, mul_smul, inv_smul_smul]

end OrbitBundle

section WeightedBlowUp

variable {K ι : Type*} [Field K] {d : ι → ℕ+}

/-- `p : Tot(E)~_d → Tot(E)` is constant on isomorphism classes. -/
theorem WeightedBlowUp.toTot_eq_of_hom {x y : WeightedBlowUp K d} (f : x ⟶ y) :
    WeightedBlowUp.toTot x = WeightedBlowUp.toTot y := by
  obtain ⟨t, ht⟩ : ∃ t : Kˣ, t • x.back = y.back := ⟨f.1, f.2⟩
  funext i
  simp only [WeightedBlowUp.toTot]
  rw [← ht]
  change _ = (((t⁻¹ : Kˣ) : K) * x.back.coord) ^ (d i : ℕ) * ((t : K) ^ (d i : ℕ) * x.back.vec i)
  rw [mul_pow, mul_mul_mul_comm, ← mul_pow, Units.inv_mul, one_pow, one_mul]

/-- For weights `d = (2, …, 2)`, `-1 ∈ μ₂` fixes every point `(0, v)` of `P(E)_d`. -/
theorem WeightedBlowUpChart.neg_one_smul_of_coord_eq_zero
    (x : WeightedBlowUpChart K (fun _ : ι => (2 : ℕ+))) (hx : x.coord = 0) :
    (-1 : Kˣ) • x = x := by
  ext
  · change (((-1 : Kˣ)⁻¹ : Kˣ) : K) * x.coord = x.coord
    simp [hx]
  · change ((-1 : Kˣ) : K) ^ ((2 : ℕ+) : ℕ) * x.vec _ = x.vec _
    simp

/-- `p` contracts `P(E)_d` to the origin of `Tot(E)` (the weights are positive). -/
theorem WeightedBlowUp.toTot_projectiveZeroSection (x : WeightedBlowUp.ProjectiveZeroSection K d) :
    WeightedBlowUp.toTot x.obj = 0 := by
  have hx : x.obj.back.coord = 0 := x.property
  funext i
  simp only [WeightedBlowUp.toTot, hx, zero_pow (d i).ne_zero, zero_mul, Pi.zero_apply]

/-- `q : Tot(E)~_d → P(E)_d` is the identity on the points of the zero section `P(E)_d`. -/
theorem WeightedBlowUp.proj_obj_obj (x : WeightedBlowUp.ProjectiveZeroSection K d) :
    (WeightedBlowUp.proj K d).obj x.obj = x := by
  have hx : x.obj.back.coord = 0 := x.property
  ext1
  apply (CategoryTheory.ActionCategory.objEquiv Kˣ (WeightedBlowUpChart K d)).symm.injective
  exact WeightedBlowUpChart.ext hx.symm rfl

/-- The fibre of `q` over `(0, v) ∈ P(E)_d` is the line `{(a, v) : a ∈ K}` (on objects). -/
theorem WeightedBlowUp.proj_obj_eq_iff (x : WeightedBlowUp K d) (v : ι → K) (hv : v ≠ 0) :
    (WeightedBlowUp.proj K d).obj x =
      ⟨CategoryTheory.ActionCategory.objEquiv Kˣ _ ⟨0, v, hv⟩, rfl⟩ ↔ x.back.vec = v := by
  constructor
  · intro h
    exact congrArg (fun y : WeightedBlowUp.ProjectiveZeroSection K d => y.obj.back.vec) h
  · intro h
    ext1
    apply (CategoryTheory.ActionCategory.objEquiv Kˣ (WeightedBlowUpChart K d)).symm.injective
    exact WeightedBlowUpChart.ext rfl h

/-- `p ∘ j̃` lands in `Tot(E) − 0`: the open complement misses the origin. -/
theorem WeightedBlowUp.toTot_openComplement_ne_zero (x : WeightedBlowUp.OpenComplement K d) :
    WeightedBlowUp.toTot ((WeightedBlowUp.OpenComplement.inclusion K d).obj x) ≠ 0 := by
  have hx : x.obj.back.coord ≠ 0 := x.property
  obtain ⟨i, hi⟩ := Function.ne_iff.1 x.obj.back.vec_ne_zero
  exact Function.ne_iff.2 ⟨i, mul_ne_zero (pow_ne_zero _ hx) hi⟩

/-- (19.6), surjective half: `p ∘ j̃` reaches every `w ∈ Tot(E) − 0`, at the point `(1, w)`. -/
theorem WeightedBlowUp.exists_openComplement_toTot_eq (w : ι → K) (hw : w ≠ 0) :
    ∃ x : WeightedBlowUp.OpenComplement K d,
      WeightedBlowUp.toTot ((WeightedBlowUp.OpenComplement.inclusion K d).obj x) = w :=
  ⟨⟨CategoryTheory.ActionCategory.objEquiv Kˣ _ ⟨1, w, hw⟩, one_ne_zero⟩, funext fun i =>
    (congrArg (· * w i) (one_pow _)).trans (one_mul _)⟩

/-- For unit weights, the point `(a·v, [v]) ∈ E × ℙ(E)` of the classical blow-up `Bl₀E`. -/
noncomputable def blowUpPoint (x : WeightedBlowUp K (fun _ : ι => (1 : ℕ+))) :
    (ι → K) × Projectivization K (ι → K) :=
  (WeightedBlowUp.toTot x, Projectivization.mk K x.back.vec x.back.vec_ne_zero)

/-- For `d = (1, …, 1)`, two points of `Tot(E)~_d` are isomorphic iff they have the same image in
the classical blow-up `Bl₀E ⊆ E × ℙ(E)`. -/
theorem WeightedBlowUp.nonempty_hom_iff_blowUpPoint_eq
    (x y : WeightedBlowUp K (fun _ : ι => (1 : ℕ+))) :
    Nonempty (x ⟶ y) ↔ blowUpPoint x = blowUpPoint y := by
  constructor
  · rintro ⟨f⟩
    obtain ⟨t, ht⟩ : ∃ t : Kˣ, t • x.back = y.back := ⟨f.1, f.2⟩
    refine Prod.ext (WeightedBlowUp.toTot_eq_of_hom f) ?_
    change Projectivization.mk K _ _ = Projectivization.mk K _ _
    rw [Projectivization.mk_eq_mk_iff]
    refine ⟨t⁻¹, ?_⟩
    rw [← ht]
    funext i
    change ((t⁻¹ : Kˣ) : K) * ((t : K) ^ ((1 : ℕ+) : ℕ) * x.back.vec i) = x.back.vec i
    simp
  · intro h
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
    change Projectivization.mk K _ _ = Projectivization.mk K _ _ at h2
    obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff K _ _ _ _).1 h2
    obtain ⟨i, hi⟩ := Function.ne_iff.1 y.back.vec_ne_zero
    have hai : (a : K) * y.back.vec i = x.back.vec i := congrFun ha i
    have h1i : x.back.coord * x.back.vec i = y.back.coord * y.back.vec i := by
      simpa [blowUpPoint, WeightedBlowUp.toTot] using congrFun h1 i
    refine ⟨⟨(a⁻¹ : Kˣ), ?_⟩⟩
    change a⁻¹ • x.back = y.back
    ext
    · change (((a⁻¹)⁻¹ : Kˣ) : K) * x.back.coord = y.back.coord
      rw [inv_inv]
      apply mul_right_cancel₀ hi
      rw [← h1i, ← hai]
      ring
    · rename_i j
      change ((a⁻¹ : Kˣ) : K) ^ ((1 : ℕ+) : ℕ) * x.back.vec j = y.back.vec j
      rw [← congrFun ha j, Pi.smul_apply, Units.smul_def, smul_eq_mul, PNat.one_coe, pow_one,
        ← mul_assoc, Units.inv_mul, one_mul]

/-- For `d = (1, …, 1)`, every point `(w, ℓ)` of `Bl₀E` (`w ∈ ℓ`) is `blowUpPoint x` for some `x`
(at `x = (a, v)` with `ℓ = [v]`, `w = a v`). -/
theorem WeightedBlowUp.exists_blowUpPoint_eq (w : ι → K) (ℓ : Projectivization K (ι → K))
    (h : w ∈ ℓ.submodule) :
    ∃ x : WeightedBlowUp K (fun _ : ι => (1 : ℕ+)), blowUpPoint x = (w, ℓ) := by
  induction ℓ using Projectivization.ind with | h v hv => ?_
  rw [Projectivization.submodule_mk, Submodule.mem_span_singleton] at h
  obtain ⟨a, rfl⟩ := h
  refine ⟨CategoryTheory.ActionCategory.objEquiv Kˣ _ ⟨a, v, hv⟩, Prod.ext ?_ rfl⟩
  funext i
  change a ^ ((1 : ℕ+) : ℕ) * v i = a * v i
  rw [PNat.one_coe, pow_one]

/-- A genuine point of the chart `𝔸¹ × (E − 0)` of the weighted blow-up of `E = ℚ²` at `0` for the
weights `d = (1, 2)`: `(a, v) = (1, (1, 1))`, off the zero section `P(E)_d`. -/
def WeightedBlowUpChart.ratOneTwoPoint : WeightedBlowUpChart ℚ (![1, 2] : Fin 2 → ℕ+) where
  coord := 1
  vec := ![1, 1]
  vec_ne_zero h := one_ne_zero (congrFun h 0)

/-- Its image under `p` is `(1^1·1, 1^2·1) = (1, 1) ≠ 0`, so it is not on `P(E)_d`. -/
theorem WeightedBlowUpChart.ratOneTwoPoint_toTot :
    WeightedBlowUp.toTot (CategoryTheory.ActionCategory.objEquiv ℚˣ _
      WeightedBlowUpChart.ratOneTwoPoint : WeightedBlowUp ℚ (![1, 2] : Fin 2 → ℕ+)) =
      ![1, 1] := by
  funext i
  fin_cases i <;> exact (mul_one _).trans (one_pow _)

end WeightedBlowUp
