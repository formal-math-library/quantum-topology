import Canon.AlgebraicTopology.Spectrum.EInfinityRing.OperadAlgebra

/-!
# Sums of isometries under an isomorphism `U ⊕ U ≅ U`

An isometric isomorphism `e : U ⊕ U ≅ U` makes the isometries `U → U` a monoid with a sum, which is
associative and commutative up to fixed isometries.

## Main definitions

* `ComplementaryLemmas.LinearSmash.pair`: the vector `e(a, b)`.
* `ComplementaryLemmas.LinearSmash.sum`: the isometry `e(a, b) ↦ e(h a, k b)`.
* `ComplementaryLemmas.LinearSmash.twist`, `ComplementaryLemmas.LinearSmash.reassoc`: the isometries
  `e(a, b) ↦ e(b, a)` and `e(a, e(b, c)) ↦ e(e(a, b), c)`.
* `ComplementaryLemmas.LinearSmash.sumLevel`: the image of `V ⊕ W` under `e`.
-/

universe u

open CoordinateFree
open WithLp (toLp)

noncomputable section

namespace ComplementaryLemmas.LinearSmash

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  (e : (PiLp 2 fun _ : Fin 2 => U) ≃ₗᵢ[ℝ] U)

/-- The vector `e(a, b)`. -/
def pair (a b : U) : U := e (toLp 2 ![a, b])

theorem exists_pair (u : U) : ∃ a b, pair e a b = u :=
  ⟨e.symm u 0, e.symm u 1, (congrArg e (PiLp.ext fun i => by fin_cases i <;> rfl)).trans
    (e.apply_symm_apply u)⟩

theorem inner_pair (a b c d : U) :
    inner ℝ (pair e a b) (pair e c d) = inner ℝ a c + inner ℝ b d := by
  rw [pair, pair, e.inner_map_map, PiLp.inner_apply, Fin.sum_univ_two]
  rfl

theorem pair_inj {a b c d : U} : pair e a b = pair e c d ↔ a = c ∧ b = d := by
  refine ⟨fun h => ?_, fun h => h.1 ▸ h.2 ▸ rfl⟩
  have h := e.injective h
  exact ⟨congrArg (fun x : PiLp 2 fun _ : Fin 2 => U => x 0) h,
    congrArg (fun x : PiLp 2 fun _ : Fin 2 => U => x 1) h⟩

theorem pair_add (a b c d : U) : pair e (a + c) (b + d) = pair e a b + pair e c d := by
  rw [pair, pair, pair, ← map_add]
  exact congrArg e (PiLp.ext fun i => by fin_cases i <;> rfl)

theorem pair_smul (r : ℝ) (a b : U) : pair e (r • a) (r • b) = r • pair e a b := by
  rw [pair, pair, ← map_smul]
  exact congrArg e (PiLp.ext fun i => by fin_cases i <;> rfl)

/-- Isometries with the same values at all `e(a, b)` are equal. -/
theorem isometry_ext {f g : U →ₗᵢ[ℝ] U} (h : ∀ a b, f (pair e a b) = g (pair e a b)) : f = g :=
  LinearIsometry.ext fun u => by
    obtain ⟨a, b, rfl⟩ := exists_pair e u
    exact h a b

/-- The isometry `e(a, b) ↦ f a + g b`, for `f` and `g` with orthogonal images. -/
def copair (f g : U →ₗᵢ[ℝ] U) (h : ∀ a b, inner ℝ (f a) (g b) = 0) : U →ₗᵢ[ℝ] U :=
  LinearMap.isometryOfInner
    { toFun := fun u => f (e.symm u 0) + g (e.symm u 1)
      map_add' := fun u v => by
        simp only [map_add, PiLp.add_apply]
        exact add_add_add_comm _ _ _ _
      map_smul' := fun r u => by
        simp only [map_smul, PiLp.smul_apply, RingHom.id_apply, smul_add] } fun u v => by
    have h' (a b : U) : inner ℝ (g a) (f b) = 0 := (real_inner_comm _ _).trans (h b a)
    change inner ℝ (f (e.symm u 0) + g (e.symm u 1)) (f (e.symm v 0) + g (e.symm v 1)) = _
    rw [inner_add_left, inner_add_right, inner_add_right, h, h', f.inner_map_map, g.inner_map_map,
      ← e.symm.inner_map_map u v, PiLp.inner_apply, Fin.sum_univ_two, add_zero, zero_add]

@[simp]
theorem copair_pair (f g : U →ₗᵢ[ℝ] U) (h) (a b : U) : copair e f g h (pair e a b) = f a + g b := by
  change f (e.symm (e (toLp 2 ![a, b])) 0) + g (e.symm (e (toLp 2 ![a, b])) 1) = _
  rw [e.symm_apply_apply]
  rfl

/-- The isometry `a ↦ e(a, 0)`. -/
def inl : U →ₗᵢ[ℝ] U :=
  LinearMap.isometryOfInner
    { toFun := fun a => pair e a 0
      map_add' := fun a b => by rw [← pair_add, add_zero]
      map_smul' := fun r a => by rw [RingHom.id_apply, ← pair_smul, smul_zero] }
    fun a b => (inner_pair e a 0 b 0).trans (by rw [inner_zero_left, add_zero])

/-- The isometry `b ↦ e(0, b)`. -/
def inr : U →ₗᵢ[ℝ] U :=
  LinearMap.isometryOfInner
    { toFun := fun b => pair e 0 b
      map_add' := fun a b => by rw [← pair_add, add_zero]
      map_smul' := fun r a => by rw [RingHom.id_apply, ← pair_smul, smul_zero] }
    fun a b => (inner_pair e 0 a 0 b).trans (by rw [inner_zero_left, zero_add])

theorem inl_apply (a : U) : inl e a = pair e a 0 := rfl

theorem inr_apply (b : U) : inr e b = pair e 0 b := rfl

theorem pair_eq_add (a b : U) : pair e a b = inl e a + inr e b := by
  rw [inl_apply, inr_apply, ← pair_add, add_zero, zero_add]

@[simp]
theorem pair_zero : pair e 0 0 = 0 := (inl e).map_zero

theorem inner_inl_inr (a b : U) : inner ℝ (inl e a) (inr e b) = 0 :=
  (inner_pair e a 0 0 b).trans (by rw [inner_zero_left, inner_zero_right, add_zero])

theorem inner_inl_mul_inr (f : U →ₗᵢ[ℝ] U) (a b : U) : inner ℝ ((inl e * f) a) (inr e b) = 0 :=
  inner_inl_inr e (f a) b

theorem inner_inl_mul_inr_mul (f g : U →ₗᵢ[ℝ] U) (a b : U) :
    inner ℝ ((inl e * f) a) ((inr e * g) b) = 0 :=
  inner_inl_inr e (f a) (g b)

/-- The sum `e(a, b) ↦ e(h a, k b)` of two isometries. -/
def sum (h k : U →ₗᵢ[ℝ] U) : U →ₗᵢ[ℝ] U :=
  copair e (inl e * h) (inr e * k) (inner_inl_mul_inr_mul e h k)

@[simp]
theorem sum_pair (h k : U →ₗᵢ[ℝ] U) (a b : U) : sum e h k (pair e a b) = pair e (h a) (k b) :=
  (copair_pair _ _ _ _ _ _).trans (pair_eq_add e _ _).symm

@[simp]
theorem sum_one : sum e 1 1 = 1 := isometry_ext e fun a b => sum_pair e 1 1 a b

/-- The isometry `e(a, b) ↦ e(b, a)`. -/
def twist : U →ₗᵢ[ℝ] U :=
  copair e (inr e) (inl e) fun a b => by rw [real_inner_comm, inner_inl_inr]

@[simp]
theorem twist_pair (a b : U) : twist e (pair e a b) = pair e b a :=
  (copair_pair _ _ _ _ _ _).trans ((add_comm _ _).trans (pair_eq_add e _ _).symm)

/-- The isometry `e(a, e(b, c)) ↦ e(e(a, b), c)`. -/
def reassoc : U →ₗᵢ[ℝ] U :=
  copair e (inl e * inl e)
    (copair e (inl e * inr e) (inr e) (inner_inl_mul_inr e (inr e))) fun a u => by
      obtain ⟨b, c, rfl⟩ := exists_pair e u
      rw [copair_pair, inner_add_right, LinearIsometry.coe_mul, LinearIsometry.coe_mul,
        Function.comp_apply, Function.comp_apply, (inl e).inner_map_map, inner_inl_inr,
        inner_inl_inr, add_zero]

@[simp]
theorem reassoc_pair (a b c : U) :
    reassoc e (pair e a (pair e b c)) = pair e (pair e a b) c := by
  rw [reassoc, copair_pair, copair_pair, ← add_assoc, pair_eq_add e (pair e a b), pair_eq_add e a b,
    map_add]
  rfl

/-- The isometry `e(e(a, b), c) ↦ e(a, e(b, c))`, as a composite of the others. -/
def reassocInv : U →ₗᵢ[ℝ] U :=
  twist e * sum e (twist e) 1 * reassoc e * twist e * sum e (twist e) 1

@[simp]
theorem reassocInv_pair (a b c : U) :
    reassocInv e (pair e (pair e a b) c) = pair e a (pair e b c) := by
  simp only [reassocInv, LinearIsometry.coe_mul, Function.comp_apply, sum_pair, twist_pair,
    LinearIsometry.coe_one, id, reassoc_pair]

section Level

/-- The finite-dimensional subspaces of `U`. -/
abbrev Level (U : Type u) [NormedAddCommGroup U] [InnerProductSpace ℝ U] : Type u :=
  (IndexingSet.univ : IndexingSet U)

open IndexingSet (mapIsometry imageLevel)

/-- The subspace of the vectors `e(a, b)` with `a ∈ V` and `b ∈ W`. -/
def sumLevel (V W : Level U) : Level U := imageLevel ⟨e.toLinearIsometry⟩ ![V, W]

theorem mem_sumLevel {V W : Level U} {u : U} :
    u ∈ (sumLevel e V W).1 ↔ ∃ a ∈ V.1, ∃ b ∈ W.1, pair e a b = u := by
  constructor
  · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
    exact ⟨x 0, (x 0).2, x 1, (x 1).2, congrArg e (PiLp.ext fun i => by fin_cases i <;> rfl)⟩
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact ⟨_, ⟨Fin.cons ⟨a, ha⟩ (Fin.cons ⟨b, hb⟩ finZeroElim), rfl⟩,
      congrArg e (PiLp.ext fun i => by fin_cases i <;> rfl)⟩

theorem pair_mem_sumLevel {V W : Level U} {a b : U} :
    pair e a b ∈ (sumLevel e V W).1 ↔ a ∈ V.1 ∧ b ∈ W.1 := by
  rw [mem_sumLevel]
  constructor
  · rintro ⟨a', ha, b', hb, h⟩
    obtain ⟨rfl, rfl⟩ := (pair_inj e).1 h
    exact ⟨ha, hb⟩
  · exact fun h => ⟨a, h.1, b, h.2, rfl⟩

/-- Levels with the same vectors `e(a, b)` are equal. -/
theorem level_ext {V W : Level U} (h : ∀ a b, pair e a b ∈ V.1 ↔ pair e a b ∈ W.1) : V = W :=
  Subtype.ext (Submodule.ext fun u => by
    obtain ⟨a, b, rfl⟩ := exists_pair e u
    exact h a b)

theorem mem_mapIsometry {f : U →ₗᵢ[ℝ] U} {V : Level U} {u : U} :
    f u ∈ (mapIsometry f V).1 ↔ u ∈ V.1 :=
  ⟨fun ⟨_, hv, h⟩ => f.injective h ▸ hv, fun h => ⟨u, h, rfl⟩⟩

theorem sumLevel_inj {V V' W W' : Level U} :
    sumLevel e V W = sumLevel e V' W' ↔ V = V' ∧ W = W' := by
  refine ⟨fun h => ?_, fun h => h.1 ▸ h.2 ▸ rfl⟩
  have key (a b : U) : a ∈ V.1 ∧ b ∈ W.1 ↔ a ∈ V'.1 ∧ b ∈ W'.1 := by
    rw [← pair_mem_sumLevel e, h, pair_mem_sumLevel]
  exact ⟨Subtype.ext (Submodule.ext fun a => by simpa using key a 0),
    Subtype.ext (Submodule.ext fun b => by simpa using key 0 b)⟩

@[simp]
theorem mapIsometry_one (V : Level U) : mapIsometry 1 V = V := Subtype.ext (Submodule.map_id _)

theorem mapIsometry_mul (f g : U →ₗᵢ[ℝ] U) (V : Level U) :
    mapIsometry (f * g) V = mapIsometry f (mapIsometry g V) :=
  Subtype.ext (Submodule.map_comp g.toLinearMap f.toLinearMap V.1)

@[simp]
theorem mapIsometry_sum (h k : U →ₗᵢ[ℝ] U) (V W : Level U) :
    mapIsometry (sum e h k) (sumLevel e V W) = sumLevel e (mapIsometry h V) (mapIsometry k W) := by
  refine Subtype.ext (le_antisymm ?_ fun u hu => ?_)
  · rintro _ ⟨u, hu, rfl⟩
    obtain ⟨a, ha, b, hb, rfl⟩ := (mem_sumLevel e).1 hu
    exact (mem_sumLevel e).2 ⟨h a, ⟨a, ha, rfl⟩, k b, ⟨b, hb, rfl⟩, (sum_pair e h k a b).symm⟩
  · obtain ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩ := (mem_sumLevel e).1 hu
    exact ⟨pair e a b, (mem_sumLevel e).2 ⟨a, ha, b, hb, rfl⟩, sum_pair e h k a b⟩

@[simp]
theorem mapIsometry_twist (V W : Level U) :
    mapIsometry (twist e) (sumLevel e V W) = sumLevel e W V := by
  refine Subtype.ext (le_antisymm ?_ fun u hu => ?_)
  · rintro _ ⟨u, hu, rfl⟩
    obtain ⟨a, ha, b, hb, rfl⟩ := (mem_sumLevel e).1 hu
    exact (mem_sumLevel e).2 ⟨b, hb, a, ha, (twist_pair e a b).symm⟩
  · obtain ⟨a, ha, b, hb, rfl⟩ := (mem_sumLevel e).1 hu
    exact ⟨pair e b a, (mem_sumLevel e).2 ⟨b, hb, a, ha, rfl⟩, twist_pair e b a⟩

@[simp]
theorem mapIsometry_reassoc (V₁ V₂ V₃ : Level U) :
    mapIsometry (reassoc e) (sumLevel e V₁ (sumLevel e V₂ V₃)) =
      sumLevel e (sumLevel e V₁ V₂) V₃ := by
  refine Subtype.ext (le_antisymm ?_ fun u hu => ?_)
  · rintro _ ⟨u, hu, rfl⟩
    obtain ⟨a, ha, v, hv, rfl⟩ := (mem_sumLevel e).1 hu
    obtain ⟨b, hb, c, hc, rfl⟩ := (mem_sumLevel e).1 hv
    exact (mem_sumLevel e).2 ⟨pair e a b, (mem_sumLevel e).2 ⟨a, ha, b, hb, rfl⟩, c, hc,
      (reassoc_pair e a b c).symm⟩
  · obtain ⟨v, hv, c, hc, rfl⟩ := (mem_sumLevel e).1 hu
    obtain ⟨a, ha, b, hb, rfl⟩ := (mem_sumLevel e).1 hv
    exact ⟨pair e a (pair e b c), (mem_sumLevel e).2
      ⟨a, ha, _, (mem_sumLevel e).2 ⟨b, hb, c, hc, rfl⟩, rfl⟩, reassoc_pair e a b c⟩

/-- The zero subspace. -/
def zeroLevel : Level U := ⟨⊥, (inferInstance : FiniteDimensional ℝ (⊥ : Submodule ℝ U))⟩

@[simp]
theorem mapIsometry_inr (W : Level U) : mapIsometry (inr e) W = sumLevel e zeroLevel W := by
  refine Subtype.ext (le_antisymm ?_ fun u hu => ?_)
  · rintro _ ⟨b, hb, rfl⟩
    exact (mem_sumLevel e).2 ⟨0, zero_mem _, b, hb, rfl⟩
  · obtain ⟨a, ha, b, hb, rfl⟩ := (mem_sumLevel e).1 hu
    obtain rfl : a = 0 := (Submodule.mem_bot ℝ).1 ha
    exact ⟨b, hb, rfl⟩

end Level

end ComplementaryLemmas.LinearSmash
