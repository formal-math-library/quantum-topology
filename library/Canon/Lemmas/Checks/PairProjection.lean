/-
The measurement of a pair of anyons through a trivalent vertex.
-/
import Canon.Anyon.MeasurementOnly.Teleportation
import Canon.Lemmas.Anyon.UnitaryDual

/-!
# The projection of a pair through a trivalent vertex

When two anyons fuse to the charge `c` in one way, the projection of the pair onto `c` is the
trivalent vertex of that channel after its adjoint, divided by the value of the bubble.  With the
isotopy invariant normalisation the bubble is the square root of `d_a d_b / d_c`.  The outcome `c`
of a measured pair in `Anyon.teleportPairProj` is this diagram on the two anyons of the pair.
-/

universe v u

open CategoryTheory MonoidalCategory TensorCat DaggerCategory Anyon

namespace Checks.PairProjection

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [IsFusion ℂ C] [DaggerCategory C] [IsCStarFusion C]

/-- The charge projection through a vertex `w` whose bubble has the value `r`. -/
theorem chargeProj_eq_vertex {c : SimpleClass C} {X : C} {w : c.out ⟶ X} {r : ℂ} (hr : r ≠ 0)
    (hw : w ≫ dagger w = r • 𝟙 c.out) (h1 : Module.finrank ℂ (c.out ⟶ X) ≤ 1) :
    chargeProj c X = r⁻¹ • (dagger w ≫ w) := by
  have hw0 : w ≠ 0 := fun h => by
    rw [h, Limits.zero_comp] at hw
    exact id_nonzero c.out ((smul_eq_zero.1 hw.symm).resolve_left hr)
  have : Module.Finite ℂ (c.out ⟶ X) := IsLocallyFinite.finite_hom (k := ℂ) _ _
  refine (chargeProj_unique c _ (fun f => ?_) fun d hd f => ?_).symm
  · obtain ⟨z, rfl⟩ := (finrank_eq_one_iff_of_nonzero' w hw0).1
      (le_antisymm h1 (Module.finrank_pos_iff_exists_ne_zero.2 ⟨w, hw0⟩)) f
    rw [Linear.comp_smul, Linear.smul_comp, ← Category.assoc, hw, Linear.smul_comp,
      Category.id_comp, smul_smul, smul_smul, mul_right_comm, inv_mul_cancel₀ hr, one_mul]
  · rw [Linear.comp_smul, ← Category.assoc, SimpleClass.hom_out_eq_zero_of_ne hd (f ≫ dagger w),
      Limits.zero_comp, smul_zero]

variable {a : C} [Simple a] (p : UnitaryDual a)

section Normalised

variable {b : C} [Simple b] (q : UnitaryDual b) {c : SimpleClass C} (s : UnitaryDual c.out)

/-- **The charge projection of two anyons**: when they fuse to `c` in one way and the bubble of the
vertex `w` is `√(d_a d_b / d_c)`, it is `√(d_c / (d_a d_b))` times the vertex after its adjoint. -/
theorem chargeProj_eq_sqrt_smul (h1 : Module.finrank ℂ (c.out ⟶ a ⊗ b) ≤ 1) {w : c.out ⟶ a ⊗ b}
    (hw : w ≫ dagger w = ((√(p.dim * q.dim / s.dim) : ℝ) : ℂ) • 𝟙 c.out) :
    chargeProj c (a ⊗ b) = ((√(s.dim / (p.dim * q.dim)) : ℝ) : ℂ) • (dagger w ≫ w) := by
  have hd : 0 < p.dim * q.dim / s.dim := div_pos (mul_pos p.dim_pos q.dim_pos) s.dim_pos
  rw [chargeProj_eq_vertex (Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 hd).ne') hw h1,
    ← Complex.ofReal_inv, ← Real.sqrt_inv, inv_div]

/-- When two anyons fuse to `c` there is a vertex with this normalisation. -/
theorem exists_vertex {f : c.out ⟶ a ⊗ b} (hf : f ≠ 0) : ∃ w : c.out ⟶ a ⊗ b,
    w ≫ dagger w = ((√(p.dim * q.dim / s.dim) : ℝ) : ℂ) • 𝟙 c.out := by
  obtain ⟨z, -, hz⟩ := exists_smul_isometry_of_ne_zero hf
  refine ⟨((√(√(p.dim * q.dim / s.dim)) : ℝ) : ℂ) • z • f, ?_⟩
  rw [dagger_smul, Complex.conj_ofReal, Linear.smul_comp, Linear.comp_smul, hz, smul_smul,
    ← Complex.ofReal_mul, Real.mul_self_sqrt (Real.sqrt_nonneg _)]

end Normalised

variable {t y : C}

/-- **The outcome `c` of the pair `A B`**: the diagram of the page on the first two anyons. -/
theorem teleportPairProj_true_eq {c : SimpleClass C} {w : c.out ⟶ a ⊗ p.dual} {r : ℂ} (hr : r ≠ 0)
    (hw : w ≫ dagger w = r • 𝟙 c.out) (h1 : Module.finrank ℂ (c.out ⟶ a ⊗ p.dual) ≤ 1)
    (φ : t ⟶ y ⊗ (a ⊗ (p.dual ⊗ a))) :
    teleportPairProj p true c φ = φ ≫ y ◁ ((α_ a p.dual a).inv ≫
      (r⁻¹ • (dagger w ≫ w)) ▷ a ≫ (α_ a p.dual a).hom) := by
  rw [← chargeProj_eq_vertex hr hw h1]
  rfl

/-- **The outcome `c` of the pair `B C`**: the diagram of the page on the last two anyons. -/
theorem teleportPairProj_false_eq {c : SimpleClass C} {w : c.out ⟶ p.dual ⊗ a} {r : ℂ} (hr : r ≠ 0)
    (hw : w ≫ dagger w = r • 𝟙 c.out) (h1 : Module.finrank ℂ (c.out ⟶ p.dual ⊗ a) ≤ 1)
    (φ : t ⟶ y ⊗ (a ⊗ (p.dual ⊗ a))) :
    teleportPairProj p false c φ = φ ≫ y ◁ (a ◁ (r⁻¹ • (dagger w ≫ w))) := by
  rw [← chargeProj_eq_vertex hr hw h1]
  rfl

end Checks.PairProjection
