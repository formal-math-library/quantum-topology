import Canon.BMW.Braid
import Canon.BMW.Tower
import Canon.Braid.ExponentSum
import Canon.Lemmas.BMW.Generation
import Canon.Lemmas.BMW.Models
import Canon.Lemmas.Braid.ExponentSum
import Canon.Lemmas.Braid.Stabilisation

/-!
# Tests for the braid group in the Birman–Murakami–Wenzl algebra

* The homomorphism `BMWAlgebraB.ofBraid` sends every Artin generator to the crossing generator
  with the same index and its inverse to the inverse, and it is the only homomorphism which does
  so.  The images satisfy the skein relation of the algebra.
* The image of an Artin generator removes a curl at the price `a⁻¹` and that of its inverse at
  the price `a`, and it satisfies the cubic equation with the root `a⁻¹`.
* The images of the braids span the algebra: it is a quotient of the group algebra of the braid
  group.
* It is compatible with adding a strand to a braid and with the standard map of the tower.
* For a unit `κ` the rescaled assignment `σ i ↦ κ⁻¹ g i` of the source extends to a
  homomorphism, the product of `BMWAlgebraB.ofBraid` with the power `κ ^ (-e)` of the exponent
  sum `e`; when `z = κ + κ⁻¹`, the character `g i ↦ κ` of the algebra takes the value `κ ^ e`
  at the image of a braid.
* For `a = 2` and `z = 1` on three strands, the image of an Artin generator is not the inverse of
  the crossing generator, the image of the square of an Artin generator is not one, and the
  images of the two Artin generators do not commute: the homomorphism does not factor through
  the symmetric group nor through an abelian group.
-/

namespace BMWAlgebraB.BraidSanity

open BMWAlgebraB Braid.BraidGroup

section general

variable {R : Type*} [CommRing R] (a z : Rˣ) {n : ℕ}

/-- An Artin generator goes to the crossing generator with the same index. -/
theorem ofBraid_σ (i : Fin (n - 1)) : ofBraid a z n (σ i) = g a z i :=
  Braid.BraidGroup.lift_σ _ _ _ i

/-- The inverse of an Artin generator goes to the inverse of the crossing generator. -/
theorem ofBraid_σ_inv (i : Fin (n - 1)) : ofBraid a z n (σ i)⁻¹ = (g a z i)⁻¹ := by
  rw [map_inv, ofBraid_σ]

/-- The braid of a one-letter word goes to the crossing generator of the letter. -/
theorem ofBraid_mk_of (i : Fin (n - 1)) :
    ofBraid a z n (Braid.BraidGroup.mk n (FreeGroup.of i)) = g a z i := by
  rw [mk_of, ofBraid_σ]

/-- The image of the braid `σ 0 * (σ 1)⁻¹ * σ 0` on three strands, in the algebra. -/
theorem ofBraid_word :
    ((ofBraid a z 3 (σ (n := 3) 0 * (σ (n := 3) 1)⁻¹ * σ (n := 3) 0) :
        (BMWAlgebraB R a z 3)ˣ) : BMWAlgebraB R a z 3) =
      (g (n := 3) a z 0 : BMWAlgebraB R a z 3) *
        (((g (n := 3) a z 1)⁻¹ : (BMWAlgebraB R a z 3)ˣ) : BMWAlgebraB R a z 3) *
          g (n := 3) a z 0 := by
  rw [map_mul, map_mul, ofBraid_σ_inv, ofBraid_σ]
  rfl

/-- The homomorphism is the only one which sends every Artin generator to the crossing generator
with the same index. -/
theorem existsUnique_ofBraid :
    ∃! φ : Braid.BraidGroup n →* (BMWAlgebraB R a z n)ˣ, ∀ i : Fin (n - 1), φ (σ i) = g a z i :=
  ⟨ofBraid a z n, fun i => ofBraid_σ a z i, fun _ hφ =>
    Braid.BraidGroup.hom_ext fun i => (hφ i).trans (ofBraid_σ a z i).symm⟩

/-- The images of an Artin generator and of its inverse satisfy the skein relation. -/
theorem ofBraid_skein (i : Fin (n - 1)) :
    ((ofBraid a z n (σ i) : (BMWAlgebraB R a z n)ˣ) : BMWAlgebraB R a z n) +
        ((ofBraid a z n (σ i)⁻¹ : (BMWAlgebraB R a z n)ˣ) : BMWAlgebraB R a z n) =
      (z : R) • (1 + e a z i) := by
  rw [ofBraid_σ_inv, ofBraid_σ]
  exact skein a z i

/-- The image of an Artin generator removes a curl at the price `a⁻¹`: its product with the
cup–cap generator of the same index is `a⁻¹` times that generator. -/
theorem ofBraid_σ_mul_e (i : Fin (n - 1)) :
    ((ofBraid a z n (σ i) : (BMWAlgebraB R a z n)ˣ) : BMWAlgebraB R a z n) * e a z i =
      ((a⁻¹ : Rˣ) : R) • e a z i := by
  rw [ofBraid_σ]
  exact g_mul_e a z i

/-- The image of the inverse of an Artin generator removes a curl at the price `a`. -/
theorem ofBraid_σ_inv_mul_e (i : Fin (n - 1)) :
    ((ofBraid a z n (σ i)⁻¹ : (BMWAlgebraB R a z n)ˣ) : BMWAlgebraB R a z n) * e a z i =
      (a : R) • e a z i := by
  rw [ofBraid_σ_inv]
  have h : e a z i = (a : R) • ((g a z i : BMWAlgebraB R a z n) * e a z i) := by
    rw [g_mul_e, smul_smul, Units.mul_inv, one_smul]
  conv_lhs => rw [h]
  rw [mul_smul_comm, ← mul_assoc, Units.inv_mul, one_mul]

/-- The image of an Artin generator satisfies the cubic equation with roots `a⁻¹` and the two
roots of `x² - z x + 1`, written with the image of the square of the generator. -/
theorem ofBraid_σ_cubic (i : Fin (n - 1)) :
    (((ofBraid a z n (σ i) : (BMWAlgebraB R a z n)ˣ) : BMWAlgebraB R a z n) -
        ((a⁻¹ : Rˣ) : R) • 1) *
      (((ofBraid a z n (σ i ^ 2) : (BMWAlgebraB R a z n)ˣ) : BMWAlgebraB R a z n) -
        (z : R) • ((ofBraid a z n (σ i) : (BMWAlgebraB R a z n)ˣ) : BMWAlgebraB R a z n) + 1) =
      0 := by
  rw [map_pow, ofBraid_σ, pow_two, Units.val_mul]
  have h1 : (g a z i : BMWAlgebraB R a z n) * g a z i - (z : R) • (g a z i : BMWAlgebraB R a z n)
      + 1 = ((z : R) * ((a⁻¹ : Rˣ) : R)) • e a z i := by
    rw [g_mul_g, smul_add, smul_smul]
    abel
  rw [h1, mul_smul_comm, sub_mul, g_mul_e, smul_mul_assoc, one_mul, sub_self, smul_zero]

/-- The images of the braids span the algebra over the scalars, so that the algebra is a
quotient of the group algebra of the braid group. -/
theorem span_range_ofBraid :
    Submodule.span R (Set.range fun β : Braid.BraidGroup n =>
      ((ofBraid a z n β : (BMWAlgebraB R a z n)ˣ) : BMWAlgebraB R a z n)) = ⊤ := by
  rw [eq_top_iff]
  rintro x -
  have hmul : ∀ x y : BMWAlgebraB R a z n,
      x ∈ Submodule.span R (Set.range fun β : Braid.BraidGroup n =>
        ((ofBraid a z n β : (BMWAlgebraB R a z n)ˣ) : BMWAlgebraB R a z n)) →
      y ∈ Submodule.span R (Set.range fun β : Braid.BraidGroup n =>
        ((ofBraid a z n β : (BMWAlgebraB R a z n)ˣ) : BMWAlgebraB R a z n)) →
      x * y ∈ Submodule.span R (Set.range fun β : Braid.BraidGroup n =>
        ((ofBraid a z n β : (BMWAlgebraB R a z n)ˣ) : BMWAlgebraB R a z n)) := by
    intro x y hx hy
    have h := Submodule.mul_mem_mul hx hy
    rw [Submodule.span_mul_span] at h
    refine Submodule.span_mono ?_ h
    rintro _ ⟨_, ⟨β, rfl⟩, _, ⟨γ, rfl⟩, rfl⟩
    exact ⟨β * γ, congrArg Units.val (map_mul (ofBraid a z n) β γ)⟩
  have hg : ∀ i : Fin (n - 1), (g a z i : BMWAlgebraB R a z n) ∈
      Submodule.span R (Set.range fun β : Braid.BraidGroup n =>
        ((ofBraid a z n β : (BMWAlgebraB R a z n)ˣ) : BMWAlgebraB R a z n)) := fun i =>
    Submodule.subset_span ⟨σ i, congrArg Units.val (ofBraid_σ a z i)⟩
  have hg' : ∀ i : Fin (n - 1),
      (((g a z i)⁻¹ : (BMWAlgebraB R a z n)ˣ) : BMWAlgebraB R a z n) ∈
      Submodule.span R (Set.range fun β : Braid.BraidGroup n =>
        ((ofBraid a z n β : (BMWAlgebraB R a z n)ˣ) : BMWAlgebraB R a z n)) := fun i =>
    Submodule.subset_span ⟨(σ i)⁻¹, congrArg Units.val (ofBraid_σ_inv a z i)⟩
  have h1 : (1 : BMWAlgebraB R a z n) ∈
      Submodule.span R (Set.range fun β : Braid.BraidGroup n =>
        ((ofBraid a z n β : (BMWAlgebraB R a z n)ˣ) : BMWAlgebraB R a z n)) :=
    Submodule.subset_span ⟨1, congrArg Units.val (map_one (ofBraid a z n))⟩
  refine BMWAlgebraB.induction a z (C := fun x => x ∈ Submodule.span R
    (Set.range fun β : Braid.BraidGroup n =>
      ((ofBraid a z n β : (BMWAlgebraB R a z n)ˣ) : BMWAlgebraB R a z n))) ?_ hg hg' ?_ ?_ hmul x
  · intro r
    rw [Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ _ h1
  · intro i
    rw [e_eq]
    exact Submodule.sub_mem _ (Submodule.smul_mem _ _ (Submodule.add_mem _ (hg i) (hg' i))) h1
  · exact fun x y hx hy => Submodule.add_mem _ hx hy

/-- Adding a strand to a braid corresponds to the standard map of the tower. -/
theorem incl_ofBraid (β : Braid.BraidGroup n) :
    incl a z (Nat.le_succ n) ((ofBraid a z n β : (BMWAlgebraB R a z n)ˣ) : BMWAlgebraB R a z n) =
      ((ofBraid a z (n + 1) (inclSucc n β) : (BMWAlgebraB R a z (n + 1))ˣ) :
        BMWAlgebraB R a z (n + 1)) := by
  have h : (Units.map (incl a z (Nat.le_succ n) : BMWAlgebraB R a z n →* _)).comp
      (ofBraid a z n) = (ofBraid a z (n + 1)).comp (inclSucc n) := by
    refine Braid.BraidGroup.hom_ext fun i => Units.ext ?_
    rw [MonoidHom.comp_apply, MonoidHom.comp_apply, inclSucc_σ, ofBraid_σ, ofBraid_σ,
      Units.coe_map]
    exact lift_g a z _ _ _ _ _ _ _ _ _ _ _ i
  exact congrArg Units.val (DFunLike.congr_fun h β)

/-- For a unit `κ` with `z = κ + κ⁻¹`, the character of the algebra that sends every crossing
generator to `κ` takes the value `κ ^ e` at the image of a braid with exponent sum `e`. -/
theorem character_ofBraid (κ : Rˣ) (hκ : (z : R) = (κ : R) + ((κ⁻¹ : Rˣ) : R))
    (β : Braid.BraidGroup n) :
    character a z κ hκ n ((ofBraid a z n β : (BMWAlgebraB R a z n)ˣ) : BMWAlgebraB R a z n) =
      ((κ ^ Multiplicative.toAdd (exponentSum n β) : Rˣ) : R) := by
  have h := map_eq_zpow_exponentSum
    ((Units.map (character a z κ hκ n : BMWAlgebraB R a z n →* R)).comp (ofBraid a z n)) κ
    (fun i => Units.ext (by
      rw [MonoidHom.comp_apply, ofBraid_σ, Units.coe_map]
      exact character_g a z κ hκ i)) β
  rw [← h, MonoidHom.comp_apply, Units.coe_map]
  rfl

/-- The rescaled map of the source: for a unit `κ` of the ring, the assignment `σ i ↦ κ⁻¹ g i`
extends to a homomorphism from the braid group to the units of the algebra, and its value at a
braid `β` with exponent sum `e` is `κ ^ (-e)` times the image of `β`. -/
theorem exists_rescaled (κ : Rˣ) :
    ∃ ψ : Braid.BraidGroup n →* (BMWAlgebraB R a z n)ˣ,
      (∀ i, ((ψ (σ i) : (BMWAlgebraB R a z n)ˣ) : BMWAlgebraB R a z n) =
        ((κ⁻¹ : Rˣ) : R) • (g a z i : BMWAlgebraB R a z n)) ∧
      ∀ β, ((ψ β : (BMWAlgebraB R a z n)ˣ) : BMWAlgebraB R a z n) =
        ((κ ^ (-Multiplicative.toAdd (exponentSum n β)) : Rˣ) : R) •
          ((ofBraid a z n β : (BMWAlgebraB R a z n)ˣ) : BMWAlgebraB R a z n) := by
  let c : Braid.BraidGroup n →* (BMWAlgebraB R a z n)ˣ :=
    (Units.map (algebraMap R (BMWAlgebraB R a z n) : R →* BMWAlgebraB R a z n)).comp
      ((zpowersHom Rˣ κ⁻¹).comp (exponentSum n))
  have hc : ∀ β, ((c β : (BMWAlgebraB R a z n)ˣ) : BMWAlgebraB R a z n) =
      algebraMap R (BMWAlgebraB R a z n)
        ((κ ^ (-Multiplicative.toAdd (exponentSum n β)) : Rˣ) : R) := by
    intro β
    simp only [c, MonoidHom.comp_apply, Units.coe_map, zpowersHom_apply, MonoidHom.coe_coe,
      inv_zpow']
  have hcomm : ∀ (β : Braid.BraidGroup n) (u : (BMWAlgebraB R a z n)ˣ), c β * u = u * c β := by
    intro β u
    refine Units.ext ?_
    rw [Units.val_mul, Units.val_mul, hc]
    exact Algebra.commutes _ _
  refine ⟨{ toFun := fun β => c β * ofBraid a z n β
            map_one' := by rw [map_one, map_one, one_mul]
            map_mul' := fun β γ => by
              rw [map_mul, map_mul, mul_assoc, ← mul_assoc (c γ), hcomm γ, mul_assoc,
                ← mul_assoc] }, fun i => ?_, fun β => ?_⟩
  · rw [MonoidHom.coe_mk, OneHom.coe_mk, Units.val_mul, hc, toAdd_exponentSum_σ, ofBraid_σ,
      Algebra.smul_def, zpow_neg, zpow_one]
  · rw [MonoidHom.coe_mk, OneHom.coe_mk, Units.val_mul, hc, Algebra.smul_def]

/-- On at most one strand the braid group is trivial, and so is the homomorphism. -/
theorem ofBraid_of_le_one (hn : n ≤ 1) (β : Braid.BraidGroup n) : ofBraid a z n β = 1 := by
  have h : ofBraid a z n = 1 :=
    Braid.BraidGroup.hom_ext fun i => absurd i.2 (by omega)
  rw [h, MonoidHom.one_apply]

end general

/-! ### Three strands, with `a = 2` and `z = 1` -/

section three

variable (a z : ℚˣ) (ha : (a : ℚ) = 2) (hz : (z : ℚ) = 1)

include ha hz

/-- A representation of dimension three of the algebra on three strands. -/
theorem exists_rep_three :
    ∃ ρ : BMWAlgebraB ℚ a z 3 →ₐ[ℚ] Matrix (Fin 3) (Fin 3) ℚ,
      (∀ i : Fin 2, ρ (g (n := 3) a z i) = Models.threeG i) ∧
        ∀ i : Fin 2, ρ (e (n := 3) a z i) = Models.threeE i := by
  have hne : ∀ i j : Fin 2, (j.val = i.val + 1 ∨ i.val = j.val + 1) → i ≠ j := by
    rintro i j h rfl
    omega
  have ha' : ((a⁻¹ : ℚˣ) : ℚ) = 1 / 2 := by
    rw [Units.val_inv_eq_inv_val, ha, one_div]
  refine ⟨lift a z
    (fun i => ⟨Models.threeG i, Models.threeGInv i, Models.threeG_mul_inv i,
      Models.threeGInv_mul i⟩) Models.threeE
    (fun i => ?_) (fun i j _ => Models.three_braid i j)
    (fun i j h => absurd h (by have := j.2; omega))
    (fun i j h => Models.three_e_e_e i j (hne i j h))
    (fun i j h => Models.three_g_g_e i j (hne i j h))
    (fun i j h => Models.three_e_g_g i j (hne i j h))
    (fun i => ?_) (fun i => ?_) (fun i j h => ?_),
    lift_g (n := 3) _ _ _ _ _ _ _ _ _ _ _ _ _, lift_e (n := 3) _ _ _ _ _ _ _ _ _ _ _ _ _⟩
  · rw [hz, one_smul]
    exact Models.three_skein i
  · rw [ha']
    exact Models.three_g_mul_e i
  · rw [ha']
    exact Models.three_e_mul_g i
  · rw [ha]
    exact Models.three_e_g_e i j (hne i j h)

/-- The image of an Artin generator is not the inverse of the crossing generator: a positive
crossing and a negative crossing have different images. -/
theorem ofBraid_σ_ne_inv :
    ofBraid a z 3 (σ (n := 3) 0) ≠ (g (n := 3) a z 0)⁻¹ := by
  obtain ⟨ρ, hg, -⟩ := exists_rep_three a z ha hz
  rw [ofBraid_σ]
  intro h
  have h1 : (g (n := 3) a z 0 : BMWAlgebraB ℚ a z 3) * g (n := 3) a z 0 = 1 := by
    nth_rewrite 2 [h]
    exact Units.mul_inv _
  have h2 := congrArg ρ h1
  rw [map_mul, hg 0, map_one] at h2
  have h3 := congrFun (congrFun h2 0) 0
  simp [Models.threeG, Matrix.mul_apply, Fin.sum_univ_three] at h3
  norm_num at h3

/-- The square of an Artin generator does not go to one: the homomorphism does not factor
through the symmetric group. -/
theorem ofBraid_σ_sq_ne_one : ofBraid a z 3 (σ (n := 3) 0 ^ 2) ≠ 1 := by
  obtain ⟨ρ, hg, -⟩ := exists_rep_three a z ha hz
  rw [map_pow, ofBraid_σ]
  intro h
  have h1 : (g (n := 3) a z 0 : BMWAlgebraB ℚ a z 3) * g (n := 3) a z 0 = 1 := by
    have := congrArg Units.val h
    rwa [pow_two, Units.val_mul, Units.val_one] at this
  have h2 := congrArg ρ h1
  rw [map_mul, hg 0, map_one] at h2
  have h3 := congrFun (congrFun h2 0) 0
  simp [Models.threeG, Matrix.mul_apply, Fin.sum_univ_three] at h3
  norm_num at h3

/-- The images of the two Artin generators on three strands do not commute. -/
theorem ofBraid_not_comm :
    ofBraid a z 3 (σ (n := 3) 0 * σ (n := 3) 1) ≠ ofBraid a z 3 (σ (n := 3) 1 * σ (n := 3) 0) := by
  obtain ⟨ρ, hg, -⟩ := exists_rep_three a z ha hz
  rw [map_mul, map_mul, ofBraid_σ, ofBraid_σ]
  intro h
  have h1 := congrArg (fun u : (BMWAlgebraB ℚ a z 3)ˣ => ρ (u : BMWAlgebraB ℚ a z 3)) h
  simp only [Units.val_mul, map_mul] at h1
  rw [hg 0, hg 1] at h1
  exact Models.threeG_not_comm h1

end three

end BMWAlgebraB.BraidSanity
