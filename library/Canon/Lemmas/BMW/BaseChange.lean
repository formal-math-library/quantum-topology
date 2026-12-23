import Canon.Lemmas.BMW.MarkovFamily
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.RingTheory.TensorProduct.Maps

/-!
# Change of the base ring for Birman–Murakami–Wenzl algebras and Markov families

A ring homomorphism `f : R →+* S` induces ring homomorphisms
`BMWAlgebraB R a z n →+* BMWAlgebraB S (f a) (f z) n` (`BMWAlgebraB.mapRingHom`), and for an
`R`-algebra `S` there are comparison maps
`BMWAlgebraB S (f a) (f z) n →ₐ[S] S ⊗[R] BMWAlgebraB R a z n` (`BMWAlgebraB.toBaseChange`).
With them Markov families are pulled back along `f` (`IsMarkovFamily.exists_of_ringHom`),
assembled over a product of rings (`IsMarkovFamily.exists_pi`) and extended to `S`
(`IsMarkovFamily.exists_baseChange`).
-/

open scoped TensorProduct

namespace BMWAlgebraB

universe u v w

section Map

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] (f : R →+* S) (a z : Rˣ) (n : ℕ)

/-- The loop value is compatible with ring homomorphisms. -/
theorem map_delta :
    f (delta a z) = delta (Units.map (f : R →* S) a) (Units.map (f : R →* S) z) := by
  simp [delta]

/-- The ring homomorphism between Birman–Murakami–Wenzl algebras induced by a ring homomorphism
of the base rings; it sends generators to generators. -/
noncomputable def mapRingHom :
    BMWAlgebraB R a z n →+*
      BMWAlgebraB S (Units.map (f : R →* S) a) (Units.map (f : R →* S) z) n :=
  letI : Algebra R (BMWAlgebraB S (Units.map (f : R →* S) a) (Units.map (f : R →* S) z) n) :=
    Algebra.compHom _ f
  (lift a z (fun i => g _ _ i) (fun i => e _ _ i)
    (fun i => skein _ _ i)
    (fun _ _ hij => g_braid _ _ _ _ hij) (fun _ _ hij => g_comm _ _ _ _ hij)
    (fun _ _ hij => e_e_e _ _ _ _ hij)
    (fun _ _ hij => g_g_e _ _ _ _ hij) (fun _ _ hij => e_g_g _ _ _ _ hij)
    (fun i => g_mul_e _ _ i)
    (fun i => e_mul_g _ _ i)
    (fun _ _ hij => e_g_e _ _ _ _ hij) :
    BMWAlgebraB R a z n →ₐ[R]
      BMWAlgebraB S (Units.map (f : R →* S) a) (Units.map (f : R →* S) z) n).toRingHom

/-- The induced map sends a crossing generator to the crossing generator with the same index. -/
@[simp]
theorem mapRingHom_g (i : Fin (n - 1)) :
    mapRingHom f a z n (g a z i : BMWAlgebraB R a z n) =
      (g (Units.map (f : R →* S) a) (Units.map (f : R →* S) z) i : BMWAlgebraB S _ _ n) := by
  let _ : Algebra R (BMWAlgebraB S (Units.map (f : R →* S) a) (Units.map (f : R →* S) z) n) :=
    Algebra.compHom _ f
  exact lift_g ..

/-- The induced map sends the inverse of a crossing generator to the inverse of the crossing
generator with the same index. -/
@[simp]
theorem mapRingHom_g_inv (i : Fin (n - 1)) :
    mapRingHom f a z n (((g a z i)⁻¹ : (BMWAlgebraB R a z n)ˣ) : BMWAlgebraB R a z n) =
      (((g (Units.map (f : R →* S) a) (Units.map (f : R →* S) z) i)⁻¹ : (BMWAlgebraB S _ _ n)ˣ) :
        BMWAlgebraB S _ _ n) := by
  let _ : Algebra R (BMWAlgebraB S (Units.map (f : R →* S) a) (Units.map (f : R →* S) z) n) :=
    Algebra.compHom _ f
  exact lift_g_inv ..

/-- The induced map sends a cup–cap generator to the cup–cap generator with the same index. -/
@[simp]
theorem mapRingHom_e (i : Fin (n - 1)) :
    mapRingHom f a z n (e a z i) =
      e (Units.map (f : R →* S) a) (Units.map (f : R →* S) z) i := by
  let _ : Algebra R (BMWAlgebraB S (Units.map (f : R →* S) a) (Units.map (f : R →* S) z) n) :=
    Algebra.compHom _ f
  exact lift_e ..

/-- The induced map is semilinear over the homomorphism of the base rings. -/
theorem mapRingHom_smul (r : R) (x : BMWAlgebraB R a z n) :
    mapRingHom f a z n (r • x) = f r • mapRingHom f a z n x := by
  let _ : Algebra R (BMWAlgebraB S (Units.map (f : R →* S) a) (Units.map (f : R →* S) z) n) :=
    Algebra.compHom _ f
  exact map_smul (lift a z (fun i => g _ _ i) (fun i => e _ _ i) _ _ _ _ _ _ _ _ _ :
    BMWAlgebraB R a z n →ₐ[R]
      BMWAlgebraB S (Units.map (f : R →* S) a) (Units.map (f : R →* S) z) n) r x

/-- The induced map sends a scalar to its image under the homomorphism of the base rings. -/
theorem mapRingHom_algebraMap (r : R) :
    mapRingHom f a z n (algebraMap R _ r) = algebraMap S _ (f r) := by
  rw [Algebra.algebraMap_eq_smul_one, mapRingHom_smul, map_one, ← Algebra.algebraMap_eq_smul_one]

/-- The maps induced by a ring homomorphism of the base rings commute with the tower. -/
theorem mapRingHom_incl {m : ℕ} (h : m ≤ n) (x : BMWAlgebraB R a z m) :
    mapRingHom f a z n (incl a z h x) = incl _ _ h (mapRingHom f a z m x) := by
  induction x using BMWAlgebraB.induction with
  | algebraMap r => simp [mapRingHom_algebraMap]
  | g i => simp [incl_g]
  | g_inv i => simp [incl_g_inv]
  | e i => simp [incl_e]
  | add x y hx hy => simp [hx, hy]
  | mul x y hx hy => simp [hx, hy]

end Map

section Pullback

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] (f : R →+* S) (a z : Rˣ)
  {M : Type w} [CommRing M] [Algebra S M] [Algebra R M]

/-- A Markov family over `S` pulls back along a ring homomorphism `f : R →+* S` to a Markov family
over `R` with the same values, when `R` acts on the values through `f`. -/
theorem IsMarkovFamily.exists_of_ringHom (hsm : ∀ (r : R) (m : M), r • m = f r • m)
    {τ' : ∀ n, BMWAlgebraB S (Units.map (f : R →* S) a) (Units.map (f : R →* S) z) n →ₗ[S] M}
    (h : IsMarkovFamily _ _ τ') :
    ∃ τ : ∀ n, BMWAlgebraB R a z n →ₗ[R] M, IsMarkovFamily a z τ := by
  refine ⟨fun n =>
    { toFun := fun x => τ' n (mapRingHom f a z n x)
      map_add' := fun x y => by simp
      map_smul' := fun r x => by simp [mapRingHom_smul, hsm] }, ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa using h.one
  · intro n x
    simpa [mapRingHom_incl] using h.tower n _
  · intro n x y
    simpa using h.comm n _ _
  · intro n x
    have := h.mul_g n (mapRingHom f a z (n + 1) x)
    simpa [mapRingHom_incl, hsm, map_delta] using this
  · intro n x
    have := h.mul_g_inv n (mapRingHom f a z (n + 1) x)
    simpa [mapRingHom_incl, hsm, map_delta] using this
  · intro n x
    have := h.mul_e n (mapRingHom f a z (n + 1) x)
    simpa [mapRingHom_incl, hsm, map_delta] using this

end Pullback

section Pi

variable {ι : Type*} {F : Type v} [CommRing F] (a z : ι → Fˣ)

/-- Markov families over a ring `F`, one for each parameter in a family, assemble to a Markov
family over the product ring, for the units whose components are the given parameters. -/
theorem IsMarkovFamily.exists_pi
    (h : ∀ m, ∃ τ : ∀ n, BMWAlgebraB F (a m) (z m) n →ₗ[F] F, IsMarkovFamily (a m) (z m) τ) :
    ∃ τ : ∀ n, BMWAlgebraB (ι → F) (MulEquiv.piUnits.symm a) (MulEquiv.piUnits.symm z) n →ₗ[ι → F]
      (ι → F), IsMarkovFamily _ _ τ := by
  set aP : (ι → F)ˣ := MulEquiv.piUnits.symm a with haP
  set zP : (ι → F)ˣ := MulEquiv.piUnits.symm z with hzP
  let ev : ∀ m : ι, (ι → F) →+* F := fun m => Pi.evalRingHom (fun _ => F) m
  have ha : ∀ m, Units.map (ev m : (ι → F) →* F) aP = a m := fun m => by ext; rfl
  have hz : ∀ m, Units.map (ev m : (ι → F) →* F) zP = z m := fun m => by ext; rfl
  have h' : ∀ m, ∃ τ : ∀ n, BMWAlgebraB F (Units.map (ev m : (ι → F) →* F) aP)
      (Units.map (ev m : (ι → F) →* F) zP) n →ₗ[F] F, IsMarkovFamily _ _ τ := fun m => by
    rw [ha, hz]; exact h m
  choose τ hτ using h'
  refine ⟨fun n =>
    { toFun := fun x m => τ m n (mapRingHom (ev m) aP zP n x)
      map_add' := fun x y => by funext m; simp
      map_smul' := fun r x => by funext m; simp [mapRingHom_smul, ev] }, ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · funext m
    simpa using (hτ m).one
  · intro n x
    funext m
    simpa [mapRingHom_incl] using (hτ m).tower n _
  · intro n x y
    funext m
    simpa using (hτ m).comm n _ _
  · intro n x
    funext m
    have := (hτ m).mul_g n (mapRingHom (ev m) aP zP (n + 1) x)
    rw [← map_delta] at this
    simpa [mapRingHom_incl, ev] using this
  · intro n x
    funext m
    have := (hτ m).mul_g_inv n (mapRingHom (ev m) aP zP (n + 1) x)
    rw [← map_delta] at this
    simpa [mapRingHom_incl, ev] using this
  · intro n x
    funext m
    have := (hτ m).mul_e n (mapRingHom (ev m) aP zP (n + 1) x)
    rw [← map_delta] at this
    simpa [mapRingHom_incl, ev] using this

end Pi

section BaseChange

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S] (a z : Rˣ) (n : ℕ)

/-- The comparison map from the Birman–Murakami–Wenzl algebra over an `R`-algebra `S` to the
base change of the algebra over `R`; it sends each generator `x` to `1 ⊗ x`. -/
noncomputable def toBaseChange :
    BMWAlgebraB S (Units.map (algebraMap R S : R →* S) a) (Units.map (algebraMap R S : R →* S) z) n
      →ₐ[S] S ⊗[R] BMWAlgebraB R a z n :=
  lift _ _
    (fun i => Units.map
      ((Algebra.TensorProduct.includeRight : BMWAlgebraB R a z n →ₐ[R] S ⊗[R] BMWAlgebraB R a z n) :
        BMWAlgebraB R a z n →* S ⊗[R] BMWAlgebraB R a z n) (g a z i))
    (fun i => (1 : S) ⊗ₜ[R] e a z i)
    (fun i => by
      have := congrArg (Algebra.TensorProduct.includeRight :
        BMWAlgebraB R a z n →ₐ[R] S ⊗[R] BMWAlgebraB R a z n) (skein a z i)
      simpa [map_add, map_smul, algebraMap_smul, Algebra.TensorProduct.one_def] using this)
    (fun i j hij => by
      have := congrArg (Algebra.TensorProduct.includeRight :
        BMWAlgebraB R a z n →ₐ[R] S ⊗[R] BMWAlgebraB R a z n) (g_braid a z i j hij)
      simpa [map_mul] using this)
    (fun i j hij => by
      have := congrArg (Algebra.TensorProduct.includeRight :
        BMWAlgebraB R a z n →ₐ[R] S ⊗[R] BMWAlgebraB R a z n) (g_comm a z i j hij)
      simpa [map_mul] using this)
    (fun i j hij => by
      have := congrArg (Algebra.TensorProduct.includeRight :
        BMWAlgebraB R a z n →ₐ[R] S ⊗[R] BMWAlgebraB R a z n) (e_e_e a z i j hij)
      simpa [map_mul] using this)
    (fun i j hij => by
      have := congrArg (Algebra.TensorProduct.includeRight :
        BMWAlgebraB R a z n →ₐ[R] S ⊗[R] BMWAlgebraB R a z n) (g_g_e a z i j hij)
      simpa [map_mul] using this)
    (fun i j hij => by
      have := congrArg (Algebra.TensorProduct.includeRight :
        BMWAlgebraB R a z n →ₐ[R] S ⊗[R] BMWAlgebraB R a z n) (e_g_g a z i j hij)
      simpa [map_mul] using this)
    (fun i => by
      have := congrArg (Algebra.TensorProduct.includeRight :
        BMWAlgebraB R a z n →ₐ[R] S ⊗[R] BMWAlgebraB R a z n) (g_mul_e a z i)
      simpa [map_mul, map_smul, algebraMap_smul] using this)
    (fun i => by
      have := congrArg (Algebra.TensorProduct.includeRight :
        BMWAlgebraB R a z n →ₐ[R] S ⊗[R] BMWAlgebraB R a z n) (e_mul_g a z i)
      simpa [map_mul, map_smul, algebraMap_smul] using this)
    (fun i j hij => by
      have := congrArg (Algebra.TensorProduct.includeRight :
        BMWAlgebraB R a z n →ₐ[R] S ⊗[R] BMWAlgebraB R a z n) (e_g_e a z i j hij)
      simpa [map_mul, map_smul, algebraMap_smul] using this)

/-- The comparison map sends a crossing generator `g i` to `1 ⊗ g i`. -/
@[simp]
theorem toBaseChange_g (i : Fin (n - 1)) :
    toBaseChange (S := S) a z n
      (g (Units.map (algebraMap R S : R →* S) a) (Units.map (algebraMap R S : R →* S) z) i :
        BMWAlgebraB S _ _ n) = (1 : S) ⊗ₜ[R] (g a z i : BMWAlgebraB R a z n) :=
  lift_g ..

/-- The comparison map sends the inverse of a crossing generator `g i` to `1 ⊗ (g i)⁻¹`. -/
@[simp]
theorem toBaseChange_g_inv (i : Fin (n - 1)) :
    toBaseChange (S := S) a z n
      (((g (Units.map (algebraMap R S : R →* S) a) (Units.map (algebraMap R S : R →* S) z) i)⁻¹ :
        (BMWAlgebraB S _ _ n)ˣ) : BMWAlgebraB S _ _ n) =
      (1 : S) ⊗ₜ[R] (((g a z i)⁻¹ : (BMWAlgebraB R a z n)ˣ) : BMWAlgebraB R a z n) :=
  lift_g_inv ..

/-- The comparison map sends a cup–cap generator `e i` to `1 ⊗ e i`. -/
@[simp]
theorem toBaseChange_e (i : Fin (n - 1)) :
    toBaseChange (S := S) a z n
      (e (Units.map (algebraMap R S : R →* S) a) (Units.map (algebraMap R S : R →* S) z) i) =
      (1 : S) ⊗ₜ[R] e a z i :=
  lift_e ..

/-- The comparison maps to the base change commute with the tower. -/
theorem toBaseChange_incl {m : ℕ} (h : m ≤ n)
    (x : BMWAlgebraB S (Units.map (algebraMap R S : R →* S) a)
      (Units.map (algebraMap R S : R →* S) z) m) :
    toBaseChange a z n (incl _ _ h x) =
      Algebra.TensorProduct.map (AlgHom.id S S) (incl a z h) (toBaseChange a z m x) := by
  induction x using BMWAlgebraB.induction with
  | algebraMap r => simp
  | g i => simp [incl_g]
  | g_inv i => simp [incl_g_inv]
  | e i => simp [incl_e]
  | add x y hx hy => simp [hx, hy]
  | mul x y hx hy => simp [hx, hy]

variable {a z}

/-- A Markov family over `R` with values in an algebra `M` over an `R`-algebra `S` extends to a
Markov family over `S` with values in `M`, for the images of the parameters. -/
theorem IsMarkovFamily.exists_baseChange {M : Type w} [CommRing M] [Algebra S M] [Algebra R M]
    [IsScalarTower R S M] {τ : ∀ n, BMWAlgebraB R a z n →ₗ[R] M} (h : IsMarkovFamily a z τ) :
    ∃ τ' : ∀ n, BMWAlgebraB S (Units.map (algebraMap R S : R →* S) a)
      (Units.map (algebraMap R S : R →* S) z) n →ₗ[S] M, IsMarkovFamily _ _ τ' := by
  let ℓ : ∀ n, S ⊗[R] BMWAlgebraB R a z n →ₗ[S] M := fun n => (τ n).liftBaseChange S
  have hℓ : ∀ n (s : S) (x : BMWAlgebraB R a z n), ℓ n (s ⊗ₜ[R] x) = s • τ n x := fun n s x =>
    LinearMap.liftBaseChange_tmul _ _ _ _
  have hcomm : ∀ n (X Y : S ⊗[R] BMWAlgebraB R a z n), ℓ n (X * Y) = ℓ n (Y * X) := by
    intro n X Y
    induction X using TensorProduct.induction_on with
    | zero => simp
    | add X₁ X₂ h₁ h₂ => simp [add_mul, mul_add, h₁, h₂]
    | tmul s x =>
      induction Y using TensorProduct.induction_on with
      | zero => simp
      | add Y₁ Y₂ h₁ h₂ => simp [add_mul, mul_add, h₁, h₂]
      | tmul t y =>
        simp only [Algebra.TensorProduct.tmul_mul_tmul, hℓ]
        rw [h.comm n x y, mul_comm s t]
  have hincl : ∀ n (X : S ⊗[R] BMWAlgebraB R a z n),
      ℓ (n + 1) (Algebra.TensorProduct.map (AlgHom.id S S) (incl a z (Nat.le_succ n)) X) =
        ℓ n X := by
    intro n X
    induction X using TensorProduct.induction_on with
    | zero => simp
    | add X₁ X₂ h₁ h₂ => simp [h₁, h₂]
    | tmul s x => simp [hℓ, h.tower]
  have hmul : ∀ n (c : R) (w : BMWAlgebraB R a z (n + 2))
      (_ : ∀ x : BMWAlgebraB R a z (n + 1),
        delta a z • τ (n + 2) (incl a z (Nat.le_succ (n + 1)) x * w) = c • τ (n + 1) x)
      (X : S ⊗[R] BMWAlgebraB R a z (n + 1)),
      algebraMap R S (delta a z) • ℓ (n + 2)
        (Algebra.TensorProduct.map (AlgHom.id S S) (incl a z (Nat.le_succ (n + 1))) X *
          (1 : S) ⊗ₜ[R] w) = algebraMap R S c • ℓ (n + 1) X := by
    intro n c w hw X
    induction X using TensorProduct.induction_on with
    | zero => simp
    | add X₁ X₂ h₁ h₂ => simp only [map_add, add_mul, smul_add, h₁, h₂]
    | tmul s x =>
      simp only [Algebra.TensorProduct.map_tmul, AlgHom.coe_id, id_eq,
        Algebra.TensorProduct.tmul_mul_tmul, mul_one, hℓ]
      rw [smul_comm, algebraMap_smul, hw x, smul_comm, algebraMap_smul]
  refine ⟨fun n => ℓ n ∘ₗ (toBaseChange a z n).toLinearMap, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · simp [Algebra.TensorProduct.one_def, hℓ, h.one]
  · intro n x
    simp [toBaseChange_incl, hincl]
  · intro n x y
    simp [hcomm n (toBaseChange a z n x)]
  · intro n x
    have := hmul n (a : R) _ (h.mul_g n) (toBaseChange a z (n + 1) x)
    simpa [toBaseChange_incl, ← map_delta] using this
  · intro n x
    have := hmul n ((a⁻¹ : Rˣ) : R) _ (h.mul_g_inv n) (toBaseChange a z (n + 1) x)
    simpa [toBaseChange_incl, ← map_delta] using this
  · intro n x
    have := hmul n 1 _ (fun x => by rw [one_smul]; exact h.mul_e n x)
      (toBaseChange a z (n + 1) x)
    simpa [toBaseChange_incl, ← map_delta] using this

end BaseChange

end BMWAlgebraB
