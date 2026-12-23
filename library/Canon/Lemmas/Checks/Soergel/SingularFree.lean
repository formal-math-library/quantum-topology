import Canon.Lemmas.Checks.UniversalFactorization
import Canon.Lemmas.Soergel.Singular.Base.UnitModel
import Canon.Lemmas.Soergel.Singular.PolynomialAction

/-!
# The complexes of coloured braids are free over their right rings

The bimodule of a crossing is, over the ring of its right alphabets, the ring in which a monic
polynomial splits universally into two factors of given degrees, and this ring is itself of the
same kind over the right ring of the crossing.  Universal factorisation rings are free, so the
complex of a letter is free over its right ring, and so are the complexes of all coloured braid
words.  Tensoring with them over the middle ring is exact, so that the tensor product
`Soergel.GradedBimoduleComplex.tensor` is also the derived one.

## Main results

* `Checks.SingularFree.rightFree_braidComplex`.
* `Checks.SingularFree.RightFree.injective_tensorMap`.
-/

open Polynomial Soergel Soergel.Singular Checks.UniversalFactorization UniversalFactorizationRing

noncomputable section

namespace Checks.SingularFree

variable (k : Type) [CommRing k]

/-- A monic polynomial of a given degree from its coefficients. -/
def monicEq {R : Type*} [CommRing R] {n : ℕ} {F : R[X]} (h : HasTop n F) : MonicDegreeEq R n :=
  ⟨F, h.2, fun _ hi => coeff_eq_zero_of_natDegree_lt (h.1.trans_lt hi)⟩

section Blocks

variable {i c n : ℕ} (τ : Type)

/-- The first block polynomial. -/
abbrev firstBlock (i c : ℕ) (τ : Type) : (MvPolynomial (Fin i ⊕ Fin c ⊕ τ) k)[X] :=
  monicOf fun r => MvPolynomial.X (.inl r)

/-- The second block polynomial. -/
abbrev secondBlock (i c : ℕ) (τ : Type) : (MvPolynomial (Fin i ⊕ Fin c ⊕ τ) k)[X] :=
  monicOf fun r => MvPolynomial.X (.inr (.inl r))

/-- The ring of the union of two blocks in that of the two blocks. -/
def joinBlocks (i c n : ℕ) (τ : Type) :
    MvPolynomial (Fin n ⊕ τ) k →ₐ[k] MvPolynomial (Fin i ⊕ Fin c ⊕ τ) k :=
  MvPolynomial.aeval (Sum.elim (fun r => (firstBlock k i c τ * secondBlock k i c τ).coeff r)
    fun t => MvPolynomial.X (.inr (.inr t)))

/-- The coefficients of a monic polynomial of known degree determine it. -/
theorem monicOf_coeff_monicDegreeEq {R : Type*} [CommRing R] {m : ℕ} (F : MonicDegreeEq R m) :
    monicOf (fun r : Fin m => F.1.coeff r) = F.1 :=
  monicOf_coeff ⟨natDegree_le_iff_coeff_eq_zero.mpr fun t ht => F.2.2 t ht, F.2.1⟩

/-- The ring of two blocks is free over that of their union. -/
theorem free_joinBlocks (hn : n = i + c) :
    letI := (joinBlocks k i c n τ).toRingHom.toAlgebra
    Module.Free (MvPolynomial (Fin n ⊕ τ) k) (MvPolynomial (Fin i ⊕ Fin c ⊕ τ) k) := by
  let p : MonicDegreeEq (MvPolynomial (Fin n ⊕ τ) k) n :=
    monicEq (hasTop_monicOf fun r => MvPolynomial.X (.inl r))
  have hj : ∀ x, joinBlocks k i c n τ (MvPolynomial.X x) =
      Sum.elim (fun r : Fin n => (firstBlock k i c τ * secondBlock k i c τ).coeff r)
        (fun t => MvPolynomial.X (.inr (.inr t))) x := fun x => MvPolynomial.aeval_X _ x
  have hp : firstBlock k i c τ * secondBlock k i c τ =
      p.1.map (joinBlocks k i c n τ).toRingHom := by
    change _ = (monicOf _).map _
    rw [map_monicOf]
    refine (monicOf_coeff (hn ▸ (hasTop_monicOf _).mul (hasTop_monicOf _))).symm.trans ?_
    congr 1
    funext r
    exact (hj (.inl r)).symm
  let U := UniversalFactorizationRing i c hn p
  let φ : MvPolynomial (Fin i ⊕ Fin c ⊕ τ) k →+* U :=
    MvPolynomial.eval₂Hom ((algebraMap (MvPolynomial (Fin n ⊕ τ) k) U).comp MvPolynomial.C)
      (Sum.elim (fun r => (factor₁ i c hn p).1.coeff r)
        (Sum.elim (fun r => (factor₂ i c hn p).1.coeff r)
          fun t => algebraMap (MvPolynomial (Fin n ⊕ τ) k) U (MvPolynomial.X (.inr t))))
  have h₁ : (firstBlock k i c τ).map φ = (factor₁ i c hn p).1 := by
    rw [map_monicOf, ← monicOf_coeff_monicDegreeEq (factor₁ i c hn p)]
    simp [φ]
  have h₂ : (secondBlock k i c τ).map φ = (factor₂ i c hn p).1 := by
    rw [map_monicOf, ← monicOf_coeff_monicDegreeEq (factor₂ i c hn p)]
    simp [φ]
  let F : MonicDegreeEq (MvPolynomial (Fin i ⊕ Fin c ⊕ τ) k) i :=
    monicEq (F := firstBlock k i c τ) (hasTop_monicOf _)
  let G : MonicDegreeEq (MvPolynomial (Fin i ⊕ Fin c ⊕ τ) k) c :=
    monicEq (F := secondBlock k i c τ) (hasTop_monicOf _)
  have hφ : φ.comp (joinBlocks k i c n τ).toRingHom = algebraMap _ U := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) fun x => ?_
    · change φ (joinBlocks k i c n τ (algebraMap k _ r)) = _
      rw [AlgHom.commutes]
      exact MvPolynomial.eval₂Hom_C _ _ r
    · refine (congrArg φ (hj x)).trans ?_
      rcases x with r | t
      · rw [Sum.elim_inl, ← coeff_map, Polynomial.map_mul, h₁, h₂, factor₁_mul_factor₂,
          UniversalFactorizationRing.monicDegreeEq_coe, coeff_map]
        exact congrArg _ (coeff_monicOf_fin _ r)
      · exact MvPolynomial.eval₂Hom_X' _ _ _
  refine free_of_factorization (hn := hn) (p := p) (joinBlocks k i c n τ).toRingHom F G hp ?_ φ hφ
    h₁ h₂
  refine fun S hS hF hG => eq_top_iff.mpr fun u _ => ?_
  induction u using MvPolynomial.induction_on with
  | C r =>
    have := hS (algebraMap k _ r)
    change joinBlocks k i c n τ (algebraMap k _ r) ∈ S at this
    rwa [AlgHom.commutes] at this
  | add u v hu hv => exact add_mem (hu trivial) (hv trivial)
  | mul_X u x hu =>
    refine mul_mem (hu trivial) ?_
    rcases x with r | r | t
    · exact coeff_monicOf_fin (fun r : Fin i => (MvPolynomial.X (.inl r) :
        MvPolynomial (Fin i ⊕ Fin c ⊕ τ) k)) r ▸ hF r
    · exact coeff_monicOf_fin (fun r : Fin c => (MvPolynomial.X (.inr (.inl r)) :
        MvPolynomial (Fin i ⊕ Fin c ⊕ τ) k)) r ▸ hG r
    · have h := hS (MvPolynomial.X (.inr t))
      change joinBlocks k i c n τ (MvPolynomial.X (.inr t)) ∈ S at h
      rwa [hj] at h

end Blocks

section Square

variable {a b i : ℕ}

/-- The ring of the three right alphabets in the bimodule of a crossing. -/
def rightAlphabets (a b i : ℕ) :
    MvPolynomial (Fin i ⊕ Fin (b - i) ⊕ Fin a) k →ₐ[k] SquareRing k a b i :=
  MvPolynomial.aeval fun x => Ideal.Quotient.mk _ (MvPolynomial.X
    (Sum.elim .common (Sum.elim .rightFirst .rightSecond) x))

/-- The bimodule of a crossing is free over the ring of its right alphabets. -/
theorem free_rightAlphabets (ha : i ≤ a) (hb : i ≤ b) :
    letI := (rightAlphabets k a b i).toRingHom.toAlgebra
    Module.Free (MvPolynomial (Fin i ⊕ Fin (b - i) ⊕ Fin a) k) (SquareRing k a b i) := by
  have hj : ∀ x, rightAlphabets k a b i (MvPolynomial.X x) = Ideal.Quotient.mk _ (MvPolynomial.X
      (Sum.elim .common (Sum.elim .rightFirst .rightSecond) x)) := fun x =>
    MvPolynomial.aeval_X _ x
  let c : Fin (b - i) → MvPolynomial (Fin i ⊕ Fin (b - i) ⊕ Fin a) k := fun r =>
    MvPolynomial.X (.inr (.inl r))
  let d : Fin a → MvPolynomial (Fin i ⊕ Fin (b - i) ⊕ Fin a) k := fun r =>
    MvPolynomial.X (.inr (.inr r))
  let p : MonicDegreeEq (MvPolynomial (Fin i ⊕ Fin (b - i) ⊕ Fin a) k) (b - i + a) :=
    monicEq (F := monicOf c * monicOf d) ((hasTop_monicOf _).mul (hasTop_monicOf _))
  have hn : b - i + a = a - i + b := by omega
  let F : MonicDegreeEq (SquareRing k a b i) (a - i) :=
    monicEq (hasTop_squarePoly k .leftFirst)
  let G : MonicDegreeEq (SquareRing k a b i) b :=
    monicEq (hasTop_squarePoly k .leftSecond)
  have hp : F.1 * G.1 = p.1.map (rightAlphabets k a b i).toRingHom := by
    refine (squarePoly_relation k a b i).trans ?_
    change _ = (monicOf c * monicOf d).map _
    rw [Polynomial.map_mul, map_monicOf, map_monicOf]
    exact congrArg₂ (· * ·) (congrArg monicOf (funext fun r => (hj (.inr (.inl r))).symm))
      (congrArg monicOf (funext fun r => (hj (.inr (.inr r))).symm))
  let U := UniversalFactorizationRing (a - i) b hn p
  let φ₀ : MvPolynomial (SquareGen a b i) k →+* U :=
    MvPolynomial.eval₂Hom ((algebraMap (MvPolynomial (Fin i ⊕ Fin (b - i) ⊕ Fin a) k) U).comp
      MvPolynomial.C) fun
        | .common r => algebraMap (MvPolynomial (Fin i ⊕ Fin (b - i) ⊕ Fin a) k) U
            (MvPolynomial.X (.inl r))
        | .leftFirst r => (factor₁ (a - i) b hn p).1.coeff r
        | .leftSecond r => (factor₂ (a - i) b hn p).1.coeff r
        | .rightFirst r => algebraMap (MvPolynomial (Fin i ⊕ Fin (b - i) ⊕ Fin a) k) U (c r)
        | .rightSecond r => algebraMap (MvPolynomial (Fin i ⊕ Fin (b - i) ⊕ Fin a) k) U (d r)
  have hφ₀ : ∀ (f : SquareGen a b i → U) (x : SquareGen a b i), MvPolynomial.eval₂Hom
      ((algebraMap (MvPolynomial (Fin i ⊕ Fin (b - i) ⊕ Fin a) k) U).comp MvPolynomial.C) f
        (MvPolynomial.X x) = f x := fun f x => MvPolynomial.eval₂Hom_X' _ _ x
  have h₁ : (freePoly k a b i .leftFirst).map φ₀ = (factor₁ (a - i) b hn p).1 := by
    rw [freePoly, map_monicOf, ← monicOf_coeff_monicDegreeEq (factor₁ (a - i) b hn p)]
    exact congrArg monicOf (funext fun r => hφ₀ _ (.leftFirst r))
  have h₂ : (freePoly k a b i .leftSecond).map φ₀ = (factor₂ (a - i) b hn p).1 := by
    rw [freePoly, map_monicOf, ← monicOf_coeff_monicDegreeEq (factor₂ (a - i) b hn p)]
    exact congrArg monicOf (funext fun r => hφ₀ _ (.leftSecond r))
  have h₃ : (freePoly k a b i .rightFirst).map φ₀ * (freePoly k a b i .rightSecond).map φ₀ =
      p.1.map (algebraMap (MvPolynomial (Fin i ⊕ Fin (b - i) ⊕ Fin a) k) U) := by
    change _ = (monicOf c * monicOf d).map _
    rw [freePoly, freePoly, map_monicOf, map_monicOf, Polynomial.map_mul, map_monicOf, map_monicOf]
    exact congrArg₂ (· * ·) (congrArg monicOf (funext fun r => hφ₀ _ (.rightFirst r)))
      (congrArg monicOf (funext fun r => hφ₀ _ (.rightSecond r)))
  have hle : ∀ f ∈ squareIdeal k a b i, φ₀ f = 0 := by
    change squareIdeal k a b i ≤ RingHom.ker φ₀
    rw [squareIdeal, Ideal.span_le]
    rintro _ ⟨t, rfl⟩
    change φ₀ ((squareRelation k a b i).coeff t) = 0
    rw [← coeff_map, squareRelation, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_mul,
      h₁, h₂, h₃, factor₁_mul_factor₂, UniversalFactorizationRing.monicDegreeEq_coe, sub_self,
      coeff_zero]
  let φ : SquareRing k a b i →+* U := Ideal.Quotient.lift _ φ₀ hle
  have hφ : φ.comp (rightAlphabets k a b i).toRingHom = algebraMap _ U := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) fun x => ?_
    · change φ (rightAlphabets k a b i (algebraMap k _ r)) = _
      rw [AlgHom.commutes]
      exact MvPolynomial.eval₂Hom_C _ _ r
    · refine (congrArg φ (hj x)).trans ?_
      rcases x with r | r | r
      · exact hφ₀ _ (.common r)
      · exact hφ₀ _ (.rightFirst r)
      · exact hφ₀ _ (.rightSecond r)
  refine free_of_factorization (hn := hn) (p := p) (rightAlphabets k a b i).toRingHom F G hp ?_ φ hφ
    ?_ ?_
  · refine fun S hS hF hG => eq_top_iff.mpr fun u _ => ?_
    obtain ⟨u, rfl⟩ := Ideal.Quotient.mk_surjective u
    have hX : ∀ x, rightAlphabets k a b i (MvPolynomial.X x) ∈ S := fun x => hS _
    simp only [hj] at hX
    induction u using MvPolynomial.induction_on with
    | C r =>
      have h := hS (algebraMap k _ r)
      change rightAlphabets k a b i (algebraMap k _ r) ∈ S at h
      rwa [AlgHom.commutes] at h
    | add u v hu hv =>
      rw [map_add]
      exact add_mem (hu trivial) (hv trivial)
    | mul_X u x hu =>
      rw [map_mul]
      refine mul_mem (hu trivial) ?_
      rcases x with r | r | r | r | r
      · exact hX (.inl r)
      · exact coeff_squarePoly k a b i (g := .leftFirst) r ▸ hF r
      · exact coeff_squarePoly k a b i (g := .leftSecond) r ▸ hG r
      · exact hX (.inr (.inl r))
      · exact hX (.inr (.inr r))
  · change (squarePoly k a b i .leftFirst).map φ = _
    rw [← map_mk_freePoly, Polynomial.map_map, Ideal.Quotient.lift_comp_mk, h₁]
  · change (squarePoly k a b i .leftSecond).map φ = _
    rw [← map_mk_freePoly, Polynomial.map_map, Ideal.Quotient.lift_comp_mk, h₂]

/-- The map of the right ring into the bimodule passes through the ring of the right alphabets. -/
theorem rightAlphabets_joinBlocks (x : Fin b ⊕ Fin a) :
    rightAlphabets k a b i (joinBlocks k i (b - i) b (Fin a) (MvPolynomial.X x)) =
      rightValue k a b i x := by
  have hj : ∀ x, rightAlphabets k a b i (MvPolynomial.X x) = Ideal.Quotient.mk _ (MvPolynomial.X
      (Sum.elim .common (Sum.elim .rightFirst .rightSecond) x)) := fun x =>
    MvPolynomial.aeval_X _ x
  have hmap : (firstBlock k i (b - i) (Fin a) * secondBlock k i (b - i) (Fin a)).map
      (rightAlphabets k a b i).toRingHom =
        squarePoly k a b i .common * squarePoly k a b i .rightFirst := by
    rw [Polynomial.map_mul, map_monicOf, map_monicOf]
    exact congrArg₂ (· * ·) (congrArg monicOf (funext fun r => hj (.inl r)))
      (congrArg monicOf (funext fun r => hj (.inr (.inl r))))
  refine (congrArg _ (MvPolynomial.aeval_X _ x)).trans ?_
  rcases x with r | r
  · exact (coeff_map (rightAlphabets k a b i).toRingHom r).symm.trans
      (congrArg (fun F => F.coeff (r : ℕ)) hmap)
  · exact (hj (.inr (.inr r))).trans (coeff_squarePoly k a b i (g := .rightSecond) r).symm

/-- The bimodule of a crossing is free over its right ring. -/
theorem exists_equiv_squareRing (ha : i ≤ a) (hb : i ≤ b) :
    ∃ (B : Type) (e : SquareRing k a b i ≃ₗ[k] (B →₀ MvPolynomial (Fin b ⊕ Fin a) k)),
      ∀ x m, e (rightValue k a b i x * m) = (MvPolynomial.X x : MvPolynomial _ k) • e m := by
  let := (joinBlocks k i (b - i) b (Fin a)).toRingHom.toAlgebra
  let := (rightAlphabets k a b i).toRingHom.toAlgebra
  let := ((rightAlphabets k a b i).comp (joinBlocks k i (b - i) b (Fin a))).toRingHom.toAlgebra
  have : IsScalarTower (MvPolynomial (Fin b ⊕ Fin a) k)
      (MvPolynomial (Fin i ⊕ Fin (b - i) ⊕ Fin a) k) (SquareRing k a b i) := .of_algebraMap_eq' rfl
  have := free_joinBlocks k (Fin a) (Nat.add_sub_of_le hb).symm
  have := free_rightAlphabets k ha hb
  have hfree : Module.Free (MvPolynomial (Fin b ⊕ Fin a) k) (SquareRing k a b i) :=
    .trans (S := MvPolynomial (Fin i ⊕ Fin (b - i) ⊕ Fin a) k)
  have : IsScalarTower k (MvPolynomial (Fin b ⊕ Fin a) k) (SquareRing k a b i) :=
    .of_algebraMap_eq fun c =>
      (((rightAlphabets k a b i).comp (joinBlocks k i (b - i) b (Fin a))).commutes c).symm
  refine ⟨_, (Module.Free.chooseBasis (MvPolynomial (Fin b ⊕ Fin a) k)
    (SquareRing k a b i)).repr.restrictScalars k, fun x m => ?_⟩
  rw [← rightAlphabets_joinBlocks]
  exact (Module.Free.chooseBasis (MvPolynomial (Fin b ⊕ Fin a) k)
    (SquareRing k a b i)).repr.map_smul (MvPolynomial.X x) m

end Square

section RightFree

variable {k} {ι κ μ : Type} {wl : ι → ℤ} {wr : κ → ℤ} {ws : μ → ℤ}

/-- The complex is, as a module over its right ring, a direct sum of copies of this ring. -/
def RightFree (M : GradedBimoduleComplex k wl wr) : Prop :=
  ∃ (B : Type) (e : M.carrier ≃ₗ[k] (B →₀ MvPolynomial κ k)),
    ∀ j m, e (M.xr j m) = (MvPolynomial.X j : MvPolynomial κ k) • e m

/-- The module of a crossing is free over its right ring. -/
theorem exists_equiv_crossingModule (k : Type) [CommRing k] (a b : ℕ) :
    ∃ (B : Type) (e : CrossingModule k a b ≃ₗ[k] (B →₀ MvPolynomial (Fin b ⊕ Fin a) k)),
      ∀ x m, e (crossingMul k a b (fun i => rightValue k a b i x) m) =
        (MvPolynomial.X x : MvPolynomial _ k) • e m := by
  choose B e he using fun i : Fin (min a b + 1) =>
    exists_equiv_squareRing k (a := a) (b := b) (i := i) (by omega) (by omega)
  refine ⟨Σ i, B i, LinearEquiv.piCongrRight e ≪≫ₗ
    (Finsupp.sigmaFinsuppLEquivPiFinsupp k).symm, fun x m => Finsupp.ext fun c => ?_⟩
  exact DFunLike.congr_fun (he c.1 x (m c.1)) c.2

/-- A positive crossing is free over its right ring. -/
theorem rightFree_positiveCrossing (a b : ℕ) : RightFree (positiveCrossing k a b) :=
  exists_equiv_crossingModule k a b

/-- A negative crossing is free over its right ring. -/
theorem rightFree_negativeCrossing (a b : ℕ) : RightFree (negativeCrossing k a b) :=
  exists_equiv_crossingModule k a b

/-- Renaming the variables, the right ones by a bijection, keeps freeness. -/
theorem RightFree.comap {M : GradedBimoduleComplex k wl wr} (hM : RightFree M) {ι' κ' : Type}
    {wl' : ι' → ℤ} {wr' : κ' → ℤ} (f : ι' → ι) (g : κ' → κ) (hf : ∀ i, wl (f i) = wl' i)
    (hg : ∀ j, wr (g j) = wr' j) (hbij : Function.Bijective g) :
    RightFree (M.comap f g hf hg) := by
  obtain ⟨B, e, he⟩ := hM
  let g' := MvPolynomial.renameEquiv k (Equiv.ofBijective g hbij)
  refine ⟨B, e ≪≫ₗ Finsupp.mapRange.linearEquiv g'.symm.toLinearEquiv, fun j m =>
    Finsupp.ext fun c => ?_⟩
  have h := congrArg g'.symm (DFunLike.congr_fun (he (g j) m) c)
  have hX : g'.symm (MvPolynomial.X (g j)) = MvPolynomial.X j :=
    g'.symm_apply_eq.mpr (MvPolynomial.rename_X _ j).symm
  refine h.trans ?_
  change g'.symm (MvPolynomial.X (g j) * e m c) = MvPolynomial.X j * g'.symm (e m c)
  rw [map_mul, hX]

open TensorProduct in
/-- Adjoining further variables keeps freeness. -/
theorem RightFree.extendScalars {M : GradedBimoduleComplex k wl wr} (hM : RightFree M) :
    RightFree (M.extendScalars ws) := by
  classical
  obtain ⟨B, e, he⟩ := hM
  let E : M.carrier ⊗[k] MvPolynomial μ k ≃ₗ[k] (B →₀ MvPolynomial (κ ⊕ μ) k) :=
    TensorProduct.congr e (LinearEquiv.refl k _) ≪≫ₗ
      TensorProduct.finsuppLeft k k (MvPolynomial κ k) (MvPolynomial μ k) B ≪≫ₗ
      Finsupp.mapRange.linearEquiv (MvPolynomial.tensorEquivSum k κ μ k).toLinearEquiv
  have hE : ∀ (m : M.carrier) (p : MvPolynomial μ k) (c : B),
      E (m ⊗ₜ[k] p) c = MvPolynomial.tensorEquivSum k κ μ k (e m c ⊗ₜ[k] p) := fun m p c => by
    change MvPolynomial.tensorEquivSum k κ μ k
      (TensorProduct.finsuppLeft k k (MvPolynomial κ k) (MvPolynomial μ k) B (e m ⊗ₜ[k] p) c) = _
    rw [TensorProduct.finsuppLeft_apply_tmul_apply]
  suffices h : ∀ x t, E (GradedBimoduleComplex.extendedOp M M.xr x t) =
      (MvPolynomial.X x : MvPolynomial (κ ⊕ μ) k) • E t from ⟨B, E, h⟩
  intro x t
  induction t using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero, smul_zero]
  | add t u ht hu => rw [map_add, map_add, map_add, smul_add, ht, hu]
  | tmul m p =>
    refine Finsupp.ext fun c => ?_
    rcases x with j | s
    · rw [show GradedBimoduleComplex.extendedOp M M.xr (Sum.inl j) (m ⊗ₜ[k] p) =
        M.xr j m ⊗ₜ[k] p from TensorProduct.map_tmul _ _ _ _, Finsupp.smul_apply, hE, hE, he,
        Finsupp.smul_apply, smul_eq_mul, smul_eq_mul,
        ← MvPolynomial.tensorEquivSum_X_tmul_one (R := k) (S := k) (ι := μ) j, ← map_mul,
        Algebra.TensorProduct.tmul_mul_tmul, one_mul]
    · rw [show GradedBimoduleComplex.extendedOp M M.xr (Sum.inr s) (m ⊗ₜ[k] p) =
        m ⊗ₜ[k] (MvPolynomial.X s * p) from TensorProduct.map_tmul _ _ _ _, Finsupp.smul_apply, hE,
        hE, smul_eq_mul,
        ← MvPolynomial.tensorEquivSum_one_tmul_X (R := k) (S := k) (σ := κ) s, ← map_mul,
        Algebra.TensorProduct.tmul_mul_tmul, one_mul]

/-- The variables at the end of a letter are those of its two slots and the others. -/
theorem injective_rightStrandVar {n : ℕ} (μ : Fin n → ℕ) (j : Fin (n - 1)) :
    Function.Injective (rightStrandVar μ j) := by
  have hs : ∀ x, Sum.elim (Sum.elim (fun _ => lo n j) fun _ => hi n j)
      (fun y : OtherVar μ j => y.1.1) (rightStrandVar μ j x) = x.1 := fun x => by
    unfold rightStrandVar
    split_ifs with h h'
    exacts [h.symm, h'.symm, rfl]
  have hr : ∀ x, Sum.elim (Sum.elim Fin.val Fin.val) (fun y : OtherVar μ j => (y.1.2 : ℕ))
      (rightStrandVar μ j x) = x.2 := fun x => by
    unfold rightStrandVar
    split_ifs <;> rfl
  rintro ⟨s, r⟩ ⟨s', r'⟩ h
  obtain rfl : s = s' := (hs _).symm.trans ((congrArg _ h).trans (hs _))
  exact congrArg (Sigma.mk s) (Fin.ext ((hr ⟨s, r⟩).symm.trans ((congrArg _ h).trans (hr ⟨s, r'⟩))))

/-- The complex of a letter is free over its right ring. -/
theorem rightFree_letterComplex {n : ℕ} (μ : Fin n → ℕ) (j : Fin (n - 1)) (e : Bool) :
    RightFree (letterComplex μ j k e) := by
  refine (RightFree.extendScalars ?_).comap _ _ _ _
    ⟨injective_rightStrandVar μ j, surjective_rightStrandVar μ j⟩
  split_ifs
  · exact rightFree_positiveCrossing _ _
  · exact rightFree_negativeCrossing _ _

open GradedBimoduleComplex in
/-- The tensor product with a complex that is free over the middle ring is a direct sum of copies
of the other factor. -/
theorem exists_tensor_equiv {M : GradedBimoduleComplex k wl wr} {B : Type}
    (e : M.carrier ≃ₗ[k] (B →₀ MvPolynomial κ k))
    (he : ∀ j m, e (M.xr j m) = (MvPolynomial.X j : MvPolynomial κ k) • e m)
    (N : GradedBimoduleComplex k wr ws) :
    ∃ E : (M.tensor N).carrier ≃ₗ[k] (B →₀ N.carrier),
      ∀ m n b, E (tmul M N m n) b = N.leftAct (e m b) n := by
  have hact : ∀ p m, e (M.rightAct p m) = p • e m := fun p => by
    induction p using MvPolynomial.induction_on with
    | C c =>
      intro m
      rw [rightAct, varAct_C, map_smul]
      exact Finsupp.ext fun b => MvPolynomial.C_mul'.symm
    | add p q hp hq =>
      exact fun m => by rw [map_add, LinearMap.add_apply, map_add, hp, hq, add_smul]
    | mul_X p j hp => exact fun m => by rw [rightAct, varAct_mul_X, ← rightAct, hp, he, smul_smul]
  have hsingle : ∀ b p, M.rightAct p (e.symm (Finsupp.single b 1)) = e.symm (Finsupp.single b p) :=
    fun b p => by
      rw [LinearEquiv.eq_symm_apply, hact, LinearEquiv.apply_symm_apply, Finsupp.smul_single,
        smul_eq_mul, mul_one]
  let f : M.carrier →ₗ[k] N.carrier →ₗ[k] (B →₀ N.carrier) :=
    LinearMap.mk₂ k (fun m n => Finsupp.mapRange.linearMap (N.leftAct.toLinearMap.flip n) (e m))
      (fun m m' n => by rw [map_add, map_add]) (fun c m n => by rw [map_smul, map_smul])
      (fun m n n' => Finsupp.ext fun b => by simp)
      (fun c m n => Finsupp.ext fun b => by simp)
  have hf : ∀ m n b, f m n b = N.leftAct (e m b) n := fun _ _ _ => rfl
  let F : (M.tensor N).carrier →ₗ[k] (B →₀ N.carrier) := tensorLift M N f fun j m n =>
    Finsupp.ext fun b => by
      rw [hf, hf, he, Finsupp.smul_apply, smul_eq_mul, mul_comm, map_mul, leftAct_X]
      rfl
  let G : (B →₀ N.carrier) →ₗ[k] (M.tensor N).carrier :=
    Finsupp.lsum k fun b => tmulₗ M N (e.symm (Finsupp.single b 1))
  have hF : ∀ m n, F (tmul M N m n) = f m n := fun _ _ => rfl
  have hG : ∀ b n, G (Finsupp.single b n) = tmul M N (e.symm (Finsupp.single b 1)) n := fun b n =>
    Finsupp.lsum_single k _ b n
  have hfs : ∀ b p n, f (e.symm (Finsupp.single b p)) n = Finsupp.single b (N.leftAct p n) :=
    fun b p n => by
      change Finsupp.mapRange.linearMap _ (e (e.symm (Finsupp.single b p))) = _
      rw [LinearEquiv.apply_symm_apply, Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_single]
      rfl
  refine ⟨LinearEquiv.ofLinearMap F G ?_ ?_, fun m n b => rfl⟩
  · refine Finsupp.lhom_ext fun b n => ?_
    rw [LinearMap.comp_apply, hG, hF, hfs, map_one]
    rfl
  · refine tensor_ext M N fun m n => ?_
    rw [LinearMap.comp_apply, hF]
    have h : G ∘ₗ f.flip n ∘ₗ e.symm.toLinearMap = (tmulₗ M N).flip n ∘ₗ e.symm.toLinearMap := by
      refine Finsupp.lhom_ext fun b p => ?_
      change G (f (e.symm (Finsupp.single b p)) n) = tmul M N (e.symm (Finsupp.single b p)) n
      rw [hfs, hG, ← hsingle b p, tmul_rightAct]
    have := LinearMap.congr_fun h (e m)
    change G (f (e.symm (e m)) n) = tmul M N (e.symm (e m)) n at this
    rwa [LinearEquiv.symm_apply_apply] at this

open GradedBimoduleComplex in
/-- The tensor product of two complexes that are free over their right rings is so. -/
theorem RightFree.tensor {M : GradedBimoduleComplex k wl wr} {N : GradedBimoduleComplex k wr ws}
    (hM : RightFree M) (hN : RightFree N) : RightFree (M.tensor N) := by
  obtain ⟨B, e, he⟩ := hM
  obtain ⟨B', e', he'⟩ := hN
  obtain ⟨E, hE⟩ := exists_tensor_equiv e he N
  have hxr : ∀ i t b, E ((M.tensor N).xr i t) b = N.xr i (E t b) := fun i t b => by
    induction t using tensor_induction with
    | tmul m n => rw [tensor_xr_tmul, hE, hE, leftAct_xr]
    | add t u ht hu => rw [map_add, map_add, map_add, Finsupp.add_apply, Finsupp.add_apply,
        map_add, ht, hu]
  refine ⟨B × B', E ≪≫ₗ Finsupp.mapRange.linearEquiv e' ≪≫ₗ (Finsupp.curryLinearEquiv k).symm,
    fun i t => Finsupp.ext fun c => ?_⟩
  change e' (E ((M.tensor N).xr i t) c.1) c.2 = MvPolynomial.X i * e' (E t c.1) c.2
  rw [hxr]
  exact DFunLike.congr_fun (he' i (E t c.1)) c.2

open GradedBimoduleComplex in
/-- Tensoring over the middle ring with a complex that is free over it keeps injections: there are
no higher derived functors. -/
theorem RightFree.injective_tensorMap {M : GradedBimoduleComplex k wl wr} (hM : RightFree M)
    {N N' : GradedBimoduleComplex k wr ws} (g : N.carrier →ₗ[k] N'.carrier)
    (hg : ∀ i m, g (N.xl i m) = N'.xl i (g m)) (hinj : Function.Injective g) :
    Function.Injective (tensorMap (M := M) (M' := M) LinearMap.id g (fun _ _ => rfl) hg) := by
  obtain ⟨B, e, he⟩ := hM
  obtain ⟨E, hE⟩ := exists_tensor_equiv e he N
  obtain ⟨E', hE'⟩ := exists_tensor_equiv e he N'
  have h : ∀ t b, E' (tensorMap (M := M) (M' := M) LinearMap.id g (fun _ _ => rfl) hg t) b =
      g (E t b) := fun t b => by
    induction t using tensor_induction with
    | tmul m n =>
      rw [tensorMap_tmul, hE, hE']
      exact (map_varAct _ _ _ _ g hg _ _).symm
    | add t u ht hu => rw [map_add, map_add, map_add, Finsupp.add_apply, Finsupp.add_apply,
        map_add, ht, hu]
  exact fun t u htu => E.injective (Finsupp.ext fun b => hinj (by rw [← h, ← h, htu]))

/-- The ring is free over itself. -/
theorem rightFree_regularGraded (w : κ → ℤ) : RightFree (regularGraded k w) := by
  let e := Finsupp.uniqueLinearEquiv k (MvPolynomial κ k) ()
  have h : ∀ (j : κ) (m : MvPolynomial κ k), e.symm (MvPolynomial.X j * m) =
      (MvPolynomial.X j : MvPolynomial κ k) • e.symm m := fun j m => by
    rw [LinearEquiv.symm_apply_eq]
    change _ = MvPolynomial.X j * e (e.symm m)
    rw [e.apply_symm_apply]
  exact ⟨Unit, e.symm, h⟩

/-- **The complex of a coloured braid word is free over its right ring.** -/
theorem rightFree_braidComplex {n : ℕ} (μ : Fin n → ℕ) (w : List (Fin (n - 1) × Bool)) :
    RightFree (braidComplex k μ w) := by
  induction w generalizing μ with
  | nil => exact rightFree_regularGraded _
  | cons l w ih => exact (rightFree_letterComplex μ l.1 l.2).tensor (ih _)

end RightFree

end Checks.SingularFree
