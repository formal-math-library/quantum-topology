import Canon.AlgebraicTopology.TQFT.JAlgebra.GNF

open TensorProduct

noncomputable section

namespace GNFSanity

variable {F : Type} [Field F] {V W : ℕ → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module F (V i)]
  [∀ i, FiniteDimensional F (V i)] [∀ i, AddCommGroup (W i)] [∀ i, Module F (W i)]
  [∀ i, FiniteDimensional F (W i)]

/-- In `ℚ ⊗ ℚ`, `a ⊗ b = 1 ⊗ ab`. -/
lemma tmul_eq_one_tmul (a b : ℚ) : a ⊗ₜ[ℚ] b = 1 ⊗ₜ (a * b) := by
  rw [← smul_eq_mul a b, ← TensorProduct.smul_tmul, smul_eq_mul, mul_one]

/-- The line GNF*-algebra over `ℚ`. -/
def lineGNF : GNFAlgebra ℚ (fun _ => ℚ) where
  mul _ _ _ _ := (TensorProduct.lid ℚ ℚ).toLinearMap
  comul _ _ _ _ := (TensorProduct.lid ℚ ℚ).symm.toLinearMap
  one := 1
  counit := LinearMap.id
  star _ := LinearMap.id
  mul_assoc := by intros; simp [mul_assoc]
  one_mul := by intros; simp only [LinearEquiv.coe_coe, lid_tmul, smul_eq_mul, one_mul]
  coassoc := by
    intros
    simp only [LinearEquiv.coe_coe, lid_symm_apply, LinearMap.rTensor_tmul,
      LinearMap.lTensor_tmul, assoc_symm_tmul]
  counit_comul := by
    intros
    simp only [LinearMap.rTensor_id, LinearEquiv.coe_coe, lid_symm_apply, LinearMap.id_coe, id_eq,
      lid_tmul, smul_eq_mul, one_mul]
  frobenius := by intros; simp [tmul_eq_one_tmul]
  star_star := by intros; rfl
  star_mul := by intros; simp [mul_comm]
  comul_star := by intros; simp [tmul_eq_one_tmul _ (1 : ℚ)]
  star_zero := by intros; rfl
  star_one := by intros; rfl

/-- The line split GNF*-algebra, `ω = α = id`. -/
def lineSplit : SplitGNFAlgebra ℚ (fun _ => ℚ) where
  toGNFAlgebra := lineGNF
  splitting :=
    { ω := fun _ => LinearMap.id
      α := fun _ => LinearMap.id
      ω_mul := by intros; rfl
      α_mul := by intros; rfl
      comul_ω := by intros; simp [lineGNF]
      comul_α := by intros; simp [lineGNF]
      α_ω := by intros; rfl }

/-- Multiplication, `δ(x) = 1 ⊗ x`, `τ = id` make the graded line `⊕ᵢ ℚ` a GNF*-algebra. -/
theorem line_isGNFAlgebra : ∃ A : GNFAlgebra ℚ (fun _ => ℚ),
    (∀ i j n h (a b : ℚ), A.mul i j n h (a ⊗ₜ b) = a * b) ∧ ∀ x, A.counit x = x :=
  ⟨lineGNF, fun _ _ _ _ _ _ => by simp [lineGNF], fun _ => rfl⟩

/-- The left unit `ε` of a GNF*-algebra is also a right unit (Lemma 5.6, first item). -/
theorem GNFAlgebra.mul_one' (A : GNFAlgebra F V) (i : ℕ) (a : V i) :
    A.mul i 0 i (Nat.add_zero i) (a ⊗ₜ A.one) = a := by
  have h := A.star_star i (A.mul i 0 i (Nat.add_zero i) (a ⊗ₜ A.one))
  rw [A.star_mul, A.star_zero, A.one_mul, A.star_star] at h
  exact h.symm

/-- No GNF*-algebra structure on the graded line has `∗ = -Id` on `A₁`. -/
theorem GNFAlgebra.star_one_ne_neg (A : GNFAlgebra ℚ (fun _ => ℚ)) :
    A.star 1 ≠ -LinearMap.id := by
  intro h
  have h1 := A.star_one 1
  rw [h] at h1
  norm_num at h1

/-- The identity maps `ω = α = id` are a modular splitting of the graded line. -/
theorem line_hasSplitting : ∃ A : SplitGNFAlgebra ℚ (fun _ => ℚ),
    A.toGNFAlgebra = lineGNF ∧ ∀ i (x : ℚ), A.splitting.ω i x = x ∧ A.splitting.α i x = x :=
  ⟨lineSplit, rfl, fun _ _ => ⟨rfl, rfl⟩⟩

/-- Each `ωᵢ : Aᵢ → A_{i+1}` of a modular splitting is injective. -/
theorem ModularSplitting.ω_injective {A : GNFAlgebra F V} (s : A.ModularSplitting) (i : ℕ) :
    Function.Injective (s.ω i) := fun x y h => by
  simpa only [s.α_ω] using congrArg (s.α i) h

/-- A GNF*-algebra with `A₁ = 0 ≠ A₀` has no modular splitting. -/
theorem ModularSplitting.isEmpty (A : GNFAlgebra F V) [Subsingleton (V 1)] [Nontrivial (V 0)] :
    IsEmpty A.ModularSplitting := ⟨fun s => by
  obtain ⟨x, hx⟩ := exists_ne (0 : V 0)
  have h := s.α_ω 0 x
  rw [Subsingleton.elim (s.ω 0 x) 0, map_zero] at h
  exact hx h.symm⟩

/-- The identity is a homomorphism of split GNF*-algebras. -/
theorem SplitGNFAlgebra.Hom.nonempty_id (A : SplitGNFAlgebra F V) : Nonempty (A.Hom A) :=
  ⟨{ toFun := fun _ => LinearMap.id
     map_mul := fun _ _ _ _ _ _ => rfl
     map_comul := fun _ _ _ _ x => by simp [TensorProduct.map_id]
     map_one := rfl
     counit_map := fun _ => rfl
     map_star := fun _ _ => rfl
     map_ω := fun _ _ => rfl
     map_α := fun _ _ => rfl }⟩

/-- A homomorphism sends `w = ω₀(1)` to `w' = ω'₀(1')`. -/
theorem SplitGNFAlgebra.Hom.map_w {A : SplitGNFAlgebra F V} {B : SplitGNFAlgebra F W}
    (f : A.Hom B) : f.toFun 1 (A.splitting.ω 0 A.one) = B.splitting.ω 0 B.one := by
  rw [f.map_ω, f.map_one]

/-- The zero map of the line split algebra is not a homomorphism (it does not preserve `τ`). -/
theorem SplitGNFAlgebra.Hom.line_toFun_ne_zero (f : lineSplit.Hom lineSplit) : f.toFun 0 ≠ 0 := by
  intro h
  have h1 := f.counit_map 1
  rw [h] at h1
  simp [lineSplit, lineGNF] at h1

/-- `ω̄` is a right `(A, µ)`-module map: `ω̄(µ(a ⊗ b)) = µ(ω̄(a) ⊗ b)` (Remark 5.7). -/
theorem SplitGNFAlgebra.omegaBar_mul (A : SplitGNFAlgebra F V) (i j n : ℕ) (h : i + j = n)
    (a : V i) (b : V j) : A.omegaBar n (A.mul i j n h (a ⊗ₜ b)) =
      A.mul (i + 1) j (n + 1) (by omega) (A.omegaBar i a ⊗ₜ b) := by
  simp only [SplitGNFAlgebra.omegaBar, LinearMap.comp_apply, A.star_mul, A.splitting.ω_mul,
    A.star_star]

/-- In degree `0`, `ω̄₀ = ω₀`, since `∗` fixes `A₀` and `A₁`. -/
theorem SplitGNFAlgebra.omegaBar_zero (A : SplitGNFAlgebra F V) (x : V 0) :
    A.omegaBar 0 x = A.splitting.ω 0 x := by
  simp only [SplitGNFAlgebra.omegaBar, LinearMap.comp_apply, A.star_zero, A.star_one]

/-- In `M`, `[ωᵢ(x)] = [x]`: `ωᵢ` becomes the inclusion `Mᵢ ⊆ M_{i+1}`. -/
theorem SplitGNFAlgebra.of_ω (A : SplitGNFAlgebra F V) (i : ℕ) (x : V i) :
    (Module.DirectLimit.of F ℕ V (SplitGNFAlgebra.transition A.splitting.ω) (i + 1)
      (A.splitting.ω i x) : A.directLimit) =
      Module.DirectLimit.of F ℕ V (SplitGNFAlgebra.transition A.splitting.ω) i x := by
  have h := Module.DirectLimit.of_f (R := F) (G := V)
    (f := SplitGNFAlgebra.transition A.splitting.ω) (hij := Nat.le_succ i) (x := x)
  simpa only [SplitGNFAlgebra.transition, Nat.leRecOn_succ', LinearMap.comp_apply,
    LinearMap.id_apply] using h

/-- In `M̄`, `[ω̄ᵢ(x)] = [x]`: `M̄` is the limit along the conjugate maps. -/
theorem SplitGNFAlgebra.of_omegaBar (A : SplitGNFAlgebra F V) (i : ℕ) (x : V i) :
    (Module.DirectLimit.of F ℕ V (SplitGNFAlgebra.transition A.omegaBar) (i + 1)
      (A.omegaBar i x) : A.conjDirectLimit) =
      Module.DirectLimit.of F ℕ V (SplitGNFAlgebra.transition A.omegaBar) i x := by
  have h := Module.DirectLimit.of_f (R := F) (G := V)
    (f := SplitGNFAlgebra.transition A.omegaBar) (hij := Nat.le_succ i) (x := x)
  simpa only [SplitGNFAlgebra.transition, Nat.leRecOn_succ', LinearMap.comp_apply,
    LinearMap.id_apply] using h

/-- The unit `ε ∈ A₀` acts as the identity on `M`. -/
theorem SplitGNFAlgebra.leftAction_one (A : SplitGNFAlgebra F V) (j : ℕ) (x : V j) :
    A.leftAction A.one (Module.DirectLimit.of F ℕ V _ j x) =
      Module.DirectLimit.of F ℕ V (SplitGNFAlgebra.transition A.splitting.ω) j x := by
  have key : ∀ n (e : n = j) (h : 0 + j = n),
      (Module.DirectLimit.of F ℕ V (SplitGNFAlgebra.transition A.splitting.ω) n
        (A.mul 0 j n h (A.one ⊗ₜ x)) : A.directLimit) = Module.DirectLimit.of F ℕ V _ j x := by
    rintro n rfl h
    rw [A.one_mul]
  simpa [SplitGNFAlgebra.leftAction] using key (0 + j) (Nat.zero_add j) rfl

/-- Each `Aᵢ` embeds in `M`: `of : Aᵢ → M` is injective along `ω`, identifying `Aᵢ` with
`Mᵢ ⊆ M`. -/
theorem SplitGNFAlgebra.of_injective (A : SplitGNFAlgebra F V) (i : ℕ) :
    Function.Injective
      (Module.DirectLimit.of F ℕ V (SplitGNFAlgebra.transition A.splitting.ω) i) := by
  intro x y h
  obtain ⟨k, hk, e⟩ := Module.DirectLimit.exists_eq_of_of_eq h
  induction k, hk using Nat.le_induction with
  | base => simpa only [SplitGNFAlgebra.transition, Nat.leRecOn_self, LinearMap.id_apply] using e
  | succ k hk ih =>
    simp only [SplitGNFAlgebra.transition, Nat.leRecOn_succ hk, LinearMap.comp_apply] at e ih
    exact ih (by simpa only [A.splitting.α_ω] using congrArg (A.splitting.α k) e)

/-- The descended `α` is the identity on `Mᵢ ⊆ M_{i+1}`: `α([ωᵢ(x)]) = [x]`. -/
theorem SplitGNFAlgebra.alphaLimit_of_ω (A : SplitGNFAlgebra F V) (i : ℕ) (x : V i) :
    (A.alphaLimit i ⟨_, LinearMap.mem_range_self _ (A.splitting.ω i x)⟩ : A.directLimit) =
      Module.DirectLimit.of F ℕ V (SplitGNFAlgebra.transition A.splitting.ω) i x := by
  simp only [SplitGNFAlgebra.alphaLimit, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearMap.codRestrict_apply]
  have hy : ∀ hinj hm, (LinearEquiv.ofInjective
      (Module.DirectLimit.of F ℕ V (SplitGNFAlgebra.transition A.splitting.ω) (i + 1)) hinj).symm
        ⟨_, hm⟩ = A.splitting.ω i x :=
    fun _ _ => SplitGNFAlgebra.of_injective A (i + 1) (LinearEquiv.ofInjective_symm_apply _ _)
  erw [hy, A.splitting.α_ω]

/-- The coaction `δ₀` descends the partial counit: `(τ ⊗ Id) ∘ δ₀ = Id` on `M`. -/
theorem SplitGNFAlgebra.counit_comulLimit (A : SplitGNFAlgebra F V) (m : A.directLimit) :
    TensorProduct.lid F _ (A.counit.rTensor _ (A.comulLimit 0 m)) = m := by
  induction m using Module.DirectLimit.induction_on with
  | ih j x =>
    have nat : ∀ t : V 0 ⊗[F] V j, TensorProduct.lid F _ (A.counit.rTensor _
        ((Module.DirectLimit.of F ℕ V (SplitGNFAlgebra.transition A.splitting.ω) j).lTensor
          (V 0) t)) = Module.DirectLimit.of F ℕ V _ j
          (TensorProduct.lid F _ (A.counit.rTensor _ t)) := fun t => by
      induction t using TensorProduct.induction_on with
      | zero => simp only [map_zero]
      | tmul a b => simp only [LinearMap.lTensor_tmul, LinearMap.rTensor_tmul, lid_tmul, map_smul]
      | add s t hs ht => simp only [map_add, hs, ht]
    have key : ∀ n (h : 0 + j = n) (hle : j ≤ n),
        TensorProduct.lid F _ (A.counit.rTensor _ (A.comul 0 j n h
          (SplitGNFAlgebra.transition A.splitting.ω j n hle x))) = x := by
      intro n h hle
      obtain rfl : n = j := by omega
      rw [DirectedSystem.map_self (f := (SplitGNFAlgebra.transition A.splitting.ω · · ·))]
      exact A.counit_comul _ x
    simp only [SplitGNFAlgebra.comulLimit, Module.DirectLimit.lift_of, LinearMap.comp_apply, nat]
    rw [key]

/-- `∗` induces `[x] ↦ [x∗]` from `M` to `M̄`. -/
theorem SplitGNFAlgebra.starEquiv_of (A : SplitGNFAlgebra F V) (i : ℕ) (x : V i) :
    A.starEquiv (Module.DirectLimit.of F ℕ V (SplitGNFAlgebra.transition A.splitting.ω) i x) =
      Module.DirectLimit.of F ℕ V (SplitGNFAlgebra.transition A.omegaBar) i (A.star i x) :=
  Module.DirectLimit.congr_apply_of _ _ _

/-- `∗` turns the left action on `M` into the right action on `M̄`, `(a · m)∗ = m∗ · a∗`:
`M ≅ M̄^op` as `A`-modules. -/
theorem SplitGNFAlgebra.starEquiv_leftAction (A : SplitGNFAlgebra F V) {i : ℕ} (a : V i)
    (m : A.directLimit) :
    A.starEquiv (A.leftAction a m) = A.rightAction (A.star i a) (A.starEquiv m) := by
  induction m using Module.DirectLimit.induction_on with
  | ih j x =>
    simp only [SplitGNFAlgebra.leftAction, Module.DirectLimit.lift_of, LinearMap.comp_apply,
      TensorProduct.mk_apply, SplitGNFAlgebra.starEquiv_of, SplitGNFAlgebra.rightAction,
      LinearMap.flip_apply, A.star_mul]

/-- The idempotent `e₁ = (1, 0)` of `ℚ × ℚ`. -/
def idemFst : ℚ × ℚ := (1, 0)

/-- The idempotent `e₂ = (0, 1)` of `ℚ × ℚ`. -/
def idemSnd : ℚ × ℚ := (0, 1)

@[simp] lemma idemFst_fst : idemFst.1 = 1 := rfl
@[simp] lemma idemFst_snd : idemFst.2 = 0 := rfl
@[simp] lemma idemSnd_fst : idemSnd.1 = 0 := rfl
@[simp] lemma idemSnd_snd : idemSnd.2 = 1 := rfl
@[simp] lemma idemFst_swap : idemFst.swap = idemSnd := rfl
@[simp] lemma idemSnd_swap : idemSnd.swap = idemFst := rfl

@[simp] lemma mul_idemFst (x : ℚ × ℚ) : x * idemFst = x.1 • idemFst := by
  ext <;> simp [idemFst]

@[simp] lemma mul_idemSnd (x : ℚ × ℚ) : x * idemSnd = x.2 • idemSnd := by
  ext <;> simp [idemSnd]

lemma fst_smul_idemFst_add (x : ℚ × ℚ) : x.1 • idemFst + x.2 • idemSnd = x := by
  ext <;> simp [idemFst, idemSnd]

/-- The Frobenius coproduct of `ℚ × ℚ`, `eₖ ↦ eₖ ⊗ eₖ`. -/
def prodComul : ℚ × ℚ →ₗ[ℚ] (ℚ × ℚ) ⊗[ℚ] (ℚ × ℚ) :=
  (LinearMap.fst ℚ ℚ ℚ).smulRight (idemFst ⊗ₜ idemFst) +
    (LinearMap.snd ℚ ℚ ℚ).smulRight (idemSnd ⊗ₜ idemSnd)

@[simp] lemma prodComul_apply (x : ℚ × ℚ) :
    prodComul x = x.1 • (idemFst ⊗ₜ idemFst) + x.2 • (idemSnd ⊗ₜ idemSnd) := rfl

/-- The term of the row `prodGNF`: the rank-two line GNF*-algebra `(ℚ × ℚ)[x]` (Juhász,
Example 7.8, `A₀ = ℚ × ℚ`): `µ` the componentwise product, `δ(x) = Σₖ eₖ ⊗ eₖx`,
`ε = (1, 1)`, `τ(a, b) = a + b`, `∗ = id`. -/
def prodLineGNF : GNFAlgebra ℚ (fun _ => ℚ × ℚ) where
  mul _ _ _ _ := LinearMap.mul' ℚ (ℚ × ℚ)
  comul _ _ _ _ := prodComul
  one := 1
  counit := LinearMap.fst ℚ ℚ ℚ + LinearMap.snd ℚ ℚ ℚ
  star _ := LinearMap.id
  mul_assoc := by intros; simp [mul_assoc]
  one_mul := by intros; simp only [LinearMap.mul'_apply, one_mul]
  coassoc := by
    intros
    simp [prodComul_apply, idemFst_fst, idemFst_snd, idemSnd_fst, idemSnd_snd]
  counit_comul := by
    intros
    simp [prodComul_apply, idemFst_fst, idemFst_snd, idemSnd_fst, idemSnd_snd,
      fst_smul_idemFst_add]
  frobenius := by
    intros
    simp [prodComul_apply, mul_idemFst, mul_idemSnd, TensorProduct.tmul_add,
      ← TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_smul, mul_comm]
  star_star := by intros; rfl
  star_mul := by intros; simp [mul_comm]
  comul_star := by
    intros
    simp only [LinearMap.id_coe, id_eq, prodComul_apply, map_id, map_add, map_smul, comm_tmul]
  star_zero := by intros; rfl
  star_one := by intros; rfl

/-- The modular splitting `ω = x·`, `α = x⁻¹·` (`α = 0` on `A₀`) of the rank-two line
`(ℚ × ℚ)[x]`, the identity on coefficients in every degree: Juhász's Example 7.3 splitting
extended to `A₀ ⊗ F[x]` (Example 7.8). All five laws hold by `rfl` or `lTensor id = id`.
Catalogue: qt-def-modular-splitting-and-split-gnf-algebra. -/
def prodSplitting_prepWitness : GNFAlgebra.ModularSplitting prodLineGNF where
  ω _ := LinearMap.id
  α _ := LinearMap.id
  ω_mul := by intros; rfl
  α_mul := by intros; rfl
  comul_ω := by intros; simp [prodLineGNF]
  comul_α := by intros; simp [prodLineGNF]
  α_ω := by intros; rfl

/-- The term of the row `prodSplit`: the rank-two split GNF*-algebra
`((ℚ × ℚ)[x], x⁻¹·, x·)`. -/
def prodLineSplit : SplitGNFAlgebra ℚ (fun _ => ℚ × ℚ) where
  toGNFAlgebra := prodLineGNF
  splitting := prodSplitting_prepWitness

/-- The automorphism of `(ℚ × ℚ)[x]` exchanging the two factors of `A₀ = ℚ × ℚ` (`e₁ ↔ e₂`
in every degree): a homomorphism of split GNF*-algebras that is not the identity.
`map_one`, `map_star`, `map_ω`, `map_α` hold by `rfl`.
It is typed over `prodLineSplit`, of which `prodSplit` is an alias.
Catalogue: qt-def-homomorphism-of-split-gnf-algebras.
Witness: uncited (Definition 5.3 exhibits no homomorphism). -/
def swapHom_prepWitness : SplitGNFAlgebra.Hom prodLineSplit prodLineSplit where
  toFun _ := (LinearEquiv.prodComm ℚ ℚ ℚ).toLinearMap
  map_mul := by intros; simp [prodLineSplit, prodLineGNF]
  map_comul := by
    intros
    simp [prodLineSplit, prodLineGNF, prodComul_apply, idemFst_swap, idemSnd_swap, add_comm]
  map_one := rfl
  counit_map := by intros; simp [prodLineSplit, prodLineGNF, add_comm]
  map_star := by intros; rfl
  map_ω := by intros; rfl
  map_α := by intros; rfl

/-- `swapHom_prepWitness` is not the identity: it sends `e₁` to `e₂` in degree `0`. -/
theorem swapHom_prepWitness_toFun_idemFst : swapHom_prepWitness.toFun 0 idemFst = idemSnd :=
  rfl

/-- The GNF*-algebra `A(A₀) = A₀ ⊗ ℚ[x]` of Juhász, Defining and classifying TQFTs via surgery,
§7, Example 7.8 (printed pp. 64–65, pdf pp. 64–65), at `A₀ = ℚ × ℚ` (our choice of `A₀`).
The source (pp. 64–65) specifies the graded pieces of `A(A₀)` and its structure maps (product,
coproduct, unit and counit).
Identification: `Aᵢ = A₀ · xⁱ` with `a xⁱ` written `a`; `µ_{i,j}(a xⁱ ⊗ b xʲ)`
is the componentwise product `ab xⁱ⁺ʲ`; `δ_{i,j}(a xⁱ⁺ʲ) = a₁ e₁xⁱ ⊗ e₁xʲ + a₂ e₂xⁱ ⊗ e₂xʲ`
for the idempotents `e₁ = (1, 0)`, `e₂ = (0, 1)`; `ε = (1, 1)`; `τ(a₁, a₂) = a₁ + a₂`. -/
def prodGNF : GNFAlgebra ℚ (fun _ => ℚ × ℚ) := prodLineGNF

/-- On points, the product of `prodGNF` is the componentwise product of `ℚ × ℚ`. -/
theorem prodGNF_mul (i j n : ℕ) (h : i + j = n) (a b : ℚ × ℚ) :
    prodGNF.mul i j n h (a ⊗ₜ b) = a * b := by
  simp [prodGNF, prodLineGNF]

/-- On points, the coproduct of `prodGNF` is `a ↦ a₁ e₁ ⊗ e₁ + a₂ e₂ ⊗ e₂` in every bidegree. -/
theorem prodGNF_comul (i j n : ℕ) (h : i + j = n) (a : ℚ × ℚ) :
    prodGNF.comul i j n h a = a.1 • (idemFst ⊗ₜ idemFst) + a.2 • (idemSnd ⊗ₜ idemSnd) :=
  rfl

/-- The unit, partial counit and involution of `prodGNF`: `ε = (1, 1)`, `τ(a) = a₁ + a₂`,
`∗ = Id`. -/
theorem prodGNF_one_counit_star :
    prodGNF.one = (1, 1) ∧ (∀ a : ℚ × ℚ, prodGNF.counit a = a.1 + a.2) ∧
      ∀ i (a : ℚ × ℚ), prodGNF.star i a = a :=
  ⟨rfl, fun _ => rfl, fun _ _ => rfl⟩

/-- Not a separation (it holds at `lineGNF` too): `µ_{i,j} ∘ δ_{i,j} = Id` in every bidegree. -/
theorem prodGNF_mul_comul (i j n : ℕ) (h : i + j = n) (a : ℚ × ℚ) :
    prodGNF.mul i j n h (prodGNF.comul i j n h a) = a := by
  rw [prodGNF_comul, map_add, map_smul, map_smul, prodGNF_mul, prodGNF_mul]
  ext <;> simp [idemFst, idemSnd]

/-- Lemma 5.6 (printed p. 41), first item only, at the term; an instance of
`GNFAlgebra.mul_one'`, which holds of every GNF*-algebra (Lemma 5.4 restates the definitions;
here, `µ` commutative and `∗ = Id`, it is the left-unit law). The first item is a unit law for
`ε`; here `µ_{i,0}(a ⊗ ε) = a`. -/
theorem prodGNF_mul_one (i : ℕ) (a : ℚ × ℚ) :
    prodGNF.mul i 0 i (Nat.add_zero i) (a ⊗ₜ prodGNF.one) = a :=
  GNFAlgebra.mul_one' prodGNF i a

/-- Separation from the degenerate definition `lineGNF` (rank one): the idempotents `e₁, e₂` of
`A₀ = ℚ × ℚ` are nonzero with `µ_{0,0}(e₁ ⊗ e₂) = 0`, while the product of `lineGNF` has no
zero divisors. -/
theorem prodGNF_separates_lineGNF :
    (∃ a b : ℚ × ℚ, a ≠ 0 ∧ b ≠ 0 ∧ prodGNF.mul 0 0 0 rfl (a ⊗ₜ b) = 0) ∧
      ¬ ∃ a b : ℚ, a ≠ 0 ∧ b ≠ 0 ∧ lineGNF.mul 0 0 0 rfl (a ⊗ₜ b) = 0 := by
  refine ⟨⟨idemFst, idemSnd, by simp [idemFst], by simp [idemSnd], ?_⟩, ?_⟩
  · rw [prodGNF_mul]; ext <;> simp [idemFst, idemSnd]
  · rintro ⟨a, b, ha, hb, h⟩
    simp [lineGNF] at h
    exact h.elim ha hb

/-- The Frobenius coproduct of `prodGNF` is not the coproduct `δ(a) = 1 ⊗ a` of the degenerate
row: already `δ_{0,0}(e₁) ≠ ε ⊗ e₁`, seen by the functional `u ⊗ v ↦ u₂ v₁`. -/
theorem prodGNF_comul_ne_one_tmul :
    prodGNF.comul 0 0 0 rfl idemFst ≠ prodGNF.one ⊗ₜ idemFst := by
  intro h
  have h2 := congrArg (fun t => TensorProduct.lid ℚ ℚ
    (TensorProduct.map (LinearMap.snd ℚ ℚ ℚ) (LinearMap.fst ℚ ℚ ℚ) t)) h
  simp [prodGNF_comul, prodGNF_one_counit_star.1, idemFst, idemSnd] at h2

/-- The split GNF*-algebra `(A(A₀), α, ω)` of Juhász, Defining and classifying TQFTs via surgery,
§7, Example 7.8 (printed p. 65, pdf p. 65), at `A₀ = ℚ × ℚ`, over the GNF*-algebra `prodGNF`;
the source there defines the maps `ω` and `α` on `A(A₀)`. Identification:
with `a xⁱ` written `a`, `ωᵢ(a xⁱ) = a xⁱ⁺¹` and `α_{i+1}(a xⁱ⁺¹) = a xⁱ` are the identity on
coefficients (`α(a x⁰) = 0` is built into the degree-`(-1)` family; the source's formula for
`α` appears on the following line of p. 65). The splitting is `ω = α = Id`. -/
def prodSplit : SplitGNFAlgebra ℚ (fun _ => ℚ × ℚ) := prodLineSplit

/-- The GNF*-algebra underlying `prodSplit` is `prodGNF`. -/
theorem prodSplit_toGNFAlgebra : prodSplit.toGNFAlgebra = prodGNF :=
  rfl

/-- On points, `ω` and `α` of `prodSplit` are the identity on coefficients (multiplication by
`x` and by `x⁻¹`); so `w = ω₀(ε) = (1, 1) x`. -/
theorem prodSplit_ω_α (i : ℕ) (a : ℚ × ℚ) :
    prodSplit.splitting.ω i a = a ∧ prodSplit.splitting.α i a = a :=
  ⟨rfl, rfl⟩

/-- Identification only: as `ω = Id` on coefficients this reads `δ(e₁) = e₁ ⊗ e₁`:
`δ_{i,j+1}(ω(e₁)) = e₁ ⊗ ω(e₁)`. -/
theorem prodSplit_comul_ω (i j n : ℕ) (h : i + j = n) :
    prodSplit.comul i (j + 1) (n + 1) (by omega) (prodSplit.splitting.ω n idemFst) =
      idemFst ⊗ₜ prodSplit.splitting.ω j idemFst := by
  rw [prodSplit.splitting.comul_ω i j n h]
  simp [prodSplit, prodLineSplit, prodLineGNF, prodComul_apply, prodSplitting_prepWitness]

/-- Lemma 5.6 (printed p. 41; Lemma 5.4 and Proposition 5.5 precede it), second part, in
collapsed form at the term. The second part gives a direct-sum decomposition built from `ω` and
`α`; it is stated here only as `ω ∘ α = Id` on every `A_{i+1}` (so one summand is zero in each
degree; `ω` and `α` are both `LinearMap.id`, so the projection of Lemma 5.6 is the identity in
positive degrees) and the right-unit law; the direct-sum decomposition is not stated. -/
theorem prodSplit_lemma_5_6 (i : ℕ) (a : ℚ × ℚ) :
    prodSplit.splitting.ω i (prodSplit.splitting.α i a) = a ∧
      prodSplit.mul i 0 i (Nat.add_zero i) (a ⊗ₜ prodSplit.one) = a :=
  ⟨rfl, GNFAlgebra.mul_one' prodSplit.toGNFAlgebra i a⟩

/-- Separation of the underlying algebras only (the splitting of `prodSplit` is the same term
`ω = α = id` as that of `lineSplit`): the underlying algebra of
`prodSplit` has the zero divisors `e₁ · e₂ = 0`; that of `lineSplit` has none. -/
theorem prodSplit_separates_lineSplit :
    (∃ a b : ℚ × ℚ, a ≠ 0 ∧ b ≠ 0 ∧ prodSplit.mul 0 0 0 rfl (a ⊗ₜ b) = 0) ∧
      ¬ ∃ a b : ℚ, a ≠ 0 ∧ b ≠ 0 ∧ lineSplit.mul 0 0 0 rfl (a ⊗ₜ b) = 0 :=
  prodGNF_separates_lineGNF

/-- The coproduct of the degenerate row `lineGNF` is `δ(a) = 1 ⊗ a`, beside
`prodGNF_comul_ne_one_tmul`. -/
theorem lineGNF_comul (i j n : ℕ) (h : i + j = n) (a : ℚ) :
    lineGNF.comul i j n h a = 1 ⊗ₜ a := by
  simp [lineGNF]

/-- Lemma 5.6 (printed p. 41), the right counit, at `prodGNF`: the counit `τ` is a right counit
for the coproduct, `(Id ⊗ τ) ∘ δ_{i,0} = Id`. -/
theorem prodGNF_right_counit (i : ℕ) (a : ℚ × ℚ) :
    TensorProduct.rid ℚ _ (prodGNF.counit.lTensor _ (prodGNF.comul i 0 i (Nat.add_zero i) a)) =
      a := by
  simp [prodGNF, prodLineGNF, prodComul_apply]
  ext <;> simp [idemFst, idemSnd]

/-- Lemma 5.6 (printed p. 41), equation (5.7), at `prodGNF` in degree `0`:
`δ_{0,0} ∘ µ_{0,0} = (Id ⊗ µ_{0,0}) ∘ (δ_{0,0} ⊗ Id)`. -/
theorem prodGNF_eq_5_7 (a b : ℚ × ℚ) :
    prodGNF.comul 0 0 0 rfl (prodGNF.mul 0 0 0 rfl (a ⊗ₜ b)) =
      (prodGNF.mul 0 0 0 rfl).lTensor _
        (TensorProduct.assoc ℚ _ _ _ (prodGNF.comul 0 0 0 rfl a ⊗ₜ b)) := by
  simp only [prodGNF_comul, prodGNF_mul, TensorProduct.add_tmul, TensorProduct.smul_tmul',
    map_add, TensorProduct.assoc_tmul, LinearMap.lTensor_tmul]
  simp only [mul_comm idemFst b, mul_comm idemSnd b, mul_idemFst, mul_idemSnd, Prod.fst_mul,
    Prod.snd_mul, TensorProduct.tmul_smul]
  simp only [← TensorProduct.smul_tmul', smul_smul]
  rw [mul_comm a.1, mul_comm a.2]

/-- The element `(2, 3)` of `A₀ = ℚ × ℚ`, the coefficient of `w = ω₀(ε)`. -/
def wTwo : ℚ × ℚ := (2, 3)

/-- The element `(½, ⅓)` of `A₀ = ℚ × ℚ`, the inverse of `wTwo`. -/
def wTwoInv : ℚ × ℚ := (2⁻¹, 3⁻¹)

/-- `wTwoInv * wTwo = 1` in `ℚ × ℚ`. -/
lemma wTwoInv_mul_wTwo : wTwoInv * wTwo = 1 := by
  ext <;> norm_num [wTwo, wTwoInv]

/-- The Frobenius coproduct of `ℚ × ℚ` is a left `A₀`-comodule map for left multiplication:
`δ(c x) = (Id ⊗ c·)(δ x)`. -/
lemma prodComul_mul (c x : ℚ × ℚ) :
    prodComul (c * x) = (LinearMap.mulLeft ℚ c).lTensor _ (prodComul x) := by
  simp only [prodComul_apply, map_add, map_smul, LinearMap.lTensor_tmul, LinearMap.mulLeft_apply,
    mul_idemFst, mul_idemSnd, TensorProduct.tmul_smul, smul_smul, Prod.fst_mul, Prod.snd_mul]
  rw [mul_comm c.1, mul_comm c.2]

/-- The modular splitting `ωᵢ(a xⁱ) = (2, 3) a xⁱ⁺¹`, `αᵢ(a xⁱ⁺¹) = (½, ⅓) a xⁱ` of the rank-two
line `(ℚ × ℚ)[x]`: Lemma 5.9's splitting for `w = (2, 3) x` and `λ = τ ∘ α₁`.
Witness: uncited. -/
def prodSplittingTwo : GNFAlgebra.ModularSplitting prodLineGNF where
  ω _ := LinearMap.mulLeft ℚ wTwo
  α _ := LinearMap.mulLeft ℚ wTwoInv
  ω_mul := by intros; simp [prodLineGNF, mul_left_comm]
  α_mul := by intros; simp [prodLineGNF, mul_left_comm]
  comul_ω _ _ _ _ x := prodComul_mul wTwo x
  comul_α _ _ _ _ x := prodComul_mul wTwoInv x
  α_ω := by intros; simp [← mul_assoc, wTwoInv_mul_wTwo]

/-- Lemma 5.9 (printed p. 43) at `prodSplittingTwo`: with `w = ω₀(ε)` and `λ = τ ∘ α₁`,
applying `Id ⊗ λ` to the coproduct `δ_{0,1}(w)` gives back `ε`, and
`ωᵢ(x) = µ_{i,1}(x ⊗ w)`; here `w = (2, 3)`. -/
theorem prodSplittingTwo_lemma_5_9 :
    prodSplittingTwo.ω 0 prodLineGNF.one = wTwo ∧
    TensorProduct.rid ℚ _ ((prodLineGNF.counit ∘ₗ prodSplittingTwo.α 0).lTensor _
      (prodLineGNF.comul 0 1 1 rfl (prodSplittingTwo.ω 0 prodLineGNF.one))) = prodLineGNF.one ∧
    ∀ i (x : ℚ × ℚ), prodSplittingTwo.ω i x =
      prodLineGNF.mul i 1 (i + 1) rfl (x ⊗ₜ prodSplittingTwo.ω 0 prodLineGNF.one) := by
  refine ⟨by simp [prodSplittingTwo, prodLineGNF], ?_, fun i x => ?_⟩
  · simp [prodSplittingTwo, prodLineGNF, prodComul_apply, wTwo, wTwoInv]
    ext <;> norm_num [idemFst, idemSnd]
  · simp [prodSplittingTwo, prodLineGNF, mul_comm]

/-- Separation from the splitting `prodSplitting_prepWitness` (`ω = Id`): `ω₀` of
`prodSplittingTwo` is no scalar multiple of the identity, while `ω₀` of
`prodSplitting_prepWitness` is. -/
theorem prodSplittingTwo_separates :
    (¬ ∃ c : ℚ, prodSplittingTwo.ω 0 = c • LinearMap.id) ∧
      ∃ c : ℚ, prodSplitting_prepWitness.ω 0 = c • LinearMap.id := by
  refine ⟨?_, ⟨1, by ext <;> simp [prodSplitting_prepWitness]⟩⟩
  rintro ⟨c, hc⟩
  have h1 := congrArg Prod.fst (LinearMap.congr_fun hc idemFst)
  have h2 := congrArg Prod.snd (LinearMap.congr_fun hc idemSnd)
  simp [prodSplittingTwo, wTwo, idemFst, idemSnd] at h1 h2
  linarith

/-- The split GNF*-algebra `((ℚ × ℚ)[x], (½, ⅓)·, (2, 3)·)` over `prodGNF`.
Witness: uncited. -/
def prodSplitTwo : SplitGNFAlgebra ℚ (fun _ => ℚ × ℚ) where
  toGNFAlgebra := prodLineGNF
  splitting := prodSplittingTwo

/-- Lemma 5.6 (printed p. 41), second part, at `prodSplitTwo`: `ω ∘ α` is the identity on every
`A_{i+1}` (ranks are constant, so `ker α` is zero in positive degrees), `α ∘ ω = Id`, and `ω` is
multiplication by `w = (2, 3)`. -/
theorem prodSplitTwo_ω_α (i : ℕ) (a : ℚ × ℚ) :
    prodSplitTwo.splitting.ω i (prodSplitTwo.splitting.α i a) = a ∧
      prodSplitTwo.splitting.α i (prodSplitTwo.splitting.ω i a) = a ∧
      prodSplitTwo.splitting.ω i a = wTwo * a := by
  refine ⟨?_, prodSplitTwo.splitting.α_ω i a, rfl⟩
  show wTwo * (wTwoInv * a) = a
  rw [← mul_assoc, mul_comm wTwo, wTwoInv_mul_wTwo, one_mul]

/-- Separation from the row `prodSplit`: the two split algebras share `prodGNF`, but the
splitting of `prodSplitTwo` is no scalar in degree `0` and that of `prodSplit` is the
identity. -/
theorem prodSplitTwo_separates_prodSplit :
    prodSplitTwo.toGNFAlgebra = prodSplit.toGNFAlgebra ∧
      (¬ ∃ c : ℚ, prodSplitTwo.splitting.ω 0 = c • LinearMap.id) ∧
      prodSplit.splitting.ω 0 = LinearMap.id :=
  ⟨rfl, prodSplittingTwo_separates.1, rfl⟩

/-- The homomorphism `a xⁱ ↦ (2, 3)ⁱ a xⁱ` of split GNF*-algebras from `prodSplit` (`ω = x·`) to
`prodSplitTwo` (`ω = (2, 3) x·`): the rank-two twin of `lineHomTwo`.
No inverse is given (not proved here); `map_star` is `rfl`; `map_one`, `counit_map` see only `(2, 3)⁰ = 1`. -/
def prodHomTwo : prodLineSplit.Hom prodSplitTwo where
  toFun i := LinearMap.mulLeft ℚ (wTwo ^ i)
  map_mul := by
    intro i j n h a b; subst h
    simp [prodLineSplit, prodSplitTwo, prodLineGNF, pow_add]; ring
  map_comul := by
    intro i j n h x; subst h
    simp [prodLineSplit, prodSplitTwo, prodLineGNF, prodComul_apply, mul_idemFst, mul_idemSnd,
      TensorProduct.tmul_smul, TensorProduct.smul_tmul', smul_smul, pow_add, wTwo]
    ring_nf
  map_one := by simp [prodLineSplit, prodSplitTwo, prodLineGNF]
  counit_map := by intro x; simp [prodLineSplit, prodSplitTwo, prodLineGNF]
  map_star := by intros; rfl
  map_ω := by
    intros
    simp [prodLineSplit, prodSplitTwo, prodSplittingTwo, prodSplitting_prepWitness, pow_succ]
    ring
  map_α := by
    intros
    simp [prodLineSplit, prodSplitTwo, prodSplittingTwo, prodSplitting_prepWitness, pow_succ]
    rw [mul_left_comm (wTwo ^ _) wTwo, ← mul_assoc, wTwoInv_mul_wTwo, one_mul]

/-- `Hom.map_w` at `prodHomTwo`: `w = ω₀(ε) = (1, 1)` of `prodSplit` goes to `w' = (2, 3)`
(`(2, 3) ≠ (1, 1)` is not stated). -/
theorem prodHomTwo_map_w :
    prodHomTwo.toFun 1 (prodLineSplit.splitting.ω 0 prodLineSplit.one) =
      prodSplitTwo.splitting.ω 0 prodSplitTwo.one ∧
      prodSplitTwo.splitting.ω 0 prodSplitTwo.one = wTwo ∧
      prodLineSplit.splitting.ω 0 prodLineSplit.one = (1, 1) :=
  ⟨SplitGNFAlgebra.Hom.map_w prodHomTwo, by simp [prodSplitTwo, prodSplittingTwo, prodLineGNF], rfl⟩

/-- `swapHom_prepWitness` is not the identity in degree `0`. -/
theorem swapHom_prepWitness_toFun_ne_id : swapHom_prepWitness.toFun 0 ≠ LinearMap.id := by
  intro h
  have h1 := congrArg Prod.fst (LinearMap.congr_fun h idemFst)
  simp [swapHom_prepWitness, idemFst] at h1

/-- Non-examples at the model: no endomorphism of `prodLineSplit` kills `e₁` in degree `0`
(it would not preserve `τ`), and none is `2 • Id` in degree `0` (it would not fix `ε`). -/
theorem prodLineSplit_hom_nonexamples (f : prodLineSplit.Hom prodLineSplit) :
    f.toFun 0 idemFst ≠ 0 ∧ f.toFun 0 ≠ (2 : ℚ) • LinearMap.id := by
  constructor
  · intro h
    have h1 := f.counit_map idemFst
    rw [h] at h1
    simp [prodLineSplit, prodLineGNF, idemFst] at h1
  · intro h
    have h1 := f.map_one
    rw [h] at h1
    have h2 := congrArg Prod.fst h1
    simp [prodLineSplit, prodLineGNF] at h2

/-- Every endomorphism of `prodLineSplit` sends, in degree `0`, `e₁`
to `e₁` or to `e₂` (an idempotent of `ℚ × ℚ` with `τ = 1`). -/
theorem prodLineSplit_hom_idemFst (f : prodLineSplit.Hom prodLineSplit) :
    f.toFun 0 idemFst = idemFst ∨ f.toFun 0 idemFst = idemSnd := by
  have hm := f.map_mul 0 0 0 rfl idemFst idemFst
  have hc := f.counit_map idemFst
  simp only [prodLineSplit, prodLineGNF, LinearMap.mul'_apply] at hm hc
  rw [show idemFst * idemFst = idemFst by ext <;> simp [idemFst]] at hm
  generalize f.toFun 0 idemFst = x at hm hc
  simp only [Prod.ext_iff, Prod.fst_mul, Prod.snd_mul, LinearMap.add_apply, LinearMap.fst_apply,
    LinearMap.snd_apply, idemFst_fst, idemFst_snd, idemSnd_fst, idemSnd_snd] at hm hc ⊢
  have h1 : x.1 * (x.1 - 1) = 0 := by rw [mul_sub, mul_one, ← hm.1, sub_self]
  have h2 : x.2 * (x.2 - 1) = 0 := by rw [mul_sub, mul_one, ← hm.2, sub_self]
  rcases mul_eq_zero.1 h1 with h1 | h1 <;> rcases mul_eq_zero.1 h2 with h2 | h2
  · exfalso; linarith
  · right; constructor <;> linarith
  · left; constructor <;> linarith
  · exfalso; linarith

end GNFSanity

open TensorProduct

noncomputable section

namespace QT.Witnesses.AlgebraicTopology.TQFT.JAlgebra.GNF

open GNFSanity

/-- The modular splitting `ω = 2·`, `α = ½·` of the line algebra `ℚ[x]` (`w = 2x`). -/
def lineSplittingTwo : GNFAlgebra.ModularSplitting lineGNF where
  ω _ := (2 : ℚ) • LinearMap.id
  α _ := (2⁻¹ : ℚ) • LinearMap.id
  ω_mul := by intros; simp [lineGNF]; ring
  α_mul := by intros; simp [lineGNF]; ring
  comul_ω := by intros; simp [lineGNF, ← TensorProduct.tmul_smul]
  comul_α := by intros; simp [lineGNF, ← TensorProduct.tmul_smul]
  α_ω := by
    intros
    simp only [LinearMap.smul_apply, LinearMap.id_coe, id_eq, smul_eq_mul, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, inv_mul_cancel_left₀]

/-- The split GNF*-algebra `ℚ[x]` with the splitting `ω = 2·`, `α = ½·`. -/
def lineSplitTwo : SplitGNFAlgebra ℚ (fun _ => ℚ) where
  toGNFAlgebra := lineGNF
  splitting := lineSplittingTwo

/-- The isomorphism `xⁱ ↦ 2ⁱ xⁱ` of split GNF*-algebras from `(ℚ[x], ·x⁻¹, ·x)` to
`(ℚ[x], ½·, 2·)`. -/
def lineHomTwo : lineSplit.Hom lineSplitTwo where
  toFun i := ((2 : ℚ) ^ i) • LinearMap.id
  map_mul := by intro i j n h a b; subst h; simp [lineSplit, lineSplitTwo, lineGNF]; ring
  map_comul := by
    intro i j n h x; subst h
    simp [lineSplit, lineSplitTwo, lineGNF, pow_add]
    rw [tmul_eq_one_tmul, mul_assoc]
  map_one := by simp [lineSplit, lineSplitTwo, lineGNF]
  counit_map := by intro x; simp [lineSplit, lineSplitTwo, lineGNF]
  map_star := by intros; simp [lineSplit, lineSplitTwo, lineGNF]
  map_ω := by intros; simp [lineSplit, lineSplitTwo, lineSplittingTwo, pow_succ]; ring
  map_α := by intros; simp [lineSplit, lineSplitTwo, lineSplittingTwo, pow_succ]; ring

/-- `lineHomTwo` is not the identity: it doubles `A₁`. -/
theorem lineHomTwo_one : lineHomTwo.toFun 1 1 = 2 := by simp [lineHomTwo]

end QT.Witnesses.AlgebraicTopology.TQFT.JAlgebra.GNF

