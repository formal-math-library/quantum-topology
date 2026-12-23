import Canon.AlgebraicTopology.Spectrum.Equivariant.HomotopyGroups
import Canon.Topology.Constructions.SmashProduct

universe u

noncomputable section

namespace OrthogonalSpectrum.ShiftBuild

open CategoryTheory OnePoint

/-- The block sum `A ⊕ B` of square matrices, on `Fin k` through `n + m = k`. -/
def blockSum {n m k : ℕ} (h : n + m = k) (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin m) (Fin m) ℝ) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.reindex (finSumFinEquiv.trans (finCongr h)) (finSumFinEquiv.trans (finCongr h))
    (Matrix.fromBlocks A 0 0 B)

/-- The block sum of two orthogonal matrices is orthogonal. -/
theorem blockSum_mem {n m k : ℕ} (h : n + m = k) (A : Matrix.orthogonalGroup (Fin n) ℝ)
    (B : Matrix.orthogonalGroup (Fin m) ℝ) :
    blockSum h A.1 B.1 ∈ Matrix.orthogonalGroup (Fin k) ℝ := by
  have hA := (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).1 A.2
  have hB := (Matrix.mem_orthogonalGroup_iff (Fin m) ℝ).1 B.2
  rw [Matrix.mem_orthogonalGroup_iff, blockSum, Matrix.transpose_reindex, Matrix.reindex_apply,
    Matrix.reindex_apply, Matrix.submatrix_mul_equiv, Matrix.fromBlocks_transpose,
    Matrix.fromBlocks_multiply]
  simp only [hA, hB, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
    Matrix.transpose_zero, Matrix.fromBlocks_one, Matrix.submatrix_one_equiv]

/-- The block sum `A ⊕ B ∈ O(k)` of `A ∈ O(n)` and `B ∈ O(m)`, `n + m = k`. -/
def blockOrth {n m k : ℕ} (h : n + m = k) (A : Matrix.orthogonalGroup (Fin n) ℝ)
    (B : Matrix.orthogonalGroup (Fin m) ℝ) : Matrix.orthogonalGroup (Fin k) ℝ :=
  ⟨blockSum h A.1 B.1, blockSum_mem h A B⟩

/-- The coordinates of `ℝ^{k+m}` read as `(ℝⁿ ⊕ ℝᵖ) ⊕ ℝᵐ` through `n + p = k`. -/
def layoutTarget {n p k : ℕ} (h : n + p = k) (m : ℕ) : Fin (k + m) ≃ (Fin n ⊕ Fin p) ⊕ Fin m :=
  (finCongr (by omega : k + m = n + p + m)).trans
    (finSumFinEquiv.symm.trans (Equiv.sumCongr finSumFinEquiv.symm (.refl _)))

/-- The coordinates of `ℝ^{k+m}` read as `(ℝⁿ ⊕ ℝᵐ) ⊕ ℝᵖ` through `n + p = k`. -/
def layoutSource {n p k : ℕ} (h : n + p = k) (m : ℕ) : Fin (k + m) ≃ (Fin n ⊕ Fin m) ⊕ Fin p :=
  (finCongr (by omega : k + m = n + m + p)).trans
    (finSumFinEquiv.symm.trans (Equiv.sumCongr finSumFinEquiv.symm (.refl _)))

/-- The permutation of `1_{ℝⁿ} ⊕ τ_{ℝᵐ,ℝᵖ}`: target coordinate `i` of `(ℝⁿ ⊕ ℝᵖ) ⊕ ℝᵐ` is
source coordinate `shiftPerm h m i` of `(ℝⁿ ⊕ ℝᵐ) ⊕ ℝᵖ`. -/
def shiftPerm {n p k : ℕ} (h : n + p = k) (m : ℕ) : Equiv.Perm (Fin (k + m)) :=
  (layoutTarget h m).trans (((Equiv.sumAssoc _ _ _).trans ((Equiv.sumCongr (.refl _)
    (Equiv.sumComm _ _)).trans (Equiv.sumAssoc _ _ _).symm)).trans (layoutSource h m).symm)

section Shift

variable (X : OrthogonalSpectrum.{u}) (m : ℕ)

/-- The `O(n)`-action on `(sh_m X)ₙ = X_{n+m}`: `A` acts as `A ⊕ 1_m`. -/
def shiftAct (n : ℕ) (A : Matrix.orthogonalGroup (Fin n) ℝ) (x : X.X (n + m)) : X.X (n + m) :=
  X.act (n + m) (blockOrth rfl A 1) x

/-- The structure map of `sh_m X`: `Xₙ₊ₘ ∧ Sᵖ → X_{(n+m)+p} → X_{k+m}`, `σ` followed by
`X(1_{ℝⁿ} ⊕ τ_{ℝᵐ,ℝᵖ})` (the opposite structure map `σ^X_{U,W⊕V}` of (3.1.22)). -/
def shiftσ (n p k : ℕ) (h : n + p = k) (x : X.X (n + m)) (v : OnePoint (Fin p → ℝ)) :
    X.X (k + m) :=
  X.act (k + m) (permOrth (shiftPerm h m)) (X.σ (n + m) p (k + m) (by omega) x v)

/-- The axioms of an orthogonal spectrum for the data `(X_{n+m}, shiftAct, shiftσ)`. -/
structure ShiftAxioms : Prop where
  act_one : ∀ n x, shiftAct X m n 1 x = x
  act_mul : ∀ n A B x, shiftAct X m n (A * B) x = shiftAct X m n A (shiftAct X m n B x)
  act_base : ∀ n A, shiftAct X m n A (X.base (n + m)) = X.base (n + m)
  continuous_act : ∀ n, Continuous fun p : Matrix.orthogonalGroup (Fin n) ℝ × X.X (n + m) =>
    shiftAct X m n p.1 p.2
  continuous_σ : ∀ n p k (h : n + p = k),
    Continuous fun q : X.X (n + m) × OnePoint (Fin p → ℝ) => shiftσ X m n p k h q.1 q.2
  σ_base : ∀ n p k h v, shiftσ X m n p k h (X.base (n + m)) v = X.base (k + m)
  σ_infty : ∀ n p k h x, shiftσ X m n p k h x ∞ = X.base (k + m)
  σ_zero : ∀ n x, shiftσ X m n 0 n rfl x ((0 : Fin 0 → ℝ) : OnePoint (Fin 0 → ℝ)) = x
  σ_assoc : ∀ n q p k l (h₁ : n + q = k) (h₂ : k + p = l) x (a : Fin q → ℝ) (b : Fin p → ℝ),
    shiftσ X m k p l h₂ (shiftσ X m n q k h₁ x a) b =
      shiftσ X m n (q + p) l (by omega) x (Fin.append a b : Fin (q + p) → ℝ)
  σ_equivariant : ∀ n q k (h : n + q = k) (A : Matrix.orthogonalGroup (Fin n) ℝ)
    (B : Matrix.orthogonalGroup (Fin q) ℝ) (C : Matrix.orthogonalGroup (Fin k) ℝ),
    (C : Matrix (Fin k) (Fin k) ℝ) = blockSum h A.1 B.1 → ∀ x v,
    shiftσ X m n q k h (shiftAct X m n A x) (OnePoint.map (B : Matrix (Fin q) (Fin q) ℝ).mulVec v)
      = shiftAct X m k C (shiftσ X m n q k h x v)

variable {X m} in
/-- The shift `sh_m X`, `(sh_m X)ₙ = X_{n+m}`, built from a proof of its axioms. -/
def shift (hX : ShiftAxioms X m) : OrthogonalSpectrum.{u} where
  X n := X.X (n + m)
  base n := X.base (n + m)
  act := shiftAct X m
  σ := shiftσ X m
  act_one := hX.act_one
  act_mul := hX.act_mul
  act_base := hX.act_base
  continuous_act := hX.continuous_act
  continuous_σ := hX.continuous_σ
  σ_base := hX.σ_base
  σ_infty := hX.σ_infty
  σ_zero := hX.σ_zero
  σ_assoc := hX.σ_assoc
  σ_equivariant := hX.σ_equivariant

/-- Every orthogonal spectrum has a shift `sh_m X`. -/
def ShiftStatement : Prop := ∀ (X : OrthogonalSpectrum.{u}) (m : ℕ), ShiftAxioms X m

end Shift

section Smash

variable (X : OrthogonalSpectrum.{u}) (m : ℕ)

/-- The level `(X ∧ Sᵐ)ₙ = Xₙ ∧ Sᵐ`, `Sᵐ` based at `∞`. -/
abbrev SmashLevel (n : ℕ) : Type u :=
  SmashProduct (X.base n) (∞ : OnePoint (Fin m → ℝ))

/-- The `O(n)`-action on `Xₙ ∧ Sᵐ`: `x ∧ v ↦ A x ∧ v`. -/
def smashAct (n : ℕ) (A : Matrix.orthogonalGroup (Fin n) ℝ) :
    SmashLevel X m n → SmashLevel X m n :=
  Quot.map (Prod.map (X.act n A) id) fun _ _ h =>
    ⟨h.1.imp (fun e => (congrArg (X.act n A) e).trans (X.act_base n A)) id,
      h.2.imp (fun e => (congrArg (X.act n A) e).trans (X.act_base n A)) id⟩

/-- The structure map of `X ∧ Sᵐ`: `(x ∧ v) ∧ w ↦ σ(x, w) ∧ v`. -/
def smashσ (n p k : ℕ) (h : n + p = k) (z : SmashLevel X m n) (w : OnePoint (Fin p → ℝ)) :
    SmashLevel X m k :=
  Quot.lift (fun q : X.X n × OnePoint (Fin m → ℝ) =>
    SmashProduct.mk (X.base k) (∞ : OnePoint (Fin m → ℝ)) (X.σ n p k h q.1 w) q.2)
    (fun q q' e => Quot.sound
      ⟨e.1.imp (fun e₁ => by rw [e₁, X.σ_base]) id,
        e.2.imp (fun e₂ => by rw [e₂, X.σ_base]) id⟩) z

/-- The axioms of an orthogonal spectrum for the data `(Xₙ ∧ Sᵐ, smashAct, smashσ)`. -/
structure SmashAxioms : Prop where
  act_one : ∀ n z, smashAct X m n 1 z = z
  act_mul : ∀ n A B z, smashAct X m n (A * B) z = smashAct X m n A (smashAct X m n B z)
  act_base : ∀ n A, smashAct X m n A (SmashProduct.base _ _) = SmashProduct.base _ _
  continuous_act : ∀ n, Continuous fun p : Matrix.orthogonalGroup (Fin n) ℝ × SmashLevel X m n =>
    smashAct X m n p.1 p.2
  continuous_σ : ∀ n p k (h : n + p = k),
    Continuous fun q : SmashLevel X m n × OnePoint (Fin p → ℝ) => smashσ X m n p k h q.1 q.2
  σ_base : ∀ n p k h v, smashσ X m n p k h (SmashProduct.base _ _) v = SmashProduct.base _ _
  σ_infty : ∀ n p k h z, smashσ X m n p k h z ∞ = SmashProduct.base _ _
  σ_zero : ∀ n z, smashσ X m n 0 n rfl z ((0 : Fin 0 → ℝ) : OnePoint (Fin 0 → ℝ)) = z
  σ_assoc : ∀ n q p k l (h₁ : n + q = k) (h₂ : k + p = l) z (a : Fin q → ℝ) (b : Fin p → ℝ),
    smashσ X m k p l h₂ (smashσ X m n q k h₁ z a) b =
      smashσ X m n (q + p) l (by omega) z (Fin.append a b : Fin (q + p) → ℝ)
  σ_equivariant : ∀ n q k (h : n + q = k) (A : Matrix.orthogonalGroup (Fin n) ℝ)
    (B : Matrix.orthogonalGroup (Fin q) ℝ) (C : Matrix.orthogonalGroup (Fin k) ℝ),
    (C : Matrix (Fin k) (Fin k) ℝ) = blockSum h A.1 B.1 → ∀ z v,
    smashσ X m n q k h (smashAct X m n A z) (OnePoint.map (B : Matrix (Fin q) (Fin q) ℝ).mulVec v)
      = smashAct X m k C (smashσ X m n q k h z v)

variable {X m} in
/-- The suspension `X ∧ Sᵐ`, `(X ∧ Sᵐ)ₙ = Xₙ ∧ Sᵐ`, built from a proof of its axioms. -/
def smashSphere (hX : SmashAxioms X m) : OrthogonalSpectrum.{u} where
  X := SmashLevel X m
  base _ := SmashProduct.base _ _
  act := smashAct X m
  σ := smashσ X m
  act_one := hX.act_one
  act_mul := hX.act_mul
  act_base := hX.act_base
  continuous_act := hX.continuous_act
  continuous_σ := hX.continuous_σ
  σ_base := hX.σ_base
  σ_infty := hX.σ_infty
  σ_zero := hX.σ_zero
  σ_assoc := hX.σ_assoc
  σ_equivariant := hX.σ_equivariant

/-- Every orthogonal spectrum has a suspension `X ∧ Sᵐ`. -/
def SmashStatement : Prop := ∀ (X : OrthogonalSpectrum.{u}) (m : ℕ), SmashAxioms X m

end Smash

/-- The conditions for levelwise maps `f n : Y.X n → Z.X n` to be a morphism `Y ⟶ Z`. -/
structure HomFields (Y Z : OrthogonalSpectrum.{u}) (f : ∀ n, Y.X n → Z.X n) : Prop where
  continuous_f : ∀ n, Continuous (f n)
  f_base : ∀ n, f n (Y.base n) = Z.base n
  f_act : ∀ n A x, f n (Y.act n A x) = Z.act n A (f n x)
  f_σ : ∀ n p k h x v, f k (Y.σ n p k h x v) = Z.σ n p k h (f n x) v

/-- The morphism `Y ⟶ Z` with levels `f`, built from a proof of its conditions. -/
def HomFields.hom {Y Z : OrthogonalSpectrum.{u}} {f : ∀ n, Y.X n → Z.X n}
    (hf : HomFields Y Z f) : Y ⟶ Z :=
  ⟨f, hf.continuous_f, hf.f_base, hf.f_act, hf.f_σ⟩

section Lambda

variable (X : OrthogonalSpectrum.{u}) (m : ℕ)

/-- The level `n` of `λ^m_X`: `OrthogonalSpectrum.lambda`, `σ_{n,m} : Xₙ ∧ Sᵐ → X_{n+m}`, descended
to the smash product. -/
def lambdaFun (n : ℕ) : SmashLevel X m n → X.X (n + m) :=
  Quot.lift (X.lambda n m (n + m) rfl) fun q q' e => by
    have key : ∀ r : X.X n × OnePoint (Fin m → ℝ), (r.1 = X.base n ∨ r.2 = ∞) →
        X.lambda n m (n + m) rfl r = X.base (n + m) := fun r hr => by
      rcases hr with hr | hr
      · exact (congrArg (fun y => X.σ n m (n + m) rfl y r.2) hr).trans (X.σ_base _ _ _ _ _)
      · exact (congrArg (X.σ n m (n + m) rfl r.1) hr).trans (X.σ_infty _ _ _ _ _)
    exact (key q e.1).trans (key q' e.2).symm

/-- `λ^m_X : X ∧ Sᵐ → sh_m X` (3.1.23) is a morphism of orthogonal spectra with levels
`lambdaFun`. -/
def LambdaStatement : Prop :=
  ∀ (hS : ShiftAxioms X m) (hT : SmashAxioms X m),
    HomFields (smashSphere hT) (shift hS) (lambdaFun X m)

variable {X} in
/-- The level `n` of `f ∧ Sᵐ : X ∧ Sᵐ → Y ∧ Sᵐ`: `x ∧ v ↦ f x ∧ v`. -/
def smashMapFun {Y : OrthogonalSpectrum.{u}} (f : X ⟶ Y) (n : ℕ) :
    SmashLevel X m n → SmashLevel Y m n :=
  Quot.map (Prod.map (f.f n) id) fun _ _ h =>
    ⟨h.1.imp (fun e => (congrArg (f.f n) e).trans (f.f_base n)) id,
      h.2.imp (fun e => (congrArg (f.f n) e).trans (f.f_base n)) id⟩

/-- `sh_m` and `- ∧ Sᵐ` act on morphisms, and `λ^m` is natural in `X` (Schwede, (3.1.23)):
for `f : X ⟶ Y`, `sh_m f = (f_{n+m})ₙ` and `f ∧ Sᵐ` are morphisms and
`λ^m_Y ∘ (f ∧ Sᵐ) = sh_m f ∘ λ^m_X`. -/
def NaturalityStatement : Prop :=
  ∀ (Y : OrthogonalSpectrum.{u}) (f : X ⟶ Y) (hX : ShiftAxioms X m) (hY : ShiftAxioms Y m)
    (tX : SmashAxioms X m) (tY : SmashAxioms Y m),
    HomFields (shift hX) (shift hY) (fun n => f.f (n + m)) ∧
      HomFields (smashSphere tX) (smashSphere tY) (smashMapFun m f) ∧
      ∀ n z, lambdaFun Y m n (smashMapFun m f n z) = f.f (n + m) (lambdaFun X m n z)

end Lambda

section Twist

variable (X : OrthogonalSpectrum.{u}) (k m : ℕ)

/-- The level `n` of `τ_{k,m} : sh_k (sh_m X) → sh_m (sh_k X)`: `OrthogonalSpectrum.twist`,
`X(1 ⊕ τ_{ℝᵏ,ℝᵐ})`, read from `X_{n+k+m}` to `X_{n+m+k}`. -/
def tauFun (n : ℕ) (x : X.X (n + k + m)) : X.X (n + m + k) :=
  cast (congrArg X.X (by omega)) (X.twist n k m (cast (congrArg X.X (by omega)) x))

/-- `τ_{k,m} : sh_k (sh_m X) ≅ sh_m (sh_k X)` (3.1.26): `tauFun X k m` and `tauFun X m k` are
mutually inverse morphisms. -/
def TwistStatement : Prop :=
  ∀ (hm : ShiftAxioms X m) (hk : ShiftAxioms X k) (hmk : ShiftAxioms (shift hm) k)
    (hkm : ShiftAxioms (shift hk) m),
    HomFields (shift hmk) (shift hkm) (tauFun X k m) ∧
      HomFields (shift hkm) (shift hmk) (tauFun X m k) ∧
      (∀ n x, tauFun X m k n (tauFun X k m n x) = x) ∧
      ∀ n x, tauFun X k m n (tauFun X m k n x) = x

end Twist

section Equivariant

variable {G : Type} [Group G] (X : GSpectrum.{u} G) {m : ℕ}
  (ρ : G →* Matrix.orthogonalGroup (Fin m) ℝ)

/-- The `G`-action on `(sh_V X)ₙ = X_{n+m}`, `V = (ℝᵐ, ρ)`: `x ↦ X(1 ⊕ ρ g)(g · x)`. -/
def shiftGAct (g : G) (n : ℕ) (x : X.V.X (n + m)) : X.V.X (n + m) :=
  X.V.act (n + m) (blockOrth rfl 1 (ρ g)) ((X.ρ g).f (n + m) x)

/-- The `G`-action on `(X ∧ S^V)ₙ = Xₙ ∧ S^V`: `x ∧ v ↦ g x ∧ ρ(g) v`. -/
def smashGAct (g : G) (n : ℕ) : SmashLevel X.V m n → SmashLevel X.V m n :=
  Quot.map (Prod.map ((X.ρ g).f n) (OnePoint.map ((ρ g : Matrix (Fin m) (Fin m) ℝ).mulVec)))
    fun _ _ h =>
      ⟨h.1.imp (fun e => (congrArg ((X.ρ g).f n) e).trans ((X.ρ g).f_base n)) (by
          intro e; change OnePoint.map _ _ = ∞; rw [e]; rfl),
        h.2.imp (fun e => (congrArg ((X.ρ g).f n) e).trans ((X.ρ g).f_base n)) (by
          intro e; change OnePoint.map _ _ = ∞; rw [e]; rfl)⟩

/-- `sh_V X` carries an action of `G` by morphisms of orthogonal spectra: each `shiftGAct ρ g` is
a morphism and the rule is an action. `G` has no topology and `ρ` need not be continuous, so
this is not an orthogonal `G`-spectrum for a compact Lie group `G` in the sense of the source. -/
def GShiftStatement : Prop :=
  ∀ hS : ShiftAxioms X.V m, (∀ g, HomFields (shift hS) (shift hS) (shiftGAct X ρ g)) ∧
    (∀ n x, shiftGAct X ρ 1 n x = x) ∧
    ∀ g h n x, shiftGAct X ρ (g * h) n x = shiftGAct X ρ g n (shiftGAct X ρ h n x)

/-- `X ∧ S^V` carries an action of `G` by morphisms of orthogonal spectra: each `smashGAct ρ g`
is a morphism and the rule is an action. `G` has no topology and `ρ` need not be continuous, so
this is not an orthogonal `G`-spectrum for a compact Lie group `G` in the sense of the source. -/
def GSmashStatement : Prop :=
  ∀ hT : SmashAxioms X.V m, (∀ g, HomFields (smashSphere hT) (smashSphere hT) (smashGAct X ρ g)) ∧
    (∀ n z, smashGAct X ρ 1 n z = z) ∧
    ∀ g h n z, smashGAct X ρ (g * h) n z = smashGAct X ρ g n (smashGAct X ρ h n z)

/-- `λ^V_X` commutes with the actions of `G` (no continuity in `g` is asked). -/
def LambdaGStatement : Prop :=
  ∀ g n z, lambdaFun X.V m n (smashGAct X ρ g n z) = shiftGAct X ρ g n (lambdaFun X.V m n z)

/-- `τ_{k,V}` commutes with the actions of `G`, `ℝᵏ` carrying the trivial action. -/
def TwistGStatement (k : ℕ) : Prop :=
  ∀ g n (x : X.V.X (n + k + m)),
    tauFun X.V k m n (X.V.act (n + k + m) (blockOrth rfl 1 (ρ g)) ((X.ρ g).f (n + k + m) x)) =
      X.V.act (n + m + k) (blockOrth rfl
        (blockOrth rfl (1 : Matrix.orthogonalGroup (Fin n) ℝ) (ρ g))
        (1 : Matrix.orthogonalGroup (Fin k) ℝ))
        ((X.ρ g).f (n + m + k) (tauFun X.V k m n x))

end Equivariant

end OrthogonalSpectrum.ShiftBuild
