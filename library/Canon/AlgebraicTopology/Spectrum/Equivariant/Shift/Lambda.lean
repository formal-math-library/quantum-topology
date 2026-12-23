import Canon.AlgebraicTopology.Spectrum.Equivariant.Shift.Object

universe u

namespace OrthogonalSpectrum.ShiftBuild

open CategoryTheory OnePoint

/-- The permutation `1_a ⊕ ρ` of `Fin c`, `a + b = c`. -/
def blockPermRight {a b c : ℕ} (h : a + b = c) (ρ : Equiv.Perm (Fin b)) : Equiv.Perm (Fin c) :=
  (finSumFinEquiv.trans (finCongr h)).permCongr (Equiv.sumCongr 1 ρ)

/-- The permutation matrix of `1_a ⊕ ρ` is the block sum of the unit and the permutation
matrix of `ρ`. -/
theorem permOrth_blockPermRight {a b c : ℕ} (h : a + b = c) (ρ : Equiv.Perm (Fin b)) :
    permOrth (blockPermRight h ρ) = blockOrth h 1 (permOrth ρ) := by
  subst h
  apply Subtype.ext
  ext i j
  obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
  obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective j
  rcases i with i | i <;> rcases j with j | j <;>
    simp [blockPermRight, permOrth, blockOrth, blockSum, PEquiv.toMatrix_apply, Matrix.one_apply,
      Equiv.permCongr_apply] <;> simp [Fin.ext_iff] <;> omega

/-- The coordinates of `1_a ⊕ ρ`: fixed below `a`, `ρ` above. -/
theorem blockPermRight_val {a b c : ℕ} (h : a + b = c) (ρ : Equiv.Perm (Fin b)) (i : Fin c) :
    (blockPermRight h ρ i : ℕ) =
      if hi : (i : ℕ) < a then (i : ℕ)
      else a + (ρ ⟨i - a, by have := i.isLt; omega⟩ : ℕ) := by
  subst h
  obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
  rcases i with i | i <;> simp [blockPermRight, Equiv.permCongr_apply]

/-- The swap of `ℝᵐ ⊕ ℝᵖ`, on coordinates: `j ↦ j + m` below `p`, `j ↦ j - p` above. -/
def swapPerm (m p : ℕ) : Equiv.Perm (Fin (m + p)) :=
  (finCongr (Nat.add_comm m p)).trans finAddFlip

/-- The coordinates of the swap `swapPerm m p`. -/
theorem swapPerm_val (m p : ℕ) (j : Fin (m + p)) :
    (swapPerm m p j : ℕ) = if (j : ℕ) < p then (j : ℕ) + m else (j : ℕ) - p := by
  obtain ⟨j, rfl⟩ := (finCongr (Nat.add_comm m p)).symm.surjective j
  obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective j
  rcases j with j | j <;> simp [swapPerm]
  omega

/-- Reading `(w, v)` through the swap gives `(v, w)`: `(v, w) ∘ swap = (w, v)`. -/
theorem append_comp_swapPerm {m p : ℕ} (v : Fin m → ℝ) (w : Fin p → ℝ) :
    Fin.append v w ∘ swapPerm m p = Fin.append w v ∘ finCongr (Nat.add_comm m p) := by
  funext j
  obtain ⟨j, rfl⟩ := (finCongr (Nat.add_comm m p)).symm.surjective j
  obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective j
  rcases j with j | j <;> simp [swapPerm]

/-- The shift permutation `1 ⊕ τ_{ℝᵐ,ℝᵖ}` is `1_n ⊕ swap`. -/
theorem blockOrth_one_swapPerm {n p k : ℕ} (h : n + p = k) (m : ℕ) :
    blockOrth (by omega : n + (m + p) = k + m) 1 (permOrth (swapPerm m p)) =
      permOrth (shiftPerm h m) := by
  rw [← permOrth_blockPermRight]
  congr 1
  ext i
  simp only [blockPermRight_val, shiftPerm_val, swapPerm_val]
  split_ifs <;> omega

variable (X : OrthogonalSpectrum.{u}) (m : ℕ)

/-- The structure map read along `a = b` on the sphere coordinates. -/
theorem σ_cast {n a b c : ℕ} (e : a = b) (h : n + a = c) (h' : n + b = c) (x : X.X n)
    (u : Fin a → ℝ) :
    X.σ n a c h x (u : OnePoint (Fin a → ℝ)) =
      X.σ n b c h' x ((u ∘ finCongr e.symm : Fin b → ℝ) : OnePoint (Fin b → ℝ)) := by
  subst e
  rfl

/-- A coordinate permutation `π` of `ℝᵇ` passes out of `X.σ` as `1 ⊕ π`. -/
theorem σ_comp_perm {n b c : ℕ} (h : n + b = c) (π : Equiv.Perm (Fin b)) (x : X.X n)
    (u : Fin b → ℝ) :
    X.σ n b c h x ((u ∘ π : Fin b → ℝ) : OnePoint (Fin b → ℝ)) =
      X.act c (blockOrth h 1 (permOrth π)) (X.σ n b c h x (u : OnePoint (Fin b → ℝ))) := by
  have e := X.σ_equivariant n b c h 1 (permOrth π) (blockOrth h 1 (permOrth π)) rfl x u
  rw [X.act_one] at e
  rw [← e, ← Matrix.permMatrix_mulVec]
  rfl

/-- The square of `λ` and the structure maps, on representatives:
`σ(σ(x, w), v) = (1 ⊕ τ) σ(σ(x, v), w)`. -/
theorem lambda_σ (n p k : ℕ) (h : n + p = k) (x : X.X n) (v : OnePoint (Fin m → ℝ))
    (w : OnePoint (Fin p → ℝ)) :
    X.σ k m (k + m) rfl (X.σ n p k h x w) v =
      shiftσ X m n p k h (X.σ n m (n + m) rfl x v) w := by
  induction v using OnePoint.rec with
  | infty => rw [X.σ_infty, shiftσ, X.σ_infty, X.σ_base, X.act_base]
  | coe v =>
    induction w using OnePoint.rec with
    | infty => rw [X.σ_infty, X.σ_base, shiftσ, X.σ_infty, X.act_base]
    | coe w =>
      rw [X.σ_assoc, shiftσ, X.σ_assoc, σ_cast X (Nat.add_comm p m) _ (by omega),
        ← append_comp_swapPerm, σ_comp_perm, blockOrth_one_swapPerm h m]

/-- `λ^m_X : X ∧ Sᵐ → sh_m X` (3.1.23) is a morphism of orthogonal spectra with levels
`lambdaFun` (`LambdaStatement`, for every `X` and `m`).
See more: Schwede, Global homotopy theory, (3.1.23).
Catalogue: ht-con-comparison-morphism-v-x-x-s-v-sh-v-x. -/
theorem lambdaStatement : LambdaStatement X m := fun hS hT =>
  { continuous_f := fun n => continuous_quot_lift _ (X.lambda n m (n + m) rfl).continuous
    f_base := fun n => X.σ_infty n m (n + m) rfl (X.base n)
    f_act := fun n A z => by
      induction z using Quot.ind with
      | mk q => exact σ_act_left X rfl A q.1 q.2
    f_σ := fun n p k h z w => by
      induction z using Quot.ind with
      | mk q => exact lambda_σ X m n p k h q.1 q.2 w }

end OrthogonalSpectrum.ShiftBuild

namespace OrthogonalSpectrum.ShiftBuild

open CategoryTheory OnePoint

/-- The levels `(f_{n+m})ₙ` of `sh_m f` satisfy the conditions of a morphism. -/
theorem shiftMap_homFields {X Y : OrthogonalSpectrum.{u}} (m : ℕ) (f : X ⟶ Y)
    (hX : ShiftAxioms X m) (hY : ShiftAxioms Y m) :
    HomFields (shift hX) (shift hY) (fun n => f.f (n + m)) where
  continuous_f n := f.continuous_f (n + m)
  f_base n := f.f_base (n + m)
  f_act n A x := f.f_act (n + m) _ x
  f_σ n p k h x v := by
    change f.f (k + m) (X.act _ _ (X.σ _ _ _ _ x v)) = Y.act _ _ (Y.σ _ _ _ _ (f.f _ x) v)
    rw [f.f_act]
    exact congrArg (Y.act _ _) (f.f_σ (n + m) p (k + m) _ x v)

/-- The levels of `f ∧ Sᵐ` satisfy the conditions of a morphism. -/
theorem smashMap_homFields {X Y : OrthogonalSpectrum.{u}} (m : ℕ) (f : X ⟶ Y)
    (tX : SmashAxioms X m) (tY : SmashAxioms Y m) :
    HomFields (smashSphere tX) (smashSphere tY) (smashMapFun m f) where
  continuous_f n := continuous_quot_lift _
    (continuous_quot_mk.comp ((f.continuous_f n).prodMap continuous_id))
  f_base _ := Quot.sound ⟨Or.inr rfl, Or.inr rfl⟩
  f_act n A := Quot.ind fun q => congrArg (Quot.mk _) (Prod.ext (f.f_act n A q.1) rfl)
  f_σ n p k h := Quot.ind fun q v => congrArg (Quot.mk _) (Prod.ext (f.f_σ n p k h q.1 v) rfl)

/-- `λ^m` commutes with morphisms on levels: `λ^m_Y ∘ (f ∧ Sᵐ) = f_{n+m} ∘ λ^m_X`. -/
theorem lambdaFun_natural {X Y : OrthogonalSpectrum.{u}} (m : ℕ) (f : X ⟶ Y) (n : ℕ)
    (z : SmashLevel X m n) :
    lambdaFun Y m n (smashMapFun m f n z) = f.f (n + m) (lambdaFun X m n z) := by
  induction z using Quot.ind with
  | mk q => exact (f.f_σ n m (n + m) rfl q.1 q.2).symm

/-- `sh_m`, `- ∧ Sᵐ` act on morphisms and `λ^m` is natural (`NaturalityStatement`).
See more: Schwede, Global homotopy theory, (3.1.23).
Catalogue: ht-con-comparison-morphism-v-x-x-s-v-sh-v-x. -/
theorem naturalityStatement (X : OrthogonalSpectrum.{u}) (m : ℕ) : NaturalityStatement X m :=
  fun _ f hX hY tX tY =>
    ⟨shiftMap_homFields m f hX hY, smashMap_homFields m f tX tY, lambdaFun_natural m f⟩

/-- The level of `λ^m_X` on `x ∧ v` is `OrthogonalSpectrum.lambda`. -/
theorem lambdaFun_mk (X : OrthogonalSpectrum.{u}) (m n : ℕ) (x : X.X n)
    (v : OnePoint (Fin m → ℝ)) :
    lambdaFun X m n (SmashProduct.mk _ _ x v) = X.lambda n m (n + m) rfl (x, v) :=
  rfl

/-- Two morphisms of orthogonal spectra with the same levels are equal. -/
theorem hom_ext' {Y Z : OrthogonalSpectrum.{u}} {a b : Y ⟶ Z} (h : a.f = b.f) : a = b := by
  change MatrixGroupSpectrum.Hom Y Z at a b
  cases a
  cases b
  cases h
  rfl

end OrthogonalSpectrum.ShiftBuild

namespace OrthogonalSpectrum.ShiftBuild

open CategoryTheory OnePoint OrthogonalSpectrum OrthogonalSpectrum.ShiftBuild

/-- `1 ⊕ τ_{ℝᵐ,ℝ^q}` carries `(1_n ⊕ R) ⊕ 1_q` to `1_{n+q} ⊕ R`, on matrices. -/
theorem blockSum_conj_mid (n q m : ℕ) (R : Matrix (Fin m) (Fin m) ℝ) :
    (blockSum (k := n + q + m) (by omega)
        (blockSum (k := n + m) rfl (1 : Matrix (Fin n) (Fin n) ℝ) R)
        (1 : Matrix (Fin q) (Fin q) ℝ)).submatrix
      (shiftPerm (n := n) (p := q) rfl m) (shiftPerm (n := n) (p := q) rfl m) =
      blockSum rfl (1 : Matrix (Fin (n + q)) (Fin (n + q)) ℝ) R := by
  ext i j
  obtain ⟨i, rfl⟩ := (layoutTarget (n := n) (p := q) rfl m).symm.surjective i
  obtain ⟨j, rfl⟩ := (layoutTarget (n := n) (p := q) rfl m).symm.surjective j
  rcases i with ((i | i) | i) <;> rcases j with ((j | j) | j) <;>
    simp [blockSum, shiftPerm, layoutTarget, layoutSource, Matrix.one_apply] <;>
    (simp only [Fin.ext_iff, Fin.val_castAdd, Fin.val_natAdd]; omega)

/-- `1 ⊕ τ_{ℝᵐ,ℝ^q}` carries `(1_n ⊕ R) ⊕ 1_q` to `1_k ⊕ R`, in `O(k + m)`. -/
theorem permOrth_shiftPerm_conj_mid {n q k : ℕ} (h : n + q = k) (m : ℕ)
    (R : Matrix.orthogonalGroup (Fin m) ℝ) :
    permOrth (shiftPerm h m) * blockOrth (by omega : n + m + q = k + m) (blockOrth rfl 1 R) 1 =
      blockOrth rfl 1 R * permOrth (shiftPerm h m) := by
  subst h
  apply Subtype.ext
  simp only [Submonoid.coe_mul, permOrth, blockOrth, OneMemClass.coe_one]
  rw [PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv, ← blockSum_conj_mid,
    Matrix.submatrix_submatrix]
  simp

variable {G : Type} [Group G] (X : GSpectrum.{u} G) {m : ℕ}
  (ρ : G →* Matrix.orthogonalGroup (Fin m) ℝ)

/-- Each `shiftGAct X ρ g` is a morphism `sh_m X.V ⟶ sh_m X.V`. -/
theorem shiftGAct_homFields (hS : ShiftAxioms X.V m) (g : G) :
    HomFields (shift hS) (shift hS) (shiftGAct X ρ g) where
  continuous_f n := (X.V.continuous_act (n + m)).comp
    (continuous_const.prodMk ((X.ρ g).continuous_f (n + m)))
  f_base n := by
    change X.V.act _ _ ((X.ρ g).f _ (X.V.base _)) = X.V.base _
    rw [(X.ρ g).f_base, X.V.act_base]
  f_act n A (x : X.V.X (n + m)) := by
    change X.V.act _ _ ((X.ρ g).f _ (X.V.act _ _ x)) = X.V.act _ _ (X.V.act _ _ ((X.ρ g).f _ x))
    rw [(X.ρ g).f_act, ← X.V.act_mul, ← X.V.act_mul, ← blockOrth_mul, ← blockOrth_mul, one_mul,
      mul_one, one_mul, mul_one]
  f_σ n p k h (x : X.V.X (n + m)) v := by
    change X.V.act (k + m) (blockOrth rfl 1 (ρ g)) ((X.ρ g).f (k + m)
        (X.V.act (k + m) (permOrth (shiftPerm h m)) (X.V.σ (n + m) p (k + m) _ x v))) =
      X.V.act (k + m) (permOrth (shiftPerm h m)) (X.V.σ (n + m) p (k + m) _
        (X.V.act (n + m) (blockOrth rfl 1 (ρ g)) ((X.ρ g).f (n + m) x)) v)
    rw [(X.ρ g).f_act, (X.ρ g).f_σ, σ_act_left, ← X.V.act_mul, ← X.V.act_mul,
      permOrth_shiftPerm_conj_mid h m (ρ g)]

/-- The unit of `G` acts trivially on `sh_V X`. -/
theorem shiftGAct_one (n : ℕ) (x : X.V.X (n + m)) : shiftGAct X ρ 1 n x = x := by
  unfold shiftGAct
  rw [map_one, blockOrth_one, X.V.act_one, X.ρ.map_one]
  rfl

/-- The rule `g ↦ shiftGAct X ρ g` is multiplicative. -/
theorem shiftGAct_mul (g h : G) (n : ℕ) (x : X.V.X (n + m)) :
    shiftGAct X ρ (g * h) n x = shiftGAct X ρ g n (shiftGAct X ρ h n x) := by
  unfold shiftGAct
  rw [(X.ρ g).f_act, ← X.V.act_mul, ← blockOrth_mul, one_mul, ← map_mul, X.ρ.map_mul]
  rfl

/-- `sh_V X` carries an action of `G` by morphisms (`GShiftStatement`); `G` has no topology.
See more: Schwede, Global homotopy theory, Construction 3.1.21, (3.1.22).
Catalogue: ht-con-shift-of-a-spectrum. -/
theorem gShiftStatement : GShiftStatement X ρ := fun hS =>
  ⟨shiftGAct_homFields X ρ hS, shiftGAct_one X ρ, shiftGAct_mul X ρ⟩

end OrthogonalSpectrum.ShiftBuild

namespace OrthogonalSpectrum.ShiftBuild

open CategoryTheory OnePoint OrthogonalSpectrum OrthogonalSpectrum.ShiftBuild

variable {G : Type} [Group G] (X : GSpectrum.{u} G) {m : ℕ}
  (ρ : G →* Matrix.orthogonalGroup (Fin m) ℝ)

/-- `v ↦ ρ(g) v` as a homeomorphism of `ℝᵐ`, with inverse `v ↦ ρ(g⁻¹) v`. -/
def mulVecHomeo (g : G) : (Fin m → ℝ) ≃ₜ (Fin m → ℝ) where
  toFun := (ρ g : Matrix (Fin m) (Fin m) ℝ).mulVec
  invFun := (ρ g⁻¹ : Matrix (Fin m) (Fin m) ℝ).mulVec
  left_inv v := by
    rw [Matrix.mulVec_mulVec, ← Submonoid.coe_mul, ← map_mul, inv_mul_cancel, map_one]
    exact Matrix.one_mulVec v
  right_inv v := by
    rw [Matrix.mulVec_mulVec, ← Submonoid.coe_mul, ← map_mul, mul_inv_cancel, map_one]
    exact Matrix.one_mulVec v
  continuous_toFun := Continuous.matrix_mulVec continuous_const continuous_id
  continuous_invFun := Continuous.matrix_mulVec continuous_const continuous_id

/-- Each `smashGAct X ρ g` is a morphism `X.V ∧ Sᵐ ⟶ X.V ∧ Sᵐ`. -/
theorem smashGAct_homFields (hT : SmashAxioms X.V m) (g : G) :
    HomFields (smashSphere hT) (smashSphere hT) (smashGAct X ρ g) where
  continuous_f n := continuous_quot_lift _ (continuous_quot_mk.comp
    (((X.ρ g).continuous_f n).prodMap (mulVecHomeo ρ g).onePointCongr.continuous))
  f_base n := congrArg (Quot.mk _) (Prod.ext ((X.ρ g).f_base n) rfl)
  f_act n A := Quot.ind fun q => congrArg (Quot.mk _) (Prod.ext ((X.ρ g).f_act n A q.1) rfl)
  f_σ n p k h := Quot.ind fun q w =>
    congrArg (Quot.mk _) (Prod.ext ((X.ρ g).f_σ n p k h q.1 w) rfl)

/-- The unit of `G` acts trivially on `X ∧ S^V`. -/
theorem smashGAct_one (n : ℕ) (z : SmashLevel X.V m n) : smashGAct X ρ 1 n z = z := by
  induction z using Quot.ind with
  | mk q =>
    obtain ⟨x, v⟩ := q
    have e : (ρ 1 : Matrix (Fin m) (Fin m) ℝ).mulVec = id := by
      funext w
      rw [map_one]
      exact Matrix.one_mulVec w
    change Quot.mk _ ((X.ρ 1).f n x, OnePoint.map (ρ 1 : Matrix (Fin m) (Fin m) ℝ).mulVec v) =
      Quot.mk _ (x, v)
    rw [e, OnePoint.map_id, X.ρ.map_one]
    rfl

/-- The rule `g ↦ smashGAct X ρ g` is multiplicative. -/
theorem smashGAct_mul (g h : G) (n : ℕ) (z : SmashLevel X.V m n) :
    smashGAct X ρ (g * h) n z = smashGAct X ρ g n (smashGAct X ρ h n z) := by
  induction z using Quot.ind with
  | mk q =>
    obtain ⟨x, v⟩ := q
    have e : (ρ (g * h) : Matrix (Fin m) (Fin m) ℝ).mulVec =
        (ρ g : Matrix (Fin m) (Fin m) ℝ).mulVec ∘ (ρ h : Matrix (Fin m) (Fin m) ℝ).mulVec := by
      funext w
      rw [map_mul, Submonoid.coe_mul, Function.comp_apply, Matrix.mulVec_mulVec]
    change Quot.mk _ ((X.ρ (g * h)).f n x,
        OnePoint.map (ρ (g * h) : Matrix (Fin m) (Fin m) ℝ).mulVec v) =
      Quot.mk _ ((X.ρ g).f n ((X.ρ h).f n x), OnePoint.map (ρ g : Matrix (Fin m) (Fin m) ℝ).mulVec
        (OnePoint.map (ρ h : Matrix (Fin m) (Fin m) ℝ).mulVec v))
    rw [e, X.ρ.map_mul]
    induction v using OnePoint.rec <;> rfl

/-- `X ∧ S^V` carries an action of `G` by morphisms (`GSmashStatement`); `G` has no topology.
See more: Schwede, Global homotopy theory, p. 238, prose before Construction 3.1.21 (case A = S^W
of Construction 3.1.19).
Catalogue: ht-con-suspension-and-loop-functor-by-a-representation-sphere. -/
theorem gSmashStatement : GSmashStatement X ρ := fun hT =>
  ⟨smashGAct_homFields X ρ hT, smashGAct_one X ρ, smashGAct_mul X ρ⟩

end OrthogonalSpectrum.ShiftBuild
