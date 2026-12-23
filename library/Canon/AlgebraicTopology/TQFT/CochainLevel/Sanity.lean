import Canon.AlgebraicTopology.TQFT.CochainLevel
import Mathlib.Algebra.Homology.Double
import Mathlib.Algebra.Homology.HomotopyCategory
import Mathlib.Algebra.Homology.Linear
import Mathlib.LinearAlgebra.Dimension.Constructions

open CategoryTheory CochainComplex.HomComplex Simplicial

noncomputable section

section OddBracket

variable {A B V : Type*} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
  [AddCommGroup V] [Module ℂ V] (m : A →ₗ[ℂ] B →ₗ[ℂ] V)

/-- The odd bracket is symmetric (a super-bracket of two odd elements). -/
theorem superVirasoroOddBracket_symm (x y : A × B) :
    superVirasoroOddBracket m x y = superVirasoroOddBracket m y x := by
  simp [superVirasoroOddBracket, add_comm]

/-- Sections of `L₁` anticommute among themselves: their bracket is zero. -/
theorem superVirasoroOddBracket_inl_inl (a a' : A) :
    superVirasoroOddBracket m (a, 0) (a', 0) = 0 := by
  simp [superVirasoroOddBracket]

/-- On `Γ(L₁) ⊗ Γ(L₂)` the bracket is the product `(s₁, s₂) ↦ s₁ s₂`. -/
theorem superVirasoroOddBracket_inl_inr (a : A) (b : B) :
    superVirasoroOddBracket m (a, 0) (0, b) = m a b := by
  simp [superVirasoroOddBracket]

/-- For trivial bundles with the multiplication pairing, the section product is the pointwise
product of functions. -/
theorem sectionPairing_mul {ι : Type*} (f g : ι → ℂ) :
    sectionPairing (L₁ := fun _ ↦ ℂ) (L₂ := fun _ ↦ ℂ) (T := fun _ ↦ ℂ)
      (fun _ ↦ LinearMap.mul ℂ ℂ) f g = f * g := by
  ext x; simp [sectionPairing]

end OddBracket

section N1

/-- The scalar N=1 theory on one object: `H = ℂ`, `U = 𝟙`, `D_v = v • 𝟙`, `G_σ = σ • 𝟙`, with
holomorphic sections over the cobordism having equal boundary values; `G_σ² = D_{σ²}` holds. -/
theorem n1_scalar : ∃ T : N1SuperconformalTheory (fun _ _ : Unit ↦ Unit) (fun _ _ ↦ ())
    (fun _ : Unit ↦ ℝ) (fun _ : Unit ↦ ℝ) (fun _ ↦ LinearMap.mul ℝ ℝ) (fun _ ↦ 0) (fun _ ↦ 0)
    (fun _ ↦ {σ | σ.1 = σ.2}) (fun _ ↦ ModuleCat.of ℂ ℂ), ∀ σ : ℝ, T.G () σ = (σ : ℂ) • 𝟙 _ :=
  ⟨{ U := fun _ ↦ 𝟙 _
     U_glue := fun _ _ ↦ (Category.comp_id _).symm
     D := fun _ ↦ LinearMap.toSpanSingleton ℝ _ (𝟙 _)
     G := fun _ ↦ LinearMap.toSpanSingleton ℝ _ (𝟙 _)
     G_comp_G := fun _ σ ↦ by
       simp only [LinearMap.toSpanSingleton_apply, LinearMap.mul_apply', ← Complex.coe_smul,
         Linear.smul_comp, Linear.comp_smul, Category.id_comp, smul_smul, Complex.ofReal_mul]
     D_br := fun _ v w ↦ by
       simp only [LinearMap.zero_apply, map_zero, LinearMap.toSpanSingleton_apply,
         ← Complex.coe_smul, Linear.comp_smul, Category.comp_id, smul_smul, mul_comm, sub_self]
     D_G := fun _ v σ ↦ by
       simp only [LinearMap.zero_apply, map_zero, LinearMap.toSpanSingleton_apply,
         ← Complex.coe_smul, Linear.comp_smul, Category.comp_id, smul_smul, mul_comm, sub_self]
     U_comp_G := fun _ σ (h : σ.1 = σ.2) ↦ by simp only [h, Category.id_comp, Category.comp_id] },
    fun σ ↦ (Complex.coe_smul σ _).symm⟩

variable {Obj : Type*} {Cob : Obj → Obj → Type*}
  {glue : ∀ {a b c : Obj}, Cob a b → Cob b c → Cob a c}
  {Sec Vect : Obj → Type*} [∀ S, AddCommGroup (Sec S)] [∀ S, Module ℝ (Sec S)]
  [∀ S, AddCommGroup (Vect S)] [∀ S, Module ℝ (Vect S)] {sq : ∀ S, Sec S →ₗ[ℝ] Sec S →ₗ[ℝ] Vect S}
  {br : ∀ S, Vect S →ₗ[ℝ] Vect S →ₗ[ℝ] Vect S} {act : ∀ S, Vect S →ₗ[ℝ] Sec S →ₗ[ℝ] Sec S}
  {bdry : ∀ {a b : Obj}, Cob a b → Set (Sec a × Sec b)} {H : Obj → ModuleCat.{0} ℂ}

/-- If every pair of boundary sections bounds a holomorphic section over `W`, intertwining with
`σ₀ = 0` forces `U_W ∘ G_σ = 0` for every `σ`. -/
theorem n1_U_comp_G_eq_zero (T : N1SuperconformalTheory Cob glue Sec Vect sq br act bdry H)
    {a b : Obj} (W : Cob a b) (hW : bdry W = Set.univ) (σ : Sec b) : T.U W ≫ T.G b σ = 0 := by
  have h := T.U_comp_G W (0, σ) (by rw [hW]; trivial)
  simpa using h

/-- Where the bracket of two elements of the even part vanishes, their operators commute. -/
theorem n1_D_comm_of_br_eq_zero (T : N1SuperconformalTheory Cob glue Sec Vect sq br act bdry H)
    (S : Obj) (v w : Vect S) (h : br S v w = 0) : T.D S w ≫ T.D S v = T.D S v ≫ T.D S w := by
  have e := T.D_br S v w
  rw [h, map_zero] at e
  exact sub_eq_zero.mp e.symm

/-- Where an element of the even part acts by zero on a section, its operator commutes with the
supercharge of that section. -/
theorem n1_D_comm_G_of_act_eq_zero (T : N1SuperconformalTheory Cob glue Sec Vect sq br act bdry H)
    (S : Obj) (v : Vect S) (σ : Sec S) (h : act S v σ = 0) :
    T.G S σ ≫ T.D S v = T.D S v ≫ T.G S σ := by
  have e := T.D_G S v σ
  rw [h, map_zero] at e
  exact sub_eq_zero.mp e.symm

/-- The trivial representation is a term: `U = 𝟙`, `D = 0`, `G = 0`, over a non-zero bracket and
a non-zero action (the product of `ℝ`). The clauses on `D` do not remove it. -/
theorem n1_zero_term : ∃ T : N1SuperconformalTheory (fun _ _ : Unit ↦ Unit) (fun _ _ ↦ ())
    (fun _ : Unit ↦ ℝ) (fun _ : Unit ↦ ℝ) (fun _ ↦ LinearMap.mul ℝ ℝ)
    (fun _ ↦ LinearMap.mul ℝ ℝ) (fun _ ↦ LinearMap.mul ℝ ℝ) (fun _ ↦ Set.univ)
    (fun _ ↦ ModuleCat.of ℂ ℂ), (∀ v : ℝ, T.D () v = 0) ∧ ∀ σ : ℝ, T.G () σ = 0 :=
  ⟨{ U := fun _ ↦ 𝟙 _
     U_glue := fun _ _ ↦ (Category.comp_id _).symm
     D := fun _ ↦ 0
     G := fun _ ↦ 0
     G_comp_G := fun _ _ ↦ by simp
     D_br := fun _ _ _ ↦ by simp
     D_G := fun _ _ _ ↦ by simp
     U_comp_G := fun _ _ _ ↦ by simp },
    fun _ ↦ rfl, fun _ ↦ rfl⟩

end N1

section N2

variable {Obj : Type*} {Cob : Obj → Obj → Type*}
  {glue : ∀ {a b c : Obj}, Cob a b → Cob b c → Cob a c}
  {Sec₁ Sec₂ Even : Obj → Type*} [∀ S, AddCommGroup (Sec₁ S)] [∀ S, Module ℂ (Sec₁ S)]
  [∀ S, AddCommGroup (Sec₂ S)] [∀ S, Module ℂ (Sec₂ S)] [∀ S, AddCommGroup (Even S)]
  [∀ S, Module ℂ (Even S)] {pr : ∀ S, Sec₁ S →ₗ[ℂ] Sec₂ S →ₗ[ℂ] Even S}
  {br : ∀ S, Even S →ₗ[ℂ] Even S →ₗ[ℂ] Even S} {act₁ : ∀ S, Even S →ₗ[ℂ] Sec₁ S →ₗ[ℂ] Sec₁ S}
  {act₂ : ∀ S, Even S →ₗ[ℂ] Sec₂ S →ₗ[ℂ] Sec₂ S}
  {bdry : ∀ {a b : Obj}, Cob a b → Set ((Sec₁ a × Sec₂ a) × (Sec₁ b × Sec₂ b))}
  {H : Obj → ℤ → ModuleCat.{0} ℂ}
  (T : N2SuperconformalTheory Cob glue Sec₁ Sec₂ Even pr br act₁ act₂ bdry H)

/-- Each `G(s)`, `s ∈ Γ(L₁)`, squares to zero. -/
theorem n2_G₁_comp_self (S : Obj) (m n p : ℤ) (h : m + 1 = n) (h' : n + 1 = p) (s : Sec₁ S) :
    T.G₁ S m n h s ≫ T.G₁ S n p h' s = 0 := by
  have e := T.G₁_anticomm S m n p h h' s s
  calc _ = (2⁻¹ : ℂ) • ((2 : ℂ) • (T.G₁ S m n h s ≫ T.G₁ S n p h' s)) := by
          rw [smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]
    _ = 0 := by rw [two_smul, e, smul_zero]

/-- The mixed anticommutator `[G(s₁), G(s₂)]` is `D` of the odd bracket of `(s₁, 0)`, `(0, s₂)`. -/
theorem n2_mixed_bracket (S : Obj) (k m n : ℤ) (h : k + 1 = m) (h' : m + 1 = n) (s : Sec₁ S)
    (t : Sec₂ S) : T.G₁ S m n h' s ≫ T.G₂ S n m h'.symm t + T.G₂ S m k h.symm t ≫ T.G₁ S k m h s =
      T.D S m (superVirasoroOddBracket (pr S) (s, 0) (0, t)) := by
  rw [T.G₁_G₂]; simp [superVirasoroOddBracket]

/-- Where the bracket of two elements of the even part vanishes, their operators commute. -/
theorem n2_D_comm_of_br_eq_zero (S : Obj) (n : ℤ) (a b : Even S) (h : br S a b = 0) :
    T.D S n b ≫ T.D S n a = T.D S n a ≫ T.D S n b := by
  have e := T.D_br S n a b
  rw [h, map_zero] at e
  exact sub_eq_zero.mp e.symm

/-- Where an element of the even part acts by zero on a section of `L₁`, its operators commute
with `G₁` of that section. -/
theorem n2_D_comm_G₁_of_act_eq_zero (S : Obj) (m n : ℤ) (h : m + 1 = n) (a : Even S) (s : Sec₁ S)
    (ha : act₁ S a s = 0) : T.G₁ S m n h s ≫ T.D S n a = T.D S m a ≫ T.G₁ S m n h s := by
  have e := T.D_G₁ S m n h a s
  rw [ha, map_zero] at e
  exact sub_eq_zero.mp e.symm

/-- Where an element of the even part acts by zero on a section of `L₂`, its operators commute
with `G₂` of that section. -/
theorem n2_D_comm_G₂_of_act_eq_zero (S : Obj) (m n : ℤ) (h : m = n + 1) (a : Even S) (t : Sec₂ S)
    (ha : act₂ S a t = 0) : T.G₂ S m n h t ≫ T.D S n a = T.D S m a ≫ T.G₂ S m n h t := by
  have e := T.D_G₂ S m n h a t
  rw [ha, map_zero] at e
  exact sub_eq_zero.mp e.symm

end N2

section Clifford

/-- `a ↦ a • 𝟙` on `ℂ` when `c` holds, `0` otherwise. -/
def gate (c : Prop) : ℂ →ₗ[ℂ] (ModuleCat.of ℂ ℂ ⟶ ModuleCat.of ℂ ℂ) := by
  classical exact if c then LinearMap.toSpanSingleton ℂ _ (𝟙 _) else 0

/-- `gate` of a true proposition. -/
theorem gate_pos {c : Prop} (h : c) (a : ℂ) : gate c a = a • 𝟙 _ := by simp [gate, h]

/-- `gate` of a false proposition. -/
theorem gate_neg {c : Prop} (h : ¬c) (a : ℂ) : gate c a = 0 := by simp [gate, h]

/-- The Clifford tower N=2 theory. -/
def cliffordN2 : N2SuperconformalTheory (fun _ _ : Unit ↦ Unit) (fun _ _ ↦ ()) (fun _ : Unit ↦ ℂ)
    (fun _ : Unit ↦ ℂ) (fun _ : Unit ↦ ℂ) (fun _ ↦ LinearMap.mul ℂ ℂ) (fun _ ↦ 0) (fun _ ↦ 0)
    (fun _ ↦ 0) (fun _ ↦ {σ | σ.1 = σ.2}) (fun _ _ ↦ ModuleCat.of ℂ ℂ) where
  U _ _ := 𝟙 _
  U_glue _ _ _ := (Category.comp_id _).symm
  D _ _ := LinearMap.toSpanSingleton ℂ _ (𝟙 _)
  G₁ _ m _ _ := gate (Even m)
  G₂ _ _ n _ := gate (Even n)
  G₁_anticomm _ m n p h h' s t := by
    subst h h'
    by_cases hm : Even m <;> simp [gate_pos, gate_neg, hm]
  G₂_anticomm _ m n p h h' s t := by
    subst h h'
    by_cases hp : Even p <;> simp [gate_pos, gate_neg, hp]
  G₁_G₂ _ k m n h h' s t := by
    subst h h'
    by_cases hk : Even k
    · simp [gate_pos, gate_neg, hk, Linear.comp_smul, smul_smul]
    · simp [gate_pos, gate_neg, hk, Int.not_even_iff_odd.mp hk, Linear.comp_smul, smul_smul,
        mul_comm]
  D_br _ _ a b := by
    simp only [LinearMap.zero_apply, map_zero, LinearMap.toSpanSingleton_apply,
      Linear.comp_smul, Category.comp_id, smul_smul, mul_comm, sub_self]
  D_G₁ _ m n h a s := by
    simp only [LinearMap.zero_apply, map_zero, LinearMap.toSpanSingleton_apply,
      Linear.smul_comp, Linear.comp_smul, Category.id_comp, Category.comp_id, sub_self]
  D_G₂ _ m n h a t := by
    simp only [LinearMap.zero_apply, map_zero, LinearMap.toSpanSingleton_apply,
      Linear.smul_comp, Linear.comp_smul, Category.id_comp, Category.comp_id, sub_self]
  U_G₁ _ σ (hσ : σ.1 = σ.2) _ _ _ := by simp only [hσ, Category.id_comp, Category.comp_id]
  U_G₂ _ σ (hσ : σ.1 = σ.2) _ _ _ := by simp only [hσ, Category.id_comp, Category.comp_id]

/-- On the Clifford tower, `G(1 ∈ Γ(L₁))` out of charge `0` is the identity of `ℂ`. -/
theorem cliffordN2_G₁_zero : cliffordN2.G₁ () 0 1 rfl 1 = 𝟙 (ModuleCat.of ℂ ℂ) := by
  simp only [cliffordN2]
  rw [gate_pos (by decide), one_smul]

/-- On the Clifford tower, `G(1 ∈ Γ(L₁))` out of charge `1` is zero. -/
theorem cliffordN2_G₁_one : cliffordN2.G₁ () 1 2 rfl 1 = 0 := by
  simp only [cliffordN2]
  rw [gate_neg (by decide)]

/-- The A-model differential of the Clifford tower out of charge `0` is the identity of `ℂ`. -/
theorem aModel_clifford_d_zero : (cliffordN2.aModel () 1).d 0 (0 + 1) = 𝟙 (ModuleCat.of ℂ ℂ) := by
  simp only [N2SuperconformalTheory.aModel, CochainComplex.of.d]
  simp [cliffordN2, gate_pos]

/-- The A-model differential of the Clifford tower out of charge `1` is zero. -/
theorem aModel_clifford_d_one : (cliffordN2.aModel () 1).d 1 (1 + 1) = 0 := by
  simp only [N2SuperconformalTheory.aModel, CochainComplex.of.d]
  simp [cliffordN2, gate_neg]; rfl

/-- The B-model differential of the Clifford tower in degree `-1` (charge `1` to charge `0`) is the
identity of `ℂ`. -/
theorem bModel_clifford_d_neg_one :
    (cliffordN2.bModel () 1).d (-1) (-1 + 1) = 𝟙 (ModuleCat.of ℂ ℂ) := by
  simp only [N2SuperconformalTheory.bModel, CochainComplex.of.d]
  simp [cliffordN2, gate_pos]

/-- The B-model differential of the Clifford tower in degree `0` (charge `0` to `-1`) is zero. -/
theorem bModel_clifford_d_zero : (cliffordN2.bModel () 1).d 0 (0 + 1) = 0 := by
  simp only [N2SuperconformalTheory.bModel, CochainComplex.of.d]
  simp [cliffordN2, gate_neg]; rfl

end Clifford

section CochainLevel

variable {M M₁ M₂ : TopCat.{0}} {X Y Z : CochainComplex (ModuleCat.{0} ℂ) ℤ}

/-- The constant family of a cochain map `f` (zero on simplices of positive dimension). -/
def constOp (M : TopCat.{0}) (f : X ⟶ Y) : CochainLevelOperator M X Y where
  op
    | 0, _ => Cochain.ofHom f
    | _ + 1, _ => 0
  δ_op_zero _ := δ_ofHom f
  δ_op_succ
    | 0, _ => by simp [Fin.sum_univ_succ]
    | _ + 1, _ => by simp

/-- The constant family of `f` is a cochain-level operator whose value at every point is `f`. -/
theorem constOp_atPoint (f : X ⟶ Y) (μ : M) : (constOp M f).atPoint μ = f :=
  Cocycle.homOf_ofHom_eq_self f

/-- The operators at the two ends of a singular `1`-simplex (a path of conformal structures) are
cochain homotopic. -/
theorem atPoint_homotopic (U : CochainLevelOperator M X Y) (σ : TopCat.toSSet.obj M _⦋1⦌) :
    Nonempty (Homotopy (U.atPoint (TopCat.toSSetObj₀Equiv ((TopCat.toSSet.obj M).δ 0 σ)))
      (U.atPoint (TopCat.toSSetObj₀Equiv ((TopCat.toSSet.obj M).δ 1 σ)))) := by
  have hp : ∀ μ : M, Cochain.ofHom (U.atPoint μ) = U.op 0 (TopCat.toSSetObj₀Equiv.symm μ) :=
    fun μ ↦ Cocycle.cochain_ofHom_homOf_eq_coe _
  have h : δ (-1) 0 (U.op 1 σ) = ∑ i : Fin 2,
      ((-1 : ℤ) ^ (i : ℕ)) • U.op 0 ((TopCat.toSSet.obj M).δ i σ) := U.δ_op_succ 0 σ
  rw [Fin.sum_univ_two] at h
  simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_smul, neg_smul] at h
  refine ⟨(Cochain.equivHomotopy _ _).symm ⟨U.op 1 σ, ?_⟩⟩
  rw [hp, hp, Equiv.symm_apply_apply, Equiv.symm_apply_apply, h, neg_add_cancel_right]

/-- Constant families of `f`, `f'`, `h` are gluing-compatible exactly when `h = f ≫ f'` (both
moduli spaces non-empty). -/
theorem isGluing_constOp_iff [Nonempty M₁] [Nonempty M₂] (g : M₁ → M₂ → M) (f : X ⟶ Y)
    (f' : Y ⟶ Z) (h : X ⟶ Z) :
    (constOp M₁ f).IsGluing (constOp M₂ f') (constOp M h) g ↔ h = f ≫ f' := by
  simp only [CochainLevelOperator.IsGluing, constOp_atPoint]
  exact ⟨fun H ↦ H (Classical.arbitrary _) (Classical.arbitrary _), fun H _ _ ↦ H⟩

end CochainLevel

section Theory

variable {Obj : Type*} {Cob : Obj → Obj → Type*}
  {glue : ∀ {a b c : Obj}, Cob a b → Cob b c → Cob a c}
  {Conf : ∀ {a b : Obj}, Cob a b → Type*}
  {glueConf : ∀ {a b c : Obj} {W : Cob a b} {W' : Cob b c}, Conf W → Conf W' → Conf (glue W W')}
  {X : Obj → CochainComplex (ModuleCat.{0} ℂ) ℤ} (T : CochainLevelTheory Cob glue Conf glueConf X)

/-- The class of `U_{Σ,μ}` in the homotopy category does not depend on `μ`. -/
theorem cochainLevelTheory_map_eq {a b : Obj} (W : Cob a b) (μ μ' : Conf W) :
    (HomotopyCategory.quotient _ (ComplexShape.up ℤ)).map (T.U W μ) =
      (HomotopyCategory.quotient _ (ComplexShape.up ℤ)).map (T.U W μ') :=
  HomotopyCategory.eq_of_homotopy _ _ (T.homotopic W μ μ').some

/-- The homotopy classes compose under gluing, for any choice of conformal structures. -/
theorem cochainLevelTheory_map_glue {a b c : Obj} (W : Cob a b) (W' : Cob b c) (μ ν : Conf W)
    (μ' ν' : Conf W') :
    (HomotopyCategory.quotient _ (ComplexShape.up ℤ)).map (T.U (glue W W') (glueConf μ μ')) =
      (HomotopyCategory.quotient _ (ComplexShape.up ℤ)).map (T.U W ν) ≫
        (HomotopyCategory.quotient _ (ComplexShape.up ℤ)).map (T.U W' ν') := by
  rw [T.U_glue, Functor.map_comp, cochainLevelTheory_map_eq T W μ ν,
    cochainLevelTheory_map_eq T W' μ' ν']

end Theory

section Inhabitant

open HomologicalComplex Limits

/-- The differential `(x, y) ↦ y` from `ℂ²` to `ℂ`. -/
def twoStepD : ModuleCat.of ℂ (ℂ × ℂ) ⟶ ModuleCat.of ℂ ℂ :=
  ModuleCat.ofHom (LinearMap.snd ℂ ℂ ℂ)

/-- The inclusion `z ↦ (z, 0)` of `ℂ` into `ℂ²`. -/
def twoStepInl : ModuleCat.of ℂ ℂ ⟶ ModuleCat.of ℂ (ℂ × ℂ) :=
  ModuleCat.ofHom (LinearMap.inl ℂ ℂ ℂ)

/-- `z ↦ (z, 0)` followed by `(x, y) ↦ y` is zero. -/
theorem twoStepInl_d : twoStepInl ≫ twoStepD = 0 := by
  ext; simp [twoStepInl, twoStepD]

/-- `0 → 1` is a step of the cochain shape. -/
theorem twoStep_rel : (ComplexShape.up ℤ).Rel 0 1 := rfl

/-- The two degrees are distinct. -/
theorem twoStep_ne : (0 : ℤ) ≠ 1 := by decide

/-- The complex `ℂ² → ℂ`, `(x, y) ↦ y`, in degrees `0, 1`. -/
abbrev twoStep : CochainComplex (ModuleCat.{0} ℂ) ℤ := double twoStepD twoStep_rel

/-- The endomorphism `(x, y) ↦ (y, 0)` in degree `0`, zero in degree `1`. -/
def twoStepN : twoStep ⟶ twoStep :=
  mkHomFromDouble twoStep_rel twoStep_ne
    (twoStepD ≫ twoStepInl ≫ (doubleXIso₀ twoStepD twoStep_rel).inv) 0
    (by rw [double_d _ _ twoStep_ne, comp_zero]; simp [reassoc_of% twoStepInl_d]) (by simp)

/-- `N² = 0`. -/
theorem twoStepN_comp_self : twoStepN ≫ twoStepN = 0 := by
  ext
  · rw [comp_f, twoStepN, mkHomFromDouble_f₀]
    simp [reassoc_of% twoStepInl_d]
  · rw [comp_f, twoStepN, mkHomFromDouble_f₁]
    simp

/-- The homotopy `ℂ → ℂ²`, `z ↦ (z, 0)`, from degree `1` to degree `0`. -/
def twoStepH (i j : ℤ) : twoStep.X i ⟶ twoStep.X j :=
  if hi : i = 1 then
    if hj : j = 0 then
      eqToHom (by rw [hi]) ≫ (doubleXIso₁ twoStepD twoStep_rel twoStep_ne).hom ≫ twoStepInl ≫
        (doubleXIso₀ twoStepD twoStep_rel).inv ≫ eqToHom (by rw [hj])
    else 0
  else 0

/-- `twoStepN` is null-homotopic, through `twoStepH`. -/
def twoStepHomotopy : Homotopy twoStepN 0 where
  hom := twoStepH
  zero i j hij := by
    unfold twoStepH
    split_ifs with hi hj
    · subst hi hj; exact absurd rfl hij
    · rfl
    · rfl
  comm i := by
    by_cases h0 : i = 0
    · subst h0
      rw [dNext_eq _ twoStep_rel, prevD_eq _ (show (ComplexShape.up ℤ).Rel (-1) 0 from rfl)]
      simp [twoStepH, twoStepN, twoStep, double_d _ _ twoStep_ne]
    by_cases h1 : i = 1
    · subst h1
      rw [dNext_eq _ (show (ComplexShape.up ℤ).Rel 1 2 from rfl), prevD_eq _ twoStep_rel]
      simp [twoStepH, twoStepN, twoStep, double_d _ _ twoStep_ne, reassoc_of% twoStepInl_d]
    · exact (isZero_double_X _ _ i h0 h1).eq_of_src _ _

/-- `N ≠ 0`, so `U n μ` genuinely depends on `μ`. -/
theorem twoStepN_ne_zero : twoStepN ≠ 0 := by
  intro h
  have h0 := congrArg (fun φ : twoStep ⟶ twoStep ↦ φ.f 0) h
  simp only [twoStepN, mkHomFromDouble_f₀, zero_f] at h0
  have h1 : twoStepD ≫ twoStepInl = 0 := by
    simpa using
      (doubleXIso₀ twoStepD twoStep_rel).inv ≫= h0 =≫ (doubleXIso₀ twoStepD twoStep_rel).hom
  have h2 := congrArg (fun φ ↦ φ.hom ((0 : ℂ), (1 : ℂ))) h1
  simp [twoStepD, twoStepInl] at h2

/-- The deformation family of the two-step complex: one boundary circle, cobordisms the chains of
`n` cylinders, conformal parameter `μ ∈ ℂ` (moduli added under gluing), `U n μ = 𝟙 + μ • N` with
`N` the non-zero null-homotopic map `(x, y) ↦ (y, 0)`, `N² = 0`. -/
def twoStepTheory : CochainLevelTheory (fun _ _ : Unit ↦ ℕ) (fun m n ↦ m + n)
    (fun {_ _} (_ : ℕ) ↦ ℂ) (fun μ μ' ↦ μ + μ') (fun _ ↦ twoStep) where
  U _ μ := 𝟙 _ + μ • twoStepN
  U_glue _ _ μ μ' := by
    simp only [Preadditive.add_comp, Preadditive.comp_add, Category.id_comp, Category.comp_id,
      Linear.smul_comp, Linear.comp_smul, twoStepN_comp_self, smul_zero, add_smul]
    abel_nf
  homotopic _ μ μ' := ⟨((Homotopy.refl _).add (twoStepHomotopy.smul μ)).trans
    ((Homotopy.ofEq (by simp)).trans ((Homotopy.refl _).add (twoStepHomotopy.smul μ')).symm)⟩

/-- The operators of `twoStepTheory` are not independent of `μ` on the nose: `U 1 0 ≠ U 1 1`, so
`homotopic` cannot be strengthened to equality. -/
theorem twoStepTheory_U_ne : twoStepTheory.U (a := ()) (b := ()) (1 : ℕ) 0 ≠
    twoStepTheory.U (a := ()) (b := ()) (1 : ℕ) 1 := by
  intro h
  apply twoStepN_ne_zero
  have h' := congrArg (· - 𝟙 twoStep) h
  simpa [twoStepTheory] using h'.symm

end Inhabitant

section Carrier

/-- The one-object background — the single parametrised circle `S¹` of the closed-string
picture (`C = C_{S¹}`, Moore–Segal §2.6); its cobordisms are the chains of `n` cylinders. -/
def StringCircle : Type := Unit

/-- The circle. -/
def sCircle : StringCircle := ()

end Carrier

section SpinorN1

/-- The swap `Q (x, y) = (y, x)` on `ℂ²`, the generator of `Cl₁` acting on its spinor
module; `Q² = 𝟙`. -/
def swapQ : ModuleCat.of ℂ (ℂ × ℂ) ⟶ ModuleCat.of ℂ (ℂ × ℂ) :=
  ModuleCat.ofHom ((LinearMap.snd ℂ ℂ ℂ).prod (LinearMap.fst ℂ ℂ ℂ))

/-- `Q² = 𝟙`. -/
theorem swapQ_comp_self : swapQ ≫ swapQ = 𝟙 _ :=
  ModuleCat.hom_ext (LinearMap.ext fun p ↦ Prod.ext rfl rfl)

/-- `Q ≠ 0` (it sends `(1, 0)` to `(0, 1)`). -/
theorem swapQ_ne_zero : swapQ ≠ 0 := fun h ↦
  one_ne_zero (congrArg (fun φ : ModuleCat.of ℂ (ℂ × ℂ) ⟶ ModuleCat.of ℂ (ℂ × ℂ) ↦
    (φ.hom ((1 : ℂ), (0 : ℂ))).2) h)

/-- The spinor N=1 theory: one circle, cobordisms the chains of `n` cylinders (`U = 𝟙`), state
space the spinor module `ℂ²` of `Cl₁`, constant real sections `Sec = ℝ` and vector fields
`Vect = ℝ` with `σ² = σ · σ`, `D_v = v • 𝟙`, `G_σ = σ • Q` with `Q` the swap, so that
`G_σ² = σ² • Q² = σ² • 𝟙 = D_{σ²}` (2.21); holomorphic sections over a cobordism have equal boundary
values, and `G` intertwines `U` (2.22).
See more: Moore–Segal, D-branes and K-theory in 2D topological field theory, §2.6, Example 1, p. 18,
eqs. 2.20-2.22 (the source exhibits no specific N=1 theory; this is the smallest genuine one). -/
def spinorN1 : N1SuperconformalTheory (fun _ _ : StringCircle ↦ ℕ) (fun m n ↦ m + n)
    (fun _ : StringCircle ↦ ℝ) (fun _ : StringCircle ↦ ℝ) (fun _ ↦ LinearMap.mul ℝ ℝ)
    (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ {σ | σ.1 = σ.2}) (fun _ ↦ ModuleCat.of ℂ (ℂ × ℂ)) where
  U _ := 𝟙 _
  U_glue _ _ := (Category.comp_id _).symm
  D _ := LinearMap.toSpanSingleton ℝ _ (𝟙 _)
  G _ := LinearMap.toSpanSingleton ℝ _ swapQ
  G_comp_G _ σ := by
    simp only [LinearMap.toSpanSingleton_apply, LinearMap.mul_apply', ← Complex.coe_smul,
      Linear.smul_comp, Linear.comp_smul, swapQ_comp_self, smul_smul, Complex.ofReal_mul]
  D_br _ v w := by
    simp only [LinearMap.zero_apply, map_zero, LinearMap.toSpanSingleton_apply,
      ← Complex.coe_smul, Linear.comp_smul, Category.comp_id, smul_smul, mul_comm, sub_self]
  D_G _ v σ := by
    simp only [LinearMap.zero_apply, map_zero, LinearMap.toSpanSingleton_apply,
      ← Complex.coe_smul, Linear.smul_comp, Linear.comp_smul, Category.id_comp, Category.comp_id,
      smul_smul, mul_comm, sub_self]
  U_comp_G _ σ (h : σ.1 = σ.2) := by simp only [h, Category.id_comp, Category.comp_id]

/-- The state space of `spinorN1` has rank `2`. -/
theorem spinorN1_finrank : Module.finrank ℂ (ℂ × ℂ) = 2 := by
  rw [Module.finrank_prod, Module.finrank_self]

/-- The supercharge of the unit section is the Clifford generator `Q`. -/
theorem spinorN1_G_one : spinorN1.G sCircle 1 = swapQ := by
  simp only [spinorN1, LinearMap.toSpanSingleton_apply, one_smul]

/-- The supercharge is non-zero. -/
theorem spinorN1_G_one_ne_zero : spinorN1.G sCircle 1 ≠ 0 := by
  rw [spinorN1_G_one]; exact swapQ_ne_zero

/-- `G_1² = D_1 = 𝟙`: the Hamiltonian of the unit section is the identity, not zero. -/
theorem spinorN1_G_one_sq : spinorN1.G sCircle 1 ≫ spinorN1.G sCircle 1 = 𝟙 _ := by
  rw [spinorN1_G_one, swapQ_comp_self]

end SpinorN1

section CliffordTowerN2

/-- The Clifford-tower N=2 theory on the circle: cobordisms the chains of `n` cylinders (`U = 𝟙`),
`H S n = ℂ` in every charge `n`, `Γ(L₁) = Γ(L₂) = ℂ` (constant sections of the trivial bundles),
`D_v = v • 𝟙`, `G₁(a) = a • 𝟙 : H_m → H_{m+1}` for even `m` and `0` for odd `m`, `G₂(b) = b • 𝟙 :
H_{n+1} → H_n` for even `n` and `0` for odd `n`; so `G₁ G₂ + G₂ G₁ = D(ab)` (2.24) and each `Gᵢ`
anticommutes with itself. On the pair of charges `(0, 1)` this is the irreducible `Cl₂`-module
`ℂ² = H₀ ⊕ H₁` (the one-mode fermionic Fock space), repeated in every pair `(2k, 2k+1)`.
See more: Moore–Segal, D-branes and K-theory in 2D topological field theory, §2.6, Example 2, eq.
2.23, p. 18-19 (the source exhibits no specific N=2 theory; this is the smallest genuine one). -/
def cliffordTowerN2 : N2SuperconformalTheory (fun _ _ : StringCircle ↦ ℕ) (fun m n ↦ m + n)
    (fun _ : StringCircle ↦ ℂ) (fun _ : StringCircle ↦ ℂ) (fun _ : StringCircle ↦ ℂ)
    (fun _ ↦ LinearMap.mul ℂ ℂ) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ {σ | σ.1 = σ.2})
    (fun _ _ ↦ ModuleCat.of ℂ ℂ) where
  U _ _ := 𝟙 _
  U_glue _ _ _ := (Category.comp_id _).symm
  D _ _ := LinearMap.toSpanSingleton ℂ _ (𝟙 _)
  G₁ _ m _ _ := gate (Even m)
  G₂ _ _ n _ := gate (Even n)
  G₁_anticomm _ m n p h h' s t := by
    subst h h'
    by_cases hm : Even m <;> simp [gate_pos, gate_neg, hm]
  G₂_anticomm _ m n p h h' s t := by
    subst h h'
    by_cases hp : Even p <;> simp [gate_pos, gate_neg, hp]
  G₁_G₂ _ k m n h h' s t := by
    subst h h'
    by_cases hk : Even k
    · simp [gate_pos, gate_neg, hk, Linear.comp_smul, smul_smul]
    · simp [gate_pos, gate_neg, hk, Int.not_even_iff_odd.mp hk, Linear.comp_smul, smul_smul,
        mul_comm]
  D_br _ _ a b := by
    simp only [LinearMap.zero_apply, map_zero, LinearMap.toSpanSingleton_apply,
      Linear.comp_smul, Category.comp_id, smul_smul, mul_comm, sub_self]
  D_G₁ _ m n h a s := by
    simp only [LinearMap.zero_apply, map_zero, LinearMap.toSpanSingleton_apply,
      Linear.smul_comp, Linear.comp_smul, Category.id_comp, Category.comp_id, sub_self]
  D_G₂ _ m n h a t := by
    simp only [LinearMap.zero_apply, map_zero, LinearMap.toSpanSingleton_apply,
      Linear.smul_comp, Linear.comp_smul, Category.id_comp, Category.comp_id, sub_self]
  U_G₁ _ σ (hσ : σ.1 = σ.2) _ _ _ := by simp only [hσ, Category.id_comp, Category.comp_id]
  U_G₂ _ σ (hσ : σ.1 = σ.2) _ _ _ := by simp only [hσ, Category.id_comp, Category.comp_id]

/-- `G₁(1) : H₀ → H₁` is the identity of `ℂ` (non-zero). -/
theorem cliffordTowerN2_G₁_zero : cliffordTowerN2.G₁ sCircle 0 1 rfl 1 = 𝟙 (ModuleCat.of ℂ ℂ) := by
  simp only [cliffordTowerN2]
  rw [gate_pos (by decide), one_smul]

/-- `G₂(1) : H₁ → H₀` is the identity of `ℂ` (non-zero). -/
theorem cliffordTowerN2_G₂_one : cliffordTowerN2.G₂ sCircle 1 0 rfl 1 = 𝟙 (ModuleCat.of ℂ ℂ) := by
  simp only [cliffordTowerN2]
  rw [gate_pos (by decide), one_smul]

/-- `G₁(1) : H₁ → H₂` vanishes: the module is the Clifford module, not a free tower. -/
theorem cliffordTowerN2_G₁_one : cliffordTowerN2.G₁ sCircle 1 2 rfl 1 = 0 := by
  simp only [cliffordTowerN2]
  rw [gate_neg (by decide)]

/-- The Hamiltonian `D(1 · 1) = {G₁(1), G₂(1)}` on charge `0` is the identity: the supercharges
square to a non-zero Hamiltonian. -/
theorem cliffordTowerN2_hamiltonian :
    cliffordTowerN2.G₁ sCircle 0 1 rfl 1 ≫ cliffordTowerN2.G₂ sCircle 1 0 rfl 1 =
      cliffordTowerN2.D sCircle 0 1 := by
  rw [cliffordTowerN2_G₁_zero, cliffordTowerN2_G₂_one, Category.id_comp]
  simp only [cliffordTowerN2, LinearMap.toSpanSingleton_apply, one_smul]

end CliffordTowerN2

section CircleTheory

/-- The two-step deformation theory on the circle: cobordisms the chains of `n` cylinders,
conformal parameter `μ ∈ ℂ` (added under gluing), boundary complex the two-step complex
`ℂ² → ℂ`, `U n μ = 𝟙 + μ • N` with `N` the non-zero null-homotopic map `(x, y) ↦ (y, 0)`, `N² = 0`;
`U n μ` and `U n μ'` are cochain homotopic and not equal.
See more: Moore–Segal, D-branes and K-theory in 2D topological field theory, §2.6, 'Cochain level
theories', p. 19, prose (the source names the string-theory and twisted N=2 examples, not
constructible here; this is the smallest genuine instance). -/
def twoStepCircleTheory : CochainLevelTheory (fun _ _ : StringCircle ↦ ℕ) (fun m n ↦ m + n)
    (fun {_ _} (_ : ℕ) ↦ ℂ) (fun μ μ' ↦ μ + μ') (fun _ ↦ twoStep) where
  U _ μ := 𝟙 _ + μ • twoStepN
  U_glue _ _ μ μ' := by
    simp only [Preadditive.add_comp, Preadditive.comp_add, Category.id_comp, Category.comp_id,
      Linear.smul_comp, Linear.comp_smul, twoStepN_comp_self, smul_zero, add_smul]
    abel_nf
  homotopic _ μ μ' := ⟨((Homotopy.refl _).add (twoStepHomotopy.smul μ)).trans
    ((Homotopy.ofEq (by simp)).trans ((Homotopy.refl _).add (twoStepHomotopy.smul μ')).symm)⟩

/-- The operators of `twoStepCircleTheory` depend on `μ`: `U 1 0 ≠ U 1 1`. -/
theorem twoStepCircleTheory_U_ne : twoStepCircleTheory.U (a := sCircle) (b := sCircle) (1 : ℕ) 0 ≠
    twoStepCircleTheory.U (a := sCircle) (b := sCircle) (1 : ℕ) 1 := by
  intro h
  apply twoStepN_ne_zero
  have h' := congrArg (· - 𝟙 twoStep) h
  simpa [twoStepCircleTheory] using h'.symm

end CircleTheory

section DeformationFamily

variable {X : CochainComplex (ModuleCat.{0} ℂ) ℤ}

/-- `ofHom` is `ℂ`-linear. -/
theorem ofHom_smul' (c : ℂ) (φ : X ⟶ X) : Cochain.ofHom (c • φ) = c • Cochain.ofHom φ := by
  ext p
  simp only [Cochain.ofHom_v, Cochain.smul_v, HomologicalComplex.smul_f_apply]

/-- The degree `-1` cochain of a null-homotopy `N ≃ 0` has coboundary `ofHom N`. -/
theorem δ_ofHomotopy_zero {N : X ⟶ X} (h : Homotopy N 0) :
    δ (-1) 0 (Cochain.ofHomotopy h) = Cochain.ofHom N := by
  rw [δ_ofHomotopy, Cochain.ofHom_zero, sub_zero]

/-- The first simplicial identity `δ₀ δ₁ = δ₀ δ₀` on `2`-simplices, elementwise. -/
theorem sset_δ₀_δ₁ (S : SSet.{0}) (σ : S _⦋2⦌) : S.δ 0 (S.δ 1 σ) = S.δ 0 (S.δ 0 σ) :=
  ConcreteCategory.congr_hom (S.δ_comp_δ (n := 0) (i := 0) (j := 0) le_rfl) σ

/-- The first simplicial identity `δ₀ δ₂ = δ₁ δ₀` on `2`-simplices, elementwise. -/
theorem sset_δ₀_δ₂ (S : SSet.{0}) (σ : S _⦋2⦌) : S.δ 0 (S.δ 2 σ) = S.δ 1 (S.δ 0 σ) :=
  ConcreteCategory.congr_hom (S.δ_comp_δ (n := 0) (i := 0) (j := 1) (by decide)) σ

/-- The first simplicial identity `δ₁ δ₂ = δ₁ δ₁` on `2`-simplices, elementwise. -/
theorem sset_δ₁_δ₂ (S : SSet.{0}) (σ : S _⦋2⦌) : S.δ 1 (S.δ 2 σ) = S.δ 1 (S.δ 1 σ) :=
  ConcreteCategory.congr_hom (S.δ_comp_δ (n := 0) (i := 1) (j := 1) le_rfl) σ

/-- The simplex operators of the deformation family `U_μ = 𝟙 + g(μ) • N` of a
null-homotopic `N`: at a point `μ` the cochain of `𝟙 + g(μ) • N`; on a `1`-simplex (a path of
conformal structures) the cochain of the null-homotopy weighted by the difference of `g` at the two
ends; zero on higher simplices. -/
def deformOpFun (M : TopCat.{0}) (g : M → ℂ) (N : X ⟶ X) (h : Homotopy N 0) (k : ℕ) :
    TopCat.toSSet.obj M _⦋k⦌ → Cochain X X (-(k : ℤ)) :=
  match k with
  | 0 => fun σ ↦ Cochain.ofHom (𝟙 X) + g (TopCat.toSSetObj₀Equiv σ) • Cochain.ofHom N
  | 1 => fun τ ↦ (g (TopCat.toSSetObj₀Equiv ((TopCat.toSSet.obj M).δ 0 τ)) -
      g (TopCat.toSSetObj₀Equiv ((TopCat.toSSet.obj M).δ 1 τ))) • Cochain.ofHomotopy h
  | _ + 2 => fun _ ↦ 0

/-- The family vanishes on simplices of dimension `≥ 2`. -/
theorem deformOpFun_add_two (M : TopCat.{0}) (g : M → ℂ) (N : X ⟶ X) (h : Homotopy N 0) (k : ℕ)
    (σ : TopCat.toSSet.obj M _⦋k + 2⦌) : deformOpFun M g N h (k + 2) σ = 0 := rfl

/-- The cochain-level operator of the deformation family `U_μ = 𝟙 + g(μ) • N` over the moduli
space `M` (`g : M → ℂ` any function, `N` a null-homotopic endomorphism): `δ U(σ) = Σ (-1)ⁱ U(∂ᵢσ)`
holds on `1`-simplices because `δ` of the null-homotopy is `ofHom N`, and on `2`-simplices by the
simplicial identities.
See more: Moore–Segal, D-branes and K-theory in 2D topological field theory, eqs. (2.25)-(2.27),
prose. -/
def deformOp (M : TopCat.{0}) (g : M → ℂ) (N : X ⟶ X) (h : Homotopy N 0) :
    CochainLevelOperator M X X where
  op := deformOpFun M g N h
  δ_op_zero σ := by
    show δ 0 1 (Cochain.ofHom (𝟙 X) + g (TopCat.toSSetObj₀Equiv σ) • Cochain.ofHom N) = 0
    rw [δ_add, δ_smul, δ_ofHom, δ_ofHom, smul_zero, add_zero]
  δ_op_succ
    | 0, σ => by
      show δ (-1) 0 ((g (TopCat.toSSetObj₀Equiv ((TopCat.toSSet.obj M).δ 0 σ)) -
          g (TopCat.toSSetObj₀Equiv ((TopCat.toSSet.obj M).δ 1 σ))) • Cochain.ofHomotopy h) =
        ∑ i : Fin 2, ((-1 : ℤ) ^ (i : ℕ)) • (Cochain.ofHom (𝟙 X) +
          g (TopCat.toSSetObj₀Equiv ((TopCat.toSSet.obj M).δ i σ)) • Cochain.ofHom N)
      rw [δ_smul, δ_ofHomotopy_zero, Fin.sum_univ_two]
      simp only [Fin.isValue, Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_smul,
        neg_one_zsmul]
      rw [sub_smul]
      abel
    | 1, σ => by
      show δ (-2) (-1) (0 : Cochain X X (-2)) = ∑ i : Fin 3, ((-1 : ℤ) ^ (i : ℕ)) •
        ((g (TopCat.toSSetObj₀Equiv ((TopCat.toSSet.obj M).δ 0 ((TopCat.toSSet.obj M).δ i σ))) -
          g (TopCat.toSSetObj₀Equiv ((TopCat.toSSet.obj M).δ 1 ((TopCat.toSSet.obj M).δ i σ)))) •
            Cochain.ofHomotopy h)
      rw [δ_zero, Fin.sum_univ_three, sset_δ₀_δ₁ _ σ, sset_δ₀_δ₂ _ σ, sset_δ₁_δ₂ _ σ]
      simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one,
        neg_one_sq, one_smul, neg_one_zsmul, sub_smul]
      abel
    | k + 2, σ => by
      show δ _ _ (0 : Cochain X X (-((k + 2 + 1 : ℕ) : ℤ))) =
        ∑ i : Fin (k + 2 + 2), ((-1 : ℤ) ^ (i : ℕ)) • (0 : Cochain X X (-((k + 2 : ℕ) : ℤ)))
      simp only [δ_zero, smul_zero, Finset.sum_const_zero]

/-- The operator of a `0`-simplex `σ` is the cochain of `𝟙 + g(σ) • N`. -/
theorem deformOp_op_zero (M : TopCat.{0}) (g : M → ℂ) (N : X ⟶ X) (h : Homotopy N 0)
    (σ : TopCat.toSSet.obj M _⦋0⦌) : (deformOp M g N h).op 0 σ =
      Cochain.ofHom (𝟙 X) + g (TopCat.toSSetObj₀Equiv σ) • Cochain.ofHom N := rfl

/-- The value of the deformation family at the point `μ` is `𝟙 + g(μ) • N`. -/
theorem deformOp_atPoint (M : TopCat.{0}) (g : M → ℂ) (N : X ⟶ X) (h : Homotopy N 0) (μ : M) :
    (deformOp M g N h).atPoint μ = 𝟙 X + g μ • N := by
  apply Cochain.ofHom_injective
  have hp : Cochain.ofHom ((deformOp M g N h).atPoint μ) =
      (deformOp M g N h).op 0 (TopCat.toSSetObj₀Equiv.symm μ) :=
    Cocycle.cochain_ofHom_homOf_eq_coe _
  rw [hp, Cochain.ofHom_add, ofHom_smul', deformOp_op_zero, Equiv.apply_symm_apply]

end DeformationFamily

section LineOp

/-- The conformal parameter `μ ∈ ℝ` read as a complex scalar. -/
def lineG (μ : TopCat.of ℝ) : ℂ := Complex.ofReal μ

/-- The parameter `0`. -/
def lineZero : TopCat.of ℝ := (0 : ℝ)

/-- The parameter `1`. -/
def lineOne : TopCat.of ℝ := (1 : ℝ)

/-- Concatenation of conformal parameters, `(μ₁, μ₂) ↦ μ₁ + μ₂`. -/
def lineAdd (μ₁ μ₂ : TopCat.of ℝ) : TopCat.of ℝ := ((μ₁ : ℝ) + (μ₂ : ℝ) : ℝ)

/-- The cochain-level operator of the two-step deformation family over the line `ℝ` of conformal
parameters: `U_μ = 𝟙 + μ • N` on the complex `ℂ² → ℂ`, `N (x, y) = (y, 0)` null-homotopic and
non-zero; on a path `σ` of parameters the operator is `(σ(1) - σ(0)) • h` with `h` the
null-homotopy, so `U_{σ(0)}` and `U_{σ(1)}` are cochain homotopic as (2.25)-(2.27) require.
See more: Moore–Segal, D-branes and K-theory in 2D topological field theory, eqs. (2.25)-(2.27),
prose (the source exhibits no specific family; this is the smallest genuine one). -/
def lineOp : CochainLevelOperator (TopCat.of ℝ) twoStep twoStep :=
  deformOp (TopCat.of ℝ) lineG twoStepN twoStepHomotopy

/-- `U_{Σ,μ} = 𝟙 + μ • N`. -/
theorem lineOp_atPoint (μ : TopCat.of ℝ) : lineOp.atPoint μ = 𝟙 twoStep + lineG μ • twoStepN :=
  deformOp_atPoint _ _ _ _ μ

/-- The family is not constant: `U_0 ≠ U_1`. -/
theorem lineOp_atPoint_ne : lineOp.atPoint lineZero ≠ lineOp.atPoint lineOne := by
  intro h
  apply twoStepN_ne_zero
  have h' := congrArg (· - 𝟙 twoStep) h
  simpa [lineOp_atPoint, lineG, lineZero, lineOne] using h'.symm

/-- Gluing (2.26) at points: `U_{μ₁ + μ₂} = U_{μ₁} ≫ U_{μ₂}`, since `N² = 0`. -/
theorem lineOp_isGluing : lineOp.IsGluing lineOp lineOp lineAdd := by
  intro μ₁ μ₂
  have hg : lineG (lineAdd μ₁ μ₂) = lineG μ₁ + lineG μ₂ := Complex.ofReal_add _ _
  rw [lineOp_atPoint, lineOp_atPoint, lineOp_atPoint, hg, add_smul]
  simp only [Preadditive.add_comp, Preadditive.comp_add, Category.id_comp, Category.comp_id,
    Linear.smul_comp, Linear.comp_smul, twoStepN_comp_self, smul_zero, add_zero]
  abel

end LineOp

section BRSTAgreement

/-- The BRST complex as Mathlib's `CochainComplex (ModuleCat ℂ) ℤ` agrees with the source's
definition: a space `C` graded by ghost number `n ∈ ℤ` with an operator `Q` raising the ghost
number by `1` underlies a cochain complex (up to isomorphism in each degree, with differential `Q`)
exactly when `Q² = 0`.
Catalogue: qt-def-brst-complex. -/
theorem cochainComplex_brst_agreement (C : ℤ → ModuleCat.{0} ℂ) (Q : ∀ n, C n ⟶ C (n + 1)) :
    (∃ (K : CochainComplex (ModuleCat.{0} ℂ) ℤ) (e : ∀ n, K.X n ≅ C n),
      ∀ n, K.d n (n + 1) ≫ (e (n + 1)).hom = (e n).hom ≫ Q n) ↔
    ∀ n, Q n ≫ Q (n + 1) = 0 := by
  constructor
  · rintro ⟨K, e, hK⟩ n
    have h1 : Q n = (e n).inv ≫ K.d n (n + 1) ≫ (e (n + 1)).hom := by
      rw [hK, Iso.inv_hom_id_assoc]
    have h2 : Q (n + 1) = (e (n + 1)).inv ≫ K.d (n + 1) (n + 1 + 1) ≫ (e (n + 1 + 1)).hom := by
      rw [hK, Iso.inv_hom_id_assoc]
    rw [h1, h2]
    simp only [Category.assoc, Iso.hom_inv_id_assoc, HomologicalComplex.d_comp_d_assoc,
      Limits.zero_comp, Limits.comp_zero]
  · intro hQ
    exact ⟨CochainComplex.of C Q hQ, fun n ↦ Iso.refl _, fun n ↦ by simp⟩

end BRSTAgreement

