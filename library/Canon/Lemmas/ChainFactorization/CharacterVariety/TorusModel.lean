/-
Quantum tori as models of the moduli algebras of a torus.
-/
import Canon.ChainFactorization.MatrixGenerators
import Canon.ChainFactorization.RMatrix
import Canon.ChainFactorization.SurfaceLoop
import Canon.Lemmas.QuantumGroup.FrobeniusTorusExample
import Canon.Lemmas.QuantumGroup.RestrictedCharacter
import Canon.QuantumGroup.LusztigRepTensor

/-!
# Quantum tori as models of moduli algebras

For a group without roots the R-matrix is `q^(-B)` and the twist squared `q^(-2 B)` on homogeneous
vectors, so that the moduli algebra of a surface acts on the functions on the lattices `Λ ^ g`: the
matrix of `a i` multiplies the degree `x` by the function `z ↦ q^B (x, z i)` and the matrix of
`b i` by the translation of the `i`-th coordinate by `2 x`.

## Main definitions and results

* `ChainFactorization.TorusModel.loopMat D l V`: the operator matrices.
* `ChainFactorization.TorusModel.freeLift`: the map from the free algebra on the generators.
* `unit_eq`, `natural_eq`, `fusion_eq`, `inv_eq`, `handle_eq`, `handles_eq`, `moment_eq`: the
  matrices satisfy the equations of the moduli algebra and their boundary matrix is `1`.
-/

open TensorProduct QuantumGroup CategoryTheory Coalgebra

noncomputable section

namespace ChainFactorization.TorusModel

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {q : ℂˣ} {g : ℕ}

/-- A finite set of degrees outside which an object is zero. -/
def weights (V : FreeLusztigRep G ℂ q) : Finset Λ :=
  haveI : Module.Finite ℂ V.obj.V := V.property.1
  V.obj.exists_finset_weight.choose

theorem iSup_weights (V : FreeLusztigRep G ℂ q) : ⨆ x ∈ weights V, V.obj.weight x = ⊤ :=
  haveI : Module.Finite ℂ V.obj.V := V.property.1
  V.obj.exists_finset_weight.choose_spec

theorem proj_eq_zero (V : FreeLusztigRep G ℂ q) {x : Λ} (hx : x ∉ weights V) :
    V.obj.proj x = 0 :=
  V.obj.linearMap_ext_of_finset (iSup_weights V) fun y hy v hv => by
    rw [V.obj.proj_of_mem_of_ne hv (ne_of_mem_of_not_mem hy hx), LinearMap.zero_apply]

theorem proj_mul_proj [DecidableEq Λ] (V : FreeLusztigRep G ℂ q) (x y : Λ) :
    V.obj.proj x * V.obj.proj y = if x = y then V.obj.proj x else 0 := by
  split_ifs with h
  · subst h; exact V.obj.proj_comp_proj x
  · exact LinearMap.ext fun v => V.obj.proj_of_mem_of_ne (V.obj.proj_mem y v) (Ne.symm h)

/-- Without roots the action preserves every degree, by scalars. -/
theorem exists_rho_eq_smul [IsEmpty I] (V : FreeLusztigRep G ℂ q)
    (h : RestrictedUq G.latticeDatum ℂ q) (x : Λ) :
    ∃ c : ℂ, ∀ v ∈ V.obj.weight x, V.obj.ρ h v = c • v := by
  have hh : h ∈ Algebra.adjoin ℂ (Set.range (fun p : I × ℕ =>
      RestrictedUq.E G.latticeDatum ℂ q p.1 p.2) ∪
      Set.range (fun p : I × ℕ => RestrictedUq.F G.latticeDatum ℂ q p.1 p.2) ∪
      Set.range (RestrictedUq.K G.latticeDatum ℂ q)) := by
    rw [RestrictedUq.adjoin_generators]; exact Algebra.mem_top
  induction hh using Algebra.adjoin_induction with
  | mem a ha =>
    rcases ha with (⟨p, -⟩ | ⟨p, -⟩) | ⟨μ, rfl⟩
    · exact isEmptyElim p.1
    · exact isEmptyElim p.1
    · exact ⟨_, fun v hv => V.obj.K_apply μ x v hv⟩
  | algebraMap c => exact ⟨c, fun v _ => by rw [AlgHom.commutes]; rfl⟩
  | add a b _ _ ha hb =>
    obtain ⟨c, hc⟩ := ha
    obtain ⟨d, hd⟩ := hb
    exact ⟨c + d, fun v hv => by rw [map_add, LinearMap.add_apply, hc v hv, hd v hv, add_smul]⟩
  | mul a b _ _ ha hb =>
    obtain ⟨c, hc⟩ := ha
    obtain ⟨d, hd⟩ := hb
    exact ⟨d * c, fun v hv => by
      rw [map_mul, Module.End.mul_apply, hd v hv, map_smul, hc v hv, smul_smul]⟩

/-- Without roots the projections onto the degrees commute with the action. -/
theorem rho_mul_proj [IsEmpty I] (V : FreeLusztigRep G ℂ q)
    (h : RestrictedUq G.latticeDatum ℂ q) (x : Λ) :
    V.obj.ρ h * V.obj.proj x = V.obj.proj x * V.obj.ρ h := by
  refine V.obj.linearMap_ext fun y v hv => ?_
  obtain ⟨c, hc⟩ := exists_rho_eq_smul V h y
  by_cases hy : y = x
  · subst hy
    simp [Module.End.mul_apply, hc v hv, V.obj.proj_of_mem hv]
  · simp [Module.End.mul_apply, hc v hv, V.obj.proj_of_mem_of_ne hv hy]

/-- The operators on the functions on `Λ ^ g`. -/
abbrev Op (Λ : Type*) (g : ℕ) : Type _ := Module.End ℂ ((Fin g → Λ) → ℂ)

variable (D : RibbonDatum G ℂ q)

/-- Multiplication by `z ↦ q^B (x, z i)`. -/
def opA (i : Fin g) (x : Λ) : Op Λ g where
  toFun f z := ((D.bicharacter x (z i) : ℂˣ) : ℂ) * f z
  map_add' _ _ := funext fun _ => mul_add _ _ _
  map_smul' _ _ := funext fun _ => mul_left_comm _ _ _

/-- Translation of the `i`-th coordinate by `2 x`. -/
def opB (i : Fin g) (x : Λ) : Op Λ g where
  toFun f z := f (z + Pi.single i (x + x))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem opA_zero (i : Fin g) : opA D i 0 = 1 :=
  LinearMap.ext fun f => funext fun z => by simp [opA, RibbonDatum.bicharacter]

theorem opA_add (i : Fin g) (x y : Λ) : opA D i (x + y) = opA D i x * opA D i y :=
  LinearMap.ext fun f => funext fun z => by
    simp [opA, Module.End.mul_apply, RibbonDatum.bicharacter, map_add, zpow_add, mul_assoc]

omit [Module.Free ℤ Λ] [Module.Finite ℤ Λ] in
theorem opB_zero (i : Fin g) : opB (Λ := Λ) i 0 = 1 :=
  LinearMap.ext fun f => funext fun z => by simp [opB]

omit [Module.Free ℤ Λ] [Module.Finite ℤ Λ] in
theorem opB_add (i : Fin g) (x y : Λ) : opB i (x + y) = opB i x * opB i y :=
  LinearMap.ext fun f => funext fun z => by
    simp only [opB, Module.End.mul_apply, LinearMap.coe_mk, AddHom.coe_mk]
    congr 1
    rw [add_assoc z, ← Pi.single_add]
    congr 2
    abel

/-- The operator of a loop at the degree `x`. -/
def loopOp : SurfaceLoop g → Λ → Op Λ g
  | .a i, x => opA D i x
  | .b i, x => opB i x
  | .aInv i, x => opA D i (-x)
  | .bInv i, x => opB i (-x)

theorem loopOp_zero (l : SurfaceLoop g) : loopOp D l 0 = 1 := by
  cases l <;> simp [loopOp, opA_zero, opB_zero]

theorem loopOp_add (l : SurfaceLoop g) (x y : Λ) :
    loopOp D l (x + y) = loopOp D l x * loopOp D l y := by
  cases l <;> simp only [loopOp, neg_add, opA_add, opB_add]

theorem loopOp_inv (l : SurfaceLoop g) (x : Λ) : loopOp D l.inv x = loopOp D l (-x) := by
  cases l <;> simp [loopOp, SurfaceLoop.inv]

theorem opA_mul_opB (i : Fin g) (x y : Λ) :
    opA D i y * opB i x =
      (((D.bicharacter x y * D.bicharacter x y)⁻¹ : ℂˣ) : ℂ) • (opB i x * opA D i y) := by
  refine LinearMap.ext fun f => funext fun z => ?_
  simp only [opA, opB, Module.End.mul_apply, LinearMap.coe_mk, AddHom.coe_mk,
    LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul, Pi.add_apply, Pi.single_eq_same,
    ← mul_assoc, ← Units.val_mul, RibbonDatum.bicharacter, ← zpow_neg, ← zpow_add, map_add]
  rw [D.form_symm x y]
  congr 3
  abel

theorem loopOp_commute {l m : SurfaceLoop g} (h : l.handle ≠ m.handle) (x y : Λ) :
    loopOp D l x * loopOp D m y = loopOp D m y * loopOp D l x := by
  have hAA : ∀ (i j : Fin g) (x y : Λ), opA D i x * opA D j y = opA D j y * opA D i x :=
    fun i j x y => LinearMap.ext fun f => funext fun z => mul_left_comm _ _ _
  have hAB : ∀ (i j : Fin g), i ≠ j → ∀ x y : Λ, opA D i x * opB j y = opB j y * opA D i x :=
    fun i j hij x y => LinearMap.ext fun f => funext fun z => by
      simp [opA, opB, Module.End.mul_apply, Pi.single_eq_of_ne hij]
  have hBB : ∀ (i j : Fin g) (x y : Λ), opB i x * opB j y = opB j y * opB i x :=
    fun i j x y => LinearMap.ext fun f => funext fun z => by
      simp [opB, Module.End.mul_apply, add_right_comm]
  cases l <;> cases m <;> simp only [SurfaceLoop.handle] at h <;>
    first
    | exact hAA _ _ _ _
    | exact hAB _ _ h _ _
    | exact (hAB _ _ (Ne.symm h) _ _).symm
    | exact hBB _ _ _ _

section Pairs

variable {A : Type*} [Ring A] [Algebra ℂ A]

/-- A matrix on `V` that multiplies the degree `x` by `f x`. -/
def diag (V : FreeLusztigRep G ℂ q) (f : Λ → A) : Module.End ℂ V.obj.V ⊗[ℂ] A :=
  ∑ x ∈ weights V, V.obj.proj x ⊗ₜ[ℂ] f x

/-- A matrix on `V ⊗ W` that multiplies the bidegree `(x, y)` by `f x y`. -/
def pair (V W : FreeLusztigRep G ℂ q) (f : Λ → Λ → A) :
    Module.End ℂ (V.obj.V ⊗[ℂ] W.obj.V) ⊗[ℂ] A :=
  ∑ x ∈ weights V, ∑ y ∈ weights W, TensorProduct.map (V.obj.proj x) (W.obj.proj y) ⊗ₜ[ℂ] f x y

theorem diag_mul (V : FreeLusztigRep G ℂ q) (f f' : Λ → A) :
    diag V f * diag V f' = diag V fun x => f x * f' x := by
  classical
  simp only [diag, Finset.sum_mul, Finset.mul_sum, Algebra.TensorProduct.tmul_mul_tmul,
    proj_mul_proj]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [Finset.sum_eq_single x (fun y _ hy => by rw [if_neg hy, zero_tmul])
    (fun h => absurd hx h), if_pos rfl]

theorem diag_one (V : FreeLusztigRep G ℂ q) : diag V (fun _ => (1 : A)) = 1 := by
  rw [diag, ← TensorProduct.sum_tmul, V.obj.sum_proj (iSup_weights V)]
  rfl

theorem map_proj_mul (V W : FreeLusztigRep G ℂ q) [DecidableEq Λ] (x x' y y' : Λ) :
    TensorProduct.map (V.obj.proj x) (W.obj.proj y) *
        TensorProduct.map (V.obj.proj x') (W.obj.proj y') =
      if x = x' ∧ y = y' then TensorProduct.map (V.obj.proj x) (W.obj.proj y) else 0 := by
  rw [show TensorProduct.map (V.obj.proj x) (W.obj.proj y) *
      TensorProduct.map (V.obj.proj x') (W.obj.proj y') =
      TensorProduct.map (V.obj.proj x * V.obj.proj x') (W.obj.proj y * W.obj.proj y') from
    (TensorProduct.map_comp _ _ _ _).symm, proj_mul_proj, proj_mul_proj]
  split_ifs with h h' hb <;> simp_all

theorem pair_mul (V W : FreeLusztigRep G ℂ q) (f f' : Λ → Λ → A) :
    pair V W f * pair V W f' = pair V W fun x y => f x y * f' x y := by
  classical
  simp only [pair, Finset.sum_mul, Finset.mul_sum, Algebra.TensorProduct.tmul_mul_tmul,
    map_proj_mul]
  refine Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => ?_
  rw [Finset.sum_eq_single x (fun x' _ hx' => Finset.sum_eq_zero fun y' _ => by
      rw [if_neg (fun h => hx' h.1), zero_tmul]) (fun h => absurd hx h),
    Finset.sum_eq_single y (fun y' _ hy' => by
      rw [if_neg (fun h => hy' h.2), zero_tmul]) (fun h => absurd hy h),
    if_pos ⟨rfl, rfl⟩]

theorem leftFactor_diag (V W : FreeLusztigRep G ℂ q) (f : Λ → A) :
    leftFactor W.obj.V (diag V f) = pair V W fun x _ => f x := by
  simp only [diag, pair, map_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← TensorProduct.sum_tmul, leftFactor, Algebra.TensorProduct.map_tmul]
  congr 1
  refine TensorProduct.ext' fun v w => ?_
  rw [LinearMap.sum_apply]
  simp only [TensorProduct.map_tmul, ← TensorProduct.tmul_sum, ← LinearMap.sum_apply,
    W.obj.sum_proj (iSup_weights W)]
  rfl

theorem rightFactor_diag (V W : FreeLusztigRep G ℂ q) (f : Λ → A) :
    rightFactor V.obj.V (diag W f) = pair V W fun _ y => f y := by
  simp only [diag, pair, map_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← TensorProduct.sum_tmul, rightFactor, Algebra.TensorProduct.map_tmul]
  congr 1
  refine TensorProduct.ext' fun v w => ?_
  rw [LinearMap.sum_apply]
  simp only [TensorProduct.map_tmul, ← TensorProduct.sum_tmul, ← LinearMap.sum_apply,
    V.obj.sum_proj (iSup_weights V)]
  rfl

/-- An endomorphism that multiplies the bidegree `(x, y)` by `c x y`, as a constant matrix. -/
theorem tmul_one_eq_pair (V W : FreeLusztigRep G ℂ q) (T : Module.End ℂ (V.obj.V ⊗[ℂ] W.obj.V))
    (c : Λ → Λ → ℂ) (hT : ∀ x, ∀ v ∈ V.obj.weight x, ∀ y, ∀ w ∈ W.obj.weight y,
      T (v ⊗ₜ[ℂ] w) = c x y • (v ⊗ₜ[ℂ] w)) :
    T ⊗ₜ[ℂ] (1 : A) = pair V W fun x y => c x y • 1 := by
  classical
  simp only [pair, TensorProduct.tmul_smul, TensorProduct.smul_tmul', ← TensorProduct.sum_tmul]
  congr 1
  refine tensor_ext_homogeneous fun x v hv y w hw => ?_
  rw [hT x v hv y w hw, LinearMap.sum_apply, Finset.sum_eq_single x, LinearMap.sum_apply,
    Finset.sum_eq_single y]
  · simp [V.obj.proj_of_mem hv, W.obj.proj_of_mem hw]
  · intro y' _ hy'
    simp [W.obj.proj_of_mem_of_ne hw (Ne.symm hy')]
  · intro hy'
    simp [proj_eq_zero W hy']
  · intro x' _ hx'
    simp [LinearMap.sum_apply, V.obj.proj_of_mem_of_ne hv (Ne.symm hx')]
  · intro hx'
    simp [proj_eq_zero V hx']

end Pairs

section Lift

/-- The contractions determine a matrix. -/
theorem ext_entriesOf {E B : Type*} [AddCommGroup E] [Module ℂ E] [Module.Free ℂ E]
    [AddCommGroup B] [Module ℂ B] {s t : E ⊗[ℂ] B}
    (h : ∀ ξ, entriesOf s ξ = entriesOf t ξ) : s = t := by
  let b := Module.Free.chooseBasis ℂ E
  refine (TensorProduct.equivFinsuppOfBasisLeft b).injective (Finsupp.ext fun i => ?_)
  have key : ∀ u : E ⊗[ℂ] B,
      TensorProduct.equivFinsuppOfBasisLeft b u i = entriesOf u (b.coord i) := fun u => by
    induction u using TensorProduct.induction_on with
    | zero => simp
    | tmul e a => simp [entriesOf_tmul, b.coord_apply]
    | add u v hu hv => simp [hu, hv]
  rw [key, key, h]

theorem entriesOf_map {E A B : Type*} [Ring E] [Algebra ℂ E] [Ring A] [Algebra ℂ A] [Ring B]
    [Algebra ℂ B] (φ : A →ₐ[ℂ] B) (t : E ⊗[ℂ] A) (ξ : Module.Dual ℂ E) :
    entriesOf (Algebra.TensorProduct.map (AlgHom.id ℂ E) φ t) ξ = φ (entriesOf t ξ) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul e a => simp [entriesOf_tmul, map_smul]
  | add u v hu hv => simp [hu, hv]

variable (G q g) in
/-- The objects that index the matrices. -/
abbrev Index : Type _ := SurfaceLoop g × FreeLusztigRep G ℂ q

/-- The operator matrix of a loop on `V`. -/
def loopMat (l : SurfaceLoop g) (V : FreeLusztigRep G ℂ q) :
    Module.End ℂ V.obj.V ⊗[ℂ] Op Λ g :=
  diag V (loopOp D l)

open Classical in
/-- The map from the space of entries. -/
def genMap : EntrySpace ℂ (fun j : Index G q g => j.2.obj.V) →ₗ[ℂ] Op Λ g :=
  DFinsupp.lsum ℕ fun j => entriesOf (loopMat D j.1 j.2)

/-- The map from the free algebra on the entries to the operators. -/
def freeLift : TensorAlgebra ℂ (EntrySpace ℂ fun j : Index G q g => j.2.obj.V) →ₐ[ℂ] Op Λ g :=
  TensorAlgebra.lift ℂ (genMap D)

theorem map_freeLift_universalMatrix (l : SurfaceLoop g) (V : FreeLusztigRep G ℂ q) :
    Algebra.TensorProduct.map (AlgHom.id ℂ _) (freeLift D)
      (universalMatrix ℂ (fun j : Index G q g => j.2.obj.V) (l, V)) = loopMat D l V := by
  have : Module.Free ℂ V.obj.V := V.property.2
  refine ext_entriesOf fun ξ => (entriesOf_map _ _ ξ).trans ?_
  rw [universalMatrix, entriesOf_ofEntries]
  simp only [freeLift, genMap, LinearMap.comp_apply, DFinsupp.lsingle_apply,
    TensorAlgebra.lift_ι_apply]
  classical
  simp only [DFinsupp.lsum_apply_apply]
  convert DFinsupp.sumAddHom_single (fun j : Index G q g =>
    (entriesOf (loopMat D j.1 j.2)).toAddMonoidHom) (l, V) ξ using 3
  rfl

theorem map_leftFactor {A B : Type*} [Ring A] [Algebra ℂ A] [Ring B] [Algebra ℂ B]
    (φ : A →ₐ[ℂ] B) {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (t : Module.End ℂ V ⊗[ℂ] A) :
    Algebra.TensorProduct.map (AlgHom.id ℂ _) φ (leftFactor W t) =
      leftFactor W (Algebra.TensorProduct.map (AlgHom.id ℂ _) φ t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul e a => simp [leftFactor]
  | add u v hu hv => simp [hu, hv]

theorem map_rightFactor {A B : Type*} [Ring A] [Algebra ℂ A] [Ring B] [Algebra ℂ B]
    (φ : A →ₐ[ℂ] B) {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (t : Module.End ℂ W ⊗[ℂ] A) :
    Algebra.TensorProduct.map (AlgHom.id ℂ _) φ (rightFactor V t) =
      rightFactor V (Algebra.TensorProduct.map (AlgHom.id ℂ _) φ t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul e a => simp [rightFactor]
  | add u v hu hv => simp [hu, hv]

/-- An equation of matrices that holds for the operators has entries that go to `0`. -/
theorem freeLift_entriesOf_eq_zero {E : Type*} [Ring E] [Algebra ℂ E]
    (s t : E ⊗[ℂ] TensorAlgebra ℂ (EntrySpace ℂ fun j : Index G q g => j.2.obj.V))
    (h : Algebra.TensorProduct.map (AlgHom.id ℂ E) (freeLift D) s =
      Algebra.TensorProduct.map (AlgHom.id ℂ E) (freeLift D) t) (ξ : Module.Dual ℂ E) :
    freeLift D (entriesOf (s - t) ξ) = 0 := by
  rw [← entriesOf_map, map_sub, h, sub_self, map_zero, LinearMap.zero_apply]

theorem freeLift_entriesOf_rTensor {E F : Type*} [Ring E] [Algebra ℂ E] [AddCommGroup F]
    [Module ℂ F] (k : E →ₗ[ℂ] F)
    (u : E ⊗[ℂ] TensorAlgebra ℂ (EntrySpace ℂ fun j : Index G q g => j.2.obj.V))
    (ξ : Module.Dual ℂ F) :
    freeLift D (entriesOf (k.rTensor _ u) ξ) = entriesOf (k.rTensor _
      (Algebra.TensorProduct.map (AlgHom.id ℂ E) (freeLift D) u)) ξ := by
  induction u using TensorProduct.induction_on with
  | zero => simp
  | tmul e a => simp [entriesOf_tmul]
  | add x y hx hy => simp [hx, hy]

/-- The same for maps between two objects composed with a matrix. -/
theorem freeLift_entriesOf_rTensor_sub {E E' F : Type*} [Ring E] [Algebra ℂ E] [Ring E']
    [Algebra ℂ E'] [AddCommGroup F] [Module ℂ F] (f : E →ₗ[ℂ] F) (f' : E' →ₗ[ℂ] F)
    (s : E ⊗[ℂ] TensorAlgebra ℂ (EntrySpace ℂ fun j : Index G q g => j.2.obj.V))
    (t : E' ⊗[ℂ] TensorAlgebra ℂ (EntrySpace ℂ fun j : Index G q g => j.2.obj.V))
    (h : f.rTensor _ (Algebra.TensorProduct.map (AlgHom.id ℂ E) (freeLift D) s) =
      f'.rTensor _ (Algebra.TensorProduct.map (AlgHom.id ℂ E') (freeLift D) t))
    (ξ : Module.Dual ℂ F) :
    freeLift D (entriesOf (f.rTensor _ s - f'.rTensor _ t) ξ) = 0 := by
  rw [map_sub, LinearMap.sub_apply, map_sub, freeLift_entriesOf_rTensor,
    freeLift_entriesOf_rTensor, h, sub_self]

/-- The operators are invariant: the action goes to the counit. -/
theorem freeLift_tensorAct [IsEmpty I] (h : RestrictedUq G.latticeDatum ℂ q)
    (t : TensorAlgebra ℂ (EntrySpace ℂ fun j : Index G q g => j.2.obj.V)) :
    freeLift D (tensorAct (entryAction fun j : Index G q g => j.2.obj.ρ) h t) =
      Coalgebra.counit (R := ℂ) h • freeLift D t := by
  induction t using TensorAlgebra.induction generalizing h with
  | algebraMap c => rw [tensorAct_algebraMap, map_smul]
  | ι x =>
    rw [tensorAct_ι, freeLift, TensorAlgebra.lift_ι_apply, TensorAlgebra.lift_ι_apply]
    classical
    induction x using DFinsupp.induction with
    | h0 => simp
    | ha j ξ f _ _ ih =>
      rw [map_add, map_add, map_add, smul_add, ih, entryAction_single]
      congr 1
      simp only [genMap, DFinsupp.lsum_single, loopMat, diag, map_sum, LinearMap.sum_apply,
        entriesOf_tmul, Finset.smul_sum, smul_smul]
      refine Finset.sum_congr rfl fun x _ => ?_
      have hx : conjMap j.2.obj.ρ h (j.2.obj.proj x) =
          Coalgebra.counit (R := ℂ) h • j.2.obj.proj x := by
        rw [conjMap_apply j.2.obj.ρ _ _ _ (ℛ ℂ h).eq]
        simp only [mul_assoc, ← rho_mul_proj]
        simp only [← mul_assoc, ← map_mul, ← map_sum, ← Finset.sum_mul]
        rw [HopfAlgebra.sum_antipode_mul_eq_algebraMap_counit, AlgHom.commutes,
          Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
      rw [coadjointAction_apply, hx, map_smul, smul_eq_mul]
  | mul a b ha hb =>
    rw [tensorAct_mul _ _ _ _ (ℛ ℂ h).eq, map_sum, map_mul]
    simp only [map_mul, ha, hb, smul_mul_smul_comm, ← Finset.sum_smul]
    congr 1
    simpa using congrArg (Coalgebra.counit (R := ℂ))
      (Coalgebra.sum_counit_smul (ℛ ℂ h))
  | add a b ha hb => simp [map_add, ha h, hb h, smul_add]

end Lift

section Equations

theorem rMatrix_tmul [IsEmpty I] (V W : FreeLusztigRep G ℂ q) {x y : Λ} {v : V.obj.V}
    {w : W.obj.V} (hv : v ∈ V.obj.weight x) (hw : w ∈ W.obj.weight y) :
    rMatrix D V W (v ⊗ₜ[ℂ] w) = (((D.bicharacter x y)⁻¹ : ℂˣ) : ℂ) • (v ⊗ₜ[ℂ] w) := by
  classical
  rw [rMatrix, Module.End.mul_apply, diagonalOperator_tmul _ V W hv hw, map_smul,
    quasiOperator_eq_conj, LinearEquiv.conjAlgEquiv_apply_apply, TensorProduct.comm_symm,
    TensorProduct.comm_tmul,
    FreeLusztigRep.finsum_flipAction_apply W V isQuasiRMatrix_quasiFamily,
    LusztigRep.finsum_flipAction_tmul_of_forall_E_eq_zero W.obj V.obj
      isQuasiRMatrix_quasiFamily hw hv fun i => isEmptyElim i, TensorProduct.comm_tmul]

variable [IsEmpty I]

theorem rMatrix_pair (V W : FreeLusztigRep G ℂ q) :
    rMatrix D V W ⊗ₜ[ℂ] (1 : Op Λ g) =
      pair V W fun x y => (((D.bicharacter x y)⁻¹ : ℂˣ) : ℂ) • 1 :=
  tmul_one_eq_pair V W _ _ fun _ _ hv _ _ hw => rMatrix_tmul D V W hv hw

theorem rMatrixInv_pair (V W : FreeLusztigRep G ℂ q) :
    rMatrixInv D V W ⊗ₜ[ℂ] (1 : Op Λ g) =
      pair V W fun x y => ((D.bicharacter x y : ℂˣ) : ℂ) • 1 := by
  refine tmul_one_eq_pair V W _ _ fun x v hv y w hw => ?_
  have h := LinearMap.congr_fun (rMatrixInv_mul_rMatrix D V W) (v ⊗ₜ[ℂ] w)
  rw [Module.End.mul_apply, rMatrix_tmul D V W hv hw, map_smul, Module.End.one_apply] at h
  conv_rhs => rw [← h]
  simp [smul_smul]

theorem rMatrixOp_pair (V W : FreeLusztigRep G ℂ q) :
    rMatrixOp D V W ⊗ₜ[ℂ] (1 : Op Λ g) =
      pair V W fun x y => (((D.bicharacter y x)⁻¹ : ℂˣ) : ℂ) • 1 :=
  tmul_one_eq_pair V W _ _ fun _ _ hv _ _ hw => by simp [rMatrixOp, rMatrix_tmul D W V hw hv]

omit [IsEmpty I] in
/-- On a trivial object the matrices are `1`. -/
theorem unit_eq (l : SurfaceLoop g) (V : FreeLusztigRep G ℂ q) (hV : V.obj.weight 0 = ⊤) :
    loopMat D l V = 1 := by
  rw [loopMat, ← diag_one V, diag, diag]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : x = 0
  · rw [hx, loopOp_zero]
  · rw [show V.obj.proj x = 0 from LinearMap.ext fun v =>
      V.obj.proj_of_mem_of_ne (hV.ge Submodule.mem_top) (Ne.symm hx), zero_tmul, zero_tmul]

omit [IsEmpty I] in
/-- The matrices commute with the morphisms. -/
theorem natural_eq (l : SurfaceLoop g) {V W : FreeLusztigRep G ℂ q} (f : V ⟶ W) :
    (LinearMap.llcomp ℂ V.obj.V V.obj.V W.obj.V f.hom.1).rTensor _ (loopMat D l V) =
      (LinearMap.lcomp ℂ W.obj.V f.hom.1).rTensor _ (loopMat D l W) := by
  classical
  have hf : ∀ x, f.hom.1 ∘ₗ V.obj.proj x = W.obj.proj x ∘ₗ f.hom.1 := fun x =>
    V.obj.linearMap_ext fun y v hv => by
      by_cases hy : y = x
      · subst hy
        simp [V.obj.proj_of_mem hv, W.obj.proj_of_mem (f.hom.2.2 y v hv)]
      · simp [V.obj.proj_of_mem_of_ne hv hy, W.obj.proj_of_mem_of_ne (f.hom.2.2 y v hv) hy]
  simp only [loopMat, diag, map_sum, LinearMap.rTensor_tmul, LinearMap.llcomp_apply',
    LinearMap.lcomp_apply']
  rw [Finset.sum_subset (Finset.subset_union_left (s₂ := weights W)) fun x _ hx => by
      rw [proj_eq_zero V hx, LinearMap.comp_zero, zero_tmul],
    Finset.sum_subset (s₁ := weights W) (s₂ := weights V ∪ weights W) Finset.subset_union_right
      fun x _ hx => by rw [proj_eq_zero W hx, LinearMap.zero_comp, zero_tmul]]
  exact Finset.sum_congr rfl fun x _ => by rw [hf]

omit [IsEmpty I] in
/-- The matrix on a tensor product, by bidegrees. -/
theorem loopMat_tensor (l : SurfaceLoop g) (V W : FreeLusztigRep G ℂ q) :
    (show Module.End ℂ (V.obj.V ⊗[ℂ] W.obj.V) ⊗[ℂ] Op Λ g from
        loopMat D l ⟨LusztigRep.tensorObj V.obj W.obj,
          Module.Finite.tensorProduct ℂ V.obj.V W.obj.V, Module.Free.tensor⟩) =
      pair V W fun x y => loopOp D l x * loopOp D l y := by
  classical
  have : Module.Free ℂ V.obj.V := V.property.2
  have : Module.Free ℂ W.obj.V := W.property.2
  simp only [loopMat, diag, pair, ← loopOp_add]
  set T : FreeLusztigRep G ℂ q := ⟨LusztigRep.tensorObj V.obj W.obj,
    Module.Finite.tensorProduct ℂ V.obj.V W.obj.V, Module.Free.tensor⟩
  set P := weights V ×ˢ weights W
  have hp : ∀ z, (show Module.End ℂ (V.obj.V ⊗[ℂ] W.obj.V) from
      (LusztigRep.tensorObj V.obj W.obj).proj z) = ∑ p ∈ P.filter fun p => p.1 + p.2 = z,
      TensorProduct.map (V.obj.proj p.1) (W.obj.proj p.2) := fun z => by
    refine tensor_ext_homogeneous fun x v hv y w hw => ?_
    have hvw := Submodule.tmul_mem_tensorGrading hv hw
    by_cases hv0 : v = 0
    · rw [hv0, TensorProduct.zero_tmul]
      exact (map_zero _).trans (map_zero _).symm
    by_cases hw0 : w = 0
    · rw [hw0, TensorProduct.tmul_zero]
      exact (map_zero _).trans (map_zero _).symm
    have hx : x ∈ weights V := by
      by_contra hx
      exact hv0 ((V.obj.proj_of_mem hv).symm.trans (by rw [proj_eq_zero V hx]; rfl))
    have hy : y ∈ weights W := by
      by_contra hy
      exact hw0 ((W.obj.proj_of_mem hw).symm.trans (by rw [proj_eq_zero W hy]; rfl))
    refine Eq.trans ?_ (LinearMap.sum_apply _ _ _).symm
    by_cases hz : x + y = z
    · rw [Finset.sum_eq_single (x, y), ← hz]
      · refine ((LusztigRep.tensorObj V.obj W.obj).proj_of_mem (x := x + y) hvw).trans ?_
        simp [V.obj.proj_of_mem hv, W.obj.proj_of_mem hw]
        rfl
      · rintro ⟨a, b⟩ - hab
        by_cases ha : x = a
        · subst ha
          have hb : y ≠ b := fun h => hab (by rw [h])
          simp [W.obj.proj_of_mem_of_ne hw hb]
        · simp [V.obj.proj_of_mem_of_ne hv ha]
      · intro h
        exact absurd (by simp [P, hx, hy, hz]) h
    · refine ((LusztigRep.tensorObj V.obj W.obj).proj_of_mem_of_ne hvw hz).trans
        (Finset.sum_eq_zero ?_).symm
      rintro ⟨a, b⟩ hab
      simp only [Finset.mem_filter] at hab
      by_cases ha : x = a
      · subst ha
        have hb : y ≠ b := fun h => hz (h ▸ hab.2)
        simp [W.obj.proj_of_mem_of_ne hw hb]
        rfl
      · simp [V.obj.proj_of_mem_of_ne hv ha]
        rfl
  show ∑ z ∈ weights T, (LusztigRep.tensorObj V.obj W.obj).proj z ⊗ₜ[ℂ] loopOp D l z = _
  rw [← Finset.sum_product' (weights V) (weights W),
    Finset.sum_subset (Finset.subset_union_left (s₂ := P.image fun p => p.1 + p.2))
      fun z _ hz => by
        rw [show (LusztigRep.tensorObj V.obj W.obj).proj z = 0 from proj_eq_zero T hz, zero_tmul],
    ← Finset.sum_fiberwise_of_maps_to (s := P)
      (t := weights T ∪ P.image fun p => p.1 + p.2) (g := fun p : Λ × Λ => p.1 + p.2)
      fun p hp => Finset.mem_union_right _ (Finset.mem_image_of_mem _ hp)]
  refine Finset.sum_congr rfl fun z _ => ?_
  refine ((congrArg (fun e : Module.End ℂ (V.obj.V ⊗[ℂ] W.obj.V) => e ⊗ₜ[ℂ] loopOp D l z)
    (hp z)).trans (TensorProduct.sum_tmul _ _ _)).trans ?_
  exact Finset.sum_congr rfl fun p hp => by rw [(Finset.mem_filter.1 hp).2]

/-- The fusion equation. -/
theorem fusion_eq (l : SurfaceLoop g) (V W : FreeLusztigRep G ℂ q) :
    pair V W (fun x y => loopOp D l x * loopOp D l y) =
      rMatrixInv D V W ⊗ₜ[ℂ] 1 * leftFactor W.obj.V (loopMat D l V) *
        rMatrix D V W ⊗ₜ[ℂ] 1 * rightFactor V.obj.V (loopMat D l W) := by
  rw [rMatrixInv_pair, rMatrix_pair, loopMat, loopMat, leftFactor_diag, rightFactor_diag,
    pair_mul, pair_mul, pair_mul]
  congr 1
  funext x y
  simp [smul_smul]

omit [IsEmpty I] in
/-- The matrices of a loop and of its inverse are inverse. -/
theorem inv_eq (l : SurfaceLoop g) (V : FreeLusztigRep G ℂ q) :
    loopMat D l V * loopMat D l.inv V = 1 := by
  rw [loopMat, loopMat, diag_mul, ← diag_one V]
  congr 1
  funext x
  rw [loopOp_inv, ← loopOp_add, add_neg_cancel, loopOp_zero]

/-- The exchange equation of one handle. -/
theorem handle_eq (i : Fin g) (V W : FreeLusztigRep G ℂ q) :
    leftFactor W.obj.V (loopMat D (.a i) V) * rMatrix D V W ⊗ₜ[ℂ] 1 *
        rightFactor V.obj.V (loopMat D (.b i) W) =
      rMatrix D V W ⊗ₜ[ℂ] 1 * rightFactor V.obj.V (loopMat D (.b i) W) *
        rMatrixOp D V W ⊗ₜ[ℂ] 1 * leftFactor W.obj.V (loopMat D (.a i) V) *
        rMatrix D V W ⊗ₜ[ℂ] 1 := by
  simp only [rMatrixOp_pair, rMatrix_pair, loopMat, leftFactor_diag, rightFactor_diag, pair_mul]
  congr 1
  funext x y
  simp only [loopOp, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, opA_mul_opB, smul_smul,
    ← Units.val_mul]
  rw [show D.bicharacter y x = D.bicharacter x y from by
    simp [RibbonDatum.bicharacter, D.form_symm x y]]
  simp [mul_inv_rev]

/-- The exchange equation of two handles. -/
theorem handles_eq {l m : SurfaceLoop g} (h : l.handle ≠ m.handle)
    (V W : FreeLusztigRep G ℂ q) :
    rMatrixInv D V W ⊗ₜ[ℂ] 1 * leftFactor W.obj.V (loopMat D m V) *
        rMatrix D V W ⊗ₜ[ℂ] 1 * rightFactor V.obj.V (loopMat D l W) =
      rightFactor V.obj.V (loopMat D l W) * rMatrixInv D V W ⊗ₜ[ℂ] 1 *
        leftFactor W.obj.V (loopMat D m V) * rMatrix D V W ⊗ₜ[ℂ] 1 := by
  simp only [rMatrixInv_pair, rMatrix_pair, loopMat, leftFactor_diag, rightFactor_diag, pair_mul]
  congr 1
  funext x y
  simp only [smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_smul,
    loopOp_commute D h y x]

/-- The inverse square of the twist multiplies the degree `x` by `q^(2 B (x, x))`. -/
theorem twistSqInv_tmul_one {A : Type*} [Ring A] [Algebra ℂ A] (V : FreeLusztigRep G ℂ q) :
    twistSqInv D V ⊗ₜ[ℂ] (1 : A) =
      diag V fun x => ((D.bicharacter x x * D.bicharacter x x : ℂˣ) : ℂ) • 1 := by
  have : Module.Finite ℂ V.obj.V := V.property.1
  have : Module.Free ℂ V.obj.V := V.property.2
  have hρ : G.twoRho = 0 := by simp [ReductiveDatum.twoRho]
  have hK : (∑ᶠ x : Λ, (((D.bicharacter x G.twoRho)⁻¹ : ℂˣ) : ℂ) • V.obj.proj x) = 1 := by
    rw [finsum_eq_sum_of_support_subset _ (s := weights V) fun x hx => ?_]
    · simp [hρ, RibbonDatum.bicharacter, V.obj.sum_proj (iSup_weights V)]
      rfl
    · by_contra hx'
      exact hx (by simp [proj_eq_zero V hx'])
  have hd : ∀ x, ∀ v ∈ V.obj.weight x,
      drinfeldOperator D V v = ((D.bicharacter x x : ℂˣ) : ℂ) • v := by
    intro x v hv
    refine (Module.evalEquiv ℂ V.obj.V).injective ?_
    refine LusztigRep.linearMap_ext (V := V.obj.dual) fun y f hf => ?_
    simp only [Module.evalEquiv_apply, map_smul]
    refine (Module.apply_evalEquiv_symm_apply ℂ V.obj.V f _).trans ?_
    refine ((congrArg (fun t => contractLeft ℂ V.obj.V
      (TensorProduct.comm ℂ V.obj.V (Module.Dual ℂ V.obj.V) t))
      (rMatrix_tmul D V ⟨V.obj.dual, Module.dual_finite, Module.dual_free⟩ hv hf))).trans ?_
    erw [map_smul, map_smul, TensorProduct.comm_tmul, contractLeft_apply]
    by_cases hxy : y + x = 0
    · rw [eq_neg_of_add_eq_zero_left hxy]
      simp [RibbonDatum.bicharacter]
      rfl
    · simp [V.obj.apply_eq_zero_of_mem_dualWeight hxy hf hv]
      exact ((congrArg (_ * ·)
        (V.obj.apply_eq_zero_of_mem_dualWeight hxy hf hv)).trans (mul_zero _)).symm
  rw [twistSqInv, hK, one_mul, diag]
  simp only [TensorProduct.tmul_smul, TensorProduct.smul_tmul', ← TensorProduct.sum_tmul]
  congr 1
  refine V.obj.linearMap_ext fun x v hv => ?_
  rw [Module.End.mul_apply, hd x v hv, map_smul, hd x v hv, smul_smul, LinearMap.sum_apply,
    Finset.sum_eq_single x]
  · simp [V.obj.proj_of_mem hv]
  · intro y _ hy
    simp [V.obj.proj_of_mem_of_ne hv (Ne.symm hy)]
  · intro hx
    simp [proj_eq_zero V hx, show v = 0 from
      (V.obj.proj_of_mem hv).symm.trans (by rw [proj_eq_zero V hx]; rfl)]

/-- The boundary matrix of a handle is `1`. -/
theorem moment_eq (i : Fin g) (V : FreeLusztigRep G ℂ q) :
    twistSqInv D V ⊗ₜ[ℂ] 1 * loopMat D (.b i) V * loopMat D (.aInv i) V *
      loopMat D (.bInv i) V * loopMat D (.a i) V = 1 := by
  rw [twistSqInv_tmul_one]
  simp only [loopMat, diag_mul, ← diag_one V]
  congr 1
  funext x
  have h : opB i (-x) * opA D i x =
      (((D.bicharacter x x * D.bicharacter x x)⁻¹ : ℂˣ) : ℂ) • (opA D i x * opB i (-x)) := by
    rw [opA_mul_opB, smul_smul, ← Units.val_mul]
    convert (one_smul ℂ _).symm using 2
    rw [Units.val_eq_one]
    simp only [RibbonDatum.bicharacter, map_neg]
    group
    rw [show (-D.form x) x = -(D.form x x) from rfl, neg_mul, sub_self, zpow_zero]
  simp only [loopOp, mul_assoc, smul_mul_assoc, one_mul, h, mul_smul_comm, smul_smul]
  rw [← mul_assoc (opA D i (-x)), ← opA_add, neg_add_cancel, opA_zero, one_mul, ← opB_add,
    add_neg_cancel, opB_zero, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_smul]

end Equations

section GLOne

open QuantumGroup.FrobeniusExample

/-- The one-dimensional object of degree `1` of `GL₁`. -/
def basicLine : FreeLusztigRep (ReductiveDatum.torus ℤ) ℂ zeta :=
  ⟨LusztigRep.ofCharacter (ReductiveDatum.torus ℤ) ℂ zeta (x := (1 : ℤ)) (fun i => i.elim0) ℂ,
    inferInstanceAs (Module.Finite ℂ ℂ), inferInstanceAs (Module.Free ℂ ℂ)⟩

theorem mem_weight_basicLine (c : basicLine.obj.V) : c ∈ basicLine.obj.weight (1 : ℤ) :=
  (SetLike.ext_iff.1 (singleDegree_self ℂ ℂ (1 : ℤ)) c).2 trivial

/-- The vector `1` of the line. -/
def basicVector : basicLine.obj.V :=
  (1 : ℂ)

/-- The entry `M ↦ M 1` of the endomorphisms of the line. -/
def basicEntry : Module.Dual ℂ (Module.End ℂ basicLine.obj.V) where
  toFun M := M basicVector
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The entry of a diagonal matrix on the line is its value at the degree `1`. -/
theorem entriesOf_diag_basicLine {A : Type*} [Ring A] [Algebra ℂ A] (f : ℤ → A) :
    entriesOf (diag basicLine f) basicEntry =
      f 1 := by
  classical
  rw [diag, map_sum, LinearMap.sum_apply, Finset.sum_eq_single (1 : ℤ)]
  · rw [entriesOf_tmul]
    refine (congrArg (· • f 1) (show basicEntry (basicLine.obj.proj (1 : ℤ)) = (1 : ℂ) from
      basicLine.obj.proj_of_mem (mem_weight_basicLine basicVector))).trans ?_
    exact one_smul ℂ _
  · intro x _ hx
    rw [entriesOf_tmul]
    refine (congrArg (· • f x) (show basicEntry (basicLine.obj.proj x) = (0 : ℂ) from
      basicLine.obj.proj_of_mem_of_ne (mem_weight_basicLine basicVector) (Ne.symm hx))).trans ?_
    exact zero_smul ℂ _
  · intro hx
    rw [entriesOf_tmul, proj_eq_zero basicLine hx]
    exact (zero_smul ℂ _)

/-- The entry `M ↦ M (1 ⊗ 1)` of the endomorphisms of the square of the line. -/
def basicEntryPair : Module.Dual ℂ (Module.End ℂ (basicLine.obj.V ⊗[ℂ] basicLine.obj.V)) where
  toFun M := TensorProduct.lid ℂ ℂ (M (basicVector ⊗ₜ[ℂ] basicVector))
  map_add' _ _ := map_add (TensorProduct.lid ℂ ℂ) _ _
  map_smul' c _ := map_smul (TensorProduct.lid ℂ ℂ) c _

/-- The entry of a diagonal matrix on the square of the line is its value at `(1, 1)`. -/
theorem entriesOf_pair_basicLine {A : Type*} [Ring A] [Algebra ℂ A] (f : ℤ → ℤ → A) :
    entriesOf (pair basicLine basicLine f) basicEntryPair = f 1 1 := by
  classical
  have hv : ∀ x : ℤ, basicLine.obj.proj x basicVector = if x = 1 then basicVector else 0 :=
    fun x => by
    split_ifs with hx
    · subst hx
      exact basicLine.obj.proj_of_mem (mem_weight_basicLine _)
    · exact basicLine.obj.proj_of_mem_of_ne (mem_weight_basicLine _) (Ne.symm hx)
  have hp : ∀ x y : ℤ, basicEntryPair (TensorProduct.map (basicLine.obj.proj x)
      (basicLine.obj.proj y)) = if x = 1 ∧ y = 1 then (1 : ℂ) else 0 := by
    intro x y
    refine (congrArg (TensorProduct.lid ℂ ℂ) ((TensorProduct.map_tmul _ _ _ _).trans
      (congrArg₂ (· ⊗ₜ[ℂ] ·) (hv x) (hv y)))).trans ?_
    by_cases hx : x = 1
    · by_cases hy : y = 1
      · simp only [hx, hy, if_true, and_self]
        exact (TensorProduct.lid_tmul _ _).trans (one_smul ℂ _)
      · simp only [hx, hy, if_true, if_false, and_false]
        exact (congrArg (TensorProduct.lid ℂ ℂ) (TensorProduct.tmul_zero _ _)).trans (map_zero _)
    · simp only [hx, if_false, false_and]
      exact (congrArg (TensorProduct.lid ℂ ℂ) (TensorProduct.zero_tmul _ _)).trans (map_zero _)
  simp only [pair, map_sum, LinearMap.sum_apply, entriesOf_tmul, hp]
  rw [Finset.sum_eq_single (1 : ℤ), Finset.sum_eq_single (1 : ℤ)]
  · simp
  · intro y _ hy
    simp [hy]
  · intro hy
    exfalso
    have h := hp 1 1
    rw [proj_eq_zero basicLine hy] at h
    simp at h
  · intro x _ hx
    simp [hx]
  · intro hx
    exfalso
    have h := hp 1 1
    rw [proj_eq_zero basicLine hx] at h
    simp at h

end GLOne

end ChainFactorization.TorusModel

end
