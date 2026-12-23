import Canon.AlgebraicTopology.Spectrum.Global.ModelStructure

section

open CategoryTheory OnePoint
open scoped Manifold ContDiff

universe u

local notation "O(" n ")" => Matrix.orthogonalGroup (Fin n) ℝ
local notation "𝕊" n:max => OnePoint (Fin n → ℝ)

namespace OrthogonalSpectrum.ModelStructureSanity

/-- A finite discrete group is a (zero-dimensional) compact Lie group. -/
theorem isCompactLieGroup_of_finite (K : Type) [Group K] [TopologicalSpace K] [Finite K]
    [DiscreteTopology K] : IsCompactLieGroup K := by
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin 0)) K := ChartedSpace.ofDiscreteTopology
  refine ⟨inferInstance, 0, ‹_›, ?_⟩
  exact
    { toIsManifold := IsManifold.of_discreteTopology _
      contMDiff_mul := contMDiff_of_discreteTopology
      contMDiff_inv := contMDiff_of_discreteTopology }

/-- Points separated by a continuous map to `Bool` are not joined by a path. -/
theorem not_joined_of_bool {Z : Type*} [TopologicalSpace Z] (φ : Z → Bool) (hφ : Continuous φ)
    {a b : Z} (h : φ a ≠ φ b) : ¬ Joined a b := fun hj => h (by
  simpa only [Function.comp_apply, Path.source, Path.target] using
    PreconnectedSpace.constant inferInstance (hφ.comp hj.somePath.continuous)
    (x := (0 : unitInterval)) (y := 1))

/-- A map identifying two points in different path components is not a weak equivalence. -/
theorem not_isWeakHomotopyEquiv_of_not_joined {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (f : C(X, Y)) {a b : X} (hab : ¬ Joined a b) (hf : f a = f b) :
    ¬ f.IsWeakHomotopyEquiv := fun h =>
  hab (Quotient.exact (h.1.1 (show Quotient.mk _ (f a) = Quotient.mk _ (f b) from
    congrArg (Quotient.mk _) hf)))

/-- The identity is a weak homotopy equivalence. -/
theorem isWeakHomotopyEquiv_id (X : Type*) [TopologicalSpace X] :
    (ContinuousMap.id X).IsWeakHomotopyEquiv :=
  ⟨⟨fun a b => Quotient.inductionOn₂ a b fun _ _ h => h,
      fun a => Quotient.inductionOn a fun x => ⟨Quotient.mk _ x, rfl⟩⟩,
    fun _ _ => ⟨fun a b => Quotient.inductionOn₂ a b fun _ _ h => h,
      fun a => Quotient.inductionOn a fun p => ⟨Quotient.mk _ p, rfl⟩⟩⟩

/-- A map with a continuous two-sided inverse is a weak homotopy equivalence. -/
theorem isWeakHomotopyEquiv_of_inverse {A B : Type*} [TopologicalSpace A]
    [TopologicalSpace B] (f : C(A, B)) (g : C(B, A)) (hgf : ∀ x, g (f x) = x)
    (hfg : ∀ y, f (g y) = y) : f.IsWeakHomotopyEquiv := by
  refine ⟨⟨?_, ?_⟩, fun k a => ⟨?_, ?_⟩⟩
  · rintro ⟨x⟩ ⟨y⟩ h
    obtain ⟨γ⟩ := Quotient.exact h
    exact Quotient.sound ⟨(γ.map g.continuous).cast (hgf x).symm (hgf y).symm⟩
  · rintro ⟨y⟩
    exact ⟨ZerothHomotopy.mk (g y), congrArg ZerothHomotopy.mk (hfg y)⟩
  · rintro ⟨p⟩ ⟨q⟩ h
    obtain ⟨H⟩ := Quotient.exact h
    refine Quotient.sound ⟨(H.compContinuousMap g).cast ?_ ?_⟩ <;>
      exact ContinuousMap.ext fun t => hgf _
  · rintro ⟨p⟩
    exact ⟨Quot.mk _ ⟨g.comp p.1, fun t ht => (congrArg g (p.2 t ht)).trans (hgf a)⟩,
      congrArg (Quot.mk _) (GenLoop.ext _ _ fun t => hfg _)⟩

/-- The orthogonal spectrum with every level `Z`, trivial `O(n)`-actions, `σ(x ∧ v) = x` for
`v ∈ S⁰ - ∞`, and `σ = ∗` in positive sphere dimension. -/
def constSpectrum (Z : Type) [TopologicalSpace Z] (z : Z) : OrthogonalSpectrum.{0} where
  X _ := Z
  top _ := ‹TopologicalSpace Z›
  base _ := z
  act _ _ x := x
  σ _ m _ _ x v := if m = 0 then v.elim z fun _ => x else z
  act_one _ _ := rfl
  act_mul _ _ _ _ := rfl
  act_base _ _ := rfl
  continuous_act _ := continuous_snd
  continuous_σ n m k h := by
    by_cases hm : m = 0
    · subst hm
      simp only [↓reduceIte]
      exact continuous_prod_of_discrete_right.2 fun v => by
        induction v using OnePoint.rec <;> simp only [elim_infty, elim_some,
          continuous_const, continuous_id']
    · simp only [hm, ↓reduceIte]
      exact continuous_const
  σ_base _ m _ _ v := by
    by_cases hm : m = 0
    · simp only [hm, ↓reduceIte]
      induction v using OnePoint.rec <;> rfl
    · simp only [hm, ↓reduceIte]
  σ_infty _ m _ _ _ := by split_ifs <;> rfl
  σ_zero _ _ := rfl
  σ_assoc n m p k l h₁ h₂ x a b := by
    by_cases hm : m = 0 <;> by_cases hp : p = 0 <;> simp only [hm, hp, ↓reduceIte,
      elim_some, add_zero, zero_add, Nat.add_eq_zero_iff, and_self]
  σ_equivariant n m k h A B C hC x v := by
    by_cases hm : m = 0
    · simp only [hm, ↓reduceIte]
      induction v using OnePoint.rec <;> rfl
    · simp only [hm, ↓reduceIte]

/-- The morphism `constSpectrum Z z → constSpectrum Z' z'`, a based map `g` in each level. -/
def constHom {Z Z' : Type} [TopologicalSpace Z] [TopologicalSpace Z'] {z : Z} {z' : Z'}
    (g : C(Z, Z')) (hg : g z = z') : constSpectrum Z z ⟶ constSpectrum Z' z' :=
  ⟨fun _ => g, fun _ => g.continuous, fun _ => hg, fun _ _ _ => rfl, fun n m k h x v => by
    by_cases hm : m = 0
    · simp only [constSpectrum, hm, ↓reduceIte]
      induction v using OnePoint.rec
      · exact hg
      · rfl
    · simp only [constSpectrum, hm, ↓reduceIte]
      exact hg⟩

/-- `Bool → ∗` in every level. -/
abbrev fBool : constSpectrum Bool false ⟶ constSpectrum Unit () :=
  constHom ⟨fun _ => (), continuous_const⟩ rfl

/-- `∗ → [0, 1]`, `∗ ↦ 0`, in every level. -/
abbrev fI : constSpectrum Unit () ⟶ constSpectrum unitInterval 0 :=
  constHom ⟨fun _ => 0, continuous_const⟩ rfl

/-- With trivial actions the fixed points are everything. -/
theorem levelFixedPoints_const : (constSpectrum Bool false).levelFixedPoints (1 : Unit →* O(1)) =
    Set.univ :=
  Set.eq_univ_of_forall fun _ _ => rfl

/-- `∗ → [0, 1]` at level `0` is not a Serre fibration: the path `t ↦ t` does not lift. -/
theorem not_isSerreFibration_fI :
    ¬ TopCat.IsSerreFibration
      (TopCat.ofHom (levelFixedPointsMap fI (⊤ : Subgroup O(0)).subtype)) := by
  intro h
  obtain ⟨G, -, hG⟩ := h 0 (ContinuousMap.const _ ⟨(), fun _ => rfl⟩)
    ⟨fun p => ⟨p.2, fun _ => rfl⟩, continuous_snd.subtype_mk _⟩ (fun _ => rfl)
  have h01 := congrArg (fun F => (show unitInterval from (F (fun i => i.elim0, 1)).1).1) hG
  change ((0 : unitInterval) : ℝ) = ((1 : unitInterval) : ℝ) at h01
  norm_num at h01

/-- Identities are strong level fibrations. -/
theorem strongLevelFibrations_id (X : OrthogonalSpectrum.{u}) : strongLevelFibrations (𝟙 X) :=
  fun _ _ _ _ _ K hK => ⟨K, fun c => (hK c).trans rfl, ContinuousMap.ext fun _ => rfl⟩

/-- `Bool → ∗` is a strong level fibration. -/
theorem strongLevelFibrations_fBool : strongLevelFibrations fBool :=
  fun _ _ _ _ g _ _ => ⟨g.comp ContinuousMap.fst, fun _ => rfl,
    ContinuousMap.ext fun _ => Subtype.ext rfl⟩

/-- `∗ → [0, 1]` is not a strong level fibration. -/
theorem not_strongLevelFibrations_fI : ¬ strongLevelFibrations fI := fun h =>
  not_isSerreFibration_fI (h 0 ⊤ (by simp only [Subgroup.coe_top, isClosed_discrete]))

/-- Identities are strong level equivalences. -/
theorem strongLevelEquivalences_id (X : OrthogonalSpectrum.{u}) :
    strongLevelEquivalences (𝟙 X) := fun _ _ _ => by
  rw [show levelFixedPointsMap (𝟙 X) _ = ContinuousMap.id _ from ContinuousMap.ext fun _ => rfl]
  exact isWeakHomotopyEquiv_id _

/-- `Bool → ∗` is not a strong level equivalence: it identifies the two path components. -/
theorem not_strongLevelEquivalences_fBool : ¬ strongLevelEquivalences fBool := fun h =>
  not_isWeakHomotopyEquiv_of_not_joined _
    (not_joined_of_bool (fun x => (x.1 : Bool)) continuous_subtype_val
      (a := ⟨true, fun _ => rfl⟩) (b := ⟨false, fun _ => rfl⟩) (by decide))
    (Subtype.ext rfl) (h 0 ⊤ (by simp only [Subgroup.coe_top, isClosed_discrete]))

/-- The constant map at the basepoint lies in `map_*^G(S^V, X(W ⊕ V))`. -/
theorem const_false_mem_equivariantSphereMaps :
    ContinuousMap.const _ false ∈
      (constSpectrum Bool false).equivariantSphereMaps (1 : Unit →* O(0)) (1 : Unit →* O(1)) :=
  ⟨rfl, fun _ _ _ _ => rfl⟩

/-- An unbased constant map does not. -/
theorem const_true_not_mem_equivariantSphereMaps :
    ContinuousMap.const _ true ∉
      (constSpectrum Bool false).equivariantSphereMaps (1 : Unit →* O(0)) (1 : Unit →* O(1)) :=
  fun h => Bool.noConfusion h.1

/-- At `V = 0`, `σ̃ x` sends the non-base point of `S⁰` to `x`. -/
theorem adjointStructureMap_const_zero (x) :
    ((constSpectrum Bool false).adjointStructureMap (1 : Unit →* O(0)) (1 : Unit →* O(0)) x).1
      ((0 : Fin 0 → ℝ) : 𝕊 0) = x.1 :=
  rfl

/-- The comparison map of `Bool → ∗` at `G = 1`, `W = 0`, `V = ℝ` is not a weak equivalence. -/
theorem not_isWeakHomotopyEquiv_comparison_fBool :
    ¬ (globalSquareComparison fBool (1 : Unit →* O(0)) (1 : Unit →* O(1))).IsWeakHomotopyEquiv :=
  not_isWeakHomotopyEquiv_of_not_joined _
    (not_joined_of_bool (fun x => (x.1 : Bool)) continuous_subtype_val
      (a := ⟨true, fun _ => rfl⟩) (b := ⟨false, fun _ => rfl⟩) (by decide))
    (Subtype.ext (Prod.ext (Subtype.ext rfl) (Subtype.ext (ContinuousMap.ext fun _ => rfl))))

/-- `Bool → ∗` is a strong level fibration but not a global fibration. -/
theorem not_globalFibrations_fBool : ¬ globalFibrations fBool := fun h =>
  not_isWeakHomotopyEquiv_comparison_fBool (h.2 Unit (isCompactLieGroup_of_finite Unit) 0 1 1 1
    continuous_of_discreteTopology continuous_of_discreteTopology
    fun a b _ => Subsingleton.elim a b)

/-- `∗ → [0, 1]` is not a global fibration. -/
theorem not_globalFibrations_fI : ¬ globalFibrations fI := fun h => not_strongLevelFibrations_fI h.1

/-- Identities are global fibrations: the comparison map of the square for `𝟙 X` is a
homeomorphism, with inverse `(y, φ) ↦ y`. -/
theorem globalFibrations_id (X : OrthogonalSpectrum.{u}) : globalFibrations (𝟙 X) := by
  refine ⟨strongLevelFibrations_id X, fun G _ _ _ m n ρW ρV _ _ _ => ?_⟩
  refine isWeakHomotopyEquiv_of_inverse _ ⟨fun p => p.1.1, continuous_subtype_val.fst⟩
    (fun x => rfl) (fun p => ?_)
  obtain ⟨⟨y, φ⟩, hp⟩ := p
  exact Subtype.ext (Prod.ext rfl (Subtype.ext (ContinuousMap.ext fun v => hp v)))

/-- Global fibrations are `F`-global fibrations for every global family `F`. -/
theorem fGlobalFibrations_of_globalFibrations
    {F : ∀ (K : Type) [Group K] [TopologicalSpace K], Prop} (hF : IsGlobalFamily F)
    {X Y : OrthogonalSpectrum.{u}} {f : X ⟶ Y} (hf : globalFibrations f) :
    fGlobalFibrations F f := by
  refine ⟨fun m H hH => hf.1 m H ((GlobalFamily.mem_restrict F _ H).1 hH).1, ?_⟩
  intro G _ _ hG
  exact hf.2 G (hF.isCompactLieGroup G hG)

/-- For the empty family every map is an `F`-global fibration. -/
theorem fGlobalFibrations_empty {X Y : OrthogonalSpectrum.{u}} (f : X ⟶ Y) :
    fGlobalFibrations (fun _ _ _ => False) f := by
  refine ⟨fun m H hH => ((GlobalFamily.mem_restrict _ _ H).1 hH).2.elim, ?_⟩
  intro G _ _ hG
  exact hG.elim

/-- Identities are `F`-global fibrations for every class `F`, in particular for every global
family: the comparison map of the square for `𝟙 X` has inverse `(y, φ) ↦ y`. -/
theorem fGlobalFibrations_id (F : ∀ (K : Type) [Group K] [TopologicalSpace K], Prop)
    (X : OrthogonalSpectrum.{0}) : fGlobalFibrations F (𝟙 X) := by
  refine ⟨fun m H _ _ _ K hK => ⟨K, fun c => (hK c).trans rfl, ContinuousMap.ext fun _ => rfl⟩,
    fun G _ _ _ m n ρW ρV _ _ _ => ?_⟩
  refine isWeakHomotopyEquiv_of_inverse _ ⟨fun p => p.1.1, continuous_subtype_val.fst⟩
    (fun x => rfl) (fun p => ?_)
  obtain ⟨⟨y, φ⟩, hp⟩ := p
  exact Subtype.ext (Prod.ext rfl (Subtype.ext (ContinuousMap.ext fun v => hp v)))

/-- `Bool → ∗` is not an `All`-global fibration (`All` = every topological group). -/
theorem not_fGlobalFibrations_fBool : ¬ fGlobalFibrations (fun _ _ _ => True) fBool := fun h =>
  not_isWeakHomotopyEquiv_comparison_fBool (h.2 Unit trivial 0 1 1 1
    continuous_of_discreteTopology continuous_of_discreteTopology
    fun a b _ => Subsingleton.elim a b)

/-- `∗ → [0, 1]` is not an `All`-global fibration: its `All`-level part fails. -/
theorem not_fGlobalFibrations_fI : ¬ fGlobalFibrations (fun _ _ _ => True) fI := fun h =>
  not_isSerreFibration_fI (h.1 0 ⊤ ((GlobalFamily.mem_restrict _ _ _).2
    ⟨by simp only [Subgroup.coe_top, isClosed_discrete], trivial⟩))

/-- For the empty family every spectrum is an `F`-Ω-spectrum. -/
theorem isFOmegaSpectrum_empty (X : OrthogonalSpectrum.{u}) :
    IsFOmegaSpectrum (fun _ _ _ => False) X := by
  intro G _ _ hG
  exact hG.elim

/-- The one-point spectrum is an `F`-Ω-spectrum for every class `F`, in particular for every global
family: each `σ̃` is a map between one-point spaces. -/
theorem isFOmegaSpectrum_point (F : ∀ (K : Type) [Group K] [TopologicalSpace K], Prop) :
    IsFOmegaSpectrum F (constSpectrum Unit ()) := by
  intro G _ _ _ m n ρW ρV _ _ _ H _
  exact isWeakHomotopyEquiv_of_inverse _ (ContinuousMap.const _ ⟨(), fun _ => rfl⟩)
    (fun _ => Subtype.ext (Subsingleton.elim (α := Unit) _ _))
    (fun _ => Subtype.ext (ContinuousMap.ext fun _ => Subsingleton.elim (α := Unit) _ _))

/-- `const Bool` is not an `All`-Ω-spectrum: `σ̃ : Bool → map_*(S¹, Bool)` collapses `π₀`. -/
theorem not_isFOmegaSpectrum_constBool :
    ¬ IsFOmegaSpectrum (fun _ _ _ => True) (constSpectrum Bool false) := fun h =>
  not_isWeakHomotopyEquiv_of_not_joined _
    (not_joined_of_bool (fun x => (x.1 : Bool)) continuous_subtype_val
      (a := ⟨true, fun _ => rfl⟩) (b := ⟨false, fun _ => rfl⟩) (by decide))
    (Subtype.ext (ContinuousMap.ext fun _ => rfl))
    (h Unit trivial 0 1 1 1 continuous_of_discreteTopology continuous_of_discreteTopology
      (fun a b _ => Subsingleton.elim a b) ⊤ (by simp only [Subgroup.coe_top, isClosed_discrete]))

/-- The first map of `♮`, `WreathProduct.toPerm`: `(σ; τ)` with `σ = 1`, `τ₀ = (0 1)`, `τ₁ = 1`
sends `(0, 0) ↦ (0, 1)`. -/
theorem wreathProduct_toPerm_value :
    (WreathProduct.toPerm : WreathProduct (Equiv.Perm (Fin 2)) (Fin 2) (Equiv.Perm (Fin 2)) →* _)
      ⟨fun i => if i = 0 then Equiv.swap 0 1 else 1, 1⟩ (0, 0) = (0, 1) := by
  decide

/-- `♮((0 1); 1, 1)` sends `0 ↦ 2`: the lexicographic bijection `(i, j) ↦ 2i + j`. -/
theorem wreathLex_swap : Equiv.Perm.wreathLex 2 2 ⟨1, Equiv.swap 0 1⟩ 0 = 2 := by
  decide

/-- `♮` at `m = 1`: `♮(σ; 1, …, 1) = σ` for every `k`, read along `k * 1 = k`. -/
theorem wreathLex_one_right_apply (k : ℕ) (σ : Equiv.Perm (Fin k)) (i : Fin k) :
    Equiv.Perm.wreathLex k 1 ⟨1, σ⟩ (Fin.cast (Nat.mul_one k).symm i) =
      Fin.cast (Nat.mul_one k).symm (σ i) := by
  apply Fin.ext
  simp [Equiv.Perm.wreathLex, Equiv.permCongrHom, Equiv.permCongr_apply, WreathProduct.toPerm,
    finProdFinEquiv, Fin.divNat, Fin.modNat]

/-- `♮` is `WreathProduct.toPerm` conjugated by Mathlib's `finProdFinEquiv`. -/
theorem wreathLex_eq_permCongrHom (k m : ℕ)
    (w : WreathProduct (Equiv.Perm (Fin k)) (Fin k) (Equiv.Perm (Fin m))) :
    Equiv.Perm.wreathLex k m w = Equiv.permCongrHom finProdFinEquiv (WreathProduct.toPerm w) :=
  rfl

variable {H H' : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H']

/-- `K(id) = id`. -/
theorem compactOperatorConj_id (T : compactOperator (RingHom.id ℂ) H H) :
    LinearIsometry.compactOperatorConj (LinearIsometry.id : H →ₗᵢ[ℂ] H) T = T :=
  Subtype.ext (by
    simp only [LinearIsometry.compactOperatorConj, LinearIsometry.id_toContinuousLinearMap,
      ContinuousLinearMap.adjoint_id, ContinuousLinearMap.comp_id, ContinuousLinearMap.id_comp,
      Subtype.coe_eta])

/-- `K(φ)(S T) = K(φ)(S) K(φ)(T)`, as `φ* φ = 1`. -/
theorem compactOperatorConj_mul (φ : H →ₗᵢ[ℂ] H') (S T : compactOperator (RingHom.id ℂ) H H) :
    (LinearIsometry.compactOperatorConj φ ⟨S.1 ∘L T.1, T.2.clm_comp _⟩).1 =
      (LinearIsometry.compactOperatorConj φ S).1 ∘L
        (LinearIsometry.compactOperatorConj φ T).1 := by
  have h1 : ∀ y, ContinuousLinearMap.adjoint φ.toContinuousLinearMap (φ y) = y := fun y =>
    congrArg (fun A => A y) ((ContinuousLinearMap.norm_map_iff_adjoint_comp_self
      φ.toContinuousLinearMap).1 fun x => φ.norm_map x)
  ext x
  simp only [LinearIsometry.compactOperatorConj, ContinuousLinearMap.comp_apply,
    LinearIsometry.coe_toContinuousLinearMap, h1]

section SchwedeDictionary

/-- The permutation of `blockSwap n m` read through the two block decompositions of `Fin (m + n)`
is `Sum.swap`. -/
theorem blockSwap_perm_symm (m n : ℕ) (h : n + m = m + n) (i : Fin (m + n)) :
    (finSumFinEquiv.trans (finCongr (rfl : m + n = m + n))).symm
        (((finCongr h).symm.trans (finAddFlip.trans (finCongr (show m + n = m + n by omega)))) i) =
      ((finSumFinEquiv.trans (finCongr h)).symm i).swap := by
  obtain ⟨s, rfl⟩ := (finSumFinEquiv.trans (finCongr h)).surjective i
  rcases s with a | b <;>
    simp only [finCongr_refl, Equiv.trans_refl, finCongr_symm, finAddFlip, Equiv.trans_apply,
      finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, finCongr_apply, Fin.cast_cast,
      Fin.cast_eq_self, Fin.cast_natAdd, Fin.cast_addNat, finSumFinEquiv_symm_apply_castAdd,
      finSumFinEquiv_symm_apply_natAdd, Equiv.sumComm_apply, Sum.swap_inl, Sum.swap_inr,
      Equiv.symm_trans]

/-- The two block swaps are mutually inverse. -/
theorem blockSwap_mul_blockSwap (m n k : ℕ) (h : m + n = k) (h' : n + m = k) :
    blockSwap m n k h * blockSwap n m k h' = 1 := by
  apply Subtype.ext
  simp only [blockSwap, Submonoid.coe_mul, OneMemClass.coe_one]
  rw [← Matrix.permMatrix_mul, ← Matrix.permMatrix_one]
  congr 1
  ext i : 1
  obtain ⟨s, rfl⟩ := (finSumFinEquiv.trans (finCongr h)).surjective i
  rcases s with a | b <;>
    simp only [finCongr_symm, finAddFlip, Equiv.trans_apply, finSumFinEquiv_apply_left,
      finSumFinEquiv_apply_right, finCongr_apply, Equiv.Perm.coe_mul, Equiv.coe_trans,
      Equiv.sumComm_apply, Function.comp_apply, Fin.cast_cast, Fin.cast_eq_self,
      finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd, Sum.swap_inl,
      Sum.swap_inr, Equiv.Perm.coe_one, id_eq]

/-- The block swap conjugates `P ⊕ Q` (blocks in the order `W, V`) into `Q ⊕ P`. -/
theorem blockSwap_mul_fromBlocks (m n : ℕ) (h : n + m = m + n) (P : Matrix (Fin m) (Fin m) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) :
    (blockSwap n m (m + n) h : Matrix (Fin (m + n)) (Fin (m + n)) ℝ) *
        Matrix.reindex (finSumFinEquiv.trans (finCongr rfl)) (finSumFinEquiv.trans (finCongr rfl))
          (Matrix.fromBlocks P 0 0 Q) =
      Matrix.reindex (finSumFinEquiv.trans (finCongr h)) (finSumFinEquiv.trans (finCongr h))
          (Matrix.fromBlocks Q 0 0 P) *
        (blockSwap n m (m + n) h : Matrix (Fin (m + n)) (Fin (m + n)) ℝ) := by
  simp only [blockSwap, Equiv.Perm.permMatrix, PEquiv.toMatrix_toPEquiv_mul,
    PEquiv.mul_toMatrix_toPEquiv]
  ext i j
  obtain ⟨j, rfl⟩ := ((finCongr h).symm.trans
    (finAddFlip.trans (finCongr (show m + n = m + n by omega)))).surjective j
  simp only [Matrix.submatrix_apply, Matrix.reindex_apply, id, Equiv.symm_apply_apply]
  rw [blockSwap_perm_symm, blockSwap_perm_symm]
  rcases (finSumFinEquiv.trans (finCongr h)).symm i with a | b <;>
    rcases (finSumFinEquiv.trans (finCongr h)).symm j with c | d <;> rfl

/-- Conjugating a `V ⊕ W` block sum by the block swaps gives the `W ⊕ V` block sum. -/
theorem blockSwap_conj_schwede (m n : ℕ) (h : n + m = m + n) (P : Matrix (Fin m) (Fin m) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (C : O(m + n))
    (hC : (C : Matrix (Fin (m + n)) (Fin (m + n)) ℝ) =
      Matrix.reindex (finSumFinEquiv.trans (finCongr h)) (finSumFinEquiv.trans (finCongr h))
        (Matrix.fromBlocks Q 0 0 P)) :
    ((blockSwap m n (m + n) rfl * C * blockSwap n m (m + n) h : O(m + n)) :
        Matrix (Fin (m + n)) (Fin (m + n)) ℝ) =
      Matrix.reindex (finSumFinEquiv.trans (finCongr rfl)) (finSumFinEquiv.trans (finCongr rfl))
        (Matrix.fromBlocks P 0 0 Q) := by
  have hinv := congrArg Subtype.val (blockSwap_mul_blockSwap m n (m + n) rfl h)
  simp only [Submonoid.coe_mul, OneMemClass.coe_one] at hinv ⊢
  rw [hC, Matrix.mul_assoc, ← blockSwap_mul_fromBlocks m n h P Q, ← Matrix.mul_assoc, hinv,
    Matrix.one_mul]

/-- Conjugating a `W ⊕ V` block sum by the block swaps gives the `V ⊕ W` block sum. -/
theorem blockSwap_conj_lean (m n : ℕ) (h : n + m = m + n) (P : Matrix (Fin m) (Fin m) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (C : O(m + n))
    (hC : (C : Matrix (Fin (m + n)) (Fin (m + n)) ℝ) =
      Matrix.reindex (finSumFinEquiv.trans (finCongr rfl)) (finSumFinEquiv.trans (finCongr rfl))
        (Matrix.fromBlocks P 0 0 Q)) :
    ((blockSwap n m (m + n) h * C * blockSwap m n (m + n) rfl : O(m + n)) :
        Matrix (Fin (m + n)) (Fin (m + n)) ℝ) =
      Matrix.reindex (finSumFinEquiv.trans (finCongr h)) (finSumFinEquiv.trans (finCongr h))
        (Matrix.fromBlocks Q 0 0 P) := by
  have hinv := congrArg Subtype.val (blockSwap_mul_blockSwap n m (m + n) h rfl)
  simp only [Submonoid.coe_mul, OneMemClass.coe_one] at hinv ⊢
  rw [hC, blockSwap_mul_fromBlocks m n h P Q, Matrix.mul_assoc, hinv, Matrix.mul_one]

/-- The opposite structure map is `X(τ) ∘ σ_{V,W} ∘ twist`: `X.σ m n (x, v) = X(τ)(σ_{n,m}(v, x))`,
`τ` the block swap `ℝⁿ ⊕ ℝᵐ → ℝᵐ ⊕ ℝⁿ`. -/
theorem σ_eq_act_blockSwap_structureMap (X : OrthogonalSpectrum.{u}) (m n : ℕ) (x : X.X m)
    (v : 𝕊 n) : X.σ m n (m + n) rfl x v =
      X.act (m + n) (blockSwap m n (m + n) rfl)
        (X.blockStructureMap n m (m + n) (Nat.add_comm n m) v x) := by
  rw [blockStructureMap, ← X.act_mul, blockSwap_mul_blockSwap, X.act_one]

/-- A map with a continuous two-sided inverse, composed after a map, keeps and reflects weak
homotopy equivalences. -/
theorem isWeakHomotopyEquiv_homeomorph_comp_iff {A B C : Type*} [TopologicalSpace A]
    [TopologicalSpace B] [TopologicalSpace C] (f : C(A, B)) (e : B ≃ₜ C) :
    ((e : C(B, C)).comp f).IsWeakHomotopyEquiv ↔ f.IsWeakHomotopyEquiv := by
  have he := isWeakHomotopyEquiv_of_inverse (e : C(B, C)) (e.symm : C(C, B))
    e.symm_apply_apply e.apply_symm_apply
  refine and_congr ?_ (forall_congr' fun n => forall_congr' fun x => ?_)
  · rw [← Function.Bijective.of_comp_iff' he.1]
    refine Eq.to_iff (congrArg _ (funext fun q => ?_))
    induction q using Quot.ind
    rfl
  · rw [← Function.Bijective.of_comp_iff' (he.2 n (f x))]
    refine Eq.to_iff (congrArg _ (funext fun q => ?_))
    induction q using Quot.ind
    rfl

variable {G : Type} [Group G]

/-- Schwede's `map_*^G(S^V, X(V ⊕ W))`, read at level `m + n`: based maps `S^V → X(m + n)` that
are `G`-equivariant for the block sum `ρ_V(g) ⊕ ρ_W(g)` (`V`-coordinates first). -/
def schwedeSphereMaps (X : OrthogonalSpectrum.{u}) {m n : ℕ} (ρW : G →* O(m))
    (ρV : G →* O(n)) : Set C(𝕊 n, X.X (m + n)) :=
  {φ | φ ∞ = X.base (m + n) ∧ ∀ (g : G) (C : O(m + n)),
    (C : Matrix (Fin (m + n)) (Fin (m + n)) ℝ) =
      Matrix.reindex (finSumFinEquiv.trans (finCongr (Nat.add_comm n m)))
        (finSumFinEquiv.trans (finCongr (Nat.add_comm n m)))
        (Matrix.fromBlocks (ρV g).1 0 0 (ρW g).1) →
    ∀ v, φ (OnePoint.map (ρV g : Matrix (Fin n) (Fin n) ℝ).mulVec v) = X.act _ C (φ v)}

/-- The library's `σ̃` is Schwede's `σ̃_{V,W}` followed by the block swap:
`(σ̃ x)(v) = X(τ)(σ_{V,W}(v ∧ x))`.
Catalogue: ht-def-global-fibration-of-orthogonal-spectra. -/
theorem adjointStructureMap_apply_eq_act_structureMap (X : OrthogonalSpectrum.{u}) {m n : ℕ}
    (ρW : G →* O(m)) (ρV : G →* O(n)) (x : X.levelFixedPoints ρW) (v : 𝕊 n) :
    (X.adjointStructureMap ρW ρV x).1 v =
      X.act (m + n) (blockSwap m n (m + n) rfl)
        (X.blockStructureMap n m (m + n) (Nat.add_comm n m) v x.1) :=
  σ_eq_act_blockSwap_structureMap X m n x.1 v

/-- Post-composition with the block swap `X(τ)` is a homeomorphism from
`map_*^G(S^V, X(W ⊕ V))` onto Schwede's `map_*^G(S^V, X(V ⊕ W))`, carrying the library's `σ̃` to
Schwede's `σ̃_{V,W}`, `x ↦ (v ↦ σ_{V,W}(v ∧ x))`.
Catalogue: ht-def-global-fibration-of-orthogonal-spectra. -/
theorem exists_homeomorph_equivariantSphereMaps (X : OrthogonalSpectrum.{u}) {m n : ℕ}
    (ρW : G →* O(m)) (ρV : G →* O(n)) :
    ∃ e : X.equivariantSphereMaps ρW ρV ≃ₜ schwedeSphereMaps X ρW ρV,
      (∀ φ v, (e φ).1 v = X.act (m + n) (blockSwap n m (m + n) (Nat.add_comm n m)) (φ.1 v)) ∧
      ∀ (x : X.levelFixedPoints ρW) v, (e (X.adjointStructureMap ρW ρV x)).1 v =
        X.blockStructureMap n m (m + n) (Nat.add_comm n m) v x.1 := by
  have h : n + m = m + n := Nat.add_comm n m
  let τ : O(m + n) := blockSwap n m (m + n) h
  let τ' : O(m + n) := blockSwap m n (m + n) rfl
  have h1 : τ * τ' = 1 := blockSwap_mul_blockSwap n m (m + n) h rfl
  have h2 : τ' * τ = 1 := blockSwap_mul_blockSwap m n (m + n) rfl h
  let aτ : C(X.X (m + n), X.X (m + n)) :=
    ⟨X.act (m + n) τ, (X.continuous_act _).comp (continuous_const.prodMk continuous_id)⟩
  let aτ' : C(X.X (m + n), X.X (m + n)) :=
    ⟨X.act (m + n) τ', (X.continuous_act _).comp (continuous_const.prodMk continuous_id)⟩
  have hτ : ∀ y, X.act (m + n) τ' (X.act (m + n) τ y) = y := fun y => by
    rw [← X.act_mul, h2, X.act_one]
  have hτ' : ∀ y, X.act (m + n) τ (X.act (m + n) τ' y) = y := fun y => by
    rw [← X.act_mul, h1, X.act_one]
  refine ⟨
    { toFun := fun φ => ⟨aτ.comp φ.1, by
          show X.act _ τ (φ.1 ∞) = _
          rw [φ.2.1, X.act_base], fun g C hC v => by
          show X.act _ τ (φ.1 _) = X.act _ C (X.act _ τ (φ.1 v))
          rw [φ.2.2 g _ (blockSwap_conj_schwede m n h _ _ C hC) v, ← X.act_mul, ← X.act_mul]
          congr 1
          rw [← mul_assoc, ← mul_assoc, h1, one_mul]⟩
      invFun := fun ψ => ⟨aτ'.comp ψ.1, by
          show X.act _ τ' (ψ.1 ∞) = _
          rw [ψ.2.1, X.act_base], fun g C hC v => by
          show X.act _ τ' (ψ.1 _) = X.act _ C (X.act _ τ' (ψ.1 v))
          rw [ψ.2.2 g _ (blockSwap_conj_lean m n h _ _ C hC) v, ← X.act_mul, ← X.act_mul]
          congr 1
          rw [← mul_assoc, ← mul_assoc, h2, one_mul]⟩
      left_inv := fun φ => Subtype.ext (ContinuousMap.ext fun v => hτ (φ.1 v))
      right_inv := fun ψ => Subtype.ext (ContinuousMap.ext fun v => hτ' (ψ.1 v))
      continuous_toFun :=
        ((ContinuousMap.continuous_postcomp aτ).comp continuous_subtype_val).subtype_mk _
      continuous_invFun :=
        ((ContinuousMap.continuous_postcomp aτ').comp continuous_subtype_val).subtype_mk _ },
    fun _ _ => rfl, fun _ _ => rfl⟩

/-- `σ̃` is a weak homotopy equivalence exactly when Schwede's `σ̃_{V,W}` into
`map_*^G(S^V, X(V ⊕ W))` is one.
Catalogue: ht-def-global-fibration-of-orthogonal-spectra. -/
theorem adjointStructureMap_isWeakHomotopyEquiv_iff (X : OrthogonalSpectrum.{u}) {m n : ℕ}
    (ρW : G →* O(m)) (ρV : G →* O(n)) :
    (X.adjointStructureMap ρW ρV).IsWeakHomotopyEquiv ↔
      ∀ s : C(X.levelFixedPoints ρW, schwedeSphereMaps X ρW ρV),
        (∀ x v, (s x).1 v = X.blockStructureMap n m (m + n) (Nat.add_comm n m) v x.1) →
          s.IsWeakHomotopyEquiv := by
  obtain ⟨e, -, he⟩ := exists_homeomorph_equivariantSphereMaps X ρW ρV
  have key : ∀ s : C(X.levelFixedPoints ρW, schwedeSphereMaps X ρW ρV),
      (∀ x v, (s x).1 v = X.blockStructureMap n m (m + n) (Nat.add_comm n m) v x.1) →
        s = (e : C(_, _)).comp (X.adjointStructureMap ρW ρV) := fun s hs =>
    ContinuousMap.ext fun x =>
      Subtype.ext (ContinuousMap.ext fun v => (hs x v).trans (he x v).symm)
  refine ⟨fun h s hs => ?_, fun h => ?_⟩
  · rw [key s hs]
    exact (isWeakHomotopyEquiv_homeomorph_comp_iff _ e).2 h
  · exact (isWeakHomotopyEquiv_homeomorph_comp_iff _ e).1 (h _ he)

/-- The comparison map of the library's square is a weak homotopy equivalence exactly when the
comparison map `x ↦ (f(W)^G x, σ̃_{V,W} x)` of Schwede's square (4.3.12), into the strict
pullback over `map_*^G(S^V, Y(V ⊕ W))`, is one.
Catalogue: ht-def-global-fibration-of-orthogonal-spectra. -/
theorem globalSquareComparison_isWeakHomotopyEquiv_iff {X Y : OrthogonalSpectrum.{u}}
    (f : X ⟶ Y) {m n : ℕ} (ρW : G →* O(m)) (ρV : G →* O(n)) :
    (globalSquareComparison f ρW ρV).IsWeakHomotopyEquiv ↔
      ∀ s : C(X.levelFixedPoints ρW,
          {p : Y.levelFixedPoints ρW × schwedeSphereMaps X ρW ρV //
            ∀ v, Y.blockStructureMap n m (m + n) (Nat.add_comm n m) v p.1.1 = f.f _ (p.2.1 v)}),
        (∀ x, (s x).1.1 = levelFixedPointsMap f ρW x ∧
          ∀ v, (s x).1.2.1 v = X.blockStructureMap n m (m + n) (Nat.add_comm n m) v x.1) →
          s.IsWeakHomotopyEquiv := by
  obtain ⟨e, he1, he⟩ := exists_homeomorph_equivariantSphereMaps X ρW ρV
  have h : n + m = m + n := Nat.add_comm n m
  have hinj : Function.Injective (Y.act (m + n) (blockSwap n m (m + n) h)) := fun a b hab => by
    have := congrArg (Y.act (m + n) (blockSwap m n (m + n) rfl)) hab
    rwa [← Y.act_mul, ← Y.act_mul, blockSwap_mul_blockSwap, Y.act_one, Y.act_one] at this
  let e' : {p : Y.levelFixedPoints ρW × X.equivariantSphereMaps ρW ρV //
        ∀ v, Y.σ m n _ rfl p.1.1 v = f.f _ (p.2.1 v)} ≃ₜ
      {p : Y.levelFixedPoints ρW × schwedeSphereMaps X ρW ρV //
        ∀ v, Y.blockStructureMap n m (m + n) h v p.1.1 = f.f _ (p.2.1 v)} :=
    { toFun := fun p => ⟨(p.1.1, e p.1.2), fun v => by
          rw [he1, f.f_act, ← p.2 v]
          rfl⟩
      invFun := fun q => ⟨(q.1.1, e.symm q.1.2), fun v => by
          apply hinj
          have h3 := he1 (e.symm q.1.2) v
          rw [e.apply_symm_apply] at h3
          rw [← f.f_act, ← h3, ← q.2 v]
          rfl⟩
      left_inv := fun p => Subtype.ext (Prod.ext rfl (e.symm_apply_apply _))
      right_inv := fun q => Subtype.ext (Prod.ext rfl (e.apply_symm_apply _))
      continuous_toFun := ((continuous_fst.comp continuous_subtype_val).prodMk
        (e.continuous.comp (continuous_snd.comp continuous_subtype_val))).subtype_mk _
      continuous_invFun := ((continuous_fst.comp continuous_subtype_val).prodMk
        (e.symm.continuous.comp (continuous_snd.comp continuous_subtype_val))).subtype_mk _ }
  have key : ∀ s : C(X.levelFixedPoints ρW,
      {p : Y.levelFixedPoints ρW × schwedeSphereMaps X ρW ρV //
        ∀ v, Y.blockStructureMap n m (m + n) h v p.1.1 = f.f _ (p.2.1 v)}),
      (∀ x, (s x).1.1 = levelFixedPointsMap f ρW x ∧
        ∀ v, (s x).1.2.1 v = X.blockStructureMap n m (m + n) h v x.1) →
        s = (e' : C(_, _)).comp (globalSquareComparison f ρW ρV) := fun s hs =>
    ContinuousMap.ext fun x => Subtype.ext (Prod.ext (hs x).1
      (Subtype.ext (ContinuousMap.ext fun v => ((hs x).2 v).trans (he x v).symm)))
  refine ⟨fun hc s hs => ?_, fun hc => ?_⟩
  · rw [key s hs]
    exact (isWeakHomotopyEquiv_homeomorph_comp_iff _ e').2 hc
  · exact (isWeakHomotopyEquiv_homeomorph_comp_iff _ e').1
      (hc _ fun x => ⟨rfl, fun v => he x v⟩)

/-- `X` is an `F`-Ω-spectrum exactly when Schwede's `σ̃_{V,W} : X(W) → map_*(S^V, X(V ⊕ W))` is
a weak homotopy equivalence on `H`-fixed points for the same `G`, `V`, faithful `W` and closed
`H ≤ G`.
Catalogue: ht-def-f-spectrum. -/
theorem isFOmegaSpectrum_iff_schwede (F : ∀ (K : Type) [Group K] [TopologicalSpace K], Prop)
    (X : OrthogonalSpectrum.{u}) :
    IsFOmegaSpectrum F X ↔ ∀ (G : Type) [Group G] [TopologicalSpace G], F G →
      ∀ (m n : ℕ) (ρW : G →* O(m)) (ρV : G →* O(n)), Continuous ρW → Continuous ρV →
        Function.Injective ρW → ∀ H : Subgroup G, IsClosed (H : Set G) →
          ∀ s : C(X.levelFixedPoints (ρW.comp H.subtype),
              schwedeSphereMaps X (ρW.comp H.subtype) (ρV.comp H.subtype)),
            (∀ x v, (s x).1 v = X.blockStructureMap n m (m + n) (Nat.add_comm n m) v x.1) →
              s.IsWeakHomotopyEquiv := by
  unfold IsFOmegaSpectrum
  refine forall_congr' fun G => ?_
  refine forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ => ?_
  refine forall_congr' fun m => forall_congr' fun n => forall_congr' fun ρW => ?_
  refine forall_congr' fun ρV => forall_congr' fun _ => forall_congr' fun _ => ?_
  refine forall_congr' fun _ => forall_congr' fun H => forall_congr' fun _ => ?_
  exact adjointStructureMap_isWeakHomotopyEquiv_iff X _ _

/-- `f` is a global fibration exactly when it is a strong level fibration and, for every compact
Lie `G`, every `V` and every faithful `W`, the comparison map of Schwede's square (4.3.12), read
with `σ_{V,W}` into `Y(V ⊕ W)` and `X(V ⊕ W)`, is a weak homotopy equivalence.
Catalogue: ht-def-global-fibration-of-orthogonal-spectra. -/
theorem globalFibrations_iff_schwede {X Y : OrthogonalSpectrum.{u}} (f : X ⟶ Y) :
    globalFibrations f ↔ strongLevelFibrations f ∧
      ∀ (G : Type) [Group G] [TopologicalSpace G], IsCompactLieGroup G →
        ∀ (m n : ℕ) (ρW : G →* O(m)) (ρV : G →* O(n)), Continuous ρW → Continuous ρV →
          Function.Injective ρW →
            ∀ s : C(X.levelFixedPoints ρW,
                {p : Y.levelFixedPoints ρW × schwedeSphereMaps X ρW ρV //
                  ∀ v, Y.blockStructureMap n m (m + n) (Nat.add_comm n m) v p.1.1 =
                    f.f _ (p.2.1 v)}),
              (∀ x, (s x).1.1 = levelFixedPointsMap f ρW x ∧
                ∀ v, (s x).1.2.1 v = X.blockStructureMap n m (m + n) (Nat.add_comm n m) v x.1) →
                s.IsWeakHomotopyEquiv := by
  refine and_congr Iff.rfl (forall_congr' fun G => ?_)
  refine forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ => ?_
  refine forall_congr' fun m => forall_congr' fun n => forall_congr' fun ρW => ?_
  refine forall_congr' fun ρV => forall_congr' fun _ => forall_congr' fun _ => ?_
  exact forall_congr' fun _ => globalSquareComparison_isWeakHomotopyEquiv_iff f ρW ρV

/-- The same reading of the square for `F`-global fibrations, `G` running over `F`.
Catalogue: ht-def-f-global-fibration-of-orthogonal-spectra. -/
theorem fGlobalFibrations_iff_schwede (F : ∀ (K : Type) [Group K] [TopologicalSpace K], Prop)
    {X Y : OrthogonalSpectrum.{u}} (f : X ⟶ Y) :
    fGlobalFibrations F f ↔
      (∀ (m : ℕ), ∀ H ∈ GlobalFamily.orthogonal F m,
        TopCat.IsSerreFibration (TopCat.ofHom (levelFixedPointsMap f H.subtype))) ∧
      ∀ (G : Type) [Group G] [TopologicalSpace G], F G →
        ∀ (m n : ℕ) (ρW : G →* O(m)) (ρV : G →* O(n)), Continuous ρW → Continuous ρV →
          Function.Injective ρW →
            ∀ s : C(X.levelFixedPoints ρW,
                {p : Y.levelFixedPoints ρW × schwedeSphereMaps X ρW ρV //
                  ∀ v, Y.blockStructureMap n m (m + n) (Nat.add_comm n m) v p.1.1 =
                    f.f _ (p.2.1 v)}),
              (∀ x, (s x).1.1 = levelFixedPointsMap f ρW x ∧
                ∀ v, (s x).1.2.1 v = X.blockStructureMap n m (m + n) (Nat.add_comm n m) v x.1) →
                s.IsWeakHomotopyEquiv := by
  refine and_congr Iff.rfl (forall_congr' fun G => ?_)
  refine forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ => ?_
  refine forall_congr' fun m => forall_congr' fun n => forall_congr' fun ρW => ?_
  refine forall_congr' fun ρV => forall_congr' fun _ => forall_congr' fun _ => ?_
  exact forall_congr' fun _ => globalSquareComparison_isWeakHomotopyEquiv_iff f ρW ρV

/-- `♮` in Schwede's coordinates: `(σ; τ₁, …, τ_k)` is `⟨τ ∘ σ⁻¹, σ⟩`, and `♮` sends the
lexicographic index of `(i, j)` to that of `(σ i, τᵢ j)`.
Catalogue: ht-con-conceptual-factorization-of-the-homomorphism-and-canonicity. -/
theorem wreathLex_apply_schwede (k m : ℕ) (σ : Equiv.Perm (Fin k))
    (τ : Fin k → Equiv.Perm (Fin m)) (i : Fin k) (j : Fin m) :
    Equiv.Perm.wreathLex k m ⟨fun a => τ (σ⁻¹ a), σ⟩ (finProdFinEquiv (i, j)) =
      finProdFinEquiv (σ i, τ i j) := by
  simp only [Equiv.Perm.wreathLex, MonoidHom.coe_comp, MulEquiv.coe_toMonoidHom,
    Function.comp_apply, Equiv.permCongrHom, MulEquiv.coe_mk, Equiv.permCongr_apply,
    Equiv.symm_apply_apply, WreathProduct.toPerm, MonoidHom.coe_mk, OneHom.coe_mk,
    Equiv.coe_fn_mk, Equiv.Perm.smul_def, Equiv.Perm.inv_def, Equiv.symm_apply_apply]

/-- `(σ; τ) ↦ ⟨τ ∘ σ⁻¹, σ⟩` carries Schwede's law `(σ; τ)(σ'; τ') = (σσ'; τ_{σ'(i)} τ'ᵢ)` to the
product of the wreath product.
Law as printed in Construction 2.2.3 (printed p. 112) for Σ_m ≀ G.
Catalogue: ht-con-conceptual-factorization-of-the-homomorphism-and-canonicity. -/
theorem wreathProduct_mul_schwede (k m : ℕ) (σ σ' : Equiv.Perm (Fin k))
    (τ τ' : Fin k → Equiv.Perm (Fin m)) :
    (⟨fun a => τ (σ⁻¹ a), σ⟩ * ⟨fun a => τ' (σ'⁻¹ a), σ'⟩ :
        WreathProduct (Equiv.Perm (Fin k)) (Fin k) (Equiv.Perm (Fin m))) =
      ⟨fun a => (fun i => τ (σ' i) * τ' i) ((σ * σ')⁻¹ a), σ * σ'⟩ := by
  refine SemidirectProduct.ext ?_ rfl
  funext a
  rw [SemidirectProduct.mul_left]
  show τ (σ⁻¹ a) * τ' (σ'⁻¹ (σ⁻¹ a)) = τ (σ' ((σ * σ')⁻¹ a)) * τ' ((σ * σ')⁻¹ a)
  simp only [mul_inv_rev, Equiv.Perm.mul_apply, Equiv.Perm.inv_def, Equiv.apply_symm_apply]

/-- At `k = m = 2`, `σ = (0 1)`, `τ₀ = (0 1)`, `τ₁ = 1`: Schwede's `(σ; τ)` sends `(0, 0)` to
`(1, 1)`, while the untwisted `⟨τ, σ⟩` sends it to `(1, 0)`.
Catalogue: ht-con-conceptual-factorization-of-the-homomorphism-and-canonicity. -/
theorem wreathLex_untwisted_differs :
    Equiv.Perm.wreathLex 2 2
        ⟨fun a => (fun i : Fin 2 => if i = 0 then Equiv.swap 0 1 else 1)
          ((Equiv.swap 0 1)⁻¹ a), Equiv.swap 0 1⟩ (finProdFinEquiv (0, 0)) =
        finProdFinEquiv (1, 1) ∧
      Equiv.Perm.wreathLex 2 2
        ⟨fun i : Fin 2 => if i = 0 then Equiv.swap 0 1 else 1, Equiv.swap 0 1⟩
          (finProdFinEquiv (0, 0)) = finProdFinEquiv (1, 0) := by
  decide

end SchwedeDictionary

/-- Some strong level fibration is not a strong level equivalence (`Bool → ∗`): fails when the
two classes are confused, either one defined by the other's condition.
Catalogue: ht-def-level-fibration-3. -/
theorem exists_strongLevelFibration_not_strongLevelEquivalence :
    ∃ (X Y : OrthogonalSpectrum.{0}) (f : X ⟶ Y),
      strongLevelFibrations f ∧ ¬ strongLevelEquivalences f :=
  ⟨_, _, fBool, strongLevelFibrations_fBool, not_strongLevelEquivalences_fBool⟩

/-- Some strong level fibration is not a global fibration (`Bool → ∗`): fails when the
homotopy-cartesian square condition is dropped.
Catalogue: ht-def-global-fibration-of-orthogonal-spectra. -/
theorem exists_strongLevelFibration_not_globalFibration :
    ∃ (X Y : OrthogonalSpectrum.{0}) (f : X ⟶ Y), strongLevelFibrations f ∧ ¬ globalFibrations f :=
  ⟨_, _, fBool, strongLevelFibrations_fBool, not_globalFibrations_fBool⟩

/-- Global fibrations are strong level fibrations: fails when the strong level conjunct is dropped.
Catalogue: ht-def-global-fibration-of-orthogonal-spectra. -/
theorem strongLevelFibrations_of_globalFibrations :
    ∀ {X Y : OrthogonalSpectrum.{0}} (f : X ⟶ Y), globalFibrations f → strongLevelFibrations f :=
  fun _ h => h.1

/-- Some strong level fibration is not an `All`-global fibration (`Bool → ∗`): fails when the
square condition of `F`-global fibrations is dropped.
Catalogue: ht-def-f-global-fibration-of-orthogonal-spectra. -/
theorem exists_strongLevelFibration_not_fGlobalFibration_all :
    ∃ (X Y : OrthogonalSpectrum.{0}) (f : X ⟶ Y),
      strongLevelFibrations f ∧ ¬ fGlobalFibrations (fun _ _ _ => True) f :=
  ⟨_, _, fBool, strongLevelFibrations_fBool, not_fGlobalFibrations_fBool⟩

/-- `All`-global fibrations are strong level fibrations: fails when the `F`-level part is dropped.
Catalogue: ht-def-f-global-fibration-of-orthogonal-spectra. -/
theorem strongLevelFibrations_of_fGlobalFibrations_all :
    ∀ {X Y : OrthogonalSpectrum.{0}} (f : X ⟶ Y),
      fGlobalFibrations (fun _ _ _ => True) f → strongLevelFibrations f :=
  fun _ h m H hH => h.1 m H ((GlobalFamily.mem_restrict _ _ H).2 ⟨hH, trivial⟩)

/-- For the empty family, some `F`-global fibration is not a strong level fibration (`∗ → [0, 1]`):
fails when the level part runs over all closed subgroups instead of `F(m)`.
Catalogue: ht-def-f-global-fibration-of-orthogonal-spectra. -/
theorem exists_fGlobalFibration_empty_not_strongLevelFibration :
    ∃ (X Y : OrthogonalSpectrum.{0}) (f : X ⟶ Y),
      fGlobalFibrations (fun _ _ _ => False) f ∧ ¬ strongLevelFibrations f :=
  ⟨_, _, fI, fGlobalFibrations_empty fI, not_strongLevelFibrations_fI⟩

/-- Being an `F`-Ω-spectrum depends on `F`: `const Bool` is one for the empty family, not for
`All`. Fails when the family hypothesis is inverted or ignored.
Catalogue: ht-def-f-spectrum. -/
theorem exists_isFOmegaSpectrum_empty_not_all :
    ∃ X : OrthogonalSpectrum.{0},
      IsFOmegaSpectrum (fun _ _ _ => False) X ∧ ¬ IsFOmegaSpectrum (fun _ _ _ => True) X :=
  ⟨_, isFOmegaSpectrum_empty _, not_isFOmegaSpectrum_constBool⟩

end OrthogonalSpectrum.ModelStructureSanity

end
