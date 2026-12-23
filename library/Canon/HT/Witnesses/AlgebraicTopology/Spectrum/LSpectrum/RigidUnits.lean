import Canon.AlgebraicTopology.Spectrum.LSpectrum.RigidUnits
import Canon.AlgebraicTopology.Spectrum.LSpectrum.RigidUnits.Sanity
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
import Mathlib.CategoryTheory.SingleObj

open CategoryTheory Opposite Simplicial SimplicialObject CoordinateFree CoordinateFree.LSpace

noncomputable section

namespace HT.Witnesses.AlgebraicTopology.Spectrum.LSpectrum.RigidUnits

/-- `ℝ^∞`: the span of the standard basis vectors `eₙ` of `ℓ²(ℕ)`. -/
abbrev realInfty : Submodule ℝ (lp (fun _ : ℕ => ℝ) 2) :=
  Submodule.span ℝ (Set.range fun n : ℕ => lp.single 2 n (1 : ℝ))

/-- The standard basis vectors of `ℓ²(ℕ)` are orthonormal. -/
theorem orthonormal_single : Orthonormal ℝ fun n : ℕ => lp.single 2 n (1 : ℝ) := by
  rw [orthonormal_iff_ite]
  intro i j
  rw [lp.inner_single_left, lp.single_apply]
  by_cases h : i = j
  · subst h; simp
  · simp [h]

/-- `ℝ^∞` has countably infinite dimension: it is a universe. -/
instance isUniverse_realInfty : IsUniverse realInfty :=
  ⟨(rank_span orthonormal_single.linearIndependent).trans
    ((Cardinal.mk_range_eq _ orthonormal_single.linearIndependent.injective).trans
      Cardinal.mk_nat)⟩

open WithLp

/-- The Hamel basis `eₙ` of `ℝ^∞`. -/
def basisInfty : Module.Basis ℕ ℝ realInfty :=
  Module.Basis.span orthonormal_single.linearIndependent

theorem basisInfty_coe (n : ℕ) : (basisInfty n : lp (fun _ : ℕ => ℝ) 2) = lp.single 2 n 1 := by
  simp [basisInfty, Module.Basis.span_apply]

theorem orthonormal_basisInfty : Orthonormal ℝ basisInfty := by
  rw [orthonormal_iff_ite]
  intro i j
  rw [Submodule.coe_inner, basisInfty_coe, basisInfty_coe]
  exact orthonormal_iff_ite.1 orthonormal_single i j

/-- The isometry `ℝ^∞ → ℝ^∞`, `eₙ ↦ vₙ`, of an orthonormal sequence. -/
def isoOfSeq (v : ℕ → realInfty) (hv : Orthonormal ℝ v) : realInfty →ₗᵢ[ℝ] realInfty :=
  (basisInfty.constr ℝ v).isometryOfOrthonormal orthonormal_basisInfty
    (by simpa [Function.comp_def, Module.Basis.constr_basis] using hv)

theorem isoOfSeq_basis (v : ℕ → realInfty) (hv : Orthonormal ℝ v) (n : ℕ) :
    isoOfSeq v hv (basisInfty n) = v n := by
  simp [isoOfSeq, LinearMap.coe_isometryOfOrthonormal, Module.Basis.constr_basis]

/-- Every isometry of `ℝ^∞` has a unit vector in its range orthogonal to finitely many given
vectors. -/
theorem exists_unit_perp (x : realInfty →ₗᵢ[ℝ] realInfty) (S : List realInfty) :
    ∃ w : realInfty, ‖w‖ = 1 ∧ ∀ s ∈ S, inner ℝ s (x w) = 0 := by
  classical
  set N := S.length
  let c : (Fin (N + 1) → ℝ) →ₗ[ℝ] realInfty :=
    Fintype.linearCombination ℝ fun k : Fin (N + 1) => basisInfty k
  let φ : (Fin (N + 1) → ℝ) →ₗ[ℝ] (Fin N → ℝ) :=
    LinearMap.pi fun i => (innerₛₗ ℝ (S.get i)).comp (x.toLinearMap.comp c)
  have hker : LinearMap.ker φ ≠ ⊥ := φ.ker_ne_bot_of_finrank_lt (by simp)
  obtain ⟨a, ha, ha0⟩ := (Submodule.ne_bot_iff _).1 hker
  have hw : c a ≠ 0 := by
    intro h
    refine ha0 (funext fun k => ?_)
    have hli := basisInfty.linearIndependent.comp (fun k : Fin (N + 1) => (k : ℕ)) Fin.val_injective
    exact Fintype.linearIndependent_iff.1 hli a (by simpa [c, Fintype.linearCombination_apply]
      using h) k
  refine ⟨‖c a‖⁻¹ • c a, norm_smul_inv_norm hw, fun s hs => ?_⟩
  obtain ⟨i, rfl⟩ := List.get_of_mem hs
  have := congrFun ha i
  have h' : inner ℝ (S.get i) (x (c a)) = 0 := this
  rw [map_smul]
  have h'' := real_inner_smul_right (S.get i) (x (c a)) ‖c a‖⁻¹
  rw [h', mul_zero] at h''
  exact h''

section Sequence

variable (x : ℕ → (realInfty →ₗᵢ[ℝ] realInfty))

/-- A unit vector `w` with `x w` orthogonal to `S`. -/
def pickPerp (y : realInfty →ₗᵢ[ℝ] realInfty) (S : List realInfty) : realInfty :=
  (exists_unit_perp y S).choose

/-- The first `n` vectors `x₀ w₀, …, x_{n-1} w_{n-1}` of the Gram–Schmidt-type sequence. -/
def perpPrefix (n : ℕ) : List realInfty :=
  Nat.rec [] (fun n S => S ++ [x n (pickPerp (x n) S)]) n

/-- `wₙ`, a unit vector with `xₙ wₙ ⊥ x_m w_m` for `m < n`. -/
def perpW (n : ℕ) : realInfty := pickPerp (x n) (perpPrefix x n)

/-- `vₙ = xₙ wₙ`. -/
def perpV (n : ℕ) : realInfty := x n (perpW x n)

theorem perpV_mem_prefix {m n : ℕ} (h : m < n) : perpV x m ∈ perpPrefix x n := by
  induction n with
  | zero => exact absurd h (Nat.not_lt_zero _)
  | succ n ih =>
    change perpV x m ∈ perpPrefix x n ++ [perpV x n]
    rw [List.mem_append]
    rcases Nat.lt_succ_iff_lt_or_eq.1 h with h | rfl
    · exact Or.inl (ih h)
    · exact Or.inr (List.mem_singleton.2 rfl)

theorem norm_perpW (n : ℕ) : ‖perpW x n‖ = 1 := (exists_unit_perp (x n) _).choose_spec.1

theorem orthonormal_perpV : Orthonormal ℝ (perpV x) := by
  have key : ∀ m n, m < n → inner ℝ (perpV x m) (perpV x n) = 0 := fun m n h =>
    (exists_unit_perp (x n) _).choose_spec.2 _ (perpV_mem_prefix x h)
  refine ⟨fun n => by rw [perpV, LinearIsometry.norm_map, norm_perpW], fun m n hmn => ?_⟩
  rcases lt_or_gt_of_ne hmn with h | h
  · exact key m n h
  · rw [real_inner_comm]; exact key n m h

theorem orthonormal_perpW {ι : Type*} (e : ι → ℕ) (he : Function.Injective e)
    (y : realInfty →ₗᵢ[ℝ] realInfty) (hy : ∀ i, x (e i) = y) :
    Orthonormal ℝ fun i => perpW x (e i) := by
  refine ⟨fun i => norm_perpW x _, fun i j hij => ?_⟩
  have h := (orthonormal_perpV x).2 (he.ne hij)
  simp only [perpV, hy] at h
  rwa [y.inner_map_map] at h

end Sequence

/-- `Uⁿ` for `U = ℝ^∞`. -/
abbrev PInfty (n : ℕ) := PiLp 2 fun _ : Fin n => realInfty

/-- The inner product of `(ℝ^∞)ⁿ` (instance shortcut). -/
instance (n : ℕ) : InnerProductSpace ℝ (PInfty n) := PiLp.innerProductSpace _

/-- The basis `(0, …, eᵢ, …, 0)` (slot `j`) of `(ℝ^∞)ⁿ`. -/
def basisP (n : ℕ) : Module.Basis (Σ _ : Fin n, ℕ) ℝ (PInfty n) :=
  (Pi.basis fun _ : Fin n => basisInfty).map (WithLp.linearEquiv 2 ℝ (Fin n → realInfty)).symm

theorem basisP_apply (n : ℕ) (p : Σ _ : Fin n, ℕ) :
    basisP n p = PiLp.single 2 p.1 (basisInfty p.2) := by
  ext l
  simp [basisP, Pi.basis_apply]

theorem inner_single_single (n : ℕ) (j k : Fin n) (a b : realInfty) :
    inner ℝ (PiLp.single 2 j a : PInfty n) (PiLp.single 2 k b) =
      if j = k then inner ℝ a b else 0 := by
  rw [PiLp.inner_apply]
  by_cases h : j = k
  · subst h
    rw [if_pos rfl, Finset.sum_eq_single j (fun l _ hl => by simp [hl]) (by simp)]
    simp
  · rw [if_neg h]
    refine Finset.sum_eq_zero fun l _ => ?_
    by_cases hl : l = j
    · subst hl; simp [Ne.symm h]
    · simp [hl]

theorem orthonormal_basisP (n : ℕ) : Orthonormal ℝ (basisP n) := by
  rw [orthonormal_iff_ite]
  rintro ⟨j, i⟩ ⟨k, l⟩
  rw [basisP_apply, basisP_apply, inner_single_single]
  by_cases h : j = k
  · subst h
    rw [if_pos rfl, orthonormal_iff_ite.1 orthonormal_basisInfty]
    simp
  · rw [if_neg h, if_neg fun h' => h (congrArg Sigma.fst h')]

/-- The point of `ℒ(n)` sending the basis vector `(0, …, eᵢ, …, 0)` (slot `j`) to `v(j, i)`, for an
orthonormal family `v`. -/
def isoP {n : ℕ} (v : (Σ _ : Fin n, ℕ) → realInfty) (hv : Orthonormal ℝ v) :
    PInfty n →ₗᵢ[ℝ] realInfty :=
  ((basisP n).constr ℝ v).isometryOfOrthonormal (orthonormal_basisP n)
    (by simpa [Function.comp_def, Module.Basis.constr_basis] using hv)

theorem isoP_single {n : ℕ} (v : (Σ _ : Fin n, ℕ) → realInfty) (hv : Orthonormal ℝ v)
    (j : Fin n) (i : ℕ) :
    isoP v hv (PiLp.single 2 j (basisInfty i)) = v ⟨j, i⟩ := by
  rw [show (PiLp.single 2 j (basisInfty i) : PInfty n) = basisP n ⟨j, i⟩ from
    (basisP_apply n ⟨j, i⟩).symm]
  simp [isoP, LinearMap.coe_isometryOfOrthonormal, Module.Basis.constr_basis]

/-- The inclusion of slot `j`, `U → Uⁿ`. -/
def slot {n : ℕ} (j : Fin n) : realInfty →ₗᵢ[ℝ] PInfty n where
  toLinearMap := (WithLp.linearEquiv 2 ℝ (Fin n → realInfty)).symm.toLinearMap ∘ₗ
    LinearMap.single ℝ (fun _ : Fin n => realInfty) j
  norm_map' u := by
    change ‖PiLp.single (β := fun _ : Fin n => realInfty) 2 j u‖ = ‖u‖
    exact PiLp.norm_single 2 (fun _ : Fin n => realInfty) j u

theorem slot_apply {n : ℕ} (j : Fin n) (u : realInfty) :
    slot j u = PiLp.single (β := fun _ : Fin n => realInfty) 2 j u := rfl

theorem partialSum_insertNth {k : ℕ} (m : Fin k → ℤ) (j : Fin (k + 1)) :
    Fin.partialSum (Fin.insertNth j 0 m) = Fin.partialSum m ∘ j.predAbove := by
  ext i
  induction i using Fin.inductionOn with
  | zero => simp
  | succ i hi =>
    simp only [Function.comp_apply] at hi ⊢
    rw [Fin.partialSum_succ, hi]
    rcases Fin.eq_self_or_eq_succAbove j i with rfl | ⟨i', rfl⟩
    · rw [Fin.insertNth_apply_same, add_zero, Fin.predAbove_castSucc_self,
        Fin.predAbove_succ_self]
    · rw [Fin.insertNth_apply_succAbove]
      have h₁ : j.predAbove (j.succAbove i').castSucc = i'.castSucc := by
        rcases lt_or_ge i'.castSucc j with h | h
        · rw [Fin.succAbove_of_castSucc_lt _ _ h, Fin.predAbove_of_le_castSucc _ _
            (by simp only [Fin.le_def, Fin.lt_def, Fin.val_castSucc] at h ⊢; omega)]
          ext; simp
        · rw [Fin.succAbove_of_le_castSucc _ _ h, Fin.predAbove_of_castSucc_lt _ _
            (by simp only [Fin.le_def, Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at h ⊢; omega)]
          ext; simp
      have h₂ : j.predAbove (j.succAbove i').succ = i'.succ := by
        rcases lt_or_ge i'.castSucc j with h | h
        · rw [Fin.succAbove_of_castSucc_lt _ _ h, Fin.predAbove_of_le_castSucc _ _
            (by simp only [Fin.le_def, Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at h ⊢; omega)]
          ext; simp
        · rw [Fin.succAbove_of_le_castSucc _ _ h, Fin.predAbove_of_castSucc_lt _ _
            (by simp only [Fin.le_def, Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at h ⊢; omega)]
          ext; simp
      rw [h₁, h₂, Fin.partialSum_succ]

/-- `s ∼ t` when `s - t` is constant. -/
def ShiftRel (k : ℕ) (s t : Fin (k + 1) → ℤ) : Prop := ∃ c : ℤ, s = t + fun _ => c

theorem shiftRel_equivalence (k : ℕ) : Equivalence (ShiftRel k) :=
  ⟨fun s => ⟨0, by ext; simp⟩, fun ⟨c, h⟩ => ⟨-c, by rw [h]; ext; simp⟩,
    fun ⟨c, h⟩ ⟨d, h'⟩ => ⟨d + c, by rw [h, h']; ext; simp [add_assoc]⟩⟩

/-- `E_•ℤ`: `k ↦ ℤ^{k+1}`, faces and degeneracies by precomposition. -/
def simplexE : SimplicialObject Type where
  obj n := Fin (n.unop.len + 1) → ℤ
  map θ := TypeCat.ofHom fun s => s ∘ θ.unop.toOrderHom
  map_id _ := rfl
  map_comp _ _ := rfl

/-- `B_•ℤ`: `k ↦ ℤ^{k+1}/ℤ` (modulo constants). -/
def simplexB : SimplicialObject Type where
  obj n := Quot (ShiftRel n.unop.len)
  map θ := TypeCat.ofHom <|
    Quot.map (· ∘ θ.unop.toOrderHom) fun _ _ ⟨c, h⟩ => ⟨c, by rw [h]; rfl⟩
  map_id _ := by ext q; induction q using Quot.ind; rfl
  map_comp _ _ := by ext q; induction q using Quot.ind; rfl

/-- `E_•ℤ → B_•ℤ`. -/
def simplexCollapse : simplexE ⟶ simplexB where
  app _ := TypeCat.ofHom (Quot.mk _)

/-- `[m₁, …, m_k, y] ↦ (Σ_{l<i} m_l - Σ m - y)_i`, the levels `ℤ^k × ℤ ≅ ℤ^{k+1}` of
`B_•(∗, ℤ, ℤ)`. -/
def eCoord {k : ℕ} (m : Fin k → ℤ) (y : ℤ) : Fin (k + 1) → ℤ :=
  fun i => Fin.partialSum m i - (Fin.partialSum m (Fin.last k) + y)

theorem eCoord_injective {k : ℕ} {m m' : Fin k → ℤ} {y y' : ℤ} (c : ℤ)
    (h : eCoord m y = eCoord m' y' + fun _ => c) : m = m' := by
  funext i
  have h₁ := congrFun h i.succ
  have h₂ := congrFun h i.castSucc
  simp only [eCoord, Pi.add_apply, Fin.partialSum_succ] at h₁ h₂
  linarith

theorem eCoord_last {k : ℕ} (m : Fin k → ℤ) (y : ℤ) : eCoord m y (Fin.last k) = -y := by
  simp [eCoord]

theorem eCoord_surjective {k : ℕ} (s : Fin (k + 1) → ℤ) :
    eCoord (fun i => -s i.castSucc + s i.succ) (-s (Fin.last k)) = s := by
  have h := Fin.partialSum_left_neg s
  funext i
  have hi := congrFun h i
  have hl := congrFun h (Fin.last k)
  change s 0 + _ = _ at hi hl
  simp only [eCoord]
  linarith

theorem eCoord_comp_zero {k : ℕ} (m : Fin (k + 1) → ℤ) (y : ℤ) :
    eCoord m y ∘ (0 : Fin (k + 2)).succAbove = eCoord (Fin.tail m) y := by
  funext i
  simp only [Function.comp_apply, Fin.succAbove_zero, eCoord]
  rw [← Fin.succ_last, Fin.partialSum_succ', Fin.partialSum_succ']
  ring

theorem eCoord_comp_last {k : ℕ} (m : Fin (k + 1) → ℤ) (y : ℤ) :
    eCoord m y ∘ (Fin.last (k + 1)).succAbove = eCoord (Fin.init m) (m (Fin.last k) + y) := by
  funext i
  simp only [Function.comp_apply, Fin.succAbove_last, eCoord]
  rw [← Fin.succ_last, Fin.partialSum_succ, Fin.partialSum_init, Fin.partialSum_init]
  ring

theorem eCoord_comp_inner {k : ℕ} (m : Fin (k + 1) → ℤ) (i : Fin k) (y : ℤ) :
    eCoord m y ∘ i.succ.castSucc.succAbove =
      eCoord (Fin.contractNth i.castSucc (· + ·) m) y := by
  have h := Fin.partialSum_contractNth m i.castSucc
  rw [Fin.succ_castSucc] at h
  have hl : i.succ.castSucc.succAbove (Fin.last k) = Fin.last (k + 1) := by
    have hi := i.isLt
    have hle : i.succ.castSucc ≤ (Fin.last k).castSucc := by
      rw [Fin.le_def]; simp only [Fin.val_castSucc, Fin.val_succ, Fin.val_last]; omega
    rw [Fin.succAbove_of_le_castSucc _ _ hle]; exact Fin.succ_last k
  funext j
  simp only [Function.comp_apply, eCoord, h, hl]

theorem eCoord_comp_predAbove {k : ℕ} (m : Fin k → ℤ) (j : Fin (k + 1)) (y : ℤ) :
    eCoord m y ∘ j.predAbove = eCoord (Fin.insertNth j 0 m) y := by
  have hl : j.predAbove (Fin.last (k + 1)) = Fin.last k := by
    rw [Fin.predAbove_of_castSucc_lt _ _ (Fin.castSucc_lt_last j), Fin.pred_last]
  funext i
  simp only [Function.comp_apply, eCoord, partialSum_insertNth, hl]

theorem isQuotientMap_of_discrete {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
    [DiscreteTopology B] (f : A → B) (hf : Continuous f) (hs : Function.Surjective f) :
    Topology.IsQuotientMap f :=
  (Topology.isQuotientMap_iff f).2 ⟨⟨le_antisymm
    (by rw [DiscreteTopology.eq_bot (α := B)]; exact bot_le) hf.coinduced_le⟩, hs⟩

/-- `s ↦ s - c`: translation by a constant, a simplicial automorphism of `E_•ℤ`. -/
def simplexShift (c : ℤ) : simplexE ⟶ simplexE where
  app n := TypeCat.ofHom fun s : Fin (n.unop.len + 1) → ℤ => s - fun _ => c
  naturality _ _ _ := rfl

/-- Translating by a constant does not change the class modulo constants. -/
theorem simplexShift_collapse (c : ℤ) : simplexShift c ≫ simplexCollapse = simplexCollapse := by
  ext n s
  exact Quot.sound ⟨-c, by funext i; change s i - c = s i + -c; ring⟩

/-- `eCoord m (y + y') = eCoord m y - y'`: the last factor acts by translation. -/
theorem eCoord_add {k : ℕ} (m : Fin k → ℤ) (y y' : ℤ) :
    eCoord m (y + y') = eCoord m y - fun _ => y' := by
  funext i; simp only [eCoord, Pi.sub_apply]; ring

/-- `|f| |x, t| = |f x, t|`. -/
theorem geometricRealization_map_mk {X Y : SimplicialObject TopCat.{0}} (f : X ⟶ Y) (k : ℕ)
    (x : X _⦋k⦌) (t : SimplexCategory.toTop.{0}.obj ⦋k⦌) :
    (geometricRealization.map f).hom (realizationMk X k x t) =
      realizationMk Y k ((f.app (op ⦋k⦌)).hom x) t :=
  ConcreteCategory.congr_hom
    (Limits.coend.ι_map ((SimplexCategory.realizationBifunctor (𝟭 _)).map f) ⦋k⦌) (x, t)

/-- The zero inner-product space `ℝ⁰` (not a universe). -/
abbrev U0 : Type := EuclideanSpace ℝ (Fin 0)

instance : Subsingleton U0 := ⟨fun _ _ => PiLp.ext fun i => i.elim0⟩

end HT.Witnesses.AlgebraicTopology.Spectrum.LSpectrum.RigidUnits
