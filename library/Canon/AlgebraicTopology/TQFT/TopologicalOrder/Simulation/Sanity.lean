import Canon.AlgebraicTopology.TQFT.TopologicalOrder.Simulation

universe v u

noncomputable section

open CategoryTheory MonoidalCategory Module

namespace CategoryTheory.MonoidalCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]

/-- `dim W = Σ_{a,b,c} dim Hom(a ⊗ b, c)`: the fusion multiplicities `N_{ab}^c`, summed. -/
theorem finrank_naturalQudit [Fintype (SimpleClass C)]
    [∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y)] :
    finrank ℂ (naturalQudit C) = ∑ a : SimpleClass C, ∑ b : SimpleClass C, ∑ c : SimpleClass C,
      finrank ℂ (a.1.out ⊗ b.1.out ⟶ c.1.out) := by
  rw [Module.finrank_directSum, Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type]

omit [Linear ℂ C] in
open scoped Classical in
/-- With a simple unit, `W ≠ 0`: the vacuum channel `Hom(𝟙 ⊗ 𝟙, 𝟙) ∋ λ` is a summand. -/
theorem naturalQudit_nontrivial [Simple (𝟙_ C)] : Nontrivial (naturalQudit C) := by
  have hu : Simple (SimpleClass.unit : SimpleClass C).1.out := (SimpleClass.unit : SimpleClass C).2
  let e : (SimpleClass.unit : SimpleClass C).1.out ≅ 𝟙_ C :=
    Nonempty.some (α := _ ≅ 𝟙_ C) (_root_.Quotient.mk_out (s := isIsomorphicSetoid C) (𝟙_ C))
  let I := tensorIso e e ≪≫ λ_ (𝟙_ C) ≪≫ e.symm
  let β := fun abc : SimpleClass C × SimpleClass C × SimpleClass C =>
    abc.1.1.out ⊗ abc.2.1.1.out ⟶ abc.2.2.1.out
  let u := (SimpleClass.unit (C := C), SimpleClass.unit (C := C), SimpleClass.unit (C := C))
  refine ⟨DirectSum.of β u I.hom, 0, fun h => ?_⟩
  have hI : I.hom = 0 := DirectSum.of_injective (β := β) u (h.trans (map_zero _).symm)
  have := I.inv_hom_id
  rw [hI, Limits.comp_zero] at this
  exact id_nonzero _ this.symm

/-- No dense encoding of `N` qudits `ℂ^d` into fewer than `d^N` ground-state dimensions. -/
theorem DenseEncoding.isEmpty_of_lt {X t : C} {n N d : ℕ}
    [FiniteDimensional ℂ (anyonSpace X t n)] (h : finrank ℂ (anyonSpace X t n) < d ^ N) :
    IsEmpty (DenseEncoding X t n N d) := by
  refine ⟨fun E => ?_⟩
  have := LinearMap.finrank_le_finrank_of_injective E.injective
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_fin] at this
  omega

/-- Zero qudits (register `ℂ`): a dense encoding exists iff the ground-state space is nonzero. -/
theorem DenseEncoding.nonempty_zero_iff {X t : C} {n d : ℕ} :
    Nonempty (DenseEncoding X t n 0 d) ↔ Nontrivial (anyonSpace X t n) := by
  constructor
  · rintro ⟨E⟩
    refine ⟨E.encode 1, E.encode 0, fun h => ?_⟩
    have := congrFun (E.injective h) default
    simp at this
  · intro _
    obtain ⟨φ, hφ⟩ := exists_ne (0 : anyonSpace X t n)
    refine ⟨⟨LinearMap.smulRight (LinearMap.proj (default : Fin 0 → Fin d)) φ, fun v w h => ?_⟩⟩
    have h' : v default = w default :=
      smul_left_injective ℂ hφ (show v default • φ = w default • φ from h)
    funext c
    rwa [Subsingleton.elim c default]

/-- Zero qudits: the sparse encoding of `v : ℂ` is `v · (t → 𝟙)`, the outer fusion. -/
theorem SparseEncoding.encode_zero_qudits {X t : C} {k d : ℕ} (E : SparseEncoding X t 0 k d)
    (v : (Fin 0 → Fin d) → ℂ) : E.encode v = v default • E.outer := by
  simp only [Nat.mul_zero, SparseEncoding.encode, tensorPowMap, tensorPowMul, Iso.refl_hom,
    Fintype.linearCombination_apply, Finset.univ_unique, Finset.sum_singleton]
  have key : ∀ f : t ⟶ 𝟙_ C, f ≫ 𝟙 (𝟙_ C) ≫ 𝟙 (𝟙_ C) = f := fun f => by simp
  exact congrArg (v default • ·) (key E.outer)

/-- Zero qudits: the sparse encoding of the register `ℂ` is injective (the outer fusion is
nonzero). -/
theorem SparseEncoding.encode_injective_zero_qudits {X t : C} {k d : ℕ}
    (E : SparseEncoding X t 0 k d) : Function.Injective E.encode := by
  intro v w h
  rw [E.encode_zero_qudits, E.encode_zero_qudits] at h
  have h' : v default = w default := smul_left_injective ℂ E.outer_ne_zero h
  funext c
  rwa [Subsingleton.elim c default]

section Abelian

variable {C : Type*} [Category C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]

/-- One qudit, in an abelian (for example a fusion) category: the sparse encoding is injective.
The outer fusion `t → 𝟙 ⊗ t₀ ≅ t₀` is a nonzero map onto the simple charge, hence epi, and the
fusion trees are linearly independent. -/
theorem SparseEncoding.encode_injective_one_qudit {X t : C} {k d : ℕ}
    (E : SparseEncoding X t 1 k d) : Function.Injective E.encode := by
  have := E.simple_charge
  let e₁ : tensorPow E.charge 1 ≅ E.charge := λ_ E.charge
  let e₂ : tensorPow X k ≅ tensorPow (tensorPow X k) 1 := (λ_ (tensorPow X k)).symm
  have ho : E.outer ≫ e₁.hom ≠ 0 := fun h =>
    E.outer_ne_zero ((Preadditive.IsIso.comp_right_eq_zero _ _).1 h)
  have : Epi (E.outer ≫ e₁.hom) := epi_of_nonzero_to_simple ho
  have key : ∀ v, E.encode v = (E.outer ≫ e₁.hom) ≫ (∑ c, v c • E.fusionTree (c 0)) ≫
      e₂.hom ≫ (tensorPowMul X k 1).hom := by
    intro v
    simp only [SparseEncoding.encode, Fintype.linearCombination_apply, tensorPowMap,
      Preadditive.sum_comp, Preadditive.comp_sum, Linear.smul_comp, Linear.comp_smul]
    refine Finset.sum_congr rfl fun c _ => congrArg (v c • ·) ?_
    have h1 : (𝟙 (tensorPow E.charge 0) ⊗ₘ E.fusionTree (c (Fin.last 0)) :
        tensorPow E.charge 1 ⟶ tensorPow (tensorPow X k) 1) =
        e₁.hom ≫ E.fusionTree (c 0) ≫ e₂.hom :=
      (id_tensorHom _ _).trans (id_whiskerLeft _)
    rw [h1]
    simp only [Category.assoc]
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro v hv
  rw [key, ← Limits.comp_zero (f := E.outer ≫ e₁.hom), cancel_epi,
    Preadditive.IsIso.comp_right_eq_zero] at hv
  funext c
  exact Fintype.linearIndependent_iff.1 (E.linearIndependent.comp (fun c : Fin 1 → Fin d => c 0)
    fun a b h => funext fun j => by rwa [Subsingleton.elim j 0]) v hv c

end Abelian

end CategoryTheory.MonoidalCategory

namespace Matrix

/-- Circuits compose in list order: the second gate is applied after the first. -/
theorem ofCircuit_pair {d m : ℕ} (g h : Fin (m - 1) × Matrix (Fin 2 → Fin d) (Fin 2 → Fin d) ℂ) :
    ofCircuit m [g, h] = h.2.twoSiteAt m h.1 * g.2.twoSiteAt m g.1 := by
  simp [ofCircuit]

variable {ι E : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- A phase `ξ · 1` simulates the identity: simulation is up to an overall phase. -/
theorem smul_one_simulates (e : E →ₗᵢ[ℂ] EuclideanSpace ℂ ι) (ξ : Circle) :
    ((ξ : ℂ) • (1 : Matrix ι ι ℂ)).Simulates e LinearMap.id :=
  ⟨ξ, fun x => by simp [toEuclideanLin, toLpLin_one]⟩

/-- The zero matrix simulates nothing on a nonzero space: a phase is never `0`. -/
theorem not_zero_simulates [Nontrivial E] (e : E →ₗᵢ[ℂ] EuclideanSpace ℂ ι) :
    ¬ (0 : Matrix ι ι ℂ).Simulates e LinearMap.id := by
  rintro ⟨ξ, h⟩
  obtain ⟨x, hx⟩ := exists_ne (0 : E)
  have h2 := congrArg (‖·‖) (h x)
  simp only [map_zero, LinearMap.zero_apply, norm_zero, norm_smul, Circle.norm_coe,
    LinearIsometry.norm_map, LinearMap.id_apply, one_mul] at h2
  exact hx (norm_eq_zero.1 h2.symm)

end Matrix

namespace ColoredSurface.UnitaryModularFunctor

variable {C : Type*} [Category C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C] [IsFusionCategory ℂ C]
  [Simple (𝟙_ C)]

/-- If every mapping class acts by a phase, empty circuits simulate: efficiency holds with
`K = 0` for any unitary gate set and finite generating sets. -/
theorem efficientlySimulates_of_phase (V : UnitaryModularFunctor C) {ι : Type*}
    (Y : ι → ColoredSurface C) (S : ∀ i, Set (End (Y i))) (m : ι → ℕ)
    (e : ∀ i, V.obj (Y i) →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin (m i) → Fin (naturalQuditDim C)))
    (G : Finset (Matrix (Fin 2 → Fin (naturalQuditDim C)) (Fin 2 → Fin (naturalQuditDim C)) ℂ))
    (hG : ∀ g ∈ G, g ∈ Matrix.unitaryGroup _ ℂ)
    (hS : ∀ i, (S i).Finite ∧ Submonoid.closure (S i) = ⊤)
    (hV : ∀ i (f : End (Y i)), ∃ ξ : Circle,
      ∀ x, (V.map f : V.obj (Y i) →ₗ[ℂ] V.obj (Y i)) x = (ξ : ℂ) • x) :
    V.EfficientlySimulates Y S m e G := by
  refine ⟨hG, hS, 0, fun i w _ => ⟨[], by simp, by simp, ?_⟩⟩
  obtain ⟨ξ, hξ⟩ := hV i w.prod
  refine ⟨ξ⁻¹, fun x => ?_⟩
  simp only [Matrix.ofCircuit, List.foldl_nil, Matrix.toEuclideanLin, Matrix.toLpLin_one,
    LinearMap.id_apply, hξ x, map_smul, smul_smul, Circle.coe_inv,
    inv_mul_cancel₀ (Circle.coe_ne_zero ξ), one_smul]

/-- A gate set containing the zero matrix (not unitary) is never admissible. -/
theorem not_efficientlySimulates_of_zero_mem (V : UnitaryModularFunctor C) {ι : Type*}
    (Y : ι → ColoredSurface C) (S : ∀ i, Set (End (Y i))) (m : ι → ℕ)
    (e : ∀ i, V.obj (Y i) →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin (m i) → Fin (naturalQuditDim C)))
    (G : Finset (Matrix (Fin 2 → Fin (naturalQuditDim C)) (Fin 2 → Fin (naturalQuditDim C)) ℂ))
    (hd : 0 < naturalQuditDim C) (h0 : 0 ∈ G) :
    ¬ V.EfficientlySimulates Y S m e G := by
  rintro ⟨hG, -⟩
  have : Nonempty (Fin 2 → Fin (naturalQuditDim C)) := ⟨fun _ => ⟨0, hd⟩⟩
  have h := Matrix.mem_unitaryGroup_iff.1 (hG 0 h0)
  rw [zero_mul] at h
  exact zero_ne_one h

/-- The size bound is polynomial: with two qudits on every surface `Y i`, a generator of `S i`
whose simulating circuits over `G` all have length `≥ 2^i` rules out efficient simulation. -/
theorem not_efficientlySimulates_of_two_pow_le (V : UnitaryModularFunctor C)
    (Y : ℕ → ColoredSurface C) (S : ∀ i, Set (End (Y i))) (m : ℕ → ℕ)
    (e : ∀ i, V.obj (Y i) →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin (m i) → Fin (naturalQuditDim C)))
    (G : Finset (Matrix (Fin 2 → Fin (naturalQuditDim C)) (Fin 2 → Fin (naturalQuditDim C)) ℂ))
    (hm : ∀ i, m i = 2)
    (hS : ∀ i, ∃ s ∈ S i, ∀ c : List (Fin (m i - 1) × Matrix (Fin 2 → Fin (naturalQuditDim C))
        (Fin 2 → Fin (naturalQuditDim C)) ℂ), (∀ g ∈ c, g.2 ∈ G) →
        (Matrix.ofCircuit (m i) c).Simulates (e i) (V.map s) → 2 ^ i ≤ c.length) :
    ¬ V.EfficientlySimulates Y S m e G := by
  rintro ⟨-, -, K, hK⟩
  obtain ⟨s, hs, hlen⟩ := hS (3 * K)
  obtain ⟨c, hG, hc, hsim⟩ := hK (3 * K) [s] (by simpa using hs)
  rw [List.prod_singleton] at hsim
  have h2 := hlen c hG hsim
  have hc' : c.length ≤ K * (2 + 1 + 1) ^ K :=
    hc.trans_eq (by rw [hm, List.length_singleton])
  have h3 : K * (2 + 1 + 1) ^ K < 2 ^ (3 * K) :=
    calc K * (2 + 1 + 1) ^ K < 2 ^ K * (2 ^ 2) ^ K :=
          Nat.mul_lt_mul_of_pos_right K.lt_two_pow_self (pow_pos (by norm_num) K)
      _ = 2 ^ (3 * K) := by rw [← pow_mul, ← pow_add]; ring_nf
  omega

end ColoredSurface.UnitaryModularFunctor

