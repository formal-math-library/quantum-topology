import Canon.AlgebraicGeometry.CautisKamnitzer.KernelSheaves
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Charts.Examples
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Charts.LocusPoints
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.LociExamples

noncomputable section

open Submodule LaurentPolynomial LaurentCoaction AlgebraicGeometry GradedRingDiagram

open scoped TensorProduct

namespace CautisKamnitzer

variable {N : ℕ}

/-- The span of some basis vectors consists of the vectors supported on them. -/
theorem mem_span_single_iff {ι : Type} [Finite ι] [DecidableEq ι] (q : Set ι) (v : ι → ℂ) :
    v ∈ span ℂ ((fun p => (Pi.single p 1 : ι → ℂ)) '' q) ↔ ∀ p, p ∉ q → v p = 0 := by
  have := Fintype.ofFinite ι
  constructor
  · intro hv p hp
    induction hv using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨r, hr, rfl⟩ := hv
      exact Pi.single_eq_of_ne (fun h : p = r => hp (h ▸ hr)) _
    | zero => rfl
    | add x y _ _ hx hy => rw [Pi.add_apply, hx, hy, add_zero]
    | smul c x _ hx => rw [Pi.smul_apply, hx, smul_zero]
  · intro h
    rw [pi_eq_sum_univ' v]
    refine sum_mem fun p _ => ?_
    by_cases hp : p ∈ q
    · exact smul_mem _ _ (subset_span ⟨p, hp, rfl⟩)
    · rw [h p hp, zero_smul]; exact zero_mem _

/-- The preimage under `z` of a coordinate subspace. -/
theorem comap_shift_span_single (q : Set (Fin 2 × Fin N)) :
    (span ℂ ((fun p => (Pi.single p 1 : Fin 2 × Fin N → ℂ)) '' q)).comap (shift ℂ N) =
      span ℂ ((fun p => (Pi.single p 1 : Fin 2 × Fin N → ℂ)) ''
        {p | ∀ h : 0 < (p.2 : ℕ), (p.1, (⟨(p.2 : ℕ) - 1, by omega⟩ : Fin N)) ∈ q}) := by
  ext v
  rw [mem_comap, mem_span_single_iff, mem_span_single_iff]
  constructor
  · intro h p hp
    simp only [Set.mem_ofPred_eq, not_forall] at hp
    obtain ⟨hpos, hp⟩ := hp
    have hlt : (p.2 : ℕ) - 1 + 1 < N := by omega
    have := h _ hp
    simp only [shift, LinearMap.coe_mk, AddHom.coe_mk, dif_pos hlt] at this
    convert this using 2
    exact Prod.ext rfl (Fin.ext (by simp; omega))
  · intro h p hp
    simp only [shift, LinearMap.coe_mk, AddHom.coe_mk]
    split_ifs with hlt
    · refine h _ fun hq => hp ?_
      have := hq (Nat.succ_pos _)
      simpa using this
    · rfl

/-- **The fixed point of a word**: the chain of the spans of the stacks of its letters. -/
theorem exists_word_point {n : ℕ} (hn : n ≤ N) (v : Fin n → Fin 2) :
    ∃ L : Chain ℂ N n, L.IsFramedBy (wordFrame hn v) ∧
      ∀ i : Fin (n + 1), L.space i =
        span ℂ ((fun p => (Pi.single p 1 : Fin 2 × Fin N → ℂ)) '' Set.range (wordFrame hn v i)) := by
  set w : ℕ → Fin 2 := fun k => if h : k < n then v ⟨k, h⟩ else 0
  let S (i : Fin (n + 1)) : Submodule ℂ (Fin 2 × Fin N → ℂ) :=
    span ℂ ((fun p => (Pi.single p 1 : Fin 2 × Fin N → ℂ)) '' Set.range (wordFrame hn v i))
  have hinj (i : Fin (n + 1)) : Function.Injective (wordFrame hn v i) := by
    intro a b h
    have h₁ : w a = w b := congrArg Prod.fst h
    have h₂ : height w a (w a) = height w b (w b) := congrArg (fun p => ((p.2 : Fin N) : ℕ)) h
    by_contra hne
    rw [← h₁] at h₂
    rcases lt_or_gt_of_ne (fun e : (a : ℕ) = b => hne (Fin.ext e)) with hlt | hlt
    · have := height_mono w hlt (w a)
      rw [height_succ, if_pos rfl] at this
      omega
    · have := height_mono w hlt (w a)
      rw [height_succ, if_pos h₁.symm] at this
      omega
  have hdim (i : Fin (n + 1)) : Module.finrank ℂ (S i) = (i : ℕ) := by
    have hli : LinearIndependent ℂ fun r => (Pi.single (wordFrame hn v i r) 1 :
        Fin 2 × Fin N → ℂ) := (Pi.linearIndependent_single_one _ ℂ).comp _ (hinj i)
    have := finrank_span_eq_card hli
    rw [Fintype.card_fin] at this
    show Module.finrank ℂ (span ℂ ((fun p => (Pi.single p 1 : Fin 2 × Fin N → ℂ)) ''
      Set.range (wordFrame hn v i))) = _
    rwa [← Set.range_comp]
  refine ⟨{
    space := S
    space_zero := by
      have : Set.range (wordFrame hn v (0 : Fin (n + 1))) = ∅ :=
        Set.range_eq_empty_iff.2 ⟨fun r => r.elim0⟩
      show span ℂ _ = ⊥
      rw [this, Set.image_empty, span_empty]
    le_succ := fun i => span_mono (Set.image_mono (by
      rintro _ ⟨r, rfl⟩
      exact ⟨⟨r, Nat.lt_succ_of_lt r.2⟩, rfl⟩))
    map_shift_le := fun i => map_le_iff_le_comap.2 (by
      rw [comap_shift_span_single]
      refine span_mono (Set.image_mono ?_)
      rintro _ ⟨r, rfl⟩ hpos
      have hpos : 0 < height w r (w r) := hpos
      obtain ⟨l, hl, hwl, hh⟩ := exists_height_eq w (j := height w r (w r) - 1)
        (show _ < height w r (w r) by omega)
      exact ⟨⟨l, by have := r.2; simp at this ⊢; omega⟩,
        Prod.ext hwl (Fin.ext (by show height w l (w l) = _; rw [hwl, hh]; rfl))⟩)
    finite_quotient := fun _ => inferInstance
    projective_quotient := fun _ => inferInstance
    rankAtStalk_quotient := fun i q => by
      rw [Module.rankAtStalk_eq_finrank_of_free, Pi.natCast_apply, Nat.cast_id]
      have := Submodule.finrank_quotient_add_finrank (S i)
      rw [hdim i, Module.finrank_pi, card_index] at this
      exact this }, fun i => ?_, fun i => rfl⟩
  refine ⟨Matrix.of fun x r => (Pi.single (wordFrame hn v i r) 1 : Fin 2 × Fin N → ℂ) x,
    Matrix.ext fun r r' => ?_, ?_⟩
  · rw [Matrix.submatrix_apply, Matrix.of_apply, id, Matrix.one_apply, Pi.single_apply]
    exact if_congr (hinj i).eq_iff rfl rfl
  · rw [Matrix.range_mulVecLin]
    show span ℂ _ = span ℂ _
    rw [← Set.range_comp]
    rfl

/-- At a pair of points fixed by the torus the functions of other weights than zero vanish. -/
theorem exists_fixed_pair {a b : ℕ} (ha : a ≤ N) (hb : b ≤ N) (d : ℤ) (w : Fin 2 → ℤ)
    {U : ChartSet a × ChartSet b} {K : Chain ℂ N a} {L : Chain ℂ N b}
    (hK : ∀ s ∈ chartFrames ha U.1, K.IsFramedBy s) (hL : ∀ s ∈ chartFrames hb U.2, L.IsFramedBy s)
    (hK' : ∀ k ≤ a, ∃ q : Set (Fin 2 × Fin N),
      K.member k = span ℂ ((fun p => (Pi.single p 1 : Fin 2 × Fin N → ℂ)) '' q))
    (hL' : ∀ k ≤ b, ∃ q : Set (Fin 2 × Fin N),
      L.member k = span ℂ ((fun p => (Pi.single p 1 : Fin 2 × Fin N → ℂ)) '' q)) :
    ∃ φ : ((chartDiagram ha d w).prod (chartDiagram hb d w)).ring U →ₐ[ℂ] ℂ,
      (chartChain ha U.1).map (φ.comp Algebra.TensorProduct.includeLeft).toRingHom = K ∧
      (chartChain hb U.2).map (φ.comp Algebra.TensorProduct.includeRight).toRingHom = L ∧
      ∀ k ≠ 0, ∀ f ∈ ((chartDiagram ha d w).prod (chartDiagram hb d w)).piece U k, φ f = 0 := by
  obtain ⟨φ₁, h₁, -⟩ := (isUniversalFor_chartChain ha U.1).2 ℂ K hK
  obtain ⟨φ₂, h₂, -⟩ := (isUniversalFor_chartChain hb U.2).2 ℂ L hL
  have f₁ : (mapCoeff φ₁).comp (chartCoaction ha d w U.1) =
      (IsScalarTower.toAlgHom ℂ ℂ ℂ[T;T⁻¹]).comp φ₁ :=
    (isUniversalFor_chartChain ha U.1).algHom_ext <| by
      rw [Chain.map_mapCoeff_coaction (isWeight_neg_torusWeight d w)
        (chartCoaction_spec ha d w U.1).1, h₁, Chain.scale_map_eq_self hK']
      exact ((congrArg (Chain.map C) h₁).symm.trans (Chain.map_map _ _ _))
  have f₂ : (mapCoeff φ₂).comp (chartCoaction hb d w U.2) =
      (IsScalarTower.toAlgHom ℂ ℂ ℂ[T;T⁻¹]).comp φ₂ :=
    (isUniversalFor_chartChain hb U.2).algHom_ext <| by
      rw [Chain.map_mapCoeff_coaction (isWeight_neg_torusWeight d w)
        (chartCoaction_spec hb d w U.2).1, h₂, Chain.scale_map_eq_self hL']
      exact ((congrArg (Chain.map C) h₂).symm.trans (Chain.map_map _ _ _))
  let φ : ((chartDiagram ha d w).prod (chartDiagram hb d w)).ring U →ₐ[ℂ] ℂ :=
    Algebra.TensorProduct.lift φ₁ φ₂ fun _ _ => Commute.all _ _
  have e₁ : φ.comp Algebra.TensorProduct.includeLeft = φ₁ :=
    Algebra.TensorProduct.lift_comp_includeLeft φ₁ φ₂ fun _ _ => Commute.all _ _
  have e₂ : φ.comp Algebra.TensorProduct.includeRight = φ₂ :=
    Algebra.TensorProduct.lift_comp_includeRight φ₁ φ₂ fun _ _ => Commute.all _ _
  refine ⟨φ, (congrArg (fun g : chartOverlap ha U.1 →ₐ[ℂ] ℂ =>
      (chartChain ha U.1).map g.toRingHom) e₁).trans h₁,
    (congrArg (fun g : chartOverlap hb U.2 →ₐ[ℂ] ℂ =>
      (chartChain hb U.2).map g.toRingHom) e₂).trans h₂, fun k hk f hf => ?_⟩
  refine apply_eq_zero_of_mapCoeff_eq φ (Algebra.TensorProduct.ext ?_ ?_) hk hf
  · refine (mapCoeff_prodCoaction_includeLeft (chartDiagram ha d w) (chartDiagram hb d w) U φ).trans ?_
    erw [e₁]
    refine f₁.trans ?_
    rw [← e₁]
    rfl
  · refine (mapCoeff_prodCoaction_includeRight (chartDiagram ha d w) (chartDiagram hb d w) U φ).trans ?_
    erw [e₂]
    refine f₂.trans ?_
    rw [← e₂]
    rfl

/-- The functions on the point `Y_0` are the scalars. -/
theorem exists_eq_algebraMap (N : ℕ) (d : ℤ) (w : Fin 2 → ℤ) (U : ChartSet 0 × ChartSet 0)
    (f : ((chartDiagram (Nat.zero_le N) d w).prod (chartDiagram (Nat.zero_le N) d w)).ring U) :
    ∃ c : ℂ, f = algebraMap ℂ _ c := by
  have h (V : ChartSet 0) (g : chartOverlap (Nat.zero_le N) V) :
      ∃ c : ℂ, g = algebraMap ℂ _ c := by
    obtain ⟨K, -, -⟩ := exists_word_point (Nat.zero_le N) (![] : Fin 0 → Fin 2)
    obtain ⟨φ, -, -⟩ := (isUniversalFor_chartChain (Nat.zero_le N) V).2 ℂ K fun s hs => by
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hs
      intro i
      obtain rfl := Fin.fin_one_eq_zero i
      rw [K.space_zero]
      exact ⟨0, Matrix.ext fun r => r.elim0, by
        rw [Matrix.mulVecLin_zero, LinearMap.range_zero]⟩
    have e : (Algebra.ofId ℂ (chartOverlap (Nat.zero_le N) V)).comp φ = AlgHom.id ℂ _ :=
      (isUniversalFor_chartChain (Nat.zero_le N) V).algHom_ext
        (Chain.subsingleton_zero.elim _ _)
    exact ⟨φ g, (DFunLike.congr_fun e g).symm⟩
  induction f using TensorProduct.induction_on with
  | zero => exact ⟨0, (map_zero _).symm⟩
  | tmul g g' =>
    obtain ⟨c, rfl⟩ := h U.1 g
    obtain ⟨c', rfl⟩ := h U.2 g'
    refine ⟨c * c', ?_⟩
    show _ = algebraMap ℂ (chartOverlap (Nat.zero_le N) U.1 ⊗[ℂ] chartOverlap (Nat.zero_le N) U.2) _
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
      Algebra.algebraMap_eq_smul_one, Algebra.TensorProduct.one_def]
    exact TensorProduct.smul_tmul_smul _ _ _ _
  | add g g' hg hg' =>
    obtain ⟨c, rfl⟩ := hg
    obtain ⟨c', rfl⟩ := hg'
    exact ⟨c + c', (map_add _ c c').symm⟩

end CautisKamnitzer
