import Canon.AlgebraicTopology.Spectrum.Orthogonal.SmashProduct
import Canon.Lemmas.ComplementaryLemmas.ShiftedSpectrum.Zero

/-!
# Products of the spaces `X(V)`

A bimorphism of orthogonal spectra from `X` and `Y` to `Z` gives products
`X(V) × Y(W) → Z(V ⊕ W)`, natural in `V` and `W`, and a bimorphism from the shifts of `X` by `V` and
of `Y` by `W` to the shift of `Z` by `V ⊕ W`.
-/

namespace ComplementaryLemmas

universe u

open CategoryTheory OnePoint Module OrthogonalSpectrum OrthogonalSpectrum.ShiftBuild Topology
open scoped RealInnerProductSpace

noncomputable section

variable {V V' W W' : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [NormedAddCommGroup V'] [InnerProductSpace ℝ V'] [FiniteDimensional ℝ V']
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] [FiniteDimensional ℝ W']

section Frames

variable (V W) in
omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] in
/-- The inclusion of the first summand. -/
def inlIsometry : V →ₗᵢ[ℝ] WithLp 2 (V × W) where
  toLinearMap := (WithLp.linearEquiv 2 ℝ (V × W)).symm.toLinearMap ∘ₗ LinearMap.inl ℝ V W
  norm_map' v := by
    change ‖WithLp.toLp 2 (v, (0 : W))‖ = ‖v‖
    simp

theorem finrank_sum (V W : Type u) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W] : finrank ℝ V + finrank ℝ W = finrank ℝ (WithLp 2 (V × W)) := by
  rw [(WithLp.linearEquiv 2 ℝ (V × W)).finrank_eq, finrank_prod]

variable (V) in
/-- An orthonormal basis of `W` as a frame of the complement of `V` in `V ⊕ W`. -/
def sumFrame {w : Fin (finrank ℝ W) → W} (hw : Orthonormal ℝ w) :
    ComplementFrame (inlIsometry V W) (finrank ℝ W) where
  b j := WithLp.toLp 2 (0, w j)
  orthonormal := by
    rw [orthonormal_iff_ite]
    intro i j
    rw [WithLp.prod_inner_apply, inner_zero_right, zero_add]
    exact orthonormal_iff_ite.1 hw i j
  inner_eq_zero v j := by
    change ⟪WithLp.toLp 2 (v, (0 : W)), _⟫ = 0
    rw [WithLp.prod_inner_apply, inner_zero_right, inner_zero_left, add_zero]
  finrank_add := finrank_sum V W

variable (V) in
theorem sumFrame_eq_sum {w w' : Fin (finrank ℝ W) → W} (hw : Orthonormal ℝ w)
    (hw' : Orthonormal ℝ w') (A : Matrix.orthogonalGroup (Fin (finrank ℝ W)) ℝ)
    (h : w' = fun j => ∑ i, A.1 i j • w i) :
    (sumFrame V hw').b = fun j => ∑ i, A.1 i j • (sumFrame V hw).b i := by
  let L : W →ₗ[ℝ] WithLp 2 (V × W) :=
    (WithLp.linearEquiv 2 ℝ (V × W)).symm.toLinearMap ∘ₗ LinearMap.inr ℝ V W
  funext j
  change L (w' j) = ∑ i, A.1 i j • L (w i)
  rw [h, map_sum]
  exact Finset.sum_congr rfl fun i _ => map_smul L _ _

end Frames

variable {X Y Z : OrthogonalSpectrum.{u}} (b : Bimorphism X Y Z)

/-- The product of two points of `X(V)` and `Y(W)` written in orthonormal bases. -/
def pairTerm : ({v : Fin (finrank ℝ V) → V // Orthonormal ℝ v} ⊕ Unit) × X.X (finrank ℝ V) →
    ({w : Fin (finrank ℝ W) → W // Orthonormal ℝ w} ⊕ Unit) × Y.X (finrank ℝ W) →
    ({z : Fin (finrank ℝ (WithLp 2 (V × W))) → WithLp 2 (V × W) // Orthonormal ℝ z} ⊕ Unit) ×
      Z.X (finrank ℝ (WithLp 2 (V × W)))
  | (.inl v, x), (.inl w, y) => (.inl ⟨(sumFrame V w.2).append v.1,
      (sumFrame V w.2).orthonormal_append v.2⟩, b.map _ _ _ (finrank_sum V W) x y)
  | (.inr _, _), _ => (.inr (), Z.base _)
  | _, (.inr _, _) => (.inr (), Z.base _)

theorem pairTerm_collapse (p : ({v : Fin (finrank ℝ V) → V // Orthonormal ℝ v} ⊕ Unit) ×
      X.X (finrank ℝ V))
    (q : ({w : Fin (finrank ℝ W) → W // Orthonormal ℝ w} ⊕ Unit) × Y.X (finrank ℝ W))
    (h : (p.1 = .inr () ∨ p.2 = X.base _) ∨ q.1 = .inr () ∨ q.2 = Y.base _) :
    (pairTerm b p q).1 = .inr () ∨ (pairTerm b p q).2 = Z.base _ := by
  rcases p with ⟨v | v, x⟩
  · rcases q with ⟨w | w, y⟩
    · right
      rcases h with h | h
      · obtain rfl : x = X.base _ := h.resolve_left Sum.inl_ne_inr
        exact (b.map_base _ _ _ _ (X.base _) y).1
      · obtain rfl : y = Y.base _ := h.resolve_left Sum.inl_ne_inr
        exact (b.map_base _ _ _ _ x (Y.base _)).2
    · exact .inl rfl
  · exact .inl rfl

theorem eq_sum_one {n : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E] (v : Fin n → E) :
    v = fun j => ∑ i, (1 : Matrix.orthogonalGroup (Fin n) ℝ).1 i j • v i := by
  funext j
  simp only [OneMemClass.coe_one, Matrix.one_apply, ite_smul, one_smul, zero_smul,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]

/-- The product `X(V) × Y(W) → Z(V ⊕ W)` given by a bimorphism: `([v, x], [w, y])` goes to
`[(v, w), b(x, y)]`. -/
def spaceAtPair : X.spaceAt V → Y.spaceAt W → Z.spaceAt (WithLp 2 (V × W)) :=
  Quot.map₂ (pairTerm b) (by
    rintro p _ _ (⟨q, q', hq, hq'⟩ | ⟨w, w', A, y, h⟩)
    · exact .collapse _ _ (pairTerm_collapse b _ _ (.inr hq)) (pairTerm_collapse b _ _ (.inr hq'))
    · rcases p with ⟨v | v, x⟩
      · have := b.map_equivariant _ _ _ (finrank_sum V W) 1 A (blockOrth _ 1 A) rfl x y
        rw [X.act_one] at this
        change SpaceAtRel _ Z _ (.inl _, _) (.inl _, b.map _ _ _ _ x (Y.act _ A y))
        rw [this]
        exact .balance _ _ _ _ ((sumFrame V w.2).append_balance (sumFrame V w'.2) 1 A
          (eq_sum_one v.1) (sumFrame_eq_sum V w.2 w'.2 A h))
      · exact .collapse _ _ (.inl rfl) (.inl rfl)) (by
    rintro _ _ q (⟨p, p', hp, hp'⟩ | ⟨v, v', A, x, h⟩)
    · exact .collapse _ _ (pairTerm_collapse b _ _ (.inl hp)) (pairTerm_collapse b _ _ (.inl hp'))
    · rcases q with ⟨w | w, y⟩
      · have := b.map_equivariant _ _ _ (finrank_sum V W) A 1 (blockOrth _ A 1) rfl x y
        rw [Y.act_one] at this
        change SpaceAtRel _ Z _ (.inl _, _) (.inl _, b.map _ _ _ _ (X.act _ A x) y)
        rw [this]
        exact .balance _ _ _ _ ((sumFrame V w.2).append_balance (sumFrame V w.2) A 1 h
          (eq_sum_one _))
      · exact .collapse _ _ (.inl rfl) (.inl rfl))

theorem spaceAtPair_base_left (r : Y.spaceAt W) :
    spaceAtPair b (X.spaceAtBase V) r = Z.spaceAtBase _ := by
  obtain ⟨q, rfl⟩ := Quot.exists_rep r
  exact Quot.sound (.collapse _ _ (.inl rfl) (.inl rfl))

theorem spaceAtPair_base_right (q : X.spaceAt V) :
    spaceAtPair b q (Y.spaceAtBase W) = Z.spaceAtBase _ := by
  obtain ⟨⟨v | v, x⟩, rfl⟩ := Quot.exists_rep q <;>
    exact Quot.sound (.collapse _ _ (.inl rfl) (.inl rfl))

/-- The basis of `V ⊕ W` that bases of `V` and `W` give together. -/
def sumBasis {n m k : ℕ} (h : n + m = k) (v : Fin n → V) (w : Fin m → W) :
    Fin k → WithLp 2 (V × W) :=
  Fin.append (fun i => WithLp.toLp 2 (v i, (0 : W))) (fun j => WithLp.toLp 2 ((0 : V), w j)) ∘
    Fin.cast h.symm

theorem orthonormal_sumBasis {n m k : ℕ} (hn : n = finrank ℝ V) {v : Fin n → V}
    (hv : Orthonormal ℝ v) (hm : m = finrank ℝ W) {w : Fin m → W} (hw : Orthonormal ℝ w)
    (h : n + m = k) : Orthonormal ℝ (sumBasis h v w) := by
  subst hn hm
  obtain rfl := (finrank_sum V W).symm.trans h
  exact (sumFrame V hw).orthonormal_append hv

theorem finrank_sum_eq {n m k : ℕ} (hn : n = finrank ℝ V) (hm : m = finrank ℝ W)
    (h : n + m = k) : k = finrank ℝ (WithLp 2 (V × W)) := by
  rw [← finrank_sum, ← hn, ← hm, h]

/-- The product in terms of orthonormal bases. -/
theorem spaceAtPair_basis {n m k : ℕ} (hn : n = finrank ℝ V) {v : Fin n → V}
    (hv : Orthonormal ℝ v) (hm : m = finrank ℝ W) {w : Fin m → W} (hw : Orthonormal ℝ w)
    (h : n + m = k) (x : X.X n) (y : Y.X m) :
    spaceAtPair b (spaceAtBasis X hn hv x) (spaceAtBasis Y hm hw y) =
      spaceAtBasis Z (finrank_sum_eq hn hm h) (orthonormal_sumBasis hn hv hm hw h)
        (b.map n m k h x y) := by
  subst hn hm
  obtain rfl := (finrank_sum V W).symm.trans h
  rfl

/-- The product is continuous for the compactly generated topology of the product. -/
theorem kContinuous_spaceAtPair :
    KContinuous.{u} fun p : X.spaceAt V × Y.spaceAt W => spaceAtPair b p.1 p.2 := by
  have hv := (stdOrthonormalBasis ℝ V).orthonormal
  have hw := (stdOrthonormalBasis ℝ W).orthonormal
  obtain ⟨f, hf, -, hf'⟩ := exists_inverse_spaceAtBasis X rfl hv
  obtain ⟨g, hg, -, hg'⟩ := exists_inverse_spaceAtBasis Y rfl hw
  have e : (fun p : X.spaceAt V × Y.spaceAt W => spaceAtPair b p.1 p.2) =
      spaceAtBasis Z (finrank_sum V W) (orthonormal_sumBasis rfl hv rfl hw rfl) ∘
        (fun p => b.map _ _ _ rfl p.1 p.2) ∘ fun p => (f p.1, g p.2) := by
    funext p
    conv_lhs => rw [← hf' p.1, ← hg' p.2]
    exact spaceAtPair_basis b rfl hv rfl hw rfl _ _
  rw [e]
  exact (continuous_spaceAtBasis Z _ _).continuousGeneratedBy.comp
    (ContinuousGeneratedBy.comp (b.continuous_map _ _ _ rfl)
      ((hf.comp continuous_fst).prodMk (hg.comp continuous_snd)).continuousGeneratedBy)

theorem comp_append {α β : Type*} {n m : ℕ} (f : α → β) (u : Fin n → α) (v : Fin m → α) :
    f ∘ Fin.append u v = Fin.append (f ∘ u) (f ∘ v) := by
  funext i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp

theorem append_append_cast {α : Type*} {n m p q k l : ℕ} (h₁ : m + p = q) (h₂ : n + q = l)
    (h₃ : n + m = k) (h₄ : k + p = l) (u : Fin n → α) (v : Fin m → α) (w : Fin p → α) :
    Fin.append u (Fin.append v w ∘ Fin.cast h₁.symm) ∘ Fin.cast h₂.symm =
      Fin.append (Fin.append u v ∘ Fin.cast h₃.symm) w ∘ Fin.cast h₄.symm := by
  subst h₁ h₃ h₂
  exact (congrArg (· ∘ Fin.cast h₄.symm) (Fin.append_assoc u v w)).symm

variable (V) in
/-- A frame of the complement of `W` in `W'` as one of `V ⊕ W` in `V ⊕ W'`. -/
def frameRight {ψ : W →ₗᵢ[ℝ] W'} {p : ℕ} (β : ComplementFrame ψ p) :
    ComplementFrame (isometrySum (.id : V →ₗᵢ[ℝ] V) ψ) p where
  b j := WithLp.toLp 2 (0, β.b j)
  orthonormal := by
    rw [orthonormal_iff_ite]
    intro i j
    rw [WithLp.prod_inner_apply, inner_zero_right, zero_add]
    exact orthonormal_iff_ite.1 β.orthonormal i j
  inner_eq_zero v j := by
    rw [WithLp.prod_inner_apply, inner_zero_right, zero_add]
    exact β.inner_eq_zero v.snd j
  finrank_add := by rw [← finrank_sum, ← finrank_sum, add_assoc, β.finrank_add]

variable (W) in
/-- A frame of the complement of `V` in `V'` as one of `V ⊕ W` in `V' ⊕ W`. -/
def frameLeft {φ : V →ₗᵢ[ℝ] V'} {p : ℕ} (β : ComplementFrame φ p) :
    ComplementFrame (isometrySum φ (.id : W →ₗᵢ[ℝ] W)) p where
  b j := WithLp.toLp 2 (β.b j, 0)
  orthonormal := by
    rw [orthonormal_iff_ite]
    intro i j
    rw [WithLp.prod_inner_apply, inner_zero_right, add_zero]
    exact orthonormal_iff_ite.1 β.orthonormal i j
  inner_eq_zero v j := by
    rw [WithLp.prod_inner_apply, inner_zero_right, add_zero]
    exact β.inner_eq_zero v.fst j
  finrank_add := by rw [← finrank_sum, ← finrank_sum, add_right_comm, β.finrank_add]

theorem spaceAtBasis_surjective (X : OrthogonalSpectrum.{u}) {n : ℕ} (h : n = finrank ℝ V)
    {v : Fin n → V} (hv : Orthonormal ℝ v) : Function.Surjective (spaceAtBasis X h hv) :=
  have ⟨_, _, _, hg⟩ := exists_inverse_spaceAtBasis X h hv
  Function.RightInverse.surjective hg

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ V'] [FiniteDimensional ℝ W]
  [FiniteDimensional ℝ W'] in
theorem map_sumBasis {n m k : ℕ} (h : n + m = k) (φ : V →ₗᵢ[ℝ] V') (ψ : W →ₗᵢ[ℝ] W')
    (v : Fin n → V) (w : Fin m → W) :
    isometrySum φ ψ ∘ sumBasis h v w = sumBasis h (φ ∘ v) (ψ ∘ w) := by
  have h₁ (x : V) : isometrySum φ ψ (WithLp.toLp 2 (x, 0)) = WithLp.toLp 2 (φ x, 0) :=
    congrArg (fun y => WithLp.toLp 2 (φ x, y)) (map_zero ψ)
  have h₂ (y : W) : isometrySum φ ψ (WithLp.toLp 2 (0, y)) = WithLp.toLp 2 (0, ψ y) :=
    congrArg (fun x => WithLp.toLp 2 (x, ψ y)) (map_zero φ)
  rw [sumBasis, ← Function.comp_assoc, comp_append]
  exact congrArg (· ∘ Fin.cast h.symm)
    (congrArg₂ Fin.append (funext fun i => h₁ (v i)) (funext fun i => h₂ (w i)))

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ V'] in
/-- The basis of `V'` that a basis of `V` and a frame of its complement give together. -/
theorem orthonormal_frame_append {φ : V →ₗᵢ[ℝ] V'} {n p k : ℕ} (β : ComplementFrame φ p)
    (hn : n = finrank ℝ V) {v : Fin n → V} (hv : Orthonormal ℝ v) (h : n + p = k) :
    Orthonormal ℝ (Fin.append (φ ∘ v) β.b ∘ Fin.cast h.symm) := by
  subst hn
  obtain rfl := h.symm.trans β.finrank_add
  exact β.orthonormal_append hv

theorem spaceAtPair_extend_right {ψ : W →ₗᵢ[ℝ] W'} {p : ℕ} (β : ComplementFrame ψ p)
    (s : OnePoint (Fin p → ℝ)) (q : X.spaceAt V) (r : Y.spaceAt W) :
    spaceAtPair b q (spaceAtExtend Y β s r) =
      spaceAtExtend Z (frameRight V β) s (spaceAtPair b q r) := by
  have hv := (stdOrthonormalBasis ℝ V).orthonormal
  have hw := (stdOrthonormalBasis ℝ W).orthonormal
  obtain ⟨x, rfl⟩ := spaceAtBasis_surjective X rfl hv q
  obtain ⟨y, rfl⟩ := spaceAtBasis_surjective Y rfl hw r
  have h₄ : finrank ℝ V + finrank ℝ W + p = finrank ℝ V + finrank ℝ W' := by
    rw [← β.finrank_add, add_assoc]
  have e : sumBasis rfl (stdOrthonormalBasis ℝ V) (β.append (stdOrthonormalBasis ℝ W)) =
      Fin.append (isometrySum .id ψ ∘ sumBasis rfl (stdOrthonormalBasis ℝ V)
        (stdOrthonormalBasis ℝ W)) (frameRight V β).b ∘ Fin.cast h₄.symm := by
    rw [map_sumBasis]
    refine Eq.trans ?_ (append_append_cast β.finrank_add rfl rfl h₄ _ _ _)
    exact congrArg (fun z => Fin.append _ (z ∘ Fin.cast β.finrank_add.symm) ∘ Fin.cast rfl)
      (comp_append (fun w => WithLp.toLp 2 ((0 : V), w)) _ _)
  rw [spaceAtExtend_basis Y rfl hw β rfl β.finrank_add (β.orthonormal_append hw) rfl,
    spaceAtPair_basis b rfl hv rfl _ rfl, spaceAtPair_basis b rfl hv rfl hw rfl,
    spaceAtExtend_basis Z _ _ _ (finrank_sum V W') h₄
      (orthonormal_sumBasis rfl hv rfl (β.orthonormal_append hw) rfl) e]
  exact congrArg _ (b.map_σ_right _ _ _ _ _ _ β.finrank_add rfl rfl h₄ x y s)

theorem sum_append_smul {n m k : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E] (h : n + m = k)
    (a : Fin n → ℝ) (c : Fin m → ℝ) (v : Fin n → E) (w : Fin m → E) :
    ∑ i, (Fin.append a c ∘ Fin.cast h.symm) i • (Fin.append v w ∘ Fin.cast h.symm) i =
      ∑ i, a i • v i + ∑ i, c i • w i := by
  subst h
  simp [Fin.sum_univ_add]

theorem spaceAtPair_extend_left {φ : V →ₗᵢ[ℝ] V'} {p : ℕ} (β : ComplementFrame φ p)
    (s : OnePoint (Fin p → ℝ)) (q : X.spaceAt V) (r : Y.spaceAt W) :
    spaceAtPair b (spaceAtExtend X β s q) r =
      spaceAtExtend Z (frameLeft W β) s (spaceAtPair b q r) := by
  have hv := (stdOrthonormalBasis ℝ V).orthonormal
  have hw := (stdOrthonormalBasis ℝ W).orthonormal
  obtain ⟨x, rfl⟩ := spaceAtBasis_surjective X rfl hv q
  obtain ⟨y, rfl⟩ := spaceAtBasis_surjective Y rfl hw r
  have h₄ : finrank ℝ V + finrank ℝ W + p = finrank ℝ (WithLp 2 (V' × W)) := by
    rw [← finrank_sum, ← β.finrank_add, add_right_comm]
  have h₂ := finrank_sum V' W
  have h₁ := orthonormal_sumBasis rfl (β.orthonormal_append hv) rfl hw h₂
  have h₃ := orthonormal_frame_append (frameLeft W β) (finrank_sum V W)
    (orthonormal_sumBasis rfl hv rfl hw rfl) h₄
  have hC := b.map_σ_left _ _ _ _ _ _ β.finrank_add h₂ rfl h₄
    ((basisFrame h₁).change (basisFrame h₃)) (fun a c d => (basisFrame h₁).change_mulVec _ ?_) x y s
  · rw [spaceAtExtend_basis X rfl hv β rfl β.finrank_add (β.orthonormal_append hv) rfl,
      spaceAtPair_basis b rfl _ rfl hw h₂, spaceAtPair_basis b rfl hv rfl hw rfl,
      spaceAtExtend_basis Z _ _ _ rfl h₄ h₃ rfl, hC]
    exact spaceAtBasis_act Z rfl _ _ h₃ ((basisFrame h₁).eq_sum_change (basisFrame h₃)) _
  · let e (v : V') : WithLp 2 (V' × W) := WithLp.toLp 2 (v, 0)
    have e₁ : e ∘ β.append (stdOrthonormalBasis ℝ V) =
        Fin.append (e ∘ φ ∘ stdOrthonormalBasis ℝ V) (e ∘ β.b) ∘ Fin.cast β.finrank_add.symm :=
      congrArg (· ∘ Fin.cast β.finrank_add.symm) (comp_append e _ _)
    refine (sum_append_smul h₂ _ c (e ∘ β.append _) _).trans (Eq.trans ?_
      (sum_append_smul h₄ _ d _ (frameLeft W β).b).symm)
    rw [e₁, map_sumBasis]
    refine (congrArg (· + _) (sum_append_smul β.finrank_add a d _ _)).trans (Eq.trans ?_
      (congrArg (· + _) (sum_append_smul rfl a c _ _)).symm)
    exact add_right_comm _ _ _

theorem spaceAtPair_map_right (ψ : W →ₗᵢ[ℝ] W') {z : W'} (hz : ∀ w, ⟪ψ w, z⟫ = 0)
    (q : X.spaceAt V) (r : Y.spaceAt W) : spaceAtPair b q (spaceAtMap Y ψ z r) =
      spaceAtMap Z (isometrySum .id ψ) (WithLp.toLp 2 (0, z)) (spaceAtPair b q r) := by
  let L : W' →ₗ[ℝ] WithLp 2 (V × W') :=
    (WithLp.linearEquiv 2 ℝ (V × W')).symm.toLinearMap ∘ₗ LinearMap.inr ℝ V W'
  rw [spaceAtMap, spaceAtPair_extend_right, spaceAtExtend_eq_map]
  congr 1
  refine Eq.trans ?_ (congrArg L ((ComplementFrame.std ψ).vec_inner hz))
  rw [ComplementFrame.vec, ComplementFrame.vec, map_sum]
  exact Finset.sum_congr rfl fun i _ => (map_smul L _ _).symm

theorem spaceAtPair_map_left (φ : V →ₗᵢ[ℝ] V') {z : V'} (hz : ∀ v, ⟪φ v, z⟫ = 0)
    (q : X.spaceAt V) (r : Y.spaceAt W) : spaceAtPair b (spaceAtMap X φ z q) r =
      spaceAtMap Z (isometrySum φ .id) (WithLp.toLp 2 (z, 0)) (spaceAtPair b q r) := by
  let L : V' →ₗ[ℝ] WithLp 2 (V' × W) :=
    (WithLp.linearEquiv 2 ℝ (V' × W)).symm.toLinearMap ∘ₗ LinearMap.inl ℝ V' W
  rw [spaceAtMap, spaceAtPair_extend_left, spaceAtExtend_eq_map]
  congr 1
  refine Eq.trans ?_ (congrArg L ((ComplementFrame.std φ).vec_inner hz))
  rw [ComplementFrame.vec, ComplementFrame.vec, map_sum]
  exact Finset.sum_congr rfl fun i _ => (map_smul L _ _).symm

/-- The product is natural in both inner product spaces. -/
theorem spaceAtPair_map (φ : V →ₗᵢ[ℝ] V') (ψ : W →ₗᵢ[ℝ] W') {z : V'} {z' : W'}
    (hz : ∀ v, ⟪φ v, z⟫ = 0) (hz' : ∀ w, ⟪ψ w, z'⟫ = 0) (q : X.spaceAt V) (r : Y.spaceAt W) :
    spaceAtPair b (spaceAtMap X φ z q) (spaceAtMap Y ψ z' r) =
      spaceAtMap Z (isometrySum φ ψ) (WithLp.toLp 2 (z, z')) (spaceAtPair b q r) := by
  rw [spaceAtPair_map_right b ψ hz', spaceAtPair_map_left b φ hz, spaceAtMap_comp]
  · congr 1
    change WithLp.toLp 2 (z, ψ 0) + WithLp.toLp 2 (0, z') = _
    rw [map_zero, ← WithLp.toLp_add, Prod.mk_add_mk, add_zero, zero_add]
  · intro v
    rw [WithLp.prod_inner_apply, inner_zero_right, add_zero]
    exact hz v.fst
  · intro v
    rw [WithLp.prod_inner_apply, inner_zero_right, zero_add]
    exact hz' v.snd

theorem spaceAtPair_map_zero (φ : V →ₗᵢ[ℝ] V') (ψ : W →ₗᵢ[ℝ] W') (q : X.spaceAt V)
    (r : Y.spaceAt W) : spaceAtPair b (spaceAtMap X φ 0 q) (spaceAtMap Y ψ 0 r) =
      spaceAtMap Z (isometrySum φ ψ) 0 (spaceAtPair b q r) :=
  spaceAtPair_map b φ ψ (fun _ => inner_zero_right _) (fun _ => inner_zero_right _) q r

/-- The product is natural in the spectra. -/
theorem spaceAtPair_hom {X' Y' Z' : OrthogonalSpectrum.{u}} (b' : Bimorphism X' Y' Z')
    (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z')
    (e : ∀ n m k i x y, h.f k (b.map n m k i x y) = b'.map n m k i (f.f n x) (g.f m y))
    (q : X.spaceAt V) (r : Y.spaceAt W) :
    spaceAtHom h (spaceAtPair b q r) = spaceAtPair b' (spaceAtHom f q) (spaceAtHom g r) := by
  obtain ⟨⟨v | v, x⟩, rfl⟩ := Quot.exists_rep q
  · obtain ⟨⟨w | w, y⟩, rfl⟩ := Quot.exists_rep r
    · exact congrArg (fun z => Quot.mk _ (_, z)) (e _ _ _ (finrank_sum V W) x y)
    · exact congrArg (fun z => Quot.mk _ (_, z)) (h.f_base _)
  · obtain ⟨q, rfl⟩ := Quot.exists_rep r
    exact congrArg (fun z => Quot.mk _ (_, z)) (h.f_base _)

end

end ComplementaryLemmas
