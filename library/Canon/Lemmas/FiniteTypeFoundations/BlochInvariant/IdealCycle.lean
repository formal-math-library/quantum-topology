/-
The class of tetrahedra with vertices at infinity glued by the group of a manifold.
-/
import Canon.Lemmas.ExtendedBloch.TupleSymbol
import Canon.Lemmas.ExtendedBloch.VertexCochain
import Canon.Lemmas.Homology.IdealCycle
import Canon.Lemmas.Hyperbolic.InfinityStabiliser
import Canon.Lemmas.Hyperbolic.StraightSimplex

/-!
# Tetrahedra with vertices at infinity

Let the triangles of finitely many tetrahedra with vertices at infinity be glued in pairs by the
group of an oriented hyperbolic manifold. With a point of hyperbolic space on each edge, respected
by the gluing, the signed sum of their symbols in the pre-Bloch group is the value of a fixed linear
map on a relative cycle of the manifold modulo its ends. No equivariant choice of horoballs at the
vertices is needed, as the stabiliser of a point at infinity is cyclic or parabolic.

## Main definitions and results

* `Hyperbolic.CompleteStructure.IsCuspCoordinates.straightChain`
* `Hyperbolic.CompleteStructure.IsCuspCoordinates.exists_idealValue`
-/

noncomputable section

open Set Finsupp SingularSubdivision CuspChains Manifold3.Straighten
open scoped MatrixGroups OnePoint

namespace Hyperbolic.CompleteStructure.IsCuspCoordinates

variable {X : Type*} [TopologicalSpace X] {S : CompleteStructure X} {k : ℕ} {m l : Fin k → S.Γ}
  {g : Fin k → SL(2, ℂ)} {a b : Fin k → ℂ}

/-- An equivariant map of hyperbolic space to the points at infinity that sends the points of each
horoball to its centre. -/
theorem exists_centreMap (hΓ : S.IsOriented) (h : S.IsCuspCoordinates m l g a b) :
    letI := infinityAction hΓ
    ∃ θ : UpperHalfSpace → OnePoint ℂ, (∀ (γ : S.Γ) y, θ (γ • y) = γ • θ y) ∧
      ∀ p, ∀ y ∈ h.above hΓ 2 p, θ y = p.1 := by
  let _ := infinityAction hΓ
  let _ := cuspAction hΓ
  obtain ⟨θ, hθ, hθ'⟩ := EquivariantChain.exists_equivariant_section (G := S.Γ)
    (X := UpperHalfSpace) (Y := OnePoint ℂ) (fun y x => ∀ p, y ∈ h.above hΓ 2 p → x = p.1)
    (fun γ y x hx p hp => by
      have h1 := hx (γ⁻¹ • p) ((h.smul_mem_above hΓ 2 γ _ _).1 (by rwa [smul_inv_smul]))
      rw [h1]
      exact congrArg Subtype.val (smul_inv_smul γ p))
    (fun y => by
      have hfix : ∀ γ : S.Γ, γ • y = y → γ = 1 := fun γ hγ => Subtype.ext (S.free γ.1 γ.2 y hγ)
      by_cases hy : ∃ p, y ∈ h.above hΓ 2 p
      · obtain ⟨p, hp⟩ := hy
        exact ⟨p.1, fun q hq =>
            congrArg Subtype.val (h.eq_of_mem_above hΓ one_le_two one_le_two hp hq),
          fun γ hγ => by rw [hfix γ hγ, one_smul]⟩
      · exact ⟨∞, fun q hq => (hy ⟨q, hq⟩).elim, fun γ hγ => by rw [hfix γ hγ, one_smul]⟩)
  exact ⟨θ, hθ, fun p y hy => hθ' y p hy⟩

/-- The straight simplex with given vertices in the manifold. -/
def straightChain (S : CompleteStructure X) {n : ℕ} (v : Fin (n + 1) → UpperHalfSpace) :
    SChain X n :=
  single ((projMap S).comp (straightSimplex v)) 1

/-- Translates have the same straight simplex. -/
theorem straightChain_smul {n : ℕ} (γ : S.Γ) (v : Fin (n + 1) → UpperHalfSpace) :
    straightChain S (fun i => γ • v i) = straightChain S v := by
  refine congrArg (single · 1) (ContinuousMap.ext fun w => ?_)
  show S.proj (straightPoint (fun i => γ.1 (v i)) w) = S.proj (straightPoint v w)
  rw [straightPoint_isometryEquiv, S.proj_apply_of_mem γ.2]

/-- The boundary of a straight simplex. -/
theorem sbdry_straightChain {n : ℕ} (v : Fin (n + 2) → UpperHalfSpace) :
    sbdry X n (straightChain S v) =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • straightChain S (v ∘ i.succAbove) := by
  rw [straightChain, sbdry_single]
  refine Finset.sum_congr rfl fun i _ => congrArg (fun τ => (-1 : ℤ) ^ (i : ℕ) • single τ 1)
    (ContinuousMap.ext fun w => congrArg S.proj (straightPoint_map i.succAbove v w))

/-- A straight simplex with vertices in one horoball lies in the ends. -/
theorem range_straight_subset (hΓ : S.IsOriented) (h : S.IsCuspCoordinates m l g a b) {n : ℕ}
    {p : S.Cusp} {v : Fin (n + 1) → UpperHalfSpace} (hv : ∀ i, v i ∈ h.above hΓ 2 p) :
    letI := cuspAction hΓ
    range ((projMap S).comp (straightSimplex v)) ⊆ (h.ballSystem hΓ).ends (projMap S) := by
  let _ := cuspAction hΓ
  rintro _ ⟨w, rfl⟩
  exact ⟨_, mem_iUnion.2 ⟨p, (isStraightConvex_horoball 2).image (moebius (h.coord hΓ p)) v hv w⟩,
    rfl⟩

/-- **Invariant cocycles of points at infinity are values on relative cycles.** For a function `V`
of quadruples of points at infinity that the group preserves and whose alternating sums over
quintuples vanish, one linear map of the chains of the manifold, killing the boundaries and the
chains in the ends, has as values on relative cycles the signed sums of `V` over tetrahedra with
vertices at infinity and a point on each edge that are glued in pairs of triangles by the group. Its
value on a simplex is that of `V` at the vertices of a lift, moved to infinity by a given
equivariant map. -/
theorem exists_tupleValue_of_centreMap (hΓ : S.IsOriented) (h : S.IsCuspCoordinates m l g a b)
    {A : Type*} [AddCommGroup A] (V : (Fin 4 → OnePoint ℂ) → A) {θ : UpperHalfSpace → OnePoint ℂ} :
    letI := infinityAction hΓ
    letI := cuspAction hΓ
    (∀ (γ : S.Γ) y, θ (γ • y) = γ • θ y) → (∀ p, ∀ y ∈ h.above hΓ 2 p, θ y = p.1) →
    (∀ (γ : S.Γ) (x : Fin 4 → OnePoint ℂ), V (fun i => γ • x i) = V x) →
    (∀ x : OnePoint ℂ, V (fun _ => x) = 0) →
    (∀ x : Fin 5 → OnePoint ℂ, ∑ i : Fin 5, (-1 : ℤ) ^ (i : ℕ) • V (x ∘ i.succAbove) = 0) →
    ∃ W : SChain X 3 →ₗ[ℤ] A,
      (∀ σ : C(Splx 3, UpperHalfSpace),
        W (single ((projMap S).comp σ) 1) = V fun i => θ (σ (stdSimplex.vertex i))) ∧
      (∀ e : SChain X 3, (∀ τ ∈ e.support, range τ ⊆ (h.ballSystem hΓ).ends (projMap S)) →
        W e = 0) ∧
      (∀ c : SChain X 4, W (sbdry X 3 c) = 0) ∧
      ∀ {ι : Type} [Fintype ι] (ε : ι → ℤ) (pair : ι × Fin 4 → ι × Fin 4),
        Function.Involutive pair →
        (∀ f, ε (pair f).1 * (-1) ^ ((pair f).2 : ℕ) = -(ε f.1 * (-1) ^ (f.2 : ℕ))) →
        ∀ (x : ι → Fin 4 → OnePoint ℂ) (y : ι → Fin 4 → Fin 4 → UpperHalfSpace),
        (∀ f, ∃ γ : S.Γ,
          (∀ j, γ • x f.1 (f.2.succAbove j) = x (pair f).1 ((pair f).2.succAbove j)) ∧
          ∀ i j, i < j → γ • y f.1 (f.2.succAbove i) (f.2.succAbove j) =
            y (pair f).1 ((pair f).2.succAbove i) ((pair f).2.succAbove j)) →
        ∃ z : SChain X 3, (∀ τ ∈ (sbdry X 2 z).support,
            range τ ⊆ (h.ballSystem hΓ).ends (projMap S)) ∧
          W z = ∑ t, ε t • V (x t) := by
  let _ := infinityAction hΓ
  let _ := cuspAction hΓ
  intro hθ hθ₀ hsym hsym₀ hsum
  obtain ⟨W, hWe, hWb, hW⟩ := (h.ballSystem hΓ).exists_vertexValue (projMap S)
    S.proj_isCoveringMap S.proj_surj
    (fun x y => S.proj_eq_iff_exists_apply_eq.trans
      ⟨fun ⟨γ, hγ, e⟩ => ⟨⟨γ⁻¹, S.Γ.inv_mem hγ⟩, e ▸ γ.symm_apply_apply y⟩,
        fun ⟨γ, e⟩ => ⟨γ.1⁻¹, S.Γ.inv_mem γ.2, e ▸ γ.1.symm_apply_apply x⟩⟩)
    (n := 3) (fun v => V (θ ∘ v))
    (fun γ v => by
      rw [← hsym γ (θ ∘ v)]
      exact congrArg _ (funext fun i => hθ γ (v i)))
    (fun p v hv => by
      rw [← hsym₀ p.1]
      exact congrArg _ (funext fun i => hθ₀ p _ (hv i)))
    (fun v => hsum (θ ∘ v))
  refine ⟨W, hW, hWe, hWb, fun {ι} _ ε pair hpair hsign x y hglue => ?_⟩
  set E := (h.ballSystem hΓ).ends (projMap S)
  let R : Submodule ℤ (SChain X 2 × A) :=
    LinearMap.range ((sbdry X 2).prod W) ⊔ (supported ℤ ℤ {τ : C(Splx 2, X) | range τ ⊆ E}).prod ⊥
  have hR : ∀ v : Fin 4 → UpperHalfSpace,
      R.mkQ (∑ i : Fin 4, (-1 : ℤ) ^ (i : ℕ) • straightChain S (v ∘ i.succAbove),
        V (θ ∘ v)) = 0 := fun v => by
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, ← sbdry_straightChain]
    refine Submodule.mem_sup_left ⟨straightChain S v, Prod.ext rfl ?_⟩
    refine (hW (straightSimplex v)).trans (congrArg _ (funext fun i => congrArg θ ?_))
    exact straightPoint_vertex v i
  have hmk : ∀ q : SChain X 2 × A, q ∈ R → R.mkQ q = 0 := fun q hq =>
    (Submodule.Quotient.mk_eq_zero R).2 hq
  have e₃ : ∀ {T U : Type _} (f : T → U) (a b c : T), f ∘ ![a, b, c] = ![f a, f b, f c] :=
    fun f a b c => funext fun i => by fin_cases i <;> rfl
  have e₄ : ∀ {T U : Type _} (f : T → U) (a b c d : T),
      f ∘ ![a, b, c, d] = ![f a, f b, f c, f d] :=
    fun f a b c d => funext fun i => by fin_cases i <;> rfl
  have hsub : ∀ {T : Type _} (a b c d : T), ![a, b, c, d] ∘ Fin.succAbove 0 = ![b, c, d] ∧
      ![a, b, c, d] ∘ Fin.succAbove 1 = ![a, c, d] ∧ ![a, b, c, d] ∘ Fin.succAbove 2 = ![a, b, d] ∧
        ![a, b, c, d] ∘ Fin.succAbove 3 = ![a, b, c] := fun a b c d => by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> funext i <;> fin_cases i <;> rfl
  have hsub' : ∀ (a b c d e : OnePoint ℂ), ![a, b, c, d, e] ∘ Fin.succAbove 0 = ![b, c, d, e] ∧
      ![a, b, c, d, e] ∘ Fin.succAbove 1 = ![a, c, d, e] ∧
      ![a, b, c, d, e] ∘ Fin.succAbove 2 = ![a, b, d, e] ∧
      ![a, b, c, d, e] ∘ Fin.succAbove 3 = ![a, b, c, e] ∧
      ![a, b, c, d, e] ∘ Fin.succAbove 4 = ![a, b, c, d] := fun a b c d e => by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> funext i <;> fin_cases i <;> rfl
  have key := EquivariantChain.sum_ideal_eq_zero (G := S.Γ) (H := UpperHalfSpace)
    (B := OnePoint ℂ) (A := (SChain X 2 × A) ⧸ R)
    (fun γ y hγ => Subtype.ext (S.free γ.1 γ.2 y hγ))
    (fun x => {y | ∃ hx : IsParabolicFixedPoint S.Γ x, y ∈ h.above hΓ 2 ⟨x, hx⟩})
    (fun γ x y ⟨hx, hy⟩ => ⟨((γ • ⟨x, hx⟩ : S.Cusp)).2, (h.smul_mem_above hΓ 2 γ ⟨x, hx⟩ y).2 hy⟩)
    (fun x => by
      by_cases hx : IsParabolicFixedPoint S.Γ x
      · exact .inl ⟨_, hx, _, show (2 : ℝ) < (UpperHalfSpace.mk 0 3 three_pos).t by
          rw [UpperHalfSpace.mk_t]; norm_num, rfl⟩
      · have := isCyclic_stabilizer hΓ hx
        obtain ⟨γ, hγ⟩ := IsCyclic.exists_generator (α := MulAction.stabilizer S.Γ x)
        refine .inr ⟨γ.1, γ.2, or_iff_not_imp_right.2 fun hfin => Subtype.ext
          (eq_one_of_isOfFinOrder_of_forall_fixed_eq_one hΓ S.free γ.1.2
            (Submonoid.isOfFinOrder_coe.2 (not_not.1 hfin))), fun δ hδ => ?_⟩
        obtain ⟨n, hn⟩ := hγ ⟨δ, hδ⟩
        exact ⟨n, congrArg Subtype.val hn⟩)
    (α := fun a b c => R.mkQ (straightChain S ![a, b, c], 0))
    (fun γ a b c => by
      rw [← straightChain_smul γ ![a, b, c]]
      exact congrArg (fun v => R.mkQ (straightChain S v, 0)) (e₃ (γ • ·) a b c).symm)
    (fun a b c x ⟨hx, ha⟩ ⟨_, hb⟩ ⟨_, hc⟩ => hmk _ (Submodule.mem_sup_right
      ⟨single_mem_supported ℤ 1 (h.range_straight_subset hΓ (p := ⟨x, hx⟩) fun i => by
        fin_cases i <;> assumption), rfl⟩))
    (V := fun a b c d => R.mkQ (0, V ![a, b, c, d]))
    (fun γ a b c d => by
      rw [← hsym γ ![a, b, c, d]]
      exact congrArg (fun v => R.mkQ (0, V v)) (e₄ (γ • ·) a b c d).symm)
    (fun x => by
      rw [show ![x, x, x, x] = fun _ => x from funext fun i => by fin_cases i <;> rfl, hsym₀]
      exact map_zero _)
    (fun x₀ x₁ x₂ x₃ x₄ => by
      have h5 := hsum ![x₀, x₁, x₂, x₃, x₄]
      obtain ⟨s₀, s₁, s₂, s₃, s₄⟩ := hsub' x₀ x₁ x₂ x₃ x₄
      rw [Fin.sum_univ_five, s₀, s₁, s₂, s₃, s₄] at h5
      simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one, one_smul, neg_smul,
        neg_one_sq, show ((3 : Fin 5) : ℕ) = 3 from rfl, show ((4 : Fin 5) : ℕ) = 4 from rfl,
        show (-1 : ℤ) ^ 3 = -1 by norm_num, show (-1 : ℤ) ^ 4 = 1 by norm_num] at h5
      rw [← map_sub, ← map_add, ← map_sub, ← map_add, ← map_zero R.mkQ]
      refine congrArg R.mkQ (Prod.ext (by simp) (Eq.trans ?_ h5))
      simp only [sub_eq_add_neg]
      rfl)
    hθ (fun x y ⟨hx, hy⟩ => hθ₀ ⟨x, hx⟩ y hy)
    (fun a b c d => by
      have h4 := hR ![a, b, c, d]
      obtain ⟨s₀, s₁, s₂, s₃⟩ := hsub a b c d
      rw [Fin.sum_univ_four, s₀, s₁, s₂, s₃, e₄] at h4
      simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one, one_smul, neg_smul,
        neg_one_sq, show ((3 : Fin 4) : ℕ) = 3 from rfl, show (-1 : ℤ) ^ 3 = -1 by norm_num] at h4
      rw [← map_sub, ← map_add, ← map_sub, ← map_add, ← h4]
      refine congrArg R.mkQ (Prod.ext ?_ (by simp))
      simp [sub_eq_add_neg])
    ε pair hpair hsign x y hglue
  have hmem : ((0 : SChain X 2), ∑ t, ε t • V (x t)) ∈ R := by
    rw [← Submodule.Quotient.mk_eq_zero R, ← key]
    show R.mkQ _ = _
    have e : ∀ t, x t = ![x t 0, x t 1, x t 2, x t 3] := fun t =>
      funext fun i => by fin_cases i <;> rfl
    simp only [← map_zsmul, ← map_sum, ← e]
    refine congrArg R.mkQ (Prod.ext ?_ ?_)
    · simp [Prod.fst_sum]
    · simp [Prod.snd_sum]
  obtain ⟨_, ⟨z, rfl⟩, ⟨e, ξ⟩, ⟨he, hξ⟩, hze⟩ := Submodule.mem_sup.1 hmem
  obtain rfl : ξ = 0 := hξ
  refine ⟨z, fun τ hτ => he ?_, (add_zero _).symm.trans (congrArg Prod.snd hze)⟩
  have h1 : sbdry X 2 z = -e := eq_neg_of_add_eq_zero_left (congrArg Prod.fst hze)
  rwa [h1, support_neg] at hτ

/-- **Invariant cocycles of points at infinity are values on relative cycles**, of one linear map of
the chains of the manifold that kills the boundaries and the chains in the ends. -/
theorem exists_tupleValue (hΓ : S.IsOriented) (h : S.IsCuspCoordinates m l g a b) {A : Type*}
    [AddCommGroup A] (V : (Fin 4 → OnePoint ℂ) → A) :
    letI := infinityAction hΓ
    letI := cuspAction hΓ
    (∀ (γ : S.Γ) (x : Fin 4 → OnePoint ℂ), V (fun i => γ • x i) = V x) →
    (∀ x : OnePoint ℂ, V (fun _ => x) = 0) →
    (∀ x : Fin 5 → OnePoint ℂ, ∑ i : Fin 5, (-1 : ℤ) ^ (i : ℕ) • V (x ∘ i.succAbove) = 0) →
    ∃ W : SChain X 3 →ₗ[ℤ] A,
      (∀ e : SChain X 3, (∀ τ ∈ e.support, range τ ⊆ (h.ballSystem hΓ).ends (projMap S)) →
        W e = 0) ∧
      (∀ c : SChain X 4, W (sbdry X 3 c) = 0) ∧
      ∀ {ι : Type} [Fintype ι] (ε : ι → ℤ) (pair : ι × Fin 4 → ι × Fin 4),
        Function.Involutive pair →
        (∀ f, ε (pair f).1 * (-1) ^ ((pair f).2 : ℕ) = -(ε f.1 * (-1) ^ (f.2 : ℕ))) →
        ∀ (x : ι → Fin 4 → OnePoint ℂ) (y : ι → Fin 4 → Fin 4 → UpperHalfSpace),
        (∀ f, ∃ γ : S.Γ,
          (∀ j, γ • x f.1 (f.2.succAbove j) = x (pair f).1 ((pair f).2.succAbove j)) ∧
          ∀ i j, i < j → γ • y f.1 (f.2.succAbove i) (f.2.succAbove j) =
            y (pair f).1 ((pair f).2.succAbove i) ((pair f).2.succAbove j)) →
        ∃ z : SChain X 3, (∀ τ ∈ (sbdry X 2 z).support,
            range τ ⊆ (h.ballSystem hΓ).ends (projMap S)) ∧
          W z = ∑ t, ε t • V (x t) := by
  intro hsym hsym₀ hsum
  obtain ⟨θ, hθ, hθ₀⟩ := h.exists_centreMap hΓ
  obtain ⟨W, -, hW⟩ := h.exists_tupleValue_of_centreMap hΓ V hθ hθ₀ hsym hsym₀ hsum
  exact ⟨W, hW⟩

/-- **The class of glued tetrahedra with vertices at infinity is a value on a relative cycle.** One
linear map of the chains of the manifold, killing the boundaries and the chains in the ends, has
as values on relative cycles the signed sums of the symbols of tetrahedra with vertices at infinity
and a point on each edge that are glued in pairs of triangles by the group. -/
theorem exists_idealValue (hΓ : S.IsOriented) (h : S.IsCuspCoordinates m l g a b) :
    letI := infinityAction hΓ
    letI := cuspAction hΓ
    ∃ W : SChain X 3 →ₗ[ℤ] PreBloch.Group,
      (∀ e : SChain X 3, (∀ τ ∈ e.support, range τ ⊆ (h.ballSystem hΓ).ends (projMap S)) →
        W e = 0) ∧
      (∀ c : SChain X 4, W (sbdry X 3 c) = 0) ∧
      ∀ {ι : Type} [Fintype ι] (ε : ι → ℤ) (pair : ι × Fin 4 → ι × Fin 4),
        Function.Involutive pair →
        (∀ f, ε (pair f).1 * (-1) ^ ((pair f).2 : ℕ) = -(ε f.1 * (-1) ^ (f.2 : ℕ))) →
        ∀ (x : ι → Fin 4 → OnePoint ℂ) (y : ι → Fin 4 → Fin 4 → UpperHalfSpace),
        (∀ f, ∃ γ : S.Γ,
          (∀ j, γ • x f.1 (f.2.succAbove j) = x (pair f).1 ((pair f).2.succAbove j)) ∧
          ∀ i j, i < j → γ • y f.1 (f.2.succAbove i) (f.2.succAbove j) =
            y (pair f).1 ((pair f).2.succAbove i) ((pair f).2.succAbove j)) →
        ∃ z : SChain X 3, (∀ τ ∈ (sbdry X 2 z).support,
            range τ ⊆ (h.ballSystem hΓ).ends (projMap S)) ∧
          W z = ∑ t, ε t • PreBloch.tupleSymbol (x t) := by
  let _ := infinityAction hΓ
  exact h.exists_tupleValue hΓ PreBloch.tupleSymbol
    (fun γ x => PreBloch.tupleSymbol_moebius ((lift hΓ).toFun γ) x)
    (fun x => PreBloch.tupleSymbol_of_not_injective fun h =>
      absurd (h (a₁ := 0) (a₂ := 1) rfl) (by decide))
    PreBloch.sum_tupleSymbol_eq_zero

end Hyperbolic.CompleteStructure.IsCuspCoordinates
