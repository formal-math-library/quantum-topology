/-
The first page of a cube model modulo one variable in terms of the finite pieces.
-/
import Canon.Lemmas.Dowlin.DeltaPieces
import Canon.Lemmas.Dowlin.ModelPieces
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# The first page of a cube model

For a cube model, with the variable of a marked arc put to zero, one linear map from the chains
of degree `a` to the reduced Khovanov chains carries the cycles of height `0` onto the chains with
`qDegree - 2 height = 2 a - shift`, kills exactly the boundaries of height `0` among them and turns
the part of height `1` of the matrix into the reduced differential.

## Main results

* `Dowlin.CubeModel.exists_pageMap`: the map.
-/

open MvPolynomial Finset Function Matrix KhovanovB

namespace Dowlin.CubeModel

variable {D : Diagram.PD} {ι σ : Type} [Fintype ι] [Fintype σ] (M : CubeModel D ι σ) (i : ι)

/-- Of two comparable states of one height the blocks are diagonal; one height apart they lie
along an edge. -/
theorem eq_or_update_of_le {s t : D.State} (h : s ≤ t) :
    ((univ.filter fun c => t c = true).card = (univ.filter fun c => s c = true).card → s = t) ∧
      ((univ.filter fun c => t c = true).card = (univ.filter fun c => s c = true).card + 1 →
        ∃ c, s c = false ∧ t = update s c true) := by
  have hsub : (univ.filter fun c => s c = true) ⊆ univ.filter fun c => t c = true := fun c hc =>
    mem_filter.2 ⟨mem_univ c, h c (mem_filter.1 hc).2⟩
  constructor
  · intro hc
    have heq := eq_of_subset_of_card_le hsub hc.le
    funext c
    have := congrArg (c ∈ ·) heq
    simp only [mem_filter, mem_univ, true_and, eq_iff_iff] at this
    exact Bool.eq_iff_iff.2 this
  · intro hc
    obtain ⟨c, hc'⟩ := card_eq_one.1 (show ((univ.filter fun c => t c = true) \
      univ.filter fun c => s c = true).card = 1 by rw [card_sdiff_of_subset hsub]; omega)
    have hmem : ∀ j, (t j = true ∧ s j ≠ true) ↔ j = c := fun j => by
      have := congrArg (j ∈ ·) hc'
      simpa using this
    obtain ⟨htc, hsc⟩ := (hmem c).2 rfl
    refine ⟨c, Bool.eq_false_iff.2 hsc, funext fun j => ?_⟩
    rcases eq_or_ne j c with rfl | hj
    · rw [update_self, htc]
    · rw [update_of_ne hj]
      cases hsj : s j with
      | true => exact h j hsj
      | false => exact Bool.eq_false_iff.2 fun htj => hj ((hmem j).1 ⟨htj, by simp [hsj]⟩)

/-- The components of a vector over one state. -/
noncomputable def atState (s : D.State) :
    (σ → MvPolynomial ι ℚ) →ₗ[MvPolynomial ι ℚ] ({x // M.vertex x = s} → MvPolynomial ι ℚ) :=
  LinearMap.funLeft _ _ Subtype.val

/-- The image under a level, at a state, comes from the states of the height below. -/
theorem atState_vecMul_levelMatrix (r : ℕ) (v : σ → MvPolynomial ι ℚ) (t : D.State) :
    M.atState t (v ᵥ* M.levelMatrix r) = ∑ s : D.State,
      if (univ.filter fun c => t c = true).card = (univ.filter fun c => s c = true).card + r
        then M.atState s v ᵥ* M.block s t else 0 := by
  funext y
  show ∑ x, v x * M.levelMatrix r x y.1 = _
  rw [← Fintype.sum_fiberwise M.vertex, Finset.sum_apply]
  refine sum_congr rfl fun s _ => ?_
  split_ifs with h
  · refine sum_congr rfl fun x _ => ?_
    rw [levelMatrix, Matrix.of_apply, x.2, y.2, if_pos h]
    rfl
  · refine sum_eq_zero fun x _ => ?_
    rw [levelMatrix, Matrix.of_apply, x.2, y.2, if_neg h, mul_zero]

/-- The block between states that are not comparable is zero. -/
theorem vecMul_block_eq_zero {s t : D.State} (h : ¬ s ≤ t)
    (v : {x // M.vertex x = s} → MvPolynomial ι ℚ) : v ᵥ* M.block s t = 0 :=
  funext fun y => sum_eq_zero fun x _ => by
    suffices h0 : M.block s t x y = 0 from (congrArg (v x * ·) h0).trans (mul_zero _)
    by_contra hxy
    exact h (x.2 ▸ y.2 ▸ M.vertex_le' hxy)

/-- The part of level zero at a state is the differential of the state. -/
theorem atState_vecMul_levelMatrix_zero (v : σ → MvPolynomial ι ℚ) (t : D.State) :
    M.atState t (v ᵥ* M.levelMatrix 0) = M.atState t v ᵥ* M.block t t := by
  rw [atState_vecMul_levelMatrix, Fintype.sum_eq_single t fun s hs => ?_, if_pos (Nat.add_zero _).symm]
  split_ifs with h
  · by_cases hle : s ≤ t
    · exact absurd ((eq_or_update_of_le hle).1 h) hs
    · exact M.vecMul_block_eq_zero hle _
  · rfl

/-- The vector over one state is homogeneous of degree `a`. -/
def IsInAt {s : D.State} (a : ℤ) (v : {x // M.vertex x = s} → MvPolynomial ι ℚ) : Prop :=
  ∀ y e, coeff e (v y) ≠ 0 → M.degree y.1 - ∑ j, (e j : ℤ) = a

/-- The vector over one state is a cycle modulo the variable `i`. -/
def IsCycleAt {s : D.State} (v : {x // M.vertex x = s} → MvPolynomial ι ℚ) : Prop :=
  ∀ y, X i ∣ (v ᵥ* M.block s s) y

/-- **The maps of the vertices to the first page.**  On the cycles over a state modulo the
variable, one linear map lands in the reduced chains at that state, has the boundaries and
multiples of the variable as its kernel, respects the degrees and turns the edges into the
reduced differential. -/
theorem exists_vertexMap (p : D.Edge)
    (hp : ∃ u : ℚ, u ≠ 0 ∧ M.arcs (X i) = MvPolynomial.C u * X p) :
    ∃ Φ : ∀ s : D.State,
        ({x // M.vertex x = s} → MvPolynomial ι ℚ) →ₗ[ℚ] (ReducedState D p → ℚ),
      (∀ s v x, M.IsCycleAt i v → Φ s v x ≠ 0 → x.1.state = s) ∧
      (∀ s a v x, M.IsCycleAt i v → M.IsInAt a v → Φ s v x ≠ 0 →
        x.1.qDegree - 2 * x.1.height = 2 * a - M.shift) ∧
      (∀ s a f, (∀ x, f x ≠ 0 → x.1.state = s ∧ x.1.qDegree - 2 * x.1.height = 2 * a - M.shift) →
        ∃ v, M.IsCycleAt i v ∧ M.IsInAt a v ∧ Φ s v = f) ∧
      (∀ s (v b : {x // M.vertex x = s} → MvPolynomial ι ℚ),
        (∀ y, X i ∣ (v - b ᵥ* M.block s s) y) → Φ s v = 0) ∧
      (∀ s a v, M.IsCycleAt i v → M.IsInAt a v → Φ s v = 0 →
        ∃ b, M.IsInAt (a + 1) b ∧ ∀ y, X i ∣ (v - b ᵥ* M.block s s) y) ∧
      ∀ s v, M.IsCycleAt i v → reducedDifferential ℚ D p (Φ s v) =
        ∑ c, if s c = false then Φ (update s c true) (v ᵥ* M.block s (update s c true)) else 0 := by
  classical
  let Q := M.toCircleCube i p hp
  obtain ⟨Ψ, hsupp, hdeg, hsurj, hker, hdiff⟩ := Q.exists_chainMap
  have hmark : ∀ s (v : {x // M.vertex x = s} → MvPolynomial ι ℚ),
      (∀ y, X i ∣ v y) ↔ v ∈ Q.markedRange s := fun s v => by
    rw [Q.mem_markedRange]
    constructor
    · intro h
      choose w hw using h
      exact ⟨w, funext fun y => (hw y).symm⟩
    · rintro ⟨w, rfl⟩ y
      exact ⟨w y, rfl⟩
  have hmem : ∀ s v, M.IsCycleAt i v ↔ v ∈ (Q.markedRange s).comap (Q.diff s) := fun s v => hmark s _
  obtain ⟨Φ, hΦ'⟩ : ∃ Φ : ∀ s : D.State,
      ({x // M.vertex x = s} → MvPolynomial ι ℚ) →ₗ[ℚ] (ReducedState D p → ℚ),
      ∀ s v (hv : v ∈ (Q.markedRange s).comap (Q.diff s)), Φ s v = Ψ s ⟨v, hv⟩ := by
    choose Φ hΦ using fun s => LinearMap.exists_extend (Ψ s)
    exact ⟨Φ, fun s v hv => LinearMap.congr_fun (hΦ s) ⟨v, hv⟩⟩
  have hdeg' : ∀ s a (v : {x // M.vertex x = s} → MvPolynomial ι ℚ),
      M.IsInAt a v ↔ Q.component s (2 * a) v = v := by
    intro s a v
    constructor
    · intro hv
      funext y
      refine MvPolynomial.ext _ _ fun e => ?_
      show coeff e (degreePart (2 * M.degree y.1 - 2 * a) (v y)) = _
      rw [coeff_degreePart]
      split_ifs with he
      · rfl
      · by_contra h0
        have := hv y e (Ne.symm h0)
        omega
    · intro h y e he
      have h' : coeff e (degreePart (2 * M.degree y.1 - 2 * a) (v y)) = coeff e (v y) :=
        congrArg (coeff e) (congrFun h y)
      rw [coeff_degreePart] at h'
      split_ifs at h' with h''
      · omega
      · exact absurd h'.symm he
  refine ⟨Φ, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s v x hv hx
    exact hsupp s ⟨v, (hmem s v).1 hv⟩ x fun h => hx ((congrFun (hΦ' s v _) x).trans h)
  · intro s a v x hv ha hx
    exact hdeg s (2 * a) ⟨v, (hmem s v).1 hv⟩ x ((hdeg' s a v).1 ha)
      fun h => hx ((congrFun (hΦ' s v _) x).trans h)
  · intro s a f hf
    obtain ⟨v, hv, hvf⟩ := hsurj s (2 * a) f hf
    exact ⟨v.1, (hmem s _).2 v.2, (hdeg' s a _).2 hv, (hΦ' s _ v.2).trans hvf⟩
  · intro s v b h
    have hm := (hmark s _).1 h
    have hv : v ∈ (Q.markedRange s).comap (Q.diff s) := by
      obtain ⟨w, hw⟩ := hm
      refine ⟨Q.diff s w, ?_⟩
      have h1 : Q.marked • Q.diff s w = Q.diff s (v - Q.diff s b) := by
        rw [← map_smul]
        exact congrArg _ hw
      rw [map_sub, Q.diff_diff, sub_zero] at h1
      exact h1
    refine (hΦ' s v hv).trans ((hker s ⟨v, hv⟩).2 ?_)
    exact Submodule.mem_sup.2 ⟨_, ⟨b, rfl⟩, _, hm, add_sub_cancel _ _⟩
  · intro s a v hv ha h0
    obtain ⟨_, ⟨b, rfl⟩, m, hm, hbm⟩ := Submodule.mem_sup.1
      ((hker s ⟨v, _⟩).1 ((hΦ' s v ((hmem s v).1 hv)).symm.trans h0))
    refine ⟨Q.component s (2 * a + 2) b, fun y e he => ?_, (hmark s _).2 ?_⟩
    · change coeff e (degreePart (2 * M.degree y.1 - (2 * a + 2)) _) ≠ 0 at he
      rw [coeff_degreePart] at he
      split_ifs at he with he'
      · omega
      · exact absurd rfl he
    · have h1 := congrArg (Q.component s (2 * a)) hbm
      rw [map_add, Q.component_diff, show Q.component s (2 * a) v = v from (hdeg' s a v).1 ha] at h1
      show v - Q.diff s (Q.component s (2 * a + 2) b) ∈ _
      rw [← h1, add_sub_cancel_left]
      exact Q.component_mem_markedRange s (2 * a) hm
  · intro s v hv
    have hedge : ∀ c, (if s c = false then Q.edge s (update s c true) v else 0) ∈
        (Q.markedRange (update s c true)).comap (Q.diff (update s c true)) := fun c => by
      split_ifs with hc
      · obtain ⟨w, hw⟩ := (hmem s v).1 hv
        refine Submodule.mem_comap.2 ?_
        rw [eq_neg_of_add_eq_zero_left (Q.diff_edge s c hc v), ← hw]
        exact neg_mem ⟨Q.edge s (update s c true) w, by simp⟩
      · exact zero_mem _
    refine ((congrArg _ (hΦ' s v ((hmem s v).1 hv))).trans
      (hdiff s ⟨v, (hmem s v).1 hv⟩ (fun c => ⟨_, hedge c⟩) fun c hc => if_pos hc)).trans ?_
    refine sum_congr rfl fun c _ => ?_
    by_cases hc : s c = false
    · refine (if_pos hc).trans (Eq.trans ?_ (if_pos hc).symm)
      exact (hΦ' _ _ (hedge c)).symm.trans (congrArg _ (if_pos hc))
    · exact (if_neg hc).trans (if_neg hc).symm

/-- **The map to the first page.** -/
theorem exists_pageMap (p : D.Edge) (hp : ∃ u : ℚ, u ≠ 0 ∧ M.arcs (X i) = MvPolynomial.C u * X p) :
    ∃ pg : ∀ a : ℤ, (M.Gen i a → ℚ) →ₗ[ℚ] (ReducedState D p → ℚ),
      (∀ a b : ℤ, b + 1 = a →
        ∀ x, x ᵥ* heightPart (M.genHeight i) (M.genHeight i) 0 (M.pieceMatrix i a b) = 0 →
          pg a x ∈ deltaPiece D p (2 * a - M.shift)) ∧
      (∀ a b : ℤ, b + 1 = a → ∀ f ∈ deltaPiece D p (2 * a - M.shift),
        ∃ x, x ᵥ* heightPart (M.genHeight i) (M.genHeight i) 0 (M.pieceMatrix i a b) = 0 ∧
          pg a x = f) ∧
      (∀ c a b : ℤ, a + 1 = c → b + 1 = a →
        ∀ x, x ᵥ* heightPart (M.genHeight i) (M.genHeight i) 0 (M.pieceMatrix i a b) = 0 →
          (pg a x = 0 ↔ x ∈ LinearMap.range
            (heightPart (M.genHeight i) (M.genHeight i) 0 (M.pieceMatrix i c a)).vecMulLinear)) ∧
      ∀ a b : ℤ, b + 1 = a →
        ∀ x, x ᵥ* heightPart (M.genHeight i) (M.genHeight i) 0 (M.pieceMatrix i a b) = 0 →
          reducedDifferential ℚ D p (pg a x) =
            pg b (x ᵥ* heightPart (M.genHeight i) (M.genHeight i) 1 (M.pieceMatrix i a b)) := by
  classical
  obtain ⟨Φ, hsupp, hdeg, hsurj, hker, hker', hdiff⟩ := M.exists_vertexMap i p hp
  let Φall : (σ → MvPolynomial ι ℚ) →ₗ[ℚ] (ReducedState D p → ℚ) :=
    ∑ s, Φ s ∘ₗ (M.atState s).restrictScalars ℚ
  have hΦall : ∀ v, Φall v = ∑ s, Φ s (M.atState s v) := fun v => LinearMap.sum_apply ..
  have hcongr : ∀ {v v'}, Killed i (v - v') → Φall v = Φall v' := fun {v v'} h => by
    rw [← sub_eq_zero, ← map_sub, hΦall]
    refine sum_eq_zero fun s _ => hker s _ 0 fun y => ?_
    rw [Matrix.zero_vecMul, sub_zero]
    exact h y.1
  have hat : ∀ {a v}, M.IsIn a v → ∀ s, M.IsInAt a (M.atState s v) :=
    fun hv s y e he => hv y.1 e he
  have hglue : ∀ (a : ℤ) (v : ∀ s, {x // M.vertex x = s} → MvPolynomial ι ℚ),
      (∀ s, M.IsInAt a (v s)) →
      ∃ w, M.IsIn a w ∧ ∀ s, M.atState s w = v s := fun a v hv =>
    ⟨fun y => v (M.vertex y) ⟨y, rfl⟩, fun y e he => hv _ ⟨y, rfl⟩ e he,
      fun s => funext fun ⟨y, hy⟩ => by subst hy; rfl⟩
  have hcyc : ∀ {a b : ℤ} {x : M.Gen i a → ℚ}, b + 1 = a →
      x ᵥ* heightPart (M.genHeight i) (M.genHeight i) 0 (M.pieceMatrix i a b) = 0 →
      ∀ s, M.IsCycleAt i (M.atState s (M.lift i a x)) := by
    intro a b x hb hx s y
    rw [heightPart_pieceMatrix, vecMul_readMatrix] at hx
    have h := M.killed_of_read_eq_zero i
      (M.isIn_vecMul (M.isShift_levelMatrix 0) hb (M.isIn_lift i x)) hx y.1
    rw [← congrFun (M.atState_vecMul_levelMatrix_zero (M.lift i a x) s) y]
    exact h
  refine ⟨fun a => Φall ∘ₗ M.lift i a, ?_, ?_, ?_, ?_⟩
  · intro a b hb x hx
    rw [LinearMap.comp_apply, hΦall]
    exact Submodule.sum_mem _ fun s _ y hy =>
      hdeg s a _ y (hcyc hb hx s) (hat (M.isIn_lift i x) s) hy
  · intro a b hb f hf
    choose v hcv hav hvf using fun s => hsurj s a (fun y => if y.1.state = s then f y else 0)
      fun y hy => by
        split_ifs at hy with hs
        · exact ⟨hs, hf y hy⟩
        · exact absurd rfl hy
    obtain ⟨w, hwin, hw⟩ := hglue a v hav
    refine ⟨M.read i a w, ?_, ?_⟩
    · rw [heightPart_pieceMatrix, vecMul_readMatrix, read_lift_read_vecMul M i _ hwin]
      refine M.read_eq_zero_of_killed i fun y => ?_
      have h := hcv (M.vertex y) ⟨y, rfl⟩
      rw [← hw, ← atState_vecMul_levelMatrix_zero] at h
      exact h
    · rw [LinearMap.comp_apply, ← hcongr (M.killed_sub_lift_read i hwin), hΦall]
      funext y
      rw [Finset.sum_apply, Fintype.sum_eq_single y.1.state fun s hs => ?_]
      · rw [hw, hvf]
        exact if_pos rfl
      · rw [hw, hvf]
        exact if_neg (Ne.symm hs)
  · intro c a b hc hb x hx
    rw [LinearMap.comp_apply, hΦall]
    constructor
    · intro h0
      have hzero : ∀ s, Φ s (M.atState s (M.lift i a x)) = 0 := fun s => funext fun y => by
        by_contra hy
        obtain rfl := hsupp _ _ _ (hcyc hb hx s) hy
        refine hy ?_
        have h := congrFun h0 y
        rwa [Finset.sum_apply, Fintype.sum_eq_single y.1.state fun t ht => of_not_not fun h' =>
          ht (hsupp _ _ _ (hcyc hb hx t) h').symm] at h
      choose β hβin hβ using fun s =>
        hker' s a _ (hcyc hb hx s) (hat (M.isIn_lift i x) s) (hzero s)
      obtain ⟨z, hzin, hz⟩ := hglue (a + 1) β hβin
      rw [hc] at hzin
      refine ⟨M.read i c z, ?_⟩
      rw [Matrix.vecMulLinear_apply, heightPart_pieceMatrix, vecMul_readMatrix,
        read_lift_read_vecMul M i _ hzin]
      conv_rhs => rw [← M.read_lift i x]
      symm
      rw [← sub_eq_zero, ← map_sub]
      refine M.read_eq_zero_of_killed i fun y => ?_
      have h := hβ (M.vertex y) ⟨y, rfl⟩
      rw [← hz, ← atState_vecMul_levelMatrix_zero] at h
      exact h
    · rintro ⟨z, rfl⟩
      rw [← hΦall, Matrix.vecMulLinear_apply, heightPart_pieceMatrix, vecMul_readMatrix,
        ← hcongr (M.killed_sub_lift_read i
          (M.isIn_vecMul (M.isShift_levelMatrix 0) hc (M.isIn_lift i z))), hΦall]
      refine sum_eq_zero fun s _ => hker s _ (M.atState s (M.lift i c z)) fun y => ?_
      rw [atState_vecMul_levelMatrix_zero, sub_self]
      exact dvd_zero _
  · intro a b hb x hx
    rw [heightPart_pieceMatrix, vecMul_readMatrix, LinearMap.comp_apply, LinearMap.comp_apply,
      ← hcongr (M.killed_sub_lift_read i
        (M.isIn_vecMul (M.isShift_levelMatrix 1) hb (M.isIn_lift i x))), hΦall, hΦall, map_sum]
    simp only [atState_vecMul_levelMatrix, map_sum, apply_ite, map_zero]
    rw [sum_comm]
    refine sum_congr rfl fun s _ => ?_
    rw [hdiff s _ (hcyc hb hx s), ← sum_filter]
    refine Eq.trans ?_ (sum_subset (subset_univ
      ((univ.filter fun c => s c = false).image fun c => update s c true)) fun t _ ht => ?_)
    · rw [sum_image fun c hc c' _ h => ?_]
      · refine sum_congr rfl fun c hc => ?_
        have hh := stateHeight_update (mem_filter.1 hc).2
        rw [stateHeight, stateHeight] at hh
        have hcard : (univ.filter fun j => update s c true j = true).card =
            (univ.filter fun j => s j = true).card + 1 := by omega
        rw [if_pos hcard]
      · by_contra hne
        have := congrFun h c
        simp only [update_self, update_of_ne hne, (mem_filter.1 hc).2] at this
        exact Bool.false_ne_true this.symm
    · split_ifs with hcard
      · by_cases hle : s ≤ t
        · obtain ⟨c, hc, rfl⟩ := (eq_or_update_of_le hle).2 hcard
          exact absurd (mem_image_of_mem _ (mem_filter.2 ⟨mem_univ c, hc⟩)) ht
        · rw [M.vecMul_block_eq_zero hle, map_zero]
      · rfl

end Dowlin.CubeModel
