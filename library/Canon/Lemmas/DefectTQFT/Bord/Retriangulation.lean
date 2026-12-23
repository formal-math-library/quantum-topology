/-
Two triangulations of one stratified polyhedron give isomorphic complexes.
-/
import Canon.Lemmas.DefectTQFT.Bord.IsoComp
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Retriangulation

If two stratified complexes are embedded in a real vector space by maps that are linear on each
simplex, with the same image, the same label at every point and agreeing orientations, the
composite of one with the inverse of the other is an isomorphism.

* `DefectTQFT.StratifiedComplex.evalAt`: the point at barycentric coordinates.
* `DefectTQFT.StratifiedComplex.isoOfEmbeddings`: the isomorphism, commuting with the embeddings
  (`evalAt_isoOfEmbeddings`).
-/

open Set Topology Filter

noncomputable section

universe u

namespace DefectTQFT.StratifiedComplex

variable {n c : ℕ} {L : Fin (n + 1) → Type u} {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- The point of `V` at barycentric coordinates `x` when the vertices of `P` sit at `g`. -/
def evalAt (P : StratifiedComplex L c) (g : ℕ → V) (x : P.Space) : V :=
  ∑ v ∈ P.vertexFinset, x.1 v • g v

/-- The same point as a sum over any set of vertices that holds the support. -/
theorem evalAt_eq_sum (P : StratifiedComplex L c) (g : ℕ → V) (x : P.Space) {s : Finset ℕ}
    (hs : s ⊆ P.vertexFinset) (hx : P.support x.1 ⊆ s) :
    evalAt P g x = ∑ v ∈ s, x.1 v • g v :=
  (Finset.sum_subset hs fun v _ hv => by rw [eq_zero_of_support_subset x hx hv, zero_smul]).symm

/-- The sum of the coordinates over any set of vertices that holds the support is one. -/
theorem sum_eq_one (P : StratifiedComplex L c) (x : P.Space) {s : Finset ℕ}
    (hs : s ⊆ P.vertexFinset) (hx : P.support x.1 ⊆ s) : ∑ v ∈ s, x.1 v = 1 := by
  rw [Finset.sum_subset hs fun v _ hv => eq_zero_of_support_subset x hx hv]
  exact x.2.2.2.2

/-- The coordinates supported on a simplex give a point. -/
theorem mem_points_of_mem_faces {P : StratifiedComplex L c} {s : Finset ℕ} (hs : s ∈ P.faces)
    {x : ℕ → ℝ} (h0 : ∀ v, 0 ≤ x v) (hsupp : ∀ v ∉ s, x v = 0) (hsum : ∑ v ∈ s, x v = 1) :
    x ∈ P.points := by
  have hsV : s ⊆ P.vertexFinset := subset_vertexFinset hs
  refine ⟨h0, fun v hv => hsupp v fun h => hv (hsV h), ?_,
    (Finset.sum_subset hsV fun v _ hv => hsupp v hv).symm.trans hsum⟩
  refine mem_faces.2 (P.isSome_of_subset hs (fun v hv => ?_) ?_)
  · by_contra h
    exact (Finset.mem_filter.1 hv).2 (hsupp v h)
  · obtain ⟨v, hv, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hsum.trans_ne one_ne_zero)
    exact ⟨v, Finset.mem_filter.2 ⟨hsV hv, hne⟩⟩

/-- An embedding puts the vertices of a simplex in affinely independent position. -/
theorem ker_eq_bot_of_injective {P : StratifiedComplex L c} {g : ℕ → V}
    (hg : Function.Injective (evalAt P g)) {t : Finset ℕ} (ht : t ∈ P.faces)
    {q : t → ℝ} (h1 : ∑ v, q v = 0) (hq : ∑ v, q v • g v = 0) : q = 0 := by
  classical
  have hne : 0 < (t.card : ℝ) := by
    exact_mod_cast Finset.card_pos.2 (nonempty_of_mem_faces ht)
  let T : ℝ := ∑ v, |q v| + 1
  have hT : 0 < T := by positivity
  let ε : ℝ := (t.card : ℝ)⁻¹ / T
  have hε : 0 < ε := by positivity
  let x : ℝ → ℕ → ℝ := fun δ v => if h : v ∈ t then (t.card : ℝ)⁻¹ + δ * q ⟨v, h⟩ else 0
  have hmem : ∀ δ, δ = 0 ∨ δ = ε → x δ ∈ P.points := fun δ hδ => by
    refine mem_points_of_mem_faces ht (fun v => ?_) (fun v hv => dif_neg hv) ?_
    · simp only [x]
      split_ifs with h
      · rcases hδ with rfl | rfl
        · simp
        · have h2 : |q ⟨v, h⟩| ≤ T :=
            (Finset.single_le_sum (fun j _ => abs_nonneg (q j)) (Finset.mem_univ _)).trans
              (le_add_of_nonneg_right zero_le_one)
          have h3 : ε * |q ⟨v, h⟩| ≤ (t.card : ℝ)⁻¹ :=
            (mul_le_mul_of_nonneg_left h2 hε.le).trans_eq (div_mul_cancel₀ _ hT.ne')
          have h4 := neg_abs_le (q ⟨v, h⟩)
          nlinarith
      · exact le_rfl
    · rw [← Finset.sum_coe_sort]
      rw [Finset.univ_eq_attach] at h1
      simp [x, Finset.sum_add_distrib, ← Finset.mul_sum, h1, hne.ne']
  have he : evalAt P g ⟨x ε, hmem ε (Or.inr rfl)⟩ = evalAt P g ⟨x 0, hmem 0 (Or.inl rfl)⟩ := by
    rw [evalAt_eq_sum P g _ (subset_vertexFinset ht) (fun v hv => by
        by_contra h
        exact (Finset.mem_filter.1 hv).2 (dif_neg h)),
      evalAt_eq_sum P g _ (subset_vertexFinset ht) (fun v hv => by
        by_contra h
        exact (Finset.mem_filter.1 hv).2 (dif_neg h)),
      ← Finset.sum_coe_sort t, ← Finset.sum_coe_sort t]
    rw [Finset.univ_eq_attach] at hq
    simp [x, add_smul, Finset.sum_add_distrib, mul_smul, ← Finset.smul_sum, hq]
  funext v
  have h := congrFun (congrArg Subtype.val (hg he)) v.1
  simpa [x, hε.ne'] using h

variable {P Q : StratifiedComplex L c}

/-- The inverse of an embedding is on the points over each simplex an affine map. -/
theorem exists_affine_inverse {g' : ℕ → V} (hg' : Function.Injective (evalAt Q g'))
    {t : Finset ℕ} (ht : t ∈ Q.faces) :
    ∃ a : V →ᵃ[ℝ] (ℕ → ℝ), ∀ y : Q.Space, Q.support y.1 ⊆ t → a (evalAt Q g' y) = y.1 := by
  classical
  let T : (t → ℝ) →ₗ[ℝ] ℝ × V :=
    (Fintype.linearCombination ℝ fun v : t => ((1 : ℝ), g' v))
  obtain ⟨R, hR⟩ := T.exists_leftInverse_of_injective (LinearMap.ker_eq_bot'.2 fun q hq => by
    rw [Fintype.linearCombination_apply, Prod.ext_iff] at hq
    simp only [Prod.fst_sum, Prod.snd_sum, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_one,
      Prod.fst_zero, Prod.snd_zero] at hq
    exact ker_eq_bot_of_injective hg' ht hq.1 hq.2)
  let E : (t → ℝ) →ₗ[ℝ] (ℕ → ℝ) :=
    LinearMap.pi fun v => if h : v ∈ t then LinearMap.proj ⟨v, h⟩ else 0
  refine ⟨(E.comp R).toAffineMap.comp ((AffineMap.const ℝ V (1 : ℝ)).prod (AffineMap.id ℝ V)),
    fun y hy => ?_⟩
  have hT : T (fun v => y.1 v) = (1, evalAt Q g' y) := by
    rw [Fintype.linearCombination_apply, evalAt_eq_sum Q g' y (subset_vertexFinset ht) hy]
    refine Prod.ext ?_ ?_
    · simp [Prod.fst_sum, Finset.sum_attach t fun v => y.1 v,
        sum_eq_one Q y (subset_vertexFinset ht) hy]
    · simp [Prod.snd_sum, Finset.sum_attach t fun v => y.1 v • g' v]
  have hRT : R (1, evalAt Q g' y) = fun v : t => y.1 v := by
    rw [← hT, ← LinearMap.comp_apply, hR, LinearMap.id_apply]
  funext v
  change E (R (1, evalAt Q g' y)) v = y.1 v
  rw [hRT, LinearMap.pi_apply]
  by_cases h : v ∈ t
  · simp [h]
  · simp [h, eq_zero_of_support_subset y hy h]

/-- The space of a complex is compact. -/
theorem isCompact_points (P : StratifiedComplex L c) : IsCompact P.points := by
  classical
  have hsub : P.points ⊆ Set.pi univ fun v => if v ∈ P.vertexFinset then Icc (0 : ℝ) 1 else {0} :=
    fun x hx v _ => by
      simp only
      split_ifs with h
      · exact ⟨hx.1 v, hx.2.2.2 ▸ Finset.single_le_sum (fun w _ => hx.1 w) h⟩
      · exact hx.2.1 v h
  refine (isCompact_univ_pi fun v => ?_).of_isClosed_subset ?_ hsub
  · split_ifs
    · exact isCompact_Icc
    · exact isCompact_singleton
  have h : P.points = ⋃ s ∈ P.vertexFinset.powerset.filter (fun s => s ∈ P.faces),
      {x | (∀ v, 0 ≤ x v) ∧ (∀ v ∉ s, x v = 0) ∧ ∑ v ∈ s, x v = 1} := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_powerset, mem_iUnion, exists_prop]
    refine ⟨fun hx => ⟨_, ⟨Finset.filter_subset _ _, hx.2.2.1⟩, hx.1, fun v hv =>
      eq_zero_of_support_subset ⟨x, hx⟩ subset_rfl hv,
      sum_eq_one P ⟨x, hx⟩ (Finset.filter_subset _ _) subset_rfl⟩,
      fun ⟨s, hs, h0, h1, h2⟩ => mem_points_of_mem_faces hs.2 h0 h1 h2⟩
  rw [h]
  refine Set.Finite.isClosed_biUnion (Finset.finite_toSet _) fun s _ => ?_
  simp only [Set.ofPred_and, Set.ofPred_forall]
  exact (isClosed_iInter fun v => isClosed_le continuous_const (continuous_apply v)).inter
    ((isClosed_iInter fun v => isClosed_iInter fun _ =>
      isClosed_eq (continuous_apply v) continuous_const).inter
      (isClosed_eq (continuous_finsetSum _ fun v _ => continuous_apply v) continuous_const))

instance (P : StratifiedComplex L c) : CompactSpace P.Space :=
  isCompact_iff_compactSpace.1 (isCompact_points P)

/-- The map of points between two embedded complexes with one image is piecewise linear. -/
theorem isAffineSelectionAt_of_evalAt_eq {g g' : ℕ → V} (hg' : Function.Injective (evalAt Q g'))
    (f : P.Space → Q.Space) (hf : ∀ x, evalAt Q g' (f x) = evalAt P g x) (x : P.Space) :
    PL.IsAffineSelectionAt (Subtype.val : P.Space → ℕ → ℝ) (Subtype.val ∘ f) x := by
  classical
  let a : (t : Finset ℕ) → (ℕ → ℝ) →ᵃ[ℝ] (ℕ → ℝ) := fun t =>
    if h : t ∈ Q.faces then
      (exists_affine_inverse hg' h).choose.comp
        (∑ v ∈ P.vertexFinset,
          (LinearMap.proj v : (ℕ → ℝ) →ₗ[ℝ] ℝ).smulRight (g v)).toAffineMap
    else 0
  refine ⟨univ, univ_mem, Q.vertexFinset.powerset.image a, fun y _ =>
    ⟨a (Q.support (f y).1), Finset.mem_image_of_mem _
      (Finset.mem_powerset.2 (Finset.filter_subset _ _)), ?_⟩⟩
  have h : Q.support (f y).1 ∈ Q.faces := (f y).2.2.2.1
  simp only [a, dif_pos h, AffineMap.comp_apply, LinearMap.coe_toAffineMap, LinearMap.sum_apply,
    LinearMap.smulRight_apply, LinearMap.proj_apply]
  rw [show (∑ v ∈ P.vertexFinset, y.1 v • g v) = evalAt Q g' (f y) from (hf y).symm,
    (exists_affine_inverse hg' h).choose_spec (f y) subset_rfl]
  rfl

variable [TopologicalSpace V] [T2Space V] [ContinuousAdd V] [ContinuousSMul ℝ V]

/-- The isomorphism between two complexes that linear embeddings carry onto one stratified
polyhedron: equal images, equal labels at equal points, and, for top simplices with affinely
related vertices, a change of vertices with the sign of the two orientations. -/
def isoOfEmbeddings (P Q : StratifiedComplex L c) (g g' : ℕ → V)
    (hg : Function.Injective (evalAt P g)) (hg' : Function.Injective (evalAt Q g'))
    (hrange : range (evalAt P g) = range (evalAt Q g'))
    (hlab : ∀ x y, evalAt P g x = evalAt Q g' y → Q.labelAt y = P.labelAt x)
    (horient : ∀ (s t : Finset ℕ) (k : ℕ) (hs : s.card = k) (ht : t.card = k)
      (M : Matrix (Fin k) (Fin k) ℝ), P.IsTop s → Q.IsTop t → M.det ≠ 0 →
      (∀ i, ∑ j, M i j = 1) →
      (∀ i, g' (t.orderEmbOfFin ht i) = ∑ j, M i j • g (s.orderEmbOfFin hs j)) →
      0 < ((P.orient s : ℤ) : ℝ) * ((Q.orient t : ℤ) : ℝ) * M.det) :
    Iso P Q :=
  let F : P.Space ≃ Q.Space :=
    ((Equiv.ofInjective _ hg).trans (Equiv.setCongr hrange)).trans (Equiv.ofInjective _ hg').symm
  have hF : ∀ x, evalAt Q g' (F x) = evalAt P g x := fun x =>
    Equiv.apply_ofInjective_symm hg' _
  have hc : ∀ (R : StratifiedComplex L c) (h : ℕ → V), Continuous (evalAt R h) := fun R h =>
    continuous_finsetSum _ fun v _ =>
      (((continuous_apply v).comp continuous_subtype_val).smul continuous_const)
  have hcont : Continuous F :=
    ((((hc Q g').isClosedEmbedding hg').isEmbedding.isInducing.continuous_iff (f := F)).2
      (by convert hc P g using 1; exact funext hF))
  { toHomeomorph := hcont.homeoOfEquivCompactToT2
    isPL := isAffineSelectionAt_of_evalAt_eq hg' F hF
    isPL_symm := isAffineSelectionAt_of_evalAt_eq hg F.symm fun y => by
      rw [← hF (F.symm y), F.apply_symm_apply]
    labelAt_eq := fun x => hlab x (F x) (hF x).symm
    orientation_eq := by
      intro s t k hs ht p hsT htT hps hpt _ h0 h0'
      change ∀ i, Q.support (F (p i)).1 ⊆ t at hpt
      change frameDet t ht (fun i => (F (p i)).1) ≠ 0 at h0'
      change 0 < _ * (_ * frameDet t ht (fun i => (F (p i)).1))
      let A : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun i j => (p i).1 (s.orderEmbOfFin hs j)
      let B : Matrix (Fin k) (Fin k) ℝ :=
        Matrix.of fun i j => (F (p i)).1 (t.orderEmbOfFin ht j)
      have hB : IsUnit B.det := isUnit_iff_ne_zero.2 h0'
      have hsum : ∀ {R : StratifiedComplex L c} (q : R.Space) (r : Finset ℕ) (hr : r.card = k),
          R.IsTop r → R.support q.1 ⊆ r → (∑ j, q.1 (r.orderEmbOfFin hr j) = 1 ∧
            ∀ h : ℕ → V, evalAt R h q =
              ∑ j, q.1 (r.orderEmbOfFin hr j) • h (r.orderEmbOfFin hr j)) := by
        intro R q r hr hrT hq
        obtain ⟨σ, hσ, -⟩ := hrT
        have hrV : r ⊆ R.vertexFinset := subset_vertexFinset (mem_faces.2 (by rw [hσ]; rfl))
        refine ⟨?_, fun h => ?_⟩
        · rw [← sum_eq_one R q hrV hq]
          conv_rhs => rw [← Finset.map_orderEmbOfFin_univ r hr, Finset.sum_map]
          rfl
        · rw [evalAt_eq_sum R h q hrV hq]
          conv_lhs => rw [← Finset.map_orderEmbOfFin_univ r hr, Finset.sum_map]
          rfl
      have hrow : ∀ i, ∑ j, (B⁻¹ * A) i j = 1 := fun i => by
        have hA1 : A.mulVec 1 = 1 := funext fun i => by
          simpa [Matrix.mulVec, dotProduct, A] using (hsum (p i) s hs hsT (hps i)).1
        have hB1 : B.mulVec 1 = 1 := funext fun i => by
          simpa [Matrix.mulVec, dotProduct, B] using (hsum (F (p i)) t ht htT (hpt i)).1
        have : (B⁻¹ * A).mulVec 1 = 1 := by
          rw [← Matrix.mulVec_mulVec, hA1]
          conv_lhs => rw [← hB1]
          rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul B hB, Matrix.one_mulVec]
        simpa [Matrix.mulVec, dotProduct] using congrFun this i
      have hgM : ∀ i, g' (t.orderEmbOfFin ht i) =
          ∑ j, (B⁻¹ * A) i j • g (s.orderEmbOfFin hs j) := fun i => by
        have hBA : ∀ l, ∑ j, A l j • g (s.orderEmbOfFin hs j) =
            ∑ j, B l j • g' (t.orderEmbOfFin ht j) := fun l => by
          change ∑ j, (p l).1 (s.orderEmbOfFin hs j) • g (s.orderEmbOfFin hs j) = _
          rw [← (hsum (p l) s hs hsT (hps l)).2 g, ← hF,
            (hsum (F (p l)) t ht htT (hpt l)).2 g']
          rfl
        simp only [Matrix.mul_apply, Finset.sum_smul, mul_smul]
        rw [Finset.sum_comm]
        simp only [← Finset.smul_sum, hBA]
        simp only [Finset.smul_sum, smul_smul]
        rw [Finset.sum_comm]
        simp only [← Finset.sum_smul, ← Matrix.mul_apply, Matrix.nonsing_inv_mul B hB,
          Matrix.one_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ,
          if_true]
      have hdet : (B⁻¹ * A).det = B.det⁻¹ * A.det := by
        rw [Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
      have h := horient s t k hs ht (B⁻¹ * A) hsT htT
        (by rw [hdet]; exact mul_ne_zero (inv_ne_zero h0') h0) hrow hgM
      rw [hdet] at h
      change 0 < ((P.orient s : ℤ) : ℝ) * A.det * (((Q.orient t : ℤ) : ℝ) * B.det)
      have hB2 : 0 < B.det * B.det := mul_self_pos.2 h0'
      refine lt_of_lt_of_eq (mul_pos h hB2) ?_
      have : B.det ≠ 0 := h0'
      field_simp }

/-- The isomorphism between two embedded complexes commutes with the embeddings. -/
theorem evalAt_isoOfEmbeddings (P Q : StratifiedComplex L c) (g g' : ℕ → V)
    (hg : Function.Injective (evalAt P g)) (hg' : Function.Injective (evalAt Q g'))
    (hrange : range (evalAt P g) = range (evalAt Q g')) (hlab) (horient) (x : P.Space) :
    evalAt Q g' ((isoOfEmbeddings P Q g g' hg hg' hrange hlab horient).toHomeomorph x) =
      evalAt P g x :=
  Equiv.apply_ofInjective_symm hg' _

end DefectTQFT.StratifiedComplex

end
