/-
Isomorphisms of stratified complexes form a groupoid.
-/
import Canon.DefectTQFT.Bord.Complex
import Canon.Lemmas.DefectTQFT.PL.AffinePiece

/-!
# The groupoid of isomorphisms of stratified complexes

* `Iso.refl`, `Iso.symm`, `Iso.trans`: identities, inverses and composites.
* `equivalence_equivalent`: piecewise linear homeomorphism is an equivalence relation.
* `Iso.Fixes.trans` and its companions: the same relative to marked simplices.
-/

open Set Topology Filter

noncomputable section

universe u

namespace DefectTQFT.StratifiedComplex

variable {n c : ℕ} {L : Fin (n + 1) → Type u}

variable {K K' K'' : StratifiedComplex L c}

theorem mem_support {x : ℕ → ℝ} {v : ℕ} : v ∈ K.support x ↔ v ∈ K.vertexFinset ∧ x v ≠ 0 := by
  simp [support]

/-- The coordinates of a point that do not vanish are those at the vertices of its simplex. -/
theorem ne_zero_iff_mem_support (x : K.Space) (v : ℕ) : x.1 v ≠ 0 ↔ v ∈ K.support x.1 := by
  refine ⟨fun h => mem_support.2 ⟨?_, h⟩, fun h => (mem_support.1 h).2⟩
  by_contra hv
  exact h (x.2.2.1 v hv)

/-- A simplex holds all the coordinates of its points that do not vanish. -/
theorem eq_zero_of_support_subset (x : K.Space) {s : Finset ℕ} (h : K.support x.1 ⊆ s) {v : ℕ}
    (hv : v ∉ s) : x.1 v = 0 := by
  by_contra hne
  exact hv (h ((K.ne_zero_iff_mem_support x v).1 hne))

/-- A non-degenerate tuple of a simplex meets each of its vertices. -/
theorem exists_ne_zero_of_frameDet_ne_zero {s : Finset ℕ} {k : ℕ} {hs : s.card = k}
    {p : Fin k → ℕ → ℝ} (h0 : frameDet s hs p ≠ 0) {v : ℕ} (hv : v ∈ s) : ∃ i, p i v ≠ 0 := by
  obtain ⟨j, rfl⟩ : ∃ j, s.orderEmbOfFin hs j = v :=
    Set.mem_range.1 (by rw [Finset.range_orderEmbOfFin]; exact hv)
  by_contra h
  exact h0 (Matrix.det_eq_zero_of_column_eq_zero j fun i => by
    by_contra hi
    exact h ⟨i, hi⟩)

/-- A non-degenerate tuple of a simplex is linearly independent. -/
theorem linearIndependent_of_frameDet_ne_zero {s : Finset ℕ} {k : ℕ} {hs : s.card = k}
    {p : Fin k → ℕ → ℝ} (h0 : frameDet s hs p ≠ 0) : LinearIndependent ℝ p :=
  (Matrix.linearIndependent_rows_of_det_ne_zero h0).of_comp
    (LinearMap.funLeft ℝ ℝ (s.orderEmbOfFin hs))

/-- Independent points of a simplex with as many vertices have non-zero determinant. -/
theorem frameDet_ne_zero {s : Finset ℕ} {k : ℕ} (hs : s.card = k) {p : Fin k → ℕ → ℝ}
    (hps : ∀ i, ∀ v ∉ s, p i v = 0) (hp : LinearIndependent ℝ p) : frameDet s hs p ≠ 0 := by
  intro h0
  obtain ⟨a, ha, ha0⟩ := Matrix.exists_vecMul_eq_zero_iff.2 h0
  refine ha (funext (Fintype.linearIndependent_iff.1 hp a (funext fun v => ?_)))
  by_cases hv : v ∈ s
  · obtain ⟨j, rfl⟩ : ∃ j, s.orderEmbOfFin hs j = v :=
      Set.mem_range.1 (by rw [Finset.range_orderEmbOfFin]; exact hv)
    simpa [Matrix.vecMul, dotProduct] using congrFun ha0 j
  · simp [hps _ v hv]

/-- Independent points of a simplex are at most as many as its vertices. -/
theorem card_le_of_linearIndependent {k : ℕ} {p : Fin k → ℕ → ℝ} {s : Finset ℕ}
    (hps : ∀ i, ∀ v ∉ s, p i v = 0) (hp : LinearIndependent ℝ p) : k ≤ s.card := by
  have h : LinearIndependent ℝ fun i => fun v : s => p i v.1 := by
    rw [Fintype.linearIndependent_iff] at hp ⊢
    refine fun a ha => hp a (funext fun v => ?_)
    by_cases hv : v ∈ s
    · simpa using congrFun ha ⟨v, hv⟩
    · simp [hps _ v hv]
  simpa using h.fintype_card_le_finrank

/-- A relation among points of the space passes to the images of their weighted means under a
map that is affine on their hull. -/
theorem sum_smul_eq_zero_of_affine {k : ℕ} (hk : 0 < k) (x : Fin k → K.Space)
    (y : Fin k → ℕ → ℝ)
    (hxy : ∀ w ∈ stdSimplex ℝ (Fin k), ∀ w' ∈ stdSimplex ℝ (Fin k),
      ∑ i, w i • (x i).1 = ∑ i, w' i • (x i).1 → ∑ i, w i • y i = ∑ i, w' i • y i)
    {a : Fin k → ℝ} (ha : ∑ i, a i • (x i).1 = 0) : ∑ i, a i • y i = 0 := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have ha1 : ∑ i, a i = 0 := by
    have := congrArg (fun z : ℕ → ℝ => ∑ v ∈ K.vertexFinset, z v) ha
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
      Finset.sum_const_zero] at this
    rw [Finset.sum_comm] at this
    simpa [← Finset.mul_sum, fun i => (x i).2.2.2.2] using this
  let T : ℝ := ∑ i, |a i| + 1
  have hT : 0 < T := by positivity
  let b : Fin k → ℝ := fun _ => (k : ℝ)⁻¹
  let t : ℝ := (k : ℝ)⁻¹ / T
  have ht : 0 < t := by positivity
  have hbmem : b ∈ stdSimplex ℝ (Fin k) :=
    ⟨fun _ => (inv_pos.2 hk').le, by simp [b, hk'.ne']⟩
  have hmem : b + t • a ∈ stdSimplex ℝ (Fin k) := by
    refine ⟨fun i => ?_, ?_⟩
    · have h1 : |a i| ≤ T :=
        (Finset.single_le_sum (fun j _ => abs_nonneg (a j)) (Finset.mem_univ i)).trans
          (le_add_of_nonneg_right zero_le_one)
      have h2 : t * |a i| ≤ (k : ℝ)⁻¹ := by
        calc t * |a i| ≤ t * T := mul_le_mul_of_nonneg_left h1 ht.le
          _ = _ := div_mul_cancel₀ _ hT.ne'
      have h3 := neg_abs_le (a i)
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, b]
      nlinarith
    · simp [Finset.sum_add_distrib, ← Finset.mul_sum, ha1, hk'.ne', b]
  have h := hxy _ hmem _ hbmem (by
    simp [add_smul, Finset.sum_add_distrib, mul_smul, ← Finset.smul_sum, ha])
  simpa [add_smul, Finset.sum_add_distrib, mul_smul, ← Finset.smul_sum, ht.ne'] using h

/-- Two agreements of orientation compose. -/
theorem pos_of_two_products {D a a' b x x' o o' o'' : ℝ} (hD : D ≠ 0) (ha : a' = D * a)
    (hx : x' = D * x) (h : 0 < o * a' * (o' * b)) (h' : 0 < o' * b * (o'' * x')) :
    0 < o * a * (o'' * x) := by
  subst ha hx
  have hD2 : 0 < D * D := mul_self_pos.2 hD
  have hb : 0 < (o' * b) * (o' * b) := mul_self_pos.2 fun h0 => by simp [h0] at h
  have := mul_pos h h'
  have : 0 < (D * D) * ((o' * b) * (o' * b)) * (o * a * (o'' * x)) := by nlinarith
  exact pos_of_mul_pos_right this (mul_nonneg hD2.le hb.le)

namespace Iso

/-- The identity. -/
def refl (K : StratifiedComplex L c) : Iso K K where
  toHomeomorph := Homeomorph.refl K.Space
  isPL x := PL.isAffineSelectionAt_of_eventually_eq_affine (AffineMap.id ℝ _)
    (Eventually.of_forall fun _ => rfl)
  isPL_symm x := PL.isAffineSelectionAt_of_eventually_eq_affine (AffineMap.id ℝ _)
    (Eventually.of_forall fun _ => rfl)
  labelAt_eq _ := rfl
  orientation_eq := by
    intro s t k hs ht p _ _ hps hpt _ h0 _
    obtain rfl : s = t := Finset.eq_of_subset_of_card_le (fun v hv => by
      by_contra hv'
      obtain ⟨i, hi⟩ := exists_ne_zero_of_frameDet_ne_zero h0 hv
      exact hi (eq_zero_of_support_subset (p i) (hpt i) hv')) (by omega)
    exact mul_self_pos.2 (mul_ne_zero (by simp) h0)

/-- The inverse. -/
def symm (e : Iso K K') : Iso K' K where
  toHomeomorph := e.toHomeomorph.symm
  isPL := e.isPL_symm
  isPL_symm := e.isPL
  labelAt_eq y := by
    have h := e.labelAt_eq (e.toHomeomorph.symm y)
    rw [Homeomorph.apply_symm_apply] at h
    exact h.symm
  orientation_eq := by
    intro t s k ht hs q htT hsT hqt hqs hq h0 h0'
    have h := e.orientation_eq s t k hs ht (fun i => e.toHomeomorph.symm (q i)) hsT htT hqs
      (fun i => by rw [Homeomorph.apply_symm_apply]; exact hqt i)
      (fun w hw => by
        obtain ⟨y, hy1, hy2⟩ := hq w hw
        refine ⟨e.toHomeomorph.symm y, hy2, ?_⟩
        simp only [Homeomorph.apply_symm_apply, hy1])
      h0' (by simpa only [Homeomorph.apply_symm_apply] using h0)
    simp only [Homeomorph.apply_symm_apply] at h
    rw [mul_comm]
    exact h

/-- The composite. -/
def trans (e : Iso K K') (e' : Iso K' K'') : Iso K K'' where
  toHomeomorph := e.toHomeomorph.trans e'.toHomeomorph
  isPL x := (e'.isPL _).comp (e.isPL x) e.toHomeomorph.continuous.continuousAt
  isPL_symm y := (e.isPL_symm _).comp (e'.isPL_symm y) e'.toHomeomorph.symm.continuous.continuousAt
  labelAt_eq x := (e'.labelAt_eq _).trans (e.labelAt_eq x)
  orientation_eq := by
    intro s t k hs ht p hsT htT hps hpt hp h0 h0'
    obtain ⟨σ, hσ, hσc⟩ := hsT
    have hsne : s.Nonempty := nonempty_of_mem_faces (mem_faces.2 (by rw [hσ]; rfl))
    have hk : 0 < k := hs ▸ Finset.card_pos.2 hsne
    choose φ hφ hφg using hp
    let f := e.toHomeomorph
    let g := e'.toHomeomorph
    let ψ : stdSimplex ℝ (Fin k) → K.Space := fun w => φ w.1 w.2
    let a : (Fin k → ℝ) →ₗ[ℝ] ℕ → ℝ := Fintype.linearCombination ℝ fun i => (p i).1
    have ha : ∀ w : stdSimplex ℝ (Fin k), (ψ w).1 = a w.1 := fun w => by
      rw [Fintype.linearCombination_apply]
      exact hφ _ w.2
    have hψ : Continuous ψ := continuous_induced_rng.2 (continuous_pi fun v =>
      ((((LinearMap.proj v).comp a).continuous_of_finiteDimensional.comp
        continuous_subtype_val).congr fun w => (congrFun (ha w) v).symm))
    let F : stdSimplex ℝ (Fin k) → ℕ → ℝ := fun w => (f (ψ w)).1
    have hF : Continuous F := continuous_subtype_val.comp (f.continuous.comp hψ)
    obtain ⟨r, u, hdetr, hr⟩ := exists_affine_piece hk F K'.vertexFinset
      (fun w v hv => (f (ψ w)).2.2.1 v hv) hF fun w =>
      (e.isPL _).comp
        (PL.isAffineSelectionAt_of_eventually_eq_affine a.toAffineMap (Eventually.of_forall ha))
        hψ.continuousAt
    have hrw : ∀ i, (ψ (r i)).1 = ∑ l, (r i).1 l • (p l).1 := fun i => hφ _ (r i).2
    have hgw : ∀ i, (g (f (ψ (r i)))).1 = ∑ l, (r i).1 l • (g (f (p l))).1 :=
      fun i => hφg _ (r i).2
    have hdq : frameDet s hs (fun i => (ψ (r i)).1) =
        (Matrix.of fun i j => (r i).1 j).det * frameDet s hs (fun i => (p i).1) := by
      simp only [frameDet, hrw, ← Matrix.det_mul]
      congr 1
      ext i j
      simp [Matrix.mul_apply, Finset.sum_apply]
    have hdg : frameDet t ht (fun i => (g (f (ψ (r i)))).1) =
        (Matrix.of fun i j => (r i).1 j).det *
          frameDet t ht (fun i => (g (f (p i))).1) := by
      simp only [frameDet, hgw, ← Matrix.det_mul]
      congr 1
      ext i j
      simp [Matrix.mul_apply, Finset.sum_apply]
    have hq0 : frameDet s hs (fun i => (ψ (r i)).1) ≠ 0 := hdq ▸ mul_ne_zero hdetr h0
    have hg0 : frameDet t ht (fun i => (g (f (ψ (r i)))).1) ≠ 0 :=
      hdg ▸ mul_ne_zero hdetr h0'
    have hmean : ∀ w, w ∈ stdSimplex ℝ (Fin k) → ∃ x : K.Space,
        x.1 = ∑ i, w i • (ψ (r i)).1 ∧ (f x).1 = ∑ i, w i • (f (ψ (r i))).1 ∧
        (g (f x)).1 = ∑ i, w i • (g (f (ψ (r i)))).1 ∧ K'.support (f x).1 = u ∧
        K.support x.1 = s := fun w hw => by
      obtain ⟨x, hx0, hx1, hx2, hxu⟩ := hr w hw
      refine ⟨ψ x, ?_, hx2, ?_, ?_, ?_⟩
      · rw [ha]
        simp only [ha, ← map_smul, ← map_sum]
        rw [← hx1]
      · rw [show (g (f (ψ x))).1 = ∑ l, x.1 l • (g (f (p l))).1 from hφg _ x.2]
        simp only [hgw, hx1, Finset.smul_sum, smul_smul, Finset.sum_apply, Pi.smul_apply,
          smul_eq_mul, Finset.sum_smul]
        rw [Finset.sum_comm]
      · ext v
        rw [← ne_zero_iff_mem_support]
        exact hxu v
      · ext v
        rw [← ne_zero_iff_mem_support, show (ψ x).1 = ∑ l, x.1 l • (p l).1 from hφ _ x.2,
          Finset.sum_apply]
        refine ⟨fun hv => ?_, fun hv hsum => ?_⟩
        · by_contra hvs
          exact hv (Finset.sum_eq_zero fun l _ => by
            simp [eq_zero_of_support_subset (p l) (hps l) hvs])
        · obtain ⟨i, hi⟩ := exists_ne_zero_of_frameDet_ne_zero h0 hv
          have := (Finset.sum_eq_zero_iff_of_nonneg
            (fun l _ => mul_nonneg (hx0 l).le ((p l).2.1 _))).1 hsum i (Finset.mem_univ i)
          exact hi ((mul_eq_zero.1 this).resolve_left (hx0 i).ne')
    have hvert : ∀ i, K'.support (f (ψ (r i))).1 = u ∧ K.support (ψ (r i)).1 = s := fun i => by
      obtain ⟨x, hx1, -, -, hxu, hxs⟩ := hmean _ (single_mem_stdSimplex ℝ i)
      obtain rfl : x = ψ (r i) := Subtype.ext (by
        rw [hx1, Finset.sum_eq_single i (fun j _ hj => by simp [Pi.single_eq_of_ne hj])
          (fun h => absurd (Finset.mem_univ i) h)]
        simp)
      exact ⟨hxu, hxs⟩
    have hsub : ∀ i, K'.support (f (ψ (r i))).1 = u := fun i => (hvert i).1
    have hqs : ∀ i, K.support (ψ (r i)).1 = s := fun i => (hvert i).2
    have hqg : ∀ i, K''.support (g (f (ψ (r i)))).1 ⊆ t := fun i v hv => by
      by_contra hvt
      refine (ne_zero_iff_mem_support _ v).2 hv ?_
      rw [hgw, Finset.sum_apply]
      exact Finset.sum_eq_zero fun l _ => by
        simp only [Pi.smul_apply, smul_eq_mul]
        rw [show (g (f (p l))).1 v = 0 from eq_zero_of_support_subset _ (hpt l) hvt, mul_zero]
    let i₀ : Fin k := ⟨0, hk⟩
    have huσ : K'.label u = some σ := by
      have h : K'.label (K'.support (f (ψ (r i₀))).1) = K.label (K.support (ψ (r i₀)).1) :=
        e.labelAt_eq _
      rwa [hsub, hqs, hσ] at h
    have hsub' : ∀ i, ∀ v ∉ u, (f (ψ (r i))).1 v = 0 := fun i v hv =>
      eq_zero_of_support_subset _ (hsub i).le hv
    have hli : LinearIndependent ℝ fun i => (f (ψ (r i))).1 := by
      rw [Fintype.linearIndependent_iff]
      intro b hb
      refine Fintype.linearIndependent_iff.1 (linearIndependent_of_frameDet_ne_zero hg0) b
        (sum_smul_eq_zero_of_affine hk _ _ (fun w hw w' hw' h => ?_) hb)
      obtain ⟨x, -, hx2, hx3, -⟩ := hmean w hw
      obtain ⟨x', -, hx2', hx3', -⟩ := hmean w' hw'
      rw [← hx3, ← hx3', show f x = f x' from Subtype.ext (hx2.trans (h.trans hx2'.symm))]
    have hucard : u.card = k :=
      le_antisymm (by have := K'.card_le huσ; omega) (card_le_of_linearIndependent hsub' hli)
    have huT : K'.IsTop u := ⟨σ, huσ, by omega⟩
    have hu0 := frameDet_ne_zero hucard hsub' hli
    have h1 := e.orientation_eq s u k hs hucard (fun i => ψ (r i)) ⟨σ, hσ, hσc⟩ huT
      (fun i => (hqs i).le) (fun i => (hsub i).le)
      (fun w hw => by
        obtain ⟨x, hx1, hx2, -⟩ := hmean w hw
        exact ⟨x, hx1, hx2⟩) hq0 hu0
    have h2 := e'.orientation_eq u t k hucard ht (fun i => f (ψ (r i))) huT htT
      (fun i => (hsub i).le) hqg
      (fun w hw => by
        obtain ⟨x, -, hx2, hx3, -⟩ := hmean w hw
        exact ⟨f x, hx2, hx3⟩) hu0 hg0
    exact pos_of_two_products hdetr hdq hdg h1 h2

/-- Fixing marked simplices passes to the identity. -/
theorem fixes_refl (K : StratifiedComplex L c) (B : Set (Finset ℕ)) (f : ℕ → ℕ)
    (hB : ∀ s ∈ B, ∀ w : ℕ → ℝ, (∀ v, 0 ≤ w v) → ∑ v ∈ s, w v = 1 → markPoint f s w ∈ K.points) :
    (refl K).Fixes B f f :=
  fun s hs w h0 h1 => ⟨⟨_, hB s hs w h0 h1⟩, rfl, rfl⟩

/-- Fixing marked simplices passes to the inverse. -/
theorem Fixes.symm {e : Iso K K'} {B : Set (Finset ℕ)} {f f' : ℕ → ℕ} (h : e.Fixes B f f') :
    e.symm.Fixes B f' f := fun s hs w h0 h1 => by
  obtain ⟨x, hx, hx'⟩ := h s hs w h0 h1
  exact ⟨e.toHomeomorph x, hx', by
    rw [show e.symm.toHomeomorph (e.toHomeomorph x) = x from e.toHomeomorph.symm_apply_apply x,
      hx]⟩

/-- Fixing marked simplices passes to composites. -/
theorem Fixes.trans {e : Iso K K'} {e' : Iso K' K''} {B : Set (Finset ℕ)} {f f' f'' : ℕ → ℕ}
    (h : e.Fixes B f f') (h' : e'.Fixes B f' f'') : (e.trans e').Fixes B f f'' :=
  fun s hs w h0 h1 => by
    obtain ⟨x, hx, hx'⟩ := h s hs w h0 h1
    obtain ⟨y, hy, hy'⟩ := h' s hs w h0 h1
    exact ⟨x, hx, by
      rw [show y = e.toHomeomorph x from Subtype.ext (hy.trans hx'.symm)] at hy'
      exact hy'⟩

end Iso

/-- Piecewise linear homeomorphism of stratified complexes is an equivalence relation. -/
theorem equivalence_equivalent : Equivalence (Equivalent (L := L) (c := c)) :=
  ⟨fun K => ⟨Iso.refl K⟩, fun ⟨e⟩ => ⟨e.symm⟩, fun ⟨e⟩ ⟨e'⟩ => ⟨e.trans e'⟩⟩

/-- Two complexes have the same class exactly when they are piecewise linearly homeomorphic. -/
theorem class_mk_eq_mk_iff : Class.mk K = Class.mk K' ↔ Equivalent K K' :=
  ⟨fun h => (equivalence_equivalent (L := L) (c := c)).eqvGen_iff.1 (Quot.eqvGen_exact h),
    fun h => Quot.sound h⟩

end DefectTQFT.StratifiedComplex

end
