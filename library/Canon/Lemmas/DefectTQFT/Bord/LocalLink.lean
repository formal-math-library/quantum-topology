/-
Locally isomorphic complexes have isomorphic links.
-/
import Canon.Lemmas.DefectTQFT.Bord.LinearSubdivision

/-!
# Links and local isomorphisms

A piecewise linear homeomorphism between neighbourhoods of two vertices that takes one vertex to
the other and keeps labels and orientations is, close to the vertex, linear on rays; projecting
radially gives an isomorphism of the links.

* `DefectTQFT.StratifiedComplex.exists_linear_on_rays`: the map is linear on short rays.
* `DefectTQFT.StratifiedComplex.exists_radial`: the radial projection between the links.
* `DefectTQFT.StratifiedComplex.exists_iso_link_of_local`: the isomorphism of the links, the map
  itself on rays where it keeps the weight of the vertex.
-/

open Set Finset Filter Topology

noncomputable section

universe u

namespace DefectTQFT.StratifiedComplex

variable {n c : ℕ} {L : Fin (n + 1) → Type u} {P Q : StratifiedComplex L c} {v w : ℕ}

/-- The coordinate sets close to one at a vertex form a neighbourhood basis there. -/
theorem exists_forall_mem_of_mem_nhds (qw : Q.Space) (hqw : qw.1 = Pi.single w 1)
    {U : Set Q.Space} (hU : U ∈ 𝓝 qw) : ∃ δ : ℝ, 0 < δ ∧ ∀ y : Q.Space, 1 - δ < y.1 w → y ∈ U := by
  have hK : IsCompact (interior U)ᶜ := isOpen_interior.isClosed_compl.isCompact
  rcases ((interior U)ᶜ).eq_empty_or_nonempty with he | hne
  · exact ⟨1, one_pos, fun y _ => interior_subset (compl_empty_iff.1 he ▸ mem_univ y)⟩
  obtain ⟨y₀, hy₀, hmax⟩ := hK.exists_isMaxOn hne (f := fun y : Q.Space => y.1 w)
    ((continuous_apply w).comp continuous_subtype_val).continuousOn
  have hlt : y₀.1 w < 1 := by
    refine lt_of_le_of_ne (IsConeAt.apex_weight_le_one y₀) fun h => ?_
    by_cases he : y₀.1 = Pi.single w 1
    · obtain rfl : y₀ = qw := Subtype.ext (he.trans hqw.symm)
      exact hy₀ (mem_interior_iff_mem_nhds.2 hU)
    · obtain ⟨z, r, hr, -, hrw, -⟩ := exists_eq_ray y₀ (by rw [h]; exact one_pos) he
      linarith
  refine ⟨1 - y₀.1 w, by linarith, fun y hy => interior_subset (by_contra fun h => ?_)⟩
  have : y.1 w ≤ y₀.1 w := hmax h
  linarith

/-- A continuous map that is near a vertex a selection of affine maps takes short rays from the
vertex linearly to rays. -/
theorem exists_linear_on_rays (pv : P.Space) (hpv : pv.1 = Pi.single v 1) (qw : Q.Space)
    (hqw : qw.1 = Pi.single w 1) {U : Set Q.Space} (hU : U ∈ 𝓝 qw) (g : Q.Space → P.Space)
    (hgw : g qw = pv) (hcont : ContinuousOn g U) (A : Finset ((ℕ → ℝ) →ᵃ[ℝ] (ℕ → ℝ)))
    (hA : ∀ y ∈ U, ∃ a ∈ A, (g y).1 = a y.1) :
    ∃ e : ℝ, 0 < e ∧ e < 1 ∧ ∃ B : Finset ((ℕ → ℝ) →ᵃ[ℝ] (ℕ → ℝ)),
      (∀ y : Q.Space, 1 - e ≤ y.1 w → y ∈ U ∧ 0 < (g y).1 v ∧ ∃ a ∈ B, (g y).1 = a y.1) ∧
      ∀ (z : (Q.link w).Space) (r : ℝ), 0 < r → r ≤ e → ∀ y y' : Q.Space, y.1 = ray w r z.1 →
        y'.1 = ray w e z.1 → (g y).1 = ray v (r / e) (g y').1 := by
  classical
  set B := A.filter fun a => a (Pi.single w 1) = Pi.single v 1
  have hg : ContinuousAt g qw := hcont.continuousAt hU
  have hbad : ∀ a ∈ A, a ∉ B → ∀ᶠ y in 𝓝 qw, (g y).1 ≠ a y.1 := fun a ha haB => by
    have h0 : (g qw).1 - a qw.1 ≠ 0 := by
      rw [hgw, hpv, hqw, sub_ne_zero]
      exact fun h => haB (Finset.mem_filter.2 ⟨ha, h.symm⟩)
    have hc : ContinuousAt (fun y : Q.Space => (g y).1 - a y.1) qw :=
      (continuous_subtype_val.continuousAt.comp hg).sub (continuous_affine_comp a).continuousAt
    exact (hc.eventually_ne h0).mono fun y hy h => hy (sub_eq_zero.2 h)
  have hpos : ∀ᶠ y in 𝓝 qw, 0 < (g y).1 v :=
    (((continuous_apply v).comp continuous_subtype_val).continuousAt.comp hg).eventually
      (lt_mem_nhds (show (0 : ℝ) < (g qw).1 v by rw [hgw, hpv]; simp))
  have hgood : ∀ᶠ y in 𝓝 qw, y ∈ U ∧ 0 < (g y).1 v ∧ ∃ a ∈ B, (g y).1 = a y.1 := by
    filter_upwards [hU, hpos, (Filter.eventually_all_finset (A \ B)).2 fun a ha =>
      hbad a (Finset.mem_sdiff.1 ha).1 (Finset.mem_sdiff.1 ha).2] with y hy hy' hne
    obtain ⟨a, ha, hya⟩ := hA y hy
    exact ⟨hy, hy', a, by_contra fun h => hne a (Finset.mem_sdiff.2 ⟨ha, h⟩) hya, hya⟩
  obtain ⟨δ, hδ, hδU⟩ := exists_forall_mem_of_mem_nhds qw hqw hgood
  obtain ⟨e, he0, heδ, he1⟩ : ∃ e : ℝ, 0 < e ∧ e < δ ∧ e < 1 :=
    ⟨min δ 1 / 2, by have := lt_min hδ one_pos; linarith,
      by have := min_le_left δ (1 : ℝ); linarith,
      by have := min_le_right δ (1 : ℝ); linarith⟩
  refine ⟨e, he0, he1, B, fun y hy => hδU y (by linarith), fun z r hr hre y y' hy hy' => ?_⟩
  have : PreconnectedSpace (Set.Ioc (0 : ℝ) e) :=
    Subtype.preconnectedSpace isPreconnected_Ioc
  have hmem : ∀ t : Set.Ioc (0 : ℝ) e, ray w t.1 z.1 ∈ Q.points := fun t =>
    ray_mem_points z t.2.1.le (t.2.2.trans he1.le)
  let γ : Set.Ioc (0 : ℝ) e → Q.Space := fun t => ⟨ray w t.1 z.1, hmem t⟩
  have hγ : Continuous γ := (((continuous_const.sub continuous_subtype_val).smul
    continuous_const).add (continuous_subtype_val.smul continuous_const)).subtype_mk _
  have hγw : ∀ t, 1 - e ≤ (γ t).1 w := fun t => by
    change 1 - e ≤ ray w t.1 z.1 w
    rw [ray_self (apply_eq_zero_of_link z)]
    linarith [t.2.2]
  have hgγ : ∀ t, γ t ∈ U ∧ 0 < (g (γ t)).1 v ∧ ∃ a ∈ B, (g (γ t)).1 = a (γ t).1 := fun t =>
    hδU _ (by linarith [hγw t])
  have hB : ∀ a ∈ B, ∀ t : ℝ, a (ray w t z.1) = ray v t (a z.1) := fun a ha t => by
    rw [map_ray, (Finset.mem_filter.1 ha).2, ray]
  obtain ⟨a, ha, hae⟩ := (hgγ ⟨e, he0, le_rfl⟩).2.2
  have hfix : ∀ t, (g (γ t)).1 = a (ray w t.1 z.1) :=
    eq_of_selection_of_preconnected B (fun b (t : Set.Ioc (0 : ℝ) e) => b (ray w t.1 z.1))
      (fun t => (g (γ t)).1)
      (continuous_subtype_val.comp (hcont.comp_continuous hγ fun t => (hgγ t).1))
      (fun b _ => (continuous_affine_comp b).comp hγ)
      (fun t => (hgγ t).2.2)
      (fun b hb b' hb' t t' h => by
        simp only [hB _ hb, hB _ hb'] at h ⊢
        simp only [ray, add_right_inj] at h ⊢
        rw [smul_right_injective _ t.2.1.ne' h])
      ha hae
  rw [show y = γ ⟨r, hr, hre⟩ from Subtype.ext hy,
    show y' = γ ⟨e, he0, le_rfl⟩ from Subtype.ext hy',
    hfix, hfix, hB a ha, hB a ha]
  show ray v r _ = (1 - r / e) • Pi.single v 1 + (r / e) • ray v e _
  rw [ray_comp, div_mul_cancel₀ r he0.ne']

/-- Coordinates reweighted by positive factors. -/
theorem exists_reweight (R : StratifiedComplex L c) {r : ℕ → ℝ} (hr : ∀ i, 0 < r i)
    (x : R.Space) : ∃ (y : R.Space) (S : ℝ), 0 < S ∧ R.support y.1 = R.support x.1 ∧
      S = ∑ i ∈ R.vertexFinset, x.1 i * r i ∧ ∀ i, y.1 i = x.1 i * r i / S := by
  set S := ∑ i ∈ R.vertexFinset, x.1 i * r i
  obtain ⟨i, hi, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero (x.2.2.2.2.trans_ne one_ne_zero)
  have hS : 0 < S := Finset.sum_pos' (fun j _ => mul_nonneg (x.2.1 j) (hr j).le)
    ⟨i, hi, mul_pos ((x.2.1 i).lt_of_ne' hne) (hr i)⟩
  have hsupp : R.support (fun i => x.1 i * r i / S) = R.support x.1 :=
    Finset.filter_congr fun j _ => by simp [(hr j).ne', hS.ne']
  refine ⟨⟨_, fun j => div_nonneg (mul_nonneg (x.2.1 j) (hr j).le) hS.le,
    fun j hj => by simp [x.2.2.1 j hj], hsupp ▸ x.2.2.2.1, ?_⟩, S, hS, hsupp, rfl, fun _ => rfl⟩
  rw [← Finset.sum_div]
  exact div_self hS.ne'

/-- Positive weights of a mean with non-zero determinant. -/
theorem exists_averaging (k : ℕ) : ∃ W : Matrix (Fin k) (Fin k) ℝ,
    (∀ i j, 0 < W i j) ∧ (∀ i, ∑ j, W i j = 1) ∧ W.det ≠ 0 := by
  refine ⟨Matrix.of fun i j => ((k : ℝ) + 1)⁻¹ * (if i = j then 2 else 1), fun i j => ?_,
    fun i => ?_, fun h => ?_⟩
  · have : (0 : ℝ) < ((k : ℝ) + 1)⁻¹ := by positivity
    simp only [Matrix.of_apply]
    split_ifs <;> positivity
  · simp only [Matrix.of_apply, ← Finset.mul_sum]
    rw [show (∑ j, if i = j then (2 : ℝ) else 1) = ∑ j, ((if i = j then (1 : ℝ) else 0) + 1) from
      Finset.sum_congr rfl fun j _ => by split_ifs <;> norm_num, Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one]
    field_simp
    ring
  · obtain ⟨x, hx, h0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h
    have hi : ∀ i, x i + ∑ j, x j = 0 := fun i => by
      have := congrFun h0 i
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, mul_assoc, ← Finset.mul_sum,
        Pi.zero_apply, mul_eq_zero, inv_eq_zero] at this
      refine Eq.trans ?_ (this.resolve_left (by positivity))
      rw [show (∑ j, (if i = j then (2 : ℝ) else 1) * x j) =
        ∑ j, ((if i = j then x j else 0) + x j) from
        Finset.sum_congr rfl fun j _ => by split_ifs <;> ring, Finset.sum_add_distrib]
      simp
    have hs : (∑ j, x j) * ((k : ℝ) + 1) = 0 := by
      have := Finset.sum_eq_zero fun i (_ : i ∈ (Finset.univ : Finset (Fin k))) => hi i
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul] at this
      linarith
    refine hx (funext fun i => ?_)
    have := hi i
    rw [(mul_eq_zero.1 hs).resolve_right (by positivity), add_zero] at this
    exact this

/-- A local homeomorphism that is piecewise linear projects radially to a bijection of the links
that keeps labels; `ρ` is the height of the image of the point at height `e`. -/
theorem exists_radial (pv : P.Space) (hpv : pv.1 = Pi.single v 1) (qw : Q.Space)
    (hqw : qw.1 = Pi.single w 1) {U : Set Q.Space} (hU : U ∈ 𝓝 qw) (g : Q.Space → P.Space)
    (hgw : g qw = pv) (hcont : ContinuousOn g U) (hinj : Set.InjOn g U)
    (hopen : 𝓝 pv ≤ Filter.map g (𝓝 qw)) (A : Finset ((ℕ → ℝ) →ᵃ[ℝ] (ℕ → ℝ)))
    (hA : ∀ y ∈ U, ∃ a ∈ A, (g y).1 = a y.1)
    (hlab : ∀ y ∈ U, P.labelAt (g y) = Q.labelAt y) :
    ∃ e : ℝ, 0 < e ∧ e < 1 ∧ ∃ (B : Finset ((ℕ → ℝ) →ᵃ[ℝ] (ℕ → ℝ)))
        (h : (Q.link w).Space → (P.link v).Space) (ρ : (Q.link w).Space → ℝ),
      Function.Bijective h ∧ (∀ z, 0 < ρ z) ∧
      (∀ z, (P.link v).labelAt (h z) = (Q.link w).labelAt z) ∧
      (∀ (z : (Q.link w).Space) (y : Q.Space), y.1 = ray w e z.1 → ∃ a ∈ B, (g y).1 = a y.1) ∧
      ∀ (z : (Q.link w).Space) (r : ℝ), 0 < r → r ≤ e → ∀ y : Q.Space, y.1 = ray w r z.1 →
        y ∈ U ∧ (g y).1 = ray v (r / e * ρ z) (h z).1 := by
  classical
  obtain ⟨e, he0, he1, B, hnear, hlin⟩ := exists_linear_on_rays pv hpv qw hqw hU g hgw hcont A hA
  have hwV : qw.1 w = 1 := by simp [hqw]
  -- the radial projection `h`, with the height `ρ` of the image
  let Y : (Q.link w).Space → Q.Space := fun z => ⟨ray w e z.1, ray_mem_points z he0.le he1.le⟩
  have hYw : ∀ z, (Y z).1 w = 1 - e := fun z => ray_self (apply_eq_zero_of_link z) e
  have hYU : ∀ z, Y z ∈ U ∧ 0 < (g (Y z)).1 v ∧ ∃ a ∈ B, (g (Y z)).1 = a (Y z).1 := fun z =>
    hnear _ (hYw z).ge
  have hqwU : qw ∈ U := mem_of_mem_nhds hU
  have hproj : ∀ z, ∃ (z' : (P.link v).Space) (ρ : ℝ),
      0 < ρ ∧ ρ < 1 ∧ (g (Y z)).1 = ray v ρ z'.1 := fun z => by
    obtain ⟨z', ρ, h1, h2, -, h3⟩ := exists_eq_ray (g (Y z)) (hYU z).2.1 fun h => by
      have := hinj (hYU z).1 hqwU ((Subtype.ext (h.trans hpv.symm) : g (Y z) = pv).trans hgw.symm)
      rw [← this, hYw] at hwV
      linarith
    exact ⟨z', ρ, h1, h2, h3⟩
  choose h ρ hρ0 hρ1 hρ using hproj
  have hrays : ∀ (z : (Q.link w).Space) (r : ℝ), 0 < r → r ≤ e → ∀ y : Q.Space,
      y.1 = ray w r z.1 → y ∈ U ∧ (g y).1 = ray v (r / e * ρ z) (h z).1 := fun z r hr hre y hy => by
    refine ⟨(hnear y ?_).1, ?_⟩
    · rw [hy, ray_self (apply_eq_zero_of_link z)]
      linarith
    · rw [hlin z r hr hre y (Y z) hy rfl, hρ]
      exact ray_comp v _ _ _
  have hhinj : Function.Injective h := fun z z' hz => by
    set τ := min (ρ z) (ρ z')
    have hτ : 0 < τ := lt_min (hρ0 z) (hρ0 z')
    have hle : ∀ ρ', 0 < ρ' → τ ≤ ρ' → 0 < e * τ / ρ' ∧ e * τ / ρ' ≤ e := fun ρ' h0 h1 =>
      ⟨by positivity, by rw [div_le_iff₀ h0]; exact mul_le_mul_of_nonneg_left h1 he0.le⟩
    obtain ⟨a0, a1⟩ := hle _ (hρ0 z) (min_le_left _ _)
    obtain ⟨b0, b1⟩ := hle _ (hρ0 z') (min_le_right _ _)
    obtain ⟨hyU, hy⟩ := hrays z _ a0 a1 ⟨_, ray_mem_points z a0.le (a1.trans he1.le)⟩ rfl
    obtain ⟨hyU', hy'⟩ := hrays z' _ b0 b1 ⟨_, ray_mem_points z' b0.le (b1.trans he1.le)⟩ rfl
    have key : ∀ ρ', 0 < ρ' → e * τ / ρ' / e * ρ' = τ := fun ρ' h0 => by field_simp
    rw [key _ (hρ0 z)] at hy
    rw [key _ (hρ0 z'), ← hz] at hy'
    exact (eq_of_ray_eq a0.ne' (congrArg Subtype.val
      (hinj hyU hyU' (Subtype.ext (hy.trans hy'.symm))))).2
  have hhsurj : Function.Surjective h := fun z' => by
    have hW : {y : Q.Space | 1 - e < y.1 w} ∈ 𝓝 qw :=
      (isOpen_lt continuous_const ((continuous_apply w).comp continuous_subtype_val)).mem_nhds
        (show 1 - e < qw.1 w by linarith)
    obtain ⟨δ, hδ, hδg⟩ := exists_forall_mem_of_mem_nhds pv hpv (hopen (image_mem_map hW))
    obtain ⟨η, hη0, hη1, hηδ⟩ : ∃ η : ℝ, 0 < η ∧ η < 1 ∧ η < δ :=
      ⟨min δ 1 / 2, by have := lt_min hδ one_pos; linarith,
        by have := min_le_right δ (1 : ℝ); linarith,
        by have := min_le_left δ (1 : ℝ); linarith⟩
    obtain ⟨y, hy, hgy⟩ := hδg ⟨_, ray_mem_points z' hη0.le hη1.le⟩ (by
      show 1 - δ < ray v η z'.1 v
      rw [ray_self (apply_eq_zero_of_link z')]
      linarith)
    obtain ⟨z, r, hr, -, hrw, hyz⟩ := exists_eq_ray y
      (by linarith [show 1 - e < y.1 w from hy]) fun h => by
      have := congrFun (congrArg Subtype.val hgy) v
      simp only [show y = qw from Subtype.ext (h.trans hqw.symm), hgw, hpv, Pi.single_eq_same,
        ray_self (apply_eq_zero_of_link z')] at this
      linarith
    have hre : r ≤ e := by linarith [show 1 - e < y.1 w from hy]
    have hyg := (hrays z r hr hre y hyz).2
    rw [hgy] at hyg
    exact ⟨z, (eq_of_ray_eq hη0.ne' hyg).2.symm⟩
  have hhlab : ∀ z, (P.link v).labelAt (h z) = (Q.link w).labelAt z := fun z => by
    rw [← labelAt_ray (h z) (hρ0 z) (hρ1 z) (g (Y z)) (hρ z), hlab _ (hYU z).1,
      labelAt_ray z he0 he1 (Y z) rfl]
  refine ⟨e, he0, he1, B, h, ρ, ⟨hhinj, hhsurj⟩, hρ0, hhlab, fun z y hy => ?_, hrays⟩
  rw [show y = Y z from Subtype.ext hy]
  exact (hYU z).2.2

/-- The orientation condition passes from means with positive weights to the tuple. -/
theorem pos_of_local {U : Set Q.Space} {g : Q.Space → P.Space}
    (hor : ∀ (s t : Finset ℕ) (k : ℕ) (hs : s.card = k) (ht : t.card = k) (p : Fin k → Q.Space),
      Q.IsTop s → P.IsTop t → (∀ a, Q.support (p a).1 = s) →
      (∀ a, P.support (g (p a)).1 = t) →
      (∀ ω ∈ stdSimplex ℝ (Fin k), ∃ y ∈ U,
        y.1 = ∑ a, ω a • (p a).1 ∧ (g y).1 = ∑ a, ω a • (g (p a)).1) →
      frameDet s hs (fun a => (p a).1) ≠ 0 → frameDet t ht (fun a => (g (p a)).1) ≠ 0 →
      0 < ((Q.orient s : ℤ) : ℝ) * frameDet s hs (fun a => (p a).1) *
        (((P.orient t : ℤ) : ℝ) * frameDet t ht fun a => (g (p a)).1))
    {s t : Finset ℕ} {k : ℕ} (hs : s.card = k) (ht : t.card = k) (p : Fin k → Q.Space)
    (hsT : Q.IsTop s) (htT : P.IsTop t) (hps : ∀ a, Q.support (p a).1 ⊆ s)
    (hpt : ∀ a, P.support (g (p a)).1 ⊆ t)
    (haff : ∀ ω ∈ stdSimplex ℝ (Fin k), ∃ y ∈ U,
      y.1 = ∑ a, ω a • (p a).1 ∧ (g y).1 = ∑ a, ω a • (g (p a)).1)
    (h0 : frameDet s hs (fun a => (p a).1) ≠ 0) (h0' : frameDet t ht (fun a => (g (p a)).1) ≠ 0) :
    0 < ((Q.orient s : ℤ) : ℝ) * frameDet s hs (fun a => (p a).1) *
      (((P.orient t : ℤ) : ℝ) * frameDet t ht fun a => (g (p a)).1) := by
  classical
  obtain ⟨W, hW, hW1, hWdet⟩ := exists_averaging k
  choose p' hp'U hp' hgp' using fun i => haff (W i) ⟨fun j => (hW i j).le, hW1 i⟩
  have hd : frameDet s hs (fun i => (p' i).1) = W.det * frameDet s hs (fun i => (p i).1) := by
    simp only [hp']
    exact frameDet_sum_smul _ hs _ W
  have hd' : frameDet t ht (fun i => (g (p' i)).1) =
      W.det * frameDet t ht (fun i => (g (p i)).1) := by
    simp only [hgp']
    exact frameDet_sum_smul _ ht _ W
  have hpos := hor s t k hs ht p' hsT htT
    (fun i => support_eq_of_pos hps h0 (hW i) (hp' i))
    (fun i => support_eq_of_pos (p := fun i => g (p i)) hpt h0' (hW i) (hgp' i))
    (fun ω hω => by
      have hω' : (fun b => ∑ a, ω a * W a b) ∈ stdSimplex ℝ (Fin k) :=
        ⟨fun b => Finset.sum_nonneg fun a _ => mul_nonneg (hω.1 a) (hW a b).le,
          by rw [Finset.sum_comm]; simp [← Finset.mul_sum, hW1, hω.2]⟩
      obtain ⟨y, hyU, hy1, hy2⟩ := haff _ hω'
      refine ⟨y, hyU, ?_, ?_⟩
      · rw [hy1]
        simp only [hp', Finset.smul_sum, smul_smul, Finset.sum_smul]
        exact Finset.sum_comm
      · rw [hy2]
        simp only [hgp', Finset.smul_sum, smul_smul, Finset.sum_smul]
        exact Finset.sum_comm)
    (by rw [hd]; exact mul_ne_zero hWdet h0) (by rw [hd']; exact mul_ne_zero hWdet h0')
  rw [hd, hd'] at hpos
  refine pos_of_mul_pos_left (b := W.det * W.det) (lt_of_lt_of_eq hpos ?_) (mul_self_nonneg _)
  ring

/-- A piecewise linear homeomorphism near a vertex onto a neighbourhood of a vertex, keeping
labels and orientations, gives an isomorphism of the links.  On the simplices on whose cones it
keeps the weight of the vertex, it takes short rays to rays in the images; short rays to a point
of the link that is a stratum always go to rays to its image. -/
theorem exists_iso_link_of_local (pv : P.Space) (hpv : pv.1 = Pi.single v 1) (qw : Q.Space)
    (hqw : qw.1 = Pi.single w 1) {U : Set Q.Space} (hU : U ∈ 𝓝 qw) (g : Q.Space → P.Space)
    (hgw : g qw = pv) (hcont : ContinuousOn g U) (hinj : Set.InjOn g U)
    (hopen : 𝓝 pv ≤ Filter.map g (𝓝 qw)) (A : Finset ((ℕ → ℝ) →ᵃ[ℝ] (ℕ → ℝ)))
    (hA : ∀ y ∈ U, ∃ a ∈ A, (g y).1 = a y.1)
    (hlab : ∀ y ∈ U, P.labelAt (g y) = Q.labelAt y)
    (hor : ∀ (s t : Finset ℕ) (k : ℕ) (hs : s.card = k) (ht : t.card = k) (p : Fin k → Q.Space),
      Q.IsTop s → P.IsTop t → (∀ a, Q.support (p a).1 = s) →
      (∀ a, P.support (g (p a)).1 = t) →
      (∀ ω ∈ stdSimplex ℝ (Fin k), ∃ y ∈ U,
        y.1 = ∑ a, ω a • (p a).1 ∧ (g y).1 = ∑ a, ω a • (g (p a)).1) →
      frameDet s hs (fun a => (p a).1) ≠ 0 → frameDet t ht (fun a => (g (p a)).1) ≠ 0 →
      0 < ((Q.orient s : ℤ) : ℝ) * frameDet s hs (fun a => (p a).1) *
        (((P.orient t : ℤ) : ℝ) * frameDet t ht fun a => (g (p a)).1)) :
    ∃ (E : Iso (Q.link w) (P.link v)) (e : ℝ), 0 < e ∧ e < 1 ∧
      (∀ t : Finset ℕ, (∀ y ∈ U, Q.support y.1 ⊆ insert w t → (g y).1 v = y.1 w) →
        ∀ z : (Q.link w).Space, (Q.link w).support z.1 ⊆ t → ∀ r : ℝ, 0 < r → r ≤ e →
          ∀ y : Q.Space, y.1 = ray w r z.1 → y ∈ U ∧
            (g y).1 = ray v r (E.toHomeomorph z).1) ∧
      ∀ (z : (Q.link w).Space) (σ : Σ i, L i), (Q.link w).labelAt z = some σ →
        (σ.1 : ℕ) = c + 1 → ∃ ρ : ℝ, 0 < ρ ∧ ∀ r : ℝ, 0 < r → r ≤ e →
          ∀ y : Q.Space, y.1 = ray w r z.1 →
            (g y).1 = ray v (r * ρ) (E.toHomeomorph z).1 := by
  classical
  obtain ⟨e, he0, he1, B, h, ρ, hh, hρ0, hhlab, hB, hrays⟩ :=
    exists_radial pv hpv qw hqw hU g hgw hcont hinj hopen A hA hlab
  let Y : (Q.link w).Space → Q.Space := fun z => ⟨ray w e z.1, ray_mem_points z he0.le he1.le⟩
  have hgY : ∀ z, Y z ∈ U ∧ (g (Y z)).1 = ray v (ρ z) (h z).1 := fun z => by
    have := hrays z e he0 le_rfl (Y z) rfl
    rwa [div_self he0.ne', one_mul] at this
  have hYc : Continuous Y := (continuous_const.add
    (continuous_subtype_val.const_smul e)).subtype_mk _
  let lift : (ℕ → ℝ) →ᵃ[ℝ] (ℕ → ℝ) :=
    AffineMap.const ℝ (ℕ → ℝ) ((1 - e) • (Pi.single w 1 : ℕ → ℝ)) + e • AffineMap.id ℝ (ℕ → ℝ)
  have hqwU : qw ∈ U := mem_of_mem_nhds hU
  obtain ⟨R, gR, C, hC, hRlab, hgRmem, hpiece, htop⟩ := exists_linear_subdivision (Q.link w)
    (fun z => (g (Y z)).1)
    (continuous_subtype_val.comp (hcont.comp_continuous hYc fun z => (hgY z).1))
    P.vertexFinset (fun z k hk => (g (Y z)).2.2.1 k hk) (B.image fun a => a.comp lift) fun z => by
      obtain ⟨a, ha, hza⟩ := hB z (Y z) rfl
      exact ⟨_, Finset.mem_image_of_mem _ ha, hza⟩
  let hu : ℕ → ℕ → ℝ := fun i => if hi : gR i ∈ (Q.link w).points then (h ⟨_, hi⟩).1 else 0
  let rr : ℕ → ℝ := fun i => if hi : gR i ∈ (Q.link w).points then ρ ⟨_, hi⟩ else 1
  have hrr : ∀ i, 0 < rr i := fun i => by
    simp only [rr]
    split_ifs
    exacts [hρ0 _, one_pos]
  have hhu0 : ∀ i, hu i v = 0 := fun i => by
    simp only [hu]
    split_ifs
    exacts [apply_eq_zero_of_link _, rfl]
  have hvert : ∀ z : (Q.link w).Space, ∀ i, z.1 = gR i →
      (g (Y z)).1 = ray v (rr i) (hu i) := fun z i hz => by
    have hi : gR i ∈ (Q.link w).points := hz ▸ z.2
    rw [(hgY z).2, show z = ⟨_, hi⟩ from Subtype.ext hz]
    simp [rr, hu, hi]
  -- the reweighting that turns the projection into a map linear on simplices
  have hsupp_sum : ∀ x : R.Space, R.support x.1 ⊆ R.vertexFinset := fun x =>
    Finset.filter_subset _ _
  choose ψ S hS hψsupp hSeq hψ using exists_reweight R hrr
  have hψeval : ∀ x, evalAt R hu (ψ x) = (h (C x)).1 := fun x => by
    have hmain := hpiece _ x.2.2.2.1 x subset_rfl (fun i => ray v (rr i) (hu i))
      fun i _ z hz => hvert z i hz
    rw [(hgY _).2] at hmain
    have hSs : S x = ∑ i ∈ R.support x.1, x.1 i * rr i := by
      rw [hSeq, ← Finset.sum_subset (hsupp_sum x) fun i _ hi => by
        rw [eq_zero_of_support_subset x subset_rfl hi, zero_mul]]
    have hρS : ρ (C x) = S x := by
      have := congrFun hmain v
      rw [ray_self (apply_eq_zero_of_link _), Finset.sum_apply] at this
      simp only [Pi.smul_apply, smul_eq_mul, ray_self (hhu0 _), mul_sub, mul_one,
        Finset.sum_sub_distrib, sum_eq_one R x (hsupp_sum x) subset_rfl] at this
      linarith [hSs, sum_eq_one R x (s := R.support x.1) (hsupp_sum x) subset_rfl]
    funext k
    rw [evalAt_eq_sum R hu (ψ x) (hsupp_sum x) (hψsupp x).le, Finset.sum_apply]
    rcases eq_or_ne k v with rfl | hk
    · rw [apply_eq_zero_of_link]
      exact Finset.sum_eq_zero fun i _ => by simp [hhu0]
    · have := congrFun hmain k
      rw [ray_of_ne hk, Finset.sum_apply, hρS] at this
      refine mul_left_cancel₀ (hS x).ne' (Eq.trans ?_ this.symm)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Pi.smul_apply, smul_eq_mul, ray_of_ne hk, hψ]
      field_simp [(hS x).ne']
  have hψsurj : Function.Surjective ψ := fun y => by
    obtain ⟨x, T, hT, -, hTeq, hx⟩ := exists_reweight R (r := fun i => (rr i)⁻¹)
      (fun i => inv_pos.2 (hrr i)) y
    refine ⟨x, Subtype.ext (funext fun i => ?_)⟩
    have hSx : S x = T⁻¹ := by
      rw [hSeq, Finset.sum_congr rfl fun j _ => show x.1 j * rr j = y.1 j / T by
        rw [hx]; field_simp [(hrr j).ne'], ← Finset.sum_div, y.2.2.2.2, one_div]
    rw [hψ, hSx, hx]
    field_simp [(hrr i).ne', hT.ne']
  have hinjP : Function.Injective (evalAt R hu) := fun y y' hyy => by
    obtain ⟨x, rfl⟩ := hψsurj y
    obtain ⟨x', rfl⟩ := hψsurj y'
    rw [hψeval, hψeval] at hyy
    rw [C.injective (hh.1 (Subtype.ext hyy))]
  have hinjQ : Function.Injective (evalAt R gR) := fun x y hxy =>
    C.injective (Subtype.ext (by rw [hC, hC, hxy]))
  let std : ℕ → ℕ → ℝ := fun k => Pi.single k 1
  have hstd : ∀ {S : StratifiedComplex L (c + 1)}, Function.Injective (evalAt S std) :=
    fun {S} x y hxy => Subtype.ext ((evalAt_single x).symm.trans (hxy.trans (evalAt_single y)))
  let E₁ : Iso R (Q.link w) := isoOfEmbeddings R (Q.link w) gR std hinjQ hstd
    (Subset.antisymm
      (range_subset_iff.2 fun x => ⟨C x, by rw [evalAt_single, hC]⟩)
      (range_subset_iff.2 fun z => ⟨C.symm z, by rw [evalAt_single, ← hC, C.apply_symm_apply]⟩))
    (fun x z hxz => by
      rw [evalAt_single] at hxz
      rw [show z = C x from Subtype.ext (hxz.symm.trans (hC x).symm), hRlab])
    (fun s t k hs ht M hsT htT hM _ hMs => by
      obtain ⟨V, hV, -, -, hVne, hsgn⟩ := htop s k hs hsT
      obtain ⟨hsupp, hdet⟩ := of_single_eq_sum ht hM hMs
      obtain rfl : V = t := Finset.eq_of_subset_of_card_le (fun l hl => by
        by_contra hlt
        obtain ⟨j, hj⟩ := hVne l hl
        exact hj (hsupp j l hlt)) (by omega)
      have hd : 0 < M.det * M.det := mul_self_pos.2 hM
      have hne := mul_pos hsgn hd
      calc (0 : ℝ) < _ := hne
        _ = ((R.orient s : ℤ) : ℝ) * (((Q.link w).orient V : ℤ) : ℝ) * M.det *
            (M.det * frameDet V ht fun j => gR (s.orderEmbOfFin hs j)) := by ring
        _ = _ := by rw [hdet, mul_one])
  let E₂ : Iso R (P.link v) := isoOfEmbeddings R (P.link v) hu std hinjP hstd
    (Subset.antisymm
      (range_subset_iff.2 fun y => by
        obtain ⟨x, rfl⟩ := hψsurj y
        exact ⟨h (C x), by rw [evalAt_single, hψeval]⟩)
      (range_subset_iff.2 fun z' => by
        obtain ⟨z, rfl⟩ := hh.2 z'
        exact ⟨ψ (C.symm z), by rw [evalAt_single, hψeval, C.apply_symm_apply]⟩))
    (fun y z' hyz => by
      obtain ⟨x, rfl⟩ := hψsurj y
      rw [evalAt_single, hψeval] at hyz
      obtain rfl : z' = h (C x) := Subtype.ext hyz.symm
      rw [hhlab, hRlab, labelAt, labelAt, hψsupp])
    (fun s t k hs ht M hsT htT hM _ hMs => by
      obtain ⟨V, hV, hVT, hV0, -, hsgn⟩ := htop s k hs hsT
      obtain ⟨hsupp, hdet⟩ := of_single_eq_sum ht hM hMs
      have hsf := hsT.mem_faces
      set σ := s.orderEmbOfFin hs
      let zq : Fin k → (Q.link w).Space := fun j =>
        ⟨gR (σ j), hgRmem _ (mem_vertices_of_mem hsf (Finset.orderEmbOfFin_mem s hs j))⟩
      have hgzq : ∀ j, (g (Y (zq j))).1 = ray v (rr (σ j)) (hu (σ j)) := fun j => hvert _ _ rfl
      have hwV : w ∉ V := (mem_faces_link.1 hVT.mem_faces).1
      have hvt : v ∉ t := (mem_faces_link.1 htT.mem_faces).1
      have hcV : (insert w V).card = k + 1 := by rw [Finset.card_insert_of_notMem hwV, hV]
      have hct : (insert v t).card = k + 1 := by rw [Finset.card_insert_of_notMem hvt, ht]
      let p : Fin (k + 1) → Q.Space := Fin.cons qw fun j => Y (zq j)
      have hp : (fun i => (p i).1) =
          Fin.cons (Pi.single w 1) fun j => ray w e (gR (σ j)) := by
        funext i
        refine Fin.cases ?_ (fun j => ?_) i
        · simpa [p] using hqw
        · simp [p, Y, zq]
      have hgp : (fun i => (g (p i)).1) =
          Fin.cons (Pi.single v 1) fun j => ray v (rr (σ j)) (hu (σ j)) := by
        funext i
        refine Fin.cases ?_ (fun j => ?_) i
        · simp [p, hgw, hpv]
        · simp [p, hgzq]
      have hdQ : frameDet (insert w V) hcV (fun i => (p i).1) =
          (((shuffleSign V {w} : ℤˣ) : ℤ) : ℝ) * (-1) ^ k * (∏ _j : Fin k, e) *
            frameDet V hV (fun j => gR (σ j)) := by
        rw [hp]
        exact frameDet_ray hV hwV hcV (fun _ => e) _
      have hdP : frameDet (insert v t) hct (fun i => (g (p i)).1) =
          (((shuffleSign t {v} : ℤˣ) : ℤ) : ℝ) * (-1) ^ k * (∏ j, rr (σ j)) *
            frameDet t ht (fun j => hu (σ j)) := by
        rw [hgp]
        exact frameDet_ray ht hvt hct (fun j => rr (σ j)) _
      have hQne : frameDet V hV (fun j => gR (σ j)) ≠ 0 := fun h0 => by
        rw [h0, mul_zero] at hsgn; exact lt_irrefl _ hsgn
      have hPne : frameDet t ht (fun j => hu (σ j)) ≠ 0 := fun h0 => by
        rw [h0, mul_zero] at hdet; exact zero_ne_one hdet
      have hu1 : ∀ a : ℤˣ, ((a : ℤ) : ℝ) ≠ 0 := fun a => Int.cast_ne_zero.2 (Units.ne_zero _)
      have hpQ : ∀ i, Q.support (p i).1 ⊆ insert w V := fun i l hl => by
        have hne := (mem_support.1 hl).2
        rw [congrFun hp i] at hne
        by_contra hlV
        obtain ⟨hlw, hlV⟩ := not_or.1 (mt Finset.mem_insert.2 hlV)
        refine hne ?_
        refine Fin.cases ?_ (fun j => ?_) i
        · simp [hlw]
        · simp [ray_of_ne hlw, hV0 j l hlV]
      have hpP : ∀ i, P.support (g (p i)).1 ⊆ insert v t := fun i l hl => by
        have hne := (mem_support.1 hl).2
        rw [congrFun hgp i] at hne
        by_contra hlV
        obtain ⟨hlw, hlV⟩ := not_or.1 (mt Finset.mem_insert.2 hlV)
        refine hne ?_
        refine Fin.cases ?_ (fun j => ?_) i
        · simp [hlw]
        · simp [ray_of_ne hlw, hsupp j l hlV]
      -- the map is affine on the hull of the tuple
      have haff : ∀ ω ∈ stdSimplex ℝ (Fin (k + 1)), ∃ y ∈ U,
          y.1 = ∑ i, ω i • (p i).1 ∧ (g y).1 = ∑ i, ω i • (g (p i)).1 := by
        intro ω hω
        have h1 : ω 0 + ∑ j : Fin k, ω j.succ = 1 := by rw [← Fin.sum_univ_succ]; exact hω.2
        have hW0 : 0 ≤ ∑ j : Fin k, ω j.succ := Finset.sum_nonneg fun j _ => hω.1 _
        rcases hW0.eq_or_lt with hW | hW
        · have hzero := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hω.1 _).1 hW.symm
          refine ⟨qw, hqwU, ?_, ?_⟩ <;>
            rw [Fin.sum_univ_succ, Finset.sum_eq_zero (s := Finset.univ) fun j hj => by
              rw [hzero j hj, zero_smul], add_zero, show ω 0 = 1 by linarith, one_smul] <;> rfl
        set W := ∑ j : Fin k, ω j.succ
        let x : ℕ → ℝ := fun i => ∑ j : Fin k, if σ j = i then ω j.succ / W else 0
        have hxσ : ∀ j, x (σ j) = ω j.succ / W := fun j => by
          simp [x, σ.injective.eq_iff]
        have hx : x ∈ R.points := by
          refine mem_points_of_mem_faces hsf (fun i => Finset.sum_nonneg fun j _ => ?_)
            (fun i hi => Finset.sum_eq_zero fun j _ => if_neg fun hji =>
              hi (by rw [← hji]; exact Finset.orderEmbOfFin_mem s hs j)) ?_
          · split_ifs
            exacts [div_nonneg (hω.1 _) hW0, le_rfl]
          · conv_lhs => rw [← Finset.map_orderEmbOfFin_univ s hs, Finset.sum_map]
            show ∑ j, x (σ j) = 1
            rw [Finset.sum_congr rfl fun j _ => hxσ j, ← Finset.sum_div, div_self hW.ne']
        have hxs : R.support x ⊆ s := fun i hi => by_contra fun his => (mem_support.1 hi).2
          (Finset.sum_eq_zero fun j _ => if_neg fun hji =>
            his (by rw [← hji]; exact Finset.orderEmbOfFin_mem s hs j))
        have hre : W * e ≤ e := mul_le_of_le_one_left he0.le (by linarith [hω.1 0])
        obtain ⟨hyU, hgy⟩ := hrays (C ⟨x, hx⟩) (W * e) (mul_pos hW he0) hre
          ⟨_, ray_mem_points _ (mul_pos hW he0).le (hre.trans he1.le)⟩ rfl
        have hωW : ∑ j : Fin k, ω j.succ / W = 1 := by
          rw [← Finset.sum_div, div_self hW.ne']
        refine ⟨_, hyU, ?_, ?_⟩
        · show ray w (W * e) (C ⟨x, hx⟩).1 = _
          have hz : (C ⟨x, hx⟩).1 = ∑ j, (ω j.succ / W) • gR (σ j) := by
            rw [hC, evalAt_eq_sum R gR _ (subset_vertexFinset hsf) hxs]
            conv_lhs => rw [← Finset.map_orderEmbOfFin_univ s hs, Finset.sum_map]
            exact Finset.sum_congr rfl fun j _ => by
              show x (σ j) • gR (σ j) = _
              rw [hxσ]
          rw [Fin.sum_univ_succ, ← ray_comp, hz, ray_sum hωW, Finset.smul_sum]
          simp only [p, Fin.cons_zero, Fin.cons_succ, hqw, Y, zq, smul_smul,
            mul_div_cancel₀ _ hW.ne', show ω 0 = 1 - W by linarith]
        · rw [hgy, mul_div_cancel_right₀ W he0.ne', ← ray_comp v (ρ _) W, ← (hgY _).2,
            hpiece s hsf ⟨x, hx⟩ hxs (fun i => ray v (rr i) (hu i)) fun i _ z hz => hvert z i hz]
          conv_lhs => rw [← Finset.map_orderEmbOfFin_univ s hs, Finset.sum_map]
          rw [Fin.sum_univ_succ, show ω 0 = 1 - W by linarith]
          simp only [p, Fin.cons_zero, Fin.cons_succ, hgw, hpv, hgzq, ray,
            RelEmbedding.coe_toEmbedding]
          congr 1
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [smul_smul, hxσ, mul_div_cancel₀ _ hW.ne']
      have hdQne : frameDet (insert w V) hcV (fun i => (p i).1) ≠ 0 := by
        rw [hdQ]
        exact mul_ne_zero (mul_ne_zero (mul_ne_zero (hu1 _) (pow_ne_zero _ (by norm_num)))
          (Finset.prod_ne_zero_iff.2 fun _ _ => he0.ne')) hQne
      have hdPne : frameDet (insert v t) hct (fun i => (g (p i)).1) ≠ 0 := by
        rw [hdP]
        exact mul_ne_zero (mul_ne_zero (mul_ne_zero (hu1 _) (pow_ne_zero _ (by norm_num)))
          (Finset.prod_ne_zero_iff.2 fun j _ => (hrr _).ne')) hPne
      have hpos := pos_of_local hor hcV hct p ((isTop_link hVT.mem_faces).1 hVT)
        ((isTop_link htT.mem_faces).1 htT) hpQ hpP haff hdQne hdPne
      rw [hdQ, hdP] at hpos
      have hpow : ((-1 : ℝ) ^ k) * (-1) ^ k = 1 := by rw [← mul_pow]; norm_num
      have hsq : ∀ a : ℤˣ, ((a : ℤ) : ℝ) * ((a : ℤ) : ℝ) = 1 := fun a => by
        rcases Int.units_eq_one_or a with rfl | rfl <;> norm_num
      rw [orient_link hVT] at hsgn
      rw [orient_link htT]
      push_cast at hsgn ⊢
      set dP := frameDet t ht fun j => hu (σ j) with hdPdef
      set dQ := frameDet V hV fun j => gR (σ j) with hdQdef
      have hpos' : 0 < ((R.orient s : ℤ) : ℝ) *
          ((((P.orient (insert v t) : ℤˣ) : ℤ) : ℝ) * (((shuffleSign t {v} : ℤˣ) : ℤ) : ℝ)) *
          dP := by
        have hpr : 0 < ((∏ _j : Fin k, e) * ∏ j, rr (σ j)) * (dQ * dQ) :=
          mul_pos (mul_pos (Finset.prod_pos fun _ _ => he0)
            (Finset.prod_pos fun j _ => hrr _)) (mul_self_pos.2 hQne)
        refine pos_of_mul_pos_left (lt_of_lt_of_eq (mul_pos hsgn hpos) ?_) hpr.le
        linear_combination (((R.orient s : ℤ) : ℝ) *
          ((((P.orient (insert v t) : ℤˣ) : ℤ) : ℝ) * (((shuffleSign t {v} : ℤˣ) : ℤ) : ℝ)) * dP *
          ((∏ _j : Fin k, e) * ∏ j, rr (σ j)) * (dQ * dQ)) *
          ((((Q.orient (insert w V) : ℤˣ) : ℤ) : ℝ) ^ 2 *
            (((shuffleSign V {w} : ℤˣ) : ℤ) : ℝ) ^ 2) * hpow +
          (((R.orient s : ℤ) : ℝ) *
          ((((P.orient (insert v t) : ℤˣ) : ℤ) : ℝ) * (((shuffleSign t {v} : ℤˣ) : ℤ) : ℝ)) * dP *
          ((∏ _j : Fin k, e) * ∏ j, rr (σ j)) * (dQ * dQ)) *
          ((((Q.orient (insert w V) : ℤˣ) : ℤ) : ℝ) ^ 2 * hsq (shuffleSign V {w}) +
            hsq (Q.orient (insert w V)))
      have hd2 : 0 < M.det * M.det := mul_self_pos.2 hM
      refine lt_of_lt_of_eq (mul_pos hpos' hd2) ?_
      linear_combination (((R.orient s : ℤ) : ℝ) *
        ((((P.orient (insert v t) : ℤˣ) : ℤ) : ℝ) * (((shuffleSign t {v} : ℤˣ) : ℤ) : ℝ)) *
        M.det) * hdet)
  refine ⟨E₁.symm.trans E₂, e, he0, he1, fun t ht z hzt r hr hre y hy => ?_, fun z σ hσ hσc => ?_⟩
  rotate_left
  · obtain ⟨x, rfl⟩ := C.surjective z
    have hxσ : R.label (R.support x.1) = some σ := (hRlab x).symm.trans hσ
    obtain ⟨i, hi⟩ := card_eq_one.1 (by
      have := R.card_le hxσ
      have := (nonempty_of_mem_faces x.2.2.2.1).card_pos
      omega : (R.support x.1).card = 1)
    have hψx : ψ x = x := by
      refine Subtype.ext (funext fun j => ?_)
      rw [hψ, hSeq, Finset.sum_eq_single i (fun j _ hj => by
          rw [eq_zero_of_support_subset x hi.le (by simpa using hj), zero_mul])
        (fun h => absurd (subset_vertexFinset x.2.2.2.1 (hi ▸ mem_singleton_self i)) h)]
      have hxi : x.1 i = 1 := by
        simpa using sum_eq_one R x (hi ▸ subset_vertexFinset x.2.2.2.1) hi.le
      rcases eq_or_ne j i with rfl | hj
      · rw [hxi]; simp [(hrr j).ne']
      · rw [eq_zero_of_support_subset x hi.le (by simpa using hj)]; simp
    have h1 : E₁.toHomeomorph x = C x := Subtype.ext (by
      rw [← evalAt_single (E₁.toHomeomorph x), hC]
      exact evalAt_isoOfEmbeddings R (Q.link w) gR std hinjQ hstd _ _ _ x)
    have h2 : E₂.toHomeomorph x = h (C x) := Subtype.ext (by
      rw [← evalAt_single (E₂.toHomeomorph _), ← hψeval, hψx]
      exact evalAt_isoOfEmbeddings R (P.link v) hu std hinjP hstd _ _ _ x)
    refine ⟨ρ (C x) / e, div_pos (hρ0 _) he0, fun r hr hre y hy => ?_⟩
    rw [(hrays _ r hr hre y hy).2, show r * (ρ (C x) / e) = r / e * ρ (C x) by ring]
    show ray v _ (h (C x)).1 =
      ray v _ (E₂.toHomeomorph (E₁.toHomeomorph.symm (C x))).1
    rw [← h1, Homeomorph.symm_apply_apply, h2, h1]
  obtain ⟨hyU, hgy⟩ := hrays z r hr hre y hy
  refine ⟨hyU, ?_⟩
  have hρe : ∀ z' : (Q.link w).Space, (Q.link w).support z'.1 ⊆ t → ρ z' = e := fun z' hz' => by
    have := ht (Y z') (hgY z').1 (by
      rw [support_ray z' he0 he1]
      exact Finset.insert_subset_insert w hz')
    rw [(hgY _).2, ray_self (apply_eq_zero_of_link _)] at this
    change 1 - ρ z' = ray w e z'.1 w at this
    rw [ray_self (apply_eq_zero_of_link _)] at this
    linarith
  rw [hgy, hρe z hzt, div_mul_cancel₀ r he0.ne']
  obtain ⟨x, rfl⟩ := C.surjective z
  have hri : ∀ i, x.1 i * rr i = x.1 i * e := fun i => by
    rcases eq_or_ne (x.1 i) 0 with h0 | h0
    · simp [h0]
    have hi : i ∈ R.vertices :=
      mem_vertices_of_mem x.2.2.2.1 ((ne_zero_iff_mem_support x i).1 h0)
    have hle : (Q.link w).support (gR i) ⊆ t := fun l hl => hzt (mem_support.2
      ⟨(mem_support.1 hl).1, fun hz => (mem_support.1 hl).2 ?_⟩)
    · simp only [rr, dif_pos (hgRmem i hi)]
      rw [hρe ⟨_, hgRmem i hi⟩ hle]
    · rw [hC, evalAt, Finset.sum_apply, Finset.sum_eq_zero_iff_of_nonneg] at hz
      · exact (mul_eq_zero.1 (hz i (mem_vertexFinset.2 hi))).resolve_left h0
      · exact fun j hj => mul_nonneg (x.2.1 j) ((hgRmem j (mem_vertexFinset.1 hj)).1 l)
  have hψx : ψ x = x := by
    refine Subtype.ext (funext fun i => ?_)
    rw [hψ, hSeq, Finset.sum_congr rfl fun j _ => hri j, hri, ← Finset.sum_mul, x.2.2.2.2, one_mul,
      mul_div_cancel_right₀ _ he0.ne']
  have h1 : E₁.toHomeomorph x = C x := Subtype.ext (by
    rw [← evalAt_single (E₁.toHomeomorph x), hC]
    exact evalAt_isoOfEmbeddings R (Q.link w) gR std hinjQ hstd _ _ _ x)
  have h2 : E₂.toHomeomorph x = h (C x) := Subtype.ext (by
    rw [← evalAt_single (E₂.toHomeomorph _), ← hψeval, hψx]
    exact evalAt_isoOfEmbeddings R (P.link v) hu std hinjP hstd _ _ _ x)
  show ray v r (h (C x)).1 = ray v r (E₂.toHomeomorph (E₁.toHomeomorph.symm (C x))).1
  rw [← h1, Homeomorph.symm_apply_apply, h2, h1]

end DefectTQFT.StratifiedComplex

end
