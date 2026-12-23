/-
A homomorphism on the fundamental group of the exterior of a plat from its colours.
-/
import Canon.Lemmas.Braid.PlatExterior.Connected
import Canon.Lemmas.Braid.PlatExterior.LevelColours
import Canon.Lemmas.Braid.PlatExistence

/-!
# The homomorphism of coloured plats

The colours of the bottom give a homomorphism on the part of the exterior below the level `1 / 2`,
those of the top one on the part above `-1 / 2`, and they agree on the loops of the levels between,
as the word carries the colours of the bottom to those of the top.  So they glue; the loops of
the bottom face take the lift of the colours of the free bottom ends as values, those of the top
face the lift of the colours of the free top ends.

## Main results

* `Braid.PlatExterior.exists_monoidHom_carrier`: the homomorphism.
-/

noncomputable section

open Set MulOpposite unitInterval

namespace Braid

namespace PlatExterior

open Straighten

variable {m r : ℕ}

/-- The map of a word fixes the points of imaginary part at most `-1`. -/
theorem twistHomeo_eq_self {n : ℕ} (w : List (Fin (n - 1) × Bool)) {p : ℂ} (hp : p.im ≤ -1) :
    twistHomeo w p = p := by
  induction w using List.reverseRecOn with
  | nil => rfl
  | append_singleton w a ih =>
    rw [twistHomeo_concat, letterMap_one_of_le a ?_, ih]
    refine le_trans ?_ (Complex.abs_im_le_norm _)
    simp only [Complex.sub_im, centre_im, sub_zero]
    rw [abs_of_nonpos (by linarith)]
    linarith

/-- The points of the box with imaginary part at most `-1` lie in every exterior. -/
theorem mem_carrier_of_im_le (w : List (Fin (m + 2 * r - 1) × Bool)) {p : ℂ} {z : ℝ}
    (hp : p ∈ box (m + 2 * r)) (hz : z ∈ Icc (-2 : ℝ) 2) (h : p.im ≤ -1) :
    (p, z) ∈ carrier m r w := by
  have hs := mem_straight_of_abs_im hp hz (le_abs.2 (Or.inr (by linarith)))
  refine ⟨fun _ => hs, fun _ => ?_⟩
  rwa [show (twistHomeo w).symm p = p from
    (twistHomeo w).symm_apply_eq.2 (twistHomeo_eq_self w h).symm]

/-- Two paths of the exterior that keep the imaginary part at most `-1` are homotopic. -/
theorem homotopic_of_im_le (w : List (Fin (m + 2 * r - 1) × Bool)) {a b : carrier m r w}
    (p q : Path a b) (hp : ∀ t, (p t).1.1.im ≤ -1) (hq : ∀ t, (q t).1.1.im ≤ -1) :
    p.Homotopic q := by
  have hbox : ∀ x : carrier m r w, x.1.1 ∈ box (m + 2 * r) ∧ x.1.2 ∈ Icc (-2 : ℝ) 2 := by
    intro x
    rcases le_or_gt x.1.2 0 with h | h
    · exact ⟨(x.2.1 h).1, (x.2.1 h).2.1⟩
    · refine ⟨?_, (x.2.2 h).2.1⟩
      have := (twistHomeo_mem_box_iff w _).2 (x.2.2 h).1
      rwa [Homeomorph.apply_symm_apply] at this
  have hconv : Convex ℝ {x : ℂ × ℝ | x.1 ∈ box (m + 2 * r) ∧ x.2 ∈ Icc (-2 : ℝ) 2 ∧
      x.1.im ≤ -1} := by
    rintro x ⟨⟨hx1, hx2⟩, hx3, hx4⟩ y ⟨⟨hy1, hy2⟩, hy3, hy4⟩ s t hs ht hst
    refine ⟨⟨?_, ?_⟩, convex_Icc _ _ hx3 hy3 hs ht hst, ?_⟩
    · simpa using convex_Icc _ _ hx1 hy1 hs ht hst
    · simpa using convex_Icc _ _ hx2 hy2 hs ht hst
    · have := convex_Iic (-1 : ℝ) hx4 hy4 hs ht hst
      simpa using this
  have hmem : ∀ z : I × I, (1 - (z.1 : ℝ)) • (p z.2).1 + (z.1 : ℝ) • (q z.2).1 ∈
      carrier m r w := fun z => by
    have h := hconv ⟨(hbox (p z.2)).1, (hbox (p z.2)).2, hp _⟩
      ⟨(hbox (q z.2)).1, (hbox (q z.2)).2, hq _⟩ (sub_nonneg.2 z.1.2.2) z.1.2.1
      (sub_add_cancel _ _)
    exact mem_carrier_of_im_le w h.1 h.2.1 h.2.2
  refine ⟨{ toFun := fun z => ⟨_, hmem z⟩, continuous_toFun := ?_, map_zero_left := ?_,
            map_one_left := ?_, prop' := ?_ }⟩
  · exact Continuous.subtype_mk (by fun_prop) _
  · intro t
    simp
  · intro t
    simp
  · intro s x hx
    rcases hx with rfl | rfl <;> simp [← add_smul]

variable {N : Type*} [Group N]

/-- A loop near the level `0` has the value of its projection to that level. -/
theorem cocycle_eq_level {Ψ : ∀ a b : ℂ × ℝ, Path a b → Nᵐᵒᵖ}
    (hΨ : VanKampen.IsCocycleOn (straight m r) Ψ) {a b : ℂ} {a' b' : ℂ × ℝ} (ha : a' = (a, 0))
    (hb : b' = (b, 0)) (γ : Path a' b') (hγ : ∀ t, (γ t) ∈ straight m r ∧ |(γ t).2| ≤ 1)
    (ℓ : Path a b) (hℓ : ∀ t, ℓ t = (γ t).1) :
    Ψ _ _ γ = Ψ _ _ (ℓ.map (levelMap 0).continuous) := by
  subst ha hb
  have hmem : ∀ z : I × I, ((γ z.2).1, (1 - (z.1 : ℝ)) * (γ z.2).2) ∈ straight m r := fun z => by
    obtain ⟨h1, h2⟩ := hγ z.2
    have h3 : |(1 - (z.1 : ℝ)) * (γ z.2).2| ≤ 1 := by
      rw [abs_mul, abs_of_nonneg (sub_nonneg.2 z.1.2.2)]
      exact mul_le_one₀ (by linarith [z.1.2.1]) (abs_nonneg _) h2
    exact (straight_iff_slice (q := ((γ z.2).1, _)) h3).2 ((straight_iff_slice h2).1 h1)
  refine hΨ.2 _ _ (fun t => (hγ t).1) (fun t => ?_) ⟨{
    toFun := fun z => ⟨_, hmem z⟩
    continuous_toFun := Continuous.subtype_mk (by fun_prop) _
    map_zero_left := fun t => Subtype.ext (by simp)
    map_one_left := fun t => Subtype.ext (by
      show ((γ t).1, (1 - ((1 : I) : ℝ)) * (γ t).2) = (ℓ t, (0 : ℝ))
      simp [hℓ t])
    prop' := fun s x hx => ?_ }⟩
  · show (ℓ t, (0 : ℝ)) ∈ straight m r
    have := hmem (1, t)
    simpa [hℓ t] using this
  · rcases hx with rfl | rfl <;> exact Subtype.ext (by simp)

/-- A cocycle that is trivial on the paths of the set without half planes is trivial on the paths
of negative imaginary part. -/
theorem cocycle_eq_one_of_im_neg {c : ℕ → N} {Ψ : ∀ a b : ℂ × ℝ, Path a b → Nᵐᵒᵖ}
    (hΨs : ∀ s {a b : ℂ × ℝ} (p : Path a b), (∀ t, p t ∈ sheetSet m r s) →
      Ψ _ _ p = (sheetColour m r c s a)⁻¹ * sheetColour m r c s b)
    {a b : ℂ × ℝ} (p : Path a b) (hp : ∀ t, (p t).1.im < 0) : Ψ _ _ p = 1 := by
  rw [hΨs none p fun t => ⟨fun k h => not_le.2 (hp t) h.2, fun i h => not_le.2 (hp t) h.2⟩]
  simp [sheetColour]

/-- The value of a cocycle on a loop conjugated by a path on which it is trivial. -/
theorem cocycle_conj_eq {s : Set (ℂ × ℝ)} {Ψ : ∀ a b : ℂ × ℝ, Path a b → Nᵐᵒᵖ}
    (hΨ : VanKampen.IsCocycleOn s Ψ) {a b : ℂ × ℝ} (γ : Path a b) (l : Path b b)
    (hγ : ∀ t, γ t ∈ s) (hl : ∀ t, l t ∈ s) (h1 : Ψ _ _ γ = 1) (h1' : Ψ _ _ γ.symm = 1) :
    Ψ _ _ ((γ.trans l).trans γ.symm) = Ψ _ _ l := by
  rw [hΨ.1 _ _ (Path.trans_mem hγ hl) fun t => hγ _, hΨ.1 _ _ hγ hl, h1, h1', one_mul, mul_one]

/-- **The homomorphism of a coloured plat.**  The loops of the bottom face go to the lift of the
colours of the free bottom ends, and those of the top face, joined to the base point in the
imaginary part at most `-1`, to the lift of the colours of the free top ends. -/
theorem exists_monoidHom_carrier (hm : 1 ≤ m) (w : List (Fin (m + 2 * r - 1) × Bool))
    {x u b c : ℕ → N} (h : IsPlat m r x u (w.map fun a => (a.1.val, a.2)) b c)
    {P : ∀ a b : ℂ, Path a b → (FreeGroup (Fin m))ᵐᵒᵖ}
    (hM : ∀ {a b d : ℂ} (p : Path a b) (q : Path b d), (∀ t, p t ∈ page m) →
      (∀ t, q t ∈ page m) → P _ _ (p.trans q) = P _ _ p * P _ _ q)
    (hH : ∀ {a b : ℂ} (p q : Path a b) (hp : ∀ t, p t ∈ page m) (hq : ∀ t, q t ∈ page m),
      (p.subtypeMk hp).Homotopic (q.subtypeMk hq) → P _ _ p = P _ _ q)
    (hC : ∀ {a b : ℂ} (p : Path a b), (∀ t, p t ∈ pageCut m) → P _ _ p = 1)
    (hS : ∀ (k : Fin m) {a b : ℂ} (p : Path a b), (∀ t, p t ∈ sheet m k) →
      P _ _ p = op (side k b * (side k a)⁻¹))
    {X₀ : carrier m r w} (hX₀ : X₀.1 = endMap m r (-2) (base m)) :
    ∃ ψ : FundamentalGroup (carrier m r w) X₀ →* N,
      (∀ (l : Path (base m) (base m)), (∀ t, l t ∈ slice m) → ∀ β : Path X₀ X₀,
        (∀ t, (β t).1 = endMap m r (-2) (l t)) →
        ψ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk β)) =
          FreeGroup.lift (fun k : Fin m => x k) (P _ _ l).unop) ∧
      ∀ (l : Path (base m) (base m)), (∀ t, l t ∈ slice m) → ∀ (X₂ : carrier m r w)
        (v : Path X₀ X₂) (τ : Path X₂ X₂), (∀ t, (v t).1.1.im ≤ -1) →
        (∀ t, (τ t).1 = (twistHomeo w (endMap m r 2 (l t)).1, 2)) →
        ψ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk ((v.trans τ).trans v.symm))) =
          FreeGroup.lift (fun k : Fin m => u k) (P _ _ l).unop := by
  classical
  obtain ⟨Ψb, hΨb, hΨbs⟩ := exists_colourCocycle m r b
  obtain ⟨Ψc, hΨc, hΨcs⟩ := exists_colourCocycle m r c
  obtain ⟨πM, PM, hMM, hMH, hMC, hMS, hML, hMA⟩ := exists_page_cocycle_artin (m + 2 * r)
  have hM1 : 1 ≤ m + 2 * r := le_add_right hm
  have hM1' : (1 : ℝ) ≤ ((m + 2 * r : ℕ) : ℝ) := by exact_mod_cast hM1
  have hpair : ∀ d : ℕ → N, (∀ p < m + 2 * r, m ≤ p → d (pairPartner m p) = (d p)⁻¹) →
      ∀ i : Fin r, d (m + 2 * i.val + 1) = (d (m + 2 * i.val))⁻¹ := fun d hd i => by
    have := hd (m + 2 * i.val) (by omega) (Nat.le_add_right _ _)
    rwa [show pairPartner m (m + 2 * i.val) = m + 2 * i.val + 1 by simp [pairPartner]] at this
  let X := carrier m r w
  let x₀ : X := ⟨(base (m + 2 * r), 0),
    (mem_carrier_iff_straight w (q := (base (m + 2 * r), 0)) (by norm_num)).2
      ((straight_iff_slice (by norm_num)).2 (base_mem_slice hM1))⟩
  let U : Set X := {q | -(1 / 2) < q.1.2}
  let V : Set X := {q | q.1.2 < 1 / 2}
  have hU : IsOpen U := isOpen_lt continuous_const (by fun_prop)
  have hV : IsOpen V := isOpen_lt (by fun_prop) continuous_const
  have hUV : U ∪ V = univ := eq_univ_of_forall fun q => by
    simp only [U, V, mem_union, mem_ofPred_eq]
    rcases le_or_gt q.1.2 0 with h | h
    · exact Or.inr (by linarith)
    · exact Or.inl (by linarith)
  have hZ : ∀ q : X, q.1.2 ∈ Icc (-2 : ℝ) 2 := fun q => by
    rcases le_or_gt q.1.2 0 with h | h
    exacts [(q.2.1 h).2.1, (q.2.2 h).2.1]
  have hpc : ∀ J : Set ℝ, Convex ℝ J → J.Nonempty → J ⊆ Icc (-2) 2 →
      (J ⊆ Iio 1 ∨ J ⊆ Ioi (-1)) → IsPathConnected (X := X) {q | q.1.2 ∈ J} := by
    intro J hJ hne hsub hor
    rw [Topology.IsInducing.subtypeVal.isPathConnected_iff]
    convert isPathConnected_carrier_inter hM1 w hJ hne hsub hor using 1
    ext q
    exact ⟨fun ⟨y, hy, e⟩ => e ▸ ⟨y.2, hy⟩, fun hq => ⟨⟨q, hq.1⟩, hq.2, rfl⟩⟩
  have hUc : IsPathConnected U := by
    convert hpc (Ioc (-(1 / 2)) 2) (convex_Ioc _ _) ⟨0, by norm_num⟩
      (fun z hz => ⟨by linarith [hz.1], hz.2⟩)
      (Or.inr fun z hz => show (-1 : ℝ) < z by linarith [hz.1]) using 1
    ext q
    exact ⟨fun hq => ⟨hq, (hZ q).2⟩, fun hq => hq.1⟩
  have hVc : IsPathConnected V := by
    convert hpc (Ico (-2) (1 / 2)) (convex_Ico _ _) ⟨0, by norm_num⟩
      (fun z hz => ⟨hz.1, by linarith [hz.2]⟩)
      (Or.inl fun z hz => show z < 1 by linarith [hz.2]) using 1
    ext q
    exact ⟨fun hq => ⟨(hZ q).1, hq⟩, fun hq => hq.2⟩
  have hUVc : IsPathConnected (U ∩ V) := by
    convert hpc (Ioo (-(1 / 2)) (1 / 2)) (convex_Ioo _ _) ⟨0, by norm_num⟩
      (fun z hz => ⟨by linarith [hz.1], by linarith [hz.2]⟩)
      (Or.inl fun z hz => show z < 1 by linarith [hz.2]) using 1
    ext q
    exact Iff.rfl
  have hxU : x₀ ∈ U := show (-(1 / 2) : ℝ) < 0 by norm_num
  have hxV : x₀ ∈ V := show (0 : ℝ) < 1 / 2 by norm_num
  let jV : C(V, straight m r) := ⟨fun q => ⟨q.1.1, (mem_carrier_iff_straight w
    (show q.1.1.2 < 1 by have : q.1.1.2 < 1 / 2 := q.2; linarith)).1 q.1.2⟩, by fun_prop⟩
  let jU : C(U, straight m r) := ⟨fun q => ⟨((twistHomeo w).symm q.1.1.1, q.1.1.2),
    (mem_carrier_iff_symm w
      (show -1 < q.1.1.2 by have : -(1 / 2) < q.1.1.2 := q.2; linarith)).1 q.1.2⟩, by fun_prop⟩
  obtain ⟨gb, hgb, -⟩ := hΨb.exists_monoidHom_killsLoop (jV ⟨x₀, hxV⟩)
  obtain ⟨gc, hgc, -⟩ := hΨc.exists_monoidHom_killsLoop (jU ⟨x₀, hxU⟩)
  let f := ((MulEquiv.inv' N).symm.toMonoidHom.comp gb).comp (FundamentalGroup.map jV ⟨x₀, hxV⟩)
  let g := ((MulEquiv.inv' N).symm.toMonoidHom.comp gc).comp (FundamentalGroup.map jU ⟨x₀, hxU⟩)
  have hf : ∀ δ : Path (⟨x₀, hxV⟩ : V) ⟨x₀, hxV⟩,
      f (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk δ)) =
        (Ψb _ _ ((δ.map jV.continuous).map continuous_subtype_val)).unop := fun δ => by
    change (MulEquiv.inv' N).symm (gb (FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.mk (δ.map jV.continuous)))) = _
    rw [hgb]
    simp [MulEquiv.inv']
  have hg : ∀ δ : Path (⟨x₀, hxU⟩ : U) ⟨x₀, hxU⟩,
      g (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk δ)) =
        (Ψc _ _ ((δ.map jU.continuous).map continuous_subtype_val)).unop := fun δ => by
    change (MulEquiv.inv' N).symm (gc (FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.mk (δ.map jU.continuous)))) = _
    rw [hgc]
    simp [MulEquiv.inv']
  have hsymm : ∀ p : ℂ, p.im ≤ -1 → (twistHomeo w).symm p = p := fun p hp =>
    (twistHomeo w).symm_apply_eq.2 (twistHomeo_eq_self w hp).symm
  have hbase : (base (m + 2 * r)).im ≤ -1 := by norm_num [base]
  -- they agree between the levels
  have hfg : ∀ e : FundamentalGroup ↥(U ∩ V) ⟨x₀, hxU, hxV⟩,
      g (FundamentalGroup.map (ContinuousMap.inclusion inter_subset_left) _ e) =
        f (FundamentalGroup.map (ContinuousMap.inclusion inter_subset_right) _ e) := by
    intro e
    induction e using Path.Homotopic.Quotient.ind with | _ δ
    refine (hg _).trans (Eq.trans ?_ (hf (δ.map
      (ContinuousMap.inclusion inter_subset_right).continuous)).symm)
    have hz : ∀ t, |(δ t).1.1.2| ≤ 1 := fun t => abs_le.2
      ⟨by have : -(1 / 2) < (δ t).1.1.2 := (δ t).2.1; linarith,
        by have : (δ t).1.1.2 < 1 / 2 := (δ t).2.2; linarith⟩
    let ℓ : Path (base (m + 2 * r)) (base (m + 2 * r)) :=
      { toFun := fun t => (δ t).1.1.1
        continuous_toFun := by fun_prop
        source' := by simp [x₀]
        target' := by simp [x₀] }
    let ℓ' : Path (base (m + 2 * r)) (base (m + 2 * r)) :=
      { toFun := fun t => (twistHomeo w).symm (ℓ t)
        continuous_toFun := by fun_prop
        source' := by simp [hsymm _ hbase]
        target' := by simp [hsymm _ hbase] }
    have hℓ : ∀ t, ℓ t ∈ slice (m + 2 * r) := fun t => (straight_iff_slice (hz t)).1
      ((mem_carrier_iff_straight w (lt_of_le_of_lt (le_abs_self _)
        (abs_lt.2 ⟨by have : -(1 / 2) < (δ t).1.1.2 := (δ t).2.1; linarith,
          by have : (δ t).1.1.2 < 1 / 2 := (δ t).2.2; linarith⟩))).1 (δ t).1.2)
    have hℓ' : ∀ t, ℓ' t ∈ slice (m + 2 * r) := fun t =>
      ((twist_mem_slice_iff w).1 ((twistHomeo w).symm (ℓ t))).1
        (by rw [Homeomorph.apply_symm_apply]; exact hℓ t)
    have hb0 : ((twistHomeo w).symm (base (m + 2 * r)), (0 : ℝ)) = (base (m + 2 * r), 0) :=
      Prod.ext (hsymm _ hbase) rfl
    refine (congrArg unop ((cocycle_eq_level hΨc hb0 hb0 _ (fun t => ⟨(jU _).2, hz t⟩) ℓ'
      fun t => rfl).trans (colourCocycle_level rfl (hpair c h.top_pair) hΨc hΨcs hMM hMH hMC hMS
        (by simp) _ hℓ'))).trans ?_
    refine Eq.trans ?_ (congrArg unop ((cocycle_eq_level hΨb (a := base (m + 2 * r))
      (b := base (m + 2 * r)) rfl rfl _ (fun t => ⟨(jV _).2, hz t⟩) ℓ fun t => rfl).trans
        (colourCocycle_level rfl (hpair b h.bottom_pair) hΨb hΨbs hMM hMH hMC hMS
          (by simp) _ hℓ))).symm
    rw [MulOpposite.unop_op, MulOpposite.unop_op]
    -- the word carries one to the other
    have hsub : ∀ z ∈ slice (m + 2 * r), z ∈ page (m + 2 * r) := fun z hz =>
      ⟨by linarith [hz.1.1.2], fun k e => by
        have := hz.2 k
        rw [e, sub_self, norm_zero] at this
        norm_num at this⟩
    have hp : ∀ t, pushLoop (wordMap w.reverse w.reverse.length) (continuous_wordMap _ _)
        (wordMap_base _ _) ℓ' t = ℓ t := fun t => (twistHomeo w).apply_symm_apply (ℓ t)
    have hA := mulEquiv_loopClass_pushLoop_wordMap πM hMA w.reverse ℓ'
      (fun t => hsub _ (hℓ' t)) (fun t => by rw [hp]; exact hsub _ (hℓ t))
    rw [hML, hML, Path.ext (funext hp)] at hA
    have hL : ∀ (d : ℕ → N), (fun k : Fin (m + 2 * r) =>
        ((List.range (m + 2 * r)).map d).getD k 1) = fun k : Fin (m + 2 * r) => d k :=
      fun d => funext fun k => by
      simp [List.getD_eq_getElem?_getD, k.isLt]
    rw [← hL b, ← hL c, hA, lift_getD_artinWordEquiv _ _ (by simp), List.reverse_reverse,
      h.hurwitzRun_eq]
  obtain ⟨hom, ⟨homU, homV⟩, -⟩ := FundamentalGroup.existsUnique_monoidHom_of_isOpen_union hU hV
    hUV hUc hVc hUVc hxU hxV g f hfg
  -- the change of base point
  have hX₀im : X₀.1.1.im ≤ -1 := by
    rw [hX₀]
    simp only [endMap, ContinuousMap.coe_mk, stretch_im]
    norm_num [base]
  have hX₀z : X₀.1.2 = -2 := by rw [hX₀]; rfl
  have hX₀box : X₀.1.1 ∈ box (m + 2 * r) := (X₀.2.1 (by rw [hX₀z]; norm_num)).1
  obtain ⟨γ, hγim, hγV⟩ : ∃ γ : Path x₀ X₀, (∀ t, (γ t).1.1.im ≤ -1) ∧ ∀ t, γ t ∈ V := by
    have hmem : ∀ t : I, (1 - (t : ℝ)) • x₀.1 + (t : ℝ) • X₀.1 ∈
        carrier m r w ∧ ((1 - (t : ℝ)) • x₀.1 + (t : ℝ) • X₀.1).1.im ≤ -1 ∧
        ((1 - (t : ℝ)) • x₀.1 + (t : ℝ) • X₀.1).2 < 1 / 2 := by
      intro t
      have ht := t.2
      have hb := (base_mem_slice hM1).1
      have him : ((1 - (t : ℝ)) • x₀.1 + (t : ℝ) • X₀.1).1.im ≤ -1 := by
        simp only [x₀, Prod.fst_add, Prod.smul_fst, Complex.add_im, Complex.real_smul,
          Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
        nlinarith [mul_nonneg ht.1 (show 0 ≤ -1 - X₀.1.1.im by linarith),
          mul_nonneg (sub_nonneg.2 ht.2) (show 0 ≤ -1 - (base (m + 2 * r)).im by linarith)]
      have hz : ((1 - (t : ℝ)) • x₀.1 + (t : ℝ) • X₀.1).2 = -2 * t := by
        simp [x₀, hX₀z]
        ring
      refine ⟨mem_carrier_of_im_le w ⟨?_, ?_⟩ ?_ him, him, by rw [hz]; linarith [ht.1]⟩
      · simpa [x₀] using convex_Icc _ _ hb.1 hX₀box.1 (sub_nonneg.2 ht.2) ht.1 (sub_add_cancel _ _)
      · simpa [x₀] using convex_Icc _ _ hb.2 hX₀box.2 (sub_nonneg.2 ht.2) ht.1 (sub_add_cancel _ _)
      · exact (congrArg (· ∈ Icc (-2 : ℝ) 2) hz).mpr ⟨by linarith [ht.2], by linarith [ht.1]⟩
    exact ⟨{ toFun := fun t => ⟨_, (hmem t).1⟩, continuous_toFun := by fun_prop,
             source' := Subtype.ext (by simp), target' := Subtype.ext (by simp) },
      fun t => (hmem t).2.1, fun t => (hmem t).2.2⟩
  refine ⟨hom.comp (FundamentalGroup.fundamentalGroupMulEquivOfPath γ.symm).toMonoidHom,
    fun l hl β hβ => ?_, fun l hl X₂ v τ hv hτ => ?_⟩
  · change hom (FundamentalGroup.fundamentalGroupMulEquivOfPath γ.symm
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk β))) = _
    have hβV : ∀ t, β t ∈ V := fun t => by
      show (β t).1.2 < 1 / 2
      rw [hβ t]
      exact show (-2 : ℝ) < 1 / 2 by norm_num
    let ρ := (γ.trans β).trans γ.symm
    have hρ : ∀ t, ρ t ∈ V := Path.trans_mem (Path.trans_mem hγV hβV) fun t => hγV _
    have heq : FundamentalGroup.fundamentalGroupMulEquivOfPath γ.symm
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk β)) =
        FundamentalGroup.map ⟨Subtype.val, continuous_subtype_val⟩ (⟨x₀, hxV⟩ : V)
          (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (ρ.subtypeMk hρ))) := by
      rw [FundamentalGroup.fundamentalGroupMulEquivOfPath_apply, Path.symm_symm]
      change _ = Path.Homotopic.Quotient.mk ((ρ.subtypeMk hρ).map continuous_subtype_val)
      rw [show (ρ.subtypeMk hρ).map continuous_subtype_val = ρ from Path.ext rfl]
      exact (Path.Homotopic.Quotient.trans_assoc _ _ _).symm
    rw [heq, ← MonoidHom.comp_apply, homV, hf]
    let γ₁ := γ.map (continuous_subtype_val (p := (· ∈ carrier m r w)))
    let β₁ := β.map (continuous_subtype_val (p := (· ∈ carrier m r w)))
    have hs : ∀ q : X, q ∈ V → q.1 ∈ straight m r := fun q hq => (jV ⟨q, hq⟩).2
    have him : ∀ t, (γ₁ t).1.im < 0 := fun t => lt_of_le_of_lt (hγim t) (by norm_num)
    have he : ρ.map continuous_subtype_val = (γ₁.trans β₁).trans γ₁.symm := by
      simp only [ρ, γ₁, β₁, Path.map_trans, Path.map_symm]
    refine (congrArg unop (VanKampen.congr_of_forall_eq Ψb _ (ρ.map continuous_subtype_val)
      fun t => rfl)).trans ?_
    rw [he,
      cocycle_conj_eq hΨb γ₁ β₁ (fun t => hs _ (hγV t)) (fun t => hs _ (hβV t))
        (cocycle_eq_one_of_im_neg hΨbs γ₁ him) (cocycle_eq_one_of_im_neg hΨbs γ₁.symm fun t => him _),
      VanKampen.congr_of_forall_eq Ψb _ (l.map (endMap m r (-2)).continuous) hβ,
      colourCocycle_end hm hΨb hΨbs hM hH hC hS (by norm_num) l hl, MulOpposite.unop_op]
    exact congrArg (fun d => FreeGroup.lift d _) (funext fun k => h.bottom_free k k.isLt)
  · change hom (FundamentalGroup.fundamentalGroupMulEquivOfPath γ.symm
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk ((v.trans τ).trans v.symm)))) = _
    have hX₂z : X₂.1.2 = 2 := by
      have := hτ 0
      rw [τ.source] at this
      rw [this]
    have hX₂im : X₂.1.1.im ≤ -1 := by simpa using hv 1
    have hX₂box : X₂.1.1 ∈ box (m + 2 * r) := by
      have := (twistHomeo_mem_box_iff w _).2 (X₂.2.2 (by rw [hX₂z]; norm_num)).1
      rwa [Homeomorph.apply_symm_apply] at this
    obtain ⟨γ', hγ'im, hγ'U⟩ : ∃ γ' : Path x₀ X₂, (∀ t, (γ' t).1.1.im ≤ -1) ∧ ∀ t, γ' t ∈ U := by
      have hmem : ∀ t : I, (1 - (t : ℝ)) • x₀.1 + (t : ℝ) • X₂.1 ∈
          carrier m r w ∧ ((1 - (t : ℝ)) • x₀.1 + (t : ℝ) • X₂.1).1.im ≤ -1 ∧
          -(1 / 2) < ((1 - (t : ℝ)) • x₀.1 + (t : ℝ) • X₂.1).2 := by
        intro t
        have ht := t.2
        have hb := (base_mem_slice hM1).1
        have him : ((1 - (t : ℝ)) • x₀.1 + (t : ℝ) • X₂.1).1.im ≤ -1 := by
          simp only [x₀, Prod.fst_add, Prod.smul_fst, Complex.add_im, Complex.real_smul,
            Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
          nlinarith [mul_nonneg ht.1 (show 0 ≤ -1 - X₂.1.1.im by linarith),
            mul_nonneg (sub_nonneg.2 ht.2) (show 0 ≤ -1 - (base (m + 2 * r)).im by linarith)]
        have hz : ((1 - (t : ℝ)) • x₀.1 + (t : ℝ) • X₂.1).2 = 2 * t := by
          simp [x₀, hX₂z]
          ring
        refine ⟨mem_carrier_of_im_le w ⟨?_, ?_⟩ ?_ him, him, by rw [hz]; linarith [ht.1]⟩
        · simpa [x₀] using
            convex_Icc _ _ hb.1 hX₂box.1 (sub_nonneg.2 ht.2) ht.1 (sub_add_cancel _ _)
        · simpa [x₀] using
            convex_Icc _ _ hb.2 hX₂box.2 (sub_nonneg.2 ht.2) ht.1 (sub_add_cancel _ _)
        · exact (congrArg (· ∈ Icc (-2 : ℝ) 2) hz).mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
      exact ⟨{ toFun := fun t => ⟨_, (hmem t).1⟩, continuous_toFun := by fun_prop,
               source' := Subtype.ext (by simp), target' := Subtype.ext (by simp) },
        fun t => (hmem t).2.1, fun t => (hmem t).2.2⟩
    have hvγ : Path.Homotopic.Quotient.mk (γ.trans v) = Path.Homotopic.Quotient.mk γ' :=
      Quotient.sound (homotopic_of_im_le w _ _ (Path.trans_mem (s := {q : X | q.1.1.im ≤ -1})
        hγim hv) hγ'im)
    have hτU : ∀ t, τ t ∈ U := fun t => by
      show -(1 / 2) < (τ t).1.2
      rw [hτ t]
      norm_num
    let ρ := (γ'.trans τ).trans γ'.symm
    have hρ : ∀ t, ρ t ∈ U := Path.trans_mem (Path.trans_mem hγ'U hτU) fun t => hγ'U _
    have heq : FundamentalGroup.fundamentalGroupMulEquivOfPath γ.symm
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk ((v.trans τ).trans v.symm))) =
        FundamentalGroup.map ⟨Subtype.val, continuous_subtype_val⟩ (⟨x₀, hxU⟩ : U)
          (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (ρ.subtypeMk hρ))) := by
      rw [FundamentalGroup.fundamentalGroupMulEquivOfPath_apply, Path.symm_symm]
      change _ = Path.Homotopic.Quotient.mk ((ρ.subtypeMk hρ).map continuous_subtype_val)
      rw [show (ρ.subtypeMk hρ).map continuous_subtype_val = ρ from Path.ext rfl]
      have e : Path.Homotopic.Quotient.mk γ'.symm =
          (Path.Homotopic.Quotient.mk v.symm).trans (Path.Homotopic.Quotient.mk γ.symm) := by
        rw [Path.Homotopic.Quotient.mk_symm γ', ← hvγ, ← Path.Homotopic.Quotient.mk_symm,
          Path.trans_symm, Path.Homotopic.Quotient.mk_trans]
      simp only [ρ, Path.Homotopic.Quotient.mk_trans, e, ← hvγ,
        Path.Homotopic.Quotient.trans_assoc]
    rw [heq, ← MonoidHom.comp_apply, homU, hg]
    let e₁ : C(X, ℂ × ℝ) := ⟨fun q => ((twistHomeo w).symm q.1.1, q.1.2), by fun_prop⟩
    let γ₁ := γ'.map e₁.continuous
    let τ₁ := τ.map e₁.continuous
    have hs : ∀ q : X, q ∈ U → e₁ q ∈ straight m r := fun q hq => (jU ⟨q, hq⟩).2
    have him : ∀ t, (γ₁ t).1.im < 0 := fun t => by
      show ((twistHomeo w).symm (γ' t).1.1).im < 0
      rw [hsymm _ (hγ'im t)]
      exact lt_of_le_of_lt (hγ'im t) (by norm_num)
    have he : ρ.map e₁.continuous = (γ₁.trans τ₁).trans γ₁.symm := by
      simp only [ρ, γ₁, τ₁, Path.map_trans, Path.map_symm]
    refine (congrArg unop (VanKampen.congr_of_forall_eq Ψc _ (ρ.map e₁.continuous)
      fun t => rfl)).trans ?_
    rw [he,
      cocycle_conj_eq hΨc γ₁ τ₁ (fun t => hs _ (hγ'U t)) (fun t => hs _ (hτU t))
        (cocycle_eq_one_of_im_neg hΨcs γ₁ him) (cocycle_eq_one_of_im_neg hΨcs γ₁.symm fun t => him _),
      VanKampen.congr_of_forall_eq Ψc _ (l.map (endMap m r 2).continuous) fun t => by
        show ((twistHomeo w).symm (τ t).1.1, (τ t).1.2) = endMap m r 2 (l t)
        rw [hτ t, Homeomorph.symm_apply_apply]
        rfl,
      colourCocycle_end hm hΨc hΨcs hM hH hC hS (by norm_num) l hl, MulOpposite.unop_op]
    exact congrArg (fun d => FreeGroup.lift d _) (funext fun k => h.top_free k k.isLt)

end PlatExterior

end Braid
