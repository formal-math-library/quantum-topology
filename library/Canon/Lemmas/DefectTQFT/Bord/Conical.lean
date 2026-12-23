/-
Homeomorphisms of labelled complexes that are cones near a vertex.
-/
import Canon.Lemmas.DefectTQFT.Bord.ConeIsotopy

/-!
# Homeomorphisms that are cones near a vertex

Near a vertex a labelled complex is the cone on the link of the vertex.  Where a homeomorphism is
the cone on a map of the links, isotopies of the link change it.

## Main definitions

* `DefectTQFT.StratifiedComplex.rayPoint`: the points of the closed star of a vertex.
* `DefectTQFT.StratifiedComplex.IsConicalAt g v v' r φ`: near `v` the map `g` is the cone on `φ`.
* `DefectTQFT.StratifiedComplex.IsConicalNear g v v' φ z t`: so it is near a point of the star.

## Main results

* `DefectTQFT.StratifiedComplex.exists_isConicalAt_of_isotopy`: the change by an isotopy.
-/

open Set Function DecompositionSpace Topology
open scoped unitInterval

universe u

namespace DefectTQFT.StratifiedComplex

variable {n c : ℕ} {L : Fin (n + 1) → Type u} {P Q : StratifiedComplex L c} {v w : ℕ}

/-- The point at height `r` of the ray from the vertex `w` towards a point of its link. -/
def rayPoint (z : (P.link w).Space) (r : I) : P.Space := ⟨_, ray_mem_points z r.2.1 r.2.2⟩

theorem rayPoint_apply_self (z : (P.link w).Space) (r : I) : (rayPoint z r).1 w = 1 - r :=
  ray_self (apply_eq_zero_of_link z) _

theorem rayPoint_eq_iff {z z' : (P.link w).Space} {r r' : I} :
    rayPoint z r = rayPoint z' r' ↔ r = r' ∧ (r = 0 ∨ z = z') := by
  rw [Subtype.ext_iff]
  constructor
  · intro h
    rcases eq_or_ne r 0 with rfl | hr
    · have h1 := congrFun h w
      have h2 : (1 : ℝ) - (0 : I) = 1 - r' :=
        (rayPoint_apply_self z 0).symm.trans (h1.trans (rayPoint_apply_self z' r'))
      exact ⟨Subtype.ext (by linarith), .inl rfl⟩
    · obtain ⟨e, e'⟩ := eq_of_ray_eq (fun h0 => hr (Subtype.ext h0)) h
      exact ⟨Subtype.ext e, .inr e'⟩
  · rintro ⟨rfl, rfl | rfl⟩
    · exact (ray_zero w _).trans (ray_zero w _).symm
    · rfl

theorem continuous_rayPoint : Continuous fun q : (P.link w).Space × I => rayPoint q.1 q.2 := by
  refine Continuous.subtype_mk ?_ _
  unfold ray
  fun_prop

theorem labelAt_rayPoint (z : (P.link w).Space) {r : I} (h0 : r ≠ 0) (h1 : r ≠ 1) :
    P.labelAt (rayPoint z r) = (P.link w).labelAt z :=
  labelAt_ray z (lt_of_le_of_ne r.2.1 fun h => h0 (Subtype.ext h.symm))
    (lt_of_le_of_ne r.2.2 fun h => h1 (Subtype.ext h)) _ rfl

theorem exists_rayPoint_eq (x : P.Space) (h0 : 0 < x.1 w) (h1 : x.1 w ≠ 1) :
    ∃ (z : (P.link w).Space) (r : I), r ≠ 0 ∧ r ≠ 1 ∧ (r : ℝ) = 1 - x.1 w ∧ rayPoint z r = x := by
  obtain ⟨z, r, hr0, hr1, hr, e⟩ := exists_eq_ray x h0 fun h => h1 (by rw [h, Pi.single_eq_same])
  exact ⟨z, ⟨r, hr0.le, hr1.le⟩, fun h => hr0.ne' (congrArg Subtype.val h),
    fun h => hr1.ne (congrArg Subtype.val h), hr, Subtype.ext e.symm⟩

/-- On the rays from `v` up to the height `r` the map `g` is the cone on the map `φ` of the
links. -/
def IsConicalAt (g : P.Space → Q.Space) (v v' : ℕ) (r : ℝ)
    (φ : (P.link v).Space → (Q.link v').Space) : Prop :=
  ∀ z (t : I), (t : ℝ) ≤ r → g (rayPoint z t) = rayPoint (φ z) t

/-- Near the point at height `t` over `z` the map `g` is the cone on `φ`. -/
def IsConicalNear (g : P.Space → Q.Space) (v v' : ℕ) (φ : (P.link v).Space → (Q.link v').Space)
    (z : (P.link v).Space) (t : I) : Prop :=
  ∀ᶠ q in 𝓝 (z, t), g (rayPoint q.1 q.2) = rayPoint (φ q.1) q.2

theorem val_eq_single_of_apply_eq_one {x : P.Space} (h : x.1 w = 1) : x.1 = Pi.single w 1 := by
  by_contra hn
  obtain ⟨-, r, h0, -, hr, -⟩ := exists_eq_ray x (h ▸ one_pos) hn
  exact h0.ne' (hr.trans (by rw [h, sub_self]))

theorem apply_le_one (x : P.Space) : x.1 w ≤ 1 := by
  by_contra! h
  obtain ⟨-, r, h0, -, hr, -⟩ := exists_eq_ray x (w := w) (by linarith)
    fun h' => h.ne' (by rw [h', Pi.single_eq_same])
  linarith

/-- The stars of a vertex are small. -/
theorem exists_star_subset {y : Q.Space} (hy : y.1 = Pi.single w 1) {U : Set Q.Space}
    (hU : U ∈ 𝓝 y) : ∃ R : ℝ, 0 < R ∧ R < 1 ∧ ∀ x : Q.Space, 1 - R < x.1 w → x ∈ U := by
  obtain ⟨V, hVU, hV, hyV⟩ := mem_nhds_iff.1 hU
  have hc : Continuous fun x : Q.Space => x.1 w := (continuous_apply w).comp continuous_subtype_val
  rcases (Vᶜ).eq_empty_or_nonempty with h | h
  · exact ⟨1 / 2, by norm_num, by norm_num, fun x _ => hVU (by rw [compl_empty_iff.1 h]; trivial)⟩
  · obtain ⟨m, hm, hmax⟩ := hV.isClosed_compl.isCompact.exists_isMaxOn h hc.continuousOn
    have h1 : m.1 w < 1 := (apply_le_one m).lt_of_ne fun e => hm
      ((Subtype.ext ((val_eq_single_of_apply_eq_one e).trans hy.symm) : m = y) ▸ hyV)
    refine ⟨min (1 - m.1 w) (1 / 2), lt_min (by linarith) (by norm_num),
      (min_le_right _ _).trans_lt (by norm_num), fun x hx => hVU (by_contra fun hn => ?_)⟩
    have := isMaxOn_iff.1 hmax x hn
    have := min_le_left (1 - m.1 w) (1 / 2)
    linarith

/-- An isotopy of the link of a vertex that keeps the labels changes a map that is a cone near this
vertex, by an isotopy of the complex that rests on the rays on which the given one rests. -/
theorem exists_isConicalAt_of_isotopy (g : P.Space ≃ₜ Q.Space)
    {v v' : ℕ} {r : ℝ} (hr : 0 < r) {φ : (P.link v).Space ≃ₜ (Q.link v').Space}
    (h : IsConicalAt g v v' r φ) {O : Set (Q.link v').Space}
    (H : SupportedIsotopy (Q.link v').Space O)
    (hH : ∀ t x, (Q.link v').labelAt (H.slice t x) = (Q.link v').labelAt x)
    {R : ℝ} (hR0 : 0 < R) (hR1 : R < 1) :
    ∃ (Φ : SupportedIsotopy Q.Space {y | 1 - R < y.1 v'}) (s : ℝ),
      (∀ t x, Q.labelAt (Φ.slice t x) = Q.labelAt x) ∧ 0 < s ∧
      IsConicalAt (fun x => Φ.slice 1 (g x)) v v' s (fun z => H.slice 1 (φ z)) ∧
      ∀ x, (∀ t, H.slice t x = x) → ∀ t, Φ.slice 1 (rayPoint x t) = rayPoint x t := by
  -- the isotopy of the link, run backwards from the height `R / 2` to the height `R`
  let ρ : I → I := fun τ => ⟨R * τ, mul_nonneg hR0.le τ.2.1, mul_le_one₀ hR1.le τ.2.1 τ.2.2⟩
  let β : I → I := fun τ => projIcc 0 1 zero_le_one (2 - 2 * (τ : ℝ))
  have hβ : Continuous β := continuous_projIcc.comp (by fun_prop)
  have hρ : Continuous ρ := Continuous.subtype_mk (by fun_prop) _
  have hρ0 : ∀ τ, ρ τ = 0 ↔ τ = 0 := fun τ =>
    ⟨fun e => Subtype.ext ((mul_eq_zero.1 (congrArg Subtype.val e)).resolve_left hR0.ne'),
      fun e => Subtype.ext (by rw [e]; exact mul_zero R)⟩
  have hρi : Injective ρ := fun τ τ' e => Subtype.ext
    (mul_left_cancel₀ hR0.ne' (congrArg Subtype.val e))
  have hβ0 : β 1 = 0 := projIcc_of_le_left _ (by norm_num)
  let C := {y : Q.Space // y.1 v' ≤ 1 - R ∨ y.1 v' = 1}
  have hv' : Continuous fun y : Q.Space => y.1 v' :=
    (continuous_apply v').comp continuous_subtype_val
  have hC : IsClosed {y : Q.Space | y.1 v' ≤ 1 - R ∨ y.1 v' = 1} :=
    (isClosed_le hv' continuous_const).union (isClosed_eq hv' continuous_const)
  have : CompactSpace C := isCompact_iff_compactSpace.1 hC.isCompact
  let p : ((Q.link v').Space × I) ⊕ C → Q.Space :=
    Sum.elim (fun a => rayPoint a.1 (ρ a.2)) Subtype.val
  let q : ((Q.link v').Space × I) ⊕ C → Q.Space :=
    Sum.elim (fun a => rayPoint (H.slice (β a.2) a.1) (ρ a.2)) Subtype.val
  have hp : Continuous p := (continuous_rayPoint.comp
    (continuous_fst.prodMk (hρ.comp continuous_snd))).sumElim continuous_subtype_val
  have hq : Continuous q := (continuous_rayPoint.comp (Continuous.prodMk
    (H.track.continuous.snd.comp ((hβ.comp continuous_snd).prodMk continuous_fst))
    (hρ.comp continuous_snd))).sumElim continuous_subtype_val
  have hfst : ∀ x τ, (rayPoint (P := Q) (w := v') x (ρ τ)).1 v' = 1 - R * τ := fun x τ =>
    rayPoint_apply_self x _
  have hmix : ∀ a (y : C), p (.inl a) = y.1 ↔ q (.inl a) = y.1 := fun ⟨x, τ⟩ y => by
    have key : ∀ x', rayPoint x' (ρ τ) = y.1 → τ = 0 ∨ τ = 1 := fun x' e => by
      have h1 := y.2
      rw [← e, hfst] at h1
      rcases h1 with h1 | h1
      · exact .inr (Subtype.ext (le_antisymm τ.2.2
          (le_of_mul_le_mul_left (show R * 1 ≤ R * (τ : ℝ) by linarith) hR0)))
      · exact .inl (Subtype.ext ((mul_eq_zero.1 (by linarith : R * (τ : ℝ) = 0)).resolve_left
          hR0.ne'))
    have hpt : τ = 0 ∨ τ = 1 → rayPoint (H.slice (β τ) x) (ρ τ) = rayPoint x (ρ τ) := by
      rintro (rfl | rfl)
      · rw [rayPoint_eq_iff]
        exact ⟨rfl, .inl ((hρ0 0).2 rfl)⟩
      · rw [hβ0, H.slice_zero]
    exact ⟨fun e => (hpt (key _ e)).trans e, fun e => (hpt (key _ e)).symm.trans e⟩
  have hfib : ∀ a b, p a = p b ↔ q a = q b := by
    rintro (⟨x, τ⟩ | y) (⟨x', τ'⟩ | y')
    · show rayPoint x (ρ τ) = rayPoint x' (ρ τ') ↔ rayPoint _ (ρ τ) = rayPoint _ (ρ τ')
      rw [rayPoint_eq_iff, rayPoint_eq_iff]
      refine and_congr_right fun e => or_congr_right ?_
      rw [hρi e, (H.slice _).injective.eq_iff]
    · exact hmix _ y'
    · rw [eq_comm, eq_comm (a := q _)]
      exact hmix _ y
    · exact Iff.rfl
  have hsurj : ∀ y : Q.Space, ¬ (y.1 v' ≤ 1 - R ∨ y.1 v' = 1) →
      ∃ x τ, τ ≠ 0 ∧ τ ≠ 1 ∧ rayPoint x (ρ τ) = y := fun y h => by
    obtain ⟨h1, h2⟩ := not_or.1 h
    obtain ⟨x, t, ht0, ht1, ht, e⟩ := exists_rayPoint_eq y (by linarith) h2
    have ht' : (t : ℝ) / R < 1 := (div_lt_one hR0).2 (by linarith)
    refine ⟨x, ⟨t / R, div_nonneg t.2.1 hR0.le, ht'.le⟩, fun h0 => ht0 ?_,
      fun h0 => ht'.ne (congrArg Subtype.val h0), ?_⟩
    · exact Subtype.ext ((div_eq_zero_iff.1 (congrArg Subtype.val h0)).resolve_right hR0.ne')
    · rw [← e]
      exact congrArg _ (Subtype.ext (mul_div_cancel₀ _ hR0.ne'))
  have hps : Surjective p := fun y => by
    by_cases hy : y.1 v' ≤ 1 - R ∨ y.1 v' = 1
    · exact ⟨.inr ⟨y, hy⟩, rfl⟩
    · obtain ⟨x, τ, -, -, e⟩ := hsurj y hy
      exact ⟨.inl (x, τ), e⟩
  have hqs : Surjective q := fun y => by
    by_cases hy : y.1 v' ≤ 1 - R ∨ y.1 v' = 1
    · exact ⟨.inr ⟨y, hy⟩, rfl⟩
    · obtain ⟨x, τ, -, -, e⟩ := hsurj y hy
      exact ⟨.inl ((H.slice (β τ)).symm x, τ),
        (congrArg (rayPoint · (ρ τ)) ((H.slice (β τ)).apply_symm_apply x)).trans e⟩
  obtain ⟨T, hT⟩ := exists_homeomorph_of_fibers hp hq hps hqs hfib
  have hTC : ∀ y : Q.Space, y.1 v' ≤ 1 - R ∨ y.1 v' = 1 → T y = y := fun y hy => hT (.inr ⟨y, hy⟩)
  have hTl : ∀ y, Q.labelAt (T y) = Q.labelAt y := fun y => by
    by_cases hy : y.1 v' ≤ 1 - R ∨ y.1 v' = 1
    · rw [hTC y hy]
    · obtain ⟨x, τ, h0, -, rfl⟩ := hsurj y hy
      have h0' : ρ τ ≠ 0 := fun h => h0 ((hρ0 τ).1 h)
      have h1' : ρ τ ≠ 1 := fun h => by
        have : R * (τ : ℝ) = 1 := congrArg Subtype.val h
        nlinarith [τ.2.2, τ.2.1]
      rw [show T (rayPoint x (ρ τ)) = rayPoint (H.slice (β τ) x) (ρ τ) from hT (.inl (x, τ)),
        labelAt_rayPoint _ h0' h1', labelAt_rayPoint _ h0' h1', hH]
  obtain ⟨Φ, hΦl, hΦ⟩ := exists_isotopy_slice_one_eq (w := v') hR1 T
    (fun y hy => hTC y (.inl hy)) hTl (U := {y | 1 - R < y.1 v'}) fun _ h => h
  refine ⟨Φ, min r (R / 2), hΦl, lt_min hr (by linarith), fun z t ht => ?_, fun x hx t => ?_⟩
  swap
  · rw [hΦ]
    by_cases ht : (t : ℝ) ≤ R
    · let τ : I := ⟨t / R, div_nonneg t.2.1 hR0.le, div_le_one_of_le₀ ht hR0.le⟩
      have hτ : ρ τ = t := Subtype.ext (mul_div_cancel₀ _ hR0.ne')
      rw [← hτ, show T (rayPoint x (ρ τ)) = rayPoint (H.slice (β τ) x) (ρ τ) from hT (.inl (x, τ)),
        hx]
    · refine hTC _ (.inl ?_)
      rw [rayPoint_apply_self]
      linarith
  have ht' : (t : ℝ) / R ≤ 1 / 2 := by
    rw [div_le_iff₀ hR0]
    linarith [ht.trans (min_le_right _ _)]
  let τ : I := ⟨t / R, div_nonneg t.2.1 hR0.le, by linarith⟩
  have hβ1 : β τ = 1 := projIcc_of_right_le _ (by
    show (1 : ℝ) ≤ 2 - 2 * (t / R)
    linarith)
  have hτ : ρ τ = t := Subtype.ext (mul_div_cancel₀ _ hR0.ne')
  have e : T (rayPoint (φ z) (ρ τ)) = rayPoint (H.slice (β τ) (φ z)) (ρ τ) := hT (.inl (φ z, τ))
  rw [hβ1, hτ] at e
  show Φ.slice 1 (g _) = _
  rw [h z t (ht.trans (min_le_left _ _)), hΦ, e]

end DefectTQFT.StratifiedComplex
