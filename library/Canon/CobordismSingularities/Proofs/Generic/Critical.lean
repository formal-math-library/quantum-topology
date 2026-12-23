import Canon.CobordismSingularities.Proofs.Generic.Incidence

/-!
# Generic moves of pieces of any dimension

A piece of dimension `m ≤ n` has times and a feature, an immersion into a space of perturbations,
and a move adds to the times a perturbation of the feature.  For generic moves the values of the
times at which they are critical on lines have empty interior, and every fibre of the times has
countably many features, also at all points of cones of moves over few parameters.

## Main definitions

* `CobordismSingularities.Generic.Piece E n`, `IsGenericMove c f`.

## Main results

* `CobordismSingularities.Generic.exists_dense_isGenericMove`.
-/

open Set Module
open scoped ContDiff Topology

noncomputable section

namespace CobordismSingularities.Generic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}

variable (E n) in
/-- A piece: an open set of a coordinate space of dimension at most `n` with times and a feature,
which is an immersion. -/
structure Piece where
  /-- The dimension. -/
  dim : ℕ
  dim_le : dim ≤ n
  /-- The parameters. -/
  domain : Set (Fin dim → ℝ)
  isOpen_domain : IsOpen domain
  /-- The times. -/
  times : (Fin dim → ℝ) → Fin n → ℝ
  /-- The feature of a point. -/
  feature : (Fin dim → ℝ) → E
  contDiffOn_times : ContDiffOn ℝ ∞ times domain
  contDiffOn_feature : ContDiffOn ℝ ∞ feature domain
  injective_fderiv_feature : ∀ v ∈ domain, Function.Injective (fderiv ℝ feature v)

namespace Piece

variable (c : Piece E n)

/-- The times moved by a perturbation of the feature. -/
def moved (f : E → Fin n → ℝ) (v : Fin c.dim → ℝ) : Fin n → ℝ := c.times v + f (c.feature v)

/-- The moved times from `i` on are submersive at a point. -/
def SurjectsFrom (f : E → Fin n → ℝ) (i : Fin n) (v : Fin c.dim → ℝ) : Prop :=
  ∀ w : Fin n → ℝ, ∃ u, ∀ j, i ≤ j → fderiv ℝ (c.moved f) v u j = w j

/-- The times are smooth at a point of the domain. -/
theorem contDiffAt_times {v : Fin c.dim → ℝ} (hv : v ∈ c.domain) :
    ContDiffAt ℝ ∞ c.times v :=
  c.contDiffOn_times.contDiffAt (c.isOpen_domain.mem_nhds hv)

/-- The feature is smooth at a point of the domain. -/
theorem contDiffAt_feature {v : Fin c.dim → ℝ} (hv : v ∈ c.domain) :
    ContDiffAt ℝ ∞ c.feature v :=
  c.contDiffOn_feature.contDiffAt (c.isOpen_domain.mem_nhds hv)

/-- The moved times are differentiable. -/
theorem differentiableAt_moved {f : E → Fin n → ℝ} {v : Fin c.dim → ℝ}
    (hf : DifferentiableAt ℝ f (c.feature v)) (hv : v ∈ c.domain) :
    DifferentiableAt ℝ (c.moved f) v :=
  ((c.contDiffAt_times hv).differentiableAt (by simp)).add
    (hf.comp v ((c.contDiffAt_feature hv).differentiableAt (by simp)))

/-- The derivative of the moved times. -/
theorem fderiv_moved {f : E → Fin n → ℝ} {v : Fin c.dim → ℝ}
    (hf : DifferentiableAt ℝ f (c.feature v)) (hv : v ∈ c.domain) (u : Fin c.dim → ℝ) :
    fderiv ℝ (c.moved f) v u =
      fderiv ℝ c.times v u + fderiv ℝ f (c.feature v) (fderiv ℝ c.feature v u) := by
  have h : HasFDerivAt (c.moved f)
      (fderiv ℝ c.times v + (fderiv ℝ f (c.feature v)).comp (fderiv ℝ c.feature v)) v :=
    ((c.contDiffAt_times hv).differentiableAt (by simp)).hasFDerivAt.add
      (hf.hasFDerivAt.comp v ((c.contDiffAt_feature hv).differentiableAt (by simp)).hasFDerivAt)
  rw [h.fderiv]
  rfl

/-- A differentiable map with injective derivative takes a value at isolated points. -/
theorem countable_nondegenerate {f : E → Fin n → ℝ} (hf : ∀ e, DifferentiableAt ℝ f e)
    (y : Fin n → ℝ) :
    {v | v ∈ c.domain ∧ c.moved f v = y ∧
      Function.Injective (fderiv ℝ (c.moved f) v)}.Countable := by
  set s := {v | v ∈ c.domain ∧ c.moved f v = y ∧ Function.Injective (fderiv ℝ (c.moved f) v)}
  have : DiscreteTopology s := by
    refine discreteTopology_subtype_iff.2 fun v hv => ?_
    have h := (c.differentiableAt_moved (hf _) hv.1).hasFDerivAt
    obtain ⟨D, -, hD⟩ := (fderiv ℝ (c.moved f) v : (Fin c.dim → ℝ) →ₗ[ℝ] Fin n → ℝ)
      |>.exists_antilipschitzWith (LinearMap.ker_eq_bot.2 hv.2.2)
    have hne := h.eventually_ne (c := y) ⟨D, hD⟩
    rw [Filter.inf_principal_eq_bot]
    filter_upwards [hne] with x hx hxs using hx hxs.2.1
  exact Set.countable_coe_iff.1 countable_of_Lindelof_of_discrete

end Piece

variable {ι : Type}

/-- A move is generic for the pieces when the fibres of the moved times have countably many
features and the critical values of the times from `i` on have empty interior on each line. -/
structure IsGenericMove (c : ι → Piece E n) (f : E → Fin n → ℝ) : Prop where
  countable_fibre : ∀ y, {e | ∃ a, ∃ v ∈ (c a).domain, (c a).feature v = e ∧
    (c a).moved f v = y}.Countable
  interior_critical : ∀ (i : Fin n) (y : Fin n → ℝ),
    interior {r : ℝ | ∃ a, ∃ v ∈ (c a).domain, (c a).moved f v i = r ∧
      (∀ j, i < j → (c a).moved f v j = y j) ∧ ¬ (c a).SurjectsFrom f i v} = ∅

/-- A vector with the value `1` at `k` and the other values given. -/
def normalised {α : Type} [DecidableEq α] (k : α) (l : {j // j ≠ k} → ℝ) : α → ℝ :=
  fun j => if h : j = k then 1 else l ⟨j, h⟩

/-- The normalised value. -/
theorem normalised_self {α : Type} [DecidableEq α] (k : α) (l : {j // j ≠ k} → ℝ) :
    normalised k l k = 1 := dif_pos rfl

/-- A vector normalised at `k` comes from its other values. -/
theorem normalised_restrict {α : Type} [DecidableEq α] (k : α) {u : α → ℝ} (h : u k = 1) :
    normalised k (fun j => u j.1) = u := by
  funext j
  by_cases hj : j = k
  · subst hj; simp [normalised, h]
  · simp [normalised, hj]

/-- Normalised vectors depend smoothly on the other values. -/
theorem contDiff_normalised {α : Type} [DecidableEq α] [Fintype α] (k : α) (j : α) :
    ContDiff ℝ 1 fun l : {j // j ≠ k} → ℝ => normalised k l j := by
  by_cases h : j = k
  · simp only [normalised, h, dite_true]; fun_prop
  · simp only [normalised, h, dite_false]; fun_prop

variable [FiniteDimensional ℝ E] (c : Piece E n)

/-- The equations saying that a point of a piece lies on a line in direction `i` at level `r` and
that the functional on the times from `i` on, normalised at `k`, kills its moved tangents. -/
def criticalEquations (i : Fin n) (k : {k : Fin n // i ≤ k}) (r : ℚ) :
    PointEquations E (Fin n → ℝ) (Fin n → ℝ)
      ((Fin c.dim → ℝ) × ({j : {j : Fin n // i ≤ j} // j ≠ k} → ℝ))
      (({j : Fin n // i ≤ j} → ℝ) × (Fin c.dim → ℝ)) where
  domain := {z | z.1 ∈ c.domain}
  feature z := c.feature z.1
  base q := (fun j => c.times q.2.1 j.1 - if j.1 = i then (r : ℝ) else q.1 j.1,
    fun p => ∑ j, normalised k q.2.2 j * fderiv ℝ c.times q.2.1 (Pi.single p 1) j.1)
  response z :=
    { toFun := fun t => (fun j => t.1 j.1,
        fun p => ∑ j, normalised k z.2 j * t.2 (fderiv ℝ c.feature z.1 (Pi.single p 1)) j.1)
      map_add' := fun t t' => by ext <;> simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun a t => by ext <;> simp [Finset.mul_sum, mul_left_comm] }
  contDiffAt_feature z hz := ((c.contDiffAt_feature hz).of_le (by simp)).comp z contDiffAt_fst
  contDiffAt_base y z hz := by
    have ht : ContDiffAt ℝ 1 c.times z.1 := (c.contDiffAt_times hz).of_le (by simp)
    have hd : ContDiffAt ℝ 1 (fderiv ℝ c.times) z.1 :=
      (c.contDiffAt_times hz).fderiv_right (WithTop.coe_le_coe.2 le_top)
    have hv : ContDiffAt ℝ 1 (fun q : (Fin n → ℝ) × ((Fin c.dim → ℝ) ×
        ({j : {j : Fin n // i ≤ j} // j ≠ k} → ℝ)) => q.2.1) (y, z) := by fun_prop
    refine (contDiffAt_pi.2 fun j => ?_).prodMk (contDiffAt_pi.2 fun p =>
      ContDiffAt.sum fun j _ => ?_)
    · refine ((contDiff_apply ℝ ℝ j.1).contDiffAt.comp _ (ht.comp (y, z) hv)).sub ?_
      by_cases h : j.1 = i
      · simp only [h, if_true]; fun_prop
      · simp only [h, if_false]; fun_prop
    · exact ((contDiff_normalised k j).contDiffAt.comp (y, z) (by fun_prop)).mul
        ((contDiff_apply ℝ ℝ j.1).contDiffAt.comp (y, z)
          ((hd.comp (y, z) hv).clm_apply contDiffAt_const))
  contDiffAt_response z hz t := by
    have hd : ContDiffAt ℝ 1 (fderiv ℝ c.feature) z.1 :=
      (c.contDiffAt_feature hz).fderiv_right (WithTop.coe_le_coe.2 le_top)
    refine (contDiffAt_pi.2 fun j => ?_).prodMk (contDiffAt_pi.2 fun p =>
      ContDiffAt.sum fun j _ => ?_)
    · fun_prop
    · exact ((contDiff_normalised k j).contDiffAt.comp (z, t) (by fun_prop)).mul
        ((contDiff_apply ℝ ℝ j.1).contDiffAt.comp (z, t)
          ((by fun_prop : ContDiffAt ℝ 1 (fun q : ((Fin c.dim → ℝ) ×
              ({j : {j : Fin n // i ≤ j} // j ≠ k} → ℝ)) × ((Fin n → ℝ) × (E →L[ℝ] Fin n → ℝ)) =>
              q.2.2) (z, t)).clm_apply
            ((hd.comp (z, t) (by fun_prop : ContDiffAt ℝ 1 (fun q : ((Fin c.dim → ℝ) ×
              ({j : {j : Fin n // i ≤ j} // j ≠ k} → ℝ)) × ((Fin n → ℝ) × (E →L[ℝ] Fin n → ℝ)) =>
              q.1.1) (z, t))).clm_apply contDiffAt_const)))
  surjective_response z hz := fun s => by
    obtain ⟨P, hP⟩ := LinearMap.exists_leftInverse_of_injective
      (fderiv ℝ c.feature z.1 : (Fin c.dim → ℝ) →ₗ[ℝ] E)
      (LinearMap.ker_eq_bot.2 (c.injective_fderiv_feature _ hz))
    let T : E →L[ℝ] Fin n → ℝ := LinearMap.toContinuousLinearMap
      ((LinearMap.single ℝ (fun _ => ℝ) k.1).comp
        ((Fintype.linearCombination ℝ s.2).comp P))
    refine ⟨(fun j => if h : i ≤ j then s.1 ⟨j, h⟩ else 0, T), Prod.ext (funext fun j => ?_)
      (funext fun p => ?_)⟩
    · simp [j.2]
    · have hR : P (fderiv ℝ c.feature z.1 (Pi.single p 1)) = Pi.single p 1 :=
        LinearMap.congr_fun hP _
      simp only [LinearMap.coe_mk, AddHom.coe_mk, T, LinearMap.coe_toContinuousLinearMap',
        LinearMap.comp_apply, LinearMap.coe_single, hR]
      rw [Finset.sum_eq_single k (fun j _ hj => by
        rw [Pi.single_eq_of_ne (fun h => hj (Subtype.ext h)), mul_zero]) (by simp)]
      simp [normalised_self, Fintype.linearCombination_apply_single]

/-- The equations saying that a point of a piece lies in the fibre over the shared times and that
the moved derivative there kills the vector normalised at `k`. -/
def degenerateEquations (k : Fin c.dim) :
    PointEquations E (Fin n → ℝ) (Fin n → ℝ)
      ((Fin c.dim → ℝ) × ({j : Fin c.dim // j ≠ k} → ℝ)) ((Fin n → ℝ) × (Fin n → ℝ)) where
  domain := {z | z.1 ∈ c.domain}
  feature z := c.feature z.1
  base q := (c.times q.2.1 - q.1, fderiv ℝ c.times q.2.1 (normalised k q.2.2))
  response z :=
    { toFun := fun t => (t.1, t.2 (fderiv ℝ c.feature z.1 (normalised k z.2)))
      map_add' := fun t t' => by simp
      map_smul' := fun a t => by simp }
  contDiffAt_feature z hz := ((c.contDiffAt_feature hz).of_le (by simp)).comp z contDiffAt_fst
  contDiffAt_base y z hz := by
    have hv : ContDiffAt ℝ 1 (fun q : (Fin n → ℝ) × ((Fin c.dim → ℝ) ×
        ({j : Fin c.dim // j ≠ k} → ℝ)) => q.2.1) (y, z) := by fun_prop
    have hd : ContDiffAt ℝ 1 (fderiv ℝ c.times) z.1 :=
      (c.contDiffAt_times hz).fderiv_right (WithTop.coe_le_coe.2 le_top)
    exact ((((c.contDiffAt_times hz).of_le (by simp)).comp (y, z) hv).sub contDiffAt_fst).prodMk
      ((hd.comp (y, z) hv).clm_apply (contDiffAt_pi.2 fun p =>
        (contDiff_normalised k p).contDiffAt.comp (y, z) (by fun_prop)))
  contDiffAt_response z hz t := by
    have hd : ContDiffAt ℝ 1 (fderiv ℝ c.feature) z.1 :=
      (c.contDiffAt_feature hz).fderiv_right (WithTop.coe_le_coe.2 le_top)
    exact (contDiffAt_fst.comp (z, t) contDiffAt_snd).prodMk
      ((contDiffAt_snd.comp (z, t) contDiffAt_snd).clm_apply
        ((hd.comp (z, t) (by fun_prop : ContDiffAt ℝ 1 (fun q : ((Fin c.dim → ℝ) ×
            ({j : Fin c.dim // j ≠ k} → ℝ)) × ((Fin n → ℝ) × (E →L[ℝ] Fin n → ℝ)) => q.1.1)
            (z, t))).clm_apply (contDiffAt_pi.2 fun p =>
          (contDiff_normalised k p).contDiffAt.comp (z, t) (by fun_prop))))
  surjective_response z hz := fun s => by
    have hu : fderiv ℝ c.feature z.1 (normalised k z.2) ≠ 0 := fun h => by
      have h0 := c.injective_fderiv_feature _ hz (h.trans (map_zero _).symm)
      simpa [normalised_self] using congrFun h0 k
    obtain ⟨ℓ, hℓ⟩ := SeparatingDual.exists_eq_one (R := ℝ) hu
    exact ⟨(s.1, ℓ.smulRight s.2), by simp [hℓ]⟩

variable (E n)

/-- **Generic moves.** A finite-dimensional space of smooth perturbations such that, for countably
many pieces whose times are determined by their features and a smooth family of at most `l`
parameters, the apices of cones on it all whose points are generic moves are dense. -/
theorem exists_dense_isGenericMove (l : ℕ) :
    ∃ (K : ℕ) (ev : (Fin K → ℝ) →ₗ[ℝ] E → Fin n → ℝ),
      ContDiff ℝ ∞ (fun z : (Fin K → ℝ) × E => ev z.1 z.2) ∧
      ∀ {ι : Type} [Countable ι] (c : ι → Piece E n),
        (∀ a a', ∀ v ∈ (c a).domain, ∀ v' ∈ (c a').domain,
          (c a).feature v = (c a').feature v' → (c a).times v = (c a').times v') →
        ∀ (J : Type) [Fintype J], Fintype.card J ≤ l →
        ∀ g : (J → ℝ) → Fin K → ℝ, ContDiff ℝ 1 g →
          Dense {p | ∀ (w : J → ℝ) (θ : ℝ), θ ∈ Ioc (0 : ℝ) 1 →
            IsGenericMove c (ev (θ • p + (1 - θ) • g w))} := by
  obtain ⟨K₀, ev₀, hev₀, hjets₀⟩ :=
    CobordismLow.exists_finite_jets_surjective E (Fin n → ℝ) (n + l + 2)
  let π : (Fin (K₀ + 1) → ℝ) →ₗ[ℝ] Fin K₀ → ℝ := LinearMap.funLeft ℝ ℝ Fin.castSucc
  let L := n + l + 2
  have hev : ContDiff ℝ ∞ fun z : (Fin (K₀ + 1) → ℝ) × E => ev₀.comp π z.1 z.2 :=
    hev₀.comp (f := fun z : (Fin (K₀ + 1) → ℝ) × E => (π z.1, z.2))
      (((LinearMap.toContinuousLinearMap π).contDiff.comp contDiff_fst).prodMk contDiff_snd)
  refine ⟨K₀ + 1, ev₀.comp π, hev, fun {ι} _ c hsep J _ hJ g hg => ?_⟩
  have hjets : ∀ x : Fin L → E, Function.Injective x →
      ∀ (v : Fin L → Fin n → ℝ) (T : Fin L → E →L[ℝ] Fin n → ℝ),
      ∃ p, ∀ a, ev₀.comp π p (x a) = v a ∧ HasFDerivAt (ev₀.comp π p) (T a) (x a) :=
    fun x hx v T => by
      obtain ⟨p, hp⟩ := hjets₀ x hx v T
      have e : π (Fin.snoc p 0) = p := funext fun j => by simp [π, LinearMap.funLeft]
      exact ⟨Fin.snoc p 0, fun a => by rw [LinearMap.comp_apply, e]; exact hp a⟩
  let ιc := (i : Fin n) × (Fin L → {k : Fin n // i ≤ k}) × (Fin L → ι) ×
    {r : Fin L → ℚ // Function.Injective r}
  let Sc := fun (s : ιc) a => criticalEquations (c (s.2.2.1 a)) s.1 (s.2.1 a) (s.2.2.2.1 a)
  let ιd := Fin L → (a : ι) × Fin (c a).dim
  let Sd := fun (s : ιd) a => degenerateEquations (c (s a).1) (s a).2
  have hcard : ∀ {α : Type} [Fintype α] [DecidableEq α] (k : α),
      Fintype.card {j // j ≠ k} + 1 = Fintype.card α := fun {α} _ _ k => by
    rw [show Fintype.card {j // j ≠ k} = Fintype.card {j // ¬ j = k} from rfl,
      Fintype.card_subtype_compl, Fintype.card_subtype_eq]
    exact Nat.sub_add_cancel (Fintype.card_pos_iff.2 ⟨k⟩)
  have hcrit := dimH_jetSystem_lt (ev := ev₀.comp π) hev hjets K₀.succ_pos hg Sc fun s => by
    simp only [Module.finrank_prod, Module.finrank_pi_fintype, Module.finrank_self,
      Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one, Fintype.card_fin]
    have h : ∀ a, (c (s.2.2.1 a)).dim + Fintype.card {j : {j // s.1 ≤ j} // j ≠ s.2.1 a} + 1 =
        Fintype.card {j // s.1 ≤ j} + (c (s.2.2.1 a)).dim := fun a => by
      have := hcard (s.2.1 a); omega
    have hs := (Finset.sum_congr rfl fun a (_ : a ∈ (Finset.univ : Finset (Fin L))) => h a)
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, mul_one] at hs
    omega
  have hdeg := dimH_jetSystem_lt (ev := ev₀.comp π) hev hjets K₀.succ_pos hg Sd fun s => by
    simp only [Module.finrank_prod, Module.finrank_pi_fintype, Module.finrank_self,
      Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one, Fintype.card_fin]
    have h : ∀ a ∈ (Finset.univ : Finset (Fin L)),
        (c (s a).1).dim + Fintype.card {j // j ≠ (s a).2} + 1 ≤ n + n := fun a _ => by
      have := hcard (s a).2
      have := (c (s a).1).dim_le
      simp only [Fintype.card_fin] at *
      omega
    have hs := Finset.sum_le_sum h
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul] at hs
    omega
  have hbad := max_lt hcrit hdeg
  rw [← dimH_union] at hbad
  refine (dense_compl_of_dimH_lt_finrank (hbad.trans_eq (by simp))).mono fun p hp w θ hθ => ?_
  rw [mem_compl_iff, mem_union, not_or] at hp
  set f := ev₀.comp π (θ • p + (1 - θ) • g w) with hf
  have hfd : ∀ e, DifferentiableAt ℝ f e := differentiableAt_perturbation hev _
  refine ⟨fun y => ?_, fun i y => eq_empty_of_forall_notMem fun z hz => ?_⟩
  · let D := {e | ∃ a, ∃ v ∈ (c a).domain, (c a).feature v = e ∧ (c a).moved f v = y ∧
      ¬ Function.Injective (fderiv ℝ ((c a).moved f) v)}
    have hD : D.Finite := not_infinite.1 fun hinf => by
      let e := fun b : Fin L => hinf.natEmbedding (s := D) b.val
      choose a v hv he hy hker using fun b : Fin L => (e b).2
      have hk : ∀ b, ∃ (k : Fin (c (a b)).dim) (u : Fin (c (a b)).dim → ℝ),
          u k = 1 ∧ fderiv ℝ ((c (a b)).moved f) (v b) u = 0 := fun b => by
        have hb := hker b
        rw [injective_iff_map_eq_zero] at hb
        push Not at hb
        obtain ⟨u, hu0, hu⟩ := hb
        obtain ⟨k, hk⟩ := Function.ne_iff.1 hu
        exact ⟨k, (u k)⁻¹ • u, by simp [show u k ≠ 0 from hk],
          by rw [map_smul, hu0, smul_zero]⟩
      choose k u huk hu using hk
      refine hp.2 ⟨fun b => ⟨a b, k b⟩, y, w, θ, fun b => (v b, fun j => u b j.1), hθ.1.ne',
        hv, fun b b' hbb => ?_, fun b => ?_⟩
      · have hbb : (c (a b)).feature (v b) = (c (a b')).feature (v b') := hbb
        rw [he b, he b'] at hbb
        exact Fin.ext (hinf.natEmbedding.injective (Subtype.ext hbb))
      · have h1 := hy b
        have h2 := hu b
        rw [(c (a b)).fderiv_moved (hfd _) (hv b)] at h2
        simp only [Piece.moved] at h1
        refine Prod.ext ?_ ?_
        · simp only [Sd, degenerateEquations, jet, LinearMap.coe_mk, AddHom.coe_mk, Prod.fst_add,
            Prod.fst_zero, ← hf]
          rw [← h1]; abel
        · simp only [Sd, degenerateEquations, jet, LinearMap.coe_mk, AddHom.coe_mk, Prod.snd_add,
            Prod.snd_zero, ← hf, normalised_restrict _ (huk b)]
          exact h2
    refine ((countable_iUnion fun a => (((c a).countable_nondegenerate hfd y).image
      (c a).feature)).union hD.countable).mono ?_
    rintro e ⟨a, v, hv, rfl, hy⟩
    by_cases hinj : Function.Injective (fderiv ℝ ((c a).moved f) v)
    · exact Or.inl (mem_iUnion.2 ⟨a, v, ⟨hv, hy, hinj⟩, rfl⟩)
    · exact Or.inr ⟨a, v, hv, rfl, hy, hinj⟩
  · obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hz)
    obtain ⟨r, hr⟩ :=
      CobordismLow.Incidence.exists_injective_rat_Ioo L (by linarith : z - ε < z + ε)
    choose a v hv hi hy hns using fun b => hball (by
      rw [Real.ball_eq_Ioo]; exact hr b : (r.1 b : ℝ) ∈ Metric.ball z ε)
    have hk : ∀ b, ∃ (k : {k : Fin n // i ≤ k}) (lam : {j : Fin n // i ≤ j} → ℝ), lam k = 1 ∧
        ∀ u, ∑ j, lam j * fderiv ℝ ((c (a b)).moved f) (v b) u j.1 = 0 := fun b => by
      let T : (Fin (c (a b)).dim → ℝ) →ₗ[ℝ] {j : Fin n // i ≤ j} → ℝ :=
        (LinearMap.funLeft ℝ ℝ Subtype.val).comp
          (fderiv ℝ ((c (a b)).moved f) (v b) : (Fin (c (a b)).dim → ℝ) →ₗ[ℝ] Fin n → ℝ)
      have hT : LinearMap.range T < ⊤ := lt_top_iff_ne_top.2 fun htop => hns b fun w' => by
        obtain ⟨u, hu⟩ := LinearMap.range_eq_top.1 htop fun j => w' j.1
        exact ⟨u, fun j hj => congrFun hu ⟨j, hj⟩⟩
      obtain ⟨φ, hφ0, hφ⟩ := Submodule.exists_le_ker_of_lt_top _ hT
      let lam : {j : Fin n // i ≤ j} → ℝ := fun j => φ (Pi.single j 1)
      have hsum : ∀ q, φ q = ∑ j, q j * lam j := fun q => by
        conv_lhs => rw [pi_eq_sum_univ' q]
        simp [lam]
      obtain ⟨k, hk⟩ : ∃ k, lam k ≠ 0 := by
        by_contra h
        push Not at h
        exact hφ0 (LinearMap.ext fun q => by simp [hsum, h])
      refine ⟨k, (lam k)⁻¹ • lam, by simp [hk], fun u => ?_⟩
      have h0 : φ (T u) = 0 := LinearMap.mem_ker.1 (hφ (LinearMap.mem_range_self T u))
      rw [hsum] at h0
      calc ∑ j, ((lam k)⁻¹ • lam) j * fderiv ℝ ((c (a b)).moved f) (v b) u j.1
          = (lam k)⁻¹ * ∑ j, T u j * lam j := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            simp only [T, Pi.smul_apply, smul_eq_mul, LinearMap.comp_apply,
              LinearMap.funLeft_apply, ContinuousLinearMap.coe_coe]
            ring
        _ = 0 := by rw [h0, mul_zero]
    choose k lam hlam hd using hk
    refine hp.1 ⟨⟨i, k, a, r⟩, y, w, θ, fun b => (v b, fun j => lam b j.1), hθ.1.ne', hv,
      fun b b' hbb => ?_, fun b => ?_⟩
    · have hbb : (c (a b)).feature (v b) = (c (a b')).feature (v b') := hbb
      have htimes := hsep _ _ _ (hv b) _ (hv b') hbb
      have h := hi b
      rw [Piece.moved, htimes, hbb, ← Piece.moved, hi b'] at h
      exact (r.2 (Rat.cast_injective h)).symm
    · refine Prod.ext (funext fun j => ?_) (funext fun q => ?_)
      · simp only [Sc, criticalEquations, jet, LinearMap.coe_mk, AddHom.coe_mk, Prod.fst_add,
          Prod.fst_zero, Pi.add_apply, Pi.zero_apply, ← hf]
        by_cases h : j.1 = i
        · have := hi b
          simp only [Piece.moved, Pi.add_apply, ← h] at this
          rw [if_pos h]; linarith
        · have := hy b j.1 (lt_of_le_of_ne j.2 (Ne.symm h))
          simp only [Piece.moved, Pi.add_apply] at this
          rw [if_neg h]; linarith
      · simp only [Sc, criticalEquations, jet, LinearMap.coe_mk, AddHom.coe_mk, Prod.snd_add,
          Prod.snd_zero, Pi.add_apply, Pi.zero_apply, ← hf, normalised_restrict _ (hlam b)]
        refine Eq.trans ?_ (hd b (Pi.single q 1))
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [(c (a b)).fderiv_moved (hfd _) (hv b), Pi.add_apply]
        ring

end CobordismSingularities.Generic
