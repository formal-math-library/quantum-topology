/-
Transport of orientations of borders patched from the borders of two pieces.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.NormalForm.PatchSign
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Assembly.GluingTransport
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Assembly.Transported
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Varying
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Homotopy

/-!
# Transport of patched borders

Along two paths of operators of pieces and a path of patched wholes, the borders of the pieces are
lifted to the whole by maps of the vectors that may move along the path.  For fine patchings the
appended lifts frame, and they are transported by the product of the two transported signs and the
sign of reordering the ends.

## Main definitions

* `FarFloer.Signs.IsSteadyOn`: a continuous path of framings with fixed equations.
* `FarFloer.Signs.Patching.IsLifting`: maps that make borders of a piece blocks of the whole.

## Main results

* `FarFloer.Signs.transportSign_of_steady_parts`: the sign of a subdivision into steady parts.
* `FarFloer.Signs.Patching.exists_transportSign_append`: the transport of patched borders.
-/

open Set Filter Topology SingularInstanton FloerAnalysis FloerAnalysis.Orientation
open ContinuousLinearMap (IsFredholm)

noncomputable section

namespace FarFloer.Signs

variable {U V : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup V] [Module ℝ V]
  {U0 : Submodule ℝ U} {T0 : Submodule ℝ V} {Q0 : Set (U → ℝ)} {W E : Type*}
  [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Two framings of one map have indices of one parity. -/
theorem neg_one_pow_level_eq {D : U → V} (hD : IsLinearMap ℝ fun u : U0 => D u) {u v : Border U V}
    (hu : u.IsFraming D U0 T0 Q0) (hv : v.IsFraming D U0 T0 Q0) :
    (-1 : ℤ) ^ (u.m + u.n) = (-1) ^ (v.m + v.n) := by
  have h := Border.IsFraming.index_eq (U0 := U0) (T0 := T0) hD hu hv
  rcases Nat.le_total u.m v.m with h' | h'
  · rw [show v.m + v.n = u.m + u.n + 2 * (v.m - u.m) by omega, pow_add _ _ (2 * _), pow_mul]
    simp
  · rw [show u.m + u.n = v.m + v.n + 2 * (u.m - v.m) by omega, pow_add _ _ (2 * _), pow_mul]
    simp

/-- Something found on every part of a uniform subdivision is found on every part of a finer
one. -/
theorem exists_of_refinement {α : Type*} {P : α → ℝ → Prop} {A B M : ℕ}
    (hM : (A + 1) * (B + 1) = M + 1)
    (h : ∀ j : Fin (A + 1), ∃ g, ∀ τ ∈ Icc ((j : ℝ) / (A + 1)) (((j : ℝ) + 1) / (A + 1)), P g τ)
    (i : Fin (M + 1)) : ∃ g, ∀ τ ∈ uniformPart M i, P g τ := by
  have hi : (i : ℕ) < (A + 1) * (B + 1) := i.isLt.trans_eq hM.symm
  have e : (A + 1) * (B + 1) = M + 1 := hM
  obtain ⟨g, hg⟩ := h ⟨(i : ℕ) / (B + 1), Nat.div_lt_of_lt_mul (hi.trans_eq (mul_comm _ _))⟩
  refine ⟨g, fun τ hτ => hg τ (Icc_subset_Icc ?_ ?_ hτ)⟩
  · simp only [uniformNode, Fin.val_castSucc]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have := Nat.mul_le_mul_right (A + 1) (Nat.div_mul_le_self (i : ℕ) (B + 1))
    exact_mod_cast (show (i : ℕ) / (B + 1) * (M + 1) ≤ (i : ℕ) * (A + 1) from
      le_of_eq_of_le (by rw [mul_assoc, mul_comm (B + 1), e]) this)
  · simp only [uniformNode, Fin.val_succ]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h' := Nat.lt_mul_div_succ (i : ℕ) (show 0 < B + 1 by omega)
    exact_mod_cast (show ((i : ℕ) + 1) * (A + 1) ≤ ((i : ℕ) / (B + 1) + 1) * (M + 1) by
      nlinarith)

/-- Framings of the maps `D τ`, `τ ∈ S`, whose equations do not move and whose vectors move
continuously. -/
def IsSteadyOn (R : Realisation U0 T0 Q0 W E) (D : ℝ → U → V) (S : Set ℝ)
    (G : ℝ → Border U V) : Prop :=
  ∃ (m n : ℕ) (ψ : ℝ → Fin m → V) (Q : U → Fin n → ℝ) (M : Matrix (Fin n) (Fin m) ℝ)
    (e : ℝ → Fin m → E) (ℓ : Fin n → W →L[ℝ] ℝ), ContinuousOn e S ∧
    (∀ i, ∀ u : U0, Q u i = ℓ i (R.emb u)) ∧
    ∀ τ ∈ S, G τ = (⟨m, n, ψ τ, Q, M⟩ : Border U V) ∧ (G τ).IsFraming (D τ) U0 T0 Q0 ∧
      ∀ j (h : ψ τ j ∈ T0), e τ j = R.tgt ⟨ψ τ j, h⟩

variable {R : Realisation U0 T0 Q0 W E} {D : ℝ → U → V} {L : ℝ → W →L[ℝ] E}
  [CompleteSpace W] [CompleteSpace E]

/-- A steady path transports with the sign one. -/
theorem IsSteadyOn.transportSign {G : ℝ → Border U V} {a b : ℝ} (h : IsSteadyOn R D (Icc a b) G)
    (hab : a ≤ b) (hR : ∀ τ ∈ Icc a b, R.Realises (D τ) (L τ))
    (hL : ∀ τ ∈ Icc a b, IsFredholm (L τ)) (hc : ContinuousOn L (Icc a b)) :
    TransportSign (fun t => D (a + t * (b - a))) (U0 : Set U) T0 Q0 (G a) (G b) 1 := by
  obtain ⟨m, n, ψ, Q, M, e, ℓ, he, hℓ, hG⟩ := h
  have hm : MapsTo (fun t : ℝ => a + t * (b - a)) (Icc 0 1) (Icc a b) := fun t ht =>
    ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩
  have hγ : ContinuousOn (fun t : ℝ => a + t * (b - a)) (Icc 0 1) :=
    (continuous_const.add (continuous_id.mul continuous_const)).continuousOn
  have key := R.transportSign_of_varying (Dt := fun t => D (a + t * (b - a)))
    (Lt := fun t => L (a + t * (b - a))) (ψ := fun t => ψ (a + t * (b - a))) (Q := fun _ => Q)
    (M := fun _ => M) (eψ := fun t => e (a + t * (b - a))) (ℓ := fun _ => ℓ)
    (fun t ht => hR _ (hm ht)) (fun t ht => hL _ (hm ht)) (hc.comp hγ hm)
    (fun t ht => by
      obtain ⟨e₁, e₂, -⟩ := hG _ (hm ht)
      exact e₁ ▸ e₂)
    (fun t ht j hj => (hG _ (hm ht)).2.2 j hj) (he.comp hγ hm) (fun _ _ => hℓ) continuousOn_const
    continuousOn_const
  simp only [zero_mul, add_zero, one_mul, add_sub_cancel] at key
  rwa [(hG a (left_mem_Icc.2 hab)).1, (hG b (right_mem_Icc.2 hab)).1]

/-- **The sign of a subdivision into steady parts.** -/
theorem transportSign_of_steady_parts (hR : ∀ τ ∈ Icc (0 : ℝ) 1, R.Realises (D τ) (L τ))
    (hL : ∀ τ ∈ Icc (0 : ℝ) 1, IsFredholm (L τ)) (hc : ContinuousOn L (Icc 0 1)) {N : ℕ}
    {G : Fin (N + 1) → ℝ → Border U V} (hG : ∀ i, IsSteadyOn R D (uniformPart N i) (G i))
    {f₀ f₁ : Border U V} (hf₀ : f₀.IsFraming (D 0) U0 T0 Q0)
    (hf₁ : f₁.IsFraming (D 1) U0 T0 Q0) :
    TransportSign D (U0 : Set U) T0 Q0 f₀ f₁
      (relSign (D 0) (U0 : Set U) T0 Q0 f₀ (G 0 0) *
        (∏ i : Fin N, relSign (D (uniformNode N i.succ.castSucc)) (U0 : Set U) T0 Q0
          (G i.castSucc (uniformNode N i.succ.castSucc))
          (G i.succ (uniformNode N i.succ.castSucc))) *
        relSign (D 1) (U0 : Set U) T0 Q0 (G (Fin.last N) 1) f₁) := by
  let node : ℕ → ℝ := fun k => (k : ℝ) / (N + 1)
  have hpos : (0 : ℝ) < N + 1 := by positivity
  have hnode : ∀ k ≤ N + 1, node k ∈ Icc (0 : ℝ) 1 := fun k hk =>
    ⟨by positivity, (div_le_one hpos).2 (by exact_mod_cast hk)⟩
  have hmono : ∀ k, node k ≤ node (k + 1) := fun k =>
    div_le_div_of_nonneg_right (by push_cast; linarith) hpos.le
  have hn0 : node 0 = 0 := by simp [node]
  have hn1 : node (N + 1) = 1 := by simp [node, div_self hpos.ne']
  have hpart : ∀ k (hk : k < N + 1), uniformPart N ⟨k, hk⟩ = Icc (node k) (node (k + 1)) :=
    fun k hk => by simp [uniformPart, uniformNode, node]
  have hsub : ∀ k, k < N + 1 → Icc (node k) (node (k + 1)) ⊆ Icc 0 1 := fun k hk =>
    Icc_subset_Icc (hnode k hk.le).1 (hnode (k + 1) hk).2
  have hlin : ∀ k ≤ N + 1, IsLinearMap ℝ fun u : U0 => D (node k) u := fun k hk =>
    (hR _ (hnode k hk)).isLinearMap
  have hfr : ∀ k (hk : k < N + 1), ∀ τ ∈ Icc (node k) (node (k + 1)),
      (G ⟨k, hk⟩ τ).IsFraming (D τ) U0 T0 Q0 := fun k hk τ hτ => by
    obtain ⟨_, _, _, _, _, _, _, -, -, h⟩ := hG ⟨k, hk⟩
    exact (h τ (hpart k hk ▸ hτ)).2.1
  -- a part is transported by the sign one
  have hsteady : ∀ k (hk : k < N + 1),
      TransportSign (fun t => D (node k + t * (node (k + 1) - node k))) (U0 : Set U) T0 Q0
        (G ⟨k, hk⟩ (node k)) (G ⟨k, hk⟩ (node (k + 1))) 1 := fun k hk =>
    IsSteadyOn.transportSign (L := L) (by simpa [hpart k hk] using hG ⟨k, hk⟩) (hmono k)
      (fun τ hτ => hR τ (hsub k hk hτ)) (fun τ hτ => hL τ (hsub k hk hτ)) (hc.mono (hsub k hk))
  let r : ℕ → ℤ := fun k => if h : k < N then relSign (D (node (k + 1))) (U0 : Set U) T0 Q0
    (G ⟨k, by omega⟩ (node (k + 1))) (G ⟨k + 1, by omega⟩ (node (k + 1))) else 1
  -- the paths up to the nodes
  have hupto : ∀ k (hk : k < N + 1), TransportSign (fun t => D (t * node (k + 1)))
      (U0 : Set U) T0 Q0 f₀ (G ⟨k, hk⟩ (node (k + 1)))
      (relSign (D 0) (U0 : Set U) T0 Q0 f₀ (G 0 0) * ∏ i ∈ Finset.range k, r i) := by
    intro k
    induction k with
    | zero =>
      intro hk
      have h := hsteady 0 hk
      simp only [hn0, zero_add, sub_zero] at h
      have h' := transportSign_change_left (g := f₀) (by simpa [hn0] using hlin 0 (by omega))
        (by simpa using hf₀)
        (by simpa [hn0] using hfr 0 hk 0 (by rw [hn0]; exact left_mem_Icc.2 (hn0 ▸ hmono 0))) h
      simpa using h'
    | succ k ih =>
      intro hk
      have hk' : k < N + 1 := by omega
      set a := node (k + 1)
      set b := node (k + 1 + 1)
      have haI := hnode (k + 1) hk'
      have hbI := hnode (k + 1 + 1) hk
      have ha₀ : (G ⟨k, hk'⟩ a).IsFraming (D a) U0 T0 Q0 :=
        hfr k hk' a (right_mem_Icc.2 (hmono k))
      have ha₁ : (G ⟨k + 1, hk⟩ a).IsFraming (D a) U0 T0 Q0 :=
        hfr (k + 1) hk a (left_mem_Icc.2 (hmono _))
      have h₁ := transportSign_change_right (g := G ⟨k + 1, hk⟩ a)
        (by simpa using hlin (k + 1) hk') (by simpa using ha₀) (by simpa using ha₁) (ih hk')
      simp only [one_mul] at h₁
      have ht := TransportSign.trans (D := fun t => D (t * a))
        (D' := fun t => D (a + t * (b - a))) (by simpa using hlin (k + 1) hk') (by simp)
        (by simpa using ha₁) h₁ (hsteady (k + 1) hk)
      obtain ⟨s, hs⟩ := R.exists_transportSign (Dt := fun t => D (t * b))
        (Lt := fun t => L (t * b))
        (fun t ht => hR _ ⟨mul_nonneg ht.1 hbI.1, mul_le_one₀ ht.2 hbI.1 hbI.2⟩)
        (fun t ht => hL _ ⟨mul_nonneg ht.1 hbI.1, mul_le_one₀ ht.2 hbI.1 hbI.2⟩)
        (hc.comp (continuous_id.mul continuous_const).continuousOn
          fun t ht => ⟨mul_nonneg ht.1 hbI.1, mul_le_one₀ ht.2 hbI.1 hbI.2⟩)
        f₀ (G ⟨k + 1, hk⟩ b)
      have hcont : Continuous fun t : ℝ =>
          if t ≤ 1 / 2 then 2 * t * a else a + (2 * t - 1) * (b - a) :=
        Continuous.if_le (by fun_prop) (by fun_prop) continuous_id continuous_const fun t ht => by
          subst ht
          ring
      have e : s = _ := R.transportSign_eq_of_convex (convex_Icc (0 : ℝ) 1) hR hL hc
        (γ₀ := fun t => t * b)
        (γ₁ := fun t => if t ≤ 1 / 2 then 2 * t * a else a + (2 * t - 1) * (b - a))
        (continuous_id.mul continuous_const).continuousOn hcont.continuousOn
        (fun t ht => ⟨mul_nonneg ht.1 hbI.1, mul_le_one₀ ht.2 hbI.1 hbI.2⟩)
        (fun t ht => by
          dsimp only
          split
          · exact ⟨mul_nonneg (by linarith [ht.1]) haI.1,
              mul_le_one₀ (by linarith) haI.1 haI.2⟩
          · exact Convex.add_smul_sub_mem (convex_Icc _ _) haI hbI
              (t := 2 * t - 1) ⟨by linarith, by linarith [ht.2]⟩)
        (by norm_num) (by norm_num) (f0 := f₀) (f1 := G ⟨k + 1, hk⟩ b) (by simpa using hf₀)
        (by simpa using hfr (k + 1) hk b (right_mem_Icc.2 (hmono _))) hs
        (transportSign_congr (fun t _ u _ => by split <;> rfl) ht)
      rw [e, mul_one] at hs
      have hr : r k = relSign (D a) (U0 : Set U) T0 Q0 (G ⟨k, hk'⟩ a) (G ⟨k + 1, hk⟩ a) :=
        dif_pos (by omega)
      rw [Finset.prod_range_succ, hr, ← mul_assoc]
      exact hs
  have h := hupto N (by omega)
  simp only [hn1, mul_one] at h
  have hlast : (G (Fin.last N) 1).IsFraming (D 1) U0 T0 Q0 :=
    hfr N (by omega) 1 (hn1 ▸ right_mem_Icc.2 (hmono N))
  have h' := transportSign_change_right (g := f₁) (by simpa [hn1] using hlin (N + 1) le_rfl)
    hlast hf₁ h
  rw [Finset.prod_range] at h'
  convert h' using 3
  refine Finset.prod_congr rfl fun i _ => ?_
  have e₁ : uniformNode N i.succ.castSucc = node ((i : ℕ) + 1) := by
    simp [uniformNode, node]
  simp only [r, dif_pos i.isLt, e₁]
  rfl

namespace Patching

variable {X X' Y Y' : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup X'] [NormedSpace ℝ X'] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup Y'] [NormedSpace ℝ Y']
  {U0₁ : Submodule ℝ U} {T0₁ : Submodule ℝ V} {Q0₁ : Set (U → ℝ)}
  {U0₂ : Submodule ℝ U} {T0₂ : Submodule ℝ V} {Q0₂ : Set (U → ℝ)}

/-- The maps `F T τ` of vectors and `G T` of unknowns make every border of the first piece a block
of the whole up to every error, for late `T`, with vectors that move continuously in `τ`. -/
def IsLifting (P : ℝ → ℝ → Patching X X' W Y Y' E) (R₁ : Realisation U0₁ T0₁ Q0₁ X Y)
    (R : Realisation U0 T0 Q0 W E) (F : ℝ → ℝ → V → V) (G : ℝ → U → U) : Prop :=
  ∀ (m n : ℕ) (ψ : Fin m → V) (Q : U → Fin n → ℝ), (∀ j, ψ j ∈ T0₁) →
    (∀ i, (fun u => Q u i) ∈ Q0₁) →
    ∃ ℓ : Fin n → X →L[ℝ] ℝ, (∀ i, ∀ u : U0₁, Q u i = ℓ i (R₁.emb u)) ∧
      ∀ δ > 0, ∀ᶠ T in atTop, ∃ (ℓG : Fin n → W →L[ℝ] ℝ) (e : ℝ → Fin m → E),
        ContinuousOn e (Icc 0 1) ∧ ∀ τ ∈ Icc (0 : ℝ) 1,
          (P T τ).IsBorderBlock R₁ R ψ ℓ (fun j => F T τ (ψ j)) (fun u => Q (G T u)) ℓG δ ∧
          ∀ j (h : F T τ (ψ j) ∈ T0), e τ j = R.tgt ⟨F T τ (ψ j), h⟩

omit [CompleteSpace W] [CompleteSpace E] in
/-- A larger error is allowed too. -/
theorem IsPatched.mono {P : Patching X X' W Y Y' E} {A : W →L[ℝ] E} {A₁ : X →L[ℝ] Y}
    {A₂ : X' →L[ℝ] Y'} {c η η' : ℝ} (h : P.IsPatched A A₁ A₂ c η) (hη : η ≤ η') :
    P.IsPatched A A₁ A₂ c η' :=
  ⟨h.one_le, h.cutW_le, h.resW_le, h.resE_le,
    fun x => (h.ins x).trans (mul_le_mul_of_nonneg_right hη (norm_nonneg x)),
    fun x => (h.ins' x).trans (mul_le_mul_of_nonneg_right hη (norm_nonneg x)),
    fun x => (h.res x).trans (mul_le_mul_of_nonneg_right hη (norm_nonneg x)),
    fun x => (h.res' x).trans (mul_le_mul_of_nonneg_right hη (norm_nonneg x))⟩

/-- The bordered extensions of framed maps of a compact family have bounded inverses. -/
theorem exists_equiv_bound [CompleteSpace X] [CompleteSpace Y]
    {R₁ : Realisation U0₁ T0₁ Q0₁ X Y} {D₁ : ℝ → U → V} {L₁ : ℝ → X →L[ℝ] Y} {K : Set ℝ}
    (hK : IsCompact K) (hR₁ : ∀ τ ∈ K, R₁.Realises (D₁ τ) (L₁ τ))
    (hL₁ : ∀ τ ∈ K, IsFredholm (L₁ τ)) (hc₁ : ContinuousOn L₁ K) {u : Border U V}
    (hψ : ∀ j, u.ψ j ∈ T0₁) (hQ : ∀ i, (fun x => u.Q x i) ∈ Q0₁)
    {ℓ : Fin u.n → X →L[ℝ] ℝ} (hℓ : ∀ i, ∀ x : U0₁, u.Q x i = ℓ i (R₁.emb x))
    (hu : ∀ τ ∈ K, u.IsFraming (D₁ τ) U0₁ T0₁ Q0₁) :
    ∃ C : ℝ, ∀ τ ∈ K, ∃ a : (X × (Fin u.m → ℝ)) ≃L[ℝ] Y × (Fin u.n → ℝ),
      (∀ x, a x = bordered (L₁ τ) (fun j => R₁.tgt ⟨u.ψ j, hψ j⟩) ℓ u.M x) ∧
        ‖(a.symm : Y × (Fin u.n → ℝ) →L[ℝ] X × (Fin u.m → ℝ))‖ ≤ C := by
  have hbij : ∀ τ ∈ K, Function.Bijective
      (bordered (L₁ τ) (fun j => R₁.tgt ⟨u.ψ j, hψ j⟩) ℓ u.M) := fun τ hτ =>
    (R₁.isFraming_iff (hR₁ τ hτ) (hL₁ τ hτ) u hψ hQ ℓ hℓ).1 (hu τ hτ)
  obtain ⟨C, hC0, hC⟩ := exists_bound_of_bijective hK
    ((continuous_bordered (fun j => R₁.tgt ⟨u.ψ j, hψ j⟩) ℓ u.M).comp_continuousOn hc₁) hbij
  refine ⟨C, fun τ hτ => ?_⟩
  obtain ⟨a, ha⟩ := exists_equiv_of_isFraming R₁ (hR₁ τ hτ) (hL₁ τ hτ) (hu τ hτ) hℓ
  refine ⟨a, ha, ContinuousLinearMap.opNorm_le_bound _ hC0 fun y => ?_⟩
  have h := hC τ hτ (a.symm y)
  rwa [Function.comp_apply, ← ha, a.apply_symm_apply] at h

variable [CompleteSpace X] [CompleteSpace Y] [CompleteSpace X'] [CompleteSpace Y']

/-- **Transport of patched borders.**  The lengths may be restricted to those of a finer filter,
along which alone the wholes need to be given. -/
theorem exists_transportSign_append {l : Filter ℝ} (hQ0 : (fun _ => (0 : ℝ)) ∈ Q0)
    (hQ0₁ : (fun _ => (0 : ℝ)) ∈ Q0₁) (hQ0₂ : (fun _ => (0 : ℝ)) ∈ Q0₂)
    {R₁ : Realisation U0₁ T0₁ Q0₁ X Y} {R₂ : Realisation U0₂ T0₂ Q0₂ X' Y'}
    {R : Realisation U0 T0 Q0 W E} {P : ℝ → ℝ → Patching X X' W Y Y' E} {c : ℝ}
    {D₁ : ℝ → U → V} {L₁ : ℝ → X →L[ℝ] Y} {D₂ : ℝ → U → V} {L₂ : ℝ → X' →L[ℝ] Y'}
    {D : ℝ → ℝ → U → V} {L : ℝ → ℝ → W →L[ℝ] E}
    (hR₁ : ∀ τ ∈ Icc (0 : ℝ) 1, R₁.Realises (D₁ τ) (L₁ τ) ∧ IsFredholm (L₁ τ))
    (hc₁ : ContinuousOn L₁ (Icc 0 1))
    (hR₂ : ∀ τ ∈ Icc (0 : ℝ) 1, R₂.Realises (D₂ τ) (L₂ τ) ∧ IsFredholm (L₂ τ))
    (hc₂ : ContinuousOn L₂ (Icc 0 1))
    (hR : ∀ᶠ T in l, (∀ τ ∈ Icc (0 : ℝ) 1, R.Realises (D T τ) (L T τ) ∧ IsFredholm (L T τ)) ∧
      ContinuousOn (L T) (Icc 0 1))
    (hP : ∀ ε > 0, ∀ᶠ T in l, ∀ τ ∈ Icc (0 : ℝ) 1,
      (P T τ).IsPatched (L T τ) (L₁ τ) (L₂ τ) c ε)
    {F₁ : ℝ → ℝ → V → V} {G₁ : ℝ → U → U} (hF₁ : IsLifting P R₁ R F₁ G₁)
    {F₂ : ℝ → ℝ → V → V} {G₂ : ℝ → U → U}
    (hF₂ : IsLifting (fun T τ => (P T τ).swap) R₂ R F₂ G₂)
    {f b : Border U V} {f' b' : Border U V}
    (hf : f.IsFraming (D₁ 0) U0₁ T0₁ Q0₁) (hb : b.IsFraming (D₁ 1) U0₁ T0₁ Q0₁)
    (hf' : f'.IsFraming (D₂ 0) U0₂ T0₂ Q0₂) (hb' : b'.IsFraming (D₂ 1) U0₂ T0₂ Q0₂) {σ σ' : ℤ}
    (hσ : TransportSign D₁ (U0₁ : Set U) T0₁ Q0₁ f b σ)
    (hσ' : TransportSign D₂ (U0₂ : Set U) T0₂ Q0₂ f' b' σ') (hl : l ≤ atTop := by exact le_rfl) :
    ∀ᶠ T in l,
      TransportSign (D T) (U0 : Set U) T0 Q0
          ((f.transport (F₁ T 0) (G₁ T)).append (f'.transport (F₂ T 0) (G₂ T)))
          ((b.transport (F₁ T 1) (G₁ T)).append (b'.transport (F₂ T 1) (G₂ T)))
          ((-1) ^ (f.m * (f'.m + f'.n) + b.m * (b'.m + b'.n)) * σ * σ') ∧
        ((f.transport (F₁ T 0) (G₁ T)).append (f'.transport (F₂ T 0) (G₂ T))).IsFraming
          (D T 0) U0 T0 Q0 ∧
        ((b.transport (F₁ T 1) (G₁ T)).append (b'.transport (F₂ T 1) (G₂ T))).IsFraming
          (D T 1) U0 T0 Q0 := by
  obtain ⟨N, g, g', hg⟩ : ∃ (N : ℕ) (g : Fin (N + 1) → Border U V)
      (g' : Fin (N + 1) → Border U V), ∀ i, ∀ τ ∈ uniformPart N i,
        (g i).IsFraming (D₁ τ) U0₁ T0₁ Q0₁ ∧ (g' i).IsFraming (D₂ τ) U0₂ T0₂ Q0₂ := by
    obtain ⟨N₁, h₁⟩ := R₁.exists_subdivision (fun τ hτ => (hR₁ τ hτ).1)
      (fun τ hτ => (hR₁ τ hτ).2) hc₁
    obtain ⟨N₂, h₂⟩ := R₂.exists_subdivision (fun τ hτ => (hR₂ τ hτ).1)
      (fun τ hτ => (hR₂ τ hτ).2) hc₂
    obtain ⟨M, hM⟩ : ∃ M, (N₁ + 1) * (N₂ + 1) = M + 1 :=
      ⟨_, (Nat.succ_pred (by simp)).symm⟩
    choose g hg using exists_of_refinement hM h₁
    choose g' hg' using exists_of_refinement ((mul_comm _ _).trans hM) h₂
    exact ⟨M, g, g', fun i τ hτ => ⟨hg i τ hτ, hg' i τ hτ⟩⟩
  let lift : ℝ → ℝ → Border U V → Border U V → Border U V := fun T τ u u' =>
    Border.append ⟨u.m, u.n, fun j => F₁ T τ (u.ψ j), fun x => u.Q (G₁ T x), u.M⟩
      ⟨u'.m, u'.n, fun j => F₂ T τ (u'.ψ j), fun x => u'.Q (G₂ T x), u'.M⟩
  obtain ⟨hn0, hn1, hnm, hnI⟩ := uniformNode_spec N
  have hlast : (Fin.last N).succ = Fin.last (N + 1) := Fin.succ_last N
  have hfr := hg 0 0 ⟨le_of_eq (by simp [hn0]), (hnI _).1⟩
  have hlr := hg (Fin.last N) 1 ⟨(hnI _).2, le_of_eq (by rw [hlast, hn1])⟩
  have hnode : ∀ i : Fin N, uniformNode N i.succ.castSucc ∈ uniformPart N i.castSucc ∧
      uniformNode N i.succ.castSucc ∈ uniformPart N i.succ := fun i =>
    ⟨⟨hnm.monotone (Fin.castSucc_le_castSucc_iff.2 Fin.castSucc_lt_succ.le),
      le_of_eq (by rw [Fin.succ_castSucc])⟩, le_rfl, hnm.monotone Fin.castSucc_lt_succ.le⟩
  have steady : ∀ K ⊆ Icc (0 : ℝ) 1, IsCompact K → ∀ u u',
      (∀ τ ∈ K, u.IsFraming (D₁ τ) U0₁ T0₁ Q0₁ ∧ u'.IsFraming (D₂ τ) U0₂ T0₂ Q0₂) →
      ∀ᶠ T in l, IsSteadyOn R (D T) K fun τ => lift T τ u u' := by
    intro K hK hKc u u' hu
    obtain ⟨m, n, ψ, Q, M⟩ := u
    obtain ⟨m', n', ψ', Q', M'⟩ := u'
    rcases K.eq_empty_or_nonempty with rfl | ⟨τ₀, hτ₀⟩
    · exact Eventually.of_forall fun _ => ⟨0, 0, fun _ => 0, fun _ => 0, 0, fun _ => 0, fun _ => 0,
        continuousOn_empty _, fun i => i.elim0, fun τ hτ => absurd hτ (notMem_empty τ)⟩
    obtain ⟨ℓ, hℓ, hblk⟩ := hF₁ m n ψ Q (hu τ₀ hτ₀).1.1 (hu τ₀ hτ₀).1.2.1
    obtain ⟨ℓ', hℓ', hblk'⟩ := hF₂ m' n' ψ' Q' (hu τ₀ hτ₀).2.1 (hu τ₀ hτ₀).2.2.1
    obtain ⟨C, hC⟩ := exists_equiv_bound (R₁ := R₁) (D₁ := D₁) hKc
      (fun τ hτ => (hR₁ τ (hK hτ)).1) (fun τ hτ => (hR₁ τ (hK hτ)).2) (hc₁.mono hK)
      (hu τ₀ hτ₀).1.1 (hu τ₀ hτ₀).1.2.1 hℓ (fun τ hτ => (hu τ hτ).1)
    obtain ⟨C', hC'⟩ := exists_equiv_bound (R₁ := R₂) (D₁ := D₂) hKc
      (fun τ hτ => (hR₂ τ (hK hτ)).1) (fun τ hτ => (hR₂ τ (hK hτ)).2) (hc₂.mono hK)
      (hu τ₀ hτ₀).2.1 (hu τ₀ hτ₀).2.2.1 hℓ' (fun τ hτ => (hu τ hτ).2)
    set M₀ := max (max C C') 0
    obtain ⟨θ, hθ, hsmall⟩ := exists_pos_forall_mul_lt
      (K := 2 * |c| * M₀ * (1 + (m : ℝ) + m'))
      (mul_nonneg (mul_nonneg (by positivity) (le_max_right _ _)) (by positivity))
      (show (0 : ℝ) < 1 / 2 by norm_num)
    filter_upwards [hR, hP θ hθ, (hblk θ hθ).filter_mono hl, (hblk' θ hθ).filter_mono hl]
      with T hT hPT ⟨ℓG, e, he, hb⟩
      ⟨ℓG', e', he', hb'⟩
    refine ⟨m + m', n + n',
      fun τ => Fin.append (fun j => F₁ T τ (ψ j)) fun j => F₂ T τ (ψ' j),
      fun x => Fin.append (Q (G₁ T x)) (Q' (G₂ T x)), _, fun τ => Fin.append (e τ) (e' τ),
      Fin.append ℓG ℓG', continuousOn_pi.2 fun j => ?_, fun i x => ?_,
      fun τ hτ => ⟨rfl, ?_, fun j h => ?_⟩⟩
    · induction j using Fin.addCases with
      | left j => simpa using (continuousOn_pi.1 he j).mono hK
      | right j => simpa using (continuousOn_pi.1 he' j).mono hK
    · induction i using Fin.addCases with
      | left i => simpa using (hb τ₀ (hK hτ₀)).1.forms_eq i x
      | right i => simpa using (hb' τ₀ (hK hτ₀)).1.forms_eq i x
    · obtain ⟨a, ha, han⟩ := hC τ hτ
      obtain ⟨a', ha', han'⟩ := hC' τ hτ
      have hbτ := (hb τ (hK hτ)).1
      have hbτ' := (hb' τ (hK hτ)).1
      exact isFraming_append R (hT.1 τ (hK hτ)).1 (hT.1 τ (hK hτ)).2 (hPT τ (hK hτ))
        ⟨m, n, fun j => F₁ T τ (ψ j), fun x => Q (G₁ T x), M⟩
        ⟨m', n', fun j => F₂ T τ (ψ' j), fun x => Q' (G₂ T x), M'⟩
        hbτ.mem_whole hbτ'.mem_whole hbτ.mem_forms hbτ'.mem_forms hbτ.forms_eq hbτ'.forms_eq
        hbτ.block hbτ'.block a a' ha ha' (han.trans ((le_max_left _ _).trans (le_max_left _ _)))
        (han'.trans ((le_max_right _ _).trans (le_max_left _ _))) hθ.le hθ.le (by
          have h1 : (0 : ℝ) ≤ c := zero_le_one.trans (hPT τ (hK hτ)).one_le
          have h2 := hsmall θ le_rfl
          rw [abs_of_nonneg h1] at h2
          calc 2 * c * M₀ * (θ + ((m : ℝ) + m') * θ)
              = 2 * c * M₀ * (1 + (m : ℝ) + m') * θ := by ring
            _ ≤ 1 / 2 := h2.le)
    · induction j using Fin.addCases with
      | left j =>
        simp only [Fin.append_left] at h ⊢
        exact (hb τ (hK hτ)).2 j h
      | right j =>
        simp only [Fin.append_right] at h ⊢
        exact (hb' τ (hK hτ)).2 j h
  have sign : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ u v u' v',
      u.IsFraming (D₁ τ) U0₁ T0₁ Q0₁ → v.IsFraming (D₁ τ) U0₁ T0₁ Q0₁ →
      u'.IsFraming (D₂ τ) U0₂ T0₂ Q0₂ → v'.IsFraming (D₂ τ) U0₂ T0₂ Q0₂ →
      ∀ᶠ T in l, relSign (D T τ) (U0 : Set U) T0 Q0 (lift T τ u u') (lift T τ v v') =
        (-1) ^ ((u.m + v.m) * (u'.m + u'.n)) * relSign (D₁ τ) (U0₁ : Set U) T0₁ Q0₁ u v *
          relSign (D₂ τ) (U0₂ : Set U) T0₂ Q0₂ u' v' := by
    intro τ hτ u v u' v' hu hv hu' hv'
    obtain ⟨ℓu, hℓu, bu⟩ := hF₁ u.m u.n u.ψ u.Q hu.1 hu.2.1
    obtain ⟨ℓv, hℓv, bv⟩ := hF₁ v.m v.n v.ψ v.Q hv.1 hv.2.1
    obtain ⟨ℓu', hℓu', bu'⟩ := hF₂ u'.m u'.n u'.ψ u'.Q hu'.1 hu'.2.1
    obtain ⟨ℓv', hℓv', bv'⟩ := hF₂ v'.m v'.n v'.ψ v'.Q hv'.1 hv'.2.1
    obtain ⟨η₀, hη₀, h⟩ := exists_relSign_append (R := R) hQ0 hQ0₁ hQ0₂ (hR₁ τ hτ).1
      (hR₁ τ hτ).2 (hR₂ τ hτ).1 (hR₂ τ hτ).2 hu hv hu' hv' hℓu hℓv hℓu' hℓv' c
    filter_upwards [hR, hP η₀ hη₀, (bu η₀ hη₀).filter_mono hl, (bv η₀ hη₀).filter_mono hl,
      (bu' η₀ hη₀).filter_mono hl, (bv' η₀ hη₀).filter_mono hl] with T hT hPT
      ⟨_, _, _, hu₀⟩ ⟨_, _, _, hv₀⟩ ⟨_, _, _, hu₁⟩ ⟨_, _, _, hv₁⟩
    exact h _ _ _ η₀ η₀ (hT.1 τ hτ).1 (hT.1 τ hτ).2 (hPT τ hτ) hη₀.le le_rfl hη₀.le le_rfl
      _ _ _ _ _ _ _ _ _ _ _ _ (hu₀ τ hτ).1 (hv₀ τ hτ).1 (hu₁ τ hτ).1 (hv₁ τ hτ).1
  have hl : ∀ (T τ : ℝ) (u u' : Border U V), lift T τ u u' =
      (u.transport (F₁ T τ) (G₁ T)).append (u'.transport (F₂ T τ) (G₂ T)) := by
    rintro T τ ⟨m, n, ψ, Q, M⟩ ⟨m', n', ψ', Q', M'⟩
    rfl
  simp only [← hl]
  filter_upwards [hR,
    eventually_all.2 fun i => steady _ (uniformPart_subset N i) isCompact_Icc (g i) (g' i) (hg i),
    steady {0} (singleton_subset_iff.2 (left_mem_Icc.2 zero_le_one)) isCompact_singleton f f'
      (fun τ hτ => by rw [mem_singleton_iff.1 hτ]; exact ⟨hf, hf'⟩),
    steady {1} (singleton_subset_iff.2 (right_mem_Icc.2 zero_le_one)) isCompact_singleton b b'
      (fun τ hτ => by rw [mem_singleton_iff.1 hτ]; exact ⟨hb, hb'⟩),
    sign 0 (left_mem_Icc.2 zero_le_one) f (g 0) f' (g' 0) hf hfr.1 hf' hfr.2,
    eventually_all.2 fun i : Fin N => sign _ (hnI i.succ.castSucc) (g i.castSucc) (g i.succ)
      (g' i.castSucc) (g' i.succ) (hg _ _ (hnode i).1).1 (hg _ _ (hnode i).2).1
      (hg _ _ (hnode i).1).2 (hg _ _ (hnode i).2).2,
    sign 1 (right_mem_Icc.2 zero_le_one) (g (Fin.last N)) b (g' (Fin.last N)) b' hlr.1 hb hlr.2
      hb'] with T hT hst h0 h1 hs0 hsi hs1
  obtain ⟨_, _, _, _, _, _, _, -, -, h0'⟩ := h0
  obtain ⟨_, _, _, _, _, _, _, -, -, h1'⟩ := h1
  have hfr₀ := (h0' 0 rfl).2.1
  have hfr₁ := (h1' 1 rfl).2.1
  refine ⟨?_, hfr₀, hfr₁⟩
  have key := transportSign_of_steady_parts (fun τ hτ => (hT.1 τ hτ).1) (fun τ hτ => (hT.1 τ hτ).2)
    hT.2 (G := fun i τ => lift T τ (g i) (g' i)) hst hfr₀ hfr₁
  have hσ₁ := R₁.transportSign_of_uniform (fun t ht => (hR₁ t ht).1) (fun t ht => (hR₁ t ht).2) hc₁
    (fun i τ hτ => (hg i τ hτ).1) f b
  have hσ₂ := R₂.transportSign_of_uniform (fun t ht => (hR₂ t ht).1) (fun t ht => (hR₂ t ht).2) hc₂
    (fun i τ hτ => (hg i τ hτ).2) f' b'
  rw [hσ.eq_sign hσ₁, hσ'.eq_sign hσ₂]
  have hlin : ∀ τ ∈ Icc (0 : ℝ) 1, IsLinearMap ℝ fun u : U0₂ => D₂ τ u :=
    fun τ hτ => (hR₂ τ hτ).1.isLinearMap
  have hq : ∀ i, (-1 : ℤ) ^ ((g' i).m + (g' i).n) = (-1) ^ (b'.m + b'.n) := by
    intro i
    induction i using Fin.reverseInduction with
    | last => exact neg_one_pow_level_eq (hlin 1 (right_mem_Icc.2 zero_le_one)) hlr.2 hb'
    | cast j ih =>
      exact (neg_one_pow_level_eq (hlin _ (hnI _)) (hg _ _ (hnode j).1).2
        (hg _ _ (hnode j).2).2).trans ih
  have hq0 : (-1 : ℤ) ^ (f'.m + f'.n) = (-1) ^ (b'.m + b'.n) :=
    (neg_one_pow_level_eq (hlin 0 (left_mem_Icc.2 zero_le_one)) hf' hfr.2).trans (hq 0)
  have tel := prod_sign_reorder f.m b.m (fun i => (g i).m) (fun i => (g' i).m + (g' i).n)
    (fun i : Fin N => relSign (D₁ (uniformNode N i.succ.castSucc)) (U0₁ : Set U) T0₁ Q0₁
      (g i.castSucc) (g i.succ))
    (fun i : Fin N => relSign (D₂ (uniformNode N i.succ.castSucc)) (U0₂ : Set U) T0₂ Q0₂
      (g' i.castSucc) (g' i.succ))
    (relSign (D₁ 0) (U0₁ : Set U) T0₁ Q0₁ f (g 0))
    (relSign (D₁ 1) (U0₁ : Set U) T0₁ Q0₁ (g (Fin.last N)) b)
    (relSign (D₂ 0) (U0₂ : Set U) T0₂ Q0₂ f' (g' 0))
    (relSign (D₂ 1) (U0₂ : Set U) T0₂ Q0₂ (g' (Fin.last N)) b')
    hq hq0
  rw [hs0, hs1, Finset.prod_congr rfl fun i _ => hsi i, tel] at key
  rwa [pow_add, mul_comm f.m, pow_mul, hq0, ← pow_mul, mul_comm _ f.m, ← pow_add, ← add_mul]

end Patching

end FarFloer.Signs
