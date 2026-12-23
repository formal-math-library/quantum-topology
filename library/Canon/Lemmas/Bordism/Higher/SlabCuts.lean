import Canon.Lemmas.Analysis.SmoothFlow
import Canon.Lemmas.Bordism.Higher.EmbeddedCopies
import Canon.Lemmas.Bordism.Higher.Trivialisation
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Moving the cuts of a family in one direction

Over an interval of a family cut along one direction the height is submersive, so a point of that
interval is moved to any other one by the flow of a field tangent to the family whose speed in
height is a function of the height alone.  So a manifold embedded as the slab between a height in
the interval `j` and one in the interval `j'` is embedded as the slab between any other two such
heights, as Proposition 5.4 of Calaque and Scheimbauer says.

## Main results

* `HigherBord.PBordSimplex.exists_heightFlow`: the flow that moves one height and fixes another.
* `HigherBord.PBordGamma.IsEmbeddedBordism.exists_slab_embedding`: a bordism embedded between two
  cuts is embedded between any two others in the same intervals.
-/

open CategoryTheory Opposite Simplicial Set Filter Topology Function
open scoped ContDiff Manifold

noncomputable section

namespace HigherBord

/-- A smooth function on the line that is `D` on the interval between `x` and `y`, vanishes at
`z` and has its support inside `(a, b)`. -/
theorem exists_heightSpeed {a b x y z : ℝ} (hx : x ∈ Ioo a b) (hy : y ∈ Ioo a b)
    (hz : z ∉ uIcc x y) (D : ℝ) :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧ tsupport g ⊆ Ioo a b ∧
      (∀ t ∈ uIcc x y, g t = D) ∧ g z = 0 := by
  have hsub : uIcc x y ⊆ Ioo a b ∩ {z}ᶜ := fun t ht =>
    ⟨ordConnected_Ioo.uIcc_subset hx hy ht, fun h => hz (mem_singleton_iff.1 h ▸ ht)⟩
  obtain ⟨K, hK, hK₁, hK₂⟩ :=
    exists_compact_between isCompact_uIcc (isOpen_Ioo.inter isOpen_compl_singleton) hsub
  obtain ⟨χ, hχs, -, hχsupp, hχone⟩ :=
    exists_contMDiff_support_eq_eq_one_iff 𝓘(ℝ, ℝ) (n := ⊤) isOpen_interior
      isCompact_uIcc.isClosed hK₁
  have hts : tsupport χ ⊆ K :=
    closure_minimal (hχsupp ▸ interior_subset) hK.isClosed
  refine ⟨fun t => χ t * D, hχs.contDiff.mul contDiff_const,
    HasCompactSupport.of_support_subset_isCompact hK fun t ht =>
      hts (subset_tsupport χ fun h => ht (by simp [h])),
    (tsupport_mul_subset_left (f := χ) (g := fun _ => D)).trans
      (hts.trans fun t ht => (hK₂ ht).1),
    fun t ht => by simp [(hχone t).1 ht], ?_⟩
  have : z ∉ support χ := fun h => (hK₂ (hts (subset_tsupport χ h))).2 rfl
  simp [notMem_support.1 this]

namespace PBordSimplex

variable {r n : ℕ} {k : Fin (1 + 0) → ℕ} (σ : PBordSimplex r n (1 + 0) k 0)

/-- Over the open interval `j` there is a smooth field, tangent to the family, of speed one in
height. -/
theorem exists_unitHeightField (j : Fin (k 0 + 1)) :
    ∃ L : Ambient r (1 + 0) 0 → ℝ →L[ℝ] (Ambient r (1 + 0) 0),
      ContDiffOn ℝ ∞ L {e | e.2.1 0 ∈
        Ioo ((σ.I 0).a j (ExtSimplex.vertex 0)) ((σ.I 0).b j (ExtSimplex.vertex 0))} ∧
      ∀ e ∈ Total.toAmbient '' σ.M, e.2.1 0 ∈
        Ioo ((σ.I 0).a j (ExtSimplex.vertex 0)) ((σ.I 0).b j (ExtSimplex.vertex 0)) →
          IsTangent (Total.toAmbient '' σ.M) e (L e 1) ∧ (L e 1).2.1 0 = 1 := by
  set a := (σ.I 0).a j (ExtSimplex.vertex 0)
  set b := (σ.I 0).b j (ExtSimplex.vertex 0)
  let A : Set (Ambient r (1 + 0) 0) := Total.toAmbient '' σ.M
  let O : Set (Ambient r (1 + 0) 0) := {e | e.2.1 0 ∈ Ioo a b}
  have hO : IsOpen O := isOpen_Ioo.preimage (by fun_prop)
  let T : Ambient r (1 + 0) 0 → Set (ℝ →L[ℝ] (Ambient r (1 + 0) 0)) := fun e =>
    {L | e ∈ A → IsTangent A e (L 1) ∧ (L 1).2.1 0 = 1}
  have hT : ∀ e, Convex ℝ (T e) := by
    intro e L₁ h₁ L₂ h₂ u v _ _ huv he
    obtain ⟨t₁, p₁⟩ := h₁ he
    obtain ⟨t₂, p₂⟩ := h₂ he
    refine ⟨fun c F hF => ?_, ?_⟩
    · simp [t₁ c F hF, t₂ c F hF]
    · show u • (L₁ 1).2.1 0 + v • (L₂ 1).2.1 0 = 1
      rw [p₁, p₂]
      simpa using huv
  have hbox : Ioo a b ⊆ Ioo ((σ.I 0).a 0 (ExtSimplex.vertex 0))
      ((σ.I 0).b (Fin.last _) (ExtSimplex.vertex 0)) :=
    Ioo_subset_Ioo ((σ.I 0).a_mono 0 j (Fin.zero_le _) _)
      ((σ.I 0).b_mono j _ (Fin.le_last _) _)
  have hv : ∀ s : ExtSimplex 0, s = ExtSimplex.vertex 0 := fun s =>
    ExtSimplex.ext <| funext fun i => by
      obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) i 0
      simpa [ExtSimplex.vertex] using s.2
  obtain ⟨L, hL, hLT⟩ := exists_contDiffOn_forall_mem_convex hO hT fun e he => by
    by_cases heA : e ∈ A
    case neg =>
      have hcl : e ∉ closure A := fun hc => heA <| by
        have hsum : ∑ i, e.2.2 i = 1 :=
          closure_minimal (t := {y : (Ambient r (1 + 0) 0) | ∑ i, y.2.2 i = 1})
            (by rintro _ ⟨x, -, rfl⟩; exact x.2.2.2)
            (isClosed_eq (by fun_prop) continuous_const) hc
        refine mem_toAmbient_image.2 ⟨hsum, σ.isClosed _ ?_ fun i => ?_⟩
        · rw [Total.isInducing_toAmbient.closure_eq_preimage_closure_image]
          exact hc
        · obtain rfl : i = (0 : Fin (1 + 0)) := Subsingleton.elim (α := Fin 1) _ _
          rw [hv ⟨e.2.2, hsum⟩]
          exact hbox he
      exact ⟨0, (closure A)ᶜ, isClosed_closure.isOpen_compl, hcl, contDiffOn_const,
        fun y hy _ hyA => absurd (subset_closure hyA) hy⟩
    obtain ⟨x, hx, rfl⟩ := heA
    have hcut := σ.cut_submersive (0 : Fin (1 + 0)) j x hx (by rw [hv x.2.2]; exact he.1.le)
      (by rw [hv x.2.2]; exact he.2.le)
    let W : Ambient r (1 + 0) 0 → ℝ →L[ℝ]
        ({i : Fin (1 + 0) // (0 : Fin (1 + 0)) ≤ i} → ℝ) × (Fin (0 + 1) → ℝ) := fun _ =>
      (ContinuousLinearMap.inl ℝ _ _).comp
        (ContinuousLinearMap.pi fun _ => ContinuousLinearMap.id ℝ ℝ)
    obtain ⟨L, U, hU, hxU, hLs, hL⟩ := IsSubmersiveOnAt.exists_tangent_lift
      (P := LinearMap.toContinuousLinearMap (cutProj r (1 + 0) 0 (0 : Fin (1 + 0)))) (W := W) hcut
      (fun y hy w hw => ⟨trivial, by
        obtain ⟨z, hz, rfl⟩ := hy
        obtain ⟨-, c, F, -, hF, hle, -⟩ := σ.submersion z hz
        exact hle w (hw c F hF)⟩)
      (Eventually.of_forall fun _ => contDiffAt_const)
      (fun _ v => ⟨trivial, Submodule.zero_mem _⟩)
    refine ⟨L, U, hU, hxU, hLs, fun y hy _ hyA => ⟨(hL y hy hyA 1).1, ?_⟩⟩
    simpa [W, cutProj] using congrFun (congrArg Prod.fst (hL y hy hyA 1).2)
      ⟨(0 : Fin (1 + 0)), le_rfl⟩
  exact ⟨L, hL, fun e he hO' => hLT e hO' he⟩

/-- The part of the family over a closed range of heights in an open interval is compact. -/
theorem isCompact_heightPart (j : Fin (k 0 + 1)) {p q : ℝ}
    (hsub : Icc p q ⊆
      Ioo ((σ.I 0).a j (ExtSimplex.vertex 0)) ((σ.I 0).b j (ExtSimplex.vertex 0))) :
    IsCompact {e ∈ Total.toAmbient '' σ.M | e.2.1 0 ∈ Icc p q} := by
  let Q : Set ((Fin (1 + 0) → ℝ) × ExtSimplex 0) :=
    (fun t : ℝ => (fun _ => t, ExtSimplex.vertex 0)) '' Icc p q
  have hv : ∀ s : ExtSimplex 0, s = ExtSimplex.vertex 0 := fun s =>
    ExtSimplex.ext <| funext fun i => by
      obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) i 0
      simpa [ExtSimplex.vertex] using s.2
  have hQb : Q ⊆ boxFamily σ.I := by
    rintro _ ⟨t, ht, rfl⟩ i
    obtain rfl : i = (0 : Fin (1 + 0)) := Subsingleton.elim (α := Fin 1) _ _
    exact ⟨((σ.I 0).a_mono 0 j (Fin.zero_le _) _).trans_lt (hsub ht).1,
      (hsub ht).2.trans_le ((σ.I 0).b_mono j _ (Fin.le_last _) _)⟩
  convert (σ.proper Q hQb (isCompact_Icc.image (by fun_prop))).image Total.continuous_toAmbient
    using 1
  ext e
  constructor
  · rintro ⟨⟨w, hw, rfl⟩, ht⟩
    refine ⟨w, ⟨hw, w.2.1 0, ht, Prod.ext (funext fun i => ?_) (hv _).symm⟩, rfl⟩
    obtain rfl : i = (0 : Fin (1 + 0)) := Subsingleton.elim (α := Fin 1) _ _
    rfl
  · rintro ⟨w, ⟨hw, t, ht, htw⟩, rfl⟩
    refine ⟨⟨w, hw, rfl⟩, ?_⟩
    show w.2.1 0 ∈ Icc p q
    rw [← congrArg Prod.fst htw]
    exact ht

/-- A solution of a field tangent to the family, whose speed in height near the family over
`[p, q]` is `g` of the height, stays in the family up to time one and has the height of a flow of
`g` that stays in `[p, q]` up to then. -/
theorem mem_of_heightField {X : Ambient r (1 + 0) 0 → Ambient r (1 + 0) 0} {g : ℝ → ℝ}
    {φ : ℝ → ℝ → ℝ} {p q : ℝ}
    (hX : ContDiff ℝ ∞ X) (htan : ∀ e ∈ Total.toAmbient '' σ.M,
      IsTangent (Total.toAmbient '' σ.M) e (X e))
    (hK : IsCompact {e ∈ Total.toAmbient '' σ.M | e.2.1 0 ∈ Icc p q})
    (hg : ∀ e₀ ∈ Total.toAmbient '' σ.M, e₀.2.1 0 ∈ Icc p q →
      ∀ᶠ e in 𝓝 e₀, e ∈ Total.toAmbient '' σ.M → (X e).2.1 0 = g (e.2.1 0))
    {K' : NNReal} (hgl : LipschitzWith K' g)
    (hφ : ∀ s t, HasDerivAt (fun u => φ u t) (g (φ s t)) s) (hφ0 : ∀ t, φ 0 t = t)
    {γ : ℝ → (Ambient r (1 + 0) 0)} (hγ : ∀ s, HasDerivAt γ (X (γ s)) s)
    (h0 : γ 0 ∈ Total.toAmbient '' σ.M) (h0' : (γ 0).2.1 0 ∈ Icc p q)
    (hφpq : ∀ s ∈ Icc (0 : ℝ) 1, φ s ((γ 0).2.1 0) ∈ Icc p q) :
    ∀ τ ∈ Icc (0 : ℝ) 1,
      γ τ ∈ Total.toAmbient '' σ.M ∧ (γ τ).2.1 0 = φ τ ((γ 0).2.1 0) := by
  set A : Set (Ambient r (1 + 0) 0) := Total.toAmbient '' σ.M
  set t₀ := (γ 0).2.1 0 with ht₀
  set C : Set (Ambient r (1 + 0) 0) := {e ∈ A | e.2.1 0 ∈ Icc p q}
  have hγc : Continuous γ := continuous_iff_continuousAt.2 fun s => (hγ s).continuousAt
  have hφc : Continuous fun s => φ s t₀ :=
    continuous_iff_continuousAt.2 fun s => (hφ s t₀).continuousAt
  have hh : Continuous fun s => (γ s).2.1 0 := by fun_prop
  let S : Set ℝ := γ ⁻¹' C ∩ {s | (γ s).2.1 0 = φ s t₀}
  have hS : IsClosed S := (hK.isClosed.preimage hγc).inter (isClosed_eq hh hφc)
  have hall : Icc (0 : ℝ) 1 ⊆ S := by
    refine IsClosed.Icc_subset_of_forall_mem_nhdsWithin (hS.inter isClosed_Icc)
      ⟨⟨h0, h0'⟩, ?_⟩ ?_
    · show (γ 0).2.1 0 = φ 0 t₀
      rw [hφ0]
    rintro τ ⟨⟨⟨hτA, hτK⟩, hτφ⟩, hτ⟩
    obtain ⟨y, hy, hyγ⟩ := hτA
    obtain ⟨-, c, F, -, hF, -, -⟩ := σ.submersion y hy
    rw [hyγ] at hF
    have hmem : ∀ᶠ t in 𝓝[≥] τ, γ t ∈ A :=
      hF.eventually_mem_of_hasDerivAt ⟨y, hy, hyγ⟩ (hX.of_le (by simp)).contDiffAt
        (Eventually.of_forall htan) (Eventually.of_forall hγ)
    have hev : ∀ᶠ t in 𝓝 τ, γ t ∈ A → (X (γ t)).2.1 0 = g ((γ t).2.1 0) :=
      hγc.continuousAt.eventually (hg _ ⟨y, hy, hyγ⟩ hτK)
    obtain ⟨b, hb, hsub⟩ := mem_nhdsGE_iff_exists_Icc_subset.1
      (hmem.and (hev.filter_mono nhdsWithin_le_nhds))
    have heq : EqOn (fun t => (γ t).2.1 0) (fun t => φ t t₀) (Icc τ b) := by
      refine ODE_solution_unique (v := fun _ => g) (fun _ => hgl) hh.continuousOn
        (fun t ht => ?_) hφc.continuousOn (fun t _ => (hφ t t₀).hasDerivWithinAt) hτφ
      obtain ⟨htA, htX⟩ := hsub (Ico_subset_Icc_self ht)
      have hd := ((ContinuousLinearMap.proj (0 : Fin (1 + 0))).comp
        ((ContinuousLinearMap.fst ℝ _ _).comp
        (ContinuousLinearMap.snd ℝ (Fin r → ℝ) ((Fin (1 + 0) → ℝ) × (Fin (0 + 1) → ℝ))))
        ).hasFDerivAt.comp_hasDerivAt t (hγ t)
      exact (hd.congr_deriv (htX htA)).hasDerivWithinAt
    refine nhdsWithin_mono _ Ioi_subset_Ici_self ?_
    filter_upwards [Icc_mem_nhdsGE hb, Icc_mem_nhdsGE hτ.2] with t ht ht'
    exact ⟨⟨(hsub ht).1,
      (congrArg (· ∈ Icc p q) (heq ht)).mpr (hφpq t ⟨hτ.1.trans ht'.1, ht'.2⟩)⟩, heq ht⟩
  exact fun τ hτ => ⟨(hall hτ).1.1, (hall hτ).2⟩

/-- For heights `x`, `y` in one open interval and a height `z` not between them there are
mutually inverse smooth maps that keep the family, the first of which moves the height by an
increasing function that takes `x` to `y` and `z` to `z`. -/
theorem exists_heightFlow (j : Fin (k 0 + 1)) {x y z : ℝ}
    (hx : x ∈ Ioo ((σ.I 0).a j (ExtSimplex.vertex 0)) ((σ.I 0).b j (ExtSimplex.vertex 0)))
    (hy : y ∈ Ioo ((σ.I 0).a j (ExtSimplex.vertex 0)) ((σ.I 0).b j (ExtSimplex.vertex 0)))
    (hz : z ∉ uIcc x y) :
    ∃ (Φ Ψ : Ambient r (1 + 0) 0 → Ambient r (1 + 0) 0) (f : ℝ → ℝ),
      ContDiff ℝ ∞ Φ ∧ ContDiff ℝ ∞ Ψ ∧
      LeftInverse Ψ Φ ∧
      LeftInverse Φ Ψ ∧ StrictMono f ∧ f x = y ∧ f z = z ∧
      ∀ e ∈ Total.toAmbient '' σ.M, Φ e ∈ Total.toAmbient '' σ.M ∧
        (Φ e).2.1 0 = f (e.2.1 0) ∧ Ψ e ∈ Total.toAmbient '' σ.M := by
  set a := (σ.I 0).a j (ExtSimplex.vertex 0)
  set b := (σ.I 0).b j (ExtSimplex.vertex 0)
  set A : Set (Ambient r (1 + 0) 0) := Total.toAmbient '' σ.M
  obtain ⟨L, hL, hLA⟩ := σ.exists_unitHeightField j
  obtain ⟨g, hg, hgc, hgab, hgxy, hgz⟩ := exists_heightSpeed hx hy hz (y - x)
  obtain ⟨φ, hφs, hφ0, hφ, hφadd, hφfix⟩ := SmoothFlow.exists_contDiff_flow hg hgc
  obtain ⟨K', -, hK', -⟩ := SmoothFlow.exists_lipschitzWith_bound (hg.of_le (by simp)) hgc
  have hφc : ∀ s, Continuous (φ s) := fun s =>
    (hφs.continuous.comp (continuous_const.prodMk continuous_id) :)
  have hφinv : ∀ s, LeftInverse (φ (-s)) (φ s) := fun s t => by
    rw [← hφadd, neg_add_cancel, hφ0]
  -- two fixed heights around the support
  obtain ⟨p, q, hpq, hsupp, hsub⟩ : ∃ p q, p < q ∧ tsupport g ⊆ Ioo p q ∧ Icc p q ⊆ Ioo a b := by
    have hab : a < b := hx.1.trans hx.2
    rcases (tsupport g).eq_empty_or_nonempty with h | h
    · exact ⟨(2 * a + b) / 3, (a + 2 * b) / 3, by linarith, h ▸ empty_subset _,
        fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩
    · have hm := hgab (hgc.isCompact.sInf_mem h)
      have hM := hgab (hgc.isCompact.sSup_mem h)
      have hle : sInf (tsupport g) ≤ sSup (tsupport g) :=
        (csInf_le hgc.isCompact.bddBelow h.some_mem).trans
          (le_csSup hgc.isCompact.bddAbove h.some_mem)
      refine ⟨(a + sInf (tsupport g)) / 2, (sSup (tsupport g) + b) / 2,
        by linarith [hm.1, hM.2], fun t ht => ⟨?_, ?_⟩,
        fun t ht => ⟨by linarith [ht.1, hm.1], by linarith [ht.2, hM.2]⟩⟩
      · linarith [csInf_le hgc.isCompact.bddBelow ht, hm.1]
      · linarith [le_csSup hgc.isCompact.bddAbove ht, hM.2]
  have hgp : g p = 0 := image_eq_zero_of_notMem_tsupport fun h => lt_irrefl p (hsupp h).1
  have hgq : g q = 0 := image_eq_zero_of_notMem_tsupport fun h => lt_irrefl q (hsupp h).2
  have hgout : ∀ t, t ∉ Icc p q → g t = 0 := fun t ht =>
    image_eq_zero_of_notMem_tsupport fun h => ht (Ioo_subset_Icc_self (hsupp h))
  have hmono : ∀ s, StrictMono (φ s) := fun s =>
    ((hφc s).strictMono_of_inj (hφinv s).injective).resolve_right fun h => by
      have := h hpq
      rw [hφfix s p hgp, hφfix s q hgq] at this
      exact this.not_gt hpq
  have hφpq : ∀ s t, t ∈ Icc p q → φ s t ∈ Icc p q := fun s t ht =>
    ⟨(hφfix s p hgp).symm.le.trans ((hmono s).monotone ht.1),
      ((hmono s).monotone ht.2).trans (hφfix s q hgq).le⟩
  have hfx : φ 1 x = y := by
    have h := ODE_solution_unique (v := fun _ => g) (f := fun s => φ s x)
      (g := fun s => x + s * (y - x)) (a := 0) (b := 1) (fun _ => hK')
      (continuous_iff_continuousAt.2 fun s => (hφ s x).continuousAt).continuousOn
      (fun s _ => (hφ s x).hasDerivWithinAt) (by fun_prop)
      (fun s hs => ?_) (by simp [hφ0]) (right_mem_Icc.2 zero_le_one)
    · simpa using h
    · have hmem : x + s * (y - x) ∈ uIcc x y := by
        rw [← segment_eq_uIcc, segment_eq_image']
        exact ⟨s, Ico_subset_Icc_self hs, rfl⟩
      rw [hgxy _ hmem]
      simpa using (((hasDerivAt_id s).mul_const (y - x)).const_add x).hasDerivWithinAt
  -- the part of the family over the heights that move
  set C : Set (Ambient r (1 + 0) 0) := {e ∈ A | e.2.1 0 ∈ Icc p q}
  have hC : IsCompact C := σ.isCompact_heightPart j hsub
  obtain ⟨K₁, hK₁, hCK₁, -⟩ := exists_compact_between hC isOpen_univ (subset_univ _)
  obtain ⟨K₂, hK₂, hK₁₂, -⟩ := exists_compact_between hK₁ isOpen_univ (subset_univ _)
  obtain ⟨χ, hχs, -, hχsupp, hχone⟩ :=
    exists_contMDiff_support_eq_eq_one_iff 𝓘(ℝ, Ambient r (1 + 0) 0) (n := ⊤) isOpen_interior
      hK₁.isClosed hK₁₂
  let X : Ambient r (1 + 0) 0 → Ambient r (1 + 0) 0 := fun e => (χ e * g (e.2.1 0)) • L e 1
  have hXs : ContDiff ℝ ∞ X := contDiff_iff_contDiffAt.2 fun e => by
    by_cases he : e.2.1 0 ∈ tsupport g
    · refine (hχs.contDiff.contDiffAt.mul (hg.contDiffAt.comp e (by fun_prop))).smul
        (((hL.contDiffAt ?_).clm_apply contDiffAt_const))
      exact (isOpen_Ioo.preimage
        (by fun_prop : Continuous fun e : Ambient r (1 + 0) 0 => e.2.1 0)).mem_nhds
        (hgab he)
    · refine (contDiffAt_const (c := (0 : (Ambient r (1 + 0) 0)))).congr_of_eventuallyEq ?_
      filter_upwards [((isClosed_tsupport g).isOpen_compl.preimage
        (by fun_prop : Continuous fun e : Ambient r (1 + 0) 0 => e.2.1 0)).mem_nhds he] with w hw
      simp [X, image_eq_zero_of_notMem_tsupport hw]
  have hXc : HasCompactSupport X :=
    HasCompactSupport.of_support_subset_isCompact hK₂ fun e he =>
      interior_subset (hχsupp ▸ fun h => he (by simp [X, h]))
  have htan : ∀ e ∈ A, IsTangent A e (X e) := fun e he c F hF => by
    by_cases h : g (e.2.1 0) = 0
    · simp [X, h]
    · simp [X, (hLA e he (hgab (subset_tsupport g h))).1 c F hF]
  have hXg : ∀ e₀ ∈ A, e₀.2.1 0 ∈ Icc p q →
      ∀ᶠ e in 𝓝 e₀, e ∈ A → (X e).2.1 0 = g (e.2.1 0) := fun e₀ he₀ ht => by
    filter_upwards [mem_interior_iff_mem_nhds.1 (hCK₁ ⟨he₀, ht⟩)] with e he heA
    by_cases h : g (e.2.1 0) = 0
    · simp [X, h]
    · simp [X, (hχone e).1 he, (hLA e heA (hgab (subset_tsupport g h))).2]
  obtain ⟨Θ, hΘs, hΘ0, hΘ, hΘadd, hΘfix⟩ := SmoothFlow.exists_contDiff_flow hXs hXc
  have hkeep : ∀ e ∈ A, Θ 1 e ∈ A ∧ (Θ 1 e).2.1 0 = φ 1 (e.2.1 0) ∧ Θ (-1) e ∈ A := by
    intro e he
    by_cases ht : e.2.1 0 ∈ Icc p q
    · obtain ⟨h, h'⟩ := σ.mem_of_heightField hXs htan hC hXg hK' (fun s t => hφ s t) hφ0
        (γ := fun s => Θ s e) (fun s => hΘ s e) (show Θ 0 e ∈ A by rw [hΘ0]; exact he)
        (show (Θ 0 e).2.1 0 ∈ Icc p q by rw [hΘ0]; exact ht)
        (fun s _ => hφpq s _ (by show (Θ 0 e).2.1 0 ∈ _; rw [hΘ0]; exact ht))
        1 (right_mem_Icc.2 zero_le_one)
      obtain ⟨hn, -⟩ := σ.mem_of_heightField (X := fun e => -X e) (g := fun t => -g t)
        (φ := fun s => φ (-s)) hXs.neg (fun w hw c F hF => by simp [htan w hw c F hF]) hC
        (fun w hw hw' => (hXg w hw hw').mono fun u hu hu' => by simp [hu hu'])
        hK'.neg
        (fun s t => by
          simpa [Function.comp_def] using (hφ (-s) t).scomp s ((hasDerivAt_id s).neg))
        (fun t => by simp [hφ0]) (γ := fun s => Θ (-s) e)
        (fun s => by
          simpa [Function.comp_def] using (hΘ (-s) e).scomp s ((hasDerivAt_id s).neg))
        (show Θ (-0) e ∈ A by rw [neg_zero, hΘ0]; exact he)
        (show (Θ (-0) e).2.1 0 ∈ Icc p q by rw [neg_zero, hΘ0]; exact ht)
        (fun s _ => hφpq (-s) _ (by show (Θ (-0) e).2.1 0 ∈ _; rw [neg_zero, hΘ0]; exact ht))
        1 (right_mem_Icc.2 zero_le_one)
      refine ⟨h, h'.trans ?_, hn⟩
      show φ 1 ((Θ 0 e).2.1 0) = _
      rw [hΘ0]
    · have hX0 : X e = 0 := by simp [X, hgout _ ht]
      rw [hΘfix 1 e hX0, hΘfix (-1) e hX0, hφfix 1 _ (hgout _ ht)]
      exact ⟨he, rfl, he⟩
  have hΘc : ∀ s, ContDiff ℝ ∞ (Θ s) := fun s =>
    (hΘs.comp (contDiff_const.prodMk contDiff_id) :)
  exact ⟨Θ 1, Θ (-1), φ 1, hΘc 1, hΘc (-1),
    fun e => by rw [← hΘadd, neg_add_cancel, hΘ0],
    fun e => by rw [← hΘadd, add_neg_cancel, hΘ0],
    hmono 1, hfx, hφfix 1 z hgz, hkeep⟩

/-- An embedding onto the slab between two heights, one in the interval `j`, gives one onto the
slab in which that height is moved within the interval, not past the other one. -/
theorem exists_slab_moved {EW HW W : Type*} [NormedAddCommGroup EW] [NormedSpace ℝ EW]
    [TopologicalSpace HW] {I : ModelWithCorners ℝ EW HW} [TopologicalSpace W] [ChartedSpace HW W]
    (j : Fin (k 0 + 1)) {x y z : ℝ}
    (hx : x ∈ Ioo ((σ.I 0).a j (ExtSimplex.vertex 0)) ((σ.I 0).b j (ExtSimplex.vertex 0)))
    (hy : y ∈ Ioo ((σ.I 0).a j (ExtSimplex.vertex 0)) ((σ.I 0).b j (ExtSimplex.vertex 0)))
    (hz : z ∉ uIcc x y) {ι : W → Ambient r (1 + 0) 0}
    (hs : ContMDiff I 𝓘(ℝ, Ambient r (1 + 0) 0) ∞ ι)
    (hi : Injective ι)
    (hd : ∀ w, Injective (mfderiv I 𝓘(ℝ, Ambient r (1 + 0) 0) ι w))
    (hr : range ι = Total.toAmbient '' σ.M ∩ {e | e.2.1 0 ∈ uIcc x z}) :
    ∃ (ι' : W → Ambient r (1 + 0) 0) (f : ℝ → ℝ), ContMDiff I 𝓘(ℝ, Ambient r (1 + 0) 0) ∞ ι' ∧
      Injective ι' ∧ (∀ w, Injective (mfderiv I 𝓘(ℝ, Ambient r (1 + 0) 0) ι' w)) ∧
      StrictMono f ∧ f x = y ∧ f z = z ∧
      (∀ w, (ι' w).2.1 0 = f ((ι w).2.1 0)) ∧
      range ι' = Total.toAmbient '' σ.M ∩ {e | e.2.1 0 ∈ uIcc y z} := by
  obtain ⟨Φ, Ψ, f, hΦ, hΨ, hleft, hright, hf, hfx, hfz, hkeep⟩ := σ.exists_heightFlow j hx hy hz
  have hmemι : ∀ w, ι w ∈ Total.toAmbient '' σ.M := fun w => (hr.le (mem_range_self w)).1
  have huIcc : ∀ t, f t ∈ uIcc y z ↔ t ∈ uIcc x z := fun t => by
    have h : uIcc y z = Icc (f (min x z)) (f (max x z)) := by
      rw [hf.monotone.map_min, hf.monotone.map_max, hfx, hfz]
      rfl
    rw [h, mem_Icc, hf.le_iff_le, hf.le_iff_le]
    rfl
  refine ⟨Φ ∘ ι, f, hΦ.contMDiff.comp hs, hleft.injective.comp hi, fun w => ?_, hf, hfx, hfz,
    fun w => (hkeep _ (hmemι w)).2.1, ?_⟩
  · have hΦd := (hΦ.differentiable (by simp) (ι w)).hasFDerivAt
    have hΨd := (hΨ.differentiable (by simp) (Φ (ι w))).hasFDerivAt
    have hid := (hΨd.comp (ι w) hΦd).unique
      (show HasFDerivAt (Ψ ∘ Φ) (ContinuousLinearMap.id ℝ (Ambient r (1 + 0) 0)) (ι w) by
        rw [show Ψ ∘ Φ = id from funext hleft]; exact hasFDerivAt_id _)
    rw [(hΦd.hasMFDerivAt.comp w
      (hs.mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv]
    exact (LeftInverse.injective (g := fderiv ℝ Ψ (Φ (ι w)))
      fun v => DFunLike.congr_fun hid v).comp (hd w)
  · ext e
    constructor
    · rintro ⟨w, rfl⟩
      obtain ⟨hw, ht⟩ := hr.le (mem_range_self w)
      refine ⟨(hkeep _ hw).1, ?_⟩
      show (Φ (ι w)).2.1 0 ∈ uIcc y z
      rw [(hkeep _ hw).2.1]
      exact (huIcc _).2 ht
    · rintro ⟨he, ht⟩
      obtain ⟨-, -, hΨe⟩ := hkeep e he
      have h := (hkeep _ hΨe).2.1
      rw [hright e] at h
      obtain ⟨w, hw⟩ := hr.ge (show Ψ e ∈ _ from ⟨hΨe, (huIcc _).1 (h ▸ ht)⟩)
      exact ⟨w, by rw [Function.comp_apply, hw, hright e]⟩

end PBordSimplex

/-- A bordism embedded between two cuts of a vertex in one direction is embedded, as the same
abstract bordism, between any two others in the same intervals: `c` and `u` are points inside the
interval `j`, and `c'` and `v > u` are points inside the interval `j'`. -/
theorem PBordGamma.IsEmbeddedBordism.exists_slab_embedding {k : ℕ}
    {K : (Fin (1 + 0) → SimplexCategory)ᵒᵖ}
    {q : (((PBordGamma (1 + k) (1 + 0)).obj (1 : ℕ)).obj K) _⦋0⦌}
    {M N : Unoriented.BordismB.ClosedManifold k} {W : Unoriented.BordismB M N}
    {J : W.carrier → TotalInf (1 + 0) 0} {c c' u v : ℝ}
    (h : PBordGamma.IsEmbeddedBordism q (Fin.addNat 0 0) c c' W J)
    {j j' : Fin ((K.unop (Fin.addNat 0 0)).len + 1)} (hj : j ≤ j')
    (hc₀ : c ∈ Ioo ((PBordGamma.intervals q (Fin.addNat 0 0)).a j (ExtSimplex.vertex 0))
      ((PBordGamma.intervals q (Fin.addNat 0 0)).b j (ExtSimplex.vertex 0)))
    (hc₁ : c' ∈ Ioo ((PBordGamma.intervals q (Fin.addNat 0 0)).a j' (ExtSimplex.vertex 0))
      ((PBordGamma.intervals q (Fin.addNat 0 0)).b j' (ExtSimplex.vertex 0)))
    (hu : u ∈ Ioo ((PBordGamma.intervals q (Fin.addNat 0 0)).a j (ExtSimplex.vertex 0))
      ((PBordGamma.intervals q (Fin.addNat 0 0)).b j (ExtSimplex.vertex 0)))
    (hv : v ∈ Ioo ((PBordGamma.intervals q (Fin.addNat 0 0)).a j' (ExtSimplex.vertex 0))
      ((PBordGamma.intervals q (Fin.addNat 0 0)).b j' (ExtSimplex.vertex 0)))
    (huv : u < v) :
    ∃ J₁ : W.carrier → TotalInf (1 + 0) 0,
      PBordGamma.IsEmbeddedBordism q (Fin.addNat 0 0) u v W J₁ := by
  obtain ⟨r₀, hr₀⟩ := q.2.1
  obtain ⟨σ, hI, hM⟩ := hr₀ 0
  obtain ⟨⟨hc, -⟩, r', J', hs, hi, hd, hJ, hrange, hrin, hrout⟩ := h
  have hIq : σ.I 0 = PBordGamma.intervals q (Fin.addNat 0 0) := congrFun hI 0
  have htot : PBordGamma.total q 0 = Total.toInf '' σ.M := hM.symm
  have hcu := PBordGamma.mem_cutInterval_of_mem_Ioo hu
  have hcv := PBordGamma.mem_cutInterval_of_mem_Ioo hv
  rw [← hIq] at hc₀ hc₁ hu hv
  -- the bordism in the vector space around the family
  let S : (Fin r' → ℝ) →ₗ[ℝ] (Fin r₀ → ℝ) :=
    LinearMap.pi fun i => if h : (i : ℕ) < r' then LinearMap.proj ⟨i, h⟩ else 0
  let R : (Fin r₀ → ℝ) →ₗ[ℝ] (Fin r' → ℝ) :=
    LinearMap.pi fun i => if h : (i : ℕ) < r₀ then LinearMap.proj ⟨i, h⟩ else 0
  let ι : W.carrier → Ambient r₀ (1 + 0) 0 := fun w =>
    (S (J' w).1, (J' w).2, (ExtSimplex.vertex 0 : ExtSimplex 0).1)
  have hmem : ∀ w, ((S (J' w).1, (J' w).2, ExtSimplex.vertex 0) : Total r₀ (1 + 0) 0) ∈ σ.M ∧
      R (S (J' w).1) = (J' w).1 := by
    intro w
    obtain ⟨y, hy, hyJ⟩ := htot.le (hrange.le (mem_range_self w)).1
    rw [hJ] at hyJ
    have h1 : ∀ i, extendZero r₀ y.1 i = extendZero r' (J' w).1 i := fun i =>
      congrFun (congrArg Prod.fst hyJ :) i
    have hy1 : y.1 = S (J' w).1 := funext fun i => by
      have := h1 i
      simp only [extendZero, i.isLt, dite_true] at this
      rw [show y.1 i = y.1 ⟨(i : ℕ), i.isLt⟩ from rfl, this]
      by_cases h : (i : ℕ) < r' <;> simp [S, h]
    refine ⟨?_, funext fun i => ?_⟩
    · rw [← show y = (S (J' w).1, (J' w).2, ExtSimplex.vertex 0) from
        Prod.ext hy1 (congrArg Prod.snd hyJ :)]
      exact hy
    · have := h1 i
      simp only [extendZero, i.isLt, dite_true] at this
      rw [← hy1]
      by_cases h : (i : ℕ) < r₀
      · simpa [R, h] using this
      · simpa [R, h] using this
  have hιinj : Injective ι := fun a b hab => hi <| Prod.ext
    (((hmem a).2.symm.trans (congrArg R (congrArg Prod.fst hab :))).trans (hmem b).2)
    (congrArg (fun e : Ambient r₀ (1 + 0) 0 => e.2.1) hab :)
  let Sc : (Fin r' → ℝ) × (Fin (1 + 0) → ℝ) →L[ℝ] (Fin r₀ → ℝ) × (Fin (1 + 0) → ℝ) :=
    (LinearMap.toContinuousLinearMap S).prodMap (ContinuousLinearMap.id ℝ _)
  let Rc : Ambient r₀ (1 + 0) 0 →L[ℝ] (Fin r' → ℝ) × (Fin (1 + 0) → ℝ) :=
    ((LinearMap.toContinuousLinearMap R).comp (ContinuousLinearMap.fst ℝ _ _)).prod
      ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))
  have hιs : ContMDiff (𝓡∂ (k + 1)) 𝓘(ℝ, Ambient r₀ (1 + 0) 0) ∞ ι :=
    ((by fun_prop : ContDiff ℝ ∞ fun p : (Fin r₀ → ℝ) × (Fin (1 + 0) → ℝ) =>
      ((p.1, p.2, (ExtSimplex.vertex 0 : ExtSimplex 0).1) : Ambient r₀ (1 + 0) 0)).contMDiff.comp
      (Sc.contMDiff.comp hs) :)
  have hιd : ∀ w, Injective (mfderiv (𝓡∂ (k + 1)) 𝓘(ℝ, Ambient r₀ (1 + 0) 0) ι w) := by
    intro w
    have he : Rc ∘ ι = J' := funext fun x => Prod.ext (hmem x).2 rfl
    have := hd w
    rw [← he, mfderiv_comp w Rc.mdifferentiableAt (hιs.mdifferentiableAt (by simp))] at this
    exact fun a b hab => this (congrArg (mfderiv 𝓘(ℝ, Ambient r₀ (1 + 0) 0)
      𝓘(ℝ, (Fin r' → ℝ) × (Fin (1 + 0) → ℝ)) Rc (ι w)) hab :)
  have hιr : range ι = Total.toAmbient '' σ.M ∩ {e | e.2.1 0 ∈ uIcc c c'} := by
    rw [uIcc_of_le hc.le]
    ext e
    constructor
    · rintro ⟨w, rfl⟩
      refine ⟨⟨_, (hmem w).1, rfl⟩, ?_⟩
      have := (hrange.le (mem_range_self w)).2
      rw [hJ] at this
      exact this
    · rintro ⟨⟨y, hy, rfl⟩, ht⟩
      obtain ⟨w, hw⟩ := hrange.ge (show Total.toInf y ∈ _ from ⟨htot.ge ⟨y, hy, rfl⟩, ht⟩)
      rw [hJ] at hw
      refine ⟨w, ?_⟩
      have h2 : ((J' w).2, ExtSimplex.vertex 0) = y.2 := congrArg Prod.snd hw
      refine Prod.ext (funext fun i => ?_) (congrArg (fun p : (Fin (1 + 0) → ℝ) × ExtSimplex 0 =>
        (p.1, p.2.1)) h2 :)
      have h1 := congrFun (congrArg Prod.fst hw :) (i : ℕ)
      simp only [Total.toInf, extendZero, i.isLt, dite_true] at h1
      show S (J' w).1 i = y.1 i
      by_cases h : (i : ℕ) < r'
      · simpa [S, h] using h1
      · simpa [S, h] using h1
  -- move the two cuts, one at a time
  obtain ⟨ι₁, F, hs₁, hi₁, hd₁, hF, hFc₀, hFc₁, hh₁, hr₁⟩ :
      ∃ (ι₁ : W.carrier → Ambient r₀ (1 + 0) 0) (F : ℝ → ℝ),
        ContMDiff (𝓡∂ (k + 1)) 𝓘(ℝ, Ambient r₀ (1 + 0) 0) ∞ ι₁ ∧ Injective ι₁ ∧
        (∀ w, Injective (mfderiv (𝓡∂ (k + 1)) 𝓘(ℝ, Ambient r₀ (1 + 0) 0) ι₁ w)) ∧ StrictMono F ∧
        F c = u ∧ F c' = v ∧ (∀ w, (ι₁ w).2.1 0 = F ((ι w).2.1 0)) ∧
        range ι₁ = Total.toAmbient '' σ.M ∩ {e | e.2.1 0 ∈ uIcc u v} := by
    rcases lt_or_ge u c' with huc | huc
    · obtain ⟨a, f, hsa, hia, hda, hf, hfx, hfz, hha, hra⟩ := σ.exists_slab_moved j hc₀ hu
        (fun ht => absurd ht.2 (not_le.2 (max_lt hc huc))) hιs hιinj hιd hιr
      obtain ⟨b, g, hsb, hib, hdb, hg, hgx, hgz, hhb, hrb⟩ :=
        σ.exists_slab_moved j' hc₁ hv
        (z := u) (fun ht => absurd ht.1 (not_le.2 (lt_min huc huv))) hsa hia hda
        (by rw [hra, uIcc_comm])
      exact ⟨b, g ∘ f, hsb, hib, hdb, hg.comp hf, by simp [hfx, hgz], by simp [hfz, hgx],
        fun w => by simp [hhb, hha], by rw [hrb, uIcc_comm]⟩
    · have hvc : c < v := hc.trans_le (huc.trans huv.le)
      obtain ⟨a, f, hsa, hia, hda, hf, hfx, hfz, hha, hra⟩ :=
        σ.exists_slab_moved j' hc₁ hv
        (z := c) (fun ht => absurd ht.1 (not_le.2 (lt_min hc hvc))) hιs hιinj hιd
        (by rw [hιr, uIcc_comm])
      obtain ⟨b, g, hsb, hib, hdb, hg, hgx, hgz, hhb, hrb⟩ := σ.exists_slab_moved j hc₀ hu (z := v)
        (fun ht => absurd ht.2 (not_le.2 (max_lt hvc huv))) hsa hia hda
        (by rw [hra, uIcc_comm])
      exact ⟨b, g ∘ f, hsb, hib, hdb, hg.comp hf, by simp [hfz, hgx], by simp [hfx, hgz],
        fun w => by simp [hhb, hha], hrb⟩
  rw [uIcc_of_le huv.le] at hr₁
  let P : Ambient r₀ (1 + 0) 0 →L[ℝ] (Fin r₀ → ℝ) × (Fin (1 + 0) → ℝ) :=
    (ContinuousLinearMap.fst ℝ _ _).prod
      ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))
  let Q : (Fin r₀ → ℝ) × (Fin (1 + 0) → ℝ) → Ambient r₀ (1 + 0) 0 := fun p =>
    (p.1, p.2, (ExtSimplex.vertex 0 : ExtSimplex 0).1)
  have hQP : Q ∘ P ∘ ι₁ = ι₁ := funext fun w => by
    obtain ⟨y, -, hy⟩ := (hr₁.le (mem_range_self w)).1
    rw [Function.comp_apply, Function.comp_apply, ← hy]
    refine Prod.ext rfl (Prod.ext rfl ?_)
    exact funext fun i => by
      obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) i 0
      simpa [ExtSimplex.vertex, Q, P, Total.toAmbient] using y.2.2.2.symm
  let J₁ : W.carrier → TotalInf (1 + 0) 0 := fun w =>
    Total.toInf ((ι₁ w).1, (ι₁ w).2.1, ExtSimplex.vertex 0)
  have hJ₁ : ∀ w, ∃ y ∈ σ.M, y.toAmbient = ι₁ w ∧ J₁ w = Total.toInf y := fun w => by
    obtain ⟨y, hy, hyw⟩ := (hr₁.le (mem_range_self w)).1
    refine ⟨y, hy, hyw, ?_⟩
    simp only [J₁, ← hyw]
    exact congrArg Total.toInf (Prod.ext rfl (Prod.ext rfl (ExtSimplex.ext <| funext fun i => by
      obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) i 0
      simpa [ExtSimplex.vertex] using y.2.2.2.symm)))
  have hrange₁ : range J₁ = PBordGamma.total q 0 ∩ {y | y.2.1 (Fin.addNat 0 0) ∈ Icc u v} := by
    rw [htot]
    ext e
    constructor
    · rintro ⟨w, rfl⟩
      obtain ⟨y, hy, -, hyJ⟩ := hJ₁ w
      exact ⟨⟨y, hy, hyJ.symm⟩, (hr₁.le (mem_range_self w)).2⟩
    · rintro ⟨⟨y, hy, rfl⟩, ht⟩
      obtain ⟨w, hw⟩ := hr₁.ge (show y.toAmbient ∈ _ from ⟨⟨y, hy, rfl⟩, ht⟩)
      obtain ⟨y', -, hyw, hyJ⟩ := hJ₁ w
      exact ⟨w, hyJ.trans (congrArg _ (Total.toAmbient_injective (hyw.trans hw)))⟩
  have hend : ∀ {X : Type} (e : X → W.carrier) (c c' : ℝ), F c = c' → c' ∈ Icc u v →
      range (J ∘ e) = PBordGamma.total q 0 ∩ {y | y.2.1 (Fin.addNat 0 0) = c} →
      range (J₁ ∘ e) = PBordGamma.total q 0 ∩ {y | y.2.1 (Fin.addNat 0 0) = c'} := by
    intro X e c c' hFc hc' hre
    ext z
    constructor
    · rintro ⟨x, rfl⟩
      refine ⟨(hrange₁.le (mem_range_self (e x))).1, ?_⟩
      have : (J (e x)).2.1 (Fin.addNat 0 0) = c := (hre.le ⟨x, rfl⟩).2
      rw [hJ] at this
      show (ι₁ (e x)).2.1 0 = c'
      rw [hh₁, ← hFc]
      exact congrArg F this
    · rintro ⟨hz, hz'⟩
      obtain ⟨w, rfl⟩ := hrange₁.ge (show z ∈ _ from ⟨hz, show _ ∈ Icc u v by rw [hz']; exact hc'⟩)
      have : (ι w).2.1 0 = c := hF.injective ((hh₁ w).symm.trans (hz'.trans hFc.symm))
      obtain ⟨x, hx⟩ := hre.ge (show J w ∈ _ from
        ⟨(hrange.le (mem_range_self w)).1, by rw [mem_ofPred_eq, hJ]; exact this⟩)
      refine ⟨x, congrArg J₁ (hi ?_)⟩
      rw [Function.comp_apply, hJ, hJ] at hx
      have h2 := Total.toInf_injective hx
      exact Prod.ext (congrArg Prod.fst h2 :) (congrArg (fun t => t.2.1) h2 :)
  refine ⟨J₁, ⟨huv, j, j', hj, hcu, hcv⟩, r₀, P ∘ ι₁,
    P.contMDiff.comp hs₁, ?_, fun w => ?_, fun w => rfl, hrange₁,
    hend W.inEnd c u hFc₀ ⟨le_rfl, huv.le⟩ hrin, hend W.outEnd c' v hFc₁ ⟨huv.le, le_rfl⟩ hrout⟩
  · intro a b hab
    exact hi₁ ((congrFun hQP a).symm.trans ((congrArg Q hab).trans (congrFun hQP b)))
  · have hQs : ContDiff ℝ ∞ Q := by fun_prop
    have := hd₁ w
    rw [← hQP, mfderiv_comp w (hQs.differentiable (by simp) _).mdifferentiableAt
      ((P.contMDiff.comp hs₁).mdifferentiableAt (by simp))] at this
    exact fun a b hab => this (congrArg (mfderiv 𝓘(ℝ, (Fin r₀ → ℝ) × (Fin (1 + 0) → ℝ))
      𝓘(ℝ, Ambient r₀ (1 + 0) 0) Q ((P ∘ ι₁) w)) hab :)

end HigherBord
