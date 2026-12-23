import Canon.Bridge.Proofs.HigherBord.Smoothing.Approximation

/-!
# Smoothing operators in the parameter

Over an open set of times and parameters a partition of unity in these alone, with an affine
combination of reparametrisations on each of its members, gives an operator on maps on the fibre
space times the parameters.  It is affine, keeps what does not move with the parameter and
commutes with linear maps of fibre spaces which keep the times, so it maps products to products.
For finitely many maps smooth along fibres, which are smooth relative to a closed set of
parameters by common reparametrisations, near sets compact over compact sets of times and
parameters, one operator smooths all of them, keeping them over the closed set, so closely that
open conditions on jets hold along the segments.

## Main definitions

* `CobordismSingularities.Excision.ParamOperator`, `ParamOperator.apply`.
* `CobordismSingularities.Excision.IsCommonRelSmooth`.

## Main results

* `CobordismSingularities.Excision.ParamOperator.apply_comp`, `apply_const`.
* `CobordismSingularities.Excision.exists_paramOperator`.
-/

open Set Filter Canon.Bordism HigherBord
open scoped ContDiff Topology

namespace CobordismSingularities.Excision

variable {T V : Type} [NormedAddCommGroup T] [NormedSpace ℝ T] [NormedAddCommGroup V]
  [NormedSpace ℝ V]

/-- A smoothing operator in the parameter over an open set of times and parameters: a partition
of unity there and, for each member, an affine combination of reparametrisations. -/
structure ParamOperator (Bx : Set (T × V)) where
  /-- The members. -/
  Index : Type
  /-- The number of reparametrisations of a member. -/
  size : Index → ℕ
  /-- The partition of unity. -/
  weight : Index → T × V → ℝ
  /-- The coefficients of the combinations. -/
  coeff : ∀ a, Fin (size a) → ℝ
  /-- The reparametrisations. -/
  shift : ∀ a, Fin (size a) → V → V
  /-- The combinations are affine. -/
  sum_coeff : ∀ a, ∑ i, coeff a i = 1
  /-- The reparametrisations are continuous. -/
  continuous_shift : ∀ a i, Continuous (shift a i)
  /-- The weights form a partition of unity. -/
  isSmoothPartition : IsSmoothPartition Bx (fun _ ↦ univ) weight

variable {Bx : Set (T × V)}

namespace ParamOperator

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] (A : ParamOperator Bx)

/-- The operator on maps on a fibre space with times `τ`, times the parameters. -/
noncomputable def apply (τ : E →L[ℝ] T) (g : E × V → F) (q : E × V) : F :=
  ∑ᶠ a, A.weight a (τ q.1, q.2) • ∑ i, A.coeff a i • g (q.1, A.shift a i q.2)

/-- Where the weights outside a finite set vanish, the operator is a finite sum. -/
theorem apply_eq_sum (τ : E →L[ℝ] T) (g : E × V → F) {q : E × V} {σ : Finset A.Index}
    (h : ∀ a ∉ σ, A.weight a (τ q.1, q.2) = 0) : A.apply τ g q =
      ∑ a ∈ σ, A.weight a (τ q.1, q.2) • ∑ i, A.coeff a i • g (q.1, A.shift a i q.2) :=
  finsum_eq_sum_of_support_subset _ fun a ha ↦ by
    by_contra hs
    exact ha (by simp [h a hs])

/-- Values which are not moved by the reparametrisations that matter are kept. -/
theorem apply_const (τ : E →L[ℝ] T) (g : E × V → F) {q : E × V} (hq : (τ q.1, q.2) ∈ Bx)
    (h : ∀ a i, A.weight a (τ q.1, q.2) ≠ 0 → g (q.1, A.shift a i q.2) = g q) :
    A.apply τ g q = g q := by
  obtain ⟨σ, N, -, hqN, -, -, hy⟩ := A.isSmoothPartition.exists_finset _ hq
  rw [A.apply_eq_sum τ g (hy _ hqN).1]
  conv_rhs => rw [← one_smul ℝ (g q), ← (hy _ hqN).2, Finset.sum_smul]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  by_cases ha : A.weight a (τ q.1, q.2) = 0
  · simp [ha]
  · congr 1
    conv_rhs => rw [← one_smul ℝ (g q), ← A.sum_coeff a, Finset.sum_smul]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [h a i ha]

/-- The operator commutes with linear maps of fibre spaces which keep the times and with linear
maps of values. -/
theorem apply_comp {E' F' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [NormedAddCommGroup F'] [NormedSpace ℝ F'] {τ : E →L[ℝ] T} {τ' : E' →L[ℝ] T}
    (p : E →L[ℝ] E') (hp : ∀ e, τ' (p e) = τ e) (L : F' →L[ℝ] F) (g : E' × V → F') {q : E × V}
    (hq : (τ q.1, q.2) ∈ Bx) :
    A.apply τ (fun y ↦ L (g (p y.1, y.2))) q = L (A.apply τ' g (p q.1, q.2)) := by
  obtain ⟨σ, N, -, hqN, -, -, hy⟩ := A.isSmoothPartition.exists_finset _ hq
  rw [A.apply_eq_sum τ _ (hy _ hqN).1, A.apply_eq_sum τ' g (q := (p q.1, q.2)) (σ := σ)
    (by simpa [hp] using (hy _ hqN).1)]
  simp [hp]

end ParamOperator

variable {ι : Type} {E F : ι → Type} [∀ j, NormedAddCommGroup (E j)] [∀ j, NormedSpace ℝ (E j)]
  [∀ j, NormedAddCommGroup (F j)] [∀ j, NormedSpace ℝ (F j)]
  {W : ∀ j, Set (E j × V)} {g : ∀ j, E j × V → F j} {H : Set V}

/-- Maps are smooth relative to a set of parameters by common combinations of
reparametrisations. -/
def IsCommonRelSmooth (g : ∀ j, E j × V → F j) (W : ∀ j, Set (E j × V)) (H : Set V) : Prop :=
  ∀ s₀ ∈ H, ∃ (m : ℕ) (c : Fin m → ℝ) (ψ : Fin m → V → V) (O : Set V), IsOpen O ∧ s₀ ∈ O ∧
    ∑ i, c i = 1 ∧ (∀ i, ψ i s₀ = s₀ ∧ Continuous (ψ i) ∧ ∀ j,
      ContDiffOn ℝ ∞ (fun x : E j × V ↦ g j (x.1, ψ i x.2))
        ((fun x : E j × V ↦ (x.1, ψ i x.2)) ⁻¹' W j)) ∧
    ∀ s ∈ O ∩ H, ∀ j e, (∀ i, (e, ψ i s) ∈ W j) → ∑ i, c i • g j (e, ψ i s) = g j (e, s)

/-- Near each parameter an affine combination of reparametrisations is exact over the relative
set and keeps the jets finely on compact sets. -/
theorem exists_combination [Finite ι] (hW : ∀ j, IsOpen (W j))
    (hg : ∀ j, IsSmoothAlongFibres (g j) (W j)) (hH : IsClosed H)
    (hgH : IsCommonRelSmooth g W H) {C : ∀ j, Set (E j × V)} (hC : ∀ j, IsCompact (C j))
    (hCW : ∀ j, C j ⊆ W j) {D : ∀ j, Set ((E j × V) × V)} (hDo : ∀ j, IsOpen (D j))
    (hD : ∀ j, ∀ q ∈ W j, (q, q.2) ∈ D j) {δ : ℝ} (hδ : 0 < δ) (s₁ : V) :
    ∃ (m : ℕ) (c : Fin m → ℝ) (ψ : Fin m → V → V) (U : Set V), IsOpen U ∧ s₁ ∈ U ∧
      ∑ i, c i = 1 ∧ (∀ i, Continuous (ψ i)) ∧
      (∀ i j, ContDiffOn ℝ ∞ (fun x : E j × V ↦ g j (x.1, ψ i x.2))
        ((fun x : E j × V ↦ (x.1, ψ i x.2)) ⁻¹' W j)) ∧
      (∀ s ∈ U ∩ H, ∀ j e, (∀ i, (e, ψ i s) ∈ W j) →
        ∑ i, c i • g j (e, ψ i s) = g j (e, s)) ∧
      ∀ j, ∀ q ∈ C j, q.2 ∈ U → (∀ i, (q.1, ψ i q.2) ∈ W j ∧ (q, ψ i q.2) ∈ D j) ∧
        ‖∑ i, c i • fibreJet (g j) (q.1, ψ i q.2) - fibreJet (g j) q‖ < δ := by
  obtain ⟨m, c, ψ, O, hO, hsO, hc, hψ, hexact⟩ : ∃ (m : ℕ) (c : Fin m → ℝ) (ψ : Fin m → V → V)
      (O : Set V), IsOpen O ∧ s₁ ∈ O ∧ ∑ i, c i = 1 ∧ (∀ i, ψ i s₁ = s₁ ∧ Continuous (ψ i) ∧
        ∀ j, ContDiffOn ℝ ∞ (fun x : E j × V ↦ g j (x.1, ψ i x.2))
          ((fun x : E j × V ↦ (x.1, ψ i x.2)) ⁻¹' W j)) ∧
      ∀ s ∈ O ∩ H, ∀ j e, (∀ i, (e, ψ i s) ∈ W j) →
        ∑ i, c i • g j (e, ψ i s) = g j (e, s) := by
    by_cases hs : s₁ ∈ H
    · exact hgH s₁ hs
    refine ⟨1, fun _ ↦ 1, fun _ _ ↦ s₁, Hᶜ, hH.isOpen_compl, hs, by simp,
      fun i ↦ ⟨rfl, continuous_const, fun j x hx ↦ ?_⟩, fun s hs' ↦ absurd hs'.2 hs'.1⟩
    have hx' : (x.1, s₁) ∈ W j := hx
    exact (ContDiffAt.comp (g := fun e ↦ g j (e, s₁)) x ((hg j).1 (x.1, s₁) hx')
      contDiffAt_fst).contDiffWithinAt
  have hev : ∀ j, ∀ᶠ s in 𝓝 s₁, ∀ q ∈ C j, q.2 = s →
      (∀ i, (q.1, ψ i q.2) ∈ W j ∧ (q, ψ i q.2) ∈ D j) ∧
      ‖∑ i, c i • fibreJet (g j) (q.1, ψ i q.2) - fibreJet (g j) q‖ < δ := by
    intro j
    refine (hC j).eventually_forall_of_forall_eventually fun q hq ↦ ?_
    by_cases hqs : q.2 = s₁
    · have hcont : ∀ i, ContinuousAt (fun z : V × (E j × V) ↦ (z.2.1, ψ i z.2.2)) (s₁, q) :=
        fun i ↦ (continuous_snd.fst.prodMk ((hψ i).2.1.comp continuous_snd.snd)).continuousAt
      have hfix : ∀ i, (q.1, ψ i q.2) = q := fun i ↦ by
        rw [hqs, (hψ i).1]
        exact Prod.ext rfl hqs.symm
      have hj := (continuousOn_fibreJet (hW j) (hg j)).continuousAt
        ((hW j).mem_nhds (hCW j hq))
      have hdiag : ∀ i, ContinuousAt (fun z : V × (E j × V) ↦ (z.2, ψ i z.2.2)) (s₁, q) :=
        fun i ↦ (continuous_snd.prodMk ((hψ i).2.1.comp continuous_snd.snd)).continuousAt
      have hψq : ∀ i, ψ i q.2 = q.2 := fun i ↦ congrArg Prod.snd (hfix i)
      refine ((eventually_all.2 fun i ↦ ((hcont i).eventually_mem
        ((hW j).mem_nhds ((hfix i).symm ▸ hCW j hq))).and ((hdiag i).eventually_mem
          ((hDo j).mem_nhds ((hψq i).symm ▸ hD j q (hCW j hq))))).and ?_).mono fun z hz _ ↦ hz
      have h : ContinuousAt (fun z : V × (E j × V) ↦
          ‖∑ i, c i • fibreJet (g j) (z.2.1, ψ i z.2.2) - fibreJet (g j) z.2‖) (s₁, q) := by
        refine (continuous_norm (E := F j × (E j →L[ℝ] F j) ×
          (E j →L[ℝ] E j →L[ℝ] F j))).continuousAt.comp' (ContinuousAt.sub
            (G := F j × (E j →L[ℝ] F j) × (E j →L[ℝ] E j →L[ℝ] F j)) ?_ ?_)
        · exact tendsto_finsetSum _ fun i _ ↦
            (hj.comp_of_eq (hcont i) (hfix i)).const_smul (c i)
        · exact hj.comp_of_eq continuous_snd.continuousAt rfl
      refine h.eventually_lt continuousAt_const ?_
      simp only [hfix, ← Finset.sum_smul, hc, one_smul]
      rw [sub_self]
      exact (norm_zero (E := F j × (E j →L[ℝ] F j) × (E j →L[ℝ] E j →L[ℝ] F j))).trans_lt hδ
    · have hne : ∀ᶠ z in 𝓝 (s₁, q), z.2.2 ≠ z.1 :=
        ((isOpen_ne_fun continuous_snd.snd continuous_fst).mem_nhds hqs)
      exact hne.mono fun z hz h ↦ absurd h hz
  obtain ⟨U, hUsub, hU, hsU⟩ :=
    eventually_nhds_iff.1 ((eventually_all.2 hev).and (hO.mem_nhds hsO))
  exact ⟨m, c, ψ, U, hU, hsU, hc, fun i ↦ (hψ i).2.1, fun i j ↦ (hψ i).2.2 j,
    fun s hs ↦ hexact s ⟨(hUsub s hs.1).2, hs.2⟩,
    fun j q hq hqU ↦ (hUsub q.2 hqU).1 j q hq rfl⟩

omit [NormedSpace ℝ V] in
/-- Near a compact set only finitely many members of a partition of unity are not zero. -/
theorem exists_finset_eventually_eq_zero {X κ : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {M : Set X} {U : κ → Set X} {ρ : κ → X → ℝ} (hρ : IsSmoothPartition M U ρ) {K : Set X}
    (hK : IsCompact K) (hKM : K ⊆ M) :
    ∃ P : Finset κ, ∀ x ∈ K, ∀ i ∉ P, ρ i =ᶠ[𝓝 x] 0 := by
  classical
  refine hK.induction_on ⟨∅, fun _ h ↦ h.elim⟩ (fun _ _ hst ⟨P, hP⟩ ↦
    ⟨P, fun x hx ↦ hP x (hst hx)⟩) (fun _ _ ⟨P, hP⟩ ⟨P', hP'⟩ ↦ ⟨P ∪ P', fun x hx i hi ↦ ?_⟩)
    fun x hx ↦ ?_
  · rw [Finset.notMem_union] at hi
    rcases hx with hx | hx
    exacts [hP x hx i hi.1, hP' x hx i hi.2]
  · obtain ⟨t, N, hN, hxN, -, -, hy⟩ := hρ.exists_finset x (hKM hx)
    exact ⟨N, mem_nhdsWithin_of_mem_nhds (hN.mem_nhds hxN), t, fun y hyN i hi ↦
      eventually_of_mem (hN.mem_nhds hyN) fun z hz ↦ (hy z hz).1 i hi⟩

/-- A partition of unity in times and parameters, refined by partitions in the parameter alone,
gives a partition of unity, which is near each point given by finitely many members of each. -/
theorem isSmoothPartition_sigma {κ : Type} {K : κ → Type} {Bt : κ → Set (T × V)}
    {Bs : κ → Set V} {U : ∀ p, K p → Set V} {ρ : κ → T × V → ℝ} {β : ∀ p, K p → V → ℝ}
    (hBx : IsOpen Bx) (hρ : IsSmoothPartition Bx Bt ρ) (hBs : ∀ p, IsOpen (Bs p))
    (hmem : ∀ p, ∀ x ∈ Bt p, x.2 ∈ Bs p)
    (hβ : ∀ p, IsSmoothPartition (Bs p) (U p) (β p)) :
    IsSmoothPartition Bx (fun _ ↦ univ)
        (fun (a : Σ p, K p) (x : T × V) ↦ ρ a.1 x * β a.1 a.2 x.2) ∧
      ∀ x ∈ Bx, ∃ (t : Finset κ) (tp : ∀ p, Finset (K p)) (M : Set (T × V)),
        IsOpen M ∧ x ∈ M ∧ M ⊆ Bx ∧ (∀ p ∈ t, M ⊆ Bt p) ∧
        (∀ y ∈ M, (∀ p ∉ t, ρ p y = 0) ∧ ∑ p ∈ t, ρ p y = 1) ∧
        ∀ p ∈ t, ∀ y ∈ M, (∀ b ∉ tp p, β p b y.2 = 0) ∧ ∑ b ∈ tp p, β p b y.2 = 1 ∧
          ∀ b ∈ tp p, y.2 ∈ U p b := by
  classical
  have hloc : ∀ x ∈ Bx, ∃ (t : Finset κ) (tp : ∀ p, Finset (K p)) (M : Set (T × V)),
      IsOpen M ∧ x ∈ M ∧ M ⊆ Bx ∧ (∀ p ∈ t, M ⊆ Bt p) ∧
      (∀ y ∈ M, (∀ p ∉ t, ρ p y = 0) ∧ ∑ p ∈ t, ρ p y = 1) ∧
      ∀ p ∈ t, ∀ y ∈ M, (∀ b ∉ tp p, β p b y.2 = 0) ∧ ∑ b ∈ tp p, β p b y.2 = 1 ∧
        ∀ b ∈ tp p, y.2 ∈ U p b := by
    intro x hx
    obtain ⟨t, M, hM, hxM, hMB, hMp, hy⟩ := hρ.exists_finset x hx
    have hp : ∀ p, ∃ (tp : Finset (K p)) (Np : Set V),
        IsOpen Np ∧ x.2 ∈ Np ∧ (p ∈ t → ∀ s ∈ Np, (∀ b ∉ tp, β p b s = 0) ∧
          ∑ b ∈ tp, β p b s = 1 ∧ ∀ b ∈ tp, s ∈ U p b) := by
      intro p
      by_cases hp : p ∈ t
      · obtain ⟨tp, Np, hNp, hxN, -, hNU, hyp⟩ :=
          (hβ p).exists_finset x.2 (hmem p x (hMp p hp hxM))
        exact ⟨tp, Np, hNp, hxN, fun _ s hs ↦
          ⟨(hyp s hs).1, (hyp s hs).2, fun b hb ↦ hNU b hb hs⟩⟩
      · exact ⟨∅, univ, isOpen_univ, trivial, fun h ↦ absurd h hp⟩
    choose tp Np hNp hxNp hyp using hp
    exact ⟨t, tp, M ∩ Prod.snd ⁻¹' ⋂ p ∈ t, Np p,
      hM.inter ((isOpen_biInter_finset fun p _ ↦ hNp p).preimage continuous_snd),
      ⟨hxM, mem_iInter₂.2 fun p _ ↦ hxNp p⟩, fun y hy' ↦ hMB hy'.1,
      fun p hp y hy' ↦ hMp p hp hy'.1, fun y hy' ↦ hy y hy'.1,
      fun p hp y hy' ↦ hyp p hp y.2 (mem_iInter₂.1 hy'.2 p hp)⟩
  refine ⟨⟨fun a x hx ↦ ContDiffAt.contDiffWithinAt ?_,
    fun a x ↦ mul_nonneg (hρ.nonneg _ _) ((hβ a.1).nonneg _ _), fun x hx ↦ ?_⟩, hloc⟩
  · obtain ⟨t, tp, M, hM, hxM, -, hMp, hy, -⟩ := hloc x hx
    by_cases ha : a.1 ∈ t
    · exact ((hρ.contDiffOn a.1).contDiffAt (hBx.mem_nhds hx)).mul
        ((((hβ a.1).contDiffOn a.2).contDiffAt ((hBs a.1).mem_nhds
          (hmem _ x (hMp _ ha hxM)))).comp x contDiffAt_snd)
    · refine contDiffAt_const.congr_of_eventuallyEq (f := fun _ ↦ (0 : ℝ))
        (eventually_of_mem (hM.mem_nhds hxM) fun y hy' ↦ ?_)
      simp [(hy y hy').1 a.1 ha]
  · obtain ⟨t, tp, M, hM, hxM, hMB, -, hy, hyp⟩ := hloc x hx
    refine ⟨t.sigma tp, M, hM, hxM, hMB, fun a _ ↦ subset_univ _,
      fun y hy' ↦ ⟨fun a ha ↦ ?_, ?_⟩⟩
    · by_cases hp : a.1 ∈ t
      · have hb : a.2 ∉ tp a.1 := fun hb ↦ ha (Finset.mem_sigma.2 ⟨hp, hb⟩)
        simp [(hyp a.1 hp y hy').1 a.2 hb]
      · simp [(hy y hy').1 a.1 hp]
    · rw [Finset.sum_sigma]
      refine Eq.trans (Finset.sum_congr rfl fun p hp ↦ ?_) (hy y hy').2
      simp only [← Finset.mul_sum, (hyp p hp y hy').2.1, mul_one]

/-- The jet of a map glued by functions adding up to one differs from the jet of a map by the
products of the jets of the functions that matter near the point with the differences of jets. -/
theorem fibreJet_glue_sub {κ E F P : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace P] {t : Finset κ}
    {M : Set (E × P)} (hM : IsOpen M) {c : κ → E × P → ℝ} {k : κ → E × P → F}
    {g g' : E × P → F} (hc : ∀ p ∈ t, IsSmoothAlongFibres (c p) M)
    (hk : ∀ p ∈ t, IsSmoothAlongFibres (k p) M) (hg : IsSmoothAlongFibres g M)
    (hg' : IsSmoothAlongFibres g' M) (hsum : ∀ y ∈ M, ∑ p ∈ t, c p y = 1)
    (heq : EqOn g' (fun y ↦ ∑ p ∈ t, c p y • k p y) M) {q : E × P} (hq : q ∈ M) :
    ∃ R ⊆ t, (∀ p ∈ R, ¬c p =ᶠ[𝓝 q] 0) ∧ fibreJet g' q - fibreJet g q =
      ∑ p ∈ R, jetSMul (fibreJet (c p) q) (fibreJet (k p) q - fibreJet g q) := by
  classical
  refine ⟨t.filter fun p ↦ ¬c p =ᶠ[𝓝 q] 0, Finset.filter_subset _ _,
    fun p hp ↦ (Finset.mem_filter.1 hp).2, ?_⟩
  have hkg : ∀ p ∈ t, IsSmoothAlongFibres (fun y ↦ k p y - g y) M := fun p hp ↦
    IsSmoothAlongFibres.congr ((hk p hp).add (hg.comp_left (-ContinuousLinearMap.id ℝ F)))
      hM fun x _ ↦ by simp [sub_eq_add_neg]
  have heq' : EqOn (fun y ↦ g' y - g y) (fun y ↦ ∑ p ∈ t, c p y • (k p y - g y)) M :=
    fun y hy ↦ by
      show g' y - g y = _
      rw [show g' y = _ from heq hy]
      simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hsum y hy, one_smul]
  rw [← fibreJet_sub hM hg' hg hq, fibreJet_congr hM heq' hq, fibreJet_sum t hM (fun p hp ↦
    isSmoothAlongFibres_smul hM (hc p hp) (hkg p hp)) hq, Finset.sum_filter]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  rw [fibreJet_smul hM (hc p hp) (hkg p hp) hq, fibreJet_sub hM (hk p hp) hg hq]
  split_ifs with h
  swap
  · rfl
  · obtain ⟨O, hOz, hO, hqO⟩ := eventually_nhds_iff.1 h
    rw [fibreJet_eq_zero hO hOz hqO, jetSMul_zero_left]

/-- Terms which are small against margins, as many as these allow, add up to less than one of the
margins. -/
theorem exists_norm_sum_lt {κ A : Type} [NormedAddCommGroup A] {R : Finset κ} (hR : R.Nonempty)
    {v : κ → A} {ε : κ → ℝ} (hε : ∀ p, 0 < ε p) {P : κ → Finset κ} (hsub : ∀ p ∈ R, R ⊆ P p)
    (hv : ∀ p ∈ R, ‖v p‖ < ε p / ((P p).card + 1)) :
    ∃ p₀ ∈ R, ‖∑ p ∈ R, v p‖ < ε p₀ := by
  obtain ⟨p₀, hp₀, hmax⟩ := Finset.exists_max_image R ε hR
  have hterm : ∀ p ∈ R, ‖v p‖ < ε p₀ / R.card := fun p hp ↦ (hv p hp).trans_le
    (div_le_div₀ (hε p₀).le (hmax p hp) (Nat.cast_pos.2 hR.card_pos)
      ((Nat.cast_le.2 (Finset.card_le_card (hsub p hp))).trans
        (le_add_of_nonneg_right zero_le_one)))
  refine ⟨p₀, hp₀, (norm_sum_le _ _).trans_lt ((Finset.sum_lt_sum_of_nonempty hR hterm).trans_eq
    ?_)⟩
  rw [Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hR.card_pos.ne')]

omit [NormedSpace ℝ V] in
/-- An open condition on jets along a segment at a point holds along it nearby. -/
theorem eventually_segment_mem {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {M : Set (E × V)} (hM : IsOpen M)
    {g g' : E × V → F} (hg : IsSmoothAlongFibres g M) (hg' : IsSmoothAlongFibres g' M)
    {Ω : Set ((E × V) × (F × (E →L[ℝ] F) × (E →L[ℝ] E →L[ℝ] F)))} (hΩ : IsOpen Ω) {q : E × V}
    (hq : q ∈ M) (h : ∀ s ∈ Icc (0 : ℝ) 1,
      (q, fibreJet g q + s • (fibreJet g' q - fibreJet g q)) ∈ Ω) :
    ∀ᶠ y in 𝓝 q, ∀ s ∈ Icc (0 : ℝ) 1,
      (y, fibreJet g y + s • (fibreJet g' y - fibreJet g y)) ∈ Ω := by
  refine isCompact_Icc.eventually_forall_of_forall_eventually fun s hs ↦ ?_
  have h1 := ((continuousOn_fibreJet hM hg).continuousAt (hM.mem_nhds hq)).comp_of_eq
    (f := fun z : (E × V) × ℝ ↦ z.1) (y := q) continuous_fst.continuousAt rfl (x := (q, s))
  have h2 := ((continuousOn_fibreJet hM hg').continuousAt (hM.mem_nhds hq)).comp_of_eq
    (f := fun z : (E × V) × ℝ ↦ z.1) (y := q) continuous_fst.continuousAt rfl (x := (q, s))
  refine ContinuousAt.eventually_mem (f := fun z : (E × V) × ℝ ↦
    (z.1, fibreJet g z.1 + z.2 • (fibreJet g' z.1 - fibreJet g z.1))) ?_
      (hΩ.mem_nhds (h s hs))
  exact continuous_fst.continuousAt.prodMk (h1.add (continuous_snd.continuousAt.smul
    (ContinuousAt.sub (G := F × (E →L[ℝ] F) × (E →L[ℝ] E →L[ℝ] F)) h2 h1)))

/-- **The smoothing operator.** For finitely many maps smooth along fibres, smooth relative to a
closed set of parameters by common combinations, open conditions on their jets, and subsets of
their domains which are compact over compact sets of times and parameters, one operator gives
near these subsets smooth maps, equal to the given ones over the closed set, along whose segments
the conditions hold, and its reparametrisations that matter stay near the parameters. -/
theorem exists_paramOperator [Finite ι] [FiniteDimensional ℝ T] [FiniteDimensional ℝ V]
    (τ : ∀ j, E j →L[ℝ] T) (hBx : IsOpen Bx) (hW : ∀ j, IsOpen (W j))
    (hg : ∀ j, IsSmoothAlongFibres (g j) (W j)) (hH : IsClosed H)
    (hgH : IsCommonRelSmooth g W H) {N : ∀ j, Set (E j × V)} (hNW : ∀ j, N j ⊆ W j)
    (hN : ∀ j, ∀ K ⊆ Bx, IsCompact K →
      IsCompact (N j ∩ (fun q : E j × V ↦ (τ j q.1, q.2)) ⁻¹' K))
    {Ω : ∀ j, Set ((E j × V) × (F j × (E j →L[ℝ] F j) × (E j →L[ℝ] E j →L[ℝ] F j)))}
    (hΩo : ∀ j, IsOpen (Ω j)) (hΩ : ∀ j, ∀ q ∈ W j, (q, fibreJet (g j) q) ∈ Ω j)
    {D : ∀ j, Set ((E j × V) × V)} (hDo : ∀ j, IsOpen (D j))
    (hD : ∀ j, ∀ q ∈ W j, (q, q.2) ∈ D j) :
    ∃ A : ParamOperator Bx, ∀ j, ∃ W' : Set (E j × V), IsOpen W' ∧ W' ⊆ W j ∧
      (∀ q ∈ W', (τ j q.1, q.2) ∈ Bx) ∧ (∀ q ∈ N j, (τ j q.1, q.2) ∈ Bx → q ∈ W') ∧
      (∀ q ∈ W', ∀ a i, A.weight a (τ j q.1, q.2) ≠ 0 →
        (q.1, A.shift a i q.2) ∈ W j ∧ (q, A.shift a i q.2) ∈ D j) ∧
      ContDiffOn ℝ ∞ (A.apply (τ j) (g j)) W' ∧
      EqOn (A.apply (τ j) (g j)) (g j) (W' ∩ Prod.snd ⁻¹' H) ∧
      ∀ q ∈ W', ∀ t ∈ Icc (0 : ℝ) 1, (q, fibreJet (g j) q +
        t • (fibreJet (A.apply (τ j) (g j)) q - fibreJet (g j) q)) ∈ Ω j := by
  classical
  have := FiniteDimensional.proper ℝ T
  have := FiniteDimensional.proper ℝ V
  let π : ∀ j, E j × V → T × V := fun j q ↦ (τ j q.1, q.2)
  have hπs : ∀ j, ContDiff ℝ ∞ (π j) := fun j ↦
    ((τ j).contDiff.comp contDiff_fst).prodMk contDiff_snd
  -- the boxes and their partition
  have hbox : ∀ p : Bx, ∃ r > 0, Metric.closedBall (p : T × V) r ⊆ Bx := fun p ↦
    Metric.nhds_basis_closedBall.mem_iff.1 (hBx.mem_nhds p.2)
  choose r hr hrsub using hbox
  let Kp : Bx → Set (T × V) := fun p ↦ Metric.closedBall (p : T × V) (r p)
  have hK : ∀ p, IsCompact (Kp p) := fun p ↦ ProperSpace.isCompact_closedBall _ _
  obtain ⟨ρ, hρ⟩ := exists_smoothPartition hBx (fun p : Bx ↦ Metric.ball (p : T × V) (r p))
    (fun _ ↦ Metric.isOpen_ball) fun x hx ↦ mem_iUnion.2 ⟨⟨x, hx⟩, Metric.mem_ball_self (hr _)⟩
  have hρc : ∀ j p, ContDiffOn ℝ ∞ (fun q ↦ ρ p (π j q)) (π j ⁻¹' Bx) := fun j p ↦
    (hρ.contDiffOn p).comp (hπs j).contDiffOn fun q hq ↦ hq
  have hπBx : ∀ j, IsOpen (π j ⁻¹' Bx) := fun j ↦ hBx.preimage (hπs j).continuous
  have hρs : ∀ j p, IsSmoothAlongFibres (fun q ↦ ρ p (π j q)) (π j ⁻¹' Bx) := fun j p ↦
    isSmoothAlongFibres_of_contDiffOn (hπBx j) (hρc j p)
  -- the members that matter near a box are finitely many
  choose P hP using fun p : Bx ↦ exists_finset_eventually_eq_zero hρ (hK p) (hrsub p)
  -- the margins
  let C : ∀ j, Bx → Set (E j × V) := fun j p ↦ N j ∩ π j ⁻¹' Kp p
  have hC : ∀ j p, IsCompact (C j p) := fun j p ↦ hN j _ (hrsub p) (hK p)
  choose ε hε hεΩ using fun j (p : Bx) ↦
    exists_margin (hW j) (hg j) (hΩo j) (hΩ j) (hC j p) fun q hq ↦ hNW j hq.1
  have hδ : ∀ p : Bx, ∃ δ > 0, ∀ j, ∀ q ∈ C j p,
      ∀ v : F j × (E j →L[ℝ] F j) × (E j →L[ℝ] E j →L[ℝ] F j), ‖v‖ < δ →
        ‖jetSMul (fibreJet (fun q ↦ ρ p (π j q)) q) v‖ < ε j p / ((P p).card + 1) := by
    intro p
    have hev : ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ j, ∀ q ∈ C j p,
        ∀ v : F j × (E j →L[ℝ] F j) × (E j →L[ℝ] E j →L[ℝ] F j), ‖v‖ < δ →
          ‖jetSMul (fibreJet (fun q ↦ ρ p (π j q)) q) v‖ < ε j p / ((P p).card + 1) := by
      refine eventually_all.2 fun j ↦ ?_
      obtain ⟨d, hd, hd'⟩ := exists_margin_smul (F := F j) (hπBx j) (hρs j p) (hC j p)
        (fun q hq ↦ hrsub p hq.2) (div_pos (hε j p) (Nat.cast_add_one_pos (P p).card))
      filter_upwards [Ioo_mem_nhdsGT hd] with δ hδ q hq v hv using hd' q hq v (hv.trans hδ.2)
    obtain ⟨δ, hδ, hδ'⟩ := (hev.and self_mem_nhdsWithin).exists
    exact ⟨δ, hδ', hδ⟩
  choose δ hδ hδε using hδ
  -- the combinations and their partitions in the parameter
  choose m c ψ U hU hsU hc hψ hψs hexact hfine using fun (p : Bx) ↦
    exists_combination hW hg hH hgH (fun j ↦ hC j p) (fun j q hq ↦ hNW j hq.1) hDo hD (hδ p)
  choose β hβ using fun p : Bx ↦ exists_smoothPartition (Metric.isOpen_ball (x := (p : T × V).2)
    (ε := r p)) (fun b : Metric.ball (p : T × V).2 (r p) ↦ U p b) (fun b ↦ hU p b)
      fun s hs ↦ mem_iUnion.2 ⟨⟨s, hs⟩, hsU p s⟩
  have hball : ∀ (p : Bx), ∀ x ∈ Metric.ball (p : T × V) (r p),
      x.2 ∈ Metric.ball (p : T × V).2 (r p) := fun p x hx ↦
    Metric.mem_ball.2 (lt_of_le_of_lt (le_max_right _ _)
      ((Prod.dist_eq).symm.trans_lt (Metric.mem_ball.1 hx)))
  let w : (Σ p : Bx, Metric.ball (p : T × V).2 (r p)) → T × V → ℝ := fun a x ↦
    ρ a.1 x * β a.1 a.2 x.2
  obtain ⟨hw, hloc⟩ := isSmoothPartition_sigma hBx hρ (fun _ ↦ Metric.isOpen_ball) hball hβ
  let A : ParamOperator Bx :=
    { Index := Σ p : Bx, Metric.ball (p : T × V).2 (r p)
      size := fun a ↦ m a.1 a.2
      weight := w
      coeff := fun a ↦ c a.1 a.2
      shift := fun a ↦ ψ a.1 a.2
      sum_coeff := fun a ↦ hc a.1 a.2
      continuous_shift := fun a ↦ hψ a.1 a.2
      isSmoothPartition := hw }
  refine ⟨A, fun j ↦ ?_⟩
  let g' : E j × V → F j := A.apply (τ j) (g j)
  let Mset : Set (Set (E j × V)) := {M | IsOpen M ∧ M ⊆ W j ∧ (∀ q ∈ M, π j q ∈ Bx) ∧
    (∀ q ∈ M, ∀ a i, A.weight a (π j q) ≠ 0 →
      (q.1, A.shift a i q.2) ∈ W j ∧ (q, A.shift a i q.2) ∈ D j) ∧
    ContDiffOn ℝ ∞ g' M ∧ EqOn g' (g j) (M ∩ Prod.snd ⁻¹' H) ∧ ∀ q ∈ M, ∀ s ∈ Icc (0 : ℝ) 1,
      (q, fibreJet (g j) q + s • (fibreJet g' q - fibreJet (g j) q)) ∈ Ω j}
  refine ⟨⋃₀ Mset, isOpen_sUnion fun M hM ↦ hM.1, sUnion_subset fun M hM ↦ hM.2.1,
    fun q ⟨M, hM, hq⟩ ↦ hM.2.2.1 q hq, fun q hqN hqB ↦ ?_,
    fun q ⟨M, hM, hq⟩ ↦ hM.2.2.2.1 q hq, fun q ⟨M, hM, hq⟩ ↦
      (hM.2.2.2.2.1.contDiffAt (hM.1.mem_nhds hq)).contDiffWithinAt,
    fun q ⟨⟨M, hM, hq⟩, hqH⟩ ↦ hM.2.2.2.2.2.1 ⟨hq, hqH⟩,
    fun q ⟨M, hM, hq⟩ ↦ hM.2.2.2.2.2.2 q hq⟩
  obtain ⟨t, tp, M₀, hM₀, hqM₀, hM₀B, hMp, hy, hyp⟩ := hloc _ hqB
  let M : Set (E j × V) := (W j ∩ π j ⁻¹' M₀) ∩ ⋂ a ∈ t.sigma tp, ⋂ i,
    (fun y : E j × V ↦ (y.1, A.shift a i y.2)) ⁻¹' W j ∩
      (fun y : E j × V ↦ (y, A.shift a i y.2)) ⁻¹' D j
  have hM : IsOpen M := ((hW j).inter (hM₀.preimage (hπs j).continuous)).inter
    (isOpen_biInter_finset fun a _ ↦ isOpen_iInter_of_finite fun i ↦ ((hW j).preimage
      (continuous_fst.prodMk ((A.continuous_shift a i).comp continuous_snd))).inter
        ((hDo j).preimage
          (continuous_id.prodMk ((A.continuous_shift a i).comp continuous_snd))))
  have hqC : ∀ p ∈ t, q ∈ C j p := fun p hp ↦
    ⟨hqN, Metric.ball_subset_closedBall (hMp p hp hqM₀)⟩
  have hqM : q ∈ M := ⟨⟨hNW j hqN, hqM₀⟩, mem_iInter₂.2 fun a ha ↦ mem_iInter.2 fun i ↦
    (hfine a.1 a.2 j q (hqC _ (Finset.mem_sigma.1 ha).1)
      ((hyp a.1 (Finset.mem_sigma.1 ha).1 _ hqM₀).2.2 a.2 (Finset.mem_sigma.1 ha).2)).1 i⟩
  have hshift : ∀ y ∈ M, ∀ p ∈ t, ∀ b ∈ tp p, ∀ i, (y.1, ψ p b i y.2) ∈ W j :=
    fun y hy' p hp b hb i ↦ (mem_iInter.1
      (mem_iInter₂.1 hy'.2 ⟨p, b⟩ (Finset.mem_sigma.2 ⟨hp, hb⟩)) i).1
  -- the finite sums
  let k : Bx → E j × V → F j := fun p y ↦ ∑ b ∈ tp p,
    β p b y.2 • ∑ i, c p b i • g j (y.1, ψ p b i y.2)
  have hterm : ∀ p ∈ t, ∀ b ∈ tp p, ∀ i,
      ContDiffOn ℝ ∞ (fun y : E j × V ↦ g j (y.1, ψ p b i y.2)) M := fun p hp b hb i ↦
    (hψs p b i j).mono fun y hy' ↦ hshift y hy' p hp b hb i
  have hβs : ∀ p ∈ t, ∀ b, ContDiffOn ℝ ∞ (fun y : E j × V ↦ β p b y.2) M := fun p hp b ↦
    ((hβ p).contDiffOn b).comp contDiffOn_snd fun y (hy' : y ∈ M) ↦
      hball p _ (hMp p hp hy'.1.2)
  have hks : ∀ p ∈ t, ContDiffOn ℝ ∞ (k p) M := fun p hp ↦ ContDiffOn.sum fun b hb ↦
    (hβs p hp b).smul (ContDiffOn.sum fun i _ ↦ (hterm p hp b hb i).const_smul _)
  have hzero : ∀ y ∈ M, ∀ a ∉ t.sigma tp, w a (π j y) = 0 := fun y hy' a ha ↦ by
    by_cases hp : a.1 ∈ t
    · have hb : a.2 ∉ tp a.1 := fun hb ↦ ha (Finset.mem_sigma.2 ⟨hp, hb⟩)
      exact mul_eq_zero_of_right _ ((hyp a.1 hp _ hy'.1.2).1 a.2 hb)
    · exact mul_eq_zero_of_left ((hy _ hy'.1.2).1 a.1 hp) _
  have heq : EqOn g' (fun y ↦ ∑ p ∈ t, ρ p (π j y) • k p y) M := fun y hy' ↦ by
    have hz : ∀ a ∉ t.sigma tp, A.weight a (τ j y.1, y.2) = 0 := fun a ha ↦ hzero y hy' a ha
    show A.apply (τ j) (g j) y = _
    rw [A.apply_eq_sum (τ j) (g j) hz, Finset.sum_sigma]
    simp only [k, A, w, π, Finset.smul_sum, smul_smul, mul_assoc]
  have hgM : IsSmoothAlongFibres (g j) M := (hg j).mono fun y hy' ↦ hy'.1.1
  have hρM : ∀ p, ContDiffOn ℝ ∞ (fun y ↦ ρ p (π j y)) M := fun p ↦
    (hρc j p).mono fun y hy' ↦ hM₀B hy'.1.2
  have hg'M : ContDiffOn ℝ ∞ g' M :=
    (ContDiffOn.sum fun p hp ↦ (hρM p).smul (hks p hp)).congr heq
  have hH' : EqOn g' (g j) (M ∩ Prod.snd ⁻¹' H) := fun y ⟨hy', hyH⟩ ↦ by
    show g' y = g j y
    rw [show g' y = _ from heq hy']
    calc ∑ p ∈ t, ρ p (π j y) • k p y = ∑ p ∈ t, ρ p (π j y) • g j y := by
          refine Finset.sum_congr rfl fun p hp ↦ congrArg _ ?_
          calc k p y = ∑ b ∈ tp p, β p b y.2 • g j y := Finset.sum_congr rfl fun b hb ↦
                congrArg _ (hexact p b y.2 ⟨(hyp p hp _ hy'.1.2).2.2 b hb, hyH⟩ j y.1
                  (hshift y hy' p hp b hb))
            _ = g j y := by rw [← Finset.sum_smul, (hyp p hp _ hy'.1.2).2.1, one_smul]
      _ = g j y := by rw [← Finset.sum_smul, (hy _ hy'.1.2).2, one_smul]
  -- the jets at the point
  have hkfine : ∀ p ∈ t, ‖fibreJet (k p) q - fibreJet (g j) q‖ < δ p := by
    intro p hp
    have hsum : ∀ b ∈ tp p, IsSmoothAlongFibres
        (fun y : E j × V ↦ ∑ i, c p b i • g j (y.1, ψ p b i y.2)) M := fun b hb ↦
      isSmoothAlongFibres_of_contDiffOn hM
        (ContDiffOn.sum fun i _ ↦ (hterm p hp b hb i).const_smul _)
    have hj : fibreJet (k p) q =
        ∑ b ∈ tp p, β p b q.2 • ∑ i, c p b i • fibreJet (g j) (q.1, ψ p b i q.2) := by
      rw [fibreJet_sum (tp p) hM (g := fun b (y : E j × V) ↦
        β p b y.2 • ∑ i, c p b i • g j (y.1, ψ p b i y.2)) (fun b hb ↦ isSmoothAlongFibres_smul
          hM (isSmoothAlongFibres_of_contDiffOn hM (hβs p hp b)) (hsum b hb)) hqM]
      refine Finset.sum_congr rfl fun b hb ↦ ?_
      rw [fibreJet_const_smul hM (hsum b hb) hqM, fibreJet_sum Finset.univ hM
        (g := fun i (y : E j × V) ↦ c p b i • g j (y.1, ψ p b i y.2)) (fun i _ ↦
          isSmoothAlongFibres_of_contDiffOn hM ((hterm p hp b hb i).const_smul _)) hqM]
      refine congrArg _ (Finset.sum_congr rfl fun i _ ↦ ?_)
      exact fibreJet_const_smul (c := fun _ ↦ c p b i) hM
        (isSmoothAlongFibres_of_contDiffOn hM (hterm p hp b hb i)) hqM
    rw [hj]
    refine (dist_eq_norm (E := F j × (E j →L[ℝ] F j) × (E j →L[ℝ] E j →L[ℝ] F j)) _ _).symm
      |>.trans_lt (Metric.mem_ball.1 ((convex_ball
        (E := F j × (E j →L[ℝ] F j) × (E j →L[ℝ] E j →L[ℝ] F j)) (fibreJet (g j) q) (δ p)).sum_mem
          (fun b _ ↦ (hβ p).nonneg b _) (hyp p hp _ hqM₀).2.1
          fun b hb ↦ Metric.mem_ball.2 ((dist_eq_norm _ _).trans_lt ?_)))
    exact (hfine p b j q (hqC p hp) ((hyp p hp _ hqM₀).2.2 b hb)).2
  have hg's := isSmoothAlongFibres_of_contDiffOn hM hg'M
  obtain ⟨R, hRt, hRq, hdiff⟩ := fibreJet_glue_sub (c := fun p y ↦ ρ p (π j y)) hM
    (fun p _ ↦ (hρs j p).mono fun y hy' ↦ hM₀B hy'.1.2)
    (fun p hp ↦ isSmoothAlongFibres_of_contDiffOn hM (hks p hp)) hgM hg's
    (fun y hy' ↦ (hy _ hy'.1.2).2) heq hqM
  have hseg : ∀ s ∈ Icc (0 : ℝ) 1,
      (q, fibreJet (g j) q + s • (fibreJet g' q - fibreJet (g j) q)) ∈ Ω j := by
    intro s hs
    rcases R.eq_empty_or_nonempty with hR | hR
    · rw [hdiff, hR, Finset.sum_empty, smul_zero, add_zero]
      exact hΩ j q (hNW j hqN)
    obtain ⟨p₀, hp₀, hlt⟩ := exists_norm_sum_lt (A := F j × (E j →L[ℝ] F j) ×
      (E j →L[ℝ] E j →L[ℝ] F j)) hR (hε j) (P := P) (fun p hp p' hp' ↦ by
        by_contra hP'
        exact hRq p' hp' ((hπs j).continuous.continuousAt.eventually
          (hP p _ (hqC p (hRt hp)).2 p' hP')))
      fun p hp ↦ hδε p j q (hqC p (hRt hp)) _ (hkfine p (hRt hp))
    refine hεΩ j p₀ q (hqC p₀ (hRt hp₀)) _ ((norm_smul_le_self hs _).trans_lt ?_)
    rw [hdiff]
    exact hlt
  -- the conclusions hold on a neighbourhood of the point
  have hopen : ∀ᶠ y in 𝓝 q, y ∈ M ∧ ∀ s ∈ Icc (0 : ℝ) 1,
      (y, fibreJet (g j) y + s • (fibreJet g' y - fibreJet (g j) y)) ∈ Ω j :=
    Filter.Eventually.and (p := fun y ↦ y ∈ M) (hM.mem_nhds hqM)
      (eventually_segment_mem hM hgM hg's (hΩo j) hqM hseg)
  obtain ⟨O, hOsub, hO, hqO⟩ := eventually_nhds_iff.1 hopen
  refine ⟨O, ⟨hO, fun y hy' ↦ (hOsub y hy').1.1.1, fun y hy' ↦ hM₀B (hOsub y hy').1.1.2,
    fun y hy' a i ha ↦ ?_, hg'M.mono fun y hy' ↦ (hOsub y hy').1,
    fun y hy' ↦ hH' ⟨(hOsub y hy'.1).1, hy'.2⟩, fun y hy' ↦ (hOsub y hy').2⟩, hqO⟩
  have hyM := (hOsub y hy').1
  have ha' : a ∈ t.sigma tp := not_not.1 fun hmem ↦ ha (hzero y hyM a hmem)
  exact mem_iInter.1 (mem_iInter₂.1 hyM.2 a ha') i

end CobordismSingularities.Excision
