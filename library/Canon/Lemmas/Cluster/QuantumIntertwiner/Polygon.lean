/-
The operators of the polygon relations.
-/
import Canon.Lemmas.Cluster.QuantumIntertwiner.Elementary

/-!
# The operators of the polygons `(σ ∘ μ) ^ (h + 2)`

A composite `(σ ∘ μ) ^ n` is the composite of `n` mutations in the alternating directions `i`,
`j`, `i`, …, followed by a relabelling. For `n = h + 2` the feeds return and the operator is a
phase.

## Main definitions

* `Cluster.RationalFeed.altFeed`, `Cluster.RationalFeed.altOperator`: the feeds and operators
  along the alternating sequence.

## Main results

* `Cluster.IsPolygonWalk.intertwiner_eq`: the operator of a composite `(σ ∘ μ) ^ n`.
* `Cluster.IsPolygonWalk.exists_phase`: the polygons act by phases.
* `Cluster.exists_isPolygonWalk`: the polygons exist.
-/

noncomputable section

open CategoryTheory WeylSystem QuantumTeichmuller

universe u

namespace Cluster

attribute [local instance] FintypeCat.fintype

/-- The operator of a composite of paths is the composite of the operators. -/
theorem quantumIntertwiner_comp (ħ : ℝ) {f g h : IndexedFeed.{u}} (c : Quiver.Path f g)
    (c' : Quiver.Path g h) :
    quantumIntertwiner ħ (c.comp c') = quantumIntertwiner ħ c ∘L quantumIntertwiner ħ c' := by
  induction c' with
  | nil => simp [quantumIntertwiner]
  | cons c'' e ih => simp [quantumIntertwiner, ih, ContinuousLinearMap.comp_assoc]

/-- The operator of a composite in the category of paths. -/
theorem quantumIntertwiner_paths_comp (ħ : ℝ) {f g h : IndexedFeed.{u}}
    (c : (Paths.of IndexedFeed.{u}).obj f ⟶ (Paths.of IndexedFeed.{u}).obj g)
    (c' : (Paths.of IndexedFeed.{u}).obj g ⟶ (Paths.of IndexedFeed.{u}).obj h) :
    quantumIntertwiner ħ (c ≫ c') = quantumIntertwiner ħ c ∘L quantumIntertwiner ħ c' :=
  quantumIntertwiner_comp ħ c c'

/-- The operator of one letter. -/
theorem quantumIntertwiner_map (ħ : ℝ) {f g : IndexedFeed.{u}} (e : FeedStep f g) :
    quantumIntertwiner ħ ((Paths.of IndexedFeed.{u}).map e) = FeedStep.intertwiner ħ e :=
  ContinuousLinearMap.id_comp _

/-- The operator of one feed isomorphism. -/
theorem quantumIntertwiner_isoPath (ħ : ℝ) {f g : IndexedFeed.{u}} (σ : f.1 ≃ g.1)
    (h : f.2.IsIsomorphism g.2 σ) : quantumIntertwiner ħ (isoPath σ h) = relabelling σ :=
  quantumIntertwiner_map ħ _

open Classical in
/-- The operator of a mutation letter. -/
theorem intertwiner_inr (ħ : ℝ) {f g : IndexedFeed.{u}} (k : f.1) (μ : f.1 ≃ g.1)
    (h : f.2.IsMutation g.2 k μ) :
    FeedStep.intertwiner ħ (Sum.inr ⟨(k, μ), h⟩ : FeedStep f g) =
      f.2.mutationIntertwiner ħ k μ := rfl

/-- The operator of one mutation. -/
theorem quantumIntertwiner_mutationPath (ħ : ℝ) {f g : IndexedFeed.{u}} [inst : DecidableEq f.1]
    (k : f.1) (μ : f.1 ≃ g.1) (h : f.2.IsMutation g.2 k μ) :
    quantumIntertwiner ħ (mutationPath k μ h) = f.2.mutationIntertwiner ħ k μ := by
  refine (quantumIntertwiner_map ħ _).trans ?_
  rw [intertwiner_inr,
    Subsingleton.elim (fun a b : f.1 => Classical.propDecidable (a = b)) inst]

namespace RationalFeed

section Alt

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The mutation of a transported feed is the transport of the mutation. -/
theorem mutation_relabel {f g : RationalFeed I} {σ : I ≃ I}
    (h : ∀ a b, g.ε (σ a) (σ b) = f.ε a b) (k a b : I) :
    (ClusterTransformation.mutation g (σ k)).ε (σ a) (σ b) =
      (ClusterTransformation.mutation f k).ε a b := by
  simp [ClusterTransformation.mutation, ClusterTransformation.mutationMatrix, h,
    σ.injective.eq_iff]

/-- The feeds along the alternating sequence of mutations. -/
def altFeed (f : RationalFeed I) (i j : I) : ℕ → RationalFeed I
  | 0 => f
  | m + 1 => ClusterTransformation.mutation (altFeed f i j m) (cycleLabel i j m)

/-- The operator of the first `n` mutations of the alternating sequence. -/
def altOperator (f : RationalFeed I) (ħ : ℝ) (i j : I) (n : ℕ) :
    Schrodinger.L2 I →L[ℂ] Schrodinger.L2 I :=
  composite (H := fun _ => Schrodinger.L2 I)
    (fun m => (f.altFeed i j m).mutationIntertwiner ħ (cycleLabel i j m) (Equiv.refl I)) n

omit [DecidableEq I] in
/-- The multipliers are constant. -/
@[simp] theorem altFeed_d (f : RationalFeed I) (i j : I) (m : ℕ) :
    (f.altFeed i j m).d = f.d := by
  induction m with
  | zero => rfl
  | succ m ih => exact ih

/-- The matrices are those of the cycle. -/
theorem altFeed_ε (f : RationalFeed I) (i j : I) (m : ℕ) :
    (f.altFeed i j m).ε = cycleMatrix f.ε i j m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [altFeed, mutation_ε, ih, cycleMatrix]

omit [Fintype I] [DecidableEq I] in
/-- The labels after one step. -/
theorem cycleLabel_succ (i j : I) (m : ℕ) : cycleLabel i j (m + 1) = cycleLabel j i m := by
  rcases Nat.mod_two_eq_zero_or_one m with h | h <;> simp [cycleLabel, Nat.add_mod, h]

omit [DecidableEq I] in
/-- The feeds after one step. -/
theorem altFeed_succ' (f : RationalFeed I) (i j : I) (m : ℕ) :
    f.altFeed i j (m + 1) = (ClusterTransformation.mutation f i).altFeed j i m := by
  induction m with
  | zero => simp [altFeed, cycleLabel]
  | succ m ih => rw [altFeed, ih, cycleLabel_succ]; rfl

/-- The operator after one step. -/
theorem altOperator_succ' (f : RationalFeed I) (ħ : ℝ) (i j : I) (n : ℕ) :
    f.altOperator ħ i j (n + 1) = f.mutationIntertwiner ħ i (Equiv.refl I) ∘L
      (ClusterTransformation.mutation f i).altOperator ħ j i n := by
  induction n with
  | zero => simp [altOperator, composite, altFeed, cycleLabel, ContinuousLinearMap.one_def]
  | succ n ih =>
    rw [altOperator, composite, ← altOperator, ih, altFeed_succ', cycleLabel_succ,
      ContinuousLinearMap.comp_assoc]
    rfl

/-- The alternating feeds of a transported feed. -/
theorem altFeed_relabel {f g : RationalFeed I} {σ : I ≃ I}
    (h : ∀ a b, g.ε (σ a) (σ b) = f.ε a b) (i j : I) (m : ℕ) (a b : I) :
    (g.altFeed (σ i) (σ j) m).ε (σ a) (σ b) = (f.altFeed i j m).ε a b := by
  induction m generalizing a b with
  | zero => exact h a b
  | succ m ih =>
    rw [altFeed, altFeed, ← mutation_relabel ih]
    congr 1
    simp [cycleLabel, apply_ite σ]

/-- A relabelling commutes with the alternating operators. -/
theorem relabelling_comp_altOperator {f g : RationalFeed I} {σ : I ≃ I}
    (hε : ∀ a b, g.ε (σ a) (σ b) = f.ε a b) (hd : ∀ a, g.d (σ a) = f.d a) (ħ : ℝ)
    (i j : I) (n : ℕ) :
    relabelling σ ∘L g.altOperator ħ (σ i) (σ j) n =
      f.altOperator ħ i j n ∘L relabelling σ := by
  induction n with
  | zero => simp [altOperator, composite, ContinuousLinearMap.one_def]
  | succ n ih =>
    have hn := relabelling_comp_mutationIntertwiner σ (altFeed_relabel hε i j n)
      (fun a => by simp [hd]) ħ (cycleLabel i j n)
    rw [show σ (cycleLabel i j n) = cycleLabel (σ i) (σ j) n by simp [cycleLabel, apply_ite σ]] at hn
    simp only [altOperator, composite] at ih ⊢
    rw [← ContinuousLinearMap.comp_assoc, ih, ContinuousLinearMap.comp_assoc, hn,
      ← ContinuousLinearMap.comp_assoc]

/-- The multipliers are invariant under the relabelling by which a gon closes. -/
theorem d_gonPerm (f : RationalFeed I) {i j : I} {p : ℕ} {s : ℤ}
    (h : IsGonPair f.ε i j p s) (l : I) : f.d (gonPerm i j p l) = f.d l := by
  unfold gonPerm
  split_ifs with hp
  · subst hp
    have e := ClusterTransformation.d_mul_ε_eq_neg f i j
    have h1 := h.fst
    have h2 := h.snd
    have hdd : f.d i = f.d j := by
      rcases h.sign with rfl | rfl
      · rw [show f.ε i j = 1 by simpa using h1, show f.ε j i = -1 by simpa using h2] at e
        push_cast at e
        linarith
      · rw [show f.ε i j = -1 by simp at h1; omega, show f.ε j i = 1 by simpa using h2] at e
        push_cast at e
        linarith
    rcases eq_or_ne l i with rfl | hi
    · simp [hdd]
    rcases eq_or_ne l j with rfl | hj
    · simp [hdd]
    rw [Equiv.swap_apply_of_ne_of_ne hi hj]
  · rfl

/-- The matrices of a gon return up to the relabelling. -/
theorem altFeed_gonLength (f : RationalFeed I) {i j : I} {p : ℕ} {s : ℤ}
    (h : IsGonPair f.ε i j p s) (a b : I) :
    (f.altFeed i j (gonLength p)).ε a b = f.ε (gonPerm i j p a) (gonPerm i j p b) := by
  have hd := f.multiplier_pos
  have hskew := f.skew_real
  have h1 := compositeMap_doubleXTilde (i := i) (j := j) hd hskew h.sign (gonLength p) a
  rw [compositeMap_doubleMap_gonLength one_pos hd hskew h (fun l => by simp [d_gonPerm f h l]),
    cycleFrame_gonLength h] at h1
  have h2 := congrFun (congrArg Prod.snd h1) (gonPerm i j p b)
  simp only [doubleXTilde, LinearMap.prodMap_apply, Function.comp_apply, LinearMap.funLeft_apply,
    gonPerm_gonPerm, Int.cast_inj] at h2
  rw [altFeed_ε]
  exact h2

/-- A mutation intertwiner as an operator of the double, for given values of the data. -/
theorem isDoubleMutationOperator_of_eq (f : RationalFeed I) (ħ : ℝ) (k : I)
    {ε : Matrix I I ℤ} {d : I → ℝ} (hε : f.ε = ε) (hd : (fun q => (f.d q : ℝ)) = d)
    (hW : WeylSystem (doubleForm ħ ε d) (f.doubleSystem ħ)) :
    IsDoubleMutationOperator ħ d ε k hW ((ClusterTransformation.mutation f k).doubleSystem ħ)
      (f.mutationIntertwiner ħ k (Equiv.refl I)) := by
  subst hε hd
  exact f.isDoubleMutationOperator ħ k

/-- The alternating operator of a gon is a phase times the relabelling by which it closes. -/
theorem exists_altOperator_eq (f : RationalFeed I) {ħ : ℝ} (hħ : 0 < ħ) {i j : I} {p : ℕ}
    {s : ℤ} (h : IsGonPair f.ε i j p s) :
    ∃ a : ℂ, ‖a‖ = 1 ∧
      f.altOperator ħ i j (gonLength p) = a • relabelling (gonPerm i j p) := by
  have hW : ∀ m, WeylSystem (doubleForm ħ (cycleMatrix f.ε i j m) fun q => (f.d q : ℝ))
      ((f.altFeed i j m).doubleSystem ħ) := fun m => by
    have := (f.altFeed i j m).weylSystem_doubleSystem ħ
    rwa [altFeed_d, altFeed_ε] at this
  set R : Schrodinger.L2 I ≃ₗᵢ[ℂ] Schrodinger.L2 I := LinearIsometryEquiv.ofSurjective
    ⟨(relabelling (gonPerm i j p)).toLinearMap, norm_relabelling_apply _⟩
    (bijective_relabelling _).2 with hR'
  obtain ⟨a, ha, key⟩ := doubleGon hħ f.multiplier_pos f.skew_real h
    (H := fun _ => Schrodinger.L2 I) hW
    (T := fun m => (f.altFeed i j m).mutationIntertwiner ħ (cycleLabel i j m) (Equiv.refl I))
    (fun m _ => isDoubleMutationOperator_of_eq _ ħ _ (f.altFeed_ε i j m) (by simp) (hW m))
    (fun m _ x => norm_mutationIntertwiner_apply _ hħ _ _ x) R
    (fun v x => relabelling_doubleSystem (f := f) (gonPerm i j p)
      (fun a b => by rw [altFeed_gonLength f h, gonPerm_gonPerm, gonPerm_gonPerm])
      (fun a => by simp [d_gonPerm f h a]) ħ v x)
    (f.schur_doubleSystem hħ)
  exact ⟨a, ha, ContinuousLinearMap.ext key⟩

end Alt

end RationalFeed

section Walk

variable {I : FintypeCat.{u}} [DecidableEq I]

/-- **The operator of a composite `(σ ∘ μ) ^ n`**, and its end. -/
theorem IsPolygonWalk.intertwiner_eq (ħ : ℝ) {i j : I} {n : ℕ}
    {f g : RationalFeed I}
    {w : (Paths.of IndexedFeed.{u}).obj ⟨I, f⟩ ⟶ (Paths.of IndexedFeed.{u}).obj ⟨I, g⟩}
    (h : IsPolygonWalk i j n f g w) :
    quantumIntertwiner ħ w =
        f.altOperator ħ i j n ∘L relabelling (Equiv.swap i j ^ n : Equiv.Perm I) ∧
      (∀ a b, g.ε ((Equiv.swap i j ^ n : Equiv.Perm I) a) ((Equiv.swap i j ^ n : Equiv.Perm I) b) =
        (f.altFeed i j n).ε a b) ∧
      ∀ a, g.d ((Equiv.swap i j ^ n : Equiv.Perm I) a) = f.d a := by
  induction n generalizing f with
  | zero =>
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨?_, fun a b => rfl, fun a => rfl⟩
    simp [RationalFeed.altOperator, composite, relabelling_refl,
      Equiv.Perm.one_def, ContinuousLinearMap.one_def]
    rfl
  | succ n ih =>
    obtain ⟨f', f'', hμ, hσ, r, hr, rfl⟩ := h
    obtain ⟨hK, hε, hd⟩ := ih hr
    obtain rfl := RationalFeed.eq_of_isMutation hμ
    have hp : ((Equiv.swap i j) ^ (n + 1) : Equiv.Perm I) = (Equiv.swap i j).trans ((Equiv.swap i j) ^ n : Equiv.Perm I) := by
      rw [pow_succ]; rfl
    have hsi : (Equiv.swap i j) i = j := Equiv.swap_apply_left i j
    have hsj : (Equiv.swap i j) j = i := Equiv.swap_apply_right i j
    refine ⟨?_, fun a b => ?_, fun a => ?_⟩
    · have hn := RationalFeed.relabelling_comp_altOperator hσ.1 hσ.2 ħ j i n
      rw [hsi, hsj] at hn
      rw [quantumIntertwiner_paths_comp, quantumIntertwiner_paths_comp,
        quantumIntertwiner_mutationPath, quantumIntertwiner_isoPath, hK,
        RationalFeed.altOperator_succ', hp, relabelling_trans]
      have key : ∀ T R A A' B : Schrodinger.L2 I →L[ℂ] Schrodinger.L2 I, R ∘L A = A' ∘L R →
          T ∘L (R ∘L (A ∘L B)) = (T ∘L A') ∘L (R ∘L B) := fun T R A A' B e => by
        rw [← ContinuousLinearMap.comp_assoc R, e]
        simp only [ContinuousLinearMap.comp_assoc]
      exact key _ _ _ _ _ hn
    · have e := RationalFeed.altFeed_relabel hσ.1 j i n a b
      rw [hsi, hsj] at e
      rw [hp, Equiv.trans_apply, Equiv.trans_apply, hε, e, RationalFeed.altFeed_succ']
    · rw [hp, Equiv.trans_apply, hd, hσ.2]
      rfl

omit [DecidableEq I] in
/-- The relabelling of a gon is the power of the transposition. -/
theorem swap_pow_gonLength [DecidableEq I] (i j : I) {p : ℕ} (hp : p ≤ 3) :
    (Equiv.swap i j ^ gonLength p : Equiv.Perm I) = gonPerm i j p := by
  have h2 : (Equiv.swap i j ^ 2 : Equiv.Perm I) = 1 := by rw [sq, Equiv.swap_mul_self]
  interval_cases p <;> simp [gonLength, gonPerm]
  · rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, h2, one_pow]
  · rw [show (5 : ℕ) = 2 * 2 + 1 by rfl, pow_succ, pow_mul, h2, one_pow, one_mul]
  · rw [show (6 : ℕ) = 2 * 3 by rfl, pow_mul, h2, one_pow]
  · rw [show (8 : ℕ) = 2 * 4 by rfl, pow_mul, h2, one_pow]

/-- A gon acts by a phase. -/
theorem IsPolygonWalk.exists_phase {ħ : ℝ} (hħ : 0 < ħ) {i j : I} {p : ℕ} {s : ℤ}
    {f g : RationalFeed I} (hgon : IsGonPair f.ε i j p s)
    {w : (Paths.of IndexedFeed.{u}).obj ⟨I, f⟩ ⟶ (Paths.of IndexedFeed.{u}).obj ⟨I, g⟩}
    (h : IsPolygonWalk i j (gonLength p) f g w) :
    g = f ∧ ∃ a : ℂ, ‖a‖ = 1 ∧
      quantumIntertwiner ħ w = a • ContinuousLinearMap.id ℂ (Schrodinger.L2 I) := by
  obtain ⟨hK, hε, hd⟩ := h.intertwiner_eq ħ
  rw [swap_pow_gonLength i j hgon.le] at hK hε hd
  refine ⟨RationalFeed.ext (funext₂ fun a b => ?_) (funext fun a => ?_), ?_⟩
  · have e := hε (gonPerm i j p a) (gonPerm i j p b)
    rw [RationalFeed.altFeed_gonLength f hgon] at e
    simpa [gonPerm_gonPerm] using e
  · have e := hd (gonPerm i j p a)
    rwa [gonPerm_gonPerm, RationalFeed.d_gonPerm f hgon] at e
  · obtain ⟨a, ha, e⟩ := f.exists_altOperator_eq hħ hgon
    refine ⟨a, ha, ?_⟩
    rw [hK, e, ContinuousLinearMap.smul_comp, ← relabelling_trans,
      show (gonPerm i j p).trans (gonPerm i j p) = Equiv.refl I from
        Equiv.ext fun l => gonPerm_gonPerm i j p l, relabelling_refl]

/-- The degenerate square with one label acts by a phase. -/
theorem IsPolygonWalk.exists_phase_self {ħ : ℝ} (hħ : 0 < ħ) {i : I} {f g : RationalFeed I}
    {w : (Paths.of IndexedFeed.{u}).obj ⟨I, f⟩ ⟶ (Paths.of IndexedFeed.{u}).obj ⟨I, g⟩}
    (h : IsPolygonWalk i i 4 f g w) :
    ∃ a : ℂ, ‖a‖ = 1 ∧
      quantumIntertwiner ħ w = a • ContinuousLinearMap.id ℂ (Schrodinger.L2 I) := by
  obtain ⟨hK, -, -⟩ := h.intertwiner_eq ħ
  obtain ⟨a, ha, e⟩ := f.exists_mutationIntertwiner_sq hħ i
  refine ⟨a * a, by rw [norm_mul, ha, one_mul], ?_⟩
  have e2 : f.altOperator ħ i i 4 = (a * a) • ContinuousLinearMap.id ℂ _ := by
    have hc : ∀ m, cycleLabel i i m = i := fun m => by simp [cycleLabel]
    simp [RationalFeed.altOperator, composite, RationalFeed.altFeed, hc, f.mutation_mutation,
      ContinuousLinearMap.one_def]
    rw [ContinuousLinearMap.comp_assoc, e]
    simp [smul_smul]
  rw [hK, e2, Equiv.swap_self, ← Equiv.Perm.one_def, one_pow, Equiv.Perm.one_def,
    relabelling_refl, ContinuousLinearMap.comp_id]

/-- Composites `(σ ∘ μ) ^ n` exist. -/
theorem exists_isPolygonWalk (i j : I) (n : ℕ) (f : RationalFeed I) :
    ∃ (g : RationalFeed I)
      (w : (Paths.of IndexedFeed.{u}).obj ⟨I, f⟩ ⟶ (Paths.of IndexedFeed.{u}).obj ⟨I, g⟩),
      IsPolygonWalk i j n f g w := by
  induction n generalizing f with
  | zero => exact ⟨f, 𝟙 _, rfl, rfl⟩
  | succ n ih =>
    set f' := RationalFeed.ClusterTransformation.mutation f i
    let f'' : RationalFeed I :=
      { ε := fun a b => f'.ε (Equiv.swap i j a) (Equiv.swap i j b)
        d := fun a => f'.d (Equiv.swap i j a)
        d_pos := fun a => f'.d_pos _
        skew := fun a b => f'.skew _ _ }
    have hσ : f'.IsIsomorphism f'' (Equiv.swap i j) :=
      ⟨fun a b => by simp [f''], fun a => by simp [f'']⟩
    obtain ⟨g, r, hr⟩ := ih f''
    exact ⟨g, _, f', f'', f.isMutation_mutation i, hσ, r, hr, rfl⟩

end Walk

end Cluster
