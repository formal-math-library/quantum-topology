/-
Lemmas only: templates for all solutions near a given one.
-/
import Canon.Lemmas.BareCurves.Exact.ClosedSolutions
import Canon.Lemmas.BareCurves.Exact.Joined
import Canon.Lemmas.BareCurves.Exact.Merge
import Canon.Lemmas.BareCurves.Exact.Partition
import Canon.Lemmas.BareCurves.Exact.SheetTemplates
import Canon.Lemmas.BareCurves.Exact.SolutionCharts
import Canon.Lemmas.BareCurves.Exact.SolvedLabels
import Canon.Lemmas.BareCurves.Exact.TemplateLabels
import Canon.Lemmas.BareCurves.Labels.Near

/-!
# Templates for the solutions near a given one

Let `u` be a solution for a simple family of perturbations.  With finitely many more templates,
whose labels have finitely many values near `u`, all solutions near `u` have enough parameters to
remove their defects.

## Main result

* `BareCurves.Family.IsSimple.exists_labelledTemplates`
-/

open AlgebraicTopology Filter Function Manifold Metric Module Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type}
  [TopologicalSpace X] [T2Space X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {T : Type}
  [NormedAddCommGroup T] [NormedSpace ℝ T] [FiniteDimensional ℝ T]
  {σ : T → SymplecticForm 𝓘(ℝ, E) X} {J J₀ : T → EndoField E X} {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {i : M → X} {V : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {w : X → V}
  {𝒜 : Set (relativeHomology ℤ (univ : Set X) (range i) (subset_univ _) 2)} {m : ℤ} {A : Set T}
  {ε₁ ε c : ℝ} {ρ : T → BareMap (range i) → ℝ} {O : Set X} {N k : ℕ} {R : Fin N → EndoField E X}
  {W : Fin N → Set X}

/-- Coordinates that are zero off the range. -/
private theorem extendBy_comp {n : ℕ} {β : Fin n ↪ Fin N} {c : Fin N → ℝ}
    (hc : ∀ j ∉ range β, c j = 0) : extendBy β (c ∘ β) = c := by
  funext j
  by_cases hj : j ∈ range β
  · obtain ⟨j, rfl⟩ := hj
    exact β.injective.extend_apply _ _ j
  · exact (extend_apply' _ _ _ hj).trans (hc j hj).symm

/-- The structures with more templates: the old ones have the coefficients `c`, the new ones free
coefficients, times their labels `c'`. -/
private abbrev newSheets {N' : ℕ} {S : Type} (R : Fin N → EndoField E X)
    (R' : Fin N' → EndoField E X) (J₀ : T → EndoField E X) (t : T) (c : S → Fin N → ℝ)
    (c' : S → Fin N' → ℝ) (e : T × (Fin N' → ℝ)) (p : S) : EndoField E X :=
  movedField (Fin.append R R') (J₀ (t + e.1)) (Fin.append (c p) (e.2 * c' p))

omit [FiniteDimensional ℝ E] [T2Space X] [IsManifold 𝓘(ℝ, E) ∞ X] in
/-- Sums over templates that occur in a longer list. -/
private theorem sum_sum_smul {S : Type} [Fintype S] {N' : ℕ} [DecidableEq (Fin N')] (ι : S → Fin N')
    (c : S → ℝ) (b : Fin N' → ℝ) (R' : Fin N' → EndoField E X) (x : X) :
    ∑ j', ((∑ j with ι j = j', c j) * b j') • structureAt (R' j') x =
      ∑ j, (c j * b (ι j)) • structureAt (R' (ι j)) x := by
  rw [← Finset.sum_fiberwise _ ι]
  refine Finset.sum_congr rfl fun j' _ => ?_
  rw [Finset.sum_mul, Finset.sum_smul]
  exact Finset.sum_congr rfl fun j hj => by rw [(Finset.mem_filter.1 hj).2]

omit [FiniteDimensional ℝ E] [T2Space X] [IsManifold 𝓘(ℝ, E) ∞ X] [FiniteDimensional ℝ T] in
/-- Changes of old templates are changes of their copies. -/
private theorem exists_newSheets_eq {N' : ℕ} {R' : Fin N' → EndoField E X} {B : Set (Fin N)}
    {S : Type} {c₀ : S → Fin N → ℝ} {c' : S → Fin N' → ℝ}
    (h : ∀ j ∈ B, ∃ j', R' j' = R j ∧ ∀ p, c' p j' = c₀ p j) (J₀ : T → EndoField E X) (t : T)
    {n : ℕ} {β : Fin n ↪ Fin (N + N')} (hβ : ∀ j ∉ B, Fin.castAdd N' j ∉ range β)
    (κ : Fin N → ℝ) {c : S → Fin N → ℝ} (hc : ∀ p, c p = κ * c₀ p) :
    ∃ f : T × (Fin n → ℝ) →L[ℝ] T × (Fin N' → ℝ), ∀ e p, newSheets R R' J₀ t c c' (f e) p =
      movedSheets (Fin.append R R') J₀ t (Fin.append κ 0) (extendBy β)
        (fun p => Fin.append (c₀ p) (c' p)) e p := by
  classical
  choose ι hι hι' using fun j : B => h j j.2
  let L (j' : Fin N') : (Fin (N + N') → ℝ) →L[ℝ] ℝ :=
    .proj (Fin.natAdd N j') + ∑ j : B with ι j = j', .proj (Fin.castAdd N' j)
  refine ⟨(ContinuousLinearMap.id ℝ T).prodMap ((ContinuousLinearMap.pi L).comp (extendBy β)),
    fun e p => funext fun x => congrArg (conjugateStructure _) ?_⟩
  set b := extendBy β e.2
  have hb (j) (hj : j ∉ B) : b (Fin.castAdd N' j) = 0 := extend_apply' _ _ _ (hβ j hj)
  have h1 : ∑ j' : Fin N', ((∑ j : B with ι j = j', b (Fin.castAdd N' j)) * c' p j') •
      structureAt (R' j') x = ∑ j, (b (Fin.castAdd N' j) * c₀ p j) • structureAt (R j) x := by
    rw [sum_sum_smul ι (fun j : B => b (Fin.castAdd N' j))]
    refine Fintype.sum_of_injective Subtype.val Subtype.val_injective _ _ (fun j hj => ?_)
      fun j => by rw [hι', hι]
    rw [hb j fun h => hj ⟨⟨j, h⟩, rfl⟩, zero_mul, zero_smul]
  have h2 (j') : ((ContinuousLinearMap.id ℝ T).prodMap
      ((ContinuousLinearMap.pi L).comp (extendBy β)) e).2 j' =
        b (Fin.natAdd N j') + ∑ j : B with ι j = j', b (Fin.castAdd N' j) := by
    simp [L, b]
  rw [Fin.sum_univ_add, Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right, hc, h2, Pi.mul_apply, Pi.add_apply, Pi.zero_apply,
    zero_add, add_mul, add_smul, Finset.sum_add_distrib, h1]
  abel

omit [T2Space X] [FiniteDimensional ℝ E] [NormedSpace ℝ T] [FiniteDimensional ℝ T] in
/-- The maps near those near `u` are near `u`. -/
private theorem eventually_eventually_nearLevel {L : Set X} {t : T} {u : BareMap L}
    {p : T × BareMap L → Prop} (h : ∀ᶠ q in nearLevel σ J t u, p q) :
    ∀ᶠ q in nearLevel σ J t u, ∀ᶠ q' in nearLevel σ J q.1 q.2, p q' :=
  let ⟨G, hG, hu, h⟩ := eventually_nearLevel_iff.1 h
  eventually_nearLevel_iff.2 ⟨G, hG, hu, fun _ hq => eventually_nearLevel_iff.2 ⟨G, hG, hq, h⟩⟩

variable (h : IsTamedFamily w σ J J₀ i) (hlim : HasCurveLimits σ J 𝒜 m A ε₁)
  {Λ : Family σ J J₀ (range i)} (hε₀ : 0 ≤ ε) (hε : ε < ε₁) (hε' : 4 * ε ≤ ε₁)
  (hΛ : ∀ t ∈ A, ∀ u k p x, IsWithin (σ t) (J t) ε x (Λ.branch t u k p x) (J t x))
  (hρ : IsMapContinuous σ J (range i) ρ)
  {D a : Labels σ J (range i) Λ.number (Fin N → ℝ)} {κ : T → BareMap (range i) → Fin N → ℝ}
  (hs : Λ.IsSimple 𝒜 m A O ρ c R W D a κ) (hk : k ≤ 6)

include h hlim hε₀ hε hε' hΛ hρ hs hk

/-- **All solutions near `u` have enough parameters** if `u` has, and if copies of the old templates
are among the new ones. -/
private theorem eventually_isFreeFor (𝒯 : LabelledTemplates σ J (range i) O) {B : Set (Fin N)}
    (hcopy : ∀ j ∈ B, ∀ l l', ∃ j', 𝒯.field j' = R j ∧
      ∀ t u p, 𝒯.labels.label t u l' p j' = a.label t u l p j) {t : T} (ht : t ∈ A)
    {u : BareMap (range i)} (hu : u ∈ Λ.solutions 𝒜 m t) (hρu : 0 < ρ t u)
    (hB : ∀ j ∈ B, a.IsDiscreteAt W t u j)
    (hB' : ∀ j ∉ B, ∀ᶠ q in nearLevel σ J t u, κ q.1 q.2 j = 0)
    (h𝒯 : ∀ j, 𝒯.labels.IsDiscreteAt 𝒯.window t u j)
    (hd : ∀ j < k, defects (E := E) i u.toFun j = ∅)
    (hf : ∀ l l', u.IsHolomorphic (Λ.branch t u l) → IsFreeFor i u
      (newSheets R 𝒯.field J₀ t (D.label t u l) (𝒯.labels.label t u l')) k) (P : Finset u.carrier) :
    ∀ᶠ q in 𝓝 t ×ˢ nearly (σ t) (J t) u P,
      eulerCharacteristic u.carrier ≤ eulerCharacteristic q.2.1.carrier →
      q.2.1 ∈ Λ.solutions 𝒜 m q.1 → (∀ j < k, defects (E := E) i q.2.1.toFun j = ∅) ∧
        ∀ l l', q.2.1.IsHolomorphic (Λ.branch q.1 q.2.1 l) → IsFreeFor i q.2.1
          (newSheets R 𝒯.field J₀ q.1 (D.label q.1 q.2.1 l) (𝒯.labels.label q.1 q.2.1 l')) k := by
  classical
  obtain ⟨Λ', e, D', a', hbr, ha', hs', -⟩ := hs.exists_append h 𝒯
  let κ' (t : T) (u : BareMap (range i)) : Fin (N + 𝒯.number) → ℝ := Fin.append (κ t u) 0
  have hbranch {s v} (hv : 0 < ρ s v) (l p) : Λ'.branch s v l p =
      movedField (Fin.append R 𝒯.field) (J₀ s) (κ' s v * a'.label s v l p) := by
    rw [hs'.branch_eq s v hv, hs'.label_eq]
  obtain ⟨l₀, hl₀⟩ := hu.1
  have hcu := Λ.isCurveWithin_of_mem_solutions h hε₀ hε hΛ ht hu hl₀
  have hcu' (l) (hl : u.IsHolomorphic (Λ.branch t u l)) :
      IsCurveWithin σ J 𝒜 m A ε t u (Λ.branch t u l) :=
    { mem := ht
      comp_self := Λ.comp_self t u l
      isWithin := fun p => hΛ t ht u l p _
      isHolomorphic := hl
      le_eulerCharacteristic := hu.2.1
      exists_hasClass := hu.2.2 }
  -- the templates whose coefficients change
  let B' : Finset (Fin (N + 𝒯.number)) := {j | ∀ j₀, Fin.castAdd 𝒯.number j₀ = j → j₀ ∈ B}
  let β : Fin B'.card ↪ Fin (N + 𝒯.number) := (B'.orderEmbOfFin rfl).toEmbedding
  have hβ (j) : j ∈ range β ↔ ∀ j₀, Fin.castAdd 𝒯.number j₀ = j → j₀ ∈ B := by
    rw [show range β = B' from Finset.range_orderEmbOfFin B' rfl]
    simp [B']
  have hβ₁ (j) : Fin.castAdd 𝒯.number j ∈ range β ↔ j ∈ B := by simp [hβ]
  have hβ₂ (j) : Fin.natAdd N j ∈ range β := (hβ _).2 fun j₀ hj => by
    have := congrArg Fin.val hj
    simp only [Fin.val_castAdd, Fin.val_natAdd] at this
    omega
  have hzero {s v} (hκ : ∀ j ∉ B, κ s v j = 0) (j) (hj : j ∉ range β) : κ' s v j = 0 := by
    revert hj
    refine Fin.addCases (fun j hj => ?_) (fun j hj => (hj (hβ₂ j)).elim) j
    simpa [κ'] using hκ j (mt (hβ₁ j).2 hj)
  have hdisc (j) (hj : j ∈ range β) : a'.IsDiscreteAt (Fin.append W 𝒯.window) t u j := by
    revert hj
    refine Fin.addCases (fun j hj => ?_) (fun j _ => ?_) j
    · obtain ⟨F, hF, h1⟩ := hB j ((hβ₁ j).1 hj)
      exact ⟨F, hF, h1.mono fun q hq l p hp => by simpa [ha'] using hq _ p (by simpa using hp)⟩
    · obtain ⟨F, hF, h1⟩ := h𝒯 j
      exact ⟨F, hF, h1.mono fun q hq l p hp => by simpa [ha'] using hq _ p (by simpa using hp)⟩
  -- the structures are almost complex, and tamed along the curve
  obtain ⟨r, hr, hunit⟩ := hs'.exists_isUnit
  simp only [hs'.label_eq] at hunit
  have hunit₀ (l p x) : IsUnit (1 + ∑ j, (κ' t u * a'.label t u l p) j •
      structureAt (Fin.append R 𝒯.field j) x : E →L[ℝ] E) :=
    (hunit t u l p _ (by simpa [κ'] using hr.le)).2 x
  have hp (l p) (v : TangentSpace 𝓘(ℝ, E) (u.toFun p)) (hv : v ≠ 0) :
      0 < (σ t).toFun (u.toFun p) ![v, movedField (Fin.append R 𝒯.field) (J₀ t)
        (κ' t u * a'.label t u l p) (u.toFun p) v] := by
    rw [← hbranch hρu, hbr]
    exact hlim.apply_pos (h.isTamed t) hcu p (isWithin_mono (h.isTamed t) hε₀ hε.le
      (hΛ t ht u _ p _)) hv
  -- the curves near `u`, for each branch
  have key (l : Fin Λ'.number) : ∀ᶠ x in 𝓝 (κ' t u) ×ˢ a'.near t u l P,
      x.1 = κ' x.2.1.1 x.2.1.2.1 → (∀ j ∉ B, κ x.2.1.1 x.2.1.2.1 j = 0) →
      0 < ρ x.2.1.1 x.2.1.2.1 →
      eulerCharacteristic u.carrier ≤ eulerCharacteristic x.2.1.2.1.carrier →
      x.2.1.2.1.IsHolomorphic (Λ'.branch x.2.1.1 x.2.1.2.1 x.2.2) →
      (∀ j < k, defects (E := E) i x.2.1.2.1.toFun j = ∅) ∧ IsFreeFor i x.2.1.2.1
        (newSheets R 𝒯.field J₀ x.2.1.1 (D.label x.2.1.1 x.2.1.2.1 (e x.2.2).1)
          (𝒯.labels.label x.2.1.1 x.2.1.2.1 (e x.2.2).2)) k := by
    by_cases hl : u.IsHolomorphic (Λ'.branch t u l)
    · have hfree := hf (e l).1 (e l).2 (by rwa [← hbr])
      -- the old templates have free coefficients, too
      let L : (Fin 𝒯.number → ℝ) →L[ℝ] Fin (N + 𝒯.number) → ℝ := .pi fun j =>
        Fin.addCases (fun _ => 0) (fun j => .proj j) j
      have hL (b) : L b = Fin.append 0 b := funext fun j =>
        Fin.addCases (fun j => by simp [L]) (fun j => by simp [L]) j
      let f : T × (Fin 𝒯.number → ℝ) →L[ℝ] T × (Fin B'.card → ℝ) :=
        (ContinuousLinearMap.id ℝ T).prodMap (.pi fun j => (ContinuousLinearMap.proj (β j)).comp L)
      have hf₂ (b : T × (Fin 𝒯.number → ℝ)) : extendBy β (f b).2 = Fin.append 0 b.2 := by
        rw [← hL]
        refine extendBy_comp (c := L b.2) fun j hj => ?_
        rw [hL]
        revert hj
        exact Fin.addCases (fun j _ => by simp) (fun j hj => (hj (hβ₂ j)).elim) j
      have hsm (p) : IsSmoothFamily (fun b => movedSheets (Fin.append R 𝒯.field) J₀ t (κ' t u)
          (extendBy β) (a'.label t u l) b p) 0 := by
        refine IsSmoothFamily.comp (J' := fun b : T × (Fin (N + 𝒯.number) → ℝ) =>
          movedField (Fin.append R 𝒯.field) (J₀ b.1) b.2) (g := fun b : T × (Fin B'.card → ℝ) =>
            (t + b.1, (κ' t u + extendBy β b.2) * a'.label t u l p)) ?_ univ_mem
          (ContDiff.contDiffOn ((contDiff_const.add contDiff_fst).prodMk ((contDiff_const.add
            ((extendBy β).contDiff.comp contDiff_snd)).mul contDiff_const)))
        simp only [Prod.fst_zero, Prod.snd_zero, add_zero, map_zero]
        exact hs'.isWindowed.isTemplate.isSmoothFamily_movedField (h.isSmoothFamily' t) (hunit₀ l p)
      obtain ⟨α, -, -, hα, hαβ, hαx⟩ := h.exists_solutionChart hs'.isWindowed (hunit₀ l)
        (B'.orderEmbOfFin rfl).strictMono hdisc (hzero fun j hj => self_of_nearLevel (hB' j hj))
        (by
          simpa only [← hbranch hρu, hbr] using hlim.isJoined hε₀ hε'
            (h.isSmoothFamily t).isAlmostComplexStructure (h.isTamed t) (hcu' _ (by rwa [← hbr])))
        (by simpa only [← hbranch hρu] using hl) hk hd (hfree.transfer (f := f) hsm fun p =>
          .of_forall fun b => by
            rw [movedSheets, hf₂, ha']
            refine congrArg (fun c => movedField (Fin.append R 𝒯.field) (J₀ (t + b.1.1)) c b.2)
              (funext fun j => ?_)
            refine Fin.addCases (fun j => ?_) (fun j => ?_) j
            · simp [κ', hs.label_eq]
            · simp [κ'])
      filter_upwards [hαx α.r α.isChart.pos P] with x hx h1 h2 h3 h4 h5
      obtain ⟨z, hz, hz₁, hz₂⟩ := hx h4 (by simpa only [h1, ← hbranch h3] using h5)
        (by simpa only [h1] using hzero h2)
      obtain ⟨f, hf⟩ := exists_newSheets_eq (R := R) (R' := 𝒯.field) (B := B)
        (c₀ := a.label x.2.1.1 x.2.1.2.1 (e x.2.2).1)
        (c' := 𝒯.labels.label x.2.1.1 x.2.1.2.1 (e x.2.2).2) (fun j hj =>
          (hcopy j hj (e x.2.2).1 (e x.2.2).2).imp fun j' h => ⟨h.1, h.2 _ _⟩) J₀ x.2.1.1
        (β := α.β) (fun j hj => by rwa [hαβ, hβ₁]) (κ x.2.1.1 x.2.1.2.1)
        (hs.label_eq x.2.1.1 x.2.1.2.1 (e x.2.2).1)
      refine (α.isFreeFor (by
        rw [hα, hαβ]
        exact hzero fun j hj => self_of_nearLevel (hB' j hj)) hz hz₂ (f := f) (fun p =>
          (hs.isWindowed.isTemplate.append 𝒯.isWindowed.isTemplate).isSmoothFamily_append
            (h.isSmoothFamily' _) (fun y => ?_) _) fun p => .of_forall fun b => ?_).symm
      · obtain ⟨r, hr, h6⟩ := hs.exists_isUnit
        exact (h6 x.2.1.1 x.2.1.2.1 (e x.2.2).1 p _ (by simpa using hr.le)).2 y
      · refine (congrFun (hf b.1 p) b.2).trans ?_
        rw [hz₁, h1]
        exact congrArg (fun a => movedSheets (Fin.append R 𝒯.field) J₀ x.2.1.1 _ (extendBy α.β) a
          b.1 p b.2) (funext fun p => (ha' _ _ _ p).symm)
    · have hκ : Tendsto (fun x : (Fin (N + 𝒯.number) → ℝ) × (T × Σ v : BareMap (range i),
          u.carrier → v.carrier) × Fin Λ'.number => x.1 - κ' x.2.1.1 x.2.1.2.1)
          (𝓝 (κ' t u) ×ˢ a'.near t u l P) (𝓝 0) := by
        have h1 : Tendsto Prod.fst (a'.near t u l P) (𝓝 t ×ˢ nearly (σ t) (J t) u P) :=
          tendsto_fst.mono_left inf_le_left
        simpa [κ'] using (tendsto_fst (f := 𝓝 (κ' t u))).sub
          ((hs'.isMapContinuous t u P).comp (h1.comp tendsto_snd))
      obtain ⟨C, hC⟩ := hs'.exists_bound
      have h1 : ∀ᶠ y : Fin (N + 𝒯.number) → ℝ in 𝓝 0, ‖y‖ * |C| < r :=
        ContinuousAt.eventually_lt (by fun_prop) continuousAt_const (by simpa using hr)
      filter_upwards [a'.eventually_isHolomorphic (h.isLagrangianEmbedding t) (h.isSmoothFamily' t)
        (h.isTamed' t) hs'.isWindowed.isTemplate (hunit₀ l) (hp l) ((hκ.eventually h1).mono
          fun x hx p => (hunit _ _ _ p _ (by
            rw [← sub_mul]
            exact (norm_mul_le _ _).trans ((mul_le_mul_of_nonneg_left ((hC _ _ _ p).trans
              (le_abs_self C)) (norm_nonneg _)).trans hx.le))).2)] with x hx h1 h2 h3 h4 h5
      refine (hl ?_).elim
      simpa only [← hbranch hρu] using hx (by simpa only [h1, ← hbranch h3] using h5)
  have h0 (j) (hj : j ∉ B) := eventually_of_nearLevel (hB' j hj) P
  filter_upwards [((hs'.isMapContinuous t u P).prodMk tendsto_id).eventually
      (a'.eventually_forall key), (hρ t u P).eventually (lt_mem_nhds hρu),
    (eventually_all_finite Bᶜ.toFinite).2 h0] with q h1 h2 h3 hχ hq
  have h4 (l l') (hl : q.2.1.IsHolomorphic (Λ.branch q.1 q.2.1 l)) :=
    h1 (e.symm (l, l')) rfl (fun j hj => h3 j hj hχ) h2 hχ (by simpa [hbr] using hl)
  simp only [id_eq, Equiv.apply_symm_apply] at h4
  obtain ⟨l, hl⟩ := hq.1
  exact ⟨(h4 l ⟨0, 𝒯.branches_pos⟩ hl).1, fun l l' hl => (h4 l l' hl).2⟩

/-- **Templates for the solutions near a given one**, in addition to those of a simple family: they
have labels with finitely many values, and with them all solutions near the given one have enough
parameters to remove their defects. -/
theorem Family.IsSimple.exists_labelledTemplates (hO : IsOpen O) (hO' : Disjoint O (range i))
    (hc : 0 < c) {t : T} (ht : t ∈ A) {u : BareMap (range i)} (hu : u ∈ Λ.solutions 𝒜 m t)
    (hρu : c ≤ ρ t u) (hOu : ∀ p : u.carrier, (connectedComponent p ∩ u.toFun ⁻¹' O).Nonempty)
    (hd : ∀ j < k, defects (E := E) i u.toFun j = ∅) :
    ∃ 𝒯 : LabelledTemplates σ J (range i) O, (∀ j, 𝒯.labels.IsDiscreteAt 𝒯.window t u j) ∧
      ∀ᶠ q in nearLevel σ J t u, q.1 ∈ A → q.2 ∈ Λ.solutions 𝒜 m q.1 → ∀ l l',
        q.2.IsHolomorphic (Λ.branch q.1 q.2 l) → IsFreeFor i q.2
          (fun (e : T × (Fin 𝒯.number → ℝ)) p => movedField (Fin.append R 𝒯.field) (J₀ (q.1 + e.1))
            (Fin.append (D.label q.1 q.2 l p) (e.2 * 𝒯.labels.label q.1 q.2 l' p))) k := by
  classical
  obtain ⟨l₀, hl₀⟩ := hu.1
  have hρ₀ : 0 < ρ t u := hc.trans_le hρu
  have hn := hlim.isNearlyHolomorphic _ _ _
    (Λ.isCurveWithin_of_mem_solutions h hε₀ hε hΛ ht hu hl₀)
  obtain ⟨G, hG, huG, hDG⟩ := hs.exists_isMapOpen t ht u hu hρ₀
  obtain ⟨r, hr, hunit⟩ := hs.exists_isUnit
  have hunit₀ (s v l p x) : IsUnit (1 + ∑ j, D.label s v l p j • structureAt (R j) x : E →L[ℝ] E) :=
    (hunit s v l p _ (by simpa using hr.le)).2 x
  -- the old templates with finitely many labels
  let B : Set (Fin N) := {j | a.IsDiscreteAt W t u j}
  have hB' (j) (hj : j ∉ B) : ∀ᶠ q in nearLevel σ J t u, κ q.1 q.2 j = 0 :=
    (hs.isDiscreteAt t ht u hu hρu j).resolve_right hj
  choose b hb using fun j : Fin N => a.exists_linear
    (h := fun _ _ _ => ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => ℝ) j)
      fun _ _ _ _ => tendsto_const_nhds
  obtain ⟨C, hC⟩ := hs.exists_bound
  -- new templates for each branch that `u` solves
  let S : Type := {l // u.IsHolomorphic (Λ.branch t u l)}
  choose N' R' W' n D' l' hw hD' hfree using fun l : S => h.exists_sheetTemplates hO hO'
    hs.isWindowed hn (hunit₀ t u l) (fun j p hj => hDG (t, u) huG l j p hj)
      (by simpa only [← hs.branch_eq t u hρ₀] using l.2) hOu hk hd
  obtain ⟨𝒯, h1, h2⟩ := BareCurves.exists_labelledTemplates (ι := (Σ l, Fin (N' l)) ⊕ B)
    (n := Sum.elim (fun x => n x.1 x.2) fun _ => Λ.number)
    (R := Sum.elim (fun x => R' x.1 x.2) fun j => R j)
    (W := Sum.elim (fun x => W' x.1 x.2) fun j => W j)
    (Sum.rec (fun x => (hw x.1).const x.2 _) fun j => hs.isWindowed.const j.1 _)
    (Sum.rec (fun x => D' x.1 x.2) fun j => b j)
    (Sum.rec (fun x => ⟨1, fun t u k p => abs_le.2 ⟨by linarith [((hD' x.1 x.2).1 t u k p).1],
      ((hD' x.1 x.2).1 t u k p).2⟩⟩) fun j => ⟨C, fun t u k p => ((congrArg abs
        (hb j t u k p)).trans_le (norm_le_pi_norm (a.label t u k p) j)).trans (hC t u k p)⟩)
  have hdisc (j) : 𝒯.labels.IsDiscreteAt 𝒯.window t u j := by
    obtain ⟨x | j', -, h3, h4⟩ := h1 j
    · refine ⟨{0, 1}, by simp, (hD' x.1 x.2).2.mono fun q hq k p hp => ?_⟩
      obtain ⟨l, h5⟩ := h4 k
      rw [h5]
      exact hq l p (by rwa [h3] at hp)
    · obtain ⟨F, hF, h5⟩ := j'.2
      refine ⟨F, hF, h5.mono fun q hq k p hp => ?_⟩
      obtain ⟨l, h6⟩ := h4 k
      rw [h6]
      exact (congrArg (· ∈ F) (hb _ _ _ _ _)).mpr (hq l p (by rwa [h3] at hp))
  have hcopy (j) (hj : j ∈ B) (l l') : ∃ j', 𝒯.field j' = R j ∧
      ∀ t u p, 𝒯.labels.label t u l' p j' = a.label t u l p j :=
    (h2 (.inr ⟨j, hj⟩) l' l).imp fun j' h => ⟨h.1, fun t u p => (h.2 t u p).trans (hb _ _ _ _ _)⟩
  -- the solution `u` has enough parameters
  have hf (l₁ l₂) (hl : u.IsHolomorphic (Λ.branch t u l₁)) : IsFreeFor i u
      (newSheets R 𝒯.field J₀ t (D.label t u l₁) (𝒯.labels.label t u l₂)) k := by
    choose ι hι hι' using fun j => h2 (.inl ⟨⟨l₁, hl⟩, j⟩) l₂ (l' ⟨l₁, hl⟩ j)
    refine (hfree ⟨l₁, hl⟩).transfer (f := (ContinuousLinearMap.id ℝ T).prodMap
      (.pi fun j' => ∑ j with ι j = j', .proj j)) (fun p => (hs.isWindowed.isTemplate.append
        𝒯.isWindowed.isTemplate).isSmoothFamily_append (h.isSmoothFamily' t) (hunit₀ t u l₁ p) _)
          fun p => .of_forall fun e => congrArg (conjugateStructure _) ?_
    rw [Fin.sum_univ_add, Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right]
    refine congrArg (_ + ·) ?_
    have h3 := sum_sum_smul ι e.1.2 (𝒯.labels.label t u l₂ p) 𝒯.field e.2
    simp only [hι, hι'] at h3
    simpa using h3
  refine ⟨𝒯, hdisc, ?_⟩
  -- the set of all maps like `u`
  let G' : Set (T × BareMap (range i)) := {q | (∀ j ∈ B, a.IsDiscreteAt W q.1 q.2 j) ∧
    (∀ j ∉ B, ∀ᶠ q' in nearLevel σ J q.1 q.2, κ q'.1 q'.2 j = 0) ∧
    (∀ j, 𝒯.labels.IsDiscreteAt 𝒯.window q.1 q.2 j) ∧ 0 < ρ q.1 q.2 ∧
    (q.1 ∈ A → q.2 ∈ Λ.solutions 𝒜 m q.1 → (∀ j < k, defects (E := E) i q.2.toFun j = ∅) ∧
      ∀ l l', q.2.IsHolomorphic (Λ.branch q.1 q.2 l) → IsFreeFor i q.2
        (newSheets R 𝒯.field J₀ q.1 (D.label q.1 q.2 l) (𝒯.labels.label q.1 q.2 l')) k)}
  have hopen {n₁ n₂ : ℕ} {a : Labels σ J (range i) n₁ (Fin n₂ → ℝ)} {W t u j}
      (h : a.IsDiscreteAt W t u j) : ∀ᶠ q in nearLevel σ J t u, a.IsDiscreteAt W q.1 q.2 j :=
    let ⟨F, hF, h⟩ := h
    (eventually_eventually_nearLevel h).mono fun _ hq => ⟨F, hF, hq⟩
  refine eventually_nearLevel_iff.2 ⟨G', fun q hq P => ?_, ⟨fun j hj => hj, hB', hdisc, hρ₀,
    fun _ _ => ⟨hd, hf⟩⟩, fun q hq hqA hqs => (hq.2.2.2.2 hqA hqs).2⟩
  obtain ⟨h3, h4, h5, h6, h7⟩ := hq
  have h8 : ∀ᶠ q' in 𝓝 q.1 ×ˢ nearly (σ q.1) (J q.1) q.2 P,
      eulerCharacteristic q.2.carrier ≤ eulerCharacteristic q'.2.1.carrier → q'.1 ∈ A →
      q'.2.1 ∈ Λ.solutions 𝒜 m q'.1 → (∀ j < k, defects (E := E) i q'.2.1.toFun j = ∅) ∧
        ∀ l l', q'.2.1.IsHolomorphic (Λ.branch q'.1 q'.2.1 l) → IsFreeFor i q'.2.1
          (newSheets R 𝒯.field J₀ q'.1 (D.label q'.1 q'.2.1 l)
            (𝒯.labels.label q'.1 q'.2.1 l')) k := by
    by_cases hq : q.1 ∈ A ∧ q.2 ∈ Λ.solutions 𝒜 m q.1
    · exact (eventually_isFreeFor h hlim hε₀ hε hε' hΛ hρ hs hk 𝒯 hcopy hq.1 hq.2 h6 h3 h4 h5
        (h7 hq.1 hq.2).1 (h7 hq.1 hq.2).2 P).mono fun q' hq' hχ _ => hq' hχ
    · exact (Λ.eventually_notMem_solutions h hlim hε₀ hε hΛ (fun h h' => hq ⟨h, h'⟩) P).mono
        fun q' hq' _ h h' => (hq' h h').elim
  filter_upwards [(eventually_all_finite B.toFinite).2 fun j hj =>
      eventually_of_nearLevel (hopen (h3 j hj)) P,
    (eventually_all_finite Bᶜ.toFinite).2 fun j hj =>
      eventually_of_nearLevel (eventually_eventually_nearLevel (h4 j hj)) P,
    eventually_all.2 fun j => eventually_of_nearLevel (hopen (h5 j)) P,
    (hρ q.1 q.2 P).eventually (lt_mem_nhds h6), h8] with q' h3 h4 h5 h6 h7 hχ
  exact ⟨fun j hj => h3 j hj hχ, fun j hj => h4 j hj hχ, fun j => h5 j hχ, h6, h7 hχ⟩

end BareCurves
