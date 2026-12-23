/-
Lemmas only: templates with labels for the sheets of one solution.
-/
import Canon.Lemmas.BareCurves.EnoughTemplates
import Canon.Lemmas.BareCurves.Exact.FreeCurves
import Canon.Lemmas.BareCurves.Exact.SheetWindows
import Canon.Lemmas.BareCurves.Fibres
import Canon.Lemmas.BareCurves.TestTemplates

/-!
# Templates for the sheets of a solution

A solution is a curve for structures that are moved by templates.  With finitely many more
templates, each with a label for one sheet, it has enough parameters to remove its defects.

## Main result

* `BareCurves.IsTamedFamily.exists_sheetTemplates`
-/

open Filter Function Manifold Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

/-- Locally constant functions are constant on connected sets. -/
private theorem eq_of_mem_connectedComponentIn {S Y : Type*} [TopologicalSpace S] {F : Set S}
    (hF : IsOpen F) {f : S → Y} (hf : ∀ p ∈ F, ∀ᶠ p' in 𝓝 p, f p' = f p) {p q : S}
    (hp : p ∈ connectedComponentIn F q) : f p = f q := by
  have hq : q ∈ F := connectedComponentIn_nonempty_iff.1 ⟨p, hp⟩
  have ho (s : Set Y) : IsOpen {p | p ∈ F ∧ f p ∈ s} := isOpen_iff_mem_nhds.2 fun p hp => by
    filter_upwards [hF.mem_nhds hp.1, hf p hp.1] with p' h1 h2 using ⟨h1, h2 ▸ hp.2⟩
  refine (IsPreconnected.subset_left_of_subset_union (ho {f q}) (ho {f q}ᶜ)
    (disjoint_left.2 fun p h h' => h'.2 h.2) (fun p hp => ?_)
      ⟨q, mem_connectedComponentIn hq, hq, rfl⟩ isPreconnected_connectedComponentIn hp).2
  have := connectedComponentIn_subset _ _ hp
  by_cases h : f p = f q
  exacts [.inl ⟨this, h⟩, .inr ⟨this, h⟩]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type}
  [TopologicalSpace X] [T2Space X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {T : Type}
  [NormedAddCommGroup T] [NormedSpace ℝ T] [FiniteDimensional ℝ T]
  {σ : T → SymplecticForm 𝓘(ℝ, E) X} {J J₀ : T → EndoField E X} {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {i : M → X} {V : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {w : X → V} {O : Set X} {N k : ℕ}
  {R : Fin N → EndoField E X} {W : Fin N → Set X}

omit [T2Space X] in
/-- The moved structures for coefficients that depend smoothly on parameters. -/
theorem IsTemplate.isSmoothFamily_append {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {L : Set X} {N' : ℕ} {R' : Fin N' → EndoField E X} (hR : IsTemplate L (Fin.append R R'))
    {J' : P → EndoField E X} {e₀ : P} (hJ : IsSmoothFamily J' e₀) {c : Fin N → ℝ}
    (hc : ∀ x, IsUnit (1 + ∑ j, c j • structureAt (R j) x : E →L[ℝ] E)) (l : Fin N' → ℝ) :
    IsSmoothFamily (fun e : P × (Fin N' → ℝ) => movedField (Fin.append R R') (J' (e₀ + e.1))
      (Fin.append c (e.2 * l))) 0 := by
  refine IsSmoothFamily.comp (J' := fun e : P × (Fin (N + N') → ℝ) =>
    movedField (Fin.append R R') (J' e.1) e.2) (g := fun e : P × (Fin N' → ℝ) =>
      (e₀ + e.1, Fin.append c (e.2 * l))) ?_ univ_mem (ContDiff.contDiffOn
        ((contDiff_const.add contDiff_fst).prodMk (contDiff_pi.2 fun j => ?_)))
  · simp only [Prod.fst_zero, Prod.snd_zero, add_zero, zero_mul]
    exact hR.isSmoothFamily_movedField hJ fun x => by simpa [Fin.sum_univ_add] using hc x
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simpa using contDiff_const
    · simp only [Fin.append_right, Pi.mul_apply]
      fun_prop

/-- **Templates for the sheets of a curve**, in addition to given ones: with them it has enough
parameters. -/
theorem IsTamedFamily.exists_sheetTemplates (h : IsTamedFamily w σ J J₀ i) (hO : IsOpen O)
    (hO' : Disjoint O (range i)) (hR : IsWindowed (range i) O R W) {t : T} {u : BareMap (range i)}
    (hu : IsNearlyHolomorphic (σ t) (J t) u) {c : u.carrier → Fin N → ℝ}
    (hc : ∀ p x, IsUnit (1 + ∑ j, c p j • structureAt (R j) x : E →L[ℝ] E))
    (hc' : ∀ j p, u.toFun p ∈ W j → ∀ᶠ p' in 𝓝 p, c p' j = c p j)
    (hh : u.IsHolomorphic fun p => movedField R (J₀ t) (c p))
    (hne : ∀ p : u.carrier, (connectedComponent p ∩ u.toFun ⁻¹' O).Nonempty) (hk : k ≤ 6)
    (hd : ∀ j < k, defects (E := E) i u.toFun j = ∅) :
    ∃ (N' : ℕ) (R' : Fin N' → EndoField E X) (W' : Fin N' → Set X) (n : Fin N' → ℕ)
      (D : ∀ j, Labels σ J (range i) (n j) ℝ) (l : ∀ j, Fin (n j)),
      IsWindowed (range i) O R' W' ∧ (∀ j, (∀ t v l p, (D j).label t v l p ∈ Icc (0 : ℝ) 1) ∧
        ∀ᶠ q in nearLevel σ J t u, ∀ l p, q.2.toFun p ∈ W' j →
          (D j).label q.1 q.2 l p = 0 ∨ (D j).label q.1 q.2 l p = 1) ∧
      IsFreeFor i u (fun (e : T × (Fin N' → ℝ)) p => movedField (Fin.append R R') (J₀ (t + e.1))
        (Fin.append (c p) (e.2 * fun j => (D j).label t u (l j) p))) k := by
  have hi := h.isLagrangianEmbedding t
  have hJ₀ := h.isSmoothFamily' t
  choose C hC hCW hRC using hR.exists_support
  -- the structures on the sheets
  let J' (τ : T) (p : u.carrier) : EndoField E X := movedField R (J₀ (t + τ)) (c p)
  have hJ' : IsSheetFamily J' 0 u.toFun := by
    refine hR.isSheetFamily (J' := fun τ => J₀ (t + τ)) (c := fun _ => c) ?_
      (fun p => contDiff_const) hc fun j p hj =>
        (continuous_snd.tendsto ((0 : T), p)).eventually (hc' j p hj)
    exact IsSmoothFamily.comp (J' := J₀) (g := fun τ => t + τ) (by simpa using hJ₀) univ_mem
      (contDiff_const.add contDiff_id).contDiffOn
  have h0 : J' 0 = fun p => movedField R (J₀ t) (c p) := by
    funext p
    simp [J']
  have hJa (p) : IsAlmostComplexStructure (J' 0 p) := (hJ'.1 p).isAlmostComplexStructure
  have hJs (p) : ∀ᶠ q in 𝓝 (p, u.toFun p), J' 0 q.1 q.2 = J' 0 p q.2 :=
    (Continuous.prodMk_right (0 : T)).continuousAt.eventually (hJ'.2 p)
  have hJi (p m) : J' 0 p (i m) = J₀ t (i m) := by
    rw [h0]
    exact movedField_eq fun j => .inr (hRC j _ fun hm =>
      disjoint_left.1 hO' (hCW j hm).2 (mem_range_self m))
  have hr (m v v') (h1 : threefoldDeriv (E := E) i m v =
      structureAt (J₀ t) (i m) (threefoldDeriv i m v')) : v = 0 :=
    eq_zero_of_threefoldDeriv_eq hi (h.isTamed' t) h1
  rw [← h0] at hh
  obtain ⟨O', hOO, hOo, hOne, hO''⟩ := exists_isOpen_injective_curveDeriv hi hJa hJs
    (fun p m v v' h1 => hr m v v' (by rwa [structureAt, hJi] at h1)) hh
    (hO.preimage u.continuous_toFun) hne h.isClosed_range
  -- the windows
  have hW (q) (hq : q ∈ O') : ∃ W' : Set X, (W' ⊆ O ∧ ∀ j, W' ⊆ W j ∨ ∀ x ∈ W', R j x = 0) ∧
      (IsOpen W' ∧ u.toFun q ∈ W' ∧ InjOn u.toFun (connectedComponentIn (u.toFun ⁻¹' W') q)) ∧
      ∃ (n : ℕ) (D : Labels σ J (range i) n ℝ), (∀ t v k p, D.label t v k p ∈ Icc (0 : ℝ) 1) ∧
        (∃ k, ∀ p, u.toFun p ∈ W' →
          D.label t u k p = (connectedComponentIn (u.toFun ⁻¹' W') q).indicator 1 p) ∧
        ∀ᶠ q in nearLevel σ J t u, ∀ k p, q.2.toFun p ∈ W' → D.label q.1 q.2 k p = 0 ∨
          D.label q.1 q.2 k p = 1 := by
    have hN : (O ∩ ⋂ j, {x | u.toFun q ∈ W j ∧ x ∈ W j ∨ u.toFun q ∉ W j ∧ x ∉ C j}) ∈
        𝓝 (u.toFun q) := by
      refine inter_mem (hO.mem_nhds (hOO hq)) (iInter_mem.2 fun j => ?_)
      by_cases hj : u.toFun q ∈ W j
      · exact mem_of_superset ((hR.isOpen j).mem_nhds hj) fun x hx => .inl ⟨hj, hx⟩
      · exact mem_of_superset ((hC j).isClosed.isOpen_compl.mem_nhds fun h => hj (hCW j h).1)
          fun x hx => .inr ⟨hj, hx⟩
    obtain ⟨W', hWN, h1, h2, h3, h4⟩ := h.exists_sheetWindow hu (hO'' q hq).2.2 (hO'' q hq).2.1
      (isTotallyDisconnected_preimage hJa hJs hh _) hN
    refine ⟨W', ⟨fun x hx => (hWN hx).1, fun j => ?_⟩, ⟨h1, h2, h3⟩, h4⟩
    by_cases hj : u.toFun q ∈ W j
    · exact .inl fun x hx => ((mem_iInter.1 (hWN hx).2 j).resolve_right fun h => h.1 hj).2
    · exact .inr fun x hx =>
        hRC j x ((mem_iInter.1 (hWN hx).2 j).resolve_left fun h => hj h.1).2
  choose! W' hWR hWu hWD using hW
  obtain ⟨N', q, R₁, hR₁, hfree⟩ := exists_templates_isFreeFor (P := T) hi h.isClosed_range
    hJ₀.isAlmostComplexStructure hr hJa hJs hJi hh hk hd hOo hO'' hOne hWu
  choose n D hD hl hDn using fun j => hWD (q j) (hR₁ j).1
  choose l hl using hl
  choose C₁ hC₁ hCW₁ hRC₁ using fun j => (hR₁ j).2.2
  replace hfree := (hfree (fun j => (D j).label t u (l j)) hl J' rfl hJ').2.2
  -- the templates for the structures that are not moved
  let A (c : Fin N → ℝ) (x : X) : E →L[ℝ] E := ∑ j, c j • structureAt (R j) x
  let R₂ (j : Fin N') : EndoField E X := fun x =>
    (structureAt (R₁ j) x * (1 + A (c (q j)) x) : E →L[ℝ] E)
  have hR₂ : IsWindowed (range i) O R₂ fun j => W' (q j) := by
    have h1 (j) (x) (hx : x ∉ C₁ j) : R₂ j x = 0 := by
      have h : structureAt (R₁ j) x = 0 := hRC₁ j x hx
      exact (congrArg (· * (1 + A (c (q j)) x)) h).trans (zero_mul _)
    refine ⟨⟨fun j x => ?_, ⋃ j, C₁ j, isCompact_iUnion hC₁, disjoint_iUnion_left.2 fun j =>
      disjoint_left.2 fun x hx => (hCW₁ j hx).2, fun j x hx => h1 j x fun h =>
        hx (mem_iUnion_of_mem j h)⟩, fun j => (hWu _ (hR₁ j).1).1, fun j => ⟨C₁ j, hC₁ j,
          fun x hx => ⟨(hCW₁ j hx).1, (hWR _ (hR₁ j).1).1 (hCW₁ j hx).1⟩, h1 j⟩⟩
    refine StatementNotions.OpenModuli.contMDiffAt_of_conj (Φ := fun A B => A * (1 + B))
      (fun T a b => ?_) (fun T => by fun_prop) ((hR₁ j).2.1 x) (ContMDiffAt.sum_section fun j _ =>
        (hR.isTemplate.isSmoothEndoAt j x).smul contMDiffAt_const)
    ext v
    simp
  refine ⟨N', R₂, fun j => W' (q j), n, D, l, hR₂, fun j => ⟨hD j, hDn j⟩,
    hfree.transfer (f := .id ℝ _) (fun p => (hR.isTemplate.append
      hR₂.isTemplate).isSmoothFamily_append hJ₀ (hc p) _) fun p => ?_⟩
  -- the coefficients are the same on each sheet
  have h1 : ∀ᶠ x in 𝓝 (u.toFun p), ∀ j, R₁ j x = 0 ∨ (D j).label t u (l j) p = 0 ∨
      A (c (q j)) x = A (c p) x := by
    refine eventually_all.2 fun j => ?_
    by_cases hp : u.toFun p ∈ W' (q j)
    · filter_upwards [(hWu _ (hR₁ j).1).1.mem_nhds hp] with x hx
      refine .inr ?_
      rw [hl j p hp]
      by_cases hpq : p ∈ connectedComponentIn (u.toFun ⁻¹' W' (q j)) (q j)
      · refine .inr (Finset.sum_congr rfl fun m _ => ?_)
        obtain h1 | h1 := (hWR _ (hR₁ j).1).2 m
        · rw [eq_of_mem_connectedComponentIn (f := fun p => c p m)
            ((hWu _ (hR₁ j).1).1.preimage u.continuous_toFun) (fun p hp => hc' m p (h1 hp)) hpq]
        · have h2 : structureAt (R m) x = 0 := h1 x hx
          rw [h2, smul_zero, smul_zero]
      · exact .inl (indicator_of_notMem hpq _)
    · filter_upwards [(hC₁ j).isClosed.isOpen_compl.mem_nhds fun h => hp (hCW₁ j h).1] with x hx
      exact .inl (hRC₁ j x hx)
  filter_upwards [continuous_snd.continuousAt.eventually h1] with e he
  refine Eq.trans ?_ (conjugateStructure_conjugateStructure_of_isUnit (hc p e.2)).symm
  refine congrArg (conjugateStructure _) ?_
  rw [Fin.sum_univ_add, Finset.sum_mul]
  refine congrArg₂ _ (Finset.sum_congr rfl fun j _ => by simp) (Finset.sum_congr rfl fun j _ => ?_)
  have h2 : structureAt (R₂ j) e.2 = structureAt (R₁ j) e.2 * (1 + A (c (q j)) e.2) := rfl
  simp only [Fin.append_right, h2, Pi.mul_apply, ContinuousLinearMap.id_apply, smul_mul_assoc]
  obtain h3 | h3 | h3 := he j
  · have h4 : structureAt (R₁ j) e.2 = 0 := h3
    rw [h4, zero_mul, zero_mul]
  · rw [h3, mul_zero, zero_smul, zero_smul]
  · rw [h3]

end BareCurves
