/-
The translations of quantum observables on linear functionals.
-/
import Canon.Lemmas.FieldTheory.BV.Quantum.Assembly.Operations
import Canon.Lemmas.FieldTheory.BV.Quantum.Convenient.Probe
import Canon.Lemmas.FieldTheory.LocalConstancy.ClassicalAction
import Canon.Lemmas.FieldTheory.LocalConstancy.QuantumLeading

/-!
# The linear part of a translation action on quantum observables

An action of translations on the quantum observables with null homotopic generators, both
compatible with the filtration by weight, induces such an action on the linear functionals: lift a
functional to an observable without coefficients of lower rank, apply the action and take the
coefficient of degree one at order zero in `ħ`, which is then the same at every scale.

## Main results

* `BVTheory.Quantisation.exists_isTrivialisedAction`: the induced action.
-/

open scoped Manifold ContDiff Topology
open MeasureTheory TopologicalSpace Set Function PrefactorizationAlgebra

noncomputable section

namespace BVTheory

/-- A constant series acts on the series of observables coefficientwise. -/
theorem QuantumSeries.C_smul_apply {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [MeasurableSpace M] {T : ClassicalTheory n M}
    {G : GaugeFixing T} (c : ℝ) (O : QuantumSeries G) (a : ℕ × ℕ) (Φ : Parametrix G) :
    (PowerSeries.C c • O) a Φ = c • O a Φ := by
  funext s
  rw [QuantumSeries.smul_apply, PowerSeries.coeff_C_mul, PowerSeries.coeff_mk]
  rfl

/-- Only the constant coefficient precedes the linear one. -/
theorem eq_zero_of_seriesRank_lt_linear {c : ℕ × ℕ} (h : seriesRank c < seriesRank (0, 1)) :
    c = (0, 0) := by
  rw [seriesRank_lt_iff] at h
  rcases h with h | ⟨h, h'⟩
  · exact Prod.ext (by simp only at h ⊢; omega) (by simp only at h ⊢; omega)
  · omega

namespace Quantisation

variable {n : ℕ} {T : ClassicalTheory n (EuclideanSpace ℝ (Fin n))} {G : GaugeFixing T}
  (I : Quantisation G)
  {F : PrefactorizationAlgebra.{0} (PowerSeries ℝ) (EuclideanSpace ℝ (Fin n))}
  {e : ∀ U p, (F.obj U).X p →ₗ[PowerSeries ℝ] QuantumSeries G}
  {mul : QuantumSeries G → QuantumSeries G → QuantumSeries G}
  {d : QuantumSeries G → QuantumSeries G}

/-- The elements are observables. -/
theorem isObservable_elements (hF : I.IsObservablesAlgebra F e mul d)
    (U : Opens (EuclideanSpace ℝ (Fin n))) (p : ℤ) (a : (F.obj U).X p) :
    I.IsObservable U p (e U p a).family :=
  (hF.range_eq U p).subset ⟨a, rfl⟩

/-- The differential of an element is its differential as an observable. -/
theorem isObservableDifferential_elements (hF : I.IsObservablesAlgebra F e mul d)
    (U : Opens (EuclideanSpace ℝ (Fin n))) (p : ℤ) (a : (F.obj U).X p) :
    I.IsObservableDifferential (e U p a).family
      (e U (p + 1) ((F.obj U).d p (p + 1) a)).family := by
  rw [hF.map_d]
  exact hF.isObservableOperations.1 U p _ (I.isObservable_elements hF U p a)

/-- **The induced action on linear functionals**, for an action whose smoothness is tested on the
whole space by the probes, and perhaps by further linear forms. -/
theorem exists_isTrivialisedAction (hF : I.IsObservablesAlgebra F e mul d)
    {probe : ∀ (U : Opens (EuclideanSpace ℝ (Fin n))) (p : ℤ), Set ((F.obj U).X p → ℝ)}
    (τ : F.TranslationAction probe) (H : τ.TrivialisingHomotopy)
    (hprobe : ∀ (p : ℤ) (q : ObservableProbe G ((⊤ : Opens (EuclideanSpace ℝ (Fin n))) : Set _)),
      (fun a => q.eval (e ⊤ p a)) ∈ probe ⊤ p)
    (htr : ∀ (k : ℕ) x U V (h : translateOpens x U = V) p a,
      (∀ i j, 2 * i + j < k → e U p a (i, j) = 0) →
        ∀ i j, 2 * i + j < k → e V p ((τ.translate h).f p a) (i, j) = 0)
    (hη : ∀ (k : ℕ) l U p q (h : p + -1 = q) a,
      (∀ i j, 2 * i + j < k → e U p a (i, j) = 0) →
        ∀ i j, 2 * i + j < k → e U q ((H.η l).app U h a) (i, j) = 0)
    (hK : ∀ Φ : Parametrix G, ∃ K, IsRegularisedKernel Φ K)
    (hsmall : ∀ W : Set (Fin 2 → EuclideanSpace ℝ (Fin n)), IsDiagonalNhd W →
      ∃ Φ : Parametrix G, Φ.IsWithin W)
    (hlift : ∀ (a : ℕ × ℕ) (U : Set (EuclideanSpace ℝ (Fin n))) (p : ℤ), IsOpen U →
      ∀ g ∈ observableTerms T.bundle a.2 U p, ∃ O : QuantumSeries G, I.IsObservable U p O.family ∧
        (∀ b, seriesRank b < seriesRank a → O b = 0) ∧ ∀ Φ, O a Φ = g)
    (hconst : ∀ (a : ℕ × ℕ) (p : ℤ) (O : QuantumSeries G), I.IsObservable univ p O.family →
      (∀ b, seriesRank b < seriesRank a → O b = 0) → ∀ Φ Ψ, O a Φ = O a Ψ) :
    ∃ (A : EuclideanSpace ℝ (Fin n) → (p : ℤ) →
        linearTerms T.bundle p →ₗ[ℝ] linearTerms T.bundle p)
      (η : Fin n → (p : ℤ) → linearTerms T.bundle p →ₗ[ℝ] linearTerms T.bundle (p - 1)),
      IsTrivialisedAction T.isEllipticComplex.isFieldOperator A η := by
  obtain ⟨Φ₁, -⟩ := hsmall univ ⟨isOpen_univ, fun _ => trivial⟩
  have hmem := fun U p a => I.isObservable_elements hF U p a
  have h00 : ∀ {O : QuantumSeries G}, O (0, 0) = 0 →
      ∀ b, seriesRank b < seriesRank (0, 1) → O b = 0 := fun h b hb => by
    obtain rfl := eq_zero_of_seriesRank_lt_linear hb
    exact h
  have hsame : ∀ U p (a : (F.obj U).X p), e U p a (0, 0) = 0 →
      ∀ Φ Ψ, e U p a (0, 1) Φ = e U p a (0, 1) Ψ := fun U p a h =>
    hconst _ p _ ((hmem U p a).mono isOpen_univ (subset_univ _)) (h00 h)
  have hsupp : ∀ U p (a : (F.obj U).X p), e U p a (0, 0) = 0 →
      e U p a (0, 1) Φ₁ ∈ observableTerms T.bundle 1 U p := fun U p a h =>
    I.coeff_mem_observableTerms_of_forall_eq (hmem U p a) (hsame U p a h) Φ₁
  -- the elements with a given linear coefficient above the constants
  have hex : ∀ (U : Opens (EuclideanSpace ℝ (Fin n))) p (g : Functional T.bundle 1),
      g ∈ observableTerms T.bundle 1 U p →
        ∃ a, e U p a (0, 0) = 0 ∧ ∀ Φ, e U p a (0, 1) Φ = g := fun U p g hg => by
    obtain ⟨O, hO, h0, h1⟩ := hlift (0, 1) U p U.isOpen g hg
    obtain ⟨a, rfl⟩ := (hF.range_eq U p).superset hO
    exact ⟨a, h0 (0, 0) (seriesRank_lt_of_weight_lt Nat.zero_lt_one), h1⟩
  choose lift hlift0 hlift1 using fun p (g : linearTerms T.bundle p) =>
    hex ⊤ p g (by rw [Opens.coe_top]; exact g.2)
  -- the linear coefficient of the translate depends only on the coefficients of weight below two
  have htcongr : ∀ x p (a b : (F.obj ⊤).X p), e ⊤ p a (0, 0) = e ⊤ p b (0, 0) →
      e ⊤ p a (0, 1) = e ⊤ p b (0, 1) →
      e (translateOpens x ⊤) p ((τ.translate rfl).f p a) (0, 1) =
        e (translateOpens x ⊤) p ((τ.translate rfl).f p b) (0, 1) := fun x p a b h0 h1 => by
    have h := htr 2 x ⊤ _ rfl p (a - b) (fun i j hij => by
      rcases (by omega : i = 0 ∧ (j = 0 ∨ j = 1)) with ⟨rfl, rfl | rfl⟩ <;> rw [map_sub]
      · exact sub_eq_zero.2 h0
      · exact sub_eq_zero.2 h1) 0 1 one_lt_two
    rw [map_sub, map_sub] at h
    exact sub_eq_zero.1 h
  have hηcongr : ∀ i p q (h : p + -1 = q) (a b : (F.obj ⊤).X p),
      e ⊤ p a (0, 0) = e ⊤ p b (0, 0) → e ⊤ p a (0, 1) = e ⊤ p b (0, 1) →
      e ⊤ q ((H.η i).app ⊤ h a) (0, 1) = e ⊤ q ((H.η i).app ⊤ h b) (0, 1) :=
    fun l p q h a b h0 h1 => by
    have h := hη 2 l ⊤ p q h (a - b) (fun i j hij => by
      rcases (by omega : i = 0 ∧ (j = 0 ∨ j = 1)) with ⟨rfl, rfl | rfl⟩ <;> rw [map_sub]
      · exact sub_eq_zero.2 h0
      · exact sub_eq_zero.2 h1) 0 1 one_lt_two
    rw [map_sub, map_sub] at h
    exact sub_eq_zero.1 h
  have hlift_add0 : ∀ p g g', e ⊤ p (lift p (g + g')) (0, 0) =
      e ⊤ p (lift p g + lift p g') (0, 0) := fun p g g' => by
    rw [map_add]
    exact (hlift0 p _).trans (by
      show 0 = e ⊤ p (lift p g) (0, 0) + e ⊤ p (lift p g') (0, 0)
      rw [hlift0, hlift0, add_zero])
  have hlift_add1 : ∀ p g g', e ⊤ p (lift p (g + g')) (0, 1) =
      e ⊤ p (lift p g + lift p g') (0, 1) := fun p g g' => funext fun Φ => by
    rw [map_add, hlift1]
    show _ = e ⊤ p (lift p g) (0, 1) Φ + e ⊤ p (lift p g') (0, 1) Φ
    rw [hlift1, hlift1]
    rfl
  have hlift_smul0 : ∀ p (c : ℝ) g, e ⊤ p (lift p (c • g)) (0, 0) =
      e ⊤ p (PowerSeries.C c • lift p g) (0, 0) := fun p c g => funext fun Φ => by
    rw [map_smul, QuantumSeries.C_smul_apply, hlift0, hlift0]
    exact (smul_zero c).symm
  have hlift_smul1 : ∀ p (c : ℝ) g, e ⊤ p (lift p (c • g)) (0, 1) =
      e ⊤ p (PowerSeries.C c • lift p g) (0, 1) := fun p c g => funext fun Φ => by
    rw [map_smul, QuantumSeries.C_smul_apply, hlift1, hlift1]
    rfl
  have h0tr : ∀ x U p (a : (F.obj U).X p), e U p a (0, 0) = 0 →
      e (translateOpens x U) p ((τ.translate rfl).f p a) (0, 0) = 0 := fun x U p a h =>
    htr 1 x U _ rfl p a (fun i j hij => by
      obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 0 := by omega
      exact h) 0 0 Nat.one_pos
  have h0η : ∀ l U p q (hpq : p + -1 = q) (a : (F.obj U).X p), e U p a (0, 0) = 0 →
      e U q ((H.η l).app U hpq a) (0, 0) = 0 := fun l U p q hpq a h =>
    hη 1 l U p q hpq a (fun i j hij => by
      obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 0 := by omega
      exact h) 0 0 Nat.one_pos
  let A : EuclideanSpace ℝ (Fin n) → (p : ℤ) →
      linearTerms T.bundle p →ₗ[ℝ] linearTerms T.bundle p := fun x p =>
    { toFun := fun g =>
        ⟨e (translateOpens x ⊤) p ((τ.translate rfl).f p (lift p g)) (0, 1) Φ₁,
          I.coeff_mem_observableTerms (hmem _ _ _) (0, 1) _⟩
      map_add' := fun g g' => Subtype.ext <| by
        show e _ p ((τ.translate rfl).f p (lift p (g + g'))) (0, 1) Φ₁ = _
        rw [htcongr x p _ _ (hlift_add0 p g g') (hlift_add1 p g g'), map_add, map_add]
        rfl
      map_smul' := fun c g => Subtype.ext <| by
        show e _ p ((τ.translate rfl).f p (lift p (c • g))) (0, 1) Φ₁ = _
        rw [htcongr x p _ _ (hlift_smul0 p c g) (hlift_smul1 p c g), map_smul, map_smul,
          QuantumSeries.C_smul_apply]
        rfl }
  let η : Fin n → (p : ℤ) → linearTerms T.bundle p →ₗ[ℝ] linearTerms T.bundle (p - 1) := fun i p =>
    { toFun := fun g =>
        ⟨e ⊤ (p - 1) ((H.η i).app ⊤ (sub_eq_add_neg p 1).symm (lift p g)) (0, 1) Φ₁,
          I.coeff_mem_observableTerms (hmem _ _ _) (0, 1) _⟩
      map_add' := fun g g' => Subtype.ext <| by
        show e ⊤ (p - 1) ((H.η i).app ⊤ _ (lift p (g + g'))) (0, 1) Φ₁ = _
        rw [hηcongr i p _ _ _ _ (hlift_add0 p g g') (hlift_add1 p g g'), map_add, map_add]
        rfl
      map_smul' := fun c g => Subtype.ext <| by
        show e ⊤ (p - 1) ((H.η i).app ⊤ _ (lift p (c • g))) (0, 1) Φ₁ = _
        rw [hηcongr i p _ _ _ _ (hlift_smul0 p c g) (hlift_smul1 p c g), map_smul, map_smul,
          QuantumSeries.C_smul_apply]
        rfl }
  -- the differential of a lift
  have hd0 : ∀ p (U : Opens (EuclideanSpace ℝ (Fin n))) (a : (F.obj U).X p),
      e U p a (0, 0) = 0 →
      e U (p + 1) ((F.obj U).d p (p + 1) a) (0, 0) = 0 ∧
      ∀ Φ, e U (p + 1) ((F.obj U).d p (p + 1) a) (0, 1) Φ =
        opDerivationSmooth T.differential (e U p a (0, 1) Φ) := fun p U a h =>
    have hd := I.isObservableDifferential_elements hF U p a
    ⟨I.differential_eq_zero (hmem U p a) (hmem U (p + 1) _) hd (h00 h)
        (seriesRank_lt_of_weight_lt Nat.zero_lt_one),
      fun Φ => I.differential_leading (hmem U p a) (hmem U (p + 1) _) hd (h00 h) Φ⟩
  refine ⟨A, η, ⟨fun p g => Subtype.ext ?_, fun x p U hU g hg => ?_, fun i p U hU g hg => ?_,
    fun x p g => Subtype.ext ?_, fun i p g s hs t => ?_⟩⟩
  · show e _ p ((τ.translate rfl).f p (lift p g)) (0, 1) Φ₁ = g
    have h0 : translateOpens (0 : EuclideanSpace ℝ (Fin n)) ⊤ = ⊤ := by ext; simp [translateOpens]
    have key : ∀ V (h : translateOpens (0 : EuclideanSpace ℝ (Fin n)) ⊤ = V),
        e _ p ((τ.translate
          (rfl : translateOpens (0 : EuclideanSpace ℝ (Fin n)) ⊤ = _)).f p (lift p g)) =
          e V p ((τ.translate h).f p (lift p g)) := by
      rintro V rfl; rfl
    rw [key ⊤ h0, τ.translate_zero h0]
    exact hlift1 p g _
  · obtain ⟨a, ha0, ha1⟩ := hex ⟨U, hU⟩ p g hg
    have hle : translateOpens x ⟨U, hU⟩ ≤ translateOpens x ⊤ :=
      fun y _ => Opens.mem_mk.2 trivial
    have hc :=
      congr($(τ.translate_extend (rfl : translateOpens x ⟨U, hU⟩ = _) rfl le_top hle).f p a)
    simp only [HomologicalComplex.comp_f, ModuleCat.comp_apply] at hc
    show e (translateOpens x ⊤) p ((τ.translate rfl).f p (lift p g)) (0, 1) Φ₁ ∈ _
    rw [htcongr x p (lift p g) ((F.extend le_top).f p a) (by rw [hlift0, hF.map_extend, ha0])
      (funext fun Φ => by rw [hlift1, hF.map_extend, ha1]), ← hc, hF.map_extend]
    refine observableTerms_mono ?_ (hsupp _ p _ (h0tr x _ p a ha0))
    exact fun y hy => ⟨y - x, hy, sub_add_cancel y x⟩
  · obtain ⟨a, ha0, ha1⟩ := hex ⟨U, hU⟩ p g hg
    show e ⊤ (p - 1) ((H.η i).app ⊤ _ (lift p g)) (0, 1) Φ₁ ∈ _
    rw [hηcongr i p _ _ (lift p g) ((F.extend le_top).f p a)
      (by rw [hlift0, hF.map_extend, ha0]) (funext fun Φ => by rw [hlift1, hF.map_extend, ha1]),
      (H.η i).app_extend, hF.map_extend]
    exact hsupp ⟨U, hU⟩ (p - 1) _ (h0η i _ p _ _ a ha0)
  · show e _ (p + 1) ((τ.translate rfl).f (p + 1) (lift (p + 1) _)) (0, 1) Φ₁ =
      opDerivationSmooth _ (e _ p ((τ.translate rfl).f p (lift p g)) (0, 1) Φ₁)
    have hg := hd0 p ⊤ (lift p g) (hlift0 p g)
    rw [htcongr x (p + 1) _ ((F.obj ⊤).d p (p + 1) (lift p g)) (by rw [hlift0, hg.1])
      (funext fun Φ => by rw [hlift1, hg.2, hlift1]; rfl),
      ← CochainComplex.f_d_apply, (hd0 p _ _ (h0tr x ⊤ p _ (hlift0 p g))).2]
  · -- the derivative along an axis
    let q : ObservableProbe G ((⊤ : Opens (EuclideanSpace ℝ (Fin n))) : Set _) :=
      { index := (0, 1)
        parametrix := fun _ => Φ₁
        kernel := fun j => if j = 0 then s else 0
        isTestKernel := fun j => by
          split_ifs
          exacts [hs, ⟨isSmoothKernel_zero, HasCompactSupport.zero⟩]
        eventually_leaves := fun _ _ _ _ _ _ _ =>
          Filter.eventually_atTop.2 ⟨1, fun j hj => Or.inl (if_neg (by omega))⟩ }
    let φ : (F.obj ⊤).X p → ℝ := fun a => q.eval (e ⊤ p a)
    have hφ : ∀ a, φ a = e ⊤ p a (0, 1) Φ₁ s := fun a => by
      show ∑ᶠ j : ℕ, e ⊤ p a (0, 1) Φ₁ (if j = 0 then s else 0) = _
      rw [finsum_eq_single _ 0 fun j hj => by
        rw [if_neg hj]
        exact (I.coeff_mem_observableTerms (hmem ⊤ p a) (0, 1) Φ₁).1.map_zero, if_pos rfl]
    let Us : Fin 1 → Opens (EuclideanSpace ℝ (Fin n)) := fun _ => ⊤
    obtain ⟨g', hg', hgs, hgd⟩ := τ.smooth Us ⊤ (p := fun _ => p) (r := p) (by simp)
      (fun _ => lift p g) φ (hprobe p q)
    have hdom : translationDomain Us ⊤ = univ :=
      eq_univ_of_forall fun x => ⟨fun _ => le_top, fun i j h => (h (Subsingleton.elim i j)).elim⟩
    rw [hdom, interior_univ] at hgs
    have hgT : ∀ x, g' x = (A (x 0) p g : Functional T.bundle 1) s := fun x => by
      rw [hg' x (hdom ▸ mem_univ x), hφ, hF.map_prod_one]
      rfl
    set v : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i 1
    let line : ℝ → Fin 1 → EuclideanSpace ℝ (Fin n) := fun r _ => r • v
    have hline : HasDerivAt line (fun _ => v) t :=
      hasDerivAt_pi.2 fun _ => by simpa using (hasDerivAt_id t).smul_const v
    have hgf : HasFDerivAt g' (fderiv ℝ g' (line t)) (line t) :=
      ((hgs.differentiableOn (by simp)).differentiableAt Filter.univ_mem).hasFDerivAt
    have hsingle : (fun _ => v : Fin 1 → EuclideanSpace ℝ (Fin n)) = Pi.single 0 v :=
      funext fun j => by
      rw [Subsingleton.elim j 0, Pi.single_eq_same]
    have hmain := hgf.comp_hasDerivAt t hline
    have hfun : g' ∘ line = fun r : ℝ => (A (r • v) p g : Functional T.bundle 1) s :=
      funext fun r => hgT _
    rw [hfun, hsingle, hgd (line t) (by rw [hdom, interior_univ]; trivial) 0 i, hφ,
      hF.map_prod_one, Function.update_self] at hmain
    -- the derivation is the commutator of the homotopy with the differential
    have h1 : ∀ q' (hq : q' + 1 = p) (b : (F.obj ⊤).X q'), e ⊤ q' b (0, 0) = 0 →
        e ⊤ p ((F.obj ⊤).d q' p b) (0, 0) = 0 ∧
        ∀ Φ, e ⊤ p ((F.obj ⊤).d q' p b) (0, 1) Φ =
          opDerivationSmooth T.differential (e ⊤ q' b (0, 1) Φ) := by
      rintro q' rfl b hb
      exact hd0 q' ⊤ b hb
    obtain ⟨hl, hl'⟩ := h1 (p - 1) (sub_add_cancel p 1) _
      (h0η i ⊤ p _ (sub_eq_add_neg p 1).symm _ (hlift0 p g))
    have hd := hd0 p ⊤ (lift p g) (hlift0 p g)
    refine hmain.congr_deriv (congrFun (congrFun (htcongr _ p _ _ ?_ ?_) Φ₁) s)
    · rw [hlift0, ← H.η_d i ⊤ (sub_eq_add_neg p 1).symm (add_neg_cancel_right p 1), map_add]
      show e ⊤ p ((F.obj ⊤).d (p - 1) p _) (0, 0) + e ⊤ p ((H.η i).app ⊤ _ _) (0, 0) = 0
      rw [hl, h0η i ⊤ (p + 1) p _ _ hd.1, add_zero]
    · funext Φ
      rw [hlift1, ← H.η_d i ⊤ (sub_eq_add_neg p 1).symm (add_neg_cancel_right p 1), map_add]
      show e ⊤ p ((F.obj ⊤).d (p - 1) p _) (0, 1) Φ + e ⊤ p ((H.η i).app ⊤ _ _) (0, 1) Φ = _
      rw [hl']
      refine congrArg₂ (· + ·) (congrArg _ (hsame _ _ _ (h0η i ⊤ p _ _ _ (hlift0 p g)) Φ Φ₁)) ?_
      rw [hsame _ _ _ (h0η i ⊤ (p + 1) p _ _ hd.1) Φ Φ₁,
        hηcongr i (p + 1) p (add_neg_cancel_right p 1) _
        (lift (p + 1) (linearTermsDifferential T.isEllipticComplex.isFieldOperator p g))
        (by rw [hd.1, hlift0]) (funext fun Ψ => by rw [hd.2, hlift1, hlift1]; rfl)]
      have hcast : ∀ q' (hq : p + 1 + -1 = q') (b : (F.obj ⊤).X (p + 1)),
          e ⊤ q' ((H.η i).app ⊤ hq b) =
            e ⊤ (p + 1 - 1) ((H.η i).app ⊤ (sub_eq_add_neg (p + 1) 1).symm b) := by
        intro q' hq b
        obtain rfl : q' = p + 1 - 1 := by omega
        rfl
      rw [hcast]
      rfl

end Quantisation

end BVTheory
