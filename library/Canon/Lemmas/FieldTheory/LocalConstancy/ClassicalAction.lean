/-
The translations of classical observables on linear functionals.
-/
import Canon.FieldTheory.BV.Observables
import Canon.FieldTheory.TranslationAction
import Canon.FieldTheory.WeissDescent
import Canon.Lemmas.FieldTheory.BV.Convenient.Value
import Canon.Lemmas.FieldTheory.LocalConstancy.CELeading
import Canon.Lemmas.Algebra.Homology.QuasiIsoElements
import Canon.Lemmas.FieldTheory.LocalConstancy.LinearAction
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# The linear part of a translation action

An action of translations on the classical observables with null homotopic generators, both
compatible with the filtration by polynomial degree, induces such an action on the linear
functionals: apply it to the observable with that linear coefficient alone and take the linear
coefficient of the result.

## Main results

* `BVTheory.LInfinityTheory.exists_isTrivialisedAction`: the induced action.
-/

open scoped Manifold ContDiff Topology
open MeasureTheory TopologicalSpace Set Function PrefactorizationAlgebra

noncomputable section

namespace BVTheory

variable {n : ℕ} {E : FieldBundle n (EuclideanSpace ℝ (Fin n))}
  {U : Set (EuclideanSpace ℝ (Fin n))} {d : ℤ} {k : ℕ}

/-- The sequence with a single coefficient is an observable. -/
theorem isClassicalObservable_single {G : Functional E k} (hG : G ∈ observableTerms E k U d) :
    IsClassicalObservable U d (Pi.single k G : Jet E) :=
  isClassicalObservable_of_coeff fun j => by
    rcases eq_or_ne j k with rfl | hj
    · simpa using hG
    · simp [hj]

/-- On smooth arrays the value of an observable is its coefficient. -/
theorem observableValue_of_isSmoothKernel {O : Jet E} (hU : IsOpen U)
    (hO : IsClassicalObservable U d O) (s : SectionOver E U) (hs : IsSmoothKernel s.kernel) :
    observableValue U s O = O s.degree s.kernel :=
  observableValue_eq hU s (hO.isDistribution _) (hO.hasCompactSupportIn _).isCompact_distSupport
    (hO.hasCompactSupportIn _).distSupport_subset hs fun _ _ => .rfl

end BVTheory

namespace PrefactorizationAlgebra

variable {R : Type*} [CommRing R] {X : Type*} [TopologicalSpace X] {V : Type*} [AddCommGroup V]
  [Module R V] {F : PrefactorizationAlgebra R X} {e : ∀ U p, (F.obj U).X p →ₗ[R] V}
  {S : Opens X → ℤ → Set V} {one : V} {mul : V → V → V} {d : V → V}

/-- The product of a family of one element is that element. -/
theorem IsAlgebraOfElements.map_prod_one (hF : F.IsAlgebraOfElements e S one mul d)
    (U : Fin 1 → Opens X) {W : Opens X} (hU : ∀ i, U i ≤ W)
    (h : Pairwise fun i j => Disjoint (U i) (U j)) {p : Fin 1 → ℤ} {r : ℤ}
    (hr : ∑ i, p i = r) (a : ∀ i, (F.obj (U i)).X (p i)) :
    e W r (F.prod U hU h hr a) = e (U 0) (p 0) (a 0) := by
  obtain rfl : p 0 = r := by simpa using hr
  have key : ∀ (U' V' W' : Opens X) (h1 : U' ≤ W') (h2 : V' ≤ W') (h3 : Disjoint U' V') (q q' : ℤ)
      (hq : 0 = q') (hr' : q + q' = q) (b : (F.obj U').X q),
      e W' q (F.mul h1 h2 h3 hr' b
        ((F.extend bot_le).f q' (((F.obj ⊥).XIsoOfEq hq).hom F.one))) = e U' q b := by
    rintro U' V' W' h1 h2 h3 q _ rfl hr' b
    have hone : ((F.obj ⊥).XIsoOfEq (rfl : (0 : ℤ) = 0)).hom F.one = F.one := by simp
    have h := F.mul_extend (le_refl U') bot_le h1 h2 h3 hr' b F.one
    rw [F.extend_refl] at h
    rw [hone, show F.mul h1 h2 h3 hr' b ((F.extend bot_le).f 0 F.one) = _ from h,
      F.mul_comm, mul_zero, Int.negOnePow_zero, one_smul, F.one_mul, hF.map_extend]
  exact key _ _ _ _ _ _ _ _ _ _ (a 0)

end PrefactorizationAlgebra

namespace BVTheory.LInfinityTheory

variable {n : ℕ} (T : LInfinityTheory n (EuclideanSpace ℝ (Fin n)))
  {F : PrefactorizationAlgebra.{0} ℝ (EuclideanSpace ℝ (Fin n))}
  {e : ∀ U p, (F.obj U).X p →ₗ[ℝ] Jet T.bundle}

/-- The elements are observables. -/
theorem isClassicalObservable_elements
    (hF : F.IsAlgebraOfElements e T.observables (observableOne T.bundle) observableMul
      T.ceDifferential)
    (U : Opens (EuclideanSpace ℝ (Fin n))) (p : ℤ) (a : (F.obj U).X p) :
    IsClassicalObservable U p (e U p a) :=
  (hF.range_eq U p).subset ⟨a, rfl⟩

/-- **The induced action on linear functionals.** -/
theorem exists_isTrivialisedAction
    (hF : F.IsAlgebraOfElements e T.observables (observableOne T.bundle) observableMul
      T.ceDifferential)
    (τ : F.TranslationAction fun U p =>
      {φ | ∃ s, φ = fun a => observableValue (U : Set (EuclideanSpace ℝ (Fin n))) s (e U p a)})
    (H : τ.TrivialisingHomotopy)
    (htr : ∀ (k : ℕ) x U V (h : translateOpens x U = V) p a,
      (∀ j < k, e U p a j = 0) → ∀ j < k, e V p ((τ.translate h).f p a) j = 0)
    (hη : ∀ (k : ℕ) i U p q (h : p + -1 = q) a,
      (∀ j < k, e U p a j = 0) → ∀ j < k, e U q ((H.η i).app U h a) j = 0) :
    ∃ (A : EuclideanSpace ℝ (Fin n) → (p : ℤ) →
        linearTerms T.bundle p →ₗ[ℝ] linearTerms T.bundle p)
      (η : Fin n → (p : ℤ) → linearTerms T.bundle p →ₗ[ℝ] linearTerms T.bundle (p - 1)),
      IsTrivialisedAction T.isEllipticComplex.isFieldOperator A η := by
  have hmem := fun U p a => (T.isClassicalObservable_elements hF U p a)
  -- the elements with a given linear coefficient alone
  have hex : ∀ p (G : linearTerms T.bundle p),
      ∃ a, e ⊤ p a = Pi.single 1 (G : Functional T.bundle 1) := fun p G =>
    (hF.range_eq ⊤ p).superset (by
      show IsClassicalObservable _ p _
      rw [Opens.coe_top]
      exact isClassicalObservable_single G.2)
  choose lift hlift using hex
  have hadd : ∀ p G G', lift p (G + G') = lift p G + lift p G' := fun p G G' =>
    hF.injective ⊤ p <| by simp [hlift, Pi.single_add]
  have hsmul : ∀ p (c : ℝ) G, lift p (c • G) = c • lift p G := fun p c G =>
    hF.injective ⊤ p <| by simp [hlift, Pi.single_smul]
  have hlift0 : ∀ p G, ∀ j < 1, e ⊤ p (lift p G) j = 0 := fun p G j hj => by
    rw [hlift, Pi.single_eq_of_ne (by omega)]
  -- the linear coefficient of the translate depends only on the linear coefficient
  have htcongr : ∀ x p (a b : (F.obj ⊤).X p), e ⊤ p a 0 = e ⊤ p b 0 → e ⊤ p a 1 = e ⊤ p b 1 →
      e (translateOpens x ⊤) p ((τ.translate rfl).f p a) 1 =
        e (translateOpens x ⊤) p ((τ.translate rfl).f p b) 1 := fun x p a b h0 h1 => by
    have h := htr 2 x ⊤ _ rfl p (a - b) (fun j hj => by
      rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;> simp [h0, h1]) 1 one_lt_two
    simpa [sub_eq_zero] using h
  have hηcongr : ∀ i p q (h : p + -1 = q) (a b : (F.obj ⊤).X p), e ⊤ p a 0 = e ⊤ p b 0 →
      e ⊤ p a 1 = e ⊤ p b 1 → e ⊤ q ((H.η i).app ⊤ h a) 1 = e ⊤ q ((H.η i).app ⊤ h b) 1 :=
    fun i p q h a b h0 h1 => by
    have h := hη 2 i ⊤ p q h (a - b) (fun j hj => by
      rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;> simp [h0, h1]) 1 one_lt_two
    simpa [sub_eq_zero] using h
  let A : EuclideanSpace ℝ (Fin n) → (p : ℤ) →
      linearTerms T.bundle p →ₗ[ℝ] linearTerms T.bundle p := fun x p =>
    { toFun := fun G => ⟨e (translateOpens x ⊤) p ((τ.translate rfl).f p (lift p G)) 1,
        observableTerms_mono (subset_univ _) ((hmem _ _ _).coeff 1)⟩
      map_add' := fun G G' => Subtype.ext (by simp [hadd])
      map_smul' := fun c G => Subtype.ext (by simp [hsmul]) }
  let η : Fin n → (p : ℤ) → linearTerms T.bundle p →ₗ[ℝ] linearTerms T.bundle (p - 1) := fun i p =>
    { toFun := fun G => ⟨e ⊤ (p - 1) ((H.η i).app ⊤ (sub_eq_add_neg p 1).symm (lift p G)) 1,
        observableTerms_mono (subset_univ _) ((hmem _ _ _).coeff 1)⟩
      map_add' := fun G G' => Subtype.ext (by simp [hadd])
      map_smul' := fun c G => Subtype.ext (by simp [hsmul]) }
  -- the differential of a lift
  have hd0 : ∀ p (U : Opens (EuclideanSpace ℝ (Fin n))) (a : (F.obj U).X p), e U p a 0 = 0 →
      e U (p + 1) ((F.obj U).d p (p + 1) a) 0 = 0 ∧
      e U (p + 1) ((F.obj U).d p (p + 1) a) 1 =
        opDerivationSmooth (T.bracket 1).toFieldOp (e U p a 1) := fun p U a h => by
    have hlt : ∀ j < 1, e U p a j = 0 := fun j hj => by
      obtain rfl : j = 0 := by omega
      exact h
    rw [hF.map_d]
    exact ⟨T.ceDifferential_eq_zero (hmem U p a) hlt Nat.zero_lt_one,
      T.ceDifferential_leading (hmem U p a) hlt⟩
  refine ⟨A, η, ⟨fun p G => Subtype.ext ?_, fun x p U hU G hG => ?_, fun i p U hU G hG => ?_,
    fun x p G => Subtype.ext ?_, fun i p G s hs t => ?_⟩⟩
  · show e _ p ((τ.translate rfl).f p (lift p G)) 1 = G
    have h0 : translateOpens (0 : EuclideanSpace ℝ (Fin n)) ⊤ = ⊤ := by ext; simp [translateOpens]
    have key : ∀ V (h : translateOpens (0 : EuclideanSpace ℝ (Fin n)) ⊤ = V),
        e _ p ((τ.translate
          (rfl : translateOpens (0 : EuclideanSpace ℝ (Fin n)) ⊤ = _)).f p (lift p G)) =
          e V p ((τ.translate h).f p (lift p G)) := by
      rintro V rfl; rfl
    rw [key ⊤ h0, τ.translate_zero h0]
    simp [hlift]
  · obtain ⟨a, ha⟩ : ∃ a, e ⟨U, hU⟩ p a = Pi.single 1 (G : Functional T.bundle 1) :=
      (hF.range_eq _ p).superset (isClassicalObservable_single hG)
    have hext : lift p G = (F.extend le_top).f p a :=
      hF.injective ⊤ p (by rw [hlift, hF.map_extend, ha])
    have hle : translateOpens x ⟨U, hU⟩ ≤ translateOpens x ⊤ :=
      fun y _ => Opens.mem_mk.2 trivial
    have hc :=
      congr($(τ.translate_extend (rfl : translateOpens x ⟨U, hU⟩ = _) rfl le_top hle).f p a)
    simp only [HomologicalComplex.comp_f, ModuleCat.comp_apply] at hc
    show e (translateOpens x ⊤) p ((τ.translate rfl).f p (lift p G)) 1 ∈ _
    rw [hext, ← hc, hF.map_extend]
    refine observableTerms_mono ?_ ((hmem _ _ _).coeff 1)
    exact fun y hy => ⟨y - x, hy, sub_add_cancel y x⟩
  · obtain ⟨a, ha⟩ : ∃ a, e ⟨U, hU⟩ p a = Pi.single 1 (G : Functional T.bundle 1) :=
      (hF.range_eq _ p).superset (isClassicalObservable_single hG)
    have hext : lift p G = (F.extend le_top).f p a :=
      hF.injective ⊤ p (by rw [hlift, hF.map_extend, ha])
    show e ⊤ (p - 1) ((H.η i).app ⊤ _ (lift p G)) 1 ∈ _
    rw [hext, (H.η i).app_extend, hF.map_extend]
    exact (hmem _ _ _).coeff 1
  · show e _ (p + 1) ((τ.translate rfl).f (p + 1) (lift (p + 1) _)) 1 =
      opDerivationSmooth _ (e _ p ((τ.translate rfl).f p (lift p G)) 1)
    have hG := hd0 p ⊤ (lift p G) (hlift0 p G 0 Nat.zero_lt_one)
    rw [htcongr x (p + 1) _ ((F.obj ⊤).d p (p + 1) (lift p G)) (by simp [hlift, hG.1])
      (by simp only [hlift, hG.2, Pi.single_eq_same]; rfl),
      ← CochainComplex.f_d_apply,
      (hd0 p _ _ (htr 1 x ⊤ _ rfl p _ (hlift0 p G) 0 Nat.zero_lt_one)).2]
  · -- the derivative along an axis
    let sec : SectionOver T.bundle ((⊤ : Opens (EuclideanSpace ℝ (Fin n))) : Set _) :=
      ⟨1, s, hs.1.contMDiffOn⟩
    let φ : (F.obj ⊤).X p → ℝ := fun a => observableValue _ sec (e ⊤ p a)
    have hφ : ∀ a, φ a = e ⊤ p a 1 s := fun a => observableValue_of_isSmoothKernel isOpen_univ (hmem ⊤ p a) sec hs.1
    let Us : Fin 1 → Opens (EuclideanSpace ℝ (Fin n)) := fun _ => ⊤
    obtain ⟨g, hg, hgs, hgd⟩ := τ.smooth Us ⊤ (p := fun _ => p) (r := p) (by simp)
      (fun _ => lift p G) φ ⟨sec, rfl⟩
    have hdom : translationDomain Us ⊤ = univ :=
      eq_univ_of_forall fun x => ⟨fun _ => le_top, fun i j h => (h (Subsingleton.elim i j)).elim⟩
    rw [hdom, interior_univ] at hgs
    have hgT : ∀ x, g x = (A (x 0) p G : Functional T.bundle 1) s := fun x => by
      rw [hg x (hdom ▸ mem_univ x), hφ, hF.map_prod_one]
      rfl
    set v : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i 1
    let line : ℝ → Fin 1 → EuclideanSpace ℝ (Fin n) := fun r _ => r • v
    have hline : HasDerivAt line (fun _ => v) t :=
      hasDerivAt_pi.2 fun _ => by simpa using (hasDerivAt_id t).smul_const v
    have hgf : HasFDerivAt g (fderiv ℝ g (line t)) (line t) :=
      ((hgs.differentiableOn (by simp)).differentiableAt Filter.univ_mem).hasFDerivAt
    have hsingle : (fun _ => v : Fin 1 → EuclideanSpace ℝ (Fin n)) = Pi.single 0 v :=
      funext fun j => by
      rw [Subsingleton.elim j 0, Pi.single_eq_same]
    have hmain := hgf.comp_hasDerivAt t hline
    have hfun : g ∘ line = fun r : ℝ => (A (r • v) p G : Functional T.bundle 1) s :=
      funext fun r => hgT _
    rw [hfun, hsingle, hgd (line t) (by rw [hdom, interior_univ]; trivial) 0 i, hφ,
      hF.map_prod_one, Function.update_self] at hmain
    refine hmain.congr_deriv (congrFun (htcongr _ p _ _ ?_ ?_) s)
    all_goals rw [hlift, ← H.η_d i ⊤ (sub_eq_add_neg p 1).symm (add_neg_cancel_right p 1), map_add]
    all_goals
      have h1 : ∀ q (hq : q + 1 = p) (b : (F.obj ⊤).X q), e ⊤ q b 0 = 0 →
          e ⊤ p ((F.obj ⊤).d q p b) 0 = 0 ∧
          e ⊤ p ((F.obj ⊤).d q p b) 1 =
            opDerivationSmooth (T.bracket 1).toFieldOp (e ⊤ q b 1) := by
        rintro q rfl b hb
        exact hd0 q ⊤ b hb
      obtain ⟨hl, hl'⟩ := h1 (p - 1) (sub_add_cancel p 1) _
        (hη 1 i ⊤ p _ (sub_eq_add_neg p 1).symm _ (hlift0 p G) 0 Nat.zero_lt_one)
      have hd := hd0 p ⊤ (lift p G) (hlift0 p G 0 Nat.zero_lt_one)
      rw [Pi.add_apply]
    · rw [hl, hη 1 i ⊤ (p + 1) p (add_neg_cancel_right p 1) _ (fun j hj => by
        obtain rfl : j = 0 := by omega
        exact hd.1) 0 Nat.zero_lt_one, add_zero, Pi.single_eq_of_ne zero_ne_one]
    · rw [hl', Pi.single_eq_same]
      refine congrArg₂ (· + ·) rfl ?_
      rw [hηcongr i (p + 1) p (add_neg_cancel_right p 1) _
        (lift (p + 1) (linearTermsDifferential T.isEllipticComplex.isFieldOperator p G))
        (by rw [hd.1, hlift, Pi.single_eq_of_ne zero_ne_one])
        (by rw [hd.2, hlift, hlift, Pi.single_eq_same, Pi.single_eq_same]; rfl)]
      have hcast : ∀ q (hq : p + 1 + -1 = q) (b : (F.obj ⊤).X (p + 1)),
          e ⊤ q ((H.η i).app ⊤ hq b) =
            e ⊤ (p + 1 - 1) ((H.η i).app ⊤ (sub_eq_add_neg (p + 1) 1).symm b) := by
        intro q hq b
        obtain rfl : q = p + 1 - 1 := by omega
        rfl
      rw [hcast]
      rfl

end BVTheory.LInfinityTheory
