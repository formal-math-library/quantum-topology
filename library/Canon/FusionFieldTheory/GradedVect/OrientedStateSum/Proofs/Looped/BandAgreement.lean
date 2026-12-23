/-
Bands that agree over a set of the line.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Looped.BandSquare

/-!
# Agreement of bands

Two bands agree at two times over a set of the line when the points of their images, extended by
zeros, and the values of their frames do. Bands with the same intervals that agree over the open
unit interval give the same simplices; conversely equal simplices and equal points give equal
frames.

## Main definitions and results

* `FusionFieldTheory.BandsAgreeAt`: agreement at two times over a set of the line.
* `FusionFieldTheory.flatTime`: the reparametrisation of the interval flat near its ends.
* `FusionFieldTheory.IsBandRestriction.congr`: agreeing bands have equal restrictions.
* `FusionFieldTheory.bandsAgreeAt_of_bandGraph_eq`: the frames from the graph.
-/

open Bundle Module Set CategoryTheory Opposite Simplicial HigherBord HigherCat
  HigherCat.NUpleSimplicialSpace
open scoped Manifold ContDiff

noncomputable section

namespace FusionFieldTheory

/-- The reparametrisation of the interval that is constant near its ends. -/
def flatTime (t : Fin 1 → ℝ) : Fin 1 → ℝ := fun _ => Real.smoothTransition (3 * t 0 - 1)

/-- It is smooth. -/
theorem contDiff_flatTime : ContDiff ℝ ∞ flatTime :=
  contDiff_pi.2 fun _ => Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul (contDiff_apply ℝ ℝ 0)).sub contDiff_const)

/-- Equal pullbacks of intervals along equal maps. -/
theorem comapIntervals_congr {k : Fin 3 → ℕ} {l m : ℕ} (I : ∀ i, IntSimplex (k i) l)
    {c c' : (Fin m → ℝ) → Fin l → ℝ} (h : c = c') (hc : ContDiff ℝ ∞ c) (hc' : ContDiff ℝ ∞ c') :
    comapIntervals I c hc = comapIntervals I c' hc' := by
  subst h
  rfl

/-- Narrowed intervals pulled back are pulled back intervals narrowed. -/
theorem comapIntervals_narrowIntervals {l m : ℕ}
    (I : ∀ i : Fin 3, IntSimplex (surfaceSteps i) l) {p q : (Fin l → ℝ) → ℝ}
    (hp : ContDiff ℝ ∞ p) (hq : ContDiff ℝ ∞ q) (hpq : ∀ t, p t < q t)
    {c : (Fin m → ℝ) → Fin l → ℝ} (hc : ContDiff ℝ ∞ c) {p' q' : (Fin m → ℝ) → ℝ}
    (hp' : ContDiff ℝ ∞ p') (hq' : ContDiff ℝ ∞ q') (hpq' : ∀ t, p' t < q' t)
    (ep : ∀ t, p (c t) = p' t) (eq : ∀ t, q (c t) = q' t) :
    comapIntervals (narrowIntervals I p q hp hq hpq) c hc =
      narrowIntervals (comapIntervals I c hc) p' q' hp' hq' hpq' := by
  funext i
  refine IntSimplex.ext (funext fun j => funext fun s => ?_) (funext fun j => funext fun s => ?_)
    <;> fin_cases i
  all_goals simp [comapIntervals, narrowIntervals, timePoint, ep, eq]

/-- Intervals narrowed from nought to one are the same. -/
theorem narrowIntervals_zero_one {l : ℕ} (I : ∀ i : Fin 3, IntSimplex (surfaceSteps i) l)
    {p q : (Fin l → ℝ) → ℝ} (hp : ContDiff ℝ ∞ p) (hq : ContDiff ℝ ∞ q) (hpq : ∀ t, p t < q t)
    (ep : ∀ t, p t = 0) (eq : ∀ t, q t = 1) : narrowIntervals I p q hp hq hpq = I := by
  funext i
  refine IntSimplex.ext (funext fun j => funext fun s => ?_) (funext fun j => funext fun s => ?_)
    <;> fin_cases i
  all_goals simp only [narrowIntervals, ep, eq, sub_self, sub_zero, zero_mul, one_mul, zero_add,
    add_zero]
  all_goals first
    | rfl
    | exact congrArg (fun k => (I 2).a k s) (Subsingleton.elim (α := Fin 1) 0 j)
    | exact congrArg (fun k => (I 2).b k s) (Subsingleton.elim (α := Fin 1) (Fin.last 0) j)

variable {X Q : Type} {E : X → Type} [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)]
  {S : Type} {r r' l l' : ℕ}

/-- The value of a band at equal arguments. -/
theorem bandValue_congr {g : (Fin l → ℝ) × (S × ℝ) → X}
    (A : ∀ q, EuclideanSpace ℝ (Fin 2) × ℝ →ₗ[ℝ] E (g q)) {q q' : (Fin l → ℝ) × (S × ℝ)}
    (hq : q = q') {w w' : EuclideanSpace ℝ (Fin 2) × ℝ} (hw : w = w') :
    (⟨g q, A q w⟩ : TotalSpace (EuclideanSpace ℝ (Fin 3)) E) = ⟨g q', A q' w'⟩ := by
  subst hq hw
  rfl

/-- Two bands agree at two times over a set of the line: their extended points and their
frames. -/
def BandsAgreeAt (J : (Fin l → ℝ) → S × ℝ → (Fin r → ℝ) × (Fin 3 → ℝ))
    (g : (Fin l → ℝ) × (S × ℝ) → X) (A : ∀ q, EuclideanSpace ℝ (Fin 2) × ℝ →ₗ[ℝ] E (g q))
    (J' : (Fin l' → ℝ) → S × ℝ → (Fin r' → ℝ) × (Fin 3 → ℝ))
    (g' : (Fin l' → ℝ) × (S × ℝ) → X) (A' : ∀ q, EuclideanSpace ℝ (Fin 2) × ℝ →ₗ[ℝ] E (g' q))
    (t : Fin l → ℝ) (t' : Fin l' → ℝ) (U : Set ℝ) : Prop :=
  ∀ p : S × ℝ, p.2 ∈ U → extendZeroProd r 3 (J t p) = extendZeroProd r' 3 (J' t' p) ∧
    ∀ w, (⟨g (t, p), A (t, p) w⟩ : TotalSpace (EuclideanSpace ℝ (Fin 3)) E) =
      ⟨g' (t', p), A' (t', p) w⟩

variable {J : (Fin l → ℝ) → S × ℝ → (Fin r → ℝ) × (Fin 3 → ℝ)}
  {g : (Fin l → ℝ) × (S × ℝ) → X} {A : ∀ q, EuclideanSpace ℝ (Fin 2) × ℝ →ₗ[ℝ] E (g q)}
  {J' : (Fin l' → ℝ) → S × ℝ → (Fin r' → ℝ) × (Fin 3 → ℝ)}
  {g' : (Fin l' → ℝ) × (S × ℝ) → X} {A' : ∀ q, EuclideanSpace ℝ (Fin 2) × ℝ →ₗ[ℝ] E (g' q)}

/-- Agreement is symmetric. -/
theorem BandsAgreeAt.symm {t : Fin l → ℝ} {t' : Fin l' → ℝ} {U : Set ℝ}
    (h : BandsAgreeAt J g A J' g' A' t t' U) : BandsAgreeAt J' g' A' J g A t' t U :=
  fun p hp => ⟨(h p hp).1.symm, fun w => ((h p hp).2 w).symm⟩

/-- Bands that agree agree on corresponding parts of the line. -/
theorem BandsAgreeAt.narrow {t : Fin l → ℝ} {t' : Fin l' → ℝ} {U V : Set ℝ}
    (h : BandsAgreeAt J g A J' g' A' t t' U) {p q : (Fin l → ℝ) → ℝ} {p' q' : (Fin l' → ℝ) → ℝ}
    (hp : p t = p' t') (hq : q t = q' t')
    (hV : ∀ u ∈ V, (1 - u) * p t + u * q t ∈ U) :
    BandsAgreeAt (fun s z => J s (z.1, (1 - z.2) * p s + z.2 * q s))
      (fun z => g (z.1, (z.2.1, (1 - z.2.2) * p z.1 + z.2.2 * q z.1)))
      (fun z => (A (z.1, (z.2.1, (1 - z.2.2) * p z.1 + z.2.2 * q z.1))).comp
        (scaleLine (q z.1 - p z.1)))
      (fun s z => J' s (z.1, (1 - z.2) * p' s + z.2 * q' s))
      (fun z => g' (z.1, (z.2.1, (1 - z.2.2) * p' z.1 + z.2.2 * q' z.1)))
      (fun z => (A' (z.1, (z.2.1, (1 - z.2.2) * p' z.1 + z.2.2 * q' z.1))).comp
        (scaleLine (q' z.1 - p' z.1))) t t' V := by
  intro z hz
  obtain ⟨h1, h2⟩ := h (z.1, (1 - z.2) * p t + z.2 * q t) (hV _ hz)
  refine ⟨h1.trans ?_, fun w => (h2 (scaleLine (q t - p t) w)).trans ?_⟩
  · simp only [hp, hq]
  · exact bandValue_congr A' (by rw [hp, hq]) (by rw [hp, hq])

variable [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 3)) E)] [TopologicalSpace X]
  {φ : Q → OrthonormalFrameB 3 E} {o : Manifold.Orientation (𝓡 2) S}

omit [IsManifold (𝓡 2) ∞ S] in
/-- **Agreeing bands with the same intervals have equal restrictions.** -/
theorem IsBandRestriction.congr [FiberBundle (EuclideanSpace ℝ (Fin 3)) E]
    [VectorBundle ℝ (EuclideanSpace ℝ (Fin 3)) E] {m : ℕ}
    {I : ∀ i : Fin 3, IntSimplex (surfaceSteps i) l}
    {I' : ∀ i : Fin 3, IntSimplex (surfaceSteps i) l'}
    {c : (Fin m → ℝ) → Fin l → ℝ} {c' : (Fin m → ℝ) → Fin l' → ℝ}
    {σ : (((oriented E).obj (1 : ℕ)).obj (op surfaceLevel)) _⦋m⦌}
    (h : IsBandRestriction I J g A c σ) (hc : ContDiff ℝ ∞ c) (hc' : ContDiff ℝ ∞ c')
    (hI : comapIntervals I c hc = comapIntervals I' c' hc')
    (hJ : ∀ t, ContMDiff ((𝓡 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, (Fin r → ℝ) × (Fin 3 → ℝ)) ∞ (J t))
    (hJ' : ∀ t, ContMDiff ((𝓡 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, (Fin r' → ℝ) × (Fin 3 → ℝ)) ∞ (J' t))
    (hag : ∀ t, BandsAgreeAt J g A J' g' A' (c t) (c' t) (Ioo 0 1)) :
    IsBandRestriction I' J' g' A' c' σ := by
  obtain ⟨_, h1, h2⟩ := h
  exact ⟨hc', h1.trans hI, h2.trans (bandGraph_congr (fun t => hJ _) (fun t => hJ' _)
    (fun t p hp => (hag t p hp).1) fun t p hp => (hag t p hp).2)⟩

omit [TopologicalSpace X] [IsManifold (𝓡 2) ∞ S]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 3)) E)] in
/-- **The frames from the graph.** Bands with one graph whose points agree over the open unit
interval agree there. -/
theorem bandsAgreeAt_of_bandGraph_eq {m : ℕ} {J : (Fin m → ℝ) → S × ℝ → (Fin r → ℝ) × (Fin 3 → ℝ)}
    {J' : (Fin m → ℝ) → S × ℝ → (Fin r' → ℝ) × (Fin 3 → ℝ)}
    {g g' : (Fin m → ℝ) × (S × ℝ) → X}
    {A : ∀ q, EuclideanSpace ℝ (Fin 2) × ℝ →ₗ[ℝ] E (g q)}
    {A' : ∀ q, EuclideanSpace ℝ (Fin 2) × ℝ →ₗ[ℝ] E (g' q)}
    (hJ : ∀ t, ContMDiff ((𝓡 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, (Fin r → ℝ) × (Fin 3 → ℝ)) ∞ (J t))
    (hJ' : ∀ t, ContMDiff ((𝓡 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, (Fin r' → ℝ) × (Fin 3 → ℝ)) ∞ (J' t))
    (hinj : ∀ t, Function.Injective (J' t))
    (hd : ∀ t p, Function.Injective
      (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, (Fin r' → ℝ) × (Fin 3 → ℝ)) (J' t) p))
    (hG : bandGraph J g A = bandGraph J' g' A') {t : Fin m → ℝ}
    (hp : ∀ p : S × ℝ, p.2 ∈ Ioo (0 : ℝ) 1 →
      extendZeroProd r 3 (J t p) = extendZeroProd r' 3 (J' t p)) :
    BandsAgreeAt J g A J' g' A' t t (Ioo 0 1) := by
  refine fun p hu => ⟨hp p hu, fun w => ?_⟩
  obtain ⟨⟨t', p'⟩, hu', w', h⟩ := hG.le ⟨(t, p), hu, w, rfl⟩
  obtain ⟨⟨hpt, hv⟩, ha⟩ := Prod.ext_iff.1 h |>.imp_left Prod.ext_iff.1
  have e1 : t' = t := funext fun i => by
    simpa [familyPoint, Total.toInf, timePoint] using
      congrFun (congrArg (fun y : TotalInf 3 m => y.2.2.1) hpt) i.succ
  subst e1
  have e2 : p' = p := by
    refine hinj t' (extendZeroProd_injective _ 3 ((Prod.ext ?_ ?_).trans (hp p hu)))
    · exact congrArg (fun y : TotalInf 3 m => y.1) hpt
    · exact congrArg (fun y : TotalInf 3 m => y.2.1) hpt
  subst e2
  have e3 := extendZeroProd_mfderiv_congr_on (hJ t') (hJ' t') isOpen_Ioo hp hu w
  obtain rfl : w' = w := hd t' p' (extendZeroProd_injective _ 3 (hv.trans e3))
  exact ha.symm

end FusionFieldTheory
