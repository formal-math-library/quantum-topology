/-
Tests of smooth translation actions, trivialising homotopies and local constancy.
-/
import Canon.FieldTheory.TranslationAction
import Canon.FieldTheory.ConvenientSpace.Sanity
import Canon.FieldTheory.Prefactorization.Sanity
import Canon.Lemmas.Checks.TranslationAction
import Canon.Lemmas.Algebra.Homology.QuasiIsoElements
import Canon.Lemmas.FurtherTheory.FieldTheory.TranslationLine
import Canon.Lemmas.FurtherNotions.ConvenientBasis
import Canon.Lemmas.FurtherNotions.DerivationFlow
import Canon.Lemmas.FurtherNotions.ScalarSmoothness
import Canon.Lemmas.FurtherNotions.SequenceTranslations
import Canon.Models.FurtherNotions.TestFunctions.Translate
import Canon.Models.FieldTheory.CompactFunctions
import Mathlib.Algebra.Algebra.Subalgebra.Lattice
import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Normed.Algebra.TrivSqZeroExt
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Topology.MetricSpace.ProperSpace.Lemmas

/-!
# Sanity checks for translation actions

On the algebra of compactly supported functions in two degrees the translations act smoothly,
with infinitesimal translation minus the derivative. With the derivative as differential they
are trivial up to homotopy and the algebra is locally constant. With zero differential neither
holds. On the constant algebra of a commutative Banach algebra every bounded derivation `D` gives an
action, by `exp (x D)`. On finite dimensional values the smoothness asked is the usual one, and in
general it is smoothness under all bounded linear forms. Coordinates of infinite bases, and
translations, products or differentials that are not bounded, are refused.
-/

namespace PrefactorizationAlgebra.TranslationSanity

open CategoryTheory TopologicalSpace Set Filter CompactFunctions FurtherNotions
open FurtherNotions.TestFunctions hiding eval
open scoped ContDiff Topology

noncomputable section

/-- The translation of the ambient module. -/
def shiftAmbient (x : Line) : Ambient →ₗ[ℝ] Ambient where
  toFun a := (a.1, shift x a.2.1, shift x a.2.2)
  map_add' a b := by simp
  map_smul' c a := by simp

theorem isSupportedIn_shift {x : Line} {U V : Opens Line} {f : smooth} (hf : IsSupportedIn U f)
    (h : translateOpens x U = V) : IsSupportedIn V (shift x f) := by
  subst h
  refine ⟨hf.1.comp_isClosedEmbedding (Homeomorph.subRight x).isClosedEmbedding,
    fun y hy => ?_⟩
  refine hf.2 (map_mem_closure (f := fun y => y - x) (continuous_id.sub continuous_const) hy
    fun z hz => hz)

theorem shiftAmbient_mem {x : Line} {U V : Opens Line} (h : translateOpens x U = V) {p : ℤ}
    {a : Ambient} (ha : a ∈ values U p) : shiftAmbient x a ∈ values V p :=
  ⟨fun hp => ⟨(ha.1 hp).1, by simp [shiftAmbient, (ha.1 hp).2]⟩,
    fun hp => by simp [shiftAmbient, ha.2.1 hp], isSupportedIn_shift ha.2.2.1 h,
    isSupportedIn_shift ha.2.2.2 h⟩

/-- The translation from an open to its translate. -/
def translation (ε : ℝ) {x : Line} {U V : Opens Line} (h : translateOpens x U = V) :
    (data ε).algebra.obj U ⟶ (data ε).algebra.obj V where
  f p := ModuleCat.ofHom ((shiftAmbient x).restrict fun _ ha => shiftAmbient_mem h ha)
  comm' i j hij := by
    obtain rfl : i + 1 = j := hij
    ext a
    refine Subtype.ext (((data ε).complex_d V i _).trans ?_)
    refine Eq.trans ?_ (congrArg (shiftAmbient x) ((data ε).complex_d U i a).symm)
    change differential ε (shiftAmbient x a.1) = shiftAmbient x (differential ε a.1)
    simp [differential, shiftAmbient, shift_slope]

/-- The infinitesimal translation of the ambient module. -/
def infinitesimal : Ambient →ₗ[ℝ] Ambient where
  toFun a := (0, -slope a.2.1, -slope a.2.2)
  map_add' a b := by simp [add_comm]
  map_smul' c a := by simp

theorem infinitesimal_mem {U : Opens Line} {p : ℤ} {a : Ambient} (ha : a ∈ values U p) :
    infinitesimal a ∈ values U p :=
  ⟨fun hp => ⟨rfl, by simp [infinitesimal, (ha.1 hp).2]⟩,
    fun hp => by simp [infinitesimal, ha.2.1 hp],
    ha.2.2.1.slope.neg,
    ha.2.2.2.slope.neg⟩

/-- The infinitesimal translation as a derivation. -/
def infinitesimalDerivation (ε : ℝ) : (data ε).algebra.Derivation 0 where
  app U {p q} h := infinitesimal.restrict fun a ha => by
    obtain rfl : p = q := by omega
    exact infinitesimal_mem ha
  app_extend := by intros; rfl
  app_mul := by
    intro U V W hU hV hd p q r s hr hs a b
    refine Subtype.ext ?_
    change infinitesimal (product a.1 b.1) =
      product (infinitesimal a.1) b.1 + (0 * p).negOnePow • product a.1 (infinitesimal b.1)
    have key : ∀ A B : Ambient, infinitesimal (product A B) =
        product (infinitesimal A) B + product A (infinitesimal B) := fun A B => by
      refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [infinitesimal, product_apply]
    rw [zero_mul, Int.negOnePow_zero, one_smul]
    exact key _ _

/-- The coefficient, and the distributions applied to the two functions, as linear forms. -/
def probes (ε : ℝ) (U : Opens Line) (p : ℤ) : Set (((data ε).algebra.obj U).X p → ℝ) :=
  insert (fun a : values U p => a.1.1)
    ((fun (L : smooth →ₗ[ℝ] ℝ) (a : values U p) => L a.1.2.1) '' distributions U ∪
      (fun (L : smooth →ₗ[ℝ] ℝ) (a : values U p) => L a.1.2.2) '' distributions U)

/-- A set is bounded when its coefficients are bounded and distributions are bounded on it. -/
theorem isScalarlyBounded_probes_iff {ε : ℝ} {U : Opens Line} {p : ℤ} {A : Set (values U p)} :
    IsScalarlyBounded (fun φ : probes ε U p => φ.1) A ↔ (∃ C, ∀ a ∈ A, |a.1.1| ≤ C) ∧
      ∀ L ∈ distributions U, ∃ C, ∀ a ∈ A, |L a.1.2.1| ≤ C ∧ |L a.1.2.2| ≤ C := by
  refine ⟨fun h => ⟨h ⟨_, mem_insert _ _⟩, fun L hL => ?_⟩, fun ⟨h, h'⟩ => ?_⟩
  · obtain ⟨C, hC⟩ := h ⟨_, mem_insert_of_mem _ (Or.inl ⟨L, hL, rfl⟩)⟩
    obtain ⟨C', hC'⟩ := h ⟨_, mem_insert_of_mem _ (Or.inr ⟨L, hL, rfl⟩)⟩
    exact ⟨max C C', fun a ha => ⟨(hC a ha).trans (le_max_left _ _),
      (hC' a ha).trans (le_max_right _ _)⟩⟩
  · rintro ⟨φ, rfl | ⟨L, hL, rfl⟩ | ⟨L, hL, rfl⟩⟩
    · exact h
    · exact (h' L hL).imp fun C hC a ha => (hC a ha).1
    · exact (h' L hL).imp fun C hC a ha => (hC a ha).2

/-- The values are convenient vector spaces. -/
theorem isConvenientOn_probes (ε : ℝ) (U : Opens Line) (p : ℤ) :
    IsConvenientOn (fun φ : probes ε U p => φ.1) (univ : Set (values U p)) where
  zero_mem := trivial
  add_mem _ _ _ _ := trivial
  smul_mem _ _ _ := trivial
  map_add φ a _ b _ := by
    obtain ⟨φ, rfl | ⟨L, hL, rfl⟩ | ⟨L, hL, rfl⟩⟩ := φ
    exacts [rfl, L.map_add _ _, L.map_add _ _]
  map_smul φ c a _ := by
    obtain ⟨φ, rfl | ⟨L, hL, rfl⟩ | ⟨L, hL, rfl⟩⟩ := φ
    exacts [rfl, L.map_smul _ _, L.map_smul _ _]
  eq_zero a _ h := by
    refine Subtype.ext (Prod.ext (h ⟨_, mem_insert _ _⟩) (Prod.ext ?_ ?_)) <;> ext y
    · exact h ⟨_, mem_insert_of_mem _ (Or.inl ⟨_, eval_mem_distributions y, rfl⟩)⟩
    · exact h ⟨_, mem_insert_of_mem _ (Or.inr ⟨_, eval_mem_distributions y, rfl⟩)⟩
  exists_tendsto x t B _ _ hB ht hx := by
    obtain ⟨⟨C, hC⟩, hL⟩ := isScalarlyBounded_probes_iff.1 hB
    have component : ∀ π : Ambient →ₗ[ℝ] smooth, (∀ a : values U p, IsSupportedIn U (π a.1)) →
        (∀ L ∈ distributions U, ∃ C, ∀ a ∈ B, |L (π a.1)| ≤ C) →
        ∃ f : smooth, IsSupportedIn U f ∧
          (∀ L ∈ distributions U, Tendsto (fun j => L (π (x j).1)) atTop (𝓝 (L f))) ∧
          ((∀ a : values U p, π a.1 = 0) → f = 0) := fun π hπ hπB => by
      obtain ⟨f, hf, hf'⟩ := exists_tendsto (X := fun j => π (x j).1) (fun j => hπ (x j))
        (isBounded_of_distributions (B := (fun a : values U p => π a.1) '' B)
          (by rintro _ ⟨a, -, rfl⟩; exact hπ a)
          fun L hL => (hπB L hL).imp fun C hC => by rintro _ ⟨a, ha, rfl⟩; exact hC a ha) ht
        fun j k => by
          obtain ⟨b, hb, e⟩ := hx j k
          refine ⟨_, ⟨b, hb, rfl⟩, ?_⟩
          have e' := congrArg (fun a : values U p => π a.1) e
          exact (map_sub π (x j).1 (x k).1).symm.trans (e'.trans (map_smul π (t j k) b.1))
      refine ⟨f, hf, hf', fun h => ?_⟩
      ext y
      exact tendsto_nhds_unique (hf' _ (eval_mem_distributions y))
        (tendsto_const_nhds.congr fun j => by rw [h (x j), map_zero]; rfl)
    obtain ⟨f, hf, hf', hf0⟩ := component
      ((LinearMap.fst ℝ smooth smooth).comp (LinearMap.snd ℝ ℝ (smooth × smooth)))
      (fun a => a.2.2.2.1) fun L h => (hL L h).imp fun C hC a ha => (hC a ha).1
    obtain ⟨g, hg, hg', hg0⟩ := component
      ((LinearMap.snd ℝ smooth smooth).comp (LinearMap.snd ℝ ℝ (smooth × smooth)))
      (fun a => a.2.2.2.2) fun L h => (hL L h).imp fun C hC a ha => (hC a ha).2
    obtain ⟨c, hc⟩ : ∃ c, Tendsto (fun j => (x j).1.1) atTop (𝓝 c) := by
      refine cauchySeq_tendsto_of_complete (cauchySeq_iff_tendsto_dist_atTop_0.2 ?_)
      refine squeeze_zero (g := fun p => |t p.1 p.2| * C) (fun _ => dist_nonneg) (fun q => ?_)
        (by simpa using ht.abs.mul_const C)
      obtain ⟨b, hb, e⟩ := hx q.1 q.2
      have e' : (x q.1).1.1 - (x q.2).1.1 = t q.1 q.2 * b.1.1 :=
        congrArg (fun a : values U p => a.1.1) e
      rw [Real.dist_eq, e', abs_mul]
      exact mul_le_mul_of_nonneg_left (hC b hb) (abs_nonneg _)
    refine ⟨⟨(c, f, g), fun hp => ⟨?_, hf0 fun a => (a.2.1 hp).2⟩,
      fun hp => hg0 fun a => a.2.2.1 hp, hf, hg⟩, trivial, ?_⟩
    · exact tendsto_nhds_unique hc (tendsto_const_nhds.congr fun j => ((x j).2.1 hp).1.symm)
    · rintro ⟨φ, rfl | ⟨L, hL, rfl⟩ | ⟨L, hL, rfl⟩⟩
      exacts [hc, hf' L hL, hg' L hL]

/-- The iterated product of elements of the ambient module. -/
def iterated : ∀ {k : ℕ}, (Fin k → Ambient) → Ambient
  | 0, _ => (1, 0, 0)
  | _ + 1, a => product (a 0) (iterated fun i => a i.succ)

theorem iteratedProduct_eq (ε : ℝ) : ∀ {k : ℕ} (a : Fin k → Ambient),
    (data ε).iteratedProduct a = iterated a
  | 0, _ => rfl
  | _ + 1, a => congrArg (product (a 0)) (iteratedProduct_eq ε fun i => a i.succ)

theorem iteratedProduct_shift_fst {k : ℕ} (x : Fin k → Line) (a : Fin k → Ambient) :
    (iterated fun j => shiftAmbient (x j) (a j)).1 =
      (iterated a).1 := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg ((a 0).1 * ·) (ih (fun j => x j.succ) fun j => a j.succ)

/-- The iterated product with `infinitesimal` applied to one factor has coefficient zero. -/
theorem iteratedProduct_update_fst {k : ℕ} (j : Fin k) (a : Fin k → Ambient) :
    (iterated (Function.update a j (infinitesimal (a j)))).1 = 0 := by
  induction k with
  | zero => exact j.elim0
  | succ k ih =>
    change (Function.update a j (infinitesimal (a j)) 0).1 *
      (iterated fun l => Function.update a j (infinitesimal (a j)) l.succ).1 = 0
    cases j using Fin.cases with
    | zero => simp [infinitesimal]
    | succ j =>
      rw [show (fun l => Function.update a j.succ (infinitesimal (a j.succ)) l.succ) =
        Function.update (fun l => a l.succ) j (infinitesimal (a j.succ)) from
          Function.update_comp_eq_of_injective a (Fin.succ_injective k) j _, ih j, mul_zero]

/-- Under a linear form that is smooth on the translates of the factors, a component of the
iterated product of translates is smooth in the translations, with the derivative in one of them
given by `infinitesimal`. -/
theorem component_smooth (π : Ambient →ₗ[ℝ] smooth) (L : smooth →ₗ[ℝ] ℝ)
    (hm : ∀ a b, π (product a b) = a.1 • π b + b.1 • π a)
    (hs : ∀ x a, π (shiftAmbient x a) = shift x (π a)) (h1 : π (1, 0, 0) = 0)
    (hD : ∀ a, π (infinitesimal a) = -slope (π a)) :
    ∀ {k : ℕ} (a : Fin k → Ambient) (D : Fin k → Set Line), (∀ j, IsOpen (D j)) →
      (∀ j, ContDiffOn ℝ ∞ (fun x => L (shift x (π (a j)))) (D j)) →
      (∀ j, ∀ x ∈ D j, HasFDerivAt (fun x => L (shift x (π (a j))))
        (L (shift x (-slope (π (a j)))) • coordinate) x) →
      ContDiffOn ℝ ∞ (fun x : Fin k → Line =>
        L (π (iterated fun j => shiftAmbient (x j) (a j)))) (univ.pi D) ∧
      ∀ (j : Fin k), ∀ x ∈ univ.pi D,
        fderiv ℝ (fun x : Fin k → Line => L (π (iterated fun j => shiftAmbient (x j) (a j)))) x
          (Pi.single j direction) =
          L (π (iterated fun l => shiftAmbient (x l)
            (Function.update a j (infinitesimal (a j)) l)))
  | 0, a, D, _, _, _ => ⟨by
      change ContDiffOn ℝ ∞ (fun _ : Fin 0 → Line => L (π (1, 0, 0))) _
      exact contDiffOn_const, fun j => j.elim0⟩
  | k + 1, a, D, ho, hc, hd => by
    obtain ⟨hG, hdG⟩ := component_smooth π L hm hs h1 hD (fun j => a j.succ) (fun j => D j.succ)
      (fun j => ho j.succ) (fun j => hc j.succ) fun j => hd j.succ
    set G := fun x : Fin k → Line =>
      L (π (iterated fun j => shiftAmbient (x j) (a j.succ))) with hGdef
    set C := (iterated fun j => a j.succ).1 with hC
    let T : (Fin (k + 1) → Line) →L[ℝ] (Fin k → Line) :=
      ContinuousLinearMap.pi fun j => ContinuousLinearMap.proj j.succ
    let P : (Fin (k + 1) → Line) →L[ℝ] Line := ContinuousLinearMap.proj 0
    have key : (fun x : Fin (k + 1) → Line =>
        L (π (iterated fun j => shiftAmbient (x j) (a j)))) =
        fun x => (a 0).1 * G (T x) + C * L (shift (P x) (π (a 0))) := by
      funext x
      change L (π (product (shiftAmbient (x 0) (a 0))
        (iterated fun j => shiftAmbient (x j.succ) (a j.succ)))) = _
      rw [hm, hs, iteratedProduct_shift_fst, map_add, map_smul, map_smul]
      rfl
    have hT : MapsTo T (univ.pi D) (univ.pi fun j => D j.succ) := fun x hx j _ => hx j.succ trivial
    have hP : MapsTo P (univ.pi D) (D 0) := fun x hx => hx 0 trivial
    rw [key]
    refine ⟨(contDiffOn_const.mul (hG.comp T.contDiff.contDiffOn hT)).add
      (contDiffOn_const.mul ((hc 0).comp P.contDiff.contDiffOn hP)), fun j x hx => ?_⟩
    have hGx : DifferentiableAt ℝ G (T x) := ContDiffAt.differentiableAt (hG.contDiffAt
      ((isOpen_set_pi finite_univ fun j _ => ho j.succ).mem_nhds (hT hx))) (by simp)
    have hd : HasFDerivAt (fun x => (a 0).1 * G (T x) + C * L (shift (P x) (π (a 0))))
        ((a 0).1 • ((fderiv ℝ G (T x)).comp T) +
          C • ((L (shift (x 0) (-slope (π (a 0)))) • coordinate).comp P)) x :=
      ((hGx.hasFDerivAt.comp x T.hasFDerivAt).const_mul _).add
        (((hd 0 (x 0) (hP hx)).comp x P.hasFDerivAt).const_mul C)
    rw [hd.fderiv]
    change (a 0).1 * fderiv ℝ G (T x) (T (Pi.single j direction)) +
      C * (L (shift (x 0) (-slope (π (a 0)))) *
        coordinate ((Pi.single j direction : Fin (k + 1) → Line) 0)) =
      L (π (product (shiftAmbient (x 0) (Function.update a j (infinitesimal (a j)) 0))
        (iterated fun l => shiftAmbient (x l.succ)
          (Function.update a j (infinitesimal (a j)) l.succ))))
    rw [hm, hs, iteratedProduct_shift_fst, map_add, map_smul, map_smul]
    cases j using Fin.cases with
    | zero =>
      have hT0 : T (Pi.single 0 direction) = 0 := funext fun l => by
        change (Pi.single 0 direction : Fin (k + 1) → Line) l.succ = 0
        exact Pi.single_eq_of_ne (Fin.succ_ne_zero l) _
      have hu : (fun l : Fin k => Function.update a 0 (infinitesimal (a 0)) l.succ) =
          fun l => a l.succ := funext fun l => Function.update_of_ne (Fin.succ_ne_zero l) _ _
      simp only [hT0, map_zero, mul_zero, zero_add, Pi.single_eq_same, Function.update_self,
        hD, hu]
      simp [infinitesimal, coordinate, direction, hC, shiftAmbient]
    | succ j =>
      have hTj : T (Pi.single j.succ direction) = Pi.single j direction := funext fun l => by
        change (Pi.single j.succ direction : Fin (k + 1) → Line) l.succ = _
        rcases eq_or_ne l j with rfl | hlj
        · simp
        · rw [Pi.single_eq_of_ne hlj, Pi.single_eq_of_ne fun e => hlj (Fin.succ_injective k e)]
      have hu : (fun l => Function.update a j.succ (infinitesimal (a j.succ)) l.succ) =
          Function.update (fun l => a l.succ) j (infinitesimal (a j.succ)) :=
        Function.update_comp_eq_of_injective a (Fin.succ_injective k) j _
      have hu' : (fun l => shiftAmbient (x l.succ)
          (Function.update a j.succ (infinitesimal (a j.succ)) l.succ)) = fun l =>
          shiftAmbient (x l.succ)
            (Function.update (fun l => a l.succ) j (infinitesimal (a j.succ)) l) :=
        funext fun l => congrArg (shiftAmbient (x l.succ)) (congrFun hu l)
      have h0 : (0 : Fin (k + 1)) ≠ j.succ := (Fin.succ_ne_zero j).symm
      rw [hTj, hdG j _ (hT hx), Pi.single_eq_of_ne h0, map_zero, mul_zero, mul_zero, add_zero,
        Function.update_of_ne h0, hu, hu', iteratedProduct_update_fst j (fun l => a l.succ)]
      simp [T, shiftAmbient]

/-- The same on the algebra, for a distribution and products defined near the given translations. -/
theorem component_smooth_interior {k : ℕ} {U : Fin k → Opens Line} {W : Opens Line}
    {L : smooth →ₗ[ℝ] ℝ} (hL : L ∈ distributions W) (π : Ambient →ₗ[ℝ] smooth)
    (hm : ∀ a b, π (product a b) = a.1 • π b + b.1 • π a)
    (hs : ∀ x a, π (shiftAmbient x a) = shift x (π a)) (h1 : π (1, 0, 0) = 0)
    (hD : ∀ a, π (infinitesimal a) = -slope (π a)) (a : Fin k → Ambient)
    (ha : ∀ j, IsSupportedIn (U j) (π (a j))) :
    ContDiffOn ℝ ∞ (fun x : Fin k → Line =>
        L (π (iterated fun j => shiftAmbient (x j) (a j)))) (interior (translationDomain U W)) ∧
      ∀ (j : Fin k), ∀ x ∈ interior (translationDomain U W),
        fderiv ℝ (fun x : Fin k → Line => L (π (iterated fun j => shiftAmbient (x j) (a j)))) x
          (Pi.single j direction) =
          L (π (iterated fun l => shiftAmbient (x l)
            (Function.update a j (infinitesimal (a j)) l))) := by
  let D : Fin k → Set Line := fun j => interior {x | translateOpens x (U j) ≤ W}
  have hDW : ∀ j, ∀ x ∈ D j, ∀ y ∈ U j, y + x ∈ W := fun j x hx y hy =>
    (interior_subset hx : translateOpens x (U j) ≤ W)
      (show y + x - x ∈ U j by rwa [add_sub_cancel_right])
  have hsub : interior (translationDomain U W) ⊆ univ.pi D := fun x hx j _ =>
    mem_interior.2 ⟨_, image_subset_iff.2 fun z hz => (interior_subset hz).1 j,
      isOpenMap_eval j _ isOpen_interior, x, hx, rfl⟩
  obtain ⟨hc, hd⟩ := component_smooth π L hm hs h1 hD a D (fun j => isOpen_interior)
    (fun j => contDiffOn_shift hL (ha j) isOpen_interior (hDW j))
    fun j x hx => hasFDerivAt_shift hL (ha j) isOpen_interior (hDW j) hx
  exact ⟨hc.mono hsub, fun j x hx => hd j x (hsub hx)⟩

/-- A map is bounded when it multiplies the coefficient by a constant and distributions of its
values are bounded by distributions. -/
theorem isScalarlyBoundedMap_probes {ε : ℝ} {U V : Opens Line} {p q : ℤ}
    {f : values U p → values V q} (c C : ℝ) (h0 : ∀ a, (f a).1.1 = c * a.1.1)
    (h : ∀ L ∈ distributions V, ∃ M ∈ distributions U, ∀ a,
      |L (f a).1.2.1| ≤ C * (|M a.1.2.1| + |M a.1.2.2|) ∧
        |L (f a).1.2.2| ≤ C * (|M a.1.2.1| + |M a.1.2.2|)) :
    IsScalarlyBoundedMap (fun φ : probes ε U p => φ.1) (fun φ : probes ε V q => φ.1) univ f := by
  intro B _ hB
  obtain ⟨⟨C₀, h₀⟩, hL⟩ := isScalarlyBounded_probes_iff.1 hB
  refine isScalarlyBounded_probes_iff.2 ⟨⟨|c| * C₀, ?_⟩, fun L hLV => ?_⟩
  · rintro _ ⟨a, ha, rfl⟩
    exact ((congrArg abs (h0 a)).trans (abs_mul _ _)).le.trans
      (mul_le_mul_of_nonneg_left (h₀ a ha) (abs_nonneg c))
  · obtain ⟨M, hM, hLM⟩ := h L hLV
    obtain ⟨C', hC'⟩ := hL M hM
    refine ⟨|C| * (C' + C'), ?_⟩
    rintro _ ⟨a, ha, rfl⟩
    have hb : C * (|M a.1.2.1| + |M a.1.2.2|) ≤ |C| * (C' + C') :=
      mul_le_mul (le_abs_self C) (add_le_add (hC' a ha).1 (hC' a ha).2) (by positivity)
        (abs_nonneg C)
    exact ⟨(hLM a).1.trans hb, (hLM a).2.trans hb⟩

theorem complex_d_apply (ε : ℝ) (U : Opens Line) {p q : ℤ} (h : p + 1 = q) (a : values U p) :
    Subtype.val (show values U q from ((data ε).algebra.obj U).d p q a) = differential ε a.1 := by
  subst h
  exact (data ε).complex_d U p a

/-- The translations act smoothly on the algebra of compactly supported functions. -/
def action (ε : ℝ) : (data ε).algebra.TranslationAction (probes ε) where
  isConvenientOn := isConvenientOn_probes ε
  isScalarlyBoundedMap_d U p q := by
    by_cases hpq : p + 1 = q
    · refine isScalarlyBoundedMap_probes 0 |ε| (fun a => ?_) fun L hL =>
        ⟨_, comp_slope_mem_distributions hL, fun a => ⟨?_, ?_⟩⟩
      · exact (congrArg Prod.fst (complex_d_apply ε U hpq a)).trans (zero_mul _).symm
      · refine (congrArg (fun z : Ambient => |L z.2.1|) (complex_d_apply ε U hpq a)).trans_le ?_
        simp only [differential, LinearMap.coe_mk, AddHom.coe_mk, map_zero, abs_zero]
        positivity
      · refine (congrArg (fun z : Ambient => |L z.2.2|) (complex_d_apply ε U hpq a)).trans_le ?_
        simp only [differential, LinearMap.coe_mk, AddHom.coe_mk, map_smul, smul_eq_mul, abs_mul]
        exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (abs_nonneg _)) (abs_nonneg ε)
    · rw [HomologicalComplex.shape _ _ _ hpq]
      exact isScalarlyBoundedMap_probes (f := fun _ => 0) 0 0 (fun a => (zero_mul _).symm)
        fun L hL => ⟨L, hL, fun a => by simp⟩
  isScalarlyBounded_mul {U V W} hU hV hd p q r hr A B hA hB := by
    obtain ⟨⟨C, hC⟩, hL⟩ := isScalarlyBounded_probes_iff.1 hA
    obtain ⟨⟨C', hC'⟩, hL'⟩ := isScalarlyBounded_probes_iff.1 hB
    refine isScalarlyBounded_probes_iff.2 ⟨⟨C * C', ?_⟩, fun L hLW => ?_⟩
    · rintro _ ⟨a, ha, b, hb, rfl⟩
      exact (abs_mul _ _).le.trans (mul_le_mul (hC a ha) (hC' b hb) (abs_nonneg _)
        ((abs_nonneg _).trans (hC a ha)))
    · obtain ⟨D, hD⟩ := hL L (distributions_anti hU hLW)
      obtain ⟨D', hD'⟩ := hL' L (distributions_anti hV hLW)
      refine ⟨C * D' + C' * D, ?_⟩
      rintro _ ⟨a, ha, b, hb, rfl⟩
      have key : ∀ f g : smooth, |L f| ≤ D → |L g| ≤ D' →
          |L ((a : values U p).1.1 • g + (b : values V q).1.1 • f)| ≤ C * D' + C' * D :=
        fun f g hf hg => by
          rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
          refine (abs_add_le _ _).trans (add_le_add ?_ ?_) <;> rw [abs_mul]
          · exact mul_le_mul (hC a ha) hg (abs_nonneg _) ((abs_nonneg _).trans (hC a ha))
          · exact mul_le_mul (hC' b hb) hf (abs_nonneg _) ((abs_nonneg _).trans (hC' b hb))
      exact ⟨key _ _ (hD a ha).1 (hD' b hb).1, key _ _ (hD a ha).2 (hD' b hb).2⟩
  isScalarlyBoundedMap_translate {x U V} h p := isScalarlyBoundedMap_probes 1 1
    (fun a => (_root_.one_mul _).symm) fun L hL => ⟨L.comp (shift x),
      comp_shift_mem_distributions hL
        (fun y hy => h ▸ (show y + x - x ∈ U by rwa [add_sub_cancel_right])), fun a => by
      rw [_root_.one_mul]
      exact ⟨le_add_of_nonneg_right (abs_nonneg _), le_add_of_nonneg_left (abs_nonneg _)⟩⟩
  isScalarlyBoundedMap_deriv _ U p := isScalarlyBoundedMap_probes 0 1 (fun a => (zero_mul _).symm)
    fun L hL => ⟨_, comp_slope_mem_distributions hL, fun a => by
      have e : ∀ f : smooth, |L (-slope f)| = |L.comp slope f| := fun f => by
        rw [map_neg, abs_neg]; rfl
      rw [_root_.one_mul]
      exact ⟨(e _).trans_le (le_add_of_nonneg_right (abs_nonneg _)),
        (e _).trans_le (le_add_of_nonneg_left (abs_nonneg _))⟩⟩
  translate h := translation ε h
  translate_zero h := by
    ext p a : 3
    refine Subtype.ext ?_
    change shiftAmbient 0 a.1 = a.1
    refine Prod.ext rfl (Prod.ext ?_ ?_) <;> ext y <;> simp [shiftAmbient, shift]
  translate_add {x y} {U V W} h h' h'' := by
    ext p a : 3
    refine Subtype.ext ?_
    change shiftAmbient y (shiftAmbient x a.1) = shiftAmbient (x + y) a.1
    refine Prod.ext rfl (Prod.ext ?_ ?_) <;> ext z <;> simp [shiftAmbient, shift] <;> abel_nf
  translate_extend h h' hU hV := by
    ext p a : 3
    rfl
  translate_mul := by
    intro x U V W U' V' W' hx hy hz hU hV hd hU' hV' hd' p q r hr a b
    refine Subtype.ext ?_
    change shiftAmbient x (product a.1 b.1) = product (shiftAmbient x a.1) (shiftAmbient x b.1)
    have key : ∀ A B : Ambient, shiftAmbient x (product A B) =
        product (shiftAmbient x A) (shiftAmbient x B) := fun A B => by
      simp [shiftAmbient, product_apply]
    exact key _ _
  translate_one {x} h := by
    refine Subtype.ext ?_
    change shiftAmbient x (1, 0, 0) = (1, 0, 0)
    simp [shiftAmbient]
  deriv _ := infinitesimalDerivation ε
  deriv_d _ U p a := by
    refine Subtype.ext ?_
    refine (congrArg infinitesimal ((data ε).complex_d U p a)).trans ?_
    refine Eq.trans ?_ ((data ε).complex_d U p _).symm
    change infinitesimal (differential ε a.1) = differential ε (infinitesimal a.1)
    simp [infinitesimal, differential]
  deriv_comm _ _ _ _ _ := rfl
  smooth {k} U W {p r} hr a φ hφ := by
    have hval : ∀ x (hx : x ∈ translationDomain U W),
        Subtype.val (show values W r from (data ε).algebra.prod _ hx.1 hx.2 hr
          fun j => (translation ε rfl).f (p j) (a j)) =
        iterated fun j => shiftAmbient (x j) ((a j).1) := fun x hx =>
      ((data ε).algebra_prod_val _ hx.1 hx.2 hr _).trans (iteratedProduct_eq ε _)
    have hval' : ∀ x (hx : x ∈ interior (translationDomain U W)) (j : Fin k),
        Subtype.val (show values W r from (data ε).algebra.prod _ (interior_subset hx).1
          (interior_subset hx).2 hr fun l => (translation ε rfl).f (p l) (Function.update a j
            ((infinitesimalDerivation ε).app (U j) (add_zero (p j)) (a j)) l)) =
        iterated fun l => shiftAmbient (x l)
          (Function.update (fun j => (a j).1) j (infinitesimal (a j).1) l) := fun x hx j => by
      refine ((data ε).algebra_prod_val _ _ _ hr _).trans
        ((iteratedProduct_eq ε _).trans (congrArg _ (funext fun l => ?_)))
      rcases eq_or_ne l j with rfl | hl
      · simp only [Function.update_self]
        exact (congrArg (shiftAmbient (x l))
          (Function.update_self (f := fun j => ((a j).1 : Ambient)) l _)).symm
      · simp only [Function.update_of_ne hl]
        exact (congrArg (shiftAmbient (x l))
          (Function.update_of_ne (f := fun j => ((a j).1 : Ambient)) hl _)).symm
    have hdir : ∀ i : Fin 1, EuclideanSpace.single i (1 : ℝ) = direction := fun i => by
      rw [Subsingleton.elim i 0]; rfl
    rcases hφ with rfl | ⟨L, hL, rfl⟩ | ⟨L, hL, rfl⟩
    · refine ⟨fun _ => (iterated fun j => (a j).1).1, fun x hx => ?_,
        contDiffOn_const, fun x hx j i => ?_⟩
      · exact (iteratedProduct_shift_fst x _).symm.trans (congrArg Prod.fst (hval x hx)).symm
      · rw [fderiv_const_apply]
        refine Eq.trans ?_ (congrArg Prod.fst (hval' x hx j)).symm
        exact ((iteratedProduct_shift_fst x _).trans
          (iteratedProduct_update_fst j fun j => ((a j).1 : Ambient))).symm
    · obtain ⟨hc, hd⟩ := component_smooth_interior hL
        ((LinearMap.fst ℝ smooth smooth).comp (LinearMap.snd ℝ ℝ (smooth × smooth)))
        (fun _ _ => rfl) (fun _ _ => rfl) rfl (fun _ => rfl) (fun j => (a j).1)
        (fun j => (a j).2.2.2.1)
      refine ⟨_, fun x hx => ?_, hc, fun x hx j i => ?_⟩
      · exact (congrArg (fun z : Ambient => L z.2.1) (hval x hx)).symm
      · rw [hdir, hd j x hx]
        exact (congrArg (fun z : Ambient => L z.2.1) (hval' x hx j)).symm
    · obtain ⟨hc, hd⟩ := component_smooth_interior hL
        ((LinearMap.snd ℝ smooth smooth).comp (LinearMap.snd ℝ ℝ (smooth × smooth)))
        (fun _ _ => rfl) (fun _ _ => rfl) rfl (fun _ => rfl) (fun j => (a j).1)
        (fun j => (a j).2.2.2.2)
      refine ⟨_, fun x hx => ?_, hc, fun x hx j i => ?_⟩
      · exact (congrArg (fun z : Ambient => L z.2.2) (hval x hx)).symm
      · rw [hdir, hd j x hx]
        exact (congrArg (fun z : Ambient => L z.2.2) (hval' x hx j)).symm

/-- Minus the function of degree `1`, put in degree `0`. -/
def homotopy : Ambient →ₗ[ℝ] Ambient where
  toFun a := (0, -a.2.2, 0)
  map_add' a b := by simp [add_comm]
  map_smul' c a := by simp

theorem homotopy_mem {U : Opens Line} {p q : ℤ} (h : p + -1 = q) {a : Ambient}
    (ha : a ∈ values U p) : homotopy a ∈ values U q :=
  ⟨fun hq => ⟨rfl, by simp [homotopy, ha.2.1 (show p ≠ 1 by omega)]⟩, fun _ => rfl,
    ha.2.2.2.neg, IsSupportedIn.zero U⟩

/-- The homotopy as a derivation of degree `-1`. -/
def homotopyDerivation : (data 1).algebra.Derivation (-1) where
  app U {p q} h := homotopy.restrict fun a ha => homotopy_mem h ha
  app_extend := by intros; rfl
  app_mul := by
    intro U V W hU hV hd p q r s hr hs a b
    refine Subtype.ext ?_
    have key : ∀ A B : Ambient, (p ≠ 0 → A.1 = 0 ∧ A.2.1 = 0) → homotopy (product A B) =
        product (homotopy A) B + ((-1) * p).negOnePow • product A (homotopy B) := by
      intro A B hA
      by_cases hp : p = 0
      · subst hp
        simp [homotopy, product_apply, add_comm]
      · obtain ⟨h, h'⟩ := hA hp
        simp [homotopy, product_apply, h, h']
    exact key _ _ a.2.1

/-- The translations of topological mechanics are trivial up to homotopy. -/
def trivialisingHomotopy : (action 1).TrivialisingHomotopy where
  η _ := homotopyDerivation
  isScalarlyBoundedMap_η _ U {p q} h := isScalarlyBoundedMap_probes 0 1
    (fun a => (zero_mul _).symm) fun L hL => ⟨L, hL, fun a => by
      change |L (-a.1.2.2)| ≤ _ ∧ |L 0| ≤ _
      rw [map_neg, abs_neg, map_zero, abs_zero, _root_.one_mul]
      exact ⟨le_add_of_nonneg_left (abs_nonneg _), by positivity⟩⟩
  η_comm _ _ U {p q r} h h' a := Subtype.ext (by
    change homotopy (homotopy a.1) = -homotopy (homotopy a.1)
    simp [homotopy])
  η_d _ U {p q r} h h' a := by
    obtain rfl : q = p - 1 := by omega
    obtain rfl : r = p + 1 := by omega
    refine Subtype.ext ?_
    have e₁ : Subtype.val (show values U p from ((data 1).algebra.obj U).d (p - 1) p
        (homotopyDerivation.app U h a)) = differential 1 (homotopy a.1) := by
      have := (data 1).complex_d U (p - 1) (homotopyDerivation.app U h a)
      generalize hs : p - 1 + 1 = s at this
      obtain rfl : s = p := by omega
      exact this
    change Subtype.val (show values U p from ((data 1).algebra.obj U).d (p - 1) p
        (homotopyDerivation.app U h a)) + homotopy (Subtype.val (show values U (p + 1) from
          ((data 1).algebra.obj U).d p (p + 1) a)) = infinitesimal a.1
    have key : ∀ A : Ambient, differential 1 (homotopy A) + homotopy (differential 1 A) =
        infinitesimal A := fun A => by
      simp [differential, homotopy, infinitesimal]
    have e₂ : Subtype.val (show values U (p + 1) from
        ((data 1).algebra.obj U).d p (p + 1) a) = differential 1 a.1 :=
      (data 1).complex_d U p a
    exact (congrArg₂ (· + ·) e₁ (congrArg homotopy e₂)).trans (key _)

/-- The homotopy of topological mechanics also commutes with the infinitesimal translation and
with the translations: structures with these further laws are special cases of the notion. -/
theorem trivialisingHomotopy_commutes (i j : Fin 1) {x : Line} {U V : Opens Line}
    (h : translateOpens x U = V) {p q : ℤ} (hq : p + -1 = q)
    (a : ((data 1).algebra.obj U).X p) :
    let τ := action 1
    let η := trivialisingHomotopy.η j
    (τ.deriv i).app U (add_zero q) (η.app U hq a) =
        η.app U hq ((τ.deriv i).app U (add_zero p) a) ∧
      (τ.translate h).f q (η.app U hq a) = η.app V hq ((τ.translate h).f p a) := by
  let a' : values U p := a
  refine ⟨Subtype.ext ?_, Subtype.ext ?_⟩
  · change infinitesimal (homotopy a'.1) = homotopy (infinitesimal a'.1)
    simp [homotopy, infinitesimal]
  · change shiftAmbient x (homotopy a'.1) = homotopy (shiftAmbient x a'.1)
    simp [homotopy, shiftAmbient]

/-- A closed element has an exact infinitesimal translation when the translations are trivial up
to homotopy: translations act trivially on cohomology. -/
theorem deriv_exact_of_closed {n : ℕ} {R : Type} [CommRing R] [Algebra ℝ R]
    {F : PrefactorizationAlgebra.{0} R (EuclideanSpace ℝ (Fin n))}
    {P : ∀ (U : Opens (EuclideanSpace ℝ (Fin n))) (p : ℤ), Set ((F.obj U).X p → ℝ)}
    {τ : F.TranslationAction P} (H : τ.TrivialisingHomotopy) (i : Fin n)
    (U : Opens (EuclideanSpace ℝ (Fin n))) (p : ℤ) (a : (F.obj U).X p)
    (ha : (F.obj U).d p (p + 1) a = 0) :
    ∃ b : (F.obj U).X (p + -1), (F.obj U).d (p + -1) p b = (τ.deriv i).app U (add_zero p) a := by
  refine ⟨(H.η i).app U rfl a, ?_⟩
  have := H.η_d i U (q := p + -1) (r := p + 1) rfl (by omega) a
  rwa [ha, map_zero, add_zero] at this

/-- **In a topological theory translations act trivially on cohomology**: in the value of the whole
space a closed element and its translates differ by a boundary. -/
theorem exists_d_eq_translate_sub {n : ℕ} {R : Type} [CommRing R] [Algebra ℝ R]
    {F : PrefactorizationAlgebra.{0} R (EuclideanSpace ℝ (Fin n))}
    {P : ∀ (U : Opens (EuclideanSpace ℝ (Fin n))) (p : ℤ), Set ((F.obj U).X p → ℝ)}
    {τ : F.TranslationAction P} (H : τ.TrivialisingHomotopy) (x : EuclideanSpace ℝ (Fin n))
    (U : Opens (EuclideanSpace ℝ (Fin n))) {p q r : ℤ} (hq : p + -1 = q) (hr : r + -1 = p)
    (a : (F.obj U).X p) (ha : (F.obj U).d p r a = 0) :
    ∃ b, (F.obj ⊤).d q p b = (F.extend le_top).f p ((τ.translate (x := x) (U := U) rfl).f p a) -
      (F.extend le_top).f p a :=
  Checks.TranslationAction.exists_d_eq_spread_sub τ H hq hr a ha x

/-- The homotopies commute with the infinitesimal translations up to antisymmetry in the two
directions: `[∂ᵢ, ηⱼ] + [∂ⱼ, ηᵢ] = 0`. -/
theorem deriv_η_symm {n : ℕ} {R : Type} [CommRing R] [Algebra ℝ R]
    {F : PrefactorizationAlgebra.{0} R (EuclideanSpace ℝ (Fin n))}
    {P : ∀ (U : Opens (EuclideanSpace ℝ (Fin n))) (p : ℤ), Set ((F.obj U).X p → ℝ)}
    {τ : F.TranslationAction P} (H : τ.TrivialisingHomotopy) (i j : Fin n)
    (U : Opens (EuclideanSpace ℝ (Fin n))) {p q : ℤ} (h : p + -1 = q) (a : (F.obj U).X p) :
    (τ.deriv i).app U (add_zero q) ((H.η j).app U h a) +
        (τ.deriv j).app U (add_zero q) ((H.η i).app U h a) =
      (H.η j).app U h ((τ.deriv i).app U (add_zero p) a) +
        (H.η i).app U h ((τ.deriv j).app U (add_zero p) a) := by
  subst h
  have hs : p + -1 + -1 = p + -1 + -1 := rfl
  have hu : p + 1 + -1 = p := by omega
  have hp : p + -1 + -1 + -1 = p + -1 + -1 + -1 := rfl
  rw [← H.η_d i U hs (r := p) rfl ((H.η j).app U rfl a),
    ← H.η_d j U hs (r := p) rfl ((H.η i).app U rfl a),
    ← H.η_d i U rfl (r := p + 1) hu a, ← H.η_d j U rfl (r := p + 1) hu a,
    H.η_comm i j U rfl hs a]
  simp only [map_add, map_neg]
  rw [H.η_comm j i U hu rfl ((F.obj U).d p (p + 1) a)]
  abel

/-- For one direction a trivialising homotopy commutes with the infinitesimal translation, as in
de Rham translation invariance. -/
theorem deriv_η_self {n : ℕ} {F : PrefactorizationAlgebra.{0} ℝ (EuclideanSpace ℝ (Fin n))}
    {P : ∀ (U : Opens (EuclideanSpace ℝ (Fin n))) (p : ℤ), Set ((F.obj U).X p → ℝ)}
    {τ : F.TranslationAction P} (H : τ.TrivialisingHomotopy) (i : Fin n)
    (U : Opens (EuclideanSpace ℝ (Fin n))) {p q : ℤ} (h : p + -1 = q) (a : (F.obj U).X p) :
    (τ.deriv i).app U (add_zero q) ((H.η i).app U h a) =
      (H.η i).app U h ((τ.deriv i).app U (add_zero p) a) := by
  have e := deriv_η_symm H i i U h a
  rw [← two_smul ℝ, ← two_smul ℝ] at e
  exact smul_right_injective _ (two_ne_zero' ℝ) e

/-- The bounded derivation `η` of degree `-1` and the infinitesimal translation are an action of the
de Rham Lie algebra of `ℝ`: `η² = 0`, `[d, η] = ∂` and `[∂, η] = 0`. -/
def IsDeRhamAction {F : PrefactorizationAlgebra.{0} ℝ Line}
    {P : ∀ (U : Opens Line) (p : ℤ), Set ((F.obj U).X p → ℝ)} (τ : F.TranslationAction P)
    (η : F.Derivation (-1)) : Prop :=
  (∀ (U : Opens Line) (p q : ℤ) (h : p + -1 = q), IsScalarlyBoundedMap (fun φ : P U p => φ.1)
    (fun φ : P U q => φ.1) univ (η.app U h)) ∧
  (∀ (U : Opens Line) (p q r : ℤ) (h : p + -1 = q) (h' : q + -1 = r) (a : (F.obj U).X p),
    η.app U h' (η.app U h a) = 0) ∧
  (∀ (U : Opens Line) (p q r : ℤ) (h : p + -1 = q) (h' : r + -1 = p) (a : (F.obj U).X p),
    (F.obj U).d q p (η.app U h a) + η.app U h' ((F.obj U).d p r a) =
      (τ.deriv 0).app U (add_zero p) a) ∧
  ∀ (U : Opens Line) (p q : ℤ) (h : p + -1 = q) (a : (F.obj U).X p),
    (τ.deriv 0).app U (add_zero q) (η.app U h a) = η.app U h ((τ.deriv 0).app U (add_zero p) a)

/-- On the line trivialising homotopies are the actions of the de Rham Lie algebra of `ℝ`. -/
theorem nonempty_trivialisingHomotopy_line_iff {F : PrefactorizationAlgebra.{0} ℝ Line}
    {P : ∀ (U : Opens Line) (p : ℤ), Set ((F.obj U).X p → ℝ)} (τ : F.TranslationAction P) :
    Nonempty τ.TrivialisingHomotopy ↔ ∃ η : F.Derivation (-1), IsDeRhamAction τ η := by
  refine ⟨fun ⟨H⟩ => ⟨H.η 0, fun U p q h => H.isScalarlyBoundedMap_η 0 U h,
    fun U p q r h h' a => ?_, fun U p q r h h' a => H.η_d 0 U h h' a,
    fun U p q h a => deriv_η_self H 0 U h a⟩,
    fun ⟨η, hb, h₀, h₁, _⟩ => ⟨fun _ => η, fun _ U p q h => hb U p q h, ?_, ?_⟩⟩
  · have h₂ := H.η_comm 0 0 U h h' a
    rw [eq_neg_iff_add_eq_zero, ← two_smul ℝ] at h₂
    exact (smul_eq_zero.1 h₂).resolve_left two_ne_zero
  · intro i j U p q r h h' a
    rw [h₀ U p q r h h' a, neg_zero]
  · intro i U p q r h h' a
    rw [Subsingleton.elim i 0]
    exact h₁ U p q r h h' a

/-- A derivation kills the product of the empty family. -/
theorem derivation_app_one {n : ℕ} {R : Type} [CommRing R]
    {F : PrefactorizationAlgebra.{0} R (EuclideanSpace ℝ (Fin n))} {k : ℤ} (D : F.Derivation k) :
    D.app ⊥ rfl F.one = 0 :=
  D.app_one

/-- The scalars of degree `p`. -/
def scalarsOf (R : Type) [CommRing R] (p : ℤ) : Submodule R R :=
  ⨅ _ : p ≠ 0, ⊥

theorem mem_scalarsOf {R : Type} [CommRing R] {p : ℤ} {a : R} :
    a ∈ scalarsOf R p ↔ (p ≠ 0 → a = 0) := by
  simp [scalarsOf, Submodule.mem_iInf]

theorem mul_mem_scalarsOf {R : Type} [CommRing R] {p q r : ℤ} (h : p + q = r) {a b : R}
    (ha : a ∈ scalarsOf R p) (hb : b ∈ scalarsOf R q) : a * b ∈ scalarsOf R r := by
  refine mem_scalarsOf.2 fun hr => ?_
  by_cases hp : p = 0
  · rw [mem_scalarsOf.1 hb (by omega), mul_zero]
  · rw [mem_scalarsOf.1 ha hp, zero_mul]

theorem mul_eq_negOnePow_smul {R : Type} [CommRing R] {p : ℤ} {a : R} (ha : a ∈ scalarsOf R p)
    (q : ℤ) (b : R) : a * b = (p * q).negOnePow • (b * a) := by
  by_cases hp : p = 0
  · rw [hp, zero_mul, Int.negOnePow_zero, one_smul, _root_.mul_comm]
  · rw [mem_scalarsOf.1 ha hp, zero_mul, mul_zero, smul_zero]

/-- The algebra of the scalars on a point. -/
def scalars (R : Type) [CommRing R] :
    PrefactorizationAlgebra.{0} R (EuclideanSpace ℝ (Fin 0)) where
  obj _ := { X := fun p => ModuleCat.of R (scalarsOf R p), d := fun _ _ => 0 }
  extend _ := 𝟙 _
  extend_refl _ := rfl
  extend_trans _ _ := Category.comp_id _
  mul _ _ _ _ _ _ hr := LinearMap.mk₂ R (fun a b => ⟨a.1 * b.1, mul_mem_scalarsOf hr a.2 b.2⟩)
    (fun _ _ _ => Subtype.ext (add_mul _ _ _)) (fun _ _ _ => Subtype.ext (_root_.mul_assoc _ _ _))
    (fun _ _ _ => Subtype.ext (mul_add _ _ _)) (fun _ _ _ => Subtype.ext (mul_left_comm _ _ _))
  one := ⟨1, mem_scalarsOf.2 fun h => (h rfl).elim⟩
  d_mul := by intros; simp; rfl
  extend_mul := by intros; rfl
  mul_extend := by intros; rfl
  mul_comm _ _ _ _ q _ _ a b := Subtype.ext (mul_eq_negOnePow_smul a.2 q b.1)
  mul_assoc := by
    intro U V W S S' T _ _ _ _ _ _ _ _ _ _ _ _ p q r pq qr t _ _ _ a b c
    exact Subtype.ext (_root_.mul_assoc _ _ _)
  one_mul _ _ _ := Subtype.ext (_root_.one_mul _)

/-- **Derivations are linear**: the algebra of the scalars has the zero derivation only. -/
theorem subsingleton_derivation_scalars (R : Type) [CommRing R] :
    Subsingleton ((scalars R).Derivation 0) := by
  have key (D : (scalars R).Derivation 0) (U : Opens (EuclideanSpace ℝ (Fin 0))) {p q : ℤ}
      (h : p + 0 = q) (a : scalarsOf R p) : D.app U h a = 0 := by
    by_cases hp : p = 0
    · subst hp h
      have h1 : D.app U rfl (scalars R).one = 0 :=
        (D.app_extend bot_le rfl (scalars R).one).trans D.app_one
      rw [show a = a.1 • (⟨1, mem_scalarsOf.2 fun h => (h rfl).elim⟩ : scalarsOf R 0) from
        Subtype.ext (mul_one a.1).symm]
      exact (map_smul (D.app U rfl) a.1 (scalars R).one).trans
        ((congrArg (a.1 • ·) h1).trans (smul_zero _))
    · rw [show a = 0 from Subtype.ext (mem_scalarsOf.1 a.2 hp)]
      exact map_zero _
  refine ⟨fun D D' => ?_⟩
  have h : @D.app = @D'.app := by
    funext U p q h
    exact LinearMap.ext fun a => (key D U h a).trans (key D' U h a).symm
  cases D
  cases D'
  congr

/-- The differential is a derivation of degree one; this fixes the sign in the Leibniz rule. -/
theorem exists_derivation_eq_d {n : ℕ} {R : Type} [CommRing R]
    (F : PrefactorizationAlgebra.{0} R (EuclideanSpace ℝ (Fin n))) :
    ∃ D : F.Derivation 1, ∀ (U : Opens (EuclideanSpace ℝ (Fin n))) (p : ℤ) (a : (F.obj U).X p),
      D.app U rfl a = (F.obj U).d p (p + 1) a := by
  refine ⟨{ app := fun U {p q} _ => ((F.obj U).d p q).hom
            app_extend := fun {U V} hUV {p q} _ a => ?_
            app_mul := fun {U V W} hU hV hd {p q r s} hr hs a b => ?_ },
    fun _ _ _ => rfl⟩
  · exact ConcreteCategory.congr_hom ((F.extend hUV).comm p q) a
  · subst hs
    rw [_root_.one_mul]
    exact F.d_mul hU hV hd hr a b

/-- Multiplication by the degree is a derivation of degree zero; so the sign in the Leibniz rule
depends on the degree of the derivation. -/
theorem exists_derivation_eq_degree {n : ℕ} {R : Type} [CommRing R]
    (F : PrefactorizationAlgebra.{0} R (EuclideanSpace ℝ (Fin n))) :
    ∃ D : F.Derivation 0, ∀ (U : Opens (EuclideanSpace ℝ (Fin n))) (p : ℤ) (a : (F.obj U).X p),
      D.app U (add_zero p) a = p • a := by
  let c (U : Opens (EuclideanSpace ℝ (Fin n))) {p q : ℤ} (h : p + 0 = q) :
      (F.obj U).X p →ₗ[R] (F.obj U).X q :=
    p • ((F.obj U).XIsoOfEq ((add_zero p).symm.trans h)).hom.hom
  have hc (U : Opens (EuclideanSpace ℝ (Fin n))) (p : ℤ) (a : (F.obj U).X p) :
      c U (add_zero p) a = p • a := by simp [c]
  refine ⟨{ app := c
            app_extend := fun {U V} hUV {p q} h a => ?_
            app_mul := fun {U V W} hU hV hd {p q r s} hr hs a b => ?_ }, hc⟩
  · obtain rfl : p = q := by omega
    rw [hc, hc, map_zsmul]
  · obtain rfl : r = s := by omega
    have key : ∀ {p' q' : ℤ} (hp : p + 0 = p') (hq : q + 0 = q') (h₁ : p' + q = r)
        (h₂ : p + q' = r), c W hs (F.mul hU hV hd hr a b) =
          F.mul hU hV hd h₁ (c U hp a) b + F.mul hU hV hd h₂ a (c V hq b) := by
      intro p' q' hp hq h₁ h₂
      obtain rfl : p = p' := by omega
      obtain rfl : q = q' := by omega
      rw [hc, hc, hc, map_zsmul, map_zsmul, LinearMap.smul_apply, ← add_smul, hr]
    rw [zero_mul, Int.negOnePow_zero, one_smul]
    exact key rfl rfl _ _

/-- Translating there and back is the identity. -/
theorem translate_neg {n : ℕ} {R : Type} [CommRing R] [Algebra ℝ R]
    {F : PrefactorizationAlgebra.{0} R (EuclideanSpace ℝ (Fin n))}
    {P : ∀ (U : Opens (EuclideanSpace ℝ (Fin n))) (p : ℤ), Set ((F.obj U).X p → ℝ)}
    (τ : F.TranslationAction P) {x : EuclideanSpace ℝ (Fin n)}
    {U V : Opens (EuclideanSpace ℝ (Fin n))} (h : translateOpens x U = V)
    (h' : translateOpens (-x) V = U) : τ.translate h ≫ τ.translate h' = 𝟙 (F.obj U) := by
  have h0 : translateOpens (0 : EuclideanSpace ℝ (Fin n)) U = U := by
    ext y; simp [translateOpens]
  have key : ∀ (z : EuclideanSpace ℝ (Fin n)) (hz : translateOpens z U = U), z = 0 →
      τ.translate hz = 𝟙 (F.obj U) := by
    rintro z hz rfl
    exact τ.translate_zero hz
  have h'' : translateOpens (x + -x) U = U := by rw [add_neg_cancel]; exact h0
  rw [τ.translate_add h h' h'']
  exact key _ h'' (add_neg_cancel x)

open scoped IsMulCommutative in
/-- **Constant coefficient differential operators** act on every value by chain maps, the variables
as the infinitesimal translations. -/
theorem exists_differentialOperators {n : ℕ} {R : Type} [CommRing R] [Algebra ℝ R]
    {F : PrefactorizationAlgebra.{0} R (EuclideanSpace ℝ (Fin n))}
    {P : ∀ (U : Opens (EuclideanSpace ℝ (Fin n))) (p : ℤ), Set ((F.obj U).X p → ℝ)}
    (τ : F.TranslationAction P) (U : Opens (EuclideanSpace ℝ (Fin n))) :
    ∃ D : MvPolynomial (Fin n) ℤ →+* End (F.obj U), ∀ i p a,
      (End.asHom (D (MvPolynomial.X i))).f p a = (τ.deriv i).app U (add_zero p) a := by
  let D : Fin n → End (F.obj U) := fun i =>
    End.of { f := fun p => ModuleCat.ofHom ((τ.deriv i).app U (add_zero p))
             comm' := fun p q hpq => by
              obtain rfl : p + 1 = q := hpq
              ext a
              exact (τ.deriv_d i U p a).symm }
  have hD : ∀ x ∈ Set.range D, ∀ y ∈ Set.range D, x * y = y * x := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    exact HomologicalComplex.hom_ext _ _ fun p => ModuleCat.hom_ext (LinearMap.ext fun a =>
      τ.deriv_comm i j U p a)
  have := Algebra.isMulCommutative_adjoin ℤ hD
  refine ⟨(Algebra.adjoin ℤ (Set.range D)).val.toRingHom.comp (MvPolynomial.eval₂Hom
    (Int.castRingHom _) fun i => ⟨D i, Algebra.subset_adjoin ⟨i, rfl⟩⟩), fun i p a => ?_⟩
  simp [D]

/-- On a point there is nothing to translate: a prefactorization algebra in convenient vector spaces
and bounded maps has exactly one translation action there. -/
theorem nonempty_unique_point (F : PrefactorizationAlgebra.{0} ℝ (EuclideanSpace ℝ (Fin 0)))
    (P : ∀ (U : Opens (EuclideanSpace ℝ (Fin 0))) (p : ℤ), Set ((F.obj U).X p → ℝ))
    (hP : ∀ U p, IsConvenientOn (fun φ : P U p => φ.1) univ)
    (hd : ∀ U p q, IsScalarlyBoundedMap (fun φ : P U p => φ.1) (fun φ : P U q => φ.1) univ
      ((F.obj U).d p q))
    (hm : ∀ {U V W : Opens (EuclideanSpace ℝ (Fin 0))} (hU : U ≤ W) (hV : V ≤ W)
      (hd : Disjoint U V) {p q r : ℤ} (hr : p + q = r) A B,
      IsScalarlyBounded (fun φ : P U p => φ.1) A → IsScalarlyBounded (fun φ : P V q => φ.1) B →
        IsScalarlyBounded (fun φ : P W r => φ.1)
          (image2 (fun a b => F.mul hU hV hd hr a b) A B)) :
    Nonempty (Unique (F.TranslationAction P)) := by
  refine Checks.TranslationAction.nonempty_unique_translationAction F P (fun U p => ?_) hd hm
  convert hP U p

/-- The translate of a ball is the ball about the translated centre. -/
theorem translateOpens_ball {n : ℕ} (x c : EuclideanSpace ℝ (Fin n)) (r : ℝ) :
    (translateOpens x ⟨Metric.ball c r, Metric.isOpen_ball⟩ : Set (EuclideanSpace ℝ (Fin n))) =
      Metric.ball (c + x) r := by
  ext y
  change dist (y - x) c < r ↔ dist y (c + x) < r
  rw [dist_eq_norm, dist_eq_norm, show y - x - c = y - (c + x) by abel]

/-- A single open can be translated anywhere inside the whole space. -/
theorem translationDomain_top {n : ℕ} (U : Fin 1 → Opens (EuclideanSpace ℝ (Fin n))) :
    translationDomain U ⊤ = univ :=
  eq_univ_of_forall fun _ =>
    ⟨fun _ => le_top, fun i j hij => absurd (Subsingleton.elim i j) hij⟩

/-- Two balls are translated independently, as long as the translates stay disjoint. -/
theorem mem_translationDomain_balls {n : ℕ} (c₁ c₂ : EuclideanSpace ℝ (Fin n)) {r₁ r₂ : ℝ}
    (h₁ : 0 < r₁) (h₂ : 0 < r₂) (x : Fin 2 → EuclideanSpace ℝ (Fin n)) :
    x ∈ translationDomain ![⟨Metric.ball c₁ r₁, Metric.isOpen_ball⟩,
        ⟨Metric.ball c₂ r₂, Metric.isOpen_ball⟩] ⊤ ↔
      r₁ + r₂ ≤ dist (c₁ + x 0) (c₂ + x 1) := by
  rw [← disjoint_ball_ball_iff h₁ h₂, ← translateOpens_ball, ← translateOpens_ball,
    TopologicalSpace.Opens.coe_disjoint]
  refine ⟨fun h => h.2 (zero_ne_one' (Fin 2)), fun h => ⟨fun _ => le_top, fun i j hij => ?_⟩⟩
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | exact h | exact h.symm

/-- **Elements on disjoint balls are moved independently**: the product of their translates is
defined as long as the moved balls are disjoint, and where they do not touch it is a smooth
function of all the vectors. -/
theorem exists_contDiffOn_balls {n k : ℕ} (c : Fin k → EuclideanSpace ℝ (Fin n)) {s : Fin k → ℝ}
    (hs : ∀ j, 0 < s j) :
    (∀ x : Fin k → EuclideanSpace ℝ (Fin n),
      x ∈ translationDomain (fun j => ⟨Metric.ball (c j) (s j), Metric.isOpen_ball⟩) ⊤ ↔
        Pairwise fun i j => s i + s j ≤ dist (c i + x i) (c j + x j)) ∧
    ∀ {F : PrefactorizationAlgebra.{0} ℝ (EuclideanSpace ℝ (Fin n))}
      {P : ∀ (U : Opens (EuclideanSpace ℝ (Fin n))) (p : ℤ), Set ((F.obj U).X p → ℝ)}
      (τ : F.TranslationAction P) {p : Fin k → ℤ} {r : ℤ} (hr : ∑ j, p j = r)
      (a : ∀ j, (F.obj ⟨Metric.ball (c j) (s j), Metric.isOpen_ball⟩).X (p j)), ∀ φ ∈ P ⊤ r,
      ∃ g : (Fin k → EuclideanSpace ℝ (Fin n)) → ℝ,
        ContDiffOn ℝ ∞ g {x | Pairwise fun i j => s i + s j < dist (c i + x i) (c j + x j)} ∧
        ∀ x hx hd, g x = φ (F.prod (fun j => translateOpens (x j) _) hx hd hr fun j =>
          (τ.translate rfl).f (p j) (a j)) := by
  have key (x : Fin k → EuclideanSpace ℝ (Fin n)) :
      x ∈ translationDomain (fun j => ⟨Metric.ball (c j) (s j), Metric.isOpen_ball⟩) ⊤ ↔
        Pairwise fun i j => s i + s j ≤ dist (c i + x i) (c j + x j) := by
    refine (and_iff_right fun _ => le_top).trans (forall₃_congr fun i j _ => ?_)
    beta_reduce
    rw [← disjoint_ball_ball_iff (hs i) (hs j), ← translateOpens_ball, ← translateOpens_ball]
    exact TopologicalSpace.Opens.coe_disjoint.symm
  refine ⟨key, fun τ p r hr a φ hφ => ?_⟩
  obtain ⟨g, hg, hg', -⟩ := τ.smooth _ ⊤ hr a φ hφ
  refine ⟨g, hg'.mono (interior_maximal (fun x hx => (key x).2 fun i j hij => (hx hij).le) ?_),
    fun x hx hd => hg x ⟨hx, hd⟩⟩
  simp only [Pairwise, Set.ofPred_forall]
  refine isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
    isOpen_iInter_of_finite fun _ => isOpen_lt continuous_const (by fun_prop)

/-- The infinitesimal translations are determined by the translations: after extension to the
whole space the product with `deriv` applied is the derivative of the translates. -/
theorem prod_deriv_unique {n : ℕ}
    {F : PrefactorizationAlgebra.{0} ℝ (EuclideanSpace ℝ (Fin n))}
    {P : ∀ (U : Opens (EuclideanSpace ℝ (Fin n))) (p : ℤ), Set ((F.obj U).X p → ℝ)}
    (τ σ : F.TranslationAction P)
    (h : ∀ {x} {U V : Opens (EuclideanSpace ℝ (Fin n))} (e : translateOpens x U = V),
      τ.translate e = σ.translate e)
    (U : Fin 1 → Opens (EuclideanSpace ℝ (Fin n))) {p : Fin 1 → ℤ} {r : ℤ}
    (hr : ∑ j, p j = r) (a : ∀ j, (F.obj (U j)).X (p j)) (i : Fin n)
    (x : Fin 1 → EuclideanSpace ℝ (Fin n)) (hx : x ∈ translationDomain U ⊤) :
    let value := fun ξ : F.TranslationAction P => F.prod _ hx.1 hx.2 hr fun l =>
      (τ.translate rfl).f (p l)
        (Function.update a 0 ((ξ.deriv i).app (U 0) (add_zero (p 0)) (a 0)) l)
    value τ = value σ := by
  refine τ.separating _ _ _ _ fun φ hφ => ?_
  obtain ⟨g, hg, -, hg'⟩ := τ.smooth U ⊤ hr a φ hφ
  obtain ⟨g₂, hg₂, -, hg₂'⟩ := σ.smooth U ⊤ hr a φ hφ
  have hi : x ∈ interior (translationDomain U ⊤) := by
    rw [translationDomain_top, interior_univ]; trivial
  have hgg : g = g₂ := funext fun y => by
    have hy : y ∈ translationDomain U ⊤ := by rw [translationDomain_top]; trivial
    rw [hg y hy, hg₂ y hy]
    simp only [h]
  have e₁ := hg' x hi 0 i
  have e₂ := hg₂' x hi 0 i
  simp only [← h] at e₂
  rw [← e₁, ← e₂, hgg]

/-- The infinitesimal translation is the derivative of the translations: in the value of the whole
space the translates of an element by multiples of a basis vector have it for derivative. -/
theorem hasDerivAt_translate {n : ℕ} {R : Type} [CommRing R] [Algebra ℝ R]
    {F : PrefactorizationAlgebra.{0} R (EuclideanSpace ℝ (Fin n))}
    {P : ∀ (U : Opens (EuclideanSpace ℝ (Fin n))) (p : ℤ), Set ((F.obj U).X p → ℝ)}
    (τ : F.TranslationAction P) (U : Opens (EuclideanSpace ℝ (Fin n))) (p : ℤ)
    (a : (F.obj U).X p) (i : Fin n) (φ : (F.obj ⊤).X p → ℝ) (hφ : φ ∈ P ⊤ p) :
    HasDerivAt (fun t : ℝ => φ ((F.extend le_top).f p
        ((τ.translate (x := t • EuclideanSpace.single i 1) (U := U) rfl).f p a)))
      (φ ((F.extend le_top).f p ((τ.deriv i).app U (add_zero p) a))) 0 := by
  obtain ⟨g, hg, hg₁, hg₂⟩ := τ.smooth (k := 1) (fun _ => U) ⊤ (p := fun _ => p) (r := p)
    (by simp) (fun _ => a) φ hφ
  rw [translationDomain_top, interior_univ, contDiffOn_univ] at hg₁
  let G : EuclideanSpace ℝ (Fin n) → ℝ := fun x =>
    φ ((F.extend le_top).f p ((τ.translate (x := x) (U := U) rfl).f p a))
  have hval : ∀ x : Fin 1 → EuclideanSpace ℝ (Fin n), g x = G (x 0) := fun x => by
    rw [hg x (by rw [translationDomain_top]; trivial), Sanity.prod_single]
  let v : Fin 1 → EuclideanSpace ℝ (Fin n) := Pi.single 0 (EuclideanSpace.single i 1)
  have hv : HasDerivAt (fun t : ℝ => t • v) v 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const v
  have h := (hg₁.differentiable (by simp) ((0 : ℝ) • v)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hv
  rw [hg₂ _ (by rw [translationDomain_top, interior_univ]; trivial) 0 i, Sanity.prod_single] at h
  have key : ∀ {x : EuclideanSpace ℝ (Fin n)} {V : Opens (EuclideanSpace ℝ (Fin n))}
      (e : translateOpens x U = V) (b : (F.obj U).X p), x = 0 →
      (F.extend (le_top : V ≤ ⊤)).f p ((τ.translate e).f p b) = (F.extend le_top).f p b := by
    rintro x V e b rfl
    obtain rfl : V = U := e.symm.trans (by ext y; simp [translateOpens])
    rw [τ.translate_zero e]
    rfl
  have hcomp : (g ∘ fun t : ℝ => t • v) = fun t : ℝ => G (t • EuclideanSpace.single i 1) :=
    funext fun t => (hval _).trans (congrArg G (by simp [v]))
  rw [hcomp, key rfl _ (by simp)] at h
  simpa [Function.update_self] using h

/-- Where the value of an open embeds in that of the whole space, as for observables, its
infinitesimal translations are determined by the translations. -/
theorem deriv_unique {n : ℕ} {R : Type} [CommRing R] [Algebra ℝ R]
    {F : PrefactorizationAlgebra.{0} R (EuclideanSpace ℝ (Fin n))}
    {P : ∀ (U : Opens (EuclideanSpace ℝ (Fin n))) (p : ℤ), Set ((F.obj U).X p → ℝ)}
    (τ σ : F.TranslationAction P)
    (h : ∀ {x} {U V : Opens (EuclideanSpace ℝ (Fin n))} (e : translateOpens x U = V),
      τ.translate e = σ.translate e)
    (U : Opens (EuclideanSpace ℝ (Fin n))) (p : ℤ)
    (inj : Function.Injective ((F.extend (le_top : U ≤ ⊤)).f p)) (i : Fin n)
    (a : (F.obj U).X p) :
    (τ.deriv i).app U (add_zero p) a = (σ.deriv i).app U (add_zero p) a := by
  refine inj (τ.separating _ _ _ _ fun φ hφ => ?_)
  have h₁ := hasDerivAt_translate τ U p a i φ hφ
  simp only [h] at h₁
  exact h₁.unique (hasDerivAt_translate σ U p a i φ hφ)

/-- A ball as an open subset. -/
def ball (c : Line) (r : ℝ) : Opens Line := ⟨Metric.ball c r, Metric.isOpen_ball⟩

/-- A bump function equal to `1` near the origin, with support in a ball. -/
def bump : ContDiffBump (0 : Line) := ⟨1, 2, one_pos, one_lt_two⟩

/-- The bump as a smooth function. -/
def bumpFunction : smooth := ⟨bump, bump.contDiff⟩

theorem bumpFunction_mem (r : ℝ) (hr : 2 < r) :
    (((0 : ℝ), bumpFunction, (0 : smooth)) : Ambient) ∈ values (ball 0 r) 0 := by
  refine ⟨fun h => absurd rfl h, fun _ => rfl, ⟨bump.hasCompactSupport, ?_⟩,
    IsSupportedIn.zero _⟩
  rw [bumpFunction, bump.tsupport_eq]
  exact Metric.closedBall_subset_ball hr

/-- The infinitesimal translation is minus the derivative: it is not zero on the bump. -/
theorem exists_deriv_ne_zero :
    ∃ y : Line, ((infinitesimal ((0 : ℝ), bumpFunction, (0 : smooth))).2.1 : Line → ℝ) y ≠ 0 := by
  by_contra h
  have hd : ∀ y, fderiv ℝ (bumpFunction : Line → ℝ) y direction = 0 := fun y => by
    by_contra hy
    exact h ⟨y, by simpa [infinitesimal, CompactFunctions.slope] using hy⟩
  have hf : ∀ y, fderiv ℝ (bumpFunction : Line → ℝ) y = 0 := fun y => by
    refine ContinuousLinearMap.ext fun v => ?_
    have hv : v = v 0 • direction := by
      ext i
      simp [Subsingleton.elim i 0, direction]
    rw [hv, map_smul, hd]
    simp
  have h3 := is_const_of_fderiv_eq_zero (differentiable_coe bumpFunction) hf
    (0 : Line) ((3 : ℝ) • direction)
  have h1 : (bumpFunction : Line → ℝ) 0 = 1 :=
    bump.one_of_mem_closedBall (Metric.mem_closedBall_self bump.rIn_pos.le)
  have h0 : (bumpFunction : Line → ℝ) ((3 : ℝ) • direction) = 0 :=
    bump.zero_of_le_dist (by simp [bump, direction, norm_smul]; norm_num)
  rw [h1, h0] at h3
  exact one_ne_zero h3

/-- With the derivative as differential, infinitesimal translation and differential compose to
something non-zero; a homotopy formula with another sign or a missing term would make the
composite vanish. -/
theorem exists_homotopy_and_deriv_d_ne_zero :
    ∃ (F : PrefactorizationAlgebra.{0} ℝ Line)
      (P : ∀ (U : Opens Line) (p : ℤ), Set ((F.obj U).X p → ℝ)) (τ : F.TranslationAction P),
      Nonempty τ.TrivialisingHomotopy ∧ ∃ (U : Opens Line) (p : ℤ) (a : (F.obj U).X p),
        (τ.deriv 0).app U (add_zero (p + 1)) ((F.obj U).d p (p + 1) a) ≠ 0 := by
  refine ⟨_, _, action 1, ⟨trivialisingHomotopy⟩, ball 0 3, 0,
    (⟨_, bumpFunction_mem 3 (by norm_num)⟩ : values (ball 0 3) 0), fun h => ?_⟩
  have h' := congrArg (fun z : values (ball 0 3) (0 + 1) => z.1) h
  change infinitesimal (Subtype.val (show values (ball 0 3) (0 + 1) from
    ((data 1).algebra.obj (ball 0 3)).d 0 (0 + 1) _)) = 0 at h'
  have e : Subtype.val (show values (ball 0 3) (0 + 1) from
      ((data 1).algebra.obj (ball 0 3)).d 0 (0 + 1)
        (⟨_, bumpFunction_mem 3 (by norm_num)⟩ : values (ball 0 3) 0)) =
      differential 1 ((0 : ℝ), bumpFunction, (0 : smooth)) :=
    (data 1).complex_d (ball 0 3) 0 _
  have h'' := (congrArg infinitesimal e).symm.trans h'
  have hs : CompactFunctions.slope (CompactFunctions.slope bumpFunction) = 0 := by
    simpa [infinitesimal, differential] using congrArg (fun z : Ambient => z.2.2) h''
  have hv : ∀ v : Line, v = v 0 • direction := fun v => by
    ext i; simp [Subsingleton.elim i 0, direction]
  -- a compactly supported function with constant derivative is constant
  have hf : ∀ y, fderiv ℝ (CompactFunctions.slope bumpFunction : Line → ℝ) y = 0 := fun y => by
    refine ContinuousLinearMap.ext fun v => ?_
    rw [hv v, map_smul]
    have := congrArg (fun f : smooth => (f : Line → ℝ) y) hs
    change fderiv ℝ (CompactFunctions.slope bumpFunction : Line → ℝ) y direction = 0 at this
    simp [this]
  have hc := is_const_of_fderiv_eq_zero (differentiable_coe _) hf
  obtain ⟨y, hy⟩ := exists_deriv_ne_zero
  have h3 : (CompactFunctions.slope bumpFunction : Line → ℝ) ((3 : ℝ) • direction) = 0 :=
    image_eq_zero_of_notMem_tsupport fun hmem => by
      have := (IsSupportedIn.slope (U := ball 0 (5 / 2))
        (bumpFunction_mem (5 / 2) (by norm_num)).2.2.1).2 hmem
      simp [ball, direction, norm_smul] at this
      norm_num at this
  exact hy (by simp [infinitesimal, hc y ((3 : ℝ) • direction), h3])

/-- With zero differential the translations are not trivial up to homotopy. -/
theorem not_trivialisingHomotopy : IsEmpty (action 0).TrivialisingHomotopy := by
  refine ⟨fun H => ?_⟩
  let a : values (ball 0 3) 0 := ⟨_, bumpFunction_mem 3 (by norm_num)⟩
  have h := H.η_d 0 (ball 0 3) (q := -1) (r := 1) (by norm_num) (by norm_num) a
  have hη : ∀ z : values (ball 0 3) (-1), z = 0 := fun z =>
    Subtype.ext (Prod.ext (z.2.1 (by norm_num)).1
      (Prod.ext (z.2.1 (by norm_num)).2 (z.2.2.1 (by norm_num))))
  have hd : ((data 0).algebra.obj (ball 0 3)).d 0 1 a = 0 :=
    Subtype.ext (((data 0).complex_d (ball 0 3) 0 a).trans (by
      change differential 0 a.1 = 0
      simp [differential]))
  rw [hd, map_zero, add_zero, hη ((H.η 0).app _ _ a)] at h
  replace h := ((map_zero (((data 0).algebra.obj (ball 0 3)).d (-1) 0).hom).symm.trans h)
  obtain ⟨y, hy⟩ := exists_deriv_ne_zero
  exact hy (congrArg (fun z : values (ball 0 3) 0 => (z.1.2.1 : Line → ℝ) y) h.symm)

/-- A commutative algebra on every open of Euclidean space, in degree zero. -/
def constantData (n : ℕ) (A : Type) [CommRing A] [Algebra ℝ A] :
    SubmoduleData ℝ (EuclideanSpace ℝ (Fin n)) where
  E := A
  S := fun _ p => ⨅ _ : p ≠ 0, ⊥
  δ := 0
  m := LinearMap.mul ℝ A
  one := 1
  mono := fun _ _ => le_rfl
  δ_mem := by intros; simp
  δ_δ := fun _ => rfl
  m_mem := by
    intro U V W _ _ _ p q r h x y hx hy
    simp only [Submodule.mem_iInf, Submodule.mem_bot] at hx hy ⊢
    intro hr
    by_cases hp : p = 0
    · simp [hy (by omega)]
    · simp [hx hp]
  one_mem := by simp
  leibniz := fun _ {_ _ _ _} _ _ => by simp
  comm := by
    intro U V _ p q x y hx hy
    simp only [Submodule.mem_iInf, Submodule.mem_bot] at hx hy
    by_cases hp : p = 0
    · simp [hp, _root_.mul_comm]
    · simp [hx hp]
  assoc := by intros; exact _root_.mul_assoc _ _ _
  one_m := fun _ => by simp

/-- The constant prefactorization algebra of a commutative algebra on Euclidean space. -/
abbrev constant (n : ℕ) (A : Type) [CommRing A] [Algebra ℝ A] :
    PrefactorizationAlgebra.{0} ℝ (EuclideanSpace ℝ (Fin n)) := (constantData n A).algebra

/-- The element of the algebra. -/
def element {n : ℕ} {A : Type} [CommRing A] [Algebra ℝ A] {U : Opens (EuclideanSpace ℝ (Fin n))}
    {p : ℤ} (a : ((constant n A).obj U).X p) : A :=
  Subtype.val (show (constantData n A).S U p from a)

/-- Constant algebras are locally constant. -/
theorem constant_isLocallyConstantOnBalls (n : ℕ) (A : Type) [CommRing A] [Algebra ℝ A] :
    (constant n A).IsLocallyConstantOnBalls := by
  intro c c' r r' _ _ h
  have : IsIso ((constant n A).extend h) := by
    have : ∀ p, IsIso (((constant n A).extend h).f p) := fun p =>
      ⟨ModuleCat.ofHom LinearMap.id, by ext x; rfl, by ext x; rfl⟩
    exact HomologicalComplex.Hom.isIso_of_components _
  infer_instance

/-- The value of an element of the constant algebra and its square. -/
def squareProbes (U : Opens Line) (p : ℤ) : Set (((constant 1 ℝ).obj U).X p → ℝ) :=
  {φ | φ = element ∨ φ = fun a => element a * element a}

/-- Smoothness is tested by linear functions: on the constant algebra no action has the square of
the value among its probes. -/
theorem isEmpty_translationAction_squareProbes :
    IsEmpty ((constant 1 ℝ).TranslationAction squareProbes) := by
  refine ⟨fun τ => ?_⟩
  have h := τ.probe_add ⊥ 0 _ (Or.inr rfl) 1 (constant 1 ℝ).one (constant 1 ℝ).one
  change ((1 : ℝ) * 1 + 1) * (1 * 1 + 1) = 1 * (1 * 1) + 1 * 1 at h
  norm_num at h

/-- Compactly supported functions with zero differential are not locally constant. -/
theorem not_isLocallyConstantOnBalls : ¬ (data 0).algebra.IsLocallyConstantOnBalls := by
  intro hlc
  have hle : ball 0 1 ≤ ball 0 3 := Metric.ball_subset_ball (by norm_num)
  have hq := hlc 0 0 1 3 one_pos (by norm_num) hle
  have hdz : ∀ (U : Opens Line) (i j : ℤ), ((data 0).algebra.obj U).d i j = 0 := fun U i j => by
    by_cases hij : i + 1 = j
    · subst hij
      ext a : 2
      exact Subtype.ext (((data 0).complex_d U i a).trans (by
        change differential 0 a.1 = (0 : Ambient)
        simp [differential]))
    · exact HomologicalComplex.shape _ _ _ hij
  set f := (data 0).algebra.extend hle with hf
  have hi : ∀ U, IsIso (((data 0).algebra.obj U).iCycles 0) := fun U =>
    HomologicalComplex.isIso_iCycles _ 0 1 (by simp) (hdz U 0 1)
  have hπ : ∀ U, IsIso (((data 0).algebra.obj U).homologyπ 0) := fun U =>
    HomologicalComplex.isIso_homologyπ _ (-1) 0 (by simp) (hdz U (-1) 0)
  have hh : IsIso (HomologicalComplex.homologyMap f 0) :=
    (quasiIsoAt_iff_isIso_homologyMap f 0).1 (hq.quasiIsoAt 0)
  have hcyc : IsIso (HomologicalComplex.cyclesMap f 0) := by
    have : IsIso (HomologicalComplex.cyclesMap f 0 ≫
        ((data 0).algebra.obj (ball 0 3)).homologyπ 0) := by
      rw [← HomologicalComplex.homologyπ_naturality]
      infer_instance
    exact IsIso.of_isIso_comp_right _ (((data 0).algebra.obj (ball 0 3)).homologyπ 0)
  have hf0 : IsIso (f.f 0) := by
    have : IsIso (((data 0).algebra.obj (ball 0 1)).iCycles 0 ≫ f.f 0) := by
      rw [← HomologicalComplex.cyclesMap_i]
      infer_instance
    exact IsIso.of_isIso_comp_left (((data 0).algebra.obj (ball 0 1)).iCycles 0) _
  obtain ⟨b, hb⟩ := ((ConcreteCategory.bijective_of_isIso (f.f 0)).2
    (⟨_, bumpFunction_mem 3 (by norm_num)⟩ : values (ball 0 3) 0))
  have hb' : (b : values (ball 0 1) 0).1.2.1 = bumpFunction :=
    congrArg (fun z : values (ball 0 3) 0 => z.1.2.1) hb
  have hs := (b : values (ball 0 1) 0).2.2.2.1.2
  rw [hb'] at hs
  have h1 : (3 / 2 : ℝ) • direction ∈ tsupport (bumpFunction : Line → ℝ) := by
    rw [bumpFunction, bump.tsupport_eq]
    simp [bump, direction, norm_smul]
    norm_num
  have := hs h1
  simp [ball, direction, norm_smul] at this
  norm_num at this

/-- The values `ℝ` on the empty set and `ℝ × ℝ` on every other open, in degree `0`. -/
def jump : PrefactorizationAlgebra.{0} ℝ Line :=
  SubmoduleData.algebra
    { E := ℝ × ℝ
      S := fun U p =>
        { carrier := {v | (p ≠ 0 → v = 0) ∧ (U = ⊥ → v.1 = v.2)}
          add_mem' := by
            rintro v w ⟨a, b⟩ ⟨a', b'⟩
            exact ⟨fun h => by simp [a h, a' h], fun h => by simp [b h, b' h]⟩
          zero_mem' := ⟨fun _ => rfl, fun _ => rfl⟩
          smul_mem' := by
            rintro t v ⟨a, b⟩
            exact ⟨fun h => by simp [a h], fun h => by simp [b h]⟩ }
      δ := 0
      m := LinearMap.mul ℝ (ℝ × ℝ)
      one := (1, 1)
      mono := fun {U V} h p v hv => ⟨hv.1, fun hV => hv.2 (le_bot_iff.1 (hV ▸ h))⟩
      δ_mem := by intros; simp
      δ_δ := fun _ => rfl
      m_mem := by
        intro U V W hU hV _ p q r h v w hv hw
        refine ⟨fun hr => ?_, fun hW => ?_⟩
        · by_cases hp : p = 0
          · simp [hw.1 (by omega)]
          · simp [hv.1 hp]
        · simp [hv.2 (le_bot_iff.1 (hW ▸ hU)), hw.2 (le_bot_iff.1 (hW ▸ hV))]
      one_mem := ⟨fun h => absurd rfl h, fun _ => rfl⟩
      leibniz := fun _ {_ _ _ _} _ _ => by simp
      comm := by
        intro U V _ p q v w hv hw
        by_cases hp : p = 0
        · simp [hp, _root_.mul_comm]
        · simp [hv.1 hp]
      assoc := by intros; exact _root_.mul_assoc _ _ _
      one_m := fun _ => Prod.ext (_root_.one_mul _) (_root_.one_mul _) }

/-- Local constancy does not compare a ball with the empty set. -/
theorem exists_isLocallyConstantOnBalls_unit_not_iso :
    ∃ F : PrefactorizationAlgebra.{0} ℝ Line, F.IsLocallyConstantOnBalls ∧
      ∀ (c : Line) (r : ℝ), 0 < r → ¬ QuasiIso (F.extend (bot_le (a := ball c r))) := by
  refine ⟨jump, fun c c' r r' hr hr' h => ?_, fun c r hr hq => ?_⟩
  · have hne : ∀ (c : Line) (r : ℝ), 0 < r → ball c r ≠ ⊥ := fun c r hr e => by
      have : c ∈ ball c r := Metric.mem_ball_self hr
      rw [e] at this
      exact this
    have : ∀ p, IsIso ((jump.extend h).f p) := fun p => by
      refine (ConcreteCategory.isIso_iff_bijective _).2 ⟨fun a b hab => ?_, fun b => ?_⟩
      · have := congrArg Subtype.val hab
        exact Subtype.ext this
      · exact ⟨⟨b.1, b.2.1, fun e => absurd e (hne c r hr)⟩, rfl⟩
    have : IsIso (jump.extend h) := HomologicalComplex.Hom.isIso_of_components _
    infer_instance
  · set f := jump.extend (bot_le (a := ball c r)) with hf
    have hdz : ∀ (U : Opens Line) (i j : ℤ), (jump.obj U).d i j = 0 := fun U i j => by
      by_cases hij : i + 1 = j
      · subst hij
        ext a : 2
        exact Subtype.ext ((SubmoduleData.complex_d _ U i a).trans rfl)
      · exact HomologicalComplex.shape _ _ _ hij
    have hi : ∀ U, IsIso ((jump.obj U).iCycles 0) := fun U =>
      HomologicalComplex.isIso_iCycles _ 0 1 (by simp) (hdz U 0 1)
    have hπ : ∀ U, IsIso ((jump.obj U).homologyπ 0) := fun U =>
      HomologicalComplex.isIso_homologyπ _ (-1) 0 (by simp) (hdz U (-1) 0)
    have hh : IsIso (HomologicalComplex.homologyMap f 0) :=
      (quasiIsoAt_iff_isIso_homologyMap f 0).1 (hq.quasiIsoAt 0)
    have hcyc : IsIso (HomologicalComplex.cyclesMap f 0) := by
      have : IsIso (HomologicalComplex.cyclesMap f 0 ≫ (jump.obj (ball c r)).homologyπ 0) := by
        rw [← HomologicalComplex.homologyπ_naturality]
        infer_instance
      exact IsIso.of_isIso_comp_right _ ((jump.obj (ball c r)).homologyπ 0)
    have hf0 : IsIso (f.f 0) := by
      have : IsIso ((jump.obj ⊥).iCycles 0 ≫ f.f 0) := by
        rw [← HomologicalComplex.cyclesMap_i]
        infer_instance
      exact IsIso.of_isIso_comp_left ((jump.obj ⊥).iCycles 0) _
    have hne : ball c r ≠ ⊥ := fun e => by
      have : c ∈ ball c r := Metric.mem_ball_self hr
      rw [e] at this
      exact this
    obtain ⟨b, hb⟩ := (ConcreteCategory.bijective_of_isIso (f.f 0)).2
      ⟨((1 : ℝ), (0 : ℝ)), fun h => absurd rfl h, fun e => absurd e hne⟩
    have hb' : b.1 = ((1 : ℝ), (0 : ℝ)) := congrArg Subtype.val hb
    have h01 := b.2.2 rfl
    rw [hb'] at h01
    exact one_ne_zero h01

/-- Some algebra with injective extension maps is not locally constant. -/
theorem exists_mono_not_isLocallyConstantOnBalls :
    ∃ F : PrefactorizationAlgebra.{0} ℝ Line,
      (∀ (U V : Opens Line) (h : U ≤ V), Mono (F.extend h)) ∧ ¬ F.IsLocallyConstantOnBalls := by
  refine ⟨(data 0).algebra, fun U V h => ?_, not_isLocallyConstantOnBalls⟩
  have : ∀ p, Mono (((data 0).algebra.extend h).f p) := fun p =>
    (ModuleCat.mono_iff_injective _).2
      fun (a b : values U p) (hab : Submodule.inclusion ((data 0).mono h p) a =
        Submodule.inclusion ((data 0).mono h p) b) => Submodule.inclusion_injective _ hab
  exact HomologicalComplex.mono_of_mono_f _ this

/-- The translate of a ball, as an open subset. -/
theorem translateOpens_ball_eq {n : ℕ} (x c : EuclideanSpace ℝ (Fin n)) (r : ℝ) :
    translateOpens x ⟨Metric.ball c r, Metric.isOpen_ball⟩ =
      ⟨Metric.ball (c + x) r, Metric.isOpen_ball⟩ :=
  SetLike.coe_injective (translateOpens_ball x c r)

/-- The local operators at a point: compatible families of elements on the balls about it. -/
def LocalOperator {n : ℕ} {R : Type} [CommRing R]
    (F : PrefactorizationAlgebra.{0} R (EuclideanSpace ℝ (Fin n)))
    (c : EuclideanSpace ℝ (Fin n)) (p : ℤ) : Type :=
  {O : ∀ r : {r : ℝ // 0 < r}, (F.obj ⟨Metric.ball c r.1, Metric.isOpen_ball⟩).X p //
    ∀ r s (h : r.1 ≤ s.1), (F.extend (Metric.ball_subset_ball h :
      (⟨Metric.ball c r.1, Metric.isOpen_ball⟩ : Opens (EuclideanSpace ℝ (Fin n))) ≤
        ⟨Metric.ball c s.1, Metric.isOpen_ball⟩)).f p (O r) = O s}

/-- From a local operator `O` at the origin a translation action builds a local operator `O(x)`
at every point `x`, and every local operator at `x` is one of these, for exactly one `O`. -/
theorem existsUnique_localOperator_translate {n : ℕ} {R : Type} [CommRing R] [Algebra ℝ R]
    {F : PrefactorizationAlgebra.{0} R (EuclideanSpace ℝ (Fin n))}
    {P : ∀ (U : Opens (EuclideanSpace ℝ (Fin n))) (p : ℤ), Set ((F.obj U).X p → ℝ)}
    (τ : F.TranslationAction P) (x : EuclideanSpace ℝ (Fin n)) (p : ℤ) :
    (∀ O : LocalOperator F 0 p, ∃ Q : LocalOperator F (0 + x) p,
        ∀ r, Q.1 r = (τ.translate (translateOpens_ball_eq x 0 r.1)).f p (O.1 r)) ∧
      ∀ Q : LocalOperator F (0 + x) p, ∃! O : LocalOperator F 0 p,
        ∀ r, Q.1 r = (τ.translate (translateOpens_ball_eq x 0 r.1)).f p (O.1 r) := by
  have nat : ∀ (y c c' : EuclideanSpace ℝ (Fin n)) (r s : {r : ℝ // 0 < r}) (hrs : r.1 ≤ s.1)
      (h : translateOpens y ⟨Metric.ball c r.1, Metric.isOpen_ball⟩ =
        ⟨Metric.ball c' r.1, Metric.isOpen_ball⟩)
      (h' : translateOpens y ⟨Metric.ball c s.1, Metric.isOpen_ball⟩ =
        ⟨Metric.ball c' s.1, Metric.isOpen_ball⟩) a,
      (F.extend (Metric.ball_subset_ball hrs)).f p ((τ.translate h).f p a) =
        (τ.translate h').f p ((F.extend (Metric.ball_subset_ball hrs)).f p a) :=
    fun y c c' r s hrs h h' a => ConcreteCategory.congr_hom (congrArg
      (fun g : F.obj _ ⟶ F.obj _ => g.f p) (τ.translate_extend h h'
        (Metric.ball_subset_ball hrs) (Metric.ball_subset_ball hrs))) a
  refine ⟨fun O => ⟨⟨_, fun r s hrs => ?_⟩, fun r => rfl⟩, fun Q => ?_⟩
  · rw [nat x 0 (0 + x) r s hrs _ (translateOpens_ball_eq x 0 s.1), O.2 r s hrs]
  have back : ∀ r : ℝ, translateOpens (-x) ⟨Metric.ball (0 + x) r, Metric.isOpen_ball⟩ =
      ⟨Metric.ball 0 r, Metric.isOpen_ball⟩ := fun r => by
    rw [translateOpens_ball_eq]
    simp
  have there : ∀ (r : ℝ) a,
      (τ.translate (back r)).f p ((τ.translate (translateOpens_ball_eq x 0 r)).f p a) = a :=
    fun r a => ConcreteCategory.congr_hom (congrArg (fun g : F.obj _ ⟶ F.obj _ => g.f p)
      (translate_neg τ (translateOpens_ball_eq x 0 r) (back r))) a
  refine ⟨⟨fun r => (τ.translate (back r.1)).f p (Q.1 r), fun r s hrs => ?_⟩, fun r => ?_,
    fun O hO => Subtype.ext (funext fun r => ?_)⟩
  · rw [nat (-x) (0 + x) 0 r s hrs _ (back s.1), Q.2 r s hrs]
  · have h : translateOpens (-(-x)) ⟨Metric.ball 0 r.1, Metric.isOpen_ball⟩ =
        ⟨Metric.ball (0 + x) r.1, Metric.isOpen_ball⟩ := by rw [translateOpens_ball_eq, neg_neg]
    have e := ConcreteCategory.congr_hom (congrArg (fun g : F.obj _ ⟶ F.obj _ => g.f p)
      (translate_neg τ (back r.1) h)) (Q.1 r)
    refine e.symm.trans ?_
    change (τ.translate h).f p ((τ.translate (back r.1)).f p (Q.1 r)) = _
    have key : ∀ {y : EuclideanSpace ℝ (Fin n)} (hy : translateOpens y
        ⟨Metric.ball 0 r.1, Metric.isOpen_ball⟩ = ⟨Metric.ball (0 + x) r.1, Metric.isOpen_ball⟩)
        (b), y = x → (τ.translate hy).f p b =
          (τ.translate (translateOpens_ball_eq x 0 r.1)).f p b := by
      rintro y hy b rfl
      rfl
    exact key h _ (neg_neg x)
  · change O.1 r = (τ.translate (back r.1)).f p (Q.1 r)
    rw [hO r, there]

/-- The value of the whole line in degree zero. -/
abbrev LineValue (F : PrefactorizationAlgebra.{0} ℝ Line) : Type := (F.obj ⊤).X 0

/-- In degree zero the maps from a nonempty interval to larger ones are bijective. -/
def IsConstantOnIntervals (F : PrefactorizationAlgebra.{0} ℝ Line) : Prop :=
  ∀ (U V : Opens Line), Convex ℝ (U : Set Line) → (U : Set Line).Nonempty →
    Convex ℝ (V : Set Line) → ∀ h : U ≤ V, Function.Bijective ((F.extend h).f 0)

/-- The translation by `x` on the value of the whole line. -/
abbrev slide {F : PrefactorizationAlgebra.{0} ℝ Line}
    {P : ∀ (U : Opens Line) (p : ℤ), Set ((F.obj U).X p → ℝ)} (τ : F.TranslationAction P)
    (x : Line) (a : LineValue F) : LineValue F :=
  (τ.translate (FurtherTheory.TranslationLine.translateOpens_top x)).f 0 a

/-- The product `m` on the value of the line, with the unit `e`, is associative and multiplies from
any two opens separated by a point. -/
def IsLineProduct {F : PrefactorizationAlgebra.{0} ℝ Line}
    (m : LineValue F →ₗ[ℝ] LineValue F →ₗ[ℝ] LineValue F) (e : LineValue F) : Prop :=
  (∀ a b c, m (m a b) c = m a (m b c)) ∧ (∀ a, m e a = a ∧ m a e = a) ∧
    ∀ (c : ℝ) (U V : Opens Line) (hU : U ≤ FurtherTheory.TranslationLine.left c)
      (hV : V ≤ FurtherTheory.TranslationLine.right c) (a : (F.obj U).X 0) (b : (F.obj V).X 0),
      F.mul (le_top : U ≤ ⊤) (le_top : V ≤ ⊤)
          ((FurtherTheory.TranslationLine.disjoint_left_right le_rfl).mono hU hV) (add_zero 0) a b =
        m ((F.extend le_top).f 0 a) ((F.extend le_top).f 0 b)

/-- In one dimension, when the maps of intervals are bijective, a translation action makes the
value of the line an associative unital algebra, multiplied from any two opens separated by a
point, on which the translations act by automorphisms with a derivation for derivative. -/
theorem translationAction_line_algebra_derivation (F : PrefactorizationAlgebra.{0} ℝ Line)
    {P : ∀ (U : Opens Line) (p : ℤ), Set ((F.obj U).X p → ℝ)} (τ : F.TranslationAction P)
    (hI : IsConstantOnIntervals F) :
    ∃ (m : LineValue F →ₗ[ℝ] LineValue F →ₗ[ℝ] LineValue F) (D : LineValue F →ₗ[ℝ] LineValue F)
      (e : LineValue F), IsLineProduct m e ∧
      (∀ a b : LineValue F, D (m a b) = m (D a) b + m a (D b)) ∧ D e = 0 ∧
      (∀ (x : Line) (a b : LineValue F),
        slide τ x (m a b) = m (slide τ x a) (slide τ x b) ∧ slide τ x e = e) ∧
      ∀ φ ∈ P ⊤ 0, ∀ a : LineValue F, HasDerivAt
        (fun t : ℝ => φ (slide τ (t • EuclideanSpace.single 0 1) a)) (φ (D a)) 0 := by
  obtain ⟨m, D, e, h1, h2, h3, h⟩ :=
    FurtherTheory.TranslationLine.exists_algebra_derivation F τ hI
  exact ⟨m, D, e, ⟨h1, h2, h3⟩, h⟩

/-- With a defect at the origin: `ℝ` on the opens that avoid it and `ℝ × ℝ` on the others. -/
def pointDefect : PrefactorizationAlgebra.{0} ℝ Line :=
  SubmoduleData.algebra
    { E := ℝ × ℝ
      S := fun U p =>
        { carrier := {v | (p ≠ 0 → v = 0) ∧ ((0 : Line) ∉ U → v.1 = v.2)}
          add_mem' := by
            rintro v w ⟨a, b⟩ ⟨a', b'⟩
            exact ⟨fun h => by simp [a h, a' h], fun h => by simp [b h, b' h]⟩
          zero_mem' := ⟨fun _ => rfl, fun _ => rfl⟩
          smul_mem' := by
            rintro t v ⟨a, b⟩
            exact ⟨fun h => by simp [a h], fun h => by simp [b h]⟩ }
      δ := 0
      m := LinearMap.mul ℝ (ℝ × ℝ)
      one := (1, 1)
      mono := fun {U V} h p v hv => ⟨hv.1, fun hV => hv.2 fun hU => hV (h hU)⟩
      δ_mem := by intros; simp
      δ_δ := fun _ => rfl
      m_mem := by
        intro U V W hU hV _ p q r h v w hv hw
        refine ⟨fun hr => ?_, fun hW => ?_⟩
        · by_cases hp : p = 0
          · simp [hw.1 (by omega)]
          · simp [hv.1 hp]
        · simp [hv.2 fun h => hW (hU h), hw.2 fun h => hW (hV h)]
      one_mem := ⟨fun h => absurd rfl h, fun _ => rfl⟩
      leibniz := fun _ {_ _ _ _} _ _ => by simp
      comm := by
        intro U V _ p q v w hv hw
        by_cases hp : p = 0
        · simp [hp, _root_.mul_comm]
        · simp [hv.1 hp]
      assoc := by intros; exact _root_.mul_assoc _ _ _
      one_m := fun _ => Prod.ext (_root_.one_mul _) (_root_.one_mul _) }

/-- An algebra with a defect at a point has no translation action, whatever the probes: the ball
about the defect and its translates have values of different dimensions. -/
theorem isEmpty_translationAction_pointDefect
    (P : ∀ (U : Opens Line) (p : ℤ), Set ((pointDefect.obj U).X p → ℝ)) :
    IsEmpty (pointDefect.TranslationAction P) := by
  refine ⟨fun τ => ?_⟩
  set x : Line := (5 : ℝ) • direction with hx
  have h : translateOpens x (ball 0 1) = ball (0 + x) 1 := translateOpens_ball_eq x 0 1
  have h' : translateOpens (-x) (ball (0 + x) 1) = ball 0 1 := by
    simp only [ball]
    rw [translateOpens_ball_eq]
    simp
  have hout : (0 : Line) ∉ ball (0 + x) 1 := by
    simp [ball, hx, direction, norm_smul]
  have h0 : (0 : Line) ∈ ball 0 1 := Metric.mem_ball_self one_pos
  let u : (pointDefect.obj (ball 0 1)).X 0 :=
    ⟨((1 : ℝ), (0 : ℝ)), fun hp => absurd rfl hp, fun h => absurd h0 h⟩
  let v : (pointDefect.obj (ball 0 1)).X 0 :=
    ⟨((0 : ℝ), (1 : ℝ)), fun hp => absurd rfl hp, fun h => absurd h0 h⟩
  have inj : Function.Injective ((τ.translate h).f 0) := fun a b hab => by
    have hl : ∀ c, (τ.translate h').f 0 ((τ.translate h).f 0 c) = c := fun c =>
      ConcreteCategory.congr_hom (congrArg (fun g : pointDefect.obj _ ⟶ pointDefect.obj _ =>
        g.f 0) (translate_neg τ h h')) c
    rw [← hl a, ← hl b, hab]
  set s := ((τ.translate h).f 0 u).1.1 with hs
  set t := ((τ.translate h).f 0 v).1.1 with ht
  have e : (τ.translate h).f 0 (t • u) = (τ.translate h).f 0 (s • v) := by
    rw [map_smul, map_smul]
    refine Subtype.ext (Prod.ext ?_ ?_)
    · exact _root_.mul_comm t s
    · change t * ((τ.translate h).f 0 u).1.2 = s * ((τ.translate h).f 0 v).1.2
      rw [← ((τ.translate h).f 0 u).2.2 hout, ← ((τ.translate h).f 0 v).2.2 hout]
      exact _root_.mul_comm t s
  have e' := congrArg (fun a : (pointDefect.obj (ball 0 1)).X 0 => a.1) (inj e)
  have hs0 : s = 0 := by
    have := congrArg Prod.snd e'
    change t * 0 = s * 1 at this
    linarith
  have : (τ.translate h).f 0 u = (τ.translate h).f 0 0 := by
    rw [map_zero]
    exact Subtype.ext (Prod.ext hs0 ((((τ.translate h).f 0 u).2.2 hout).symm.trans hs0))
  exact one_ne_zero (congrArg (fun a : (pointDefect.obj (ball 0 1)).X 0 => a.1.1) (inj this))

section Banach

variable (A : Type) [NormedCommRing A] [NormedAlgebra ℝ A]

/-- The continuous linear forms. -/
def constantForms (U : Opens Line) (p : ℤ) : Set (((constant 1 A).obj U).X p → ℝ) :=
  range fun (f : StrongDual ℝ A) (a : (constantData 1 A).S U p) => f a.1

variable {A}

theorem mem_constantData {U : Opens Line} {p : ℤ} {a : A} :
    a ∈ (constantData 1 A).S U p ↔ (p ≠ 0 → a = 0) :=
  show a ∈ ⨅ _ : p ≠ 0, (⊥ : Submodule ℝ A) ↔ _ from Submodule.mem_iInf _

theorem isScalarlyBounded_constantForms {U : Opens Line} {p : ℤ}
    {B : Set (((constant 1 A).obj U).X p)} :
    IsScalarlyBounded (fun φ : constantForms A U p => φ.1) B ↔ ∃ C, ∀ b ∈ B, ‖element b‖ ≤ C := by
  have h := ConvenientSpaceTests.isScalarlyBounded_dual_iff (element '' B)
  simp only [forall_mem_image] at h
  rw [← h]
  constructor
  · intro h f
    obtain ⟨C, hC⟩ := h ⟨_, f, rfl⟩
    exact ⟨C, by rintro _ ⟨b, hb, rfl⟩; exact hC b hb⟩
  · rintro h ⟨_, f, rfl⟩
    obtain ⟨C, hC⟩ := h f
    exact ⟨C, fun b hb => hC _ ⟨b, hb, rfl⟩⟩

theorem isConvenientOn_constantForms [CompleteSpace A] (U : Opens Line) (p : ℤ) :
    IsConvenientOn (fun φ : constantForms A U p => φ.1)
      (univ : Set (((constant 1 A).obj U).X p)) where
  zero_mem := trivial
  add_mem _ _ _ _ := trivial
  smul_mem _ _ _ := trivial
  map_add := by rintro ⟨_, f, rfl⟩ a - b -; exact map_add f _ _
  map_smul := by rintro ⟨_, f, rfl⟩ c a -; exact map_smul f _ _
  eq_zero a _ h := Subtype.ext
    ((ConvenientSpaceTests.isConvenientOn_banach A).eq_zero _ trivial fun f => h ⟨_, f, rfl⟩)
  exists_tendsto x t B _ _ hB ht hx := by
    obtain ⟨a, -, ha⟩ := (ConvenientSpaceTests.isConvenientOn_banach A).exists_tendsto
      (fun j => element (x j)) t (element '' B) (fun _ => trivial) (subset_univ _)
      ((ConvenientSpaceTests.isScalarlyBounded_dual_iff _).2 (by
        simpa only [forall_mem_image] using isScalarlyBounded_constantForms.1 hB)) ht
      fun j k => by
        obtain ⟨b, hb, e⟩ := hx j k
        exact ⟨_, ⟨b, hb, rfl⟩, congrArg element e⟩
    refine ⟨⟨a, (mem_constantData (A := A)).2 fun hp => ?_⟩, trivial, ?_⟩
    · refine (ConvenientSpaceTests.isConvenientOn_banach A).eq_zero a trivial fun f => ?_
      refine tendsto_nhds_unique (ha f) (tendsto_const_nhds.congr fun j => ?_)
      have h0 : element (x j) = 0 := mem_constantData.1 (x j).2 hp
      rw [h0, map_zero]
    · rintro ⟨_, f, rfl⟩
      exact ha f

theorem iteratedProduct_constantData : ∀ {k : ℕ} (a : Fin k → A),
    (constantData 1 A).iteratedProduct a = ∏ j, a j
  | 0, _ => rfl
  | _ + 1, a => (congrArg (a 0 * ·) (iteratedProduct_constantData fun i => a i.succ)).trans
      (Fin.prod_univ_succ a).symm

/-- Elements of disjoint opens are multiplied in the algebra. -/
theorem element_prod {k : ℕ} {U : Fin k → Opens Line} {W : Opens Line} (hU : ∀ i, U i ≤ W)
    (h : Pairwise fun i j => Disjoint (U i) (U j)) {p : Fin k → ℤ} {r : ℤ} (hr : ∑ i, p i = r)
    (a : ∀ i, ((constant 1 A).obj (U i)).X (p i)) :
    element ((constant 1 A).prod U hU h hr a) = ∏ i, element (a i) :=
  ((constantData 1 A).algebra_prod_val _ _ _ hr _).trans (iteratedProduct_constantData _)

/-- A bounded linear map of the algebra acts on the values of all opens. -/
def mapValue (T : A →L[ℝ] A) (U V : Opens Line) (p : ℤ) :
    ((constant 1 A).obj U).X p →ₗ[ℝ] ((constant 1 A).obj V).X p :=
  LinearMap.restrict (p := (constantData 1 A).S U p) (q := (constantData 1 A).S V p) T.toLinearMap
    fun a ha => mem_constantData.2 fun hp => by
      rw [mem_constantData.1 ha hp]; exact map_zero T

theorem isScalarlyBoundedMap_mapValue (T : A →L[ℝ] A) (U V : Opens Line) (p : ℤ) :
    IsScalarlyBoundedMap (fun φ : constantForms A U p => φ.1)
      (fun φ : constantForms A V p => φ.1) univ (mapValue T U V p) := fun B _ hB => by
  obtain ⟨C, hC⟩ := isScalarlyBounded_constantForms.1 hB
  refine isScalarlyBounded_constantForms.2 ⟨‖T‖ * C, ?_⟩
  rintro _ ⟨b, hb, rfl⟩
  exact (T.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hC b hb) (norm_nonneg T))

theorem constantData_d (U : Opens Line) (p q : ℤ) : ((constant 1 A).obj U).d p q = 0 := by
  by_cases hpq : p + 1 = q
  · subst hpq
    ext a
    exact Subtype.ext ((constantData 1 A).complex_d U p a)
  · exact HomologicalComplex.shape _ _ _ hpq

/-- A bounded linear map of the algebra as a map of complexes. -/
def translateValue (T : A →L[ℝ] A) (U V : Opens Line) :
    (constant 1 A).obj U ⟶ (constant 1 A).obj V where
  f p := ModuleCat.ofHom (mapValue T U V p)
  comm' p q _ := by
    rw [constantData_d, constantData_d]
    exact Limits.comp_zero.trans Limits.zero_comp.symm

/-- A bounded derivation acts as a derivation. -/
def mapDerivation (D : A →L[ℝ] A) (hD : ∀ a b, D (a * b) = D a * b + a * D b) :
    (constant 1 A).Derivation 0 where
  app U {p q} h := LinearMap.restrict (p := (constantData 1 A).S U p)
    (q := (constantData 1 A).S U q) D.toLinearMap fun a ha => mem_constantData.2 fun hp => by
      rw [mem_constantData.1 ha (by omega)]; exact map_zero D
  app_extend := by intros; rfl
  app_mul := by
    intro U V W hU hV hd p q r s hr hs a b
    rw [zero_mul, Int.negOnePow_zero, one_smul]
    exact Subtype.ext (hD _ _)

/-- A bounded derivation `D` of a commutative Banach algebra is the infinitesimal translation of
an action on the constant algebra, by the automorphisms `exp (x D)`. -/
def expAction [CompleteSpace A] (D : A →L[ℝ] A) (hD : ∀ a b, D (a * b) = D a * b + a * D b) :
    (constant 1 A).TranslationAction (constantForms A) where
  isConvenientOn U p := by convert isConvenientOn_constantForms (A := A) U p
  isScalarlyBoundedMap_d U p q B _ _ φ := by
    refine ⟨0, ?_⟩
    rintro _ ⟨b, -, rfl⟩
    obtain ⟨_, f, rfl⟩ := φ
    rw [constantData_d]
    exact (congrArg abs (map_zero f)).trans_le abs_zero.le
  isScalarlyBounded_mul := by
    intro U V W hU hV hd p q r hr B B' hB hB'
    obtain ⟨C, hC⟩ := isScalarlyBounded_constantForms.1 hB
    obtain ⟨C', hC'⟩ := isScalarlyBounded_constantForms.1 hB'
    refine isScalarlyBounded_constantForms.2 ⟨C * C', ?_⟩
    rintro _ ⟨b, hb, b', hb', rfl⟩
    exact (norm_mul_le _ _).trans (mul_le_mul (hC b hb) (hC' b' hb') (norm_nonneg _)
      ((norm_nonneg _).trans (hC b hb)))
  translate {x U V} _ := translateValue (DerivationFlow.flow D (x 0)) U V
  isScalarlyBoundedMap_translate _ p := isScalarlyBoundedMap_mapValue _ _ _ p
  translate_zero _ := by
    ext p a : 3
    exact Subtype.ext (congrArg (fun f : A →L[ℝ] A => f _) (DerivationFlow.flow_zero D))
  translate_add {x y} _ _ _ _ _ _ := by
    ext p a : 3
    exact Subtype.ext (DerivationFlow.flow_add D (x 0) (y 0) _).symm
  translate_extend _ _ _ _ := by
    ext p a : 3
    rfl
  translate_mul := by
    intros
    exact Subtype.ext (DerivationFlow.flow_mul hD _ _ _)
  translate_one _ := Subtype.ext (DerivationFlow.flow_one hD _)
  deriv _ := mapDerivation D hD
  isScalarlyBoundedMap_deriv _ U p := isScalarlyBoundedMap_mapValue D U U p
  deriv_d _ U p a := by
    rw [constantData_d]
    exact map_zero _
  deriv_comm _ _ _ _ _ := rfl
  smooth {k} U W {p r} hr a φ hφ := by
    obtain ⟨f, rfl⟩ := hφ
    obtain ⟨h, h'⟩ := DerivationFlow.contDiff_prod_flow D fun j => element (a j)
    refine ⟨_, fun x hx => congrArg f (element_prod hx.1 hx.2 hr _).symm,
      (f.contDiff.comp h).contDiffOn, fun x hx j i => ?_⟩
    have hx' := interior_subset hx
    refine Eq.trans ?_ (congrArg f (element_prod hx'.1 hx'.2 hr _).symm)
    refine (DFunLike.congr_fun (f.hasFDerivAt.comp x
      ((h.differentiable (by simp)) x).hasFDerivAt).fderiv _).trans ?_
    refine congrArg f ((h' x j i).trans (Finset.prod_congr rfl fun l _ => ?_))
    rcases eq_or_ne l j with rfl | hl
    · rw [Function.update_self, Function.update_self]
      rfl
    · rw [Function.update_of_ne hl, Function.update_of_ne hl]
      rfl

/-- The product of two translated elements is that of the algebra, and moves with both. -/
theorem element_mul_translate [CompleteSpace A] (D : A →L[ℝ] A)
    (hD : ∀ a b, D (a * b) = D a * b + a * D b) {x y : Line} {U V W : Opens Line}
    (hU : translateOpens x U ≤ W) (hV : translateOpens y V ≤ W)
    (hd : Disjoint (translateOpens x U) (translateOpens y V)) (a : ((constant 1 A).obj U).X 0)
    (b : ((constant 1 A).obj V).X 0) :
    element ((constant 1 A).mul hU hV hd (add_zero 0) (((expAction D hD).translate rfl).f 0 a)
      (((expAction D hD).translate rfl).f 0 b)) =
        NormedSpace.exp (x 0 • D) (element a) * NormedSpace.exp (y 0 • D) (element b) := rfl

end Banach

/-- The element `ε` of the constant dual numbers. -/
def epsilon (U : Opens Line) : ((constant 1 (DualNumber ℝ)).obj U).X 0 :=
  ⟨DualNumber.eps, mem_constantData.2 fun h => absurd rfl h⟩

/-- On the dual numbers translations can scale `ε` by the exponential of a multiple of the
translation. -/
theorem exists_translate_epsilon (c : ℝ) :
    ∃ τ : (constant 1 (DualNumber ℝ)).TranslationAction (constantForms (DualNumber ℝ)),
      ∀ (x : Line) (U V : Opens Line) (h : translateOpens x U = V),
        (τ.translate h).f 0 (epsilon U) = Real.exp (c * x 0) • epsilon V := by
  let D := c • (TrivSqZeroExt.inrCLM ℝ ℝ).comp (TrivSqZeroExt.sndCLM ℝ ℝ)
  have hD : D DualNumber.eps = c • DualNumber.eps := by ext <;> simp [D]
  refine ⟨expAction D fun a b => ?_,
    fun x U V h => Subtype.ext (DerivationFlow.flow_eigenvector D hD (x 0))⟩
  ext <;> simp [D]
  ring

/-- Translations by automorphisms that depend discontinuously on the translation are no smooth
action: on the dual numbers, scaling `ε` by the exponential of an additive discontinuous function
of the translation obeys every law of an action and is not one. -/
theorem exists_automorphisms_not_smooth :
    ∃ f : ℝ →+ ℝ,
      (∀ x y : Line, Real.exp (f ((x + y) 0)) = Real.exp (f (x 0)) * Real.exp (f (y 0))) ∧
      ∀ τ : (constant 1 (DualNumber ℝ)).TranslationAction (constantForms (DualNumber ℝ)),
        ¬ ∀ (x : Line) (U V : Opens Line) (h : translateOpens x U = V),
          (τ.translate h).f 0 (epsilon U) = Real.exp (f (x 0)) • epsilon V := by
  have hmem : Real.sqrt 2 ∉ Submodule.span ℚ {(1 : ℝ)} := by
    rw [Submodule.mem_span_singleton]
    rintro ⟨q, hq⟩
    exact irrational_sqrt_two ⟨q, by rw [← hq, Rat.smul_def, mul_one]⟩
  obtain ⟨ψ, hψ, hψ'⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hmem inferInstance
  have hψ1 : ψ 1 = 0 := by
    have h1 : ψ 1 ∈ (Submodule.span ℚ {(1 : ℝ)}).map ψ :=
      Submodule.mem_map_of_mem (Submodule.mem_span_singleton_self 1)
    rwa [hψ', Submodule.mem_bot] at h1
  let f : ℝ →+ ℝ := (Rat.castHom ℝ).toAddMonoidHom.comp ψ.toAddMonoidHom
  refine ⟨f, fun x y => by rw [PiLp.add_apply, map_add, Real.exp_add], fun τ hτ => ?_⟩
  obtain ⟨g, hg, hg₁, -⟩ := τ.smooth (k := 1) (fun _ => (⊤ : Opens Line)) ⊤ (p := fun _ => 0)
    (r := 0) (by simp) (fun _ => epsilon ⊤) _ ⟨TrivSqZeroExt.sndCLM ℝ ℝ, rfl⟩
  rw [translationDomain_top, interior_univ, contDiffOn_univ] at hg₁
  have hval : ∀ t : ℝ, g (fun _ => t • direction) = Real.exp (f t) := fun t => by
    rw [hg (fun _ => t • direction) (by rw [translationDomain_top]; trivial),
      FurtherTheory.TranslationLine.prod_single, hτ]
    refine (mul_one (Real.exp (f ((t • direction : Line) 0)))).trans ?_
    simp [direction]
  have hc : Continuous fun t : ℝ => g (fun _ => t • direction) :=
    hg₁.continuous.comp (continuous_pi fun _ => continuous_id.smul continuous_const)
  have hf : Continuous f := by
    have : Continuous fun t => Real.log (g (fun _ => t • direction)) :=
      hc.log fun t => by rw [hval]; exact Real.exp_ne_zero _
    simpa [hval] using this
  have h2 := map_real_smul f hf (Real.sqrt 2) 1
  simp [f, hψ1] at h2
  exact hψ h2

/-- Smooth families can be added, as elements of a differentiable complex can. -/
theorem smooth_families_add {n : ℕ} {R : Type} [CommRing R] [Algebra ℝ R]
    (F : PrefactorizationAlgebra.{0} R (EuclideanSpace ℝ (Fin n)))
    (P : ∀ (U : Opens (EuclideanSpace ℝ (Fin n))) (p : ℤ), Set ((F.obj U).X p → ℝ))
    (τ : F.TranslationAction P) (U : Opens (EuclideanSpace ℝ (Fin n))) (p : ℤ)
    (γ δ : ℝ → (F.obj U).X p) (φ : (F.obj U).X p → ℝ) (hφ : φ ∈ P U p)
    (hγ : ContDiff ℝ ∞ fun t => φ (γ t)) (hδ : ContDiff ℝ ∞ fun t => φ (δ t)) :
    ContDiff ℝ ∞ fun t => φ (γ t + δ t) := by
  have h : ∀ a b, φ (a + b) = φ a + φ b := fun a b => by simpa using τ.probe_add U p φ hφ 1 a b
  simpa only [h] using hγ.add hδ

/-- Smooth families can be multiplied by smooth functions: they form a module over them, as in a
differentiable vector space. -/
theorem smooth_families_smul {n : ℕ} {R : Type} [CommRing R] [Algebra ℝ R]
    (F : PrefactorizationAlgebra.{0} R (EuclideanSpace ℝ (Fin n)))
    (P : ∀ (U : Opens (EuclideanSpace ℝ (Fin n))) (p : ℤ), Set ((F.obj U).X p → ℝ))
    (τ : F.TranslationAction P) (U : Opens (EuclideanSpace ℝ (Fin n))) (p : ℤ)
    (f : ℝ → ℝ) (γ : ℝ → (F.obj U).X p) (φ : (F.obj U).X p → ℝ) (hφ : φ ∈ P U p)
    (hf : ContDiff ℝ ∞ f) (hγ : ContDiff ℝ ∞ fun t => φ (γ t)) :
    ContDiff ℝ ∞ fun t => φ (algebraMap ℝ R (f t) • γ t) := by
  have h0 : φ 0 = 0 := by simpa using τ.probe_add U p φ hφ 1 0 0
  have h : ∀ c a, φ (algebraMap ℝ R c • a) = c * φ a := fun c a => by
    simpa [h0] using τ.probe_add U p φ hφ c a 0
  simpa only [h] using hf.mul hγ

/-- The extension maps are bounded, as products with the unit. -/
theorem isScalarlyBoundedMap_extend {n : ℕ} {R : Type} [CommRing R] [Algebra ℝ R]
    {F : PrefactorizationAlgebra.{0} R (EuclideanSpace ℝ (Fin n))}
    {P : ∀ (U : Opens (EuclideanSpace ℝ (Fin n))) (p : ℤ), Set ((F.obj U).X p → ℝ)}
    (τ : F.TranslationAction P) {U V : Opens (EuclideanSpace ℝ (Fin n))} (h : U ≤ V) (p : ℤ) :
    IsScalarlyBoundedMap (fun φ : P U p => φ.1) (fun φ : P V p => φ.1) univ
      ((F.extend h).f p) := fun B _ hB => by
  have := τ.isScalarlyBounded_mul bot_le h disjoint_bot_left (zero_add p) {F.one} B
    (fun φ => ⟨|φ.1 F.one|, by simp⟩) hB
  rwa [image2_singleton_left, funext (F.one_mul h)] at this

/-- Infinitesimal translations are continuous: they respect the limits of sequences that converge
in the sense of Mackey. -/
theorem tendsto_deriv {n : ℕ} {R : Type} [CommRing R] [Algebra ℝ R]
    {F : PrefactorizationAlgebra.{0} R (EuclideanSpace ℝ (Fin n))}
    {P : ∀ (U : Opens (EuclideanSpace ℝ (Fin n))) (p : ℤ), Set ((F.obj U).X p → ℝ)}
    (τ : F.TranslationAction P) (i : Fin n) (U : Opens (EuclideanSpace ℝ (Fin n))) (p : ℤ)
    (a : (F.obj U).X p) (b : ℕ → (F.obj U).X p) (t : ℕ → ℝ)
    (hb : IsScalarlyBounded (fun φ : P U p => φ.1) (range b)) (ht : Tendsto t atTop (𝓝 0))
    (φ : (F.obj U).X p → ℝ) (hφ : φ ∈ P U p) :
    Tendsto (fun j => φ ((τ.deriv i).app U (add_zero p) (algebraMap ℝ R (t j) • b j + a))) atTop
      (𝓝 (φ ((τ.deriv i).app U (add_zero p) a))) := by
  obtain ⟨C, hC⟩ := τ.isScalarlyBoundedMap_deriv i U p _ (subset_univ _) hb ⟨φ, hφ⟩
  simp only [map_add, map_smul, τ.probe_add U p φ hφ]
  have h := ht.zero_mul_isBoundedUnder_le (g := fun j => φ ((τ.deriv i).app U (add_zero p) (b j)))
    (isBoundedUnder_of ⟨C, fun j => hC _ ⟨b j, ⟨j, rfl⟩, rfl⟩⟩)
  simpa using h.add_const (φ ((τ.deriv i).app U (add_zero p) a))

/-- **The smoothness is that of convenient vector spaces**: products of translates are smooth, with
the same derivatives, under every linear form that is bounded on the bounded sets. -/
theorem exists_contDiffOn_of_isBounded {n k : ℕ}
    {F : PrefactorizationAlgebra.{0} ℝ (EuclideanSpace ℝ (Fin n))}
    {P : ∀ (U : Opens (EuclideanSpace ℝ (Fin n))) (p : ℤ), Set ((F.obj U).X p → ℝ)}
    (τ : F.TranslationAction P) (U : Fin k → Opens (EuclideanSpace ℝ (Fin n)))
    (W : Opens (EuclideanSpace ℝ (Fin n))) {p : Fin k → ℤ} {r : ℤ} (hr : ∑ j, p j = r)
    (a : ∀ j, (F.obj (U j)).X (p j)) (ψ : (F.obj W).X r →ₗ[ℝ] ℝ)
    (hψ : ∀ B, IsScalarlyBounded (fun φ : P W r => φ.1) B → ∃ C, ∀ b ∈ B, |ψ b| ≤ C) :
    ∃ g : (Fin k → EuclideanSpace ℝ (Fin n)) → ℝ,
      (∀ x (hx : x ∈ translationDomain U W),
        g x = ψ (F.prod _ hx.1 hx.2 hr fun j => (τ.translate rfl).f (p j) (a j))) ∧
      ContDiffOn ℝ ∞ g (interior (translationDomain U W)) ∧
      ∀ x (hx : x ∈ interior (translationDomain U W)) (j : Fin k) (i : Fin n),
        fderiv ℝ g x (Pi.single j (EuclideanSpace.single i 1)) =
          ψ (F.prod _ (interior_subset hx).1 (interior_subset hx).2 hr fun l =>
            (τ.translate rfl).f (p l)
              (Function.update a j ((τ.deriv i).app (U j) (add_zero (p j)) (a j)) l)) := by
  classical
  let T (a : ∀ j, (F.obj (U j)).X (p j)) (x : Fin k → EuclideanSpace ℝ (Fin n)) :
      (F.obj W).X r :=
    if hx : x ∈ translationDomain U W then
      F.prod _ hx.1 hx.2 hr fun j => (τ.translate rfl).f (p j) (a j) else 0
  have hT (a : ∀ j, (F.obj (U j)).X (p j)) {x} (hx : x ∈ translationDomain U W) :
      T a x = F.prod _ hx.1 hx.2 hr fun j => (τ.translate rfl).f (p j) (a j) := dif_pos hx
  let δ (ji : (_ : Fin k) × Fin n) (a : ∀ j, (F.obj (U j)).X (p j)) : ∀ j, (F.obj (U j)).X (p j) :=
    Function.update a ji.1 ((τ.deriv ji.2).app (U ji.1) (add_zero (p ji.1)) (a ji.1))
  let e := Pi.basis fun _ : Fin k => (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  have he (j : Fin k) (i : Fin n) : e ⟨j, i⟩ = Pi.single j (EuclideanSpace.single i 1) := by
    simp [e, Pi.basis_apply]
  obtain ⟨hc, hd⟩ := ScalarSmoothness.contDiffOn_of_isBounded (P := P W r) (e := e)
    (T := T) (δ := δ) (ψ := ψ) (fun φ hφ => τ.probe_add W r φ hφ)
    (isOpen_interior (s := translationDomain U W)) (fun a φ hφ => by
      obtain ⟨g, hg, hg₁, hg₂⟩ := τ.smooth U W hr a φ hφ
      have hTg : EqOn (fun x => φ (T a x)) g (translationDomain U W) := fun x hx =>
        (congrArg φ (hT a hx)).trans (hg x hx).symm
      refine ⟨hg₁.congr fun x hx => hTg (interior_subset hx), fun x hx ⟨j, i⟩ => ?_⟩
      rw [(hTg.eventuallyEq_of_mem (mem_interior_iff_mem_nhds.1 hx)).fderiv_eq, he, hg₂ x hx]
      exact congrArg φ (hT _ (interior_subset hx)).symm) hψ a
  refine ⟨_, fun x hx => congrArg ψ (hT a hx), hc, fun x hx j i => ?_⟩
  rw [← he, hd x hx]
  exact congrArg ψ (hT _ (interior_subset hx))

/-- Homotopies send smooth families to smooth families, as maps of differentiable vector spaces
do. -/
theorem exists_contDiffOn_η {n k : ℕ}
    {F : PrefactorizationAlgebra.{0} ℝ (EuclideanSpace ℝ (Fin n))}
    {P : ∀ (U : Opens (EuclideanSpace ℝ (Fin n))) (p : ℤ), Set ((F.obj U).X p → ℝ)}
    {τ : F.TranslationAction P} (H : τ.TrivialisingHomotopy) (i : Fin n)
    (U : Fin k → Opens (EuclideanSpace ℝ (Fin n))) (W : Opens (EuclideanSpace ℝ (Fin n)))
    {p : Fin k → ℤ} {r s : ℤ} (hr : ∑ j, p j = r) (hs : r + -1 = s)
    (a : ∀ j, (F.obj (U j)).X (p j)) (φ : (F.obj W).X s → ℝ) (hφ : φ ∈ P W s) :
    ∃ g : (Fin k → EuclideanSpace ℝ (Fin n)) → ℝ,
      (∀ x (hx : x ∈ translationDomain U W), g x = φ ((H.η i).app W hs
        (F.prod _ hx.1 hx.2 hr fun j => (τ.translate rfl).f (p j) (a j)))) ∧
      ContDiffOn ℝ ∞ g (interior (translationDomain U W)) := by
  have h0 : φ 0 = 0 := by simpa using τ.probe_add W s φ hφ 1 0 0
  obtain ⟨g, hg, hg', -⟩ := exists_contDiffOn_of_isBounded τ U W hr a
    { toFun := fun b => φ ((H.η i).app W hs b)
      map_add' := fun b c => by
        rw [map_add]
        simpa using τ.probe_add W s φ hφ 1 ((H.η i).app W hs b) ((H.η i).app W hs c)
      map_smul' := fun c b => by
        rw [map_smul]
        simpa [h0] using τ.probe_add W s φ hφ c ((H.η i).app W hs b) 0 }
    fun B hB => (H.isScalarlyBoundedMap_η i W hs B (subset_univ _) hB ⟨φ, hφ⟩).imp
      fun C hC b hb => hC _ ⟨b, hb, rfl⟩
  exact ⟨g, hg, hg'⟩

/-- **Coordinates of bases are no differentiable structure**: on an algebra with a value of infinite
dimension no action has the coordinates of bases of the values for its linear forms. -/
theorem isEmpty_translationAction_basis {n : ℕ}
    (F : PrefactorizationAlgebra.{0} ℝ (EuclideanSpace ℝ (Fin n)))
    {ι : Opens (EuclideanSpace ℝ (Fin n)) → ℤ → Type}
    (b : ∀ U p, Module.Basis (ι U p) ℝ ((F.obj U).X p))
    (h : ∃ U p, Infinite (ι U p)) :
    IsEmpty (F.TranslationAction fun U p => range fun i => ⇑((b U p).coord i)) := by
  obtain ⟨U, p, _⟩ := h
  refine ⟨fun τ => ConvenientBasis.not_isConvenientOn (b U p) ?_⟩
  convert τ.isConvenientOn U p

/-- **Translations are bounded**: sequences moved along a linear map that is not bounded, each of
them smoothly, form no action. -/
theorem not_exists_translate_eq_slide :
    ¬∃ τ : (SequenceAlgebra.algebra Line 0 0).TranslationAction
        fun _ => SequenceAlgebra.coordinates,
      ∀ (x : Line) (U V : Opens Line) (h : translateOpens x U = V)
        (a : SequenceAlgebra.values 0), Subtype.val (show SequenceAlgebra.values 0 from
          (τ.translate h).f 0 a) = SequenceAlgebra.slide (x 0) a.1 := by
  rintro ⟨τ, h⟩
  have hB := τ.isScalarlyBoundedMap_translate (x := direction) (U := ⊥) rfl 0 _ (subset_univ _)
    SequenceAlgebra.isScalarlyBounded_peak
  refine SequenceAlgebra.not_isScalarlyBounded (p := 0) ?_ hB
  refine fun n => ⟨_, ⟨_, ⟨n, rfl⟩, rfl⟩, (congrArg
    (fun z : SequenceAlgebra.Ambient => z.2.1 0 + z.2.2 0) (h _ _ _ rfl _)).trans ?_⟩
  simp [SequenceAlgebra.slide_apply, SequenceAlgebra.drift, SequenceAlgebra.wild_apply,
    SequenceAlgebra.total_peak, SequenceAlgebra.peak_zero, SequenceAlgebra.peak_snd,
    SequenceAlgebra.step_zero, direction]

/-- **Homotopies are bounded**: on sequences in two degrees an unbounded linear map of degree `-1`
is part of no homotopy. -/
theorem not_exists_η_eq_wild (τ : (SequenceAlgebra.algebra Line 0 0).TranslationAction
      fun _ => SequenceAlgebra.coordinates) :
    ¬∃ H : τ.TrivialisingHomotopy, ∀ a : SequenceAlgebra.values 1,
      Subtype.val (show SequenceAlgebra.values 0 from
        (H.η 0).app ⊥ (by norm_num : (1 : ℤ) + -1 = 0) a) =
          (0, SequenceAlgebra.wild a.1.2.2, 0) := by
  rintro ⟨H, h⟩
  have hB := H.isScalarlyBoundedMap_η 0 ⊥ (by norm_num : (1 : ℤ) + -1 = 0)
    {a : SequenceAlgebra.values 1 | ∃ n, a.1.2.2 = (SequenceAlgebra.peak n).1.2.1} (subset_univ _)
    (SequenceAlgebra.isScalarlyBounded_iff.2 ⟨⟨0, fun a _ => by simp [(a.2.1 one_ne_zero).1]⟩,
      fun i => ((SequenceAlgebra.isScalarlyBounded_iff.1
        SequenceAlgebra.isScalarlyBounded_peak).2 i).imp fun C hC a ⟨n, hn⟩ => by
          have := hC _ ⟨n, rfl⟩
          rw [(a.2.1 one_ne_zero).2, hn]
          exact ⟨by simpa using (abs_nonneg _).trans this.1, this.1⟩⟩)
  refine SequenceAlgebra.not_isScalarlyBounded (p := 0) (fun n => ?_) hB
  let a : SequenceAlgebra.values 1 := ⟨(0, 0, (SequenceAlgebra.peak n).1.2.1),
    fun _ => ⟨rfl, rfl⟩, fun h => absurd rfl h⟩
  refine ⟨_, ⟨a, ⟨n, rfl⟩, rfl⟩,
    (congrArg (fun z : SequenceAlgebra.Ambient => z.2.1 0 + z.2.2 0) (h a)).trans ?_⟩
  simp [a, SequenceAlgebra.wild_apply, SequenceAlgebra.total_peak, SequenceAlgebra.step_zero]

/-- **Products are bounded**: an algebra of sequences with an unbounded product has no action. -/
theorem isEmpty_translationAction_unbounded_mul :
    IsEmpty ((SequenceAlgebra.algebra Line 0 1).TranslationAction
      fun _ => SequenceAlgebra.coordinates) := by
  refine ⟨fun τ => ?_⟩
  have hB := τ.isScalarlyBounded_mul (U := ⊥) (V := ⊥) (W := ⊥) le_rfl le_rfl disjoint_bot_left
    (add_zero 0) _ _ SequenceAlgebra.isScalarlyBounded_peak SequenceAlgebra.isScalarlyBounded_peak
  refine SequenceAlgebra.not_isScalarlyBounded (p := 0) ?_ hB
  refine fun n => ⟨_, ⟨_, ⟨n, rfl⟩, _, ⟨1, rfl⟩, rfl⟩, ?_⟩
  change (SequenceAlgebra.product 1 (SequenceAlgebra.peak n).1 (SequenceAlgebra.peak 1).1).2.1 0 +
    (SequenceAlgebra.product 1 (SequenceAlgebra.peak n).1 (SequenceAlgebra.peak 1).1).2.2 0 = n
  rw [SequenceAlgebra.product_apply, SequenceAlgebra.total_peak, SequenceAlgebra.total_peak]
  simp [SequenceAlgebra.step_zero, SequenceAlgebra.peak_fst]

/-- **Differentials are bounded**: a complex of sequences with an unbounded differential has no
action. -/
theorem isEmpty_translationAction_unbounded_d :
    IsEmpty ((SequenceAlgebra.algebra Line 1 0).TranslationAction
      fun _ => SequenceAlgebra.coordinates) := by
  refine ⟨fun τ => ?_⟩
  have hB := τ.isScalarlyBoundedMap_d ⊥ 0 1 _ (subset_univ _) SequenceAlgebra.isScalarlyBounded_peak
  refine SequenceAlgebra.not_isScalarlyBounded (p := 1) ?_ hB
  refine fun n => ⟨_, ⟨_, ⟨n, rfl⟩, rfl⟩, (congrArg
    (fun z : SequenceAlgebra.Ambient => z.2.1 0 + z.2.2 0)
      (SequenceAlgebra.complex_d 1 0 (SequenceAlgebra.peak n))).trans ?_⟩
  change (0 : ℝ) + (1 : ℝ) * (SequenceAlgebra.total (SequenceAlgebra.peak n).1.2.1 *
    SequenceAlgebra.step 0) = n
  rw [SequenceAlgebra.total_peak, SequenceAlgebra.step_zero]
  simp

/-- In a locally constant algebra any two balls, far apart or of different sizes, have isomorphic
cohomology. -/
theorem isLocallyConstantOnBalls_homology_iso {n : ℕ} {R : Type} [CommRing R]
    {F : PrefactorizationAlgebra.{0} R (EuclideanSpace ℝ (Fin n))}
    (hF : F.IsLocallyConstantOnBalls) (c c' : EuclideanSpace ℝ (Fin n)) (r r' : ℝ) (hr : 0 < r)
    (hr' : 0 < r') (p : ℤ) :
    Nonempty ((F.obj ⟨Metric.ball c r, Metric.isOpen_ball⟩).homology p ≅
      (F.obj ⟨Metric.ball c' r', Metric.isOpen_ball⟩).homology p) := by
  have hsub : ∀ (d : EuclideanSpace ℝ (Fin n)) (s R' : ℝ), dist d c + s ≤ R' →
      (⟨Metric.ball d s, Metric.isOpen_ball⟩ : Opens (EuclideanSpace ℝ (Fin n))) ≤
        ⟨Metric.ball c R', Metric.isOpen_ball⟩ :=
    fun d s R' h => Metric.ball_subset_ball' (by linarith)
  have hB : 0 < r + r' + dist c' c := by positivity
  have h :=
    hsub c r (r + r' + dist c' c) (by rw [dist_self]; linarith [dist_nonneg (x := c') (y := c)])
  have h' := hsub c' r' (r + r' + dist c' c) (by linarith)
  have i := hF _ _ _ _ hr hB h
  have i' := hF _ _ _ _ hr' hB h'
  exact ⟨isoOfQuasiIsoAt (F.extend h) p ≪≫ (isoOfQuasiIsoAt (F.extend h') p).symm⟩

/-- On the line the discs of local constancy are exactly the bounded open intervals. -/
theorem isLocallyConstantOnBalls_iff_intervals (F : PrefactorizationAlgebra.{0} ℝ Line) :
    F.IsLocallyConstantOnBalls ↔ ∀ (U V : Opens Line) (h : U ≤ V),
      (∃ a b, a < b ∧ (U : Set Line) = {y | a < y 0 ∧ y 0 < b}) →
      (∃ a b, a < b ∧ (V : Set Line) = {y | a < y 0 ∧ y 0 < b}) → QuasiIso (F.extend h) := by
  have hnorm : ∀ z : Line, ‖z‖ = |z 0| := fun z => by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]
  have hball : ∀ (c : Line) (r : ℝ),
      Metric.ball c r = {y : Line | c 0 - r < y 0 ∧ y 0 < c 0 + r} := fun c r => by
    ext y
    rw [Metric.mem_ball, dist_eq_norm, hnorm, abs_lt, PiLp.sub_apply]
    change _ ↔ c 0 - r < y 0 ∧ y 0 < c 0 + r
    constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith
  constructor
  · rintro hF U V h ⟨a, b, hab, hU⟩ ⟨a', b', hab', hV⟩
    have key : ∀ {a b : ℝ} {W : Opens Line}, (W : Set Line) = {y | a < y 0 ∧ y 0 < b} →
        W = ball (((a + b) / 2) • direction) ((b - a) / 2) := fun {a b W} hW => by
      refine SetLike.coe_injective (hW.trans ?_)
      change _ = Metric.ball _ _
      rw [hball]
      ext y
      simp [direction]
      constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith
    obtain rfl := key hU
    obtain rfl := key hV
    exact hF _ _ _ _ (by linarith) (by linarith) h
  · intro hF c c' r r' hr hr' h
    exact hF _ _ h ⟨c 0 - r, c 0 + r, by linarith, hball c r⟩
      ⟨c' 0 - r', c' 0 + r', by linarith, hball c' r'⟩

theorem eq_smul_direction (y : Line) : y = y 0 • direction := by
  ext i; simp [Subsingleton.elim i 0, direction]

theorem dist_line (y c : Line) : dist y c = |y 0 - c 0| := by
  rw [dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs,
    Real.sqrt_sq_eq_abs, PiLp.sub_apply]

/-- A function of the real coordinate. -/
def ofReal (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) : smooth :=
  ⟨fun y => f (y 0), hf.comp (EuclideanSpace.proj (0 : Fin 1) : Line →L[ℝ] ℝ).contDiff⟩

theorem hasDerivAt_line (f : smooth) (t : ℝ) :
    HasDerivAt (fun s : ℝ => (f : Line → ℝ) (s • direction))
      ((CompactFunctions.slope f : Line → ℝ) (t • direction)) t := by
  have h := (differentiable_coe f (t • direction)).hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_id t).smul_const direction)
  simpa [CompactFunctions.slope, Function.comp_def] using h

theorem continuous_line (f : smooth) : Continuous fun s : ℝ => (f : Line → ℝ) (s • direction) :=
  (contDiff_coe f).continuous.comp (continuous_id.smul continuous_const)

/-- A compactly supported primitive of a function supported in a ball is supported there. -/
theorem isSupportedIn_of_slope {c : Line} {r : ℝ} {f : smooth}
    (hf : HasCompactSupport (f : Line → ℝ))
    (hs : IsSupportedIn (ball c r) (CompactFunctions.slope f)) : IsSupportedIn (ball c r) f := by
  obtain ⟨r', hr', hsub⟩ := exists_lt_subset_ball (isClosed_tsupport _) hs.2
  obtain ⟨M, hM⟩ := hf.isCompact.isBounded.subset_ball c
  refine ⟨hf, (closure_minimal (fun y hy => ?_) Metric.isClosed_closedBall).trans
    (Metric.closedBall_subset_ball hr')⟩
  by_contra hy'
  rw [Metric.mem_closedBall, not_le] at hy'
  refine hy ?_
  have key : ∀ a b : ℝ, (∀ s ∈ uIcc a b, ¬ |s - c 0| < r') →
      (f : Line → ℝ) (a • direction) = (f : Line → ℝ) (b • direction) := fun a b h => by
    have h0 : ∀ s ∈ uIcc a b, (CompactFunctions.slope f : Line → ℝ) (s • direction) = 0 :=
      fun s hs' => image_eq_zero_of_notMem_tsupport fun hm => h s hs' (by
        simpa [dist_line, direction] using hsub hm)
    have := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hasDerivAt_line f s)
      ((continuous_line (CompactFunctions.slope f)).intervalIntegrable a b)
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) h0] at this
    simp at this
    linarith
  have habs : r' < |y 0 - c 0| := by rwa [dist_line] at hy'
  have hout : ∀ s : ℝ, M ≤ |s - c 0| → (f : Line → ℝ) (s • direction) = 0 := fun s hs' =>
    image_eq_zero_of_notMem_tsupport fun hm => by
      have := hM hm
      simp [dist_line, direction] at this
      linarith
  rw [eq_smul_direction y]
  rcases le_or_gt (c 0) (y 0) with h | h
  · rw [abs_of_nonneg (by linarith)] at habs
    rw [key (y 0) (max (y 0) (c 0 + M)) fun s hs' => by
      rw [uIcc_of_le (le_max_left _ _)] at hs'
      have := hs'.1
      have := le_abs_self (s - c 0)
      linarith]
    refine hout _ ?_
    have := le_max_right (y 0) (c 0 + M)
    have := le_abs_self (max (y 0) (c 0 + M) - c 0)
    linarith
  · rw [abs_of_neg (by linarith)] at habs
    rw [key (y 0) (min (y 0) (c 0 - M)) fun s hs' => by
      rw [uIcc_of_ge (min_le_left _ _)] at hs'
      have := hs'.2
      have := neg_abs_le (s - c 0)
      linarith]
    refine hout _ ?_
    have := min_le_right (y 0) (c 0 - M)
    have := neg_abs_le (min (y 0) (c 0 - M) - c 0)
    linarith

/-- The integral over a ball. -/
def total (c : Line) (r : ℝ) (f : smooth) : ℝ :=
  ∫ s in (c 0 - r)..(c 0 + r), (f : Line → ℝ) (s • direction)

/-- A function supported in a ball, of integral zero, has a primitive supported there. -/
theorem exists_primitive {c : Line} {r : ℝ} {g : smooth} (hg : IsSupportedIn (ball c r) g)
    (h0 : total c r g = 0) : ∃ h : smooth, CompactFunctions.slope h = g ∧
      IsSupportedIn (ball c r) h := by
  set F : ℝ → ℝ := fun t => ∫ s in (c 0 - r)..t, (g : Line → ℝ) (s • direction) with hF
  have hd : ∀ t, HasDerivAt F ((g : Line → ℝ) (t • direction)) t :=
    fun t => ((continuous_line g).integral_hasStrictDerivAt (c 0 - r) t).hasDerivAt
  have hs : ContDiff ℝ ∞ F := contDiff_infty_iff_deriv.2 ⟨fun t => (hd t).differentiableAt, by
    rw [show deriv F = fun t => (g : Line → ℝ) (t • direction) from funext fun t => (hd t).deriv]
    exact (contDiff_coe g).comp (contDiff_id.smul contDiff_const)⟩
  have hsl : CompactFunctions.slope (ofReal F hs) = g := by
    ext y
    have h := (hd (y 0)).hasFDerivAt.comp y
      (EuclideanSpace.proj (0 : Fin 1) : Line →L[ℝ] ℝ).hasFDerivAt
    change fderiv ℝ (F ∘ (EuclideanSpace.proj (0 : Fin 1) : Line →L[ℝ] ℝ)) y direction = _
    rw [h.fderiv]
    conv_rhs => rw [eq_smul_direction y]
    simp [direction]
  obtain ⟨r', hr', hsub⟩ := exists_lt_subset_ball (isClosed_tsupport _) hg.2
  have hz : ∀ a b : ℝ, (∀ s ∈ uIcc a b, ¬ |s - c 0| < r') →
      ∫ s in a..b, (g : Line → ℝ) (s • direction) = 0 := fun a b h => by
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun s hs' =>
      image_eq_zero_of_notMem_tsupport fun hm => h s hs' (by
        simpa [dist_line, direction] using hsub hm)]
    simp
  have hc : HasCompactSupport (ofReal F hs : Line → ℝ) := by
    refine HasCompactSupport.intro (isCompact_closedBall c (max r r')) fun y hy => ?_
    rw [Metric.mem_closedBall, dist_line, not_le] at hy
    have hy₁ := (le_max_left r r').trans_lt hy
    have hy₂ := (le_max_right r r').trans_lt hy
    change F (y 0) = 0
    rcases le_or_gt (c 0) (y 0) with h | h
    · rw [abs_of_nonneg (by linarith)] at hy₁ hy₂
      rw [hF]
      simp only
      rw [← intervalIntegral.integral_add_adjacent_intervals
        ((continuous_line g).intervalIntegrable (c 0 - r) (c 0 + r))
        ((continuous_line g).intervalIntegrable (c 0 + r) (y 0)), hz (c 0 + r) (y 0) fun s hs' => by
          rw [uIcc_of_le (by linarith)] at hs'
          have := hs'.1
          have := le_abs_self (s - c 0)
          linarith]
      simpa [total] using h0
    · rw [abs_of_neg (by linarith)] at hy₁ hy₂
      exact hz _ _ fun s hs' => by
        rw [uIcc_of_ge (by linarith)] at hs'
        have := hs'.2
        have := neg_abs_le (s - c 0)
        linarith
  exact ⟨_, hsl, isSupportedIn_of_slope hc (by rwa [hsl])⟩

theorem exists_total_ne_zero (c c' : Line) (r r' : ℝ) (hr : 0 < r) (hr' : 0 < r')
    (h : ball c r ≤ ball c' r') : ∃ ρ : smooth, IsSupportedIn (ball c r) ρ ∧ total c' r' ρ = 1 := by
  let b : ContDiffBump (c 0) := ⟨r / 4, r / 2, by linarith, by linarith⟩
  let ρ₀ : smooth := ofReal b b.contDiff
  have hρ : IsSupportedIn (ball c r) ρ₀ := by
    have hv : ∀ y : Line, r / 2 ≤ |y 0 - c 0| → (ρ₀ : Line → ℝ) y = 0 := fun y hy =>
      b.zero_of_le_dist (by rwa [Real.dist_eq])
    refine ⟨HasCompactSupport.intro (isCompact_closedBall c (r / 2)) fun y hy => hv y ?_, ?_⟩
    · rw [Metric.mem_closedBall, dist_line, not_le] at hy
      exact hy.le
    · refine (closure_minimal (fun y hy => ?_) Metric.isClosed_closedBall).trans
        (Metric.closedBall_subset_ball (show r / 2 < r by linarith))
      rw [Metric.mem_closedBall, dist_line]
      exact le_of_not_ge fun h' => hy (hv y h')
  have hc : c 0 ∈ Icc (c' 0 - r') (c' 0 + r') := by
    have := (dist_line c c') ▸ Metric.mem_ball.1 (h (Metric.mem_ball_self hr))
    rw [abs_lt] at this
    constructor <;> linarith
  have hpos : 0 < total c' r' ρ₀ := by
    refine intervalIntegral.integral_pos (by linarith) (continuous_line ρ₀).continuousOn
      (fun s _ => b.nonneg) ⟨c 0, hc, ?_⟩
    change 0 < b (((c 0) • direction : Line) 0)
    rw [← eq_smul_direction]
    exact b.pos_of_mem_ball (Metric.mem_ball_self b.rOut_pos)
  refine ⟨(total c' r' ρ₀)⁻¹ • ρ₀, hρ.smul _, ?_⟩
  unfold total
  simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, intervalIntegral.integral_const_mul]
  exact inv_mul_cancel₀ hpos.ne'

/-- Topological mechanics is locally constant: its inclusions of intervals are
quasi-isomorphisms. -/
theorem topologicalMechanics_isLocallyConstantOnBalls :
    (data 1).algebra.IsLocallyConstantOnBalls := by
  intro c c' r r' hr hr' h
  rw [CochainComplex.quasiIso_iff_relativeBoundary]
  intro k n m o hk hn hm x y hx hxy
  let x₀ : values (ball c r) m := x
  let y₀ : values (ball c' r') n := y
  have e : x₀.1 + differential 1 y₀.1 = 0 := by
    rw [← complex_d_apply 1 _ hn y₀]
    exact congrArg (fun z : values (ball c' r') m => z.1) hxy
  have e₁ : x₀.1.1 = 0 := by simpa [differential] using congrArg Prod.fst e
  have e₂ : x₀.1.2.1 = 0 := by simpa [differential] using congrArg (fun z : Ambient => z.2.1) e
  have e₃ : x₀.1.2.2 + CompactFunctions.slope y₀.1.2.1 = 0 := by
    simpa [differential] using congrArg (fun z : Ambient => z.2.2) e
  have hd : ∀ (U : Opens Line) {p q : ℤ} (hpq : p + 1 = q) (a : values U p) (z : values U q),
      differential 1 a.1 = z.1 → ((data 1).algebra.obj U).d p q a = z :=
    fun U p q hpq a z hz => Subtype.ext ((complex_d_apply 1 U hpq a).trans hz)
  by_cases h0 : n = 0
  · subst h0
    have hs : IsSupportedIn (ball c r) (CompactFunctions.slope y₀.1.2.1) := by
      rw [eq_neg_of_add_eq_zero_right e₃]
      exact x₀.2.2.2.2.neg
    let x' : values (ball c r) 0 := ⟨y₀.1, y₀.2.1, y₀.2.2.1,
      isSupportedIn_of_slope y₀.2.2.2.1.1 hs, by rw [y₀.2.2.1 (by omega)]; exact .zero _⟩
    refine ⟨x', 0, hd _ hn x' (-x₀) ?_, ?_⟩
    · exact eq_neg_of_add_eq_zero_right e
    · rw [map_zero, add_zero]
      rfl
  · have hy2 : y₀.1.2.1 = 0 := (y₀.2.1 h0).2
    rw [hy2, map_zero, add_zero] at e₃
    have hx0 : x₀ = 0 := Subtype.ext (Prod.ext e₁ (Prod.ext e₂ e₃))
    by_cases h1 : n = 1
    · subst h1
      obtain rfl : k = 0 := by omega
      obtain ⟨ρ, hρ, hρ1⟩ := exists_total_ne_zero c c' r r' hr hr' h
      set w := y₀.1.2.2 with hw
      have hρ' : IsSupportedIn (ball c' r') ρ := ⟨hρ.1, hρ.2.trans h⟩
      obtain ⟨f, hf, hfs⟩ := exists_primitive (c := c') (r := r') (g := w + (-total c' r' w) • ρ)
        (y₀.2.2.2.2.add (hρ'.smul _)) (by
          unfold total at hρ1 ⊢
          simp only [Submodule.coe_add, Submodule.coe_smul, Pi.add_apply, Pi.smul_apply,
            smul_eq_mul]
          rw [intervalIntegral.integral_add ((continuous_line w).intervalIntegrable _ _)
            (((continuous_line ρ).intervalIntegrable _ _).const_mul _),
            intervalIntegral.integral_const_mul, hρ1]
          ring)
      let x' : values (ball c r) 1 := ⟨(0, 0, total c' r' w • ρ), fun _ => ⟨rfl, rfl⟩,
        fun hne => absurd rfl hne, IsSupportedIn.zero _, hρ.smul _⟩
      let y' : values (ball c' r') 0 := ⟨(0, f, 0), fun hne => absurd rfl hne, fun _ => rfl,
        hfs, IsSupportedIn.zero _⟩
      refine ⟨x', y', hd _ hn x' (-x₀) (by rw [hx0]; simp [differential, x']), ?_⟩
      refine Subtype.ext ?_
      change x'.1 + Subtype.val (show values (ball c' r') 1 from
        ((data 1).algebra.obj (ball c' r')).d 0 1 y') = y₀.1
      rw [complex_d_apply 1 _ hk y']
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · simpa [differential, x'] using (y₀.2.1 h0).1.symm
      · simpa [differential, x'] using hy2.symm
      · simp [differential, x', y', hf, hw]
        module
    · have hy0 : y₀ = 0 := Subtype.ext (Prod.ext (y₀.2.1 h0).1 (Prod.ext hy2 (y₀.2.2.1 h1)))
      refine ⟨0, 0, ?_, ?_⟩
      · rw [map_zero]
        exact (neg_eq_zero.2 hx0).symm
      · rw [map_zero, map_zero, add_zero]
        exact hy0.symm

/-- In topological mechanics the map of two intervals is a quasi-isomorphism, not bijective. -/
theorem topologicalMechanics_extend_not_surjective :
    ¬ Function.Surjective (((data 1).algebra.extend
      (show ball 0 1 ≤ ball 0 3 from Metric.ball_subset_ball (by norm_num))).f 0) := by
  intro hsurj
  obtain ⟨b, hb⟩ := hsurj (⟨_, bumpFunction_mem 3 (by norm_num)⟩ : values (ball 0 3) 0)
  have hb' : (b : values (ball 0 1) 0).1.2.1 = bumpFunction :=
    congrArg (fun z : values (ball 0 3) 0 => z.1.2.1) hb
  have hs := (b : values (ball 0 1) 0).2.2.2.1.2
  rw [hb'] at hs
  have h1 : (3 / 2 : ℝ) • direction ∈ tsupport (bumpFunction : Line → ℝ) := by
    rw [bumpFunction, bump.tsupport_eq]
    simp [bump, direction, norm_smul]
    norm_num
  have := hs h1
  simp [ball, direction, norm_smul] at this
  norm_num at this

/-- For finite dimensional values the smoothness asked is the usual one: in any coordinates the
product of translates is a smooth map of the translations, with the derivations for partial
derivatives. -/
theorem smooth_finiteDimensional {n k d : ℕ}
    {F : PrefactorizationAlgebra.{0} ℝ (EuclideanSpace ℝ (Fin n))}
    {P : ∀ (U : Opens (EuclideanSpace ℝ (Fin n))) (p : ℤ), Set ((F.obj U).X p → ℝ)}
    (τ : F.TranslationAction P) (U : Fin k → Opens (EuclideanSpace ℝ (Fin n)))
    (W : Opens (EuclideanSpace ℝ (Fin n))) {p : Fin k → ℤ} {r : ℤ} (hr : ∑ j, p j = r)
    (e : (F.obj W).X r ≃ₗ[ℝ] (Fin d → ℝ))
    (a : ∀ j, (F.obj (U j)).X (p j)) :
    ∃ g : (Fin k → EuclideanSpace ℝ (Fin n)) → (Fin d → ℝ),
      (∀ x (hx : x ∈ translationDomain U W),
        g x = e (F.prod _ hx.1 hx.2 hr fun j => (τ.translate rfl).f (p j) (a j))) ∧
      ContDiffOn ℝ ∞ g (interior (translationDomain U W)) ∧
      ∀ x (hx : x ∈ interior (translationDomain U W)) (j : Fin k) (i : Fin n),
        fderiv ℝ g x (Pi.single j (EuclideanSpace.single i 1)) =
          e (F.prod _ (interior_subset hx).1 (interior_subset hx).2 hr fun l =>
            (τ.translate rfl).f (p l)
              (Function.update a j ((τ.deriv i).app (U j) (add_zero (p j)) (a j)) l)) := by
  let V := (F.obj W).X r
  have lin : ∀ φ ∈ P W r, IsLinearMap ℝ φ := fun φ hφ =>
    have h0 : φ 0 = 0 := by simpa using τ.probe_add W r φ hφ 1 0 0
    ⟨fun a b => by simpa using τ.probe_add W r φ hφ 1 a b,
      fun c a => by simpa [h0] using τ.probe_add W r φ hφ c a 0⟩
  have : FiniteDimensional ℝ V := LinearEquiv.finiteDimensional e.symm
  let S : Set (Module.Dual ℝ V) := {f | ⇑f ∈ P W r}
  have hS : Submodule.span ℝ S = ⊤ := by
    have hco : (Submodule.span ℝ S).dualCoannihilator = ⊥ := by
      refine (Submodule.eq_bot_iff _).2 fun v hv => τ.separating W r v 0 fun φ hφ => ?_
      rw [Submodule.mem_dualCoannihilator] at hv
      have := hv ((lin φ hφ).mk' φ) (Submodule.subset_span (show φ ∈ P W r from hφ))
      simpa [(lin φ hφ).map_zero] using this
    rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := Submodule.span ℝ S), hco,
      Submodule.dualAnnihilator_bot]
  have key : ∀ f ∈ Submodule.span ℝ S, ∃ g : (Fin k → EuclideanSpace ℝ (Fin n)) → ℝ,
      (∀ x (hx : x ∈ translationDomain U W),
        g x = f (F.prod _ hx.1 hx.2 hr fun j => (τ.translate rfl).f (p j) (a j))) ∧
      ContDiffOn ℝ ∞ g (interior (translationDomain U W)) ∧
      ∀ x (hx : x ∈ interior (translationDomain U W)) (j : Fin k) (i : Fin n),
        fderiv ℝ g x (Pi.single j (EuclideanSpace.single i 1)) =
          f (F.prod _ (interior_subset hx).1 (interior_subset hx).2 hr fun l =>
            (τ.translate rfl).f (p l)
              (Function.update a j ((τ.deriv i).app (U j) (add_zero (p j)) (a j)) l)) := by
    intro f hf
    induction hf using Submodule.span_induction with
    | mem f hf => exact τ.smooth U W hr a _ hf
    | zero => exact ⟨fun _ => 0, fun x hx => rfl, contDiffOn_const, fun x hx j i => by simp⟩
    | add f f' _ _ ih ih' =>
      obtain ⟨g, hg, hg₁, hg₂⟩ := ih
      obtain ⟨g', hg', hg₁', hg₂'⟩ := ih'
      refine ⟨g + g', fun x hx => by simp [hg x hx, hg' x hx], hg₁.add hg₁', fun x hx j i => ?_⟩
      have hd : DifferentiableAt ℝ g x := (hg₁.contDiffAt
        (isOpen_interior.mem_nhds hx)).differentiableAt (by simp)
      have hd' : DifferentiableAt ℝ g' x := (hg₁'.contDiffAt
        (isOpen_interior.mem_nhds hx)).differentiableAt (by simp)
      rw [fderiv_add hd hd', add_apply, hg₂ x hx j i, hg₂' x hx j i,
        LinearMap.add_apply]
    | smul c f _ ih =>
      obtain ⟨g, hg, hg₁, hg₂⟩ := ih
      refine ⟨c • g, fun x hx => by simp [hg x hx], hg₁.const_smul c, fun x hx j i => ?_⟩
      have hd : DifferentiableAt ℝ g x := (hg₁.contDiffAt
        (isOpen_interior.mem_nhds hx)).differentiableAt (by simp)
      rw [fderiv_const_smul hd, smul_apply, hg₂ x hx j i, LinearMap.smul_apply]
  choose g hg hg₁ hg₂ using fun l : Fin d =>
    key ((LinearMap.proj l).comp e.toLinearMap) (by rw [hS]; trivial)
  refine ⟨fun x l => g l x, fun x hx => funext fun l => hg l x hx, contDiffOn_pi.2 hg₁,
    fun x hx j i => funext fun l => ?_⟩
  rw [fderiv_pi fun l => ((hg₁ l).contDiffAt (isOpen_interior.mem_nhds hx)).differentiableAt
    (by simp)]
  exact hg₂ l x hx j i

/-- An algebra on the real line, read on `EuclideanSpace ℝ (Fin 1)`. -/
def onLine (F : PrefactorizationAlgebra.{0} ℝ ℝ) : PrefactorizationAlgebra.{0} ℝ Line :=
  let t : Opens Line → Opens ℝ := fun U =>
    ⟨(fun s : ℝ => s • direction) ⁻¹' U, U.isOpen.preimage (continuous_id.smul continuous_const)⟩
  have hm : ∀ {U V : Opens Line}, U ≤ V → t U ≤ t V := fun h s hs => h hs
  have hd : ∀ {U V : Opens Line}, Disjoint U V → Disjoint (t U) (t V) := fun {U V} h => by
    rw [disjoint_iff] at h ⊢
    ext s
    simpa [t] using fun hU hV => (by
      have : s • direction ∈ U ⊓ V := ⟨hU, hV⟩
      rw [h] at this
      exact this : False)
  { obj := fun U => F.obj (t U)
    extend := fun h => F.extend (hm h)
    extend_refl := fun U => F.extend_refl (t U)
    extend_trans := fun h h' => F.extend_trans (hm h) (hm h')
    mul := fun {U V W} hU hV h {p q r} hr => F.mul (hm hU) (hm hV) (hd h) hr
    one := F.one
    d_mul := fun {U V W} hU hV h {p q r} hr a b => F.d_mul (hm hU) (hm hV) (hd h) hr a b
    extend_mul := fun {U V W W'} hU hV h hW {p q r} hr a b =>
      F.extend_mul (hm hU) (hm hV) (hd h) (hm hW) hr a b
    mul_extend := fun {U' U V' V W} hU' hV' hU hV h {p q r} hr a b =>
      F.mul_extend (hm hU') (hm hV') (hm hU) (hm hV) (hd h) hr a b
    mul_comm := fun {U V W} hU hV h {p q r} hr a b => F.mul_comm (hm hU) (hm hV) (hd h) hr a b
    mul_assoc := fun {U V W S S' T} hU hV h₁ hV' hW h₂ hS hW' h₃ hU₂ hS' h₄ {p q r pq qr t'} hpq
      hqr ht a b c =>
      F.mul_assoc (hm hU) (hm hV) (hd h₁) (hm hV') (hm hW) (hd h₂) (hm hS) (hm hW') (hd h₃)
        (hm hU₂) (hm hS') (hd h₄) hpq hqr ht a b c
    one_mul := fun {U W} hU {p} a => F.one_mul (hm hU) a }

/-- A monoid algebra, commutative or not, gives a locally constant algebra on the line. -/
theorem monoidAlgebra_isLocallyConstantOnBalls (G : Type) [Monoid G] :
    (onLine (MonoidLine.algebra G)).IsLocallyConstantOnBalls := by
  intro c c' r r' hr hr' h
  let t : ∀ (c : Line) (r : ℝ), Opens ℝ := fun c r =>
    ⟨(fun s : ℝ => s • direction) ⁻¹' Metric.ball c r,
      Metric.isOpen_ball.preimage (continuous_id.smul continuous_const)⟩
  have ht : ∀ (c : Line) (r : ℝ), t c r = Sanity.interval (c 0 - r) (c 0 + r) := fun c r => by
    ext s
    simp only [t, Sanity.interval, Opens.coe_mk, mem_preimage, Metric.mem_ball, mem_Ioo]
    rw [dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs,
      Real.sqrt_sq_eq_abs, PiLp.sub_apply, abs_lt]
    simp [direction]
    constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith
  have main : ∀ (a b a' b' : ℝ), a < b → a' < b' → ∀ (T T' : Opens ℝ) (hT : T = Sanity.interval a b)
      (hT' : T' = Sanity.interval a' b') (hle : T ≤ T'),
      QuasiIso ((MonoidLine.algebra G).extend hle) := by
    rintro a b a' b' hab hab' T T' rfl rfl hle
    have hb : Function.Bijective (MonoidLine.Class.extend (G := G) hle) := by
      have : ∀ x, Sanity.classEquiv hab' (MonoidLine.Class.extend hle x) =
          Sanity.classEquiv (G := G) hab x := fun x => by
        obtain ⟨g, rfl⟩ := (Sanity.classEquiv hab).symm.surjective x
        rw [Equiv.apply_symm_apply]
        change (MonoidLine.Config.extend hle (Sanity.point hab g)).value a' b' = g
        unfold MonoidLine.Config.value
        simp only [MonoidLine.Config.extend]
        rw [Finset.filter_true_of_mem fun s hs => by
          have hm := hle ((Sanity.point hab g).points_mem s hs)
          exact ⟨EReal.coe_lt_coe_iff.2 hm.1, EReal.coe_lt_coe_iff.2 hm.2⟩]
        simp [MonoidLine.word, Sanity.point]
      rw [show (MonoidLine.Class.extend (G := G) hle) =
        (Sanity.classEquiv hab').symm ∘ Sanity.classEquiv hab from funext fun x =>
          ((Sanity.classEquiv hab').eq_symm_apply).2 (this x)]
      exact (Equiv.bijective _).comp (Equiv.bijective _)
    have hi : ∀ p, IsIso (((MonoidLine.algebra G).extend hle).f p) := fun p => by
      refine (ConcreteCategory.isIso_iff_bijective _).2 ⟨fun x y hxy => Subtype.ext ?_, fun y => ?_⟩
      · exact Finsupp.mapDomain_injective hb.1 (congrArg Subtype.val hxy)
      · obtain ⟨z, hz⟩ := Finsupp.mapDomain_surjective hb.2 y.1
        refine ⟨⟨z, fun hp => Finsupp.mapDomain_injective hb.1 ?_⟩, Subtype.ext hz⟩
        rw [hz, y.2 hp, Finsupp.mapDomain_zero]
    have : IsIso ((MonoidLine.algebra G).extend hle) :=
      HomologicalComplex.Hom.isIso_of_components _
    infer_instance
  exact main _ _ _ _ (by linarith) (by linarith) (t c r) (t c' r') (ht c r) (ht c' r')
    fun s hs => h hs

end

end PrefactorizationAlgebra.TranslationSanity
