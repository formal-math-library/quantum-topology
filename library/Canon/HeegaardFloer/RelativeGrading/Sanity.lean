/-
Tests for the relative grading of Heegaard Floer homology.
-/
import Canon.HeegaardFloer.Invariance.Sanity
import Canon.HeegaardFloer.RelativeGrading
import Canon.HeegaardFloer.RelativeGrading.Witnesses.ChernNumbers
import Canon.HeegaardFloer.RelativeGrading.Witnesses.LineDiagrams
import Canon.Lemmas.ComplementaryLemmas.RelativeGrading.WaveLoops
import Canon.Lemmas.FloerTheory.HatBoundary.LensGenerators
import Canon.Lemmas.FloerAnalysis.CLS.Juxtaposition
import Canon.Lemmas.FloerAnalysis.CLS.MaslovSplice
import Canon.Lemmas.FloerAnalysis.CLS.MultiplicityExistence
import Canon.Lemmas.FloerAnalysis.Diagram.SphereLoop
import Canon.Lemmas.HeegaardFloer.ComplexTransport
import Canon.Lemmas.HeegaardFloer.TorusMultiplicity
import Canon.Lemmas.StatementNotions.LensInvolution.ConjugateClass
import Canon.Manifold3.OrientedLensSpace.Sanity
import Canon.Models.FloerAnalysis.SineBigon
import Canon.Models.FloerAnalysis.SphereCircleFingerData
import Canon.Models.FurtherNotions.LensField.CompatibleField

/-!
# Tests for the relative grading

* With zero differential the class of a basis element lies in the piece of its degree and in no
  other, a basis element that is no cycle contributes nothing, and equal shifts of all pieces are
  the only freedom of a relatively graded isomorphism.
* The classes of the cycles of one degree make the homology a direct sum when the differential
  lowers the degree by one, and `U` of degree `-2` lowers the degree of a class by two.
* Being isomorphic as relatively graded modules is reflexive, symmetric and transitive, and one
  shift serves all degrees.
* In the bigon model the grading drops from `-1` to `1` by `1 - 2 n`, `n` the multiplicity of the
  bigon at the basepoint.
* No free module over `F₂[U]` is a plus homology.
* A relative grading makes the differential of every flavour lower the degree by one, with the
  degrees of `CF^∞` differing by `gr(x, y) + 2 i - 2 j`, and `U` lowers the degree of a class by
  two; between a meridian and a sine wave on the torus, and in the diagram of `S² × S¹` on them, no
  constant is a relative grading.
* With the basepoint in a bigon the diagram of `S² × S¹` has indeterminacy two, and the pieces of
  its groups depend on the parity of the degree.
* Between two great circles of the Riemann sphere the indeterminacy is two with the basepoint
  outside, even with it inside, and the grading modulo two tells the two crossings apart.
* In every diagram a class has one Maslov index, whatever the trivialisation, and one multiplicity
  at the basepoint, `μ - 2 n` is independent of the class modulo the indeterminacy, and every set
  of generators has a relative grading.
* On a manifold with a positive frame the index of a periodic class is the value of `c₁(s)` on its
  domain, so the indeterminacy is `gcd ⟨c₁(s), ξ⟩` over `ξ ∈ H₂(Y; ℤ)` and the same for every
  diagram.
* In the standard diagram of the sphere every function is a relative grading, the pair `[x, i]`
  has degree `M x + 2 i`, and the sphere has a relatively graded `HF⁺` in each structure, a tower
  with `U` non-zero and one piece in every second degree.
* The lens space `L(p, 1)` has `p` structures with a single tower each.
-/

namespace HeegaardFloer

namespace RelativeGradingSanity

open scoped Manifold ContDiff Polynomial
open Polynomial FlavourSanity

section Algebra

variable {R : Type*} [CommRing R] {B : Type*}

theorem zero_comm : (0 : Module.End R (B →₀ R)) * 0 = 0 * 0 := rfl

/-- With zero differential the classes of degree `k` are those supported in degree `k`. -/
theorem cls_mem_homologyPiece_iff {U : Module.End R (B →₀ R)} (gr : B → ℤ) (k : ℤ) (v : B →₀ R) :
    cls (show U * 0 = 0 * U by rw [mul_zero, zero_mul]) v (LinearMap.zero_apply v) ∈
        homologyPiece U 0 gr k ↔
      v ∈ Finsupp.supported R R {b | gr b = k} := by
  have h : U * 0 = 0 * U := by rw [mul_zero, zero_mul]
  constructor
  · intro hv
    suffices ∀ c ∈ homologyPiece U 0 gr k, ∀ w, c = cls h w (LinearMap.zero_apply w) →
        w ∈ Finsupp.supported R R {b | gr b = k} from this _ hv v rfl
    intro c hc
    induction hc using AddSubgroup.closure_induction with
    | mem x hx =>
      obtain ⟨⟨a, ha⟩, hs, rfl⟩ := hx
      intro w hw
      obtain ⟨a, rfl⟩ := (Module.AEval'.of U).surjective a
      have h0 : a - w = 0 := by
        have he : cls h (a - w) (LinearMap.zero_apply _) = 0 := by
          have e : cls h (a - w) (LinearMap.zero_apply _) =
              cls h a (LinearMap.zero_apply _) - cls h w (LinearMap.zero_apply _) :=
            (congrArg Submodule.Quotient.mk (Subtype.ext (map_sub _ a w))).trans
              (Submodule.Quotient.mk_sub _)
          rw [e, ← hw]
          exact sub_self _
        obtain ⟨u, hu⟩ := (cls_eq_zero_iff h _ _).1 he
        exact hu.symm
      rw [← sub_eq_zero.1 h0]
      simpa using hs
    | zero =>
      intro w hw
      obtain ⟨u, rfl⟩ := (cls_eq_zero_iff h w _).1 hw.symm
      exact zero_mem _
    | add x y _ _ hx hy =>
      intro w hw
      obtain ⟨⟨a, ha⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      obtain ⟨a, rfl⟩ := (Module.AEval'.of U).surjective a
      have hb : y = cls h (w - a) (LinearMap.zero_apply _) := by
        have e : cls h (w - a) (LinearMap.zero_apply _) =
            cls h w (LinearMap.zero_apply _) - cls h a (LinearMap.zero_apply _) :=
          (congrArg Submodule.Quotient.mk (Subtype.ext (map_sub _ w a))).trans
            (Submodule.Quotient.mk_sub _)
        rw [e, ← hw]
        exact (add_sub_cancel_left _ _).symm
      simpa using add_mem (hx a rfl) (hy _ hb)
    | neg x _ hx =>
      intro w hw
      have hn : x = cls h (-w) (LinearMap.zero_apply _) := by
        have e : cls h (-w) (LinearMap.zero_apply _) = -cls h w (LinearMap.zero_apply _) :=
          (congrArg Submodule.Quotient.mk (Subtype.ext (map_neg _ w))).trans
            (Submodule.Quotient.mk_neg _)
        rw [e, ← hw, neg_neg]
      simpa using neg_mem (hx _ hn)
  · intro hv
    exact AddSubgroup.subset_closure ⟨⟨Module.AEval'.of U v, _⟩, by simpa using hv, rfl⟩

/-- The degrees of the two basis elements. -/
def boolDegree : Bool → ℤ := fun b => if b then 1 else 0

/-- The class of the element of degree zero is in the piece zero and not in the piece one, and
the class of the element of degree one the other way round. -/
theorem mem_homologyPiece_bool :
    (cls zero_comm (Finsupp.single false (1 : ZMod 2)) (LinearMap.zero_apply _) ∈
        homologyPiece (0 : Module.End (ZMod 2) (Bool →₀ ZMod 2)) 0 boolDegree 0 ∧
      cls zero_comm (Finsupp.single false (1 : ZMod 2)) (LinearMap.zero_apply _) ∉
        homologyPiece (0 : Module.End (ZMod 2) (Bool →₀ ZMod 2)) 0 boolDegree 1) ∧
    (cls zero_comm (Finsupp.single true (1 : ZMod 2)) (LinearMap.zero_apply _) ∈
        homologyPiece (0 : Module.End (ZMod 2) (Bool →₀ ZMod 2)) 0 boolDegree 1 ∧
      cls zero_comm (Finsupp.single true (1 : ZMod 2)) (LinearMap.zero_apply _) ∉
        homologyPiece (0 : Module.End (ZMod 2) (Bool →₀ ZMod 2)) 0 boolDegree 0) := by
  simp [cls_mem_homologyPiece_iff, Finsupp.mem_supported, boolDegree]

/-- The class of the basis element of degree one, with zero `U` and differential, is in the piece
one. -/
theorem mem_homologyPiece_single_true :
    (Submodule.Quotient.mk
        (⟨Module.AEval'.of (0 : Module.End (ZMod 2) (Bool →₀ ZMod 2))
          (Finsupp.single true (1 : ZMod 2)), fun _ => LinearMap.zero_apply _⟩ :
          ↥(stableCycles (0 : Module.End (ZMod 2) (Bool →₀ ZMod 2)) 0)) : polynomialHomology
        (0 : Module.End (ZMod 2) (Bool →₀ ZMod 2)) 0) ∈
      homologyPiece (0 : Module.End (ZMod 2) (Bool →₀ ZMod 2)) 0
        (fun b => if b then 1 else 0) 1 :=
  mem_homologyPiece_bool.2.1

/-- A basis element that is no cycle gives no class. -/
theorem homologyPiece_arrow_eq_bot :
    homologyPiece (0 : Module.End (ZMod 2) (Bool →₀ ZMod 2))
      (Finsupp.linearCombination (ZMod 2) fun b : Bool =>
        if b then Finsupp.single false 1 else 0) boolDegree 1 = ⊥ := by
  refine eq_bot_iff.2 ((AddSubgroup.closure_le _).2 ?_)
  rintro _ ⟨⟨a, ha⟩, hs, rfl⟩
  obtain ⟨v, rfl⟩ := (Module.AEval'.of _).surjective a
  have hv := (mem_stableCycles_iff (by rw [mul_zero, zero_mul]) v).1 ha
  rw [LinearEquiv.symm_apply_apply, Finsupp.mem_supported'] at hs
  have hf : v false = 0 := hs false (by simp [boolDegree])
  have ht : v true = 0 := by
    have := congrArg (fun w : Bool →₀ ZMod 2 => w false) hv
    simpa [Finsupp.linearCombination_apply, Finsupp.sum_fintype] using this
  have : v = 0 := Finsupp.ext fun b => by cases b <;> assumption
  subst this
  exact (Submodule.Quotient.mk_eq_zero _).2 (by simp [Submodule.submoduleOf])

/-- With zero differential a piece vanishes exactly when no basis element has its degree. -/
theorem homologyPiece_eq_bot_iff [Nontrivial R] {U δ : Module.End R (B →₀ R)} (hδ : δ = 0)
    (gr : B → ℤ) (k : ℤ) :
    homologyPiece U δ gr k = ⊥ ↔ ∀ b, gr b ≠ k := by
  subst hδ
  constructor
  · rintro h b rfl
    have hb := (cls_mem_homologyPiece_iff (U := U) gr (gr b) (Finsupp.single b 1)).2
      (Finsupp.single_mem_supported R 1 rfl)
    rw [h, AddSubgroup.mem_bot, cls_eq_zero_iff, LinearMap.range_zero, Submodule.mem_bot,
      Finsupp.single_eq_zero] at hb
    exact one_ne_zero hb
  · refine fun h => eq_bot_iff.2 ((AddSubgroup.closure_le _).2 ?_)
    rintro _ ⟨⟨a, ha⟩, hs, rfl⟩
    obtain ⟨v, rfl⟩ := (Module.AEval'.of _).surjective a
    rw [LinearEquiv.symm_apply_apply, Finsupp.mem_supported'] at hs
    obtain rfl : v = 0 := Finsupp.ext fun b => hs b (h b)
    exact (Submodule.Quotient.mk_eq_zero _).2 (by simp [Submodule.submoduleOf])

/-- There is nothing in a degree that no basis element has. -/
theorem homologyPiece_eq_bot_of_forall_ne :
    homologyPiece (0 : Module.End (ZMod 2) (Unit →₀ ZMod 2)) 0 (fun _ : Unit => (0 : ℤ)) 5 = ⊥ :=
  (homologyPiece_eq_bot_iff rfl _ _).2 (by simp)

/-- A shift of all degrees is a relatively graded isomorphism. -/
theorem hasRelativelyGradedEquiv_shift {V : Type*} [AddCommGroup V] [Module R[X] V]
    (P : ℤ → AddSubgroup V) (c : ℤ) :
    HasRelativelyGradedEquiv (R := R) P (fun k => P (k + c)) :=
  ⟨LinearEquiv.refl _ _, -c, fun k h => by simp⟩

/-- The pieces of a module concentrated in degree zero and the pieces repeated in every degree
are not isomorphic as relatively graded modules. -/
theorem not_hasRelativelyGradedEquiv :
    ¬ HasRelativelyGradedEquiv (R := ZMod 2)
      (fun k : ℤ => if k = 0 then (⊤ : AddSubgroup (ZMod 2)[X]) else ⊥)
      (fun _ : ℤ => (⊤ : AddSubgroup (ZMod 2)[X])) := by
  rintro ⟨φ, c, h⟩
  have := (h 1 1).2 trivial
  simp at this

/-- The pieces that are all zero and pieces that are not are not isomorphic. -/
theorem not_hasRelativelyGradedEquiv_bot :
    ¬ HasRelativelyGradedEquiv (R := ZMod 2) (fun _ : ℤ => (⊥ : AddSubgroup (ZMod 2)[X]))
      (fun k : ℤ => if k = 0 then (⊤ : AddSubgroup (ZMod 2)[X]) else ⊥) := by
  rintro ⟨φ, c, h⟩
  have h1 := (h (-c) (φ.symm 1)).2 (by simp)
  have := congrArg φ (AddSubgroup.mem_bot.1 h1)
  simp at this

/-- An element of a piece is the class of one cycle of that degree; the same holds for the
subgroup of classes supported in any set of basis elements. -/
theorem exists_cls_of_mem_closure {U δ : Module.End R (B →₀ R)} (hc : U * δ = δ * U) (s : Set B)
    {x : polynomialHomology U δ}
    (hx : x ∈ AddSubgroup.closure {h | ∃ v : ↥(stableCycles U δ),
      (Module.AEval'.of U).symm (v : Module.AEval' U) ∈ Finsupp.supported R R s ∧
        Submodule.Quotient.mk v = h}) :
    ∃ (v : B →₀ R) (hv : δ v = 0), v ∈ Finsupp.supported R R s ∧ cls hc v hv = x := by
  induction hx using AddSubgroup.closure_induction with
  | mem x hx =>
    obtain ⟨⟨a, ha⟩, hs, rfl⟩ := hx
    obtain ⟨v, rfl⟩ := (Module.AEval'.of U).surjective a
    exact ⟨v, (mem_stableCycles_iff hc v).1 ha, by simpa using hs, rfl⟩
  | zero => exact ⟨0, map_zero δ, zero_mem _, (cls_eq_zero_iff hc _ _).2 (zero_mem _)⟩
  | add x y _ _ hx hy =>
    obtain ⟨v, hv, hvs, rfl⟩ := hx
    obtain ⟨w, hw, hws, rfl⟩ := hy
    exact ⟨v + w, by rw [map_add, hv, hw, add_zero], add_mem hvs hws,
      (congrArg Submodule.Quotient.mk (Subtype.ext (map_add _ v w))).trans
        (Submodule.Quotient.mk_add _)⟩
  | neg x _ hx =>
    obtain ⟨v, hv, hvs, rfl⟩ := hx
    exact ⟨-v, by rw [map_neg, hv, neg_zero], neg_mem hvs,
      (congrArg Submodule.Quotient.mk (Subtype.ext (map_neg _ v))).trans
        (Submodule.Quotient.mk_neg _)⟩

open Classical in
/-- An endomorphism of degree `c` carries the part of degree `k` of an element to the part of
degree `k + c` of its image. -/
theorem map_filter_degree {f : Module.End R (B →₀ R)} (gr : B → ℤ) (c : ℤ)
    (hf : ∀ b, f (Finsupp.single b 1) ∈ Finsupp.supported R R {b' | gr b' = gr b + c})
    (v : B →₀ R) (k : ℤ) :
    f (v.filter fun b => gr b = k) = (f v).filter fun b => gr b = k + c := by
  induction v using Finsupp.induction_linear with
  | zero => rw [Finsupp.filter_zero, map_zero, Finsupp.filter_zero]
  | add v w hv hw => rw [Finsupp.filter_add, map_add, map_add, Finsupp.filter_add, hv, hw]
  | single b r =>
    have hb : f (Finsupp.single b r) ∈ Finsupp.supported R R {b' | gr b' = gr b + c} := by
      rw [← Finsupp.smul_single_one, map_smul]
      exact Submodule.smul_mem _ r (hf b)
    rw [Finsupp.mem_supported'] at hb
    ext b'
    by_cases h : gr b = k
    · rw [Finsupp.filter_single_of_pos (fun b => gr b = k) h]
      by_cases h' : gr b' = k + c
      · rw [Finsupp.filter_apply_pos (fun b => gr b = k + c) _ h']
      · rw [Finsupp.filter_apply_neg (fun b => gr b = k + c) _ h']
        exact hb b' fun e => h' (e.trans (by rw [h]))
    · rw [Finsupp.filter_single_of_neg (fun b => gr b = k) h, map_zero, Finsupp.zero_apply]
      by_cases h' : gr b' = k + c
      · rw [Finsupp.filter_apply_pos (fun b => gr b = k + c) _ h']
        exact (hb b' fun e => h (by have e' : gr b' = gr b + c := e; omega)).symm
      · rw [Finsupp.filter_apply_neg (fun b => gr b = k + c) _ h']

open Classical in
/-- For a differential of degree `-1` that commutes with `U` the pieces span the homology. -/
theorem iSup_homologyPiece {U δ : Module.End R (B →₀ R)} (gr : B → ℤ) (hc : U * δ = δ * U)
    (hδ : ∀ b, δ (Finsupp.single b 1) ∈ Finsupp.supported R R {b' | gr b' = gr b + -1}) :
    ⨆ k, homologyPiece U δ gr k = ⊤ := by
  refine eq_top_iff.2 fun x hx => ?_
  clear hx
  obtain ⟨⟨a, ha⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨v, rfl⟩ := (Module.AEval'.of U).surjective a
  have hv := (mem_stableCycles_iff hc v).1 ha
  change cls hc v hv ∈ _
  clear ha
  induction hn : (v.support.image gr).card using Nat.strong_induction_on generalizing v with
  | _ n ih =>
    subst hn
    by_cases hv0 : v = 0
    · subst hv0
      rw [show cls hc 0 hv = 0 from (cls_eq_zero_iff hc _ _).2 (zero_mem _)]
      exact zero_mem _
    obtain ⟨b, hb⟩ := Finsupp.support_nonempty_iff.2 hv0
    let p := fun b' => gr b' = gr b
    have h1 : δ (v.filter p) = 0 := by
      rw [map_filter_degree gr (-1) hδ, hv, Finsupp.filter_zero]
    have h2 : δ (v.filter fun b' => ¬ p b') = 0 := by
      have := congrArg δ (Finsupp.filter_add_filter_not v p)
      rwa [map_add, h1, hv, zero_add] at this
    have hsum : cls hc v hv = cls hc _ h1 + cls hc _ h2 := by
      refine (congrArg Submodule.Quotient.mk (Subtype.ext ?_)).trans
        (Submodule.Quotient.mk_add _)
      exact (congrArg _ (Finsupp.filter_add_filter_not v p).symm).trans (map_add _ _ _)
    rw [hsum]
    refine add_mem (AddSubgroup.mem_iSup_of_mem (gr b) (AddSubgroup.subset_closure ⟨_, ?_, rfl⟩))
      (ih _ (Finset.card_lt_card ⟨?_, fun hs => ?_⟩) _ h2 rfl)
    · rw [LinearEquiv.symm_apply_apply, Finsupp.mem_supported']
      exact fun b' h => Finsupp.filter_apply_neg p v h
    · exact Finset.image_subset_image (by simp [Finsupp.support_filter])
    · obtain ⟨b', hb', e⟩ := Finset.mem_image.1 (hs (Finset.mem_image_of_mem gr hb))
      rw [Finsupp.support_filter, Finset.mem_filter] at hb'
      exact hb'.2 e

open Classical in
/-- For a differential of degree `-1` that commutes with `U` the pieces are independent, so the
homology is their direct sum. -/
theorem iSupIndep_homologyPiece {U δ : Module.End R (B →₀ R)} (gr : B → ℤ) (hc : U * δ = δ * U)
    (hδ : ∀ b, δ (Finsupp.single b 1) ∈ Finsupp.supported R R {b' | gr b' = gr b + -1}) :
    iSupIndep (homologyPiece U δ gr) := by
  refine fun k => disjoint_iff_inf_le.2 fun x hx => ?_
  obtain ⟨hx₁, hx₂⟩ := AddSubgroup.mem_inf.1 hx
  obtain ⟨v, hv, hvs, rfl⟩ := exists_cls_of_mem_closure hc _ hx₁
  have hle : (⨆ (j) (_ : j ≠ k), homologyPiece U δ gr j) ≤
      AddSubgroup.closure {h | ∃ w : ↥(stableCycles U δ),
        (Module.AEval'.of U).symm (w : Module.AEval' U) ∈
          Finsupp.supported R R {b | gr b ≠ k} ∧ Submodule.Quotient.mk w = h} :=
    iSup₂_le fun j hj => AddSubgroup.closure_mono fun h ⟨w, hw, e⟩ =>
      ⟨w, Finsupp.supported_mono
        (fun b (hb : gr b = j) (e : gr b = k) => hj (hb.symm.trans e)) hw, e⟩
  obtain ⟨w, hw, hws, hwv⟩ := exists_cls_of_mem_closure hc _ (hle hx₂)
  have hsub : δ (v - w) = 0 := by rw [map_sub, hv, hw, sub_zero]
  have h0 : cls hc (v - w) hsub = 0 := by
    refine Eq.trans (b := cls hc v hv - cls hc w hw)
      ((congrArg Submodule.Quotient.mk (Subtype.ext (map_sub (Module.AEval'.of U) v w))).trans
        (Submodule.Quotient.mk_sub _)) ?_
    exact sub_eq_zero.2 hwv.symm
  obtain ⟨u, hu⟩ := (cls_eq_zero_iff hc _ _).1 h0
  refine AddSubgroup.mem_bot.2 ((cls_eq_zero_iff hc _ _).2
    ⟨u.filter fun b => gr b = k + 1, ?_⟩)
  rw [map_filter_degree gr (-1) hδ, hu]
  rw [Finsupp.mem_supported'] at hvs hws
  ext b
  by_cases h : gr b = k
  · rw [Finsupp.filter_apply_pos (fun b => gr b = k + 1 + -1) _ (by omega), Finsupp.sub_apply,
      hws b (by simpa using h), sub_zero]
  · rw [Finsupp.filter_apply_neg (fun b => gr b = k + 1 + -1) _ (by omega),
      hvs b (by simpa using h)]

/-- An endomorphism `U` that carries every basis element of degree `r` into the degree `g r`
carries the classes of degree `k` into the piece `g k`. -/
theorem X_smul_mem_homologyPiece {U δ : Module.End R (B →₀ R)} (gr : B → ℤ) (g : ℤ → ℤ)
    (hU : ∀ b, U (Finsupp.single b 1) ∈ Finsupp.supported R R {b' | gr b' = g (gr b)}) {k : ℤ}
    {x : polynomialHomology U δ} (hx : x ∈ homologyPiece U δ gr k) :
    (Polynomial.X : R[X]) • x ∈ homologyPiece U δ gr (g k) := by
  induction hx using AddSubgroup.closure_induction with
  | mem x hx =>
    obtain ⟨v, hs, rfl⟩ := hx
    refine AddSubgroup.subset_closure ⟨(Polynomial.X : R[X]) • v, ?_, rfl⟩
    rw [Submodule.coe_smul, Module.AEval.of_symm_X_smul]
    have hle : Finsupp.supported R R {b | gr b = k} ≤
        (Finsupp.supported R R {b | gr b = g k}).comap U := by
      rw [Finsupp.supported_eq_span_single, Submodule.span_le]
      rintro _ ⟨b, hb, rfl⟩
      simpa only [SetLike.mem_coe, Submodule.mem_comap, show gr b = k from hb] using hU b
    exact hle hs
  | zero => simp
  | add x y _ _ hx hy => simpa [smul_add] using add_mem hx hy
  | neg x _ hx => simpa using neg_mem hx

/-- The arrow from the basis element of degree one to that of degree zero is a differential of
degree `-1`, so its homology is the direct sum of its pieces. -/
theorem iSupIndep_homologyPiece_arrow :
    iSupIndep (homologyPiece (0 : Module.End (ZMod 2) (Bool →₀ ZMod 2))
      (Finsupp.linearCombination (ZMod 2) fun b : Bool =>
        if b then Finsupp.single false 1 else 0) boolDegree) :=
  iSupIndep_homologyPiece boolDegree (by rw [mul_zero, zero_mul]) fun b => by
    cases b <;> simp [Finsupp.mem_supported', boolDegree]

/-- Being isomorphic as relatively graded modules is an equivalence relation. -/
theorem hasRelativelyGradedEquiv_equivalence {V W Z : Type*} [AddCommGroup V] [Module R[X] V]
    [AddCommGroup W] [Module R[X] W] [AddCommGroup Z] [Module R[X] Z] {P : ℤ → AddSubgroup V}
    {Q : ℤ → AddSubgroup W} {T : ℤ → AddSubgroup Z} :
    HasRelativelyGradedEquiv (R := R) P P ∧
      (HasRelativelyGradedEquiv (R := R) P Q → HasRelativelyGradedEquiv (R := R) Q P) ∧
      (HasRelativelyGradedEquiv (R := R) P Q → HasRelativelyGradedEquiv (R := R) Q T →
        HasRelativelyGradedEquiv (R := R) P T) := by
  refine ⟨⟨LinearEquiv.refl _ _, 0, fun k h => by simp⟩, ?_, ?_⟩
  · rintro ⟨φ, c, h⟩
    refine ⟨φ.symm, -c, fun k x => ?_⟩
    have := h (k + -c) (φ.symm x)
    rw [LinearEquiv.apply_symm_apply, neg_add_cancel_right] at this
    exact this.symm
  · rintro ⟨φ, c, h⟩ ⟨ψ, d, h'⟩
    refine ⟨φ.trans ψ, c + d, fun k x => (h k x).trans ?_⟩
    rw [← add_assoc]
    exact h' (k + c) (φ x)

/-- The two axes of a free module of rank two, in the degrees `0` and `m`. -/
noncomputable def axisPiece (m : ℤ) (k : ℤ) : AddSubgroup ((ZMod 2)[X] × (ZMod 2)[X]) :=
  AddSubgroup.prod (if k = 0 then ⊤ else ⊥) (if k = m then ⊤ else ⊥)

/-- Two free generators one degree apart and two free generators two degrees apart are not
isomorphic as relatively graded modules: one shift has to serve all degrees. -/
theorem not_hasRelativelyGradedEquiv_axisPiece :
    ¬ HasRelativelyGradedEquiv (R := ZMod 2) (axisPiece 1) (axisPiece 2) := by
  rintro ⟨φ, c, h⟩
  have key : ∀ (k : ℤ) (x : (ZMod 2)[X] × (ZMod 2)[X]), x ∈ axisPiece 1 k → x ≠ 0 →
      k + c = 0 ∨ k + c = 2 := by
    intro k x hx hx0
    by_contra hk
    push Not at hk
    have := (h k x).1 hx
    rw [axisPiece, if_neg hk.1, if_neg hk.2, AddSubgroup.mem_prod, AddSubgroup.mem_bot,
      AddSubgroup.mem_bot] at this
    exact hx0 (φ.map_eq_zero_iff.1 (Prod.ext this.1 this.2))
  have h0 := key 0 (1, 0) (by simp [axisPiece, AddSubgroup.mem_prod]) (by simp)
  have h1 := key 1 (0, 1) (by simp [axisPiece, AddSubgroup.mem_prod]) (by simp)
  omega

end Algebra

section Indeterminacy

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {d : ℕ}
  {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  {q : (Fin d → S) → X} {a b : Fin d → Set S} {z : S}
  {G : Set ↥(torus.model q a ∩ torus.model q b)}

/-- The indeterminacy divides `μ - 2 n` of every class from a generator to itself. -/
theorem gradingIndeterminacyModel_dvd {x : ↥(torus.model q a ∩ torus.model q b)} (hx : x ∈ G)
    (ψ : WhitneyClass (torus.model q a) (torus.model q b) (x : X) (x : X)) {μ n : ℤ}
    (hμ : HasClassMaslovIndex q a b ψ μ) (hn : HasClassMultiplicity q a b z ψ n) :
    (gradingIndeterminacyModel q a b z G : ℤ) ∣ μ - 2 * n := by
  rw [gradingIndeterminacyModel, Int.natAbs_dvd]
  exact (Submodule.IsPrincipal.mem_iff_generator_dvd _).1
    (Ideal.subset_span ⟨x, hx, ψ, μ, n, hμ, hn, rfl⟩)

/-- It is the greatest common divisor of these numbers: every common divisor divides it. -/
theorem dvd_gradingIndeterminacyModel {c : ℤ}
    (h : ∀ x ∈ G, ∀ (ψ : WhitneyClass (torus.model q a) (torus.model q b) (x : X) (x : X))
      (μ n : ℤ), HasClassMaslovIndex q a b ψ μ → HasClassMultiplicity q a b z ψ n →
        c ∣ μ - 2 * n) : c ∣ (gradingIndeterminacyModel q a b z G : ℤ) := by
  rw [gradingIndeterminacyModel, Int.dvd_natAbs]
  refine Ideal.mem_span_singleton.1
    ((Ideal.span_le (I := Ideal.span {c})).2 ?_ (Submodule.IsPrincipal.generator_mem _))
  rintro _ ⟨x, hx, ψ, μ, n, hμ, hn, rfl⟩
  exact Ideal.mem_span_singleton.2 (h x hx ψ μ n hμ hn)

/-- It is zero when every class from a generator to itself has `μ = 2 n`. -/
theorem gradingIndeterminacyModel_eq_zero
    (h : ∀ x ∈ G, ∀ (ψ : WhitneyClass (torus.model q a) (torus.model q b) (x : X) (x : X))
      (μ n : ℤ), HasClassMaslovIndex q a b ψ μ → HasClassMultiplicity q a b z ψ n →
        μ - 2 * n = 0) : gradingIndeterminacyModel q a b z G = 0 := by
  have := dvd_gradingIndeterminacyModel (c := 0) fun x hx ψ μ n hμ hn =>
    (h x hx ψ μ n hμ hn).symm ▸ dvd_refl (0 : ℤ)
  exact_mod_cast zero_dvd_iff.1 this

/-- An integer grading with the exact differences leaves no indeterminacy, and is then what
`IsRelativeGradingModel` asks: for such generators this is the relative grading by the integers. -/
theorem isRelativeGradingModel_iff_exact {M : ↥(torus.model q a ∩ torus.model q b) → ℤ} :
    (∀ x ∈ G, ∀ y ∈ G, ∀ (φ : WhitneyClass (torus.model q a) (torus.model q b) (x : X) (y : X))
        (μ n : ℤ), HasClassMaslovIndex q a b φ μ → HasClassMultiplicity q a b z φ n →
          M x - M y = μ - 2 * n) ↔
      gradingIndeterminacyModel q a b z G = 0 ∧ IsRelativeGradingModel q a b z G M := by
  refine ⟨fun h => ?_, fun ⟨h0, h⟩ x hx y hy φ μ n hμ hn => ?_⟩
  · have h0 := gradingIndeterminacyModel_eq_zero fun x hx ψ μ n hμ hn => by
      have := h x hx x hx ψ μ n hμ hn
      omega
    exact ⟨h0, fun x hx y hy φ μ n hμ hn => congrArg (· % _) (h x hx y hy φ μ n hμ hn)⟩
  · have := h x hx y hy φ μ n hμ hn
    rw [h0] at this
    exact Int.modEq_zero_iff.1 (by simpa using this)

end Indeterminacy

section Bigon

open PlaneModel Complex Metric

open Classical in
/-- With the basepoint in the bigon the function `-1 ↦ 0`, `1 ↦ 1` is a relative grading. -/
theorem isRelativeGradingModel_bigon :
    IsRelativeGradingModel (fun p : Fin 1 → ℂ => p) (fun _ => {w : ℂ | w.im = 0})
      (fun _ => {w : ℂ | ‖w‖ = 1 ∧ w ≠ -I}) (I / 2) Set.univ
      (fun x => if x = genMinus then 0 else 1) := by
  have hn : ‖I / 2‖ < (1 : ℝ) := by norm_num
  have him : 0 < (I / 2).im := by norm_num
  refine (isRelativeGradingModel_iff_exact.1 ?_).2
  intro x _ y _ φ μ n hμ hk
  rcases eq_genMinus_or_eq_genPlus x with rfl | rfl <;>
    rcases eq_genMinus_or_eq_genPlus y with rfl | rfl
  · rw [(hasClassMaslovIndex_same_iff (-1) φ μ).1 hμ,
      eq_zero_of_hasClassMultiplicity_of_im_pos hn him hk]
    simp
  · rw [(hasClassMaslovIndex_bigon_iff φ μ).1 hμ,
      eq_one_of_hasClassMultiplicity_of_im_pos hn him hk]
    simp [genMinus_ne_genPlus.symm]
  · obtain ⟨U, h, -, hU⟩ := hμ
    rw [(hasMaslovIndex_iff_neg_one_of_isWhitneyDisk h).1 hU,
      eq_neg_one_of_hasClassMultiplicity_of_im_pos hn him hk]
    simp [genMinus_ne_genPlus.symm]
  · rw [(hasClassMaslovIndex_same_iff 1 φ μ).1 hμ,
      eq_zero_of_hasClassMultiplicity_of_im_pos hn him hk]
    simp

/-- The constant function is no relative grading of the bigon, and is one of a single point. -/
theorem isRelativeGradingModel_bigon_const :
    ¬ IsRelativeGradingModel (fun p : Fin 1 → ℂ => p) (fun _ => {w : ℂ | w.im = 0})
        (fun _ => {w : ℂ | ‖w‖ = 1 ∧ w ≠ -I}) (I / 2) Set.univ (fun _ => 0) ∧
      IsRelativeGradingModel (fun p : Fin 1 → ℂ => p) (fun _ => {w : ℂ | w.im = 0})
        (fun _ => {w : ℂ | ‖w‖ = 1 ∧ w ≠ -I}) (I / 2) {genMinus} (fun _ => 0) := by
  have hn : ‖I / 2‖ < (1 : ℝ) := by norm_num
  have him : 0 < (I / 2).im := by norm_num
  constructor
  · intro h
    have := h genMinus trivial genPlus trivial bigonClass 1 1
      ((hasClassMaslovIndex_bigon_iff bigonClass 1).2 rfl)
      ((hasClassMultiplicity_bigonClass_iff_of_im_pos hn him).2 rfl)
    rw [gradingIndeterminacyModel_eq_zero fun x _ ψ μ n hμ hk => ?_] at this
    · exact absurd this (by decide)
    · rcases eq_genMinus_or_eq_genPlus x with rfl | rfl
      · rw [(hasClassMaslovIndex_same_iff (-1) ψ μ).1 hμ,
          eq_zero_of_hasClassMultiplicity_of_im_pos hn him hk]
        rfl
      · rw [(hasClassMaslovIndex_same_iff 1 ψ μ).1 hμ,
          eq_zero_of_hasClassMultiplicity_of_im_pos hn him hk]
        rfl
  · refine (isRelativeGradingModel_iff_exact.1 ?_).2
    rintro x rfl y rfl φ μ n hμ hk
    rw [(hasClassMaslovIndex_same_iff (-1) φ μ).1 hμ,
      eq_zero_of_hasClassMultiplicity_of_im_pos hn him hk]
    simp

/-- The congruence of a relative grading, tested on the model of the bigon with its exact
differences. -/
theorem hasGradingDifferences_bigon :
    open Classical in
    HasGradingDifferences
      (C := fun x y : ↥(torus.model (fun p : Fin 1 → ℂ => p) (fun _ => {w : ℂ | w.im = 0}) ∩
          torus.model (fun p : Fin 1 → ℂ => p) (fun _ => {w : ℂ | ‖w‖ = 1 ∧ w ≠ -I})) =>
        WhitneyClass (torus.model (fun p : Fin 1 → ℂ => p) (fun _ => {w : ℂ | w.im = 0}))
          (torus.model (fun p : Fin 1 → ℂ => p) (fun _ => {w : ℂ | ‖w‖ = 1 ∧ w ≠ -I}))
          (x : Fin 1 → ℂ) (y : Fin 1 → ℂ))
      Set.univ
      (fun _ _ φ => HasClassMaslovIndex (fun p : Fin 1 → ℂ => p) (fun _ => {w : ℂ | w.im = 0})
        (fun _ => {w : ℂ | ‖w‖ = 1 ∧ w ≠ -I}) φ)
      (fun _ _ φ => HasClassMultiplicity (fun p : Fin 1 → ℂ => p) (fun _ => {w : ℂ | w.im = 0})
        (fun _ => {w : ℂ | ‖w‖ = 1 ∧ w ≠ -I}) (I / 2) φ)
      0 (fun x => if x = genMinus then 0 else 1) := by
  classical
  have h := isRelativeGradingModel_bigon
  intro x hx y hy φ μ n hμ hn
  have h' := h x hx y hy φ μ n hμ hn
  rwa [gradingIndeterminacyModel_eq_zero fun x _ ψ μ n hμ hn => ?_] at h'
  have hn' : ‖I / 2‖ < (1 : ℝ) := by norm_num
  have him : 0 < (I / 2).im := by norm_num
  rcases eq_genMinus_or_eq_genPlus x with rfl | rfl
  · rw [(hasClassMaslovIndex_same_iff (-1) ψ μ).1 hμ,
      eq_zero_of_hasClassMultiplicity_of_im_pos hn' him hn]
    rfl
  · rw [(hasClassMaslovIndex_same_iff 1 ψ μ).1 hμ,
      eq_zero_of_hasClassMultiplicity_of_im_pos hn' him hn]
    rfl

end Bigon

section GreatCircles

open PlaneModel SphereMaslov Complex Metric FloerAnalysis.SphereLoop
open Canon.Models.RiemannSphereOnePoint

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface powerCharted
  SphereMaslov.power_isManifold

/-- The crossing `1` of the two great circles. -/
theorem one_mem_greatCircles : pt 1 ∈ torus.model qS realCircle ∩ torus.model qS unitCircle :=
  ⟨FirstPower.mem_torus_model_iff.2 (coe_mem_realCircle.2 rfl),
    FirstPower.mem_torus_model_iff.2 (coe_mem_unitCircle.2 norm_one)⟩

/-- Value: with the basepoint inside the unit circle the indeterminacy of the two great circles is
even, every loop having even index, although some have index two and multiplicity one. -/
theorem two_dvd_gradingIndeterminacyModel_greatCircles :
    (2 : ℤ) ∣ (gradingIndeterminacyModel qS realCircle unitCircle ((I / 2 : ℂ) : OnePoint ℂ)
      Set.univ : ℤ) :=
  dvd_gradingIndeterminacyModel fun x _ ψ _ n hμ _ =>
    dvd_sub (even_of_hasClassMaslovIndex_loop x.2 ψ hμ) (dvd_mul_right 2 n)

/-- Value: with the basepoint outside the unit circle the indeterminacy is two, so this grading
is one modulo two and no grading by the integers. -/
theorem gradingIndeterminacyModel_greatCircles :
    gradingIndeterminacyModel qS realCircle unitCircle ((2 * I : ℂ) : OnePoint ℂ) Set.univ = 2 := by
  obtain ⟨φ, hμ, -, hn⟩ := exists_innerLoop_class
  have h1 := gradingIndeterminacyModel_dvd (z := ((2 * I : ℂ) : OnePoint ℂ))
    (G := Set.univ) (x := ⟨pt 1, one_mem_greatCircles⟩) trivial φ hμ hn
  have h2 := dvd_gradingIndeterminacyModel (z := ((2 * I : ℂ) : OnePoint ℂ)) (G := Set.univ)
    fun x _ ψ μ n hμ _ => dvd_sub (even_of_hasClassMaslovIndex_loop x.2 ψ hμ) (dvd_mul_right 2 n)
  exact Nat.dvd_antisymm (Int.natCast_dvd_natCast.1 (by simpa using h1))
    (Int.natCast_dvd_natCast.1 h2)

open Classical in
/-- Example with indeterminacy two: one at the crossing `1` and zero at `-1` is a relative
grading. -/
theorem isRelativeGradingModel_greatCircles :
    IsRelativeGradingModel qS realCircle unitCircle ((2 * I : ℂ) : OnePoint ℂ) Set.univ
      (fun x => if x.1 = pt 1 then 1 else 0) := by
  intro x _ y _ φ μ n hμ _
  obtain ⟨u, hu, rfl, hu'⟩ := hμ
  choose m hm using fun i =>
    exists_turns (im_regionPoint_ne_zero i) (norm_regionPoint_ne_one i) hu
  have hsum := (hasMaslovIndex_iff hu hm μ).1 hu'
  rw [Fin.sum_univ_four] at hsum
  have key : ∀ z : ↥(torus.model qS realCircle ∩ torus.model qS unitCircle),
      ∃ a : ℝ, (a = 1 ∨ a = -1) ∧ z.1 = pt a := fun z => by
    rcases mem_both_iff.1 ⟨FirstPower.mem_torus_model_iff.1 z.2.1,
      FirstPower.mem_torus_model_iff.1 z.2.2⟩ with e | e
    · exact ⟨1, Or.inl rfl, funext fun k => by simp [Subsingleton.elim k 0, e]⟩
    · exact ⟨-1, Or.inr rfl, funext fun k => by simp [Subsingleton.elim k 0, e]⟩
  obtain ⟨a, ha, hxa⟩ := key x
  obtain ⟨b, hb, hyb⟩ := key y
  have hne : pt (-1) ≠ pt 1 := fun h => by
    have := OnePoint.coe_eq_coe.1 (congrFun h 0)
    norm_num at this
  have hrel := sub_eq_two_mul_turns hu ha hb hxa hyb hm
  rw [gradingIndeterminacyModel_greatCircles]
  refine Int.modEq_iff_dvd.2 ?_
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
    norm_num at hrel <;> simp [hxa, hyb, hne] <;> norm_cast at hrel <;> omega

/-- Non-example with indeterminacy two: no constant is a relative grading, as the inner bigon
joins the two crossings with index one. -/
theorem not_isRelativeGradingModel_greatCircles_const (k : ℤ) :
    ¬ IsRelativeGradingModel qS realCircle unitCircle ((2 * I : ℂ) : OnePoint ℂ) Set.univ
      (fun _ => k) := by
  intro h
  have hW : IsWhitneyDisk (torus.model qS realCircle) (torus.model qS unitCircle) (pt 1) (pt (-1))
      (SphereMaslov.bigon 1) := SphereMaslov.isWhitneyDisk_bigon 1
  have hm : pt (-1) ∈ torus.model qS realCircle ∩ torus.model qS unitCircle :=
    ⟨FirstPower.mem_torus_model_iff.2 (coe_mem_realCircle.2 (by simp)),
      FirstPower.mem_torus_model_iff.2 (coe_mem_unitCircle.2 (by simp))⟩
  have h0 := (h ⟨pt 1, one_mem_greatCircles⟩ trivial ⟨pt (-1), hm⟩ trivial
    (SphereMaslov.bigonClass 1 hW) 1 0 ((hasClassMaslovIndex_bigonClass_iff hW 1).2 rfl)
    ((hasClassMultiplicity_bigonClass_iff hW (j := 2) (by simp) (by simp)
      (by simp [SameRegion, regionPoint]) 0).2 (by simp))).dvd
  rw [gradingIndeterminacyModel_greatCircles] at h0
  norm_num at h0

end GreatCircles

/-- The pair `[x, i]` has degree `M x + 2 i`. -/
theorem levelDegree_values :
    levelDegree (L := Flavour.plus.levels) (fun _ : Unit => (5 : ℤ))
        ((), ⟨1, show (0 : ℤ) ≤ 1 by norm_num⟩) = 7 ∧
      levelDegree (L := Flavour.plus.levels) (fun _ : Unit => (5 : ℤ))
        ((), ⟨0, show (0 : ℤ) ≤ 0 by norm_num⟩) = 5 := by
  simp [levelDegree]

/-- The degree `M x + 2 i` modulo `d`: `7` modulo `4` is `3`, `-1` modulo `4` is `3`, and modulo
`0` it is the integer itself. -/
theorem levelResidue_values :
    levelResidue (L := Flavour.plus.levels) 4 (fun _ : Unit => (5 : ℤ))
        ((), ⟨1, show (0 : ℤ) ≤ 1 by norm_num⟩) = 3 ∧
      levelResidue (L := Flavour.plus.levels) 4 (fun _ : Unit => (-1 : ℤ))
        ((), ⟨0, show (0 : ℤ) ≤ 0 by norm_num⟩) = 3 ∧
      levelResidue (L := Flavour.plus.levels) 0 (fun _ : Unit => (5 : ℤ))
        ((), ⟨1, show (0 : ℤ) ≤ 1 by norm_num⟩) = 7 := by
  simp [levelResidue, levelDegree]

/-- Every class of a plus complex is killed by a power of `U`. -/
theorem exists_pow_smul_eq_zero {G : Type*} (c : G → G → ℤ → ZMod 2)
    (v : levelHomology c Flavour.plus.levels) :
    ∃ n : ℕ, (Polynomial.X : (ZMod 2)[X]) ^ n • v = 0 := by
  obtain ⟨⟨a, ha⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ v
  obtain ⟨w, rfl⟩ := (Module.AEval'.of _).surjective a
  let U := lowerLevel (ZMod 2) G Flavour.plus.levels
  have key : ∀ (n : ℕ) (p : G × Flavour.plus.levels), (p.2 : ℤ) < n →
      (U ^ n) (Finsupp.single p 1) = 0 := by
    intro n
    induction n with
    | zero => exact fun p hp => absurd p.2.2 (not_le.2 hp)
    | succ n ih =>
      rintro ⟨x, i⟩ hi
      rw [pow_succ, Module.End.mul_apply]
      by_cases hm : (i : ℤ) - 1 ∈ Flavour.plus.levels
      · rw [lowerLevel_single x i ⟨_, hm⟩ rfl]
        exact ih _ (by simp only at hi ⊢; omega)
      · rw [lowerLevel_single_eq_zero x i hm, map_zero]
  refine ⟨w.support.sup fun p => (p.2 : ℤ).toNat + 1, ?_⟩
  have hw : (U ^ (w.support.sup fun p => (p.2 : ℤ).toNat + 1)) w = 0 := by
    rw [congrArg (U ^ (w.support.sup fun p => (p.2 : ℤ).toNat + 1)) (Finsupp.sum_single w).symm,
      Finsupp.sum, map_sum]
    refine Finset.sum_eq_zero fun p hp => ?_
    rw [show Finsupp.single p (w p) = w p • Finsupp.single p (1 : ZMod 2) by simp, map_smul,
      key _ p ?_, smul_zero]
    have := Finset.le_sup (f := fun p => (p.2 : ℤ).toNat + 1) hp
    omega
  refine (Submodule.Quotient.mk_eq_zero _).2 ?_
  have h0 : (fun x => ((Polynomial.X : (ZMod 2)[X]) ^
      (w.support.sup fun p => (p.2 : ℤ).toNat + 1)) • x)
      (⟨Module.AEval'.of U w, ha⟩ : ↥(stableCycles U (levelDifferential c Flavour.plus.levels))) =
        0 := by
    refine Subtype.ext ((Module.AEval'.of U).symm.injective ?_)
    simp only [Submodule.coe_smul, Submodule.coe_zero, map_zero]
    rw [of_symm_smul, map_pow, Polynomial.aeval_X, hw]
  rw [h0]
  exact zero_mem _

/-- Non-example: a free module over `F₂[U]` is the plus homology of no structure of any
manifold. -/
theorem not_isSpinPlusHomology_polynomial {Y : Type} [TopologicalSpace Y] [T2Space Y]
    [CompactSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    (o : Manifold.Orientation (𝓡 3) Y) (s : Manifold.VectorFieldClass (𝓡 3) Y)
    (P : ℤ → AddSubgroup (ZMod 2)[X]) : ¬ IsSpinPlusHomology o s P := by
  rintro ⟨D, -, hD⟩
  obtain ⟨J, -, M, φ, c, -⟩ := AnalyticDiagramSanity.exists_of_holdsForGenericPath D hD
  obtain ⟨n, hn⟩ := exists_pow_smul_eq_zero _ (φ 1)
  have h : φ ((Polynomial.X : (ZMod 2)[X]) ^ n • 1) = 0 := (φ.map_smul _ _).trans hn
  rw [smul_eq_mul, mul_one] at h
  exact pow_ne_zero n Polynomial.X_ne_zero (φ.map_eq_zero_iff.1 h)

/-- Without indeterminacy the pieces are those of the integer degrees `M x + 2 i`. -/
theorem homologyDegree_of_indeterminacy_eq_zero {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    {o : Manifold.Orientation (𝓡 3) Y} (D : AnalyticDiagram o) {G : Set D.Generator}
    (hd : D.gradingIndeterminacy G = 0) (J : D.StructurePath) (f : Flavour)
    (M : {M : D.Generator → ℤ // D.IsRelativeGrading G M}) (k : ℤ) :
    D.homologyDegree J f G M k = homologyPiece (lowerLevel (ZMod 2) G f.levels)
      (levelDifferential (fun x y : G => levelCount SymmetricProductSpace.mk (Set.range ∘ D.lower)
        (Set.range ∘ D.upper) D.basepoint J (x.1 : D.SymProduct) (y.1 : D.SymProduct)) f.levels)
      (levelDegree fun x : G => M.1 x) k := by
  have h : levelResidue (L := f.levels) 0 (fun x : G => M.1 x) =
      levelDegree fun x : G => M.1 x := funext fun p => Int.emod_zero _
  rw [AnalyticDiagram.homologyDegree, hd, Nat.cast_zero, Int.emod_zero, h]

section Sphere

open AnalyticDiagramSanity TorusSphereMaps

variable {ι : AngleTorus → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
  (hι : IsCliffordEmbedding ι)

/-- In the standard diagram of the sphere nothing is counted in `CF⁺`. -/
theorem levelDifferential_clifford (J : (cliffordDiagram hι).StructurePath) :
    levelDifferential (fun x y : ↥(Set.univ : Set (cliffordDiagram hι).Generator) =>
      levelCount SymmetricProductSpace.mk (Set.range ∘ (cliffordDiagram hι).lower)
        (Set.range ∘ (cliffordDiagram hι).upper) (cliffordDiagram hι).basepoint J
        (x.1 : (cliffordDiagram hι).SymProduct) (y.1 : (cliffordDiagram hι).SymProduct))
      Flavour.plus.levels = 0 := by
  rw [show (fun x y : ↥(Set.univ : Set (cliffordDiagram hι).Generator) =>
    levelCount SymmetricProductSpace.mk (Set.range ∘ (cliffordDiagram hι).lower)
      (Set.range ∘ (cliffordDiagram hι).upper) (cliffordDiagram hι).basepoint J
      (x.1 : (cliffordDiagram hι).SymProduct) (y.1 : (cliffordDiagram hι).SymProduct)) =
    fun _ _ _ => 0 from funext fun x => funext fun y => funext fun n =>
      levelCount_eq_zero hι J x.1 y.1 n]
  exact levelDifferential_zero

/-- Between the generators of the standard diagram every class has multiplicity zero at the
basepoint. -/
theorem eq_zero_of_hasClassMultiplicity_clifford (x y : (cliffordDiagram hι).Generator)
    (φ : WhitneyClass (torus (Set.range ∘ (cliffordDiagram hι).lower))
      (torus (Set.range ∘ (cliffordDiagram hι).upper)) x.1 y.1) (n : ℤ)
    (h : HasClassMultiplicity SymmetricProductSpace.mk (Set.range ∘ (cliffordDiagram hι).lower)
      (Set.range ∘ (cliffordDiagram hι).upper) (cliffordDiagram hι).basepoint φ n) : n = 0 := by
  suffices ∀ (a b : Fin 1 → Set AngleTorus) (x y : SymmetricProductSpace AngleTorus 1),
      a = TorusModel.meridian (Circle.exp Real.pi) →
      b = TorusModel.longitude (Circle.exp Real.pi) →
      ∀ φ : WhitneyClass (torus a) (torus b) x y,
        HasClassMultiplicity SymmetricProductSpace.mk a b
          (AngleTorus.mk 1 (Circle.exp (-(Real.pi / 2)))) φ n → n = 0 from
    this _ _ _ _ range_lowerCircle range_upperCircle φ h
  rintro _ _ x y rfl rfl φ hφ
  obtain ⟨p, rfl⟩ := TorusModel.symmDiffeomorph.toHomeomorph.surjective x
  obtain ⟨r, rfl⟩ := TorusModel.symmDiffeomorph.toHomeomorph.surjective y
  obtain ⟨ψ, rfl⟩ := (MaslovTransport.classEquiv TorusModel.symmDiffeomorph.toHomeomorph
    (q := fun p : Fin 1 → AngleTorus => p) (fun _ => rfl) _ _ p r).surjective φ
  obtain ⟨u, hu, -, hn⟩ := (ComplexTransport.hasClassMultiplicity_classEquiv_iff
    TorusModel.symmDiffeomorph.toHomeomorph (q := fun p : Fin 1 → AngleTorus => p)
    (fun _ => rfl) _ _ _ ψ n).1 hφ
  refine TorusModel.eq_zero_of_hasMultiplicity hu (fun e => ?_) (fun e => ?_) hn
  · have := congrArg (fun u : Circle => (u : ℂ).re)
      (show Circle.exp (-(Real.pi / 2)) = Circle.exp Real.pi from e)
    simp [Circle.coe_exp] at this
  · have := congrArg (fun u : Circle => (u : ℂ).re) (show (1 : Circle) = Circle.exp Real.pi from e)
    simp [Circle.coe_exp] at this
    norm_num at this

/-- The standard diagram of the sphere has exact gradings. -/
theorem exact_clifford (x y : (cliffordDiagram hι).Generator)
    (M : (cliffordDiagram hι).Generator → ℤ)
    (φ : WhitneyClass (torus (Set.range ∘ (cliffordDiagram hι).lower))
      (torus (Set.range ∘ (cliffordDiagram hι).upper)) x.1 y.1) (μ n : ℤ)
    (hμ : HasClassMaslovIndex SymmetricProductSpace.mk (Set.range ∘ (cliffordDiagram hι).lower)
      (Set.range ∘ (cliffordDiagram hι).upper) φ μ)
    (hn : HasClassMultiplicity SymmetricProductSpace.mk (Set.range ∘ (cliffordDiagram hι).lower)
      (Set.range ∘ (cliffordDiagram hι).upper) (cliffordDiagram hι).basepoint φ n) :
    M x - M y = μ - 2 * n := by
  obtain ⟨hU⟩ := nonempty_unique_generator hι
  have h0 : n = 0 := eq_zero_of_hasClassMultiplicity_clifford hι x y φ n hn
  suffices μ = 0 by rw [(hU.uniq x).trans (hU.uniq y).symm, this, h0]; ring
  suffices ∀ (a b : Fin 1 → Set AngleTorus) (x y : SymmetricProductSpace AngleTorus 1),
      a = TorusModel.meridian (Circle.exp Real.pi) →
      b = TorusModel.longitude (Circle.exp Real.pi) →
      x ∈ torus a ∩ torus b → y ∈ torus a ∩ torus b →
      ∀ φ : WhitneyClass (torus a) (torus b) x y,
        HasClassMaslovIndex SymmetricProductSpace.mk a b φ μ → μ = 0 from
    this _ _ _ _ range_lowerCircle range_upperCircle x.2 y.2 φ hμ
  rintro _ _ x y rfl rfl hx hy φ hφ
  exact (TorusModel.isMaslovIndex_iff hx hy φ μ).1 hφ

/-- Every function is a relative grading of the standard diagram of the sphere. -/
theorem isRelativeGrading_clifford (G : Set (cliffordDiagram hι).Generator)
    (M : (cliffordDiagram hι).Generator → ℤ) : (cliffordDiagram hι).IsRelativeGrading G M :=
  (isRelativeGradingModel_iff_exact.1 fun x _ y _ => exact_clifford hι x y M).2

/-- Value: the sphere, a rational homology sphere, has no indeterminacy. -/
theorem gradingIndeterminacy_clifford (G : Set (cliffordDiagram hι).Generator) :
    (cliffordDiagram hι).gradingIndeterminacy G = 0 :=
  (isRelativeGradingModel_iff_exact.1 fun x _ y _ => exact_clifford hι x y fun _ => 0).1

/-- In the standard diagram of the sphere, with the generator in degree `5`, the degrees of
`HF⁺` are the `5 + 2 i` with `i ≥ 0`. -/
theorem homologyDegree_clifford (J : (cliffordDiagram hι).StructurePath) (k : ℤ) :
    (cliffordDiagram hι).homologyDegree J .plus Set.univ
        ⟨fun _ => 5, isRelativeGrading_clifford hι _ _⟩ k = ⊥ ↔
      ¬ ∃ j : ℕ, k = 5 + 2 * (j : ℤ) := by
  obtain ⟨hU⟩ := nonempty_unique_generator hι
  have hδ := levelDifferential_clifford hι J
  rw [homologyDegree_of_indeterminacy_eq_zero _ (gradingIndeterminacy_clifford hι _)]
  constructor
  · rintro hbot ⟨j, rfl⟩
    let p : ↥(Set.univ : Set (cliffordDiagram hι).Generator) × Flavour.plus.levels :=
      (⟨hU.default, trivial⟩, ⟨j, show (0 : ℤ) ≤ j from Int.natCast_nonneg j⟩)
    have hcomm := show lowerLevel (ZMod 2) _ Flavour.plus.levels * levelDifferential
        (fun x y : ↥(Set.univ : Set (cliffordDiagram hι).Generator) =>
          levelCount SymmetricProductSpace.mk (Set.range ∘ (cliffordDiagram hι).lower)
            (Set.range ∘ (cliffordDiagram hι).upper) (cliffordDiagram hι).basepoint J
            (x.1 : (cliffordDiagram hι).SymProduct) (y.1 : (cliffordDiagram hι).SymProduct))
          Flavour.plus.levels = levelDifferential _ _ * lowerLevel (ZMod 2) _ _ by
      rw [hδ, mul_zero, zero_mul]
    have hz : levelDifferential
        (fun x y : ↥(Set.univ : Set (cliffordDiagram hι).Generator) =>
          levelCount SymmetricProductSpace.mk (Set.range ∘ (cliffordDiagram hι).lower)
            (Set.range ∘ (cliffordDiagram hι).upper) (cliffordDiagram hι).basepoint J
            (x.1 : (cliffordDiagram hι).SymProduct) (y.1 : (cliffordDiagram hι).SymProduct))
          Flavour.plus.levels (Finsupp.single p 1) = 0 := by rw [hδ]; rfl
    have hmem : cls hcomm _ hz ∈ homologyPiece (lowerLevel (ZMod 2) _ Flavour.plus.levels)
        (levelDifferential (fun x y : ↥(Set.univ : Set (cliffordDiagram hι).Generator) =>
          levelCount SymmetricProductSpace.mk (Set.range ∘ (cliffordDiagram hι).lower)
            (Set.range ∘ (cliffordDiagram hι).upper) (cliffordDiagram hι).basepoint J
            (x.1 : (cliffordDiagram hι).SymProduct) (y.1 : (cliffordDiagram hι).SymProduct))
          Flavour.plus.levels) (levelDegree fun _ => 5) (5 + 2 * (j : ℤ)) := by
      refine AddSubgroup.subset_closure ⟨_, ?_, rfl⟩
      rw [LinearEquiv.symm_apply_apply]
      exact Finsupp.single_mem_supported (ZMod 2) 1 rfl
    rw [hbot] at hmem
    have h0 := (cls_eq_zero_iff hcomm _ hz).1 hmem
    rw [hδ, LinearMap.range_zero, Submodule.mem_bot, Finsupp.single_eq_zero] at h0
    exact one_ne_zero h0
  · intro hk
    refine eq_bot_iff.2 ((AddSubgroup.closure_le _).2 ?_)
    rintro _ ⟨⟨a, ha⟩, hs, rfl⟩
    obtain ⟨v, rfl⟩ := (Module.AEval'.of _).surjective a
    rw [LinearEquiv.symm_apply_apply, Finsupp.mem_supported'] at hs
    have : v = 0 := Finsupp.ext fun p => hs p fun e => hk ⟨(p.2 : ℤ).toNat, by
      have h0 : (0 : ℤ) ≤ p.2 := p.2.2
      simp only [Set.mem_ofPred_eq, levelDegree] at e
      omega⟩
    subst this
    exact (Submodule.Quotient.mk_eq_zero _).2 (by simp [Submodule.submoduleOf])

/-- Two relative gradings differ by one constant on generators that a class joins, modulo the
indeterminacy. -/
theorem IsRelativeGrading.sub_eq {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    {o : Manifold.Orientation (𝓡 3) Y} {D : AnalyticDiagram o} {G : Set D.Generator}
    {M M' : D.Generator → ℤ} (h : D.IsRelativeGrading G M) (h' : D.IsRelativeGrading G M')
    {x y : D.Generator} (hx : x ∈ G) (hy : y ∈ G)
    (φ : WhitneyClass (torus.model SymmetricProductSpace.mk (Set.range ∘ D.lower))
      (torus.model SymmetricProductSpace.mk (Set.range ∘ D.upper))
      (x : D.SymProduct) (y : D.SymProduct)) {μ n : ℤ}
    (hμ : HasClassMaslovIndex SymmetricProductSpace.mk (Set.range ∘ D.lower)
      (Set.range ∘ D.upper) φ μ)
    (hn : HasClassMultiplicity SymmetricProductSpace.mk (Set.range ∘ D.lower)
      (Set.range ∘ D.upper) D.basepoint φ n) :
    M x - M' x ≡ M y - M' y [ZMOD (D.gradingIndeterminacy G : ℤ)] := by
  have := ((h x hx y hy φ μ n hμ hn).sub (h' x hx y hy φ μ n hμ hn)).add_right (M y - M' y)
  simp only [sub_self, zero_add] at this
  rwa [show M x - M y - (M' x - M' y) + (M y - M' y) = M x - M' x by ring] at this

/-- The degrees of the pairs carry formula (10) of Ozsváth and Szabó to `[x, i]`: the difference of
those of `[x, i]` and `[y, j]` is `μ - 2 n + 2 i - 2 j` modulo the indeterminacy. -/
theorem levelResidue_sub {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    {o : Manifold.Orientation (𝓡 3) Y} {D : AnalyticDiagram o} {G : Set D.Generator}
    {M : D.Generator → ℤ} (h : D.IsRelativeGrading G M) (x y : G) {L : Set ℤ} (i j : L)
    (φ : WhitneyClass (torus.model SymmetricProductSpace.mk (Set.range ∘ D.lower))
      (torus.model SymmetricProductSpace.mk (Set.range ∘ D.upper))
      (x.1 : D.SymProduct) (y.1 : D.SymProduct)) {μ n : ℤ}
    (hμ : HasClassMaslovIndex SymmetricProductSpace.mk (Set.range ∘ D.lower)
      (Set.range ∘ D.upper) φ μ)
    (hn : HasClassMultiplicity SymmetricProductSpace.mk (Set.range ∘ D.lower)
      (Set.range ∘ D.upper) D.basepoint φ n) :
    levelResidue (D.gradingIndeterminacy G) (fun x : G => M x) (x, i) -
        levelResidue (D.gradingIndeterminacy G) (fun x : G => M x) (y, j) ≡
      μ - 2 * n + (2 * (i : ℤ) - 2 * j) [ZMOD (D.gradingIndeterminacy G : ℤ)] := by
  refine ((Int.mod_modEq (levelDegree (fun x : G => M x) (x, i)) _).sub
    (Int.mod_modEq (levelDegree (fun x : G => M x) (y, j)) _)).trans ?_
  have := (h x.1 x.2 y.1 y.2 φ μ n hμ hn).add_right (2 * (i : ℤ) - 2 * j)
  simp only [levelDegree]
  rwa [show M x.1 + 2 * (i : ℤ) - (M y.1 + 2 * j) = M x.1 - M y.1 + (2 * i - 2 * j) by ring]

/-- Example: in every structure the sphere has a relatively graded plus homology. -/
theorem exists_isSpinPlusHomology_sphere
    (s : Manifold.VectorFieldClass (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :
    ∃ (V : ModuleCat.{0} (ZMod 2)[X]) (P : ℤ → AddSubgroup V),
      IsSpinPlusHomology (Manifold.sphereOrientation 3) s P := by
  obtain ⟨ι, -, -, -, hι, -⟩ := exists_isComplexHeegaardDiagram_clifford
  let G := ↥((cliffordDiagram hι).spinGenerators s)
  let L := Flavour.plus.levels
  refine ⟨levelHomology (fun (_ _ : G) (_ : ℤ) => (0 : ZMod 2)) L,
    homologyPiece (lowerLevel (ZMod 2) G L)
      (levelDifferential (fun (_ _ : G) (_ : ℤ) => (0 : ZMod 2)) L) (levelDegree fun _ => 0),
    cliffordDiagram hι, InvarianceSanity.isAdmissibleFor_of_eq_zero _ s
      (periodicDomain_eq_zero_cliffordDiagram hι) .plus,
    holdsForGenericPath_of_forall _ fun J _ =>
      ⟨⟨fun _ => 0, isRelativeGrading_clifford hι _ _⟩, ?_⟩⟩
  have key : ∀ (c c' : G → G → ℤ → ZMod 2), c = c' → HasRelativelyGradedEquiv (R := ZMod 2)
      (homologyPiece (lowerLevel (ZMod 2) G L) (levelDifferential c L) (levelDegree fun _ => 0))
      (homologyPiece (lowerLevel (ZMod 2) G L) (levelDifferential c' L)
        (levelDegree fun _ => 0)) := by
    rintro c _ rfl
    exact ⟨LinearEquiv.refl _ _, 0, fun k h => by simp⟩
  rw [show (cliffordDiagram hι).homologyDegree J .plus ((cliffordDiagram hι).spinGenerators s)
      ⟨fun _ => 0, isRelativeGrading_clifford hι _ _⟩ = _ from funext fun k =>
    homologyDegree_of_indeterminacy_eq_zero _ (gradingIndeterminacy_clifford hι _) _ _ _ k]
  exact key _ _ (funext fun x => funext fun y => funext fun n =>
    (levelCount_eq_zero hι J x.1 y.1 n).symm)

/-- Value: the plus homology of the sphere is a tower: `U` does not vanish on it, and its pieces
are non-zero in every second degree from the bottom one on and in no other. -/
theorem exists_isSpinPlusHomology_sphere_tower
    (s : Manifold.VectorFieldClass (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :
    ∃ (V : ModuleCat.{0} (ZMod 2)[X]) (P : ℤ → AddSubgroup V),
      IsSpinPlusHomology (Manifold.sphereOrientation 3) s P ∧
        (∃ v : V, (Polynomial.X : (ZMod 2)[X]) • v ≠ 0) ∧
        ∀ k, P k = ⊥ ↔ ¬ ∃ j : ℕ, k = 2 * (j : ℤ) := by
  obtain ⟨ι, -, -, -, hι, -⟩ := exists_isComplexHeegaardDiagram_clifford
  obtain ⟨⟨hU⟩, hG⟩ := InvarianceSanity.spinGenerators_cliffordDiagram hι s
  let G := ↥((cliffordDiagram hι).spinGenerators s)
  let x : G := ⟨hU.default, hG.symm ▸ Set.mem_univ _⟩
  let L := Flavour.plus.levels
  let δ := levelDifferential (fun (_ _ : G) (_ : ℤ) => (0 : ZMod 2)) L
  have hδ : δ = 0 := by
    refine Finsupp.lhom_ext' fun p => LinearMap.ext fun r => ?_
    simp [δ, levelDifferential]
  have hc : lowerLevel (ZMod 2) G L * δ = δ * lowerLevel (ZMod 2) G L := by
    rw [hδ, mul_zero, zero_mul]
  have hz : ∀ v, δ v = 0 := fun v => by rw [hδ]; rfl
  let i₁ : L := ⟨1, show (0 : ℤ) ≤ 1 by norm_num⟩
  let i₀ : L := ⟨0, show (0 : ℤ) ≤ 0 by norm_num⟩
  refine ⟨levelHomology (fun (_ _ : G) (_ : ℤ) => (0 : ZMod 2)) L,
    homologyPiece (lowerLevel (ZMod 2) G L) δ (levelDegree fun _ => 0),
    ⟨cliffordDiagram hι, InvarianceSanity.isAdmissibleFor_of_eq_zero _ s
      (periodicDomain_eq_zero_cliffordDiagram hι) .plus,
    holdsForGenericPath_of_forall _ fun J _ =>
      ⟨⟨fun _ => 0, isRelativeGrading_clifford hι _ _⟩, ?_⟩⟩,
    ⟨cls hc (Finsupp.single (x, i₁) 1) (hz _), ?_⟩, fun k => ?_⟩
  · have key : ∀ (c c' : G → G → ℤ → ZMod 2), c = c' → HasRelativelyGradedEquiv (R := ZMod 2)
        (homologyPiece (lowerLevel (ZMod 2) G L) (levelDifferential c L) (levelDegree fun _ => 0))
        (homologyPiece (lowerLevel (ZMod 2) G L) (levelDifferential c' L)
          (levelDegree fun _ => 0)) := by
      rintro c _ rfl
      exact ⟨LinearEquiv.refl _ _, 0, fun k h => by simp⟩
    rw [show (cliffordDiagram hι).homologyDegree J .plus ((cliffordDiagram hι).spinGenerators s)
        ⟨fun _ => 0, isRelativeGrading_clifford hι _ _⟩ = _ from funext fun k =>
      homologyDegree_of_indeterminacy_eq_zero _ (gradingIndeterminacy_clifford hι _) _ _ _ k]
    exact key _ _ (funext fun y => funext fun y' => funext fun n =>
      (levelCount_eq_zero hι J y.1 y'.1 n).symm)
  · intro h
    have h0 := (cls_eq_zero_iff hc _ (hz _)).1 ((X_smul_cls hc _ (hz _) (hz _)).symm.trans h)
    rw [lowerLevel_single x i₁ i₀ rfl, hδ, LinearMap.range_zero, Submodule.mem_bot,
      Finsupp.single_eq_zero] at h0
    exact one_ne_zero h0
  · constructor
    · rintro hbot ⟨j, rfl⟩
      let p : G × L := (x, ⟨j, show (0 : ℤ) ≤ j from Int.natCast_nonneg j⟩)
      have hmem : cls hc _ (hz (Finsupp.single p 1)) ∈
          homologyPiece (lowerLevel (ZMod 2) G L) δ (levelDegree fun _ => 0) (2 * (j : ℤ)) := by
        refine AddSubgroup.subset_closure ⟨_, ?_, rfl⟩
        rw [LinearEquiv.symm_apply_apply]
        exact Finsupp.single_mem_supported (ZMod 2) 1 (by simp [p, levelDegree])
      rw [hbot] at hmem
      have h0 := (cls_eq_zero_iff hc _ (hz _)).1 hmem
      rw [hδ, LinearMap.range_zero, Submodule.mem_bot, Finsupp.single_eq_zero] at h0
      exact one_ne_zero h0
    · intro hk
      refine eq_bot_iff.2 ((AddSubgroup.closure_le _).2 ?_)
      rintro _ ⟨⟨a, ha⟩, hs, rfl⟩
      obtain ⟨v, rfl⟩ := (Module.AEval'.of _).surjective a
      rw [LinearEquiv.symm_apply_apply, Finsupp.mem_supported'] at hs
      have : v = 0 := Finsupp.ext fun p => hs p fun e => hk ⟨(p.2 : ℤ).toNat, by
        have h0 : (0 : ℤ) ≤ p.2 := p.2.2
        simp only [Set.mem_ofPred_eq, levelDegree] at e
        omega⟩
      subst this
      exact (Submodule.Quotient.mk_eq_zero _).2 (by simp [Submodule.submoduleOf])

/-- Non-example: the zero module is not the relatively graded plus homology of a structure with
generators in the standard diagram, read on that diagram. -/
theorem not_hasRelativelyGradedEquiv_clifford (J : (cliffordDiagram hι).StructurePath) :
    ¬ HasRelativelyGradedEquiv (R := ZMod 2) (fun _ : ℤ => (⊥ : AddSubgroup (ZMod 2)[X]))
      ((cliffordDiagram hι).homologyDegree J .plus Set.univ
        ⟨fun _ => 5, isRelativeGrading_clifford hι _ _⟩) := by
  rintro ⟨φ, c, h⟩
  have hne := mt (homologyDegree_clifford hι J 5).1 fun h => h ⟨0, by norm_num⟩
  obtain ⟨x, hx, hx0⟩ := AddSubgroup.bot_or_exists_ne_zero _ |>.resolve_left hne
  have := (h (5 - c) (φ.symm x)).2 (by simpa using hx)
  exact hx0 (by simpa using congrArg φ (AddSubgroup.mem_bot.1 this))

end Sphere

section Diagram

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {o : Manifold.Orientation (𝓡 3) Y} {D : AnalyticDiagram o}

/-- In `CF^∞` the degrees of two pairs differ by `gr(x, y) + 2 i - 2 j` modulo the indeterminacy,
with `gr` the value that a class between the generators gives. -/
theorem levelDegree_sub {G : Set D.Generator} {M : D.Generator → ℤ}
    (h : D.IsRelativeGrading G M) (x y : G) (i j : Flavour.infinity.levels)
    (φ : WhitneyClass (torus.model SymmetricProductSpace.mk (Set.range ∘ D.lower))
      (torus.model SymmetricProductSpace.mk (Set.range ∘ D.upper))
      (x.1 : D.SymProduct) (y.1 : D.SymProduct)) {μ n : ℤ}
    (hμ : HasClassMaslovIndex SymmetricProductSpace.mk (Set.range ∘ D.lower)
      (Set.range ∘ D.upper) φ μ)
    (hn : HasClassMultiplicity SymmetricProductSpace.mk (Set.range ∘ D.lower)
      (Set.range ∘ D.upper) D.basepoint φ n) :
    levelDegree (fun x : G => M x) (x, i) - levelDegree (fun x : G => M x) (y, j) ≡
      (μ - 2 * n) + 2 * (i : ℤ) - 2 * (j : ℤ) [ZMOD (D.gradingIndeterminacy G : ℤ)] := by
  have := (h x.1 x.2 y.1 y.2 φ μ n hμ hn).add_right (2 * (i : ℤ) - 2 * j)
  simp only [levelDegree]
  rw [show M x.1 + 2 * (i : ℤ) - (M y.1 + 2 * j) = M x.1 - M y.1 + (2 * i - 2 * j) by ring,
    show μ - 2 * n + 2 * (i : ℤ) - 2 * j = μ - 2 * n + (2 * i - 2 * j) by ring]
  exact this

/-- In every flavour the differential lowers the degree by one modulo the indeterminacy. -/
theorem levelDifferential_degree {G : Set D.Generator} {M : D.Generator → ℤ}
    (h : D.IsRelativeGrading G M) (J : D.StructurePath) (L : Set ℤ) (p : G × L) :
    levelDifferential (fun x y : G => levelCount SymmetricProductSpace.mk (Set.range ∘ D.lower)
        (Set.range ∘ D.upper) D.basepoint J (x.1 : D.SymProduct) (y.1 : D.SymProduct)) L
      (Finsupp.single p 1) ∈ Finsupp.supported (ZMod 2) (ZMod 2)
        {p' | levelResidue (D.gradingIndeterminacy G) (fun x : G => M x) p' =
          (levelDegree (fun x : G => M x) p + -1) % (D.gradingIndeterminacy G : ℤ)} := by
  simp only [levelDifferential, Finsupp.linearCombination_single, one_smul]
  refine finsum_induction _ (zero_mem _) (fun _ _ => add_mem) fun p' => ?_
  by_cases hd : levelResidue (D.gradingIndeterminacy G) (fun x : G => M x) p' =
      (levelDegree (fun x : G => M x) p + -1) % (D.gradingIndeterminacy G : ℤ)
  · exact Finsupp.single_mem_supported _ _ hd
  suffices h0 : levelCount SymmetricProductSpace.mk (Set.range ∘ D.lower) (Set.range ∘ D.upper)
      D.basepoint J (p.1.1 : D.SymProduct) (p'.1.1 : D.SymProduct) ((p.2 : ℤ) - p'.2) = 0 by
    rw [h0, Finsupp.single_zero]
    exact zero_mem _
  unfold levelCount
  split_ifs with hn
  · rfl
  refine finsum_eq_zero_of_forall_eq_zero fun φ => if_neg ?_
  rintro ⟨hμ, -, hk⟩
  apply hd
  have := (h _ p.1.2 _ p'.1.2 φ 1 _ hμ ((hk _).2 rfl)).neg.add_right
    (M p.1 + 2 * (p'.2 : ℤ))
  simp only [levelResidue, levelDegree]
  exact (congrArg (· % _) (by ring)).trans (this.trans (congrArg (· % _) (by ring)))

/-- With no indeterminacy the differential lowers the integer degree by one. -/
theorem levelDifferential_degree_of_eq_zero {G : Set D.Generator} {M : D.Generator → ℤ}
    (h : D.IsRelativeGrading G M) (h0 : D.gradingIndeterminacy G = 0) (J : D.StructurePath)
    (L : Set ℤ) (p : G × L) :
    levelDifferential (fun x y : G => levelCount SymmetricProductSpace.mk (Set.range ∘ D.lower)
        (Set.range ∘ D.upper) D.basepoint J (x.1 : D.SymProduct) (y.1 : D.SymProduct)) L
      (Finsupp.single p 1) ∈ Finsupp.supported (ZMod 2) (ZMod 2)
        {p' | levelDegree (fun x : G => M x) p' = levelDegree (fun x : G => M x) p + -1} := by
  simpa [h0, levelResidue] using levelDifferential_degree h J L p

/-- `U` lowers the degree of a pair by two, so it carries the piece of degree `k` into that of
degree `k - 2`. -/
theorem X_smul_mem_homologyDegree (J : D.StructurePath) (f : Flavour) (G : Set D.Generator)
    (M : {M : D.Generator → ℤ // D.IsRelativeGrading G M}) {k : ℤ} {v : D.homology J f G}
    (hv : v ∈ D.homologyDegree J f G M k) :
    (Polynomial.X : (ZMod 2)[X]) • v ∈ D.homologyDegree J f G M (k - 2) := by
  have := X_smul_mem_homologyPiece _ (fun r => (r - 2) % (D.gradingIndeterminacy G : ℤ))
    (fun p => ?_) hv
  · rw [AnalyticDiagram.homologyDegree, ← Int.emod_sub_emod]
    exact this
  classical
  simp only [lowerLevel, Finsupp.linearCombination_single, one_smul]
  split_ifs with hp
  · refine Finsupp.single_mem_supported _ _ ?_
    simp only [Set.mem_ofPred_eq, levelResidue, levelDegree, Int.emod_sub_emod]
    congr 1
    ring
  · exact zero_mem _

/-- The degrees count modulo the indeterminacy: adding it to `k` gives the same piece. -/
theorem homologyDegree_add_indeterminacy (J : D.StructurePath) (f : Flavour) (G : Set D.Generator)
    (M : {M : D.Generator → ℤ // D.IsRelativeGrading G M}) (k : ℤ) :
    D.homologyDegree J f G M (k + D.gradingIndeterminacy G) = D.homologyDegree J f G M k := by
  rw [AnalyticDiagram.homologyDegree, Int.add_emod_right, AnalyticDiagram.homologyDegree]

/-- For a relative grading without indeterminacy and a differential that commutes with `U` the
graded pieces are a direct sum decomposition of the homology. -/
theorem iSupIndep_homologyDegree {G : Set D.Generator}
    (M : {M : D.Generator → ℤ // D.IsRelativeGrading G M}) (h0 : D.gradingIndeterminacy G = 0)
    (J : D.StructurePath) (f : Flavour)
    (hc : lowerLevel (ZMod 2) G f.levels *
      levelDifferential (fun x y : G => levelCount SymmetricProductSpace.mk (Set.range ∘ D.lower)
        (Set.range ∘ D.upper) D.basepoint J (x.1 : D.SymProduct) (y.1 : D.SymProduct)) f.levels =
      levelDifferential (fun x y : G => levelCount SymmetricProductSpace.mk (Set.range ∘ D.lower)
        (Set.range ∘ D.upper) D.basepoint J (x.1 : D.SymProduct) (y.1 : D.SymProduct)) f.levels *
      lowerLevel (ZMod 2) G f.levels) :
    iSupIndep (D.homologyDegree J f G M) ∧ ⨆ k, D.homologyDegree J f G M k = ⊤ := by
  rw [show D.homologyDegree J f G M = _ from
    funext fun k => homologyDegree_of_indeterminacy_eq_zero D h0 J f M k]
  exact ⟨iSupIndep_homologyPiece _ hc fun p =>
      levelDifferential_degree_of_eq_zero M.2 h0 J f.levels p,
    iSup_homologyPiece _ hc fun p => levelDifferential_degree_of_eq_zero M.2 h0 J f.levels p⟩

/-- A function with equal values at two generators is no relative grading once a class between
them has `μ - 2 n` outside the multiples of the indeterminacy. -/
theorem not_isRelativeGrading_of_eq {G : Set D.Generator} {M : D.Generator → ℤ} {x y : D.Generator}
    (hx : x ∈ G) (hy : y ∈ G) (hM : M x = M y)
    (φ : WhitneyClass (torus.model SymmetricProductSpace.mk (Set.range ∘ D.lower))
      (torus.model SymmetricProductSpace.mk (Set.range ∘ D.upper))
      (x : D.SymProduct) (y : D.SymProduct)) {μ n : ℤ}
    (hμ : HasClassMaslovIndex SymmetricProductSpace.mk (Set.range ∘ D.lower)
      (Set.range ∘ D.upper) φ μ)
    (hn : HasClassMultiplicity SymmetricProductSpace.mk (Set.range ∘ D.lower)
      (Set.range ∘ D.upper) D.basepoint φ n)
    (hne : ¬ (D.gradingIndeterminacy G : ℤ) ∣ μ - 2 * n) : ¬ D.IsRelativeGrading G M :=
  fun h => hne (by
    have := (h x hx y hy φ μ n hμ hn).dvd
    rwa [hM, sub_self, sub_zero] at this)

end Diagram

section TorusBigon

open FloerAnalysis Complex Set

/-- The wave is one simple closed curve and crosses the meridian transversally. -/
theorem isCurveFamily_wave :
    CurveFamily.IsCurveFamily TorusSlopes.flat ∧ CurveFamily.IsCurveFamily (SineBigon.wave 1) ∧
      CurveFamily.Crosses TorusSlopes.flat (SineBigon.wave 1) := by
  refine ⟨TorusSlopes.flat_eq ▸ TorusSlopes.isCurveFamily_sloped 0,
    ⟨fun _ u v h => congrArg Prod.fst h, fun i j h => absurd (Subsingleton.elim i j) h,
      fun k => SineBigon.contMDiff_wave 1 k, fun k s => ?_⟩, fun i j s t h => ?_⟩
  · obtain ⟨x, rfl⟩ := Circle.exp_surjective s
    intro h
    simpa [SineBigon.velocity_wave] using congrArg Complex.re h
  · obtain ⟨x, rfl⟩ := Circle.exp_surjective t
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 ((congrArg Prod.snd h :
      (1 : Circle) = Circle.exp (1 * (Circle.exp x : ℂ).im)).symm.trans Circle.exp_zero.symm)
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im] at hm
    have hsin : Real.sin x = 0 := by
      have h1 := Real.neg_one_le_sin x
      have h2 := Real.sin_le_one x
      rcases lt_trichotomy m 0 with hm' | rfl | hm'
      · have : (m : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hm'
        nlinarith [Real.pi_gt_three]
      · simpa using hm
      · have : (1 : ℝ) ≤ m := by exact_mod_cast hm'
        nlinarith [Real.pi_gt_three]
    rcases Real.sin_eq_zero_iff_cos_eq.1 hsin with e | e <;>
      simp [TorusSlopes.velocity_flat, SineBigon.velocity_wave, e]

/-- A class from a crossing to itself has Maslov index zero and no other. -/
theorem eq_zero_of_hasClassMaslovIndex_wave {x : SymmetricProductSpace AngleTorus 1}
    (φ : WhitneyClass (torus fun k => range (TorusSlopes.flat k))
      (torus fun k => range (SineBigon.wave 1 k)) x x) {μ : ℤ}
    (h : HasClassMaslovIndex SymmetricProductSpace.mk (fun k => range (TorusSlopes.flat k))
      (fun k => range (SineBigon.wave 1 k)) φ μ) : μ = 0 := by
  obtain ⟨ha, hb, hab⟩ := isCurveFamily_wave
  refine (DiagramClasses.existsUnique_hasClassMaslovIndex ha hb hab φ).unique h
    (ComplementaryLemmas.WaveLoops.isMaslovIndex_zero ha hb hab (fun k s => ?_) (fun k s => ?_) φ)
  · simp [TorusSlopes.velocity_flat]
  · obtain ⟨t, rfl⟩ := Circle.exp_surjective s
    simp [SineBigon.velocity_wave]

/-- For the meridian, a sine wave over it and a basepoint outside the levels of their bigon, no
constant function is a relative grading of the two crossings: the indeterminacy is even and one of
the bigons has index one and multiplicity zero. -/
theorem not_isRelativeGradingModel_const {a b : Fin 1 → Set AngleTorus}
    (ha : a = fun i => Set.range (TorusSlopes.flat i))
    (hb : b = fun i => Set.range (SineBigon.wave 1 i)) {z : AngleTorus}
    (hz : ∀ r ∈ Set.Icc (0 : ℝ) 1, z.2 ≠ Circle.exp r) (k : ℤ) :
    ¬ IsRelativeGradingModel SymmetricProductSpace.mk a b z Set.univ (fun _ => k) := by
  subst ha hb
  intro h
  obtain ⟨x, y, -, φ, hμ, hn⟩ := SineBigon.exists_class one_pos
  have := (h x trivial y trivial φ 1 0 hμ (hn _ hz)).dvd
  rw [sub_self, sub_zero, mul_zero, sub_zero] at this
  have h2 := (dvd_gradingIndeterminacyModel (c := 2) fun x _ ψ μ n hμ' _ => ?_).trans this
  · norm_num at h2
  · rw [eq_zero_of_hasClassMaslovIndex_wave ψ hμ']
    exact ⟨-n, by ring⟩

/-- A point with second angle `π` is outside the levels of the bigon. -/
theorem exp_pi_ne {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) : Circle.exp Real.pi ≠ Circle.exp r := by
  intro h
  have := SphereCircleFinger.eq_of_exp_eq h (by
    rw [abs_lt]; constructor <;> linarith [hr.1, hr.2, Real.pi_gt_three])
  linarith [hr.2, Real.pi_gt_three]

/-- Non-example: on the symmetric product of the torus, for the meridian, a sine wave over it and
the basepoint `(1, -1)` outside their bigons, no constant function is a relative grading. -/
theorem not_isRelativeGradingModel_wave_const (k : ℤ) :
    ¬ IsRelativeGradingModel SymmetricProductSpace.mk
      (fun i => Set.range (TorusSlopes.flat i)) (fun i => Set.range (SineBigon.wave 1 i))
      (AngleTorus.mk 1 (Circle.exp Real.pi)) Set.univ (fun _ => k) :=
  not_isRelativeGradingModel_const rfl rfl (fun _ => exp_pi_ne) k

attribute [local instance] SphereCircleModel.fact_finrank SphereCircleModel.chartedSpace
  SphereCircleModel.isManifold

/-- Non-example: in the genus one diagram of `S² × S¹` with two generators and the basepoint
outside their bigons, no constant function is a relative grading. -/
theorem not_isRelativeGrading_sphereCircle_const (k : ℤ) :
    ¬ (SphereCircleFinger.diagram SphereCircleFinger.inclusion_torusBasepoint_mem).IsRelativeGrading
      Set.univ fun _ => k :=
  not_isRelativeGradingModel_const
    (funext fun i => (Equiv.mulRight SphereCircleFinger.half).surjective.range_comp
      (TorusSlopes.flat i))
    (funext fun i => (Equiv.mulRight SphereCircleFinger.half).surjective.range_comp
      (SineBigon.wave 1 i))
    (fun _ => exp_pi_ne) k

end TorusBigon

section Waves

open FloerAnalysis SphereCircleWaves ComplementaryLemmas.WaveLoops

attribute [local instance] SphereCircleModel.fact_finrank SphereCircleModel.chartedSpace
  SphereCircleModel.isManifold

/-- Between the two waves a class from a generator to itself has `μ - 2 n = -2 n`, and `n` may be
one at a point between them. -/
theorem gradingIndeterminacyModel_waves
    {G : Set ↥(torus (Set.range ∘ curve 0) ∩ torus (Set.range ∘ curve Complex.I))}
    (hG : G.Nonempty) : gradingIndeterminacyModel SymmetricProductSpace.mk (Set.range ∘ curve 0)
      (Set.range ∘ curve Complex.I) FurtherNotions.ChernSquare.inside G = 2 := by
  obtain ⟨x, hx⟩ := hG
  obtain ⟨φ, hφ⟩ := exists_loop x.2
  have h := gradingIndeterminacyModel_dvd hx φ ((isMaslovIndex_iff φ 0).2 rfl) hφ
  refine Nat.dvd_antisymm (Int.natCast_dvd_natCast.1 (by simpa using h))
    (Int.natCast_dvd_natCast.1 (dvd_gradingIndeterminacyModel fun y _ ψ μ n hμ _ => ?_))
  rw [(isMaslovIndex_iff ψ μ).1 hμ]
  exact ⟨-n, by push_cast; ring⟩

/-- Value: with the basepoint between the two waves of the diagram of `S² × S¹` every non-empty set
of generators has indeterminacy two. -/
theorem gradingIndeterminacy_waves {G : Set (diagram inclusion_inside_mem).Generator}
    (hG : G.Nonempty) : (diagram inclusion_inside_mem).gradingIndeterminacy G = 2 :=
  gradingIndeterminacyModel_waves hG

/-- No disks are counted from a generator to itself. -/
theorem levelCount_waves (J : (diagram inclusion_inside_mem).StructurePath)
    (x : (diagram inclusion_inside_mem).Generator) (n : ℤ) :
    levelCount SymmetricProductSpace.mk (Set.range ∘ (diagram inclusion_inside_mem).lower)
      (Set.range ∘ (diagram inclusion_inside_mem).upper)
      (diagram inclusion_inside_mem).basepoint J
      (x : (diagram inclusion_inside_mem).SymProduct)
      (x : (diagram inclusion_inside_mem).SymProduct) n = 0 := by
  unfold levelCount
  split_ifs
  · rfl
  · exact finsum_eq_zero_of_forall_eq_zero fun φ => if_neg fun h =>
      one_ne_zero ((isMaslovIndex_iff φ 1).1 h.1)

/-- Value: there degrees count modulo two.  The hat group of one generator `x` alone is in the
degrees of the parity of `M x`. -/
theorem homologyDegree_waves (x : (diagram inclusion_inside_mem).Generator)
    (J : (diagram inclusion_inside_mem).StructurePath)
    (M : {M // (diagram inclusion_inside_mem).IsRelativeGrading {x} M}) (k : ℤ) :
    (diagram inclusion_inside_mem).homologyDegree J .hat {x} M k = ⊥ ↔ ¬ M.1 x ≡ k [ZMOD 2] := by
  refine (homologyPiece_eq_bot_iff ((congrArg (levelDifferential · _) (funext fun ⟨y, hy⟩ =>
    funext fun ⟨y', hy'⟩ => funext fun n => ?_)).trans levelDifferential_zero) _ _).trans ?_
  · rw [gradingIndeterminacy_waves (Set.singleton_nonempty x)]
    refine ⟨fun h => ?_, ?_⟩
    · have := h (⟨x, rfl⟩, ⟨0, rfl⟩)
      simpa [levelResidue, levelDegree, Int.ModEq] using this
    · rintro h ⟨⟨y, hy⟩, i, hi⟩ e
      obtain rfl := Set.mem_singleton_iff.1 hy
      obtain rfl : i = 0 := hi
      exact h (by simpa [levelResidue, levelDegree, Int.ModEq] using e)
  · obtain rfl := Set.mem_singleton_iff.1 hy
    obtain rfl := Set.mem_singleton_iff.1 hy'
    exact levelCount_waves J _ n

end Waves

section WellDefined

open Set FloerAnalysis WhitneyPath

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {o : Manifold.Orientation (𝓡 3) Y} (D : AnalyticDiagram o)

/-- The circles of a diagram are two crossing families of curves. -/
theorem crossing_families :
    CurveFamily.IsCurveFamily D.lower ∧ CurveFamily.IsCurveFamily D.upper ∧
      CurveFamily.Crosses D.lower D.upper :=
  DiagramClasses.isCurveFamily_and_crosses D.isDiagram (a := D.lower) (b := D.upper)
    fun _ _ => ⟨rfl, rfl⟩

/-- The basepoint of a diagram lies on none of its circles. -/
theorem basepoint_notMem (k : Fin (D.genus + 1 - 1)) :
    D.basepoint ∉ range (D.lower k) ∧ D.basepoint ∉ range (D.upper k) :=
  DiagramClasses.basepoint_notMem D.isDiagram (a := D.lower) (b := D.upper)
    (fun _ _ => ⟨rfl, rfl⟩) (w' := fun _ : Fin 1 => D.basepoint) (fun _ => rfl) 0 k

/-- The Maslov index is a function on classes: in every diagram each class of Whitney disks has
one index and only one. -/
theorem existsUnique_isMaslovIndex {x y : D.SymProduct}
    (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x y) :
    ∃! μ, IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ μ := by
  obtain ⟨ha, hb, hab⟩ := crossing_families D
  exact DiagramClasses.existsUnique_hasClassMaslovIndex ha hb hab φ

/-- The index of a disk of a diagram does not depend on the complex linear trivialisation, the
lifts of the angles or the tangent vectors that are used to compute it. -/
theorem maslovIndex_eq_of_trivializations {x y : D.SymProduct}
    {u : C(Metric.closedBall (0 : ℂ) 1, D.SymProduct)} {μ μ' : ℤ}
    (h : HasMaslovIndex SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper) x y u μ)
    (h' : HasMaslovIndex SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper) x y u μ') :
    μ = μ' := by
  obtain ⟨ha, hb, hab⟩ := crossing_families D
  obtain ⟨hta, htb, htr⟩ := ClassMaslov.tangentLines ha hb hab
  have : IsManifold 𝓘(ℂ, Fin (D.genus + 1 - 1) → ℂ) 1 D.SymProduct :=
    IsManifold.of_le (n := ω) le_top
  exact MaslovUnique.hasMaslovIndex_unique_of_fibres
    (fun p p' => (SymmetricProductSpace.mk_eq_mk_iff p p').1) ha.disjoint hb.disjoint hta htb htr
    h h'

/-- Each class also has one multiplicity at the basepoint and only one. -/
theorem existsUnique_multiplicity_basepoint {x y : D.SymProduct}
    (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x y) :
    ∃! n, HasClassMultiplicity SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper)
      D.basepoint φ n := by
  obtain ⟨n, hn⟩ := CLS.exists_hasClassMultiplicity (fun k => (basepoint_notMem D k).1)
    (fun k => (basepoint_notMem D k).2) φ
  exact ⟨n, hn, fun m hm => DiagramClasses.hasClassMultiplicity_unique
    (fun k => (basepoint_notMem D k).1) (fun k => (basepoint_notMem D k).2) hm hn⟩

/-- The formula of the diagram is that of the model of the symmetric product. -/
theorem isRelativeGrading_iff_model {G : Set D.Generator} {M : D.Generator → ℤ} :
    D.IsRelativeGrading G M ↔ IsRelativeGradingModel SymmetricProductSpace.mk (range ∘ D.lower)
      (range ∘ D.upper) D.basepoint G M :=
  Iff.rfl

/-- The modulus in the relative grading is the indeterminacy of the diagram. -/
theorem isRelativeGrading_iff {G : Set D.Generator} {M : D.Generator → ℤ} :
    D.IsRelativeGrading G M ↔ ∀ x ∈ G, ∀ y ∈ G, ∀ (φ : WhitneyClass (torus (range ∘ D.lower))
      (torus (range ∘ D.upper)) (x : D.SymProduct) y) (μ n : ℤ),
      IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ μ →
      HasClassMultiplicity SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper)
        D.basepoint φ n →
      M x - M y ≡ μ - 2 * n [ZMOD (D.gradingIndeterminacy G : ℤ)] :=
  Iff.rfl

/-- Indices and multiplicities add under composition of classes. -/
theorem exists_class_trans {x y z : D.Generator}
    {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) (x : D.SymProduct) y}
    {ψ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) (y : D.SymProduct) z}
    {μ ν n m : ℤ} (hμ : IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ μ)
    (hν : IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) ψ ν)
    (hn : HasClassMultiplicity SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper)
      D.basepoint φ n)
    (hm : HasClassMultiplicity SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper)
      D.basepoint ψ m) :
    ∃ χ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) (x : D.SymProduct) z,
      IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) χ (μ + ν) ∧
      HasClassMultiplicity SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper)
        D.basepoint χ (n + m) := by
  obtain ⟨ha, hb, hab⟩ := crossing_families D
  let χ := (classEquiv x.2 z.2).symm ((classEquiv x.2 y.2 φ).trans (classEquiv y.2 z.2 ψ))
  obtain ⟨r, hr, -⟩ := existsUnique_isMaslovIndex D χ
  obtain ⟨k, hk, -⟩ := existsUnique_multiplicity_basepoint D χ
  obtain rfl := MaslovSplice.maslovIndex_trans ha hb hab x.2 y.2 z.2 hμ hν hr
  obtain rfl := hasClassMultiplicity_trans SymmetricProductSpace.isQuotientMap_mk
    SymmetricProductSpace.mk_eq_mk_iff (fun k => (basepoint_notMem D k).1)
    (fun k => (basepoint_notMem D k).2) x.2 y.2 z.2 (χ := χ) (Equiv.apply_symm_apply _ _) hn hm hk
  exact ⟨χ, hr, hk⟩

/-- Formula (10) of the source does not depend on the class: two classes with the same ends give
the same `μ - 2 n` modulo the indeterminacy. -/
theorem gr_modEq {G : Set D.Generator} {x y : D.Generator} (hx : x ∈ G)
    {φ φ' : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
      (x : D.SymProduct) y} {μ μ' n n' : ℤ}
    (hμ : IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ μ)
    (hμ' : IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ' μ')
    (hn : HasClassMultiplicity SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper)
      D.basepoint φ n)
    (hn' : HasClassMultiplicity SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper)
      D.basepoint φ' n') :
    μ - 2 * n ≡ μ' - 2 * n' [ZMOD (D.gradingIndeterminacy G : ℤ)] := by
  let ψ := (classEquiv y.2 x.2).symm (classEquiv x.2 y.2 φ).symm
  obtain ⟨ν, hν, -⟩ := existsUnique_isMaslovIndex D ψ
  obtain ⟨m, hm, -⟩ := existsUnique_multiplicity_basepoint D ψ
  obtain ⟨χ, hχ, hχn⟩ := exists_class_trans D hμ hν hn hm
  obtain ⟨χ', hχ', hχn'⟩ := exists_class_trans D hμ' hν hn' hm
  have h1 := gradingIndeterminacyModel_dvd (z := D.basepoint) hx χ hχ hχn
  have h2 := gradingIndeterminacyModel_dvd (z := D.basepoint) hx χ' hχ' hχn'
  have h := dvd_sub h2 h1
  rw [show μ' + ν - 2 * (n' + m) - (μ + ν - 2 * (n + m)) = μ' - 2 * n' - (μ - 2 * n) by ring] at h
  exact Int.modEq_iff_dvd.2 h

/-- Example of the source's kind in every diagram: for any set of generators a relative grading
exists. -/
theorem exists_isRelativeGrading (G : Set D.Generator) : ∃ M, D.IsRelativeGrading G M := by
  classical
  let r : Setoid ↥G :=
    ⟨fun x y => Nonempty (WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
        (x.1 : D.SymProduct) y.1),
      ⟨fun x => ⟨(classEquiv x.1.2 x.1.2).symm (Path.Homotopic.Quotient.refl _)⟩,
        fun {x y} ⟨φ⟩ => ⟨(classEquiv y.1.2 x.1.2).symm (classEquiv x.1.2 y.1.2 φ).symm⟩,
        fun {x y z} ⟨φ⟩ ⟨ψ⟩ => ⟨(classEquiv x.1.2 z.1.2).symm
          ((classEquiv x.1.2 y.1.2 φ).trans (classEquiv y.1.2 z.1.2 ψ))⟩⟩⟩
  let rep : ↥G → ↥G := fun x => (Quotient.mk r x).out
  have ψ := fun x : ↥G => (show r x (rep x) from
    r.symm (Quotient.exact (Quotient.out_eq (Quotient.mk r x)))).some
  choose μ₀ hμ₀ using fun x => (existsUnique_isMaslovIndex D (ψ x)).exists
  choose n₀ hn₀ using fun x => (existsUnique_multiplicity_basepoint D (ψ x)).exists
  refine ⟨fun x => if h : x ∈ G then μ₀ ⟨x, h⟩ - 2 * n₀ ⟨x, h⟩ else 0,
    fun x hx y hy φ μ n hμ hn => ?_⟩
  simp only [dif_pos hx, dif_pos hy]
  have he : rep ⟨x, hx⟩ = rep ⟨y, hy⟩ := congrArg Quotient.out (Quotient.sound (s := r) ⟨φ⟩)
  suffices ∀ (z : ↥G) (χ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
      (y : D.SymProduct) z.1) (ν m : ℤ), z = rep ⟨x, hx⟩ →
      IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) χ ν →
      HasClassMultiplicity SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper)
        D.basepoint χ m →
      μ₀ ⟨x, hx⟩ - 2 * n₀ ⟨x, hx⟩ ≡ μ - 2 * n + (ν - 2 * m)
        [ZMOD (D.gradingIndeterminacy G : ℤ)] by
    have h := (this _ (ψ ⟨y, hy⟩) _ _ he.symm (hμ₀ _) (hn₀ _)).sub_right
      (μ₀ ⟨y, hy⟩ - 2 * n₀ ⟨y, hy⟩)
    rwa [add_sub_cancel_right] at h
  rintro z χ ν m rfl hν hm
  obtain ⟨ξ, hξ, hξn⟩ := exists_class_trans D hμ hν hn hm
  have h := gr_modEq D hx (hμ₀ ⟨x, hx⟩) hξ (hn₀ ⟨x, hx⟩) hξn
  rwa [show μ + ν - 2 * (n + m) = μ - 2 * n + (ν - 2 * m) by ring] at h

end WellDefined

section Crossings

open Set FloerAnalysis SphereCircleFinger

attribute [local instance] SphereCircleModel.fact_finrank SphereCircleModel.chartedSpace
  SphereCircleModel.isManifold

/-- Example: in the diagram of `S² × S¹` with the basepoint off the band there is a relative
grading, and under it one generator is an odd number above the other. -/
theorem exists_isRelativeGrading_sphereCircle :
    ∃ x y : (diagram inclusion_torusBasepoint_mem).Generator,
      ∃ M, (diagram inclusion_torusBasepoint_mem).IsRelativeGrading univ M ∧
        ¬ (2 : ℤ) ∣ M x - M y := by
  suffices ∀ (a b : Fin 1 → Set AngleTorus), a = (fun i => range (TorusSlopes.flat i)) →
      b = (fun i => range (SineBigon.wave 1 i)) →
      ∀ M, IsRelativeGradingModel SymmetricProductSpace.mk a b torusBasepoint univ M →
        ∃ x y : ↥(torus a ∩ torus b), ¬ (2 : ℤ) ∣ M x - M y by
    obtain ⟨M, hM⟩ := exists_isRelativeGrading (diagram inclusion_torusBasepoint_mem) univ
    obtain ⟨x, y, h⟩ := this _ _
      (funext fun i => (Equiv.mulRight half).surjective.range_comp (TorusSlopes.flat i))
      (funext fun i => (Equiv.mulRight half).surjective.range_comp (SineBigon.wave 1 i)) M hM
    exact ⟨x, y, M, hM, h⟩
  rintro _ _ rfl rfl M hM
  obtain ⟨x, y, -, φ, hμ, hn⟩ := SineBigon.exists_class one_pos
  refine ⟨x, y, fun h2 => ?_⟩
  have h := (hM x trivial y trivial φ 1 0 hμ (hn _ fun r hr => exp_pi_ne hr)).dvd
  have h0 : (2 : ℤ) ∣ (gradingIndeterminacyModel SymmetricProductSpace.mk
      (fun i => range (TorusSlopes.flat i)) (fun i => range (SineBigon.wave 1 i))
      torusBasepoint univ : ℤ) :=
    dvd_gradingIndeterminacyModel fun x _ ψ μ n hμ' _ => by
      rw [eq_zero_of_hasClassMaslovIndex_wave ψ hμ']
      exact ⟨-n, by ring⟩
  have := dvd_add (h0.trans h) h2
  norm_num at this

end Crossings

section ChernClass

open Set Module FloerAnalysis

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {o : Manifold.Orientation (𝓡 3) Y} {s : Manifold.VectorFieldClass (𝓡 3) Y}
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
  (ho : ∀ x, ((he.toBasisAt (mem_univ x)).reindex
    (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun x)
  (D : AnalyticDiagram o)
include he ho

/-- Theorem 4.9 of the source: the Maslov index of a periodic class `ψ` at a generator of `s`, of
multiplicity zero at the basepoint, is the value `⟨c₁(s), H(ψ)⟩` on its domain. -/
theorem hasChernPairing_maslovIndex (hg : 0 < D.genus) {x : D.Generator}
    (hx : x ∈ D.spinGenerators s)
    {ψ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) (x : D.SymProduct) x}
    {μ : ℤ} (hμ : IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) ψ μ) {f : D.Surface → ℤ}
    (hf : FloerAnalysis.IsDomain (range ∘ D.lower) (range ∘ D.upper) ψ f)
    (hz : f D.basepoint = 0) :
    HasChernPairing o D.lowerBody D.upperBody (fun i => D.inclusion ∘ D.lower i)
      (fun i => D.inclusion ∘ D.upper i) (Function.extend D.inclusion f 0) s μ :=
  ChernNumbers.hasChernPairing_maslovIndex he ho D hg hx hμ hf hz

/-- The source's formula for the indeterminacy, `d(s) = gcd ⟨c₁(s), ξ⟩` over all `ξ ∈ H₂(Y; ℤ)`: an
integer divides the indeterminacy of the generators of `s` exactly when it divides `⟨c₁(s), ξ⟩` for
every `ξ`.  Here `ξ` is Poincaré dual to a map `θ` to the circle, and `⟨c₁(s), ξ⟩` is twice the
degree of `(θ, u / |u|)` to `S¹ × S²` for a field `u` of class `s`. -/
theorem dvd_gradingIndeterminacy_iff_degree (hs : (D.spinGenerators s).Nonempty)
    {u : (x : Y) → TangentSpace (𝓡 3) x} (hu : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) u)
    (hus : Manifold.VectorFieldClass.mk u hu = s)
    (hsm : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y)) (c : ℤ) :
    c ∣ D.gradingIndeterminacy (D.spinGenerators s) ↔ ∀ θ : Y → ℂ,
      ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ θ → (∀ x, ‖θ x‖ = 1) → ∀ k : ℤ,
        (k : ℝ) = 2 * SeibergWitten.IsTuraevClass.degree o he θ u → c ∣ k :=
  ChernNumbers.dvd_gradingIndeterminacy_iff_degree he ho D hs hu hus hsm c

/-- The same over the classes `H(φ)` of the periodic domains `φ` of the diagram. -/
theorem dvd_gradingIndeterminacy_iff_chernPairing (hs : (D.spinGenerators s).Nonempty) (c : ℤ) :
    c ∣ D.gradingIndeterminacy (D.spinGenerators s) ↔ ∀ (φ : Y → ℤ) (k : ℤ),
      HasChernPairing o D.lowerBody D.upperBody (fun i => D.inclusion ∘ D.lower i)
        (fun i => D.inclusion ∘ D.upper i) φ s k → c ∣ k :=
  ChernNumbers.dvd_gradingIndeterminacy_iff he ho D hs c

/-- So the indeterminacy is a number of the manifold and the structure, the same for every diagram
with generators of `s`. -/
theorem gradingIndeterminacy_eq (D' : AnalyticDiagram o) (hs : (D.spinGenerators s).Nonempty)
    (hs' : (D'.spinGenerators s).Nonempty) :
    D.gradingIndeterminacy (D.spinGenerators s) =
      D'.gradingIndeterminacy (D'.spinGenerators s) := by
  obtain ⟨v, rfl⟩ := Quotient.exists_rep s
  obtain ⟨u, hu, hsm, hus⟩ := SpinAdmissible.exists_contMDiff_field he v.2
  have h := fun c => (dvd_gradingIndeterminacy_iff_degree he ho D hs hu hus hsm c).trans
    (dvd_gradingIndeterminacy_iff_degree he ho D' hs' hu hus hsm c).symm
  exact Nat.dvd_antisymm (Int.natCast_dvd_natCast.1 ((h _).1 dvd_rfl))
    (Int.natCast_dvd_natCast.1 ((h _).2 dvd_rfl))

end ChernClass

section Lens

open FloerAnalysis FloerAnalysis.LensDomains Manifold3

/-- On a plus complex the coefficient of `U v` at `[x, i]` is that of `v` at `[x, i + 1]`. -/
theorem lowerLevel_plus_apply {R : Type*} [CommRing R] {G : Type*}
    (v : G × Flavour.plus.levels →₀ R) (x : G) (i j : Flavour.plus.levels)
    (h : (j : ℤ) = i + 1) : lowerLevel R G Flavour.plus.levels v (x, i) = v (x, j) := by
  classical
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add v w hv hw => rw [map_add, Finsupp.add_apply, Finsupp.add_apply, hv, hw]
  | single p r =>
    obtain ⟨y, k⟩ := p
    rw [show Finsupp.single (y, k) r = r • Finsupp.single (y, k) (1 : R) by simp, map_smul]
    by_cases hk : (k : ℤ) - 1 ∈ Flavour.plus.levels
    · rw [lowerLevel_single y k ⟨_, hk⟩ rfl]
      simp only [Finsupp.smul_apply, Finsupp.single_apply, Prod.mk.injEq, Subtype.ext_iff]
      exact congrArg (r • ·) (if_congr (and_congr_right fun _ => by omega) rfl rfl)
    · rw [lowerLevel_single_eq_zero y k hk, smul_zero, Finsupp.zero_apply, Finsupp.smul_apply,
        Finsupp.single_eq_of_ne, smul_zero]
      rintro e
      have h0 : (0 : ℤ) ≤ i := i.2
      have h1 : ¬ (0 : ℤ) ≤ k - 1 := hk
      have := congrArg (fun p : G × Flavour.plus.levels => (p.2 : ℤ)) e
      simp only at this
      omega

/-- With one generator and nothing counted `HF⁺` is one tower: `U` kills one class beside zero, and
is onto. -/
theorem tower_of_unique {G : Type*} [Unique G] :
    (∃! v : levelHomology (fun (_ _ : G) (_ : ℤ) => (0 : ZMod 2)) Flavour.plus.levels,
      v ≠ 0 ∧ (X : (ZMod 2)[X]) • v = 0) ∧
    ∀ v : levelHomology (fun (_ _ : G) (_ : ℤ) => (0 : ZMod 2)) Flavour.plus.levels,
      ∃ w, (X : (ZMod 2)[X]) • w = v := by
  let L := Flavour.plus.levels
  let δ := levelDifferential (fun (_ _ : G) (_ : ℤ) => (0 : ZMod 2)) L
  have hδ : δ = 0 := levelDifferential_zero
  have h : lowerLevel (ZMod 2) G L * δ = δ * lowerLevel (ZMod 2) G L := by
    rw [hδ, mul_zero, zero_mul]
  have hc : ∀ w, δ w = 0 := fun w => by rw [hδ]; rfl
  have h0 : ∀ w, cls h w (hc w) = 0 ↔ w = 0 := fun w => by
    rw [cls_eq_zero_iff, hδ, LinearMap.range_zero, Submodule.mem_bot]
  have hs : ∀ v, ∃ w, cls h w (hc w) = v := fun v => by
    obtain ⟨⟨a, ha⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ v
    obtain ⟨w, rfl⟩ := (Module.AEval'.of _).surjective a
    exact ⟨w, rfl⟩
  let i₀ : L := ⟨0, le_refl (0 : ℤ)⟩
  constructor
  · have key : ∀ v : polynomialHomology (lowerLevel (ZMod 2) G L) δ, v ≠ 0 →
        (X : (ZMod 2)[X]) • v = 0 → v = cls h (Finsupp.single (default, i₀) 1) (hc _) := by
      intro v hv hX
      obtain ⟨w, rfl⟩ := hs v
      have hw := (h0 _).1 ((X_smul_cls h w (hc w) (hc _)).symm.trans hX)
      have hw' : w = Finsupp.single (default, i₀) (w (default, i₀)) := by
        ext ⟨x, i⟩
        obtain rfl := Unique.eq_default x
        by_cases hi : i = i₀
        · rw [hi, Finsupp.single_eq_same]
        · have hi' : (0 : ℤ) ≤ i - 1 := by
            have : (0 : ℤ) ≤ i := i.2
            have : (i : ℤ) ≠ 0 := fun e => hi (Subtype.ext e)
            omega
          rw [Finsupp.single_eq_of_ne fun e => hi (congrArg Prod.snd e),
            ← lowerLevel_plus_apply w default ⟨i - 1, hi'⟩ i (by simp), hw, Finsupp.zero_apply]
      have h1 : w (default, i₀) = 1 := by
        refine (by decide : ∀ a : ZMod 2, a ≠ 0 → a = 1) _ fun e => ?_
        rw [e, Finsupp.single_zero] at hw'
        exact hv ((h0 w).2 hw')
      rw [h1] at hw'
      exact congrArg (fun u => cls h u (hc u)) hw'
    obtain ⟨-, v, hv, hX, -⟩ := plus_zero_differential (R := ZMod 2) (default : G)
    exact ⟨v, ⟨hv, hX⟩, fun u hu => (key u hu.1 hu.2).trans (key v hv hX).symm⟩
  · intro v
    obtain ⟨w, rfl⟩ := hs v
    let f : G × L → G × L := fun p =>
      (p.1, ⟨p.2 + 1, show (0 : ℤ) ≤ p.2 + 1 from add_nonneg p.2.2 zero_le_one⟩)
    have hf : Function.Injective f := fun p q e => by
      have h1 := congrArg Prod.fst e
      have h2 := congrArg (fun p : G × L => (p.2 : ℤ)) e
      exact Prod.ext h1 (Subtype.ext (add_right_cancel h2))
    refine ⟨cls h (w.mapDomain f) (hc _), (X_smul_cls h _ (hc _) (hc _)).trans ?_⟩
    congr 1
    ext ⟨x, i⟩
    rw [lowerLevel_plus_apply _ x i (f (x, i)).2 rfl]
    exact Finsupp.mapDomain_apply hf w (x, i)

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M}

/-- On an admissible diagram where the index of every class is twice its multiplicity at the
basepoint nothing is counted, and all generators have one degree. -/
theorem isSpinPlusHomology_of_index_eq {D : AnalyticDiagram o}
    {s : Manifold.VectorFieldClass (𝓡 3) M} (hs : D.IsAdmissibleFor .plus s)
    (h : ∀ (x y : D.Generator) (φ : WhitneyClass (torus (Set.range ∘ D.lower))
      (torus (Set.range ∘ D.upper)) x.1 y.1) (μ n : ℤ),
      IsMaslovIndex (Set.range ∘ D.lower) (Set.range ∘ D.upper) φ μ →
      HasClassMultiplicity SymmetricProductSpace.mk (Set.range ∘ D.lower) (Set.range ∘ D.upper)
        D.basepoint φ n → μ - 2 * n = 0) :
    IsSpinPlusHomology o s (homologyPiece (lowerLevel (ZMod 2) _ Flavour.plus.levels)
      (levelDifferential (fun (_ _ : D.spinGenerators s) (_ : ℤ) => (0 : ZMod 2))
        Flavour.plus.levels) (levelDegree fun _ => 0)) := by
  have hd := (isRelativeGradingModel_iff_exact (G := D.spinGenerators s) (M := fun _ => 0)).1
    fun x _ y _ φ μ n hμ hn => by rw [h x y φ μ n hμ hn, sub_self]
  refine ⟨D, hs, AnalyticDiagramSanity.holdsForGenericPath_of_forall _ fun J _ =>
    ⟨⟨fun _ => 0, hd.2⟩, ?_⟩⟩
  have hJ : (fun x y : D.spinGenerators s => levelCount SymmetricProductSpace.mk
      (Set.range ∘ D.lower) (Set.range ∘ D.upper) D.basepoint J (x.1 : D.SymProduct)
      (y.1 : D.SymProduct)) = fun _ _ _ => 0 := by
    ext x y n
    unfold levelCount
    split_ifs
    · rfl
    · refine VanishingDifferential.diskCount_eq_zero J (fun φ hφ => ?_) _
      obtain ⟨k, hk, -⟩ := existsUnique_multiplicity_basepoint D φ
      have := h x.1 y.1 φ 1 k hφ hk
      omega
  rw [show D.homologyDegree J .plus (D.spinGenerators s) ⟨fun _ => 0, hd.2⟩ = _ from funext fun k =>
    homologyDegree_of_indeterminacy_eq_zero _ hd.1 _ _ _ k]
  have key : ∀ (c c' : D.spinGenerators s → D.spinGenerators s → ℤ → ZMod 2), c = c' →
      HasRelativelyGradedEquiv (R := ZMod 2)
        (homologyPiece (lowerLevel (ZMod 2) _ Flavour.plus.levels)
          (levelDifferential c Flavour.plus.levels) (levelDegree fun _ => 0))
        (homologyPiece (lowerLevel (ZMod 2) _ Flavour.plus.levels)
          (levelDifferential c' Flavour.plus.levels) (levelDegree fun _ => 0)) := by
    rintro c _ rfl
    exact hasRelativelyGradedEquiv_equivalence (T := fun _ => ⊥) (W := (ZMod 2)[X])
      (Z := (ZMod 2)[X]) (Q := fun _ => ⊥) |>.1
  exact key _ _ hJ.symm

attribute [local instance] finrank_real_complexPlane_eq_three_add_one

/-- Value: the lens space `L(p, 1)` has `p` structures whose plus homology is one tower: `U` is onto
and kills one class beside zero.  The generators of all structures together give `p` towers. -/
theorem exists_isSpinPlusHomology_lens {p : ℕ} (hM : IsOrientedLensSpace p 1 o) :
    ∃ s : Fin p → Manifold.VectorFieldClass (𝓡 3) M, Function.Injective s ∧ ∀ i,
      ∃ (V : ModuleCat.{0} (ZMod 2)[X]) (P : ℤ → AddSubgroup V), IsSpinPlusHomology o (s i) P ∧
        (∃! v : V, v ≠ 0 ∧ (X : (ZMod 2)[X]) • v = 0) ∧
          ∀ v : V, ∃ w : V, (X : (ZMod 2)[X]) • w = v := by
  obtain ⟨hp, π, h, ho⟩ := hM
  rw [IsOrientedLensSpace.Sanity.complexCoordinates_eq_coordSphere] at h
  have ho' : (Manifold.sphereOrientation 3).Preserves o ((π ∘ coordSphere) ∘ coordSphere.symm) := by
    rwa [Function.comp_assoc, show ⇑coordSphere ∘ ⇑coordSphere.symm = id from
      funext coordSphere.toEquiv.apply_symm_apply]
  obtain ⟨e, he⟩ := StatementNotions.LensInvolution.exists_isLocalFrameOn h
  obtain ⟨D, hD, hp', hs⟩ : ∃ D : AnalyticDiagram o, IsLineDiagram (-p) D ∧
      Nat.card D.Generator = p ∧ ∀ x, ∃ s, x ∈ D.spinGenerators s :=
    ⟨LensDiagram.lensDiagram h hp ho', ⟨_, _, _, _, _, _, _, rfl⟩,
      FloerTheory.HatBoundary.natCard_generator_lensDiagram h hp ho',
      FurtherNotions.LensField.exists_mem_spinGenerators_lensDiagram h hp ho'⟩
  have hm : -(p : ℤ) ≠ 0 := by omega
  have : Finite D.Generator := AnalyticBridge.finite_generator _
  let g := (Finite.equivFinOfCardEq hp').symm
  choose s hs using hs
  refine ⟨s ∘ g, fun i j hij => g.injective (hD.eq_of_mem_spinGenerators hm he (hs (g i))
    ((show s (g i) = s (g j) from hij) ▸ hs (g j))), fun i => ?_⟩
  let _ : Unique (D.spinGenerators (s (g i))) :=
    ⟨⟨⟨g i, hs _⟩⟩, fun y => Subtype.ext (hD.eq_of_mem_spinGenerators hm he y.2 (hs _))⟩
  exact ⟨.of _ (levelHomology (fun (_ _ : D.spinGenerators (s (g i))) (_ : ℤ) => (0 : ZMod 2))
    Flavour.plus.levels), _, isSpinPlusHomology_of_index_eq (hD.isAdmissibleFor hm _ _)
      fun x y φ μ n => hD.index_eq hm φ, tower_of_unique⟩

end Lens

end RelativeGradingSanity

end HeegaardFloer
