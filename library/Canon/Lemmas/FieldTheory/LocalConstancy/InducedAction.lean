/-
The translations of observables on linear functionals.
-/
import Canon.Lemmas.Algebra.Homology.QuasiIsoElements
import Canon.Lemmas.FieldTheory.LocalConstancy.InvariantForms
import Canon.Lemmas.FieldTheory.LocalConstancy.LinearAction
import Canon.Lemmas.FieldTheory.LocalConstancy.ProductForms
import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# The linear part of a translation action

An action of translations on the observables with null homotopic generators, where the values of the
homotopies vanish at the zero field, induces such an action on the linear functionals: apply it to
an observable with that linear coefficient alone and take the linear coefficient of the result.  It
depends on the linear coefficient only, since the action respects products and is bounded.  The
observables are the classical ones or an algebra that reduces to them, as the quantum ones do.

## Main definitions and results

* `BVTheory.IsReduction`: algebras that reduce to the classical observables.
* `BVTheory.IsReduction.exists_isTrivialisedAction`: the induced action.
-/

open scoped Manifold ContDiff Topology
open MeasureTheory TopologicalSpace Set Function PrefactorizationAlgebra

noncomputable section

namespace BVTheory

variable {n : ℕ} {R : Type*} [CommRing R] [Algebra ℝ R]
  {E : FieldBundle n (EuclideanSpace ℝ (Fin n))}

/-- The maps `π` **reduce** the algebra `F`, whose values have the linear forms `probe`, to the
classical observables of the fields of `E`: they are onto, respect the products, and linear maps
preserve their kernels; values of observables are among the forms, and bounded sets lift.  The
differential becomes one whose linear part is the derivation of `Q`. -/
structure IsReduction (Q : FieldOp E)
    (F : PrefactorizationAlgebra.{0} R (EuclideanSpace ℝ (Fin n)))
    (probe : ∀ (U : Opens (EuclideanSpace ℝ (Fin n))) (p : ℤ), Set ((F.obj U).X p → ℝ))
    (π : ∀ U p, (F.obj U).X p →+ Jet E) : Prop where
  range_eq (U : Opens (EuclideanSpace ℝ (Fin n))) (p : ℤ) : range (π U p) =
    {O | IsClassicalObservable (U : Set (EuclideanSpace ℝ (Fin n))) p O}
  map_smul (U : Opens (EuclideanSpace ℝ (Fin n))) (p : ℤ) (c : ℝ) (a : (F.obj U).X p) :
    π U p (algebraMap ℝ R c • a) = c • π U p a
  map_eq_zero {U V : Opens (EuclideanSpace ℝ (Fin n))} {p q : ℤ}
    (D : (F.obj U).X p →ₗ[R] (F.obj V).X q) {a : (F.obj U).X p} (h : π U p a = 0) :
    π V q (D a) = 0
  map_d (U : Opens (EuclideanSpace ℝ (Fin n))) (p : ℤ) (a : (F.obj U).X p) :
    π U p a 0 = 0 → π U (p + 1) ((F.obj U).d p (p + 1) a) 0 = 0 ∧
      π U (p + 1) ((F.obj U).d p (p + 1) a) 1 = opDerivationSmooth Q (π U p a 1)
  map_extend {U V : Opens (EuclideanSpace ℝ (Fin n))} (h : U ≤ V) (p : ℤ) (a : (F.obj U).X p) :
    π V p ((F.extend h).f p a) = π U p a
  map_mul {U V W : Opens (EuclideanSpace ℝ (Fin n))} (hU : U ≤ W) (hV : V ≤ W) (h : Disjoint U V)
    {p q r : ℤ} (hr : p + q = r) (a : (F.obj U).X p) (b : (F.obj V).X q) :
    π W r (F.mul hU hV h hr a b) = observableMul (π U p a) (π V q b)
  mem_probe (p : ℤ) (s : SectionOver E (univ : Set (EuclideanSpace ℝ (Fin n)))) :
    (fun a => observableValue univ s (π ⊤ p a)) ∈ probe ⊤ p
  exists_bounded_lift (p : ℤ) (B : Set (Jet E)) (hB : B ⊆ range (π ⊤ p))
    (hb : IsScalarlyBounded (observableValue univ) B) :
    ∃ A, IsScalarlyBounded (fun φ : probe ⊤ p => φ.1) A ∧ π ⊤ p '' A = B

namespace IsReduction

variable {Q : FieldOp E} {F : PrefactorizationAlgebra.{0} R (EuclideanSpace ℝ (Fin n))}
  {probe : ∀ (U : Opens (EuclideanSpace ℝ (Fin n))) (p : ℤ), Set ((F.obj U).X p → ℝ)}
  {π : ∀ U p, (F.obj U).X p →+ Jet E} (h : IsReduction Q F probe π)
include h

/-- The elements reduce to observables. -/
theorem isClassicalObservable (U : Opens (EuclideanSpace ℝ (Fin n))) (p : ℤ) (a : (F.obj U).X p) :
    IsClassicalObservable U p (π U p a) :=
  (h.range_eq U p).subset ⟨a, rfl⟩

/-- A bounded linear map whose values on products have no linear term gives no linear term where
the constant and linear terms vanish. -/
theorem map_one_eq_zero (hn : 0 < n) {p q : ℤ} {D : (F.obj ⊤).X p →ₗ[R] (F.obj ⊤).X q}
    (hD : IsScalarlyBoundedMap (fun φ : probe ⊤ p => φ.1) (fun φ : probe ⊤ q => φ.1) univ D)
    (hmul : ∀ U V (hd : Disjoint U V) r s (hr : r + s = p) a b, π U r a 0 = 0 → π V s b 0 = 0 →
      π ⊤ q (D (F.mul le_top le_top hd hr a b)) 1 = 0)
    {a : (F.obj ⊤).X p} (h0 : π ⊤ p a 0 = 0) (h1 : π ⊤ p a 1 = 0) : π ⊤ q (D a) 1 = 0 := by
  have hcoeff := fun b => (h.isClassicalObservable ⊤ q (D b)).coeff 1
  refine (hcoeff a).1.ext_testKernel (observableTerms E 1 univ q).zero_mem.1
    (hcoeff a).2.1.isCompact_distSupport (by simp [distSupport_zero]) fun w hw => ?_
  refine eq_zero_of_map_mul hn h.range_eq (h.map_smul ⊤ p) (fun hd q r hr => h.map_mul _ _ hd hr)
    (ψ := AddMonoidHom.mk' (fun b => π ⊤ q (D b) 1 w) fun b c => by rw [map_add, map_add]; rfl)
    (fun c b => ?_) (fun b hb => ?_) (fun B hB hb => ?_) (fun U V hd r s hr b c hb hc => ?_) h0 h1
  · show π ⊤ q (D (algebraMap ℝ R c • b)) 1 w = c * π ⊤ q (D b) 1 w
    rw [D.map_smul, h.map_smul]
    rfl
  · show π ⊤ q (D b) 1 w = 0
    rw [h.map_eq_zero D hb]
    rfl
  · obtain ⟨S, hS, rfl⟩ := h.exists_bounded_lift p B hB hb
    refine ⟨S, rfl, ?_⟩
    obtain ⟨c, hc⟩ := hD S (subset_univ _) hS ⟨_, h.mem_probe q ⟨1, w, hw.1.contMDiffOn⟩⟩
    exact ⟨c, fun b hb => (congrArg abs (observableValue_of_isSmoothKernel isOpen_univ
      (h.isClassicalObservable ⊤ q _) _ hw.1).symm).trans_le (hc _ ⟨b, hb, rfl⟩)⟩
  · show π ⊤ q (D _) 1 w = 0
    rw [hmul U V hd r s hr b c hb hc]
    rfl

/-- **The induced action on linear functionals.** -/
theorem exists_isTrivialisedAction (hQ : IsEllipticComplex Q) (hn : 0 < n) {V : Type*}
    [AddCommGroup V] [Module R V]
    {e : ∀ U p, (F.obj U).X p →ₗ[R] V} {S : Opens (EuclideanSpace ℝ (Fin n)) → ℤ → Set V} {one : V}
    {mul : V → V → V} {d : V → V} (hF : F.IsAlgebraOfElements e S one mul d)
    (τ : F.TranslationAction probe) (H : τ.TrivialisingHomotopy)
    (hη : ∀ i U p q (h : p + -1 = q) a, π U q ((H.η i).app U h a) 0 = 0) :
    ∃ (A : EuclideanSpace ℝ (Fin n) → (p : ℤ) →
        linearTerms E p →ₗ[ℝ] linearTerms E p)
      (η : Fin n → (p : ℤ) → linearTerms E p →ₗ[ℝ] linearTerms E (p - 1)),
      IsTrivialisedAction hQ.isFieldOperator A η := by
  have hmem := h.isClassicalObservable
  have hlin : ∀ U p (a : (F.obj U).X p), π U p a 1 0 = 0 := fun U p a =>
    ((hmem U p a).isDistribution 1).map_zero
  have hval : ∀ p (a : (F.obj ⊤).X p) k (w : Kernel E k) (hw : IsSmoothKernel w),
      observableValue univ ⟨k, w, hw.contMDiffOn⟩ (π ⊤ p a) = π ⊤ p a k w := fun p a k w hw =>
    observableValue_of_isSmoothKernel isOpen_univ (hmem ⊤ p a) _ hw
  -- the differential of an element without constant term
  have hd : ∀ U p q (hq : p + 1 = q) (a : (F.obj U).X p), π U p a 0 = 0 →
      π U q ((F.obj U).d p q a) 0 = 0 ∧ π U q ((F.obj U).d p q a) 1 =
        opDerivationSmooth Q (π U p a 1) := by
    rintro U p _ rfl a ha
    exact h.map_d U p a ha
  -- the translations keep the constant term
  have htr : ∀ x p (a : (F.obj ⊤).X p),
      π ⊤ p ((τ.translate (translateOpens_top x)).f p a) 0 = π ⊤ p a 0 := fun x p a => by
    funext w
    have hw := isSmoothKernel_zero_power w
    have ht := τ.apply_translate_eq hF (h.mem_probe p ⟨0, w, hw.contMDiffOn⟩) (fun i a => by
      rw [hval _ _ _ w hw, ← H.η_d i ⊤ (sub_eq_add_neg p 1).symm (add_neg_cancel_right p 1),
        map_add, Pi.add_apply, (hd ⊤ _ p (sub_add_cancel p 1) _ (hη i ⊤ p _ _ a)).1, hη, add_zero]
      rfl) x a
    rwa [hval _ _ _ w hw, hval _ _ _ w hw] at ht
  have hext : ∀ x U p (a : (F.obj U).X p), π (translateOpens x U) p ((τ.translate rfl).f p a) =
      π ⊤ p ((τ.translate (translateOpens_top x)).f p ((F.extend le_top).f p a)) :=
    fun x U p a => by
    have hc := congr($(τ.translate_extend (rfl : translateOpens x U = _) (translateOpens_top x)
      le_top le_top).f p a)
    simp only [HomologicalComplex.comp_f, ModuleCat.comp_apply] at hc
    rw [← hc, h.map_extend]
  -- the elements with a given linear coefficient alone
  choose lift hlift using fun p (G : linearTerms E p) =>
    (h.range_eq ⊤ p).superset (isClassicalObservable_single G.2)
  have hcongr : ∀ {p q} (D : (F.obj ⊤).X p →ₗ[R] (F.obj ⊤).X q) a b, π ⊤ p a = π ⊤ p b →
      π ⊤ q (D a) = π ⊤ q (D b) := fun D a b hab => by
    rw [← sub_eq_zero, ← map_sub, ← map_sub]
    exact h.map_eq_zero D (by rw [map_sub, hab, sub_self])
  let ind : ∀ {p q : ℤ}, ((F.obj ⊤).X p →ₗ[R] (F.obj ⊤).X q) →
      linearTerms E p →ₗ[ℝ] linearTerms E q := fun {p q} D =>
    { toFun := fun G => ⟨π ⊤ q (D (lift p G)) 1, (hmem ⊤ q _).coeff 1⟩
      map_add' := fun G G' => Subtype.ext <| by
        have e := hcongr D (lift p (G + G')) (lift p G + lift p G') (by
          rw [map_add, hlift, hlift, hlift]
          exact Pi.single_add _ _ _)
        exact (congrFun e 1).trans (by rw [map_add, map_add]; rfl)
      map_smul' := fun c G => Subtype.ext <| by
        have e := hcongr D (lift p (c • G)) (algebraMap ℝ R c • lift p G) (by
          rw [h.map_smul, hlift, hlift]
          exact Pi.single_smul _ _ _)
        exact (congrFun e 1).trans (by rw [D.map_smul, h.map_smul]; rfl) }
  -- the induced maps give the linear terms of all elements without constant term
  have hind : ∀ {p q} (D : (F.obj ⊤).X p →ₗ[R] (F.obj ⊤).X q),
      IsScalarlyBoundedMap (fun φ : probe ⊤ p => φ.1) (fun φ : probe ⊤ q => φ.1) univ D →
      (∀ U V (hd : Disjoint U V) r s (hr : r + s = p) a b, π U r a 0 = 0 → π V s b 0 = 0 →
        π ⊤ q (D (F.mul le_top le_top hd hr a b)) 1 = 0) →
      ∀ a, π ⊤ p a 0 = 0 → ∀ G : linearTerms E p, π ⊤ p a 1 = G →
        π ⊤ q (D a) 1 = ind D G := fun {p q} D hD hmul a ha G hG => by
    have h0 := h.map_one_eq_zero hn hD hmul (a := a - lift p G)
      (by rw [map_sub, Pi.sub_apply, ha, hlift, Pi.single_eq_of_ne zero_ne_one, sub_zero])
      (by rw [map_sub, Pi.sub_apply, hG, hlift, Pi.single_eq_same, sub_self])
    rwa [map_sub, map_sub, Pi.sub_apply, sub_eq_zero] at h0
  have hindtr := fun x p => hind ((τ.translate (translateOpens_top x)).f p).hom
    (τ.isScalarlyBoundedMap_translate _ p) fun U V hd r s hr a b ha hb => by
      have hd' : Disjoint (translateOpens x U) (translateOpens x V) :=
        Opens.coe_disjoint.1 ((Opens.coe_disjoint.2 hd).preimage _)
      have e' := τ.translate_mul (x := x) rfl rfl (translateOpens_top x) le_top le_top hd le_top
        le_top hd' hr a b
      refine (congrArg (fun z => π ⊤ p z 1) e').trans ?_
      show π ⊤ p _ 1 = 0
      rw [h.map_mul]
      exact observableMul_one_eq_zero (by rw [hext, htr, h.map_extend, ha]) (hlin _ _ _)
        (by rw [hext, htr, h.map_extend, hb])
  have hindη := fun i p q (hpq : p + -1 = q) => hind ((H.η i).app ⊤ hpq)
    (H.isScalarlyBoundedMap_η i ⊤ hpq) fun U V hd r s hr a b ha hb => by
      rw [(H.η i).app_mul le_top le_top hd hr, map_add, Units.smul_def, map_zsmul, Pi.add_apply,
        Pi.smul_apply, h.map_mul, h.map_mul,
        observableMul_one_eq_zero (hη i U r _ rfl a) (hlin _ _ _) hb,
        observableMul_one_eq_zero ha (hlin _ _ _) (hη i V s _ rfl b), smul_zero, add_zero]
  have hlift0 : ∀ p G, π ⊤ p (lift p G) 0 = 0 := fun p G => by
    rw [hlift, Pi.single_eq_of_ne zero_ne_one]
  have hlift1 : ∀ p G, π ⊤ p (lift p G) 1 = G := fun p G => by rw [hlift, Pi.single_eq_same]
  have hex : ∀ (U : Opens (EuclideanSpace ℝ (Fin n))) p (G : linearTerms E p),
      (G : Functional E 1) ∈ observableTerms E 1 U p →
        ∃ a, π ⊤ p (lift p G) = π ⊤ p ((F.extend (le_top : U ≤ ⊤)).f p a) := fun U p G hG => by
    obtain ⟨a, ha⟩ := (h.range_eq U p).superset (isClassicalObservable_single hG)
    exact ⟨a, by rw [h.map_extend, ha, hlift]⟩
  refine ⟨fun x p => ind ((τ.translate (translateOpens_top x)).f p).hom,
    fun i p => ind ((H.η i).app ⊤ (sub_eq_add_neg p 1).symm),
    ⟨fun p G => Subtype.ext ?_, fun x p U hU G hG => ?_, fun i p U hU G hG => ?_,
      fun x p G => Subtype.ext ?_, fun i p G s hs t => ?_⟩⟩
  · show π ⊤ p ((τ.translate (translateOpens_top 0)).f p (lift p G)) 1 = G
    rw [τ.translate_zero (translateOpens_top 0)]
    exact hlift1 p G
  · obtain ⟨a, ha⟩ := hex ⟨U, hU⟩ p G hG
    show π ⊤ p ((τ.translate (translateOpens_top x)).f p (lift p G)) 1 ∈ _
    refine (congrArg (· 1 ∈ _) ((hcongr ((τ.translate (translateOpens_top x)).f p).hom _ _ ha).trans
      (hext x ⟨U, hU⟩ p a).symm)).mpr (observableTerms_mono ?_ ((hmem _ _ _).coeff 1))
    exact fun y hy => ⟨y - x, hy, sub_add_cancel y x⟩
  · obtain ⟨a, ha⟩ := hex ⟨U, hU⟩ p G hG
    show π ⊤ (p - 1) ((H.η i).app ⊤ _ (lift p G)) 1 ∈ _
    rw [hcongr _ _ _ ha, (H.η i).app_extend, h.map_extend]
    exact (hmem _ _ _).coeff 1
  · have hG := hd ⊤ p _ rfl (lift p G) (hlift0 p G)
    have e := hindtr x (p + 1) _ hG.1
      (linearTermsDifferential hQ.isFieldOperator p G) (by rw [hG.2, hlift1]; rfl)
    refine e.symm.trans ?_
    show π ⊤ (p + 1) ((τ.translate (translateOpens_top x)).f (p + 1) _) 1 = opDerivationSmooth _
      (π ⊤ p ((τ.translate (translateOpens_top x)).f p (lift p G)) 1)
    rw [← CochainComplex.f_d_apply, (hd ⊤ p _ rfl _ ((htr x p _).trans (hlift0 p G))).2]
  · -- the derivative along an axis
    set v : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i 1
    obtain ⟨L, hL, hL'⟩ := τ.exists_hasFDerivAt hF (h.mem_probe p ⟨1, s, hs.1.contMDiffOn⟩)
      (lift p G) (t • v)
    refine ((hL.comp_hasDerivAt t ((hasDerivAt_id t).smul_const v)).congr_of_eventuallyEq
      (.of_forall fun r => (hval p _ 1 s hs.1).symm)).congr_deriv ?_
    rw [one_smul, hL', hval _ _ _ s hs.1]
    refine congrFun (hindtr (t • v) p _ ?_ _ ?_) s
    all_goals
      rw [← H.η_d i ⊤ (sub_eq_add_neg p 1).symm (add_neg_cancel_right p 1), map_add, Pi.add_apply]
    · rw [(hd ⊤ _ p (sub_add_cancel p 1) _ (hη i ⊤ p _ _ _)).1, hη, add_zero]
    · rw [(hd ⊤ _ p (sub_add_cancel p 1) _ (hη i ⊤ p _ _ _)).2]
      refine congrArg₂ (· + ·) rfl ?_
      have hcast : ∀ q (hq : p + 1 + -1 = q) b, π ⊤ q ((H.η i).app ⊤ hq b) =
          π ⊤ (p + 1 - 1) ((H.η i).app ⊤ (sub_eq_add_neg (p + 1) 1).symm b) := fun q hq b => by
        obtain rfl : q = p + 1 - 1 := by omega
        rfl
      have hG := hd ⊤ p _ rfl (lift p G) (hlift0 p G)
      rw [hcast]
      exact hindη i (p + 1) _ _ _ hG.1 (linearTermsDifferential _ p G) (by rw [hG.2, hlift1]; rfl)

end IsReduction

end BVTheory
