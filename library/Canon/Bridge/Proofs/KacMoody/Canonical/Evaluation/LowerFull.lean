/-
Every map between the images of the base module under two words of lowering letters is a value.
-/
import Canon.Bridge.Proofs.KacMoody.Canonical.Evaluation.Compare
import Canon.Bridge.Proofs.KacMoody.Canonical.Evaluation.DownFaithful
import Canon.Bridge.Proofs.KacMoody.Canonical.Evaluation.Projective
import Canon.Bridge.Proofs.KacMoody.Canonical.Lowest.Fullness
import Canon.Lemmas.KacMoody.Canonical.HomCategory
import Canon.Lemmas.KacMoody.Canonical.Span.Basic
import Canon.Lemmas.KacMoody.HalfKLRCorner

/-!
# Maps between words of lowering letters at a lowest weight module

Let a graded module of a weight be free on an element fixed by `ε` followed by a red strand, where
`ε` has scalar corner and more than `ν₀` between the two red strands gives zero. Every homogeneous
map between its images under two words of lowering letters is the value of a bent arrow of
Rouquier's category of the same degree.

* `KacMoody.Spanning.exists_eq_Fword`: a word of lowering letters is an `Fword`.
* `Canon.Stendhal.Components.IsFreeOn.exists_smul_eq`: a module free on an element is spanned
  by it, and `Canon.Stendhal.Components.IsFreeOn.exists_addMonoidHom`: it maps to components.
* `Canon.Stendhal.Components.exists_mem_halfDegree_evalHom_downHom_eq`: the statement on words.
* `Canon.Stendhal.Components.exists_mem_degreeSubmodule_evalHom_eq`: the statement in `U`.
-/

noncomputable section

namespace KacMoody.Spanning

/-- A word of lowering letters is the word of its letters. -/
theorem exists_eq_Fword {I : Type*} {w : List (Letter I)} (hw : ∀ x ∈ w, x.1 = -1) :
    ∃ u : List I, w = Fword u :=
  ⟨w.map Prod.snd, by
    rw [Fword, List.map_map]
    exact (List.map_id w).symm.trans
      (List.map_congr_left fun x hx => Prod.ext (hw x hx) rfl)⟩

end KacMoody.Spanning

open CategoryTheory PresentedBicategory
open scoped ModuleCat.Algebra TensorProduct

namespace Canon.Stendhal.Components

open TensorProductAlgebra (appendBlack appendRed appendLowest appendLowest_tmul appendLowest_mul)
open KacMoody (Letter act halfOther HalfHom halfDegree coreRel extendedRel leftReg leftDom leftCod
  leftDeg)
open KacMoody.ActionBridge (model Kills weightLift weightObj evalHom)
open KacMoody.Spanning (Fword downHom)
open Canon.TwoKacMoody.Tower.Grading (IsHomogeneous)

universe u v w

open scoped Classical

variable {I : Type u} {C : QuantumGroup.CartanDatum I} {k : Type v} [Field k]
  {X : Type w} [AddCommGroup X] {α : I → X} {h : I → X →+ ℤ} {Λ : X}

section Free

variable {ℓ : ℕ} {P : KLRParameters C.toOther k} {lam : Fin ℓ → I → ℕ}
  {hw : IsHighestWeight C lam α h Λ} {x : X} {N : WeightModules hw P x} {e : Components P lam}
  {g : N.module}

/-- A module free on an element is spanned by it. -/
theorem IsFreeOn.exists_smul_eq (hN : IsFreeOn N e g) (n : N.module) :
    ∃ b : Components P lam, b • g = n := by
  let S : Submodule (Components P lam) N.module := Submodule.span _ {g}
  let q : N.module ⟶ ModuleCat.of (Components P lam) (N.module ⧸ S) := ModuleCat.ofHom S.mkQ
  let L : WeightModules hw P x :=
    weightObj _ _ (inWeight_of_surjective N.isGraded.1 q S.mkQ_surjective)
  have hq : q = (0 : N.module ⟶ L.module) :=
    hN.ext (L := L) q 0 ((Submodule.Quotient.mk_eq_zero S).2 (Submodule.mem_span_singleton_self g))
  exact Submodule.mem_span_singleton.1
    ((Submodule.Quotient.mk_eq_zero S).1 (congrArg (fun f => f.hom n) hq))

/-- Maps of modules out of a module free on an element agree once they agree there. -/
theorem IsFreeOn.hom_eq (hN : IsFreeOn N e g) {L : ModuleCat.{max u v} (Components P lam)}
    {f f' : N.module ⟶ L} (hf : f.hom g = f'.hom g) : f = f' := by
  refine ModuleCat.hom_ext (LinearMap.ext fun n => ?_)
  obtain ⟨b, rfl⟩ := hN.exists_smul_eq n
  rw [map_smul, map_smul, hf]

/-- A module free on an element maps to a component of its weight, sending the element to any
element that its idempotent fixes there. -/
theorem IsFreeOn.exists_addMonoidHom (hN : IsFreeOn N e g) {ν : I →₀ ℕ}
    (hν : generalWeight α Λ (contentBlock ν) = x) {z : TensorProductAlgebra P lam ν}
    (hz : e ν * z = z) :
    ∃ φ : N.module →+ TensorProductAlgebra P lam ν,
      φ g = z ∧ ∀ (b : Components P lam) (m : N.module), φ (b • m) = b ν * φ m := by
  let F : ModuleCat.{max u v} (Components P lam) := (ModuleCat.restrictScalars
    (Pi.evalRingHom (fun μ => TensorProductAlgebra P lam μ) ν)).obj
    (ModuleCat.of _ (TensorProductAlgebra P lam ν))
  have hF : InWeight P lam α Λ F x := inWeight_restrictScalars hν _
  obtain ⟨f, hf⟩ := hN.exists_hom (L := weightObj _ F hF) (show F from z) hz
  exact ⟨AddMonoidHom.mk' (fun m => (f.hom m : TensorProductAlgebra P lam ν)) (map_add f.hom),
    hf, map_smul f.hom⟩

end Free

section Support

variable {ℓ : ℕ} {P : KLRParameters C.toOther k} {lam : Fin ℓ → I → ℕ}

/-- Added strands move the component of an element. -/
theorem shiftWord_apply_of_ne (x : List I) {b : Components P lam} {ν μ : I →₀ ℕ}
    (hb : ∀ μ, μ ≠ ν → b μ = 0) (hμ : μ ≠ ν + Multiset.toFinsupp (x : Multiset I)) :
    shiftWord P lam x b μ = 0 := by
  induction x generalizing b ν with
  | nil => exact hb μ (by simpa using hμ)
  | cons s x ih =>
    rw [shiftWord_cons]
    refine ih (b := shift P lam s b) (ν := ν + Finsupp.single s 1) (fun η hη => ?_) ?_
    · rcases Nat.eq_zero_or_pos (η s) with h0 | h0
      · exact shift_apply_eq_zero h0 b
      · rw [← sub_single_add h0, shift_apply_add, hb _ fun e => hη (e ▸ (sub_single_add h0).symm),
          map_zero]
    · rwa [← Multiset.cons_coe, ← Multiset.singleton_add, map_add, Multiset.toFinsupp_singleton,
        ← add_assoc] at hμ

/-- The strands of a word added to one component give one component. -/
theorem shiftWord_single {ν β : I →₀ ℕ} (s : KLR.Seq β) (a : TensorProductAlgebra P lam ν) :
    shiftWord P lam s.1 (Pi.single ν a) =
      Pi.single (ν + β) (appendBlack P lam ν β (a ⊗ₜ KLR.e P s)) := by
  have hβ : Multiset.toFinsupp (s.1 : Multiset I) = β := by rw [s.2]; simp
  funext μ
  rcases eq_or_ne μ (ν + β) with rfl | hμ
  · rw [shiftWord_apply_add, Pi.single_eq_same, Pi.single_eq_same]
  · rw [Pi.single_eq_of_ne hμ]
    exact shiftWord_apply_of_ne s.1 (fun η hη => Pi.single_eq_of_ne hη a) (by rwa [hβ])

/-- One component on either side keeps one component. -/
theorem single_mul_mul_single (b : Components P lam) (ν : I →₀ ℕ)
    (a a' : TensorProductAlgebra P lam ν) :
    (Pi.single ν a * (b * Pi.single ν a') : Components P lam) = Pi.single ν (a * (b ν * a')) := by
  funext μ
  rcases eq_or_ne μ ν with rfl | hμ
  · simp
  · simp [hμ]

end Support

variable {μ : Fin 2 → I → ℕ} {ν₀ : I →₀ ℕ} {Q : I → I → MvPolynomial (Fin 2) k}
  (hQ : _root_.KLR.IsParameterPolynomials C Q)

/-- Every element of the KLR algebra between two sequences is the element of an arrow of `B`. -/
theorem exists_halfOther_eq {β : I →₀ ℕ} {ν : Multiset I} (hν : Finsupp.toMultiset β = ν)
    (s t : Canon.KLR.Seq β) (r : Canon.KLR.KLRAlgebra hQ.toOther β)
    (hr : Canon.KLR.e hQ.toOther t * r * Canon.KLR.e hQ.toOther s = r) :
    ∃ η : HalfHom Q s.1 t.1, halfOther hν hQ s.1 t.1 η = r := by
  have hs : (s.1 : Multiset I) = ν := s.2.trans hν
  have ht : (t.1 : Multiset I) = ν := t.2.trans hν
  obtain ⟨η, hη⟩ := KacMoody.exists_homKLR_eq hs ht ((KLRAlgebra.otherEquiv hν hQ).symm r)
  refine ⟨η, ?_⟩
  rw [KacMoody.halfOther_apply, hη, map_mul, map_mul, AlgEquiv.apply_symm_apply,
    KacMoody.wordIdem_of_eq hs, KacMoody.wordIdem_of_eq ht, KLRAlgebra.otherEquiv_idem,
    KLRAlgebra.otherEquiv_idem, KacMoody.seqEquivOther_ofWord hν hs rfl,
    KacMoody.seqEquivOther_ofWord hν ht rfl, hr]

section Corner

variable {ε : TensorProductAlgebra hQ.toOther (Fin.init μ) ν₀} {β : I →₀ ℕ}
  (hε : IsIdempotentElem ε)
  (hd : ε ∈ TensorProductAlgebra.degreePiece hQ.toOther (Fin.init μ) ν₀ 0)
  (hend : ∀ a, ε * a * ε = a → ∃ r : k, a = r • ε)
  (hvan : ∀ (β : I →₀ ℕ) (w : Triple (ν₀ + β) 2) (u : List I) (z : List (Option I)),
    w.1 = none :: (u.map some ++ none :: z) → ¬ ((u : Multiset I) ≤ Finsupp.toMultiset ν₀) →
      TensorProductAlgebra.e hQ.toOther μ w = 0)

include hε hd hend hvan in
/-- Between the triples of two sequences right of `ε` and a red strand lie only diagrams of the
KLR algebra, whatever their degrees. -/
theorem exists_appendLowest_eq (s t : Canon.KLR.Seq β)
    (c : TensorProductAlgebra hQ.toOther μ (ν₀ + β)) :
    ∃ r, Canon.KLR.e hQ.toOther t * r * Canon.KLR.e hQ.toOther s = r ∧
      appendLowest hQ.toOther μ ν₀ β (ε ⊗ₜ r) =
        appendLowest hQ.toOther μ ν₀ β (ε ⊗ₜ Canon.KLR.e hQ.toOther t) *
          (c * appendLowest hQ.toOther μ ν₀ β (ε ⊗ₜ Canon.KLR.e hQ.toOther s)) := by
  set A := fun p : Canon.KLR.Seq β => appendLowest hQ.toOther μ ν₀ β (ε ⊗ₜ Canon.KLR.e hQ.toOther p)
  have hA : ∀ p, A p * A p = A p := fun p => by
    simp only [A]
    rw [← appendLowest_mul, Algebra.TensorProduct.tmul_mul_tmul, hε.eq, Canon.KLR.e_mul_self]
  have hA0 : ∀ p, A p ∈ TensorProductAlgebra.degreePiece hQ.toOther μ (ν₀ + β) 0 := fun p =>
    TensorProductAlgebra.appendLowest_mem_degreePiece hd (Canon.KLR.e_mem_degreePiece _ p)
  have hc : c ∈ ⨆ n, TensorProductAlgebra.degreePiece hQ.toOther μ (ν₀ + β) n :=
    (isInternal_quotient_degreePiece hQ.toOther μ (ν₀ + β)).submodule_iSup_eq_top ▸
      Submodule.mem_top
  induction hc using Submodule.iSup_induction' with
  | mem n c hc =>
    have hy : A t * (c * A s) ∈ TensorProductAlgebra.degreePiece hQ.toOther μ (ν₀ + β) n := by
      have := SetLike.GradedMul.mul_mem (hA0 t) (SetLike.GradedMul.mul_mem hc (hA0 s))
      simpa using this
    obtain ⟨r, -, hr, hy'⟩ := TensorProductAlgebra.exists_lowestCorner_eq (hvan β) hε hd hend t s
      hy (show A t * (A t * (c * A s)) * A s = A t * (c * A s) by
        rw [← mul_assoc (A t) (A t), hA, mul_assoc, mul_assoc, hA])
    exact ⟨r, hr, hy'⟩
  | zero => exact ⟨0, by simp, by simp⟩
  | add c c' _ _ hc hc' =>
    obtain ⟨r, hr, hy⟩ := hc
    obtain ⟨r', hr', hy'⟩ := hc'
    exact ⟨r + r', by rw [mul_add, add_mul, hr, hr'],
      by rw [TensorProduct.tmul_add, map_add, hy, hy', add_mul, mul_add]⟩

end Corner

section Full

variable {c : X → I → kˣ} {hw : IsHighestWeight C μ α h Λ}
  (hkill : Kills (gradedLift (P := hQ.toOther) hw) Q c)
  (hkill' : Kills (weightLift (D := C)
    (isRepresentationOn_action (P := hQ.toOther) (lam := μ) hw).isWeighted) Q c)
  (hQ0 : ∀ i, Q i i = 0)
  (hQs : ∀ s t, Q t s = MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (Q s t))
  [KacMoody.HasCoreRel α Q (fun lam s t => coreRel k α Q lam s t ∪ extendedRel k α h c lam s t)]
  {a : X} {M : (gradedLift (P := hQ.toOther) hw).Modules a} {g : M.module}
  {ε : TensorProductAlgebra hQ.toOther (Fin.init μ) ν₀}
  (hfree : IsFreeOn (toWeightObj M) (Pi.single ν₀ (appendRed hQ.toOther ν₀ μ ε)) g)
  (hε : IsIdempotentElem ε)
  (hd : ε ∈ TensorProductAlgebra.degreePiece hQ.toOther (Fin.init μ) ν₀ 0)
  (hend : ∀ a, ε * a * ε = a → ∃ r : k, a = r • ε)
  (hvan : ∀ (β : I →₀ ℕ) (w : Triple (ν₀ + β) 2) (u : List I) (z : List (Option I)),
    w.1 = none :: (u.map some ++ none :: z) → ¬ ((u : Multiset I) ≤ Finsupp.toMultiset ν₀) →
      TensorProductAlgebra.e hQ.toOther μ w = 0)

include hkill' hfree hε hd hend hvan in
/-- Every map between the images under two words of lowering letters is the value of a bent
arrow. -/
theorem exists_evalHom_downHom_eq (x y : List I)
    (φ : wordObj (model (action hQ.toOther μ) h).map (Fword y).reverse M.module ⟶
      wordObj (model (action hQ.toOther μ) h).map (Fword x).reverse M.module) :
    ∃ t : HalfHom Q x y, evalHom hkill M _ _
      (downHom (R := fun lam s t => coreRel k α Q lam s t ∪ extendedRel k α h c lam s t)
        hQ0 hQs a x y t) = φ := by
  have hy := hfree.lowerGen hkill' y
  have hx := hfree.lowerGen hkill' x
  obtain ⟨b, hb⟩ := hx.exists_smul_eq (φ.hom (lowerGen hkill' y (toWeightObj M) g))
  let βx := Multiset.toFinsupp (x : Multiset I)
  let βy := Multiset.toFinsupp (y : Multiset I)
  let sx : Canon.KLR.Seq βx := ⟨x, (Multiset.toFinsupp_toMultiset _).symm⟩
  let sy : Canon.KLR.Seq βy := ⟨y, (Multiset.toFinsupp_toMultiset _).symm⟩
  set e₀ := appendRed hQ.toOther ν₀ μ ε
  have hex : shiftWord hQ.toOther μ x (Pi.single ν₀ e₀) = Pi.single (ν₀ + βx) _ :=
    shiftWord_single sx e₀
  have hey : shiftWord hQ.toOther μ y (Pi.single ν₀ e₀) = Pi.single (ν₀ + βy) _ :=
    shiftWord_single sy e₀
  have hz : φ.hom (lowerGen hkill' y (toWeightObj M) g) =
      (shiftWord hQ.toOther μ y (Pi.single ν₀ e₀) *
        (b * shiftWord hQ.toOther μ x (Pi.single ν₀ e₀))) • lowerGen hkill' x (toWeightObj M) g :=
    ((congrArg φ.hom hy.fixed.symm).trans (map_smul φ.hom _ _)).trans
      ((congrArg (_ • ·) (hb.symm.trans (congrArg (b • ·) hx.fixed.symm))).trans
        ((congrArg (_ • ·) (mul_smul _ _ _).symm).trans (mul_smul _ _ _).symm))
  by_cases hβ : βy = βx
  swap
  · refine ⟨0, ?_⟩
    rw [map_zero, map_zero]
    refine hy.hom_eq (Eq.trans ?_ hz.symm)
    refine Eq.trans ?_ (congrArg (fun z => z • lowerGen hkill' x (toWeightObj M) g)
      (show (0 : Components hQ.toOther μ) = _ by
        rw [hex, hey]
        funext η
        rcases eq_or_ne η (ν₀ + βy) with rfl | hη
        · simp [Pi.single_eq_of_ne
            (show ν₀ + βy ≠ ν₀ + βx from fun e => hβ (add_left_cancel e))]
        · simp [hη]))
    exact (zero_smul _ _).symm
  have hperm : (y : Multiset I) = x := by simpa [βx, βy] using hβ
  let sy' : Canon.KLR.Seq βx := ⟨y, hperm.trans (Multiset.toFinsupp_toMultiset _).symm⟩
  have hey' : shiftWord hQ.toOther μ y (Pi.single ν₀ e₀) = Pi.single (ν₀ + βx) _ :=
    shiftWord_single sy' e₀
  obtain ⟨r, hr, hr'⟩ := exists_appendLowest_eq hQ hε hd hend hvan sx sy' (b (ν₀ + βx))
  obtain ⟨t, ht⟩ := exists_halfOther_eq hQ (ν := (x : Multiset I))
    (Multiset.toFinsupp_toMultiset _) sx sy' r hr
  refine ⟨t, ?_⟩
  obtain ⟨m, hm, rfl⟩ := Hom₂.exists_mk t
  have hP := preElt_mul_shiftWord (ν₀ := ν₀) (Multiset.toFinsupp_toMultiset (x : Multiset I)) hQ
    rfl hm (Pi.single ν₀ e₀ : Components hQ.toOther μ)
  rw [Pi.single_eq_same, ht] at hP
  have hm' : (preElt hQ.toOther μ m).unop * shiftWord hQ.toOther μ x (Pi.single ν₀ e₀) =
      shiftWord hQ.toOther μ y (Pi.single ν₀ e₀) *
        (b * shiftWord hQ.toOther μ x (Pi.single ν₀ e₀)) := by
    rw [hex, hey', single_mul_mul_single]
    funext η
    rcases eq_or_ne η (ν₀ + βx) with rfl | hη
    · rw [Pi.mul_apply, ← hex, hP, Pi.single_eq_same]
      exact hr'
    · rw [Pi.mul_apply, Pi.single_eq_of_ne hη, mul_zero, Pi.single_eq_of_ne hη]
  refine hy.hom_eq (Eq.trans ?_ hz.symm)
  rw [← hm']
  refine Eq.trans ?_ ((congrArg (_ • ·) hx.fixed.symm).trans (mul_smul _ _ _).symm)
  refine Eq.trans (congrArg (fun f : wordObj (model (action hQ.toOther μ) h).map (Fword y).reverse
      M.module ⟶ wordObj (model (action hQ.toOther μ) h).map (Fword x).reverse M.module =>
        f.hom (lowerGen hkill' y (toWeightObj M) g))
    (evalHom_toWeightObj (P := hQ.toOther) hkill hkill' M _ _ _).symm) ?_
  exact evalHom_downHom_lowerGen hkill' hQ0 hQs a (Multiset.coe_eq_coe.1 hperm) hm
    (toWeightObj M) g

include hkill' hfree hε hd hend hvan in
/-- A homogeneous map is the value of a bent arrow of the same degree. -/
theorem exists_mem_halfDegree_evalHom_downHom_eq (x y : List I) {n : ℤ}
    (φ : wordObj (model (action hQ.toOther μ) h).map (Fword y).reverse M.module ⟶
      wordObj (model (action hQ.toOther μ) h).map (Fword x).reverse M.module)
    (hφ : IsHomogeneous ((gradedLift (P := hQ.toOther) hw).pieces (Fword y).reverse a M.grade)
      ((gradedLift (P := hQ.toOther) hw).pieces (Fword x).reverse a M.grade) n φ) :
    ∃ t ∈ halfDegree Q C.pairing x y n, evalHom hkill M _ _
      (downHom (R := fun lam s t => coreRel k α Q lam s t ∪ extendedRel k α h c lam s t)
        hQ0 hQs a x y t) = φ := by
  let S := gradedLift (P := hQ.toOther) hw
  set ev := (evalHom hkill M (Fword y).reverse (Fword x).reverse).comp
    (downHom (R := fun lam s t => coreRel k α Q lam s t ∪ extendedRel k α h c lam s t)
      hQ0 hQs a x y)
  obtain ⟨t, rfl⟩ := exists_evalHom_downHom_eq hQ hkill hkill' hQ0 hQs hfree hε hd hend hvan x y φ
  have hev : ∀ m, ∀ t ∈ halfDegree Q C.pairing x y m,
      IsHomogeneous (S.pieces (Fword y).reverse a M.grade) (S.pieces (Fword x).reverse a M.grade)
        m (ev t) := fun m t htm =>
    KacMoody.ActionBridge.isHomogeneous_evalHom hkill M
      (KacMoody.Spanning.downHom_mem_degree hQ0 hQs C hw.coroot_root a htm)
  obtain ⟨t₀, ht₀, hsub⟩ : ∃ t₀ ∈ halfDegree Q C.pairing x y n, ∀ p,
      ∀ z ∈ S.pieces (Fword y).reverse a M.grade p, (ev t).hom z - (ev t₀).hom z ∈
        ⨆ j, ⨆ (_ : j ≠ p + n), S.pieces (Fword x).reverse a M.grade j := by
    have ht : t ∈ ⨆ m, halfDegree Q C.pairing x y m := by
      rw [Hom₂.iSup_degree]
      exact Submodule.mem_top
    clear hφ
    induction ht using Submodule.iSup_induction' with
    | mem m t htm =>
      rcases eq_or_ne m n with rfl | hmn
      · exact ⟨t, htm, fun p z _ => by rw [sub_self]; exact zero_mem _⟩
      · refine ⟨0, zero_mem _, fun p z hz => ?_⟩
        rw [map_zero ev]
        simp only [ModuleCat.hom_zero, LinearMap.zero_apply, sub_zero]
        exact Submodule.mem_iSup_of_mem (p + m) (Submodule.mem_iSup_of_mem (by omega)
          (hev m t htm p z hz))
    | zero => exact ⟨0, zero_mem _, fun p z _ => by rw [sub_self]; exact zero_mem _⟩
    | add t t' _ _ ih ih' =>
      obtain ⟨t₀, h₀, hs⟩ := ih
      obtain ⟨t₀', h₀', hs'⟩ := ih'
      refine ⟨t₀ + t₀', add_mem h₀ h₀', fun p z hz => ?_⟩
      simp only [map_add, ModuleCat.hom_add, LinearMap.add_apply, add_sub_add_comm]
      exact add_mem (hs p z hz) (hs' p z hz)
  refine ⟨t₀, ht₀, ?_⟩
  have hsrc : IsWeightGraded hQ.toOther μ α Λ _ _ (S.pieces (Fword y).reverse a M.grade) :=
    S.isGraded_pieces M.isGraded (Fword y).reverse
  have htgt : IsWeightGraded hQ.toOther μ α Λ _ _ (S.pieces (Fword x).reverse a M.grade) :=
    S.isGraded_pieces M.isGraded (Fword x).reverse
  suffices heq : ∀ z ∈ ⨆ p, S.pieces (Fword y).reverse a M.grade p,
      (ev t₀).hom z = (ev t).hom z from
    ModuleCat.hom_ext (LinearMap.ext fun z =>
      heq z (by rw [show iSup (S.pieces (Fword y).reverse a M.grade) = ⊤ from hsrc.iSup_eq_top]
                exact Submodule.mem_top))
  intro z hz
  induction hz using Submodule.iSup_induction' with
  | mem p z hz =>
    exact (sub_eq_zero.1 (Submodule.disjoint_def.1 (htgt.indep (p + n)) _
      (sub_mem (hφ p z hz) (hev n t₀ ht₀ p z hz)) (hsub p z hz))).symm
  | zero => rw [map_zero, map_zero]
  | add z z' _ _ hz hz' => rw [map_add, map_add, hz, hz']

omit [KacMoody.HasCoreRel α Q fun lam s t =>
  coreRel k α Q lam s t ∪ extendedRel k α h c lam s t] in
/-- Whiskering with empty words changes no value. -/
theorem evalHom_whisker_nil {p q : List (Letter I)} (ha : wordAct (act α) [] a = a)
    (hp : [] ++ p ++ [] = p) (hq : [] ++ q ++ [] = q)
    (η : Hom₂ k (act α) (KacMoody.Gen.reg leftReg) (KacMoody.Gen.dom leftDom)
      (KacMoody.Gen.cod leftCod)
        (fun lam s t => coreRel k α Q lam s t ∪ extendedRel k α h c lam s t)
      a p q) :
    evalHom hkill M p q (Hom₂.whisker [] [] ha hp hq η) = evalHom hkill M p q η := by
  obtain ⟨m, hm, rfl⟩ := Hom₂.exists_mk η
  refine congrArg (evalHom hkill M p q) ?_
  rw [Hom₂.whisker_mk]
  exact Hom₂.mk_congr (whisk_nil m)

end Full

section Morphisms

variable {c : X → I → kˣ} [Fact (KacMoody.IsBubbleCompatible α h Q c)]

/-- **Fullness on words of lowering letters.** A homogeneous map of degree `n` between the images
of the base module under `F_u` and `F_v` is the value of a 2-morphism of degree `n`. -/
theorem exists_mem_degreeSubmodule_evalHom_eq (hw : IsHighestWeight C μ α h Λ)
    (hkill : Kills (gradedLift (P := hQ.toOther) hw) Q c)
    (hkill' : Kills (weightLift (D := C)
      (isRepresentationOn_action (P := hQ.toOther) (lam := μ) hw).isWeighted) Q c)
    (hQ0 : ∀ i, Q i i = 0)
    (hQh : ∀ i j, i ≠ j → MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j]
      (Q i j) (-(2 * C.pairing i j)))
    (hQs : ∀ s t, Q t s = MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (Q s t))
    {ε : TensorProductAlgebra hQ.toOther (Fin.init μ) ν₀} (hε : IsIdempotentElem ε)
    (hd : ε ∈ TensorProductAlgebra.degreePiece hQ.toOther (Fin.init μ) ν₀ 0)
    (hend : ∀ a, ε * a * ε = a → ∃ r : k, a = r • ε)
    (hvan : ∀ (β : I →₀ ℕ) (w : Triple (ν₀ + β) 2) (u : List I) (z : List (Option I)),
      w.1 = none :: (u.map some ++ none :: z) → ¬ ((u : Multiset I) ≤ Finsupp.toMultiset ν₀) →
        TensorProductAlgebra.e hQ.toOther μ w = 0)
    {a b : KacMoody.U k α h Q c} (M : (gradedLift (P := hQ.toOther) hw).Modules a.as)
    (m₀ : M.module)
    (hfree : IsFreeOn (toWeightObj M) (Pi.single ν₀ (appendRed hQ.toOther ν₀ μ ε)) m₀)
    (f g : a ⟶ b) {u v : List I} (hf : f.1 = Fword u) (hg : g.1 = Fword v) {n : ℤ}
    (φ : wordObj (model (action hQ.toOther μ) h).map f.1 M.module ⟶
      wordObj (model (action hQ.toOther μ) h).map g.1 M.module)
    (hφ : IsHomogeneous ((gradedLift (P := hQ.toOther) hw).pieces f.1 a.as M.grade)
      ((gradedLift (P := hQ.toOther) hw).pieces g.1 a.as M.grade) n φ) :
    ∃ η ∈ KacMoody.U.degreeSubmodule C hw.coroot_root hQ0 hQh f g n,
      evalHom hkill M f.1 g.1 η = φ := by
  have : KacMoody.HasCoreRel α Q
      (fun lam x y => coreRel k α Q lam x y ∪ extendedRel k α h c lam x y) :=
    ⟨fun _ _ _ => Set.subset_union_left⟩
  suffices key : ∀ (p q : List (Letter I)) (hp : [] ++ (Fword u.reverse).reverse ++ [] = p)
      (hq : [] ++ (Fword v.reverse).reverse ++ [] = q)
      (φ : wordObj (model (action hQ.toOther μ) h).map p M.module ⟶
        wordObj (model (action hQ.toOther μ) h).map q M.module),
      IsHomogeneous ((gradedLift (P := hQ.toOther) hw).pieces p a.as M.grade)
        ((gradedLift (P := hQ.toOther) hw).pieces q a.as M.grade) n φ →
      ∃ t ∈ halfDegree Q C.pairing v.reverse u.reverse n, evalHom hkill M p q
        (Hom₂.whisker [] [] (wordAct_nil a.as) hp hq
          (downHom (R := fun lam x y => coreRel k α Q lam x y ∪ extendedRel k α h c lam x y)
            hQ0 hQs a.as v.reverse u.reverse t)) = φ by
    obtain ⟨t, ht, he⟩ := key f.1 g.1 (KacMoody.U.downLift_word hf)
      (KacMoody.U.downLift_word hg) φ hφ
    exact ⟨KacMoody.U.downLift hQ0 hQs f g hf hg t,
      KacMoody.U.downLift_mem_deg C hw.coroot_root hQ0 hQh hQs f g hf hg ht, he⟩
  intro p q hp hq φ hφ
  obtain rfl : (Fword u.reverse).reverse = p := by simpa using hp
  obtain rfl : (Fword v.reverse).reverse = q := by simpa using hq
  obtain ⟨t, ht, he⟩ := exists_mem_halfDegree_evalHom_downHom_eq hQ hkill hkill' hQ0 hQs hfree
    hε hd hend hvan v.reverse u.reverse φ hφ
  exact ⟨t, ht, (evalHom_whisker_nil hQ hkill _ hp hq _).trans he⟩

end Morphisms

end Canon.Stendhal.Components

end
