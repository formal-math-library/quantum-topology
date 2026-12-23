import Canon.Lemmas.BandInsulator.BandFrame
import Canon.Lemmas.KTheory.KaroubiInverse
import Canon.Lemmas.KTheory.OddAutomorphism

/-!
# Isomorphisms and sums of twisted bundles

Isomorphic graded twisted bundles and triples have equal classes, and the bundle of a block sum
of bands is the direct sum of the bundles.

## Main definitions

* `KTheory.TwistedBundle.IsIsoMap`: fibrewise maps giving an isomorphism.
* `KTheory.GradedTwistedBundle.Iso`, `KTheory.GradationTriple.Iso`: isomorphisms.
* `KTheory.BandFrame.graded`, `KTheory.BandFrame.triple`: the objects of a band with odd fields.

## Main results

* `Supplements.hasOddInvolution_iff_iso_neg`: an odd automorphism is an isomorphism of square `-1`
  with the bundle of opposite gradation.
-/

noncomputable section

open Matrix Bundle AltlandZirnbauer

namespace KTheory

variable {τ : EquivariantTwist}

namespace TwistedBundle

/-- Fibrewise linear equivalences form an isomorphism of twisted bundles: they are continuous with
continuous inverse and commute with the action. -/
structure IsIsoMap (E F : TwistedBundle τ) (f : ∀ x, E.bundle.E x ≃ₗ[ℂ] F.bundle.E x) : Prop where
  /-- Continuity. -/
  continuous : Continuous fun p : TotalSpace ℂ E.bundle.E =>
    (⟨p.proj, f p.proj p.snd⟩ : TotalSpace ℂ F.bundle.E)
  /-- Continuity of the inverse. -/
  continuous_symm : Continuous fun p : TotalSpace ℂ F.bundle.E =>
    (⟨p.proj, (f p.proj).symm p.snd⟩ : TotalSpace ℂ E.bundle.E)
  /-- The action is kept. -/
  map_op : ∀ (e : τ.extension.carrier) {x y : τ.space} (h : y = τ.liftAct e x)
    (v : E.bundle.E x), f y (E.op e h v) = F.op e h (f x v)

namespace IsIsoMap

variable {E F G E' F' : TwistedBundle τ} {f : ∀ x, E.bundle.E x ≃ₗ[ℂ] F.bundle.E x}

/-- The identity. -/
lemma refl (E : TwistedBundle τ) : IsIsoMap E E fun _ => LinearEquiv.refl ℂ _ :=
  ⟨continuous_id, continuous_id, fun _ _ _ _ _ => rfl⟩

/-- The inverse. -/
lemma symm (h : IsIsoMap E F f) : IsIsoMap F E fun x => (f x).symm where
  continuous := h.continuous_symm
  continuous_symm := by simpa using h.continuous
  map_op e {x y} hxy v := by
    rw [LinearEquiv.symm_apply_eq, h.map_op, LinearEquiv.apply_symm_apply]

/-- The composite. -/
lemma trans (h : IsIsoMap E F f) {g : ∀ x, F.bundle.E x ≃ₗ[ℂ] G.bundle.E x}
    (k : IsIsoMap F G g) : IsIsoMap E G fun x => (f x).trans (g x) where
  continuous := k.continuous.comp h.continuous
  continuous_symm := h.continuous_symm.comp k.continuous_symm
  map_op e {x y} hxy v := by simp [h.map_op, k.map_op]

/-- A sum map after an isomorphism. -/
lemma comp_sum (h : IsIsoMap E F f)
    {s : ∀ x, F.bundle.E x ≃ₗ[ℂ] G.bundle.E x × E'.bundle.E x} (k : F.IsSumMap G E' s) :
    E.IsSumMap G E' fun x => (f x).trans (s x) :=
  ⟨k.1.comp h.continuous, h.continuous_symm.comp k.2.1,
    fun e {x y} hxy v => by simp [h.map_op, k.2.2]⟩

/-- Isomorphisms of the summands after a sum map. -/
lemma sum_comp {s : ∀ x, G.bundle.E x ≃ₗ[ℂ] E.bundle.E x × E'.bundle.E x}
    (k : G.IsSumMap E E' s) (h : IsIsoMap E F f)
    {f' : ∀ x, E'.bundle.E x ≃ₗ[ℂ] F'.bundle.E x} (h' : IsIsoMap E' F' f') :
    G.IsSumMap F F' fun x => (s x).trans ((f x).prodCongr (f' x)) := by
  have d := RealBundle.sum_isInducing E.bundle E'.bundle
  have d' := RealBundle.sum_isInducing F.bundle F'.bundle
  have c : Continuous fun p : TotalSpace ℂ (E.bundle.whitneySum E'.bundle).E =>
      (⟨p.proj, (f p.proj p.snd.1, f' p.proj p.snd.2)⟩ :
        TotalSpace ℂ (F.bundle.whitneySum F'.bundle).E) :=
    d'.continuous_iff.2 ((h.continuous.comp (continuous_fst.comp d.continuous)).prodMk
      (h'.continuous.comp (continuous_snd.comp d.continuous)))
  have c' : Continuous fun p : TotalSpace ℂ (F.bundle.whitneySum F'.bundle).E =>
      (⟨p.proj, ((f p.proj).symm p.snd.1, (f' p.proj).symm p.snd.2)⟩ :
        TotalSpace ℂ (E.bundle.whitneySum E'.bundle).E) :=
    d.continuous_iff.2 ((h.continuous_symm.comp (continuous_fst.comp d'.continuous)).prodMk
      (h'.continuous_symm.comp (continuous_snd.comp d'.continuous)))
  refine ⟨c.comp k.1, k.2.1.comp c', fun e {x y} hxy v => ?_⟩
  simp [k.2.2, h.map_op, h'.map_op]

end IsIsoMap

end TwistedBundle

/-- An isomorphism of graded twisted bundles exists. -/
def GradedTwistedBundle.Iso (P Q : GradedTwistedBundle τ (.trivial τ)) : Prop :=
  ∃ f, TwistedBundle.IsIsoMap P.toTwistedBundle Q.toTwistedBundle f ∧
    ∀ x v, f x (P.grading.toFun x v) = Q.grading.toFun x (f x v)

/-- An isomorphism of triples exists. -/
def GradationTriple.Iso (P Q : GradationTriple τ) : Prop :=
  ∃ f, TwistedBundle.IsIsoMap P.toTwistedBundle Q.toTwistedBundle f ∧
    (∀ x v, f x (P.first.toFun x v) = Q.first.toFun x (f x v)) ∧
    ∀ x v, f x (P.second.toFun x v) = Q.second.toFun x (f x v)

/-- The inverse of an isomorphism. -/
lemma GradedTwistedBundle.Iso.symm {P Q : GradedTwistedBundle τ (.trivial τ)} (h : P.Iso Q) :
    Q.Iso P := by
  obtain ⟨f, hf, hg⟩ := h
  exact ⟨_, hf.symm, fun x v => by
    rw [LinearEquiv.symm_apply_eq, hg, LinearEquiv.apply_symm_apply]⟩

/-- The composite of isomorphisms. -/
lemma GradedTwistedBundle.Iso.trans {P Q R : GradedTwistedBundle τ (.trivial τ)} (h : P.Iso Q)
    (k : Q.Iso R) : P.Iso R := by
  obtain ⟨f, hf, hg⟩ := h
  obtain ⟨g, hg', hg''⟩ := k
  exact ⟨_, hf.trans hg', fun x v => by simp [hg, hg'']⟩

/-- An odd automorphism is transported along an isomorphism. -/
lemma GradedTwistedBundle.Iso.hasOddInvolution {P Q : GradedTwistedBundle τ (.trivial τ)}
    (h : P.Iso Q) (ho : P.HasOddInvolution) : Q.HasOddInvolution := by
  obtain ⟨f, hf, hg⟩ := h
  obtain ⟨q, hq⟩ := Supplements.hasOddInvolution_iff.1 ho
  refine Supplements.hasOddInvolution_of_gradation
    { toFun := fun x => (f x).toLinearMap ∘ₗ q.toFun x ∘ₗ (f x).symm.toLinearMap
      toFun_toFun := fun x v => by simp [q.toFun_toFun]
      continuous_toFun := hf.continuous.comp (q.continuous_toFun.comp hf.continuous_symm)
      op_toFun := fun e {x y} hxy v => ?_ } fun x v => ?_
  all_goals obtain ⟨w, rfl⟩ := (f x).surjective v
  · simp [← hf.map_op, q.op_toFun]
  · simp [← hg, hq]

namespace BandFrame

open FreeFermion (cjVec)

variable {n m : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] (B : BandFrame τ n)

/-- The graded bundle of a band and an odd field of involutions. -/
abbrev graded {A : τ.space → Matrix n n ℂ} (hA : B.IsOddField A)
    (hs : ∀ x, A x * A x = B.P x) : GradedTwistedBundle τ (.trivial τ) :=
  .ofGradation (B.gradation hA hs)

/-- The triple of a band and two odd fields of involutions. -/
abbrev triple {A A' : τ.space → Matrix n n ℂ} (hA : B.IsOddField A)
    (hs : ∀ x, A x * A x = B.P x) (hA' : B.IsOddField A') (hs' : ∀ x, A' x * A' x = B.P x) :
    GradationTriple τ :=
  ⟨B.twisted, B.gradation hA hs, B.gradation hA' hs'⟩

/-- The band with empty fibres. -/
def zero (τ : EquivariantTwist) : BandFrame τ (Fin 0) where
  P := 0
  U _ := 0
  herm _ := Subsingleton.elim _ _
  idem _ := Subsingleton.elim _ _
  proj_mul _ _ := Subsingleton.elim _ _
  mul_proj _ _ := Subsingleton.elim _ _
  isometry _ _ := Subsingleton.elim _ _
  mul _ _ _ := Subsingleton.elim _ _
  inl _ _ := Subsingleton.elim _ _
  lift _ _ := Subsingleton.elim _ _

/-- The field of the empty band. -/
lemma isOddField_zero (τ : EquivariantTwist) : (zero τ).IsOddField fun _ => 0 :=
  ⟨continuous_const, fun _ => Subsingleton.elim _ _, fun _ => Subsingleton.elim _ _,
    fun _ _ => Subsingleton.elim _ _⟩

/-- The graded bundle with empty fibres. -/
abbrev zeroGraded (τ : EquivariantTwist) : GradedTwistedBundle τ (.trivial τ) :=
  (zero τ).graded (isOddField_zero τ) fun _ => Subsingleton.elim _ _

/-- The triple with empty fibres. -/
abbrev zeroTriple (τ : EquivariantTwist) : GradationTriple τ :=
  (zero τ).triple (isOddField_zero τ) (fun _ => Subsingleton.elim _ _) (isOddField_zero τ)
    fun _ => Subsingleton.elim _ _

instance subsingleton_zero (x : τ.space) : Subsingleton ((zero τ).twisted.bundle.E x) :=
  inferInstanceAs (Subsingleton (FreeFermion.RangeFibre _ x))

/-- The bundle of a block sum is the sum of the bundles. -/
lemma isSumMap_sum (B' : BandFrame τ m) :
    (B.sum B').twisted.IsSumMap B.twisted B'.twisted fun x =>
      FreeFermion.rangeSumEquiv (hc := B.P.continuous) (hP := B.idem) (hc' := B'.P.continuous)
        (hQ := B'.idem) (hc'' := (B.sum B').P.continuous) (hPQ := (B.sum B').idem) x := by
  refine ⟨FreeFermion.continuous_rangeSumEquiv.1, FreeFermion.continuous_rangeSumEquiv.2,
    fun e {x y} h v => ?_⟩
  refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
  · show (fromBlocks (B.U e x) 0 0 (B'.U e x) *ᵥ cjVec (τ.antiFlag e) v.1) ∘ Sum.inl =
      B.U e x *ᵥ cjVec (τ.antiFlag e) (v.1 ∘ Sum.inl)
    rw [fromBlocks_mulVec]
    funext i
    cases τ.antiFlag e
    · simp [cjVec, Function.comp_def]
    · simp [cjVec, Function.comp_def]
      rfl
  · show (fromBlocks (B.U e x) 0 0 (B'.U e x) *ᵥ cjVec (τ.antiFlag e) v.1) ∘ Sum.inr =
      B'.U e x *ᵥ cjVec (τ.antiFlag e) (v.1 ∘ Sum.inr)
    rw [fromBlocks_mulVec]
    funext i
    cases τ.antiFlag e
    · simp [cjVec, Function.comp_def]
    · simp [cjVec, Function.comp_def]
      rfl

end BandFrame

/-- The class of the bundle with empty fibres. -/
lemma ModuleClasses.mk_zeroGraded (τ : EquivariantTwist) :
    ModuleClasses.mk (BandFrame.zeroGraded τ) = 0 :=
  (QuotientAddGroup.eq_zero_iff _).2 (AddSubgroup.subset_closure (Or.inr
    ⟨_, Supplements.hasOddInvolution_of_gradation (BandFrame.zeroGraded τ).grading
      fun _ _ => Subsingleton.elim (α := (BandFrame.zero τ).twisted.bundle.E _) _ _, rfl⟩))

/-- A direct sum has the sum of the classes. -/
lemma ModuleClasses.mk_of_isDirectSum {A : AlgebraTwist τ} {P Q R : GradedTwistedBundle τ A}
    (h : P.IsDirectSum Q R) :
    ModuleClasses.mk P = ModuleClasses.mk Q + ModuleClasses.mk R := by
  have h0 : (QuotientAddGroup.mk (FreeAbelianGroup.of P - .of Q - .of R) :
      FreeAbelianGroup (GradedTwistedBundle τ A) ⧸ moduleRelations τ A) = 0 :=
    (QuotientAddGroup.eq_zero_iff _).2
      (AddSubgroup.subset_closure (Or.inl ⟨P, Q, R, h, rfl⟩))
  rw [← sub_eq_zero, ← sub_sub]
  exact h0

/-- An isomorphism makes the source the sum of the target and the empty bundle. -/
lemma TwistedBundle.IsIsoMap.exists_sumMap_zero {E F : TwistedBundle τ}
    {f : ∀ x, E.bundle.E x ≃ₗ[ℂ] F.bundle.E x} (hf : E.IsIsoMap F f) :
    ∃ s, E.IsSumMap F (BandFrame.zero τ).twisted s ∧ ∀ x v, s x v = (f x v, 0) := by
  let Z := (BandFrame.zero τ).twisted
  have hz : ∀ x, Subsingleton (Z.bundle.E x) := fun x => BandFrame.subsingleton_zero x
  let s : ∀ x, E.bundle.E x ≃ₗ[ℂ] F.bundle.E x × Z.bundle.E x := fun x =>
    { toFun := fun v => (f x v, 0)
      map_add' := fun v w => Prod.ext (map_add (f x) v w) (Subsingleton.elim _ _)
      map_smul' := fun r v => Prod.ext (map_smul (f x) r v) (Subsingleton.elim _ _)
      invFun := fun w => (f x).symm w.1
      left_inv := fun v => (f x).symm_apply_apply v
      right_inv := fun w => Prod.ext ((f x).apply_symm_apply w.1) (Subsingleton.elim _ _) }
  have d := RealBundle.sum_isInducing F.bundle Z.bundle
  have h0 : Continuous fun p : TotalSpace ℂ E.bundle.E =>
      (⟨p.proj, 0⟩ : TotalSpace ℂ Z.bundle.E) :=
    (FreeFermion.rangeBundle_isInducing (P := (BandFrame.zero τ).P)
      (hc := (BandFrame.zero τ).P.continuous) (hP := (BandFrame.zero τ).idem)).continuous_iff.2
      (E.bundle.continuous_proj.prodMk (continuous_const (y := (0 : Fin 0 → ℂ))))
  exact ⟨s, ⟨d.continuous_iff.2 (hf.continuous.prodMk h0),
    hf.continuous_symm.comp (continuous_fst.comp d.continuous),
    fun e {x y} hxy v => Prod.ext (hf.map_op e hxy v) (Subsingleton.elim _ _)⟩, fun _ _ => rfl⟩

/-- Isomorphic graded bundles have one class. -/
lemma ModuleClasses.mk_iso {P Q : GradedTwistedBundle τ (.trivial τ)} (h : P.Iso Q) :
    ModuleClasses.mk P = ModuleClasses.mk Q := by
  obtain ⟨f, hf, hg⟩ := h
  obtain ⟨s, hs, hsv⟩ := hf.exists_sumMap_zero
  rw [ModuleClasses.mk_of_isDirectSum (P := P) (Q := Q) (R := BandFrame.zeroGraded τ)
    (Supplements.isDirectSum_iff.2 ⟨s, hs, fun x v => by
      simp only [hsv]
      exact Prod.ext (hg x v)
        (Subsingleton.elim (α := (BandFrame.zero τ).twisted.bundle.E x) _ _)⟩),
    ModuleClasses.mk_zeroGraded, add_zero]

/-- An isomorphic triple is a summand with complement zero. -/
lemma GradationTriple.Iso.isDirectSum_zero {P Q : GradationTriple τ} (h : P.Iso Q) :
    P.IsDirectSum Q (BandFrame.zeroTriple τ) := by
  obtain ⟨f, hf, hg, hg'⟩ := h
  obtain ⟨s, hs, hsv⟩ := hf.exists_sumMap_zero
  refine ⟨s, hs, fun x v => ?_, fun x v => ?_⟩ <;> simp only [hsv]
  · exact Prod.ext (hg x v) (Subsingleton.elim (α := (BandFrame.zero τ).twisted.bundle.E x) _ _)
  · exact Prod.ext (hg' x v) (Subsingleton.elim (α := (BandFrame.zero τ).twisted.bundle.E x) _ _)

/-- Isomorphic triples have one class. -/
lemma KaroubiK.mk_iso {P Q : GradationTriple τ} (h : P.Iso Q) : KaroubiK.mk P = KaroubiK.mk Q := by
  rw [mk_of_isDirectSum h.isDirectSum_zero, mk_of_eq (P := BandFrame.zeroTriple τ) rfl, add_zero]

end KTheory

/-- **Odd automorphisms exchange the degrees**: a graded bundle has one exactly if it has an
isomorphism of square `-1` with the bundle of opposite gradation. -/
theorem Supplements.hasOddInvolution_iff_iso_neg {τ : KTheory.EquivariantTwist}
    {P : KTheory.GradedTwistedBundle τ (.trivial τ)} :
    P.HasOddInvolution ↔
      ∃ u, KTheory.TwistedBundle.IsIsoMap P.toTwistedBundle P.toTwistedBundle u ∧
        (∀ x v, u x (u x v) = -v) ∧ ∀ x v, u x (P.grading.toFun x v) = -P.grading.toFun x (u x v) :=
  KTheory.GradedTwistedBundle.hasOddInvolution_iff_commute.trans
    ⟨fun ⟨u, hc, hc', hs, hg, ho⟩ => ⟨u, ⟨hc, hc', fun e {_ _} h v => (ho e h v).symm⟩, hs, hg⟩,
      fun ⟨u, hu, hs, hg⟩ => ⟨u, hu.continuous, hu.continuous_symm, hs, hg,
        fun e {_ _} h v => (hu.map_op e h v).symm⟩⟩

end
