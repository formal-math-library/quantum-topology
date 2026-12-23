/-
Projection to the classes restricting to a spin test by loops coloured by one polynomial.
-/
import Canon.Bridge.Proofs.SpinModular.SpinTQFT.Transfer.BandLoop
import Canon.Bridge.Proofs.SpinModular.SpinTQFT.Transfer.Relation
import Canon.Bridge.Proofs.SpinModular.SpinTQFT.Transfer.Separation
import Canon.Lemmas.Skein.BandFamilyMap
import Canon.Lemmas.Skein.BandFamilyOpens
import Canon.Other.Proofs.Skein.Threading
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators

/-!
# The projection to the classes over a test

A forward formula on a closed linked bordism turns the sum over the twisted classes of their
values, each times the product of the signs of the class on the loops of some bands, into a
combination of the values of `θ` with copies of the bands.  Bands inside a spin test separate the
finitely many classes on finitely many composites with it, so the sums over the classes that
restrict to the structure of the test are combinations of the values of `θ` on tests that do not
depend on the composite.

## Main definitions

* `Canon.LinkedBordism.TwistedClass`, `Canon.LinkedBordism.twistedValue`.
* `Canon.LinkedBordism.HasForwardFormula`.

## Main results

* `Canon.LinkedBordism.exists_forwardTests`
* `Canon.LinkedBordism.sum_variantValue_eq_zero_of_hasForwardFormula`
-/

open scoped Manifold ContDiff Topology Polynomial
open Set Function Module Manifold.OrientedFrameBundle

noncomputable section

namespace Canon

section Copies

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The heights of `k` parallel copies in a band of half-width one. -/
def copyHeight (k : ℕ) (j : Fin k) : ℝ := ((j : ℝ) + 1) / (k + 1)

theorem abs_copyHeight_lt (k : ℕ) (j : Fin k) : |copyHeight k j| < 1 := by
  have h : (j : ℝ) < k := Nat.cast_lt.2 j.2
  rw [copyHeight, abs_of_nonneg (by positivity), div_lt_one (by positivity)]
  linarith

theorem copyHeight_injective (k : ℕ) : Injective (copyHeight k) := fun i j h => by
  rw [copyHeight, copyHeight, div_left_inj' (by positivity), add_left_inj, Nat.cast_inj] at h
  exact Fin.ext h

/-- A band of a family is a band of half-width one. -/
theorem isSmoothBand_of_isBandFamily {n : ℕ} {e : Fin n → ℝ × ℝ → M}
    (he : Skein.IsBandFamily I e) (c : Fin n) : IsSmoothBand I (e c) 1 where
  width_pos := one_pos
  smooth := he.1 c
  periodic s t := he.2.1 c t s
  injective t t' s s' hs hs' h := (he.2.2.2.1 c c t s t' s' hs hs' h).2
  immersion t s hs := he.2.2.1 c t s hs

variable [IsManifold I ∞ M]

/-- The union of `i c` parallel copies of each band `c` of a family. -/
def bandCopies {n : ℕ} {e : Fin n → ℝ × ℝ → M} (he : Skein.IsBandFamily I e) (i : Fin n → ℕ) :
    FramedLink I M where
  numComponents := ∑ c, i c
  band j t := bandLongitude I (e (finSigmaFinEquiv.symm j).1)
    (copyHeight _ (finSigmaFinEquiv.symm j).2) t
  isFramedLinkBand := by
    have h : ∀ c, IsFramedLinkBand fun j t => bandLongitude I (e c) (copyHeight (i c) j) t :=
      fun c => (isSmoothBand_of_isBandFamily he c).isFramedLinkBand (copyHeight_injective _)
        (abs_copyHeight_lt _)
    refine ⟨fun j => (h _).smooth _, fun j => (h _).periodic _, fun j j' s t hst => ?_,
      fun j u => (h _).independent _ u⟩
    suffices ∀ p q : (c : Fin n) × Fin (i c),
        e p.1 (s, copyHeight _ p.2) = e q.1 (t, copyHeight _ q.2) →
          p = q ∧ ∃ k : ℤ, t = s + k by
      obtain ⟨hpq, hk⟩ := this _ _ hst
      exact ⟨finSigmaFinEquiv.symm.injective hpq, hk⟩
    rintro ⟨c, a⟩ ⟨c', a'⟩ hpq
    obtain ⟨rfl, hh, hk⟩ := he.2.2.2.1 c c' s _ t _ (abs_copyHeight_lt _ a).le
      (abs_copyHeight_lt _ a').le hpq
    rw [copyHeight_injective _ hh]
    exact ⟨rfl, hk⟩

/-- The framed points of parallel copies. -/
theorem support_bandCopies {n : ℕ} {e : Fin n → ℝ × ℝ → M} (he : Skein.IsBandFamily I e)
    (i : Fin n → ℕ) :
    (bandCopies he i).support =
      ⋃ c, ⋃ j : Fin (i c), range (bandLongitude I (e c) (copyHeight (i c) j)) :=
  ((finSigmaFinEquiv.symm.surjective.iUnion_comp fun p : (c : Fin n) × Fin (i c) =>
    range (bandLongitude I (e p.1) (copyHeight _ p.2)))).trans (iUnion_sigma _)

omit [IsManifold I ∞ M] in
/-- A map carries the longitudes of a band to those of the band it carries. -/
theorem tangentMap_bandLongitude {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {N : Type*}
    [TopologicalSpace N] [ChartedSpace H' N] {f : M → N} {e : ℝ × ℝ → M} {s t : ℝ}
    (hf : MDifferentiableAt I J f (e (t, s))) (he : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I e (t, s)) :
    tangentMap I J f (bandLongitude I e s t) = bandLongitude J (f ∘ e) s t :=
  (tangentMap_comp_at (⟨(t, s), ((0 : ℝ), (1 : ℝ))⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ))
    hf he).symm

end Copies

namespace LinkedBordism

section Closed

variable (W : LinkedBordism BordismB.ExtendedSpinSurface.empty.toExtendedSurface.toOther
  BordismB.ExtendedSpinSurface.empty.toExtendedSurface.toOther)

/-- Structures twisted on the link are one when they are isomorphic. -/
instance twistedSetoid : Setoid
    {Q : _root_.Manifold.RigidSpinStructure W.freeOrientation //
      ∀ a ∈ W.link.image, Q.IsTwistedAt a} where
  r Q Q' := Q.1.IsPullback id Q'.1 ∅
  iseqv := ⟨fun Q => _root_.Manifold.RigidSpinStructure.isPullback_id Q.1 _,
    _root_.Manifold.RigidSpinStructure.isPullback_id_symm,
    _root_.Manifold.RigidSpinStructure.isPullback_id_trans⟩

/-- The classes twisted on the link of a closed linked bordism. -/
def TwistedClass : Type := Quotient W.twistedSetoid

/-- The sign of a class on a closed curve of frames. -/
def classSign (γ : C(Circle, _root_.Manifold.OrientedFrameBundle W.freeOrientation)) :
    W.TwistedClass → ℤˣ :=
  Quotient.lift (fun Q => Q.1.toFun (FundamentalGroup.circleLoop γ)) fun Q Q' h => by
    obtain ⟨k, -, e⟩ := _root_.Manifold.RigidSpinStructure.isPullback_id_iff.1 h
    show Q.1.toFun _ = Q'.1.toFun _
    rw [e, ← _root_.Manifold.RigidSpinStructure.transport_toFun,
      _root_.Manifold.RigidSpinStructure.transport_gauge, PathTransport.gauge_toFun,
      mul_comm _ (k _), mul_inv_cancel_left]
    rfl

variable {Z : SpinLinkedBordism BordismB.ExtendedSpinSurface.empty BordismB.ExtendedSpinSurface.empty → ℂ}
  (hZ : ∀ M N, M.IsEquivalent N → Z M = Z N)

/-- The value of a class on a closed linked bordism. -/
def twistedValue : W.TwistedClass → ℂ :=
  Quotient.lift (fun Q => Z (SpinLinkedBordism.closedWith W Q.2)) fun Q Q' h =>
    hZ _ _ (SpinLinkedBordism.isEquivalent_mk _ _ _ _ _ _ <| by
      rw [freeEndFrames_eq_empty]
      exact h)

/-- On the closed linked bordism there are finitely many twisted classes and, for bands off the
link with band loops of frames, their normalised values with the signs opposite to those of the
classes on the loops add up to the values of `θ` with the copies of the bands by `P`. -/
def HasForwardFormula
    (θ : LinkedBordism BordismB.ExtendedSpinSurface.empty.toExtendedSurface.toOther
      BordismB.ExtendedSpinSurface.empty.toExtendedSurface.toOther → ℂ) (P : ℂ[X]) : Prop :=
  Finite W.TwistedClass ∧
    ∀ (n : ℕ) (e : Fin n → ℝ × ℝ → W.linkFree)
      (γ : Fin n → C(Circle, _root_.Manifold.OrientedFrameBundle W.freeOrientation)),
      Skein.IsBandFamily (collarModel 2) e →
      (∀ c, IsBandLoop (Bordism.finrank_collarModel 2) (e c) (γ c)) →
      ∀ (L : (Fin n → ℕ) → FramedLink (collarModel 2) W.bordism.carrier)
        (hL : ∀ i j t, ((L i).band j t).proj ∈ (collarModel 2).interior W.bordism.carrier),
        (∀ i, (L i).support = W.link.support ∪ ⋃ c, ⋃ j : Fin (i c),
          range (bandLongitude (collarModel 2) (Subtype.val ∘ e c) (copyHeight (i c) j))) →
        ((2 : ℂ) ^ Nat.card (ConnectedComponents W.bordism.carrier))⁻¹ *
            ∑ᶠ C, (∏ c, -((W.classSign (γ c) C : ℤ) : ℂ)) * W.twistedValue hZ C =
          ∑ i ∈ Fintype.piFinset fun _ => P.support,
            (∏ c, P.coeff (i c)) * θ (W.toWeightedBordism.withLink (L i) (hL i))

end Closed

variable {S : BordismB.ExtendedSpinSurface} {y : SpinLinkedBordism S BordismB.ExtendedSpinSurface.empty}
  {Z : SpinLinkedBordism BordismB.ExtendedSpinSurface.empty BordismB.ExtendedSpinSurface.empty → ℂ}
  {hZ : ∀ M N, M.IsEquivalent N → Z M = Z N}

/-- A class over a test is a twisted class of the composite. -/
def toTwisted (x : LinkedBordism BordismB.ExtendedSpinSurface.empty.toExtendedSurface.toOther
      S.toExtendedSurface.toOther) (y : SpinLinkedBordism S BordismB.ExtendedSpinSurface.empty) :
    x.GluedClass y → (x.comp y.toLinkedBordism).TwistedClass :=
  Quotient.lift (fun Q => Quotient.mk _ ⟨Q.1, Q.2.1⟩) fun _ _ h => Quotient.sound h

theorem injective_toTwisted (x : LinkedBordism BordismB.ExtendedSpinSurface.empty.toExtendedSurface.toOther
    S.toExtendedSurface.toOther) : Injective (x.toTwisted y) := fun c c' =>
  Quotient.inductionOn₂ c c' fun _ _ h =>
    Quotient.sound (Quotient.exact (s := (x.comp y.toLinkedBordism).twistedSetoid) h)

/-- **Sums over the classes over a test are combinations of the values of `θ` on tests that do
not depend on the composite.** -/
theorem exists_forwardTests {ι : Type} [Finite ι]
    (x : ι → LinkedBordism BordismB.ExtendedSpinSurface.empty.toExtendedSurface.toOther
      S.toExtendedSurface.toOther)
    (θ : LinkedBordism BordismB.ExtendedSpinSurface.empty.toExtendedSurface.toOther
      BordismB.ExtendedSpinSurface.empty.toExtendedSurface.toOther → ℂ) (P : ℂ[X])
    (hF : ∀ i, ((x i).comp y.toLinkedBordism).HasForwardFormula hZ θ P) :
    ∃ (κ : Type) (_ : Fintype κ) (b : κ → ℂ)
      (t : κ → LinkedBordism S.toExtendedSurface.toOther
        BordismB.ExtendedSpinSurface.empty.toExtendedSurface.toOther),
      ∀ i, ((2 : ℂ) ^ Nat.card
          (ConnectedComponents ((x i).comp y.toLinkedBordism).bordism.carrier))⁻¹ *
        ∑ᶠ C, (x i).classValue y hZ C = ∑ k, b k * θ ((x i).comp (t k)) := by
  classical
  have := fun i => (hF i).1
  -- separate the classes on the composites from the structure of the test
  let res : (Option (Σ i, ((x i).comp y.toLinkedBordism).TwistedClass)) →
      _root_.Manifold.RigidSpinStructure y.freeOrientation := fun o => o.elim y.spin fun p =>
    _root_.Manifold.RigidSpinStructure.comap ((x p.1).preserves_inrFree _)
      ((x p.1).contMDiff_inrFree _) (Quotient.out p.2).1
  obtain ⟨n, L₀, c₀, ⟨e, he, -, hcore⟩, hsep⟩ :=
    _root_.Manifold.RigidSpinStructure.exists_hasCores_separating (Bordism.finrank_collarModel 2) res
  choose ℓ hℓ using fun a : Fin n => exists_isBandLoop (Bordism.finrank_collarModel 2) y.freeOrientation
    (he.1 a) (he.2.1 a) (fun s => he.2.2.1 a s 0 (by simp))
    fun s => he.2.2.2.2 a s 0 (by simp)
  have hproj : ∀ a, ((proj (o := y.freeOrientation)).comp (ℓ a)) = c₀ a := fun a =>
    ContinuousMap.ext fun z => by
      obtain ⟨θ', rfl⟩ := Circle.exp_surjective z
      rw [show θ' = 2 * Real.pi * (θ' / (2 * Real.pi)) by field_simp, hcore]
      exact (hℓ a).proj_eq _
  let ε : Fin n → ℤˣ := fun a => y.spin.toFun (FundamentalGroup.circleLoop (ℓ a))
  let push : ∀ i, Fin n → C(Circle, _root_.Manifold.OrientedFrameBundle
      ((x i).comp y.toLinkedBordism).freeOrientation) := fun i a =>
    ((x i).pushInr y.toLinkedBordism).comp (ℓ a)
  -- the indicator of the classes over the test
  have hcomap : ∀ i (Q : _root_.Manifold.RigidSpinStructure
      ((x i).comp y.toLinkedBordism).freeOrientation) a,
      (_root_.Manifold.RigidSpinStructure.comap ((x i).preserves_inrFree y.toLinkedBordism)
        ((x i).contMDiff_inrFree _) Q).toFun (FundamentalGroup.circleLoop (ℓ a)) =
        Q.toFun (FundamentalGroup.circleLoop (push i a)) := fun i Q a => by
    rw [← _root_.Manifold.RigidSpinStructure.transport_toFun,
      _root_.Manifold.RigidSpinStructure.transport_comap]
    exact Q.transport.toFun_congr _ _ fun _ => rfl
  have hind : ∀ i C, ((∀ a, ((x i).comp y.toLinkedBordism).classSign (push i a) C = ε a) ↔
      C ∈ range ((x i).toTwisted y)) := by
    intro i C
    refine ⟨fun h => ?_, ?_⟩
    · by_contra hC
      obtain ⟨a, ha⟩ := hsep none (some ⟨i, C⟩) fun k hk => hC <| by
        refine ⟨Quotient.mk _ ⟨(Quotient.out C).1, (Quotient.out C).2,
          (_root_.Manifold.RigidSpinStructure.isPullback_iff ((x i).preserves_inrFree _)
            ((x i).contMDiff_inrFree _)).2 ⟨k, fun _ h => h.elim, ?_⟩⟩, Quotient.out_eq C⟩
        have e := congrArg _root_.Manifold.RigidSpinStructure.transport hk
        simp only [res, Option.elim, _root_.Manifold.RigidSpinStructure.transport_comap,
          _root_.Manifold.RigidSpinStructure.transport_gauge] at e
        rw [e, PathTransport.gauge_gauge]
        simp only [Int.units_mul_self]
        exact (PathTransport.gauge_one _).symm
      refine ha (ℓ a) (hproj a ▸ .refl _) ?_
      show ε a = (_root_.Manifold.RigidSpinStructure.comap _ _ (Quotient.out C).1).toFun _
      rw [hcomap, ← h a]
      conv_lhs => rw [← Quotient.out_eq C]
      rfl
    · rintro ⟨c, rfl⟩ a
      induction c using Quotient.inductionOn with
      | h Q =>
        obtain ⟨k, -, e⟩ := (_root_.Manifold.RigidSpinStructure.isPullback_iff
          ((x i).preserves_inrFree y.toLinkedBordism) ((x i).contMDiff_inrFree _)).1 Q.2.2
        show Q.1.toFun _ = y.spin.transport.toFun _
        rw [e, ← hcomap, PathTransport.gauge_toFun, mul_comm _ (k _), mul_inv_cancel_left]
        rfl
  let ind : ∀ i, ((x i).comp y.toLinkedBordism).TwistedClass → ℂ := fun i C =>
    (2⁻¹ : ℂ) ^ n * ∑ A ∈ Finset.univ.powerset, (∏ a ∈ A, -((ε a : ℤ) : ℂ)) *
      ∏ a ∈ A, -((((x i).comp y.toLinkedBordism).classSign (push i a) C : ℤ) : ℂ)
  have hterm : ∀ i C, (C ∈ range ((x i).toTwisted y) → ind i C = 1) ∧
      (C ∉ range ((x i).toTwisted y) → ind i C = 0) := by
    intro i C
    simp only [ind, ← Finset.prod_mul_distrib, neg_mul_neg, ← Finset.prod_one_add, ← hind i C]
    rw [show (2⁻¹ : ℂ) ^ n = ∏ _a : Fin n, (2⁻¹ : ℂ) by simp, ← Finset.prod_mul_distrib]
    refine ⟨fun h => Finset.prod_eq_one fun a _ => ?_, fun h => ?_⟩
    · rw [h a]
      rcases Int.units_eq_one_or (ε a) with e | e <;> rw [e] <;> norm_num
    · obtain ⟨a, ha⟩ := not_forall.1 h
      refine Finset.prod_eq_zero (Finset.mem_univ a) ?_
      rw [Int.units_ne_iff_eq_neg.1 ha]
      rcases Int.units_eq_one_or (ε a) with e | e <;> rw [e] <;> norm_num
  -- the tests
  have hrestrict : ∀ (m : ℕ) (f : Fin m → Fin n), Injective f →
      Skein.IsBandFamily (collarModel 2) (e ∘ f) := fun m f hf =>
    ⟨fun c => he.1 _, fun c => he.2.1 _, fun c => he.2.2.1 _,
      fun c c' s t s' t' ht ht' h => (he.2.2.2.1 _ _ s t s' t' ht ht' h).imp_left (hf ·),
      fun c => he.2.2.2.2 _⟩
  let sub : ∀ A : Finset (Fin n), Skein.IsBandFamily (collarModel 2)
      fun c p => ((e (A.orderEmbOfFin rfl c) p : y.linkFree) : y.bordism.carrier) := fun A =>
    (hrestrict _ _ (A.orderEmbOfFin rfl).injective).subtype_val
  have hdisj : ∀ A (i : Fin A.card → ℕ), Disjoint y.link.image (bandCopies (sub A) i).image :=
    fun A i => disjoint_left.2 fun z hz hz' => by
      obtain ⟨v, hv, rfl⟩ := hz'
      obtain ⟨j, u, rfl⟩ := mem_iUnion.1 hv
      exact (e _ (u, _)).2 hz
  let testAt : ∀ A : Finset (Fin n), (Fin A.card → ℕ) →
      LinkedBordism S.toExtendedSurface.toOther
        BordismB.ExtendedSpinSurface.empty.toExtendedSurface.toOther := fun A m =>
    { toWeightedBordism := y.toWeightedBordism
      link := y.link.union (bandCopies (sub A) m) (hdisj _ _)
      link_subset_interior := (FramedLink.image_union _ _ _).le.trans
        (union_subset y.link_subset_interior <| image_subset_interior fun j u =>
          (sub A).2.2.2.2 _ u _ (abs_copyHeight_lt _ _).le) }
  refine ⟨_, inferInstance, fun k => (2⁻¹ : ℂ) ^ n * (∏ a ∈ k.1, -((ε a : ℤ) : ℂ)) *
    ∏ c, P.coeff (k.2.1 c),
    fun k : Σ A : Finset (Fin n), ↥(Fintype.piFinset fun _ : Fin A.card => P.support) =>
      testAt k.1 k.2.1, fun i => ?_⟩
  set W := (x i).comp y.toLinkedBordism
  have : Finite ((x i).GluedClass y) := Finite.of_injective _ ((x i).injective_toTwisted)
  have := Fintype.ofFinite ((x i).GluedClass y)
  have := Fintype.ofFinite W.TwistedClass
  rw [finsum_eq_sum_of_fintype, Fintype.sum_of_injective _ (x i).injective_toTwisted _
    (fun C => ind i C * W.twistedValue hZ C)
    (fun C hC => by simp [(hterm i C).2 hC]) (fun c => by
      rw [(hterm i _).1 (mem_range_self c), one_mul]
      induction c using Quotient.inductionOn with
      | h Q => rfl)]
  simp only [ind, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm, Fintype.sum_sigma, Finset.powerset_univ]
  refine Finset.sum_congr rfl fun A _ => ?_
  -- the bands carried to the composite
  let g := (x i).inrFree y.toLinkedBordism
  have hg : ∀ {v : y.bordism.carrier}, (collarModel 2).IsInteriorPoint v →
      IsLocalDiffeomorphAt (collarModel 2) (collarModel 2) ∞
        ((x i).bordism.gluing y.bordism).inr v := fun hv => isLocalDiffeomorphAt_inr _ _ hv
  have hband : Skein.IsBandFamily (collarModel 2)
      fun c p => g (e (A.orderEmbOfFin rfl c) p) := by
    refine Skein.IsBandFamily.of_subtype_val ((sub A).comp_of_injOn
      ((x i).bordism.contMDiff_gluing_inr y.bordism)
      ((x i).bordism.gluing y.bordism).inr_injective.injOn (fun v hv => ?_) fun v hv => ?_)
    all_goals obtain ⟨c, s, u, hu, rfl⟩ := hv
    · exact ((hg ((sub A).2.2.2.2 c s u hu)).mfderivToContinuousLinearEquiv (by simp)).injective
    · exact ((hg ((sub A).2.2.2.2 c s u hu)).isInteriorPoint_iff (by simp)).1
        ((sub A).2.2.2.2 c s u hu)
  have hloop : ∀ c, IsBandLoop (Bordism.finrank_collarModel 2) (fun p => g (e (A.orderEmbOfFin rfl c) p))
      (push i (A.orderEmbOfFin rfl c)) := fun c u => by
    constructor
    · exact (congrArg (tangentMap (collarModel 2) (collarModel 2) g) (hℓ _ u).1).trans
        (tangentMap_comp_at _ (((x i).contMDiff_inrFree _).mdifferentiable one_ne_zero _)
          ((he.1 _).mdifferentiableAt (by simp))).symm
    · exact (congrArg (tangentMap (collarModel 2) (collarModel 2) g) (hℓ _ u).2).trans
        (tangentMap_comp_at _ (((x i).contMDiff_inrFree _).mdifferentiable one_ne_zero _)
          ((he.1 _).mdifferentiableAt (by simp))).symm
  have hsupp : ∀ m : Fin A.card → ℕ, ((x i).comp (testAt A m)).link.support =
        W.link.support ∪ ⋃ c, ⋃ j : Fin (m c), range (bandLongitude (collarModel 2)
          (Subtype.val ∘ fun p => g (e (A.orderEmbOfFin rfl c) p)) (copyHeight (m c) j)) := by
    intro m
    simp only [W, testAt, support_comp, FramedLink.support_union, support_bandCopies, image_union,
      image_iUnion, ← range_comp]
    refine (congrArg (_ ∪ ·) (congrArg (_ ∪ ·) (iUnion_congr fun c => iUnion_congr fun j =>
      congrArg range (funext fun u => ?_)))).trans (union_assoc _ _ _).symm
    exact tangentMap_bandLongitude
      (((x i).bordism.contMDiff_gluing_inr y.bordism).mdifferentiableAt (by simp))
      (((sub A).1 c).mdifferentiableAt (by simp))
  have key := (hF i).2 A.card _ _ hband hloop
    (fun m => ((x i).comp (testAt A m)).link)
    (fun m j u => ((x i).comp (testAt A m)).link_subset_interior
      (FramedLink.proj_band_mem_image _ j u))
    hsupp
  rw [finsum_eq_sum_of_fintype] at key
  calc _ = (2⁻¹ : ℂ) ^ n * (∏ a ∈ A, -((ε a : ℤ) : ℂ)) *
        (((2 : ℂ) ^ Nat.card (ConnectedComponents W.bordism.carrier))⁻¹ *
          ∑ C, (∏ c, -((W.classSign (push i (A.orderEmbOfFin rfl c)) C : ℤ) : ℂ)) *
            W.twistedValue hZ C) := by
        simp only [Finset.mul_sum]
        refine Finset.sum_congr rfl fun C _ => ?_
        have e' : ∀ f : Fin n → ℂ, ∏ c, f (A.orderEmbOfFin rfl c) = ∏ a ∈ A, f a := fun f => by
          conv_rhs => rw [← Finset.map_orderEmbOfFin_univ A rfl, Finset.prod_map]
          rfl
        rw [e' fun a => -((W.classSign (push i a) C : ℤ) : ℂ)]
        ring
    _ = _ := by
        rw [key, Finset.mul_sum, ← Finset.sum_coe_sort]
        refine Finset.sum_congr rfl fun m _ => ?_
        simp only [mul_assoc]
        rfl

/-- **Relations of the values of `θ` against all plain tests are relations of the normalised
sums over the spin variants against every spin test.** -/
theorem sum_variantValue_eq_zero_of_hasForwardFormula
    (θ : LinkedBordism BordismB.ExtendedSpinSurface.empty.toExtendedSurface.toOther
      BordismB.ExtendedSpinSurface.empty.toExtendedSurface.toOther → ℂ) (P : ℂ[X]) {ι : Type} [Fintype ι]
    (x : ι → LinkedBordism BordismB.ExtendedSpinSurface.empty.toExtendedSurface.toOther
      S.toExtendedSurface.toOther) (c : ι → ℂ)
    (hF : ∀ i, ((x i).comp y.toLinkedBordism).HasForwardFormula hZ θ P)
    (h : ∀ t, ∑ i, c i * θ ((x i).comp t) = 0) :
    ∑ i, c i * (((2 : ℂ) ^ Nat.card (x i).componentsOffEnd)⁻¹ *
      ∑ᶠ v, (x i).variantValue y hZ v) = 0 := by
  obtain ⟨κ, hκ, b, t, ht⟩ := exists_forwardTests x θ P hF
  exact sum_variantValue_eq_zero y hZ θ x c b t ht fun k => h _

end LinkedBordism

end Canon

end
