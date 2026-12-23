/-
The lower side of a manifold over a torus can be stretched over everything below the upper side.
-/
import Canon.Lemmas.BlobComplex.KirbySiebenmann.Engulfing.CompressibleCover
import Canon.Lemmas.BlobComplex.KirbySiebenmann.Engulfing.Covering
import Canon.Lemmas.BlobComplex.KirbySiebenmann.Engulfing.Halves
import Canon.Lemmas.BlobComplex.KirbySiebenmann.Engulfing.PeriodicLift
import Canon.Lemmas.SingularHomology.HurewiczSecond

/-!
# Stretching the lower side of a manifold over a torus

Let `W` be the cover of a manifold over a torus.  If it is simply connected without second homology,
then a periodic piecewise-linear homeomorphism stretches its lower flat part over everything that is
not in the upper flat part.

## Main results

* `KirbySiebenmann.IsFlatOutside.exists_homeo_quotient`: the homeomorphism of the compact quotient.
* `KirbySiebenmann.IsTorusManifold.exists_isStretching`: the stretching.
-/

open Metric Set Topology PLBlob

noncomputable section

namespace KirbySiebenmann

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {W : Set ((Fin 5 → ℝ) × V)}

/-- **Stretching in the quotient.**  Let the part of `W` over a cube be a covering of the compact
manifold `X`.  Some homeomorphism of `X` stretches the image of the lower flat part over everything
that is not in the image of the upper one. -/
theorem IsFlatOutside.exists_homeo_quotient (hW : IsFlatOutside W) [SimplyConnectedSpace W]
    (h2 : ∀ f : C(sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, W), f.Nullhomotopic)
    {X : Manifold 5} {q : boxPart 5 W → X} (hq : IsCoveringMap q) (hs : Function.Surjective q)
    (hinv : ∀ p p', q p = q p' → p.1.1 0 = p'.1.1 0 ∧ p.1.1 1 = p'.1.1 1 ∧ p.1.1 4 = p'.1.1 4)
    (hrim : ∀ p, q p ∈ X.rim ↔ IsFar 5 p.1.1) :
    ∃ h : X.Homeo X,
      (∀ p p', q p' = h (q p) → level p'.1.1 < p'.1.1 4 ∨ p.1.1 4 < -level p.1.1) ∧
      ∃ Z : Set X, IsCompact Z ∧ Disjoint Z X.rim ∧ ∀ x ∉ Z, h x = x := by
  have hqo : IsQuotientMap q := hq.isQuotientMap hs
  have hl (s : ℝ) : ∃ l : C(X, ℝ), ∀ p, l (q p) = s * p.1.1 4 - radius p.1 := by
    let g : C(boxPart 5 W, ℝ) := ⟨fun p => s * p.1.1 4 - radius p.1, by unfold radius; fun_prop⟩
    let q' : C(boxPart 5 W, X) := ⟨q, hq.continuous⟩
    have hg : Function.FactorsThrough g q' := fun p p' h => by
      obtain ⟨h0, h1, h4⟩ := hinv p p' h
      simp only [g, ContinuousMap.coe_mk, radius, h0, h1, h4]
    exact ⟨IsQuotientMap.lift (f := q') hqo g hg,
      DFunLike.congr_fun (IsQuotientMap.lift_comp (f := q') hqo g hg)⟩
  choose l hl using hl
  let U (s : ℝ) : Set X := {x | l s x < -4}
  let D (s : ℝ) : Set X := {x | l s x ≤ -(9 / 2)}
  have hU (s : ℝ) : IsOpen (U s) := isOpen_lt (l s).continuous continuous_const
  have hD (s : ℝ) : IsClosed (D s) := isClosed_le (l s).continuous continuous_const
  have hDU (s : ℝ) : D s ⊆ U s := fun x (hx : l s x ≤ -(9 / 2)) =>
    (hx.trans_lt (by norm_num) : l s x < -4)
  have hint (s : ℝ) {x : X} (hx : l s x < -(9 / 2)) : x ∈ interior (D s) :=
    mem_interior.2 ⟨{x | l s x < -(9 / 2)}, fun y (hy : l s y < _) => hy.le,
      isOpen_lt (l s).continuous continuous_const, hx⟩
  have hcomp {s : ℝ} (h1 : |s| = 1) : IsCompressible (D s ∪ X.rim)ᶜ (U s) := by
    let O : Set X := (D s ∪ X.rim)ᶜ
    have hO (p : boxPart 5 W) : q p ∈ O ↔ p.1 ∈ halfPart s W := by
      change ¬ (l s (q p) ≤ _ ∨ q p ∈ X.rim) ↔ _ ∧ _
      rw [hrim, hl, not_or, not_le, and_comm, and_iff_right p.2.1]
      exact and_congr_right' ⟨fun h => by linarith, fun h => by linarith⟩
    have hbox {p : (Fin 5 → ℝ) × V} (hp : p ∈ halfPart s W) : p ∈ boxPart 5 W := by
      obtain ⟨hp, h, -⟩ := hp
      simp only [IsFar, not_or, not_le] at h
      exact ⟨hp, h.1.le, h.2.1.le, h.2.2.le⟩
    let e : q ⁻¹' O ≃ₜ halfPart s W :=
      { toFun z := ⟨z.1.1, (hO z.1).1 z.2⟩
        invFun p := ⟨⟨p.1, hbox p.2⟩, (hO _).2 p.2⟩
        left_inv _ := rfl
        right_inv _ := rfl
        continuous_toFun := by fun_prop
        continuous_invFun := by fun_prop }
    let r : q ⁻¹' O → O := O.restrictPreimage q
    have hr (z : q ⁻¹' O) : (r z).1 ∈ U s ↔ z.1.1 ∈ slab s W := by
      change l s (q z.1) < -4 ↔ _ ∧ _
      rw [hl, and_iff_right ((hO z.1).1 z.2)]
      exact ⟨fun h => by linarith, fun h => by linarith⟩
    let e' : {z | (r z).1 ∈ U s} ≃ₜ slab s W :=
      { toFun z := ⟨z.1.1.1, (hr z.1).1 z.2⟩
        invFun p := ⟨⟨⟨p.1, hbox p.2.1⟩, (hO _).2 p.2.1⟩, (hr _).2 p.2⟩
        left_inv _ := rfl
        right_inv _ := rfl
        continuous_toFun := by fun_prop
        continuous_invFun := by fun_prop }
    obtain ⟨a⟩ := hW.nonempty_homotopyEquiv_halfPart h1
    have := a.symm.simplyConnectedSpace
    have := e.toHomotopyEquiv.simplyConnectedSpace
    have := hW.contractibleSpace_slab h1
    have := e'.toHomotopyEquiv.simplyConnectedSpace
    exact isCompressible_of_isCoveringMap (q := r) (hq.restrictPreimage O) (hs.restrictPreimage O)
      fun f => (nullhomotopic_of_homotopyEquiv a h2
        ((e : C(q ⁻¹' O, halfPart s W)).comp f)).comp_right (e.symm : C(halfPart s W, q ⁻¹' O))
  have hcov : X.rim ⊆ interior (D 1) ∪ interior (D (-1)) := by
    intro x hx
    obtain ⟨p, rfl⟩ := hs x
    have h0 : 0 ≤ radius p.1 := (abs_nonneg _).trans (le_max_left _ _)
    have h1 : 5 ≤ radius p.1 ∨ 5 ≤ p.1.1 4 ∨ p.1.1 4 ≤ -5 := by
      rcases (hrim p).1 hx with h | h | h
      · exact .inl (h.trans (le_max_left _ _))
      · exact .inl (h.trans (le_max_right _ _))
      · exact .inr ((le_abs.1 h).imp_right fun h => by linarith)
    have h2 : l 1 (q p) < -(9 / 2) ∨ l (-1) (q p) < -(9 / 2) := by
      rw [hl, hl]
      by_contra! h
      rcases h1 with h1 | h1 | h1 <;> linarith [h.1, h.2]
    exact h2.imp (hint 1) (hint (-1))
  obtain ⟨h, hh, hZ⟩ := exists_homeo_covering (hU 1) (hU (-1)) (hD 1) (hD (-1)) (hDU 1) (hDU (-1))
    hcov (hcomp (by simp)) (hcomp (by simp))
  have hlevel (s : ℝ) (hs : |s| = 1) {p : boxPart 5 W} (hp : q p ∈ U s) :
      s * p.1.1 4 < -level p.1.1 := by
    have h5 : max |p.1.1 0| |p.1.1 1| ≤ 5 := max_le p.2.2.1 p.2.2.2.1
    have h1 : s * p.1.1 4 - max |p.1.1 0| |p.1.1 1| < -4 := (hl s p).symm.trans_lt hp
    rw [lt_neg]
    refine max_lt (by linarith) (min_lt_iff.2 ?_)
    by_contra! h'
    linarith [h'.1, h'.2]
  refine ⟨h, fun p p' hp => ?_, hZ⟩
  rcases hh (q p) with h1 | h1
  · have := hlevel (-1) (by simp) (hp ▸ h1)
    exact .inl (by linarith)
  · exact .inr (by simpa using hlevel 1 (by simp) h1)

/-- **Stretching.**  If `W` is simply connected without second homology, then its lower flat part
can be stretched over everything below the upper one. -/
theorem IsTorusManifold.exists_isStretching {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {W : Set ((Fin 5 → ℝ) × V)} (hW : IsTorusManifold W)
    [SimplyConnectedSpace W] (h2 : HasTrivialSecondHomology W) :
    ∃ (φ : PLHomeo W W) (R : ℝ), IsStretching φ R := by
  have hR : (1 : ℝ) < 5 := by norm_num
  obtain ⟨X, e, he⟩ := hW.exists_quotient hR
  have hw : IsWrapping (toQuotient V) (translations V) := (isWrapping_wrap _).prodMap_id V
  let q (p : boxPart 5 W) : X := e (imageFactorization (toQuotient V) _ p)
  have hs : Function.Surjective q := (EquivLike.surjective e).comp imageFactorization_surjective
  have hc : IsCoveringMap q :=
    (hw.isCoveringMap hW.isCocompact_boxPart).homeomorph_comp e.toHomeomorph
  have hinv (p p') (h : q p = q p') :
      p.1.1 0 = p'.1.1 0 ∧ p.1.1 1 = p'.1.1 1 ∧ p.1.1 4 = p'.1.1 4 := by
    obtain ⟨m, n, h⟩ := mem_translations_iff.1 ((hw.eq_iff p.1 p'.1).1
      (congrArg Subtype.val (EquivLike.injective e h)))
    rw [sub_eq_iff_eq_add'] at h
    simp [h]
  obtain ⟨h, hh, Z, hZ, hZX, hhZ⟩ := hW.exists_homeo_quotient
    (ContinuousMap.nullhomotopic_of_homology_two ULift.moduleEquiv h2) hc hs hinv he
  obtain ⟨φ, hadd, hfar, hφ⟩ := hW.exists_periodicLift hR e he h hZ hZX hhZ
  refine ⟨φ, 5, hadd, hfar, fun p => ?_⟩
  by_cases hp : p.1 ∈ boxPart 5 W
  · obtain ⟨hp', h'⟩ := hφ ⟨p, hp⟩
    exact hh ⟨p, hp⟩ ⟨_, hp'⟩ h'
  · have h1 : 5 < |p.1.1 0| ∨ 5 < |p.1.1 1| ∨ 5 < |p.1.1 4| := by
      by_contra! h
      exact hp ⟨p.2, h⟩
    rw [hfar p (h1.imp le_of_lt (.imp le_of_lt le_of_lt))]
    have h2 : level p.1.1 ≤ 2 := max_le (by norm_num) (min_le_left _ _)
    rcases lt_or_ge 5 (max |p.1.1 0| |p.1.1 1|) with h3 | h3
    · have h4 : level p.1.1 = -1 := max_eq_left ((min_le_right _ _).trans (by linarith))
      rw [h4]
      exact (lt_or_ge (-1) (p.1.1 4)).imp_right fun h => by linarith
    · have h4 := (h1.resolve_left ((le_max_left _ _).trans h3).not_gt).resolve_left
        ((le_max_right _ _).trans h3).not_gt
      exact (lt_abs.1 h4).imp (fun h => by linarith) fun h => by linarith

end KirbySiebenmann

end
