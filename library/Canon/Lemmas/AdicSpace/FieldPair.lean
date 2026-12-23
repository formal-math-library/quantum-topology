import Canon.AlgebraicGeometry.Adic.AdicSpace
import Canon.AlgebraicGeometry.Adic.AdicSpace.StalkValuation.Milestone
import Canon.Lemmas.AdicSpace.GlobalSections
import Canon.Lemmas.AdicSpace.SpaNonarchimedeanField

/-!
# Every Huber pair on a nonarchimedean field is sheafy

Let `K` be a complete nonarchimedean field and `(K, K⁺)` a Huber pair on it. The norm point of
`Spa(K, K⁺)` lies in every nonempty open subset, so the structure presheaf has the value `K` on
every nonempty open subset and `0` on the empty one, and it is a sheaf.

* `Spa.FieldPair.normPoint_mem`: the norm is the generic point.
* `Spa.FieldPair.bijective_toStructureSections`: `K → 𝒪_X(W)` is bijective for open `W ≠ ∅`.
* `Spa.FieldPair.isSheafy`: `(K, K⁺)` is sheafy.
-/

noncomputable section

open CategoryTheory Opposite TopologicalSpace

universe u

namespace Spa.FieldPair

variable {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K]

/-- A nonempty rational subset contains the norm point. -/
theorem normPoint_mem_rationalOpen (P : HuberPair K) {T : Finset K} {s : K} {x : Spa P}
    (hx : x ∈ rationalOpen P T s) : normPoint P ∈ rationalOpen P T s := by
  have hs0 : s ≠ 0 := by
    rintro rfl
    exact hx.2 (@ValuativeRel.vle_refl K _ x.1 0)
  refine ⟨fun t ht => (normRel_vle t s).2 (not_lt.1 fun h =>
    not_vle_of_norm_lt x h (hx.1 t ht)), fun h => ?_⟩
  have h1 := (normRel_vle s 0).1 h
  rw [norm_zero] at h1
  exact hs0 (norm_eq_zero.1 (le_antisymm h1 (norm_nonneg s)))

/-- The norm point lies in every nonempty open subset of `Spa(K, K⁺)`. -/
theorem normPoint_mem (P : HuberPair K) {W : Set (Spa P)} (hW : IsOpen W) {x : Spa P}
    (hx : x ∈ W) : normPoint P ∈ W := by
  obtain ⟨p, hxp, hp⟩ := StalkValuation.H_basis_holds P W hW x hx
  exact hp (normPoint_mem_rationalOpen P hxp)

/-- `K⟨T/s⟩ = 0` when `U(T/s)` is empty. -/
theorem subsingleton_completedRing (P : HuberPair K) (p : RationalPresentation K)
    (h : normPoint P ∉ rationalOpen P p.T p.s) : Subsingleton p.CompletedRing := by
  have he : rationalOpen P p.T p.s ⊆ ∅ := fun x hx => (h (normPoint_mem_rationalOpen P hx)).elim
  have h0 := congrArg (fun f => f.1 ⟨p, he⟩)
    (NonarchimedeanField.zero_eq_one_structureSections_empty P)
  exact subsingleton_of_zero_eq_one h0

/-- There are no sections but `0` over a set without the norm point. -/
theorem subsingleton_structureSections (P : HuberPair K) {W : Set (Spa P)}
    (h : normPoint P ∉ W) : Subsingleton (structureSections P W) :=
  ⟨fun _ _ => Subtype.ext (funext fun p =>
    @Subsingleton.elim _ (subsingleton_completedRing P p.1 fun hp => h (p.2 hp)) _ _)⟩

variable [CompleteSpace K]

/-- `K → K⟨T/s⟩` is an isomorphism of topological rings when the norm point lies in `U(T/s)`. -/
theorem exists_ringEquiv (P : HuberPair K) (p : RationalPresentation K)
    (h : normPoint P ∈ rationalOpen P p.T p.s) :
    ∃ e : K ≃+* p.CompletedRing,
      Continuous e ∧ Continuous e.symm ∧ ∀ a, e a = p.toCompletedRing a := by
  have hs : p.s ≠ 0 := by
    intro h0
    exact h.2 ((normRel_vle p.s 0).2 (by rw [h0]))
  exact exists_ringEquiv_rationalCompletion p.T (IsUnit.of_mul_eq_one _ (mul_inv_cancel₀ hs))
    (rationalLocalizationTopology_eq_unitRingTopology
      (fun _ hU => P.isHuberRing.exists_addSubgroup_subset hU) p.T (mul_inv_cancel₀ hs)
      fun t ht => by
        change t * p.s⁻¹ ∈ powerBounded K
        rw [_root_.NonarchimedeanField.mem_powerBounded_iff, norm_mul, norm_inv,
          ← div_eq_mul_inv, div_le_one (norm_pos_iff.2 hs)]
        exact (normRel_vle t p.s).1 (h.1 t ht))

/-- The components of a section at two rational subsets with the norm point come from the same
element of `K`. -/
theorem component_eq (P : HuberPair K) {W : Set (Spa P)} (f : structureSections P W)
    (p q : {p : RationalPresentation K // rationalOpen P p.T p.s ⊆ W})
    (hp : normPoint P ∈ rationalOpen P p.1.T p.1.s)
    (hq : normPoint P ∈ rationalOpen P q.1.T q.1.s) {a : K}
    (ha : f.1 p = p.1.toCompletedRing a) : f.1 q = q.1.toCompletedRing a := by
  classical
  let r := StalkValuation.meet p.1 q.1 (StalkValuation.H_meet_isOpen_holds P p.1 q.1)
  have hr : rationalOpen P r.T r.s =
      rationalOpen P p.1.T p.1.s ∩ rationalOpen P q.1.T q.1.s :=
    StalkValuation.rationalOpen_meet P _ _ _
  have hrW : rationalOpen P r.T r.s ⊆ W := (hr.le.trans Set.inter_subset_left).trans p.2
  have hrη : normPoint P ∈ rationalOpen P r.T r.s := hr.ge ⟨hp, hq⟩
  obtain ⟨ep, -, hep, hpc⟩ := exists_ringEquiv P p.1 hp
  obtain ⟨eq, -, heq, hqc⟩ := exists_ringEquiv P q.1 hq
  obtain ⟨er, her, -, hrc⟩ := exists_ringEquiv P r hrη
  have h1 := f.2 p ⟨r, hrW⟩ (hr.le.trans Set.inter_subset_left)
    (er.toRingHom.comp ep.symm.toRingHom) (her.comp hep)
    (RingHom.ext fun b => by simp [← hpc, ← hrc])
  have h2 := f.2 q ⟨r, hrW⟩ (hr.le.trans Set.inter_subset_right)
    (er.toRingHom.comp eq.symm.toRingHom) (her.comp heq)
    (RingHom.ext fun b => by simp [← hqc, ← hrc])
  have h3 : eq.symm (f.1 q) = ep.symm (f.1 p) := er.injective (h2.trans h1.symm)
  rw [ha, ← hpc, ep.symm_apply_apply] at h3
  rw [← hqc, ← h3, eq.apply_symm_apply]

/-- A continuous left inverse of `K → 𝒪_X(W)` that is also a right inverse, for an open set `W`
containing the norm point. -/
theorem exists_inverse (P : HuberPair K) {W : Set (Spa P)} (hW : IsOpen W)
    (h : normPoint P ∈ W) :
    ∃ g : structureSections P W →+* K, Continuous g ∧
      (∀ a, g (toStructureSections P W a) = a) ∧
      ∀ f, toStructureSections P W (g f) = f := by
  obtain ⟨p, hp, hpW⟩ := StalkValuation.H_basis_holds P W hW _ h
  obtain ⟨e, -, he, hc⟩ := exists_ringEquiv P p hp
  refine ⟨e.symm.toRingHom.comp ((Pi.evalRingHom (fun q : {q : RationalPresentation K //
      rationalOpen P q.T q.s ⊆ W} => q.1.CompletedRing) ⟨p, hpW⟩).comp
        (structureSections P W).subtype),
    he.comp ((continuous_apply (⟨p, hpW⟩ : {q : RationalPresentation K //
      rationalOpen P q.T q.s ⊆ W})).comp continuous_subtype_val),
    fun a => (congrArg e.symm (hc a).symm).trans (e.symm_apply_apply a),
    fun f => Subtype.ext (funext fun q => ?_)⟩
  by_cases hq : normPoint P ∈ rationalOpen P q.1.T q.1.s
  · refine (component_eq P f ⟨p, hpW⟩ q hp hq ?_).symm
    exact ((hc _).symm.trans (e.apply_symm_apply (f.1 ⟨p, hpW⟩))).symm
  · exact @Subsingleton.elim _ (subsingleton_completedRing P q.1 hq) _ _

/-- `K → 𝒪_X(W)` is bijective for an open set `W` that contains the norm point. -/
theorem bijective_toStructureSections (P : HuberPair K) {W : Set (Spa P)} (hW : IsOpen W)
    (h : normPoint P ∈ W) : Function.Bijective (toStructureSections P W) := by
  obtain ⟨g, -, hl, hr⟩ := exists_inverse P hW h
  exact ⟨Function.LeftInverse.injective hl, Function.RightInverse.surjective hr⟩

/-- Every Huber pair on a complete nonarchimedean field is sheafy. -/
theorem isSheafy (P : HuberPair K) : P.IsSheafy := by
  intro c
  refine (isSheaf_iff_isSheaf_of_type _ _).1
    ((TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing_types _).2 ?_)
  intro ι U s hs
  let s' : ∀ i, {f : c →+* structureSections P (U i : Set (Spa P)) // Continuous f} := s
  let V : Opens (Spa P) := ⨆ i, U i
  by_cases hV : normPoint P ∈ V
  · obtain ⟨i₀, hi₀⟩ := Opens.mem_iSup.1 hV
    obtain ⟨g₀, hg₀, -, hg₀r⟩ := exists_inverse P (U i₀).isOpen hi₀
    let φ : c →+* K := g₀.comp (s' i₀).1
    have hφ : Continuous φ := hg₀.comp (s' i₀).2
    have key : ∀ i x, (s' i).1 x = toStructureSections P (U i : Set (Spa P)) (φ x) := by
      intro i x
      by_cases hi : normPoint P ∈ U i
      · obtain ⟨gi, -, -, hgir⟩ := exists_inverse P (U i).isOpen hi
        have hmem : normPoint P ∈ (U i ⊓ U i₀ : Opens (Spa P)) := ⟨hi, hi₀⟩
        have h1 := congrArg (fun h : {f : c →+* structureSections P
            ((U i ⊓ U i₀ : Opens (Spa P)) : Set (Spa P)) // Continuous f} => h.1 x) (hs i i₀)
        have h2 : toStructureSections P ((U i ⊓ U i₀ : Opens (Spa P)) : Set (Spa P))
            (gi ((s' i).1 x)) = toStructureSections P _ (φ x) := by
          change structureSections.restrict P (W' := (U i ⊓ U i₀ : Opens (Spa P)))
              inf_le_left (toStructureSections P (U i : Set (Spa P)) (gi ((s' i).1 x))) =
            structureSections.restrict P (W' := (U i ⊓ U i₀ : Opens (Spa P)))
              inf_le_right (toStructureSections P (U i₀ : Set (Spa P)) (g₀ ((s' i₀).1 x)))
          rw [hgir, hg₀r]
          exact h1
        rw [← (bijective_toStructureSections P (U i ⊓ U i₀).isOpen hmem).1 h2, hgir]
      · exact @Subsingleton.elim _ (subsingleton_structureSections P hi) _ _
    refine ⟨(⟨(toStructureSections P (V : Set (Spa P))).comp φ,
      (continuous_toStructureSections P _).comp hφ⟩ :
        {f : c →+* structureSections P (V : Set (Spa P)) // Continuous f}),
      fun i => Subtype.ext (RingHom.ext fun x => (key i x).symm), fun g hg => ?_⟩
    refine Subtype.ext (RingHom.ext fun x => ?_)
    obtain ⟨gV, -, -, hgVr⟩ := exists_inverse P V.isOpen hV
    have h1 : structureSections.restrict P (W' := (U i₀ : Set (Spa P))) (le_iSup U i₀)
        (g.1 x) = (s' i₀).1 x :=
      congrArg (fun h : {f : c →+* structureSections P (U i₀ : Set (Spa P)) // Continuous f} =>
        h.1 x) (hg i₀)
    rw [← hgVr (g.1 x), key i₀ x] at h1
    change g.1 x = toStructureSections P (V : Set (Spa P)) (φ x)
    rw [← (bijective_toStructureSections P (U i₀).isOpen hi₀).1 h1]
    exact (hgVr _).symm
  · have hsub : Subsingleton (structureSections P (V : Set (Spa P))) :=
      subsingleton_structureSections P hV
    refine ⟨(⟨⟨⟨⟨fun _ => 0, Subsingleton.elim _ _⟩, fun _ _ => Subsingleton.elim _ _⟩,
      Subsingleton.elim _ _, fun _ _ => Subsingleton.elim _ _⟩, continuous_const⟩ :
        {f : c →+* structureSections P (V : Set (Spa P)) // Continuous f}), fun i => ?_,
      fun g _ => Subtype.ext (RingHom.ext fun x => @Subsingleton.elim _ hsub _ _)⟩
    have hi : normPoint P ∉ U i := fun h => hV (le_iSup U i h)
    exact Subtype.ext (RingHom.ext fun x =>
      @Subsingleton.elim _ (subsingleton_structureSections P hi) _ _)

end Spa.FieldPair
