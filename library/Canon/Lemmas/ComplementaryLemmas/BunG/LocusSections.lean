import Canon.AlgebraicGeometry.Adic.AdicSpace
import Canon.AlgebraicGeometry.FarguesFontaine.CoverFunctions
import Canon.Lemmas.ComplementaryLemmas.BunG.LocusUnit

/-!
# Functions on the locus `πt ≠ 0` of an adic spectrum

Let `(A, A⁺)` be a Huber pair and `π`, `t` elements of `A` such that `A` carries the `(π, t)`-adic
topology. The ring `CoverFunctions π t`, the completion of `A[1/π, 1/t]` for the uniform convergence
on the subspaces `Y_n = {|π|ⁿ⁺¹ ≤ |πt|, |t|ⁿ⁺¹ ≤ |πt|}`, is the ring of sections of the structure
presheaf of `Spa(A, A⁺)` on the locus `πt ≠ 0`.

* `presentation`: the presentation of the rational subset `Y_n`.
* `exists_restrict`: a rational subset where `πt` has no zero lies in some `Y_n`, and functions on
  `Y_n` restrict to it.
* `equivSections`, `equivSections_of`, `isHomeomorph_equivSections`: the isomorphism.
-/

noncomputable section

open TopologicalSpace Topology Spa StalkValuation

universe u

namespace ComplementaryLemmas.CoverSections

variable {A : Type u} [CommRing A] [TopologicalSpace A]

section Presentation

variable [IsTopologicalRing A] {π t : A} (hA : IsAdic (Ideal.span {π, t}))

open scoped Classical in
/-- The presentation of the rational subset `Y_n`. -/
def presentation (n : ℕ) : RationalPresentation A where
  T := {π ^ (n + 1), t ^ (n + 1)}
  s := π * t
  isOpen_span := by
    let J := Ideal.span (({π ^ (n + 1), t ^ (n + 1)} : Finset A) : Set A)
    have hJ : ∀ a ∈ ({π, t} : Set A), a ^ (n + 1) ∈ J := by
      rintro _ (rfl | rfl) <;> exact Ideal.subset_span (by simp)
    obtain ⟨M, hM⟩ : ∃ M, Ideal.span {π, t} ^ M ≤ J :=
      Ideal.exists_pow_le_of_le_radical_of_fg (Ideal.span_le.2 fun a ha => ⟨n + 1, hJ a ha⟩)
        (Submodule.fg_span (Set.toFinite _))
    exact J.toAddSubgroup.isOpen_of_mem_nhds (g := 0)
      (Filter.mem_of_superset (((isAdic_iff.1 hA).1 M).mem_nhds (zero_mem _)) hM)

theorem eq_or_eq_of_mem {n : ℕ} {a : A} (ha : a ∈ (presentation hA n).T) :
    a = π ^ (n + 1) ∨ a = t ^ (n + 1) := by
  classical
  simpa [presentation] using ha

/-- The ring `A[1/π, 1/t]` as the ring underlying the functions on `Y_n`. -/
def toAway (n : ℕ) : CoverFractions π t →+* (presentation hA n).AwayRing :=
  RingHom.id (Localization.Away (π * t))

theorem frac_presentation (n : ℕ) (a : A) : frac (presentation hA n) a =
    toAway hA n (algebraMap _ _ a * CoverFractions.inv π t) := by
  have h₁ : frac (presentation hA n) a * algebraMap A (presentation hA n).AwayRing (π * t) =
      algebraMap A (presentation hA n).AwayRing a :=
    IsLocalization.mk'_spec (Localization.Away (π * t)) a
      (⟨π * t, Submonoid.mem_powers (π * t)⟩ : Submonoid.powers (π * t))
  have h₂ : toAway hA n (algebraMap A (CoverFractions π t) π * algebraMap _ _ t *
      CoverFractions.inv π t) = 1 := by rw [CoverFractions.mul_inv, map_one]
  have h₃ : ∀ b, toAway hA n (algebraMap A (CoverFractions π t) b) =
      algebraMap A (presentation hA n).AwayRing b := fun b => rfl
  rw [map_mul, map_mul, h₃, h₃] at h₂
  rw [map_mul] at h₁
  rw [map_mul, h₃]
  linear_combination toAway hA n (CoverFractions.inv π t) * h₁ - frac (presentation hA n) a * h₂

/-- The functions that are bounded by `|π|ᵐ` on `Y_n` form a neighbourhood of zero for the topology
of uniform convergence on `Y_n`. -/
theorem exists_nhds_subset (P : HuberPair A) (i : ℕ × ℕ) :
    ∃ U ∈ 𝓝 (0 : (presentation hA i.2).AwayRing),
      ∀ x, toAway hA i.2 x ∈ U → x ∈ CoverFractions.nhd π t i := by
  let q := presentation hA i.2
  have hle : q.plusAdjoin P ≤
      ((CoverFractions.bounded π t i.2).toSubring.map (toAway hA i.2) : Subring q.AwayRing) := by
    refine Subring.closure_le.2 ?_
    rintro _ (⟨a, -, rfl⟩ | ⟨a, ha, rfl⟩)
    · exact ⟨algebraMap _ _ a, Subalgebra.algebraMap_mem _ a, rfl⟩
    · refine ⟨_, ?_, (frac_presentation hA i.2 a).symm⟩
      obtain rfl | rfl := eq_or_eq_of_mem hA ha <;> rw [map_pow]
      · exact CoverFractions.pow_mul_inv_mem _
      · exact CoverFractions.pow_mul_inv_mem' _
  let w : CoverFractions π t := algebraMap _ _ t * CoverFractions.inv π t
  have hw : algebraMap _ _ π * w = 1 := by rw [← mul_assoc, CoverFractions.mul_inv]
  refine ⟨{x | toAway hA i.2 w ^ i.1 * x ∈ q.plusAdjoin P},
    ((q.isOpen_plusAdjoin P).preimage (continuous_const_mul _)).mem_nhds (by
      change _ * (0 : q.AwayRing) ∈ q.plusAdjoin P
      rw [mul_zero]
      exact zero_mem _), fun x hx => ?_⟩
  obtain ⟨y, hy, hyx⟩ := hle hx
  have hyx' : y = w ^ i.1 * x := hyx.trans (by rw [← map_pow, ← map_mul]; rfl)
  refine CoverFractions.mem_nhd.2 ⟨y, hy, ?_⟩
  rw [hyx', ← mul_assoc, ← mul_pow, hw, one_pow, one_mul]

end Presentation

section Lift

variable (P : HuberPair A) {π t : A} (hA : IsAdic (Ideal.span {π, t})) (q : RationalPresentation A)
  (hq : ∀ x ∈ rationalOpen P q.T q.s, ¬ x.1.vle (π * t) 0)

/-- The restriction of the elements of `A[1/π, 1/t]` to a rational subset where `πt` has no zero. -/
def lift : CoverFractions π t →+* q.CompletedRing :=
  IsLocalization.Away.lift (π * t) (isUnit_toCompletedRing P q hA hq)

@[simp] theorem lift_algebraMap (a : A) :
    lift P hA q hq (algebraMap _ _ a) = q.toCompletedRing a :=
  IsLocalization.Away.lift_eq _ _ a

theorem comp_lift {q q' : RationalPresentation A}
    (hq : ∀ x ∈ rationalOpen P q.T q.s, ¬ x.1.vle (π * t) 0)
    (hq' : ∀ x ∈ rationalOpen P q'.T q'.s, ¬ x.1.vle (π * t) 0)
    {φ : q.CompletedRing →+* q'.CompletedRing}
    (hφ : φ.comp q.toCompletedRing = q'.toCompletedRing) :
    φ.comp (lift P hA q hq) = lift P hA q' hq' :=
  IsLocalization.ringHom_ext (.powers (π * t)) (RingHom.ext fun a => by
    simp only [RingHom.comp_apply, lift_algebraMap]
    exact RingHom.congr_fun hφ a)

theorem lift_presentation [IsTopologicalRing A] (n : ℕ)
    (hq : ∀ x ∈ rationalOpen P (presentation hA n).T (presentation hA n).s, ¬ x.1.vle (π * t) 0)
    (x : CoverFractions π t) : lift P hA (presentation hA n) hq x = (toAway hA n x :) :=
  RingHom.congr_fun (g := UniformSpace.Completion.coeRingHom.comp (toAway hA n))
    (IsLocalization.ringHom_ext (.powers (π * t)) (RingHom.ext fun a =>
      lift_algebraMap P hA _ hq a)) x

/-- For large `n` a rational subset where `πt` has no zero lies in `Y_n`, and the restriction of
functions is continuous for the uniform convergence on `Y_n`. -/
theorem exists_subset_presentation [IsTopologicalRing A] : ∃ N, ∀ n ≥ N,
    rationalOpen P q.T q.s ⊆ rationalOpen P (presentation hA n).T (presentation hA n).s ∧
      ∀ U ∈ 𝓝 (0 : q.CompletedRing), ∃ m, ∀ x ∈ CoverFractions.nhd π t (m, n),
        lift P hA q hq x ∈ U := by
  obtain ⟨v, hv, N, hN⟩ := exists_mul_mem P q hA hq
  have hinv : lift P hA q hq (CoverFractions.inv π t) = v := by
    have h₁ := congrArg (lift P hA q hq) (CoverFractions.mul_inv (π := π) (t := t))
    rw [map_mul, map_mul, lift_algebraMap, lift_algebraMap, map_one, ← map_mul] at h₁
    linear_combination v * h₁ - lift P hA q hq (CoverFractions.inv π t) * hv
  refine ⟨N, fun n hn => ⟨fun x hx => ?_, fun U hU => ?_⟩⟩
  · have hs := H_isUnit_s_holds x q hx
    have hψ := H_psi_continuous_holds x q hx hs
    have hψa : ∀ a, psiHat x q hs hψ (q.toCompletedRing a) = toK x a := fun a =>
      (UniformSpace.Completion.extensionHom_coe _ _ _).trans
        (RingHom.congr_fun (psi_comp_algebraMap x q hs) a)
    have key : ∀ a : A, q.toCompletedRing a * v ∈ adjoinPlus P q → x.1.vle a (π * t) := by
      intro a ha
      have h₁ : q.toCompletedRing a = q.toCompletedRing a * v * q.toCompletedRing (π * t) := by
        linear_combination - q.toCompletedRing a * hv
      rw [← vK_toK_le_iff, ← hψa, ← hψa, h₁, map_mul, map_mul]
      exact mul_le_of_le_one_left zero_le
        (q.vK_psiHat_le_one P hx hs hψ (adjoinPlus_le_plusSubring P q ha))
    refine ⟨fun a ha => key a ?_, hq x hx⟩
    obtain rfl | rfl := eq_or_eq_of_mem hA ha <;> rw [map_pow]
    · exact (hN _ (hn.trans (Nat.le_succ n))).1
    · exact (hN _ (hn.trans (Nat.le_succ n))).2
  · obtain ⟨m, hm⟩ := exists_pow_mul_subset P hA q hU
    have hb : ∀ y ∈ CoverFractions.bounded π t n, lift P hA q hq y ∈ adjoin q := by
      intro y hy
      induction hy using Algebra.adjoin_induction with
      | algebraMap r =>
        rw [lift_algebraMap]
        exact subset_closure ⟨_, Subring.subset_closure (Or.inl ⟨r, rfl⟩), rfl⟩
      | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
      | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy
      | mem x hx =>
        refine adjoinPlus_le P q ?_
        obtain rfl | rfl := hx <;> rw [map_mul, map_pow, lift_algebraMap, hinv]
        · exact (hN _ (hn.trans (Nat.le_succ n))).1
        · exact (hN _ (hn.trans (Nat.le_succ n))).2
    refine ⟨m, fun x hx => ?_⟩
    obtain ⟨y, hy, rfl⟩ := CoverFractions.mem_nhd.1 hx
    rw [map_mul, map_pow, lift_algebraMap, ← map_pow]
    exact hm _ (Ideal.pow_mem_pow (Ideal.subset_span (Set.mem_insert _ _)) m) _ (hb y hy)

theorem continuous_lift : Continuous (lift P hA q hq) := by
  have := P.isHuberRing.toIsTopologicalRing
  refine continuous_of_continuousAt_zero (lift P hA q hq).toAddMonoidHom ?_
  rw [ContinuousAt, map_zero]
  obtain ⟨N, hN⟩ := exists_subset_presentation P hA q hq
  intro U hU
  obtain ⟨m, hm⟩ := (hN N le_rfl).2 U hU
  exact (CoverFractions.ringSubgroupsBasis π t).hasBasis_nhds_zero.mem_iff.2 ⟨(m, N), trivial, hm⟩

include hq in
/-- For large `n` a rational subset where `πt` has no zero lies in `Y_n`, and the functions on `Y_n`
restrict to it. -/
theorem exists_restrict [IsTopologicalRing A] : ∃ N, ∀ n ≥ N,
    rationalOpen P q.T q.s ⊆ rationalOpen P (presentation hA n).T (presentation hA n).s ∧
      ∃ φ : (presentation hA n).CompletedRing →+* q.CompletedRing, Continuous φ ∧
        φ.comp (presentation hA n).toCompletedRing = q.toCompletedRing := by
  obtain ⟨N, hN⟩ := exists_subset_presentation P hA q hq
  refine ⟨N, fun n hn => ⟨(hN n hn).1, ?_⟩⟩
  let L : (presentation hA n).AwayRing →+* q.CompletedRing :=
    (lift P hA q hq).comp (RingHom.id (Localization.Away (π * t)))
  have hL : Continuous L := by
    refine continuous_of_continuousAt_zero L.toAddMonoidHom ?_
    rw [ContinuousAt, map_zero]
    intro U hU
    obtain ⟨m, hm⟩ := (hN n hn).2 U hU
    obtain ⟨V, hV, hVm⟩ := exists_nhds_subset hA P (m, n)
    exact Filter.mem_map.2 (Filter.mem_of_superset hV fun x hx => hm x (hVm x hx))
  exact ⟨UniformSpace.Completion.extensionHom L hL, UniformSpace.Completion.continuous_extension,
    RingHom.ext fun a => (UniformSpace.Completion.extensionHom_coe L hL _).trans
      (lift_algebraMap P hA q hq a)⟩

end Lift

section Sections

variable (P : HuberPair A) {π t : A} (hA : IsAdic (Ideal.span {π, t})) {W : Set (Spa P)}
  (hW : ∀ x, x ∈ W ↔ ¬ x.1.vle (π * t) 0)

/-- The elements of `A[1/π, 1/t]` as sections of the structure presheaf on the locus `πt ≠ 0`. -/
def toSections : CoverFractions π t →+* structureSections P W :=
  (RingHom.pi fun q : {q : RationalPresentation A // rationalOpen P q.T q.s ⊆ W} =>
    lift P hA q.1 fun x hx => (hW x).1 (q.2 hx)).codRestrict (structureSections P W)
    fun x p q _ _ _ hc => RingHom.congr_fun (comp_lift P hA (fun y hy => (hW y).1 (p.2 hy))
      (fun y hy => (hW y).1 (q.2 hy)) hc) x

theorem isClosed_structureSections (W : Set (Spa P)) : IsClosed (structureSections P W :
    Set (∀ q : {q : RationalPresentation A // rationalOpen P q.T q.s ⊆ W}, q.1.CompletedRing)) := by
  have h : (structureSections P W : Set (∀ q : {q : RationalPresentation A //
      rationalOpen P q.T q.s ⊆ W}, q.1.CompletedRing)) = ⋂ (p) (q)
      (_ : rationalOpen P q.1.T q.1.s ⊆ rationalOpen P p.1.T p.1.s)
      (φ : p.1.CompletedRing →+* q.1.CompletedRing) (_ : Continuous φ)
      (_ : φ.comp p.1.toCompletedRing = q.1.toCompletedRing), {f | φ (f p) = f q} := by
    ext f
    simp only [Set.mem_iInter]
    rfl
  rw [h]
  exact isClosed_iInter fun p => isClosed_iInter fun q => isClosed_iInter fun _ =>
    isClosed_iInter fun φ => isClosed_iInter fun hφ => isClosed_iInter fun _ =>
      isClosed_eq (hφ.comp (continuous_apply p)) (continuous_apply q)

instance : CompleteSpace (structureSections P W) :=
  (isClosed_structureSections P W).completeSpace_coe

instance : IsUniformAddGroup (structureSections P W) :=
  inferInstanceAs (IsUniformAddGroup (structureSections P W).toAddSubgroup)

theorem isUniformInducing_toSections : IsUniformInducing (toSections P hA hW) := by
  have := P.isHuberRing.toIsTopologicalRing
  refine AddMonoidHom.isUniformInducing_of_isInducing
    (IsTopologicalAddGroup.isInducing_iff_nhds_zero.2 (le_antisymm ?_ ?_))
  · have hc : Continuous (toSections P hA hW) :=
      continuous_induced_rng.2 (continuous_pi fun q =>
        continuous_lift P hA q.1 fun x hx => (hW x).1 (q.2 hx))
    exact Filter.tendsto_iff_comap.1 (hc.tendsto' 0 0 (map_zero _))
  · refine (CoverFractions.ringSubgroupsBasis π t).hasBasis_nhds_zero.ge_iff.2 fun i _ => ?_
    obtain ⟨U, hU, hUi⟩ := exists_nhds_subset hA P i
    let q : {q : RationalPresentation A // rationalOpen P q.T q.s ⊆ W} :=
      ⟨presentation hA i.2, fun x hx => (hW x).2 hx.2⟩
    rw [(UniformSpace.Completion.isUniformInducing_coe q.1.AwayRing).isInducing.nhds_eq_comap] at hU
    obtain ⟨V, hV, hVU⟩ := hU
    have he : Continuous fun f : structureSections P W => f.1 q :=
      (continuous_apply q).comp continuous_subtype_val
    refine ⟨{f | f.1 q ∈ V}, he.continuousAt.preimage_mem_nhds hV, fun x hx => hUi x (hVU ?_)⟩
    have h : (toSections P hA hW x).1 q = (toAway hA i.2 x : q.1.AwayRing) :=
      lift_presentation P hA i.2 (fun x hx => (hW x).1 (q.2 hx)) x
    change ((toAway hA i.2 x : q.1.AwayRing) : q.1.CompletedRing) ∈ V
    rw [← h]
    exact hx

theorem denseRange_toSections : DenseRange (toSections P hA hW) := by
  have := P.isHuberRing.toIsTopologicalRing
  refine fun f => mem_closure_iff_nhds.2 fun O hO => ?_
  obtain ⟨O', hO', hO''⟩ := mem_nhds_induced _ _ _ |>.1 hO
  rw [nhds_pi, Filter.mem_pi] at hO'
  obtain ⟨F, hF, U, hU, hUO⟩ := hO'
  choose N hN using fun q : {q : RationalPresentation A // rationalOpen P q.T q.s ⊆ W} =>
    exists_restrict P hA q.1 fun x hx => (hW x).1 (q.2 hx)
  obtain ⟨n, hn⟩ : ∃ n, ∀ q ∈ F, N q ≤ n :=
    ⟨hF.toFinset.sup N, fun q hq => Finset.le_sup (hF.mem_toFinset.2 hq)⟩
  let r : {q : RationalPresentation A // rationalOpen P q.T q.s ⊆ W} :=
    ⟨presentation hA n, fun x hx => (hW x).2 hx.2⟩
  have hr : ∀ q : F, ∃ φ : r.1.CompletedRing →+* q.1.1.CompletedRing, Continuous φ ∧
      φ (f.1 r) = f.1 q.1 ∧ ∀ x, φ ((toSections P hA hW x).1 r) = (toSections P hA hW x).1 q.1 := by
    intro q
    obtain ⟨hsub, φ, hφ, hφc⟩ := hN q.1 n (hn q.1 q.2)
    exact ⟨φ, hφ, f.2 r q.1 hsub φ hφ hφc, fun x => (toSections P hA hW x).2 r q.1 hsub φ hφ hφc⟩
  choose φ hφ hφf hφx using hr
  have := hF.to_subtype
  have hV : (⋂ q : F, φ q ⁻¹' U q.1) ∈ 𝓝 (f.1 r) := Filter.iInter_mem.2 fun q =>
    (hφ q).continuousAt.preimage_mem_nhds (by rw [hφf]; exact hU q.1)
  obtain ⟨_, hz, x, rfl⟩ := mem_closure_iff_nhds.1
    (UniformSpace.Completion.denseRange_coe (α := r.1.AwayRing) (f.1 r)) _ hV
  let y : CoverFractions π t := x
  have hy : (toSections P hA hW y).1 r = (x : r.1.CompletedRing) :=
    lift_presentation P hA n (fun x hx => (hW x).1 (r.2 hx)) y
  refine ⟨toSections P hA hW y, hO'' (hUO fun q hq => ?_), y, rfl⟩
  have h : φ ⟨q, hq⟩ (x : r.1.CompletedRing) ∈ U q := Set.mem_iInter.1 hz ⟨q, hq⟩
  rwa [← hy, hφx] at h

theorem isHomeomorph_extensionHom : IsHomeomorph (UniformSpace.Completion.extensionHom
    (toSections P hA hW) (isUniformInducing_toSections P hA hW).uniformContinuous.continuous) := by
  let c : AbstractCompletion (CoverFractions π t) := UniformSpace.Completion.cPkg
  let s : AbstractCompletion (CoverFractions π t) :=
    { space := structureSections P W
      coe := toSections P hA hW
      uniformStruct := inferInstance
      complete := inferInstance
      separation := inferInstance
      isUniformInducing := isUniformInducing_toSections P hA hW
      dense := denseRange_toSections P hA hW }
  let _ := c.uniformStruct
  let _ := s.uniformStruct
  exact (c.compareEquiv s).toHomeomorph.isHomeomorph

/-- The ring of functions on the locus `πt ≠ 0` of `Spa(A, A⁺)`, for the `(π, t)`-adic topology of
`A`, is the ring of sections of the structure presheaf. -/
def equivSections : CoverFunctions π t ≃+* structureSections P W :=
  .ofBijective _ (isHomeomorph_extensionHom P hA hW).bijective

theorem equivSections_of (a : A) :
    equivSections P hA hW (CoverFunctions.of π t a) = toStructureSections P W a :=
  (UniformSpace.Completion.extensionHom_coe (toSections P hA hW)
    (isUniformInducing_toSections P hA hW).uniformContinuous.continuous _).trans
      (Subtype.ext (funext fun q => lift_algebraMap P hA q.1 (fun x hx => (hW x).1 (q.2 hx)) a))

/-- The isomorphism of the ring of functions with the ring of sections is a homeomorphism. -/
theorem isHomeomorph_equivSections : IsHomeomorph (equivSections P hA hW) :=
  isHomeomorph_extensionHom P hA hW

end Sections

end ComplementaryLemmas.CoverSections
