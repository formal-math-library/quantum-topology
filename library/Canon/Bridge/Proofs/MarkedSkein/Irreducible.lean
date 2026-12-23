/-
Irreducible smooth diagrams and irreducible topological diagrams.
-/
import Canon.Bridge.Proofs.MarkedSkein.Images
import Canon.Lemmas.MarkedSurface.IrreducibleDiagrams
import Canon.Other.Proofs.Skein.Marked.Lamination
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Irreducible smooth curves

The curves of an irreducible smooth diagram are connected irreducible diagrams in the topological
sense, and a smooth simple curve whose points form an irreducible diagram is irreducible. The
loop of a removal or a monogon on a simple curve is the whole curve, as a circle contains no
smaller circle and an arc none.

## Main results

* `Canon.MarkedSurface.CurveDiagram.IsIrreducible.isIrreducible_component`;
* `Canon.MarkedSurface.CurveDiagram.isIrreducible_of_image`.
-/

noncomputable section

open Set Metric Filter
open scoped Manifold ContDiff Topology

namespace Canon.MarkedSurface

/-- An embedded circle inside another is the whole of it. -/
lemma range_eq_of_range_subset {X : Type*} [TopologicalSpace X] [T2Space X] {γ σ : Circle → X}
    (hγ : Continuous γ) (hγi : Function.Injective γ) (hσ : Continuous σ)
    (hσi : Function.Injective σ) (h : range γ ⊆ range σ) : range γ = range σ := by
  refine h.antisymm ?_
  rintro _ ⟨z₀, rfl⟩
  by_contra hz₀
  have hσe := hσ.isClosedEmbedding hσi
  let e := hσe.isEmbedding.toHomeomorph
  let θ : Circle → Circle := fun z => e.symm ⟨γ z, h ⟨z, rfl⟩⟩
  have hθ : Continuous θ := e.symm.continuous.comp (hγ.subtype_mk _)
  have hθσ : ∀ z, σ (θ z) = γ z := fun z => congrArg Subtype.val (e.apply_symm_apply _)
  have hne : ∀ z, θ z ≠ z₀ := fun z hz => hz₀ ⟨z, by rw [← hθσ, hz]⟩
  set u : Circle → ℂ := fun z => -((θ z : ℂ) / (z₀ : ℂ)) with hu
  have h0 : (z₀ : ℂ) ≠ 0 := Circle.coe_ne_zero z₀
  have hun : ∀ z, ‖u z‖ = 1 := fun z => by
    rw [hu]; simp only [norm_neg, norm_div, Circle.norm_coe, div_one]
  have hu1 : ∀ z, u z ∈ Complex.slitPlane := fun z => by
    rw [Complex.mem_slitPlane_iff_arg]
    refine ⟨fun harg => hne z (Circle.ext ?_), norm_ne_zero_iff.1 (by rw [hun]; exact one_ne_zero)⟩
    have := Complex.norm_mul_exp_arg_mul_I (u z)
    rw [hun, harg, Complex.ofReal_one, one_mul, Complex.exp_pi_mul_I] at this
    have h1 : (θ z : ℂ) / (z₀ : ℂ) = 1 := by
      have : -1 = -((θ z : ℂ) / (z₀ : ℂ)) := this
      linear_combination this
    exact (div_eq_one_iff_eq h0).1 h1
  have hinj : Function.Injective fun z => Complex.arg (u z) := fun z w hzw => by
    have h1 := Complex.norm_mul_exp_arg_mul_I (u z)
    have h2 := Complex.norm_mul_exp_arg_mul_I (u w)
    rw [hun] at h1 h2
    simp only at hzw
    rw [hzw, h2] at h1
    have h3 : θ z = θ w := Circle.ext ((div_left_inj' h0).1 (neg_injective h1.symm))
    exact hγi (by rw [← hθσ z, h3, hθσ])
  refine Circle.not_injective_of_continuous ?_ hinj
  exact continuous_iff_continuousAt.2 fun z => (Complex.continuousAt_arg (hu1 z)).comp
    (f := u) ((continuous_subtype_val.comp hθ).div_const _).neg.continuousAt

/-- The boundary circle of a parametrised disc as a map of the circle. -/
def circleInDisc (z : Circle) : closedBall (0 : ℂ) 1 :=
  ⟨(z : ℂ), by rw [mem_closedBall_zero_iff, Circle.norm_coe]⟩

lemma range_comp_circleInDisc {X : Type*} (f : closedBall (0 : ℂ) 1 → X) :
    range (f ∘ circleInDisc) = f '' {z | ‖(z : ℂ)‖ = 1} := by
  rw [range_comp]
  congr 1
  ext z
  exact ⟨fun ⟨w, e⟩ => e ▸ Circle.norm_coe w,
    fun hz => ⟨⟨z, by simpa [Submonoid.unitSphere] using hz⟩, rfl⟩⟩

variable {S : MarkedSurface}

namespace CurveDiagram

variable {D : CurveDiagram S}

/-- A parameter in `[0, 1)` of a curve is an inner parameter or the start of an arc. -/
lemma mem_innerDomain_or_eq_zero (i : Fin D.numCurves) {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) :
    t ∈ innerDomain (D.isArc i) ∨ (D.isArc i = true ∧ t = 0) := by
  cases hi : D.isArc i
  · exact .inl trivial
  · rcases ht.1.eq_or_lt with h | h
    · exact .inr ⟨rfl, h.symm⟩
    · exact .inl ⟨h, ht.2⟩

/-- A curve of a crossingless diagram is injective on a period. -/
lemma IsCrossingless.injOn_Ico (hD : D.IsCrossingless) (i : Fin D.numCurves) :
    InjOn (D.curve i) (Ico 0 1) := by
  have hst : ∀ {s t : ℝ}, s ∈ innerDomain (D.isArc i) → D.isArc i = true → t = 0 →
      D.curve i s ≠ D.curve i t := fun {s t} hs hi ht e => by
    subst ht
    refine (D.isTransverse.2.2.2.2.1 i s hs).2 ?_
    rw [e]
    exact (D.isTransverse.2.2.2.1 i hi false).1
  intro s hs t ht e
  rcases mem_innerDomain_or_eq_zero i hs with h | ⟨hi, h⟩ <;>
    rcases mem_innerDomain_or_eq_zero i ht with h' | ⟨hi', h'⟩
  · obtain ⟨-, k, hk⟩ := hD i i s h t h' e
    have h2 : (k : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith [ht.2, hs.1]
    have h3 : ((-1 : ℤ) : ℝ) < k := by push_cast; linarith [ht.1, hs.2]
    rw [Int.cast_lt] at h2 h3
    obtain rfl : k = 0 := by omega
    simpa using hk.symm
  · exact absurd e (hst h hi' h')
  · exact absurd e.symm (hst h' hi h)
  · rw [h, h']

/-- A curve is the image of its unit interval of parameters. -/
lemma component_eq_image_Icc (i : Fin D.numCurves) : D.component i = D.curve i '' Icc 0 1 := by
  refine Subset.antisymm ?_ (image_mono (D.Icc_subset_paramDomain i))
  rintro _ ⟨t, ht, rfl⟩
  obtain ⟨k, hk, hmem⟩ := D.exists_shift_mem_Icc ht
  exact ⟨_, hmem, D.curve_add_of_isShift hk t⟩

/-- The marked points of a curve are the ends of an arc. -/
lemma eq_end_of_mem_component (i : Fin D.numCurves) {x : S.carrier} (hx : x ∈ D.component i)
    (hM : x ∈ S.marked) : D.isArc i = true ∧ (x = D.curve i 0 ∨ x = D.curve i 1) := by
  obtain ⟨t, ht, rfl⟩ := hx
  obtain ⟨hi, b, rfl⟩ := (D.isTransverse.mem_marked_iff ht).1 hM
  cases b
  · exact ⟨hi, .inl rfl⟩
  · exact ⟨hi, .inr rfl⟩

/-- The start of an arc is one of its marked points. -/
lemma start_mem (i : Fin D.numCurves) (hi : D.isArc i = true) :
    D.curve i 0 ∈ D.component i ∧ D.curve i 0 ∈ S.marked :=
  ⟨mem_image_of_mem _ (by rw [hi]; exact left_mem_Icc.2 zero_le_one),
    (D.isTransverse.2.2.2.1 i hi false).1⟩

/-- A disc whose circle lies on a simple curve has the whole curve as circle, and if the curve is
an arc, this has one marked point. -/
lemma IsCrossingless.circle_eq_component (hD : D.IsCrossingless) (i : Fin D.numCurves)
    {f : closedBall (0 : ℂ) 1 → S.carrier} (hf : Topology.IsEmbedding f)
    (hsub : f '' {z | ‖(z : ℂ)‖ = 1} ⊆ D.component i) :
    f '' {z | ‖(z : ℂ)‖ = 1} = D.component i ∧
      (D.isArc i = true → D.curve i 0 = D.curve i 1) := by
  have hcont : ContinuousOn (D.curve i) (Icc 0 1) :=
    (D.isTransverse.continuousOn i).mono (D.Icc_subset_paramDomain i)
  by_cases he : D.curve i 0 = D.curve i 1
  · refine ⟨?_, fun _ => he⟩
    have : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
    let g : AddCircle (1 : ℝ) → S.carrier := AddCircle.liftIco (1 : ℝ) 0 (D.curve i)
    have hgc : Continuous g := AddCircle.liftIco_continuous (by rwa [zero_add])
      (by rwa [zero_add])
    have hg : ∀ t ∈ Ico (0 : ℝ) 1, g (t : AddCircle (1 : ℝ)) = D.curve i t := fun t ht =>
      AddCircle.liftIco_coe_apply (by rwa [zero_add])
    have hsurj : ∀ x : AddCircle (1 : ℝ), ∃ t ∈ Ico (0 : ℝ) 1, (t : AddCircle (1 : ℝ)) = x :=
      fun x => ⟨AddCircle.equivIco (1 : ℝ) 0 x, by
        simpa using (AddCircle.equivIco (1 : ℝ) 0 x).2,
        (AddCircle.equivIco (1 : ℝ) 0).symm_apply_apply x⟩
    have hgi : Function.Injective g := fun x y e => by
      obtain ⟨s, hs, rfl⟩ := hsurj x
      obtain ⟨t, ht, rfl⟩ := hsurj y
      rw [hg s hs, hg t ht] at e
      rw [hD.injOn_Ico i hs ht e]
    have hrange : range g = D.component i := by
      rw [component_eq_image_Icc]
      refine Subset.antisymm ?_ ?_
      · rintro _ ⟨x, rfl⟩
        obtain ⟨s, hs, rfl⟩ := hsurj x
        exact ⟨s, Ico_subset_Icc_self hs, (hg s hs).symm⟩
      · rintro _ ⟨t, ht, rfl⟩
        rcases ht.2.eq_or_lt with rfl | h
        · exact ⟨((0 : ℝ) : AddCircle (1 : ℝ)), by
            rw [hg 0 ⟨le_rfl, one_pos⟩, he]⟩
        · exact ⟨(t : AddCircle (1 : ℝ)), hg t ⟨ht.1, h⟩⟩
    set q := (AddCircle.homeomorphCircle (one_ne_zero (α := ℝ))).symm
    have hq : range (g ∘ q) = D.component i := by rw [q.surjective.range_comp, hrange]
    rw [← hq, ← range_comp_circleInDisc]
    refine range_eq_of_range_subset (hf.continuous.comp (continuous_subtype_val.subtype_mk _))
      (hf.injective.comp fun z w e => Circle.ext (congrArg (fun p : closedBall (0 : ℂ) 1 => (p : ℂ))
          e))
      (hgc.comp q.continuous) (hgi.comp q.injective) ?_
    rw [range_comp_circleInDisc, hq]
    exact hsub
  · exfalso
    have hinj : InjOn (D.curve i) (Icc 0 1) := by
      intro s hs t ht e
      rcases hs.2.eq_or_lt with hs1 | hs1 <;> rcases ht.2.eq_or_lt with ht1 | ht1
      · rw [hs1, ht1]
      · exfalso
        subst hs1
        rcases mem_innerDomain_or_eq_zero i ⟨ht.1, ht1⟩ with h | ⟨-, rfl⟩
        · refine (D.isTransverse.2.2.2.2.1 i t h).2 ?_
          have hi : D.isArc i = true := by
            cases hi : D.isArc i
            · exact absurd ((D.isTransverse.1 i hi).eq).symm he
            · rfl
          rw [← e]
          exact (D.isTransverse.2.2.2.1 i hi true).1
        · exact he e.symm
      · exfalso
        subst ht1
        rcases mem_innerDomain_or_eq_zero i ⟨hs.1, hs1⟩ with h | ⟨-, rfl⟩
        · refine (D.isTransverse.2.2.2.2.1 i s h).2 ?_
          have hi : D.isArc i = true := by
            cases hi : D.isArc i
            · exact absurd ((D.isTransverse.1 i hi).eq).symm he
            · rfl
          rw [e]
          exact (D.isTransverse.2.2.2.1 i hi true).1
        · exact he e
      · exact hD.injOn_Ico i ⟨hs.1, hs1⟩ ⟨ht.1, ht1⟩ e
    have : CompactSpace (Icc (0 : ℝ) 1) := inferInstance
    have he' : Topology.IsEmbedding ((Icc (0 : ℝ) 1).domRestrict (D.curve i)) :=
      (hcont.domRestrict.isClosedEmbedding
        (injOn_iff_injective.1 hinj)).isEmbedding
    refine _root_.MarkedSurface.not_image_unit_circle_subset_of_injOn hf.continuous hf.injective
      (φ := Function.invFunOn (D.curve i) (Icc 0 1)) (A := D.curve i '' Icc 0 1) ?_ ?_
      (component_eq_image_Icc (D := D) i ▸ hsub)
    · rw [continuousOn_iff_continuous_domRestrict]
      let k := he'.toHomeomorph
      have hk : ∀ y : (D.curve i '' Icc 0 1 : Set S.carrier),
          Function.invFunOn (D.curve i) (Icc 0 1) y =
            (k.symm ⟨y, by
              rw [range_domRestrict]
              exact y.2⟩ : Icc (0 : ℝ) 1).1 := fun y => by
        have hy := Function.invFunOn_pos (f := D.curve i) (s := Icc 0 1) y.2
        refine hinj hy.1 (k.symm _).2 (hy.2.trans ?_)
        have h1 := congrArg Subtype.val (k.apply_symm_apply ⟨(y : S.carrier), by
          rw [range_domRestrict]; exact y.2⟩)
        exact h1.symm
      have hc : Continuous fun y : (D.curve i '' Icc 0 1 : Set S.carrier) =>
          (k.symm ⟨y, by rw [range_domRestrict]; exact y.2⟩ : Icc (0 : ℝ) 1).1 :=
        continuous_subtype_val.comp (k.symm.continuous.comp
          (continuous_subtype_val.subtype_mk _))
      exact hc.congr fun y => (hk y).symm
    · rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩ e
      rw [hinj.leftInvOn_invFunOn hs, hinj.leftInvOn_invFunOn ht] at e
      rw [e]

/-- The image of the curve alone is the curve. -/
lemma single_image (i : Fin D.numCurves) : (D.single i).image = D.component i :=
  Subset.antisymm (iUnion_subset fun _ => subset_rfl)
    (subset_iUnion (D.single i).component ⟨0, Nat.one_pos⟩)

/-- A curve without its marked points is connected. -/
lemma isConnected_component_diff (i : Fin D.numCurves) :
    IsConnected (D.component i \ (S.marked : Set S.carrier)) := by
  have h : D.component i \ (S.marked : Set S.carrier) = D.curve i '' innerDomain (D.isArc i) := by
    ext x
    constructor
    · rintro ⟨⟨t, ht, rfl⟩, hM⟩
      exact ⟨t, (mem_innerDomain_or_eq_endParam ht).resolve_right fun h =>
        hM ((D.isTransverse.mem_marked_iff ht).2 h), rfl⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨mem_image_of_mem _ (mem_of_mem_nhds (D.paramDomain_mem_nhds ht)),
        (D.isTransverse.2.2.2.2.1 i t ht).2⟩
  rw [h]
  refine IsConnected.image ?_ _ ((D.isTransverse.continuousOn i).mono fun t ht =>
    mem_of_mem_nhds (D.paramDomain_mem_nhds ht))
  cases D.isArc i
  · exact isConnected_univ
  · exact isConnected_Ioo zero_lt_one

/-- A curve is a loop exactly if it has no marked point. -/
lemma component_inter_marked_eq_empty_iff (i : Fin D.numCurves) :
    D.component i ∩ (S.marked : Set S.carrier) = ∅ ↔ D.isArc i = false := by
  constructor
  · intro h
    by_contra hi
    rw [Bool.not_eq_false] at hi
    exact (h ▸ (start_mem i hi : _ ∈ D.component i ∩ (S.marked : Set S.carrier))
      : D.curve i 0 ∈ (∅ : Set S.carrier))
  · intro hi
    refine eq_empty_of_forall_notMem fun x hx => ?_
    rw [(eq_end_of_mem_component i hx.1 hx.2).1] at hi
    exact Bool.noConfusion hi

/-- The curves of a crossingless diagram meet only in marked points. -/
lemma IsCrossingless.component_inter_subset (hD : D.IsCrossingless) {i j : Fin D.numCurves}
    (hij : i ≠ j) : D.component i ∩ D.component j ⊆ (S.marked : Set S.carrier) := by
  rintro x ⟨⟨s, hs, rfl⟩, ⟨t, ht, e⟩⟩
  by_contra hM
  have hs' := (mem_innerDomain_or_eq_endParam hs).resolve_right fun h =>
    hM ((D.isTransverse.mem_marked_iff hs).2 h)
  have ht' := (mem_innerDomain_or_eq_endParam ht).resolve_right fun h =>
    hM (e ▸ (D.isTransverse.mem_marked_iff ht).2 h)
  exact hij (hD i j s hs' t ht' e.symm).1

/-- The curves of an irreducible diagram are irreducible diagrams in the topological sense. -/
theorem IsIrreducible.isIrreducible_component (h : D.IsIrreducible) (i : Fin D.numCurves) :
    _root_.MarkedSurface.IsIrreducible (S.marked : Set S.carrier) (D.component i) := by
  obtain ⟨hD, hdisc⟩ := h
  have hs : (D.single i).IsCrossingless := fun a b s hs t ht e =>
    ⟨Subsingleton.elim (α := Fin 1) a b, (hD i i s hs t ht e).2⟩
  have hK := (D.single i).isCurveDiagram_image
  rw [single_image] at hK
  refine ⟨hK, fun x hx hxM => ?_, ?_, ?_, ?_⟩
  · have := (D.single i).planarAt_line_or_cross (x := x) (by rw [single_image]; exact hx) hxM
    rw [single_image] at this
    exact this.resolve_right fun h' => h'.1 hs
  all_goals
    have key : ∀ K' P, P.ncard ≤ 1 → ¬ _root_.MarkedSurface.IsLoopRemoval
        (S.marked : Set S.carrier) (D.component i) K' P := by
      rintro K' P hP ⟨B, C, ⟨f, hf, rfl, rfl⟩, hKC, -, hBM, hPC⟩
      obtain ⟨hCe, -⟩ := hD.circle_eq_component i hf (hKC ▸ subset_union_right)
      rw [hCe] at hPC
      cases hi : D.isArc i
      · refine hdisc i ⟨f, hf, hCe, ?_⟩
        rw [hi]
        refine (ncard_le_ncard (t := P) ?_ (hBM ▸ S.marked.finite_toSet.inter_of_right _)).trans hP
        rw [← hBM]
        exact inter_subset_inter_left _ (image_subset_range _ _)
      · obtain ⟨h1, h2⟩ := start_mem i hi
        exact (hPC ▸ (⟨hBM ▸ ⟨by rw [← hCe] at h1; exact image_subset_range _ _ h1, h2⟩, h1⟩ :
          D.curve i 0 ∈ P ∩ D.component i) : D.curve i 0 ∈ (∅ : Set S.carrier))
  · exact fun K' => key K' ∅ (by simp)
  · exact fun K' p => key K' {p} (by simp)
  · rintro ⟨B, C, K', p, ⟨f, hf, rfl, rfl⟩, -, hKC, -, hBM, hpC⟩
    have hpi : p ∈ D.component i := hKC ▸ .inr hpC
    have hpM : p ∈ S.marked := (hBM.superset rfl).2
    obtain ⟨hCe, -⟩ := hD.circle_eq_component i hf (hKC ▸ subset_union_right)
    refine hdisc i ⟨f, hf, hCe, ?_⟩
    rw [(eq_end_of_mem_component i hpi hpM).1]
    refine (ncard_eq_zero (S.marked.finite_toSet.inter_of_right _)).2
      (eq_empty_of_forall_notMem fun x ⟨hx, hxM⟩ => ?_) |>.le
    have hxp : x = p := hBM.subset ⟨image_subset_range _ _ hx, hxM⟩
    subst hxp
    obtain ⟨a, ha, e⟩ := hx
    obtain ⟨b, hb, e'⟩ := hpC
    rw [← hf.injective (e'.trans e.symm)] at ha
    exact (show ‖(b : ℂ)‖ < 1 from ha).ne hb

/-- A simple smooth curve whose points form an irreducible diagram is irreducible. -/
theorem isIrreducible_of_image (hn : D.numCurves = 1) (hD : D.IsCrossingless)
    (hI : _root_.MarkedSurface.IsIrreducible (S.marked : Set S.carrier) D.image) :
    D.IsIrreducible := by
  refine ⟨hD, ?_⟩
  rintro i ⟨f, hf, hC, hcard⟩
  have himg : D.image = D.component i := by
    refine Subset.antisymm (iUnion_subset fun j => ?_) (subset_iUnion D.component i)
    obtain rfl : j = i := Fin.ext (by have := j.2; have := i.2; omega)
    rfl
  rw [himg] at hI
  obtain ⟨-, -, hU, hP, hmon⟩ := hI
  have hBM : range f ∩ (S.marked : Set S.carrier) = (D.component i ∩ (S.marked : Set S.carrier)) ∪
      (f '' {z | ‖(z : ℂ)‖ < 1} ∩ (S.marked : Set S.carrier)) := by
    rw [← hC, ← union_inter_distrib_right, ← image_union, ← image_univ]
    congr 2
    exact (eq_univ_of_forall (fun z => ((mem_closedBall_zero_iff.1 z.2).lt_or_eq).symm)).symm
  cases hi : D.isArc i
  · rw [hi] at hcard
    rw [(component_inter_marked_eq_empty_iff i).2 hi, empty_union] at hBM
    set P := f '' {z | ‖(z : ℂ)‖ < 1} ∩ (S.marked : Set S.carrier)
    have hfin : P.Finite := S.marked.finite_toSet.inter_of_right _
    have hrem : _root_.MarkedSurface.IsLoopRemoval (S.marked : Set S.carrier) (D.component i) ∅ P :=
      ⟨range f, D.component i, ⟨f, hf, rfl, hC⟩, (empty_union _).symm, inter_empty _, hBM,
        eq_empty_of_forall_notMem fun x hx => eq_empty_iff_forall_notMem.1
          ((component_inter_marked_eq_empty_iff i).2 hi) x ⟨hx.2, hx.1.2⟩⟩
    rcases (Set.ncard_le_one_iff_eq hfin).1 hcard with h | ⟨p, h⟩
    · exact hU ∅ (h ▸ hrem)
    · exact hP ∅ p (h ▸ hrem)
  · rw [hi] at hcard
    have hP0 := (ncard_eq_zero (S.marked.finite_toSet.inter_of_right _)).1 (Nat.le_zero.1 hcard)
    rw [hP0, union_empty] at hBM
    obtain ⟨h1, h2⟩ := start_mem i hi
    have h01 := (hD.circle_eq_component i hf hC.subset).2 hi
    refine hmon ⟨range f, D.component i, ∅, D.curve i 0, ⟨f, hf, rfl, hC⟩, isClosed_empty,
      (empty_union _).symm, by simp, ?_, h1⟩
    rw [hBM]
    refine Subset.antisymm ?_ (singleton_subset_iff.2 ⟨h1, h2⟩)
    rintro x ⟨hx, hxM⟩
    rcases (eq_end_of_mem_component i hx hxM).2 with rfl | rfl
    · rfl
    · exact h01.symm

end CurveDiagram

end Canon.MarkedSurface
