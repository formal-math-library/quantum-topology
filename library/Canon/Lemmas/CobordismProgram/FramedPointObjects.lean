import Canon.Lemmas.CobordismProgram.CapModel
import Canon.Lemmas.CobordismProgram.ChangeOfBundle
import Canon.Lemmas.CobordismProgram.FramedCobordismCount
import Canon.Lemmas.Bordism.Higher.StrBox

/-!
# Components of the framed cobordism category in dimension one

Objects of the framed cobordism category of dimension one are finite sets of points with non-zero
numbers, the values of the framing on the direction of time. Straight paths through further
coordinates join two objects with equally many points of either sign, and an arc joins two
opposite points to the empty set. Hence the signed count identifies the components of the
classifying space with the integers.

## Main results

* `CobordismProgram.FramedPoints.exists_eq_object`: every object over the point is of this form.
* `CobordismProgram.FramedPoints.exists_π₀_equiv`: the signed count is a bijection from the
  components of the classifying space to the integers.
-/

open CategoryTheory Simplicial Bundle HigherBord Topology Set
open scoped ContDiff

noncomputable section

namespace CobordismProgram

variable {X : Type} {F : Type} {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] {k l d : ℕ}

/-- The component of an object in the classifying space. -/
def CobObj.component (A : CobObj F E d 0) : SSet.π₀ (cobordismClassifyingSpace F E d) :=
  SSet.π₀.mk (X := cobordismClassifyingSpace F E d) (ComposableArrows.mk₀ A)

/-- A morphism over the extended interval joins its source at the first vertex to its target at
the second. -/
theorem component_eq_of_hom {P Q : CobObj F E d 1} (g : P ⟶ Q) :
    (P.pullback fun _ : Fin 1 => 0).component = (Q.pullback fun _ : Fin 1 => 1).component := by
  let e : cobordismClassifyingSpace F E d _⦋1⦌ := ComposableArrows.mk₁ g
  refine SSet.π₀.sound (SSet.Edge.mk e (ComposableArrows.ext₀ ?_) (ComposableArrows.ext₀ ?_))
  · exact congrArg (fun f => CobObj.pullback f P) (funext fun i => by fin_cases i; rfl)
  · exact congrArg (fun f => CobObj.pullback f Q) (funext fun i => by fin_cases i; rfl)

/-- The ends of a bordism over the point lie in one component. -/
theorem component_eq_of_bordism {A B : CobObj F E d 0} (W : Bordism A B) :
    A.component = B.component := by
  let c : Fin 2 → Fin 1 := fun _ => 0
  have hid : ∀ (i : Fin 2) (C : CobObj F E d 0),
      (C.pullback c).pullback (fun _ : Fin 1 => i) = C := by
    intro i C
    have hc : c ∘ (fun _ : Fin 1 => i) = id := funext fun _ => Subsingleton.elim _ _
    refine CobObj.ext (funext fun s => congrArg C.time ?_) (Set.ext fun z => ?_)
    · rw [← ExtSimplex.map_comp, hc, ExtSimplex.map_id]
    · change GraphInf.map c (GraphInf.map (fun _ : Fin 1 => i) z) ∈ C.cylinder ↔ _
      rw [← GraphInf.map_comp, hc, GraphInf.map_id]
  have h := component_eq_of_hom (P := A.pullback c) (Q := B.pullback c)
    (CobHom.bordism (W.pullback c))
  rwa [hid 0 A, hid 1 B] at h

/-- A point outside a family over a part of the base has a neighbourhood that misses it. -/
theorem IsFamily.exists_isOpen_disjoint {r : ℕ} {Ω : Set ((Fin k → ℝ) × ExtSimplex l)}
    {M : Set (Total r k l)} (hM : IsFamily d Ω M) {x : Total r k l} (hx : x.2 ∈ Ω) (hxM : x ∉ M) :
    ∃ U : Set (Ambient r k l), IsOpen U ∧ x.toAmbient ∈ U ∧
      ∀ y ∈ M, y.toAmbient ∉ U := by
  have hcl : x ∉ closure M := by
    intro hcl
    obtain ⟨u, hu, hux⟩ := mem_closure_iff_seq_limit.1 hcl
    let K : Set ((Fin k → ℝ) × ExtSimplex l) := insert x.2 (range fun n => (u n).2)
    have hK : IsCompact K :=
      ((continuous_snd.tendsto x).comp hux).isCompact_insert_range
    have hKΩ : K ⊆ Ω := insert_subset hx (range_subset_iff.2 fun n => hM.mem_domain _ (hu n))
    exact hxM ((hM.isCompact_inter K hKΩ hK).isClosed.mem_of_tendsto hux
      (Filter.Eventually.of_forall fun n => ⟨hu n, .inr ⟨n, rfl⟩⟩)).1
  obtain ⟨U, hU, hUx⟩ := Total.isInducing_toAmbient.isOpen_iff.1 isClosed_closure.isOpen_compl
  exact ⟨U, hU, (Set.ext_iff.1 hUx x).2 hcl,
    fun y hy hyU => (Set.ext_iff.1 hUx y).1 hyU (subset_closure hy)⟩

/-- Two structured families without a common point make a structured family. -/
theorem IsStructuredFamily.union_disjoint {Ω : Set ((Fin k → ℝ) × ExtSimplex l)}
    {G G' : Set (GraphInf F E k l)} (h : IsStructuredFamily F E d Ω G)
    (h' : IsStructuredFamily F E d Ω G') (hne : ∀ z ∈ G, ∀ z' ∈ G', z.1.1 ≠ z'.1.1) :
    IsStructuredFamily F E d Ω (G ∪ G') := by
  classical
  intro s
  obtain ⟨U₁, hU₁, hs₁, r₁, N₁, g₁, hN₁, hg₁, e₁⟩ := h s
  obtain ⟨U₂, hU₂, hs₂, r₂, N₂, g₂, hN₂, hg₂, e₂⟩ := h' s
  have hO : IsOpen (Prod.snd ⁻¹' (U₁ ∩ U₂) : Set ((Fin k → ℝ) × ExtSimplex l)) :=
    (hU₁.inter hU₂).preimage continuous_snd
  obtain ⟨P₁, p₁, hP₁, hp₁, d₁⟩ := IsStructuredFamily.exists_inter hN₁ hg₁ hO
  obtain ⟨P₂, p₂, hP₂, hp₂, d₂⟩ := IsStructuredFamily.exists_inter hN₂ hg₂ hO
  rw [Set.inter_assoc, ← Set.preimage_inter, ← Set.inter_assoc, Set.inter_self] at hP₁
  rw [Set.inter_assoc, ← Set.preimage_inter, Set.inter_left_comm, Set.inter_self] at hP₂
  obtain ⟨M, f, hM, ⟨hf, hL⟩, eM⟩ :=
    IsStructuredFamily.exists_isFamily_ge hP₁ hp₁ (max r₁ r₂) (le_max_left _ _)
  obtain ⟨M', f', hM', ⟨hf', hL'⟩, eM'⟩ :=
    IsStructuredFamily.exists_isFamily_ge hP₂ hp₂ (max r₁ r₂) (le_max_right _ _)
  rw [d₁, e₁] at eM
  rw [d₂, e₂] at eM'
  have hdis : ∀ x ∈ M, x ∉ M' := fun x hx hx' =>
    hne _ (eM.subset ⟨⟨(x, 0), hx, Submodule.zero_mem _⟩, rfl⟩).1.1
      _ (eM'.subset ⟨⟨(x, 0), hx', Submodule.zero_mem _⟩, rfl⟩).1.1 rfl
  have hdis' : ∀ x ∈ M', x ∉ M := fun x hx' hx => hdis x hx hx'
  have hcut : ∀ (N N' : Set (Total (max r₁ r₂) k l)),
      IsFamily d (Ω ∩ Prod.snd ⁻¹' (U₁ ∩ U₂)) N → IsFamily d (Ω ∩ Prod.snd ⁻¹' (U₁ ∩ U₂)) N' →
      (∀ x ∈ N, x ∉ N') → ∀ x ∈ N, ∃ U : Set (Ambient (max r₁ r₂) k l), IsOpen U ∧
        x.toAmbient ∈ U ∧ Total.toAmbient '' (N ∪ N') ∩ U = Total.toAmbient '' N ∩ U := by
    intro N N' hN hN' hd x hx
    obtain ⟨U, hU, hxU, hUN⟩ := hN'.exists_isOpen_disjoint (hN.mem_domain x hx) (hd x hx)
    refine ⟨U, hU, hxU, Set.ext fun e => ⟨?_, fun ⟨he, heU⟩ =>
      ⟨image_mono subset_union_left he, heU⟩⟩⟩
    rintro ⟨⟨y, hy | hy, rfl⟩, heU⟩
    · exact ⟨⟨y, hy, rfl⟩, heU⟩
    · exact absurd heU (hUN y hy)
  have hsub : ∀ x ∈ M, verticalSpace (M ∪ M') x = verticalSpace M x := fun x hx => by
    obtain ⟨U, hU, hxU, he⟩ := hcut M M' hM hM' hdis x hx
    unfold verticalSpace
    rw [← tangentSpace_inter_of_isOpen hU hxU (M := Total.toAmbient '' (M ∪ M')), he,
      tangentSpace_inter_of_isOpen hU hxU]
  have hsub' : ∀ x ∈ M', verticalSpace (M ∪ M') x = verticalSpace M' x := fun x hx => by
    obtain ⟨U, hU, hxU, he⟩ := hcut M' M hM' hM hdis' x hx
    rw [union_comm M' M] at he
    unfold verticalSpace
    rw [← tangentSpace_inter_of_isOpen hU hxU (M := Total.toAmbient '' (M ∪ M')), he,
      tangentSpace_inter_of_isOpen hU hxU]
  have hfam : IsFamily d (Ω ∩ Prod.snd ⁻¹' (U₁ ∩ U₂)) (M ∪ M') := by
    refine ⟨fun x hx => hx.elim (hM.mem_domain x) (hM'.mem_domain x), fun K hK hKc => ?_,
      fun x hx => ?_⟩
    · rw [union_inter_distrib_right]
      exact (hM.isCompact_inter K hK hKc).union (hM'.isCompact_inter K hK hKc)
    · rcases hx with hx | hx
      · obtain ⟨U, hU, hxU, he⟩ := hcut M M' hM hM' hdis x hx
        exact (hM.submersion x hx).congr_inter hU hxU he.symm
      · obtain ⟨U, hU, hxU, he⟩ := hcut M' M hM' hM hdis' x hx
        rw [union_comm M' M] at he
        exact (hM'.submersion x hx).congr_inter hU hxU he.symm
  let g : verticalBundle (M ∪ M') → TotalSpace F E := fun q =>
    if hq : q.1.1 ∈ M then f ⟨q.1, hq, hsub _ hq ▸ q.2.2⟩
    else f' ⟨q.1, q.2.1.resolve_left hq, hsub' _ (q.2.1.resolve_left hq) ▸ q.2.2⟩
  have hgM : ∀ (q : verticalBundle (M ∪ M')) (hq : q.1.1 ∈ M),
      g q = f ⟨q.1, hq, hsub _ hq ▸ q.2.2⟩ := fun q hq => dif_pos hq
  have hgM' : ∀ (q : verticalBundle (M ∪ M')) (hq : q.1.1 ∈ M'),
      g q = f' ⟨q.1, hq, hsub' _ hq ▸ q.2.2⟩ := fun q hq => dif_neg (hdis' _ hq)
  have hopen : ∀ N N' : Set (Total (max r₁ r₂) k l),
      IsFamily d (Ω ∩ Prod.snd ⁻¹' (U₁ ∩ U₂)) N → IsFamily d (Ω ∩ Prod.snd ⁻¹' (U₁ ∩ U₂)) N' →
      (∀ x ∈ N, x ∉ N') → N ∪ N' = M ∪ M' →
      IsOpen {q : verticalBundle (M ∪ M') | q.1.1 ∈ N} := by
    intro N N' hN hN' hd hNN
    refine isOpen_iff_forall_mem_open.2 fun q hq => ?_
    obtain ⟨U, hU, hxU, hUN⟩ := hN'.exists_isOpen_disjoint (hN.mem_domain _ hq) (hd _ hq)
    refine ⟨(fun q : verticalBundle (M ∪ M') => q.1.1.toAmbient) ⁻¹' U, fun q' hq' => ?_,
      hU.preimage (Total.continuous_toAmbient.comp
        (continuous_fst.comp continuous_subtype_val)), hxU⟩
    have hmem : q'.1.1 ∈ N ∪ N' := (Set.ext_iff.1 hNN _).2 q'.2.1
    exact hmem.resolve_right fun h => hUN _ h hq'
  refine ⟨U₁ ∩ U₂, hU₁.inter hU₂, ⟨hs₁, hs₂⟩, max r₁ r₂, M ∪ M', g, hfam, ⟨?_, fun x => ?_⟩, ?_⟩
  · refine continuous_iff_continuousAt.2 fun q => ?_
    rcases q.2.1 with hq | hq
    · refine ContinuousOn.continuousAt ?_ ((hopen M M' hM hM' hdis rfl).mem_nhds hq)
      rw [continuousOn_iff_continuous_domRestrict]
      exact (hf.comp (Continuous.subtype_mk (continuous_subtype_val.comp continuous_subtype_val)
        _)).congr fun q => (hgM q.1 q.2).symm
    · refine ContinuousOn.continuousAt ?_
        ((hopen M' M hM' hM hdis' (union_comm _ _)).mem_nhds hq)
      rw [continuousOn_iff_continuous_domRestrict]
      exact (hf'.comp (Continuous.subtype_mk (continuous_subtype_val.comp continuous_subtype_val)
        _)).congr fun q => (hgM' q.1 q.2).symm
  · rcases x.2 with hx | hx
    · obtain ⟨b, L, hb⟩ := hL ⟨x.1, hx⟩
      obtain ⟨L', hL'⟩ := exists_linearEquiv_of_eq (hsub _ hx) L
      exact ⟨b, L', fun v => (hgM _ hx).trans
        ((hb ⟨v.1, hsub _ hx ▸ v.2⟩).trans (congrArg _ (hL' v).symm))⟩
    · obtain ⟨b, L, hb⟩ := hL' ⟨x.1, hx⟩
      obtain ⟨L', hL'⟩ := exists_linearEquiv_of_eq (hsub' _ hx) L
      exact ⟨b, L', fun v => (hgM' _ hx).trans
        ((hb ⟨v.1, hsub' _ hx ▸ v.2⟩).trans (congrArg _ (hL' v).symm))⟩
  · have he : bundleGraph g = bundleGraph f ∪ bundleGraph f' := by
      ext z
      constructor
      · rintro ⟨q, rfl⟩
        rcases q.2.1 with hq | hq
        · exact .inl ⟨⟨q.1, hq, hsub _ hq ▸ q.2.2⟩, Prod.ext rfl (hgM q hq).symm⟩
        · exact .inr ⟨⟨q.1, hq, hsub' _ hq ▸ q.2.2⟩, Prod.ext rfl (hgM' q hq).symm⟩
      · rintro (⟨q, rfl⟩ | ⟨q, rfl⟩)
        · exact ⟨⟨q.1, .inl q.2.1, (hsub _ q.2.1).symm ▸ q.2.2⟩,
            Prod.ext rfl (hgM _ q.2.1)⟩
        · exact ⟨⟨q.1, .inr q.2.1, (hsub' _ q.2.1).symm ▸ q.2.2⟩,
            Prod.ext rfl (hgM' _ q.2.1)⟩
    rw [he, eM, eM']
    ext z
    simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_ofPred_eq, Set.mem_preimage]
    tauto

namespace FramedPoints

variable {r l : ℕ} {ι : Type}

/-- A number as a vector of the framing bundle. -/
def value (a : ℝ) : TotalSpace (EuclideanSpace ℝ (Fin 1)) FramingBundle :=
  TotalSpace.mk PUnit.unit (WithLp.toLp 2 fun _ => a)

/-- The vectors of the framing bundle vary continuously with the number. -/
theorem continuous_value : Continuous value :=
  (Bundle.Trivial.homeomorphProd PUnit.{1} (EuclideanSpace ℝ (Fin 1))).symm.continuous.comp
    (continuous_const.prodMk
      ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ => continuous_id)))

/-- A vector of the framing bundle is that of its number. -/
theorem eq_value (e : TotalSpace (EuclideanSpace ℝ (Fin 1)) FramingBundle) :
    e = value ((e.2 : EuclideanSpace ℝ (Fin 1)) 0) := by
  obtain ⟨⟨⟩, v⟩ := e
  refine congrArg (TotalSpace.mk PUnit.unit) ?_
  ext i
  rw [Fin.fin_one_eq_zero i]

/-- The position of a point whose positions at the vertices are given, as a linear map of the
barycentric coordinates. -/
def position (P : ι → Fin (l + 1) → Fin r → ℝ) (i : ι) :
    (Fin (l + 1) → ℝ) →L[ℝ] (Fin r → ℝ) :=
  ∑ j, (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (l + 1) => ℝ) j).smulRight (P i j)

/-- The position is the combination of the positions at the vertices. -/
theorem position_apply (P : ι → Fin (l + 1) → Fin r → ℝ) (i : ι) (v : Fin (l + 1) → ℝ) :
    position P i v = ∑ j, v j • P i j := by
  simp [position]

/-- The equations of a moving point. -/
def equation (P : ι → Fin (l + 1) → Fin r → ℝ) (i : ι) :
    Ambient r 1 l →L[ℝ] (Fin (r + 1) → ℝ) :=
  ContinuousLinearMap.pi (Fin.lastCases
    ((ContinuousLinearMap.proj (0 : Fin 1)).comp (Ambient.simplexSum r 1 l))
    fun a => (ContinuousLinearMap.proj a).comp (ContinuousLinearMap.fst ℝ _ _) -
      ((ContinuousLinearMap.proj a).comp (position P i)).comp
        ((ContinuousLinearMap.snd ℝ (Fin 1 → ℝ) (Fin (l + 1) → ℝ)).comp
          (ContinuousLinearMap.snd ℝ (Fin r → ℝ) ((Fin 1 → ℝ) × (Fin (l + 1) → ℝ)))))

/-- The equations of a moving point, evaluated. -/
theorem equation_eq_iff (P : ι → Fin (l + 1) → Fin r → ℝ) (i : ι) (e : Ambient r 1 l) (c : ℝ) :
    equation P i e = Fin.snoc 0 c ↔ e.1 = position P i e.2.2 ∧ ∑ j, e.2.2 j = c := by
  simp [funext_iff, Fin.forall_fin_succ', equation, Ambient.simplexSum_apply, sub_eq_zero]

/-- The equations of a moving point are independent. -/
theorem equation_surjective (P : ι → Fin (l + 1) → Fin r → ℝ) (i : ι) :
    Function.Surjective (equation P i) := fun w => by
  refine ⟨(Fin.init w + position P i (Pi.single 0 (w (Fin.last r))), 0,
    Pi.single 0 (w (Fin.last r))), ?_⟩
  funext j
  refine Fin.lastCases ?_ (fun a => ?_) j
  · simp [equation, Ambient.simplexSum_apply]
  · simp [equation, Fin.init]

/-- Finitely many moving points, each times the line. -/
def points (P : ι → Fin (l + 1) → Fin r → ℝ) : Set (Total r 1 l) :=
  {x | ∃ i, x.1 = position P i x.2.2.1}

/-- The graph of moving points with numbers as framings. -/
def graph (P : ι → Fin (l + 1) → Fin r → ℝ) (c : ι → ExtSimplex l → ℝ) : Set (LineGraph l) :=
  {z | ∃ i, z.1.1.1 = extendZero r (position P i (graphParam z).1) ∧ z.1.2.1 = 0 ∧
    z.2 = value (c i (graphParam z) * z.1.2.2 0)}

variable [Finite ι] {P : ι → Fin (l + 1) → Fin r → ℝ}

/-- Near one of the moving points they are cut out by the equations of that point. -/
theorem exists_cut (hP : ∀ s : ExtSimplex l, Function.Injective fun i => position P i s.1)
    {x : Total r 1 l} {i : ι} (hx : x.1 = position P i x.2.2.1) :
    ∃ U : Set (Ambient r 1 l), IsOpen U ∧ x.toAmbient ∈ U ∧
      Total.toAmbient '' points P ∩ U = {e | equation P i e = Fin.snoc 0 1} ∩ U ∧
      ∀ y : Total r 1 l, y.toAmbient ∈ U → ∀ i', y.1 = position P i' y.2.2.1 → i' = i := by
  refine ⟨⋂ i', {e | i' ≠ i → e.1 ≠ position P i' e.2.2}, isOpen_iInter_of_finite fun i' => ?_,
    mem_iInter.2 fun i' hne h => hne (hP x.2.2 (h.symm.trans hx)), ?_, ?_⟩
  · by_cases h : i' = i
    · simp [h]
    · simp only [ne_eq, h, not_false_eq_true, forall_true_left]
      exact isOpen_ne_fun continuous_fst
        ((position P i').continuous.comp (continuous_snd.comp continuous_snd))
  · ext e
    constructor
    · rintro ⟨⟨y, ⟨i', hi'⟩, rfl⟩, hyU⟩
      have h : i' = i := by
        by_contra h
        exact mem_iInter.1 hyU i' h hi'
      exact ⟨(equation_eq_iff _ _ _ _).2 ⟨h ▸ hi', y.2.2.2⟩, hyU⟩
    · rintro ⟨he, heU⟩
      obtain ⟨h1, h2⟩ := (equation_eq_iff _ _ _ _).1 he
      exact ⟨⟨(e.1, e.2.1, ⟨e.2.2, h2⟩), ⟨i, h1⟩, rfl⟩, heU⟩
  · intro y hy i' hi'
    by_contra h
    exact mem_iInter.1 hy i' h hi'

/-- Moving points form a family of one-manifolds. -/
theorem isFamily_points (hP : ∀ s : ExtSimplex l, Function.Injective fun i => position P i s.1) :
    IsFamily 1 univ (points P : Set (Total r 1 l)) := by
  refine ⟨fun _ _ => trivial, fun K _ hK => ?_, fun x ⟨i, hx⟩ => ?_⟩
  · have h : points P ∩ Prod.snd ⁻¹' K =
        ⋃ i, (fun q : (Fin 1 → ℝ) × ExtSimplex l =>
          ((position P i q.2.1, q) : Total r 1 l)) '' K := by
      ext x
      simp only [mem_inter_iff, mem_iUnion, mem_image, mem_preimage]
      constructor
      · rintro ⟨⟨i, hi⟩, hxK⟩
        exact ⟨i, x.2, hxK, Prod.ext hi.symm rfl⟩
      · rintro ⟨i, q, hq, rfl⟩
        exact ⟨⟨i, rfl⟩, hq⟩
    rw [h]
    exact isCompact_iUnion fun i => hK.image (((position P i).continuous.comp
      (continuous_subtype_val.comp continuous_snd)).prodMk continuous_id)
  · obtain ⟨U, hU, hxU, hM, -⟩ := exists_cut hP hx
    refine isSubmersiveOnAt_affine _ _ (equation_surjective P i) ?_ hU hxU hM _ _
      ((equation_eq_iff _ _ _ _).2 ⟨hx, x.2.2.2⟩) (fun e he => ?_) fun w hw => ?_
    · rw [finrank_ambient]; omega
    · have h0 : (0 : Fin (r + 1) → ℝ) = Fin.snoc (0 : Fin r → ℝ) 0 := by
        ext j; refine Fin.lastCases ?_ (fun a => ?_) j <;> simp
      rw [h0, equation_eq_iff] at he
      exact (mem_simplexDirection _).2 he.2
    · refine ⟨(position P i w, 0, w), ?_, rfl⟩
      have h0 : (0 : Fin (r + 1) → ℝ) = Fin.snoc (0 : Fin r → ℝ) 0 := by
        ext j; refine Fin.lastCases ?_ (fun a => ?_) j <;> simp
      rw [h0, equation_eq_iff]
      exact ⟨rfl, (mem_simplexDirection _).1 hw⟩

/-- The vertical vectors along moving points are those in the direction of time. -/
theorem mem_verticalSpace_points
    (hP : ∀ s : ExtSimplex l, Function.Injective fun i => position P i s.1)
    {x : Total r 1 l} (hx : x ∈ points P) (v : (Fin r → ℝ) × (Fin 1 → ℝ)) :
    v ∈ verticalSpace (points P) x ↔ v.1 = 0 := by
  obtain ⟨i, hx⟩ := hx
  obtain ⟨U, hU, hxU, hM, -⟩ := exists_cut hP hx
  change _ ∈ tangentSpace _ _ ↔ _
  rw [tangentSpace_eq_ker (isLocalEquation_affine _ _ (equation_surjective P i) hU hxU hM)
    ⟨x, ⟨i, hx⟩, rfl⟩, fderiv_clm_sub_const, LinearMap.mem_ker]
  have h0 : (0 : Fin (r + 1) → ℝ) = Fin.snoc (0 : Fin r → ℝ) 0 := by
    ext j; refine Fin.lastCases ?_ (fun a => ?_) j <;> simp
  change equation P i ((v.1, v.2, 0) : Ambient r 1 l) = 0 ↔ _
  rw [h0, equation_eq_iff]
  simp

/-- Moving points with non-zero continuous numbers form a structured family. -/
theorem isStructuredFamily_graph
    (hP : ∀ s : ExtSimplex l, Function.Injective fun i => position P i s.1)
    {c : ι → ExtSimplex l → ℝ} (hc : ∀ i, Continuous (c i)) (hc0 : ∀ i s, c i s ≠ 0) :
    IsStructuredFamily (EuclideanSpace ℝ (Fin 1)) FramingBundle 1 univ (graph P c) := by
  have hex : ∀ q : verticalBundle (points P), ∃ i, q.1.1.1 = position P i q.1.1.2.2.1 :=
    fun q => q.2.1
  choose idx hidx using hex
  let f : verticalBundle (points P) → TotalSpace (EuclideanSpace ℝ (Fin 1)) FramingBundle :=
    fun q => value (c (idx q) q.1.1.2.2 * q.1.2.2 0)
  have huniq : ∀ (q : verticalBundle (points P)) (i : ι), q.1.1.1 = position P i q.1.1.2.2.1 →
      idx q = i := fun q i hi => hP q.1.1.2.2 ((hidx q).symm.trans hi)
  have hz0 : extendZero r 0 = 0 := funext fun j => by simp [extendZero]
  refine IsStructuredFamily.of_isFamily (f := f) (isFamily_points hP) ⟨?_, fun x => ?_⟩ ?_
  · refine continuous_iff_continuousAt.2 fun q => ?_
    obtain ⟨U, hU, hqU, -, hUi⟩ := exists_cut hP (hidx q)
    have hcont : Continuous fun q' : verticalBundle (points P) =>
        value (c (idx q) q'.1.1.2.2 * q'.1.2.2 0) :=
      continuous_value.comp (((hc _).comp (continuous_snd.comp (continuous_snd.comp
        (continuous_fst.comp continuous_subtype_val)))).mul ((continuous_apply 0).comp
          (continuous_snd.comp (continuous_snd.comp continuous_subtype_val))))
    refine hcont.continuousAt.congr ?_
    filter_upwards [(hU.preimage (Total.continuous_toAmbient.comp
      (continuous_fst.comp continuous_subtype_val))).mem_nhds hqU] with q' hq'
    simp only [f, hUi _ hq' (idx q') (hidx q')]
  · obtain ⟨i, hi⟩ := x.2
    let L : verticalSpace (points P) x.1 ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 1) :=
      { toFun := fun v => WithLp.toLp 2 fun _ => c i x.1.2.2 * v.1.2 0
        map_add' := fun v w => by ext; simp [mul_add]
        map_smul' := fun a v => by ext; simp; ring
        invFun := fun w => ⟨(0, fun _ => w 0 / c i x.1.2.2),
          (mem_verticalSpace_points hP x.2 _).2 rfl⟩
        left_inv := fun v => Subtype.ext
          (Prod.ext ((mem_verticalSpace_points hP x.2 _).1 v.2).symm (funext fun j => by
            rw [Fin.fin_one_eq_zero j]
            simp [hc0]))
        right_inv := fun w => by
          ext j
          rw [Fin.fin_one_eq_zero j]
          simp [mul_div_cancel₀ _ (hc0 i x.1.2.2)] }
    refine ⟨PUnit.unit, L, fun v => ?_⟩
    change value _ = value _
    rw [huniq ⟨(x.1, v.1), x.2, v.2⟩ i hi]
  · ext z
    constructor
    · rintro ⟨q, rfl⟩
      refine ⟨idx q, congrArg (extendZero r) (hidx q), ?_, rfl⟩
      change extendZero r q.1.2.1 = 0
      rw [(mem_verticalSpace_points hP q.2.1 _).1 q.2.2, hz0]
    · rintro ⟨i, h1, h2, h3⟩
      let x : Total r 1 l := (position P i (graphParam z).1, z.1.1.2)
      have hx : x ∈ points P := ⟨i, rfl⟩
      let q : verticalBundle (points P) :=
        ⟨(x, (0, z.1.2.2)), hx, (mem_verticalSpace_points hP hx _).2 rfl⟩
      refine ⟨q, Prod.ext (Prod.ext (Prod.ext h1.symm rfl) (Prod.ext (hz0.trans h2.symm) rfl)) ?_⟩
      change value (c (idx q) (graphParam z) * z.1.2.2 0) = z.2
      rw [huniq q i rfl]
      exact h3.symm

/-- The family of objects of moving points. -/
def object (time : ExtSimplex l → ℝ) (htime : ExtSimplex.IsSmooth time)
    (hP : ∀ s : ExtSimplex l, Function.Injective fun i => position P i s.1)
    (c : ι → ExtSimplex l → ℝ) (hc : ∀ i, Continuous (c i)) (hc0 : ∀ i s, c i s ≠ 0) :
    FramedObj l where
  time := time
  isSmooth_time := htime
  cylinder := graph P c
  translate_mem _ _ hz := hz
  isFamily := isStructuredFamily_graph hP hc hc0

/-- An object over the point given by finitely many distinct points and non-zero numbers. -/
def atPoint (t : ℝ) (p : ι → Fin r → ℝ) (hp : Function.Injective p) (c : ι → ℝ)
    (hc : ∀ i, c i ≠ 0) : FramedObj 0 :=
  object (P := fun i _ => p i) (fun _ => t) ⟨fun _ => t, contDiff_const, fun _ => rfl⟩
    (fun s i j h => hp (by
      have hs : s.1 0 = 1 := by simpa using s.2
      simpa [position_apply, hs] using h))
    (fun i _ => c i) (fun _ => continuous_const) fun i _ => hc i

omit [Finite ι] in
/-- Over the point a point does not move. -/
theorem position_zero (p : ι → Fin r → ℝ) (i : ι) (s : ExtSimplex 0) :
    position (fun i _ => p i) i s.1 = p i := by
  have hs : s.1 0 = 1 := by simpa using s.2
  simp [position_apply, hs]

/-- Membership in an object over the point. -/
theorem mem_atPoint (t : ℝ) (p : ι → Fin r → ℝ) (hp : Function.Injective p) (c : ι → ℝ)
    (hc : ∀ i, c i ≠ 0) (z : LineGraph 0) :
    z ∈ (atPoint t p hp c hc).cylinder ↔
      ∃ i, z.1.1.1 = extendZero r (p i) ∧ z.1.2.1 = 0 ∧ z.2 = value (c i * z.1.2.2 0) := by
  change (∃ i, _) ↔ _
  simp only [position_zero]

/-- Objects over the point with the same time and the same points and numbers, up to renaming
them and adding zero coordinates, are equal. -/
theorem atPoint_congr {t : ℝ} {ι' : Type} [Finite ι'] {r' : ℕ} {p : ι → Fin r → ℝ}
    {hp : Function.Injective p} {c : ι → ℝ} {hc : ∀ i, c i ≠ 0} {p' : ι' → Fin r' → ℝ}
    {hp' : Function.Injective p'} {c' : ι' → ℝ} {hc' : ∀ i, c' i ≠ 0} (e : ι ≃ ι')
    (he : ∀ i, extendZero r' (p' (e i)) = extendZero r (p i)) (hce : ∀ i, c' (e i) = c i) :
    atPoint t p hp c hc = atPoint t p' hp' c' hc' := by
  refine CobObj.ext rfl (Set.ext fun z => ?_)
  rw [mem_atPoint, mem_atPoint, ← e.exists_congr_right (q := fun j => z.1.1.1 =
    extendZero r' (p' j) ∧ z.1.2.1 = 0 ∧ z.2 = value (c' j * z.1.2.2 0))]
  simp only [he, hce]

/-- Pulled back to a vertex, moving points are fixed points. -/
theorem pullback_object (time : ExtSimplex 1 → ℝ) (htime : ExtSimplex.IsSmooth time)
    {P : ι → Fin 2 → Fin r → ℝ}
    (hP : ∀ s : ExtSimplex 1, Function.Injective fun i => position P i s.1)
    (c : ι → ExtSimplex 1 → ℝ) (hc : ∀ i, Continuous (c i)) (hc0 : ∀ i s, c i s ≠ 0) (j : Fin 2)
    (hp : Function.Injective fun i => P i j) :
    (object time htime hP c hc hc0).pullback (fun _ : Fin 1 => j) =
      atPoint (time (ExtSimplex.vertex j)) (fun i => P i j) hp
        (fun i => c i (ExtSimplex.vertex j)) fun i => hc0 i _ := by
  have hmap : ∀ s : ExtSimplex 0, ExtSimplex.map (fun _ : Fin 1 => j) s = ExtSimplex.vertex j := by
    intro s
    have hs : s.1 0 = 1 := by simpa using s.2
    refine Subtype.ext (funext fun a => ?_)
    fin_cases a <;> fin_cases j <;>
      simp [ExtSimplex.map, ExtSimplex.pushforward, ExtSimplex.vertex, hs]
  refine CobObj.ext (funext fun s => congrArg time (hmap s)) (Set.ext fun z => ?_)
  rw [mem_atPoint]
  change GraphInf.map (fun _ : Fin 1 => j) z ∈ graph P c ↔ _
  refine exists_congr fun i => ?_
  have hpos : position P i (ExtSimplex.vertex j).1 = P i j := by
    simp [position_apply, ExtSimplex.vertex, Pi.single_apply]
  change (z.1.1.1 = extendZero r (position P i (ExtSimplex.map _ (graphParam z)).1) ∧ z.1.2.1 = 0 ∧
    z.2 = value (c i (ExtSimplex.map _ (graphParam z)) * z.1.2.2 0)) ↔ _
  rw [hmap, hpos]

/-- The signed number of finitely many points. -/
def total [Fintype ι] (c : ι → ℝ) : ℤ :=
  ((Finset.univ.filter fun i => 0 < c i).card : ℤ) - (Finset.univ.filter fun i => c i < 0).card

/-- The signed count of fixed points is their signed number. -/
theorem signedCount_atPoint [Fintype ι] (t : ℝ) (p : ι → Fin r → ℝ) (hp : Function.Injective p)
    (c : ι → ℝ) (hc : ∀ i, c i ≠ 0) :
    GraphInf.signedCount (atPoint t p hp c hc).cylinder 0 (ExtSimplex.vertex 0) = total c := by
  let y : ι → TotalInf 1 0 := fun i => (extendZero r (p i), fun _ => 0, ExtSimplex.vertex 0)
  have hy : Function.Injective y := fun i j h =>
    hp (extendZero_injective r (congrArg Prod.fst h))
  have h : ∀ b, GraphInf.signedPoints (atPoint t p hp c hc).cylinder 0 (ExtSimplex.vertex 0) b =
      y '' {i | HasSign b (c i)} := by
    intro b
    ext w
    constructor
    · rintro ⟨ht, hs, z, hz, rfl, hsign⟩
      obtain ⟨i, h1, h2, h3⟩ := (mem_atPoint _ _ _ _ _ _).1 hz
      have hsign' : HasSign b (z.1.2.2 0 * (c i * z.1.2.2 0)) := by
        have e : LineGraph.product z = z.1.2.2 0 * (c i * z.1.2.2 0) := by
          rw [LineGraph.product, h3]
          rfl
        rwa [← e]
      refine ⟨i, ?_, Prod.ext h1.symm (Prod.ext (funext fun j => ?_) hs.symm)⟩
      · rw [show z.1.2.2 0 * (c i * z.1.2.2 0) = c i * (z.1.2.2 0 * z.1.2.2 0) by ring] at hsign'
        cases b
        · exact neg_of_mul_neg_left hsign' (mul_self_nonneg _)
        · exact pos_of_mul_pos_left hsign' (mul_self_nonneg _)
      · rw [Fin.fin_one_eq_zero j]; exact ht.symm
    · rintro ⟨i, hi, rfl⟩
      refine ⟨rfl, rfl, ((y i, ((0 : ℕ → ℝ), fun _ => (1 : ℝ))), value (c i)), ?_, rfl, ?_⟩
      · exact (mem_atPoint _ _ _ _ _ _).2 ⟨i, rfl, rfl, by rw [mul_one]⟩
      · show HasSign b (1 * c i)
        rwa [one_mul]
  rw [GraphInf.signedCount, h, h, Set.ncard_image_of_injective _ hy,
    Set.ncard_image_of_injective _ hy, total]
  simp [HasSign, ← Set.ncard_coe_finset, Finset.coe_filter]

omit [Finite ι] in
/-- The straight path between two arrangements through further coordinates keeps the points
apart. -/
theorem injective_position_append {R N : ℕ} {p : ι → Fin R → ℝ} {q : ι → Fin N → ℝ}
    (hp : Function.Injective p) (hq : Function.Injective q) (s : ExtSimplex 1) :
    Function.Injective fun i => position
      (fun i => ![Fin.append (p i) (0 : Fin N → ℝ), Fin.append (0 : Fin R → ℝ) (q i)]) i s.1 := by
  intro i j h
  simp only [position_apply] at h
  by_cases h1 : s.1 1 = 0
  · have h0 : s.1 0 = 1 := by
      have := s.2
      rw [Fin.sum_univ_two, h1, add_zero] at this
      exact this
    refine hp (funext fun a => ?_)
    have := congrFun h (Fin.castAdd N a)
    simpa [h0, h1] using this
  · refine hq (funext fun a => ?_)
    have := congrFun h (Fin.natAdd R a)
    simpa [h1] using this

/-- Appending zeros does not change the extension by zero. -/
theorem extendZero_append_zero {R N : ℕ} (v : Fin R → ℝ) :
    extendZero (R + N) (Fin.append v (0 : Fin N → ℝ)) = extendZero R v := by
  funext m
  simp only [extendZero]
  by_cases h : m < R
  · rw [dif_pos h, dif_pos (Nat.lt_add_right N h)]
    exact Fin.append_left v (0 : Fin N → ℝ) ⟨m, h⟩
  · rw [dif_neg h]
    split
    · next h' =>
      have e : (⟨m, h'⟩ : Fin (R + N)) = Fin.natAdd R ⟨m - R, by omega⟩ :=
        Fin.ext (by simp; omega)
      rw [e, Fin.append_right]
      rfl
    · rfl

/-- A vector written with more coordinates has the same extension by zero. -/
theorem extendZero_restrict {r R : ℕ} (h : r ≤ R) (v : Fin r → ℝ) :
    extendZero R (fun a : Fin R => extendZero r v a) = extendZero r v := by
  funext m
  simp only [extendZero]
  by_cases h1 : m < r
  · rw [dif_pos (show m < R by omega)]
  · rw [dif_neg h1]
    split <;> rfl

/-- A real number as a continuous path between two numbers of the same sign. -/
theorem exists_sign_path {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (hab : 0 < a ↔ 0 < b) :
    ∃ c : ExtSimplex 1 → ℝ, Continuous c ∧ (∀ s, c s ≠ 0) ∧ c (ExtSimplex.vertex 0) = a ∧
      c (ExtSimplex.vertex 1) = b := by
  refine ⟨fun s => a * Real.exp (s.1 1 * Real.log (b / a)),
    continuous_const.mul (Real.continuous_exp.comp
      (((continuous_apply 1).comp continuous_subtype_val).mul continuous_const)),
    fun s => mul_ne_zero ha (Real.exp_pos _).ne', by simp [ExtSimplex.vertex], ?_⟩
  have hpos : 0 < b / a := by
    rcases lt_or_gt_of_ne ha with h | h
    · exact div_pos_of_neg_of_neg (lt_of_le_of_ne (not_lt.1 (mt hab.2 h.not_gt)) hb) h
    · exact div_pos (hab.1 h) h
  simp [ExtSimplex.vertex, Real.exp_log hpos]
  field_simp

/-- A time moving linearly between two numbers. -/
theorem isSmooth_linear (a b : ℝ) :
    ExtSimplex.IsSmooth fun s : ExtSimplex 1 => a * s.1 0 + b * s.1 1 :=
  ⟨fun x => a * x 0 + b * x 1, (contDiff_const.mul (contDiff_apply ℝ ℝ 0)).add
    (contDiff_const.mul (contDiff_apply ℝ ℝ 1)), fun _ => rfl⟩

/-- **Points with the same signs can be moved onto each other**, whatever their positions, times
and numbers. -/
theorem component_atPoint_eq {r' : ℕ} {t t' : ℝ} {p : ι → Fin r → ℝ} {hp : Function.Injective p}
    {c : ι → ℝ} {hc : ∀ i, c i ≠ 0} {p' : ι → Fin r' → ℝ} {hp' : Function.Injective p'}
    {c' : ι → ℝ} {hc' : ∀ i, c' i ≠ 0} (hsign : ∀ i, 0 < c i ↔ 0 < c' i) :
    (atPoint t p hp c hc).component = (atPoint t' p' hp' c' hc').component := by
  let R := max r r'
  let P : ι → Fin R → ℝ := fun i a => extendZero r (p i) a
  let P' : ι → Fin R → ℝ := fun i a => extendZero r' (p' i) a
  have hP : ∀ i, extendZero R (P i) = extendZero r (p i) := fun i =>
    extendZero_restrict (le_max_left _ _) _
  have hP' : ∀ i, extendZero R (P' i) = extendZero r' (p' i) := fun i =>
    extendZero_restrict (le_max_right _ _) _
  have hPi : Function.Injective P := fun i j h =>
    hp (extendZero_injective r (by rw [← hP, ← hP, h]))
  have hPi' : Function.Injective P' := fun i j h =>
    hp' (extendZero_injective r' (by rw [← hP', ← hP', h]))
  have hfar : Function.Injective fun i => Fin.append (0 : Fin R → ℝ) (P' i) := fun i j h =>
    hPi' (funext fun a => by
      have := congrFun h (Fin.natAdd R a)
      dsimp only at this
      rwa [Fin.append_right, Fin.append_right] at this)
  have key : ∀ (τ : ℝ) (Q : ι → Fin R → ℝ) (hQ : Function.Injective Q) (a : ι → ℝ)
      (ha : ∀ i, a i ≠ 0), (∀ i, 0 < a i ↔ 0 < c' i) →
      (atPoint τ Q hQ a ha).component =
        (atPoint t' (fun i => Fin.append (0 : Fin R → ℝ) (P' i)) hfar c' hc').component := by
    intro τ Q hQ a ha hs
    choose g hg hg0 hga hgb using fun i => exists_sign_path (ha i) (hc' i) (hs i)
    have hinj : ∀ j : Fin 2, Function.Injective fun i =>
        (![Fin.append (Q i) (0 : Fin R → ℝ), Fin.append (0 : Fin R → ℝ) (P' i)] :
          Fin 2 → Fin (R + R) → ℝ) j := by
      intro j
      fin_cases j
      · intro i i' h
        exact hQ (funext fun b => by simpa using congrFun h (Fin.castAdd R b))
      · exact hfar
    have hpath := injective_position_append hQ hPi'
    let A := object (fun s : ExtSimplex 1 => τ * s.1 0 + t' * s.1 1) (isSmooth_linear τ t') hpath
      g hg hg0
    have h0 : A.pullback (fun _ : Fin 1 => 0) = atPoint τ Q hQ a ha := by
      rw [pullback_object _ _ hpath g hg hg0 0 (hinj 0)]
      refine CobObj.ext (funext fun _ => ?_) (Set.ext fun z => ?_)
      · show τ * _ + t' * _ = τ
        simp [ExtSimplex.vertex]
      · simp only [mem_atPoint, Matrix.cons_val_zero, extendZero_append_zero, hga]
    have h1 : A.pullback (fun _ : Fin 1 => 1) =
        atPoint t' (fun i => Fin.append (0 : Fin R → ℝ) (P' i)) hfar c' hc' := by
      rw [pullback_object _ _ hpath g hg hg0 1 (hinj 1)]
      refine CobObj.ext (funext fun _ => ?_) (Set.ext fun z => ?_)
      · show τ * _ + t' * _ = t'
        simp [ExtSimplex.vertex]
      · simp only [mem_atPoint, Matrix.cons_val_one, Matrix.cons_val_zero, hgb]
    exact (congrArg CobObj.component h0).symm.trans
      ((component_eq_of_hom (𝟙 A)).trans (congrArg CobObj.component h1))
  calc (atPoint t p hp c hc).component
      = (atPoint t P hPi c hc).component :=
        congrArg CobObj.component (atPoint_congr (Equiv.refl ι) hP fun _ => rfl)
    _ = (atPoint t' P' hPi' c' hc').component :=
        (key t P hPi c hc hsign).trans (key t' P' hPi' c' hc' fun _ => Iff.rfl).symm
    _ = (atPoint t' p' hp' c' hc').component :=
        (congrArg CobObj.component (atPoint_congr (Equiv.refl ι) hP' fun _ => rfl)).symm

/-- The numbers of the two opposite points at the end of the arc. -/
def pairNumber : Fin 2 → ℝ :=
  ![2, -2]

/-- The numbers of the pair are not zero. -/
theorem pairNumber_ne_zero (a : Fin 2) : pairNumber a ≠ 0 := by
  fin_cases a <;> simp [pairNumber]

/-- **An arc removes two opposite points.** -/
theorem component_cancel (c : ι → ℝ) (hc : ∀ i, c i ≠ 0) (hcj : ∀ j, Sum.elim c pairNumber j ≠ 0)
    (n : ι → ℕ)
    (hP : Function.Injective fun i => (![0, (n i : ℝ) + 1] : Fin 2 → ℝ))
    (hQ : Function.Injective (Sum.elim (fun i => (![0, (n i : ℝ) + 1] : Fin 2 → ℝ))
      ![![1, 0], ![-1, 0]])) :
    (atPoint 0 (fun i => ![0, (n i : ℝ) + 1]) hP c hc).component =
      (atPoint 1 _ hQ (Sum.elim c pairNumber) hcj).component := by
  set A := atPoint 0 (fun i => ![0, (n i : ℝ) + 1]) hP c hc with hA
  set B := atPoint 1 _ hQ (Sum.elim c pairNumber) hcj with hB
  let Φ : TotalSpace (Fin 1 → ℝ) (Bundle.Trivial PUnit.{1} (Fin 1 → ℝ)) →
      TotalSpace (EuclideanSpace ℝ (Fin 1)) FramingBundle := fun e => value (e.2 0)
  have hΦ : Continuous Φ := continuous_value.comp ((continuous_apply 0).comp
    (continuous_snd.comp (Bundle.Trivial.homeomorphProd PUnit.{1} (Fin 1 → ℝ)).continuous))
  have hΦL : ∀ x : PUnit.{1}, ∃ (b : PUnit.{1}) (L : (Fin 1 → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 1)),
      ∀ v, Φ (TotalSpace.mk' (Fin 1 → ℝ) x v) = TotalSpace.mk' _ b (L v) := fun x =>
    ⟨PUnit.unit, (WithLp.linearEquiv 2 ℝ (Fin 1 → ℝ)).symm, fun v => by
      refine congrArg (TotalSpace.mk PUnit.unit) (congrArg (WithLp.toLp 2) (funext fun i => ?_))
      rw [Fin.fin_one_eq_zero i]⟩
  let cap : Set (LineGraph 0) := changeValue Φ '' planeCurveGraph capProfile
  have hcap : IsStructuredFamily (EuclideanSpace ℝ (Fin 1)) FramingBundle 1 univ cap :=
    (isStructuredFamily_planeCurveGraph contDiff_capProfile deriv_capProfile_ne_zero).changeValue
      hΦ hΦL
  have hone : ∀ v : ℝ, extendZero 1 (fun _ => v) = extendZero 2 ![v, 0] :=
    fun v => funext fun m => by
    rcases m with _ | _ | m <;> simp [extendZero]
  have hmem : ∀ z : LineGraph 0, z ∈ cap ↔ ∃ v a b : ℝ, v ^ 2 = capProfile (graphTime z) ∧
      2 * v * a = deriv capProfile (graphTime z) * b ∧ z.1.1.1 = extendZero 2 ![v, 0] ∧
      z.1.2.1 = extendZero 1 (fun _ => a) ∧ z.1.2.2 = (fun _ => b) ∧
      z.2 = value (2 * v * b + deriv capProfile (graphTime z) * a) := by
    intro z
    constructor
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨v, a, b, h1, h2, h3, h4, h5, h6⟩ :=
        (mem_planeCurveGraph contDiff_capProfile deriv_capProfile_ne_zero y).1 hy
      exact ⟨v, a, b, h1, h2, h3.trans (hone v), h4, h5, by
        show value (y.2.2 0) = _
        rw [h6]
        rfl⟩
    · rintro ⟨v, a, b, h1, h2, h3, h4, h5, h6⟩
      refine ⟨(z.1, TotalSpace.mk PUnit.unit fun _ =>
          2 * v * b + deriv capProfile (graphTime z) * a),
        (mem_planeCurveGraph contDiff_capProfile deriv_capProfile_ne_zero _).2
          ⟨v, a, b, h1, h2, h3.trans (hone v).symm, h4, h5, rfl⟩, Prod.ext rfl h6.symm⟩
  have hdis : ∀ z ∈ cap, ∀ z' ∈ A.cylinder, z.1.1 ≠ z'.1.1 := by
    intro z hz z' hz' h
    obtain ⟨v, a, b, -, -, h3, -⟩ := (hmem z).1 hz
    obtain ⟨i, h1, -⟩ := (mem_atPoint _ _ _ _ _ _).1 hz'
    have := congrFun (h3.symm.trans ((congrArg Prod.fst h).trans h1)) 1
    simp [extendZero] at this
    linarith [(n i).cast_nonneg (α := ℝ)]
  have hU : IsStructuredFamily (EuclideanSpace ℝ (Fin 1)) FramingBundle 1 univ
      (cap ∪ A.cylinder) := hcap.union_disjoint A.isFamily hdis
  let W : Bordism A B :=
    { graph := (cap ∪ A.cylinder) ∩ {z | 0 ≤ graphTime z ∧ graphTime z ≤ 1}
      time_lt := fun _ => one_pos
      time_le_graphTime := fun _ hz => hz.2.1
      graphTime_le_time := fun _ hz => hz.2.2
      collar_left := ⟨fun _ => 1 / 4, continuous_const, fun _ => by norm_num, fun z h1 h2 => by
        change 0 ≤ graphTime z at h1
        change graphTime z < 0 + 1 / 4 at h2
        refine ⟨fun h => h.1.resolve_left fun h' => ?_, fun h => ⟨.inr h, h1, by linarith⟩⟩
        obtain ⟨v, a, b, hv, -⟩ := (hmem z).1 h'
        rw [capProfile_of_le (by linarith)] at hv
        nlinarith [sq_nonneg v]⟩
      collar_right := ⟨fun _ => 1 / 4, continuous_const, fun _ => by norm_num, fun z h1 h2 => by
        change graphTime z ≤ 1 at h1
        change 1 - 1 / 4 < graphTime z at h2
        have ht : 3 / 4 < graphTime z := by linarith
        rw [hB, mem_atPoint]
        simp only [Set.mem_inter_iff, Set.mem_union, hmem, hA, mem_atPoint, Sum.exists,
          Sum.elim_inl, Sum.elim_inr, Fin.exists_fin_two, capProfile_of_ge ht.le,
          deriv_capProfile_of_gt ht, zero_mul, add_zero, sq_eq_one_iff]
        have hz0 : extendZero 1 (fun _ => (0 : ℝ)) = 0 := funext fun m => by simp [extendZero]
        constructor
        · rintro ⟨⟨v, a, b, hv, hab, e1, e2, e3, e4⟩ | h, -⟩
          · obtain rfl : a = 0 := by rcases hv with rfl | rfl <;> linarith
            refine .inr ?_
            rcases hv with rfl | rfl
            · exact .inl ⟨by simpa using e1, e2.trans hz0, by simpa [pairNumber, e3] using e4⟩
            · exact .inr ⟨by simpa using e1, e2.trans hz0, by simpa [pairNumber, e3] using e4⟩
          · exact .inl h
        · intro h
          refine ⟨?_, ⟨by linarith, h1⟩⟩
          rcases h with h | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩
          · exact .inr h
          · exact .inl ⟨1, 0, z.1.2.2 0, .inl rfl, mul_zero _, by simpa using e1,
              e2.trans hz0.symm, funext fun i => congrArg z.1.2.2 (Subsingleton.elim i 0),
              by simpa [pairNumber] using e3⟩
          · exact .inl ⟨-1, 0, z.1.2.2 0, .inr rfl, mul_zero _, by simpa using e1,
              e2.trans hz0.symm, funext fun i => congrArg z.1.2.2 (Subsingleton.elim i 0),
              by simpa [pairNumber] using e3⟩⟩
      isFamily := by
        have h := hU.restrict (isOpen_timeSlab (a := A.time) (b := B.time) continuous_const
          continuous_const) (Set.subset_univ _)
        convert h using 1
        ext z
        exact ⟨fun hz => ⟨hz.1.1, hz.2⟩, fun hz => ⟨⟨hz.1, hz.2.1.le, hz.2.2.le⟩, hz.2⟩⟩ }
  exact component_eq_of_bordism W

/-- The integer places on the first axis are different. -/
theorem injective_axis (n : ℕ) :
    Function.Injective fun (i : Fin n) (_ : Fin 1) => ((i : ℕ) : ℝ) :=
  fun _ _ h => Fin.ext (Nat.cast_injective (congrFun h 0 :))

/-- The object of finitely many points on the first axis at integer places. -/
def onAxis (n : ℕ) (c : Fin n → ℝ) (hc : ∀ i, c i ≠ 0) : FramedObj 0 :=
  atPoint (ι := Fin n) 0 (fun (i : Fin n) (_ : Fin 1) => ((i : ℕ) : ℝ)) (injective_axis n) c hc

/-- The standard numbers are not zero. -/
theorem standard_ne_zero (z : ℤ) (_ : Fin z.natAbs) : (if 0 ≤ z then (1 : ℝ) else -1) ≠ 0 := by
  split <;> norm_num

/-- The standard object of a given signed number: so many points of that sign. -/
def standard (z : ℤ) : FramedObj 0 :=
  onAxis z.natAbs (fun _ => if 0 ≤ z then 1 else -1) (standard_ne_zero z)

/-- The signed count of the standard object. -/
theorem signedCount_standard (z : ℤ) :
    GraphInf.signedCount (standard z).cylinder 0 (ExtSimplex.vertex 0) = z := by
  refine Eq.trans (b := total fun _ : Fin z.natAbs => if 0 ≤ z then (1 : ℝ) else -1)
    (signedCount_atPoint 0 _ (injective_axis _) _ (standard_ne_zero z)) ?_
  rw [total]
  split_ifs with h
  · simp [abs_of_nonneg h]
  · simp [abs_of_neg (not_le.1 h)]

omit [Finite ι] in
/-- **Points are joined to the standard object of their signed number.** -/
theorem component_eq_standard : ∀ (n : ℕ) (ι : Type) [Fintype ι], Fintype.card ι = n →
    ∀ (r : ℕ) (t : ℝ) (p : ι → Fin r → ℝ) (hp : Function.Injective p) (c : ι → ℝ)
      (hc : ∀ i, c i ≠ 0), (atPoint t p hp c hc).component = (standard (total c)).component := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro ι _ hn r t p hp c hc
  by_cases hboth : ∃ i j, 0 < c i ∧ c j < 0
  · obtain ⟨i, j, hi, hj⟩ := hboth
    have hij : i ≠ j := fun h => by subst h; linarith
    let pick : Fin 2 → ι := ![i, j]
    let e : {k : ι // k ≠ i ∧ k ≠ j} ⊕ Fin 2 ≃ ι := Equiv.ofBijective (Sum.elim (fun k => k.1) pick)
      ⟨Function.Injective.sumElim Subtype.val_injective
        (fun a b h => by fin_cases a <;> fin_cases b <;> simp_all [pick, eq_comm])
        (fun k a h => by fin_cases a <;> simp_all [pick, k.2.1, k.2.2]),
      fun k => if h : k = i then ⟨.inr 0, by simp [pick, h]⟩ else
        if h' : k = j then ⟨.inr 1, by simp [pick, h']⟩ else ⟨.inl ⟨k, h, h'⟩, rfl⟩⟩
    have he : ∀ a, e a = Sum.elim (fun k => k.1) pick a := fun _ => rfl
    let c' : {k : ι // k ≠ i ∧ k ≠ j} → ℝ := fun k => c k.1
    let m : {k : ι // k ≠ i ∧ k ≠ j} → ℕ := fun k =>
      (Fintype.equivFin {k : ι // k ≠ i ∧ k ≠ j} k : ℕ)
    have hm : Function.Injective m := fun a b h => (Fintype.equivFin _).injective (Fin.ext h)
    have hP : Function.Injective fun k => (![0, (m k : ℝ) + 1] : Fin 2 → ℝ) := fun a b h =>
      hm (by simpa using congrFun h 1)
    have hpair : Function.Injective (![![1, 0], ![-1, 0]] : Fin 2 → Fin 2 → ℝ) := fun a b h => by
      have := congrFun h 0
      fin_cases a <;> fin_cases b <;> first | rfl | norm_num at this
    have hQ : Function.Injective (Sum.elim (fun k => (![0, (m k : ℝ) + 1] : Fin 2 → ℝ))
        ![![1, 0], ![-1, 0]]) := Function.Injective.sumElim hP hpair fun a b h => by
      have := congrFun h 1
      fin_cases b <;> simp at this <;> linarith [(m a).cast_nonneg (α := ℝ)]
    have hcj : ∀ a, Sum.elim c' pairNumber a ≠ 0 := fun a => by
      cases a
      · exact hc _
      · exact pairNumber_ne_zero _
    have htot : total c = total c' := by
      simp only [total, Finset.card_filter, Nat.cast_sum]
      rw [← e.sum_comp fun k => ((if 0 < c k then 1 else 0 : ℕ) : ℤ),
        ← e.sum_comp fun k => ((if c k < 0 then 1 else 0 : ℕ) : ℤ)]
      simp only [Fintype.sum_sum_type, Fin.sum_univ_two]
      simp [he, pick, c', hi, hj, not_lt.2 hi.le, not_lt.2 hj.le]
    calc (atPoint t p hp c hc).component
        = (atPoint t (fun a => p (e a)) (hp.comp e.injective) (fun a => c (e a))
            fun a => hc _).component :=
          congrArg CobObj.component (atPoint_congr e (p' := p) (hp' := hp) (c' := c) (hc' := hc)
            (fun _ => rfl) fun _ => rfl).symm
      _ = (atPoint 1 _ hQ (Sum.elim c' pairNumber) hcj).component :=
          component_atPoint_eq fun a => by
            rcases a with k | a
            · rfl
            · fin_cases a <;> simp [he, pick, pairNumber, hi, not_lt.2 hj.le]
      _ = (atPoint 0 (fun k => ![0, (m k : ℝ) + 1]) hP c' fun k => hc _).component :=
          (component_cancel c' (fun k => hc _) hcj m hP hQ).symm
      _ = (standard (total c)).component := by
          rw [htot]
          refine ih _ ?_ _ rfl _ _ _ _ _ _
          rw [← hn, ← Fintype.card_congr e, Fintype.card_sum, Fintype.card_fin]
          omega
  · simp only [not_exists, not_and, not_lt] at hboth
    have hall : ∀ i, (0 < c i ↔ 0 ≤ total c) ∧ (c i < 0 → total c < 0) := by
      intro i
      rcases lt_or_gt_of_ne (hc i) with h | h
      · have h0 : Finset.univ.filter (fun k => 0 < c k) = ∅ :=
          Finset.filter_eq_empty_iff.2 fun k _ hk => (hboth k i hk).not_gt h
        have h1 : 0 < (Finset.univ.filter fun k => c k < 0).card :=
          Finset.card_pos.2 ⟨i, by simp [h]⟩
        have ht : total c < 0 := by simp [total, h0]; exact ⟨i, by simpa using h⟩
        exact ⟨iff_of_false h.not_gt ht.not_ge, fun _ => ht⟩
      · have h0 : Finset.univ.filter (fun k => c k < 0) = ∅ :=
          Finset.filter_eq_empty_iff.2 fun k _ hk => (hboth i k h).not_gt hk
        exact ⟨iff_of_true h (by simp [total, h0]), fun h' => absurd h' h.not_gt⟩
    have hcard : Fintype.card ι = (total c).natAbs := by
      rcases isEmpty_or_nonempty ι with hι | ⟨⟨i⟩⟩
      · simp [total]
      · rcases lt_or_gt_of_ne (hc i) with h | h
        · have hneg : ∀ k, c k < 0 := fun k => (lt_or_gt_of_ne (hc k)).resolve_right fun hk =>
            ((hall k).1.1 hk).not_gt ((hall i).2 h)
          simp [total, hneg, fun k => (hneg k).not_gt]
        · have hpos : ∀ k, 0 < c k := fun k => (hall k).1.2 ((hall i).1.1 h)
          simp [total, hpos, fun k => (hpos k).not_gt]
    let e : Fin (total c).natAbs ≃ ι := (Fintype.equivFinOfCardEq hcard).symm
    calc (atPoint t p hp c hc).component
        = (atPoint t (fun a => p (e a)) (hp.comp e.injective) (fun a => c (e a))
            fun a => hc _).component :=
          congrArg CobObj.component (atPoint_congr e (p' := p) (hp' := hp) (c' := c) (hc' := hc)
            (fun _ => rfl) fun _ => rfl).symm
      _ = (standard (total c)).component := component_atPoint_eq (hp' := injective_axis _)
          (hc' := standard_ne_zero _) fun a => by
          rw [(hall (e a)).1]
          split_ifs with h <;> simp [h]

omit [Finite ι] in
/-- **Every object over the point is a finite set of framed points.** -/
theorem exists_eq_object (A : FramedObj 0) :
    ∃ (t : ℝ) (r : ℕ) (ι : Type) (_ : Fintype ι) (p : ι → Fin r → ℝ) (hp : Function.Injective p)
      (c : ι → ℝ) (hc : ∀ i, c i ≠ 0), A = atPoint t p hp c hc := by
  obtain ⟨r, M, f, hM, ⟨-, hL⟩, hG⟩ := A.isFamily.exists_isFamily_zero
  let T : (Fin r → ℝ) × (Fin 1 → ℝ) := (0, fun _ => 1)
  let move : ℝ → Total r 1 0 → Total r 1 0 := fun a x => (x.1, fun i => x.2.1 i + a, x.2.2)
  have hshift : ∀ x ∈ M, ∀ a, move a x ∈ M := by
    intro x hx a
    obtain ⟨z, hz, hzx⟩ : x.toInf ∈ (fun z : LineGraph 0 => z.1.1) '' A.cylinder := by
      rw [← hG, image_bundleGraph]
      exact ⟨x, hx, rfl⟩
    have h : (fun z : LineGraph 0 => z.1.1) (graphTranslate a z) ∈
        (fun z : LineGraph 0 => z.1.1) '' A.cylinder :=
      mem_image_of_mem _ (A.translate_mem a z hz)
    rw [← hG, image_bundleGraph] at h
    refine Total.toInf_injective.mem_set_image.1 ?_
    convert h using 1
    change (extendZero r x.1, (fun i => x.2.1 i + a), x.2.2) =
      (z.1.1.1, (fun i => z.1.1.2.1 i + a), z.1.1.2.2)
    rw [show z.1.1 = x.toInf from hzx]
    rfl
  have hv : ∀ x ∈ M, T ∈ verticalSpace M x := fun x hx => by
    change ((0, fun _ => 1, 0) : Ambient r 1 0) ∈ tangentSpace _ _
    refine mem_tangentSpace_of_hasDerivAt
      (γ := fun a : ℝ => ((x.1, (fun i => x.2.1 i + a), x.2.2.1) : Ambient r 1 0)) ?_ (by
        simp [Total.toAmbient]) (Filter.Eventually.of_forall fun a => ⟨_, hshift x hx a, rfl⟩)
    exact (hasDerivAt_const 0 x.1).prodMk
      ((hasDerivAt_pi.2 fun i => (hasDerivAt_id 0).const_add (x.2.1 i)).prodMk
        (hasDerivAt_const 0 _))
  have hline : ∀ x ∈ M, ∀ w, w ∈ verticalSpace M x ↔ w.1 = 0 := by
    intro x hx
    have hT : (T : (Fin r → ℝ) × (Fin 1 → ℝ)) ≠ 0 := fun h =>
      one_ne_zero (α := ℝ) (congrFun (congrArg Prod.snd h) 0)
    have h1 : Module.finrank ℝ (verticalSpace M x) = 1 := by
      obtain ⟨b, L, -⟩ := hL ⟨x, hx⟩
      rw [L.finrank_eq]
      simp
    have he : Submodule.span ℝ {T} = verticalSpace M x :=
      Submodule.eq_of_le_of_finrank_eq ((Submodule.span_singleton_le_iff_mem _ _).2 (hv x hx))
        (by rw [finrank_span_singleton hT, h1])
    intro w
    rw [← he, Submodule.mem_span_singleton]
    constructor
    · rintro ⟨a, rfl⟩
      simp [T]
    · intro h
      refine ⟨w.2 0, Prod.ext (by simp [T, h]) (funext fun i => ?_)⟩
      rw [Fin.fin_one_eq_zero i]
      simp [T]
  let Z : Set (Total r 1 0) := {x | x ∈ M ∧ x.2.1 = 0}
  have hZc : IsCompact Z := by
    have hsub : Subsingleton (ExtSimplex 0) := ⟨fun s t => Subtype.ext (funext fun i => by
      have hi : i = 0 := Subsingleton.elim (α := Fin 1) i 0
      subst hi
      simpa using s.2.trans t.2.symm)⟩
    have : Z = M ∩ Prod.snd ⁻¹' (({0} : Set (Fin 1 → ℝ)) ×ˢ univ) := by
      ext x; simp [Z]
    rw [this]
    exact hM.isCompact_inter _ (subset_univ _)
      (isCompact_singleton.prod subsingleton_univ.isCompact)
  have hfin : Z.Finite := by
    refine hZc.finite ⟨discreteTopology_iff_isOpen_singleton.2 fun x => ?_⟩
    obtain ⟨-, c, F, hc, hF, -⟩ := hM.submersion x.1 x.2.1
    let π₁ : Ambient r 1 0 →L[ℝ] ℝ := (ContinuousLinearMap.proj 0).comp
      ((ContinuousLinearMap.fst ℝ (Fin 1 → ℝ) (Fin 1 → ℝ)).comp
        (ContinuousLinearMap.snd ℝ (Fin r → ℝ) ((Fin 1 → ℝ) × (Fin 1 → ℝ))))
    have hinj : Function.Injective ((fderiv ℝ F x.1.toAmbient).prod π₁) := by
      rw [injective_iff_map_eq_zero]
      intro e he
      have he1 : fderiv ℝ F x.1.toAmbient e = 0 := congrArg Prod.fst he
      have hmem : e ∈ tangentSpace (Total.toAmbient '' M) x.1.toAmbient := by
        rw [tangentSpace_eq_ker hF ⟨x.1, x.2.1, rfl⟩]
        exact he1
      obtain ⟨-, c', F', -, hF', hin, -⟩ := hM.submersion x.1 x.2.1
      have h22 : e.2.2 = 0 := eq_zero_of_mem_simplexDirection_zero
        (hin e (tangentSpace_le_ker hF' hmem))
      have hw : ((e.1, e.2.1) : (Fin r → ℝ) × (Fin 1 → ℝ)) ∈ verticalSpace M x.1 := by
        have : ((e.1, e.2.1, 0) : Ambient r 1 0) = e := Prod.ext rfl (Prod.ext rfl h22.symm)
        change ((e.1, e.2.1, 0) : Ambient r 1 0) ∈ tangentSpace _ x.1.toAmbient
        rwa [this]
      refine Prod.ext ((hline _ x.2.1 _).1 hw) (Prod.ext (funext fun i => ?_) h22)
      rw [Fin.fin_one_eq_zero i]
      exact congrArg Prod.snd he
    have hbij : Function.Bijective ((fderiv ℝ F x.1.toAmbient).prod π₁) := by
      refine ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (f := ((fderiv ℝ F x.1.toAmbient).prod π₁).toLinearMap) ?_).1 hinj⟩
      rw [← hc]
      simp [Module.finrank_prod]
    obtain ⟨V, B, ψ, hV, hxV, -, -, -, -, -, huniq, -⟩ :=
      hF.exists_graph ⟨x.1, x.2.1, rfl⟩ π₁ hbij
    have hsing : ({x} : Set Z) = (fun y : Z => y.1.toAmbient) ⁻¹' V := by
      ext y
      refine ⟨fun h => by rw [show y = x from h]; exact hxV, fun hy => ?_⟩
      have h1 := (huniq _ ⟨⟨y.1, y.2.1, rfl⟩, hy⟩).2
      have h2 := (huniq _ ⟨⟨x.1, x.2.1, rfl⟩, hxV⟩).2
      refine Subtype.ext (Total.toAmbient_injective (h1.symm.trans (Eq.trans ?_ h2)))
      exact congrArg ψ ((congrFun y.2.2 0).trans (congrFun x.2.2 0).symm)
    rw [hsing]
    exact hV.preimage (Total.continuous_toAmbient.comp continuous_subtype_val)
  have := hfin.fintype
  let num : Z → ℝ := fun x =>
    ((f ⟨(x.1, T), x.2.1, hv _ x.2.1⟩).2 : EuclideanSpace ℝ (Fin 1)) 0
  have hvalue : ∀ (x : Z) (b : ℝ)
      (hw : ((0 : Fin r → ℝ), fun _ : Fin 1 => b) ∈ verticalSpace M x.1),
      f ⟨(x.1, (0, fun _ => b)), x.2.1, hw⟩ = value (num x * b) := by
    intro x b hw
    obtain ⟨u, L, hLu⟩ := hL ⟨x.1, x.2.1⟩
    have he : (⟨((0 : Fin r → ℝ), fun _ : Fin 1 => b), hw⟩ : verticalSpace M x.1) =
        b • ⟨T, hv _ x.2.1⟩ := Subtype.ext (Prod.ext (by simp [T]) (funext fun i => by simp [T]))
    have h1 := hLu ⟨T, hv _ x.2.1⟩
    have h2 := hLu ⟨_, hw⟩
    refine h2.trans ?_
    rw [he, map_smul]
    refine (eq_value _).trans ?_
    have hnum : num x = (L ⟨T, hv _ x.2.1⟩ : EuclideanSpace ℝ (Fin 1)) 0 := by
      simp only [num]
      rw [h1]
    rw [hnum]
    exact congrArg value (by simp [mul_comm])
  have hp : Function.Injective fun x : Z => x.1.1 := fun x y h =>
    Subtype.ext (Prod.ext h (Prod.ext (x.2.2.trans y.2.2.symm) (Subtype.ext (funext fun i => by
      have hi : i = 0 := Subsingleton.elim (α := Fin 1) i 0
      subst hi
      simpa using x.1.2.2.2.trans y.1.2.2.2.symm))))
  have hnum0 : ∀ x : Z, num x ≠ 0 := by
    intro x h0
    obtain ⟨u, L, hLu⟩ := hL ⟨x.1, x.2.1⟩
    have h1 : num x = (L ⟨T, hv _ x.2.1⟩ : EuclideanSpace ℝ (Fin 1)) 0 := by
      simp only [num]
      rw [hLu ⟨T, hv _ x.2.1⟩]
    have h2 : L ⟨T, hv _ x.2.1⟩ = 0 := by
      ext i
      rw [Fin.fin_one_eq_zero i, ← h1, h0]
      rfl
    exact one_ne_zero (α := ℝ)
      (congrFun (congrArg Prod.snd (congrArg Subtype.val (L.map_eq_zero_iff.1 h2))) 0)
  refine ⟨A.time (ExtSimplex.vertex 0), r, Z, inferInstance, fun x => x.1.1, hp, num, hnum0,
    CobObj.ext (funext fun s => ?_) (Set.ext fun z => ?_)⟩
  · refine congrArg A.time (Subtype.ext (funext fun i => ?_))
    have hi : i = 0 := Subsingleton.elim (α := Fin 1) i 0
    subst hi
    simpa [ExtSimplex.vertex] using s.2
  · have hz0 : extendZero r 0 = 0 := funext fun j => by simp [extendZero]
    rw [mem_atPoint, ← hG]
    constructor
    · rintro ⟨q, rfl⟩
      let x : Z := ⟨move (-(q.1.1.2.1 0)) q.1.1, hshift _ q.2.1 _, funext fun i => by
        rw [Fin.fin_one_eq_zero i]
        exact add_neg_cancel _⟩
      have hq1 : q.1.2.1 = 0 := (hline _ q.2.1 _).1 q.2.2
      have hw : ((0 : Fin r → ℝ), fun _ : Fin 1 => q.1.2.2 0) ∈ verticalSpace M x.1 :=
        (hline _ x.2.1 _).2 rfl
      refine ⟨x, rfl, by show extendZero r q.1.2.1 = 0; rw [hq1, hz0], ?_⟩
      rw [← hvalue x _ hw]
      have htr := A.translate_mem (-(q.1.1.2.1 0)) _ ((Set.ext_iff.1 hG _).1 (mem_range_self q))
      rw [← hG] at htr
      have hvec : q.1.2 = ((0 : Fin r → ℝ), fun _ : Fin 1 => q.1.2.2 0) :=
        Prod.ext hq1 (funext fun i => by rw [Fin.fin_one_eq_zero i])
      refine (bundleGraph_apply (q := ⟨(x.1, (0, fun _ => q.1.2.2 0)), x.2.1, hw⟩) ?_).symm
      convert htr using 1
      refine Prod.ext (Prod.ext rfl ?_) rfl
      exact congrArg (fun w : (Fin r → ℝ) × (Fin 1 → ℝ) => (extendZero r w.1, w.2)) hvec.symm
    · rintro ⟨x, h1, h2, h3⟩
      let y : Total r 1 0 := (x.1.1, z.1.1.2)
      have hy : y = move (graphTime z) x.1 := Prod.ext rfl (Prod.ext (funext fun i => by
        rw [Fin.fin_one_eq_zero i]
        simp [move, y, graphTime, congrFun x.2.2 0]) (Subtype.ext (funext fun i => by
          have hi : i = 0 := Subsingleton.elim (α := Fin 1) i 0
          subst hi
          simpa using z.1.1.2.2.2.trans x.1.2.2.2.symm)))
      have hyM : y ∈ M := hy ▸ hshift _ x.2.1 _
      have hw : ((0 : Fin r → ℝ), fun _ : Fin 1 => z.1.2.2 0) ∈ verticalSpace M x.1 :=
        (hline _ x.2.1 _).2 rfl
      have hx : ((x.1.toInf, (extendZero r (0 : Fin r → ℝ), fun _ => z.1.2.2 0)),
          f ⟨(x.1, (0, fun _ => z.1.2.2 0)), x.2.1, hw⟩) ∈ A.cylinder :=
        (Set.ext_iff.1 hG _).1 ⟨⟨(x.1, ((0 : Fin r → ℝ), fun _ => z.1.2.2 0)), x.2.1, hw⟩, rfl⟩
      rw [hvalue x _ hw] at hx
      have htr := A.translate_mem (graphTime z) _ hx
      rw [← hG] at htr
      convert htr using 1
      refine Prod.ext (Prod.ext (Prod.ext h1 (congrArg Prod.snd hy :)) (Prod.ext (h2.trans hz0.symm)
        (funext fun i => by rw [Fin.fin_one_eq_zero i]; rfl))) h3

omit [Finite ι] in
/-- **The components of the framed classifying space of dimension one are the integers**, by the
signed count. -/
theorem exists_π₀_equiv :
    ∃ e : SSet.π₀ framedClassifyingSpace ≃ ℤ, ∀ A : FramedObj 0,
      e A.component = GraphInf.signedCount A.cylinder 0 (ExtSimplex.vertex 0) := by
  obtain ⟨c, hc⟩ := exists_signedCount_π₀
  have key : ∀ A : FramedObj 0, A.component =
      (standard (GraphInf.signedCount A.cylinder 0 (ExtSimplex.vertex 0))).component := by
    intro A
    obtain ⟨t, r, ι, _, p, hp, a, ha, rfl⟩ := exists_eq_object A
    rw [component_eq_standard _ ι rfl r t p hp a ha, signedCount_atPoint]
  refine ⟨Equiv.ofBijective c ⟨fun u v h => ?_, fun n => ⟨(standard n).component, ?_⟩⟩, hc⟩
  · obtain ⟨x, rfl⟩ := SSet.π₀.mk_surjective u
    obtain ⟨y, rfl⟩ := SSet.π₀.mk_surjective v
    have hx : x = ComposableArrows.mk₀ (x.obj 0) := ComposableArrows.ext₀ rfl
    have hy : y = ComposableArrows.mk₀ (y.obj 0) := ComposableArrows.ext₀ rfl
    rw [hx, hy] at h ⊢
    change (CobObj.component (x.obj 0)) = CobObj.component (y.obj 0)
    rw [key (x.obj 0), key (y.obj 0)]
    exact congrArg (fun n => (standard n).component) (((hc _).symm.trans h).trans (hc _))
  · exact (hc _).trans (signedCount_standard n)

end FramedPoints

end CobordismProgram
