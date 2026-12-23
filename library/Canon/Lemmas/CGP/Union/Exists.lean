/-
Every two decorated cobordisms have a disjoint union.
-/
import Canon.Lemmas.Bordism.EndsEmbedding
import Canon.Lemmas.CGP.IdentityUnion
import Canon.Lemmas.CGP.Union.Figure
import Canon.Lemmas.CGP.UnionUnique

/-!
# Existence of disjoint unions of decorated cobordisms

The disjoint union of two bordisms carries the juxtaposition of the two graphs, shrunk far
enough that the meridian discs of the two stay apart, and the class whose restrictions to the
two pieces are the two classes.

## Main results

* `CGP.DecoratedCobordism.exists_isDisjointUnion`: two decorated cobordisms have a disjoint
  union.
-/

open scoped Manifold ContDiff Topology
open AlgebraicTopology BordismB QuantumGroup.UnrolledSl2 RibbonGraphB CategoryTheory Set Filter

noncomputable section

namespace CGP

variable {r : ℕ} [NeZero r] {S₁ S₁' S₂ S₂' : DecoratedSurface r}

namespace CobordismGraph

variable {W₁ : BordismB S₁.surface S₁'.surface} {W₂ : BordismB S₂.surface S₂'.surface}
  (T₁ : CobordismGraph (S := S₁) (S' := S₁') W₁)
  (T₂ : CobordismGraph (S := S₂) (S' := S₂') W₂) {δ : ℝ} (hδ : δ ∈ Ioc (0 : ℝ) (1 / 8))
include hδ

theorem inl_mem_support_juxtapose_iff (x : W₁.carrier) :
    (Sum.inl x : (W₁.sum W₂).carrier) ∈ (T₁.juxtapose T₂ hδ).support ↔ x ∈ T₁.support := by
  refine (Set.ext_iff.1 (T₁.support_juxtapose T₂ hδ) _).trans ⟨?_, fun h => Or.inl ⟨x, h, rfl⟩⟩
  rintro (⟨y, hy, e⟩ | ⟨y, -, e⟩)
  · exact Sum.inl_injective e ▸ hy
  · exact (Sum.inr_ne_inl e).elim

theorem inr_mem_support_juxtapose_iff (x : W₂.carrier) :
    (Sum.inr x : (W₁.sum W₂).carrier) ∈ (T₁.juxtapose T₂ hδ).support ↔ x ∈ T₂.support := by
  refine (Set.ext_iff.1 (T₁.support_juxtapose T₂ hδ) _).trans ⟨?_, fun h => Or.inr ⟨x, h, rfl⟩⟩
  rintro (⟨y, -, e⟩ | ⟨y, hy, e⟩)
  · exact (Sum.inl_ne_inr e).elim
  · exact Sum.inr_injective e ▸ hy

/-- The inclusion of the complement of the first graph into the complement of a
juxtaposition. -/
def juxtaposeInl : C(↥(T₁.support)ᶜ, ↥((T₁.juxtapose T₂ hδ).support)ᶜ) where
  toFun y := ⟨Sum.inl y.1, fun h => y.2 ((T₁.inl_mem_support_juxtapose_iff T₂ hδ _).1 h)⟩
  continuous_toFun := (continuous_inl.comp continuous_subtype_val).subtype_mk _

/-- The inclusion of the complement of the second graph into the complement of a
juxtaposition. -/
def juxtaposeInr : C(↥(T₂.support)ᶜ, ↥((T₁.juxtapose T₂ hδ).support)ᶜ) where
  toFun y := ⟨Sum.inr y.1, fun h => y.2 ((T₁.inr_mem_support_juxtapose_iff T₂ hδ _).1 h)⟩
  continuous_toFun := (continuous_inr.comp continuous_subtype_val).subtype_mk _

theorem isEmbedding_juxtaposeInl : Topology.IsEmbedding (T₁.juxtaposeInl T₂ hδ) :=
  Topology.IsEmbedding.of_comp (T₁.juxtaposeInl T₂ hδ).continuous continuous_subtype_val
    (Topology.IsEmbedding.inl.comp Topology.IsEmbedding.subtypeVal)

theorem isEmbedding_juxtaposeInr : Topology.IsEmbedding (T₁.juxtaposeInr T₂ hδ) :=
  Topology.IsEmbedding.of_comp (T₁.juxtaposeInr T₂ hδ).continuous continuous_subtype_val
    (Topology.IsEmbedding.inr.comp Topology.IsEmbedding.subtypeVal)

theorem isClopen_range_juxtaposeInl : IsClopen (range (T₁.juxtaposeInl T₂ hδ)) := by
  have e : range (T₁.juxtaposeInl T₂ hδ) =
      Subtype.val ⁻¹' range (Sum.inl : W₁.carrier → (W₁.sum W₂).carrier) := by
    refine Subset.antisymm (range_subset_iff.2 fun y => ⟨y.1, rfl⟩) ?_
    rintro ⟨z, hz⟩ ⟨a, ha⟩
    have ha' : (Sum.inl a : (W₁.sum W₂).carrier) = z := ha
    subst ha'
    exact ⟨⟨a, fun h => hz ((T₁.inl_mem_support_juxtapose_iff T₂ hδ a).2 h)⟩, rfl⟩
  rw [e]
  have h1 : IsClosed (range (Sum.inl : W₁.carrier → (W₁.sum W₂).carrier)) := isClosed_range_inl
  have h2 : IsOpen (range (Sum.inl : W₁.carrier → (W₁.sum W₂).carrier)) := isOpen_range_inl
  exact ⟨h1.preimage continuous_subtype_val, h2.preimage continuous_subtype_val⟩

theorem isClopen_range_juxtaposeInr : IsClopen (range (T₁.juxtaposeInr T₂ hδ)) := by
  have e : range (T₁.juxtaposeInr T₂ hδ) =
      Subtype.val ⁻¹' range (Sum.inr : W₂.carrier → (W₁.sum W₂).carrier) := by
    refine Subset.antisymm (range_subset_iff.2 fun y => ⟨y.1, rfl⟩) ?_
    rintro ⟨z, hz⟩ ⟨a, ha⟩
    have ha' : (Sum.inr a : (W₁.sum W₂).carrier) = z := ha
    subst ha'
    exact ⟨⟨a, fun h => hz ((T₁.inr_mem_support_juxtapose_iff T₂ hδ a).2 h)⟩, rfl⟩
  rw [e]
  have h1 : IsClosed (range (Sum.inr : W₂.carrier → (W₁.sum W₂).carrier)) := isClosed_range_inr
  have h2 : IsOpen (range (Sum.inr : W₂.carrier → (W₁.sum W₂).carrier)) := isOpen_range_inr
  exact ⟨h1.preimage continuous_subtype_val, h2.preimage continuous_subtype_val⟩

theorem mapsTo_juxtaposeInl :
    MapsTo (T₁.juxtaposeInl T₂ hδ) T₁.basePoints (T₁.juxtapose T₂ hδ).basePoints :=
  fun _ hy => DecoratedCobordism.inl_mem_basePoints_sum hy

theorem mapsTo_juxtaposeInr :
    MapsTo (T₁.juxtaposeInr T₂ hδ) T₂.basePoints (T₁.juxtapose T₂ hδ).basePoints :=
  fun _ hy => DecoratedCobordism.inr_mem_basePoints_sum hy

theorem juxtaposeInl_preimage_subset :
    T₁.juxtaposeInl T₂ hδ ⁻¹' (T₁.juxtapose T₂ hδ).basePoints ⊆ T₁.basePoints := by
  rintro y (⟨b, hb, hby⟩ | ⟨b, hb, hby⟩)
  · rcases b with s | s
    · exact Or.inl ⟨s, (S₁.inl_mem_range_sumBase S₂ s).1 hb, Sum.inl_injective hby⟩
    · exact (Sum.inr_ne_inl hby).elim
  · rcases b with s | s
    · exact Or.inr ⟨s, (S₁'.inl_mem_range_sumBase S₂' s).1 hb, Sum.inl_injective hby⟩
    · exact (Sum.inr_ne_inl hby).elim

theorem juxtaposeInr_preimage_subset :
    T₁.juxtaposeInr T₂ hδ ⁻¹' (T₁.juxtapose T₂ hδ).basePoints ⊆ T₂.basePoints := by
  rintro y (⟨b, hb, hby⟩ | ⟨b, hb, hby⟩)
  · rcases b with s | s
    · exact (Sum.inl_ne_inr hby).elim
    · exact Or.inl ⟨s, (S₁.inr_mem_range_sumBase S₂ s).1 hb, Sum.inr_injective hby⟩
  · rcases b with s | s
    · exact (Sum.inl_ne_inr hby).elim
    · exact Or.inr ⟨s, (S₁'.inr_mem_range_sumBase S₂' s).1 hb, Sum.inr_injective hby⟩

end CobordismGraph

namespace DecoratedCobordism

variable (M₁ : DecoratedCobordism S₁ S₁') (M₂ : DecoratedCobordism S₂ S₂')

/-- The meridian discs that witness the compatibility of a decorated cobordism stay in a
bounded strip of space. -/
theorem exists_bounded_compatible {S S' : DecoratedSurface r} (M : DecoratedCobordism S S') :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ ρ : Fin M.graph.diagram.graph.ribbons,
      ∃ (h : M.graph.nhd.Nonempty) (p u v : ℝ × ℝ × ℝ) (y : ↥(M.graph.support)ᶜ) (γ : Path y y),
        M.graph.diagram.IsMeridianDisc ρ p u v ∧
        (∀ a b : ℝ, a ^ 2 + b ^ 2 ≤ 1 → p + a • u + b • v ∈ M.graph.nhd) ∧
        (∀ t : unitInterval, (γ t : M.toBordismB.carrier) = M.graph.chart h
          (p + Real.cos (2 * Real.pi * t) • u + Real.sin (2 * Real.pi * t) • v)) ∧
        WeightModuleB.hasDegree r
          (-relativeCohomology.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) _ γ
            M.cohomologyClass) (M.graph.diagram.colouring.ribbon ρ) ∧
        ∀ a b : ℝ, a ^ 2 + b ^ 2 ≤ 1 → |(p + a • u + b • v).2.1| ≤ B := by
  choose h p u v y γ hd hn hγ hdeg using M.compatible
  let f : Fin M.graph.diagram.graph.ribbons → ℝ := fun ρ =>
    |(p ρ).2.1| + |(u ρ).2.1| + |(v ρ).2.1|
  have hf : ∀ ρ, 0 ≤ f ρ := fun ρ => by positivity
  refine ⟨∑ ρ, f ρ, Finset.sum_nonneg fun ρ _ => hf ρ,
    fun ρ => ⟨h ρ, p ρ, u ρ, v ρ, y ρ, γ ρ, hd ρ, hn ρ, hγ ρ, hdeg ρ, fun a b hab => ?_⟩⟩
  refine le_trans ?_ (Finset.single_le_sum (fun i _ => hf i) (Finset.mem_univ ρ))
  have ha : |a| ≤ 1 := (sq_le_one_iff_abs_le_one a).1 (by nlinarith)
  have hb : |b| ≤ 1 := (sq_le_one_iff_abs_le_one b).1 (by nlinarith)
  simp only [Prod.snd_add, Prod.fst_add, Prod.smul_snd, Prod.smul_fst, smul_eq_mul, f]
  refine (abs_add_three _ _ _).trans (add_le_add (add_le_add le_rfl ?_) ?_)
  · rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) ha
  · rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) hb

variable {δ : ℝ} (hδ : δ ∈ Ioc (0 : ℝ) (1 / 8))

/-- The class of a juxtaposition: the sum of the extensions by zero of the two classes. -/
def juxtaposeClass : relativeCohomology ℤ ↥((M₁.graph.juxtapose M₂.graph hδ).support)ᶜ
    (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) (M₁.graph.juxtapose M₂.graph hδ).basePoints 1 :=
  relativeCohomology.extend ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1
      (M₁.graph.juxtaposeInl M₂.graph hδ) (M₁.graph.isEmbedding_juxtaposeInl M₂.graph hδ)
      (M₁.graph.isClopen_range_juxtaposeInl M₂.graph hδ)
      (M₁.graph.juxtaposeInl_preimage_subset M₂.graph hδ) M₁.cohomologyClass +
    relativeCohomology.extend ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1
      (M₁.graph.juxtaposeInr M₂.graph hδ) (M₁.graph.isEmbedding_juxtaposeInr M₂.graph hδ)
      (M₁.graph.isClopen_range_juxtaposeInr M₂.graph hδ)
      (M₁.graph.juxtaposeInr_preimage_subset M₂.graph hδ) M₂.cohomologyClass

/-- The class of a juxtaposition restricts to the class of the first piece. -/
theorem map_juxtaposeInl_juxtaposeClass :
    relativeCohomology.map ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1
      (M₁.graph.juxtaposeInl M₂.graph hδ) (M₁.graph.mapsTo_juxtaposeInl M₂.graph hδ)
      (M₁.juxtaposeClass M₂ hδ) = M₁.cohomologyClass := by
  rw [juxtaposeClass, map_add, relativeCohomology.map_extend_self 1,
    relativeCohomology.map_extend_of_forall_notMem 1, add_zero]
  exact fun z ⟨w, hw⟩ => Sum.inr_ne_inl (congrArg Subtype.val hw)

/-- The class of a juxtaposition restricts to the class of the second piece. -/
theorem map_juxtaposeInr_juxtaposeClass :
    relativeCohomology.map ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1
      (M₁.graph.juxtaposeInr M₂.graph hδ) (M₁.graph.mapsTo_juxtaposeInr M₂.graph hδ)
      (M₁.juxtaposeClass M₂ hδ) = M₂.cohomologyClass := by
  rw [juxtaposeClass, map_add, relativeCohomology.map_extend_self 1,
    relativeCohomology.map_extend_of_forall_notMem 1, zero_add]
  exact fun z ⟨w, hw⟩ => Sum.inl_ne_inr (congrArg Subtype.val hw)

/-- On a loop of the first piece the class of a juxtaposition has the value of the first
class. -/
theorem evalLoop_map_juxtaposeInl {y : ↥(M₁.graph.support)ᶜ} (γ : Path y y) :
    relativeCohomology.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
        (M₁.graph.juxtapose M₂.graph hδ).basePoints
        (γ.map (M₁.graph.juxtaposeInl M₂.graph hδ).continuous) (M₁.juxtaposeClass M₂ hδ) =
      relativeCohomology.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) _ γ
        M₁.cohomologyClass := by
  rw [juxtaposeClass, map_add, relativeCohomology.evalLoop_extend,
    relativeCohomology.evalLoop_extend_of_notMem, add_zero]
  exact fun ⟨w, hw⟩ => Sum.inr_ne_inl (congrArg Subtype.val hw)

/-- On a loop of the second piece the class of a juxtaposition has the value of the second
class. -/
theorem evalLoop_map_juxtaposeInr {y : ↥(M₂.graph.support)ᶜ} (γ : Path y y) :
    relativeCohomology.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
        (M₁.graph.juxtapose M₂.graph hδ).basePoints
        (γ.map (M₁.graph.juxtaposeInr M₂.graph hδ).continuous) (M₁.juxtaposeClass M₂ hδ) =
      relativeCohomology.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) _ γ
        M₂.cohomologyClass := by
  rw [juxtaposeClass, map_add, relativeCohomology.evalLoop_extend,
    relativeCohomology.evalLoop_extend_of_notMem, zero_add]
  exact fun ⟨w, hw⟩ => Sum.inl_ne_inr (congrArg Subtype.val hw)

/-- Along an end, the class of a juxtaposition pulls back to the class of the disjoint union of
the two surfaces. -/
theorem isPullbackOn_juxtaposeClass {F₁ F₂ : DecoratedSurface r}
    {e₁ : F₁.surface.carrier → M₁.toBordismB.carrier}
    {e₂ : F₂.surface.carrier → M₂.toBordismB.carrier}
    (e : (F₁.sum F₂).surface.carrier → (M₁.toBordismB.sum M₂.toBordismB).carrier)
    (hl : ∀ a, e (Sum.inl a) = Sum.inl (e₁ a)) (hr : ∀ a, e (Sum.inr a) = Sum.inr (e₂ a))
    (hce : Continuous e)
    (h₁ : relativeCohomology.IsPullbackOn ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 e₁
      F₁.cohomologyClass M₁.cohomologyClass)
    (h₂ : relativeCohomology.IsPullbackOn ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 e₂
      F₂.cohomologyClass M₂.cohomologyClass) :
    relativeCohomology.IsPullbackOn ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 e
      (F₁.sum F₂).cohomologyClass (M₁.juxtaposeClass M₂ hδ) := by
  obtain ⟨ι₁, hι₁, hv₁, hc₁⟩ := h₁
  obtain ⟨ι₂, hι₂, hv₂, hc₂⟩ := h₂
  have hn : ∀ z : ↥(MarkedPoint.pt '' (F₁.sum F₂).marks)ᶜ,
      e z.1 ∉ (M₁.graph.juxtapose M₂.graph hδ).support := by
    rintro ⟨a | a, ha⟩
    · intro he
      rw [hl] at he
      refine (ι₁ ⟨a, fun h => ha ((F₁.inl_mem_pt_sumMarks F₂ a).2 h)⟩).2 ?_
      rw [hv₁]
      exact (M₁.graph.inl_mem_support_juxtapose_iff M₂.graph hδ _).1 he
    · intro he
      rw [hr] at he
      refine (ι₂ ⟨a, fun h => ha ((F₁.inr_mem_pt_sumMarks F₂ a).2 h)⟩).2 ?_
      rw [hv₂]
      exact (M₁.graph.inr_mem_support_juxtapose_iff M₂.graph hδ _).1 he
  let ι : C(↥(MarkedPoint.pt '' (F₁.sum F₂).marks)ᶜ,
      ↥((M₁.graph.juxtapose M₂.graph hδ).support)ᶜ) :=
    ⟨fun z => ⟨e z.1, hn z⟩, (hce.comp continuous_subtype_val).subtype_mk _⟩
  have el : ι.comp (F₁.sumInl F₂) = (M₁.graph.juxtaposeInl M₂.graph hδ).comp ι₁ :=
    ContinuousMap.ext fun a => Subtype.ext ((hl a.1).trans (congrArg Sum.inl (hv₁ a).symm))
  have er : ι.comp (F₁.sumInr F₂) = (M₁.graph.juxtaposeInr M₂.graph hδ).comp ι₂ :=
    ContinuousMap.ext fun a => Subtype.ext ((hr a.1).trans (congrArg Sum.inr (hv₂ a).symm))
  have hι : MapsTo ι (Subtype.val ⁻¹' range (F₁.sum F₂).base)
      (M₁.graph.juxtapose M₂.graph hδ).basePoints := by
    rintro ⟨a | a, ha⟩ hz
    · have hb := M₁.graph.mapsTo_juxtaposeInl M₂.graph hδ
        (hι₁ (x := ⟨a, fun h => ha ((F₁.inl_mem_pt_sumMarks F₂ a).2 h)⟩)
          ((F₁.inl_mem_range_sumBase F₂ a).1 hz))
      exact (congrArg (· ∈ (M₁.graph.juxtapose M₂.graph hδ).basePoints)
        (Subtype.ext ((hl a).trans (congrArg Sum.inl
          (hv₁ ⟨a, fun h => ha ((F₁.inl_mem_pt_sumMarks F₂ a).2 h)⟩).symm)))).mpr hb
    · have hb := M₁.graph.mapsTo_juxtaposeInr M₂.graph hδ
        (hι₂ (x := ⟨a, fun h => ha ((F₁.inr_mem_pt_sumMarks F₂ a).2 h)⟩)
          ((F₁.inr_mem_range_sumBase F₂ a).1 hz))
      exact (congrArg (· ∈ (M₁.graph.juxtapose M₂.graph hδ).basePoints)
        (Subtype.ext ((hr a).trans (congrArg Sum.inr
          (hv₂ ⟨a, fun h => ha ((F₁.inr_mem_pt_sumMarks F₂ a).2 h)⟩).symm)))).mpr hb
  refine ⟨ι, hι, fun z => rfl, sub_eq_zero.1 ?_⟩
  refine relativeCohomology.eq_zero_of_map_eq_zero_of_disjoint
    (ι₁ := F₁.sumInl F₂) (ι₂ := F₁.sumInr F₂)
    ⟨F₁.isEmbedding_sumInl F₂, (F₁.isClopen_range_sumInl F₂).2⟩
    ⟨F₁.isEmbedding_sumInr F₂, (F₁.isClopen_range_sumInr F₂).2⟩
    (F₁.mapsTo_sumInl F₂) (F₁.mapsTo_sumInr F₂) ?_ ?_ ?_ _ ?_ ?_
  · refine eq_univ_of_forall ?_
    rintro ⟨a | a, ha⟩
    · exact Or.inl ⟨⟨a, fun h => ha ((F₁.inl_mem_pt_sumMarks F₂ a).2 h)⟩, rfl⟩
    · exact Or.inr ⟨⟨a, fun h => ha ((F₁.inr_mem_pt_sumMarks F₂ a).2 h)⟩, rfl⟩
  · exact fun w₁ w₂ h => Sum.inl_ne_inr (congrArg Subtype.val h)
  · rintro ⟨a | a, ha⟩ hz
    · exact Or.inl ⟨⟨a, fun h => ha ((F₁.inl_mem_pt_sumMarks F₂ a).2 h)⟩,
        (F₁.inl_mem_range_sumBase F₂ a).1 hz, rfl⟩
    · exact Or.inr ⟨⟨a, fun h => ha ((F₁.inr_mem_pt_sumMarks F₂ a).2 h)⟩,
        (F₁.inr_mem_range_sumBase F₂ a).1 hz, rfl⟩
  · have hc : MapsTo (ι.comp (F₁.sumInl F₂)) (Subtype.val ⁻¹' range F₁.base)
        (M₁.graph.juxtapose M₂.graph hδ).basePoints :=
      fun z hz => hι (F₁.mapsTo_sumInl F₂ hz)
    have hc' : MapsTo ((M₁.graph.juxtaposeInl M₂.graph hδ).comp ι₁)
        (Subtype.val ⁻¹' range F₁.base) (M₁.graph.juxtapose M₂.graph hδ).basePoints :=
      fun z hz => M₁.graph.mapsTo_juxtaposeInl M₂.graph hδ (hι₁ hz)
    refine (map_sub (relativeCohomology.map ℤ _ 1 (F₁.sumInl F₂) (F₁.mapsTo_sumInl F₂))
      _ _).trans (sub_eq_zero.2 ?_)
    refine (relativeCohomology.map_map ℤ _ 1 ι (F₁.sumInl F₂) hι (F₁.mapsTo_sumInl F₂) _
      hc).trans ?_
    refine (LinearMap.congr_fun (relativeCohomology.map_congr ℤ _ 1 hc hc' el) _).trans ?_
    refine (relativeCohomology.map_map ℤ _ 1 (M₁.graph.juxtaposeInl M₂.graph hδ) ι₁
      (M₁.graph.mapsTo_juxtaposeInl M₂.graph hδ) hι₁ _ hc').symm.trans ?_
    rw [M₁.map_juxtaposeInl_juxtaposeClass M₂ hδ, hc₁]
    exact (F₁.map_sumInl_cohomologyClass F₂).symm
  · have hc : MapsTo (ι.comp (F₁.sumInr F₂)) (Subtype.val ⁻¹' range F₂.base)
        (M₁.graph.juxtapose M₂.graph hδ).basePoints :=
      fun z hz => hι (F₁.mapsTo_sumInr F₂ hz)
    have hc' : MapsTo ((M₁.graph.juxtaposeInr M₂.graph hδ).comp ι₂)
        (Subtype.val ⁻¹' range F₂.base) (M₁.graph.juxtapose M₂.graph hδ).basePoints :=
      fun z hz => M₁.graph.mapsTo_juxtaposeInr M₂.graph hδ (hι₂ hz)
    refine (map_sub (relativeCohomology.map ℤ _ 1 (F₁.sumInr F₂) (F₁.mapsTo_sumInr F₂))
      _ _).trans (sub_eq_zero.2 ?_)
    refine (relativeCohomology.map_map ℤ _ 1 ι (F₁.sumInr F₂) hι (F₁.mapsTo_sumInr F₂) _
      hc).trans ?_
    refine (LinearMap.congr_fun (relativeCohomology.map_congr ℤ _ 1 hc hc' er) _).trans ?_
    refine (relativeCohomology.map_map ℤ _ 1 (M₁.graph.juxtaposeInr M₂.graph hδ) ι₂
      (M₁.graph.mapsTo_juxtaposeInr M₂.graph hδ) hι₂ _ hc').symm.trans ?_
    rw [M₁.map_juxtaposeInr_juxtaposeClass M₂ hδ, hc₂]
    exact (F₁.map_sumInr_cohomologyClass F₂).symm

/-- A point of a ribbon of either piece lies on the ribbon with the same colour of a
juxtaposition, and the components of the pieces are components of the disjoint union: the
components which miss the incoming end are admissible. -/
theorem admissible_juxtapose (x : (M₁.toBordismB.sum M₂.toBordismB).carrier)
    (hx : Disjoint (connectedComponent x) (range (M₁.toBordismB.sum M₂.toBordismB).inEnd)) :
    (∃ (y : ↥((M₁.graph.juxtapose M₂.graph hδ).support)ᶜ) (γ : Path y y),
      (y : (M₁.toBordismB.sum M₂.toBordismB).carrier) ∈ connectedComponent x ∧
        ∀ n : ℤ, relativeCohomology.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
          (M₁.graph.juxtapose M₂.graph hδ).basePoints γ (M₁.juxtaposeClass M₂ hδ) ≠
            ((n : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))) ∨
      ∃ (h : (M₁.graph.juxtapose M₂.graph hδ).nhd.Nonempty)
        (ρ : Fin (M₁.graph.juxtapose M₂.graph hδ).diagram.graph.ribbons) (s : ℝ),
        s ∈ Ioo (0 : ℝ) 1 ∧ (M₁.graph.juxtapose M₂.graph hδ).chart h
          ((M₁.graph.juxtapose M₂.graph hδ).diagram.strand ρ s) ∈ connectedComponent x ∧
        Projective ((M₁.graph.juxtapose M₂.graph hδ).diagram.colouring.ribbon ρ) := by
  have inner : ∀ {S S' : DecoratedSurface r} (M : DecoratedCobordism S S')
      (ρ : Fin M.graph.diagram.graph.ribbons) (s : ℝ), s ∈ Ioo (0 : ℝ) 1 →
      M.graph.diagram.strand ρ s ∈ M.graph.nhd ∧
        (M.graph.diagram.strand ρ s).2.2 ∈ Ioo (0 : ℝ) 1 ∧
        ((M.graph.diagram.strand ρ s).1, (M.graph.diagram.strand ρ s).2.1) ∈ openSquare := by
    intro S S' M ρ s hs
    have hm := M.graph.diagram.strand_mem_openCube ρ s (Ioo_subset_Icc_self hs) fun e _ he => by
      cases e <;> simp [level] at he <;> linarith [hs.1, hs.2]
    exact ⟨M.graph.support_subset_nhd
      ⟨M.graph.diagram.strand_mem_support ρ (Ioo_subset_Icc_self hs), hm⟩, hm.2, hm.1⟩
  rcases x with x | x
  · have hcomp : connectedComponent (Sum.inl x : M₁.toBordismB.carrier ⊕ M₂.toBordismB.carrier) =
        Sum.inl '' connectedComponent x := connectedComponent_sumInl x
    have hy : Disjoint (connectedComponent x) (range M₁.toBordismB.inEnd) := by
      rw [Set.disjoint_left] at hx ⊢
      rintro z hz ⟨s, rfl⟩
      exact hx (a := Sum.inl (M₁.toBordismB.inEnd s)) (hcomp ▸ ⟨_, hz, rfl⟩) ⟨Sum.inl s, rfl⟩
    rcases M₁.admissible x hy with ⟨w, γ, hw, hval⟩ | ⟨h, ρ, s, hs, hmem, hproj⟩
    · refine Or.inl ⟨_, γ.map (M₁.graph.juxtaposeInl M₂.graph hδ).continuous,
        hcomp ▸ ⟨_, hw, rfl⟩, fun n => ?_⟩
      rw [evalLoop_map_juxtaposeInl]
      exact hval n
    · obtain ⟨hn, hz, hsq⟩ := inner M₁ ρ s hs
      have hy := (CobordismGraph.mul_lt_of_mem_openSquare hδ hsq).1
      have hne : (M₁.graph.juxtapose M₂.graph hδ).nhd.Nonempty :=
        ⟨_, Or.inl (M₁.graph.tube_mem_lowNhd hδ hn hy)⟩
      refine Or.inr ⟨hne, Fin.castAdd _ ρ, s, hs, ?_, ?_⟩
      · rw [CobordismGraph.strand_juxtapose_castAdd,
          M₁.graph.chart_juxtapose_tube_low M₂.graph hδ hne h hn hy]
        exact hcomp ▸ ⟨_, hmem, rfl⟩
      · exact (congrArg Projective (CobordismGraph.colour_juxtapose_castAdd _ _ hδ ρ)).mpr hproj
  · have hcomp : connectedComponent (Sum.inr x : M₁.toBordismB.carrier ⊕ M₂.toBordismB.carrier) =
        Sum.inr '' connectedComponent x := connectedComponent_sumInr x
    have hy : Disjoint (connectedComponent x) (range M₂.toBordismB.inEnd) := by
      rw [Set.disjoint_left] at hx ⊢
      rintro z hz ⟨s, rfl⟩
      exact hx (a := Sum.inr (M₂.toBordismB.inEnd s)) (hcomp ▸ ⟨_, hz, rfl⟩) ⟨Sum.inr s, rfl⟩
    rcases M₂.admissible x hy with ⟨w, γ, hw, hval⟩ | ⟨h, ρ, s, hs, hmem, hproj⟩
    · refine Or.inl ⟨_, γ.map (M₁.graph.juxtaposeInr M₂.graph hδ).continuous,
        hcomp ▸ ⟨_, hw, rfl⟩, fun n => ?_⟩
      rw [evalLoop_map_juxtaposeInr]
      exact hval n
    · obtain ⟨hn, hz, hsq⟩ := inner M₂ ρ s hs
      have hy := (CobordismGraph.mul_lt_of_mem_openSquare hδ hsq).2
      have hne : (M₁.graph.juxtapose M₂.graph hδ).nhd.Nonempty :=
        ⟨_, Or.inr (M₂.graph.tube_mem_highNhd hδ hn hy)⟩
      refine Or.inr ⟨hne, Fin.natAdd _ ρ, s, hs, ?_, ?_⟩
      · rw [CobordismGraph.strand_juxtapose_natAdd,
          M₁.graph.chart_juxtapose_tube_high M₂.graph hδ hne h hn hy]
        exact hcomp ▸ ⟨_, hmem, rfl⟩
      · exact (congrArg Projective (CobordismGraph.colour_juxtapose_natAdd _ _ hδ ρ)).mpr hproj

/-- **Disjoint unions exist**: two decorated cobordisms have a disjoint union. -/
theorem exists_isDisjointUnion :
    ∃ X : DecoratedCobordism (S₁.sum S₂) (S₁'.sum S₂'), M₁.IsDisjointUnion M₂ X := by
  obtain ⟨B₁, hB₁, hcomp₁⟩ := M₁.exists_bounded_compatible
  obtain ⟨B₂, hB₂, hcomp₂⟩ := M₂.exists_bounded_compatible
  obtain ⟨δ, hδdef⟩ : ∃ δ : ℝ, δ = 1 / (8 * (1 + B₁ + B₂)) := ⟨_, rfl⟩
  have hpos : 0 < 8 * (1 + B₁ + B₂) := by positivity
  have hδ : δ ∈ Ioc (0 : ℝ) (1 / 8) := by
    refine ⟨hδdef ▸ div_pos one_pos hpos, ?_⟩
    rw [hδdef, div_le_div_iff₀ hpos (by norm_num)]
    linarith
  have hsmall : ∀ x : ℝ, |x| ≤ B₁ + B₂ → δ * x < 1 / 4 ∧ -(1 / 4) < δ * x := by
    intro x hx
    have h8 : δ * (1 + B₁ + B₂) = 1 / 8 := by
      rw [hδdef]
      field_simp
    obtain ⟨hx1, hx2⟩ := abs_le.1 hx
    constructor <;> nlinarith [hδ.1]
  let X : DecoratedCobordism (S₁.sum S₂) (S₁'.sum S₂') :=
    { toBordismB := M₁.toBordismB.sum M₂.toBordismB
      graph := M₁.graph.juxtapose M₂.graph hδ
      cohomologyClass := M₁.juxtaposeClass M₂ hδ
      restrict_in := M₁.isPullbackOn_juxtaposeClass M₂ hδ _ (fun _ => rfl) (fun _ => rfl)
        (BordismB.contMDiff_inEnd _).continuous M₁.restrict_in M₂.restrict_in
      restrict_out := M₁.isPullbackOn_juxtaposeClass M₂ hδ _ (fun _ => rfl) (fun _ => rfl)
        (BordismB.contMDiff_outEnd _).continuous M₁.restrict_out M₂.restrict_out
      compatible := fun ρ => by
        refine Fin.addCases (fun ρ => ?_) (fun ρ => ?_) ρ
        · obtain ⟨h, p, u, v, y, γ, hd, hn, hγ, hdeg, hb⟩ := hcomp₁ ρ
          have hy : ∀ a b : ℝ, a ^ 2 + b ^ 2 ≤ 1 → δ * (p + a • u + b • v).2.1 < 1 / 4 :=
            fun a b hab => (hsmall _ ((hb a b hab).trans (by linarith))).1
          have hmem : ∀ a b : ℝ, a ^ 2 + b ^ 2 ≤ 1 →
              Block.tube (fun _ => Block.shrinkLow δ) p + a • (Block.shrinkLow δ).linTube u +
                b • (Block.shrinkLow δ).linTube v ∈ M₁.graph.lowNhd δ := fun a b hab => by
            rw [← Block.tube_const_add_smul_add_smul]
            exact M₁.graph.tube_mem_lowNhd hδ (hn a b hab) (hy a b hab)
          have hne : (M₁.graph.juxtapose M₂.graph hδ).nhd.Nonempty :=
            ⟨_, Or.inl (hmem 0 0 (by norm_num))⟩
          refine ⟨hne, Block.tube (fun _ => Block.shrinkLow δ) p, (Block.shrinkLow δ).linTube u,
            (Block.shrinkLow δ).linTube v, M₁.graph.juxtaposeInl M₂.graph hδ y,
            γ.map (M₁.graph.juxtaposeInl M₂.graph hδ).continuous, ?_,
            fun a b hab => Or.inl (hmem a b hab), fun t => ?_, ?_⟩
          · refine (hd.moveBy _ _ _).union_left
              (hdisj := M₁.graph.disjoint_support_moveBy M₂.graph hδ)
              (hX := Boundary.union_pts _ _ _) (hY := Boundary.union_pts _ _ _) fun a b hab hc => ?_
            rw [← Block.tube_const_add_smul_add_smul, Diagram.support_moveBy] at hc
            obtain ⟨w, hw, e⟩ := hc
            have e2 := congrArg (fun z : ℝ × ℝ × ℝ => z.2.1) e
            simp only [Block.tube_shrinkHigh_snd, Block.tube_shrinkLow_snd] at e2
            linarith [hy a b hab, (CobordismGraph.mul_lt_of_mem_openSquare hδ
              (M₂.graph.diagram.fst_mem_openSquare_of_mem_support hw)).2]
          · refine (congrArg Sum.inl (hγ t)).trans ?_
            rw [← Block.tube_const_add_smul_add_smul]
            exact (M₁.graph.chart_juxtapose_tube_low M₂.graph hδ hne h
              (hn _ _ (Real.cos_sq_add_sin_sq _).le) (hy _ _ (Real.cos_sq_add_sin_sq _).le)).symm
          · rw [evalLoop_map_juxtaposeInl]
            exact (congrArg (WeightModuleB.hasDegree r _)
              (CobordismGraph.colour_juxtapose_castAdd _ _ hδ ρ)).mpr hdeg
        · obtain ⟨h, p, u, v, y, γ, hd, hn, hγ, hdeg, hb⟩ := hcomp₂ ρ
          have hy : ∀ a b : ℝ, a ^ 2 + b ^ 2 ≤ 1 → -(1 / 4) < δ * (p + a • u + b • v).2.1 :=
            fun a b hab => (hsmall _ ((hb a b hab).trans (by linarith))).2
          have hmem : ∀ a b : ℝ, a ^ 2 + b ^ 2 ≤ 1 →
              Block.tube (fun _ => Block.shrinkHigh δ) p + a • (Block.shrinkHigh δ).linTube u +
                b • (Block.shrinkHigh δ).linTube v ∈ M₂.graph.highNhd δ := fun a b hab => by
            rw [← Block.tube_const_add_smul_add_smul]
            exact M₂.graph.tube_mem_highNhd hδ (hn a b hab) (hy a b hab)
          have hne : (M₁.graph.juxtapose M₂.graph hδ).nhd.Nonempty :=
            ⟨_, Or.inr (hmem 0 0 (by norm_num))⟩
          refine ⟨hne, Block.tube (fun _ => Block.shrinkHigh δ) p,
            (Block.shrinkHigh δ).linTube u, (Block.shrinkHigh δ).linTube v,
            M₁.graph.juxtaposeInr M₂.graph hδ y,
            γ.map (M₁.graph.juxtaposeInr M₂.graph hδ).continuous, ?_,
            fun a b hab => Or.inr (hmem a b hab), fun t => ?_, ?_⟩
          · refine (hd.moveBy _ _ _).union_right
              (hdisj := M₁.graph.disjoint_support_moveBy M₂.graph hδ)
              (hX := Boundary.union_pts _ _ _) (hY := Boundary.union_pts _ _ _) fun a b hab hc => ?_
            rw [← Block.tube_const_add_smul_add_smul, Diagram.support_moveBy] at hc
            obtain ⟨w, hw, e⟩ := hc
            have e2 := congrArg (fun z : ℝ × ℝ × ℝ => z.2.1) e
            simp only [Block.tube_shrinkHigh_snd, Block.tube_shrinkLow_snd] at e2
            linarith [hy a b hab, (CobordismGraph.mul_lt_of_mem_openSquare hδ
              (M₁.graph.diagram.fst_mem_openSquare_of_mem_support hw)).1]
          · refine (congrArg Sum.inr (hγ t)).trans ?_
            rw [← Block.tube_const_add_smul_add_smul]
            exact (M₁.graph.chart_juxtapose_tube_high M₂.graph hδ hne h
              (hn _ _ (Real.cos_sq_add_sin_sq _).le) (hy _ _ (Real.cos_sq_add_sin_sq _).le)).symm
          · rw [evalLoop_map_juxtaposeInr]
            exact (congrArg (WeightModuleB.hasDegree r _)
              (CobordismGraph.colour_juxtapose_natAdd _ _ hδ ρ)).mpr hdeg
      weight := M₁.weight + M₂.weight
      admissible := fun x hx => admissible_juxtapose M₁ M₂ hδ x hx }
  refine ⟨X, Diffeomorph.refl _ _ _, isBordismEquiv_refl _,
    M₁.graph.figure_juxtapose_fst M₂.graph hδ, M₁.graph.figure_juxtapose_snd M₂.graph hδ,
    ⟨M₁.graph.juxtaposeInl M₂.graph hδ, M₁.graph.mapsTo_juxtaposeInl M₂.graph hδ, fun _ => rfl,
      M₁.map_juxtaposeInl_juxtaposeClass M₂ hδ⟩,
    ⟨M₁.graph.juxtaposeInr M₂.graph hδ, M₁.graph.mapsTo_juxtaposeInr M₂.graph hδ, fun _ => rfl,
      M₁.map_juxtaposeInr_juxtaposeClass M₂ hδ⟩, rfl⟩

end DecoratedCobordism

end CGP
