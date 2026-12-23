import Canon.Lemmas.Bordism.Higher.StrHomeomorph
import Canon.Lemmas.Bordism.Higher.TangentSpace
import Canon.Lemmas.CobordismProgram.StructuredFamily.Support
import Canon.Lemmas.Tangle.Higher.Colimit.Family

/-!
# Simplices of structured bordisms and structured families

A simplex of the bordisms with a tangential structure in `ℝ^r × ℝ^d` is described by its intervals
and its graph.  The graphs that occur are those of the structured families over the box that use
`r` coordinates, are bounded, and whose vertical vectors at a point over an interval of the
direction `i` take all values in the coordinates `i, …, d`.

## Main results

* `HigherBord.isSubmersiveOnAt_cutProj_iff`: submersions onto the last coordinates, in terms of
  vertical vectors.
* `HigherBord.exists_strSimplex_iff`: the graphs of simplices with given intervals.
-/

open Bundle CobordismProgram

namespace HigherBord

variable {r n d l : ℕ} {k : Fin d → ℕ}

/-- A family is submersed onto the coordinates from `i` on and the parameters where its vertical
vectors take all values in the coordinates from `i` on. -/
theorem isSubmersiveOnAt_cutProj_iff {M : Set (Total r d l)} {x : Total r d l}
    (h : IsSubmersiveOnAt (n + l) (Total.toAmbient '' M) (simplexProj r d l) (simplexDirection l)
      x.toAmbient) (i : Fin d) :
    IsSubmersiveOnAt (n + l) (Total.toAmbient '' M) (cutProj r d l i)
        (Submodule.prod ⊤ (simplexDirection l)) x.toAmbient ↔
      ∀ u : Fin d → ℝ, ∃ v ∈ verticalSpace M x, ∀ i', i ≤ i' → v.2 i' = u i' := by
  constructor
  · rintro ⟨hx, c, F, -, hF, -, hT⟩ u
    obtain ⟨e, he, hep⟩ := hT (fun j => u j.1, 0) ⟨trivial, zero_mem _⟩
    refine ⟨(e.1, e.2.1), ?_, fun i' hi' => congrFun (congrArg Prod.fst hep) ⟨i', hi'⟩⟩
    have he0 : e = (e.1, e.2.1, 0) := Prod.ext rfl (Prod.ext rfl (congrArg Prod.snd hep :))
    rw [verticalSpace, Submodule.mem_comap, tangentSpace_eq_ker hF hx, LinearMap.mem_ker]
    exact (congrArg (fderiv ℝ F x.toAmbient) he0).symm.trans he
  · obtain ⟨hx, c, F, hc, hF, hmaps, hT⟩ := h
    refine fun hu => ⟨hx, c, F, hc, hF, fun e he => ⟨trivial, hmaps e he⟩, fun w hw => ?_⟩
    obtain ⟨e, he, hep⟩ := hT w.2 hw.2
    obtain ⟨v, hv, hvu⟩ := hu fun i' => if h : i ≤ i' then w.1 ⟨i', h⟩ - e.2.1 i' else 0
    rw [verticalSpace, Submodule.mem_comap, tangentSpace_eq_ker hF hx, LinearMap.mem_ker] at hv
    refine ⟨e + (v.1, v.2, 0), ?_, Prod.ext (funext fun j => ?_) ?_⟩
    · rw [map_add, he, zero_add]
      exact hv
    · show e.2.1 j.1 + v.2 j.1 = w.1 j
      rw [hvu j.1 j.2, dif_pos j.2]
      ring
    · show e.2.2 + 0 = w.2
      rw [add_zero]
      exact hep

variable {X : Type} [TopologicalSpace X] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [∀ x, TopologicalSpace (E x)] [FiberBundle F E]
  [VectorBundle ℝ F E]

/-- The structure of a simplex is a bundle map. -/
theorem StrSimplex.isBundleMap_total (σ : StrSimplex F E r n d k l) :
    IsBundleMap F σ.M σ.total :=
  ⟨σ.continuous_total, fun x => ⟨σ.base x, σ.triv x, fun _ => rfl⟩⟩

/-- A bundle map on a simplex of embedded bordisms is the structure of a simplex. -/
theorem PBordSimplex.exists_strSimplex (σ : PBordSimplex r n d k l)
    {f : verticalBundle σ.M → TotalSpace F E} (hf : IsBundleMap F σ.M f) :
    ∃ τ : StrSimplex F E r n d k l, τ.I = σ.I ∧ τ.graphInf = bundleGraph f := by
  obtain ⟨hfc, hL⟩ := hf
  choose b L hLb using hL
  refine ⟨StrSimplex.ofContinuous σ b (((FiberBundle.continuous_proj F E).comp (hfc.comp
      (Continuous.subtype_mk (continuous_subtype_val.prodMk continuous_const)
        fun x : σ.M => ⟨x.2, Submodule.zero_mem _⟩))).congr fun x =>
          congrArg TotalSpace.proj (hLb x 0)) L
    (hfc.congr fun q => hLb ⟨q.1.1, q.2.1⟩ ⟨q.1.2, q.2.2⟩), rfl, ?_⟩
  exact congrArg Set.range (funext fun q => Prod.ext rfl (hLb ⟨q.1.1, q.2.1⟩ ⟨q.1.2, q.2.2⟩).symm)

/-- **The graphs of the simplices of structured bordisms** in `ℝ^r × ℝ^d` with given intervals. -/
theorem exists_strSimplex_iff {I : ∀ i, IntSimplex (k i) l} {G : Set (GraphInf F E d l)} :
    (∃ σ : StrSimplex F E r n d k l, σ.I = I ∧ σ.graphInf = G) ↔
      IsStructuredFamily F E n (boxFamily I) G ∧ IsSupportedBelow r G ∧
        (∃ C : ℝ, ∀ z ∈ G, ∀ a, |z.1.1.1 a| ≤ C) ∧
          ∀ i j, ∀ z ∈ G, (I i).a j z.1.1.2.2 ≤ z.1.1.2.1 i → z.1.1.2.1 i ≤ (I i).b j z.1.1.2.2 →
            ∀ u : Fin d → ℝ, ∃ z' ∈ G, z'.1.1 = z.1.1 ∧ ∀ i', i ≤ i' → z'.1.2.2 i' = u i' := by
  constructor
  · rintro ⟨σ, rfl, rfl⟩
    refine ⟨.of_isFamily ⟨σ.subset_box, σ.proper, σ.submersion⟩ σ.isBundleMap_total rfl,
      isSupportedBelow_bundleGraph σ.total, ?_, ?_⟩
    · obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 σ.isBounded
      refine ⟨max C 0, ?_⟩
      rintro _ ⟨q, rfl⟩ a
      show |extendZero r q.1.1.1 a| ≤ _
      unfold extendZero
      split_ifs with ha
      · exact ((norm_le_pi_norm q.1.1.1 ⟨a, ha⟩).trans (hC _ ⟨_, q.2.1, rfl⟩)).trans
          (le_max_left _ _)
      · simp
    · rintro i j _ ⟨q, rfl⟩ ha hb u
      obtain ⟨v, hv, hvu⟩ := (isSubmersiveOnAt_cutProj_iff (σ.submersion _ q.2.1) i).1
        (σ.cut_submersive i j _ q.2.1 ha hb) u
      exact ⟨_, ⟨⟨(q.1.1, v), q.2.1, hv⟩, rfl⟩, rfl, hvu⟩
  · rintro ⟨hG, hr, ⟨C, hC⟩, hcut⟩
    obtain ⟨M, f, hM, hf, rfl⟩ := hG.exists_isFamily_of_support (isOpen_boxes I) hr
    have hM' : HigherBord.IsFamily n I M := by
      refine ⟨hM.mem_domain, hM.isCompact_inter, hM.submersion, fun i j x hx ha hb => ?_⟩
      refine (isSubmersiveOnAt_cutProj_iff (hM.submersion x hx) i).2 fun u => ?_
      obtain ⟨_, ⟨q, rfl⟩, hq, hqu⟩ := hcut i j _ ⟨⟨(x, 0), hx, zero_mem _⟩, rfl⟩ ha hb u
      exact ⟨q.1.2, (Total.toInf_injective hq : q.1.1 = x) ▸ q.2.2, hqu⟩
    have hb : Bornology.IsBounded (Prod.fst '' M) := by
      refine isBounded_iff_forall_norm_le.2 ⟨max C 0, ?_⟩
      rintro _ ⟨x, hx, rfl⟩
      refine (pi_norm_le_iff_of_nonneg (le_max_right _ _)).2 fun a => ?_
      have h := hC _ ⟨⟨(x, 0), hx, zero_mem _⟩, rfl⟩ a
      exact le_trans (le_of_eq (by simp [Total.toInf, extendZero])) (h.trans (le_max_left _ _))
    exact (hM'.toPBord hb).exists_strSimplex hf

end HigherBord
