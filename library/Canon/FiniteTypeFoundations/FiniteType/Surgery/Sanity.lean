/-
Tests for surgery rel boundary.
-/
import Canon.FiniteTypeFoundations.FiniteType.Surgery
import Canon.Lemmas.FiniteTypeFoundations.Topology.OpenSolidTori
import Canon.Lemmas.FiniteTypeFoundations.FiniteType.UnknotSurgery
import Canon.Lemmas.FiniteTypeFoundations.Topology.SurgeryExists
import Canon.Lemmas.FiniteTypeFoundations.Topology.SurgeryUnique
import Canon.Lemmas.FiniteTypeFoundations.Topology.TubeTurn
import Canon.Lemmas.FiniteTypeFoundations.Topology.YGraphSurgeries
import Canon.Lemmas.Brouwer.FixedPoint
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Tests for surgery rel boundary

* Link: the smooth regluing of the library is a topological regluing, and smooth surgery on a
  boundaryless 3-manifold is surgery rel boundary.
* Empty link: the results of surgery along the empty link are exactly the spaces homeomorphic to
  `M` compatibly with the parametrisations.
* Invariance: a space homeomorphic to a result, compatibly with the parametrisation, is a result.
* Boundary: a parametrisation that was an embedding is one after surgery.
* Dual link: the surgery is undone by surgery along a link with the same complement.
* Orientations: the directions of the components play no role.
* Existence: a cobordism can be reglued along finitely many disjoint open solid tori.
* Framings in the ball: surgery along a small unknot gives the cube back when the framing is one
  and does not when it is zero.
* Uniqueness: in any space the result is unique up to a compatible homeomorphism, and the cores
  of the solid tori are embedded circles.
* Example: surgery on the core of the solid torus, framed by the product, gives the solid torus
  with meridian and longitude exchanged.
* Non-example: it does not give the solid torus with the parametrisation it had, so surgery does
  change a cobordism and the exchange of the angles matters.
-/

namespace FiniteTypeFoundations.SurgerySanity

noncomputable section

open Set Metric
open scoped Manifold ContDiff

section General

variable {ι X M M' M'' : Type*} [TopologicalSpace M] [TopologicalSpace M'] [TopologicalSpace M'']

omit [TopologicalSpace M] in
/-- Without solid tori the cores are empty. -/
theorem tubeCores_of_isEmpty [IsEmpty ι] (κ : ι → ℝ × ℂ → M) :
    Clasper.GraphClasper.tubeCores κ = ∅ :=
  iUnion_of_empty _

/-- Surgery along the empty link changes nothing but the name of the space. -/
theorem isSurgeryRelBoundary_empty_iff [IsEmpty ι] (κ : ι → ℝ × ℂ → M) (m : X → M)
    (m' : X → M') :
    IsSurgeryRelBoundary κ m m' ↔ ∃ h : M ≃ₜ M', ∀ x, h (m x) = m' x := by
  constructor
  · rintro ⟨-, -, φ, ν, ⟨he, -, -, hcov, -⟩, hm⟩
    rw [tubeCores_of_isEmpty, compl_empty, image_univ, iUnion_of_empty, union_empty] at hcov
    rw [tubeCores_of_isEmpty, compl_empty] at he
    have hφ : Topology.IsOpenEmbedding φ :=
      he.comp (Homeomorph.Set.univ M).symm.isOpenEmbedding
    exact ⟨hφ.isEmbedding.toHomeomorphOfSurjective (range_eq_univ.1 hcov), hm⟩
  · rintro ⟨h, hm⟩
    refine ⟨⟨isEmptyElim, isEmptyElim⟩, fun x => by simp [tubeCores_of_isEmpty], h,
      fun i => isEmptyElim i,
      ⟨?_, ⟨isEmptyElim, isEmptyElim⟩, isEmptyElim, ?_, isEmptyElim⟩, hm⟩
    · rw [tubeCores_of_isEmpty, compl_empty]
      exact h.isOpenEmbedding.comp (Homeomorph.Set.univ M).isOpenEmbedding
    · rw [tubeCores_of_isEmpty, compl_empty, iUnion_of_empty, union_empty, image_univ,
        h.surjective.range_eq]

/-- The result of surgery is determined only up to compatible homeomorphism. -/
theorem IsSurgeryRelBoundary.comp_homeomorph {κ : ι → ℝ × ℂ → M} {m : X → M} {m' : X → M'}
    (h : IsSurgeryRelBoundary κ m m') (e : M' ≃ₜ M'') {m'' : X → M''}
    (he : ∀ x, e (m' x) = m'' x) : IsSurgeryRelBoundary κ m m'' := by
  obtain ⟨hκ, hoff, φ, ν, ⟨hemb, ⟨hc, hinj⟩, hcore, hcov, hglue⟩, hm⟩ := h
  refine ⟨hκ, hoff, e ∘ φ, fun x => e ∘ ν x, ⟨e.isOpenEmbedding.comp hemb,
    ⟨fun x => ⟨e.continuous.comp_continuousOn (hc x).1, e.isOpenMap.comp (hc x).2⟩,
    fun x x' q hq q' hq' => e.injective.eq_iff.trans (hinj x x' q hq q' hq')⟩, ?_, ?_,
    fun x t θ r hr => congrArg e (hglue x t θ r hr)⟩,
    fun x => (congrArg e (hm x)).trans (he x)⟩
  · intro x s hs
    change e (ν x (s, 0)) ∈ (e ∘ φ) '' _ at hs
    rw [image_comp] at hs
    exact hcore x s (e.injective.mem_set_image.1 hs)
  · simp only [image_comp, ← image_iUnion, ← image_union]
    rw [hcov, image_univ, e.surjective.range_eq]

/-- The cores of the solid tori of a surgery are embedded circles. -/
theorem cores_embedded {κ : ι → ℝ × ℂ → M} {m : X → M} {m' : X → M'}
    (h : IsSurgeryRelBoundary κ m m') (x : ι) : κ x (Real.pi, 0) ≠ κ x (0, 0) := by
  intro e
  have e' := ((h.1.2 x x (Real.pi, 0) ⟨trivial, by simp⟩ (0, 0) ⟨trivial, by simp⟩).1 e).2.2
  norm_num [Complex.exp_pi_mul_I] at e'

/-- **The new parametrisation is one.**  If `m` embeds `X`, so does the carried parametrisation:
the regluing is an embedding where the boundary lies. -/
theorem isEmbedding_param [TopologicalSpace X] {κ : ι → ℝ × ℂ → M} {m : X → M} {m' : X → M'}
    (h : IsSurgeryRelBoundary κ m m') (hm : Topology.IsEmbedding m) : Topology.IsEmbedding m' := by
  obtain ⟨-, hoff, φ, ν, ⟨hemb, -⟩, hφ⟩ := h
  rw [show m' = (Clasper.GraphClasper.tubeCores κ)ᶜ.domRestrict φ ∘ codRestrict m _ hoff from
    funext fun x => (hφ x).symm]
  exact hemb.isEmbedding.comp (hm.codRestrict _ hoff)

/-- **The dual link.**  The surgery along finitely many solid tori in a Hausdorff space is undone
by surgery on its result, along a link whose complement is homeomorphic to that of the first. -/
theorem exists_dual_surgery [T2Space M] [Finite ι] {κ : ι → ℝ × ℂ → M} {m : X → M} {m' : X → M'}
    (h : IsSurgeryRelBoundary κ m m') :
    ∃ ν : ι → ℝ × ℂ → M', IsSurgeryRelBoundary ν m' m ∧
      Nonempty ((Clasper.GraphClasper.tubeCores κ)ᶜ.Elem ≃ₜ
        (Clasper.GraphClasper.tubeCores ν)ᶜ.Elem) := by
  classical
  obtain ⟨hκ, hoff, φ, ν, ⟨hemb, hν, hcore, hcov, hglue⟩, hm⟩ := h
  set C := (Clasper.GraphClasper.tubeCores κ)ᶜ with hC
  set D := (Clasper.GraphClasper.tubeCores ν)ᶜ with hD
  have hoffCore : ∀ x t (w : ℂ), w ≠ 0 → ‖w‖ < 1 → κ x (t, w) ∈ C := by
    intro x t w hw hw1 hmem
    obtain ⟨y, s, hs⟩ := mem_iUnion.1 hmem
    exact hw (((hκ.2 y x (s, 0) ⟨trivial, by simp⟩ (t, w)
      ⟨trivial, mem_ball_zero_iff.2 hw1⟩).1 hs).2.1).symm
  have hnorm : ∀ r θ : ℝ, 0 < r → ‖(r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ = r := by
    intro r θ hr
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg hr.le]
  have himg : range (C.domRestrict φ) = D := by
    rw [Set.range_domRestrict]
    refine Subset.antisymm ?_ fun y hy => ?_
    · rintro - ⟨p, hp, rfl⟩ hc
      obtain ⟨x, s, hs⟩ := mem_iUnion.1 hc
      exact hcore x s ⟨p, hp, hs.symm⟩
    · rcases hcov.ge (mem_univ y) with hy' | hy'
      · exact hy'
      · obtain ⟨x, ⟨s, w⟩, ⟨-, hw⟩, rfl⟩ := mem_iUnion.1 hy'
        rw [mem_ball_zero_iff] at hw
        have hw0 : w ≠ 0 := fun e => hy (mem_iUnion.2 ⟨x, s, e ▸ rfl⟩)
        have hn : 0 < ‖w‖ := norm_pos_iff.2 hw0
        refine ⟨κ x (w.arg, (‖w‖ : ℂ) * Complex.exp (((-s : ℝ) : ℂ) * Complex.I)),
          hoffCore _ _ _ (norm_pos_iff.1 (by rwa [hnorm _ _ hn])) (by rwa [hnorm _ _ hn]), ?_⟩
        rw [hglue x w.arg (-s) ‖w‖ ⟨hn, hw⟩, neg_neg, Complex.norm_mul_exp_arg_mul_I]
  let e : C.Elem ≃ₜ D.Elem := hemb.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr himg)
  have he : ∀ p : C.Elem, (e p : M') = φ p := fun _ => rfl
  have hne : M' → Nonempty M := fun y => by
    rcases hcov.ge (mem_univ y) with ⟨p, -, -⟩ | hy
    · exact ⟨p⟩
    · exact ⟨κ (mem_iUnion.1 hy).choose (0, 0)⟩
  let ψ : M' → M := fun y => if hy : y ∈ D then (e.symm ⟨y, hy⟩ : M) else (hne y).some
  have hψ : ∀ p ∈ C, φ p ∈ D ∧ ψ (φ p) = p := by
    intro p hp
    have hpD : φ p ∈ D := he ⟨p, hp⟩ ▸ (e ⟨p, hp⟩).2
    refine ⟨hpD, ?_⟩
    rw [show ψ (φ p) = (e.symm ⟨φ p, hpD⟩ : M) from dif_pos hpD,
      show (⟨φ p, hpD⟩ : D.Elem) = e ⟨p, hp⟩ from Subtype.ext (he ⟨p, hp⟩).symm,
      Homeomorph.symm_apply_apply]
  have hψimg : ψ '' D = C := by
    refine Subset.antisymm ?_ fun p hp => ⟨φ p, (hψ p hp).1, (hψ p hp).2⟩
    rintro - ⟨y, hy, rfl⟩
    rw [show ψ y = (e.symm ⟨y, hy⟩ : M) from dif_pos hy]
    exact (e.symm ⟨y, hy⟩).2
  have hCo : IsOpen C := by
    refine (isClosed_iUnion_of_finite fun x => ?_).isOpen_compl
    have hper : Function.Periodic (fun s : ℝ => κ x (s, 0)) (2 * Real.pi) := fun s => by
      refine (hκ.2 x x _ ⟨trivial, by simp⟩ _ ⟨trivial, by simp⟩).2 ⟨rfl, rfl, ?_⟩
      push_cast
      rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    have hc : Continuous fun s : ℝ => κ x (s, 0) :=
      (hκ.1 x).1.comp_continuous (continuous_id.prodMk continuous_const)
        fun s => ⟨trivial, by simp⟩
    have hk := (isCompact_Icc (a := (0 : ℝ)) (b := 0 + 2 * Real.pi)).image hc
    rw [hper.image_Icc (by positivity)] at hk
    exact hk.isClosed
  refine ⟨ν, ⟨hν, fun x => hm x ▸ (hψ _ (hoff x)).1, ψ, fun x => κ x ∘ Clasper.turn true,
    ⟨?_, hκ.turn fun _ => true, fun x s hs => ?_, ?_, fun x t θ r hr => ?_⟩,
    fun x => hm x ▸ (hψ _ (hoff x)).2⟩, ⟨e⟩⟩
  · rw [show D.domRestrict ψ = Subtype.val ∘ e.symm from
      funext fun y : D.Elem => (dif_pos y.2 : ψ y = _)]
    exact hCo.isOpenEmbedding_subtypeVal.comp e.symm.isOpenEmbedding
  · rw [hψimg] at hs
    exact hs (mem_iUnion.2 ⟨x, -s, by simp [Clasper.turn, Clasper.turnOver]⟩)
  · refine eq_univ_of_forall fun p => ?_
    by_cases hp : p ∈ C
    · exact Or.inl (hψimg.ge hp)
    · obtain ⟨x, s, hs⟩ := mem_iUnion.1 (not_not.1 hp)
      exact Or.inr (mem_iUnion.2 ⟨x, (-s, 0), ⟨trivial, by simp⟩,
        by simpa [Clasper.turn, Clasper.turnOver] using hs⟩)
  · have hp : κ x (θ, (r : ℂ) * Complex.exp (((-t : ℝ) : ℂ) * Complex.I)) ∈ C :=
      hoffCore _ _ _ (norm_pos_iff.1 (by rw [hnorm _ _ hr.1]; exact hr.1))
        (by rw [hnorm _ _ hr.1]; exact hr.2)
    have h' := hglue x θ (-t) r hr
    rw [neg_neg] at h'
    rw [← h', (hψ _ hp).2]
    simp [Clasper.turn, Clasper.turnOver, map_mul, ← Complex.exp_conj]

/-- The directions of the components play no role: a solid torus run backwards, with its disc
reflected, gives the same surgery. -/
theorem isSurgeryRelBoundary_reversed {κ : ι → ℝ × ℂ → M} {m : X → M} {m' : X → M'}
    (h : IsSurgeryRelBoundary κ m m') :
    IsSurgeryRelBoundary (fun x q => κ x (-q.1, starRingEnd ℂ q.2)) m m' :=
  h.turn fun _ => true

end General

section Uniqueness

variable {ι X M M' M'' : Type} [TopologicalSpace M] [TopologicalSpace M'] [TopologicalSpace M'']
  {κ : ι → ℝ × ℂ → M} {φ : M → M'} {ν : ι → ℝ × ℂ → M'} {φ' : M → M''} {ν' : ι → ℝ × ℂ → M''}

/-- The comparison of two regluings is continuous, the pieces being open. -/
theorem continuous_of_comparison (h : IsTopologicalRegluing κ φ ν)
    (h' : IsTopologicalRegluing κ φ' ν') {F : M' → M''}
    (hF : ∀ p ∈ (Clasper.GraphClasper.tubeCores κ)ᶜ, F (φ p) = φ' p)
    (hF' : ∀ x, ∀ q ∈ (univ : Set ℝ) ×ˢ ball (0 : ℂ) 1, F (ν x q) = ν' x q) : Continuous F := by
  obtain ⟨hemb, ⟨hν, -⟩, -, hcov, -⟩ := h
  obtain ⟨hemb', ⟨hν', -⟩, -, -, -⟩ := h'
  refine continuous_iff_continuousAt.2 fun y => ?_
  rcases hcov.ge (mem_univ y) with ⟨p, hp, rfl⟩ | hy
  · refine Filter.Tendsto.mono_left ?_ (hemb.isOpenMap.nhds_le ⟨p, hp⟩)
    rw [Filter.tendsto_map'_iff, hF p hp]
    exact (hemb'.continuous.tendsto ⟨p, hp⟩).congr' (.of_forall fun a => (hF a.1 a.2).symm)
  · obtain ⟨x, q, hq, rfl⟩ := mem_iUnion.1 hy
    refine Filter.Tendsto.mono_left ?_ ((hν x).2.nhds_le ⟨q, hq⟩)
    rw [Filter.tendsto_map'_iff, hF' x q hq]
    exact ((hν' x).1.domRestrict.tendsto ⟨q, hq⟩).congr'
      (.of_forall fun a => (hF' x a.1 a.2).symm)

/-- **The result is unique.**  In any space two results of surgery along the same solid tori
differ by a homeomorphism which respects the parametrisations. -/
theorem exists_homeomorph_of_isSurgeryRelBoundary {m : X → M} {m' : X → M'} {m'' : X → M''}
    (h : IsSurgeryRelBoundary κ m m') (h' : IsSurgeryRelBoundary κ m m'') :
    ∃ F : M' ≃ₜ M'', ∀ x, F (m' x) = m'' x := by
  obtain ⟨⟨-, hinj⟩, hm, φ, ν, hφ, hm'⟩ := h
  obtain ⟨-, -, φ', ν', hφ', hm''⟩ := h'
  have hκ : ∀ x t (w : ℂ), w ≠ 0 → ‖w‖ < 1 →
      κ x (t, w) ∉ Clasper.GraphClasper.tubeCores κ := by
    intro x t w hw hw1 hmem
    obtain ⟨y, s, hs⟩ := mem_iUnion.1 hmem
    exact hw (((hinj y x (s, 0) ⟨trivial, by simp⟩ (t, w)
      ⟨trivial, mem_ball_zero_iff.2 hw1⟩).1 hs).2.1).symm
  obtain ⟨F, hF, hFν⟩ := IsTopologicalRegluing.exists_comparison hκ hφ hφ'
  obtain ⟨G, hG, hGν⟩ := IsTopologicalRegluing.exists_comparison hκ hφ' hφ
  refine ⟨{ toFun := F
            invFun := G
            left_inv := fun a => ?_
            right_inv := fun a => ?_
            continuous_toFun := continuous_of_comparison hφ hφ' hF hFν
            continuous_invFun := continuous_of_comparison hφ' hφ hG hGν }, fun x => ?_⟩
  · rcases hφ.2.2.2.1.ge (mem_univ a) with ⟨p, hp, rfl⟩ | ha
    · rw [hF p hp, hG p hp]
    · obtain ⟨x, q, hq, rfl⟩ := mem_iUnion.1 ha
      rw [hFν x q hq, hGν x q hq]
  · rcases hφ'.2.2.2.1.ge (mem_univ a) with ⟨p, hp, rfl⟩ | ha
    · rw [hG p hp, hF p hp]
    · obtain ⟨x, q, hq, rfl⟩ := mem_iUnion.1 ha
      rw [hGν x q hq, hFν x q hq]
  · exact (congrArg F (hm' x)).symm.trans ((hF _ (hm x)).trans (hm'' x))

end Uniqueness

section Smooth

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
  [IsManifold I' 1 M'] {ι : Type*}

/-- The smooth regluing of the library, with the complement an open piece, is a topological
regluing. -/
theorem isTopologicalRegluing_of_isTubeRegluing {o : Manifold.Orientation I M}
    {o' : Manifold.Orientation I' M'} {κ : ι → ℝ × ℂ → M} {f : M → M'}
    {ν : ι → ℝ × ℂ → M'} (h : Clasper.IsTubeRegluing o κ o' f ν)
    (he : Topology.IsOpenEmbedding ((Clasper.GraphClasper.tubeCores κ)ᶜ.domRestrict f))
    (hν : ∀ x, IsOpenMap (((univ : Set ℝ) ×ˢ ball (0 : ℂ) 1).domRestrict (ν x))) :
    IsTopologicalRegluing κ f ν :=
  ⟨he, ⟨fun x => ⟨(h.2.2.2.1 x).continuousOn, hν x⟩, h.2.2.2.2.2.1⟩, h.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2⟩

end Smooth

section Manifold3

variable {M M' : Type} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) 1 M] [TopologicalSpace M']
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M'] [IsManifold (𝓡 3) 1 M'] {ι X : Type}

/-- **Link.**  Smooth integral surgery on a 3-manifold without boundary, along framed solid tori
whose link misses the parametrised set, is surgery rel boundary. -/
theorem isSurgeryRelBoundary_of_isFramedSurgery {o : Manifold.Orientation (𝓡 3) M}
    {o' : Manifold.Orientation (𝓡 3) M'} {κ : ι → ℝ × ℂ → M} {f : M → M'}
    {ν : ι → ℝ × ℂ → M'} (h : Clasper.IsFramedSurgery o κ o' f ν) (m : X → M)
    (hm : ∀ x, m x ∉ Clasper.GraphClasper.tubeCores κ) :
    IsSurgeryRelBoundary κ m (f ∘ m) := by
  obtain ⟨hκ, hf, hfi, -, hνs, -, hνi, hcore, hcov, hglue⟩ := h
  have hM : ∀ q : M', ∃ ψ : OpenPartialHomeomorph M' (EuclideanHalfSpace 3), q ∈ ψ.source :=
    fun p => ⟨(chartAt _ p).trans (EuclideanHalfSpace.expChart 3), by simp⟩
  have hC : IsOpen (Clasper.GraphClasper.tubeCores κ)ᶜ :=
    (isCompact_tubeCores_of_isFramedTubes hκ).isClosed.isOpen_compl
  have hφ : Topology.IsOpenEmbedding ((Clasper.GraphClasper.tubeCores κ)ᶜ.domRestrict f) := by
    refine .of_continuous_injective_isOpenMap hf.continuousOn.domRestrict
      (injOn_iff_injective.1 hfi) (Brouwer.isOpenMap_of_continuous_of_injective
        (E := EuclideanSpace ℝ (Fin 3)) (F := EuclideanSpace ℝ (Fin 3)) rfl
        continuous_subtype_val Subtype.val_injective (fun p => ?_) hM hf.continuousOn.domRestrict
        (injOn_iff_injective.1 hfi))
    have : Nonempty ↥(Clasper.GraphClasper.tubeCores κ)ᶜ := ⟨p⟩
    exact ⟨(hC.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph _).trans (chartAt _ p.1),
      by simp⟩
  have hν := isOpenSolidTori_of_injective hM (fun x => (hνs x).continuousOn) hνi
  have hκo : IsOpenSolidTori κ :=
    isOpenSolidTori_comp_of_isFramedTubes hκ (Homeomorph.refl M).isOpenEmbedding
  exact ⟨hκo, hm, f, ν, ⟨hφ, hν, hcore, hcov, hglue⟩, fun _ => rfl⟩

end Manifold3

/-! ### The core of the solid torus -/

/-- The closed disc. -/
abbrev Disc : Type := ↥(closedBall (0 : ℂ) 1)

/-- The solid torus. -/
abbrev SolidTorus : Type := Circle × Disc

/-- The radial projection to the closed disc, halved. -/
def halfDisc (w : ℂ) : Disc :=
  ⟨((2 * max 1 ‖w‖ : ℝ)⁻¹ : ℝ) • w, by
    have h : 0 < max 1 ‖w‖ := lt_of_lt_of_le one_pos (le_max_left _ _)
    rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg (by positivity),
      inv_mul_le_iff₀ (by positivity)]
    linarith [le_max_right 1 ‖w‖]⟩

/-- On the unit disc it is halving. -/
theorem coe_halfDisc {w : ℂ} (h : ‖w‖ ≤ 1) : (halfDisc w : ℂ) = w / 2 := by
  show ((2 * max 1 ‖w‖ : ℝ)⁻¹ : ℝ) • w = w / 2
  rw [max_eq_left h, Complex.real_smul]
  push_cast
  ring

/-- The halving is continuous. -/
theorem continuous_halfDisc : Continuous halfDisc := by
  refine Continuous.subtype_mk (Continuous.smul (Continuous.inv₀
    (continuous_const.mul (continuous_const.max continuous_norm)) fun w => ?_)
    continuous_id) _
  have : 0 < max 1 ‖w‖ := lt_of_lt_of_le one_pos (le_max_left _ _)
  exact (by positivity : (0 : ℝ) < 2 * max 1 ‖w‖).ne'

/-- The solid torus of radius `1/2` around the core, framed by the product. -/
def coreTube : Unit → ℝ × ℂ → SolidTorus := fun _ q => (Circle.exp q.1, halfDisc q.2)

/-- The standard parametrisation of the boundary: longitude, then meridian. -/
def param (x : Circle × Circle) : SolidTorus :=
  (x.1, ⟨(x.2 : ℂ), by rw [mem_closedBall_zero_iff, Circle.norm_coe]⟩)

/-- The parametrisation with meridian and longitude exchanged. -/
def exchangedParam (x : Circle × Circle) : SolidTorus :=
  (x.2⁻¹, ⟨(x.1 : ℂ), by rw [mem_closedBall_zero_iff, Circle.norm_coe]⟩)

/-- The cores of the tube are the core of the solid torus. -/
theorem tubeCores_coreTube :
    Clasper.GraphClasper.tubeCores coreTube = {p : SolidTorus | (p.2 : ℂ) = 0} := by
  ext p
  simp only [Clasper.GraphClasper.tubeCores, mem_iUnion, mem_range, coreTube, exists_const,
    mem_ofPred_eq]
  constructor
  · rintro ⟨t, rfl⟩
    simp [coe_halfDisc]
  · intro hp
    obtain ⟨t, ht⟩ := Circle.exp_surjective p.1
    exact ⟨t, Prod.ext ht (Subtype.ext (by rw [coe_halfDisc (by simp), hp, zero_div]))⟩

/-- The direction of a non-zero complex number, `1` at `0`. -/
def phase (w : ℂ) : Circle :=
  if h : w = 0 then 1 else
    ⟨w / (‖w‖ : ℂ), mem_sphere_zero_iff_norm.2 (by simp [h])⟩

/-- The value of the direction. -/
theorem coe_phase {w : ℂ} (h : w ≠ 0) : (phase w : ℂ) = w / (‖w‖ : ℂ) := by
  have e : phase w = ⟨w / (‖w‖ : ℂ), mem_sphere_zero_iff_norm.2 (by simp [h])⟩ := dif_neg h
  rw [e]

/-- The direction is continuous away from zero. -/
theorem continuousOn_phase : ContinuousOn phase {w | w ≠ 0} := by
  refine Topology.IsInducing.subtypeVal.continuousOn_iff.2 ?_
  refine (ContinuousOn.div continuousOn_id
    (Complex.continuous_ofReal.comp continuous_norm).continuousOn ?_).congr
      fun w hw => coe_phase hw
  intro w hw
  simpa using hw

/-- The norm times the direction. -/
theorem norm_mul_phase {w : ℂ} (h : w ≠ 0) : (‖w‖ : ℂ) * (phase w : ℂ) = w := by
  rw [coe_phase h, mul_div_cancel₀]
  simpa using h

/-- The direction of a positive multiple of a point of the circle. -/
theorem phase_mul_circle {r : ℝ} (hr : 0 < r) (a : Circle) : phase ((r : ℂ) * a) = a := by
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  ext
  rw [coe_phase (mul_ne_zero hr' a.coe_ne_zero), norm_mul, Circle.norm_coe, mul_one,
    Complex.norm_real, Real.norm_of_nonneg hr.le, mul_div_cancel_left₀ _ hr']

/-- The point with radius `‖p.2‖` and direction `a`. -/
def radial (p : SolidTorus) (a : Circle) : Disc :=
  ⟨(‖(p.2 : ℂ)‖ : ℂ) * a, by
    rw [mem_closedBall_zero_iff, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
      norm_norm]
    exact mem_closedBall_zero_iff.1 p.2.2⟩

/-- The exchange of the two angles off the core. -/
def exchange (p : SolidTorus) : SolidTorus := ((phase p.2)⁻¹, radial p p.1)

/-- Its inverse. -/
def exchangeInv (p : SolidTorus) : SolidTorus := (phase p.2, radial p p.1⁻¹)

/-- The radial point is off the core. -/
theorem radial_ne_zero {p : SolidTorus} (hp : (p.2 : ℂ) ≠ 0) (a : Circle) :
    (radial p a : ℂ) ≠ 0 :=
  mul_ne_zero (by simpa using hp) a.coe_ne_zero

/-- The exchanges are inverse off the core. -/
theorem exchangeInv_exchange {p : SolidTorus} (hp : (p.2 : ℂ) ≠ 0) :
    exchangeInv (exchange p) = p := by
  have hpos : 0 < ‖(p.2 : ℂ)‖ := norm_pos_iff.2 hp
  refine Prod.ext (phase_mul_circle hpos p.1) (Subtype.ext ?_)
  show ((‖(‖(p.2 : ℂ)‖ : ℂ) * (p.1 : ℂ)‖ : ℝ) : ℂ) * (((phase p.2)⁻¹⁻¹ : Circle) : ℂ) = _
  rw [inv_inv, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, norm_norm,
    norm_mul_phase hp]

/-- The exchanges are inverse off the core, the other way round. -/
theorem exchange_exchangeInv {p : SolidTorus} (hp : (p.2 : ℂ) ≠ 0) :
    exchange (exchangeInv p) = p := by
  have hpos : 0 < ‖(p.2 : ℂ)‖ := norm_pos_iff.2 hp
  refine Prod.ext ?_ (Subtype.ext ?_)
  · show (phase ((‖(p.2 : ℂ)‖ : ℂ) * ((p.1⁻¹ : Circle) : ℂ)))⁻¹ = p.1
    rw [phase_mul_circle hpos, inv_inv]
  · show ((‖(‖(p.2 : ℂ)‖ : ℂ) * ((p.1⁻¹ : Circle) : ℂ)‖ : ℝ) : ℂ) * (phase p.2 : ℂ) = _
    rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, norm_norm, norm_mul_phase hp]

/-- Inversion of the circle is continuous. -/
theorem continuous_circleInv : Continuous fun a : Circle => a⁻¹ := by
  refine Topology.IsInducing.subtypeVal.continuous_iff.2 ?_
  exact (Complex.continuous_conj.comp continuous_subtype_val).congr
    fun a => (Circle.coe_inv_eq_conj a).symm

/-- The exchange is continuous off the core. -/
theorem continuousOn_exchange : ContinuousOn exchange {p : SolidTorus | (p.2 : ℂ) ≠ 0} := by
  refine ContinuousOn.prodMk ?_ ?_
  · exact continuous_circleInv.comp_continuousOn (continuousOn_phase.comp
      (continuous_subtype_val.comp continuous_snd).continuousOn fun p hp => hp)
  · refine (Continuous.subtype_mk ?_ _).continuousOn
    fun_prop

/-- The inverse exchange is continuous off the core. -/
theorem continuousOn_exchangeInv :
    ContinuousOn exchangeInv {p : SolidTorus | (p.2 : ℂ) ≠ 0} := by
  refine ContinuousOn.prodMk ?_ ?_
  · exact continuousOn_phase.comp
      (continuous_subtype_val.comp continuous_snd).continuousOn fun p hp => hp
  · refine (Continuous.subtype_mk ?_ _).continuousOn
    exact (Complex.continuous_ofReal.comp (continuous_norm.comp
      (continuous_subtype_val.comp continuous_snd))).mul
      (continuous_subtype_val.comp (continuous_circleInv.comp continuous_fst))

/-- The tube around the core embeds an open solid torus. -/
theorem isOpenSolidTori_coreTube : IsOpenSolidTori coreTube := by
  have ho : IsOpenMap ((ball (0 : ℂ) 1).domRestrict halfDisc) := by
    intro W hW
    obtain ⟨O, hO, rfl⟩ := isOpen_induced_iff.1 hW
    have e : (ball (0 : ℂ) 1).domRestrict halfDisc '' (Subtype.val ⁻¹' O) =
        (fun d : Disc => (2 : ℂ) * d) ⁻¹' (O ∩ ball (0 : ℂ) 1) := by
      ext d
      constructor
      · rintro ⟨⟨w, hw⟩, hwO, rfl⟩
        have h2 : (2 : ℂ) * (halfDisc w : ℂ) = w := by
          rw [coe_halfDisc (mem_ball_zero_iff.1 hw).le]
          ring
        show (2 : ℂ) * (halfDisc w : ℂ) ∈ O ∩ ball (0 : ℂ) 1
        rw [h2]
        exact ⟨hwO, hw⟩
      · rintro ⟨hdO, hd⟩
        exact ⟨⟨_, hd⟩, hdO, Subtype.ext (by
          show (halfDisc ((2 : ℂ) * d) : ℂ) = d
          rw [coe_halfDisc (mem_ball_zero_iff.1 hd).le]
          ring)⟩
    rw [e]
    exact (hO.inter isOpen_ball).preimage (by fun_prop)
  refine ⟨fun x => ⟨?_, ?_⟩, ?_⟩
  · exact ((Circle.exp.continuous.comp continuous_fst).prodMk
      (continuous_halfDisc.comp continuous_snd)).continuousOn
  · exact (isLocalHomeomorph_circleExp.isOpenMap.prodMap ho).comp
      ((Homeomorph.Set.prod (univ : Set ℝ) (ball (0 : ℂ) 1)).trans
        ((Homeomorph.Set.univ ℝ).prodCongr (Homeomorph.refl _))).isOpenMap
  · rintro ⟨⟩ ⟨⟩ q ⟨-, hq⟩ q' ⟨-, hq'⟩
    rw [mem_ball_zero_iff] at hq hq'
    simp only [coreTube, Prod.mk.injEq, true_and, coe_halfDisc hq.le,
      coe_halfDisc hq'.le, ← Circle.coe_exp, Subtype.coe_inj.symm]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨by linear_combination 2 * h2, congrArg Subtype.val h1⟩
    · rintro ⟨h1, h2⟩
      exact ⟨Subtype.ext h2, by rw [h1]⟩

/-- Example: surgery on the core of the solid torus exchanges meridian and longitude. -/
theorem isSurgeryRelBoundary_solidTorusCore :
    IsSurgeryRelBoundary coreTube param exchangedParam := by
  refine ⟨isOpenSolidTori_coreTube, fun x hx => ?_, exchange, coreTube,
    ⟨?_, isOpenSolidTori_coreTube, ?_, ?_, ?_⟩, ?_⟩
  · rw [tubeCores_coreTube] at hx
    exact x.2.coe_ne_zero hx
  · rw [tubeCores_coreTube]
    let e : {p : SolidTorus | (p.2 : ℂ) = 0}ᶜ.Elem ≃ₜ {p : SolidTorus | (p.2 : ℂ) = 0}ᶜ.Elem :=
      { toFun := fun p => ⟨exchange p, radial_ne_zero p.2 _⟩
        invFun := fun p => ⟨exchangeInv p, radial_ne_zero p.2 _⟩
        left_inv := fun p => Subtype.ext (exchangeInv_exchange p.2)
        right_inv := fun p => Subtype.ext (exchange_exchangeInv p.2)
        continuous_toFun :=
          (continuousOn_exchange.comp_continuous continuous_subtype_val fun p => p.2).subtype_mk _
        continuous_invFun :=
          (continuousOn_exchangeInv.comp_continuous continuous_subtype_val
            fun p => p.2).subtype_mk _ }
    have hopen : IsOpen {p : SolidTorus | (p.2 : ℂ) = 0}ᶜ :=
      (isClosed_singleton.preimage
        (continuous_subtype_val.comp continuous_snd)).isOpen_compl
    exact hopen.isOpenEmbedding_subtypeVal.comp e.isOpenEmbedding
  · rintro ⟨⟩ s ⟨p, hp, h⟩
    rw [tubeCores_coreTube] at hp
    refine radial_ne_zero hp p.1 ?_
    have h2 : radial p p.1 = halfDisc 0 := congrArg Prod.snd h
    rw [h2, coe_halfDisc (by simp), zero_div]
  · refine eq_univ_of_forall fun p => ?_
    by_cases hp : (p.2 : ℂ) = 0
    · obtain ⟨t, ht⟩ := Circle.exp_surjective p.1
      exact Or.inr (mem_iUnion.2 ⟨(), (t, 0), ⟨trivial, by simp⟩,
        Prod.ext ht (Subtype.ext (by
          show (halfDisc 0 : ℂ) = _
          rw [coe_halfDisc (by simp), hp, zero_div]))⟩)
    · exact Or.inl ⟨exchangeInv p, by rw [tubeCores_coreTube]; exact radial_ne_zero hp _,
        exchange_exchangeInv hp⟩
  · rintro ⟨⟩ t θ r ⟨hr, hr1⟩
    have hw : ‖(r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ ≤ 1 := by
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg hr.le]
      exact hr1.le
    have hw' : ‖(r : ℂ) * Complex.exp ((t : ℂ) * Complex.I)‖ ≤ 1 := by
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg hr.le]
      exact hr1.le
    refine Prod.ext ?_ (Subtype.ext ?_)
    · show (phase (halfDisc _ : ℂ))⁻¹ = Circle.exp (-θ)
      have e : (halfDisc ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) : ℂ) =
          ((r / 2 : ℝ) : ℂ) * (Circle.exp θ : ℂ) := by
        rw [coe_halfDisc hw, Circle.coe_exp]
        push_cast
        ring
      rw [e, phase_mul_circle (by positivity), Circle.exp_neg]
    · show ((‖(halfDisc _ : ℂ)‖ : ℝ) : ℂ) * (Circle.exp t : ℂ) = (halfDisc _ : ℂ)
      rw [coe_halfDisc hw, coe_halfDisc hw', Circle.coe_exp, norm_div, norm_mul,
        Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_of_nonneg hr.le]
      norm_num
      ring
  · intro x
    refine Prod.ext ?_ (Subtype.ext ?_)
    · show (phase (x.2 : ℂ))⁻¹ = x.2⁻¹
      rw [show (x.2 : ℂ) = ((1 : ℝ) : ℂ) * x.2 by simp, phase_mul_circle one_pos]
    · show ((‖(x.2 : ℂ)‖ : ℝ) : ℂ) * (x.1 : ℂ) = _
      rw [Circle.norm_coe, Complex.ofReal_one, one_mul]
      rfl

/-- Non-example: surgery on the core of a solid torus, here in the open solid torus around
the closed one, does not give back the space with its parametrised torus, since the longitude
would bound a disc: surgery changes a cobordism and the exchange of the angles matters. -/
theorem not_isSurgeryRelBoundary_solidTorusCore_same :
    ¬ IsSurgeryRelBoundary (fun (_ : Unit) (q : ℝ × ℂ) => (Circle.exp q.1, q.2 / 2))
        (fun x : Circle × Circle => (x.1, (x.2 : ℂ)))
        (fun x : Circle × Circle => (x.1, (x.2 : ℂ))) := by
  rintro ⟨-, -, φ, ν, ⟨hemb, ⟨hc, -⟩, -, -, hglue⟩, hm⟩
  let κ : Unit → ℝ × ℂ → Circle × ℂ := fun _ q => (Circle.exp q.1, q.2 / 2)
  let seg : ℂ → Circle × ℂ := fun z => (phase z, (‖z‖ : ℂ))
  let D : ℂ → ℂ := fun z => if ‖z‖ < 1 / 2 then ((ν () (0, 2 * z)).1 : ℂ) else ((φ (seg z)).1 : ℂ)
  have hseg : ∀ z, z ≠ 0 → seg z ∈ (Clasper.GraphClasper.tubeCores κ)ᶜ := by
    intro z hz h
    obtain ⟨⟨⟩, t, ht⟩ := mem_iUnion.1 h
    exact hz (norm_eq_zero.1 (Complex.ofReal_eq_zero.1
      ((congrArg Prod.snd ht).symm.trans (zero_div 2))))
  have hagree : ∀ z : ℂ, z ≠ 0 → ‖z‖ < 1 / 2 → φ (seg z) = ν () (0, 2 * z) := by
    intro z hz hlt
    obtain ⟨t, ht⟩ := Circle.exp_surjective (phase z)
    have hpos : 0 < ‖z‖ := norm_pos_iff.2 hz
    have := hglue () t 0 (2 * ‖z‖) ⟨by positivity, by linarith⟩
    have e1 : κ () (t, ((2 * ‖z‖ : ℝ) : ℂ) * Complex.exp (((0 : ℝ) : ℂ) * Complex.I)) = seg z :=
      Prod.ext ht (by simp [κ, seg])
    have e2 : ((2 * ‖z‖ : ℝ) : ℂ) * Complex.exp ((t : ℂ) * Complex.I) = 2 * z := by
      rw [← Circle.coe_exp, ht]
      push_cast
      rw [mul_assoc, norm_mul_phase hz]
    rw [neg_zero] at this
    rw [← e1, ← e2]
    exact this
  have hout : ContinuousOn (fun z => ((φ (seg z)).1 : ℂ)) {z | z ≠ 0} := by
    have h1 : Continuous fun z : {z : ℂ // z ≠ 0} =>
        (⟨seg z, hseg z z.2⟩ : ((Clasper.GraphClasper.tubeCores κ)ᶜ : Set (Circle × ℂ))) :=
      ((continuousOn_phase.prodMk
        (Complex.continuous_ofReal.comp continuous_norm).continuousOn).comp_continuous
          continuous_subtype_val fun z => z.2).subtype_mk _
    exact continuousOn_iff_continuous_domRestrict.2
      (continuous_subtype_val.comp (continuous_fst.comp (hemb.continuous.comp h1)))
  have hin : ContinuousOn (fun z => ((ν () (0, 2 * z)).1 : ℂ)) (ball (0 : ℂ) (1 / 2)) := by
    refine (continuous_subtype_val.comp continuous_fst).comp_continuousOn
      ((hc ()).1.comp (by fun_prop) fun z hz => ⟨trivial, ?_⟩)
    rw [mem_ball_zero_iff] at hz ⊢
    rw [norm_mul, Complex.norm_ofNat]
    linarith
  have hD : Continuous D := by
    refine continuous_iff_continuousAt.2 fun z => ?_
    rcases eq_or_ne z 0 with rfl | hz
    · refine (hin.continuousAt (isOpen_ball.mem_nhds (by simp))).congr ?_
      filter_upwards [ball_mem_nhds (0 : ℂ) (ε := 1 / 2) (by norm_num)] with y hy
      rw [mem_ball_zero_iff] at hy
      simp only [D, hy, if_true]
    · refine (hout.continuousAt (isOpen_ne.mem_nhds hz)).congr ?_
      filter_upwards [isOpen_ne.mem_nhds hz] with y hy
      by_cases h : ‖y‖ < 1 / 2
      · simp only [D, h, if_true, hagree y hy h]
      · simp only [D, h, if_false]
  refine Brouwer.not_exists_retraction (E := ℂ) hD.continuousOn (fun z _ => ?_) fun z hz => ?_
  · simp only [D]
    split_ifs <;> exact Circle.norm_coe _
  · have h0 : z ≠ 0 := fun h => by simp [h] at hz
    have : φ (phase z, ((1 : Circle) : ℂ)) = (phase z, ((1 : Circle) : ℂ)) := hm (phase z, 1)
    have e : seg z = (phase z, ((1 : Circle) : ℂ)) := by simp [seg, hz]
    rw [← e] at this
    simp only [D, hz, show ¬ ((1 : ℝ) < 1 / 2) by norm_num, if_false]
    rw [this]
    have h := norm_mul_phase h0
    rw [hz, Complex.ofReal_one, one_mul] at h
    simp [seg, h]

/-! ### Existence, and framings in the ball -/

/-- Existence: a cobordism can be reglued along finitely many disjoint open solid tori. -/
theorem exists_surgery {g f : ℕ} (M : Cobordism g f) {ι : Type} [Finite ι]
    {κ : ι → ℝ × ℂ → M.carrier} (h : IsOpenSolidTori κ) :
    ∃ N : Cobordism g f, IsSurgeryRelBoundary κ M.param N.param :=
  M.exists_isSurgeryRelBoundary κ (fun x => (h.1 x).1) h.2

/-- In a ball the surgery depends on the framing: along a small unknot in the cube it gives the
cube back when the framing is one, and does not when the framing is zero. -/
theorem unknot_framings :
    IsSurgeryRelBoundary (fun (_ : Unit) p => (cubeRetraction (unknotTube 1 p : Space) :
        standardCube)) cubeParam cubeParam ∧
      ¬ IsSurgeryRelBoundary (fun (_ : Unit) p => (cubeRetraction (unknotTube 0 p : Space) :
        standardCube)) cubeParam cubeParam :=
  ⟨isSurgeryRelBoundary_unknot_one, not_isSurgeryRelBoundary_unknot_zero fun _ _ => rfl⟩

end

end FiniteTypeFoundations.SurgerySanity
