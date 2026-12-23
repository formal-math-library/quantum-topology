/-
The smooth closed completion of a punctured surface that is a regular level.
-/
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.HandleAddition.EndMatch
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.HandleAddition.LevelSurface
import Canon.Bridge.Proofs.Surface.Ends.Charts
import Canon.Other.Proofs.Lemmas.Manifold.FibredClass.SmoothOrientation
import Canon.Other.Proofs.Lemmas.Manifold.Open.EuclideanSubset
import Canon.Other.Proofs.Lemmas.Manifold.Open.Submanifold

/-!
# Completion of a punctured level

A regular level on an open set of a three-manifold that is homeomorphic to a closed orientable
surface without finitely many points is a level side of a closed oriented smooth surface: the
level has smooth end charts, and filling them gives a smooth surface homeomorphic to the given
one.

## Main results

* `CyclicSurgery.exists_isManifold_endCompletion`
* `CyclicSurgery.exists_levelSide`
-/

noncomputable section

open Set Metric Function Filter Topology Canon
open HomologyTheories (EndCompletion)
open scoped Manifold ContDiff

namespace CyclicSurgery

/-- **The smooth completion.**  The completion of a smooth surface at smooth end charts is smooth,
and the surface is included diffeomorphically. -/
theorem exists_isManifold_endCompletion {X : Type*} [TopologicalSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
    [IsManifold (𝓡 2) ∞ X] {ι : Type*} {e : ι → OpenPartialHomeomorph ℂ X}
    (he : Surface.IsEndCharts e)
    (hd : ∀ j, ∀ z ≠ 0, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ (e j) z) :
    ∃ _ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) (EndCompletion e),
      IsManifold (𝓡 2) ∞ (EndCompletion e) ∧
      IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ (EndCompletion.inclusion e) := by
  classical
  rcases isEmpty_or_nonempty X with hX | hX
  · have : IsEmpty ι := ⟨fun j => hX.elim (e j 1)⟩
    let : IsEmpty (EndCompletion e) := ⟨Sum.elim hX.elim this.elim⟩
    let : ChartedSpace (EuclideanSpace ℝ (Fin 2)) (EndCompletion e) :=
      { atlas := ∅, chartAt := isEmptyElim, mem_chart_source := isEmptyElim,
        chart_mem_atlas := isEmptyElim }
    exact ⟨this, isManifold_of_contDiffOn (𝓡 2) ∞ _ fun c _ hc => absurd hc (notMem_empty c),
      isEmptyElim⟩
  let r : ℂ ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    Complex.orthonormalBasisOneI.repr.toContinuousLinearEquiv
  have hφ := EndCompletion.isOpenEmbedding_inclusion (e := e)
  let φ := hφ.toOpenPartialHomeomorph (EndCompletion.inclusion e)
  have hφl : ∀ x, φ.symm (EndCompletion.inclusion e x) = x := fun x => φ.left_inv (mem_univ x)
  let ψ := fun j => (EndCompletion.isOpenEmbedding_endMap he j).toOpenPartialHomeomorph
    (EndCompletion.endMap e j)
  have hψl : ∀ j z, (ψ j).symm (EndCompletion.endMap e j z) = z := fun j z =>
    (ψ j).left_inv (mem_univ z)
  let C₁ : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin 2)) →
      OpenPartialHomeomorph (EndCompletion e) (EuclideanSpace ℝ (Fin 2)) :=
    fun c => φ.symm.trans c
  let C₂ : ι → OpenPartialHomeomorph (EndCompletion e) (EuclideanSpace ℝ (Fin 2)) :=
    fun j => (ψ j).symm.trans r.toHomeomorph.toOpenPartialHomeomorph
  -- the end charts are smooth with smooth inverses
  have hes : ∀ j, ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 2) ∞ (e j) {0}ᶜ := fun j z hz =>
    (hd j z hz).contMDiffAt.contMDiffWithinAt
  have hes' : ∀ j, ContMDiffOn (𝓡 2) 𝓘(ℝ, ℂ) ∞ (e j).symm (e j).target := fun j x hx => by
    have hz : (e j).symm x ≠ 0 := he.ne_zero_of_mem_source ((e j).map_target hx)
    have h := hd j _ hz
    have hxe : e j ((e j).symm x) = x := (e j).right_inv hx
    refine (ContMDiffAt.congr_of_eventuallyEq (hxe ▸ h.localInverse_contMDiffAt) ?_)
      |>.contMDiffWithinAt
    have h1 : ∀ᶠ y in 𝓝 (e j ((e j).symm x)), h.localInverse y ∈ (e j).source :=
      (h.localInverse_contMDiffAt.continuousAt).preimage_mem_nhds (by
        rw [show h.localInverse (e j ((e j).symm x)) = (e j).symm x from
          h.localInverse_left_inv h.localInverse_mem_target]
        exact (e j).open_source.mem_nhds ((e j).map_target hx))
    have h2 := h.localInverse_eventuallyEq_right
    rw [hxe] at h1 h2
    filter_upwards [h1, h2] with y hy1 hy2
    conv_lhs => rw [← show e j (h.localInverse y) = y from hy2, (e j).left_inv hy1]
  -- points in both kinds of charts
  have hmix : ∀ j {x}, EndCompletion.inclusion e x ∈ (ψ j).target →
      x ∈ (e j).target ∧ (ψ j).symm (EndCompletion.inclusion e x) = (e j).symm x := by
    intro j x hx
    rw [IsOpenEmbedding.toOpenPartialHomeomorph_target] at hx
    obtain ⟨z, hz⟩ := hx
    have hz0 : z ≠ 0 := fun h => by
      rw [h, EndCompletion.endMap_zero] at hz; exact Sum.inr_ne_inl hz
    have hzx : e j z = x := Sum.inl_injective ((EndCompletion.endMap_of_ne j hz0).symm.trans hz)
    refine ⟨hzx ▸ he.mem_target hz0, ?_⟩
    rw [← hz, hψl, ← hzx, (e j).left_inv (he.mem_source hz0)]
  let cs : ChartedSpace (EuclideanSpace ℝ (Fin 2)) (EndCompletion e) :=
    { atlas := C₁ '' atlas (EuclideanSpace ℝ (Fin 2)) X ∪ range C₂
      chartAt := Sum.elim (fun x => C₁ (chartAt (EuclideanSpace ℝ (Fin 2)) x)) C₂
      mem_chart_source := by
        rintro (x | j)
        · refine ⟨φ.map_source (mem_univ x), ?_⟩
          show φ.symm (EndCompletion.inclusion e x) ∈ (chartAt (EuclideanSpace ℝ (Fin 2)) x).source
          rw [hφl]
          exact mem_chart_source (EuclideanSpace ℝ (Fin 2)) x
        · refine ⟨?_, mem_univ _⟩
          show Sum.inr j ∈ (ψ j).target
          rw [IsOpenEmbedding.toOpenPartialHomeomorph_target]
          exact ⟨0, EndCompletion.endMap_zero j⟩
      chart_mem_atlas := by
        rintro (x | j)
        exacts [.inl ⟨_, chart_mem_atlas (EuclideanSpace ℝ (Fin 2)) x, rfl⟩, .inr ⟨j, rfl⟩] }
  have hm : IsManifold (𝓡 2) ∞ (EndCompletion e) := by
    refine isManifold_of_contDiffOn (𝓡 2) ∞ _ ?_
    intro a b ha hb
    simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.id_comp,
      Function.comp_id, preimage_id, range_id, inter_univ]
    refine contMDiffOn_iff_contDiffOn.1 ?_
    rcases ha with ⟨c, hc, rfl⟩ | ⟨j, rfl⟩ <;> rcases hb with ⟨c', hc', rfl⟩ | ⟨l, rfl⟩
    · refine ((contMDiffOn_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hc')).comp
        ((contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hc)).mono
          fun y hy => hy.1.1) fun y hy => ?_).congr fun y hy => ?_
      · have := hy.2.2
        change φ.symm (EndCompletion.inclusion e (c.symm y)) ∈ c'.source at this
        rwa [hφl] at this
      · show c' (φ.symm (EndCompletion.inclusion e (c.symm y))) = c' (c.symm y)
        rw [hφl]
    · refine (r.contDiff.contMDiff.comp_contMDiffOn ((hes' l).comp
        ((contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hc)).mono
          fun y hy => hy.1.1) fun y hy => (hmix l hy.2.1).1)).congr fun y hy => ?_
      show r ((ψ l).symm (EndCompletion.inclusion e (c.symm y))) = r ((e l).symm (c.symm y))
      exact congrArg r (hmix l hy.2.1).2
    · have hne : ∀ y ∈ ((C₂ j).symm.trans (C₁ c')).source,
          r.symm y ≠ 0 ∧ φ.symm (EndCompletion.endMap e j (r.symm y)) = e j (r.symm y) := by
        intro y hy
        have hyt := hy.2.1
        change EndCompletion.endMap e j (r.symm y) ∈ φ.target at hyt
        rw [IsOpenEmbedding.toOpenPartialHomeomorph_target] at hyt
        have h0 : r.symm y ≠ 0 := fun h => by
          obtain ⟨x, hx⟩ := hyt
          rw [h, EndCompletion.endMap_zero] at hx
          exact Sum.inl_ne_inr hx
        exact ⟨h0, by rw [EndCompletion.endMap_of_ne j h0, hφl]⟩
      refine ((contMDiffOn_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hc')).comp
        ((hes j).comp (r.symm.contDiff.contMDiff.contMDiffOn) fun y hy => (hne y hy).1)
          fun y hy => ?_).congr fun y hy => ?_
      · have := hy.2.2
        change φ.symm (EndCompletion.endMap e j (r.symm y)) ∈ c'.source at this
        rw [(hne y hy).2] at this
        exact this
      · show c' (φ.symm (EndCompletion.endMap e j (r.symm y))) = c' (e j (r.symm y))
        rw [(hne y hy).2]
    · refine contMDiff_id.contMDiffOn.congr fun y hy => ?_
      have hyt := hy.2.1
      change EndCompletion.endMap e j (r.symm y) ∈ (ψ l).target at hyt
      rw [IsOpenEmbedding.toOpenPartialHomeomorph_target] at hyt
      obtain ⟨w, hw⟩ := hyt
      show r ((ψ l).symm (EndCompletion.endMap e j (r.symm y))) = y
      rw [← hw, hψl, (EndCompletion.eq_of_endMap_eq he hw).2, r.apply_symm_apply]
  refine ⟨cs, hm, fun x => ?_⟩
  refine PartialDiffeomorph.isLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞
    { φ.toPartialEquiv with
      open_source := φ.open_source
      open_target := φ.open_target
      contMDiffOn_toFun := fun y _ => ContMDiffAt.contMDiffWithinAt ?_
      contMDiffOn_invFun := fun y hy => ContMDiffAt.contMDiffWithinAt ?_ } (mem_univ x)
  · refine contMDiffAt_iff.2 ⟨hφ.continuous.continuousAt,
      contDiffWithinAt_id.congr_of_eventuallyEq_of_mem ?_ (mem_range_self _)⟩
    refine mem_of_superset (extChartAt_target_mem_nhdsWithin y) fun z hz => ?_
    show C₁ (chartAt (EuclideanSpace ℝ (Fin 2)) y)
      (EndCompletion.inclusion e ((chartAt (EuclideanSpace ℝ (Fin 2)) y).symm z)) = z
    show chartAt (EuclideanSpace ℝ (Fin 2)) y
      (φ.symm (EndCompletion.inclusion e ((chartAt (EuclideanSpace ℝ (Fin 2)) y).symm z))) = z
    rw [hφl]
    exact (chartAt (EuclideanSpace ℝ (Fin 2)) y).right_inv hz.2
  · obtain ⟨w, rfl⟩ : y ∈ range (EndCompletion.inclusion e) := by
      rw [← IsOpenEmbedding.toOpenPartialHomeomorph_target (EndCompletion.inclusion e) hφ]
      exact hy
    refine contMDiffAt_iff.2 ⟨φ.continuousAt_symm hy, ?_⟩
    show ContDiffWithinAt ℝ ∞ _ _ _
    refine contDiffWithinAt_id.congr_of_eventuallyEq_of_mem ?_ (mem_range_self _)
    refine mem_of_superset (extChartAt_target_mem_nhdsWithin _) fun z hz => ?_
    have hcw : chartAt (EuclideanSpace ℝ (Fin 2)) (EndCompletion.inclusion e w) =
        C₁ (chartAt (EuclideanSpace ℝ (Fin 2)) w) := rfl
    simp only [extChartAt, hcw] at hz
    show extChartAt (𝓡 2) (φ.symm (EndCompletion.inclusion e w))
      (φ.symm ((C₁ (chartAt (EuclideanSpace ℝ (Fin 2)) w)).symm z)) = z
    rw [hφl]
    show chartAt (EuclideanSpace ℝ (Fin 2)) w
      (φ.symm (EndCompletion.inclusion e ((chartAt (EuclideanSpace ℝ (Fin 2)) w).symm z))) = z
    rw [hφl]
    exact (chartAt (EuclideanSpace ℝ (Fin 2)) w).right_inv hz.2.1

/-- **Completion of a punctured level.**  A regular level on an open set of a three-manifold that
is homeomorphic to a closed orientable surface less the centres of disjoint discs is the level
side of a closed oriented smooth surface homeomorphic to that surface. -/
theorem exists_levelSide {N : Type} [TopologicalSpace N] [T2Space N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] {V : Set N} (hV : IsOpen V)
    {H : N → ℝ} (hH : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ H V)
    (hreg : ∀ y ∈ V, H y = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) H y ≠ 0)
    (hside : IsPathConnected {y | y ∈ V ∧ 0 ≤ H y})
    {Z : Type} [TopologicalSpace Z] [T2Space Z] [CompactSpace Z] [ConnectedSpace Z]
    (hZ : Canon.IsOrientableManifold 2 Z) {κ : Type*} [Finite κ] {d : κ → ℂ → Z}
    (hd : ∀ k, IsOpenEmbedding (d k))
    (hdd : Pairwise fun k l => Disjoint (range (d k)) (range (d l)))
    (h : ((range fun k => d k 0)ᶜ : Set Z) ≃ₜ {y // y ∈ V ∧ H y = 0}) :
    ∃ (S : ClosedOrientedManifold 2) (Φ : S.carrier ≃ₜ Z)
      (L : LevelSide S (Φ ⁻¹' range fun k => d k 0) N), L.domain = V ∧ L.height = H ∧
      ∀ x (hx : Φ x ∈ (range fun k => d k 0)ᶜ), L.incl x = h ⟨Φ x, hx⟩ := by
  obtain ⟨n₀, hn₀⟩ := hside.nonempty
  have hfin : (range fun k => d k 0).Finite := finite_range _
  have := hZ.1.secondCountable
  obtain ⟨cF, mF, hval, hinj⟩ := exists_levelStructure hV hH hreg
  let : ChartedSpace (EuclideanSpace ℝ (Fin 2)) {y // y ∈ V ∧ H y = 0} := cF
  have : IsManifold (𝓡 2) ∞ {y // y ∈ V ∧ H y = 0} := mF
  have : SecondCountableTopology {y // y ∈ V ∧ H y = 0} := h.symm.secondCountableTopology
  let i : {y // y ∈ V ∧ H y = 0} → Z := fun y => (h.symm y : Z)
  have hi : IsOpenEmbedding i :=
    hfin.isClosed.isOpen_compl.isOpenEmbedding_subtypeVal.comp h.symm.isOpenEmbedding
  have hiR : range i = (range fun k => d k 0)ᶜ := by
    rw [show i = Subtype.val ∘ h.symm from rfl, range_comp, h.symm.surjective.range_eq, image_univ,
      Subtype.range_coe]
  obtain ⟨z₀, hz₀⟩ : ((range fun k => d k 0)ᶜ : Set Z).Nonempty := by
    rcases isEmpty_or_nonempty κ with hk | ⟨⟨k⟩⟩
    · simp [range_eq_empty]
    · exact ⟨d k 1, fun hh => by
        obtain ⟨l, hl⟩ := hh
        rcases eq_or_ne l k with rfl | hlk
        · exact zero_ne_one ((hd l).injective hl)
        · exact disjoint_left.1 (hdd hlk) ⟨0, rfl⟩ ⟨1, hl.symm⟩⟩
  have : Nonempty {y // y ∈ V ∧ H y = 0} := ⟨h ⟨z₀, hz₀⟩⟩
  obtain ⟨o⟩ := (hZ.of_isOpenEmbedding hi).isSmoothlyOrientable (n := 2)
  have : ConnectedSpace {y // y ∈ V ∧ H y = 0} :=
    { toPreconnectedSpace := preconnectedSpace_of_punctured hd hdd hi hiR
      toNonempty := inferInstance }
  obtain ⟨ι, _, e, he, hed⟩ := Canon.exists_isEndCharts_of_killsLoops o
    (isCompact_outerPart hd hi hiR) fun f y hf x q =>
      homotopic_refl_of_punctured hd hdd hi hiR f y hf x q
  obtain ⟨g, hg⟩ := exists_homeomorph_endCompletion hd hdd hi hiR he
  obtain ⟨cS, hmS, hincl⟩ := exists_isManifold_endCompletion he hed
  let : ChartedSpace (EuclideanSpace ℝ (Fin 2)) (EndCompletion e) := cS
  have : IsManifold (𝓡 2) ∞ (EndCompletion e) := hmS
  have := g.symm.t2Space
  have := g.symm.compactSpace
  obtain ⟨oS⟩ := (hZ.of_homeomorph g.symm).isSmoothlyOrientable (n := 2)
  let ι' := EndCompletion.inclusion e
  let incl : EndCompletion e → N := Sum.elim Subtype.val fun _ => n₀
  have hP : ∀ x : EndCompletion e, g x ∈ (range fun k => d k 0)ᶜ → ∃ y, ι' y = x := by
    intro x hx
    obtain ⟨y, hy⟩ := hiR.superset hx
    exact ⟨y, g.injective ((hg y).trans hy)⟩
  have hsm : ∀ y, ContMDiffAt (𝓡 2) (𝓡 3) ∞ incl (ι' y) := fun y => by
    refine ((hval.contMDiffAt).comp (ι' y) (hincl y).localInverse_contMDiffAt)
      |>.congr_of_eventuallyEq ?_
    filter_upwards [(hincl y).localInverse_eventuallyEq_right] with z hz
    exact congrArg incl hz.symm
  let S : ClosedOrientedManifold 2 := { carrier := EndCompletion e, orientation := oS }
  refine ⟨S, g,
    { domain := V
      height := H
      incl := incl
      finite := hfin.preimage g.injective.injOn
      isOpen_domain := hV
      contMDiffOn_height := hH
      regular := hreg
      contMDiffOn_incl := fun x hx => by
        obtain ⟨y, rfl⟩ := hP x hx
        exact (hsm y).contMDiffWithinAt
      injective_mfderiv := fun x hx => by
        obtain ⟨y, rfl⟩ := hP x hx
        have hc := mfderiv_comp y ((hsm y).mdifferentiableAt (by simp))
          ((hincl y).mdifferentiableAt (by simp))
        have hb : Bijective (mfderiv (𝓡 2) (𝓡 2) ι' y) :=
          ((hincl y).mfderivToContinuousLinearEquiv (by simp)).bijective
        intro a b hab
        obtain ⟨a, rfl⟩ := hb.surjective a
        obtain ⟨b, rfl⟩ := hb.surjective b
        refine congrArg _ (hinj y ?_)
        change mfderiv (𝓡 2) (𝓡 3) (incl ∘ ι') y a = mfderiv (𝓡 2) (𝓡 3) (incl ∘ ι') y b
        rw [hc]
        exact hab
      isEmbedding := ?_
      image_eq := ?_
      isPathConnected := hside }, rfl, rfl, fun x hx => ?_⟩
  · let w : ((g ⁻¹' range fun k => d k 0)ᶜ : Set (EndCompletion e)) → {y // y ∈ V ∧ H y = 0} :=
      fun x => h ⟨g x, x.2⟩
    have hw : ((g ⁻¹' range fun k => d k 0)ᶜ : Set (EndCompletion e)).domRestrict incl =
        Subtype.val ∘ w := funext fun ⟨x, hx⟩ => by
      obtain ⟨y, rfl⟩ := hP x hx
      show (y : N) = (h ⟨g (ι' y), hx⟩ : N)
      simp only [show g (ι' y) = i y from hg y]
      exact congrArg Subtype.val (h.apply_symm_apply y).symm
    rw [hw]
    exact IsEmbedding.subtypeVal.comp (h.isEmbedding.comp
      ((g.isEmbedding.comp IsEmbedding.subtypeVal).codRestrict _ fun x => x.2))
  · ext n
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨y, rfl⟩ := hP x hx
      exact y.2
    · intro hn
      refine ⟨ι' ⟨n, hn⟩, ?_, rfl⟩
      show g (ι' ⟨n, hn⟩) ∉ range fun k => d k 0
      rw [hg]
      exact hiR.subset (mem_range_self _)
  · obtain ⟨y, rfl⟩ := hP x hx
    show (y : N) = (h ⟨g (ι' y), hx⟩ : N)
    simp only [show g (ι' y) = i y from hg y]
    exact congrArg Subtype.val (h.apply_symm_apply y).symm

end CyclicSurgery

end
