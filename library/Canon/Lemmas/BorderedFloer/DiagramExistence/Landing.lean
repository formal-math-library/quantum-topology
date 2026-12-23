/-
Regular parametrisations moved off finitely many points, with the disc in a given open set.
-/
import Canon.Lemmas.BorderedFloer.DiagramExistence.SmoothParametrisation
import Canon.Lemmas.FiniteTypeFoundations.MoritaCore.GermStraightening
import Canon.Lemmas.Manifold.ImplantOn
import Canon.Lemmas.Manifold.MovePoints
import Canon.Lemmas.Manifold.SmoothImplant

/-!
# Landing a regular parametrisation

A regular parametrisation of a connected surface by a pointed matched circle is carried by an
isotopy of the surface to a regular one which takes the closed disc of radius three quarters into
a given open set and avoids a given finite set along the disc and the cores.

## Main results

* `Manifold.exists_diffeomorph_image_disjoint_finite`: a set with empty interior is
  pushed off finitely many points.
* `BorderedFloer.PointedMatchedCircle.exists_isotopy_landing`
-/

open Set Function Filter Topology Metric
open scoped Manifold ContDiff Real

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- A set with empty interior is pushed off finitely many points outside a closed set by a
diffeomorphism isotopic to the identity which fixes that closed set. -/
theorem exists_diffeomorph_image_disjoint_finite [BoundarylessManifold I M] {P C D : Set M}
    (hP : P.Finite) (hCi : interior C = ∅) (hD : IsClosed D)
    (hPD : Disjoint P D) :
    ∃ G : M ≃ₘ⟮I, I⟯ M, IsSmoothlyIsotopicRefl G ∧ (∀ x ∈ D, G x = x) ∧
      Disjoint (G '' C) P := by
  induction P, hP using Set.Finite.induction_on with
  | empty => exact ⟨Diffeomorph.refl I M ∞, .refl, fun _ _ => rfl, disjoint_empty _⟩
  | @insert p s hps hs ih =>
    obtain ⟨G, hG, hGD, hGs⟩ := ih (hPD.mono_left (subset_insert p s))
    have hpD : p ∉ D := disjoint_left.1 hPD (mem_insert p s)
    set W : Set M := (D ∪ s)ᶜ
    have hW : W ∈ 𝓝 p := (hD.union hs.isClosed).isOpen_compl.mem_nhds
      fun h => h.elim hpD hps
    have hGC : interior (G '' C) = ∅ := by
      rw [← Diffeomorph.coe_toHomeomorph, ← G.toHomeomorph.image_interior, hCi, image_empty]
    obtain ⟨b, ⟨φ, hφ, hφW, -, hφi⟩, hb⟩ :
        ∃ b, (∃ φ : M ≃ₘ⟮I, I⟯ M, φ p = b ∧ (∀ x, x ∉ W → φ x = x) ∧
          (∀ o : Orientation I M, o.Preserves o φ) ∧ IsSmoothlyIsotopicRefl φ) ∧ b ∉ G '' C := by
      by_contra hno
      push Not at hno
      have hmem : G '' C ∈ 𝓝 p := Filter.mem_of_superset
        (eventually_exists_diffeomorph_apply_eq BoundarylessManifold.isInteriorPoint hW) hno
      simpa [hGC] using mem_interior_iff_mem_nhds.2 hmem
    have hfix : ∀ x ∈ D ∪ s, φ.symm x = x := fun x hx => by
      conv_lhs => rw [← hφW x (fun h => h hx)]
      exact φ.symm_apply_apply x
    refine ⟨G.trans φ.symm, hG.trans hφi.symm, fun x hx => ?_, disjoint_left.2 ?_⟩
    · show φ.symm (G x) = x
      rw [hGD x hx, hfix x (.inl hx)]
    · rintro y ⟨x, hx, rfl⟩ (hy | hy)
      · refine hb ⟨x, hx, ?_⟩
        rw [← hφ, ← hy]
        exact (φ.apply_symm_apply (G x)).symm
      · refine disjoint_left.1 hGs ⟨x, hx, rfl⟩ ?_
        have e : φ.symm (G x) = φ.symm (φ.symm (G x)) := (hfix _ (.inr hy)).symm
        rw [φ.symm.injective e]
        exact hy

end Manifold

namespace BorderedFloer.PointedMatchedCircle

variable {k : ℕ} (Z : PointedMatchedCircle k) {X : Type*} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] [IsManifold (𝓡 2) ∞ X]

/-- A regular parametrisation is carried by an isotopy to a regular one which takes the closed
disc of radius three quarters into a given open set and avoids a given finite set along the disc
and the cores. -/
theorem exists_isotopy_landing [PreconnectedSpace X] (ψ : Z.Surface ≃ₜ X)
    (hd : ∀ z : ℂ, ‖z‖ ≤ 3 / 4 →
      IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ (fun z => ψ (Z.planePoint z)) z)
    (hc : ∀ p, ∀ s : ℝ, |s| ≤ Real.log 2 →
      IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ (fun w => ψ (Z.sideMap p w)) s)
    {P : Set X} (hP : P.Finite) {O : Set X} (hO : IsOpen O) (hne : O.Nonempty) :
    ∃ H : unitInterval → X ≃ₜ X, Continuous (fun p : unitInterval × X => H p.1 p.2) ∧ (∀ x, H 0 x = x) ∧
      (∀ z : ℂ, ‖z‖ ≤ 3 / 4 →
        IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ (fun z => H 1 (ψ (Z.planePoint z))) z) ∧
      (∀ p, ∀ s : ℝ, |s| ≤ Real.log 2 →
        IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ (fun w => H 1 (ψ (Z.sideMap p w))) s) ∧
      (∀ z : ℂ, ‖z‖ ≤ 3 / 4 → H 1 (ψ (Z.planePoint z)) ∈ O \ P) ∧
      ∀ p, ∀ s : ℝ, |s| ≤ Real.log 2 → H 1 (ψ (Z.sideMap p s)) ∉ P := by
  classical
  set q : ℂ → X := fun z => ψ (Z.planePoint z)
  -- the regular piece of the disc
  have hball : closedBall (0 : ℂ) (3 / 4) ⊆ ball 0 1 := closedBall_subset_ball (by norm_num)
  have hq : IsOpenEmbedding ((ball (0 : ℂ) 1).domRestrict q) :=
    ψ.isOpenEmbedding.comp Z.isOpenEmbedding_discEmb
  have hqinj : InjOn q (ball (0 : ℂ) 1) := fun a ha b hb e =>
    congrArg Subtype.val (hq.injective (a₁ := ⟨a, ha⟩) (a₂ := ⟨b, hb⟩) e)
  set W : Set ℂ := ball 0 1 ∩ {z | IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ q z}
  have hreg : IsOpen {z | IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ q z} := by
    refine isOpen_iff_forall_mem_open.2 fun z ⟨Φ, hz, he⟩ =>
      ⟨Φ.source, fun w hw => ⟨Φ, hw, he⟩, Φ.open_source, hz⟩
  have hW : IsOpen W := isOpen_ball.inter hreg
  have hdW : closedBall (0 : ℂ) (3 / 4) ⊆ W := fun z hz =>
    ⟨hball hz, hd z (mem_closedBall_zero_iff.1 hz)⟩
  -- a point of the open set off the finite one
  have hinf : Infinite X := by
    have : Infinite (ball (0 : ℂ) 1) :=
      (infinite_of_mem_nhds (0 : ℂ) (ball_mem_nhds 0 one_pos)).to_subtype
    exact Infinite.of_injective _ hq.injective
  obtain ⟨o, hoO, hoP⟩ : (O \ P).Nonempty := by
    rw [nonempty_iff_ne_empty, ne_eq, sdiff_eq_empty]
    intro h
    have hclopen : IsClopen O := ⟨(hP.subset h).isClosed, hO⟩
    exact infinite_univ (isClopen_iff.1 hclopen |>.resolve_left hne.ne_empty ▸ hP.subset h)
  obtain ⟨A, hA, -, hAi⟩ : ∃ A : X ≃ₘ⟮𝓡 2, 𝓡 2⟯ X, A (q 0) = o ∧
      (∀ o : Manifold.Orientation (𝓡 2) X, o.Preserves o A) ∧
      Manifold.IsSmoothlyIsotopicRefl A := by
    obtain ⟨A, hA, -, hAo, hAi⟩ := Manifold.exists_diffeomorph_apply_eq_of_isPreconnected
      (I := 𝓡 2) isOpen_univ isPreconnected_univ
      (fun x _ => BoundarylessManifold.isInteriorPoint) (mem_univ (q 0)) (mem_univ o)
    exact ⟨A, hA, hAo, hAi⟩
  obtain ⟨ε, hε, hεO⟩ : ∃ ε > 0, ∀ z ∈ ball (0 : ℂ) ε, A (q z) ∈ O \ P := by
    have h0 : (fun z => A (q z)) ⁻¹' (O \ P) ∈ 𝓝 (0 : ℂ) :=
      (A.continuous.continuousAt.comp (hd 0 (by norm_num)).contMDiffAt.continuousAt).preimage_mem_nhds
        ((hO.sdiff hP.isClosed).mem_nhds (show A (q 0) ∈ O \ P by rw [hA]; exact ⟨hoO, hoP⟩))
    exact Metric.mem_nhds_iff.1 h0
  -- the disc shrunk
  set c : ℝ := min 1 (ε / 2)
  have hc0 : 0 < c := lt_min one_pos (half_pos hε)
  obtain ⟨Θ, hΘ, -, hΘ1⟩ := FiniteTypeFoundations.MoritaCore.exists_supportedFamily_scale
    (r := 3 / 4) hc0 hW hdW ((closedBall_subset_closedBall (by
      nlinarith [min_le_left 1 (ε / 2)])).trans hdW)
  obtain ⟨S, hSi, hS⟩ := Manifold.exists_isSmoothlyIsotopicRefl_implant hW
    (fun z hz => hz.2) (hqinj.mono inter_subset_left) hΘ
  set F : X ≃ₘ⟮𝓡 2, 𝓡 2⟯ X := S.trans A
  have hFO : ∀ z ∈ closedBall (0 : ℂ) (3 / 4), F (q z) ∈ O \ P := fun z hz => by
    show A (S (q z)) ∈ _
    rw [hS z (hdW hz), hΘ1.self_of_nhdsSet z hz]
    refine hεO _ (mem_ball_zero_iff.2 ?_)
    rw [norm_smul, Real.norm_of_nonneg hc0.le]
    nlinarith [min_le_right 1 (ε / 2), mem_closedBall_zero_iff.1 hz, norm_nonneg z]
  -- the cores
  set seg : Set ℂ := Complex.ofReal '' Icc (-Real.log 2) (Real.log 2)
  have hseg : IsCompact seg := isCompact_Icc.image Complex.continuous_ofReal
  have hsegi : interior seg = ∅ := by
    refine subset_empty_iff.1 ((interior_mono (t := {w : ℂ | w.im ≤ 0} ∩ {w | 0 ≤ w.im}) ?_).trans ?_)
    · rintro _ ⟨s, -, rfl⟩
      simp
    · rw [interior_inter, Complex.interior_setOfPred_im_le, Complex.interior_setOfPred_le_im]
      exact fun w ⟨h1, h2⟩ => (lt_irrefl (0 : ℝ) (lt_trans h2 h1)).elim
  have hbox : ∀ p : Fin (4 * k), seg ⊆ sideBox k := fun p => by
    rintro _ ⟨s, hs, rfl⟩
    exact ofReal_mem_sideBox p (abs_le.2 hs)
  set core : Fin (4 * k) → Set X := fun p => (fun w => F (ψ (Z.sideMap p w))) '' seg
  have hcore : ∀ p, IsClosed (core p) ∧ interior (core p) = ∅ := fun p => by
    have he : IsOpenEmbedding ((sideBox k).domRestrict fun w => F (ψ (Z.sideMap p w))) :=
      (F.toHomeomorph.isOpenEmbedding.comp ψ.isOpenEmbedding).comp (Z.isOpenEmbedding_sideEmb p)
    refine ⟨(hseg.image_of_continuousOn ((continuousOn_iff_continuous_domRestrict.2
      he.continuous).mono (hbox p))).isClosed, eq_empty_of_forall_notMem fun x hx => ?_⟩
    obtain ⟨w, hw, rfl⟩ := interior_subset hx
    have hmem : seg ∈ 𝓝 w := by
      have h1 := he.continuous.continuousAt.preimage_mem_nhds
        (x := ⟨w, hbox p hw⟩) (isOpen_interior.mem_nhds hx)
      have h2 : Subtype.val '' (((sideBox k).domRestrict fun w => F (ψ (Z.sideMap p w))) ⁻¹'
          interior (core p)) ∈ 𝓝 w :=
        (isOpen_sideBox k).isOpenEmbedding_subtypeVal.isOpenMap.image_mem_nhds h1
      refine Filter.mem_of_superset h2 ?_
      rintro _ ⟨⟨v, hv⟩, hv', rfl⟩
      obtain ⟨u, hu, hue⟩ := interior_subset hv'
      exact congrArg Subtype.val (he.injective (a₁ := ⟨u, hbox p hu⟩) (a₂ := ⟨v, hv⟩) hue) ▸ hu
    simpa [hsegi] using mem_interior_iff_mem_nhds.2 hmem
  have hC : IsClosed (⋃ p, core p) ∧ interior (⋃ p, core p) = ∅ := by
    have key : ∀ s : Finset (Fin (4 * k)),
        IsClosed (⋃ p ∈ s, core p) ∧ interior (⋃ p ∈ s, core p) = ∅ := fun s => by
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s _ ih =>
        rw [Finset.set_biUnion_insert]
        exact ⟨(hcore a).1.union ih.1,
          (interior_union_isClosed_of_interior_empty (hcore a).1 ih.2).trans (hcore a).2⟩
    simpa using key Finset.univ
  have hDc : IsClosed (F ∘ q '' closedBall 0 (3 / 4)) :=
    ((isCompact_closedBall _ _).image_of_continuousOn (F.continuous.comp_continuousOn
      ((continuousOn_iff_continuous_domRestrict.2 hq.continuous).mono hball))).isClosed
  obtain ⟨G, hGi, hGD, hGC⟩ := Manifold.exists_diffeomorph_image_disjoint_finite (I := 𝓡 2) hP
    hC.2 hDc
    (disjoint_left.2 fun x hx ⟨z, hz, he⟩ => (hFO z hz).2 (show F (q z) ∈ P by
      rw [show F (q z) = x from he]; exact hx))
  obtain ⟨Ψ, hΨ, hΨ0, hΨ1⟩ := ((hSi.trans hAi).trans hGi).exists_family
  refine ⟨fun t => (Ψ (t : ℝ)).toHomeomorph, hΨ.continuous.comp
    ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd), fun x => hΨ0 x,
    fun z hz => ?_, fun p s hs => ?_, fun z hz => ?_, fun p s hs => ?_⟩
  · exact Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
      ((hd z hz).comp (K := 𝓡 2) (P := X) ((F.trans G).isLocalDiffeomorph _))
      (Eventually.of_forall fun w => (hΨ1 _).symm)
  · exact Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
      ((hc p s hs).comp (K := 𝓡 2) (P := X) ((F.trans G).isLocalDiffeomorph _))
      (Eventually.of_forall fun w => (hΨ1 _).symm)
  · have hz' : z ∈ closedBall (0 : ℂ) (3 / 4) := mem_closedBall_zero_iff.2 hz
    show Ψ 1 (q z) ∈ O \ P
    rw [hΨ1]
    show G (F (q z)) ∈ O \ P
    rw [show G (F (q z)) = F (q z) from hGD _ ⟨z, hz', rfl⟩]
    exact hFO z hz'
  · show Ψ 1 (ψ (Z.sideMap p s)) ∉ P
    rw [hΨ1]
    exact disjoint_left.1 hGC ⟨_, mem_iUnion.2 ⟨p, s, ⟨s, abs_le.1 hs, rfl⟩, rfl⟩, rfl⟩

end BorderedFloer.PointedMatchedCircle
