import Canon.Bridge.Proofs.Slope.CableSurface.Glue
import Canon.Other.Proofs.Lemmas.Knot.CableSurface.KnottedCompanion
import Canon.Other.Proofs.Lemmas.Knot.ConnectedSumSurface.GluedEssential

/-!
# The continued surface is injective

For a knotted companion both halves of the exterior of the cable are injective on fundamental
groups. A piece of the continued surface that returns to the boundary torus of the companion slides
into it, so the surface is injective and boundary injective when the line surface is.

## Main results

* `Canon.CableSurface.isPi1Injective_continued`
* `Canon.CableSurface.isBoundaryPi1Injective_continued`
-/

noncomputable section

open Set Topology
open scoped Real unitInterval
open Canon.ConnectedSumSurface

namespace Canon.CableSurface

/-- A path of a set that runs in the range of an embedding is a path of the preimage of the set. -/
theorem exists_piecePath {A B : Type*} [TopologicalSpace A] [TopologicalSpace B] {ι : A → B}
    (hι : IsEmbedding ι) {S : Set A} {F : Set B} (h : ∀ a, ι a ∈ F ↔ a ∈ S) {a b : F}
    (α : Path a b) (hα : ∀ t, (α t : B) ∈ range ι) :
    ∃ (x y : S) (_ : ι x = a) (_ : ι y = b) (γ : Path x y), ∀ t, ι (γ t) = α t := by
  choose z hz using hα
  have hzc : Continuous z := hι.isInducing.continuous_iff.2 (by
    simpa [Function.comp_def, hz] using α.continuous.subtype_val)
  have hzS : ∀ t, z t ∈ S := fun t => (h _).1 (by rw [hz]; exact (α t).2)
  exact ⟨⟨z 0, hzS 0⟩, ⟨z 1, hzS 1⟩, (hz 0).trans (congrArg Subtype.val α.source),
    (hz 1).trans (congrArg Subtype.val α.target),
    ⟨⟨fun t => ⟨z t, hzS t⟩, hzc.subtype_mk _⟩, rfl, rfl⟩, hz⟩

/-- Two paths of a set in an injective range are homotopic there when their images are. -/
theorem homotopic_piece {A B : Type*} [TopologicalSpace A] [TopologicalSpace B] {ι : A → B}
    (hι : IsEmbedding ι) (hinj : IsPi1Injective (range ι)) {a b : A} (γ δ : Path a b) {a' b' : B}
    (ea : ι a = a') (eb : ι b = b') {γ' δ' : Path a' b'} (hγ : ∀ t, ι (γ t) = γ' t)
    (hδ : ∀ t, ι (δ t) = δ' t) (h : γ'.Homotopic δ') : γ.Homotopic δ := by
  subst ea eb
  obtain rfl : γ' = γ.map hι.continuous := Path.ext (funext fun t => (hγ t).symm)
  obtain rfl : δ' = δ.map hι.continuous := Path.ext (funext fun t => (hδ t).symm)
  exact homotopic_of_isPi1Injective_range hι hinj γ δ h

variable {p : ℤ} {q : ℕ} {k : ℤ} {m : ℕ} {f : Circle × ℂ → SphereThree} (hf : IsOpenEmbedding f)
  {τ : SolidTorus → SphereThree} (hfτ : ∀ x : SolidTorus, τ x = f (x.1, x.2))
  (hq : 2 ≤ q) (hpq : IsCoprime p (q : ℤ)) (P : LineSurface (knotExterior τ))
  (hτ : IsTube τ) (ht : ∀ z, P.torus z = hτ.isTubeFamily.boundaryTorus () z)
  (hline : ∀ z, P.torus z ∈ P.carrier ↔ outerValue p q k m z ^ 2 = 1)
  (hT : IsPi1Injective (range (hτ.isTubeFamily.boundaryTorus ()))) (hk : k ≠ 0)
  (hb : P.IsBoundaryInjective)

include hτ ht hline hT hk hb in
/-- A piece of the surface in one half that returns to the seam can be pushed into it. -/
theorem exists_path_in_seamTorus_continued (s : Bool) (a b : continued k m hf hfτ hq hpq P)
    (_ : (a : knotExterior _) ∈ seamTorus hf hfτ hq hpq)
    (_ : (b : knotExterior _) ∈ seamTorus hf hfτ hq hpq) (α : Path a b)
    (hα : ∀ t, (α t).1 ∈ cableHalf hf hfτ hq hpq s) (β : Path a.1 b.1)
    (hβ : ∀ t, β t ∈ seamTorus hf hfτ hq hpq)
    (h : (α.map continuous_subtype_val).Homotopic β) :
    ∃ η : Path a b, (∀ t, (η t).1 ∈ seamTorus hf hfτ hq hpq) ∧ α.Homotopic η := by
  have hq1 : 1 ≤ q := one_le_two.trans hq
  have hX : manifoldInterior 3 SphereThree = univ := manifoldInterior_eq_univ_of_chartedSpace
  have : LocallyPathConnectedSpace SphereThree :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) SphereThree
  have : PreconnectedSpace SphereThree := isPreconnected_iff_preconnectedSpace.1
    (isPreconnected_sphere (Module.lt_rank_of_lt_finrank (by simp)) 0 1)
  choose z hz using hβ
  have hzc : Continuous z := (isEmbedding_seamTorus hf hfτ hq hpq).isInducing.continuous_iff.2 (by
    simpa [Function.comp_def, hz] using β.continuous)
  have hbt : ∀ z : Torus, (hτ.isTubeFamily.boundaryTorus () z : SphereThree) =
      (bicollar hf hfτ hq hpq (z, ⟨0, by simp⟩) : SphereThree) := fun z => by
    rw [coe_boundaryTorus hτ hfτ]
    simp [bicollar, radialPoint]
  cases s
  · have hι := isEmbedding_fromSpace hf hfτ hq1 hpq
    obtain ⟨x, y, ex, ey, γ, hγ⟩ := exists_piecePath hι
      (fun y => fromSpace_mem_continued_iff hf hfτ hq hpq P hτ ht hline y) α hα
    let B : I → space p q := fun t => ⟨radialPoint (z t, ⟨0, by simp⟩),
      (radialPoint_mem_iff hq _).2 le_rfl⟩
    have hB : ∀ t, fromSpace hf hfτ hq1 hpq (B t) = β t := fun t => (Subtype.ext rfl).trans (hz t)
    let β' : Path x.1 y.1 := ⟨⟨B, by
        have : Continuous fun t => radialPoint (z t, ⟨0, by simp⟩) := by
          unfold radialPoint; fun_prop
        exact this.subtype_mk _⟩,
      hι.injective ((hB 0).trans (β.source.trans ex.symm)),
      hι.injective ((hB 1).trans (β.target.trans ey.symm))⟩
    have hh : (γ.map continuous_subtype_val).Homotopic β' :=
      homotopic_piece hι (isPi1Injective_range_fromSpace hf hfτ hq hpq hτ hX hT) _ _ ex ey
        (γ' := α.map continuous_subtype_val) (δ' := β) (fun t => hγ t) (fun t => hB t) h
    obtain ⟨η, hη, hγη⟩ : ∃ η : Path x y, (∀ t, ‖((η t).1.1.2 : ℂ)‖ = 1) ∧ γ.Homotopic η :=
      FlowLevel.exists_path_homotopic
      (φ := (rotation p q).restrict (isInvariant_space p q))
      (c := ((q * (2 * k) : ℤ) : ℝ)) (A := {x : space p q | ‖x.1.2‖ = 1})
      (Int.cast_ne_zero.2 (mul_ne_zero (by omega) (mul_ne_zero two_ne_zero hk)))
      (levelMap_rotation p q _ _)
      (fun t x hx => by
        show ‖((rotation p q) t x.1).2‖ = 1
        simpa [rotation] using hx)
      γ β' (fun t => by
        show ‖(radialPoint _).2‖ = 1
        rw [norm_radialPoint]
        simp) hh
    let F : C(levelPair p q k m, continued k m hf hfτ hq hpq P) :=
      ⟨fun y => ⟨fromSpace hf hfτ hq1 hpq y.1, Or.inr ⟨_, y.2, rfl⟩⟩,
        (hι.continuous.comp continuous_subtype_val).subtype_mk _⟩
    refine ⟨(η.map F.continuous).cast (Subtype.ext ex.symm) (Subtype.ext ey.symm), fun t => ?_, ?_⟩
    · refine ⟨((η t).1.1.1, ⟨(η t).1.1.2, mem_sphere_zero_iff_norm.2 (hη t)⟩), Subtype.ext ?_⟩
      simp [bicollar, radialPoint]
      rfl
    · convert (hγη.map F).pathCast (Subtype.ext ex.symm) (Subtype.ext ey.symm) using 1
      exact Path.ext (funext fun t => Subtype.ext (hγ t).symm)
  · have hι := isEmbedding_fromCompanion (τ := τ) (p := p) hq1
    obtain ⟨x, y, ex, ey, γ, hγ⟩ := exists_piecePath hι
      (fun x => fromCompanion_mem_continued_iff hf hfτ hq hpq P hτ ht hline x) α hα
    have hB : ∀ t, fromCompanion (p := p) hq1 (P.torus (z t)) = β t := fun t => by
      rw [ht]
      exact (Subtype.ext (hbt (z t))).trans (hz t)
    let β' : Path x.1 y.1 := ⟨⟨fun t => P.torus (z t), P.torus.continuous.comp hzc⟩,
      hι.injective ((hB 0).trans (β.source.trans ex.symm)),
      hι.injective ((hB 1).trans (β.target.trans ey.symm))⟩
    have hh : (γ.map continuous_subtype_val).Homotopic β' :=
      homotopic_piece hι (isPi1Injective_range_fromCompanion hf hfτ hq hpq hτ hX hT) _ _ ex ey
        (γ' := α.map continuous_subtype_val) (δ' := β) (fun t => hγ t) (fun t => hB t) h
    obtain ⟨η, hη, hγη⟩ := hb γ β' (fun t => ⟨z t, rfl⟩) hh
    let F : C(P.carrier, continued k m hf hfτ hq hpq P) :=
      ⟨fun y => ⟨fromCompanion hq1 y.1, Or.inl ⟨_, y.2, rfl⟩⟩,
        (hι.continuous.comp continuous_subtype_val).subtype_mk _⟩
    refine ⟨(η.map F.continuous).cast (Subtype.ext ex.symm) (Subtype.ext ey.symm), fun t => ?_, ?_⟩
    · obtain ⟨w, hw⟩ := hη t
      refine ⟨w, Subtype.ext ?_⟩
      show (bicollar hf hfτ hq hpq (w, ⟨0, _⟩) : SphereThree) = ((η t).1 : SphereThree)
      rw [← hbt, ← ht, hw]
    · convert (hγη.map F).pathCast (Subtype.ext ex.symm) (Subtype.ext ey.symm) using 1
      exact Path.ext (funext fun t => Subtype.ext (hγ t).symm)

variable (hP : IsTopologicalManifoldWithBoundary 2 P.carrier) (hm : 0 < m)
  (hF : IsTopologicalManifoldWithBoundary 2 (continued k m hf hfτ hq hpq P))

include hτ ht hline hT hk hb hP hF in
/-- A path of the surface that is homotopic into one half is homotopic in it into that half. -/
theorem exists_path_in_half_continued {s : Bool} {a b : continued k m hf hfτ hq hpq P}
    (α : Path a b) (β : Path a.1 b.1) (hβ : ∀ t, β t ∈ cableHalf hf hfτ hq hpq s)
    (h : (α.map continuous_subtype_val).Homotopic β) :
    ∃ γ : Path a b, (∀ t, (γ t).1 ∈ cableHalf hf hfτ hq hpq s) ∧ α.Homotopic γ := by
  have hq1 : 1 ≤ q := one_le_two.trans hq
  have hX : manifoldInterior 3 SphereThree = univ := manifoldInterior_eq_univ_of_chartedSpace
  have : LocallyPathConnectedSpace SphereThree :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) SphereThree
  have : PreconnectedSpace SphereThree := isPreconnected_iff_preconnectedSpace.1
    (isPreconnected_sphere (Module.lt_rank_of_lt_finrank (by simp)) 0 1)
  have hτ' : IsTube (cableTube τ p q hq1) := isTube_cableTube _ hf hfτ hpq
  have := hτ'.pathConnectedSpace_knotExterior
  have := hτ'.locallyPathConnectedSpace_knotExterior
  obtain ⟨E, _, π₀, hπ, hsurj, _, _⟩ :=
    exists_simplyConnected_covering (exists_nullLoops_nhds_knotExterior hX hτ')
  have : LocallyPathConnectedSpace Circle :=
    Circle.isCoveringMap_exp.isQuotientMap Circle.exp_surjective |>.locallyPathConnectedSpace
  have : LocallyPathConnectedSpace (seamTorus hf hfτ hq hpq) :=
    locallyPathConnectedSpace_of_isLocalHomeomorph
      (isEmbedding_seamTorus hf hfτ hq hpq).toHomeomorph.symm.isLocalHomeomorph
  have hhalf : ∀ z ∈ seamTorus hf hfτ hq hpq, ∀ s, z ∈ cableHalf hf hfτ hq hpq s := by
    rintro _ ⟨w, rfl⟩ s
    exact (bicollar_mem_half_iff hf hfτ hq hpq s _).2 (by simp)
  have : ∀ s, LocallyPathConnectedSpace
      ((Subtype.val ⁻¹' cableHalf hf hfτ hq hpq s : Set (continued k m hf hfτ hq hpq P))) := by
    have hswap : ∀ H : Set (knotExterior (cableTube τ p q hq1)),
        (Subtype.val ⁻¹' H : Set (continued k m hf hfτ hq hpq P)) ≃ₜ
          (Subtype.val ⁻¹' continued k m hf hfτ hq hpq P : Set H) := fun H =>
      { toFun := fun x => ⟨⟨x.1.1, x.2⟩, x.1.2⟩
        invFun := fun x => ⟨⟨x.1.1, x.2⟩, x.1.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        continuous_toFun := by fun_prop
        continuous_invFun := by fun_prop }
    intro s
    cases s
    · have := (isTopologicalManifoldWithBoundary_level (p := p) hq1 hpq
        (mul_ne_zero (two_ne_zero (α := ℤ)) hk) (2 * m : ℕ) 1).locallyPathConnectedSpace
      exact locallyPathConnectedSpace_of_isLocalHomeomorph (X := levelPair p q k m)
        ((hswap _).trans (traceInRange (isEmbedding_fromSpace hf hfτ hq1 hpq) fun y =>
          fromSpace_mem_continued_iff hf hfτ hq hpq P hτ ht hline y).symm).isLocalHomeomorph
    · have := hP.locallyPathConnectedSpace
      exact locallyPathConnectedSpace_of_isLocalHomeomorph (X := P.carrier)
        ((hswap _).trans (traceInRange (isEmbedding_fromCompanion hq1) fun x =>
          fromCompanion_mem_continued_iff hf hfτ hq hpq P hτ ht hline x).symm).isLocalHomeomorph
  have hCc : IsCompact (seamTorus hf hfτ hq hpq) :=
    isCompact_range (isEmbedding_seamTorus hf hfτ hq hpq).continuous
  have hH := cableHalf_union hf hfτ hq hpq
  have hHC := cableHalf_inter_subset hf hfτ hq hpq hτ
  obtain ⟨n, hn⟩ := SeamPaths.exists_word_of_local (isClosed_cableHalf hf hfτ hq hpq hτ) hH hHC
    hCc.isClosed (fun z hz => by
      obtain ⟨U, -, hU, hzU, hs⟩ := hF.exists_isSimplyConnected_nhds z univ Filter.univ_mem
      have := hs.simplyConnectedSpace
      refine SeamPaths.exists_nhds_hasWords hH hHC (fun s => hhalf _ hz s) (hU.mem_nhds hzU)
        fun a l hl => ?_
      let l' : Path (⟨a, hl ⟨0, l.source⟩⟩ : U) ⟨a, hl ⟨0, l.source⟩⟩ :=
        { toFun := fun t => ⟨l t, hl ⟨t, rfl⟩⟩
          source' := Subtype.ext l.source
          target' := Subtype.ext l.target }
      exact (SimplyConnectedSpace.paths_homotopic l' (Path.refl _)).map
        ⟨Subtype.val, continuous_subtype_val⟩) α s s (β.source ▸ hβ 0) (β.target ▸ hβ 1)
  obtain ⟨γ, hγ, hαγ⟩ := SeamPaths.exists_rel_mem_half hCc
    (isOpenEmbedding_seamCollar hf hfτ hq hpq) (seamCollar_zero hf hfτ hq hpq)
    (fun s z hz => seamCollar_mem_half_iff hf hfτ hq hpq s hz) hπ
    (R := fun {_ _} => Eq) (fun _ => rfl) (fun h h' => h ▸ h' ▸ rfl)
    (fun s a b ha hb' α hα β hβ h =>
      (exists_path_in_seamTorus_continued hf hfτ hq hpq P hτ ht hline hT hk hb s a b ha hb' α hα β
        hβ h).imp fun _ h => ⟨h.1, Path.Homotopic.Quotient.eq.2 h.2⟩)
    (fun h h' => h.trans h') (fun h => h ▸ rfl) hsurj hn β hβ (Path.Homotopic.Quotient.eq.2 h)
  exact ⟨γ, hγ, Path.Homotopic.Quotient.eq.1 hαγ⟩

include hτ ht hline hT hk hb hP hF in
/-- The continued surface is injective on fundamental groups. -/
theorem isPi1Injective_continued (hinj : IsPi1Injective P.carrier) :
    IsPi1Injective (continued k m hf hfτ hq hpq P) := by
  have hq1 : 1 ≤ q := one_le_two.trans hq
  have hX : manifoldInterior 3 SphereThree = univ := manifoldInterior_eq_univ_of_chartedSpace
  have : LocallyPathConnectedSpace SphereThree :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) SphereThree
  have : PreconnectedSpace SphereThree := isPreconnected_iff_preconnectedSpace.1
    (isPreconnected_sphere (Module.lt_rank_of_lt_finrank (by simp)) 0 1)
  intro x
  refine (fundamentalGroup_map_injective_iff _ x).2 fun l hl => ?_
  induction l using Path.Homotopic.Quotient.ind with | mk l => ?_
  have hl' : (l.map continuous_subtype_val).Homotopic (Path.refl x.1) :=
    Path.Homotopic.Quotient.eq.1 hl
  obtain ⟨s, hs⟩ := SeamPaths.mem_or_mem (cableHalf_union hf hfτ hq hpq) x.1
  obtain ⟨γ, hγ, hlγ⟩ := exists_path_in_half_continued hf hfτ hq hpq P hτ ht hline hT hk hb hP hF
    l _ (fun _ => hs) hl'
  have hγ' : (γ.map continuous_subtype_val).Homotopic (Path.refl x.1) :=
    (hlγ.map ⟨Subtype.val, continuous_subtype_val⟩).symm.trans hl'
  rw [Path.Homotopic.Quotient.eq.2 hlγ, ← Path.Homotopic.Quotient.mk_refl]
  refine Path.Homotopic.Quotient.eq.2 ?_
  cases s
  · have hι := isEmbedding_fromSpace hf hfτ hq1 hpq
    obtain ⟨u, v, eu, ev, η, hη⟩ := exists_piecePath hι
      (fun y => fromSpace_mem_continued_iff hf hfτ hq hpq P hτ ht hline y) γ hγ
    obtain rfl : v = u := Subtype.ext (hι.injective (ev.trans eu.symm))
    have h := homotopic_piece hι (isPi1Injective_range_fromSpace hf hfτ hq hpq hτ hX hT)
      (η.map continuous_subtype_val) (Path.refl v.1) eu eu (γ' := γ.map continuous_subtype_val)
      (δ' := Path.refl x.1) (fun t => hη t) (fun _ => eu) hγ'
    have hnull := (fundamentalGroup_map_injective_iff _ v).1
      (isPi1Injective_level p q hq1 (mul_ne_zero two_ne_zero hk) _ _ v)
      (.mk η) (Path.Homotopic.Quotient.eq.2 h)
    let F : C(levelPair p q k m, continued k m hf hfτ hq hpq P) :=
      ⟨fun y => ⟨fromSpace hf hfτ hq1 hpq y.1, Or.inr ⟨_, y.2, rfl⟩⟩,
        (hι.continuous.comp continuous_subtype_val).subtype_mk _⟩
    convert ((Path.Homotopic.Quotient.eq.1 hnull).map F).pathCast
      (Subtype.ext eu.symm) (Subtype.ext eu.symm) using 1
    · exact Path.ext (funext fun t => Subtype.ext (hη t).symm)
    · exact Path.ext (funext fun _ => Subtype.ext eu.symm)
  · have hι := isEmbedding_fromCompanion (τ := τ) (p := p) hq1
    obtain ⟨u, v, eu, ev, η, hη⟩ := exists_piecePath hι
      (fun x => fromCompanion_mem_continued_iff hf hfτ hq hpq P hτ ht hline x) γ hγ
    obtain rfl : v = u := Subtype.ext (hι.injective (ev.trans eu.symm))
    have h := homotopic_piece hι (isPi1Injective_range_fromCompanion hf hfτ hq hpq hτ hX hT)
      (η.map continuous_subtype_val) (Path.refl v.1) eu eu (γ' := γ.map continuous_subtype_val)
      (δ' := Path.refl x.1) (fun t => hη t) (fun _ => eu) hγ'
    have hnull := (fundamentalGroup_map_injective_iff _ v).1 (hinj v)
      (.mk η) (Path.Homotopic.Quotient.eq.2 h)
    let F : C(P.carrier, continued k m hf hfτ hq hpq P) :=
      ⟨fun y => ⟨fromCompanion hq1 y.1, Or.inl ⟨_, y.2, rfl⟩⟩,
        (hι.continuous.comp continuous_subtype_val).subtype_mk _⟩
    convert ((Path.Homotopic.Quotient.eq.1 hnull).map F).pathCast
      (Subtype.ext eu.symm) (Subtype.ext eu.symm) using 1
    · exact Path.ext (funext fun t => Subtype.ext (hη t).symm)
    · exact Path.ext (funext fun _ => Subtype.ext eu.symm)

include hτ ht hline hT hk hb hP hF in
/-- The continued surface is boundary injective. -/
theorem isBoundaryPi1Injective_continued
    (hFp : IsProperlyEmbeddedSurface (continued k m hf hfτ hq hpq P)) :
    IsBoundaryPi1Injective (continued k m hf hfτ hq hpq P) := by
  have hq1 : 1 ≤ q := one_le_two.trans hq
  have hX : manifoldInterior 3 SphereThree = univ := manifoldInterior_eq_univ_of_chartedSpace
  have : LocallyPathConnectedSpace SphereThree :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) SphereThree
  have : PreconnectedSpace SphereThree := isPreconnected_iff_preconnectedSpace.1
    (isPreconnected_sphere (Module.lt_rank_of_lt_finrank (by simp)) 0 1)
  have hι := isEmbedding_fromSpace hf hfτ hq1 hpq
  set hτ' := isTube_cableTube hq1 hf hfτ hpq
  have hbd : manifoldBoundary 3 (knotExterior (cableTube τ p q hq1)) =
      range (hτ'.isTubeFamily.boundaryTorus ()) := hτ'.manifoldBoundary_knotExterior hX
  intro a b ha hb' α ⟨β, hβ, hαβ⟩
  rw [hbd] at hβ
  have hrim : ∀ t, ∃ y : space p q, fromSpace hf hfτ hq1 hpq y = β t := fun t => by
    obtain ⟨z, hz⟩ := hβ t
    refine ⟨⟨_, (collarPoint_mem (p := p) hq1 (z, ⟨0, by simp⟩)).1⟩,
      Subtype.ext ((Eq.trans ?_ (cableTube_apply hq1 hfτ _).symm).trans (congrArg Subtype.val hz))⟩
    simp [fromSpace, collarPoint, SolidTorus.boundaryMap]
  obtain ⟨γ, hγ, hαγ⟩ := exists_path_in_half_continued hf hfτ hq hpq P hτ ht hline hT hk hb hP hF
    (s := false) α β hrim hαβ
  obtain ⟨u, v, eu, ev, η, hη⟩ := exists_piecePath hι
    (fun y => fromSpace_mem_continued_iff hf hfτ hq hpq P hτ ht hline y) γ hγ
  choose B hB using hrim
  have hBc : Continuous B := hι.isInducing.continuous_iff.2 (by
    simpa [Function.comp_def, hB] using β.continuous)
  let β' : Path u.1 v.1 := ⟨⟨B, hBc⟩, hι.injective ((hB 0).trans (β.source.trans eu.symm)),
    hι.injective ((hB 1).trans (β.target.trans ev.symm))⟩
  have hh : (η.map continuous_subtype_val).Homotopic β' :=
    homotopic_piece hι (isPi1Injective_range_fromSpace hf hfτ hq hpq hτ hX hT) _ _ eu ev
      (γ' := γ.map continuous_subtype_val) (δ' := β) (fun t => hη t) (fun t => hB t)
      ((hαγ.map ⟨Subtype.val, continuous_subtype_val⟩).symm.trans hαβ)
  obtain ⟨δ, hδ, hηδ⟩ : ∃ δ : Path u v,
      (∀ t, ‖orbitCoord p q (δ t).1.1 - 1‖ = 1 / 2) ∧ η.Homotopic δ :=
    FlowLevel.exists_path_homotopic
    (φ := (rotation p q).restrict (isInvariant_space p q))
    (c := ((q * (2 * k) : ℤ) : ℝ))
    (A := {x : space p q | ‖orbitCoord p q x.1 - 1‖ = 1 / 2})
    (Int.cast_ne_zero.2 (mul_ne_zero (by omega) (mul_ne_zero two_ne_zero hk)))
    (levelMap_rotation p q _ _)
    (fun t x hx => by
      show ‖orbitCoord p q (rotation p q t x.1) - 1‖ = 1 / 2
      rwa [orbitCoord_rotation])
    η β' (fun t => (fromSpace_mem_boundaryTorus_iff hf hfτ hq hpq (B t)).1 (by
      rw [hB t]
      exact hβ t)) hh
  let F : C(levelPair p q k m, continued k m hf hfτ hq hpq P) :=
    ⟨fun y => ⟨fromSpace hf hfτ hq1 hpq y.1, Or.inr ⟨_, y.2, rfl⟩⟩,
      (hι.continuous.comp continuous_subtype_val).subtype_mk _⟩
  refine ⟨(δ.map F.continuous).cast (Subtype.ext eu.symm) (Subtype.ext ev.symm), fun t => ?_,
    hαγ.trans ?_⟩
  · refine (hFp.isLocallyBicollared.mem_manifoldBoundary_iff hF _).1 ?_
    rw [hbd]
    exact (fromSpace_mem_boundaryTorus_iff hf hfτ hq hpq (δ t).1).2 (hδ t)
  · convert (hηδ.map F).pathCast (Subtype.ext eu.symm) (Subtype.ext ev.symm) using 1
    exact Path.ext (funext fun t => Subtype.ext (hη t).symm)

end Canon.CableSurface

end
