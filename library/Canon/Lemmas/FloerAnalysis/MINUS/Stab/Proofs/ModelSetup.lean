/-
A point of stabilisation with its crossing tuples.
-/
import Canon.Lemmas.FloerAnalysis.Diag.AnalyticDataExists
import Canon.Lemmas.FloerAnalysis.MINUS.Bubble.DivisorCount
import Canon.Lemmas.FloerAnalysis.MINUS.Proofs.Continuation
import Canon.Lemmas.FloerAnalysis.MINUS.Proofs.DegenerationInputs
import Canon.Lemmas.FloerAnalysis.MINUS.Proofs.SquareZeroPath
import Canon.Lemmas.FloerAnalysis.MINUS.RelativeGradings
import Canon.Lemmas.FloerAnalysis.MINUS.Stab.NeckModel

/-!
# The point of stabilisation

At a path whose discs are regular there are finitely many orbits of non-constant discs of index at
most one, and each meets the diagonal at finitely many times.  So all but finitely many points
near the basepoint are met by them only in finitely many tuples of distinct points, with no
further marked point.
Such a point, with a coordinate whose disc is small, is a point of stabilisation for the path.

## Main results

* `FloerAnalysis.Stab.exists_isOpen_divisor_subset`: the tuples with a point near a given one lie
  in an open set that holds its divisor.
* `FloerAnalysis.Stab.finite_crossing_tuples`: a disc meets a divisor in finitely many tuples.
* `FloerAnalysis.Stab.exists_crossing_coordinate`: the point, for any number of basepoints.
* `FloerAnalysis.Stab.exists_stabSetup_at`: the point and its crossing tuples.
-/

open Set Metric Topology Filter SymmetricProductSpace HeegaardFloer

open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FloerAnalysis.Stab

/-- If an open set holds every tuple that contains a given point, it holds every tuple with a
point near it. -/
theorem exists_isOpen_divisor_subset {S : Type*} [TopologicalSpace S] [CompactSpace S]
    [T2Space S] {d : ℕ} {V : Set (SymmetricProductSpace S d)} (hV : IsOpen V) {w : S}
    (hw : ∀ t : Fin d → S, (∃ j, t j = w) → SymmetricProductSpace.mk t ∈ V) :
    ∃ W : Set S, IsOpen W ∧ w ∈ W ∧
      ∀ x : SymmetricProductSpace S d, (∃ a ∈ points x, a ∈ W) → x ∈ V := by
  set K : Set (Fin d → S) := {t | SymmetricProductSpace.mk t ∈ Vᶜ} with hK
  have hKc : IsCompact K :=
    (hV.isClosed_compl.preimage isQuotientMap_mk.continuous).isCompact
  refine ⟨(⋃ j, (fun t : Fin d → S => t j) '' K)ᶜ,
    (isClosed_iUnion_of_finite fun j => (hKc.image (continuous_apply j)).isClosed).isOpen_compl,
    ?_, ?_⟩
  · rintro h
    obtain ⟨j, t, ht, hj⟩ := mem_iUnion.1 h
    exact ht (hw t ⟨j, hj⟩)
  · rintro x ⟨a, ha, haW⟩
    obtain ⟨t, rfl⟩ := mk_surjective x
    by_contra hx
    obtain ⟨j, rfl⟩ := mem_points_mk.1 ha
    exact haW (mem_iUnion.2 ⟨j, t, hx, rfl⟩)

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {a b : Fin d → Set S}
  {x y : SymmetricProductSpace S d} {V : Set (SymmetricProductSpace S d)}

/-- **A disc meets the divisor of a point off the curves in finitely many tuples**, each the value
at an interior point of the disc, when it is holomorphic about the divisor. -/
theorem finite_crossing_tuples (hV : IsOpen V) {p : S} (hpa : ∀ k, p ∉ a k) (hpb : ∀ k, p ∉ b k)
    (hpV : ∀ t : Fin d → S, (∃ j, t j = p) → SymmetricProductSpace.mk t ∈ V)
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}
    (hwd : IsWhitneyDisk (torus a) (torus b) x y u) (hhol : Bubble.IsHolomorphicIn V u) :
    {ξ ∈ range u | p ∈ points ξ}.Finite ∧
      ∀ ξ ∈ range u, p ∈ points ξ → ∃ ζ ∈ ball (0 : ℂ) 1, diskExtension u ζ = ξ := by
  have hint : ∀ ζ : closedBall (0 : ℂ) 1, p ∈ points (u ζ) → ‖(ζ : ℂ)‖ < 1 := by
    intro ζ hp
    refine (mem_closedBall_zero_iff.1 ζ.2).lt_of_ne fun hζ => ?_
    have hoff : ∀ c : Fin d → Set S, (∀ k, p ∉ c k) → u ζ ∉ torus c := by
      rintro c hc ⟨t, ht, he⟩
      obtain ⟨l, hl⟩ := mem_points_mk.1 (he.symm ▸ hp)
      exact hc l (hl ▸ ht l)
    rcases le_total 0 (ζ : ℂ).re with hre | hre
    · exact hoff a hpa (hwd.2.2.1 ζ hζ hre)
    · exact hoff b hpb (hwd.2.2.2 ζ hζ hre)
  have hball : ∀ ξ ∈ range u, p ∈ points ξ → ∃ ζ ∈ ball (0 : ℂ) 1, diskExtension u ζ = ξ := by
    rintro _ ⟨ζ, rfl⟩ hp
    exact ⟨ζ, mem_ball_zero_iff.2 (hint ζ hp), by simp [diskExtension]⟩
  obtain ⟨n, hn⟩ := CLS.exists_hasClassMultiplicity hpa hpb
    (Quot.mk _ ⟨u, hwd⟩ : WhitneyClass (torus a) (torus b) x y)
  refine ⟨((Bubble.finite_and_ncard_preimage_le hV hpa hpb hpV hn hwd rfl hhol).1.image
    (stripForm u)).subset ?_, hball⟩
  rintro ξ ⟨hξ, hp⟩
  obtain ⟨ζ, hζ, rfl⟩ := hball ξ hξ hp
  have hζ' := mem_ball_zero_iff.1 hζ
  have hval : stripForm u (Complex.equivRealProdCLM (stripInv ζ)) = diskExtension u ζ := by
    rw [StripDisc.stripForm_eq, ContinuousLinearEquiv.symm_apply_apply, stripMap_stripInv hζ']
  exact ⟨Complex.equivRealProdCLM (stripInv ζ),
    ⟨⟨by simpa using ⟨re_stripInv_pos hζ', re_stripInv_lt_one hζ'⟩, mem_univ _⟩,
      by rwa [hval]⟩, hval⟩

variable {D : PointedDiagram} {A : AnalyticData D} {J : MinusContinuation.DiagramPath D}

/-- **A point with finitely many crossing tuples**, for any number of basepoints: for classes at
which the path has finitely many discs of index one up to translation and no non-constant disc of
lower index, some point in the region of a basepoint, with a small coordinate away from a given
finite set, is met by those of index at most one in finitely many tuples of distinct points, with
no further marked point, and an open set about all basepoints stays away from the coordinate and
from these tuples. -/
theorem exists_crossing_coordinate (hJ : A.IsPath J)
    (Q : ∀ x y : D.Generator,
      WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1 → Prop)
    (hfin : ∀ x y : D.Generator,
      Finite {t : Degeneration.Disc D.lower D.upper J x y // Q x y t.1.1})
    (hone : ∀ (x y : D.Generator)
      (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1) (μ : ℤ),
      IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ μ → Q x y φ →
      ∀ u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
        (torus (range ∘ D.upper)) x.1 y.1 φ, (∃ z z', u z ≠ u z') → 1 ≤ μ)
    (i₀ : Fin D.k) {F : Set D.Surface} (hF : F.Finite) :
    ∃ (c : BoundaryCoordinates D.Surface 1) (X : Finset (SymmetricProductSpace D.Surface D.d)),
      (c.coord 0).target = ball 0 4 ∧
      Disjoint (c.coord 0).source
        (Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper ∪ range D.w) ∧
      Disjoint (c.coord 0).source F ∧
      (c.coord 0).source ⊆
        connectedComponentIn (offCurves (range ∘ D.lower) (range ∘ D.upper)) (D.w i₀) ∧
      (∀ x : SymmetricProductSpace D.Surface D.d,
        (∃ a ∈ points x, a ∈ (c.coord 0).source) → x ∈ A.nearDiagonal) ∧
      (∀ ξ ∈ X, c.point 0 ∈ points ξ ∧ (points ξ).Nodup ∧
        ∀ a ∈ points ξ, a ∈ (c.coord 0).source → a = c.point 0) ∧
      (∀ ξ ∈ X, ∀ a ∈ points ξ, a ≠ c.point 0 → a ∉ A.marked) ∧
      (∃ U : Set D.Surface, IsOpen U ∧ range D.w ⊆ U ∧
        (∀ x : SymmetricProductSpace D.Surface D.d, (∃ a ∈ points x, a ∈ U) → x ∈ A.nearDiagonal) ∧
        Disjoint (closure U) (c.coord 0).source ∧
        ∀ ξ ∈ X, ∀ a ∈ points ξ, a ∉ closure U) ∧
      ∀ (x y : D.Generator)
        (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1) (μ : ℤ),
        IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ μ → μ ≤ 1 → Q x y φ →
        ∀ u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
          (torus (range ∘ D.upper)) x.1 y.1 φ, (∃ z z', u z ≠ u z') →
        ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), c.point 0 ∈ points (stripForm u z) →
          stripForm u z ∈ X := by
  classical
  have := SmoothEmbedding.isManifold_real D.Surface
  have : LocallyConnectedSpace D.Surface := ChartedSpace.locallyConnectedSpace ℂ D.Surface
  have hwF : (range D.w ∪ F).Finite := (finite_range _).union hF
  obtain ⟨-, ⟨hBf, hBoff, hV, hdiag, hdiv, hdisj, -⟩, -⟩ := A.exists_isNearlySymmetric
  set α := range ∘ D.lower
  set β := range ∘ D.upper
  -- the finitely many orbits and their representatives
  let Orb := Σ x : D.Generator, Σ y : D.Generator,
    {t : MinusDifferential.IndexOneDiscs SymmetricProductSpace.mk α β J x.1 y.1 // Q x y t.1.1}
  have : Finite D.Generator := D.finite_generator
  have (x y : D.Generator) : Finite
      {t : MinusDifferential.IndexOneDiscs SymmetricProductSpace.mk α β J x.1 y.1 // Q x y t.1.1} :=
    hfin x y
  have : Finite Orb := inferInstance
  choose rep hrep horb using fun O : Orb => O.2.2.1.2.2
  have hhol : ∀ O, Bubble.IsHolomorphicIn A.nearDiagonal (rep O) := fun O =>
    .of_mem_moduliSpace (fun s hs => hJ.2.1 s hs) (hrep O)
  have hmoff : ∀ q ∈ A.marked, (∀ k, q ∉ α k) ∧ ∀ k, q ∉ β k := fun q hq =>
    ⟨fun k hk => disjoint_left.1 hBoff hq (mem_iUnion.2 ⟨k, Or.inl hk⟩),
      fun k hk => disjoint_left.1 hBoff hq (mem_iUnion.2 ⟨k, Or.inr hk⟩)⟩
  let bad : Set D.Surface := (⋃ O, ⋃ ζ ∈ {ζ ∈ ball (0 : ℂ) 1 |
      ¬ (points (diskExtension (rep O) ζ)).Nodup}, {q | q ∈ points (diskExtension (rep O) ζ)}) ∪
    ⋃ O, ⋃ b ∈ A.marked, ⋃ ξ ∈ {ξ ∈ range (rep O) | b ∈ points ξ}, {q | q ∈ points ξ}
  have hbadf : bad.Finite := (finite_iUnion fun O => (finite_diagonalPreimage hV hdiag
    (fun s hs => hJ.2.1 s hs) (A.disjoint_closure.mono_left subset_closure)
    (hrep O)).biUnion fun ζ _ => Multiset.finite_toSet _).union
    (finite_iUnion fun O => hBf.biUnion fun b hb => (finite_crossing_tuples hV (hmoff b hb).1
      (hmoff b hb).2 (fun t ⟨j, hj⟩ => hdiv ⟨t, ⟨j, hj ▸ hb⟩, rfl⟩) (hrep O).2.1
      (hhol O)).1.biUnion fun ξ _ => Multiset.finite_toSet _)
  -- the open set about the basepoint
  obtain ⟨W, hWo, hwW, hWV⟩ := exists_isOpen_divisor_subset hV (w := D.w i₀)
    fun t ⟨j, hj⟩ => hdiv ⟨t, ⟨j, hj ▸ A.w_mem i₀⟩, rfl⟩
  have hoffo : IsOpen (offCurves α β) :=
    isOpen_offCurves (fun k => (D.isClosed_circles k).1) fun k => (D.isClosed_circles k).2
  let C := connectedComponentIn (offCurves α β) (D.w i₀)
  have hCW : IsOpen (W ∩ C) := hWo.inter hoffo.connectedComponentIn
  let e := chartAt ℂ (D.w i₀)
  have hinf : (W ∩ C).Infinite := ((infinite_of_mem_nhds (e (D.w i₀))
      ((e.isOpen_image_of_subset_source (e.open_source.inter hCW) inter_subset_left).mem_nhds
        (mem_image_of_mem e ⟨mem_chart_source ℂ _, hwW,
          mem_connectedComponentIn (D.w_notMem i₀)⟩))).of_image e).mono inter_subset_right
  obtain ⟨p, ⟨hpW, hpC⟩, hp⟩ : ∃ p ∈ W ∩ C, p ∉ bad ∪ (range D.w ∪ F) := by
    by_contra! h
    exact hinf ((hbadf.union hwF).subset h)
  rw [mem_union, not_or] at hp
  obtain ⟨hpbad, hpwF⟩ := hp
  obtain ⟨hpa, hpb⟩ := notMem_of_mem_offCurves (connectedComponentIn_subset _ _ hpC)
  have hpV : ∀ t : Fin D.d → D.Surface, (∃ j, t j = p) →
      SymmetricProductSpace.mk t ∈ A.nearDiagonal := fun t ⟨j, hj⟩ =>
    hWV _ ⟨p, mem_points_mk.2 ⟨j, hj⟩, hpW⟩
  -- the crossing tuples
  have hcr := fun O : Orb =>
    finite_crossing_tuples hV hpa hpb hpV (hrep O).2.1 (hhol O)
  let X : Set (SymmetricProductSpace D.Surface D.d) :=
    ⋃ O, {ξ ∈ range (rep O) | p ∈ points ξ}
  have hXf : X.Finite := finite_iUnion fun O => (hcr O).1
  have hXnodup : ∀ ξ ∈ X, (points ξ).Nodup := by
    rintro ξ hξ
    obtain ⟨O, hξu, hpξ⟩ := mem_iUnion.1 hξ
    obtain ⟨ζ, hζ, rfl⟩ := (hcr O).2 ξ hξu hpξ
    by_contra hnd
    exact hpbad (Or.inl (mem_iUnion.2 ⟨O, mem_biUnion ⟨hζ, hnd⟩ hpξ⟩))
  let others : Set D.Surface := (⋃ ξ ∈ X, {q | q ∈ points ξ}) \ {p}
  have hof : others.Finite := (hXf.biUnion fun ξ _ => Multiset.finite_toSet _).sdiff
  -- the open set about all basepoints
  choose Wb hWbo hwb hWbV using fun i => exists_isOpen_divisor_subset hV (w := D.w i)
    fun t ⟨j, hj⟩ => hdiv ⟨t, ⟨j, hj ▸ A.w_mem i⟩, rfl⟩
  have hwo : ∀ i, D.w i ∉ others ∪ {p} := by
    rintro i (⟨hq, hne⟩ | hq)
    · obtain ⟨ξ, hξ, hq'⟩ := mem_iUnion₂.1 hq
      obtain ⟨O, hξu, hpξ⟩ := mem_iUnion.1 hξ
      exact hpbad (Or.inr (mem_iUnion.2 ⟨O, mem_biUnion (A.w_mem i) (mem_biUnion ⟨hξu, hq'⟩ hpξ)⟩))
    · exact hpwF (Or.inl ⟨i, hq⟩)
  have : LocallyCompactSpace D.Surface := ChartedSpace.locallyCompactSpace ℂ D.Surface
  obtain ⟨L, hLc, hwL, hL⟩ := exists_compact_between (finite_range D.w).isCompact
    ((isOpen_iUnion hWbo).inter (hof.union (finite_singleton p)).isClosed.isOpen_compl)
    (range_subset_iff.2 fun i => ⟨mem_iUnion.2 ⟨i, hwb i⟩, hwo i⟩)
  have hLU : closure (interior L) ⊆ L := hLc.isClosed.closure_subset_iff.2 interior_subset
  obtain ⟨c, hcp, hc, hcO⟩ := exists_coordinates
    (hCW.inter ((hof.union hwF).isClosed.union isClosed_closure).isOpen_compl)
    (show p ∈ (W ∩ C) ∩ (others ∪ (range D.w ∪ F) ∪ closure (interior L))ᶜ from ⟨⟨hpW, hpC⟩,
      fun h => h.elim (fun h => h.elim (fun h' => h'.2 rfl) hpwF)
        fun h => (hL (hLU h)).2 (Or.inr rfl)⟩)
  refine ⟨c, hXf.toFinset, hc, disjoint_left.2 fun q hq h => ?_,
    disjoint_left.2 fun q hq h => (hcO hq).2 (Or.inl (Or.inr (Or.inr h))),
    fun q hq => (hcO hq).1.2,
    fun x ⟨q, hqx, hq⟩ => hWV x ⟨q, hqx, (hcO hq).1.1⟩, fun ξ hξ => ?_,
    fun ξ hξ q hq _ hqB => ?_, ⟨interior L, isOpen_interior, hwL, ?_,
      disjoint_left.2 fun q hq hqc => (hcO hqc).2 (Or.inr hq), ?_⟩,
    fun x y φ μ hμ hμ1 hQ u hu hne z hz hpu => ?_⟩
  · rcases h with h | h
    · exact connectedComponentIn_subset _ _ (hcO hq).1.2 h
    · exact (hcO hq).2 (Or.inl (Or.inr (Or.inl h)))
  · rw [hXf.mem_toFinset] at hξ
    obtain ⟨O, -, hpξ⟩ := mem_iUnion.1 hξ
    rw [hcp]
    refine ⟨hpξ, hXnodup ξ hξ, fun q hq hqc => ?_⟩
    by_contra hqp
    exact (hcO hqc).2 (Or.inl (Or.inl ⟨mem_biUnion hξ hq, hqp⟩))
  · obtain ⟨O, hξu, hpξ⟩ := mem_iUnion.1 (hXf.mem_toFinset.1 hξ)
    exact hpbad (Or.inr (mem_iUnion.2 ⟨O, mem_biUnion hqB (mem_biUnion ⟨hξu, hq⟩ hpξ)⟩))
  · rintro x ⟨a, hax, ha⟩
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hL (interior_subset ha)).1
    exact hWbV i x ⟨a, hax, hi⟩
  · intro ξ hξ q hq hqU
    obtain ⟨-, hn⟩ := hL (hLU hqU)
    by_cases hqp : q = p
    · exact hn (Or.inr hqp)
    · exact hn (Or.inl ⟨mem_biUnion (hXf.mem_toFinset.1 hξ) hq, hqp⟩)
  · rw [hcp] at hpu
    obtain rfl : μ = 1 := le_antisymm hμ1
      (hone x y φ μ hμ hQ u hu hne)
    let O : Orb := ⟨x, y, ⟨⟨⟨φ, hμ⟩, {v | IsTranslate u v}, u, hu, rfl⟩, hQ⟩⟩
    have hmem : stripForm u z ∈ range (rep O) := by
      obtain ⟨c', hc', he⟩ := (show IsTranslate (rep O) u from
        (horb O).subset (IsTranslate.refl u)).exists_eq_comp_diskTranslation
      have hb : HeegaardFloer.stripMap (Complex.equivRealProdCLM.symm z) ∈ closedBall (0 : ℂ) 1 :=
        StripDisc.stripMap_mem_closedBall (by rw [StripDisc.re_equivRealProdCLM_symm]; exact hz.1)
      refine ⟨diskTranslation c' hc' ⟨_, hb⟩, ?_⟩
      rw [StripDisc.stripForm_eq, diskExtension, dif_pos hb]
      exact (DFunLike.congr_fun he _).symm
    exact hXf.mem_toFinset.2 (mem_iUnion.2 ⟨O, hmem, hpu⟩)

/-- **The point of stabilisation up to a level**: at a regular path with, up to a multiplicity
at a basepoint, finitely many discs of index one and none non-constant of lower index, some point
in the region of the basepoint has a setup of that level whose disc avoids a given finite set. -/
theorem exists_stabSetup_of_level {D : PointedDiagram} {A : AnalyticData D}
    {J : MinusContinuation.DiagramPath D} [Fact (1 ≤ (3 : ℝ≥0∞))]
    (hJ : A.IsPath J ∧ D.IsMinusRegular 3 J) (i₀ : Fin D.k) (L : WithTop ℤ)
    (hfin : ∀ x y : D.Generator, Finite {t : Degeneration.Disc D.lower D.upper J x y //
      ∀ n : ℤ, IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (D.w i₀) t.1.1 n →
        (n : WithTop ℤ) ≤ L})
    (hone : ∀ (x y : D.Generator)
      (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1) (μ : ℤ),
      IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ μ →
      (∀ n : ℤ, IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (D.w i₀) φ n →
        (n : WithTop ℤ) ≤ L) →
      ∀ u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
        (torus (range ∘ D.upper)) x.1 y.1 φ, (∃ z z', u z ≠ u z') → 1 ≤ μ)
    {F : Set D.Surface} (hF : F.Finite) :
    ∃ S : StabSetup D A J, S.index = i₀ ∧ S.level = L ∧ Disjoint (S.coord.coord 0).source F := by
  obtain ⟨c, X, hc, hdis, hz, hsub, hnear, hpts, hmark, ⟨U, hU, hwU, hUV, hUc, hUX⟩, hX⟩ :=
    exists_crossing_coordinate hJ.1 _ hfin hone i₀ hF
  exact ⟨{
    coord := c
    crossings := X
    target := hc
    index := i₀
    level := L
    good := hJ
    disjoint := hdis
    source_subset := hsub
    mem_nearDiagonal := hnear
    points_crossing := hpts
    notMem_marked := hmark
    guard := U
    isOpen_guard := hU
    range_w_subset_guard := hwU
    guard_nearDiagonal := hUV
    disjoint_guard := hUc
    notMem_guard := hUX
    mem_crossings := hX }, rfl, rfl, hz⟩

/-- **The point of stabilisation**: at a path whose discs are regular, with finitely many of
index one, some point in the region of a basepoint has a setup whose disc avoids a given finite
set. -/
theorem exists_stabSetup_at {D : PointedDiagram} {A : AnalyticData D}
    {J : MinusContinuation.DiagramPath D} [Fact (1 ≤ (3 : ℝ≥0∞))]
    (hJ : A.IsPath J ∧ D.IsMinusRegular 3 J) (hr : MinusContinuation.HasRegularLowDiscs 3 J)
    (i₀ : Fin D.k) {F : Set D.Surface} (hF : F.Finite) :
    ∃ S : StabSetup D A J, S.index = i₀ ∧ S.level = ⊤ ∧ Disjoint (S.coord.coord 0).source F :=
  exists_stabSetup_of_level hJ i₀ ⊤ (fun x y => @Subtype.finite _ (hr.finite x y) _)
    (fun _ _ _ _ hμ _ _ hu hne =>
      hr.one_le_index (by norm_num) ENNReal.ofNat_ne_top hJ.1 hu hne hμ) hF

end FloerAnalysis.Stab

end
