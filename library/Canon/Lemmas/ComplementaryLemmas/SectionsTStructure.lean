import Canon.Lemmas.InfinityCat.AugmentedSections
import Canon.Lemmas.InfinityCat.Stable.SquareTransfer
import Canon.Lemmas.InfinityCat.Stable.ZeroSuspension
import Canon.Lemmas.InfinityCat.Straightening.Point
import Canon.Lemmas.InfinityCat.TStructureOfHomotopy
import Canon.Lemmas.InfinityCat.Transport.Equivalence
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Cover.DiagramTStructure

/-!
# t-structures on limits of infinity-categories

The limit of a diagram of stable infinity-categories with t-structures, in the form of coCartesian
sections, has a t-structure that is read off on every member of the diagram, and no other for which
the projections are t-exact.  The diagrams over a point are single infinity-categories.

## Main results

* `ComplementaryLemmas.isTStructure_sections`: the t-structure of the limit.
* `ComplementaryLemmas.isTStructure_eq_of_subset`: of two t-structures none contains the other.
* `ComplementaryLemmas.isTStructure_zeros`: the t-structure for which all objects are coconnective.
* `ComplementaryLemmas.isTStructure_pointFibre` and further lemmas: the fibre over a point.
-/

universe w u

open CategoryTheory Limits Simplicial MonoidalCategory CartesianMonoidalCategory InfinityCat SSet
  Opposite SatakeTheory.CoarseFunctor

namespace ComplementaryLemmas

/-- The coCartesian sections of a family of stable infinity-categories with t-structures, with
continuous t-exact transports, have the t-structure read off on every value. -/
theorem isTStructure_sections {K X S : SSet.{u}} [Quasicategory X] [Quasicategory S] {q : X ⟶ S}
    {M : K ⟶ S} {g : K ⊗ Δ[0] ⟶ S} (hg : g = fst K Δ[0] ≫ M) {A B : Set (X _⦋0⦌)}
    (hq : IsCoCartesianFibration q)
    (ht : ∀ s, IsTStructure (fibre q s : SSet.{u}) {F | F.1 ∈ A} {F | F.1 ∈ B})
    (hF : ∀ {s t : S _⦋0⦌} (f : Edge s t), ∃ F, IsAssociatedFunctor q f F ∧
      SSet.PreservesSmallColimits.{w} F ∧
      IsTExact F {F | F.1 ∈ A} {F | F.1 ∈ B} {F | F.1 ∈ A} {F | F.1 ∈ B}) :
    IsTStructure (coCartesianSections q g : SSet.{u})
      {F | ∀ i, (coCartesianSectionsEval q g i).app _ F ∈ A}
      {F | ∀ i, (coCartesianSectionsEval q g i).app _ F ∈ B} := by
  subst hg
  have hmem {C : Set (X _⦋0⦌)} (hC : ∀ s {x y : (fibre q s : SSet.{u}) _⦋0⦌},
      Nonempty (hoObj x ≅ hoObj y) → x.1 ∈ C → y.1 ∈ C)
      (hFC : ∀ {s t : S _⦋0⦌} (f : Edge s t), ∃ F, IsAssociatedFunctor q f F ∧
        ∀ x : (fibre q s : SSet.{u}) _⦋0⦌, x.1 ∈ C → (F.app _ x).1 ∈ C) (e : X _⦋1⦌)
      (he : IsCoCartesianEdge q e) (h : X.δ 1 e ∈ C) : X.δ 0 e ∈ C := by
    obtain ⟨F, hF, hFC⟩ := hFC (Edge.mk' (q.app _ e))
    exact mem_of_isCoCartesianEdge hq hF (hC _) he rfl
      (x := ⟨X.δ 1 e, (vertex_mem_fibre_iff q _ _).2 (SSet.δ_naturality_apply q 1 e)⟩)
      (y := ⟨X.δ 0 e, (vertex_mem_fibre_iff q _ _).2 (SSet.δ_naturality_apply q 0 e)⟩) rfl rfl
      (hFC _ h)
  have hst (s : S _⦋0⦌) : IsStableCategory (fibre q s : SSet.{u}) := (ht s).isStableCategory
  exact isTStructure_coCartesianSections (P := A) (Q := B) (M := M) hq (fun k => ht _)
    (hmem (fun s => (ht s).connective_of_iso) fun f =>
      let ⟨F, h, _, h', _⟩ := hF f
      ⟨F, h, h'⟩)
    (fun e _ he _ => hmem (fun s => (ht s).coconnective_of_iso) (fun f =>
      let ⟨F, h, _, _, h'⟩ := hF f
      ⟨F, h, h'⟩) e he) hst
    (fun s => exists_isFinalCone_of_isStableCategory (hst s))
    (fun s => by
      have := (hst s).quasicategory
      exact hasColimitsOfShape_of_hasFiniteColimits (hasFiniteColimits_of_stable (hst s)) _)
    (fun {s t} f => by
      obtain ⟨F, hF, hFc, -⟩ := hF f
      have := (hst s).quasicategory
      have := (hst t).quasicategory
      refine ⟨F, hF, (preservesSmallColimits_iff _).1 hFc _ fun n => ?_, fun x hx =>
        isZeroVertex_app_of_preservesSmallColimits hFc (hst t).exists_zero hx⟩
      have : Finite ((Λ[2, 0] : SSet.{u}).obj n) := Subtype.finite
      exact Countable.toSmall _)
    (fun k => Subcomplex.lift (coCartesianSectionsEval q _ k) (range_le_fibre q _ _ (by
      rw [coCartesianSectionsEval_comp, lift_fst_assoc, const_comp])))
    (fun k => Subcomplex.lift_ι _ _)

/-- Two t-structures of which one is contained in the other agree. -/
theorem isTStructure_eq_of_subset {C : SSet.{u}} {A B A' B' : Set (C _⦋0⦌)}
    (h : IsTStructure C A B) (h' : IsTStructure C A' B') (hA : A ⊆ A') (hB : B ⊆ B') :
    A = A' ∧ B = B' := by
  obtain ⟨t, htA, htB⟩ := exists_tStructure_stableHomotopy h.isStableCategory h
  obtain ⟨t', htA', htB'⟩ := exists_tStructure_stableHomotopy h.isStableCategory h'
  have hge (Y : SatakeTheory.StableHomotopy h.isStableCategory) (hY : t.ge 1 Y) : t'.ge 1 Y := by
    rw [ge_iff_ge_zero] at hY ⊢
    exact (htB' (Y⟦(1 : ℤ)⟧).as.as).2 (hB ((htB (Y⟦(1 : ℤ)⟧).as.as).1 hY))
  have hle (Y : SatakeTheory.StableHomotopy h.isStableCategory) (hY : t.le (-1) Y) :
      t'.le (-1) Y := by
    rw [le_iff_le_zero] at hY ⊢
    exact (htA' (Y⟦(-1 : ℤ)⟧).as.as).2 (hA ((htA (Y⟦(-1 : ℤ)⟧).as.as).1 hY))
  refine ⟨hA.antisymm fun x hx => (htA x).1 ?_, hB.antisymm fun x hx => (htB x).1 ?_⟩
  · have : t'.IsLE (hoObj x : SatakeTheory.StableHomotopy h.isStableCategory) 0 := ⟨(htA' x).2 hx⟩
    exact ((t.isLE_iff_orthogonal 0 1 rfl _).2 fun Y f hY =>
      have : t'.IsGE Y 1 := ⟨hge Y hY.ge⟩
      t'.zero f 0 1 (by omega)).le
  · have : t'.IsGE (hoObj x : SatakeTheory.StableHomotopy h.isStableCategory) 0 := ⟨(htB' x).2 hx⟩
    exact ((t.isGE_iff_orthogonal (-1) 0 rfl _).2 fun Y f hY =>
      have : t'.IsLE Y (-1) := ⟨hle Y hY.le⟩
      t'.zero f (-1) 0 (by omega)).ge

/-- In a stable infinity-category the zero objects are the connective part of a t-structure. -/
theorem isTStructure_zeros {C : SSet.{u}} (hC : IsStableCategory C) :
    IsTStructure C {v | IsZeroVertex C v} Set.univ where
  isStableCategory := hC
  connective_of_iso := fun ⟨e⟩ hx =>
    have := hC.quasicategory
    isZeroVertex_of_iso e hx
  coconnective_of_iso _ _ := Set.mem_univ _
  connective_suspension h hx :=
    have := hC.quasicategory
    isZeroVertex_of_isSuspension hx h
  coconnective_loop _ _ := Set.mem_univ _
  hom_subsingleton hx _ _ :=
    have := hC.quasicategory
    subsingleton_hom_of_isHomInitial hx.1 _
  exists_triangle x := by
    have := hC.quasicategory
    obtain ⟨o, ho⟩ := hC.exists_zero
    obtain ⟨g⟩ := (isStronglyInitial_of_isHomInitial ho.1).nonempty_edge x
    obtain ⟨w, htop, h₀₁, hpo⟩ := exists_nullPushout hC g
    refine ⟨diagramVertex w, ?_, ?_, ?_⟩
    · simp only [IsCoexactTriangle, squareCorner, homOfVertex_diagramVertex_eq]
      exact ⟨h₀₁, hpo⟩
    · rw [squareCorner, homOfVertex_diagramVertex_eq]
      exact ((unitSquareEdge 0 0 1 0).map w).tgt_eq.symm.trans
        ((congrArg (C.δ 0) htop).trans g.tgt_eq)
    · obtain ⟨y, hy⟩ := exists_isSuspension hC (squareCorner C (diagramVertex w) 1 1)
      refine ⟨?_, y, Set.mem_univ _, hy⟩
      rw [Set.mem_ofPred_eq, squareCorner, homOfVertex_diagramVertex_eq,
        ← ((unitSquareEdge 0 0 1 0).map w).src_eq, show ((unitSquareEdge 0 0 1 0).map w).edge =
          g.edge from htop, g.src_eq]
      exact ho

section Point

variable {C : SSet.{u}} {A B : Set (C _⦋0⦌)} (i : (Δ[0] : SSet.{u}) _⦋0⦌)

/-- Over a point there is one fibre. -/
theorem isEquivalence_pointFibre [Quasicategory C] :
    IsEquivalence (fibre (stdSimplex.isTerminalObj₀.from C) i).ι := by
  have := isIso_fibre_ι_point (stdSimplex.isTerminalObj₀.from C) i
  have : Quasicategory (fibre (stdSimplex.isTerminalObj₀.from C) i : SSet.{u}) :=
    quasicategory_of_iso (asIso (fibre (stdSimplex.isTerminalObj₀.from C) i).ι).symm
  exact isEquivalence_of_isIso _

/-- The fibre over a point has the t-structures of the whole. -/
theorem isTStructure_pointFibre (h : IsTStructure C A B) :
    IsTStructure (fibre (stdSimplex.isTerminalObj₀.from C) i : SSet.{u}) {F | F.1 ∈ A}
      {F | F.1 ∈ B} :=
  have := h.isStableCategory.quasicategory
  h.preimage (isEquivalence_pointFibre i)

/-- The fibre over a point has the filtered colimits of the whole. -/
theorem isClosedUnderFilteredColimits_pointFibre [Quasicategory C]
    (hB : IsClosedUnderFilteredColimits.{w} C B) :
    IsClosedUnderFilteredColimits.{w} (fibre (stdSimplex.isTerminalObj₀.from C) i : SSet.{u})
      {F | F.1 ∈ B} := fun K hK p c hf hc hp => by
  obtain ⟨c', ha, -, hc'⟩ := ((isEquivalence_pointFibre i).mapsToColimit_iff c).2 hc
  have := hB K hK _ c' hf hc' hp
  rwa [ha] at this

/-- Over a point every transport is the identity. -/
theorem exists_transport_point [Quasicategory C] {i j : (Δ[0] : SSet.{u}) _⦋0⦌} (f : Edge i j) :
    ∃ F, IsAssociatedFunctor (stdSimplex.isTerminalObj₀.from C) f F ∧
      SSet.PreservesSmallColimits.{w} F ∧
      IsTExact F {F | F.1 ∈ A} {F | F.1 ∈ B} {F | F.1 ∈ A} {F | F.1 ∈ B} := by
  obtain rfl : i = j := stdSimplex.objEquiv.injective (Subsingleton.elim _ _)
  obtain rfl : f = Edge.id i := Edge.ext (stdSimplex.objEquiv.injective (Subsingleton.elim _ _))
  exact ⟨𝟙 _, isAssociatedFunctor_id (Straightening.isCoCartesianFibration_toPoint C) i,
    PresentableObj.preservesSmallColimits_id _, fun _ h => h, fun _ h => h⟩

end Point

/-- If the base contracts onto a vertex, evaluation of coCartesian sections there is an
equivalence. -/
theorem isEquivalence_eval_of_contraction {X S : SSet.{u}} [Quasicategory S] {q : X ⟶ S}
    (hq : IsCoCartesianFibration q) {i : S _⦋0⦌} {c : S ⊗ Δ[1] ⟶ S} (h₀ : ι₀ ≫ c = SSet.const i)
    (h₁ : ι₁ ≫ c = 𝟙 _) (hi : lift (SSet.const i) (𝟙 Δ[1]) ≫ c = SSet.const i)
    {e : (coCartesianSections q (fst S Δ[0]) : SSet.{u}) ⟶ (fibre q i : SSet.{u})}
    (he : e ≫ (fibre q i).ι = coCartesianSectionsEval q _ i)
    [Quasicategory (coCartesianSections q (fst S Δ[0]) : SSet.{u})]
    [Quasicategory (fibre q i : SSet.{u})] : IsEquivalence e := by
  have sq : IsPullback (fibre q i).ι (stdSimplex.isTerminalObj₀.from (fibre q i : SSet.{u})) q
      (lift (SSet.const i) (𝟙 (Δ[0] : SSet.{u})) ≫ fst _ _) := by
    rw [lift_fst]
    exact isPullback_fibre_point q i
  obtain ⟨e', -, he', hr⟩ := hq.exists_evaluation_trivialFibration_of_contraction h₀ h₁ hi sq
  obtain rfl : e' = e := (cancel_mono (fibre q i).ι).1 (he'.trans he.symm)
  exact isEquivalence_of_trivialFibration _ fun n =>
    hr _ (MorphismProperty.monomorphisms.infer_property _)

end ComplementaryLemmas
