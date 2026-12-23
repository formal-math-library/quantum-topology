/-
An isotopy of one family of circles in a stage.
-/
import Canon.Bridge.Proofs.Sutured.Nice.CurveImage
import Canon.Bridge.Proofs.Sutured.Nice.NiceOfStage
import Canon.Bridge.Proofs.Sutured.Nice.Polygonal.Pushed
import Canon.Bridge.Proofs.Sutured.Nice.Swept.DiagramIsotopy
import Canon.Lemmas.FloerAnalysis.ISO.AmbientTransfer
import Canon.Lemmas.Sutured.Decomposition.MoveDecomposition

/-!
# Isotopies in a stage

In a stage one family of circles may be moved by an isotopy of the closed surface with compact
support in the surface of the diagrams off the completed edges of that family, as long as the
families still cross: there is a stage in the same frame with these circles and the other family
as before.  The decomposing surface moves by an isotopy that preserves the parts of the boundary,
so the property it keeps has to be invariant under those.

## Main definitions

* `Sutured.Nice.IsMoveInvariant Q`: moved surfaces keep the property.

## Main results

* `Sutured.Nice.isMoveInvariant_isDecomposition`, `Sutured.Nice.isMoveInvariant_isOuter`: the
  decompositions and the outer structures are kept.
* `Sutured.Nice.Stage.exists_isotopy`: the moved stage.
* `Sutured.Nice.Stage.hasIsotopies`: isotopies lead from stage to stage.
-/

open scoped Manifold ContDiff Topology ComplexConjugate
open Set Function
open HeegaardFloer.CurveFamily (Crosses)

noncomputable section

namespace Sutured.Nice

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {F : Frame M} {Q : DecomposingSurface γ → Prop}

/-- A surface moved by a preserving isotopy keeps the property. -/
def IsMoveInvariant (Q : DecomposingSurface γ → Prop) : Prop :=
  ∀ G, γ.IsPreservingIsotopy G → ∀ (S : DecomposingSurface γ) T (h : IsDecomposingTube γ T),
    (∀ p, T p = G 1 (S.tube p)) → Q S → Q (S.withTube T h)

/-- Both of two invariant properties are kept. -/
theorem IsMoveInvariant.and {P : DecomposingSurface γ → Prop} (hP : IsMoveInvariant P)
    (hQ : IsMoveInvariant Q) : IsMoveInvariant fun S => P S ∧ Q S :=
  fun G hG S T h he hS => ⟨hP G hG S T h he hS.1, hQ G hG S T h he hS.2⟩

/-- A moved surface has the same decompositions. -/
theorem isMoveInvariant_isDecomposition {M' : Type*} [TopologicalSpace M']
    [ChartedSpace (EuclideanHalfSpace 3) M'] [IsManifold (𝓡∂ 3) ∞ M'] [CompactSpace M']
    [T2Space M'] {o' : Manifold.Orientation (𝓡∂ 3) M'} (γ' : SuturedManifold o')
    (hT : γ.tori = ∅) :
    IsMoveInvariant fun S : DecomposingSurface γ => S.IsDecomposition γ' :=
  fun _ hG _ _ h he hS => hS.withTube_moved hG hT h he

/-- A moved surface has the same outer structures. -/
theorem isMoveInvariant_isOuter (hT : γ.tori = ∅) (O : γ.Spinc → Prop) :
    IsMoveInvariant fun S : DecomposingSurface γ => ∀ s, S.IsOuter s ↔ O s :=
  fun _ hG _ _ h he hS s => (DecomposingSurface.isOuter_withTube_iff _ hG hT h he).trans (hS s)

/-- A holomorphic local diffeomorphism has an injective differential over the reals. -/
theorem injective_mfderiv_real_of_isLocalDiffeomorph {X Y : Type*} [TopologicalSpace X]
    [ChartedSpace ℂ X] [TopologicalSpace Y] [ChartedSpace ℂ Y] {f : X → Y}
    (hf : IsLocalDiffeomorph 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω f) (x : X) :
    Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f x) := by
  have hc := (hf.mdifferentiable (by simp) x).hasMFDerivAt
  have h2 : HasFDerivWithinAt (writtenInExtChartAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) x f)
      (mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) f x : ℂ →L[ℂ] ℂ) (range 𝓘(ℂ, ℂ)) (extChartAt 𝓘(ℂ, ℂ) x x) := hc.2
  have hr : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f x
      ((mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) f x : ℂ →L[ℂ] ℂ).restrictScalars ℝ) :=
    ⟨hc.1, h2.restrictScalars ℝ⟩
  rw [hr.mfderiv]
  exact ((hf x).mfderivToContinuousLinearEquiv (by simp)).injective

namespace Stage

variable (s : Stage F Q)

/-- The inclusion is smooth over the reals. -/
theorem contMDiff_inclusion : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ s.inclusion :=
  contMDiff_real_of_complex s.isLocalDiffeomorph.contMDiff

/-- The circles are smooth in the angle. -/
theorem contMDiff_diagram_circle (c : Bool) (i : Fin s.diagram.size) :
    ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun θ : ℝ => family s.diagram c i (Circle.exp θ) := by
  refine ContMDiff.of_le ?_ (by simp : (1 : ℕ∞ω) ≤ ∞)
  cases c
  exacts [(s.diagram.lower_isSmoothEmbedding i).contMDiff.comp contMDiff_circleExp,
    (s.diagram.upper_isSmoothEmbedding i).contMDiff.comp contMDiff_circleExp]

/-- The first curves of each family are the circles. -/
theorem fine_family (c : Bool) (i : Fin s.diagram.size) (t : Circle) :
    s.fine.curve c (Fin.castAdd F.num i) t = s.inclusion (family s.diagram c i t) := by
  cases c
  exacts [s.fine_lower i t, s.fine_upper i t]

/-- **An isotopy of one family of circles in a stage.** -/
theorem exists_isotopy (hQ : IsMoveInvariant Q) (c : Bool) {L : Set F.Closed} (hL : IsCompact L)
    (hLs : L ⊆ F.surface) (hLA : ∀ i, Disjoint L (range (F.added c i)))
    (Φ : FloerAnalysis.Isotopy.AmbientIsotopy 𝓘(ℝ, ℂ) Lᶜ)
    (hcr : Crosses (fun k => Φ.map 1 ∘ s.fine.curve c k) (s.fine.curve (!c))) :
    ∃ (s' : Stage F Q) (h : s'.diagram.size = s.diagram.size),
      (∀ i, range (s'.fine.curve (!c) (Fin.castAdd F.num i)) =
        range (s.fine.curve (!c) (Fin.castAdd F.num (Fin.cast h i)))) ∧
      ∀ i, range (s'.fine.curve c (Fin.castAdd F.num i)) =
        Φ.map 1 '' range (s.fine.curve c (Fin.castAdd F.num (Fin.cast h i))) := by
  classical
  have : IsManifold 𝓘(ℝ, ℂ) ∞ F.Closed := HeegaardFloer.SmoothEmbedding.isManifold_real _
  have : IsManifold 𝓘(ℝ, ℂ) ∞ s.diagram.Surface :=
    HeegaardFloer.SmoothEmbedding.isManifold_real _
  -- the isotopy on the surface of the diagram
  obtain ⟨L', hL', hL'eq, Φ', hΦ'⟩ :=
    FloerAnalysis.Isotopy.AmbientIsotopy.exists_transfer (ι := (id : F.Closed → F.Closed))
      (ι' := s.inclusion) contMDiff_id s.contMDiff_inclusion Topology.IsEmbedding.id
      s.isOpenEmbedding_inclusion.isEmbedding
      (fun z => by rw [mfderiv_id]; exact injective_id)
      (fun z => injective_mfderiv_real_of_isLocalDiffeomorph s.isLocalDiffeomorph z)
      F.isOpen_surface (by rw [range_id, univ_inter, s.range_inclusion, inter_self]) hL
      (by rw [image_id]; exact hLs) Φ
  have hmove : ∀ x, s.inclusion (Φ'.map 1 x) = Φ.map 1 (s.inclusion x) := fun x =>
    hΦ' 1 (s.inclusion x) x rfl
  have hedge : Disjoint L' (avoidedEdge s.cut c) := by
    rw [hL'eq, image_id, disjoint_left]
    intro x hx hxE
    have h1 : s.inclusion x ∈ F.surface ∩ ⋃ i, range (F.added c i) := by
      cases c
      exacts [s.image_edgeB.subset (mem_image_of_mem _ hxE),
        s.image_edgeA.subset (mem_image_of_mem _ hxE)]
    obtain ⟨i, hi⟩ := mem_iUnion.1 h1.2
    exact disjoint_left.1 (hLA i) hx hi
  have hfix : ∀ i t, Φ.map 1 (F.added c i t) = F.added c i t := fun i t =>
    Φ.map_eq_self 1 _ fun h => disjoint_left.1 (hLA i) h (mem_range_self t)
  -- the crossings on the surface of the diagram
  have hcr' : Crosses (fun i => Φ'.map 1 ∘ family s.diagram c i) (family s.diagram (!c)) := by
    refine crosses_of_crosses_comp (φ := s.inclusion)
      (fun i => ((Φ'.map 1).contMDiff.of_le (by simp)).comp (s.contMDiff_diagram_circle c i))
      (fun i => s.contMDiff_diagram_circle (!c) i)
      (s.contMDiff_inclusion.mdifferentiable (by simp)) ?_
    intro i j u t hut
    have h1 : (s.inclusion ∘ Φ'.map 1 ∘ family s.diagram c i) =
        Φ.map 1 ∘ s.fine.curve c (Fin.castAdd F.num i) := funext fun x => by
      simp only [comp_apply, hmove, s.fine_family]
    have h2 : (s.inclusion ∘ family s.diagram (!c) j) =
        s.fine.curve (!c) (Fin.castAdd F.num j) := funext fun x => (s.fine_family _ _ _).symm
    simp only [h1, h2] at hut ⊢
    exact hcr _ _ u t hut
  obtain ⟨m, G, hT, hG, hadapted, hmc, hmn⟩ :=
    exists_isotoped_adapted s.adapted c hL' hedge Φ' (by
      cases c
      exacts [hcr', crosses_symm hcr'])
  let curve : Bool → Fin (s.diagram.size + F.num) → Circle → F.Closed := fun b k =>
    if b = c then Φ.map 1 ∘ s.fine.curve b k else s.fine.curve b k
  have hcurve : ∀ b, HeegaardFloer.CurveFamily.IsCurveFamily (curve b) := fun b => by
    by_cases hb : b = c
    · simp only [curve, if_pos hb]
      exact isCurveFamily_comp (s.fine.isCurveFamily b) (Φ.map 1)
    · simp only [curve, if_neg hb]
      exact s.fine.isCurveFamily b
  have hfam : ∀ b i t, curve b (Fin.castAdd F.num i) t =
      s.inclusion (m.move b (family s.diagram b i t)) := fun b i t => by
    by_cases hb : b = c
    · subst hb
      simp only [curve, if_pos rfl, comp_apply, hmc, hmove, s.fine_family]
    · obtain rfl : b = !c := (Bool.eq_not_iff).2 hb
      simp only [curve, if_neg hb, hmn, s.fine_family]
  let s' : Stage F Q :=
    { diagram := m.diagram
      cut := s.cut
      decomposing := s.decomposing.withTube _ hT
      adapted := hadapted
      keeps := hQ G hG _ _ hT (fun p => rfl) s.keeps
      inclusion := s.inclusion
      injective := s.injective
      isLocalDiffeomorph := s.isLocalDiffeomorph
      range_inclusion := s.range_inclusion
      embedding_inclusion := s.embedding_inclusion
      closure_region := s.closure_region
      image_edgeA := s.image_edgeA
      image_edgeB := s.image_edgeB
      fine :=
        { curve := curve
          isCurveFamily := hcurve
          crosses := by
            cases c
            · simpa [curve] using hcr
            · simpa [curve] using crosses_symm hcr }
      fine_lower := fun i t => hfam false i t
      fine_upper := fun i t => hfam true i t
      fine_added := fun b i => by
        show curve b (Fin.natAdd s.diagram.size i) = F.added b i
        by_cases hb : b = c
        · subst hb
          funext t
          simp only [curve, if_pos rfl, comp_apply, s.fine_added, hfix]
        · simp only [curve, if_neg hb, s.fine_added] }
  refine ⟨s', rfl, fun i => ?_, fun i => ?_⟩
  · show range (curve (!c) (Fin.castAdd F.num i)) = _
    simp only [curve, if_neg (Bool.not_ne_self c)]
    rfl
  · show range (curve c (Fin.castAdd F.num i)) = _
    simp only [curve, if_pos rfl, range_comp]
    rfl

/-- Isotopies of one family lead from stage to stage, for a property that moved surfaces keep. -/
theorem hasIsotopies (hQ : IsMoveInvariant Q) : HasIsotopies F Q :=
  fun s c _ hL hLs hLA Φ hcr => s.exists_isotopy hQ c hL hLs hLA Φ hcr

end Stage

end Sutured.Nice
