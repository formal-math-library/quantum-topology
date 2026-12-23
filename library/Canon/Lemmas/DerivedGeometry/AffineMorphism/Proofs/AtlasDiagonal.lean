import Canon.Bridge.Proofs.DerivedGeometry.AnimatedEquivalence
import Canon.DerivedGeometry.ArtinStack
import Canon.Lemmas.DerivedGeometry.AffineDescent.EffectiveDescent
import Canon.Lemmas.DerivedGeometry.AffineMorphism.Proofs.ZariskiLocal
import Canon.Lemmas.DerivedGeometry.EtaleLift.SmoothSections
import Canon.Lemmas.DerivedGeometry.PerfectStacks.Proofs.QuotientDiagonal
import Canon.Lemmas.DerivedGeometry.SmoothDescent.AtlasCover

/-!
# A smooth atlas by affines makes the diagonal affine

Let a derived stack have a smooth atlas whose members are affine over it.  Every point is, Zariski
locally and then étale locally, the target of a map from a member, as smooth surjections have
sections étale locally, and then its slice is affine.  So the paths over every pair of points are
affine locally, hence affine, as affineness descends, and the diagonal is affine.

See more: Gaitsgory–Rozenblyum, *A study in derived algebraic geometry* I.2, 4.1.

## Main results

* `DerivedGeometry.isAffineMorphism_forget_of_edge`: targets of maps from a point with affine
  slice.
* `DerivedGeometry.Prestack.hasAffineDiagonal_of_isSmoothAtlas`: the diagonal is affine.
* `DerivedGeometry.Prestack.isArtinStack_of_isSmoothAtlas`: an Artin stack from its atlas.
-/

universe u

open CategoryTheory CategoryTheory.Limits Simplicial MonoidalCategory CartesianMonoidalCategory
  Opposite SSet InfinityCat

noncomputable section

attribute [local instance] DivisionRing.toRatAlgebra

namespace DerivedGeometry

/-- The slice under the target of an edge from a point with affine slice is affine, when the base
has pushouts. -/
theorem isAffineMorphism_forget_of_edge {B Y : SSet.{u + 1}} [Quasicategory B]
    (hpush : HasColimitsOfShape (pushout intervalZero.{u + 1} intervalZero.{u + 1}) B)
    {q : Y ⟶ B} (hq : leftFibrations q) {a y : Y _⦋0⦌} (e : SSet.Edge a y)
    (ha : IsAffineMorphism (altSlice.forget (SSet.const a : Δ[0] ⟶ Y))) :
    IsAffineMorphism (altSlice.forget (SSet.const y : Δ[0] ⟶ Y)) := by
  have := quasicategory_of_leftFibrations hq
  let σ := altSlice.forget (SSet.const a : Δ[0] ⟶ Y)
  have hσ : leftFibrations σ := altSlice.leftFibrations_forget _
  have hσq : leftFibrations (σ ≫ q) :=
    MorphismProperty.comp_mem leftHornInclusions.{u + 1}.rlp _ _ hσ hq
  have := quasicategory_of_leftFibrations hσ
  obtain ⟨x, rfl, -⟩ := exists_slicePointEdge_eq e
  have : Quasicategory (Over.mk (σ ≫ q)).left := quasicategory_of_leftFibrations hσ
  obtain ⟨s, hs, -⟩ := exists_slice_vertex x
  obtain ⟨l, hl, -⟩ := exists_slice_vertex a
  exact isAffineMorphism_forget_app (X := Over.mk (σ ≫ q)) (Z := Over.mk q) hσq hq
    (Over.homMk σ) ha x (isAffineMorphism_of_isStronglyInitial hpush _ hσq
      (MorphismProperty.comp_mem leftHornInclusions.{u + 1}.rlp _ _
        (altSlice.leftFibrations_forget _) hσq) ⟨s, hs⟩ ⟨l, hl⟩)

namespace Prestack

variable {k : Type u} [Field k] [CharZero k] {Y : Prestack k}

/-- **A derived stack with a smooth atlas by affines has affine diagonal.** -/
theorem hasAffineDiagonal_of_isSmoothAtlas (hY : IsDerivedStack Y.obj) {ι : Type (u + 1)}
    {u : ι → Y.points _⦋0⦌} (hu : IsSmoothAtlas Y u) : HasAffineDiagonal Y.proj := by
  have := animatedAlgebras.quasicategory k
  have := quasicategory_dgAlgebra k
  have hT := isEquivalence_toAnimated k
  let p := Y.proj
  have hp : leftFibrations p := Y.property
  have : Quasicategory Y.points := quasicategory_of_leftFibrations hp
  have : Quasicategory (Limits.pullback p p) :=
    quasicategory_of_leftFibrations (leftFibrations_diagonalObj hp)
  let D : Over (animatedAlgebras k : SSet.{u + 1}) := Over.mk (Limits.pullback.snd p p ≫ p)
  have hD : IsDerivedStack D := isDerivedStack_pairs hY
  have hdesc := fun {T L : SSet.{u + 1}} (p : T ⟶ L) r =>
    AffineDescent.exists_isStronglyInitial_of_etale hT p r
  let P : Set (Y.points _⦋0⦌) :=
    {y | IsAffineMorphism (altSlice.forget (SSet.const y : Δ[0] ⟶ Y.points))}
  have hP : ∀ x y, SSet.Edge x y → x ∈ P → y ∈ P := fun x y e hx =>
    isAffineMorphism_forget_of_edge (animatedAlgebras.hasPushouts k) hp e hx
  have hmem : ∀ i, u i ∈ P := fun i => by
    have h := hu.1 i
    first
      | exact h.isAffineMorphism
      | exact h.3
      | exact h.4
      | exact h.2.1
      | exact h.3.1
      | exact fun y => (h.2 y).imp fun _ h => h.1
      | exact fun y => (h.3 y).imp fun _ h => h.1
      | exact fun y => (h.4 y).imp fun _ h => h.1
      | exact fun y => (h.2 y).1
      | exact fun y => (h.3 y).1
      | exact h.2
  refine hasAffineDiagonal_of_isAffineMorphism_ends hp
    (isAffineMorphism_iff_forall_underObjects.2 fun z => ?_)
  let R : CommAlgCat.{u} k := pointRing (animatedAlgebras.piZero k) D.hom z
  let y := (Limits.pullback.snd p p).app _ z
  -- near each prime the second point lies in the slice of a member after an étale covering
  have hsec : ∀ P₀ : PrimeSpectrum R, ∃ r : R, r ∉ P₀.asIdeal ∧
      ∀ (z' : D.left _⦋0⦌) (e : SSet.Edge z z'),
        IsLocalisationAt (animatedAlgebras.piZero k) (e.map D.hom) r →
          ∃ v : (underObjects (VerticalPath.ends p) z') _⦋0⦌, IsStronglyInitial v := by
    intro P₀
    obtain ⟨i, x, f, f', hf, -, hP₀⟩ := exists_smooth_edges_of_isSmoothAtlas hu y P₀
    obtain ⟨r, hr, hrl⟩ := animatedAlgebras.exists_etale_covering_section hT (f.map p) hf P₀ hP₀
    refine ⟨r, hr, fun z' e he => ?_⟩
    obtain ⟨B, d, c, g, hd, ⟨s⟩, ⟨t⟩⟩ := hrl (e.map D.hom) he
    obtain ⟨z'', d', -, hd'⟩ := SSet.leftFibrations.exists_edge_lift (q := D.hom) hD.1 z' d
    -- the lift of the composite from `y` lies under the member
    obtain ⟨g', hg₁, hg⟩ := hp.exists_lift_edge y g.edge g.src_eq
    have hv : Y.points.δ 0 g' ∈ P :=
      mem_of_cover (W := Over.mk p) hp hP f (SSet.Edge.mk g' hg₁ rfl) s.simplex s.d₂
        (s.d₁.trans hg.symm) (hP _ _ f' (hmem i))
    have hd'' : p.app _ (d'.map (Limits.pullback.snd p p)).edge = d.edge := hd'
    obtain ⟨τ, hτ₂, hτ₁, hτ⟩ := hp.exists_triangle (e.map (Limits.pullback.snd p p)).edge g' t.simplex
      ((e.map (Limits.pullback.snd p p)).src_eq.trans hg₁.symm) t.d₂ (t.d₁.trans hg.symm)
    have hwv : p.app _ (Y.points.δ 0 τ) = d.edge := by
      rw [δ_naturality_apply, hτ, t.d₀]
    let E : SSet.Edge ((Limits.pullback.snd p p).app _ z') (Y.points.δ 0 g') :=
      SSet.Edge.mk (Y.points.δ 0 τ)
        ((δ_comp_δ_apply (i := (0 : Fin 2)) (j := 1) (by decide) τ).symm.trans
          ((congrArg (Y.points.δ 0) hτ₂).trans (e.map (Limits.pullback.snd p p)).tgt_eq))
        ((δ_comp_δ_apply (i := (0 : Fin 2)) (j := 0) le_rfl τ).symm.trans
          (congrArg (Y.points.δ 0) hτ₁))
    have hz'' : (Limits.pullback.snd p p).app _ z'' ∈ P :=
      mem_of_cover (W := Over.mk p) hp hP E (d'.map (Limits.pullback.snd p p))
        ((animatedAlgebras k : SSet.{u + 1}).σ 1 d.edge)
        ((SSet.δ_comp_σ_succ'_apply (i := (1 : Fin 2)) (by rfl) d.edge).trans hwv.symm)
        ((SSet.δ_comp_σ_self'_apply (i := (1 : Fin 2)) (by rfl) d.edge).trans hd''.symm) hv
    exact exists_isStronglyInitial_underObjects_of_covering hT hdesc hD (VerticalPath.ends p)
      hp.leftFibrations_ends (isDerivedStack_paths hY) d' (by rw [hd']; exact hd)
      (exists_isStronglyInitial_underObjects_ends (animatedAlgebras.hasPushouts k)
        (exists_isStronglyInitial_slices_animatedAlgebras hT) hp z'' hz'')
  choose r hr haff using hsec
  have hspan : (1 : R) ∈ Ideal.span (Set.range r) := by
    by_contra h
    obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal (Ideal.span (Set.range r))
      fun hI => h (by rw [hI]; exact Submodule.mem_top)
    exact hr ⟨m, hm.isPrime⟩ (hle (Ideal.subset_span ⟨⟨m, hm.isPrime⟩, rfl⟩))
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hspan
  let v := c.support.equivFin.symm
  refine exists_isStronglyInitial_underObjects_of_localisations hT hD (VerticalPath.ends p)
    hp.leftFibrations_ends (isDerivedStack_paths hY) z (fun j => r (v j)) (fun j => c (v j)) ?_
    fun j => ?_
  · refine Eq.trans ?_ hc
    rw [Finsupp.sum, ← Finset.sum_coe_sort c.support]
    exact v.sum_comp fun P₀ : c.support => c P₀ * r P₀
  · obtain ⟨t, e₀, he₀⟩ := hasLocalisations_piZero hT (D.hom.app _ z) (r (v j))
    obtain ⟨z', e, he₁, he⟩ := SSet.leftFibrations.exists_edge_lift (q := D.hom) hD.1 z e₀
    subst he₁
    have hl : IsLocalisationAt (animatedAlgebras.piZero k) (e.map D.hom) (r (v j)) := by
      rwa [show e.map D.hom = e₀ from SSet.Edge.ext he]
    exact ⟨z', e, hl, haff _ z' e hl⟩

/-- **A derived stack with a small smooth atlas by affines is an Artin stack**: that the diagonal
is affine need not be asked. -/
theorem isArtinStack_of_isSmoothAtlas (hY : IsDerivedStack Y.obj) {ι : Type (u + 1)} [Small.{u} ι]
    {u : ι → Y.points _⦋0⦌} (hu : IsSmoothAtlas Y u) : IsArtinStack Y :=
  ⟨hY, hasAffineDiagonal_of_isSmoothAtlas hY hu, ι, inferInstance, u, hu⟩

end Prestack

end DerivedGeometry

end
