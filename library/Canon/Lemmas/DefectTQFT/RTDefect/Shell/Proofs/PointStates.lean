/-
The labels of points of theories with surface defects are the invariant states.
-/
import Canon.DefectTQFT.RTDefect.Data
import Canon.Lemmas.DefectTQFT.RTDefect.Shell.Proofs.InvariantSphere
import Canon.Lemmas.DefectTQFT.RTDefect.Shell.Proofs.SurfaceStates

/-!
# Labels of points and invariant states

The largest set of labels for points that a defect theory `Z` admits consists of the decorated
spheres `S` with the vectors of `Z(S)` that all shells fix.  The defect data of Reshetikhin–Turaev
theories have these labels, whichever surfaces are admitted.

## Main results

* `DefectTQFT.RTDefect.exists_drawing_and_bijOn_label`: the labels of points.
-/

open CategoryTheory DGGPR DefectTQFT.StratifiedComplex FurtherTheory TensorCat
open FurtherTheory.PointDefects (isShell_iff_exists_isRest)

universe v

namespace DefectTQFT.RTDefect

variable {k : Type v} [Field k] {ι : Type (v + 1)} {C : ι → Type (v + 1)}
  [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)]
  [∀ i, MonoidalCategory (C i)] [∀ i, BraidedCategory (C i)] {θ : ∀ i, 𝟭 (C i) ≅ 𝟭 (C i)}
  {P : ∀ i j, FoldedProduct k (θ i) (θ j)}
  {E : ∀ {n : ℕ} (f : Fin n → ι), RegionProduct k fun a => θ (f a)}

/-- The inclusion of the labels with the surfaces in `W` into all labels. -/
def labelAmong : ∀ (W : Option (Set (WallLabel P))) (i),
    (rtDefectData P E W).Label i → (rtDefectData P E).Label i
  | none, _, x => x
  | some _, _, x => x.1

variable [IsAlgClosed k]

/-- **The labels of points are the invariant states.**  Let `S` be a decorated sphere with admitted
surfaces.  It has a drawing with an equator in which walls with one label have like punctures.

Let `H` be what remains of the ball on `S` without its image under an embedding `f` into itself.  In
every such drawing `H` has a ribbonisation `V`, and the labels of points with the sphere `S` in this
drawing are in bijection with the vectors that the maps `Z(V)` for all `f` fix.  The vector of a
label is the value of the ball with the label as a coupon. -/
theorem exists_drawing_and_bijOn_label (W : Option (Set (WallLabel P)))
    (S : PointSphere (RTDefect.higherData P E))
    (hS : ∀ V ∈ W, ∀ s w, S.1.complex.label s = some ⟨2, w⟩ → w ∈ V) :
    (∃ (d : SphereDrawing P E) (left right : ℕ) (back : ∀ b, Fin (d.marks b).length → ℕ)
      (_ : IsEquator d left right back), HasLikeWalls d.around d.sphere d.strand ∧
        Nonempty (S.1.complex.Iso d.sphere)) ∧
    ∀ (d : SphereDrawing P E) (left right : ℕ) (back : ∀ b, Fin (d.marks b).length → ℕ)
      (h : IsEquator d left right back) (_ : HasLikeWalls d.around d.sphere d.strand)
      (e : S.1.complex.Iso d.sphere) (τ : d.sphere.Space ≃ₜ d.surface.surface.carrier)
      (_ : IsMarkedBy d τ) [LeftRigidCategory (regionProduct E d.regions).carrier] {D : k}
      (Z : RTTheory k (regionProduct E d.regions).twist D) (M : CGP.UnitBall.Model),
      (∀ (f : BallEmbedding S.1.complex) (H : DefectBordism S.1 S.1), f.IsRest H →
        ∃ V, IsSurfaceRibbonisation h τ e H.toHom V) ∧
      (∃ F, IsStandardPosition h τ F) ∧ ∀ F, IsStandardPosition h τ F →
        Set.BijOn (fun y : PointLabel h => fillingVector Z.map Z.unit (labelBall M y F))
          {y | ∃ x : (rtDefectData P E W).Label 0,
            (labelAmong W 0 x : InvariantState P E).1 = ⟨d, left, right, ⟨back, h⟩, y⟩ ∧
            ((rtDefectData P E W).adjacency 0 x 1).mapLabel (labelAmong W) =
              Class.mk (S.1.complex.mapLabel (higherLabelIn P E _))}
          {ψ | ∀ (f : BallEmbedding S.1.complex) (H : DefectBordism S.1 S.1), f.IsRest H →
            ∀ V, IsSurfaceRibbonisation h τ e H.toHom V → (Z.map V).hom ψ = ψ} := by
  refine ⟨(exists_drawing_and_map_eq_iff S).1, fun d left right back h like e τ hτ _ D Z M =>
    ⟨fun f H hf => exists_isSurfaceRibbonisation hτ Z.isModular.1.2 like e
      (isShell_iff_exists_isRest.2 ⟨f, H, hf, rfl⟩), exists_isStandardPosition h hτ,
      fun F hF => ⟨?_, ?_, fun ψ hψ => ?_⟩⟩⟩
  · rintro y ⟨x, hx, -⟩ f H hf
    obtain ⟨⟨x, like', hx'⟩, hxx⟩ : ∃ x' : InvariantState P E, x' = labelAmong W 0 x := ⟨_, rfl⟩
    rw [← hxx] at hx
    cases hx
    exact (forall_map_eq_iff_fillingVector Z M hτ like e).2 ⟨y, hx', F, hF, rfl⟩ _
      (isShell_iff_exists_isRest.2 ⟨f, H, hf, rfl⟩)
  · rintro ⟨y, _⟩ - ⟨z, _⟩ - hyz
    have h₁ := congrArg (surfaceIso Z M Z.isModular.1.2 F).hom.hom hyz
    rw [surfaceIso_labelBall, surfaceIso_labelBall] at h₁
    cases strandState_injective Z M h₁
    rfl
  · obtain ⟨y, hy, F', hF', rfl⟩ := (forall_map_eq_iff_fillingVector Z M hτ like e).1 fun H hH => by
      obtain ⟨f, H, hf, rfl⟩ := isShell_iff_exists_isRest.1 hH
      exact hψ f H hf
    refine ⟨y, ?_, ?_⟩
    · have he : Class.mk (d.sphere.mapLabel (higherLabelIn P E (InvariantState P E))) =
          Class.mk (S.1.complex.mapLabel (higherLabelIn P E _)) :=
        class_mk_eq_mk_iff.2 ⟨(e.mapLabel _).symm⟩
      let x : InvariantState P E := ⟨⟨d, left, right, ⟨back, h⟩, y⟩, like, hy⟩
      match W with
      | none => exact ⟨x, rfl, (congrArg Class.mk (mapLabel_mapLabel _ _ _)).trans he⟩
      | some V =>
        refine ⟨⟨x, fun s w hs => ?_⟩, rfl, ((rtDefectData P E).mapLabel_restrictedAdjacency
          (adjacency_mem_range_labelsWith P E V) 0 _ 1).trans he⟩
        obtain ⟨t, ht⟩ := e.symm.exists_label_eq hs
        exact hS V rfl t w ht
    · let f := surfaceIso Z M Z.isModular.1.2 F
      have h₁ : surfaceIso Z M Z.isModular.1.2 F' = f := by
        rw [surfaceIso, hF'.operator_eq Z hτ hF]
        rfl
      have h₂ := surfaceIso_labelBall Z M Z.isModular.1.2 y F'
      rw [h₁, ← surfaceIso_labelBall Z M Z.isModular.1.2 y F] at h₂
      exact (ModuleCat.mono_iff_injective f.hom).1 inferInstance h₂.symm

end DefectTQFT.RTDefect
