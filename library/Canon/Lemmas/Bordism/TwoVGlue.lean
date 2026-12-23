/-
Vertical gluings of oriented bordisms between bordisms exist.
-/
import Canon.Bordism.TwoGluing
import Canon.Lemmas.Bordism.TwoCylinderUnit
import Canon.Lemmas.Bordism.TwoForget
import Canon.Lemmas.Bordism.Unoriented.TwoVGlue
import Canon.Lemmas.Manifold.Orientation.CollarSupport
import Canon.Lemmas.Manifold.Orientation.Neg
import Canon.Lemmas.Manifold.Orientation.SeamGluing
import Canon.Lemmas.Bordism.FaceCollar

/-!
# Vertical gluings of oriented bordisms between bordisms exist

Any two oriented bordisms between bordisms `W₁ : TwoBordism S T` and `W₂ : TwoBordism T U` have a
vertical gluing.  Its manifold and its collars are those of the vertical gluing of the underlying
bordisms (`Unoriented.BordismB.TwoBordism.exists_isVGluing`), for a pair of maps of the segment
which identify two stacked segments with one.  Its orientation is the only one for which the
inclusions of `W₁` and `W₂` preserve orientation away from `T`
(`Manifold.Orientation.existsUnique_of_seamGluing`); the collars of the source and of the target
then preserve and reverse the product orientations because they do so along the source and the
target faces (`Manifold.Orientation.preserves_of_preservesAt_zero`).

## Main results

* `BordismB.TwoBordism.exists_isVerticalGluing_isVGluing`: the gluing exists, over a vertical
  gluing of the underlying bordisms for any identification of two stacked segments with one.
* `BordismB.TwoBordism.exists_isVerticalGluing`: the gluing exists.
* `BordismB.TwoBordism.Class.exists_isVComp`: any two classes which share a face have a vertical
  composite.
-/

open scoped Manifold ContDiff
open Set Function

noncomputable section

namespace BordismB

namespace TwoBordism

variable {m : ℕ} {M N : ClosedOrientedManifold m} {S T U : BordismB M N}

/-- **Vertical gluings of oriented bordisms exist, for any identification of the segments.**  Any
two oriented bordisms between bordisms which share a face, the target of the first and the
source of the second, have a vertical gluing, over a vertical gluing of the underlying bordisms
whose sides are glued by any pair of maps `k₁`, `k₂` of the segment which present the cylinders
over `M` and over `N` as gluings of two copies of themselves. -/
theorem exists_isVerticalGluing_isVGluing {k₁ k₂ : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1}
    (hM : Unoriented.BordismB.IsGluing (Unoriented.BordismB.cylinder M.forget)
      (Unoriented.BordismB.cylinder M.forget) (Unoriented.BordismB.cylinder M.forget)
      (Unoriented.BordismB.cylinderMap M.forget k₁) (Unoriented.BordismB.cylinderMap M.forget k₂))
    (hN : Unoriented.BordismB.IsGluing (Unoriented.BordismB.cylinder N.forget)
      (Unoriented.BordismB.cylinder N.forget) (Unoriented.BordismB.cylinder N.forget)
      (Unoriented.BordismB.cylinderMap N.forget k₁) (Unoriented.BordismB.cylinderMap N.forget k₂))
    (W₁ : TwoBordism S T) (W₂ : TwoBordism T U) :
    ∃ (X : TwoBordism S U) (j₁ : W₁.carrier → X.carrier) (j₂ : W₂.carrier → X.carrier),
      IsVerticalGluing W₁ W₂ X j₁ j₂ ∧
        Unoriented.BordismB.TwoBordism.IsVGluing k₁ k₂ W₁.forget W₂.forget X.forget j₁ j₂ := by
  -- the gluing of the underlying bordisms
  obtain ⟨X₀, j₁, j₂, hV⟩ : ∃ (X₀ : Unoriented.BordismB.TwoBordism S.forget U.forget)
      (j₁ : W₁.carrier → X₀.carrier) (j₂ : W₂.carrier → X₀.carrier),
      Unoriented.BordismB.TwoBordism.IsVGluing k₁ k₂ W₁.forget W₂.forget X₀ j₁ j₂ :=
    Unoriented.BordismB.TwoBordism.exists_isVGluing hM hN W₁.forget W₂.forget
  obtain ⟨hc, hi, ⟨hcov, hmeet⟩, hl₁, hl₂, hbi, hsrc, htgt, -, -, ε, hε, hM₁, hM₂, hN₁, hN₂⟩ :=
    id hV
  replace hl₁ : ∀ a : W₁.carrier, a ∉ W₁.targetCollar '' {p | p.1.1 0 = 0} →
      IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ∞ j₁ a := hl₁
  replace hl₂ : ∀ b : W₂.carrier, b ∉ W₂.sourceCollar '' {p | p.1.1 0 = 0} →
      IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ∞ j₂ b := hl₂
  -- its orientation
  obtain ⟨o, ⟨ho₁, ho₂⟩, -⟩ := Manifold.Orientation.existsUnique_of_seamGluing
    (A := W₁.carrier) (B := W₂.carrier) (N := T.carrier) (X := X₀.carrier)
    W₁.orientation W₂.orientation T.orientation W₁.isLocalDiffeomorph_targetCollar
    W₁.injective_targetCollar W₁.reverses_targetCollar W₂.isLocalDiffeomorph_sourceCollar
    W₂.injective_sourceCollar W₂.preserves_sourceCollar hi.1 hi.2 hcov hmeet hl₁ hl₂ hbi
  -- the collars of the source and of the target
  have hsrco : (BordismB.halfLine.prod S.orientation).Preserves o X₀.sourceCollar := by
    obtain ⟨δ, hδ, hs⟩ := hsrc
    refine Manifold.Orientation.preserves_of_preservesAt_zero (n := ∞) (by simp)
      X₀.isLocalDiffeomorph_sourceCollar fun s => ?_
    have hoff : W₁.sourceCollar (Manifold.halfLineMk 0, s) ∉
        W₁.targetCollar '' {p | p.1.1 0 = 0} := fun ⟨q, _, hq⟩ =>
      Set.disjoint_left.1 W₁.disjoint_range_sourceCollar_targetCollar ⟨_, rfl⟩ ⟨q, hq⟩
    have hcomp : (BordismB.halfLine.prod S.orientation).PreservesAt o (j₁ ∘ W₁.sourceCollar)
        (Manifold.halfLineMk 0, s) :=
      Manifold.Orientation.PreservesAt.comp (ho₁ _ hoff) (W₁.preserves_sourceCollar _)
        ((hl₁ _ hoff).mdifferentiableAt (by simp))
        ((W₁.isLocalDiffeomorph_sourceCollar _).mdifferentiableAt (by simp))
    refine hcomp.congr_of_eventuallyEq ?_
    have hopen : IsOpen {p : EuclideanHalfSpace 1 × S.carrier |
        Manifold.halfLineCoord p.1 < δ} :=
      isOpen_lt (Manifold.continuous_halfLineCoord.comp continuous_fst) continuous_const
    have hmem : Manifold.halfLineCoord (Manifold.halfLineMk 0) < δ := by
      rw [Manifold.halfLineCoord_mk_of_nonneg le_rfl]
      exact hδ
    filter_upwards [hopen.mem_nhds (show ((Manifold.halfLineMk 0, s) :
      EuclideanHalfSpace 1 × S.carrier) ∈ _ from hmem)] with p hp
    exact hs p hp
  have htgto : (BordismB.halfLine.prod U.orientation).Reverses o X₀.targetCollar := by
    obtain ⟨δ, hδ, hs⟩ := htgt
    refine Manifold.Orientation.neg_preserves_iff.1
      (Manifold.Orientation.preserves_of_preservesAt_zero (n := ∞) (by simp)
        X₀.isLocalDiffeomorph_targetCollar fun s => ?_)
    have hoff : W₂.targetCollar (Manifold.halfLineMk 0, s) ∉
        W₂.sourceCollar '' {p | p.1.1 0 = 0} := fun ⟨q, _, hq⟩ =>
      Set.disjoint_left.1 W₂.disjoint_range_sourceCollar_targetCollar ⟨q, hq⟩ ⟨_, rfl⟩
    have hcomp : (-(BordismB.halfLine.prod U.orientation)).PreservesAt o (j₂ ∘ W₂.targetCollar)
        (Manifold.halfLineMk 0, s) :=
      Manifold.Orientation.PreservesAt.comp (ho₂ _ hoff)
        (Manifold.Orientation.neg_preserves_iff.2 W₂.reverses_targetCollar _)
        ((hl₂ _ hoff).mdifferentiableAt (by simp))
        ((W₂.isLocalDiffeomorph_targetCollar _).mdifferentiableAt (by simp))
    refine hcomp.congr_of_eventuallyEq ?_
    have hopen : IsOpen {p : EuclideanHalfSpace 1 × U.carrier |
        Manifold.halfLineCoord p.1 < δ} :=
      isOpen_lt (Manifold.continuous_halfLineCoord.comp continuous_fst) continuous_const
    have hmem : Manifold.halfLineCoord (Manifold.halfLineMk 0) < δ := by
      rw [Manifold.halfLineCoord_mk_of_nonneg le_rfl]
      exact hδ
    filter_upwards [hopen.mem_nhds (show ((Manifold.halfLineMk 0, s) :
      EuclideanHalfSpace 1 × U.carrier) ∈ _ from hmem)] with p hp
    exact hs p hp
  refine ⟨{ carrier := X₀.carrier
            orientation := o
            sourceCollar := X₀.sourceCollar
            targetCollar := X₀.targetCollar
            inCollar := X₀.inCollar
            outCollar := X₀.outCollar
            isLocalDiffeomorph_sourceCollar := X₀.isLocalDiffeomorph_sourceCollar
            injective_sourceCollar := X₀.injective_sourceCollar
            preserves_sourceCollar := hsrco
            isLocalDiffeomorph_targetCollar := X₀.isLocalDiffeomorph_targetCollar
            injective_targetCollar := X₀.injective_targetCollar
            reverses_targetCollar := htgto
            isLocalDiffeomorph_inCollar := X₀.isLocalDiffeomorph_inCollar
            injective_inCollar := X₀.injective_inCollar
            isLocalDiffeomorph_outCollar := X₀.isLocalDiffeomorph_outCollar
            injective_outCollar := X₀.injective_outCollar
            disjoint_range_sourceCollar_targetCollar :=
              X₀.disjoint_range_sourceCollar_targetCollar
            disjoint_range_inCollar_outCollar := X₀.disjoint_range_inCollar_outCollar
            exists_sourceCollar_inCollar := X₀.exists_sourceCollar_inCollar
            exists_sourceCollar_outCollar := X₀.exists_sourceCollar_outCollar
            exists_targetCollar_inCollar := X₀.exists_targetCollar_inCollar
            exists_targetCollar_outCollar := X₀.exists_targetCollar_outCollar
            boundary_eq := X₀.boundary_eq }, j₁, j₂, ?_, hV⟩
  exact ⟨⟨hc, hi, ⟨hcov, hmeet⟩, fun a ha => ⟨hl₁ a ha, ho₁ a ha⟩,
      fun b hb => ⟨hl₂ b hb, ho₂ b hb⟩, hbi,
      isFaceCollar_targetCollar _, isFaceCollar_sourceCollar _⟩, hsrc, htgt, k₁, k₂, ε, hε,
    fun t u x ht => ⟨hM₁ (t, (cylinderDiffeomorph M).symm (u, x)) ht,
      hM₂ (t, (cylinderDiffeomorph M).symm (u, x)) ht⟩,
    fun t u y ht => ⟨hN₁ (t, (cylinderDiffeomorph N).symm (u, y)) ht,
      hN₂ (t, (cylinderDiffeomorph N).symm (u, y)) ht⟩⟩

/-- **Vertical gluings of oriented bordisms exist.**  Any two oriented bordisms between bordisms
which share a face, the target of the first and the source of the second, have a vertical
gluing. -/
theorem exists_isVerticalGluing (W₁ : TwoBordism S T) (W₂ : TwoBordism T U) :
    ∃ (X : TwoBordism S U) (j₁ : W₁.carrier → X.carrier) (j₂ : W₂.carrier → X.carrier),
      IsVerticalGluing W₁ W₂ X j₁ j₂ := by
  obtain ⟨i₁, i₂, k₁, k₂, -, hk⟩ := W₁.exists_isVerticalGluing_isVGluing_cylinder_right
  obtain ⟨X, j₁, j₂, h, -⟩ := exists_isVerticalGluing_isVGluing hk.2.2.2.2.2.2.2.2.1
    hk.2.2.2.2.2.2.2.2.2.1 W₁ W₂
  exact ⟨X, j₁, j₂, h⟩

/-- Any two classes of oriented bordisms between bordisms which share a face have a vertical
composite. -/
theorem Class.exists_isVComp (a : Class S T) (b : Class T U) : ∃ c : Class S U, a.IsVComp b c := by
  obtain ⟨W₁, rfl⟩ := a.exists_rep
  obtain ⟨W₂, rfl⟩ := b.exists_rep
  obtain ⟨X, j₁, j₂, h⟩ := exists_isVerticalGluing W₁ W₂
  exact ⟨Class.mk X, W₁, W₂, X, j₁, j₂, rfl, rfl, rfl, h⟩

end TwoBordism

end BordismB
