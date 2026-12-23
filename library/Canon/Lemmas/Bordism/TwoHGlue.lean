/-
Horizontal gluings of oriented bordisms between bordisms exist.
-/
import Canon.Bordism.TwoGluing
import Canon.Bordism.Unoriented.Forget
import Canon.Lemmas.Bordism.TwoForget
import Canon.Lemmas.Bordism.TwoOrientation
import Canon.Lemmas.Bordism.Unoriented.TwoHGlue
import Canon.Lemmas.Manifold.Orientation.CollarSupport
import Canon.Lemmas.Manifold.Orientation.Neg
import Canon.Lemmas.Manifold.Orientation.ProdMap
import Canon.Lemmas.Manifold.Orientation.SeamGluing
import Canon.Lemmas.Bordism.FaceCollar

/-!
# Horizontal gluings of oriented bordisms between bordisms exist

Let `S`, `T` be oriented bordisms from `M` to `N` and `S'`, `T'` oriented bordisms from `N` to
`P`, let `a₁`, `a₂` present a bordism `A` as a gluing of `S` and `S'`, and let `b₁`, `b₂` present
a bordism `B` as a gluing of `T` and `T'`.  Then any two oriented bordisms between bordisms
`W : TwoBordism S T` and `W' : TwoBordism S' T'` have a horizontal gluing, from `A` to `B`.

Its manifold and its collars are those of the horizontal gluing of the underlying bordisms
(`Unoriented.BordismB.TwoBordism.exists_isHGluing`).  Its orientation is the only one for which
the inclusions of `W` and `W'` preserve orientation away from the common side
(`Manifold.Orientation.existsUnique_of_seamGluing`): the collar of the side of `W` over `N`
preserves the product orientation and that of `W'` reverses it
(`BordismB.TwoBordism.preserves_outCollar`, `BordismB.TwoBordism.reverses_inCollar`).  The
collar of the source of the gluing preserves orientation, and that of its target reverses it,
because near the end they are the collars of `W` and `W'` followed by the inclusions, which
preserve orientation off the seam, and the seam is nowhere dense
(`BordismB.preserves_collar_of_isGluing`).

## Main results

* `BordismB.preserves_collar_of_isGluing`: a collar of a glued bordism preserves orientation if
  it does so on the two pieces.
* `BordismB.TwoBordism.exists_isHorizontalGluing`: the gluing exists.
* `BordismB.TwoBordism.Class.exists_isHComp`: any two classes have a horizontal composite, over
  given gluings of the sources and of the targets.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace BordismB

variable {m : ℕ} {M N P : ClosedOrientedManifold m}

/-- **A collar of a glued bordism preserves orientation if it does so on the two pieces.**  Let
`a₁`, `a₂` present the bordism `A` as a gluing of `S` and `S'`, and let `κ : [0, ∞) × A → X` be a
local diffeomorphism into an oriented manifold.  If `(t, p) ↦ κ (t, a₁ p)` preserves orientation
at the points `(0, p)` with `p` off the outgoing end of `S`, and `(t, p) ↦ κ (t, a₂ p)` at the
points `(0, p)` with `p` off the incoming end of `S'`, then `κ` preserves orientation. -/
theorem preserves_collar_of_isGluing {S : BordismB M N} {S' : BordismB N P} {A : BordismB M P}
    {a₁ : S.carrier → A.carrier} {a₂ : S'.carrier → A.carrier} (hA : IsGluing S S' A a₁ a₂)
    {X : Type} [TopologicalSpace X]
    [ChartedSpace (ModelProd (EuclideanHalfSpace 1) (EuclideanHalfSpace (m + 1))) X]
    [IsManifold ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ∞ X]
    {oX : Manifold.Orientation ((𝓡∂ 1).prod (𝓡∂ (m + 1))) X}
    (oL : Manifold.Orientation (𝓡∂ 1) (EuclideanHalfSpace 1))
    {κ : EuclideanHalfSpace 1 × A.carrier → X}
    (hκ : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ∞ κ)
    (h₁ : ∀ p : S.carrier, p ∉ S.outCollar '' {q | q.1.1 0 = 0} →
      (oL.prod S.orientation).PreservesAt oX
        (fun q : EuclideanHalfSpace 1 × S.carrier => κ (q.1, a₁ q.2)) (Manifold.halfLineMk 0, p))
    (h₂ : ∀ p : S'.carrier, p ∉ S'.inCollar '' {q | q.1.1 0 = 0} →
      (oL.prod S'.orientation).PreservesAt oX
        (fun q : EuclideanHalfSpace 1 × S'.carrier => κ (q.1, a₂ q.2))
        (Manifold.halfLineMk 0, p)) :
    (oL.prod A.orientation).Preserves oX κ := by
  have hκd : ∀ q, MDifferentiableAt ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ((𝓡∂ 1).prod (𝓡∂ (m + 1))) κ q :=
    fun q => (hκ q).mdifferentiableAt (by simp)
  -- the points of the first piece off the seam
  have off₁ : ∀ p : S.carrier, p ∉ S.outCollar '' {q | q.1.1 0 = 0} →
      (oL.prod A.orientation).PreservesAt oX κ (Manifold.halfLineMk 0, a₁ p) := by
    intro p hp
    have hmap : (oL.prod S.orientation).PreservesAt (oL.prod A.orientation)
        (Prod.map (id : EuclideanHalfSpace 1 → EuclideanHalfSpace 1) a₁)
        (Manifold.halfLineMk 0, p) :=
      Manifold.Orientation.PreservesAt.prodMap (oL.preservesAt_id _) (hA.preservesAt_left p hp)
        mdifferentiableAt_id ((hA.isLocalDiffeomorphAt_left p hp).mdifferentiableAt (by simp))
    exact Manifold.Orientation.PreservesAt.of_comp_right
      (j := Prod.map (id : EuclideanHalfSpace 1 → EuclideanHalfSpace 1) a₁)
      (w := (Manifold.halfLineMk 0, p)) hmap (h₁ p hp) (hκd _)
      (mdifferentiableAt_id.prodMap
        ((hA.isLocalDiffeomorphAt_left p hp).mdifferentiableAt (by simp)))
  -- the points of the second piece off the seam
  have off₂ : ∀ p : S'.carrier, p ∉ S'.inCollar '' {q | q.1.1 0 = 0} →
      (oL.prod A.orientation).PreservesAt oX κ (Manifold.halfLineMk 0, a₂ p) := by
    intro p hp
    have hmap : (oL.prod S'.orientation).PreservesAt (oL.prod A.orientation)
        (Prod.map (id : EuclideanHalfSpace 1 → EuclideanHalfSpace 1) a₂)
        (Manifold.halfLineMk 0, p) :=
      Manifold.Orientation.PreservesAt.prodMap (oL.preservesAt_id _) (hA.preservesAt_right p hp)
        mdifferentiableAt_id ((hA.isLocalDiffeomorphAt_right p hp).mdifferentiableAt (by simp))
    exact Manifold.Orientation.PreservesAt.of_comp_right
      (j := Prod.map (id : EuclideanHalfSpace 1 → EuclideanHalfSpace 1) a₂)
      (w := (Manifold.halfLineMk 0, p)) hmap (h₂ p hp) (hκd _)
      (mdifferentiableAt_id.prodMap
        ((hA.isLocalDiffeomorphAt_right p hp).mdifferentiableAt (by simp)))
  -- the points of the seam are limits of points of the first piece
  have seam : ∀ y : N.carrier, (oL.prod A.orientation).PreservesAt oX κ
      (Manifold.halfLineMk 0, a₁ (S.outCollar (Manifold.halfLineMk 0, y))) := by
    intro y
    refine Manifold.Orientation.preservesAt_of_mem_closure_of_isLocalDiffeomorphAt (n := ∞)
      (by simp) (hκ _) ?_
    have hγ : Continuous fun s : ℝ => ((Manifold.halfLineMk 0,
        a₁ (S.outCollar (Manifold.halfLineMk s, y))) : EuclideanHalfSpace 1 × A.carrier) :=
      continuous_const.prodMk (hA.continuous_left.comp
        (S.isLocalDiffeomorph_outCollar.contMDiff.continuous.comp
          (Manifold.continuous_halfLineMk.prodMk continuous_const)))
    have hev : ∀ᶠ s : ℝ in 𝓝[>] 0, ((Manifold.halfLineMk 0,
        a₁ (S.outCollar (Manifold.halfLineMk s, y))) : EuclideanHalfSpace 1 × A.carrier) ∈
          {q | (oL.prod A.orientation).PreservesAt oX κ q} := by
      filter_upwards [self_mem_nhdsWithin] with s hs0
      refine off₁ _ ?_
      rintro ⟨q, hq, hqs⟩
      have hq' : q.1.1 0 = 0 := hq
      rw [S.injective_outCollar hqs] at hq'
      have hs' : (Manifold.halfLineMk s).1 0 = s := by
        rw [Unoriented.BordismB.TwoBordism.halfLineMk_coord_eq, max_eq_left (le_of_lt hs0)]
      exact (ne_of_gt hs0) (hs'.symm.trans hq')
    exact mem_closure_of_frequently_of_tendsto hev.frequently
      ((hγ.tendsto 0).mono_left nhdsWithin_le_nhds)
  refine Manifold.Orientation.preserves_of_preservesAt_zero (n := ∞) (by simp) hκ fun a => ?_
  have ha : a ∈ range a₁ ∪ range a₂ := hA.range_union ▸ mem_univ a
  rcases ha with ⟨p, rfl⟩ | ⟨p, rfl⟩
  · by_cases hp : p ∈ S.outCollar '' {q | q.1.1 0 = 0}
    · obtain ⟨y, rfl⟩ := (Manifold.mem_image_halfLine_zero_iff S.outCollar p).1 hp
      exact seam y
    · exact off₁ p hp
  · by_cases hp : p ∈ S'.inCollar '' {q | q.1.1 0 = 0}
    · obtain ⟨y, rfl⟩ := (Manifold.mem_image_halfLine_zero_iff S'.inCollar p).1 hp
      rw [← (hA.eq_iff _ _).2 ⟨y, rfl, rfl⟩]
      exact seam y
    · exact off₂ p hp

namespace TwoBordism

variable {S T : BordismB M N} {S' T' : BordismB N P} {A B : BordismB M P}
  {a₁ : S.carrier → A.carrier} {a₂ : S'.carrier → A.carrier}
  {b₁ : T.carrier → B.carrier} {b₂ : T'.carrier → B.carrier}

/-- **Horizontal gluings of oriented bordisms exist.**  Any two oriented bordisms between
bordisms with a common side have a horizontal gluing, for any presentations `a₁`, `a₂` of a
bordism `A` as a gluing of their sources and `b₁`, `b₂` of a bordism `B` as a gluing of their
targets. -/
theorem exists_isHorizontalGluing (hA : IsGluing S S' A a₁ a₂) (hB : IsGluing T T' B b₁ b₂)
    (W : TwoBordism S T) (W' : TwoBordism S' T') :
    ∃ (X : TwoBordism A B) (j : W.carrier → X.carrier) (j' : W'.carrier → X.carrier),
      IsHorizontalGluing W W' X a₁ a₂ b₁ b₂ j j' := by
  -- the gluing of the underlying bordisms
  obtain ⟨X₀, j, j', hH⟩ : ∃ (X₀ : Unoriented.BordismB.TwoBordism A.forget B.forget)
      (j : W.carrier → X₀.carrier) (j' : W'.carrier → X₀.carrier),
      Unoriented.BordismB.TwoBordism.IsHGluing W.forget W'.forget X₀ a₁ a₂ b₁ b₂ j j' :=
    Unoriented.BordismB.TwoBordism.exists_isHGluing hA.forget hB.forget W.forget W'.forget
  obtain ⟨-, hc, hi, ⟨hcov, hmeet⟩, hl, hl', hbi, ⟨ε, hε, hs₁, hs₂, ht₁, ht₂⟩, hin, hout⟩ :=
    id hH
  replace hmeet : ∀ w w', j w = j' w' ↔ ∃ c : (BordismB.cylinder N).carrier,
      w = W.outCollar (Manifold.halfLineMk 0, c) ∧
        w' = W'.inCollar (Manifold.halfLineMk 0, c) := hmeet
  replace hl : ∀ w : W.carrier, w ∉ W.outCollar '' {p | p.1.1 0 = 0} →
      IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ∞ j w := hl
  replace hl' : ∀ w : W'.carrier, w ∉ W'.inCollar '' {p | p.1.1 0 = 0} →
      IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ∞ j' w := hl'
  replace hbi : ∀ c : (BordismB.cylinder N).carrier,
      IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡∂ (m + 1))) ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ∞
        (fun p : ℝ × (BordismB.cylinder N).carrier =>
          if p.1 ≤ 0 then j (W.outCollar (Manifold.halfLineMk (-p.1), p.2))
          else j' (W'.inCollar (Manifold.halfLineMk p.1, p.2))) (0, c) := hbi
  replace hs₁ : ∀ p : EuclideanHalfSpace 1 × S.carrier, p.1.1 0 < ε →
      j (W.sourceCollar p) = X₀.sourceCollar (p.1, a₁ p.2) := hs₁
  replace hs₂ : ∀ p : EuclideanHalfSpace 1 × S'.carrier, p.1.1 0 < ε →
      j' (W'.sourceCollar p) = X₀.sourceCollar (p.1, a₂ p.2) := hs₂
  replace ht₁ : ∀ p : EuclideanHalfSpace 1 × T.carrier, p.1.1 0 < ε →
      j (W.targetCollar p) = X₀.targetCollar (p.1, b₁ p.2) := ht₁
  replace ht₂ : ∀ p : EuclideanHalfSpace 1 × T'.carrier, p.1.1 0 < ε →
      j' (W'.targetCollar p) = X₀.targetCollar (p.1, b₂ p.2) := ht₂
  -- its orientation
  have hco : (BordismB.halfLine.prod (-(BordismB.cylinder N).orientation)).Reverses W.orientation
      W.outCollar := by
    rw [Manifold.Orientation.prod_neg]
    exact Manifold.Orientation.neg_reverses_iff.2 W.preserves_outCollar
  have hci : (BordismB.halfLine.prod (-(BordismB.cylinder N).orientation)).Preserves W'.orientation
      W'.inCollar := by
    rw [Manifold.Orientation.prod_neg]
    exact Manifold.Orientation.neg_preserves_iff.2 W'.reverses_inCollar
  obtain ⟨o, ⟨ho, ho'⟩, -⟩ := Manifold.Orientation.existsUnique_of_seamGluing
    (A := W.carrier) (B := W'.carrier) (N := (BordismB.cylinder N).carrier) (X := X₀.carrier)
    W.orientation W'.orientation (-(BordismB.cylinder N).orientation) W.isLocalDiffeomorph_outCollar
    W.injective_outCollar hco W'.isLocalDiffeomorph_inCollar W'.injective_inCollar hci
    hi.1 hi.2 hcov hmeet hl hl' hbi
  -- the faces of the two pieces
  obtain ⟨δ₁, hδ₁, hF₁⟩ := W.forget.exists_of_sourceCollar_eq_outCollar_zero
  obtain ⟨δ₂, hδ₂, hF₂⟩ := W'.forget.exists_of_sourceCollar_eq_inCollar_zero
  obtain ⟨δ₃, hδ₃, hF₃⟩ := W.forget.exists_of_targetCollar_eq_outCollar_zero
  obtain ⟨δ₄, hδ₄, hF₄⟩ := W'.forget.exists_of_targetCollar_eq_inCollar_zero
  have hz : ∀ {δ : ℝ}, 0 < δ → (Manifold.halfLineMk 0).1 0 < δ := fun {δ} hδ => by
    rw [Unoriented.BordismB.TwoBordism.halfLineMk_coord_eq, max_self]
    exact hδ
  have hnear : ∀ {Y : Type} [TopologicalSpace Y] (y : Y),
      ∀ᶠ q : EuclideanHalfSpace 1 × Y in 𝓝 (Manifold.halfLineMk 0, y), q.1.1 0 < ε := by
    intro Y _ y
    have hopen : IsOpen {q : EuclideanHalfSpace 1 × Y | Manifold.halfLineCoord q.1 < ε} :=
      isOpen_lt (Manifold.continuous_halfLineCoord.comp continuous_fst) continuous_const
    exact hopen.mem_nhds (show ((Manifold.halfLineMk 0, y) : EuclideanHalfSpace 1 × Y) ∈ _ from
      hz hε)
  -- the collar of the source
  have hsrco : (BordismB.halfLine.prod A.orientation).Preserves o X₀.sourceCollar := by
    refine preserves_collar_of_isGluing hA BordismB.halfLine X₀.isLocalDiffeomorph_sourceCollar
      (fun p hp => ?_) (fun p hp => ?_)
    · have hoff : W.sourceCollar (Manifold.halfLineMk 0, p) ∉
          W.outCollar '' {q | q.1.1 0 = 0} := by
        intro hmem
        obtain ⟨c, hc⟩ := (Manifold.mem_image_halfLine_zero_iff W.outCollar _).1 hmem
        obtain ⟨y, rfl, -⟩ := hF₁ _ p c (hz hδ₁) hc
        exact hp ((Manifold.mem_image_halfLine_zero_iff S.outCollar _).2 ⟨y, rfl⟩)
      have hcomp : (BordismB.halfLine.prod S.orientation).PreservesAt o (j ∘ W.sourceCollar)
          (Manifold.halfLineMk 0, p) :=
        Manifold.Orientation.PreservesAt.comp (ho _ hoff) (W.preserves_sourceCollar _)
          ((hl _ hoff).mdifferentiableAt (by simp))
          ((W.isLocalDiffeomorph_sourceCollar _).mdifferentiableAt (by simp))
      refine hcomp.congr_of_eventuallyEq ?_
      filter_upwards [hnear p] with q hq
      exact hs₁ q hq
    · have hoff : W'.sourceCollar (Manifold.halfLineMk 0, p) ∉
          W'.inCollar '' {q | q.1.1 0 = 0} := by
        intro hmem
        obtain ⟨c, hc⟩ := (Manifold.mem_image_halfLine_zero_iff W'.inCollar _).1 hmem
        obtain ⟨y, rfl, -⟩ := hF₂ _ p c (hz hδ₂) hc
        exact hp ((Manifold.mem_image_halfLine_zero_iff S'.inCollar _).2 ⟨y, rfl⟩)
      have hcomp : (BordismB.halfLine.prod S'.orientation).PreservesAt o (j' ∘ W'.sourceCollar)
          (Manifold.halfLineMk 0, p) :=
        Manifold.Orientation.PreservesAt.comp (ho' _ hoff) (W'.preserves_sourceCollar _)
          ((hl' _ hoff).mdifferentiableAt (by simp))
          ((W'.isLocalDiffeomorph_sourceCollar _).mdifferentiableAt (by simp))
      refine hcomp.congr_of_eventuallyEq ?_
      filter_upwards [hnear p] with q hq
      exact hs₂ q hq
  -- the collar of the target
  have htgto : (BordismB.halfLine.prod B.orientation).Reverses o X₀.targetCollar := by
    refine Manifold.Orientation.neg_preserves_iff.1 ?_
    rw [← Manifold.Orientation.neg_prod]
    refine preserves_collar_of_isGluing hB (-BordismB.halfLine)
      X₀.isLocalDiffeomorph_targetCollar (fun p hp => ?_) (fun p hp => ?_)
    · have hoff : W.targetCollar (Manifold.halfLineMk 0, p) ∉
          W.outCollar '' {q | q.1.1 0 = 0} := by
        intro hmem
        obtain ⟨c, hc⟩ := (Manifold.mem_image_halfLine_zero_iff W.outCollar _).1 hmem
        obtain ⟨y, rfl, -⟩ := hF₃ _ p c (hz hδ₃) hc
        exact hp ((Manifold.mem_image_halfLine_zero_iff T.outCollar _).2 ⟨y, rfl⟩)
      have hcol : ((-BordismB.halfLine).prod T.orientation).PreservesAt W.orientation
          W.targetCollar (Manifold.halfLineMk 0, p) := by
        rw [Manifold.Orientation.neg_prod]
        exact Manifold.Orientation.neg_preserves_iff.2 W.reverses_targetCollar _
      have hcomp : ((-BordismB.halfLine).prod T.orientation).PreservesAt o
          (j ∘ W.targetCollar) (Manifold.halfLineMk 0, p) :=
        Manifold.Orientation.PreservesAt.comp (ho _ hoff) hcol
          ((hl _ hoff).mdifferentiableAt (by simp))
          ((W.isLocalDiffeomorph_targetCollar _).mdifferentiableAt (by simp))
      refine hcomp.congr_of_eventuallyEq ?_
      filter_upwards [hnear p] with q hq
      exact ht₁ q hq
    · have hoff : W'.targetCollar (Manifold.halfLineMk 0, p) ∉
          W'.inCollar '' {q | q.1.1 0 = 0} := by
        intro hmem
        obtain ⟨c, hc⟩ := (Manifold.mem_image_halfLine_zero_iff W'.inCollar _).1 hmem
        obtain ⟨y, rfl, -⟩ := hF₄ _ p c (hz hδ₄) hc
        exact hp ((Manifold.mem_image_halfLine_zero_iff T'.inCollar _).2 ⟨y, rfl⟩)
      have hcol : ((-BordismB.halfLine).prod T'.orientation).PreservesAt W'.orientation
          W'.targetCollar (Manifold.halfLineMk 0, p) := by
        rw [Manifold.Orientation.neg_prod]
        exact Manifold.Orientation.neg_preserves_iff.2 W'.reverses_targetCollar _
      have hcomp : ((-BordismB.halfLine).prod T'.orientation).PreservesAt o
          (j' ∘ W'.targetCollar) (Manifold.halfLineMk 0, p) :=
        Manifold.Orientation.PreservesAt.comp (ho' _ hoff) hcol
          ((hl' _ hoff).mdifferentiableAt (by simp))
          ((W'.isLocalDiffeomorph_targetCollar _).mdifferentiableAt (by simp))
      refine hcomp.congr_of_eventuallyEq ?_
      filter_upwards [hnear p] with q hq
      exact ht₂ q hq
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
            boundary_eq := X₀.boundary_eq }, j, j', ?_⟩
  exact ⟨hA, hB, ⟨hc, hi, ⟨hcov, hmeet⟩, fun a ha => ⟨hl a ha, ho a ha⟩,
      fun b hb => ⟨hl' b hb, ho' b hb⟩, hbi,
      isFaceCollar_outCollar _, isFaceCollar_inCollar _⟩, hin, hout,
    ⟨ε, hε, fun t ht => ⟨fun p => hs₁ (t, p) ht, fun p => hs₂ (t, p) ht⟩⟩,
    ⟨ε, hε, fun t ht => ⟨fun p => ht₁ (t, p) ht, fun p => ht₂ (t, p) ht⟩⟩⟩

/-- Any two classes of oriented bordisms between bordisms with a common side have a horizontal
composite, over any presentations of a bordism `A` as a gluing of their sources and of a bordism
`B` as a gluing of their targets. -/
theorem Class.exists_isHComp (hA : IsGluing S S' A a₁ a₂) (hB : IsGluing T T' B b₁ b₂)
    (a : Class S T) (b : Class S' T') : ∃ c : Class A B, Class.IsHComp a₁ a₂ b₁ b₂ a b c := by
  obtain ⟨W, rfl⟩ := a.exists_rep
  obtain ⟨W', rfl⟩ := b.exists_rep
  obtain ⟨X, j, j', h⟩ := exists_isHorizontalGluing hA hB W W'
  exact ⟨Class.mk X, W, W', X, j, j', rfl, rfl, rfl, h⟩

end TwoBordism

end BordismB
