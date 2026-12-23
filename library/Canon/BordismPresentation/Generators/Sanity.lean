/-
Tests of the standard values of the generators.
-/
import Canon.BordismPresentation.Generators
import Canon.Bordism.CircleCells.Sanity
import Canon.Lemmas.BordismPresentation.EmptyModel
import Canon.Lemmas.BordismPresentation.Generators.Ball
import Canon.Lemmas.BordismPresentation.Generators.ClosedHandle
import Canon.Lemmas.BordismPresentation.Generators.JumpFold
import Canon.Lemmas.BordismPresentation.Generators.OnePiece
import Canon.Lemmas.BordismPresentation.Generation.Handle.Standard.Genus
import Canon.Lemmas.BordismPresentation.Generation.Handle.Standard.Zero
import Canon.Lemmas.BordismPresentation.Generators.SmallSurfaces
import Canon.Lemmas.BordismPresentation.Generators.TwistedBalance
import Canon.Lemmas.BordismPresentation.Generators.TwistedTriangle
import Canon.Lemmas.BordismPresentation.Generators.TwoSpheres
import Canon.Lemmas.BordismPresentation.Model.CircleInputExists
import Canon.Lemmas.BordismPresentation.Model.FaceMaps
import Canon.Lemmas.BordismPresentation.Model.Pentagon
import Canon.Lemmas.BordismPresentation.Model.SecondHexagonInput
import Canon.Lemmas.BordismPresentation.Model.Standard
import Canon.Lemmas.BordismPresentation.Model.TimeReverse
import Canon.Lemmas.BordismPresentation.Model.Triangle
import Canon.Lemmas.BordismPresentation.Presentation.ModelOfData
import Canon.Lemmas.Bordism.Reverse
import Canon.Lemmas.Manifold.InteriorInfinite
import Canon.Lemmas.Manifold.Orientation.Diffeomorph
import Canon.Lemmas.Manifold.Orientation.Neg
import Canon.Lemmas.Manifold.Orientation.Sum

/-!
# Tests of the standard values of the generators

Reading backwards is realised by `BordismB.reverse`, is symmetric, asks for the orientation to be
reversed and for the ends to correspond; a fold is continuous, injective inside and covers the
bordism; every surface with an end has a folded product, in both directions of time, which is
unique up to homeomorphism; standard values have the circle, a pair of pants, a disc, their
reverses and cells of the circle, with a clockwise braiding and a twist which is neither the
identity nor replaceable by its inverse; standard values exist, and with the inverse twist they
are no longer standard; their eight handle values are in one piece and each is fixed, the daggers
may be the time reversals, the four handles share one identification, the values of `ν`, `ν†`
are balls and, for built values, `ν` and `ε†` are handle cells; each of the associator, the
unitors and the braiding has a place of its own.
-/

namespace BordismPresentation.GeneratorsSanity

open CategoryTheory BordismB GeneratorsWitnesses
open Manifold (halfLineMk)

open scoped Manifold ContDiff

noncomputable section

variable {X Y : ClosedOrientedManifold 1}

/-! ### Reading backwards -/

/-- The reverse of a bordism is that bordism read backwards, by the identity of points. -/
theorem isReversal_reverse (P : BordismB X Y) :
    IsReversal P P.reverse (Diffeomorph.refl (𝓡∂ (1 + 1)) P.carrier ∞) := by
  refine ⟨fun x => ?_, ⟨1, one_pos, fun _ _ => rfl⟩, ⟨1, one_pos, fun _ _ => rfl⟩⟩
  exact (Manifold.Orientation.neg_reverses_iff.2
    (Manifold.Orientation.preserves_diffeomorph_refl P.orientation)) x

/-- Reading backwards is symmetric. -/
theorem IsReversal.symm {P : BordismB X Y} {Q : BordismB Y X}
    {R : Q.carrier ≃ₘ^∞⟮𝓡∂ (1 + 1), 𝓡∂ (1 + 1)⟯ P.carrier} (h : IsReversal P Q R) :
    IsReversal Q P R.symm := by
  obtain ⟨ho, ⟨ε, hε, hin⟩, δ, hδ, hout⟩ := h
  refine ⟨?_, ⟨δ, hδ, fun p hp => ?_⟩, ⟨ε, hε, fun p hp => ?_⟩⟩
  · exact Manifold.Orientation.neg_preserves_iff.1
      (Manifold.Orientation.Preserves.diffeomorph_symm ho)
  · rw [← hout p hp, R.symm_apply_apply]
  · rw [← hin p hp, R.symm_apply_apply]

/-- A nonempty surface is not itself read backwards: the orientation is to be reversed. -/
theorem not_isReversal_sphere :
    ¬ IsReversal closedSphere closedSphere
      (Diffeomorph.refl (𝓡∂ (1 + 1)) closedSphere.carrier ∞) := by
  rintro ⟨ho, -, -⟩
  obtain ⟨x⟩ := (inferInstance : Nonempty closedSphere.carrier)
  exact ((Manifold.Orientation.preserves_diffeomorph_refl closedSphere.orientation) x).not_neg
    (ho x)

/-- The ends are to correspond: two discs exchanged are not the two discs read backwards,
although the orientation is reversed. -/
theorem not_isReversal_swapDiscs : ¬ IsReversal twoDiscs twoDiscs.reverse swapDiscs := by
  rintro ⟨-, ⟨ε, hε, h⟩, -⟩
  have h0 := h (Manifold.halfLineMk 0, Sum.inl (1 : Circle)) (by
    simpa [Manifold.halfLineMk] using hε)
  exact Sum.inr_ne_inl h0

/-- The four handles of a surface and of the surface read backwards are those of the reverse. -/
theorem AreFoldedHandles.symm {P : BordismB X Y} {Q : BordismB Y X}
    {η : TwoBordism.Class (cylinder X) (glue P Q)} {ε : TwoBordism.Class (glue Q P) (cylinder Y)}
    {η' : TwoBordism.Class (glue P Q) (cylinder X)}
    {ε' : TwoBordism.Class (cylinder Y) (glue Q P)} (h : AreFoldedHandles P Q η ε η' ε') :
    AreFoldedHandles Q P ε' η' ε η := by
  obtain ⟨R, hR, h₁, h₂, h₃, h₄⟩ := h
  exact ⟨R.symm, IsReversal.symm hR, h₄, h₃, h₂, h₁⟩

/-- Some diffeomorphism reads `P` backwards as `Q` exactly when `Q` is equivalent to the reverse
of `P`. -/
theorem exists_isReversal_iff {P : BordismB X Y} {Q : BordismB Y X} :
    (∃ R, IsReversal P Q R) ↔ Q.Equiv P.reverse := by
  constructor
  · rintro ⟨R, ho, hin, hout⟩
    exact ⟨R, ho, hin, hout⟩
  · rintro ⟨R, ho, hin, hout⟩
    exact ⟨R, ho, hin, hout⟩

/-! ### Folds -/

/-- A fold covers the inside: the product of the empty surface folds onto no point. -/
theorem not_isFoldMap_empty :
    ¬ IsFoldMap emptySurface emptySurface id (Set.univ : Set Unit) (fun _ => ())
      (fun _ => ()) := by
  rintro ⟨-, h, -⟩
  obtain ⟨⟨u, p⟩, -, -⟩ := h.surjOn (Set.mem_univ ())
  exact isEmptyElim p

/-- A fold is injective inside: the product of a nonempty surface does not fold onto a point. -/
theorem not_isFoldMap_point :
    ¬ IsFoldMap closedSphere closedSphere.reverse id (Set.univ : Set Unit) (fun _ => ())
      (fun _ => ()) := by
  rintro ⟨-, h, -⟩
  obtain ⟨x, hx⟩ := ((𝓡∂ (1 + 1)).dense_interior (M := closedSphere.carrier)).nonempty
  have hm : ∀ u : ℝ, u ∈ Set.Ioo (-1 : ℝ) 2 →
      (u, x) ∈ Set.Ioo (-1 : ℝ) 2 ×ˢ (𝓡∂ (1 + 1)).interior closedSphere.carrier :=
    fun u hu => ⟨hu, hx⟩
  have e := congrArg Prod.fst (h.injOn (hm 0 (by norm_num)) (hm 1 (by norm_num)) rfl)
  norm_num at e

/-- Each segment over the far end collapses: the bent product of the disc, which is continuous,
injective inside and has the two copies of the disc at its ends, is no fold. -/
theorem not_isFoldMap_bend :
    ¬ IsFoldMap disc disc.reverse id
      (bend '' (Set.Ioo (-1) 2 ×ˢ (𝓡∂ (1 + 1)).interior disc.carrier)) bendDouble bend := by
  rintro ⟨-, -, -, -, h⟩
  have e : bend (1 / 2, disc.outCollar (0, (1 : Circle))) =
      bend (-1, disc.outCollar (0, (1 : Circle))) :=
    (h (1 / 2) (by norm_num) (1 : Circle)).trans (bendDouble_glueL _)
  have e' := congrArg (fun z => z.1.2) e
  norm_num [bend] at e'

/-- The product of a closed surface with a segment is a fold, by the identity: there is nothing
to collapse. -/
theorem isFoldMap_id :
    ∃ double, IsFoldMap closedSphere closedSphere.reverse id
      (Set.Ioo (-1) 2 ×ˢ (𝓡∂ (1 + 1)).interior closedSphere.carrier) double id := by
  obtain ⟨double, h₁, h₂⟩ := exists_jumpDouble
  refine ⟨double, continuousOn_id, Set.bijOn_id _, fun p => ?_, fun q => ?_,
    fun _ _ y => isEmptyElim y⟩
  · have e : jump ((-1 : ℝ), p) = (-1, p) :=
      Prod.ext (Equiv.swap_apply_of_ne_of_ne (by norm_num) (by norm_num)) rfl
    exact e.symm.trans (h₁ p).symm
  · have e : jump ((2 : ℝ), q) = (2, q) :=
      Prod.ext (Equiv.swap_apply_of_ne_of_ne (by norm_num) (by norm_num)) rfl
    exact e.symm.trans (h₂ q).symm

/-- The copy at `2` is read through the identification: no product is a fold both for the identity
and for a constant map. -/
theorem not_isFoldMap_constant :
    ¬ ∃ (double : (glue closedSphere closedSphere.reverse).carrier → ℝ × closedSphere.carrier)
      (p₀ : closedSphere.carrier),
      IsFoldMap closedSphere closedSphere.reverse id
        (Set.Ioo (-1) 2 ×ˢ (𝓡∂ (1 + 1)).interior closedSphere.carrier) double id ∧
      IsFoldMap closedSphere closedSphere.reverse (fun _ => p₀)
        (Set.Ioo (-1) 2 ×ˢ (𝓡∂ (1 + 1)).interior closedSphere.carrier) double id := by
  rintro ⟨double, p₀, h, h'⟩
  obtain ⟨x, hx, y, hy, hxy⟩ :=
    ((𝓡∂ (1 + 1)).infinite_interior (M := closedSphere.carrier)).nontrivial
  exact hxy ((congrArg Prod.snd ((h.2.2.2.1 x).trans (h'.2.2.2.1 x).symm)).trans
    (congrArg Prod.snd ((h.2.2.2.1 y).trans (h'.2.2.2.1 y).symm)).symm)

/-- A fold is continuous: the product of the sphere, in which two inner levels are exchanged, is a
bijection inside and the identity at both ends, and is no fold. -/
theorem not_isFoldMap_jump :
    ¬ ∃ double, IsFoldMap closedSphere closedSphere.reverse id
      (Set.Ioo (-1) 2 ×ˢ (𝓡∂ (1 + 1)).interior closedSphere.carrier) double jump := by
  rintro ⟨double, hk, -⟩
  obtain ⟨p⟩ := (inferInstance : Nonempty closedSphere.carrier)
  have h : ContinuousWithinAt (fun u : ℝ => Equiv.swap (0 : ℝ) 1 u) (Set.Icc (-1) 2) 0 :=
    continuous_fst.continuousAt.comp_continuousWithinAt
      ((hk (0, p) ⟨by norm_num, trivial⟩).comp
        (f := fun u : ℝ => (u, p)) (by fun_prop) fun u hu => ⟨hu, trivial⟩)
  obtain ⟨δ, hδ, h⟩ := Metric.continuousWithinAt_iff.1 h (1 / 2) (by norm_num)
  have h0 : 0 < min (δ / 2) (1 / 4) := lt_min (by linarith) (by norm_num)
  have h4 : min (δ / 2) (1 / 4) ≤ 1 / 4 := min_le_right _ _
  have hd : min (δ / 2) (1 / 4) ≤ δ / 2 := min_le_left _ _
  have e := h (x := min (δ / 2) (1 / 4)) ⟨by linarith, by linarith⟩
    (by rw [Real.dist_eq, sub_zero, abs_of_pos h0]; linarith)
  rw [Equiv.swap_apply_of_ne_of_ne h0.ne' (by linarith), Equiv.swap_apply_left, Real.dist_eq,
    abs_sub_lt_iff] at e
  linarith [e.1, e.2]

/-- A folded product covers the whole bordism. -/
theorem IsFoldUnit.exists_surjOn {P : BordismB X Y} {Q : BordismB Y X} {R : Q.carrier → P.carrier}
    {a : TwoBordism.Class (cylinder X) (glue P Q)} (h : IsFoldUnit P Q R a) :
    ∃ (W : TwoBordism (cylinder X) (glue P Q)) (k : ℝ × P.carrier → W.carrier),
      TwoBordism.Class.mk W = a ∧ Set.SurjOn k (Set.Icc (-1) 2 ×ˢ Set.univ) Set.univ := by
  obtain ⟨W, k, hW, ⟨hk, hb, -⟩, -⟩ := h
  refine ⟨W, k, hW, ?_⟩
  have hc : IsClosed (k '' (Set.Icc (-1) 2 ×ˢ Set.univ)) :=
    ((isCompact_Icc.prod isCompact_univ).image_of_continuousOn hk).isClosed
  intro w _
  refine hc.closure_subset_iff.2 ?_
    (((𝓡∂ 1).prod (𝓡∂ (1 + 1))).dense_interior (M := W.carrier) w)
  rw [← hb.image_eq]
  exact Set.image_mono (Set.prod_mono Set.Ioo_subset_Icc_self (Set.subset_univ _))

/-- The folded product of a connected surface is in one piece, as a single handle or a ball
is, read from the cylinder or towards it. -/
theorem IsFoldUnit.isOnePiece {P : BordismB X Y} {Q : BordismB Y X} {R : Q.carrier → P.carrier}
    {a : TwoBordism.Class (cylinder X) (glue P Q)} {b : TwoBordism.Class (glue P Q) (cylinder X)}
    [ConnectedSpace P.carrier] (h : IsFoldUnit P Q R a) (h' : IsFoldCounit P Q R b) :
    IsOnePiece a ∧ IsOnePiece b :=
  ⟨isOnePiece_of_isFoldUnit h, isOnePiece_of_isFoldCounit h'⟩

/-- The two coordinates of the zero of the half line. -/
theorem halfLineMk_zero : halfLineMk 0 = (0 : EuclideanHalfSpace 1) :=
  Manifold.halfLine_ext (Manifold.halfLineCoord_mk_of_nonneg le_rfl)

/-- The face maps, read at the zero of the half line. -/
theorem faceMap_apply {S T : BordismB X Y} (W : TwoBordism S T) :
    (∀ p, Model.faceMap W (.inl (.inl p)) = W.sourceCollar (0, p)) ∧
      (∀ p, Model.faceMap W (.inl (.inr p)) = W.targetCollar (0, p)) ∧
      (∀ v x, Model.faceMap W (.inr (.inl (v, x))) = W.inCollar (0, cylinderPoint v x)) ∧
      ∀ v y, Model.faceMap W (.inr (.inr (v, y))) = W.outCollar (0, cylinderPoint v y) := by
  simp [Model.faceMap, halfLineMk_zero, cylinderPoint]

/-- The folded product of `P` fixes the bordism up to homeomorphisms which match the four
faces: so nothing about it is left open but the smoothing. -/
theorem IsFoldUnit.exists_homeomorph {P : BordismB X Y} {Q : BordismB Y X}
    {R : Q.carrier → P.carrier} (hR : Function.Surjective R)
    {a a' : TwoBordism.Class (cylinder X) (glue P Q)} (h : IsFoldUnit P Q R a)
    (h' : IsFoldUnit P Q R a') :
    ∃ W W' : TwoBordism (cylinder X) (glue P Q), TwoBordism.Class.mk W = a ∧
      TwoBordism.Class.mk W' = a' ∧
      ∃ ψ : W.carrier ≃ₜ W'.carrier, ∀ z, ψ (Model.faceMap W z) = Model.faceMap W' z := by
  obtain ⟨W, k, hW, ⟨hk, hb, hl, hr, hc⟩, hs⟩ := h
  obtain ⟨W', k', hW', ⟨hk', hb', hl', hr', hc'⟩, hs'⟩ := h'
  refine ⟨W, W', hW, hW', ?_⟩
  let F : Set (ℝ × P.carrier) := Set.Icc (-1) 2 ×ˢ Set.univ
  let O : Set (ℝ × P.carrier) := Set.Ioo (-1) 2 ×ˢ (𝓡∂ (1 + 1)).interior P.carrier
  have : CompactSpace F := isCompact_iff_compactSpace.1 (isCompact_Icc.prod isCompact_univ)
  have face : ∀ a ∈ F, a ∉ O → ∃ z, k a = Model.faceMap W z ∧ k' a = Model.faceMap W' z := by
    rintro ⟨u, p⟩ ⟨hu, -⟩ ho
    rcases eq_or_ne u (-1) with rfl | h₁
    · exact ⟨.inl (.inr (glueL P Q p)),
        (hl p).trans ((faceMap_apply W).2.1 _).symm,
        (hl' p).trans ((faceMap_apply W').2.1 _).symm⟩
    rcases eq_or_ne u 2 with rfl | h₂
    · obtain ⟨q, rfl⟩ := hR p
      exact ⟨.inl (.inr (glueR P Q q)),
        (hr q).trans ((faceMap_apply W).2.1 _).symm,
        (hr' q).trans ((faceMap_apply W').2.1 _).symm⟩
    have hp : p ∈ (𝓡∂ (1 + 1)).boundary P.carrier := by
      rw [← ModelWithCorners.compl_interior]
      exact fun hp => ho ⟨⟨lt_of_le_of_ne hu.1 h₁.symm, lt_of_le_of_ne hu.2 h₂⟩, hp⟩
    rw [P.boundary_eq] at hp
    rcases hp with ⟨⟨t, x⟩, ht, rfl⟩ | ⟨⟨t, y⟩, ht, rfl⟩
    · obtain rfl : t = 0 := Manifold.halfLine_ext ht
      rcases le_total u 0 with h0 | h0
      · have e := hs ⟨-u, by constructor <;> linarith [hu.1]⟩ x
        have e' := hs' ⟨-u, by constructor <;> linarith [hu.1]⟩ x
        simp only [neg_neg] at e e'
        exact ⟨.inr (.inl (⟨-u, by constructor <;> linarith [hu.1]⟩, x)),
          (e.1).trans ((faceMap_apply W).2.2.1 _ _).symm,
          (e'.1).trans ((faceMap_apply W').2.2.1 _ _).symm⟩
      rcases le_total u 1 with h1 | h1
      · exact ⟨.inl (.inl (cylinderPoint ⟨u, h0, h1⟩ x)),
          ((hs ⟨u, h0, h1⟩ x).2.1).trans ((faceMap_apply W).1 _).symm,
          ((hs' ⟨u, h0, h1⟩ x).2.1).trans ((faceMap_apply W').1 _).symm⟩
      · have e := hs ⟨u - 1, by constructor <;> linarith [hu.2]⟩ x
        have e' := hs' ⟨u - 1, by constructor <;> linarith [hu.2]⟩ x
        simp only [add_sub_cancel] at e e'
        exact ⟨.inr (.inr (⟨u - 1, by constructor <;> linarith [hu.2]⟩, x)),
          (e.2.2).trans ((faceMap_apply W).2.2.2 _ _).symm,
          (e'.2.2).trans ((faceMap_apply W').2.2.2 _ _).symm⟩
    · obtain rfl : t = 0 := Manifold.halfLine_ext ht
      exact ⟨.inl (.inr (glueL P Q (P.outCollar (0, y)))),
        (hc u hu y).trans ((faceMap_apply W).2.1 _).symm,
        (hc' u hu y).trans ((faceMap_apply W').2.1 _).symm⟩
  have cover : ∀ z, ∃ a : F, k a = Model.faceMap W z ∧ k' a = Model.faceMap W' z := by
    rintro ((c | g) | (c | c))
    · refine ⟨⟨(((cylinderDiffeomorph X c).1 : ℝ), P.inCollar (0, (cylinderDiffeomorph X c).2)),
        ⟨⟨by linarith [(cylinderDiffeomorph X c).1.2.1],
          by linarith [(cylinderDiffeomorph X c).1.2.2]⟩,
          trivial⟩⟩, ?_, ?_⟩
      · simpa [Model.faceMap, halfLineMk_zero, cylinderPoint] using
          (hs (cylinderDiffeomorph X c).1 (cylinderDiffeomorph X c).2).2.1
      · simpa [Model.faceMap, halfLineMk_zero, cylinderPoint] using
          (hs' (cylinderDiffeomorph X c).1 (cylinderDiffeomorph X c).2).2.1
    · have hg := (isGluing_glueL_glueR P Q).2.2.1.1
      rcases (Set.eq_univ_iff_forall.1 hg) g with ⟨p, rfl⟩ | ⟨q, rfl⟩
      · exact ⟨⟨(-1, p), ⟨⟨le_rfl, by norm_num⟩, trivial⟩⟩,
          (hl p).trans ((faceMap_apply W).2.1 _).symm,
          (hl' p).trans ((faceMap_apply W').2.1 _).symm⟩
      · exact ⟨⟨(2, R q), ⟨⟨by norm_num, le_rfl⟩, trivial⟩⟩,
          (hr q).trans ((faceMap_apply W).2.1 _).symm,
          (hr' q).trans ((faceMap_apply W').2.1 _).symm⟩
    · exact ⟨⟨(-(c.1 : ℝ), P.inCollar (0, c.2)),
        ⟨⟨by linarith [c.1.2.2], by linarith [c.1.2.1]⟩, trivial⟩⟩,
        ((hs c.1 c.2).1).trans ((faceMap_apply W).2.2.1 _ _).symm,
        ((hs' c.1 c.2).1).trans ((faceMap_apply W').2.2.1 _ _).symm⟩
    · exact ⟨⟨(1 + (c.1 : ℝ), P.inCollar (0, c.2)),
        ⟨⟨by linarith [c.1.2.1], by linarith [c.1.2.2]⟩, trivial⟩⟩,
        ((hs c.1 c.2).2.2).trans ((faceMap_apply W).2.2.2 _ _).symm,
        ((hs' c.1 c.2).2.2).trans ((faceMap_apply W').2.2.2 _ _).symm⟩
  have inside : ∀ {V : TwoBordism (cylinder X) (glue P Q)} {g : ℝ × P.carrier → V.carrier},
      Set.BijOn g O (((𝓡∂ 1).prod (𝓡∂ (1 + 1))).interior V.carrier) →
      ∀ a ∈ O, ∀ z, g a ≠ Model.faceMap V z := fun {V g} hg a ha z e => by
    have hz := e ▸ hg.mapsTo ha
    have hz' : Model.faceMap V z ∈ ((𝓡∂ 1).prod (𝓡∂ (1 + 1))).boundary V.carrier :=
      Model.range_faceMap V ▸ Set.mem_range_self z
    rw [← ModelWithCorners.compl_interior] at hz'
    exact hz' hz
  have onto : ∀ {V : TwoBordism (cylinder X) (glue P Q)} {g : ℝ × P.carrier → V.carrier},
      Set.BijOn g O (((𝓡∂ 1).prod (𝓡∂ (1 + 1))).interior V.carrier) →
      (∀ z, ∃ a : F, g a = Model.faceMap V z) → Set.range (fun a : F => g a) = Set.univ := by
    intro V g hg hz
    refine Set.eq_univ_of_forall fun w => ?_
    by_cases hw : w ∈ ((𝓡∂ 1).prod (𝓡∂ (1 + 1))).interior V.carrier
    · obtain ⟨a, ha, rfl⟩ := hg.surjOn hw
      exact ⟨⟨a, Set.Ioo_subset_Icc_self ha.1, trivial⟩, rfl⟩
    · rw [← Set.mem_compl_iff, ModelWithCorners.compl_interior,
        ← Model.range_faceMap V] at hw
      obtain ⟨z, rfl⟩ := hw
      obtain ⟨a, ha⟩ := hz z
      exact ⟨a, ha⟩
  have same : ∀ a b : F, k a = k b ↔ k' a = k' b := by
    intro a b
    by_cases ha : (a : ℝ × P.carrier) ∈ O <;> by_cases hb₀ : (b : ℝ × P.carrier) ∈ O
    · exact ⟨fun e => congrArg k' (hb.injOn ha hb₀ e), fun e => congrArg k (hb'.injOn ha hb₀ e)⟩
    · obtain ⟨z, e, e'⟩ := face b b.2 hb₀
      exact ⟨fun he => absurd (he.trans e) (inside hb a ha z),
        fun he => absurd (he.trans e') (inside hb' a ha z)⟩
    · obtain ⟨z, e, e'⟩ := face a a.2 ha
      exact ⟨fun he => absurd (he.symm.trans e) (inside hb b hb₀ z),
        fun he => absurd (he.symm.trans e') (inside hb' b hb₀ z)⟩
    · obtain ⟨z, e, e'⟩ := face a a.2 ha
      obtain ⟨y, f, f'⟩ := face b b.2 hb₀
      rw [e, f, e', f']
      exact Model.faceMap_eq_iff W W' z y
  obtain ⟨φ, hφ⟩ := Model.exists_homeomorph_range_of_eq_iff (f := fun a : F => k a)
    (g := fun a : F => k' a) hk.domRestrict hk'.domRestrict same
  have hu := onto hb fun z => (cover z).imp fun _ h => h.1
  have hu' := onto hb' fun z => (cover z).imp fun _ h => h.2
  refine ⟨((Homeomorph.Set.univ W.carrier).symm.trans (Homeomorph.setCongr hu.symm)).trans
    (φ.trans ((Homeomorph.setCongr hu').trans (Homeomorph.Set.univ W'.carrier))), fun z => ?_⟩
  obtain ⟨a, e, e'⟩ := cover z
  rw [← e, ← e']
  exact hφ a

/-- The folded products which are read towards the cylinder are those read from it, reversed in
time. -/
theorem IsFoldUnit.timeReverse {P : BordismB X Y} {Q : BordismB Y X} {R : Q.carrier → P.carrier}
    {a : TwoBordism.Class (cylinder X) (glue P Q)} (h : IsFoldUnit P Q R a) :
    IsFoldCounit P Q R (classTimeReverse a) := by
  obtain ⟨W, k, rfl, ⟨hk, hb, hrest⟩, hs⟩ := h
  refine ⟨BordismPresentation.timeReverse W, k, rfl, ⟨hk, hb, hrest⟩, fun v x => ?_⟩
  have e := hs (segmentFlip v) x
  rw [coe_segmentFlip] at e
  refine ⟨?_, (hs v x).2.1, ?_⟩
  · rw [show (v : ℝ) - 1 = -(1 - v) by ring]
    exact e.1
  · rw [show (2 : ℝ) - v = 1 + (1 - v) by ring]
    exact e.2.2

/-- A class is a folded product towards the cylinder exactly when its time reversal is one from
the cylinder: what holds of the one kind holds of the other. -/
theorem isFoldCounit_iff_timeReverse {P : BordismB X Y} {Q : BordismB Y X}
    {R : Q.carrier → P.carrier} {a : TwoBordism.Class (glue P Q) (cylinder X)} :
    IsFoldCounit P Q R a ↔ IsFoldUnit P Q R (classTimeReverse a) := by
  refine ⟨?_, fun h => classTimeReverse_classTimeReverse a ▸ IsFoldUnit.timeReverse h⟩
  rintro ⟨W, k, rfl, ⟨hk, hb, hrest⟩, hs⟩
  refine ⟨BordismPresentation.timeReverse W, k, rfl, ⟨hk, hb, hrest⟩, fun v x => ?_⟩
  have e := hs (segmentFlip v) x
  rw [coe_segmentFlip] at e
  refine ⟨?_, (hs v x).2.1, ?_⟩
  · rw [show -(v : ℝ) = 1 - v - 1 by ring]
    exact e.1
  · rw [show (1 : ℝ) + v = 2 - (1 - v) by ring]
    exact e.2.2

/-- Every surface with an end has its folded product over its reverse, read from the cylinder
and read towards it: the predicates are not empty. -/
theorem exists_isFoldUnit_reverse (P : BordismB X Y) [Nonempty (X.carrier ⊕ Y.carrier)] :
    ∃ a, IsFoldUnit P P.reverse id a := by
  obtain ⟨W, q, hq⟩ := Fold.exists_isFoldMap P
  exact ⟨_, Model.isFoldUnit_of_fold hq fun _ => rfl⟩

/-- Every surface with an end has its folded product towards the cylinder. -/
theorem exists_isFoldCounit_reverse (P : BordismB X Y) [Nonempty (X.carrier ⊕ Y.carrier)] :
    ∃ a, IsFoldCounit P P.reverse id a := by
  obtain ⟨W, q, hq⟩ := Fold.exists_isFoldMap P
  exact ⟨_, Model.isFoldCounit_of_fold hq fun _ => rfl⟩

/-- The dagger of a folded product is its time reversal, up to homeomorphisms which match the four
faces. -/
theorem AreFoldedHandles.exists_homeomorph_timeReverse {P : BordismB X Y} {Q : BordismB Y X}
    {η : TwoBordism.Class (cylinder X) (glue P Q)} {ε : TwoBordism.Class (glue Q P) (cylinder Y)}
    {η' : TwoBordism.Class (glue P Q) (cylinder X)}
    {ε' : TwoBordism.Class (cylinder Y) (glue Q P)} (h : AreFoldedHandles P Q η ε η' ε') :
    ∃ W W' : TwoBordism (cylinder X) (glue P Q), TwoBordism.Class.mk W = η ∧
      TwoBordism.Class.mk W' = classTimeReverse η' ∧
      ∃ ψ : W.carrier ≃ₜ W'.carrier, ∀ z, ψ (Model.faceMap W z) = Model.faceMap W' z := by
  obtain ⟨R, -, hη, -, hη', -⟩ := h
  exact IsFoldUnit.exists_homeomorph R.surjective hη (isFoldCounit_iff_timeReverse.1 hη')

/-- The disc and its reverse have their four handles: the two balls, and the handle of index one
and of index two between two discs and the cylinder. -/
theorem exists_areFoldedHandles_disc :
    ∃ a b a' b', AreFoldedHandles disc disc.reverse a b a' b' := by
  have : Nonempty ((ClosedOrientedManifold.empty 1).carrier ⊕ circle.carrier) :=
    ⟨Sum.inr (1 : Circle)⟩
  have : Nonempty (circle.carrier ⊕ (ClosedOrientedManifold.empty 1).carrier) :=
    ⟨Sum.inl (1 : Circle)⟩
  obtain ⟨W, q, hq⟩ := Fold.exists_isFoldMap disc
  obtain ⟨W', q', hq'⟩ := Model.exists_isCofoldMap_of_reverse disc (Fold.exists_isFoldMap _)
  exact ⟨_, _, _, _, Model.areFoldedHandles_of_fold disc ⟨W, q, rfl, hq⟩ ⟨W', q', rfl, hq'⟩⟩

/-- The handles read towards the cylinder and from it are all fixed: the 3-torus is no fourth
handle of the surface without points. -/
theorem not_areFoldedHandles_threeTorus :
    ¬ ∃ η ε η', AreFoldedHandles emptySurface emptySurface η ε η'
      (TwoBordism.Class.mk threeTorusCell) := by
  rintro ⟨η, ε, η', R, -, -, -, -, h⟩
  obtain ⟨W, k, hW, hk⟩ := IsFoldUnit.exists_surjOn h
  obtain ⟨ψ, -⟩ := TwoBordism.Class.mk_eq_mk_iff.1 hW
  obtain ⟨w⟩ := (inferInstance : Nonempty threeTorusCell.carrier)
  obtain ⟨⟨u, p⟩, -, -⟩ := hk (Set.mem_univ (ψ.symm w))
  exact isEmptyElim p

/-- The handles towards the cylinder are fixed as well: the 3-torus read backwards is neither the
second nor the third handle of the surface without points. -/
theorem not_areFoldedHandles_threeTorus_reverse :
    ¬ ∃ η c ε', AreFoldedHandles emptySurface emptySurface η
        (classTimeReverse (TwoBordism.Class.mk threeTorusCell)) c ε' ∨
      AreFoldedHandles emptySurface emptySurface η c
        (classTimeReverse (TwoBordism.Class.mk threeTorusCell)) ε' := by
  rintro ⟨η, c, ε', ⟨R, -, -, h, -, -⟩ | ⟨R, -, -, -, h, -⟩⟩ <;>
  · have h' := isFoldCounit_iff_timeReverse.1 h
    rw [classTimeReverse_classTimeReverse] at h'
    obtain ⟨W, k, hW, hk⟩ := IsFoldUnit.exists_surjOn h'
    obtain ⟨ψ, -⟩ := TwoBordism.Class.mk_eq_mk_iff.1 hW
    obtain ⟨w⟩ := (inferInstance : Nonempty threeTorusCell.carrier)
    obtain ⟨⟨u, p⟩, -, -⟩ := hk (Set.mem_univ (ψ.symm w))
    exact isEmptyElim p

/-- The four handles are through one identification: the unit of two spheres read through the
identity and the counit read through their exchange are not handles of one another. -/
theorem not_areFoldedHandles_twoSpheres :
    ¬ ∃ η' ε', AreFoldedHandles twoSpheres twoSpheres.reverse
      (TwoBordism.Class.mk (bentCylinder _ reverses_twoSpheres.1))
      (TwoBordism.Class.mk (BordismPresentation.timeReverse
        (bentCylinder swapSpheres.symm reverses_twoSpheres_symm.2))) η' ε' := by
  rintro ⟨η', ε', R, -, ⟨W, k, hW, ⟨hk, -, hl, hr, -⟩, -⟩,
    ⟨W', k', hW', ⟨hk', -, hl', hr', -⟩, -⟩, -⟩
  exact not_forall_whichSphere R
    (fun q => eq_of_foldedProduct _ _ hW hk hl hr continuous_whichSphere q)
    (fun p => eq_of_foldedProduct_timeReverse _ _ hW' hk' hl' hr' continuous_whichSphere p)

/-- Two spheres have their four handles. -/
theorem exists_areFoldedHandles_twoSpheres :
    ∃ η ε η' ε', AreFoldedHandles twoSpheres twoSpheres.reverse η ε η' ε' :=
  ⟨_, _, _, _, Diffeomorph.refl _ _ _,
    ⟨reverses_twoSpheres.1, ⟨1, one_pos, fun p _ => isEmptyElim p.2⟩,
      ⟨1, one_pos, fun p _ => isEmptyElim p.2⟩⟩,
    exists_foldedProduct_bentCylinder _ reverses_twoSpheres.1,
    exists_foldedProduct_timeReverse_bentCylinder _ reverses_twoSpheres_symm.1,
    exists_foldedProduct_timeReverse_bentCylinder _ reverses_twoSpheres.1,
    exists_foldedProduct_bentCylinder _ reverses_twoSpheres_symm.1⟩

/-! ### The values -/

variable {D : Bicategory.ModularObjectData (BordismBicat 1)}

/-- The object goes to the circle. -/
theorem IsStandard.obj_eq (h : IsStandard D) : D.obj = circle :=
  h.1

/-- The pants and the cup go to bordisms equivalent to the pair of pants and the disc. -/
theorem IsStandard.equiv_models (h : IsStandard D) :
    (∃ W : BordismB (circle.sum circle) circle, HEq D.mul W ∧ W.Equiv pants) ∧
      ∃ W : BordismB (ClosedOrientedManifold.empty 1) circle,
        HEq D.unit W ∧ W.Equiv disc := by
  obtain ⟨-, ⟨P, hP, -, hm, hu, -⟩, -, -⟩ := h
  obtain ⟨⟨W, hW, e⟩, V, hV, e'⟩ := CircleCellsSanity.hom_mul_equiv_pants _ hP
  exact ⟨⟨W, hm.symm.trans hW, e⟩, V, hu.symm.trans hV, e'⟩

/-- The copants and the cap go to the values of the pants and of the cup read backwards. -/
theorem IsStandard.exists_isReversal (h : IsStandard D) :
    (∃ R, IsReversal D.mul D.comul R) ∧ ∃ R, IsReversal D.unit D.counit R := by
  obtain ⟨-, -, ⟨R, hR, -⟩, C, hC, -⟩ := h
  exact ⟨⟨R, hR⟩, C, hC⟩

/-- The eight values of the handle attachments are each in one piece, as a handle attached to
connected surfaces and a ball are: all their representatives are connected. -/
theorem IsStandard.isOnePiece (h : IsStandard D) :
    (IsOnePiece D.eta ∧ IsOnePiece D.epsilon ∧ IsOnePiece D.etaDagger ∧
        IsOnePiece D.epsilonDagger) ∧
      IsOnePiece D.nu ∧ IsOnePiece D.mu ∧ IsOnePiece D.nuDagger ∧ IsOnePiece D.muDagger :=
  isOnePiece_of_isStandard h

/-- Each of the eight values is fixed by standardness: with any one of them replaced by some other
class between the same bordisms, one with a 3-torus added, the values are no longer standard. -/
theorem exists_not_isStandard_slot (h : IsStandard D) :
    (∃ b, ¬ IsStandard { D with eta := b }) ∧ (∃ b, ¬ IsStandard { D with epsilon := b }) ∧
      (∃ b, ¬ IsStandard { D with etaDagger := b }) ∧
      (∃ b, ¬ IsStandard { D with epsilonDagger := b }) ∧
      (∃ b, ¬ IsStandard { D with nu := b }) ∧ (∃ b, ¬ IsStandard { D with mu := b }) ∧
      (∃ b, ¬ IsStandard { D with nuDagger := b }) ∧ ∃ b, ¬ IsStandard { D with muDagger := b } := by
  obtain ⟨⟨h₁, h₂, h₃, h₄⟩, h₅, h₆, h₇, h₈⟩ := IsStandard.isOnePiece h
  exact ⟨(exists_not_isOnePiece h₁).imp fun _ hb h' => hb (IsStandard.isOnePiece h').1.1,
    (exists_not_isOnePiece h₂).imp fun _ hb h' => hb (IsStandard.isOnePiece h').1.2.1,
    (exists_not_isOnePiece h₃).imp fun _ hb h' => hb (IsStandard.isOnePiece h').1.2.2.1,
    (exists_not_isOnePiece h₄).imp fun _ hb h' => hb (IsStandard.isOnePiece h').1.2.2.2,
    (exists_not_isOnePiece h₅).imp fun _ hb h' => hb (IsStandard.isOnePiece h').2.1,
    (exists_not_isOnePiece h₆).imp fun _ hb h' => hb (IsStandard.isOnePiece h').2.2.1,
    (exists_not_isOnePiece h₇).imp fun _ hb h' => hb (IsStandard.isOnePiece h').2.2.2.1,
    (exists_not_isOnePiece h₈).imp fun _ hb h' => hb (IsStandard.isOnePiece h').2.2.2.2⟩

/-- The time reversals of the handles will do as the daggers: standard values stay standard. -/
theorem IsStandard.timeReverse_daggers (h : IsStandard D) :
    IsStandard { D with etaDagger := classTimeReverse D.eta
                        epsilonDagger := classTimeReverse D.epsilon
                        nuDagger := classTimeReverse D.nu
                        muDagger := classTimeReverse D.mu } := by
  obtain ⟨ho, hP, ⟨R, hR, hη, hε, -, -⟩, C, hC, hν, hμ, -, -⟩ := h
  exact ⟨ho, hP, ⟨R, hR, hη, hε, IsFoldUnit.timeReverse hη,
      isFoldCounit_iff_timeReverse.1 hε⟩,
    C, hC, hν, hμ, IsFoldUnit.timeReverse hν, isFoldCounit_iff_timeReverse.1 hμ⟩

/-- The values of `ν` and of `ν†` are the closed 3-ball: handles of index zero and three. -/
theorem IsStandard.homeomorph_ball (h : IsStandard D) :
    (∀ W : TwoBordism (cylinder (ClosedOrientedManifold.empty 1)) (glue D.unit D.counit),
        TwoBordism.Class.mk W = D.nu →
        Nonempty (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 ≃ₜ W.carrier)) ∧
      ∀ W : TwoBordism (M := ClosedOrientedManifold.empty 1) (N := ClosedOrientedManifold.empty 1)
          (glue D.unit D.counit) (cylinder (ClosedOrientedManifold.empty 1)),
        TwoBordism.Class.mk W = D.nuDagger →
        Nonempty (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 ≃ₜ W.carrier) :=
  homeomorph_ball_of_isStandard h

/-- The twist is not the identity. -/
theorem IsStandard.twist_ne (h : IsStandard D) : D.twist.hom ≠ 𝟙 (𝟙 D.obj) := by
  obtain ⟨-, ⟨P, hP, hc, -, -, -, -, -, -, ht⟩, -, -⟩ := h
  obtain ⟨obj, mul, comul, unit, counit, assoc, lu, ru, braid, twist⟩ := D
  simp only at hc ht
  subst hc
  obtain rfl := eq_of_heq ht
  exact CircleCellsSanity.twist_ne_id _ hP

/-- The circle has values which are standard in all but the equations of a pseudomonoid: a pair
of pants and a disc with cells of the circle, their reverses and their handles. -/
theorem exists_standard_generators :
    ∃ D : Bicategory.ModularObjectData (BordismBicat 1), D.obj = circle ∧
      (∃ ι κ, (BordismBicat.monoidalCells 1).IsCircleCells D.mul ι κ D.assoc.hom D.leftUnit.hom
        D.rightUnit.hom D.braid.hom D.twist.hom) ∧
      AreFoldedHandles D.mul D.comul D.eta D.epsilon D.etaDagger D.epsilonDagger ∧
      AreFoldedHandles D.unit D.counit D.nu D.mu D.nuDagger D.muDagger := by
  obtain ⟨I, hI⟩ := Model.exists_isCircleInput
  exact ⟨I.data, rfl, hI.circleCells, Model.areFoldedHandles_of_fold I.mul hI.eta hI.epsilon,
    Model.areFoldedHandles_of_fold I.unit hI.nu hI.mu⟩

/-- Example. Standard values exist: the data built from an input of the circle satisfy every clause,
the equations of the balanced pseudomonoid included. -/
theorem exists_isStandard :
    ∃ D : Bicategory.ModularObjectData (BordismBicat 1), IsStandard D := by
  obtain ⟨I, hI⟩ := Model.exists_isCircleInput
  exact ⟨I.data, hI.isStandard hI.pentagon hI.triangle hI.hexagon hI.hexagon'⟩

/-- The values are handle attachments, seen on standard values built from an input of the circle:
`ν` is an empty slab with a free ball, and `ε†` a slab over the cylinder with a solid cylinder
attached along two planes, a handle of index one with both feet in the cylinder. -/
theorem exists_isStandard_hasCell :
    ∃ I : Model.BuildInput, IsStandard I.data ∧
      Generation.HasCell I.data.nu
        (∅ : Set (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1)) (fun x => x.2.elim) ∧
      Generation.HasCell I.data.epsilonDagger Generation.handleEnds
        (Generation.footMap Generation.genusFoot) := by
  obtain ⟨I, hI⟩ := Model.exists_isCircleInput
  refine ⟨I, hI.isStandard hI.pentagon hI.triangle hI.hexagon hI.hexagon',
    Generation.hasCell_nu hI, ?_⟩
  obtain ⟨V, q, hV, hq⟩ := hI.epsilon
  obtain ⟨ι, κ, ⟨-, -, S, ι₀, hS, hSS, -⟩, -⟩ := hI.circleCells
  obtain rfl := eq_of_heq hSS
  obtain ⟨coll, band, f, c, b, hc, hb, -⟩ := Generation.exists_genusCell hS hq
  exact ⟨BordismPresentation.timeReverse V, c, b,
    (classTimeReverse_mk V).symm.trans (congrArg classTimeReverse hV), hc, hb⟩

/-- The sense of the braiding: outside the legs it is clockwise, and not counterclockwise. -/
theorem IsStandard.braid_clockwise (h : IsStandard D) :
    ∃ ι, IsPantsModel D.mul ι ∧ CircleCellsSanity.IsClockwise ι D.braid.hom := by
  obtain ⟨-, ⟨P, hP, hc, hm, -, -, -, -, hb, -⟩, -, -⟩ := h
  obtain ⟨obj, mul, comul, unit, counit, assoc, lu, ru, braid, twist⟩ := D
  simp only at hc hm hb
  subst hc
  obtain rfl := eq_of_heq hm
  obtain rfl := eq_of_heq hb
  exact CircleCellsSanity.circle_braid_sense hP

/-- The five invertible values are cells of the circle for models of the values of the pants and
of the cup, each in its own place. -/
theorem IsStandard.exists_circleCells (h : IsStandard D) :
    ∃ ι κ, (BordismBicat.monoidalCells 1).IsCircleCells D.mul ι κ D.assoc.hom D.leftUnit.hom
      D.rightUnit.hom D.braid.hom D.twist.hom := by
  obtain ⟨-, ⟨P, hP, hc, hm, hu, ha, hl, hr, hb, ht⟩, -, -⟩ := h
  obtain ⟨obj, mul, comul, unit, counit, assoc, lu, ru, braid, twist⟩ := D
  simp only at hc hm hu ha hl hr hb ht
  subst hc
  obtain rfl := eq_of_heq hm
  obtain rfl := eq_of_heq hu
  obtain rfl := eq_of_heq ha
  obtain rfl := eq_of_heq hl
  obtain rfl := eq_of_heq hr
  obtain rfl := eq_of_heq hb
  obtain rfl := eq_of_heq ht
  exact (BordismBicat.isCirclePseudomonoid_iff_isCircleCells.1 hP).2

/-- The equations of the balanced pseudomonoid follow from the cells: standard values are exactly
the circle with cells of the circle and the two sets of folded handles. -/
theorem isStandard_iff_circleCells :
    IsStandard D ↔ D.obj = circle ∧
      (∃ ι κ, (BordismBicat.monoidalCells 1).IsCircleCells D.mul ι κ D.assoc.hom D.leftUnit.hom
        D.rightUnit.hom D.braid.hom D.twist.hom) ∧
      AreFoldedHandles D.mul D.comul D.eta D.epsilon D.etaDagger D.epsilonDagger ∧
      AreFoldedHandles D.unit D.counit D.nu D.mu D.nuDagger D.muDagger := by
  refine ⟨fun h => ⟨h.1, IsStandard.exists_circleCells h, h.2.2.1, h.2.2.2⟩, ?_⟩
  rintro ⟨ho, hc, hm, hu⟩
  obtain ⟨obj, mul, comul, unit, counit, assoc, lu, ru, braid, twist, e₁, e₂, e₃, e₄⟩ := D
  simp only at ho hc
  subst ho
  have : Nonempty ((circle.sum circle).carrier ⊕ circle.carrier) := ⟨Sum.inr (1 : Circle)⟩
  have : Nonempty (circle.carrier ⊕ (circle.sum circle).carrier) := ⟨Sum.inl (1 : Circle)⟩
  have : Nonempty ((ClosedOrientedManifold.empty 1).carrier ⊕ circle.carrier) :=
    ⟨Sum.inr (1 : Circle)⟩
  have : Nonempty (circle.carrier ⊕ (ClosedOrientedManifold.empty 1).carrier) :=
    ⟨Sum.inl (1 : Circle)⟩
  let S : BordismB (circle.sum circle) circle := mul
  let U : BordismB (ClosedOrientedManifold.empty 1) circle := unit
  obtain ⟨A, a, ha⟩ := Fold.exists_isFoldMap S
  obtain ⟨B, b, hb⟩ := Model.exists_isCofoldMap_of_reverse S (Fold.exists_isFoldMap _)
  obtain ⟨C, c, hcc⟩ := Fold.exists_isFoldMap U
  obtain ⟨E, e, he⟩ := Model.exists_isCofoldMap_of_reverse U (Fold.exists_isFoldMap _)
  let J : Model.BuildInput := ⟨mul, unit, assoc, lu, ru, braid, twist, TwoBordism.Class.mk A,
    TwoBordism.Class.mk B, TwoBordism.Class.mk C, TwoBordism.Class.mk E⟩
  have hJ : J.IsCircleInput :=
    ⟨hc, ⟨A, a, rfl, ha⟩, ⟨B, b, rfl, hb⟩, ⟨C, c, rfl, hcc⟩, E, e, rfl, he⟩
  exact ⟨rfl, hJ.exists_isCirclePseudomonoid hJ.pentagon hJ.triangle hJ.hexagon hJ.hexagon', hm, hu⟩

open Bicategory in
/-- The associator has a place of its own: with some other invertible cell there the values are
no longer standard, since the triangle equation would make the twist the identity. -/
theorem exists_not_isStandard_assoc (h : IsStandard D) :
    ∃ α, ¬ IsStandard { D with assoc := α } := by
  have htw := IsStandard.twist_ne h
  obtain ⟨-, ⟨P, hP, hc, hm, hu, ha, hl, hr, hb, ht⟩, -, -⟩ := h
  obtain ⟨obj, mul, comul, unit, counit, assoc, lu, ru, braid, twist⟩ := D
  simp only at hc hm hu ha hl hr hb ht htw
  subst hc
  obtain rfl := eq_of_heq hm
  obtain rfl := eq_of_heq hu
  obtain rfl := eq_of_heq ha
  obtain rfl := eq_of_heq hl
  obtain rfl := eq_of_heq hr
  refine ⟨P.assoc ≪≫ (ρ_ _).symm ≪≫ whiskerLeftIso _ twist ≪≫ ρ_ _, ?_⟩
  rintro ⟨-, ⟨Q, -, hc', hm', hu', ha', hl', hr', -, -⟩, -, -⟩
  obtain ⟨⟨C, m', u', α', l', r', pe', tr'⟩, β', θ', gx, gx', gb, gt⟩ := Q
  simp only at hc' hm' hu' ha' hl' hr'
  subst hc'
  obtain rfl := eq_of_heq hm'
  obtain rfl := eq_of_heq hu'
  rw [eq_of_heq ha'] at tr'
  rw [eq_of_heq hl', eq_of_heq hr'] at tr'
  exact htw (eq_id_of_triangleLaw (α := P.assoc) (θ := twist.hom)
    (by simp [twistAt]) P.triangle tr')

open Bicategory in
/-- The left unitor has a place of its own, as the associator has. -/
theorem exists_not_isStandard_leftUnit (h : IsStandard D) :
    ∃ l, ¬ IsStandard { D with leftUnit := l } := by
  have htw := IsStandard.twist_ne h
  obtain ⟨-, ⟨P, hP, hc, hm, hu, ha, hl, hr, hb, ht⟩, -, -⟩ := h
  obtain ⟨obj, mul, comul, unit, counit, assoc, lu, ru, braid, twist⟩ := D
  simp only at hc hm hu ha hl hr hb ht htw
  subst hc
  obtain rfl := eq_of_heq hm
  obtain rfl := eq_of_heq hu
  obtain rfl := eq_of_heq ha
  obtain rfl := eq_of_heq hl
  obtain rfl := eq_of_heq hr
  refine ⟨P.leftUnit ≪≫ (ρ_ _).symm ≪≫ whiskerLeftIso _ twist ≪≫ ρ_ _, ?_⟩
  rintro ⟨-, ⟨Q, -, hc', hm', hu', ha', hl', hr', -, -⟩, -, -⟩
  obtain ⟨⟨C, m', u', α', l', r', pe', tr'⟩, β', θ', gx, gx', gb, gt⟩ := Q
  simp only at hc' hm' hu' ha' hl' hr'
  subst hc'
  obtain rfl := eq_of_heq hm'
  obtain rfl := eq_of_heq hu'
  rw [eq_of_heq ha'] at tr'
  rw [eq_of_heq hl', eq_of_heq hr'] at tr'
  exact htw (eq_id_of_triangleLaw_leftUnitor (l := P.leftUnit) (θ := twist.hom)
    rfl P.triangle tr')

open Bicategory in
/-- The right unitor has a place of its own. -/
theorem exists_not_isStandard_rightUnit (h : IsStandard D) :
    ∃ r, ¬ IsStandard { D with rightUnit := r } := by
  have htw := IsStandard.twist_ne h
  obtain ⟨-, ⟨P, hP, hc, hm, hu, ha, hl, hr, hb, ht⟩, -, -⟩ := h
  obtain ⟨obj, mul, comul, unit, counit, assoc, lu, ru, braid, twist⟩ := D
  simp only at hc hm hu ha hl hr hb ht htw
  subst hc
  obtain rfl := eq_of_heq hm
  obtain rfl := eq_of_heq hu
  obtain rfl := eq_of_heq ha
  obtain rfl := eq_of_heq hl
  obtain rfl := eq_of_heq hr
  refine ⟨P.rightUnit ≪≫ (ρ_ _).symm ≪≫ whiskerLeftIso _ twist ≪≫ ρ_ _, ?_⟩
  rintro ⟨-, ⟨Q, -, hc', hm', hu', ha', hl', hr', -, -⟩, -, -⟩
  obtain ⟨⟨C, m', u', α', l', r', pe', tr'⟩, β', θ', gx, gx', gb, gt⟩ := Q
  simp only at hc' hm' hu' ha' hl' hr'
  subst hc'
  obtain rfl := eq_of_heq hm'
  obtain rfl := eq_of_heq hu'
  rw [eq_of_heq ha'] at tr'
  rw [eq_of_heq hl', eq_of_heq hr'] at tr'
  exact htw (eq_id_of_triangleLaw_rightUnitor (r := P.rightUnit) (θ := twist.hom)
    rfl P.triangle tr')

open Bicategory in
/-- The braiding has a place of its own: with some other invertible cell there the values are no
longer standard, since the balance equation would make the twist an involution. -/
theorem exists_not_isStandard_braid (h : IsStandard D) :
    ∃ β, ¬ IsStandard { D with braid := β } := by
  obtain ⟨ι, κ, -, -, σ, δ, -, -, -, -, -, -, hθ⟩ := IsStandard.exists_circleCells h
  obtain ⟨-, ⟨P, -, hc, hm, hu, -, -, -, hb, ht⟩, -, -⟩ := h
  obtain ⟨obj, mul, comul, unit, counit, assoc, lu, ru, braid, twist⟩ := D
  simp only at hc hm hu hb ht hθ
  subst hc
  obtain rfl := eq_of_heq hm
  obtain rfl := eq_of_heq hu
  obtain rfl := eq_of_heq hb
  obtain rfl := eq_of_heq ht
  refine ⟨P.braid ≪≫ (ρ_ _).symm ≪≫ whiskerLeftIso _ P.twist ≪≫ ρ_ _, ?_⟩
  rintro ⟨-, ⟨Q, -, hc', hm', -, -, -, -, hb', ht'⟩, -, -⟩
  obtain ⟨⟨C, m', u', α', l', r', pe', tr'⟩, β', θ', gx, gx', gb, gt⟩ := Q
  simp only at hc' hm' hb' ht'
  subst hc'
  obtain rfl := eq_of_heq hm'
  rw [eq_of_heq hb', eq_of_heq ht'] at gb
  exact CircleCellsSanity.IsDehnTwist.vcomp_self_ne_id hθ
    (sq_eq_id_of_balanceLaw (c := P.braid) (θ := P.twist.hom) P.leftUnit rfl
      P.balance gb)

/-- The sense of the twist matters: with the twist inverted the values are not standard. -/
theorem not_isStandard_twist_inv (h : IsStandard D) :
    ¬ IsStandard { D with twist := D.twist.symm } := fun h' => by
  obtain ⟨ι, κ, -, -, σ, δ, -, -, -, -, -, -, hθ⟩ := IsStandard.exists_circleCells h
  obtain ⟨ι', κ', -, -, σ', δ', -, -, -, -, -, -, hθ'⟩ := IsStandard.exists_circleCells h'
  have e : D.twist.hom = D.twist.inv := hθ.unique hθ'
  refine CircleCellsSanity.IsDehnTwist.vcomp_self_ne_id hθ ?_
  have e' : D.twist.hom ≫ D.twist.hom = 𝟙 (𝟙 D.obj) := by
    nth_rewrite 2 [e]
    exact D.twist.hom_inv_id
  exact e'

/-- Non-example. Some values with the circle as object and with the handle attachments at the
pants are not standard: those with the inverse twist. -/
theorem exists_not_isStandard_circle :
    ∃ D : Bicategory.ModularObjectData (BordismBicat 1), D.obj = circle ∧
      AreFoldedHandles D.mul D.comul D.eta D.epsilon D.etaDagger D.epsilonDagger ∧
      ¬ IsStandard D := by
  obtain ⟨D, hD⟩ := exists_isStandard
  exact ⟨{ D with twist := D.twist.symm }, hD.1, hD.2.2.1, not_isStandard_twist_inv hD⟩

/-- The values of the model on empty manifolds are not standard. -/
theorem not_isStandard_emptyModel : ¬ IsStandard (dataOfModel EmptyModel.emptyModel) := fun h => by
  have hc : EmptyModel.emptyObj PUnit.unit = circle := IsStandard.obj_eq h
  have hz : IsEmpty (EmptyModel.emptyObj PUnit.unit).as.carrier :=
    EmptyModel.isEmpty_emptyObj PUnit.unit
  rw [hc] at hz
  exact hz.false (1 : Circle)

/-- Standard values with the twist replaced by the identity are not standard. -/
theorem not_isStandard_twist_refl :
    ¬ IsStandard { D with twist := Iso.refl (𝟙 D.obj) } := fun h => IsStandard.twist_ne h rfl

end

end BordismPresentation.GeneratorsSanity
