/-
Time reversal of classes of bordisms between bordisms and the three compositions.
-/
import Canon.Lemmas.Bordism.TwoSumHGluing
import Canon.Lemmas.Bordism.Interval
import Canon.Lemmas.Bordism.Oriented.TwoClassSum
import Canon.Lemmas.BordismPresentation.Model.TimeReverse

/-!
# Time reversal and the compositions of bordisms between bordisms

Time reversal of classes of bordisms between bordisms turns vertical composites around, commutes
with horizontal composites and with disjoint unions, fixes identities and inverts mapping
cylinders.  It turns each handle attachment into the dual one, so a relation between handle
attachments gives the relation between their duals.

## Main results

* `BordismPresentation.isSeamGluing_neg`, `BordismPresentation.isSeamGluing_swap`: a gluing along
  a face with the orientations reversed, or read from the second piece to the first.
* `BordismPresentation.classTimeReverse_ofDiffeo`, `classTimeReverse_id`: the reverse of a mapping
  cylinder is the mapping cylinder of the inverse.
* `BordismPresentation.classTimeReverse_vcomp`, `classTimeReverse_hcomp`,
  `classTimeReverse_hglue`, `classTimeReverse_sum`: reversal and the three compositions.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace BordismPresentation

open BordismB BordismB.TwoBordism

section Seam

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type} [TopologicalSpace H]
  {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type} [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'}
  {F : Type} [TopologicalSpace F] [ChartedSpace H' F] [IsManifold J ∞ F]
  {A : Type} [TopologicalSpace A] [ChartedSpace H A] [IsManifold I ∞ A] [T2Space A]
  {B : Type} [TopologicalSpace B] [ChartedSpace H B] [IsManifold I ∞ B] [T2Space B]
  {X : Type} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
  {c₁ : EuclideanHalfSpace 1 × F → A} {c₂ : EuclideanHalfSpace 1 × F → B}
  {oA : Manifold.Orientation I A} {oB : Manifold.Orientation I B} {oX : Manifold.Orientation I X}
  {j₁ : A → X} {j₂ : B → X}

/-- A gluing along a face is, with all three orientations reversed, a gluing along that face. -/
theorem isSeamGluing_neg (h : IsSeamGluing I J c₁ c₂ oA oB oX j₁ j₂) :
    IsSeamGluing I J c₁ c₂ (-oA) (-oB) (-oX) j₁ j₂ := by
  obtain ⟨hc, hi, hu, hl, hr, hb⟩ := h
  exact ⟨hc, hi, hu,
    fun a ha => ⟨(hl a ha).1, Manifold.Orientation.preservesAt_neg_neg_iff.2 (hl a ha).2⟩,
    fun b hb' => ⟨(hr b hb').1, Manifold.Orientation.preservesAt_neg_neg_iff.2 (hr b hb').2⟩, hb⟩

/-- The two-sided collar of a gluing, read from the second piece to the first, is the two-sided
collar precomposed with the reflection of the line. -/
theorem seamBicollar_swap (h : IsSeamGluing I J c₁ c₂ oA oB oX j₁ j₂) :
    seamBicollar c₂ c₁ j₂ j₁ = fun p => seamBicollar c₁ c₂ j₁ j₂ (-p.1, p.2) := by
  funext ⟨s, y⟩
  rcases lt_trichotomy s 0 with hs | rfl | hs
  · have h1 : ¬ (-s ≤ 0) := by linarith
    simp [seamBicollar, hs.le, h1]
  · have e : j₁ (c₁ (Manifold.halfLineMk 0, y)) = j₂ (c₂ (Manifold.halfLineMk 0, y)) :=
      (h.2.2.1.2 _ _).2 ⟨y, rfl, rfl⟩
    simpa [seamBicollar] using e.symm
  · have h1 : ¬ (s ≤ 0) := not_le.2 hs
    have h2 : -s ≤ 0 := by linarith
    simp [seamBicollar, h1, h2]

/-- A gluing along a face may be read from the second piece to the first. -/
theorem isSeamGluing_swap (h : IsSeamGluing I J c₁ c₂ oA oB oX j₁ j₂) :
    IsSeamGluing I J c₂ c₁ oB oA oX j₂ j₁ := by
  have hsw := seamBicollar_swap h
  obtain ⟨⟨hc₁, hc₂⟩, ⟨hi₁, hi₂⟩, ⟨hu, he⟩, hl, hr, hb, hf₁, hf₂⟩ := h
  refine ⟨⟨hc₂, hc₁⟩, ⟨hi₂, hi₁⟩, ⟨(Set.union_comm _ _).trans hu, fun b a => ?_⟩, hr, hl,
    fun y => ?_, hf₂, hf₁⟩
  · rw [eq_comm, he a b]
    exact ⟨fun ⟨y, h1, h2⟩ => ⟨y, h2, h1⟩, fun ⟨y, h2, h1⟩ => ⟨y, h1, h2⟩⟩
  · let ρ : (ℝ × F) ≃ₘ^∞⟮𝓘(ℝ, ℝ).prod J, 𝓘(ℝ, ℝ).prod J⟯ (ℝ × F) :=
      (ContinuousLinearEquiv.neg ℝ (M := ℝ)).toDiffeomorph.prodCongr (Diffeomorph.refl J F ∞)
    have hρ : (fun p : ℝ × F => seamBicollar c₁ c₂ j₁ j₂ (-p.1, p.2)) =
        seamBicollar c₁ c₂ j₁ j₂ ∘ ρ := rfl
    rw [hsw, hρ]
    refine IsLocalDiffeomorphAt.comp I X (ρ.isLocalDiffeomorph (0, y)) ?_
    rw [show ρ (0, y) = ((0 : ℝ), y) from Prod.ext neg_zero rfl]
    exact hb y

end Seam

variable {m : ℕ} {M N P M' N' : ClosedOrientedManifold m}

variable {S T U : BordismB M N}

/-- The flip of the segment is that of the interval bordism, so it reverses orientation. -/
theorem reverses_segmentFlip :
    (Manifold.Orientation.icc 0 1).Reverses (Manifold.Orientation.icc 0 1) segmentFlip := by
  have e : (segmentFlip : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1) = intervalFlip :=
    funext fun u => Subtype.ext (by rw [coe_segmentFlip, coe_intervalFlip])
  rw [e]
  exact reverses_intervalFlip

/-- The flip of the segment is an involution. -/
theorem segmentFlip_segmentFlip (u : Icc (0 : ℝ) 1) : segmentFlip (segmentFlip u) = u :=
  Subtype.ext (by simp)

/-- The flip of the segment carries the collar of the end `1` of a cylinder to that of the end
`0`. -/
theorem segmentFlip_cylinderOutCollar {X : Type} (q : EuclideanHalfSpace 1 × X) :
    segmentFlip (cylinderOutCollar X q).1 = (cylinderInCollar X q).1 := by
  apply Subtype.ext
  rw [coe_segmentFlip, cylinderInCollar_fst, cylinderOutCollar_fst]
  ring

/-- The flip of the segment carries the collar of the end `0` of a cylinder to that of the end
`1`. -/
theorem segmentFlip_cylinderInCollar {X : Type} (q : EuclideanHalfSpace 1 × X) :
    segmentFlip (cylinderInCollar X q).1 = (cylinderOutCollar X q).1 := by
  apply Subtype.ext
  rw [coe_segmentFlip, cylinderInCollar_fst, cylinderOutCollar_fst]

/-- The product of the flip of the segment with an isomorphism of bordisms reverses
orientation. -/
theorem preserves_flip_prodCongr (p : CollarDiffeo S T) :
    (-((Manifold.Orientation.icc 0 1).prod S.orientation)).Preserves
      ((Manifold.Orientation.icc 0 1).prod T.orientation)
      (segmentFlip.prodCongr p.toDiffeomorph) := by
  refine Manifold.Orientation.neg_preserves_iff.2 ?_
  have h := Manifold.Orientation.Preserves.prodMap reverses_segmentFlip p.preserves
    (segmentFlip.mdifferentiable (by simp)) (p.toDiffeomorph.mdifferentiable (by simp))
  rw [Manifold.Orientation.neg_prod] at h
  exact h

/-- The reverse of the class of a mapping cylinder is that of the inverse isomorphism. -/
theorem classTimeReverse_ofDiffeo (p : CollarDiffeo S T) :
    classTimeReverse (Class.ofDiffeo p) = Class.ofDiffeo p.symm := by
  obtain ⟨ε, hε, hi⟩ := p.inCollar
  obtain ⟨δ, hδ, ho⟩ := p.outCollar
  refine Class.mk_eq_mk_iff.2 ⟨segmentFlip.prodCongr p.toDiffeomorph, preserves_flip_prodCongr p,
    min ε δ, lt_min hε hδ, fun q _ => ?_, fun q _ => ?_, fun q hq => ?_, fun q hq => ?_⟩
  · exact Prod.ext (segmentFlip_cylinderOutCollar (X := S.carrier) (q.1, p.symm q.2))
      (p.apply_symm_apply q.2)
  · exact Prod.ext (segmentFlip_cylinderInCollar (X := S.carrier) q) rfl
  · exact Prod.ext (segmentFlip_segmentFlip _)
      (hi (q.1, (cylinderDiffeomorph M q.2).2) (lt_of_lt_of_le hq (min_le_left _ _)))
  · exact Prod.ext (segmentFlip_segmentFlip _)
      (ho (q.1, (cylinderDiffeomorph N q.2).2) (lt_of_lt_of_le hq (min_le_right _ _)))

/-- The reverse of the class of a cylinder is the class of the cylinder. -/
theorem classTimeReverse_id (S : BordismB M N) : classTimeReverse (Class.id S) = Class.id S := by
  rw [← Class.ofDiffeo_refl, classTimeReverse_ofDiffeo]
  exact congrArg Class.ofDiffeo (CollarDiffeo.ext fun _ => rfl)

/-- A vertical gluing of two bordisms is, reversed, a vertical gluing of their reverses in the
other order. -/
theorem isVerticalGluing_timeReverse {W₁ : TwoBordism S T} {W₂ : TwoBordism T U}
    {X : TwoBordism S U} {j₁ : W₁.carrier → X.carrier} {j₂ : W₂.carrier → X.carrier}
    (h : IsVerticalGluing W₁ W₂ X j₁ j₂) :
    IsVerticalGluing (timeReverse W₂) (timeReverse W₁) (timeReverse X) j₂ j₁ := by
  obtain ⟨hs, hsrc, htgt, κ₁, κ₂, ε, hε, hM, hN⟩ := h
  refine ⟨isSeamGluing_neg (isSeamGluing_swap hs), htgt, hsrc, segmentFlip ∘ κ₂ ∘ segmentFlip,
    segmentFlip ∘ κ₁ ∘ segmentFlip, ε, hε, fun t u x ht => ⟨?_, ?_⟩, fun t u y ht => ⟨?_, ?_⟩⟩
  · refine (hM t (segmentFlip u) x ht).2.trans (congrArg (fun c => X.inCollar (t, c)) ?_)
    exact Prod.ext (segmentFlip_segmentFlip _).symm rfl
  · refine (hM t (segmentFlip u) x ht).1.trans (congrArg (fun c => X.inCollar (t, c)) ?_)
    exact Prod.ext (segmentFlip_segmentFlip _).symm rfl
  · refine (hN t (segmentFlip u) y ht).2.trans (congrArg (fun c => X.outCollar (t, c)) ?_)
    exact Prod.ext (segmentFlip_segmentFlip _).symm rfl
  · refine (hN t (segmentFlip u) y ht).1.trans (congrArg (fun c => X.outCollar (t, c)) ?_)
    exact Prod.ext (segmentFlip_segmentFlip _).symm rfl

/-- The reverse of a vertical composite is the composite of the reverses in the other order. -/
theorem classTimeReverse_vcomp (η : Class S T) (θ : Class T U) :
    classTimeReverse (Class.vcomp η θ) = Class.vcomp (classTimeReverse θ) (classTimeReverse η) := by
  obtain ⟨W₁, W₂, X, j₁, j₂, rfl, rfl, hX, h⟩ := Class.isVComp_vcomp η θ
  rw [← hX]
  exact Class.IsVComp.eq_vcomp
    ⟨timeReverse W₂, timeReverse W₁, timeReverse X, j₂, j₁, rfl, rfl, rfl,
      isVerticalGluing_timeReverse h⟩

variable {S' T' : BordismB N P} {A B : BordismB M P} {a₁ : S.carrier → A.carrier}
  {a₂ : S'.carrier → A.carrier} {b₁ : T.carrier → B.carrier} {b₂ : T'.carrier → B.carrier}

/-- A horizontal gluing of two bordisms is, reversed, a horizontal gluing of their reverses, for
the same two presentations in exchanged roles. -/
theorem isHorizontalGluing_timeReverse {W : TwoBordism S T} {W' : TwoBordism S' T'}
    {X : TwoBordism A B} {j : W.carrier → X.carrier} {j' : W'.carrier → X.carrier}
    (h : IsHorizontalGluing W W' X a₁ a₂ b₁ b₂ j j') :
    IsHorizontalGluing (timeReverse W) (timeReverse W') (timeReverse X) b₁ b₂ a₁ a₂ j j' := by
  obtain ⟨hA, hB, hs, ⟨εi, hεi, hin⟩, ⟨εo, hεo, hout⟩, hsrc, htgt⟩ := h
  exact ⟨hB, hA, isSeamGluing_neg (hs.comp_diffeomorph (cylinderFlip N)),
    ⟨εi, hεi, fun p hp => hin (p.1, cylinderFlip M p.2) hp⟩,
    ⟨εo, hεo, fun p hp => hout (p.1, cylinderFlip P p.2) hp⟩, htgt, hsrc⟩

/-- The reverse of a horizontal composite is the horizontal composite of the reverses. -/
theorem classTimeReverse_hcomp (hA : IsGluing S S' A a₁ a₂) (hB : IsGluing T T' B b₁ b₂)
    (η : Class S T) (θ : Class S' T') :
    classTimeReverse (Class.hcomp hA hB η θ) =
      Class.hcomp hB hA (classTimeReverse η) (classTimeReverse θ) := by
  obtain ⟨W, W', X, j, j', rfl, rfl, hX, h⟩ := Class.isHComp_hcomp hA hB η θ
  rw [← hX]
  exact Class.IsHComp.eq_hcomp ⟨timeReverse W, timeReverse W', timeReverse X, j, j', rfl, rfl, rfl,
    isHorizontalGluing_timeReverse h⟩ hB hA

/-- Reversal commutes with the horizontal composition over the gluings. -/
theorem classTimeReverse_hglue (η : Class S T) (θ : Class S' T') :
    classTimeReverse (Class.hglue η θ) = Class.hglue (classTimeReverse η) (classTimeReverse θ) :=
  classTimeReverse_hcomp _ _ η θ

/-- The reflections of the cylinders over two summands are that over their disjoint union. -/
theorem cylinderSumDiffeomorph_cylinderFlip (c : (BordismB.cylinder (M.sum M')).carrier) :
    cylinderSumDiffeomorph M M' (cylinderFlip (M.sum M') c) =
      Sum.map (cylinderFlip M) (cylinderFlip M') (cylinderSumDiffeomorph M M' c) := by
  obtain ⟨⟨u, x⟩, rfl⟩ := (cylinderDiffeomorph (M.sum M')).symm.surjective c
  rcases x with x | x <;> rfl

variable {S₂ T₂ : BordismB M' N'}

/-- The reverse of a disjoint union is equivalent to the disjoint union of the reverses. -/
theorem timeReverse_sum_equiv (W : TwoBordism S T) (W' : TwoBordism S₂ T₂) :
    (timeReverse (W.sum W')).Equiv ((timeReverse W).sum (timeReverse W')) := by
  refine ⟨Diffeomorph.refl _ _ _, ?_, 1, one_pos, fun _ _ => rfl, fun _ _ => rfl,
    fun p _ => ?_, fun p _ => ?_⟩
  · change (-(W.orientation.sum W'.orientation)).Preserves
      ((-W.orientation).sum (-W'.orientation)) _
    rw [Manifold.Orientation.neg_sum]
    exact Manifold.Orientation.Preserves.id _
  · change Manifold.sumCollar W.inCollar W'.inCollar
        (p.1, cylinderSumDiffeomorph M M' (cylinderFlip (M.sum M') p.2)) =
      Manifold.sumCollar (timeReverse W).inCollar (timeReverse W').inCollar
        (p.1, cylinderSumDiffeomorph M M' p.2)
    rw [cylinderSumDiffeomorph_cylinderFlip]
    rcases cylinderSumDiffeomorph M M' p.2 with c | c <;> rfl
  · change Manifold.sumCollar W.outCollar W'.outCollar
        (p.1, cylinderSumDiffeomorph N N' (cylinderFlip (N.sum N') p.2)) =
      Manifold.sumCollar (timeReverse W).outCollar (timeReverse W').outCollar
        (p.1, cylinderSumDiffeomorph N N' p.2)
    rw [cylinderSumDiffeomorph_cylinderFlip]
    rcases cylinderSumDiffeomorph N N' p.2 with c | c <;> rfl

/-- Reversal commutes with the disjoint union of classes. -/
theorem classTimeReverse_sum (η : Class S T) (θ : Class S₂ T₂) :
    classTimeReverse (Class.sum η θ) = Class.sum (classTimeReverse η) (classTimeReverse θ) := by
  obtain ⟨W, rfl⟩ := Class.exists_rep η
  obtain ⟨W', rfl⟩ := Class.exists_rep θ
  exact Class.mk_eq_mk_iff.2 (timeReverse_sum_equiv W W')

end BordismPresentation
