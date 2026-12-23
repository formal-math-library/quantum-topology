import Canon.CobordismLow.Framed.VerticalComposite
import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.ForgetBordism
import Canon.Lemmas.CobordismLow.FramedDiffeo
import Canon.Lemmas.CobordismLow.FramingHomotopy
import Canon.Lemmas.CobordismLow.Pushforward
import Canon.Lemmas.CobordismLow.CircleLift
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Separation.Lemmas
import Canon.Lemmas.CobordismLow.SubmanifoldPaths

/-!
# 2-bordisms over arcs are determined by their orientation

If every point of a height-invariant framed surface can be joined at its height to points of
arbitrarily early or late time, the surface consists of products of lines with arcs and has no
product of a line with a circle. A framing of such a surface which is the given one outside a box
is then isotopic to it. Hence a framed surface that is diffeomorphic to it with orientation,
relative to the outside of a box, is equivalent to it.

## Main definitions

* `CobordismLow.FramedSurface.ReachesEnds`: the condition on the height-invariant surface.

## Main results

* `CobordismLow.FramedSurface.isEquivalent_of_isDiffeomorphicRel`.
* `CobordismLow.FramedTwoBordism.isEquivalent_id_of_oriented`: a 2-bordism over arcs with the
  orientation of the cylinder is equivalent to the cylinder.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace CobordismLow

namespace FramedSurface

/-- Every point is joined, at its height, to points arbitrarily early or late in time. -/
def ReachesEnds (S : FramedSurface) : Prop :=
  ∀ p ∈ S.carrier, ∀ R : ℝ, ∃ C : Set SurfaceSpace, IsPreconnected C ∧ C ⊆ S.carrier ∧ p ∈ C ∧
    (∀ q ∈ C, q.1 = p.1) ∧ ∃ q ∈ C, R < |q.2.1|

/-- A surface diffeomorphic with orientation, relative to the outside of a box, to a
height-invariant surface that reaches its ends, and equal to it outside a box, is equivalent to
it. -/
theorem isEquivalent_of_isDiffeomorphicRel {S T : FramedSurface} (hT : T.IsHeightInvariant)
    (hreach : T.ReachesEnds) {R : ℝ}
    (h : Canon.SignedSubmanifold.IsDiffeomorphicRel (Canon.TwoBordism.exterior R) S.orientation
      T.orientation)
    (hout : AgreeOn (Canon.TwoBordism.exterior R) S T) : S.IsEquivalent T := by
  obtain ⟨f, g, hf, hg, hgf, hfg, hfix, hfix'⟩ := h
  set K : Set (ℝ × ℝ) := Icc (-R) R ×ˢ Icc (-R) R
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hext : ∀ p : SurfaceSpace, heightTime p ∉ K ↔ p ∈ Canon.TwoBordism.exterior R := fun p ↦ by
    change ¬(p.1 ∈ Icc (-R) R ∧ p.2.1 ∈ Icc (-R) R) ↔ R < |p.1| ∨ R < |p.2.1|
    simp only [mem_Icc, ← abs_le, not_and_or, not_le]
  have hfS : ∀ p ∈ S.carrier, heightTime p ∉ K → f p = p := fun p hp hpK ↦
    hfix ⟨hp, (hext p).1 hpK⟩
  have hgT : ∀ p ∈ T.carrier, heightTime p ∉ K → g p = p := fun p hp hpK ↦
    hfix' ⟨hp, (hext p).1 hpK⟩
  set P := S.pushforward T.isSubmanifold hf.1 hg.1 ⟨hgf, hfg⟩ hf.2.1 hg.2.1
  refine (isEquivalent_pushforward T.isSubmanifold hf.1 hg.1 ⟨hgf, hfg⟩ hf.2.1 hg.2.1 hK hfS
    hgT).trans ?_
  refine isEquivalent_of_framingsIsotopic hK rfl ?_
  have hPT : ∀ p ∈ T.carrier, heightTime p ∉ K → P.frame p = T.frame p := fun p _ hpK ↦
    ((agreeOn_pushforward T.isSubmanifold hf.1 hg.1 ⟨hgf, hfg⟩ hf.2.1 hg.2.1 hK.isClosed hfS
      hgT p hpK).2).trans
      (hout p ((hext p).1 hpK)).2
  have hone : ∀ p ∈ T.carrier, heightTime p ∉ K → changeMatrix T P p = one2 := fun p hp hpK ↦
    changeMatrix_eq_one2 (hPT p hp hpK).symm
  have hc : T.carrier = P.carrier := rfl
  have hdet : ∀ p ∈ T.carrier, 0 < det2 (changeMatrix T P p) := fun p hp ↦ by
    obtain ⟨C, hC, hCT, hpC, -, q, hqC, hq⟩ := hreach p hp R
    refine det2_changeMatrix_pos hc hC hCT hpC hqC ?_
    rw [hone q (hCT hqC) ((hext q).2 (Or.inr hq))]
    simp [det2, one2]
  have hinv : ∀ {p : SurfaceSpace}, p ∈ T.carrier → ∀ s : ℝ, (s, p.2) ∈ T.carrier := fun {p} hp s ↦
    (hT.mem_iff s p).1 hp
  set θ := changeDirection hc
  have hθ : ∀ p : T.carrier, heightTime (p : SurfaceSpace) ∉ K → θ p = 1 := fun p hp ↦ by
    change rowDirection (changeMatrix T P p) = 1
    rw [hone p p.2 hp, rowDirection_one2]
  set A : Set T.carrier := {p | R < (p : SurfaceSpace).1 ∨ R < |(p : SurfaceSpace).2.1|}
  let h' : unitInterval × T.carrier → ℝ := fun x ↦
    (1 - (x.1 : ℝ)) * max (R + 1) (x.2 : SurfaceSpace).1 + (x.1 : ℝ) * (x.2 : SurfaceSpace).1
  let H : C(unitInterval × T.carrier, Circle) :=
    θ.comp ⟨fun x ↦ ⟨(h' x, (x.2 : SurfaceSpace).2), hinv x.2.2 _⟩, by
      apply Continuous.subtype_mk
      fun_prop⟩
  have htop : ∀ p : T.carrier, R < |h' (0, p)| := fun p ↦ by
    simp only [h', Icc.coe_zero, sub_zero, one_mul, zero_mul, add_zero]
    exact lt_abs.2 (Or.inl (lt_of_lt_of_le (lt_add_one R) (le_max_left _ _)))
  have hkeep : ∀ (t : unitInterval), ∀ p ∈ A,
      R < |h' (t, p)| ∨ R < |(p : SurfaceSpace).2.1| := by
    rintro t p (hp | hp)
    · refine Or.inl (lt_abs.2 (Or.inl ?_))
      have hm : R < max (R + 1) (p : SurfaceSpace).1 :=
        lt_of_lt_of_le hp (le_max_right _ _)
      exact convex_Ioi R hm hp (sub_nonneg.2 t.2.2) t.2.1 (sub_add_cancel _ _)
    · exact Or.inr hp
  obtain ⟨φ, hφ, hφA⟩ := exists_circleLift_of_homotopy θ (A := A) H
    (fun p ↦ hθ _ ((hext _).2 (Or.inl (htop p))))
    (fun p ↦ congrArg θ (Subtype.ext (Prod.ext (by simp [h']) rfl)))
    (fun t p hp ↦ hθ _ ((hext _).2 (hkeep t p hp)))
  refine framingsIsotopic_of_lift hc hdet hPT φ hφ fun p hp ↦ ?_
  by_cases hpA : p ∈ A
  · exact hφA p hpA
  have hp1 : R < |(p : SurfaceSpace).1| := ((hext _).1 hp).resolve_right fun h ↦ hpA (Or.inr h)
  obtain ⟨C, hC, hCT, hpC, hCs, q, hqC, hq⟩ := hreach p p.2 R
  let C' : Set T.carrier := (↑) ⁻¹' C
  have hC' : IsPreconnected C' := (Topology.IsInducing.subtypeVal.isPreconnected_image).1
    (by rwa [Subtype.image_preimage_coe, inter_eq_right.2 hCT])
  have hval : ∀ c ∈ C', ∃ n : ℤ, (n : ℝ) * (2 * Real.pi) = φ c := fun c hc' ↦ by
    have h1 : Circle.exp (φ c) = 1 := (hφ c).trans
      (hθ c ((hext _).2 (Or.inl (by rwa [hCs _ hc']))))
    obtain ⟨n, hn⟩ := Circle.exp_eq_one.mp h1
    exact ⟨n, hn.symm⟩
  have hconst := (Set.countable_range fun n : ℤ ↦ (n : ℝ) * (2 * Real.pi)).isTotallyDisconnected
    (φ '' C') (by rintro _ ⟨c, hc', rfl⟩; exact hval c hc')
    (hC'.image φ φ.continuous.continuousOn)
    (mem_image_of_mem φ (show (⟨q, hCT hqC⟩ : T.carrier) ∈ C' from hqC))
    (mem_image_of_mem φ (show p ∈ C' from hpC))
  rw [← hconst]
  exact hφA _ (Or.inr hq)

end FramedSurface

open FramedSurface

namespace FramedTwoBordism

variable {X Y : FramedPoints} {M : FramedBordism X Y}

/-- A 2-bordism from a framed bordism to itself is that bordism outside a box. -/
theorem exists_agreeOn_exterior (S : FramedTwoBordism M M) :
    ∃ R, ∀ R' ≥ R, AgreeOn (Canon.TwoBordism.exterior R') S.toSurface M.toSurface := by
  obtain ⟨a, ha⟩ := S.exists_bottom
  obtain ⟨b, hb⟩ := S.exists_top
  obtain ⟨δ, hδ, hl⟩ := S.exists_left
  obtain ⟨T, hr⟩ := S.exists_right
  obtain ⟨ε, hε, hX, hY⟩ := M.exists_collar
  refine ⟨|a| + |b| + |T| + M.length, fun R' hR' q hq ↦ ?_⟩
  have := abs_nonneg a; have := abs_nonneg b; have := abs_nonneg T
  have := M.length_nonneg
  rcases hq with hq | hq <;> rcases lt_abs.1 hq with hq | hq
  · exact hb q (show b < q.1 by linarith [le_abs_self b])
  · exact ha q (show q.1 < a by linarith [neg_abs_le a])
  · exact ⟨((hr q (show T < q.2.1 by linarith [le_abs_self T])).1.trans
        (hY q (show M.length - ε < q.2.1 by linarith)).1.symm),
      (hr q (show T < q.2.1 by linarith [le_abs_self T])).2.trans
        (hY q (show M.length - ε < q.2.1 by linarith)).2.symm⟩
  · exact ⟨((hl q (show q.2.1 < δ by linarith)).1.trans (hX q (show q.2.1 < ε by linarith)).1.symm),
      (hl q (show q.2.1 < δ by linarith)).2.trans (hX q (show q.2.1 < ε by linarith)).2.symm⟩

/-- A 2-bordism from a framed bordism made of arcs to itself whose oriented 2-bordism is
equivalent to the cylinder is equivalent to the cylinder. -/
theorem isEquivalent_id_of_oriented (hM : M.toSurface.ReachesEnds) (S : FramedTwoBordism M M)
    (h : S.oriented.IsEquivalent (Canon.TwoBordism.id M.oriented)) :
    S.IsEquivalent (FramedTwoBordism.id M) := by
  obtain ⟨R₁, f, g, h⟩ := h
  obtain ⟨R₂, hR₂⟩ := S.exists_agreeOn_exterior
  set R := max R₁ R₂
  have hmono := Canon.TwoBordism.exterior_anti (le_max_left R₁ R₂)
  refine isEquivalent_of_isDiffeomorphicRel M.isHeightInvariant hM (R := R) ?_
    (hR₂ R (le_max_right _ _))
  change Canon.SignedSubmanifold.IsDiffeomorphicRel _ S.toSurface.orientation
    M.toSurface.orientation
  rw [← M.cylinder_oriented]
  exact Canon.SignedSubmanifold.IsDiffeomorphicRel.mono ⟨f, g, h⟩ hmono

end FramedTwoBordism

end CobordismLow
