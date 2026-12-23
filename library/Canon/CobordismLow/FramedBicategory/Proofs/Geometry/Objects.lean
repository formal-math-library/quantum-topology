import Canon.CobordismLow.FramedBicategory.Proofs.Algebra.Presentation
import Canon.CobordismLow.Framed.DisjointUnion
import Canon.CobordismLow.Framed.Examples
import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.ForgetPoints
import Canon.Lemmas.CobordismLow.FrameLines
import Canon.CobordismLow.Framed.Relabelling

/-!
# Framed points and words in the two standard points

Turning the bases along straight lines makes each of them one of the two standard bases, and
framed points with standard bases are, up to a bijection that keeps the bases, a bracketed sum of
standard points.

## Main results

* `CobordismLow.FramedPoints.exists_isStandard_inverse_lines`: lines to standard bases.
* `CobordismLow.FramedPoints.exists_word_bijection`: standard framed points are sums of points.
-/

open Set Canon SymmetricMonoidalComputad
open Canon.Bord2.Oriented (Point)

noncomputable section

namespace CobordismLow

namespace FramedPoints

/-- The standard basis of the plane for a kind of point. -/
def standardBasis : Point → Fin 2 → ℝ × ℝ
  | .plus => ![(1, 0), (0, 1)]
  | .minus => ![(1, 0), (0, -1)]

/-- Every point has one of the two standard bases. -/
def IsStandard (X : FramedPoints) : Prop :=
  ∀ x ∈ X.carrier, ∃ p, X.frame x = standardBasis p

/-- The standard framed point of each kind. -/
def standardPoint : Point → FramedPoints
  | .plus => positive
  | .minus => negative

/-- The bracketed disjoint union named by a word. -/
def wordPoints : Word Point → FramedPoints
  | .unit => empty
  | .of p => standardPoint p
  | .tensor a b => (wordPoints a).disjUnion (wordPoints b)

/-- A standard point is the origin with the standard basis. -/
theorem standardPoint_spec (p : Point) :
    (standardPoint p).carrier = {0} ∧ (standardPoint p).frame 0 = standardBasis p := by
  cases p <;> exact ⟨rfl, if_pos rfl⟩

/-- Every framed 0-manifold is joined to one with standard bases on the same points by lines
whose composites differ from sheets by turning angles. -/
theorem exists_isStandard_inverse_lines (X : FramedPoints) :
    ∃ B : FramedPoints, B.IsStandard ∧ ∃ (M : FramedBordism B X) (N : FramedBordism X B),
      (∃ ψ, FramedBordism.IsTurningAngle (FramedBordism.cylinder B 2 zero_le_two) (M.comp N) ψ) ∧
        ∃ ψ, FramedBordism.IsTurningAngle (FramedBordism.cylinder X 2 zero_le_two) (N.comp M)
          ψ := by
  classical
  set d : Ambient → ℝ := fun u ↦ (X.frame u 0).1 * (X.frame u 1).2 -
    (X.frame u 0).2 * (X.frame u 1).1
  have hd : ∀ u ∈ X.carrier, d u ≠ 0 := fun u hu ↦ by
    simpa [d, frameDet, frameMatrix, Matrix.det_fin_two] using X.frameDet_ne_zero hu
  set p : Ambient → Point := fun u ↦ if 0 < d u then .plus else .minus
  have hb : ∀ q, LinearIndependent ℝ (standardBasis q) := fun q ↦ by
    cases q <;> exact LinearIndependent.pair_iff.2 fun s t h ↦ by simpa using Prod.ext_iff.1 h
  set B : FramedPoints :=
    { carrier := X.carrier
      frame := fun u ↦ if u ∈ X.carrier then standardBasis (p u) else 0
      linearIndependent := fun u hu ↦ by rw [if_pos hu]; exact hb _
      frame_eq_zero := fun u hu ↦ if_neg hu }
  refine ⟨B, fun u hu ↦ ⟨p u, if_pos hu⟩, exists_inverse_lines (B := B) rfl
    (C := fun u ↦ ![![(X.frame u 0).1, (if 0 < d u then 1 else -1) * (X.frame u 0).2],
      ![(X.frame u 1).1, (if 0 < d u then 1 else -1) * (X.frame u 1).2]]) (fun u hu ↦ ?_)
    fun u hu ↦ ?_⟩
  · by_cases h : 0 < d u
    · simpa [det2, h] using show 0 < (X.frame u 0).1 * (X.frame u 1).2 -
        (X.frame u 0).2 * (X.frame u 1).1 from h
    · have : d u < 0 := lt_of_le_of_ne (not_lt.1 h) (hd u hu)
      simp only [d] at this
      simp only [det2, h, if_false, Matrix.cons_val_zero, Matrix.cons_val_one]
      linarith
  · change recombine _ (if u ∈ X.carrier then standardBasis (p u) else 0) = _
    rw [if_pos hu]
    funext i
    by_cases h : 0 < d u <;> fin_cases i <;>
      simp [recombine, p, h, standardBasis, Fin.sum_univ_two]

/-- Every part of framed points with standard bases is in bijection, bases kept, with the sum
named by a word. -/
theorem exists_word_equiv (X : FramedPoints) (hX : X.IsStandard) (s : Finset Ambient)
    (hs : s ⊆ X.carrier) :
    ∃ (w : Word Point) (e : (wordPoints w).carrier ≃ s),
      ∀ x, X.frame (e x : Ambient) = (wordPoints w).frame x := by
  classical
  induction s using Finset.induction with
  | empty =>
    exact ⟨.unit, Equiv.refl _, fun x ↦ absurd x.2 (Finset.notMem_empty _)⟩
  | insert a s ha ih =>
    obtain ⟨w, e, he⟩ := ih fun x hx ↦ hs (Finset.mem_insert_of_mem hx)
    obtain ⟨p, hp⟩ := hX a (hs (Finset.mem_insert_self a s))
    obtain ⟨hc, hf⟩ := standardPoint_spec p
    have hmem : ∀ z, z ∈ ((standardPoint p).disjUnion (wordPoints w)).carrier ↔
        z = pointTag 0 0 ∨ ∃ v ∈ (wordPoints w).carrier, pointTag 1 v = z := fun z ↦ by
      simp [disjUnion, hc, pointTagEmbedding, eq_comm]
    let f : Option (wordPoints w).carrier → ((standardPoint p).disjUnion (wordPoints w)).carrier :=
        fun o ↦
      o.elim ⟨pointTag 0 0, (hmem _).2 (.inl rfl)⟩
        fun v ↦ ⟨pointTag 1 v, (hmem _).2 (.inr ⟨v, v.2, rfl⟩)⟩
    have hbij : Function.Bijective f := by
      refine ⟨?_, ?_⟩
      · rintro (_ | v) (_ | v') h <;> simp only [f, Option.elim, Subtype.mk.injEq] at h
        · rfl
        · exact absurd h (pointTag_ne zero_ne_one _ _)
        · exact absurd h (pointTag_ne one_ne_zero _ _)
        · exact congrArg some (Subtype.ext (injective_pointTag 1 h))
      · rintro ⟨z, hz⟩
        rcases (hmem z).1 hz with rfl | ⟨v, hv, rfl⟩
        · exact ⟨none, rfl⟩
        · exact ⟨some ⟨v, hv⟩, rfl⟩
    let g : ((standardPoint p).disjUnion (wordPoints w)).carrier ≃ (insert a s : Finset Ambient) :=
      (Equiv.ofBijective f hbij).symm.trans
        (e.optionCongr.trans (Finset.subtypeInsertEquivOption ha).symm)
    refine ⟨.tensor (.of p) w, g, fun x ↦ ?_⟩
    obtain ⟨o, rfl⟩ := hbij.2 x
    have hg : g (f o) = (Finset.subtypeInsertEquivOption ha).symm (o.map e) := by
      simp [g, Equiv.ofBijective_symm_apply_apply f hbij o]
    erw [hg]
    rcases o with _ | v
    · change X.frame a = ((standardPoint p).disjUnion (wordPoints w)).frame (pointTag 0 0)
      simp [disjUnion, (injective_pointTag 0).extend_apply, hp, hf,
        Function.extend_apply' _ _ _ fun ⟨v, hv⟩ ↦ pointTag_ne one_ne_zero v 0 hv]
    · change X.frame (e v : Ambient) =
        ((standardPoint p).disjUnion (wordPoints w)).frame (pointTag 1 v)
      rw [he v]
      simp [disjUnion, (injective_pointTag 1).extend_apply,
        Function.extend_apply' _ _ _ fun ⟨u, hu⟩ ↦ pointTag_ne zero_ne_one u v hu]

/-- Framed points with standard bases are in bijection with the sum named by a word. -/
theorem exists_word_bijection (X : FramedPoints) (hX : X.IsStandard) :
    ∃ w : Word Point, Nonempty ((wordPoints w).Bijection X) :=
  let ⟨w, e, he⟩ := exists_word_equiv X hX X.carrier subset_rfl
  ⟨w, ⟨⟨e, he⟩⟩⟩

end FramedPoints

end CobordismLow
