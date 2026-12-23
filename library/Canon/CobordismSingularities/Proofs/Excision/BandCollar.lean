import Canon.CobordismSingularities.Proofs.Excision.BandLift
import Canon.CobordismSingularities.Proofs.Excision.CollarSqueeze
import Canon.CobordismSingularities.Proofs.Excision.Product
import Canon.CobordismProgram.Retract.Proofs.Formal.Collapse

/-!
# Forgetting the band of the collar parts

A configuration with the fixed band inside the set of a label is a collar part with top radial
below one, and each of these carries one such band.  As squeezing takes all collar parts into the
band, forgetting the band is an equivalence from the configurations inside the set of a label to
the collar parts at it, and from those also off the deepest stratum to the lower collar parts.

## Main results

* `CobordismSingularities.Excision.IsBand.weight_eq`: the weights inside the set of a label.
* `CobordismSingularities.Excision.isEquivFor_forget_bandUpper`: the collar parts.
* `CobordismSingularities.Excision.isEquivFor_forget_bandLower_inter_bandUpper`: the lower ones.
-/

open CategoryTheory Simplicial Opposite Set Canon Canon.Bordism HigherCat CobordismLow.Local
open CobordismLow.Opens (fieldBord value)
open CobordismLow.Generic (atParam)
open CobordismProgram.Retract (IsEquivFor)

noncomputable section

namespace CobordismSingularities.Excision

open CobordismLow

/-- A map which is a bijection from a subdiagram onto a smaller one is an equivalence into a
larger one when the inclusion of the smaller is one. -/
theorem isEquivFor_restrictMap_of_bijective {N : ℕ}
    {C : HigherCat.SegalGamma ⥤ NUpleSimplicialSpace.{0} N} (hC : IsTarget C) {F G : Diagram N}
    {φ : F ⟶ G} {s : Sub F} {t t' : Sub G} (ht : Sub.MapsInto φ s t) (hle : t ≤ t')
    (hinj : ∀ {d : Index N} {L : SimplexCategoryᵒᵖ} {y y' : (F.obj d).obj L}, s.Mem y → s.Mem y' →
      (φ.app d).app L y = (φ.app d).app L y' → y = y')
    (hsurj : ∀ {d : Index N} {L : SimplexCategoryᵒᵖ} (z : (G.obj d).obj L), t.Mem z →
      ∃ y, s.Mem y ∧ (φ.app d).app L y = z)
    (he : IsEquivFor C (Sub.homOfLE hle)) (h : Sub.MapsInto φ s t') :
    IsEquivFor C (Sub.restrictMap φ s t' h) := by
  have : IsIso (Sub.restrictMap φ s t ht) :=
    Sub.isIso_lift (s.ι ≫ φ) t (fun z ↦ ht z.1 z.2) (fun {_ _} y y' e ↦
      Subtype.ext (hinj y.2 y'.2 e))
      fun z hz ↦ let ⟨y, hy, e⟩ := hsurj z hz; ⟨⟨y, hy⟩, e⟩
  have e : Sub.restrictMap φ s t' h = Sub.restrictMap φ s t ht ≫ Sub.homOfLE hle :=
    (cancel_mono t'.ι).1 rfl
  rw [e]
  exact (IsEquivFor.of_isLocal (isLocal_of_isIso _) hC).comp he

variable {n k : ℕ} {X : SingularityShape n (k + 1)} {m : ℕ} {K : Fin n → ℕ} {a : SimplexCategory}
  {σ : StructuredFamily (fieldStructure (bandType X)) m K a}

/-- **The weights inside the set of a label.** A point of a configuration with the band inside the
set of a label has the weights of the label and lies within the band or on the top stratum. -/
theorem IsBand.weight_eq (hσ : IsBand σ) {x : X.Label (Fin.last k).succ} (p : σ.family.total)
    (h : (p.1.1, value σ p) ∈ bandUpper X x) :
    (value σ p).2 = collarWeight x p.1 (value σ p).1 ∧
      (p.1.1, (value σ p).1) ∈ narrowSet X := by
  rcases h with h | ⟨hk, hpos⟩
  · have hk : k < codim (value σ p).1 := by
      simp [codim, show (value σ p).1.1.ofTopology = ⟨(Fin.last k).succ, x⟩ from h]
    exact ⟨(hσ.off p (Or.inl hk)).trans (if_neg (not_le.2 hk)).symm, Or.inl hk⟩
  have hpos' : 0 < (value σ p).2 x := hpos
  have hr : |coordPart n p.1.1.1 0| < 1 := not_le.1 fun hr ↦ by
    simp [hσ.off p (Or.inr hr)] at hpos'
  obtain ⟨y, f, -, hall, -⟩ := hσ.product p hk hr.le
  have hband := (hall p rfl hk).2
  obtain rfl : x = y := by
    by_contra hne
    simp [hband, bandWeight, indicator_of_notMem (show x ∉ ({y} : Set _) from hne)] at hpos'
  exact ⟨hband.trans (if_pos (c := codim (value σ p).1 ≤ k) hk).symm, Or.inr hr⟩

variable (X) (x : X.Label (Fin.last k).succ)

/-- The configurations with band inside the set of a label. -/
def upperBand : Sub (fieldBord (bandType X)) :=
  valueSetSub (D := bandType X) (bandUpper X x) (isOpen_bandUpper X x) (bandSub X)

/-- The configurations with band inside the lower set. -/
def lowerBand : Sub (fieldBord (bandType X)) :=
  valueSetSub (D := bandType X) (bandLower X) (isOpen_bandLower X) (bandSub X)

variable {X x}

/-- Forgetting the band, a member inside the set of a label has points within the band only. -/
theorem forget_mem_narrowPart {d : Index n} {L : SimplexCategoryᵒᵖ}
    {y : ((fieldBord (bandType X)).obj d).obj L} (hy : (upperBand X x).Mem y) :
    (narrowPart X (collarPartSub X x)).Mem
      (((forgetWeight (configType X) (BandWeight X)).app d).app L y) :=
  ⟨fun p ↦ ((IsBand.of_atParam ((mem_bandSub_iff y).1 hy.2).1).weight_eq p (hy.1 p)).2,
    forget_mem_collarPartSub y hy⟩

/-- Members inside the set of a label are determined by the configurations under them. -/
theorem forget_injective {d : Index n} {L : SimplexCategoryᵒᵖ}
    {y y' : ((fieldBord (bandType X)).obj d).obj L} (hy : (upperBand X x).Mem y)
    (hy' : (upperBand X x).Mem y')
    (e : ((forgetWeight (configType X) (BandWeight X)).app d).app L y =
      ((forgetWeight (configType X) (BandWeight X)).app d).app L y') : y = y' := by
  refine StructuredFamily.eq_of_value_eq (congrArg Sigma.fst e :) fun p hp hp' ↦ ?_
  have h₁ := ((IsBand.of_atParam ((mem_bandSub_iff y).1 hy.2).1).weight_eq ⟨p, hp⟩
    (hy.1 ⟨p, hp⟩)).1
  have h₂ := ((IsBand.of_atParam ((mem_bandSub_iff y').1 hy'.2).1).weight_eq ⟨p, hp'⟩
    (hy'.1 ⟨p, hp'⟩)).1
  have hv := StructuredFamily.value_congr e hp hp'
  exact Prod.ext hv (h₁.trans ((congrArg (collarWeight x p) hv).trans h₂.symm))

variable (hk : k < n) (hx : X.IsLink (Fin.last k) x)

include hk hx in
/-- A narrow collar part carries a band inside the set of its label. -/
theorem exists_upperBand_lift {d : Index n} {L : SimplexCategoryᵒᵖ}
    {z : ((fieldBord (configType X)).obj d).obj L}
    (hz : (narrowPart X (collarPartSub X x)).Mem z) :
    ∃ y, (upperBand X x).Mem y ∧
      ((forgetWeight (configType X) (BandWeight X)).app d).app L y = z := by
  let z' : StructuredFamily (fieldStructure (configType X)) _ _ _ := z
  let y : ((fieldBord (bandType X)).obj d).obj L := bandLift x z'
  refine ⟨y, ⟨fun p ↦ ?_, (mem_bandSub_iff y).2 ⟨fun s ↦ ?_, hz.2.1⟩⟩, rfl⟩
  · rcases lt_or_ge k (codim (value z' p)) with hc | hc
    · obtain ⟨β, hβ⟩ := mem_iUnion.1 p.2
      exact Or.inl ((hz.2.2 β).1 _ ⟨p.1, hβ, rfl⟩ hc)
    · refine Or.inr ⟨hc, ?_⟩
      show 0 < collarWeight x p.1 (value z' p) x
      rw [show collarWeight x p.1 (value z' p) = bandWeight x |coordPart n p.1.1.1 0| from
        if_pos hc, bandWeight, Set.indicator_of_mem (mem_singleton x)]
      rcases hz.1 p with h | h
      · exact absurd hc (not_le.2 h)
      · exact lt_max_of_lt_left (sub_pos.2 (h : |coordPart n p.1.1.1 0| < 1))
  · exact (isBand_bandLift hk hx hz.2.1 hz.2.2).of_restriction
      (isPartRestriction_pullField (bandLift x z') (ContinuousMap.const _ s))

/-- A collar part without top stratum is off the wall. -/
theorem coord_ne_zero_of_collar {d : Index n} {L : SimplexCategoryᵒᵖ}
    {z : ((fieldBord (configType X)).obj d).obj L} (hz : (lowerSub X).Mem z)
    (p : (StructuredFamily.family
      (z : StructuredFamily (fieldStructure (configType X)) _ _ _)).total) :
    coordPart n p.1.1.1 0 ≠ 0 := fun h0 ↦ by
  let z' : StructuredFamily (fieldStructure (configType X)) _ _ _ := z
  obtain ⟨β, hβ⟩ := mem_iUnion.1 p.2
  obtain ⟨O, -, hO, c, hc₀, hiff⟩ := (hz.1 β).collar (Fin.last k) (timeParam p.1)
    ((z'.family.isBordismFamily β).mem_box _ hβ)
  have hk' : codim (value z' p) ≤ k := hz.2 p
  have hrad : radialCoord (k + 1) (Fin.last k : ℕ) = 0 := Nat.sub_self _
  have hlt : foldedCoord p.1.1.1 (value z' p) (radialCoord (k + 1) (Fin.last k : ℕ)) < c := by
    rw [hrad]
    show fold _ (coordPart n p.1.1.1) 0 < c
    simp [fold, h0, hc₀]
  obtain ⟨zS, ⟨q, hq, rfl⟩, y, hy, -⟩ :=
    (hiff _ hO (hk'.trans (Fin.val_last k).ge) hlt).1 ⟨p.1, hβ, rfl⟩
  have hq' : codim (value z' ⟨q, z'.family.mem_total_of_mem_part hq⟩) ≤ k := hz.2 _
  have hy' : (value z' ⟨q, z'.family.mem_total_of_mem_part hq⟩).1.ofTopology =
      ⟨(Fin.last k).succ, y⟩ := hy
  simp [codim, hy'] at hq'

variable {C : HigherCat.SegalGamma ⥤ NUpleSimplicialSpace.{0} n} (hC : IsTarget C)

include hC hk hx in
/-- **Forgetting the band of the collar parts** is an equivalence. -/
theorem isEquivFor_forget_bandUpper
    (hV : Sub.MapsInto (forgetWeight (configType X) (BandWeight X)) (upperBand X x)
      (collarPartSub X x)) :
    IsEquivFor C (Sub.restrictMap (forgetWeight (configType X) (BandWeight X)) (upperBand X x)
      (collarPartSub X x) hV) := by
  refine isEquivFor_restrictMap_of_bijective hC
    (fun _ h ↦ forget_mem_narrowPart h) (narrowPart_le X (collarPartSub X x)) forget_injective
    (fun z hz ↦ exists_upperBand_lift hk hx hz) (.of_isLocal (isLocal_of_levelwise fun d ↦
      (HigherCat.Bridge.isWeakEquivalence_iff _).1
        (isWeakEquivalence_narrowPart X (isBandedClass_collarPartSub X x)
          (isRestrictionClosed_collarPartSub X x)
          (fun σ h hσ ↦ ⟨IsConfig.pushField hk hσ.1 h, fun β ↦ (hσ.2 β).pushField h⟩) d)) hC) hV

include hC hk hx in
/-- **Forgetting the band of the lower collar parts** is an equivalence. -/
theorem isEquivFor_forget_bandLower_inter_bandUpper
    (hUV : Sub.MapsInto (forgetWeight (configType X) (BandWeight X))
      (Sub.inter (lowerBand X) (upperBand X x)) (Sub.inter (lowerSub X) (collarPartSub X x))) :
    IsEquivFor C (Sub.restrictMap (forgetWeight (configType X) (BandWeight X))
      (Sub.inter (lowerBand X) (upperBand X x))
      (Sub.inter (lowerSub X) (collarPartSub X x)) hUV) := by
  refine isEquivFor_restrictMap_of_bijective hC
    (φ := forgetWeight (configType X) (BandWeight X))
    (s := Sub.inter (lowerBand X) (upperBand X x))
    (t := narrowPart X (Sub.inter (lowerSub X) (collarPartSub X x)))
    (fun z h ↦ ⟨(forget_mem_narrowPart h.2).1, hUV z h⟩) (narrowPart_le X _)
    (fun hy hy' e ↦ forget_injective hy.2 hy'.2 e) (fun z hz ↦ ?_)
    (.of_isLocal (isLocal_of_levelwise fun d ↦ (HigherCat.Bridge.isWeakEquivalence_iff _).1
      (isWeakEquivalence_narrowPart X
        ((isBandedClass_lowerSub X).inter (isBandedClass_collarPartSub X x))
        (IsRestrictionClosed.inter (isRestrictionClosed_lowerSub X)
          (isRestrictionClosed_collarPartSub X x))
        (fun σ h hσ ↦ ⟨⟨IsConfig.pushField hk hσ.1.1 h, forall_codim_le_pushField hσ.1.2 h⟩,
          IsConfig.pushField hk hσ.2.1 h, fun β ↦ (hσ.2.2 β).pushField h⟩) d)) hC) hUV
  obtain ⟨y, hy, rfl⟩ := exists_upperBand_lift hk hx
    (show (narrowPart X (collarPartSub X x)).Mem z from ⟨hz.1, hz.2.2⟩)
  exact ⟨y, ⟨⟨fun p ↦ ⟨hz.2.1.2 p, coord_ne_zero_of_collar hz.2.1 p⟩, hy.2⟩, hy⟩, rfl⟩

end CobordismSingularities.Excision

end
