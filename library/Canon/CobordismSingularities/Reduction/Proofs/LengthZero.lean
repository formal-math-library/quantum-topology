import Canon.CobordismSingularities.Datum
import Canon.Lemmas.CobordismSingularities.LengthZero
import Canon.Lemmas.HigherCat.WeakEquivalence

/-!
# Data of length zero with one label

The bordisms of a datum of length `0` with one label are the framed bordisms: labelling every
point by the label is an isomorphism of `Γ`-objects, simplex by simplex.  So, if the inclusion of
the shorter datum is a weak equivalence whenever there are no labels of the greatest codimension,
the framed bordisms are levelwise equivalent to the bordisms of every datum with one regular label
and no singular labels.
-/

open CategoryTheory Bundle HigherBord

namespace CobordismSingularities.SingularityDatum

variable {n m l : ℕ} {K : Fin n → ℕ}

/-- Labelling the points of graphs of framed bordisms is injective. -/
theorem labelGraph_injective (X : SingularityDatum n 0) (x : X.Label 0) :
    Function.Injective (X.labelGraph x (l := l)) := fun z z' h => by
  obtain ⟨z₁, ⟨a, v⟩⟩ := z
  obtain ⟨z₁', ⟨a', v'⟩⟩ := z'
  obtain ⟨rfl, h₂⟩ := Prod.mk.inj h
  obtain rfl : v = v' := congrArg (fun w => w.snd) h₂
  rfl

/-- When `x` is the only label, every tuple of bordisms of length `0` is, in exactly one way, a
tuple of framed bordisms with the label `x`. -/
theorem bijective_ofFramedTuple (X : SingularityDatum n 0) [Subsingleton (X.Label 0)]
    (x : X.Label 0) : Function.Bijective (X.ofFramedTuple x (m := m) (K := K) (l := l)) := by
  refine ⟨fun p p' h => Subtype.ext (Prod.ext ?_ (funext fun β => ?_)), fun q => ?_⟩
  · exact congrArg (fun q : X.toShape.Tuple m K l => q.1.1) h
  · exact (labelGraph_injective X x).image_injective
      (congrArg (fun q : X.toShape.Tuple m K l => q.1.2 0 β) h)
  · obtain ⟨p, hI, hG⟩ := relabel_isStratum (n := n) (j := 0) (L := X.Label 0)
      ((SingularityShape.isTuple_zero_iff _ _ _).1 q.2)
    refine ⟨p, Subtype.ext (Prod.ext hI (funext fun i => funext fun β => ?_))⟩
    obtain rfl : i = 0 := Fin.eq_zero i
    change X.labelGraph x '' p.1.2 β = q.1.2 0 β
    rw [hG β, Set.image_image]
    refine (Set.image_congr fun z _ => ?_).trans (Set.image_id _)
    obtain ⟨z₁, ⟨⟨a⟩, v⟩⟩ := z
    obtain rfl := Subsingleton.elim a x
    rfl

/-- The framed bordisms are the bordisms of a datum of length `0` with one label. -/
theorem isIso_ofFramed (X : SingularityDatum n 0) [Subsingleton (X.Label 0)] (x : X.Label 0) :
    IsIso (X.ofFramed x) := by
  have (m : HigherCat.SegalGamma) (K : (Fin n → SimplexCategory)ᵒᵖ) (L : SimplexCategoryᵒᵖ) :
      IsIso ((((X.ofFramed x).app m).app K).app L) :=
    (isIso_iff_bijective _).2 (bijective_ofFramedTuple X x)
  have (m : HigherCat.SegalGamma) (K : (Fin n → SimplexCategory)ᵒᵖ) :
      IsIso (((X.ofFramed x).app m).app K) := NatIso.isIso_of_isIso_app _
  have (m : HigherCat.SegalGamma) : IsIso ((X.ofFramed x).app m) := NatIso.isIso_of_isIso_app _
  exact NatIso.isIso_of_isIso_app _

/-- If forgetting an empty greatest codimension is a weak equivalence at every level, then the
inclusion of the framed bordisms in those of a datum with one regular label and no singular
labels is a weak equivalence at every level. -/
theorem isWeakEquivalence_baseInclusion_of
    (hincl : ∀ {k : ℕ} (Y : SingularityDatum n (k + 1)), IsEmpty (Y.Label (Fin.last (k + 1))) →
      ∀ m K, HigherCat.IsWeakEquivalence ((Y.inclusion.app m).app K)) :
    ∀ {k : ℕ} (X : SingularityDatum n k) (_ : Subsingleton (X.Label 0))
      (_ : ∀ i : Fin k, IsEmpty (X.Label i.succ)) (x : X.Label 0) (m : HigherCat.SegalGamma)
      (K : (Fin n → SimplexCategory)ᵒᵖ),
      HigherCat.IsWeakEquivalence (((X.baseInclusion x).app m).app K) := by
  intro k
  induction k with
  | zero =>
    intro X _ _ x m K
    have := isIso_ofFramed X x
    change HigherCat.IsWeakEquivalence (((X.ofFramed x).app m).app K)
    exact HigherCat.isWeakEquivalence_of_isIso _
  | succ k ih =>
    intro X h₀ h x m K
    change HigherCat.IsWeakEquivalence
      (((X.below.baseInclusion x).app m).app K ≫ (X.inclusion.app m).app K)
    exact (ih X.below h₀ (fun i => h i.castSucc) x m K).comp
      (hincl X (h (Fin.last k)) m K)

end CobordismSingularities.SingularityDatum
