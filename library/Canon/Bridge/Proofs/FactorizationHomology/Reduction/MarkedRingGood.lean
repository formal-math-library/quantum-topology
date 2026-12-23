/-
The class of functors out of the value at the punctured plane which the shift needs.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Localisation.UniversalDetermines
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedPairDetect
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedPairValues
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedTheta
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedWriteUniversal
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.UnmarkedKanExtension

/-!
# Functors out of the value at the punctured plane

For a factorization homology of marked surfaces the values of the morphisms into the punctured plane
form a universal cocone.  A marked surface with a covering embedding into a surface without marks
has no marks, so the unions of discs without marks determine the maps of cocontinuous linear
functors out of the value at the punctured plane.  The punctured plane glued once or twice to either
argument of a cocontinuous bilinear bifunctor gives such functors.

* `FactorizationHomology.Bridge.determines_coveredTaut`: maps out of a value at a small surface.
* `determines_surfaceTaut`: the same on the unions of discs without marks.
* `nonempty_ringGood`: the class at the ring of the standard overlap.
-/

universe w

open CategoryTheory CategoryTheory.Limits Set InfinityCat InfinityCat.OperadicNerve PrTensor
  PrTensor.PrOp.Fam

noncomputable section

namespace FactorizationHomology.Bridge

open DiskFunctor MarkedPointSurface

variable {k : Type w} [Field k] {𝔾 : (Mkd2Op.{w + 1}).1 ⟶ PrOp.{w} k}
  (h : 𝔾 ≫ PrOp.proj k = (Mkd2Op.{w + 1}).2) {T₀ : Pr.{w, w, w + 1} k}

include h in
/-- A universal cocone on the marked discs over a surface determines the maps of cocontinuous
linear functors out of the value there. -/
theorem determines_coveredTaut {N : CoveredSurface.{w + 1}}
    (hu : (markedDiscsLinear h).IsUniversal (D := asPresentable (markedSingleValue h N))
      (markedTautCocone h N))
    {Φ Φ' : (markedReading 𝔾).obj ⟨coveredSingle.obj N, trivial⟩ ⥤ T₀.carrier}
    (hΦ : Canon.IsCocontinuousLinear k (oneIncl (readObj_coveredSingle h N) ⋙ Φ))
    (hΦ' : Canon.IsCocontinuousLinear k (oneIncl (readObj_coveredSingle h N) ⋙ Φ')) :
    (coveredTaut 𝔾 N).Determines Φ Φ' := by
  have := LinearStructure.hasBinaryBiproducts (asPresentable T₀)
  have : HasBinaryBiproducts T₀.carrier := this
  refine LinearStructure.determines_of_existsUnique_iso (markedShrinkSystem _ N) Φ Φ' fun ε => ?_
  obtain ⟨h₁, h₂, h₃⟩ :=
    LinearStructure.isCocontinuousLinear_biprodFunctor (asPresentable T₀) hΦ hΦ'
  exact LinearStructure.IsUniversal.existsUnique_of_conj (F := coveredReading 𝔾)
    (G := coveredTaut 𝔾 N) (E' := asPresentable T₀) (j := 𝟭 T₀.carrier) (q := 𝟭 T₀.carrier)
    (oneIncl_comp_oneEval (readObj_coveredSingle h N)) (oneEval_comp_oneIncl _) rfl rfl hu
    (Φ := biprodFunctor Φ Φ') (Φ' := biprodFunctor Φ Φ')
    (@Canon.PresentableLinearCategory.Hom.mk _ _ (asPresentable (markedSingleValue h N))
      (asPresentable T₀) (biprodFunctor (oneIncl (readObj_coveredSingle h N) ⋙ Φ)
        (oneIncl (readObj_coveredSingle h N) ⋙ Φ')) h₁ h₂ h₃)
    (@Canon.PresentableLinearCategory.Hom.mk _ _ (asPresentable (markedSingleValue h N))
      (asPresentable T₀) (biprodFunctor (oneIncl (readObj_coveredSingle h N) ⋙ Φ)
        (oneIncl (readObj_coveredSingle h N) ⋙ Φ')) h₁ h₂ h₃) rfl rfl ε

/-- A marked surface with a covering embedding into a surface without marks has no marks. -/
theorem marks_eq_empty_of_hom {X : CoveredSurface.{w + 1}} {S : Surface.{w + 1} false}
    (f : X ⟶ unmarkedCovered.obj S) : X.marked.marks = ∅ :=
  Finset.eq_empty_of_forall_notMem fun p hp => Finset.notMem_empty _ ((f.1.2 p).2 hp)

variable (S : Surface.{w + 1} false)
  {Φ Φ' : (markedReading 𝔾).obj ⟨unmarkedOne.obj S, trivial⟩ ⥤ T₀.carrier}

/-- A map on the unions of discs without marks gives one on the marked discs. -/
theorem exists_coveredHom (u : ((surfaceTaut (𝔾 := 𝔾) S).postcomp Φ).cocone ⟶
      ((surfaceTaut S).postcomp Φ').cocone) :
    ∃ v : ((coveredTaut 𝔾 (unmarkedCovered.obj S)).postcomp Φ).cocone ⟶
        ((coveredTaut 𝔾 (unmarkedCovered.obj S)).postcomp Φ').cocone,
      ∀ (U : {U : Surface.{w + 1} false // U.IsDiskUnion false}) (f : U.1 ⟶ S) y,
        (v.app ⟨unmarkedCovered.obj U.1, (isDiskUnion_unmarked_iff U.1).2 U.2⟩
          (unmarkedCovered.map f)).app y = (u.app U f).app y := by
  let app : ∀ (D : {D : CoveredSurface.{w + 1} // IsMarkedDiscs D})
      (f : D.1 ⟶ unmarkedCovered.obj S),
      ((coveredTaut 𝔾 (unmarkedCovered.obj S)).postcomp Φ).cocone.leg D f ⟶
        ((coveredTaut 𝔾 (unmarkedCovered.obj S)).postcomp Φ').cocone.leg D f := by
    rintro ⟨⟨U, m, hm⟩, hD⟩ f
    obtain rfl : m = ∅ := marks_eq_empty_of_hom f
    exact u.app ⟨U, (isDiskUnion_unmarked_iff U).1 hD⟩ f.1.1
  refine ⟨⟨app, ?_⟩, fun U f y => rfl⟩
  rintro ⟨⟨U, m, hm⟩, hD⟩ ⟨⟨U', m', hm'⟩, hD'⟩ a f' f hw
  obtain rfl : m' = ∅ := marks_eq_empty_of_hom f'
  obtain rfl : m = ∅ := marks_eq_empty_of_hom f
  exact u.comm (D := ⟨U, (isDiskUnion_unmarked_iff U).1 hD⟩)
    (D' := ⟨U', (isDiskUnion_unmarked_iff U').1 hD'⟩) a.1.1 f'.1.1 f.1.1
    (congrArg CoveredSurface.toSurfaceHom hw)

include h in
/-- The unions of discs without marks of a small surface determine the maps of cocontinuous linear
functors out of the value there. -/
theorem determines_surfaceTaut
    (hFH : IsMarkedSurfaceFactorizationHomology.{w + 1, w} (PrOp.proj k) 𝔾)
    [Small.{w} S]
    (hΦ : Canon.IsCocontinuousLinear k
      (oneIncl (readObj_coveredSingle h (unmarkedCovered.obj S)) ⋙ Φ))
    (hΦ' : Canon.IsCocontinuousLinear k
      (oneIncl (readObj_coveredSingle h (unmarkedCovered.obj S)) ⋙ Φ')) :
    (surfaceTaut S).Determines Φ Φ' := fun u => by
  have hdet := determines_coveredTaut h
    (isUniversal_markedTautCocone_of_isFactorizationHomology h hFH
      (N := unmarkedCovered.obj S) (inferInstanceAs (Small.{w} S))) hΦ hΦ'
  obtain ⟨v, hv⟩ := exists_coveredHom S u
  obtain ⟨θ, hθ, -⟩ := hdet v
  refine ⟨θ, fun U f x => ?_, fun θ' hθ' => ?_⟩
  · exact (hθ ⟨unmarkedCovered.obj U.1, (isDiskUnion_unmarked_iff U.1).2 U.2⟩
      (unmarkedCovered.map f) x).trans (hv U f x)
  · obtain ⟨_, -, hu⟩ := hdet v
    refine (hu θ' ?_).trans (hu θ hθ).symm
    rintro ⟨⟨U, m, hm⟩, hD⟩ f x
    obtain rfl : m = ∅ := marks_eq_empty_of_hom f
    exact (hθ' ⟨U, (isDiskUnion_unmarked_iff U).1 hD⟩ f.1.1 x).trans
      (hv ⟨U, (isDiskUnion_unmarked_iff U).1 hD⟩ f.1.1 x).symm

/-- The punctured plane is small. -/
theorem small_puncturedPlane : Small.{w} puncturedPlane.{w + 1} :=
  small_of_injective (f := puncturedCoord) puncturedCoord_injective

attribute [local instance] markedPreadditive markedLinear

variable {S} {S₀ S' : Surface.{w + 1} false} {e : Surface.plane.{w + 1} false ⟶ S₀} {j : S' ⟶ S₀}
  (hr : range ((Surface.forget false).map j) =
    {(Surface.forget false).map e (ModelDisk.ofPlane 0)}ᶜ)

include h in
/-- **Cocontinuous linear functors out of the value at the punctured plane form a class which
contains the punctured plane glued to either argument of a bilinear bifunctor and whose maps the
unions of discs determine.** -/
theorem nonempty_ringGood
    (hFH : IsMarkedSurfaceFactorizationHomology.{w + 1, w} (PrOp.proj k) 𝔾)
    {B : (markedReading 𝔾).obj (markedOverlap h hFH.2.2.1 hr).left₀ ⥤
      (markedReading 𝔾).obj (markedOverlap h hFH.2.2.1 hr).right₀ ⥤ T₀.carrier}
    (hB : Canon.IsCocontinuousBilinear k B) :
    Nonempty (RingGood (G := markedOverlap h hFH.2.2.1 hr) B (ringCocone 𝔾)) := by
  obtain ⟨P, hP⟩ := exists_eq_single (card_markedData h ⟨markedOne (unmarked S'), trivial⟩)
  obtain ⟨M, hM⟩ := exists_eq_single (card_markedData h ⟨markedOne markedPlane, trivial⟩)
  have hR := readObj_coveredSingle h (unmarkedCovered.obj puncturedPlane.{w + 1})
  have bO := isCocontinuousBilinear_along h hFH.2.2.1 hP hR hP (g := glueOut hr)
    fun i => by fin_cases i <;> exact Option.some_ne_none _
  have bI := isCocontinuousBilinear_along h hFH.2.2.1 hM hR hM (g := glueIn)
    fun i => by fin_cases i <;> exact Option.some_ne_none _
  have := small_puncturedPlane.{w}
  exact ⟨{
    good := fun Φ => Canon.IsCocontinuousLinear k Φ
    determines := fun Φ Φ' hΦ hΦ' => determines_surfaceTaut h puncturedPlane hFH
      ((isCocontinuousLinear_toValue _ (Iso.refl _)).comp hΦ)
      ((isCocontinuousLinear_toValue _ (Iso.refl _)).comp hΦ')
    into := fun p => (bI.cocontinuousLinear_left p.2).comp (hB.cocontinuousLinear_left p.1)
    out := fun p => (bO.cocontinuousLinear_left p.1).comp (hB.cocontinuousLinear_right p.2)
    intoTwice := fun p z => (bI.cocontinuousLinear_left p.2).comp
      ((bI.cocontinuousLinear_right z).comp (hB.cocontinuousLinear_left p.1))
    outTwice := fun p z => (bO.cocontinuousLinear_left p.1).comp
      ((bO.cocontinuousLinear_right z).comp (hB.cocontinuousLinear_right p.2)) }⟩

end FactorizationHomology.Bridge

end
