/-
Cocones of one variable on the unions of marked discs, filled at small marked surfaces.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Localisation.ConjUniversal
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedFusedCocone
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedKanUniversal
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedWriteFactor

/-!
# Fillings at small marked surfaces

The universal cocone at a small marked surface fills the cocones on the unions of marked discs
with legs of one variable by functors of one variable, and an isomorphism of two fillings comes
from a unique one of the functors.

* `Bridge.exists_unaryFiller`: the filling.
* `Bridge.existsUnique_of_coveredTaut`: the isomorphisms.
* `Bridge.exists_gluedFiller`: the filling of glued models.
-/

universe w wι

open CategoryTheory CategoryTheory.Limits InfinityCat InfinityCat.OperadicNerve

noncomputable section

namespace FactorizationHomology.Bridge

open DiskFunctor DiskFunctor.LinearStructure PrTensor PrTensor.PrOp.Fam

section One

variable {k : Type w} [CommRing k] {X Y : PrOp.Fam.{w} k} {A B : Pr.{w, w, w + 1} k}

/-- The functor of a morphism of one-member families, from that of the members. -/
theorem functor_eq_oneEval_comp (eX : X = single A) (eY : Y = single B) (f : X ⟶ Y) :
    Hom.functor f = oneEval eX ⋙ ((oneIncl eX ⋙ Hom.functor f) ⋙ oneEval eY) ⋙ oneIncl eY :=
  ((congrArg (fun Φ => Φ ⋙ Hom.functor f) (oneEval_comp_oneIncl eX)).trans rfl).symm.trans
    (congrArg (fun Φ => oneEval eX ⋙ (oneIncl eX ⋙ Hom.functor f) ⋙ Φ)
      (oneEval_comp_oneIncl eY)).symm

/-- A functor of the members gives a morphism of one-member families. -/
theorem exists_functor_eq_oneEval_comp (eX : X = single A) (F : A.carrier ⥤ B.carrier)
    (hF : IsCocontinuousLinear (D := A) (E := B) F) :
    ∃ g : X ⟶ single B, (∀ i, Hom.index g i = some (0 : Fin 1)) ∧
      Hom.functor g = oneEval eX ⋙ F ⋙ oneIncl (rfl : single B = single B) := by
  subst eX
  refine ⟨Hom.ofFunctor F hF, fun _ => rfl, (functor_eq_oneEval_comp rfl rfl _).trans ?_⟩
  exact congrArg (fun Φ => oneEval rfl ⋙ Φ ⋙ oneIncl rfl) (Hom.toFunctor_ofFunctor F hF)

end One

variable {k : Type w} [Field k] {𝔾 : (Mkd2Op.{w + 1}).1 ⟶ PrOp.{w} k} {T : Pr.{w, w, w + 1} k}
  (h : 𝔾 ≫ PrOp.proj k = (Mkd2Op.{w + 1}).2) {N : CoveredSurface.{w + 1}}

/-- **Fillings**: a cocone on the unions of marked discs over a small marked surface with legs
of one variable is filled by a functor of one variable out of the value at the surface. -/
theorem exists_unaryFiller
    (hu : (markedDiscsLinear h).IsUniversal (D := asPresentable (markedSingleValue h N))
      (markedTautCocone h N))
    (H : (coveredReading 𝔾).PathCocone N (single T).total)
    (hH : ∀ D f, IsUnaryLeg 𝔾 T (comapObj coveredSingle (fun _ _ => trivial) D)
      (H.cocone.leg D f)) :
    ∃ Φ, IsUnaryLeg 𝔾 T ⟨coveredSingle.obj N, trivial⟩ Φ ∧
      Nonempty ((coveredTaut 𝔾 N).postcomp Φ ≅ H) := by
  obtain ⟨Ψ, hΨ⟩ := IsUniversal.exists_filler_of_conj (F := coveredReading 𝔾)
    (G := coveredTaut 𝔾 N) (E' := asPresentable T)
    (j := oneIncl (rfl : single T = single T)) (q := oneEval (rfl : single T = single T))
    (oneEval_comp_oneIncl _) hu H fun D f => by
      obtain ⟨g, hg, hgf⟩ := hH D f
      obtain ⟨h₁, h₂, h₃⟩ := additive_linear_preservesColimits_oneMap
        (readObj_coveredSingle h D.1) (rfl : single T = single T) g
        fun i => by rw [hg i]; exact Option.some_ne_none _
      rw [← hgf]
      exact ⟨h₁, h₂, h₃⟩
  obtain ⟨g, hg, hgf⟩ := exists_functor_eq_oneEval_comp (readObj_coveredSingle h N) Ψ.functor
    ⟨Ψ.additive, Ψ.linear, Ψ.preservesColimits⟩
  exact ⟨_, ⟨g, hg, hgf⟩, hΨ⟩

/-- **Uniqueness**: an isomorphism of fillings by functors of one variable comes from a unique
isomorphism of the functors. -/
theorem existsUnique_of_coveredTaut
    (hu : (markedDiscsLinear h).IsUniversal (D := asPresentable (markedSingleValue h N))
      (markedTautCocone h N))
    {Φ Φ' : (markedReading 𝔾).obj ⟨coveredSingle.obj N, trivial⟩ ⥤ (single T).total}
    (hΦ : IsUnaryLeg 𝔾 T ⟨coveredSingle.obj N, trivial⟩ Φ)
    (hΦ' : IsUnaryLeg 𝔾 T ⟨coveredSingle.obj N, trivial⟩ Φ')
    (ε : (coveredTaut 𝔾 N).postcomp Φ ≅ (coveredTaut 𝔾 N).postcomp Φ') :
    ∃! θ : Φ ≅ Φ', ∀ D f y,
      θ.hom.app (((coveredTaut 𝔾 N).cocone.leg D f).obj y) = (ε.hom.hom.app D f).app y := by
  obtain ⟨g, hg, rfl⟩ := hΦ
  obtain ⟨g', hg', rfl⟩ := hΦ'
  obtain ⟨h₁, h₂, h₃⟩ := additive_linear_preservesColimits_oneMap (readObj_coveredSingle h N)
    (rfl : single T = single T) g fun i => by rw [hg i]; exact Option.some_ne_none _
  obtain ⟨h₁', h₂', h₃'⟩ := additive_linear_preservesColimits_oneMap (readObj_coveredSingle h N)
    (rfl : single T = single T) g' fun i => by rw [hg' i]; exact Option.some_ne_none _
  exact IsUniversal.existsUnique_of_conj (F := coveredReading 𝔾) (G := coveredTaut 𝔾 N)
    (E' := asPresentable T) (oneIncl_comp_oneEval (readObj_coveredSingle h N))
    (oneEval_comp_oneIncl _) (j := oneIncl (rfl : single T = single T))
    (q := oneEval (rfl : single T = single T)) (oneIncl_comp_oneEval _) (oneEval_comp_oneIncl _) hu
    ⟨(oneIncl (readObj_coveredSingle h N) ⋙ Hom.functor g) ⋙ oneEval rfl⟩
    ⟨(oneIncl (readObj_coveredSingle h N) ⋙ Hom.functor g') ⋙ oneEval rfl⟩ rfl rfl ε

/-- **Fillings of glued models**: models with legs of one variable over a small surface with
one mark glue to a cocone filled by a functor of one variable out of the value at the surface. -/
theorem exists_gluedFiller {ι : Type wι} [LinearOrder ι]
    (hG : IsSymMonFunctor (Mkd2Op.{w + 1}).2 (PrOp.proj k) 𝔾)
    {hId : ∀ X Y : coveringClass.{w + 1}.Wide, Continuous fun f : X ⟶ Y => (𝟭 _).map f}
    (G : (markedReading 𝔾).GluingModels IsFirstMarkedFamily (coveredSingle.obj N)
      (single T).total ι) {q : N.marked.surface} (hq : N.marked.marks = {q})
    (cover : ∀ D, DeformationCover (G.mem D)) (hleg : ∀ i, IsUnaryLeg 𝔾 T (G.one i) (G.leg i))
    (hu : (markedDiscsLinear h).IsUniversal (D := asPresentable (markedSingleValue h N))
      (markedTautCocone h N)) :
    ∃ Φ, IsUnaryLeg 𝔾 T ⟨coveredSingle.obj N, trivial⟩ Φ ∧
      Nonempty (PathCocone.postcompCocone (PathCocone.comapCocone (𝟭 _) hId
        (fun _ _ => trivial)
          ((markedReading 𝔾).tautSliceCocone ⟨coveredSingle.obj N, trivial⟩)) Φ ≅
        (G.localCocones (h₀ := fun _ _ => trivial) hId cover).pathCocone.cocone) := by
  obtain ⟨H, hH, hfill⟩ := exists_writtenCocone G h hG hq cover hleg
  obtain ⟨Φ, hΦ, hΦH⟩ := exists_unaryFiller h hu H hH
  exact ⟨Φ, hΦ, hfill Φ hΦH⟩

end FactorizationHomology.Bridge

end
