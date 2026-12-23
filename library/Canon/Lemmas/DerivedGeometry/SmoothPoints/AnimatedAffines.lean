/-
The affines smooth over a prestack, by dg algebras and by animated algebras.
-/
import Canon.DerivedGeometry.ArtinStack
import Canon.DerivedGeometry.SmoothPoints
import Canon.Lemmas.DerivedGeometry.BaseChange.PointSlice
import Canon.Lemmas.DerivedGeometry.QCohModel
import Canon.Lemmas.DerivedGeometry.SmoothDescent.SmoothPointInvariance
import Canon.Lemmas.DerivedGeometry.SupportConditions.CartesianHom.LevelSmooth
import Canon.Lemmas.InfinityCat.EdgeSubcomplexEquivalence
import Canon.Lemmas.SatakeTheory.AnimatedEquivalence.Equivalence

/-!
# The affines smooth over a prestack, given by animated algebras

In characteristic zero it makes no difference whether the affines smooth over a prestack are
presented by semifree dg algebras or by animated algebras.

## Main result

* `DerivedGeometry.Prestack.exists_isEquivalence_smoothAffinesSmoothMaps`.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet InfinityCat

namespace DerivedGeometry.Prestack

open animatedAlgebras

variable {k : Type u} [CommRing k]

/-- **The presentation by dg algebras is harmless**, in characteristic zero: the smooth dg points
are equivalent to the affines smooth over `Y`, given by animated algebras, with the smooth maps. -/
theorem exists_isEquivalence_smoothAffinesSmoothMaps [Algebra ℚ k] (Y : Prestack k) :
    ∃ F : (smoothPoints Y : SSet.{u + 1}) ⟶ ((smoothAffinesSmoothMaps Y).unop : SSet.{u + 1}),
      F ≫ (smoothAffinesSmoothMaps Y).ι = (smoothPoints Y).ι ≫ dgPoints.point Y ∧
        InfinityCat.IsEquivalence F := by
  have := animatedAlgebras.quasicategory k
  have := pointSlice.quasicategory_base Y
  refine (isEquivalence_dgPoints_fst
    (SatakeTheory.AnimatedEquivalence.isEquivalence_toAnimated k) Y).exists_restrict_edgeSubcomplex
      (Set.ext fun e => ?_) (fun t h₂ h₀ => ⟨?_, ?_, ?_⟩) fun {a b} e he ha => ?_
  · rw [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_ofPred_eq, ← SSet.δ_naturality_apply,
      ← SSet.δ_naturality_apply]
    rfl
  · exact (congrArg (IsSmoothPoint Y)
      (Y.points.δ_comp_δ_apply (i := (1 : Fin 2)) (j := 1) le_rfl t)).mp h₂.1
  · exact (congrArg (IsSmoothPoint Y)
      (Y.points.δ_comp_δ_self_apply (i := (0 : Fin 2)) t)).mp h₀.2.1
  · have h := isSmooth_δ_one (Y.proj.app _ t)
    simp only [← SSet.δ_naturality_apply] at h
    exact h h₂.2.2 h₀.2.2
  · have hS : ∀ {x y : Y.points _⦋0⦌} (h : x = y), IsSmoothPoint Y x = IsSmoothPoint Y y :=
      fun h => congrArg _ h
    have ha' := (hS (SSet.δ_comp_σ_succ_apply (i := (0 : Fin 1)) a)).mp ha.1
    have hb := ha'.of_isInvertibleEdge e he
    exact ⟨⟨(hS e.src_eq).mpr ha', (hS e.tgt_eq).mpr hb,
      isSmooth_of_isInvertibleEdge (e.map Y.proj) (he.map Y.proj)⟩,
      ⟨(hS (SSet.δ_comp_σ_succ_apply (i := (0 : Fin 1)) b)).mpr hb,
        (hS (SSet.δ_comp_σ_self_apply (i := (0 : Fin 1)) b)).mpr hb,
        isSmooth_of_isInvertibleEdge ((Edge.id b).map Y.proj)
          ((isInvertibleEdge_id b).map Y.proj)⟩⟩

end DerivedGeometry.Prestack
