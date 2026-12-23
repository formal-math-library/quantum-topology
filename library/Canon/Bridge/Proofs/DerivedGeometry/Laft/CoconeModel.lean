import Canon.Bridge.Proofs.DerivedGeometry.Laft.TruncatedColimit
import Canon.Lemmas.DerivedGeometry.AnimatedDG.Conservative
import Canon.Lemmas.DerivedGeometry.ReducedPoints.LaftPoints
import Canon.Lemmas.InfinityCat.Filtered.StartInvariance
import Canon.Lemmas.InfinityCat.Monadicity.InvertibleArrows
import Canon.Lemmas.InfinityCat.UnitAndTensorOfValues
import Canon.Lemmas.SSet.UliftWeakEquivalence

/-!
# Models of cocones of animated algebras

As commutative dg algebras model animated algebras, a cocone of animated algebras is naturally
equivalent to one of dg algebras with constant end.  It is a colimit cocone after `toAnimated`
when the given one is, its algebras have vanishing homology where the given ones have vanishing
homotopy, and a prestack takes the given cocone to a colimit when it does so with the model.

## Main results

* `DerivedGeometry.exists_cocone_model`: the models.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits SSet
open InfinityCat

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

/-- Along an invertible edge of animated algebras truncatedness passes from the start to the
end. -/
theorem animatedAlgebras.IsTruncated.of_isInvertibleEdge {n : ℕ}
    {v w : (animatedAlgebras k : SSet.{u + 1}) _⦋0⦌} (ε : SSet.Edge v w)
    (hε : IsInvertibleEdge ε) (hv : animatedAlgebras.IsTruncated n v) :
    animatedAlgebras.IsTruncated n w := fun m hm => by
  have h := bijective_homotopyGroupMap_of_isInvertibleEdge m ε hε rfl (Fin.zero_le (1 : Fin 2))
  have : Subsingleton (animatedAlgebras.homotopyGroup m ε.edge (0 : Fin 2)) := by
    rw [← homotopyGroup_vertex_carrier_eq m ε.edge (0 : Fin 2) (map_const_src ε)]
    exact hv m hm
  have := h.2.subsingleton
  rw [homotopyGroup_vertex_carrier_eq m ε.edge (1 : Fin 2) (map_const_tgt ε)]
  exact this

/-- **A cocone of animated algebras has a model of dg algebras.** -/
theorem exists_cocone_model (hT : IsEquivalence (toAnimated k)) {K : SSet.{u + 1}}
    {h : K ⊗ Δ[1] ⟶ animatedAlgebras k} {x : (animatedAlgebras k : SSet.{u + 1}) _⦋0⦌}
    (hh : InfinityCat.IsColimitCocone h x) :
    ∃ (g : K ⊗ Δ[1] ⟶ DGAlgebra k) (R : (DGAlgebra k) _⦋0⦌),
      ι₁ ≫ g = SSet.const R ∧
      InfinityCat.IsColimitCocone (g ≫ toAnimated k) ((toAnimated k).app _ R) ∧
      (∀ n v, animatedAlgebras.IsTruncated n (h.app _ v) →
        animatedAlgebras.IsTruncated n ((g ≫ toAnimated k).app _ v)) ∧
      ∀ Y : Prestack k,
        HigherCat.IsWeakEquivalence (pullback.fst (pullback.snd Y.proj
          (snd (Δ[0] : SSet.{u + 1}) K ▷ Δ[1] ≫ g ≫ toAnimated k)) ι₀) →
          SSet.IsWeakEquivalence (Prestack.pointsAtStart Y h) := by
  have := animatedAlgebras.quasicategory k
  obtain ⟨-, -, G, -, hG⟩ := hT
  obtain ⟨hx, -⟩ := id hh
  refine ⟨h ≫ G, G.app _ x, by rw [← Category.assoc, hx, const_comp], ?_, ?_, fun Y hY => ?_⟩
  · have e := (IsColimitCocone.comp_iff_of_areNaturallyEquivalent hG hx).2
      (show InfinityCat.IsColimitCocone (h ≫ 𝟙 (animatedAlgebras k : SSet.{u + 1}))
        (NatTrans.app (𝟙 (animatedAlgebras k : SSet.{u + 1})) _ x) by rwa [Category.comp_id])
    rw [← Category.assoc] at e
    exact e
  · intro n v hv
    obtain ⟨ε, hε⟩ := (AreNaturallyEquivalent.symm hG).exists_edge (h.app _ v)
    have := animatedAlgebras.IsTruncated.of_isInvertibleEdge ε hε hv
    rwa [Category.assoc]
  · refine (Ulift.isWeakEquivalence_iff_higherCat _).2
      ((Prestack.isWeakEquivalence_fst_iff_pointsAtStart Y h rfl).1 ?_)
    have e := (Eventual.isWeakEquivalence_start_iff_of_areNaturallyEquivalent
      (W := Over.mk Y.proj) Y.property hG h).1 hY
    have c : ∀ f : K ⊗ Δ[1] ⟶ animatedAlgebras k, f = h →
        HigherCat.IsWeakEquivalence (pullback.fst (pullback.snd Y.proj
          (snd (Δ[0] : SSet.{u + 1}) K ▷ Δ[1] ≫ f)) ι₀) →
        HigherCat.IsWeakEquivalence (pullback.fst (pullback.snd Y.proj
          (snd (Δ[0] : SSet.{u + 1}) K ▷ Δ[1] ≫ h)) ι₀) := by
      rintro _ rfl he
      exact he
    exact c _ (Category.comp_id h) e

end DerivedGeometry
