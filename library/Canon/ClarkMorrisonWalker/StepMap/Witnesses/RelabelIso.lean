/-
The entries of the chain map of a renumbering are signed isomorphisms.
-/
import Canon.ClarkMorrisonWalker.StateSurface.Sanity
import Canon.ClarkMorrisonWalker.StepMap.Witnesses.CurlRemoval
import Canon.Lemmas.ClarkMorrisonWalker.EntryHomotopy
import Canon.Lemmas.ClarkMorrisonWalker.RelabelComposite

/-!
# Renumberings as isomorphisms

From each state the chain map of a renumbering has one entry: the isomorphism of the smoothing with
the renumbered one, times the sign of the renumbering.

## Main results

* `ClarkMorrisonWalker.chainEntry_relabel`.
* `ClarkMorrisonWalker.chainEntry_comp_relabel`.
-/

noncomputable section

namespace ClarkMorrisonWalker

open BarNatan CategoryTheory Sum
open CurlRemoval (single single_self single_of_not)

variable {R : Type} [CommRing R] {ω : Rˣ}

namespace SmoothingIso

variable {S S' S'' T T' : DisorientedSmoothing}

/-- The isomorphism of objects of a composite. -/
theorem toIso_trans_hom (σ : SmoothingIso S S') (τ : SmoothingIso S' S'') :
    ((σ.trans τ).toIso.hom : (DisCob.of S : DisCob R ω) ⟶ _) = σ.toIso.hom ≫ τ.toIso.hom := by
  let P := DisorientedSurface.product S
  have h : ((DisorientedSurface.product S').carry (refl S') τ).IsHomeomorphic
      (P.carry σ (σ.trans τ)) :=
    ((carry_product σ).symm.carry _ _).trans (P.carry_carry σ σ (refl S') τ)
  exact Eq.symm (SplitSlide.ofSurface_comp
    (((DisorientedSurface.IsHomeomorphic.rfl' _).comp h).trans
      ((DisorientedSurface.carry_comp_carry P P (refl S) σ (σ.trans τ)).trans
        ((DisorientedSurface.isHomeomorphic_product_comp P).carry _ _))))

/-- Carrying the upper end of a surface along an isomorphism. -/
theorem ofSurface_carry_refl (Y : DisorientedSurface S T) (σ : SmoothingIso T T') :
    (DisCob.ofSurface (Y.carry (refl S) σ) : (DisCob.of S : DisCob R ω) ⟶ _) =
      DisCob.ofSurface Y ≫ σ.toIso.hom := by
  have h : ((refl S).toIso.inv : (DisCob.of S : DisCob R ω) ⟶ _) = 𝟙 _ :=
    (congrArg DisCob.ofCobordism (Quotient.sound (DisorientedSurface.carry_refl _))).trans
      DisCob.ofSurface_product
  rw [ofSurface_carry, h, Category.id_comp]

end SmoothingIso

variable {E X Y : OrientedTangleDiagram []} {e : Fin X.numCrossings ≃ Fin Y.numCrossings} {r π}
  (h : X.IsRelabelling Y e r π) {τ : recordComplex R ω X ⟶ recordComplex R ω Y}
  (hτ : ∀ s t, IsRelabelEntry e r π s t (chainEntry τ s t))

include hτ in
/-- **The entries of a renumbering** are the isomorphisms of the smoothings with their signs. -/
theorem chainEntry_relabel (s t) :
    chainEntry τ s t =
      single ((relabelSign e s : R) • ((relabelRenaming h).smoothingIso s).toIso.hom) s t := by
  by_cases ht : (relabelRenaming h).state s = t
  · subst ht
    rw [eq_of_isRelabelEntry_state h s (hτ _ _), relabelEntry_self]
    exact (congrArg ((relabelSign e s : R) • ·) (congrArg DisCob.ofCobordism (Quotient.sound
      ((relabelSurface_carry h s _).trans ((StateSurfaceTest.saddleSurface_self X.toCode.1
        X.toCode.2 s).carry _ _))))).trans (single_self _).symm
  · rw [single_of_not fun h => ht h.2]
    refine ((hτ s t).2.resolve_left fun hn => ht (funext fun c => ?_)).2
    obtain ⟨c, rfl⟩ := e.surjective c
    exact ((relabelRenaming h).state_crossing s c).trans (hn.1 c).symm

include hτ in
/-- The entries of a map followed by a renumbering. -/
theorem chainEntry_comp_relabel (φ : recordComplex R ω E ⟶ recordComplex R ω X) (s t) :
    chainEntry (φ ≫ τ) s ((relabelRenaming h).state t) = chainEntry φ s t ≫
      ((relabelSign e t : R) • ((relabelRenaming h).smoothingIso t).toIso.hom) := by
  refine (chainEntry_comp_eq_sum φ τ s _).trans ((Fintype.sum_eq_single t fun u hu => ?_).trans ?_)
  · refine (congrArg _ ((hτ u _).2.resolve_left fun hn => hu (funext fun c => ?_)).2).trans
      Limits.comp_zero
    exact (hn.1 c).symm.trans ((relabelRenaming h).state_crossing t c)
  · exact congrArg (chainEntry φ s t ≫ ·)
      ((chainEntry_relabel h hτ t _).trans (single_self _))

/-- Of one crossing none is reversed. -/
theorem relabelSign_of_subsingleton [Subsingleton (Fin X.numCrossings)] (s) :
    relabelSign e s = 1 :=
  (congrArg ((-1 : ℤ) ^ ·) ((Set.ncard_eq_zero (Set.toFinite _)).2
    (Set.eq_empty_of_forall_notMem fun _ h => (ne_of_lt h.2.2.1) (Subsingleton.elim _ _)))).trans
      (pow_zero _)

include hτ in
/-- Renumbering a diagram of at most one crossing has no signs. -/
theorem chainEntry_relabel_of_subsingleton [Subsingleton (Fin X.numCrossings)] (s t) :
    chainEntry τ s t = single ((relabelRenaming h).smoothingIso s).toIso.hom s t := by
  rw [chainEntry_relabel h hτ, relabelSign_of_subsingleton, Int.cast_one, one_smul]

end ClarkMorrisonWalker
