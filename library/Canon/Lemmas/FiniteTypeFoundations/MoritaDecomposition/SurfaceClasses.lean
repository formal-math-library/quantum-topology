import Canon.Lemmas.FiniteTypeFoundations.MoritaDecomposition.SplittingForm
import Canon.Lemmas.FiniteTypeFoundations.Regluing.CutPaste

/-!
# The classes of the surface of a splitting as transports

A surface of genus `g` with one boundary circle in the surface of a genus `g` Heegaard splitting
carries the classes of the loops of the large surface: a transport on the large surface is known
from the small one, and the classes read in a frame are the universal one.

## Main results

* `FiniteTypeFoundations.sameLoops_of_surfaceMap`: transports which agree on the small surface
  agree;
* `FiniteTypeFoundations.exists_surfaceClasses`: the classes.
-/

open Set Topology Function Matrix
open scoped Manifold ContDiff

noncomputable section

namespace FiniteTypeFoundations

open MoritaCore Regluing

variable {M : Type} [TopologicalSpace M] [T2Space M] {H₁ H₂ : Set M} {g : ℕ}
  {S : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S] {e : S → M}

omit [T2Space M] [T2Space S] [CompactSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] in
/-- The small surface mapped into the surface of the splitting, as a continuous map. -/
def surfaceInclusion (he : IsEmbedding e) (he' : range e ⊆ H₁ ∩ H₂) : C(S, ↥(H₁ ∩ H₂)) :=
  ⟨surfaceMap he', he.continuous.subtype_mk _⟩

omit [T2Space S] in
/-- **Transports which agree on the small surface agree.** -/
theorem sameLoops_of_surfaceMap [PathConnectedSpace ↥(H₁ ∩ H₂)]
    (hH : Manifold3.IsHeegaardSplitting g H₁ H₂)
    (hS : Surface.IsOfType S g 1 0) (he : IsEmbedding e) (he' : range e ⊆ H₁ ∩ H₂)
    (γ : C(Circle, S)) (hγi : Injective γ) (hγr : range γ = (𝓡∂ 2).boundary S)
    (E : FundamentalGroup S (γ 1) ≃* FreeGroup (Fin g ⊕ Fin g))
    (hE : E (FundamentalGroup.circleClass γ) = Surface.surfaceRelator g) {A : Type} [CommGroup A]
    {τ τ' : PathTransport ↥(H₁ ∩ H₂) A}
    (h : SameLoops (τ.comap (surfaceInclusion he he')) (τ'.comap (surfaceInclusion he he'))) :
    SameLoops τ τ' := by
  obtain ⟨f, hf⟩ := exists_map_classTransport (surfaceMap he' (γ 1)) τ
  obtain ⟨f', hf'⟩ := exists_map_classTransport (surfaceMap he' (γ 1)) τ'
  have key : ∀ {σ : PathTransport ↥(H₁ ∩ H₂) A} {φ : Abelianization (FundamentalGroup
      ↥(H₁ ∩ H₂) (surfaceMap he' (γ 1))) →* A},
      SameLoops ((classTransport (surfaceMap he' (γ 1))).map φ) σ → ∀ p : Path (γ 1) (γ 1),
        φ (Abelianization.of (FundamentalGroup.map (surfaceInclusion he he') (γ 1)
          (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p)))) =
          (σ.comap (surfaceInclusion he he')).toFun p := fun {σ φ} hσ p => by
    refine Eq.trans ?_ (hσ _ (p.map (surfaceInclusion he he').continuous))
    exact congrArg φ (classTransport_apply _ _).symm
  have hχ := eq_one_of_map_surfaceMap hH hS he he' γ hγi hγr E hE
    ((f.comp Abelianization.of) / (f'.comp Abelianization.of)) fun x => by
      obtain ⟨p, rfl⟩ := Path.Homotopic.Quotient.mk_surjective x
      exact div_eq_one.2 ((key hf p).trans ((h _ p).trans (key hf' p).symm))
  refine SameLoops.of_base (x₀ := surfaceMap he' (γ 1)) fun p => ?_
  rw [← hf _ p, ← hf' _ p]
  show f ((classTransport _).toFun p) = f' ((classTransport _).toFun p)
  rw [classTransport_apply]
  exact div_eq_one.1 (DFunLike.congr_fun hχ
    (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p)))

omit [T2Space S] in
/-- **The classes.** -/
theorem exists_surfaceClasses [PathConnectedSpace ↥(H₁ ∩ H₂)]
    (hH : Manifold3.IsHeegaardSplitting g H₁ H₂)
    (hS : Surface.IsOfType S g 1 0) (he : IsEmbedding e) (he' : range e ⊆ H₁ ∩ H₂)
    (γ : C(Circle, S)) (hγi : Injective γ) (hγr : range γ = (𝓡∂ 2).boundary S)
    (E : FundamentalGroup S (γ 1) ≃* FreeGroup (Fin g ⊕ Fin g))
    (hE : E (FundamentalGroup.circleClass γ) = Surface.surfaceRelator g)
    (T : PathTransport S (Multiplicative (Vec g)))
    (hT : ∀ p : Path (γ 1) (γ 1), T.toFun p = Multiplicative.ofAdd
      (cl (E (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p))))) :
    ∃ Tc : PathTransport ↥(H₁ ∩ H₂) (Multiplicative (Vec g)),
      SameLoops (Tc.comap (surfaceInclusion he he')) T ∧
      ∀ (A : Type) [AddCommGroup A] (ρ : PathTransport ↥(H₁ ∩ H₂) (Multiplicative A)),
        ∃ χ : Vec g →+ A, SameLoops ρ (Tc.map (AddMonoidHom.toMultiplicative χ)) := by
  have : PathConnectedSpace S := hS.pathConnectedSpace
  obtain ⟨P, _, q, c, -, -, -, hlift, hc⟩ := exists_surface_group hH hS he he' γ hγi hγr E hE
  obtain ⟨cq, hcq⟩ := hlift _ (classMap g) (by simp [classMap, cl_surfaceRelator])
  have hη : ∀ x, (cq.comp c) (FundamentalGroup.map (surfaceInclusion he he') (γ 1) x) =
      Multiplicative.ofAdd (cl (E x)) := fun x => by
    have h1 : c (FundamentalGroup.map (surfaceInclusion he he') (γ 1) (E.symm (E x))) = q (E x) :=
      DFunLike.congr_fun hc (E x)
    rw [MulEquiv.symm_apply_apply] at h1
    exact (congrArg cq h1).trans (DFunLike.congr_fun hcq (E x))
  obtain ⟨Tc, hTc⟩ := exists_transport_of_hom (surfaceMap he' (γ 1))
    (Abelianization.lift (cq.comp c))
  have hTcγ : SameLoops (Tc.comap (surfaceInclusion he he')) T := SameLoops.of_base (x₀ := γ 1)
    fun p => ((hTc _).trans ((Abelianization.lift_apply_of _ _).trans
      (hη (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p))))).trans (hT p).symm
  refine ⟨Tc, hTcγ, fun A _ ρ => ?_⟩
  obtain ⟨f, hf⟩ := exists_map_classTransport (γ 1) (ρ.comap (surfaceInclusion he he'))
  let F : FreeGroup (Fin g ⊕ Fin g) →* Multiplicative A :=
    (f.comp Abelianization.of).comp E.symm.toMonoidHom
  let χ : Vec g →+ A :=
    ((Pi.basisFun ℤ (Fin g ⊕ Fin g)).constr ℤ
      fun a => Multiplicative.toAdd (F (FreeGroup.of a))).toAddMonoidHom
  have hF : ∀ x, Multiplicative.toAdd (F x) = χ (cl x) := fun x => by
    rw [eq_sum_of_additive (fun z => Multiplicative.toAdd (F z)) (fun a b => by
      rw [map_mul, toAdd_mul]) x]
    simp [χ, Module.Basis.constr_apply_fintype]
  refine ⟨χ, sameLoops_of_surfaceMap hH hS he he' γ hγi hγr E hE
    (SameLoops.of_base (x₀ := γ 1) fun p => ?_)⟩
  rw [← hf _ p]
  show f ((classTransport _).toFun p) =
    AddMonoidHom.toMultiplicative χ ((Tc.comap (surfaceInclusion he he')).toFun p)
  rw [hTcγ _ p, hT, classTransport_apply]
  refine Multiplicative.toAdd.injective (Eq.trans ?_ (hF _))
  simp only [F, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply]

omit [T2Space S] in
/-- A homomorphism of a piece which reads the classes is a transport of that piece which reads
them on the surface of the splitting. -/
theorem exists_pieceTransport [PathConnectedSpace ↥(H₁ ∩ H₂)]
    (hH : Manifold3.IsHeegaardSplitting g H₁ H₂)
    (hS : Surface.IsOfType S g 1 0) (he : IsEmbedding e) (he' : range e ⊆ H₁ ∩ H₂)
    (γ : C(Circle, S)) (hγi : Injective γ) (hγr : range γ = (𝓡∂ 2).boundary S)
    (E : FundamentalGroup S (γ 1) ≃* FreeGroup (Fin g ⊕ Fin g))
    (hE : E (FundamentalGroup.circleClass γ) = Surface.surfaceRelator g) {H : Set M}
    [PathConnectedSpace ↥H] (hH' : range e ⊆ H) (ι : C(↥(H₁ ∩ H₂), ↥H))
    (hι : ι.comp (surfaceInclusion he he') = pieceMap he hH') {A : Type} [AddCommGroup A]
    {Tc : PathTransport ↥(H₁ ∩ H₂) (Multiplicative (Vec g))}
    (hTc : ∀ p : Path (γ 1) (γ 1), (Tc.comap (surfaceInclusion he he')).toFun p =
      Multiplicative.ofAdd (cl (E (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p)))))
    (ψ : Vec g →+ A) (s : FundamentalGroup ↥H (pieceMap he hH' (γ 1)) →* Multiplicative A)
    (hs : ∀ x, s (FundamentalGroup.map (pieceMap he hH') (γ 1) (E.symm x)) =
      Multiplicative.ofAdd (ψ (cl x))) :
    ∃ σ : PathTransport ↥H (Multiplicative A),
      SameLoops (σ.comap ι) (Tc.map (AddMonoidHom.toMultiplicative ψ)) := by
  have : PathConnectedSpace S := hS.pathConnectedSpace
  obtain ⟨σ, hσ⟩ := exists_transport_of_hom (pieceMap he hH' (γ 1)) (Abelianization.lift s)
  refine ⟨σ, sameLoops_of_surfaceMap hH hS he he' γ hγi hγr E hE
    (SameLoops.of_base (x₀ := γ 1) fun p => ?_)⟩
  show _ = AddMonoidHom.toMultiplicative ψ ((Tc.comap (surfaceInclusion he he')).toFun p)
  rw [hTc p]
  refine Eq.trans ?_ (hs (E (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p))))
  rw [MulEquiv.symm_apply_apply]
  refine Eq.trans ?_ ((hσ (p.map (pieceMap he hH').continuous)).trans
    (Abelianization.lift_apply_of _ _))
  exact σ.toFun_congr _ _ fun t => DFunLike.congr_fun hι (p t)

end FiniteTypeFoundations
