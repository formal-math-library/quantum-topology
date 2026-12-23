import Canon.Bridge.Proofs.HigherBord.Looped.Comparison
import Canon.Lemmas.Bordism.Higher.Looped.Height
import Canon.Lemmas.Bordism.Higher.Proofs.BordismEquivalence
import Canon.Lemmas.HigherCat.StrictificationPrecomp
import Canon.Lemmas.FurtherNotions.BordismComparison.ForgottenCopies

/-!
# The comparison with looped bordisms is unique

The comparison map from `nCob` to the homotopy category of the looping of the `(∞, n)`-category of
bordisms has two factors, the equivalence with the homotopy category of a bordism `(∞, 1)`-category
and the functor that the morphism from there to the looping induces.  Both exist, and both are
unique up to isomorphism: the two functors together send every closed manifold and every bordism to
its embedded copies among the looped bordisms, and every bordism has such copies.

## Main results

* `FurtherTheory.IsHomotopyFunctor.nonempty_comp_iso`
* `HigherBord.isBordismComparison_iff_sendsToEmbeddedCopies`
* `HigherBord.exists_isBordismComparison_iff`
-/

open CategoryTheory HigherCat

namespace FurtherTheory

variable {P A T : SegalGamma ⥤ NUpleSimplicialSpace.{0} (0 + 1)} {i : P ⟶ A} {c : P ⟶ T}
  {Φ : SymmMonoidalFunctor A T} {G : hoCat (A.obj (1 : ℕ)) ⥤ hoCat (T.obj (1 : ℕ))}

/-- The functor on homotopy categories of a symmetric monoidal functor that extends `c` along `i`
extends the functor of `c` along that of `i`. -/
theorem IsHomotopyFunctor.nonempty_comp_iso (hG : IsHomotopyFunctor Φ G)
    (hΦ : IsExtensionAlong i c Φ) (hT : IsSymmetricMonoidal T) :
    Nonempty (hoCat.map (i.app (1 : ℕ)) ⋙ G ≅ hoCat.map (c.app (1 : ℕ))) := by
  obtain ⟨T', w, Z, γ, hT', hw, hZ, -⟩ := hG
  obtain ⟨α⟩ := nonempty_comp_resolutionUnit_iso hT' hw hZ γ
  obtain ⟨β, h₀, h₁⟩ := exists_homotopy_strictify
    (fun m K => (hT.1 m).1.kanComplex_obj 0 K.unop) hΦ
  have hR := isSymmetricMonoidal_resolution hT
  obtain ⟨ε⟩ := nonempty_hoCat_map_iso_ev hR β
  rw [h₀.trans (symmMonoidalFun.strictify_precomp i Φ), h₁, symmMonoidalFun.strictify_ofNatTrans,
    NatTrans.comp_app, NatTrans.comp_app, hoCat.map_comp, hoCat.map_comp] at ε
  have := isEquivalence_hoCat_map_app hT hR (symmMonoidalFun.resolutionUnit T)
    (symmMonoidalFun.isWeakEquivalence_resolutionUnit_app_app T)
  exact ⟨((Functor.whiskeringRight _ _ _).obj
    (hoCat.map ((symmMonoidalFun.resolutionUnit T).app (1 : ℕ)))).preimageIso
      (Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ α ≪≫ ε)⟩

/-- A functor isomorphic to one that a symmetric monoidal functor induces is also induced by it. -/
theorem IsHomotopyFunctor.of_iso (hG : IsHomotopyFunctor Φ G)
    {G' : hoCat (A.obj (1 : ℕ)) ⥤ hoCat (T.obj (1 : ℕ))} (φ : G' ≅ G) : IsHomotopyFunctor Φ G' := by
  obtain ⟨T', w, Z, γ, hT', hw, hZ, -⟩ := hG
  exact isHomotopyFunctor_of_comp_iso hT' hw hZ (Functor.isoWhiskerRight φ _ ≪≫ γ)

end FurtherTheory

namespace HigherBord

open FurtherTheory

variable {k : ℕ} (A : BordGamma (1 + k) (1 + 0)) {a : (A.obj.obj (0 : ℕ)).Obj} (ha : emptyObj A = a)
  (B : BordGamma (1 + k) (1 + k)) {b : (B.obj.obj (0 : ℕ)).Obj} (hb : emptyObj B = b)

variable {A ha B hb} in
/-- **The comparison with looped bordisms by its values** (Calaque–Scheimbauer, Remark 10.2): after
the equivalence of `nCob` with the homotopy category of the bordisms in one direction, it is the
functor that sends closed manifolds and bordisms to their embedded copies among the looped
bordisms. -/
theorem isBordismComparison_iff_sendsToEmbeddedCopies
    {E : Unoriented.BordismB.ClosedManifold k ⥤ hoCat ((loopGamma 0 A.obj a).obj (1 : ℕ))}
    {G : hoCat ((loopGamma 0 A.obj a).obj (1 : ℕ)) ⥤ hoCat ((loopGamma k B.obj b).obj (1 : ℕ))} :
    IsBordismComparison A ha B hb E G ↔ IsBordismEquivalence A ha E ∧
      SendsToEmbeddedCopies k k (E ⋙ G)
        (hoCat.map ((loopGammaMap k B.incl hb).app (1 : ℕ))) := by
  refine and_congr_right fun hE => ⟨fun ⟨Φ, hΦ, hG⟩ => ?_, fun h => ?_⟩
  · obtain ⟨F, hF, ⟨α⟩⟩ := hE.2
    obtain ⟨β⟩ := hG.nonempty_comp_iso hΦ
      ((B.isSymmetricMonoidal_obj le_rfl).loopGamma (k := k) b)
    exact (FurtherNotions.BordismComparison.sendsToEmbeddedCopies_forget (l := k)
      (hF.sendsToEmbeddedCopies α)).comp G
        (Functor.isoWhiskerRight (eqToIso (hoCat.map_comp _ _).symm) G ≪≫ β)
  · obtain ⟨G₀, -, ⟨h₀, -⟩, Φ, hΦ, hG₀⟩ := exists_isBordismComparison A ha B hb hE
    obtain ⟨γ⟩ := h.map_heightLoops.nonempty_iso h₀.map_heightLoops
    obtain ⟨⟨_, _, _⟩, -⟩ := hE
    exact ⟨Φ, hΦ, hG₀.of_iso (((Functor.whiskeringLeft _ _ _).obj E).preimageIso γ)⟩

/-- **The comparison with looped bordisms exists and is unique**: there is one pair of functors, up
to isomorphism of both. -/
theorem exists_isBordismComparison_iff :
    ∃ (E : Unoriented.BordismB.ClosedManifold k ⥤ hoCat ((loopGamma 0 A.obj a).obj (1 : ℕ)))
      (G : hoCat ((loopGamma 0 A.obj a).obj (1 : ℕ)) ⥤ hoCat ((loopGamma k B.obj b).obj (1 : ℕ))),
      ∀ E' G', IsBordismComparison A ha B hb E' G' ↔ Nonempty (E' ≅ E) ∧ Nonempty (G' ≅ G) := by
  obtain ⟨E, hE⟩ := exists_isBordismEquivalence_iff A ha
  obtain ⟨G, hG⟩ := exists_isBordismComparison A ha B hb ((hE E).2 ⟨Iso.refl _⟩)
  refine ⟨E, G, fun E' G' => ⟨fun h => ?_, fun ⟨φ, ⟨ψ⟩⟩ => ?_⟩⟩
  · obtain ⟨φ⟩ := (hE E').1 h.1
    obtain ⟨γ⟩ := ((isBordismComparison_iff_sendsToEmbeddedCopies.1 h).2.of_iso
      (Functor.isoWhiskerRight φ G')).map_heightLoops.nonempty_iso hG.2.1.1.map_heightLoops
    obtain ⟨⟨_, _, _⟩, -⟩ := hG.1
    exact ⟨⟨φ⟩, ⟨((Functor.whiskeringLeft _ _ _).obj E).preimageIso γ⟩⟩
  · obtain ⟨Φ, hΦ, h⟩ := hG.isBordismComparison.2
    exact ⟨(hE E').2 φ, Φ, hΦ, h.of_iso ψ⟩

end HigherBord
