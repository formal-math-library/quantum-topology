import Canon.Bridge.Proofs.HigherCat.HoEquivalence.Replacement
import Canon.Bridge.Proofs.HigherCat.Looping.HomotopyIso
import Canon.CobordismLurie.Completion.Proofs.Functors
import Canon.HigherCat.SymmMonoidalFunctor
import Canon.Lemmas.FurtherTheory.BordismLooping.CoherentMorphism
import Canon.Lemmas.HigherCat.Strictification
import Canon.Lemmas.FusionFieldTheory.ClosedValue.Homotopy
import Canon.Lemmas.HigherCat.KanEdge
import Canon.Lemmas.HigherCat.StrictificationPrecomp

/-!
# Extension of maps along completions, on homotopy categories

A map from the source of a completion to a complete target extends to a symmetric monoidal
functor out of the completion, unique up to homotopy. Its strict model induces a functor of
homotopy categories which is symmetric monoidal and extends that of the map.

## Main results

* `HigherBord.exists_isInducedBySymmetricMonoidalMap`
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open HigherCat HigherCat.NUpleSimplicialSpace

noncomputable section

namespace HigherBord

variable {P A T : SegalGamma ⥤ NUpleSimplicialSpace.{0} (0 + 1)}

/-- Along a completion, every map into a symmetric monoidal complete Segal space induces a
functor of homotopy categories, the one of its extension. -/
theorem exists_isInducedBySymmetricMonoidalMap (i : P ⟶ A)
    (hi : CobordismLurie.IsCompletionOfGamma i) (c : P ⟶ T) (hT : IsSymmetricMonoidalComplete T) :
    ∃ G, Nonempty (hoCat.map (i.app (1 : ℕ)) ⋙ G ≅ hoCat.map (c.app (1 : ℕ))) ∧
      IsInducedBySymmetricMonoidalMap i c G := by
  obtain ⟨q, hq⟩ := (CobordismLurie.Completion.isWeakEquivalence_funPrecomp_app hi hT
    (op (zeroIndex (0 + 1)))).bijective_mapπ₀.2
      (SSet.π₀.mk (X := (symmMonoidalFun P T).core) (symmMonoidalFun.ofNatTrans c))
  obtain ⟨Z, rfl⟩ := SSet.π₀.mk_surjective q
  rw [SSet.mapπ₀_mk] at hq
  let R := symmMonoidalFun.resolution T
  let u := symmMonoidalFun.resolutionUnit T
  have hu := symmMonoidalFun.isWeakEquivalence_resolutionUnit_app_app T
  have hR : IsSymmetricMonoidal R :=
    (isSymmetricMonoidal_iff_of_levelwise u (fun m K => (hT.2 m).2.1 K.unop)
      (fun m K => inferInstance) hu).1 hT.1
  have eu := Bridge.isEquivalence_hoCat_map_app hT.1 hR u
    (isDwyerKanEquivalence_of_forall_isWeakEquivalence _
      (fun K => (hT.2 (1 : ℕ)).2.1 K.unop) (fun K => inferInstance) (hu _))
  let F := hoCat.map (u.app (1 : ℕ))
  let X := hoCat.map ((symmMonoidalFun.strictify Z).app (1 : ℕ))
  have : SSet.KanComplex (symmMonoidalFun P T).core :=
    Bridge.kanComplex_coherentNat _ fun d => (hT.2 d.1).2.1 d.2.unop
  obtain ⟨ω⟩ := nonempty_edge_of_π₀_mk_eq (symmMonoidalFun P T).core hq
  obtain ⟨β, hβ⟩ := FusionFieldTheory.exists_strictify_homotopy ω.edge
  have hβ₀ : β ≫ pathGamma.ev _ 0 = i ≫ symmMonoidalFun.strictify Z := by
    rw [hβ 0, ← SimplexCategory.δ_one_eq_const]
    exact (congrArg symmMonoidalFun.strictify ω.src_eq).trans
      (symmMonoidalFun.strictify_precomp i Z)
  have hβ₁ : β ≫ pathGamma.ev _ 1 = c ≫ u := by
    rw [hβ 1, ← SimplexCategory.δ_zero_eq_const]
    exact (congrArg symmMonoidalFun.strictify ω.tgt_eq).trans
      (symmMonoidalFun.strictify_ofNatTrans c)
  let b := β.app (1 : ℕ)
  obtain ⟨γ⟩ := nonempty_hoCat_map_iso_of_homotopy ((β ≫ pathGamma.ev _ 0).app (1 : ℕ))
    ((β ≫ pathGamma.ev _ 1).app (1 : ℕ))
    (by rw [← slice_zero_zeroIndex]; exact (hR.1 (1 : ℕ)).1 0 _) (fun _ => inferInstance)
    (fun K => MonoidalClosed.uncurry (b.app K))
    (fun {K K'} φ => (MonoidalClosed.uncurry_natural_left _ _).symm.trans
      ((congrArg MonoidalClosed.uncurry (b.naturality φ)).trans
        (MonoidalClosed.uncurry_natural_right _ _)))
    (fun K => (pathSpace.comp_ev _ 0).symm) (fun K => (pathSpace.comp_ev _ 1).symm)
  rw [hβ₀, hβ₁, NatTrans.comp_app, NatTrans.comp_app, hoCat.map_comp, hoCat.map_comp] at γ
  refine ⟨X ⋙ F.inv, ?_, R, u, symmMonoidalFun.strictify Z, β, hR, hu, hβ₀, hβ₁,
    ⟨Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft X F.asEquivalence.counitIso ≪≫ Functor.rightUnitor _⟩⟩
  exact ⟨(Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight γ F.inv ≪≫
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ F.asEquivalence.unitIso.symm ≪≫
    Functor.rightUnitor _⟩

end HigherBord
