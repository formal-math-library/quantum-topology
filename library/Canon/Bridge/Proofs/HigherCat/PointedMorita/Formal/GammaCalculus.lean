import Canon.Bridge.Proofs.HigherCat.PointedMorita.Formal.GammaCovers
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Formal.GammaMap
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Joint.PathLifts

/-!
# The calculi of a Segal diagram over Segal's category

The ground diagram of a Segal diagram gives a weak calculus in which every arrow is a path; paths
between the faces of two chains agreeing on the common face of a cover are there the faces of a
path.  The map of the ground diagram sends it to the chains of the diagram, which form a weak
calculus with the images of its arrows as paths.  Maps of Segal diagrams give maps of both
calculi, commuting with this one.

## Main definitions and results

* `HigherCat.GammaFibred.hoFunctorMap`
* `HigherCat.GammaFibred.groundCalculus`, `HigherCat.GammaFibred.hasLifts_groundCalculus`
* `HigherCat.GammaFibred.weakCalculus`, `HigherCat.GammaFibred.groundHom`
* `HigherCat.GammaFibred.groundCalculusMap`, `HigherCat.GammaFibred.weakCalculusMap`
-/

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat.GammaFibred

open PointedMorita

variable {A B C : SegalGamma ⥤ SimplicialObject (SimplicialObject SSet.{u})}
  (hA : IsSegalDiagram A) (hB : IsSegalDiagram B) (hC : IsSegalDiagram C)

/-- The transformation of families of homotopy categories of a map of Segal diagrams. -/
noncomputable def hoFunctorMap (φ : A ⟶ B) : hoFunctor hA ⟶ hoFunctor hB where
  app c := Functor.toCatHom
    (HoPoint.map (hZ := hA.row c.1 c.2) (hZ' := hB.row c.1 c.2) ((φ.app c.1).app c.2))
  naturality c d f := by
    refine Cat.Hom.ext ?_
    change HoPoint.map _ ⋙ HoPoint.map _ = HoPoint.map _ ⋙ HoPoint.map _
    rw [← HoPoint.map_comp, ← HoPoint.map_comp]
    refine congrArg (HoPoint.map (hZ' := hB.row d.1 d.2)) ?_
    have h₁ := congrArg (fun t => t.app c.2) (φ.naturality f.1)
    have h₂ := (φ.app d.1).naturality f.2
    simp only [NatTrans.comp_app] at h₁
    rw [Category.assoc, h₂, ← Category.assoc, h₁, Category.assoc]

/-- The transformation of a composite of maps. -/
theorem hoFunctorMap_comp (φ : A ⟶ B) (ψ : B ⟶ C) :
    hoFunctorMap hA hC (φ ≫ ψ) = hoFunctorMap hA hB φ ≫ hoFunctorMap hB hC ψ :=
  NatTrans.ext (funext fun _ => Cat.Hom.ext (HoPoint.map_comp _ _))

/-- The map of chains of a map of Segal diagrams. -/
noncomputable abbrev chainsMap (φ : A ⟶ B) : (chains hA).Hom (chains hB) :=
  squareDataHom _ _ (hoFunctorMap hA hB φ)

/-- The maps of chains of composites are composites. -/
theorem chainsMap_comp (φ : A ⟶ B) (ψ : B ⟶ C) :
    chainsMap hA hC (φ ≫ ψ) = (chainsMap hA hB φ).comp (chainsMap hB hC ψ) := by
  rw [chainsMap, hoFunctorMap_comp hA hB hC]
  exact squareDataHom_comp _ _ _ _ _

/-- The chains of the ground diagram, mapped to the chains of the diagram. -/
noncomputable abbrev groundChainsMap : (chains (isSegalDiagram_ground hA)).Hom (chains hA) :=
  chainsMap (isSegalDiagram_ground hA) hA (groundMap A)

/-- The map from the ground chains is injective on chains. -/
theorem groundChainsMap_ob_injective (n : ℕ) :
    Function.Injective
      ((groundChainsMap hA).ob : (chains (isSegalDiagram_ground hA)).Ob n → _) := by
  rintro ⟨k, x⟩ ⟨l, y⟩ e
  obtain rfl : k = l := congrArg Fam.len e
  refine Fam.ext' rfl fun a => ?_
  obtain ⟨-, e'⟩ := (Fam.mk.injEq ..).mp e
  have h := congrArg HoPoint.point (congrFun (eq_of_heq e') a)
  change ((constMap _).app (op ⦋0⦌)).app (op ⦋0⦌) (x a).point =
    ((constMap _).app (op ⦋0⦌)).app (op ⦋0⦌) (y a).point at h
  have hc := constMap_app_zero_apply ((A.obj ((1 : ℕ) : SegalGamma)).obj (op ⦋n⦌))
  exact congrArg HoPoint.mk (((hc (x a).point).symm.trans h).trans (hc (y a).point))

/-- The map from the ground chains is surjective on chains. -/
theorem groundChainsMap_ob_surjective (n : ℕ) :
    Function.Surjective ((groundChainsMap hA).ob : (chains (isSegalDiagram_ground hA)).Ob n → _) :=
  fun x => ⟨⟨x.len, fun a => ⟨(x.obj a).point⟩⟩,
    Fam.ext' rfl fun _ => congrArg HoPoint.mk (constMap_app_zero_apply _ _)⟩

/-- Every arrow of ground chains is invertible. -/
theorem isIso_chains_ground {n : ℕ} (f : (chains (isSegalDiagram_ground hA)).Mor n) :
    (chains (isSegalDiagram_ground hA)).IsIso f :=
  (isIso_squareData_iff _ _).2 (HoPoint.IsPath.isIso (isPath_hoFunctor_ground hA f.hom))

/-- The weak calculus of the ground diagram: every arrow is a path. -/
noncomputable def groundCalculus : WeakCalculus.{u} where
  toSquareData := chains (isSegalDiagram_ground hA)
  IsPath _ := True
  isPath_one _ := trivial
  isPath_comp _ _ _ := trivial
  exists_symm {n f} _ :=
    have ⟨g, h, h', e, e'⟩ := isIso_chains_ground hA f
    ⟨g, h, h', trivial, e, e'⟩
  isPath_resM _ _ _ := trivial
  isPath_tenM _ _ := trivial
  exists_glue hc x y f _ hs ht := by
    obtain ⟨z, i, j, h₁, h₂, h₃, h₄, h₅⟩ := exists_glue_chains hA hc x y f hs ht
    exact ⟨z, i, j, trivial, trivial, h₁, h₂, h₃, h₄, h₅⟩
  exists_lift hc := exists_lift_chains (isSegalDiagram_ground hA) hc
  isIso_of_cover hc := isIso_of_cover_chains (isSegalDiagram_ground hA) hc
  isIso_of_globular x f g h h₁ h₂ h₃ h₄ _ h₆ h₇ :=
    isIso_of_globular_chains (isSegalDiagram_ground hA) x f g h h₁ h₂ h₃ h₄ h₆ h₇

/-- Paths between faces agreeing on the common face of a cover are the faces of a path. -/
theorem hasLifts_groundCalculus : (groundCalculus hA).HasLifts :=
  fun hc x y f g _ _ h₁ h₂ h₃ h₄ e =>
    have ⟨w, hw⟩ := exists_lift_chains (isSegalDiagram_ground hA) hc x y f g h₁ h₂ h₃ h₄ e
    ⟨w, trivial, hw⟩

/-- The weak calculus of a Segal diagram: the paths are the images of the arrows of the ground
diagram. -/
noncomputable def weakCalculus : WeakCalculus.{u} where
  toSquareData := chains hA
  IsPath f := ∃ f₀, (groundChainsMap hA).mor f₀ = f
  isPath_one x := by
    obtain ⟨x₀, rfl⟩ := groundChainsMap_ob_surjective hA _ x
    exact ⟨_, (groundChainsMap hA).mor_one x₀⟩
  isPath_comp := by
    rintro n _ _ h ⟨f₀, rfl⟩ ⟨g₀, rfl⟩
    exact ⟨_, (groundChainsMap hA).mor_comp f₀ g₀ (groundChainsMap_ob_injective hA n
      (((groundChainsMap hA).tgt_mor f₀).symm.trans (h.trans ((groundChainsMap hA).src_mor g₀))))⟩
  exists_symm := by
    rintro n _ ⟨f₀, rfl⟩
    obtain ⟨g₀, h, h', e, e'⟩ := isIso_chains_ground hA f₀
    let U := groundChainsMap hA
    refine ⟨U.mor g₀, (U.tgt_mor f₀).trans ((congrArg U.ob h).trans (U.src_mor g₀).symm),
      (U.tgt_mor g₀).trans ((congrArg U.ob h').trans (U.src_mor f₀).symm), ⟨g₀, rfl⟩, ?_, ?_⟩
    · rw [← U.mor_comp f₀ g₀ h, e, U.mor_one, U.src_mor]
    · rw [← U.mor_comp g₀ f₀ h', e', U.mor_one, U.tgt_mor]
  isPath_resM := by
    rintro m n θ _ ⟨f₀, rfl⟩
    exact ⟨_, (groundChainsMap hA).mor_resM θ f₀⟩
  isPath_tenM := by
    rintro n _ _ ⟨f₀, rfl⟩ ⟨g₀, rfl⟩
    exact ⟨_, (groundChainsMap hA).mor_tenM f₀ g₀⟩
  exists_glue := by
    rintro a b c n θ φ γ δ hc x y _ ⟨f₀, rfl⟩ hs ht
    let U := groundChainsMap hA
    obtain ⟨x₀, rfl⟩ := groundChainsMap_ob_surjective hA _ x
    obtain ⟨y₀, rfl⟩ := groundChainsMap_ob_surjective hA _ y
    have hs₀ := groundChainsMap_ob_injective hA c
      ((U.src_mor f₀).symm.trans (hs.trans (U.ob_res γ x₀).symm))
    have ht₀ := groundChainsMap_ob_injective hA c
      ((U.tgt_mor f₀).symm.trans (ht.trans (U.ob_res δ y₀).symm))
    obtain ⟨z, i, j, hi, hi', hj, hj', h, e⟩ := exists_glue_chains hA hc x₀ y₀ f₀ hs₀ ht₀
    refine ⟨U.ob z, U.mor i, U.mor j, ⟨i, rfl⟩, ⟨j, rfl⟩, by rw [U.src_mor, hi, U.ob_res],
      by rw [U.tgt_mor, hi'], by rw [U.src_mor, hj, U.ob_res], by rw [U.tgt_mor, hj'],
      by rw [← U.mor_resM, U.tgt_mor, h, U.src_mor], ?_⟩
    rw [← U.mor_resM δ, ← e, U.mor_comp]
    exact (chains hA).comp_congr (U.mor_resM γ i).symm rfl _
  exists_lift hc := exists_lift_chains hA hc
  isIso_of_cover hc := isIso_of_cover_chains hA hc
  isIso_of_globular x f g h h₁ h₂ h₃ h₄ _ h₆ h₇ :=
    isIso_of_globular_chains hA x f g h h₁ h₂ h₃ h₄ h₆ h₇

/-- The map of the ground calculus into the calculus of the diagram. -/
noncomputable def groundHom : (groundCalculus hA).Hom (weakCalculus hA) where
  toHom := groundChainsMap hA
  isPath_mor {_ f} _ := ⟨f, rfl⟩

/-- The map of ground diagrams of a map of diagrams. -/
def groundDiagramMap (φ : A ⟶ B) : ground A ⟶ ground B :=
  Functor.whiskerRight φ _

/-- The map of ground diagrams commutes with the maps into the diagrams. -/
theorem groundDiagramMap_comp_groundMap (φ : A ⟶ B) :
    groundDiagramMap φ ≫ groundMap B = groundMap A ≫ φ :=
  NatTrans.ext (funext fun _ => NatTrans.ext (funext fun _ => constMap_naturality _))

/-- The map of ground calculi of a map of Segal diagrams. -/
noncomputable def groundCalculusMap (φ : A ⟶ B) : (groundCalculus hA).Hom (groundCalculus hB) where
  toHom := chainsMap (isSegalDiagram_ground hA) (isSegalDiagram_ground hB) (groundDiagramMap φ)
  isPath_mor _ := trivial

/-- The maps of chains commute with those from the ground chains. -/
theorem groundChainsMap_chainsMap (φ : A ⟶ B) :
    (groundChainsMap hA).comp (chainsMap hA hB φ) =
      (chainsMap (isSegalDiagram_ground hA) (isSegalDiagram_ground hB) (groundDiagramMap φ)).comp
        (groundChainsMap hB) := by
  rw [← chainsMap_comp, ← chainsMap_comp, groundDiagramMap_comp_groundMap]

/-- The map of weak calculi of a map of Segal diagrams. -/
noncomputable def weakCalculusMap (φ : A ⟶ B) : (weakCalculus hA).Hom (weakCalculus hB) where
  toHom := chainsMap hA hB φ
  isPath_mor := by
    rintro n _ ⟨f₀, rfl⟩
    exact ⟨_, (congrArg (fun F : SquareData.Hom _ _ => F.mor f₀)
      (groundChainsMap_chainsMap hA hB φ)).symm⟩

/-- The maps of the two calculi commute with the maps between them. -/
theorem groundHom_comp_weakCalculusMap (φ : A ⟶ B) :
    ((groundHom hA).comp (weakCalculusMap hA hB φ)).toHom =
      ((groundCalculusMap hA hB φ).comp (groundHom hB)).toHom :=
  groundChainsMap_chainsMap hA hB φ

end HigherCat.GammaFibred
