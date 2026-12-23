import Canon.Lemmas.CobordismLurie.Tangential.EquivariantValues
import Canon.Lemmas.HigherCat.MapOverPoint
import Canon.Lemmas.HigherCat.ModExamples

/-!
# Equivariant maps out of a free resolution

Let a simplicial group `G` act on Kan complexes `A` and `B` over a Kan complex `Y`, on which it need
not act, and let these be equivalent over `Y` by equivariant weak equivalences.  Between them there
need not be an equivariant map.  But there is one from the free resolution of `B`, the product with
the universal space of `G`, to `A`, and it commutes with the maps to `Y` up to homotopy.

## Main results

* `HigherCat.exists_freeResolution_hom`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

namespace HigherCat

open ModExamples (freeResolution freeResolutionProj)

variable {S Y : SSet.{u}}

/-- The vertex of the mapping space given by a map. -/
theorem yonedaEquiv_curry_fst_comp (φ : S ⟶ Y) :
    SSet.yonedaEquiv (MonoidalClosed.curry (fst S Δ[0] ≫ φ)) = Functor.HomObj.ofNatTrans φ :=
  rfl

/-- Every vertex of the mapping space is a map. -/
theorem exists_homObj_ofNatTrans_eq (a : ((ihom S).obj Y) _⦋0⦌) :
    ∃ φ : S ⟶ Y, Functor.HomObj.ofNatTrans φ = a := by
  obtain ⟨φ, hφ⟩ := exists_curry_fst_comp_eq (SSet.yonedaEquiv.symm a)
  exact ⟨φ, (yonedaEquiv_curry_fst_comp φ).symm.trans
    ((congrArg SSet.yonedaEquiv hφ).trans (SSet.yonedaEquiv.apply_symm_apply a))⟩

/-- Maps to a Kan complex in one component of the mapping space are homotopic. -/
theorem nonempty_homotopy_of_π₀_mk_ofNatTrans_eq [SSet.KanComplex Y] {φ ψ : S ⟶ Y}
    (h : SSet.π₀.mk (X := (ihom S).obj Y) (Functor.HomObj.ofNatTrans φ) =
      SSet.π₀.mk (Functor.HomObj.ofNatTrans ψ)) : Nonempty (SSet.Homotopy φ ψ) := by
  obtain ⟨e⟩ := nonempty_edge_of_π₀_mk_eq _ h
  have c : ∀ θ : S ⟶ Y, SSet.const (Functor.HomObj.ofNatTrans θ) =
      MonoidalClosed.curry (fst S Δ[0] ≫ θ) := fun θ => SSet.yonedaEquiv.injective
    ((SSet.yonedaEquiv_const _).trans (yonedaEquiv_curry_fst_comp θ).symm)
  exact (exists_path_curry_iff_nonempty_homotopy φ ψ).1 ⟨SSet.yonedaEquiv.symm e.edge,
    (intervalVertex_zero_comp_edge e).trans (c φ), (intervalVertex_one_comp_edge e).trans (c ψ)⟩

/-- Spaces that are weakly equivalent over `B` meet the same path components of `B`. -/
theorem AreWeaklyEquivalentOver.exists_π₀_mk_eq {B : SSet.{u}} {U V : Over B}
    (h : AreWeaklyEquivalentOver U V) :
    (∀ u : U.left _⦋0⦌, ∃ v : V.left _⦋0⦌,
      SSet.π₀.mk (V.hom.app _ v) = SSet.π₀.mk (U.hom.app _ u)) ∧
    ∀ v : V.left _⦋0⦌, ∃ u : U.left _⦋0⦌,
      SSet.π₀.mk (U.hom.app _ u) = SSet.π₀.mk (V.hom.app _ v) := by
  induction h with
  | rel U V h =>
    obtain ⟨f, hf⟩ := h
    have w : ∀ u : U.left _⦋0⦌, V.hom.app _ (f.left.app _ u) = U.hom.app _ u := fun u =>
      congrArg (fun t => t.app (op ⦋0⦌) u) (Over.w f)
    refine ⟨fun u => ⟨f.left.app _ u, congrArg SSet.π₀.mk (w u)⟩, fun v => ?_⟩
    obtain ⟨u, hu⟩ := hf.bijective_mapπ₀.2 (SSet.π₀.mk v)
    obtain ⟨u, rfl⟩ := SSet.π₀.mk_surjective u
    exact ⟨u, (congrArg SSet.π₀.mk (w u)).symm.trans ((SSet.mapπ₀_mk _ _).symm.trans
      ((congrArg (SSet.mapπ₀ V.hom) hu).trans (SSet.mapπ₀_mk _ _)))⟩
  | refl U => exact ⟨fun u => ⟨u, rfl⟩, fun u => ⟨u, rfl⟩⟩
  | symm U V _ ih => exact ⟨ih.2, ih.1⟩
  | trans U V W _ _ ih₁ ih₂ =>
    refine ⟨fun u => ?_, fun w => ?_⟩
    · obtain ⟨v, hv⟩ := ih₁.1 u
      obtain ⟨w, hw⟩ := ih₂.1 v
      exact ⟨w, hw.trans hv⟩
    · obtain ⟨v, hv⟩ := ih₂.2 w
      obtain ⟨u, hu⟩ := ih₁.2 v
      exact ⟨u, hu.trans hv⟩

/-- **An equivariant map out of a free resolution.**  If two Kan complexes with an action are
equivalent over `Y`, by equivariant weak equivalences, then the free resolution of the second has an
equivariant map to the first that commutes with the maps to `Y` up to homotopy. -/
theorem exists_freeResolution_hom {G : SSet.{u}} [GrpObj G] [SSet.KanComplex Y]
    {P Q : Σ A : Mod SSet.{u} G, A.X ⟶ Y} [SSet.KanComplex P.1.X] [SSet.KanComplex Q.1.X]
    (h : CobordismLurie.AreEquivalentOver P Q) :
    ∃ f : freeResolution Q.1 ⟶ P.1,
      Nonempty (SSet.Homotopy ((freeResolutionProj Q.1).hom ≫ Q.2) (f.hom ≫ P.2)) := by
  have hS : CobordismLurie.IsLevelwiseFree G (freeResolution Q.1).X := fun c p g g' hg =>
    smulApp_universalSpace_injective G p.2 (congrArg Prod.snd hg)
  obtain ⟨u, hu⟩ := (areWeaklyEquivalentOver_equivariantValues hS h).exists_π₀_mk_eq.2
    (CobordismLow.equivariantVertex (freeResolutionProj Q.1).hom)
  obtain ⟨f, hf⟩ := exists_homObj_ofNatTrans_eq u.1
  have hf' : IsModHom G f := (isModHom_iff_smulApp _ _ _ _).2 fun n g p => by
    have e := u.2 n (SimplexCategory.const n.unop ⦋0⦌ 0).op g p
    rwa [← hf] at e
  refine ⟨⟨f⟩, nonempty_homotopy_of_π₀_mk_ofNatTrans_eq (Eq.trans ?_ (hu.symm.trans ?_))⟩
  · rfl
  · exact congrArg (fun a => SSet.π₀.mk (((ihom _).map P.2).app (op ⦋0⦌) a)) hf.symm

end HigherCat
