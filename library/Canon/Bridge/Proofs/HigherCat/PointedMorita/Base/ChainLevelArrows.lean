import Canon.Bridge.Proofs.HigherCat.PointedMorita.Base.ChainArrows
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Base.ChainCells
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Formal.Companion
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Joint.GroundPoints

/-!
# Arrows of restrictions of a chain as arrows of the levels

For a Segal diagram over Segal's category the total of a chain of the ground diagram is a point of
a level at `⟨1⟩`.  Arrows between restrictions of the image of the chain correspond to arrows
between the images of that point, compatibly with composition and restriction; the images of
arrows of ground chains correspond to paths.

## Main definitions and results

* `HigherCat.GammaFibred.π₀_totalPoint_eq_of_isPath`
* `HigherCat.GammaFibred.IsLevelArrow`, `HigherCat.GammaFibred.exists_isLevelArrow_path`
-/

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat

namespace GammaFibred

open PointedMorita Bridge

variable {A : SegalGamma ⥤ SimplicialObject (SimplicialObject SSet.{u})} (hA : IsSegalDiagram A)

variable {n m k : ℕ}

/-- The point of the image of an object of a row. -/
theorem point_map_hom₂ (θ : ⦋m⦌ ⟶ ⦋n⦌)
    (z : (hoFunctor hA).obj (((1 : ℕ) : SegalGamma), op ⦋n⦌)) :
    (((hoFunctor hA).map (hom₂ (𝟙 _) θ.op)).toFunctor.obj z).point =
      levelMap (W := A.obj ((1 : ℕ) : SegalGamma)) θ z.point :=
  congrArg (fun t => (t.app (op ⦋0⦌)).app (op ⦋0⦌) z.point) (resMap_eq θ.op)

/-- Chains of the ground diagram whose images are joined by a path give points in one path
component. -/
theorem π₀_totalPoint_eq_of_isPath {x y : (chains (isSegalDiagram_ground hA)).Ob n}
    {f : (chains hA).Mor n} (hf : (weakCalculus hA).IsPath f)
    (hs : (chains hA).src f = (groundChainsMap hA).ob x)
    (ht : (chains hA).tgt f = (groundChainsMap hA).ob y) :
    SSet.π₀.mk (totalPoint hA x) = SSet.π₀.mk (totalPoint hA y) := by
  obtain ⟨f₀, rfl⟩ := hf
  rw [(groundChainsMap hA).src_mor] at hs
  rw [(groundChainsMap hA).tgt_mor] at ht
  rw [← groundChainsMap_ob_injective hA n hs, ← groundChainsMap_ob_injective hA n ht]
  exact (exists_mor_ground_iff hA _ _).1 ⟨f₀, rfl, rfl⟩

/-- The point of a ground chain, as an object of the row of the diagram. -/
noncomputable abbrev totalObj (X : (chains (isSegalDiagram_ground hA)).Ob n) :
    (hoFunctor hA).obj (((1 : ℕ) : SegalGamma), op ⦋n⦌) :=
  (⟨totalPoint hA X⟩ : HoPoint (hA.row ((1 : ℕ) : SegalGamma) (op ⦋n⦌)))

/-- This object is the image of the ground total. -/
theorem totalObj_eq (X : (chains (isSegalDiagram_ground hA)).Ob n) :
    totalObj hA X = ((hoFunctorMap (isSegalDiagram_ground hA) hA (groundMap A)).app
      (((1 : ℕ) : SegalGamma), op ⦋n⦌)).toFunctor.obj
        (Fam.total (hasSegalEquivalences_hoFunctor (isSegalDiagram_ground hA)) X) :=
  congrArg HoPoint.mk
    (constMap_app_zero_apply ((A.obj ((1 : ℕ) : SegalGamma)).obj (op ⦋n⦌)) _).symm

/-- The arrow from the point of a ground chain to the total of its image. -/
noncomputable abbrev totalStart (X : (chains (isSegalDiagram_ground hA)).Ob n) :
    totalObj hA X ⟶
      Fam.total (hasSegalEquivalences_hoFunctor hA) ((groundChainsMap hA).ob X) :=
  eqToHom (totalObj_eq hA X) ≫
    ((hoFunctorMap (isSegalDiagram_ground hA) hA (groundMap A)).app
      (((1 : ℕ) : SegalGamma), op ⦋n⦌)).toFunctor.map (𝟙 _) ≫
        Fam.mapTotal (hasSegalEquivalences_hoFunctor (isSegalDiagram_ground hA))
          (hasSegalEquivalences_hoFunctor hA)
          (hoFunctorMap (isSegalDiagram_ground hA) hA (groundMap A)) X

instance (X : (chains (isSegalDiagram_ground hA)).Ob n) : IsIso (totalStart hA X) :=
  IsIso.comp_isIso' inferInstance (IsIso.comp_isIso' inferInstance
    ((show ∀ Z : Fam (hoFunctor (isSegalDiagram_ground hA)) (op ⦋n⦌),
      IsIso (Fam.mapTotal (hasSegalEquivalences_hoFunctor (isSegalDiagram_ground hA))
        (hasSegalEquivalences_hoFunctor hA)
        (hoFunctorMap (isSegalDiagram_ground hA) hA (groundMap A)) Z) from
      fun _ => inferInstance) X))

/-- The arrow `u` of a level between two images of the point of a ground chain corresponds to the
arrow `f` between two restrictions of the image of the chain. -/
def IsLevelArrow (X : (chains (isSegalDiagram_ground hA)).Ob n) (θ φ : ⦋m⦌ ⟶ ⦋n⦌)
    (f : (chains hA).Mor m) (u : HoArrow ((A.obj ((1 : ℕ) : SegalGamma)) _⦋m⦌)) : Prop :=
  ∃ g, Fam.IsConjugateArrow (hasSegalEquivalences_hoFunctor hA) (totalStart hA X) θ.op φ.op f g ∧
    HoPoint.arrow (hZ := hA.row _ (op ⦋m⦌)) g = u

variable {hA} {X : (chains (isSegalDiagram_ground hA)).Ob n} {θ φ χ : ⦋m⦌ ⟶ ⦋n⦌}
  {f f' f'' : (chains hA).Mor m} {u v w : HoArrow ((A.obj ((1 : ℕ) : SegalGamma)) _⦋m⦌)}

/-- The source of a corresponding arrow. -/
theorem IsLevelArrow.src_eq (h : IsLevelArrow hA X θ φ f u) :
    u.src = levelMap θ (totalPoint hA X) := by
  obtain ⟨g, -, rfl⟩ := h
  exact point_map_hom₂ hA θ _

/-- The target of a corresponding arrow. -/
theorem IsLevelArrow.tgt_eq (h : IsLevelArrow hA X θ φ f u) :
    u.tgt = levelMap φ (totalPoint hA X) := by
  obtain ⟨g, -, rfl⟩ := h
  exact point_map_hom₂ hA φ _

/-- Corresponding arrows exist. -/
theorem exists_isLevelArrow (X : (chains (isSegalDiagram_ground hA)).Ob n) (θ φ : ⦋m⦌ ⟶ ⦋n⦌)
    (f : (chains hA).Mor m)
    (hs : (chains hA).src f = (chains hA).res θ ((groundChainsMap hA).ob X))
    (ht : (chains hA).tgt f = (chains hA).res φ ((groundChainsMap hA).ob X)) :
    ∃ u, IsLevelArrow hA X θ φ f u :=
  have ⟨g, hg⟩ := Fam.exists_isConjugateArrow (totalStart hA X) θ.op φ.op f hs ht
  ⟨_, g, hg, rfl⟩

/-- Corresponding arrows are unique. -/
theorem IsLevelArrow.unique (h : IsLevelArrow hA X θ φ f u) (h' : IsLevelArrow hA X θ φ f v) :
    u = v := by
  obtain ⟨g, hg, rfl⟩ := h
  obtain ⟨g', hg', rfl⟩ := h'
  rw [hg.unique hg']

/-- An identity corresponds to the identity. -/
theorem IsLevelArrow.eq_id (h : IsLevelArrow hA X θ θ f u)
    (hf : f = (chains hA).one ((chains hA).res θ ((groundChainsMap hA).ob X))) :
    u = HoArrow.id (levelMap θ (totalPoint hA X)) := by
  subst hf
  obtain ⟨g, hg, rfl⟩ := h
  rw [hg.unique (Fam.isConjugateArrow_one _ θ.op)]
  exact (HoPoint.arrow_id _).trans (congrArg HoArrow.id (point_map_hom₂ hA θ _))

/-- A composite corresponds to the composite. -/
theorem IsLevelArrow.comp (h : IsLevelArrow hA X θ φ f u) (h' : IsLevelArrow hA X φ χ f' v)
    {e : (chains hA).tgt f = (chains hA).src f'}
    (h'' : IsLevelArrow hA X θ χ ((chains hA).comp f f' e) w) : HoArrow.IsComposite u v w := by
  obtain ⟨g, hg, rfl⟩ := h
  obtain ⟨g', hg', rfl⟩ := h'
  obtain ⟨g'', hg'', rfl⟩ := h''
  rw [hg''.unique (hg.comp hg' e)]
  exact HoPoint.isComposite_arrow g g'

/-- A composite which is an identity corresponds to the identity. -/
theorem IsLevelArrow.comp_one (h : IsLevelArrow hA X θ φ f u) (h' : IsLevelArrow hA X φ θ f' v)
    {e : (chains hA).tgt f = (chains hA).src f'}
    (he : (chains hA).comp f f' e =
      (chains hA).one ((chains hA).res θ ((groundChainsMap hA).ob X))) :
    HoArrow.IsComposite u v (HoArrow.id (levelMap θ (totalPoint hA X))) := by
  obtain ⟨w, hw⟩ := exists_isLevelArrow X θ θ ((chains hA).comp f f' e)
    (by rw [he, (chains hA).src_one]) (by rw [he, (chains hA).tgt_one])
  exact hw.eq_id he ▸ h.comp h' hw

/-- An invertible arrow corresponds to an invertible one. -/
theorem IsLevelArrow.isIso (h : IsLevelArrow hA X θ φ f u) (hf : (chains hA).IsIso f) :
    u.IsIso := by
  obtain ⟨g, hg, rfl⟩ := h
  exact (HoPoint.isIso_iff g).1 (hg.isIso ((isIso_squareData_iff _ f).1 hf))

/-- An arrow with a section corresponds to one with a section. -/
theorem IsLevelArrow.exists_section (h : IsLevelArrow hA X θ φ f u)
    (hs : (chains hA).src f = (chains hA).res θ ((groundChainsMap hA).ob X))
    (ht : (chains hA).tgt f = (chains hA).res φ ((groundChainsMap hA).ob X))
    (hf : (chains hA).IsSplitEpi f) :
    ∃ s, HoArrow.IsComposite s u (HoArrow.id (levelMap φ (totalPoint hA X))) := by
  obtain ⟨g, hg, e⟩ := hf
  obtain ⟨s, hs'⟩ := exists_isLevelArrow X φ θ g
    (by rw [← (chains hA).src_comp g f hg, e, (chains hA).src_one, ht]) (hg.trans hs)
  exact ⟨s, hs'.comp_one h (e.trans (congrArg (chains hA).one ht))⟩

/-- Restrictions correspond to images, along named operators. -/
theorem IsLevelArrow.resM (h : IsLevelArrow hA X θ φ f u) {ψ ψ' : ⦋k⦌ ⟶ ⦋m⦌} (hψ : ψ' = ψ)
    {θ' φ' : ⦋k⦌ ⟶ ⦋n⦌} (hθ : ψ ≫ θ = θ') (hφ : ψ ≫ φ = φ') :
    IsLevelArrow hA X θ' φ' ((chains hA).resM ψ f)
      (u.map ((A.obj ((1 : ℕ) : SegalGamma)).map ψ'.op)) := by
  subst hψ hθ hφ
  obtain ⟨g, hg, rfl⟩ := h
  refine ⟨_, hg.resM ψ'.op, (HoPoint.arrow_eqToHom_comp_comp_eqToHom _ _ _).trans ?_⟩
  exact congrArg (fun t => HoArrow.map t (HoPoint.arrow g)) (resMap_eq ψ'.op)

/-- The image of an arrow of ground chains corresponds to a path. -/
theorem exists_isLevelArrow_path (X : (chains (isSegalDiagram_ground hA)).Ob n)
    (θ φ : ⦋m⦌ ⟶ ⦋n⦌) {f : (chains hA).Mor m} (hf : (weakCalculus hA).IsPath f)
    (hs : (chains hA).src f = (chains hA).res θ ((groundChainsMap hA).ob X))
    (ht : (chains hA).tgt f = (chains hA).res φ ((groundChainsMap hA).ob X)) :
    ∃ e : HoArrow (constSimplicialSpace (((A.obj ((1 : ℕ) : SegalGamma)) _⦋m⦌) _⦋0⦌)),
      e.src = levelMap θ (totalPoint hA X) ∧ e.tgt = levelMap φ (totalPoint hA X) ∧
      IsLevelArrow hA X θ φ f (e.map (constMap ((A.obj ((1 : ℕ) : SegalGamma)) _⦋m⦌))) := by
  obtain ⟨f₀, rfl⟩ := hf
  rw [(groundChainsMap hA).src_mor, ← (groundChainsMap hA).ob_res] at hs
  rw [(groundChainsMap hA).tgt_mor, ← (groundChainsMap hA).ob_res] at ht
  obtain ⟨g, hg⟩ := Fam.exists_isConjugateArrow
    (𝟙 (Fam.total (hasSegalEquivalences_hoFunctor (isSegalDiagram_ground hA)) X)) θ.op φ.op f₀
    (groundChainsMap_ob_injective hA m hs) (groundChainsMap_ob_injective hA m ht)
  refine ⟨HoPoint.arrow g, ground_resMap_apply θ (totalPoint hA X),
    ground_resMap_apply φ (totalPoint hA X), _,
    hg.map (hasSegalEquivalences_hoFunctor hA)
      (hoFunctorMap (isSegalDiagram_ground hA) hA (groundMap A)) (totalObj_eq hA X), ?_⟩
  exact HoPoint.arrow_eqToHom_comp_comp_eqToHom _ _ _

end GammaFibred

end HigherCat
