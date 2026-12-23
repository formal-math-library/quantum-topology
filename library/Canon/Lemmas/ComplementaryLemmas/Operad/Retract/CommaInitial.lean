import Canon.Lemmas.InfinityCat.Slice
import Canon.Lemmas.InfinityCat.SolutionSet.UnderObjectsEdge
import Canon.Lemmas.InfinityCat.UniversalArrowRestriction

/-!
# Initial objects of comma objects with a given arrow

A universal arrow `x ⟶ G d` is, with the object `d`, an initial object of the comma object of `x`
and `G`. The identity is a universal arrow to an isomorphism.

## Main definition and results

* `ComplementaryLemmas.Retract.arrowEdge`: the edge of an arrow.
* `ComplementaryLemmas.Retract.exists_isHomInitial_comma`: the initial object of a universal arrow.
* `ComplementaryLemmas.Retract.isUniversalArrow_of_isIso`: universal arrows to isomorphisms.
-/

universe u

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Simplicial
  Opposite SSet

noncomputable section

namespace ComplementaryLemmas.Retract

/-- The edge of an arrow. -/
def arrowEdge {B : SSet.{u}} (z : (SimplicialCategory.sHom Δ[1] B) _⦋0⦌) : B _⦋1⦌ :=
  yonedaEquiv (lift (𝟙 Δ[1]) (stdSimplex.isTerminalObj₀.from _) ≫
    Functor.homObjEquiv _ _ _ (Functor.functorHomEquiv _ _ _ (yonedaEquiv.symm z)))

/-- The arrow of a vertex of a comma object is the cylinder over it. -/
theorem arrowEdge_toArrow {B D E : SSet.{u}} {p : E ⟶ B} {q : D ⟶ B} (v : (comma p q) _⦋0⦌) :
    arrowEdge ((comma.toArrow p q).app _ v) = SSet.yonedaEquiv
      (lift (stdSimplex.isTerminalObj₀.from _) (𝟙 Δ[1]) ≫
        commaCylinder (SSet.yonedaEquiv.symm v)) := by
  have h : SSet.yonedaEquiv.symm ((comma.toArrow p q).app _ v) =
      SSet.yonedaEquiv.symm v ≫ comma.toArrow p q := (SSet.yonedaEquiv_symm_comp _ _).symm
  unfold arrowEdge
  rw [h]
  rfl

/-- The comma object of the arrows out of a vertex maps to the objects under the vertex by an
isomorphism that keeps the object and the arrow. -/
theorem exists_isIso_comma_to_underObjects {B D : SSet.{u}} (G : D ⟶ B) (x : B _⦋0⦌) :
    ∃ Φ : comma (SSet.const (X := (Δ[0] : SSet.{u})) x) G ⟶ InfinityCat.underObjects G x,
      IsIso Φ ∧ Φ ≫ InfinityCat.underObjects.base G x = comma.toProd _ G ≫ snd _ _ ∧
        InfinityCat.underObjects.homotopy Φ = commaCylinder (𝟙 _) := by
  let Φ : comma (SSet.const (X := (Δ[0] : SSet.{u})) x) G ⟶ InfinityCat.underObjects G x :=
    InfinityCat.underObjects.mk (comma.toProd _ G ≫ snd _ _) (commaCylinder (𝟙 _))
      (by rw [ι₀_commaCylinder]; simp only [comp_const])
      (by rw [ι₁_commaCylinder, Category.id_comp, Category.assoc])
  have hb : Φ ≫ InfinityCat.underObjects.base G x = comma.toProd _ G ≫ snd _ _ :=
    InfinityCat.underObjects.mk_base _ _ _ _
  have hh {T : SSet.{u}} (f : T ⟶ comma (SSet.const (X := (Δ[0] : SSet.{u})) x) G) :
      InfinityCat.underObjects.homotopy (f ≫ Φ) = commaCylinder f := by
    rw [InfinityCat.underObjects.homotopy_comp, InfinityCat.underObjects.homotopy_mk,
      ← commaCylinder_comp, Category.comp_id]
  refine ⟨Φ, (isIso_iff_yoneda_map_bijective Φ).2 fun T => ⟨fun f f' h => ?_, fun g => ?_⟩, hb,
    by rw [← hh, Category.id_comp]⟩
  · refine comma_hom_ext (by rw [← hh, ← hh]; exact congrArg _ h)
      (CartesianMonoidalCategory.hom_ext _ _ (stdSimplex.isTerminalObj₀.hom_ext _ _) ?_)
    rw [Category.assoc, Category.assoc, ← hb]
    exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) h)).trans (Category.assoc _ _ _)
  · obtain ⟨f, hc, hp⟩ := exists_commaCylinder_eq (p := SSet.const (X := (Δ[0] : SSet.{u})) x)
      (q := G) (lift (stdSimplex.isTerminalObj₀.from _) (g ≫ InfinityCat.underObjects.base G x))
      (InfinityCat.underObjects.homotopy g)
      (by rw [(InfinityCat.underObjects.homotopy_ends g).1]; simp only [comp_const])
      (by rw [(InfinityCat.underObjects.homotopy_ends g).2, lift_snd_assoc])
    exact ⟨f, InfinityCat.underObjects.hom_ext
      (by rw [Category.assoc, hb, ← Category.assoc, hp, lift_snd]) ((hh f).trans hc)⟩

/-- A universal arrow is an initial object of the comma object of its source and the functor. -/
theorem exists_isHomInitial_comma {B D : SSet.{u}} [Quasicategory B] [Quasicategory D]
    (G : D ⟶ B) {x : B _⦋0⦌} {d : D _⦋0⦌} (e : Edge x (G.app _ d))
    (he : InfinityCat.IsUniversalArrow G e) :
    ∃ v : (comma (SSet.const (X := (Δ[0] : SSet.{u})) x) G) _⦋0⦌, IsHomInitial _ v ∧
      (comma.toProd _ _ ≫ snd _ _).app _ v = d ∧
      arrowEdge ((comma.toArrow _ _).app _ v) = e.edge := by
  obtain ⟨Φ, hΦ, hb, hh⟩ := exists_isIso_comma_to_underObjects G x
  have := InfinityCat.underObjects.quasicategory G x
  have : Quasicategory (comma (SSet.const (X := (Δ[0] : SSet.{u})) x) G) :=
    InfinityCat.quasicategory_of_iso (asIso Φ).symm
  obtain ⟨v, hv⟩ : ∃ v, Φ.app _ v = InfinityCat.underObjects.ofEdge e :=
    ⟨(inv Φ).app _ (InfinityCat.underObjects.ofEdge e), by
      rw [← NatTrans.comp_app_apply, IsIso.inv_hom_id]; rfl⟩
  refine ⟨v, InfinityCat.IsStronglyInitial.isHomInitial
    ((InfinityCat.isStronglyInitial_app_iff_of_isIso Φ v).1 ?_), ?_, ?_⟩
  · rw [hv]
    exact InfinityCat.underObjects.isStronglyInitial_of_isUniversalArrow he
  · rw [← hb, NatTrans.comp_app_apply, hv]
    exact InfinityCat.underObjects.base_ofEdge e
  · have hc : commaCylinder (SSet.yonedaEquiv.symm v) =
        snd Δ[0] Δ[1] ≫ SSet.yonedaEquiv.symm e.edge := by
      rw [← Category.comp_id (SSet.yonedaEquiv.symm v), commaCylinder_comp, ← hh,
        ← InfinityCat.underObjects.homotopy_comp, SSet.yonedaEquiv_symm_comp, hv,
        InfinityCat.underObjects.ofEdge, Equiv.symm_apply_apply,
        InfinityCat.underObjects.homotopy_mk]
    rw [arrowEdge_toArrow, hc, lift_snd_assoc, Category.id_comp, Equiv.apply_symm_apply]

/-- An identity is a universal arrow to an isomorphism. -/
theorem isUniversalArrow_of_isIso {B D : SSet.{u}} [Quasicategory B] (G : D ⟶ B) [IsIso G]
    {x : B _⦋0⦌} {d : D _⦋0⦌} (e : Edge x (G.app _ d)) (he : e.edge = B.σ 0 x) :
    InfinityCat.IsUniversalArrow G e := by
  have hx : G.app _ d = x := by
    have h := e.tgt_eq
    rw [he] at h
    exact h.symm.trans (SSet.δ_comp_σ_self_apply (0 : Fin 1) x)
  subst hx
  obtain rfl : e = Edge.id _ := Edge.ext he
  intro z
  refine ⟨InfinityCat.mapSpaceMap G d z, (InfinityCat.isComparisonMap_iff _).2 ?_, ?_⟩
  · have he : InfinityCat.edgeCls (Edge.id (G.app _ d)) (SSet.mapSpace D d z) = 𝟙 _ :=
      InfinityCat.constCls_id _ _
    rw [he, Category.id_comp]
    refine congrArg Truncated.HomotopyCategory.homMk
      (Truncated.Edge.ext (congrArg InfinityCat.TwoCells.funSimplex ?_))
    rw [InfinityCat.MapSpace.family_id]
    exact (InfinityCat.whiskerRight_mapSpaceMap_comp_eval G d z).symm
  · have : IsIso (InfinityCat.mapSpaceMap G d z) := by
      unfold InfinityCat.mapSpaceMap
      have : IsIso (G ⊗ₘ G) := inferInstance
      have : IsIso ((ihom Δ[1]).map G) := inferInstance
      exact pullback.map_isIso _ _ _ _ _ _ _ _ _
    exact ⟨inv _, ⟨by rw [IsIso.hom_inv_id]; exact SSet.RelativeMorphism.Homotopy.refl _⟩,
      ⟨by rw [IsIso.inv_hom_id]; exact SSet.RelativeMorphism.Homotopy.refl _⟩⟩

end ComplementaryLemmas.Retract
