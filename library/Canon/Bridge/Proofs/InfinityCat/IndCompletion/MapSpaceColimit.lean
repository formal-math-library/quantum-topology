import Canon.Bridge.Proofs.Export.Higher.Cofinal
import Canon.Bridge.Proofs.InfinityCat.IndCompletion.CoconesOverValues
import Canon.Lemmas.InfinityCat.HomInitialStronglyInitial
import Canon.Lemmas.InfinityCat.OverSliceColimit
import Canon.Lemmas.SSet.CoconeSpaceAltSlice
import Canon.Lemmas.SSet.ContractibleCompact
import Canon.Lemmas.SSet.UliftWeakEquivalence

/-!
# Mapping spaces out of a colimit

If a functor `F` carries a colimit cocone `c` of `p` to a colimit cocone and is a homotopy
equivalence on the mapping spaces from every value of `p` to `y`, it is one on the mapping space
from the apex of `c` to `y`: maps out of the apex are the cocones with vertex `y`, by the span of
trivial fibrations from the slice under the vertex `c` of the slice under `p`.

See more: Lurie, *Higher topos theory*, proof of Proposition 5.3.5.11.

## Main results

* `InfinityCat.isHomotopyEquivalence_mapSpaceMap_coconeApex`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits
open SSet hiding Homotopy
open SSet.modelCategoryQuillen

namespace InfinityCat

variable {X Y K : SSet.{u}}

/-- Compositions of cocones with two maps compose. -/
theorem altSlice.postcomp_comp {C D E : SSet.{u}} (F : C ⟶ D) (G : D ⟶ E) {H : C ⟶ E}
    (hH : F ≫ G = H) {p : K ⟶ C} {p' : K ⟶ D} {p'' : K ⟶ E} (hp : p ≫ F = p')
    (hp' : p' ≫ G = p'') :
    altSlice.postcomp F hp ≫ altSlice.postcomp G hp' =
      altSlice.postcomp H (by rw [← hH, ← Category.assoc, hp, hp']) := by
  subst hH
  ext n s
  exact altSlice.obj_ext (Category.assoc _ _ _) (Category.assoc _ _ _)

/-- A trivial fibration over `B` is a weak equivalence on the fibres. -/
theorem isWeakEquivalence_map_of_trivialFibrations {S Q B Z : SSet.{u}} {s : S ⟶ Q}
    (hs : trivialFibrations s) {q : Q ⟶ B} {r : S ⟶ B} (h : s ≫ q = r) (c : Z ⟶ B) :
    Canon.IsWeakEquivalence (pullback.map r c q c s (𝟙 Z) (𝟙 B)
      (by rw [Category.comp_id, h]) (by rw [Category.comp_id, Category.id_comp])) := by
  subst h
  refine (HigherCat.Bridge.isWeakEquivalence_iff _).2
    ((SSet.Ulift.isWeakEquivalence_iff_higherCat _).1 (SSet.isWeakEquivalence_of_trivialFibrations
    (MorphismProperty.of_isPullback (P := (MorphismProperty.monomorphisms SSet.{u}).rlp)
      (IsPullback.of_bot (h₁₁ := pullback.fst (s ≫ q) c) (v₁₁ := pullback.map (s ≫ q) c q c s
        (𝟙 Z) (𝟙 B) (by rw [Category.comp_id]) (by rw [Category.comp_id, Category.id_comp])) ?_ ?_
        (IsPullback.of_hasPullback q c)) hs)))
  · rw [pullback.map, pullback.lift_snd, Category.comp_id]
    exact IsPullback.of_hasPullback _ _
  · rw [pullback.map, pullback.lift_fst]

variable [Quasicategory X] [Quasicategory Y]

/-- A functor that keeps a colimit and is a homotopy equivalence on the mapping spaces from the
values of the diagram to `y` is one on the mapping space from the apex to `y`. -/
theorem isHomotopyEquivalence_mapSpaceMap_coconeApex (F : X ⟶ Y) {p : K ⟶ X}
    {c : (coconeSpace p) _⦋0⦌} (hc : SSet.IsColimitCocone c) (hF : MapsToColimit F c)
    (y : X _⦋0⦌)
    (h : ∀ k : K _⦋0⦌,
      InfinityFoundations.IsHomotopyEquivalence (mapSpaceMap F (p.app _ k) y)) :
    InfinityFoundations.IsHomotopyEquivalence (mapSpaceMap F (coconeApex c) y) := by
  have := altSlice.quasicategory p
  have := altSlice.quasicategory (p ≫ F)
  let a := coconeApex c
  let v := altSlice.coconeVertexOf (coconeCylinder c) a (ι₀_coconeCylinder c)
    (ι₁_coconeCylinder c)
  let φ : altSlice p ⟶ altSlice (p ≫ F) := altSlice.postcomp F rfl
  have hv : IsHomInitial _ v :=
    ((isColimitCocone_iff_isStronglyInitial_coconeVertexOf _ _ _ _).1
      (isColimitCocone_of_sset hc)).isHomInitial
  have hv' : IsHomInitial _ (φ.app _ v) := by
    rw [show φ.app _ v = _ from altSlice.postcomp_app_coconeVertexOf F _ _ _ _]
    refine ((isColimitCocone_iff_isStronglyInitial_coconeVertexOf _ _ _ _).1 ?_).isHomInitial
    have h' := isColimitCocone_of_sset ((mapsToColimit_iff F c).1 hF)
    rwa [coconeCylinder_coconeSpaceMap, coconeApex_coconeSpaceMap] at h'
  -- the span of trivial fibrations over `X` and over `Y`
  let q := altSlice.forget p
  let q' := altSlice.forget (p ≫ F)
  have hφ : φ ≫ q' = q ≫ F := altSlice.postcomp_forget F rfl
  have hA : (SSet.const v : (Δ[0] : SSet.{u}) ⟶ _) ≫ q = SSet.const a := by
    rw [SSet.const_comp]
    exact congrArg SSet.const (SSet.yonedaEquiv_const a)
  have hA' : (SSet.const (φ.app _ v) : (Δ[0] : SSet.{u}) ⟶ _) ≫ q' =
      SSet.const (F.app _ a) := by
    rw [← SSet.const_comp v φ, Category.assoc, hφ, ← Category.assoc, hA, SSet.const_comp]
  let s := altSlice.forget (SSet.const v : (Δ[0] : SSet.{u}) ⟶ altSlice p)
  let s' := altSlice.forget (SSet.const (φ.app _ v) : (Δ[0] : SSet.{u}) ⟶ altSlice (p ≫ F))
  let π := altSlice.postcomp q hA
  let π' := altSlice.postcomp q' hA'
  let σ := altSlice.postcomp φ (SSet.const_comp (X := Δ[0]) v φ)
  let G := altSlice.postcomp F (SSet.const_comp (X := Δ[0]) a F)
  let cy : (Δ[0] : SSet.{u}) ⟶ X := SSet.const y
  let cy' : (Δ[0] : SSet.{u}) ⟶ Y := SSet.const (F.app _ y)
  have hy : 𝟙 _ ≫ cy' = cy ≫ F := (Category.id_comp _).trans (SSet.const_comp _ _).symm
  have hσs : σ ≫ s' = s ≫ φ := altSlice.postcomp_forget φ _
  have hσπ : σ ≫ π' = π ≫ G :=
    (altSlice.postcomp_comp φ q' hφ _ _).trans (altSlice.postcomp_comp q F rfl _ _).symm
  have hπ : π ≫ altSlice.forget _ = s ≫ q := altSlice.postcomp_forget q hA
  have hπ' : π' ≫ altSlice.forget _ = s' ≫ q' := altSlice.postcomp_forget q' hA'
  have hG : G ≫ altSlice.forget _ = altSlice.forget _ ≫ F := altSlice.postcomp_forget F _
  have hσ : σ ≫ s' ≫ q' = (s ≫ q) ≫ F := by
    rw [reassoc_of% hσs, hφ, Category.assoc]
  let sy := pullback.map (s ≫ q) cy q cy s (𝟙 _) (𝟙 _) (by rw [Category.comp_id])
    (by rw [Category.comp_id, Category.id_comp])
  let sy' := pullback.map (s' ≫ q') cy' q' cy' s' (𝟙 _) (𝟙 _) (by rw [Category.comp_id])
    (by rw [Category.comp_id, Category.id_comp])
  let πy := pullback.map (s ≫ q) cy (altSlice.forget _) cy π (𝟙 _) (𝟙 _)
    (by rw [Category.comp_id, hπ]) (by rw [Category.comp_id, Category.id_comp])
  let πy' := pullback.map (s' ≫ q') cy' (altSlice.forget _) cy' π' (𝟙 _) (𝟙 _)
    (by rw [Category.comp_id, hπ']) (by rw [Category.comp_id, Category.id_comp])
  let σy := pullback.map (s ≫ q) cy (s' ≫ q') cy' σ (𝟙 _) F hσ.symm hy.symm
  let φy := pullback.map q cy q' cy' φ (𝟙 _) F hφ.symm hy.symm
  let Gy := pullback.map (altSlice.forget _) cy (altSlice.forget _) cy' G (𝟙 _) F hG.symm hy.symm
  have e₁ : sy ≫ φy = σy ≫ sy' := by
    apply pullback.hom_ext
    · simp only [sy, φy, σy, sy', pullback.map, Category.assoc, pullback.lift_fst,
        pullback.lift_fst_assoc, hσs]
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  have e₂ : πy ≫ Gy = σy ≫ πy' := by
    apply pullback.hom_ext
    · simp only [πy, Gy, σy, πy', pullback.map, Category.assoc, pullback.lift_fst,
        pullback.lift_fst_assoc, hσπ]
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  have hσy : Canon.IsWeakEquivalence σy := by
    refine (Canon.IsWeakEquivalence.comp_iff_left (isWeakEquivalence_map_of_trivialFibrations
      (HomInitial.trivialFibrations_forget hv') rfl cy')).1 ?_
    refine Eq.subst (motive := Canon.IsWeakEquivalence) e₁ ?_
    exact (isWeakEquivalence_map_of_trivialFibrations (HomInitial.trivialFibrations_forget hv)
      rfl cy).comp (isWeakEquivalence_map_fibre_altSlice F p y h)
  have hGy : Canon.IsWeakEquivalence Gy := by
    refine (Canon.IsWeakEquivalence.comp_iff_right (isWeakEquivalence_map_of_trivialFibrations
      (altSlice.trivialFibrations_postcomp_vertex (altSlice.leftFibrations_forget p) v hA)
      hπ cy)).1 ?_
    refine Eq.subst (motive := Canon.IsWeakEquivalence) e₂.symm ?_
    exact hσy.comp (isWeakEquivalence_map_of_trivialFibrations
      (altSlice.trivialFibrations_postcomp_vertex (altSlice.leftFibrations_forget (p ≫ F))
        (φ.app _ v) hA') hπ' cy')
  -- the fibres are the mapping spaces
  obtain ⟨J, hJ, hJk⟩ := exists_isPullback_homSpace_altSlice a y
  obtain ⟨J', hJ', hJk'⟩ := exists_isPullback_homSpace_altSlice (F.app _ a) (F.app _ y)
  let M : homSpace X a y ⟶ homSpace Y (F.app _ a) (F.app _ y) := mapSpaceMap F a y
  have hM : Canon.IsWeakEquivalence M := by
    refine (Canon.IsWeakEquivalence.comp_iff_left
      (Canon.IsWeakEquivalence.of_isIso hJ'.isoPullback.hom)).1 ?_
    convert (Canon.IsWeakEquivalence.of_isIso hJ.isoPullback.hom).comp hGy using 1
    apply pullback.hom_ext
    · simp only [Gy, Category.assoc, pullback.map, IsPullback.isoPullback_hom_fst]
      obtain ⟨_, _, e⟩ := hJk (𝟙 _)
      obtain ⟨_, _, e'⟩ := hJk' M
      refine Eq.trans ?_ (congrArg (hJ.isoPullback.hom ≫ ·) (pullback.lift_fst _ _ _).symm)
      rw [IsPullback.isoPullback_hom_fst_assoc]
      rw [Category.id_comp] at e
      refine e'.trans (Eq.trans ?_ (congrArg (· ≫ G) e).symm)
      refine Eq.trans ?_ (altSlice.lift_postcomp ..).symm
      congr 1
      · simp only [Category.assoc]
        refine congrArg (snd Δ[0] _ ▷ Δ[1] ≫ (β_ _ _).hom ≫ ·) ?_
        refine Eq.trans (congrArg MonoidalClosed.uncurry ?_)
          (MonoidalClosed.uncurry_natural_right _ _)
        exact (pullback.lift_fst _ _ _).trans (congrArg (· ≫ _) (Category.id_comp _).symm)
      · exact (SSet.const_comp _ _).symm
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  have := kanComplex_homSpace_of_quasicategory a y
  have := kanComplex_homSpace_of_quasicategory (F.app _ a) (F.app _ y)
  exact Export.isHomotopyEquivalence_of_isWeakEquivalence (f := M)
    hM

end InfinityCat
