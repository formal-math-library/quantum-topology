/-
The legs of cocones at their own surface, compared along maps of unions of discs.
-/
import Canon.Bridge.Proofs.FactorizationHomology.DiscSystems.LegComparison
import Canon.Bridge.Proofs.FactorizationHomology.Smooth.ReadingNatural

/-!
# The legs at unions of discs

A cocone on disks over a union of discs has a leg at the identity.  An isomorphism of cocones over
a map of unions of discs compares these legs with the functor of the map, and composites of such
isomorphisms give composites of the comparisons.

## Main definitions

* `FactorizationHomology.Bridge.topLeg`: the leg at the identity.
* `FactorizationHomology.Bridge.topCell`: the comparison along a map.

## Main results

* `FactorizationHomology.Bridge.topCell_overComp`: comparisons compose.
* `FactorizationHomology.Bridge.isEquivalence_topLeg`: legs at the identity are equivalences when
  the values at the discs are universal.
-/

open CategoryTheory Limits MonoidalCategory Canon
open FactorizationHomology.Bridge.DiskFunctor

noncomputable section

namespace FactorizationHomology.Bridge

universe w u

variable {k : Type w} [CommRing k] {F : DiskFunctor.{w, w + 1} (C := Surface.{u} false)
    (Surface.continuous_comp false) (Surface.IsDiskUnion false)}
  {E E' E'' : PresentableLinearCategory.{w, w, w + 1} k}
  {U V W : {U : Surface.{u} false // U.IsDiskUnion false}}

/-- Two comparisons in turn, as a rearrangement. -/
theorem top_rearrange {B₁ B₂ : Type*} [Category B₁] [Category B₂] (Ψ : B₁ ⥤ B₂) {a₁ : B₁}
    {g g' : B₁} {μ : a₁ ⟶ g} {u : g ⟶ g'} {z z₀ : B₂} {φ : z ⟶ Ψ.obj a₁}
    {n₁ n₂ n₃ n₄ : B₂} {μ₁ : Ψ.obj g ⟶ n₁} {C' : n₁ ⟶ n₂} {uc : Ψ.obj g ⟶ Ψ.obj g'}
    {μ₂ : Ψ.obj g' ⟶ n₂} {cb : n₂ ⟶ n₃} (h : μ₁ ≫ C' = uc ≫ μ₂) (hu : uc = Ψ.map u)
    {p : n₄ ⟶ n₃} {cc' : n₁ ⟶ n₄} (hc : cc' ≫ p = C' ≫ cb) {q q' : n₁ ⟶ z₀} {cc : z₀ ⟶ n₄}
    (hq : q ≫ cc = cc') (hq' : q' = q) :
    ((φ ≫ 𝟙 _ ≫ Ψ.map μ ≫ 𝟙 _ ≫ μ₁ ≫ q') ≫ cc) ≫ p =
      φ ≫ Ψ.map (μ ≫ u) ≫ μ₂ ≫ cb := by
  subst hu hq' hq
  simp only [Category.id_comp, Category.assoc, Functor.map_comp] at hc ⊢
  rw [hc, reassoc_of% h]

/-- A tested functor between the targets of two universal functors which carries one to the other
is an equivalence. -/
theorem isEquivalence_of_isUniversal {k : Type w} [CommRing k] {T₀ : Type*} [Category T₀]
    {t : Tests k T₀} {P P' : Pr.{w, w, w+1} k} {T : T₀ ⥤ P.carrier} {T' : T₀ ⥤ P'.carrier}
    (hT : IsUniversal t (idTests P) T) (hT' : IsUniversal t (idTests P') T')
    {G : P.carrier ⥤ P'.carrier} (hG : IsTested (idTests P) (D := P') G) (e : T ⋙ G ≅ T') :
    G.IsEquivalence := by
  have hid (R : Pr.{w, w, w+1} k) : IsTested (idTests R) (D := R) (𝟭 R.carrier) :=
    isTested_id_iff.2 ⟨inferInstance, inferInstance, inferInstance⟩
  obtain ⟨H, hH, ⟨η⟩⟩ := hT'.exists_factor ((hT.tested (hid P)).of_iso (Functor.rightUnitor T))
  have hcomp {R R' R'' : Pr.{w, w, w+1} k} {Φ : R.carrier ⥤ R'.carrier}
      {Ψ : R'.carrier ⥤ R''.carrier} (h : IsTested (idTests R) (D := R') Φ)
      (h' : IsTested (idTests R') (D := R'') Ψ) : IsTested (idTests R) (D := R'') (Φ ⋙ Ψ) := by
    obtain ⟨_, _, _⟩ := isTested_id_iff.1 h
    obtain ⟨_, _, _⟩ := isTested_id_iff.1 h'
    exact isTested_id_iff.2 ⟨inferInstance, inferInstance, inferInstance⟩
  obtain ⟨u, -⟩ := hT.exists_iso (hid P) (hcomp hG hH)
    (Functor.rightUnitor T ≪≫ η.symm ≪≫ Functor.isoWhiskerRight e.symm H ≪≫
      Functor.associator T G H)
  obtain ⟨v, -⟩ := hT'.exists_iso (hcomp hH hG) (hid P')
    ((Functor.associator T' H G).symm ≪≫ Functor.isoWhiskerRight η G ≪≫ e ≪≫
      (Functor.rightUnitor T').symm)
  exact (CategoryTheory.Equivalence.mk G H u v).isEquivalence_functor

/-- The leg at the identity of a union of discs. -/
abbrev topLeg {B : Type*} [Category B] (G : F.PathCocone U.1 B) : F.obj U ⥤ B :=
  G.cocone.leg U (𝟙 U.1)

variable {G₀ : F.PathCocone U.1 E.carrier} {G : F.PathCocone V.1 E'.carrier}
  {G₂ : F.PathCocone W.1 E''.carrier} {Φ : E ⟶ E'} {Ψ : E' ⟶ E''} {Ω : E ⟶ E''}

/-- An isomorphism over a map compares the legs at the identities. -/
def topCell (a : U.1 ⟶ V.1) (m : G₀.postcomp Φ.functor ≅ G.precomp a) :
    topLeg G₀ ⋙ Φ.functor ≅ (F.map U V).obj ⟨a⟩ ⋙ topLeg G :=
  PathCocone.appIso m U (𝟙 U.1) ≪≫
    G.cocone.cell a (𝟙 V.1) (𝟙 U.1 ≫ a) ((Category.comp_id a).trans (Category.id_comp a).symm)

/-- The comparisons of composite isomorphisms are the composites. -/
theorem topCell_overComp (a : U.1 ⟶ V.1) (b : V.1 ⟶ W.1) (c : U.1 ⟶ W.1) (hc : a ≫ b = c)
    (φ : Ω.functor ≅ Φ.functor ⋙ Ψ.functor) (m : G₀.postcomp Φ.functor ≅ G.precomp a)
    (m' : G.postcomp Ψ.functor ≅ G₂.precomp b) (x : F.obj U) :
    (topCell c (overComp a b c hc φ m m')).hom.app x ≫
        (topLeg G₂).map ((F.mapComp a b c hc).hom.app x) =
      φ.hom.app ((topLeg G₀).obj x) ≫ Ψ.functor.map ((topCell a m).hom.app x) ≫
        (topCell b m').hom.app (((F.map U V).obj ⟨a⟩).obj x) := by
  have e : (𝟙 U.1 ≫ a) ≫ b = 𝟙 U.1 ≫ c := by simp [hc]
  have hb : a ≫ 𝟙 V.1 ≫ b = (𝟙 U.1 ≫ a) ≫ b := by simp
  have w : c ≫ 𝟙 W.1 = (𝟙 U.1 ≫ a) ≫ b := by simp [hc]
  exact top_rearrange Ψ.functor
    (congr_app (m'.hom.hom.comm a (𝟙 V.1) (𝟙 U.1 ≫ a)
      ((Category.comp_id a).trans (Category.id_comp a).symm)) x)
    (Category.comp_id _)
    ((G₂.cocone.cell_comp a b c (𝟙 W.1) (𝟙 V.1 ≫ b) ((𝟙 U.1 ≫ a) ≫ b) hc
      ((Category.comp_id b).trans (Category.id_comp b).symm) hb w x).symm)
    (G₂.cocone.eqToHom_cell c (𝟙 W.1) e w
      ((Category.comp_id c).trans (Category.id_comp c).symm) x)
    (eqToHom_app (congrArg (G₂.cocone.leg U) e) x)

section Equivalence

variable {A : Pr.{w, w, w+1} k} [MonoidalCategory A.carrier] [BraidedCategory A.carrier]
  [BalancedBraided A.carrier] {L : F.LinearStructure k}
  {Q : PlaneProducts F unionModel.{u} A.carrier} {hQ : Q.IsUniversal L} {hl : Q.Laws}
  {hG : ∀ X f, L.IsLinearLeg (G₀.cocone.leg X f)}
  {σ : DiscSystem.Cocone (DiscSystem.smooth U.1) A.carrier E.carrier k}

/-- At a union of discs the leg at the identity is an equivalence when the value at the discs is
universal. -/
theorem isEquivalence_topLeg (e : PlaneProducts.cocone (smoothUnionModel U.1) hQ hl G₀ hG ≅ σ)
    {n : ℕ} (ι : (unionModel.obj n).1 ≅ U.1) (y : TamePlanes U.1 n)
    (hy : (smoothUnionModel U.1).map n y = ι.hom)
    (hU : IsUniversal (piTests fun _ : Fin n => idTests A) (idTests (asPr E))
      ((σ.value n).obj ⟨y⟩)) : (topLeg G₀).IsEquivalence := by
  have hι : ((F.map (unionModel.obj n) U).obj ⟨ι.hom⟩).IsEquivalence :=
    F.isEquivalence_map_iso ι
  have : (G₀.cocone.leg (unionModel.obj n) ι.hom).IsEquivalence :=
    isEquivalence_of_isUniversal (hQ n) hU
      (PlaneProducts.isTested_leg (hG _ _))
      ((eqToIso (congrArg (fun f => Q.mult n ⋙ G₀.cocone.leg (unionModel.obj n) f) hy.symm)) ≪≫
        (e.hom.iso n).app ⟨y⟩)
  have := Functor.isEquivalence_of_iso
    (G₀.cocone.cell ι.hom (𝟙 U.1) ι.hom (Category.comp_id _))
  exact Functor.isEquivalence_of_comp_left ((F.map (unionModel.obj n) U).obj ⟨ι.hom⟩) (topLeg G₀)

end Equivalence

end FactorizationHomology.Bridge

end
