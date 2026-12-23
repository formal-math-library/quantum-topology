/-
Universality of the cocone read from a universal cocone on the part over an object.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Localisation.SliceUniversal
import Canon.Bridge.Proofs.FactorizationHomology.Value.UniversalValues

/-!
# Reading universal cocones

* `DiskFunctor.LinearStructure.Pick.isUniversal`: the cocone of a value at an object that is not
  large is universal.
* `DiskFunctor.LinearStructure.IsUniversal.of_inverse`: universality moves along an equivalence
  of vertices.
* `SliceReading.isUniversal_pathCocone`: if some cocone on the data reads as the cocone of a
  value, then a universal cocone on the data reads as a universal cocone with an action of paths.
-/

universe w vC uC

open CategoryTheory

noncomputable section

namespace FactorizationHomology.Bridge

namespace DiskFunctor.LinearStructure

variable {k : Type w} [CommRing k] {C : Type uC} [Category.{vC} C]
  [∀ X Y : C, TopologicalSpace (X ⟶ Y)] {hC : ContinuousComp C} {P : C → Prop}
  {F : DiskFunctor.{w, w + 1} hC P} {L : F.LinearStructure k}

/-- The cocone of a value at an object that is not large is universal. -/
theorem Pick.isUniversal {Large : C → Prop} {M : C} (p : L.Pick Large M) (hM : ¬ Large M) :
    L.IsUniversal (D := asPresentable p.value) p.col := by
  refine ⟨p.isLinearLeg, fun E G hG => ?_, fun E Φ Φ' e => ?_⟩
  · let f := p.out (asPr E) G hG (fun h => absurd h hM)
    exact ⟨{ functor := f.fn
             additive := f.good.1
             linear := f.good.2.1
             preservesColimits := f.good.2.2 }, ⟨f.filler⟩⟩
  · exact p.existsUnique (asPr E) (fun h => absurd h hM)
      ⟨Φ.additive, Φ.linear, Φ.preservesColimits⟩ ⟨Φ'.additive, Φ'.linear, Φ'.preservesColimits⟩ e

/-- Universality moves along an equivalence of vertices. -/
theorem IsUniversal.of_inverse {M : C} {D D' : Canon.PresentableLinearCategory.{w, w, w + 1} k}
    {G : F.PathCocone M D.carrier} {G' : F.PathCocone M D'.carrier} (hG : L.IsUniversal G)
    (Φ : D ⟶ D') (hΦ : Φ.functor.IsEquivalence) (Ψ : D' ⟶ D)
    (n : G.postcomp Φ.functor ≅ G') (n' : G'.postcomp Ψ.functor ≅ G) : L.IsUniversal G' := by
  refine ⟨fun X f => ((hG.isLinearLeg X f).comp_hom Φ).of_iso (PathCocone.appIso n X f),
    fun E G'' hG'' => ?_, fun E Ω Ω' e => ?_⟩
  · obtain ⟨Ω, ⟨i⟩⟩ := hG.exists_factor E G'' hG''
    exact ⟨Ψ ≫ Ω, ⟨(PathCocone.postcompComp G' Ψ.functor Ω.functor).symm ≪≫
      PathCocone.postcompMapIso n' Ω.functor ≪≫ i⟩⟩
  · let e₁ : G.postcomp (Φ ≫ Ω).functor ≅ G.postcomp (Φ ≫ Ω').functor :=
      (PathCocone.postcompComp G Φ.functor Ω.functor).symm ≪≫
        PathCocone.postcompMapIso n Ω.functor ≪≫ e ≪≫
          (PathCocone.postcompMapIso n Ω'.functor).symm ≪≫
            PathCocone.postcompComp G Φ.functor Ω'.functor
    have he₁ : ∀ X f x, (e₁.hom.hom.app X f).app x = Ω.functor.map ((n.hom.hom.app X f).app x) ≫
        (e.hom.hom.app X f).app x ≫ Ω'.functor.map ((n.inv.hom.app X f).app x) := fun X f x => by
      simp [e₁, PathCocone.postcompComp, PathCocone.postcompMapIso, PathCocone.postcompMap,
        PathCocone.isoMk]
      exact (Category.id_comp _).trans
        (congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (Category.comp_id _)))
    let W := (Functor.whiskeringLeft D.carrier D'.carrier E.carrier).obj Φ.functor
    have key : ∀ θ : Ω.functor ≅ Ω'.functor,
        (∀ X f x, θ.hom.app ((G'.cocone.leg X f).obj x) = (e.hom.hom.app X f).app x) ↔
          ∀ X f x, (W.mapIso θ).hom.app ((G.cocone.leg X f).obj x) =
            (e₁.hom.hom.app X f).app x := fun θ => by
      refine forall_congr' fun X => forall_congr' fun f => forall_congr' fun x => ?_
      let u := (PathCocone.appIso n X f).app x
      have hn : Ω.functor.map u.hom ≫ θ.hom.app _ = θ.hom.app _ ≫ Ω'.functor.map u.hom :=
        θ.hom.naturality u.hom
      rw [he₁]
      constructor
      · intro h
        refine (cancel_mono (Ω'.functor.mapIso u).hom).1 (hn.symm.trans ?_)
        refine (congrArg (_ ≫ ·) h).trans (Eq.symm ?_)
        exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
          ((congrArg (_ ≫ ·) (Ω'.functor.mapIso u).inv_hom_id).trans (Category.comp_id _))))
      · intro h
        refine (cancel_epi (Ω.functor.mapIso u).hom).1 (hn.trans ?_)
        refine (congrArg (· ≫ _) h).trans ?_
        exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
          ((congrArg (_ ≫ ·) (Ω'.functor.mapIso u).inv_hom_id).trans (Category.comp_id _))))
    obtain ⟨η, hη, hu⟩ := hG.existsUnique E (Φ ≫ Ω) (Φ ≫ Ω') e₁
    obtain ⟨θ, rfl⟩ : ∃ θ, W.mapIso θ = η := ⟨W.preimageIso η, Iso.ext (W.map_preimage η.hom)⟩
    exact ⟨θ, (key θ).2 hη, fun θ' h =>
      Iso.ext (W.map_injective (congrArg Iso.hom (hu (W.mapIso θ') ((key θ').1 h))))⟩

end DiskFunctor.LinearStructure

namespace SliceReading

open PrTensor PrTensor.PrOp.Fam DiskFunctor LinearStructure

variable {k : Type w} [CommRing k] {C : Type (w + 2)} [Category.{w + 1} C]
  [∀ X Y : C, TopologicalSpace (X ⟶ Y)] {hC : ContinuousComp C} {P : C → Prop}
  {F : DiskFunctor.{w, w + 1} hC P} {K : SSet.{w + 2}} {L : F.LinearStructure k}
  {Large : C → Prop} {hP : ∀ D : {D : C // P D}, ¬ Large D.1} {M : C} {T : CellMap k K}

/-- A universal cocone on the data reads as a universal cocone with an action of paths, as soon as
some cocone on the data reads as the cocone of a value. -/
theorem isUniversal_pathCocone (R : SliceReading L Large hP M T) (hF : F.IsStrictId)
    (hM : ¬ Large M) {p : L.Pick Large M} {G₀ : EdgeCocone T (single p.value)}
    (r : Reads R G₀ p.col) {E : Pr.{w, w, w + 1} k} {H : EdgeCocone T (single E)}
    (hH : H.IsUniversal) :
    L.IsUniversal (D := asPresentable E) (R.pathCocone H hF) := by
  let Q := R.pathCocone H hF
  let rH : Reads R H Q := readsPathCocone hF H
  obtain ⟨ψ, hψ, ⟨m⟩⟩ := hH.exists_fac (rfl : (single p.value).1 = 1) G₀
  obtain ⟨n', -⟩ := (rH.postcomp ψ hψ).exists_iso r m
  obtain ⟨hψ₁, hψ₂, hψ₃⟩ := additive_linear_preservesColimits_oneMap (rfl : single E = single E)
    (rfl : single p.value = single p.value) ψ hψ
  let Ψ : asPresentable E ⟶ asPresentable p.value :=
    { functor := memb rfl rfl ψ, additive := hψ₁, linear := hψ₂, preservesColimits := hψ₃ }
  have hp := p.isUniversal hM
  obtain ⟨Φ, ⟨n⟩⟩ := hp.exists_factor (asPresentable E) Q (R.isLinearLeg_legFun H)
  obtain ⟨θ, -, -⟩ := hp.existsUnique (asPresentable p.value) (Φ ≫ Ψ) (𝟙 _)
    ((PathCocone.postcompComp p.col Φ.functor Ψ.functor).symm ≪≫
      PathCocone.postcompMapIso n Ψ.functor ≪≫ n' ≪≫ (PathCocone.postcompId p.col).symm)
  obtain ⟨θ'⟩ : Nonempty ((Ψ ≫ Φ).functor ≅ 𝟭 E.carrier) := by
    let f : single E ⟶ single E :=
      Hom.ofFunctor (Ψ ≫ Φ).functor
        ⟨(Ψ ≫ Φ).additive, (Ψ ≫ Φ).linear, (Ψ ≫ Φ).preservesColimits⟩
    let g : single E ⟶ single E :=
      Hom.ofFunctor (𝟙 (asPresentable E) : asPresentable E ⟶ _).functor
        ⟨(𝟙 (asPresentable E) : asPresentable E ⟶ _).additive,
          (𝟙 (asPresentable E) : asPresentable E ⟶ _).linear,
          (𝟙 (asPresentable E) : asPresentable E ⟶ _).preservesColimits⟩
    have hf : IsUnaryHom f := fun _ => Option.some_ne_none _
    have hg : IsUnaryHom g := fun _ => Option.some_ne_none _
    let e : Q.postcomp (memb rfl rfl f) ≅ Q.postcomp (memb rfl rfl g) :=
      (PathCocone.postcompComp Q Ψ.functor Φ.functor).symm ≪≫
        PathCocone.postcompMapIso n' Φ.functor ≪≫ n ≪≫ (PathCocone.postcompId Q).symm
    obtain ⟨m₁, -⟩ := (rH.postcomp f hf).exists_hom (rH.postcomp g hg) e
    obtain ⟨γ, -⟩ := hH.exists_cell (rfl : (single E).1 = 1) m₁
    exact ⟨membCell rfl rfl γ⟩
  exact hp.of_inverse Φ
    (CategoryTheory.Equivalence.mk Φ.functor Ψ.functor θ.symm θ').isEquivalence_functor Ψ n n'

end SliceReading

end FactorizationHomology.Bridge

end
