import Canon.Bridge.Proofs.HigherCat.Morita.GammaFamily
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Rows.Fibres
import Canon.Bridge.Proofs.InfinityCat.Directions.Cells
import Canon.Bridge.Proofs.InfinityCat.Rectification.ElementsEquivalence

/-!
# Maps over the base into the powers are tuples

For a symmetric monoidal infinity-category `q` the maps over `N((Δⁿ)ᵒᵖ)` into the `m`-th power
form, up to categorical equivalence, the `m`-fold product of those into the first power. The
powers are joined through slice sections to the relative nerves of the rectified diagrams, whose
values at `⟨m⟩` are products up to equivalence.

## Main results

* `SSet.isCategoricalEquivalence_mapNat`
* `HigherCat.Bridge.isCategoricalEquivalence_lift_overHomMap_deltaPower`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory Opposite Limits InfinityCat
open InfinityCat.Rectification
open Canon (MultiSimplex relativeNerve)

namespace SSet

/-- A map to a product which is bijective on simplices is an isomorphism. -/
theorem isIso_piLift_of_bijective {ι : Type} {X : SSet.{u}} {A : ι → SSet.{u}} {π : ∀ i, X ⟶ A i}
    (hπ : ∀ m, Function.Bijective fun (x : X.obj m) i => (π i).app m x) :
    IsIso (Pi.lift π) := by
  obtain ⟨g, hg⟩ := exists_hom_of_bijective hπ fun i => Pi.π A i
  exact ⟨g, hom_ext_of_bijective hπ fun i => by simp [hg i],
    Pi.hom_ext _ _ fun i => by simp [hg i]⟩

/-- The target of a trivial fibration from a quasicategory is one. -/
theorem quasicategory_of_rlp_source {E B : SSet.{u}} [Quasicategory E] {p : E ⟶ B}
    (hp : (MorphismProperty.monomorphisms SSet.{u}).rlp p) : Quasicategory B where
  hornFilling' m i σ₀ h0 hn := by
    obtain ⟨l, -, hl⟩ := InfinityCat.exists_lift_of_rlp_mono hp
      ((⊥ : (Λ[m + 2, i] : SSet.{u}).Subcomplex).ι) (Subcomplex.isInitialBot.to E) σ₀
      (Subcomplex.isInitialBot.hom_ext _ _)
    obtain ⟨σ, hσ⟩ := Quasicategory.hornFilling h0 hn l
    exact ⟨σ ≫ p, by rw [← hl, hσ, Category.assoc]⟩

/-- Maps to products correspond along equivalences of the sources and of the factors. -/
theorem isCategoricalEquivalence_piLift_iff {ι : Type} [Finite ι] {A A' : SSet.{u}}
    {B B' : ι → SSet.{u}} [Quasicategory A] [Quasicategory A'] [∀ i, Quasicategory (B i)]
    [∀ i, Quasicategory (B' i)] {e : A ⟶ A'} (he : IsCategoricalEquivalence_o e)
    {e' : ∀ i, B i ⟶ B' i} (he' : ∀ i, IsCategoricalEquivalence_o (e' i)) (f : ∀ i, A ⟶ B i)
    (g : ∀ i, A' ⟶ B' i) (w : ∀ i, f i ≫ e' i = e ≫ g i) :
    IsCategoricalEquivalence_o (Pi.lift f) ↔ IsCategoricalEquivalence_o (Pi.lift g) := by
  have : Quasicategory (∏ᶜ B) := quasicategory_pi
  have : Quasicategory (∏ᶜ B') := quasicategory_pi
  have hp := IsCategoricalEquivalence_o.piMap (fun i => ‹∀ i, Quasicategory (B i)› i)
    (fun i => ‹∀ i, Quasicategory (B' i)› i) e' he'
  have eq : Pi.lift f ≫ Limits.Pi.map e' = e ≫ Pi.lift g :=
    Pi.hom_ext _ _ fun i => by simp [w i]
  exact ⟨fun h => .of_comp_left he (eq ▸ h.comp hp), fun h => .of_comp hp (eq ▸ he.comp h)⟩

/-- A levelwise categorical equivalence of diagrams of quasicategories gives one of relative
nerves. -/
theorem isCategoricalEquivalence_mapNat {I : Type} [SmallCategory I] {F G : I ⥤ SSet.{u}}
    (hF : ∀ i, Quasicategory (F.obj i)) (hG : ∀ i, Quasicategory (G.obj i)) (α : F ⟶ G)
    (h : ∀ i, IsCategoricalEquivalence_o (α.app i)) :
    IsCategoricalEquivalence_o (Canon.RelativeNerve.mapNat α) := by
  let H := pathDiagram α
  have hs : ∀ i, (MorphismProperty.monomorphisms SSet.{u}).rlp ((pathDiagramStart α).app i) :=
    fun i => have := hG i; rlp_pathStart (α.app i)
  have hH : ∀ i, Quasicategory (H.obj i) := fun i => have := hF i; quasicategory_of_rlp (hs i)
  have := Canon.RelativeNerve.quasicategory_relativeNerve F hF
  have := Canon.RelativeNerve.quasicategory_relativeNerve G hG
  have := Canon.RelativeNerve.quasicategory_relativeNerve H hH
  have he : ∀ i, (MorphismProperty.monomorphisms SSet.{u}).rlp ((pathDiagramEnd α).app i) :=
    fun i => have := hF i; have := hG i; rlp_pathEnd (h i).hasHomotopyLifts
  have hc : IsCategoricalEquivalence_o (Canon.RelativeNerve.mapNat (pathDiagramConst α)) := by
    refine .of_comp (isCategoricalEquivalence_of_rlp
      (Canon.RelativeNerve.rlp_mapNat (α := pathDiagramStart α) hs)) ?_
    rw [show Canon.RelativeNerve.mapNat (pathDiagramConst α) ≫
        Canon.RelativeNerve.mapNat (pathDiagramStart α) = 𝟙 _ from
      SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl]
    exact isCategoricalEquivalence_of_rlp (MorphismProperty.of_isIso _ (𝟙 _))
  have e : Canon.RelativeNerve.mapNat (pathDiagramConst α) ≫
      Canon.RelativeNerve.mapNat (pathDiagramEnd α) = Canon.RelativeNerve.mapNat α := by
    refine Eq.trans (SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl)
      (congrArg Canon.RelativeNerve.mapNat (NatTrans.ext (funext fun c =>
        constPath_pathEnd (α.app c)) : pathDiagramConst α ≫ pathDiagramEnd α = α))
  exact e ▸ hc.comp (isCategoricalEquivalence_of_rlp
    (Canon.RelativeNerve.rlp_mapNat (α := pathDiagramEnd α) he))

end SSet

namespace HigherCat.Bridge

variable {n : ℕ} {O : SSet.{u}} (t : O ⟶ NDelta.{u} n)

/-- For a levelwise product of diagrams, maps over the base into the relative nerve are tuples of
maps into those of the factors. -/
theorem bijective_overHomMap_mapNat {ι : Type} {P : (MultiSimplex n)ᵒᵖ ⥤ SSet.{u}}
    {G : ι → (MultiSimplex n)ᵒᵖ ⥤ SSet.{u}} (π : ∀ i, P ⟶ G i)
    (hπ : ∀ k m, Function.Bijective fun (x : (P.obj k).obj m) i => ((π i).app k).app m x)
    (m : SimplexCategoryᵒᵖ) :
    Function.Bijective fun (x : (overHom t (diagramBase P) : SSet.{u}).obj m) i =>
      (overHomMap t (Canon.RelativeNerve.mapNat (π i)) (mapNat_diagramBase (π i))).app m x := by
  refine bijective_overHomMap t _ _ (fun {a} s s' hb h => ?_) (fun {a} b c hc => ?_) m
  · obtain ⟨bs, fs, cs⟩ := s
    obtain ⟨bs', fs', cs'⟩ := s'
    obtain rfl : bs = bs' := congrArg
      (fun r : ComposableArrows (DeltaN.{u} n)ᵒᵖ a.unop.len => r ⋙ (downFunctor n).op) hb
    refine Canon.RelativeNerve.Simplex.ext rfl (heq_of_eq (funext fun j =>
      (hπ _ _).1 (funext fun i => ?_)))
    exact congrFun (eq_of_heq (Canon.RelativeNerve.Simplex.ext_iff.1 (h i)).2) j
  · let B : ComposableArrows (MultiSimplex n)ᵒᵖ a.unop.len := b ⋙ (downFunctor n).op
    have hB : ∀ i, (c i).base = B := fun i => congrArg
      (fun r : ComposableArrows (DeltaN.{u} n)ᵒᵖ a.unop.len => r ⋙ (downFunctor n).op) (hc i)
    have key : ∀ i, ∃ s : Canon.RelativeNerve.Simplex (G i) a.unop.len, s = c i ∧ s.base = B :=
      fun i => ⟨c i, rfl, hB i⟩
    choose f hf using fun i => (show ∃ f : ∀ j : Fin (a.unop.len + 1),
        ((G i).obj (B.obj j)).obj (op ⦋(j : ℕ)⦌), ∃ hf, (⟨B, f, hf⟩ :
          Canon.RelativeNerve.Simplex (G i) a.unop.len) = c i from by
      obtain ⟨⟨bs, fs, cs⟩, hs, rfl⟩ := key i
      exact ⟨fs, cs, hs⟩)
    choose g hg using fun j => (hπ (B.obj j) (op ⦋((j : Fin (a.unop.len + 1)) : ℕ)⦌)).2
      fun i => f i j
    have hg' : ∀ i j, ((π i).app _).app _ (g j) = f i j := fun i j => congrFun (hg j) i
    have hcompat : ∀ (i j : Fin (a.unop.len + 1)) (h : i ≤ j),
        (P.map (B.map (homOfLE h))).app _ (g i) =
          (P.obj (B.obj j)).map (Canon.RelativeNerve.initialIncl h).op (g j) := fun i j h => by
      refine (hπ _ _).1 (funext fun r => ?_)
      refine (ConcreteCategory.congr_hom (NatTrans.congr_app ((π r).naturality _) _) (g i)).trans ?_
      refine Eq.trans ?_ (NatTrans.naturality_apply ((π r).app (B.obj j)) _ (g j)).symm
      exact ((congrArg _ (hg' r i)).trans ((hf r).1 i j h)).trans (congrArg _ (hg' r j).symm)
    refine ⟨⟨B, g, hcompat⟩, ?_, fun i => ?_⟩
    · rfl
    · exact Eq.trans (b := (⟨B, f i, (hf i).1⟩ : Canon.RelativeNerve.Simplex (G i) a.unop.len))
        (Canon.RelativeNerve.Simplex.ext rfl (heq_of_eq (funext (hg' i)))) (hf i).2

variable {V : SSet.{u}} {q : V ⟶ NFin.{u}} (hq : InfinityCat.IsSymmetricMonoidal q)

include hq

/-- Maps over the base into the rectified diagram at `⟨m⟩` are tuples of maps into the one at
`⟨1⟩`, up to categorical equivalence. -/
theorem isCategoricalEquivalence_lift_overHomMap_gammaDiagrams (m : ℕ) :
    SSet.IsCategoricalEquivalence_o (Pi.lift fun β : Fin m =>
      overHomMap t ((diagramFamily (gammaDiagrams q n)).map (SegalGamma.segalMorphism m β))
        (mapNat_diagramBase _)) := by
  let F := gammaDiagrams q n
  let f := fun β : Fin m => F.map (SegalGamma.segalMorphism m β)
  let P : (MultiSimplex n)ᵒᵖ ⥤ SSet.{u} := ∏ᶜ fun _ : Fin m => F.obj (1 : ℕ)
  let π : Fin m → (P ⟶ F.obj (1 : ℕ)) := Pi.π fun _ : Fin m => F.obj (1 : ℕ)
  let φ : F.obj (m : ℕ) ⟶ P := Pi.lift f
  have hπ : ∀ k a, Function.Bijective fun (x : (P.obj k).obj a) i => ((π i).app k).app a x :=
    fun k => SSet.bijective_of_isLimit_fan
      (isLimitFanMkObjOfIsLimit ((evaluation _ SSet.{u}).obj k) _ _ (productIsProduct _))
  have hF := quasicategory_gammaDiagrams hq (n := n)
  have hP : ∀ k, SSet.Quasicategory (P.obj k) :=
    fun k => SSet.quasicategory_of_bijective (hπ k) fun _ => hF (1 : ℕ) k
  have hφ : ∀ k, SSet.IsCategoricalEquivalence_o (φ.app k) := fun k => by
    have := hF (m : ℕ) k
    have := hP k
    have := hF (1 : ℕ) k
    have : SSet.Quasicategory (∏ᶜ fun _ : Fin m => (F.obj (1 : ℕ)).obj k) := SSet.quasicategory_pi
    have := SSet.isIso_piLift_of_bijective (hπ k)
    refine .of_comp (SSet.isCategoricalEquivalence_of_rlp
      (MorphismProperty.of_isIso _ (Pi.lift fun i => (π i).app k))) ?_
    refine (congrArg SSet.IsCategoricalEquivalence_o (Pi.hom_ext _ _ fun i => ?_)).mp
      (segal_gammaDiagrams hq m k)
    simp [φ, π, f, F, ← NatTrans.comp_app]
  have := innerFibration_diagramBase (hF (m : ℕ))
  have := innerFibration_diagramBase (hF (1 : ℕ))
  have := innerFibration_diagramBase hP
  have hmap := isCategoricalEquivalence_overHomMap t (Canon.RelativeNerve.mapNat φ)
    (mapNat_diagramBase φ) (SSet.isCategoricalEquivalence_mapNat (hF _) hP φ hφ)
  have := SSet.isIso_piLift_of_bijective (bijective_overHomMap_mapNat t π hπ)
  refine (congrArg SSet.IsCategoricalEquivalence_o (Pi.hom_ext _ _ fun i => ?_)).mp
    (hmap.comp_isIso (Pi.lift fun i => overHomMap t (Canon.RelativeNerve.mapNat (π i))
      (mapNat_diagramBase (π i))))
  refine ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Pi.lift_π _ i))).trans
    (Eq.trans ?_ (Pi.lift_π (fun β : Fin m => overHomMap t
      ((diagramFamily (gammaDiagrams q n)).map (SegalGamma.segalMorphism m β))
        (mapNat_diagramBase _)) i).symm)
  refine (overHomMap_comp t _ (mapNat_diagramBase (π i)) _ (mapNat_diagramBase φ)
    (mapNat_diagramBase (φ ≫ π i))).trans ?_
  have e : Canon.RelativeNerve.mapNat φ ≫ Canon.RelativeNerve.mapNat (π i) =
      Canon.RelativeNerve.mapNat (f i) :=
    Eq.trans (SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl)
      (congrArg Canon.RelativeNerve.mapNat (Pi.lift_π f i))
  exact (cancel_mono (overHom t (diagramBase (F.obj (1 : ℕ)))).ι).1
    ((SSet.Subcomplex.lift_ι _ _).trans ((congrArg (fun g => (overHom t _).ι ≫ (ihom O).map g)
      e).trans (SSet.Subcomplex.lift_ι _ _).symm))

/-- Maps over the base into the `m`-th power are tuples of maps into the first, up to categorical
equivalence. -/
theorem isCategoricalEquivalence_lift_overHomMap_deltaPower (m : ℕ) :
    SSet.IsCategoricalEquivalence_o (Pi.lift fun β : Fin m =>
      overHomMap t (deltaPowerMap q n (SegalGamma.segalMorphism m β))
        (deltaPowerMap_proj q n (SegalGamma.segalMorphism m β))) := by
  have iP := innerFibration_deltaPower_proj hq (n := n)
  have iW := innerFibration_gammaSections hq (n := n)
  have iR := fun k : SegalGamma => innerFibration_diagramBase (quasicategory_gammaDiagrams hq
    (n := n) k)
  have := iP (m : ℕ)
  have := iP (1 : ℕ)
  have := iW (m : ℕ)
  have := iW (1 : ℕ)
  have := iR (m : ℕ)
  have := iR (1 : ℕ)
  have eR := fun k : SegalGamma => @isCategoricalEquivalence_overHomMap n _ _ O t
    (diagramBase ((gammaDiagrams q n).obj k)) _ (iR k) (iW k) _
    (gammaToRelative_diagramBase q n k)
    (isCategoricalEquivalence_gammaToRelative hq.isCoCartesianFibration n k)
  have h : SSet.IsCategoricalEquivalence_o (Pi.lift fun β : Fin m =>
      overHomMap t ((gammaSections q n).map (SegalGamma.segalMorphism m β))
        (gammaSections_map_proj q n _)) := by
    refine (SSet.isCategoricalEquivalence_piLift_iff (eR (m : ℕ)) (fun _ => eR (1 : ℕ)) _ _
      fun β => ?_).2 (isCategoricalEquivalence_lift_overHomMap_gammaDiagrams t hq m)
    refine (cancel_mono (overHom t (diagramBase ((gammaDiagrams q n).obj (1 : ℕ)))).ι).1 ?_
    exact congrArg ((overHom t _).ι ≫ ·) (((ihom O).map_comp _ _).symm.trans ((congrArg _
      ((gammaToRelative q n).naturality (SegalGamma.segalMorphism m β))).trans
        ((ihom O).map_comp _ _)))
  have eP := fun k : SegalGamma => @isCategoricalEquivalence_overHomMap n _ _ O t
    (deltaPower.proj q n k) _ (iP k) (iW k) _ (gammaToPower_proj q n k)
    (isCategoricalEquivalence_gammaToPower q n hq.isCoCartesianFibration k)
  refine (SSet.isCategoricalEquivalence_piLift_iff (eP (m : ℕ)) (fun _ => eP (1 : ℕ)) _ _
    fun β => ?_).1 h
  refine (cancel_mono (overHom t (deltaPower.proj q n (1 : ℕ))).ι).1 ?_
  exact congrArg ((overHom t _).ι ≫ ·) (((ihom O).map_comp _ _).symm.trans ((congrArg _
    ((gammaToPower q n).naturality (SegalGamma.segalMorphism m β))).trans
      ((ihom O).map_comp _ _)))

end HigherCat.Bridge
