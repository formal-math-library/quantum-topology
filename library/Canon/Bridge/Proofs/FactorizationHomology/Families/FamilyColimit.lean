/-
The values at the members classify the multilinear cocones at a family of small surfaces.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Families.Tuples

/-!
# The colimit at a family of small surfaces

* `FamPseudo.bijective_interpret`: transformations of multilinear functors of the values at the
  members are those of their composites with the functor on tuples.
* `FamPseudo.exists_factor_cocone`: cocones on the representatives linear in every member
  factor.
* `FamPseudo.exists_factor_family`: cocones with legs linear in every member factor.
* `FamPseudo.existsUnique_iso_family`: with unique comparisons.
-/

open CategoryTheory InfinityCat

noncomputable section

namespace FactorizationHomology.Bridge

universe w

open PrTensor OperadicNerve Surface

/-- A functor in one variable only depends on the other variables. -/
theorem single_congr {I : Type} [DecidableEq I] {A : I → Type*} [∀ i, Category (A i)]
    {x y : ∀ i, A i} {j : I} (h : ∀ i, j ≠ i → x i = y i) : single x j = single y j := by
  refine Functor.pi_ext _ _ fun i => ?_
  by_cases hi : j = i
  · subst hi
    rw [single_comp_eval_self, single_comp_eval_self]
  · rw [single_comp_eval_of_ne _ hi, single_comp_eval_of_ne _ hi, h i hi]

namespace FamPseudo

variable {k : Type w} [CommRing k] {V : DiskPseudo.{w} k} {X : SurfFam.{w}}
  [∀ l, Small.{w} (X.2 l)] (hV : V.HasProjections)

/-- The functor on tuples of a cocone composed with a functor. -/
def interpretPostcomp {E E' : Type (w + 1)} [Category.{w} E] [Category.{w} E']
    (ψ : (famReps X).Cocone V.diskFunctor E) (G : E ⥤ E') :
    interpret hV (ψ.postcomp G) ≅ interpret hV ψ ⋙ G :=
  NatIso.ofComponents (fun _ => Iso.refl _) fun _ =>
    (Category.comp_id _).trans (((congrArg (· ≫ _)
      (DiskFunctor.Representatives.Cocone.postcomp_iso_app ψ G _ _ _)).trans
        (G.map_comp _ _).symm).trans (Category.id_comp _).symm)

/-- The functor on the tuples over given unions of smooth discs is that of the cocone. -/
def interpretTuples {E : Type (w + 1)} [Category.{w} E]
    (ψ : (famReps X).Cocone V.diskFunctor E) (U : ∀ l, SmoothDiscs (smallCopy (X.2 l))) :
    (Functor.pi fun l => fibreIncl (discDiagram V (X.2 l)) (U l)) ⋙ interpret hV ψ ≅ ψ.app U :=
  NatIso.ofComponents (fun _ => Iso.refl _) fun u =>
    (Category.comp_id _).trans ((interpret_map_vert hV ψ U u).trans (Category.id_comp _).symm)

/-- Isomorphic functors on tuples come from isomorphic cocones. -/
theorem nonempty_cocone_iso {E : Type (w + 1)} [Category.{w} E]
    {ψ ψ' : (famReps X).Cocone V.diskFunctor E} (θ : interpret hV ψ ≅ interpret hV ψ') :
    Nonempty (ψ ≅ ψ') := by
  obtain ⟨a, ha⟩ := cocone_map_of_interpret hV θ.hom
  obtain ⟨b, hb⟩ := cocone_map_of_interpret hV θ.inv
  refine ⟨⟨a, b, ?_, ?_⟩⟩ <;>
    refine DiskFunctor.Representatives.Cocone.hom_ext fun U => NatTrans.ext (funext fun x => ?_)
  · exact (congrArg₂ (· ≫ ·) (NatTrans.congr_app ha (tuple U x))
      (NatTrans.congr_app hb (tuple U x))).trans (θ.hom_inv_id_app (tuple U x))
  · exact (congrArg₂ (· ≫ ·) (NatTrans.congr_app hb (tuple U x))
      (NatTrans.congr_app ha (tuple U x))).trans (θ.inv_hom_id_app (tuple U x))

variable (m : ∀ l, V.Member (X.2 l))

/-- The functors that read the members are universal together. -/
theorem isUniversal_pi_chart :
    IsUniversal (piTests fun l => glueTests (discDiagram V (X.2 l)))
      (piTests fun l => idTests (m l).value) (Functor.pi fun l => (m l).chart.T) :=
  IsUniversal.pi fun l => (m l).chart.isUniversal

variable {E : Pr.{w, w, w + 1} k}

/-- Transformations of multilinear functors of the values at the members are those of their
composites with the functor on tuples. -/
theorem bijective_interpret {G G' : (valueFam m).total ⥤ E.carrier}
    (hG : IsCocontinuousMultilinear k G) (hG' : IsCocontinuousMultilinear k G') :
    Function.Bijective fun η : G ⟶ G' =>
      Functor.whiskerLeft (interpret hV (famCocone m)) η := by
  have h₁ := (isUniversal_pi_chart m).bijective
    ((isTested_multi_iff (C := fun l => (m l).value)).2 hG)
    ((isTested_multi_iff (C := fun l => (m l).value)).2 hG')
  let L : (FamFibres X V) ⥤ ∀ l, Glued (discDiagram V (X.2 l)) := famQ
  have := Localization.full_whiskeringLeft L famInverted E.carrier
  have := Localization.faithful_whiskeringLeft L famInverted E.carrier
  let W := (Functor.whiskeringLeft (FamFibres X V) _ E.carrier).obj L
  exact bijective_whiskerLeft_of_iso (readIso m hV).symm
    (Function.Bijective.comp
      (g := fun t : (Functor.pi fun l => (m l).chart.T) ⋙ G ⟶
        (Functor.pi fun l => (m l).chart.T) ⋙ G' => W.map t)
      ⟨fun _ _ h => W.map_injective h, fun t => W.map_surjective t⟩ h₁)

include hV in
/-- Cocones on the representatives that are linear in every member factor through the values at
the members. -/
theorem exists_factor_cocone (ψ : (famReps X).Cocone V.diskFunctor E.carrier)
    (hleg : ∀ U, IsCocontinuousMultilinear k (ψ.app U)) :
    ∃ G : (valueFam m).total ⥤ E.carrier, IsCocontinuousMultilinear k G ∧
      Nonempty ((famCocone m).postcomp G ≅ ψ) := by
  classical
  let L : (FamFibres X V) ⥤ ∀ l, Glued (discDiagram V (X.2 l)) := famQ
  let K := Localization.lift (interpret hV ψ) (isInvertedBy_interpret hV ψ) L
  let eK : L ⋙ K ≅ interpret hV ψ := Localization.fac _ _ _
  have hK₀ : ∀ (φ : FamFibres X V) (j : Fin X.1), Canon.IsCocontinuousLinear k
      (glue (discDiagram V (X.2 j)) (φ j).base ⋙ single (L.obj φ) j ⋙ K) := fun φ j => by
    let U := tupleBase φ
    let x : (V.obj ((famReps X).obj U)).total := fun l => (φ l).fiber
    have e : glue (discDiagram V (X.2 j)) (φ j).base ⋙ single (L.obj φ) j =
        single x j ⋙ (Functor.pi fun l : Fin X.1 => fibreIncl (discDiagram V (X.2 l)) (U l)) ⋙ L :=
      (congrArg (fibreIncl (discDiagram V (X.2 j)) (U j) ⋙ ·)
        (single_comp_pi (fun l => (invertedArrows (discDiagram V (X.2 l))).Q) φ j).symm).trans
        (congrArg (· ⋙ L)
          (single_comp_pi (fun l : Fin X.1 => fibreIncl (discDiagram V (X.2 l)) (U l)) x j).symm)
    obtain ⟨h₁, h₂, h₃⟩ := hleg U j x
    exact isCocontinuousLinear_of_iso
      (Functor.isoWhiskerLeft (single x j) ((interpretTuples hV ψ U).symm ≪≫
        Functor.isoWhiskerLeft _ eK.symm) ≪≫
          eqToIso (congrArg (· ⋙ K) e).symm)
      ⟨h₁, h₂, h₃⟩
  have hK : IsTested (piTests fun l => glueTests (discDiagram V (X.2 l))) K := by
    refine isTested_pi_iff.2 fun j x => ?_
    rintro _ ⟨v, rfl⟩
    have : ∀ l, ∃ p, (invertedArrows (discDiagram V (X.2 l))).Q.obj p = x l := fun l =>
      (Localization.Construction.objEquiv (invertedArrows (discDiagram V (X.2 l)))).surjective
        (x l)
    choose φ hφ using this
    obtain ⟨y⟩ := nonempty_carrier (toPr ((discDiagram V (X.2 j)).obj ⟨v⟩))
    let φ' : FamFibres X V := Function.update φ j (point v y)
    have hv : (φ' j).base = v := congrArg (fun p => p.base) (Function.update_self j _ φ)
    have hs : single x j = single (L.obj φ') j := single_congr fun l hl =>
      (hφ l).symm.trans (congrArg (invertedArrows (discDiagram V (X.2 l))).Q.obj
        (Function.update_of_ne (Ne.symm hl) _ φ).symm)
    rw [hs, ← hv]
    exact hK₀ φ' j
  obtain ⟨G, hG, ⟨eG⟩⟩ := (isUniversal_pi_chart m).exists_factor hK
  exact ⟨G, (isTested_multi_iff (C := fun l => (m l).value)).1 hG,
    nonempty_cocone_iso hV (ψ := (famCocone m).postcomp G) (ψ' := ψ)
      (interpretPostcomp hV (famCocone m) G ≪≫ Functor.isoWhiskerRight (readIso m hV) G ≪≫
        Functor.isoWhiskerLeft L eG ≪≫ eK)⟩

include hV in
/-- Cocones with legs linear in every member factor through the values at the members. -/
theorem exists_factor_family (H : V.diskFunctor.PathCocone X E.carrier)
    (hH : ∀ (D : DiskFam.{w}) (f : D.1 ⟶ X),
      IsMultiOn (fun i => ∃ l, OperadicNerve.Fam.Hom.index f i = some l) (H.cocone.leg D f)) :
    ∃ G : (valueFam m).total ⥤ E.carrier, IsCocontinuousMultilinear k G ∧
      Nonempty ((familyCocone m).postcomp G ≅ H) := by
  obtain ⟨G, hG, ⟨i⟩⟩ := exists_factor_cocone hV m
    (((famReps X).restriction V.diskFunctor E.carrier).obj H.cocone) fun U =>
      (hH ((famReps X).obj U) ((famReps X).incl U)).isCocontinuousMultilinear fun i =>
        ⟨i, congrFun (index_memberwise fun l => (discReps (X.2 l)).incl (U l)) i⟩
  exact ⟨G, hG, ⟨V.pathCoconeIso (((famReps X).restriction V.diskFunctor E.carrier).preimageIso
    (X := ((familyCocone m).postcomp G).cocone) i)⟩⟩

include hV in
/-- The comparisons of two multilinear functors with the same cocone are unique. -/
theorem existsUnique_iso_family {G G' : (valueFam m).total ⥤ E.carrier}
    (hG : IsCocontinuousMultilinear k G) (hG' : IsCocontinuousMultilinear k G')
    (e : (familyCocone m).postcomp G ≅ (familyCocone m).postcomp G') :
    ∃! θ : G ≅ G', ∀ D f x,
      θ.hom.app (((familyCocone m).cocone.leg D f).obj x) = (e.hom.hom.app D f).app x := by
  let a := interpretMap hV (((famReps X).restriction V.diskFunctor E.carrier).map e.hom.hom)
  let t : interpret hV (famCocone m) ⋙ G ⟶ interpret hV (famCocone m) ⋙ G' :=
    (interpretPostcomp hV (famCocone m) G).inv ≫ a ≫
      (interpretPostcomp hV (famCocone m) G').hom
  obtain ⟨η, hη⟩ := (bijective_interpret hV m hG hG').2 t
  have hη' : ∀ U (x : (V.obj ((famReps X).obj U)).total),
      η.app (((familyCocone m).cocone.leg ((famReps X).obj U) ((famReps X).incl U)).obj x) =
        (e.hom.hom.app ((famReps X).obj U) ((famReps X).incl U)).app x := fun U x =>
    (NatTrans.congr_app hη (tuple U x)).trans
      ((Category.id_comp _).trans (Category.comp_id _))
  have hiso : IsIso η := by
    let b := interpretMap hV (((famReps X).restriction V.diskFunctor E.carrier).map e.inv.hom)
    obtain ⟨η', hη₂⟩ := (bijective_interpret hV m hG' hG).2
      ((interpretPostcomp hV (famCocone m) G').inv ≫ b ≫
        (interpretPostcomp hV (famCocone m) G).hom)
    refine ⟨η', (bijective_interpret hV m hG hG).1 ?_, (bijective_interpret hV m hG' hG').1 ?_⟩ <;>
      refine NatTrans.ext (funext fun φ => ?_)
    · exact ((congrArg₂ (· ≫ ·) (NatTrans.congr_app hη φ) (NatTrans.congr_app hη₂ φ)).trans
        ((congrArg₂ (· ≫ ·) ((Category.id_comp _).trans (Category.comp_id _))
          ((Category.id_comp _).trans (Category.comp_id _))))).trans
        ((DiskFunctor.PathCocone.appIso e _ _).hom_inv_id_app _)
    · exact ((congrArg₂ (· ≫ ·) (NatTrans.congr_app hη₂ φ) (NatTrans.congr_app hη φ)).trans
        ((congrArg₂ (· ≫ ·) ((Category.id_comp _).trans (Category.comp_id _))
          ((Category.id_comp _).trans (Category.comp_id _))))).trans
        ((DiskFunctor.PathCocone.appIso e _ _).inv_hom_id_app _)
  let θ : G ≅ G' := asIso η
  let wl : ((familyCocone m).postcomp G).cocone ⟶ ((familyCocone m).postcomp G').cocone :=
    (DiskFunctor.PathCocone.whiskerIso (familyCocone m) θ).hom.hom
  have hw : wl = e.hom.hom :=
    ((famReps X).restriction V.diskFunctor E.carrier).map_injective
      (DiskFunctor.Representatives.Cocone.hom_ext fun U => NatTrans.ext (funext (hη' U)))
  refine ⟨θ, fun D f x => congrArg (fun n : ((familyCocone m).postcomp G).cocone ⟶
    ((familyCocone m).postcomp G').cocone => (n.app D f).app x) hw, fun θ' hθ' => ?_⟩
  refine Iso.ext ((bijective_interpret hV m hG hG').1 (NatTrans.ext (funext fun φ => ?_)))
  exact (hθ' _ _ _).trans (hη' (tupleBase φ) fun l => (φ l).fiber).symm

end FamPseudo

end FactorizationHomology.Bridge

end
