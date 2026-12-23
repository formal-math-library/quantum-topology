import Canon.Bridge.Proofs.HigherCat.PointedMorita.Fold.DiscsPart
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Fold.DiscsCalculus
import Canon.Other.Proofs.Lemmas.HigherCategory.FactorizationHomology.RestrictionAdditivity
import Canon.Other.Proofs.Lemmas.HigherCategory.NerveSection.PushAlongIso

/-!
# Algebras over little discs read through a rule

A lift of the nerve of the category of a rule to its part pulls an algebra over little discs back
to a section which sends inert arrows to equivalences; two lifts give equivalent sections, and so
do lifts over two isomorphic functors to finite pointed sets, pushed along the isomorphism.

## Main definitions

* `Canon.LittleDiscs.DiscRule.partMap`

## Main results

* `Canon.DiscAlgebra.exists_ruleSection`
* `Canon.DiscAlgebra.isEquivalentTo_of_lifts`
* `Canon.DiscAlgebra.isEquivalentTo_pushAlong_of_lifts`
-/

open CategoryTheory MonoidalCategory Opposite Simplicial
open CartesianMonoidalCategory (fst snd lift)

universe u

namespace Canon

namespace LittleDiscs.DiscRule

variable {n : ℕ} {J J' : Type} [SmallCategory J] [SmallCategory J'] {G : J ⥤ SegalGamma}
  {G' : J' ⥤ SegalGamma} (R : DiscRule n G) (R' : DiscRule n G') (F : J' ⥤ J)
  (hobj : ∀ a, G'.obj a = G.obj (F.obj a))
  (hle : ∀ {a b : J'} (f : a ⟶ b) (φ : RectilinearFamily n (G'.obj a) (G'.obj b) 0)
    (ψ : RectilinearFamily n (G.obj (F.obj a)) (G.obj (F.obj b)) 0),
    φ ≍ ψ → R'.Allowed f φ → R.Allowed (F.map f) ψ)

include hle in
theorem mem_maps_of_le {a b : J'} (f : a ⟶ b) {X Y : SegalGamma} (hX : X = G'.obj a)
    (hY : Y = G'.obj b) (hX' : X = G.obj (F.obj a)) (hY' : Y = G.obj (F.obj b))
    {L : SimplexCategoryᵒᵖ} {φ : (homSpace n X Y).obj L}
    (h : φ ∈ (R'.maps f X Y hX hY).obj L) : φ ∈ (R.maps (F.map f) X Y hX' hY').obj L := by
  subst hX hY
  intro s
  have key : ∀ {P Q : SegalGamma} (hP : G'.obj a = P) (hQ : G'.obj b = Q)
      (ψ : RectilinearFamily n (G'.obj a) (G'.obj b) L.unop.len),
      ψ.member s ≍ (hP ▸ hQ ▸ ψ : RectilinearFamily n P Q L.unop.len).member s := by
    rintro _ _ rfl rfl ψ
    rfl
  exact hle f _ _ (key hX' hY' φ) (h s)

/-- The map of parts along a functor carrying one rule into another over the same finite pointed
sets. -/
noncomputable def partMap : (R'.part : SSet.{0}) ⟶ (R.part : SSet.{0}) :=
  SSet.Subcomplex.lift (R'.part.ι ≫ (𝟙 (nerve n) ⊗ₘ nerveMap F)) (by
    rintro m _ ⟨z, rfl⟩
    refine ⟨fun a ↦ (z.2.1 a).trans (hobj _), fun a b hab L p ↦ ?_⟩
    exact R.mem_maps_of_le R' F hle _ (z.2.1 a) (z.2.1 b) _ _ (z.2.2 a b hab L p))

theorem partMap_base :
    R.partMap R' F hobj hle ≫ R.partBase = R'.partBase ≫ nerveMap F := rfl

end LittleDiscs.DiscRule

namespace DiscAlgebra

open LittleDiscs

variable {n : ℕ} {S : SymmetricMonoidalQuasicategory.{u}} (D : DiscAlgebra n S)
  {J : Type} [SmallCategory J] {G : J ⥤ SegalGamma} {R : DiscRule n G}

/-- An algebra over little discs pulled back along a lift to the part of a rule. -/
theorem exists_ruleSection {K : SSet.{0}} (b : K ⟶ CategoryTheory.nerve J)
    (s : K ⟶ (R.part : SSet.{0})) (hs : s ≫ R.partBase = b) :
    ∃ a : NerveSection (b ≫ nerveMap G) S.diagram,
      ∀ {m : SimplexCategoryᵒᵖ} (x : K.obj m),
        a.app x ≍ D.toSection.app ((s ≫ R.partDiscs).app m x) :=
  NerveSection.exists_section_of_eq (R.comp_part_toGamma s hs)
    (D.toSection.pullback (s ≫ R.partDiscs))

/-- A section read through a rule sends inert arrows to equivalences. -/
theorem isEquivalenceEdge_ruleSection (s : CategoryTheory.nerve J ⟶ (R.part : SSet.{0}))
    (hs : s ≫ R.partBase = 𝟙 _) (a : NerveSection (nerveMap G) S.diagram)
    (ha : ∀ {m : SimplexCategoryᵒᵖ} (x : (CategoryTheory.nerve J).obj m),
      a.app x ≍ D.toSection.app ((s ≫ R.partDiscs).app m x))
    (e : ComposableArrows J 1) (he : SegalGamma.IsInert (G.map e.hom)) :
    SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (a.app (m := op ⦋1⦌) e)) := by
  have hσ : (s ≫ R.partDiscs) ≫ LittleDiscs.toGamma n = nerveMap G :=
    (R.comp_part_toGamma s hs).trans (Category.id_comp _)
  have hc : NerveSection.chain (LittleDiscs.toGamma n) ((s ≫ R.partDiscs).app (op ⦋1⦌) e) =
      (e ⋙ G : ComposableArrows SegalGamma 1) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app hσ (op ⦋1⦌)) e
  have key : ∀ w : ComposableArrows SegalGamma 1, w = e ⋙ G → SegalGamma.IsInert w.hom := by
    rintro _ rfl
    exact he
  exact SSet.isEquivalenceEdge_of_heq
    (congrArg (fun w : ComposableArrows SegalGamma 1 ↦ S.diagram.obj w.right) hc)
    (ha (m := op ⦋1⦌) e).symm (D.inert _ (key _ hc))

/-- Two lifts of one map pull an algebra over little discs back to equivalent sections. -/
theorem isEquivalentTo_of_lifts {K : SSet.{0}} {b : K ⟶ CategoryTheory.nerve J}
    (s s' : K ⟶ (R.part : SSet.{0})) (hs : s ≫ R.partBase = b) (hs' : s' ≫ R.partBase = b)
    (a a' : NerveSection (b ≫ nerveMap G) S.diagram)
    (ha : ∀ {m : SimplexCategoryᵒᵖ} (x : K.obj m),
      a.app x ≍ D.toSection.app ((s ≫ R.partDiscs).app m x))
    (ha' : ∀ {m : SimplexCategoryᵒᵖ} (x : K.obj m),
      a'.app x ≍ D.toSection.app ((s' ≫ R.partDiscs).app m x)) :
    a.IsEquivalentTo a'.app := by
  obtain ⟨H, hH, hH₀, hH₁⟩ := R.exists_homotopy s s' hs hs'
  obtain ⟨T, hT⟩ := NerveSection.exists_section_of_eq hH (D.toSection.pullback H)
  refine ⟨T, fun {m} c ↦ eq_of_heq ((hT _).trans ?_), fun {m} c ↦ eq_of_heq ((hT _).trans ?_),
    fun c ↦ ?_⟩
  · exact (NerveSection.app_congr_heq D.toSection
      (ConcreteCategory.congr_hom (NatTrans.congr_app hH₀ m) c)).trans (ha c).symm
  · exact (NerveSection.app_congr_heq D.toSection
      (ConcreteCategory.congr_hom (NatTrans.congr_app hH₁ m) c)).trans (ha' c).symm
  · let x : (K ⊗ (Δ[1] : SSet.{0})).obj (op ⦋1⦌) :=
      (K.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op c, SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))
    have hx := ConcreteCategory.congr_hom (NatTrans.congr_app hH (op ⦋1⦌)) x
    refine SSet.isEquivalenceEdge_of_heq
      (congrArg (fun p : ComposableArrows SegalGamma 1 ↦ S.diagram.obj p.right) hx) (hT x).symm
      (D.inert _ (isInert_hom_of_eq_degenerate (y := (b ≫ nerveMap G).app (op ⦋0⦌) c)
        (hx.trans ?_)))
    exact NatTrans.naturality_apply (b ≫ nerveMap G) _ c

variable {G' : J ⥤ SegalGamma} (η : G ≅ G')

/-- The finite pointed sets over two copies of the category, which are those of the two functors
and are identified by the isomorphism. -/
def endsObj (_η : G ≅ G') (x : InducedCategory J (Prod.snd : Fin 2 × J → J)) : SegalGamma :=
  Fin.cases (G.obj x.2) (fun _ ↦ G'.obj x.2) x.1

/-- The identifications of the finite pointed sets over the two copies with those of the first
functor. -/
def endsIso (η : G ≅ G') (x : InducedCategory J (Prod.snd : Fin 2 × J → J)) :
    (inducedFunctor (Prod.snd : Fin 2 × J → J) ⋙ G).obj x ≅ endsObj η x :=
  Fin.cases (motive := fun i ↦ G.obj x.2 ≅ endsObj η (i, x.2)) (Iso.refl _)
    (fun _ ↦ η.app x.2) x.1

/-- The finite pointed sets over the two copies, as a functor. -/
def ends (η : G ≅ G') : InducedCategory J (Prod.snd : Fin 2 × J → J) ⥤ SegalGamma :=
  (inducedFunctor (Prod.snd : Fin 2 × J → J) ⋙ G).copyObj (endsObj η) (endsIso η)

/-- One copy of the category. -/
def copyAt (i : Fin 2) : J ⥤ InducedCategory J (Prod.snd : Fin 2 × J → J) where
  obj d := (i, d)
  map f := InducedCategory.homMk f

/-- The isomorphism from the first copy to the second. -/
def copyIso : copyAt (J := J) 0 ≅ copyAt 1 :=
  NatIso.ofComponents (fun d ↦ InducedCategory.isoMk (Iso.refl d)) fun f ↦
    InducedCategory.hom_ext ((Category.comp_id f).trans (Category.id_comp f).symm)

theorem copyAt_zero_ends : copyAt 0 ⋙ ends η = G :=
  CategoryTheory.Functor.hext (fun _ ↦ rfl) fun _ _ _ ↦ heq_of_eq
    ((Category.id_comp _).trans (Category.comp_id _))

theorem copyAt_one_ends : copyAt 1 ⋙ ends η = G' :=
  CategoryTheory.Functor.hext (fun _ ↦ rfl) fun _ _ f ↦ heq_of_eq
    (((congrArg (η.inv.app _ ≫ ·) (η.hom.naturality f)).trans
      (Iso.inv_hom_id_app_assoc η _ _)))

/-- **Lifts over isomorphic finite pointed sets give equivalent sections**, after pushing along
the isomorphism. -/
theorem isEquivalentTo_pushAlong_of_lifts
    (s : CategoryTheory.nerve J ⟶ (R.part : SSet.{0})) (hs : s ≫ R.partBase = 𝟙 _)
    (R' : DiscRule n G')
    (hR' : ∀ {a b : J} (f : a ⟶ b) (φ : RectilinearFamily n (G'.obj a) (G'.obj b) 0),
      R'.Allowed f φ → R.Allowed f (φ.relabel (η.app a) (η.app b).symm))
    (s' : CategoryTheory.nerve J ⟶ (R'.part : SSet.{0})) (hs' : s' ≫ R'.partBase = 𝟙 _)
    (a : NerveSection (nerveMap G) S.diagram) (a' : NerveSection (nerveMap G') S.diagram)
    (ha : ∀ {m : SimplexCategoryᵒᵖ} (x : (CategoryTheory.nerve J).obj m),
      a.app x ≍ D.toSection.app ((s ≫ R.partDiscs).app m x))
    (ha' : ∀ {m : SimplexCategoryᵒᵖ} (x : (CategoryTheory.nerve J).obj m),
      a'.app x ≍ D.toSection.app ((s' ≫ R'.partDiscs).app m x)) :
    (NerveSection.pushAlong (K := 𝟭 SegalGamma) (G := G) a η.hom).IsEquivalentTo a'.app := by
  let θ : ends η ≅ inducedFunctor (Prod.snd : Fin 2 × J → J) ⋙ G :=
    (Functor.isoCopyObj _ (endsObj η) (endsIso η)).symm
  let R₂ := R.comap (inducedFunctor (Prod.snd : Fin 2 × J → J)) θ
  let j₀ := R₂.partMap R (copyAt 0) (fun _ ↦ rfl) fun f φ ψ e h ↦ by
    obtain rfl := eq_of_heq e
    show R.Allowed f (φ.relabel (Iso.refl _) (Iso.refl _))
    rw [RectilinearFamily.relabel_refl]
    exact h
  let j₁ := R₂.partMap R' (copyAt 1) (fun _ ↦ rfl) fun f φ ψ e h ↦ by
    obtain rfl := eq_of_heq e
    exact hR' f φ h
  obtain ⟨l, hl, hlb⟩ := SSet.exists_lift_of_family R₂.rlp_partBase (ι := Fin 2)
    (Z := fun _ ↦ CategoryTheory.nerve J) (fun i ↦ nerveMap (copyAt i))
    ![s ≫ j₀, s' ≫ j₁] (𝟙 _)
    (fun i ↦ match i with
      | 0 => by
        show (s ≫ j₀) ≫ R₂.partBase = _
        exact ((Category.assoc _ _ _).trans (congrArg (s ≫ ·)
          (R₂.partMap_base R (copyAt 0) _ _))).trans ((Category.assoc _ _ _).symm.trans
            ((congrArg (· ≫ nerveMap (copyAt 0)) hs).trans
              ((Category.id_comp _).trans (Category.comp_id _).symm)))
      | 1 => by
        show (s' ≫ j₁) ≫ R₂.partBase = _
        exact ((Category.assoc _ _ _).trans (congrArg (s' ≫ ·)
          (R₂.partMap_base R' (copyAt 1) _ _))).trans ((Category.assoc _ _ _).symm.trans
            ((congrArg (· ≫ nerveMap (copyAt 1)) hs').trans
              ((Category.id_comp _).trans (Category.comp_id _).symm))))
    fun i i' m z z' e ↦ by
      have e₀ := congrArg (fun w : ComposableArrows
        (InducedCategory J (Prod.snd : Fin 2 × J → J)) m.unop.len ↦ (w.obj 0).1) e
      obtain rfl : i = i' := e₀
      have ez : z = z' := congrArg (fun w : ComposableArrows
        (InducedCategory J (Prod.snd : Fin 2 × J → J)) m.unop.len ↦
          w ⋙ inducedFunctor (Prod.snd : Fin 2 × J → J)) e
      rw [ez]
  obtain ⟨w, hw⟩ := D.exists_ruleSection (R := R₂) (𝟙 _) l hlb
  let w' : NerveSection (nerveMap (ends η)) S.diagram := w
  have hL : a = w'.restrictAlong (copyAt 0) (copyAt_zero_ends η) := by
    refine NerveSection.ext (funext fun m ↦ funext fun x ↦ eq_of_heq ?_)
    refine (ha x).trans (((w'.restrictAlong_app _ _ x).trans ((hw _).trans ?_)).symm)
    exact NerveSection.app_congr_heq D.toSection (congrArg (fun z ↦ R₂.partDiscs.app m z)
      (ConcreteCategory.congr_hom (NatTrans.congr_app (hl 0) m) x))
  have hR : a' = w'.restrictAlong (copyAt 1) (copyAt_one_ends η) := by
    refine NerveSection.ext (funext fun m ↦ funext fun x ↦ eq_of_heq ?_)
    refine (ha' x).trans (((w'.restrictAlong_app _ _ x).trans ((hw _).trans ?_)).symm)
    exact NerveSection.app_congr_heq D.toSection (congrArg (fun z ↦ R₂.partDiscs.app m z)
      (ConcreteCategory.congr_hom (NatTrans.congr_app (hl 1) m) x))
  subst hL hR
  exact NerveSection.isEquivalentTo_pushAlong_of_natIso S.isQuasicategory w' copyIso
    (copyAt_zero_ends η) (copyAt_one_ends η) η.hom fun c ↦ heq_of_eq
      (((congrArg (𝟙 _ ≫ ·) ((congrArg (· ≫ η.hom.app c) (G.map_id c)).trans
        (Category.id_comp _))).trans (Category.id_comp _)).symm)

end DiscAlgebra

end Canon
