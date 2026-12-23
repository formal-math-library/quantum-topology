/-
Categories with tests and the functors that are right exact and linear along them.
-/
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Multilinear.Universal
import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic

/-!
# Categories with tests

A set of tests on a category `𝔸` is a set of functors into `𝔸` from finitely cocomplete linear
categories.  A functor out of `𝔸` is tested when it is right exact and linear after every test; for
a product of categories, with the inclusions of the axes as tests, these are the functors of several
variables that are right exact and linear in each.  A functor `T : 𝔸 ⥤ 𝔸'` is universal when
composition with it identifies, for every finitely cocomplete linear category `D`, the tested
functors `𝔸' ⥤ D` and all their natural transformations with those out of `𝔸`.

* `ComparisonTheorems.TCPresentation.IsTested.of_isColimit`: tested functors are closed under finite
  colimits.
* `ComparisonTheorems.TCPresentation.IsTested.of_bijective_whiskerLeft`: a right exact linear family of
  tested functors may be recognised after composition with a functor that detects transformations of
  tested functors.
-/

universe w v v₁ v₂ u u₁ u₂

open CategoryTheory CategoryTheory.Limits TensorCat

namespace ComparisonTheorems.TCPresentation

variable {k : Type w} [CommRing k]

/-- A set of tests on a category: functors into it from finitely cocomplete linear categories. -/
abbrev Tests (k : Type w) [CommRing k] (𝔸 : Type u) [Category.{v} 𝔸] :=
  Set (Σ X : RexCat.{w, w, w + 1} k, X ⥤ 𝔸)

variable {𝔸 : Type u} {𝔸' : Type u₁} {𝔸'' : Type u₂} [Category.{v} 𝔸]
  [Category.{v₁} 𝔸'] [Category.{v₂} 𝔸'']

/-- A functor is tested when it is right exact and linear after every test. -/
def IsTested (t : Tests k 𝔸) {D : RexCat.{w, w, w + 1} k} (F : 𝔸 ⥤ D) : Prop :=
  ∀ φ ∈ t, rexFunctors k φ.1 D (φ.2 ⋙ F)

/-- A functor isomorphic to a tested one is tested. -/
theorem IsTested.of_iso {t : Tests k 𝔸} {D : RexCat.{w, w, w + 1} k} {F G : 𝔸 ⥤ D} (e : F ≅ G)
    (h : IsTested t F) : IsTested t G :=
  fun φ hφ => rexFunctors_of_iso k (Functor.isoWhiskerLeft φ.2 e) (h φ hφ)

/-- Tested functors are closed under finite colimits. -/
theorem IsTested.of_isColimit {t : Tests k 𝔸} {D : RexCat.{w, w, w + 1} k} {J : Type}
    [SmallCategory J] [FinCategory J] {K : J ⥤ 𝔸 ⥤ D} {c : Cocone K} (hc : IsColimit c)
    (h : ∀ j, IsTested t (K.obj j)) : IsTested t c.pt := by
  intro φ hφ
  let W := (Functor.whiskeringLeft φ.1 𝔸 D).obj φ.2
  have hc' : IsColimit (W.mapCocone c) := evaluationJointlyReflectsColimits _ fun x =>
    IsColimit.ofIsoColimit (isColimitOfPreserves ((evaluation 𝔸 D).obj (φ.2.obj x)) hc)
      (Cocone.ext (Iso.refl _) fun j => (Category.comp_id _).trans rfl)
  have hK : ∀ j, rexFunctors k φ.1 D ((K ⋙ W).obj j) := fun j => h j φ hφ
  have hx : ∀ (x : φ.1) {z : D} {f g : (W.mapCocone c).pt.obj x ⟶ z},
      (∀ j, ((W.mapCocone c).ι.app j).app x ≫ f = ((W.mapCocone c).ι.app j).app x ≫ g) → f = g :=
    fun x _ _ _ hfg => (isColimitOfPreserves ((evaluation _ _).obj x) hc').hom_ext hfg
  refine ⟨⟨fun {x y f g} => hx x fun j => ?_⟩, ⟨fun {x y} f r => hx x fun j => ?_⟩,
    ⟨fun J' _ _ => ?_⟩⟩
  · have := (hK j).1
    rw [Preadditive.comp_add]
    exact (((W.mapCocone c).ι.app j).naturality (f + g)).symm.trans (by
      rw [Functor.map_add, Preadditive.add_comp, NatTrans.naturality, NatTrans.naturality]
      rfl)
  · have := (hK j).2.1
    rw [Linear.comp_smul]
    exact (((W.mapCocone c).ι.app j).naturality (r • f)).symm.trans (by
      rw [Functor.map_smul, Linear.smul_comp, NatTrans.naturality]
      rfl)
  · have : ∀ j, PreservesColimitsOfShape J' ((K ⋙ W).obj j) := fun j => by
      have := (hK j).2.2
      infer_instance
    have : PreservesColimitsOfShape J' (K ⋙ W).flip :=
      ⟨fun {G} => ⟨fun {s} hs => ⟨evaluationJointlyReflectsColimits _ fun j =>
        isColimitOfPreserves ((K ⋙ W).obj j) hs⟩⟩⟩
    exact preservesColimitsOfShape_of_natIso
      ((colimitIsoFlipCompColim (K ⋙ W)).symm ≪≫
        (colimit.isColimit _).coconePointUniqueUpToIso hc' : (K ⋙ W).flip ⋙ colim ≅ φ.2 ⋙ c.pt)

/-- A transformation of tested functors which is invertible after `T` is invertible, if
composition with `T` is bijective on transformations of tested functors. -/
theorem isIso_of_bijective_whiskerLeft {t' : Tests k 𝔸'} {T : 𝔸 ⥤ 𝔸'} {D : RexCat.{w, w, w + 1} k}
    (hT : ∀ {G G' : 𝔸' ⥤ D}, IsTested t' G → IsTested t' G' →
      Function.Bijective fun η : G ⟶ G' => Functor.whiskerLeft T η)
    {G G' : 𝔸' ⥤ D} (hG : IsTested t' G) (hG' : IsTested t' G') (η : G ⟶ G')
    [IsIso (Functor.whiskerLeft T η)] : IsIso η := by
  obtain ⟨θ, hθ⟩ := (hT hG' hG).2 (inv (Functor.whiskerLeft T η))
  simp only at hθ
  refine ⟨θ, (hT hG hG).1 ?_, (hT hG' hG').1 ?_⟩ <;>
    simp [Functor.whiskerLeft_comp, hθ]

/-- A functor `T` is universal when composition with it is, for every target, an equivalence
between tested functors and all their natural transformations. -/
structure IsUniversal (t : Tests k 𝔸) (t' : Tests k 𝔸') (T : 𝔸 ⥤ 𝔸') : Prop where
  /-- Composition with the functor respects tested functors. -/
  tested : ∀ {D : RexCat.{w, w, w + 1} k} {G : 𝔸' ⥤ D}, IsTested t' G → IsTested t (T ⋙ G)
  /-- Composition with the functor is fully faithful on tested functors. -/
  bijective : ∀ {D : RexCat.{w, w, w + 1} k} {G G' : 𝔸' ⥤ D}, IsTested t' G → IsTested t' G' →
    Function.Bijective fun η : G ⟶ G' => Functor.whiskerLeft T η
  /-- Every tested functor factors through the functor up to isomorphism. -/
  exists_factor : ∀ {D : RexCat.{w, w, w + 1} k} {F : 𝔸 ⥤ D}, IsTested t F →
    ∃ G : 𝔸' ⥤ D, IsTested t' G ∧ Nonempty (T ⋙ G ≅ F)

section Bijective

variable {t' : Tests k 𝔸'} {T : 𝔸 ⥤ 𝔸'} {D : RexCat.{w, w, w + 1} k}
  (hT : ∀ {G G' : 𝔸' ⥤ D}, IsTested t' G → IsTested t' G' →
    Function.Bijective fun η : G ⟶ G' => Functor.whiskerLeft T η)

include hT

/-- A family of tested functors that is additive after `T` is additive. -/
theorem additive_flip_of_bijective_whiskerLeft {X : Type*} [Category X] [Preadditive X]
    (K : X ⥤ 𝔸' ⥤ D) (hK : ∀ x, IsTested t' (K.obj x))
    (h : ∀ a : 𝔸, (K.flip.obj (T.obj a)).Additive) (p : 𝔸') : (K.flip.obj p).Additive where
  map_add {x y f g} := by
    let η : K.obj x ⟶ K.obj y :=
      { app := fun q => (K.map f).app q + (K.map g).app q
        naturality := fun q q' u => by simp [Preadditive.comp_add, Preadditive.add_comp] }
    have : K.map (f + g) = η := (hT (hK x) (hK y)).1 (NatTrans.ext (funext fun a => by
      have := h a
      exact (K.flip.obj (T.obj a)).map_add))
    exact congr_app this p

/-- A family of tested functors that is linear after `T` is linear. -/
theorem linear_flip_of_bijective_whiskerLeft {X : Type*} [Category X] [Preadditive X]
    [Linear k X] (K : X ⥤ 𝔸' ⥤ D) (hK : ∀ x, IsTested t' (K.obj x))
    (h : ∀ a : 𝔸, (K.flip.obj (T.obj a)).Linear k) (p : 𝔸') : (K.flip.obj p).Linear k where
  map_smul {x y} f r := by
    let η : K.obj x ⟶ K.obj y :=
      { app := fun q => r • (K.map f).app q
        naturality := fun q q' u => by simp [Linear.comp_smul, Linear.smul_comp] }
    have : K.map (r • f) = η := (hT (hK x) (hK y)).1 (NatTrans.ext (funext fun a => by
      have := h a
      exact (K.flip.obj (T.obj a)).map_smul r f))
    exact congr_app this p

/-- Let composition with `T` be bijective on transformations of tested functors and `K` a family
of tested functors indexed by a finitely cocomplete linear category.  If after `T` the family is
right exact and linear in the index, it is so. -/
theorem IsTested.of_bijective_whiskerLeft {X : RexCat.{w, w, w + 1} k}
    (K : X ⥤ 𝔸' ⥤ D) (hK : ∀ x, IsTested t' (K.obj x))
    (h : ∀ a : 𝔸, rexFunctors k X D (K.flip.obj (T.obj a))) (p : 𝔸') :
    rexFunctors k X D (K.flip.obj p) := by
  refine ⟨additive_flip_of_bijective_whiskerLeft hT K hK (fun a => (h a).1) p,
    linear_flip_of_bijective_whiskerLeft hT K hK (fun a => (h a).2.1) p,
    ⟨fun J _ _ => ⟨fun {δ} => ⟨fun {c} hc => ?_⟩⟩⟩⟩
  let s := colimit.isColimit (δ ⋙ K)
  have hs : IsTested t' (colimit (δ ⋙ K)) := IsTested.of_isColimit s fun j => hK (δ.obj j)
  let u : colimit (δ ⋙ K) ⟶ K.obj c.pt := s.desc (K.mapCocone c)
  have : ∀ a, IsIso ((Functor.whiskerLeft T u).app a) := fun a => by
    have := (h a).2.2
    let s' := isColimitOfPreserves ((evaluation 𝔸' D).obj (T.obj a)) s
    have hc' : IsColimit ((K.flip.obj (T.obj a)).mapCocone c) := isColimitOfPreserves _ hc
    have e : (Functor.whiskerLeft T u).app a = (s'.coconePointUniqueUpToIso hc').hom :=
      s'.hom_ext fun j => (congrArg (fun v : _ ⟶ K.obj c.pt => v.app (T.obj a))
        (s.fac (K.mapCocone c) j)).trans (s'.comp_coconePointUniqueUpToIso_hom hc' j).symm
    exact e ▸ inferInstance
  have : IsIso (Functor.whiskerLeft T u) := NatIso.isIso_of_isIso_app _
  have := isIso_of_bijective_whiskerLeft hT hs (hK c.pt) u
  have hKc : IsColimit (K.mapCocone c) :=
    IsColimit.ofIsoColimit s (Cocone.ext (asIso u) fun j => s.fac _ j)
  exact ⟨(isColimitOfPreserves ((evaluation 𝔸' D).obj p) hKc).ofIsoColimit
    (Cocone.ext (Iso.refl _) fun j => (Category.comp_id _).trans rfl)⟩

end Bijective

end ComparisonTheorems.TCPresentation
