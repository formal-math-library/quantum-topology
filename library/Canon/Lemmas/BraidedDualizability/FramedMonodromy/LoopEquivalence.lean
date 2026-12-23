/-
Homotopy categories of levelwise equivalent Segal spaces, and of the loops at the unit of a
complete target.
-/
import Canon.HigherCat.LoopComparison
import Canon.Lemmas.HigherCat.ClosedCellsResolution
import Canon.Lemmas.HigherCat.DeloopingSegal
import Canon.Lemmas.HigherCat.HoCat
import Canon.Lemmas.HigherCat.HoCatSegalSpace
import Canon.Lemmas.HigherCat.KanEdge
import Canon.Lemmas.HigherCat.LoopActionUnit
import Canon.Lemmas.HigherCat.LoopingCompletion
import Canon.Lemmas.HigherCat.LoopingPath
import Canon.Lemmas.HigherCat.SegalSpaceInvariance
import Canon.TensorCat.TC.Presentation

/-!
# Homotopy categories of loops at the unit

A levelwise weak equivalence of Segal spaces induces an equivalence of homotopy categories. For
a target with Kan levels, contractible unit part and complete values this applies to the map
from the loops at a unit to the closed cells of the resolution, where values of field theories
lie.

## Main results

* `BraidedDualizability.FFT.isEquivalence_hoCatMap_loopComparison`: the equivalence.
* `BraidedDualizability.FFT.bijective_homMk_of_labels`: labels of the components of a space of
  arrows are the morphisms of the homotopy category.
* `BraidedDualizability.FFT.isEquivalence_of_labels`: a category that labels the objects and
  arrows of a Segal space up to equivalence is equivalent to the homotopy category of an
  equivalent one.
-/

universe v

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace
open MonoidalCategory CartesianMonoidalCategory

namespace BraidedDualizability.FFT

/-- An (n+1)-fold Segal space has Segal levels `(m, 0, …, 0)`. -/
theorem isSegalSpace_zeroSlice_of_isNFoldSegal {n : ℕ} {X : NUpleSimplicialSpace.{v} (n + 1)}
    (h : IsNFoldSegal X) : IsSegalSpace X.zeroSlice := by
  rw [← slice_first_eq_zeroSlice]
  exact h.1 0 _

/-- A levelwise weak equivalence of Segal spaces with Kan levels induces an equivalence of
homotopy categories. -/
theorem isEquivalence_hoCatMap {X Y : NUpleSimplicialSpace.{v} 1} (f : X ⟶ Y)
    (hf : ∀ M, IsWeakEquivalence (f.app M)) (kX : ∀ M, SSet.KanComplex (X.obj M))
    (kY : ∀ M, SSet.KanComplex (Y.obj M)) (hX : IsSegalSpace X.zeroSlice) :
    (hoCat.map f).IsEquivalence := by
  have hY : IsSegalSpace Y.zeroSlice :=
    (isSegalSpace_iff_of_isWeakEquivalence
      (Functor.whiskerRight (curryMap f) ((evaluation _ _).obj (op (zeroIndex 0))))
      (fun _ => hf _) (fun _ => kX _) fun _ => kY _).1 hX
  have hbij : ∀ x y : X.Obj, Function.Bijective
      (SSet.mapπ₀ ((homSpaceMap f x y).app (op (zeroIndex 0)))) := fun x y =>
    IsWeakEquivalence.bijective_mapπ₀
      (isWeakEquivalence_homSpaceMapOfEq_app f rfl rfl kX kY hf (op (zeroIndex 0)))
  refine { faithful := ⟨fun {p q} g₁ g₂ hg => ?_⟩, full := ⟨fun {p q} φ => ?_⟩,
           essSurj := ⟨fun c => ?_⟩ }
  · obtain ⟨x, rfl⟩ := hoCat.mk_bijective.2 p
    obtain ⟨y, rfl⟩ := hoCat.mk_bijective.2 q
    obtain ⟨a, rfl⟩ := hoCat.exists_homMk_eq hX g₁
    obtain ⟨b, rfl⟩ := hoCat.exists_homMk_eq hX g₂
    rw [hoCat.map_map_homMk, hoCat.map_map_homMk] at hg
    exact hoCat.homMk_congr (hoCat.class_eq_of_π₀_mk_eq ((hbij x y).1
      ((SSet.mapπ₀_mk _ a).trans ((hoCat.π₀_mk_eq_of_homMk_eq hY hg).trans
        (SSet.mapπ₀_mk _ b).symm))))
  · obtain ⟨x, rfl⟩ := hoCat.mk_bijective.2 p
    obtain ⟨y, rfl⟩ := hoCat.mk_bijective.2 q
    obtain ⟨c, rfl⟩ := hoCat.exists_homMk_eq hY φ
    obtain ⟨u, hu⟩ := (hbij x y).2 (SSet.π₀.mk c)
    obtain ⟨a, rfl⟩ := SSet.π₀.mk_surjective u
    exact ⟨hoCat.homMk a, (hoCat.map_map_homMk f a).trans
      (hoCat.homMk_congr (hoCat.class_eq_of_π₀_mk_eq ((SSet.mapπ₀_mk _ a).symm.trans hu)))⟩
  · obtain ⟨y, rfl⟩ := hoCat.mk_bijective.2 c
    obtain ⟨u, hu⟩ := (IsWeakEquivalence.bijective_mapπ₀ (hf (op (zeroIndex 1)))).2
      (SSet.π₀.mk y)
    obtain ⟨x, rfl⟩ := SSet.π₀.mk_surjective u
    have := kY (op (zeroIndex 1))
    obtain ⟨ε⟩ := nonempty_edge_of_π₀_mk_eq _ ((SSet.mapπ₀_mk _ x).symm.trans hu)
    exact ⟨hoCat.mk x, hoCat.nonempty_iso_of_edge ε⟩

/-- For a complete target the map from the loops at a unit to the closed cells of the resolution
gives an equivalence of homotopy categories. -/
theorem isEquivalence_hoCatMap_loopComparison (k : ℕ)
    {A : SegalGamma ⥤ NUpleSimplicialSpace.{v} (1 + k)} (e : (A.obj (0 : ℕ)).Obj)
    (kA : ∀ (m : SegalGamma) M, SSet.KanComplex ((A.obj m).obj M))
    (cA : ∀ M, IsWeakEquivalence (toUnit ((A.obj (0 : ℕ)).obj M)))
    (hA : IsCompleteNFoldSegal (A.obj (1 : ℕ))) :
    (hoCat.map (symmMonoidalFun.loopComparison k A e)).IsEquivalence := by
  have hL := hA.iteratedLooping k (gammaBase A e (1 : ℕ))
  exact isEquivalence_hoCatMap _
    (fun K => (closedCells.isWeakEquivalence_ofLoop_app k A e kA cA K).comp
      (isWeakEquivalence_closedCellsMap_app k (symmMonoidalFun.resolutionUnit A) kA
        (fun m M => symmMonoidalFun.kanComplex_resolution_obj_obj A m M)
        (fun m M => symmMonoidalFun.isWeakEquivalence_resolutionUnit_app_app A m M) K))
    (fun K => hL.2.1 K.unop)
    (fun K => kanComplex_closedCells_obj k _
      (fun m M => symmMonoidalFun.kanComplex_resolution_obj_obj A m M) K)
    (isSegalSpace_zeroSlice_of_isNFoldSegal hL.1)

/-- A composite arrow gives the composite in the homotopy category. -/
theorem homMk_comp_of_isComposite {n : ℕ} {X : NUpleSimplicialSpace.{v} (n + 1)}
    {x y z : X.Obj} {f : (X.homSpace x y).Obj} {g : (X.homSpace y z).Obj}
    {h : (X.homSpace x z).Obj} (hc : TensorCat.IsCompositeArrow X f g h) :
    hoCat.homMk f ≫ hoCat.homMk g = hoCat.homMk h := by
  obtain ⟨t, h₁, h₂, h₃⟩ := hc
  rw [← hoCat.homMk_eq_of_isEquivalentObj h₁, ← hoCat.homMk_eq_of_isEquivalentObj h₂,
    ← hoCat.homMk_eq_of_isEquivalentObj h₃, hoCat.homMk_comp]

/-- Labels that meet every component of a space of arrows of a Segal space exactly once are its
morphisms in the homotopy category. -/
theorem bijective_homMk_of_labels {X : NUpleSimplicialSpace.{v} 1}
    (hX : IsSegalSpace X.zeroSlice) {x y : X.Obj} {T : Type*} (lab : T → (X.homSpace x y).Obj)
    (hsurj : ∀ w, ∃ t, IsEquivalentObj _ (lab t) w)
    (hinj : ∀ s t, IsEquivalentObj _ (lab s) (lab t) → s = t) :
    Function.Bijective fun t => hoCat.homMk (lab t) := by
  refine ⟨fun s t h => hinj s t (hoCat.π₀_mk_eq_of_homMk_eq hX h), fun f => ?_⟩
  obtain ⟨a, rfl⟩ := hoCat.exists_homMk_eq hX f
  exact (hsurj a).imp fun _ h => hoCat.homMk_eq_of_isEquivalentObj h

/-- The image of the class of an arrow equivalent to an identity is an identity. -/
theorem map_homMk_eq_id {n : ℕ} {X Y : NUpleSimplicialSpace.{v} (n + 1)} (f : X ⟶ Y) {x : X.Obj}
    {w : (X.homSpace x x).Obj} (h : IsEquivalentObj _ w (X.idHom x)) :
    (hoCat.map f).map (hoCat.homMk w) = 𝟙 ((hoCat.map f).obj (hoCat.mk x)) := by
  rw [hoCat.homMk_eq_of_isEquivalentObj h, hoCat.homMk_idHom, CategoryTheory.Functor.map_id]

/-- The image of the class of a composite arrow is the composite of the images. -/
theorem map_homMk_comp {n : ℕ} {X Y : NUpleSimplicialSpace.{v} (n + 1)} (f : X ⟶ Y)
    {x y z : X.Obj} {a : (X.homSpace x y).Obj} {b : (X.homSpace y z).Obj}
    {c : (X.homSpace x z).Obj} (hc : TensorCat.IsCompositeArrow X a b c) :
    (hoCat.map f).map (hoCat.homMk c) =
      (hoCat.map f).map (hoCat.homMk a) ≫ (hoCat.map f).map (hoCat.homMk b) := by
  rw [← homMk_comp_of_isComposite hc, CategoryTheory.Functor.map_comp]

/-- A category whose objects and morphisms label those of a Segal space `X` up to equivalence
maps by an equivalence to the homotopy category of every `Y` with a map from an equal space that
gives an equivalence of homotopy categories. -/
theorem isEquivalence_of_labels {X X' Y : NUpleSimplicialSpace.{v} 1} (H : X = X') (f : X' ⟶ Y)
    [(hoCat.map f).IsEquivalence] (hX : IsSegalSpace X'.zeroSlice) {C : Type*} [Category C]
    (lab : C → X.Obj) (arr : ∀ {g g' : C}, (g ⟶ g') → (X.homSpace (lab g) (lab g')).Obj)
    (hid : ∀ g, (hoCat.map (eqToHom H ≫ f)).map (hoCat.homMk (arr (𝟙 g))) = 𝟙 _)
    (hcomp : ∀ {g g' g'' : C} (η : g ⟶ g') (θ : g' ⟶ g''),
      (hoCat.map (eqToHom H ≫ f)).map (hoCat.homMk (arr (η ≫ θ))) =
        (hoCat.map (eqToHom H ≫ f)).map (hoCat.homMk (arr η)) ≫
          (hoCat.map (eqToHom H ≫ f)).map (hoCat.homMk (arr θ)))
    (hess : ∀ w, ∃ g, IsEquivalentObj _ (lab g) w)
    (hfull : ∀ {g g' : C} (w), ∃ η : g ⟶ g', IsEquivalentObj _ (arr η) w)
    (hfaithful : ∀ {g g' : C} (η θ : g ⟶ g'), IsEquivalentObj _ (arr η) (arr θ) → η = θ) :
    ({ obj := fun g => (hoCat.map (eqToHom H ≫ f)).obj (hoCat.mk (lab g))
       map := fun η => (hoCat.map (eqToHom H ≫ f)).map (hoCat.homMk (arr η))
       map_id := hid
       map_comp := fun η θ => hcomp η θ } : C ⥤ hoCat Y).IsEquivalence := by
  subst H
  have hf : (hoCat.map (eqToHom rfl ≫ f)).IsEquivalence := by
    rwa [eqToHom_refl, Category.id_comp]
  have hbij : ∀ g g' : C,
      Function.Bijective fun η : g ⟶ g' => (hoCat.map (eqToHom rfl ≫ f)).map
        (hoCat.homMk (arr η)) := fun g g' =>
    Function.Bijective.comp (g := (hoCat.map (eqToHom rfl ≫ f)).map)
      ⟨Functor.map_injective _, Functor.map_surjective _⟩
      (bijective_homMk_of_labels hX (fun η : g ⟶ g' => arr η) hfull hfaithful)
  refine { faithful := ⟨fun h => (hbij _ _).1 h⟩
           full := ⟨fun φ => (hbij _ _).2 φ⟩
           essSurj := ⟨fun y => ?_⟩ }
  obtain ⟨x, hx⟩ := hoCat.mk_bijective.2 ((hoCat.map (eqToHom rfl ≫ f)).objPreimage y)
  obtain ⟨g, hg⟩ := hess x
  obtain ⟨i⟩ := hoCat.nonempty_iso_of_isEquivalentObj hg
  exact ⟨g, ⟨(hoCat.map (eqToHom rfl ≫ f)).mapIso (i ≪≫ eqToIso hx) ≪≫
    (hoCat.map (eqToHom rfl ≫ f)).objObjPreimageIso y⟩⟩

end BraidedDualizability.FFT
