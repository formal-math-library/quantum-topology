import Canon.HigherFusion.Condensation.Condenses
import Canon.HigherFusion.Condensation.Proofs.Calculus.Composition
import Canon.HigherCat.DwyerKan.Witnesses.DwyerKanSegal
import Canon.HigherCat.DwyerKan.Witnesses.DwyerKanComplete
import Canon.HigherCat.DwyerKan.Witnesses.LevelwiseEquivalence

/-!
# Calculus of condensations in n-fold Segal spaces

Condensations in n-fold Segal spaces depend only on the path components of their two objects, are
reflected by levelwise weak homotopy equivalences, and compose: if `x` condenses onto `y` and `y`
onto `z`, then `x` condenses onto `z`, because composing with a fixed arrow carries condensations
of arrows to condensations of arrows.

## Main results

* `HigherFusion.Condensation.condenses_congr`
* `HigherFusion.Condensation.condenses_of_levelwise`
* `HigherFusion.Condensation.condenses_transfer`
* `HigherFusion.Condensation.condenses_trans`
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open HigherCat HigherCat.NUpleSimplicialSpace

namespace HigherFusion.Condensation

variable {n : ℕ}

/-- Every object condenses onto itself. -/
theorem condenses_refl : ∀ {n : ℕ} (X : NUpleSimplicialSpace.{u} n) (x : X.Obj), Condenses X x x
  | 0, _, x => ⟨SSet.Edge.id x⟩
  | _ + 1, X, x => by
    obtain ⟨c⟩ := condenses_refl (X.homSpace x x) (X.idHom x)
    have h : objMap (X.compComposite x x x) (X.idComp x) = X.idHom x := compComposite_idComp X x
    exact ⟨⟨X.idComp x, h.symm ▸ c⟩⟩

/-- Maps carry condensations to condensations. -/
theorem condenses_map : ∀ {n : ℕ} {X Y : NUpleSimplicialSpace.{u} n} (f : X ⟶ Y) {x y : X.Obj},
    Condenses X x y → Condenses Y (objMap f x) (objMap f y)
  | 0, _, _, f, _, _, ⟨e⟩ => ⟨e.map (f.app _)⟩
  | n + 1, X, Y, f, x, y, ⟨⟨t, c⟩⟩ => by
    obtain ⟨d⟩ := condenses_map (homSpaceMap f y y) ⟨c⟩
    have h : objMap (Y.compComposite (objMap f y) (objMap f x) (objMap f y))
        (objMap (compSpaceMap f y x y) t) =
          objMap (homSpaceMap f y y) (objMap (X.compComposite y x y) t) :=
      congrArg (fun g => objMap g t) (compSpaceMap_comp_compComposite f y x y)
    rw [objMap_homSpaceMap_idHom, ← h] at d
    exact ⟨⟨objMap (compSpaceMap f y x y) t, d⟩⟩

/-- If levelwise weak homotopy equivalences of n-fold Segal spaces reflect condensations, then
condensations depend only on the path components of their objects. -/
theorem condenses_congr_of
    (href : ∀ {X Y : NUpleSimplicialSpace.{u} n} (w : X ⟶ Y), IsNFoldSegal X → IsNFoldSegal Y →
      (∀ K, SSet.KanComplex (X.obj K)) → (∀ K, SSet.KanComplex (Y.obj K)) →
      (∀ K, IsWeakEquivalence (w.app K)) →
      ∀ {x y : X.Obj}, Condenses Y (objMap w x) (objMap w y) → Condenses X x y)
    {X : NUpleSimplicialSpace.{u} n} (hX : IsNFoldSegal X) (kX : ∀ K, SSet.KanComplex (X.obj K))
    {x x' y y' : X.Obj} (hx : SSet.π₀.mk x = SSet.π₀.mk x') (hy : SSet.π₀.mk y = SSet.π₀.mk y')
    (h : Condenses X x y) : Condenses X x' y' := by
  obtain ⟨P, -, -, e, -, -, kP, -, he, -, hpath⟩ := exists_pathMap (𝟙 X) kX kX
  obtain ⟨γ, rfl, rfl⟩ := hpath x x' hx
  obtain ⟨δ, rfl, rfl⟩ := hpath y y' hy
  have hP : IsNFoldSegal P := (isNFoldSegal_iff_of_levelwise (e 0) kP kX (he 0)).2 hX
  exact condenses_map (e 1) (href (e 0) hP hX kP kX (he 0) h)

/-- Levelwise weak homotopy equivalences of n-fold Segal spaces of Kan complexes reflect
condensations. -/
theorem condenses_of_levelwise : ∀ {n : ℕ} {X Y : NUpleSimplicialSpace.{u} n} (w : X ⟶ Y),
    IsNFoldSegal X → IsNFoldSegal Y → (∀ K, SSet.KanComplex (X.obj K)) →
    (∀ K, SSet.KanComplex (Y.obj K)) → (∀ K, IsWeakEquivalence (w.app K)) →
    ∀ {x y : X.Obj}, Condenses Y (objMap w x) (objMap w y) → Condenses X x y
  | 0, X, Y, w, _, _, kX, _, hw, x, y, ⟨e⟩ => by
    have := kX (op (zeroIndex 0))
    refine nonempty_edge_of_π₀_mk_eq _ ((hw (op (zeroIndex 0))).bijective_mapπ₀.1 ?_)
    rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk]
    exact SSet.π₀.sound e
  | n + 1, X, Y, w, hX, hY, kX, kY, hw, x, y, ⟨⟨t, c⟩⟩ => by
    have hh : ∀ (a b : X.Obj) K, IsWeakEquivalence ((homSpaceMap w a b).app K) := fun a b =>
      isWeakEquivalence_homSpaceMapOfEq_app w rfl rfl kX kY hw
    obtain ⟨p, hp⟩ := exists_π₀_mk_objMap_eq _ (hh y x)
      (objMap (Y.compFirst (objMap w y) (objMap w x) (objMap w y)) t)
    obtain ⟨q, hq⟩ := exists_π₀_mk_objMap_eq _ (hh x y)
      (objMap (Y.compSecond (objMap w y) (objMap w x) (objMap w y)) t)
    obtain ⟨s, hs₁, hs₂⟩ := exists_compSpace_π₀_mk_eq hX p q
    have e₁ : objMap (Y.compFirst _ _ _) (objMap (compSpaceMap w y x y) s) =
        objMap (homSpaceMap w y x) (objMap (X.compFirst y x y) s) :=
      congrArg (fun g => objMap g s) (compSpaceMap_comp_compFirst w y x y)
    have e₂ : objMap (Y.compSecond _ _ _) (objMap (compSpaceMap w y x y) s) =
        objMap (homSpaceMap w x y) (objMap (X.compSecond y x y) s) :=
      congrArg (fun g => objMap g s) (compSpaceMap_comp_compSecond w y x y)
    have e₃ : objMap (Y.compComposite _ _ _) (objMap (compSpaceMap w y x y) s) =
        objMap (homSpaceMap w y y) (objMap (X.compComposite y x y) s) :=
      congrArg (fun g => objMap g s) (compSpaceMap_comp_compComposite w y x y)
    have hcomp := π₀_mk_compComposite_congr hY t (objMap (compSpaceMap w y x y) s)
      (hp.symm.trans ((π₀_mk_objMap_congr (homSpaceMap w y x) hs₁).symm.trans
        (congrArg SSet.π₀.mk e₁).symm))
      (hq.symm.trans ((π₀_mk_objMap_congr (homSpaceMap w x y) hs₂).symm.trans
        (congrArg SSet.π₀.mk e₂).symm))
    rw [e₃] at hcomp
    have hd := condenses_congr_of (fun v => condenses_of_levelwise v) (hY.homSpace _ _)
      (kanComplex_homSpace_obj kY _ _) hcomp rfl ⟨c⟩
    rw [← objMap_homSpaceMap_idHom w y] at hd
    obtain ⟨d⟩ := condenses_of_levelwise (homSpaceMap w y y) (hX.homSpace _ _) (hY.homSpace _ _)
      (kanComplex_homSpace_obj kX _ _) (kanComplex_homSpace_obj kY _ _) (hh y y) hd
    exact ⟨⟨s, d⟩⟩

/-- Condensations depend only on the path components of their objects. -/
theorem condenses_congr {X : NUpleSimplicialSpace.{u} n} (hX : IsNFoldSegal X)
    (kX : ∀ K, SSet.KanComplex (X.obj K)) {x x' y y' : X.Obj}
    (hx : SSet.π₀.mk x = SSet.π₀.mk x') (hy : SSet.π₀.mk y = SSet.π₀.mk y')
    (h : Condenses X x y) : Condenses X x' y' :=
  condenses_congr_of (fun w => condenses_of_levelwise w) hX kX hx hy h

/-- An object condenses onto every object of its path component. -/
theorem condenses_of_π₀_mk_eq {X : NUpleSimplicialSpace.{u} n} (hX : IsNFoldSegal X)
    (kX : ∀ K, SSet.KanComplex (X.obj K)) {x y : X.Obj} (h : SSet.π₀.mk x = SSet.π₀.mk y) :
    Condenses X x y :=
  condenses_congr hX kX rfl h (condenses_refl X x)

/-- Condensations pass through a zigzag `C ⟶ B ⟵ A ⟶ D` whose middle map is a levelwise weak
homotopy equivalence of n-fold Segal spaces. -/
theorem condenses_transfer {A B C D : NUpleSimplicialSpace.{u} n} {w : A ⟶ B}
    (hA : IsNFoldSegal A) (hB : IsNFoldSegal B) (kA : ∀ K, SSet.KanComplex (A.obj K))
    (kB : ∀ K, SSet.KanComplex (B.obj K)) (hw : ∀ K, IsWeakEquivalence (w.app K))
    (ι : C ⟶ B) (φ : A ⟶ D) {c c' : C.Obj} {a a' : A.Obj}
    (ha : SSet.π₀.mk (objMap w a) = SSet.π₀.mk (objMap ι c))
    (ha' : SSet.π₀.mk (objMap w a') = SSet.π₀.mk (objMap ι c'))
    (h : Condenses C c c') : Condenses D (objMap φ a) (objMap φ a') :=
  condenses_map φ (condenses_of_levelwise w hA hB kA kB hw
    (condenses_congr hB kB ha.symm ha'.symm (condenses_map ι h)))

/-- The constant map at an object. -/
def toObj {A : NUpleSimplicialSpace.{u} n} (C : NUpleSimplicialSpace.{u} n) (a : A.Obj) : C ⟶ A
    where
  app K := SSet.const ((A.map (toZero K.unop).op).app (op ⦋0⦌) a)
  naturality K L φ := by
    refine Eq.trans ?_ (SSet.const_comp _ _).symm
    rw [SSet.comp_const]
    congr 1
    have h : (toZero L.unop).op = (toZero K.unop).op ≫ φ :=
      Quiver.Hom.unop_inj (hom_zeroIndex_ext _ _)
    rw [h, A.map_comp]
    rfl

/-- The constant map at an object sends every object to it. -/
theorem objMap_toObj {A C : NUpleSimplicialSpace.{u} n} (a : A.Obj) (c : C.Obj) :
    objMap (toObj C a) c = a := by
  have h : (toZero (zeroIndex n)).op = 𝟙 (op (zeroIndex n)) :=
    Quiver.Hom.unop_inj (hom_zeroIndex_ext _ _)
  simp [objMap, toObj, h]

/-- Composing with a fixed first arrow preserves condensations of arrows. -/
theorem condenses_compComposite_left {X : NUpleSimplicialSpace.{u} (n + 1)} (hX : IsNFoldSegal X)
    {a b c : X.Obj} {t t' : (X.compSpace a b c).Obj}
    (h₁ : SSet.π₀.mk (objMap (X.compFirst a b c) t) =
      SSet.π₀.mk (objMap (X.compFirst a b c) t'))
    (h : Condenses (X.homSpace b c) (objMap (X.compSecond a b c) t)
      (objMap (X.compSecond a b c) t')) :
    Condenses (X.homSpace a c) (objMap (X.compComposite a b c) t)
      (objMap (X.compComposite a b c) t') := by
  refine condenses_transfer (w := X.compEdges a b c) (hX.compSpace a b c)
    (isNFoldSegal_tensor (hX.homSpace a b) (hX.homSpace b c))
    (kanComplex_compSpace_obj hX.kanComplex_level a b c) (kanComplex_homSpace_tensor hX a b c)
    (isWeakEquivalence_compEdges_app hX a b c)
    (lift (toObj (X.homSpace b c) (objMap (X.compFirst a b c) t)) (𝟙 (X.homSpace b c)))
      (X.compComposite a b c) ?_ ?_ h
  · exact π₀_mk_prod_eq (congrArg SSet.π₀.mk (objMap_toObj (C := X.homSpace b c)
      (objMap (X.compFirst a b c) t) (objMap (X.compSecond a b c) t)).symm) rfl
  · exact π₀_mk_prod_eq (h₁.symm.trans (congrArg SSet.π₀.mk (objMap_toObj (C := X.homSpace b c)
      (objMap (X.compFirst a b c) t) (objMap (X.compSecond a b c) t')).symm)) rfl

/-- Composing with a fixed second arrow preserves condensations of arrows. -/
theorem condenses_compComposite_right {X : NUpleSimplicialSpace.{u} (n + 1)}
    (hX : IsNFoldSegal X) {a b c : X.Obj} {t t' : (X.compSpace a b c).Obj}
    (h₂ : SSet.π₀.mk (objMap (X.compSecond a b c) t) =
      SSet.π₀.mk (objMap (X.compSecond a b c) t'))
    (h : Condenses (X.homSpace a b) (objMap (X.compFirst a b c) t)
      (objMap (X.compFirst a b c) t')) :
    Condenses (X.homSpace a c) (objMap (X.compComposite a b c) t)
      (objMap (X.compComposite a b c) t') := by
  refine condenses_transfer (w := X.compEdges a b c) (hX.compSpace a b c)
    (isNFoldSegal_tensor (hX.homSpace a b) (hX.homSpace b c))
    (kanComplex_compSpace_obj hX.kanComplex_level a b c) (kanComplex_homSpace_tensor hX a b c)
    (isWeakEquivalence_compEdges_app hX a b c)
    (lift (𝟙 (X.homSpace a b)) (toObj (X.homSpace a b) (objMap (X.compSecond a b c) t)))
      (X.compComposite a b c) ?_ ?_ h
  · exact π₀_mk_prod_eq rfl (congrArg SSet.π₀.mk (objMap_toObj (C := X.homSpace a b)
      (objMap (X.compSecond a b c) t) (objMap (X.compFirst a b c) t)).symm)
  · exact π₀_mk_prod_eq rfl (h₂.symm.trans (congrArg SSet.π₀.mk (objMap_toObj (C := X.homSpace a b)
      (objMap (X.compSecond a b c) t) (objMap (X.compFirst a b c) t')).symm))

/-- In an (n+1)-fold Segal space the identity arrow of the target is a right unit for
composition, up to paths. -/
theorem exists_compSpace_idHom_right {X : NUpleSimplicialSpace.{u} (n + 1)} (hX : IsNFoldSegal X)
    {a b : X.Obj} (p : (X.homSpace a b).Obj) :
    ∃ t : (X.compSpace a b b).Obj,
      (SSet.π₀.mk (objMap (X.compFirst a b b) t) :
        SSet.π₀ (mapSpace X.zeroSlice (X.objZero a) (X.objZero b))) = SSet.π₀.mk p ∧
      (SSet.π₀.mk (objMap (X.compSecond a b b) t) :
        SSet.π₀ (mapSpace X.zeroSlice (X.objZero b) (X.objZero b))) = SSet.π₀.mk (X.idHom b) ∧
      (SSet.π₀.mk (objMap (X.compComposite a b b) t) :
        SSet.π₀ (mapSpace X.zeroSlice (X.objZero a) (X.objZero b))) = SSet.π₀.mk p := by
  obtain ⟨t, e₁, e₂, e₃⟩ := isComposite_idPoint_right X.zeroSlice
    (hX.isSegalSpace_zeroSlice.1 0) (x := X.objZero a) (y := X.objZero b) (SSet.π₀.mk p)
  exact ⟨t, e₁, e₂.trans (congrArg SSet.π₀.mk (X.idHom_eq_idPoint b)).symm, e₃⟩

/-- Condensations compose. -/
theorem condenses_trans : ∀ {n : ℕ} {X : NUpleSimplicialSpace.{u} n}, IsNFoldSegal X →
    (∀ K, SSet.KanComplex (X.obj K)) →
    ∀ {x y z : X.Obj}, Condenses X x y → Condenses X y z → Condenses X x z
  | 0, X, _, kX, x, y, z, ⟨e⟩, ⟨e'⟩ => by
    have := kX (op (zeroIndex 0))
    exact nonempty_edge_of_π₀_mk_eq _ ((SSet.π₀.sound e).trans (SSet.π₀.sound e'))
  | n + 1, X, hX, kX, x, y, z, ⟨⟨t₁, c₁⟩⟩, ⟨⟨t₂, c₂⟩⟩ => by
    obtain ⟨s₁, hs₁, hs₁'⟩ := exists_compSpace_π₀_mk_eq hX (objMap (X.compFirst z y z) t₂)
      (objMap (X.compFirst y x y) t₁)
    obtain ⟨s₂, hs₂, hs₂'⟩ := exists_compSpace_π₀_mk_eq hX (objMap (X.compSecond y x y) t₁)
      (objMap (X.compSecond z y z) t₂)
    obtain ⟨T, hT, hT'⟩ := exists_compSpace_π₀_mk_eq hX (objMap (X.compComposite z y x) s₁)
      (objMap (X.compComposite x y z) s₂)
    obtain ⟨r, hr, hr'⟩ := exists_compSpace_π₀_mk_eq hX (objMap (X.compComposite z y x) s₁)
      (objMap (X.compSecond y x y) t₁)
    obtain ⟨a, ha, ha'⟩ := exists_compSpace_π₀_mk_eq hX (objMap (X.compFirst z y z) t₂)
      (objMap (X.compComposite y x y) t₁)
    obtain ⟨a₀, ha₀, ha₀', ha₀''⟩ := exists_compSpace_idHom_right hX
      (objMap (X.compFirst z y z) t₂)
    obtain ⟨b, hb, hb'⟩ := exists_compSpace_π₀_mk_eq hX (objMap (X.compComposite z x y) r)
      (objMap (X.compSecond z y z) t₂)
    have A₁ := π₀_mk_compComposite_assoc hX s₁ r t₁ a hr hs₁' hr' (ha.trans hs₁.symm) ha'
    have A₂ := π₀_mk_compComposite_assoc hX r b s₂ T hb (hr'.trans hs₂.symm) (hb'.trans hs₂'.symm)
      (hT.trans hr.symm) hT'
    have kY := kanComplex_homSpace_obj kX
    have h₁ : Condenses (X.homSpace z y) (objMap (X.compComposite z y y) a)
        (objMap (X.compFirst z y z) t₂) :=
      condenses_congr (hX.homSpace z y) (kY z y) rfl ha₀''
        (condenses_compComposite_left hX (ha.trans ha₀.symm)
          (condenses_congr (hX.homSpace y y) (kY y y) ha'.symm ha₀'.symm ⟨c₁⟩))
    have h₂ : Condenses (X.homSpace z z) (objMap (X.compComposite z x z) T)
        (objMap (X.compComposite z y z) t₂) :=
      condenses_congr (hX.homSpace z z) (kY z z) A₂.symm rfl
        (condenses_compComposite_right hX hb'
          (condenses_congr (hX.homSpace z y) (kY z y) (hb.trans A₁.symm).symm rfl h₁))
    obtain ⟨c⟩ := condenses_trans (hX.homSpace z z) (kY z z) h₂ ⟨c₂⟩
    exact ⟨⟨T, c⟩⟩

end HigherFusion.Condensation
