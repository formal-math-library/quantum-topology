/-
Relative lifts along homotopy monomorphisms of quasicategories.
-/
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Rows.HomotopyMonomorphism
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.CoreEquivalence
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.Classification.TrivialCores
import Canon.Other.Proofs.Lemmas.HigherCategory.WeakEquivalence.Gluing
import Mathlib.AlgebraicTopology.SimplicialSet.SubcomplexColimits

/-!
# Lifting along homotopy monomorphisms of quasicategories

Let `G : X ⟶ Y` be a map of quasicategories which is a homotopy monomorphism on the cores of the
maps out of every simplex.  Gluing along faces, it is one on the cores of the maps out of the
boundary of every simplex.  So the ends of invertible paths from the image of `G` form a trivial
fibration onto their range: what is in the range simplex by simplex lifts up to invertible
homotopy, relative to any monomorphism.

## Main results

* `HigherCat.Bridge.isHomotopyPullback_diag_core_boundary`
* `HigherCat.Bridge.rlp_toRange_pathEnd`
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory Limits HomotopicalAlgebra
  SSet.modelCategoryQuillen
open MonoidalClosed (curry uncurry)
open CartesianMonoidalCategory (fst snd lift)

namespace HigherCat.Bridge

variable {X Y : SSet.{u}} [SSet.Quasicategory X] [SSet.Quasicategory Y]

omit [SSet.Quasicategory Y] in
/-- Restriction along a monomorphism is a Kan fibration of cores of maps. -/
theorem fibration_coreMap_pre {A B : SSet.{u}} (i : A ⟶ B) [Mono i] :
    Fibration (SSet.coreMap ((MonoidalClosed.pre i).app X)) := by
  have := SSet.fibration_coreMap_pre_ι (S := X) (SSet.Subcomplex.range i)
  have : IsIso (Subfunctor.toRange i) := by infer_instance
  let e : A ⟶ (SSet.Subcomplex.range i : SSet.{u}) := Subfunctor.toRange i
  have : IsIso e := ‹_›
  have he : (MonoidalClosed.pre i).app X = (MonoidalClosed.pre (SSet.Subcomplex.range i).ι).app X ≫
      (MonoidalClosed.pre e).app X := by
    rw [← NatTrans.comp_app, ← MonoidalClosed.pre_map]
    exact congrArg (fun j => (MonoidalClosed.pre j).app X) (Subfunctor.toRange_ι i).symm
  have : IsIso (SSet.coreMap ((MonoidalClosed.pre e).app X)) :=
    ⟨SSet.coreMap ((MonoidalClosed.pre (inv e)).app X), by
      rw [← SSet.coreMap_comp, ← NatTrans.comp_app, ← MonoidalClosed.pre_map, IsIso.inv_hom_id,
        MonoidalClosed.pre_id, NatTrans.id_app, SSet.coreMap_id], by
      rw [← SSet.coreMap_comp, ← NatTrans.comp_app, ← MonoidalClosed.pre_map, IsIso.hom_inv_id,
        MonoidalClosed.pre_id, NatTrans.id_app, SSet.coreMap_id]⟩
  rw [he, SSet.coreMap_comp]
  infer_instance

omit [SSet.Quasicategory X] [SSet.Quasicategory Y] in
/-- Restriction and composition of maps commute on cores. -/
theorem coreMap_pre_comp {A B : SSet.{u}} (i : A ⟶ B) (G : X ⟶ Y) :
    SSet.coreMap ((MonoidalClosed.pre i).app X) ≫ SSet.coreMap ((ihom A).map G) =
      SSet.coreMap ((ihom B).map G) ≫ SSet.coreMap ((MonoidalClosed.pre i).app Y) := by
  rw [← SSet.coreMap_comp, ← SSet.coreMap_comp, (MonoidalClosed.pre i).naturality]

omit [SSet.Quasicategory X] [SSet.Quasicategory Y] in
/-- Whether composition with a map is a homotopy monomorphism of cores of maps out of a
simplicial set only depends on it up to isomorphism. -/
theorem isHomotopyPullback_diag_core_of_iso {A B : SSet.{u}} (e : A ≅ B) (G : X ⟶ Y)
    (h : IsHomotopyPullback (𝟙 _) (𝟙 _) (SSet.coreMap ((ihom A).map G))
      (SSet.coreMap ((ihom A).map G))) :
    IsHomotopyPullback (𝟙 _) (𝟙 _) (SSet.coreMap ((ihom B).map G))
      (SSet.coreMap ((ihom B).map G)) := by
  have hiso : ∀ Z : SSet.{u}, IsIso (SSet.coreMap ((MonoidalClosed.pre e.hom).app Z)) := fun Z =>
    ⟨SSet.coreMap ((MonoidalClosed.pre e.inv).app Z), by
      rw [← SSet.coreMap_comp, ← NatTrans.comp_app, ← MonoidalClosed.pre_map, e.inv_hom_id,
        MonoidalClosed.pre_id, NatTrans.id_app, SSet.coreMap_id], by
      rw [← SSet.coreMap_comp, ← NatTrans.comp_app, ← MonoidalClosed.pre_map, e.hom_inv_id,
        MonoidalClosed.pre_id, NatTrans.id_app, SSet.coreMap_id]⟩
  have := hiso X
  have := hiso Y
  exact (isHomotopyPullback_diag_iff_of_isWeakEquivalence (isWeakEquivalence_of_isIso _)
    (isWeakEquivalence_of_isIso _) (coreMap_pre_comp e.hom G).symm).2 h

omit [SSet.Quasicategory X] in
/-- Composition with a map is a homotopy monomorphism on maps out of nothing. -/
theorem isHomotopyPullback_diag_core_bot {K : SSet.{u}} (G : X ⟶ Y) :
    IsHomotopyPullback (𝟙 _) (𝟙 _)
      (SSet.coreMap ((ihom ((⊥ : K.Subcomplex) : SSet.{u})).map G))
      (SSet.coreMap ((ihom ((⊥ : K.Subcomplex) : SSet.{u})).map G)) := by
  have hext : ∀ {Z : SSet.{u}} (T : SSet.{u})
      (f g : T ⟶ (ihom ((⊥ : K.Subcomplex) : SSet.{u})).obj Z), f = g := fun T f g =>
    MonoidalClosed.uncurry_injective (SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _
      fun y => (y.1.2 : False).elim)
  let back : (ihom ((⊥ : K.Subcomplex) : SSet.{u})).obj Y ⟶
      (ihom ((⊥ : K.Subcomplex) : SSet.{u})).obj X :=
    MonoidalClosed.curry
      { app := fun m => ↾fun y => (y.1.2 : False).elim
        naturality := fun _ _ _ => ConcreteCategory.hom_ext _ _
          fun y => (y.1.2 : False).elim }
  have : IsIso (SSet.coreMap ((ihom ((⊥ : K.Subcomplex) : SSet.{u})).map G)) :=
    ⟨SSet.coreMap back,
      (SSet.coreMap_comp _ _).symm.trans
        ((congrArg SSet.coreMap (hext _ _ _)).trans (SSet.coreMap_id _)),
      (SSet.coreMap_comp _ _).symm.trans
        ((congrArg SSet.coreMap (hext _ _ _)).trans (SSet.coreMap_id _))⟩
  exact isHomotopyPullback_diag_of_isWeakEquivalence (isWeakEquivalence_of_isIso _)

omit [SSet.Quasicategory X] [SSet.Quasicategory Y] in
/-- A pullback square gives one of cores if one leg is a Kan fibration of cores. -/
theorem isPullback_coreMap_of_isPullback {S S₁ S₂ S₀ : SSet.{u}} {f₁ : S ⟶ S₁} {f₂ : S ⟶ S₂}
    {g₁ : S₁ ⟶ S₀} {g₂ : S₂ ⟶ S₀} (sq : IsPullback f₁ f₂ g₁ g₂)
    [SSet.KanComplex (SSet.core S₁ : SSet.{u})] [Fibration (SSet.coreMap g₂)] :
    IsPullback (SSet.coreMap f₁) (SSet.coreMap f₂) (SSet.coreMap g₁) (SSet.coreMap g₂) := by
  refine IsPullback.mk' (by rw [← SSet.coreMap_comp, ← SSet.coreMap_comp, sq.w])
    (fun C u u' e₁ e₂ => (cancel_mono (SSet.core S).ι).1
      (sq.hom_ext (e₁ =≫ (SSet.core S₁).ι) (e₂ =≫ (SSet.core S₂).ι)))
    fun C u v e => ?_
  obtain ⟨l, hl₁, hl₂⟩ := sq.exists_lift (u ≫ (SSet.core S₁).ι) (v ≫ (SSet.core S₂).ι)
    (e =≫ (SSet.core S₀).ι)
  have hl : SSet.Subcomplex.range l ≤ SSet.core S := by
    rw [SSet.core_eq_preimage_inf sq]
    rintro m _ ⟨x, rfl⟩
    refine ⟨?_, ?_⟩
    · show f₁.app m (l.app m x) ∈ (SSet.core S₁).obj m
      exact Set.mem_of_eq_of_mem (ConcreteCategory.congr_hom (NatTrans.congr_app hl₁ m) x)
        (u.app m x).2
    · show f₂.app m (l.app m x) ∈ (SSet.core S₂).obj m
      exact Set.mem_of_eq_of_mem (ConcreteCategory.congr_hom (NatTrans.congr_app hl₂ m) x)
        (v.app m x).2
  exact ⟨SSet.Subcomplex.lift l hl, (cancel_mono (SSet.core S₁).ι).1 hl₁,
    (cancel_mono (SSet.core S₂).ι).1 hl₂⟩

/-- Homotopy monomorphisms of cores of maps glue along a union of subcomplexes. -/
theorem isHomotopyPullback_diag_core_sup {K : SSet.{u}} (P Q : K.Subcomplex) (G : X ⟶ Y)
    (hP : IsHomotopyPullback (𝟙 _) (𝟙 _) (SSet.coreMap ((ihom (P : SSet.{u})).map G))
      (SSet.coreMap ((ihom (P : SSet.{u})).map G)))
    (hQ : IsHomotopyPullback (𝟙 _) (𝟙 _) (SSet.coreMap ((ihom (Q : SSet.{u})).map G))
      (SSet.coreMap ((ihom (Q : SSet.{u})).map G)))
    (hPQ : IsHomotopyPullback (𝟙 _) (𝟙 _)
      (SSet.coreMap ((ihom ((P ⊓ Q : K.Subcomplex) : SSet.{u})).map G))
      (SSet.coreMap ((ihom ((P ⊓ Q : K.Subcomplex) : SSet.{u})).map G))) :
    IsHomotopyPullback (𝟙 _) (𝟙 _)
      (SSet.coreMap ((ihom ((P ⊔ Q : K.Subcomplex) : SSet.{u})).map G))
      (SSet.coreMap ((ihom ((P ⊔ Q : K.Subcomplex) : SSet.{u})).map G)) := by
  have sq : SSet.Subcomplex.BicartSq (P ⊓ Q) P Q (P ⊔ Q) := ⟨rfl, rfl⟩
  let iP := SSet.Subcomplex.homOfLE sq.le₁₂
  let iQ := SSet.Subcomplex.homOfLE sq.le₁₃
  let jP := SSet.Subcomplex.homOfLE sq.le₂₄
  let jQ := SSet.Subcomplex.homOfLE sq.le₃₄
  have := fibration_coreMap_pre (X := X) iP
  have := fibration_coreMap_pre (X := X) iQ
  have := fibration_coreMap_pre (X := Y) iP
  have := fibration_coreMap_pre (X := Y) iQ
  have pbX := isPullback_coreMap_of_isPullback (Canon.isPullback_pre_app sq.isPushout X)
  have pbY := isPullback_coreMap_of_isPullback (Canon.isPullback_pre_app sq.isPushout Y)
  have := kanComplex_hoPullback (SSet.coreMap ((MonoidalClosed.pre iP).app X))
    (SSet.coreMap ((MonoidalClosed.pre iQ).app X))
  have := kanComplex_hoPullback (SSet.coreMap ((MonoidalClosed.pre iP).app Y))
    (SSet.coreMap ((MonoidalClosed.pre iQ).app Y))
  refine (isHomotopyPullback_diag_iff_of_isWeakEquivalence
    (isWeakEquivalence_hoPullback_lift_of_fibration_fst pbX)
    (isWeakEquivalence_hoPullback_lift_of_fibration_fst pbY) ?_).2
    (isHomotopyPullback_diag_hoPullback_map (coreMap_pre_comp iP G) (coreMap_pre_comp iQ G)
      hP hQ hPQ)
  rw [hoPullback.lift_map, hoPullback.comp_lift]
  exact hoPullback.lift_congr _ (coreMap_pre_comp jP G).symm (coreMap_pre_comp jQ G).symm

/-- A face meets a union of faces in the union of their common faces. -/
theorem face_inf_foldr {n : ℕ} (S : Finset (Fin (n + 1))) (L : List (Finset (Fin (n + 1)))) :
    SSet.stdSimplex.face.{u} S ⊓
        L.foldr (fun T P => SSet.stdSimplex.face.{u} T ⊔ P) ⊥ =
      (L.map (S ⊓ ·)).foldr (fun T P => SSet.stdSimplex.face.{u} T ⊔ P) ⊥ := by
  induction L with
  | nil => exact inf_bot_eq _
  | cons T L ih =>
    refine Eq.trans ?_ (congrArg₂ (· ⊔ ·) (SSet.stdSimplex.face_inter_face S T) ih)
    exact Subfunctor.ext (funext fun m => Set.inter_union_distrib_left _ _ _)

variable (G : X ⟶ Y)
  (hG : ∀ q : ℕ, IsHomotopyPullback (𝟙 _) (𝟙 _) (SSet.coreMap ((ihom Δ[q]).map G))
    (SSet.coreMap ((ihom Δ[q]).map G)))

include hG in
/-- Composition with `G` is a homotopy monomorphism on maps out of a union of faces. -/
theorem isHomotopyPullback_diag_core_foldr {n : ℕ} :
    ∀ (k : ℕ) (L : List (Finset (Fin (n + 1)))), L.length ≤ k →
      IsHomotopyPullback (𝟙 _) (𝟙 _)
        (SSet.coreMap ((ihom ((L.foldr (fun T P => SSet.stdSimplex.face.{u} T ⊔ P) ⊥ :
          (Δ[n] : SSet.{u}).Subcomplex) : SSet.{u})).map G))
        (SSet.coreMap ((ihom ((L.foldr (fun T P => SSet.stdSimplex.face.{u} T ⊔ P) ⊥ :
          (Δ[n] : SSet.{u}).Subcomplex) : SSet.{u})).map G))
  | _, [], _ => isHomotopyPullback_diag_core_bot G
  | k + 1, T :: L, h => by
    rw [List.foldr_cons]
    refine isHomotopyPullback_diag_core_sup _ _ G ?_
      (isHomotopyPullback_diag_core_foldr k L (Nat.le_of_succ_le_succ h)) ?_
    · rcases Finset.eq_empty_or_nonempty T with rfl | hT
      · rw [SSet.stdSimplex.face_empty]
        exact isHomotopyPullback_diag_core_bot G
      · obtain ⟨m, hm⟩ : ∃ m, T.card = m + 1 := ⟨T.card - 1, by have := hT.card_pos; omega⟩
        exact isHomotopyPullback_diag_core_of_iso (SSet.stdSimplex.isoOfRepresentableBy
          (SSet.stdSimplex.faceRepresentableBy T m (T.orderIsoOfFin hm))) G (hG m)
    · rw [face_inf_foldr]
      exact isHomotopyPullback_diag_core_foldr k _ (by simpa using Nat.le_of_succ_le_succ h)

include hG in
/-- Composition with `G` is a homotopy monomorphism on maps out of the boundary of a simplex. -/
theorem isHomotopyPullback_diag_core_boundary (n : ℕ) :
    IsHomotopyPullback (𝟙 _) (𝟙 _)
      (SSet.coreMap ((ihom ((∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex) : SSet.{u})).map G))
      (SSet.coreMap ((ihom ((∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex) : SSet.{u})).map G)) := by
  have e : (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex) =
      ((List.finRange (n + 1)).map fun i => ({i}ᶜ : Finset (Fin (n + 1)))).foldr
        (fun T P => SSet.stdSimplex.face.{u} T ⊔ P) ⊥ := by
    have key : ∀ L : List (Fin (n + 1)),
        (L.map fun i => ({i}ᶜ : Finset (Fin (n + 1)))).foldr
          (fun T P => SSet.stdSimplex.face.{u} T ⊔ P) ⊥ =
          ⨆ i ∈ L, SSet.stdSimplex.face.{u} {i}ᶜ := fun L => by
      induction L with
      | nil => simp
      | cons i L ih => simp [ih, iSup_or, iSup_sup_eq]
    rw [key, SSet.boundary_eq_iSup]
    simp
  rw [e]
  exact isHomotopyPullback_diag_core_foldr G hG _ _ le_rfl

omit [SSet.Quasicategory Y] in
/-- The map of a point of the core is one into it. -/
theorem range_le_core_of_point {B : SSet.{u}} (z : B ⟶ X) :
    SSet.Subcomplex.range (curry (fst B Δ[0] ≫ z)) ≤ SSet.core ((ihom B).obj X) :=
  SSet.range_le_core_ihom _ fun b _ => SSet.isEquivalenceEdge_mk'_app
    (SSet.isEquivalenceEdge_σ b) z

omit [SSet.Quasicategory X] [SSet.Quasicategory Y] in
/-- The values at a vertex of a map into the core of maps are equivalences. -/
theorem isEquivalenceEdge_uncurry_app {B C : SSet.{u}}
    (φ : C ⟶ (SSet.core ((ihom B).obj X) : SSet.{u})) (b : B _⦋0⦌) (c : C _⦋1⦌) :
    SSet.IsEquivalenceEdge_o (SSet.Edge.mk'
      ((uncurry (φ ≫ (SSet.core _).ι)).app _ (B.σ 0 b, c))) := by
  have h := (φ.app _ c).2 (𝟙 _)
  rw [op_id, Functor.map_id_apply] at h
  refine SSet.isEquivalenceEdge_of_edge_eq (e := SSet.Edge.mk' _) ?_
    (SSet.isEquivalenceEdge_mk'_app h (Canon.evalVertex b X))
  show ((φ ≫ (SSet.core _).ι) ≫ Canon.evalVertex b X).app _ c = _
  rw [Canon.comp_evalVertex]
  exact congrArg ((uncurry (φ ≫ (SSet.core _).ι)).app _) (Prod.ext
    (congrArg (fun g => B.map (Quiver.Hom.op g) b) (Subsingleton.elim _ _)) rfl)

include hG in
/-- If `G` is a homotopy monomorphism on the cores of maps out of every simplex, the ends of
invertible paths from its image form a trivial fibration onto their range. -/
theorem rlp_toRange_pathEnd :
    (MorphismProperty.monomorphisms SSet.{u}).rlp (Subfunctor.toRange (SSet.pathEnd G)) := by
  rw [SSet.rlp_monomorphisms]
  intro A B i hi
  cases hi with
  | mk n => ?_
  refine ⟨fun {a b} sq => ?_⟩
  obtain ⟨s, hs⟩ := (SSet.yonedaEquiv b).2
  let D : (Δ[n] : SSet.{u}).Subcomplex := ∂Δ[n]
  let sσ : Δ[n] ⟶ SSet.pathSpace_o G := SSet.yonedaEquiv.symm s
  have hsσ : sσ ≫ SSet.pathEnd G = b ≫ (SSet.Subcomplex.range (SSet.pathEnd G)).ι := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    exact hs
  obtain ⟨H, hH, hHw⟩ := SSet.exists_homotopy_pathSpace a
  obtain ⟨K, hK, -⟩ := SSet.exists_homotopy_pathSpace sσ
  have hab : a ≫ SSet.pathEnd G = D.ι ≫ sσ ≫ SSet.pathEnd G := by
    rw [hsσ]
    exact sq.w =≫ (SSet.Subcomplex.range (SSet.pathEnd G)).ι
  have homCore : ∀ {B : SSet.{u}} {f g : B ⟶ Y} (L : SSet.Homotopy f g), L.IsInvertible →
      SSet.Subcomplex.range (curry L.h) ≤ SSet.core ((ihom B).obj Y) := fun L hL =>
    SSet.range_le_core_ihom _ fun b c => hL.isEquivalenceEdge_app (SSet.isEquivalenceEdge_σ b) c
  have curryEnd : ∀ {B : SSet.{u}} (L : B ⊗ Δ[1] ⟶ Y) (i : Fin 2),
      intervalVertex i ≫ curry L = curry (fst B Δ[0] ≫
        lift (𝟙 B) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) ≫ L) := fun L i => by
    rw [← MonoidalClosed.curry_natural_left]
    refine congrArg curry ?_
    rw [← Category.assoc]
    refine congrArg (· ≫ L) ?_
    ext : 1 <;> simp [intervalVertex, SSet.comp_const]
  let Φ := SSet.coreMap ((ihom (Δ[n] : SSet.{u})).map G)
  let Φ' := SSet.coreMap ((ihom (D : SSet.{u})).map G)
  let x : Δ[0] ⟶ (SSet.core ((ihom (D : SSet.{u})).obj X) : SSet.{u}) :=
    SSet.Subcomplex.lift _ (range_le_core_of_point (a ≫ SSet.pathStart G))
  let z : Δ[0] ⟶ (SSet.core ((ihom (Δ[n] : SSet.{u})).obj X) : SSet.{u}) :=
    SSet.Subcomplex.lift _ (range_le_core_of_point (sσ ≫ SSet.pathStart G))
  let k : Δ[1] ⟶ (SSet.core ((ihom (Δ[n] : SSet.{u})).obj Y) : SSet.{u}) :=
    SSet.Subcomplex.lift _ (homCore K hK)
  let h : Δ[1] ⟶ (SSet.core ((ihom (D : SSet.{u})).obj Y) : SSet.{u}) :=
    SSet.Subcomplex.lift _ (homCore H hH)
  have := fibration_coreMap_pre (X := X) D.ι
  have := fibration_coreMap_pre (X := Y) D.ι
  obtain ⟨z', k', hz', hk'₀, hk'₁, hk'⟩ := exists_lift_path (coreMap_pre_comp D.ι G)
    (isHomotopyPullback_diag_core_boundary G hG n) z x k
    ((cancel_mono (SSet.core _).ι).1 ((curryEnd K.h 0).trans (Eq.trans
      (congrArg (fun e => curry (fst _ _ ≫ e))
        (K.h₀.trans (Category.assoc _ _ _).symm))
      ((congrArg curry (Category.assoc _ _ _).symm).trans
        (MonoidalClosed.curry_natural_right _ _)))))
    h
    ((cancel_mono (SSet.core _).ι).1 ((curryEnd H.h 0).trans (Eq.trans
      (congrArg (fun e => curry (fst _ _ ≫ e))
        (H.h₀.trans (Category.assoc _ _ _).symm))
      ((congrArg curry (Category.assoc _ _ _).symm).trans
        (MonoidalClosed.curry_natural_right _ _)))))
    (by
      refine (cancel_mono (SSet.core _).ι).1 ((curryEnd H.h 1).trans ?_)
      refine MonoidalClosed.uncurry_injective ?_
      rw [MonoidalClosed.uncurry_curry]
      show fst _ _ ≫ SSet.ι₁ ≫ H.h = uncurry ((intervalVertex 1 ≫ curry K.h) ≫
        (MonoidalClosed.pre D.ι).app Y)
      rw [MonoidalClosed.uncurry_pre_app, curryEnd, MonoidalClosed.uncurry_curry]
      show _ = D.ι ▷ Δ[0] ≫ fst _ _ ≫ SSet.ι₁ ≫ K.h
      rw [CartesianMonoidalCategory.whiskerRight_fst_assoc, H.h₁, K.h₁, hab])
  let Z : Δ[n] ⟶ X := lift (𝟙 _) (SSet.stdSimplex.isTerminalObj₀.from _) ≫
    uncurry (z' ≫ (SSet.core _).ι)
  have hfst : ∀ {B : SSet.{u}},
      fst B Δ[0] ≫ lift (𝟙 B) (SSet.stdSimplex.isTerminalObj₀.from B) = 𝟙 _ := fun {B} =>
    CartesianMonoidalCategory.hom_ext _ _ (by simp)
      (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
  let K' : SSet.Homotopy (Z ≫ G) (b ≫ (SSet.Subcomplex.range (SSet.pathEnd G)).ι) :=
    { h := uncurry (k' ≫ (SSet.core _).ι)
      rel := by ext _ ⟨⟨_, e⟩, _⟩; exact e.elim
      h₀ := by
        have e := congrArg uncurry (hk'₀ =≫ (SSet.core _).ι)
        rw [Category.assoc, MonoidalClosed.uncurry_natural_left] at e
        have e' : uncurry ((z' ≫ Φ) ≫ (SSet.core _).ι) = uncurry (z' ≫ (SSet.core _).ι) ≫ G := by
          rw [← MonoidalClosed.uncurry_natural_right]
          rfl
        refine Eq.trans ?_ ((congrArg (lift (𝟙 _) (SSet.stdSimplex.isTerminalObj₀.from _) ≫ ·)
          (e.trans e')).trans (Category.assoc _ _ _).symm)
        rw [← Category.assoc]
        refine congrArg (· ≫ _) (CartesianMonoidalCategory.hom_ext _ _ (by simp) ?_)
        simp [intervalVertex, SSet.comp_const]
      h₁ := by
        have e := congrArg uncurry (hk'₁ =≫ (SSet.core _).ι)
        rw [Category.assoc, MonoidalClosed.uncurry_natural_left] at e
        have e' : uncurry ((intervalVertex 1 ≫ k) ≫ (SSet.core _).ι) =
            fst (Δ[n] : SSet.{u}) Δ[0] ≫ SSet.ι₁ ≫ K.h := by
          refine (congrArg uncurry (Category.assoc _ _ _)).trans ?_
          refine (congrArg (fun t => uncurry (intervalVertex 1 ≫ t))
            (SSet.Subcomplex.lift_ι _ (homCore K hK))).trans ?_
          rw [curryEnd, MonoidalClosed.uncurry_curry]
          rfl
        refine Eq.trans ?_ ((congrArg (lift (𝟙 _) (SSet.stdSimplex.isTerminalObj₀.from _) ≫ ·)
          (e.trans e')).trans ?_)
        · rw [← Category.assoc]
          refine congrArg (· ≫ _) (CartesianMonoidalCategory.hom_ext _ _ (by simp) ?_)
          simp [intervalVertex, SSet.comp_const]
        · rw [CartesianMonoidalCategory.lift_fst_assoc, Category.id_comp, K.h₁]
          exact hsσ }
  have hK' : K'.IsInvertible := fun v => by
    refine SSet.isEquivalenceEdge_of_edge_eq (e := SSet.Edge.mk' _) ?_
      (isEquivalenceEdge_uncurry_app k' v (SSet.stdSimplex.objMk₁ 1))
    exact congrArg (K'.h.app _) (Prod.ext (SSet.Edge.id_edge v).symm rfl)
  have hKi : D.ι ▷ Δ[1] ≫ K'.h = H.h := by
    refine (MonoidalClosed.uncurry_pre_app _ _ _).symm.trans ?_
    refine Eq.trans ?_ (MonoidalClosed.uncurry_curry H.h)
    exact congrArg uncurry (hk' =≫ (SSet.core _).ι)
  have hZi : D.ι ≫ Z = a ≫ SSet.pathStart G := by
    have e := congrArg uncurry (hz' =≫ (SSet.core _).ι)
    have e' : uncurry (((z' ≫ SSet.coreMap ((MonoidalClosed.pre D.ι).app X))) ≫
        (SSet.core _).ι) = D.ι ▷ Δ[0] ≫ uncurry (z' ≫ (SSet.core _).ι) := by
      rw [← MonoidalClosed.uncurry_pre_app]
      rfl
    have e'' : uncurry (x ≫ (SSet.core _).ι) = fst _ _ ≫ a ≫ SSet.pathStart G :=
      (congrArg uncurry (SSet.Subcomplex.lift_ι _ _)).trans (MonoidalClosed.uncurry_curry _)
    refine Eq.trans ?_ ((congrArg (lift (𝟙 _) (SSet.stdSimplex.isTerminalObj₀.from _) ≫ ·)
      (e'.symm.trans (e.trans e''))).trans (by
        rw [CartesianMonoidalCategory.lift_fst_assoc, Category.id_comp]))
    rw [← Category.assoc, ← Category.assoc]
    refine congrArg (· ≫ _) (CartesianMonoidalCategory.hom_ext _ _ (by simp) ?_)
    exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  obtain ⟨l, hl, hlb, hlp⟩ := SSet.exists_hom_pathSpace Z K' hK'
  refine CommSq.HasLift.mk' ⟨l, ?_,
    (cancel_mono (SSet.Subcomplex.range (SSet.pathEnd G)).ι).1 ((Category.assoc _ _ _).trans
      ((congrArg (l ≫ ·) (Subfunctor.toRange_ι _)).trans hlb))⟩
  ext m w
  refine SSet.PathSimplex.ext ?_ ?_
  · exact ConcreteCategory.congr_hom
      (NatTrans.congr_app ((congrArg (D.ι ≫ ·) hl).trans hZi) m) w
  · show (l.app m (D.ι.app m w)).path = (a.app m w).path
    rw [hlp, ← SSet.yonedaEquiv_symm_comp, comp_whiskerRight_assoc, hKi]
    exact hHw m w

end HigherCat.Bridge
