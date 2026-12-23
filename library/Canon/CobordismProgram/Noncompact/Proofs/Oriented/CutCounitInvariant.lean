import Canon.CobordismProgram.Noncompact.Proofs.Oriented.CounitArrow
import Canon.CobordismProgram.Noncompact.Proofs.Oriented.CutCounit
import Canon.CobordismProgram.Noncompact.Proofs.Oriented.PathTransport
import Canon.Lemmas.HigherCat.CoherentReindexEval

/-!
# Counits at a cut along paths of pairs

At a cut of the boundary of a disc, whether a pair of a theory on objects and 1-morphisms and
values on discs is a counit only depends on the path component of the pair: along an edge of
pairs the triangles and 2-morphisms move by squares of invertible arrows of paths, which keep
counits.

## Main results

* `CobordismProgram.Oriented.isCounitUpTo_of_square`: counits move along invertible squares.
* `CobordismProgram.Oriented.isCounitCut_iff_of_π₀_eq`: invariance in path components.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits
open HigherCat HigherCat.Bridge HigherBord
open CobordismLow.Local (Index)
open CobordismProgram.Noncompact (HasCompleteCells hasCompleteCells pairLevelsCells
  isComposite_assoc isIso_of_isComposite)

noncomputable section

namespace CobordismProgram.Oriented

section Counit

variable {X : NUpleSimplicialSpace.{0} 2}

/-- **Counits move along invertible squares.** -/
theorem isCounitUpTo_of_square (hX : ∀ a, IsSegalSpace ((pairLevels X).obj a))
    {t : ((pairLevels X _⦋2⦌) _⦋0⦌) _⦋0⦌} {v v' q w : HoArrow (pairLevels X _⦋1⦌)}
    {W : HoArrow (pairLevels X _⦋2⦌)} (h : IsCounitUpTo X t v) (hW : W.IsIso) (hs : W.src = t)
    (hq : q.IsIso) (h₁ : HoArrow.IsComposite v q w)
    (h₂ : HoArrow.IsComposite (W.map ((pairLevels X).δ 1)) v' w) :
    IsCounitUpTo X W.tgt v' := by
  obtain ⟨a, ω, η, ε, W₀, v₀, q₀, hω, hW₀, hWs, hWt, hv₀, hq₀, hε⟩ := h
  obtain ⟨W₁, hW₁⟩ := (hX _).exists_composite (f := W₀) (g := W) (hWt.trans hs.symm)
  obtain ⟨r, hr⟩ := (hX (op ⦋1⦌)).exists_composite (f := v₀) (g := q)
    (hv₀.endpoints.2.2.trans h₁.endpoints.1)
  obtain ⟨q₁, hq₁⟩ := (hX (op ⦋1⦌)).exists_composite (f := q₀) (g := q)
    (hε.endpoints.2.2.symm.trans (hv₀.endpoints.2.2.trans h₁.endpoints.1))
  obtain ⟨r', hr'⟩ := (hX (op ⦋1⦌)).exists_composite (f := W₁.map ((pairLevels X).δ 1)) (g := v')
    ((hW₁.map ((pairLevels X).δ 1)).endpoints.2.2.trans h₂.endpoints.1)
  have e : r = r' := HoArrow.IsComposite.unique (hX (op ⦋1⦌))
    ((isComposite_assoc (hX (op ⦋1⦌)) hv₀ h₁).1 hr)
    ((isComposite_assoc (hX (op ⦋1⦌)) (hW₁.map ((pairLevels X).δ 1)) h₂).1 hr')
  exact ⟨a, ω, η, ε, W₁, r, q₁, hω, isIso_of_isComposite (hX _) hW₁ hW₀ hW,
    hW₁.endpoints.2.1.trans hWs, hW₁.endpoints.2.2, e ▸ hr',
    isIso_of_isComposite (hX _) hq₁ hq₀ hq, (isComposite_assoc (hX (op ⦋1⦌)) hε hq₁).1 hr⟩

/-- Counits move back along invertible squares. -/
theorem isCounitUpTo_iff_of_square (hX : ∀ a, IsSegalSpace ((pairLevels X).obj a))
    {v v' q w : HoArrow (pairLevels X _⦋1⦌)}
    {W : HoArrow (pairLevels X _⦋2⦌)} (hW : W.IsIso) (hq : q.IsIso)
    (h₁ : HoArrow.IsComposite v q w)
    (h₂ : HoArrow.IsComposite (W.map ((pairLevels X).δ 1)) v' w) :
    IsCounitUpTo X W.src v ↔ IsCounitUpTo X W.tgt v' := by
  refine ⟨fun h ↦ isCounitUpTo_of_square hX h hW rfl hq h₁ h₂, fun h ↦ ?_⟩
  obtain ⟨W', hW', hWW', hW'W⟩ := exists_inverse (hX _) hW
  obtain ⟨q', hq', hqq', -⟩ := exists_inverse (hX (op ⦋1⦌)) hq
  have hp := hW'W.map ((pairLevels X).δ 1)
  rw [HoArrow.map_id_arrow, ← HoArrow.tgt_map] at hp
  obtain ⟨x, hx₁, hx₂⟩ := exists_square_inverse (hX (op ⦋1⦌)) h₁ h₂ hp hqq'
  have := isCounitUpTo_of_square hX h hW' hWW'.endpoints.1.symm hq' hx₁ hx₂
  rwa [← hWW'.endpoints.2.2, HoArrow.tgt_id] at this

end Counit

variable {K : SSet.{0}} {F : Index 2 ⥤ SSet.{0}}
  (d : (Functor.const (Ends × UnitalArrowShape)).obj K ⟶ unitalCellIndex ⋙ F)
  (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (1 + 1))

/-- The index of a disc. -/
abbrev discIndex : Ends × UnitalArrowShape := (none, ⟨(1, none), Or.inl rfl⟩)

/-- The index of the source of a disc. -/
abbrev discSource : Ends × UnitalArrowShape := (some 0, ⟨(1, none), Or.inl rfl⟩)

/-- The paths of a cut, as a map of the space of pairs. -/
def cutPaths (T : (F.obj (lowIndex.obj cutIndex)) _⦋0⦌) :
    discLifts d (Functor.uncurry.obj C) ⟶
      pathSpace ((pairLevels (C.obj (1 : ℕ)) _⦋1⦌) _⦋0⦌) :=
  pullback.snd _ _ ≫ evalEdge (F := lowIndex ⋙ F) (G := lowIndex ⋙ Functor.uncurry.obj C)
    cutToArrow T ≫ (ihom Δ[1]).map ((C.obj (1 : ℕ)).map (relabelLow ⦋1⦌).op)

/-- The paths from the sources of the values on a disc, as a map of the space of pairs. -/
def discPaths (k : K _⦋0⦌) :
    discLifts d (Functor.uncurry.obj C) ⟶
      pathSpace ((pairLevels (C.obj (1 : ℕ)) _⦋1⦌) _⦋0⦌) :=
  pullback.fst _ _ ≫ evalEdge (F := (Functor.const (Ends × UnitalArrowShape)).obj K)
    (G := unitalCellIndex ⋙ Functor.uncurry.obj C)
    (Prod.mkHom (WidePushoutShape.Hom.init 0) (𝟙 _) : discIndex ⟶ discSource) k ≫
      (ihom Δ[1]).map ((C.obj (1 : ℕ)).map (relabelLow ⦋1⦌).op)

/-- The values on a disc, as a map of the space of pairs. -/
def discValue (k : K _⦋0⦌) :
    discLifts d (Functor.uncurry.obj C) ⟶ (pairLevels (C.obj (1 : ℕ)) _⦋1⦌) _⦋1⦌ :=
  pullback.fst _ _ ≫ coherentNat.evalAt (F := (Functor.const (Ends × UnitalArrowShape)).obj K)
    (G := unitalCellIndex ⋙ Functor.uncurry.obj C) discIndex k ≫
      (C.obj (1 : ℕ)).map (relabelHigh ⦋1⦌).op

/-- The values on a cut, as a map of the space of pairs. -/
def cutValues (T : (F.obj (lowIndex.obj cutIndex)) _⦋0⦌) :
    discLifts d (Functor.uncurry.obj C) ⟶ (pairLevels (C.obj (1 : ℕ)) _⦋2⦌) _⦋0⦌ :=
  pullback.snd _ _ ≫ coherentNat.evalAt (F := lowIndex ⋙ F)
    (G := lowIndex ⋙ Functor.uncurry.obj C) cutIndex T ≫
      (C.obj (1 : ℕ)).map (relabelLow ⦋2⦌).op

/-- Maps of the values are maps of the target. -/
theorem uncurry_map_obj {a b : (Fin (1 + 1) → SimplexCategory)ᵒᵖ} (f : a ⟶ b) (m : SegalGamma) :
    (Functor.uncurry.obj C).map (Prod.mkHom (𝟙 m) f : (m, a) ⟶ (m, b)) = (C.obj m).map f := by
  simp

/-- The ends of paths moved along a map. -/
theorem paths_ev {L M Z Z' : SSet.{0}} (a : L ⟶ M) (P : M ⟶ pathSpace Z) (r : Z ⟶ Z') (i : Fin 2)
    {b : M ⟶ Z} (hb : P ≫ pathSpace.ev Z i = b) :
    (a ≫ P ≫ (ihom Δ[1]).map r) ≫ pathSpace.ev Z' i = a ≫ b ≫ r := by
  rw [Category.assoc, Category.assoc, pathSpace.map_ev, ← hb, Category.assoc]

/-- The values of a face are the values at the height. -/
theorem faceOn_evalAt (G : Index 2 ⥤ SSet.{0}) (j : Fin 2) (w : UnitalArrowShape) (k : K _⦋0⦌) :
    faceOn K G j ≫ coherentNat.evalAt (F := (Functor.const UnitalArrowShape).obj K)
        (G := unitalArrowIndex ⋙ lowIndex ⋙ G) w k =
      coherentNat.evalAt (F := (Functor.const (Ends × UnitalArrowShape)).obj K)
        (G := unitalCellIndex ⋙ G) (some j, w) k := by
  have h₁ := coherentNat.postcomp_evalAt (F := (Functor.const UnitalArrowShape).obj K)
    (Functor.whiskerRight (heightFace j) G) w k
  have h₂ := coherentNat.reindex_evalAt (Prod.sectR (C := Ends) (some j) UnitalArrowShape)
    ((Functor.const (Ends × UnitalArrowShape)).obj K) (unitalCellIndex ⋙ G) w k
  have h₃ : (Functor.whiskerRight (heightFace j) G).app w = 𝟙 _ := G.map_id _
  rw [h₃] at h₁
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₁).trans ?_)
  exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) h₂)).trans (Category.comp_id _)

/-- The values of a face of a theory are the values at the face of the family. -/
theorem lowValues_evalAt (G : Index 2 ⥤ SSet.{0}) (j : Fin 2) (w : UnitalArrowShape)
    (k : K _⦋0⦌) :
    lowValues d G j ≫ coherentNat.evalAt (F := (Functor.const UnitalArrowShape).obj K)
        (G := unitalArrowIndex ⋙ lowIndex ⋙ G) w k =
      coherentNat.evalAt (F := lowIndex ⋙ F) (G := lowIndex ⋙ G) (unitalArrowIndex.obj w)
        (((familyFace d j).app w).app _ k) := by
  have h₁ := coherentNat.precomp_evalAt (G := unitalArrowIndex ⋙ lowIndex ⋙ G) (familyFace d j) w k
  have h₂ := coherentNat.reindex_evalAt unitalArrowIndex (lowIndex ⋙ F) (lowIndex ⋙ G) w
    (((familyFace d j).app w).app _ k)
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₁).trans h₂)

variable (T : (F.obj (lowIndex.obj cutIndex)) _⦋0⦌) (k : K _⦋0⦌)

/-- The paths of a cut start at the long edges of the triangles. -/
theorem cutPaths_ev_zero :
    cutPaths d C T ≫ pathSpace.ev _ 0 =
      cutValues d C T ≫ ((pairLevels (C.obj (1 : ℕ))).δ 1).app (op ⦋0⦌) := by
  refine (paths_ev _ _ _ _ (evalEdge_ev_zero _ _)).trans ?_
  refine Eq.trans (congrArg (pullback.snd _ _ ≫ ·) ?_) (Category.assoc _ _ _).symm
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ?_).trans (Category.assoc _ _ _).symm)
  refine (congrArg (· ≫ _) (uncurry_map_obj C _ _)).trans ?_
  refine ((C.obj (1 : ℕ)).map_comp _ _).symm.trans (Eq.trans ?_ ((C.obj (1 : ℕ)).map_comp _ _))
  refine congrArg _ (Quiver.Hom.unop_inj (funext fun i ↦ ?_))
  fin_cases i
  · rfl
  · exact SimplexCategory.isTerminalZero.hom_ext _ _

/-- The paths from the sources of the values on a disc start at the sources of the values. -/
theorem discPaths_ev_zero :
    discPaths d C k ≫ pathSpace.ev _ 0 = discValue d C k ≫
      ((pairLevels (C.obj (1 : ℕ)) _⦋1⦌)).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op := by
  refine (paths_ev _ _ _ _ (evalEdge_ev_zero _ _)).trans ?_
  refine Eq.trans (congrArg (pullback.fst _ _ ≫ ·) ?_) (Category.assoc _ _ _).symm
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ?_).trans (Category.assoc _ _ _).symm)
  refine (congrArg (· ≫ _) (?_ : _ = (C.obj (1 : ℕ)).map
    (squareIndex.map (Prod.mkHom (WidePushoutShape.Hom.init 0) (𝟙 _) :
      ((none, none) : Ends × Ends) ⟶ (some 0, none))))).trans ?_
  · exact uncurry_map_obj C _ _
  refine ((C.obj (1 : ℕ)).map_comp _ _).symm.trans (Eq.trans ?_ ((C.obj (1 : ℕ)).map_comp _ _))
  refine congrArg _ (Quiver.Hom.unop_inj (funext fun i ↦ ?_))
  fin_cases i
  · rfl
  · rfl

/-- At a cut of the boundary of the disc the paths end at the same objects. -/
theorem cutPaths_ev_one
    (hT : (F.map (lowIndex.map cutToArrow)).app _ T =
      ((familyFace d 0).app ⟨(1, none), Or.inl rfl⟩).app _ k) :
    cutPaths d C T ≫ pathSpace.ev _ 1 = discPaths d C k ≫ pathSpace.ev _ 1 := by
  refine (paths_ev _ _ _ _ (evalEdge_ev_one _ _)).trans (Eq.trans ?_
    (paths_ev _ _ _ _ (evalEdge_ev_one _ _)).symm)
  refine (Category.assoc _ _ _).symm.trans (Eq.trans ?_ (Category.assoc _ _ _))
  refine congrArg (· ≫ _) ?_
  let w : UnitalArrowShape := ⟨(1, none), Or.inl rfl⟩
  let G := Functor.uncurry.obj C
  have h : (pullback.fst _ _ : discLifts d G ⟶ _) ≫ faceOn K G 0 =
      pullback.snd _ _ ≫ lowValues d G 0 := by
    have := congrArg (· ≫ CartesianMonoidalCategory.fst _ _) (pullback.condition
      (f := CartesianMonoidalCategory.lift (faceOn K G 0) (faceOn K G 1))
      (g := CartesianMonoidalCategory.lift (lowValues d G 0) (lowValues d G 1)))
    simpa only [Category.assoc, CartesianMonoidalCategory.lift_fst] using this
  have h₁ := faceOn_evalAt G 0 w k
  have h₂ := lowValues_evalAt d G 0 w k
  refine Eq.trans (congrArg (_ ≫ ·) ?_) ((congrArg (_ ≫ ·) h₁).symm.trans
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h).trans
      ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) h₂))))).symm
  exact congrArg (coherentNat.evalAt (F := lowIndex ⋙ F) (G := lowIndex ⋙ G)
    (unitalArrowIndex.obj w)) hT

section Edge

variable (hC : IsSymmetricMonoidalComplete C)
  (hT : (F.map (lowIndex.map cutToArrow)).app _ T =
    ((familyFace d 0).app ⟨(1, none), Or.inl rfl⟩).app _ k)
  (γ : Δ[1] ⟶ discLifts d (Functor.uncurry.obj C))

include hC hT in
/-- Along an edge of pairs the counits at a cut are kept both ways. -/
theorem isCounitCut_iff_of_edge :
    IsCounitCut d C (edgeEnd γ 0) k T ↔ IsCounitCut d C (edgeEnd γ 1) k T := by
  have hX := isSegalSpace_pairLevels (hasCompleteCells hC (1 : ℕ))
  let Y := pairLevels (C.obj (1 : ℕ))
  have hP := isSegalSpace_pathBisimplicial Y (op ⦋1⦌) hX
  let e := fun i ↦ (pathBisimplicial.ev Y i).app (op ⦋1⦌)
  let J₁ := pathHoArrow ((pathBisimplicial Y) _⦋1⦌) (edgeFlip γ (cutPaths d C T))
  let J₂ := pathHoArrow ((pathBisimplicial Y) _⦋1⦌) (edgeFlip γ (discPaths d C k))
  let E : HoArrow ((pathBisimplicial Y) _⦋1⦌) := HoArrow.ofEdge (edgePoint γ (discValue d C k))
  let t : (((pathBisimplicial Y) _⦋2⦌) _⦋0⦌) _⦋0⦌ := edgePoint γ (cutValues d C T)
  have hJ : ∀ (g : discLifts d (Functor.uncurry.obj C) ⟶ pathSpace ((Y _⦋1⦌) _⦋0⦌)),
      (pathHoArrow ((pathBisimplicial Y) _⦋1⦌) (edgeFlip γ g)).IsIso := fun g ↦
    isIso_pathHoArrow hP (edgeFlip γ g)
  have hm₁ : ∀ i, J₁.map (e i) = cutPath d C (edgeEnd γ i) T := fun i ↦ by
    refine (map_pathHoArrow _ _).trans (congrArg (pathHoArrow _) ((edgeFlip_ev _ _ _).trans ?_))
    rw [cutPaths, NatTrans.comp_app_apply, NatTrans.comp_app_apply]
    exact pathMap_map _ _
  have hm₂ : ∀ i, J₂.map (e i) = discSourcePath d C (edgeEnd γ i) k := fun i ↦ by
    refine (map_pathHoArrow _ _).trans (congrArg (pathHoArrow _) ((edgeFlip_ev _ _ _).trans ?_))
    rw [discPaths, NatTrans.comp_app_apply, NatTrans.comp_app_apply]
    exact pathMap_map _ _
  have hmE : ∀ i, E.map (e i) = discArrow d C (edgeEnd γ i) k := fun i ↦ by
    refine (HoArrow.map_ofEdge _ _).trans (congrArg HoArrow.ofEdge ((ev_edgePoint _ _ _).trans ?_))
    exact (NatTrans.comp_app_apply _ _ _ _).trans (NatTrans.comp_app_apply _ _ _ _)
  have hmt : ∀ i, (((pathBisimplicial.ev Y i).app (op ⦋2⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) t =
      cutTriangle d C (edgeEnd γ i) T := fun i ↦ by
    refine (ev_edgePoint _ _ _).trans ?_
    exact (NatTrans.comp_app_apply _ _ _ _).trans (NatTrans.comp_app_apply _ _ _ _)
  obtain ⟨u, hu⟩ := exists_right_quotient hP (f := J₂) (w := J₁) (hJ _)
    ((intervalVertex_edgeFlip _ _ _).trans ((congrArg (edgePoint γ)
      (cutPaths_ev_one d C T k hT).symm).trans (intervalVertex_edgeFlip _ _ _).symm))
  obtain ⟨v, hv⟩ := hP.exists_composite (f := u) (g := E) (hu.endpoints.1.trans
    ((intervalVertex_edgeFlip _ _ _).trans ((congrArg (edgePoint γ)
      (discPaths_ev_zero d C k)).trans (map_edgePoint _ _ _).symm)))
  have hsrc : v.src = (((pathBisimplicial Y).δ 1).app (op ⦋0⦌)).app (op ⦋0⦌) t := by
    rw [hv.endpoints.2.1, ← hu.endpoints.2.1]
    exact (intervalVertex_edgeFlip _ _ _).trans ((congrArg (edgePoint γ)
      (cutPaths_ev_zero d C T)).trans (map_edgePoint _ _ _).symm)
  have key : ∀ i, IsCounitCut d C (edgeEnd γ i) k T ↔
      IsCounitUpTo (C.obj (1 : ℕ)) (cutTriangle d C (edgeEnd γ i) T) (v.map (e i)) := fun i ↦ by
    have hu' := hu.map (e i)
    have hv' := hv.map (e i)
    rw [hm₁, hm₂] at hu'
    rw [hmE] at hv'
    refine ⟨?_, fun h ↦ ⟨_, _, hu', hv', h⟩⟩
    rintro ⟨v₁, u₁, h₁, h₂, h₃⟩
    have hi : (discSourcePath d C (edgeEnd γ i) k).IsIso := hm₂ i ▸ (hJ _).map _
    obtain rfl := left_unique (hX _) hi h₁ hu'
    obtain rfl := HoArrow.IsComposite.unique (hX _) h₂ hv'
    exact h₃
  obtain ⟨w, hw₁, hw₂⟩ := exists_square_pathHoArrow hX v
  have hW : (pathHoArrow (Y _⦋2⦌) (pathMap t)).map (Y.δ 1) =
      pathHoArrow (Y _⦋1⦌) (pathMap v.src) := by
    rw [map_pathHoArrow, hsrc]
    exact congrArg (pathHoArrow _) (pathMap_map t ((Y.δ 1).app (op ⦋0⦌))).symm
  rw [key, key, ← hmt, ← hmt, ev_eq_yonedaEquiv, ev_eq_yonedaEquiv]
  exact isCounitUpTo_iff_of_square hX (isIso_pathHoArrow (hX _) _) (isIso_pathHoArrow (hX _) _) hw₁
    (hW.symm ▸ hw₂)

end Edge

variable {d C}

/-- **Counits at a cut of the boundary of a disc only depend on the path component.** -/
theorem isCounitCut_iff_of_π₀_eq (hC : IsSymmetricMonoidalComplete C)
    (hT : (F.map (lowIndex.map cutToArrow)).app _ T =
      ((familyFace d 0).app ⟨(1, none), Or.inl rfl⟩).app _ k)
    {y y' : (discLifts d (Functor.uncurry.obj C)) _⦋0⦌} (h : SSet.π₀.mk y = SSet.π₀.mk y') :
    IsCounitCut d C y k T ↔ IsCounitCut d C y' k T := by
  rw [SSet.π₀.mk_eq_mk_iff] at h
  induction h with
  | rel a b hab =>
    obtain ⟨ε⟩ := hab
    have h₀ : edgeEnd (SSet.yonedaEquiv.symm ε.edge) 0 = a := by
      rw [edgeEnd, intervalVertex_zero_comp_edge ε, SSet.yonedaEquiv_const]
    have h₁ : edgeEnd (SSet.yonedaEquiv.symm ε.edge) 1 = b := by
      rw [edgeEnd, intervalVertex_one_comp_edge ε, SSet.yonedaEquiv_const]
    have := isCounitCut_iff_of_edge d C T k hC hT (SSet.yonedaEquiv.symm ε.edge)
    rwa [h₀, h₁] at this
  | refl a => rfl
  | symm a b _ ih => exact ih.symm
  | trans a b c _ _ ih ih' => exact ih.trans ih'

end CobordismProgram.Oriented

end
