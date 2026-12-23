/-
The transport of boundaries along maps of labels.
-/
import Canon.FusionFieldTheory.Proofs.Extension.BoundaryTransport
import Canon.FusionFieldTheory.Proofs.Extension.RowLabel

/-!
# Transports along maps of labels

Let members over two sets of labels be compared along a map of labels, compatibly with their
values and curves. Then the boundaries at pinned vertices go to boundaries, and as transports are
natural and trivial on degenerate columns, the image of the transport along a pinned column is
the transport along its image.

## Main definitions

* `FusionFieldTheory.Extension.RowMembers.LabelMap`: members compared along a map of labels.
* `FusionFieldTheory.Extension.RowMembers.LabelMap.pins`: images of pinned members.

## Main results

* `FusionFieldTheory.Extension.RowMembers.LabelMap.pins_boundary`: boundaries go to boundaries.
* `FusionFieldTheory.Extension.RowMembers.IsTransport.map_label`: **transports go to transports.**
-/

open CategoryTheory Simplicial Opposite Limits HigherCat HigherCat.Bridge
open CobordismLow
open CobordismLow.DimensionTwo.DualPart
open CobordismLow.Slices (forgetLast)
open FusionFieldTheory.Codiagonal (onLevels shiftLevels joinIndex lineIndex)
open FusionFieldTheory.CircleValue (cellMap)
open scoped Bicategory

noncomputable section

namespace FusionFieldTheory.Extension.RowMembers

variable {F : Local.Diagram 1} {M : Local.Diagram 2} {φ : forgetLast ⋙ F ⟶ M} {m m' : ℕ}

/-- The values of the boundaries at pinned vertices are boundaries. -/
theorem isBoundary_of_eq (D : RowMembers φ m)
    {W : joinIndex ⋙ F ⟶ onLevels shiftLevels ⋙ M}
    {h₀ : MonoidalCategoryStruct.tensorUnit SSet.{0} ⟶ M.obj (Local.Index.mk m (cellIndex 0 0))}
    {u : levelPoint (pinned (labelCells M m)) 0} (hW : IsStrictBoundary φ W m h₀)
    (hu : imageAt (pinnedι _) u = headValue h₀ 0) {j : Fin 2} {c : (D.Pins 0 1) _⦋0⦌}
    {E : levelPoint (pinned (labelCells M m)) 1}
    (h : (D.colEnd j ≫ D.boundary hW hu).app (op ⦋0⦌) c = E) :
    IsBoundary W u ((D.colEnd j ≫ D.curve 0).app (op ⦋0⦌) c)
      ((D.colEnd j ≫ pullback.fst _ _).app (op ⦋0⦌) c) E := by
  have hb := D.isPinnedBox_boundary hW hu 0 ((D.colEnd j).app (op ⦋0⦌) c)
  rw [show (SSet.const u : D.Pins 0 0 ⟶ _).app (op ⦋0⦌) ((D.colEnd j).app (op ⦋0⦌) c) = u from
    (congrArg (fun θ : ⦋0⦌ ⟶ ⦋0⦌ ↦ ((pinned (labelCells M m) _⦋0⦌) _⦋0⦌).map θ.op u)
      (Subsingleton.elim _ (𝟙 _))).trans (by rw [op_id, CategoryTheory.Functor.map_id]; rfl)] at hb
  exact h ▸ hb

/-- Members over two sets of labels compared along a map of labels. -/
structure LabelMap (g : @Quiver.Hom SegalGamma _ m m') (D : RowMembers φ m)
    (D' : RowMembers φ m') where
  /-- The images of members. -/
  app (a b : ℕ) : D.members.obj (Local.Index.mk m (cellIndex a b)) ⟶
    D'.members.obj (Local.Index.mk m' (cellIndex a b))
  /-- Images commute with faces. -/
  app_map {a b a' b' : ℕ} (θ : ⦋a'⦌ ⟶ ⦋a⦌) (θ' : ⦋b'⦌ ⟶ ⦋b⦌) :
    D.members.map (cellMap m θ θ') ≫ app a' b' = app a b ≫ D'.members.map (cellMap m' θ θ')
  /-- The values of images are the images of values. -/
  app_value (a b : ℕ) : app a b ≫ D'.value.app _ = D.value.app _ ≫
    ((cellsMap 1 ((Functor.curry.obj M).map g)).app (op ⦋a⦌)).app (op ⦋b⦌)
  /-- The curves of images are the images of curves. -/
  app_slice (a : ℕ) : app a 0 ≫ D'.slice a = D.slice a ≫ F.map (labelLine g ⦋a⦌)

namespace LabelMap

variable {g : @Quiver.Hom SegalGamma _ m m'} {D : RowMembers φ m} {D' : RowMembers φ m'}
  (L : LabelMap g D D')

/-- The image of a pinned member. -/
def pins (a b : ℕ) : D.Pins a b ⟶ D'.Pins a b :=
  pullback.map _ _ _ _ (((labelSpace g).app (op ⦋a⦌)).app (op ⦋b⦌)) (L.app a b)
    (((cellsMap 1 ((Functor.curry.obj M).map g)).app (op ⦋a⦌)).app (op ⦋b⦌))
    (congrArg (fun t : pinned (labelCells M m) ⟶ labelCells M m' ↦
      (t.app (op ⦋a⦌)).app (op ⦋b⦌)) (pinnedMap_comp_pinnedι _).symm)
    (L.app_value a b).symm

theorem pins_fst (a b : ℕ) : L.pins a b ≫ pullback.fst _ _ =
    pullback.fst _ _ ≫ ((labelSpace g).app (op ⦋a⦌)).app (op ⦋b⦌) :=
  pullback.lift_fst _ _ _

theorem pins_snd (a b : ℕ) : L.pins a b ≫ pullback.snd _ _ = pullback.snd _ _ ≫ L.app a b :=
  pullback.lift_snd _ _ _

/-- Images commute with faces of pinned members. -/
theorem pins_pinMap {a b a' b' : ℕ} (θ : ⦋a'⦌ ⟶ ⦋a⦌) (θ' : ⦋b'⦌ ⟶ ⦋b⦌) :
    D.pinMap θ θ' ≫ L.pins a' b' = L.pins a b ≫ D'.pinMap θ θ' := by
  apply pullback.hom_ext
  · simp only [Category.assoc, pins_fst, pinMap_fst]
    rw [← Category.assoc (D.pinMap θ θ'), pinMap_fst, ← Category.assoc (L.pins a b), pins_fst]
    simp only [Category.assoc]
    refine congrArg (pullback.fst _ _ ≫ ·) ?_
    rw [((labelSpace g).app (op ⦋a'⦌)).naturality, ← Category.assoc, ← NatTrans.comp_app,
      (labelSpace g).naturality, NatTrans.comp_app, Category.assoc]
  · simp only [Category.assoc, pins_snd, pinMap_snd]
    rw [← Category.assoc (D.pinMap θ θ'), pinMap_snd, ← Category.assoc (L.pins a b), pins_snd]
    simp only [Category.assoc, L.app_map]

/-- The curves of images are the images of curves. -/
theorem pins_curve (a : ℕ) :
    L.pins a 0 ≫ D'.curve a = D.curve a ≫ F.map (labelLine g ⦋a⦌) := by
  rw [← Category.assoc, pins_snd, Category.assoc, L.app_slice, Category.assoc]

variable {W : joinIndex ⋙ F ⟶ onLevels shiftLevels ⋙ M}
  {h₀ : MonoidalCategoryStruct.tensorUnit SSet.{0} ⟶ M.obj (Local.Index.mk m (cellIndex 0 0))}
  {h₀' : MonoidalCategoryStruct.tensorUnit SSet.{0} ⟶ M.obj (Local.Index.mk m' (cellIndex 0 0))}
  {u : levelPoint (pinned (labelCells M m)) 0}
  (hW : IsStrictBoundary φ W m h₀) (hu : imageAt (pinnedι _) u = headValue h₀ 0)
  (hW' : IsStrictBoundary φ W m' h₀') (hu' : imageAt (pinnedι _) (labelPin g u) = headValue h₀' 0)

/-- The image of the boundary at a pinned vertex is the boundary at its image. -/
theorem pins_boundary : L.pins 0 0 ≫ D'.boundary hW' hu' =
    D.boundary hW hu ≫ ((labelSpace g).app (op ⦋1⦌)).app (op ⦋0⦌) := by
  refine SSet.hom_ext fun q ↦ ConcreteCategory.hom_ext _ _ fun z ↦ ?_
  obtain ⟨⟨n⟩⟩ := q
  refine IsPinnedBox.unique (D'.isPinnedBox_boundary hW' hu' n ((L.pins 0 0).app (op ⦋n⦌) z)) ?_
  have h := IsPinnedBox.map_label g (D.isPinnedBox_boundary hW hu n z)
  have e₁ : (D'.curve 0).app (op ⦋n⦌) ((L.pins 0 0).app (op ⦋n⦌) z) =
      labelCut g ((D.curve 0).app (op ⦋n⦌) z) :=
    congrArg (fun k ↦ k.app (op ⦋n⦌) z) (L.pins_curve 0)
  have e₂ : (pullback.fst _ _ : D'.Pins 0 0 ⟶ _).app (op ⦋n⦌) ((L.pins 0 0).app (op ⦋n⦌) z) =
      labelPin g ((pullback.fst _ _ : D.Pins 0 0 ⟶ _).app (op ⦋n⦌) z) :=
    congrArg (fun k ↦ k.app (op ⦋n⦌) z) (L.pins_fst 0 0)
  have e₃ : (SSet.const (labelPin g u) : D'.Pins 0 0 ⟶ _).app (op ⦋n⦌)
      ((L.pins 0 0).app (op ⦋n⦌) z) =
      labelPin g ((SSet.const u : D.Pins 0 0 ⟶ _).app (op ⦋n⦌) z) :=
    congrArg (fun k ↦ k.app (op ⦋n⦌) z) ((SSet.comp_const (L.pins 0 0) _).trans
      (SSet.const_comp u (((labelSpace g).app (op ⦋0⦌)).app (op ⦋0⦌))).symm)
  rw [labelCut_cutsAt] at h
  rw [e₁, e₂, e₃]
  exact ⟨h.image, fun i ↦ (h.column i).trans (congrArg (degenerateColumn 0)
    (by fin_cases i <;> rfl))⟩

end LabelMap

variable {g : @Quiver.Hom SegalGamma _ m m'} {D : RowMembers φ m} {D' : RowMembers φ m'}
  {W : joinIndex ⋙ F ⟶ onLevels shiftLevels ⋙ M}
  {h₀ : MonoidalCategoryStruct.tensorUnit SSet.{0} ⟶ M.obj (Local.Index.mk m (cellIndex 0 0))}
  {h₀' : MonoidalCategoryStruct.tensorUnit SSet.{0} ⟶ M.obj (Local.Index.mk m' (cellIndex 0 0))}
  {u : levelPoint (pinned (labelCells M m)) 0}
  {hW : IsStrictBoundary φ W m h₀} {hu : imageAt (pinnedι _) u = headValue h₀ 0}
  (L : LabelMap g D D') (hW' : IsStrictBoundary φ W m' h₀')
  (hu' : imageAt (pinnedι _) (labelPin g u) = headValue h₀' 0)
  {hM : IsSymmetricMonoidalComplete (Functor.curry.obj M)} {hF : Canon.IsInjectivelyFibrant M}
  {e a : LabelBicat hM m} {e' a' : LabelBicat hM m'}

/-- **Maps of labels carry transports to transports.** -/
theorem IsTransport.map_label {c : (D.Pins 0 1) _⦋0⦌} {P Q : e ⟶ a} {ω : P ≅ Q}
    (h : D.IsTransport hW hu hM hF c ω) (he : (labelMap hM g).obj e = e')
    (ha : (labelMap hM g).obj a = a') :
    D'.IsTransport hW' hu' hM hF ((L.pins 0 1).app (op ⦋0⦌) c)
      ((labelHom hM g he ha).mapIso ω) := by
  let hZ := (isMarked_label hM m).isPinned.segal 1
  let hZ' := (isMarked_label hM m').isPinned.segal 1
  let Φ := (labelSpace (M := M) g).app (op ⦋1⦌)
  let deg := D.pinMap (𝟙 ⦋0⦌) (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0)
  have := D.kanComplex_pins hM 0 1
  obtain ⟨q, hq⟩ := (D.isWeakEquivalence_pinMap hF hM 1).bijective_mapπ₀.2 (.mk c)
  obtain ⟨x, rfl⟩ := q.mk_surjective
  obtain ⟨t⟩ := HoPoint.nonempty_iso_of_π₀_eq (hZ := D.isSegalSpace_pins hM 0 1)
    (p := ⟨deg.app (op ⦋0⦌) x⟩) (q := ⟨c⟩) ((SSet.mapπ₀_mk deg x).symm.trans hq)
  let E := fun j : Fin 2 ↦ pathMap hZ (D.isSegalSpace_pins hM 0 1)
    (D.colEnd j ≫ D.boundary hW hu)
  let p : HoPoint hZ := ⟨(D.boundary hW hu).app (op ⦋0⦌) x⟩
  have hsrc : ∀ j, ((E j).obj ⟨deg.app (op ⦋0⦌) x⟩).point = p.point := fun j ↦
    (point_pathMap_obj _ _).trans (congrArg (fun k ↦ ((k : D.Pins 0 0 ⟶ _) ≫
      D.boundary hW hu).app (op ⦋0⦌) x) (D.const_comp_pinMap j))
  have e₀ : ((E 0).obj ⟨c⟩).point = P.edge := (congrArg (fun w : HoArrow _ ↦ w.src) h).symm
  have e₁ : ((E 1).obj ⟨c⟩).point = Q.edge := (congrArg (fun w : HoArrow _ ↦ w.tgt) h).symm
  obtain ⟨g₀, k₀⟩ := HoPoint.exists_arrow_eq (HoPoint.arrow ((E 0).map t.hom)) (p := p)
    (q := P.point) (hsrc 0) e₀
  obtain ⟨g₁, k₁⟩ := HoPoint.exists_arrow_eq (HoPoint.arrow ((E 1).map t.hom)) (p := p)
    (q := Q.point) (hsrc 1) e₁
  have hg : g₀ ≫ ω.hom = g₁ :=
    IsTransport.comp_eq D hW hu hM (𝟙 _) t.hom (x₀ := x) rfl h g₀ g₁
      (k₀.trans (by rw [Category.id_comp])) (k₁.trans (by rw [Category.id_comp]))
  let P' := (labelHom hM g he ha).obj P
  let Q' := (labelHom hM g he ha).obj Q
  let p' : HoPoint hZ' := (HoPoint.map (hZ' := hZ') Φ).obj p
  have hP : (Φ.app (op ⦋0⦌)).app (op ⦋0⦌) P.edge = P'.edge := (edge_labelHom hM g he ha P).symm
  have hQ : (Φ.app (op ⦋0⦌)).app (op ⦋0⦌) Q.edge = Q'.edge := (edge_labelHom hM g he ha Q).symm
  obtain ⟨G₀, K₀⟩ := HoPoint.exists_arrow_eq ((HoPoint.arrow g₀).map Φ) (p := p')
    (q := P'.point) rfl hP
  obtain ⟨G₁, K₁⟩ := HoPoint.exists_arrow_eq ((HoPoint.arrow g₁).map Φ) (p := p')
    (q := Q'.point) rfl hQ
  have hG : G₀ ≫ ((labelHom hM g he ha).mapIso ω).hom = G₁ := by
    refine (comp_eq_comp_of_arrow (k := (HoPoint.map (hZ' := hZ') Φ).map g₁)
      (h := 𝟙 ((HoPoint.map (hZ' := hZ') Φ).obj p))
      (((Functor.map_comp _ _ _).symm.trans (congrArg _ hg)).trans (Category.id_comp _).symm)
      ((HoPoint.arrow_map _ _).trans K₀.symm) ?_ (h' := 𝟙 p') rfl
      ((HoPoint.arrow_map _ _).trans K₁.symm)).trans (Category.id_comp _)
    exact (HoPoint.arrow_map _ _).trans (cellArrowOf_labelHom hM g he ha ω.hom).symm
  -- the boundaries at the ends of the image column
  have hB : ∀ j : Fin 2, L.pins 0 1 ≫ D'.colEnd j ≫ D'.boundary hW' hu' =
      (D.colEnd j ≫ D.boundary hW hu) ≫ Φ.app (op ⦋0⦌) := fun j ↦ by
    rw [← Category.assoc (L.pins 0 1), ← L.pins_pinMap, Category.assoc,
      L.pins_boundary hW hu hW' hu', Category.assoc]
  have hE : ∀ j : Fin 2, constSpaceMap (D.colEnd j ≫ D.boundary hW hu) ≫ constMap _ ≫ Φ =
      constSpaceMap (L.pins 0 1 ≫ D'.colEnd j ≫ D'.boundary hW' hu') ≫ constMap _ := fun j ↦ by
    rw [← constMap_naturality, ← Category.assoc, ← Functor.map_comp, ← hB]
  have hk : ∀ j : Fin 2, (HoPoint.arrow ((E j).map t.hom)).map Φ =
      HoPoint.arrow ((pathMap hZ' (D.isSegalSpace_pins hM 0 1)
        (L.pins 0 1 ≫ D'.colEnd j ≫ D'.boundary hW' hu')).map t.hom) := fun j ↦ by
    simp only [E, HoPoint.arrow_map, HoArrow.map_map, Category.assoc, hE]
  have hPe : IsBoundary W (labelPin g u)
      ((D'.colEnd 0 ≫ D'.curve 0).app (op ⦋0⦌) ((L.pins 0 1).app (op ⦋0⦌) c))
      ((D'.colEnd 0 ≫ pullback.fst _ _).app (op ⦋0⦌) ((L.pins 0 1).app (op ⦋0⦌) c)) P'.edge :=
    D'.isBoundary_of_eq hW' hu' ((congrArg (fun k ↦ k.app (op ⦋0⦌) c)
      (hB 0)).trans
      ((congrArg ((Φ.app (op ⦋0⦌)).app (op ⦋0⦌))
        ((point_pathMap_obj _ _).symm.trans e₀)).trans hP))
  have hQe : IsBoundary W (labelPin g u)
      ((D'.colEnd 1 ≫ D'.curve 0).app (op ⦋0⦌) ((L.pins 0 1).app (op ⦋0⦌) c))
      ((D'.colEnd 1 ≫ pullback.fst _ _).app (op ⦋0⦌) ((L.pins 0 1).app (op ⦋0⦌) c)) Q'.edge :=
    D'.isBoundary_of_eq hW' hu' ((congrArg (fun k ↦ k.app (op ⦋0⦌) c)
      (hB 1)).trans
      ((congrArg ((Φ.app (op ⦋0⦌)).app (op ⦋0⦌))
        ((point_pathMap_obj _ _).symm.trans e₁)).trans hQ))
  obtain ⟨ω', hω'⟩ := D'.exists_isTransport hW' hu' hM hF _ hPe hQe
  have hG' : G₀ ≫ ω'.hom = G₁ :=
    IsTransport.comp_eq D' hW' hu' hM (L.pins 0 1) t.hom (x₀ := (L.pins 0 0).app (op ⦋0⦌) x)
      (congrArg (fun k ↦ k.app (op ⦋0⦌) x) (L.pins_pinMap (𝟙 ⦋0⦌)
        (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0)))
      hω' G₀ G₁ ((K₀.trans (congrArg (HoArrow.map Φ) k₀)).trans (hk 0))
      ((K₁.trans (congrArg (HoArrow.map Φ) k₁)).trans (hk 1))
  have := HoPoint.isIso_constSpace t.hom
  have : IsIso g₀ := by
    rw [HoPoint.isIso_iff, k₀, ← HoPoint.isIso_iff]
    infer_instance
  have : IsIso G₀ := by
    rw [HoPoint.isIso_iff, K₀, ← HoPoint.arrow_map (hZ' := hZ'), ← HoPoint.isIso_iff]
    infer_instance
  have : ω' = (labelHom hM g he ha).mapIso ω :=
    Iso.ext ((cancel_epi G₀).1 (hG'.trans hG.symm))
  exact this ▸ hω'

end FusionFieldTheory.Extension.RowMembers
