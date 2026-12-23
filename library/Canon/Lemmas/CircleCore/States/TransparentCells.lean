/-
Cells in which one sees from outside what is put into a place.
-/
import Canon.Lemmas.CircleCore.FibreTransport
import Canon.Lemmas.CircleCore.Fillings.Annulus
import Canon.Lemmas.CircleCore.States.Insertion
import Canon.Lemmas.FurtherTheory.BordismLooping.ContractedBase

/-!
# Transparent cells

A cell is transparent at a place if the things that can be put in there are as good as the versions
of the whole cell that arise in this way. Then putting things in is an equivalence of categories.
Whether a cell is transparent depends only on its path component, and degenerate cells are
transparent.

## Main definitions and results

* `AdditionalLemmas.CircleCore.IsTransparent π p`: the cell `p` is transparent at the place `π`.
* `AdditionalLemmas.CircleCore.IsTransparent.isEquivalence`
* `AdditionalLemmas.CircleCore.isTransparent_iff_of_edge`
* `AdditionalLemmas.CircleCore.isTransparent_of_degenerate`,
  `AdditionalLemmas.CircleCore.isTransparent_of_point`
-/

universe u

open CategoryTheory Simplicial Opposite Limits HomotopicalAlgebra SSet.modelCategoryQuillen
open HigherCat HigherCat.NUpleSimplicialSpace
open Published3 (IsInjectivelyFibrant)
open MorphismProperty (monomorphisms)

noncomputable section

namespace AdditionalLemmas.CircleCore

section Levels

variable {X Y : NUpleSimplicialSpace.{0} 1} {k : X ⟶ Y}

/-- Trivial fibrations are weak equivalences in every level. -/
theorem isWeakEquivalence_app_of_rlp (hk : (monomorphisms (NUpleSimplicialSpace.{0} 1)).rlp k)
    (K) : HigherCat.IsWeakEquivalence (k.app K) := by
  obtain ⟨s, hs⟩ := exists_section hk
  obtain ⟨H, h₀, h₁, -⟩ := exists_homotopy_over hk (a := k ≫ s) (b := 𝟙 X)
    (by rw [Category.assoc, hs, Category.comp_id, Category.id_comp])
  refine isWeakEquivalence_of_homotopyInverse _ (s.app K) ?_
    (congrArg (fun t => HomotopyClass.mk (t.app K)) hs)
  have e (i : Fin 2) {a : X ⟶ X} (h : H ≫ pathUple.ev X i = a) :
      pathSpace.incl _ i ≫ MonoidalClosed.uncurry (H.app K) = a.app K :=
    (pathSpace.comp_ev (H.app K) i).symm.trans (congrArg (fun t => t.app K) h)
  have h := FurtherTheory.mk_incl_comp_eq (MonoidalClosed.uncurry (H.app K))
  rwa [e 0 h₀, e 1 h₁] at h

/-- **Weak equivalences of fibrant simplicial spaces are equivalences of homotopy categories.** -/
theorem isEquivalence_hoCat_map_of_isWeakEquivalence (hX : IsInjectivelyFibrant X)
    (hY : IsInjectivelyFibrant Y) (hk : ∀ K, HigherCat.IsWeakEquivalence (k.app K)) :
    (hoCat.map k).IsEquivalence := by
  have := isEquivalence_hoCat_map_of_rlp (rlp_pathsFrom_fst (k := k) hY)
  have h := isEquivalence_hoCat_map_of_rlp (rlp_pathsFromEnd hX hY hk)
  let e : hoCat.map (pullback.fst k (pathEnd Y 0)) ⋙ hoCat.map k ≅ hoCat.map (pathsFromEnd k) :=
    eqToIso (by rw [← hoCat.map_comp, pullback.condition, hoCat.map_comp]; rfl) ≪≫
      Functor.isoWhiskerLeft (hoCat.map (pullback.snd k (pathEnd Y 0))) (endsIso Y) ≪≫
        eqToIso (hoCat.map_comp _ _).symm
  have := Functor.isEquivalence_of_iso e.symm
  exact Functor.isEquivalence_of_comp_left (hoCat.map (pullback.fst k (pathEnd Y 0))) _

end Levels

section Placed

variable {n : ℕ} {R : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 2)} {m a b : ℕ}
  {π : Fin m × Fin a × Fin b} {p p' : ((grids R).obj (gridObj m a b)).Obj}

/-- Cells that agree off a place have the same things put in there. -/
def placedIso (h : AgreeOff π p p') : placed π p ≅ placed π p' where
  hom := placed.lift (placed.ι π p) (placed.looksLike_ι.of_agreeOff h)
  inv := placed.lift (placed.ι π p') (placed.looksLike_ι.of_agreeOff h.symm)
  hom_inv_id := by
    rw [← cancel_mono (placed.ι π p), Category.assoc, placed.lift_ι, placed.lift_ι,
      Category.id_comp]
  inv_hom_id := by
    rw [← cancel_mono (placed.ι π p'), Category.assoc, placed.lift_ι, placed.lift_ι,
      Category.id_comp]

theorem placedIso_hom_ι (h : AgreeOff π p p') : (placedIso h).hom ≫ placed.ι π p' = placed.ι π p :=
  placed.lift_ι _ (placed.looksLike_ι.of_agreeOff h)

/-- They are the cells with given faces off the place. -/
theorem isPullback_placed (π : Fin m × Fin a × Fin b) (p : ((grids R).obj (gridObj m a b)).Obj) :
    IsPullback (placed.ι π p) (toPoint _) (toFaces (grids R) (freeFaces π))
      (constHom p ((Functor.const _).obj Δ[0]) ≫ toFaces (grids R) (freeFaces π)) := by
  have h := IsPullback.of_hasPullback (toFaces (grids R) (freeFaces π))
    (constHom p ((Functor.const _).obj Δ[0]) ≫ toFaces (grids R) (freeFaces π))
  have e : toPoint (placed π p) = pullback.snd _ _ :=
    NatTrans.ext (funext fun _ => SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
  rw [e]
  exact h

variable (hR : IsInjectivelyFibrant (Functor.uncurry.obj R))

include hR in
/-- The things that can be put into a cell form an injectively fibrant diagram. -/
theorem isInjectivelyFibrant_placed : IsInjectivelyFibrant (placed π p) := fun A B i _ hi s => by
  have := hasLiftingProperty_toFaces (s := freeFaces π) (isInjectivelyFibrant_grids hR) i hi
  have sq : CommSq (s ≫ placed.ι π p) i (toFaces (grids R) (freeFaces π))
      (toPoint B ≫ constHom p _ ≫ toFaces (grids R) (freeFaces π)) := ⟨by
    rw [Category.assoc, (isPullback_placed π p).w]
    rfl⟩
  exact ⟨(isPullback_placed π p).lift sq.lift (toPoint B) sq.fac_right,
    (isPullback_placed π p).hom_ext (by rw [Category.assoc, IsPullback.lift_fst, sq.fac_left])
      (NatTrans.ext (funext fun _ => SSet.stdSimplex.isTerminalObj₀.hom_ext _ _))⟩

/-- Restriction to the faces that do not see a place. -/
abbrev toFree (π : Fin m × Fin a × Fin b) :
    (grids R).obj (gridObj m a b) ⟶ faces (grids R) (freeFaces π) :=
  toFaces (grids R) (freeFaces π)

include hR in
/-- This is a fibration in every level. -/
theorem fibration_toFree (K) : Fibration ((toFree (R := R) π).app K) :=
  HigherFusion.Pants.fibration_of_faces
    (isInjectivelyFibrant_flip_obj (isInjectivelyFibrant_grids hR) K) _ (freeFaces π)
    (fun k => (faces.proj (grids R) (freeFaces π) k).app K) (fun _ => rfl) (fun h => by
      ext l x
      exact Subtype.ext (funext fun k => congrArg (fun t => t.app l x) (h k)))
    fun t t' h => congrArg (fun g => g.app K)
      (faces.condition (Z := grids R) (s := freeFaces π) t t' h)

/-- All of a cell, from outside, is seen by the faces that do not see a place. -/
theorem comp_wholeCell_eq {X : NUpleSimplicialSpace.{u} n}
    {f g : X ⟶ (grids R).obj (gridObj m a b)} (h : f ≫ toFree π = g ≫ toFree π) :
    f ≫ (grids R).map (wholeCell m a b) ≫ toFree 0 =
      g ≫ (grids R).map (wholeCell m a b) ≫ toFree 0 :=
  faces.hom_ext fun k => by
    have e := congrArg (· ≫ faces.proj (grids R) (freeFaces π)
      ⟨⟨_, wholeCell m a b ≫ k.1.2⟩, fun H => k.2 ((shows_wholeCell π).sees_comp_iff.1 H)⟩) h
    have e' (f : X ⟶ (grids R).obj (gridObj m a b)) :
        (f ≫ (grids R).map (wholeCell m a b) ≫ toFree 0) ≫ faces.proj _ (freeFaces 0) k =
          f ≫ (grids R).map (wholeCell m a b ≫ k.1.2) := by
      rw [Functor.map_comp]
      rfl
    exact (e' f).trans (e.trans (e' g).symm)

/-- The map that sends a thing that is put into a cell to the whole cell. -/
abbrev placedWhole (π : Fin m × Fin a × Fin b) (p : ((grids R).obj (gridObj m a b)).Obj) :
    placed π p ⟶ placed 0 (objMap ((grids R).map (wholeCell m a b)) p) :=
  placed.map (shows_wholeCell π) (.refl _ _)

include hR in
/-- Things put into cells that are joined by a path. -/
theorem isWeakEquivalence_placedWhole_iff (γ : SSet.Edge p p') (K) :
    HigherCat.IsWeakEquivalence ((placedWhole π p).app K) ↔
      HigherCat.IsWeakEquivalence ((placedWhole π p').app K) := by
  let W := (grids R).map (wholeCell m a b)
  have sq := IsPullback.of_hasPullback (toFree (R := R) π) (toFree π)
  have sq' := IsPullback.of_hasPullback (toFree (R := R) 0) (W ≫ toFree 0)
  let φ := sq'.lift (pullback.fst _ _ ≫ W) (pullback.snd _ _)
    ((Category.assoc _ _ _).trans (comp_wholeCell_eq sq.w))
  let k (p) := sq.lift (placed.ι π p) (toPoint _ ≫ constHom p ((Functor.const _).obj Δ[0]))
    ((isPullback_placed π p).w.trans (Category.assoc _ _ _).symm)
  have hk (p) : IsPullback (k p) (toPoint _) (pullback.snd _ _) (constHom p _) :=
    .of_right (by rw [sq.lift_fst]; exact isPullback_placed π p) (sq.lift_snd _ _ _) sq
  have e (p) : constHom p ((Functor.const _).obj Δ[0]) ≫ W ≫ toFree 0 =
      constHom (objMap W p) _ ≫ toFree 0 := by rw [← Category.assoc, constHom_comp]
  let l (p) := sq'.lift (placed.ι 0 (objMap W p)) (toPoint _ ≫ constHom p _)
    (by rw [Category.assoc, e]; exact (isPullback_placed 0 (objMap W p)).w)
  have hl (p) : IsPullback (l p) (toPoint _) (pullback.snd _ _) (constHom p _) :=
    .of_right (by rw [sq'.lift_fst, e]; exact isPullback_placed 0 _) (sq'.lift_snd _ _ _) sq'
  have h (p) : placedWhole π p ≫ l p = k p ≫ φ := by
    refine sq'.hom_ext ?_ ?_
    · rw [Category.assoc, sq'.lift_fst, placed.map_ι, Category.assoc, sq'.lift_fst,
        sq.lift_fst_assoc]
    · rw [Category.assoc, sq'.lift_snd, Category.assoc, sq'.lift_snd, sq.lift_snd]
      rfl
  let ev := (evaluation (Fin n → SimplexCategory)ᵒᵖ SSet.{u}).obj K
  have : Fibration (ev.map (toFree (R := R) π)) := fibration_toFree hR K
  have : Fibration (ev.map (toFree (R := R) (0 : Fin 1 × Fin 1 × Fin 1))) := fibration_toFree hR K
  have : Fibration (ev.map (pullback.snd (toFree (R := R) π) (toFree π))) :=
    fibration_of_isPullback (sq.map ev)
  have : Fibration (ev.map (pullback.snd (toFree (R := R) 0) (W ≫ toFree 0))) :=
    fibration_of_isPullback (sq'.map ev)
  have hφ : ev.map φ ≫ ev.map (pullback.snd (toFree (R := R) 0) (W ≫ toFree 0)) =
      ev.map (pullback.snd (toFree (R := R) π) (toFree π)) := congrArg ev.map (sq'.lift_snd _ _ _)
  exact isWeakEquivalence_fibre_iff hφ
    (constHomotopy (γ.map (((grids R).obj (gridObj m a b)).map (toZero K.unop).op)))
    ((hk p).map ev) ((hk p').map ev) ((hl p).map ev) ((hl p').map ev) (congrArg ev.map (h p)) rfl
    (congrArg ev.map (h p')) rfl

end Placed

section Transparent

variable {R : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} {m a b : ℕ} {π : Fin m × Fin a × Fin b}
  {p p' : Cell R m a b} {q q' : Cell R 1 1 1}

/-- **What is put into the cell `p` at the place `π` can be seen from outside.** -/
def IsTransparent (π : Fin m × Fin a × Fin b) (p : Cell R m a b) : Prop :=
  ∀ K, HigherCat.IsWeakEquivalence ((placedWhole π p).app K)

variable (hR : IsStrictTarget R)

include hR in
/-- **Cells that are joined by a path are transparent at the same places.** -/
theorem isTransparent_iff_of_edge (γ : SSet.Edge p p') : IsTransparent π p ↔ IsTransparent π p' :=
  forall_congr' fun K => isWeakEquivalence_placedWhole_iff hR.fibrant γ K

/-- The cell put in is only given off its place. -/
theorem placed_map_eq {t : gridObj m a b ⟶ gridObj 1 1 1} (ht : Shows t π 0)
    (h : AgreeOff 0 (p.face t) q) :
    placed.map ht h = placed.map ht (.refl _ _) ≫ (placedIso h).hom := by
  rw [← cancel_mono (placed.ι 0 q), Category.assoc, placedIso_hom_ι, placed.map_ι, placed.map_ι]

include hR in
/-- **Putting things into a transparent cell is an equivalence.** -/
theorem IsTransparent.isEquivalence (hp : IsTransparent π p)
    {F : hoCat (placed 0 q) ⥤ hoCat (placed 0 q')} (hF : IsInsertion π p F) : F.IsEquivalence := by
  obtain ⟨h, h', ⟨α⟩⟩ := hF
  have := isEquivalence_placed_map hR h
  have : (hoCat.map (placed.map (shows_wholeCell π) h')).IsEquivalence :=
    isEquivalence_hoCat_map_of_isWeakEquivalence (isInjectivelyFibrant_placed hR.fibrant)
      (isInjectivelyFibrant_placed hR.fibrant) fun K => by
        rw [placed_map_eq]
        exact (hp K).comp (isWeakEquivalence_of_isIso _)
  have := Functor.isEquivalence_of_iso α.symm
  exact Functor.isEquivalence_of_comp_left (hoCat.map (placed.map (shows_cellAt π) h)) _

include hR in
/-- **Degenerate cells are transparent**: the cell `p` is the thing put in, but for a degeneracy
`s`. -/
theorem isTransparent_of_degenerate {s : gridObj 1 1 1 ⟶ gridObj m a b}
    (h : AgreeOff π p (q.face s)) (e : s ≫ cellAt π = 𝟙 _ := by exact gridObj_hom_ext)
    (e' : s ≫ wholeCell m a b = 𝟙 _ := by exact gridObj_hom_ext) : IsTransparent π p := fun K => by
  have h₀ : Shows (𝟙 (gridObj 1 1 1)) 0 0 := ⟨rfl, carries_id _, carries_id _⟩
  have hs : Shows s 0 π := shows_of_comp_cellAt (e ▸ h₀)
  let S : placed 0 q ⟶ placed π p := placed.map hs h.symm
  have hid {t : gridObj m a b ⟶ gridObj 1 1 1} (e : s ≫ t = 𝟙 _) : (q.face s).face t = q := by
    rw [q.face_face, e]
    exact congrArg (objMap · q) ((grids R).map_id _)
  have hS {t : gridObj m a b ⟶ gridObj 1 1 1} (e : s ≫ t = 𝟙 _) (ht : Shows t π 0)
      (k : AgreeOff 0 (p.face t) q) : S ≫ placed.map ht k = 𝟙 _ := by
    rw [← cancel_mono (placed.ι _ _), Category.assoc, placed.map_ι, placed.map_ι_assoc,
      ← Functor.map_comp, e, CategoryTheory.Functor.map_id, Category.comp_id, Category.id_comp]
  have k : AgreeOff 0 (p.face (cellAt π)) q := (h.map (shows_cellAt π)).trans (.of_eq (hid e))
  have k' : AgreeOff 0 (p.face (wholeCell m a b)) q :=
    (h.map (shows_wholeCell π)).trans (.of_eq (hid e'))
  have h₁ : HigherCat.IsWeakEquivalence (S.app K) := by
    refine .of_comp_right (isWeakEquivalence_app_of_rlp
      ((determines_cellAt hR.fibrant hR.monoidal hR.segal hR.point π).2 p q k) K) ?_
    rw [← NatTrans.comp_app, hS e]
    exact isWeakEquivalence_id _
  refine .of_comp_right (isWeakEquivalence_of_isIso ((placedIso k').hom.app K)) ?_
  rw [← NatTrans.comp_app, ← placed_map_eq (shows_wholeCell π) k']
  refine h₁.of_comp_left ?_
  rw [← NatTrans.comp_app, hS e']
  exact isWeakEquivalence_id _

/-- The vertices up to a step and those after it. -/
def sideOf (i : Fin a) (k : Fin (a + 1)) : Fin 2 := if k ≤ i.castSucc then 0 else 1

theorem sideOf_of_le {i : Fin a} {k : Fin (a + 1)} (h : k ≤ i.castSucc) : sideOf i k = 0 :=
  if_pos h

theorem sideOf_of_lt {i : Fin a} {k : Fin (a + 1)} (h : i.castSucc < k) : sideOf i k = 1 :=
  if_neg h.not_ge

theorem monotone_sideOf (i : Fin a) : Monotone (sideOf i) := fun k k' h => by
  rcases le_or_gt k i.castSucc with h' | h'
  · exact (sideOf_of_le h').trans_le (Fin.zero_le _)
  · rw [sideOf_of_lt h', sideOf_of_lt (h'.trans_le h)]

/-- The degeneracy that repeats the lines and levels on both sides of a place. -/
def around (π : Fin 1 × Fin a × Fin b) : gridObj 1 1 1 ⟶ gridObj 1 a b :=
  gridFace 1 ![1] (sideOf π.2.1) (sideOf π.2.2) (monotone_sideOf _) (monotone_sideOf _)

include hR in
/-- **Cells that can be contracted to a point are transparent.** -/
theorem isTransparent_of_point {p : Cell R 1 a b} {z : Cell R 1 0 0}
    (γ : SSet.Edge p (z.face (gridFace 1 ![1] (fun _ => 0) (fun _ => 0) monotone_const
      monotone_const))) (π : Fin 1 × Fin a × Fin b) : IsTransparent π p := by
  refine (isTransparent_iff_of_edge hR γ).2 (isTransparent_of_degenerate hR (s := around π)
    (q := z.face (gridFace 1 ![1] ![0, 0] ![0, 0])) ?_ ?_ ?_)
  · rw [Cell.face_face]
    exact .of_eq (congrArg z.face (gridObj_hom_ext ⟨Fin.forall_fin_two.2 ⟨rfl, rfl⟩,
      fun _ => Subsingleton.elim (α := Fin 1) _ _, fun _ => Subsingleton.elim (α := Fin 1) _ _⟩))
  · exact gridObj_hom_ext ⟨Fin.forall_fin_two.2 ⟨rfl, if_pos (by
        rw [Fin.fin_one_eq_zero π.1]
        rfl)⟩,
      Fin.forall_fin_two.2 ⟨sideOf_of_le le_rfl, sideOf_of_lt Fin.castSucc_lt_succ⟩,
      Fin.forall_fin_two.2 ⟨sideOf_of_le le_rfl, sideOf_of_lt Fin.castSucc_lt_succ⟩⟩
  · exact gridObj_hom_ext ⟨Fin.forall_fin_two.2 ⟨rfl, rfl⟩,
      Fin.forall_fin_two.2 ⟨sideOf_of_le (Fin.zero_le π.2.1.castSucc),
        sideOf_of_lt (Fin.castSucc_lt_last _)⟩,
      Fin.forall_fin_two.2 ⟨sideOf_of_le (Fin.zero_le π.2.2.castSucc),
        sideOf_of_lt (Fin.castSucc_lt_last _)⟩⟩

end Transparent

end AdditionalLemmas.CircleCore

end
