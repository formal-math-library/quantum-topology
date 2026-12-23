import Canon.CategoryTheory.Collage
import Canon.InfinityCat.LeftModuleOperad
import Canon.InfinityCat.MarkedFinSet
import Canon.InfinityCat.SemiInert
import Canon.Lemmas.HigherCat.CutIndex
import Canon.Lemmas.InfinityCat.CoherentNerveDiscrete
import Canon.Lemmas.InfinityCat.NerveColimit
import Mathlib.CategoryTheory.Comma.Over.Basic

/-!
# Tests for finite sets with marked points and their cut functor

A step of an interval goes under `cut` to the step that covers it, to the marked point exactly
when it comes after the whole image and to the base point exactly when it comes before; the
three faces of `[2]` show the three cases.  Keeping the marked point as a last ordinary one
after `cut` is the cut functor at the interval with a further last vertex.

For one marked point the nerve is, up to equivalence, that of the category of semi-inert maps out
of `{*, 1}` that are not null, and together with the null maps, joined along `collapse`, that of
the category of all semi-inert maps out of `{*, 1}`.  Its edges are the maps of `LM^⊗` between
objects with one module, without the linear orders on the preimages.

The nerve does what it is for: a map from it to the category of sets with the Segal property over
a commutative monoid is a set on which the monoid acts, in a unique way.  For several marks, sets
with an action, one for each mark, give such a map, and the maps between these are the multilinear
ones.
-/

namespace InfinityCat

namespace MarkedFinSetSanity

universe u

open CategoryTheory SSet Simplicial Opposite MarkedFin

/-! ### The cut functor -/

section Cut

variable {X Y : DeltaN.{u} 1} (f : Y ⟶ X) (c : DeltaN.Cell X.shape)

/-- The interval `[n]` has `n` steps. -/
theorem cut_obj_card (n : ℕ) : (cut.{u}.obj (op (DeltaN.of fun _ : Fin 1 => ⦋n⦌))).card = n :=
  Fin.prod_univ_one fun _ : Fin 1 => n

/-- A step goes to the step `d` exactly when `f d ≤ c` and `c + 1 ≤ f (d + 1)`. -/
theorem cut_map_eq_elem_iff (d : DeltaN.Cell Y.shape) :
    cut.map f.op (DeltaN.cellEquiv X.shape c) = MarkedPos.elem (DeltaN.cellEquiv Y.shape d) ↔
      (f 0).toOrderHom (d 0).castSucc ≤ (c 0).castSucc ∧
        (c 0).succ ≤ (f 0).toOrderHom (d 0).succ := by
  change cutPos f ((DeltaN.cellEquiv X.shape).symm _) = _ ↔ _
  rw [Equiv.symm_apply_apply, cutPos]
  refine ⟨fun h => lt_of_cutCell_eq_some f ?_, fun h => ?_⟩
  · cases hc : DeltaN.cutCell f c with
    | none =>
      rw [hc] at h
      dsimp only at h
      split at h <;> simp at h
    | some d' =>
      rw [hc] at h
      exact congrArg some ((DeltaN.cellEquiv _).injective
        (Sum.inr.inj (Option.some.inj h)))
  · have hk : ∀ k, HigherCat.cutIndex (f k).toOrderHom (c k).succ = (d k).succ := by
      intro k
      obtain rfl : k = 0 := Subsingleton.elim _ _
      rw [HigherCat.cutIndex_eq_succ_iff, ← Fin.le_castSucc_iff]
      exact h
    have : DeltaN.cutCell f c = some d := by
      rw [DeltaN.cutCell, dif_pos fun k => by rw [hk k]; exact Fin.succ_ne_zero _]
      congr 1
      funext k
      simp only [hk k, Fin.pred_succ]
    rw [this]

/-- A step goes to the marked point exactly when it comes after the whole image. -/
theorem cut_map_eq_marked_iff :
    cut.map f.op (DeltaN.cellEquiv X.shape c) = MarkedPos.marked () ↔
      (f 0).toOrderHom (Fin.last _) ≤ (c 0).castSucc := by
  change cutPos f ((DeltaN.cellEquiv X.shape).symm _) = _ ↔ _
  rw [Equiv.symm_apply_apply, cutPos]
  cases hc : DeltaN.cutCell f c with
  | none =>
    dsimp only
    split
    · next h => exact ⟨fun _ => h, fun _ => rfl⟩
    · next h => exact ⟨fun h' => absurd h' (by simp), fun h' => absurd h' h⟩
  | some d =>
    refine ⟨fun h => absurd (Option.some.inj h) Sum.inr_ne_inl, fun h => ?_⟩
    exact absurd (((lt_of_cutCell_eq_some f hc).2.trans
      ((f 0).toOrderHom.monotone (Fin.le_last _))).trans h) (not_le.2 Fin.castSucc_lt_succ)

/-- A step goes to the base point exactly when it comes before the whole image. -/
theorem cut_map_eq_base_iff :
    cut.map f.op (DeltaN.cellEquiv X.shape c) = MarkedPos.base ↔
      (c 0).succ ≤ (f 0).toOrderHom 0 := by
  change cutPos f ((DeltaN.cellEquiv X.shape).symm _) = _ ↔ _
  rw [Equiv.symm_apply_apply, cutPos]
  cases hc : DeltaN.cutCell f c with
  | none =>
    dsimp only
    have hle := le_of_cutCell_eq_none f hc
    split
    · next h =>
      refine ⟨fun h' => by simp at h', fun h' => ?_⟩
      exact absurd ((h'.trans ((f 0).toOrderHom.monotone (Fin.zero_le _))).trans h)
        (not_le.2 Fin.castSucc_lt_succ)
    · next h => exact ⟨fun _ => hle.resolve_right h, fun _ => rfl⟩
  | some d =>
    refine ⟨fun h => by simp at h, fun h => ?_⟩
    exact absurd ((h.trans ((f 0).toOrderHom.monotone (Fin.zero_le _))).trans
      (lt_of_cutCell_eq_some f hc).1) (not_le.2 Fin.castSucc_lt_succ)

/-- Along `[1] → [2]`, `0, 1 ↦ 0, 1`, the second step acts on the marked point. -/
theorem cut_last_face :
    cut.{u}.map (Quiver.Hom.op (X := DeltaN.of fun _ : Fin 1 => ⦋1⦌)
          (Y := DeltaN.of fun _ : Fin 1 => ⦋2⦌) fun _ => SimplexCategory.δ (2 : Fin 3))
        (DeltaN.cellEquiv (fun _ : Fin 1 => ⦋2⦌) fun _ => (1 : Fin 2)) = MarkedPos.marked () :=
  (cut_map_eq_marked_iff (X := DeltaN.of fun _ : Fin 1 => ⦋2⦌)
    (Y := DeltaN.of fun _ : Fin 1 => ⦋1⦌) (fun _ => SimplexCategory.δ (2 : Fin 3)) _).2
    (le_refl (1 : Fin 3))

/-- Along `[1] → [2]`, `0, 1 ↦ 1, 2`, the first step is forgotten. -/
theorem cut_first_face :
    cut.{u}.map (Quiver.Hom.op (X := DeltaN.of fun _ : Fin 1 => ⦋1⦌)
          (Y := DeltaN.of fun _ : Fin 1 => ⦋2⦌) fun _ => SimplexCategory.δ (0 : Fin 3))
        (DeltaN.cellEquiv (fun _ : Fin 1 => ⦋2⦌) fun _ => (0 : Fin 2)) = MarkedPos.base :=
  (cut_map_eq_base_iff (X := DeltaN.of fun _ : Fin 1 => ⦋2⦌)
    (Y := DeltaN.of fun _ : Fin 1 => ⦋1⦌) (fun _ => SimplexCategory.δ (0 : Fin 3)) _).2
    (le_refl (1 : Fin 3))

/-- Along `[1] → [2]`, `0, 1 ↦ 0, 2`, both steps go to the step of `[1]`. -/
theorem cut_inner_face (i : Fin 2) :
    cut.{u}.map (Quiver.Hom.op (X := DeltaN.of fun _ : Fin 1 => ⦋1⦌)
          (Y := DeltaN.of fun _ : Fin 1 => ⦋2⦌) fun _ => SimplexCategory.δ (1 : Fin 3))
        (DeltaN.cellEquiv (fun _ : Fin 1 => ⦋2⦌) fun _ => i) =
      MarkedPos.elem (DeltaN.cellEquiv (fun _ : Fin 1 => ⦋1⦌) fun _ => (0 : Fin 1)) :=
  (cut_map_eq_elem_iff (X := DeltaN.of fun _ : Fin 1 => ⦋2⦌)
    (Y := DeltaN.of fun _ : Fin 1 => ⦋1⦌) (fun _ => SimplexCategory.δ (1 : Fin 3)) _
    fun _ => (0 : Fin 1)).2
    ⟨Fin.zero_le _, Fin.le_last _⟩

/-- A map that keeps the last vertex makes no step act on the marked point. -/
theorem cut_map_ne_marked (h : (f 0).toOrderHom (Fin.last _) = Fin.last _) :
    cut.map f.op (DeltaN.cellEquiv X.shape c) ≠ MarkedPos.marked () := by
  rw [Ne, cut_map_eq_marked_iff, h, not_le]
  exact Fin.castSucc_lt_last _

/-- The map of intervals with a further last vertex that `f` gives. -/
def topMap : Fin ((Y.shape 0).len + 1 + 1) →o Fin ((X.shape 0).len + 1 + 1) :=
  (SimplexCategory.addTop.map (f 0)).toOrderHom

/-- The map with a further last vertex is that of the left actions. -/
theorem topMap_eq : (DeltaN.addMarked.map f 0).toOrderHom = topMap f :=
  rfl

/-- After `cut`, keeping the marked point as a last step gives the cut functor at the intervals
with a further last vertex. -/
theorem cutIndex_topMap :
    HigherCat.cutIndex (topMap f) (c 0).castSucc.succ =
      Option.elim (cutPos f c) 0 (Sum.elim (fun _ => Fin.last _)
        fun j => ((DeltaN.cellEquiv Y.shape).symm j 0).castSucc.succ) := by
  have hval : ∀ j : Fin ((Y.shape 0).len + 1),
      (topMap f j.castSucc : ℕ) = (f 0).toOrderHom j :=
    fun j => congrArg Fin.val (SimplexCategory.addTop_map_apply_castSucc (f 0) j)
  have hlast : (topMap f (Fin.last _) : ℕ) = (X.shape 0).len + 1 :=
    congrArg Fin.val (SimplexCategory.addTop_map_apply_last (f 0))
  cases hp : DeltaN.cutCell f c with
  | some d =>
    obtain ⟨h₁, h₂⟩ := lt_of_cutCell_eq_some f hp
    rw [Fin.le_def, Fin.val_castSucc] at h₁
    rw [Fin.le_def, Fin.val_succ] at h₂
    simp only [cutPos, hp, Option.elim_some, Sum.elim_inr, Equiv.symm_apply_apply]
    refine (HigherCat.cutIndex_eq_succ_iff _ _ _).2 ⟨?_, ?_⟩
    · rw [Fin.lt_def, hval, Fin.val_succ, Fin.val_castSucc]
      omega
    · simp only [Fin.le_def, Fin.succ_castSucc, hval, Fin.val_castSucc, Fin.val_succ]
      omega
  | none =>
    have hle := le_of_cutCell_eq_none f hp
    simp only [cutPos, hp]
    split
    · next h =>
      rw [Fin.le_def, Fin.val_castSucc] at h
      simp only [Option.elim_some, Sum.elim_inl]
      refine (HigherCat.cutIndex_eq_succ_iff _ _ (Fin.last (Y.shape 0).len)).2 ⟨?_, ?_⟩
      · have hm : ((f 0).toOrderHom (Fin.last (Y.shape 0).len) : ℕ) ≤ c 0 := h
        rw [Fin.lt_def, hval, Fin.val_succ, Fin.val_castSucc]
        omega
      · rw [Fin.le_def, Fin.succ_last, hlast, Fin.val_succ, Fin.val_castSucc]
        have := (c 0).isLt
        omega
    · next h =>
      have h0 := hle.resolve_right h
      rw [Fin.le_def, Fin.val_succ] at h0
      refine (HigherCat.cutIndex_eq_zero_iff _ _).2 (Or.inl ?_)
      rw [Fin.le_def, Fin.val_succ, Fin.val_castSucc]
      exact le_of_le_of_eq h0 (hval 0).symm

/-- The cut functor at an interval is, with the marked point kept as a last step, Segal's functor at
the interval with a further last vertex. -/
theorem cutIndex_topMap_eq_cut :
    HigherCat.cutIndex (topMap f) (c 0).castSucc.succ =
      Option.elim (cut.map f.op (DeltaN.cellEquiv X.shape c)) 0 (Sum.elim (fun _ => Fin.last _)
        fun j => ((DeltaN.cellEquiv Y.shape).symm j 0).castSucc.succ) :=
  (cutIndex_topMap f c).trans (congrArg (fun c' => Option.elim (cutPos f c') 0
    (Sum.elim (fun _ => Fin.last _) fun j =>
      ((DeltaN.cellEquiv Y.shape).symm j 0).castSucc.succ))
    ((DeltaN.cellEquiv X.shape).symm_apply_apply c).symm)

end Cut

/-! ### One marked point and semi-inert maps -/

/-- The map `{*, 1} → {*, 1, …, n + 1}` that picks the last point. -/
def pick (n : ℕ) : FinPtd.of.{u} 1 ⟶ FinPtd.of (n + 1) :=
  fun _ => some (Fin.last n)

/-- Picking a point is semi-inert. -/
theorem isSemiInert_pick (n : ℕ) : FinPtd.IsSemiInert (pick.{u} n) :=
  fun i j _ _ => Subsingleton.elim (α := Fin 1) i j

/-- A finite set with a marked point as a semi-inert map out of `{*, 1}`. -/
def toSemiInert : MarkedFin.{u} Unit ⥤ FinPtd.SemiInertArrow.{u} where
  obj x := FinPtd.SemiInertArrow.mk (pick x.card) (isSemiInert_pick x.card)
  map f := ObjectProperty.homMk (Arrow.homMk (𝟙 _) (withMarked.map f) (funext fun _ =>
    (Fin.lastCases_last (motive := fun _ => Option (Fin _))).symm))
  map_id x := ObjectProperty.hom_ext _ (Arrow.hom_ext _ _ rfl (withMarked.map_id x))
  map_comp f g := ObjectProperty.hom_ext _
    (Arrow.hom_ext _ _ (Category.id_comp _).symm (withMarked.map_comp f g))

/-- A map that fixes the marked point is the same as a pointed map of the sets with that point
kept, that fixes it. -/
theorem withMarked_bijective (x y : MarkedFin.{u} Unit) :
    Function.Bijective fun f : x ⟶ y =>
      (⟨withMarked.map f, Fin.lastCases_last (motive := fun _ => Option (Fin (y.card + 1)))⟩ :
        {g : withMarked.obj x ⟶ withMarked.obj y //
        g (Fin.last x.card) = some (Fin.last y.card)}) := by
  constructor
  · intro f g h
    funext i
    have h' : (f i).keep = (g i).keep := by
      have := congrFun (congrArg Subtype.val h) i.castSucc
      simpa [withMarked, MarkedPos.keepMap] using this
    refine Option.map_injective (fun a b hab => ?_) h'
    rcases a with a | a <;> rcases b with b | b
    · rfl
    · exact absurd hab.symm (Fin.castSucc_lt_last b).ne
    · exact absurd hab (Fin.castSucc_lt_last a).ne
    · exact congrArg Sum.inr (Fin.castSucc_injective _ hab)
  · rintro ⟨g, hg⟩
    refine ⟨fun i => (g i.castSucc).map fun j =>
      (Fin.lastCases (.inl ()) (fun l => .inr l) j : Unit ⊕ Fin y.card), Subtype.ext ?_⟩
    funext i
    induction i using Fin.lastCases with
    | last =>
      exact (Fin.lastCases_last (motive := fun _ => Option (Fin (y.card + 1)))).trans hg.symm
    | cast i =>
      refine (Fin.lastCases_castSucc (motive := fun _ => Option (Fin (y.card + 1))) i).trans ?_
      change Option.map _ (Option.map _ (g i.castSucc)) = g i.castSucc
      cases g i.castSucc with
      | none => rfl
      | some j => exact congrArg some (j.lastCases (by simp; rfl) fun l => by simp; rfl)

/-- The sets with a marked point give exactly the maps of semi-inert maps that are the identity
on `{*, 1}`. -/
theorem toSemiInert_full (x y : MarkedFin.{u} Unit) (g : toSemiInert.obj x ⟶ toSemiInert.obj y)
    (hg : g.hom.left = 𝟙 (FinPtd.of.{u} 1)) : ∃! f : x ⟶ y, toSemiInert.map f = g := by
  have hw : g.hom.right (Fin.last x.card) = some (Fin.last y.card) := by
    have := congrFun g.hom.w (0 : Fin 1)
    rw [hg] at this
    exact this.symm
  obtain ⟨f, hf⟩ := (withMarked_bijective x y).2 ⟨g.hom.right, hw⟩
  have hf' : withMarked.map f = g.hom.right := congrArg Subtype.val hf
  refine ⟨f, ObjectProperty.hom_ext _ (Arrow.hom_ext _ _ hg.symm hf'), fun f' h => ?_⟩
  exact (withMarked_bijective x y).1
    (Subtype.ext ((congrArg (fun e => e.hom.right) h).trans hf'.symm))

/-- Every semi-inert map out of `{*, 1}` that is not null is, up to a bijection of its target,
one of those of the sets with a marked point. -/
theorem exists_iso_pick {n : ℕ} (g : FinPtd.of.{u} 1 ⟶ FinPtd.of n) (hg : ¬ FinPtd.IsNull g) :
    ∃ m, ∃ e : FinPtd.of.{u} n ≅ FinPtd.of (m + 1), g ≫ e.hom = pick m := by
  obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.1 fun h => hg fun i => by
    obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    exact h
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, (Nat.sub_add_cancel (Fin.pos j)).symm⟩
  refine ⟨m, ⟨fun i => some (Equiv.swap j (Fin.last m) i),
    fun i => some (Equiv.swap j (Fin.last m) i), funext fun i => ?_, funext fun i => ?_⟩, ?_⟩
  · exact congrArg some (Equiv.swap_apply_self _ _ _)
  · exact congrArg some (Equiv.swap_apply_self _ _ _)
  · funext i
    obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    change (g 0).bind _ = _
    rw [hj]
    exact congrArg some (Equiv.swap_apply_left _ _)

/-- The maps from a semi-inert map that is not null to a null one are the pointed maps out of
the collapsed set: the null maps form `FinPtd`, which `collapse` joins to the marked sets. -/
theorem collapse_bijective (x : MarkedFin.{u} Unit) (n : ℕ) :
    Function.Bijective fun g : collapse.obj x ⟶ FinPtd.of.{u} n =>
      (⟨forgetMarked.app x ≫ g, congrArg (Option.bind · g)
          (Fin.lastCases_last (motive := fun _ => Option (Fin x.card)))⟩ :
        {f : withMarked.obj x ⟶ FinPtd.of.{u} n // f (Fin.last x.card) = none}) := by
  have h : ∀ (g : collapse.obj x ⟶ FinPtd.of.{u} n) (i : Fin x.card),
      (forgetMarked.app x ≫ g) i.castSucc = g i := fun g i =>
    congrArg (Option.bind · g) (Fin.lastCases_castSucc (motive := fun _ => Option (Fin x.card)) i)
  constructor
  · intro g g' e
    funext i
    rw [← h g i, ← h g' i]
    exact congrFun (congrArg Subtype.val e) i.castSucc
  · rintro ⟨f, hf⟩
    refine ⟨fun i => f i.castSucc, Subtype.ext (funext fun i => ?_)⟩
    induction i using Fin.lastCases with
    | last =>
      exact (congrArg (Option.bind · _)
        (Fin.lastCases_last (motive := fun _ => Option (Fin x.card)))).trans hf.symm
    | cast i => exact h _ i

/-- No map leads from a null map to one that is not null. -/
theorem null_comp_ne_pick {n m : ℕ} (g : FinPtd.of.{u} n ⟶ FinPtd.of (m + 1))
    {e : FinPtd.of.{u} 1 ⟶ FinPtd.of n} (he : FinPtd.IsNull e) : e ≫ g ≠ pick m := by
  intro h
  have h0 := congrFun h (0 : Fin 1)
  change (e 0).bind g = _ at h0
  rw [he 0] at h0
  exact Option.some_ne_none _ h0.symm

/-- Forgetting the kept point after keeping the marked one is forgetting the marked one. -/
theorem forgetMarked_app (x : MarkedFin.{u} Unit) :
    forgetMarked.app x (Fin.last x.card) = none ∧
      ∀ i : Fin x.card, forgetMarked.app x i.castSucc = some i :=
  ⟨Fin.lastCases_last (motive := fun _ => Option (Fin x.card)),
    fun i => Fin.lastCases_castSucc (motive := fun _ => Option (Fin x.card)) i⟩

/-! ### The nerve -/

/-- The vertices of the nerve are the finite sets. -/
theorem pt_bijective (ι : Type) : Function.Bijective (NMarked.pt.{u} (ι := ι)) :=
  nerveEquiv.symm.bijective.comp Equiv.ulift.symm.bijective

/-- An edge of the nerve from one point to none says what happens to the point: it is forgotten
or it acts on one of the marked points. -/
theorem hom_one_zero (ι : Type) :
    Nonempty ((MarkedFin.of.{u} (ι := ι) 1 ⟶ MarkedFin.of 0) ≃ Option ι) :=
  ⟨(Equiv.funUnique (Fin 1) (MarkedPos ι 0)).trans
    (Equiv.optionCongr (Equiv.sumEmpty ι (Fin 0)))⟩

/-- The nerve for one marked point has two edges from one point to none: the point is forgotten
or it acts on the marked one. -/
theorem edges_one_zero :
    Nonempty (SSet.Edge (NMarked.pt.{u} (ι := Unit) 1) (NMarked.pt 0) ≃ Option Unit) :=
  (hom_one_zero.{u} Unit).map fun e => (Equiv.ofBijective
    (nerve.edgeMk (x := (MarkedFin.of 1 : MarkedFin.{u} Unit)) (y := MarkedFin.of 0))
    ⟨fun f g h => (nerve.homEquiv_edgeMk f).symm.trans
        ((congrArg nerve.homEquiv h).trans (nerve.homEquiv_edgeMk g)),
      nerve.edgeMk_surjective⟩).symm.trans e

/-- With two marked points the nerve has three edges from one point to none: the point is
forgotten or it acts on one of the two, as for the operations of bilinear maps. -/
theorem edges_one_zero_two :
    Nonempty (SSet.Edge (NMarked.pt.{u} (ι := Bool) 1) (NMarked.pt 0) ≃ Option Bool) :=
  (hom_one_zero.{u} Bool).map fun e => (Equiv.ofBijective
    (nerve.edgeMk (x := (MarkedFin.of 1 : MarkedFin.{u} Bool)) (y := MarkedFin.of 0))
    ⟨fun f g h => (nerve.homEquiv_edgeMk f).symm.trans
        ((congrArg nerve.homEquiv h).trans (nerve.homEquiv_edgeMk g)),
      nerve.edgeMk_surjective⟩).symm.trans e

/-- Forgetting the marked point identifies acting on it with being forgotten. -/
theorem collapse_not_injective :
    ∃ f g : MarkedFin.of.{u} (ι := Unit) 1 ⟶ MarkedFin.of 0,
      f ≠ g ∧ collapse.map f = collapse.map g :=
  ⟨fun _ => MarkedPos.marked (), fun _ => MarkedPos.base,
    fun h => absurd (congrFun h (0 : Fin 1)) (by simp), rfl⟩

/-- On vertices, forgetting the marked points keeps the number of points. -/
theorem collapse_pt (ι : Type) (n : ℕ) :
    (NMarked.collapse (ι := ι)).app _ (NMarked.pt.{u} n) = NFin.pt n :=
  nerveEquiv.injective rfl

/-- The nerve receives the nerve of the cut functor, which lifts the cut map to pointed sets. -/
theorem cut_comp_collapse : NMarked.cut.{u} ≫ NMarked.collapse = NDelta.cut 1 :=
  NMarked.cut_collapse

/-! ### The semi-inert maps out of `{*, 1}` -/

/-- The category of semi-inert maps out of `{*, 1}`: the full subcategory of the pointed finite
sets under `{*, 1}` on these maps. -/
abbrev SemiInertUnder : Type u :=
  ObjectProperty.FullSubcategory fun α : Under (FinPtd.of.{u} 1) => FinPtd.IsSemiInert α.hom

/-- A set with a marked point, as the map out of `{*, 1}` that picks this point. -/
def markedUnder : MarkedFin.{u} Unit ⥤ SemiInertUnder.{u} where
  obj x := ⟨Under.mk (pick x.card), isSemiInert_pick x.card⟩
  map {_ y} f := ObjectProperty.homMk (Under.homMk (withMarked.map f) (funext fun _ =>
    Fin.lastCases_last (motive := fun _ => Option (Fin (y.card + 1)))))
  map_id x := ObjectProperty.hom_ext _ (Under.UnderMorphism.ext (withMarked.map_id x))
  map_comp f g := ObjectProperty.hom_ext _ (Under.UnderMorphism.ext (withMarked.map_comp f g))

/-- A pointed finite set, as the target of the null map out of `{*, 1}`. -/
def nullUnder : FinPtd.{u} ⥤ SemiInertUnder.{u} where
  obj n := ⟨Under.mk (Y := n) fun _ => none, FinPtd.IsNull.isSemiInert fun _ => rfl⟩
  map g := ObjectProperty.homMk (Under.homMk g rfl)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- A pointed map out of a set without its marked point, as a map from the map that picks this
point to a null map. -/
def crossUnder (x : MarkedFin.{u} Unit) (n : FinPtd.{u}) (g : collapse.obj x ⟶ n) :
    markedUnder.obj x ⟶ nullUnder.obj n :=
  ObjectProperty.homMk (Under.homMk (forgetMarked.app x ≫ g)
    (funext fun _ => congrArg (Option.bind · g) (forgetMarked_app x).1))

/-- The sets with a marked point and the pointed sets, joined along `collapse`: the maps from one
of the former to one of the latter are the pointed maps out of the set without its marked point. -/
abbrev JoinedSets : Type u :=
  CategoryTheory.Collage ((collapse.{u} (ι := Unit)).op ⋙ coyoneda)

/-- The sets with a marked point and the pointed sets, as maps out of `{*, 1}`. -/
def joinUnder : JoinedSets.{u} ⥤ SemiInertUnder.{u} :=
  CategoryTheory.Collage.mkFunctor markedUnder nullUnder crossUnder
    (fun {x y} f _ (g : collapse.obj y ⟶ _) => ObjectProperty.hom_ext _ (Under.UnderMorphism.ext
      (show forgetMarked.app x ≫ collapse.map f ≫ g = withMarked.map f ≫ forgetMarked.app y ≫ g from
        (forgetMarked.naturality_assoc f g).symm)))
    (fun x _ _ g (h : collapse.obj x ⟶ _) => ObjectProperty.hom_ext _ (Under.UnderMorphism.ext
      (Category.assoc (forgetMarked.app x) h g).symm))

/-- The functor is an equivalence. -/
theorem isEquivalence_joinUnder : joinUnder.{u}.IsEquivalence where
  faithful := ⟨fun {X Y f g} h => by
    have h' := congrArg (fun e => e.hom.right) h
    rcases X with x | m <;> rcases Y with y | n
    · exact (withMarked_bijective x y).1 (Subtype.ext h')
    · exact (collapse_bijective x n.card).1 (Subtype.ext h')
    · exact PEmpty.elim f
    · exact h'⟩
  full := ⟨fun {X Y} g => by
    have hw := fun i => congrFun (Under.w g.hom) i
    rcases X with x | m <;> rcases Y with y | n
    · obtain ⟨f, hf⟩ := (withMarked_bijective x y).2 ⟨g.hom.right, hw (0 : Fin 1)⟩
      exact ⟨f, ObjectProperty.hom_ext _ (Under.UnderMorphism.ext (congrArg Subtype.val hf))⟩
    · obtain ⟨f, hf⟩ := (collapse_bijective x n.card).2 ⟨g.hom.right, hw (0 : Fin 1)⟩
      exact ⟨f, ObjectProperty.hom_ext _ (Under.UnderMorphism.ext (congrArg Subtype.val hf))⟩
    · exact absurd (Under.w g.hom) (null_comp_ne_pick.{u, u} g.hom.right fun _ => rfl)
    · exact ⟨g.hom.right, rfl⟩⟩
  essSurj := ⟨fun α => by
    by_cases h : FinPtd.IsNull α.obj.hom
    · exact ⟨.right α.obj.right, ⟨ObjectProperty.isoMk _ (Under.isoMk (Iso.refl _)
        (funext fun i => (h i).symm))⟩⟩
    · obtain ⟨m, e, he⟩ := exists_iso_pick.{u, u} α.obj.hom h
      exact ⟨.left (of m), ⟨(ObjectProperty.isoMk _ (Under.isoMk e he)).symm⟩⟩⟩

/-- The category of semi-inert maps out of `{*, 1}` that are not null. -/
abbrev NotNull : Type u :=
  ObjectProperty.FullSubcategory fun α : SemiInertUnder.{u} => ¬ FinPtd.IsNull α.obj.hom

/-- A set with a marked point, as a map out of `{*, 1}` that is not null. -/
def markedNotNull : MarkedFin.{u} Unit ⥤ NotNull.{u} :=
  ObjectProperty.lift _ markedUnder fun _ h => Option.some_ne_none _ (h (0 : Fin 1))

/-- The sets with a marked point are the semi-inert maps out of `{*, 1}` that are not null. -/
theorem isEquivalence_markedNotNull : markedNotNull.{u}.IsEquivalence := by
  have := isEquivalence_joinUnder.{u}
  let l (x : MarkedFin.{u} Unit) : JoinedSets.{u} := .left x
  have : (markedUnder.{u}).Full :=
    ⟨fun {x y} => joinUnder.{u}.map_surjective (X := l x) (Y := l y)⟩
  have : (markedUnder.{u}).Faithful :=
    ⟨fun {x y} => joinUnder.{u}.map_injective (X := l x) (Y := l y)⟩
  refine { faithful := ?_, full := ?_, essSurj := ⟨fun α => ?_⟩ }
  · exact inferInstanceAs (ObjectProperty.lift _ markedUnder _).Faithful
  · exact inferInstanceAs (ObjectProperty.lift _ markedUnder _).Full
  · obtain ⟨m, e, he⟩ := exists_iso_pick.{u, u} α.obj.obj.hom α.property
    exact ⟨of m, ⟨(ObjectProperty.isoMk _ (ObjectProperty.isoMk _ (Under.isoMk e he))).symm⟩⟩

/-- The map from the nerve for one marked point to the nerve of the category of semi-inert maps out
of `{*, 1}` that are not null. -/
def toNotNull : NMarked.{u} Unit ⟶ nerve NotNull.{u} :=
  nerveMap markedNotNull

/-- **One marked point: the semi-inert maps.**  The nerve for one marked point is equivalent to
the nerve of the category of semi-inert maps out of `{*, 1}` that are not null. -/
theorem isEquivalence_toNotNull : IsEquivalence toNotNull.{u} :=
  have := isEquivalence_markedNotNull.{u}
  CoherentNerve.isEquivalence_nerveMap markedNotNull.asEquivalence

/-- The nerve for one marked point, as a part of the nerve of the joined sets. -/
def markedPart : NMarked.{u} Unit ⟶ nerve JoinedSets.{u} :=
  nerveMap CategoryTheory.Collage.inclLeft

/-- The nerve of the pointed sets, as a part of the nerve of the joined sets. -/
def nullPart : NFin.{u} ⟶ nerve JoinedSets.{u} :=
  nerveMap CategoryTheory.Collage.inclRight

/-- **All semi-inert maps.**  The nerve of the category of all semi-inert maps out of `{*, 1}` is
equivalent to that of the sets with a marked point and the pointed sets, joined along `collapse`.
The nerve for one marked point is the part of the maps that are not null. -/
theorem isEquivalence_nerveMap_joinUnder :
    IsEquivalence (nerveMap joinUnder.{u}) ∧
      markedPart ≫ nerveMap joinUnder = nerveMap markedUnder ∧
        nullPart ≫ nerveMap joinUnder = nerveMap nullUnder :=
  have := isEquivalence_joinUnder.{u}
  ⟨CoherentNerve.isEquivalence_nerveMap joinUnder.asEquivalence, rfl, rfl⟩

/-! ### The operad of left modules -/

open leftModuleOperad (Pair)

/-- The object `(⟨n + 1⟩, {n + 1})` of `LM^⊗`: `n` algebras and one module, the last point. -/
abbrev oneModule (n : ℕ) : Pair :=
  Pair.mk (n + 1) {Fin.last n}

variable {m n : ℕ}

/-- A map of `LM^⊗` between objects with one module sends the module to the module. -/
theorem map_last (f : oneModule m ⟶ oneModule n) :
    Pair.Hom.map f (Fin.last m) = some (Fin.last n) := by
  obtain ⟨l, s, h, rfl, -⟩ := Pair.Hom.exists_fibre_eq f (j := Fin.last n) rfl
  exact (Pair.Hom.mem_fibre f _ _).1 (h ▸ List.mem_append_right l (List.mem_singleton_self _))

/-- The map of sets with a marked point that a map of `LM^⊗` between objects with one module
gives: the linear orders on the preimages are forgotten. -/
noncomputable def forgetOrderMap (f : oneModule m ⟶ oneModule n) :
    of.{u} (ι := Unit) m ⟶ of n :=
  (Equiv.ofBijective _ (withMarked_bijective.{u} (of m) (of n))).symm ⟨Pair.Hom.map f, map_last f⟩

/-- The map without the orders has the same underlying map of pointed sets. -/
theorem withMarked_map_forgetOrderMap (f : oneModule m ⟶ oneModule n) :
    withMarked.{u}.map (forgetOrderMap f) = Pair.Hom.map f :=
  congrArg Subtype.val ((Equiv.ofBijective _
    (withMarked_bijective.{u} (of m) (of n))).apply_symm_apply ⟨Pair.Hom.map f, map_last f⟩)

/-- The functor from the full subcategory of `LM^⊗` on the objects with one module to the sets
with a marked point that forgets the linear orders on the preimages. -/
noncomputable def forgetOrder : InducedCategory Pair oneModule ⥤ MarkedFin.{u} Unit where
  obj n := of n
  map f := forgetOrderMap f.hom
  map_id n := (withMarked_bijective.{u} (of n) (of n)).1 (Subtype.ext
    ((withMarked_map_forgetOrderMap (𝟙 (Pair.mk _ _))).trans (withMarked.{u}.map_id (of n)).symm))
  map_comp {l m n} f g := (withMarked_bijective.{u} (of l) (of n)).1 (Subtype.ext (by
    change withMarked.{u}.map _ = withMarked.{u}.map _
    rw [withMarked_map_forgetOrderMap, withMarked.{u}.map_comp, withMarked_map_forgetOrderMap,
      withMarked_map_forgetOrderMap]
    rfl))

/-- Each map of sets with a marked point comes from a map of `LM^⊗`. -/
theorem forgetOrderMap_surjective :
    Function.Surjective (forgetOrderMap.{u} (m := m) (n := n)) := by
  intro f
  let α : Fin (m + 1) → Option (Fin (n + 1)) := withMarked.{u}.map f
  have hα : α (Fin.last m) = some (Fin.last n) :=
    Fin.lastCases_last (motive := fun _ => Option (Fin (n + 1)))
  refine ⟨⟨(α, fun j => (List.finRange (m + 1)).filter fun i => α i = some j),
    fun j => (List.nodup_finRange _).filter _, fun i j => by simp, ?_, ?_⟩, ?_⟩
  · rintro _ rfl j hj
    exact Option.some.inj (hj.symm.trans hα)
  · rintro _ rfl
    refine ⟨((List.finRange m).map Fin.castSucc).filter fun i => α i = some (Fin.last n),
      Fin.last m, ?_, rfl, fun i hi h => ?_⟩
    · change List.filter _ _ = _
      rw [List.finRange_succ_last, List.filter_append]
      simp [hα]
    · obtain rfl : i = Fin.last m := h
      obtain ⟨k, -, hk⟩ := List.mem_map.1 (List.mem_of_mem_filter hi)
      exact (Fin.castSucc_lt_last k).ne hk
  · exact (withMarked_bijective.{u} (of m) (of n)).1 (Subtype.ext
      (withMarked_map_forgetOrderMap _))

/-- Two maps of `LM^⊗` give the same map of sets with a marked point exactly when they differ by
the orders on the preimages. -/
theorem forgetOrderMap_eq_iff (f g : oneModule m ⟶ oneModule n) :
    forgetOrderMap.{u} f = forgetOrderMap g ↔
      ∀ j, (Pair.Hom.fibre f j).Perm (Pair.Hom.fibre g j) := by
  have h : forgetOrderMap.{u} f = forgetOrderMap g ↔ Pair.Hom.map f = Pair.Hom.map g := by
    rw [← withMarked_map_forgetOrderMap.{u}, ← withMarked_map_forgetOrderMap.{u}]
    exact ⟨congrArg withMarked.{u}.map,
      fun h => (withMarked_bijective.{u} (of m) (of n)).1 (Subtype.ext h)⟩
  refine h.trans ⟨fun h j => (List.perm_ext_iff_of_nodup (Pair.Hom.nodup_fibre _ _)
    (Pair.Hom.nodup_fibre _ _)).2 fun i => ?_, fun h => funext fun i => Option.ext fun j => ?_⟩
  · exact (Pair.Hom.mem_fibre f i j).trans (h ▸ (Pair.Hom.mem_fibre g i j).symm)
  · exact (Pair.Hom.mem_fibre f i j).symm.trans ((h j).mem_iff.trans (Pair.Hom.mem_fibre g i j))

/-- The map from the nerve of the part of `LM^⊗` with one module to the nerve for one marked point
that forgets the linear orders. -/
noncomputable def forgetOrders : nerve (InducedCategory Pair oneModule) ⟶ NMarked.{0} Unit :=
  nerveMap forgetOrder

/-- The edge of the nerve that a map of `LM^⊗` between objects with one module gives. -/
noncomputable def unorderedEdge (f : oneModule m ⟶ oneModule n) :
    SSet.Edge (NMarked.pt.{u} (ι := Unit) m) (NMarked.pt n) :=
  nerve.edgeMk (forgetOrderMap f)

/-- These edges are the images of those of the nerve of `LM^⊗`. -/
theorem forgetOrders_app_mk₁ (f : oneModule m ⟶ oneModule n) :
    forgetOrders.app (op ⦋1⦌) (ComposableArrows.mk₁ (InducedCategory.homMk (F := oneModule) f)) =
      (unorderedEdge f).edge :=
  nerveMap_app_mk₁ _ _

/-- **The operad of left modules.**  Each edge of the nerve for one marked point comes from a map
of `LM^⊗` between objects with one module. -/
theorem unorderedEdge_surjective :
    Function.Surjective (unorderedEdge.{u} (m := m) (n := n)) := fun e => by
  obtain ⟨g, rfl⟩ := nerve.edgeMk_surjective e
  obtain ⟨f, rfl⟩ := forgetOrderMap_surjective.{u} g
  exact ⟨f, rfl⟩

/-- **The operad of left modules without orders.**  Two maps of `LM^⊗` between objects with one
module give the same edge exactly when they differ by the linear orders on the preimages, which a
commutative algebra does not see. -/
theorem unorderedEdge_eq_iff (f g : oneModule m ⟶ oneModule n) :
    unorderedEdge.{u} f = unorderedEdge g ↔
      ∀ j, (Pair.Hom.fibre f j).Perm (Pair.Hom.fibre g j) := by
  rw [← forgetOrderMap_eq_iff.{u}]
  refine ⟨fun h => ?_, congrArg nerve.edgeMk⟩
  exact (nerve.homEquiv_edgeMk _).symm.trans
    ((congrArg nerve.homEquiv h).trans (nerve.homEquiv_edgeMk _))

/-! ### Modules over a commutative monoid -/

variable {A : Type} [CommMonoid A] {ι : Type} [DecidableEq ι]

/-- The product of the members at the points that a map sends to `p`. -/
def prodOver {m n : ℕ} (f : Fin m → MarkedPos ι n) (a : Fin m → A) (p : MarkedPos ι n) : A :=
  ∏ i with f i = p, a i

/-- The members over the points that a second map sends to `p`. -/
theorem prodOver_prodOver {l m n : ℕ} (f : Fin l → MarkedPos ι m) (g : Fin m → MarkedPos ι n)
    (a : Fin l → A) (p : MarkedPos ι n) :
    prodOver g (fun j => prodOver f a (.elem j)) p =
      ∏ i, ((f i).elem?.elim 1 fun j => if g j = p then a i else 1) := by
  simp only [prodOver, Finset.prod_filter (fun i => f i = _)]
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun i _ => ?_
  rcases h : f i with _ | t | j <;> simp [MarkedPos.elem?]

/-- Members are multiplied along a composite as along the two maps in turn. -/
theorem prodOver_comp_elem {l m n : ℕ} (f : Fin l → MarkedPos ι m) (g : Fin m → MarkedPos ι n)
    (a : Fin l → A) (k : Fin n) :
    prodOver (MarkedPos.comp f g) a (.elem k) =
      prodOver g (fun j => prodOver f a (.elem j)) (.elem k) := by
  rw [prodOver_prodOver, prodOver, Finset.prod_filter]
  refine Finset.prod_congr rfl fun i _ => ?_
  rcases h : f i with _ | t | j <;> simp [MarkedPos.comp, MarkedPos.bind, MarkedPos.elem?, h]

/-- Members are multiplied along a composite as along the two maps in turn. -/
theorem prodOver_comp_marked {l m n : ℕ} (f : Fin l → MarkedPos ι m) (g : Fin m → MarkedPos ι n)
    (a : Fin l → A) (t : ι) :
    prodOver (MarkedPos.comp f g) a (.marked t) =
      prodOver g (fun j => prodOver f a (.elem j)) (.marked t) * prodOver f a (.marked t) := by
  rw [prodOver_prodOver, prodOver, prodOver, Finset.prod_filter, Finset.prod_filter,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rcases h : f i with _ | t | j <;> simp [MarkedPos.comp, MarkedPos.bind, MarkedPos.elem?, h]

/-- Along an identity nothing is multiplied. -/
theorem prodOver_id_elem {n : ℕ} (a : Fin n → A) (j : Fin n) :
    prodOver (ι := ι) MarkedPos.elem a (.elem j) = a j := by
  simp [prodOver, Finset.prod_filter]

/-- Along an identity nothing acts. -/
theorem prodOver_id_marked {n : ℕ} (a : Fin n → A) (t : ι) :
    prodOver MarkedPos.elem a (.marked t) = 1 := by
  simp [prodOver]

/-- Let a commutative monoid act on a set for each mark.  The families of members of the monoid and
of one member of each set are a functor on the sets with marked points: the members at the points
over one point are multiplied, and those at the points over a mark act. -/
def actionFamilies (M : ι → Type) [∀ t, MulAction A (M t)] : MarkedFin.{u} ι ⥤ Type where
  obj x := (Fin x.card → A) × ∀ t, M t
  map f := ↾fun z =>
    (fun j => prodOver f z.1 (.elem j), fun t => prodOver f z.1 (.marked t) • z.2 t)
  map_id x := by
    ext z
    · exact prodOver_id_elem z.1 _
    · exact (congrArg (· • _) (prodOver_id_marked z.1 _)).trans (one_smul _ _)
  map_comp f g := by
    ext z
    · exact prodOver_comp_elem f g z.1 _
    · exact (congrArg (· • _) (prodOver_comp_marked f g z.1 _)).trans (mul_smul _ _ _)

/-- The product over two points. -/
theorem prodOver_two {n : ℕ} (f : Fin 2 → MarkedPos ι n) (a : Fin 2 → A) (p : MarkedPos ι n) :
    prodOver f a p = (if f 0 = p then a 0 else 1) * if f 1 = p then a 1 else 1 := by
  rw [prodOver, Finset.prod_filter, Fin.prod_univ_two]

/-- The type that a map from the nerve of the sets with marked points to the nerve of the category
of types gives to the set with `n` points. -/
abbrev value (φ : NMarked.{1} ι ⟶ nerve Type) (n : ℕ) : Type :=
  (functorOfNerveMap φ).obj (of n)

/-- The map of these types that a map of sets with marked points gives. -/
noncomputable abbrev along (φ : NMarked.{1} ι ⟶ nerve Type) {m n : ℕ} (f : Fin m → MarkedPos ι n) :
    value φ m → value φ n :=
  (functorOfNerveMap φ).map (X := of m) (Y := of n) f

variable (A) in
/-- The map from the nerve for the marks `ι` to the nerve of the types that is given by the sets
with an action `M t`. -/
def actionMap (M : ι → Type) [∀ t, MulAction A (M t)] : NMarked.{1} ι ⟶ nerve Type :=
  nerveMap (actionFamilies (A := A) M)

/-- **Several modules.**  The nerve for the marks `ι` carries the families of `n` members of the
monoid and one member of each of the sets `M t`: a point sent to the mark `t` acts on `M t`. -/
theorem along_actionMap (M : ι → Type) [∀ t, MulAction A (M t)] {m n : ℕ}
    (f : Fin m → MarkedPos ι n) (a : Fin m → A) (x : ∀ t, M t) :
    along (actionMap A M) f (a, x) =
      (fun j => ∏ i with f i = .elem j, a i, fun t => (∏ i with f i = .marked t, a i) • x t) :=
  congrArg (fun g : ((Fin m → A) × ∀ t, M t) ⟶ ((Fin n → A) × ∀ t, M t) => g (a, x))
    (nerve.homEquiv_edgeMk_map_nerveMap (x := of.{1} (ι := ι) m) (y := of n) f (actionFamilies M))

/-- The map that forgets all points. -/
abbrev forgetAll (x : MarkedFin.{u} Unit) : x ⟶ of 0 :=
  fun _ => MarkedPos.base

/-- A functor on the sets with a marked point that lies over the families of members of a
commutative monoid, and has the pairs of a family and a member of its value at the empty set as
values, is given by a unique action on that value. -/
theorem existsUnique_mulAction_of_functor (F : MarkedFin.{u} Unit ⥤ Type)
    (r : ∀ x, F.obj x → Fin x.card → A)
    (hr : ∀ {x y} (f : x ⟶ y) (z : F.obj x) (j), r y (F.map f z) j = prodOver f (r x z) (.elem j))
    (hF : ∀ x, Function.Bijective fun z : F.obj x => (r x z, F.map (forgetAll x) z)) :
    ∃! _act : MulAction A (F.obj (of 0)), ∀ {x y} (f : x ⟶ y) (z : F.obj x),
      F.map (forgetAll y) (F.map f z) =
        prodOver f (r x z) (.marked ()) • F.map (forgetAll x) z := by
  have hid : ∀ (f : of 0 ⟶ of 0) (m : F.obj (of 0)), F.map f m = m := fun f m => by
    rw [show f = 𝟙 _ from funext fun i : Fin 0 => i.elim0, F.map_id]
    rfl
  have hcomp : ∀ {x y z : MarkedFin.{u} Unit} (f : x ⟶ y) (g : y ⟶ z) (w : F.obj x),
      F.map g (F.map f w) = F.map (f ≫ g) w := fun f g w => by
    rw [F.map_comp]
    rfl
  let act : of.{u} (ι := Unit) 1 ⟶ of 0 := fun _ => .marked ()
  have hact : ∀ c : Fin 1 → A, prodOver act c (.marked ()) = c 0 := fun c => by
    simp [prodOver, act]
  let e := Equiv.ofBijective _ (hF (of 1))
  -- along a map to the empty set, the members over the marked point act
  have key : ∀ {x : MarkedFin.{u} Unit} (f : x ⟶ of 0) (z : F.obj x),
      F.map f z = F.map act (e.symm (fun _ => prodOver f (r x z) (.marked ()),
        F.map (forgetAll x) z)) := fun {x} f z => by
    let σ : x ⟶ of 1 := fun i => if f i = .marked () then .elem (0 : Fin 1) else .base
    have hσ : e (F.map σ z) = (fun _ => prodOver f (r x z) (.marked ()),
        F.map (forgetAll x) z) := by
      refine Prod.ext (funext fun j => (hr σ z j).trans ?_) ((hcomp _ _ _).trans ?_)
      · refine Finset.prod_congr (Finset.filter_congr fun i _ => ?_) fun _ _ => rfl
        obtain rfl : j = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
        by_cases h : f i = .marked () <;> simp [σ, h]
      · have : σ ≫ forgetAll _ = forgetAll x := funext fun i => by
          rw [MarkedFin.comp_apply]
          by_cases h : f i = .marked () <;> simp [σ, h, MarkedPos.bind]
        rw [this]
    have hf : σ ≫ act = f := funext fun i => by
      rw [MarkedFin.comp_apply]
      rcases h : f i with _ | t | j
      · simp [σ, h, MarkedPos.bind]
      · simp [σ, act, h, MarkedPos.bind]
      · exact (j : Fin 0).elim0
    rw [← hσ, Equiv.symm_apply_apply, hcomp, hf]
  let s (a : A) (m : F.obj (of 0)) : F.obj (of 0) := F.map act (e.symm (fun _ => a, m))
  have hone : ∀ m, s 1 m = m := fun m => by
    have := key (𝟙 _) m
    rw [hid, hid, show prodOver (𝟙 (of 0)) _ _ = (1 : A) from prodOver_id_marked _ _] at this
    exact this.symm
  have hmul : ∀ a b m, s (a * b) m = s a (s b m) := fun a b m => by
    obtain ⟨z, hz⟩ := (hF (of 2)).2 (![a, b], m)
    have hz₁ : r (of 2) z = ![a, b] := congrArg Prod.fst hz
    have hz₂ : F.map (forgetAll (of 2)) z = m := congrArg Prod.snd hz
    let ν : of.{u} (ι := Unit) 2 ⟶ of 1 := ![.elem (0 : Fin 1), .marked ()]
    have h₁ := key (ν ≫ act) z
    have h₂ := key act (F.map ν z)
    have h₃ := key (ν ≫ forgetAll _) z
    rw [hcomp, hcomp, h₃, h₁, hz₁, hz₂] at h₂
    have e₁ : prodOver (ν ≫ act) ![a, b] (.marked ()) = a * b :=
      (prodOver_two _ _ _).trans (congrArg₂ (· * ·) (if_pos rfl) (if_pos rfl))
    have e₂ : prodOver act (r _ (F.map ν z)) (.marked ()) = a := by
      rw [hact, hr, hz₁]
      exact (prodOver_two _ _ _).trans (by simp [ν])
    have e₃ : prodOver (ν ≫ forgetAll _) ![a, b] (.marked ()) = b :=
      (prodOver_two _ _ _).trans ((congrArg₂ (· * ·)
        (if_neg fun h : MarkedPos.base = MarkedPos.marked () => nomatch h)
        (if_pos rfl)).trans (one_mul b))
    rw [e₁, e₂, e₃] at h₂
    exact h₂
  refine ⟨{ smul := s
            one_smul := hone
            mul_smul := hmul }, fun {x y} f z => ?_, fun act' h => ?_⟩
  · rw [hcomp]
    refine (key _ z).trans ?_
    have : prodOver (f ≫ forgetAll y) (r x z) (.marked ()) = prodOver f (r x z) (.marked ()) := by
      refine Finset.prod_congr (Finset.filter_congr fun i _ => ?_) fun _ _ => rfl
      rw [MarkedFin.comp_apply]
      rcases f i with _ | t | j <;> simp [MarkedPos.bind]
    rw [this]
    rfl
  · refine MulAction.ext (funext fun a => funext fun m => ?_)
    have hz := e.apply_symm_apply (fun _ => a, m)
    have := h act (e.symm (fun _ => a, m))
    rw [hid, hact, show r _ _ = _ from congrArg Prod.fst hz,
      show F.map (forgetAll _) _ = _ from congrArg Prod.snd hz] at this
    exact this.symm

/-- **Modules over a commutative monoid.**  Let `φ` be a map from the nerve for one marked point to
the nerve of the category of types.  Suppose that its values lie over the families of members of a
commutative monoid, which are multiplied over one point, and that its value at `n` points is the
set of pairs of such a family and a member of the value at the empty set.  Then the monoid acts on
that value, in a unique way, so that the members at the points sent to the marked point act. -/
theorem existsUnique_mulAction (φ : NMarked.{1} Unit ⟶ nerve Type)
    (r : ∀ n, value φ n → Fin n → A)
    (hr : ∀ m n (f : Fin m → MarkedPos Unit n) (z : value φ m) (j : Fin n),
      r n (along φ f z) j = ∏ i with f i = .elem j, r m z i)
    (hφ : ∀ n, Function.Bijective fun z : value φ n =>
      (r n z, along φ (n := 0) (fun _ => .base) z)) :
    ∃! _act : MulAction A (value φ 0), ∀ m n (f : Fin m → MarkedPos Unit n) (z : value φ m),
      along φ (n := 0) (fun _ => .base) (along φ f z) =
        (∏ i with f i = .marked (), r m z i) • along φ (n := 0) (fun _ => .base) z := by
  obtain ⟨act, h, hu⟩ := existsUnique_mulAction_of_functor (functorOfNerveMap φ)
    (fun x => r x.card) (fun f z j => hr _ _ f z j) fun x => hφ x.card
  exact ⟨act, fun _ _ f z => h f z, fun act' h' => hu act' fun f z => h' _ _ f z⟩

section Multilinear

variable [Fintype ι] {M : ι → Type} [∀ t, MulAction A (M t)] {P : Type} [MulAction A P]

/-- A map that is compatible with the action in each variable is so in all variables at once. -/
theorem map_smul_of_multilinear {β : (∀ t, M t) → P}
    (h : ∀ t (a : A) (m : ∀ t, M t), β (Function.update m t (a • m t)) = a • β m)
    (c : ι → A) (m : ∀ t, M t) : β (fun t => c t • m t) = (∏ t, c t) • β m := by
  have key : ∀ s : Finset ι, β (fun t => if t ∈ s then c t • m t else m t) =
      (∏ t ∈ s, c t) • β m := fun s => by
    induction s using Finset.induction_on with
    | empty => simp
    | insert t s ht ih =>
      rw [Finset.prod_insert ht, mul_smul, ← ih, ← h t]
      congr 1
      funext t'
      by_cases h' : t' = t
      · subst h'
        simp [ht]
      · simp [h']
  simpa using key Finset.univ

/-- With the marks identified, the members at the points over any of them act. -/
theorem prodOver_relabel_marked {m n : ℕ} (f : Fin m → MarkedPos ι n) (a : Fin m → A) :
    prodOver (fun i => (f i).relabel fun _ => some ()) a (.marked ()) =
      ∏ t, prodOver f a (.marked t) := by
  simp only [prodOver, Finset.prod_filter]
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun i _ => ?_
  rcases f i with _ | t | j <;> simp [MarkedPos.relabel]

omit [Fintype ι] in
/-- Identifying the marks does not change the products at the other points. -/
theorem prodOver_relabel_elem {m n : ℕ} (f : Fin m → MarkedPos ι n) (a : Fin m → A) (j : Fin n) :
    prodOver (fun i => (f i).relabel fun _ => some ()) a (.elem j) = prodOver f a (.elem j) := by
  refine Finset.prod_congr (Finset.filter_congr fun i _ => ?_) fun _ _ => rfl
  rcases h : f i with _ | t | j <;> simp [MarkedPos.relabel, h]

variable (A ι P) in
/-- A set with an action, as a map from the nerve for the marks `ι` to the nerve of the types: the
marks are identified, so that the members at the points over any of them act. -/
def identifiedMap : NMarked.{1} ι ⟶ nerve Type :=
  NMarked.relabel (fun _ : ι => some ()) ≫ actionMap A fun _ : Unit => P

variable (A) in
/-- The families `(a₁, …, aₙ, β x)` of the families `(a₁, …, aₙ, x)`. -/
def mapFamilies (β : (∀ t, M t) → P) (n : ℕ) :
    value (actionMap A M) n → value (identifiedMap A ι P) n :=
  fun z : (Fin n → A) × ∀ t, M t => ((z.1, fun _ => β z.2) : (Fin n → A) × (Unit → P))

/-- The members at the points over any mark act. -/
theorem along_identifiedMap {m n : ℕ} (f : Fin m → MarkedPos ι n) (a : Fin m → A) (x : P) :
    along (identifiedMap A ι P) f ((a, fun _ => x) : (Fin m → A) × (Unit → P)) =
      ((fun j => prodOver f a (.elem j), fun _ => (∏ t, prodOver f a (.marked t)) • x) :
        (Fin n → A) × (Unit → P)) :=
  (congrArg (fun g : ((Fin m → A) × (Unit → P)) ⟶ ((Fin n → A) × (Unit → P)) => g (a, fun _ => x))
    (nerve.homEquiv_edgeMk_map_nerveMap (x := of.{1} (ι := ι) m) (y := of n) f
      (relabel (fun _ => some ()) ⋙ actionFamilies fun _ : Unit => P))).trans
    (Prod.ext (funext fun j => prodOver_relabel_elem f a j)
      (funext fun _ => congrArg (· • x) (prodOver_relabel_marked f a)))

/-- **Several marked points: multilinear maps.**  A map from a product of sets with an action, one
for each mark, to a set with an action respects the action in each variable exactly when, on
families, it commutes with all maps of sets with marked points. -/
theorem commute_iff_multilinear (β : (∀ t, M t) → P) :
    (∀ m n (f : Fin m → MarkedPos ι n) (z : value (actionMap A M) m),
      along (identifiedMap A ι P) f (mapFamilies A β m z) =
        mapFamilies A β n (along (actionMap A M) f z)) ↔
      ∀ t (a : A) (x : ∀ t, M t), β (Function.update x t (a • x t)) = a • β x := by
  have h₁ : ∀ {m n} (f : Fin m → MarkedPos ι n) (a : Fin m → A) (x : ∀ t, M t),
      along (identifiedMap A ι P) f (mapFamilies A β m (a, x)) = _ :=
    fun f a x => along_identifiedMap f a (β x)
  have h₂ : ∀ {m n} (f : Fin m → MarkedPos ι n) (a : Fin m → A) (x : ∀ t, M t),
      mapFamilies A β n (along (actionMap A M) f (a, x)) = _ :=
    fun f a x => congrArg (mapFamilies A β _) (along_actionMap M f a x)
  constructor
  · intro h t a x
    let f : Fin 1 → MarkedPos ι 0 := fun _ => .marked t
    have e : ∀ t', prodOver f (fun _ => a) (.marked t') = if t = t' then a else 1 := fun t' => by
      by_cases h : t = t' <;> simp [prodOver, f, h]
    have h' := congrFun (congrArg Prod.snd ((h₁ f (fun _ => a) x).symm.trans
      ((h 1 0 f ((fun _ => a, x) : (Fin 1 → A) × ∀ t, M t)).trans (h₂ f (fun _ => a) x)))) ()
    have e₁ : ∏ t', prodOver f (fun _ => a) (.marked t') = a := by simp [e]
    have e₂ : (fun t' => prodOver f (fun _ => a) (.marked t') • x t') =
        Function.update x t (a • x t) := funext fun t' => by
      rw [e]
      by_cases h : t' = t
      · subst h
        simp
      · simp [h, Ne.symm h]
    exact (congrArg β e₂).symm.trans (h'.symm.trans (congrArg (· • β x) e₁))
  · rintro h m n f ⟨a, x⟩
    refine (h₁ f a x).trans (Eq.trans ?_ (h₂ f a x).symm)
    exact Prod.ext rfl (funext fun _ => (map_smul_of_multilinear h _ x).symm)

end Multilinear

end MarkedFinSetSanity

end InfinityCat
