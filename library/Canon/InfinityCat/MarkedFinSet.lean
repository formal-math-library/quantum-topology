import Canon.InfinityCat.DeltaCut
import Canon.InfinityCat.NerveHomotopy
import Canon.InfinityCat.LeftModuleObject

/-!
# Finite sets with a base point and marked points

For a type `ι`, the objects of `MarkedFin ι` are finite sets to which a base point and one point
for each element of `ι` have been added, and the morphisms fix all added points.  For `ι` a
singleton these are the semi-inert pointed maps out of `{*, 1}` that do not hit the base point,
the indexing category of a module over a commutative algebra: the marked point stands for the
module, the others for copies of the algebra.  A point sent to the marked one acts on the
module, a point sent to the base point is forgotten.  With two marked points the category
indexes bilinear maps.

## Main definitions

* `InfinityCat.MarkedFin ι`: the category.
* `InfinityCat.MarkedFin.collapse`: forgetting the marked points, to pointed finite sets.
* `InfinityCat.MarkedFin.withMarked`: keeping the marked point as an ordinary one.
* `InfinityCat.MarkedFin.sumInto`: the disjoint union, one marked point glued to a chosen one.
* `InfinityCat.MarkedFin.cut`: an interval `[n]` as the set of its `n` steps, those after a
  subinterval being sent to the marked point and those before it to the base point.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

/-- A point of the finite set `{1, …, n}` with a base point and marked points indexed by `ι`
added: nothing stands for the base point. -/
abbrev MarkedPos (ι : Type) (n : ℕ) : Type :=
  Option (ι ⊕ Fin n)

namespace MarkedPos

/-- The base point. -/
@[match_pattern] abbrev base {ι : Type} {n : ℕ} : MarkedPos ι n :=
  none

/-- The marked point of index `a`. -/
@[match_pattern] abbrev marked {ι : Type} {n : ℕ} (a : ι) : MarkedPos ι n :=
  some (Sum.inl a)

/-- An ordinary point. -/
@[match_pattern] abbrev elem {ι : Type} {n : ℕ} (i : Fin n) : MarkedPos ι n :=
  some (Sum.inr i)

variable {ι κ : Type} {m n : ℕ}

/-- Apply to a point a map defined on the ordinary points, the added points being fixed. -/
def bind (x : MarkedPos ι m) (f : Fin m → MarkedPos ι n) : MarkedPos ι n :=
  Option.bind x (Sum.elim (fun a => marked a) f)

/-- The ordinary point, if the point is one. -/
def elem? (x : MarkedPos ι n) : Option (Fin n) :=
  Option.bind x Sum.getRight?

/-- Change the index of a marked point, a value `none` sending it to the base point. -/
def relabel (φ : ι → Option κ) (x : MarkedPos ι n) : MarkedPos κ n :=
  Option.bind x (Sum.elim (fun a => (φ a).map Sum.inl) fun i => elem i)

/-- With one marked point, make it a further, last ordinary point. -/
def keep (x : MarkedPos Unit n) : Option (Fin (n + 1)) :=
  Option.map (Sum.elim (fun _ => Fin.last n) Fin.castSucc) x

/-- Apply a map to the ordinary points. -/
def mapElem {l : ℕ} (g : Fin m → Fin l) (x : MarkedPos ι m) : MarkedPos ι l :=
  Option.map (Sum.map id g) x

/-- The composite of maps of ordinary points that keep the added points. -/
def comp {k : ℕ} (f : Fin k → MarkedPos ι m) (g : Fin m → MarkedPos ι n) :
    Fin k → MarkedPos ι n :=
  fun i => (f i).bind g

/-- The pointed map that forgets the last point. -/
def forgetKept (n : ℕ) : Fin (n + 1) → Option (Fin n) :=
  Fin.lastCases none some

/-- The pointed map that keeps the first of two blocks of points. -/
def fstPart (m n : ℕ) : Fin (m + n) → Option (Fin m) :=
  Fin.addCases (fun i => some i) fun _ => none

/-- The pointed map that keeps the second of two blocks of points. -/
def sndPart (m n : ℕ) : Fin (m + n) → Option (Fin n) :=
  Fin.addCases (fun _ => none) fun k => some k

/-- The pointed map obtained by keeping the marked point as a last point. -/
def keepMap (f : Fin m → MarkedPos Unit n) :
    Fin (m + 1) → Option (Fin (n + 1)) :=
  Fin.lastCases (some (Fin.last n)) fun i => (f i).keep

/-- Keeping a marked point respects composition. -/
theorem keepMap_comp {k : ℕ} (f : Fin k → MarkedPos Unit m)
    (g : Fin m → MarkedPos Unit n) (i : Fin (k + 1)) :
    keepMap (comp f g) i = (keepMap f i).bind (keepMap g) := by
  induction i using Fin.lastCases with
  | last => simp [keepMap]
  | cast j =>
    rcases h : f j with _ | b | l
    · simp [keepMap, comp, h, bind, keep]
    · simp [keepMap, comp, h, bind, keep]
    · simp [keepMap, comp, h, bind, keep]

/-- With one marked point, forgetting the kept point commutes with the maps. -/
theorem keepMap_bind_forget (f : Fin m → MarkedPos Unit n) (i : Fin (m + 1)) :
    (keepMap f i).bind (forgetKept n) = (forgetKept m i).bind fun j => (f j).elem? := by
  induction i using Fin.lastCases with
  | last => simp [keepMap, forgetKept]
  | cast j => rcases h : f j with _ | b | l <;> simp [keepMap, forgetKept, h, keep, elem?]

variable {a b c d : ℕ}

/-- The disjoint union of a map and a map with one marked point, glued to the marked point of
index `x`. -/
def sumMap (x : ι) (f : Fin a → MarkedPos ι c) (g : Fin b → MarkedPos Unit d) :
    Fin (a + b) → MarkedPos ι (c + d) :=
  Fin.addCases (fun i => (f i).mapElem (Fin.castAdd d))
    fun k => ((g k).relabel fun _ => some x).mapElem (Fin.natAdd c)

/-- Disjoint unions respect composition. -/
theorem sumMap_comp (x : ι) {e l : ℕ} (f : Fin a → MarkedPos ι c)
    (g : Fin b → MarkedPos Unit d)
    (f' : Fin c → MarkedPos ι e) (g' : Fin d → MarkedPos Unit l) (i : Fin (a + b)) :
    sumMap x (comp f f') (comp g g') i = (sumMap x f g i).bind (sumMap x f' g') := by
  induction i using Fin.addCases with
  | left i => rcases h : f i with _ | y | j <;> simp [sumMap, comp, h, bind, mapElem]
  | right k => rcases h : g k with _ | y | j <;> simp [sumMap, comp, h, bind, mapElem, relabel]

/-- Forgetting the second part of a disjoint union commutes with the maps. -/
theorem sumMap_bind_dropSecond (x : ι) (f : Fin a → MarkedPos ι c)
    (g : Fin b → MarkedPos Unit d)
    (i : Fin (a + b)) :
    (sumMap x f g i).elem?.bind (fstPart c d) = (fstPart a b i).bind fun j => (f j).elem? := by
  induction i using Fin.addCases with
  | left i => rcases h : f i with _ | y | j <;> simp [sumMap, fstPart, h, elem?, mapElem]
  | right k => rcases h : g k with _ | y | j <;> simp [sumMap, fstPart, h, elem?, mapElem, relabel]

/-- Forgetting the first part of a disjoint union commutes with the maps. -/
theorem sumMap_bind_dropFirst (x : ι) (f : Fin a → MarkedPos ι c)
    (g : Fin b → MarkedPos Unit d)
    (i : Fin (a + b)) :
    (sumMap x f g i).elem?.bind (sndPart c d) = (sndPart a b i).bind fun j => (g j).elem? := by
  induction i using Fin.addCases with
  | left i => rcases h : f i with _ | y | j <;> simp [sumMap, sndPart, h, elem?, mapElem]
  | right k => rcases h : g k with _ | y | j <;> simp [sumMap, sndPart, h, elem?, mapElem, relabel]

end MarkedPos

/-- The objects of the category of finite sets with a base point and marked points indexed by
`ι`: the number of ordinary points, lifted to the universe `u`. -/
def MarkedFin (_ι : Type) : Type u := ULift.{u} ℕ

namespace MarkedFin

variable {ι κ : Type}

/-- The object with `n` ordinary points. -/
abbrev of (n : ℕ) : MarkedFin.{u} ι := ULift.up n

/-- The number of ordinary points. -/
abbrev card (x : MarkedFin.{u} ι) : ℕ := ULift.down x

/-- The category structure: a morphism is a map of the sets with the added points that fixes
each added point, stored by its values at the ordinary points. -/
instance category : Category.{0} (MarkedFin.{u} ι) where
  Hom x y := Fin x.card → MarkedPos ι y.card
  id _ := MarkedPos.elem
  comp f g := fun i => (f i).bind g
  id_comp f := by funext i; rfl
  comp_id f := by
    funext i
    rcases h : f i with _ | a | j <;> simp [MarkedPos.bind]
  assoc f g h := by
    funext i
    change ((f i).bind g).bind h = (f i).bind fun j => (g j).bind h
    rcases f i with _ | a | j <;> rfl

/-- A composite is computed pointwise. -/
theorem comp_apply {x y z : MarkedFin.{u} ι} (f : x ⟶ y) (g : y ⟶ z) (i : Fin x.card) :
    (f ≫ g) i = (f i).bind g :=
  rfl

/-- Forget the marked points: they become the base point. -/
def collapse : MarkedFin.{u} ι ⥤ FinPtd.{u} where
  obj x := FinPtd.of x.card
  map f := fun i => (f i).elem?
  map_id x := by funext i; rfl
  map_comp {x y z} f g := by
    funext i
    change ((f i).bind g).elem? = (f i).elem?.bind fun j => (g j).elem?
    rcases f i with _ | a | j <;> rfl

/-- Rename the marked points along `φ : ι → Option κ`; the points of value `none` become the
base point. -/
def relabel (φ : ι → Option κ) : MarkedFin.{u} ι ⥤ MarkedFin.{u} κ where
  obj x := of x.card
  map f := fun i => (f i).relabel φ
  map_id x := by funext i; rfl
  map_comp {x y z} f g := by
    funext i
    change ((f i).bind g).relabel φ = ((f i).relabel φ).bind fun j => (g j).relabel φ
    rcases f i with _ | a | j
    · rfl
    · change (φ a).map Sum.inl =
        MarkedPos.bind ((φ a).map Sum.inl) (fun j => (g j).relabel φ)
      cases φ a <;> rfl
    · rfl

/-- With one marked point, keep it as a further, last ordinary point. -/
def withMarked : MarkedFin.{u} Unit ⥤ FinPtd.{u} where
  obj x := FinPtd.of (x.card + 1)
  map f := MarkedPos.keepMap f
  map_id _ := funext (Fin.lastCases Fin.lastCases_last fun j => Fin.lastCases_castSucc j)
  map_comp f g := funext fun i => MarkedPos.keepMap_comp f g i

/-- The map that forgets the point kept from the marked one, natural in the set. -/
def forgetMarked : withMarked.{u} ⟶ collapse where
  app x := MarkedPos.forgetKept x.card
  naturality _ _ f := funext fun i => MarkedPos.keepMap_bind_forget f i

/-- The disjoint union of a set with marked points indexed by `ι` and a set with one marked
point, the latter glued to the marked point of index `a`. -/
def sumInto (a : ι) : MarkedFin.{u} ι × MarkedFin.{u} Unit ⥤ MarkedFin.{u} ι where
  obj x := of (x.1.card + x.2.card)
  map {_ _} f := MarkedPos.sumMap a f.1 f.2
  map_id _ := funext (Fin.addCases (fun i => Fin.addCases_left i) fun k => Fin.addCases_right k)
  map_comp f g := funext fun i => MarkedPos.sumMap_comp a f.1 f.2 g.1 g.2 i

/-- Keep only the first of the two parts of a disjoint union, natural in both. -/
def dropSecond (a : ι) :
    sumInto.{u} a ⋙ collapse ⟶ CategoryTheory.Prod.fst _ _ ⋙ collapse where
  app x := MarkedPos.fstPart x.1.card x.2.card
  naturality _ _ f := funext fun i => MarkedPos.sumMap_bind_dropSecond a f.1 f.2 i

/-- Keep only the second of the two parts of a disjoint union, natural in both. -/
def dropFirst (a : ι) :
    sumInto.{u} a ⋙ collapse ⟶ CategoryTheory.Prod.snd _ _ ⋙ collapse where
  app x := MarkedPos.sndPart x.1.card x.2.card
  naturality _ _ f := funext fun i => MarkedPos.sumMap_bind_dropFirst a f.1 f.2 i

/-- A step not covered by a map of intervals goes to the marked point if it comes after the
whole image and to the base point if it comes before; a covered step goes to the step covering
it. -/
def cutPos {X Y : DeltaN.{u} 1} (f : Y ⟶ X) (c : DeltaN.Cell X.shape) :
    MarkedPos Unit (DeltaN.numCells Y.shape) :=
  match DeltaN.cutCell f c with
  | some d => .elem (DeltaN.cellEquiv Y.shape d)
  | none => if (f 0).toOrderHom (Fin.last _) ≤ (c 0).castSucc then .marked () else .base

/-- The least and the greatest value of a map of intervals bound its covered steps. -/
theorem lt_of_cutCell_eq_some {X Y : DeltaN.{u} 1} (f : Y ⟶ X) {c : DeltaN.Cell X.shape}
    {d : DeltaN.Cell Y.shape} (h : DeltaN.cutCell f c = some d) :
    (f 0).toOrderHom (d 0).castSucc ≤ (c 0).castSucc ∧
      (c 0).succ ≤ (f 0).toOrderHom (d 0).succ := by
  rw [DeltaN.cutCell] at h
  split at h
  next hne =>
    have hd : d 0 = (HigherCat.cutIndex (f 0).toOrderHom (c 0).succ).pred (hne 0) :=
      (congrFun (Option.some.inj h).symm 0)
    rw [hd, Fin.succ_pred]
    set s := HigherCat.cutIndex (f 0).toOrderHom (c 0).succ with hs
    have hs' : (s : ℕ) =
        (Finset.univ.filter fun i => (f 0).toOrderHom i < (c 0).succ).card := by
      have hle : (Finset.univ.filter fun i => (f 0).toOrderHom i < (c 0).succ).card ≤
          (Y.shape 0).len + 1 := by
        simpa using Finset.card_filter_le (Finset.univ : Finset (Fin ((Y.shape 0).len + 1)))
          fun i => (f 0).toOrderHom i < (c 0).succ
      have hne0 : (s : ℕ) ≠ 0 := fun h0 => hne 0 (Fin.ext h0)
      rw [hs, HigherCat.cutIndex] at hne0 ⊢
      rcases hle.lt_or_eq with hlt | heq
      · exact Nat.mod_eq_of_lt hlt
      · exact absurd (by simp [heq]) hne0
    constructor
    · rw [Fin.le_castSucc_iff]
      refine (HigherCat.lt_iff_val_lt_card _ _ _).2 ?_
      rw [← hs']
      simp only [Fin.val_castSucc, Fin.val_pred]
      exact Nat.sub_lt (Nat.pos_of_ne_zero fun h0 => hne 0 (Fin.ext h0)) one_pos
    · exact not_lt.1 fun hlt =>
        (lt_irrefl (s : ℕ)) (hs' ▸ (HigherCat.lt_iff_val_lt_card _ _ _).1 hlt)
  next => simp at h

/-- A step that is covered by no step of the source lies before or after the whole image. -/
theorem le_of_cutCell_eq_none {X Y : DeltaN.{u} 1} (f : Y ⟶ X) {c : DeltaN.Cell X.shape}
    (h : DeltaN.cutCell f c = none) :
    (c 0).succ ≤ (f 0).toOrderHom 0 ∨ (f 0).toOrderHom (Fin.last _) ≤ (c 0).castSucc := by
  by_contra hn
  rw [not_or, not_le, not_le] at hn
  rw [DeltaN.cutCell, dif_pos] at h
  · simp at h
  intro k h0
  obtain rfl : k = 0 := Subsingleton.elim _ _
  have hpos : 0 < (Finset.univ.filter fun i => (f 0).toOrderHom i < (c 0).succ).card :=
    Finset.card_pos.2 ⟨0, by simp [hn.1]⟩
  have hlt : (Finset.univ.filter fun i => (f 0).toOrderHom i < (c 0).succ).card <
      (Y.shape 0).len + 1 := by
    by_contra hge
    exact absurd ((HigherCat.lt_iff_val_lt_card (f 0).toOrderHom (c 0).succ (Fin.last _)).2
      (by simp only [DeltaN.shape, Fin.val_last] at hge ⊢; omega))
      (not_lt.2 (Fin.castSucc_lt_iff_succ_le.1 hn.2))
  have := congrArg Fin.val h0
  rw [HigherCat.cutIndex] at this
  simp only [Fin.val_ofNat, Nat.mod_eq_of_lt hlt, Fin.val_zero] at this
  exact hpos.ne' this

/-- A step of `[n]` is sent by a composite as by the two maps in turn. -/
theorem cutPos_comp {X Y Z : DeltaN.{u} 1} (g : Y ⟶ X) (f : Z ⟶ Y) (c : DeltaN.Cell X.shape) :
    cutPos (f ≫ g) c =
      (cutPos g c).bind fun j => cutPos f ((DeltaN.cellEquiv Y.shape).symm j) := by
  have hlast : ((f ≫ g) 0).toOrderHom (Fin.last _) =
      (g 0).toOrderHom ((f 0).toOrderHom (Fin.last _)) := rfl
  rw [cutPos, DeltaN.cutCell_comp, cutPos, hlast]
  cases hg : DeltaN.cutCell g c with
  | none =>
    simp only [Option.bind_none]
    have hle := le_of_cutCell_eq_none g hg
    have hmono := (g 0).toOrderHom.monotone (Fin.le_last ((f 0).toOrderHom (Fin.last _)))
    have hzero := (g 0).toOrderHom.monotone (Fin.zero_le ((f 0).toOrderHom (Fin.last _)))
    by_cases h : (g 0).toOrderHom (Fin.last _) ≤ (c 0).castSucc
    · simp only [h, if_true, MarkedPos.bind, Option.bind_some, Sum.elim_inl, hmono.trans h]
    · have h' : ¬ (g 0).toOrderHom ((f 0).toOrderHom (Fin.last _)) ≤ (c 0).castSucc := fun h' =>
        absurd ((hle.resolve_right h).trans (hzero.trans h'))
          (not_le.2 Fin.castSucc_lt_succ)
      simp only [h, h', if_false, MarkedPos.bind, Option.bind_none]
  | some d =>
    simp only [Option.bind_some, MarkedPos.bind, Sum.elim_inr, Equiv.symm_apply_apply, cutPos]
    cases DeltaN.cutCell f d with
    | some e => rfl
    | none =>
      obtain ⟨h₁, h₂⟩ := lt_of_cutCell_eq_some g hg
      have : (g 0).toOrderHom ((f 0).toOrderHom (Fin.last _)) ≤ (c 0).castSucc ↔
          (f 0).toOrderHom (Fin.last _) ≤ (d 0).castSucc := by
        refine ⟨fun h => ?_, fun h => ((g 0).toOrderHom.monotone h).trans h₁⟩
        by_contra hn
        exact absurd ((h₂.trans ((g 0).toOrderHom.monotone
          (Fin.castSucc_lt_iff_succ_le.1 (not_le.1 hn)))).trans h)
          (not_le.2 Fin.castSucc_lt_succ)
      simp only [this]

/-- The functor from the opposite of the simplex category that sends `[n]` to the set of its
steps with a base point and a marked point: along a map of intervals a step goes to the step
covering it, to the marked point if it lies after the image, and to the base point if it lies
before.

See more: lurie-ha p.515 ; lurie-ha p.594 ; ben-zvi-francis-nadler-integral-transforms p.12
Convention: the functor `Φ(-, 0)` of p.594, that is Cut of p.515 followed by forgetting the linear orders on the preimages, the base being commutative; the module is placed at the last vertex, the marked point. -/
def cut : (DeltaN.{u} 1)ᵒᵖ ⥤ MarkedFin.{u} Unit where
  obj X := of (DeltaN.numCells X.unop.shape)
  map {X Y} f := fun i => cutPos f.unop ((DeltaN.cellEquiv X.unop.shape).symm i)
  map_id X := by
    funext i
    change cutPos (𝟙 X.unop) _ = MarkedPos.elem i
    rw [cutPos, DeltaN.cutCell_id]
    exact congrArg MarkedPos.elem ((DeltaN.cellEquiv X.unop.shape).apply_symm_apply i)
  map_comp {X Y Z} f g := by
    funext i
    exact cutPos_comp f.unop g.unop _

/-- Forgetting the marked point after `cut` gives the cut functor to pointed finite sets. -/
theorem cut_collapse : cut.{u} ⋙ collapse = DeltaN.cut 1 := by
  refine CategoryTheory.Functor.ext (fun X => rfl) fun X Y f => ?_
  erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  funext i
  change (cutPos f.unop ((DeltaN.cellEquiv X.unop.shape).symm i)).elem? =
    (DeltaN.cutCell f.unop ((DeltaN.cellEquiv X.unop.shape).symm i)).map _
  rw [cutPos]
  cases DeltaN.cutCell f.unop ((DeltaN.cellEquiv X.unop.shape).symm i) with
  | none => dsimp only; split <;> rfl
  | some d => rfl

end MarkedFin

/-- The nerve of the category of finite sets with a base point and marked points indexed by
`ι`, the maps fixing these points.  It indexes a commutative algebra with a module for each mark:
the ordinary points stand for copies of the algebra, and a point sent to a marked one acts on the
module there.  For one marked point it is the nerve of the semi-inert pointed maps out of `{*, 1}`
that do not send `1` to the base point.  The operad `LM^⊗` of left modules over associative
algebras also records linear orders on the preimages, which are left out here.

See more: lurie-ha p.594 ; lurie-ha p.593 ; ben-zvi-francis-nadler-integral-transforms p.12
Convention: a map `{*, 1} → {*, 1, …, n + 1}` that does not hit the base point is recorded by its target with the image of `1` marked, so ordinary points are the other `n`; the skeleton on natural numbers is used; null maps are left out, forming `NFin`, joined by `collapse`; any marks, one per module. -/
def NMarked (ι : Type) : SSet.{u} := nerve (MarkedFin.{u} ι)

namespace NMarked

variable {ι κ : Type}

/-- The vertex of the set with `n` ordinary points. -/
def pt (n : ℕ) : (NMarked.{u} ι) _⦋0⦌ := nerveEquiv.symm (MarkedFin.of n)

/-- The map that forgets the marked points. -/
def collapse : NMarked.{u} ι ⟶ NFin.{u} := nerveMap MarkedFin.collapse

/-- The map induced by a renaming of the marked points. -/
def relabel (φ : ι → Option κ) : NMarked.{u} ι ⟶ NMarked.{u} κ :=
  nerveMap (MarkedFin.relabel φ)

/-- The map given by the cut functor. -/
def cut : NDelta.{u} 1 ⟶ NMarked.{u} Unit := nerveMap MarkedFin.cut

/-- Forgetting the marked point after `cut` is the cut map to pointed finite sets. -/
theorem cut_collapse : cut.{u} ≫ collapse = NDelta.cut 1 := by
  change nerveMap (MarkedFin.cut.{u} ⋙ MarkedFin.collapse) = nerveMap (DeltaN.cut 1)
  rw [MarkedFin.cut_collapse]

/-- A set goes to the edge from it with the marked point kept as an ordinary one to it with the
marked point forgotten. -/
noncomputable def forgetMarkedArrow :
    NMarked.{u} Unit ⟶ (ihom (Δ[1] : SSet.{u})).obj NFin.{u} :=
  MonoidalClosed.curry
    (lift (snd _ _) (fst _ _) ≫ nerveHomotopy MarkedFin.forgetMarked)

end NMarked

end InfinityCat
