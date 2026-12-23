/-
The realisations of a spatial refinement in the two parts of the library are homeomorphic.
-/
import Canon.Bridge.Proofs.LinkHomology.Refinement
import Canon.Burnside.Realization
import Canon.Lemmas.BoxMap.Continuity
import Canon.Lemmas.BoxMap.Induced
import Canon.Lemmas.Burnside.CubePlusOrder
import Canon.Lemmas.HomotopyCoherent.HocolimReduce
import Canon.Lemmas.HomotopyCoherent.HocolimSeparation
import Canon.Other.Proofs.LinkHomology.Spectrum.Realization

/-!
# The realisation of a spatial refinement in the two parts of the library

The homotopy colimit over `2^n_+` is glued from all sequences of composable morphisms, that of
the cube refinement from chains of non-identity morphisms only. The map that sends the cell of a
chain to the cell of the sequence through it is a based homeomorphism: every point has a reduced
representative, and reduced representatives are unique.

## Main results

* `Burnside.SpatialRefinement.exists_homeomorph_toCubeRefinement`: the based homeomorphism.
-/

open CategoryTheory

open scoped unitInterval

namespace BoxMap.Wedge

variable {X : Type} {k : ℕ}

/-- The identity of the cells of the two wedges of spheres. -/
def ofSphereWedge : Canon.LinkHomology.SphereWedge k X → Wedge X k :=
  Quot.lift (Quot.mk _) (by
    rintro a b ⟨z, rfl, rfl, hz⟩
    exact Quot.sound ⟨hz, trivial⟩)

/-- The wedge of spheres of the two parts of the library is one space. -/
noncomputable def sphereWedgeHomeomorph : Canon.LinkHomology.SphereWedge k X ≃ₜ Wedge X k where
  toFun := ofSphereWedge
  invFun := Quot.lift (Quot.mk _) (by
    have key : ∀ c, Collapsed c →
        (Quot.mk _ c : Canon.LinkHomology.SphereWedge k X) = Quot.mk _ (Sum.inr PUnit.unit) := by
      rintro (z | ⟨⟩) hc
      · exact Quot.sound ⟨z, rfl, rfl, hc⟩
      · rfl
    exact fun a b h => (key a h.1).trans (key b h.2).symm)
  left_inv z := by induction z using Quot.ind with | mk z => rfl
  right_inv z := by induction z using Quot.ind with | mk z => rfl
  continuous_toFun := continuous_quot_lift _ continuous_quot_mk
  continuous_invFun := continuous_quot_lift _ continuous_quot_mk

end BoxMap.Wedge

namespace Burnside

/-- The boxes of a collection give one box map. -/
theorem ofSphereWedge_boxMap {A X Y : Type} [Finite A] {k : ℕ} {s : A → X} (t : A → Y)
    (e : BoxMap.Config k s) (z : Canon.LinkHomology.SphereWedge k X) :
    BoxMap.Wedge.ofSphereWedge (Canon.LinkHomology.SphereWedge.boxMap t (boxSpaceOfConfig e) z) =
      BoxMap.induced s t e (BoxMap.Wedge.ofSphereWedge z) := by
  induction z using Quot.ind with
  | mk z =>
    rcases z with ⟨x, p⟩ | ⟨⟩
    swap
    · rfl
    show BoxMap.Wedge.ofSphereWedge
        (Canon.LinkHomology.SphereWedge.boxMapAux t (boxSpaceOfConfig e) x p) =
      BoxMap.inducedAux s t e (Sum.inl ⟨x, p⟩)
    by_cases hcol : ∃ j, p j = 0 ∨ p j = 1
    · rw [Canon.LinkHomology.SphereWedge.boxMapAux_boundary t (boxSpaceOfConfig e) hcol,
        BoxMap.inducedAux_of_collapsed s t e (Sum.inl ⟨x, p⟩) hcol]
      rfl
    · rw [BoxMap.inducedAux,
        if_neg (show ¬ BoxMap.Wedge.Collapsed (Sum.inl ⟨x, p⟩) from hcol),
        Canon.LinkHomology.SphereWedge.boxMapAux]
      by_cases h : ∃ a, s a = x ∧ ∀ j, e.lower a j < p j ∧ (p j : ℝ) < e.upper a j
      · have h' : ∃ a, s a = x ∧
            (fun i => (p i : ℝ)) ∈ ((boxSpaceOfConfig e).box a).openSet := h
        rw [dif_pos h, dif_pos h']
        rfl
      · have h' : ¬ ∃ a, s a = x ∧
            (fun i => (p i : ℝ)) ∈ ((boxSpaceOfConfig e).box a).openSet := h
        rw [dif_neg h, dif_neg h']
        rfl

/-- The functor applied to a sequence of morphisms applies it to the objects. -/
theorem pathObjects_mapPath {C D : Type*} [Category C] [Category D] (G : C ⥤ D) {x : C} :
    ∀ {y : C} (p : Quiver.Path x y),
      pathObjects (G.toPrefunctor.mapPath p) = (pathObjects p).map G.obj
  | _, .nil => rfl
  | y, .cons p _ => congrArg (G.obj y :: ·) (pathObjects_mapPath G p)

/-- The last of a list of objects, or a given object when the list is empty. -/
def lastObject {C : Type*} : ∀ {m : ℕ}, (Fin m → C) → C → C
  | 0, _, x => x
  | _ + 1, c, _ => c (Fin.last _)

/-- The sequence of morphisms from an object through a list of objects. -/
def pathBelow {C : Type*} [Category C] : ∀ {m : ℕ} (x : C) (c : Fin m → C)
    (_ : ∀ i j : Fin m, i < j → (c i ⟶ c j)) (_ : ∀ i, x ⟶ c i),
    Quiver.Path x (lastObject c x)
  | 0, _, _, _, _ => Quiver.Path.nil
  | m + 1, _, c, between, first =>
    pathThrough (fun i : Fin m => c i.castSucc) (fun i j h => between i.castSucc j.castSucc h)
      (fun i => first i.castSucc)
      (fun i => between i.castSucc (Fin.last m) (Fin.castSucc_lt_last i)) (first (Fin.last m))

/-- The objects of the sequence below an object. -/
theorem pathObjects_pathBelow {C : Type*} [Category C] : ∀ {m : ℕ} (x : C) (c : Fin m → C)
    (h₁ : ∀ i j : Fin m, i < j → (c i ⟶ c j)) (h₂ : ∀ i, x ⟶ c i),
    pathObjects (pathBelow x c h₁ h₂) = (List.ofFn c).reverse
  | 0, _, _, _, _ => rfl
  | m + 1, _, c, _, _ =>
    (pathObjects_pathThrough _ _ _ _ _).trans (by
      rw [List.ofFn_succ_last (f := c), List.reverse_append]
      rfl)

/-- The sequence through a list has as many morphisms as the list has members. -/
theorem length_pathBelow {C : Type*} [Category C] {m : ℕ} (x : C) (c : Fin m → C)
    (h₁ : ∀ i j : Fin m, i < j → (c i ⟶ c j)) (h₂ : ∀ i, x ⟶ c i) :
    (pathBelow x c h₁ h₂).length = m := by
  rw [← length_pathObjects, pathObjects_pathBelow, List.length_reverse, List.length_ofFn]

/-- Cells of sequences with the same objects and the same parameters are one point. -/
theorem mk_eq_of_objects_eq {C : Type} [Category C] [Quiver.IsThin C] {X : C → Type}
    [∀ c, TopologicalSpace (X c)] {pt : ∀ c, X c} (G : HomotopyCoherentDiagram X pt) {x y y' : C}
    (p : Quiver.Path x y) (p' : Quiver.Path x y') (h : pathObjects p = pathObjects p')
    (t : Fin p.length → I) (t' : Fin p'.length → I)
    (ht : ∀ (j : Fin p.length) (j' : Fin p'.length), (j : ℕ) = j' → t j = t' j') (a : X x) :
    HomotopyCoherentDiagram.Hocolim.mk G p t a = HomotopyCoherentDiagram.Hocolim.mk G p' t' a := by
  obtain rfl : y = y' := (head?_pathObjects p).symm.trans
    ((congrArg (fun l : List C => l.head?.getD x) h).trans (head?_pathObjects p'))
  obtain rfl := path_eq_of_objects_eq p p' h
  exact congrArg (fun r => HomotopyCoherentDiagram.Hocolim.mk G p r a)
    (funext fun j => ht j j rfl)

namespace CubePlus

variable {n : ℕ}

/-- The object of `2^n_+` of an object of the enlarged cube. -/
def ofPoset : Canon.LinkHomology.CubePlus n → CubePlus n
  | some v => vertex ⟨v⟩
  | none => star

/-- Every object of `2^n_+` comes from exactly one object of the enlarged cube. -/
theorem ofPoset_bijective : Function.Bijective (ofPoset : Canon.LinkHomology.CubePlus n → _) := by
  refine ⟨fun a b h => ?_, fun x => ?_⟩
  · rcases a with - | v <;> rcases b with - | w
    · rfl
    · exact nomatch h
    · exact nomatch h
    · exact congrArg (some : (Fin n → Bool) → Option (Fin n → Bool))
        (congrArg Cube.vertex (Option.some.inj h))
  · cases x with
    | vertex v => exact ⟨some v.vertex, rfl⟩
    | star => exact ⟨none, rfl⟩

/-- An inequality gives a morphism. -/
theorem arrow_of_le {a b : Canon.LinkHomology.CubePlus n} (h : a ≤ b) :
    Arrow (ofPoset b) (ofPoset a) := by
  rcases h with ⟨v, w, rfl, rfl, hvw⟩ | ⟨rfl, hb⟩
  · exact ⟨cubeArrow hvw⟩
  · rcases b with - | w
    · trivial
    · exact fun e => hb w rfl (congrArg Cube.vertex e)

/-- The morphism of `2^n_+` of an inequality in the enlarged cube. -/
def homOfPoset {a b : Canon.LinkHomology.CubePlus n} (h : a ≤ b) : ofPoset b ⟶ ofPoset a :=
  ⟨⟨arrow_of_le h⟩⟩

/-- A morphism comes from an inequality. -/
theorem le_of_hom {a b : Canon.LinkHomology.CubePlus n} (f : ofPoset b ⟶ ofPoset a) : a ≤ b := by
  rcases a with - | v <;> rcases b with - | w
  · exact le_rfl
  · refine Or.inr ⟨rfl, fun v hv => ?_⟩
    cases hv
    exact fun hw => f.down.down (congrArg Cube.mk hw)
  · exact f.down.down.elim
  · obtain ⟨g⟩ := f.down.down
    exact Or.inl ⟨v, w, rfl, rfl, g.down.down⟩

/-- A morphism that is no identity comes from a strict inequality. -/
theorem lt_of_not_isIdentity {a b : Canon.LinkHomology.CubePlus n} (f : ofPoset b ⟶ ofPoset a)
    (hf : ¬ HomotopyCoherentDiagram.IsIdentity f) : a < b :=
  lt_of_le_of_ne (le_of_hom f) fun h =>
    hf ⟨congrArg ofPoset h.symm, Subsingleton.elim _ _⟩

end CubePlus

namespace SpatialRefinement

open HomotopyCoherentDiagram

variable {n : ℕ} {F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Cube n)) FiniteSet.{0}} {k : ℕ}
  (R : SpatialRefinement F k)

/-- The spaces of the two extended diagrams. -/
def spaceOfPoset : ∀ x : Canon.LinkHomology.CubePlus n,
    Canon.LinkHomology.SpatialRefinement.diagramSpace (toCubeFunctor F) k x →
      CubePlus.Space (fun v => BoxMap.Wedge (F.obj ⟨v⟩).carrier k) (CubePlus.ofPoset x)
  | some _, z => BoxMap.Wedge.ofSphereWedge z
  | none, _ => PUnit.unit

/-- The comparison of the spaces is continuous. -/
theorem continuous_spaceOfPoset : ∀ x : Canon.LinkHomology.CubePlus n,
    Continuous (spaceOfPoset (F := F) (k := k) x)
  | some _ => BoxMap.Wedge.sphereWedgeHomeomorph.continuous
  | none => @continuous_const _ _
      (Canon.LinkHomology.SpatialRefinement.diagramTopology none) _ _

/-- The comparison of the spaces is bijective. -/
theorem bijective_spaceOfPoset : ∀ x : Canon.LinkHomology.CubePlus n,
    Function.Bijective (spaceOfPoset (F := F) (k := k) x)
  | some _ => BoxMap.Wedge.sphereWedgeHomeomorph.bijective
  | none => ⟨fun _ _ _ => rfl, fun _ => ⟨PUnit.unit, rfl⟩⟩

/-- The comparison of the spaces keeps the base points. -/
theorem spaceOfPoset_base : ∀ x : Canon.LinkHomology.CubePlus n,
    spaceOfPoset (F := F) x
        ((Canon.LinkHomology.SpatialRefinement.diagram R.toCubeRefinement).base x) =
      CubePlus.Space.base (fun _ => BoxMap.Wedge.base) (CubePlus.ofPoset x)
  | some _ => rfl
  | none => rfl

/-- The maps of the two extended diagrams agree along a chain. -/
theorem spaceOfPoset_map {x y : Canon.LinkHomology.CubePlus n} {m : ℕ}
    {c : Fin m → Canon.LinkHomology.CubePlus n} (hc : Canon.LinkHomology.IsChainBetween x c y)
    (t : Fin m → I)
    (a : Canon.LinkHomology.SpatialRefinement.diagramSpace (toCubeFunctor F) k x)
    (p : Quiver.Path (CubePlus.ofPoset x) (CubePlus.ofPoset y))
    (hp : pathObjects p =
      CubePlus.ofPoset y :: (List.ofFn fun i => CubePlus.ofPoset (c i)).reverse)
    (s : Fin (p.length - 1) → I)
    (hs : ∀ (j : Fin (p.length - 1)) (j' : Fin m), (j : ℕ) = j' → s j = t j') :
    spaceOfPoset y ((Canon.LinkHomology.SpatialRefinement.diagram R.toCubeRefinement).map hc
        (t, a)) =
      (CubePlus.extend R.diagram).map p (s, spaceOfPoset x a) := by
  rcases y with - | w
  · rfl
  rcases x with - | u
  · exact absurd hc.1 Canon.LinkHomology.CubePlus.not_lt_star
  have hc' := Canon.LinkHomology.CubePlus.isChainBetween_toVertex (x := u) (y := w) hc
  let q : Quiver.Path (⟨u⟩ : Cube n) ⟨w⟩ := (CubePlus.toCube n).toPrefunctor.mapPath p
  have hq : q = chainPath hc' := by
    refine path_eq_of_objects_eq _ _ ?_
    rw [pathObjects_chainPath]
    refine (pathObjects_mapPath (CubePlus.toCube n) p).trans ?_
    rw [hp, List.map_cons, List.map_reverse, List.map_ofFn]
    refine congrArg (fun l : List (Cube n) => (⟨w⟩ : Cube n) :: l.reverse)
      (congrArg List.ofFn (funext fun i => ?_))
    show CubePlus.toVertex (CubePlus.ofPoset (c i)) = _
    exact (congrArg (fun z => CubePlus.toVertex (CubePlus.ofPoset z))
      (Canon.LinkHomology.CubePlus.vertex_toVertex
        (Canon.LinkHomology.CubePlus.ne_star_of_lt (hc.2.2.1 i))).symm).trans rfl
  show BoxMap.Wedge.ofSphereWedge (Canon.LinkHomology.SphereWedge.boxMap _
      (boxSpaceOfConfig (R.cubeBoxes hc' t)) a) =
    R.diagram.map q (_, BoxMap.Wedge.ofSphereWedge a)
  refine Eq.trans ?_ (R.map_eq q _ _).symm
  refine (ofSphereWedge_boxMap _ _ _).trans ?_
  refine (congrArg (fun e => BoxMap.induced _ _ e _)
    (R.relabel_boxes_congr (p := chainPath hc') (p' := q) hq.symm _ (Subsingleton.elim _ _) _
      (fun j => s (Fin.cast (congrArg (· - 1) (CubePlus.length_mapPath p)) j))
      fun j j' hj => (hs _ _ hj.symm).symm)).trans ?_
  exact induced_relabel _ _ _

/-- The sequence of morphisms of `2^n_+` through a chain. -/
def cellPath (C : Canon.LinkHomology.ChainBelow (Canon.LinkHomology.CubePlus n)) :
    Quiver.Path (CubePlus.ofPoset C.top)
      (lastObject (fun i => CubePlus.ofPoset (C.vertices i)) (CubePlus.ofPoset C.top)) :=
  pathBelow _ (fun i => CubePlus.ofPoset (C.vertices i))
    (fun i j h => CubePlus.homOfPoset (C.anti i j h).le)
    (fun i => CubePlus.homOfPoset (C.lt_top i).le)

/-- The objects of the sequence through a chain. -/
theorem pathObjects_cellPath (C : Canon.LinkHomology.ChainBelow (Canon.LinkHomology.CubePlus n)) :
    pathObjects (cellPath C) =
      (List.ofFn fun i => CubePlus.ofPoset (C.vertices i)).reverse :=
  pathObjects_pathBelow _ _ _ _

/-- The sequence through a chain has one morphism for each member below the top. -/
theorem length_cellPath (C : Canon.LinkHomology.ChainBelow (Canon.LinkHomology.CubePlus n)) :
    (cellPath C).length = C.length :=
  length_pathBelow _ _ _ _

/-- The point of the homotopy colimit of a cell of the realisation of the cube refinement. -/
noncomputable def cellPoint :
    (Canon.LinkHomology.SpatialRefinement.diagram R.toCubeRefinement).Cells →
      (Hocolim (CubePlus.extend R.diagram)).right
  | .inl ⟨C, t, a⟩ =>
    Hocolim.mk (CubePlus.extend R.diagram) (cellPath C)
      (fun j => t (Fin.cast (length_cellPath C) j)) (spaceOfPoset C.top a)
  | .inr _ => (Hocolim (CubePlus.extend R.diagram)).pt

/-- The sequence through a chain is cut at each of its members. -/
theorem exists_cellPath_eq (C : Canon.LinkHomology.ChainBelow (Canon.LinkHomology.CubePlus n))
    (i : Fin C.length) :
    ∃ (w : CubePlus n) (p : Quiver.Path (CubePlus.ofPoset C.top) w)
      (f : w ⟶ CubePlus.ofPoset (C.vertices i))
      (q : Quiver.Path (CubePlus.ofPoset (C.vertices i))
        (lastObject (fun i => CubePlus.ofPoset (C.vertices i)) (CubePlus.ofPoset C.top))),
      cellPath C = (p.cons f).comp q ∧ p.length = (i : ℕ) ∧
        pathObjects p = (List.ofFn fun j : Fin i =>
          CubePlus.ofPoset (C.vertices (Fin.castLE i.isLt.le j))).reverse ∧
        pathObjects q = (List.ofFn fun j : Fin (C.length - (i + 1)) =>
          CubePlus.ofPoset (C.vertices ⟨i + 1 + j, by omega⟩)).reverse := by
  obtain ⟨w, z, p, f, q, hpq, hpl⟩ :=
    exists_eq_cons_comp (cellPath C) i (by rw [length_cellPath]; exact i.2)
  have hobj := pathObjects_cellPath C
  rw [hpq, pathObjects_comp, pathObjects,
    ofFn_eq_before_append_after (fun j => CubePlus.ofPoset (C.vertices j)) i,
    List.reverse_append, List.reverse_cons, List.append_assoc, List.singleton_append] at hobj
  have hlen := length_cellPath C
  rw [hpq, Quiver.Path.length_comp, Quiver.Path.length_cons] at hlen
  obtain ⟨hq, hp⟩ := List.append_inj hobj (by
    simp only [length_pathObjects, List.length_reverse, List.length_ofFn]
    omega)
  obtain ⟨rfl, -⟩ := List.cons_eq_cons.1 hp
  replace hp := (List.cons_eq_cons.1 hp).2
  exact ⟨w, p, f, q, hpq, hpl, hp, hq⟩

/-- The identifications of the cells of the cube refinement hold in the homotopy colimit. -/
theorem cellPoint_rel
    (a b : (Canon.LinkHomology.SpatialRefinement.diagram R.toCubeRefinement).Cells)
    (h : (Canon.LinkHomology.SpatialRefinement.diagram R.toCubeRefinement).CellRel a b) :
    R.cellPoint a = R.cellPoint b := by
  rcases h with ⟨x, m, c, h₁, h₂, i, t, z, ht, rfl, rfl⟩ | ⟨C, i, t, z, ht, rfl, rfl⟩ |
    ⟨C, t, rfl, rfl⟩
  · let C : Canon.LinkHomology.ChainBelow (Canon.LinkHomology.CubePlus n) := ⟨x, m + 1, c, h₁, h₂⟩
    let C' := Canon.LinkHomology.ChainBelow.removeNth c h₁ h₂ i
    obtain ⟨w, p, f, q, hpq, hpl, hp, hq⟩ := exists_cellPath_eq C i
    let T : ℕ → I := fun j => if h : j < m + 1 then t ⟨j, h⟩ else 1
    have hT : ∀ j (h : j < m + 1), T j = t ⟨j, h⟩ := fun j h => dif_pos h
    have hone : T p.length = 1 := by
      rw [hpl, hT _ i.2]
      exact ht
    have hobj : pathObjects (cellPath C') = pathObjects q ++ pathObjects p := by
      refine (pathObjects_cellPath C').trans ?_
      rw [hp, hq, ← List.reverse_append]
      exact congrArg List.reverse (ofFn_succAbove_eq_append (fun j => CubePlus.ofPoset (c j)) i)
    have hlenC : ((p.cons f).comp q).length = m + 1 :=
      (congrArg Quiver.Path.length hpq).symm.trans (length_cellPath C)
    refine (mk_eq_of_objects_eq (CubePlus.extend R.diagram) (cellPath C) ((p.cons f).comp q)
      (congrArg pathObjects hpq) _ (fun j => T j) (fun j j' hj => ?_) _).trans ?_
    · rw [hT j' (j'.2.trans_eq hlenC)]
      exact congrArg t (Fin.ext hj)
    rw [Quiver.Path.length_comp, Quiver.Path.length_cons, hpl] at hlenC
    by_cases hq0 : q.length = 0
    · have hq' : pathObjects q = [] :=
        List.eq_nil_of_length_eq_zero ((length_pathObjects q).trans hq0)
      refine (mk_eq_of_objects_eq _ _ (p.cons f) ((pathObjects_comp _ q).trans (by rw [hq']; rfl))
        _ (fun j => T j) (fun _ _ hj => congrArg T hj) _).trans ?_
      refine (Hocolim.mk_one_last _ p f T _ hone).trans ?_
      refine mk_eq_of_objects_eq (CubePlus.extend R.diagram) p (cellPath C')
        ((show pathObjects p = pathObjects q ++ pathObjects p by rw [hq']; rfl).trans hobj.symm)
        _ _ (fun j j' hj => ?_) _
      have hj2 := j.2
      rw [hT j (by omega)]
      refine congrArg t (Fin.ext ?_)
      show (j : ℕ) = (i.succAbove ⟨j', j'.2.trans_eq (length_cellPath C')⟩ : Fin (m + 1))
      rw [Fin.succAbove_of_castSucc_lt i ⟨j', j'.2.trans_eq (length_cellPath C')⟩
        (Fin.lt_def.2 (show (j' : ℕ) < i by omega))]
      exact hj
    · obtain ⟨y, g, q', rfl⟩ := exists_eq_toPath_comp q hq0
      refine (Hocolim.mk_one _ p f g q' T _ hone).trans ?_
      refine mk_eq_of_objects_eq (CubePlus.extend R.diagram) _ (cellPath C') (Eq.trans ?_ hobj.symm)
        _ _ (fun j j' hj => ?_) _
      · exact (pathObjects_comp (p.cons (f ≫ g)) q').trans
          ((List.append_assoc _ [y] _).symm.trans
            (congrArg (· ++ pathObjects p) (pathObjects_comp g.toPath q').symm))
      have hj' : (j' : ℕ) < m := j'.2.trans_eq (length_cellPath C')
      show skip p.length T j = t (i.succAbove ⟨j', hj'⟩)
      rw [hpl, hj, skip]
      by_cases hlt : (j' : ℕ) < i
      · rw [if_pos hlt, hT _ (by omega)]
        exact congrArg t
          ((Fin.succAbove_of_castSucc_lt i ⟨j', hj'⟩ (Fin.lt_def.2 hlt)).symm)
      · rw [if_neg hlt, hT _ (by omega)]
        exact congrArg t
          ((Fin.succAbove_of_le_castSucc i ⟨j', hj'⟩ (Fin.le_def.2 (not_lt.1 hlt))).symm)
  · obtain ⟨w, p, f, q, hpq, hpl, hp, hq⟩ := exists_cellPath_eq C i
    let T : ℕ → I := fun j => if h : j < C.length then t ⟨j, h⟩ else 1
    have hT : ∀ j (h : j < C.length), T j = t ⟨j, h⟩ := fun j h => dif_pos h
    have hzero : T p.length = 0 := by
      rw [hpl, hT _ i.2]
      exact ht
    have hlenC := length_cellPath C
    rw [hpq] at hlenC
    have hmap := R.spaceOfPoset_map (C.isChainBetween_take i) (t ∘ Fin.castLE i.isLt.le) z
      (p.cons f) (by rw [pathObjects, hp]; rfl) (fun j => T j) (fun j j' hj => by
        rw [hT _ (by omega)]
        exact congrArg t (Fin.ext hj))
    show Hocolim.mk _ (cellPath C) _ _ = Hocolim.mk _ (cellPath (C.drop i)) _ (spaceOfPoset _ _)
    rw [mk_eq_of_objects_eq (CubePlus.extend R.diagram) (cellPath C) ((p.cons f).comp q)
      (congrArg pathObjects hpq) _ (fun j => T j) (fun j j' hj => by
        rw [hT j' (j'.2.trans_eq hlenC)]
        exact congrArg t (Fin.ext hj))]
    refine (Hocolim.mk_zero _ p f q T _ hzero).trans ?_
    refine (mk_eq_of_objects_eq _ q (cellPath (C.drop i)) (by
      rw [hq]; exact (pathObjects_cellPath (C.drop i)).symm) _
      (fun j => t ⟨i + 1 + j, by
        have := j.2.trans_eq (length_cellPath (C.drop i))
        show (i : ℕ) + 1 + j < C.length
        change (j : ℕ) < C.length - (i + 1) at this
        omega⟩) (fun j j' hj => ?_) _).trans ?_
    · have := j'.2.trans_eq (length_cellPath (C.drop i))
      change (j' : ℕ) < C.length - (i + 1) at this
      rw [hpl, hT _ (by omega)]
      exact congrArg t (Fin.ext (show (i : ℕ) + 1 + j = i + 1 + j' by omega))
    exact congrArg (Hocolim.mk _ (cellPath (C.drop i)) _) hmap.symm
  · show Hocolim.mk _ (cellPath C) _ (spaceOfPoset C.top _) = _
    rw [R.spaceOfPoset_base]
    exact Hocolim.mk_base _ _ _

/-- The comparison map of the two realisations. -/
noncomputable def realizationMap :
    R.toCubeRefinement.Realization → (Hocolim (CubePlus.extend R.diagram)).right :=
  Quot.lift R.cellPoint R.cellPoint_rel

/-- The comparison map is continuous. -/
theorem continuous_realizationMap : Continuous R.realizationMap := by
  refine continuous_quot_lift _ (continuous_sum_dom.2 ⟨continuous_sigma fun C => ?_,
    continuous_const⟩)
  have h₁ : Continuous fun (q : (Fin C.length → I) ×
      (Canon.LinkHomology.SpatialRefinement.diagram R.toCubeRefinement).space C.top)
      (j : Fin (cellPath C).length) => q.1 (Fin.cast (length_cellPath C) j) :=
    continuous_pi fun j => (continuous_apply _).comp continuous_fst
  exact (Hocolim.continuous_mk (CubePlus.extend R.diagram) (cellPath C)).comp
    (h₁.prodMk ((continuous_spaceOfPoset C.top).comp continuous_snd))

/-- A cell whose parameters lie strictly between `0` and `1` and whose point is not the base
point. -/
def IsReducedCell (C : Canon.LinkHomology.ChainBelow (Canon.LinkHomology.CubePlus n))
    (t : Fin C.length → I)
    (a : (Canon.LinkHomology.SpatialRefinement.diagram R.toCubeRefinement).space C.top) : Prop :=
  (∀ i, 0 < t i ∧ t i < 1) ∧
    a ≠ (Canon.LinkHomology.SpatialRefinement.diagram R.toCubeRefinement).base C.top

/-- Every cell is the base point or a reduced cell. -/
theorem eq_basePoint_or_exists_isReducedCell (z : R.toCubeRefinement.Realization) :
    z = Canon.LinkHomology.SpatialRefinement.Realization.basePoint R.toCubeRefinement ∨
      ∃ C t a, R.IsReducedCell C t a ∧ z = Quot.mk _ (.inl ⟨C, t, a⟩) := by
  induction z using Quot.ind with
  | mk z =>
    rcases z with ⟨C, t, a⟩ | ⟨⟩
    swap
    · exact Or.inl rfl
    suffices key : ∀ (k' : ℕ) C t a, Canon.LinkHomology.ChainBelow.length C = k' →
        Quot.mk _ (.inl ⟨C, t, a⟩) =
            Canon.LinkHomology.SpatialRefinement.Realization.basePoint R.toCubeRefinement ∨
          ∃ C' t' a', R.IsReducedCell C' t' a' ∧
            (Quot.mk _ (.inl ⟨C, t, a⟩) : R.toCubeRefinement.Realization) =
              Quot.mk _ (.inl ⟨C', t', a'⟩) from key _ C t a rfl
    intro k'
    induction k' using Nat.strong_induction_on with
    | _ k' ih =>
      intro C t a hm
      by_cases hred : R.IsReducedCell C t a
      · exact Or.inr ⟨C, t, a, hred, rfl⟩
      simp only [IsReducedCell, not_and_or, not_forall, not_not] at hred
      have step : ∀ {z₁ z₂ : R.toCubeRefinement.Realization}, z₁ = z₂ →
          (z₂ = Canon.LinkHomology.SpatialRefinement.Realization.basePoint R.toCubeRefinement ∨
            ∃ C' t' a', R.IsReducedCell C' t' a' ∧ z₂ = Quot.mk _ (.inl ⟨C', t', a'⟩)) →
          z₁ = Canon.LinkHomology.SpatialRefinement.Realization.basePoint R.toCubeRefinement ∨
            ∃ C' t' a', R.IsReducedCell C' t' a' ∧ z₁ = Quot.mk _ (.inl ⟨C', t', a'⟩) :=
        fun e h => e ▸ h
      rcases hred with ⟨i, hi⟩ | ha
      · obtain ⟨x, m, c, h₁, h₂⟩ := C
        rcases hi with hi | hi
        · have h0 : t i = 0 := le_antisymm (not_lt.1 hi) unitInterval.nonneg'
          refine step (Quot.sound (Or.inr (Or.inl ⟨⟨x, m, c, h₁, h₂⟩, i, t, a, h0, rfl, rfl⟩)))
            (ih _ ?_ _ _ _ rfl)
          subst hm
          show m - ((i : ℕ) + 1) < m
          have : (i : ℕ) < m := i.2
          omega
        · have h1 : t i = 1 := le_antisymm unitInterval.le_one' (not_lt.1 hi)
          obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 :=
            Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Fin.pos i))
          refine step (Quot.sound (Or.inl ⟨x, m, c, h₁, h₂, i, t, a, h1, rfl, rfl⟩))
            (ih _ ?_ _ _ _ rfl)
          subst hm
          exact Nat.lt_succ_self m
      · exact Or.inl (Quot.sound (Or.inr (Or.inr ⟨C, t, by rw [ha], rfl⟩)))

/-- The chain of morphisms of a reduced cell is reduced. -/
theorem isReduced_ofCell {pt : ∀ c : CubePlus n,
    CubePlus.Space (fun v => BoxMap.Wedge (F.obj ⟨v⟩).carrier k) c} :
    ∀ {x y : CubePlus n} (p : Quiver.Path x y) (T : ℕ → I) (a : _), a ≠ pt x → NoIdentity p →
      (∀ j, j < p.length → 0 < T j ∧ T j < 1) →
        Chain.IsReduced pt (Chain.ofCell
          (X := CubePlus.Space fun v => BoxMap.Wedge (F.obj ⟨v⟩).carrier k) p T a)
  | _, _, .nil, _, _, ha, _, _ => ha
  | _, _, .cons p f, T, a, ha, hp, hT => by
    rw [noIdentity_cons] at hp
    exact ⟨isReduced_ofCell p T a ha hp.1 fun j hj => hT j (Nat.lt_succ_of_lt hj),
      fun ⟨h, e⟩ => hp.2 h e, hT p.length (Nat.lt_succ_self _)⟩

/-- The sequence through a strictly decreasing list has no identity. -/
theorem noIdentity_of_nodup {C : Type*} [Category C] {x : C} :
    ∀ {y : C} (p : Quiver.Path x y), (pathObjects p ++ [x]).Nodup → NoIdentity p
  | _, .nil, _ => noIdentity_nil x
  | _, .cons p f, h => by
    rw [pathObjects, List.cons_append, List.nodup_cons] at h
    rw [noIdentity_cons]
    refine ⟨noIdentity_of_nodup p h.2, fun e _ => h.1 ?_⟩
    subst e
    cases p with
    | nil => simp [pathObjects]
    | cons p g => simp [pathObjects]

/-- The sequence through a chain has no identity. -/
theorem noIdentity_cellPath (C : Canon.LinkHomology.ChainBelow (Canon.LinkHomology.CubePlus n)) :
    NoIdentity (cellPath C) := by
  refine noIdentity_of_nodup _ ?_
  rw [pathObjects_cellPath, List.nodup_append]
  refine ⟨List.nodup_reverse.2 (List.nodup_ofFn.2 fun i j h => ?_), List.nodup_singleton _,
    fun a ha b hb => ?_⟩
  · have h' := CubePlus.ofPoset_bijective.1 h
    by_contra hne
    rcases lt_or_gt_of_ne hne with hl | hl
    · exact (C.anti i j hl).ne h'.symm
    · exact (C.anti j i hl).ne h'
  · obtain ⟨i, rfl⟩ := List.mem_ofFn.1 (List.mem_reverse.1 ha)
    rw [List.mem_singleton.1 hb]
    exact fun h => (C.lt_top i).ne (CubePlus.ofPoset_bijective.1 h)

/-- The chain of a reduced cell in the homotopy colimit. -/
theorem exists_reduced_chain (C : Canon.LinkHomology.ChainBelow (Canon.LinkHomology.CubePlus n))
    (t : Fin C.length → I)
    (a : (Canon.LinkHomology.SpatialRefinement.diagram R.toCubeRefinement).space C.top)
    (h : R.IsReducedCell C t a) :
    ∃ c : Chain (CubePlus.Space fun v => BoxMap.Wedge (F.obj ⟨v⟩).carrier k)
        (CubePlus.ofPoset C.top)
        (lastObject (fun i => CubePlus.ofPoset (C.vertices i)) (CubePlus.ofPoset C.top)),
      c.IsReduced (CubePlus.Space.base fun _ => BoxMap.Wedge.base) ∧
      c.toPoint (CubePlus.extend R.diagram) = R.realizationMap (Quot.mk _ (.inl ⟨C, t, a⟩)) ∧
      pathObjects c.path = pathObjects (cellPath C) ∧ c.point = spaceOfPoset C.top a ∧
      ∀ j : Fin C.length, c.par j = t j := by
  let T : ℕ → I := fun j => if hj : j < C.length then t ⟨j, hj⟩ else 1
  have hT : ∀ j (hj : j < C.length), T j = t ⟨j, hj⟩ := fun j hj => dif_pos hj
  refine ⟨Chain.ofCell (cellPath C) T (spaceOfPoset C.top a),
    isReduced_ofCell _ T _ (fun e => h.2 ?_) (noIdentity_cellPath C) (fun j hj => ?_), ?_,
    congrArg pathObjects (Chain.path_ofCell _ _ _), Chain.point_ofCell _ _ _, fun j => ?_⟩
  · exact (bijective_spaceOfPoset C.top).1 (e.trans (R.spaceOfPoset_base C.top).symm)
  · rw [hT j (hj.trans_eq (length_cellPath C))]
    exact h.1 _
  · rw [Chain.toPoint_ofCell]
    exact mk_eq_of_objects_eq _ _ _ rfl _ _ (fun j j' hj => by
      rw [hT j (j.2.trans_eq (length_cellPath C))]
      exact congrArg t (Fin.ext hj)) _
  · exact (Chain.par_ofCell _ _ _ (j.2.trans_eq (length_cellPath C).symm)).trans (hT j j.2)

/-- A sequence in `2^n_+` without identities is a chain of the enlarged cube. -/
theorem exists_chainBelow {x y : CubePlus n} (p : Quiver.Path x y) (hp : NoIdentity p) :
    ∃ (C : Canon.LinkHomology.ChainBelow (Canon.LinkHomology.CubePlus n)),
      CubePlus.ofPoset C.top = x ∧ C.length = p.length ∧
      pathObjects (cellPath C) = pathObjects p ∧
      ∀ v : Canon.LinkHomology.CubePlus n, CubePlus.ofPoset v = y →
        ∀ i, v ≤ C.vertices i := by
  induction p with
  | nil =>
    obtain ⟨u, hu⟩ := CubePlus.ofPoset_bijective.2 x
    exact ⟨⟨u, 0, Fin.elim0, fun i => i.elim0, fun i => i.elim0⟩, hu, rfl, rfl,
      fun _ _ i => i.elim0⟩
  | @cons y z p f ih =>
    rw [noIdentity_cons] at hp
    obtain ⟨⟨u, m, c, h₁, h₂⟩, htop, hlen, hobj, hbot⟩ := ih hp.1
    obtain ⟨w, hw⟩ := CubePlus.ofPoset_bijective.2 z
    obtain ⟨v, hv⟩ := CubePlus.ofPoset_bijective.2 y
    subst hw hv
    have hlt : w < v := CubePlus.lt_of_not_isIdentity f fun ⟨h, e⟩ => hp.2 h e
    have hvu : v ≤ u := by
      have hh := head?_pathObjects p
      rw [hobj.symm.trans (pathObjects_cellPath _)] at hh
      cases m with
      | zero =>
        exact (CubePlus.ofPoset_bijective.1
          (show CubePlus.ofPoset u = CubePlus.ofPoset v from htop.trans hh)).ge
      | succ m => exact (hbot v rfl (Fin.last m)).trans (h₁ _).le
    refine ⟨⟨u, m + 1, Fin.snoc c w, fun i => ?_, fun i j hij => ?_⟩, htop, ?_, ?_, ?_⟩
    · refine Fin.lastCases ?_ (fun i => ?_) i
      · rw [Fin.snoc_last]; exact hlt.trans_le hvu
      · rw [Fin.snoc_castSucc]; exact h₁ i
    · revert hij
      refine Fin.lastCases ?_ (fun j => ?_) j
      · refine Fin.lastCases (fun h => absurd h (lt_irrefl _)) (fun i => ?_) i
        intro _
        rw [Fin.snoc_last, Fin.snoc_castSucc]
        exact hlt.trans_le (hbot v rfl i)
      · refine Fin.lastCases (fun h => absurd h (Fin.castSucc_lt_last j).not_gt) (fun i => ?_) i
        intro h
        rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
        exact h₂ i j h
    · exact congrArg (· + 1) hlen
    · refine (pathObjects_cellPath _).trans ?_
      rw [pathObjects, hobj.symm.trans (pathObjects_cellPath _)]
      show (List.ofFn fun i => CubePlus.ofPoset
          (Fin.snoc (α := fun _ => Canon.LinkHomology.CubePlus n) c w i)).reverse = _
      rw [List.ofFn_succ_last, List.reverse_append]
      simp [Canon.LinkHomology.ChainBelow.vertices]
    · intro v' hv' i
      rw [CubePlus.ofPoset_bijective.1 hv']
      refine Fin.lastCases ?_ (fun i => ?_) i
      · exact (Fin.snoc_last (α := fun _ => Canon.LinkHomology.CubePlus n) w c).ge
      · refine le_of_le_of_eq (hlt.le.trans (hbot v rfl i)) ?_
        exact (Fin.snoc_castSucc (α := fun _ => Canon.LinkHomology.CubePlus n) w c i).symm

/-- The comparison map is surjective. -/
theorem surjective_realizationMap : Function.Surjective R.realizationMap := fun z => by
  rcases Hocolim.eq_pt_or_eq_toPoint (CubePlus.extend R.diagram) z with
    rfl | ⟨x, y, c, hc, rfl⟩
  · exact ⟨Canon.LinkHomology.SpatialRefinement.Realization.basePoint R.toCubeRefinement, rfl⟩
  have hno : NoIdentity c.path := by
    induction c with
    | nil a => exact noIdentity_nil _
    | cons c f s ih =>
      show NoIdentity (c.path.cons f)
      rw [noIdentity_cons]
      exact ⟨ih hc.1, fun h e => hc.2.1 ⟨h, e⟩⟩
  obtain ⟨C, htop, hlen, hobj, -⟩ := exists_chainBelow c.path hno
  subst htop
  obtain ⟨a, ha⟩ := (bijective_spaceOfPoset (F := F) (k := k) C.top).2 c.point
  refine ⟨Quot.mk _ (.inl ⟨C, fun j => c.par j, a⟩), ?_⟩
  show Hocolim.mk _ (cellPath C) _ (spaceOfPoset C.top a) = _
  rw [ha]
  exact mk_eq_of_objects_eq _ _ _ hobj _ _ (fun j j' hj => congrArg c.par hj) _

/-- The comparison map is injective. -/
theorem injective_realizationMap : Function.Injective R.realizationMap := by
  have hC : ∀ ⦃x y : CubePlus n⦄, (x ⟶ y) → (y ⟶ x) → x = y := CubePlus.eq_of_hom
  have hfin : ∀ v : Cube n, Finite (F.obj ⟨v⟩).carrier := fun v => (F.obj ⟨v⟩).finite
  intro z z' h
  rcases R.eq_basePoint_or_exists_isReducedCell z with rfl | ⟨C, t, a, hr, rfl⟩ <;>
    rcases R.eq_basePoint_or_exists_isReducedCell z' with rfl | ⟨C', t', a', hr', rfl⟩
  · rfl
  · obtain ⟨c, hc, hpt, -⟩ := R.exists_reduced_chain C' t' a' hr'
    exact absurd (hpt.trans h.symm) (Chain.toPoint_ne_pt hC _ c hc)
  · obtain ⟨c, hc, hpt, -⟩ := R.exists_reduced_chain C t a hr
    exact absurd (hpt.trans h) (Chain.toPoint_ne_pt hC _ c hc)
  obtain ⟨c, hc, hpt, hobj, hpoint, hpar⟩ := R.exists_reduced_chain C t a hr
  obtain ⟨c', hc', hpt', hobj', hpoint', hpar'⟩ := R.exists_reduced_chain C' t' a' hr'
  have hσ := Chain.sigma_eq_of_toPoint_eq hC _ c c' hc hc' (hpt.trans (h.trans hpt'.symm))
  obtain ⟨u, m, v, h₁, h₂⟩ := C
  obtain ⟨u', m', v', h₁', h₂'⟩ := C'
  obtain rfl : u = u' := CubePlus.ofPoset_bijective.1 (congrArg Sigma.fst hσ)
  replace hobj := hobj.trans (pathObjects_cellPath _)
  replace hobj' := hobj'.trans (pathObjects_cellPath _)
  have hl : pathObjects c.path = pathObjects c'.path :=
    congrArg (fun s : Σ (y : CubePlus n), Chain _ (CubePlus.ofPoset u) y => pathObjects s.2.path)
      (eq_of_heq (Sigma.mk.inj hσ).2)
  rw [hobj, hobj'] at hl
  have hl' := List.reverse_injective hl
  have hp : c.point = c'.point :=
    congrArg (fun s : Σ (y : CubePlus n), Chain _ (CubePlus.ofPoset u) y => s.2.point)
      (eq_of_heq (Sigma.mk.inj hσ).2)
  have ht : ∀ j, c.par j = c'.par j := fun j =>
    congrArg (fun s : Σ (y : CubePlus n), Chain _ (CubePlus.ofPoset u) y => s.2.par j)
      (eq_of_heq (Sigma.mk.inj hσ).2)
  obtain rfl : m = m' := by
    simpa [Canon.LinkHomology.ChainBelow.length] using congrArg List.length hl'
  obtain rfl : v = v' := funext fun i =>
    CubePlus.ofPoset_bijective.1 (congrFun (List.ofFn_injective hl') i)
  obtain rfl : a = a' := (bijective_spaceOfPoset (F := F) (k := k) u).1
    (hpoint.symm.trans (hp.trans hpoint'))
  obtain rfl : t = t' := funext fun j => (hpar j).symm.trans ((ht j).trans (hpar' j))
  rfl

/-- **The realisations of a spatial refinement in the two parts of the library are homeomorphic by a based
map.** -/
theorem exists_homeomorph_toCubeRefinement :
    ∃ e : R.toCubeRefinement.Realization ≃ₜ R.realization.space.right,
      e (Canon.LinkHomology.SpatialRefinement.Realization.basePoint R.toCubeRefinement) =
        R.realization.space.pt := by
  have hfin : ∀ v : Cube n, Finite (F.obj ⟨v⟩).carrier := fun v => (F.obj ⟨v⟩).finite
  have hwedge : ∀ v, CompactSpace
      (Canon.LinkHomology.SphereWedge k ((toCubeFunctor F).obj v)) := fun v =>
    @Quot.compactSpace _ _ _ inferInstance
  have hspace : ∀ x : Canon.LinkHomology.CubePlus n, CompactSpace
      (Canon.LinkHomology.SpatialRefinement.diagramSpace (toCubeFunctor F) k x) := by
    rintro (- | v)
    · exact inferInstanceAs (CompactSpace PUnit)
    · exact hwedge v
  have hfinite : Finite (Canon.LinkHomology.ChainBelow (Canon.LinkHomology.CubePlus n)) := by
    have : Finite (Canon.LinkHomology.CubePlus n) :=
      inferInstanceAs (Finite (Option (Fin n → Bool)))
    have hlen : ∀ C : Canon.LinkHomology.ChainBelow (Canon.LinkHomology.CubePlus n),
        C.length < n + 1 + 1 := fun C => by
      have := CubePlus.chainLengthLE n (cellPath C) (noIdentity_cellPath C)
      rw [length_cellPath] at this
      omega
    refine Finite.of_injective (fun C : Canon.LinkHomology.ChainBelow
        (Canon.LinkHomology.CubePlus n) =>
      ((C.top, ⟨⟨C.length, hlen C⟩, C.vertices⟩) : Canon.LinkHomology.CubePlus n ×
        Σ m : Fin (n + 1 + 1), (Fin m → Canon.LinkHomology.CubePlus n))) ?_
    rintro ⟨x, m, c, h₁, h₂⟩ ⟨x', m', c', h₁', h₂'⟩ e
    obtain ⟨rfl, e⟩ := Prod.mk.inj e
    obtain ⟨em, ec⟩ := Sigma.mk.inj e
    obtain rfl : m = m' := congrArg Fin.val em
    obtain rfl := eq_of_heq ec
    rfl
  have : CompactSpace R.toCubeRefinement.Realization := by
    have : ∀ C : Canon.LinkHomology.ChainBelow (Canon.LinkHomology.CubePlus n), CompactSpace
        ((Fin C.length → I) ×
          (Canon.LinkHomology.SpatialRefinement.diagram R.toCubeRefinement).space C.top) :=
      fun C => @instCompactSpaceProd _ _ _ _ inferInstance (hspace C.top)
    exact @Quot.compactSpace _ _ _ inferInstance
  have : T2Space (Hocolim (CubePlus.extend R.diagram)).right :=
    Hocolim.t2Space _ CubePlus.eq_of_hom
  let e := Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective R.realizationMap
      ⟨R.injective_realizationMap, R.surjective_realizationMap⟩) R.continuous_realizationMap
  exact ⟨e, rfl⟩

end SpatialRefinement

end Burnside
