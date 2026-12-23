/-
The spatial refinement of a cube functor that a spatial refinement gives.
-/
import Canon.Bridge.Proofs.LinkHomology.CubeFunctor
import Canon.Bridge.Proofs.LinkHomology.ThinPath
import Canon.Burnside.SpatialRefinement
import Canon.Lemmas.Burnside.RefinementOfBoxes
import Canon.Other.Proofs.LinkHomology.Spectrum.Refinement

/-!
# Spatial refinements of cube functors from spatial refinements

The boxes that a spatial refinement assigns to the sequence of morphisms through the vertices of
a chain form a spatial refinement of the cube functor.

## Main definition

* `Burnside.SpatialRefinement.toCubeRefinement R`.
-/

open CategoryTheory

open scoped unitInterval

namespace Burnside

/-- A list given by a function is its part before an index, the value there and its part
after. -/
theorem ofFn_eq_before_append_after {α : Type*} {m : ℕ} (c : Fin m → α) (i : Fin m) :
    List.ofFn c = List.ofFn (c ∘ Fin.castLE i.isLt.le) ++
      c i :: List.ofFn (fun j : Fin (m - (i + 1)) => c ⟨i + 1 + j, by omega⟩) := by
  refine List.ext_getElem (by simp; omega) fun j h₁ h₂ => ?_
  simp only [List.getElem_append, List.getElem_ofFn, List.length_ofFn, List.getElem_cons,
    Function.comp_apply]
  split_ifs with h h'
  · rfl
  · exact congrArg c (Fin.ext (show j = (i : ℕ) by omega))
  · exact congrArg c (Fin.ext (show j = (i : ℕ) + 1 + (j - i - 1) by omega))

/-- A list given by a function without the value at one index is its two other parts. -/
theorem ofFn_succAbove_eq_append {α : Type*} {m : ℕ} (c : Fin (m + 1) → α) (i : Fin (m + 1)) :
    List.ofFn (c ∘ i.succAbove) = List.ofFn (c ∘ Fin.castLE i.isLt.le) ++
      List.ofFn (fun j : Fin (m + 1 - (i + 1)) => c ⟨i + 1 + j, by omega⟩) := by
  refine List.ext_getElem (by simp; omega) fun j h₁ h₂ => ?_
  simp only [List.getElem_append, List.getElem_ofFn, List.length_ofFn, Function.comp_apply]
  split_ifs with h
  · refine congrArg c ?_
    refine (Fin.succAbove_of_castSucc_lt _ _ ?_).trans rfl
    exact Fin.lt_def.2 h
  · refine congrArg c ((Fin.succAbove_of_le_castSucc _ _ ?_).trans ?_)
    · exact Fin.le_def.2 (le_of_not_gt h)
    · exact Fin.ext (show j + 1 = (i : ℕ) + 1 + (j - i) by omega)

/-- A sequence of positive length ends with a morphism. -/
theorem exists_eq_cons {C : Type*} [Category C] {x z : C} (p : Quiver.Path x z)
    (h : p.length ≠ 0) : ∃ (y : C) (q : Quiver.Path x y) (f : y ⟶ z), p = q.cons f := by
  cases p with
  | nil => exact absurd rfl h
  | cons q f => exact ⟨_, q, f, rfl⟩

variable {n : ℕ}

variable {k : ℕ}

/-- The box of a label of a collection. -/
def boxOfConfig {A X : Type} {s : A → X} (e : BoxMap.Config k s) (a : A) :
    Canon.LinkHomology.Box k :=
  ⟨e.lower a, e.upper a, e.lower_lt_upper a⟩

/-- The boxes of a collection lie in the unit box and are disjoint in each unit box. -/
def boxSpaceOfConfig {A X : Type} {s : A → X} (e : BoxMap.Config k s) :
    Canon.LinkHomology.BoxSpace k s :=
  ⟨boxOfConfig e, fun a p hp => by
    have h := e.subset_unit a (show p ∈ Set.Icc _ _ from ⟨fun i => (hp i).1, fun i => (hp i).2⟩)
    exact fun i => ⟨h.1 i, h.2 i⟩,
  fun a b h hs => by
    refine Set.disjoint_left.2 fun p hp hq => ?_
    exact Set.disjoint_left.1 (e.disjoint a b h hs)
      (show p ∈ Set.Icc _ _ from ⟨fun i => (hp i).1, fun i => (hp i).2⟩)
      ⟨fun i => (hq i).1, fun i => (hq i).2⟩⟩

/-- The passage from a collection to its family of boxes is continuous. -/
theorem continuous_boxSpaceOfConfig {A X : Type} {s : A → X} :
    Continuous (boxSpaceOfConfig : BoxMap.Config k s → Canon.LinkHomology.BoxSpace k s) := by
  rw [Canon.LinkHomology.BoxSpace.isInducing_box.continuous_iff]
  show Continuous fun (e : BoxMap.Config k s) (a : A) => boxOfConfig e a
  apply continuous_pi
  intro a
  rw [continuous_induced_rng]
  have h : Continuous fun e : BoxMap.Config k s => (e.lower, e.upper) := continuous_induced_dom
  exact ((continuous_apply (A := fun _ : A => Fin k → ℝ) a).comp h.fst).prodMk
    ((continuous_apply (A := fun _ : A => Fin k → ℝ) a).comp h.snd)

/-- The sequence of morphisms of the cube through the vertices of a chain. -/
def chainPath {u w : Fin n → Bool} {m : ℕ} {c : Fin m → Fin n → Bool}
    (hc : Canon.LinkHomology.IsChainBetween u c w) : Quiver.Path (⟨u⟩ : Cube n) ⟨w⟩ :=
  pathThrough (fun i => (⟨c i⟩ : Cube n)) (fun i j h => cubeArrow (hc.2.2.2 i j h).le)
    (fun i => cubeArrow (hc.2.1 i).le) (fun i => cubeArrow (hc.2.2.1 i).le)
    (cubeArrow hc.1.le)

/-- The sequence through a chain has one morphism more than the chain has inner vertices. -/
theorem length_chainPath {u w : Fin n → Bool} {m : ℕ} {c : Fin m → Fin n → Bool}
    (hc : Canon.LinkHomology.IsChainBetween u c w) : (chainPath hc).length = m + 1 :=
  length_pathThrough _ _ _ _ _

/-- The objects of the sequence through a chain. -/
theorem pathObjects_chainPath {u w : Fin n → Bool} {m : ℕ} {c : Fin m → Fin n → Bool}
    (hc : Canon.LinkHomology.IsChainBetween u c w) :
    pathObjects (chainPath hc) = ⟨w⟩ :: (List.ofFn fun i => (⟨c i⟩ : Cube n)).reverse :=
  pathObjects_pathThrough _ _ _ _ _

/-- The sequence through a chain is the sequence up to one of its vertices followed by the
sequence from there on. -/
theorem chainPath_eq_comp {u w : Fin n → Bool} {m : ℕ} {c : Fin m → Fin n → Bool}
    (hc : Canon.LinkHomology.IsChainBetween u c w) (i : Fin m) :
    chainPath hc = (chainPath (hc.before i)).comp (chainPath (hc.after i)) := by
  refine path_eq_of_objects_eq _ _ ?_
  rw [pathObjects_comp, pathObjects_chainPath, pathObjects_chainPath, pathObjects_chainPath,
    ofFn_eq_before_append_after (fun j => (⟨c j⟩ : Cube n)) i, List.reverse_append,
    List.reverse_cons]
  simp only [List.cons_append, List.append_assoc, List.nil_append, Function.comp_def]

namespace SpatialRefinement

variable {F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Cube n)) FiniteSet.{0}} {k : ℕ}
  (R : SpatialRefinement F k)

/-- The boxes of equal sequences at parameters that agree, moved to one correspondence, are
equal. -/
theorem relabel_boxes_congr {x y : Cube n} {p p' : Quiver.Path x y} (hp : p = p') {f : x ⟶ y}
    (h : composePath p = f) (h' : composePath p' = f) (s : Fin (p.length - 1) → I)
    (s' : Fin (p'.length - 1) → I) 
    (hs : ∀ (j : Fin (p.length - 1)) (j' : Fin (p'.length - 1)), (j : ℕ) = j' → s j = s' j') :
    relabel (castHom F h) (R.boxes p s) = relabel (castHom F h') (R.boxes p' s') := by
  subst hp
  exact congrArg (fun r => relabel (castHom F h) (R.boxes p r)) (funext fun j => hs j j rfl)

/-- The collection of boxes of the sequence through a chain, on the correspondence of its
ends. -/
def cubeBoxes {u w : Fin n → Bool} {m : ℕ} {c : Fin m → Fin n → Bool}
    (hc : Canon.LinkHomology.IsChainBetween u c w) (t : Fin m → I) :
    BoxMap.Config k (F.map (cubeArrow hc.1.le).toLoc).source :=
  relabel (castHom F (Subsingleton.elim (composePath (chainPath hc)) (cubeArrow hc.1.le)))
    (R.boxes (chainPath hc) fun j => t ⟨j, by have := j.2; have := length_chainPath hc; omega⟩)

/-- The collections of a chain depend continuously on the parameters. -/
theorem continuous_cubeBoxes {u w : Fin n → Bool} {m : ℕ} {c : Fin m → Fin n → Bool}
    (hc : Canon.LinkHomology.IsChainBetween u c w) : Continuous (R.cubeBoxes hc) :=
  (continuous_relabel _).comp ((R.boxes (chainPath hc)).continuous.comp
    (continuous_pi fun _ => continuous_apply _))

/-- Where a parameter is `1` the collection of a chain is that of the shorter chain. -/
theorem cubeBoxes_one {u w : Fin n → Bool} {m : ℕ} {c : Fin (m + 1) → Fin n → Bool}
    (hc : Canon.LinkHomology.IsChainBetween u c w) (i : Fin (m + 1)) (t : Fin (m + 1) → I)
    (ht : t i = 1) : R.cubeBoxes hc t = R.cubeBoxes (hc.removeNth i) (t ∘ i.succAbove) := by
  have hlb := length_chainPath (hc.before i)
  have hla := length_chainPath (hc.after i)
  obtain ⟨x, p, f, hp⟩ := exists_eq_cons (chainPath (hc.before i)) (by omega)
  obtain ⟨y, g, q, hq⟩ := exists_eq_toPath_comp (chainPath (hc.after i)) (by omega)
  have hpl : p.length = (i : ℕ) := by
    rw [hp, Quiver.Path.length_cons] at hlb
    omega
  let T : ℕ → I := fun j => if h : j < m + 1 then t ⟨j, h⟩ else 1
  have hwhole : chainPath hc = (p.cons f).comp (g.toPath.comp q) := by
    rw [chainPath_eq_comp hc i, hp, hq]
  have hshort : chainPath (hc.removeNth i) = (p.cons (f ≫ g)).comp q := by
    refine path_eq_of_objects_eq _ _ ?_
    have hb := pathObjects_chainPath (hc.before i)
    have ha := pathObjects_chainPath (hc.after i)
    rw [hp] at hb
    rw [hq, pathObjects_comp] at ha
    have hp' : pathObjects p =
        (List.ofFn fun j => (⟨(c ∘ Fin.castLE i.isLt.le) j⟩ : Cube n)).reverse :=
      (List.cons_eq_cons.1 hb).2
    rw [pathObjects_chainPath, pathObjects_comp]
    simp only [pathObjects, hp']
    rw [← List.singleton_append (x := y), ← List.append_assoc,
      show pathObjects q ++ [y] = _ from ha]
    rw [show (fun j => (⟨(c ∘ i.succAbove) j⟩ : Cube n)) = (fun j => ⟨c j⟩) ∘ i.succAbove from rfl,
      ofFn_succAbove_eq_append, List.reverse_append]
    rfl
  rw [cubeBoxes, cubeBoxes, R.relabel_boxes_congr hwhole _
      (Subsingleton.elim _ _) _ (fun j => T j) fun j j' hj => by
    have hj' : (j : ℕ) < m + 1 := by
      have := j.2
      have := length_chainPath hc
      omega
    show _ = dite _ _ _
    rw [dif_pos (hj ▸ hj')]
    exact congrArg t (Fin.ext hj),
    R.boxes_one p f g q T (by show dite _ _ _ = _; rw [dif_pos (by omega)]; exact
      (congrArg t (Fin.ext hpl)).trans ht),
    relabel_castHom_castHom]
  refine R.relabel_boxes_congr hshort.symm _ _ _ _ fun j j' hj => ?_
  have hj' : (j' : ℕ) < m := by
    have := j'.2
    have := length_chainPath (hc.removeNth i)
    omega
  show HomotopyCoherentDiagram.skip p.length T j = t (i.succAbove ⟨j', hj'⟩)
  by_cases hlt : (j' : ℕ) < i
  · rw [hj, hpl, HomotopyCoherentDiagram.skip, if_pos hlt,
      Fin.succAbove_of_castSucc_lt i ⟨j', hj'⟩ (Fin.lt_def.2 hlt)]
    exact dif_pos (by omega)
  · rw [hj, hpl, HomotopyCoherentDiagram.skip, if_neg hlt,
      Fin.succAbove_of_le_castSucc i ⟨j', hj'⟩ (Fin.le_def.2 (not_lt.1 hlt))]
    exact dif_pos (by omega)

/-- Where a parameter is `0` the collection of a chain is the composite of those of its two
halves. -/
theorem cubeBoxes_zero {u w : Fin n → Bool} {m : ℕ} {c : Fin m → Fin n → Bool}
    (hc : Canon.LinkHomology.IsChainBetween u c w) (i : Fin m) (t : Fin m → I) (ht : t i = 0) :
    R.cubeBoxes hc t =
      relabel (compHom F (cubeArrow (hc.before i).1.le) (cubeArrow (hc.after i).1.le)
          (cubeArrow hc.1.le) (Subsingleton.elim _ _))
        (boxComp (R.cubeBoxes (hc.after i) fun j => t ⟨i + 1 + j, by omega⟩)
          (R.cubeBoxes (hc.before i) (t ∘ Fin.castLE i.isLt.le))) := by
  have hlb := length_chainPath (hc.before i)
  have hla := length_chainPath (hc.after i)
  obtain ⟨x, p, f, hp⟩ := exists_eq_cons (chainPath (hc.before i)) (by omega)
  obtain ⟨y, g, q, hq⟩ := exists_eq_toPath_comp (chainPath (hc.after i)) (by omega)
  have hpl : p.length = (i : ℕ) := by
    rw [hp, Quiver.Path.length_cons] at hlb
    omega
  let T : ℕ → I := fun j => if h : j < m then t ⟨j, h⟩ else 1
  have hT : ∀ j (h : j < m), T j = t ⟨j, h⟩ := fun j h => dif_pos h
  have hbefore : R.cubeBoxes (hc.before i) (t ∘ Fin.castLE i.isLt.le) =
      relabel (castHom F (Subsingleton.elim (composePath (p.cons f)) _))
        (R.boxes (p.cons f) fun j => T j) :=
    R.relabel_boxes_congr hp _ _ _ _ fun j j' hj => by
      have := j.2
      rw [hT j' (by omega)]
      exact congrArg t (Fin.ext hj)
  have hafter : R.cubeBoxes (hc.after i) (fun j => t ⟨i + 1 + j, by omega⟩) =
      relabel (castHom F (Subsingleton.elim (composePath (g.toPath.comp q)) _))
        (R.boxes (g.toPath.comp q) fun j => T ((p.cons f).length + j)) :=
    R.relabel_boxes_congr hq _ _ _ _ fun j j' hj => by
      have := j.2
      rw [Quiver.Path.length_cons, hpl, hT _ (by omega)]
      exact congrArg t (Fin.ext (show (i : ℕ) + 1 + j = i + 1 + j' by omega))
  rw [hbefore, hafter, relabel_compHom_castHom_right, relabel_compHom_castHom_left, cubeBoxes,
    R.relabel_boxes_congr (show chainPath hc = (p.cons f).comp (g.toPath.comp q) by
        rw [chainPath_eq_comp hc i, hp, hq]) _
      (Subsingleton.elim _ _) _ (fun j => T j) fun j j' hj => by
      have := j.2
      have := length_chainPath hc
      rw [hT j' (by omega)]
      exact congrArg t (Fin.ext hj),
    R.boxes_zero p f g q T (by rw [hT _ (by omega)]; exact (congrArg t (Fin.ext hpl)).trans ht),
    relabel_castHom_compHom]

/-- The spatial refinement of the cube functor: the boxes of a chain are those of the sequence
through its vertices. -/
def toCubeRefinement : Canon.LinkHomology.SpatialRefinement (toCubeFunctor F) k where
  boxes hc := ⟨fun t => boxSpaceOfConfig (R.cubeBoxes hc t),
    continuous_boxSpaceOfConfig.comp (R.continuous_cubeBoxes hc)⟩
  boxes_one hc i t ht a :=
    congrArg (fun e => boxOfConfig e a) (R.cubeBoxes_one hc i t ht)
  boxes_zero {u w m c} hc i t ht a b hab := by
    have h := R.cubeBoxes_zero hc i t ht
    let e : BoxMap.Config k (F.map (cubeArrow (hc.before i).1.le).toLoc ≫
        F.map (cubeArrow (hc.after i).1.le).toLoc).source :=
      boxComp (R.cubeBoxes (hc.after i) fun j => t ⟨i + 1 + j, by omega⟩)
        (R.cubeBoxes (hc.before i) (t ∘ Fin.castLE i.isLt.le))
    let p : (F.map (cubeArrow (hc.before i).1.le).toLoc ≫
        F.map (cubeArrow (hc.after i).1.le).toLoc).carrier := ⟨(b, a), hab.symm⟩
    let η := compHom F (cubeArrow (hc.before i).1.le) (cubeArrow (hc.after i).1.le)
      (cubeArrow hc.1.le) (Subsingleton.elim _ _)
    refine (congrArg (fun e' => boxOfConfig e' _) h).trans ?_
    refine Canon.LinkHomology.Box.ext ?_ ?_
    · show (relabel η e).lower (η.toEquiv p) = _
      rw [relabel_lower η e p]
      rfl
    · show (relabel η e).upper (η.toEquiv p) = _
      rw [relabel_upper η e p]
      rfl

end SpatialRefinement

end Burnside
