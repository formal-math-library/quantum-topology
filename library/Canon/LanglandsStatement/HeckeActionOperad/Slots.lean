import Canon.LanglandsStatement.HeckeActionOperad.Positions

/-!
# The colours at the positions of a tuple of Hecke-action colours

A position of an object of the operad of Hecke actions is a colour of the factorisation part, a
scalar colour or the module.  Each has its labels with a relation of lying in one cluster, and a
map of operators carries the labels of a position to those of its image.

## Main definitions

* `LanglandsStatement.HeckeActionOperad.slotLabel`: the maps of labels.
-/

universe w

open CategoryTheory InfinityCat

namespace LanglandsStatement.HeckeActionOperad

variable {X Y Z : HeckeActionOperad.{w}}

/-- The number of labels at a position. -/
def Slot.labels : Slot X → ℕ
  | .colour a => (X.points.colour a).size + 1
  | .scalar _ => 0
  | .module => X.size

/-- Two labels at a position lie in one cluster: always, except at a colour with clusters. -/
def Slot.SameCluster : (s : Slot X) → Fin s.labels → Fin s.labels → Prop
  | .colour a => fun i j => (X.points.colour a).cluster i j
  | .scalar _ => fun _ _ => True
  | .module => fun _ _ => True

/-- The map of positions on their kinds. -/
def slotMap (f : X ⟶ Y) : Slot X → Option (Slot Y)
  | .colour a => if (f.act a).isSome then some .module else (f.points.index a).map .colour
  | .scalar i => (f.scalars i).map (Sum.elim (fun _ => .module) .scalar)
  | .module => some .module

/-- The map of positions takes a position to one of the kind given by `slotMap`. -/
lemma slot_positionsMap (f : X ⟶ Y) (p : Fin X.positions) :
    (positionsMap f p).map Y.slot = slotMap f (X.slot p) := by
  induction p using Fin.addCases with
  | left a =>
    rw [positionsMap, Fin.addCases_left, slot_castAdd]
    change _ = if (f.act a).isSome then some Slot.module else (f.points.index a).map Slot.colour
    split
    · rw [Option.map_some, slot_natAdd, Fin.lastCases_last]
    · rcases f.points.index a with _ | b
      · rfl
      · rw [Option.map_some, Option.map_some, Option.map_some, slot_castAdd]
  | right i =>
    rw [positionsMap, Fin.addCases_right, slot_natAdd]
    induction i using Fin.lastCases with
    | last =>
      rw [MarkedPos.keepMap, Fin.lastCases_last, Option.map_some, Option.map_some,
        slot_natAdd, Fin.lastCases_last, Fin.lastCases_last]
      rfl
    | cast j =>
      simp only [MarkedPos.keepMap, Fin.lastCases_castSucc, slotMap]
      rcases f.scalars j with _ | _ | l
      · rfl
      · exact congrArg some ((slot_natAdd _).trans Fin.lastCases_last)
      · exact congrArg some ((slot_natAdd _).trans (Fin.lastCases_castSucc _))

/-- The kind of the image of a position. -/
lemma slotMap_of_positionsMap (f : X ⟶ Y) {p : Fin X.positions} {q : Fin Y.positions}
    (h : positionsMap f p = some q) : slotMap f (X.slot p) = some (Y.slot q) := by
  rw [← slot_positionsMap, h, Option.map_some]

lemma slotMap_id (s : Slot X) : slotMap (𝟙 X) s = some s := by
  rcases s with a | i | _
  · rfl
  · rfl
  · rfl

/-- The labels of a position go to those of its image. -/
def slotLabel (f : X ⟶ Y) : (s : Slot X) → (t : Slot Y) → slotMap f s = some t →
    Fin s.labels → Fin t.labels
  | .colour a, .colour b, h => f.points.label a b (by
      simp only [slotMap] at h
      split at h
      · cases h
      · rcases hb : f.points.index a with _ | c <;> rw [hb] at h <;> cases h
        rfl)
  | .colour a, .scalar _, h => False.elim (by
      simp only [slotMap] at h
      split at h
      · cases h
      · rcases hb : f.points.index a with _ | c <;> rw [hb] at h <;> cases h)
  | .colour a, .module, h => (f.act a).get (by
      simp only [slotMap] at h
      split at h
      · assumption
      · rcases hb : f.points.index a with _ | c <;> rw [hb] at h <;> cases h)
  | .scalar _, _, _ => fun i => Fin.elim0 i
  | .module, .module, _ => f.label
  | .module, .colour _, h => nomatch h
  | .module, .scalar _, h => nomatch h

lemma slotLabel_congr (f : X ⟶ Y) {s : Slot X} {t : Slot Y} (h h' : slotMap f s = some t)
    (i : Fin s.labels) : slotLabel f s t h i = slotLabel f s t h' i :=
  rfl

lemma slotLabel_id (s : Slot X) (h : slotMap (𝟙 X) s = some s) (i : Fin s.labels) :
    slotLabel (𝟙 X) s s h i = i := by
  rcases s with a | j | _
  · rfl
  · exact Fin.elim0 i
  · rfl

lemma slotMap_comp (f : X ⟶ Y) (g : Y ⟶ Z) (s : Slot X) :
    slotMap (f ≫ g) s = (slotMap f s).bind (slotMap g) := by
  rcases s with a | i | _
  · simp only [slotMap]
    change (if (compAct f g a).isSome then _ else ((f.points.index a).bind g.points.index).map _) = _
    by_cases hf : (f.act a).isSome
    · rw [if_pos hf, if_pos ((isSome_compAct f g a).2 (Or.inl hf))]
      rfl
    · rw [if_neg hf]
      rcases hb : f.points.index a with _ | b
      · rw [if_neg]
        · rfl
        intro hc
        rcases (isSome_compAct f g a).1 hc with h | ⟨b, hb', -⟩
        · exact hf h
        · cases hb.symm.trans hb'
      · simp only [Option.map_some, Option.bind_some, slotMap]
        by_cases hg : (g.act b).isSome
        · rw [if_pos hg, if_pos ((isSome_compAct f g a).2 (Or.inr ⟨b, hb, hg⟩))]
        · rw [if_neg hg, if_neg]
          intro hc
          rcases (isSome_compAct f g a).1 hc with h | ⟨b', hb', h⟩
          · exact hf h
          · obtain rfl := Option.some_injective _ (hb'.symm.trans hb)
            exact hg h
  · change (MarkedPos.bind (f.scalars i) g.scalars).map _ = (Option.map _ (f.scalars i)).bind _
    rcases f.scalars i with _ | _ | l <;> rfl
  · rfl

/-- An image of a colour of the factorisation part comes from its map of positions. -/
lemma index_of_slotMap (f : X ⟶ Y) {a : Fin X.points.index.card} {b : Fin Y.points.index.card}
    (h : slotMap f (.colour a) = some (.colour b)) : f.points.index a = some b := by
  simp only [slotMap] at h
  split at h
  · cases h
  · rcases hb : f.points.index a with _ | c <;> rw [hb] at h <;> cases h
    rfl

/-- A colour goes to the module exactly when it acts. -/
lemma isSome_act_of_slotMap (f : X ⟶ Y) {a : Fin X.points.index.card}
    (h : slotMap f (.colour a) = some .module) : (f.act a).isSome := by
  simp only [slotMap] at h
  split at h
  · assumption
  · rcases hb : f.points.index a with _ | c <;> rw [hb] at h <;> cases h

/-- The maps of labels compose. -/
lemma slotLabel_comp (f : X ⟶ Y) (g : Y ⟶ Z) {s : Slot X} {t : Slot Y} {r : Slot Z}
    (hf : slotMap f s = some t) (hg : slotMap g t = some r) (h : slotMap (f ≫ g) s = some r)
    (i : Fin s.labels) :
    slotLabel (f ≫ g) s r h i = slotLabel g t r hg (slotLabel f s t hf i) := by
  rcases s with a | j | _
  · rcases t with b | l | _
    · have hb := index_of_slotMap f hf
      rcases r with c | l | _
      · exact FactorisationOperad.Hom.comp_label f.points g.points hb (index_of_slotMap g hg) i
      · exact False.elim (by
          simp only [slotMap] at hg
          split at hg
          · cases hg
          · rcases hc : g.points.index b with _ | c <;> rw [hc] at hg <;> cases hg)
      · have hgb := isSome_act_of_slotMap g hg
        change (compAct f g a).get _ i = (g.act b).get hgb (f.points.label a b hb i)
        refine congrFun (g := fun j => (g.act b).get hgb (f.points.label a b hb j))
          (Option.some_injective _ ((Option.some_get _).trans ?_)) i
        rw [compAct_of_index f g hb, ← congrArg (Option.map _) (Option.some_get hgb)]
        rfl
    · exact False.elim (by
        simp only [slotMap] at hf
        split at hf
        · cases hf
        · rcases hc : f.points.index a with _ | c <;> rw [hc] at hf <;> cases hf)
    · rcases r with c | l | _
      · exact nomatch hg
      · exact nomatch hg
      · have ha := isSome_act_of_slotMap f hf
        change (compAct f g a).get _ i = g.label ((f.act a).get ha i)
        refine congrFun (g := fun j => g.label ((f.act a).get ha j))
          (Option.some_injective _ ((Option.some_get _).trans ?_)) i
        rw [compAct_of_none f g (f.index_of_act a ha), ← congrArg (Option.map _) (Option.some_get ha)]
        rfl
  · exact Fin.elim0 i
  · rcases t with b | l | _
    · exact nomatch hf
    · exact nomatch hf
    · rcases r with c | l | _
      · exact nomatch hg
      · exact nomatch hg
      · rfl

/-- Labels of different clusters at the image come from different clusters. -/
lemma sameCluster_of_slotLabel (f : X ⟶ Y) {s : Slot X} {t : Slot Y} (h : slotMap f s = some t)
    (i j : Fin s.labels) (hij : t.SameCluster (slotLabel f s t h i) (slotLabel f s t h j)) :
    s.SameCluster i j := by
  rcases s with a | l | _
  · rcases t with b | l | _
    · exact f.points.reflects a b (index_of_slotMap f h) i j hij
    · exact False.elim (by
        simp only [slotMap] at h
        split at h
        · cases h
        · rcases hc : f.points.index a with _ | c <;> rw [hc] at h <;> cases h)
    · exact f.cluster_of_act a (isSome_act_of_slotMap f h) i j
  · trivial
  · trivial

end LanglandsStatement.HeckeActionOperad
