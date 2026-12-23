/-
The planar operation on dotted cobordisms carries the neck-cutting relation of a hole to the
neck-cutting relation of the result.
-/
import Canon.Lemmas.BarNatan.DottedPlanarMap
import Canon.Lemmas.BarNatan.DottedRelations
import Canon.Lemmas.BarNatan.LoopIso
import Canon.Lemmas.BarNatan.PlanarTubeMap

/-!
# The planar operation and neck cutting

Placing dotted cobordisms into the holes of a planar arc diagram is compatible with the
neck-cutting relation of `Cob³•/l`: when the dotted cobordism of one hole runs through the three
terms of a neck-cutting relation, a tube and the two pairs of disks of which one carries a dot,
each followed by one dotted cobordism `E`, the three results satisfy the neck-cutting relation
in `Cob3Dotl R k` (`BarNatan.ArcDiagram.homMk_dotMap_update_neck`).

## Outline

By the interchange law `BarNatan.ArcDiagram.dotMap_comp` the caps may be placed into the diagram
first.  Let the hole `i₀` have two new loops and the other holes none.

* A cap cobordism in the hole `i₀`, next to product cobordisms in the other holes, is glued to
  the cap cobordism of the result with its loops renamed: `BarNatan.ArcDiagram.map_capOn_const`
  for an annulus and `BarNatan.ArcDiagram.map_disksOn` for surfaces of arbitrary genera on the
  two new loops.  Both sides have the same components, named by
  `BarNatan.ArcDiagram.tubeMapLabel` (`BarNatan.ArcDiagram.mapGlue_tubeN_iff`), the same
  weights, and no closed component.
* Replacing every dot by `N` handles turns dotted disks into surfaces of genus `N` times the
  number of dots, so the dotted disks are glued to the dotted disks of the result
  (`BarNatan.ArcDiagram.dotMap_caps`), and the tube to the tube
  (`BarNatan.ArcDiagram.dotMap_neck`).
* The three results are therefore the tube and the two pairs of disks of the result, each
  followed by one and the same dotted cobordism, to which
  `BarNatan.Cob3Dotl.homMk_neck_comp` applies.
-/

namespace BarNatan

variable {k : ℕ}

namespace Cobordism

variable {n : ℕ}

/-- The name of a component of a cap cobordism, with the new loops named by their numbers. -/
def capName (O : Smoothing k) : Fin k ⊕ O.Loop ⊕ Fin n → Fin k ⊕ O.Loop ⊕ ℕ :=
  Sum.map id (Sum.map id Fin.val)

/-- Components of a cap cobordism with the same name are equal. -/
theorem capName_injective (O : Smoothing k) : Function.Injective (capName (n := n) O) :=
  Sum.map_injective.2 ⟨Function.injective_id,
    Sum.map_injective.2 ⟨Function.injective_id, Fin.val_injective⟩⟩

/-- The name of the component of a cap cobordism through a port is the name of its component in
`Cobordism.tubeN`, when the new loops are distributed in the same way among the surfaces. -/
theorem capName_capLabel (O : Smoothing k) (lab : Fin n → Fin n) (a b : ℕ)
    (hlab : ∀ j, (lab j).val = if j.val = b then a else j.val) (p : Port O (O.addLoops n)) :
    capName O (capLabel O lab p) = tubeNLabel O n a b p := by
  rcases p with c | l | l | j
  · rfl
  · rfl
  · rfl
  · exact congrArg Sum.inr (congrArg Sum.inr (hlab j))

/-- A cap cobordism has the components of `Cobordism.tubeN` when the new loops are distributed
in the same way among the surfaces. -/
theorem capOn_rel_iff_tubeN (O : Smoothing k) (lab : Fin n → Fin n) (g : Fin n → ℕ) (a b : ℕ)
    (hlab : ∀ j, (lab j).val = if j.val = b then a else j.val) (p p' : Port O (O.addLoops n)) :
    (capOn O lab g).rel.r p p' ↔ (tubeN O n a b).rel.r p p' := by
  change capLabel O lab p = capLabel O lab p' ↔ tubeNLabel O n a b p = tubeNLabel O n a b p'
  rw [← capName_capLabel O lab a b hlab, ← capName_capLabel O lab a b hlab,
    (capName_injective O).eq_iff]

/-- The cap cobordism with one surface of genus `0` on all the new loops has components of
weight `0` when there are two new loops, an annulus, or none. -/
theorem weight_capOn_const (O : Smoothing k) (hn : n = 2 ∨ n = 0) (p : Port O (O.addLoops n)) :
    (capOn O (fun j : Fin n => (⟨0, j.pos⟩ : Fin n)) fun _ => 0).weight p = 0 := by
  rcases capPort_cases p with ⟨i, rfl⟩ | ⟨l, rfl⟩ | ⟨l, rfl⟩ | ⟨j, rfl⟩
  · exact weight_capOn_inl O _ _ i
  · exact weight_capOn_inr_inl O _ _ l
  · rw [← weight_congr (capOn O (fun j : Fin n => (⟨0, j.pos⟩ : Fin n)) fun _ => 0)
      (p := Sum.inr (Sum.inl l)) (q := Sum.inr (Sum.inr (O.oldLoop n l))) rfl]
    exact weight_capOn_inr_inl O _ _ l
  · have hn2 : n = 2 := hn.resolve_right fun h => (Nat.ne_of_gt j.pos) h
    rw [weight_capOn_newLoop, Finset.filter_true_of_mem fun _ _ => rfl, Finset.card_univ,
      Fintype.card_fin, hn2]
    simp

/-- The weights of the components of the cobordism with a surface of genus `g j` on every new
loop `j`: `0` for a curtain and for a cylinder, and `1 - 2 * g j` for the surface on the new
loop `j`. -/
theorem weight_disksOn (O : Smoothing k) (g : Fin n → ℕ) (p : Port O (O.addLoops n)) :
    (disksOn O g).weight p =
      Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) fun j => 1 - 2 * (g j : ℤ))
        (capLabel O id p) := by
  rcases capPort_cases p with ⟨i, rfl⟩ | ⟨l, rfl⟩ | ⟨l, rfl⟩ | ⟨j, rfl⟩
  · exact weight_capOn_inl O _ _ i
  · exact weight_capOn_inr_inl O _ _ l
  · rw [← weight_congr (disksOn O g) (p := Sum.inr (Sum.inl l))
      (q := Sum.inr (Sum.inr (O.oldLoop n l))) rfl]
    exact weight_capOn_inr_inl O _ _ l
  · rw [weight_capOn_newLoop]
    have h1 : (Finset.univ.filter fun j' : Fin n => id j' = id j) = {j} := by
      ext j'
      simp
    rw [h1, Finset.card_singleton]
    simp only [id_eq, Nat.cast_one, capLabel_newLoop, Sum.elim_inr]
    ring

/-- With no new loop a cap cobordism is the product cobordism read to the smoothing with no
further loops, as `Cobordism.tubeN` is. -/
theorem capOn_zero (O : Smoothing k) (lab : Fin 0 → Fin 0) (g : Fin 0 → ℕ) (a b : ℕ) :
    capOn O lab g = tubeN O 0 a b := by
  refine ext' (capOn_rel_iff_tubeN O lab g a b fun j => j.elim0) (fun x => ?_) rfl
  rcases capPort_cases x with ⟨i, rfl⟩ | ⟨l, rfl⟩ | ⟨l, rfl⟩ | ⟨j, rfl⟩
  · rfl
  · rfl
  · rfl
  · exact j.elim0

end Cobordism

namespace ArcDiagram

variable {ι : Type} [Fintype ι] [DecidableEq ι] {ks : ι → ℕ}

/-- The components of a planar composition depend only on the components of the cobordisms in
the holes. -/
theorem mapGlue_congr (D : ArcDiagram ι ks k) {O O' : ∀ i, Smoothing (ks i)}
    (C C' : ∀ i, Cobordism (O i) (O' i)) (h : ∀ i p p', (C i).rel.r p p' ↔ (C' i).rel.r p p')
    (u v : D.MapVertex O O') : (D.mapGlue C).r u v ↔ (D.mapGlue C').r u v := by
  have key : ∀ (C C' : ∀ i, Cobordism (O i) (O' i)),
      (∀ i p p', (C i).rel.r p p' → (C' i).rel.r p p') → ∀ u v,
        (D.mapGlue C).r u v → (D.mapGlue C').r u v := by
    intro C C' h u v huv
    refine Relation.EqvGen.mono (fun a b hab => ?_) _ _ huv
    rcases hab with ⟨i, p, p', rfl, rfl, hp⟩ | hab
    · exact Or.inl ⟨i, p, p', rfl, rfl, h i p p' hp⟩
    · exact Or.inr hab
  exact ⟨key C C' (fun i p p' => (h i p p').1) u v, key C' C (fun i p p' => (h i p p').2) u v⟩

section Caps

variable (D : ArcDiagram ι ks k) (O : ∀ i, Smoothing (ks i)) (n : ι → ℕ) (i₀ : ι)

/-- When the hole `i₀` has two new loops and the other holes have none, the loops of the
smoothing `D.smoothing O` with two further loops are those of the smoothing obtained from the
`O i` with their new loops. -/
def capLoopEquiv (hn₀ : n i₀ = 2) (hn : ∀ i, i ≠ i₀ → n i = 0) :
    ((D.smoothing O).addLoops 2).Loop ≃ (D.smoothing fun i => (O i).addLoops (n i)).Loop where
  toFun
    | Sum.inl (Sum.inl l) => Sum.inl l
    | Sum.inl (Sum.inr (Sum.inl ⟨i, l⟩)) => Sum.inr (Sum.inl ⟨i, Sum.inl l⟩)
    | Sum.inl (Sum.inr (Sum.inr γ)) => Sum.inr (Sum.inr γ)
    | Sum.inr j => Sum.inr (Sum.inl ⟨i₀, Sum.inr (Fin.cast hn₀.symm j)⟩)
  invFun
    | Sum.inl l => Sum.inl (Sum.inl l)
    | Sum.inr (Sum.inl ⟨i, Sum.inl l⟩) => Sum.inl (Sum.inr (Sum.inl ⟨i, l⟩))
    | Sum.inr (Sum.inl ⟨_, Sum.inr j⟩) => Sum.inr ⟨j.val % 2, Nat.mod_lt _ (by decide)⟩
    | Sum.inr (Sum.inr γ) => Sum.inl (Sum.inr (Sum.inr γ))
  left_inv := by
    rintro ((l | ⟨i, l⟩ | γ) | j)
    · rfl
    · rfl
    · rfl
    · refine congrArg Sum.inr (Fin.ext ?_)
      change j.val % 2 = j.val
      exact Nat.mod_eq_of_lt j.isLt
  right_inv := by
    rintro (l | ⟨i, l | j⟩ | γ)
    · rfl
    · rfl
    · by_cases hi : i = i₀
      · subst hi
        refine congrArg Sum.inr (congrArg Sum.inl ?_)
        refine congrArg (Sigma.mk i) (congrArg Sum.inr (Fin.ext ?_))
        change j.val % 2 = j.val
        exact Nat.mod_eq_of_lt (lt_of_lt_of_eq j.isLt hn₀)
      · exact (Fin.elim0 (hn i hi ▸ j))
    · rfl

/-- The renaming of loops `capLoopEquiv`, as a renaming of smoothings. -/
def capIso (hn₀ : n i₀ = 2) (hn : ∀ i, i ≠ i₀ → n i = 0) :
    ((D.smoothing O).addLoops 2).Iso (D.smoothing fun i => (O i).addLoops (n i)) :=
  ⟨fun _ => rfl, D.capLoopEquiv O n i₀ hn₀ hn⟩

variable {O}

/-- A chosen port on the component with a given name of the surface obtained by placing caps
into the hole `i₀` of `D`: the vertical line over a boundary point, a loop of the bottom, or a
new loop of the top. -/
def capMapRep (hn₀ : n i₀ = 2) : Fin k ⊕ D.SmoothingLoop O ⊕ ℕ →
    Port (D.smoothing O) (D.smoothing fun i => (O i).addLoops (n i))
  | Sum.inl q => Sum.inl q
  | Sum.inr (Sum.inl l) => Sum.inr (Sum.inl l)
  | Sum.inr (Sum.inr m) => Sum.inr (Sum.inr (Sum.inr (Sum.inl
      ⟨i₀, Sum.inr ⟨m % 2, lt_of_lt_of_eq (Nat.mod_lt m (by decide)) hn₀.symm⟩⟩)))

/-- Every port of the surface obtained by placing caps into the hole `i₀` of `D`, which has two
new loops, lies on the component of the chosen port with its name. -/
theorem mapGlue_tubeN_capMapRep (hn₀ : n i₀ = 2) (hn : ∀ i, i ≠ i₀ → n i = 0) (a b : ℕ)
    (ha : a < 2) (x : Port (D.smoothing O) (D.smoothing fun i => (O i).addLoops (n i))) :
    (D.mapGlue fun i => Cobordism.tubeN (O i) (n i) a b).r (D.outPort _ _ x)
      (D.outPort _ _ (D.capMapRep n i₀ hn₀ (D.tubeMapLabel O n a b x))) := by
  rcases x with q | l | l | ⟨i, l | j⟩ | γ
  · change (D.mapGlue _).r (D.outPort _ _ (Sum.inl q))
      (D.outPort _ _ (Sum.inl (min q ((D.smoothing O).pair q))))
    rcases min_choice q ((D.smoothing O).pair q) with h | h
    · exact h.symm ▸ (D.mapGlue _).refl _
    · rw [h]
      exact (D.map fun i => Cobordism.tubeN (O i) (n i) a b).rel_pair q
  · exact (D.mapGlue _).refl _
  · exact Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _
      (Or.inr (Or.inr (Or.inl ⟨l, rfl, rfl⟩))))
  · refine Relation.EqvGen.trans _ (D.holePort _ _ i (Sum.inr (Sum.inr (Sum.inl l)))) _
      (Relation.EqvGen.rel _ _
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, Sum.inl l, rfl, rfl⟩))))))
      (Relation.EqvGen.trans _ (D.holePort _ _ i (Sum.inr (Sum.inl l))) _
        (Relation.EqvGen.rel _ _ (Or.inl ⟨i, Sum.inr (Sum.inr (Sum.inl l)), Sum.inr (Sum.inl l),
          rfl, rfl, rfl⟩))
        (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _
          (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, l, rfl, rfl⟩)))))))
  · by_cases hi : i = i₀
    · subst hi
      have hj : j.val < 2 := lt_of_lt_of_eq j.isLt hn₀
      refine Relation.EqvGen.trans _ (D.holePort _ _ i (Sum.inr (Sum.inr (Sum.inr j)))) _
        (Relation.EqvGen.rel _ _
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, Sum.inr j, rfl, rfl⟩))))))
        (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ (Or.inl ⟨i, _, _, rfl, rfl, ?_⟩))
          (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _
            (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, Sum.inr
              ⟨(if j.val = b then a else j.val) % 2,
                lt_of_lt_of_eq (Nat.mod_lt _ (by decide)) hn₀.symm⟩, rfl, rfl⟩))))))))
      refine congrArg Sum.inr (congrArg Sum.inr ?_)
      change (if j.val = b then a else j.val) =
        if (if j.val = b then a else j.val) % 2 = b then a else (if j.val = b then a else j.val) % 2
      split_ifs <;> omega
    · exact (Fin.elim0 (hn i hi ▸ j))
  · obtain ⟨z, hz⟩ := Quotient.exists_rep γ.1
    exact Relation.EqvGen.trans _ (D.seamVertex _ _ z) _
      (Relation.EqvGen.rel _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inl ⟨γ, z, hz, rfl, rfl⟩))))))))
      (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨γ, z, hz, rfl, rfl⟩))))))))

/-- Two ports lie on one component of the surface obtained by placing caps into the hole `i₀` of
`D`, which has two new loops, exactly when they have the same name. -/
theorem mapGlue_tubeN_iff (hO : ∀ q, (D.smoothing O).pair q = D.smoothingPair O q)
    (hn₀ : n i₀ = 2) (hn : ∀ i, i ≠ i₀ → n i = 0) (a b : ℕ) (ha : a < 2)
    (x y : Port (D.smoothing O) (D.smoothing fun i => (O i).addLoops (n i))) :
    (D.mapGlue fun i => Cobordism.tubeN (O i) (n i) a b).r (D.outPort _ _ x)
      (D.outPort _ _ y) ↔ D.tubeMapLabel O n a b x = D.tubeMapLabel O n a b y := by
  refine ⟨tubeMapLabel_eq_of_mapGlue D hO n a b, fun h => ?_⟩
  have h1 := D.mapGlue_tubeN_capMapRep n i₀ hn₀ hn a b ha x
  rw [h] at h1
  exact (D.mapGlue _).trans h1 ((D.mapGlue _).symm (D.mapGlue_tubeN_capMapRep n i₀ hn₀ hn a b ha y))

/-- The name of a port of the planar composition is the name, in the cap cobordism of
`D.smoothing O`, of the port that it is a copy of. -/
theorem capName_capLabel_portEquiv_symm (hn₀ : n i₀ = 2) (hn : ∀ i, i ≠ i₀ → n i = 0) (a b : ℕ)
    (lab : Fin 2 → Fin 2) (hlab : ∀ j, (lab j).val = if j.val = b then a else j.val)
    (x : Port (D.smoothing O) (D.smoothing fun i => (O i).addLoops (n i))) :
    Cobordism.capName (D.smoothing O) (Cobordism.capLabel (D.smoothing O) lab
      ((portEquiv (Smoothing.Iso.refl (D.smoothing O))
        (D.capIso O n i₀ hn₀ hn)).symm x)) = D.tubeMapLabel O n a b x := by
  rcases x with q | l | l | ⟨i, l | j⟩ | γ
  · rfl
  · rfl
  · rfl
  · rfl
  · by_cases hi : i = i₀
    · subst hi
      have hj : j.val < 2 := lt_of_lt_of_eq j.isLt hn₀
      refine congrArg Sum.inr (congrArg Sum.inr ?_)
      rw [hlab]
      change (if j.val % 2 = b then a else j.val % 2) = _
      rw [Nat.mod_eq_of_lt hj]
    · exact (Fin.elim0 (hn i hi ▸ j))
  · rfl

/-- **An annulus placed into a hole.**  Let the hole `i₀` of a planar arc diagram `D` have two
new loops and the other holes none.  Placing into every hole the product cobordism together
with one surface of genus `0` on the new loops, an annulus in the hole `i₀`, gives the product
cobordism of `D.smoothing O` together with an annulus on its two new loops, up to the renaming
of the loops. -/
theorem map_capOn_const (hD : D.IsDrawable) (hn₀ : n i₀ = 2) (hn : ∀ i, i ≠ i₀ → n i = 0) :
    D.map (fun i => Cobordism.capOn (O i) (fun j : Fin (n i) => (⟨0, j.pos⟩ : Fin (n i)))
        fun _ => 0) =
      (Cobordism.capOn (D.smoothing O) (fun j : Fin 2 => (⟨0, j.pos⟩ : Fin 2))
        fun _ => 0).transport (Smoothing.Iso.refl _) (D.capIso O n i₀ hn₀ hn) := by
  obtain ⟨t, ht⟩ := hD.exists_isCheckerboard fun i => (O i).even
  have hn' : ∀ i, n i = 2 ∨ n i = 0 := fun i => by
    by_cases hi : i = i₀
    · exact Or.inl (hi ▸ hn₀)
    · exact Or.inr (hn i hi)
  have hlab : ∀ i (j : Fin (n i)), ((⟨0, j.pos⟩ : Fin (n i)) : ℕ) =
      if j.val = 1 then 0 else j.val := fun i j => by
    have hj : j.val < 2 := by
      rcases hn' i with h | h
      · exact lt_of_lt_of_eq j.isLt h
      · exact (Fin.elim0 (h ▸ j))
    change 0 = if j.val = 1 then 0 else j.val
    split_ifs <;> omega
  have hlab2 : ∀ j : Fin 2, ((⟨0, j.pos⟩ : Fin 2) : ℕ) = if j.val = 1 then 0 else j.val := by
    decide
  refine Cobordism.eq_transport_of_weight _ _ _ _ (fun x y => ?_) (fun x => ?_) ?_
  · have h1 := D.mapGlue_congr _ (fun i => Cobordism.tubeN (O i) (n i) 0 1)
      (fun i p p' => Cobordism.capOn_rel_iff_tubeN (O i) _ (fun _ => 0) 0 1 (hlab i) p p')
      (D.outPort _ _ x) (D.outPort _ _ y)
    refine h1.trans ((D.mapGlue_tubeN_iff n i₀ (hD.smoothing_pair O) hn₀ hn 0 1
      (by decide) x y).trans ?_)
    have hx := D.capName_capLabel_portEquiv_symm n i₀ hn₀ hn 0 1 _ hlab2 x
    have hy := D.capName_capLabel_portEquiv_symm n i₀ hn₀ hn 0 1 _ hlab2 y
    exact ⟨fun h => Cobordism.capName_injective _ (hx.trans (h.trans hy.symm)),
      fun h => hx.symm.trans ((congrArg (Cobordism.capName _) h).trans hy)⟩
  · rw [D.weight_map t ht (hD.smoothing_pair O) (hD.smoothing_pair _),
      Cobordism.weight_capOn_const _ (Or.inl rfl)]
    unfold mapWeight
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun r hr => ?_
    obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 hr
    rw [Cobordism.partWeight_cls]
    exact Cobordism.weight_capOn_const _ (hn' i) p
  · exact Finset.sum_eq_zero fun i _ => rfl

/-- **Surfaces on the new loops placed into a hole.**  Let the hole `i₀` of a planar arc diagram
`D` have two new loops and the other holes none.  Placing into every hole the product cobordism
together with a surface of genus `g j` on the new loop number `j` gives the product cobordism
of `D.smoothing O` together with a surface of genus `g j` on its new loop number `j`, up to the
renaming of the loops. -/
theorem map_disksOn (hD : D.IsDrawable) (hn₀ : n i₀ = 2) (hn : ∀ i, i ≠ i₀ → n i = 0)
    (g : ℕ → ℕ) :
    D.map (fun i => Cobordism.disksOn (O i) fun j : Fin (n i) => g j.val) =
      (Cobordism.disksOn (D.smoothing O) fun j : Fin 2 => g j.val).transport
        (Smoothing.Iso.refl _) (D.capIso O n i₀ hn₀ hn) := by
  obtain ⟨t, ht⟩ := hD.exists_isCheckerboard fun i => (O i).even
  have hlab : ∀ (m : ℕ) (j : Fin m), (id j : Fin m).val = if j.val = 0 then 0 else j.val :=
    fun m j => by
      change j.val = if j.val = 0 then 0 else j.val
      split_ifs with h
      · exact h
      · rfl
  have hglue : ∀ u v, (D.mapGlue fun i => Cobordism.disksOn (O i) fun j : Fin (n i) => g j.val).r
      u v ↔ (D.mapGlue fun i => Cobordism.tubeN (O i) (n i) 0 0).r u v :=
    D.mapGlue_congr _ _ fun i p p' => Cobordism.capOn_rel_iff_tubeN (O i) id _ 0 0 (hlab _) p p'
  have hiff := D.mapGlue_tubeN_iff n i₀ (hD.smoothing_pair O) hn₀ hn 0 0 (by decide)
  have hname := D.capName_capLabel_portEquiv_symm (O := O) n i₀ hn₀ hn 0 0 id (hlab 2)
  refine Cobordism.eq_transport_of_weight _ _ _ _ (fun x y => ?_) (fun x => ?_) ?_
  · refine (hglue _ _).trans ((hiff x y).trans ?_)
    exact ⟨fun h => Cobordism.capName_injective _ ((hname x).trans (h.trans (hname y).symm)),
      fun h => (hname x).symm.trans ((congrArg (Cobordism.capName _) h).trans (hname y))⟩
  · have hL : D.mapWeight (fun i => Cobordism.disksOn (O i) fun j : Fin (n i) => g j.val)
        (D.mapCls (fun i => Cobordism.disksOn (O i) fun j : Fin (n i) => g j.val)
          (D.outPort _ _ x)) =
        ∑ i, ∑ j ∈ Finset.univ.filter (fun j : Fin (n i) =>
          Cobordism.capName (D.smoothing O) (Cobordism.capLabel (D.smoothing O) id
            ((portEquiv (Smoothing.Iso.refl (D.smoothing O))
              (D.capIso O n i₀ hn₀ hn)).symm x)) = Sum.inr (Sum.inr j.val)),
          (1 - 2 * (g j.val : ℤ)) := by
      unfold mapWeight
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Cobordism.sum_partWeight_disksOn]
      refine Finset.sum_congr (Finset.filter_congr fun j _ => ?_) fun _ _ => rfl
      rw [Finset.mem_filter, and_iff_right (Finset.mem_univ _), D.mem_mapCls]
      have hadj : (D.mapGlue fun i => Cobordism.disksOn (O i) fun j : Fin (n i) => g j.val).r
          (D.outPort _ _ (Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨i, Sum.inr j⟩)))))
          (D.holePort _ _ i (Sum.inr (Sum.inr (Sum.inr j)))) :=
        Relation.EqvGen.rel _ _
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, Sum.inr j, rfl, rfl⟩)))))
      have hτ : D.tubeMapLabel O n 0 0 (Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨i, Sum.inr j⟩)))) =
          Sum.inr (Sum.inr j.val) :=
        congrArg Sum.inr (congrArg Sum.inr (hlab _ j).symm)
      constructor
      · intro h
        exact (hname x).trans (((hiff _ _).1 ((hglue _ _).1
          ((D.mapGlue _).trans h ((D.mapGlue _).symm hadj)))).trans hτ)
      · intro h
        exact (D.mapGlue _).trans ((hglue _ _).2 ((hiff _ _).2
          (((hname x).symm.trans h).trans hτ.symm))) hadj
    rw [D.weight_map t ht (hD.smoothing_pair O) (hD.smoothing_pair _), hL,
      Cobordism.weight_disksOn]
    generalize (portEquiv (Smoothing.Iso.refl (D.smoothing O)) (D.capIso O n i₀ hn₀ hn)).symm x = p
    rcases Cobordism.capPort_cases p with ⟨q, rfl⟩ | ⟨l, rfl⟩ | ⟨l, rfl⟩ | ⟨j₂, rfl⟩
    · exact Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j hj =>
        absurd (Finset.mem_filter.1 hj).2 Sum.inl_ne_inr
    · exact Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j hj =>
        absurd (Sum.inr_injective (Finset.mem_filter.1 hj).2) Sum.inl_ne_inr
    · exact Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j hj =>
        absurd (Sum.inr_injective (Finset.mem_filter.1 hj).2) Sum.inl_ne_inr
    · rw [Finset.sum_eq_single i₀ (fun i _ hi => Finset.sum_eq_zero fun j _ =>
        (Fin.elim0 (hn i hi ▸ j))) (fun h => absurd (Finset.mem_univ i₀) h)]
      have hj₂ : j₂.val < n i₀ := lt_of_lt_of_eq j₂.isLt hn₀.symm
      refine Eq.trans (Finset.sum_eq_single_of_mem (⟨j₂.val, hj₂⟩ : Fin (n i₀)) ?_ ?_) ?_
      · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩
      · exact fun j hj hne => absurd (Fin.ext
          (Sum.inr_injective (Sum.inr_injective (Finset.mem_filter.1 hj).2)).symm) hne
      · rfl
  · exact Finset.sum_eq_zero fun i _ => rfl

/-- **A tube placed into a hole.**  Let the hole `i₀` of a planar arc diagram `D` have two new
loops and the other holes none.  Placing into every hole the product cobordism together with
one surface of genus `0` on the new loops, a tube in the hole `i₀`, gives the tube of
`D.smoothing O` followed by the renaming of the loops. -/
theorem dotMap_neck (hD : D.IsDrawable) (hn₀ : n i₀ = 2) (hn : ∀ i, i ≠ i₀ → n i = 0) :
    D.dotMap (fun i => DottedCobordism.ofCobordism
        (Cobordism.capOn (O i) (fun j : Fin (n i) => (⟨0, j.pos⟩ : Fin (n i))) fun _ => 0)) =
      (DottedCobordism.neck (D.smoothing O)).comp
        (DottedCobordism.ofCobordism (Cobordism.ofIso (D.capIso O n i₀ hn₀ hn))) := by
  rw [D.dotMap_ofCobordism, D.map_capOn_const n i₀ hD hn₀ hn, ← Cobordism.comp_ofIso,
    DottedCobordism.ofCobordism_comp]
  rfl

/-- **Dotted disks placed into a hole.**  Let the hole `i₀` of a planar arc diagram `D` have two
new loops and the other holes none.  Placing into every hole the product cobordism together
with a disk with `d j` dots on the new loop number `j` gives the dotted disks of `D.smoothing O`
with `d 0` and `d 1` dots, followed by the renaming of the loops. -/
theorem dotMap_caps (hD : D.IsDrawable) (hn₀ : n i₀ = 2) (hn : ∀ i, i ≠ i₀ → n i = 0)
    (d : ℕ → ℕ) :
    D.dotMap (fun i => DottedCobordism.caps (O i) fun j : Fin (n i) => d j.val) =
      (DottedCobordism.caps (D.smoothing O) ![d 0, d 1]).comp
        (DottedCobordism.ofCobordism (Cobordism.ofIso (D.capIso O n i₀ hn₀ hn))) := by
  refine DottedCobordism.eq_of_weigh_eq fun N => ?_
  have h1 : (fun i => (DottedCobordism.caps (O i) fun j : Fin (n i) => d j.val).weigh N) =
      fun i => Cobordism.disksOn (O i) fun j : Fin (n i) => N * d j.val :=
    funext fun i => DottedCobordism.weigh_caps N (O i) _
  have h2 : (fun j : Fin 2 => N * ![d 0, d 1] j) = fun j : Fin 2 => N * d j.val := by
    funext j
    fin_cases j <;> rfl
  rw [D.weigh_dotMap hD, DottedCobordism.weigh_comp, DottedCobordism.weigh_ofCobordism,
    DottedCobordism.weigh_caps, Cobordism.comp_ofIso, h1, h2]
  exact D.map_disksOn n i₀ hD hn₀ hn fun m => N * d m

end Caps

section Neck

variable {O O' : ∀ i, Smoothing (ks i)}

omit [Fintype ι] in
/-- The dotted cobordisms that a term of the neck-cutting relation of the hole `i₀` places into
the holes, a tube or two dotted disks followed by `E` in the hole `i₀` and `c i` in the other
holes, all begin with the caps of their hole, followed by a dotted cobordism that does not
depend on the caps, when the hole `i₀` has two new loops and the other holes have none. -/
theorem exists_comp_caps_eq (c : ∀ i, DottedCobordism (O i) (O' i)) (i₀ : ι)
    (E : DottedCobordism ((O i₀).addLoops 2) (O' i₀)) (n : ι → ℕ) (hn₀ : n i₀ = 2)
    (hn : ∀ i, i ≠ i₀ → n i = 0) (i : ι) :
    ∃ F : DottedCobordism ((O i).addLoops (n i)) (O' i),
      (DottedCobordism.ofCobordism (Cobordism.capOn (O i)
          (fun j : Fin (n i) => (⟨0, j.pos⟩ : Fin (n i))) fun _ => 0)).comp F =
        Function.update c i₀ ((DottedCobordism.neck (O i₀)).comp E) i ∧
      ∀ d : ℕ → ℕ, (DottedCobordism.caps (O i) fun j : Fin (n i) => d j.val).comp F =
        Function.update c i₀ ((DottedCobordism.caps (O i₀) ![d 0, d 1]).comp E) i := by
  by_cases h : i = i₀
  · subst h
    have key : ∀ m : ℕ, m = 2 → ∃ F : DottedCobordism ((O i).addLoops m) (O' i),
        (DottedCobordism.ofCobordism (Cobordism.capOn (O i)
            (fun j : Fin m => (⟨0, j.pos⟩ : Fin m)) fun _ => 0)).comp F =
          (DottedCobordism.neck (O i)).comp E ∧
        ∀ d : ℕ → ℕ, (DottedCobordism.caps (O i) fun j : Fin m => d j.val).comp F =
          (DottedCobordism.caps (O i) ![d 0, d 1]).comp E := by
      intro m hm
      subst hm
      refine ⟨E, rfl, fun d => ?_⟩
      have hd : (fun j : Fin 2 => d j.val) = ![d 0, d 1] := by
        funext j
        fin_cases j <;> rfl
      rw [hd]
    obtain ⟨F, hF1, hF2⟩ := key (n i) hn₀
    exact ⟨F, by rw [Function.update_self, hF1], fun d => by rw [Function.update_self, hF2]⟩
  · have key : ∀ m : ℕ, m = 0 → ∃ F : DottedCobordism ((O i).addLoops m) (O' i),
        (DottedCobordism.ofCobordism (Cobordism.capOn (O i)
            (fun j : Fin m => (⟨0, j.pos⟩ : Fin m)) fun _ => 0)).comp F = c i ∧
        ∀ d : ℕ → ℕ, (DottedCobordism.caps (O i) fun j : Fin m => d j.val).comp F = c i := by
      intro m hm
      subst hm
      have h0 : (DottedCobordism.ofCobordism (Cobordism.tubeN (O i) 0 0 0)).comp
          ((DottedCobordism.ofCobordism (Cobordism.dropLoops (O i))).comp (c i)) = c i := by
        rw [← DottedCobordism.comp_assoc, ← DottedCobordism.ofCobordism_comp,
          Cobordism.tubeN_zero_comp_dropLoops]
        exact DottedCobordism.id_comp (c i)
      refine ⟨(DottedCobordism.ofCobordism (Cobordism.dropLoops (O i))).comp (c i), ?_,
        fun d => ?_⟩
      · rw [Cobordism.capOn_zero (O i) _ _ 0 0]
        exact h0
      · have hcaps : DottedCobordism.caps (O i) (fun j : Fin 0 => d j.val) =
            DottedCobordism.ofCobordism (Cobordism.tubeN (O i) 0 0 0) := by
          refine DottedCobordism.ext' (Cobordism.capOn_rel_iff_tubeN (O i) id (fun _ => 0) 0 0
            fun j => j.elim0) (fun _ => rfl) (fun x => ?_) rfl
          rcases Cobordism.capPort_cases x with ⟨q, rfl⟩ | ⟨l, rfl⟩ | ⟨l, rfl⟩ | ⟨j, rfl⟩
          · rfl
          · rfl
          · rfl
          · exact j.elim0
        rw [hcaps]
        exact h0
    obtain ⟨F, hF1, hF2⟩ := key (n i) (hn i h)
    exact ⟨F, by rw [Function.update_of_ne h, hF1], fun d => by
      rw [Function.update_of_ne h, hF2]⟩

/-- **The planar operation respects neck cutting.**  In a planar arc diagram, placing the three
terms of a neck-cutting relation into the hole `i₀`, next to fixed dotted cobordisms `c i` in
the other holes, gives three dotted cobordisms that are related by neck cutting in
`Cob3Dotl R k`: the one glued from the tube is the sum of the two glued from the disks of which
one carries a dot. -/
theorem homMk_dotMap_update_neck (R : Type) [CommRing R] (D : ArcDiagram ι ks k)
    (hD : D.IsDrawable) (i₀ : ι) (c : ∀ i, DottedCobordism (O i) (O' i))
    (E : DottedCobordism ((O i₀).addLoops 2) (O' i₀)) :
    Cob3Dotl.homMk R (D.dotMap
        (Function.update c i₀ ((DottedCobordism.neck (O i₀)).comp E))) =
      Cob3Dotl.homMk R (D.dotMap
          (Function.update c i₀ ((DottedCobordism.caps (O i₀) ![1, 0]).comp E))) +
        Cob3Dotl.homMk R (D.dotMap
          (Function.update c i₀ ((DottedCobordism.caps (O i₀) ![0, 1]).comp E))) := by
  have hn₀ : (fun i => if i = i₀ then 2 else 0 : ι → ℕ) i₀ = 2 := if_pos rfl
  have hn : ∀ i, i ≠ i₀ → (fun i => if i = i₀ then 2 else 0 : ι → ℕ) i = 0 := fun i hi =>
    if_neg hi
  choose F hF1 hF2 using exists_comp_caps_eq c i₀ E _ hn₀ hn
  have key1 : D.dotMap (Function.update c i₀ ((DottedCobordism.neck (O i₀)).comp E)) =
      (DottedCobordism.neck (D.smoothing O)).comp
        ((DottedCobordism.ofCobordism (Cobordism.ofIso (D.capIso O _ i₀ hn₀ hn))).comp
          (D.dotMap F)) := by
    rw [← DottedCobordism.comp_assoc, ← D.dotMap_neck _ i₀ hD hn₀ hn, ← D.dotMap_comp hD]
    exact congrArg D.dotMap (funext fun i => (hF1 i).symm)
  have key2 : ∀ d : ℕ → ℕ,
      D.dotMap (Function.update c i₀ ((DottedCobordism.caps (O i₀) ![d 0, d 1]).comp E)) =
        (DottedCobordism.caps (D.smoothing O) ![d 0, d 1]).comp
          ((DottedCobordism.ofCobordism (Cobordism.ofIso (D.capIso O _ i₀ hn₀ hn))).comp
            (D.dotMap F)) := by
    intro d
    rw [← DottedCobordism.comp_assoc, ← D.dotMap_caps _ i₀ hD hn₀ hn d, ← D.dotMap_comp hD]
    exact congrArg D.dotMap (funext fun i => (hF2 i d).symm)
  exact (congrArg (Cob3Dotl.homMk R) key1).trans ((Cob3Dotl.homMk_neck_comp R _).trans
    (congrArg₂ (· + ·) (congrArg (Cob3Dotl.homMk R) (key2 fun m => if m = 0 then 1 else 0).symm)
      (congrArg (Cob3Dotl.homMk R) (key2 fun m => if m = 0 then 0 else 1).symm)))

end Neck

end ArcDiagram

end BarNatan
