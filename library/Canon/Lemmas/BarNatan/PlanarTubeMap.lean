/-
A tube placed into a hole of an arc diagram.
-/
import Canon.Lemmas.BarNatan.PlanarTube

/-!
# A tube placed into a hole of an arc diagram

Placing the cobordism `Cobordism.tubeN (O i₀) 4 a b`, a tube joining two of four new loops next
to two disks, into the hole `i₀` of an arc diagram `D`, and product cobordisms into the other
holes, gives the tube `Cobordism.tube (D.smoothing O) a b` of the composed smoothing followed by
the renaming `D.tubeRelabel O n` of the loops (`BarNatan.ArcDiagram.map_tubeN`).

## Outline

Both cobordisms have genus `0`, no closed component, and the same components: two ports lie on
one component exactly when they have the same name `BarNatan.ArcDiagram.tubeMapLabel`.

* For the planar composition, every place of the glued surface lies on a curve of the composed
  smoothing or on a new loop (`BarNatan.ArcDiagram.tubeMapCurve`), which adjacent places share;
  conversely every port is joined to a chosen port with its name
  (`BarNatan.ArcDiagram.mapGlue_tubeN_tubeMapRep`).
* For the composite, the ports of the stack are named by `BarNatan.ArcDiagram.tubeMidLabel`.
* All pieces have weight at least `0`, and a component with two boundary points on a circle, with
  two boundary loops, or with a disk and a boundary loop has genus `0`.
-/

namespace BarNatan

variable {k : ℕ}

namespace ArcDiagram

variable {ι : Type} [Fintype ι] [DecidableEq ι] {ks : ι → ℕ}

section Label

/-- The name of the component, of a tube placed into a hole of `D`, through a loop of the bottom
or of the top: the loop of `D.smoothing O` it is a copy of, or the number of a new loop, where
the new loop number `b` is given the number `a`. -/
def tubeMapLoopLabel (D : ArcDiagram ι ks k) (O : ∀ i, Smoothing (ks i)) (n : ι → ℕ) (a b : ℕ) :
    (D.smoothing O).Loop ⊕ (D.smoothing fun i => (O i).addLoops (n i)).Loop →
      D.SmoothingLoop O ⊕ ℕ
  | Sum.inl l => Sum.inl l
  | Sum.inr (Sum.inl l) => Sum.inl (Sum.inl l)
  | Sum.inr (Sum.inr (Sum.inl ⟨i, Sum.inl l⟩)) => Sum.inl (Sum.inr (Sum.inl ⟨i, l⟩))
  | Sum.inr (Sum.inr (Sum.inl ⟨_, Sum.inr j⟩)) => Sum.inr (if j.val = b then a else j.val)
  | Sum.inr (Sum.inr (Sum.inr γ)) => Sum.inl (Sum.inr (Sum.inr γ))

/-- The name of the component, of a tube placed into a hole of `D`, through a port: the first
end of the arc at a boundary point, and the name of a loop. -/
def tubeMapLabel (D : ArcDiagram ι ks k) (O : ∀ i, Smoothing (ks i)) (n : ι → ℕ) (a b : ℕ) :
    Port (D.smoothing O) (D.smoothing fun i => (O i).addLoops (n i)) →
      Fin k ⊕ D.SmoothingLoop O ⊕ ℕ
  | Sum.inl q => Sum.inl (min q ((D.smoothing O).pair q))
  | Sum.inr l => Sum.inr (D.tubeMapLoopLabel O n a b l)

/-- The copy of a loop of `D.smoothing O` in the smoothing obtained after loops have been added
to the `O i`. -/
def tubeMapCopy (D : ArcDiagram ι ks k) (O : ∀ i, Smoothing (ks i)) (n : ι → ℕ) :
    D.SmoothingLoop O → (D.smoothing fun i => (O i).addLoops (n i)).Loop
  | Sum.inl l => Sum.inl l
  | Sum.inr (Sum.inl ⟨i, l⟩) => Sum.inr (Sum.inl ⟨i, Sum.inl l⟩)
  | Sum.inr (Sum.inr γ) => Sum.inr (Sum.inr γ)

/-- The copy of a loop is named by that loop. -/
theorem tubeMapLoopLabel_tubeMapCopy (D : ArcDiagram ι ks k) (O : ∀ i, Smoothing (ks i)) (n : ι → ℕ)
    (a b : ℕ) (l : D.SmoothingLoop O) :
    D.tubeMapLoopLabel O n a b (Sum.inr (D.tubeMapCopy O n l)) = Sum.inl l := by
  rcases l with l | ⟨i, l⟩ | γ <;> rfl

/-- The curve, or the number of a new loop, on which a place of the surface obtained by placing
a tube into a hole of `D` lies. -/
def tubeMapCurve (D : ArcDiagram ι ks k) (O : ∀ i, Smoothing (ks i)) (n : ι → ℕ) (a b : ℕ) :
    (Fin k ⊕ D.SmoothingLoop O ⊕ D.SmoothingLoop fun i => (O i).addLoops (n i)) ⊕
      (Σ i, Fin (ks i) ⊕ (O i).Loop ⊕ ((O i).Loop ⊕ Fin (n i))) → D.IdCurve O ⊕ ℕ
  | Sum.inl (Sum.inl q) => Sum.inl (Sum.inl (Quotient.mk _ (Sum.inl (Sum.inl q))))
  | Sum.inl (Sum.inr l) => Sum.map (D.loopCurve O) id (D.tubeMapLoopLabel O n a b l)
  | Sum.inr ⟨i, Sum.inl p⟩ => Sum.inl (Sum.inl (Quotient.mk _ (Sum.inl (Sum.inr ⟨i, p⟩))))
  | Sum.inr ⟨i, Sum.inr (Sum.inl l)⟩ => Sum.inl (Sum.inr (Sum.inr ⟨i, l⟩))
  | Sum.inr ⟨i, Sum.inr (Sum.inr (Sum.inl l))⟩ => Sum.inl (Sum.inr (Sum.inr ⟨i, l⟩))
  | Sum.inr ⟨_, Sum.inr (Sum.inr (Sum.inr j))⟩ => Sum.inr (if j.val = b then a else j.val)

end Label

variable {O : ∀ i, Smoothing (ks i)}

/-- The vertical line over a marked point lies on the curve through that point. -/
theorem tubeMapCurve_endVertex (D : ArcDiagram ι ks k) (n : ι → ℕ) (a b : ℕ) (x : ArcEnd ι ks k) :
    D.tubeMapCurve O n a b (D.endVertex O (fun i => (O i).addLoops (n i)) x) =
      Sum.inl (Sum.inl (Quotient.mk _ (Sum.inl x))) := by
  rcases x with q | ⟨i, p⟩ <;> rfl

/-- The vertical line over a marked point of the pieces lies on the curve through that point. -/
theorem tubeMapCurve_seamVertex (D : ArcDiagram ι ks k) (n : ι → ℕ) (a b : ℕ)
    (z : SubstEnd ι ks k (fun _ => Fin 0) (fun _ i => i.elim0)) :
    D.tubeMapCurve O n a b (D.seamVertex O (fun i => (O i).addLoops (n i)) z) =
      Sum.inl (Sum.inl (Quotient.mk _ z)) := by
  rcases z with x | ⟨i, p | y⟩
  · exact tubeMapCurve_endVertex D n a b x
  · refine congrArg Sum.inl (congrArg Sum.inl (Quotient.sound ?_))
    exact curveSetoid_apply_b (substArc_involutive D fun i => (O i).toArcDiagram)
      (substSeam_involutive (ι := ι) (ks := ks) (k := k) (κ := fun _ => Fin 0)
        (ls := fun _ i => i.elim0)) (Sum.inl (Sum.inr ⟨i, p⟩))
  · exact y.1.elim0

/-- Adjacent places of the surface obtained by placing a tube into a hole of `D` lie on the same
curve, or on new loops with the same name. -/
theorem tubeMapCurve_eq_of_mapAdj (D : ArcDiagram ι ks k)
    (hO : ∀ q, (D.smoothing O).pair q = D.smoothingPair O q) (n : ι → ℕ) (a b : ℕ)
    {u v : D.MapVertex O fun i => (O i).addLoops (n i)}
    (h : D.mapAdj (fun i => Cobordism.tubeN (O i) (n i) a b) u v) :
    D.tubeMapCurve O n a b u = D.tubeMapCurve O n a b v := by
  have ha := substArc_involutive D fun i => (O i).toArcDiagram
  have hb := substSeam_involutive (ι := ι) (ks := ks) (k := k) (κ := fun _ => Fin 0)
    (ls := fun _ i => i.elim0)
  rcases h with ⟨i, p, p', rfl, rfl, h⟩ | ⟨x, rfl, rfl⟩ | ⟨l, rfl, rfl⟩ | ⟨i, l, rfl, rfl⟩ |
    ⟨i, l, rfl, rfl⟩ | ⟨γ, z, hz, rfl, rfl⟩ | ⟨γ, z, hz, rfl, rfl⟩ | ⟨q, rfl, rfl⟩ |
    ⟨q, rfl, rfl⟩
  · rcases p with c | l | l | j <;> rcases p' with c' | l' | l' | j'
    · rcases (Cobordism.idLabel_inl_eq_iff (O i) c c').1
        (congrArg Sum.inl (Sum.inl_injective h)) with rfl | rfl
      · rfl
      · refine congrArg Sum.inl (congrArg Sum.inl (Quotient.sound ?_))
        exact (curveSetoid ha hb).trans (curveSetoid_apply_b ha hb (Sum.inl (Sum.inr ⟨i, c⟩)))
          ((curveSetoid ha hb).trans (curveSetoid_apply_a ha hb _) (curveSetoid_apply_b ha hb _))
    · exact absurd h Sum.inl_ne_inr
    · exact absurd h Sum.inl_ne_inr
    · exact absurd h Sum.inl_ne_inr
    · exact absurd h Sum.inr_ne_inl
    · obtain rfl : l = l' := Sum.inl_injective (Sum.inr_injective h)
      rfl
    · obtain rfl : l = l' := Sum.inl_injective (Sum.inr_injective h)
      rfl
    · exact absurd (Sum.inr_injective h) Sum.inl_ne_inr
    · exact absurd h Sum.inr_ne_inl
    · obtain rfl : l = l' := Sum.inl_injective (Sum.inr_injective h)
      rfl
    · obtain rfl : l = l' := Sum.inl_injective (Sum.inr_injective h)
      rfl
    · exact absurd (Sum.inr_injective h) Sum.inl_ne_inr
    · exact absurd h Sum.inr_ne_inl
    · exact absurd (Sum.inr_injective h) Sum.inr_ne_inl
    · exact absurd (Sum.inr_injective h) Sum.inr_ne_inl
    · exact congrArg Sum.inr (Sum.inr_injective (Sum.inr_injective h))
  · rw [tubeMapCurve_endVertex, tubeMapCurve_endVertex]
    exact congrArg Sum.inl (congrArg Sum.inl
      (Quotient.sound (curveSetoid_apply_a ha hb (Sum.inl x))))
  · rfl
  · rfl
  · rcases l with l | j <;> rfl
  · rw [tubeMapCurve_seamVertex]
    exact congrArg Sum.inl (congrArg Sum.inl hz.symm)
  · rw [tubeMapCurve_seamVertex]
    exact congrArg Sum.inl (congrArg Sum.inl hz.symm)
  · refine congrArg Sum.inl (congrArg Sum.inl (Quotient.sound ?_))
    have h1 := curveSetoid_through ha hb (z := Sum.inl (Sum.inl q)) rfl
    rw [through_inl_inl, ← hO q] at h1
    exact h1
  · refine congrArg Sum.inl (congrArg Sum.inl (Quotient.sound ?_))
    have h1 := curveSetoid_through ha hb (z := Sum.inl (Sum.inl q)) rfl
    rw [through_inl_inl, ← hO q] at h1
    exact h1

/-- Ports on one component of the surface obtained by placing a tube into a hole of `D` have
the same name. -/
theorem tubeMapLabel_eq_of_mapGlue (D : ArcDiagram ι ks k)
    (hO : ∀ q, (D.smoothing O).pair q = D.smoothingPair O q) (n : ι → ℕ) (a b : ℕ)
    {x y : Port (D.smoothing O) (D.smoothing fun i => (O i).addLoops (n i))}
    (h : (D.mapGlue fun i => Cobordism.tubeN (O i) (n i) a b).r (D.outPort _ _ x)
      (D.outPort _ _ y)) :
    D.tubeMapLabel O n a b x = D.tubeMapLabel O n a b y := by
  have ha := substArc_involutive D fun i => (O i).toArcDiagram
  have hb := substSeam_involutive (ι := ι) (ks := ks) (k := k) (κ := fun _ => Fin 0)
    (ls := fun _ i => i.elim0)
  have h1 : D.tubeMapCurve O n a b (D.outPort _ _ x) = D.tubeMapCurve O n a b (D.outPort _ _ y) :=
    Relation.EqvGen.eq_of_forall_eq (D.tubeMapCurve O n a b)
      (fun u v huv => tubeMapCurve_eq_of_mapAdj D hO n a b huv) h
  have hpl : ∀ (q : Fin k) (s : D.SmoothingLoop O ⊕ ℕ),
      (Sum.inl (Sum.inl (Quotient.mk _ (Sum.inl (Sum.inl q)))) : D.IdCurve O ⊕ ℕ) ≠
        Sum.map (D.loopCurve O) id s := by
    rintro q ((l | s | γ) | m) h2
    · exact Sum.inl_ne_inr (Sum.inl_injective h2)
    · exact Sum.inl_ne_inr (Sum.inl_injective h2)
    · exact γ.2 _ (Sum.inl_injective (Sum.inl_injective h2)) rfl
    · exact Sum.inl_ne_inr h2
  rcases x with q | l <;> rcases y with q' | l'
  · have h2 := eq_or_eq_through_of_curveSetoid ha hb (z := Sum.inl (Sum.inl q))
      (y := Sum.inl (Sum.inl q')) rfl rfl
      (Quotient.exact (Sum.inl_injective (Sum.inl_injective h1)))
    rw [through_inl_inl, ← hO q] at h2
    refine congrArg Sum.inl ((Cobordism.min_pair_eq_iff (D.smoothing O) q q').2 ?_)
    rcases h2 with h2 | h2
    · exact Or.inl (Sum.inl_injective (Sum.inl_injective h2))
    · exact Or.inr (Sum.inl_injective (Sum.inl_injective h2))
  · exact absurd h1 (hpl q _)
  · exact absurd h1.symm (hpl q' _)
  · exact congrArg Sum.inr ((Sum.map_injective.2
      ⟨loopCurve_injective D O, Function.injective_id⟩) h1)

/-- A chosen port on the component with a given name of the surface obtained by placing a tube
into the hole `i₀` of `D`: the vertical line over a boundary point, a loop of the bottom, or a
new loop of the top. -/
def tubeMapRep (D : ArcDiagram ι ks k) (O : ∀ i, Smoothing (ks i)) (n : ι → ℕ) (i₀ : ι)
    (hn₀ : n i₀ = 4) : Fin k ⊕ D.SmoothingLoop O ⊕ ℕ →
      Port (D.smoothing O) (D.smoothing fun i => (O i).addLoops (n i))
  | Sum.inl q => Sum.inl q
  | Sum.inr (Sum.inl l) => Sum.inr (Sum.inl l)
  | Sum.inr (Sum.inr m) => Sum.inr (Sum.inr (Sum.inr (Sum.inl
      ⟨i₀, Sum.inr ⟨m % 4, lt_of_lt_of_eq (Nat.mod_lt m (by decide)) hn₀.symm⟩⟩)))

/-- Every port of the surface obtained by placing a tube into the hole `i₀` of `D` lies on the
component of the chosen port with its name. -/
theorem mapGlue_tubeN_tubeMapRep (D : ArcDiagram ι ks k) (n : ι → ℕ) (i₀ : ι) (hn₀ : n i₀ = 4)
    (hn : ∀ i, i ≠ i₀ → n i = 0) (a b : ℕ) (ha : a < 4)
    (x : Port (D.smoothing O) (D.smoothing fun i => (O i).addLoops (n i))) :
    (D.mapGlue fun i => Cobordism.tubeN (O i) (n i) a b).r (D.outPort _ _ x)
      (D.outPort _ _ (D.tubeMapRep O n i₀ hn₀ (D.tubeMapLabel O n a b x))) := by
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
      have hj : j.val < 4 := lt_of_lt_of_eq j.isLt hn₀
      refine Relation.EqvGen.trans _ (D.holePort _ _ i (Sum.inr (Sum.inr (Sum.inr j)))) _
        (Relation.EqvGen.rel _ _
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, Sum.inr j, rfl, rfl⟩))))))
        (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ (Or.inl ⟨i, _, _, rfl, rfl, ?_⟩))
          (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _
            (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, Sum.inr
              ⟨(if j.val = b then a else j.val) % 4,
                lt_of_lt_of_eq (Nat.mod_lt _ (by decide)) hn₀.symm⟩, rfl, rfl⟩))))))))
      refine congrArg Sum.inr (congrArg Sum.inr ?_)
      change (if j.val = b then a else j.val) =
        if (if j.val = b then a else j.val) % 4 = b then a else (if j.val = b then a else j.val) % 4
      split_ifs <;> omega
    · exact (Fin.elim0 (hn i hi ▸ j))
  · obtain ⟨z, hz⟩ := Quotient.exists_rep γ.1
    exact Relation.EqvGen.trans _ (D.seamVertex _ _ z) _
      (Relation.EqvGen.rel _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inl ⟨γ, z, hz, rfl, rfl⟩))))))))
      (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨γ, z, hz, rfl, rfl⟩))))))))

/-- Ports with the same name lie on one component of the surface obtained by placing a tube into
the hole `i₀` of `D`. -/
theorem mapGlue_tubeN_of_tubeMapLabel_eq (D : ArcDiagram ι ks k) (n : ι → ℕ) (i₀ : ι)
    (hn₀ : n i₀ = 4) (hn : ∀ i, i ≠ i₀ → n i = 0) (a b : ℕ) (ha : a < 4)
    {x y : Port (D.smoothing O) (D.smoothing fun i => (O i).addLoops (n i))}
    (h : D.tubeMapLabel O n a b x = D.tubeMapLabel O n a b y) :
    (D.mapGlue fun i => Cobordism.tubeN (O i) (n i) a b).r (D.outPort _ _ x)
      (D.outPort _ _ y) := by
  have h1 := mapGlue_tubeN_tubeMapRep D n i₀ hn₀ hn a b ha x
  rw [h] at h1
  exact (D.mapGlue _).trans h1
    ((D.mapGlue _).symm (mapGlue_tubeN_tubeMapRep D n i₀ hn₀ hn a b ha y))

/-- The pieces of the surface obtained by placing a tube into a hole of `D` have non-negative
total weight. -/
theorem mapWeight_tubeN_nonneg (D : ArcDiagram ι ks k) (n : ι → ℕ) (a b : ℕ)
    (K : Finset (D.MapVertex O fun i => (O i).addLoops (n i))) :
    0 ≤ D.mapWeight (fun i => Cobordism.tubeN (O i) (n i) a b) K := by
  unfold mapWeight
  refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun r hr => ?_
  obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 hr
  rw [Cobordism.partWeight_cls]
  exact Cobordism.tubeN_weight_nonneg (O i) (n i) a b p

/-- A set of places that contains a disk of the tube has total weight at least `1`. -/
theorem one_le_mapWeight_tubeN (D : ArcDiagram ι ks k) (n : ι → ℕ) (a b : ℕ)
    (K : Finset (D.MapVertex O fun i => (O i).addLoops (n i))) (i : ι) (j : Fin (n i))
    (hja : j.val ≠ a) (hjb : j.val ≠ b)
    (hK : D.holePort _ _ i (Sum.inr (Sum.inr (Sum.inr j))) ∈ K) :
    1 ≤ D.mapWeight (fun i => Cobordism.tubeN (O i) (n i) a b) K := by
  have h0 : ∀ (i : ι) (r : Finset (Port (O i) ((O i).addLoops (n i)))),
      r ∈ (Finset.univ.filter fun p => D.holePort O (fun i => (O i).addLoops (n i)) i p ∈ K).image
        (Cobordism.tubeN (O i) (n i) a b).cls →
      0 ≤ partWeight (O i) ((O i).addLoops (n i))
        (r.sup (Cobordism.tubeN (O i) (n i) a b).genus) r := by
    intro i r hr
    obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 hr
    rw [Cobordism.partWeight_cls]
    exact Cobordism.tubeN_weight_nonneg (O i) (n i) a b p
  unfold mapWeight
  refine le_trans ?_ (Finset.single_le_sum (fun i _ => Finset.sum_nonneg (h0 i))
    (Finset.mem_univ i))
  refine le_trans ?_ (Finset.single_le_sum (h0 i) (Finset.mem_image_of_mem _
    (Finset.mem_filter.2 ⟨Finset.mem_univ _, hK⟩)))
  rw [Cobordism.partWeight_cls, Cobordism.tubeN_weight_disk (O i) (n i) a b j hja hjb]

/-- The components of the surface obtained by placing a tube into the hole `i₀` of `D` have
genus `0`. -/
theorem mapGenus_tubeN (D : ArcDiagram ι ks k) (n : ι → ℕ) (i₀ : ι) (hn₀ : n i₀ = 4)
    (hn : ∀ i, i ≠ i₀ → n i = 0) (a b : ℕ) (ha : a < 4) (hb : b < 4) (hab : a ≠ b)
    (x : Port (D.smoothing O) (D.smoothing fun i => (O i).addLoops (n i))) :
    D.mapGenus (fun i => Cobordism.tubeN (O i) (n i) a b)
      (D.mapCls (fun i => Cobordism.tubeN (O i) (n i) a b) (D.outPort _ _ x)) = 0 := by
  unfold mapGenus mapEuler
  set K := D.mapCls (fun i => Cobordism.tubeN (O i) (n i) a b) (D.outPort _ _ x)
  set P := Finset.univ.filter fun y => D.outPort O (fun i => (O i).addLoops (n i)) y ∈ K
  have hmem : ∀ y, D.tubeMapLabel O n a b x = D.tubeMapLabel O n a b y → y ∈ P := fun y hy =>
    Finset.mem_filter.2 ⟨Finset.mem_univ _, Finset.mem_filter.2 ⟨Finset.mem_univ _,
      mapGlue_tubeN_of_tubeMapLabel_eq D n i₀ hn₀ hn a b ha hy⟩⟩
  have hW := mapWeight_tubeN_nonneg D n a b K
  have hloop : ∀ l₀ : D.SmoothingLoop O, D.tubeMapLabel O n a b x = Sum.inr (Sum.inl l₀) →
      2 ≤ circleCount (D.smoothing O) (D.smoothing fun i => (O i).addLoops (n i)) P :=
    fun l₀ h => two_le_circleCount_of_inr (l := Sum.inl l₀) (m := Sum.inr (D.tubeMapCopy O n l₀))
      Sum.inl_ne_inr (hmem _ h)
      (hmem _ (h.trans (congrArg Sum.inr (tubeMapLoopLabel_tubeMapCopy D O n a b l₀).symm)))
  have key : (2 : ℤ) ≤ ((pointCount P / 2 : ℕ) : ℤ) +
      D.mapWeight (fun i => Cobordism.tubeN (O i) (n i) a b) K +
      (circleCount (D.smoothing O) (D.smoothing fun i => (O i).addLoops (n i)) P : ℤ) := by
    rcases x with q | l | l | ⟨i, l | j⟩ | γ
    · have h1 := two_le_pointCount ((D.smoothing O).pair_ne q).symm (hmem (Sum.inl q) rfl)
        (hmem (Sum.inl ((D.smoothing O).pair q))
          (congrArg Sum.inl ((Cobordism.min_pair_eq_iff (D.smoothing O) q _).2 (Or.inr rfl))))
      have h2 := one_le_circleCount_of_inl (hmem (Sum.inl q) rfl)
      omega
    · have h2 := hloop l rfl
      omega
    · have h2 := hloop (Sum.inl l) rfl
      omega
    · have h2 := hloop (Sum.inr (Sum.inl ⟨i, l⟩)) rfl
      omega
    · by_cases hi : i = i₀
      · subst hi
        have hj : j.val < 4 := lt_of_lt_of_eq j.isLt hn₀
        by_cases hjab : j.val = a ∨ j.val = b
        · have ha' : a < n i := lt_of_lt_of_eq ha hn₀.symm
          have hb' : b < n i := lt_of_lt_of_eq hb hn₀.symm
          have h2 := two_le_circleCount_of_inr (P := P)
            (l := Sum.inr (Sum.inr (Sum.inl ⟨i, Sum.inr ⟨a, ha'⟩⟩)))
            (m := Sum.inr (Sum.inr (Sum.inl ⟨i, Sum.inr ⟨b, hb'⟩⟩)))
            (by
              intro h
              have h1 : (⟨i, Sum.inr ⟨a, ha'⟩⟩ : Σ i, ((O i).addLoops (n i)).Loop) =
                  ⟨i, Sum.inr ⟨b, hb'⟩⟩ :=
                Sum.inl_injective (Sum.inr_injective (Sum.inr_injective h))
              have h2 := Sum.inr_injective (eq_of_heq (Sigma.mk.inj h1).2)
              exact hab (congrArg Fin.val h2))
            (hmem (Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨i, Sum.inr ⟨a, ha'⟩⟩))))
              (congrArg Sum.inr (congrArg Sum.inr (by
                change (if j.val = b then a else j.val) = if a = b then a else a
                split_ifs <;> omega))))
            (hmem (Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨i, Sum.inr ⟨b, hb'⟩⟩))))
              (congrArg Sum.inr (congrArg Sum.inr (by
                change (if j.val = b then a else j.val) = if b = b then a else b
                split_ifs <;> omega))))
          omega
        · have h1 := one_le_mapWeight_tubeN D n a b K i j (fun h => hjab (Or.inl h))
            (fun h => hjab (Or.inr h)) (Finset.mem_filter.2 ⟨Finset.mem_univ _,
              Relation.EqvGen.rel _ _
                (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, Sum.inr j, rfl, rfl⟩)))))⟩)
          have h2 := one_le_circleCount_of_inr
            (hmem (Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨i, Sum.inr j⟩)))) rfl)
          omega
      · exact (Fin.elim0 (hn i hi ▸ j))
    · have h2 := hloop (Sum.inr (Sum.inr γ)) rfl
      omega
  rw [Int.toNat_eq_zero]
  omega

/-- The name of the component through a port of the stack of the tube of `D.smoothing O` and
the renaming `D.tubeRelabel O n`: the first end of the arc at a boundary point, the loop of
`D.smoothing O` that a loop is a copy of, or the number of a new loop, where the new loop number
`b` is given the number `a`. -/
def tubeMidLabel (D : ArcDiagram ι ks k) (O : ∀ i, Smoothing (ks i)) (n : ι → ℕ) (a b : ℕ) :
    Cobordism.Mid (D.smoothing O) ((D.smoothing O).addLoops 4)
      (D.smoothing fun i => (O i).addLoops (n i)) → Fin k ⊕ D.SmoothingLoop O ⊕ ℕ
  | Sum.inl q => Sum.inl (min q ((D.smoothing O).pair q))
  | Sum.inr (Sum.inl l) => Sum.inr (Sum.inl l)
  | Sum.inr (Sum.inr (Sum.inl (Sum.inl l))) => Sum.inr (Sum.inl l)
  | Sum.inr (Sum.inr (Sum.inl (Sum.inr j))) => Sum.inr (Sum.inr (if j.val = b then a else j.val))
  | Sum.inr (Sum.inr (Sum.inr l)) => Sum.inr (D.tubeMapLoopLabel O n a b (Sum.inr l))

/-- A port of the composite has the same name in the stack. -/
theorem tubeMidLabel_keepPort (D : ArcDiagram ι ks k) (n : ι → ℕ) (a b : ℕ)
    (x : Port (D.smoothing O) (D.smoothing fun i => (O i).addLoops (n i))) :
    D.tubeMidLabel O n a b (Cobordism.keepPort _ x) = D.tubeMapLabel O n a b x := by
  rcases x with q | l | l <;> rfl

/-- A port of the tube is named in the stack by its component. -/
theorem tubeMidLabel_lowPort (D : ArcDiagram ι ks k) (n : ι → ℕ) (a b : ℕ)
    (p : Port (D.smoothing O) ((D.smoothing O).addLoops 4)) :
    D.tubeMidLabel O n a b (Cobordism.lowPort _ p) = tubeNLabel (D.smoothing O) 4 a b p := by
  rcases p with q | l | l | j <;> rfl

/-- A port of the renaming is named in the stack by its component, the new loop number `b`
being given the number `a`. -/
theorem tubeMidLabel_upPort (D : ArcDiagram ι ks k) (n : ι → ℕ) (a b : ℕ)
    (p : Port ((D.smoothing O).addLoops 4) (D.smoothing fun i => (O i).addLoops (n i))) :
    D.tubeMidLabel O n a b (Cobordism.upPort _ p) =
      Sum.map id (Sum.map id fun m => if m = b then a else m) (D.tubeRelabelLabel O n p) := by
  rcases p with q | (l | j) | l | ⟨i, l | j⟩ | γ <;> rfl

/-- Every port of the stack of the tube of `D.smoothing O` and the renaming is glued to the
chosen port of the composite with its name. -/
theorem glue_tubeN_tubeRelabel_tubeMapRep (D : ArcDiagram ι ks k) (n : ι → ℕ) (i₀ : ι)
    (hn₀ : n i₀ = 4) (hn : ∀ i, i ≠ i₀ → n i = 0) (a b : ℕ) (ha : a < 4)
    (z : Cobordism.Mid (D.smoothing O) ((D.smoothing O).addLoops 4)
      (D.smoothing fun i => (O i).addLoops (n i))) :
    ((Cobordism.tubeN (D.smoothing O) 4 a b).glue (D.tubeRelabel O n)).r z
      (Cobordism.keepPort _ (D.tubeMapRep O n i₀ hn₀ (D.tubeMidLabel O n a b z))) := by
  have hmid : ∀ l : D.SmoothingLoop O,
      ((Cobordism.tubeN (D.smoothing O) 4 a b).glue (D.tubeRelabel O n)).r
        (Sum.inr (Sum.inr (Sum.inl (Sum.inl l)))) (Sum.inr (Sum.inl l)) := fun l =>
    (Cobordism.tubeN (D.smoothing O) 4 a b).glue_lowPort (D.tubeRelabel O n)
      (p := Sum.inr (Sum.inr (Sum.inl l))) (q := Sum.inr (Sum.inl l)) rfl
  have hnew : ∀ j : Fin 4,
      ((Cobordism.tubeN (D.smoothing O) 4 a b).glue (D.tubeRelabel O n)).r
        (Sum.inr (Sum.inr (Sum.inl (Sum.inr j))))
        (Cobordism.keepPort _ (D.tubeMapRep O n i₀ hn₀
          (Sum.inr (Sum.inr (if j.val = b then a else j.val))))) := by
    intro j
    have hc : (if j.val = b then a else j.val) % 4 < 4 := Nat.mod_lt _ (by decide)
    refine ((Cobordism.tubeN (D.smoothing O) 4 a b).glue (D.tubeRelabel O n)).trans
      ((Cobordism.tubeN (D.smoothing O) 4 a b).glue_lowPort (D.tubeRelabel O n)
        (p := Sum.inr (Sum.inr (Sum.inr j)))
        (q := Sum.inr (Sum.inr (Sum.inr ⟨(if j.val = b then a else j.val) % 4, hc⟩))) ?_)
      ((Cobordism.tubeN (D.smoothing O) 4 a b).glue_upPort (D.tubeRelabel O n)
        (p := Sum.inr (Sum.inl (Sum.inr ⟨(if j.val = b then a else j.val) % 4, hc⟩)))
        (q := Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨i₀, Sum.inr ⟨(if j.val = b then a else j.val) % 4,
          lt_of_lt_of_eq hc hn₀.symm⟩⟩)))) rfl)
    have hj := j.isLt
    refine congrArg Sum.inr (congrArg Sum.inr ?_)
    change (if j.val = b then a else j.val) =
      if (if j.val = b then a else j.val) % 4 = b then a else (if j.val = b then a else j.val) % 4
    split_ifs <;> omega
  rcases z with q | l | (l | j) | l | ⟨i, l | j⟩ | γ
  · change ((Cobordism.tubeN (D.smoothing O) 4 a b).glue (D.tubeRelabel O n)).r (Sum.inl q)
      (Sum.inl (min q ((D.smoothing O).pair q)))
    rcases min_choice q ((D.smoothing O).pair q) with h | h
    · exact h.symm ▸ ((Cobordism.tubeN (D.smoothing O) 4 a b).glue (D.tubeRelabel O n)).refl _
    · rw [h]
      exact (Cobordism.tubeN (D.smoothing O) 4 a b).glue_lowPort (D.tubeRelabel O n)
        (p := Sum.inl q) (q := Sum.inl ((D.smoothing O).pair q))
        ((Cobordism.tubeN (D.smoothing O) 4 a b).rel_pair q)
  · exact ((Cobordism.tubeN (D.smoothing O) 4 a b).glue (D.tubeRelabel O n)).refl _
  · exact hmid l
  · exact hnew j
  · exact ((Cobordism.tubeN (D.smoothing O) 4 a b).glue (D.tubeRelabel O n)).trans
      ((Cobordism.tubeN (D.smoothing O) 4 a b).glue_upPort (D.tubeRelabel O n)
        (p := Sum.inr (Sum.inr (Sum.inl l))) (q := Sum.inr (Sum.inl (Sum.inl (Sum.inl l)))) rfl)
      (hmid (Sum.inl l))
  · exact ((Cobordism.tubeN (D.smoothing O) 4 a b).glue (D.tubeRelabel O n)).trans
      ((Cobordism.tubeN (D.smoothing O) 4 a b).glue_upPort (D.tubeRelabel O n)
        (p := Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨i, Sum.inl l⟩))))
        (q := Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl ⟨i, l⟩))))) rfl)
      (hmid (Sum.inr (Sum.inl ⟨i, l⟩)))
  · by_cases hi : i = i₀
    · subst hi
      exact ((Cobordism.tubeN (D.smoothing O) 4 a b).glue (D.tubeRelabel O n)).trans
        ((Cobordism.tubeN (D.smoothing O) 4 a b).glue_upPort (D.tubeRelabel O n)
          (p := Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨i, Sum.inr j⟩))))
          (q := Sum.inr (Sum.inl (Sum.inr ⟨j.val, lt_of_lt_of_eq j.isLt hn₀⟩))) rfl)
        (hnew ⟨j.val, lt_of_lt_of_eq j.isLt hn₀⟩)
    · exact (Fin.elim0 (hn i hi ▸ j))
  · exact ((Cobordism.tubeN (D.smoothing O) 4 a b).glue (D.tubeRelabel O n)).trans
      ((Cobordism.tubeN (D.smoothing O) 4 a b).glue_upPort (D.tubeRelabel O n)
        (p := Sum.inr (Sum.inr (Sum.inr (Sum.inr γ))))
        (q := Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr γ))))) rfl)
      (hmid (Sum.inr (Sum.inr γ)))

/-- Two ports of the stack of the tube of `D.smoothing O` and the renaming are glued exactly
when they have the same name. -/
theorem glue_tubeN_tubeRelabel_iff (D : ArcDiagram ι ks k) (n : ι → ℕ) (i₀ : ι)
    (hn₀ : n i₀ = 4) (hn : ∀ i, i ≠ i₀ → n i = 0) (a b : ℕ) (ha : a < 4)
    (x y : Cobordism.Mid (D.smoothing O) ((D.smoothing O).addLoops 4)
      (D.smoothing fun i => (O i).addLoops (n i))) :
    ((Cobordism.tubeN (D.smoothing O) 4 a b).glue (D.tubeRelabel O n)).r x y ↔
      D.tubeMidLabel O n a b x = D.tubeMidLabel O n a b y := by
  refine Cobordism.glue_iff_of_label _ _ (D.tubeMidLabel O n a b)
    (fun c => Cobordism.keepPort _ (D.tubeMapRep O n i₀ hn₀ c)) ?_ ?_
    (glue_tubeN_tubeRelabel_tubeMapRep D n i₀ hn₀ hn a b ha) x y
  · intro p q hpq
    rw [tubeMidLabel_lowPort, tubeMidLabel_lowPort]
    exact hpq
  · intro p q hpq
    rw [tubeMidLabel_upPort, tubeMidLabel_upPort]
    exact congrArg _ hpq

/-- Two loops of the same side with the same label in the renaming `D.tubeRelabel O n` are
equal, when only the hole `i₀` carries new loops. -/
theorem eq_of_tubeRelabelLabel_eq (D : ArcDiagram ι ks k) (n : ι → ℕ) (i₀ : ι)
    (hn : ∀ i, i ≠ i₀ → n i = 0)
    {l m : ((D.smoothing O).addLoops 4).Loop ⊕ (D.smoothing fun i => (O i).addLoops (n i)).Loop}
    (h : D.tubeRelabelLabel O n (Sum.inr l) = D.tubeRelabelLabel O n (Sum.inr m))
    (hs : l.isLeft = m.isLeft) : l = m := by
  rcases l with l | l <;> rcases m with m | m
  · rcases l with l | j <;> rcases m with l' | j'
    · exact congrArg (fun l => Sum.inl (Sum.inl l)) (Sum.inl_injective (Sum.inr_injective h))
    · exact absurd (Sum.inr_injective h) Sum.inl_ne_inr
    · exact absurd (Sum.inr_injective h) Sum.inr_ne_inl
    · exact congrArg (fun j => Sum.inl (Sum.inr j))
        (Fin.ext (Sum.inr_injective (Sum.inr_injective h)))
  · exact absurd (show true = false from hs) (by decide)
  · exact absurd (show false = true from hs) (by decide)
  · rcases l with l | ⟨i, l | j⟩ | γ <;> rcases m with l' | ⟨i', l' | j'⟩ | γ'
    · exact congrArg (fun l => Sum.inr (Sum.inl l))
        (Sum.inl_injective (Sum.inl_injective (Sum.inr_injective h)))
    · exact absurd (Sum.inl_injective (Sum.inr_injective h)) Sum.inl_ne_inr
    · exact absurd (Sum.inr_injective h) Sum.inl_ne_inr
    · exact absurd (Sum.inl_injective (Sum.inr_injective h)) Sum.inl_ne_inr
    · exact absurd (Sum.inl_injective (Sum.inr_injective h)) Sum.inr_ne_inl
    · have h1 : (⟨i, l⟩ : Σ i, (O i).Loop) = ⟨i', l'⟩ :=
        Sum.inl_injective (Sum.inr_injective (Sum.inl_injective (Sum.inr_injective h)))
      obtain ⟨rfl, h2⟩ := Sigma.mk.inj h1
      obtain rfl := eq_of_heq h2
      rfl
    · exact absurd (Sum.inr_injective h) Sum.inl_ne_inr
    · exact absurd (Sum.inr_injective (Sum.inl_injective (Sum.inr_injective h))) Sum.inl_ne_inr
    · exact absurd (Sum.inr_injective h) Sum.inr_ne_inl
    · exact absurd (Sum.inr_injective h) Sum.inr_ne_inl
    · have h1 : j.val = j'.val := Sum.inr_injective (Sum.inr_injective h)
      by_cases hi : i = i₀
      · by_cases hi' : i' = i₀
        · subst hi
          subst hi'
          rw [Fin.ext h1]
        · exact (Fin.elim0 (hn i' hi' ▸ j'))
      · exact (Fin.elim0 (hn i hi ▸ j))
    · exact absurd (Sum.inr_injective h) Sum.inr_ne_inl
    · exact absurd (Sum.inl_injective (Sum.inr_injective h)) Sum.inr_ne_inl
    · exact absurd (Sum.inr_injective (Sum.inl_injective (Sum.inr_injective h))) Sum.inr_ne_inl
    · exact absurd (Sum.inr_injective h) Sum.inl_ne_inr
    · obtain rfl : γ = γ' :=
        Sum.inr_injective (Sum.inr_injective (Sum.inl_injective (Sum.inr_injective h)))
      rfl

set_option synthInstance.maxSize 1024 in
/-- Every component of the renaming `D.tubeRelabel O n` has weight at least `0`, when only the
hole `i₀` carries new loops: it is a curtain or a cylinder. -/
theorem tubeRelabel_weight_nonneg (D : ArcDiagram ι ks k) (n : ι → ℕ) (i₀ : ι)
    (hn : ∀ i, i ≠ i₀ → n i = 0)
    (x : Port ((D.smoothing O).addLoops 4) (D.smoothing fun i => (O i).addLoops (n i))) :
    0 ≤ (D.tubeRelabel O n).weight x := by
  refine Cobordism.weight_ofLabel_nonneg _ _ (fun _ => rfl) (fun l => ?_) (fun l => ?_) x
  · rcases l with (l | j) | l | ⟨i, l | j⟩ | γ <;> exact ⟨_, rfl⟩
  · refine (Finset.card_le_card_of_injOn Sum.isLeft (fun _ _ => Finset.mem_univ _) ?_).trans
      (by rw [Finset.card_univ, Fintype.card_bool])
    intro m₁ h₁ m₂ h₂ h
    exact eq_of_tubeRelabelLabel_eq D n i₀ hn
      ((Finset.mem_filter.1 h₁).2.symm.trans (Finset.mem_filter.1 h₂).2) h

/-- The components of the tube of `D.smoothing O` followed by the renaming have genus `0`. -/
theorem glueGenus_tubeN_tubeRelabel (D : ArcDiagram ι ks k) (n : ι → ℕ) (i₀ : ι)
    (hn₀ : n i₀ = 4) (hn : ∀ i, i ≠ i₀ → n i = 0) (a b : ℕ) (ha : a < 4) (hb : b < 4)
    (hab : a ≠ b) (x : Port (D.smoothing O) (D.smoothing fun i => (O i).addLoops (n i))) :
    (Cobordism.tubeN (D.smoothing O) 4 a b).glueGenus (D.tubeRelabel O n)
      ((Cobordism.tubeN (D.smoothing O) 4 a b).glueCls (D.tubeRelabel O n)
        (Cobordism.keepPort _ x)) = 0 := by
  refine Cobordism.glueGenus_eq_zero_of_le _ _ _ ?_
  set K := (Cobordism.tubeN (D.smoothing O) 4 a b).glueCls (D.tubeRelabel O n)
    (Cobordism.keepPort _ x)
  have hC := Cobordism.tubeN_weight_nonneg (D.smoothing O) 4 a b
  have hC' := tubeRelabel_weight_nonneg (O := O) D n i₀ hn
  have hw := Cobordism.glueWeight_nonneg _ _ hC hC' K
  have hmem : ∀ y, D.tubeMapLabel O n a b x = D.tubeMapLabel O n a b y →
      Cobordism.keepPort ((D.smoothing O).addLoops 4) y ∈ K := fun y hy =>
    (Cobordism.mem_glueCls _ _).2 ((glue_tubeN_tubeRelabel_iff D n i₀ hn₀ hn a b ha _ _).2
      (by rw [tubeMidLabel_keepPort, tubeMidLabel_keepPort]; exact hy))
  have hmem' : ∀ y, D.tubeMapLabel O n a b x = D.tubeMapLabel O n a b y →
      y ∈ Finset.univ.filter fun y => Cobordism.keepPort ((D.smoothing O).addLoops 4) y ∈ K :=
    fun y hy => Finset.mem_filter.2 ⟨Finset.mem_univ _, hmem y hy⟩
  have hloop : ∀ l₀ : D.SmoothingLoop O, D.tubeMapLabel O n a b x = Sum.inr (Sum.inl l₀) →
      2 ≤ circleCount (D.smoothing O) (D.smoothing fun i => (O i).addLoops (n i))
        (Finset.univ.filter fun y => Cobordism.keepPort ((D.smoothing O).addLoops 4) y ∈ K) :=
    fun l₀ h => two_le_circleCount_of_inr (l := Sum.inl l₀) (m := Sum.inr (D.tubeMapCopy O n l₀))
      Sum.inl_ne_inr (hmem' _ h)
      (hmem' _ (h.trans (congrArg Sum.inr (tubeMapLoopLabel_tubeMapCopy D O n a b l₀).symm)))
  rcases x with q | l | l | ⟨i, l | j⟩ | γ
  · have h1 := two_le_pointCount ((D.smoothing O).pair_ne q).symm (hmem (Sum.inl q) rfl)
      (hmem (Sum.inl ((D.smoothing O).pair q))
        (congrArg Sum.inl ((Cobordism.min_pair_eq_iff (D.smoothing O) q _).2 (Or.inr rfl))))
    have h2 := one_le_circleCount_of_inl (hmem' (Sum.inl q) rfl)
    omega
  · have h2 := hloop l rfl
    omega
  · have h2 := hloop (Sum.inl l) rfl
    omega
  · have h2 := hloop (Sum.inr (Sum.inl ⟨i, l⟩)) rfl
    omega
  · by_cases hi : i = i₀
    · subst hi
      have hj : j.val < 4 := lt_of_lt_of_eq j.isLt hn₀
      by_cases hjab : j.val = a ∨ j.val = b
      · have ha' : a < n i := lt_of_lt_of_eq ha hn₀.symm
        have hb' : b < n i := lt_of_lt_of_eq hb hn₀.symm
        have h2 := two_le_circleCount_of_inr
          (P := Finset.univ.filter fun y => Cobordism.keepPort ((D.smoothing O).addLoops 4) y ∈ K)
          (l := Sum.inr (Sum.inr (Sum.inl ⟨i, Sum.inr ⟨a, ha'⟩⟩)))
          (m := Sum.inr (Sum.inr (Sum.inl ⟨i, Sum.inr ⟨b, hb'⟩⟩)))
          (by
            intro h
            have h1 : (⟨i, Sum.inr ⟨a, ha'⟩⟩ : Σ i, ((O i).addLoops (n i)).Loop) =
                ⟨i, Sum.inr ⟨b, hb'⟩⟩ :=
              Sum.inl_injective (Sum.inr_injective (Sum.inr_injective h))
            have h2 := Sum.inr_injective (eq_of_heq (Sigma.mk.inj h1).2)
            exact hab (congrArg Fin.val h2))
          (hmem' (Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨i, Sum.inr ⟨a, ha'⟩⟩))))
            (congrArg Sum.inr (congrArg Sum.inr (by
              change (if j.val = b then a else j.val) = if a = b then a else a
              split_ifs <;> omega))))
          (hmem' (Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨i, Sum.inr ⟨b, hb'⟩⟩))))
            (congrArg Sum.inr (congrArg Sum.inr (by
              change (if j.val = b then a else j.val) = if b = b then a else b
              split_ifs <;> omega))))
        omega
      · have h1 := Cobordism.weight_le_glueWeight _ _ hC hC' (K := K)
          (p := Sum.inr (Sum.inr (Sum.inr ⟨j.val, hj⟩)))
          ((Cobordism.mem_glueCls _ _).2
            ((Cobordism.tubeN (D.smoothing O) 4 a b).glue_upPort (D.tubeRelabel O n)
              (p := Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨i, Sum.inr j⟩))))
              (q := Sum.inr (Sum.inl (Sum.inr ⟨j.val, hj⟩))) rfl))
        rw [Cobordism.tubeN_weight_disk (D.smoothing O) 4 a b ⟨j.val, hj⟩
          (fun h => hjab (Or.inl h)) (fun h => hjab (Or.inr h))] at h1
        have h2 := one_le_circleCount_of_inr
          (hmem' (Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨i, Sum.inr j⟩)))) rfl)
        omega
    · exact (Fin.elim0 (hn i hi ▸ j))
  · have h2 := hloop (Sum.inr (Sum.inr γ)) rfl
    omega

/-- (T3) A tube placed into one hole, next to product cobordisms in the other holes, is a tube
of the result followed by a renaming of the loops. -/
theorem map_tubeN (D : ArcDiagram ι ks k)
    (hO : ∀ q, (D.smoothing O).pair q = D.smoothingPair O q) (n : ι → ℕ) (i₀ : ι)
    (hn₀ : n i₀ = 4) (hn : ∀ i, i ≠ i₀ → n i = 0) (a b : Fin 4) (hab : a ≠ b) :
    D.map (fun i => Cobordism.tubeN (O i) (n i) a b) =
      (Cobordism.tube (D.smoothing O) a b).comp (D.tubeRelabel O n) := by
  rw [← Cobordism.tubeN_four]
  refine Cobordism.ext' (fun x y => ?_) (fun x => ?_) ?_
  · refine ⟨fun h => ?_, fun h => ?_⟩
    · refine (glue_tubeN_tubeRelabel_iff D n i₀ hn₀ hn a b a.isLt _ _).2 ?_
      rw [tubeMidLabel_keepPort, tubeMidLabel_keepPort]
      exact tubeMapLabel_eq_of_mapGlue D hO n a b h
    · have h1 := (glue_tubeN_tubeRelabel_iff D n i₀ hn₀ hn a b a.isLt _ _).1 h
      rw [tubeMidLabel_keepPort, tubeMidLabel_keepPort] at h1
      exact mapGlue_tubeN_of_tubeMapLabel_eq D n i₀ hn₀ hn a b a.isLt h1
  · exact (mapGenus_tubeN D n i₀ hn₀ hn a b a.isLt b.isLt (fun h => hab (Fin.ext h)) x).trans
      (glueGenus_tubeN_tubeRelabel D n i₀ hn₀ hn a b a.isLt b.isLt
        (fun h => hab (Fin.ext h)) x).symm
  · rw [Cobordism.closed_comp_of_forall_glue _ _ fun z =>
      ⟨_, glue_tubeN_tubeRelabel_tubeMapRep D n i₀ hn₀ hn a b a.isLt z⟩]
    exact Finset.sum_eq_zero fun i _ => rfl

end ArcDiagram

end BarNatan
