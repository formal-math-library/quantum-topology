/-
Replacing one strand of Jacobi diagrams by parallel strands.
-/
import Canon.Jacobi.TangleLift
import Canon.Jacobi.StrandAlgebra
import Canon.Lemmas.Jacobi.TangleSpace
import Canon.Lemmas.Jacobi.ColouredOpenAlgebra

/-!
# Parallels of a strand

The operation `Δ_X` replaces one oriented interval by parallel intervals numbered by `X`: a
diagram on the interval goes to the sum of the diagrams obtained by lifting each of its legs to
one of the parallels, in all ways, keeping the order along every parallel.

## Main definition

* `Jacobi.parallelStrands k n`: the map `Δ` from diagrams on one strand to diagrams on `n`
  strands.
-/

noncomputable section

namespace Jacobi

namespace TangleDiagram

/-- The diagram on `n` parallel strands with the graph of `D` in which the leg `l` lies on the
strand `f l`, the legs of every strand in the order that they had on the one strand of `D`. -/
def liftLegs (D : TangleDiagram Unit) {n : ℕ} (f : D.L → Fin n) : TangleDiagram (Fin n) where
  V := D.V
  L := D.L
  graph := D.graph
  legs j := (D.legs ()).filter fun l => f l = j
  legs_nodup j := (D.legs_nodup ()).filter _
  legs_disjoint i j hij := fun a ha hb => hij <| by
    have h1 : f a = i := by simpa using (List.mem_filter.mp ha).2
    have h2 : f a = j := by simpa using (List.mem_filter.mp hb).2
    exact h1.symm.trans h2
  legs_cover l := by
    obtain ⟨⟨⟩, hs⟩ := D.legs_cover l
    exact ⟨f l, List.mem_filter.mpr ⟨hs, by simp⟩⟩
  linked_leg := D.linked_leg

end TangleDiagram

open TangleSpace TangleDiagram

variable (k : Type*) [CommRing k] (n : ℕ)

/-- The sum over the lifts of the legs respects the identification of diagrams. -/
theorem sum_liftLegs_iso (D E : TangleDiagram Unit)
    (h : Iso (fun _ : Unit => SiteKind.interval) D E) :
    ∑ f : E.L → Fin n, of k (fun _ : Fin n => SiteKind.interval) (E.liftLegs f) =
      ∑ f : D.L → Fin n, of k (fun _ : Fin n => SiteKind.interval) (D.liftLegs f) := by
  obtain ⟨fV, g, hgraph, hlegs⟩ := h
  rw [← Equiv.sum_comp (Equiv.arrowCongr g (Equiv.refl (Fin n)))]
  refine Finset.sum_congr rfl fun f _ => of_iso ⟨fV, g, hgraph, fun j => ?_⟩
  have hl : E.legs () = (D.legs ()).map g := hlegs ()
  change ((E.legs ()).filter fun l => f (g.symm l) = j) =
    ((D.legs ()).filter fun l => f l = j).map g
  rw [hl, List.filter_map]
  exact congrArg (List.map g) (List.filter_congr fun a _ => by simp)

/-- The sum over the lifts of the legs respects the relation STU. -/
theorem sum_liftLegs_stu (D : TangleDiagram Unit) (l₁ l₂ : List D.L) (p q : D.L) (hpq : p ≠ q)
    (hl : D.legs () = l₁ ++ p :: q :: l₂) :
    ∑ f : (D.fuse p q hpq).L → Fin n,
        of k (fun _ : Fin n => SiteKind.interval) ((D.fuse p q hpq).liftLegs f) =
      ∑ f : D.L → Fin n, of k (fun _ : Fin n => SiteKind.interval) (D.liftLegs f) -
        ∑ f : D.L → Fin n,
          of k (fun _ : Fin n => SiteKind.interval) ((D.permLegs (Equiv.swap p q)).liftLegs f) := by
  classical
  have hnd : (l₁ ++ p :: q :: l₂).Nodup := hl ▸ D.legs_nodup ()
  have hfix : ∀ x, x ∈ l₁ ∨ x ∈ l₂ → Equiv.swap p q x = x := by
    intro x hx
    obtain ⟨-, h2, hdis⟩ := List.nodup_append.mp hnd
    rw [List.nodup_cons, List.nodup_cons] at h2
    rcases hx with hx | hx
    · exact Equiv.swap_apply_of_ne_of_ne (hdis x hx p (by simp)) (hdis x hx q (by simp))
    · exact Equiv.swap_apply_of_ne_of_ne (fun e => h2.1 (List.mem_cons_of_mem _ (e ▸ hx)))
        (fun e => h2.2.1 (e ▸ hx))
  have hmap : (D.legs ()).map (Equiv.swap p q) = l₁ ++ q :: p :: l₂ := by
    have h1 : l₁.map (Equiv.swap p q) = l₁ :=
      (List.map_congr_left fun x hx => hfix x (Or.inl hx)).trans (List.map_id' l₁)
    have h2 : l₂.map (Equiv.swap p q) = l₂ :=
      (List.map_congr_left fun x hx => hfix x (Or.inr hx)).trans (List.map_id' l₂)
    rw [hl, List.map_append, List.map_cons, List.map_cons, Equiv.swap_apply_left,
      Equiv.swap_apply_right, h1, h2]
  have key : ∀ f : D.L → Fin n,
      of k (fun _ : Fin n => SiteKind.interval) (D.liftLegs f)
        - of k (fun _ : Fin n => SiteKind.interval) ((D.permLegs (Equiv.swap p q)).liftLegs f)
      = if f q = f p then
          of k (fun _ : Fin n => SiteKind.interval) ((D.fuse p q hpq).liftLegs fun j => f j.1)
        else 0 := by
    intro f
    by_cases hf : f q = f p
    · rw [if_pos hf]
      have hσ : ∀ x, f (Equiv.swap p q x) = f x := by
        intro x
        by_cases hxp : x = p
        · rw [hxp, Equiv.swap_apply_left, hf]
        · by_cases hxq : x = q
          · rw [hxq, Equiv.swap_apply_right, hf]
          · rw [Equiv.swap_apply_of_ne_of_ne hxp hxq]
      have e1 : (D.permLegs (Equiv.swap p q)).liftLegs f = (D.liftLegs f).permLegs (Equiv.swap p q) := by
        refine mk_legs_congr _ (funext fun j => ?_) ..
        change (((D.legs ()).map (Equiv.swap p q)).filter fun l => f l = j) =
          ((D.legs ()).filter fun l => f l = j).map (Equiv.swap p q)
        rw [List.filter_map]
        exact congrArg (List.map _) (List.filter_congr fun a _ => by simp [hσ a])
      have e2 : (D.liftLegs f).fuse p q hpq = (D.fuse p q hpq).liftLegs fun j => f j.1 := by
        refine mk_legs_congr _ (funext fun j => ?_) ..
        change (((D.legs ()).filter fun l => f l = j).filterMap
            fun l => if h : l ≠ q then some (⟨l, h⟩ : {l : D.L // l ≠ q}) else none) =
          (((D.legs ()).filterMap
            fun l => if h : l ≠ q then some (⟨l, h⟩ : {l : D.L // l ≠ q}) else none).filter
              fun l => f l.1 = j)
        rw [List.filterMap_filter, List.filter_filterMap]
        refine List.filterMap_congr fun a _ => ?_
        by_cases ha : a = q
        · simp [ha]
        · by_cases hj : f a = j <;> simp [ha, hj, Option.filter]
      have hlegs : (D.liftLegs f).legs (f p) =
          (l₁.filter fun l => f l = f p) ++ p :: q :: (l₂.filter fun l => f l = f p) := by
        change ((D.legs ()).filter fun l => f l = f p) = _
        rw [hl, List.filter_append, List.filter_cons_of_pos (by simp),
          List.filter_cons_of_pos (by simpa using hf)]
      rw [e1, ← e2]
      exact (of_stu (D.liftLegs f) hpq (Or.inl rfl) hlegs).symm
    · rw [if_neg hf]
      have e : (D.permLegs (Equiv.swap p q)).liftLegs f = D.liftLegs f := by
        refine mk_legs_congr _ (funext fun j => ?_) ..
        change (((D.legs ()).map (Equiv.swap p q)).filter fun l => f l = j) =
          (D.legs ()).filter fun l => f l = j
        rw [hmap, hl, List.filter_append, List.filter_append]
        congr 1
        by_cases hp : f p = j
        · have hq : ¬ f q = j := fun hq => hf (hq.trans hp.symm)
          simp [hp, hq]
        · by_cases hq : f q = j <;> simp [hp, hq]
      rw [e, sub_self]
  rw [← Finset.sum_sub_distrib, Finset.sum_congr rfl fun f _ => key f]
  refine Eq.symm ((Fintype.sum_equiv
    (Equiv.piSplitAt q fun _ => Fin n : (D.L → Fin n) ≃ Fin n × ((D.fuse p q hpq).L → Fin n)) _
    (fun x : Fin n × ((D.fuse p q hpq).L → Fin n) =>
      if x.1 = x.2 (⟨p, hpq⟩ : {l : D.L // l ≠ q}) then
        of k (fun _ : Fin n => SiteKind.interval) ((D.fuse p q hpq).liftLegs x.2)
      else 0) (fun f => rfl)).trans ?_)
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [Finset.sum_ite_eq' Finset.univ (g (⟨p, hpq⟩ : {l : D.L // l ≠ q})) fun _ =>
    of k (fun _ : Fin n => SiteKind.interval) ((D.fuse p q hpq).liftLegs g),
    if_pos (Finset.mem_univ _)]

/-- The map `Δ` that replaces the strand by `n` parallel strands: the linear map that sends the
class of a diagram on one oriented interval to the sum, over all ways of lifting each of its
legs to one of the `n` parallels, of the classes of the lifted diagrams, in which the legs of
each parallel keep the order that they had on the interval. It keeps the degree.

See more: bgrt-aarhus-integral-rational p.6
See more: bgrt-aarhus-integral-rational p.5
Convention: the doubling of a strand and its iterates `Δ_X`, on the skeleton of one interval, as used for `Δ_X ν`; the parallels are numbered and oriented as the interval; `n = 0` gives zero on diagrams with legs and the empty diagram on the empty one. -/
def parallelStrands :
    TangleSpace k (fun _ : Unit => SiteKind.interval) →ₗ[k]
      TangleSpace k (fun _ : Fin n => SiteKind.interval) :=
  TangleSpace.lift
    (fun D => ∑ f : D.L → Fin n, of k (fun _ : Fin n => SiteKind.interval) (D.liftLegs f))
    (sum_liftLegs_iso k n)
    (fun D v i j hij => by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun f _ => of_swapSlots (D.liftLegs f) v hij)
    (fun D v w hD hvw => by
      refine Eq.trans ?_ Finset.sum_add_distrib
      exact Finset.sum_congr rfl fun f _ => of_ihx (D.liftLegs f) hD hvw)
    (fun D _ l₁ l₂ p q hpq _ hl => sum_liftLegs_stu k n D l₁ l₂ p q hpq hl)
    (fun _ _ _ hs _ => nomatch hs)

/-- Replacing the strand by parallels keeps the degree. -/
theorem parallelStrands_mem_degreePart {d : ℕ}
    {x : TangleSpace k (fun _ : Unit => SiteKind.interval)}
    (hx : x ∈ TangleSpace.degreePart k (fun _ : Unit => SiteKind.interval) d) :
    parallelStrands k n x ∈ TangleSpace.degreePart k (fun _ : Fin n => SiteKind.interval) d := by
  have h : TangleSpace.degreePart k (fun _ : Unit => SiteKind.interval) d ≤
      (TangleSpace.degreePart k (fun _ : Fin n => SiteKind.interval) d).comap
        (parallelStrands k n) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨D, hD, rfl⟩
    have e : parallelStrands k n (of k _ D) =
        ∑ f : D.L → Fin n, of k (fun _ : Fin n => SiteKind.interval) (D.liftLegs f) :=
      lift_of _ _ _ _ _ _ D
    rw [SetLike.mem_coe, Submodule.mem_comap, e]
    exact Submodule.sum_mem _ fun f _ => Submodule.subset_span ⟨D.liftLegs f, hD, rfl⟩
  exact h hx

end Jacobi

end
