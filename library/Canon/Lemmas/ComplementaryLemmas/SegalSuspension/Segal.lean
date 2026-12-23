import Canon.Lemmas.ComplementaryLemmas.SegalSuspension.Basic

/-!
# Suspensions are Segal categories

The Segal maps of the suspension of a space are isomorphisms: a chain of edges has at most one edge
between the two objects, and its point of the space determines the chain.

## Main results

* `ComplementaryLemmas.isSegalCategory_suspension`: the suspension of a space is a Segal category.
-/

universe u

open CategoryTheory Limits Opposite Simplicial SimplexCategory DeltaGeneratedQuillen Topology

noncomputable section

namespace ComplementaryLemmas

variable {W : Type u} [TopologicalSpace W] {n : ℕ}

/-- The vertices of a point of the target of a Segal map. -/
def spineVertex (i : Fin (n + 1)) : C((suspension W).segalTarget n, SuspensionLevel W 0) :=
  (DeltaGeneratedSpace.counitMap _).comp
    (Multiequalizer.ι ((suspension W).spineIndex n) (.inl i)).hom.hom

/-- The edges of a point of the target of a Segal map. -/
def spineEdge (i : Fin n) : C((suspension W).segalTarget n, suspension W _⦋1⦌) :=
  (Multiequalizer.ι ((suspension W).spineIndex n) (.inr i)).hom.hom

theorem source_spineEdge (i : Fin n) (t : (suspension W).segalTarget n) :
    (show SuspensionLevel W 1 from spineEdge i t).1.down 0 =
      (spineVertex i.castSucc t).1.down 0 :=
  congrArg (fun f : (suspension W).segalTarget n ⟶ suspension W _⦋0⦌ =>
    (show SuspensionLevel W 0 from f.hom.hom t).1.down 0)
    (Multiequalizer.condition ((suspension W).spineIndex n) (.inl i))

theorem target_spineEdge (i : Fin n) (t : (suspension W).segalTarget n) :
    (show SuspensionLevel W 1 from spineEdge i t).1.down 1 = (spineVertex i.succ t).1.down 0 :=
  congrArg (fun f : (suspension W).segalTarget n ⟶ suspension W _⦋0⦌ =>
    (show SuspensionLevel W 0 from f.hom.hom t).1.down 0)
    (Multiequalizer.condition ((suspension W).spineIndex n) (.inr i))

/-- The monotone map of a point of the target of a Segal map. -/
def spineOrder (t : (suspension W).segalTarget n) : Fin (n + 1) →o Fin 2 :=
  ⟨fun i => (spineVertex i t).1.down 0, Fin.monotone_iff_le_succ.2 fun i => by
    rw [← source_spineEdge, ← target_spineEdge]
    exact (show SuspensionLevel W 1 from spineEdge i t).1.down.monotone (Fin.zero_le _)⟩

/-- A monotone map to `[1]` that is not constant jumps somewhere. -/
theorem exists_jump (p : Fin (n + 1) →o Fin 2) (h : p 0 < p (Fin.last n)) :
    ∃ j : Fin n, p j.castSucc = 0 ∧ p j.succ = 1 := by
  by_contra! hj
  have h0 : p 0 = 0 := by omega
  have key (i) : p i = 0 := Fin.induction h0 (fun j hp => by have := hj j hp; omega) i
  rw [key, key] at h
  exact lt_irrefl _ h

/-- A monotone map to `[1]` jumps only once. -/
theorem jump_unique {p : Fin (n + 1) →o Fin 2} {i j : Fin n} (hi : p i.castSucc = 0 ∧ p i.succ = 1)
    (hj : p j.castSucc = 0 ∧ p j.succ = 1) : i = j := by
  by_contra hij
  rcases lt_or_gt_of_ne hij with h | h
  · have := p.monotone (show i.succ ≤ j.castSucc from h)
    rw [hi.2, hj.1] at this
    exact absurd this (by decide)
  · have := p.monotone (show j.succ ≤ i.castSucc from h)
    rw [hj.2, hi.1] at this
    exact absurd this (by decide)

/-- The point of `W` of a point of the target of a Segal map. -/
def spinePoint (q : Fin (n + 1) →o Fin 2) (t : (suspension W).segalTarget n)
    (hq : spineOrder t = q) (h : PLift (q 0 < q (Fin.last n))) : W :=
  ofHomFiber ⟨spineEdge (exists_jump q h.down).choose t,
    suspensionLevel_ext ((source_spineEdge _ t).trans
      ((congrArg (fun p : Fin (n + 1) →o Fin 2 => p _) hq).trans
        (exists_jump q h.down).choose_spec.1)),
    suspensionLevel_ext ((target_spineEdge _ t).trans
      ((congrArg (fun p : Fin (n + 1) →o Fin 2 => p _) hq).trans
        (exists_jump q h.down).choose_spec.2))⟩

/-- The inverse of a Segal map of a suspension, on points. -/
def spineInverse (t : (suspension W).segalTarget n) : SuspensionLevel W n :=
  ⟨⟨spineOrder t⟩, spinePoint _ t rfl⟩

theorem spineInverse_eq {q : Fin (n + 1) →o Fin 2} (t : (suspension W).segalTarget n)
    (hq : spineOrder t = q) : spineInverse t = ⟨⟨q⟩, spinePoint q t hq⟩ := by
  subst hq
  rfl

theorem continuous_spineInverse : Continuous (spineInverse (W := W) (n := n)) := by
  refine continuous_iff_continuousAt.2 fun t => ?_
  let q := spineOrder t
  let N : Set ((suspension W).segalTarget n) := {t' | spineOrder t' = q}
  have hN : IsOpen N := by
    have : DiscreteTopology (SuspensionLevel W 0) := discreteTopology_suspensionLevel
    have h : N = ⋂ i, spineVertex i ⁻¹' {y | y.1.down 0 = q i} := Set.ext fun t' => by
      simp only [Set.mem_iInter]
      exact ⟨fun h i => congrArg (fun p : Fin (n + 1) →o Fin 2 => p i) h, fun h =>
        OrderHom.ext _ _ (funext h)⟩
    rw [h]
    exact isOpen_iInter_of_finite fun i => (isOpen_discrete _).preimage (spineVertex i).continuous
  refine ContinuousOn.continuousAt (s := N) ?_ (hN.mem_nhds rfl)
  rw [continuousOn_iff_continuous_domRestrict]
  refine Continuous.congr (f := fun t' : N => (⟨⟨q⟩, spinePoint q t'.1 t'.2⟩ : SuspensionLevel W n))
    ?_ fun t' => (spineInverse_eq t'.1 t'.2).symm
  refine (continuous_sigmaMk (i := ULift.up.{u} q)).comp (continuous_pi fun h => ?_)
  exact ofHomFiber.continuous.comp (((spineEdge _).continuous.comp
    continuous_subtype_val).subtype_mk _)

omit [TopologicalSpace W] in
/-- The edges of a suspension are determined by their ends and their points of `W`. -/
theorem suspensionEdge_ext {e e' : SuspensionLevel W 1} (h0 : e.1.down 0 = e'.1.down 0)
    (h1 : e.1.down 1 = e'.1.down 1) (h : ∀ k k', e.2 k = e'.2 k') : e = e' := by
  obtain ⟨⟨p⟩, x⟩ := e
  obtain ⟨⟨q⟩, y⟩ := e'
  obtain rfl : p = q := OrderHom.ext _ _ (funext fun i => by fin_cases i; exacts [h0, h1])
  exact congrArg (Sigma.mk _) (funext fun k => h k k)

theorem spinePoint_eq (q : Fin (n + 1) →o Fin 2) (t : (suspension W).segalTarget n)
    (hq : spineOrder t = q) (h : PLift (q 0 < q (Fin.last n))) {i : Fin n}
    (hi : q i.castSucc = 0 ∧ q i.succ = 1) (k) :
    spinePoint q t hq h = (show SuspensionLevel W 1 from spineEdge i t).2 k := by
  obtain rfl : (exists_jump q h.down).choose = i :=
    jump_unique (exists_jump q h.down).choose_spec hi
  rfl

theorem segalMap_ι_vertex {X : SimplicialObject DeltaGenerated.{u}} (i : Fin (n + 1)) :
    X.segalMap n ≫ Multiequalizer.ι (X.spineIndex n) (.inl i) =
      X.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i).op := by
  unfold SimplicialObject.segalMap
  exact Multiequalizer.lift_ι _ _ _ _ _

theorem segalMap_ι_edge {X : SimplicialObject DeltaGenerated.{u}} (i : Fin n) :
    X.segalMap n ≫ Multiequalizer.ι (X.spineIndex n) (.inr i) = X.map (mkOfSucc i).op := by
  unfold SimplicialObject.segalMap
  exact Multiequalizer.lift_ι _ _ _ _ _

/-- The Segal maps of a suspension are isomorphisms. -/
theorem isIso_segalMap_suspension : IsIso ((suspension W).segalMap n) := by
  let G : (suspension W).segalTarget n ⟶ suspension W _⦋n⦌ := ObjectProperty.homMk
    (TopCat.ofHom (DeltaGeneratedSpace.liftMap ⟨spineInverse, continuous_spineInverse⟩))
  refine ⟨G, ?_, ?_⟩
  · ext x
    have hv (i : Fin (n + 1)) : (spineVertex i (((suspension W).segalMap n).hom.hom x)).1.down 0 =
        (show SuspensionLevel W n from x).1.down i :=
      congrArg (fun f : suspension W _⦋n⦌ ⟶ suspension W _⦋0⦌ =>
        (show SuspensionLevel W 0 from f.hom.hom x).1.down 0) (segalMap_ι_vertex i)
    have he (i : Fin n) : spineEdge i (((suspension W).segalMap n).hom.hom x) =
        ((suspension W).map (mkOfSucc i).op).hom.hom x :=
      congrArg (fun f : suspension W _⦋n⦌ ⟶ suspension W _⦋1⦌ => f.hom.hom x) (segalMap_ι_edge i)
    have hq : spineOrder (((suspension W).segalMap n).hom.hom x) =
        (show SuspensionLevel W n from x).1.down := OrderHom.ext _ _ (funext hv)
    refine (spineInverse_eq _ hq).trans (Sigma.ext rfl (heq_of_eq (funext fun h => ?_)))
    obtain ⟨i, hi⟩ := exists_jump _ h.down
    have key {e e' : SuspensionLevel W 1} (h : e = e') (k') :
        e.2 ⟨h ▸ PLift.down k'⟩ = e'.2 k' := by
      subst h
      rfl
    exact (spinePoint_eq _ _ hq h hi _).trans (key (he i) ⟨by
      change (show SuspensionLevel W n from x).1.down i.castSucc <
        (show SuspensionLevel W n from x).1.down i.succ
      rw [hi.1, hi.2]
      exact zero_lt_one⟩)
  · refine Multiequalizer.hom_ext _ _ _ ?_
    rintro (i | i)
    · rw [Category.assoc, segalMap_ι_vertex, Category.id_comp]
      ext t
      exact suspensionLevel_ext rfl
    · rw [Category.assoc, segalMap_ι_edge, Category.id_comp]
      ext t
      refine suspensionEdge_ext (source_spineEdge i t).symm (target_spineEdge i t).symm
        fun k k' => ?_
      have hk : spineOrder t i.castSucc < spineOrder t i.succ := k.down
      exact spinePoint_eq _ t rfl ⟨((spineOrder t).monotone (Fin.zero_le _)).trans_lt
        (hk.trans_le ((spineOrder t).monotone (Fin.le_last _)))⟩ ⟨by omega, by omega⟩ k'

/-- The suspension of a space is a Segal category. -/
theorem isSegalCategory_suspension : (suspension W).IsSegalCategory :=
  ⟨discreteTopology_suspension, fun n => by
    have := isIso_segalMap_suspension (W := W) (n := n)
    exact isPiBijective_of_inverse _ (inv ((suspension W).segalMap n)).hom.hom
      (congrArg (fun f => f.hom.hom) (IsIso.hom_inv_id ((suspension W).segalMap n)))
      (congrArg (fun f => f.hom.hom) (IsIso.inv_hom_id ((suspension W).segalMap n)))⟩

end ComplementaryLemmas
