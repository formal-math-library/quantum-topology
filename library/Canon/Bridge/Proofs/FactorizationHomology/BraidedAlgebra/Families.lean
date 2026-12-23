/-
Families of embedded discs indexed by finite types, and their substitution on the half plane.
-/
import Canon.Bridge.Proofs.FactorizationHomology.BraidedAlgebra.HalfPlane

/-!
# Substitution of families of discs

A disc of a family embedded in the half plane, which is itself a disc, receives any family of discs
of the half plane.  Substituting in all discs at once gives a family indexed by the disjoint union
of the index sets; substitution is continuous, associative and has the whole half plane as unit.

## Main definitions

* `FactorizationHomology.Bridge.HalfPlane.Emb K`: positively embedded families indexed by `K`.
* `HalfPlane.Emb.select`: the discs selected by an injective map of indices.
* `HalfPlane.Emb.substitute`: substitution in all discs.
-/

open Set Topology Metric Filter Complex

noncomputable section

namespace FactorizationHomology.Bridge.HalfPlane

variable {I K L : Type} [TopologicalSpace I] [DiscreteTopology I] [TopologicalSpace K]
  [DiscreteTopology K] [TopologicalSpace L] [DiscreteTopology L]

/-- The positively embedded families of discs of the half plane indexed by `K`. -/
abbrev Emb (K : Type) [TopologicalSpace K] : Type :=
  {e : C(K × Canon.PlaneDisc, Carrier) // IsOpenEmbedding e ∧ ∀ i, ∀ z ∈ ball (0 : ℂ) 1,
    orientation.IsPositiveAt (Canon.discToPlane fun w => e (i, w)) z}

namespace Emb

instance locallyCompactSpace_planeDisc : LocallyCompactSpace Canon.PlaneDisc :=
  Metric.isOpen_ball.locallyCompactSpace

omit [DiscreteTopology K] in
/-- Families with the same discs are equal. -/
theorem ext' {e e' : Emb K} (h : ∀ i z, e.1 (i, z) = e'.1 (i, z)) : e = e' :=
  Subtype.ext (ContinuousMap.ext fun p => h p.1 p.2)

/-- The discs selected by an injective map of indices. -/
def select (u : L → K) (hu : Function.Injective u) : C(Emb K, Emb L) where
  toFun e := ⟨e.1.comp ⟨fun p => (u p.1, p.2),
      ((continuous_of_discreteTopology (f := u)).comp continuous_fst).prodMk continuous_snd⟩,
    e.2.1.comp ((IsOpenEmbedding.of_continuous_injective_isOpenMap continuous_of_discreteTopology
      hu fun _ _ => isOpen_discrete _).prodMap (Homeomorph.refl _).isOpenEmbedding),
    fun i => e.2.2 (u i)⟩
  continuous_toFun :=
    ((ContinuousMap.continuous_precomp _).comp continuous_subtype_val).subtype_mk _

@[simp]
theorem select_apply (u : L → K) (hu : Function.Injective u) (e : Emb K) (i : L)
    (z : Canon.PlaneDisc) : (select u hu e).1 (i, z) = e.1 (u i, z) :=
  rfl

variable {J : K → Type} [∀ i, TopologicalSpace (J i)] [∀ i, DiscreteTopology (J i)]

/-- The discs of the inner families, read inside the outer discs. -/
def inner (g : ∀ i, Emb (J i)) (p : (Σ i, J i) × Canon.PlaneDisc) : K × Canon.PlaneDisc :=
  (p.1.1, toDisc ((g p.1.1).1 (p.1.2, p.2)))

omit [DiscreteTopology K] in
/-- The inner discs vary continuously. -/
theorem continuous_inner (g : ∀ i, Emb (J i)) : Continuous (inner g) := by
  refine continuous_prod_of_discrete_left.2 fun q => ?_
  show Continuous fun z => (q.1, toDisc ((g q.1).1 (q.2, z)))
  exact continuous_const.prodMk
    (toDisc.continuous.comp ((g q.1).1.continuous.comp (Continuous.prodMk_right q.2)))

/-- The inner discs form an open embedding. -/
theorem isOpenEmbedding_inner (g : ∀ i, Emb (J i)) : IsOpenEmbedding (inner g) := by
  refine .of_continuous_injective_isOpenMap (continuous_inner g) ?_ fun U hU => ?_
  · rintro ⟨⟨i, j⟩, z⟩ ⟨⟨i', j'⟩, z'⟩ h
    obtain rfl : i = i' := congrArg Prod.fst h
    have h' := (g i).2.1.injective (toDisc.injective (congrArg Prod.snd h))
    obtain ⟨rfl, rfl⟩ := Prod.mk.injEq .. ▸ h'
    rfl
  · have hop : ∀ q : Σ i, J i, IsOpenEmbedding fun z => toDisc ((g q.1).1 (q.2, z)) := fun q =>
      toDisc.isOpenEmbedding.comp ((g q.1).2.1.comp
        ⟨isEmbedding_prodMkRight q.2, by
          rw [show range (Prod.mk q.2) = ({q.2} : Set (J q.1)) ×ˢ (univ : Set Canon.PlaneDisc) by
            ext ⟨j, z⟩; simp [eq_comm]]
          exact (isOpen_discrete _).prod isOpen_univ⟩)
    have hU' : inner g '' U = ⋃ q : Σ i, J i, {q.1} ×ˢ
        ((fun z => toDisc ((g q.1).1 (q.2, z))) '' {z | (q, z) ∈ U}) := by
      ext ⟨i, w⟩
      simp only [mem_image, mem_iUnion, mem_prod, mem_singleton_iff, mem_ofPred_eq]
      constructor
      · rintro ⟨⟨q, z⟩, hz, e⟩
        exact ⟨q, (congrArg Prod.fst e).symm, z, hz, congrArg Prod.snd e⟩
      · rintro ⟨q, rfl, z, hz, rfl⟩
        exact ⟨(q, z), hz, rfl⟩
    rw [hU']
    exact isOpen_iUnion fun q => (isOpen_discrete _).prod
      ((hop q).isOpenMap _ (hU.preimage (continuous_const.prodMk continuous_id)))

omit [DiscreteTopology K] [∀ i, DiscreteTopology (J i)] in
/-- The inner discs are positive. -/
theorem isPositiveAt_inner (e : Emb K) (g : ∀ i, Emb (J i)) (q : Σ i, J i) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) :
    orientation.IsPositiveAt (Canon.discToPlane fun w => e.1 (inner g (q, w))) z := by
  obtain ⟨i, j⟩ := q
  let f : ℂ → ℂ := fun w => (toDisc (Canon.discToPlane (fun v => (g i).1 (j, v)) w) : ℂ)
  have hg := (g i).2.2 j z hz
  have hf : Canon.IsPlaneOrientationPreservingAt f z :=
    isPlaneOrientationPreservingAt_toDisc_comp hg
  have hfc : ContinuousAt f z :=
    (continuous_subtype_val.comp toDisc.continuous).continuousAt.comp hg.2.1
  have hfz : f z ∈ ball (0 : ℂ) 1 := (toDisc _).2
  let h := Canon.discToPlane fun v => e.1 (i, v)
  have hc : ContinuousOn h (ball (0 : ℂ) 1) := by
    refine continuousOn_iff_continuous_domRestrict.2 ?_
    refine (e.1.continuous.comp (Continuous.prodMk_right i)).congr fun w => ?_
    exact (Canon.discToPlane_coe _ w).symm
  have hi : InjOn h (ball (0 : ℂ) 1) := fun v hv w hw e' => by
    simp only [h, Canon.discToPlane, dif_pos hv, dif_pos hw] at e'
    exact congrArg (fun p : K × Canon.PlaneDisc => (p.2 : ℂ)) (e.2.1.injective e')
  refine ((e.2.2 i _ hfz).comp hf hfc (isOpen_ball.mem_nhds hfz) hc hi).congr ?_
  refine (isOpen_ball.eventually_mem hz).mono fun w hw => ?_
  simp only [Function.comp_apply, f, inner, Canon.discToPlane, dif_pos hw]
  rw [dif_pos (Subtype.coe_prop _)]

/-- Substitution of families in all discs of a family. -/
def substitute : C(Emb K × (∀ i, Emb (J i)), Emb (Σ i, J i)) where
  toFun p := ⟨p.1.1.comp ⟨inner p.2, continuous_inner p.2⟩,
    p.1.2.1.comp (isOpenEmbedding_inner p.2), fun q _ hz => isPositiveAt_inner p.1 p.2 q hz⟩
  continuous_toFun := by
    refine continuous_induced_rng.2 (ContinuousMap.continuous_of_continuous_uncurry _ ?_)
    refine continuous_eval.comp (((continuous_subtype_val.comp
      (continuous_fst.comp continuous_fst))).prodMk ?_)
    have h : Continuous fun x : (Σ i, J i) × ((Emb K × (∀ i, Emb (J i))) × Canon.PlaneDisc) =>
        inner x.2.1.2 (x.1, x.2.2) :=
      continuous_prod_of_discrete_left.2 fun q => by
        show Continuous fun x : (Emb K × (∀ i, Emb (J i))) × Canon.PlaneDisc =>
          (q.1, toDisc ((x.1.2 q.1).1 (q.2, x.2)))
        exact continuous_const.prodMk (toDisc.continuous.comp (continuous_eval.comp
          ((continuous_subtype_val.comp ((continuous_apply q.1).comp
            (continuous_snd.comp continuous_fst))).prodMk
            (continuous_const.prodMk continuous_snd))))
    exact h.comp ((continuous_fst.comp continuous_snd).prodMk
      (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))

@[simp]
theorem substitute_apply (e : Emb K) (g : ∀ i, Emb (J i)) (q : Σ i, J i) (z : Canon.PlaneDisc) :
    (substitute (e, g)).1 (q, z) = e.1 (q.1, toDisc ((g q.1).1 (q.2, z))) :=
  rfl

/-- The whole half plane as a family with one member. -/
def one [Unique I] : Emb I :=
  select (fun _ => (0 : Fin 1)) (fun a b _ => Subsingleton.elim a b) whole

@[simp]
theorem one_apply [Unique I] (i : I) (z : Canon.PlaneDisc) :
    (one (I := I)).1 (i, z) = toDisc.symm z :=
  rfl

end Emb

end FactorizationHomology.Bridge.HalfPlane
