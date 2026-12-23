/-
The homomorphism that a disjoint box map induces on the cohomology of wedges of spheres.
-/
import Canon.Lemmas.BoxMap.Grow
import Canon.Lemmas.BoxMap.WedgeCohomology

/-!
# Disjoint box maps on cohomology

Let `(A, s, t)` be a correspondence from `X` to `Y` with finitely many labels and `e` a
collection of little boxes for it.  The disjoint box map `BoxMap.induced s t e` acts on the
cohomology of the wedges of spheres, relative to the base points, by the matrix of the
correspondence: the restriction to the sphere of `x` of the pull-back of a class `c` is the sum,
over the labels `a` with `s a = x`, of the restrictions of `c` to the spheres of `t a`.

The proof factors the box map through the wedge of the spheres of the labels,
`induced s t e = Wedge.map t ∘ induced s id e`, and writes a class of that wedge as the sum of
the pull-backs, by the projections, of its restrictions to the spheres.  The projection to the
sphere of a label `a`, after the box map and the inclusion of the sphere of `x`, is the box map
of the box of `a` alone when `s a = x`, which is homotopic to the identity by growing the box,
and the constant map otherwise.

## Main results

* `BoxMap.mapsTo_induced`: a disjoint box map is a map of pointed spaces.
* `BoxMap.proj_induced_incl`, `BoxMap.proj_induced_incl_of_ne`: the box map between two
  spheres.
* `BoxMap.relativeCohomology_map_induced_id`: the box map of one little box on one sphere
  induces the identity.
* `BoxMap.relativeCohomology_map_incl_map_induced`: the matrix of a disjoint box map.
-/

universe u v w

namespace BoxMap

open AlgebraicTopology

variable {k : ℕ} {A : Type u} {X : Type u} {Y : Type u}

/-- The disjoint box map sends the base point to the base point. -/
theorem mapsTo_induced [Finite A] (s : A → X) (t : A → Y) (e : Config k s) :
    Set.MapsTo (induced s t e) {(Wedge.base : Wedge X k)} {(Wedge.base : Wedge Y k)} :=
  fun z hz => by
    rw [Set.mem_singleton_iff] at hz ⊢
    rw [hz, induced_base]

/-- The collection of one little box in the unit box of the set with one element: the box of
the label `a` of a collection `e`. -/
def Config.single {s : A → X} (e : Config k s) (a : A) :
    Config k (id : PUnit.{u + 1} → PUnit.{u + 1}) :=
  e.reindex (fun _ => a) (fun _ _ _ => Subsingleton.elim _ _) id fun _ _ _ => rfl

/-- **The box map from the sphere of `s a` to the sphere of the label `a`.**  The inclusion of
the sphere of `s a`, followed by the disjoint box map to the wedge of the spheres of the labels
and the projection to the sphere of `a`, is the box map of the box of `a` alone. -/
theorem proj_induced_incl [Finite A] (s : A → X) (e : Config k s) (a : A)
    (z : Wedge PUnit.{u + 1} k) :
    Wedge.proj k a (induced s id e (Wedge.incl k (s a) z)) = induced id id (e.single a) z := by
  induction z using Wedge.ind with
  | hbase => exact Wedge.proj_base k a
  | hmk u p =>
    change Wedge.proj k a (induced s id e (Wedge.mk (s a) p)) =
      induced id id (e.single a) (Wedge.mk PUnit.unit p)
    by_cases hp : ∀ j, e.lower a j < p j ∧ (p j : ℝ) < e.upper a j
    · rw [induced_mk_of_mem s id e a p hp, id, Wedge.proj_mk_self]
      exact (induced_mk_of_mem id id (e.single a) PUnit.unit p hp).symm
    · rw [induced_mk_of_forall_not id id (e.single a) PUnit.unit p fun _ _ => hp]
      by_cases hex : ∃ b, s b = s a ∧ ∀ j, e.lower b j < p j ∧ (p j : ℝ) < e.upper b j
      · obtain ⟨b, hb, hpb⟩ := hex
        rw [← hb, induced_mk_of_mem s id e b p hpb]
        refine Wedge.proj_mk_of_ne (fun hba => hp ?_) _
        rw [← show b = a from hba]
        exact hpb
      · rw [induced_mk_of_forall_not s id e (s a) p fun b hb hpb => hex ⟨b, hb, hpb⟩]
        exact Wedge.proj_base k a

/-- **The box map from the sphere of `x` to the sphere of a label not over `x`** is constant:
the inclusion of the sphere of `x`, followed by the disjoint box map to the wedge of the spheres
of the labels and the projection to the sphere of a label `a` with `s a ≠ x`, sends every point
to the base point. -/
theorem proj_induced_incl_of_ne [Finite A] (s : A → X) (e : Config k s) {a : A} {x : X}
    (h : s a ≠ x)
    (z : Wedge PUnit.{u + 1} k) :
    Wedge.proj k a (induced s id e (Wedge.incl k x z)) = Wedge.base := by
  induction z using Wedge.ind with
  | hbase => exact Wedge.proj_base k a
  | hmk u p =>
    change Wedge.proj k a (induced s id e (Wedge.mk x p)) = Wedge.base
    by_cases hex : ∃ b, s b = x ∧ ∀ j, e.lower b j < p j ∧ (p j : ℝ) < e.upper b j
    · obtain ⟨b, rfl, hpb⟩ := hex
      rw [induced_mk_of_mem s id e b p hpb]
      exact Wedge.proj_mk_of_ne (fun hba => h (congrArg s (show b = a from hba).symm)) _
    · rw [induced_mk_of_forall_not s id e x p fun b hb hpb => hex ⟨b, hb, hpb⟩]
      exact Wedge.proj_base k a

variable (R : Type w) [CommRing R] (M : Type v) [AddCommGroup M] [Module R M]

/-- **The box map of one little box on one sphere induces the identity on cohomology**: it is
homotopic to the identity, by the homotopy that grows the box to the unit box and fixes the
base point. -/
theorem relativeCohomology_map_induced_id (e : Config k (id : PUnit.{u + 1} → PUnit.{u + 1}))
    (m : ℕ) :
    relativeCohomology.map R M m (induced id id e)
      (mapsTo_induced id id e) = LinearMap.id := by
  obtain ⟨H, h0, h1, hH⟩ := exists_homotopy_induced_unit id id e Function.injective_id
  have hid : Set.MapsTo (ContinuousMap.id (Wedge PUnit.{u + 1} k)) {Wedge.base} {Wedge.base} :=
    fun _ h => h
  rw [← relativeCohomology.map_id R M {(Wedge.base : Wedge PUnit.{u + 1} k)} m hid]
  refine relativeCohomology.map_eq_of_homotopy R M m _ hid H h0 (fun z => ?_) fun τ z hz => ?_
  · rw [h1]
    induction z using Wedge.ind with
    | hbase => rfl
    | hmk u p => exact induced_unit id Function.injective_id id PUnit.unit p
  · rw [Set.mem_singleton_iff] at hz ⊢
    rw [hz, hH]

/-- **A disjoint box map acts on cohomology by the matrix of its correspondence.**  For a
correspondence `(A, s, t)` from `X` to `Y` with finitely many labels, a collection `e` of
little boxes and a class `c` of the wedge of the spheres of `Y`, the restriction to the sphere
of `x` of the pull-back of `c` by the disjoint box map is the sum over the labels `a` with
`s a = x` of the restrictions of `c` to the spheres of `t a`. -/
theorem relativeCohomology_map_incl_map_induced [Module.Finite R M] [Fintype A] [DecidableEq X]
    (s : A → X) (t : A → Y) (e : Config k s) (m : ℕ) (x : X)
    (c : relativeCohomology R (Wedge Y k) M {(Wedge.base : Wedge Y k)} m) :
    relativeCohomology.map R M m (Wedge.incl k x) (Wedge.mapsTo_incl k x)
        (relativeCohomology.map R M m (induced s t e)
          (mapsTo_induced s t e) c) =
      ∑ a ∈ Finset.univ.filter fun a => s a = x,
        relativeCohomology.map R M m (Wedge.incl k (t a)) (Wedge.mapsTo_incl k (t a)) c := by
  -- the box map to the wedge of the spheres of the labels, and the relabelling by `t`
  let f : C(Wedge X k, Wedge A k) := induced s id e
  let g : C(Wedge A k, Wedge Y k) := ⟨Wedge.map t, Wedge.continuous_map t⟩
  have hf : Set.MapsTo f {(Wedge.base : Wedge X k)} {(Wedge.base : Wedge A k)} :=
    mapsTo_induced s id e
  have hg : Set.MapsTo g {(Wedge.base : Wedge A k)} {(Wedge.base : Wedge Y k)} := fun z hz => by
    rw [Set.mem_singleton_iff] at hz ⊢
    rw [hz]
    rfl
  have hgf : induced s t e =
      g.comp f := ContinuousMap.ext fun z => (map_induced t s id e z).symm
  have hgfm : Set.MapsTo (g.comp f) {(Wedge.base : Wedge X k)} {(Wedge.base : Wedge Y k)} :=
    hg.comp hf
  rw [relativeCohomology.map_congr R M m (mapsTo_induced s t e) hgfm hgf,
    relativeCohomology.map_comp R M m g f hg hf hgfm, LinearMap.comp_apply]
  -- the class of the wedge of the labels is the sum of its parts on the spheres
  have hd := Wedge.relativeCohomology_eq_sum_map_proj R M k m (relativeCohomology.map R M m g hg c)
  rw [hd, map_sum, map_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hga : g.comp (Wedge.incl k a) = Wedge.incl k (t a) :=
    ContinuousMap.ext fun z => Wedge.map_map t (fun _ => a) z
  have hgi : Set.MapsTo (g.comp (Wedge.incl k a)) {(Wedge.base : Wedge PUnit.{u + 1} k)}
      {(Wedge.base : Wedge Y k)} := hg.comp (Wedge.mapsTo_incl k a)
  rw [relativeCohomology.map_map R M m g (Wedge.incl k a) hg (Wedge.mapsTo_incl k a) c hgi,
    relativeCohomology.map_congr R M m hgi (Wedge.mapsTo_incl k (t a)) hga]
  have hpf : Set.MapsTo ((Wedge.proj k a).comp f) {(Wedge.base : Wedge X k)}
      {(Wedge.base : Wedge PUnit.{u + 1} k)} := (Wedge.mapsTo_proj k a).comp hf
  have hpfi : Set.MapsTo (((Wedge.proj k a).comp f).comp (Wedge.incl k x))
      {(Wedge.base : Wedge PUnit.{u + 1} k)} {(Wedge.base : Wedge PUnit.{u + 1} k)} :=
    hpf.comp (Wedge.mapsTo_incl k x)
  rw [relativeCohomology.map_map R M m (Wedge.proj k a) f (Wedge.mapsTo_proj k a) hf _ hpf,
    relativeCohomology.map_map R M m ((Wedge.proj k a).comp f) (Wedge.incl k x) hpf
      (Wedge.mapsTo_incl k x) _ hpfi]
  split_ifs with hax
  · subst hax
    have hone : ((Wedge.proj k a).comp f).comp (Wedge.incl k (s a)) =
        (induced id id (e.single a)) :=
      ContinuousMap.ext fun z => proj_induced_incl s e a z
    rw [relativeCohomology.map_congr R M m hpfi (mapsTo_induced id id (e.single a)) hone,
      relativeCohomology_map_induced_id, LinearMap.id_apply]
  · rw [relativeCohomology.map_eq_zero_of_forall_mem R M m _ hpfi fun z =>
      proj_induced_incl_of_ne s e hax z, LinearMap.zero_apply]

end BoxMap
