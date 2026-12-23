/-
The little disks operad of a `G`-universe, as the colimit of the operads of little disks in its
subrepresentations.
-/
import Canon.AlgebraicTopology.Operad.Basic
import Canon.AlgebraicTopology.Operad.LittleDisks.Composition
import Canon.Topology.GUniverse
import Canon.Lemmas.AlgebraicTopology.LittleDiskColimit
import Canon.Lemmas.Topology.UniverseSubrepSequence

/-!
# The little disks operad `D(U)`

Let `U` be a `G`-universe.  For a nonzero finite-dimensional subrepresentation `V` of `U` the
space `D_V(U)_n` consists of the `n`-tuples of little disks `v ↦ a v + b` in the unit disk of `V`
whose images have pairwise disjoint interiors, with the topology of the parameters `(a, b)`.
These spaces form a `G`-operad `D_V(U)`, and for `V ⊆ W` the operad `D_V(U)` maps to `D_W(U)` by
reading the disk `v ↦ a v + b` as the disk `w ↦ a w + b`.  The little disks operad `D(U)` is the
colimit of the operads `D_V(U)` along these maps.

Every tuple of little disks in the unit disk of `U` lies in a finite-dimensional
subrepresentation, so the `n`-th space of the colimit is carried by the set of the `n`-tuples of
nonoverlapping little disks of `U`, with the colimit topology of the spaces `D_V(U)_n`.

## Main definitions

* `GOperad.LittleDisksSpace 𝒰 n`: the space `D(U)_n`.
* `GOperad.littleDisksOfRep 𝒰`: the little disks operad `D(U)` of the universe `𝒰`.
-/

noncomputable section

namespace GOperad

universe u v

open Function Topology Operad

variable {G : Type v} [Group G] [TopologicalSpace G] {U : Type u} [NormedAddCommGroup U]
  [InnerProductSpace ℝ U]

/-- The space `D(U)_n = colim_V D_V(U)_n` of a `G`-universe `U`.  Its points are the `n`-tuples of
little disks in the unit disk of `U` with pairwise disjoint interiors; the centres of such a
tuple lie in a nonzero finite-dimensional subrepresentation `V`, so that the tuple comes from
`D_V(U)_n`. -/
def LittleDisksSpace (_𝒰 : Topology.GUniverse G U) (n : ℕ) : Type u :=
  LittleDiskConfig U n

/-- The colimit topology of `D(U)_n`: the finest topology for which the maps
`D_V(U)_n → D(U)_n` are continuous, `V` running through the nonzero finite-dimensional
subrepresentations of `U` and `D_V(U)_n` being a subspace of the `n`-fold product of the
parameters `(a, b)`. -/
instance LittleDisksSpace.instTopologicalSpace (𝒰 : Topology.GUniverse G U) (n : ℕ) :
    TopologicalSpace (LittleDisksSpace 𝒰 n) :=
  ⨆ V : {V : Submodule ℝ U // V ≠ ⊥ ∧ FiniteDimensional ℝ V ∧ ∀ g, ∀ v ∈ V, 𝒰.act g v ∈ V},
    .coinduced (LittleDiskConfig.map V.1.subtypeₗᵢ (j := n)) inferInstance

namespace LittleDisksSpace

variable (𝒰 : Topology.GUniverse G U)

/-- The map `D_V(U)_n → D(U)_n` is continuous. -/
theorem continuous_map_subtypeₗᵢ
    (V : {V : Submodule ℝ U // V ≠ ⊥ ∧ FiniteDimensional ℝ V ∧ ∀ g, ∀ v ∈ V, 𝒰.act g v ∈ V})
    (n : ℕ) : Continuous (X := LittleDiskConfig V.1 n) (Y := LittleDisksSpace 𝒰 n)
      (LittleDiskConfig.map V.1.subtypeₗᵢ) :=
  continuous_iSup_rng (i := V) continuous_coinduced_rng

/-- The space `D(U)_n` is the colimit of the spaces `D_{A m}(U)_n` along an expanding sequence
of subrepresentations `A m` into whose terms every finite-dimensional subspace falls. -/
theorem isSeqColimit {A : ℕ → Submodule ℝ U} (hmono : Monotone A)
    (hA : ∀ m, A m ≠ ⊥ ∧ FiniteDimensional ℝ (A m) ∧ ∀ g, ∀ v ∈ A m, 𝒰.act g v ∈ A m)
    (hcof : ∀ W : Submodule ℝ U, FiniteDimensional ℝ W → ∃ m, W ≤ A m) (n : ℕ) :
    IsSeqUnion (X := LittleDisksSpace 𝒰 n) (fun m ↦ LittleDiskConfig (A m) n)
      fun m ↦ LittleDiskConfig.map (A m).subtypeₗᵢ :=
  LittleDiskConfig.isSeqColimit_iSup_coinduced
    (fun V : {V : Submodule ℝ U // V ≠ ⊥ ∧ FiniteDimensional ℝ V ∧
      ∀ g, ∀ v ∈ V, 𝒰.act g v ∈ V} ↦ V.1) (fun m ↦ ⟨A m, hA m⟩) hmono
    (fun V ↦ hcof V.1 V.2.2.1) (fun x ↦ (hcof (ℝ ∙ x) inferInstance).imp fun _ h ↦
      h (Submodule.mem_span_singleton_self x)) n

/-- Reordering the entries is continuous on `D(U)`. -/
theorem continuous_relabel {m n : ℕ} (e : Fin m ≃ Fin n) :
    Continuous (X := LittleDisksSpace 𝒰 m) (Y := LittleDisksSpace 𝒰 n) fun c ↦
      ⟨c.1 ∘ e.symm, c.2.comp_of_injective e.symm.injective⟩ :=
  continuous_iSup_dom.2 fun V ↦ continuous_coinduced_dom.2
    ((continuous_map_subtypeₗᵢ 𝒰 V n).comp (LittleDiskConfig.continuous_relabel e))

/-- The composition of configurations is continuous on `D(U)`. -/
theorem continuous_comp {k : ℕ} (js : Fin k → ℕ) :
    Continuous (X := LittleDisksSpace 𝒰 k × (∀ i, LittleDisksSpace 𝒰 (js i)))
      (Y := LittleDisksSpace 𝒰 (∑ i, js i)) fun p ↦ LittleDiskConfig.comp js p.1 p.2 := by
  obtain ⟨A, hmono, hA, hcof⟩ := 𝒰.exists_monotone_subrep_seq
  have hlc : ∀ m n, LocallyCompactSpace (LittleDiskConfig (A m) n) := fun m n ↦
    have := (hA m).2.1
    LittleDiskConfig.locallyCompactSpace
  have hseq := isSeqColimit 𝒰 hmono hA hcof
  refine ((hseq k).prod (IsSeqUnion.pi fun i ↦ hseq (js i))).continuous_iff.2 fun m ↦ ?_
  convert ((hseq _).continuous m).comp (LittleDiskConfig.continuous_comp js) using 1
  exact funext fun p ↦ (LittleDiskConfig.map_comp _ js p.1 p.2).symm

/-- The action of a discrete group is continuous on `D(U)`. -/
theorem continuous_smul [DiscreteTopology G] (n : ℕ) :
    Continuous (X := G × LittleDisksSpace 𝒰 n) (Y := LittleDisksSpace 𝒰 n) fun p ↦
      LittleDiskConfig.map (𝒰.act p.1).toLinearIsometry p.2 :=
  continuous_prod_of_discrete_left.2 fun g ↦ continuous_iSup_dom.2 fun V ↦
    continuous_coinduced_dom.2 ((continuous_map_subtypeₗᵢ 𝒰 V n).comp
      (LittleDiskConfig.continuous_map
        { toLinearMap := (𝒰.act g).toLinearIsometry.toLinearMap.restrict fun x hx ↦
            V.2.2.2 g x hx
          norm_map' := fun x ↦ (𝒰.act g).norm_map x }))

end LittleDisksSpace

/-- The little disks operad `D(U)` of a `G`-universe `U`, a `G`-operad.  For a nonzero
finite-dimensional subrepresentation `V` of `U`, a little disk in `V` is a map `v ↦ a v + b` of
the closed unit disk of `V` into itself with `a > 0` and `b ∈ V`, not necessarily equivariant,
and `D_V(U)_n` is the space of the `n`-tuples of little disks in `V` whose images have pairwise
disjoint interiors, a subspace of the `n`-fold product of the parameters `(a, b)`.  For `V ⊆ W`
the map `D_V(U)_n → D_W(U)_n` reads every disk `v ↦ a v + b` as the disk `w ↦ a w + b`.  The
`n`-th space of `D(U)` is the colimit of the spaces `D_V(U)_n` along these maps, and the
structure is induced from the stages:

* the unit is the identity disk, with `a = 1` and `b = 0`;
* a bijection of the indices reorders the entries of a tuple;
* the composite of `(c_1, …, c_k)` with the tuples `(d_{i,1}, …, d_{i,j_i})` is the tuple of the
  disks `c_i ∘ d_{i,m}`, ordered lexicographically in `(i, m)`;
* `g ∈ G` conjugates every entry, `f ↦ g ∘ f ∘ g⁻¹`, so that `v ↦ a v + b` goes to
  `v ↦ a v + g b`.

Convention: `G` is any group with the discrete topology, not only a finite group, and a `G`-universe is a `Topology.GUniverse`, the union of its finite-dimensional subrepresentations; the colimit is carried by the tuples of little disks of `U`, each of which lies in some `D_V(U)_n`.

See more: blumberg-hill-operadic-norms p.8
See more: blumberg-hill-operadic-norms p.9
See more: blumberg-hill-operadic-norms p.8 -/
def littleDisksOfRep [DiscreteTopology G] (𝒰 : Topology.GUniverse G U) : GOperad.{u, v} G where
  ops := LittleDisksSpace 𝒰
  uniqueZero :=
    { default := ⟨Fin.elim0, fun r ↦ r.elim0⟩
      uniq := fun _ ↦ Subtype.ext (funext fun r ↦ r.elim0) }
  one := ⟨fun _ ↦ ⟨1, 0, one_pos, by rw [norm_zero, add_zero], fun _ ↦ rfl⟩,
    fun r s h ↦ (h (Subsingleton.elim r s)).elim⟩
  relabel e c := ⟨c.1 ∘ e.symm, c.2.comp_of_injective e.symm.injective⟩
  comp js c d := LittleDiskConfig.comp js c d
  continuous_relabel e := LittleDisksSpace.continuous_relabel 𝒰 e
  continuous_comp js := LittleDisksSpace.continuous_comp 𝒰 js
  relabel_refl _ := rfl
  relabel_trans _ _ _ := rfl
  one_comp c := Subtype.ext (LittleDiskConfig.one_comp _ rfl rfl c)
  comp_one c := Subtype.ext (LittleDiskConfig.comp_one _ rfl rfl c)
  comp_assoc js ls c d e := Subtype.ext (LittleDiskConfig.comp_assoc js ls c d e)
  comp_relabel_left e js c d := Subtype.ext (LittleDiskConfig.comp_relabel_left e js c d)
  comp_relabel_right js js' τ c d :=
    Subtype.ext (LittleDiskConfig.comp_relabel_right js js' τ c d)
  action n :=
    { smul g c := LittleDiskConfig.map (𝒰.act g).toLinearIsometry c
      one_smul c := LittleDiskConfig.map_eq_self _ (fun x ↦ by rw [map_one]; rfl) c
      mul_smul g h c := LittleDiskConfig.map_eq_map_map _ _ _ (fun x ↦ by rw [map_mul]; rfl) c }
  continuous_smul n := LittleDisksSpace.continuous_smul 𝒰 n
  smul_one g := Subtype.ext (funext fun _ ↦ LittleDisk.ext rfl (map_zero _))
  smul_relabel _ {_ _} _ _ := rfl
  smul_comp g {_} js c d := LittleDiskConfig.map_comp _ js c d

end GOperad
