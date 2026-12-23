/-
Tests for the little disks operad `D(U)` of a `G`-universe.
-/
import Canon.AlgebraicTopology.Operad.LittleDisks.Equivariant
import Canon.AlgebraicTopology.Operad.LittleDisks.Universe
import Canon.Lemmas.Topology.DiagonalGUniverse
import Canon.Lemmas.Topology.UniverseComparison

/-!
# Tests for the little disks operad `D(U)`

* The colimit: every point of `D(U)_n` comes from a stage `D_V(U)_n`, the stage maps are
  continuous, and compatible continuous maps out of the stages extend uniquely to `D(U)_n`.
* The structure: the unit, the reordering, the composition in lexicographic order, the action by
  conjugation, and their compatibility with the stages; the symmetric groups act freely.
* The sum of countably many copies of the regular representation of the group of order two: the
  element `-1` moves a disk and exchanges the two disks of a pair; the topology of `D(U)_1` is
  neither discrete nor that of the parameters in the norm of `U`.
* The operad `D(U)` of a coordinate-free universe agrees with `GOperad.littleDisksOfUniverse`.
-/

noncomputable section

namespace GOperad.LittleDisksOfRepSanity

universe u v

open Operad Topology Filter

variable {G : Type v} [Group G] [TopologicalSpace G] [DiscreteTopology G] {U : Type u}
  [NormedAddCommGroup U] [InnerProductSpace ℝ U]

/-! ### The colimit over the stages -/

/-- The map `D_V(U)_n → D(U)_n` of the colimit: a tuple of little disks of the subspace `V` is
read as a tuple of little disks of `U`. -/
def stage (𝒰 : Topology.GUniverse G U) (V : Submodule ℝ U) {n : ℕ} (c : LittleDiskConfig V n) :
    (littleDisksOfRep 𝒰).ops n :=
  LittleDiskConfig.map V.subtypeₗᵢ c

/-- The map `D_V(U)_n → D(U)_n` keeps the radius and the centre of every disk. -/
theorem stage_apply (𝒰 : Topology.GUniverse G U) (V : Submodule ℝ U) {n : ℕ}
    (c : LittleDiskConfig V n) (r : Fin n) :
    ((stage 𝒰 V c).1 r).radius = (c.1 r).radius ∧ ((stage 𝒰 V c).1 r).centre = (c.1 r).centre :=
  ⟨rfl, rfl⟩

/-- Every point of `D(U)_n` comes from `D_V(U)_n` for a nonzero finite-dimensional
subrepresentation `V`. -/
theorem exists_stage (𝒰 : Topology.GUniverse G U) {n : ℕ} (c : (littleDisksOfRep 𝒰).ops n) :
    ∃ V : Submodule ℝ U, V ≠ ⊥ ∧ FiniteDimensional ℝ V ∧ (∀ g, ∀ v ∈ V, 𝒰.act g v ∈ V) ∧
      ∃ c' : LittleDiskConfig V n, stage 𝒰 V c' = c := by
  obtain ⟨A, hmono, hA, hcof⟩ := 𝒰.exists_monotone_subrep_seq
  obtain ⟨m, c', hc'⟩ := (LittleDisksSpace.isSeqColimit 𝒰 hmono hA hcof n).exists_eq c
  exact ⟨A m, (hA m).1, (hA m).2.1, (hA m).2.2, c', hc'⟩

/-- The maps `D_V(U)_n → D(U)_n` are continuous. -/
theorem continuous_stage (𝒰 : Topology.GUniverse G U) (V : Submodule ℝ U) (h0 : V ≠ ⊥)
    [FiniteDimensional ℝ V] (hV : ∀ g, ∀ v ∈ V, 𝒰.act g v ∈ V) (n : ℕ) :
    Continuous (stage 𝒰 V (n := n)) :=
  LittleDisksSpace.continuous_map_subtypeₗᵢ 𝒰 ⟨V, h0, inferInstance, hV⟩ n

/-- The maps `D_V(U)_n → D(U)_n` are injective. -/
theorem injective_stage (𝒰 : Topology.GUniverse G U) (V : Submodule ℝ U) (n : ℕ) :
    Function.Injective (stage 𝒰 V (n := n)) :=
  LittleDiskConfig.map_injective _

/-- The maps to the colimit are compatible with the maps `D_V(U)_n → D_W(U)_n` for `V ≤ W`: the
tuple of `D_W(U)_n` with the radii and centres of a tuple of `D_V(U)_n` has the same image in
`D(U)_n`. -/
theorem stage_eq_stage_of_le (𝒰 : Topology.GUniverse G U) {V W : Submodule ℝ U} (h : V ≤ W)
    {n : ℕ} (c : LittleDiskConfig V n) :
    ∃ c' : LittleDiskConfig W n, (∀ r, (c'.1 r).radius = (c.1 r).radius ∧
      ((c'.1 r).centre : U) = (c.1 r).centre) ∧ stage 𝒰 W c' = stage 𝒰 V c :=
  ⟨⟨fun r ↦ ⟨(c.1 r).radius, ⟨(c.1 r).centre, h (c.1 r).centre.2⟩, (c.1 r).radius_pos,
    (c.1 r).radius_add_norm_le,
    fun _ ↦ (c.1 r).radius_eq_one (Submodule.inclusion_injective h).subsingleton⟩, fun _ _ hrs ↦ (LittleDisk.apart_iff _ _).2 (by
      have := (LittleDisk.apart_iff _ _).1 (c.2 hrs)
      exact this)⟩, fun _ ↦ ⟨rfl, rfl⟩, rfl⟩

/-- A map out of `D(U)_n` is continuous exactly when it is continuous on every stage
`D_V(U)_n`. -/
theorem continuous_iff (𝒰 : Topology.GUniverse G U) {n : ℕ} {Y : Type*} [TopologicalSpace Y]
    (f : (littleDisksOfRep 𝒰).ops n → Y) :
    Continuous f ↔ ∀ V : Submodule ℝ U, V ≠ ⊥ → FiniteDimensional ℝ V →
      (∀ g, ∀ v ∈ V, 𝒰.act g v ∈ V) →
        Continuous fun c : LittleDiskConfig V n ↦ f (stage 𝒰 V c) := by
  have h : ∀ f : LittleDisksSpace 𝒰 n → Y, Continuous f ↔ ∀ V : Submodule ℝ U, V ≠ ⊥ →
      FiniteDimensional ℝ V → (∀ g, ∀ v ∈ V, 𝒰.act g v ∈ V) →
        Continuous fun c : LittleDiskConfig V n ↦ f (LittleDiskConfig.map V.subtypeₗᵢ c) :=
    fun f ↦ continuous_iSup_dom.trans
      ⟨fun h V h0 hfd hV ↦ continuous_coinduced_dom.1 (h ⟨V, h0, hfd, hV⟩),
        fun h V ↦ continuous_coinduced_dom.2 (h V.1 V.2.1 V.2.2.1 V.2.2.2)⟩
  exact h f

/-- The radius and the centre of the `r`-th disk, the centre in the norm of `U`, are continuous
on `D(U)_n`. -/
theorem continuous_radius_centre (𝒰 : Topology.GUniverse G U) {n : ℕ} (r : Fin n) :
    Continuous fun c : (littleDisksOfRep 𝒰).ops n ↦ ((c.1 r).radius, (c.1 r).centre) :=
  (continuous_iff 𝒰 _).2 fun _ _ _ _ ↦
    (LittleDisk.continuous_radius.comp (LittleDiskConfig.continuous_apply r)).prodMk
      (continuous_subtype_val.comp
        (LittleDisk.continuous_centre.comp (LittleDiskConfig.continuous_apply r)))

/-- The universal property of the colimit `D(U)_n = colim_V D_V(U)_n`.  A family of continuous
maps `f V : D_V(U)_n → Y`, compatible with the maps `D_V(U)_n → D_W(U)_n` for `V ≤ W` that read
a disk `v ↦ a v + b` as `w ↦ a w + b`, extends to exactly one continuous map `D(U)_n → Y`. -/
theorem existsUnique_lift (𝒰 : Topology.GUniverse G U) {n : ℕ} {Y : Type*} [TopologicalSpace Y]
    (f : ∀ V : Submodule ℝ U, LittleDiskConfig V n → Y)
    (hf : ∀ V : Submodule ℝ U, V ≠ ⊥ → FiniteDimensional ℝ V →
      (∀ g, ∀ v ∈ V, 𝒰.act g v ∈ V) → Continuous (f V))
    (hVW : ∀ (V W : Submodule ℝ U) (c : LittleDiskConfig V n) (c' : LittleDiskConfig W n),
      V ≤ W → (∀ r, (c'.1 r).radius = (c.1 r).radius ∧
        ((c'.1 r).centre : U) = (c.1 r).centre) → f W c' = f V c) :
    ∃! F : (littleDisksOfRep 𝒰).ops n → Y, Continuous F ∧
      ∀ V : Submodule ℝ U, V ≠ ⊥ → FiniteDimensional ℝ V → (∀ g, ∀ v ∈ V, 𝒰.act g v ∈ V) →
        ∀ c : LittleDiskConfig V n, F (stage 𝒰 V c) = f V c := by
  have hagree : ∀ (V W : Submodule ℝ U) (c : LittleDiskConfig V n) (c' : LittleDiskConfig W n),
      LittleDiskConfig.map V.subtypeₗᵢ c = LittleDiskConfig.map W.subtypeₗᵢ c' →
        f V c = f W c' := by
    intro V W c c' h
    have hr : ∀ r, (c.1 r).radius = (c'.1 r).radius ∧
        ((c.1 r).centre : U) = (c'.1 r).centre := fun r ↦
      have h' := congrFun (congrArg Subtype.val h) r
      ⟨(congrArg LittleDisk.radius h' :), (congrArg LittleDisk.centre h' :)⟩
    obtain ⟨c'', hc''⟩ := LittleDiskConfig.exists_map_subtypeₗᵢ_eq (V ⊔ W)
      (LittleDiskConfig.map V.subtypeₗᵢ c) (fun r ↦ Submodule.mem_sup_left (c.1 r).centre.2)
      fun r _ ↦ (c.1 r).radius_eq_one
        (Submodule.inclusion_injective (le_sup_left : V ≤ V ⊔ W)).subsingleton
    have hr'' : ∀ r, (c''.1 r).radius = (c.1 r).radius ∧
        ((c''.1 r).centre : U) = (c.1 r).centre := fun r ↦
      have h' := congrFun (congrArg Subtype.val hc'') r
      ⟨(congrArg LittleDisk.radius h' :), (congrArg LittleDisk.centre h' :)⟩
    rw [← hVW V (V ⊔ W) c c'' le_sup_left hr'', ← hVW W (V ⊔ W) c' c'' le_sup_right fun r ↦
      ⟨(hr'' r).1.trans (hr r).1, (hr'' r).2.trans (hr r).2⟩]
  choose V hV0 hVfd hVinv c' hc' using fun c : (littleDisksOfRep 𝒰).ops n ↦ exists_stage 𝒰 c
  have hF : ∀ (W : Submodule ℝ U) (c : LittleDiskConfig W n),
      f (V (LittleDiskConfig.map W.subtypeₗᵢ c)) (c' (LittleDiskConfig.map W.subtypeₗᵢ c)) =
        f W c := fun W c ↦ hagree _ _ _ _ (hc' _)
  refine ⟨fun c ↦ f (V c) (c' c), ⟨(continuous_iff 𝒰 _).2 fun W h0 hfd hW ↦ ?_,
    fun W _ _ _ c ↦ hF W c⟩, fun F' hF' ↦ funext fun c ↦ ?_⟩
  · exact (hf W h0 hfd hW).congr fun c ↦ (hF W c).symm
  · rw [← hF'.2 (V c) (hV0 c) (hVfd c) (hVinv c) (c' c), hc' c]

/-! ### The structure of the operad -/

/-- The unit of `D(U)` is the identity disk `v ↦ v`. -/
theorem one_apply (𝒰 : Topology.GUniverse G U) :
    ((littleDisksOfRep 𝒰).one.1 0).radius = 1 ∧ ((littleDisksOfRep 𝒰).one.1 0).centre = 0 :=
  ⟨rfl, rfl⟩

/-- A bijection of the indices reorders the entries: the `e r`-th entry of the reordered tuple is
the `r`-th entry of the tuple. -/
theorem relabel_apply (𝒰 : Topology.GUniverse G U) {m n : ℕ} (e : Fin m ≃ Fin n)
    (c : (littleDisksOfRep 𝒰).ops m) (r : Fin m) :
    ((littleDisksOfRep 𝒰).relabel e c).1 (e r) = c.1 r :=
  congrArg c.1 (e.symm_apply_apply r)

/-- The entry of a composite at the place of `(i, l)` is the disk `c_i ∘ d_{i,l}`, of radius
`a_i a_{i,l}` and centre `a_i b_{i,l} + b_i`. -/
theorem comp_apply (𝒰 : Topology.GUniverse G U) {k : ℕ} (js : Fin k → ℕ)
    (c : (littleDisksOfRep 𝒰).ops k) (d : ∀ i, (littleDisksOfRep 𝒰).ops (js i)) (i : Fin k)
    (l : Fin (js i)) :
    (((littleDisksOfRep 𝒰).comp js c d).1 (finSigmaFinEquiv ⟨i, l⟩)).radius =
        (c.1 i).radius * ((d i).1 l).radius ∧
      (((littleDisksOfRep 𝒰).comp js c d).1 (finSigmaFinEquiv ⟨i, l⟩)).centre =
        (c.1 i).radius • ((d i).1 l).centre + (c.1 i).centre := by
  have key : ∀ p : Σ i, Fin (js i), p = ⟨i, l⟩ →
      (c.1 p.1).comp ((d p.1).1 p.2) = (c.1 i).comp ((d i).1 l) := by
    rintro _ rfl
    rfl
  have h : ((littleDisksOfRep 𝒰).comp js c d).1 (finSigmaFinEquiv ⟨i, l⟩) =
      (c.1 i).comp ((d i).1 l) := key _ (Equiv.symm_apply_apply _ _)
  rw [h]
  exact ⟨rfl, rfl⟩

/-- The entries of a composite stand in lexicographic order: `c_i ∘ d_{i,l}` is the entry number
`js 0 + … + js (i - 1) + l`, counted from `0`. -/
theorem comp_apply_of_val_eq (𝒰 : Topology.GUniverse G U) {k : ℕ} (js : Fin k → ℕ)
    (c : (littleDisksOfRep 𝒰).ops k) (d : ∀ i, (littleDisksOfRep 𝒰).ops (js i))
    (m : Fin (∑ i, js i)) (i : Fin k) (l : Fin (js i))
    (hm : (m : ℕ) = ∑ i' : Fin (i : ℕ), js (Fin.castLE i.2.le i') + l) :
    (((littleDisksOfRep 𝒰).comp js c d).1 m).radius = (c.1 i).radius * ((d i).1 l).radius ∧
      (((littleDisksOfRep 𝒰).comp js c d).1 m).centre =
        (c.1 i).radius • ((d i).1 l).centre + (c.1 i).centre := by
  have h : m = finSigmaFinEquiv ⟨i, l⟩ := Fin.ext (by rw [hm, finSigmaFinEquiv_apply])
  rw [h]
  exact comp_apply 𝒰 js c d i l

/-- The group acts by conjugation: it keeps the radius of every disk and moves its centre. -/
theorem smul_apply (𝒰 : Topology.GUniverse G U) (g : G) {n : ℕ} (c : (littleDisksOfRep 𝒰).ops n)
    (r : Fin n) :
    ((g • c).1 r).radius = (c.1 r).radius ∧ ((g • c).1 r).centre = 𝒰.act g (c.1 r).centre :=
  ⟨rfl, rfl⟩

/-- The action is the conjugation `f ↦ g ∘ f ∘ g⁻¹` of the maps `v ↦ a v + b`. -/
theorem smul_conj (𝒰 : Topology.GUniverse G U) (g : G) {n : ℕ} (c : (littleDisksOfRep 𝒰).ops n)
    (r : Fin n) (v : U) :
    ((g • c).1 r).radius • v + ((g • c).1 r).centre =
      𝒰.act g ((c.1 r).radius • 𝒰.act g⁻¹ v + (c.1 r).centre) := by
  rw [(smul_apply 𝒰 g c r).1, (smul_apply 𝒰 g c r).2, map_add, map_smul]
  have h : 𝒰.act g (𝒰.act g⁻¹ v) = v := by
    rw [map_inv]
    exact (𝒰.act g).apply_symm_apply v
  rw [h]

/-- A configuration is fixed by `g` exactly when the centres of its disks are. -/
theorem smul_eq_self_iff (𝒰 : Topology.GUniverse G U) (g : G) {n : ℕ}
    (c : (littleDisksOfRep 𝒰).ops n) :
    g • c = c ↔ ∀ r, 𝒰.act g (c.1 r).centre = (c.1 r).centre :=
  ⟨fun h r ↦ congrArg (fun x : LittleDiskConfig U n ↦ (x.1 r).centre) h,
    fun h ↦ Subtype.ext (funext fun r ↦ LittleDisk.ext rfl (h r))⟩

/-- The structure of `D(U)` is induced from the stages: the composite of configurations that
come from `D_V(U)` is the image of their composite in `D_V(U)`. -/
theorem comp_stage (𝒰 : Topology.GUniverse G U) (V : Submodule ℝ U) {k : ℕ} (js : Fin k → ℕ)
    (c : LittleDiskConfig V k) (d : ∀ i, LittleDiskConfig V (js i)) :
    (littleDisksOfRep 𝒰).comp js (stage 𝒰 V c) (fun i ↦ stage 𝒰 V (d i)) =
      stage 𝒰 V (LittleDiskConfig.comp js c d) :=
  (LittleDiskConfig.map_comp _ js c d).symm

/-- The unit is the image of the identity disk of `V`. -/
theorem one_eq_stage (𝒰 : Topology.GUniverse G U) (V : Submodule ℝ U) :
    ∃ c : LittleDiskConfig V 1, (c.1 0).radius = 1 ∧ (c.1 0).centre = 0 ∧
      (littleDisksOfRep 𝒰).one = stage 𝒰 V c :=
  ⟨⟨fun _ ↦ ⟨1, 0, one_pos, by rw [norm_zero, add_zero], fun _ ↦ rfl⟩,
    fun r s h ↦ (h (Subsingleton.elim r s)).elim⟩, rfl, rfl,
    Subtype.ext (funext fun _ ↦ LittleDisk.ext rfl (map_zero V.subtypeₗᵢ).symm)⟩

/-- A reordered image of a tuple of `D_V(U)` is the image of the reordered tuple. -/
theorem relabel_stage (𝒰 : Topology.GUniverse G U) (V : Submodule ℝ U) {m n : ℕ}
    (e : Fin m ≃ Fin n) (c : LittleDiskConfig V m) :
    ∃ c' : LittleDiskConfig V n, (∀ r, c'.1 (e r) = c.1 r) ∧
      (littleDisksOfRep 𝒰).relabel e (stage 𝒰 V c) = stage 𝒰 V c' :=
  ⟨⟨c.1 ∘ e.symm, c.2.comp_of_injective e.symm.injective⟩,
    fun r ↦ congrArg c.1 (e.symm_apply_apply r), rfl⟩

/-- The action is induced from the stages: `g` takes the image of `D_V(U)_n` to itself, moving a
tuple of little disks of `V` by the action of `g` on `V`. -/
theorem smul_stage (𝒰 : Topology.GUniverse G U) (V : Submodule ℝ U)
    (hV : ∀ g, ∀ v ∈ V, 𝒰.act g v ∈ V) (g : G) {n : ℕ} (c : LittleDiskConfig V n) :
    ∃ c' : LittleDiskConfig V n,
      (∀ r, (c'.1 r).radius = (c.1 r).radius ∧ ((c'.1 r).centre : U) = 𝒰.act g (c.1 r).centre) ∧
        g • stage 𝒰 V c = stage 𝒰 V c' :=
  ⟨LittleDiskConfig.map
    { toLinearMap := (𝒰.act g).toLinearIsometry.toLinearMap.restrict fun x hx ↦ hV g x hx
      norm_map' := fun x ↦ (𝒰.act g).norm_map x } c, fun _ ↦ ⟨rfl, rfl⟩, rfl⟩

/-- The spaces `D(U)_n` are Hausdorff. -/
theorem t2Space (𝒰 : Topology.GUniverse G U) (n : ℕ) : T2Space ((littleDisksOfRep 𝒰).ops n) := by
  have h : Continuous (X := (littleDisksOfRep 𝒰).ops n) (Y := LittleDiskConfig U n) fun c ↦ c :=
    (continuous_iff 𝒰 _).2 fun V _ _ _ ↦ LittleDiskConfig.continuous_map V.subtypeₗᵢ
  have hinj : Function.Injective (α := (littleDisksOfRep 𝒰).ops n) (β := LittleDiskConfig U n)
      fun c ↦ c := fun _ _ h' ↦ h'
  exact T2Space.of_injective_continuous hinj h

/-- The symmetric groups act freely on `D(U)`: the disks of a configuration are distinct. -/
theorem isSigmaFree (𝒰 : Topology.GUniverse G U) : (littleDisksOfRep 𝒰).IsSigmaFree := by
  intro n g c hc
  have hinj : Function.Injective c.1 := fun r s hrs ↦ by
    by_contra hne
    have h := c.2 hne
    have hpos := (c.1 s).radius_pos
    simp only [LittleDisk.apart_iff, hrs, sub_self, norm_zero] at h
    linarith
  have h : ∀ r, c.1 (g.symm r) = c.1 r := fun r ↦
    congrFun (congrArg Subtype.val hc) r
  exact Equiv.ext fun r ↦ by
    have := hinj (h (g r))
    rw [Equiv.symm_apply_apply] at this
    exact this.symm

/-- A family of configurations whose centres stay in one finite-dimensional subspace and whose
radii and centres are continuous is a continuous map into `D(U)_n`. -/
theorem continuous_of_centre_mem (𝒰 : Topology.GUniverse G U) {n : ℕ} {X : Type*}
    [TopologicalSpace X] (γ : X → (littleDisksOfRep 𝒰).ops n) (W : Submodule ℝ U)
    [FiniteDimensional ℝ W] (hW : ∀ x r, ((γ x).1 r).centre ∈ W)
    (hr : ∀ r, Continuous fun x ↦ ((γ x).1 r).radius)
    (hc : ∀ r, Continuous fun x ↦ ((γ x).1 r).centre) : Continuous γ := by
  obtain ⟨A, -, hA, hcof⟩ := 𝒰.exists_monotone_subrep_seq
  obtain ⟨m, hm⟩ := hcof W inferInstance
  have := (hA m).2.1
  let γ' : X → LittleDiskConfig (A m) n := fun x ↦
    ⟨fun r ↦ ⟨((γ x).1 r).radius, ⟨((γ x).1 r).centre, hm (hW x r)⟩, ((γ x).1 r).radius_pos,
      ((γ x).1 r).radius_add_norm_le, fun hs ↦ absurd Submodule.eq_bot_of_subsingleton (hA m).1⟩,
      fun _ _ hrs ↦ (LittleDisk.apart_iff _ _).2 (by
        have := (LittleDisk.apart_iff _ _).1 ((γ x).2 hrs)
        exact this)⟩
  have hγ' : Continuous γ' := LittleDiskConfig.continuous_iff.2 fun r ↦
    LittleDisk.continuous_iff.2 ⟨hr r, (hc r).subtype_mk _⟩
  exact (continuous_stage 𝒰 (A m) (hA m).1 (hA m).2.2 n).comp hγ'

/-- The zero subrepresentation, left out of the colimit, would not change it: the tuples of
little disks of any finite-dimensional subspace `W` of `U`, invariant or not, map continuously to
`D(U)_n`. -/
theorem continuous_stage_of_finiteDimensional (𝒰 : Topology.GUniverse G U) (W : Submodule ℝ U)
    [FiniteDimensional ℝ W] (n : ℕ) : Continuous (stage 𝒰 W (n := n)) :=
  continuous_of_centre_mem 𝒰 _ W (fun c r ↦ (c.1 r).centre.2)
    (fun r ↦ show Continuous fun c : LittleDiskConfig W n ↦ (c.1 r).radius from
      LittleDisk.continuous_radius.comp (LittleDiskConfig.continuous_apply r))
    fun r ↦ show Continuous fun c : LittleDiskConfig W n ↦ ((c.1 r).centre : U) from
      continuous_subtype_val.comp
        (LittleDisk.continuous_centre.comp (LittleDiskConfig.continuous_apply r))

/-! ### Examples -/

/-- The point of `D(U)_1` that consists of the single disk `v ↦ a v + b`. -/
def oneDisk (𝒰 : Topology.GUniverse G U) (a : ℝ) (b : U) (ha : 0 < a) (hab : a + ‖b‖ ≤ 1) :
    (littleDisksOfRep 𝒰).ops 1 :=
  ⟨fun _ ↦ ⟨a, b, ha, hab, fun hs ↦ by
    obtain ⟨x, hx, -⟩ := 𝒰.exists_trivial
    exact absurd (Subsingleton.elim x ⊥) hx⟩, fun r s h ↦ absurd (Subsingleton.elim r s) h⟩

/-- The point `((1/4, e/2), (1/4, −e/2))` of `D(U)_2`, a pair of little disks on a unit vector
`e` that touch at the origin. -/
def pairOn (𝒰 : Topology.GUniverse G U) (e : U) (he : ‖e‖ = 1) : (littleDisksOfRep 𝒰).ops 2 :=
  have h1 : (1 / 2 : ℝ) • e - -((1 / 2 : ℝ) • e) = e := by
    rw [sub_neg_eq_add, ← add_smul]
    norm_num
  have h2 : -((1 / 2 : ℝ) • e) - (1 / 2 : ℝ) • e = -e := by
    rw [← neg_add', ← add_smul]
    norm_num
  have hn : ‖(1 / 2 : ℝ) • e‖ = 1 / 2 := by
    rw [norm_smul, he, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), mul_one]
  have hU : ¬ Subsingleton U := fun h ↦ by
    rw [Subsingleton.elim e 0, norm_zero] at he
    exact zero_ne_one he
  ⟨![⟨1 / 4, (1 / 2 : ℝ) • e, by norm_num, by rw [hn]; norm_num, fun h ↦ absurd h hU⟩,
    ⟨1 / 4, -((1 / 2 : ℝ) • e), by norm_num, by rw [norm_neg, hn]; norm_num,
      fun h ↦ absurd h hU⟩], by
    intro r s h
    fin_cases r <;> fin_cases s
    · exact absurd rfl h
    · refine (Operad.LittleDisk.apart_iff _ _).2 ?_
      show 1 / 4 + 1 / 4 ≤ ‖(1 / 2 : ℝ) • e - -((1 / 2 : ℝ) • e)‖
      rw [h1, he]
      norm_num
    · refine (Operad.LittleDisk.apart_iff _ _).2 ?_
      show 1 / 4 + 1 / 4 ≤ ‖-((1 / 2 : ℝ) • e) - (1 / 2 : ℝ) • e‖
      rw [h2, norm_neg, he]
      norm_num
    · exact absurd rfl h⟩

omit [DiscreteTopology G] in
/-- A universe contains a unit vector fixed by the group. -/
theorem exists_fixed_unit (𝒰 : Topology.GUniverse G U) :
    ∃ e : U, ‖e‖ = 1 ∧ ∀ g, 𝒰.act g e = e := by
  obtain ⟨T, hT, hfix⟩ := 𝒰.exists_trivial
  obtain ⟨u, huT, hu⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hT
  refine ⟨‖u‖⁻¹ • u, ?_, fun g ↦ ?_⟩
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hu)]
  · rw [map_smul, hfix g u huT]

/-- `D(U)_2` is not empty, and contains a configuration fixed by the group. -/
theorem exists_fixed_ops_two (𝒰 : Topology.GUniverse G U) :
    ∃ c : (littleDisksOfRep 𝒰).ops 2, ∀ g : G, g • c = c := by
  obtain ⟨e, he, hfix⟩ := exists_fixed_unit 𝒰
  refine ⟨pairOn 𝒰 e he, fun g ↦ (smul_eq_self_iff 𝒰 g _).2 fun r ↦ ?_⟩
  fin_cases r
  · show 𝒰.act g ((1 / 2 : ℝ) • e) = (1 / 2 : ℝ) • e
    rw [map_smul, hfix]
  · show 𝒰.act g (-((1 / 2 : ℝ) • e)) = -((1 / 2 : ℝ) • e)
    rw [map_neg, map_smul, hfix]

/-- If `g e = −e` for a unit vector `e`, then `g` exchanges the two disks of the pair on `e`. -/
theorem smul_pairOn (𝒰 : Topology.GUniverse G U) (g : G) (e : U) (he : ‖e‖ = 1)
    (hg : 𝒰.act g e = -e) :
    g • pairOn 𝒰 e he = (littleDisksOfRep 𝒰).relabel (Equiv.swap 0 1) (pairOn 𝒰 e he) := by
  refine Subtype.ext (funext fun r ↦ ?_)
  fin_cases r
  · refine LittleDisk.ext rfl ?_
    show 𝒰.act g ((1 / 2 : ℝ) • e) = -((1 / 2 : ℝ) • e)
    rw [map_smul, hg, smul_neg]
  · refine LittleDisk.ext rfl ?_
    show 𝒰.act g (-((1 / 2 : ℝ) • e)) = (1 / 2 : ℝ) • e
    rw [map_neg, map_smul, hg, smul_neg, neg_neg]

/-- The composite of the pair on `e` with two copies of itself consists of four disks of radius
`1/16` with the centres `5/8 e`, `3/8 e`, `−3/8 e`, `−5/8 e`, in this order. -/
theorem comp_pairOn (𝒰 : Topology.GUniverse G U) (e : U) (he : ‖e‖ = 1)
    (m : Fin (∑ _i : Fin 2, 2)) :
    (((littleDisksOfRep 𝒰).comp (fun _ : Fin 2 ↦ 2) (pairOn 𝒰 e he) fun _ ↦ pairOn 𝒰 e he).1
        m).radius = 1 / 16 ∧
      (((littleDisksOfRep 𝒰).comp (fun _ : Fin 2 ↦ 2) (pairOn 𝒰 e he) fun _ ↦ pairOn 𝒰 e he).1
        m).centre = (if (m : ℕ) = 0 then 5 / 8 else if (m : ℕ) = 1 then 3 / 8
          else if (m : ℕ) = 2 then -3 / 8 else -5 / 8 : ℝ) • e := by
  obtain ⟨⟨i, l⟩, rfl⟩ := finSigmaFinEquiv.surjective m
  obtain ⟨h1, h2⟩ := comp_apply 𝒰 (fun _ : Fin 2 ↦ 2) (pairOn 𝒰 e he) (fun _ ↦ pairOn 𝒰 e he) i l
  refine ⟨h1.trans ?_, h2.trans ?_⟩
  · fin_cases i <;> fin_cases l <;> simp [pairOn] <;> norm_num
  · fin_cases i <;> fin_cases l <;>
      simp [finSigmaFinEquiv_apply, pairOn, smul_smul, ← add_smul, ← sub_eq_add_neg,
        ← neg_smul] <;>
      norm_num

/-- The topology of `D(U)_1` is not discrete: a disk can be moved along a path. -/
theorem not_discreteTopology (𝒰 : Topology.GUniverse G U) :
    ¬ DiscreteTopology ((littleDisksOfRep 𝒰).ops 1) := by
  intro hd
  obtain ⟨e, he, -⟩ := exists_fixed_unit 𝒰
  have hle : ∀ s : Set.Icc (0 : ℝ) (1 / 2), (1 / 2 : ℝ) + ‖(s : ℝ) • e‖ ≤ 1 := fun s ↦ by
    rw [norm_smul, he, mul_one, Real.norm_of_nonneg s.2.1]
    linarith [s.2.2]
  let γ : Set.Icc (0 : ℝ) (1 / 2) → (littleDisksOfRep 𝒰).ops 1 := fun s ↦
    oneDisk 𝒰 (1 / 2) ((s : ℝ) • e) (by norm_num) (hle s)
  have hγ : Continuous γ := continuous_of_centre_mem 𝒰 γ (ℝ ∙ e)
    (fun s _ ↦ Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self e))
    (fun _ ↦ continuous_const) fun _ ↦ continuous_subtype_val.smul continuous_const
  have hconn : PreconnectedSpace (Set.Icc (0 : ℝ) (1 / 2)) :=
    Subtype.preconnectedSpace isPreconnected_Icc
  have h := hconn.constant hγ (x := ⟨0, le_rfl, by norm_num⟩) (y := ⟨1 / 2, by norm_num, le_rfl⟩)
  have h' : (0 : ℝ) • e = (1 / 2 : ℝ) • e :=
    congrArg (fun c : LittleDiskConfig U 1 ↦ (c.1 0).centre) h
  rw [zero_smul] at h'
  have h0 : ‖(1 / 2 : ℝ) • e‖ = 0 := by rw [← h', norm_zero]
  rw [norm_smul, he] at h0
  norm_num at h0

/-! ### The regular representations of the group of order two -/

section Regular

open EuclideanFinsupp

/-- In the sum of countably many copies of the regular representation of `ℤˣ` the element `-1`
negates the vector `e₁`. -/
theorem regular_act_neg_one_single :
    GUniverse.regular.act (-1) (single 1 1) = -single 1 1 := by
  show diagAct GUniverse.regularCharacter (-1) (single 1 1) = -single 1 1
  have h : GUniverse.regularCharacter 1 = MonoidHom.id ℤˣ := if_neg (by decide)
  rw [diagAct_single, h, MonoidHom.id_apply, Units.val_neg, Units.val_one, Int.cast_neg,
    Int.cast_one, single_smul, neg_one_smul]

/-- The element `-1` exchanges the two disks of the pair on `e₁`. -/
theorem neg_one_smul_pairOn :
    (-1 : ℤˣ) • pairOn GUniverse.regular (single 1 1) (norm_single_one 1) =
      (littleDisksOfRep GUniverse.regular).relabel (Equiv.swap 0 1)
        (pairOn GUniverse.regular (single 1 1) (norm_single_one 1)) :=
  smul_pairOn _ _ _ _ regular_act_neg_one_single

/-- The action on `D(U)` is not trivial: the element `-1` moves a disk of `D(U)_1`. -/
theorem exists_neg_one_smul_ne :
    ∃ c : (littleDisksOfRep GUniverse.regular).ops 1, (-1 : ℤˣ) • c ≠ c := by
  have hn : ‖(1 / 2 : ℝ) • (single 1 1 : EuclideanFinsupp ℕ)‖ = 1 / 2 := by
    rw [norm_smul, norm_single_one, mul_one, Real.norm_of_nonneg (by norm_num)]
  refine ⟨oneDisk GUniverse.regular (1 / 2) ((1 / 2 : ℝ) • single 1 1) (by norm_num)
    (by rw [hn]; norm_num), fun h ↦ ?_⟩
  have h1 : GUniverse.regular.act (-1) ((1 / 2 : ℝ) • single 1 1) = (1 / 2 : ℝ) • single 1 1 :=
    (smul_eq_self_iff GUniverse.regular (-1) _).1 h 0
  rw [map_smul, regular_act_neg_one_single, smul_neg, neg_eq_iff_add_eq_zero, ← add_smul] at h1
  have h2 : ‖((1 / 2 : ℝ) + 1 / 2) • (single 1 1 : EuclideanFinsupp ℕ)‖ = 0 := by
    rw [h1, norm_zero]
  rw [norm_smul, norm_single_one] at h2
  norm_num at h2

/-- The topology of `D(U)_1` is the colimit topology and not the topology of the parameters in
the norm of `U`: the disks with the centres `e_n / (n + 2)` form a closed subset of `D(U)_1`,
since only finitely many of them lie in any one stage. -/
theorem isClosed_setOf_centre_eq_single :
    IsClosed {c : (littleDisksOfRep GUniverse.regular).ops 1 |
      ∃ n : ℕ, (c.1 0).centre = single n (1 / ((n : ℝ) + 2))} := by
  have h : IsClosed (X := LittleDisksSpace GUniverse.regular 1)
      {c | ∃ n : ℕ, (c.1 0).centre = single n (1 / ((n : ℝ) + 2))} := by
    refine isClosed_iSup_iff.2 fun V ↦ isClosed_coinduced.2 ?_
    have := V.2.2.1
    obtain ⟨t, ht⟩ := exists_le_supportedOn V.1
    have hg : Continuous fun c : LittleDiskConfig V.1 1 ↦
        ((c.1 0).centre : EuclideanFinsupp ℕ) :=
      continuous_subtype_val.comp
        (LittleDisk.continuous_centre.comp (LittleDiskConfig.continuous_apply 0))
    have hS : LittleDiskConfig.map V.1.subtypeₗᵢ ⁻¹'
        {c : LittleDiskConfig (EuclideanFinsupp ℕ) 1 |
          ∃ n : ℕ, (c.1 0).centre = single n (1 / ((n : ℝ) + 2))} =
        ⋃ n ∈ t, (fun c : LittleDiskConfig V.1 1 ↦ ((c.1 0).centre : EuclideanFinsupp ℕ)) ⁻¹'
          {single n (1 / ((n : ℝ) + 2))} := by
      ext c
      rw [Set.mem_iUnion₂]
      constructor
      · rintro ⟨n, hn⟩
        have hn' : ((c.1 0).centre : EuclideanFinsupp ℕ) = single n (1 / ((n : ℝ) + 2)) := hn
        have hmem : single n (1 / ((n : ℝ) + 2)) ∈ V.1 := hn' ▸ (c.1 0).centre.2
        exact ⟨n, (single_mem_supportedOn (by positivity)).1 (ht hmem), hn'⟩
      · rintro ⟨n, -, hn⟩
        exact ⟨n, hn⟩
    exact hS ▸ isClosed_biUnion_finset fun n _ ↦ isClosed_singleton.preimage hg
  exact h

/-- The centres `e_n / (n + 2)` of the disks of that closed set come arbitrarily close to `0` in
the norm of `U`, while no disk with centre `0` belongs to the set. -/
theorem exists_norm_centre_lt (ε : ℝ) (hε : 0 < ε) :
    ∃ c : (littleDisksOfRep GUniverse.regular).ops 1,
      (∃ n : ℕ, (c.1 0).centre = single n (1 / ((n : ℝ) + 2))) ∧ (c.1 0).radius = 1 / 2 ∧
        ‖(c.1 0).centre‖ < ε := by
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / ε)
  have hpos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  have hnorm : ‖(single n (1 / ((n : ℝ) + 2)) : EuclideanFinsupp ℕ)‖ = 1 / ((n : ℝ) + 2) := by
    rw [← mul_one (1 / ((n : ℝ) + 2)), single_smul, norm_smul, norm_single_one, mul_one,
      mul_one, Real.norm_of_nonneg (by positivity)]
  have hlt : 1 / ((n : ℝ) + 2) < ε := by
    rw [div_lt_iff₀ hpos]
    have := (div_lt_iff₀ hε).1 hn
    nlinarith
  have hle : 1 / ((n : ℝ) + 2) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hpos two_pos]
    linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  exact ⟨oneDisk GUniverse.regular (1 / 2) (single n (1 / ((n : ℝ) + 2))) (by norm_num)
    (by rw [hnorm]; linarith), ⟨n, rfl⟩, rfl, lt_of_eq_of_lt hnorm hlt⟩

/-- The space `D(U)_1` of the regular representations is not discrete. -/
theorem not_discreteTopology_regular :
    ¬ DiscreteTopology ((littleDisksOfRep GUniverse.regular).ops 1) :=
  not_discreteTopology GUniverse.regular

end Regular

/-! ### Comparison with the little disks operad of a coordinate-free universe -/

/-- For a coordinate-free universe `U` the operad `D(U)` is `GOperad.littleDisksOfUniverse`: the
identity maps of the tuples of disks form an isomorphism of operads that is a homeomorphism in
every arity and commutes with the actions of the group. -/
theorem exists_hom_littleDisksOfUniverse (𝒰 : CoordinateFree.GUniverse G U) :
    ∃ φ : (littleDisksOfUniverse 𝒰).toOperad.Hom
        (littleDisksOfRep (Topology.GUniverse.ofCoordinateFree 𝒰)).toOperad,
      (∀ n, IsHomeomorph (φ.app n)) ∧
        (∀ n (c : (littleDisksOfUniverse 𝒰).ops n) (r : Fin n), (φ.app n c).1 r = c.1 r) ∧
          ∀ n (g : G) (c : (littleDisksOfUniverse 𝒰).ops n), φ.app n (g • c) = g • φ.app n c := by
  have h1 : ∀ n, Continuous (X := LittleDisksOfUniverseOps 𝒰 n)
      (Y := LittleDisksSpace (Topology.GUniverse.ofCoordinateFree 𝒰) n) fun c ↦ c := fun n ↦
    continuous_iSup_dom.2 fun V ↦ continuous_coinduced_dom.2 <|
      have := V.2.1
      continuous_stage_of_finiteDimensional (Topology.GUniverse.ofCoordinateFree 𝒰) V.1 n
  have h2 : ∀ n, Continuous (X := LittleDisksSpace (Topology.GUniverse.ofCoordinateFree 𝒰) n)
      (Y := LittleDisksOfUniverseOps 𝒰 n) fun c ↦ c := fun n ↦
    (continuous_iff (Topology.GUniverse.ofCoordinateFree 𝒰) _).2 fun V _ hfd hV ↦
      continuous_iSup_rng (i := ⟨V, hfd, hV⟩) continuous_coinduced_rng
  refine ⟨⟨fun n ↦ ⟨fun c ↦ c, h1 n⟩, rfl, fun _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩, fun n ↦ ?_,
    fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩
  exact (Homeomorph.mk ⟨fun c ↦ c, fun c ↦ c, fun _ ↦ rfl, fun _ ↦ rfl⟩ (h1 n) (h2 n) :
    LittleDisksOfUniverseOps 𝒰 n ≃ₜ
      LittleDisksSpace (Topology.GUniverse.ofCoordinateFree 𝒰) n).isHomeomorph

end GOperad.LittleDisksOfRepSanity

end
