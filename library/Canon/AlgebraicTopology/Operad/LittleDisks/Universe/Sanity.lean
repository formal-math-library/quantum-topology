/-
Tests for the little disks operad of a universe.
-/
import Canon.AlgebraicTopology.Operad.LittleDisks.Universe
import Canon.HT.Witnesses.AlgebraicTopology.Spectrum.Equivariant.HomotopyGroups

/-!
# Tests for the little disks operad of a universe

The unit, the relabelling and the action of the group on `D(U)`; the stage inclusions are
continuous and the radius is continuous on `D(U)_1`; in `ℝ^∞ ⊕ (ℝ^∞)^σ` the element `-1` fixes a
pair of disks on the sign vector up to the swap, which no configuration of two disks allows when
the action is trivial, so that the action is not trivial; `D(U)_2` is not empty.

The set `D(U)_j` is the union of the stages `D_V(U)_j`, each of which maps injectively to it.
The topology of `D(U)_j` is the colimit topology of the stages: a map out of `D(U)_j` is continuous
exactly when it is so on every stage, the topology is finer than that of the parameters of the
disks, and strictly finer on `D(U)_1`, where a sequence of disks whose centres leave every
finite-dimensional subspace and tend to `0` in norm is closed. The entries of a composite are the
composites of the disks.
-/

noncomputable section

namespace Operad.LittleDisksUniverseSanity

open Operad GOperad CoordinateFree Topology Filter Module
open HT.Witnesses.AlgebraicTopology.Spectrum.Equivariant.HomotopyGroups

/-- The sign vector `(0, e₀)` of `ℝ^∞ ⊕ (ℝ^∞)^σ` is a unit vector. -/
theorem norm_signVec : ‖signVec‖ = 1 := by
  rw [WithLp.prod_norm_eq_of_L2]
  have h : ‖basisZero‖ = 1 := orthonormal_single.1 0
  change √(‖(0 : ↥realInfty)‖ ^ 2 + ‖basisZero‖ ^ 2) = 1
  rw [norm_zero, h]; norm_num

/-- `-1` negates the sign vector. -/
theorem act_neg_one_signVec : signRealUniverse.act (-1) signVec = -signVec := by
  rw [signVec_act]; simp

variable {G : Type} [Group G] [TopologicalSpace G] [DiscreteTopology G]
  {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℝ U]

/-- The pair `((1/4, e/2), (1/4, −e/2))` of little disks on a unit vector `e`. -/
def pairOf (𝒰 : GUniverse G U) (e : U) (he : ‖e‖ = 1) : (littleDisksOfUniverse 𝒰).ops 2 :=
  have h1 : (1 / 2 : ℝ) • e - -((1 / 2 : ℝ) • e) = e := by
    rw [sub_neg_eq_add, ← add_smul]; norm_num
  have h2 : -((1 / 2 : ℝ) • e) - (1 / 2 : ℝ) • e = -e := by
    rw [← neg_add', ← add_smul]; norm_num
  have hU : ¬ Subsingleton U := fun h ↦ by
    rw [Subsingleton.elim e 0, norm_zero] at he; exact zero_ne_one he
  ⟨![⟨1 / 4, (1 / 2 : ℝ) • e, by norm_num, by
      rw [norm_smul, he, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]; norm_num,
      fun h ↦ absurd h hU⟩,
    ⟨1 / 4, -((1 / 2 : ℝ) • e), by norm_num, by
      rw [norm_neg, norm_smul, he, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      norm_num, fun h ↦ absurd h hU⟩], by
    intro r s h
    fin_cases r <;> fin_cases s
    · exact absurd rfl h
    · refine (Operad.LittleDisk.apart_iff _ _).2 ?_
      show 1 / 4 + 1 / 4 ≤ ‖(1 / 2 : ℝ) • e - -((1 / 2 : ℝ) • e)‖
      rw [h1, he]; norm_num
    · refine (Operad.LittleDisk.apart_iff _ _).2 ?_
      show 1 / 4 + 1 / 4 ≤ ‖-((1 / 2 : ℝ) • e) - (1 / 2 : ℝ) • e‖
      rw [h2, norm_neg, he]; norm_num
    · exact absurd rfl h⟩

/-- The pair on the sign vector of `ℝ^∞ ⊕ (ℝ^∞)^σ`. -/
def signPair : (littleDisksOfUniverse signRealUniverse).ops 2 :=
  pairOf signRealUniverse signVec norm_signVec

omit [DiscreteTopology G] in
/-- The stage inclusions `D_V(U)(j) → D(U)(j)`, `(a, b) ↦ (a, b)`, are continuous. -/
theorem continuous_stageIncl (𝒰 : GUniverse G U) (V : Submodule ℝ U)
    (hV : V ∈ 𝒰.indexingSet.carrier) (j : ℕ) :
    Continuous (X := LittleDiskConfig V j) (Y := LittleDisksOfUniverseOps 𝒰 j)
      (LittleDiskConfig.map V.subtypeₗᵢ) :=
  continuous_iSup_rng (i := ⟨V, hV⟩) continuous_coinduced_rng

omit [DiscreteTopology G] in
/-- `{c ∈ D(U)(1) | radius < 1/2}` is open in the colimit topology. -/
theorem isOpen_radius_lt (𝒰 : GUniverse G U) :
    IsOpen {c : LittleDisksOfUniverseOps 𝒰 1 | (c.1 0).radius < 1 / 2} :=
  isOpen_iSup_iff.2 fun V ↦ isOpen_coinduced.2 <| by
    have h0 : Continuous fun d : LittleDisk V.1 ↦ (d.radius, d.centre) := continuous_induced_dom
    exact isOpen_lt (continuous_fst.comp (h0.comp ((continuous_apply 0).comp
      (continuous_subtype_val (p := fun c : Fin 1 → LittleDisk V.1 ↦
        Pairwise fun r s ↦ (c r).Apart (c s)))))) continuous_const

/-- If `g e = −e` for a unit vector `e`, then `g` fixes `((1/4, e/2), (1/4, −e/2))` up to the
swap. -/
theorem smul_pairOf_eq_relabel_swap (𝒰 : GUniverse G U) (g : G) (e : U) (he : ‖e‖ = 1)
    (hg : 𝒰.act g e = -e) :
    g • pairOf 𝒰 e he = (littleDisksOfUniverse 𝒰).relabel (Equiv.swap 0 1) (pairOf 𝒰 e he) := by
  show LittleDiskConfig.map (𝒰.act g).toLinearIsometry (pairOf 𝒰 e he) =
    ⟨(pairOf 𝒰 e he).1 ∘ (Equiv.swap (0 : Fin 2) 1).symm, _⟩
  apply Subtype.ext; funext r
  fin_cases r <;> ext <;> simp [LittleDiskConfig.map, pairOf, hg]

/-- In `ℝ^∞ ⊕ (ℝ^∞)^σ`, `-1` fixes the pair on the sign vector up to the swap. -/
theorem neg_one_smul_signPair :
    (-1 : ℤˣ) • signPair =
      (littleDisksOfUniverse signRealUniverse).relabel (Equiv.swap 0 1) signPair :=
  smul_pairOf_eq_relabel_swap _ _ _ norm_signVec act_neg_one_signVec

/-- For a trivial action, no configuration of two disks is fixed up to the swap. -/
theorem smul_ne_relabel_swap_of_isTrivial (𝒰 : GUniverse G U) (h𝒰 : 𝒰.IsTrivial) (g : G)
    (c : (littleDisksOfUniverse 𝒰).ops 2) :
    g • c ≠ (littleDisksOfUniverse 𝒰).relabel (Equiv.swap 0 1) c := by
  intro hc
  have h1 : g • c = c := Subtype.ext (funext fun r ↦ LittleDisk.ext rfl (h𝒰 g _))
  have h01 : c.1 0 = c.1 ((Equiv.swap (0 : Fin 2) 1).symm 0) :=
    congrArg (fun x : LittleDiskConfig U 2 ↦ x.1 0) (h1.symm.trans hc)
  rw [Equiv.symm_swap, Equiv.swap_apply_left] at h01
  have h := c.2 (show (0 : Fin 2) ≠ 1 by decide)
  have h0 := (c.1 1).radius_pos
  simp only [LittleDisk.apart_iff, h01, sub_self, norm_zero] at h
  linarith

/-- The unit of `D(U)` is the identity disk `v ↦ v`. -/
theorem one_apply (𝒰 : GUniverse G U) :
    ((littleDisksOfUniverse 𝒰).one.1 0).radius = 1 ∧
      ((littleDisksOfUniverse 𝒰).one.1 0).centre = 0 :=
  ⟨rfl, rfl⟩

/-- A permutation permutes the entries of a configuration. -/
theorem relabel_apply (𝒰 : GUniverse G U) {m n : ℕ} (e : Fin m ≃ Fin n)
    (c : (littleDisksOfUniverse 𝒰).ops m) (r : Fin n) :
    ((littleDisksOfUniverse 𝒰).relabel e c).1 r = c.1 (e.symm r) :=
  rfl

/-- The group conjugates each disk: `v ↦ a v + b` is taken to `v ↦ a v + g b`. -/
theorem smul_apply (𝒰 : GUniverse G U) (g : G) {n : ℕ} (c : (littleDisksOfUniverse 𝒰).ops n)
    (r : Fin n) :
    ((g • c).1 r).radius = (c.1 r).radius ∧ ((g • c).1 r).centre = 𝒰.act g (c.1 r).centre :=
  ⟨rfl, rfl⟩

/-- The action is not trivial: in `ℝ^∞ ⊕ (ℝ^∞)^σ`, `-1` moves the pair on the sign vector. -/
theorem exists_smul_ne :
    ∃ (G : Type) (_ : Group G) (_ : TopologicalSpace G) (_ : DiscreteTopology G) (U : Type)
      (_ : NormedAddCommGroup U) (_ : InnerProductSpace ℝ U) (𝒰 : GUniverse G U) (g : G)
      (c : (littleDisksOfUniverse 𝒰).ops 2), g • c ≠ c := by
  refine ⟨ℤˣ, _, _, _, _, _, _, signRealUniverse, -1, signPair, fun h ↦ ?_⟩
  have h0 := congrArg (fun c : LittleDiskConfig _ 2 ↦ (c.1 0).centre) h
  have h1 : signRealUniverse.act (-1) ((1 / 2 : ℝ) • signVec) = (1 / 2 : ℝ) • signVec := h0
  rw [map_smul, act_neg_one_signVec, smul_neg, neg_eq_iff_add_eq_zero, ← add_smul] at h1
  have h2 : ‖((1 / 2 : ℝ) + 1 / 2) • signVec‖ = 0 := by rw [h1, norm_zero]
  rw [norm_smul, norm_signVec] at h2
  norm_num at h2

/-- `D(U)(2)` is nonempty: `U` contains a fixed unit vector. -/
theorem nonempty_ops_two (𝒰 : GUniverse G U) : Nonempty ((littleDisksOfUniverse 𝒰).ops 2) := by
  obtain ⟨u, hu, -⟩ := 𝒰.exists_fixed
  exact ⟨pairOf 𝒰 (‖u‖⁻¹ • u) (by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hu)])⟩

/-- The configuration of one little disk of radius `1/2` with centre `b`, for `‖b‖ ≤ 1/2`. -/
def halfDisk [Nontrivial U] (b : U) (hb : ‖b‖ ≤ 1 / 2) : LittleDiskConfig U 1 :=
  ⟨fun _ ↦ ⟨1 / 2, b, by norm_num, by linarith, fun h ↦ absurd h (not_subsingleton U)⟩, fun r s h ↦ (h (Subsingleton.elim r s)).elim⟩

omit [InnerProductSpace ℝ U] in
/-- The radius and the centre of the disks of a configuration are continuous in it. -/
theorem continuous_radius_centre [InnerProductSpace ℝ U] (j : ℕ) (r : Fin j) :
    Continuous fun c : LittleDiskConfig U j ↦ ((c.1 r).radius, (c.1 r).centre) :=
  (continuous_induced_dom (f := fun d : LittleDisk U ↦ (d.radius, d.centre))).comp
    ((continuous_apply r).comp (continuous_subtype_val (p := fun c : Fin j → LittleDisk U ↦
      Pairwise fun r s ↦ (c r).Apart (c s))))

omit [DiscreteTopology G] in
/-- A universe contains a sequence of vectors `w 0, w 1, …` with `‖w n‖ = 1 / (2 (n + 1))` of
which every finite-dimensional subspace contains only finitely many. -/
theorem exists_seq_finite_mem (𝒰 : GUniverse G U) :
    ∃ w : ℕ → U, (∀ n, ‖w n‖ = 1 / 2 * (1 / ((n : ℝ) + 1))) ∧
      ∀ V : Submodule ℝ U, FiniteDimensional ℝ V → {n | w n ∈ V}.Finite := by
  classical
  let b := Basis.ofVectorSpace ℝ U
  have hι : Cardinal.mk (Basis.ofVectorSpaceIndex ℝ U) = Cardinal.aleph0 := by
    simpa only [Cardinal.lift_id, 𝒰.isUniverse.rank_eq_aleph0] using b.mk_eq_rank
  have : Infinite (Basis.ofVectorSpaceIndex ℝ U) := Cardinal.infinite_iff.2 hι.ge
  let v : ℕ → U := b ∘ Infinite.natEmbedding _
  have hv : LinearIndependent ℝ v :=
    b.linearIndependent.comp _ (Infinite.natEmbedding _).injective
  have hv0 : ∀ n, ‖v n‖ ≠ 0 := fun n ↦ norm_ne_zero_iff.2 (hv.ne_zero n)
  have ha : ∀ n : ℕ, (0 : ℝ) < 1 / 2 * (1 / ((n : ℝ) + 1)) := fun n ↦ by positivity
  refine ⟨fun n ↦ (1 / 2 * (1 / ((n : ℝ) + 1)) * ‖v n‖⁻¹) • v n, fun n ↦ ?_, fun V hV ↦ ?_⟩
  · rw [norm_smul, norm_mul, norm_inv, norm_norm, Real.norm_of_nonneg (ha n).le, mul_assoc,
      inv_mul_cancel₀ (hv0 n), mul_one]
  · have hfin : Finite {n // v n ∈ V} :=
      (LinearIndependent.of_comp V.subtype (v := fun x : {n // v n ∈ V} ↦ (⟨v x, x.2⟩ : V))
        (hv.comp _ Subtype.val_injective)).finite
    refine (Set.finite_coe_iff.1 hfin).subset fun n hn ↦ ?_
    exact (V.smul_mem_iff (mul_ne_zero (ha n).ne' (inv_ne_zero (hv0 n)))).1 hn

/-- The topology of `D(U)(j)` is finer than the topology of the parameters `(a_i, b_i)` of the
disks: the identity from `D(U)(j)` to the configurations in `U` with the norm of `U` is
continuous. -/
theorem continuous_toConfig (𝒰 : GUniverse G U) (j : ℕ) :
    Continuous (X := (littleDisksOfUniverse 𝒰).ops j) (Y := LittleDiskConfig U j) fun c ↦ c := by
  have h : Continuous (X := LittleDisksOfUniverseOps 𝒰 j) (Y := LittleDiskConfig U j)
      fun c ↦ c :=
    continuous_iSup_dom.2 fun V ↦ continuous_coinduced_dom.2 <|
      (continuous_pi fun r ↦ continuous_induced_rng.2 <|
        ((continuous_fst.comp (continuous_radius_centre (U := V.1) j r)).prodMk
          (continuous_subtype_val.comp (continuous_snd.comp
            (continuous_radius_centre (U := V.1) j r))))).subtype_mk _
  exact h

/-- The topology of `D(U)(1)` is strictly finer than the topology of the parameters: the identity
from the configurations in `U`, with the norm of `U`, to `D(U)(1)` is not continuous. The disks of
radius `1/2` with centres `w n`, of which every finite-dimensional subspace contains finitely many,
form a closed subset of `D(U)(1)`, while `w n → 0` in norm and the disk of radius `1/2` with
centre `0` is not among them. -/
theorem not_continuous_ofConfig (𝒰 : GUniverse G U) :
    ¬ Continuous (X := LittleDiskConfig U 1) (Y := (littleDisksOfUniverse 𝒰).ops 1)
      fun c ↦ c := by
  obtain ⟨w, hw, hfin⟩ := exists_seq_finite_mem 𝒰
  have hle : ∀ n, ‖w n‖ ≤ 1 / 2 := fun n ↦ by
    rw [hw n]
    have h1 : 1 / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    nlinarith
  have : Nontrivial U := ⟨⟨w 0, 0, fun h ↦ by
    have h1 := hw 0
    rw [h, norm_zero] at h1
    norm_num at h1⟩⟩
  let S : Set (LittleDiskConfig U 1) := Set.range fun n ↦ halfDisk (w n) (hle n)
  have hS : IsClosed (X := LittleDisksOfUniverseOps 𝒰 1) S := by
    refine isClosed_iSup_iff.2 fun V ↦ isClosed_coinduced.2 ?_
    have hg : Continuous fun c : LittleDiskConfig V.1 1 ↦
        ((c.1 0).radius, ((c.1 0).centre : U)) :=
      (continuous_fst.comp (continuous_radius_centre 1 0)).prodMk
        (continuous_subtype_val.comp (continuous_snd.comp (continuous_radius_centre 1 0)))
    have hT : IsClosed ((fun n ↦ ((1 / 2 : ℝ), w n)) '' {n | w n ∈ V.1}) :=
      ((hfin V.1 V.2.1).image _).isClosed
    convert hT.preimage hg using 1
    ext c
    constructor
    · rintro ⟨n, hn⟩
      have h0 := congrArg (fun x : LittleDiskConfig U 1 ↦ x.1 0) hn
      have hc : w n = ((c.1 0).centre : U) := congrArg LittleDisk.centre h0
      have hr : (1 / 2 : ℝ) = (c.1 0).radius := congrArg LittleDisk.radius h0
      exact ⟨n, by rw [Set.mem_ofPred_eq, hc]; exact (c.1 0).centre.2, Prod.ext hr hc⟩
    · rintro ⟨n, -, hn⟩
      refine ⟨n, Subtype.ext (funext fun r ↦ ?_)⟩
      obtain rfl := Subsingleton.elim r 0
      exact LittleDisk.ext (congrArg Prod.fst hn) (congrArg Prod.snd hn)
  intro hcont
  have hcont' : Continuous (X := LittleDiskConfig U 1) (Y := LittleDisksOfUniverseOps 𝒰 1)
      fun c ↦ c := hcont
  have hS' : IsClosed S := IsClosed.preimage hcont' hS
  have h0 : Tendsto w atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simp only [hw]
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (1 / 2 : ℝ)
  have hlim : Tendsto (fun n ↦ halfDisk (w n) (hle n)) atTop
      (𝓝 (halfDisk (0 : U) (by rw [norm_zero]; norm_num))) := by
    refine tendsto_subtype_rng.2 (tendsto_pi_nhds.2 fun r ↦ ?_)
    rw [(Topology.IsInducing.induced fun d : LittleDisk U ↦ (d.radius, d.centre)).tendsto_nhds_iff]
    exact tendsto_const_nhds.prodMk_nhds h0
  obtain ⟨n, hn⟩ := hS'.mem_of_tendsto hlim (Eventually.of_forall fun n ↦ Set.mem_range_self n)
  have hc : w n = 0 := congrArg (fun x : LittleDiskConfig U 1 ↦ (x.1 0).centre) hn
  have hpos : (0 : ℝ) < 1 / 2 * (1 / ((n : ℝ) + 1)) := by positivity
  rw [← hw n, hc, norm_zero] at hpos
  exact lt_irrefl _ hpos

/-- There is a universe in which the topology of `D(U)(1)` is not that of the parameters. -/
theorem exists_not_continuous_ofConfig :
    ∃ (G : Type) (_ : Group G) (_ : TopologicalSpace G) (_ : DiscreteTopology G) (U : Type)
      (_ : NormedAddCommGroup U) (_ : InnerProductSpace ℝ U) (𝒰 : GUniverse G U),
      ¬ Continuous (X := LittleDiskConfig U 1) (Y := (littleDisksOfUniverse 𝒰).ops 1)
        fun c ↦ c :=
  ⟨ℤˣ, inferInstance, inferInstance, inferInstance, _, inferInstance, inferInstance,
    signRealUniverse, not_continuous_ofConfig signRealUniverse⟩

/-- The universal property of the colimit: a map out of `D(U)(j)` is continuous exactly when it
is continuous on every stage `D_V(U)(j)`, `V` a finite-dimensional subrepresentation. -/
theorem continuous_ops_iff (𝒰 : GUniverse G U) (j : ℕ) {Y : Type} [TopologicalSpace Y]
    (f : (littleDisksOfUniverse 𝒰).ops j → Y) :
    Continuous f ↔ ∀ V ∈ 𝒰.indexingSet.carrier,
      Continuous fun c : LittleDiskConfig V j ↦ f (LittleDiskConfig.map V.subtypeₗᵢ c) := by
  have h : ∀ f : LittleDisksOfUniverseOps 𝒰 j → Y, Continuous f ↔
      ∀ V ∈ 𝒰.indexingSet.carrier,
        Continuous fun c : LittleDiskConfig V j ↦ f (LittleDiskConfig.map V.subtypeₗᵢ c) :=
    fun f ↦ continuous_iSup_dom.trans ⟨fun h V hV ↦ continuous_coinduced_dom.1 (h ⟨V, hV⟩),
      fun h V ↦ continuous_coinduced_dom.2 (h V.1 V.2)⟩
  exact h f

/-- The underlying set of `D(U)(j)` is the union of the stages: every configuration of `j` little
disks in `U` is the image of a configuration in some finite-dimensional subrepresentation `V`. -/
theorem exists_stage_map_eq (𝒰 : GUniverse G U) (j : ℕ) (c : (littleDisksOfUniverse 𝒰).ops j) :
    ∃ V ∈ 𝒰.indexingSet.carrier, ∃ c' : LittleDiskConfig V j,
      LittleDiskConfig.map V.subtypeₗᵢ c' = c := by
  obtain ⟨A, -⟩ := 𝒰.standardIndexingSet.exists_indexingSequence
  choose N hN using A.exists_mem
  obtain ⟨x₀, hx₀, -⟩ := 𝒰.exists_fixed
  have h : ∀ c : LittleDiskConfig U j, ∃ V ∈ 𝒰.indexingSet.carrier, ∃ c' : LittleDiskConfig V j,
      LittleDiskConfig.map V.subtypeₗᵢ c' = c := fun c ↦
    ⟨_, A.space_mem (max (N x₀) (Finset.univ.sup fun r ↦ N (c.1 r).centre)),
      ⟨fun r ↦ ⟨(c.1 r).radius,
      ⟨(c.1 r).centre, A.monotone_space (le_max_of_le_right (Finset.le_sup
        (f := fun r ↦ N (c.1 r).centre) (Finset.mem_univ r))) (hN _)⟩, (c.1 r).radius_pos,
      (c.1 r).radius_add_norm_le, fun hs ↦ absurd (congrArg Subtype.val
        (hs.elim ⟨x₀, A.monotone_space (le_max_left _ _) (hN x₀)⟩ 0)) hx₀⟩,
      fun r s h ↦ (Operad.LittleDisk.apart_iff _ _).2 (by
        have := (Operad.LittleDisk.apart_iff _ _).1 (c.2 h)
        exact this)⟩, rfl⟩
  exact h c

/-- The map from a stage `D_V(U)(j)` to `D(U)(j)` is injective: two configurations in `V` with the
same image in `D(U)(j)` are equal. -/
theorem injective_stage_map (𝒰 : GUniverse G U) (j : ℕ) (V : Submodule ℝ U) :
    Function.Injective (α := LittleDiskConfig V j) (β := (littleDisksOfUniverse 𝒰).ops j)
      (LittleDiskConfig.map V.subtypeₗᵢ) := by
  intro c c' h
  have h' : LittleDiskConfig.map V.subtypeₗᵢ c = LittleDiskConfig.map V.subtypeₗᵢ c' := h
  refine Subtype.ext (funext fun r ↦ ?_)
  have hr := congrFun (congrArg Subtype.val h') r
  have h1 := congrArg LittleDisk.radius hr
  have h2 := congrArg LittleDisk.centre hr
  exact LittleDisk.ext h1 (Subtype.ext h2)

/-- The composition of `D(U)`: the entry `(i, l)` of `(c; d_1, …, d_k)` is `c_i ∘ d_{i,l}`, the
disk of radius `a_i a_{i,l}` with centre `a_i b_{i,l} + b_i`. -/
theorem comp_apply (𝒰 : GUniverse G U) {k : ℕ} (js : Fin k → ℕ)
    (c : (littleDisksOfUniverse 𝒰).ops k) (d : ∀ i, (littleDisksOfUniverse 𝒰).ops (js i))
    (i : Fin k) (l : Fin (js i)) :
    (((littleDisksOfUniverse 𝒰).comp js c d).1 (finSigmaFinEquiv ⟨i, l⟩)).radius =
        (c.1 i).radius * ((d i).1 l).radius ∧
      (((littleDisksOfUniverse 𝒰).comp js c d).1 (finSigmaFinEquiv ⟨i, l⟩)).centre =
        (c.1 i).radius • ((d i).1 l).centre + (c.1 i).centre := by
  have h : ((littleDisksOfUniverse 𝒰).comp js c d).1 (finSigmaFinEquiv ⟨i, l⟩) =
      (c.1 i).comp ((d i).1 l) := by
    have key : ∀ p : Σ i, Fin (js i), p = ⟨i, l⟩ →
        (c.1 p.1).comp ((d p.1).1 p.2) = (c.1 i).comp ((d i).1 l) := by
      rintro _ rfl
      rfl
    exact key _ (Equiv.symm_apply_apply _ _)
  rw [h]
  exact ⟨rfl, rfl⟩

end Operad.LittleDisksUniverseSanity

end
