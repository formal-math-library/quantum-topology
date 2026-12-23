/-
The boundary carries the homology of a compact manifold in space.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.GeometricClosure
import Canon.Lemmas.Covering.TransportOfLoops
import Canon.Lemmas.Covering.TransportPotential
import Canon.Lemmas.LowDimensionalTopology.SeifertBordered.Meridian
import Canon.Lemmas.TopManifold.CollarInterior

/-!
# Homology of a piece in space

A homomorphism from the group of a compact connected manifold in space is trivial when it is
trivial on the loops of the frontier: it extends by the trivial one over the rest of space, which
is simply connected.  For a piece with a bordered Seifert group this makes the
base planar and the orders of the cones pairwise coprime.

## Main results

* `LowDimensionalTopology.Tower.eq_one_of_frontier_loops`, `LowDimensionalTopology.Tower.eq_one_of_tori`:
  homomorphisms trivial on the frontier.
* `LowDimensionalTopology.Tower.planar_of_borderedGroup`: the base of a piece in space.
-/

open Set Topology TopManifold
open scoped unitInterval
open LowDimensionalTopology.SeifertBordered FundamentalGroup

noncomputable section

namespace LowDimensionalTopology.Tower

/-- A transport that is trivial on the loops of a set has a potential on it. -/
theorem exists_isPotentialOn_of_loops {X : Type*} [TopologicalSpace X] {G : Type*} [Group G]
    (τ : PathTransport X G) {Q : Set X}
    (h : ∀ x (γ : Path x x), (∀ t, γ t ∈ Q) → τ.toFun γ = 1) :
    ∃ u : X → G, τ.IsPotentialOn Q u := by
  classical
  let r : X → X := fun x => @Classical.epsilon X ⟨x⟩ fun z => JoinedIn Q z x
  have hr : ∀ x ∈ Q, JoinedIn Q (r x) x := fun x hx =>
    Classical.epsilon_spec (p := fun z => JoinedIn Q z x) ⟨x, JoinedIn.refl hx⟩
  refine ⟨fun x => if hx : x ∈ Q then τ.toFun (hr x hx).somePath else 1, fun a b γ hγ => ?_⟩
  have ha : a ∈ Q := by simpa using hγ 0
  have hb : b ∈ Q := by simpa using hγ 1
  simp only [dif_pos ha, dif_pos hb]
  have hab : JoinedIn Q a b := ⟨γ, hγ⟩
  have e : r a = r b := by
    show @Classical.epsilon X ⟨a⟩ _ = @Classical.epsilon X ⟨b⟩ _
    rw [show (fun z => JoinedIn Q z a) = fun z => JoinedIn Q z b from funext fun z =>
      propext ⟨fun hz => hz.trans hab, fun hz => hz.trans hab.symm⟩]
  set p := (hr a ha).somePath
  set q := (hr b hb).somePath.cast e rfl
  have hloop := h (r a) ((p.trans γ).trans q.symm) fun t => by
    refine Path.trans_mem (Path.trans_mem (hr a ha).somePath_mem hγ) (fun t => ?_) t
    exact (hr b hb).somePath_mem _
  rw [τ.map_trans, τ.map_trans, PathTransport.toFun_symm, mul_inv_eq_one] at hloop
  rw [eq_inv_mul_iff_mul_eq, hloop]
  exact τ.toFun_congr _ _ fun _ => rfl

variable {P : Set (EuclideanSpace ℝ (Fin 3))} {x₀ : P} {A : Type*} [Group A]

/-- **A homomorphism trivial on the frontier is trivial.** -/
theorem eq_one_of_frontier_loops (hP : IsCompact P) (hconn : IsConnected P)
    (hman : IsTopologicalManifold 3 P) (F : FundamentalGroup P x₀ →* A)
    (hF : ∀ (y : P) (q : Path y y), (∀ t, (q t : EuclideanSpace ℝ (Fin 3)) ∈ frontier P) →
      ∀ γ : Path x₀ y, F (FundamentalGroup.fromPath
        (Path.Homotopic.Quotient.mk ((γ.trans q).trans γ.symm))) = 1) :
    F = 1 := by
  classical
  have : CompactSpace P := isCompact_iff_compactSpace.1 hP
  have : ConnectedSpace P := isConnected_iff_connectedSpace.1 hconn
  have := hman.pathConnectedSpace
  -- the transport of the homomorphism
  obtain ⟨T, -, hTloop, -⟩ := PathTransport.exists_family_of_loops
    (PathTransport.trivial P Aᵐᵒᵖ) (C := Unit) (x := fun _ => x₀)
    (fun y => ⟨(), PathConnectedSpace.joined x₀ y, fun _ _ => rfl⟩) (V := Bool)
    (fun b _ => if b then
      { toFun := fun g => MulOpposite.op (F g.unop)
        map_one' := congrArg MulOpposite.op (map_one F)
        map_mul' := fun g g' => by
          show MulOpposite.op (F (g'.unop * g.unop)) = _
          rw [map_mul, MulOpposite.op_mul] } else 1) false (fun _ p => rfl)
  set τ := T true
  have hτ : ∀ p : Path x₀ x₀,
      τ.toFun p =
        MulOpposite.op (F (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p))) := fun p =>
    hTloop true () p
  have hτbd : ∀ (y : P) (q : Path y y), (∀ t, q t ∈ boundary 3 P) → τ.toFun q = 1 :=
      fun y q hq => by
    let γ := PathConnectedSpace.somePath x₀ y
    have h := hF y q (fun t => (mem_boundary_iff_mem_frontier hP.isClosed hman _).1 (hq t)) γ
    rw [← MulOpposite.op_eq_one_iff, ← hτ, τ.map_trans, τ.map_trans, PathTransport.toFun_symm,
      mul_inv_eq_one] at h
    exact mul_eq_left.1 h
  -- a potential on a collar
  obtain ⟨k, hk, hk0, hkY, hop⟩ := exists_boundaryCollar hman
  set C : Set P := k '' {p | (p.2 : ℝ) < 1}
  have hbd : ∀ w ∈ boundary 3 P, w ∈ C := fun w hw => ⟨(⟨w, hw⟩, 0), by simp, hk0 _⟩
  obtain ⟨u, hu⟩ : ∃ u : P → Aᵐᵒᵖ, τ.IsPotentialOn C u := by
    refine exists_isPotentialOn_of_loops τ fun x γ hγ => ?_
    let ρ : I → boundary 3 P × I := fun t => hk.isEmbedding.toHomeomorph.symm
      ⟨γ t, image_subset_range _ _ (hγ t)⟩
    have hρc : Continuous ρ :=
      hk.isEmbedding.toHomeomorph.symm.continuous.comp (γ.continuous.subtype_mk _)
    have hkρ : ∀ t, k (ρ t) = γ t := fun t => congrArg Subtype.val
      (hk.isEmbedding.toHomeomorph.apply_symm_apply ⟨γ t, image_subset_range _ _ (hγ t)⟩)
    have hρ01 : ρ 0 = ρ 1 := hk.injective (by rw [hkρ, hkρ, γ.source, γ.target])
    let f₀ : C(I, P) := ⟨γ, γ.continuous⟩
    let f₁ : C(I, P) := ⟨fun t => k ((ρ t).1, 0), by fun_prop⟩
    let H : f₀.Homotopy f₁ :=
      { toFun := fun p => k ((ρ p.2).1, (ρ p.2).2 * σ p.1)
        continuous_toFun := by fun_prop
        map_zero_left := fun t => by simp [f₀, hkρ]
        map_one_left := fun t => by simp [f₁] }
    let e : Path (0 : I) 1 := ⟨ContinuousMap.id I, rfl, rfl⟩
    have h := τ.map_homotopic (Path.Homotopic.map_trans_evalAt H e)
    rw [τ.map_trans, τ.map_trans] at h
    have h01 : τ.toFun (H.evalAt 1) = τ.toFun (H.evalAt 0) := τ.toFun_congr _ _ fun v => by
      show k ((ρ 1).1, (ρ 1).2 * σ v) = k ((ρ 0).1, (ρ 0).2 * σ v)
      rw [hρ01]
    have hq : τ.toFun (e.map f₁.continuous) = 1 := by
      refine (τ.toFun_congr (e.map f₁.continuous) ((e.map f₁.continuous).cast
        (show f₁ 0 = f₁ 0 from rfl)
        (show f₁ 0 = f₁ 1 from congrArg (fun z => k (z.1, 0)) hρ01)) fun _ => rfl).trans
        (hτbd _ _ fun t => ?_)
      show k ((ρ t).1, 0) ∈ _
      rw [hk0]
      exact ((ρ t).1).2
    rw [h01, hq, mul_one] at h
    exact (τ.toFun_congr γ (e.map f₀.continuous) fun _ => rfl).trans (mul_eq_right.1 h)
  -- the transport over space
  let U : Set (EuclideanSpace ℝ (Fin 3)) := interior P
  obtain ⟨O, hO, hOC⟩ := isOpen_induced_iff.1 hop
  let V : Set (EuclideanSpace ℝ (Fin 3)) := Pᶜ ∪ O
  have hUV : U ∪ V = univ := eq_univ_of_forall fun z => by
    by_cases hz : z ∈ P
    · by_cases hzi : z ∈ interior P
      · exact .inl hzi
      · exact .inr (.inr (hOC.symm.subset (hbd ⟨z, hz⟩
          ((mem_boundary_iff_mem_frontier hP.isClosed hman _).2 ⟨subset_closure hz, hzi⟩))))
    · exact .inr (.inl hz)
  let w : EuclideanSpace ℝ (Fin 3) → Aᵐᵒᵖ := fun z => if hz : z ∈ P then u ⟨z, hz⟩ else 1
  let Φ : ∀ a b : EuclideanSpace ℝ (Fin 3), Path a b → Aᵐᵒᵖ := fun a b p =>
    if hp : ∀ t, p t ∈ U then w a * τ.toFun (p.subtypeMk fun t => interior_subset (hp t)) * (w b)⁻¹
    else 1
  have hcU : VanKampen.IsCocycleOn U Φ := by
    refine ⟨fun {a b c} p q hp hq => ?_, fun {a b} p q hp hq hpq => ?_⟩
    · simp only [Φ]
      rw [dif_pos (Path.trans_mem hp hq), dif_pos hp, dif_pos hq,
        Path.subtypeMk_trans p q (fun t => interior_subset (hp t))
          (fun t => interior_subset (hq t)),
        τ.map_trans]
      group
    · simp only [Φ]
      rw [dif_pos hp, dif_pos hq]
      refine congrArg (fun c => w a * c * (w b)⁻¹) (τ.map_homotopic ?_)
      exact Path.Homotopic.of_forall_eq (fun _ => rfl) (fun _ => rfl)
        (hpq.map ⟨inclusion interior_subset, continuous_inclusion _⟩)
  have hΦV : ∀ {a b : EuclideanSpace ℝ (Fin 3)} (p : Path a b), (∀ t, p t ∈ V) →
      Φ a b p = 1 := fun {a b} p hp => by
    simp only [Φ]
    split_ifs with hpU
    · have hC : ∀ t, p.subtypeMk (fun t => interior_subset (hpU t)) t ∈ C := fun t =>
        hOC.subset ((hp t).resolve_left (not_not_intro (interior_subset (hpU t))))
      rw [hu _ hC]
      have ha : a ∈ P := by simpa using interior_subset (hpU 0)
      have hb : b ∈ P := by simpa using interior_subset (hpU 1)
      simp [w, dif_pos ha, dif_pos hb]
    · rfl
  have hcV : VanKampen.IsCocycleOn V Φ :=
    ⟨fun p q hp hq => by rw [hΦV p hp, hΦV q hq, hΦV _ (Path.trans_mem hp hq), one_mul],
      fun p q hp hq _ => by rw [hΦV p hp, hΦV q hq]⟩
  obtain ⟨Ψ, hΨ, hΨt, hΨh⟩ := VanKampen.exists_extension isOpen_interior
    ((hP.isClosed.isOpen_compl).union hO) hUV hcU hcV
  have hΨrefl : ∀ a, Ψ a a (Path.refl a) = 1 := fun a => mul_eq_left.1
    ((hΨt (Path.refl a) (Path.refl a)).symm.trans (by rw [Path.refl_trans_refl]))
  have hint : ∀ (y : P) (q : Path y y), (∀ t, (q t).1 ∈ U) → τ.toFun q = 1 := fun y q hq => by
    have h := hΨh _ _ (SimplyConnectedSpace.paths_homotopic (q.map continuous_subtype_val)
      (Path.refl y.1))
    rw [hΨrefl, hΨ _ (.inl hq)] at h
    simp only [Φ] at h
    rw [dif_pos (show ∀ t, q.map continuous_subtype_val t ∈ U from hq), mul_inv_eq_one,
      mul_eq_left] at h
    exact (τ.toFun_congr _ _ fun _ => rfl).trans h
  -- every loop is pushed into the interior
  obtain ⟨G, hG0, hG1, -⟩ := exists_push_off_boundary hman
  refine MonoidHom.ext fun g => ?_
  obtain ⟨p, hp⟩ := Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath g)
  rw [MonoidHom.one_apply, show g = FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p) from
    hp.symm, ← MulOpposite.op_eq_one_iff, ← hτ]
  let H : (ContinuousMap.id P).Homotopy ⟨fun z => G (z, 1), by fun_prop⟩ :=
    { toFun := fun q => G (q.2, q.1)
      continuous_toFun := by fun_prop
      map_zero_left := hG0
      map_one_left := fun _ => rfl }
  have h := τ.map_homotopic (Path.Homotopic.map_trans_evalAt H p)
  rw [τ.map_trans, τ.map_trans,
    hint _ (p.map (⟨fun z => G (z, 1), by fun_prop⟩ : C(P, P)).continuous) fun t => ?_,
    mul_one, mul_eq_right] at h
  · exact (τ.toFun_congr p (p.map (ContinuousMap.id P).continuous) fun _ => rfl).trans h
  by_contra hi
  exact hG1 (p t) ((mem_boundary_iff_mem_frontier hP.isClosed hman _).2
    ⟨subset_closure (G (p t, 1)).2, hi⟩)

/-- **A homomorphism that kills the groups of the boundary tori is trivial.** -/
theorem eq_one_of_tori (hP : IsCompact P) (hconn : IsConnected P)
    (hman : IsTopologicalManifold 3 P) {n : ℕ} (φ : Fin n → C(Circle × Circle, P))
    (hφ : ∀ i, IsClosedEmbedding (φ i))
    (hd : Pairwise fun i k => Disjoint (range (φ i)) (range (φ k)))
    (hcov : ⋃ i, range (φ i) = Canon.manifoldBoundary 3 P) (F : FundamentalGroup P x₀ →* A)
    (hF : ∀ i, ∃ p : Path (φ i (1, 1)) x₀, ∀ v,
      F (fundamentalGroupMulEquivOfPath p (FundamentalGroup.map (φ i) (1, 1) v)) = 1) :
    F = 1 := by
  refine eq_one_of_frontier_loops hP hconn hman F fun y q hq γ => ?_
  -- the loop lies on one torus
  have hqb : range q ⊆ ⋃ i, range (φ i) := by
    rintro _ ⟨t, rfl⟩
    rw [hcov, ← hman.boundary_eq_other]
    exact (mem_boundary_iff_mem_frontier hP.isClosed hman _).2 (hq t)
  obtain ⟨i, hi⟩ := mem_iUnion.1 (hqb (mem_range_self 0))
  have hqi : range q ⊆ range (φ i) := by
    have hclopen : IsClopen (q ⁻¹' range (φ i)) := by
      refine ⟨(hφ i).isClosed_range.preimage q.continuous, isClosed_compl_iff.1 ?_⟩
      rw [show (q ⁻¹' range (φ i))ᶜ = ⋃ k ∈ {k | k ≠ i}, q ⁻¹' range (φ k) from ?_]
      · exact (toFinite _).isClosed_biUnion fun k _ => (hφ k).isClosed_range.preimage q.continuous
      refine Subset.antisymm (fun t ht => ?_) (iUnion₂_subset fun k hk t ht =>
        disjoint_left.1 (hd hk) ht)
      obtain ⟨k, hk⟩ := mem_iUnion.1 (hqb (mem_range_self t))
      exact mem_biUnion (show k ≠ i from fun e => ht (e ▸ hk)) hk
    rintro _ ⟨t, rfl⟩
    exact (hclopen.eq_univ ⟨0, hi⟩).ge (mem_univ t)
  obtain ⟨a, rfl⟩ : y ∈ range (φ i) := by simpa using hqi (mem_range_self 0)
  let ι := (hφ i).isEmbedding.toHomeomorph
  let q₀ : I → Circle × Circle := fun t => ι.symm ⟨q t, hqi (mem_range_self t)⟩
  have hq₀ : ∀ t, φ i (q₀ t) = q t := fun t =>
    congrArg Subtype.val (ι.apply_symm_apply ⟨q t, hqi (mem_range_self t)⟩)
  let q' : Path a a :=
    { toFun := q₀
      continuous_toFun := ι.symm.continuous.comp (q.continuous.subtype_mk _)
      source' := (hφ i).injective (by rw [hq₀, q.source])
      target' := (hφ i).injective (by rw [hq₀, q.target]) }
  let δ : Path ((1, 1) : Circle × Circle) a := PathConnectedSpace.somePath _ _
  have hqq : q'.map (φ i).continuous = q := Path.ext (funext hq₀)
  obtain ⟨p, hp⟩ := hF i
  set X := fundamentalGroupMulEquivOfPath p (FundamentalGroup.map (φ i) (1, 1)
    (fromPath (Path.Homotopic.Quotient.mk ((δ.trans q').trans δ.symm))))
  have hX : F X = 1 := by
    exact hp _
  let c : FundamentalGroup P x₀ :=
    fromPath (Path.Homotopic.Quotient.mk ((γ.trans (δ.map (φ i).continuous).symm).trans p))
  suffices h : fromPath (Path.Homotopic.Quotient.mk ((γ.trans q).trans γ.symm)) = c⁻¹ * X * c by
    rw [h, map_mul, map_mul, hX, map_inv, mul_one, inv_mul_cancel]
  rw [mul_def, mul_def, inv_def]
  have hmap : FundamentalGroup.map (φ i) (1, 1)
      (fromPath (Path.Homotopic.Quotient.mk ((δ.trans q').trans δ.symm))) =
        fromPath (Path.Homotopic.Quotient.mk
          (((δ.trans q').trans δ.symm).map (φ i).continuous)) := rfl
  have hcancel : ∀ {u v w : P} (l : Path.Homotopic.Quotient u v)
      (m : Path.Homotopic.Quotient u w), l.trans (l.symm.trans m) = m := fun l m => by
    rw [← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
      Path.Homotopic.Quotient.refl_trans]
  have hcancel' : ∀ {u v w : P} (l : Path.Homotopic.Quotient u v)
      (m : Path.Homotopic.Quotient v w), l.symm.trans (l.trans m) = m := fun l m => by
    rw [← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
      Path.Homotopic.Quotient.refl_trans]
  simp only [X, c]
  rw [hmap, fundamentalGroupMulEquivOfPath_apply, ← Path.Homotopic.Quotient.mk_symm]
  simp [← hqq, Path.trans_symm, Path.map_trans, ← Path.map_symm, hcancel,
    hcancel', Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
    Path.Homotopic.Quotient.trans_assoc]


/-- **The base of a piece in space is planar and its cones have coprime orders.** -/
theorem planar_of_borderedGroup (hP : IsCompact P) (hconn : IsConnected P)
    (hman : IsTopologicalManifold 3 P) {ε : Bool} {g r n : ℕ} {α : Fin r → ℕ} {β : Fin r → ℤ}
    (hg : ε = false → g ≠ 0) (hα : ∀ i, α i ≠ 0) (φ : Fin n → C(Circle × Circle, P))
    (hφ : ∀ i, IsClosedEmbedding (φ i))
    (hd : Pairwise fun i k => Disjoint (range (φ i)) (range (φ k)))
    (hcov : ⋃ i, range (φ i) = Canon.manifoldBoundary 3 P)
    (e : FundamentalGroup P x₀ ≃* SeifertBordered.BorderedGroup ε g n α β)
    (hper : ∀ i, ∃ p : Path (φ i (1, 1)) x₀,
      (FundamentalGroup.map (φ i) (1, 1)).range.map (e.toMonoidHom.comp
        (FundamentalGroup.fundamentalGroupMulEquivOfPath p).toMonoidHom) =
          SeifertBordered.peripheralSubgroup i) :
    ε = true ∧ g = 0 ∧ Pairwise fun i k => Nat.Coprime (α i) (α k) := by
  refine planar_of_peripheral_sup_commutator (n := n) (β := β) hg hα ?_
  set N := (⨆ j, peripheralSubgroup j) ⊔ commutator (BorderedGroup ε g n α β) with hN
  have : N.Normal := Subgroup.Normal.mk fun y hy z => by
    rw [show z * y * z⁻¹ = z * y * z⁻¹ * y⁻¹ * y by group]
    refine mul_mem (le_sup_right (a := ⨆ j, peripheralSubgroup j) ?_) hy
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top z) (Subgroup.mem_top y)
  let _ : CommGroup (BorderedGroup ε g n α β ⧸ N) :=
    { (inferInstance : Group (BorderedGroup ε g n α β ⧸ N)) with
      mul_comm := fun a b => by
        induction a using QuotientGroup.induction_on with | _ a => ?_
        induction b using QuotientGroup.induction_on with | _ b => ?_
        refine QuotientGroup.eq.2 (le_sup_right (a := ⨆ j, peripheralSubgroup j) ?_)
        rw [show (a * b)⁻¹ * (b * a) = b⁻¹ * a⁻¹ * b⁻¹⁻¹ * a⁻¹⁻¹ by group]
        exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _) }
  set F : FundamentalGroup P x₀ →* BorderedGroup ε g n α β ⧸ N :=
    (QuotientGroup.mk' N).comp e.toMonoidHom
  suffices hF : F = 1 by
    refine eq_top_iff.2 fun z _ => ?_
    simpa [F] using DFunLike.congr_fun hF (e.symm z)
  refine eq_one_of_tori hP hconn hman φ hφ hd hcov F fun i => ?_
  obtain ⟨p, hp⟩ := hper i
  refine ⟨p, fun v => (QuotientGroup.eq_one_iff _).2
    (Subgroup.mem_sup_left (Subgroup.mem_iSup_of_mem i ?_))⟩
  rw [← hp]
  exact Subgroup.mem_map.2 ⟨_, ⟨_, rfl⟩, rfl⟩

end LowDimensionalTopology.Tower
