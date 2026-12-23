/-
Pieces of a space on whose loops a path transport is trivial, and their unions.
-/
import Canon.Lemmas.Covering.GaugeClassesFinite
import Canon.Lemmas.Covering.PullbackPotential
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Topology.Algebra.Module.LocallyConvex
import Mathlib.Topology.Connected.LocallyPathConnected
import Mathlib.Topology.Homotopy.Path
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.Subpath

/-!
# Pieces with a potential

Let `X` be a space in which small loops are null-homotopic and `τ` a path transport on it. A
piece is a compact, path connected, locally path connected subset with a potential of `τ`, so
that `τ` is trivial on its loops. Attaching to a piece the image of a compact space keeps the
property when `τ` is trivial on the loops of that space, any two points sent into the piece are
joined by a path on which `τ` is the quotient of the potential, and any other two points with
one image by a path on which it is trivial. So no van Kampen theorem is needed for closed unions:
a function which is a potential along each parametrisation is one on their union. When this
holds for every transport the loops of the piece are null-homotopic in `X`.

## Main definitions and results

* `DiscEmbedding.IsPotentialPiece`, `DiscEmbedding.LoopNullPiece`: the two kinds of pieces.
* `DiscEmbedding.isPotentialOn_of_param`: potentials along parametrisations give one on the union.
* `DiscEmbedding.IsPotentialPiece.attach`, `.attach_retract`, `.range`, `.union`.
* `DiscEmbedding.LoopNullPiece.of_forall`: null loops from all transports.
* `DiscEmbedding.LoopNullPiece.isPotentialPiece`, `.range`, `.union`: the same for null loops.
-/

open Set Function Filter Metric
open scoped Topology unitInterval

noncomputable section

namespace DiscEmbedding

universe u v w

variable {X : Type u} [TopologicalSpace X] {G : Type v} [Group G] {τ : PathTransport X G}

/-- A compact, path connected and locally path connected subset with a potential of the
transport. -/
structure IsPotentialPiece (τ : PathTransport X G) (S : Set X) : Prop where
  /-- It is compact. -/
  isCompact : IsCompact S
  /-- It is path connected. -/
  isPathConnected : IsPathConnected S
  /-- It is locally path connected. -/
  locallyPathConnected : LocallyPathConnectedSpace ↥S
  /-- It has a potential. -/
  exists_potential : ∃ u : X → G, τ.IsPotentialOn S u

/-- A compact, path connected and locally path connected subset whose loops are null-homotopic in
the space. -/
structure LoopNullPiece (S : Set X) : Prop where
  /-- It is compact. -/
  isCompact : IsCompact S
  /-- It is path connected. -/
  isPathConnected : IsPathConnected S
  /-- It is locally path connected. -/
  locallyPathConnected : LocallyPathConnectedSpace ↥S
  /-- Its loops are null-homotopic in the space. -/
  null : ∀ {x : X} (γ : Path x x), (∀ t, γ t ∈ S) → γ.Homotopic (Path.refl x)

/-- A concatenation runs where its two parts run. -/
theorem trans_apply_mem {x y z : X} {S : Set X} {p : Path x y} {q : Path y z} (hp : ∀ t, p t ∈ S)
    (hq : ∀ t, q t ∈ S) (t : I) : (p.trans q) t ∈ S := by
  rw [Path.trans_apply]
  split_ifs
  exacts [hp _, hq _]

/-- A path reversed runs where the path runs. -/
theorem symm_apply_mem {x y : X} {S : Set X} {p : Path x y} (hp : ∀ t, p t ∈ S) (t : I) :
    p.symm t ∈ S := hp _

/-- Two paths between the same points are homotopic when together they make a null loop. -/
theorem homotopic_of_trans_symm {x y : X} {p q : Path x y}
    (h : (p.trans q.symm).Homotopic (Path.refl x)) : p.Homotopic q := by
  rw [← Path.Homotopic.Quotient.eq] at h ⊢
  simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
    Path.Homotopic.Quotient.mk_refl] at h
  have h' := congrArg (fun r => Path.Homotopic.Quotient.trans r (Path.Homotopic.Quotient.mk q)) h
  simpa [Path.Homotopic.Quotient.trans_assoc] using h'

/-- In a piece with null loops any two paths between the same points are homotopic. -/
theorem LoopNullPiece.homotopic {S : Set X} (hS : LoopNullPiece S) {x y : X} {p q : Path x y}
    (hp : ∀ t, p t ∈ S) (hq : ∀ t, q t ∈ S) : p.Homotopic q :=
  homotopic_of_trans_symm (hS.null _ (trans_apply_mem hp (symm_apply_mem hq)))

/-- Every transport has a potential on a piece with null loops. -/
theorem LoopNullPiece.isPotentialPiece {S : Set X} (hS : LoopNullPiece S)
    (τ : PathTransport X G) : IsPotentialPiece τ S := by
  classical
  obtain ⟨x₀, hx₀, hj⟩ := hS.isPathConnected
  refine ⟨hS.isCompact, hS.isPathConnected, hS.locallyPathConnected,
    fun x => if hx : x ∈ S then τ.toFun (hj hx).somePath else 1, fun a b γ hγ => ?_⟩
  have ha : a ∈ S := γ.source ▸ hγ 0
  have hb : b ∈ S := γ.target ▸ hγ 1
  simp only [dif_pos ha, dif_pos hb]
  rw [eq_inv_mul_iff_mul_eq, ← τ.map_trans]
  exact τ.map_homotopic (hS.homotopic (trans_apply_mem (hj ha).somePath_mem hγ)
    (hj hb).somePath_mem)

/-- The transport is trivial on the loops of a piece. -/
theorem IsPotentialPiece.toFun_eq_one {S : Set X} (hS : IsPotentialPiece τ S) {x : X}
    (γ : Path x x) (hγ : ∀ t, γ t ∈ S) : τ.toFun γ = 1 := by
  obtain ⟨u, hu⟩ := hS.exists_potential
  rw [hu γ hγ, inv_mul_cancel]

/-- A space whose loops are null-homotopic as soon as every transport is trivial on them. -/
theorem homotopic_refl_of_forall_transport {x : X} (γ : Path x x)
    (h : ∀ (G : Type u) [Group G] (τ : PathTransport X G), τ.toFun γ = 1) :
    γ.Homotopic (Path.refl x) := by
  classical
  -- the transport into the fundamental group at `x` on the component of `x`
  let c : ∀ a, Path.Homotopic.Quotient x x → Joined x a → Path.Homotopic.Quotient x a :=
    fun _ q ha => q.trans (Path.Homotopic.Quotient.mk ha.somePath)
  let r : ∀ a, Joined x a → Path.Homotopic.Quotient x a := fun a =>
    c a (Path.Homotopic.Quotient.refl x)
  let τ : PathTransport X (FundamentalGroup X x)ᵐᵒᵖ :=
    { toFun := fun {a b} p => if ha : Joined x a then MulOpposite.op (FundamentalGroup.fromPath
        (((r a ha).trans (Path.Homotopic.Quotient.mk p)).trans (r b (ha.trans ⟨p⟩)).symm)) else 1
      map_trans := fun {a b d} p q => by
        by_cases ha : Joined x a
        · have hb : Joined x b := ha.trans ⟨p⟩
          rw [dif_pos ha, dif_pos ha, dif_pos hb, ← MulOpposite.op_mul, FundamentalGroup.mul_def]
          refine congrArg MulOpposite.op (congrArg _ ?_)
          simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.trans_assoc]
          rw [← Path.Homotopic.Quotient.trans_assoc (r b hb).symm (r b hb),
            Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans]
        · have hb : ¬ Joined x b := fun hb => ha (hb.trans (Joined.symm ⟨p⟩))
          rw [dif_neg ha, dif_neg ha, dif_neg hb, one_mul]
      map_homotopic := fun {a b p p'} hp => by
        by_cases ha : Joined x a
        · rw [dif_pos ha, dif_pos ha, Path.Homotopic.Quotient.eq.2 hp]
        · rw [dif_neg ha, dif_neg ha] }
  have hx : Joined x x := Joined.refl x
  have h1 := congrArg MulOpposite.unop (h _ τ)
  simp only [τ, dif_pos hx, MulOpposite.unop_op, MulOpposite.unop_one] at h1
  have h2 : ((r x hx).trans (Path.Homotopic.Quotient.mk γ)).trans (r x hx).symm =
      Path.Homotopic.Quotient.refl x := h1
  have h3 := congrArg (fun q => ((r x hx).symm.trans q).trans (r x hx)) h2
  simp only [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
    Path.Homotopic.Quotient.trans_refl] at h3
  rw [← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
    Path.Homotopic.Quotient.refl_trans] at h3
  exact Path.Homotopic.Quotient.eq.1 h3

/-- A subset is a piece with null loops when it is a piece for every transport. -/
theorem LoopNullPiece.of_forall {S : Set X}
    (h : ∀ (G : Type u) [Group G] (τ : PathTransport X G), IsPotentialPiece τ S) :
    LoopNullPiece S := by
  have h0 := h PUnit ⟨fun _ => 1, fun _ _ => rfl, fun _ => rfl⟩
  exact ⟨h0.isCompact, h0.isPathConnected, h0.locallyPathConnected, fun γ hγ =>
    homotopic_refl_of_forall_transport γ fun G _ τ => (h G τ).toFun_eq_one γ hγ⟩

/-- A function which is a potential along finitely many parametrised compact sets is one on their
union, in a space with null small loops. -/
theorem isPotentialOn_of_param [T2Space X]
    (hX : ∀ x : X, ∃ V ∈ 𝓝 x, ∀ (a : X) (l : Path a a), (∀ t, l t ∈ V) →
      l.Homotopic (Path.refl a))
    {ι : Type*} [Finite ι] {D : ι → Type*} [∀ i, TopologicalSpace (D i)]
    [∀ i, CompactSpace (D i)] [∀ i, LocallyPathConnectedSpace (D i)] (φ : ∀ i, C(D i, X))
    {u : X → G} (hu : ∀ i (a b : D i) (p : Path a b),
      τ.toFun (p.map (φ i).continuous) = (u (φ i a))⁻¹ * u (φ i b)) :
    τ.IsPotentialOn (⋃ i, Set.range (φ i)) u := by
  classical
  intro a b c hc
  have hlift : ∀ t, ∃ i d, φ i d = c t := fun t => by simpa using hc t
  let F : I → G := fun t => τ.toFun (c.subpath 0 t) * (u (c t))⁻¹
  have hloc : ∀ t, ∀ᶠ s in 𝓝 t, F s = F t := fun t => by
    obtain ⟨V, hV, hVnull⟩ := hX (c t)
    obtain ⟨O, hOV, hO, htO⟩ := mem_nhds_iff.1 hV
    let N : ∀ i, Set (D i) := fun i =>
      ⋃ d ∈ φ i ⁻¹' {c t}, pathComponentIn (φ i ⁻¹' O) d
    have hN : ∀ i, IsOpen (N i) := fun i =>
      isOpen_biUnion fun d _ => (hO.preimage (φ i).continuous).pathComponentIn d
    have hK : IsClosed (⋃ i, φ i '' (N i)ᶜ) := isClosed_iUnion_of_finite fun i =>
      ((hN i).isClosed_compl.isCompact.image (φ i).continuous).isClosed
    have htK : c t ∉ ⋃ i, φ i '' (N i)ᶜ := by
      simp only [mem_iUnion, mem_image, mem_compl_iff, not_exists, not_and]
      intro i d hd he
      exact hd (mem_iUnion₂.2 ⟨d, he,
        mem_pathComponentIn_self (show φ i d ∈ O from he ▸ htO)⟩)
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1
      (((hO.sdiff hK).preimage c.continuous).mem_nhds ⟨htO, htK⟩)
    filter_upwards [Metric.ball_mem_nhds t hε] with s hs
    have hsub : ∀ r, (c.subpath t s) r ∈ O := fun r => by
      obtain ⟨w, hw, hwe⟩ := (Path.range_subpath c t s).subset ⟨r, rfl⟩
      refine hwe ▸ (hball ?_).1
      rw [mem_ball, Subtype.dist_eq, Real.dist_eq]
      refine lt_of_le_of_lt (abs_sub_left_of_mem_uIcc (a := (t : ℝ)) (b := (s : ℝ)) ?_) ?_
      · simpa [uIcc, mem_Icc, ← Subtype.coe_le_coe] using hw
      · simpa [Subtype.dist_eq, Real.dist_eq] using hs
    obtain ⟨i, d, hd⟩ := hlift s
    have hdN : d ∈ N i := by
      by_contra h
      exact (hball hs).2 (mem_iUnion.2 ⟨i, d, h, hd⟩)
    obtain ⟨d₀, hd₀, hd₀d⟩ := mem_iUnion₂.1 hdN
    obtain ⟨p, hp⟩ : ∃ p : Path d₀ d, ∀ r, φ i (p r) ∈ O :=
      ⟨hd₀d.somePath, hd₀d.somePath_mem⟩
    have hgen : ∀ (y y' : X) (ρ : Path y y'), φ i d₀ = y → φ i d = y' → (∀ r, ρ r ∈ O) →
        τ.toFun ρ = (u y)⁻¹ * u y' := by
      rintro _ _ ρ rfl rfl hρ
      have e := τ.map_homotopic (hVnull _ (ρ.trans (p.map (φ i).continuous).symm) fun r =>
        hOV (trans_apply_mem hρ (symm_apply_mem hp) r))
      rw [τ.map_trans, PathTransport.toFun_symm, PathTransport.map_refl, mul_inv_eq_one] at e
      rw [e, hu i d₀ d p]
    have e := τ.map_subpath_mul c 0 t s
    simp only [F]
    rw [← e, hgen _ _ _ hd₀ hd hsub]
    group
  have hF := ((IsLocallyConstant.iff_eventually_eq F).2 hloc).apply_eq_of_preconnectedSpace 1 0
  simp only [F, Path.subpath_self, PathTransport.map_refl, one_mul, Path.subpath_zero_one,
    PathTransport.map_cast, c.source, c.target] at hF
  rw [eq_mul_inv_iff_mul_eq.1 hF.symm |>.symm]

/-- The image of a compact locally path connected space joined to a locally path connected
compact set is locally path connected. -/
theorem locallyPathConnected_union_range [T2Space X] {S : Set X} (hSc : IsCompact S)
    (hS : LocallyPathConnectedSpace ↥S) {D : Type*} [TopologicalSpace D] [CompactSpace D]
    [LocallyPathConnectedSpace D] (φ : C(D, X)) :
    LocallyPathConnectedSpace ↥(S ∪ range φ) := by
  have := isCompact_iff_compactSpace.1 hSc
  let f : ↥S ⊕ D → ↥(S ∪ range φ) :=
    Sum.elim (fun x => ⟨x, Or.inl x.2⟩) fun u => ⟨φ u, Or.inr ⟨u, rfl⟩⟩
  have hf : Continuous f := Continuous.sumElim (continuous_subtype_val.subtype_mk _)
    (φ.continuous.subtype_mk _)
  have hsurj : Surjective f := by
    rintro ⟨x, hx | ⟨u, rfl⟩⟩
    exacts [⟨Sum.inl ⟨x, hx⟩, rfl⟩, ⟨Sum.inr u, rfl⟩]
  exact (Topology.IsQuotientMap.of_surjective_continuous hsurj hf).locallyPathConnectedSpace

/-- The interval is locally path connected and path connected. -/
theorem interval_pathConnected : LocallyPathConnectedSpace I ∧ PathConnectedSpace I :=
  ⟨(convex_Icc (0 : ℝ) 1).locallyPathConnectedSpace, isPathConnected_iff_pathConnectedSpace.1
    ((convex_Icc (0 : ℝ) 1).isPathConnected ⟨0, by simp⟩)⟩

/-- The cylinder is locally path connected and path connected. -/
theorem cylinder_pathConnected :
    LocallyPathConnectedSpace (Circle × I) ∧ PathConnectedSpace (Circle × I) := by
  obtain ⟨_, _⟩ := interval_pathConnected
  let f : I × I → Circle × I := fun p => (Circle.exp (2 * Real.pi * (p.1 : ℝ)), p.2)
  have hf : Continuous f := by fun_prop
  have hs : Surjective f := by
    rintro ⟨z, t⟩
    obtain ⟨a, ha⟩ := Circle.exp_surjective z
    refine ⟨(⟨Int.fract (a / (2 * Real.pi)), Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, t),
      Prod.ext ?_ rfl⟩
    refine Eq.trans ?_ ha
    refine Circle.exp_eq_exp.2 ⟨-⌊a / (2 * Real.pi)⌋, ?_⟩
    have := Real.two_pi_pos.ne'
    change 2 * Real.pi * Int.fract (a / (2 * Real.pi)) = _
    rw [← Int.self_sub_floor]
    push_cast
    field_simp
    ring
  exact ⟨(Topology.IsQuotientMap.of_surjective_continuous hs hf).locallyPathConnectedSpace,
    hs.pathConnectedSpace hf⟩

/-- A point is a piece. -/
theorem IsPotentialPiece.singleton (τ : PathTransport X G) (x : X) :
    IsPotentialPiece τ ({x} : Set X) := by
  refine ⟨isCompact_singleton, isPathConnected_singleton x, ?_, fun _ => 1, fun a b γ hγ => ?_⟩
  · exact locallyPathConnectedSpace_iff_isOpen_pathComponentIn.2 fun y U _ => isOpen_discrete _
  · obtain rfl : a = x := by simpa using hγ 0
    obtain rfl : b = a := by simpa using hγ 1
    rw [inv_one, one_mul, τ.toFun_congr γ (Path.refl b) fun t => by simpa using hγ t,
      PathTransport.map_refl]

variable [T2Space X]
  (hX : ∀ x : X, ∃ V ∈ 𝓝 x, ∀ (a : X) (l : Path a a), (∀ t, l t ∈ V) → l.Homotopic (Path.refl a))
include hX

/-- **Attaching.** A piece with the image of a compact space on whose loops the transport is
trivial is a piece when any two points sent into the piece are joined by a path on which the
transport is the quotient of a potential of the piece, and any other two points with one image
by a path on which it is trivial. -/
theorem IsPotentialPiece.attach {S : Set X} (hS : IsPotentialPiece τ S) {u₀ : X → G}
    (hu₀ : τ.IsPotentialOn S u₀) {D : Type*} [TopologicalSpace D]
    [CompactSpace D] [LocallyPathConnectedSpace D] [PathConnectedSpace D] (φ : C(D, X))
    (hloop : ∀ (a : D) (l : Path a a), τ.toFun (l.map φ.continuous) = 1)
    (hne : ∃ a, φ a ∈ S)
    (hjoin : ∀ a b, φ a ∈ S → φ b ∈ S →
      ∃ l : Path a b, τ.toFun (l.map φ.continuous) = (u₀ (φ a))⁻¹ * u₀ (φ b))
    (hfib : ∀ a b, φ a = φ b → φ a ∉ S → ∃ l : Path a b, τ.toFun (l.map φ.continuous) = 1) :
    IsPotentialPiece τ (S ∪ Set.range φ) := by
  classical
  obtain ⟨d₀, hd₀⟩ := hne
  refine ⟨hS.isCompact.union (isCompact_range φ.continuous),
    hS.isPathConnected.union (isPathConnected_range φ.continuous) ⟨φ d₀, hd₀, d₀, rfl⟩,
    locallyPathConnected_union_range hS.isCompact hS.locallyPathConnected φ, ?_⟩
  have himg : ∀ {a b : D} (l l' : Path a b),
      τ.toFun (l.map φ.continuous) = τ.toFun (l'.map φ.continuous) := fun {a b} l l' => by
    have h := hloop a (l.trans l'.symm)
    rwa [Path.map_trans, τ.map_trans, ← Path.map_symm, PathTransport.toFun_symm,
      mul_inv_eq_one] at h
  let ψ : D → G := fun a =>
    u₀ (φ d₀) * τ.toFun ((PathConnectedSpace.somePath d₀ a).map φ.continuous)
  have hψ : ∀ {a b : D} (l : Path a b), τ.toFun (l.map φ.continuous) = (ψ a)⁻¹ * ψ b := by
    intro a b l
    simp only [ψ]
    rw [← himg ((PathConnectedSpace.somePath d₀ a).trans l) (PathConnectedSpace.somePath d₀ b),
      Path.map_trans, τ.map_trans]
    group
  have hψS : ∀ a, φ a ∈ S → ψ a = u₀ (φ a) := fun a ha => by
    obtain ⟨l, hl⟩ := hjoin d₀ a hd₀ ha
    simp only [ψ]
    rw [himg _ l, hl, mul_inv_cancel_left]
  have hψfib : ∀ a b, φ a = φ b → ψ a = ψ b := fun a b h => by
    by_cases ha : φ a ∈ S
    · rw [hψS a ha, hψS b (h ▸ ha), h]
    · obtain ⟨l, hl⟩ := hfib a b h ha
      rw [hψ l, inv_mul_eq_one] at hl
      exact hl
  let u : X → G := fun x => if x ∈ S then u₀ x else if h : ∃ a, φ a = x then ψ h.choose else 1
  have huS : ∀ x ∈ S, u x = u₀ x := fun x hx => if_pos hx
  have huφ : ∀ a, u (φ a) = ψ a := fun a => by
    by_cases ha : φ a ∈ S
    · rw [huS _ ha, hψS a ha]
    · have h : ∃ b, φ b = φ a := ⟨a, rfl⟩
      simp only [u, if_neg ha, dif_pos h]
      exact hψfib _ _ h.choose_spec
  have := isCompact_iff_compactSpace.1 hS.isCompact
  have := hS.locallyPathConnected
  refine ⟨u, (isPotentialOn_of_param hX (ι := Unit) (D := fun _ => ↥S ⊕ D)
    (fun _ => ⟨Sum.elim Subtype.val φ, continuous_subtype_val.sumElim φ.continuous⟩) ?_).mono ?_⟩
  · rintro - a b p
    rcases a with y | a
    · have hp : ∀ t, p t ∈ Set.range (Sum.inl : ↥S → ↥S ⊕ D) := fun t =>
        (isPreconnected_range p.continuous).subset_isClopen isClopen_range_inl
          ⟨_, ⟨0, p.source⟩, ⟨y, rfl⟩⟩ ⟨t, rfl⟩
      rcases b with z | b
      · refine (hu₀ _ fun t => ?_).trans ?_
        · obtain ⟨w, hw⟩ := hp t
          change Sum.elim Subtype.val φ (p t) ∈ S
          rw [← hw]
          exact w.2
        · simp [huS _ y.2, huS _ z.2]
      · obtain ⟨w, hw⟩ := hp 1
        simp [p.target] at hw
    · have hp : ∀ t, p t ∈ Set.range (Sum.inr : D → ↥S ⊕ D) := fun t =>
        (isPreconnected_range p.continuous).subset_isClopen isClopen_range_inr
          ⟨_, ⟨0, p.source⟩, ⟨a, rfl⟩⟩ ⟨t, rfl⟩
      rcases b with z | b
      · obtain ⟨w, hw⟩ := hp 1
        simp [p.target] at hw
      · choose l hl using hp
        let p' : Path a b :=
          { toFun := l
            continuous_toFun := Topology.IsEmbedding.inr.continuous_iff.2
              (by rw [show Sum.inr ∘ l = ⇑p from funext hl]; exact p.continuous)
            source' := Sum.inr_injective ((hl 0).trans p.source)
            target' := Sum.inr_injective ((hl 1).trans p.target) }
        refine (τ.toFun_congr _ (p'.map φ.continuous) fun t => ?_).trans ((hψ p').trans ?_)
        · change Sum.elim Subtype.val φ (p t) = φ (l t)
          rw [← hl]
          rfl
        · simp [huφ]
  · rintro y (hy | ⟨a, rfl⟩)
    exacts [mem_iUnion.2 ⟨(), Sum.inl ⟨y, hy⟩, rfl⟩, mem_iUnion.2 ⟨(), Sum.inr a, rfl⟩]

/-- The image of a compact space on whose loops the transport is trivial is a piece when any two
points with one image are joined by a path on which it is trivial. -/
theorem IsPotentialPiece.range {D : Type*} [TopologicalSpace D]
    [CompactSpace D] [LocallyPathConnectedSpace D] [PathConnectedSpace D] (φ : C(D, X))
    (hloop : ∀ (a : D) (l : Path a a), τ.toFun (l.map φ.continuous) = 1)
    (hfib : ∀ a b, φ a = φ b → ∃ l : Path a b, τ.toFun (l.map φ.continuous) = 1) :
    IsPotentialPiece τ (Set.range φ) := by
  obtain ⟨d₀⟩ := (inferInstance : Nonempty D)
  obtain ⟨u₀, hu₀⟩ := (IsPotentialPiece.singleton τ (φ d₀)).exists_potential
  have h := (IsPotentialPiece.singleton τ (φ d₀)).attach hX hu₀ φ hloop ⟨d₀, rfl⟩
    (fun a b ha hb => ?_) fun a b h _ => hfib a b h
  · rwa [union_eq_right.2 (singleton_subset_iff.2 (mem_range_self d₀))] at h
  · have e : φ a = φ b := (show φ a = φ d₀ from ha).trans (show φ b = φ d₀ from hb).symm
    obtain ⟨l, hl⟩ := hfib a b e
    exact ⟨l, by rw [hl, e, inv_mul_cancel]⟩

/-- Attaching along a path connected preimage a space which in `X` deforms into the piece and
whose other fibres are points. -/
theorem IsPotentialPiece.attach_retract {S : Set X} (hS : IsPotentialPiece τ S) {D : Type*}
    [TopologicalSpace D] [CompactSpace D] [LocallyPathConnectedSpace D] [PathConnectedSpace D]
    (φ : C(D, X)) {ψ : C(D, X)} (H : φ.Homotopy ψ) (hψ : ∀ a, ψ a ∈ S)
    (hpre : IsPathConnected (φ ⁻¹' S)) (hfib : ∀ a b, φ a = φ b → φ a ∉ S → a = b) :
    IsPotentialPiece τ (S ∪ Set.range φ) := by
  obtain ⟨u₀, hu₀⟩ := hS.exists_potential
  refine hS.attach hX hu₀ φ (fun a l => ?_) hpre.nonempty (fun a b ha hb => ?_) fun a b h ha => ?_
  · have h1 := τ.map_homotopic (Path.Homotopic.map_trans_evalAt H l)
    rw [τ.map_trans, τ.map_trans, hS.toFun_eq_one (l.map ψ.continuous) fun t => hψ _, mul_one,
      mul_eq_right] at h1
    exact h1
  · exact ⟨(hpre.joinedIn a ha b hb).somePath, hu₀ _ (hpre.joinedIn a ha b hb).somePath_mem⟩
  · obtain rfl := hfib a b h ha
    exact ⟨Path.refl a, (τ.toFun_congr _ (Path.refl (φ a)) fun _ => rfl).trans (PathTransport.map_refl τ _)⟩

/-- **Two pieces** meeting in a path connected set make a piece. -/
theorem IsPotentialPiece.union {A B : Set X} (hA : IsPotentialPiece τ A)
    (hB : IsPotentialPiece τ B) (hAB : IsPathConnected (A ∩ B)) :
    IsPotentialPiece τ (A ∪ B) := by
  have := isCompact_iff_compactSpace.1 hB.isCompact
  have := hB.locallyPathConnected
  have := isPathConnected_iff_pathConnectedSpace.1 hB.isPathConnected
  obtain ⟨u₀, hu₀⟩ := hA.exists_potential
  have h := hA.attach hX hu₀ (⟨Subtype.val, continuous_subtype_val⟩ : C(↥B, X))
    (fun a l => hB.toFun_eq_one _ fun t => (l t).2)
    ⟨⟨_, hAB.nonempty.some_mem.2⟩, hAB.nonempty.some_mem.1⟩
    (fun a b ha hb => ?_) fun a b h _ => ?_
  · simpa using h
  · obtain ⟨ρ, hρ⟩ : ∃ ρ : Path (a : X) b, ∀ t, ρ t ∈ A ∩ B :=
      ⟨(hAB.joinedIn _ ⟨ha, a.2⟩ _ ⟨hb, b.2⟩).somePath,
        (hAB.joinedIn _ ⟨ha, a.2⟩ _ ⟨hb, b.2⟩).somePath_mem⟩
    exact ⟨ρ.subtypeMk fun t => (hρ t).2, hu₀ _ fun t => (hρ t).1⟩
  · obtain rfl := Subtype.ext h
    exact ⟨Path.refl a, (τ.toFun_congr _ (Path.refl (a : X)) fun _ => rfl).trans (PathTransport.map_refl τ _)⟩

/-- The image of a compact space whose loops die is a piece with null loops when any two points
with one image are joined by a path whose image is a null loop. -/
theorem LoopNullPiece.range {D : Type*} [TopologicalSpace D]
    [CompactSpace D] [LocallyPathConnectedSpace D] [PathConnectedSpace D] (φ : C(D, X))
    (hloop : ∀ (a : D) (l : Path a a), (l.map φ.continuous).Homotopic (Path.refl _))
    (hfib : ∀ a b (h : φ a = φ b),
      ∃ l : Path a b, ((l.map φ.continuous).cast rfl h).Homotopic (Path.refl _)) :
    LoopNullPiece (Set.range φ) :=
  LoopNullPiece.of_forall fun G _ τ => IsPotentialPiece.range hX φ
    (fun a l => (τ.map_homotopic (hloop a l)).trans (PathTransport.map_refl τ _))
    fun a b h => by
      obtain ⟨l, hl⟩ := hfib a b h
      exact ⟨l, ((τ.toFun_congr (l.map φ.continuous) ((l.map φ.continuous).cast rfl h)
        fun _ => rfl).trans (τ.map_homotopic hl)).trans (PathTransport.map_refl τ _)⟩

/-- **Two pieces with null loops** meeting in a path connected set make one. -/
theorem LoopNullPiece.union {A B : Set X} (hA : LoopNullPiece A) (hB : LoopNullPiece B)
    (hAB : IsPathConnected (A ∩ B)) : LoopNullPiece (A ∪ B) :=
  LoopNullPiece.of_forall fun _ _ τ =>
    (hA.isPotentialPiece τ).union hX (hB.isPotentialPiece τ) hAB

end DiscEmbedding

end
