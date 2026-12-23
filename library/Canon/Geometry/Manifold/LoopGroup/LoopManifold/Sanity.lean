/-
Tests for loop group spaces of several models.
-/
import Canon.Geometry.Manifold.LoopGroup.LoopManifold
import Canon.Geometry.Manifold.LoopGroup.Correspondence.Sanity
import Canon.Geometry.Manifold.LoopGroup.HolonomyParts.Sanity
import Canon.Lemmas.StatementNotions.LoopGroup.LoopManifold

/-!
# Tests for loop group spaces of several models

* Isomorphism is an equivalence relation; on spaces with one piece it is that of Hamiltonian loop
  group spaces; it may move a piece to another place or cut it into open invariant pieces.
* For a space with one piece and a holonomy manifold of one dimension the notion is that for
  Hamiltonian loop group spaces; the parts of any space, with their induced two-forms, are its
  holonomy manifold.
* A space with proper moment map has a holonomy manifold, unique up to isomorphism, and every
  finite family of compact quasi-Hamiltonian spaces is one.
* The orbits of the loops correspond to those of the group, the values are the holonomies. The
  based loops act freely, and the space is the fibre product of its holonomy manifold with the
  connections.
* Examples are the points of the circle, the conjugacy classes, and over the group of order four the
  turned plane, and a point and a plane as one space whose two models are not isomorphic. A point
  with another moment value, the plane with the opposite two-form and the plane left fixed are no
  holonomy manifolds.
-/

namespace LieGroup.LoopManifoldSanity

open Set Function Filter
open TopologicalSpace (Opens)
open scoped Manifold ContDiff Topology

noncomputable section

variable {s : ℝ} [hs : Fact (1 / 2 < s)]

section General

variable {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G] [CompactSpace G]
  [T2Space G] {m : OrthogonalStructure 𝓘(ℝ, E) G}

/-- The empty piece beside a space. -/
def emptyPart (N : HamiltonianLoopSpace.{0} m s) : HamiltonianLoopSpace.{0} m s :=
  N.restrict ⊥ fun _ _ h => h.elim

theorem isEmpty_emptyPart (N : HamiltonianLoopSpace.{0} m s) : IsEmpty (emptyPart N).carrier :=
  ⟨fun x => x.2⟩

/-- A space as a loop manifold with one piece, in place `0`. -/
def single (N : HamiltonianLoopSpace.{0} m s) : HamiltonianLoopManifold.{0} m s :=
  ⟨fun | 0 => N | _ + 1 => emptyPart N⟩

/-- A space as a loop manifold with one piece, in place `1`. -/
def singleAtOne (N : HamiltonianLoopSpace.{0} m s) : HamiltonianLoopManifold.{0} m s :=
  ⟨fun | 1 => N | 0 => emptyPart N | _ + 2 => emptyPart N⟩

/-- A local representative in any place gives one in the place of the value. -/
theorem exists_pullsBack_at {N N' : HamiltonianLoopManifold.{0} m s} {e : N.carrier → N'.carrier}
    {i : ℕ} {x : (N.part i).carrier} (j : ℕ) (f : (N.part i).carrier → (N'.part j).carrier)
    (hf : ∀ᶠ z in 𝓝 x, e ⟨i, z⟩ = ⟨j, f z⟩)
    (hs : ContMDiffAt 𝓘(ℝ, (N.part i).Model) 𝓘(ℝ, (N'.part j).Model) ∞ f x)
    (hω : Manifold.pullback 𝓘(ℝ, (N.part i).Model) 𝓘(ℝ, (N'.part j).Model) f (N'.part j).form x =
      (N.part i).form x) :
    ∃ g : (N.part i).carrier → (N'.part (e ⟨i, x⟩).1).carrier,
      (∀ᶠ z in 𝓝 x, e ⟨i, z⟩ = ⟨_, g z⟩) ∧
        ContMDiffAt 𝓘(ℝ, (N.part i).Model) 𝓘(ℝ, (N'.part (e ⟨i, x⟩).1).Model) ∞ g x ∧
          Manifold.pullback 𝓘(ℝ, (N.part i).Model) 𝓘(ℝ, (N'.part (e ⟨i, x⟩).1).Model) g
            (N'.part (e ⟨i, x⟩).1).form x = (N.part i).form x := by
  obtain rfl : j = (e ⟨i, x⟩).1 := (congrArg Sigma.fst hf.self_of_nhds).symm
  exact ⟨f, hf, hs, hω⟩

/-- Isomorphism is reflexive. -/
theorem isIsomorphic_refl (N : HamiltonianLoopManifold.{0} m s) : N.IsIsomorphic N := by
  have h : N.PullsBackForm N id := fun i x =>
    ⟨id, Eventually.of_forall fun _ => rfl, contMDiffAt_id,
      congrFun (Manifold.pullback_id (N.part i).form) x⟩
  exact ⟨Homeomorph.refl _, fun _ _ => rfl, fun _ => rfl, h, h⟩

/-- Isomorphism is symmetric. -/
theorem isIsomorphic_symm {N N' : HamiltonianLoopManifold.{0} m s} (h : N.IsIsomorphic N') :
    N'.IsIsomorphic N := by
  obtain ⟨e, hs, hm, h₁, h₂⟩ := h
  refine ⟨e.symm, fun γ y => e.injective ?_, fun y => ?_, h₂, h₁⟩
  · rw [e.apply_symm_apply, hs, e.apply_symm_apply]
  · rw [← hm, e.apply_symm_apply]

/-- Maps that pull back the forms compose. -/
theorem pullsBackForm_comp {N N' N'' : HamiltonianLoopManifold.{0} m s}
    {e : N.carrier → N'.carrier} {e' : N'.carrier → N''.carrier}
    (h : N.PullsBackForm N' e) (h' : N'.PullsBackForm N'' e') :
    N.PullsBackForm N'' (e' ∘ e) := fun i x => by
  obtain ⟨f, hf, hfs, hfω⟩ := h i x
  obtain ⟨g, hg, hgs, hgω⟩ := h' _ (f x)
  refine exists_pullsBack_at _ (g ∘ f) ?_ (hgs.comp x hfs) ?_
  · filter_upwards [hf, hfs.continuousAt.eventually hg] with z hz hz'
    exact (congrArg e' hz).trans hz'
  · ext v
    rw [Manifold.pullback_apply, mfderiv_comp x (hgs.mdifferentiableAt (by simp))
      (hfs.mdifferentiableAt (by simp)), ← hfω, Manifold.pullback_apply, ← hgω]
    rfl

/-- Isomorphism is transitive. -/
theorem isIsomorphic_trans {N N' N'' : HamiltonianLoopManifold.{0} m s}
    (h : N.IsIsomorphic N') (h' : N'.IsIsomorphic N'') : N.IsIsomorphic N'' := by
  obtain ⟨e, hs, hm, h₁, h₂⟩ := h
  obtain ⟨e', hs', hm', h₁', h₂'⟩ := h'
  exact ⟨e.trans e', fun γ x => (congrArg e' (hs γ x)).trans (hs' γ _),
    fun x => (hm' (e x)).trans (hm x), pullsBackForm_comp (e := ⇑e) (e' := ⇑e') h₁ h₁',
    pullsBackForm_comp (e := ⇑e'.symm) (e' := ⇑e.symm) h₂' h₂⟩

/-- A holonomy manifold of a space is one of every isomorphic space. -/
theorem isHolonomyManifold_congr {N N' : HamiltonianLoopManifold.{0} m s}
    {M : (d : ℕ) → QuasiHamiltonianSpace.{0} m d} (h : N.IsIsomorphic N')
    (hM : N.IsHolonomyManifold M) : N'.IsHolonomyManifold M :=
  StatementNotions.LoopGroup.isHolonomyManifold_congr h hM

/-- The values of the moment map of a holonomy manifold are the holonomies of those of the space,
and all of them. -/
theorem exists_momentMap_eq {N : HamiltonianLoopManifold.{0} m s}
    {M : (d : ℕ) → QuasiHamiltonianSpace.{0} m d} (hM : N.IsHolonomyManifold M) :
    (∀ x, ∃ (d : ℕ) (p : (M d).carrier), (M d).momentMap p = loopHolonomy (N.momentMap x) 1) ∧
      ∀ (d : ℕ) (p : (M d).carrier), ∃ x,
        (M d).momentMap p = loopHolonomy (N.momentMap x) 1 := by
  obtain ⟨e, -, hm, -⟩ := hM
  refine ⟨fun x => ⟨_, _, hm x⟩, fun d p => ?_⟩
  obtain ⟨x, hx⟩ := Quotient.mk_surjective (e.symm ⟨d, p⟩)
  refine ⟨x, ?_⟩
  rw [← hm, hx, e.apply_symm_apply]

/-- The loops act on the space piece by piece, and the moment map is equivariant for the gauge
action. -/
theorem momentMap_smul (N : HamiltonianLoopManifold.{0} m s) (γ : SobolevLoop E G s)
    (x : N.carrier) : (γ • x).1 = x.1 ∧ N.momentMap (γ • x) = γ.gaugeAction (N.momentMap x) :=
  ⟨rfl, (N.part x.1).isHamiltonian.momentMap_smul γ x.2⟩

/-- On each piece the moment map satisfies the laws of a Hamiltonian loop group space with the
two-form of the piece, the moment map equation among them. -/
theorem isHamiltonianLoopSpace_piece (N : HamiltonianLoopManifold.{0} m s) (i : ℕ) :
    IsHamiltonianLoopSpace 𝓘(ℝ, (N.part i).Model) m (N.part i).form
      fun x => N.momentMap (⟨i, x⟩ : N.carrier) :=
  (N.part i).isHamiltonian

/-- The based loops act freely on the space. -/
theorem eq_one_of_smul_eq (N : HamiltonianLoopManifold.{0} m s) {γ : SobolevLoop E G s}
    (hγ : γ ∈ SobolevLoop.basedSubgroup E G s) {x : N.carrier} (h : γ • x = x) : γ = 1 :=
  eq_one_of_gaugeAction_eq hγ ((momentMap_smul N γ x).2.symm.trans (congrArg N.momentMap h))

/-- The moment map of the sum is proper exactly when those of the pieces are and finitely many
pieces are nonempty. -/
theorem isProperMap_momentMap_iff [ConnectedSpace G] (N : HamiltonianLoopManifold.{0} m s) :
    IsProperMap N.momentMap ↔
      (∀ i, IsProperMap (N.part i).momentMap) ∧ {i | Nonempty (N.part i).carrier}.Finite :=
  StatementNotions.LoopGroup.isProperMap_sigma_momentMap_iff N.part

/-- Every piece is open and closed in the space. -/
theorem isClopen_piece (N : HamiltonianLoopManifold.{0} m s) (i : ℕ) :
    IsClopen {x : N.carrier | x.1 = i} := by
  refine ⟨isClosed_sigma_iff.2 fun j => ?_, isOpen_sigma_iff.2 fun j => ?_⟩
  · by_cases h : j = i <;> simp [h]
  · by_cases h : j = i <;> simp [h]

/-- Every piece contributes to the space: each value of the moment map of a piece is one of the
space. -/
theorem exists_momentMap_piece (N : HamiltonianLoopManifold.{0} m s) (i : ℕ)
    (x : (N.part i).carrier) : ∃ z : N.carrier, N.momentMap z = (N.part i).momentMap x :=
  ⟨⟨i, x⟩, rfl⟩

/-- A piece may move to another place. -/
theorem isIsomorphic_singleAtOne (N : HamiltonianLoopSpace.{0} m s) :
    (single N).IsIsomorphic (singleAtOne N) := by
  have := isEmpty_emptyPart N
  let t : (single N).carrier → (singleAtOne N).carrier
    | ⟨0, x⟩ => ⟨1, x⟩
    | ⟨_ + 1, x⟩ => this.elim x
  let b : (singleAtOne N).carrier → (single N).carrier
    | ⟨1, x⟩ => ⟨0, x⟩
    | ⟨0, x⟩ => this.elim x
    | ⟨_ + 2, x⟩ => this.elim x
  let e : (single N).carrier ≃ₜ (singleAtOne N).carrier :=
    { toFun := t
      invFun := b
      left_inv := by rintro ⟨_ | n, x⟩ <;> first | rfl | exact this.elim x
      right_inv := by rintro ⟨_ | _ | n, x⟩ <;> first | rfl | exact this.elim x
      continuous_toFun := continuous_sigma fun i => by
        rcases i with _ | n
        · exact continuous_sigmaMk (σ := fun i => ((singleAtOne N).part i).carrier) (i := 1)
        · exact continuous_of_const fun x _ => this.elim x
      continuous_invFun := continuous_sigma fun i => by
        rcases i with _ | _ | n
        · exact continuous_of_const fun x _ => this.elim x
        · exact continuous_sigmaMk (σ := fun i => ((single N).part i).carrier) (i := 0)
        · exact continuous_of_const fun x _ => this.elim x }
  refine ⟨e, ?_, ?_, ?_, ?_⟩
  · rintro γ ⟨_ | n, x⟩ <;> first | rfl | exact this.elim x
  · rintro ⟨_ | n, x⟩ <;> first | rfl | exact this.elim x
  · rintro (_ | n) x
    · exact exists_pullsBack_at 1 id (Eventually.of_forall fun _ => rfl) contMDiffAt_id
        (congrFun (Manifold.pullback_id N.form) x)
    · exact this.elim x
  · rintro (_ | _ | n) x
    · exact this.elim x
    · exact exists_pullsBack_at 0 id (Eventually.of_forall fun _ => rfl) contMDiffAt_id
        (congrFun (Manifold.pullback_id N.form) x)
    · exact this.elim x

/-- A space cut into open invariant pieces is isomorphic to the space in one piece. -/
theorem isIsomorphic_pieces (N : HamiltonianLoopSpace.{0} m s) (V : ℕ → Opens N.carrier)
    (hV : ∀ (d : ℕ) (γ : SobolevLoop E G s), ∀ x ∈ V d, γ • x ∈ V d)
    (hd : Pairwise (Function.onFun Disjoint V)) (hc : (⨆ d, V d) = ⊤) :
    HamiltonianLoopManifold.IsIsomorphic ⟨fun d => N.restrict (V d) (hV d)⟩ (single N) := by
  have hN := isEmpty_emptyPart N
  let K : HamiltonianLoopManifold.{0} m s := ⟨fun d => N.restrict (V d) (hV d)⟩
  let b : K.carrier → (single N).carrier := fun x => ⟨0, x.2.1⟩
  have inj₀ : Injective fun x : N.carrier => (⟨0, x⟩ : (single N).carrier) :=
    sigma_mk_injective (β := fun i => ((single N).part i).carrier) (i := 0)
  have hb : Bijective b := by
    refine ⟨?_, ?_⟩
    · rintro ⟨d, x, hx⟩ ⟨d', y, hy⟩ h
      obtain rfl : x = y := inj₀ h
      obtain rfl : d = d' := hd.eq fun h => h.le_bot ⟨hx, hy⟩
      rfl
    · rintro ⟨_ | n, x⟩
      · obtain ⟨d, hx⟩ := Opens.mem_iSup.1 (hc ▸ Opens.mem_top x : x ∈ ⨆ d, V d)
        exact ⟨⟨d, x, hx⟩, rfl⟩
      · exact hN.elim x
  have hbc : Continuous b := continuous_sigma fun d =>
    (continuous_sigmaMk (σ := fun i => ((single N).part i).carrier) (i := 0)).comp
      continuous_subtype_val
  have hbo : IsOpenMap b := isOpenMap_sigma.2 fun d =>
    (isOpenMap_sigmaMk (σ := fun i => ((single N).part i).carrier) (i := 0)).comp
      (V d).2.isOpenMap_subtype_val
  let e : K.carrier ≃ₜ (single N).carrier :=
    (Equiv.ofBijective b hb).toHomeomorphOfContinuousOpen hbc hbo
  refine ⟨e, fun _ _ => rfl, fun _ => rfl, fun d x => ?_, ?_⟩
  · have h : ContMDiffAt 𝓘(ℝ, N.Model) 𝓘(ℝ, N.Model) ∞ (Subtype.val : V d → N.carrier) x :=
      contMDiff_subtype_val x
    exact exists_pullsBack_at (N := K) 0 (fun z => z.1) (Eventually.of_forall fun _ => rfl) h rfl
  · rintro (_ | n) x
    · obtain ⟨d, hx⟩ := Opens.mem_iSup.1 (hc ▸ Opens.mem_top x : x ∈ ⨆ d, V d)
      let f : V d → (⊤ : Opens (V d)) := fun z => ⟨z, trivial⟩
      have hf : ContMDiff 𝓘(ℝ, N.Model) 𝓘(ℝ, N.Model) ∞ f := fun z =>
        (ContMDiffAt.subtypeVal_comp_iff _ _ _).1 contMDiffAt_id
      refine StatementNotions.LoopGroup.exists_pullsBack_of_opens (N := single N) (N' := K)
        (e := e.symm) (i := 0) (j := d) (V d) ⊤ f hf (fun z => e.symm_apply_eq.2 rfl) ?_ ⟨x, hx⟩
      exact (Manifold.pullback_comp_form
        ((contMDiff_subtype_val (n := ∞)).mdifferentiable (by simp))
        (hf.mdifferentiable (by simp)) (N.restrict (V d) (hV d)).form).symm.trans
          (Manifold.pullback_id _)
    · exact hN.elim x

/-- For spaces with one piece isomorphism is that of Hamiltonian loop group spaces. -/
theorem isIsomorphic_single_iff (N N' : HamiltonianLoopSpace.{0} m s) :
    (single N).IsIsomorphic (single N') ↔ N.IsIsomorphic N' := by
  have hN := isEmpty_emptyPart N
  have hN' := isEmpty_emptyPart N'
  constructor
  · rintro ⟨e, hs, hm, h₁, h₂⟩
    have key : ∀ (K : HamiltonianLoopSpace.{0} m s) (z : (single K).carrier),
        ∃ y : K.carrier, z = ⟨0, y⟩ := by
      rintro K ⟨_ | n, y⟩
      · exact ⟨y, rfl⟩
      · exact (isEmpty_emptyPart K).elim y
    choose f hf using fun x : N.carrier => key N' (e ⟨0, x⟩)
    choose g hg using fun y : N'.carrier => key N (e.symm ⟨0, y⟩)
    have inj : ∀ (K : HamiltonianLoopSpace.{0} m s),
        Injective fun y : K.carrier => (⟨0, y⟩ : (single K).carrier) :=
      fun K => sigma_mk_injective (β := fun i => ((single K).part i).carrier) (i := 0)
    have hloc : ∀ (K K' : HamiltonianLoopSpace.{0} m s)
        (u : (single K).carrier → (single K').carrier) (v : K.carrier → K'.carrier)
        (_ : ∀ x, u ⟨0, x⟩ = ⟨0, v x⟩)
        (_ : (single K).PullsBackForm (single K') u) (x : K.carrier),
        ContMDiffAt 𝓘(ℝ, K.Model) 𝓘(ℝ, K'.Model) ∞ v x ∧
          Manifold.pullback 𝓘(ℝ, K.Model) 𝓘(ℝ, K'.Model) v K'.form x = K.form x := by
      intro K K' u v huv hu x
      obtain ⟨j, w, hj, hw, hws, hwω⟩ : ∃ (j : ℕ) (w : K.carrier → ((single K').part j).carrier),
          j = 0 ∧ (∀ᶠ z in 𝓝 x, u ⟨0, z⟩ = ⟨j, w z⟩) ∧
          ContMDiffAt 𝓘(ℝ, K.Model) 𝓘(ℝ, ((single K').part j).Model) ∞ w x ∧
          Manifold.pullback 𝓘(ℝ, K.Model) 𝓘(ℝ, ((single K').part j).Model) w
            ((single K').part j).form x = K.form x := by
        obtain ⟨w, hw⟩ := hu 0 x
        exact ⟨_, w, congrArg Sigma.fst (huv x), hw⟩
      subst hj
      have hev : v =ᶠ[𝓝 x] w := hw.mono fun z hz => inj K' ((huv z).symm.trans hz)
      refine ⟨hws.congr_of_eventuallyEq hev, ?_⟩
      rw [← hwω]
      ext a
      rw [Manifold.pullback_apply, Manifold.pullback_apply, hev.mfderiv_eq, hev.eq_of_nhds]
      rfl
    let d : N.carrier ≃ₘ⟮𝓘(ℝ, N.Model), 𝓘(ℝ, N'.Model)⟯ N'.carrier :=
      { toFun := f
        invFun := g
        left_inv := fun x => inj N ((hg (f x)).symm.trans (by rw [← hf, e.symm_apply_apply]))
        right_inv := fun y => inj N' ((hf (g y)).symm.trans (by rw [← hg, e.apply_symm_apply]))
        contMDiff_toFun := fun x => (hloc N N' e f hf h₁ x).1
        contMDiff_invFun := fun y => (hloc N' N e.symm g hg h₂ y).1 }
    refine ⟨d, fun γ x => inj N' ?_, funext fun x => (hloc N N' e f hf h₁ x).2, fun x => ?_⟩
    · show (⟨0, f (γ • x)⟩ : (single N').carrier) = γ • ⟨0, f x⟩
      rw [← hf, ← hf]
      exact hs γ ⟨0, x⟩
    · exact (congrArg (single N').momentMap (hf x)).symm.trans (hm ⟨0, x⟩)
  · rintro ⟨d, hs, hω, hm⟩
    let t : (single N).carrier → (single N').carrier
      | ⟨0, x⟩ => ⟨0, d x⟩
      | ⟨_ + 1, x⟩ => hN.elim x
    let b : (single N').carrier → (single N).carrier
      | ⟨0, x⟩ => ⟨0, d.symm x⟩
      | ⟨_ + 1, x⟩ => hN'.elim x
    let e : (single N).carrier ≃ₜ (single N').carrier :=
      { toFun := t
        invFun := b
        left_inv := by
          rintro ⟨_ | n, x⟩
          · exact congrArg (Sigma.mk 0) (d.symm_apply_apply x)
          · exact hN.elim x
        right_inv := by
          rintro ⟨_ | n, x⟩
          · exact congrArg (Sigma.mk 0) (d.apply_symm_apply x)
          · exact hN'.elim x
        continuous_toFun := continuous_sigma fun i => by
          rcases i with _ | n
          · exact (continuous_sigmaMk (σ := fun i => ((single N').part i).carrier) (i := 0)).comp
              d.continuous
          · exact continuous_of_const fun x _ => hN.elim x
        continuous_invFun := continuous_sigma fun i => by
          rcases i with _ | n
          · exact (continuous_sigmaMk (σ := fun i => ((single N).part i).carrier) (i := 0)).comp
              d.symm.continuous
          · exact continuous_of_const fun x _ => hN'.elim x }
    refine ⟨e, ?_, ?_, ?_, ?_⟩
    · rintro γ ⟨_ | n, x⟩
      · exact congrArg (Sigma.mk 0) (hs γ x)
      · exact hN.elim x
    · rintro ⟨_ | n, x⟩
      · exact hm x
      · exact hN.elim x
    · rintro (_ | n) x
      · exact exists_pullsBack_at 0 d (Eventually.of_forall fun _ => rfl) (d.contMDiff x)
          (congrFun hω x)
      · exact hN.elim x
    · rintro (_ | n) x
      · refine exists_pullsBack_at 0 d.symm (Eventually.of_forall fun _ => rfl) (d.symm.contMDiff x)
          (congrFun ?_ x)
        show Manifold.pullback 𝓘(ℝ, N'.Model) 𝓘(ℝ, N.Model) d.symm N.form = N'.form
        rw [← hω, ← Manifold.pullback_comp_form (d.mdifferentiable (by simp))
          (d.symm.mdifferentiable (by simp)),
          show ⇑d ∘ ⇑d.symm = id from funext d.apply_symm_apply, Manifold.pullback_id]
      · exact hN'.elim x

/-- An empty space of dimension `d` is the holonomy manifold of an empty loop group space. -/
theorem isHolonomyManifoldOf_empty (N : HamiltonianLoopSpace.{0} m s) [IsEmpty N.carrier] {d : ℕ}
    (M : QuasiHamiltonianSpace.{0} m d) [IsEmpty M.carrier] :
    ∃ q : N.carrier → M.carrier, M.IsHolonomyManifoldOf N q :=
  ⟨isEmptyElim, ⟨{ isHamiltonian := N.isHamiltonian
                   surjective := fun p => isEmptyElim p
                   contMDiff := fun x => isEmptyElim x
                   surjective_mfderiv := fun x => isEmptyElim x
                   eq_iff := fun x => isEmptyElim x
                   map_smul := fun _ x => isEmptyElim x
                   momentMap_eq := fun x => isEmptyElim x }, funext fun x => isEmptyElim x⟩⟩

omit [CompactSpace G] [T2Space G] in
/-- The empty quasi-Hamiltonian space of dimension `d`. -/
theorem exists_empty_space (m : OrthogonalStructure 𝓘(ℝ, E) G) (d : ℕ) :
    ∃ X : QuasiHamiltonianSpace.{0} m d, IsEmpty X.carrier := by
  let U : Opens (EuclideanSpace ℝ (Fin d)) := ⊥
  have hU : IsEmpty U := ⟨fun x => x.2⟩
  let := trivialAction G U
  exact ⟨⟨U, 0, fun _ => 1,
    { contMDiffSMul := ⟨fun x => isEmptyElim x.2⟩
      isSmoothForm := fun x => isEmptyElim x
      contMDiff_momentMap := fun x => isEmptyElim x
      momentMap_smul := fun _ x => isEmptyElim x
      pullback_smul := fun _ => funext fun x => isEmptyElim x
      extDeriv_eq := funext fun x => isEmptyElim x
      apply_generatingVectorField := fun _ x => isEmptyElim x
      kernel_eq := fun x => isEmptyElim x }⟩, hU⟩

omit [CompactSpace G] [T2Space G] in
/-- A quasi-Hamiltonian space as a family, empty in all other dimensions. -/
theorem exists_family {d : ℕ} (X : QuasiHamiltonianSpace.{0} m d) :
    ∃ M : (k : ℕ) → QuasiHamiltonianSpace.{0} m k, M d = X ∧
      ∀ k, k ≠ d → IsEmpty (M k).carrier := by
  choose Z hZ using exists_empty_space m
  refine ⟨update Z d X, update_self .., fun k hk => ?_⟩
  rw [update_of_ne hk]
  exact hZ k

/-- For a space with one piece and a holonomy manifold of one dimension the notion is that for
Hamiltonian loop group spaces. -/
theorem isHolonomyManifold_single_iff (N : HamiltonianLoopSpace.{0} m s)
    {M : (d : ℕ) → QuasiHamiltonianSpace.{0} m d} {d : ℕ}
    (hM : ∀ k, k ≠ d → IsEmpty (M k).carrier) :
    (single N).IsHolonomyManifold M ↔
      ∃ q : N.carrier → (M d).carrier, (M d).IsHolonomyManifoldOf N q := by
  have hN := isEmpty_emptyPart N
  constructor
  · rintro ⟨e, hs, hm, hl⟩
    have key : ∀ p : Σ k, (M k).carrier, ∃ y : (M d).carrier, p = ⟨d, y⟩ := by
      rintro ⟨k, y⟩
      obtain rfl : k = d := not_not.1 fun h => (hM k h).elim y
      exact ⟨y, rfl⟩
    choose q hq using fun x : N.carrier => key (e (Quotient.mk _ ⟨0, x⟩))
    have inj : Injective fun y : (M d).carrier => (⟨d, y⟩ : Σ k, (M k).carrier) :=
      sigma_mk_injective (β := fun k => (M k).carrier) (i := d)
    have inj₀ : Injective fun x : N.carrier => (⟨0, x⟩ : (single N).carrier) :=
      sigma_mk_injective (β := fun i => ((single N).part i).carrier) (i := 0)
    have hloc : ∀ x, ContMDiffAt 𝓘(ℝ, N.Model) (𝓡 d) ∞ q x ∧
        Surjective (mfderiv 𝓘(ℝ, N.Model) (𝓡 d) q x) ∧
          Manifold.pullback 𝓘(ℝ, N.Model) (𝓡 d) q (M d).form x =
            N.form x + Manifold.pullback 𝓘(ℝ, N.Model) 𝓘(ℝ, LoopConnection E s) N.momentMap
              (loopConnectionForm m) x := fun x => by
      obtain ⟨k, f, hf, hfs, hfd, hω⟩ : ∃ (k : ℕ) (f : N.carrier → (M k).carrier),
          (∀ᶠ z in 𝓝 x, e (Quotient.mk _ ⟨0, z⟩) = ⟨k, f z⟩) ∧
            ContMDiffAt 𝓘(ℝ, N.Model) (𝓡 k) ∞ f x ∧
              Surjective (mfderiv 𝓘(ℝ, N.Model) (𝓡 k) f x) ∧
                Manifold.pullback 𝓘(ℝ, N.Model) (𝓡 k) f (M k).form x = N.form x +
                  Manifold.pullback 𝓘(ℝ, N.Model) 𝓘(ℝ, LoopConnection E s) N.momentMap
                    (loopConnectionForm m) x := hl ⟨0, x⟩
      obtain rfl : k = d := congrArg Sigma.fst (hf.self_of_nhds.symm.trans (hq x))
      have hev : q =ᶠ[𝓝 x] f := hf.mono fun z hz => inj ((hq z).symm.trans hz)
      refine ⟨hfs.congr_of_eventuallyEq hev, by rwa [hev.mfderiv_eq], Eq.trans ?_ hω⟩
      ext v
      rw [Manifold.pullback_apply, Manifold.pullback_apply, hev.mfderiv_eq, hev.eq_of_nhds]
    refine ⟨q, ⟨N.isHamiltonian, fun p => ?_, fun x => (hloc x).1, fun x => (hloc x).2.1,
      fun x y => ?_, fun γ x => inj ?_, fun x => ?_⟩, funext fun x => (hloc x).2.2⟩
    · obtain ⟨⟨_ | n, x⟩, hx⟩ := Quotient.mk_surjective (e.symm ⟨d, p⟩)
      · exact ⟨x, inj ((hq x).symm.trans (hx ▸ e.apply_symm_apply _))⟩
      · exact hN.elim x
    · show _ ↔ ∃ γ ∈ _, _
      rw [← inj.eq_iff, ← hq, ← hq, e.injective.eq_iff, StatementNotions.LoopGroup.mk_eq_mk_iff]
      exact exists_congr fun γ => and_congr_right fun _ => inj₀.eq_iff (a := γ • x)
    · exact (hq (γ • x)).symm.trans ((hs γ ⟨0, x⟩).trans (congrArg _ (hq x)))
    · have h := hm ⟨0, x⟩
      rwa [hq] at h
  · rintro ⟨q, hq⟩
    refine StatementNotions.LoopGroup.isHolonomyManifold_of_map
      (q := fun | ⟨0, x⟩ => ⟨d, q x⟩ | ⟨_ + 1, x⟩ => hN.elim x) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨k, p⟩
      obtain rfl : k = d := not_not.1 fun h => (hM k h).elim p
      obtain ⟨x, rfl⟩ := hq.1.surjective p
      exact ⟨⟨0, x⟩, rfl⟩
    · rintro ⟨_ | n, x⟩ ⟨_ | n', y⟩
      · exact (sigma_mk_injective (β := fun k => (M k).carrier) (i := d)).eq_iff.trans
          ((hq.1.eq_iff x y).trans (exists_congr fun γ => and_congr_right fun _ =>
            (sigma_mk_injective (β := fun i => ((single N).part i).carrier) (i := 0)).eq_iff
              (a := γ • x) |>.symm))
      all_goals first | exact hN.elim x | exact hN.elim y
    · rintro γ ⟨_ | n, x⟩
      · exact congrArg (Sigma.mk d) (hq.1.map_smul γ x)
      · exact hN.elim x
    · rintro ⟨_ | n, x⟩
      · exact hq.1.momentMap_eq x
      · exact hN.elim x
    · rintro (_ | n) x
      · exact ⟨d, q, Eventually.of_forall fun _ => rfl, hq.1.contMDiff x, hq.1.surjective_mfderiv x,
          congrFun hq.2 x⟩
      · exact hN.elim x

/-- The parts of a Hamiltonian loop group space, with their induced two-forms, are its holonomy
manifold. -/
theorem isHolonomyManifold_parts {N : HamiltonianLoopSpace.{0} m s} (P : HolonomyParts N)
    (τ : ∀ d, (p : P.part d) → TangentSpace (𝓡 d) p [⋀^Fin 2]→L[ℝ] ℝ)
    (h : ∀ d, IsQuasiHamiltonian (𝓡 d) m (τ d) (P.momentMap d))
    (hτ : ∀ d, P.IsInducedForm d (τ d)) :
    (single N).IsHolonomyManifold fun d => P.space d (τ d) (h d) :=
  isHolonomyManifold_congr
    (isIsomorphic_pieces N P.preimage P.smul_mem P.pairwise_disjoint P.iSup_eq_top)
    (StatementNotions.LoopGroup.isHolonomyManifold_of_forall fun d =>
      ⟨P.proj d, P.isHolonomyManifold d, hτ d⟩)

/-- **Uniqueness.** The holonomy manifolds of a space are one of them and all isomorphic
families. -/
theorem isHolonomyManifold_iff_isIsomorphic {N : HamiltonianLoopManifold.{0} m s}
    {M M' : (d : ℕ) → QuasiHamiltonianSpace.{0} m d} (h : N.IsHolonomyManifold M) :
    N.IsHolonomyManifold M' ↔ ∀ d, (M d).IsIsomorphic (M' d) :=
  ⟨StatementNotions.LoopGroup.isIsomorphic_of_isHolonomyManifold h,
    StatementNotions.LoopGroup.isHolonomyManifold_of_isIsomorphic h⟩

/-- Two points lie in one orbit of the loops exactly when their classes lie in one orbit of the
group on the holonomy manifold. -/
theorem exists_smul_eq_iff {N : HamiltonianLoopManifold.{0} m s}
    {M : (d : ℕ) → QuasiHamiltonianSpace.{0} m d} (h : N.IsHolonomyManifold M) :
    ∃ e : HolonomyQuotient E G s N.carrier ≃ₜ Σ d, (M d).carrier, ∀ x y : N.carrier,
      (∃ γ : SobolevLoop E G s, γ • x = y) ↔
        ∃ g : G, g • e (Quotient.mk _ x) = e (Quotient.mk _ y) := by
  obtain ⟨e, hs, -⟩ := h
  obtain ⟨c, -, hc⟩ := SobolevLoop.exists_constLoop (E := E) (G := G) (s := s)
  refine ⟨e, fun x y => ⟨fun ⟨γ, h⟩ => ⟨_, h ▸ (hs γ x).symm⟩, fun ⟨g, h⟩ => ?_⟩⟩
  rw [← hc g 0, ← hs, e.injective.eq_iff, StatementNotions.LoopGroup.mk_eq_mk_iff] at h
  obtain ⟨γ, -, h⟩ := h
  exact ⟨γ * c g, (mul_smul γ (c g) x).trans h⟩

/-- The space is the fibre product of its holonomy manifold with the connections over the group: a
point of the holonomy manifold and a connection come from a point of the space, and then from
exactly one, if the moment value of the one is the holonomy of the other. -/
theorem existsUnique_fibreProduct {N : HamiltonianLoopManifold.{0} m s}
    {M : (d : ℕ) → QuasiHamiltonianSpace.{0} m d} (h : N.IsHolonomyManifold M) :
    ∃ e : HolonomyQuotient E G s N.carrier ≃ₜ Σ d, (M d).carrier,
      ∀ (p : Σ d, (M d).carrier) (A : LoopConnection E s),
        (M p.1).momentMap p.2 = loopHolonomy A 1 ↔
          ∃! x : N.carrier, e (Quotient.mk _ x) = p ∧ N.momentMap x = A := by
  obtain ⟨e, -, hm, -⟩ := h
  refine ⟨e, fun p A => ⟨fun hp => ?_, fun ⟨x, hx, _⟩ => by rw [← hx.1, hm, hx.2]⟩⟩
  obtain ⟨y, hy⟩ := Quotient.mk_surjective (e.symm p)
  rw [eq_comm, e.symm_apply_eq, eq_comm] at hy
  obtain ⟨γ, hγ, hA⟩ := (loopHolonomy_eq_iff (G := G) (N.momentMap y) A).1 (by
    rw [← hp, ← hy, hm])
  have hA' : N.momentMap (γ • y) = A := (momentMap_smul N γ y).2.trans hA
  refine ⟨γ • y, ⟨?_, hA'⟩, fun z ⟨hz, hzA⟩ => ?_⟩
  · rw [← hy, e.injective.eq_iff, eq_comm, StatementNotions.LoopGroup.mk_eq_mk_iff]
    exact ⟨γ, hγ, rfl⟩
  · rw [← hy, e.injective.eq_iff, StatementNotions.LoopGroup.mk_eq_mk_iff] at hz
    obtain ⟨δ, hδ, rfl⟩ := hz
    have h₁ : (γ * δ).gaugeAction (N.momentMap z) = N.momentMap z := by
      rw [← (momentMap_smul N (γ * δ) z).2, mul_smul, hA', hzA]
    rw [← mul_smul, eq_one_of_gaugeAction_eq (mul_mem hγ hδ) h₁, one_smul]

/-- **The equivalence theorem, first half.** A space with proper moment map has a holonomy
manifold, compact and of finitely many dimensions. -/
theorem exists_isHolonomyManifold [ConnectedSpace G] (hm : ∀ X, X ≠ 0 → 0 < m.form X X)
    (N : HamiltonianLoopManifold.{0} m s) (hN : IsProperMap N.momentMap) :
    ∃ M : (d : ℕ) → QuasiHamiltonianSpace.{0} m d, N.IsHolonomyManifold M ∧
      (∀ d, CompactSpace (M d).carrier) ∧ {d | Nonempty (M d).carrier}.Finite :=
  let ⟨M, hc, hfin, hM⟩ :=
    StatementNotions.LoopGroup.exists_isHolonomyManifold_of_isProperMap hm N hN
  ⟨M, hM, hc, hfin⟩

/-- **The equivalence theorem, second half.** A finite family of compact quasi-Hamiltonian spaces is
the holonomy manifold of exactly one space with proper moment map, up to isomorphism. -/
theorem exists_loopManifold [ConnectedSpace G] (hm : ∀ X, X ≠ 0 → 0 < m.form X X)
    (M : (d : ℕ) → QuasiHamiltonianSpace.{0} m d) (hc : ∀ d, CompactSpace (M d).carrier)
    (hfin : {d | Nonempty (M d).carrier}.Finite) :
    ∃ N : HamiltonianLoopManifold.{0} m s, IsProperMap N.momentMap ∧ N.IsHolonomyManifold M ∧
      ∀ N' : HamiltonianLoopManifold.{0} m s, IsProperMap N'.momentMap →
        N'.IsHolonomyManifold M → N.IsIsomorphic N' := by
  obtain ⟨N, hN, h⟩ :=
    StatementNotions.LoopGroup.exists_loopManifold_of_compactSpace (s := s) hm M hc hfin
  exact ⟨N, hN, h, fun N' hN' h' =>
    (StatementNotions.LoopGroup.isIsomorphic_iff_of_isHolonomyManifold hN hN' h h').2
      ((isHolonomyManifold_iff_isIsomorphic h).1 h)⟩

/-- Example. A conjugacy class of a connected group, with its two-form, is the holonomy manifold of
the coadjoint orbit of the loop group made of the connections with holonomy in that class. -/
theorem exists_conjugacyClass [ConnectedSpace G] (hm : ∀ X, X ≠ 0 → 0 < m.form X X) (c : G) :
    ∃ (N : HamiltonianLoopManifold.{0} m s) (M : (d : ℕ) → QuasiHamiltonianSpace.{0} m d) (d : ℕ),
      N.IsHolonomyManifold M ∧ (∀ k, k ≠ d → IsEmpty (M k).carrier) ∧
        Injective N.momentMap ∧ range N.momentMap = {A | IsConj c (loopHolonomy A 1 : G)} ∧
        Injective (M d).momentMap ∧ range (M d).momentMap = conjugatesOf c ∧
        ∀ p ξ η, (M d).form p ![generatingVectorField 𝓘(ℝ, E) (𝓡 d) ξ p,
            generatingVectorField 𝓘(ℝ, E) (𝓡 d) η p] =
          1 / 2 * (m.form (adjointRep 𝓘(ℝ, E) ((M d).momentMap p) ξ) η -
            m.form (adjointRep 𝓘(ℝ, E) ((M d).momentMap p) η) ξ) := by
  obtain ⟨d, X, N, q, -, hq, -, hXi, hXr, -, hNi, hNr, -⟩ :=
    exists_coadjointOrbit_loopSpace (s := s) m hm c
  obtain ⟨M, rfl, hM⟩ := exists_family X
  have hN := isEmpty_emptyPart N
  refine ⟨single N, M, d, (isHolonomyManifold_single_iff N hM).2 ⟨q, hq⟩, hM, ?_, ?_, hXi, hXr,
    (M d).isQuasiHamiltonian.apply_generatingVectorField_pair⟩
  · rintro ⟨_ | n, x⟩ ⟨_ | n', y⟩ h
    · exact congrArg (Sigma.mk 0) (hNi h)
    all_goals first | exact hN.elim x | exact hN.elim y
  · rw [← hNr]
    refine Subset.antisymm ?_ fun A ⟨x, hx⟩ => ⟨⟨0, x⟩, hx⟩
    rintro _ ⟨⟨_ | n, x⟩, rfl⟩
    · exact ⟨x, rfl⟩
    · exact hN.elim x

end General

section Circle

attribute [local instance 2000] chartedSpaceSelf

/-- Example. The loop group space over a point of the circle has the point, in dimension `0`, as
its holonomy manifold, with that moment value; all other dimensions are empty. -/
theorem exists_circle (a : Circle) :
    ∃ (N : HamiltonianLoopManifold.{0} circleInner s)
      (M : (d : ℕ) → QuasiHamiltonianSpace.{0} circleInner d),
      N.IsHolonomyManifold M ∧ Nonempty N.carrier ∧ Nonempty (M 0).carrier ∧
        (∀ p, (M 0).momentMap p = a) ∧ ∀ d, IsEmpty (M (d + 1)).carrier := by
  obtain ⟨N, X, q, -, hH, -, ⟨x⟩, hX⟩ := CorrespondenceSanity.exists_fibreProduct (s := s) a
  obtain ⟨M, rfl, hM⟩ := exists_family X
  exact ⟨single N, M, (isHolonomyManifold_single_iff N hM).2 ⟨q, hH⟩, ⟨⟨0, x⟩⟩, ⟨q x⟩, hX,
    fun d => hM _ d.succ_ne_zero⟩

/-- Non-example. A point with another moment value is no holonomy manifold of that space. -/
theorem momentMap_eq_of_isHolonomyManifold {a : Circle}
    {N : HamiltonianLoopManifold.{0} circleInner s}
    {M M' : (d : ℕ) → QuasiHamiltonianSpace.{0} circleInner d}
    (h : N.IsHolonomyManifold M) (h' : N.IsHolonomyManifold M')
    (ha : ∀ d p, (M d).momentMap p = a) (d : ℕ) (p : (M' d).carrier) :
    (M' d).momentMap p = a := by
  obtain ⟨x, hx⟩ := (exists_momentMap_eq h').2 d p
  obtain ⟨d', p', hp'⟩ := (exists_momentMap_eq h).1 x
  rw [hx, ← hp', ha]

/-- Example. The moment map of the loop group space over a point of the circle has that point as
holonomy everywhere, and takes a value. -/
theorem exists_loopHolonomy_momentMap (a : Circle) :
    ∃ N : HamiltonianLoopManifold.{0} circleInner s, Nonempty N.carrier ∧
      ∀ x, loopHolonomy (N.momentMap x) 1 = a := by
  obtain ⟨N, M, hM, hne, -, ha, hempty⟩ := exists_circle (s := s) a
  refine ⟨N, hne, fun x => ?_⟩
  obtain ⟨d, p, hp⟩ := (exists_momentMap_eq hM).1 x
  rcases d with _ | d
  · exact hp.symm.trans (ha p)
  · exact (hempty d).elim p

end Circle

section SeveralModels

open PlaneRotation

attribute [local instance] rotCharts lieGroup_rot

/-- A point over the group of order four is a loop group space and its own holonomy manifold. -/
theorem exists_point_space :
    ∃ (N : HamiltonianLoopSpace.{0} rotForm s) (X : QuasiHamiltonianSpace.{0} rotForm 0)
      (q : N.carrier → X.carrier), X.IsHolonomyManifoldOf N q ∧ Nonempty N.carrier ∧
        N.Model = EuclideanSpace ℝ (Fin 0) := by
  let := trivialAction Rot (EuclideanSpace ℝ (Fin 0))
  let := MulAction.compHom (EuclideanSpace ℝ (Fin 0))
    (SobolevLoop.evalHom (E := EuclideanSpace ℝ (Fin 0)) (G := Rot) (s := s)
      (0 : AddCircle (1 : ℝ)))
  have : Subsingleton (LoopConnection (EuclideanSpace ℝ (Fin 0)) s) :=
    LoopGauge.subsingleton_vec _
  have hform : ∀ {k : ℕ} (x : EuclideanSpace ℝ (Fin 0))
      (α β : TangentSpace (𝓡 0) x [⋀^Fin (k + 1)]→L[ℝ] ℝ), α = β := fun x α β => by
    ext v
    rw [show v = 0 from funext fun i => Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) _ _]
    exact (ContinuousAlternatingMap.map_zero α).trans (ContinuousAlternatingMap.map_zero β).symm
  have hN : IsHamiltonianLoopSpace (s := s) (𝓡 0) rotForm
      (0 : (x : EuclideanSpace ℝ (Fin 0)) → TangentSpace (𝓡 0) x [⋀^Fin 2]→L[ℝ] ℝ)
      (fun _ => (0 : LoopConnection (EuclideanSpace ℝ (Fin 0)) s)) :=
    { completeSpace := inferInstance
      boundarylessManifold := inferInstance
      contMDiffSMul := ⟨contMDiff_const (c := (0 : EuclideanSpace ℝ (Fin 0))) |>.congr
        fun _ => Subsingleton.elim _ _⟩
      isSmoothForm := Manifold.isSmoothForm_zero
      contMDiff_momentMap := contMDiff_const
      momentMap_smul := fun _ _ => Subsingleton.elim _ _
      pullback_smul := fun _ => funext fun x => hform x _ _
      extDeriv_eq_zero := funext fun x => hform x _ _
      apply_generatingVectorField := fun ξ x v => by
        rw [show ξ = 0 from
          haveI : Subsingleton (LoopAlgebra (EuclideanSpace ℝ (Fin 0)) s) :=
            LoopGauge.subsingleton_vec _
          Subsingleton.elim (α := LoopAlgebra (EuclideanSpace ℝ (Fin 0)) s) _ _]
        simp only [loopPairing, map_zero]
        exact (map_zero _).symm
      eq_zero_of_forall := fun _ _ _ => Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) _ _ }
  refine ⟨⟨EuclideanSpace ℝ (Fin 0), EuclideanSpace ℝ (Fin 0), 0, fun _ => 0, hN⟩,
    ⟨EuclideanSpace ℝ (Fin 0), 0, fun _ => 1, isQuasiHamiltonian_point (𝓡 0)⟩, id,
    ⟨{ isHamiltonian := hN
       surjective := surjective_id
       contMDiff := contMDiff_id
       surjective_mfderiv := fun x v => ⟨v, Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) _ _⟩
       eq_iff := fun x y => ⟨fun _ => ⟨1, one_mem _,
         Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) _ _⟩,
         fun _ => Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) _ _⟩
       map_smul := fun _ _ => Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) _ _
       momentMap_eq := fun x => (loopHolonomy_rot _).symm },
      funext fun x => hform x _ _⟩,
    ⟨(0 : EuclideanSpace ℝ (Fin 0))⟩, rfl⟩

/-- Example. A space of two models: over the group of order four a point and a plane are one loop
group space, whose holonomy manifold has dimensions `0` and `2`, and the models are not
isomorphic. -/
theorem exists_two_models :
    ∃ (N : HamiltonianLoopManifold.{0} rotForm s)
      (M : (d : ℕ) → QuasiHamiltonianSpace.{0} rotForm d),
      N.IsHolonomyManifold M ∧ Nonempty (M 0).carrier ∧ Nonempty (M 2).carrier ∧
        Nonempty (N.part 0).carrier ∧ Nonempty (N.part 2).carrier ∧
        IsEmpty ((N.part 0).Model ≃L[ℝ] (N.part 2).Model) := by
  let := rotAction
  let := MulAction.compHom Plane (SobolevLoop.evalHom (E := EuclideanSpace ℝ (Fin 0))
    (G := Rot) (s := s) (0 : AddCircle (1 : ℝ)))
  have hact : ∀ g : Rot, ∃ L : Plane →L[ℝ] Plane, (∀ v, g • v = L v) ∧
      ∀ ε, Manifold.pullback (𝓡 2) (𝓡 2) L (area ε) = area ε :=
    fun g => ⟨turn g, fun _ => rfl, fun ε => pullback_turn ε g⟩
  let P : HamiltonianLoopSpace.{0} rotForm s :=
    ⟨Plane, Plane, area 1, fun _ => 0, isHamiltonianLoopSpace hact one_ne_zero⟩
  let X₂ : QuasiHamiltonianSpace.{0} rotForm 2 :=
    ⟨Plane, area 1, fun _ => 1, isQuasiHamiltonian hact one_ne_zero⟩
  have hP : X₂.IsHolonomyManifoldOf P id := ⟨isHolonomyManifold_id hact one_ne_zero, by
    refine (Manifold.pullback_id (area 1)).trans ?_
    show area 1 = area 1 + Manifold.pullback (𝓡 2) _ _ (loopConnectionForm rotForm)
    rw [loopConnectionForm_eq_zero, Manifold.pullback_zero, add_zero]⟩
  obtain ⟨N₀, X₀, q₀, h₀, ⟨x₀⟩, hF⟩ := exists_point_space (s := s)
  choose Z hZ using exists_empty_space rotForm
  let N : HamiltonianLoopManifold.{0} rotForm s :=
    ⟨fun | 0 => N₀ | 2 => P | 1 => emptyPart P | _ + 3 => emptyPart P⟩
  refine ⟨N, fun | 0 => X₀ | 2 => X₂ | 1 => Z 1 | d + 3 => Z (d + 3),
    StatementNotions.LoopGroup.isHolonomyManifold_of_forall ?_, ⟨q₀ x₀⟩, ⟨(0 : Plane)⟩, ⟨x₀⟩,
    ⟨(0 : Plane)⟩, ⟨fun L => ?_⟩⟩
  · have := isEmpty_emptyPart P
    rintro (_ | _ | _ | d)
    · exact ⟨q₀, h₀⟩
    · have := hZ 1
      exact isHolonomyManifoldOf_empty (emptyPart P) _
    · exact ⟨id, hP⟩
    · have := hZ (d + 3)
      exact isHolonomyManifoldOf_empty (emptyPart P) _
  · have hsub : Subsingleton N₀.Model := by rw [hF]; infer_instance
    have := L.symm.injective.subsingleton
    have h : (!₂[1, 0] : Plane) = 0 := Subsingleton.elim (α := (N.part 2).Model) _ _
    simpa using congrArg (fun v : Plane => v 0) h

/-- Non-example. The plane turned by right angles is not the holonomy manifold of the same plane
with the opposite two-form. -/
theorem not_isHolonomyManifold_orientation :
    letI := rotAction
    letI := MulAction.compHom Plane (SobolevLoop.evalHom (E := EuclideanSpace ℝ (Fin 0))
      (G := Rot) (s := s) (0 : AddCircle (1 : ℝ)))
    ∀ (h : IsHamiltonianLoopSpace (𝓡 2) rotForm (area 1)
        fun _ : Plane => (0 : LoopConnection (EuclideanSpace ℝ (Fin 0)) s))
      (h' : IsQuasiHamiltonian (𝓡 2) rotForm (area (-1)) fun _ : Plane => (1 : Rot))
      (M : (d : ℕ) → QuasiHamiltonianSpace.{0} rotForm d),
        M 2 = ⟨Plane, area (-1), fun _ => 1, h'⟩ → (∀ k, k ≠ 2 → IsEmpty (M k).carrier) →
          ¬ (single ⟨Plane, Plane, area 1, fun _ => 0, h⟩).IsHolonomyManifold M := by
  intro h h' M hM₂ hM hH
  have hq := (isHolonomyManifold_single_iff _ hM).1 hH
  rw [hM₂] at hq
  have key : ∀ (N : HamiltonianLoopSpace.{0} rotForm s) (X : QuasiHamiltonianSpace.{0} rotForm 2)
      (q : N.carrier → X.carrier), X.IsHolonomyManifoldOf N q →
        ContMDiff 𝓘(ℝ, N.Model) (𝓡 2) ∞ q ∧
          (∀ (γ : SobolevLoop (EuclideanSpace ℝ (Fin 0)) Rot s) x,
            q (γ • x) = γ (0 : AddCircle (1 : ℝ)) • q x) ∧
          Manifold.pullback 𝓘(ℝ, N.Model) (𝓡 2) q X.form = N.form := fun N X q h =>
    ⟨h.1.contMDiff, h.1.map_smul, by
      rw [h.2, loopConnectionForm_eq_zero, Manifold.pullback_zero, add_zero]⟩
  obtain ⟨q, hq⟩ := hq
  obtain ⟨hs, hsmul, hω⟩ := key _ _ q hq
  obtain ⟨c, -, hc⟩ := SobolevLoop.exists_constLoop (E := EuclideanSpace ℝ (Fin 0))
    (G := Rot) (s := s)
  refine false_of_commute_of_pullback
    ((hs (0 : Plane)).mdifferentiableAt (by simp)).differentiableAt (fun p => ?_) hω
  rw [← turn_gen, ← hc (Multiplicative.ofAdd 1) (0 : AddCircle (1 : ℝ))]
  exact hsmul _ p

/-- Example. The group may move the points of a holonomy manifold: the plane turned by right angles
is one. -/
theorem exists_smul_ne :
    ∃ (N : HamiltonianLoopManifold.{0} rotForm s)
      (M : (d : ℕ) → QuasiHamiltonianSpace.{0} rotForm d),
      N.IsHolonomyManifold M ∧ ∃ (g : Rot) (p : (M 2).carrier), g • p ≠ p := by
  let := rotAction
  let := MulAction.compHom Plane (SobolevLoop.evalHom (E := EuclideanSpace ℝ (Fin 0))
    (G := Rot) (s := s) (0 : AddCircle (1 : ℝ)))
  have hact : ∀ g : Rot, ∃ L : Plane →L[ℝ] Plane, (∀ v, g • v = L v) ∧
      ∀ ε, Manifold.pullback (𝓡 2) (𝓡 2) L (area ε) = area ε :=
    fun g => ⟨turn g, fun _ => rfl, fun ε => pullback_turn ε g⟩
  let P : HamiltonianLoopSpace.{0} rotForm s :=
    ⟨Plane, Plane, area 1, fun _ => 0, isHamiltonianLoopSpace hact one_ne_zero⟩
  obtain ⟨X, hX, g, p, hp⟩ : ∃ X : QuasiHamiltonianSpace.{0} rotForm 2,
      (∃ q : P.carrier → X.carrier, X.IsHolonomyManifoldOf P q) ∧
        ∃ (g : Rot) (p : X.carrier), g • p ≠ p := by
    refine ⟨⟨Plane, area 1, fun _ => 1, isQuasiHamiltonian hact one_ne_zero⟩,
      ⟨id, isHolonomyManifold_id hact one_ne_zero, ?_⟩, Multiplicative.ofAdd 1, !₂[1, 0], ?_⟩
    · refine (Manifold.pullback_id (area 1)).trans ?_
      show area 1 = area 1 + Manifold.pullback (𝓡 2) _ _ (loopConnectionForm rotForm)
      rw [loopConnectionForm_eq_zero, Manifold.pullback_zero, add_zero]
    · show turn (Multiplicative.ofAdd 1) !₂[1, 0] ≠ !₂[1, 0]
      rw [turn_gen]
      exact fun h => by simpa using congrArg (fun v : Plane => v 0) h
  obtain ⟨M, rfl, hM⟩ := exists_family X
  exact ⟨single P, M, (isHolonomyManifold_single_iff P hM).2 hX, g, p, hp⟩

/-- Non-example. A plane on which the group acts trivially is not the holonomy manifold of the plane
turned by right angles. -/
theorem not_isHolonomyManifold_fixed :
    letI := rotAction
    letI := MulAction.compHom Plane (SobolevLoop.evalHom (E := EuclideanSpace ℝ (Fin 0))
      (G := Rot) (s := s) (0 : AddCircle (1 : ℝ)))
    ∀ (h : IsHamiltonianLoopSpace (𝓡 2) rotForm (area 1)
        fun _ : Plane => (0 : LoopConnection (EuclideanSpace ℝ (Fin 0)) s))
      (M : (d : ℕ) → QuasiHamiltonianSpace.{0} rotForm d),
        (∀ d (g : Rot) (p : (M d).carrier), g • p = p) →
          ¬ (single ⟨Plane, Plane, area 1, fun _ => 0, h⟩).IsHolonomyManifold M := by
  intro h M hM hH
  obtain ⟨e, he⟩ := exists_smul_eq_iff hH
  obtain ⟨c, -, hc⟩ := SobolevLoop.exists_constLoop (E := EuclideanSpace ℝ (Fin 0))
    (G := Rot) (s := s)
  obtain ⟨g, hg⟩ := (he ⟨0, (!₂[1, 0] : Plane)⟩ _).1 ⟨c (Multiplicative.ofAdd 1), rfl⟩
  rw [show ∀ z : Σ d, (M d).carrier, g • z = z from fun z => congrArg (Sigma.mk z.1) (hM _ g z.2),
    e.injective.eq_iff, eq_comm, StatementNotions.LoopGroup.mk_eq_mk_iff] at hg
  obtain ⟨δ, hδ, hx⟩ := hg
  have h' : turn (δ (0 : AddCircle (1 : ℝ)))
      (turn (c (Multiplicative.ofAdd 1) (0 : AddCircle (1 : ℝ))) !₂[1, 0]) = !₂[1, 0] :=
    eq_of_heq (Sigma.mk.inj_iff.1 hx).2
  rw [show δ (0 : AddCircle (1 : ℝ)) = 1 from MonoidHom.mem_ker.1 hδ, turn_one, hc, turn_gen] at h'
  simpa using congrArg (fun v : Plane => v 0) h'

/-- The action is kept by isomorphisms: with a trivial action on one space with one piece the
action on an isomorphic one is trivial. -/
theorem smul_eq_of_isIsomorphic_single (N N' : HamiltonianLoopSpace.{0} rotForm s)
    (ht : ∀ (γ : SobolevLoop (EuclideanSpace ℝ (Fin 0)) Rot s) (x : N.carrier), γ • x = x)
    (h : (single N).IsIsomorphic (single N'))
    (γ : SobolevLoop (EuclideanSpace ℝ (Fin 0)) Rot s) (x' : N'.carrier) : γ • x' = x' :=
  CorrespondenceSanity.smul_eq_of_isIsomorphic_loop N N' ((isIsomorphic_single_iff N N').1 h) ht γ
    x'

/-- The two-form is kept by isomorphisms: the two orientations of the plane turned by right angles
are not isomorphic as loop manifolds. -/
theorem not_isIsomorphic_single_orientation :
    letI := rotAction
    letI := MulAction.compHom Plane (SobolevLoop.evalHom (E := EuclideanSpace ℝ (Fin 0))
      (G := Rot) (s := s) (0 : AddCircle (1 : ℝ)))
    ∀ (h : IsHamiltonianLoopSpace (𝓡 2) rotForm (area 1)
        fun _ : Plane => (0 : LoopConnection (EuclideanSpace ℝ (Fin 0)) s))
      (h' : IsHamiltonianLoopSpace (𝓡 2) rotForm (area (-1))
        fun _ : Plane => (0 : LoopConnection (EuclideanSpace ℝ (Fin 0)) s)),
      ¬ (single ⟨Plane, Plane, area 1, fun _ => 0, h⟩).IsIsomorphic
        (single ⟨Plane, Plane, area (-1), fun _ => 0, h'⟩) := by
  intro h h' hiso
  obtain ⟨f, hf, hp, -⟩ := (isIsomorphic_single_iff _ _).1 hiso
  obtain ⟨c₀, -, hc₀⟩ := SobolevLoop.exists_constLoop (E := EuclideanSpace ℝ (Fin 0))
    (G := Rot) (s := s)
  refine false_of_commute_of_pullback
    ((f.contMDiff (0 : Plane)).mdifferentiableAt (by simp)).differentiableAt (fun p => ?_) hp
  rw [← turn_gen, ← hc₀ (Multiplicative.ofAdd 1) (0 : AddCircle (1 : ℝ))]
  exact hf _ p

end SeveralModels

end

end LieGroup.LoopManifoldSanity
