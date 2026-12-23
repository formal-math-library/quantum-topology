/-
Homomorphisms extended over an injective surface.
-/
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Compress.Pinned
import Canon.Lemmas.FundamentalGroup.CocycleHom
import Canon.Lemmas.FundamentalGroup.CocycleUnion
import Canon.Lemmas.FundamentalGroup.VanKampenCollar
import Canon.Lemmas.GroupTheory.ConjugatingOvergroup
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.ProductNeighbourhood
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.RimNullhomotopic
import Canon.Other.Proofs.Lemmas.Topology.SurfaceTree.Sides
import Mathlib.GroupTheory.CoprodI
import Mathlib.Topology.Order.Hom.Basic

/-!
# Extending a homomorphism over a π₁-injective surface

Let a two-sided π₁-injective set cut a space and let a homomorphism of the group of one component
`O` of the complement be injective on the groups of the pieces of the set beside it.  Send the
groups of all components into one group, `O` by the homomorphism and the others by injections.
In an overgroup in which injected copies of one group are conjugate the two sides of each piece of
the set are then matched by a gauge, and the cocycles glue to a homomorphism of the whole group.
No component of the set has to separate.

## Main results

* `CyclicSurgery.TwoSidedCut.exists_extension`: the statement above.
* `CyclicSurgery.exists_extension_of_isPi1Injective`: the same for a smooth two-sided surface.
-/

open Set Topology Function Canon VanKampen
open scoped Manifold ContDiff unitInterval
open Path.Homotopic.Quotient renaming mk → qmk

noncomputable section

namespace CyclicSurgery

variable {M : Type*} [TopologicalSpace M]

/-- Homotopic paths of a set that stay in one component are homotopic there. -/
theorem homotopic_subtypeMk_component {S : Set M} {a b : M} {p q : Path a b}
    (hp : ∀ t, p t ∈ S) (hq : ∀ t, q t ∈ S) (h : (p.subtypeMk hp).Homotopic (q.subtypeMk hq))
    (hp' : ∀ t, p t ∈ connectedComponentIn S a) (hq' : ∀ t, q t ∈ connectedComponentIn S a) :
    (p.subtypeMk hp').Homotopic (q.subtypeMk hq') := by
  obtain ⟨F⟩ := h
  have hF : ∀ x, (F x : M) ∈ connectedComponentIn S a := fun x =>
    ((isPreconnected_range (continuous_subtype_val.comp F.continuous)).subset_connectedComponentIn
      ⟨(0, 0), by simp⟩ (range_subset_iff.2 fun y => (F y).2)) ⟨x, rfl⟩
  exact ⟨{
    toFun := fun x => ⟨F x, hF x⟩
    continuous_toFun := (continuous_subtype_val.comp F.continuous).subtype_mk _
    map_zero_left := fun t => Subtype.ext (congrArg Subtype.val (F.map_zero_left t) : _)
    map_one_left := fun t => Subtype.ext (congrArg Subtype.val (F.map_one_left t) : _)
    prop' := fun t x hx => Subtype.ext (congrArg Subtype.val (F.prop t x hx) : _) }⟩

/-- A path in a set stays in the component of its source. -/
theorem mem_component_of_path {S : Set M} {a b : M} (p : Path a b) (hp : ∀ t, p t ∈ S) (t : I) :
    p t ∈ connectedComponentIn S a :=
  (isPreconnected_range p.continuous).subset_connectedComponentIn ⟨0, p.source⟩
    (range_subset_iff.2 hp) ⟨t, rfl⟩

namespace TwoSidedCut

variable (C : Canon.TwoSidedCut M)

/-- The copy of the set at a level of the collar. -/
def level (a : ℝ) : C(C.surface, M) :=
  ⟨fun s => C.collar (s, a),
    C.isOpenEmbedding.continuous.comp (continuous_id.prodMk continuous_const)⟩

theorem level_mem_compl {a : ℝ} (ha : a ≠ 0) (s : C.surface) : level C a s ∈ C.surfaceᶜ :=
  fun h => ha (C.collar_mem_surface_iff.1 h)

/-- Pushed to a level, a path of the set is the path conjugated by the fibres. -/
theorem qmk_map_level {s s' : C.surface} (γ : Path s s') (a : ℝ) :
    qmk (γ.map (level C a).continuous) =
      (C.out s a).symm.trans ((qmk (γ.map continuous_subtype_val)).trans (C.out s' a)) := by
  have h := congrArg (fun q => (C.out s a).symm.trans q)
    (C.out_trans_collar (γ.prod (Path.refl a)))
  rw [← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
    Path.Homotopic.Quotient.refl_trans] at h
  exact h

/-- **The homomorphism of a side.** Pushed to one side and joined to the base point of the
component there, a piece of the set gives a homomorphism of groups over that of the space. -/
theorem exists_sideHom (s : C.surface) {a : ℝ} (ha : a ≠ 0) {U : Set M}
    (hU : connectedComponentIn C.surfaceᶜ (C.collar (s, a)) = U) {R : M} (hR : R ∈ U)
    (δ : Path R (C.collar (s, a))) (hδ : ∀ t, δ t ∈ U)
    (hs : (s : M) ∈ connectedComponentIn C.surface s) :
    ∃ φ : FundamentalGroup (connectedComponentIn C.surface s) ⟨s, hs⟩ →*
        FundamentalGroup U ⟨R, hR⟩,
      (FundamentalGroup.map ⟨Subtype.val, continuous_subtype_val⟩ ⟨R, hR⟩).comp φ =
        (Compress.pull ((qmk δ).trans (C.out s a).symm)).comp
          (FundamentalGroup.map ⟨Subtype.val, continuous_subtype_val⟩ ⟨(s : M), hs⟩) ∧
      ∀ {H : Type} [Group H] (Φ : ∀ a b : M, Path a b → H), IsCocycleOn U Φ →
        ∀ ρ : FundamentalGroup U ⟨R, hR⟩ →* H, (∀ (l : Path R R) (hl : ∀ t, l t ∈ U),
          Φ _ _ l = (ρ (FundamentalGroup.fromPath (qmk (l.subtypeMk hl))))⁻¹) →
        ∀ l : Path s s, Φ _ _ (l.map (level C a).continuous) = (Φ _ _ δ)⁻¹ *
          (ρ (φ (FundamentalGroup.fromPath (qmk ((l.map continuous_subtype_val).subtypeMk
            (mem_component_of_path (l.map continuous_subtype_val) fun t => (l t).2))))))⁻¹ *
            Φ _ _ δ := by
  set K := connectedComponentIn C.surface s
  have hKs : ∀ y : K, (y : M) ∈ C.surface := fun y => connectedComponentIn_subset _ _ y.2
  let g₀ : C(K, M) := (level C a).comp ⟨fun y => ⟨y, hKs y⟩, by fun_prop⟩
  have hg₀ : ∀ y, g₀ y ∈ U := fun y => by
    rw [← hU]
    have : PreconnectedSpace K :=
      isPreconnected_iff_preconnectedSpace.1 isPreconnected_connectedComponentIn
    exact (isPreconnected_range g₀.continuous).subset_connectedComponentIn ⟨⟨s, hs⟩, rfl⟩
      (range_subset_iff.2 fun y => level_mem_compl C ha _) ⟨y, rfl⟩
  let gK : C(K, U) := ⟨fun y => ⟨g₀ y, hg₀ y⟩, by fun_prop⟩
  refine ⟨(Compress.pull (qmk (δ.subtypeMk hδ) : Path.Homotopic.Quotient (⟨R, hR⟩ : U)
    (gK ⟨s, hs⟩))).comp (FundamentalGroup.map gK ⟨s, hs⟩), ?_, ?_⟩
  · refine MonoidHom.ext fun γ => ?_
    induction γ using Quotient.ind with | _ l => ?_
    let lS : Path s s := l.map (f := fun y : K => (⟨y, hKs y⟩ : C.surface)) (by fun_prop)
    let lU : Path (⟨C.collar (s, a), hU ▸ mem_connectedComponentIn (level_mem_compl C ha s)⟩ : U)
        ⟨C.collar (s, a), hU ▸ mem_connectedComponentIn (level_mem_compl C ha s)⟩ :=
      l.map gK.continuous
    show (((qmk (δ.subtypeMk hδ)).trans (qmk lU)).trans
        (qmk (δ.subtypeMk hδ)).symm).map ⟨Subtype.val, continuous_subtype_val⟩ =
      (((qmk δ).trans (C.out s a).symm).trans (qmk (l.map continuous_subtype_val))).trans
        ((qmk δ).trans (C.out s a).symm).symm
    let lM : Path (C.collar (s, a)) (C.collar (s, a)) := lS.map (level C a).continuous
    have h : qmk lM =
        (C.out s a).symm.trans ((qmk (lS.map continuous_subtype_val)).trans (C.out s a)) :=
      qmk_map_level C lS a
    rw [← Path.Homotopic.Quotient.mk_symm, ← Path.Homotopic.Quotient.mk_trans,
      ← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_map]
    refine (congrArg qmk (Path.ext (funext fun t => ?_)) :
      _ = qmk ((δ.trans lM).trans δ.symm)).trans ?_
    · simp only [Path.map_coe, Function.comp_apply, Path.trans_apply, ContinuousMap.coe_mk]
      split_ifs <;> rfl
    rw [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_trans,
      Path.Homotopic.Quotient.mk_symm, Compress.symm_trans', Compress.symm_symm', h]
    simp only [Path.Homotopic.Quotient.trans_assoc]
    rfl
  · intro H _ Φ hΦ ρ hρ l
    have hl : ∀ t, l.map (level C a).continuous t ∈ U := fun t =>
      hU ▸ mem_component_of_path (l.map (level C a).continuous)
        (fun t => level_mem_compl C ha _) t
    let lM : Path (C.collar (s, a)) (C.collar (s, a)) := l.map (level C a).continuous
    set k := (δ.trans lM).trans δ.symm
    have hk : ∀ t, k t ∈ U :=
      Path.trans_mem (Path.trans_mem hδ (q := lM) hl) (Path.symm_mem hδ)
    have h := hρ k hk
    simp only [k] at h
    rw [hΦ.1 _ _ (Path.trans_mem hδ (q := lM) hl) (Path.symm_mem hδ), hΦ.1 δ lM hδ hl,
      hΦ.symm δ hδ] at h
    have e : ∀ x y : H, x = Φ _ _ δ * y * (Φ _ _ δ)⁻¹ → y = (Φ _ _ δ)⁻¹ * x * Φ _ _ δ := by
      rintro _ y rfl
      simp [mul_assoc]
    refine e _ _ (Eq.trans ?_ h.symm)
    refine congrArg (fun c => (ρ (FundamentalGroup.fromPath c))⁻¹) ?_
    rw [Path.subtypeMk_trans _ _ (Path.trans_mem hδ (q := lM) hl) (Path.symm_mem hδ),
      Path.subtypeMk_trans δ lM hδ hl, Path.subtypeMk_symm δ hδ,
      Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_trans,
      Path.Homotopic.Quotient.mk_symm]
    rfl

/-- Carrying back along a class is injective. -/
theorem pull_injective {x y : M} (q : Path.Homotopic.Quotient x y) :
    Injective (Compress.pull q) := fun γ δ h => by
  have h' := congrArg (fun r => (q.symm.trans r).trans q)
    (congrArg FundamentalGroup.toPath h)
  simpa [Compress.pull, Path.Homotopic.Quotient.trans_assoc,
    ← Path.Homotopic.Quotient.trans_assoc q.symm q, Path.Homotopic.Quotient.symm_trans,
    Path.Homotopic.Quotient.refl_trans, Path.Homotopic.Quotient.trans_refl] using h'

/-- Cocycles of the two sides of a set that differ on loops by conjugation differ on all paths of
the set by a gauge. -/
theorem exists_gauge {S : Type*} [TopologicalSpace S] {H : Type*} [Group H]
    (Wp Wm : ∀ x y : S, Path x y → H)
    (hp : ∀ {x y z} (γ : Path x y) (γ' : Path y z), Wp _ _ (γ.trans γ') = Wp _ _ γ * Wp _ _ γ')
    (hm : ∀ {x y z} (γ : Path x y) (γ' : Path y z), Wm _ _ (γ.trans γ') = Wm _ _ γ * Wm _ _ γ')
    (hp' : ∀ {x y} (γ : Path x y), Wp _ _ γ.symm = (Wp _ _ γ)⁻¹)
    (hm' : ∀ {x y} (γ : Path x y), Wm _ _ γ.symm = (Wm _ _ γ)⁻¹)
    (hloop : ∀ x, ∃ θ : H, ∀ l : Path x x, Wm _ _ l = θ⁻¹ * Wp _ _ l * θ) :
    ∃ θ : S → H, ∀ {x y} (γ : Path x y), Wm _ _ γ = (θ x)⁻¹ * Wp _ _ γ * θ y := by
  choose θ₀ hθ₀ using hloop
  let o : S → S := fun x => (Quotient.mk (pathSetoid S) x).out
  have hj : ∀ x, Joined (o x) x := fun x => Quotient.mk_out (s := pathSetoid S) x
  let c : ∀ x, Path (o x) x := fun x => (hj x).somePath
  refine ⟨fun x => (Wp _ _ (c x))⁻¹ * θ₀ (o x) * Wm _ _ (c x), fun {x y} γ => ?_⟩
  have key : ∀ {u v : S} (_ : u = v) (cx : Path u x) (cy : Path v y), Wm _ _ γ =
      ((Wp _ _ cx)⁻¹ * θ₀ u * Wm _ _ cx)⁻¹ * Wp _ _ γ *
        ((Wp _ _ cy)⁻¹ * θ₀ v * Wm _ _ cy) := by
    rintro u _ rfl cx cy
    have h := hθ₀ u ((cx.trans γ).trans cy.symm)
    simp only [hm, hp, hm', hp'] at h
    rw [show Wm _ _ γ = (Wm _ _ cx)⁻¹ *
      (Wm _ _ cx * Wm _ _ γ * (Wm _ _ cy)⁻¹) * Wm _ _ cy by group, h]
    group
  exact key (congrArg Quotient.out (Quotient.sound (s := pathSetoid S) (⟨γ⟩ : Joined x y))) _ _

/-- A set with a collar in a connected space is beside every component of its complement. -/
theorem exists_collar_mem [T2Space M] [PreconnectedSpace M] [LocallyPathConnectedSpace M]
    (hT : C.surface.Nonempty) {p : M} (hp : p ∈ C.surfaceᶜ) :
    ∃ (s : C.surface) (a : ℝ),
      a ≠ 0 ∧ C.collar (s, a) ∈ connectedComponentIn C.surfaceᶜ p := by
  by_contra hno
  simp only [not_exists, not_and] at hno
  set O := connectedComponentIn C.surfaceᶜ p with hOdef
  have hopen : ∀ x, IsOpen (connectedComponentIn C.surfaceᶜ x) := fun x =>
    C.isCompact.isClosed.isOpen_compl.connectedComponentIn
  have hclosed : IsClosed O := closure_subset_iff_isClosed.1 fun x hx => by
    by_cases hxT : x ∈ C.surface
    · obtain ⟨y, ⟨z, rfl⟩, hy⟩ :=
        mem_closure_iff.1 hx _ C.isOpenEmbedding.isOpen_range (C.surface_subset_range hxT)
      obtain ⟨s, t⟩ := z
      have hyT : C.collar (s, t) ∈ C.surfaceᶜ := connectedComponentIn_subset _ _ hy
      have ht : t ≠ 0 := fun h => hyT (C.collar_mem_surface_iff.2 h)
      exact (hno s t ht hy).elim
    · obtain ⟨y, hy, hy'⟩ := mem_closure_iff.1 hx _ (hopen x) (mem_connectedComponentIn hxT)
      rw [hOdef, connectedComponentIn_eq hy', ← connectedComponentIn_eq hy]
      exact mem_connectedComponentIn hxT
  obtain ⟨z, hz⟩ := hT
  exact connectedComponentIn_subset _ _ ((IsClopen.eq_univ ⟨hclosed, hopen p⟩
    ⟨p, mem_connectedComponentIn hp⟩).ge (mem_univ z)) hz

/-- **The extension.** A homomorphism of the group of a component `O` of the complement of a
two-sided π₁-injective set that keeps the groups of the pieces beside `O` extends to the group of
the space, into a larger group; unless the set is empty some piece is beside `O`. -/
theorem exists_extension {M G : Type} [TopologicalSpace M] [T2Space M] [PreconnectedSpace M]
    [LocallyPathConnectedSpace M] [Group G] (C : Canon.TwoSidedCut M)
    (hTi : IsPi1Injective C.surface) (p : M) (hp : p ∈ connectedComponentIn C.surfaceᶜ p)
    (f : FundamentalGroup (connectedComponentIn C.surfaceᶜ p) ⟨p, hp⟩ →* G)
    (hinj : ∀ (z : M) (hz : z ∈ connectedComponentIn C.surface z)
      (q : Path.Homotopic.Quotient p z)
      (φ : FundamentalGroup (connectedComponentIn C.surface z) ⟨z, hz⟩ →*
        FundamentalGroup (connectedComponentIn C.surfaceᶜ p) ⟨p, hp⟩),
      (FundamentalGroup.map ⟨Subtype.val, continuous_subtype_val⟩ ⟨p, hp⟩).comp φ =
        (Compress.pull q).comp
          (FundamentalGroup.map ⟨Subtype.val, continuous_subtype_val⟩ ⟨z, hz⟩) →
      Injective (f.comp φ)) :
    ∃ (G' : Type) (_ : Group G') (i : G →* G') (F : FundamentalGroup M p →* G'), Injective i ∧
      F.comp (FundamentalGroup.map ⟨Subtype.val, continuous_subtype_val⟩ ⟨p, hp⟩) = i.comp f ∧
      (C.surface.Nonempty → ∃ (z : M) (hz : z ∈ connectedComponentIn C.surface z)
        (q : Path.Homotopic.Quotient p z)
        (φ : FundamentalGroup (connectedComponentIn C.surface z) ⟨z, hz⟩ →*
          FundamentalGroup (connectedComponentIn C.surfaceᶜ p) ⟨p, hp⟩),
        (FundamentalGroup.map ⟨Subtype.val, continuous_subtype_val⟩ ⟨p, hp⟩).comp φ =
          (Compress.pull q).comp
            (FundamentalGroup.map ⟨Subtype.val, continuous_subtype_val⟩ ⟨z, hz⟩)) := by
  classical
  have hTo : IsOpen C.surfaceᶜ := C.isCompact.isClosed.isOpen_compl
  have hpT : p ∈ C.surfaceᶜ := connectedComponentIn_subset _ _ hp
  let comp : M → Set M := connectedComponentIn C.surfaceᶜ
  have hpc : ∀ x ∈ C.surfaceᶜ, IsPathConnected (comp x) := fun x hx =>
    (hTo.connectedComponentIn.isConnected_iff_isPathConnected).1
      (isConnected_connectedComponentIn_iff.2 hx)
  -- one group for all components, and an overgroup with the conjugators
  let Hx : ↥C.surfaceᶜ → Type := fun x =>
    FundamentalGroup (comp x) ⟨(x : M), mem_connectedComponentIn x.2⟩
  let Γ : Type := G × Monoid.CoprodI Hx
  obtain ⟨K, _, L, hL, hconj⟩ := exists_monoidHom_conjugating Γ
  let ρp : FundamentalGroup (comp p) ⟨p, hp⟩ →* K := L.comp ((MonoidHom.inl G _).comp f)
  let ρ : ∀ x : ↥C.surfaceᶜ, Hx x →* K := fun x =>
    L.comp ((MonoidHom.inr G _).comp (Monoid.CoprodI.of (M := Hx) (i := x)))
  obtain ⟨Ψp, hΨp, hΨpl⟩ := exists_isCocycleOn_of_hom (hpc p hpT) hp ρp
  have hΨex : ∀ x : ↥C.surfaceᶜ, ∃ Φ : ∀ a b : M, Path a b → K, IsCocycleOn (comp x) Φ ∧
      ∀ (l : Path (x : M) x) (hl : ∀ t, l t ∈ comp x), Φ _ _ l =
        (ρ x (FundamentalGroup.fromPath (qmk (l.subtypeMk hl))))⁻¹ := fun x =>
    exists_isCocycleOn_of_hom (hpc x x.2) (mem_connectedComponentIn x.2) (ρ x)
  choose Ψ hΨ hΨl using hΨex
  -- one cocycle on the complement
  choose R hR using fun U : {U : Set M // U.Nonempty} => U.2
  let rep : ↥C.surfaceᶜ → ↥C.surfaceᶜ := fun x =>
    ⟨R ⟨comp x, _, mem_connectedComponentIn x.2⟩,
      connectedComponentIn_subset _ _ (hR ⟨comp x, _, mem_connectedComponentIn x.2⟩)⟩
  have hrep : ∀ x, comp (rep x) = comp x := fun x =>
    (connectedComponentIn_eq (hR ⟨comp x, _, mem_connectedComponentIn x.2⟩)).symm
  let Θ : M → ∀ a b : M, Path a b → K := fun x =>
    if x ∈ comp p then Ψp else if h : x ∈ C.surfaceᶜ then Ψ (rep ⟨x, h⟩) else fun _ _ _ => 1
  have hΘeq : ∀ x y, y ∈ comp x → Θ y = Θ x := fun x y hy => by
    have hxT : x ∈ C.surfaceᶜ := connectedComponentIn_nonempty_iff.1 ⟨y, hy⟩
    have hyT : y ∈ C.surfaceᶜ := connectedComponentIn_subset _ _ hy
    have hxy : comp x = comp y := connectedComponentIn_eq hy
    by_cases hx : x ∈ comp p
    · have : y ∈ comp p := (show comp p = comp x from connectedComponentIn_eq hx) ▸ hy
      simp only [Θ, if_pos hx, if_pos this]
    · have hy' : y ∉ comp p := fun h => hx ((show comp p = comp x from
        (connectedComponentIn_eq h).trans hxy.symm).symm ▸ mem_connectedComponentIn hxT)
      simp only [Θ, if_neg hx, if_neg hy', dif_pos hxT, dif_pos hyT]
      congr 1
      exact Subtype.ext (congrArg R (Subtype.ext hxy.symm))
  have hΘ : ∀ x ∈ C.surfaceᶜ, IsCocycleOn (comp x) (Θ x) := fun x hx => by
    by_cases h : x ∈ comp p
    · simp only [Θ, if_pos h]
      rw [show comp x = comp p from (connectedComponentIn_eq h).symm]
      exact hΨp
    · simp only [Θ, if_neg h, dif_pos hx]
      exact hrep ⟨x, hx⟩ ▸ hΨ _
  let Φ : ∀ a b : M, Path a b → K := fun a b q => Θ a a b q
  have hΦ : IsCocycleOn C.surfaceᶜ Φ := by
    refine ⟨fun {a b c} q q' hq hq' => ?_, fun {a b} q q' hq hq' h => ?_⟩
    · have ha : a ∈ C.surfaceᶜ := by simpa using hq 0
      have hqa := mem_component_of_path q hq
      have hb : b ∈ comp a := by simpa using hqa 1
      show Θ a a c _ = Θ a a b q * Θ b b c q'
      rw [hΘeq a b hb]
      exact (hΘ a ha).1 q q' hqa fun t => (show comp b = comp a from
        (connectedComponentIn_eq hb).symm) ▸ mem_component_of_path q' hq' t
    · exact (hΘ a (by simpa using hq 0)).2 q q' _ _ (homotopic_subtypeMk_component hq hq' h
        (mem_component_of_path q hq) (mem_component_of_path q' hq'))
  have hΦcomp : ∀ {U : Set M} {x : M}, U = comp x → x ∈ C.surfaceᶜ → ∀ {a b : M}
      (q : Path a b), (∀ t, q t ∈ U) → Φ _ _ q = Θ x a b q := fun {U x} hU hx {a b} q hq => by
    show Θ a a b q = _
    rw [hΘeq x a (hU ▸ by simpa using hq 0)]
  -- pushed to a side the set acts through an injection
  have hside : ∀ (s : C.surface) (a : ℝ), a ≠ 0 →
      ∃ (u : K) (hs : (s : M) ∈ connectedComponentIn C.surface s)
        (α : FundamentalGroup (connectedComponentIn C.surface s) ⟨(s : M), hs⟩ →* Γ),
        Injective α ∧ ∀ l : Path s s, Φ _ _ (l.map (level C a).continuous) = u⁻¹ *
          (L (α (FundamentalGroup.fromPath (qmk ((l.map continuous_subtype_val).subtypeMk
            (mem_component_of_path (l.map continuous_subtype_val) fun t => (l t).2))))))⁻¹ *
            u := by
    intro s a ha
    have hs : (s : M) ∈ connectedComponentIn C.surface s := mem_connectedComponentIn s.2
    have hzT : C.collar (s, a) ∈ C.surfaceᶜ := level_mem_compl C ha s
    by_cases hz : C.collar (s, a) ∈ comp p
    · have hU : comp (C.collar (s, a)) = comp p := (connectedComponentIn_eq hz).symm
      have hj := (hpc p hpT).joinedIn p hp _ hz
      obtain ⟨φ, hφ, hval⟩ := exists_sideHom C s ha hU hp hj.somePath hj.somePath_mem hs
      refine ⟨Φ _ _ hj.somePath, hs, ((MonoidHom.inl G _).comp f).comp φ,
        fun g g' h => hinj _ hs _ φ hφ (congrArg Prod.fst h), fun l => hval Φ
          (hΦ.mono (connectedComponentIn_subset _ _)) ρp (fun l hl => ?_) l⟩
      refine (hΦcomp rfl hpT l hl).trans ?_
      rw [show Θ p = Ψp from if_pos hp]
      exact hΨpl l hl
    · set x := rep ⟨_, hzT⟩
      have hU : comp (C.collar (s, a)) = comp x := (hrep ⟨_, hzT⟩).symm
      have hxz := hU.subset (mem_connectedComponentIn hzT)
      have hj := (hpc x x.2).joinedIn x (mem_connectedComponentIn x.2) _ hxz
      obtain ⟨φ, hφ, hval⟩ := exists_sideHom C s ha hU (mem_connectedComponentIn x.2)
        hj.somePath hj.somePath_mem hs
      refine ⟨Φ _ _ hj.somePath, hs,
        ((MonoidHom.inr G _).comp (Monoid.CoprodI.of (M := Hx) (i := x))).comp φ,
        fun g g' h => ?_, fun l => hval Φ (hΦ.mono (connectedComponentIn_subset _ _)) (ρ x)
          (fun l hl => ?_) l⟩
      · have h' := Monoid.CoprodI.of_injective x (congrArg Prod.snd h)
        have h'' := DFunLike.congr_fun hφ g
        have h3 := DFunLike.congr_fun hφ g'
        simp only [MonoidHom.comp_apply] at h'' h3
        rw [h'] at h''
        exact (IsPi1Injective.connectedComponentIn hTi (s : M)) ⟨s, hs⟩
          (pull_injective _ (h''.symm.trans h3))
      · refine (hΦcomp hU.symm hzT l hl).trans ?_
        simp only [Θ, if_neg hz, dif_pos hzT]
        exact hΨl x l hl
  -- the gauge between the two sides
  have hlevel : ∀ (a : ℝ), a ≠ 0 → ∀ {x y : C.surface} (γ : Path x y) (t : I),
      γ.map (level C a).continuous t ∈ C.surfaceᶜ := fun a ha _ _ γ t => level_mem_compl C ha _
  have h1 : (1 : ℝ) ≠ 0 := one_ne_zero
  have hm1 : (-1 : ℝ) ≠ 0 := by norm_num
  obtain ⟨θ, hθ⟩ := exists_gauge
    (fun x y (γ : Path x y) => Φ _ _ (γ.map (level C 1).continuous))
    (fun x y (γ : Path x y) => Φ _ _ (γ.map (level C (-1)).continuous))
    (fun γ γ' => by rw [Path.map_trans]; exact hΦ.1 _ _ (hlevel 1 h1 γ) (hlevel 1 h1 γ'))
    (fun γ γ' => by rw [Path.map_trans]; exact hΦ.1 _ _ (hlevel _ hm1 γ) (hlevel _ hm1 γ'))
    (fun γ => hΦ.symm _ (hlevel 1 h1 γ)) (fun γ => hΦ.symm _ (hlevel _ hm1 γ))
    fun s => by
      obtain ⟨u, hs, α, hα, hu⟩ := hside s 1 h1
      obtain ⟨v, _, β, hβ, hv⟩ := hside s (-1) hm1
      obtain ⟨η, hη⟩ := hconj α β hα hβ
      refine ⟨u⁻¹ * η⁻¹ * v, fun l => ?_⟩
      simp only [hu, hv]
      rw [show ∀ e, L (β e) = η * L (α e) * η⁻¹ from fun e => eq_mul_inv_of_mul_eq (hη e).symm]
      group
  -- the collar
  have hcut : C.surfaceᶜᶜ = C.collar '' {z : C.surface × ℝ | z.2 = 0} := by
    rw [compl_compl]
    refine Subset.antisymm (fun x hx => ⟨(⟨x, hx⟩, 0), rfl, C.collar_zero _⟩) ?_
    rintro _ ⟨⟨s, t⟩, ht, rfl⟩
    exact C.collar_mem_surface_iff.2 ht
  obtain ⟨Ω, hΩT, -, hΩm, hΩh⟩ := exists_extension_of_collar C.isOpenEmbedding hTo hcut hΦ
    (τ := θ) fun β => ((congr_of_forall_eq Φ _ _ fun _ => rfl).trans (hθ β)).trans
      (congrArg (fun c => (θ _)⁻¹ * c * θ _) (congr_of_forall_eq Φ _ _ fun _ => rfl))
  obtain ⟨F, hF⟩ := exists_monoidHom_of_mul Ω hΩm hΩh p
  refine ⟨K, inferInstance, L.comp (MonoidHom.inl G _), F,
    hL.comp fun g g' h => congrArg Prod.fst h, MonoidHom.ext fun γ => ?_, fun hne => ?_⟩
  · induction γ using Quotient.ind with | _ l => ?_
    show F (FundamentalGroup.fromPath (qmk (l.map continuous_subtype_val))) = _
    rw [hF, hΩT (l.map continuous_subtype_val)
        (fun t => connectedComponentIn_subset _ _ (l t).2),
      hΦcomp rfl hpT (l.map continuous_subtype_val) (fun t => (l t).2)]
    rw [show Θ p = Ψp from if_pos hp, hΨpl _ fun t => (l t).2, inv_inv]
    rfl
  · obtain ⟨s, a, ha, hz⟩ := exists_collar_mem C hne hpT
    have hj := (hpc p hpT).joinedIn p hp _ hz
    obtain ⟨φ, hφ, -⟩ := exists_sideHom C s ha (connectedComponentIn_eq hz).symm hp hj.somePath
      hj.somePath_mem (mem_connectedComponentIn s.2)
    exact ⟨s, mem_connectedComponentIn s.2, _, φ, hφ⟩

end TwoSidedCut

/-- **The extension over a surface.** In a compact connected 3-manifold a homomorphism of the
group of a component of the complement of a smooth two-sided π₁-injective surface that keeps the
groups of the components beside it extends to the group of the manifold, into a larger group. -/
theorem exists_extension_of_isPi1Injective {M G : Type} [TopologicalSpace M] [T2Space M]
    [CompactSpace M] [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
    [PreconnectedSpace M] [Group G] {T : Set M} (hT : IsSmoothTwoSidedSurface T)
    (hTi : IsPi1Injective T) (p : M) (hp : p ∈ connectedComponentIn Tᶜ p)
    (f : FundamentalGroup (connectedComponentIn Tᶜ p) ⟨p, hp⟩ →* G)
    (hinj : ∀ (z : M) (hz : z ∈ connectedComponentIn T z) (q : Path.Homotopic.Quotient p z)
      (φ : FundamentalGroup (connectedComponentIn T z) ⟨z, hz⟩ →*
        FundamentalGroup (connectedComponentIn Tᶜ p) ⟨p, hp⟩),
      (FundamentalGroup.map ⟨Subtype.val, continuous_subtype_val⟩ ⟨p, hp⟩).comp φ =
        (Compress.pull q).comp
          (FundamentalGroup.map ⟨Subtype.val, continuous_subtype_val⟩ ⟨z, hz⟩) →
      Injective (f.comp φ)) :
    ∃ (G' : Type) (_ : Group G') (i : G →* G') (F : FundamentalGroup M p →* G'), Injective i ∧
      F.comp (FundamentalGroup.map ⟨Subtype.val, continuous_subtype_val⟩ ⟨p, hp⟩) = i.comp f ∧
      (T.Nonempty → ∃ (z : M) (hz : z ∈ connectedComponentIn T z)
        (q : Path.Homotopic.Quotient p z)
        (φ : FundamentalGroup (connectedComponentIn T z) ⟨z, hz⟩ →*
          FundamentalGroup (connectedComponentIn Tᶜ p) ⟨p, hp⟩),
        (FundamentalGroup.map ⟨Subtype.val, continuous_subtype_val⟩ ⟨p, hp⟩).comp φ =
          (Compress.pull q).comp
            (FundamentalGroup.map ⟨Subtype.val, continuous_subtype_val⟩ ⟨z, hz⟩)) := by
  obtain ⟨c, hc, hc0⟩ := hT.isTwoSided
  let h := (orderIsoIooNegOneOne ℝ).toHomeomorph
  let C : Canon.TwoSidedCut M :=
    { surface := T
      collar := fun z => c (z.1, h z.2)
      isCompact := hT.1.isCompact
      isOpenEmbedding := hc.comp (IsOpenEmbedding.id.prodMap h.isOpenEmbedding)
      collar_zero := fun s => by
        rw [show h 0 = ⟨0, by simp⟩ from
          Subtype.ext (by simp [h, orderIsoIooNegOneOne, Set.codRestrict])]
        exact hc0 s }
  have : LocallyPathConnectedSpace M :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanHalfSpace 3) M
  exact TwoSidedCut.exists_extension C hTi p hp f hinj

end CyclicSurgery

end
