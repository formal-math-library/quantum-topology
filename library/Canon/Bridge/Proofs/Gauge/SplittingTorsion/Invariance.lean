/-
Any two splittings of a manifold give one torsion.
-/
import Canon.Bridge.Proofs.Gauge.SplittingTorsion.Image
import Canon.Bridge.Proofs.Gauge.SplittingTorsion.Moves
import Canon.Bridge.Proofs.Gauge.SplittingTorsion.SameSplitting
import Canon.Bridge.Proofs.Gauge.SplittingTorsion.Stabilisation
import Canon.Bridge.Proofs.Manifold.Chartwise.DiffeomorphMarked
import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.Containing.Node
import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.MarkingExists

/-!
# Invariance of the torsion of a representation

Middle surfaces of flows are joined by homeomorphisms homotopic to the identity and standard
stabilisations, which keep the torsion of every representation.  An arbitrary splitting is the
image of a middle surface under a positive homeomorphism, and a diffeomorphism with the same map
of fundamental groups carries that surface to another middle surface.  So the torsion of a
representation of the group of a closed oriented three-manifold is the same on all its splittings.

* `Gauge.SplittingTorsion.torsion_eq_of_splittings`.
-/

open Set Topology Matrix FundamentalGroup Canon
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace Gauge.SplittingTorsion

namespace SplittingGenerators

variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {g : ℕ} {U V : Set M} (S : SplittingGenerators g U V) {n : Type} [Fintype n] [DecidableEq n]

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] in
/-- A representation moved along a path. -/
theorem torsion_comp_equivOfPath {x₀ x₁ : M}
    (ρ : FundamentalGroup M x₀ →* specialOrthogonalGroup n ℝ) (a : Path x₁ x₀)
    (q : Path x₁ (S.base : M)) :
    S.torsion (ρ.comp (fundamentalGroupMulEquivOfPath a).toMonoidHom) q =
      S.torsion ρ (a.symm.trans q) := by
  have h : S.matrixRep (ρ.comp (fundamentalGroupMulEquivOfPath a).toMonoidHom) q =
      S.matrixRep ρ (a.symm.trans q) := MonoidHom.ext fun x => by
    show (ρ (fundamentalGroupMulEquivOfPath a ((fundamentalGroupMulEquivOfPath q).symm x)) :
      Matrix n n ℝ) = (ρ ((fundamentalGroupMulEquivOfPath (a.symm.trans q)).symm x) : Matrix n n ℝ)
    congr 2
    rw [MulEquiv.eq_symm_apply, equivOfPath_trans, equivOfPath_symm, MulEquiv.symm_apply_apply,
      MulEquiv.apply_symm_apply]
  rw [torsion, torsion, h]

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] in
/-- The torsion on the image, for any base points and paths. -/
theorem torsion_image_eq (h : M ≃ₜ N) {y₀ : N} {x₁ : M}
    (ρ : FundamentalGroup N y₀ →* specialOrthogonalGroup n ℝ) (a : Path (h x₁) y₀)
    (q' : Path y₀ ((S.image h).base : N)) (q : Path x₁ (S.base : M)) :
    (S.image h).torsion ρ q' = S.torsion ((ρ.comp (fundamentalGroupMulEquivOfPath a).toMonoidHom).comp
      (FundamentalGroup.map (h : C(M, N)) x₁)) q := by
  exact ((S.image h).torsion_eq_of_path ρ _ q').trans
    (((S.image h).torsion_comp_equivOfPath ρ a (q.map h.continuous)).symm.trans
      (S.torsion_image h (ρ.comp (fundamentalGroupMulEquivOfPath a).toMonoidHom) q))

end SplittingGenerators

open SplittingGenerators

variable {M : ClosedOrientedManifold 3} {x₀ : M.carrier}
  (ρ : FundamentalGroup M.carrier x₀ →* specialOrthogonalGroup (Fin 3) ℝ)

/-- The torsion of `ρ` is `t` on all generators of a splitting. -/
def HasTorsion (t : ℝ) (g : ℕ) (U V : Set M.carrier) : Prop :=
  ∀ (S : SplittingGenerators g U V) (q : Path x₀ (S.base : M.carrier)), S.torsion ρ q = t

variable [ConnectedSpace M.carrier]

/-- A path from `x₀` to the base point of generators. -/
theorem nonempty_path (x y : M.carrier) : Nonempty (Path x y) := by
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) M.carrier
  have : PathConnectedSpace M.carrier := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  exact ⟨PathConnectedSpace.somePath x y⟩

omit [ConnectedSpace M.carrier] in
/-- Every splitting has generators, and one value on one system gives it on all. -/
theorem hasTorsion_iff {g : ℕ} {U V : Set M.carrier} (S : SplittingGenerators g U V)
    (q : Path x₀ (S.base : M.carrier)) {t : ℝ} :
    HasTorsion ρ t g U V ↔ S.torsion ρ q = t :=
  ⟨fun h => h S q, fun h S' q' =>
    (SplittingGenerators.torsion_eq ρ M.orientation S S' q q').trans h⟩

omit [ConnectedSpace M.carrier] in
theorem nonempty_generators {g : ℕ} {U V : Set M.carrier} (h : IsHeegaardSplitting g U V) :
    Nonempty (SplittingGenerators g U V) :=
  (CassonHeegaard.nonempty_heegaardMarking M.orientation h).map ofMarking

/-- A homeomorphism homotopic to the identity keeps the torsion. -/
theorem hasTorsion_image_iff (f : M.carrier ≃ₜ M.carrier)
    (hf : (⟨f, f.continuous⟩ : C(M.carrier, M.carrier)).Homotopic (ContinuousMap.id M.carrier))
    {g : ℕ} {U V : Set M.carrier} (h : IsHeegaardSplitting g U V) (t : ℝ) :
    HasTorsion ρ t g U V ↔ HasTorsion ρ t g (f '' U) (f '' V) := by
  obtain ⟨S⟩ := nonempty_generators h
  obtain ⟨q⟩ := nonempty_path x₀ (S.base : M.carrier)
  obtain ⟨q'⟩ := nonempty_path x₀ ((S.image f).base : M.carrier)
  obtain ⟨F⟩ := hf.symm
  let H : C(I × M.carrier, M.carrier) := F.toContinuousMap
  have h0 : ∀ z, H (0, z) = z := F.apply_zero
  have h1 : ∀ z, H (1, z) = f z := F.apply_one
  let a : Path (f x₀) x₀ := ((⟨H, h0, h1⟩ :
    (ContinuousMap.id M.carrier).Homotopy (f : C(M.carrier, M.carrier))).evalAt x₀).symm
  have hρ : (ρ.comp (fundamentalGroupMulEquivOfPath a).toMonoidHom).comp
      (FundamentalGroup.map (f : C(M.carrier, M.carrier)) x₀) = ρ := MonoidHom.ext fun z => by
    show ρ (fundamentalGroupMulEquivOfPath a
      (FundamentalGroup.map (f : C(M.carrier, M.carrier)) x₀ z)) = ρ z
    refine congrArg ρ ?_
    refine (equivOfPath_symm _ _).trans ((MulEquiv.symm_apply_eq _).2 ?_)
    exact CassonHeegaard.map_eq_equivOfPath_track H f h0 h1 x₀ z
  rw [hasTorsion_iff ρ S q, hasTorsion_iff ρ (S.image f) q',
    S.torsion_image_eq f ρ a q' q, hρ]

/-- A standard stabilisation keeps the torsion. -/
theorem hasTorsion_stabilisation_iff {g : ℕ} {U V U' V' : Set M.carrier}
    (h : IsHeegaardSplitting g U V) (h' : IsHeegaardSplitting (g + 1) U' V')
    (hs : CassonHeegaard.IsStabilisation U V U' V') (t : ℝ) :
    HasTorsion ρ t g U V ↔ HasTorsion ρ t (g + 1) U' V' := by
  obtain ⟨S, S', q₀, hS⟩ := exists_torsion_stabilise hs M.orientation h h'
  obtain ⟨q⟩ := nonempty_path x₀ (S'.base : M.carrier)
  rw [hasTorsion_iff ρ S (q.trans q₀), hasTorsion_iff ρ S' q, hS ρ q]

/-- The torsion is the same on all middle surfaces. -/
theorem hasTorsion_node_iff (N N' : SplittingNode M) (t : ℝ) :
    HasTorsion ρ t N.genus (closure N.middle.lowSide) N.middle.lowSideᶜ ↔
      HasTorsion ρ t N'.genus (closure N'.middle.lowSide) N'.middle.lowSideᶜ :=
  iff_of_homotopic_moves (Q := HasTorsion ρ t)
    (fun f hf _ _ _ h => hasTorsion_image_iff ρ f hf h t)
    (fun _ _ _ _ _ h h' hs => hasTorsion_stabilisation_iff ρ h h' hs t) N N'

/-- Any splitting has the torsion of some middle surface. -/
theorem exists_node_hasTorsion_iff {g : ℕ} {U V : Set M.carrier} (h : IsHeegaardSplitting g U V) :
    ∃ N : SplittingNode M, ∀ t, HasTorsion ρ t g U V ↔
      HasTorsion ρ t N.genus (closure N.middle.lowSide) N.middle.lowSideᶜ := by
  obtain ⟨N, φ, hφ, rfl, rfl, rfl⟩ := h.exists_node
  obtain ⟨Φ, hΦ, z, r, hr⟩ := exists_diffeomorph_marked M.orientation M.orientation φ
  refine ⟨N.map Φ (hΦ hφ), fun t => ?_⟩
  have hlow := N.lowSide_map (hΦ hφ)
  rw [N.genus_map (hΦ hφ), hlow, show closure (Φ '' N.middle.lowSide) =
      Φ.toHomeomorph '' closure N.middle.lowSide from (Φ.toHomeomorph.image_closure _).symm,
    show (Φ '' N.middle.lowSide)ᶜ = Φ.toHomeomorph '' N.middle.lowSideᶜ from
      (image_compl_eq Φ.toHomeomorph.bijective).symm]
  obtain ⟨S⟩ := nonempty_generators N.isHeegaardSplitting_lowSide
  obtain ⟨q⟩ := nonempty_path z (S.base : M.carrier)
  obtain ⟨a⟩ := nonempty_path (φ z) x₀
  obtain ⟨q₁⟩ := nonempty_path x₀ ((S.image φ).base : M.carrier)
  obtain ⟨q₂⟩ := nonempty_path x₀ ((S.image Φ.toHomeomorph).base : M.carrier)
  let b : Path (Φ.toHomeomorph z) x₀ := r.symm.trans a
  have hρ : ((ρ.comp (fundamentalGroupMulEquivOfPath a).toMonoidHom).comp
        (FundamentalGroup.map (φ : C(M.carrier, M.carrier)) z)) =
      (ρ.comp (fundamentalGroupMulEquivOfPath b).toMonoidHom).comp
        (FundamentalGroup.map (Φ.toHomeomorph : C(M.carrier, M.carrier)) z) :=
    MonoidHom.ext fun x => by
      show ρ (fundamentalGroupMulEquivOfPath a _) = ρ (fundamentalGroupMulEquivOfPath b _)
      refine congrArg ρ ?_
      refine Eq.trans ?_ (equivOfPath_trans r.symm a _).symm
      refine congrArg (fundamentalGroupMulEquivOfPath a) (Eq.trans ?_ (equivOfPath_symm r _).symm)
      refine (MulEquiv.eq_symm_apply _).2 ?_
      induction x using Path.Homotopic.Quotient.ind with | mk c =>
      show (Path.Homotopic.Quotient.mk r).symm.trans
        ((Path.Homotopic.Quotient.mk (c.map φ.continuous)).trans (.mk r)) =
          Path.Homotopic.Quotient.mk (c.map Φ.continuous)
      rw [← Path.Homotopic.Quotient.mk_trans (c.map φ.continuous),
        Path.Homotopic.Quotient.eq.2 (hr c), Path.Homotopic.Quotient.mk_trans,
        ← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
        Path.Homotopic.Quotient.refl_trans]
  rw [hasTorsion_iff ρ (S.image φ) q₁, hasTorsion_iff ρ (S.image Φ.toHomeomorph) q₂,
    S.torsion_image_eq φ ρ a q₁ q, S.torsion_image_eq Φ.toHomeomorph ρ b q₂ q, hρ]

/-- **Any two splittings, with any generators, give one torsion.** -/
theorem torsion_eq_of_splittings {g g' : ℕ} {U V U' V' : Set M.carrier}
    (S : SplittingGenerators g U V) (S' : SplittingGenerators g' U' V')
    (q : Path x₀ (S.base : M.carrier)) (q' : Path x₀ (S'.base : M.carrier)) :
    S'.torsion ρ q' = S.torsion ρ q := by
  obtain ⟨N, hN⟩ := exists_node_hasTorsion_iff ρ S.splitting
  obtain ⟨N', hN'⟩ := exists_node_hasTorsion_iff ρ S'.splitting
  exact ((hN' _).2 ((hasTorsion_node_iff ρ N N' _).1 ((hN _).1
    ((hasTorsion_iff ρ S q).2 rfl)))) S' q'

end Gauge.SplittingTorsion
