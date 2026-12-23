/-
Homomorphisms of the two pieces of a split manifold that kill the relation of a slope extend to
the filling along it.
-/
import Canon.Bridge.Proofs.Manifold.DehnFilling
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.TowerFrame.Data
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.TowerFrame.LocalCones
import Canon.Lemmas.FundamentalGroup.VanKampenClosed
import Canon.Lemmas.TopManifold.LocalConnectivity
import Canon.Other.Proofs.Lemmas.Manifold.PeripheralRigid.SurfaceTree

/-!
# The group of a filling over the frame of a split

The groups of the two pieces of a flat split receive the group of the surface, the circles and
the strands.  Homomorphisms of the two of them that agree on the surface extend to the manifold,
and when moreover the power of the product of the strands by the distance and the power of the
first circle by the other exponent of a slope cancel, to the filling along that slope.

## Main results

* `CyclicSurgery.exists_hom_of_killsLoopsThrough`: homomorphisms out of a filling.
* `CyclicSurgery.Split.exists_hom_manifold`: the two pieces.
* `CyclicSurgery.Split.killsLoopsThrough_slope`: the meridian dies when its periods do.
-/

open Set Topology Real
open scoped unitInterval
open Path.Homotopic.Quotient renaming mk → qmk
open Manifold3.CyclicSurgery (Tower.strandWord)

noncomputable section

namespace CyclicSurgery

/-- Homomorphisms carry products along strands. -/
theorem map_strandWord_of_eq {H K : Type*} [Group H] [Group K] (f : H →* K) {p q : ℕ → H}
    {p' q' : ℕ → K} : ∀ n, (∀ i < n, f (p i) = p' i) → (∀ i < n, f (q i) = q' i) →
      f (Tower.strandWord p q n) = Tower.strandWord p' q' n
  | 0, _, _ => map_one f
  | n + 1, hp, hq => by
    show f (_ * _ * _) = _ * _ * _
    rw [map_mul, map_mul, hp n n.lt_succ_self, hq n n.lt_succ_self,
      map_strandWord_of_eq f n (fun i hi => hp i (by omega)) fun i hi => hq i (by omega)]

/-- **Homomorphisms out of a filling.** A homomorphism of the group of a manifold that kills the
loops through a curve of an embedded torus factors through the group of the filling along it. -/
theorem exists_hom_of_killsLoopsThrough {M : Type*} [TopologicalSpace M] [PathConnectedSpace M]
    {W : Type*} [TopologicalSpace W] (τ : C(Circle × Circle, M)) (hτ : IsEmbedding τ) {a b : ℤ}
    (hab : IsCoprime a b)
    (hW : Manifold3.IsDehnFilling M (fun _ : Unit => range τ) (fun _ u => τ (u ^ a, u ^ b)) W)
    {j : M → W} {g : Unit → Metric.closedBall (0 : ℂ) 1 × Circle → W}
    (hg : Manifold3.IsDehnFillingGluing j g (fun _ : Unit => range τ)
      (fun _ u => τ (u ^ a, u ^ b))) {G : Type*} [Group G] (m : M)
    (ψ : FundamentalGroup M m →* G)
    (hψ : Canon.KillsLoopsThrough ψ ⟨fun u => τ (u ^ a, u ^ b), by fun_prop⟩) :
    ∃ Φ : FundamentalGroup W (j m) →* G,
      Φ.comp (FundamentalGroup.map ⟨j, hg.1.continuous⟩ m) = ψ := by
  have hM := hW.1
  have : T2Space M := hM.t2Space
  have : T2Space W := hg.t2Space
  have : LocallyPathConnectedSpace W :=
    hW.isTopologicalManifold_filling.locallyPathConnectedSpace
  have hf := hg.isDehnFillingBy (fun _ => hτ) (fun _ => rfl)
    (k := fun _ => Canon.torusCurve b a)
    (s := fun _ => Canon.Slope.ofCoprime b a hab.symm) (fun _ _ => rfl)
    fun _ => ⟨Canon.isNontrivialSimpleClosedCurve_range_torusCurve hab.symm, rfl⟩
  set ι := FundamentalGroup.map ⟨j, hg.1.continuous⟩ m
  have hker : ι.ker ≤ ψ.ker := by
    obtain ⟨Ψ, hΨ⟩ := hf.exists_perm_extending (hpq := hab.symm) rfl (ContinuousMap.id M) m ψ
      (fun x => by
        obtain ⟨V, hV, hl⟩ := smallLoops_of_nice (nice_of_isTopologicalManifold hM) x
        refine ⟨V, hV, fun c d l hlV => ?_⟩
        have h1 : qmk l = qmk (Path.refl c) :=
          Path.Homotopic.Quotient.eq.2 (hl c l (range_subset_iff.2 hlV))
        refine (congrArg (fun g => ψ (FundamentalGroup.fromPath g)) ?_).trans (map_one ψ)
        show qmk ((d.trans l).trans d.symm) = Path.Homotopic.Quotient.refl m
        rw [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_trans, h1]
        simp only [Path.Homotopic.Quotient.mk_refl, Path.Homotopic.Quotient.trans_refl,
          Path.Homotopic.Quotient.mk_symm]
        exact Path.Homotopic.Quotient.trans_symm (qmk d)) hψ
    intro γ hγ
    have h := hΨ γ
    rw [MonoidHom.mem_ker] at hγ ⊢
    rw [show FundamentalGroup.map (⟨j, hg.1.continuous⟩ : C(M, W)) m γ = 1 from hγ, map_one,
      show FundamentalGroup.map (ContinuousMap.id M) m γ = γ from
        Canon.fundamentalGroup_map_id γ] at h
    exact inv_eq_one.1 ((one_mul _).symm.trans (congrArg (fun e : Equiv.Perm G => e 1) h).symm)
  exact ⟨ι.liftOfSurjective (hf.surjective_map m) ⟨ψ, hker⟩, MonoidHom.liftOfRightInverse_comp ..⟩

end CyclicSurgery

namespace CyclicSurgery.Split

variable {M : Type*} [TopologicalSpace M] (S : Split M) [PathConnectedSpace S.surface]
  (x₀ : S.surface) {G : Type*} [Group G]

/-- The strand `2 * j + 1` in the first piece. -/
def strandOne (j : ℕ) : FundamentalGroup S.pieceOne (Set.inclusion inter_subset_left x₀) :=
  S.strand x₀ (inter_subset_left : S.surface ⊆ S.pieceOne) (2 * j + 1)
    (S.annulus_subset_pieceOne (odd_two_mul_add_one j))

/-- The strand `2 * j + 2` in the second piece. -/
def strandTwo (j : ℕ) : FundamentalGroup S.pieceTwo (Set.inclusion inter_subset_right x₀) :=
  S.strand x₀ (inter_subset_right : S.surface ⊆ S.pieceTwo) (2 * j + 2)
    (S.annulus_subset_pieceTwo (even_two.mul_right j |>.add even_two))

/-- The group of the surface in that of the first piece. -/
def surfaceHomOne :
    FundamentalGroup S.surface x₀ →*
      FundamentalGroup S.pieceOne (Set.inclusion inter_subset_left x₀) :=
  FundamentalGroup.map ⟨Set.inclusion inter_subset_left, continuous_inclusion _⟩ x₀

/-- The group of the surface in that of the second piece. -/
def surfaceHomTwo :
    FundamentalGroup S.surface x₀ →*
      FundamentalGroup S.pieceTwo (Set.inclusion inter_subset_right x₀) :=
  FundamentalGroup.map ⟨Set.inclusion inter_subset_right, continuous_inclusion _⟩ x₀

/-- The strands of the first piece take even circles to the next ones. -/
theorem conj_strandOne (j : ℕ) :
    S.strandOne x₀ j * S.surfaceHomOne x₀ (S.loop x₀ (2 * j)) * (S.strandOne x₀ j)⁻¹ =
      S.surfaceHomOne x₀ (S.loop x₀ (2 * j + 1)) :=
  S.strand_mul_loop_mul_inv x₀ inter_subset_left (2 * j) _

/-- The strands of the second piece take odd circles to the next ones. -/
theorem conj_strandTwo (j : ℕ) :
    S.strandTwo x₀ j * S.surfaceHomTwo x₀ (S.loop x₀ (2 * j + 1)) * (S.strandTwo x₀ j)⁻¹ =
      S.surfaceHomTwo x₀ (S.loop x₀ (2 * j + 2)) :=
  S.strand_mul_loop_mul_inv x₀ inter_subset_right (2 * j + 1) _

/-- The group of the first piece in that of the manifold. -/
def pieceHomOne :
    FundamentalGroup S.pieceOne (Set.inclusion inter_subset_left x₀) →*
      FundamentalGroup M (x₀ : M) :=
  FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(S.pieceOne, M))
    (Set.inclusion inter_subset_left x₀)

/-- The group of the second piece in that of the manifold. -/
def pieceHomTwo :
    FundamentalGroup S.pieceTwo (Set.inclusion inter_subset_right x₀) →*
      FundamentalGroup M (x₀ : M) :=
  FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(S.pieceTwo, M))
    (Set.inclusion inter_subset_right x₀)

/-- **The two pieces.** Homomorphisms of the groups of the two pieces of a flat split that agree
on the surface extend to the group of the manifold. -/
theorem exists_hom_manifold (hM : TopManifold.IsTopologicalManifold 3 M)
    (h₁ : IsPathConnected S.pieceOne) (h₂ : IsPathConnected S.pieceTwo)
    (hflat : ∀ n ∈ S.surface, n ∉ range S.collar →
      ∃ Φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 2) × ℝ), n ∈ Φ.source ∧
        ∀ y ∈ Φ.source, (y ∈ S.pieceOne ↔ 0 ≤ (Φ y).2) ∧ (y ∈ S.pieceTwo ↔ (Φ y).2 ≤ 0))
    (fp : FundamentalGroup S.pieceOne (Set.inclusion inter_subset_left x₀) →* G)
    (fm : FundamentalGroup S.pieceTwo (Set.inclusion inter_subset_right x₀) →* G)
    (hagree : ∀ d, fp (S.surfaceHomOne x₀ d) = fm (S.surfaceHomTwo x₀ d)) :
    ∃ ψ : FundamentalGroup M (x₀ : M) →* G,
      ψ.comp (S.pieceHomOne x₀) = fp ∧ ψ.comp (S.pieceHomTwo x₀) = fm :=
  FundamentalGroup.exists_monoidHom_of_isClosed_union S.isClosed_pieceOne S.isClosed_pieceTwo
    S.union_eq_univ h₁ h₂ (isPathConnected_iff_pathConnectedSpace.2 ‹_›)
    (nice_of_isTopologicalManifold hM) (fun _ hx => S.exists_meet_nhd hflat hx) x₀.2.1 x₀.2.2
    fp fm hagree

/-- The power of the product of the strands by the distance times a power of the first circle is
the slope, up to orientation, in the group of the manifold. -/
theorem strandWord_pow_mul_zpow (a b : ℤ) :
    Tower.strandWord (fun j => S.pieceHomOne x₀ (S.strandOne x₀ j))
        (fun j => S.pieceHomTwo x₀ (S.strandTwo x₀ j)) S.num ^ b.natAbs *
      S.pieceHomOne x₀ (S.surfaceHomOne x₀ (S.loop x₀ 0)) ^ (b.sign * a) =
      S.periodHom x₀ (.ofAdd (a, b)) ^ b.sign := by
  have hword : Tower.strandWord (fun j => S.pieceHomOne x₀ (S.strandOne x₀ j))
      (fun j => S.pieceHomTwo x₀ (S.strandTwo x₀ j)) S.num = S.periodHom x₀ (.ofAdd (0, 1)) := by
    rw [← S.globalClass_num]
    refine Eq.trans ?_ (S.map_strandWord x₀ (MonoidHom.id _) S.num)
    refine congrArg₂ (fun f g => Tower.strandWord f g S.num) (funext fun j => ?_)
      (funext fun j => ?_)
    · exact S.map_planeClass x₀ inter_subset_left _ _ fun _ hz =>
        S.annulus_subset_pieceOne (odd_two_mul_add_one j) (S.mapsTo_segment_strand _ hz)
    · exact S.map_planeClass x₀ inter_subset_right _ _ fun _ hz =>
        S.annulus_subset_pieceTwo (even_two.mul_right j |>.add even_two)
          (S.mapsTo_segment_strand _ hz)
  rw [hword, show S.pieceHomOne x₀ (S.surfaceHomOne x₀ (S.loop x₀ 0)) =
      S.periodHom x₀ (.ofAdd (1, 0)) from S.periodHom_fst x₀ inter_subset_left,
    ← map_pow (S.periodHom x₀), ← map_zpow (S.periodHom x₀), ← map_zpow (S.periodHom x₀),
    ← map_mul]
  congr 1
  apply Multiplicative.toAdd.injective
  simp

/-- The meridian of a filling is killed when its periods are. -/
theorem killsLoopsThrough_slope {ψ : FundamentalGroup M (x₀ : M) →* G} {a b : ℤ}
    (hψ : ψ (S.periodHom x₀ (.ofAdd (a, b))) = 1)
    (μ : C(Circle, M)) (hμ : ∀ u, μ u = S.torus (u ^ a, u ^ b)) :
    Canon.KillsLoopsThrough ψ μ := by
  have hO : (S.mark (0, 0) : M) = μ 1 := by simp [hμ, mark, plane, lattice]
  refine Canon.killsLoopsThrough_of_curve ψ μ
    (((PathConnectedSpace.somePath x₀ (S.mark (0, 0))).map continuous_subtype_val).cast rfl hO.symm) ?_
  -- the loop is the segment from the origin along the period
  have hper : ψ (S.globalClass x₀ (0, 0) ((0, 0) + (a, 2 * S.num * b))) = 1 := by
    have hsplit : S.globalClass x₀ (0, 0) ((0, 0) + (a, 2 * S.num * b)) =
        S.globalClass x₀ (0, 1) (0, 0) * S.periodHom x₀ (.ofAdd (a, b)) *
          S.globalClass x₀ (0, 0) (0, 1) := by
      rw [← S.globalClass_add x₀ (0, 1) (0, 0) a b]
      show _ = _ * S.globalClass x₀ (0, 1) ((0, 1) + (a, 2 * S.num * b)) * _
      rw [S.globalClass_mul, S.globalClass_mul]
    rw [hsplit, map_mul, map_mul, hψ, mul_one, ← map_mul, S.globalClass_mul,
      left_eq_mul.1 (S.globalClass_mul x₀ (0, 0) (0, 0) (0, 0)).symm, map_one]
  refine Eq.trans (congrArg ψ ?_) hper
  refine congrArg FundamentalGroup.fromPath (congrArg qmk (Path.ext (funext fun t => ?_)))
  have hloop : ∀ t : I, μ (Canon.circlePath t) =
      S.plane (Path.segment (lattice (0, 0)) (lattice ((0, 0) + (a, 2 * S.num * b))) t) := fun t => by
    rw [hμ, segment_apply_eq]
    show S.torus (Circle.exp (2 * π * t) ^ a, Circle.exp (2 * π * t) ^ b) = S.torus (_, _)
    rw [← Circle.exp_zsmul, ← Circle.exp_zsmul]
    have : (S.num : ℝ) ≠ 0 := Nat.cast_ne_zero.2 S.num_pos.ne'
    congr 3
    · simp [lattice]; ring
    · simp [lattice]; field_simp
  have hend : S.mark ((0, 0) + (a, 2 * S.num * b)) = S.mark (0, 0) := S.mark_add _ a b
  simp only [Path.map_coe, Function.comp_apply, Path.trans_apply, Path.symm_apply, Path.cast_coe]
  split_ifs
  · rfl
  · exact hloop _
  · rw [hend]
    rfl

end CyclicSurgery.Split

end
