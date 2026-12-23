/-
The surface of a layered setting as the standard surface with its two systems.
-/
import Canon.Bridge.Proofs.Skein.GenusTwo.RingCrossing
import Canon.Bridge.Proofs.WRT.SO3Form.SplittingCollar
import Canon.Gauge.AsymptoticExpansion.Proofs.Semiclassical.Surgery.Splitting
import Canon.Trisection.Proofs.Standard.Matching

/-!
# The model of two dual systems

Maximal cut systems with dual families are carried onto one another by orientation-preserving
diffeomorphisms.  So an orientation-preserving diffeomorphism of the standard surface onto the
surface of a layered setting carries the curve across each hole onto the lower curve of the same
number and the circle of the upper sheet round the hole onto the upper one.  As the lower curves
bound discs in the lower side, it extends over that side of the sphere along the standard collar.

## Main results

* `ConjectureProofs.Semiclassical.exists_diffeomorph_dualSystems`: dual systems;
* `ConjectureProofs.Semiclassical.exists_systemExtension`: the extension of a model;
* `ConjectureProofs.Semiclassical.exists_systemModel`: the model of a setting, with its
  extension over the lower side.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace ConjectureProofs.Semiclassical

open Canon Canon.StandardSurface Canon.HandlebodyProfile Canon.RegularFunction

/-- **Dual systems.**  A maximal cut system with a family dual to it is carried to any other by
an orientation-preserving diffeomorphism. -/
theorem exists_diffeomorph_dualSystems {g : ℕ} {S S' : ClosedOrientedManifold 2}
    [ConnectedSpace S.carrier] [ConnectedSpace S'.carrier] (v : CutVertex g S.carrier)
    {x : Fin g → SimpleClosedCurve (𝓡 2) S.carrier} (v' : CutVertex g S'.carrier)
    {x' : Fin g → SimpleClosedCurve (𝓡 2) S'.carrier} (hx : ∀ i, (x i).MeetsOnce (v.curve i))
    (hxd : ∀ i j, i ≠ j → Disjoint (x i).range (v.curve j).range)
    (hxx : Pairwise fun i j => Disjoint (x i).range (x j).range)
    (hx' : ∀ i, (x' i).MeetsOnce (v'.curve i))
    (hx'd : ∀ i j, i ≠ j → Disjoint (x' i).range (v'.curve j).range)
    (hx'x' : Pairwise fun i j => Disjoint (x' i).range (x' j).range) :
    ∃ e : S.carrier ≃ₘ⟮𝓡 2, 𝓡 2⟯ S'.carrier,
      IsOrientationPreserving S.orientation S'.orientation e ∧
        (∀ i, e '' (v.curve i).range = (v'.curve i).range) ∧
        ∀ i, e '' (x i).range = (x' i).range := by
  obtain ⟨φ, hφ, hφv⟩ := CutVertex.exists_diffeomorph_image_eq v v'
  obtain ⟨ψ, hψ, hψv, hψx⟩ := HandleCalculus.Standard.exists_carriedDuals S'.orientation
    (s := Finset.univ) (y := v'.curve) (x := fun i => (x i).mapDiffeomorph φ) (x' := x')
    v'.isCutSystem.1
    (fun i _ => (hx i).of_image φ (SimpleClosedCurve.range_mapDiffeomorph _ _) (hφv i).symm)
    (fun i _ j hj => by
      rw [SimpleClosedCurve.range_mapDiffeomorph, ← hφv j]
      exact disjoint_image_of_injective φ.injective (hxd i j hj.symm))
    (fun i _ j _ hij => by
      show Disjoint _ _
      rw [SimpleClosedCurve.range_mapDiffeomorph, SimpleClosedCurve.range_mapDiffeomorph]
      exact disjoint_image_of_injective φ.injective (hxx hij))
    (fun i _ => hx' i) (fun i _ j hj => hx'd i j hj.symm) fun i _ j _ hij => hx'x' hij
  refine ⟨φ.trans ψ, hψ.comp hφ (ψ.mdifferentiable (by simp)) (φ.mdifferentiable (by simp)),
    fun i => ?_, fun i => ?_⟩
  · rw [Diffeomorph.coe_trans, image_comp, hφv, hψv]
  · rw [Diffeomorph.coe_trans, image_comp, ← SimpleClosedCurve.range_mapDiffeomorph,
      hψx i (Finset.mem_univ i)]

/-- The circle of the upper sheet round one hole, half way to the inner radius. -/
private theorem range_ring {g : ℕ} (k : Fin g) :
    ((isAnnularBand_twistRing (Nat.lt_add_one (k : ℕ)) k.isLt).parallel (-(1 / 2))).range =
      {p | 0 < incl p 2 ∧ sqDist k ((k : ℕ) + 1) (plane p) =
        innerRadius k ((k : ℕ) + 1) ^ 2} := by
  rw [range_parallel_twistRing (Nat.lt_add_one _) k.isLt, (twistRadius_half _ _).2]

/-- **The extension of a model.**  An orientation-preserving diffeomorphism of the standard surface
that carries the curves across the holes to the lower system extends to an orientation-preserving
diffeomorphism of the standard handlebody onto the lower side along the collars. -/
theorem exists_systemExtension {g : ℕ} (s : LayeredSetting g)
    {Ψ : HandlebodyProfile.Surface g ≃ₘ⟮𝓡 2, 𝓡 2⟯ s.surface.carrier}
    (hΨ : IsOrientationPreserving (StandardCollar.orientation g) s.surface.orientation Ψ)
    (hlow : ∀ k : Fin g, Ψ '' (arcCurve g true k.isLt).range = (s.low.curve k).range) :
    ∃ (e : standardHandlebodyUnion [g] ≃ₘ⟮𝓡 3, 𝓡 3⟯ (settingSplitting s).lower)
      (a₀ : openUnitInterval),
      IsOrientationPreserving (standardHandlebodyOrientation [g])
          (settingSplitting s).lowerOrientation.toOther e ∧
        ∀ q : HandlebodyProfile.Surface g × openUnitInterval, a₀ < q.2 →
          (e (StandardCollar.collar g q) : SphereThree) =
            (settingSplitting s).bicollar (Ψ q.1, -2 * (1 - (q.2 : ℝ))) := by
  have := s.connectedSpace
  obtain ⟨x, hxarc, hxdisc⟩ := exists_arcVertex g
  have hV := (isSideCollar_sphereSide s)
  have hdisc : ∀ i, ∃ D : ℂ → SphereThree, ContinuousOn D (Metric.closedBall 0 1) ∧
      (∀ w ∈ Metric.closedBall (0 : ℂ) 1,
        D w ∈ closure ((settingSplitting s).lower : Set SphereThree)) ∧
      ∀ t : ℝ, D (Complex.exp (2 * Real.pi * Complex.I * t)) =
        (settingSplitting s).bicollar (Ψ (x.curve i t), 0) := fun i => by
    obtain ⟨d, hd1, hd2, hd3, hd4, hd5⟩ :=
      LayeredSetting.boundsSmoothDiscIn_toSphereThree (s.boundsDiscIn_low i)
      (image_lowSide_subset s)
    exact hV.exists_coreDisc s.surface.orientation ((x.curve i).mapDiffeomorph Ψ)
      ⟨d, hd1, hd2, hd3, by
        refine hd4.trans ((image_comp _ _ _).symm.trans ?_)
        exact congrArg _ ((SimpleClosedCurve.range_mapDiffeomorph _ _).trans
          ((congrArg (fun c => Ψ '' SimpleClosedCurve.range c) (hxarc i)).trans
            (hlow i))).symm, hd5⟩
  obtain ⟨e, a₀, hval⟩ := (settingSplitting s).exists_extension_collar Ψ x hxdisc hdisc
  exact ⟨e, a₀, ((settingSplitting s).isOrientationPreserving_iff_of_collar hval).2
    (by rwa [Manifold.Orientation.toOther_ofOther]), hval⟩

/-- **The model of a setting.**  An orientation-preserving diffeomorphism of the standard surface
onto the surface of the setting carries the curves across the holes to the lower system and the
circles round single holes to the upper one, and extends to an orientation-preserving
diffeomorphism of the standard handlebody onto the lower side along the collars. -/
theorem exists_systemModel {g : ℕ} (s : LayeredSetting g) :
    ∃ (Ψ : HandlebodyProfile.Surface g ≃ₘ⟮𝓡 2, 𝓡 2⟯ s.surface.carrier)
      (e : standardHandlebodyUnion [g] ≃ₘ⟮𝓡 3, 𝓡 3⟯ (settingSplitting s).lower)
      (a₀ : openUnitInterval),
      IsOrientationPreserving (StandardCollar.orientation g) s.surface.orientation Ψ ∧
        IsOrientationPreserving (standardHandlebodyOrientation [g])
          (settingSplitting s).lowerOrientation.toOther e ∧
        (∀ q : HandlebodyProfile.Surface g × openUnitInterval, a₀ < q.2 →
          (e (StandardCollar.collar g q) : SphereThree) =
            (settingSplitting s).bicollar (Ψ q.1, -2 * (1 - (q.2 : ℝ)))) ∧
        (∀ k : Fin g, Ψ '' (arcCurve g true k.isLt).range = (s.low.curve k).range) ∧
        ∀ k : Fin g, Ψ '' {p | 0 < incl p 2 ∧ sqDist k ((k : ℕ) + 1) (plane p) =
          innerRadius k ((k : ℕ) + 1) ^ 2} = (s.high.curve k).range := by
  have := s.connectedSpace
  have : ConnectedSpace (HandlebodyProfile.Surface g) :=
    (StandardSurface.isSurfaceOfType g).connectedSpace
  have : ConnectedSpace (StandardCollar.surface g).carrier :=
    (StandardSurface.isSurfaceOfType g).connectedSpace
  obtain ⟨x, hxarc, hxdisc⟩ := exists_arcVertex g
  set b : Fin g → SimpleClosedCurve (𝓡 2) (HandlebodyProfile.Surface g) :=
    fun k => (isAnnularBand_twistRing (Nat.lt_add_one (k : ℕ)) k.isLt).parallel (-(1 / 2))
  have hne : ∀ {i j : Fin g}, i ≠ j → (i : ℕ) < j ∨ (j : ℕ) < i := fun h =>
    lt_or_gt_of_ne (Fin.val_ne_of_ne h)
  have hba : ∀ i, (b i).MeetsOnce (x.curve i) := fun i => hxarc i ▸
    crossing_parallel_arcCurve (Nat.lt_add_one (i : ℕ)) i.isLt _ le_rfl (Nat.lt_add_one _)
  have hbad : ∀ i j, i ≠ j → Disjoint (b i).range (x.curve j).range := fun i j hij => hxarc j ▸
    disjoint_parallel_arcCurve (Nat.lt_add_one (i : ℕ)) i.isLt _ j.isLt
      (by rcases hne hij with h | h <;> omega) true
  have hbb : Pairwise fun i j => Disjoint (b i).range (b j).range := fun i j hij => by
    suffices key : ∀ i j : Fin g, (i : ℕ) < j → Disjoint (b i).range (b j).range from
      (hne hij).elim (key i j) fun h => (key j i h).symm
    intro i j h
    refine disjoint_left.2 fun p hp hq => ?_
    simp only [b, range_ring, mem_ofPred_eq] at hp hq
    have e1 := hp.2
    have e2 := hq.2
    simp only [sqDist, innerRadius, centreBetween] at e1 e2
    push_cast at e1 e2
    have : ((i : ℕ) : ℝ) + 1 ≤ (j : ℕ) := by exact_mod_cast h
    set u : ℝ := ((i : ℕ) : ℝ)
    set w : ℝ := ((j : ℕ) : ℝ)
    nlinarith [sq_nonneg ((plane p).2),
      sq_nonneg (((plane p).1 - 3 * (u + 1)) + ((plane p).1 - 3 * (w + 1))),
      mul_le_mul (show (1 : ℝ) ≤ w - u by linarith) (show (1 : ℝ) ≤ w - u by linarith)
        zero_le_one (by linarith)]
  obtain ⟨Ψ, hΨ, hlow, hhigh⟩ := exists_diffeomorph_dualSystems
    (S := StandardCollar.surface g) (x := b) (x' := s.high.curve) x s.low hba hbad hbb
    (fun i => ⟨(s.meetsOnce i).1.symm, inter_comm (s.low.curve i).range _ ▸ (s.meetsOnce i).2⟩)
    (fun i j hij => (s.disjoint j i hij.symm).symm) s.high.isCutSystem.1
  obtain ⟨e, a₀, he, hval⟩ :=
    exists_systemExtension s hΨ fun k => hxarc k ▸ hlow k
  exact ⟨Ψ, e, a₀, hΨ, he, hval, fun k => hxarc k ▸ hlow k, fun k => (range_ring k).symm ▸ hhigh k⟩

end ConjectureProofs.Semiclassical

end
