/-
Morita's core on the Johnson kernel of a closed surface.
-/
import Canon.Casson.Morita.Proofs.Core.ClosedFiltration
import Canon.Casson.Morita.Proofs.Core.TwistTransfer
import Canon.Casson.Morita.Proofs.Core.TwistType
import Canon.Casson.Morita.Proofs.JohnsonKernel.Reduction

/-!
# The closed half of Morita's theorem

A closed surface is a capped surface, so the separating twists generate the image of the normal
closure of the twists of the blocks, and a positive twist about a curve of type `(h, g - h)` is
the image of a conjugate of the `k`-th power of the twist of the first `h` handles, `k` not
depending on the curve.  The core of the closed surface then is `12 k h (g - h)` on it.

## Main results

* `FiniteTypeFoundations.MoritaCore.exists_twistValue`: the twists in the word model.
* `FiniteTypeFoundations.MoritaCore.separatingTwistSubgroup_eq_map`: the group they generate.
* `FiniteTypeFoundations.MoritaCore.closed_coreCassonInvariant`: the closed surface.
-/

open Set Function Metric Topology
open scoped Manifold ContDiff
open FundamentalGroup (circleLoop fromPath)
open Surface (IsOfType)

noncomputable section

namespace FiniteTypeFoundations.MoritaCore

open Surface.Johnson (wordStabilizer)

variable {g : ℕ}

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] [IsManifold (𝓡 2) ∞ X]
  {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] [T2Space S]
  {o : Manifold.Orientation (𝓡 2) X} {o' : Manifold.Orientation (𝓡∂ 2) S}
  {κ : QuantumRep.Capping S X 1} {c : C(Circle, S)} {hx : c 1 ∈ (𝓡∂ 2).boundary S}
  {hγ : ∀ t, circleLoop c t ∈ (𝓡∂ 2).boundary S}
  {E : FundamentalGroup S (c 1) ≃* FreeGroup (Fin g ⊕ Fin g)}
  {hE : E (fromPath (Path.Homotopic.Quotient.mk (circleLoop c))) = Surface.surfaceRelator g}
  {Φ : wordStabilizer g →* Surface.Mod o (∅ : Set X)}

/-- **The twists of the closed surface in the word model.** -/
theorem exists_twistValue (hg : 1 ≤ g) (hX : IsOfType X g 0 0) (hS : IsOfType S g 1 0)
    (hκ : o'.Preserves o κ.map) (hci : Injective c) (hcr : range c = (𝓡∂ 2).boundary S)
    (hcomp : ∀ (f : Surface.diffeoGroup o' (∅ : Set S)) (F : Surface.diffeoGroup o (∅ : Set X)),
      (∀ y, κ.map ((f : S ≃ₜ S) y) = (F : X ≃ₜ X) (κ.map y)) →
      Φ (frameHom o' hx E (circleLoop c) hγ hE (QuotientGroup.mk f)) = QuotientGroup.mk F) :
    ∃ k : ℤ, ∀ (C : Set X) (a : Surface.Mod o (∅ : Set X)),
      Surface.IsPositiveDehnTwist o ∅ C a →
      (∃ x ∈ C, ¬ IsPreconnected (connectedComponent x \ C)) →
      ∃ (q : wordStabilizer g) (h : ℕ) (hh : 0 + h ≤ g),
        a = Φ (q * blockTwist 0 h hh ^ k * q⁻¹) ∧
        ∀ n ≤ g, Surface.IsSeparatingCurveOfType C n (g - n) → h * (g - h) = n * (g - n) := by
  have := hS.compactSpace
  obtain ⟨k, hk⟩ := exists_handleTwist_of_separating (o := o') hS hg hx c rfl hci hcr E
    (circleLoop c) hγ (by simp) hE
  refine ⟨k, fun C a ha hsep => ?_⟩
  obtain ⟨w, c', f, F, hcc, hfF, hFa, hf, hsep'⟩ :=
    exists_restrict_separatingTwist hX hS hκ ha hsep
  obtain ⟨q, h, hh, u, hu, huc, hub, htype, hval⟩ := hk c' (QuotientGroup.mk f)⁻¹
    (show Surface.IsDehnTwist o' ∅ c' _ by rwa [inv_inv]) hsep'
  refine ⟨q, h, hh, ?_, fun n hn hC => ?_⟩
  · rw [← hval, map_inv, map_inv, hcomp f F hfF, hFa, inv_inv]
  have hκe := κ.isClosedEmbedding_map
  set D := planeDisc κ '' closedBall (0 : ℂ) 1
  have hcov : κ.map '' {x | 1 / 2 ≤ u x} ∪ (κ.map '' {x | u x ≤ 1 / 2} ∪ D) = univ := by
    refine eq_univ_of_forall fun y => ?_
    by_cases hr : y ∈ range κ.map
    · obtain ⟨x, rfl⟩ := hr
      exact (le_total (1 / 2) (u x)).imp (mem_image_of_mem _) fun h =>
        Or.inl (mem_image_of_mem _ h)
    · rw [range_map_eq, mem_compl_iff, not_not] at hr
      exact .inr (.inr (image_mono ball_subset_closedBall hr))
  have hmeet : κ.map '' {x | 1 / 2 ≤ u x} ∩ (κ.map '' {x | u x ≤ 1 / 2} ∪ D) = w '' C := by
    rw [← hcc, ← huc]
    refine Subset.antisymm ?_ (image_subset_iff.2 fun x (hx : u x = 1 / 2) =>
      ⟨mem_image_of_mem _ hx.ge, .inl (mem_image_of_mem _ hx.le)⟩)
    rintro _ ⟨⟨x, hx1, rfl⟩, ⟨x', hx2, hxx⟩ | ⟨z, hz, hzx⟩⟩
    · exact mem_image_of_mem _ (le_antisymm (κ.injective_map hxx ▸ hx2) hx1)
    · exact absurd hx1 (not_le.2 (hub x (mem_boundary_of_map_eq κ (le_antisymm
        (mem_closedBall_zero_iff.1 hz) ((planeDisc_mem_range_iff κ).1 ⟨x, hzx.symm⟩)) hzx.symm)))
  rcases genus_side_eq (hκe.isClosedMap _ (isClosed_le continuous_const hu))
    ((hκe.isClosedMap _ (isClosed_le hu continuous_const)).union ((isCompact_closedBall _ _).image
      (contMDiff_planeDisc κ).continuous).isClosed) hcov hmeet
    (htype.of_homeomorph (hκe.isEmbedding.homeomorphImage _))
    (isSeparatingCurveOfType_image w hC) with rfl | rfl
  · rfl
  · rw [Nat.sub_sub_self hn, mul_comm]

/-- **The separating twists generate the image of the twists of the blocks.** -/
theorem separatingTwistSubgroup_eq_map (hg : 2 ≤ g) (hX : IsOfType X g 0 0)
    (hS : IsOfType S g 1 0) (hκ : o'.Preserves o κ.map) (hci : Injective c)
    (hcr : range c = (𝓡∂ 2).boundary S)
    (hcomp : ∀ (f : Surface.diffeoGroup o' (∅ : Set S)) (F : Surface.diffeoGroup o (∅ : Set X)),
      (∀ y, κ.map ((f : S ≃ₜ S) y) = (F : X ≃ₜ X) (κ.map y)) →
      Φ (frameHom o' hx E (circleLoop c) hγ hE (QuotientGroup.mk f)) = QuotientGroup.mk F) :
    Surface.separatingTwistSubgroup o = (Subgroup.normalClosure (blockTwists g)).map Φ := by
  obtain ⟨k, hk⟩ := exists_twistValue (by omega) hX hS hκ hci hcr hcomp
  refine le_antisymm ((Subgroup.closure_le _).2 ?_) (Subgroup.map_le_iff_le_comap.2 ?_)
  · rintro a ⟨C, -, hsep, ha⟩
    obtain ⟨q, h, hh, rfl, -⟩ := hk C a ha hsep
    exact Subgroup.mem_map_of_mem Φ (Subgroup.Normal.conj_mem inferInstance _
      (Subgroup.zpow_mem _ (blockTwist_mem_normalClosure hh) k) q)
  have hN : ((Surface.separatingTwistSubgroup o).comap Φ).Normal :=
    (JohnsonKernel.normal_separatingTwistSubgroup o).comap Φ
  have hle : (Surface.separatingTwistSubgroup o').map
      (frameHom o' hx E (circleLoop c) hγ hE) ≤
        (Surface.separatingTwistSubgroup o).comap Φ := by
    refine Subgroup.map_le_iff_le_comap.2 ((Subgroup.closure_le _).2 ?_)
    rintro ψ ⟨C, -, hsep, hψ⟩
    obtain ⟨f, F, hf, hfF, hF⟩ := exists_extend_separatingTwist (o := o) hX hS hκ hψ hsep
    refine Subgroup.mem_comap.2 (Subgroup.mem_comap.2 (inv_mem_iff.1 ?_))
    rw [← map_inv, ← map_inv, ← hf, hcomp f F hfF]
    exact hF
  refine Subgroup.normalClosure_le_normal ?_
  rintro _ ⟨p, h, hph, rfl⟩
  induction p with
  | zero =>
    have e : h + (g - h) = g := by omega
    have := hle (JohnsonKernel.handleTwist_mem_map hS c hci hcr hx E hγ hE
      (bijective_frameHom hS hg hx c rfl hci hcr E _ hγ (by simp) hE).2 h (g - h) e)
    rwa [cast_handleTwist e] at this
  | succ p ih =>
    obtain ⟨q, hq⟩ := isConj_blockTwist hph
    have h' := hN.conj_mem _ (ih (by omega)) q⁻¹
    rw [← hq] at h'
    simpa [mul_assoc] using h'

omit [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
  [T2Space S] in
/-- **The closed half of Morita's theorem**, given that the automorphisms trivial modulo the
third term are products of conjugates of twists of blocks. -/
theorem closed_coreCassonInvariant (hg : 2 ≤ g)
    (hT : secondTrivial g ≤ Subgroup.normalClosure (blockTwists g))
    (o : Manifold.Orientation (𝓡 2) X) (hX : IsOfType X g 0 0) (x₀ : X) :
    (Surface.separatingTwistSubgroup o).Normal ∧
    (∃ f₀ : Surface.separatingTwistSubgroup o →* Multiplicative ℤ, f₀ ≠ 1 ∧
      (Surface.separatingTwistSubgroup o).conjInvariantHoms (Multiplicative ℤ) =
        Subgroup.zpowers f₀) ∧
    ∃ d₁ ∈ (Surface.separatingTwistSubgroup o).conjInvariantHoms (Multiplicative ℤ),
      (∀ f ∈ (Surface.separatingTwistSubgroup o).conjInvariantHoms (Multiplicative ℤ),
        ∃ m n : ℤ, m ≠ 0 ∧ f ^ m = d₁ ^ n) ∧
      (∃ C : ℤ, C ≠ 0 ∧ ∀ (h : ℕ) (c : Set X) (a : Surface.separatingTwistSubgroup o), h ≤ g →
        Surface.IsSeparatingCurveOfType c h (g - h) → Surface.IsPositiveDehnTwist o ∅ c a →
        Multiplicative.toAdd (d₁ a) = C * (h * (g - h) : ℕ)) ∧
      (∀ (f : Surface.separatingTwistSubgroup o →* Multiplicative ℤ) (C : ℚ),
        (∀ (h : ℕ) (c : Set X) (a : Surface.separatingTwistSubgroup o), h ≤ g →
          Surface.IsSeparatingCurveOfType c h (g - h) → Surface.IsPositiveDehnTwist o ∅ c a →
          ((Multiplicative.toAdd (f a) : ℤ) : ℚ) = C * (h * (g - h) : ℕ)) →
        ∃ m n : ℤ, m ≠ 0 ∧ f ^ m = d₁ ^ n) ∧
      Surface.outerJohnsonFiltration o x₀ 3 ≤ Surface.separatingTwistSubgroup o ∧
      (∃ a : Surface.separatingTwistSubgroup o,
        (a : Surface.Mod o (∅ : Set X)) ∈ Surface.outerJohnsonFiltration o x₀ 3 ∧ d₁ a ≠ 1) ∧
      (∀ a : Surface.separatingTwistSubgroup o,
        (a : Surface.Mod o (∅ : Set X)) ∈ (Surface.torelliGroup o).lowerCentralSeries 2 →
          d₁ a = 1) ∧
      (Surface.torelliGroup o).lowerCentralSeries 2 ≤ Surface.outerJohnsonFiltration o x₀ 3 ∧
      ((Surface.torelliGroup o).lowerCentralSeries 2).relIndex
        (Surface.outerJohnsonFiltration o x₀ 3) = 0 := by
  have := hX.connectedSpace
  have := hX.pathConnectedSpace
  obtain ⟨S, _, _, _, o', κ, hS, hκ⟩ := exists_capping_of_closed hX o
  have := hS.t2Space
  obtain ⟨c, hx, hγ, E, hE, η, Φ, hci, hcr, hηs, hηk, hΦ, hind, hΦker, hcomp⟩ :=
    exists_markingClasses_of_capping (o := o) hg hX hS hκ x₀
  obtain ⟨k, hk⟩ := exists_twistValue (by omega) hX hS hκ hci hcr hcomp
  obtain ⟨hcyc, D, hD, hpow, hval, hM, hrest⟩ := exists_closedFiltration hg hηs hηk hΦ hind hΦker
    hT (separatingTwistSubgroup_eq_map hg hX hS hκ hci hcr hcomp)
  -- the power is not zero
  have hk0 : k ≠ 0 := by
    rintro rfl
    obtain ⟨f₀, hf₀, -⟩ := hcyc
    refine hf₀ (MonoidHom.ext fun a => ?_)
    have hbot : Surface.separatingTwistSubgroup o ≤ ⊥ := (Subgroup.closure_le _).2 (by
      rintro a ⟨C, -, hsep, ha⟩
      obtain ⟨q, h, hh, rfl, -⟩ := hk C a ha hsep
      simp)
    rw [show a = 1 from Subtype.ext (hbot a.2), map_one, MonoidHom.one_apply]
  have hDval : ∀ (n : ℕ) (C : Set X) (a : Surface.separatingTwistSubgroup o), n ≤ g →
      Surface.IsSeparatingCurveOfType C n (g - n) → Surface.IsPositiveDehnTwist o ∅ C a →
      (∃ x ∈ C, ¬ IsPreconnected (connectedComponent x \ C)) →
      Multiplicative.toAdd (D a) = 12 * k * (n * (g - n) : ℕ) := by
    intro n C a hn htype ha hsep
    obtain ⟨q, h, hh, hah, hmul⟩ := hk C a ha hsep
    rw [hval a q h hh k hah, ← hmul n hn htype, Nat.cast_mul, Nat.cast_sub (by omega)]
    ring
  have hsep : ∀ {n : ℕ} {C : Set X}, Surface.IsSeparatingCurveOfType C n (g - n) →
      ∃ x ∈ C, ¬ IsPreconnected (connectedComponent x \ C) := fun {n C} h => by
    refine exists_not_isPreconnected_iff.2 ⟨?_, not_isPreconnected_compl_of_type h⟩
    obtain ⟨⟨γ, -, rfl⟩, -⟩ := h
    exact range_nonempty γ
  refine ⟨JohnsonKernel.normal_separatingTwistSubgroup o, hcyc, D, hD, hpow,
    ⟨12 * k, mul_ne_zero (by norm_num) hk0, fun n C a hn htype ha =>
      hDval n C a hn htype ha (hsep htype)⟩, fun f C hf => ?_, hM, hrest⟩
  refine ⟨12 * k * C.den, C.num,
    mul_ne_zero (mul_ne_zero (by norm_num) hk0) (by exact_mod_cast C.den_ne_zero),
    MonoidHom.ext fun a => ?_⟩
  obtain ⟨a, ha⟩ := a
  refine Subgroup.closure_induction (p := fun x hx => (f ^ (12 * k * C.den)) ⟨x, hx⟩ =
    (D ^ C.num) ⟨x, hx⟩) (fun x hx => ?_) ?_ (fun x y hx hy h₁ h₂ => ?_) (fun x hx h₁ => ?_) ha
  · obtain ⟨c', -, hc', hpos⟩ := hx
    obtain ⟨n, hn, htype⟩ := exists_isSeparatingCurveOfType hX hpos hc'
    set a : Surface.separatingTwistSubgroup o := ⟨x, _⟩
    have h1 := hf n c' a hn htype hpos
    have h2 : Multiplicative.toAdd (D a) = _ := hDval n c' a hn htype hpos hc'
    change (f ^ _) a = (D ^ _) a
    rw [MonoidHom.zpow_apply, MonoidHom.zpow_apply]
    refine Multiplicative.toAdd.injective ?_
    rw [toAdd_zpow, toAdd_zpow, smul_eq_mul, smul_eq_mul, h2]
    refine Int.cast_injective (α := ℚ) ?_
    push_cast at h1 ⊢
    rw [h1]
    calc _ = (C * C.den) * (12 * (k : ℚ) * ((n : ℚ) * ((g - n : ℕ) : ℚ))) := by ring
      _ = _ := by rw [Rat.mul_den_eq_num]
  · exact (map_one (f ^ (12 * k * C.den))).trans (map_one (D ^ C.num)).symm
  · exact (map_mul (f ^ (12 * k * C.den)) ⟨x, hx⟩ ⟨y, hy⟩).trans
      ((congrArg₂ (· * ·) h₁ h₂).trans (map_mul (D ^ C.num) ⟨x, hx⟩ ⟨y, hy⟩).symm)
  · exact (map_inv (f ^ (12 * k * C.den)) ⟨x, hx⟩).trans
      ((congrArg (·⁻¹) h₁).trans (map_inv (D ^ C.num) ⟨x, hx⟩).symm)

end FiniteTypeFoundations.MoritaCore
