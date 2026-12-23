/-
The torsion of the exterior of a closed braid in the 3-sphere along the class one on every
meridian.
-/
import Canon.Lemmas.Alexander.BraidExteriorTorsion.Complex
import Canon.Lemmas.Alexander.BraidExteriorTorsion.Euler
import Canon.Lemmas.Alexander.BraidExteriorTorsion.Presentation
import Canon.Lemmas.Alexander.BraidExteriorTorsion.TopCell
import Canon.Lemmas.Alexander.CyclicCoverModule
import Canon.Lemmas.Alexander.LaurentCoefficients
import Canon.Lemmas.Braid.ClosedBraidTubeMeridian
import Canon.Lemmas.CWComplex.CyclicCoveringHomology
import Canon.Lemmas.CWComplex.TorsionComp
import Canon.Lemmas.Knot.ExteriorRetraction
import Canon.Lemmas.LaurentPolynomial.Units
import Canon.Lemmas.SingularHomology.MonodromyLift
import Canon.Lemmas.TopManifold.Boundary

/-!
# The torsion of the exterior of a closed braid

Let `X` be the exterior of the closure of a braid in the 3-sphere, a knot or a link, with a
finite CW structure, let `p : E → X` be a regular covering with group `G` and path connected
total space, and let `ψ` be a homomorphism from `G` to the infinite cyclic group that takes the
value `t` on every covering translation given by a meridian.  The torsion of `X` over `ℚ(t)` is
`± t ^ k Δ(t) / (t - 1)`, where `Δ` is the Burau form of the Alexander polynomial of the braid;
for `Δ = 0`, as for split links, the torsion is zero.

* `Alexander.exists_path_lift_meridian`: a meridian loop lifts to a translation on which `ψ` is
  `t`.
* `Alexander.exists_unit_acyclicTorsion_exterior_of_colours`: the torsion along a class with
  values `a i` on the meridians, one of them `1`, by a cofactor of the Fox matrix.
* `Alexander.exists_unit_acyclicTorsion_exterior_of_isClosedBraidFrom`: the torsion in every
  field containing `ℤ[t, t⁻¹]`.
* `Alexander.isReidemeisterTorsion_exterior_of_isClosedBraidFrom`: the torsion.
-/

open scoped Manifold LaurentPolynomial
open LaurentPolynomial Topology

namespace Alexander

/-- Transport along an equation of base points sends the class of a loop to that of the loop
itself. -/
private theorem fundamentalGroupMulEquivOfPath_refl_cast {X : Type*} [TopologicalSpace X]
    {x y : X} (h : y = x) (γ : Path x x) :
    FundamentalGroup.fundamentalGroupMulEquivOfPath ((Path.refl x).cast rfl h)
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) =
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (γ.cast h h)) := by
  subst h
  exact FundamentalGroup.fundamentalGroupMulEquivOfPath_refl _

section Lift

variable {m : ℕ} {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
  {N : Knot.Tube K} {E : Type} [TopologicalSpace E] {G : Type} [Group G] [MulAction G E]
  {p : E → ↥N.exterior}

/-- A loop of the exterior that is a meridian of a component in the complement lifts to a path
from `e` to a translate `g • e` with `ψ g = z`, if `ψ` is `z` on all translations of this kind. -/
theorem exists_path_lift_meridian (hp : IsQuotientCoveringMap p G) (ψ : G →* Multiplicative ℤ)
    (i : Fin m) (z : Multiplicative ℤ)
    (hψ : ∀ (e : E) (g : G) (γ : Path (p e) (p e)) (c : Path e (g • e)),
      (∀ t, p (c t) = γ t) → K.IsMeridian i (FundamentalGroup.map N.exteriorInclusion (p e)
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))) →
      ψ g = z)
    (e : E) {x : ↥N.exterior} (hx : p e = x) (γ : Path x x)
    (hγ : K.IsMeridian i (FundamentalGroup.map N.exteriorInclusion x
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)))) :
    ∃ (g : G) (c : Path e (g • e)), (∀ t, p (c t) = γ t) ∧ ψ g = z := by
  subst hx
  set c := hp.isCoveringMap.liftPath γ e γ.source with hc
  have hlift : ∀ t, p (c t) = γ t := fun t =>
    congrFun (hp.isCoveringMap.liftPath_lifts γ e γ.source) t
  obtain ⟨g, hg⟩ := hp.apply_eq_iff_mem_orbit.1
    (show p (c 1) = p e by rw [hlift, γ.target])
  let c' : Path e (g • e) :=
    { toFun := c
      continuous_toFun := c.continuous
      source' := hp.isCoveringMap.liftPath_zero γ e γ.source
      target' := hg.symm }
  exact ⟨g, c', hlift, hψ e g γ c' hlift hγ⟩

end Lift

variable {n m : ℕ} {w : List (Fin (n - 1) × Bool)} {f : Fin m → Fin n}
  {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}

/-- **The based torsion of the exterior of a closed braid along a class.**  Let `X` be the
exterior of a tube of the closed braid of a non-empty word `w` in the 3-sphere, with a finite CW
structure, `p : E → X` a regular covering with group `G` and path connected total space, and `ψ` a
homomorphism from `G` to the infinite cyclic group that is `t ^ a i` on every translation to which
a meridian of the component `i` lifts, where `lab` gives the component of a slot and the slot `q`
has `a (lab q) = 1`.  For every basis of `ℤ[t, t⁻¹] ⊗_ψ C_*(E)` of the ranks of the numbers of
cells and every field `F` containing `ℤ[t, t⁻¹]`, the torsion over `F` is, up to a unit, the
principal cofactor at `q` of the free differentials of the Artin relators divided by `t - 1`. -/
theorem exists_unit_acyclicTorsion_exterior_of_colours (hw : w ≠ [])
    (hL : Braid.IsClosedBraidFrom w f L) (N : Knot.Tube L.toSphere)
    [CWComplex (Set.univ : Set ↥N.exterior)] [CWComplex.Finite (Set.univ : Set ↥N.exterior)]
    {E : Type} [TopologicalSpace E] [PathConnectedSpace E] {G : Type} [Group G] [MulAction G E]
    {p : E → ↥N.exterior} (hp : IsQuotientCoveringMap p G) (ψ : G →* Multiplicative ℤ)
    (a : Fin m → ℤ) {lab : Fin n → Fin m}
    (hlab : ∀ k, (Braid.strandPerm w).SameCycle (f (lab k)) k) (q : Fin n) (hq₁ : a (lab q) = 1)
    (hψ : ∀ (e : E) (g : G) (γ : Path (p e) (p e)) (c : Path e (g • e)),
      (∀ t, p (c t) = γ t) → ∀ i, L.toSphere.IsMeridian i
        (FundamentalGroup.map N.exteriorInclusion (p e)
          (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))) →
      ψ g = Multiplicative.ofAdd (a i)) :
    haveI := hp.toContinuousConstSMul
    ∀ {k : ℕ → ℕ}, (∀ i, k i = Nat.card (RelCWComplex.cell (Set.univ : Set ↥N.exterior) i)) →
      ∀ (d : ∀ i, Module.Basis (Fin (k i)) ℤ[T;T⁻¹] ((ExtendScalars.complex (groupRingHom ψ)
          (RelCWComplex.equivariantCellularComplex ℤ (Set.univ : Set ↥N.exterior) G
            fun g _ => hp.map_smul g)).X i))
        {F : Type} [Field F] (ι : ℤ[T;T⁻¹] →+* F), Function.Injective ι →
        ∃ u : ℤ[T;T⁻¹]ˣ, Torsion.acyclicTorsion (ExtendScalars.complex ι
            (ExtendScalars.complex (groupRingHom ψ)
              (RelCWComplex.equivariantCellularComplex ℤ (Set.univ : Set ↥N.exterior) G
                fun g _ => hp.map_smul g)))
            (fun i => ExtendScalars.basis ι (d i)) =
          ι u * ι ((multiMatrix (Braid.artinRelator w)
            (FreeGroup.lift fun s => Multiplicative.ofAdd (a (lab s)))).adjugate q q) /
              ι (T 1 - 1) := by
  have := hp.toContinuousConstSMul
  intro k hcard d F _ ι hι
  have hfin : ∀ i, _root_.Finite (RelCWComplex.cell (Set.univ : Set ↥N.exterior) i) :=
    fun i => RelCWComplex.FiniteType.finite_cell i
  obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := by
    obtain ⟨⟨i, -⟩, -⟩ := List.exists_mem_of_ne_nil w hw
    exact ⟨n - 1, by have := i.isLt; omega⟩
  -- the infinite cyclic covering and its monodromy on the generators
  obtain ⟨e₀⟩ := (inferInstance : Nonempty E)
  obtain ⟨P, hP⟩ := hL.exists_mulEquiv_presentedGroup_isMeridian hw (N.exteriorInclusion (p e₀))
  let η : FundamentalGroup ↥N.exterior (p e₀) ≃*
      FundamentalGroup ↥L.toSphere.complement (N.exteriorInclusion (p e₀)) :=
    FundamentalGroup.mulEquivOfHomotopyEquiv N.exteriorHomotopyEquiv (p e₀)
  have hη : ∀ g, η g = FundamentalGroup.map N.exteriorInclusion (p e₀) g := fun g => by
    induction g using Quotient.inductionOn with
    | _ γ => rfl
  have hgen : ∀ k, ∃ (γ : Path (p e₀) (p e₀)),
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) =
        (η.symm (P (PresentedGroup.of k)))⁻¹ ∧
      ∃ (g : G) (c : Path e₀ (g • e₀)), (∀ t, p (c t) = γ t) ∧
        ψ g = Multiplicative.ofAdd (a (lab k)) := fun k => by
    obtain ⟨γ, hγ'⟩ : ∃ γ : Path (p e₀) (p e₀),
        FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) =
          (η.symm (P (PresentedGroup.of k)))⁻¹ := by
      induction (η.symm (P (PresentedGroup.of k)))⁻¹ using Quotient.inductionOn with
      | _ γ => exact ⟨γ, rfl⟩
    refine ⟨γ, hγ', exists_path_lift_meridian hp ψ (lab k) _
      (fun e g δ c hc hm => hψ e g δ c hc _ hm) e₀ rfl γ ?_⟩
    rw [hγ', ← hη, map_inv, MulEquiv.apply_symm_apply]
    exact hP (lab k) k (hlab k)
  have hψs : Function.Surjective ψ := fun z => by
    obtain ⟨-, -, g, -, -, hg⟩ := hgen q
    refine ⟨g ^ Multiplicative.toAdd z, ?_⟩
    rw [map_zpow, hg, hq₁, ← ofAdd_zsmul, smul_eq_mul, mul_one]
    rfl
  obtain ⟨Y, tY, aY, r, π, hq, hqr, hr, hrsurj⟩ := hp.exists_quotient_of_surjective ψ hψs
  have := hq.toContinuousConstSMul
  have : PathConnectedSpace Y := hrsurj.pathConnectedSpace r.continuous
  let addY : AddAction ℤ Y :=
    { vadd := fun n y => Multiplicative.ofAdd n • y
      zero_vadd := fun y => one_smul (Multiplicative ℤ) y
      add_vadd := fun m n y => mul_smul (Multiplicative.ofAdd m) (Multiplicative.ofAdd n) y }
  have hq' : IsAddQuotientCoveringMap π ℤ := hq.toAdditive_int
  have hmon : ∀ x (z : ℤ) (hx : π (r e₀) = x) (γ : Path x x) (g : G) (c : Path e₀ (g • e₀)),
      (∀ t, p (c t) = γ t) → ψ g = Multiplicative.ofAdd z →
      Hurewicz.monodromyInt hq' (r e₀) (FundamentalGroup.fromPath
        (Path.Homotopic.Quotient.mk (γ.cast hx hx))) = Multiplicative.ofAdd z := by
    intro x z hx γ g c hc hg
    refine Hurewicz.monodromyInt_fromPath_of_lift hq' (r e₀) _ z
      ((c.map r.continuous).cast rfl ?_) fun t => ?_
    · rw [hr, hg]
      rfl
    · change π (r (c t)) = γ t
      rw [hqr, hc]
  -- the group of the exterior at the base point of the cyclic covering
  let e₁ : PresentedGroup (Set.range (Braid.artinRelator w)) ≃*
      FundamentalGroup ↥N.exterior (π (r e₀)) :=
    (P.trans η.symm).trans
      (FundamentalGroup.fundamentalGroupMulEquivOfPath ((Path.refl (p e₀)).cast rfl (hqr e₀)))
  have hφ : ∀ k, (Hurewicz.monodromyInt hq' (r e₀))⁻¹ (e₁ (PresentedGroup.of k)) =
      Multiplicative.ofAdd (a (lab k)) := fun k => by
    obtain ⟨γ, hγ, g, c, hc, hg⟩ := hgen k
    rw [MonoidHom.inv_apply, ← map_inv, ← hmon _ _ (hqr e₀) γ g c hc hg]
    congr 1
    have h : e₁ (PresentedGroup.of k)⁻¹ = FundamentalGroup.fundamentalGroupMulEquivOfPath
        ((Path.refl (p e₀)).cast rfl (hqr e₀))
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) := by
      rw [hγ, map_inv, map_inv]
      rfl
    rw [← map_inv, h]
    exact fundamentalGroupMulEquivOfPath_refl_cast (hqr e₀) γ
  -- the homology over the Laurent polynomials
  obtain ⟨Φ₀, hΦ₀⟩ :=
    CWComplex.exists_addEquiv_singularHomology_of_cyclicQuotient hp hq ψ r hqr hr 0
  obtain ⟨Φ₁, hΦ₁⟩ :=
    CWComplex.exists_addEquiv_singularHomology_of_cyclicQuotient hp hq ψ r hqr hr 1
  obtain ⟨g₁⟩ := nonempty_linearEquiv_module_of_homology_one hq' (r e₀) Φ₁ hΦ₁
  obtain ⟨M, hM, ⟨iso⟩⟩ := Burau.exists_square_presentation_artinRelator w e₁
    (Hurewicz.monodromyInt hq' (r e₀))⁻¹
    (surjective_inv (Hurewicz.monodromyInt_surjective hq' (r e₀))) q
    ((hφ q).trans (congrArg Multiplicative.ofAdd hq₁))
  have hχ : ((Hurewicz.monodromyInt hq' (r e₀))⁻¹).comp (e₁.toMonoidHom.comp
      (PresentedGroup.mk (Set.range (Braid.artinRelator w)))) =
      FreeGroup.lift fun s => Multiplicative.ofAdd (a (lab s)) :=
    FreeGroup.ext_hom _ _ fun s => by
      rw [FreeGroup.lift_apply_of]
      exact hφ s
  rw [hχ] at hM
  -- the top differential splits
  have : CompactSpace ↥N.exterior := isCompact_iff_compactSpace.1 N.isCompact_exterior
  obtain ⟨-, -, ⟨cs⟩⟩ := TopManifold.isTopologicalManifold_iff_nonempty_chartedSpace.1
    N.isTopologicalManifold_exterior
  have hbd : ((𝓡∂ (2 + 1)).boundary ↥N.exterior).Nonempty := by
    obtain ⟨c, -⟩ := (hL.1 0).exists
    obtain ⟨T⟩ := N.nonempty_homeomorph_boundary_exterior_tori
    rw [← TopManifold.boundary_eq_modelBoundary]
    exact ⟨_, (T (c, (1, 1))).2⟩
  obtain ⟨S, hS⟩ := CWComplex.exists_leftInverse_extendScalars_d_top hbd hp ψ hψs
  -- the cells
  have hk : ∀ i, 3 < i → k i = 0 := fun i hi => by
    have := CWComplex.isEmpty_cell_of_lt_of_chartedSpace_halfSpace (X := ↥N.exterior) (d := 3) i hi
    rw [hcard, Nat.card_of_isEmpty]
  have hχ : k 0 + k 2 = k 1 + k 3 := by
    have h := N.finsum_neg_one_pow_card_cell_exterior
    rw [finsum_eq_sum_of_support_subset (s := Finset.range 4) _ fun i hi => ?_] at h
    · simp only [Finset.sum_range_succ, Finset.sum_range_zero, ← hcard] at h
      omega
    · simp only [Finset.coe_range, Set.mem_Iio]
      by_contra h'
      exact hi (by simp [← hcard, hk i (by omega)])
  obtain ⟨u, hu⟩ := Torsion.exists_unit_acyclicTorsion_extendScalars_eq_det_div_of_leftInverse
    ι _ d hι hk hχ (T 1 - 1)
    TwistedAlexanderB.T_one_sub_one_ne_zero M
    (nonempty_linearEquiv_quotient_of_homology_zero _ Φ₀ hΦ₀) ⟨g₁.trans iso⟩ S hS
  exact ⟨u, hu.trans (by rw [hM])⟩

/-- **The based torsion of the exterior of a closed braid.**  Let `X` be the exterior of a tube
of the closed braid of a non-empty word `w` in the 3-sphere, with a finite CW structure,
`p : E → X` a regular covering with group `G` and path connected total space, and `ψ` a
homomorphism from `G` to the infinite cyclic group that is `t` on every translation to which a
meridian lifts.  For every basis of `ℤ[t, t⁻¹] ⊗_ψ C_*(E)` of the ranks of the numbers of cells
and every field `F` containing `ℤ[t, t⁻¹]`, the torsion over `F` is `Δ / (t - 1)` up to a unit
of `ℤ[t, t⁻¹]`, for the Burau polynomial `Δ` of the braid of `w`. -/
theorem exists_unit_acyclicTorsion_exterior_of_isClosedBraidFrom (hw : w ≠ [])
    (hL : Braid.IsClosedBraidFrom w f L) (N : Knot.Tube L.toSphere)
    [CWComplex (Set.univ : Set ↥N.exterior)] [CWComplex.Finite (Set.univ : Set ↥N.exterior)]
    {E : Type} [TopologicalSpace E] [PathConnectedSpace E] {G : Type} [Group G] [MulAction G E]
    {p : E → ↥N.exterior} (hp : IsQuotientCoveringMap p G) (ψ : G →* Multiplicative ℤ)
    (hψ : ∀ (e : E) (g : G) (γ : Path (p e) (p e)) (c : Path e (g • e)),
      (∀ t, p (c t) = γ t) → (∃ i, L.toSphere.IsMeridian i
        (FundamentalGroup.map N.exteriorInclusion (p e)
          (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)))) →
      ψ g = Multiplicative.ofAdd 1) :
    haveI := hp.toContinuousConstSMul
    ∀ {k : ℕ → ℕ}, (∀ i, k i = Nat.card (RelCWComplex.cell (Set.univ : Set ↥N.exterior) i)) →
      ∀ (d : ∀ i, Module.Basis (Fin (k i)) ℤ[T;T⁻¹] ((ExtendScalars.complex (groupRingHom ψ)
          (RelCWComplex.equivariantCellularComplex ℤ (Set.univ : Set ↥N.exterior) G
            fun g _ => hp.map_smul g)).X i))
        {F : Type} [Field F] (ι : ℤ[T;T⁻¹] →+* F), Function.Injective ι →
        ∃ u : ℤ[T;T⁻¹]ˣ, Torsion.acyclicTorsion (ExtendScalars.complex ι
            (ExtendScalars.complex (groupRingHom ψ)
              (RelCWComplex.equivariantCellularComplex ℤ (Set.univ : Set ↥N.exterior) G
                fun g _ => hp.map_smul g)))
            (fun i => ExtendScalars.basis ι (d i)) =
          ι u * ι (Burau.alexander (Braid.BraidGroup.mk n (FreeGroup.mk w))) / ι (T 1 - 1) := by
  intro k hcard d F _ ι hι
  obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := by
    obtain ⟨⟨i, -⟩, -⟩ := List.exists_mem_of_ne_nil w hw
    exact ⟨n - 1, by have := i.isLt; omega⟩
  choose lab hlab using fun k => (hL.1 k).exists
  obtain ⟨u, hu⟩ := exists_unit_acyclicTorsion_exterior_of_colours hw hL N hp ψ (fun _ => 1) hlab
    0 rfl (fun e g γ c hc i hm => hψ e g γ c hc ⟨i, hm⟩) hcard d ι hι
  obtain ⟨v, hv⟩ := (Burau.associated_adjugate_multiMatrix_artinRelator_alexander w).symm
  refine ⟨u * v, hu.trans ?_⟩
  rw [← hv, map_mul, Units.val_mul, map_mul]
  ring

/-- **The torsion of the exterior of a closed braid.**  Let `X` be the exterior of a tube of the
closed braid of a non-empty word `w` in the 3-sphere, with a finite CW structure, `p : E → X` a
regular covering with group `G` and path connected total space, and `ψ` a homomorphism from `G`
to the infinite cyclic group that is `t` on every translation to which a meridian lifts.  A
Reidemeister torsion of `X` for the induced map to `ℚ(t)` exists, and every value of it is
`ε t ^ k Δ(t) / (t - 1)` for a sign `ε`, an integer `k` and the Burau polynomial `Δ` of the
braid of `w`. -/
theorem isReidemeisterTorsion_exterior_of_isClosedBraidFrom (hw : w ≠ [])
    (hL : Braid.IsClosedBraidFrom w f L) (N : Knot.Tube L.toSphere)
    [CWComplex (Set.univ : Set ↥N.exterior)] [CWComplex.Finite (Set.univ : Set ↥N.exterior)]
    {E : Type} [TopologicalSpace E] [PathConnectedSpace E] {G : Type} [Group G] [MulAction G E]
    {p : E → ↥N.exterior} (hp : IsQuotientCoveringMap p G) (ψ : G →* Multiplicative ℤ)
    (hψ : ∀ (e : E) (g : G) (γ : Path (p e) (p e)) (c : Path e (g • e)),
      (∀ t, p (c t) = γ t) → (∃ i, L.toSphere.IsMeridian i
        (FundamentalGroup.map N.exteriorInclusion (p e)
          (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)))) →
      ψ g = Multiplicative.ofAdd 1) :
    (∃ τ, CWComplex.IsReidemeisterTorsion hp (laurentToRatFunc.comp (groupRingHom ψ)) τ) ∧
      ∀ τ, CWComplex.IsReidemeisterTorsion hp (laurentToRatFunc.comp (groupRingHom ψ)) τ →
        ∃ (ε : ℤˣ) (k : ℤ), τ = ((ε : ℤ) : RatFunc ℚ) * RatFunc.X ^ k *
          laurentToRatFunc (Burau.alexander (Braid.BraidGroup.mk n (FreeGroup.mk w))) /
            (RatFunc.X - 1) := by
  have := hp.toContinuousConstSMul
  have hfin : ∀ i, _root_.Finite (RelCWComplex.cell (Set.univ : Set ↥N.exterior) i) :=
    fun i => RelCWComplex.FiniteType.finite_cell i
  refine ⟨?_, fun τ hτ => ?_⟩
  · obtain ⟨fam⟩ := CWComplex.FundamentalFamily.nonempty_iff.2 ⟨hp.isCoveringMap, hp.surjective⟩
    obtain ⟨c, hc⟩ := RelCWComplex.exists_basis_extendScalars hp
      (laurentToRatFunc.comp (groupRingHom ψ)) fam (fun _ _ => 1)
      (fun i => (Finite.equivFin (RelCWComplex.cell (Set.univ : Set ↥N.exterior) i)).symm)
    exact ⟨_, fam, fun _ _ => 1, _, _, c, hc, rfl⟩
  obtain ⟨fam, o, k, ord, c, hc, rfl⟩ := hτ
  have hcard : ∀ i, k i = Nat.card (RelCWComplex.cell (Set.univ : Set ↥N.exterior) i) := fun i => by
    rw [← Nat.card_congr (ord i), Nat.card_fin]
  obtain ⟨m, hm⟩ := Filter.eventually_atTop.1
    (RelCWComplex.FiniteDimensional.eventually_isEmpty_cell
      (C := (Set.univ : Set ↥N.exterior)) (D := ∅))
  have hk : ∀ i, m < i → k i = 0 := fun i hi => by
    have := hm i hi.le
    rw [hcard, Nat.card_of_isEmpty]
  obtain ⟨d, -, hd⟩ := RelCWComplex.exists_basis_acyclicTorsion_extendScalars_comp hp
    (groupRingHom ψ) laurentToRatFunc fam o ord c hc m hk
  obtain ⟨u, hu⟩ := exists_unit_acyclicTorsion_exterior_of_isClosedBraidFrom hw hL N hp ψ hψ
    hcard d laurentToRatFunc laurentToRatFunc_injective
  -- the units are `± t ^ j`
  obtain ⟨j, hj⟩ := LaurentPolynomial.int_isUnit_iff.1 u.isUnit
  have hτ : Torsion.acyclicTorsion (CWComplex.twistedCellularChainComplex hp
      (laurentToRatFunc.comp (groupRingHom ψ))) c = _ := hd.trans hu
  rw [hτ, map_sub, map_one, laurentToRatFunc_T, zpow_one]
  rcases hj with hj | hj
  · refine ⟨1, j, ?_⟩
    rw [hj, laurentToRatFunc_T]
    simp
  · refine ⟨-1, j, ?_⟩
    rw [hj, map_neg, laurentToRatFunc_T]
    simp

end Alexander
