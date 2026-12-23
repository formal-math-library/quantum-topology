/-
The annulus from a band to a region with a loop parallel to a power of its core.
-/
import Canon.Bridge.Proofs.AnnulusLemma.BandRegion
import Canon.Bridge.Proofs.AnnulusLemma.BandTree
import Canon.Bridge.Proofs.AnnulusLemma.DualAnnulus
import Canon.Bridge.Proofs.AnnulusLemma.NoCut
import Canon.Bridge.Proofs.AnnulusLemma.TraceCircle
import Canon.Bridge.Proofs.Manifold3.Irreducible

/-!
# The annulus lemma

Let a band in the boundary of a bounded piece have a smooth level, let only the elements of an
abelian subgroup through its core commensurate it, and let a loop in a region `R` off the band be
carried to a non-zero power of the core. The tree of the band has an essential trace circle in the
neighbourhood of `R`; with a band round that circle as the region, the tree of the band gives an
annulus from a parallel of the core to that band, and so non-zero powers of its far rim and of the
loop are conjugate along a path in the neighbourhood.

## Main results

* `AnnulusLemma.exists_parallel_annulus`
-/

open Set Function Topology
open Path.Homotopic (Quotient)
open Path.Homotopic.Quotient renaming mk → qmk
open Canon (IsSmoothTwoSidedSurface IsPi1Injective Piece manifoldBoundary)
open scoped Manifold ContDiff

noncomputable section

namespace AnnulusLemma

variable {X : Type} [TopologicalSpace X]

/-- The reverse of a composite of classes of paths. -/
theorem symm_trans_eq {x y z : X} (p : Quotient x y) (q : Quotient y z) :
    (p.trans q).symm = q.symm.trans p.symm := by
  induction p using Path.Homotopic.Quotient.ind with | mk p => ?_
  induction q using Path.Homotopic.Quotient.ind with | mk q => ?_
  rw [← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_symm, Path.trans_symm,
    Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
    Path.Homotopic.Quotient.mk_symm]

/-- A class forwards after itself backwards cancels. -/
theorem symm_trans_cancel {x y z : X} (p : Quotient x y) (q : Quotient y z) :
    p.symm.trans (p.trans q) = q := by
  rw [← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
    Path.Homotopic.Quotient.refl_trans]

/-- An element given by a path from one side of the band to the other outside a set moves the
piece at the first side to that at the second. -/
theorem smul_piece_of_path (η : C(Circle × ℝ, X)) {D : Set X} (π : Path (η (1, -1)) (η (1, 1)))
    (hπ : ∀ u, π u ∈ D) (h : η (1, -1) ∈ D) (h' : η (1, 1) ∈ D) :
    FundamentalGroup.fromPath (((qmk (bandArc η (-1))).trans (qmk π)).trans
        (qmk (bandArc η 1)).symm) • Piece.of h (qmk (bandArc η (-1))) =
      Piece.of h' (qmk (bandArc η 1)) := by
  rw [Piece.smul_of]
  refine Eq.trans ?_ (Piece.of_trans h' h (qmk (bandArc η 1)) π.symm
    fun u => by simpa using hπ (unitInterval.symm u))
  refine congrArg (Piece.of h) ?_
  show (((qmk (bandArc η (-1))).trans (qmk π)).trans (qmk (bandArc η 1)).symm).symm.trans
    (qmk (bandArc η (-1))) = (qmk (bandArc η 1)).trans (qmk π.symm)
  rw [← Path.Homotopic.Quotient.mk_symm, ← Path.Homotopic.Quotient.mk_trans,
    ← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_symm, Path.trans_symm,
    Path.trans_symm, Path.symm_symm]
  simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
    Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
    Path.Homotopic.Quotient.trans_refl]

variable [T2Space X] [CompactSpace X] [PathConnectedSpace X]
  [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]

/-- In an open part of the boundary a point of the component of a point is joined to it. -/
theorem exists_joinedIn_of_component {Rp D : Set X} (hRpB : Rp ⊆ manifoldBoundary 3 X)
    (hRpo : IsOpen (Subtype.val ⁻¹' Rp : Set (manifoldBoundary 3 X))) {y : X} (hy : y ∈ Rp)
    (hmeet : (connectedComponentIn Rp y ∩ D).Nonempty) : ∃ z ∈ D, JoinedIn Rp y z := by
  have : SecondCountableTopology (EuclideanHalfSpace 3) := (𝓡∂ 3).secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 3) X
  have : LocallyPathConnectedSpace ↥Rp := by
    have hinc : IsOpenEmbedding (inclusion hRpB) :=
      ⟨IsEmbedding.inclusion hRpB, by rwa [range_inclusion]⟩
    exact (hasPlaneCharts_of_isLocalHomeomorph (Canon.DehnLemma.hasPlaneCharts_manifoldBoundary
      Canon.isTopologicalManifoldWithBoundary_of_chartedSpace)
      hinc.isLocalHomeomorph).locallyPathConnectedSpace
  obtain ⟨z, hz, hzD⟩ := hmeet
  rw [connectedComponentIn_eq_image hy] at hz
  obtain ⟨w, hw, rfl⟩ := hz
  rw [← pathComponent_eq_connectedComponent] at hw
  obtain ⟨γ⟩ := hw
  exact ⟨w, hzD, γ.map continuous_subtype_val, fun u => (γ u).2⟩

/-- The far rim of an annulus of infinite order at the near rim is not null-homotopic. -/
theorem curveClass_rim_ne_one {A : Set X} (E : Circle × unitInterval ≃ₜ ↥A) {η : C(Circle × ℝ, X)}
    {t : ℝ} (hE : ∀ z, (E (z, 0) : X) = η (z, t)) (hcore : coreClass η ≠ 1)
    (r : C(Circle, X)) (hr : ∀ z, r z = E (z, 1)) : Canon.curveClass r ≠ 1 := by
  let F : C(Circle × ℝ, X) :=
    ⟨fun z => E (z.1, projIcc (0 : ℝ) 1 zero_le_one z.2), by fun_prop⟩
  have h0 : coreClass F ≠ 1 := by
    intro h
    refine hcore ?_
    rw [← parallelClass_eq η t]
    have hpar : parallel η t = parallel F 0 := ContinuousMap.ext fun z => by
      show η (z, t) = E (z, projIcc (0 : ℝ) 1 zero_le_one 0)
      rw [projIcc_left]
      exact (hE z).symm
    suffices h1 : Canon.curveClass (parallel η t) = 1 by rw [h1]; exact map_one _
    have h2 : ∀ c : C(Circle, X), c = parallel F 0 → Canon.curveClass c = 1 := by
      rintro _ rfl
      exact h
    exact h2 _ hpar
  intro h
  refine h0 ?_
  rw [← parallelClass_eq F 1]
  have hpar : parallel F 1 = r := ContinuousMap.ext fun z => by
    show (E (z, projIcc (0 : ℝ) 1 zero_le_one 1) : X) = r z
    rw [hr, projIcc_right]
    rfl
  suffices h1 : Canon.curveClass (parallel F 1) = 1 by rw [h1]; exact map_one _
  have h2 : ∀ c : C(Circle, X), c = r → Canon.curveClass c = 1 := by
    rintro _ rfl
    exact h
  exact h2 _ hpar

/-- **The annulus lemma.** The band `η` has a smooth level, only the elements of the abelian
subgroup `A` commensurate its core, and the loop `l` in the open part `R₀` of the collared region
`R` is carried to a non-zero power of the core. Then an annulus runs from a parallel of the core
to the neighbourhood `Rp` of `R`, and non-zero powers of its far rim and of `l` are conjugate
along a path in `Rp`. -/
theorem exists_parallel_annulus (hX : TorusTheorem.IsBoundedPiece X) (η : C(Circle × ℝ, X))
    (hη : IsEmbedding η) (hηB : range η ⊆ manifoldBoundary 3 X)
    (hηo : IsOpen (Subtype.val ⁻¹' range η : Set (manifoldBoundary 3 X)))
    (hord : ¬ IsOfFinOrder (coreClass η)) {U : Set X} {σ : X → ℝ} {φ : ℝ → ℝ}
    (hlev : IsBandLevel η U σ φ)
    {R R₀ Rp : Set X} (hRc : IsCompact R) (hRRp : R ⊆ Rp) (hRpB : Rp ⊆ manifoldBoundary 3 X)
    (hRpo : IsOpen (Subtype.val ⁻¹' Rp : Set (manifoldBoundary 3 X)))
    (hdisj : Disjoint (range η) Rp)
    (hinj : ∀ y : Rp, Injective (FundamentalGroup.map
      (⟨Subtype.val, continuous_subtype_val⟩ : C(Rp, X)) y))
    {κ : Type*} {c : κ → Circle × ℝ → X} (hc : ∀ i, IsEmbedding (c i))
    (hcRp : ∀ i, range (c i) ⊆ Rp)
    (hco : ∀ i, IsOpen (Subtype.val ⁻¹' range (c i) : Set (manifoldBoundary 3 X)))
    (hcinj : ∀ i, Injective (FundamentalGroup.map (⟨c i, (hc i).continuous⟩ : C(Circle × ℝ, X))
      (1, 0)))
    (hcR : ∀ i z, c i z ∈ R ↔ z.2 ≤ 0)
    (hcov : ∀ x ∈ R, (∃ i, x ∈ range (c i)) ∨
      ∃ V, IsOpen V ∧ x ∈ V ∧ V ∩ manifoldBoundary 3 X ⊆ R)
    (hRpc : ∀ y ∈ Rp, y ∈ R ∨ ∃ i, y ∈ range (c i))
    (hrim : ∀ y ∈ Rp, ∃ i, (connectedComponentIn Rp y ∩ range (c i)).Nonempty)
    {A : Subgroup (FundamentalGroup X (η (1, 0)))} {b : FundamentalGroup X (η (1, 0))}
    (haA : coreClass η ∈ A) (hbA : b ∈ A) (hcomm : ∀ x ∈ A, ∀ y ∈ A, x * y = y * x)
    (hgen : ∀ g ∈ A, ∃ i j : ℤ, g = coreClass η ^ i * b ^ j)
    (hb : (∃ π : Path (η (1, -1)) (η (1, 1)),
      (∀ u, π u ∈ manifoldBoundary 3 X \ (Rp ∪ η '' {z | z.2 = 0})) ∧
      b = FundamentalGroup.fromPath (((qmk (bandArc η (-1))).trans (qmk π)).trans
        (qmk (bandArc η 1)).symm)) ∨ b = 1)
    (hmal : ∀ (g : FundamentalGroup X (η (1, 0))) (i j : ℤ), i ≠ 0 →
      g * coreClass η ^ i * g⁻¹ = coreClass η ^ j → g ∈ A)
    (hR₀ : R₀ ⊆ R) (hR₀o : IsOpen (Subtype.val ⁻¹' R₀ : Set (manifoldBoundary 3 X)))
    {y : X} (l : Path y y) (hl : ∀ u, l u ∈ R₀) (β : Path (η (1, 0)) y) {m : ℤ} (hm : m ≠ 0)
    (hlβ : FundamentalGroup.fromPath (((qmk β).trans (qmk l)).trans (qmk β).symm) =
      coreClass η ^ m) :
    ∃ (S : Set X) (t : ℝ) (E : Circle × unitInterval ≃ₜ ↥S) (r : C(Circle, X))
      (ρ : Path y (r 1)) (i j : ℤ), IsSmoothTwoSidedSurface S ∧ IsPi1Injective S ∧
      (∀ z, (E (z, 0) : X) = η (z, t)) ∧
      (∀ q, (E q : X) ∈ manifoldBoundary 3 X ↔ q.2 = 0 ∨ q.2 = 1) ∧
      (∀ z, r z = E (z, 1)) ∧ (∀ z, r z ∈ Rp) ∧ (∀ u, ρ u ∈ Rp) ∧ i ≠ 0 ∧ j ≠ 0 ∧
      FundamentalGroup.fromPath
          (((qmk ρ).trans (Canon.curveClass r).toPath).trans (qmk ρ).symm) ^ i =
        FundamentalGroup.fromPath (qmk l) ^ j := by
  classical
  have hirr : Manifold3.IsIrreducible X := hX.isIrreducible.toManifold3
  have hηinj := injective_map_band_one η hord
  set D := manifoldBoundary 3 X \ (R ∪ η '' {z | z.2 = 0}) with hD
  have hbA' : ∀ {D' : Set X}, manifoldBoundary 3 X \ (Rp ∪ η '' {z | z.2 = 0}) ⊆ D' →
      (∀ (h : η (1, -1) ∈ D') (h' : η (1, 1) ∈ D'),
        b • Piece.of h (qmk (bandArc η (-1))) = Piece.of h' (qmk (bandArc η 1))) ∨ b = 1 :=
    fun hsub => hb.imp (fun ⟨π, hπ, hbπ⟩ h h' =>
      hbπ ▸ smul_piece_of_path η π (fun u => hsub (hπ u)) h h') id
  have hsubD : ∀ {R' : Set X}, R' ⊆ Rp → manifoldBoundary 3 X \ (Rp ∪ η '' {z | z.2 = 0}) ⊆
      manifoldBoundary 3 X \ (R' ∪ η '' {z | z.2 = 0}) := fun h =>
    sdiff_subset_sdiff_right (union_subset_union_left _ h)
  have hDR : Disjoint D R := Set.disjoint_left.2 fun z hz hR => hz.2 (Or.inl hR)
  have hcD : ∀ i z, 0 < z.2 → c i z ∈ D := fun i z hz =>
    ⟨hRpB (hcRp i (mem_range_self z)), fun h => h.elim (fun hR => hz.not_ge ((hcR i z).1 hR))
      fun he => hdisj.le_bot ⟨image_subset_range _ _ he, hcRp i (mem_range_self z)⟩⟩
  have hmeetc : ∀ y ∈ Rp, (connectedComponentIn Rp y ∩ D).Nonempty := fun y hy => by
    obtain ⟨i, hi⟩ := hrim y hy
    exact nonempty_component_inter_of_collars (fun i => (hc i).continuous) hcRp hcD hi
  -- the first run
  obtain ⟨V, _, T, ν, vl, vr, side, htree, hside, x₁, x₂, hx₁, hx₂, γ, q, hγ, hne, θ, hθ, hθl⟩ :=
    exists_bandTree hX η hη hηB hηo hηinj hD hRc hRRp hRpB hRpo hdisj hR₀ hR₀o
      (fun y hy => exists_joinedIn_of_component hRpB hRpo hy (hmeetc y hy))
      (fun x₀ S hS => eq_empty_or_univ_of_collars hX η hη hηB hηo hηinj hD hRc hRRp hRpB hRpo
        hdisj hinj hc hcRp hco hcinj hcR hcov hRpc hrim S hS)
      haA hbA hcomm hgen (hbA' (hsubD hRRp)) hmal l hl β hm hlβ
  have hloops := hasInfiniteLoops_of_collars hc hcinj hcR hcRp hDR hcD hRpc
  have hx₁R : x₁ ∈ Rp := γ.source ▸ hγ 0
  obtain ⟨l₁, hl₁, hl₁i⟩ := hloops x₁ ⟨hx₁R, hx₁⟩
  obtain ⟨l₂, hl₂, hl₂i⟩ := hloops x₂ ⟨γ.target ▸ hγ 1, hx₂⟩
  -- the band round the trace circle
  obtain ⟨B, χ, hB, hBRp, hBo, hχ, hξ, hξ1⟩ :=
    exists_traceCircle hirr η hη hηB hηo hlev hD hRc hRRp hRpB hRpo hdisj hinj htree side hside
      hx₁ hx₂ γ hγ q hne l₁ (fun u => (hl₁ u).2) hl₁i l₂ (fun u => (hl₂ u).2) hl₂i
  obtain ⟨n, hn⟩ := hξ
  change coreClass η ^ n = _ at hn
  have hn0 : n ≠ 0 := fun e => hξ1 (hn.symm.trans (by rw [e, zpow_zero]))
  obtain ⟨ψ, hψ⟩ := Path.Homotopic.Quotient.mk_surjective (q.trans (qmk χ))
  rw [← hψ] at hn
  let cB : Path (B (1, 0)) (B (1, 0)) :=
    Canon.circlePath.map (B.comp ((ContinuousMap.id Circle).prodMk (.const Circle 0))).continuous
  let conjψ := FundamentalGroup.fundamentalGroupMulEquivOfPath ψ.symm
  have hcB : conjψ (coreClass B) = coreClass η ^ n :=
    (mulEquivOfPath_symm_apply ψ _).trans hn.symm
  have hordB : ¬ IsOfFinOrder (coreClass B) := fun h => by
    have h' := conjψ.toMonoidHom.isOfFinOrder h
    rw [MulEquiv.coe_toMonoidHom, hcB] at h'
    obtain ⟨k, hk, hk1⟩ := isOfFinOrder_iff_zpow_eq_one.1 h'
    exact hord (isOfFinOrder_iff_zpow_eq_one.2 ⟨n * k, mul_ne_zero hn0 hk, by rwa [zpow_mul]⟩)
  have hBB : range B ⊆ manifoldBoundary 3 X := hBRp.trans hRpB
  have hdisjB : Disjoint (range η) (range B) := hdisj.mono_right hBRp
  -- the second run
  obtain ⟨hR₂c, hR₂B, hc₂, hc₂Rp, hc₂o, hc₂inj, hc₂R, hcov₂, hRpc₂, hrim₂⟩ :=
    isCollared_closedBand B hB hBB hBo hordB
  set R₂ := B '' {z | |z.2| ≤ 1}
  set D₂ := manifoldBoundary 3 X \ (R₂ ∪ η '' {z | z.2 = 0}) with hD₂
  have hR₀₂o : IsOpen (Subtype.val ⁻¹' (B '' {z | |z.2| < 1}) : Set (manifoldBoundary 3 X)) := by
    obtain ⟨O, hO, hO'⟩ := isOpen_induced_iff.1 hBo
    obtain ⟨O', hO'o, hO''⟩ := hB.isInducing.isOpen_iff.1
      (isOpen_lt (by fun_prop) continuous_const : IsOpen {z : Circle × ℝ | |z.2| < 1})
    refine isOpen_induced_iff.2 ⟨O ∩ O', hO.inter hO'o, ?_⟩
    ext ⟨x, hx⟩
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨z, rfl⟩ := (Set.ext_iff.1 hO' ⟨x, hx⟩).1 h1
      exact ⟨z, (Set.ext_iff.1 hO'' z).1 h2, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨(Set.ext_iff.1 hO' ⟨B z, hx⟩).2 (mem_range_self z), (Set.ext_iff.1 hO'' z).2 hz⟩
  obtain ⟨V₂, _, T₂, ν₂, vl₂, vr₂, -, htree₂, -, -⟩ :=
    exists_bandTree hX η hη hηB hηo hηinj hD₂ hR₂c hR₂B hBB hBo hdisjB
      (image_mono fun z (hz : |z.2| < 1) => hz.le) hR₀₂o
      (fun z hz => exists_joinedIn_of_component hBB hBo hz <| by
        obtain ⟨i, hi⟩ := hrim₂ z hz
        exact nonempty_component_inter_of_collars (fun i => (hc₂ i).continuous) hc₂Rp
          (fun i w hw => show bandCollar B i w ∈ D₂ from
            ⟨hBB (hc₂Rp i (mem_range_self w)), fun h => h.elim
              (fun hR => hw.not_ge ((hc₂R i w).1 hR))
              fun he => hdisjB.le_bot ⟨image_subset_range _ _ he, hc₂Rp i (mem_range_self w)⟩⟩) hi)
      (fun x₀ S hS => eq_empty_or_univ_of_collars hX η hη hηB hηo hηinj hD₂ hR₂c hR₂B hBB hBo
        hdisjB (injective_map_range B hB hordB) hc₂ hc₂Rp hc₂o hc₂inj hc₂R hcov₂ hRpc₂ hrim₂
        S hS)
      haA hbA hcomm hgen (hbA' (hsubD (hR₂B.trans hBRp))) hmal cB
      (fun u => ⟨(Canon.circlePath u, 0), show |(0 : ℝ)| < 1 by simp, rfl⟩) ψ hn0 hn.symm
  have hcore : coreClass η ≠ 1 := fun e => hord (e ▸ IsOfFinOrder.one)
  obtain ⟨S, t, E, hS, hSinj, hE0, hEB, hE1⟩ :=
    exists_annulus_of_bandTree hirr η hη hηB hcore hlev hD₂ hR₂c hR₂B hBo hdisjB htree₂
  let r : C(Circle, X) := ⟨fun z => E (z, 1), by fun_prop⟩
  let e : C(Circle, Circle × ℝ) :=
    ⟨fun z => hB.toHomeomorph.symm ⟨r z, hE1 z⟩, by fun_prop⟩
  have heB : ∀ z, B (e z) = r z := fun z =>
    congrArg Subtype.val (hB.toHomeomorph.apply_symm_apply ⟨r z, hE1 z⟩)
  have hei : Injective e := fun z w h => congrArg Prod.fst (E.injective (Subtype.ext
    (show r z = r w by rw [← heB, ← heB, h])))
  have hrne := curveClass_rim_ne_one E hE0 hcore r fun z => rfl
  have hene : Canon.curveClass e ≠ 1 := fun h => hrne <| by
    have h' := (congrArg (FundamentalGroup.map B (e 1)) h).trans
      (map_one (FundamentalGroup.map B (e 1)))
    have h2 : ∀ c : C(Circle, X), c = B.comp e → Canon.curveClass c = 1 := by
      rintro _ rfl
      exact h'
    exact h2 r (ContinuousMap.ext fun z => (heB z).symm)
  obtain ⟨α, hα⟩ := exists_conj_curveClass e hei hene
  let αX : Path (B (1, 0)) (r 1) := (α.map B.continuous).cast rfl (heB 1).symm
  let ρ : Path y (r 1) := (θ.trans χ).trans αX
  set rX := FundamentalGroup.fromPath
    (((qmk αX).trans (Canon.curveClass r).toPath).trans (qmk αX).symm)
  have hrX : rX = coreClass B ∨ rX = (coreClass B)⁻¹ := by
    have key : rX = FundamentalGroup.map B ((1 : Circle), (0 : ℝ)) (FundamentalGroup.fromPath
        (((qmk α).trans (Canon.curveClass e).toPath).trans (qmk α).symm)) := by
      show ((qmk αX).trans (qmk (Canon.circlePath.map r.continuous))).trans (qmk αX).symm =
        (((qmk α).trans (qmk (Canon.circlePath.map e.continuous))).trans (qmk α).symm).map B
      rw [← Path.Homotopic.Quotient.mk_symm, ← Path.Homotopic.Quotient.mk_trans,
        ← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_symm,
        ← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_trans,
        ← Path.Homotopic.Quotient.mk_map]
      refine congrArg qmk (Path.ext (funext fun u => ?_))
      simp only [αX, Path.map_coe, Path.cast_coe, comp_apply, Path.trans_apply, Path.symm_apply]
      split_ifs <;> simp [heB]
    rcases hα with h | h
    · exact Or.inl (key.trans (congrArg (FundamentalGroup.map B ((1 : Circle), (0 : ℝ))) h))
    · exact Or.inr ((key.trans (congrArg (FundamentalGroup.map B ((1 : Circle), (0 : ℝ))) h)).trans
        (map_inv (FundamentalGroup.map B ((1 : Circle), (0 : ℝ))) _))
  obtain ⟨ε, hε, hrX'⟩ : ∃ ε : ℤ, ε ≠ 0 ∧ rX = coreClass B ^ ε := by
    rcases hrX with h | h
    exacts [⟨1, one_ne_zero, by rw [h, zpow_one]⟩, ⟨-1, by norm_num, by rw [h, zpow_neg_one]⟩]
  obtain ⟨ζ, hζ⟩ := Path.Homotopic.Quotient.mk_surjective (q.trans (qmk θ).symm)
  let conjζ := FundamentalGroup.fundamentalGroupMulEquivOfPath ζ.symm
  refine ⟨S, t, E, r, ρ, m, ε * n, hS, hSinj, hE0, hEB, fun z => rfl, fun z => hBRp (hE1 z), ?_,
    hm, mul_ne_zero hε hn0, conjζ.injective ?_⟩
  · intro u
    have hu : ρ u ∈ range ρ := mem_range_self u
    simp only [ρ, Path.trans_range] at hu
    rcases hu with (⟨v, hv⟩ | ⟨v, hv⟩) | ⟨v, hv⟩
    exacts [hv ▸ hθ v, hv ▸ hχ v, hv ▸ hBRp (mem_range_self _)]
  · rw [map_zpow, map_zpow]
    have hL : conjζ (FundamentalGroup.fromPath (qmk l)) = coreClass η ^ m := by
      refine (mulEquivOfPath_symm_apply ζ _).trans ?_
      rw [hζ]
      exact hθl
    have hρ : conjζ (FundamentalGroup.fromPath
        (((qmk ρ).trans (Canon.curveClass r).toPath).trans (qmk ρ).symm)) = conjψ rX := by
      refine (mulEquivOfPath_symm_apply ζ _).trans
        (Eq.trans ?_ (mulEquivOfPath_symm_apply ψ _).symm)
      rw [hζ, hψ]
      refine congrArg FundamentalGroup.fromPath ?_
      show _ = ((q.trans (qmk χ)).trans
        (((qmk αX).trans (Canon.curveClass r).toPath).trans (qmk αX).symm)).trans
          (q.trans (qmk χ)).symm
      have hsymm : ∀ {x y : X} (p : Quotient x y), p.symm.symm = p := fun p => by
        induction p using Path.Homotopic.Quotient.ind with | mk p => ?_
        rw [← Path.Homotopic.Quotient.mk_symm, ← Path.Homotopic.Quotient.mk_symm, Path.symm_symm]
      simp only [ρ, Path.Homotopic.Quotient.mk_trans, symm_trans_eq, hsymm,
        Path.Homotopic.Quotient.trans_assoc, symm_trans_cancel]
    rw [hρ, hL, hrX', map_zpow, hcB, ← zpow_mul, ← zpow_mul, ← zpow_mul]
    ring_nf

end AnnulusLemma
