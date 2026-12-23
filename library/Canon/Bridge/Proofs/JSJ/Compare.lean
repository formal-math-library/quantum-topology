import Canon.Bridge.Proofs.Hyperbolic.Knot
import Canon.Bridge.Proofs.JSJ.Cut
import Canon.Bridge.Proofs.JSJ.GroupVolume
import Canon.Bridge.Proofs.JSJ.TreeAction
import Canon.Other.Proofs.Lemmas.Manifold.Open.Submanifold

/-!
# Comparing the hyperbolic pieces of two cuts

Let two cuts of a connected orientable 3-manifold along π₁-injective tori have pieces that are
Seifert fibred or have a hyperbolic volume. The group of a hyperbolic piece of one fixes exactly
one vertex of the tree of the other. When that vertex never lies over a Seifert piece, the two
vertices have the same stabiliser, so the hyperbolic pieces correspond with equal groups, hence
with equal volumes, and the total volumes agree.

## Main results

* `Canon.IsUniformizingGroup.nonempty_mulEquiv_fundamentalGroup`
* `Manifold3.JSJBridge.tsum_volume_eq_of_cuts`
-/

noncomputable section

open Set Topology MeasureTheory
open Path.Homotopic.Quotient renaming mk → qmk
open scoped ENNReal MatrixGroups

namespace Canon

open UpperHalfSpace3

/-- A uniformizing group is the fundamental group of the space that it uniformizes. -/
theorem IsUniformizingGroup.nonempty_mulEquiv_fundamentalGroup
    {Γ : Subgroup (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)} {X : Type*} [TopologicalSpace X]
    (hΓ : IsUniformizingGroup Γ X) (x : X) : Nonempty (FundamentalGroup X x ≃* Γ) := by
  obtain ⟨φ⟩ := hΓ.nonempty_homeomorph
  have := hΓ.properlyDiscontinuous
  have : IsCancelSMul Γ UpperHalfSpace3 :=
    isCancelSMul_iff_eq_one_of_smul_eq.2 hΓ.eq_one_of_smul_eq
  set q := ⇑φ.symm ∘ Quotient.mk (MulAction.orbitRel Γ UpperHalfSpace3)
  have hq : IsQuotientCoveringMap q Γ :=
    (isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul
      (G := Γ) (E := UpperHalfSpace3)).homeomorph_comp φ.symm
  obtain ⟨p, hp⟩ := hq.surjective x
  exact ⟨(hq.fundamentalGroupEquiv ⟨p, hp⟩).trans (MulEquiv.inv' Γ).symm⟩

end Canon

namespace Manifold3.JSJBridge

open Canon

variable {M : Type*} [TopologicalSpace M] {x₀ : M}

/-- The components of the complement of a cut that have a hyperbolic volume. -/
def hyperbolicComponents (C : TwoSidedCut M) : Set (Set M) :=
  {P | P ∈ connectedComponentIn C.surfaceᶜ '' C.surfaceᶜ ∧ ∃ v : ℝ, HasHyperbolicVolume P v}

/-- A vertex of the tree of a cut lies over a component of the complement. -/
def IsOver (C : TwoSidedCut M) (v : Piece x₀ C.surfaceᶜ) (P : Set M) : Prop :=
  ∃ (x : M) (hx : x ∈ C.surfaceᶜ) (γ : Path x₀ x),
    Piece.of hx (qmk γ) = v ∧ connectedComponentIn C.surfaceᶜ x = P

/-- The components of the complement without a hyperbolic volume are Seifert fibred. -/
def HasGeometricPieces (C : TwoSidedCut M) : Prop :=
  ∀ P ∈ connectedComponentIn C.surfaceᶜ '' C.surfaceᶜ,
    IsSeifertFibred P ∨ ∃ v : ℝ, HasHyperbolicVolume P v

/-- The group of a hyperbolic piece of the first cut fixes no vertex over a Seifert piece of the
second. -/
def ExcludesSeifert (x₀ : M) (C D : TwoSidedCut M) : Prop :=
  ∀ (v : Piece x₀ C.surfaceᶜ) (P : Set M) (w : Piece x₀ D.surfaceᶜ) (Q : Set M),
    IsOver C v P → P ∈ hyperbolicComponents C → IsOver D w Q → IsSeifertFibred Q →
      ¬ MulAction.stabilizer (FundamentalGroup M x₀) v ≤
        MulAction.stabilizer (FundamentalGroup M x₀) w

variable [T2Space M] [PathConnectedSpace M] [LocallyPathConnectedSpace M]

omit [T2Space M] [LocallyPathConnectedSpace M] in
/-- Every component has a vertex over it. -/
theorem exists_isOver (C : TwoSidedCut M) {P : Set M}
    (hP : P ∈ connectedComponentIn C.surfaceᶜ '' C.surfaceᶜ) :
    ∃ v : Piece x₀ C.surfaceᶜ, IsOver C v P :=
  let ⟨x, hx, h⟩ := hP
  ⟨_, x, hx, PathConnectedSpace.somePath x₀ x, rfl, h⟩

omit [T2Space M] [PathConnectedSpace M] [LocallyPathConnectedSpace M] in
/-- Every vertex lies over a component. -/
theorem exists_component (C : TwoSidedCut M) (v : Piece x₀ C.surfaceᶜ) :
    ∃ P ∈ connectedComponentIn C.surfaceᶜ '' C.surfaceᶜ, IsOver C v P := by
  obtain ⟨x, hx, p, rfl⟩ := v.exists_of
  obtain ⟨γ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective p
  exact ⟨_, mem_image_of_mem _ hx, x, hx, γ, rfl, rfl⟩

omit [PathConnectedSpace M] in
/-- Vertices over one component are in one orbit. -/
theorem IsOver.exists_smul_eq {C : TwoSidedCut M} {v v' : Piece x₀ C.surfaceᶜ} {P : Set M}
    (h : IsOver C v P) (h' : IsOver C v' P) : ∃ g : FundamentalGroup M x₀, g • v = v' := by
  obtain ⟨x, hx, γ, rfl, rfl⟩ := h
  obtain ⟨y, hy, δ, rfl, hP⟩ := h'
  exact (C.exists_smul_eq_iff hx hy _ _).2 hP.symm

omit [PathConnectedSpace M] in
/-- Vertices in one orbit lie over one component. -/
theorem IsOver.eq_of_smul_eq {C : TwoSidedCut M} {v v' : Piece x₀ C.surfaceᶜ} {P P' : Set M}
    (h : IsOver C v P) (h' : IsOver C v' P') {g : FundamentalGroup M x₀} (hg : g • v = v') :
    P = P' := by
  obtain ⟨x, hx, γ, rfl, rfl⟩ := h
  obtain ⟨y, hy, δ, rfl, rfl⟩ := h'
  exact (C.exists_smul_eq_iff hx hy _ _).1 ⟨g, hg⟩

variable (hM : IsOrientableManifold 3 M)
  (hloc : ∀ x : M, ∃ N ∈ 𝓝 x, ∀ (a : M) (l : Path a a), range l ⊆ N →
    l.Homotopic (Path.refl a))

omit [PathConnectedSpace M] in
include hM in
/-- The stabiliser of a vertex over a hyperbolic component is a uniformizing group of its
covolume. -/
theorem exists_group_of_isOver (C : TwoSidedCut M) (hinj : IsPi1Injective C.surface)
    {v : Piece x₀ C.surfaceᶜ} {P : Set M} (h : IsOver C v P) {r : ℝ}
    (hr : HasHyperbolicVolume P r) :
    ∃ (Γ : Subgroup (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)) (s : Set UpperHalfSpace3),
      IsUniformizingGroup Γ P ∧
      (∀ γ : Γ, ∃ A : SL(2, ℂ), UpperHalfSpace3.toIsometryEquiv A = γ.1) ∧
      IsFundamentalDomain Γ s UpperHalfSpace3.hyperbolicMeasure ∧
      UpperHalfSpace3.hyperbolicMeasure s = ENNReal.ofReal r ∧
      Nonempty (Γ ≃* MulAction.stabilizer (FundamentalGroup M x₀) v) := by
  obtain ⟨x, hx, γ, rfl, rfl⟩ := h
  obtain ⟨-, Γ, hΓ, s, hs, hsr⟩ := hr
  have hopen : IsOpen (connectedComponentIn C.surfaceᶜ x) :=
    C.isCompact.isClosed.isOpen_compl.connectedComponentIn
  have : Nonempty ↥(connectedComponentIn C.surfaceᶜ x) := ⟨⟨x, mem_connectedComponentIn hx⟩⟩
  have hor := hM.of_isOpenEmbedding hopen.isOpenEmbedding_subtypeVal
  obtain ⟨e⟩ := C.nonempty_stabilizer_mulEquiv hM.1 hinj hx γ
  obtain ⟨φ⟩ := hΓ.nonempty_mulEquiv_fundamentalGroup
    (⟨x, mem_connectedComponentIn hx⟩ : ↥(connectedComponentIn C.surfaceᶜ x))
  exact ⟨Γ, s, hΓ, fun δ => (hΓ.exists_eq_toIsometryEquiv hor δ.2).imp fun _ h => h.symm,
    hs, hsr, ⟨(e.trans φ).symm⟩⟩

include hM hloc in
/-- The group of a hyperbolic piece fixes exactly one vertex of the tree of any cut along
π₁-injective sets with abelian groups. -/
theorem existsUnique_fixed_of_isOver (C D : TwoSidedCut M) (hinj : IsPi1Injective C.surface)
    (hcomm : ∀ (x : D.surface) (a b : FundamentalGroup D.surface x), Commute a b)
    {v : Piece x₀ C.surfaceᶜ} {P : Set M} (h : IsOver C v P)
    (hP : P ∈ hyperbolicComponents C) :
    ∃! w : Piece x₀ D.surfaceᶜ, ∀ g ∈ MulAction.stabilizer (FundamentalGroup M x₀) v,
      g • w = w := by
  obtain ⟨-, r, hr⟩ := hP
  obtain ⟨Γ, s, hΓ, hlift, hs, hsr, ⟨e⟩⟩ := exists_group_of_isOver hM C hinj h hr
  let f := (MulAction.stabilizer (FundamentalGroup M x₀) v).subtype.comp e.toMonoidHom
  let : MulAction Γ (Piece x₀ D.surfaceᶜ) := MulAction.compHom _ f
  obtain ⟨w, hw, huniq⟩ := existsUnique_fixed_vertex hΓ hlift hs
    (hsr.trans_ne ENNReal.ofReal_ne_top) (D.isTree_graph (x₀ := x₀) hloc)
    (fun γ _ _ hab => D.preservesAdj (f γ) hab)
    (fun a b hab γ δ h1 h2 h3 h4 => by
      have hc : Commute (f γ) (f δ) := D.commute_of_fix_edge hloc hcomm hab h1 h2 h3 h4
      exact (Subtype.val_injective.comp e.injective)
        (by simpa [f, commute_iff_eq] using hc.eq))
  refine ⟨w, fun g hg => ?_, fun w' hw' => huniq w' fun γ => hw' _ (e γ).2⟩
  have h1 : f (e.symm ⟨g, hg⟩) • w = w := hw (e.symm ⟨g, hg⟩)
  simpa [f] using h1

/-- A component of one cut corresponds to one of another when vertices over them have the same
stabiliser. -/
def Matches (x₀ : M) (C D : TwoSidedCut M) (P Q : Set M) : Prop :=
  ∃ (v : Piece x₀ C.surfaceᶜ) (w : Piece x₀ D.surfaceᶜ), IsOver C v P ∧ IsOver D w Q ∧
    MulAction.stabilizer (FundamentalGroup M x₀) v = MulAction.stabilizer (FundamentalGroup M x₀) w

omit [T2Space M] [PathConnectedSpace M] [LocallyPathConnectedSpace M] in
/-- The correspondence is symmetric. -/
theorem Matches.symm {C D : TwoSidedCut M} {P Q : Set M} (h : Matches x₀ C D P Q) :
    Matches x₀ D C Q P :=
  let ⟨v, w, hv, hw, he⟩ := h
  ⟨w, v, hw, hv, he.symm⟩

include hM hloc in
/-- A hyperbolic piece corresponds to some hyperbolic piece of another cut. -/
theorem exists_matches (C D : TwoSidedCut M) (hinj : IsPi1Injective C.surface)
    (hinj' : IsPi1Injective D.surface)
    (hcomm : ∀ (x : C.surface) (a b : FundamentalGroup C.surface x), Commute a b)
    (hcomm' : ∀ (x : D.surface) (a b : FundamentalGroup D.surface x), Commute a b)
    (hgeo : HasGeometricPieces D) (hexcl : ExcludesSeifert x₀ C D) {P : Set M}
    (hP : P ∈ hyperbolicComponents C) :
    ∃ Q ∈ hyperbolicComponents D, Matches x₀ C D P Q := by
  obtain ⟨v, hv⟩ := exists_isOver (x₀ := x₀) C hP.1
  obtain ⟨w, hw, -⟩ := existsUnique_fixed_of_isOver hM hloc C D hinj hcomm' hv hP
  obtain ⟨Q, hQ, hwQ⟩ := exists_component D w
  have hQh : Q ∈ hyperbolicComponents D :=
    ⟨hQ, (hgeo Q hQ).resolve_left fun hs => hexcl v P w Q hv hP hwQ hs hw⟩
  obtain ⟨v', hv', -⟩ := existsUnique_fixed_of_isOver hM hloc D C hinj' hcomm hwQ hQh
  obtain rfl : v' = v := (existsUnique_fixed_of_isOver hM hloc C C hinj hcomm hv hP).unique
    (fun g hg => hv' g (hw g hg)) (fun g hg => hg)
  exact ⟨Q, hQh, v', w, hv, hwQ, le_antisymm hw hv'⟩

include hM hloc in
/-- A hyperbolic piece corresponds to at most one piece of another cut. -/
theorem Matches.eq (C D : TwoSidedCut M) (hinj : IsPi1Injective C.surface)
    (hcomm' : ∀ (x : D.surface) (a b : FundamentalGroup D.surface x), Commute a b)
    {P Q Q' : Set M} (hP : P ∈ hyperbolicComponents C) (h : Matches x₀ C D P Q)
    (h' : Matches x₀ C D P Q') : Q = Q' := by
  obtain ⟨v, w, hv, hw, he⟩ := h
  obtain ⟨v', w', hv', hw', he'⟩ := h'
  obtain ⟨g, rfl⟩ := hv.exists_smul_eq hv'
  refine hw.eq_of_smul_eq hw' (g := g) ?_
  refine (existsUnique_fixed_of_isOver hM hloc C D hinj hcomm' hv' hP).unique (fun k hk => ?_)
    fun k hk => (he' ▸ hk : k ∈ MulAction.stabilizer (FundamentalGroup M x₀) w')
  have hk' : g⁻¹ * k * g ∈ MulAction.stabilizer (FundamentalGroup M x₀) v := by
    rw [MulAction.mem_stabilizer_iff, mul_smul, mul_smul, inv_smul_eq_iff]
    exact hk
  rw [he, MulAction.mem_stabilizer_iff, mul_smul, mul_smul, inv_smul_eq_iff] at hk'
  exact hk'

omit [PathConnectedSpace M] in
include hM in
/-- Corresponding hyperbolic pieces have equal volumes. -/
theorem Matches.volume_eq {C D : TwoSidedCut M} (hinj : IsPi1Injective C.surface)
    (hinj' : IsPi1Injective D.surface) {P Q : Set M} (hP : P ∈ hyperbolicComponents C)
    (hQ : Q ∈ hyperbolicComponents D) (h : Matches x₀ C D P Q) :
    Hyperbolic.volume ↥P = Hyperbolic.volume ↥Q := by
  obtain ⟨v, w, hv, hw, he⟩ := h
  obtain ⟨hPc, r, hr⟩ := hP
  obtain ⟨hQc, r', hr'⟩ := hQ
  have hor : ∀ {E : TwoSidedCut M} {S : Set M}, S ∈ connectedComponentIn E.surfaceᶜ '' E.surfaceᶜ →
      IsOrientableManifold 3 S := by
    rintro E _ ⟨x, hx, rfl⟩
    have : Nonempty ↥(connectedComponentIn E.surfaceᶜ x) := ⟨⟨x, mem_connectedComponentIn hx⟩⟩
    exact hM.of_isOpenEmbedding
      E.isCompact.isClosed.isOpen_compl.connectedComponentIn.isOpenEmbedding_subtypeVal
  rw [Hyperbolic.volume_eq_ofReal_of_hasHyperbolicVolume (hor hPc) hr,
    Hyperbolic.volume_eq_ofReal_of_hasHyperbolicVolume (hor hQc) hr']
  obtain ⟨Γ, s, hΓ, hlift, hs, hsr, ⟨e⟩⟩ := exists_group_of_isOver hM C hinj hv hr
  obtain ⟨Γ', s', hΓ', hlift', hs', hsr', ⟨e'⟩⟩ := exists_group_of_isOver hM D hinj' hw hr'
  rw [← hsr, ← hsr']
  exact hΓ.measure_eq_of_mulEquiv hΓ' hlift hlift'
    ((e.trans (MulEquiv.subgroupCongr he)).trans e'.symm) hs hs'
    (hsr.trans_ne ENNReal.ofReal_ne_top) (hsr'.trans_ne ENNReal.ofReal_ne_top)

include hM hloc in
/-- Two cuts with geometric pieces have the same total hyperbolic volume, provided that no group
of a hyperbolic piece of one fixes a vertex over a Seifert piece of the other. -/
theorem tsum_volume_eq_of_cuts (x₀ : M) (C D : TwoSidedCut M) (hinj : IsPi1Injective C.surface)
    (hinj' : IsPi1Injective D.surface)
    (hcomm : ∀ (x : C.surface) (a b : FundamentalGroup C.surface x), Commute a b)
    (hcomm' : ∀ (x : D.surface) (a b : FundamentalGroup D.surface x), Commute a b)
    (hgeoC : HasGeometricPieces C) (hgeoD : HasGeometricPieces D)
    (hexcl : ExcludesSeifert x₀ C D) (hexcl' : ExcludesSeifert x₀ D C) :
    ∑' P : hyperbolicComponents C, Hyperbolic.volume ↥P.1 =
      ∑' Q : hyperbolicComponents D, Hyperbolic.volume ↥Q.1 := by
  choose f hf hfm using fun P : hyperbolicComponents C =>
    exists_matches hM hloc C D hinj hinj' hcomm hcomm' hgeoD hexcl P.2
  let F : hyperbolicComponents C → hyperbolicComponents D := fun P => ⟨f P, hf P⟩
  have hbij : Function.Bijective F := by
    refine ⟨fun P P' hPP => Subtype.ext ?_, fun Q => ?_⟩
    · have h : f P = f P' := congrArg Subtype.val hPP
      exact Matches.eq hM hloc D C hinj' hcomm (hf P) (hfm P).symm (h ▸ (hfm P').symm)
    · obtain ⟨P, hP, hm⟩ := exists_matches hM hloc D C hinj' hinj hcomm' hcomm hgeoC hexcl' Q.2
      exact ⟨⟨P, hP⟩, Subtype.ext (Matches.eq hM hloc C D hinj hcomm' hP (hfm ⟨P, hP⟩) hm.symm)⟩
  refine Eq.trans (tsum_congr fun P => (hfm P).volume_eq hM hinj hinj' P.2 (hf P)) ?_
  exact (Equiv.ofBijective F hbij).tsum_eq fun Q : hyperbolicComponents D =>
    Hyperbolic.volume ↥Q.1

end Manifold3.JSJBridge

end
