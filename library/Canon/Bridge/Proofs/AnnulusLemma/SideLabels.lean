/-
Sides of cuts for the trivial subgroup along the lifts of boundary regions.
-/
import Canon.Bridge.Proofs.TorusTheorem.Homology.Deck
import Canon.Lemmas.Covering.PreimageComponent
import Canon.Lemmas.Jordan.Eilenberg
import Canon.Lemmas.TorusTheorem.Cut
import Canon.Other.Proofs.Lemmas.Manifold.DehnLemma.BoundaryCurve
import Canon.Other.Proofs.Lemmas.Manifold.Surface.OpenPlane
import Canon.Other.Proofs.Lemmas.Topology.CoveringSecondCountable
import Mathlib.Topology.Compactness.SigmaCompact

/-!
# Sides of a cut along the lifts of a region

Let `D` be a subset of a surface `B` in a space `M` and `Z` a cut of the pieces over `D` for the
trivial subgroup: two pieces are separated by finitely many translates of `Z` only. If two pieces
have a fixing element of infinite order in common, no translate separates them. So the pieces
that meet one lift of a region with cyclic group are on one side. The same holds for a region `U`
with compact core `R` outside `D` that is injective on fundamental groups and whose part in `D`
carries loops of infinite order everywhere: a lift of `U` is a plane, the places where
neighbouring labels differ lie in a compact set, its complement has an unbounded connected part,
and every piece reaches into that part.

## Main results

* `AnnulusLemma.finite_deck_meets`: compact sets meet finitely many of their translates.
* `AnnulusLemma.mem_iff_of_isCyclic`: one side along a lift of a region with cyclic group.
* `AnnulusLemma.mem_iff_of_injective`: one side along a lift of an injective region.
-/

open Set Topology Filter Function
open Path.Homotopic.Quotient renaming mk → qmk
open scoped Classical

noncomputable section

namespace AnnulusLemma

open TorusTheorem (IsCut)

/-- A cut for the trivial subgroup separates two points after finitely many translations only. -/
theorem finite_separating {G W : Type*} [Group G] [MulAction G W] {Z : Set W}
    (hZ : IsCut (⊥ : Subgroup G) Z) (w w' : W) :
    {g : G | ¬ (g • w ∈ Z ↔ g • w' ∈ Z)}.Finite := by
  obtain ⟨F, hF⟩ := hZ.2 w w'
  refine F.finite_toSet.subset fun g hg => ?_
  obtain ⟨f, hf, hgf⟩ := hF g hg
  rw [Subgroup.mem_bot, mul_inv_eq_one] at hgf
  exact hgf ▸ hf

/-- Two points with a fixing element of infinite order in common are on one side of a cut for the
trivial subgroup. -/
theorem mem_iff_of_smul_eq {G W : Type*} [Group G] [MulAction G W] {Z : Set W}
    (hZ : IsCut (⊥ : Subgroup G) Z) {w w' : W} {g : G} (hg : ¬ IsOfFinOrder g)
    (hw : g • w = w) (hw' : g • w' = w') : w ∈ Z ↔ w' ∈ Z := by
  by_contra hne
  refine (Set.infinite_range_of_injective (injective_pow_iff_not_isOfFinOrder.2 hg))
    ((finite_separating hZ w w').subset ?_)
  rintro _ ⟨n, rfl⟩
  have hs : ∀ (v : W), g • v = v → g ^ n • v = v := fun v hv => by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, mul_smul, hv, ih]
  simpa [hs w hw, hs w' hw'] using hne

/-- A space with a local homeomorphism to a surface has plane charts. -/
theorem hasPlaneCharts_of_isLocalHomeomorph {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (hY : Canon.HasPlaneCharts Y) {f : X → Y} (hf : IsLocalHomeomorph f) :
    Canon.HasPlaneCharts X := fun x => by
  obtain ⟨φ, hx, -⟩ := hf x
  obtain ⟨e, he⟩ := hY (φ x)
  exact ⟨φ.trans e, hx, he⟩

/-- A surface is locally compact. -/
theorem locallyCompactSpace_of_hasPlaneCharts {X : Type*} [TopologicalSpace X]
    (hX : Canon.HasPlaneCharts X) : LocallyCompactSpace X := by
  choose e he using hX
  let _ : ChartedSpace ℂ X :=
    { atlas := range e
      chartAt := e
      mem_chart_source := he
      chart_mem_atlas := mem_range_self }
  exact ChartedSpace.locallyCompactSpace ℂ X

variable {M T : Type*} [TopologicalSpace M] [TopologicalSpace T] {p : T → M}
  (hp : Canon.IsUniversalCover p)

include hp in
/-- Compact sets of a universal cover meet finitely many of their translates. -/
theorem finite_deck_meets [T2Space M] [LocallyPathConnectedSpace T] {K K' : Set T}
    (hK : IsCompact K) (hK' : IsCompact K') :
    {δ : Canon.deckTransformations p | ∃ y ∈ K, δ • y ∈ K'}.Finite := by
  have := hp.simplyConnectedSpace
  set C : Set (T × T) := {q | p q.1 = p q.2} ∩ K ×ˢ K'
  have hC : IsCompact C := (hK.prod hK').inter_left
    (isClosed_eq (hp.isCoveringMap.continuous.comp continuous_fst)
      (hp.isCoveringMap.continuous.comp continuous_snd))
  have hloc : ∀ q ∈ C, ∃ δ : Canon.deckTransformations p, ∀ᶠ r in 𝓝 q,
      p r.1 = p r.2 → δ • r.1 = r.2 := by
    rintro ⟨y, z⟩ ⟨hyz, -⟩
    obtain ⟨δ, hδ⟩ := Canon.exists_deckTransformation_apply_eq hp.isCoveringMap
      (show p z = p y from hyz.symm)
    obtain ⟨φ, hz, hφ⟩ := hp.isCoveringMap.isLocalHomeomorph z
    have h1 : ∀ᶠ r in 𝓝 (y, z), δ • r.1 ∈ φ.source :=
      (δ.1.continuous.comp continuous_fst).continuousAt.preimage_mem_nhds
        (φ.open_source.mem_nhds (show δ.1 y ∈ φ.source from (show δ.1 y = z from hδ).symm ▸ hz))
    have h2 : ∀ᶠ r in 𝓝 (y, z), r.2 ∈ φ.source :=
      continuous_snd.continuousAt.preimage_mem_nhds (φ.open_source.mem_nhds hz)
    refine ⟨δ, (h1.and h2).mono fun r hr e => φ.injOn hr.1 hr.2 ?_⟩
    rw [← hφ]
    exact (δ.2 r.1).trans e
  choose δ hδ using hloc
  obtain ⟨t, hcov⟩ := hC.elim_nhds_subcover'
    (fun q hq => {r | p r.1 = p r.2 → δ q hq • r.1 = r.2}) hδ
  refine ((t.image fun q : C => δ q.1 q.2).finite_toSet).subset fun ε ⟨y, hy, hεy⟩ => ?_
  obtain ⟨q, hq, hqr⟩ := mem_iUnion₂.1 (hcov (show (y, ε • y) ∈ C from
    ⟨(ε.2 y).symm, hy, hεy⟩))
  have he : δ q.1 q.2 • y = ε • y := hqr (ε.2 y).symm
  have h1 : (ε⁻¹ * δ q.1 q.2) • y = y := by rw [mul_smul, he, inv_smul_smul]
  exact Finset.mem_image.2 ⟨q, hq,
    (inv_mul_eq_one.1 (TorusTheorem.eq_one_of_smul_eq hp h1)).symm⟩

variable (w₀ : T)

include hp in
/-- A loop below gives a deck transformation that moves its starting point along its lift. -/
theorem exists_deck_of_loop [LocallyPathConnectedSpace T] {A : Set M} {t : T}
    (γ : Path (p t) (p t)) (hγ : ∀ u, γ u ∈ A) :
    ∃ δ : Canon.deckTransformations p, JoinedIn (p ⁻¹' A) t (δ • t) ∧
      hp.deckLoop t δ = (FundamentalGroup.fromPath (qmk γ))⁻¹ := by
  have := hp.simplyConnectedSpace
  have cov := hp.isCoveringMap
  set Γ := cov.liftPath γ t γ.source
  have hΓ : ∀ u, p (Γ u) = γ u := fun u => congrFun (cov.liftPath_lifts ..) u
  obtain ⟨δ, hδ⟩ := Canon.exists_deckTransformation_apply_eq cov
    (show p (Γ 1) = p t from (hΓ 1).trans γ.target)
  let Γ' : Path t (δ • t) := ⟨Γ, cov.liftPath_zero .., hδ.symm⟩
  refine ⟨δ, ⟨Γ', fun u => show p (Γ u) ∈ A from (hΓ u).symm ▸ hγ u⟩, ?_⟩
  rw [Canon.IsUniversalCover.deckLoop, hp.pathClass_eq Γ', ← Path.Homotopic.Quotient.mk_cast]
  congr 2
  exact congrArg qmk (Path.ext (funext hΓ))

include hp in
/-- The deck transformation of the end of a path over a set has its loop among the loops of the
set. -/
theorem deckLoop_mem_range {A : Set M} {t : T} (hy : p t ∈ A) {δ : Canon.deckTransformations p}
    (h : JoinedIn (p ⁻¹' A) t (δ • t)) : hp.deckLoop t δ ∈ (FundamentalGroup.map
      (⟨Subtype.val, continuous_subtype_val⟩ : C(A, M)) ⟨p t, hy⟩).range := by
  obtain ⟨Γ, hΓ⟩ := h
  let γ : Path (⟨p t, hy⟩ : A) ⟨p t, hy⟩ :=
    ⟨⟨fun u => ⟨p (Γ u), hΓ u⟩, by have := hp.isCoveringMap.continuous; fun_prop⟩,
      Subtype.ext (congrArg p Γ.source),
      Subtype.ext ((congrArg p Γ.target).trans (δ.2 t))⟩
  refine Subgroup.inv_mem_iff _ |>.1 ⟨FundamentalGroup.fromPath (qmk γ), ?_⟩
  rw [Canon.IsUniversalCover.deckLoop, inv_inv, hp.pathClass_eq Γ, ← Path.Homotopic.Quotient.mk_cast]
  rfl

omit [TopologicalSpace M] in
/-- A deck transformation along the sets moves joined points to joined points. -/
theorem joinedIn_smul {A : Set M} {t t' : T} (δ : Canon.deckTransformations p)
    (h : JoinedIn (p ⁻¹' A) t t') : JoinedIn (p ⁻¹' A) (δ • t) (δ • t') := by
  obtain ⟨Γ, hΓ⟩ := h
  exact ⟨Γ.map δ.1.continuous, fun u => show p (δ.1 (Γ u)) ∈ A from (δ.2 _).symm ▸ hΓ u⟩

omit [TopologicalSpace M] in
/-- A point and its image along the sets stay joined under powers. -/
theorem joinedIn_pow_smul {A : Set M} {t : T} {δ : Canon.deckTransformations p}
    (h : JoinedIn (p ⁻¹' A) t (δ • t)) (n : ℕ) : JoinedIn (p ⁻¹' A) t ((δ ^ n) • t) := by
  induction n with
  | zero => simpa using JoinedIn.refl h.source_mem
  | succ n ih => rw [pow_succ', mul_smul]; exact h.trans (joinedIn_smul δ ih)

omit [TopologicalSpace M] in
/-- A point and its image along the sets stay joined under integer powers. -/
theorem joinedIn_zpow_smul {A : Set M} {t : T} {δ : Canon.deckTransformations p}
    (h : JoinedIn (p ⁻¹' A) t (δ • t)) (n : ℤ) : JoinedIn (p ⁻¹' A) t ((δ ^ n) • t) := by
  have h' : JoinedIn (p ⁻¹' A) t (δ⁻¹ • t) := by
    simpa using (joinedIn_smul δ⁻¹ h).symm
  obtain ⟨m, rfl | rfl⟩ := n.eq_nat_or_neg
  · simpa using joinedIn_pow_smul h m
  · simpa using joinedIn_pow_smul h' m

/-- Every point of a part of a region carries a loop of infinite order in that part. -/
def HasInfiniteLoops (A : Set M) : Prop :=
  ∀ y ∈ A, ∃ γ : Path y y, (∀ u, γ u ∈ A) ∧
    ¬ IsOfFinOrder (FundamentalGroup.fromPath (qmk γ))

include hp in
/-- Over a part with loops of infinite order each point is moved along the part by a deck
transformation of infinite order. -/
theorem HasInfiniteLoops.exists_deck [LocallyPathConnectedSpace T] {A : Set M}
    (hA : HasInfiniteLoops A) {t : T} (ht : p t ∈ A) :
    ∃ δ : Canon.deckTransformations p, JoinedIn (p ⁻¹' A) t (δ • t) ∧ ¬ IsOfFinOrder δ := by
  obtain ⟨γ, hγ, hinf⟩ := hA _ ht
  obtain ⟨δ, hj, hδ⟩ := exists_deck_of_loop hp γ hγ
  refine ⟨δ, hj, fun hfin => hinf ?_⟩
  have := (MonoidHom.mk' (hp.deckLoop t) (TorusTheorem.deckLoop_mul hp t)).isOfFinOrder hfin
  rw [MonoidHom.mk'_apply, hδ] at this
  simpa using this.inv

include hp in
/-- Joined points have one piece, which a deck transformation along the set fixes. -/
theorem deckLoop_smul_pieceAt {A : Set M} {t : T} {δ : Canon.deckTransformations p}
    (h : JoinedIn (p ⁻¹' A) t (δ • t)) :
    hp.deckLoop w₀ δ • hp.pieceAt w₀ A t h.source_mem = hp.pieceAt w₀ A t h.source_mem := by
  rw [← TorusTheorem.pieceAt_smul hp w₀ δ (show p t ∈ A from h.source_mem)]
  exact ((hp.pieceAt_eq_iff w₀ h.source_mem h.target_mem).2 h).symm

variable {D : Set M}
  {Z : Set (Canon.Piece (p w₀) D)} (hZ : IsCut (⊥ : Subgroup (FundamentalGroup M (p w₀))) Z)

include hp hZ in
/-- **One side along a lift of a region with cyclic group**: the pieces that meet a lift of `U`
are all on one side of the cut. -/
theorem mem_iff_of_isCyclic [LocallyPathConnectedSpace T] {U : Set M}
    (hcyc : ∀ y : U, IsCyclic (FundamentalGroup.map
      (⟨Subtype.val, continuous_subtype_val⟩ : C(U, M)) y).range)
    (hloop : HasInfiniteLoops (U ∩ D)) {t t' : T} (ht : p t ∈ D) (ht' : p t' ∈ D)
    (hj : JoinedIn (p ⁻¹' U) t t') :
    hp.pieceAt w₀ D t ht ∈ Z ↔ hp.pieceAt w₀ D t' ht' ∈ Z := by
  obtain ⟨δ, hδ, hδi⟩ := hloop.exists_deck hp (show p t ∈ U ∩ D from ⟨hj.source_mem, ht⟩)
  obtain ⟨ε, hε, hεi⟩ := hloop.exists_deck hp (show p t' ∈ U ∩ D from ⟨hj.target_mem, ht'⟩)
  have hδU : JoinedIn (p ⁻¹' U) t (δ • t) := hδ.mono (preimage_mono inter_subset_left)
  have hεU : JoinedIn (p ⁻¹' U) t (ε • t) := hj.trans
    ((hε.mono (preimage_mono inter_subset_left)).trans (joinedIn_smul ε hj.symm))
  let φ : Canon.deckTransformations p →* FundamentalGroup M (p t) :=
    MonoidHom.mk' (hp.deckLoop t) (TorusTheorem.deckLoop_mul hp t)
  have hφ : Injective φ := (TorusTheorem.deckLoopEquiv hp t).injective
  obtain ⟨c, hc⟩ := (hcyc ⟨p t, hj.source_mem⟩).exists_generator
  obtain ⟨a, ha⟩ := hc ⟨φ δ, deckLoop_mem_range hp hj.source_mem hδU⟩
  obtain ⟨b, hb⟩ := hc ⟨φ ε, deckLoop_mem_range hp hj.source_mem hεU⟩
  have ha' : (c : FundamentalGroup M (p t)) ^ a = φ δ := congrArg Subtype.val ha
  have hb' : (c : FundamentalGroup M (p t)) ^ b = φ ε := congrArg Subtype.val hb
  have ha0 : a ≠ 0 := by
    rintro rfl
    exact hδi ((hφ (by simpa using ha'.symm : φ δ = φ 1)) ▸ IsOfFinOrder.one)
  have hb0 : b ≠ 0 := by
    rintro rfl
    exact hεi ((hφ (by simpa using hb'.symm : φ ε = φ 1)) ▸ IsOfFinOrder.one)
  have heq : δ ^ b = ε ^ a := hφ (by
    rw [map_zpow, map_zpow, ← ha', ← hb', ← zpow_mul, ← zpow_mul, mul_comm])
  have hinf : ¬ IsOfFinOrder (hp.deckLoop w₀ (δ ^ b)) := fun h => by
    have h' := (TorusTheorem.deckLoopEquiv hp w₀).symm.toMonoidHom.isOfFinOrder h
    rw [← TorusTheorem.deckLoopEquiv_apply, MulEquiv.coe_toMonoidHom,
      MulEquiv.symm_apply_apply] at h'
    obtain ⟨n, hn, hn1⟩ := isOfFinOrder_iff_zpow_eq_one.1 h'
    exact hδi (isOfFinOrder_iff_zpow_eq_one.2 ⟨b * n, mul_ne_zero hb0 hn, by rwa [zpow_mul]⟩)
  refine mem_iff_of_smul_eq hZ hinf ?_ ?_
  · exact deckLoop_smul_pieceAt hp w₀
      (joinedIn_zpow_smul (hδ.mono (preimage_mono inter_subset_right)) b)
  · rw [heq]
    exact deckLoop_smul_pieceAt hp w₀
      (joinedIn_zpow_smul (hε.mono (preimage_mono inter_subset_right)) a)

/-- A sheet of the cover over a small set near a point of `R`: it is open, its closure is compact,
lies over `U` where it lies over `B`, and all its points over `D` have one piece. -/
def IsSheet (B U : Set M) (S : Set T) : Prop :=
  IsOpen S ∧ IsCompact (closure S) ∧ closure S ∩ p ⁻¹' B ⊆ p ⁻¹' U ∧
    ∀ s ∈ S, ∀ s' ∈ S, ∀ (h : p s ∈ D) (h' : p s' ∈ D),
      hp.pieceAt w₀ D s h = hp.pieceAt w₀ D s' h'

include hp in
/-- Every point of `R` lies below a sheet. -/
theorem exists_isSheet [T2Space M] [LocallyCompactSpace M] {B R U : Set M} (hRB : R ⊆ B)
    (hRU : R ⊆ U) (hUo : IsOpen (Subtype.val ⁻¹' U : Set B))
    (hloc : ∀ x ∈ R, ∀ O : Set M, IsOpen O → x ∈ O → ∃ N : Set M, IsOpen N ∧ x ∈ N ∧ N ⊆ O ∧
      ∀ y ∈ N ∩ D, ∀ z ∈ N ∩ D, JoinedIn (O ∩ D) y z)
    {x : M} (hx : x ∈ R) : ∃ S : Set T, IsSheet hp w₀ (D := D) B U S ∧ p '' S ∈ 𝓝 x := by
  obtain ⟨s, rfl⟩ := hp.surjective x
  have cov := hp.isCoveringMap
  obtain ⟨φ, hs, hφ⟩ := cov.isLocalHomeomorph s
  subst hφ
  obtain ⟨U', hU'o, hU'⟩ := isOpen_induced_iff.1 hUo
  have hsU : φ s ∈ U' :=
    (Set.ext_iff.1 hU' ⟨φ s, hRB hx⟩).2 (hRU hx)
  obtain ⟨K, hK, hKi, hKsub⟩ := exists_compact_subset (φ.open_target.inter hU'o)
    ⟨φ.map_source hs, hsU⟩
  obtain ⟨N, hNo, hxN, hNO, hjoin⟩ := hloc _ hx _ isOpen_interior hKi
  have hcl : IsCompact (φ.symm '' K) :=
    hK.image_of_continuousOn (φ.continuousOn_symm.mono fun y hy => (hKsub hy).1)
  have : T2Space T := Canon.t2Space_of_isCoveringMap cov
  refine ⟨φ.symm '' N, ⟨φ.isOpen_image_symm_of_subset_target hNo fun y hy =>
      (hKsub (interior_subset (hNO hy))).1, ?_, ?_, ?_⟩, ?_⟩
  · exact hcl.closure_of_subset (image_mono fun y hy => interior_subset (hNO hy))
  · rintro z ⟨hz, hzB⟩
    obtain ⟨y, hy, rfl⟩ := closure_minimal (image_mono fun y hy => interior_subset (hNO hy))
      hcl.isClosed hz
    rw [mem_preimage, φ.right_inv (hKsub hy).1] at hzB ⊢
    exact (Set.ext_iff.1 hU' ⟨y, hzB⟩).1 (hKsub hy).2
  · rintro _ ⟨y, hy, rfl⟩ _ ⟨y', hy', rfl⟩ hd hd'
    have hyt : y ∈ φ.target := (hKsub (interior_subset (hNO hy))).1
    have hyt' : y' ∈ φ.target := (hKsub (interior_subset (hNO hy'))).1
    rw [hp.pieceAt_eq_iff]
    obtain ⟨η, hη⟩ := hjoin y ⟨hy, by simpa [φ.right_inv hyt] using hd⟩ y'
      ⟨hy', by simpa [φ.right_inv hyt'] using hd'⟩
    have hηt : ∀ u, η u ∈ φ.target := fun u => (hKsub (interior_subset (hη u).1)).1
    refine ⟨⟨⟨fun u => φ.symm (η u), φ.continuousOn_symm.comp_continuous η.continuous hηt⟩,
      congrArg φ.symm η.source, congrArg φ.symm η.target⟩, fun u => ?_⟩
    show φ (φ.symm (η u)) ∈ D
    rw [φ.right_inv (hηt u)]
    exact (hη u).2
  · refine mem_of_superset (hNo.mem_nhds hxN) fun y hy => ⟨φ.symm y, mem_image_of_mem _ hy, ?_⟩
    exact φ.right_inv (hKsub (interior_subset (hNO hy))).1

include hp hZ in
/-- **One side along a lift of an injective region**: the pieces that meet a lift of `U` are all
on one side of the cut. -/
theorem mem_iff_of_injective [T2Space M] [LocallyCompactSpace M] [SecondCountableTopology M]
    [LocallyPathConnectedSpace T] {B R U : Set M} (hB : Canon.HasPlaneCharts B) (hBc : IsClosed B)
    (hRc : IsCompact R) (hRU : R ⊆ U) (hUB : U ⊆ B) (hUo : IsOpen (Subtype.val ⁻¹' U : Set B))
    (hUc : IsPathConnected U)
    (hinj : ∀ y : U, Injective (FundamentalGroup.map
      (⟨Subtype.val, continuous_subtype_val⟩ : C(U, M)) y))
    (hUD : U ⊆ R ∪ D) (hDo : IsOpen (Subtype.val ⁻¹' D : Set B))
    (hloc : ∀ x ∈ R, ∀ O : Set M, IsOpen O → x ∈ O → ∃ N : Set M, IsOpen N ∧ x ∈ N ∧ N ⊆ O ∧
      ∀ y ∈ N ∩ D, ∀ z ∈ N ∩ D, JoinedIn (O ∩ D) y z)
    (hloop : HasInfiniteLoops (U ∩ D)) {t t' : T} (ht : p t ∈ D) (ht' : p t' ∈ D)
    (hj : JoinedIn (p ⁻¹' U) t t') :
    hp.pieceAt w₀ D t ht ∈ Z ↔ hp.pieceAt w₀ D t' ht' ∈ Z := by
  have := hp.simplyConnectedSpace
  have cov := hp.isCoveringMap
  have : T2Space T := Canon.t2Space_of_isCoveringMap cov
  have : SecondCountableTopology T := Canon.secondCountableTopology_of_isCoveringMap cov
  have hUP : Canon.HasPlaneCharts U := hasPlaneCharts_of_isLocalHomeomorph hB
    (IsOpenEmbedding.isLocalHomeomorph (f := inclusion hUB) ⟨IsEmbedding.inclusion hUB, by
      rwa [range_inclusion]⟩)
  have := hUP.locallyPathConnectedSpace
  have : PathConnectedSpace U := isPathConnected_iff_pathConnectedSpace.1 hUc
  have hres : IsCoveringMap (U.restrictPreimage p) := cov.restrictPreimage U
  have := hres.isLocalHomeomorph.locallyPathConnectedSpace
  have htU : p t ∈ U := hj.source_mem
  set P : Set T := connectedComponentIn (p ⁻¹' U) t
  have : SimplyConnectedSpace P := by
    have := cov.simplyConnectedSpace_component_inter_preimage (subset_refl U)
      (fun b => by
        rw [show (⟨inclusion (subset_refl U), _⟩ : C(U, U)) = ContinuousMap.id U from rfl]
        intro g
        exact ⟨g, by induction g using Path.Homotopic.Quotient.ind with | mk l => rfl⟩) hinj htU
    rwa [inter_eq_left.2 (connectedComponentIn_subset _ _)] at this
  have hPU : ∀ a ∈ P, p a ∈ U := connectedComponentIn_subset (p ⁻¹' U) t
  have hPimg : P = Subtype.val '' connectedComponent (⟨t, htU⟩ : p ⁻¹' U) :=
    connectedComponentIn_eq_image (show t ∈ p ⁻¹' U from htU)
  have hPjoin : ∀ z, JoinedIn (p ⁻¹' U) t z → z ∈ P := fun z ⟨Γ, hΓ⟩ =>
    (isPreconnected_range Γ.continuous).subset_connectedComponentIn ⟨0, Γ.source⟩
      (range_subset_iff.2 hΓ) ⟨1, Γ.target⟩
  have hPcl : ∀ z ∈ closure P, p z ∈ U → z ∈ P := by
    intro z hz hzU
    have hcl : IsClosed (connectedComponent (⟨t, htU⟩ : p ⁻¹' U)) := isClosed_connectedComponent
    rw [hPimg] at hz ⊢
    refine ⟨⟨z, hzU⟩, ?_, rfl⟩
    rw [← hcl.closure_eq, IsEmbedding.subtypeVal.closure_eq_preimage_closure_image]
    exact hz
  -- finitely many sheets
  choose! S hS hSx using fun x (hx : x ∈ R) =>
    exists_isSheet hp w₀ (D := D) (B := B) (fun x hx => hUB (hRU hx)) hRU hUo hloc hx
  obtain ⟨I, hIR, hRI⟩ := hRc.elim_nhds_subcover (fun x => p '' S x) hSx
  -- pieces to stand for the sheets
  let l : M → Canon.Piece (p w₀) D := fun i =>
    if h : ∃ s ∈ S i, p s ∈ D then hp.pieceAt w₀ D h.choose h.choose_spec.2
    else hp.pieceAt w₀ D t ht
  have hl : ∀ i ∈ I, ∀ s ∈ S i, ∀ h : p s ∈ D, l i = hp.pieceAt w₀ D s h := fun i hi s hs h => by
    have hex : ∃ s ∈ S i, p s ∈ D := ⟨s, hs, h⟩
    simp only [l, dif_pos hex]
    exact (hS i (hIR i hi)).2.2.2 _ hex.choose_spec.1 _ hs hex.choose_spec.2 h
  -- where neighbouring sheets are labelled differently
  let bad : M → M → Canon.deckTransformations p → Set (Canon.deckTransformations p) := fun i j δ =>
    {g | ¬ (hp.deckLoop w₀ g • l i ∈ Z ↔
      hp.deckLoop w₀ g • (hp.deckLoop w₀ δ • l j) ∈ Z)}
  have hbad : ∀ i j δ, (bad i j δ).Finite := fun i j δ =>
    (finite_separating hZ _ _).preimage (TorusTheorem.deckLoopEquiv hp w₀).injective.injOn
  let meets : M → M → Set (Canon.deckTransformations p) := fun i j =>
    {δ | ∃ y ∈ closure (S j), δ • y ∈ closure (S i)}
  let C : Set T := ⋃ i ∈ I, ⋃ j ∈ I, ⋃ δ ∈ meets i j, ⋃ g ∈ bad i j δ,
    (g • ·) '' closure (S i)
  have hC : IsCompact C := I.isCompact_biUnion fun i hi => I.isCompact_biUnion fun j hj =>
    (finite_deck_meets hp (hS j (hIR j hj)).2.1 (hS i (hIR i hi)).2.1).isCompact_biUnion
      fun δ _ => (hbad i j δ).isCompact_biUnion
        fun g _ => (hS i (hIR i hi)).2.1.image g.1.continuous
  have hCB : C ∩ p ⁻¹' B ⊆ p ⁻¹' U := by
    rintro z ⟨hz, hzB⟩
    simp only [C, mem_iUnion, mem_image] at hz
    obtain ⟨i, hi, -, -, -, -, g, -, s, hs, rfl⟩ := hz
    have hps : p (g • s) = p s := g.2 s
    rw [mem_preimage, hps] at hzB ⊢
    exact (hS i (hIR i hi)).2.2.1 ⟨hs, hzB⟩
  have hagree : ∀ i ∈ I, ∀ j ∈ I, ∀ (g h : Canon.deckTransformations p) (z : T),
      g⁻¹ • z ∈ S i → h⁻¹ • z ∈ S j → z ∉ C →
        (hp.deckLoop w₀ g • l i ∈ Z ↔ hp.deckLoop w₀ h • l j ∈ Z) := by
    intro i hi j hj g h z hgi hhj hz
    have hm : g⁻¹ * h ∈ meets i j := ⟨h⁻¹ • z, subset_closure hhj, by
      rw [mul_smul, smul_inv_smul]
      exact subset_closure hgi⟩
    by_contra hne
    refine hz (mem_iUnion₂.2 ⟨i, hi, mem_iUnion₂.2 ⟨j, hj, mem_iUnion₂.2
      ⟨g⁻¹ * h, hm, mem_iUnion₂.2 ⟨g, ?_, g⁻¹ • z, subset_closure hgi, smul_inv_smul g z⟩⟩⟩⟩)
    show ¬ _
    rwa [smul_smul, ← TorusTheorem.deckLoop_mul, mul_inv_cancel_left]
  -- the label
  let lab : T → Prop := fun z => if h : p z ∈ D then hp.pieceAt w₀ D z h ∈ Z
    else ∃ i ∈ I, ∃ g : Canon.deckTransformations p, g⁻¹ • z ∈ S i ∧ hp.deckLoop w₀ g • l i ∈ Z
  have hsheet : ∀ i ∈ I, ∀ (g : Canon.deckTransformations p) (z : T), g⁻¹ • z ∈ S i → z ∉ C →
      (lab z ↔ hp.deckLoop w₀ g • l i ∈ Z) := by
    intro i hi g z hz hzC
    by_cases h : p z ∈ D
    · have h' : p (g⁻¹ • z) ∈ D := by rwa [show p (g⁻¹ • z) = p z from g⁻¹.2 z]
      simp only [lab, dif_pos h]
      rw [hl i hi _ hz h', ← TorusTheorem.pieceAt_smul hp w₀ g h']
      simp only [smul_inv_smul]
    · simp only [lab, dif_neg h]
      exact ⟨fun ⟨j, hj, k, hk, hkl⟩ => (hagree i hi j hj g k z hz hk hzC).2 hkl,
        fun hgl => ⟨i, hi, g, hz, hgl⟩⟩
  have hDloc : ∀ z ∈ P, ∀ hzD : p z ∈ D, ∀ᶠ z' in 𝓝[P] z, ∃ h : p z' ∈ D,
      hp.pieceAt w₀ D z' h = hp.pieceAt w₀ D z hzD := by
    intro z hz hzD
    have hzU : p z ∈ U := hPU _ hz
    have hopen : IsOpen ({a : p ⁻¹' U | p a.1 ∈ D}) :=
      hDo.preimage (f := fun a : p ⁻¹' U => (⟨p a.1, hUB a.2⟩ : B))
        (by have := cov.continuous; fun_prop)
    obtain ⟨V, ⟨hV, hVc⟩, hVsub⟩ := (path_connected_basis (⟨z, hzU⟩ : p ⁻¹' U)).mem_iff.1
      (hopen.mem_nhds hzD)
    obtain ⟨O, hO, hOV⟩ := mem_nhds_subtype _ _ _ |>.1 hV
    filter_upwards [mem_nhdsWithin_of_mem_nhds hO, self_mem_nhdsWithin] with z' hz'O hz'P
    have hz'U : p z' ∈ U := hPU _ hz'P
    have hz'V : (⟨z', hz'U⟩ : p ⁻¹' U) ∈ V := hOV hz'O
    refine ⟨hVsub hz'V, ?_⟩
    rw [hp.pieceAt_eq_iff]
    obtain ⟨Γ, hΓ⟩ := hVc.joinedIn _ hz'V _ (mem_of_mem_nhds hV)
    exact ⟨Γ.map continuous_subtype_val, fun u => hVsub (hΓ u)⟩
  have hlab : ∀ z ∈ P, z ∉ C → ∀ᶠ z' in 𝓝[P] z, (lab z' ↔ lab z) := by
    intro z hz hzC
    have hzU : p z ∈ U := hPU _ hz
    by_cases h : p z ∈ D
    · filter_upwards [hDloc z hz h] with z' hz'
      obtain ⟨h', he⟩ := hz'
      simp only [lab, dif_pos h, dif_pos h', he]
    · obtain ⟨i, hi, s, hs, hps⟩ := mem_iUnion₂.1 (hRI ((hUD hzU).resolve_right h))
      obtain ⟨g, hg⟩ := Canon.exists_deckTransformation_apply_eq cov (show p z = p s from hps.symm)
      have hgz : g⁻¹ • z ∈ S i := by rwa [← hg, inv_smul_smul]
      filter_upwards [mem_nhdsWithin_of_mem_nhds
          (((hS i (hIR i hi)).1.preimage g⁻¹.1.continuous).mem_nhds hgz),
        mem_nhdsWithin_of_mem_nhds (hC.isClosed.isOpen_compl.mem_nhds hzC)] with z' h₁ h₂
      rw [hsheet i hi g z' h₁ h₂, hsheet i hi g z hgz hzC]
  -- the lift is a plane
  have hPopen : IsOpenEmbedding (fun z : P => (⟨z.1, hPU _ z.2⟩ :
      p ⁻¹' U)) := by
    refine ⟨IsEmbedding.of_comp (by fun_prop) continuous_subtype_val IsEmbedding.subtypeVal, ?_⟩
    have : range (fun z : P => (⟨z.1, hPU _ z.2⟩ : p ⁻¹' U)) =
        connectedComponent (⟨t, htU⟩ : p ⁻¹' U) := by
      ext a
      constructor
      · rintro ⟨z, rfl⟩
        obtain ⟨b, hb, hbz⟩ := hPimg.subset z.2
        show (⟨z.1, hPU _ z.2⟩ : p ⁻¹' U) ∈ connectedComponent _
        convert hb using 1
        exact Subtype.ext hbz.symm
      · exact fun ha => ⟨⟨a.1, hPimg.symm.subset ⟨a, ha, rfl⟩⟩, rfl⟩
    rw [this]
    exact isOpen_connectedComponent
  have hPP : Canon.HasPlaneCharts P := hasPlaneCharts_of_isLocalHomeomorph hUP
    (f := fun z : P => U.restrictPreimage p ⟨z.1, hPU _ z.2⟩)
    (hres.isLocalHomeomorph.comp hPopen.isLocalHomeomorph)
  have : LocallyCompactSpace P := locallyCompactSpace_of_hasPlaneCharts hPP
  have : SecondCountableTopology P := IsEmbedding.subtypeVal.secondCountableTopology
  have hmove : ∀ a ∈ P, ∀ ha : p a ∈ D, ∀ K : Set T, IsCompact K → ∃ b ∈ P, b ∉ K ∧
      ∃ hb : p b ∈ D, hp.pieceAt w₀ D b hb = hp.pieceAt w₀ D a ha := by
    intro a haP ha K hK
    have haU : p a ∈ U := hPU _ haP
    obtain ⟨δ, hδ, hδi⟩ := hloop.exists_deck hp (show p a ∈ U ∩ D from ⟨haU, ha⟩)
    have hfin : {n : ℕ | (δ ^ n) • a ∈ K}.Finite :=
      ((finite_deck_meets hp isCompact_singleton hK).preimage
        (injective_pow_iff_not_isOfFinOrder.2 hδi).injOn).subset fun n hn => ⟨a, rfl, hn⟩
    obtain ⟨n, hn⟩ := hfin.exists_notMem
    have hjn := joinedIn_pow_smul hδ n
    refine ⟨_, ?_, hn, hjn.target_mem.2,
      ((hp.pieceAt_eq_iff w₀ ha hjn.target_mem.2).2
        (hjn.mono (preimage_mono inter_subset_right))).symm⟩
    show (δ ^ n) • a ∈ connectedComponentIn (p ⁻¹' U) t
    rw [connectedComponentIn_eq haP]
    obtain ⟨Γ, hΓ⟩ := hjn
    exact (isPreconnected_range Γ.continuous).subset_connectedComponentIn ⟨0, Γ.source⟩
      (range_subset_iff.2 fun u => (hΓ u).1) ⟨1, Γ.target⟩
  have hnc : ¬ CompactSpace P := fun hc => by
    obtain ⟨b, hb, hbP, -⟩ := hmove t (mem_connectedComponentIn htU) ht P
      (isCompact_iff_compactSpace.2 hc)
    exact hbP hb
  obtain ⟨e⟩ := Canon.HasPlaneCharts.nonempty_homeomorph_complex hPP hnc
  have hCP : IsCompact (Subtype.val ⁻¹' C : Set P) := by
    rw [IsEmbedding.subtypeVal.isCompact_iff, Subtype.image_preimage_coe]
    refine hC.of_isClosed_subset ?_ inter_subset_right
    refine isClosed_of_closure_subset fun z hz => ?_
    have hzC : z ∈ C := closure_minimal inter_subset_right hC.isClosed hz
    have hzB : p z ∈ closure B := map_mem_closure cov.continuous
      (closure_mono inter_subset_left hz) fun a ha => hUB (hPU _ ha)
    rw [hBc.closure_eq] at hzB
    exact ⟨hPcl z (closure_mono inter_subset_left hz) (hCB ⟨hzC, hzB⟩), hzC⟩
  obtain ⟨r, hr, hrC⟩ := (hCP.image e.symm.continuous).isBounded.subset_ball_lt 0 0
  set K : Set P := e '' Metric.closedBall 0 r
  have hK : IsCompact (Subtype.val '' K) :=
    ((isCompact_closedBall _ _).image e.continuous).image continuous_subtype_val
  set O : Set P := e '' (Metric.closedBall (0 : ℂ) r)ᶜ
  have hOc : IsPreconnected O :=
    (Jordan.isPreconnected_compl_closedBall (0 : ℂ) r).image e e.continuous.continuousOn
  have hOC : ∀ z ∈ O, (z : T) ∉ C := by
    rintro _ ⟨w, hw, rfl⟩ hwC
    exact hw (Metric.ball_subset_closedBall (hrC ⟨e w, hwC, e.symm_apply_apply w⟩))
  have hconst : ∀ a ∈ O, ∀ b ∈ O, (lab a.1 ↔ lab b.1) := by
    have hcont : ContinuousOn (fun z : P => decide (lab z.1)) O := by
      intro z hz
      refine ContinuousAt.continuousWithinAt ?_
      have : ∀ᶠ z' in 𝓝 z, decide (lab z'.1) = decide (lab z.1) := by
        rw [nhds_subtype_eq_comap_nhdsWithin]
        exact ((hlab z.1 z.2 (hOC z hz)).comap _).mono fun _ h => decide_eq_decide.2 h
      exact (continuousAt_const (y := decide (lab z.1))).congr (this.mono fun _ h => h.symm)
    exact fun a ha b hb => decide_eq_decide.1 (hOc.constant hcont ha hb)
  have hout : ∀ a ∈ P, ∀ ha : p a ∈ D, ∃ b : P, b ∈ O ∧
      (lab b.1 ↔ hp.pieceAt w₀ D a ha ∈ Z) := by
    intro a haP ha
    obtain ⟨b, hb, hbK, hbD, he⟩ := hmove a haP ha _ hK
    refine ⟨⟨b, hb⟩, ?_, by simp only [lab, dif_pos hbD, he]⟩
    obtain ⟨w, hw⟩ := e.surjective ⟨b, hb⟩
    exact ⟨w, fun hwr => hbK ⟨⟨b, hb⟩, ⟨w, hwr, hw⟩, rfl⟩, hw⟩
  obtain ⟨a, ha, hla⟩ := hout t (mem_connectedComponentIn htU) ht
  obtain ⟨b, hb, hlb⟩ := hout t' (hPjoin t' hj) ht'
  rw [← hla, ← hlb]
  exact hconst a ha b hb

end AnnulusLemma

end
