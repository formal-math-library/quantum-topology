import Canon.Bridge.Proofs.JSJ.Cut
import Canon.Bridge.Proofs.JSJ.TreeCommensurable
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.NotSeifertPiece

/-!
# A hyperbolic piece and a Seifert fibred piece of another cut

A manifold is cut in two ways along π₁-injective sets with abelian groups. The stabiliser of the
vertex of a hyperbolic piece of finite volume of one cut does not lie in that of a Seifert fibred
piece of the other when this has a π₁-injective torus end: there the class of a fibre has infinite
order and is commensurable with its conjugates, so some power of it would lie in the group of the
hyperbolic piece, where such a class is trivial.

## Main results

* `Canon.HasHyperbolicVolume.exists_not_commute_mul_self`
* `Canon.IsSeifertFibred.exists_commensurable_of_torusEnd`
* `Canon.TwoSidedCut.exists_torusEnd`: a piece next to a torus of the cut has a torus end.
* `Canon.TwoSidedCut.not_stabilizer_le_of_isSeifertFibred`
-/

noncomputable section

open MeasureTheory Set Topology Function
open Path.Homotopic.Quotient renaming mk → qmk
open Path.Homotopic (Quotient)
open scoped Manifold

namespace Canon

open UpperHalfSpace3

universe u

/-- In the group of an orientable hyperbolic manifold of finite volume two squares do not
commute. -/
theorem HasHyperbolicVolume.exists_not_commute_mul_self {X : Type*} [TopologicalSpace X] {v : ℝ}
    (h : HasHyperbolicVolume X v) (hX : IsOrientableManifold 3 X) (x : X) :
    ∃ a b : FundamentalGroup X x, ¬Commute (a * a) (b * b) := by
  obtain ⟨-, Γ, hΓ, s, hs, hsv⟩ := h
  have := hΓ.countable
  suffices key : ∃ a b : Γ, ¬Commute (a * a) (b * b) by
    obtain ⟨φ⟩ := hΓ.nonempty_homeomorph
    have := hΓ.properlyDiscontinuous
    have := UpperHalfSpace3.simplyConnectedSpace
    have : IsCancelSMul Γ UpperHalfSpace3 :=
      isCancelSMul_iff_eq_one_of_smul_eq.2 hΓ.eq_one_of_smul_eq
    have hq := (isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul
      (G := Γ) (E := UpperHalfSpace3)).homeomorph_comp φ.symm
    obtain ⟨p, hp⟩ := hq.surjective x
    set e₀ : (φ.symm ∘ Quotient.mk (MulAction.orbitRel Γ UpperHalfSpace3)) ⁻¹' {x} := ⟨p, hp⟩
    obtain ⟨a, b, hab⟩ := key
    obtain ⟨σ, hσ⟩ := hq.fundamentalGroupToMulOpposite_surjective e₀ (MulOpposite.op a)
    obtain ⟨τ, hτ⟩ := hq.fundamentalGroupToMulOpposite_surjective e₀ (MulOpposite.op b)
    refine ⟨σ, τ, fun hc => hab ?_⟩
    have h1 := congrArg MulOpposite.unop (hc.map (hq.fundamentalGroupToMulOpposite e₀)).eq
    rw [map_mul, map_mul, hσ, hτ] at h1
    exact h1.symm
  by_contra hcomm
  simp only [not_exists, not_not] at hcomm
  obtain ⟨a, ha⟩ : ∃ a : Γ, a ≠ 1 := by
    by_contra hall
    simp only [not_exists, not_not] at hall
    have htriv : hyperbolicMeasure (univ : Set UpperHalfSpace3) = hyperbolicMeasure s := by
      rw [hs.measure_eq_tsum univ, tsum_eq_single (1 : Γ) fun γ hγ => absurd (hall γ) hγ]
      simp
    refine ENNReal.ofReal_ne_top (r := v) (hsv.symm.trans (htriv.symm.trans (top_le_iff.1 ?_)))
    exact hyperbolicMeasure_strip.symm.le.trans (measure_mono (subset_univ _))
  have ha2 : a * a ≠ 1 := fun h2 => ha (hΓ.eq_one_of_pow_eq_one hX a 2 two_pos (by rw [sq, h2]))
  have hcent : ∀ g : Γ, Commute g (a * a) := fun g => by
    rcases eq_or_ne g 1 with rfl | hg
    · exact Commute.one_left _
    · have hg2 : g * g ≠ 1 := fun h2 =>
        hg (hΓ.eq_one_of_pow_eq_one hX g 2 two_pos (by rw [sq, h2]))
      exact hΓ.commute_trans hX g (g * g) (a * a) hg2 ((Commute.refl g).mul_right (Commute.refl g))
        (hcomm a g)
  obtain ⟨A, hA⟩ := hΓ.exists_eq_toIsometryEquiv hX (a * a).2
  exact ENNReal.ofReal_ne_top (r := v) (hsv.symm.trans (hΓ.measure_eq_top_of_central (g := A)
    (hA ▸ (a * a).2) (fun h1 => ha2 (Subtype.ext (hA.trans h1)))
    (fun e he => hA ▸ congrArg Subtype.val (hcent ⟨e, he⟩).eq) hs))

/-- A class of a product killed by both projections is `1`. -/
theorem eq_one_of_map_fst_snd {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {p : X × Y}
    {d : FundamentalGroup (X × Y) p}
    (h1 : FundamentalGroup.map ⟨Prod.fst, continuous_fst⟩ p d = 1)
    (h2 : FundamentalGroup.map ⟨Prod.snd, continuous_snd⟩ p d = 1) : d = 1 :=
  (Path.Homotopic.prod_projLeft_projRight (a₁ := p.1) (b₁ := p.2) d).symm.trans
    ((congrArg₂ Path.Homotopic.prod
      (h1.trans (map_one (FundamentalGroup.map ⟨Prod.fst, continuous_fst⟩ p)).symm)
      (h2.trans (map_one (FundamentalGroup.map ⟨Prod.snd, continuous_snd⟩ p)).symm)).trans
      (Path.Homotopic.prod_projLeft_projRight (a₁ := p.1) (b₁ := p.2)
        (1 : FundamentalGroup (X × Y) p)))

/-- An element of the fundamental group of a torus end with a power equal to `1` is `1`. -/
theorem eq_one_of_zpow_eq_one_torusEnd {z : Torus × Ioc (0 : ℝ) 1}
    {c : FundamentalGroup (Torus × Ioc (0 : ℝ) 1) z} {m : ℤ} (hm : m ≠ 0) (hc : c ^ m = 1) :
    c = 1 := by
  have : ContractibleSpace (Ioc (0 : ℝ) 1) :=
    (convex_Ioc 0 1).contractibleSpace ⟨1, by norm_num⟩
  have hC : ∀ (w : Circle) (d : FundamentalGroup Circle w), d ^ m = 1 → d = 1 := fun w d hd => by
    let φ := (FundamentalGroup.fundamentalGroupMulEquivOfPathConnected w (1 : Circle)).trans
      Circle.degreeEquiv
    refine φ.injective ?_
    have h1 : φ d ^ m = 1 := (map_zpow φ d m).symm.trans ((congrArg φ hd).trans (map_one φ))
    rw [map_one]
    exact Multiplicative.toAdd.injective ((mul_eq_zero.1
      (by simpa using congrArg Multiplicative.toAdd h1)).resolve_left hm)
  have h1 : FundamentalGroup.map ⟨Prod.fst, continuous_fst⟩ z c ^ m = 1 := by
    rw [← map_zpow, hc, map_one]
  refine eq_one_of_map_fst_snd (eq_one_of_map_fst_snd (hC _ _ ?_) (hC _ _ ?_))
    (Subsingleton.elim _ _)
  · rw [← map_zpow, h1, map_one]
  · rw [← map_zpow, h1, map_one]

/-- A Seifert fibred manifold with a π₁-injective torus end has a class of infinite order that is
commensurable with all its conjugates. -/
theorem IsSeifertFibred.exists_commensurable_of_torusEnd {P : Type*} [TopologicalSpace P]
    [ConnectedSpace P] (h : IsSeifertFibred P) (hint : manifoldInterior 3 P = univ)
    (e : C(Torus × Ioc (0 : ℝ) 1, P)) (he : IsClosedEmbedding e)
    (ho : IsOpen (e '' {t | (t.2 : ℝ) < 1}))
    (hinj : ∀ z, Injective (FundamentalGroup.map e z)) :
    ∃ (x : P) (c : FundamentalGroup P x), (∀ m : ℤ, c ^ m = 1 → m = 0) ∧
      ∀ g, ∃ n : ℕ, 0 < n ∧ ∃ j : ℤ, (g * c * g⁻¹) ^ n = c ^ j := by
  obtain ⟨hPo, F, hF⟩ := h
  have := hPo.1.t2Space
  obtain ⟨p, k, φ, w, b, hk, hφ, hfib, hb, hne⟩ :=
    TorusEnd.exists_essential_turn hPo.1 hint hF e he ho
  refine ⟨e (b 1), FundamentalGroup.map e (b 1) (curveClass b), fun m hm => ?_, fun g => ?_⟩
  · by_contra hm0
    refine hne (eq_one_of_zpow_eq_one_torusEnd hm0 (hinj (b 1) ?_))
    exact (map_zpow _ _ m).trans (hm.trans (map_one (FundamentalGroup.map e (b 1))).symm)
  · rw [← show curveClass (e.comp b) = FundamentalGroup.map e (b 1) (curveClass b) from
      fundamentalGroup_map_comp e b _]
    exact hF.exists_pow_conj_eq_zpow hPo.1 hint hk hφ hfib (e.comp b) hb g

namespace TwoSidedCut

variable {M : Type u} [TopologicalSpace M] {x₀ : M}

/-- A piece next to a cut made of tori has a π₁-injective torus end. -/
theorem exists_torusEnd [T2Space M] [ConnectedSpace M] [LocallyPathConnectedSpace M]
    (C : TwoSidedCut M) (hne : C.surface.Nonempty)
    (htorus : ∀ s ∈ C.surface, ∃ S : Set M, s ∈ S ∧ S ⊆ C.surface ∧
      IsOpen (Subtype.val ⁻¹' S : Set C.surface) ∧ Nonempty (S ≃ₜ Circle × Circle))
    (hinj : IsPi1Injective C.surface) {y : M} (hy : y ∈ C.surfaceᶜ) :
    ∃ e : C(Torus × Ioc (0 : ℝ) 1, ↥(connectedComponentIn C.surfaceᶜ y)),
      IsClosedEmbedding e ∧ IsOpen (e '' {t | (t.2 : ℝ) < 1}) ∧
        ∀ z, Injective (FundamentalGroup.map e z) := by
  set P := connectedComponentIn C.surfaceᶜ y
  have hPo : IsOpen P := C.isCompact.isClosed.isOpen_compl.connectedComponentIn
  -- the frontier of the piece meets the cut
  obtain ⟨s, hsc, hsP⟩ : ∃ s, s ∈ closure P ∧ s ∉ P := by
    by_contra hcl
    simp only [not_exists, not_and, not_not] at hcl
    rcases isClopen_iff.1 ⟨closure_subset_iff_isClosed.1 hcl, hPo⟩ with h | h
    · exact eq_empty_iff_forall_notMem.1 h y (mem_connectedComponentIn hy)
    · obtain ⟨s, hs⟩ := hne
      exact (connectedComponentIn_subset C.surfaceᶜ y (h.symm ▸ mem_univ s : s ∈ P)) hs
  have hs : s ∈ C.surface := by
    by_contra hs
    refine hsP ?_
    obtain ⟨U, hU, hsU, hUc⟩ : ∃ U, IsOpen U ∧ s ∈ U ∧ U = connectedComponentIn C.surfaceᶜ s :=
      ⟨_, C.isCompact.isClosed.isOpen_compl.connectedComponentIn, mem_connectedComponentIn hs,
        rfl⟩
    obtain ⟨z, hzU, hzP⟩ := mem_closure_iff.1 hsc U hU hsU
    rw [hUc] at hzU
    show s ∈ connectedComponentIn C.surfaceᶜ y
    rw [connectedComponentIn_eq hzP, ← connectedComponentIn_eq hzU]
    exact mem_connectedComponentIn hs
  obtain ⟨S, hsS, hSC, hSo, ⟨φ⟩⟩ := htorus s hs
  let ψ : Torus → C.surface := fun z => inclusion hSC (φ.symm z)
  have hψemb : IsEmbedding ψ := (IsEmbedding.inclusion hSC).comp φ.symm.isEmbedding
  have hψrange : range ψ = Subtype.val ⁻¹' S := by
    ext z
    exact ⟨fun ⟨w, hw⟩ => hw ▸ (φ.symm w).2, fun hz => ⟨φ ⟨z, hz⟩, by simp [ψ]⟩⟩
  have hψ : IsOpenEmbedding ψ := ⟨hψemb, hψrange ▸ hSo⟩
  -- a point of the piece in the collar over the torus
  have hN : IsOpen (C.collar '' (range ψ ×ˢ univ)) :=
    C.isOpenEmbedding.isOpenMap _ (hψ.isOpen_range.prod isOpen_univ)
  obtain ⟨z, ⟨⟨s', t⟩, ⟨⟨w, rfl⟩, -⟩, rfl⟩, hzP⟩ := mem_closure_iff.1 hsc _ hN
    ⟨(⟨s, hs⟩, 0), ⟨by rw [hψrange]; exact hsS, mem_univ _⟩, C.collar_zero _⟩
  have ht : t ≠ 0 := fun h => connectedComponentIn_subset _ _ hzP
    (C.collar_mem_surface_iff.2 h)
  let f : Torus × Ioc (0 : ℝ) 1 → M := fun q => C.collar (ψ q.1, t * q.2)
  have hinner : Continuous fun q : Torus × Ioc (0 : ℝ) 1 => (ψ q.1, t * (q.2 : ℝ)) := by fun_prop
  have hf : Continuous f := C.isOpenEmbedding.continuous.comp hinner
  have : PreconnectedSpace (Ioc (0 : ℝ) 1) :=
    isPreconnected_iff_preconnectedSpace.1 isPreconnected_Ioc
  have hfP : ∀ q, f q ∈ P := fun q => by
    have hc : IsPreconnected (range f) := isPreconnected_range hf
    have h1 := hc.subset_connectedComponentIn (x := C.collar (ψ w, t))
      ⟨(w, ⟨1, by norm_num⟩), by simp [f]⟩ ((range_subset_iff (s := C.surfaceᶜ)).2 fun q hq =>
        mul_ne_zero ht q.2.2.1.ne' (C.collar_mem_surface_iff.1 hq))
    rw [← connectedComponentIn_eq hzP] at h1
    exact h1 (mem_range_self q)
  let e : C(Torus × Ioc (0 : ℝ) 1, P) := ⟨fun q => ⟨f q, hfP q⟩, hf.subtype_mk _⟩
  have hemb : IsEmbedding f := C.isOpenEmbedding.isEmbedding.comp
    (hψ.isEmbedding.prodMap ((Homeomorph.mulLeft₀ t ht).isEmbedding.comp IsEmbedding.subtypeVal))
  refine ⟨e, ⟨IsEmbedding.of_comp e.continuous continuous_subtype_val hemb, ?_⟩, ?_, fun q => ?_⟩
  · -- the end with its torus is compact
    have hK : IsClosed ((fun q : Torus × ℝ => C.collar (ψ q.1, t * q.2)) '' (univ ×ˢ Icc 0 1)) :=
      ((isCompact_univ.prod isCompact_Icc).image (C.isOpenEmbedding.continuous.comp
        ((hψ.continuous.comp continuous_fst).prodMk (by fun_prop)))).isClosed
    convert hK.preimage (continuous_subtype_val : Continuous (Subtype.val : P → M)) using 1
    ext p
    constructor
    · rintro ⟨q, rfl⟩
      exact ⟨(q.1, q.2), ⟨mem_univ _, q.2.2.1.le, q.2.2.2⟩, rfl⟩
    · rintro ⟨⟨a, r⟩, ⟨-, hr0, hr1⟩, hap⟩
      rcases hr0.eq_or_lt with rfl | hr
      · exact absurd (hap ▸ C.collar_mem_surface_iff.2 (mul_zero t))
          (connectedComponentIn_subset _ _ p.2)
      · exact ⟨(a, ⟨r, hr, hr1⟩), Subtype.ext hap⟩
  · have hopen : IsOpen ((fun q : Torus × ℝ => C.collar (ψ q.1, t * q.2)) '' (univ ×ˢ Ioo 0 1)) :=
      (C.isOpenEmbedding.comp (hψ.prodMap (Homeomorph.mulLeft₀ t ht).isOpenEmbedding)).isOpenMap _
        (isOpen_univ.prod isOpen_Ioo)
    convert hopen.preimage (continuous_subtype_val : Continuous (Subtype.val : P → M)) using 1
    ext p
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact ⟨(q.1, q.2), ⟨mem_univ _, q.2.2.1, hq⟩, rfl⟩
    · rintro ⟨⟨a, r⟩, ⟨-, hr0, hr1⟩, hap⟩
      exact ⟨(a, ⟨r, hr0, hr1.le⟩), hr1, Subtype.ext hap⟩
  · -- pushed to its torus the end is π₁-injective in the whole
    refine fundamentalGroup_map_injective_of_comp (g := (⟨Subtype.val, continuous_subtype_val⟩ :
      C(P, M))) ?_
    let f₀ : C(Torus × Ioc (0 : ℝ) 1, M) :=
      (⟨Subtype.val, continuous_subtype_val⟩ : C(C.surface, M)).comp ⟨fun q => ψ q.1, by fun_prop⟩
    refine fundamentalGroup_map_injective_of_homotopic (f := f₀) ⟨
      { toFun := fun p => C.collar (ψ p.2.1, (p.1 : ℝ) * (t * p.2.2))
        continuous_toFun := C.isOpenEmbedding.continuous.comp (by fun_prop)
        map_zero_left := fun p => by simp [f₀, C.collar_zero]
        map_one_left := fun p => by simp [e, f] }⟩ ?_
    have : ContractibleSpace (Ioc (0 : ℝ) 1) :=
      (convex_Ioc 0 1).contractibleSpace ⟨1, by norm_num⟩
    intro a b hab
    have h1 := hinj (ψ q.1) ((fundamentalGroup_map_comp_apply _ _ q a).symm.trans
      (hab.trans (fundamentalGroup_map_comp_apply _ _ q b)))
    have hψi : Injective (FundamentalGroup.map (⟨ψ, hψ.continuous⟩ : C(Torus, C.surface)) q.1) := by
      let L : Set C.surface := range ψ
      have hL : IsClopen L := ⟨(isCompact_range hψ.continuous).isClosed, hψ.isOpen_range⟩
      intro c d hcd
      refine (bijective_map_val_of_connectedComponent_subset (L := L) (mem_range_self q.1)
        (hL.connectedComponent_subset (mem_range_self q.1))).1.comp
          (injective_map_homeomorph hψ.isEmbedding.toHomeomorph q.1) ?_
      exact (fundamentalGroup_map_comp_apply (⟨Subtype.val, continuous_subtype_val⟩ :
        C(L, C.surface)) (hψ.isEmbedding.toHomeomorph : C(Torus, L)) q.1 c).symm.trans
          (hcd.trans (fundamentalGroup_map_comp_apply (⟨Subtype.val, continuous_subtype_val⟩ :
            C(L, C.surface)) (hψ.isEmbedding.toHomeomorph : C(Torus, L)) q.1 d))
    have h2 : FundamentalGroup.map ⟨Prod.fst, continuous_fst⟩ q a =
        FundamentalGroup.map ⟨Prod.fst, continuous_fst⟩ q b :=
      hψi ((fundamentalGroup_map_comp_apply (⟨ψ, hψ.continuous⟩ : C(Torus, C.surface))
        (⟨Prod.fst, continuous_fst⟩ : C(Torus × Ioc (0 : ℝ) 1, Torus)) q a).symm.trans
        (h1.trans (fundamentalGroup_map_comp_apply (⟨ψ, hψ.continuous⟩ : C(Torus, C.surface))
          (⟨Prod.fst, continuous_fst⟩ : C(Torus × Ioc (0 : ℝ) 1, Torus)) q b)))
    exact (Path.Homotopic.prod_projLeft_projRight (a₁ := q.1) (b₁ := q.2) a).symm.trans
      ((congrArg₂ Path.Homotopic.prod h2 (Subsingleton.elim _ _)).trans
        (Path.Homotopic.prod_projLeft_projRight (a₁ := q.1) (b₁ := q.2) b))

/-- The stabiliser of a hyperbolic piece of finite volume of one cut lies in that of no Seifert
fibred piece with a torus end of another. -/
theorem not_stabilizer_le_of_isSeifertFibred [T2Space M] [PathConnectedSpace M]
    (C C' : TwoSidedCut M) (hM : IsOrientableManifold 3 M) (hint : manifoldInterior 3 M = univ)
    (hinj : IsPi1Injective C.surface)
    (hcomm : ∀ (z : C.surface) (a b : FundamentalGroup C.surface z), Commute a b)
    (hinj' : IsPi1Injective C'.surface) {x : M} (hx : x ∈ C.surfaceᶜ) (γ : Path x₀ x) {v : ℝ}
    (hQ : HasHyperbolicVolume ↥(connectedComponentIn C.surfaceᶜ x) v) {y : M}
    (hy : y ∈ C'.surfaceᶜ) (δ : Path x₀ y)
    (hP : IsSeifertFibred ↥(connectedComponentIn C'.surfaceᶜ y))
    (e : C(Torus × Ioc (0 : ℝ) 1, ↥(connectedComponentIn C'.surfaceᶜ y)))
    (he : IsClosedEmbedding e) (ho : IsOpen (e '' {t | (t.2 : ℝ) < 1}))
    (he₁ : ∀ z, Injective (FundamentalGroup.map e z)) :
    ¬MulAction.stabilizer (FundamentalGroup M x₀) (Piece.of hx (qmk γ)) ≤
      MulAction.stabilizer (FundamentalGroup M x₀) (Piece.of hy (qmk δ)) := by
  intro hle
  have := hM.1.locallyPathConnectedSpace
  have hloc : ∀ z : M, ∃ N ∈ 𝓝 z, ∀ (a : M) (l : Path a a), range l ⊆ N →
      l.Homotopic (Path.refl a) :=
    letI := hM.1.atlas
    fun z => exists_nhds_loops_nullhomotopic_of_model (𝓡∂ 3) z
  -- the two pieces
  have hPo : IsOpen (connectedComponentIn C'.surfaceᶜ y) :=
    C'.isCompact.isClosed.isOpen_compl.connectedComponentIn
  have : ConnectedSpace ↥(connectedComponentIn C'.surfaceᶜ y) :=
    isConnected_iff_connectedSpace.1 (isConnected_connectedComponentIn_iff.2 hy)
  have : PathConnectedSpace ↥(connectedComponentIn C'.surfaceᶜ y) :=
    isPathConnected_iff_pathConnectedSpace.1 (hPo.isConnected_iff_isPathConnected.1
      (isConnected_connectedComponentIn_iff.2 hy))
  have hPint : manifoldInterior 3 ↥(connectedComponentIn C'.surfaceᶜ y) = univ :=
    eq_univ_of_forall fun z => by
      obtain ⟨c, hc⟩ : (z : M) ∈ manifoldInterior 3 M := hint ▸ mem_univ _
      exact ⟨c.subtypeRestr (s := ⟨_, hPo⟩) ⟨z⟩, by simpa using hc⟩
  have hQo : IsOrientableManifold 3 ↥(connectedComponentIn C.surfaceᶜ x) :=
    have : Nonempty ↥(connectedComponentIn C.surfaceᶜ x) := ⟨⟨x, mem_connectedComponentIn hx⟩⟩
    hM.of_isOpenEmbedding
      C.isCompact.isClosed.isOpen_compl.connectedComponentIn.isOpenEmbedding_subtypeVal
  -- the class of a fibre at the point of the piece
  obtain ⟨p, c₀, hc₀, hc₀'⟩ := hP.exists_commensurable_of_torusEnd hPint e he ho he₁
  let α := FundamentalGroup.fundamentalGroupMulEquivOfPathConnected p
    (⟨y, mem_connectedComponentIn hy⟩ : ↥(connectedComponentIn C'.surfaceᶜ y))
  obtain ⟨Ψ⟩ := C'.nonempty_stabilizer_mulEquiv hM.1 hinj' hy δ
  obtain ⟨Φ⟩ := C.nonempty_stabilizer_mulEquiv hM.1 hinj hx γ
  set c := Ψ.symm (α c₀)
  have hc : ∀ m : ℤ, (c : FundamentalGroup M x₀) ^ m = 1 → m = 0 := fun m hm => hc₀ m <| by
    have h1 : c ^ m = 1 := Subtype.ext (by rw [SubgroupClass.coe_zpow, hm]; rfl)
    rw [← map_zpow, ← map_zpow, map_eq_one_iff _ Ψ.symm.injective,
      map_eq_one_iff _ α.injective] at h1
    exact h1
  have hconj : ∀ g ∈ MulAction.stabilizer (FundamentalGroup M x₀) (Piece.of hx (qmk γ)),
      ∃ n : ℕ, 0 < n ∧ ∃ j : ℤ,
        (g * (c : FundamentalGroup M x₀) * g⁻¹) ^ n = (c : FundamentalGroup M x₀) ^ j :=
    fun g hg => by
      obtain ⟨n, hn, j, hj⟩ := hc₀' (α.symm (Ψ ⟨g, hle hg⟩))
      refine ⟨n, hn, j, congrArg Subtype.val ((Ψ.trans α.symm).injective ?_ :
        (⟨g, hle hg⟩ * c * ⟨g, hle hg⟩⁻¹) ^ n = c ^ j)⟩
      have hc₁ : (Ψ.trans α.symm) c = c₀ :=
        (congrArg α.symm (Ψ.apply_symm_apply _)).trans (α.symm_apply_apply c₀)
      rw [map_pow, map_mul, map_mul, map_inv, map_zpow, hc₁]
      exact hj
  obtain ⟨a, b, hab⟩ := hQ.exists_not_commute_mul_self hQo
    (⟨x, mem_connectedComponentIn hx⟩ : ↥(connectedComponentIn C.surfaceᶜ x))
  obtain ⟨m, hm, hmw⟩ := TreeSplitting.exists_zpow_smul_eq_of_commensurable
    (C.isTree_graph hloc) C.preservesAdj
    (fun u u' huu' g k h1 h2 h3 h4 => C.commute_of_fix_edge hloc hcomm huu' h1 h2 h3 h4)
    (H := MulAction.stabilizer (FundamentalGroup M x₀) (Piece.of hx (qmk γ)))
    (fun g hg => hg) ⟨Φ.symm a, (Φ.symm a).2, Φ.symm b, (Φ.symm b).2, fun hc' => hab (by
      have h1 : Commute (Φ.symm a * Φ.symm a) (Φ.symm b * Φ.symm b) := Subtype.ext hc'.eq
      simpa using h1.map Φ)⟩ hc hconj
  -- a power of the fibre in the hyperbolic group
  set k : MulAction.stabilizer (FundamentalGroup M x₀) (Piece.of hx (qmk γ)) := ⟨_, hmw⟩
  have hk : Φ k = 1 := hQ.eq_one_of_commensurable_conj hQo fun q => by
    obtain ⟨n, hn, j, hj⟩ := hconj (Φ.symm q) (Φ.symm q).2
    refine ⟨n, hn, j, Φ.symm.injective (Subtype.ext ?_)⟩
    simp only [map_pow, map_mul, map_inv, map_zpow, MulEquiv.symm_apply_apply,
      SubgroupClass.coe_zpow, SubgroupClass.coe_pow, Subgroup.coe_mul, InvMemClass.coe_inv, k]
    rw [← conj_zpow, ← zpow_natCast, ← zpow_mul, mul_comm m, zpow_mul, zpow_natCast, hj,
      ← zpow_mul, ← zpow_mul, mul_comm]
  rw [map_eq_one_iff _ Φ.injective] at hk
  exact hm (hc m (congrArg Subtype.val hk))

end TwoSidedCut

end Canon

end
