/-
The group of a manifold as an HNN extension over the split along the tubed surface.
-/
import Canon.Bridge.Proofs.Manifold.Topological
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Longitude.StableLetter.Frame
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Longitude.TubeSplitPieces
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.TowerFrame.Filling
import Canon.Other.Proofs.Lemmas.Topology.CircleCollapse

/-!
# The stable letter of the tubed split

Let a doubled split be cut along the surface tubed at an odd annulus.  The first piece has the
group of the complement of the collared surface and the tubed surface the loops in the tubed
surface of the doubled split, at a point of the torus.  So the group of the manifold is the HNN
extension of the first piece whose stable letter crosses the band; the two copies of the group of
the surface lie in that of the tubed surface, and a map to the circle that is the height on the
band and avoids `1` off the surface has degree one on the stable letter and zero on the piece.

## Main definitions

* `CyclicSurgery.crossClass`: the crossing between two classes of paths to the levels.

## Main results

* `CyclicSurgery.IsBandSplit.loopsIn_tubedAt_eq`: the loops of the tubed surface.
* `CyclicSurgery.IsBandSplit.exists_stableLetter`: the HNN extension.
* `CyclicSurgery.IsBandSplit.windingHom_crossClass`, `windingHom_pieceHomOne`: the degrees.
-/

open Set Metric Topology Real Function
open scoped unitInterval
open Path.Homotopic (Quotient)
open Path.Homotopic.Quotient renaming mk → qmk
open CyclicSurgery.Compress

noncomputable section

namespace CyclicSurgery

variable {M : Type} [TopologicalSpace M]

/-- The crossing of the band between classes of paths to the two levels. -/
def crossClass (C : Canon.TwoSidedCut M) {x₀ : M} {s : C.surface}
    (σm : Quotient x₀ (C.collar (s, -1))) (σp : Quotient x₀ (C.collar (s, 1))) :
    FundamentalGroup M x₀ :=
  FundamentalGroup.fromPath ((σm.trans (qmk (C.fibrePath s (-1) 1))).trans σp.symm)

namespace IsBandSplit

variable {P : Split M} {C : Canon.TwoSidedCut M} {R : C(M, M)} (hD : IsBandSplit P C R) [T2Space M]
  {l : ℕ} {hl : Odd l} {hn : 2 ≤ P.num}

/-- A point of the torus on the new surface is on the tubed surface. -/
theorem mem_tubedAt_of_mem_torus {x : M} (hx : x ∈ (P.tubeSplit hl hn).surface)
    (hxT : x ∈ range P.torus) :
    x ∈ P.tubedAt l ∧ ∃ (u : Circle) (k : ℕ), P.rimAngle k ∉ P.band l ∧ x = P.circle k u := by
  obtain ⟨⟨u, θ⟩, rfl⟩ := hxT
  obtain ⟨h0, hb⟩ := (P.torus_mem_pushedTube_iff hl _).1 hx
  obtain ⟨t, rfl⟩ := P.exists_rimAngle_eq θ
  rw [P.im_rimAngle_pow, sin_eq_zero_iff] at h0
  obtain ⟨j, hj⟩ := h0
  obtain rfl : t = (j : ℝ) := by nlinarith [pi_pos]
  have hn2 : (0 : ℤ) < 2 * P.num := by omega
  obtain ⟨k, hk⟩ : ∃ k : ℕ, (k : ℤ) = j % (2 * P.num) :=
    ⟨_, Int.toNat_of_nonneg (Int.emod_nonneg _ hn2.ne')⟩
  have hjk : P.rimAngle (j : ℝ) = P.rimAngle k := P.rimAngle_eq_iff.2
    ⟨j / (2 * P.num), by
      have e : (j : ℤ) = k + j / (2 * P.num) * (2 * P.num) := by
        rw [hk]; linarith [Int.mul_ediv_add_emod j (2 * P.num)]
      exact_mod_cast e⟩
  rw [hjk] at hb ⊢
  exact ⟨.inl (P.circle_mem_surface k u), u, k, hb, rfl⟩

variable {x₀ : (P.tubeSplit hl hn).surface} (hx₀ : (x₀ : M) ∈ range P.torus)

/-- The loops of the new surface and those of the tubed surface are the same classes. -/
theorem loopsIn_tubedAt_eq [CompactSpace M] :
    loopsIn (mem_tubedAt_of_mem_torus x₀.2 hx₀).1 =
      ((P.tubeSplit hl hn).surfaceHomOne x₀).range.map ((P.tubeSplit hl hn).pieceHomOne x₀) := by
  obtain ⟨E, K, hK0, hK1, -, hfix⟩ := P.exists_tubedAt_homeomorph_pushedTube hl
  obtain ⟨hx, u, k, hk, hxk⟩ := mem_tubedAt_of_mem_torus x₀.2 hx₀
  have hsame : ∀ (p : Path (⟨x₀, hx⟩ : P.tubedAt l) ⟨x₀, hx⟩) (q : Path (x₀ : M) x₀),
      (∀ t, q t = E (p t)) → qmk (p.map continuous_subtype_val) = qmk q := fun p q hq =>
    Path.Homotopic.Quotient.eq.2 ⟨{
      toFun := fun v => K (v.1, p v.2)
      map_zero_left := fun t => hK0 (p t)
      map_one_left := fun t => (hK1 (p t)).trans (hq t).symm
      prop' := fun s t ht => by
        have hp : p t = ⟨x₀, hx⟩ := by
          rcases ht with rfl | rfl
          exacts [p.source, p.target]
        show K (s, p t) = p t
        rw [hp]
        exact (hfix u k hk s _ hxk).trans hxk.symm }⟩
  have hE : (E ⟨x₀, hx⟩ : M) = x₀ :=
    (hK1 _).symm.trans ((hfix u k hk 1 _ hxk).trans hxk.symm)
  refine le_antisymm ?_ ?_
  · rintro _ ⟨g, rfl⟩
    induction g using Path.Homotopic.Quotient.ind with | mk p => ?_
    let q : Path x₀ x₀ :=
      (p.map E.continuous).cast (Subtype.ext hE.symm) (Subtype.ext hE.symm)
    exact ⟨_, ⟨FundamentalGroup.fromPath (qmk q), rfl⟩,
      (congrArg FundamentalGroup.fromPath
        (hsame p (q.map continuous_subtype_val) fun _ => rfl)).symm⟩
  · rintro _ ⟨_, ⟨g, rfl⟩, rfl⟩
    induction g using Path.Homotopic.Quotient.ind with | mk q => ?_
    have hE' : E.symm x₀ = ⟨x₀, hx⟩ := E.symm_apply_eq.2 (Subtype.ext hE.symm)
    let p : Path (⟨x₀, hx⟩ : P.tubedAt l) ⟨x₀, hx⟩ :=
      (q.map E.symm.continuous).cast hE'.symm hE'.symm
    exact ⟨FundamentalGroup.fromPath (qmk p), congrArg FundamentalGroup.fromPath
      (hsame p (q.map continuous_subtype_val) fun t =>
        congrArg Subtype.val (E.apply_symm_apply (q t)).symm)⟩

include hD hx₀ in
/-- The point of the torus is on a level. -/
theorem mem_compl_surface : (x₀ : M) ∈ C.surfaceᶜ := by
  obtain ⟨-, u, k, -, hk⟩ := mem_tubedAt_of_mem_torus x₀.2 hx₀
  have hR : R (x₀ : M) = x₀ := by
    obtain ⟨q, hq⟩ := hx₀
    rw [← hq, hD.map_torus]
  intro h
  rw [surface_eq_collarBand, ← hR, hk] at h
  obtain ⟨⟨y, t⟩, ⟨-, ht⟩, hy⟩ := h
  obtain ⟨⟨y', t'⟩, ⟨-, ht'⟩, hy'⟩ := hD.circle_mem k u
  have e := congrArg Prod.snd (C.isOpenEmbedding.injective (hy.trans hy'.symm))
  rw [mem_singleton_iff] at ht ht'
  exact pow_ne_zero (k + 1) (neg_ne_zero.2 (one_ne_zero (α := ℝ))) (ht' ▸ e ▸ ht)

include hD hx₀ in
/-- The first piece has the group of the complement of the surface. -/
theorem exists_pieceEquiv (hM : TopManifold.IsTopologicalManifold 3 M)
    (hinj : Canon.IsPi1Injective C.surface) :
    ∃ e : FundamentalGroup (P.tubeSplit hl hn).pieceOne
          (Set.inclusion inter_subset_left x₀) ≃*
        FundamentalGroup ↥C.surfaceᶜ ⟨x₀, hD.mem_compl_surface hx₀⟩,
      ∀ g, C.complHom (hD.mem_compl_surface hx₀) (e g) =
        (P.tubeSplit hl hn).pieceHomOne x₀ g := by
  set hxC := hD.mem_compl_surface hx₀
  set j := (P.tubeSplit hl hn).pieceHomOne x₀
  set c := C.complHom hxC
  have hc : Injective c := C.isPi1Injective_compl hM.toOther hinj ⟨x₀, hxC⟩
  have hR : R (x₀ : M) = x₀ := by
    obtain ⟨q, hq⟩ := hx₀
    rw [← hq, hD.map_torus]
  obtain ⟨H, hH0, hH1, hfix⟩ := exists_push_compl_collarBand C
  set B := (collarBand C (Ioo (-1) 1))ᶜ
  have hBC : B ⊆ C.surfaceᶜ := compl_subset_compl.2
    (surface_eq_collarBand C ▸ collarBand_mono C (by norm_num))
  have hone : (P.tubeSplit hl hn).pieceOne ⊆ R ⁻¹' B :=
    fun x hx => hD.pieceOne_eq ▸ hx.1
  -- the outside of the band is injective
  have hBinj : Manifold3.IsPi1Injective B := fun x => by
    let out : C(↥C.surfaceᶜ, B) := ⟨fun y => ⟨H (1, y), hH1 y⟩, by fun_prop⟩
    let inc : C(B, ↥C.surfaceᶜ) := ⟨Set.inclusion hBC, continuous_inclusion hBC⟩
    have hid : out.comp inc = ContinuousMap.id _ :=
      ContinuousMap.ext fun y => Subtype.ext (by
        show (H (1, inc y) : M) = y
        rw [hfix 1 (inc y) y.2]
        rfl)
    have hval : (⟨Subtype.val, continuous_subtype_val⟩ : C(B, M)) =
        (⟨Subtype.val, continuous_subtype_val⟩ : C(↥C.surfaceᶜ, M)).comp inc := rfl
    rw [hval]
    intro u v huv
    simp only [FundamentalGroup.map_comp_apply] at huv
    exact FundamentalGroup.map_injective_of_comp_eq_id inc out hid x
      ((C.isPi1Injective_compl hM.toOther hinj (inc x)) huv)
  have hpre : Manifold3.IsPi1Injective P.pieceOne :=
    hD.pieceOne_eq ▸ hD.isPi1Injective_preimage B hBinj
  have hpush := P.bijective_map_pushedIncl hl (Set.inclusion inter_subset_left x₀)
  have hjP : ∀ g, j g = FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ :
      C(P.pieceOne, M)) _ (FundamentalGroup.map (P.pushedIncl l) _ g) := fun g => by
    induction g using Path.Homotopic.Quotient.ind with | mk q => rfl
  have hj : Injective j := fun u v huv =>
    hpush.1 (hpre _ ((hjP u).symm.trans (huv.trans (hjP v))))
  have hrange : j.range = c.range := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨g, rfl⟩
      induction g using Path.Homotopic.Quotient.ind with | mk p => ?_
      let p' : Path (⟨x₀, hxC⟩ : ↥C.surfaceᶜ) ⟨x₀, hxC⟩ :=
        { toFun := fun t => ⟨R (p t), hBC (hone (p t).2)⟩
          continuous_toFun := (R.continuous.comp (by fun_prop)).subtype_mk _
          source' := Subtype.ext (by show R (p 0) = x₀; rw [p.source]; exact hR)
          target' := Subtype.ext (by show R (p 1) = x₀; rw [p.target]; exact hR) }
      exact ⟨FundamentalGroup.fromPath (qmk p'), congrArg FundamentalGroup.fromPath
        (hD.qmk_eq_of_map hx₀ (p.map continuous_subtype_val) (p'.map continuous_subtype_val)
          fun _ => rfl)⟩
    · rintro _ ⟨g, rfl⟩
      induction g using Path.Homotopic.Quotient.ind with | mk p => ?_
      have hxB : (x₀ : M) ∈ B := by
        have := hone x₀.2.1
        rwa [mem_preimage, hR] at this
      have hxB' : R (x₀ : M) ∈ B := hR.symm ▸ hxB
      let w : Path (⟨R x₀, hxB'⟩ : B) ⟨R x₀, hxB'⟩ :=
        { toFun := fun t => ⟨H (1, p t), hH1 _⟩
          continuous_toFun := by fun_prop
          source' := Subtype.ext (by
            show (H (1, p 0) : M) = R x₀
            rw [p.source, hfix 1 _ hxB, hR])
          target' := Subtype.ext (by
            show (H (1, p 1) : M) = R x₀
            rw [p.target, hfix 1 _ hxB, hR]) }
      obtain ⟨ρ, hρ⟩ := hD.exists_lift_loop (A := B)
        (hD.pieceOne_eq ▸ hD.isPathConnected_pieceOne) (b := (x₀ : M)) hxB'
        (FundamentalGroup.fromPath (qmk w))
      induction ρ using Path.Homotopic.Quotient.ind with | mk m => ?_
      -- the same loop in the first piece
      let m₁ : Path (P.pushedIncl l (Set.inclusion inter_subset_left x₀))
          (P.pushedIncl l (Set.inclusion inter_subset_left x₀)) :=
        { toFun := fun t => ⟨(m t : M), hD.pieceOne_eq.symm ▸ (m t).2⟩
          continuous_toFun := (continuous_subtype_val.comp m.continuous).subtype_mk _
          source' := Subtype.ext (show ((m 0 : _) : M) = x₀ by rw [m.source])
          target' := Subtype.ext (show ((m 1 : _) : M) = x₀ by rw [m.target]) }
      obtain ⟨g', hg'⟩ := hpush.2 (FundamentalGroup.fromPath (qmk m₁))
      refine ⟨g', ?_⟩
      have e1 : j g' = FundamentalGroup.fromPath (qmk (m.map continuous_subtype_val)) := by
        exact (hjP g').trans ((congrArg _ hg').trans rfl)
      let w' : Path (x₀ : M) x₀ := (w.map continuous_subtype_val).cast hR.symm hR.symm
      let m' : Path (x₀ : M) x₀ :=
        ((m.map continuous_subtype_val).map R.continuous).cast hR.symm hR.symm
      have e2 : qmk m' = qmk w' := by
        exact congrArg (fun x : Quotient (⟨R x₀, hxB'⟩ : B) ⟨R x₀, hxB'⟩ =>
          (x.map (⟨Subtype.val, continuous_subtype_val⟩ : C(B, M))).cast hR.symm hR.symm) hρ
      rw [e1, show c (qmk p) = FundamentalGroup.fromPath (qmk (p.map continuous_subtype_val))
        from rfl]
      refine congrArg FundamentalGroup.fromPath ?_
      rw [← hD.qmk_eq_of_map hx₀ (m.map continuous_subtype_val) m' fun _ => rfl, e2]
      refine (Path.Homotopic.Quotient.eq.2 ⟨{
        toFun := fun v => (H (v.1, p v.2) : M)
        map_zero_left := fun t => congrArg Subtype.val (hH0 _)
        map_one_left := fun t => rfl
        prop' := fun s t ht => ?_ }⟩).symm
      have hp : p t = ⟨x₀, hxC⟩ := by
        rcases ht with rfl | rfl
        exacts [p.source, p.target]
      show (H (s, p t) : M) = p t
      rw [hp, hfix s _ hxB]
  refine ⟨((MonoidHom.ofInjective hj).trans (MulEquiv.subgroupCongr hrange)).trans
    (MonoidHom.ofInjective hc).symm, fun g => ?_⟩
  exact congrArg Subtype.val ((MonoidHom.ofInjective hc).apply_symm_apply
    ((MulEquiv.subgroupCongr hrange) (MonoidHom.ofInjective hj g)))

include hD in
omit [T2Space M] in
/-- A tubed class runs in the complement of the surface. -/
theorem exists_path_of_isTubed (hl : Odd l) {x : M} (hxC : x ∈ C.surfaceᶜ) {ε : ℝ} (hε : ε ≠ 0)
    {y : C.surface} {q : Quotient x (C.collar (y, ε))} (hq : IsTubed C R (P.tubedAt l) q) :
    ∃ τ : Path (⟨x, hxC⟩ : ↥C.surfaceᶜ) (C.sideMap hε y),
      qmk (τ.map continuous_subtype_val) = q := by
  obtain ⟨b, p, η, hp, hη, rfl⟩ := hq
  have hmem : ∀ t, η t ∈ C.surfaceᶜ := fun t h => by
    have h1 : p t ∈ P.pieceOne :=
      (hp t).elim (fun h => h.1) fun h => P.annulus_subset_pieceOne hl h
    rw [hD.pieceOne_eq, mem_preimage, ← hη] at h1
    exact h1 (collarBand_mono C (by norm_num) ((surface_eq_collarBand C).subset h))
  exact ⟨η.subtypeMk hmem, rfl⟩

omit [T2Space M] in
/-- Carrying an HNN extension along an isomorphism of the base keeps it bijective. -/
theorem lift_bijective_of_mulEquiv {G G' H : Type*} [Group G] [Group G'] [Group H]
    (e : G' ≃* G) {A B : Subgroup G} {φ : A ≃* B} {f : G →* H} {t : H}
    {hconj : ∀ a : A, t * f a = f (φ a : G) * t}
    (hbij : Bijective (HNNExtension.lift f t hconj)) {f' : G' →* H} (hf : ∀ g, f (e g) = f' g)
    {A' B' : Subgroup G'} {φ' : A' ≃* B'} (hA : ∀ g, e g ∈ A ↔ g ∈ A')
    (hφ : ∀ a : A', e (φ' a : G') = φ ⟨e a, (hA a).2 a.2⟩)
    (hconj' : ∀ a : A', t * f' a = f' (φ' a : G') * t) :
    Bijective (HNNExtension.lift f' t hconj') := by
  let Φ : HNNExtension G' A' B' φ' →* HNNExtension G A B φ :=
    HNNExtension.lift (HNNExtension.of.comp e.toMonoidHom) HNNExtension.t fun a => by
      show HNNExtension.t * HNNExtension.of (e a) = HNNExtension.of (e (φ' a : G')) * _
      rw [hφ]
      exact HNNExtension.t_mul_of (φ := φ) ⟨e a, (hA a).2 a.2⟩
  let Ψ : HNNExtension G A B φ →* HNNExtension G' A' B' φ' :=
    HNNExtension.lift (HNNExtension.of.comp e.symm.toMonoidHom) HNNExtension.t fun a => by
      have ha : e.symm (a : G) ∈ A' := (hA _).1 (by rw [e.apply_symm_apply]; exact a.2)
      show HNNExtension.t * HNNExtension.of (e.symm a) = HNNExtension.of (e.symm (φ a : G)) * _
      have hφa : e.symm (φ a : G) = (φ' ⟨e.symm a, ha⟩ : G') := e.symm_apply_eq.2 (by
        rw [hφ]
        congr 3
        exact Subtype.ext (e.apply_symm_apply _).symm)
      rw [hφa]
      exact HNNExtension.t_mul_of (φ := φ') ⟨e.symm a, ha⟩
  have h1 : Ψ.comp Φ = MonoidHom.id _ :=
    HNNExtension.hom_ext (by ext g; simp [Φ, Ψ]) (by simp [Φ, Ψ])
  have h2 : Φ.comp Ψ = MonoidHom.id _ :=
    HNNExtension.hom_ext (by ext g; simp [Φ, Ψ]) (by simp [Φ, Ψ])
  have h3 : HNNExtension.lift f' t hconj' = (HNNExtension.lift f t hconj).comp Φ :=
    HNNExtension.hom_ext (by ext g; simp [Φ, hf]) (by simp [Φ])
  rw [h3]
  exact hbij.comp ⟨Function.LeftInverse.injective (DFunLike.congr_fun h1),
    Function.RightInverse.surjective (DFunLike.congr_fun h2)⟩

include hD hx₀ in
/-- **The stable letter.** The group of the manifold is the HNN extension of the first piece
along two copies of the group of the surface, inside that of the new surface, whose stable letter
crosses the band between tubed classes to the levels. -/
theorem exists_stableLetter [CompactSpace M] [PathConnectedSpace M]
    (hM : TopManifold.IsTopologicalManifold 3 M) (hinj : Canon.IsPi1Injective C.surface)
    (hS : IsPathConnected C.surface) (hconn : IsPathConnected (P.tubedAt l)) :
    ∃ (s : C.surface) (σm : Quotient (x₀ : M) (C.collar (s, -1)))
      (σp : Quotient (x₀ : M) (C.collar (s, 1)))
      (jm jp : FundamentalGroup C.surface s →*
        FundamentalGroup (P.tubeSplit hl hn).pieceOne (Set.inclusion inter_subset_left x₀))
      (φ : jm.range ≃* jp.range)
      (hconj : ∀ a : jm.range, crossClass C σm σp * (P.tubeSplit hl hn).pieceHomOne x₀ a =
        (P.tubeSplit hl hn).pieceHomOne x₀ (φ a : _) * crossClass C σm σp),
      IsTubed C R (P.tubedAt l) σm ∧ IsTubed C R (P.tubedAt l) σp ∧
      (∀ d, (P.tubeSplit hl hn).pieceHomOne x₀ (jm d) =
        FundamentalGroup.fromPath ((σm.trans (levelClass C (-1) d.toPath)).trans σm.symm)) ∧
      (∀ d, (P.tubeSplit hl hn).pieceHomOne x₀ (jp d) =
        FundamentalGroup.fromPath ((σp.trans (levelClass C 1 d.toPath)).trans σp.symm)) ∧
      Injective jm ∧ Injective jp ∧
      jm.range ≤ ((P.tubeSplit hl hn).surfaceHomOne x₀).range ∧
      jp.range ≤ ((P.tubeSplit hl hn).surfaceHomOne x₀).range ∧
      (∀ d, φ ⟨jm d, d, rfl⟩ = ⟨jp d, d, rfl⟩) ∧
      Injective ((P.tubeSplit hl hn).pieceHomOne x₀) ∧
      Bijective (HNNExtension.lift ((P.tubeSplit hl hn).pieceHomOne x₀)
        (crossClass C σm σp) hconj) := by
  have hx₀' : (x₀ : M) ∈ range P.torus := hx₀
  set hx := (mem_tubedAt_of_mem_torus x₀.2 hx₀).1
  set hxC := hD.mem_compl_surface hx₀
  obtain ⟨e, he⟩ := hD.exists_pieceEquiv hx₀ hM hinj
  set j := (P.tubeSplit hl hn).pieceHomOne x₀
  have hjinj : Injective j := fun u v huv => e.injective
    (C.isPi1Injective_compl hM.toOther hinj ⟨x₀, hxC⟩ (by
      show C.complHom hxC (e u) = C.complHom hxC (e v)
      rw [he, he, huv]))
  obtain ⟨s, hs⟩ := hS.nonempty
  obtain ⟨σm, hm⟩ := hD.exists_isTubed hl hconn hS hx hx₀ (.inl rfl) ⟨s, hs⟩
  obtain ⟨σp, hp⟩ := hD.exists_isTubed hl hconn hS hx hx₀ (.inr rfl) ⟨s, hs⟩
  have hb : (-1 : ℝ) ≠ 0 := by norm_num
  obtain ⟨πm, hπm⟩ := hD.exists_path_of_isTubed hl hxC hb hm
  obtain ⟨πp, hπp⟩ := hD.exists_path_of_isTubed hl hxC one_ne_zero hp
  have hside : ∀ {a : ℝ} (ha : a ≠ 0) (τ : Path (⟨x₀, hxC⟩ : ↥C.surfaceᶜ) (C.sideMap ha ⟨s, hs⟩))
      (d : FundamentalGroup C.surface ⟨s, hs⟩), C.complHom hxC (C.sideHom hxC ha τ d) =
        FundamentalGroup.fromPath (((qmk (τ.map continuous_subtype_val)).trans
          (levelClass C a d.toPath)).trans (qmk (τ.map continuous_subtype_val)).symm) := by
    intro a ha τ d
    induction d using Path.Homotopic.Quotient.ind with | mk q => ?_
    show qmk ((τ.trans ((q.map (C.sideMap ha).continuous).trans τ.symm)).map
      continuous_subtype_val) = _
    simp only [Path.map_trans, Path.Homotopic.Quotient.mk_trans]
    exact (Path.Homotopic.Quotient.trans_assoc _ _ _).symm
  let jm := e.symm.toMonoidHom.comp (C.sideHom hxC hb πm)
  let jp := e.symm.toMonoidHom.comp (C.sideHom hxC one_ne_zero πp)
  have hjm : ∀ d, j (jm d) =
      FundamentalGroup.fromPath ((σm.trans (levelClass C (-1) d.toPath)).trans σm.symm) :=
    fun d => by
    show j (e.symm _) = _
    rw [← he, e.apply_symm_apply, hside, hπm]
    rfl
  have hjp : ∀ d, j (jp d) =
      FundamentalGroup.fromPath ((σp.trans (levelClass C 1 d.toPath)).trans σp.symm) := fun d => by
    show j (e.symm _) = _
    rw [← he, e.apply_symm_apply, hside, hπp]
    rfl
  have hle : ∀ {a : ℝ}, (a = -1 ∨ a = 1) → ∀ {τ : Quotient (x₀ : M) (C.collar (⟨s, hs⟩, a))},
      IsTubed C R (P.tubedAt l) τ → ∀ (f : FundamentalGroup C.surface ⟨s, hs⟩ →*
        FundamentalGroup (P.tubeSplit hl hn).pieceOne (Set.inclusion inter_subset_left x₀)),
      (∀ d, j (f d) = FundamentalGroup.fromPath ((τ.trans (levelClass C a d.toPath)).trans
        τ.symm)) → f.range ≤ ((P.tubeSplit hl hn).surfaceHomOne x₀).range := by
    rintro a ha τ hτ f hf _ ⟨d, rfl⟩
    have hmem := hD.mem_loopsIn_of_isTubed hx hx₀ ha (hD.isTubed_trans ha hτ d.toPath) hτ
    rw [← hf, loopsIn_tubedAt_eq hx₀] at hmem
    obtain ⟨w, hw, hwf⟩ := hmem
    exact hjinj hwf ▸ hw
  have hsurf : PathConnectedSpace C.surface := isPathConnected_iff_pathConnectedSpace.1 hS
  have : LocallyPathConnectedSpace M := hM.locallyPathConnectedSpace
  obtain ⟨φ, hconj, hφ, hbij⟩ := C.exists_hnn_bijective_of_isPi1Injective hxC one_ne_zero hb πp πm
    rfl rfl (smallLoops_of_nice (nice_of_isTopologicalManifold hM)) hsurf hM.toOther hinj
  have ht : C.crossing hxC one_ne_zero hb πp πm = crossClass C σm σp := by
    subst hπm hπp
    exact congrArg FundamentalGroup.fromPath (Path.Homotopic.Quotient.trans_assoc _ _ _).symm
  have hinj' : ∀ {a : ℝ} (ha : a ≠ 0) (τ : Path (⟨x₀, hxC⟩ : ↥C.surfaceᶜ)
      (C.sideMap ha ⟨s, hs⟩)), Injective (C.sideHom hxC ha τ) := by
    intro a ha τ
    refine (FundamentalGroup.fundamentalGroupMulEquivOfPath τ).symm.injective.comp ?_
    have hlev := isPi1Injective_collarBand C (fun x => hinj x) a
    intro u v huv
    have h := congrArg (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ :
      C(↥C.surfaceᶜ, M)) _) huv
    let up : C(C.surface, collarBand C {a}) :=
      ⟨fun y => ⟨C.collar (y, a), (collar_mem_collarBand C).2 rfl⟩,
        (C.isOpenEmbedding.continuous.comp (by fun_prop)).subtype_mk _⟩
    let down : C(collarBand C {a}, C.surface) :=
      ⟨fun y => (C.coord ⟨y, image_subset_range _ _ y.2⟩).1,
        continuous_fst.comp (C.continuous_coord.comp (continuous_subtype_val.subtype_mk _))⟩
    have hdu : down.comp up = ContinuousMap.id _ := ContinuousMap.ext fun y => by
      show (C.coord ⟨C.collar (y, a), _⟩).1 = y
      rw [show C.coord ⟨C.collar (y, a), image_subset_range _ _ (up y).2⟩ = (y, a) from
        C.isOpenEmbedding.injective (C.collar_coord _)]
    refine FundamentalGroup.map_injective_of_comp_eq_id up down hdu _ (hlev _ ?_)
    rw [← FundamentalGroup.map_comp_apply, ← FundamentalGroup.map_comp_apply] at h
    rw [← FundamentalGroup.map_comp_apply, ← FundamentalGroup.map_comp_apply]
    exact h
  have hmi : Injective jm := e.symm.injective.comp (hinj' hb πm)
  have hpi : Injective jp := e.symm.injective.comp (hinj' one_ne_zero πp)
  let φ' : jm.range ≃* jp.range :=
    (MonoidHom.ofInjective hmi).symm.trans (MonoidHom.ofInjective hpi)
  have hφ' : ∀ d, φ' ⟨jm d, d, rfl⟩ = ⟨jp d, d, rfl⟩ := fun d => by
    show MonoidHom.ofInjective hpi ((MonoidHom.ofInjective hmi).symm _) = _
    rw [show (⟨jm d, d, rfl⟩ : jm.range) = MonoidHom.ofInjective hmi d from rfl,
      MulEquiv.symm_apply_apply]
    rfl
  have hrel : ∀ a : jm.range, crossClass C σm σp * j a = j (φ' a : _) * crossClass C σm σp := by
    rintro ⟨_, d, rfl⟩
    rw [hφ']
    have h := C.crossing_mul_sideHom hxC one_ne_zero hb πp πm d
    rw [ht] at h
    show _ * j (e.symm _) = j (e.symm _) * _
    rw [← he, ← he, e.apply_symm_apply, e.apply_symm_apply]
    exact h
  have hrel₀ : ∀ c : (C.sideHom hxC hb πm).range, crossClass C σm σp * C.complHom hxC (c : _) =
      C.complHom hxC (φ c : _) * crossClass C σm σp := ht ▸ hconj
  have hbij₀ : Bijective (HNNExtension.lift (C.complHom hxC) (crossClass C σm σp) hrel₀) := by
    convert hbij using 3
    exact ht.symm
  refine ⟨⟨s, hs⟩, σm, σp, jm, jp, φ', hrel, hm, hp, hjm, hjp, hmi, hpi,
    hle (.inl rfl) hm jm hjm, hle (.inr rfl) hp jp hjp, hφ', hjinj, ?_⟩
  refine lift_bijective_of_mulEquiv e hbij₀ he (fun g => ?_) ?_ hrel
  · constructor
    · rintro ⟨d, hd⟩
      exact ⟨d, e.injective ((e.apply_symm_apply _).trans hd)⟩
    · rintro ⟨d, rfl⟩
      exact ⟨d, (e.apply_symm_apply _).symm⟩
  · rintro ⟨_, d, rfl⟩
    rw [hφ']
    show e (e.symm _) = _
    rw [e.apply_symm_apply, ← hφ d]
    congr 2
    exact Subtype.ext (e.apply_symm_apply _).symm

/-- The angle in `(0, 2π)` of a map to the circle that avoids `1`. -/
theorem exists_angle_lift {X : Type*} [TopologicalSpace X] (f : C(X, Circle))
    (h : ∀ x, f x ≠ 1) :
    ∃ θ : C(X, ℝ), (∀ x, Circle.exp (θ x) = f x) ∧ ∀ x, f x = Circle.exp π → θ x = π := by
  have hpi : (Circle.exp π : ℂ) = -1 := by simp [Complex.exp_pi_mul_I]
  have hs : ∀ x, -(f x : ℂ) ∈ Complex.slitPlane := fun x => by
    rw [Complex.mem_slitPlane_iff_arg]
    refine ⟨fun harg => h x (Subtype.ext ?_), by simp [Circle.coe_ne_zero]⟩
    have e : -(f x : ℂ) = Complex.exp (π * Complex.I) := by
      conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I (-(f x : ℂ))]
      rw [norm_neg, Circle.norm_coe, harg]
      simp
    rw [Complex.exp_pi_mul_I] at e
    simpa using e
  refine ⟨⟨fun x => π + Complex.arg (-(f x : ℂ)), continuous_const.add
    (continuous_iff_continuousAt.2 fun x => ContinuousAt.comp (g := Complex.arg)
      (Complex.continuousAt_arg (hs x)) (by fun_prop))⟩, fun x => Subtype.ext ?_, fun x hx => ?_⟩
  · show (Circle.exp (π + Complex.arg (-(f x : ℂ))) : ℂ) = f x
    rw [Circle.exp_add, Circle.coe_mul, hpi, Circle.coe_exp]
    have e := Complex.norm_mul_exp_arg_mul_I (-(f x : ℂ))
    rw [norm_neg, Circle.norm_coe, Complex.ofReal_one, one_mul] at e
    rw [e]
    ring
  · show π + Complex.arg (-(f x : ℂ)) = π
    rw [hx, hpi, neg_neg, Complex.arg_one, add_zero]

include hD hx₀ in
/-- The degree is zero on the first piece. -/
theorem windingHom_pieceHomOne (hM : TopManifold.IsTopologicalManifold 3 M)
    (hinj : Canon.IsPi1Injective C.surface) (f : C(M, Circle)) (hf : ∀ y ∉ C.surface, f y ≠ 1)
    (g : FundamentalGroup (P.tubeSplit hl hn).pieceOne (Set.inclusion inter_subset_left x₀)) :
    Canon.windingHom f (x₀ : M) ((P.tubeSplit hl hn).pieceHomOne x₀ g) = 1 := by
  obtain ⟨e, he⟩ := hD.exists_pieceEquiv hx₀ hM hinj
  let i : C(↥C.surfaceᶜ, M) := ⟨Subtype.val, continuous_subtype_val⟩
  obtain ⟨θ, hθ, -⟩ := exists_angle_lift (f.comp i) fun y => hf y y.2
  rw [← he]
  show Canon.windingHom f (i ⟨x₀, hD.mem_compl_surface hx₀⟩) (FundamentalGroup.map i _ (e g)) = 1
  rw [← Canon.windingHom_map, Canon.windingHom_eq_one_of_lift _ θ hθ]
  rfl

include hD in
omit [T2Space M] in
/-- The degree is one on the stable letter. -/
theorem windingHom_crossClass (hl : Odd l) {x : M} (hxC : x ∈ C.surfaceᶜ) (f : C(M, Circle))
    (hf : ∀ y ∉ C.surface, f y ≠ 1)
    (hband : ∀ y : C.surface, ∀ t ∈ Icc (-1 : ℝ) 1, f (C.collar (y, t)) = Circle.exp (π * t))
    {s : C.surface} {σm : Quotient x (C.collar (s, -1))} {σp : Quotient x (C.collar (s, 1))}
    (hm : IsTubed C R (P.tubedAt l) σm) (hp : IsTubed C R (P.tubedAt l) σp) :
    Canon.windingHom f x (crossClass C σm σp) = Multiplicative.ofAdd 1 := by
  obtain ⟨a, rfl⟩ := hD.exists_path_of_isTubed hl hxC (by norm_num) hm
  obtain ⟨b, rfl⟩ := hD.exists_path_of_isTubed hl hxC one_ne_zero hp
  let i : C(↥C.surfaceᶜ, M) := ⟨Subtype.val, continuous_subtype_val⟩
  obtain ⟨θ, hθ, hθπ⟩ := exists_angle_lift (f.comp i) fun y => hf y y.2
  let back : Path (C.sideMap one_ne_zero s) (C.sideMap (by norm_num : (-1 : ℝ) ≠ 0) s) :=
    b.symm.trans a
  let backM : Path (C.collar (s, 1)) (C.collar (s, -1)) := back.map continuous_subtype_val
  let r : Path (C.collar (s, -1)) (C.collar (s, -1)) := (C.fibrePath s (-1) 1).trans backM
  have hπ1 : θ (C.sideMap one_ne_zero s) = π := hθπ _ (by
    show f (C.collar (s, 1)) = _
    rw [hband s 1 (by norm_num), mul_one])
  have hπm : θ (C.sideMap (by norm_num : (-1 : ℝ) ≠ 0) s) = π := hθπ _ (by
    show f (C.collar (s, -1)) = _
    rw [hband s (-1) (by norm_num), mul_neg_one, Circle.exp_eq_exp]
    exact ⟨-1, by push_cast; ring⟩)
  let L : Path (-π) π :=
    (Path.segment (-π) π).trans ((back.map θ.continuous).cast hπ1.symm hπm.symm)
  have hL : ∀ u, Circle.exp (L u) = f (r u) := fun u => by
    simp only [L, r, Path.trans_apply, Path.cast_coe, Path.map_coe, Function.comp_apply]
    split_ifs with h
    · set v : I := ⟨2 * (u : ℝ), _⟩
      rw [C.fibrePath_apply, hband s _ ?_]
      · show Circle.exp (AffineMap.lineMap (-π) π (v : ℝ)) = _
        simp only [AffineMap.lineMap_apply_module, smul_eq_mul]
        congr 1
        ring
      · simp only [AffineMap.lineMap_apply_module, smul_eq_mul, mem_Icc]
        constructor <;> nlinarith [v.2.1, v.2.2]
    · exact hθ (back _)
  let aM : Path x (C.collar (s, -1)) := a.map continuous_subtype_val
  let bM : Path x (C.collar (s, 1)) := b.map continuous_subtype_val
  have hback : backM = bM.symm.trans aM := Path.map_trans _ _ _
  have e : crossClass C (qmk aM) (qmk bM) =
      FundamentalGroup.fromPath (qmk ((aM.trans r).trans aM.symm)) := by
    refine congrArg FundamentalGroup.fromPath ?_
    simp only [r, hback, Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
      Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
      Path.Homotopic.Quotient.trans_refl]
    exact Path.Homotopic.Quotient.trans_assoc _ _ _
  show Canon.windingHom f x (crossClass C (qmk aM) (qmk bM)) = _
  rw [e]
  exact Canon.windingHom_conj f _ r ⟨L, L.continuous⟩ hL (by
    show L 1 - L 0 = _
    rw [L.source, L.target]
    push_cast
    ring)

end IsBandSplit

end CyclicSurgery

end
