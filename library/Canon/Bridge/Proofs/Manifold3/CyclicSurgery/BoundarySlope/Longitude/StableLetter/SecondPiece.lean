/-
The second piece of the tubed split lies in the group of its surface and the stable letter.
-/
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Longitude.StableLetter.Pinch
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Longitude.StableLetter.Split

/-!
# The second piece and the stable letter

The map `R` carries a path in the second piece between two points of the surface into the band,
so closed up by paths in the tubed surface it is a product of loops of that surface and of the
crossing of the band.  The second piece of the split along the pushed tube is the second piece
with the tube, and after the pinch a loop there is a product of paths in one of the two.  So its
group lies in the subgroup of the tubed surface and the crossing.

## Main results

* `CyclicSurgery.IsBandSplit.fromPath_mem_of_pieceTwo`: across the band.
* `CyclicSurgery.IsBandSplit.pieceHomTwo_range_le`: the second piece of the tubed split.
-/

open Set Metric Topology Real
open scoped unitInterval NNReal
open Path.Homotopic (Quotient)
open Path.Homotopic.Quotient renaming mk → qmk
open CyclicSurgery.Compress

noncomputable section

namespace CyclicSurgery

variable {M : Type} [TopologicalSpace M]

/-- The collar at real heights, those below zero read as zero. -/
def Split.realCollar (S : Split M) : C((Circle × Circle) × ℝ, M) :=
  ⟨fun p => S.collar (p.1, p.2.toNNReal),
    S.isOpenEmbedding_collar.continuous.comp
      (continuous_fst.prodMk (continuous_real_toNNReal.comp continuous_snd))⟩

/-- Paths with the same angles are the same classes in the collar at real heights. -/
theorem Split.map_realCollar_eq (S : Split M) {z z' : (Circle × Circle) × ℝ}
    (Γ Γ' : Quotient z z') (h : Path.Homotopic.projLeft Γ = Path.Homotopic.projLeft Γ') :
    Γ.map S.realCollar = Γ'.map S.realCollar := by
  have h' : Path.Homotopic.projRight Γ = Path.Homotopic.projRight Γ' := Subsingleton.elim _ _
  rw [← Path.Homotopic.prod_projLeft_projRight Γ, ← Path.Homotopic.prod_projLeft_projRight Γ',
    h, h']

/-- The path along the height at an angle. -/
def Split.radialPath (S : Split M) (θ : Circle × Circle) (r : ℝ) :
    Path (S.realCollar (θ, 0)) (S.realCollar (θ, r)) :=
  ((Path.refl θ).prod (Path.segment 0 r)).map S.realCollar.continuous

namespace IsBandSplit

variable {P : Split M} {C : Canon.TwoSidedCut M} {R : C(M, M)} (hD : IsBandSplit P C R) {l : ℕ}
  {x₀ : M} (hx : x₀ ∈ P.tubedAt l) (hxT : x₀ ∈ range P.torus) {s : C.surface}
  {σm : Quotient x₀ (C.collar (s, -1))} {σp : Quotient x₀ (C.collar (s, 1))}
  (hm : IsTubed C R (P.tubedAt l) σm) (hp : IsTubed C R (P.tubedAt l) σp)
  (hS : IsPathConnected C.surface) {K : Subgroup (FundamentalGroup M x₀)}
  (hK : loopsIn hx ≤ K) (ht : crossClass C σm σp ∈ K)

include hD hxT hm hp hS hK ht in
/-- **Across the band.** A path of the second piece closed up by paths of the tubed surface. -/
theorem fromPath_mem_of_pieceTwo {a b : M} (ha : a ∈ P.surface) (hb : b ∈ P.surface)
    (p : Path x₀ a) (hpA : ∀ t, p t ∈ P.tubedAt l) (p' : Path x₀ b)
    (hpA' : ∀ t, p' t ∈ P.tubedAt l) (γ : Path a b) (hγ : ∀ t, γ t ∈ P.pieceTwo) :
    FundamentalGroup.fromPath (((qmk p).trans (qmk γ)).trans (qmk p').symm) ∈ K := by
  have hlev : ∀ {z : M}, z ∈ P.surface →
      ∃ (y : C.surface) (ε : ℝ), (ε = -1 ∨ ε = 1) ∧ C.collar (y, ε) = R z := fun {z} hz => by
    rw [hD.surface_eq] at hz
    obtain ⟨⟨y, ε⟩, ⟨-, hε⟩, hy⟩ := hz
    exact ⟨y, ε, hε, hy⟩
  obtain ⟨y, εa, hεa, hy⟩ := hlev ha
  obtain ⟨y', εb, hεb, hy'⟩ := hlev hb
  have hR0 : R x₀ = x₀ := by
    obtain ⟨q, rfl⟩ := hxT
    exact hD.map_torus q
  let η : Path x₀ (C.collar (y, εa)) := (p.map R.continuous).cast hR0.symm hy
  let η' : Path x₀ (C.collar (y', εb)) := (p'.map R.continuous).cast hR0.symm hy'
  have hband : ∀ t, R (γ t) ∈ range C.collar := fun t =>
    image_subset_range _ _ (mem_preimage.1 (hD.pieceTwo_eq ▸ hγ t))
  let Γ : Path ((y, εa) : C.surface × ℝ) (y', εb) :=
    { toFun := fun t => C.coord ⟨R (γ t), hband t⟩
      continuous_toFun := C.continuous_coord.comp
        ((R.continuous.comp γ.continuous).subtype_mk _)
      source' := C.isOpenEmbedding.injective ((C.collar_coord _).trans (by simp [hy]))
      target' := C.isOpenEmbedding.injective ((C.collar_coord _).trans (by simp [hy'])) }
  let ℓ : Path x₀ x₀ := (p.trans γ).trans p'.symm
  let ℓ' : Path x₀ x₀ := (η.trans (Γ.map C.isOpenEmbedding.continuous)).trans η'.symm
  have e : qmk ℓ' = qmk ℓ := hD.qmk_eq_of_map hxT ℓ ℓ' fun t => by
    simp only [ℓ, ℓ', η, η', Path.trans_apply, Path.symm_apply, Path.cast_coe, Path.map_coe,
      Function.comp_apply]
    split_ifs <;> first | rfl | exact C.collar_coord _
  simp only [ℓ, ℓ', Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm] at e
  rw [← e]
  have hq : IsTubed C R (P.tubedAt l) (qmk η) := ⟨a, p, η, hpA, fun _ => rfl, rfl⟩
  have hq' : IsTubed C R (P.tubedAt l) (qmk η') := ⟨b, p', η', hpA', fun _ => rfl, rfl⟩
  have hrefl : ∀ ε : ℝ, qmk (C.fibrePath s ε ε) = Path.Homotopic.Quotient.refl _ := fun ε => by
    rw [← Path.Homotopic.Quotient.mk_refl]
    exact congrArg qmk (Path.ext (funext fun u => by simp [Canon.TwoSidedCut.fibrePath_apply]))
  have hsymm : qmk (C.fibrePath s 1 (-1)) = (qmk (C.fibrePath s (-1) 1)).symm := by
    rw [← Path.Homotopic.Quotient.mk_symm]
    refine congrArg qmk (Path.ext (funext fun u => ?_))
    show C.collar (s, AffineMap.lineMap 1 (-1) (u : ℝ)) =
      C.collar (s, AffineMap.lineMap (-1) 1 (unitInterval.symm u : ℝ))
    rw [unitInterval.coe_symm_eq, AffineMap.lineMap_apply_one_sub]
  have key : ∀ {ε ε' : ℝ} {τ : Quotient x₀ (C.collar (s, ε))} {τ' : Quotient x₀ (C.collar (s, ε'))},
      (hε : ε = -1 ∨ ε = 1) → (hε' : ε' = -1 ∨ ε' = 1) → IsTubed C R (P.tubedAt l) τ →
      IsTubed C R (P.tubedAt l) τ' → ∀ {q : Quotient x₀ (C.collar (y, ε))}
        {q' : Quotient x₀ (C.collar (y', ε'))}, IsTubed C R (P.tubedAt l) q →
      IsTubed C R (P.tubedAt l) q' → ∀ Γ : Path ((y, ε) : C.surface × ℝ) (y', ε'),
      FundamentalGroup.fromPath ((τ.trans (qmk (C.fibrePath s ε ε'))).trans τ'.symm) ∈ K →
      FundamentalGroup.fromPath ((q.trans (qmk (Γ.map C.isOpenEmbedding.continuous))).trans
        q'.symm) ∈ K := by
    intro ε ε' τ τ' hε hε' hσ hτ' q q' hq hq' Γ hmid
    obtain ⟨ω, ω', h1, h2, h3⟩ := hD.band_class hx hxT hS hε hε' hσ hτ' hq hq' Γ
    rw [h3]
    exact mul_mem (mul_mem (inv_mem (hK h2)) hmid) (hK h1)
  rcases hεa with rfl | rfl <;> rcases hεb with rfl | rfl
  · refine key (.inl rfl) (.inl rfl) hm hm hq hq' Γ ?_
    rw [hrefl, Path.Homotopic.Quotient.trans_refl]
    exact hK (hD.mem_loopsIn_of_isTubed hx hxT (.inl rfl) hm hm)
  · exact key (.inl rfl) (.inr rfl) hm hp hq hq' Γ ht
  · refine key (.inr rfl) (.inl rfl) hp hm hq hq' Γ ?_
    have e' : FundamentalGroup.fromPath ((σp.trans (qmk (C.fibrePath s 1 (-1)))).trans σm.symm) =
        (crossClass C σm σp)⁻¹ := by
      show _ = FundamentalGroup.fromPath
        ((σm.trans (qmk (C.fibrePath s (-1) 1))).trans σp.symm).symm
      rw [hsymm, symm_trans', symm_trans', symm_symm', Path.Homotopic.Quotient.trans_assoc]
    rw [e']
    exact inv_mem ht
  · refine key (.inr rfl) (.inr rfl) hp hp hq hq' Γ ?_
    rw [hrefl, Path.Homotopic.Quotient.trans_refl]
    exact hK (hD.mem_loopsIn_of_isTubed hx hxT (.inr rfl) hp hp)

/-- A connecting class to a point of the second piece or of the tube that passes through the
tubed surface. -/
def IsRoute (P : Split M) (l : ℕ) {x₀ : M} (x : M) (q : Quotient x₀ x) : Prop :=
  (x ∈ P.pieceTwo → ∃ (e : M) (_ : e ∈ P.surface) (p : Path x₀ e) (μ : Path e x),
    (∀ t, p t ∈ P.tubedAt l) ∧ (∀ t, μ t ∈ P.pieceTwo) ∧ q = (qmk p).trans (qmk μ)) ∧
  (x ∈ P.tube l → ∃ (θ : Circle × Circle) (r : ℝ) (h : P.realCollar (θ, r) = x)
    (p : Path x₀ (P.realCollar (θ, 0))), 0 ≤ r ∧ (∀ t, p t ∈ P.tubedAt l) ∧
      q = ((qmk p).trans (qmk (P.radialPath θ r))).cast rfl h.symm)

/-- The torus below the band is in the tubed surface. -/
theorem realCollar_zero_mem {θ : Circle × Circle} (hθ : θ.2 ∈ P.band l) :
    P.realCollar (θ, 0) ∈ P.tubedAt l := by
  obtain ⟨t, ht, e⟩ := hθ
  refine .inr ⟨(θ.1, t), ⟨trivial, ht⟩, ?_⟩
  show P.collar ((θ.1, P.rimAngle t), 0) = P.collar (θ, Real.toNNReal 0)
  rw [Real.toNNReal_zero, e]

/-- The angle of a point of the tube, and its height. -/
theorem exists_coord_of_mem_tube {x : M} (h : x ∈ P.tube l) :
    ∃ (θ : Circle × Circle) (r : ℝ), 0 ≤ r ∧ θ.2 ∈ P.band l ∧ P.realCollar (θ, r) = x := by
  obtain ⟨⟨θ, r⟩, ⟨hθ, -⟩, rfl⟩ := h
  exact ⟨θ, r, r.2, hθ, by simp [Split.realCollar]⟩

/-- Every point of the second piece and of the tube has a route. -/
theorem exists_isRoute (hl : Odd l) (hconn : IsPathConnected (P.tubedAt l))
    (h₂ : IsPathConnected P.pieceTwo) (hx : x₀ ∈ P.tubedAt l) (hx2 : x₀ ∈ P.surface) {x : M}
    (hxm : x ∈ P.pieceTwo ∪ P.tube l) : ∃ q : Quotient x₀ x, IsRoute P l x q := by
  by_cases hs : x ∈ P.surface
  · obtain ⟨p, hp⟩ := hconn.joinedIn x₀ hx x (.inl hs)
    refine ⟨qmk p, fun _ => ⟨x, hs, p, Path.refl x, hp, fun _ => hs.2,
      (Path.Homotopic.Quotient.trans_refl _).symm⟩, fun ht => ?_⟩
    obtain ⟨θ, r, hr, hθ, rfl⟩ := exists_coord_of_mem_tube ht
    refine ⟨θ, r, rfl, p.trans (P.radialPath θ r).symm, hr,
      Path.trans_mem hp (Path.symm_mem fun t => .inl ⟨?_, ?_⟩), ?_⟩
    · exact (P.collar_mem_pieceOne _).2 (P.im_pow_nonpos_of_mem_band hl hθ)
    · exact (P.collar_mem_pieceTwo _).2 ((P.collar_mem_pieceTwo _).1 hs.2 :)
    · rw [Path.Homotopic.Quotient.cast_rfl_rfl, Path.Homotopic.Quotient.mk_trans,
        Path.Homotopic.Quotient.mk_symm, Path.Homotopic.Quotient.trans_assoc,
        Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.trans_refl]
  rcases hxm with h | h
  · obtain ⟨μ, hμ⟩ := h₂.joinedIn x₀ hx2.2 x h
    refine ⟨(qmk (Path.refl x₀)).trans (qmk μ), fun _ => ⟨x₀, hx2, .refl x₀, μ, fun _ => hx,
      hμ, rfl⟩, fun ht => absurd ⟨?_, h⟩ hs⟩
    obtain ⟨θ, r, -, hθ, rfl⟩ := exists_coord_of_mem_tube ht
    exact (P.collar_mem_pieceOne _).2 (P.im_pow_nonpos_of_mem_band hl hθ)
  · obtain ⟨θ, r, hr, hθ, rfl⟩ := exists_coord_of_mem_tube h
    obtain ⟨p, hp⟩ := hconn.joinedIn x₀ hx _ (realCollar_zero_mem hθ)
    refine ⟨(qmk p).trans (qmk (P.radialPath θ r)), fun h2 => absurd ⟨?_, h2⟩ hs,
      fun _ => ⟨θ, r, rfl, p, hr, hp, (Path.Homotopic.Quotient.cast_rfl_rfl _).symm⟩⟩
    exact (P.collar_mem_pieceOne _).2 (P.im_pow_nonpos_of_mem_band hl hθ)

/-- A path of the tube between routes closes up to a loop of the tubed surface. -/
theorem conjLoop_mem_of_tube (hx : x₀ ∈ P.tubedAt l) {a b : M} {qa : Quotient x₀ a}
    {qb : Quotient x₀ b} (hqa : IsRoute P l a qa) (hqb : IsRoute P l b qb) (γ : Path a b)
    (hγ : ∀ t, γ t ∈ P.tube l) : conjLoop qa (qmk γ) qb ∈ loopsIn hx := by
  obtain ⟨θ, r, ha, p, hr, hp, rfl⟩ := hqa.2 (by simpa using hγ 0)
  obtain ⟨θ', r', hb, p', hr', hp', rfl⟩ := hqb.2 (by simpa using hγ 1)
  subst ha hb
  rw [Path.Homotopic.Quotient.cast_rfl_rfl, Path.Homotopic.Quotient.cast_rfl_rfl]
  let e := P.isOpenEmbedding_collar.isEmbedding.toHomeomorph
  have hrange : ∀ t, γ t ∈ range P.collar := fun t => image_subset_range _ _ (hγ t)
  let co : I → (Circle × Circle) × ℝ := fun t =>
    ((e.symm ⟨γ t, hrange t⟩).1, ((e.symm ⟨γ t, hrange t⟩).2 : ℝ))
  have hco : ∀ t, P.realCollar (co t) = γ t := fun t => by
    simp only [Split.realCollar, co, ContinuousMap.coe_mk, Real.toNNReal_coe]
    exact congrArg Subtype.val (e.apply_symm_apply ⟨γ t, hrange t⟩)
  have hcoord : ∀ t (ρ : Circle × Circle) (u : ℝ), 0 ≤ u → P.realCollar (ρ, u) = γ t →
      co t = (ρ, u) := fun t ρ u hu h => by
    have h' : e.symm ⟨γ t, hrange t⟩ = (ρ, u.toNNReal) :=
      e.symm_apply_eq.2 (Subtype.ext h.symm)
    simp [co, h', Real.coe_toNNReal u hu]
  let Λ : Path (θ, r) (θ', r') :=
    { toFun := co
      continuous_toFun := (show Continuous fun q : (Circle × Circle) × ℝ≥0 => (q.1, (q.2 : ℝ)) by
        fun_prop).comp (e.symm.continuous.comp (γ.continuous.subtype_mk _))
      source' := hcoord 0 θ r hr γ.source.symm
      target' := hcoord 1 θ' r' hr' γ.target.symm }
  let Λ₀ : Path (P.realCollar (θ, 0)) (P.realCollar (θ', 0)) :=
    ((Λ.map continuous_fst).prod (Path.refl (0 : ℝ))).map P.realCollar.continuous
  have hγΛ : γ = Λ.map P.realCollar.continuous := Path.ext (funext fun t => (hco t).symm)
  have hsq : (qmk (P.radialPath θ r)).trans (qmk γ) =
      (qmk Λ₀).trans (qmk (P.radialPath θ' r')) := by
    have h := P.map_realCollar_eq (qmk (((Path.refl θ).prod (Path.segment 0 r)).trans Λ))
      (qmk (((Λ.map continuous_fst).prod (Path.refl (0 : ℝ))).trans
        ((Path.refl θ').prod (Path.segment 0 r')))) (by
      rw [Path.Homotopic.projLeft, ← Path.Homotopic.Quotient.mk_map, Path.Homotopic.projLeft,
        ← Path.Homotopic.Quotient.mk_map]
      simp only [Path.map_trans, Path.Homotopic.Quotient.mk_trans]
      exact (Path.Homotopic.Quotient.refl_trans (qmk (Λ.map continuous_fst))).trans
        (Path.Homotopic.Quotient.trans_refl _).symm)
    rw [← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_map] at h
    simp only [Path.map_trans, Path.Homotopic.Quotient.mk_trans] at h
    rw [hγΛ]
    exact h
  have e1 : conjLoop ((qmk p).trans (qmk (P.radialPath θ r))) (qmk γ)
      ((qmk p').trans (qmk (P.radialPath θ' r'))) = conjLoop (qmk p) (qmk Λ₀) (qmk p') := by
    simp only [conjLoop, symm_trans', Path.Homotopic.Quotient.trans_assoc]
    rw [← Path.Homotopic.Quotient.trans_assoc (qmk (P.radialPath θ r)), hsq,
      Path.Homotopic.Quotient.trans_assoc, ← Path.Homotopic.Quotient.trans_assoc
        (qmk (P.radialPath θ' r')), Path.Homotopic.Quotient.trans_symm,
      Path.Homotopic.Quotient.refl_trans]
  rw [e1]
  refine conjLoop_mem_loopsIn hx hp (fun t => realCollar_zero_mem ?_) hp'
  obtain ⟨⟨ρ, u⟩, ⟨hρ, -⟩, hq⟩ := hγ t
  show (co t).1.2 ∈ P.band l
  rw [hcoord t ρ u u.2 (by simp [Split.realCollar, hq])]
  exact hρ

include hD hxT hm hp hS hK ht in
/-- A path of the second piece between routes closes up into the subgroup. -/
theorem conjLoop_mem_of_isRoute {a b : M} {qa : Quotient x₀ a} {qb : Quotient x₀ b}
    (hqa : IsRoute P l a qa) (hqb : IsRoute P l b qb) (γ : Path a b)
    (hγ : ∀ t, γ t ∈ P.pieceTwo) : conjLoop qa (qmk γ) qb ∈ K := by
  obtain ⟨e, he, p, μ, hpA, hμ, rfl⟩ := hqa.1 (by simpa using hγ 0)
  obtain ⟨e', he', p', μ', hpA', hμ', rfl⟩ := hqb.1 (by simpa using hγ 1)
  have h := hD.fromPath_mem_of_pieceTwo hx hxT hm hp hS hK ht he he' p hpA p' hpA'
    ((μ.trans γ).trans μ'.symm) (Path.trans_mem (Path.trans_mem hμ hγ) (Path.symm_mem hμ'))
  simp only [conjLoop, symm_trans', Path.Homotopic.Quotient.mk_trans,
    Path.Homotopic.Quotient.mk_symm, Path.Homotopic.Quotient.trans_assoc, inv_mem_iff] at h ⊢
  exact h

include hD hx hxT hm hp hS hK ht in
/-- **The loops of the second piece with the tube.** -/
theorem loopsIn_pushedTwo_le [T2Space M] (hl : Odd l) (hconn : IsPathConnected (P.tubedAt l))
    (h₂ : IsPathConnected P.pieceTwo) (hx2 : x₀ ∈ P.surface) :
    loopsIn (A := P.pushedTwo l) (x₀ := x₀) (Or.inl hx2.2) ≤ K := by
  obtain ⟨G, F, U, hU, hUtwo, hfix, hGU, hGtube⟩ := P.exists_pinch hl
  choose k hk using fun x => exists_isRoute (P := P) hl hconn h₂ hx hx2 (x := x)
  have hG : ∀ x, G x ∈ P.pieceTwo ∪ P.tube l := fun x => by
    by_cases h : (x : M) ∈ P.pieceTwo
    exacts [.inl (hGU x (hUtwo h)), .inr (hGtube x h)]
  let k' : ∀ x ∈ P.pushedTwo l, Quotient x₀ x := fun x hx' =>
    (k _ (hG ⟨x, hx'⟩)).trans (qmk (F.evalAt ⟨x, hx'⟩)).symm
  have hloc : ∀ z ∈ P.pushedTwo l, ∃ O ∈ 𝓝 z, ∀ (x y : M) (hx' : x ∈ P.pushedTwo l)
      (hy : y ∈ P.pushedTwo l) (η : Path x y), (∀ t, η t ∈ O ∩ P.pushedTwo l) →
      conjLoop (k' x hx') (qmk η) (k' y hy) ∈ K := by
    intro z _
    have hmove : ∀ (x y : M) (hx' : x ∈ P.pushedTwo l) (hy : y ∈ P.pushedTwo l) (η : Path x y)
        (hη : ∀ t, η t ∈ P.pushedTwo l),
        conjLoop (k (G ⟨x, hx'⟩) (hG _))
            (qmk ((η.subtypeMk hη).map G.continuous)) (k (G ⟨y, hy⟩) (hG _)) ∈ K →
        conjLoop (k' x hx') (qmk η) (k' y hy) ∈ K := by
      intro x y hx' hy η hη hmem
      have e := Path.Homotopic.Quotient.eq.2
        (Path.Homotopic.map_trans_evalAt F (η.subtypeMk hη))
      rw [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_trans] at e
      have e' : (qmk η).trans (qmk (F.evalAt ⟨y, hy⟩)) = (qmk (F.evalAt ⟨x, hx'⟩)).trans
          (qmk ((η.subtypeMk hη).map G.continuous)) := e
      simp only [conjLoop, k', symm_trans', symm_symm', Path.Homotopic.Quotient.trans_assoc]
        at hmem ⊢
      rwa [← Path.Homotopic.Quotient.trans_assoc (qmk η), e',
        Path.Homotopic.Quotient.trans_assoc, ← Path.Homotopic.Quotient.trans_assoc
          (qmk (F.evalAt ⟨x, hx'⟩)).symm, Path.Homotopic.Quotient.symm_trans,
        Path.Homotopic.Quotient.refl_trans]
    by_cases hz : z ∈ P.pieceTwo
    · refine ⟨U, hU.mem_nhds (hUtwo hz), fun x y hx' hy η hη => hmove x y hx' hy η
        (fun t => (hη t).2) (hD.conjLoop_mem_of_isRoute hx hxT hm hp hS hK ht (hk _ _) (hk _ _) _
          fun t => hGU _ (hη t).1)⟩
    · refine ⟨P.pieceTwoᶜ, P.isClosed_pieceTwo.isOpen_compl.mem_nhds hz, fun x y hx' hy η hη =>
        hmove x y hx' hy η (fun t => (hη t).2) (hK (conjLoop_mem_of_tube hx (hk _ _) (hk _ _) _
          fun t => hGtube _ (hη t).1))⟩
  let L := cosetLabelling K k' hloc
  have hx2' : x₀ ∈ P.pushedTwo l := .inl hx2.2
  rintro _ ⟨g, rfl⟩
  induction g using Path.Homotopic.Quotient.ind with | mk w => ?_
  let η : Path x₀ x₀ := w.map continuous_subtype_val
  have h := QuotientGroup.eq.1 (L.map_path x₀ x₀ hx2' hx2' (.refl x₀) η fun t => (w t).2)
  show FundamentalGroup.fromPath (qmk η) ∈ K
  -- the connecting class at the base point is in the subgroup
  have hk0 : FundamentalGroup.fromPath (k' x₀ hx2') ∈ K := by
    have hG0 : G ⟨x₀, hx2'⟩ = x₀ := (F.apply_one _).symm.trans (hfix 1 _ hx2.2)
    have h0 : conjLoop (Path.Homotopic.Quotient.refl x₀) (qmk (F.evalAt ⟨x₀, hx2'⟩))
        (k _ (hG _)) ∈ K := by
      obtain ⟨e, he, p, μ, hpA, hμ, hkq⟩ := (hk _ (hG ⟨x₀, hx2'⟩)).1 (by rw [hG0]; exact hx2.2)
      rw [hkq]
      have hh := hD.fromPath_mem_of_pieceTwo hx hxT hm hp hS hK ht hx2 he (Path.refl x₀)
        (fun _ => hx) p hpA (((F.evalAt ⟨x₀, hx2'⟩).trans μ.symm)) (Path.trans_mem
          (fun t => by rw [show F.evalAt ⟨x₀, hx2'⟩ t = F (t, ⟨x₀, hx2'⟩) from rfl,
            hfix t _ hx2.2]; exact hx2.2) (Path.symm_mem hμ))
      simp only [conjLoop, symm_trans', Path.Homotopic.Quotient.mk_trans,
        Path.Homotopic.Quotient.mk_symm, Path.Homotopic.Quotient.mk_refl,
        Path.Homotopic.Quotient.trans_assoc, inv_mem_iff] at hh ⊢
      exact hh
    have e0 : conjLoop (Path.Homotopic.Quotient.refl x₀) (qmk (F.evalAt ⟨x₀, hx2'⟩))
        (k _ (hG _)) = FundamentalGroup.fromPath (k' x₀ hx2') := by
      show FundamentalGroup.fromPath (Path.Homotopic.Quotient.symm _) = _
      simp only [k', symm_trans', symm_symm', Path.Homotopic.Quotient.refl_trans]
    exact e0 ▸ h0
  have hc1 : conjLoop ((Path.Homotopic.Quotient.refl x₀).trans (qmk η)) (.refl x₀) (k' x₀ hx2') =
      (FundamentalGroup.fromPath ((qmk η).trans (k' x₀ hx2').symm))⁻¹ := by
    simp [conjLoop, Path.Homotopic.Quotient.refl_trans, Path.Homotopic.Quotient.trans_refl]
  have hc2 : conjLoop (Path.Homotopic.Quotient.refl x₀) (.refl x₀) (k' x₀ hx2') =
      FundamentalGroup.fromPath (k' x₀ hx2') := by
    show FundamentalGroup.fromPath (Path.Homotopic.Quotient.symm _) = _
    simp only [symm_trans', symm_symm']
    refine congrArg FundamentalGroup.fromPath ?_
    rw [← Path.Homotopic.Quotient.mk_refl, ← Path.Homotopic.Quotient.mk_symm, Path.refl_symm,
      Path.Homotopic.Quotient.mk_refl, Path.Homotopic.Quotient.trans_refl,
      Path.Homotopic.Quotient.trans_refl]
  rw [hc1, hc2, inv_inv] at h
  have hη : FundamentalGroup.fromPath (qmk η) =
      FundamentalGroup.fromPath (k' x₀ hx2') *
        FundamentalGroup.fromPath ((qmk η).trans (k' x₀ hx2').symm) := by
    rw [FundamentalGroup.mul_def]
    refine congrArg FundamentalGroup.fromPath ?_
    show _ = ((qmk η).trans (k' x₀ hx2').symm).trans (k' x₀ hx2')
    rw [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
      Path.Homotopic.Quotient.trans_refl]
  have h1 := mul_mem h (inv_mem hk0)
  rw [mul_inv_cancel_right] at h1
  exact hη ▸ mul_mem hk0 h1

end IsBandSplit

namespace IsBandSplit

variable [T2Space M] [CompactSpace M] {P : Split M} {C : Canon.TwoSidedCut M} {R : C(M, M)}
  (hD : IsBandSplit P C R) {l : ℕ} {hl : Odd l} {hn : 2 ≤ P.num}
  {x₀ : (P.tubeSplit hl hn).surface} (hx₀ : (x₀ : M) ∈ range P.torus)

include hD hx₀ in
/-- **The second piece of the tubed split.** -/
theorem pieceHomTwo_range_le (hS : IsPathConnected C.surface)
    (hconn : IsPathConnected (P.tubedAt l)) {s : C.surface}
    {σm : Quotient (x₀ : M) (C.collar (s, -1))} {σp : Quotient (x₀ : M) (C.collar (s, 1))}
    (hm : IsTubed C R (P.tubedAt l) σm) (hp : IsTubed C R (P.tubedAt l) σp) :
    ((P.tubeSplit hl hn).pieceHomTwo x₀).range ≤
      ((P.tubeSplit hl hn).surfaceHomOne x₀).range.map ((P.tubeSplit hl hn).pieceHomOne x₀) ⊔
        Subgroup.zpowers (crossClass C σm σp) := by
  obtain ⟨hx, u, k, -, hk⟩ := mem_tubedAt_of_mem_torus x₀.2 hx₀
  have hx2 : (x₀ : M) ∈ P.surface := hk ▸ P.circle_mem_surface k u
  rw [← loopsIn_tubedAt_eq hx₀]
  exact hD.loopsIn_pushedTwo_le hx hx₀ hm hp hS le_sup_left
    (Subgroup.mem_sup_right (Subgroup.mem_zpowers _)) hl hconn hD.isPathConnected_pieceTwo hx2

end IsBandSplit

end CyclicSurgery

end
