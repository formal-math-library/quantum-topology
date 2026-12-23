/-
Classes through the tubed surface of a doubled split and across the band of the collar.
-/
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Compress.Pinned
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Extension.Labels
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Longitude.DoubledSplit
import Canon.Bridge.Proofs.Manifold3.CutHNN
import Canon.Lemmas.FundamentalGroup.VanKampen

/-!
# Classes across the band

In a doubled split the map `R` carries the surface tubed along the annulus `l` to the levels `±1`
of the collar and that annulus, and is the identity on the group at a point of the torus.  So a
class of paths from there to a level that comes from the tubed surface changes along the level by
loops of the tubed surface alone, and a path in the coordinates of the collar between two such
classes is a product of two of these loops and of the crossing of the band.

## Main definitions

* `CyclicSurgery.IsBandSplit`: the properties of a doubled split.
* `CyclicSurgery.levelClass`: a class of paths of the surface carried to a level.
* `CyclicSurgery.IsTubed`: a class of paths to a level through the tubed surface.

## Main results

* `CyclicSurgery.IsBandSplit.exists_isTubed`: the two levels are reached.
* `CyclicSurgery.IsBandSplit.mem_loopsIn_of_isTubed`: two such classes differ by loops of the tubed
  surface.
* `CyclicSurgery.IsBandSplit.band_class`: a path across the band.
-/

open Set Metric Topology Real
open scoped unitInterval
open Path.Homotopic (Quotient)
open Path.Homotopic.Quotient renaming mk → qmk
open CyclicSurgery.Compress

noncomputable section

namespace CyclicSurgery

variable {M : Type} [TopologicalSpace M]

/-- The split pulls back the two sides of the band of a collar along a map that fixes the torus,
with the even circles on the level `-1`. -/
structure IsBandSplit (P : Split M) (C : Canon.TwoSidedCut M) (R : C(M, M)) : Prop where
  pieceOne_eq : P.pieceOne = R ⁻¹' (collarBand C (Ioo (-1) 1))ᶜ
  pieceTwo_eq : P.pieceTwo = R ⁻¹' collarBand C (Icc (-1) 1)
  map_torus : ∀ q, R (P.torus q) = P.torus q
  homotopicRel : R.HomotopicRel (ContinuousMap.id M) (range P.torus)
  exists_section : ∃ e : C(M, M), ∀ y, R (e y) = y
  circle_mem : ∀ k u, P.circle k u ∈ R ⁻¹' collarBand C {(-1 : ℝ) ^ (k + 1)}
  isPathConnected_level : ∀ c : ℝ, IsPathConnected (R ⁻¹' collarBand C {c})
  isPathConnected_pieceOne : IsPathConnected P.pieceOne
  isPathConnected_pieceTwo : IsPathConnected P.pieceTwo
  isPi1Injective_preimage :
    ∀ A : Set M, Manifold3.IsPi1Injective A → Manifold3.IsPi1Injective (R ⁻¹' A)

/-- A class of paths of the surface carried to a level. -/
def levelClass (C : Canon.TwoSidedCut M) (a : ℝ) {y y' : C.surface} (ω : Quotient y y') :
    Quotient (C.collar (y, a)) (C.collar (y', a)) :=
  (Path.Homotopic.prod ω (Quotient.refl a)).map C.collarMap

theorem levelClass_mk (C : Canon.TwoSidedCut M) (a : ℝ) {y y' : C.surface} (l : Path y y') :
    levelClass C a (qmk l) =
      qmk ((l.prod (Path.refl a)).map C.isOpenEmbedding.continuous) := rfl

theorem levelClass_trans (C : Canon.TwoSidedCut M) (a : ℝ) {y y' y'' : C.surface}
    (ω : Quotient y y') (ω' : Quotient y' y'') :
    levelClass C a (ω.trans ω') = (levelClass C a ω).trans (levelClass C a ω') := by
  induction ω using Path.Homotopic.Quotient.ind with | mk l => ?_
  induction ω' using Path.Homotopic.Quotient.ind with | mk l' => ?_
  rw [← Path.Homotopic.Quotient.mk_trans, levelClass_mk, levelClass_mk, levelClass_mk,
    ← Path.Homotopic.Quotient.mk_trans, ← Path.map_trans, Path.trans_prod_eq_prod_trans,
    Path.refl_trans_refl]

theorem levelClass_symm (C : Canon.TwoSidedCut M) (a : ℝ) {y y' : C.surface}
    (ω : Quotient y y') : levelClass C a ω.symm = (levelClass C a ω).symm := by
  induction ω using Path.Homotopic.Quotient.ind with | mk l => ?_
  rfl

/-- A path in the coordinates of the collar goes along its first level and then along a fibre. -/
theorem qmk_map_collar (C : Canon.TwoSidedCut M) {y y' : C.surface} {a b : ℝ}
    (Γ : Path (y, a) (y', b)) :
    qmk (Γ.map C.isOpenEmbedding.continuous) =
      (levelClass C a (qmk (Γ.map continuous_fst))).trans (qmk (C.fibrePath y' a b)) := by
  have h := C.map_collar_eq (qmk Γ)
    (qmk (((Γ.map continuous_fst).prod (Path.refl a)).trans
      ((Path.refl y').prod (Path.segment a b)))) (by
      rw [Path.Homotopic.projLeft, ← Path.Homotopic.Quotient.mk_map, Path.Homotopic.projLeft,
        ← Path.Homotopic.Quotient.mk_map]
      simp only [Path.map_trans, Path.Homotopic.Quotient.mk_trans]
      exact (Path.Homotopic.Quotient.trans_refl _).symm)
  change qmk (Γ.map C.collarMap.continuous) = qmk (Path.map _ C.collarMap.continuous) at h
  simp only [Path.map_trans, Path.Homotopic.Quotient.mk_trans] at h
  exact h

/-- A fibre of the collar is carried along the surface. -/
theorem levelClass_trans_fibre (C : Canon.TwoSidedCut M) (a b : ℝ) {y y' : C.surface}
    (ω : Quotient y y') :
    (levelClass C a ω).trans (qmk (C.fibrePath y' a b)) =
      (qmk (C.fibrePath y a b)).trans (levelClass C b ω) := by
  induction ω using Path.Homotopic.Quotient.ind with | mk l => ?_
  have h := C.map_collar_eq
    (qmk ((l.prod (Path.refl a)).trans ((Path.refl y').prod (Path.segment a b))))
    (qmk (((Path.refl y).prod (Path.segment a b)).trans (l.prod (Path.refl b)))) (by
      rw [Path.Homotopic.projLeft, ← Path.Homotopic.Quotient.mk_map, Path.Homotopic.projLeft,
        ← Path.Homotopic.Quotient.mk_map]
      simp only [Path.map_trans, Path.Homotopic.Quotient.mk_trans]
      exact (Path.Homotopic.Quotient.trans_refl (qmk l)).trans
        (Path.Homotopic.Quotient.refl_trans (qmk l)).symm)
  change qmk (Path.map _ C.collarMap.continuous) = qmk (Path.map _ C.collarMap.continuous) at h
  simp only [Path.map_trans, Path.Homotopic.Quotient.mk_trans] at h
  exact h

/-- A null loop stays null when it is read between equal points. -/
theorem qmk_eq_refl_of_apply_eq {X : Type*} [TopologicalSpace X] {a a' : X} {p : Path a a}
    {p' : Path a' a'} (h : ∀ t, p t = p' t) (hp : qmk p = Path.Homotopic.Quotient.refl a) :
    qmk p' = Path.Homotopic.Quotient.refl a' := by
  obtain rfl : a = a' := by rw [← p.source, ← p'.source, h]
  obtain rfl := Path.ext (funext h)
  exact hp

/-- A class of paths from `x₀` to a point of a level that the map `R` takes from a path in `A`. -/
def IsTubed (C : Canon.TwoSidedCut M) (R : C(M, M)) (A : Set M) {x₀ : M} {ε : ℝ} {y : C.surface}
    (q : Quotient x₀ (C.collar (y, ε))) : Prop :=
  ∃ (b : M) (p : Path x₀ b) (η : Path x₀ (C.collar (y, ε))),
    (∀ t, p t ∈ A) ∧ (∀ t, η t = R (p t)) ∧ qmk η = q

namespace IsBandSplit

variable {P : Split M} {C : Canon.TwoSidedCut M} {R : C(M, M)} (hD : IsBandSplit P C R)
include hD

/-- The surface is the preimage of the two levels. -/
theorem surface_eq : P.surface = R ⁻¹' collarBand C {-1, 1} := by
  rw [Split.surface, hD.pieceOne_eq, hD.pieceTwo_eq, ← preimage_inter, compl_collarBand_inter]

/-- A level `±1` lies over the surface. -/
theorem preimage_level_subset {ε : ℝ} (hε : ε = -1 ∨ ε = 1) :
    R ⁻¹' collarBand C {ε} ⊆ P.surface := by
  rw [hD.surface_eq]
  exact preimage_mono (collarBand_mono C (by rcases hε with rfl | rfl <;> simp))

/-- The map does not move the class of a loop at a point of the torus. -/
theorem qmk_eq_of_map {x₀ : M} (hx₀ : x₀ ∈ range P.torus) (p η : Path x₀ x₀)
    (h : ∀ t, η t = R (p t)) : qmk η = qmk p := by
  obtain ⟨H⟩ := hD.homotopicRel
  refine Path.Homotopic.Quotient.eq.2 ⟨{
    toFun := fun q => H (q.1, p q.2)
    map_zero_left := fun t => (H.apply_zero _).trans (h t).symm
    map_one_left := fun t => H.apply_one _
    prop' := fun s t ht => ?_ }⟩
  have hR : R x₀ = x₀ := by
    obtain ⟨q, rfl⟩ := hx₀
    exact hD.map_torus q
  have hp : p t = x₀ := by
    rcases ht with rfl | rfl
    exacts [p.source, p.target]
  show H (s, p t) = η t
  rw [hp, h t, hp, H.eq_fst s hx₀]

/-- **Loops lift to a path connected preimage**, up to homotopy. -/
theorem exists_lift_loop {A : Set M} (hA : IsPathConnected (R ⁻¹' A)) {b : M} (hb : b ∈ R ⁻¹' A)
    (ω : FundamentalGroup (A) ⟨R b, hb⟩) :
    ∃ ρ : FundamentalGroup (R ⁻¹' A) ⟨b, hb⟩,
      FundamentalGroup.map (⟨fun z => ⟨R z, z.2⟩, by fun_prop⟩ :
        C(R ⁻¹' A, A)) ⟨b, hb⟩ ρ = ω := by
  obtain ⟨e, he⟩ := hD.exists_section
  set G : C(R ⁻¹' A, A) := ⟨fun z => ⟨R z, z.2⟩, by fun_prop⟩
  let E : C(A, R ⁻¹' A) :=
    ⟨fun z => ⟨e z, by rw [mem_preimage, he]; exact z.2⟩, by fun_prop⟩
  have := isPathConnected_iff_pathConnectedSpace.1 hA
  set b' : R ⁻¹' A := ⟨b, hb⟩
  let r := PathConnectedSpace.somePath b' (E (G b'))
  have hGE : ∀ z, G (E z) = z := fun z => Subtype.ext (he z)
  let c : FundamentalGroup (A) (G b') :=
    FundamentalGroup.fromPath (qmk ((r.map G.continuous).cast rfl (hGE (G b')).symm))
  set S := (FundamentalGroup.map G b').range
  have hkey : ∀ l : Path (G b') (G b'),
      c⁻¹ * FundamentalGroup.fromPath (qmk l) * c ∈ S := fun l => by
    refine ⟨FundamentalGroup.fromPath (qmk ((r.trans (l.map E.continuous)).trans r.symm)), ?_⟩
    show FundamentalGroup.fromPath (qmk (((r.trans (l.map E.continuous)).trans r.symm).map
      G.continuous)) = _
    rw [FundamentalGroup.mul_def, FundamentalGroup.mul_def]
    refine congrArg FundamentalGroup.fromPath ?_
    show _ = (qmk ((r.map G.continuous).cast rfl (hGE (G b')).symm)).trans
      ((qmk l).trans (qmk ((r.map G.continuous).cast rfl (hGE (G b')).symm)).symm)
    set c' := (r.map G.continuous).cast rfl (hGE (G b')).symm with hc'
    refine (congrArg qmk ((Path.ext (funext fun t => ?_)) :
      ((r.trans (l.map E.continuous)).trans r.symm).map G.continuous =
        (c'.trans l).trans c'.symm)).trans ?_
    · simp only [hc', Path.map_coe, Function.comp_apply, Path.trans_apply, Path.symm_apply,
        Path.cast_coe]
      split_ifs <;> first | rfl | exact hGE _
    · simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
        Path.Homotopic.Quotient.trans_assoc]
  have hc : c ∈ S := by
    have h := hkey ((r.map G.continuous).cast rfl (hGE (G b')).symm)
    change c⁻¹ * c * c ∈ S at h
    rwa [inv_mul_cancel, one_mul] at h
  induction ω using Path.Homotopic.Quotient.ind with | mk l => ?_
  have h := mul_mem (mul_mem hc (hkey l)) (inv_mem hc)
  have e : c * (c⁻¹ * FundamentalGroup.fromPath (qmk l) * c) * c⁻¹ =
      FundamentalGroup.fromPath (qmk l) := by group
  rw [e] at h
  exact h

variable {l : ℕ} {x₀ : M}

/-- A tubed class carried along the level is tubed. -/
theorem isTubed_trans {ε : ℝ} (hε : ε = -1 ∨ ε = 1) {y y' : C.surface}
    {q : Quotient x₀ (C.collar (y, ε))} (hq : IsTubed C R (P.tubedAt l) q)
    (ω : Quotient y y') : IsTubed C R (P.tubedAt l) (q.trans (levelClass C ε ω)) := by
  obtain ⟨b, p, η, hp, hη, rfl⟩ := hq
  induction ω using Path.Homotopic.Quotient.ind with | mk w => ?_
  have hRb : R b = C.collar (y, ε) := by rw [← p.target, ← hη, η.target]
  have hb : b ∈ R ⁻¹' collarBand C {ε} := by
    rw [mem_preimage, hRb]; exact (collar_mem_collarBand C).2 rfl
  obtain ⟨e, he⟩ := hD.exists_section
  set G : C(R ⁻¹' collarBand C {ε}, collarBand C {ε}) := ⟨fun z => ⟨R z, z.2⟩, by fun_prop⟩
  have := isPathConnected_iff_pathConnectedSpace.1 (hD.isPathConnected_level ε)
  let b₁ : R ⁻¹' collarBand C {ε} := ⟨b, hb⟩
  let b₂ : R ⁻¹' collarBand C {ε} := ⟨e (C.collar (y', ε)), by
    rw [mem_preimage, he]; exact (collar_mem_collarBand C).2 rfl⟩
  let ρ := PathConnectedSpace.somePath b₁ b₂
  -- the path of the level as one in the level
  let W : Path (G b₁) (G b₂) :=
    { toFun := fun t => ⟨C.collar (w t, ε), (collar_mem_collarBand C).2 rfl⟩
      continuous_toFun := (C.isOpenEmbedding.continuous.comp (by fun_prop)).subtype_mk _
      source' := Subtype.ext (by
        show C.collar (w 0, ε) = R b
        rw [w.source, hRb])
      target' := Subtype.ext (by
        show C.collar (w 1, ε) = R (e _)
        rw [w.target, he]) }
  obtain ⟨ρ₀, hρ₀⟩ := hD.exists_lift_loop (hD.isPathConnected_level ε) hb
    (FundamentalGroup.fromPath (qmk (W.trans (ρ.map G.continuous).symm)))
  induction ρ₀ using Path.Homotopic.Quotient.ind with | mk m => ?_
  have hmρ : qmk ((m.trans ρ).map G.continuous) = qmk W := by
    have h : qmk (m.map G.continuous) = qmk (W.trans (ρ.map G.continuous).symm) := hρ₀
    rw [Path.map_trans, Path.Homotopic.Quotient.mk_trans, h, Path.Homotopic.Quotient.mk_trans,
      Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.mk_symm,
      Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.trans_refl]
  let m' : Path b (b₂ : M) := (m.trans ρ).map continuous_subtype_val
  refine ⟨b₂, p.trans m', (η.trans ((m'.map R.continuous).cast hRb.symm (he _).symm)),
    Path.trans_mem hp fun t => Or.inl (hD.preimage_level_subset hε ((m.trans ρ) t).2),
    fun t => ?_, ?_⟩
  · simp only [Path.trans_apply, Path.cast_coe, Path.map_coe, Function.comp_apply]
    split_ifs
    exacts [hη _, rfl]
  · rw [Path.Homotopic.Quotient.mk_trans, levelClass_mk]
    refine congrArg _ ?_
    have h := congrArg (fun x => x.map (⟨Subtype.val, continuous_subtype_val⟩ :
      C(collarBand C {ε}, M))) hmρ
    refine Eq.trans ?_ ((congrArg (fun x : Quotient (G b₁ : M) (G b₂ : M) =>
      x.cast hRb.symm (he _).symm) h).trans ?_)
    · rfl
    · rfl

/-- **Two tubed classes to one point differ by a loop of the tubed surface.** -/
theorem mem_loopsIn_of_isTubed (hx : x₀ ∈ P.tubedAt l) (hxT : x₀ ∈ range P.torus) {ε : ℝ}
    (hε : ε = -1 ∨ ε = 1) {y : C.surface} {q q' : Quotient x₀ (C.collar (y, ε))}
    (hq : IsTubed C R (P.tubedAt l) q) (hq' : IsTubed C R (P.tubedAt l) q') :
    FundamentalGroup.fromPath (q.trans q'.symm) ∈ loopsIn hx := by
  obtain ⟨b, p, η, hp, hη, rfl⟩ := hq
  obtain ⟨b', p', η', hp', hη', rfl⟩ := hq'
  have hR : ∀ {b : M} {p : Path x₀ b} {η : Path x₀ (C.collar (y, ε))},
      (∀ t, η t = R (p t)) → R b = C.collar (y, ε) := fun {b p η} h => by
    rw [← p.target, ← h, η.target]
  have hb' : b' ∈ R ⁻¹' collarBand C {ε} := by
    rw [mem_preimage, hR hη']; exact (collar_mem_collarBand C).2 rfl
  have hb : b ∈ R ⁻¹' collarBand C {ε} := by
    rw [mem_preimage, hR hη]; exact (collar_mem_collarBand C).2 rfl
  obtain ⟨ρ, hρ⟩ := (hD.isPathConnected_level ε).joinedIn b' hb' b hb
  let ρ' : Path b' b := ρ
  -- a path between the ends that goes to a null loop of the level
  set G : C(R ⁻¹' collarBand C {ε}, collarBand C {ε}) := ⟨fun z => ⟨R z, z.2⟩, by fun_prop⟩
  let ρs : Path (⟨b', hb'⟩ : R ⁻¹' collarBand C {ε}) ⟨b, hb⟩ := ρ'.subtypeMk hρ
  obtain ⟨ρ₀, hρ₀⟩ := hD.exists_lift_loop (hD.isPathConnected_level ε) hb'
    (FundamentalGroup.fromPath ((qmk ((ρs.map G.continuous).cast rfl (Subtype.ext
      ((hR hη').trans (hR hη).symm)))).symm))
  induction ρ₀ using Path.Homotopic.Quotient.ind with | mk m => ?_
  have hnull : qmk (((m.trans ρs).map G.continuous).cast rfl
      (Subtype.ext ((hR hη').trans (hR hη).symm))) = Path.Homotopic.Quotient.refl _ := by
    have h : qmk (m.map G.continuous) = (qmk ((ρs.map G.continuous).cast rfl
        (Subtype.ext ((hR hη').trans (hR hη).symm)))).symm := hρ₀
    refine Eq.trans ?_ (Path.Homotopic.Quotient.symm_trans (qmk ((ρs.map G.continuous).cast rfl
      (Subtype.ext ((hR hη').trans (hR hη).symm)))))
    rw [← h, ← Path.Homotopic.Quotient.mk_trans]
    refine congrArg qmk (Path.ext (funext fun t => ?_))
    simp only [Path.cast_coe, Path.map_coe, Function.comp_apply, Path.trans_apply]
    split_ifs <;> rfl
  let loopP : Path x₀ x₀ := (p.trans ((m.trans ρs).map continuous_subtype_val).symm).trans p'.symm
  let loopη : Path x₀ x₀ := (loopP.map R.continuous).cast
    (by obtain ⟨q, rfl⟩ := hxT; exact (hD.map_torus q).symm)
    (by obtain ⟨q, rfl⟩ := hxT; exact (hD.map_torus q).symm)
  have hclass : (qmk η).trans (qmk η').symm = qmk loopη := by
    let mid : Path (C.collar (y, ε)) (C.collar (y, ε)) :=
      (((m.trans ρs).map continuous_subtype_val).map R.continuous).cast (hR hη').symm (hR hη).symm
    have hmid : qmk mid = Path.Homotopic.Quotient.refl _ := by
      refine qmk_eq_refl_of_apply_eq (p := (((m.trans ρs).map G.continuous).cast rfl
        (Subtype.ext ((hR hη').trans (hR hη).symm))).map continuous_subtype_val) (fun t => rfl) ?_
      exact congrArg (fun x => x.map
        (⟨Subtype.val, continuous_subtype_val⟩ : C(collarBand C {ε}, M))) hnull
    have e : loopη = (η.trans mid.symm).trans η'.symm := Path.ext (funext fun t => by
      simp only [loopη, loopP, mid, Path.cast_coe, Path.map_coe, Function.comp_apply,
        Path.trans_apply, Path.symm_apply]
      split_ifs <;> first | exact (hη _).symm | exact (hη' _).symm | rfl)
    rw [e, Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_trans,
      Path.Homotopic.Quotient.mk_symm, Path.Homotopic.Quotient.mk_symm, hmid]
    rw [show (Path.Homotopic.Quotient.refl (C.collar (y, ε))).symm =
      Path.Homotopic.Quotient.refl _ by
        rw [← Path.Homotopic.Quotient.mk_refl, ← Path.Homotopic.Quotient.mk_symm, Path.refl_symm],
      Path.Homotopic.Quotient.trans_refl]
  rw [hclass, hD.qmk_eq_of_map hxT loopP loopη fun t => rfl]
  exact fromPath_mem_loopsIn hx _ (Path.trans_mem (Path.trans_mem hp
    (Path.symm_mem fun t => Or.inl (hD.preimage_level_subset hε ((m.trans ρs) t).2)))
    (Path.symm_mem hp'))

/-- The two levels are reached through the tubed surface. -/
theorem exists_isTubed (hl : Odd l) (hconn : IsPathConnected (P.tubedAt l))
    (hS : IsPathConnected C.surface)
    (hx : x₀ ∈ P.tubedAt l) (hxT : x₀ ∈ range P.torus) {ε : ℝ} (hε : ε = -1 ∨ ε = 1)
    (y : C.surface) : ∃ q : Quotient x₀ (C.collar (y, ε)), IsTubed C R (P.tubedAt l) q := by
  obtain ⟨k, hk, hεk⟩ : ∃ k, (k = l ∨ k = l + 1) ∧ (-1 : ℝ) ^ (k + 1) = ε := by
    rcases hε with rfl | rfl
    · exact ⟨l + 1, .inr rfl, (hl.add_even even_two).neg_one_pow⟩
    · exact ⟨l, .inl rfl, (hl.add_odd odd_one).neg_one_pow⟩
  have hc : P.circle k 1 ∈ P.tubedAt l := Or.inr
    ⟨(1, k), ⟨trivial, by rcases hk with rfl | rfl <;> simp⟩, rfl⟩
  obtain ⟨p, hp⟩ := hconn.joinedIn x₀ hx _ hc
  obtain ⟨⟨y₀, t⟩, ⟨-, ht⟩, hy₀⟩ := hD.circle_mem k 1
  rw [hεk] at ht
  obtain rfl : t = ε := ht
  have := isPathConnected_iff_pathConnectedSpace.1 hS
  refine ⟨_, hD.isTubed_trans hε (q := qmk ((p.map R.continuous).cast
    (by obtain ⟨q, rfl⟩ := hxT; exact (hD.map_torus q).symm) hy₀))
    ⟨_, p, _, hp, fun _ => rfl, rfl⟩ (qmk (PathConnectedSpace.somePath y₀ y))⟩

/-- **A path across the band.** Between tubed classes to two levels it is the product of two loops
of the tubed surface and the crossing of the band at the point `s`. -/
theorem band_class (hx : x₀ ∈ P.tubedAt l) (hxT : x₀ ∈ range P.torus)
    (hS : IsPathConnected C.surface) {a b : ℝ} (ha : a = -1 ∨ a = 1) (hb : b = -1 ∨ b = 1)
    {s : C.surface} {σa : Quotient x₀ (C.collar (s, a))} {σb : Quotient x₀ (C.collar (s, b))}
    (hσa : IsTubed C R (P.tubedAt l) σa) (hσb : IsTubed C R (P.tubedAt l) σb)
    {y y' : C.surface} {q : Quotient x₀ (C.collar (y, a))} {q' : Quotient x₀ (C.collar (y', b))}
    (hq : IsTubed C R (P.tubedAt l) q) (hq' : IsTubed C R (P.tubedAt l) q')
    (Γ : Path (y, a) (y', b)) :
    ∃ (ω : Quotient y s) (ω' : Quotient y' s),
      FundamentalGroup.fromPath ((q.trans (levelClass C a ω)).trans σa.symm) ∈ loopsIn hx ∧
      FundamentalGroup.fromPath ((q'.trans (levelClass C b ω')).trans σb.symm) ∈ loopsIn hx ∧
      FundamentalGroup.fromPath ((q.trans (qmk (Γ.map C.isOpenEmbedding.continuous))).trans
          q'.symm) =
        (FundamentalGroup.fromPath ((q'.trans (levelClass C b ω')).trans σb.symm))⁻¹ *
          FundamentalGroup.fromPath ((σa.trans (qmk (C.fibrePath s a b))).trans σb.symm) *
          FundamentalGroup.fromPath ((q.trans (levelClass C a ω)).trans σa.symm) := by
  have := isPathConnected_iff_pathConnectedSpace.1 hS
  let μ : Quotient y' s := qmk (PathConnectedSpace.somePath y' s)
  refine ⟨(qmk (Γ.map continuous_fst)).trans μ, μ,
    hD.mem_loopsIn_of_isTubed hx hxT ha (hD.isTubed_trans ha hq _) hσa,
    hD.mem_loopsIn_of_isTubed hx hxT hb (hD.isTubed_trans hb hq' _) hσb, ?_⟩
  have hinv : ∀ x : Quotient x₀ x₀, (FundamentalGroup.fromPath x)⁻¹ =
      FundamentalGroup.fromPath x.symm := fun x => rfl
  rw [hinv, FundamentalGroup.mul_def, FundamentalGroup.mul_def, qmk_map_collar, levelClass_trans]
  refine congrArg FundamentalGroup.fromPath ?_
  show _ = ((q.trans ((levelClass C a (qmk (Γ.map continuous_fst))).trans
    (levelClass C a μ))).trans σa.symm).trans
      (((σa.trans (qmk (C.fibrePath s a b))).trans σb.symm).trans
        ((q'.trans (levelClass C b μ)).trans σb.symm).symm)
  simp only [symm_trans', symm_symm', Path.Homotopic.Quotient.trans_assoc]
  rw [← Path.Homotopic.Quotient.trans_assoc σa.symm σa, Path.Homotopic.Quotient.symm_trans,
    Path.Homotopic.Quotient.refl_trans, ← Path.Homotopic.Quotient.trans_assoc σb.symm σb,
    Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans,
    ← Path.Homotopic.Quotient.trans_assoc (levelClass C a μ), levelClass_trans_fibre,
    Path.Homotopic.Quotient.trans_assoc, ← Path.Homotopic.Quotient.trans_assoc (levelClass C b μ),
    Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.refl_trans]

end IsBandSplit

end CyclicSurgery

end
