/-
The annuli of the second piece as crossings of the band.
-/
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Longitude.StableLetter.Split
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Presentation.SurfaceAnnuli
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.TowerFrame.Data
import Canon.Lemmas.FundamentalGroup.FreeLoopHomotopy

/-!
# The annuli across the band

An annulus of the second piece, closed up by paths of the tubed surface, is the crossing of the
band between two loops of that surface, and these two conjugate its circles to the two copies of
one element of the group of the surface.  A product along strands in which each second strand is
such a crossing telescopes to the product of the first strands and the crossing.

## Main definitions

* `CyclicSurgery.closeUp`: a path closed up by two classes from the base point.
* `CyclicSurgery.Split.vertPath`, `CyclicSurgery.Split.circleLoop`: the lines of the torus.

## Main results

* `CyclicSurgery.IsBandSplit.exists_band`: one annulus.
* `CyclicSurgery.strandWord_telescope`: the product.
-/

open Set Topology Real
open scoped unitInterval
open Path.Homotopic (Quotient)
open Path.Homotopic.Quotient renaming mk → qmk
open CyclicSurgery.Compress
open FundamentalGroup (RepresentsLoop representsLoop_fromPath representsLoop_mulEquivOfPath_iff)
open Manifold3.CyclicSurgery (Tower.strandWord)

noncomputable section

namespace CyclicSurgery

/-- The product along first strands and one letter, when each second strand is that letter
between two elements. -/
theorem strandWord_telescope {G : Type*} [Group G] {f g : ℕ → G} {t : G} {A B s : ℕ → G} {m : ℕ}
    (hm : 1 ≤ m) (hf : ∀ j < m, f j = (A (j + 1))⁻¹ * s j * B j)
    (hg : ∀ j, j + 1 < m → g j = (B (j + 1))⁻¹ * t * A (j + 1))
    (hlast : g (m - 1) = (B 0)⁻¹ * t * s m * t * A m) :
    Tower.strandWord f g m = (B 0)⁻¹ * Tower.strandWord s (fun _ => t) (m + 1) * B 0 := by
  have key : ∀ k < m, Tower.strandWord f g k =
      (B k)⁻¹ * Tower.strandWord s (fun _ => t) k * B 0 := by
    intro k
    induction k with
    | zero => simp [Manifold3.CyclicSurgery.Tower.strandWord]
    | succ k ih =>
      intro hk
      show g k * f k * Tower.strandWord f g k = _ * (t * s k * _) * _
      rw [ih (by omega), hg k hk, hf k (by omega)]
      group
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  show g k * f k * Tower.strandWord f g k = _ * (t * s (k + 1) * (t * s k * _)) * _
  rw [key k (by omega), show g k = g (k + 1 - 1) from congrArg g (by omega), hlast,
    hf k (by omega)]
  group

variable {M : Type} [TopologicalSpace M] {x₀ : M}

/-- A path closed up by two classes from the base point. -/
def closeUp {a b : M} (q : Quotient x₀ a) (γ : Quotient a b) (q' : Quotient x₀ b) :
    FundamentalGroup M x₀ :=
  FundamentalGroup.fromPath ((q.trans γ).trans q'.symm)

/-- Closed up paths compose. -/
theorem closeUp_mul {a b c : M} (q : Quotient x₀ a) (γ : Quotient a b) (q' : Quotient x₀ b)
    (δ : Quotient b c) (r : Quotient x₀ c) :
    closeUp q' δ r * closeUp q γ q' = closeUp q (γ.trans δ) r := by
  rw [closeUp, closeUp, closeUp, FundamentalGroup.mul_def]
  refine congrArg FundamentalGroup.fromPath ?_
  show ((q.trans γ).trans q'.symm).trans ((q'.trans δ).trans r.symm) = _
  simp only [Path.Homotopic.Quotient.trans_assoc]
  rw [← Path.Homotopic.Quotient.trans_assoc q'.symm, Path.Homotopic.Quotient.symm_trans,
    Path.Homotopic.Quotient.refl_trans]

/-- A closed up path turned round. -/
theorem closeUp_inv {a b : M} (q : Quotient x₀ a) (γ : Quotient a b) (q' : Quotient x₀ b) :
    (closeUp q γ q')⁻¹ = closeUp q' γ.symm q := by
  show FundamentalGroup.fromPath ((q.trans γ).trans q'.symm).symm = _
  rw [closeUp, symm_trans', symm_trans', symm_symm', Path.Homotopic.Quotient.trans_assoc]

/-- The crossing carries the loops of the lower level to those of the upper. -/
theorem crossClass_mul_closeUp (C : Canon.TwoSidedCut M) {s : C.surface}
    (σm : Quotient x₀ (C.collar (s, -1))) (σp : Quotient x₀ (C.collar (s, 1))) (δ : Quotient s s) :
    crossClass C σm σp * closeUp σm (levelClass C (-1) δ) σm =
      closeUp σp (levelClass C 1 δ) σp * crossClass C σm σp := by
  show closeUp σm (qmk (C.fibrePath s (-1) 1)) σp * _ = _ * closeUp σm _ σp
  rw [closeUp_mul, closeUp_mul, levelClass_trans_fibre]

namespace Split

variable (S : Split M)

/-- The line of the torus at the first coordinate one between two heights. -/
def vertPath (a b : ℝ) : Path (S.tubeMap (1, a)) (S.tubeMap (1, b)) :=
  ((Path.refl (1 : Circle)).prod (Path.segment a b)).map S.continuous_tubeMap

/-- The circle of the torus at a height. -/
def circleLoop (a : ℝ) : Path (S.tubeMap (1, a)) (S.tubeMap (1, a)) :=
  (Canon.circlePath.prod (Path.refl a)).map S.continuous_tubeMap

/-- Paths with the same angles are the same classes on the torus. -/
theorem map_tubeMap_eq {z z' : Circle × ℝ} (Γ Γ' : Quotient z z')
    (h : Path.Homotopic.projLeft Γ = Path.Homotopic.projLeft Γ') :
    Γ.map ⟨S.tubeMap, S.continuous_tubeMap⟩ = Γ'.map ⟨S.tubeMap, S.continuous_tubeMap⟩ := by
  have h' : Path.Homotopic.projRight Γ = Path.Homotopic.projRight Γ' := Subsingleton.elim _ _
  rw [← Path.Homotopic.prod_projLeft_projRight Γ, ← Path.Homotopic.prod_projLeft_projRight Γ',
    h, h']

/-- Two lines make one. -/
theorem vertPath_trans (a b c : ℝ) :
    (qmk (S.vertPath a b)).trans (qmk (S.vertPath b c)) = qmk (S.vertPath a c) := by
  have h := S.map_tubeMap_eq
    (qmk (((Path.refl (1 : Circle)).prod (Path.segment a b)).trans
      ((Path.refl (1 : Circle)).prod (Path.segment b c))))
    (qmk ((Path.refl (1 : Circle)).prod (Path.segment a c))) (by
      rw [Path.Homotopic.projLeft, ← Path.Homotopic.Quotient.mk_map, Path.Homotopic.projLeft,
        ← Path.Homotopic.Quotient.mk_map]
      simp only [Path.map_trans, Path.Homotopic.Quotient.mk_trans]
      exact Path.Homotopic.Quotient.refl_trans _)
  rw [← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_map] at h
  simp only [Path.map_trans, Path.Homotopic.Quotient.mk_trans] at h
  exact h

/-- A circle is carried along a line. -/
theorem circleLoop_trans_vertPath (a b : ℝ) :
    (qmk (S.circleLoop a)).trans (qmk (S.vertPath a b)) =
      (qmk (S.vertPath a b)).trans (qmk (S.circleLoop b)) := by
  have h := S.map_tubeMap_eq
    (qmk ((Canon.circlePath.prod (Path.refl a)).trans
      ((Path.refl (1 : Circle)).prod (Path.segment a b))))
    (qmk (((Path.refl (1 : Circle)).prod (Path.segment a b)).trans
      (Canon.circlePath.prod (Path.refl b)))) (by
      rw [Path.Homotopic.projLeft, ← Path.Homotopic.Quotient.mk_map, Path.Homotopic.projLeft,
        ← Path.Homotopic.Quotient.mk_map]
      simp only [Path.map_trans, Path.Homotopic.Quotient.mk_trans]
      exact (Path.Homotopic.Quotient.trans_refl (qmk Canon.circlePath)).trans
        (Path.Homotopic.Quotient.refl_trans (qmk Canon.circlePath)).symm)
  rw [← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_map] at h
  simp only [Path.map_trans, Path.Homotopic.Quotient.mk_trans] at h
  exact h

end Split

namespace IsBandSplit

variable {P : Split M} {C : Canon.TwoSidedCut M} {R : C(M, M)} (hD : IsBandSplit P C R) {l : ℕ}
  (hx : x₀ ∈ P.tubedAt l) (hxT : x₀ ∈ range P.torus) {s : C.surface}
  {σm : Quotient x₀ (C.collar (s, -1))} {σp : Quotient x₀ (C.collar (s, 1))}
  (hm : IsTubed C R (P.tubedAt l) σm) (hp : IsTubed C R (P.tubedAt l) σp)
  (hS : IsPathConnected C.surface)

include hD hx hxT hm hp hS in
/-- **One annulus.** Closed up by paths of the tubed surface it is the crossing between two loops
of the tubed surface that carry its circles to the two copies of one element, that of the lower
circle in the surface. -/
theorem exists_band {a : ℕ} (ha : Even a) (p : Path x₀ (P.tubeMap (1, (a : ℝ))))
    (hpA : ∀ t, p t ∈ P.tubedAt l) (p' : Path x₀ (P.tubeMap (1, ((a + 1 : ℕ) : ℝ))))
    (hpA' : ∀ t, p' t ∈ P.tubedAt l) :
    ∃ A ∈ loopsIn hx, ∃ B ∈ loopsIn hx, ∃ δ : FundamentalGroup C.surface s,
      closeUp (qmk p) (qmk (P.vertPath a (a + 1 : ℕ))) (qmk p') =
        B⁻¹ * crossClass C σm σp * A ∧
      A * closeUp (qmk p) (qmk (P.circleLoop a)) (qmk p) * A⁻¹ =
        closeUp σm (levelClass C (-1) δ.toPath) σm ∧
      B * closeUp (qmk p') (qmk (P.circleLoop (a + 1 : ℕ))) (qmk p') * B⁻¹ =
        closeUp σp (levelClass C 1 δ.toPath) σp ∧
      ∀ f : C(Circle, C.surface), (∀ u, C.collar (f u, -1) = R (P.circle a u)) →
        RepresentsLoop δ f := by
  have hR0 : R x₀ = x₀ := by
    obtain ⟨q, rfl⟩ := hxT
    exact hD.map_torus q
  have hfix : ∀ z, R (P.tubeMap z) = P.tubeMap z := fun z => hD.map_torus _
  have hlev : ∀ (k : ℕ) (u : Circle), ∃ y : C.surface,
      C.collar (y, (-1 : ℝ) ^ (k + 1)) = R (P.tubeMap (u, (k : ℝ))) := fun k u => by
    obtain ⟨⟨y, ε⟩, ⟨-, hε⟩, hy⟩ := hD.circle_mem k u
    obtain rfl : ε = (-1 : ℝ) ^ (k + 1) := hε
    exact ⟨y, hy⟩
  obtain ⟨y, hy⟩ := hlev a 1
  obtain ⟨y', hy'⟩ := hlev (a + 1) 1
  rw [ha.add_one.neg_one_pow] at hy
  rw [show a + 1 + 1 = a + 2 by omega, pow_add, ha.neg_one_pow, one_mul, neg_one_sq] at hy'
  let η : Path x₀ (C.collar (y, -1)) := (p.map R.continuous).cast hR0.symm hy
  let η' : Path x₀ (C.collar (y', 1)) := (p'.map R.continuous).cast hR0.symm hy'
  -- the annulus in the coordinates of the collar
  have hband : ∀ t, R (P.vertPath a (a + 1 : ℕ) t) ∈ range C.collar := fun t => by
    refine image_subset_range _ _ (mem_preimage.1 (hD.pieceTwo_eq ▸
      P.annulus_subset_pieceTwo ha ⟨(1, Path.segment (a : ℝ) (a + 1 : ℕ) t), ⟨trivial, ?_⟩, rfl⟩))
    exact (convex_Icc (a : ℝ) (a + 1)).segment_subset (left_mem_Icc.2 (by linarith))
      (by push_cast; exact right_mem_Icc.2 (by linarith))
      (Path.range_segment (a : ℝ) (a + 1 : ℕ) ▸ mem_range_self t)
  let Γ : Path ((y, -1) : C.surface × ℝ) (y', 1) :=
    { toFun := fun t => C.coord ⟨R (P.vertPath a (a + 1 : ℕ) t), hband t⟩
      continuous_toFun := C.continuous_coord.comp
        ((R.continuous.comp (P.vertPath a (a + 1 : ℕ)).continuous).subtype_mk _)
      source' := C.isOpenEmbedding.injective ((C.collar_coord _).trans (by simp [hy]))
      target' := C.isOpenEmbedding.injective ((C.collar_coord _).trans (by simp [hy'])) }
  -- its lower circle
  have hcirc : ∀ t, ∃ z : C.surface, C.collar (z, -1) = R (P.circleLoop a t) := fun t => by
    obtain ⟨z, hz⟩ := hlev a (Canon.circlePath t)
    rw [ha.add_one.neg_one_pow] at hz
    exact ⟨z, hz⟩
  have hrange : ∀ t, R (P.circleLoop a t) ∈ range C.collar := fun t => ⟨_, (hcirc t).choose_spec⟩
  let γ : Path y y :=
    { toFun := fun t => (C.coord ⟨R (P.circleLoop a t), hrange t⟩).1
      continuous_toFun := continuous_fst.comp (C.continuous_coord.comp
        ((R.continuous.comp (P.circleLoop a).continuous).subtype_mk _))
      source' := congrArg Prod.fst (show C.coord ⟨_, hrange 0⟩ = (y, -1) from
        C.isOpenEmbedding.injective
          ((C.collar_coord _).trans ((congrArg R (P.circleLoop a).source).trans hy.symm)))
      target' := congrArg Prod.fst (show C.coord ⟨_, hrange 1⟩ = (y, -1) from
        C.isOpenEmbedding.injective
          ((C.collar_coord _).trans ((congrArg R (P.circleLoop a).target).trans hy.symm))) }
  have hγ : ∀ t, C.collar (γ t, -1) = R (P.circleLoop a t) := fun t => by
    obtain ⟨z, hz⟩ := hcirc t
    have e : C.coord ⟨R (P.circleLoop a t), hrange t⟩ = (z, -1) :=
      C.isOpenEmbedding.injective ((C.collar_coord _).trans hz.symm)
    show C.collar ((C.coord _).1, -1) = _
    rw [e, hz]
  have hseg : closeUp (qmk p) (qmk (P.vertPath a (a + 1 : ℕ))) (qmk p') =
      closeUp (qmk η) (qmk (Γ.map C.isOpenEmbedding.continuous)) (qmk η') := by
    have e := hD.qmk_eq_of_map hxT ((p.trans (P.vertPath a (a + 1 : ℕ))).trans p'.symm)
      ((η.trans (Γ.map C.isOpenEmbedding.continuous)).trans η'.symm) fun t => by
      simp only [η, η', Path.trans_apply, Path.symm_apply, Path.cast_coe, Path.map_coe,
        Function.comp_apply]
      split_ifs <;> first | rfl | exact C.collar_coord _
    simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm] at e
    exact congrArg FundamentalGroup.fromPath e.symm
  have hloop : closeUp (qmk p) (qmk (P.circleLoop a)) (qmk p) =
      closeUp (qmk η) (levelClass C (-1) (qmk γ)) (qmk η) := by
    have e := hD.qmk_eq_of_map hxT ((p.trans (P.circleLoop a)).trans p.symm)
      ((η.trans ((γ.prod (Path.refl (-1 : ℝ))).map C.isOpenEmbedding.continuous)).trans η.symm)
      fun t => by
        simp only [η, Path.trans_apply, Path.symm_apply, Path.cast_coe, Path.map_coe,
          Function.comp_apply]
        split_ifs <;> first | rfl | exact hγ _
    simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm] at e
    exact congrArg FundamentalGroup.fromPath e.symm
  have hq : IsTubed C R (P.tubedAt l) (qmk η) := ⟨_, p, η, hpA, fun _ => rfl, rfl⟩
  have hq' : IsTubed C R (P.tubedAt l) (qmk η') := ⟨_, p', η', hpA', fun _ => rfl, rfl⟩
  obtain ⟨ω, ω', hA, hB, he⟩ :=
    hD.band_class hx hxT hS (.inl rfl) (.inr rfl) hm hp hq hq' Γ
  set A := closeUp (qmk η) (levelClass C (-1) ω) σm with hAdef
  set B := closeUp (qmk η') (levelClass C 1 ω') σp
  set S := closeUp (qmk p) (qmk (P.vertPath a (a + 1 : ℕ))) (qmk p') with hSdef
  set Ga := closeUp (qmk p) (qmk (P.circleLoop a)) (qmk p) with hGa
  set Gb := closeUp (qmk p') (qmk (P.circleLoop (a + 1 : ℕ))) (qmk p') with hGb
  set t := crossClass C σm σp
  have hS' : S = B⁻¹ * t * A := hseg.trans he
  let δ : FundamentalGroup C.surface s := FundamentalGroup.fromPath (ω.symm.trans ((qmk γ).trans ω))
  have hlow : A * Ga * A⁻¹ = closeUp σm (levelClass C (-1) δ.toPath) σm := by
    rw [hloop, hAdef, closeUp_inv, closeUp_mul, closeUp_mul, ← levelClass_symm,
      ← levelClass_trans, ← levelClass_trans]
  refine ⟨A, hA, B, hB, δ, hS', hlow, ?_, fun f hf => ?_⟩
  swap
  · obtain ⟨o, rfl⟩ := Path.Homotopic.Quotient.mk_surjective ω
    exact (representsLoop_mulEquivOfPath_iff o).2 (representsLoop_fromPath γ f fun u =>
      congrArg Prod.fst (C.isOpenEmbedding.injective ((hf _).trans (hγ u).symm)))
  have hsq : S * Ga = Gb * S := by
    rw [hSdef, hGa, hGb, closeUp_mul, closeUp_mul, P.circleLoop_trans_vertPath]
  calc B * Gb * B⁻¹ = B * (S * Ga * S⁻¹) * B⁻¹ := by rw [hsq, mul_inv_cancel_right]
    _ = t * (A * Ga * A⁻¹) * t⁻¹ := by rw [hS']; group
    _ = _ := by rw [hlow, crossClass_mul_closeUp, mul_inv_cancel_right]

end IsBandSplit

end CyclicSurgery

end
