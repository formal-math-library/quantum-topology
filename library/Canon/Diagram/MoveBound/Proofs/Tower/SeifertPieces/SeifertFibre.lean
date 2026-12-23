/-
The fibre class of a Seifert fibred piece of space.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.SeifertPieces.Level
import Canon.Diagram.MoveBound.Proofs.Tower.SeifertPieces.SpaceHomology
import Canon.Lemmas.LowDimensionalTopology.SeifertBordered.Split
import Canon.Lemmas.LowDimensionalTopology.SeifertBordered.Translations
import Canon.Lemmas.Brouwer.InvarianceOfDomain
import Canon.Lemmas.NormalSurfaces.SeifertClass.CoverSheets
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Chambers.PieceGroup
import Canon.Manifold3.TorusDecomposition.Proofs.SeifertTrees.FibreClass

/-!
# The fibre class of a piece in space

A compact Seifert fibred piece of space bounded by tori has a bordered Seifert group, whose base
is planar since the boundary carries the homology.  So the regular fibre is central of infinite
order: it gives one class at every point, carried to itself along every path, and at a point of the
frontier it is the class of the fibre through that point, which stays in the frontier.

## Main results

* `LowDimensionalTopology.Tower.exists_isFibreClass`: a Seifert fibred piece of space has a fibre class.
-/

open Set TopManifold
open LowDimensionalTopology.SeifertBordered
open FundamentalGroup (fundamentalGroupMulEquivOfPath fromPath toPath)
open Path.Homotopic.Quotient renaming mk → qmk
open NormalSurfaces.TorusFamily (IsOrbitClass FibreModel)

noncomputable section

namespace LowDimensionalTopology.Tower

/-- In a bordered Seifert group over a planar base the fibre is central. -/
theorem fibre_mul_comm_of_planar {n r : ℕ} {α : Fin r → ℕ} {β : Fin r → ℤ}
    (a : BorderedGroup true 0 n α β) : a * fibre = fibre * a := by
  refine commute_fibre_of_sign ?_
  have hsign : (sign : BorderedGroup true 0 n α β →* ℤˣ) = 1 :=
    PresentedGroup.ext fun a => by
      rcases a with _ | c | ⟨j, -⟩
      exacts [sign_fibre, sign_of _, j.elim0]
  rw [hsign, MonoidHom.one_apply]

/-- A central class is carried to the same class along every path. -/
theorem mulEquivOfPath_eq_of_central {X : Type*} [TopologicalSpace X] {x₀ x : X}
    {t : FundamentalGroup X x₀} (ht : ∀ g, g * t = t * g) (p q : Path x₀ x) :
    fundamentalGroupMulEquivOfPath p t = fundamentalGroupMulEquivOfPath q t := by
  refine (fundamentalGroupMulEquivOfPath q.symm).injective ?_
  rw [← FundamentalGroup.fundamentalGroupMulEquivOfPath_trans,
    FundamentalGroup.fundamentalGroupMulEquivOfPath_loop, MulAut.conj_apply, ht,
    mul_inv_cancel_right, FundamentalGroup.fundamentalGroupMulEquivOfPath_symm_apply]

variable {P : Set (EuclideanSpace ℝ (Fin 3))}

/-- A point of the frontier lies off the core of every fibred solid torus round it. -/
theorem coord_ne_zero_of_mem_frontier {S : Manifold3.SeifertFibration P}
    (K : FibreModel S) (y : K.carrier)
    (hy : ((y : P) : EuclideanSpace ℝ (Fin 3)) ∈ frontier P) :
    ((K.coord y).1 : ℂ) ≠ 0 := by
  intro h0
  obtain ⟨a, ha⟩ := Circle.exp_surjective (K.coord y).2
  let clamp : ℂ → Metric.closedBall (0 : ℂ) 1 := fun z => ⟨(max 1 ‖z‖)⁻¹ • z, by
    rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_eq_abs,
      abs_of_pos (lt_max_of_lt_left one_pos), inv_mul_le_iff₀ (lt_max_of_lt_left one_pos)]
    simp⟩
  have hclampc : Continuous clamp := (((continuous_const.max continuous_norm).inv₀
    fun z => (lt_max_of_lt_left one_pos).ne').smul continuous_id).subtype_mk _
  have hclamp : ∀ z : ℂ, ‖z‖ < 1 → (clamp z : ℂ) = z := fun z hz => by
    simp [clamp, max_eq_left hz.le]
  let ψ : ℂ × ℝ → EuclideanSpace ℝ (Fin 3) := fun v =>
    ((K.coord.symm (clamp v.1, Circle.exp v.2) : K.carrier) : P)
  have hψ : Continuous ψ := continuous_subtype_val.comp (continuous_subtype_val.comp
    (K.coord.symm.continuous.comp ((hclampc.comp continuous_fst).prodMk
      (Circle.exp.continuous.comp continuous_snd))))
  set U : Set (ℂ × ℝ) := Metric.ball 0 1 ×ˢ Ioo (a - Real.pi) (a + Real.pi)
  have hinj : InjOn ψ U := fun v hv w hw he => by
    have h1 := K.coord.symm.injective (Subtype.ext (Subtype.ext he))
    have hv1 := mem_ball_zero_iff.1 hv.1
    have hw1 := mem_ball_zero_iff.1 hw.1
    refine Prod.ext ?_ ?_
    · rw [← hclamp v.1 hv1, ← hclamp w.1 hw1]
      exact congrArg Subtype.val (Prod.ext_iff.1 h1).1
    · obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (Prod.ext_iff.1 h1).2
      have hm0 : m = 0 := by
        by_contra hne
        have : (1 : ℤ) ≤ |m| := Int.one_le_abs hne
        have hm' : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast this
        rcases le_or_gt 0 (m : ℝ) with h | h
        · rw [abs_of_nonneg h] at hm'
          nlinarith [hv.2.1, hv.2.2, hw.2.1, hw.2.2, Real.pi_pos]
        · rw [abs_of_neg h] at hm'
          nlinarith [hv.2.1, hv.2.2, hw.2.1, hw.2.2, Real.pi_pos]
      simpa [hm0] using hm
  have hopen : IsOpen (ψ '' U) :=
    Brouwer.isOpen_image_of_injOn_of_finrank_eq (by simp)
      (Metric.isOpen_ball.prod isOpen_Ioo) hψ.continuousOn hinj
  refine hy.2 (interior_maximal ?_ hopen ⟨(0, a), ⟨Metric.mem_ball_self one_pos,
    by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, ?_⟩)
  · rintro _ ⟨v, -, rfl⟩
    exact ((K.coord.symm (clamp v.1, Circle.exp v.2) : K.carrier) : P).2
  · show (((K.coord.symm (clamp 0, Circle.exp a) : K.carrier) : P) : EuclideanSpace ℝ (Fin 3)) = _
    rw [show ((clamp 0, Circle.exp a) : Metric.closedBall (0 : ℂ) 1 × Circle) = K.coord y from
      Prod.ext (Subtype.ext (by simp [clamp, h0])) ha, K.coord.symm_apply_apply]

/-- An orbit class at a point of the frontier is the class of a simple loop of the frontier. -/
theorem exists_frontier_loop_of_isOrbitClass (hP : IsClosed P)
    (hman : IsTopologicalManifold 3 P) (S : Manifold3.SeifertFibration P) {x : P}
    (hx : (x : EuclideanSpace ℝ (Fin 3)) ∈ frontier P) {d : FundamentalGroup P x}
    (hd : IsOrbitClass S d) :
    ∃ l : Path x x, (∀ s, (l s : EuclideanSpace ℝ (Fin 3)) ∈ frontier P) ∧
      InjOn l {s | (s : ℝ) < 1} ∧ fromPath (qmk l) = d := by
  obtain ⟨K, hK, e⟩ := hd
  set y : K.carrier := ⟨x, interior_subset hK⟩
  let p : Path (1 : Circle) 1 := FundamentalGroup.circleLoop (ContinuousMap.id Circle)
  let l : Path x x := (p.map (K.loop y).continuous).cast (K.loop_one y).symm (K.loop_one y).symm
  have hlf : ∀ s, (l s : EuclideanSpace ℝ (Fin 3)) ∈ frontier P := fun s => by
    refine (mem_boundary_iff_mem_frontier hP hman _).1
      (S.mem_boundary_of_rel ((mem_boundary_iff_mem_frontier hP hman x).2 hx) ?_)
    exact S.fibres.symm ((K.range_loop y).subset (mem_range_self _))
  have hl : fromPath (qmk l) = K.loopClass y rfl := by
    show _ = FundamentalGroup.mapOfEq (K.loop y) _ (Circle.positiveGenerator 1)
    rw [NormalSurfaces.SeifertClass.positiveGenerator_one]
    exact (FundamentalGroup.mapOfEq_apply (K.loop y) ((K.loop_one y).trans rfl)
      (fromPath (qmk p))).symm
  have hinj : ∀ s t : unitInterval, l s = l t →
      Circle.exp (2 * Real.pi * (s : ℝ)) = Circle.exp (2 * Real.pi * (t : ℝ)) := fun s t h => by
    have := K.injective_loop (coord_ne_zero_of_mem_frontier K y hx) h
    simpa [p, FundamentalGroup.circleLoop] using this
  have hlt : ∀ a b : ℝ, a ∈ Icc (0 : ℝ) 1 → b ∈ Icc (0 : ℝ) 1 → a - b < 1 → b - a < 1 →
      Circle.exp (2 * Real.pi * a) = Circle.exp (2 * Real.pi * b) → a = b :=
    fun a b _ _ h₁ h₂ h => by
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h
    have hm' : a - b = m := by
      have := Real.pi_pos
      refine mul_left_cancel₀ (show (2 * Real.pi) ≠ 0 by positivity) ?_
      linarith
    obtain rfl : m = 0 := by
      have h3 : (m : ℝ) < 1 := hm' ▸ h₁
      have h4 : (-1 : ℝ) < m := by linarith
      have h3' : m < 1 := by exact_mod_cast h3
      have h4' : -1 < m := by exact_mod_cast h4
      omega
    push_cast at hm'
    linarith
  rcases e with rfl | rfl
  · exact ⟨l, hlf, fun s hs t ht h => Subtype.ext (hlt s t s.2 t.2
      (by linarith [show (s : ℝ) < 1 from hs, t.2.1])
      (by linarith [show (t : ℝ) < 1 from ht, s.2.1])
      (hinj s t h)), hl⟩
  · refine ⟨l.symm, fun s => hlf _, fun s hs t ht h => Subtype.ext ?_, ?_⟩
    · have := hlt (1 - (s : ℝ)) (1 - (t : ℝ)) ⟨by linarith [s.2.2], by linarith [s.2.1]⟩
        ⟨by linarith [t.2.2], by linarith [t.2.1]⟩
        (by linarith [show (t : ℝ) < 1 from ht, s.2.1])
        (by linarith [show (s : ℝ) < 1 from hs, t.2.1])
        (hinj (unitInterval.symm s) (unitInterval.symm t) h)
      linarith
    · rw [← hl, FundamentalGroup.inv_def, Path.Homotopic.Quotient.mk_symm]

/-- **The fibre class.**  A Seifert fibred piece of space bounded by tori has a class at every
point that is central, of infinite order and, in the frontier, that of a loop of the frontier. -/
theorem exists_isFibreClass {t : ℕ} (hP : IsPolyhedronWith t P) (hconn : IsConnected P)
    (hman : IsTopologicalManifold 3 P)
    (htor : ∀ x ∈ frontier P, Nonempty (connectedComponentIn (frontier P) x ≃ₜ Circle × Circle))
    (hS : Nonempty (Manifold3.SeifertFibration P)) :
    ∃ h : ∀ x : P, FundamentalGroup P x, IsFibreClass P h := by
  obtain ⟨S⟩ := hS
  have hc := hP.isCompact
  have : CompactSpace P := isCompact_iff_compactSpace.1 hc
  have : ConnectedSpace P := isConnected_iff_connectedSpace.1 hconn
  have := hman.pathConnectedSpace
  have := hman.locallyPathConnectedSpace
  have hbdy : Canon.manifoldBoundary 3 P = Subtype.val ⁻¹' frontier P := by
    rw [← hman.boundary_eq_other]
    exact Set.ext fun x => mem_boundary_iff_mem_frontier hc.isClosed hman x
  have hne : (Canon.manifoldBoundary 3 P).Nonempty := by
    obtain ⟨z, hz⟩ : (frontier P).Nonempty :=
      nonempty_frontier_iff.2 ⟨hconn.nonempty, fun h => noncompact_univ _ (h ▸ hc)⟩
    exact ⟨⟨z, hc.isClosed.frontier_subset hz⟩, hbdy ▸ hz⟩
  have htor' : ∀ x ∈ Canon.manifoldBoundary 3 P,
      Nonempty (connectedComponentIn (Canon.manifoldBoundary 3 P) x ≃ₜ Circle × Circle) := by
    rw [hbdy]
    intro x hx
    obtain ⟨T⟩ := htor x hx
    have himg : Subtype.val '' connectedComponentIn (Subtype.val ⁻¹' frontier P) x =
        connectedComponentIn (frontier P) (x : EuclideanSpace ℝ (Fin 3)) := by
      refine Subset.antisymm ((isPreconnected_connectedComponentIn.image _
        continuous_subtype_val.continuousOn).subset_connectedComponentIn
        ⟨x, mem_connectedComponentIn hx, rfl⟩
        (image_subset_iff.2 (connectedComponentIn_subset _ _)))
        fun z hz => ?_
      have hsub := connectedComponentIn_subset (frontier P) (x : EuclideanSpace ℝ (Fin 3))
      have hpre : IsPreconnected (Subtype.val ⁻¹' connectedComponentIn (frontier P)
          (x : EuclideanSpace ℝ (Fin 3)) : Set P) := by
        rw [← Topology.IsInducing.subtypeVal.isPreconnected_image, image_preimage_eq_of_subset
          (by rw [Subtype.range_coe]; exact hsub.trans hc.isClosed.frontier_subset)]
        exact isPreconnected_connectedComponentIn
      exact ⟨⟨z, hc.isClosed.frontier_subset (hsub hz)⟩, hpre.subset_connectedComponentIn
        (mem_connectedComponentIn hx) (preimage_mono hsub) hz, rfl⟩
    exact ⟨(Topology.IsEmbedding.subtypeVal.homeomorphImage _).trans
      ((Homeomorph.setCongr himg).trans T)⟩
  obtain ⟨x₀⟩ : Nonempty P := hconn.nonempty.to_subtype
  obtain ⟨ε, g, r, n, α, β, φ, e, hn, hg, hα, -, hφ, hd, hcov, -, horbit, hper⟩ :=
    Chambers.exists_borderedGroup_of_tori hne htor' S x₀
  rw [hman.boundary_eq_other] at hcov
  obtain ⟨rfl, rfl, -⟩ := planar_of_borderedGroup hc hconn hman hg
    (fun i => (show 0 < α i from two_pos.trans_le (hα i)).ne') φ hφ hd hcov e hper
  obtain ⟨t₀, ht₀⟩ := NormalSurfaces.TorusUniqueness.exists_isOrbitClass S x₀
  have hcent : ∀ a, a * t₀ = t₀ * a := fun a => e.injective (by
    rw [map_mul, map_mul]
    rcases horbit t₀ ht₀ with h | h <;> rw [h]
    · exact fibre_mul_comm_of_planar _
    · exact (Commute.inv_right (fibre_mul_comm_of_planar (e a) : Commute (e a) fibre)).eq)
  have hinf : ¬ IsOfFinOrder t₀ := fun hf => by
    obtain ⟨k, hk, hk1⟩ := isOfFinOrder_iff_zpow_eq_one.1 hf
    refine hk (fibre_zpow_eq_one (ε := true) (g := 0) (β := β)
      (fun i => (show 0 < α i from two_pos.trans_le (hα i)).ne') hn ?_)
    have h1 := congrArg e hk1
    rw [map_zpow, map_one] at h1
    rcases horbit t₀ ht₀ with h | h <;> rw [h] at h1
    · exact h1
    · rwa [inv_zpow, inv_eq_one] at h1
  refine ⟨fun x => fundamentalGroupMulEquivOfPath (PathConnectedSpace.somePath x₀ x) t₀,
    ⟨fun x y p => ?_, fun x hf => ?_, fun x hx => ?_⟩⟩
  · rw [← FundamentalGroup.fundamentalGroupMulEquivOfPath_trans]
    exact mulEquivOfPath_eq_of_central hcent _ _
  · refine hinf ?_
    simpa using ((fundamentalGroupMulEquivOfPath (PathConnectedSpace.somePath x₀ x)).symm :
      FundamentalGroup P x →* FundamentalGroup P x₀).isOfFinOrder hf
  · exact exists_frontier_loop_of_isOrbitClass hc.isClosed hman S hx (ht₀.mulEquivOfPath _)

end LowDimensionalTopology.Tower
