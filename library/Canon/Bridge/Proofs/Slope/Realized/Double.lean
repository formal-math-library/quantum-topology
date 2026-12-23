/-
Straight surfaces from the two sides of a surface that is straight in a collar.
-/
import Canon.Bridge.Proofs.Manifold3.DoubleBand.Middle
import Canon.Bridge.Proofs.Slope.Realized.CollarBand
import Canon.Bridge.Proofs.Slope.StateStraight
import Canon.Other.Proofs.Lemmas.Knot.CableSurface.Realized
import Canon.Other.Proofs.Lemmas.Knot.CompositeExterior.Model
import Canon.Other.Proofs.Lemmas.Topology.InjectiveUnion

/-!
# Straight surfaces from the two sides of a surface

An injective surface that is straight in a collar of the boundary torus is, when its sides can be
told apart, a straight surface with one circle. Otherwise its double, the middle level of a double
band, is one with two circles and twice the Euler characteristic.

## Main results

* `Canon.StateSurface.StraightExterior.hasInjectiveSurface`
-/

noncomputable section

open Set Filter Topology
open scoped Real unitInterval

namespace Canon

open CableSurface

private theorem eq_or_eq_of_sq_eq {z : Circle} (h : z ^ 2 = Circle.exp π) :
    z = Circle.exp (π / 2) ∨ z = Circle.exp (-(π / 2)) := by
  have hi : (Circle.exp (π / 2) : ℂ) = Complex.I := by
    rw [Circle.coe_exp]
    push_cast
    exact Complex.exp_pi_div_two_mul_I
  have h2 : (z : ℂ) ^ 2 = Complex.I ^ 2 := by
    rw [← hi, ← Circle.coe_pow, ← Circle.coe_pow, h, pow_two, ← Circle.exp_add, add_halves]
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 h2 with h' | h'
  · exact Or.inl (Circle.ext (h'.trans hi.symm))
  · refine Or.inr (Circle.ext ?_)
    rw [Circle.exp_neg, Circle.coe_inv, hi, Complex.inv_I, h']

private theorem sq_exp_half (ε : ℝ) (hε : |ε| = 1) : Circle.exp (π * (ε / 2)) ^ 2 = Circle.exp π := by
  rw [pow_two, ← Circle.exp_add]
  rcases eq_or_eq_neg_of_abs_eq hε with rfl | rfl
  · ring_nf
  · rw [← Circle.exp_add_two_pi]
    ring_nf

namespace StateSurface.StraightExterior

variable {K : Knot} {m χ : ℤ} (X : StraightExterior K m χ)

/-- The collar of the boundary torus drawn together to a quarter of its width. -/
def thinCollar (y : Torus × Ico (0 : ℝ) 1) : knotExterior X.tube :=
  X.collar (y.1, ⟨(y.2 : ℝ) / 4, by linarith [y.2.2.1], by linarith [y.2.2.2]⟩)

theorem isOpenEmbedding_thinCollar : IsOpenEmbedding X.thinCollar := by
  let O : Set (Ico (0 : ℝ) 1) := {r | (r : ℝ) < 1 / 4}
  have hO : IsOpen O := isOpen_lt continuous_subtype_val continuous_const
  let e : Ico (0 : ℝ) 1 ≃ₜ O :=
    { toFun := fun r => ⟨⟨(r : ℝ) / 4, by linarith [r.2.1], by linarith [r.2.2]⟩, by
        show (r : ℝ) / 4 < 1 / 4
        linarith [r.2.2]⟩
      invFun := fun r => ⟨4 * (r.1 : ℝ), by linarith [r.1.2.1],
        by linarith [show (r.1 : ℝ) < 1 / 4 from r.2]⟩
      left_inv := fun r => Subtype.ext (by show 4 * ((r : ℝ) / 4) = r; ring)
      right_inv := fun r => Subtype.ext (Subtype.ext (by show 4 * (r.1 : ℝ) / 4 = r.1; ring))
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  exact X.isOpenEmbedding_collar.comp
    ((IsOpenEmbedding.id (X := Torus)).prodMap
      (hO.isOpenEmbedding_subtypeVal.comp e.isOpenEmbedding))

theorem thinCollar_zero (x : Torus) :
    X.thinCollar (x, ⟨0, by simp⟩) = X.isTube.isTubeFamily.boundaryTorus () x := by
  rw [← X.collar_zero x]
  exact congrArg (fun r => X.collar (x, r)) (Subtype.ext (zero_div _))

theorem thinCollar_mem_iff (x : Torus) (r : Ico (0 : ℝ) 1) :
    X.thinCollar (x, r) ∈ X.carrier ↔ lineAngle m x = 1 :=
  X.collar_mem_iff _ _

variable {E : Type} [TopologicalSpace E] (D : DoubleBand X.carrier E)

/-- What is asked of a double band of the surface: it keeps the boundary, and in the thin collar
it turns the angle at constant speed. -/
structure IsCollarBand : Prop where
  mem_torus_iff : ∀ e, ∀ t ∈ Ico (0 : ℝ) 1,
    D.map (e, t) ∈ range (X.isTube.isTubeFamily.boundaryTorus ()) ↔
      (D.proj e : knotExterior X.tube) ∈ range (X.isTube.isTubeFamily.boundaryTorus ())
  exists_base : ∀ e, ∀ t ∈ Ico (0 : ℝ) 1, ∀ x r, D.map (e, t) = X.thinCollar (x, r) →
    ∃ x₀, (D.proj e : knotExterior X.tube) = X.thinCollar (x₀, r)
  exists_sign : ∀ e x₀ r, (D.proj e : knotExterior X.tube) = X.thinCollar (x₀, r) →
    ∃ ε : ℝ, |ε| = 1 ∧
      ∀ t ∈ Ico (0 : ℝ) 1, D.map (e, t) = X.thinCollar (turn x₀ (π * (ε * t)), r)

theorem exists_isCollarBand :
    ∃ (E : Type) (_ : TopologicalSpace E) (_ : CompactSpace E) (_ : T2Space E)
      (D : DoubleBand X.carrier E), X.IsCollarBand D := by
  have := X.isTube.compactSpace_knotExterior
  obtain ⟨E, i1, i2, i3, D, hT, hbase, hsign⟩ := exists_doubleBand_collar
    X.isOpenEmbedding_collar X.collar_mem_iff X.isProperlyEmbedded.isClosed
    X.isProperlyEmbedded.isLocallyBicollared
  refine ⟨E, i1, i2, i3, D, ⟨fun e t ht => ?_, fun e t ht x r he => ?_, fun e x₀ r he => ?_⟩⟩
  · rw [← X.isTube.manifoldBoundary_knotExterior
      (manifoldInterior_eq_univ_of_chartedSpace : manifoldInterior 3 SphereThree = univ)]
    exact hT _ (fun b U hb q hq => hb.mem_manifoldBoundary_iff X.isProperlyEmbedded.isSurface hq)
      e t ht
  · exact hbase e t ht x _ (by show (r : ℝ) / 4 ≤ 1 / 4; linarith [r.2.2]) he
  · exact hsign e x₀ _ (by show (r : ℝ) / 4 ≤ 1 / 4; linarith [r.2.2]) he

variable {X D} [CompactSpace E] [T2Space E]

omit [CompactSpace E] [T2Space E] in
/-- Over a point of the thin collar one side turns forward and one backward. -/
theorem IsCollarBand.exists_side (h : X.IsCollarBand D) {x₀ : Torus} {r : Ico (0 : ℝ) 1}
    (hx : lineAngle m x₀ = 1) {ε : ℝ} (hε : |ε| = 1) :
    ∃ e, (D.proj e : knotExterior X.tube) = X.thinCollar (x₀, r) ∧
      ∀ t ∈ Ico (0 : ℝ) 1, D.map (e, t) = X.thinCollar (turn x₀ (π * (ε * t)), r) := by
  obtain ⟨e, he⟩ := D.surjective_proj ⟨_, (X.thinCollar_mem_iff x₀ r).2 hx⟩
  have he' : (D.proj e : knotExterior X.tube) = X.thinCollar (x₀, r) := congrArg Subtype.val he
  obtain ⟨a, ha, hma⟩ := h.exists_sign e x₀ r he'
  obtain ⟨b, hb, hmb⟩ := h.exists_sign (D.flip e) x₀ r (by rw [D.proj_flip]; exact he')
  rcases abs_eq_abs.1 (ha.trans hε.symm) with rfl | rfl
  · exact ⟨e, he', hma⟩
  rcases abs_eq_abs.1 (hb.trans hε.symm) with rfl | rfl
  · exact ⟨D.flip e, by rw [D.proj_flip]; exact he', hmb⟩
  have ht : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  refine absurd (D.map_injOn ht ht ?_).1 (D.flip_ne e)
  rw [hma _ (Ioo_subset_Ico_self ht), hmb _ (Ioo_subset_Ico_self ht)]

omit [CompactSpace E] [T2Space E] in
theorem IsCollarBand.thinCollar_mem_middle_iff (h : X.IsCollarBand D) (x : Torus)
    (r : Ico (0 : ℝ) 1) :
    X.thinCollar (x, r) ∈ range D.middle ↔ lineAngle m x ^ 2 = Circle.exp π := by
  have ht : (1 / 2 : ℝ) ∈ Ico (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  constructor
  · rintro ⟨e, he⟩
    obtain ⟨x₀, hx₀⟩ := h.exists_base e _ ht x r he
    obtain ⟨ε, hε, hm⟩ := h.exists_sign e x₀ r hx₀
    have h1 : lineAngle m x₀ = 1 := (X.thinCollar_mem_iff x₀ r).1 (hx₀ ▸ (D.proj e).2)
    have h2 := hm _ ht
    rw [show D.map (e, 1 / 2) = X.thinCollar (x, r) from he] at h2
    obtain ⟨rfl, -⟩ := Prod.ext_iff.1 (X.isOpenEmbedding_thinCollar.injective h2)
    rw [lineAngle_turn, h1, one_mul, show ε * (1 / 2) = ε / 2 by ring, sq_exp_half ε hε]
  · intro hx
    obtain ⟨ε, hε, hz⟩ : ∃ ε : ℝ, |ε| = 1 ∧ lineAngle m x = Circle.exp (π * (ε / 2)) := by
      rcases eq_or_eq_of_sq_eq hx with hz | hz
      · exact ⟨1, by simp, hz.trans (by ring_nf)⟩
      · exact ⟨-1, by simp, hz.trans (by ring_nf)⟩
    have h1 : lineAngle m (turn x (-(π * (ε / 2)))) = 1 := by
      rw [lineAngle_turn, hz, ← Circle.exp_add, add_neg_cancel, Circle.exp_zero]
    obtain ⟨e, -, hm⟩ := h.exists_side (r := r) h1 hε
    refine ⟨e, (hm _ ht).trans ?_⟩
    rw [turn_turn, show -(π * (ε / 2)) + π * (ε * (1 / 2)) = 0 by ring, turn_zero]

/-- The middle level is injective on fundamental groups. -/
theorem middle_isPi1Injective (D : DoubleBand X.carrier E) (d : range D.middle) :
    Function.Injective (FundamentalGroup.map
      (⟨Subtype.val, continuous_subtype_val⟩ : C(range D.middle, knotExterior X.tube)) d) := by
  refine fundamentalGroup_map_injective_of_homotopic ⟨D.middleHomotopy⟩ ?_
  have hcomp := (X.isPi1Injective (D.middleProj d)).comp (D.injective_pathQuotient_middleProj d d)
  intro u v huv
  refine hcomp ?_
  induction u using Path.Homotopic.Quotient.ind with | mk γ =>
  induction v using Path.Homotopic.Quotient.ind with | mk δ =>
  exact huv

/-- A path of the middle level that can be pushed into the torus can be pushed there inside the
middle level. -/
theorem IsCollarBand.middle_isBoundaryInjective (h : X.IsCollarBand D) (a b : range D.middle)
    (α : Path a b) (β : Path (a : knotExterior X.tube) b)
    (hβ : ∀ s, β s ∈ range (X.isTube.isTubeFamily.boundaryTorus ()))
    (hαβ : (α.map continuous_subtype_val).Homotopic β) :
    ∃ γ : Path a b, (∀ s, (γ s : knotExterior X.tube) ∈
      range (X.isTube.isTubeFamily.boundaryTorus ())) ∧ α.Homotopic γ := by
  have ht : (1 / 2 : ℝ) ∈ Ico (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  set eD := D.middleHomeomorph
  have hcov : IsCoveringMap D.proj := D.isCoveringMap_proj
  let base := D.middleProj
  let G := D.middleHomotopy
  have hin : ∀ d : range D.middle, (d : knotExterior X.tube) ∈
      range (X.isTube.isTubeFamily.boundaryTorus ()) → ∀ s : I,
        G (s, d) ∈ range (X.isTube.isTubeFamily.boundaryTorus ()) := fun d hd s => by
    have h0 : D.map (eD.symm d, 1 / 2) ∈ range (X.isTube.isTubeFamily.boundaryTorus ()) := by
      rwa [← D.coe_middleHomeomorph, Homeomorph.apply_symm_apply]
    exact (h.mem_torus_iff _ _ ⟨by linarith [s.2.1], by linarith [s.2.2]⟩).2
      ((h.mem_torus_iff _ _ ht).1 h0)
  have ha := hin a (by simpa using hβ 0)
  have hb := hin b (by simpa using hβ 1)
  let α' : Path (base a) (base b) := α.map base.continuous
  let β' : Path (base a : knotExterior X.tube) (base b) :=
    ((G.evalAt a).trans β).trans (G.evalAt b).symm
  have hβ' : ∀ s, β' s ∈ range (X.isTube.isTubeFamily.boundaryTorus ()) := by
    have : range β' ⊆ range (X.isTube.isTubeFamily.boundaryTorus ()) := by
      simp only [β', Path.trans_range, Path.symm_range, union_subset_iff, range_subset_iff]
      exact ⟨⟨fun s => ha s, hβ⟩, fun s => hb s⟩
    exact fun s => this ⟨s, rfl⟩
  have hhom : (α'.map continuous_subtype_val).Homotopic β' := by
    have h1 := Path.Homotopic.map_trans_evalAt G α
    have h2 : ((α'.map continuous_subtype_val).trans (G.evalAt b)).Homotopic
        ((G.evalAt a).trans β) :=
      h1.trans ((Path.Homotopic.refl _).hcomp hαβ)
    have h3 : (((α'.map continuous_subtype_val).trans (G.evalAt b)).trans
        (G.evalAt b).symm).Homotopic (α'.map continuous_subtype_val) :=
      (Path.Homotopic.trans ⟨Path.Homotopy.transAssoc _ _ _⟩
        ((Path.Homotopic.refl _).hcomp ⟨(Path.Homotopy.reflTransSymm _).symm⟩)).trans
          ⟨Path.Homotopy.transRefl _⟩
    exact h3.symm.trans (h2.hcomp (.refl _))
  obtain ⟨γ', hγ', hαγ⟩ := X.isBoundaryInjective _ _ α' β' hβ' hhom
  -- lift it through the covering
  have hst : γ'.toContinuousMap 0 = D.proj (eD.symm a) := γ'.source
  set Γ := hcov.liftPath γ'.toContinuousMap (eD.symm a) hst
  have hΓ : ∀ s, D.proj (Γ s) = γ' s := congrFun (hcov.liftPath_lifts _ _ hst)
  have hΓ0 : Γ 0 = eD.symm a := hcov.liftPath_zero _ _ hst
  have hΓ1 : Γ 1 = eD.symm b := by
    have hst' : α'.toContinuousMap 0 = D.proj (eD.symm a) := α'.source
    have heq := hcov.liftPath_apply_one_eq_of_homotopicRel
      (γ₀ := γ'.toContinuousMap) (γ₁ := α'.toContinuousMap) hαγ.symm (eD.symm a) hst hst'
    refine heq.trans ?_
    have hlift : hcov.liftPath α'.toContinuousMap (eD.symm a) hst' =
        (α.map eD.symm.continuous).toContinuousMap :=
      ((hcov.eq_liftPath_iff' hst').2 ⟨funext fun s => rfl, by simp⟩).symm
    rw [hlift]
    simp
  let γ : Path a b :=
    { toFun := fun s => eD (Γ s)
      continuous_toFun := eD.continuous.comp Γ.continuous
      source' := by show eD (Γ 0) = a; rw [hΓ0, Homeomorph.apply_symm_apply]
      target' := by show eD (Γ 1) = b; rw [hΓ1, Homeomorph.apply_symm_apply] }
  refine ⟨γ, fun s => (h.mem_torus_iff _ _ ht).2 ?_,
    Path.Homotopic.Quotient.eq.1 (D.injective_pathQuotient_middleProj a b ?_)⟩
  · rw [hΓ]; exact hγ' s
  · show (Path.Homotopic.Quotient.mk α).map base = (Path.Homotopic.Quotient.mk γ).map base
    have hγeq : γ.map base.continuous = γ' := Path.ext (funext fun s => by
      show D.proj (eD.symm (eD (Γ s))) = γ' s
      rw [Homeomorph.symm_apply_apply, hΓ])
    rw [← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_map]
    exact Path.Homotopic.Quotient.eq.2 (hγeq.symm ▸ hαγ)

/-- The double of a surface whose sides cannot be told apart is a straight surface with two
circles. -/
theorem IsCollarBand.hasInjectiveSurface_of_preconnected (h : X.IsCollarBand D)
    [PreconnectedSpace E] : HasInjectiveSurface X.isTube m χ := by
  classical
  have := X.isTube.compactSpace_knotExterior
  have hS := X.isProperlyEmbedded
  have : CompactSpace X.carrier := isCompact_iff_compactSpace.1 hS.isClosed.isCompact
  have ht : (1 / 2 : ℝ) ∈ Ico (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  set eD := D.middleHomeomorph
  let side : Circle → ℝ := fun z => if z = Circle.exp (π / 2) then 1 else -1
  have hne : Circle.exp (-(π / 2)) ≠ Circle.exp (π / 2) := fun hh => by
    have := congrArg (fun z : Circle => Complex.arg (z : ℂ)) hh
    rw [Circle.arg_exp (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]),
      Circle.arg_exp (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])] at this
    linarith [Real.pi_pos]
  have hsurf : IsTopologicalManifoldWithBoundary 2 (range D.middle) := by
    refine ⟨inferInstance, inferInstance, fun d => ?_⟩
    obtain ⟨φ, hφ, -⟩ := D.isLocalHomeomorph_proj (eD.symm d)
    obtain ⟨c, hc⟩ := hS.isSurface.exists_chart (φ (eD.symm d))
    exact ⟨(eD.symm.toOpenPartialHomeomorph.trans φ).trans c, ⟨mem_univ _, hφ⟩, hc⟩
  have hconn : IsConnected (range D.middle) := by
    have : Nonempty E := (X.isPathConnected.nonempty.elim fun p hp =>
      (D.surjective_proj ⟨p, hp⟩).elim fun e _ => ⟨e⟩)
    have : ConnectedSpace E := ⟨inferInstance⟩
    exact isConnected_range D.continuous_middle
  let T : StraightSurface X.isTube m :=
    { carrier := range D.middle
      numCircles := 2
      numCircles_pos := two_pos
      numCircles_le := le_rfl
      value := Circle.exp π
      collar := X.thinCollar
      isOpenEmbedding_collar := X.isOpenEmbedding_thinCollar
      collar_zero := X.thinCollar_zero
      collar_mem_iff := h.thinCollar_mem_middle_iff
      width := D.middleBand
      isOpenEmbedding_width := D.isOpenEmbedding_middleBand
      width_zero := D.middleBand_zero
      side := side
      side_eq := fun z _ => by simp only [side]; split <;> simp
      side_ne := fun z z' hz hz' hzz => by
        rcases eq_or_eq_of_sq_eq hz with rfl | rfl <;>
          rcases eq_or_eq_of_sq_eq hz' with rfl | rfl
        · exact absurd rfl hzz
        · simp only [side]; rw [if_neg hne, if_pos trivial]; norm_num
        · simp only [side]; rw [if_neg hne, if_pos trivial]
        · exact absurd rfl hzz
      drift := 0
      width_collar := fun x r t hx => by
        set d : range D.middle := ⟨X.thinCollar (x, r), (h.thinCollar_mem_middle_iff x r).2 hx⟩
        have he : D.map (eD.symm d, 1 / 2) = X.thinCollar (x, r) :=
          congrArg Subtype.val (eD.apply_symm_apply d)
        obtain ⟨x₀, hx₀⟩ := h.exists_base _ _ ht x r he
        obtain ⟨ε, hε, hm⟩ := h.exists_sign _ x₀ r hx₀
        have h1 : lineAngle m x₀ = 1 :=
          (X.thinCollar_mem_iff x₀ r).1 (hx₀ ▸ (D.proj (eD.symm d)).2)
        have h2 := hm _ ht
        rw [he] at h2
        obtain ⟨rfl, -⟩ := Prod.ext_iff.1 (X.isOpenEmbedding_thinCollar.injective h2)
        have hs : side (lineAngle m (turn x₀ (π * (ε * (1 / 2))))) = ε := by
          rw [lineAngle_turn, h1, one_mul]
          rcases eq_or_eq_neg_of_abs_eq hε with rfl | rfl
          · rw [show π * (1 * (1 / 2)) = π / 2 by ring]
            simp [side]
          · rw [show π * (-1 * (1 / 2)) = -(π / 2) by ring]
            exact if_neg hne
        show D.map (eD.symm d, (1 + (t : ℝ)) / 2) = _
        rw [hm _ ⟨by linarith [t.2.1], by linarith [t.2.2]⟩, hs]
        refine congrArg (fun y => X.thinCollar (y, r)) (Prod.ext ?_ ?_)
        · simp [turn]
        · simp only [turn, mul_assoc, ← Circle.exp_add]
          push_cast
          ring_nf
      isClosed_carrier := (isCompact_range D.continuous_middle).isClosed
      isConnected_carrier := hconn
      isSurface := hsurf
      euler := 2 * χ
      hasEulerChar :=
        (X.hasEulerChar_covering E D.proj D.isCoveringMap_proj D.natCard_fibre).of_homeomorph eD }
  refine ⟨m, T, middle_isPi1Injective D,
    fun a b α β hβ hαβ => h.middle_isBoundaryInjective a b α β hβ hαβ, rfl, ?_⟩
  show (χ : ℚ) = ((2 * χ : ℤ) : ℚ) / ((2 : ℕ) : ℚ)
  push_cast
  ring

omit [CompactSpace E] [T2Space E] in
/-- The side of a section to which the circle of the boundary turns is the same all along it. -/
theorem IsCollarBand.exists_sign_section (h : X.IsCollarBand D) {sec : C(X.carrier, E)}
    (hsec : ∀ u, D.proj (sec u) = u) :
    ∃ ε : ℝ, |ε| = 1 ∧ ∀ (z : Circle) (r : Ico (0 : ℝ) 1) (u : X.carrier),
      (u : knotExterior X.tube) = X.thinCollar ((z, z ^ m), r) → ∀ t ∈ Ico (0 : ℝ) 1,
        D.map (sec u, t) = X.thinCollar (turn (z, z ^ m) (π * (ε * t)), r) := by
  let loop : Circle × Ico (0 : ℝ) 1 → X.carrier := fun q =>
    ⟨X.thinCollar ((q.1, q.1 ^ m), q.2), (X.thinCollar_mem_iff _ _).2 (by
      show q.1 ^ (-m) * q.1 ^ m = 1
      rw [zpow_neg, inv_mul_cancel])⟩
  have hloop : Continuous loop := by
    refine Continuous.subtype_mk (X.isOpenEmbedding_thinCollar.continuous.comp ?_) _
    fun_prop
  choose sgn hsgn hturn using fun q : Circle × Ico (0 : ℝ) 1 =>
    h.exists_sign (sec (loop q)) (q.1, q.1 ^ m) q.2 (congrArg Subtype.val (hsec _))
  have hsgnc : Continuous sgn := by
    let K := X.isOpenEmbedding_thinCollar.toOpenPartialHomeomorph X.thinCollar
    have : Nonempty (Torus × Ico (0 : ℝ) 1) := ⟨((1, 1), ⟨0, le_rfl, one_pos⟩)⟩
    have hf : Continuous fun q => D.map (sec (loop q), 1 / 2) :=
      D.continuous_middle.comp (sec.continuous.comp hloop)
    have heq : ∀ q : Circle × Ico (0 : ℝ) 1, (lineAngle m
        ((X.isOpenEmbedding_thinCollar.toOpenPartialHomeomorph X.thinCollar).symm
          (D.map (sec (loop q), 1 / 2))).1 : ℂ) = (Circle.exp (π * (sgn q / 2)) : ℂ) := fun q => by
      rw [hturn q _ ⟨by norm_num, by norm_num⟩,
        X.isOpenEmbedding_thinCollar.toOpenPartialHomeomorph_left_inv, lineAngle_turn]
      simp [lineAngle, zpow_neg, div_eq_mul_inv]
    have hs : ∀ q, sgn q = 2 / π * Complex.arg (Circle.exp (π * (sgn q / 2)) : ℂ) := fun q => by
      have h1 := (abs_le.1 (hsgn q).le)
      rw [Circle.arg_exp (by nlinarith [Real.pi_pos, h1.1]) (by nlinarith [Real.pi_pos, h1.2])]
      field_simp
    refine (continuous_iff_continuousAt.2 fun q => ?_ : Continuous sgn)
    have hc : ContinuousAt (fun q => (Circle.exp (π * (sgn q / 2)) : ℂ)) q := by
      refine ContinuousAt.congr ?_ (Eventually.of_forall heq)
      refine continuous_subtype_val.continuousAt.comp ((lineAngle m).continuous.continuousAt.comp
        (continuous_fst.continuousAt.comp (ContinuousAt.comp
          ((X.isOpenEmbedding_thinCollar.toOpenPartialHomeomorph X.thinCollar).continuousAt_symm ?_)
          hf.continuousAt)))
      rw [hturn q _ ⟨by norm_num, by norm_num⟩]
      exact ⟨_, mem_univ _, rfl⟩
    refine ContinuousAt.congr (continuousAt_const.mul ((Complex.continuousAt_arg ?_).comp hc))
      (Eventually.of_forall fun q' => (hs q').symm)
    refine Complex.mem_slitPlane_iff_arg.2 ⟨?_, Circle.coe_ne_zero _⟩
    have h1 := (abs_le.1 (hsgn q).le)
    rw [Circle.arg_exp (by nlinarith [Real.pi_pos, h1.1]) (by nlinarith [Real.pi_pos, h1.2])]
    nlinarith [Real.pi_pos, h1.2]
  have : PreconnectedSpace (Ico (0 : ℝ) 1) := Subtype.preconnectedSpace isPreconnected_Ico
  set ε₀ := sgn (1, ⟨0, le_rfl, one_pos⟩)
  have hconst : ∀ q, sgn q = ε₀ := fun q => by
    by_contra hne'
    rcases eq_or_eq_neg_of_abs_eq (hsgn q) with h1 | h1 <;>
      rcases eq_or_eq_neg_of_abs_eq (hsgn (1, ⟨0, le_rfl, one_pos⟩)) with h2 | h2
    · exact hne' (h1.trans h2.symm)
    · obtain ⟨q', hq'⟩ := intermediate_value_univ (1, ⟨0, le_rfl, one_pos⟩) q hsgnc
        (show (0 : ℝ) ∈ Icc _ _ by rw [h1, h2]; norm_num)
      simpa [hq'] using hsgn q'
    · obtain ⟨q', hq'⟩ := intermediate_value_univ q (1, ⟨0, le_rfl, one_pos⟩) hsgnc
        (show (0 : ℝ) ∈ Icc _ _ by rw [h1, h2]; norm_num)
      simpa [hq'] using hsgn q'
    · exact hne' (h1.trans h2.symm)
  refine ⟨ε₀, hsgn _, fun z r u hu t ht => ?_⟩
  rw [show u = loop (z, r) from Subtype.ext hu, hturn (z, r) t ht, hconst]

omit [T2Space E] in
/-- A surface whose sides can be told apart is a straight surface with one circle. -/
theorem IsCollarBand.hasInjectiveSurface_of_not_preconnected (h : X.IsCollarBand D)
    (hE : ¬ PreconnectedSpace E) : HasInjectiveSurface X.isTube m χ := by
  have := X.isTube.compactSpace_knotExterior
  have hS := X.isProperlyEmbedded
  have : CompactSpace X.carrier := isCompact_iff_compactSpace.1 hS.isClosed.isCompact
  have : PreconnectedSpace X.carrier :=
    Subtype.preconnectedSpace X.isPathConnected.isConnected.isPreconnected
  obtain ⟨sec, hsec, hflip⟩ := D.exists_section hE
  obtain ⟨ε, hε, hturn⟩ := h.exists_sign_section hsec
  let T : StraightSurface X.isTube m :=
    { carrier := X.carrier
      numCircles := 1
      numCircles_pos := one_pos
      numCircles_le := one_le_two
      value := 1
      collar := X.thinCollar
      isOpenEmbedding_collar := X.isOpenEmbedding_thinCollar
      collar_zero := X.thinCollar_zero
      collar_mem_iff := fun x r => by rw [pow_one]; exact X.thinCollar_mem_iff x r
      width := D.signedBand sec
      isOpenEmbedding_width := D.isOpenEmbedding_signedBand hsec hflip
      width_zero := fun u => D.signedBand_zero hsec u rfl
      side := fun _ => ε
      side_eq := fun z _ => eq_or_eq_neg_of_abs_eq hε
      side_ne := fun z z' hz hz' hzz => absurd (by simpa using hz.trans hz'.symm) hzz
      drift := 0
      width_collar := fun x r t hx => by
        rw [pow_one] at hx
        have hx2 : x.2 = x.1 ^ m := by
          have : x.1 ^ (-m) * x.2 = 1 := hx
          rw [zpow_neg] at this
          exact (inv_mul_eq_one.1 this).symm
        have hxe : x = (x.1, x.1 ^ m) := Prod.ext rfl hx2
        set u : X.carrier := ⟨X.thinCollar (x, r), (X.thinCollar_mem_iff x r).2 hx⟩
        have hu : (u : knotExterior X.tube) = X.thinCollar ((x.1, x.1 ^ m), r) :=
          congrArg (fun y => X.thinCollar (y, r)) hxe
        have hfwd := hturn x.1 r u hu
        have hback : ∀ s ∈ Ico (0 : ℝ) 1, D.map (D.flip (sec u), s) =
            X.thinCollar (turn (x.1, x.1 ^ m) (π * (-ε * s)), r) := by
          obtain ⟨a, ha, hma⟩ := h.exists_sign (D.flip (sec u)) (x.1, x.1 ^ m) r
            (by rw [D.proj_flip, hsec]; exact hu)
          rcases abs_eq_abs.1 (ha.trans hε.symm) with h' | h'
          · refine absurd (D.map_injOn (t := 1 / 2) (t' := 1 / 2) ⟨by norm_num, by norm_num⟩
              ⟨by norm_num, by norm_num⟩ ?_).1 (D.flip_ne (sec u))
            rw [hma _ ⟨by norm_num, by norm_num⟩, h', hfwd _ ⟨by norm_num, by norm_num⟩]
          · exact h' ▸ hma
        show (if 0 ≤ (t : ℝ) then _ else _) = _
        split_ifs with ht
        · rw [hfwd _ ⟨ht, t.2.2⟩]
          refine congrArg (fun y => X.thinCollar (y, r)) (Prod.ext ?_ ?_)
          · simp [turn]
          · simp only [turn, hx2]
            push_cast
            ring_nf
        · rw [hback _ ⟨by linarith [not_le.1 ht], by linarith [t.2.1]⟩]
          refine congrArg (fun y => X.thinCollar (y, r)) (Prod.ext ?_ ?_)
          · simp [turn]
          · simp only [turn, hx2]
            push_cast
            ring_nf
      isClosed_carrier := hS.isClosed
      isConnected_carrier := X.isPathConnected.isConnected
      isSurface := hS.isSurface
      euler := χ
      hasEulerChar := X.hasEulerChar }
  exact ⟨m, T, X.isPi1Injective, fun x y α β hβ hαβ => X.isBoundaryInjective x y α β hβ hαβ,
    rfl, by simp [T]⟩

variable (X) in
/-- A surface that is straight in a collar gives an injective straight surface of the same slope,
with the Euler characteristic as ratio. -/
theorem hasInjectiveSurface : HasInjectiveSurface X.isTube m χ := by
  obtain ⟨E, _, _, _, D, hD⟩ := X.exists_isCollarBand
  by_cases hE : PreconnectedSpace E
  · exact hD.hasInjectiveSurface_of_preconnected
  · exact hD.hasInjectiveSurface_of_not_preconnected hE

end StateSurface.StraightExterior

end Canon
