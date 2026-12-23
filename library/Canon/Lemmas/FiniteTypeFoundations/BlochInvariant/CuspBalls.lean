/-
The horoballs at the parabolic fixed points of an oriented hyperbolic manifold of finite volume.
-/
import Canon.Lemmas.FiniteTypeFoundations.BlochInvariant.Centres
import Canon.Lemmas.ExtendedBloch.CuspClass
import Mathlib.Algebra.Group.Action.Sum

/-!
# The horoballs at the parabolic fixed points

The translates of the horoballs of height two of cusp coordinates, indexed by the parabolic fixed
points, form a ball system whose completed space is the enlarged half-space. Their images are the
ends of the manifold, whose complement is compact and connected.

## Main definitions and results

* `Hyperbolic.CompleteStructure.IsCuspCoordinates.ballSystem`
* `Hyperbolic.CompleteStructure.IsCuspCoordinates.hatHomeomorph`
* `Hyperbolic.CompleteStructure.IsCuspCoordinates.isCompact_compl_ends`
* `Hyperbolic.CompleteStructure.IsCuspCoordinates.isPreconnected_compl_ends`
-/

noncomputable section

open Set Matrix Topology CuspChains
open scoped MatrixGroups OnePoint

namespace Hyperbolic.CompleteStructure

open UpperHalfSpace

variable {X : Type*} [TopologicalSpace X] {S : CompleteStructure X}

/-- The parabolic fixed points of the group. -/
abbrev Cusp (S : CompleteStructure X) : Type := {p : OnePoint ℂ // IsParabolicFixedPoint S.Γ p}

instance : ContinuousConstSMul S.Γ UpperHalfSpace := ⟨fun γ => γ.1.continuous⟩

/-- The lift of the group to matrices up to sign. -/
abbrev lift (hΓ : S.IsOriented) : ProjectiveLift S.Γ :=
  ProjectiveLift.ofHom S.Γ.subtype fun γ => hΓ γ.2

/-- The matrix of an element has its isometry. -/
theorem moebius_lift (hΓ : S.IsOriented) (γ : S.Γ) :
    moebius ((lift hΓ).toFun γ) = (γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) :=
  ProjectiveLift.moebius_ofHom _ _ γ

/-- The matrix of an element is in the group. -/
theorem moebius_lift_mem (hΓ : S.IsOriented) (γ : S.Γ) : moebius ((lift hΓ).toFun γ) ∈ S.Γ := by
  rw [moebius_lift]
  exact γ.2

/-- The matrix of an element acts as the element. -/
theorem moebius_lift_apply (hΓ : S.IsOriented) (γ : S.Γ) (x : UpperHalfSpace) :
    moebius ((lift hΓ).toFun γ) x = γ • x :=
  DFunLike.congr_fun (moebius_lift hΓ γ) x

/-- The action on the parabolic fixed points. -/
@[reducible]
def cuspAction (hΓ : S.IsOriented) : MulAction S.Γ S.Cusp where
  smul γ p := ⟨moebiusAtInfinity ((lift hΓ).toFun γ) p.1,
    CuspidalHalfSpace.isParabolicFixedPoint_moebiusAtInfinity (moebius_lift_mem hΓ γ) p.2⟩
  one_smul p := Subtype.ext ((SiteCells.moebiusAtInfinity_eq_of_moebius_eq (A' := 1)
    (by rw [moebius_lift, map_one]; rfl) p.1).trans
      (moebiusAtInfinity_one _))
  mul_smul γ δ p := Subtype.ext ((SiteCells.moebiusAtInfinity_eq_of_moebius_eq
    (A' := (lift hΓ).toFun γ * (lift hΓ).toFun δ)
    (by rw [map_mul, moebius_lift, moebius_lift, moebius_lift]; rfl) p.1).trans
      (moebiusAtInfinity_mul _ _ _))

namespace IsCuspCoordinates

variable {k : ℕ} {m l : Fin k → S.Γ} {g : Fin k → SL(2, ℂ)} {a b : Fin k → ℂ}

/-- A matrix and a cusp giving a parabolic fixed point. -/
theorem exists_coord (hΓ : S.IsOriented) (h : S.IsCuspCoordinates m l g a b) (p : S.Cusp) :
    ∃ x : SL(2, ℂ) × Fin k, moebius x.1 ∈ S.Γ ∧ moebiusAtInfinity (x.1 * g x.2) ∞ = p.1 :=
  let ⟨A, i, hA, he⟩ := h.exists_centre_eq hΓ p.2
  ⟨(A, i), hA, he⟩

/-- The coordinate at a parabolic fixed point. -/
def coord (hΓ : S.IsOriented) (h : S.IsCuspCoordinates m l g a b) (p : S.Cusp) : SL(2, ℂ) :=
  (h.exists_coord hΓ p).choose.1 * g (h.exists_coord hΓ p).choose.2

/-- The centre of the coordinate is the point. -/
theorem coord_infty (hΓ : S.IsOriented) (h : S.IsCuspCoordinates m l g a b) (p : S.Cusp) :
    moebiusAtInfinity (h.coord hΓ p) ∞ = p.1 :=
  (h.exists_coord hΓ p).choose_spec.2

/-- The points above a height in a coordinate at a parabolic fixed point. -/
def above (hΓ : S.IsOriented) (h : S.IsCuspCoordinates m l g a b) (T : ℝ) (p : S.Cusp) :
    Set UpperHalfSpace :=
  (fun q : UpperHalfSpace => h.coord hΓ p • q) '' {q | T < q.t}

/-- **All coordinates at a point have the same heights.** -/
theorem above_eq (hΓ : S.IsOriented) (h : S.IsCuspCoordinates m l g a b) (T : ℝ) {p : S.Cusp}
    {A : SL(2, ℂ)} {i : Fin k} (hA : moebius A ∈ S.Γ)
    (hp : moebiusAtInfinity (A * g i) ∞ = p.1) :
    h.above hΓ T p = (fun q : UpperHalfSpace => (A * g i) • q) '' {q | T < q.t} := by
  obtain ⟨hB, hBp⟩ := (h.exists_coord hΓ p).choose_spec
  set B := (h.exists_coord hΓ p).choose.1
  set j := (h.exists_coord hΓ p).choose.2
  have he : moebiusAtInfinity ((B⁻¹ * A) * g i) ∞ = moebiusAtInfinity (g j) ∞ := by
    rw [mul_assoc, moebiusAtInfinity_mul, hp, ← hBp, moebiusAtInfinity_mul,
      moebiusAtInfinity_inv_apply]
  obtain ⟨hij, hmem⟩ := h.eq_of_centre_eq (by
    rw [map_mul, map_inv]; exact S.Γ.mul_mem (S.Γ.inv_mem hB) hA) he
  obtain ⟨w, hw⟩ := exists_shift_of_mem_closure (h.shift_meridian i) (h.shift_longitude i) hmem
  have e1 : (fun q : UpperHalfSpace => (A * g i) • q) =
      (fun q : UpperHalfSpace => (B * g i) • q) ∘ translation w := funext fun q => by
    show (A * g i) • q = (B * g i) • translation w q
    rw [mul_smul, mul_smul]
    have := hw q
    rw [show moebius (B⁻¹ * A) (g i • q) = (B⁻¹ * A) • g i • q from rfl, mul_smul,
      inv_smul_eq_iff] at this
    exact this
  rw [e1, image_comp, show translation w '' {q : UpperHalfSpace | T < q.t} =
    {q : UpperHalfSpace | T < q.t} from
      image_setOf_t_mem_of_forall_t_eq (translation w) (translation_apply_t w) (Ioi T)]
  rw [above, coord, show (h.exists_coord hΓ p).choose.1 = B from rfl,
    show (h.exists_coord hΓ p).choose.2 = j from rfl, ← hij]

/-- Above a height at least one different points are different. -/
theorem eq_of_mem_above (hΓ : S.IsOriented) (h : S.IsCuspCoordinates m l g a b) {T T' : ℝ}
    (hT : 1 ≤ T) (hT' : 1 ≤ T') {p q : S.Cusp} {x : UpperHalfSpace} (hp : x ∈ h.above hΓ T p)
    (hq : x ∈ h.above hΓ T' q) : p = q := by
  obtain ⟨hA, hAp⟩ := (h.exists_coord hΓ p).choose_spec
  obtain ⟨hB, hBq⟩ := (h.exists_coord hΓ q).choose_spec
  set A := (h.exists_coord hΓ p).choose.1
  set i := (h.exists_coord hΓ p).choose.2
  set B := (h.exists_coord hΓ q).choose.1
  set j := (h.exists_coord hΓ q).choose.2
  obtain ⟨u, hu, rfl⟩ := hp
  obtain ⟨v, hv, e⟩ := hq
  have e' : moebius (B⁻¹ * A) (g i • u) = g j • v := by
    show (B⁻¹ * A) • g i • u = g j • v
    rw [mul_smul, inv_smul_eq_iff]
    exact ((mul_smul A (g i) u).symm.trans (e.symm.trans (mul_smul B (g j) v)))
  obtain ⟨hij, hmem⟩ := h.eq_of_apply_eq (by
    rw [map_mul, map_inv]; exact S.Γ.mul_mem (S.Γ.inv_mem hB) hA)
    (hT.trans_lt hu) (hT'.trans_lt hv) e'
  obtain ⟨w, hw⟩ := exists_shift_of_mem_closure (h.shift_meridian i) (h.shift_longitude i) hmem
  have hfix : moebiusAtInfinity (B⁻¹ * A) (moebiusAtInfinity (g i) ∞) =
      moebiusAtInfinity (g i) ∞ := by
    rw [SiteCells.moebiusAtInfinity_eq_of_moebius_eq
      (A' := g i * translationMatrix w * (g i)⁻¹) (by
        rw [eq_conj_translation hw, map_mul moebius (g i * translationMatrix w),
          map_mul moebius (g i), map_inv, moebius_translationMatrix]),
      moebiusAtInfinity_mul, moebiusAtInfinity_inv_apply, moebiusAtInfinity_mul,
      show moebiusAtInfinity (translationMatrix w) ∞ = ∞ from
        OnePoint.smul_infty_eq_self_iff.2 (by simp [translationMatrix, SpecialLinearGroup.toGL])]
  refine Subtype.ext ?_
  rw [← hAp, ← hBq, ← hij, moebiusAtInfinity_mul, moebiusAtInfinity_mul]
  conv_rhs => rw [← hfix, ← moebiusAtInfinity_mul, mul_inv_cancel_left]

/-- A translate of the points above a height. -/
theorem smul_mem_above (hΓ : S.IsOriented) (h : S.IsCuspCoordinates m l g a b) (T : ℝ) (γ : S.Γ)
    (p : S.Cusp) (x : UpperHalfSpace) :
    γ • x ∈ h.above hΓ T (letI := cuspAction hΓ; γ • p) ↔ x ∈ h.above hΓ T p := by
  let _ := cuspAction hΓ
  obtain ⟨hA, hAp⟩ := (h.exists_coord hΓ p).choose_spec
  set A := (h.exists_coord hΓ p).choose.1
  set i := (h.exists_coord hΓ p).choose.2
  have hC : moebius ((lift hΓ).toFun γ * A) ∈ S.Γ := by
    rw [map_mul]; exact S.Γ.mul_mem (moebius_lift_mem hΓ γ) hA
  rw [h.above_eq hΓ T (p := γ • p) hC (by
    rw [mul_assoc, moebiusAtInfinity_mul, hAp]; rfl), h.above_eq hΓ T hA hAp,
        ← moebius_lift_apply hΓ]
  constructor
  · rintro ⟨q, hq, e⟩
    exact ⟨q, hq, smul_left_cancel ((lift hΓ).toFun γ)
      ((mul_smul _ _ _).symm.trans ((congrArg (· • q) (mul_assoc _ _ _).symm).trans e))⟩
  · rintro ⟨q, hq, rfl⟩
    exact ⟨q, hq, (congrArg (· • q) (mul_assoc _ _ _)).trans (mul_smul _ _ _)⟩

/-- The points above a height are open. -/
theorem isOpen_above (hΓ : S.IsOriented) (h : S.IsCuspCoordinates m l g a b) (T : ℝ) (p : S.Cusp) :
    IsOpen (h.above hΓ T p) :=
  (moebius (h.coord hΓ p)).toHomeomorph.isOpenMap _
    (isOpen_lt continuous_const (continuous_snd.comp continuous_subtype_val))

/-- The deep neighbourhoods of a point: the sets containing a horoball at it. -/
def deepNhd (p : OnePoint ℂ) : Filter UpperHalfSpace where
  sets := {U | ∃ A : SL(2, ℂ), moebiusAtInfinity A ∞ = p ∧ horoball A ⊆ U}
  univ_sets := (exists_moebiusAtInfinity_infty_eq p).imp fun _ hA => ⟨hA, subset_univ _⟩
  sets_of_superset := fun ⟨A, hA, hAU⟩ hUV => ⟨A, hA, hAU.trans hUV⟩
  inter_sets := fun ⟨A, hA, hAU⟩ ⟨B, hB, hBV⟩ => by
    obtain ⟨C, hC, hCAB⟩ := exists_horoball_subset_inter (hA.trans hB.symm)
    exact ⟨C, hC.trans hB, fun x hx => ⟨hAU (hCAB hx).1, hBV (hCAB hx).2⟩⟩

/-- **The horoballs at the parabolic fixed points as a ball system.** -/
def ballSystem (hΓ : S.IsOriented) (h : S.IsCuspCoordinates m l g a b) :
    letI := cuspAction hΓ
    BallSystem S.Γ UpperHalfSpace S.Cusp :=
  letI := cuspAction hΓ
  { ball := h.above hΓ 2
    isOpen_ball := h.isOpen_above hΓ 2
    eq_of_mem := h.eq_of_mem_above hΓ one_le_two one_le_two
    smul_mem_ball := h.smul_mem_above hΓ 2
    nhd := fun p => deepNhd p.1
    ball_mem_nhd := fun p => ⟨h.coord hΓ p * dilationMatrix 2 two_pos,
      (moebiusAtInfinity_mul_dilationMatrix _ _ _).trans (h.coord_infty hΓ p),
      (horoball_mul_dilationMatrix _ _ _).subset⟩
    preimage_mem_nhd := fun γ p U ⟨A, hA, hAU⟩ => ⟨((lift hΓ).toFun γ)⁻¹ * A, by
      rw [moebiusAtInfinity_mul, hA]; exact moebiusAtInfinity_inv_apply _ _, by
      rw [← moebius_image_horoball]
      rintro _ ⟨x, hx, rfl⟩
      refine hAU ?_
      show γ • moebius ((lift hΓ).toFun γ)⁻¹ x ∈ horoball A
      rw [← moebius_lift_apply hΓ, map_inv]
      exact ((moebius ((lift hΓ).toFun γ)).apply_symm_apply x).symm ▸ hx⟩ }

/-- **The completed space is the enlarged half-space.** -/
def hatHomeomorph (hΓ : S.IsOriented) (h : S.IsCuspCoordinates m l g a b) :
    letI := cuspAction hΓ
    (h.ballSystem hΓ).Hat ≃ₜ CuspidalHalfSpace S.Γ :=
  letI := cuspAction hΓ
  { toEquiv := Equiv.refl (UpperHalfSpace ⊕ S.Cusp)
    continuous_toFun := continuous_def.2 fun _ hU => ⟨(CuspidalHalfSpace.isOpen_iff.1 hU).1,
      (CuspidalHalfSpace.isOpen_iff.1 hU).2⟩
    continuous_invFun := continuous_def.2 fun _ hU =>
      CuspidalHalfSpace.isOpen_iff.2 ⟨hU.1, hU.2⟩ }

/-- The projection of the completed space onto the compactification. -/
def hatProj (hΓ : S.IsOriented) (h : S.IsCuspCoordinates m l g a b) :
    letI := cuspAction hΓ
    C((h.ballSystem hΓ).Hat, CuspCompactification S.Γ) :=
  letI := cuspAction hΓ
  ⟨fun x => CuspCompactification.mk (h.hatHomeomorph hΓ x),
    CuspCompactification.continuous_mk.comp (h.hatHomeomorph hΓ).continuous⟩

/-- The projection is invariant. -/
theorem hatProj_smul (hΓ : S.IsOriented) (h : S.IsCuspCoordinates m l g a b) (γ : S.Γ)
    (x : UpperHalfSpace ⊕ S.Cusp) :
    letI := cuspAction hΓ
    h.hatProj hΓ (γ • (x : (h.ballSystem hΓ).Hat)) = h.hatProj hΓ x := by
  let _ := cuspAction hΓ
  rcases x with x | p
  · show CuspCompactification.mk (CuspidalHalfSpace.ofPoint (γ • x)) = _
    rw [← moebius_lift_apply hΓ, ← CuspidalHalfSpace.translate_ofPoint _ (moebius_lift_mem hΓ γ),
      CuspidalHalfSpace.mk_translate]
    rfl
  · exact CuspidalHalfSpace.mk_translate _ (moebius_lift_mem hΓ γ) (Sum.inr p)

/-- The projection onto the manifold as a continuous map. -/
def projMap (S : CompleteStructure X) : C(UpperHalfSpace, X) := ⟨S.proj, S.proj_continuous⟩

/-- The images of the horoballs are the deep cusps of height two. -/
theorem ends_eq (hΓ : S.IsOriented) (h : S.IsCuspCoordinates m l g a b) :
    letI := cuspAction hΓ
    (h.ballSystem hΓ).ends (projMap S) = ⋃ i, S.deepCusp (g i) 2 := by
  let _ := cuspAction hΓ
  show S.proj '' (⋃ p, h.above hΓ 2 p) = _
  refine Subset.antisymm ?_ (iUnion_subset fun i => ?_)
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨p, hp⟩ := mem_iUnion.1 hx
    obtain ⟨hA, -⟩ := (h.exists_coord hΓ p).choose_spec
    obtain ⟨q, hq, rfl⟩ := hp
    refine mem_iUnion.2 ⟨(h.exists_coord hΓ p).choose.2, _, ⟨q, hq, rfl⟩, ?_⟩
    show S.proj (g _ • q) = S.proj (((h.exists_coord hΓ p).choose.1 * g _) • q)
    rw [mul_smul]
    exact (S.proj_apply_of_mem hA _).symm
  · rintro _ ⟨x, hx, rfl⟩
    refine ⟨x, mem_iUnion.2 ⟨⟨_, h.isParabolicFixedPoint_centre hΓ
      (A := 1) (by rw [map_one]; exact S.Γ.one_mem) i⟩, ?_⟩, rfl⟩
    rw [h.above_eq hΓ 2 (A := 1) (i := i) (by rw [map_one]; exact S.Γ.one_mem) rfl, one_mul]
    exact hx

/-- **Outside the ends the manifold is compact.** -/
theorem isCompact_compl_ends (hΓ : S.IsOriented) (h : S.IsCuspCoordinates m l g a b) :
    letI := cuspAction hΓ
    IsCompact ((h.ballSystem hΓ).ends (projMap S))ᶜ := by
  rw [h.ends_eq hΓ]
  exact h.isCompact_compl_iUnion_deepCusp 2

open Classical in
/-- Push the points above height two onto the horospheres of height two. -/
def retract (hΓ : S.IsOriented) (h : S.IsCuspCoordinates m l g a b) (x : UpperHalfSpace) :
    UpperHalfSpace :=
  if hx : ∃ p, x ∈ h.above hΓ 2 p then
    h.coord hΓ hx.choose • UpperHalfSpace.mk ((h.coord hΓ hx.choose)⁻¹ • x).z 2 two_pos
  else x

/-- The retraction fixes the points outside. -/
theorem retract_of_forall (hΓ : S.IsOriented) (h : S.IsCuspCoordinates m l g a b)
    {x : UpperHalfSpace} (hx : ∀ p, x ∉ h.above hΓ 2 p) : h.retract hΓ x = x :=
  dif_neg fun ⟨p, hp⟩ => hx p hp

/-- The retraction near a cusp. -/
theorem retract_of_mem (hΓ : S.IsOriented) (h : S.IsCuspCoordinates m l g a b)
    {x : UpperHalfSpace} {p : S.Cusp} (hx : x ∈ h.above hΓ 1 p) :
    h.retract hΓ x = h.coord hΓ p • UpperHalfSpace.mk ((h.coord hΓ p)⁻¹ • x).z
      (min ((h.coord hΓ p)⁻¹ • x).t 2) (lt_min (UpperHalfSpace.t_pos _) two_pos) := by
  by_cases h2 : x ∈ h.above hΓ 2 p
  · have hex : ∃ q, x ∈ h.above hΓ 2 q := ⟨p, h2⟩
    have he : hex.choose = p := h.eq_of_mem_above hΓ one_le_two le_rfl hex.choose_spec hx
    rw [retract, dif_pos hex, he]
    obtain ⟨q, hq, rfl⟩ := h2
    refine congrArg (h.coord hΓ p • ·) (UpperHalfSpace.ext rfl ?_)
    simp only [inv_smul_smul, UpperHalfSpace.mk_t]
    exact (min_eq_right (le_of_lt hq)).symm
  · rw [h.retract_of_forall hΓ fun q hq =>
      h2 (h.eq_of_mem_above hΓ one_le_two le_rfl hq hx ▸ hq)]
    obtain ⟨q, -, rfl⟩ := hx
    have hq2 : q.t ≤ 2 := not_lt.1 fun hlt => h2 ⟨q, hlt, rfl⟩
    refine congrArg (h.coord hΓ p • ·) (UpperHalfSpace.ext ?_ ?_)
    · simp
    · simp [min_eq_left hq2]

/-- The retraction is continuous. -/
theorem continuous_retract (hΓ : S.IsOriented) (h : S.IsCuspCoordinates m l g a b) :
    Continuous (h.retract hΓ) := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : ∃ p, x ∈ h.above hΓ 1 p
  · obtain ⟨p, hp⟩ := hx
    have hc : Continuous fun y : UpperHalfSpace => h.coord hΓ p • UpperHalfSpace.mk
        ((h.coord hΓ p)⁻¹ • y).z (min ((h.coord hΓ p)⁻¹ • y).t 2)
        (lt_min (UpperHalfSpace.t_pos _) two_pos) := by
      have hz : Continuous fun y : UpperHalfSpace => ((h.coord hΓ p)⁻¹ • y : UpperHalfSpace) :=
        continuous_const_smul _
      refine (continuous_const_smul (h.coord hΓ p)).comp (Continuous.subtype_mk
        (Continuous.prodMk ((continuous_fst.comp continuous_subtype_val).comp hz)
          (((continuous_snd.comp continuous_subtype_val).comp hz).min continuous_const)) _)
    refine hc.continuousAt.congr ?_
    filter_upwards [(h.isOpen_above hΓ 1 p).mem_nhds hp] with y hy using
      (h.retract_of_mem hΓ hy).symm
  · refine continuousAt_id.congr ?_
    filter_upwards [Metric.ball_mem_nhds x (Real.log_pos one_lt_two)] with y hy
    refine (h.retract_of_forall hΓ fun p hp => hx ⟨p, ?_⟩).symm
    obtain ⟨q, hq, rfl⟩ := hp
    refine ⟨(h.coord hΓ p)⁻¹ • x, ?_, smul_inv_smul _ x⟩
    show 1 < ((h.coord hΓ p)⁻¹ • x).t
    rw [← Real.log_pos_iff (UpperHalfSpace.t_pos _).le]
    have h1 := UpperHalfSpace.abs_log_t_sub_log_t_le q ((h.coord hΓ p)⁻¹ • x)
    rw [← dist_smul (h.coord hΓ p), smul_inv_smul] at h1
    have h2 : Real.log 2 < Real.log q.t := Real.log_lt_log two_pos hq
    linarith [le_abs_self (Real.log q.t - Real.log ((h.coord hΓ p)⁻¹ • x).t),
      (Metric.mem_ball.1 hy)]

/-- **Outside the ends the manifold is connected.** -/
theorem isPreconnected_compl_ends (hΓ : S.IsOriented) (h : S.IsCuspCoordinates m l g a b) :
    letI := cuspAction hΓ
    IsPreconnected ((h.ballSystem hΓ).ends (projMap S))ᶜ := by
  let _ := cuspAction hΓ
  have e : ((h.ballSystem hΓ).ends (projMap S))ᶜ = S.proj '' range (h.retract hΓ) := by
    ext c
    obtain ⟨x, rfl⟩ := S.proj_surj c
    constructor
    · intro hx
      exact ⟨x, ⟨x, h.retract_of_forall hΓ fun p hp => hx ⟨x, mem_iUnion.2 ⟨p, hp⟩, rfl⟩⟩, rfl⟩
    · rintro ⟨y, ⟨z, rfl⟩, hyx⟩ ⟨w, hw, hwx⟩
      obtain ⟨γ, hγ, e'⟩ := S.proj_eq_iff_exists_apply_eq.1 (hwx.trans hyx.symm)
      obtain ⟨p, hp⟩ := mem_iUnion.1 hw
      have hp' : h.retract hΓ z ∈ h.above hΓ 2 ((⟨γ, hγ⟩ : S.Γ)⁻¹ • p) := by
        rw [← h.smul_mem_above hΓ 2 (⟨γ, hγ⟩ : S.Γ), smul_inv_smul]
        have e'' : (⟨γ, hγ⟩ : S.Γ) • h.retract hΓ z = w := e'
        rw [e'']
        exact hp
      by_cases hz : ∃ q, z ∈ h.above hΓ 2 q
      · obtain ⟨q, hq⟩ := hz
        have hq1 : z ∈ h.above hΓ 1 q := by
          obtain ⟨u, hu, rfl⟩ := hq
          exact ⟨u, one_lt_two.trans (show 2 < u.t from hu), rfl⟩
        rw [h.retract_of_mem hΓ hq1] at hp'
        have hmem : h.coord hΓ q • UpperHalfSpace.mk ((h.coord hΓ q)⁻¹ • z).z
            (min ((h.coord hΓ q)⁻¹ • z).t 2) (lt_min (UpperHalfSpace.t_pos _) two_pos) ∈
              h.above hΓ 1 q := by
          obtain ⟨u, hu, rfl⟩ := hq
          refine ⟨_, ?_, rfl⟩
          simp only [mem_ofPred_eq, UpperHalfSpace.mk_t, inv_smul_smul]
          exact lt_min (one_lt_two.trans hu) one_lt_two
        rw [h.eq_of_mem_above hΓ one_le_two le_rfl hp' hmem] at hp'
        obtain ⟨u, hu, e''⟩ := hp'
        have := congrArg UpperHalfSpace.t (smul_left_cancel _ e'')
        simp only [UpperHalfSpace.mk_t] at this
        exact not_lt.2 (this.le.trans (min_le_right _ _)) hu
      · rw [h.retract_of_forall hΓ fun q hq => hz ⟨q, hq⟩] at hp'
        exact hz ⟨_, hp'⟩
  rw [e]
  have : PreconnectedSpace UpperHalfSpace := inferInstance
  exact (isPreconnected_range (h.continuous_retract hΓ)).image _ S.proj_continuous.continuousOn

end IsCuspCoordinates

end Hyperbolic.CompleteStructure
