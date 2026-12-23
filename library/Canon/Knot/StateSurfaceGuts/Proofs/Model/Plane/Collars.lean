/-
The collars of the strips in a face of the plane.
-/
import Canon.Knot.StateSurfaceGuts.Proofs.Model.Plane.Basic
import Canon.Lemmas.Topology.InvarianceOfDomainPlane

/-!
# The collars of the strips

The strip coordinates are coordinates a little beyond the diamond, and there the state curves are
the two lines `|p| = 1`.  So the collar on each side of a strip lies in one face, a face with such
a collar in its closure contains it, and such a face stays off the part across the state curves.

## Main results

* `SkeinStructure.StateSurface.BoxSystem.isOpen_image_stripPlane`
* `SkeinStructure.StateSurface.BoxSystem.IsFace.enters_of_mem_closure`
* `SkeinStructure.StateSurface.BoxSystem.IsFace.collar_of_mem_closure`
-/

open Real Set Metric Filter Topology

noncomputable section

namespace SkeinStructure.StateSurface.BoxSystem

open Diagram Diagram.PlaneDiagram SkeinStructure.Guts.BoxLeaf

variable {n : ℕ} {D : PlaneDiagram n} (X : BoxSystem D)

/-- The range of the strip coordinates. -/
def stripDomain : Set (ℝ × ℝ) :=
  Ioo (-(6 / 5)) (6 / 5) ×ˢ Ioo (-(7 / 2)) (7 / 2)

/-- The strip coordinates stay in the wide square. -/
theorem abs_stripPos_le_two {p t : ℝ} (hp : |p| ≤ 6 / 5) :
    |stripPos bandProfile p t| ≤ 2 := by
  have h0 := isHeight_bandProfile.nonneg p
  have h1 := isHeight_bandProfile.le_quarter p
  have hL0 := halfLength_pos (isHeight_bandProfile.ne_zero p)
  have hL : halfLength (bandProfile p) p ≤ 3 / 2 := by
    rw [halfLength, sqrt_le_left (by norm_num)]
    nlinarith [sq_abs p, abs_nonneg p]
  have hb : |halfLength (bandProfile p) p * sin (tilt p t)| ≤ 3 / 2 := by
    rw [abs_mul, abs_of_pos hL0]
    exact (mul_le_of_le_one_right hL0.le (abs_sin_le_one _)).trans hL
  obtain ⟨b1, b2⟩ := abs_le.1 hb
  obtain ⟨p1, p2⟩ := abs_le.1 hp
  rw [abs_le]
  simp only [stripPos, outer]
  constructor <;> linarith

/-- Beyond the diamond the strip coordinates stay inside the diagonals. -/
theorem abs_stripPos_lt_abs {p t : ℝ} (hp : |p| ≤ 6 / 5) (hp1 : 1 ≤ |p|) (ht : |t| ≤ 7 / 2) :
    |stripPos bandProfile p t| < |p| := by
  have h0 : bandProfile p = 0 := by simp [bandProfile, profile_eq_zero hp1]
  obtain ⟨h1, h2⟩ := tilt_mem_of_le hp ht
  obtain ⟨t1, t2⟩ := abs_le.1 ht
  simp only [stripPos, h0, halfLength, outer, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, add_zero, sqrt_sq_eq_abs]
  have hs := abs_le.1 (abs_sin_le_one (tilt p t))
  rcases le_or_gt 0 p with h | h
  · rw [abs_of_nonneg h] at hp1 ⊢
    have : 0 < sin (tilt p t) := sin_pos_of_pos_of_lt_pi
      (by simp only [tilt, speed]; nlinarith [pi_gt_three]) (by linarith [pi_pos])
    rw [abs_lt]
    constructor <;> nlinarith
  · rw [abs_of_neg h] at hp1 ⊢
    have : sin (tilt p t) < 0 := sin_neg_of_neg_of_neg_pi_lt
      (by simp only [tilt, speed]; nlinarith [pi_gt_three]) (by linarith [pi_pos])
    rw [abs_lt]
    constructor <;> nlinarith

/-- The strip coordinates lie in the box. -/
theorem stripPlane_mem_box (x : D.crossings) {p t : ℝ} (hp : |p| ≤ 6 / 5) :
    X.stripPlane x (p, t) ∈ X.box x '' wide := by
  obtain ⟨h1, h2⟩ := abs_le.1 (abs_stripPos_le_two (t := t) hp)
  obtain ⟨p1, p2⟩ := abs_le.1 hp
  exact ⟨_, ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩, rfl⟩

/-- The strip coordinates are injective beyond the diamond. -/
theorem injOn_stripPlane_domain (x : D.crossings) :
    InjOn (X.stripPlane x) (Icc (-(6 / 5)) (6 / 5) ×ˢ Icc (-(7 / 2)) (7 / 2)) := by
  rintro ⟨p, t⟩ ⟨hp, ht⟩ ⟨p', t'⟩ ⟨hp', ht'⟩ e
  have h6 : ∀ {p : ℝ}, p ∈ Icc (-(6 / 5) : ℝ) (6 / 5) → |p| ≤ 2 ∧ |p| ≤ 6 / 5 := fun hp =>
    ⟨(abs_le.2 hp).trans (by norm_num), abs_le.2 hp⟩
  obtain ⟨e1, e2⟩ := Prod.ext_iff.1 (X.injOn_boxPlane x
    (show (p, stripPos bandProfile p t) ∈ {P : ℝ × ℝ | |P.1| ≤ 2 ∧ |P.2| ≤ 2} from
      ⟨(h6 hp).1, abs_stripPos_le_two (h6 hp).2⟩)
    (show (p', stripPos bandProfile p' t') ∈ {P : ℝ × ℝ | |P.1| ≤ 2 ∧ |P.2| ≤ 2} from
      ⟨(h6 hp').1, abs_stripPos_le_two (h6 hp').2⟩) e)
  simp only at e1 e2
  subst e1
  exact Prod.ext rfl (stripPos_inj isHeight_bandProfile (h6 hp).2 (abs_le.2 ht) (abs_le.2 ht') e2)

/-- The strip coordinates are open. -/
theorem isOpen_image_stripPlane (x : D.crossings) {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hUs : U ⊆ stripDomain) : IsOpen (X.stripPlane x '' U) :=
  isOpen_image_of_continuousOn_of_injOn_of_finrank_eq_two (by simp) (by simp) hU
    (X.continuous_stripPlane x).continuousOn ((X.injOn_stripPlane_domain x).mono
      (hUs.trans (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)))

/-- In the strip coordinates the state curves are the lines `|p| = 1`. -/
theorem stripPlane_mem_stateCurves_iff_of_mem (x : D.crossings) {p t : ℝ} (hp : |p| ≤ 6 / 5)
    (ht : |t| ≤ 7 / 2) : X.stripPlane x (p, t) ∈ X.stateCurves ↔ |p| = 1 := by
  rcases le_or_gt |p| 1 with h1 | h1
  · exact X.stripPlane_mem_stateCurves_iff x (abs_le.1 h1) ht
  refine iff_of_false (fun h => ?_) h1.ne'
  have hq := abs_stripPos_lt_abs hp h1.le ht
  set q := stripPos bandProfile p t
  obtain ⟨q1, q2⟩ := abs_lt.1 hq
  obtain ⟨p1, p2⟩ := abs_le.1 hp
  have hq2 := abs_le.1 (hq.le.trans hp)
  have hw : ((p + q) / 2, (q - p) / 2) ∈ Ioo (-2 : ℝ) 2 ×ˢ Ioo (-2 : ℝ) 2 :=
    ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  have key : ∀ σ, (σ = 1 ∨ σ = -1) → ∀ τ ∈ Ioo (-1 : ℝ) 2,
      X.box x (cornerPath σ τ) ≠ X.stripPlane x (p, t) := by
    intro σ hσ τ hτ e
    have e' := X.injOn_box x (cornerPath_mem_wide hσ (Ioo_subset_Icc_self hτ))
      (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self hw) e
    simp only [cornerPath, Prod.mk.injEq] at e'
    obtain ⟨e1, e2⟩ := e'
    rcases le_total τ 0 with a | a <;> rcases le_total τ 1 with b | b <;>
      simp only [max_eq_left, max_eq_right, a, b, sub_nonneg, sub_nonpos] at e1 e2 <;>
      rcases le_or_gt 0 p with c | c <;> simp only [abs_of_nonneg, abs_of_neg, c] at h1 q1 q2 <;>
      rcases hσ with rfl | rfl <;> linarith
  rcases X.stateCurves_subset x h with (⟨τ, hτ, e⟩ | ⟨τ, hτ, e⟩) | ho
  · exact key 1 (Or.inl rfl) τ hτ e
  · exact key (-1) (Or.inr rfl) τ hτ e
  · exact X.disjoint_otherPart hw ho

/-- In the strip coordinates the plane is off the graph away from the lines `|p| = 1` and the
strip. -/
theorem stripPlane_notMem_faceGraph (x : D.crossings) {p t : ℝ} (hp : |p| ≤ 6 / 5)
    (ht : |t| ≤ 7 / 2) (hp1 : |p| ≠ 1) (hout : 1 < |p| ∨ 3 / 2 < |t|) :
    X.stripPlane x (p, t) ∉ X.faceGraph := by
  rintro (h | h)
  · exact hp1 ((X.stripPlane_mem_stateCurves_iff_of_mem x hp ht).1 h)
  obtain ⟨y, ⟨p', t'⟩, ⟨hp', ht'⟩, e⟩ := mem_iUnion.1 h
  have hp6 : |p'| ≤ 6 / 5 := (abs_le.2 hp').trans (by norm_num)
  obtain rfl : y = x := by
    by_contra hne
    exact disjoint_left.1 (X.disjoint_box hne) (X.stripPlane_mem_box y hp6)
      (e ▸ X.stripPlane_mem_box x hp)
  obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 (X.injOn_stripPlane_domain y
    (mk_mem_prod (abs_le.1 hp6) (abs_le.1 ((abs_le.2 ht').trans (by norm_num))))
    (mk_mem_prod (abs_le.1 hp) (abs_le.1 ht)) e)
  rcases hout with h' | h'
  · exact h'.not_ge (abs_le.2 hp')
  · exact h'.not_ge (abs_le.2 ht')

/-- A face: a component of the plane off the state curves and the strips. -/
def IsFace (K : Set (EuclideanSpace ℝ (Fin 2))) : Prop :=
  ∃ q, q ∉ X.faceGraph ∧ K = connectedComponentIn X.faceGraphᶜ q

variable {X} {K : Set (EuclideanSpace ℝ (Fin 2))}

/-- A face is off the graph. -/
theorem IsFace.subset_compl (hK : X.IsFace K) : K ⊆ X.faceGraphᶜ := by
  obtain ⟨q, -, rfl⟩ := hK
  exact connectedComponentIn_subset _ _

/-- A face is open. -/
theorem IsFace.isOpen (hK : X.IsFace K) : IsOpen K := by
  obtain ⟨q, -, rfl⟩ := hK
  exact X.isCompact_faceGraph.isClosed.isOpen_compl.connectedComponentIn

/-- A face is connected. -/
theorem IsFace.isConnected (hK : X.IsFace K) : IsConnected K := by
  obtain ⟨q, hq, rfl⟩ := hK
  exact isConnected_connectedComponentIn_iff.2 hq

/-- A face contains each connected set off the graph that it meets. -/
theorem IsFace.subset_of_meets (hK : X.IsFace K) {S : Set (EuclideanSpace ℝ (Fin 2))}
    (hS : IsPreconnected S) (hSΓ : S ⊆ X.faceGraphᶜ) (h : (S ∩ K).Nonempty) : S ⊆ K := by
  obtain ⟨q, -, rfl⟩ := hK
  obtain ⟨y, hyS, hyK⟩ := h
  rw [connectedComponentIn_eq hyK]
  exact hS.subset_connectedComponentIn hyS hSΓ

/-- The open collar on the side `σ` of the strip. -/
theorem isPreconnected_collar (x : D.crossings) (σ : ℝ) :
    IsPreconnected (X.stripPlane x '' (Ioo (-1) 1 ×ˢ ((σ * ·) '' Ioo (3 / 2) (7 / 2)))) :=
  (isPreconnected_Ioo.prod (isPreconnected_Ioo.image _ (by fun_prop))).image _
    (X.continuous_stripPlane x).continuousOn

/-- A face with a point of an open collar contains that collar. -/
theorem IsFace.collar_subset (hK : X.IsFace K) {x : D.crossings} {p t : ℝ}
    (hp : p ∈ Ioo (-1 : ℝ) 1) (ht : |t| ∈ Ioo (3 / 2) (7 / 2)) (h : X.stripPlane x (p, t) ∈ K)
    {p' t' : ℝ} (hp' : p' ∈ Ioo (-1 : ℝ) 1) (ht' : |t'| ∈ Ioo (3 / 2) (7 / 2))
    (hside : 0 < t * t') : X.stripPlane x (p', t') ∈ K := by
  obtain ⟨σ, hσ, e1, e2⟩ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ t = σ * |t| ∧ t' = σ * |t'| := by
    rcases lt_trichotomy t 0 with h0 | h0 | h0
    · exact ⟨-1, .inr rfl, by rw [abs_of_neg h0]; ring,
        by rw [abs_of_neg (by nlinarith : t' < 0)]; ring⟩
    · simp [h0] at hside
    · exact ⟨1, .inl rfl, by rw [abs_of_pos h0]; ring,
        by rw [abs_of_pos (by nlinarith : 0 < t')]; ring⟩
  refine hK.subset_of_meets (isPreconnected_collar x σ) ?_
    ⟨_, ⟨(p, t), ⟨hp, |t|, ht, e1.symm⟩, rfl⟩, h⟩ ⟨(p', t'), ⟨hp', |t'|, ht', e2.symm⟩, rfl⟩
  rintro _ ⟨⟨a, _⟩, ⟨ha, u, hu, rfl⟩, rfl⟩
  have hau : |σ * u| = u := by
    rcases hσ with rfl | rfl <;> simp [abs_of_pos (show (0 : ℝ) < u by linarith [hu.1])]
  refine X.stripPlane_notMem_faceGraph x ((abs_lt.2 ha).le.trans (by norm_num))
    (by rw [hau]; exact hu.2.le) (abs_lt.2 ha).ne (Or.inr (by rw [hau]; exact hu.1))

/-- A face with a point of a collar inside the diamond in its closure enters the box. -/
theorem IsFace.enters_of_mem_closure (hK : X.IsFace K) {x : D.crossings} {p t : ℝ}
    (hp : p ∈ Ioo (-1 : ℝ) 1) (ht : |t| ≤ reach) (h : X.stripPlane x (p, t) ∈ closure K) :
    3 / 2 ≤ |t| ∧ X.Enters K x := by
  have hr : reach < 7 / 2 := by norm_num [reach]
  have hsub : Ioo (-1 : ℝ) 1 ×ˢ Ioo (-(7 / 2) : ℝ) (7 / 2) ⊆ stripDomain :=
    prod_mono (Ioo_subset_Ioo (by norm_num) (by norm_num)) Subset.rfl
  have hO := X.isOpen_image_stripPlane x (isOpen_Ioo.prod isOpen_Ioo) hsub
  have hmeet : ∀ {U : Set (ℝ × ℝ)}, IsOpen U → U ⊆ Ioo (-1 : ℝ) 1 ×ˢ Ioo (-(7 / 2) : ℝ) (7 / 2) →
      (p, t) ∈ U → ∃ a b, (a, b) ∈ U ∧ X.stripPlane x (a, b) ∈ K ∧ 3 / 2 < |b| := by
    intro U hU hUs hmem
    obtain ⟨_, ⟨⟨a, b⟩, hab, rfl⟩, hKy⟩ := mem_closure_iff.1 h _
      (X.isOpen_image_stripPlane x hU (hUs.trans hsub)) (mem_image_of_mem _ hmem)
    refine ⟨a, b, hab, hKy, lt_of_not_ge fun hb => hK.subset_compl hKy (Or.inr ?_)⟩
    exact mem_iUnion.2 ⟨x, _, mk_mem_prod (Ioo_subset_Icc_self (hUs hab).1) (abs_le.1 hb), rfl⟩
  have h15 : 3 / 2 ≤ |t| := by
    by_contra hlt
    obtain ⟨a, b, hab, -, hb⟩ := hmeet (U := Ioo (-1 : ℝ) 1 ×ˢ Ioo (-(3 / 2) : ℝ) (3 / 2))
      (isOpen_Ioo.prod isOpen_Ioo)
      (prod_mono Subset.rfl (Ioo_subset_Ioo (by norm_num) (by norm_num)))
      ⟨hp, abs_lt.1 (not_le.1 hlt)⟩
    exact hb.not_gt (abs_lt.2 hab.2)
  refine ⟨h15, ?_⟩
  obtain ⟨a, b, ⟨ha, hb'⟩, hKy, hb⟩ := hmeet (U := Ioo (-1 : ℝ) 1 ×ˢ Ioo (-(7 / 2) : ℝ) (7 / 2))
    (isOpen_Ioo.prod isOpen_Ioo) Subset.rfl ⟨hp, abs_lt.1 (ht.trans_lt hr)⟩
  have hb7 : |b| < 7 / 2 := abs_lt.2 hb'
  -- move inside the range
  obtain ⟨b', hb1, hbs⟩ : ∃ b', |b'| = 2 ∧ 0 < b * b' := by
    rcases lt_or_gt_of_ne (show b ≠ 0 by rintro rfl; simp at hb; linarith) with h0 | h0
    · exact ⟨-2, by norm_num, by linarith⟩
    · exact ⟨2, by norm_num, by linarith⟩
  refine ⟨0, by norm_num, b', by rw [hb1]; norm_num [reach], ?_⟩
  exact hK.collar_subset ha ⟨hb, hb7⟩ hKy (by norm_num) (by rw [hb1]; norm_num) hbs

variable (S : X.StateDiscs)

include S in
/-- A face that enters a box stays off the part across the state curves. -/
theorem IsFace.not_across (hK : X.IsFace K) {x : D.crossings} (hx : X.Enters K x) {p t : ℝ}
    (hp : 1 < |p|) (hp6 : |p| < 6 / 5) (ht : |t| < 7 / 2) : X.stripPlane x (p, t) ∉ K := by
  intro hmem
  obtain ⟨a, ha, b, hb, hbK⟩ := hx
  obtain ⟨hb1, hb2⟩ := hb
  have hb7 : |b| < 7 / 2 := hb2.trans_lt (by norm_num [reach])
  obtain ⟨σ, hσ, hσp⟩ : ∃ σ : ℝ, |σ| = 1 ∧ 1 < σ * p := by
    rcases lt_abs.1 hp with h | h
    · exact ⟨1, by norm_num, by linarith⟩
    · exact ⟨-1, by norm_num, by linarith⟩
  have hσσ : σ * σ = 1 := by rw [← sq, ← sq_abs, hσ, one_pow]
  -- a point of the state curve between them
  have hc0 : X.stripPlane x (σ, b) ∈ X.stateCurves :=
    (X.stripPlane_mem_stateCurves_iff_of_mem x (by rw [hσ]; norm_num) hb7.le).2 hσ
  obtain ⟨j, w, hw, hwq⟩ := mem_iUnion.1 (S.iUnion_eq ▸ hc0)
  have hoff : K ⊆ S.param j '' (ball 0 1 ∪ (closedBall 0 1)ᶜ) := fun q hq => by
    obtain ⟨v, rfl⟩ := (S.param j).surjective q
    refine mem_image_of_mem _ ?_
    rcases lt_trichotomy ‖v‖ 1 with h' | h' | h'
    · exact Or.inl (mem_ball_zero_iff.2 h')
    · exact absurd (Or.inl (S.iUnion_eq ▸ mem_iUnion.2 ⟨j, v, mem_sphere_zero_iff_norm.2 h', rfl⟩))
        (hK.subset_compl hq)
    · exact Or.inr (by simpa using h')
  rw [image_union] at hoff
  have hO : X.stripPlane x '' ({a | |σ * a - 1| < 1 / 5} ×ˢ {c | 3 / 2 < |c| ∧ |c| < 7 / 2 ∧
      0 < b * c}) ∈ 𝓝 (X.stripPlane x (σ, b)) := by
    refine (X.isOpen_image_stripPlane x ?_ ?_).mem_nhds (mem_image_of_mem _ ⟨?_, hb1, hb7, ?_⟩)
    · exact (isOpen_lt (by fun_prop) continuous_const).prod
        (((isOpen_lt continuous_const (by fun_prop)).and
          ((isOpen_lt (by fun_prop) continuous_const).and
            (isOpen_lt continuous_const (by fun_prop)))))
    · rintro ⟨u, c⟩ ⟨hu, -, hc, -⟩
      have : |σ * u| < 6 / 5 := by
        have := abs_lt.1 (show |σ * u - 1| < 1 / 5 from hu)
        rw [abs_lt]
        constructor <;> linarith
      rw [abs_mul, hσ, one_mul] at this
      exact ⟨abs_lt.1 this, abs_lt.1 hc⟩
    · simp [hσσ]
    · exact mul_self_pos.2 (by rintro rfl; simp at hb1; linarith)
  -- nearby everything is on the curve or in the face
  have hnear : X.stripPlane x '' ({a | |σ * a - 1| < 1 / 5} ×ˢ {c | 3 / 2 < |c| ∧ |c| < 7 / 2 ∧
      0 < b * c}) ⊆ K ∪ X.stateCurves := by
    rintro _ ⟨⟨u, c⟩, ⟨hu, hc1, hc2, hc3⟩, rfl⟩
    have hu' := abs_lt.1 (show |σ * u - 1| < 1 / 5 from hu)
    have habs : |u| = σ * u := by
      rw [← abs_of_pos (show 0 < σ * u by linarith), abs_mul, hσ, one_mul]
    rcases lt_trichotomy |u| 1 with h' | h' | h'
    · exact Or.inl (hK.collar_subset ha ⟨hb1, hb7⟩ hbK (abs_lt.1 h') ⟨hc1, hc2⟩ hc3)
    · exact Or.inr ((X.stripPlane_mem_stateCurves_iff_of_mem x (by linarith) hc2.le).2 h')
    · refine Or.inl (hK.subset_of_meets
        (S := X.stripPlane x '' (((σ * ·) '' Ioo (1 : ℝ) (6 / 5)) ×ˢ Ioo (-(7 / 2) : ℝ) (7 / 2)))
        (((isPreconnected_Ioo.image _ (by fun_prop)).prod isPreconnected_Ioo).image _
          (X.continuous_stripPlane x).continuousOn) ?_
        ⟨_, ⟨(p, t), ⟨⟨σ * p, ⟨hσp, ?_⟩, by simp [← mul_assoc, hσσ]⟩, abs_lt.1 ht⟩, rfl⟩,
          hmem⟩ ⟨(u, c), ⟨⟨σ * u, ⟨habs ▸ h', by linarith⟩, by simp [← mul_assoc, hσσ]⟩,
            abs_lt.1 hc2⟩, rfl⟩)
      · rintro _ ⟨⟨_, d⟩, ⟨⟨v, hv, rfl⟩, hd⟩, rfl⟩
        have : |σ * v| = v := by rw [abs_mul, hσ, one_mul, abs_of_pos (by linarith [hv.1])]
        exact X.stripPlane_notMem_faceGraph x (by rw [this]; exact hv.2.le) (abs_lt.2 hd).le
          (by rw [this]; exact hv.1.ne') (Or.inl (by rw [this]; exact hv.1))
      · calc σ * p ≤ |σ * p| := le_abs_self _
          _ = |p| := by rw [abs_mul, hσ, one_mul]
          _ < 6 / 5 := hp6
  -- but the curve has both sides near the point
  have hboth : ∀ {T : Set ℂ}, IsOpen T → Disjoint T (sphere 0 1) → w ∈ closure T →
      ((S.param j '' T) ∩ K).Nonempty := fun {T} hTo hTd hwT => by
    set O := X.stripPlane x '' ({a | |σ * a - 1| < 1 / 5} ×ˢ {c | 3 / 2 < |c| ∧ |c| < 7 / 2 ∧
      0 < b * c})
    have hU : S.param j ⁻¹' O ∩ (S.param j ⁻¹' (⋃ k ∈ {k | k ≠ j},
        S.param k '' sphere 0 1))ᶜ ∈ 𝓝 w := by
      refine Filter.inter_mem ((S.param j).continuous.continuousAt.preimage_mem_nhds (hwq ▸ hO)) ?_
      refine (((Set.toFinite _).isClosed_biUnion fun k _ => ((isCompact_sphere 0 1).image
        (S.param k).continuous).isClosed).preimage (S.param j).continuous).isOpen_compl.mem_nhds ?_
      simp only [mem_compl_iff, mem_preimage, mem_iUnion, not_exists]
      exact fun k hk => disjoint_left.1 (S.disjoint (Ne.symm hk)) (mem_image_of_mem _ hw)
    obtain ⟨v, ⟨hvO, hvk⟩, hvT⟩ := mem_closure_iff_nhds.1 hwT _ hU
    refine ⟨_, mem_image_of_mem _ hvT, (hnear hvO).resolve_right fun hv => ?_⟩
    obtain ⟨k, hk⟩ := mem_iUnion.1 (S.iUnion_eq ▸ hv)
    by_cases hkj : k = j
    · subst hkj
      obtain ⟨v', hv', e⟩ := hk
      exact disjoint_left.1 hTd hvT ((S.param k).injective e ▸ hv')
    · exact hvk (mem_biUnion hkj hk)
  have hw1 : ‖w‖ = 1 := mem_sphere_zero_iff_norm.1 hw
  have h1 : w ∈ closure (ball (0 : ℂ) 1) := by
    rw [closure_ball _ one_ne_zero, mem_closedBall_zero_iff, hw1]
  have h2 : w ∈ closure (closedBall (0 : ℂ) 1)ᶜ := by
    rw [closure_compl, interior_closedBall _ one_ne_zero, mem_compl_iff, mem_ball_zero_iff, hw1]
    exact lt_irrefl 1
  have hd : Disjoint (ball (0 : ℂ) 1) (closedBall 0 1)ᶜ :=
    disjoint_left.2 fun v hv hv' => hv' (ball_subset_closedBall hv)
  obtain ⟨q, hq, hqK⟩ := hboth isOpen_ball
    (disjoint_left.2 fun v hv hv' => (mem_ball_zero_iff.1 hv).ne (mem_sphere_zero_iff_norm.1 hv'))
    h1
  obtain ⟨q', hq', hqK'⟩ := hboth isClosed_closedBall.isOpen_compl
    (disjoint_left.2 fun v hv hv' => hv (sphere_subset_closedBall hv')) h2
  exact (hK.isConnected.isPreconnected.subset_or_subset ((S.param j).isOpenMap _ isOpen_ball)
    ((S.param j).isOpenMap _ isClosed_closedBall.isOpen_compl)
    ((disjoint_image_iff (S.param j).injective).2 hd) hoff).elim
    (fun hA => disjoint_left.1 ((disjoint_image_iff (S.param j).injective).2 hd) (hA hqK') hq')
    fun hB => disjoint_left.1 ((disjoint_image_iff (S.param j).injective).2 hd) hq (hB hqK)

include S in
/-- In the strip coordinates an entered face has only its collars in its closure. -/
theorem IsFace.collar_of_mem_closure (hK : X.IsFace K) {x : D.crossings} (hx : X.Enters K x)
    {p t : ℝ} (hp : |p| < 6 / 5) (ht : |t| ≤ reach) (h : X.stripPlane x (p, t) ∈ closure K) :
    |p| ≤ 1 ∧ 3 / 2 ≤ |t| := by
  have hr : reach < 7 / 2 := by norm_num [reach]
  obtain ⟨_, ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩, hKy⟩ := mem_closure_iff.1 h _
    (X.isOpen_image_stripPlane x (isOpen_Ioo.prod isOpen_Ioo) (Subset.refl stripDomain))
    (mem_image_of_mem _ ⟨abs_lt.1 hp, abs_lt.1 (ht.trans_lt hr)⟩)
  have hout : |p| ≤ 1 := by
    by_contra h1
    obtain ⟨_, ⟨⟨a, b⟩, ⟨⟨ha1, ha2⟩, hb⟩, rfl⟩, hKy⟩ := mem_closure_iff.1 h _
      (X.isOpen_image_stripPlane x (U := {a : ℝ | 1 < |a| ∧ |a| < 6 / 5} ×ˢ Ioo (-(7 / 2)) (7 / 2))
        (((isOpen_lt continuous_const (by fun_prop)).and
          (isOpen_lt (by fun_prop) continuous_const)).prod isOpen_Ioo)
        fun P hP => ⟨abs_lt.1 hP.1.2, hP.2⟩)
      (mem_image_of_mem _ ⟨⟨not_le.1 h1, hp⟩, abs_lt.1 (ht.trans_lt hr)⟩)
    exact hK.not_across S hx ha1 ha2 (abs_lt.2 hb) hKy
  refine ⟨hout, not_lt.1 fun hlt => ?_⟩
  obtain ⟨_, ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩, hKy⟩ := mem_closure_iff.1 h _
    (X.isOpen_image_stripPlane x (U := Ioo (-(6 / 5) : ℝ) (6 / 5) ×ˢ Ioo (-(3 / 2) : ℝ) (3 / 2))
      (isOpen_Ioo.prod isOpen_Ioo)
      (prod_mono (Subset.refl _) (Ioo_subset_Ioo (by norm_num) (by norm_num))))
    (mem_image_of_mem _ ⟨abs_lt.1 hp, abs_lt.1 hlt⟩)
  rcases le_or_gt |a| 1 with h' | h'
  · exact hK.subset_compl hKy (Or.inr (mem_iUnion.2 ⟨x, _,
      mk_mem_prod (abs_le.1 h') (Ioo_subset_Icc_self hb), rfl⟩))
  · exact hK.not_across S hx h' (abs_lt.2 ha) ((abs_lt.2 hb).trans (by norm_num)) hKy

end SkeinStructure.StateSurface.BoxSystem

end
