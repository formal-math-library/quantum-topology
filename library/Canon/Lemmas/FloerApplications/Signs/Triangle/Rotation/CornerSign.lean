/-
The gluing sign at the middle corner from the one at the first corner.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.NormalForm.Flip
import Canon.Lemmas.FloerApplications.Signs.Triangle.NormalForm.SpliceGluing
import Canon.Lemmas.FloerApplications.Signs.Triangle.NormalForm.TriangleParity
import Canon.Lemmas.FloerApplications.Signs.Triangle.NormalForm.TurnConstant
import Canon.Lemmas.FloerApplications.Signs.Triangle.Rotation.BorderNear
import Canon.Lemmas.FloerApplications.Signs.Triangle.Rotation.GluedPotential
import Canon.Lemmas.FloerApplications.Signs.Triangle.Rotation.ModelSign
import Canon.Lemmas.FloerApplications.Signs.Triangle.Rotation.StaticNear
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Nesting
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.SignConstant

/-!
# The gluing sign at the middle corner

Two turns carry the middle corner to the first one.  The potential and the border glued at the
middle corner become, for long necks, as close as wished to those glued at the first corner, and
the bordered maps of the latter have inverses with one bound.  So orientations pulled back by two
turns are multiplied at the middle corner by the sign by which the given ones are multiplied at the
first.

## Main results

* `FarFloer.Signs.isFraming_of_transport`: a border carried to a framing is a framing.
* `FarFloer.Signs.HasInverse.of_near`: a bound on the inverse holds nearby.
* `FarFloer.Signs.IsIncomingSign.exists_corner`: the sign at the middle corner.
* `FarFloer.Signs.IsIncomingSign.isCornerSign`: the same in the form of `IsCornerSign`.
-/

open Set Filter SingularInstanton
open HeegaardFloer hiding halfPlanePoint
open FloerAnalysis hiding triangleStrip
open FloerAnalysis.Orientation
open FarFloer.ContactIndependence (triangleStrip triangleWeight triangleForms triangleTargets)
open FarFloer.ContactIndependence.TriangleOrientation (incomingBorder)
open scoped Real Topology

noncomputable section

namespace FarFloer.Signs

section Change

variable {U T : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup T] [Module ℝ T]
  {U0 : Submodule ℝ U} {T0 : Submodule ℝ T} {Q0 : Set (U → ℝ)} {U0' : Submodule ℝ U}
  {T0' : Submodule ℝ T} {Q0' : Set (U → ℝ)} {C : SectionChange U0 T0 Q0 U0' T0' Q0'}
  {D D' : U → T}

/-- A border with good vectors and admitted equations that a change of sections carries to a
framing is a framing. -/
theorem isFraming_of_transport (h : C.Intertwines D D') {b : Border U T} (hψ : ∀ j, b.ψ j ∈ T0)
    (hQ : ∀ i, (fun u => b.Q u i) ∈ Q0)
    (hb : (b.transport C.out C.back).IsFraming D' U0' T0' Q0') : b.IsFraming D U0 T0 Q0 := by
  obtain ⟨m, n, ψ, Q, M⟩ := b
  obtain ⟨-, -, hadd, hsmul, hsol⟩ := hb
  refine ⟨hψ, hQ, fun u hu v hv => ?_, fun c u hu => ?_, fun f hf y => ?_⟩
  · obtain ⟨u', hu', rfl⟩ := C.bijOn_back.surjOn hu
    obtain ⟨v', hv', rfl⟩ := C.bijOn_back.surjOn hv
    have e := hadd u' hu' v' hv'
    show Q (C.back u' + C.back v') = Q (C.back u') + Q (C.back v')
    rw [← map_add]
    exact e
  · obtain ⟨u', hu', rfl⟩ := C.bijOn_back.surjOn hu
    have e := hsmul c u' hu'
    show Q (c • C.back u') = c • Q (C.back u')
    rw [← map_smul]
    exact e
  · obtain ⟨⟨u', p⟩, ⟨hu', hx⟩, huniq⟩ := hsol (C.out f) (C.bijOn_out.mapsTo hf) y
    refine ⟨(C.back u', p), ⟨C.bijOn_back.mapsTo hu',
      (C.extend_eq_iff h hψ Q M hu' p hf y).1 hx⟩, ?_⟩
    rintro ⟨v, q⟩ ⟨hv, hvx⟩
    obtain ⟨v', hv', rfl⟩ := C.bijOn_back.surjOn hv
    obtain ⟨e₁, e₂⟩ := Prod.mk.inj
      (huniq (v', q) ⟨hv', (C.extend_eq_iff h hψ Q M hv' q hf y).2 hvx⟩)
    exact Prod.ext (congrArg C.back e₁) e₂

end Change

variable {d : ℕ}

/-- **A bound on the inverse holds, doubled, nearby.** -/
theorem HasInverse.of_near {W E : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {U0 T0 : Submodule ℝ (ℝ × ℝ → Fin d → ℂ)} {Q0 : Set ((ℝ × ℝ → Fin d → ℂ) → ℝ)}
    {rp : W →ₗ[ℝ] (ℝ × ℝ → Fin d → ℂ)} {R : Realisation U0 T0 Q0 W E} {L L' : W →L[ℝ] E}
    {b : StripBorder d} {C η : ℝ} (h : HasInverse rp R L b C) (hη : 0 ≤ η) (hL : ‖L' - L‖ ≤ η)
    (hsmall : C * ((b.m + 1) * η) ≤ 1 / 2) : HasInverse rp R L' b (2 * C) := by
  obtain ⟨hQ, hψ, ℓ, hℓ, A, hA, hAn⟩ := h
  have hAeq : (A : W × (Fin b.m → ℝ) →L[ℝ] E × (Fin b.n → ℝ)) =
      bordered L (fun j => R.tgt ⟨b.ψ j, hψ j⟩) ℓ b.M := ContinuousLinearMap.ext hA
  obtain ⟨A', hA', hA'n⟩ := exists_equiv_of_near A hAn
    (hAeq ▸ norm_bordered_sub_le (e' := fun j => R.tgt ⟨b.ψ j, hψ j⟩) (ℓ' := ℓ) b.M hη hL
      (fun j => by simpa using hη) fun i => by simpa using hη)
    hsmall
  exact ⟨hQ, hψ, ℓ, hℓ, A', hA', hA'n⟩

variable {a b b' c : Fin d → ℝ} {s sgn sgn' : SignFunction d} {κ : ℤ}

/-- **The middle corner from the first.**  Orientations pulled back by two turns are multiplied at
the middle corner by the sign by which the given orientations are multiplied at the first
corner. -/
theorem IsIncomingSign.exists_corner (ha : IsGeneric a) (hb : IsGeneric b) (hb' : IsGeneric b')
    (hc : IsGeneric c) (hsgn : IsTriangleModelSign b (-c) (-a) sgn)
    (hsgn' : IsTriangleModelSign b' (-c) (-a) sgn')
    (h : IsIncomingSign b' b (-c) (-a) s sgn sgn' κ) (R : ℝ)
    (S S' : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (f f' : StripBorder d)
    (hS : IsTrianglePotential a b c S) (hR : IsTriangleStaticPotential a b c R S)
    (hS' : IsPotential b' b S') (hR' : IsStatic b' b R S') (hf : IsTriangleFraming f S)
    (hf' : IsModelFraming f' S') :
    ∃ T₀ : ℝ, ∀ T ≥ T₀,
      IsTriangleFraming ((cornerModelBorder f' T).append f) (cornerGlueField S S' T) ∧
      sgn' (rotatePotential (rotatePotential (cornerGlueField S S' T)))
          ((((cornerModelBorder f' T).append f).transport (rotateChange d).out
            (rotateChange d).back).transport (rotateChange d).out (rotateChange d).back) =
        κ * ((-1) ^ (f'.m * (f.m + f.n)) * (s S' f' *
          sgn (rotatePotential (rotatePotential S))
            ((f.transport (rotateChange d).out (rotateChange d).back).transport
              (rotateChange d).out (rotateChange d).back))) := by
  obtain ⟨m, n, ψ, Q, M⟩ := f
  obtain ⟨m', n', φ, P, N⟩ := f'
  obtain ⟨hψm, hQm⟩ := And.intro hf.1 hf.2.1
  obtain ⟨hφm, hPm⟩ := And.intro hf'.1 hf'.2.1
  set R₂ := rotatePotential (rotatePotential S) with hR₂
  have hS₂ : IsTrianglePotential b (-c) (-a) R₂ := by
    have h₂ := hS.rotate.rotate
    rwa [neg_neg] at h₂
  have hgc := isGeneric_neg hc
  have hga := isGeneric_neg ha
  set out := (rotateChange d).out with hout
  set back := (rotateChange d).back with hback
  set f₂ : StripBorder d := ⟨m, n, fun j => out (out (ψ j)), fun u => Q (back (back u)), M⟩ with hf₂
  have hf₂' : IsTriangleFraming f₂ R₂ :=
    (rotateChange d).isFraming (rotateChange_intertwines hS.rotate.isTriangleField)
      ((rotateChange d).isFraming (rotateChange_intertwines hS.isTriangleField) hf)
  -- the bounds that do not depend on the static potential to be chosen
  obtain ⟨C₀, hC₀⟩ := exists_hasInverse_triangle (P := ℝ) (K := {0}) isCompact_singleton hb hgc hga
    (S := fun _ => R₂) (fun _ _ => hS₂)
    (fun _ _ ε hε => Eventually.of_forall fun _ _ _ => by simpa using hε.le) (g := f₂)
    fun _ _ => hf₂'
  obtain ⟨C₁, hC₁⟩ := exists_hasInverse_strip (P := ℝ) (K := {0}) isCompact_singleton hb' hb
    (S := fun _ => S') (fun _ _ => hS')
    (fun _ _ ε hε => Eventually.of_forall fun _ _ _ => by simpa using hε.le)
    (f := (⟨m', n', φ, P, N⟩ : StripBorder d)) fun _ _ => hf'
  obtain ⟨C, δs, L₁, hδs, hside⟩ :=
    exists_hasInverse_side (f := (⟨m', n', φ, P, N⟩ : StripBorder d)) hφm hPm m
      (max (2 * C₀) C₁)
  obtain ⟨L₂, hL₂⟩ := exists_isSideSmall (-1) hf₂'.1 hf₂'.2.1 hδs
  obtain ⟨δ, hδ, hnear⟩ := hsgn'.exists_eq_of_near hb' hgc hga C (m' + m) (n' + n)
  obtain ⟨δ₂, hδ₂, hnear₂⟩ := hsgn.exists_eq_of_near hb hgc hga C₀ m n
  obtain ⟨K, hK, hmap⟩ := exists_norm_triangleModelMap_sub_le (d := d)
  obtain ⟨η, hη, hηs⟩ := exists_pos_forall_mul_lt (K := |C₀| * ((m : ℝ) + 1) * K)
    (by positivity) (show (0 : ℝ) < 1 / 2 by norm_num)
  set ε := min (δ / 2) (min δ₂ η)
  have hε : 0 < ε := lt_min (half_pos hδ) (lt_min hδ₂ hη)
  obtain ⟨R₀, S₀, hS₀, hR₀, hSS⟩ := hS₂.exists_static_near hε
  have hC₀' := hC₀ 0 rfl
  -- the static potential has the same sign
  obtain ⟨hf₀, hsame⟩ := hnear₂ R₂ S₀ hS₂ hS₀
    (fun x hx => (hSS x hx).trans ((min_le_right _ _).trans (min_le_left _ _)))
    (fun j => out (out (ψ j))) (fun j => out (out (ψ j))) (fun u => Q (back (back u)))
    (fun u => Q (back (back u))) M hf₂'.1 hf₂'.1 hC₀' hf₂'.2.1
    (fun j => by simpa using hδ₂.le) fun i w => by
      simpa using mul_nonneg hδ₂.le (norm_nonneg w)
  have hinv₀ : HasInverse (W := TriangleW d) Punctured.rep (triangleSpaces d)
      (triangleModelMap d S₀) f₂ (2 * C₀) := by
    refine hC₀'.of_near (η := K * ε) (by positivity) ?_ ?_
    · exact hmap _ _ _ _ _ _ _ _ ε hS₀ hS₂ hε.le hSS
    · have e := (hηs ε ((min_le_right _ _).trans (min_le_right _ _))).le
      rw [mul_assoc |C₀| ((m : ℝ) + 1) K, mul_assoc |C₀|] at e
      refine le_trans ?_ e
      rw [mul_assoc ((m : ℝ) + 1) K]
      exact mul_le_mul_of_nonneg_right (le_abs_self C₀) (by positivity)
  set R' := max R R₀
  have hR1 : IsStatic b' b R' S' := hR'.mono (le_max_left _ _)
  have hR2 : IsTriangleStaticPotential b (-c) (-a) R' S₀ := hR₀.mono (le_max_right _ _)
  obtain ⟨T₁, hT₁⟩ := h R' S' S₀ ⟨m', n', φ, P, N⟩ f₂ hS' hR1 hS₀ hR2 hf' hf₀
  obtain ⟨T₂, hT₂⟩ := exists_isTrianglePotential_incoming b' b (-c) (-a) R'
  obtain ⟨T₃, hT₃⟩ := exists_norm_rotate_twice_cornerGlueField_sub_le hS hS' hR' (half_pos hδ)
  obtain ⟨T₄, hT₄⟩ := exists_norm_rotate_twice_cornerModelBorder_sub_le
    (f := (⟨m', n', φ, P, N⟩ : StripBorder d)) hφm hδ
  obtain ⟨T₅, hT₅⟩ := exists_abs_rotate_twice_cornerModelBorder_sub_le
    (f := (⟨m', n', φ, P, N⟩ : StripBorder d)) hPm hδ
  obtain ⟨T₆, hT₆⟩ := exists_isTrianglePotential_cornerGlueField hS hR hS' hR'
  obtain ⟨T₇, hT₇⟩ : ∃ T₇ : ℝ, ∀ T ≥ T₇, ∀ i, ∃ y, ∃ ℓ : (Fin d → ℂ) →L[ℝ] ℝ,
      y ∈ strip ∧ (fun u => P u i) = (fun u => ℓ (u y)) ∧ y.2 < 2 * T := by
    refine eventually_atTop.1 (eventually_all.2 fun i => ?_)
    obtain ⟨y, ℓ, hy, hl⟩ := hPm i
    filter_upwards [eventually_gt_atTop y.2, eventually_ge_atTop 0] with T h1 h2
    exact ⟨y, ℓ, hy, hl, by linarith⟩
  refine ⟨max (max (max T₃ T₄) (max T₅ T₆))
    (max T₇ (max (max T₁ T₂) (max L₁ (max (4 * L₂) (max (2 * R') 0))) + 1)), fun T hT => ?_⟩
  simp only [ge_iff_le, max_le_iff, ← le_sub_iff_add_le] at hT
  obtain ⟨⟨⟨t₃, t₄⟩, t₅, t₆⟩, t₇, ⟨t₁, t₂⟩, tL₁, tL₂, tR, t₀⟩ := hT
  set T' := firstTime T with hT'def
  have hT' : T - 1 ≤ T' := by
    have hl : Real.log 2 / (2 * π) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith [Real.log_le_sub_one_of_pos two_pos, Real.pi_gt_three]
    rw [hT'def, firstTime]
    linarith
  have hFG : IsTrianglePotential a b' c (cornerGlueField S S' T) := hT₆ T t₆
  have hFG₂ : IsTrianglePotential b' (-c) (-a)
      (rotatePotential (rotatePotential (cornerGlueField S S' T))) := by
    have h₂ := hFG.rotate.rotate
    rwa [neg_neg] at h₂
  obtain ⟨hIP, -⟩ := hT₂ T' (t₂.trans hT') S' S₀ hS' hR1 hS₀ hR2
  obtain ⟨-, hincoming⟩ := hT₁ T' (t₁.trans hT')
  -- the bound at the first corner
  have hJ := isJunction_incoming hR1 hR2
  obtain ⟨Cb, hCb⟩ := hS'.exists_bound
  obtain ⟨-, hinv⟩ := hside (-1) T' (tL₁.trans hT') (sideField (-1) S₀ S' T') S₀ S'
    (coeFn_triangleModelMap hIP) (coeFn_triangleModelMap hS₀)
    (isModelMap_spacedStripMap hS'.contDiffOn.continuousOn hCb)
    (fun x _ hx => hJ.eq_triangle (tR.trans hT') hx)
    (fun x _ hx => hJ.eq_strip (tR.trans hT') hx) f₂ rfl (hinv₀.mono (le_max_left _ _))
    (hL₂ _ (by linarith [tL₂.trans hT'])) ((hC₁ 0 rfl).mono (le_max_right _ _))
  rw [sideField_neg_one] at hinv hIP
  -- the two borders
  set G : StripBorder d :=
    (cornerModelBorder (⟨m', n', φ, P, N⟩ : StripBorder d) T).append ⟨m, n, ψ, Q, M⟩
  have hGψ₁ : ∀ j, G.ψ (Fin.castAdd m j) =
      (cornerModelBorder (⟨m', n', φ, P, N⟩ : StripBorder d) T).ψ j := fun j =>
    Fin.append_left (fun j => (cornerModelBorder (⟨m', n', φ, P, N⟩ : StripBorder d) T).ψ j) ψ j
  have hGψ₂ : ∀ j, G.ψ (Fin.natAdd m' j) = ψ j := fun j =>
    Fin.append_right (fun j => (cornerModelBorder (⟨m', n', φ, P, N⟩ : StripBorder d) T).ψ j) ψ j
  have hGψ : ∀ j, G.ψ j ∈ triangleTargets d := fun j => by
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · exact (hGψ₁ j).symm ▸
        cornerModelBorder_ψ_mem (f := (⟨m', n', φ, P, N⟩ : StripBorder d)) hφm T j
    · exact (hGψ₂ j).symm ▸ hψm j
  have hGQ : ∀ i, (fun u => G.Q u i) ∈ triangleForms d := fun i => by
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · show (fun u => Fin.append _ (Q u) (Fin.castAdd n i)) ∈ _
      simp only [Fin.append_left]
      obtain ⟨y, ℓ, hy, hl, hyT⟩ := hT₇ T t₇ i
      refine ⟨_, ℓ, (cornerPoint_mem (q := (y.1, y.2 - 2 * T)) ⟨hy.1, mem_univ _⟩
        (show y.2 - 2 * T < 0 by linarith)).1, funext fun u => ?_⟩
      exact congrFun hl _
    · show (fun u => Fin.append _ (Q u) (Fin.natAdd n' i)) ∈ _
      simp only [Fin.append_right]
      exact hQm i
  have hout2 : ∀ {v}, v ∈ triangleTargets d → out (out v) ∈ triangleTargets d := fun hv =>
    rotateTarget_mem (rotateTarget_mem hv)
  have hback2 : ∀ {q : (ℝ × ℝ → Fin d → ℂ) → ℝ}, q ∈ triangleForms d →
      (fun u => q (back (back u))) ∈ triangleForms d := fun hq =>
    (rotateChange d).form_mem _ ((rotateChange d).form_mem _ hq)
  have htgt : ∀ {u v : ℝ × ℝ → Fin d → ℂ} (hu : u ∈ triangleTargetSubmodule d)
      (hv : v ∈ triangleTargetSubmodule d), u = v →
        (triangleSpaces d).tgt ⟨u, hu⟩ = (triangleSpaces d).tgt ⟨v, hv⟩ := by
    rintro u v hu hv rfl
    rfl
  set I : StripBorder d :=
    (sideBorder (-1) (⟨m', n', φ, P, N⟩ : StripBorder d) T').append f₂
  obtain ⟨hIψ, -⟩ := id hinv.2
  have hvec : ∀ j, ‖(triangleSpaces d).tgt ⟨out (out (G.ψ j)), hout2 (hGψ j)⟩ -
      (triangleSpaces d).tgt ⟨I.ψ j, hIψ j⟩‖ ≤ δ := by
    refine Fin.addCases (fun j => ?_) (fun j => ?_)
    · have e₁ := hGψ₁ j
      have e₂ : I.ψ (Fin.castAdd m j) = movedTarget (-1) T' (φ j) :=
        Fin.append_left (fun j => movedTarget (-1) T' (φ j)) (fun j => out (out (ψ j))) j
      refine le_of_eq_of_le ?_ (hT₄ T t₄ j)
      exact congrArg₂ (fun u v => ‖u - v‖) (htgt _ _ (congrArg (out ∘ out) e₁)) (htgt _ _ e₂)
    · have e₁ := hGψ₂ j
      have e₂ : I.ψ (Fin.natAdd m' j) = out (out (ψ j)) :=
        Fin.append_right (fun j => movedTarget (-1) T' (φ j)) (fun j => out (out (ψ j))) j
      refine le_of_eq_of_le ?_ hδ.le
      exact (congrArg₂ (fun u v => ‖u - v‖) (htgt _ (hout2 (hψm j)) (congrArg (out ∘ out) e₁))
        (htgt _ (hout2 (hψm j)) e₂)).trans (by rw [sub_self, norm_zero])
  have hform : ∀ i (w : TriangleW d), |G.Q (back (back (Punctured.rep w))) i -
      I.Q (Punctured.rep w) i| ≤ δ * ‖w‖ := fun i w => by
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · show |Fin.append _ _ (Fin.castAdd n i) - Fin.append _ _ (Fin.castAdd n i)| ≤ _
      rw [Fin.append_left, Fin.append_left]
      exact (hT₅ T t₅ i).2 w
    · show |Fin.append _ _ (Fin.natAdd n' i) - Fin.append _ _ (Fin.natAdd n' i)| ≤ _
      rw [Fin.append_right, Fin.append_right]
      show |Q (back (back _)) i - Q (back (back _)) i| ≤ _
      rw [sub_self, abs_zero]
      positivity
  obtain ⟨hfr, hsign⟩ := hnear (incomingField S' S₀ T')
    (rotatePotential (rotatePotential (cornerGlueField S S' T))) hIP hFG₂
    (fun x hx => by
      have h1 := hT₃ T t₃ x hx
      rw [← hR₂, ← hT'def] at h1
      have h2 : ‖triangleWeight x • (incomingField S' R₂ T' x - incomingField S' S₀ T' x)‖ ≤
          ε := by
        simp only [incomingField]
        split_ifs
        · simp [hε.le]
        · rw [← neg_sub, smul_neg, norm_neg]
          exact hSS x hx
      rw [← sub_add_sub_cancel _ (incomingField S' R₂ T' x), smul_add]
      refine (norm_add_le _ _).trans ((add_le_add h1 h2).trans ?_)
      linarith [min_le_left (δ / 2) (min δ₂ η)])
    I.ψ (fun j => out (out (G.ψ j))) I.Q (fun u => G.Q (back (back u))) I.M hIψ
    (fun j => hout2 (hGψ j)) hinv (fun i => hback2 (hGQ i))
    hvec hform
  have htr : ((G.transport out back).transport out back) =
      ⟨m' + m, n' + n, fun j => out (out (G.ψ j)), fun u => G.Q (back (back u)), G.M⟩ := rfl
  refine ⟨?_, ?_⟩
  · refine isFraming_of_transport (rotateChange_intertwines hFG.isTriangleField) hGψ hGQ ?_
    refine isFraming_of_transport (rotateChange_intertwines hFG.rotate.isTriangleField)
      (fun j => rotateTarget_mem (hGψ j)) (fun i => (rotateChange d).form_mem _ (hGQ i)) ?_
    show IsTriangleFraming ((G.transport out back).transport out back) _
    rw [htr]
    exact hfr
  · show sgn' _ ((G.transport out back).transport out back) = _
    rw [htr]
    refine hsign.trans ?_
    show sgn' (incomingField S' S₀ T') I = _
    rw [show I = (incomingBorder (⟨m', n', φ, P, N⟩ : StripBorder d) T').append f₂ from
      congrArg (fun g : StripBorder d => g.append f₂) (sideBorder_neg_one _ _), hincoming, hsame]
    rfl

/-- **The sign at the middle corner.**  It is the one at the first corner times the sign of
passing the first corner. -/
theorem IsIncomingSign.isCornerSign (ha : IsGeneric a) (hb : IsGeneric b) (hb' : IsGeneric b')
    (hc : IsGeneric c) (hsgn : IsTriangleModelSign b (-c) (-a) sgn)
    (hsgn' : IsTriangleModelSign b' (-c) (-a) sgn')
    (h : IsIncomingSign b' b (-c) (-a) s sgn sgn' κ) :
    IsCornerSign b' b a c s
      (fun S f => sgn (rotatePotential (rotatePotential S))
        ((f.transport (rotateChange d).out (rotateChange d).back).transport (rotateChange d).out
          (rotateChange d).back))
      (fun S f => sgn' (rotatePotential (rotatePotential S))
        ((f.transport (rotateChange d).out (rotateChange d).back).transport (rotateChange d).out
          (rotateChange d).back))
      (κ * (-1) ^ ((endParity a).val * (endParity b' + endParity b).val)) := by
  intro R S S' f f' hS hR hS' hR' hf hf'
  obtain ⟨T₀, hT₀⟩ :=
    h.exists_corner ha hb hb' hc hsgn hsgn' R S S' f f' hS hR hS' hR' hf hf'
  refine ⟨T₀, fun T hT => ⟨(hT₀ T hT).1, (hT₀ T hT).2.trans ?_⟩⟩
  have hp : ((-1 : ℤ) ^ ((endParity a).val * (endParity b' + endParity b).val)) *
      (-1) ^ ((endParity a).val * (f'.m + f'.n)) = 1 := by
    rw [← pow_add, Even.neg_one_pow]
    rw [← Nat.mul_add, ← ZMod.natCast_eq_zero_iff_even]
    push_cast
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ← Nat.cast_add,
      stripParity_eq hb' hb hS' hf', CharTwo.add_self_eq_zero, mul_zero]
  set g₂ := (f.transport (rotateChange d).out (rotateChange d).back).transport
    (rotateChange d).out (rotateChange d).back
  linear_combination (-(κ * ((-1) ^ (f'.m * (f.m + f.n)) *
    (s S' f' * sgn (rotatePotential (rotatePotential S)) g₂)))) * hp

end FarFloer.Signs
