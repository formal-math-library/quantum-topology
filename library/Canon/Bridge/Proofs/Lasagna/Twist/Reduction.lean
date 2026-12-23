/-
Ignored framings spread from unlinks along changed crossings.
-/
import Canon.Bridge.Proofs.Lasagna.Twist.FieldStep
import Canon.Lemmas.Diagram.CrossingInduction
import Canon.Lemmas.Knot.Cobordism.FamilyInverse
import Canon.Lemmas.Knot.SmoothIsotopyExtension
import Canon.Lemmas.Lasagna.Twist.Base.Transport
import Canon.Lemmas.Lasagna.Twist.Reduction.Change
import Canon.Lemmas.Lasagna.Twist.Reduction.Normalise
import Canon.Lemmas.Lasagna.Twist.ToRecord

/-!
# The reduction to unlinks

An algebra whose cylinders act by signs, with no zero space and with the forward rule, ignores
every framing as soon as it ignores those of unlinks and this passes along crossing changes.  At a
crossing the field of a link is changed by steps along segments to the constant framings of the
picture, and the framed lifts of the two sides then differ by a crossing change.

## Main results

* `Lasagna.Theory.IgnoresFraming.of_crossingLifts`: one crossing.
* `Lasagna.Theory.ignoresFraming_of_crossingChanges`: the reduction.
-/

open scoped Manifold ContDiff
open Metric Set Filter Topology Diagram Lasagna.LevelSheet

noncomputable section

namespace Lasagna

universe v w

/-- The space `ℝ³`. -/
private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The space `ℝ⁴` of the diagrams. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- The sphere. -/
private abbrev S3 : Type := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

variable {n : ℕ}

/-- A link with a field is carried back along an isotopy of links. -/
private theorem exists_isMappedTo_of_isotopic {L L' : Knot.Link 𝓘(ℝ, E3) E3 n}
    (h : L.IsotopicB L') {V' : Fin n → ℝ → E3} (hV' : IsFramingField L' V') {K' : SphereLink}
    (hK' : IsFramedBy K' L' V') :
    ∃ (g : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3) (V : Fin n → ℝ → E3) (K : SphereLink),
      Manifold.IsSmoothlyIsotopicRefl g ∧ IsFramingField L V ∧ IsFramedBy K L V ∧
        K.IsMappedTo g K' := by
  obtain ⟨F, hF, rfl, rfl⟩ := h
  obtain ⟨ψ, hψ, hψ0, hψ1, C, hC, hfix⟩ := Knot.exists_diffeomorph_family_of_curveFamily_Icc
    (F := fun u i t => F u i t)
    (fun i => contMDiff_iff_contDiff.1 (by
      rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at hF
      exact hF i))
    (fun u _ i => (F u).periodic i)
    (fun u _ i t h0 => (F u).mfderiv_ne_zero' i t (by
      rw [mfderiv_eq_fderiv]
      exact ContinuousLinearMap.ext_ring (by rw [fderiv_apply_one_eq_deriv]; exact h0)))
    fun u _ i j s t e => (F u).injective' i j s t e
  have hΘ : Manifold.IsSupportedFamily univ fun s x => ψ s x :=
    ⟨hψ, fun x => by show ψ 0 x = x; rw [hψ0]; rfl,
      ⟨fun s x => (ψ s).symm x, Knot.contDiff_symm_family ψ hψ,
        fun s x => ⟨(ψ s).symm_apply_apply x, (ψ s).apply_symm_apply x⟩⟩,
      C, hC, subset_univ _, hfix⟩
  obtain ⟨h, Ξ, hh, hΞ, hΞx⟩ := hΘ.exists_sphereEnd
  have hd : ContDiff ℝ ∞ h := contMDiff_iff_contDiff.1 h.contMDiff
  have hd' : ContDiff ℝ ∞ h.symm := contMDiff_iff_contDiff.1 h.symm.contMDiff
  have hL : ∀ i t, (F 1 i t : E3) = h (F 0 i t) := fun i t => by rw [hh, hψ1]
  have hinv : ∀ x w, fderiv ℝ h x (fderiv ℝ h.symm (h x) w) = w := fun x w => by
    have h1 : HasFDerivAt h (fderiv ℝ h x) (h.symm (h x)) := by
      rw [h.symm_apply_apply]
      exact (hd.differentiable (by simp) x).hasFDerivAt
    have h2 := h1.comp (h x) (hd'.differentiable (by simp) (h x)).hasFDerivAt
    rw [show ⇑h ∘ ⇑h.symm = id from funext h.apply_symm_apply] at h2
    exact DFunLike.congr_fun (h2.unique (hasFDerivAt_id (h x))) w
  have hdd : ∀ i t, deriv (F 1 i) t = fderiv ℝ h (F 0 i t) (deriv (F 0 i) t) := fun i t => by
    rw [show (F 1 i : ℝ → E3) = h ∘ F 0 i from funext (hL i)]
    exact ((hd.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t
      ((contDiff_link (F 0) i).differentiable (by simp) t).hasDerivAt).deriv
  let V : Fin n → ℝ → E3 := fun i t => fderiv ℝ h.symm (F 1 i t) (V' i t)
  have hV : IsFramingField (F 0) V := by
    refine ⟨fun i => ((hd'.fderiv_right (m := ∞) le_rfl).comp
      (contDiff_link (F 1) i)).clm_apply (hV'.contDiff i), fun i t => ?_, fun i t m e => ?_⟩
    · simp only [V]
      rw [(F 1).periodic i t, hV'.periodic i t]
    · refine hV'.smul_deriv_ne i t m ?_
      rw [hdd, ← map_smul, e]
      simp only [V, hL, hinv]
  obtain ⟨K, hK⟩ := exists_isFramedBy (F 0) hV
  have hmap : ∀ p u, tangentMap (𝓡 3) (𝓡 3) Ξ (spaceVec p u) =
      spaceVec (h p) (fderiv ℝ h p u) := by
    intro p u
    have e : tangentMap (𝓡 3) (𝓡 3) h (⟨p, u⟩ : TangentBundle (𝓡 3) E3) =
        ⟨h p, fderiv ℝ h p u⟩ := Bundle.TotalSpace.ext rfl (heq_of_eq (by
      show mfderiv (𝓡 3) (𝓡 3) h p u = _
      rw [mfderiv_eq_fderiv]
      rfl))
    rw [spaceVec, ← tangentMap_comp_at _ (Ξ.mdifferentiable (by simp) _)
        (Knot.contMDiff_stereoInv.mdifferentiableAt (by simp)),
      show ⇑Ξ ∘ Knot.stereoInv = Knot.stereoInv ∘ ⇑h from funext fun x => by
        rw [Function.comp_apply, Function.comp_apply, hΞx, hh],
      tangentMap_comp_at _ (Knot.contMDiff_stereoInv.mdifferentiableAt (by simp))
        (h.mdifferentiable (by simp) _), e]
    rfl
  refine ⟨Ξ, V, K, hΞ, hV, hK, ?_, ?_⟩
  · rw [hK.tangents_eq, hK'.tangents_eq]
    ext v
    constructor
    · rintro ⟨_, ⟨i, t, l, hl, rfl⟩, rfl⟩
      exact ⟨i, t, l, hl, by rw [hmap, map_smul, ← hdd, hL]⟩
    · rintro ⟨i, t, l, hl, rfl⟩
      exact ⟨_, ⟨i, t, l, hl, rfl⟩, by rw [hmap, map_smul, ← hdd, hL]⟩
  · rw [hK.framing_eq, hK'.framing_eq]
    ext v
    constructor
    · rintro ⟨_, ⟨i, t, rfl⟩, rfl⟩
      exact ⟨i, t, by simp only [hmap, V, hL, hinv]⟩
    · rintro ⟨i, t, rfl⟩
      exact ⟨_, ⟨i, t, rfl⟩, by simp only [hmap, V, hL, hinv]⟩

/-- The links of the sphere framed over links of space avoid the pole. -/
private theorem IsFramedBy.carrier_subset {K : SphereLink} {L : Knot.Link 𝓘(ℝ, E3) E3 n}
    {V : Fin n → ℝ → E3} (h : IsFramedBy K L V) : K.carrier ⊆ {Knot.spherePole}ᶜ := by
  rw [h.carrier_eq]
  rintro _ ⟨i, t, rfl⟩ e
  exact Knot.stereoInv_ne_pole (L i t) (by simpa [Knot.spherePole] using congrArg Subtype.val e)

namespace Theory

variable {R : Type w} [CommRing R] {N : ℕ} {A : Theory.{v} R N}

/-- **One crossing.**  If the framings of one side of a crossing in standard form are ignored,
those of the other side are. -/
theorem IgnoresFraming.of_crossingLifts (hsign : ∀ T, A.ActsBySigns T)
    (hnz : ∀ T, ∃ p, ∃ x : A.space T p, x ≠ 0)
    (hfwd : ∀ (M T : SphereLink) (E : Diagram (fun _ : Unit => M) T), A.ActsBySigns T →
      A.IgnoresFraming M →
      (∀ p ∈ T.carrier, ∀ q ∈ T.carrier,
        (q : E4) ∈ connectedComponentIn E.surface.carrier (p : E4) →
          q ∈ connectedComponentIn T.carrier p) →
      (∃ d v, A.evaluate E d v ≠ 0) → A.IgnoresFraming T)
    (hchange : ∀ {q : Slice → S3} {K K' : SphereLink}, SphereLink.IsCrossingChange q K K' →
      range q ⊆ {Knot.spherePole}ᶜ → K.carrier ⊆ {Knot.spherePole}ᶜ →
      K'.carrier ⊆ {Knot.spherePole}ᶜ → A.IgnoresFraming K → A.IgnoresFraming K')
    {L₀ L₁ : Knot.Link 𝓘(ℝ, E3) E3 n} {Q : Slice → E3} {i j : Fin n} {s t ε : ℝ} {a b : E3}
    (hε : 0 < ε) (hε' : ε ≤ 1 / 2) (hQ : ContDiff ℝ ∞ Q) (hinj : Function.Injective Q)
    (himm : ∀ p, Function.Injective (fderiv ℝ Q p))
    (hwin : ∀ p q : ℝ, |p| ≤ 2 * ε → |q| ≤ 2 * ε → ¬ SameParam i j (s + p) (t + q))
    (h₀ : Winding.IsCrossingLift L₀ Q 0 i j s t ε a b)
    (h₁ : Winding.IsCrossingLift L₁ Q (25 / 4) i j s t ε a b)
    (hagree : ∀ k u, (L₀ k u ∈ range Q ↔ L₁ k u ∈ range Q) ∧
      (L₀ k u ∉ range Q → L₁ k =ᶠ[𝓝 u] L₀ k))
    (hL₀ : ∀ V K, IsFramingField L₀ V → IsFramedBy K L₀ V → A.IgnoresFraming K)
    {V : Fin n → ℝ → E3} {K : SphereLink} (hV : IsFramingField L₁ V) (hK : IsFramedBy K L₁ V) :
    A.IgnoresFraming K := by
  let P : (Fin n → ℝ → E3) → Prop := fun W =>
    (∀ M, IsFramedBy M L₁ W → A.IgnoresFraming M) → A.IgnoresFraming K
  have hP : ∀ W W', IsFramingField L₁ W → IsFramingField L₁ W' →
      (∀ k u, ∀ σ ∈ Icc (0 : ℝ) 1, ∀ m : ℝ,
        m • deriv (L₁ k) u ≠ (1 - σ) • W k u + σ • W' k u) → P W → P W' := by
    intro W W' hW hW' hseg hPW hall
    refine hPW fun M hM => ?_
    obtain ⟨M', hM'⟩ := exists_isFramedBy L₁ hW'
    refine IgnoresFraming.of_segments hsign hnz hfwd hW' hW hM' hM (fun k u σ hσ m => ?_)
      (hall M' hM')
    have := hseg k u (1 - σ) ⟨by linarith [hσ.2], by linarith [hσ.1]⟩ m
    rwa [sub_sub_cancel, add_comm] at this
  have hεπ : 2 * ε < Real.pi := by linarith [Real.two_le_pi]
  obtain ⟨V₁, hV₁, hP₁, hi, -⟩ := hV.exists_eq_on_window hP (fun h => h K hK) i s hε hεπ
    h₁.graph_indep
  obtain ⟨V₂, hV₂, hP₂, hj, hout⟩ := hV₁.exists_eq_on_window hP hP₁ j t hε hεπ h₁.axis_indep
  have hi₂ : ∀ p, |p| < ε → V₂ i (s + p) = b := fun p hp => by
    rw [hout i (s + p) fun ⟨p', hp', hS⟩ => hwin p p' (by linarith) hp'.le hS, hi p hp.le]
  have hj₂ : ∀ p, |p| < ε → V₂ j (t + p) = a := fun p hp => hj p hp.le
  have hagree' : ∀ k u, (L₁ k u ∈ range Q ↔ L₀ k u ∈ range Q) ∧
      (L₁ k u ∉ range Q → L₀ k =ᶠ[𝓝 u] L₁ k) := fun k u =>
    ⟨(hagree k u).1.symm, fun h => ((hagree k u).2 (mt (hagree k u).1.1 h)).symm⟩
  have hW₀ : IsFramingField L₀ V₂ := hV₂.of_crossingLifts h₀ hε hagree' hi₂ hj₂
  refine hP₂ fun M hM => ?_
  obtain ⟨M₀, hM₀⟩ := exists_isFramedBy L₀ hW₀
  refine hchange (isCrossingChange_of_crossingLifts hM₀ hM hW₀ h₀ h₁ hε hQ hinj himm hagree
    hi₂ hj₂) ?_ hM₀.carrier_subset hM.carrier_subset (hL₀ V₂ M₀ hW₀ hM₀)
  rintro _ ⟨p, rfl⟩ e
  exact Knot.stereoInv_ne_pole (Q p) (by simpa [Knot.spherePole] using congrArg Subtype.val e)

/-- **The reduction to unlinks.**  An algebra ignores all framings if its cylinders act by signs,
none of its spaces vanishes, it has the forward rule, it ignores the framings of unlinks and
ignored framings pass along crossing changes off the pole. -/
theorem ignoresFraming_of_crossingChanges (hsign : ∀ T, A.ActsBySigns T)
    (hnz : ∀ T, ∃ p, ∃ x : A.space T p, x ≠ 0)
    (hfwd : ∀ (M T : SphereLink) (E : Diagram (fun _ : Unit => M) T), A.ActsBySigns T →
      A.IgnoresFraming M →
      (∀ p ∈ T.carrier, ∀ q ∈ T.carrier,
        (q : E4) ∈ connectedComponentIn E.surface.carrier (p : E4) →
          q ∈ connectedComponentIn T.carrier p) →
      (∃ d v, A.evaluate E d v ≠ 0) → A.IgnoresFraming T)
    (hchange : ∀ {q : Slice → S3} {K K' : SphereLink}, SphereLink.IsCrossingChange q K K' →
      range q ⊆ {Knot.spherePole}ᶜ → K.carrier ⊆ {Knot.spherePole}ᶜ →
      K'.carrier ⊆ {Knot.spherePole}ᶜ → A.IgnoresFraming K → A.IgnoresFraming K')
    (hbase : ∀ {n : ℕ} {V : Fin n → ℝ → E3} {K : SphereLink},
      IsFramingField (Knot.unlink n) V → IsFramedBy K (Knot.unlink n) V → A.IgnoresFraming K)
    (K : SphereLink) : A.IgnoresFraming K := by
  obtain ⟨g, K₁, n, L, V, hg, hKK₁, hV, hK₁⟩ := exists_isotopic_isFramedBy K
  rw [ignoresFraming_iff_of_isMappedTo hg hKK₁]
  refine Knot.crossingChange_induction
    (P := fun L => ∀ V K, IsFramingField L V → IsFramedBy K L V → A.IgnoresFraming K)
    (fun L L' hiso hL V' K' hV' hK' => ?_) (fun V K hV hK => hbase hV hK) (fun D x hx => ?_)
    L V K₁ hV hK₁
  · obtain ⟨g, V, M, hg, hV, hM, hMK'⟩ := exists_isMappedTo_of_isotopic hiso hV' hK'
    exact (hL V M hV hM).of_isMappedTo hg hMK'
  · obtain ⟨L₀, L₁, Q, i, j, s, t, ε, a, b, hε, hε', hQ, hinj, himm, hwin, hp₀, hp₁, h₀, h₁,
        hagree⟩ := Winding.exists_crossingLifts (D.switch {x})
      ((D.crossings_switch {x}).symm ▸ hx)
    rw [D.switch_switch_self] at hp₁
    exact ⟨L₁, L₀, hp₁, hp₀, fun hP V K hV hK =>
      IgnoresFraming.of_crossingLifts hsign hnz hfwd hchange hε hε' hQ hinj himm hwin h₀ h₁ hagree
        hP hV hK⟩

end Theory

end Lasagna

end
