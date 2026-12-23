/-
Bordisms turned round behind the hyperplane.
-/
import Canon.Lemmas.Bordism.Higher.ColouredBoundary.CutDomain
import Canon.Lemmas.Bordism.Higher.ColouredBoundary.PlaneTurn

/-!
# Turning bordisms round behind a hyperplane

A set in `ℝ^(r+1) × ℝ^d × |Δ^l|_e` that is a product to the left of a hyperplane is pulled back
along a map that turns the left half-space round. If the set has equations like a family of
bordisms, then so has its preimage.

## Main definition and result

* `HigherBord.turned`: the preimage.
* `HigherBord.hasEquationAt_turned`: its equations and tangent spaces.
-/

open Set Function AdditionalLemmas.PBordSegal
open scoped ContDiff Topology

noncomputable section

namespace HigherBord

variable {r n d l : ℕ} {k : Fin d → ℕ}

/-- The functions `P` and `Q` are the centre and the radius of the first interval of a family. -/
structure IntSimplex.IsCentre {k : ℕ} (J : IntSimplex k l) (P Q : (Fin (l + 1) → ℝ) → ℝ) :
    Prop where
  contDiff_fst : ContDiff ℝ ∞ P
  contDiff_snd : ContDiff ℝ ∞ Q
  pos : ∀ s, 0 < Q s
  a_eq : ∀ s : ExtSimplex l, J.a 0 s = P s.1 - Q s.1
  b_eq : ∀ s : ExtSimplex l, J.b 0 s = P s.1 + Q s.1

/-- The first interval of a family has a smooth centre and a smooth positive radius, also outside
the extended simplex. -/
theorem IntSimplex.exists_isCentre {k : ℕ} (J : IntSimplex k l) : ∃ P Q, J.IsCentre P Q := by
  obtain ⟨A, hA, hAa⟩ := J.smooth_a 0
  obtain ⟨B, hB, hBb⟩ := J.smooth_b 0
  let ρ : (Fin (l + 1) → ℝ) → Fin (l + 1) → ℝ := fun s => s + (1 - ∑ i, s i) • Pi.single 0 1
  have hρ : ContDiff ℝ ∞ ρ := contDiff_id.add ((contDiff_const.sub
    (ContDiff.sum fun i _ => contDiff_apply ℝ ℝ i)).smul contDiff_const)
  have hρ1 (s : Fin (l + 1) → ℝ) : ∑ i, ρ s i = 1 := by
    simp [ρ, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hρs (s : ExtSimplex l) : ρ s.1 = s.1 := by
    simp [ρ, ExtSimplex.sum_eq_one]
  refine ⟨fun s => (A (ρ s) + B (ρ s)) / 2, fun s => (B (ρ s) - A (ρ s)) / 2,
    ((hA.comp hρ).add (hB.comp hρ)).div_const 2, ((hB.comp hρ).sub (hA.comp hρ)).div_const 2,
    fun s => ?_, fun s => ?_, fun s => ?_⟩
  · have h := J.lt 0 ⟨ρ s, hρ1 s⟩
    rw [← hAa, ← hBb] at h
    exact half_pos (sub_pos.2 h)
  · simp only [hρs, hAa, hBb]
    ring
  · simp only [hρs, hAa, hBb]
    ring

/-- The map of the ambient space that turns the half-space round: the first coordinate of `ℝ^r` and
the box coordinate `i₀` move as the map `Φ` of the plane says. The box coordinate is measured from
the centre `P` of an interval, in units of its radius `Q`. -/
def turnAmbient (i₀ : Fin d) (Φ : ℝ × ℝ → ℝ × ℝ) (P Q : (Fin (l + 1) → ℝ) → ℝ)
    (e : Ambient (r + 1) d l) : Ambient (r + 1) d l :=
  (update e.1 0 (Φ (e.1 0, (e.2.1 i₀ - P e.2.2) / Q e.2.2)).1,
    update e.2.1 i₀ (P e.2.2 + Q e.2.2 * (Φ (e.1 0, (e.2.1 i₀ - P e.2.2) / Q e.2.2)).2), e.2.2)

/-- A coordinate is changed by adding a multiple of a basis vector. -/
theorem update_eq_add_smul {ι : Type*} [DecidableEq ι] (v : ι → ℝ) (i : ι) (a : ℝ) :
    update v i a = v + (a - v i) • Pi.single i 1 := by
  ext j
  rcases eq_or_ne j i with rfl | h
  · simp
  · simp [h]

variable {i₀ : Fin d} {Φ : ℝ × ℝ → ℝ × ℝ} {P Q : (Fin (l + 1) → ℝ) → ℝ}

/-- The map of the ambient space is smooth. -/
theorem contDiff_turnAmbient (hΦ : ContDiff ℝ ∞ Φ) (hP : ContDiff ℝ ∞ P) (hQ : ContDiff ℝ ∞ Q)
    (hQ0 : ∀ s, 0 < Q s) : ContDiff ℝ ∞ (turnAmbient (r := r) i₀ Φ P Q) := by
  have h1 : ContDiff ℝ ∞ fun e : Ambient (r + 1) d l => Φ (e.1 0, (e.2.1 i₀ - P e.2.2) / Q e.2.2) :=
    hΦ.comp (((contDiff_apply ℝ ℝ 0).comp contDiff_fst).prodMk
      ((((contDiff_apply ℝ ℝ i₀).comp (contDiff_fst.comp contDiff_snd)).sub
        (hP.comp (contDiff_snd.comp contDiff_snd))).div (hQ.comp (contDiff_snd.comp contDiff_snd))
          fun e => (hQ0 _).ne'))
  obtain ⟨Z, hZ⟩ : ∃ Z : Ambient (r + 1) d l → ℝ × ℝ, Z = fun e =>
    Φ (e.1 0, (e.2.1 i₀ - P e.2.2) / Q e.2.2) := ⟨_, rfl⟩
  rw [← hZ] at h1
  have h2 : turnAmbient i₀ Φ P Q = fun e : Ambient (r + 1) d l =>
      (e.1 + ((Z e).1 - e.1 0) • Pi.single 0 1,
        e.2.1 + (P e.2.2 + Q e.2.2 * (Z e).2 - e.2.1 i₀) • Pi.single i₀ 1, e.2.2) := by
    simp only [hZ, ← update_eq_add_smul]
    rfl
  rw [h2]
  fun_prop

/-- The derivative of the map of the ambient space. -/
theorem fderiv_turnAmbient (hΦ : ContDiff ℝ ∞ Φ) (hP : ContDiff ℝ ∞ P) (hQ : ContDiff ℝ ∞ Q)
    (hQ0 : ∀ s, 0 < Q s) (x e : Ambient (r + 1) d l) {w : ℝ}
    (hw : (x.2.1 i₀ - P x.2.2) / Q x.2.2 = w) {L : ℝ × ℝ}
    (hL : fderiv ℝ Φ (x.1 0, w) (e.1 0, (e.2.1 i₀ - fderiv ℝ P x.2.2 e.2.2 -
      w * fderiv ℝ Q x.2.2 e.2.2) / Q x.2.2) = L) :
    fderiv ℝ (turnAmbient i₀ Φ P Q) x e = (update e.1 0 L.1,
      update e.2.1 i₀ (fderiv ℝ P x.2.2 e.2.2 + (fderiv ℝ Q x.2.2 e.2.2 * (Φ (x.1 0, w)).2 +
        Q x.2.2 * L.2)), e.2.2) := by
  have hline : HasDerivAt (fun t : ℝ => x + t • e) e 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const e |>.const_add x
  have h0 : x + (0 : ℝ) • e = x := by simp
  have h : HasDerivAt (fun t : ℝ => turnAmbient i₀ Φ P Q (x + t • e))
      (fderiv ℝ (turnAmbient i₀ Φ P Q) x e) 0 := by
    have h := ((contDiff_turnAmbient (r := r) (i₀ := i₀) hΦ hP hQ hQ0).differentiable (by simp)
      x).hasFDerivAt
    exact h.comp_hasDerivAt_of_eq (f := fun t : ℝ => x + t • e) (0 : ℝ) hline h0.symm
  refine h.unique ?_
  -- the components along the line
  have h1 : HasDerivAt (fun t : ℝ => (x + t • e).1) e.1 0 := hline.fst
  have h2 : HasDerivAt (fun t : ℝ => (x + t • e).2.1) e.2.1 0 := hline.snd.fst
  have h3 : HasDerivAt (fun t : ℝ => (x + t • e).2.2) e.2.2 0 := hline.snd.snd
  have hP' : HasDerivAt (fun t : ℝ => P (x + t • e).2.2) (fderiv ℝ P x.2.2 e.2.2) 0 :=
    (hP.differentiable (by simp) x.2.2).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) h3 (by simp)
  have hQ' : HasDerivAt (fun t : ℝ => Q (x + t • e).2.2) (fderiv ℝ Q x.2.2 e.2.2) 0 :=
    (hQ.differentiable (by simp) x.2.2).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) h3 (by simp)
  have hW : HasDerivAt (fun t : ℝ => ((x + t • e).2.1 i₀ - P (x + t • e).2.2) / Q (x + t • e).2.2)
      ((e.2.1 i₀ - fderiv ℝ P x.2.2 e.2.2 - w * fderiv ℝ Q x.2.2 e.2.2) / Q x.2.2) 0 := by
    refine (((hasDerivAt_pi.1 h2 i₀).sub hP').div hQ' (hQ0 _).ne').congr_deriv ?_
    have h4 := (hQ0 x.2.2).ne'
    simp only [Pi.sub_apply, h0, ← hw]
    field_simp
  have hZ : HasDerivAt (fun t : ℝ => Φ ((x + t • e).1 0,
      ((x + t • e).2.1 i₀ - P (x + t • e).2.2) / Q (x + t • e).2.2)) L 0 :=
    ((hΦ.differentiable (by simp) (x.1 0, w)).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ)
      (HasDerivAt.prodMk (hasDerivAt_pi.1 h1 0) hW) (by rw [h0, hw])).congr_deriv hL
  have hu {ι : Type} [Fintype ι] [DecidableEq ι] {v : ℝ → ι → ℝ} {v' : ι → ℝ} {a : ℝ → ℝ} {a' : ℝ}
      (i : ι) (hv : HasDerivAt v v' 0) (ha : HasDerivAt a a' 0) :
      HasDerivAt (fun t => update (v t) i (a t)) (update v' i a') 0 := by
    simp only [update_eq_add_smul]
    exact hv.add ((ha.sub (hasDerivAt_pi.1 hv i)).smul_const _)
  refine HasDerivAt.prodMk (hu 0 h1 hZ.fst) (HasDerivAt.prodMk (hu i₀ h2 ?_) h3)
  refine (hP'.add (hQ'.mul hZ.snd)).congr_deriv ?_
  rw [h0, hw]

/-- The map of the total space that turns the half-space round. -/
def turnTotal (i₀ : Fin d) (Φ : ℝ × ℝ → ℝ × ℝ) (P Q : (Fin (l + 1) → ℝ) → ℝ)
    (x : Total (r + 1) d l) : Total (r + 1) d l :=
  (update x.1 0 (Φ (x.1 0, (x.2.1 i₀ - P x.2.2.1) / Q x.2.2.1)).1, update x.2.1 i₀ (P x.2.2.1 +
    Q x.2.2.1 * (Φ (x.1 0, (x.2.1 i₀ - P x.2.2.1) / Q x.2.2.1)).2), x.2.2)

/-- The part over the boxes of the preimage of a family under the turn. -/
def turned (I : ∀ i, IntSimplex (k i) l) (i₀ : Fin d) (Φ : ℝ × ℝ → ℝ × ℝ)
    (P Q : (Fin (l + 1) → ℝ) → ℝ) (M : Set (Total (r + 1) d l)) : Set (Total (r + 1) d l) :=
  {x | x.2 ∈ boxFamily I ∧ turnTotal i₀ Φ P Q x ∈ M}

/-- The turn of the ambient space cuts out the turned family. -/
theorem image_turned (I : ∀ i, IntSimplex (k i) l) {W : Set (Ambient (r + 1) d l)}
    (hW : ∀ x : Total (r + 1) d l, x.toAmbient ∈ W ↔ x.2 ∈ boxFamily I)
    (M : Set (Total (r + 1) d l)) : Total.toAmbient '' turned I i₀ Φ P Q M =
      turnAmbient i₀ Φ P Q ⁻¹' (Total.toAmbient '' M) ∩ W := by
  refine Set.ext fun e => ⟨?_, ?_⟩
  · rintro ⟨x, ⟨hxI, hxM⟩, rfl⟩
    exact ⟨⟨_, hxM, rfl⟩, (hW x).2 hxI⟩
  · rintro ⟨⟨y, hy, hye⟩, he⟩
    have h1 : y.2.2.1 = e.2.2 := congrArg (fun z => z.2.2) hye
    have h2 : Total.toAmbient (e.1, e.2.1, y.2.2) = e := Prod.ext rfl (Prod.ext rfl h1)
    refine ⟨(e.1, e.2.1, y.2.2), ⟨(hW _).1 (h2 ▸ he), ?_⟩, h2⟩
    have h3 : turnTotal i₀ Φ P Q (e.1, e.2.1, y.2.2) = y := Total.toAmbient_injective <| by
      rw [hye, ← h2]
      rfl
    exact h3 ▸ hy

/-- Below the height `ε` of the first coordinate of `ℝ^(r+1)` the set is a product with a half-line:
it has a **collar**. -/
def HasCollar (ε : ℝ) (M : Set (Total (r + 1) d l)) : Prop :=
  ∀ x ∈ M, x.1 0 < ε → ∀ a < ε, (update x.1 0 a, x.2) ∈ M

/-- In the collar the first coordinate direction is tangent to the set. -/
theorem HasCollar.mem_tangentSpace {ε : ℝ} {M : Set (Total (r + 1) d l)} (h : HasCollar ε M)
    {y : Total (r + 1) d l} (hy : y ∈ M) (hyε : y.1 0 < ε) :
    ((Pi.single 0 1, 0, 0) : Ambient (r + 1) d l) ∈
      tangentSpace (Total.toAmbient '' M) y.toAmbient := by
  have h1 : HasDerivAt (fun t : ℝ => y.toAmbient + t • ((Pi.single 0 1, 0, 0) :
      Ambient (r + 1) d l)) (Pi.single 0 1, 0, 0) 0 :=
    (((hasDerivAt_id (0 : ℝ)).smul_const _).const_add y.toAmbient).congr_deriv (one_smul _ _)
  refine mem_tangentSpace_of_hasDerivAt h1 (by simp) ?_
  have h2 : ∀ᶠ t in 𝓝 (0 : ℝ), y.1 0 + t < ε :=
    (isOpen_lt (by fun_prop) continuous_const).mem_nhds (by simpa using hyε)
  filter_upwards [h2] with t ht
  refine ⟨_, h y hy hyε _ ht, ?_⟩
  refine Prod.ext ?_ (Prod.ext (by simp [Total.toAmbient]) (by simp [Total.toAmbient]))
  simp [Total.toAmbient, update_eq_add_smul]

variable {ε : ℝ} {n : ℕ} {I : ∀ i, IntSimplex (k i) l} {M : Set (Total (r + 1) d l)}

/-- **The turned set has equations like the set**, and its tangent spaces are the preimages of
those of the set. -/
theorem hasEquationAt_turned (hi₀ : ∀ i, i ≤ i₀) (hΦ : IsPlaneTurn ε Φ)
    (hPQ : (I i₀).IsCentre P Q) (hM : HasCollar ε M) {x : Total (r + 1) d l}
    (hx : x ∈ turned I i₀ Φ P Q M) (h : HasEquationAt n
      ((boxDomain I).dirs (turnTotal i₀ Φ P Q x).2) M (turnTotal i₀ Φ P Q x)) :
    HasEquationAt n ((boxDomain I).dirs x.2) (turned I i₀ Φ P Q M) x ∧
      tangentSpace (Total.toAmbient '' turned I i₀ Φ P Q M) x.toAmbient =
        (tangentSpace (Total.toAmbient '' M) (turnTotal i₀ Φ P Q x).toAmbient).comap
          (fderiv ℝ (turnAmbient i₀ Φ P Q) x.toAmbient : Ambient (r + 1) d l →ₗ[ℝ] _) := by
  obtain ⟨c, F, hc, hF, hsum, hdir⟩ := h
  obtain ⟨W, hW, hWK⟩ := exists_isOpen_ambient_box (r + 1) I
  obtain ⟨hP, hQ, hQ0, ha, hb⟩ := hPQ
  have hΨ := contDiff_turnAmbient (r := r) (i₀ := i₀) hΦ.contDiff hP hQ hQ0
  set y := turnTotal i₀ Φ P Q x with hy
  have hxy : turnAmbient i₀ Φ P Q x.toAmbient = y.toAmbient := rfl
  set w := (x.2.1 i₀ - P x.2.2.1) / Q x.2.2.1 with hw
  set L := fderiv ℝ Φ (x.1 0, w) with hL
  have hFΨ (e : Ambient (r + 1) d l) : fderiv ℝ (F ∘ turnAmbient i₀ Φ P Q) x.toAmbient e =
      fderiv ℝ F y.toAmbient (fderiv ℝ (turnAmbient i₀ Φ P Q) x.toAmbient e) := by
    rw [fderiv_comp _ (hF.1.differentiable (by simp) _) (hΨ.differentiable (by simp) _), hxy]
    rfl
  -- vectors with a given image
  let s := x.2.2.1
  have hy0 : y.1 0 = (Φ (x.1 0, w)).1 := update_self (0 : Fin (r + 1)) _ x.1
  have hyi : y.2.1 i₀ = P s + Q s * (Φ (x.1 0, w)).2 := update_self i₀ _ x.2.1
  let C (v : Fin (l + 1) → ℝ) : ℝ := fderiv ℝ P s v + fderiv ℝ Q s v * (Φ (x.1 0, w)).2
  let N (v : Fin (l + 1) → ℝ) : ℝ := fderiv ℝ P s v + w * fderiv ℝ Q s v
  have hlift (z : ℝ × ℝ) (e : Ambient (r + 1) d l) :
      fderiv ℝ (turnAmbient i₀ Φ P Q) x.toAmbient
        (update e.1 0 z.1, update e.2.1 i₀ (N e.2.2 + Q s * z.2), e.2.2) =
      (update e.1 0 (L z).1, update e.2.1 i₀ (C e.2.2 + Q s * (L z).2), e.2.2) := by
    rw [fderiv_turnAmbient hΦ.contDiff hP hQ hQ0 x.toAmbient _ (w := w) (L := L z) rfl]
    · simp only [update_idem, C, add_assoc]
      rfl
    · refine congrArg L (Prod.ext (update_self (0 : Fin (r + 1)) z.1 e.1) ?_)
      have h1 := (hQ0 s).ne'
      simp only [update_self, N]
      change (fderiv ℝ P s e.2.2 + w * fderiv ℝ Q s e.2.2 + Q s * z.2 - fderiv ℝ P s e.2.2 -
        w * fderiv ℝ Q s e.2.2) / Q s = z.2
      field_simp
      ring
  have hLz (z : ℝ × ℝ) : L z = z.1 • L (1, 0) + z.2 • L (0, 1) := by
    rw [← map_smul, ← map_smul, ← map_add]
    congr 1
    ext <;> simp
  have hLs := (hΦ.bijective (x.1 0, w)).2
  have hys (e : Ambient (r + 1) d l) : ∃ z : ℝ × ℝ, L z = (e.1 0, (e.2.1 i₀ - C e.2.2) / Q s) ∧
      fderiv ℝ (turnAmbient i₀ Φ P Q) x.toAmbient
        (update e.1 0 z.1, update e.2.1 i₀ (N e.2.2 + Q s * z.2), e.2.2) = e := by
    obtain ⟨z, hz⟩ := hLs (e.1 0, (e.2.1 i₀ - C e.2.2) / Q s)
    refine ⟨z, hz, ?_⟩
    have h1 := (hQ0 s).ne'
    rw [hlift, hz]
    refine Prod.ext (update_eq_self ..) (Prod.ext ?_ rfl)
    rw [show C e.2.2 + Q s * ((e.2.1 i₀ - C e.2.2) / Q s) = e.2.1 i₀ by field_simp; ring]
    exact update_eq_self ..
  have hF' : IsLocalEquation (Total.toAmbient '' turned I i₀ Φ P Q M) x.toAmbient
      (F ∘ turnAmbient i₀ Φ P Q) := by
    refine ⟨hF.1.comp hΨ, fun u => ?_, ?_⟩
    · obtain ⟨e, rfl⟩ := hF.2.1 u
      obtain ⟨z, -, hz⟩ := hys e
      exact ⟨_, (hFΨ _).trans (congrArg _ hz)⟩
    · obtain ⟨U, hU, hxU, hMU⟩ := hF.2.2
      refine ⟨turnAmbient i₀ Φ P Q ⁻¹' U ∩ W, (hU.preimage hΨ.continuous).inter hW,
        ⟨hxU, (hWK x).2 hx.1⟩, ?_⟩
      ext e
      have h := Set.ext_iff.1 hMU (turnAmbient i₀ Φ P Q e)
      simp only [image_turned _ hWK, mem_inter_iff, mem_preimage, mem_singleton_iff,
        Function.comp_apply] at h ⊢
      tauto
  refine ⟨⟨c, _, hc, hF', fun e he => ?_, fun t v hv => ?_⟩, ?_⟩
  · rw [hFΨ] at he
    have h1 := hsum _ he
    rwa [fderiv_turnAmbient hΦ.contDiff hP hQ hQ0 x.toAmbient e rfl rfl] at h1
  · have hs := (hQ0 s).ne'
    obtain ⟨b, hb'⟩ : ∃ b, N v + Q s * b = t i₀ := ⟨(t i₀ - N v) / Q s, by field_simp; ring⟩
    -- before the coordinate that turns nothing changes
    have hcut (j : Fin d) (hj : j ∈ (boxDomain I).dirs x.2) (hne : j ≠ i₀) :
        j ∈ (boxDomain I).dirs y.2 := by
      obtain ⟨j', hj, h⟩ := hj
      have h1 : j' ≠ i₀ := fun h => hne ((hi₀ j).antisymm (h ▸ hj))
      refine ⟨j', hj, ?_⟩
      rwa [show y.2.1 j' = x.2.1 j' from update_of_ne h1 ..]
    rcases hΦ.moves (x.1 0, w) with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · obtain ⟨e, he, rfl, het⟩ := hdir t v hv
      let z : ℝ × ℝ := (((e.2.1 i₀ - C e.2.2) / Q s - b * (L (0, 1)).2) / (L (1, 0)).2, b)
      have hz : C e.2.2 + Q s * (L z).2 = e.2.1 i₀ := by
        have h3 : (L z).2 = (e.2.1 i₀ - C e.2.2) / Q s := by
          rw [hLz]
          change _ / (L (1, 0)).2 * (L (1, 0)).2 + b * (L (0, 1)).2 = _
          rw [div_mul_cancel₀ _ h1, sub_add_cancel]
        rw [h3]
        field_simp
        ring
      refine ⟨(update e.1 0 z.1, update e.2.1 i₀ (N e.2.2 + Q s * z.2), e.2.2), ?_, rfl,
        fun j hj => ?_⟩
      · rw [hFΨ, hlift, hz, update_eq_self, show ((update e.1 0 (L z).1, e.2.1, e.2.2) :
          Ambient (r + 1) d l) = e + ((L z).1 - e.1 0) • (Pi.single 0 1, 0, 0) by
            simp [update_eq_add_smul, Prod.ext_iff], map_add, he, map_smul,
          show fderiv ℝ F y.toAmbient (Pi.single 0 1, 0, 0) = 0 from tangentSpace_le_ker hF
            (hM.mem_tangentSpace hx.2 (hy0.trans_lt h2)), smul_zero, add_zero]
      · rcases eq_or_ne j i₀ with rfl | hne
        · exact (update_self ..).trans hb'
        · exact (update_of_ne hne ..).trans (het j (hcut j hj hne))
    · have h1' : (L (1, 0)).2 = 0 := h1
      have h3 : (L (0, 1)).2 ≠ 0 := fun h3 => by
        obtain ⟨z, hz⟩ := hLs (0, 1)
        have h4 := congrArg Prod.snd (hz.symm.trans (hLz z))
        simp [h1', h3] at h4
      obtain ⟨e, he, rfl, het⟩ := hdir (update t i₀ (C v + Q s * (b * (L (0, 1)).2))) v hv
      obtain ⟨z, hz, hze⟩ := hys e
      refine ⟨_, (hFΨ _).trans ((congrArg _ hze).trans he), rfl, fun j hj => ?_⟩
      rcases eq_or_ne j i₀ with rfl | hne
      · have h4 : j ∈ (boxDomain I).dirs y.2 := by
          obtain ⟨j', hj, hj'⟩ := hj
          refine ⟨j', hj, ?_⟩
          rcases eq_or_ne j' j with rfl | h4
          · rcases h2 with h2 | h2
            · rwa [hyi, h2, show P s + Q s * (x.1 0, w).2 = x.2.1 j' by
                change P s + Q s * ((x.2.1 j' - P s) / Q s) = _; field_simp; ring]
            · refine mem_iUnion.2 ⟨0, ?_⟩
              rw [hyi, ha, hb]
              have h5 := abs_le.1 h2
              change P s - Q s ≤ P s + Q s * _ ∧ _ ≤ P s + Q s
              constructor <;> nlinarith [hQ0 s, h5.1, h5.2]
          · rwa [show y.2.1 j' = x.2.1 j' from update_of_ne h4 ..]
        have h5 := (het j h4).trans (update_self ..)
        have h6 : z.2 = b := by
          have h7 := congrArg Prod.snd ((hLz z).symm.trans hz)
          rw [h5] at h7
          simp only [Prod.snd_add, Prod.smul_snd, h1', smul_eq_mul, mul_zero, zero_add,
            add_sub_cancel_left, mul_div_cancel_left₀ _ hs] at h7
          exact mul_right_cancel₀ h3 h7
        exact (update_self ..).trans (h6 ▸ hb')
      · exact (update_of_ne hne ..).trans ((het j (hcut j hj hne)).trans (update_of_ne hne ..))
  · rw [tangentSpace_eq_ker hF' ⟨x, hx, rfl⟩, tangentSpace_eq_ker hF ⟨y, hx.2, rfl⟩]
    exact Submodule.ext fun e => Eq.congr (hFΨ e) rfl

end HigherBord
