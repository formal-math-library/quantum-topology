/-
Walker's `Γ` of a presented knot from the surgery sum.
-/
import Canon.Bridge.Proofs.Lescop.Family
import Canon.Bridge.Proofs.Lescop.KnotExteriorLongitude
import Canon.Bridge.Proofs.Lescop.KnotExteriorMinor
import Canon.Bridge.Proofs.Lescop.KnotExteriorOrder
import Canon.Bridge.Proofs.Lescop.Twist
import Canon.Bridge.Proofs.Lescop.UnitSurgery
import Canon.Bridge.Proofs.Lescop.ZetaSphere
import Canon.Bridge.Proofs.Surgery.Linking
import Canon.Lemmas.Alexander.Multivariable
import Canon.Lemmas.Knot.MeridianConj
import Canon.Lemmas.Lescop.FamilyComap
import Canon.Lemmas.Lescop.KernelValue
import Canon.Lemmas.Lescop.LineExpansion

/-!
# `Γ` of a presented knot

The potential function of a link with the knot last, read on the line of the values of a
homomorphism of the knot group onto `ℤ` at the meridians, is a multiple of the Alexander
polynomial of the knot times brackets.  Its two lowest coefficients on this line, which the sum
of Lescop gives, determine `Γ`.

## Main results

* `Lescop.gamma_eq_of_presentation`.
-/

noncomputable section

open AddMonoidAlgebra
open scoped Manifold Matrix
open Metric Finset FundamentalGroup

namespace Lescop

private abbrev S3 := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

/-- A number as an exponent of one variable. -/
def constExponent : ℚ →+ (Fin 1 → ℚ) :=
  AddMonoidHom.mk' (fun q _ => q) fun _ _ => rfl

/-- The sums in one exponent as sums along a line. -/
def lineHom : AddMonoidAlgebra ℤ ℚ →+* AddMonoidAlgebra ℤ (Fin 1 → ℚ) :=
  mapDomainRingHom ℤ constExponent

/-- A Laurent polynomial as a sum along a line. -/
def laurentLine : AddMonoidAlgebra ℤ ℤ →+* AddMonoidAlgebra ℤ (Fin 1 → ℚ) :=
  mapDomainRingHom ℤ (constExponent.comp (Int.castAddHom ℚ))

theorem lineHom_lineBracket (r : ℚ) : lineHom (lineBracket r) = bracket fun _ => r := by
  rw [lineBracket, map_sub, lineHom, mapDomainRingHom_apply, mapDomainRingHom_apply,
    AddMonoidAlgebra.mapDomain_single, AddMonoidAlgebra.mapDomain_single, bracket]
  congr 2 <;> funext j <;> simp [constExponent] <;> ring

theorem lineHom_castHom (p : AddMonoidAlgebra ℤ ℤ) :
    lineHom (mapDomainRingHom ℤ (Int.castAddHom ℚ) p) = laurentLine p := by
  rw [laurentLine, mapDomainRingHom_comp]
  rfl

theorem laurentLine_single (a c : ℤ) :
    laurentLine (single a c) = single (fun _ => (a : ℚ)) c := by
  rw [laurentLine, mapDomainRingHom_apply, AddMonoidAlgebra.mapDomain_single]
  rfl

/-- A monomial less one is a bracket, up to a monomial. -/
theorem laurentLine_single_sub_one (b : ℤ) :
    laurentLine (single b 1 - 1) =
      single (fun _ => (b : ℚ) / 2) 1 * bracket (fun _ => (b : ℚ)) := by
  rw [map_sub, map_one, laurentLine_single, bracket, mul_sub, single_mul_single,
    single_mul_single, one_mul, AddMonoidAlgebra.one_def]
  congr 2 <;> funext j <;> simp <;> ring

/-- **The line identity.**  The minor identity of the order and that of the potential function
give the identity of `Γ`. -/
theorem exists_line_mul_bracket_eq {n : ℕ} {a : Fin (n + 1) → ℤ} {Δ D : AddMonoidAlgebra ℤ ℤ}
    {b : ℤ} (hb : b ≠ 0) {X den : AddMonoidAlgebra ℤ (Fin 1 → ℚ)}
    (hΔ : Associated ((∏ i : Fin n, (1 - single (-a i.castSucc) (1 : ℤ))) * Δ * (single (-b) 1 - 1))
      ((single 1 1 - 1) * D))
    {s : ℚ} {ε : ℤ} (hX : X * bracket (fun _ => (b : ℚ)) =
      ε • (lineHom (single s 1) * laurentLine D * den)) :
    ∃ (S : Fin 1 → ℚ) (c : ℤ), X * bracket (fun _ => 1) =
      single S c * laurentLine Δ * ((∏ i : Fin n, bracket fun _ => (a i.castSucc : ℚ)) * den) := by
  obtain ⟨U, hU⟩ := hΔ
  obtain ⟨t, ht⟩ : ∃ (t : AddMonoidAlgebra ℤ ℤ), ∃ z, ∃ c : ℤ,
      (U : AddMonoidAlgebra ℤ ℤ) = t ∧ t = single z c := by
    obtain ⟨z, h | h⟩ := AddMonoidAlgebra.int_isUnit_iff.1 U.isUnit
    · exact ⟨_, z, 1, h, rfl⟩
    · exact ⟨_, z, -1, h, rfl⟩
  obtain ⟨z, c, htU, rfl⟩ := ht
  rw [htU] at hU
  have h := congrArg laurentLine hU
  have hneg : ∀ m : ℤ, (bracket fun _ : Fin 1 => ((-m : ℤ) : ℚ)) =
      -bracket fun _ => (m : ℚ) := fun m => by
    rw [bracket, bracket, neg_sub]
    congr 2 <;> funext j <;> simp
  have hf : ∀ i : Fin n, laurentLine (1 - single (-a i.castSucc) (1 : ℤ)) =
      single (fun _ => -(a i.castSucc : ℚ) / 2) 1 * bracket (fun _ => (a i.castSucc : ℚ)) :=
    fun i => by
      rw [← neg_sub, map_neg, laurentLine_single_sub_one, hneg, mul_neg, neg_neg]
      push_cast
      rfl
  rw [map_mul, map_mul, map_mul, map_mul, map_prod, Finset.prod_congr rfl fun i _ => hf i,
    Finset.prod_mul_distrib, laurentLine_single_sub_one, laurentLine_single_sub_one, hneg,
    laurentLine_single] at h
  have hmono : ∀ F : Finset (Fin n), (∏ i ∈ F,
      (single (fun _ : Fin 1 => -(a i.castSucc : ℚ) / 2) 1 : AddMonoidAlgebra ℤ (Fin 1 → ℚ))) =
        single (∑ i ∈ F, fun _ : Fin 1 => -(a i.castSucc : ℚ) / 2) 1 := fun F => by
    induction F using Finset.induction_on with
    | empty => simp [AddMonoidAlgebra.one_def]
    | insert i F hi ih => rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, single_mul_single,
        one_mul]
  rw [hmono] at h
  set σ₁ := ∑ i : Fin n, fun _ : Fin 1 => -(a i.castSucc : ℚ) / 2
  set σ₂ : Fin 1 → ℚ := fun _ => (((-b : ℤ) : ℚ)) / 2
  set σ₀ : Fin 1 → ℚ := fun _ => ((1 : ℤ) : ℚ) / 2
  set B : AddMonoidAlgebra ℤ (Fin 1 → ℚ) := bracket fun _ => (b : ℚ)
  set P := ∏ i : Fin n, (bracket fun _ : Fin 1 => (a i.castSucc : ℚ))
  set B₁ : AddMonoidAlgebra ℤ (Fin 1 → ℚ) := bracket fun _ => ((1 : ℤ) : ℚ) with hB₁
  have hB1 : B₁ = bracket fun _ => (1 : ℚ) := by rw [hB₁, Int.cast_one]
  refine ⟨constExponent s + -σ₀ + σ₁ + σ₂ + (fun _ => (z : ℚ)), -(ε * c), ?_⟩
  have hB0 : B ≠ 0 := fun h0 => by
    rw [show B = _ - _ from rfl, sub_eq_zero] at h0
    have h1 := congrFun ((AddMonoidAlgebra.single_left_inj one_ne_zero).1 h0) 0
    simp only [Pi.smul_apply, Pi.neg_apply, smul_eq_mul] at h1
    exact hb (by exact_mod_cast (by linarith : (b : ℚ) = 0))
  refine mul_right_cancel₀ hB0 ?_
  rw [← hB1]
  calc X * B₁ * B = B₁ * (X * B) := by ring
    _ = (ε : AddMonoidAlgebra ℤ (Fin 1 → ℚ)) * lineHom (single s 1) *
        single (-σ₀) 1 * (single σ₀ 1 * B₁ * laurentLine D) * den := by
        rw [hX, zsmul_eq_mul]
        have h1 : single (-σ₀) (1 : ℤ) * single σ₀ 1 = (1 : AddMonoidAlgebra ℤ (Fin 1 → ℚ)) := by
          rw [single_mul_single, neg_add_cancel, one_mul, AddMonoidAlgebra.one_def]
        linear_combination (-(ε : AddMonoidAlgebra ℤ (Fin 1 → ℚ)) * lineHom (single s 1) * B₁ *
          laurentLine D * den) * h1
    _ = _ := by
        rw [← h]
        have h2 : (single (constExponent s + -σ₀ + σ₁ + σ₂ + fun _ => (z : ℚ)) (-(ε * c)) :
            AddMonoidAlgebra ℤ (Fin 1 → ℚ)) = -((ε : AddMonoidAlgebra ℤ (Fin 1 → ℚ)) *
              lineHom (single s 1) * single (-σ₀) 1 * single σ₁ 1 * single σ₂ 1 *
                single (fun _ => (z : ℚ)) c) := by
          rw [lineHom, mapDomainRingHom_apply, AddMonoidAlgebra.mapDomain_single,
            ← zsmul_eq_mul, smul_single, smul_eq_mul, mul_one, single_mul_single,
            single_mul_single, single_mul_single, single_mul_single, mul_one, mul_one, mul_one,
            ← single_neg]
        rw [h2]
        ring

variable {n : ℕ} {L : Knot.Link (𝓡 3) S3 (n + 1)} {T' : Knot.Tube L} {f : Fin (n + 1) → ℤ}
  {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {K : Knot.Link (𝓡 3) M 1} {T : Knot.Tube K}
  {ρ : FundamentalGroup L.complement (T'.basePoint (Fin.last n)) →*
    FundamentalGroup K.complement (T.basePoint 0)}

/-- The potential functions of the sublinks with the knot as `none`, and the line identity at the
values of a homomorphism at the meridians. -/
theorem exists_family_line
    (P : ∀ i : Fin n, Path (T'.basePoint i.castSucc) (T'.basePoint (Fin.last n)))
    (hρ : Function.Surjective ρ)
    (hker : ρ.ker = Subgroup.normalClosure (Set.range fun i : Fin n =>
      fundamentalGroupMulEquivOfPath (P i) (T'.parallelClass i.castSucc)))
    {φ : FundamentalGroup K.complement (T.basePoint 0) →* Multiplicative ℤ}
    (hφ : Function.Surjective φ) (a : Fin (n + 1) → ℤ) (ha0 : ∀ i, a i ≠ 0)
    (ha : ∀ i g, L.IsMeridian i g → φ (ρ g) = Multiplicative.ofAdd (a i))
    {ζ : Finset (Fin (n + 1)) → ℚ}
    (hζ : ∀ J : Finset (Fin (n + 1)), J.Nonempty →
      IsZeta (L.sublink (J.orderEmbOfFin rfl).toEmbedding) (ζ J))
    {Δ : AddMonoidAlgebra ℤ ℤ}
    (hΔ : Module.IsOrderB (AddMonoidAlgebra ℤ ℤ) (Alexander.MultiModule φ hφ) Δ) :
    ∃ F : PotentialFamily (consMatrix ((L.sublink Fin.castSuccEmb).linkingMatrix
        fun i => f i.castSucc) (lastLinking L) (f (Fin.last n))),
      (∀ J : Finset (Option (Fin n)), J.Nonempty →
        F.zeta J = ζ (J.map finSuccEquivLast.symm.toEmbedding)) ∧
      ∃ (S : Fin 1 → ℚ) (c : ℤ),
        mapDomain (lineExponent fun o => (a (finSuccEquivLast.symm o) : ℚ)) (F.poly univ) *
            bracket (fun _ => 1) =
          single S c * laurentLine Δ * ((∏ i : Fin n, bracket fun _ => (a i.castSucc : ℚ)) *
            if n + 1 = 1 then ∏ i, bracket (fun _ => (a i : ℚ)) else 1) := by
  classical
  obtain ⟨N, w, L₀, v, hv, g, hiso, hlab, hassoc⟩ :=
    exists_order_associated_minor T' ρ hρ P hker φ hφ a ha hΔ
  obtain ⟨F₀, hF₀⟩ := L₀.toPeriodOne.exists_potentialFamily
    (L.linkingMatrix f) fun i j hij =>
      (Knot.Link.linkingMatrix_apply_of_ne L f hij).trans ((hiso.sphereLinkingNumber_eq i j).trans
        (Knot.Link.sphereLinkingNumber_toSphere_eq_toPeriodOne L₀ hij))
  obtain ⟨F, hF⟩ := F₀.exists_comap finSuccEquivLast.symm.toEmbedding
    (consMatrix ((L.sublink Fin.castSuccEmb).linkingMatrix fun i => f i.castSucc)
      (lastLinking L) (f (Fin.last n))) fun i j _ => by
    rw [← linkingMatrix_submatrix_eq_consMatrix]
    rfl
  refine ⟨F, fun J hJ => ?_, ?_⟩
  · rw [PotentialFamily.zeta, hF, linkZeta_mapDomain_comp]
    exact ((existsUnique_isZeta _ hJ.map.card_pos).unique
      (isZeta_sublink_of_hasZeta hiso hJ.map (hF₀ _ hJ.map).2) (hζ _ hJ.map))
  obtain ⟨fc, hfc⟩ := L₀.toPeriodOne.exists_isAlexanderConwayFunction (Nat.succ_ne_zero n)
  obtain ⟨-, p, hp, -, rfl⟩ := hfc.1
  obtain ⟨s, hmin⟩ := hfc.exists_mapDomain_mul_eq_adjugate hlab a
  obtain ⟨σ, hσ⟩ : ∃ σ : ℤ, F₀.poly univ = σ • p := by
    rcases hp.eq_or_eq_neg (Canon.Link.IsSublinkNumerator.isSymmetrisedAlexanderPolynomial
      (hF₀ univ ⟨(0 : Fin (n + 1)), mem_univ _⟩).1) with h | h
    · exact ⟨1, h.trans (one_smul ℤ p).symm⟩
    · exact ⟨-1, h.trans (neg_one_smul ℤ p).symm⟩
  -- the sum along the line
  have hline : mapDomain (lineExponent fun o => (a (finSuccEquivLast.symm o) : ℚ)) (F.poly univ) =
      σ • lineHom (mapDomain (fun v => ∑ i, v i * (a i : ℚ)) p) := by
    rw [hF, map_univ_equiv]
    erw [hσ]
    show ((mapDomainRingHom ℤ (lineExponent _)).comp
      (mapDomainRingHom ℤ (compExponent finSuccEquivLast.symm.toEmbedding))) (σ • p) = _
    erw [map_zsmul]
    refine congrArg (σ • ·) ?_
    erw [mapDomainRingHom_apply, mapDomainRingHom_apply]
    simp only [lineHom, mapDomainRingHom_apply,
      AddMonoidAlgebra.mapDomain, AddMonoidAlgebra.coeff_ofCoeff, ← Finsupp.mapDomain_comp]
    refine congrArg (fun q => AddMonoidAlgebra.ofCoeff (Finsupp.mapDomain q p.coeff)) ?_
    funext v j
    exact finSuccEquivLast.symm.sum_comp fun i => v i * (a i : ℚ)
  rw [← det_castSucc_eq_adjugate] at hmin
  have h := congrArg lineHom hmin
  rw [map_mul, lineHom_lineBracket, map_zsmul, map_mul, map_mul, lineHom_castHom,
    apply_ite lineHom, map_one, map_prod] at h
  simp only [lineHom_lineBracket] at h
  obtain ⟨S, c, hS⟩ := exists_line_mul_bracket_eq (ha0 _) hassoc h
  refine ⟨S, σ * c, ?_⟩
  rw [hline, smul_mul_assoc]
  erw [hS]
  rw [← smul_mul_assoc, ← smul_mul_assoc, smul_single, smul_eq_mul]
  rfl

omit [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] in
/-- `Γ` from a family on the line of the kernel vector `(1, α)`. -/
theorem gamma_eq_of_family {e : Matrix (Fin n) (Fin n) ℤ} {l : Fin n → ℤ} {fK : ℤ}
    (F : PotentialFamily (consMatrix e l fK)) (he : e.IsSymm)
    (hD : e.det ≠ 0) {α : Fin n → ℚ} (hα : ∀ i, ∑ j, (e i j : ℚ) * α j = -(l i : ℚ))
    (hα0 : ∀ i, α i ≠ 0) {d : ℚ} (hd : d ≠ 0) {S : Fin 1 → ℚ} {c : ℤ} {Δ : AddMonoidAlgebra ℤ ℤ}
    (hline : mapDomain (lineExponent (d • fun o => Option.elim o 1 α)) (F.poly univ) *
        bracket (fun _ => 1) =
      single S c * mapDomain (fun t : ℤ => (t : ℚ) • fun _ => (1 : ℚ)) Δ *
        ((∏ i, bracket fun _ => d * α i) * if n = 0 then bracket (fun _ => d) else 1))
    {A : ℚ} (hA : formulaSum (consMatrix e l fK) F.zeta =
      A + ((fK : ℚ) + ∑ i, (l i : ℚ) * α i) *
          formulaSum e (fun J => F.zeta (J.map Function.Embedding.some)) -
        ((fK : ℚ) + ∑ i, (l i : ℚ) * α i) ^ 2 * (e.det : ℚ) / 24) :
    Casson.IsWalkerInvariant.gamma Δ = d ^ 2 * (2 * A / (e.det : ℚ) + 1 / 12) + 1 / 12 := by
  have hq := F.eval_qPoly_consMatrix he α hα rfl
  rw [hA, Fintype.card_fin] at hq
  rcases n with _ | m
  · have huniv : (univ : Finset (Option (Fin 0))) = {none} := rfl
    have h2 : MvPolynomial.eval (fun o => Option.elim o 1 α) (component 2 (F.poly univ)) =
        F.zeta {none} + 1 / 24 := by
      rw [huniv, F.component_two_poly none]
      simp
    have hz : F.zeta {none} =
        MvPolynomial.eval (fun o => Option.elim o 1 α) (F.qPoly univ) := by
      rw [huniv, PotentialFamily.qPoly, if_pos (card_singleton _), sum_singleton]
      simp
    have hlow : MvPolynomial.eval (fun o => Option.elim o 1 α) (component 0 (F.poly univ)) = 1 := by
      rw [huniv, F.component_zero_poly none, map_one]
    have h := gamma_eq_of_line (m := 0) (fun o => Option.elim o 1 α) hd
      (a := fun _ => d) (by simpa using hline) (by rw [hlow]; exact one_ne_zero)
      (eval_component_one_eq_zero _ (huniv ▸ F.symmetric none))
    rw [h, hlow, h2, hz, hq]
    simp
    ring
  · have hcard : (univ : Finset (Option (Fin (m + 1)))).card = m + 2 := by simp
    have hlow := F.eval_component_consMatrix he α hα
    rw [Fintype.card_fin, show m + 1 - 1 = m from rfl] at hlow
    have htop : F.qPoly univ = component (m + 2) (F.poly univ) := by
      rw [PotentialFamily.qPoly, hcard, if_neg (by omega)]
    have hmid : component (m + 1) (F.poly univ) = 0 := by
      have h := F.component_card_sub_one_eq_zero (J := univ) (by omega)
      rwa [hcard] at h
    have hP : (-1 : ℚ) ^ (m + 1) * (∏ i, α i) ≠ 0 :=
      mul_ne_zero (by simp) (Finset.prod_ne_zero_iff.2 fun i _ => hα0 i)
    have hDq : (e.det : ℚ) ≠ 0 := Int.cast_ne_zero.2 hD
    have hlow0 : MvPolynomial.eval (fun o => Option.elim o 1 α) (component m (F.poly univ)) ≠ 0 :=
      hlow ▸ mul_ne_zero hP hDq
    have h := gamma_eq_of_line (m := m) (fun o => Option.elim o 1 α) hd
      (a := fun i => d * α i) (by simpa using hline) hlow0 (by rw [hmid, map_zero])
    rw [htop] at hq
    rw [h, hlow, hq]
    simp only [mul_pow, ← Finset.mul_sum]
    have hPα : ∏ i, α i ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => hα0 i
    field_simp
    ring

variable (hT' : T'.PreservesOrientation (Manifold.sphereOrientation 3))
  (hf : ∀ i, (T'.corePair i).sphereLinkingNumber 0 1 = f i)
  (P : ∀ i : Fin n, Path (T'.basePoint i.castSucc) (T'.basePoint (Fin.last n)))
  (hρ : Function.Surjective ρ)
  (hμ : ρ (T'.meridianClass (Fin.last n)) = T.meridianClass 0)
  (hl : ρ (T'.parallelClass (Fin.last n)) = T.parallelClass 0)
  (hker : ρ.ker = Subgroup.normalClosure (Set.range fun i : Fin n =>
    fundamentalGroupMulEquivOfPath (P i) (T'.parallelClass i.castSucc)))

include hT' hf hρ hμ hl hker in
/-- **The slope of the longitude and `Γ` of a presented knot.**  Let `e` be the linking matrix of
the first `n` components and `l` their linking numbers with the last, let no entry of `e⁻¹ l`
vanish, and let `A` be the sum at the singular framing `l e⁻¹ l`.  For the rational longitude
`δ y` one has `y₁ / y₂ = l e⁻¹ l - f` and `Γ = (δ y₂) ^ 2 (2 A / det e + 1 / 12) + 1 / 12`. -/
theorem gamma_eq_of_presentation
    (hD : ((L.sublink Fin.castSuccEmb).linkingMatrix fun i => f i.castSucc).det ≠ 0)
    {ζ : Finset (Fin (n + 1)) → ℚ}
    (hζ : ∀ J : Finset (Fin (n + 1)), J.Nonempty →
      IsZeta (L.sublink (J.orderEmbOfFin rfl).toEmbedding) (ζ J))
    (hw0 : ∀ i, ((((L.sublink Fin.castSuccEmb).linkingMatrix fun i => f i.castSucc).map
      (Int.cast : ℤ → ℚ))⁻¹ *ᵥ fun i => (lastLinking L i : ℚ)) i ≠ 0) {x y : ℤ × ℤ} {δ : ℕ}
    (hxy : Casson.IsWalkerInvariant.IsLongitude (Casson.IsWalkerInvariant.torusClass T) x y δ)
    {φ : FundamentalGroup K.complement (T.basePoint 0) →* Multiplicative ℤ}
    (hφ : Function.Surjective φ) {Δ : AddMonoidAlgebra ℤ ℤ}
    (hΔ : Module.IsOrderB (AddMonoidAlgebra ℤ ℤ) (Alexander.MultiModule φ hφ) Δ) :
    y.2 ≠ 0 ∧ (y.1 : ℚ) / y.2 = lastLinkingForm L f - f (Fin.last n) ∧
      Casson.IsWalkerInvariant.gamma Δ = ((δ : ℚ) * y.2) ^ 2 * (2 * singularSum L f ζ /
        (((L.sublink Fin.castSuccEmb).linkingMatrix fun i => f i.castSucc).det : ℚ) + 1 / 12) +
          1 / 12 := by
  classical
  set e := (L.sublink Fin.castSuccEmb).linkingMatrix fun i => f i.castSucc
  set l := lastLinking L
  set fK := f (Fin.last n)
  set w := (e.map (Int.cast : ℤ → ℚ))⁻¹ *ᵥ fun i => (l i : ℚ)
  have hblock := linkingMatrix_castSucc L f
  have hcol : ∀ k : Fin n, L.linkingMatrix f k.castSucc (Fin.last n) = l k := fun k => by
    simpa [consMatrix] using
      congrFun (congrFun (linkingMatrix_submatrix_eq_consMatrix L f) (some k)) none
  have hD' : (e.map (Int.cast : ℤ → ℚ)).det ≠ 0 := fun h => hD <| by
    exact Int.cast_eq_zero.1 (((Int.castRingHom ℚ).map_det e).trans h)
  have hw : e.map (Int.cast : ℤ → ℚ) *ᵥ w = fun i => (l i : ℚ) := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hD'),
      Matrix.one_mulVec]
  have hD₀ : ((L.linkingMatrix f).submatrix Fin.castSucc Fin.castSucc).det ≠ 0 := by
    rw [hblock]; exact hD
  obtain ⟨hd0, hd⟩ := toAdd_meridians_of_presentation hT' hf P hρ hμ hker hD₀ hφ
  obtain ⟨hy, hyq, hδ⟩ := isLongitude_of_presentation hT' hf P hρ hμ hker hD₀ hl hφ hxy
  simp only [hblock, hcol] at hd hyq
  refine ⟨hy, hyq, ?_⟩
  set d := (φ (T.meridianClass 0)).toAdd with hddef
  set a : Fin (n + 1) → ℤ := Fin.lastCases d fun i =>
    (φ (ρ (fundamentalGroupMulEquivOfPath (P i) (T'.meridianClass i.castSucc)))).toAdd
  set α : Fin n → ℚ := fun i => -w i
  have ha : ∀ i, (a (Fin.castSucc i) : ℚ) = d * α i := fun i => by
    simp only [a, Fin.lastCases_castSucc, hd i, α]
    ring
  have hd' : (d : ℚ) ≠ 0 := Int.cast_ne_zero.2 hd0
  have ha0 : ∀ i, a i ≠ 0 := Fin.lastCases (by simpa [a] using hd0) fun i h => by
    have h1 := ha i
    rw [h, Int.cast_zero] at h1
    exact hw0 i (neg_eq_zero.1 ((mul_eq_zero.1 h1.symm).resolve_left hd'))
  have hmer : ∀ i g, L.IsMeridian i g → φ (ρ g) = Multiplicative.ofAdd (a i) := by
    intro i g hg
    obtain ⟨m, hm, hval⟩ : ∃ m, L.IsMeridian i m ∧ φ (ρ m) = Multiplicative.ofAdd (a i) := by
      induction i using Fin.lastCases with
      | last => exact ⟨_, ⟨T', hT', Path.refl _, rfl⟩, by
          rw [fundamentalGroupMulEquivOfPath_refl]; simp [a, d, hμ]⟩
      | cast i => exact ⟨_, ⟨T', hT', P i, rfl⟩, by simp [a]⟩
    obtain ⟨u, rfl⟩ := hm.exists_conj hg
    rw [map_mul, map_mul, map_inv, map_mul, map_mul, map_inv, mul_inv_cancel_comm, hval]
  obtain ⟨F, hFζ, S, c, hline⟩ := exists_family_line (f := f) P hρ hker hφ a ha0 hmer hζ hΔ
  have hα : ∀ i, ∑ j, (e i j : ℚ) * α j = -(l i : ℚ) := fun i => by
    have h := congrFun hw i
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply] at h
    simp [α, Finset.sum_neg_distrib, h]
  have hS1 : formulaSum (consMatrix e l fK) F.zeta =
      formulaSum (consMatrix e l fK) (fun J => ζ (J.map finSuccEquivLast.symm.toEmbedding)) :=
    Finset.sum_congr rfl fun J hJ => by rw [hFζ J (Finset.mem_filter.1 hJ).2]
  have hS2 : formulaSum e (fun J => F.zeta (J.map Function.Embedding.some)) =
      formulaSum e (fun J => ζ (J.map Fin.castSuccEmb)) :=
    Finset.sum_congr rfl fun J hJ => by
      beta_reduce
      rw [hFζ _ (Finset.mem_filter.1 hJ).2.map, Finset.map_map,
        show Function.Embedding.some.trans finSuccEquivLast.symm.toEmbedding = Fin.castSuccEmb from
          Function.Embedding.ext fun i => finSuccEquivLast_symm_some i]
  have hr : (fK : ℚ) + ∑ i, (l i : ℚ) * α i = fK - ∑ i, (l i : ℚ) * w i := by
    simp [α, sub_eq_add_neg, Finset.sum_neg_distrib]
  have hvec : (fun o => (a (finSuccEquivLast.symm o) : ℚ)) =
      (d : ℚ) • fun o => Option.elim o 1 α := by
    funext o
    rcases o with _ | i
    · simp [a]
    · show (a (finSuccEquivLast.symm (some i)) : ℚ) = (d : ℚ) * α i
      rw [finSuccEquivLast_symm_some]
      exact ha i
  rw [hvec, laurentLine, mapDomainRingHom_apply,
    show ⇑(constExponent.comp (Int.castAddHom ℚ)) = fun t : ℤ => (t : ℚ) • fun _ => (1 : ℚ) from
      funext fun t => funext fun _ => by simp [constExponent]] at hline
  have hd2 : ((δ : ℚ) * y.2) ^ 2 = (d : ℚ) ^ 2 := by
    have h : ((δ : ℤ) * y.2) ^ 2 = d ^ 2 := by
      rw [← Int.natAbs_sq ((δ : ℤ) * y.2), ← Int.natAbs_sq d, Int.natAbs_mul, Int.natAbs_natCast]
      exact_mod_cast congrArg (· ^ 2) hδ
    exact_mod_cast h
  rw [hd2]
  refine gamma_eq_of_family F (Knot.Link.linkingMatrix_isSymm _ _) hD hα
    (fun i => neg_ne_zero.2 (hw0 i))
    hd' (S := S) (c := c) ?_ ?_
  · simp only [ha] at hline
    convert hline using 4 <;> try simp
    obtain rfl : n = 0 := by omega
    rw [Fin.prod_univ_one, show (0 : Fin (0 + 1)) = Fin.last 0 from rfl]
    rw [show a (Fin.last 0) = d from Fin.lastCases_last]
  · rw [hS1, hS2, hr, singularSum, lastLinkingForm]
    simp only [dotProduct]
    ring

end Lescop

end
