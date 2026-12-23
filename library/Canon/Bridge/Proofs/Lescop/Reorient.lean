import Canon.Bridge.Proofs.Lescop.Exponents
import Canon.Bridge.Proofs.Lescop.LinkZeta
import Canon.Other.Proofs.Knot.Link.Sublink
import Canon.Other.Proofs.Lemmas.Knot.Wirtinger.AngleHomSurjective
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Reverse
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.SignRoute.AuxiliaryLink

/-!
# The Alexander–Conway function and `ζ` when components are reversed

Reversing components inverts their variables and multiplies the Alexander–Conway function by one
sign for each: up to sign by the change of meridians, and with the sign by Torres' relation, first
for links with a component linking all others and then for every link with an auxiliary knot.
Hence Lescop's `ζ` does not depend on the directions of the components.

## Main results

* `Canon.Link.IsAlexanderConwayFunction.apply_reverseComponents`
* `Canon.Link.HasZeta.reverseComponents`
-/

noncomputable section

open Complex AddMonoidAlgebra Filter Topology

namespace Canon

/-- The sign of each component under a reversal. -/
def reversedSign {ι : Type*} (r : ι → Bool) (i : ι) : ℤ := if r i then -1 else 1

/-- The change of exponents under a reversal. -/
private def reversalExponent {ι : Type*} (r : ι → Bool) : (ι → ℚ) →+ (ι → ℚ) :=
  AddMonoidHom.mk' (fun v i => (reversedSign r i : ℚ) * v i)
    fun _ _ => funext fun _ => mul_add _ _ _

variable {m : ℕ} {r : Fin m → Bool}

/-- The signs of the components under a reversal, as complex numbers. -/
abbrev reversalFactor {ι : Type*} (r : ι → Bool) : ι → ℂ := fun i => (reversedSign r i : ℂ)

lemma reversedSign_mul_self {ι : Type*} (r : ι → Bool) (i : ι) :
    reversedSign r i * reversedSign r i = 1 := by
  unfold reversedSign; split <;> norm_num

private lemma reversal_involutive (u : Fin m → ℂ) :
    reversalFactor r * (reversalFactor r * u) = u := by
  funext i
  simp only [Pi.mul_apply, reversalFactor]
  rw [← mul_assoc, ← Int.cast_mul, reversedSign_mul_self, Int.cast_one, one_mul]

private lemma exp_sub_exp_neg_reversal (i : Fin m) (z : ℂ) :
    exp ((reversedSign r i : ℂ) * z) - exp (-((reversedSign r i : ℂ) * z)) =
      (reversedSign r i : ℂ) * (exp z - exp (-z)) := by
  unfold reversedSign; split <;> simp

private lemma exp_ne_exp_neg_reversal {u : Fin m → ℂ} {i : Fin m}
    (h : exp (u i) ≠ exp (-u i)) :
    exp ((reversalFactor r * u) i) ≠ exp (-(reversalFactor r * u) i) := by
  simp only [Pi.mul_apply, reversalFactor]
  unfold reversedSign; split
  · simpa using h.symm
  · simpa using h

/-- The factor of the denominator under a reversal. -/
private def denominatorSign (r : Fin m → Bool) : ℤ := if m = 1 then ∏ i, reversedSign r i else 1

private lemma denominatorSign_mul_self (r : Fin m → Bool) :
    denominatorSign r * denominatorSign r = 1 := by
  unfold denominatorSign
  split
  · rw [← Finset.prod_mul_distrib]; exact Finset.prod_eq_one fun i _ => reversedSign_mul_self r i
  · rfl

private lemma squaresHom_mapDomain_reversal (p : AddMonoidAlgebra ℤ (Fin m → ℚ)) (u : Fin m → ℂ) :
    squaresHom u (mapDomain (reversalExponent r) p) = squaresHom (reversalFactor r * u) p := by
  suffices (squaresHom u).comp (mapDomainRingHom ℤ (reversalExponent r)) =
    squaresHom (reversalFactor r * u) from DFunLike.congr_fun this p
  refine AddMonoidAlgebra.ringHom_ext (fun a => ?_) fun v => ?_
  · simp [squaresHom]
  · simp only [RingHom.comp_apply, mapDomainRingHom_apply, mapDomain_single, squaresHom_single]
    congr 2
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [reversalExponent]
    ring

private lemma alexanderConwayValue_reversal (p : AddMonoidAlgebra ℤ (Fin m → ℚ)) (c : ℤ)
    (u : Fin m → ℂ) :
    alexanderConwayValue (c • mapDomain (reversalExponent r) p) (reversalFactor r * u) =
      ((c * denominatorSign r : ℤ) : ℂ) * alexanderConwayValue p u := by
  have hs : (denominatorSign r : ℂ) * (denominatorSign r : ℂ) = 1 := by
    exact_mod_cast denominatorSign_mul_self r
  have hd : (if m = 1 then ∏ j, (exp ((reversalFactor r * u) j) - exp (-(reversalFactor r * u) j))
        else 1 : ℂ) =
      (denominatorSign r : ℂ) * (if m = 1 then ∏ j, (exp (u j) - exp (-u j)) else 1) := by
    unfold denominatorSign
    split
    · simp only [Pi.mul_apply, exp_sub_exp_neg_reversal, Finset.prod_mul_distrib, Int.cast_prod]
    · simp
  rw [alexanderConwayValue, alexanderConwayValue, ← squaresHom_apply, ← squaresHom_apply,
    map_zsmul, squaresHom_mapDomain_reversal, reversal_involutive, hd, zsmul_eq_mul,
    div_mul_eq_div_div, inv_eq_of_mul_eq_one_right hs |>.symm, div_inv_eq_mul]
  push_cast
  ring

/-- Where no variable is a square root of one, the value vanishes only with the sum over the
terms. -/
private lemma alexanderConwayValue_ne_zero_iff (p : AddMonoidAlgebra ℤ (Fin m → ℚ))
    {u : Fin m → ℂ} (hu : ∀ j, exp (u j) ≠ exp (-u j)) :
    alexanderConwayValue p u ≠ 0 ↔ squaresHom u p ≠ 0 := by
  rw [alexanderConwayValue, ← squaresHom_apply, Ne, div_eq_zero_iff, or_iff_left]
  split
  · exact Finset.prod_ne_zero_iff.2 fun j _ => sub_ne_zero.2 (hu j)
  · exact one_ne_zero

private lemma isOpen_generic (p : AddMonoidAlgebra ℤ (Fin m → ℚ)) :
    IsOpen {u : Fin m → ℂ | (∀ j, exp (u j) ≠ exp (-u j)) ∧ squaresHom u p ≠ 0} := by
  refine IsOpen.inter ?_ ?_
  · show IsOpen {u : Fin m → ℂ | ∀ j, exp (u j) ≠ exp (-u j)}
    rw [show {u : Fin m → ℂ | ∀ j, exp (u j) ≠ exp (-u j)} =
      ⋂ j, {u | exp (u j) ≠ exp (-u j)} by ext; simp]
    exact isOpen_iInter_of_finite fun j => isOpen_ne_fun (by fun_prop) (by fun_prop)
  · refine isOpen_ne_fun ?_ continuous_const
    simp only [squaresHom_apply, Finsupp.sum]
    fun_prop

/-- A value that does not vanish somewhere is non-zero at a generic point at which a linear form
with a non-zero coefficient is generic. -/
private lemma exists_generic_ne_zero (p : AddMonoidAlgebra ℤ (Fin m → ℚ))
    (h : ∃ u : Fin m → ℂ, (∀ j, exp (u j) ≠ exp (-u j)) ∧ alexanderConwayValue p u ≠ 0)
    (lk : Fin m → ℤ) {a : Fin m} (ha : lk a ≠ 0) :
    ∃ u : Fin m → ℂ, (∀ j, exp (u j) ≠ exp (-u j)) ∧ alexanderConwayValue p u ≠ 0 ∧
      exp (∑ i, (lk i : ℂ) * u i) - exp (-∑ i, (lk i : ℂ) * u i) ≠ 0 := by
  classical
  obtain ⟨u, hu, hne⟩ := h
  rw [alexanderConwayValue_ne_zero_iff p hu] at hne
  let v : ℝ → Fin m → ℂ := fun t => u + Pi.single a (t : ℂ)
  have hv : Tendsto v (𝓝[≠] 0) (𝓝 u) := by
    refine ((Continuous.tendsto' ?_ 0 u (by simp [v])).mono_left nhdsWithin_le_nhds)
    exact continuous_const.add ((continuous_single a).comp continuous_ofReal)
  have h₁ := hv.eventually ((isOpen_generic p).mem_nhds ⟨hu, hne⟩)
  set Λ : ℂ := ∑ i, (lk i : ℂ) * u i
  have hΛ : ∀ t : ℝ, ∑ i, (lk i : ℂ) * v t i = Λ + (lk a : ℂ) * t := fun t => by
    simp [v, Λ, mul_add, Finset.sum_add_distrib, Pi.single_apply, mul_ite]
  have h₂ : ∀ᶠ t : ℝ in 𝓝[≠] 0, exp (2 * (Λ + (lk a : ℂ) * (t : ℂ))) ≠ 1 := by
    by_cases he : exp (2 * Λ) = 1
    · refine eventually_nhdsWithin_of_forall fun t ht e => ht ?_
      rw [mul_add, exp_add, he, one_mul, ← ofReal_intCast, ← ofReal_ofNat, ← ofReal_mul,
        ← ofReal_mul, ← ofReal_exp, ofReal_eq_one, Real.exp_eq_one_iff] at e
      simpa [ha] using e
    · have hc : ContinuousAt (fun t : ℝ => exp (2 * (Λ + (lk a : ℂ) * t))) 0 := by fun_prop
      exact (hc.eventually_ne (by simpa using he)).filter_mono nhdsWithin_le_nhds
  obtain ⟨t, ⟨hg, hn⟩, ht⟩ := (h₁.and h₂).exists
  refine ⟨v t, hg, (alexanderConwayValue_ne_zero_iff p hg).2 hn, ?_⟩
  rw [hΛ, sub_ne_zero]
  intro e
  rw [two_mul, exp_add] at ht
  nth_rw 1 [e] at ht
  rw [← exp_add, neg_add_cancel, exp_zero] at ht
  exact ht rfl

/-- The groups of two equal complements are the same. -/
private lemma exists_mulEquiv_of_eq {X : Type*} [TopologicalSpace X] {A A' : Set X} (h : A = A')
    (a : A) (a' : A') (ha : (a : X) = a') :
    ∃ e : FundamentalGroup A a ≃* FundamentalGroup A' a',
      ∀ (q : Path a a) (q' : Path a' a'), (∀ t, (q t : X) = q' t) →
        e (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk q)) =
          FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk q') := by
  subst h
  obtain rfl := Subtype.ext ha
  refine ⟨.refl _, fun q q' hq => ?_⟩
  rw [show q = q' from Path.ext (funext fun t => Subtype.ext (hq t))]
  rfl

private lemma linkingNumber_comp_cond {α β : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hd : AreDisjointLoops α β) (b : Bool)
    (hd' : AreDisjointLoops α fun t => if b then β (-t) else β t) :
    linkingNumber hd' = (if b then -1 else 1) * linkingNumber hd := by
  cases b
  · simp
  · simp only [if_true, neg_one_mul]
    exact linkingNumber_comp_neg_right hd

namespace Link

variable {L M : Link}

/-- Reversing components multiplies the linking number of two of them by one sign for each. -/
lemma linkingNumber_reverseComponents_eq (M : Link) (r : Fin M.numComponents → Bool)
    {i k : Fin M.numComponents} (h : i ≠ k) :
    (M.reverseComponents r).linkingNumber h =
      reversedSign r i * reversedSign r k * M.linkingNumber h := by
  have D := M.areDisjointLoops h
  have D₁ : AreDisjointLoops (M.curve k) fun t => if r i then M.curve i (-t) else M.curve i t := by
    cases r i
    · exact D.symm
    · exact D.symm.comp_neg_right
  have D₂ : AreDisjointLoops (fun t => if r i then M.curve i (-t) else M.curve i t)
      fun t => if r k then M.curve k (-t) else M.curve k t :=
    (M.reverseComponents r).areDisjointLoops h
  calc (M.reverseComponents r).linkingNumber h = Canon.linkingNumber D₂ := rfl
    _ = _ := by
      rw [linkingNumber_comp_cond D₁.symm (r k) D₂, Canon.linkingNumber_comm D₁,
        linkingNumber_comp_cond D.symm (r i) D₁, Canon.linkingNumber_comm D]
      simp only [reversedSign, Link.linkingNumber]
      ring

/-- Reversing components inverts their variables in the symmetrised polynomial. -/
private lemma IsSymmetrisedAlexanderPolynomial.reverseComponents
    {p : AddMonoidAlgebra ℤ (Fin M.numComponents → ℚ)} (hp : M.IsSymmetrisedAlexanderPolynomial p)
    (r : Fin M.numComponents → Bool) :
    (M.reverseComponents r).IsSymmetrisedAlexanderPolynomial
      (mapDomain (reversalExponent r) p) := by
  obtain ⟨x, φ, hφ, hp⟩ := hp
  have himg : (M.reverseComponents r).image = M.image := image_reverseComponents_eq r
  have hsph : (M.reverseComponents r).sphereImage = M.sphereImage := by
    simp only [Link.sphereImage, himg]
  have hcompl : (M.reverseComponents r).complement = M.complement := by
    simp only [Link.complement, himg]
  let x' : ↥(M.reverseComponents r).complement := ⟨x, hcompl.symm.subset x.2⟩
  obtain ⟨ψ, hψ⟩ := (M.reverseComponents r).exists_isLinkingHom x'
  obtain ⟨e, he⟩ := exists_mulEquiv_of_eq (congrArg (·ᶜ) hsph).symm (M.complementMap x)
    ((M.reverseComponents r).complementMap x') rfl
  let α : (Fin M.numComponents → ℤ) ≃+ (Fin M.numComponents → ℤ) :=
    { toFun := fun v i => reversedSign r i * v i
      invFun := fun v i => reversedSign r i * v i
      left_inv := fun v => funext fun i => by
        show reversedSign r i * (reversedSign r i * v i) = v i
        rw [← mul_assoc, reversedSign_mul_self, one_mul]
      right_inv := fun v => funext fun i => by
        show reversedSign r i * (reversedSign r i * v i) = v i
        rw [← mul_assoc, reversedSign_mul_self, one_mul]
      map_add' := fun _ _ => funext fun _ => mul_add _ _ _ }
  refine ⟨x', ψ, hψ,
    hp.map_exponents (ψ := ψ) e α ?_ (fun g => ?_) (reversalExponent r) fun v => ?_⟩
  · intro v
    obtain rfl := hφ.unique M (M.isLinkingHom_angleHom x)
    obtain ⟨γ, hγ⟩ := M.exists_angleHom_eq x v.toAdd
    exact ⟨_, Multiplicative.toAdd.injective hγ⟩
  · obtain ⟨γ, hγ, q, hq, rfl⟩ := M.exists_contDiff_loop_class x g
    let q' : Path x' x' :=
      { toFun := fun t => ⟨q t, hcompl.symm.subset (q t).2⟩
        continuous_toFun :=
          (continuous_subtype_val.comp q.continuous).subtype_mk _
        source' := Subtype.ext (congrArg Subtype.val q.source :)
        target' := Subtype.ext (congrArg Subtype.val q.target :) }
    have hclass := he (q.map M.complementMap.continuous)
      (q'.map (M.reverseComponents r).complementMap.continuous) fun t => rfl
    have hγ' : ∀ i, AreDisjointLoops γ ((M.reverseComponents r).curve i) := fun i => by
      show AreDisjointLoops γ fun t => if r i then M.curve i (-t) else M.curve i t
      cases r i
      · exact hγ i
      · exact (hγ i).comp_neg_right
    funext i
    show (ψ (e (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
      (q.map M.complementMap.continuous))))).toAdd i = reversedSign r i * _
    rw [hclass, hφ γ hγ q hq i]
    exact (hψ γ hγ' q' hq i).trans (linkingNumber_comp_cond (hγ i) (r i) (hγ' i))
  · funext i
    exact (Int.cast_mul (α := ℚ) _ _).symm

namespace IsAlexanderConwayFunction

/-- The functions of a link and of its reversal agree up to one sign, which is known for a
knot. -/
private lemma exists_sign_reverseComponents {r : Fin M.numComponents → Bool}
    {f f' : (Fin M.numComponents → ℂ) → ℂ} (hf : M.IsAlexanderConwayFunction f)
    (hf' : (M.reverseComponents r).IsAlexanderConwayFunction f') :
    ∃ σ : ℂ, (M.numComponents = 1 → σ = ∏ i, (reversedSign r i : ℂ)) ∧
      ∀ u, f' (reversalFactor r * u) = σ * f u := by
  obtain ⟨⟨-, p, hp, hsum, rfl⟩, -⟩ := hf
  obtain ⟨⟨-, p', hp', hsum', rfl⟩, -⟩ := hf'
  change AddMonoidAlgebra ℤ (Fin M.numComponents → ℚ) at p'
  obtain ⟨c, hc⟩ : ∃ c : ℤ, p' = c • mapDomain (reversalExponent r) p := by
    rcases (hp.reverseComponents r).eq_or_eq_neg hp' with e | e
    · exact ⟨1, by rw [one_zsmul]; exact e⟩
    · exact ⟨-1, by rw [neg_one_zsmul]; exact e⟩
  refine ⟨((c * denominatorSign r : ℤ) : ℂ), fun hm => ?_, fun u => ?_⟩
  · have h1 : ∀ q : AddMonoidAlgebra ℤ (Fin M.numComponents → ℚ),
        squaresHom (0 : Fin M.numComponents → ℂ) q = ((q.coeff.sum fun _ n => n : ℤ) : ℂ) :=
      fun q => by simp [squaresHom_apply, Finsupp.sum]
    have e := congrArg (squaresHom (0 : Fin M.numComponents → ℂ)) hc
    rw [map_zsmul, squaresHom_mapDomain_reversal, mul_zero, h1, h1, hsum hm,
      show (p'.coeff.sum fun _ n => n) = 1 from hsum' hm] at e
    have : c = 1 := by
      have : (1 : ℂ) = (c : ℂ) := by simpa using e
      exact_mod_cast this.symm
    simp [this, denominatorSign, hm]
  · rw [hc]; exact alexanderConwayValue_reversal p c u

/-- Torres' relation for a link and for its reversal. -/
private lemma torres_reversal {ι : Fin L.numComponents → Fin M.numComponents}
    (hι : Function.Injective ι) (K : Fin M.numComponents) (hK : ∀ j, j ≠ K ↔ j ∈ Set.range ι)
    (hcurve : ∀ i, M.curve (ι i) = L.curve i) {r : Fin M.numComponents → Bool}
    {f f' : (Fin M.numComponents → ℂ) → ℂ} {g g' : (Fin L.numComponents → ℂ) → ℂ}
    (hf : M.IsAlexanderConwayFunction f)
    (hf' : (M.reverseComponents r).IsAlexanderConwayFunction f')
    (hg : L.IsAlexanderConwayFunction g)
    (hg' : (L.reverseComponents (r ∘ ι)).IsAlexanderConwayFunction g')
    (w : Fin L.numComponents → ℂ) (hw : ∀ i, exp (w i) ≠ exp (-w i)) :
    ∃ (v : Fin M.numComponents → ℂ) (F : ℂ),
      F = exp (∑ i, (M.linkingNumber ((hK (ι i)).2 ⟨i, rfl⟩) : ℂ) * w i) -
        exp (-∑ i, (M.linkingNumber ((hK (ι i)).2 ⟨i, rfl⟩) : ℂ) * w i) ∧
      f v = F * g w ∧
      f' (reversalFactor r * v) = (reversedSign r K : ℂ) * F * g' (reversalFactor (r ∘ ι) * w) := by
  set v := Function.extend ι w (0 : Fin M.numComponents → ℂ) with hv
  have hvι : ∀ i, v (ι i) = w i := hι.extend_apply w (0 : Fin M.numComponents → ℂ)
  have hvK : v K = 0 :=
    Function.extend_apply' w (0 : Fin M.numComponents → ℂ) K fun h => (hK K).2 h rfl
  set lk : Fin L.numComponents → ℤ := fun i => M.linkingNumber ((hK (ι i)).2 ⟨i, rfl⟩)
  refine ⟨v, _, rfl, ?_, ?_⟩
  · rw [apply_of_component_one hg hf hι K hK hcurve lk (fun i hi => rfl) hvK
      fun i => by rw [hvι]; exact hw i, show v ∘ ι = w from funext hvι]
    simp only [hvι, lk]
  · have key := apply_of_component_one hg' hf' (ι := ι) hι K hK
      (fun (i : Fin L.numComponents) => by
        show (fun t => if r (ι i) then _ else _) = fun t => if r (ι i) then _ else _
        rw [hcurve])
      (fun i => reversedSign r (ι i) * reversedSign r K * lk i)
      (fun i hi => M.linkingNumber_reverseComponents_eq r hi)
      (v := reversalFactor r * v) (by simp [hvK])
      (fun (i : Fin L.numComponents) => exp_ne_exp_neg_reversal (r := r) (by rw [hvι]; exact hw i))
    have hsum : ∑ i, ((reversedSign r (ι i) * reversedSign r K * lk i : ℤ) : ℂ) *
        (reversalFactor r * v) (ι i) = (reversedSign r K : ℂ) * ∑ i, (lk i : ℂ) * w i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Pi.mul_apply, hvι, Int.cast_mul]
      have := congrArg (Int.cast : ℤ → ℂ) (reversedSign_mul_self r (ι i))
      rw [Int.cast_mul, Int.cast_one] at this
      linear_combination (reversedSign r K : ℂ) * (lk i : ℂ) * w i * this
    rw [key]
    erw [hsum, exp_sub_exp_neg_reversal (r := r)]
    congr 1
    refine congrArg g' (funext fun (i : Fin L.numComponents) => ?_)
    exact congrArg (fun z => ((reversedSign r (ι i) : ℤ) : ℂ) * z) (hvι i)

private lemma prod_reversedSign_eq {ι : Fin L.numComponents → Fin M.numComponents}
    (hι : Function.Injective ι) (K : Fin M.numComponents) (hK : ∀ j, j ≠ K ↔ j ∈ Set.range ι)
    (r : Fin M.numComponents → Bool) :
    ∏ j, (reversedSign r j : ℂ) =
      (reversedSign r K : ℂ) * ∏ i, (reversedSign (r ∘ ι) i : ℂ) := by
  classical
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ K),
    show Finset.univ.erase K = Finset.univ.map ⟨ι, hι⟩ by ext j; simp [hK], Finset.prod_map]
  rfl

/-- The sign of a link with a component that links all the others, by Torres' relation down to
that component. -/
private lemma sign_of_linking_ne_zero (n : ℕ) (N : Link) (hn : N.numComponents = n)
    (A : Fin N.numComponents) (hA : ∀ i (h : i ≠ A), N.linkingNumber h ≠ 0)
    (r : Fin N.numComponents → Bool) (f f' : (Fin N.numComponents → ℂ) → ℂ)
    (hf : N.IsAlexanderConwayFunction f)
    (hf' : (N.reverseComponents r).IsAlexanderConwayFunction f') :
    (∀ u, f' (reversalFactor r * u) = (∏ i, (reversedSign r i : ℂ)) * f u) ∧
      ∃ u, f u ≠ 0 := by
  induction n using Nat.strong_induction_on generalizing N with
  | _ n ih =>
  obtain ⟨σ, hσ1, hσ⟩ := exists_sign_reverseComponents hf hf'
  by_cases h1 : N.numComponents = 1
  · refine ⟨hσ1 h1 ▸ hσ, ?_⟩
    obtain ⟨⟨-, p, -, hsum, rfl⟩, -⟩ := hf
    have h0 : squaresHom (0 : Fin N.numComponents → ℂ) p ≠ 0 := by
      rw [squaresHom_apply, Finsupp.sum]
      simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, exp_zero, mul_one]
      have := hsum h1
      rw [Finsupp.sum] at this
      exact_mod_cast this.symm ▸ one_ne_zero
    have ho : IsOpen {u : Fin N.numComponents → ℂ | squaresHom u p ≠ 0} := by
      refine isOpen_ne_fun ?_ continuous_const
      simp only [squaresHom_apply, Finsupp.sum]
      fun_prop
    obtain ⟨u, hu, hg⟩ := (dense_exp_ne_exp_neg _).inter_open_nonempty _ ho ⟨0, h0⟩
    exact ⟨u, (alexanderConwayValue_ne_zero_iff p hg).2 hu⟩
  classical
  have h2 : Nontrivial (Fin N.numComponents) :=
    Fin.nontrivial_iff_two_le.2 (by have := hf.1.1; omega)
  obtain ⟨B, hB⟩ := exists_ne A
  set C : Finset (Fin N.numComponents) := Finset.univ.erase B with hC
  set ι : Fin (N.sublink C).numComponents → Fin N.numComponents :=
    fun i => C.orderEmbOfFin rfl i
  have hι : Function.Injective ι := (C.orderEmbOfFin rfl).injective
  have hK : ∀ j, j ≠ B ↔ j ∈ Set.range ι := fun j => by
    show _ ↔ j ∈ Set.range (C.orderEmbOfFin rfl)
    rw [Finset.range_orderEmbOfFin]
    simp [hC]
  obtain ⟨a, ha⟩ := (hK A).1 hB.symm
  have hpos : (N.sublink C).numComponents ≠ 0 := fun h => (a.cast h).elim0
  obtain ⟨g, hg⟩ := (N.sublink C).exists_isAlexanderConwayFunction hpos
  obtain ⟨g', hg'⟩ :=
    ((N.sublink C).reverseComponents (r ∘ ι)).exists_isAlexanderConwayFunction hpos
  have hlt : C.card < n := by
    rw [hC, Finset.card_erase_of_mem (Finset.mem_univ B), Finset.card_univ, Fintype.card_fin]
    have := hf.1.1
    omega
  have haux : ∀ x y (h : x ≠ y), y = A → N.linkingNumber h ≠ 0 := by
    rintro x _ h rfl
    exact hA x h
  obtain ⟨hgrel, u₀, hu₀⟩ := ih _ hlt (N.sublink C) rfl a
    (fun i h => haux (ι i) (ι a) (hι.ne h) ha) (r ∘ ι) g g' hg hg'
  obtain ⟨p, -, rfl⟩ : ∃ p, True ∧ g = alexanderConwayValue p := by
    obtain ⟨⟨-, p, -, -, e⟩, -⟩ := hg; exact ⟨p, trivial, e⟩
  have hlink : N.linkingNumber ((hK (ι a)).2 ⟨a, rfl⟩) ≠ 0 := by
    have := haux B (ι a) ((hK (ι a)).2 ⟨a, rfl⟩).symm ha
    rw [Link.linkingNumber, Canon.linkingNumber_comm] at this
    exact this
  obtain ⟨u₁, hu₁, hg₁⟩ : ∃ u, (∀ j, exp (u j) ≠ exp (-u j)) ∧ alexanderConwayValue p u ≠ 0 := by
    by_contra h
    push Not at h
    have hz : alexanderConwayValue p = alexanderConwayValue (0 : AddMonoidAlgebra ℤ _) :=
      alexanderConwayValue_eq_of_forall fun v hv => by rw [h v hv]; simp [alexanderConwayValue]
    exact hu₀ (by rw [hz]; simp [alexanderConwayValue])
  obtain ⟨w, hw, hgw, hF⟩ := exists_generic_ne_zero p ⟨u₁, hu₁, hg₁⟩
    (fun i => N.linkingNumber ((hK (ι i)).2 ⟨i, rfl⟩)) hlink
  obtain ⟨v, F, hFdef, hfv, hf'v⟩ := torres_reversal hι B hK (fun i => rfl) hf hf' hg hg' w hw
  have hne : f v ≠ 0 := by rw [hfv, hFdef]; exact mul_ne_zero hF hgw
  refine ⟨fun u => ?_, v, hne⟩
  rw [hσ, prod_reversedSign_eq hι B hK r]
  congr 1
  refine mul_right_cancel₀ hne ?_
  rw [← hσ, hf'v, hgrel, hfv]
  ring

/-- **Reversing components.** The Alexander–Conway function of the link with some components
reversed is, at the inverted variables of these components, that of the link times one sign for
each of them. -/
theorem apply_reverseComponents {r : Fin M.numComponents → Bool}
    {f f' : (Fin M.numComponents → ℂ) → ℂ} (hf : M.IsAlexanderConwayFunction f)
    (hf' : (M.reverseComponents r).IsAlexanderConwayFunction f') (u : Fin M.numComponents → ℂ) :
    f' (reversalFactor r * u) = (∏ i, (reversedSign r i : ℂ)) * f u := by
  classical
  obtain ⟨σ, -, hσ⟩ := exists_sign_reverseComponents hf hf'
  obtain ⟨p, rfl⟩ : ∃ p, f = alexanderConwayValue p := by
    obtain ⟨⟨-, p, -, -, e⟩, -⟩ := hf; exact ⟨p, e⟩
  rw [hσ]
  by_cases h0 : ∀ v, (∀ j, exp (v j) ≠ exp (-v j)) → alexanderConwayValue p v = 0
  · have hz : alexanderConwayValue p = alexanderConwayValue (0 : AddMonoidAlgebra ℤ _) :=
      alexanderConwayValue_eq_of_forall fun v hv => by rw [h0 v hv]; simp [alexanderConwayValue]
    rw [hz]; simp [alexanderConwayValue]
  push Not at h0
  congr 1
  -- an auxiliary knot linking every component once
  obtain ⟨L₁, hiso, hg₁⟩ := M.exists_isIsotopic_isGeneric
  obtain ⟨⟨M, φ, hφ⟩, rfl, -⟩ :=
    (L₁.blackboard hg₁.immersed).exists_isIsotopic_toLink_eq hiso.symm
  obtain ⟨U, hU, -, hlk⟩ := Link.exists_knot_linking_one ⟨M, φ, hφ⟩ ∅ Set.finite_empty
  have hlk' := hlk ⟨0, by omega⟩
  obtain ⟨N, hN, hcur, hlast⟩ := M.exists_snoc_component U.toLink ⟨0, by omega⟩
    fun i s t e => (hlk' i).choose.apply_ne t s e.symm
  set A : Fin N.numComponents := (Fin.last _).cast hN.symm
  set ι : Fin M.numComponents → Fin N.numComponents := fun i => i.castSucc.cast hN.symm
  have hι : Function.Injective ι := fun a b h => Fin.castSucc_injective _ (Fin.cast_injective _ h)
  have hK : ∀ j, j ≠ A ↔ j ∈ Set.range ι := fun j => by
    refine ⟨fun hj => ?_, ?_⟩
    · obtain ⟨i, hi⟩ | hl := Fin.eq_castSucc_or_eq_last (j.cast hN)
      · exact ⟨i, Fin.cast_injective hN (by simpa [ι] using hi.symm)⟩
      · exact absurd (Fin.cast_injective hN (by simpa [A] using hl)) hj
    · rintro ⟨i, rfl⟩ h
      exact i.castSucc_ne_last (Fin.cast_injective _ h)
  have hone : ∀ i (h : ι i ≠ A), N.linkingNumber h = 1 := fun i h => by
    obtain ⟨hd, h1⟩ := hlk' i
    rw [← linkingNumber_comm hd] at h1
    refine Eq.trans ?_ h1
    unfold Link.linkingNumber Canon.linkingNumber
    rw [show N.curve (ι i) = M.curve i from hcur i, show N.curve A = _ from hlast]
  let rN : Fin N.numComponents → Bool :=
    fun j => (Fin.lastCases false r : Fin (M.numComponents + 1) → Bool) (j.cast hN)
  have hrι : rN ∘ ι = r := funext fun i => by simp [rN, ι]
  have hrA : reversedSign rN A = 1 := by simp [reversedSign, rN, A]
  have hNpos : N.numComponents ≠ 0 := by omega
  obtain ⟨f₁, hf₁⟩ := N.exists_isAlexanderConwayFunction hNpos
  obtain ⟨f₁', hf₁'⟩ := (N.reverseComponents rN).exists_isAlexanderConwayFunction hNpos
  obtain ⟨hrel, -⟩ := sign_of_linking_ne_zero _ N rfl A (fun j h => by
    obtain ⟨i, rfl⟩ := (hK j).1 h
    rw [hone i h]; exact one_ne_zero) rN f₁ f₁' hf₁ hf₁'
  obtain ⟨w, hw, hfw, hF⟩ := exists_generic_ne_zero p h0
    (fun i => N.linkingNumber ((hK (ι i)).2 ⟨i, rfl⟩)) (a := ⟨0, Nat.pos_of_ne_zero hf.1.1⟩)
    (by rw [hone]; exact one_ne_zero)
  obtain ⟨v, F, hFdef, hfv, hf'v⟩ :=
    torres_reversal (L := M) hι A hK hcur hf₁ hf₁' hf (hrι.symm ▸ hf') w hw
  simp only [hrA, Int.cast_one, one_mul, hrι] at hf'v
  have hne : f₁ v ≠ 0 := by rw [hfv, hFdef]; exact mul_ne_zero hF hfw
  refine mul_right_cancel₀ hne ?_
  rw [show (∏ i, (reversedSign r i : ℂ)) = ∏ j, (reversedSign rN j : ℂ) by
      rw [prod_reversedSign_eq hι A hK rN, hrA, hrι, Int.cast_one, one_mul],
    ← hrel, hf'v, hσ, hfv]
  ring

end IsAlexanderConwayFunction

private lemma expCoeff_reversal (p : AddMonoidAlgebra ℤ (Fin m → ℚ)) (c : ℤ) (a : Fin m → ℕ) :
    Lescop.expCoeff (c • mapDomain (reversalExponent r) p) a =
      ((c * ∏ i, reversedSign r i ^ a i : ℤ) : ℚ) * Lescop.expCoeff p a := by
  simp only [Lescop.expCoeff]
  rw [coeff_smul, Finsupp.sum_smul_index (by simp), coeff_mapDomain,
    Finsupp.sum_mapDomain_index (by simp) (fun _ _ _ => by push_cast; ring), Finsupp.mul_sum]
  refine Finsupp.sum_congr fun v _ => ?_
  simp only [reversalExponent, AddMonoidHom.mk'_apply, mul_pow, mul_div_assoc,
    Finset.prod_mul_distrib]
  push_cast
  ring

/-- **Lescop's `ζ` does not see the directions of the components.** -/
theorem HasZeta.reverseComponents {z : ℚ} (h : M.HasZeta z)
    (r : Fin M.numComponents → Bool) : (M.reverseComponents r).HasZeta z := by
  obtain ⟨p, hp, rfl⟩ := h
  obtain ⟨f', hf'⟩ := (M.reverseComponents r).exists_isAlexanderConwayFunction hp.1.1
  set c : ℤ := (∏ i, reversedSign r i) * denominatorSign r
  have hval : f' = alexanderConwayValue (c • mapDomain (reversalExponent r) p) :=
    funext fun u => by
    rw [← reversal_involutive (r := r) u]
    refine (hp.apply_reverseComponents hf' _).trans ?_
    rw [alexanderConwayValue_reversal, mul_assoc, denominatorSign_mul_self, mul_one,
      Int.cast_prod]
  refine ⟨c • mapDomain (reversalExponent r) p, hval ▸ hf', ?_⟩
  show Lescop.linkZeta (Finset.univ : Finset (Fin M.numComponents)) p =
    Lescop.linkZeta (Finset.univ : Finset (Fin M.numComponents)) _
  simp only [Lescop.linkZeta, Finset.mem_univ, if_true, expCoeff_reversal, Finset.card_univ,
    Fintype.card_fin, c, denominatorSign]
  split
  · simp [sq, reversedSign_mul_self, ← Finset.prod_mul_distrib]
  · simp [← Finset.prod_mul_distrib, reversedSign_mul_self]

end Link

end Canon

end
