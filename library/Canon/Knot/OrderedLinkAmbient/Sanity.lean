/-
Tests for ambient isotopy of ordered oriented links.
-/
import Canon.Knot.OrderedLinkAmbient
import Canon.Knot.LinkHomotopy.Sanity
import Canon.Lemmas.Topology.Isotopy
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Topology.Order.IntermediateValue

/-!
# Tests for ambient isotopy of ordered oriented links

The relation is an equivalence relation, a change of parameter does not leave a class, and an
ambient isotopic pair of links is link-homotopic.  For an embedded closed curve it is the relation
of a homeomorphism isotopic to the identity that carries one image to the other, up to the
direction.  In space a translated Hopf link is ambient isotopic to the Hopf link and a split link
is not.  Whether two points may exchange their numbers depends
on the space; directions are never exchanged.
-/

namespace Knot.OrderedLinkAmbientSanity

open scoped Real unitInterval

variable {M : Type*} [TopologicalSpace M] {m : ℕ} {γ γ' γ'' : Fin m → ℝ → M}

/-- Property. Every family is ambient isotopic to itself. -/
theorem orderedLinkAmbientIsotopic_refl : OrderedLinkAmbientIsotopic γ γ :=
  ⟨Homeomorph.refl M, fun _ => OrderIso.refl ℝ, Homeomorph.IsotopicB.refl _, fun _ _ => rfl,
    fun _ _ => rfl⟩

/-- Property. The relation is transitive. -/
theorem orderedLinkAmbientIsotopic_trans (h : OrderedLinkAmbientIsotopic γ γ')
    (h' : OrderedLinkAmbientIsotopic γ' γ'') : OrderedLinkAmbientIsotopic γ γ'' := by
  obtain ⟨g, θ, hg, hθ, he⟩ := h
  obtain ⟨g', θ', hg', hθ', he'⟩ := h'
  refine ⟨g.trans g', fun i => (θ i).trans (θ' i), ?_, fun i t => ?_, fun i t => ?_⟩
  · exact hg.trans_homeomorph hg'
  · simp [hθ, hθ']
  · simp [he, he']

/-- Property. Ambient isotopic families of continuous closed curves with disjoint components are
link-homotopic. -/
theorem linkHomotopic_of_orderedLinkAmbientIsotopic (hc : ∀ i, Continuous (γ i))
    (hp : ∀ i, Function.Periodic (γ i) (2 * π)) (hd : ∀ i j, i ≠ j → ∀ s t, γ i s ≠ γ j t)
    (h : OrderedLinkAmbientIsotopic γ γ') : LinkHomotopic γ γ' := by
  obtain ⟨g, θ, hg, hθ, he⟩ := h
  obtain ⟨H, H0, H1, hH⟩ := Homeomorph.isotopic_iff.1 hg
  let pr : ℝ → I := Set.projIcc 0 1 zero_le_one
  have hpr : Continuous pr := continuous_projIcc
  have hθs : ∀ i t, (θ i).symm (t + 2 * π) = (θ i).symm t + 2 * π := fun i t =>
    (θ i).injective (by rw [hθ]; simp)
  have hcθ : ∀ i, Continuous (θ i).symm := fun i => (θ i).symm.continuous
  refine ⟨fun i p => H (pr p.1, γ i ((1 - p.1) * p.2 + p.1 * (θ i).symm p.2)),
    fun i => ?_, fun i u t => ?_, fun i t => ?_, fun i t => ?_, fun u hu i j hij s t h => ?_⟩
  · fun_prop
  · have : (1 - u) * (t + 2 * π) + u * ((θ i).symm t + 2 * π) =
        ((1 - u) * t + u * (θ i).symm t) + 2 * π := by ring
    simp only [hθs]
    rw [this, hp i]
  · simp [pr, H0]
  · simp [pr, H1, he]
  · exact hd i j hij _ _ ((hH _).injective h)

/-- Example. A change of parameter gives an ambient isotopic knot. -/
theorem orderedLinkAmbientIsotopic_shift :
    OrderedLinkAmbientIsotopic (fun _ : Fin 1 => Real.sin) fun _ t => Real.sin (t + 1) :=
  ⟨Homeomorph.refl ℝ, fun _ => OrderIso.addRight (-1), Homeomorph.IsotopicB.refl _,
    fun _ t => by simp; ring, fun _ t => by simp⟩

/-- Example. Each component has its own change of parameter. -/
theorem orderedLinkAmbientIsotopic_shift_one :
    OrderedLinkAmbientIsotopic (![Real.sin, fun t => Real.sin t + 3] : Fin 2 → ℝ → ℝ)
      ![fun t => Real.sin (t + 1), fun t => Real.sin t + 3] :=
  ⟨Homeomorph.refl ℝ, ![OrderIso.addRight (-1), OrderIso.refl ℝ], Homeomorph.IsotopicB.refl _,
    fun i t => by fin_cases i <;> simp; ring, fun i t => by fin_cases i <;> simp⟩

/-- Example. In the plane a half turn moves two points to each other's places. -/
theorem orderedLinkAmbientIsotopic_exchange_plane :
    OrderedLinkAmbientIsotopic (![fun _ => 0, fun _ => 1] : Fin 2 → ℝ → ℂ)
      ![fun _ => 1, fun _ => 0] := by
  refine ⟨(Homeomorph.neg ℂ).trans (Homeomorph.addRight 1), fun _ => OrderIso.refl ℝ, ?_,
    fun _ _ => rfl, fun i t => by fin_cases i <;> simp⟩
  refine Homeomorph.isotopic_iff.2
    ⟨⟨fun p => (Circle.exp (π * (p.1 : ℝ)) : ℂ) * (p.2 - 1 / 2) + 1 / 2, by fun_prop⟩,
      fun x => by simp, fun x => ?_, fun u => ?_⟩
  · simp
    ring
  · convert ((Homeomorph.addRight (-1 / 2 : ℂ)).trans
      ((Homeomorph.mulLeft₀ (Circle.exp (π * (u : ℝ)) : ℂ) (Circle.coe_ne_zero _)).trans
        (Homeomorph.addRight (1 / 2)))).isHomeomorph using 1
    ext x
    simp [sub_eq_add_neg, neg_div]

/-- Non-example. On the line two points keep their numbers. -/
theorem not_orderedLinkAmbientIsotopic_exchange :
    ¬ OrderedLinkAmbientIsotopic (![fun _ => 0, fun _ => 1] : Fin 2 → ℝ → ℝ)
      ![fun _ => 1, fun _ => 0] := fun h =>
  LinkHomotopySanity.not_linkHomotopic_exchange
    (linkHomotopic_of_orderedLinkAmbientIsotopic (fun i => by fin_cases i <;> simp <;> fun_prop)
      (fun i => by fin_cases i <;> intro t <;> simp)
      (fun i j hij s t => by fin_cases i <;> fin_cases j <;> simp at hij ⊢) h)

/-- Non-example. A circle keeps its direction. -/
theorem not_orderedLinkAmbientIsotopic_reverse :
    ¬ OrderedLinkAmbientIsotopic (fun _ : Fin 1 => fun t : ℝ => Circle.exp t)
      fun _ t => Circle.exp (-t) := fun h =>
  LinkHomotopySanity.not_linkHomotopic_reverse
    (linkHomotopic_of_orderedLinkAmbientIsotopic (fun _ => Circle.exp.continuous)
      (fun _ t => by simp) (fun i j hij => absurd (Subsingleton.elim i j) hij) h)

/-- Non-example. A circle run through twice is not a change of parameter of the circle. -/
theorem not_orderedLinkAmbientIsotopic_double :
    ¬ OrderedLinkAmbientIsotopic (fun _ : Fin 1 => fun t : ℝ => Circle.exp t)
      fun _ t => Circle.exp (2 * t) := by
  intro h
  obtain ⟨F, hc, hp, h0, h1, -⟩ := linkHomotopic_of_orderedLinkAmbientIsotopic
    (fun _ => Circle.exp.continuous) (fun _ t => by simp)
    (fun i j hij => absurd (Subsingleton.elim i j) hij) h
  have := LinkHomotopySanity.increase_eq_of_homotopy (hc 0) (hp 0) (.id ℝ)
    ⟨fun t => 2 * t, by fun_prop⟩ (h0 0) (h1 0)
  simp at this

/-- Property. The relation is symmetric. -/
theorem orderedLinkAmbientIsotopic_symm (h : OrderedLinkAmbientIsotopic γ γ') :
    OrderedLinkAmbientIsotopic γ' γ := by
  obtain ⟨g, θ, hg, hθ, he⟩ := h
  refine ⟨g.symm, fun i => (θ i).symm, ?_, fun i t => ?_, fun i t => ?_⟩
  · have e := ((Homeomorph.IsotopicB.refl g.symm).trans_homeomorph hg).symm
    have e1 : g.symm.trans (Homeomorph.refl M) = g.symm := by ext x; simp
    have e2 : g.symm.trans g = Homeomorph.refl M := by ext x; simp
    rwa [e1, e2] at e
  · exact (θ i).injective (by rw [hθ]; simp)
  · rw [Homeomorph.symm_apply_eq, he]
    simp

/-- A closed curve without double points: it takes a value again only after whole periods. -/
def IsSimpleClosed (f : ℝ → M) : Prop :=
  Continuous f ∧ Function.Periodic f (2 * π) ∧
    ∀ s t, f s = f t → ∃ n : ℤ, s = t + n * (2 * π)

/-- A circle's map into a Hausdorff space carried to a circle's map with the same image is a
change of parameter, up to direction. -/
theorem exists_reparametrisation [T2Space M] {f f' : ℝ → M} (hf : IsSimpleClosed f)
    (hf' : IsSimpleClosed f') (h : Set.range f = Set.range f') :
    ∃ θ : ℝ ≃o ℝ, (∀ t, θ (t + 2 * π) = θ t + 2 * π) ∧
      ((∀ t, f t = f' (θ t)) ∨ ∀ t, f t = f' (-θ t)) := by
  have : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩
  let Q : AddCircle (2 * π) → M := hf'.2.1.lift
  have hQc : Continuous Q := isQuotientMap_quotient_mk'.continuous_iff.2 hf'.1
  have hQi : Function.Injective Q := fun a b e => by
    induction a using QuotientAddGroup.induction_on with | _ a =>
    induction b using QuotientAddGroup.induction_on with | _ b =>
    obtain ⟨n, hn⟩ := hf'.2.2 a b e
    refine QuotientAddGroup.eq.2 ⟨-n, ?_⟩
    simp only [zsmul_eq_mul, Int.cast_neg]
    linarith
  have hQ : Topology.IsEmbedding Q := (hQc.isClosedEmbedding hQi).isEmbedding
  have hex : ∀ t, ∃ a : AddCircle (2 * π), Q a = f t := fun t => by
    obtain ⟨s, hs⟩ : f t ∈ Set.range f' := h ▸ Set.mem_range_self t
    exact ⟨s, hs⟩
  choose φ hφ using hex
  have hφc : Continuous φ := hQ.continuous_iff.2 (by
    rw [show Q ∘ φ = f from funext hφ]; exact hf.1)
  obtain ⟨a, ha⟩ := QuotientAddGroup.mk_surjective (φ 0)
  obtain ⟨L, hL⟩ := (AddCircle.isAddQuotientCoveringMap_coe (2 * π)).isCoveringMap
    |>.existsUnique_continuousMap_lifts ⟨φ, hφc⟩ 0 a ha |>.exists
  have hL' : ∀ t, f t = f' (L t) := fun t => by
    rw [← hφ t, ← show ((L t : ℝ) : AddCircle (2 * π)) = φ t from congrFun hL.2 t]
    rfl
  have hLc : Continuous L := L.continuous
  have hsep : ∀ s t : ℝ, ∀ n : ℤ, L s = L t + n * (2 * π) → ∃ m : ℤ, s = t + m * (2 * π) :=
    fun s t n e => hf.2.2 s t (by
      rw [hL', hL', e]
      simpa [zsmul_eq_mul] using (hf'.2.1.int_mul n) (L t))
  -- over one period `L` changes by a fixed multiple of the period
  have hk : ∀ t, ∃ k : ℤ, L (t + 2 * π) = L t + k * (2 * π) := fun t =>
    hf'.2.2 _ _ (by rw [← hL', ← hL']; exact hf.2.1 t)
  choose k hk using hk
  have hkc : ∀ t, k t = k 0 := fun t => by
    have hc : Continuous fun t => ((k t : ℤ) : ℝ) := by
      have e : (fun t => ((k t : ℤ) : ℝ)) = fun t => (L (t + 2 * π) - L t) / (2 * π) := by
        funext t
        rw [hk t]
        field_simp
        ring
      rw [e]
      fun_prop
    exact PreconnectedSpace.constant inferInstance
      (Int.isClosedEmbedding_coe_real.isEmbedding.continuous_iff.2 hc)
  have hstep : ∀ t, L (t + 2 * π) = L t + k 0 * (2 * π) := fun t => by rw [hk t, hkc t]
  have hπ := Real.pi_pos
  -- two values of the parameter less than a period apart are never sent a period apart
  have hno : ∀ s t : ℝ, s < t → t < s + 2 * π → ∀ n : ℤ, L t ≠ L s + n * (2 * π) := by
    intro s t h1 h2 n e
    obtain ⟨q, hq⟩ := hsep t s n e
    have q0 : (0 : ℝ) < q := by nlinarith
    have q1 : (q : ℝ) < 1 := by nlinarith
    have : 0 < q ∧ q < 1 := by exact_mod_cast And.intro q0 q1
    omega
  have hk0 : k 0 ≠ 0 := by
    intro h0
    have h2 : L (2 * π) = L 0 := by simpa [h0] using hstep 0
    rcases lt_trichotomy (L π) (L 0) with hlt | heq | hgt
    · obtain ⟨s, hs, es⟩ := intermediate_value_Ioo' (by linarith : (0 : ℝ) ≤ π) hLc.continuousOn
        (show (L π + L 0) / 2 ∈ Set.Ioo (L π) (L 0) by constructor <;> linarith)
      obtain ⟨t, ht, et⟩ := intermediate_value_Ioo (by linarith : π ≤ 2 * π) hLc.continuousOn
        (show (L π + L 0) / 2 ∈ Set.Ioo (L π) (L (2 * π)) by constructor <;> linarith)
      exact hno s t (by linarith [hs.2, ht.1]) (by linarith [hs.1, ht.2]) 0 (by simp [es, et])
    · exact hno 0 π hπ (by linarith) 0 (by simp [heq])
    · obtain ⟨s, hs, es⟩ := intermediate_value_Ioo (by linarith : (0 : ℝ) ≤ π) hLc.continuousOn
        (show (L π + L 0) / 2 ∈ Set.Ioo (L 0) (L π) by constructor <;> linarith)
      obtain ⟨t, ht, et⟩ := intermediate_value_Ioo' (by linarith : π ≤ 2 * π) hLc.continuousOn
        (show (L π + L 0) / 2 ∈ Set.Ioo (L (2 * π)) (L π) by constructor <;> linarith)
      exact hno s t (by linarith [hs.2, ht.1]) (by linarith [hs.1, ht.2]) 0 (by simp [es, et])
  have hinj : Function.Injective L := fun s t e => by
    obtain ⟨n, hn⟩ := hf.2.2 s t (by rw [hL', hL', e])
    have hper : Function.Periodic (fun x => L x - k 0 * x) (2 * π) := fun x => by
      simp only [hstep]
      ring
    have h := hper.int_mul n t
    simp only [← hn, e] at h
    have : (k 0 : ℝ) * (s - t) = 0 := by linarith
    rcases mul_eq_zero.1 this with h' | h'
    · exact absurd (by exact_mod_cast h') hk0
    · linarith
  have h1 : k 0 = 1 ∨ k 0 = -1 := by
    by_contra hne
    push Not at hne
    have hp : L (2 * π) = L 0 + k 0 * (2 * π) := by simpa using hstep 0
    rcases lt_or_gt_of_ne hk0 with hneg | hpos
    · have : (k 0 : ℝ) ≤ -2 := by exact_mod_cast (show k 0 ≤ -2 by omega)
      obtain ⟨t, ht, et⟩ := intermediate_value_Ioo' (by linarith : (0 : ℝ) ≤ 2 * π)
        hLc.continuousOn (show L 0 - 2 * π ∈ Set.Ioo (L (2 * π)) (L 0) by
          constructor <;> nlinarith)
      exact hno 0 t ht.1 (by linarith [ht.2]) (-1) (by rw [et]; push_cast; ring)
    · have : (2 : ℝ) ≤ k 0 := by exact_mod_cast (show 2 ≤ k 0 by omega)
      obtain ⟨t, ht, et⟩ := intermediate_value_Ioo (by linarith : (0 : ℝ) ≤ 2 * π)
        hLc.continuousOn (show L 0 + 2 * π ∈ Set.Ioo (L 0) (L (2 * π)) by
          constructor <;> nlinarith)
      exact hno 0 t ht.1 (by linarith [ht.2]) 1 (by rw [et]; push_cast; ring)
  -- a strictly monotone map commuting with the translation is an order automorphism
  have mk : ∀ K : ℝ → ℝ, Continuous K → Function.Injective K →
      (∀ t, K (t + 2 * π) = K t + 2 * π) →
      ∃ θ : ℝ ≃o ℝ, (∀ t, θ t = K t) ∧ ∀ t, θ (t + 2 * π) = θ t + 2 * π := by
    intro K hKc hKi hK
    have hmono : StrictMono K := (hKc.strictMono_of_inj hKi).resolve_right fun h => by
      have := h (show (0 : ℝ) < 0 + 2 * π by linarith)
      rw [hK] at this
      linarith
    have hper : Function.Periodic (fun x => K x - x) (2 * π) := fun x => by
      simp only [hK]
      ring
    obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1
      (Function.Periodic.isBounded_of_continuous hper Real.two_pi_pos.ne' (hKc.sub continuous_id))
    have hC' : ∀ x, |K x - x| ≤ C := fun x => hC _ ⟨x, rfl⟩
    have hsurj : Function.Surjective K := fun y => by
      have hm : y ∈ Set.Icc (K (y - C)) (K (y + C)) := by
        constructor
        · linarith [(abs_le.1 (hC' (y - C))).2]
        · linarith [(abs_le.1 (hC' (y + C))).1]
      have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC' 0)
      obtain ⟨x, -, hx⟩ := intermediate_value_Icc (by linarith) hKc.continuousOn hm
      exact ⟨x, hx⟩
    exact ⟨hmono.orderIsoOfSurjective K hsurj, fun t => rfl, hK⟩
  rcases h1 with h1 | h1
  · obtain ⟨θ, hθ, hθ'⟩ := mk L hLc hinj fun t => by simp [hstep, h1]
    exact ⟨θ, hθ', Or.inl fun t => by rw [hθ, hL']⟩
  · obtain ⟨θ, hθ, hθ'⟩ := mk (fun t => -L t) hLc.neg (fun s t e => hinj (neg_injective e))
      fun t => by simp [hstep, h1]; ring
    exact ⟨θ, hθ', Or.inr fun t => by rw [hθ, neg_neg, hL']⟩

/-- Property. For a closed curve without double points the relation is the source's: a
homeomorphism isotopic to the identity carries one image to the other, the direction being
forgotten. -/
theorem orderedLinkAmbientIsotopic_iff_image [T2Space M] {f f' : ℝ → M} (hf : IsSimpleClosed f)
    (hf' : IsSimpleClosed f') :
    (∃ g : M ≃ₜ M, (Homeomorph.refl M).IsotopicB g ∧ g '' Set.range f = Set.range f') ↔
      OrderedLinkAmbientIsotopic (fun _ : Fin 1 => f) (fun _ => f') ∨
        OrderedLinkAmbientIsotopic (fun _ : Fin 1 => f) fun _ t => f' (-t) := by
  constructor
  · rintro ⟨g, hg, he⟩
    have hgf : IsSimpleClosed (g ∘ f) :=
      ⟨g.continuous.comp hf.1, hf.2.1.comp g, fun s t e => hf.2.2 s t (g.injective e)⟩
    obtain ⟨θ, hθ, h | h⟩ := exists_reparametrisation hgf hf' (by rw [Set.range_comp, he])
    · exact Or.inl ⟨g, fun _ => θ, hg, fun _ => hθ, fun _ => h⟩
    · exact Or.inr ⟨g, fun _ => θ, hg, fun _ => hθ, fun _ => h⟩
  · rintro (⟨g, θ, hg, -, he⟩ | ⟨g, θ, hg, -, he⟩) <;> refine ⟨g, hg, ?_⟩ <;>
      rw [← Set.range_comp, show (g ∘ f) = _ from funext (he 0)]
    · exact (θ 0).surjective.range_comp f'
    · exact ((neg_surjective).comp (θ 0).surjective).range_comp f'

/-- Example. A round circle in space is a closed curve without double points. -/
theorem isSimpleClosed_round : IsSimpleClosed (LinkHomotopySanity.hopfLink 0) := by
  refine ⟨LinkHomotopySanity.continuous_links.1 0,
    fun t => by simp [LinkHomotopySanity.hopfLink], fun s t h => ?_⟩
  simp [LinkHomotopySanity.hopfLink] at h
  obtain ⟨n, hn⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1
    (Real.Angle.cos_sin_inj (θ := s) (ψ := t) h.2 h.1)
  exact ⟨n, by linarith⟩

/-- Example. A translated Hopf link is ambient isotopic to the Hopf link. -/
theorem orderedLinkAmbientIsotopic_translate (v : Linking.E) :
    OrderedLinkAmbientIsotopic LinkHomotopySanity.hopfLink
      fun i t => LinkHomotopySanity.hopfLink i t + v := by
  refine ⟨Homeomorph.addRight v, fun _ => OrderIso.refl ℝ, ?_, fun _ _ => rfl,
    fun i t => by simp⟩
  refine Homeomorph.isotopic_iff.2 ⟨⟨fun p => p.2 + (p.1 : ℝ) • v, by fun_prop⟩,
    fun x => by simp, fun x => by simp, fun u => ?_⟩
  exact (Homeomorph.addRight ((u : ℝ) • v)).isHomeomorph

/-- The two circles of the Hopf link have no common point. -/
theorem circles_apart {s t : ℝ} (a : Real.sin s = 0) (b : Real.sin t = 0)
    (c : Real.cos s = 1 + Real.cos t) : False := by
  have hs := Real.sin_sq_add_cos_sq s
  have ht := Real.sin_sq_add_cos_sq t
  rw [a, c] at hs
  rw [b] at ht
  nlinarith

/-- Non-example. The Hopf link is not ambient isotopic to the split link. -/
theorem not_orderedLinkAmbientIsotopic_hopf_split :
    ¬ OrderedLinkAmbientIsotopic LinkHomotopySanity.hopfLink LinkHomotopySanity.splitLink :=
  fun h => LinkHomotopySanity.not_linkHomotopic_hopf_split
    (linkHomotopic_of_orderedLinkAmbientIsotopic LinkHomotopySanity.continuous_links.1
      (fun i t => by fin_cases i <;> simp [LinkHomotopySanity.hopfLink])
      (fun i j hij s t => by
        fin_cases i <;> fin_cases j <;> simp [LinkHomotopySanity.hopfLink] at hij ⊢ <;>
          intro a b c <;>
          first | exact circles_apart a b.symm c | exact circles_apart a.symm b c.symm) h)

end Knot.OrderedLinkAmbientSanity
