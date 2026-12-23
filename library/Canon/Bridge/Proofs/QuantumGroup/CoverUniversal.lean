/-
Maps out of the integral idempotented quantum group from values on covers.
-/
import Canon.Bridge.Proofs.QuantumGroup.CoverUdot
import Canon.Bridge.Proofs.QuantumGroup.IdempotentedUniversal

/-!
# Maps out of the integral idempotented quantum group from values on covers

A combination of products of divided powers over `ℤ[q, q⁻¹]` that vanishes in `AU̇` for arbitrary
colours and weights vanishes, content by content, on a lattice with finitely many colours and
independent simple roots. So values of the sequences with divided powers extend to `AU̇` as soon
as they satisfy the relations on all such lattices.

## Main statements

* `QuantumGroup.AUdot.exists_linearMap_of_cover`: the maps.
-/

noncomputable section

open CategoryTheory

namespace QuantumGroup

open Cover (root coroot proj base mapWords HasContent)

variable {I : Type*} {X : Type*} [AddCommGroup X] (C : CartanDatum I) (α : I → X)
  (h : I → X →+ ℤ)

namespace UdotOver

variable (k : Type*) [Field k] (q : kˣ)

/-- The content of a product of divided powers. -/
theorem hasContent_divWordFree {s : Finset I} (w : List (ℤˣ × s × ℕ)) :
    HasContent (divWordFree (C.restrict s) k q w) (Udot.wtDiv (root s) w).1 := by
  induction w with
  | nil => simpa [divWordFree, Udot.wtDiv] using Cover.hasContent_one (k := k) (J := s)
  | cons p w ih =>
    have h1 := ((Cover.hasContent_ι (k := k) (p.1, p.2.1)).pow p.2.2).smul
      (qFactorial (q ^ C.d p.2.1) p.2.2)⁻¹
    simpa [divWordFree, dividedPowerB, Udot.wtDiv, root, Cover.letterContent, mul_smul] using
      h1.mul ih

/-- The relations are homogeneous in the contents. -/
theorem exists_hasContent_relsAt (μ : X) (r : FreeAlgebra k (ℤˣ × I))
    (hr : r ∈ relsAt C h k q μ) : ∃ ν, HasContent r ν := by
  open Cover in
  rcases hr with ⟨i, rfl⟩ | ⟨i, j, _, rfl⟩ | ⟨e, i, j, _, rfl⟩
  · refine ⟨0, (HasContent.sub ?_ ?_).sub (hasContent_algebraMap _)⟩
    · simpa [letterContent] using (hasContent_ι ((1 : ℤˣ), i)).mul (hasContent_ι ((-1 : ℤˣ), i))
    · simpa [letterContent] using (hasContent_ι ((-1 : ℤˣ), i)).mul (hasContent_ι ((1 : ℤˣ), i))
  · refine ⟨_, ((hasContent_ι ((1 : ℤˣ), i)).mul (hasContent_ι ((-1 : ℤˣ), j))).sub ?_⟩
    rw [add_comm]
    exact (hasContent_ι _).mul (hasContent_ι _)
  · refine ⟨C.serreExp i j • letterContent (e, i) + letterContent (e, j),
      HasContent.sum _ fun l hl => HasContent.smul ?_ _⟩
    rw [show C.serreExp i j = (C.serreExp i j - l) + l by
      have := Finset.mem_range.1 hl; omega, add_nsmul, add_right_comm, Nat.add_sub_cancel]
    exact (((hasContent_ι (e, i)).pow _).mul (hasContent_ι (e, j))).mul
      ((hasContent_ι (e, i)).pow l)

/-- Every relation is the image of one of every large enough cover. -/
theorem exists_mapWords_eq_relsAt (lam μ : X) (r : FreeAlgebra k (ℤˣ × I))
    (hr : r ∈ relsAt C h k q μ) : ∃ s₀ : Finset I, ∀ s, s₀ ⊆ s → ∀ x, proj α s lam x = μ →
      ∃ r' ∈ relsAt (C.restrict s) (coroot α h s lam) k q x, mapWords k s r' = r := by
  classical
  rcases hr with ⟨i, rfl⟩ | ⟨i, j, hij, rfl⟩ | ⟨e, i, j, hij, rfl⟩
  · exact ⟨{i}, fun s hs x hx => ⟨_, Or.inl ⟨⟨i, hs (Finset.mem_singleton_self _)⟩, rfl⟩,
      by simp [coroot, hx]⟩⟩
  · exact ⟨{i, j}, fun s hs x _ => ⟨_, Or.inr (Or.inl ⟨⟨i, hs (by simp)⟩, ⟨j, hs (by simp)⟩,
      fun e => hij (congrArg Subtype.val e), rfl⟩), by simp⟩⟩
  · exact ⟨{i, j}, fun s hs x _ => ⟨_, Or.inr (Or.inr ⟨e, ⟨i, hs (by simp)⟩, ⟨j, hs (by simp)⟩,
      fun e => hij (congrArg Subtype.val e), rfl⟩), by simp [qSerre, CartanDatum.serreExp]⟩⟩

open scoped Classical in
/-- A combination that vanishes out of `lam` vanishes content by content on a large enough
cover. -/
theorem exists_cover_of_sum_eq_zero (hα : ∀ i j, h i (α j) = C.cartan i j) {ι : Type*}
    (t : Finset ι) (c : ι → k) (w : ι → List (ℤˣ × I × ℕ)) (lam : X)
    (hsum : mkFrom C α h k q lam (∑ j ∈ t, c j • divWordFree C k q (w j)) = 0) :
    ∃ (s : Finset I) (w' : ι → List (ℤˣ × s × ℕ)),
      (∀ j ∈ t, (w' j).map (fun p => (p.1, ((p.2.1 : I), p.2.2))) = w j) ∧
      ∀ ν : s →₀ ℤ, (∑ j ∈ t with (Udot.wtDiv (root s) (w' j)).1 = ν,
          c j • divWordFree (C.restrict s) k q (w' j)) ∈
        relIdeal (C.restrict s) (root s) (coroot α h s lam) k q (base s) := by
  have hzero := (Submodule.Quotient.mk_eq_zero _).1 hsum
  rw [relIdeal_eq_idealOf C α h k q hα] at hzero
  obtain ⟨s₀, hs₀⟩ := Cover.exists_forall_mem_idealOf α
    (R' := fun s => relsAt (C.restrict s) (coroot α h s lam) k q)
    (fun μ r hr => exists_mapWords_eq_relsAt C α h k q lam μ r hr) hzero
  let s := s₀ ∪ t.biUnion fun j => ((w j).map fun p => p.2.1).toFinset
  have hcol : ∀ j, ∃ w' : List (ℤˣ × s × ℕ),
      j ∈ t → w'.map (fun p => (p.1, ((p.2.1 : I), p.2.2))) = w j := fun j => by
    by_cases hj : j ∈ t
    · obtain ⟨w', hw'⟩ := Cover.exists_map_eq s (w j) fun p hp =>
        Finset.mem_union_right _ (Finset.mem_biUnion.2
          ⟨j, hj, List.mem_toFinset.2 (List.mem_map_of_mem hp)⟩)
      exact ⟨w', fun _ => hw'⟩
    · exact ⟨[], fun h => absurd h hj⟩
  choose w' hw' using hcol
  refine ⟨s, w', hw', fun ν => ?_⟩
  obtain ⟨b, hb, hbe⟩ := hs₀ s Finset.subset_union_left
  obtain rfl : b = ∑ j ∈ t, c j • divWordFree (C.restrict s) k q (w' j) := by
    apply Cover.mapWords_injective k s
    rw [hbe, map_sum]
    exact Finset.sum_congr rfl fun j hj => by rw [map_smul, mapWords_divWordFree, hw' j hj]
  have hpart := Cover.contentPart_mem_idealOf
    (fun y r hr => exists_hasContent_relsAt (C.restrict s) (coroot α h s lam) k q y r hr) hb ν
  rw [relIdeal_eq_idealOf _ _ _ _ _ (Cover.coroot_root α h s lam C hα)]
  rw [map_sum] at hpart
  rw [Finset.sum_filter]
  refine (congrArg (· ∈ _) (Finset.sum_congr rfl fun j _ => ?_)).mp hpart
  rw [((hasContent_divWordFree C k q (w' j)).smul (c j)).contentPart_eq]

end UdotOver

namespace AUdot

/-- Let `D w : o lam ⟶ o mu` be values for the signed sequences with divided powers, in a
preadditive category linear over the Laurent polynomials, such that `D []` is the identity and
`D (u ++ v)` is `D v` followed by `D u`. Suppose that on every lattice with finitely many colours
and a base weight they satisfy the relations of the other part of the library. Then there are linear maps on
the weight spaces of `AU̇`, for arbitrary colours and weights, that send `1_lam` to the identity,
products to composites and the products of divided powers `E_w 1_lam` to `D w`. -/
theorem exists_linearMap_of_cover (hα : ∀ i j, h i (α j) = C.cartan i j) {K : Type*} [Category K]
    [Preadditive K] [Linear (LaurentPolynomial ℤ) K] (o : X → K)
    (D : ∀ (w : List (ℤˣ × I × ℕ)) (lam mu : X), lam + Udot.wtDiv α w = mu → (o lam ⟶ o mu))
    (hnil : ∀ (lam : X) (hw : lam + Udot.wtDiv α ([] : List (ℤˣ × I × ℕ)) = lam),
      D [] lam lam hw = 𝟙 (o lam))
    (happ : ∀ (u v : List (ℤˣ × I × ℕ)) (lam mu nu : X) (hv : lam + Udot.wtDiv α v = mu)
      (hu : mu + Udot.wtDiv α u = nu) (huv : lam + Udot.wtDiv α (u ++ v) = nu),
      D (u ++ v) lam nu huv = D v lam mu hv ≫ D u mu nu hu)
    (hG : letI := integralLaurentLinear K
      ∀ (s : Finset I) (lam₀ : X), (family (C.restrict s) (root s) (coroot α h s lam₀)
        (Cover.coroot_root α h s lam₀ C hα) (fun x => o (proj α s lam₀ x))
        fun w x y hw => D (w.map fun p => (p.1, ((p.2.1 : I), p.2.2))) (proj α s lam₀ x)
          (proj α s lam₀ y) (by rw [← hw, map_add, Cover.proj_wtDiv])).Respects) :
    ∃ γ : ∀ lam mu : X, Hom C α h lam mu →ₗ[LaurentPolynomial ℤ] (o lam ⟶ o mu),
      (∀ lam : X, γ lam lam (one C α h lam) = 𝟙 (o lam)) ∧
      (∀ (lam mu nu : X) (x : Hom C α h mu nu) (y : Hom C α h lam mu),
        γ lam nu (comp C α h lam mu nu x y) = γ lam mu y ≫ γ mu nu x) ∧
      ∀ (w : List (ℤˣ × I × ℕ)) (lam mu : X) (hw : lam + Udot.wtDiv α w = mu),
        γ lam mu (divWord C α h w lam mu hw) = D w lam mu hw := by
  classical
  let W := fun lam mu : X => {w : List (ℤˣ × I × ℕ) // lam + Udot.wtDiv α w = mu}
  let Φ : ∀ lam mu, (W lam mu →₀ LaurentPolynomial ℤ) →ₗ[LaurentPolynomial ℤ] Hom C α h lam mu :=
    fun lam mu => Finsupp.linearCombination _ fun w => divWord C α h w.1 lam mu w.2
  let Ψ : ∀ lam mu, (W lam mu →₀ LaurentPolynomial ℤ) →ₗ[LaurentPolynomial ℤ] (o lam ⟶ o mu) :=
    fun lam mu => Finsupp.linearCombination _ fun w => D w.1 lam mu w.2
  have hcongr : ∀ {w w' : List (ℤˣ × I × ℕ)}, w = w' → ∀ (lam mu : X) hw hw',
      D w lam mu hw = D w' lam mu hw' := by rintro w _ rfl lam mu hw hw'; rfl
  have hΦ : ∀ lam mu, Function.Surjective (Φ lam mu) := fun lam mu => by
    rintro ⟨z, hz⟩
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨w, hw, rfl⟩ := hz
      exact ⟨Finsupp.single ⟨w, hw⟩ 1, by simp [Φ]; rfl⟩
    | zero => exact ⟨0, map_zero _⟩
    | add u v _ _ hu hv =>
      obtain ⟨c, hc⟩ := hu
      obtain ⟨c', hc'⟩ := hv
      exact ⟨c + c', by rw [map_add, hc, hc']; rfl⟩
    | smul a u _ hu =>
      obtain ⟨c, hc⟩ := hu
      exact ⟨a • c, by rw [map_smul, hc]; rfl⟩
  let ev := UdotOver.laurentEval (RatFunc ℚ) Udot.indeterminate
  have hker : ∀ lam mu, LinearMap.ker (Φ lam mu) ≤ LinearMap.ker (Ψ lam mu) :=
    fun lam mu c hc => by
    have h0 : UdotOver.mkFrom C α h (RatFunc ℚ) Udot.indeterminate lam
        (∑ w ∈ c.support, ev (c w) •
          UdotOver.divWordFree C (RatFunc ℚ) Udot.indeterminate w.1) = 0 := by
      let val : Hom C α h lam mu →+ UdotOver.From C α h (RatFunc ℚ) Udot.indeterminate lam :=
        AddMonoidHom.mk' (fun z => z.1.1) fun _ _ => rfl
      have h1 := congrArg val (LinearMap.mem_ker.1 hc)
      rw [map_zero] at h1
      simp only [Φ, Finsupp.linearCombination_apply, Finsupp.sum, map_sum] at h1
      rw [map_sum]
      refine Eq.trans (Finset.sum_congr rfl fun w _ => ?_) h1
      rw [LinearMap.map_smul_of_tower]
      rfl
    obtain ⟨s, w', hmap, hν⟩ := UdotOver.exists_cover_of_sum_eq_zero C α h (RatFunc ℚ)
      Udot.indeterminate hα c.support (fun w => ev (c w)) (fun w => w.1) lam h0
    rw [LinearMap.mem_ker]
    show Finsupp.linearCombination _ _ c = 0
    rw [Finsupp.linearCombination_apply, Finsupp.sum, ← Finset.sum_fiberwise_of_maps_to
      (g := fun w => (Udot.wtDiv (root s) (w' w)).1)
      (t := c.support.image fun w => (Udot.wtDiv (root s) (w' w)).1)
      (fun w hw => Finset.mem_image_of_mem _ hw)]
    refine Finset.sum_eq_zero fun ν hνmem => ?_
    obtain ⟨w₀, hw₀, rfl⟩ := Finset.mem_image.1 hνmem
    let x := base s
    let y := base s + Udot.wtDiv (root s) (w' w₀)
    obtain ⟨γ, -, -, hγ⟩ := exists_linearMap_of_respects (C.restrict s) (root s)
      (coroot α h s lam) (Cover.coroot_root α h s lam C hα) (fun z => o (proj α s lam z))
      (fun v z z' hz => D (v.map fun p => (p.1, ((p.2.1 : I), p.2.2))) (proj α s lam z)
        (proj α s lam z') (by rw [← hz, map_add, Cover.proj_wtDiv]))
      (fun z hz => (hcongr (List.map_nil) _ _ _ (by simp [Udot.wtDiv])).trans (hnil _ _))
      (fun u v z z' z'' hv hu huv => (hcongr List.map_append _ _ _ (by
          rw [← hu, ← hv, map_add, map_add, Cover.proj_wtDiv, Cover.proj_wtDiv,
            AUdotOver.wtDiv_append]
          abel)).trans (happ _ _ _ _ _ _ _ _))
      (hG s lam)
    have hwt : ∀ j ∈ c.support.filter (fun w => (Udot.wtDiv (root s) (w' w)).1 =
        (Udot.wtDiv (root s) (w' w₀)).1), x + Udot.wtDiv (root s) (w' j) = y := fun j hj => by
      have hz : ∀ v : List (ℤˣ × s × ℕ), (Udot.wtDiv (root s) v).2 = 0 := fun v =>
        (map_list_sum (AddMonoidHom.snd (s →₀ ℤ) ℤ) _).trans
          (List.sum_eq_zero (by simp +contextual [root]))
      exact congrArg (x + ·) (Prod.ext (Finset.mem_filter.1 hj).2 ((hz _).trans (hz _).symm))
    have hy : proj α s lam y = mu := by
      rw [map_add, Cover.proj_base, Cover.proj_wtDiv, hmap w₀ hw₀, w₀.2]
    let z : Hom (C.restrict s) (root s) (coroot α h s lam) x y :=
      ∑ j ∈ (c.support.filter (fun w => (Udot.wtDiv (root s) (w' w)).1 =
        (Udot.wtDiv (root s) (w' w₀)).1)).attach,
          c j.1 • divWord (C.restrict s) (root s) (coroot α h s lam) (w' j.1) x y (hwt j.1 j.2)
    have hz : z = 0 := by
      let val : Hom (C.restrict s) (root s) (coroot α h s lam) x y →+
          UdotOver.From (C.restrict s) (root s) (coroot α h s lam) (RatFunc ℚ)
            Udot.indeterminate x := AddMonoidHom.mk' (fun z => z.1.1) fun _ _ => rfl
      refine Subtype.ext (Subtype.ext ?_)
      show val z = 0
      rw [map_sum]
      refine Eq.trans ?_ ((Submodule.Quotient.mk_eq_zero _).2 (hν (Udot.wtDiv (root s) (w' w₀)).1))
      rw [← Submodule.mkQ_apply, map_sum, ← Finset.sum_attach (c.support.filter _)]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [LinearMap.map_smul_of_tower]
      rfl
    have hγz := congrArg (γ x y) hz
    rw [map_sum, map_zero] at hγz
    rw [← Finset.sum_attach]
    have key : ∀ (lam' mu' : X) (hl : lam' = lam) (hm : mu' = mu) (f : _ → (o lam' ⟶ o mu')),
        (∀ j : {j // j ∈ c.support.filter (fun w => (Udot.wtDiv (root s) (w' w)).1 =
          (Udot.wtDiv (root s) (w' w₀)).1)}, ∀ hv, f j = c j.1 • D j.1.1 lam' mu' hv) →
        ∑ j ∈ (c.support.filter (fun w => (Udot.wtDiv (root s) (w' w)).1 =
          (Udot.wtDiv (root s) (w' w₀)).1)).attach, f j = 0 →
        ∑ j ∈ (c.support.filter (fun w => (Udot.wtDiv (root s) (w' w)).1 =
          (Udot.wtDiv (root s) (w' w₀)).1)).attach, c j.1 • D j.1.1 lam mu j.1.2 = 0 := by
      rintro _ _ rfl rfl f hf hsum
      exact (Finset.sum_congr rfl fun j _ => (hf j _).symm).trans hsum
    refine key _ _ (Cover.proj_base α s lam) hy _ (fun j hv => ?_) hγz
    rw [map_smul, hγ]
    exact congrArg _ (hcongr (hmap j.1 (Finset.mem_filter.1 j.2).1) _ _ _ _)
  let γ : ∀ lam mu, Hom C α h lam mu →ₗ[LaurentPolynomial ℤ] (o lam ⟶ o mu) := fun lam mu =>
    (Submodule.liftQ _ (Ψ lam mu) (hker lam mu)) ∘ₗ
      ((Φ lam mu).quotKerEquivOfSurjective (hΦ lam mu)).symm.toLinearMap
  have hγ : ∀ lam mu c, γ lam mu (Φ lam mu c) = Ψ lam mu c := fun lam mu c => by
    simp [γ, LinearMap.quotKerEquivOfSurjective_symm_apply]
  have hγw : ∀ (w : List (ℤˣ × I × ℕ)) (lam mu : X) (hw : lam + Udot.wtDiv α w = mu),
      γ lam mu (divWord C α h w lam mu hw) = D w lam mu hw := fun w lam mu hw => by
    simpa [Φ, Ψ] using hγ lam mu (Finsupp.single ⟨w, hw⟩ 1)
  refine ⟨γ, fun lam => ?_, fun lam mu nu x y => ?_, hγw⟩
  · have hw : lam + Udot.wtDiv α ([] : List (ℤˣ × I × ℕ)) = lam := by simp [Udot.wtDiv]
    rw [show one C α h lam = divWord C α h [] lam lam hw from Subtype.ext (Subtype.ext (by
      simp [UdotOver.divWord, UdotOver.one, UdotOver.divWordFree, one, divWord, AUdotOver.one,
        AUdotOver.divWord])), hγw, hnil]
  · obtain ⟨c, rfl⟩ := hΦ mu nu x
    obtain ⟨d, rfl⟩ := hΦ lam mu y
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add u v hu hv => simp only [map_add, LinearMap.add_apply, hu, hv, Preadditive.comp_add]
    | single u m =>
      induction d using Finsupp.induction_linear with
      | zero => simp
      | add p q hp hq => simp only [map_add, hp, hq, Preadditive.add_comp]
      | single v n =>
        have huv : lam + Udot.wtDiv α (u.1 ++ v.1) = nu := by
          rw [AUdotOver.wtDiv_append, add_comm (Udot.wtDiv α u.1), ← add_assoc, v.2, u.2]
        have hcomp : comp C α h lam mu nu (divWord C α h u.1 mu nu u.2)
            (divWord C α h v.1 lam mu v.2) = divWord C α h (u.1 ++ v.1) lam nu huv :=
          Subtype.ext (AUdotOver.comp_divWord C α h _ _ lam mu nu u.1 v.1 u.2 v.2)
        simp only [Φ, Finsupp.linearCombination_single, map_smul, LinearMap.smul_apply, hcomp,
          hγw, happ u.1 v.1 lam mu nu v.2 u.2 huv, Linear.smul_comp, Linear.comp_smul]
        exact smul_comm _ _ _

end AUdot

end QuantumGroup
