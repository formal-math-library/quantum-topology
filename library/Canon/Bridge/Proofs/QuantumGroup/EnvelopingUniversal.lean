/-
Maps out of the integral idempotented enveloping algebra from values of the divided powers.
-/
import Canon.Other.Proofs.Lemmas.QuantumGroup.DividedPresentation.Injective
import Canon.Other.Proofs.Lemmas.QuantumGroup.IdempotentedEnveloping.Presentation
import Canon.Bridge.Proofs.QuantumGroup.CoverEnveloping

/-!
# Maps out of the integral idempotented enveloping algebra from values of the divided powers

Values of the signed sequences with divided powers in a preadditive category extend to additive
maps on the groups of morphisms of `U₁(𝔤)`, for any Cartan matrix and arbitrary colours and
weights, when they satisfy the relations of the other part of the library on every lattice with finitely
many colours and independent simple roots: a vanishing combination of products of divided powers
is one on such lattices, where the theorem of the other part of the library applies.

## Main statements

* `KacMoody.U1.exists_hom_of_respects`: the maps.
-/

noncomputable section

open CategoryTheory

namespace KacMoody

open QuantumGroup (signedLetter signedPowers)
open QuantumGroup.Udot (wtDiv)
open QuantumGroup.Cover (root coroot proj base)

variable {I : Type*} {X : Type*} [AddCommGroup X] {a : Matrix I I ℤ} (ha : IsCartanMatrix a)
  (α : I → X) (h : I → X →+ ℤ) (hα : ∀ s t, h s (α t) = a s t)

/-- The weight of a sequence in a cover. -/
theorem IsCartanMatrix.seqWeight_coverDatum (s : Finset I) (lam : X)
    (w : List (ℤˣ × s × ℕ)) :
    (ha.coverDatum α h hα s lam).seqWeight (Canon.expandDivided (signedPowers w)) =
      wtDiv (root s) w := by
  induction w with
  | nil => simp [wtDiv]
  | cons p w ih =>
    obtain ⟨e, i, n⟩ := p
    have hn : ∀ l : Canon.SignedIndex s,
        (ha.coverDatum α h hα s lam).seqWeight (List.replicate n l) =
          n • (ha.coverDatum α h hα s lam).signedRoot l := fun l => by
      simp [Canon.GeneralizedRootDatum.seqWeight]
    rw [QuantumGroup.signedPowers_cons, Canon.expandDivided_cons,
      Canon.GeneralizedRootDatum.seqWeight_append, ih, hn,
      show wtDiv (root s) ((e, i, n) :: w) =
        ((n : ℤ) * ((e : ℤˣ) : ℤ)) • root s i + wtDiv (root s) w by simp [wtDiv],
      mul_smul, natCast_zsmul]
    rcases Int.units_eq_one_or e with rfl | rfl <;> simp [IsCartanMatrix.coverDatum]

namespace U1

variable {K : Type*} [Category K] [Preadditive K] (o : X → K)
  (D : ∀ (w : List (ℤˣ × I × ℕ)) (lam mu : X), lam + wtDiv α w = mu → (o lam ⟶ o mu))

/-- Values of sequences as values of the divided letters of a cover. -/
abbrev coverFamily (s : Finset I) (lam₀ : X) :
    (ha.coverDatum α h hα s lam₀).DividedFamily K where
  obj x := o (proj α s lam₀ x)
  hom x y l n hw := D [((signedLetter.symm l).1, ((signedLetter.symm l).2 : I), n)]
    (proj α s lam₀ x) (proj α s lam₀ y) (by
      rw [← hw, map_add, show List.replicate n l = Canon.expandDivided
          (signedPowers [((signedLetter.symm l).1, (signedLetter.symm l).2, n)]) by simp,
        ha.seqWeight_coverDatum α h hα, QuantumGroup.Cover.proj_wtDiv]
      rfl)

/-- The value of a sequence on a cover. -/
theorem coverFamily_value
    (hnil : ∀ (lam : X) (hw : lam + wtDiv α ([] : List (ℤˣ × I × ℕ)) = lam),
      D [] lam lam hw = 𝟙 (o lam))
    (happ : ∀ (u v : List (ℤˣ × I × ℕ)) (lam mu nu : X) (hv : lam + wtDiv α v = mu)
      (hu : mu + wtDiv α u = nu) (huv : lam + wtDiv α (u ++ v) = nu),
      D (u ++ v) lam nu huv = D v lam mu hv ≫ D u mu nu hu)
    (s : Finset I) (lam₀ : X) (w : List (ℤˣ × s × ℕ)) (x y : QuantumGroup.Cover.Lattice s)
    (hxy : x + wtDiv (root s) w = y)
    (hw : proj α s lam₀ x + wtDiv α (w.map fun p => (p.1, ((p.2.1 : I), p.2.2))) =
      proj α s lam₀ y) :
    (coverFamily ha α h hα o D s lam₀).value x y (signedPowers w) =
      D (w.map fun p => (p.1, ((p.2.1 : I), p.2.2))) (proj α s lam₀ x) (proj α s lam₀ y) hw := by
  have hcongr : ∀ {w w' : List (ℤˣ × I × ℕ)}, w = w' → ∀ (lam mu : X) hw hw',
      D w lam mu hw = D w' lam mu hw' := by rintro w _ rfl lam mu hw hw'; rfl
  induction w generalizing x y with
  | nil =>
    obtain rfl : x = y := by simpa [wtDiv] using hxy
    rw [QuantumGroup.signedPowers_nil, Canon.GeneralizedRootDatum.DividedFamily.value_nil]
    exact (hnil _ _).symm
  | cons p w ih =>
    obtain ⟨e, i, n⟩ := p
    rw [QuantumGroup.signedPowers_cons, Canon.GeneralizedRootDatum.DividedFamily.value]
    dsimp only
    generalize_proofs _ hν₂
    revert hν₂
    generalize hdef : y - (ha.coverDatum α h hα s lam₀).seqWeight
      (List.replicate n (signedLetter (e, i))) = ν
    intro hν₂
    have hν' : y = ν + wtDiv (root s) [(e, i, n)] := by
      rw [← ha.seqWeight_coverDatum α h hα s lam₀, ← hdef]
      simp
    have hw₁ : x + wtDiv (root s) w = ν := by
      rw [hν'] at hxy
      simp only [wtDiv, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hxy ⊢
      rw [add_left_comm, add_comm ν] at hxy
      exact add_left_cancel hxy
    have hw₁' : proj α s lam₀ x + wtDiv α (w.map fun p => (p.1, ((p.2.1 : I), p.2.2))) =
        proj α s lam₀ ν := by
      rw [← hw₁, map_add, QuantumGroup.Cover.proj_wtDiv]
    refine Eq.trans ?_ (happ [(e, (i : I), n)] (w.map fun p => (p.1, ((p.2.1 : I), p.2.2)))
      (proj α s lam₀ x) (proj α s lam₀ ν) (proj α s lam₀ y) hw₁'
      (by rw [hν', map_add, QuantumGroup.Cover.proj_wtDiv]; rfl) (by simpa using hw)).symm
    rw [ih x ν hw₁ hw₁']
    exact congrArg _ (hcongr (by simp) _ _ _ _)

variable
  (hnil : ∀ (lam : X) (hw : lam + wtDiv α ([] : List (ℤˣ × I × ℕ)) = lam),
    D [] lam lam hw = 𝟙 (o lam))
  (happ : ∀ (u v : List (ℤˣ × I × ℕ)) (lam mu nu : X) (hv : lam + wtDiv α v = mu)
    (hu : mu + wtDiv α u = nu) (huv : lam + wtDiv α (u ++ v) = nu),
    D (u ++ v) lam nu huv = D v lam mu hv ≫ D u mu nu hu)
  (hG : ∀ (s : Finset I) (lam₀ : X), (coverFamily ha α h hα o D s lam₀).Respects)

include hnil happ hG
include ha hα

/-- A combination in the relation ideal of a cover has value zero. -/
theorem sum_eq_zero_of_cover {ι : Type*} (t : Finset ι) (c : ι → ℤ) {lam mu : X}
    (w : ι → {w : List (ℤˣ × I × ℕ) // lam + wtDiv α w = mu}) (s : Finset I) (lam₀ : X)
    (x y : QuantumGroup.Cover.Lattice s) (hx : proj α s lam₀ x = lam)
    (hy : proj α s lam₀ y = mu) (w' : ι → List (ℤˣ × s × ℕ))
    (hmap : ∀ j ∈ t, (w' j).map (fun p => (p.1, ((p.2.1 : I), p.2.2))) = (w j).1)
    (hwt : ∀ j ∈ t, x + wtDiv (root s) (w' j) = y)
    (hmem : (∑ j ∈ t, c j • divWordFree (w' j)) ∈
      relIdeal (root s) (coroot α h s lam₀) x) :
    ∑ j ∈ t, c j • D (w j).1 lam mu (w j).2 = 0 := by
  subst hx hy
  set R := ha.coverDatum α h hα s lam₀
  set G := coverFamily ha α h hα o D s lam₀
  let d : Canon.RootDatum.DividedWordList s →₀ ℤ :=
    ∑ j ∈ t, Finsupp.single (signedPowers (w' j)) (c j)
  have hd : R.monomialSum x y d = 0 := by
    refine R.formResidue_injective x y ?_
    rw [map_zero]
    have h1 := rationalWordHom_mem_envelopingRelationSpan (ha.restrict s) R (root s)
      (coroot α h s lam₀) rfl (fun _ _ => rfl) hmem
    refine Eq.trans ?_ ((Submodule.Quotient.mk_eq_zero _).2 h1)
    rw [map_sum, map_sum, map_sum, ← Submodule.mkQ_apply, map_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Canon.GeneralizedRootDatum.monomialSum_single, map_zsmul, map_zsmul, map_zsmul,
      R.formResidue_monomialValue (by
        rw [Canon.GeneralizedRootDatum.lettersWeight, ha.seqWeight_coverDatum α h hα, hwt j hj]),
      rationalWordHom_divWordFree, map_smul]
    rfl
  have h2 : G.valueSum x y d = 0 := LinearMap.mem_ker.1
    (G.ker_monomialSum_le (hG s lam₀)
      (Canon.DividedPresentation.injective_toEnveloping _) x y (LinearMap.mem_ker.2 hd))
  rw [map_sum] at h2
  refine Eq.trans (Finset.sum_congr rfl fun j hj => ?_) h2
  rw [Canon.GeneralizedRootDatum.DividedFamily.valueSum_single,
    coverFamily_value ha α h hα o D hnil happ s lam₀ _ x y (hwt j hj)
      ((hmap j hj).symm ▸ (w j).2)]
  have hgen : ∀ (v : List (ℤˣ × I × ℕ)), (w j).1 = v → ∀ hv,
      D (w j).1 (proj α s lam₀ x) (proj α s lam₀ y) (w j).2 =
        D v (proj α s lam₀ x) (proj α s lam₀ y) hv := by rintro v rfl hv; rfl
  rw [hgen _ (hmap j hj).symm _]

/-- Let `D w : o lam ⟶ o mu` be values for the signed sequences with divided powers, in a
preadditive category, such that `D []` is the identity and `D (u ++ v)` is `D v` followed by
`D u`. Suppose that on every lattice over finitely many colours and a base weight the values
satisfy the relations of the other part of the library. Then there are additive maps on the groups of
morphisms of `U₁(𝔤)` that send `1_lam` to the identity, products to composites and the products
of divided powers to the values. -/
theorem exists_hom_of_respects :
    ∃ γ : ∀ lam mu : X, Hom α h lam mu →+ (o lam ⟶ o mu),
      (∀ lam : X, γ lam lam (one α h lam) = 𝟙 (o lam)) ∧
      (∀ (lam mu nu : X) (x : Hom α h mu nu) (y : Hom α h lam mu),
        γ lam nu (comp α h lam mu nu x y) = γ lam mu y ≫ γ mu nu x) ∧
      ∀ (w : List (ℤˣ × I × ℕ)) (lam mu : X) (hw : lam + wtDiv α w = mu),
        γ lam mu (divWord α h w lam mu hw) = D w lam mu hw := by
  classical
  let W := fun lam mu : X => {w : List (ℤˣ × I × ℕ) // lam + wtDiv α w = mu}
  let Φ : ∀ lam mu, (W lam mu →₀ ℤ) →+ Hom α h lam mu := fun lam mu =>
    Finsupp.liftAddHom fun w => zmultiplesHom _ (divWord α h w.1 lam mu w.2)
  let Ψ : ∀ lam mu, (W lam mu →₀ ℤ) →+ (o lam ⟶ o mu) := fun lam mu =>
    Finsupp.liftAddHom fun w => zmultiplesHom _ (D w.1 lam mu w.2)
  have hΦ : ∀ lam mu, Function.Surjective (Φ lam mu) := fun lam mu => by
    rintro ⟨z, hz⟩
    induction hz using AddSubgroup.closure_induction with
    | mem z hz =>
      obtain ⟨w, hw, rfl⟩ := hz
      exact ⟨Finsupp.single ⟨w, hw⟩ 1, by simp [Φ]; rfl⟩
    | zero => exact ⟨0, map_zero _⟩
    | add u v _ _ hu hv =>
      obtain ⟨c, hc⟩ := hu
      obtain ⟨c', hc'⟩ := hv
      exact ⟨c + c', by rw [map_add, hc, hc']; rfl⟩
    | neg u _ hu =>
      obtain ⟨c, hc⟩ := hu
      exact ⟨-c, by rw [map_neg, hc]; rfl⟩
  have hker : ∀ lam mu, (Φ lam mu).ker ≤ (Ψ lam mu).ker := fun lam mu c hc => by
    have h0 : ∑ w ∈ c.support, c w • mkFrom α h lam (divWordFree w.1) = 0 := by
      let val : Hom α h lam mu →+ From α h lam := AddMonoidHom.mk' (fun z => z.1) fun _ _ => rfl
      have h1 := congrArg val (AddMonoidHom.mem_ker.1 hc)
      rw [map_zero] at h1
      simp only [Φ, Finsupp.liftAddHom_apply, zmultiplesHom_apply, map_finsuppSum, map_zsmul] at h1
      exact h1
    obtain ⟨s, w', hmap, hν⟩ := exists_cover_of_sum_eq_zero α h c.support c (fun w => w.1) lam h0
    rw [AddMonoidHom.mem_ker]
    show c.sum (fun w n => n • D w.1 lam mu w.2) = 0
    rw [Finsupp.sum, ← Finset.sum_fiberwise_of_maps_to
      (g := fun w => (wtDiv (root s) (w' w)).1)
      (t := c.support.image fun w => (wtDiv (root s) (w' w)).1)
      (fun w hw => Finset.mem_image_of_mem _ hw)]
    refine Finset.sum_eq_zero fun ν hνmem => ?_
    obtain ⟨w₀, hw₀, rfl⟩ := Finset.mem_image.1 hνmem
    refine sum_eq_zero_of_cover ha α h hα o D hnil happ hG _ c id s lam (base s)
      (base s + wtDiv (root s) (w' w₀)) (QuantumGroup.Cover.proj_base α s lam) ?_ w'
      (fun w hw => hmap w (Finset.mem_filter.1 hw).1) (fun w hw => ?_) (hν _)
    · rw [map_add, QuantumGroup.Cover.proj_base, QuantumGroup.Cover.proj_wtDiv, hmap w₀ hw₀]
      exact w₀.2
    · rw [wtDiv_root (w' w), (Finset.mem_filter.1 hw).2, ← wtDiv_root]
  let γ : ∀ lam mu, Hom α h lam mu →+ (o lam ⟶ o mu) := fun lam mu =>
    (Φ lam mu).liftOfSurjective (hΦ lam mu) ⟨Ψ lam mu, hker lam mu⟩
  have hγ : ∀ lam mu c, γ lam mu (Φ lam mu c) = Ψ lam mu c := fun lam mu c =>
    (Φ lam mu).liftOfRightInverse_comp_apply _ _ _ c
  have hγw : ∀ (w : List (ℤˣ × I × ℕ)) (lam mu : X) (hw : lam + wtDiv α w = mu),
      γ lam mu (divWord α h w lam mu hw) = D w lam mu hw := fun w lam mu hw => by
    simpa [Φ, Ψ] using hγ lam mu (Finsupp.single ⟨w, hw⟩ 1)
  refine ⟨γ, fun lam => ?_, fun lam mu nu x y => ?_, hγw⟩
  · have hw : lam + wtDiv α ([] : List (ℤˣ × I × ℕ)) = lam := by simp [wtDiv]
    rw [← divWord_nil α h lam hw, hγw, hnil]
  · obtain ⟨c, rfl⟩ := hΦ mu nu x
    obtain ⟨d, rfl⟩ := hΦ lam mu y
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add u v hu hv => simp only [map_add, AddMonoidHom.add_apply, hu, hv, Preadditive.comp_add]
    | single u m =>
      induction d using Finsupp.induction_linear with
      | zero => simp
      | add p q hp hq => simp only [map_add, hp, hq, Preadditive.add_comp]
      | single v n =>
        have huv : lam + wtDiv α (u.1 ++ v.1) = nu := by
          rw [wtDiv_append, add_comm (wtDiv α u.1), ← add_assoc, v.2, u.2]
        simp only [Φ, Finsupp.liftAddHom_apply_single, zmultiplesHom_apply, map_zsmul,
          AddMonoidHom.smul_apply, comp_divWord α h lam mu nu u.1 v.1 u.2 v.2 huv, hγw,
          happ u.1 v.1 lam mu nu v.2 u.2 huv, Preadditive.zsmul_comp, Preadditive.comp_zsmul]
        exact smul_comm _ _ _

end U1

end KacMoody
