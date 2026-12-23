/-
The weighted defects of the caps of the legs.
-/
import Canon.Lemmas.CassonGordon.Calibration.SquareSign
import Canon.Lemmas.CassonGordon.Model.SquareCorners
import Canon.Lemmas.CassonGordon.Pairing.DedekindOfPair
import Canon.Lemmas.CassonGordon.Signature.InducedEigen
import Canon.Lemmas.CassonGordon.Signature.InducedPiece
import Canon.Lemmas.CassonGordon.Signature.PullWeight
import Canon.Lemmas.Knot.SliceRibbon.PretzelCaps

/-!
# The caps of the legs

A leg `(N, b)` with any character `φ : ℤ/N → G` is capped by the space induced along `φ` from the
complement of the fixed points of the square of the Fermat surface of weights `(1, b)`, reversed.
For an inverse `c` of `b` and a faithful character `χ` of `G` with `χ (φ 1) = exp (2πi t / N)` a
weight negative on the pair of `χ ^ i` and positive on the other characters changes the signature
of the cap by twice the number of characters in the pair times `pairSum N c (i t)`.

## Main results

* `Knot.CassonGordon.SquareSurface.signatureOn_weighted_pullWeight`: the square alone.
* `Knot.CassonGordon.SquareSurface.signatureOn_cap_sub`: the defect of a cap.
* `Knot.CassonGordon.SquareSurface.selfPairing_neg_realOrientation`: the reversed square.
-/

open Set Function Finset AlgebraicTopology Multiplicative MonoidAlgebra LinearMap.BilinForm
  PretzelColour CassonGordon Pointwise

noncomputable section

attribute [local instance] Manifold3.ComplexSphere.fact_finrank_real

namespace CassonGordon

variable {G X : Type} [CommGroup G] [Fintype G] [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [MulAction G X] [ContinuousConstSMul G X] {k : ℕ}

omit [CompactSpace X] in
/-- The classes on the translates of a piece kept by a subgroup and moved off itself by the other
elements are the sums of the translates of its classes. -/
theorem classesIn_iUnion_translates (H : Subgroup G) {U : Set X} (hU : IsOpen U)
    (hkeep : ∀ g ∈ H, g • U = U) (hdisj : ∀ g ∉ H, Disjoint U (g • U)) :
    classesIn (⋃ g : G, g • U) k = ⨆ g, (classesIn U k).map (cohomologyRep G X k g) := by
  classical
  have hq : (⋃ g : G, g • U) = ⋃ q : G ⧸ H, q.out • U := by
    refine subset_antisymm (iUnion_subset fun g => ?_)
      (iUnion_subset fun q => subset_iUnion (fun g : G => g • U) q.out)
    obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul H g
    refine subset_iUnion_of_subset (g : G ⧸ H) ?_
    rw [hh, mul_smul, hkeep _ h.2]
  have hpair : Pairwise (Function.onFun Disjoint fun q : G ⧸ H => q.out • U) := fun p q hpq => by
    show Disjoint (p.out • U) (q.out • U)
    rw [show q.out • U = p.out • ((p.out⁻¹ * q.out) • U) by rw [smul_smul, mul_inv_cancel_left]]
    refine disjoint_smul_set.2 (hdisj _ fun h => hpq ?_)
    rw [← p.out_eq, ← q.out_eq]
    exact QuotientGroup.eq.2 h
  rw [hq, classesIn_iUnion_of_pairwise_disjoint (fun q => hU.smul _) hpair,
    iSup_translates_eq H fun g hg x hx => hkeep g hg ▸ cohomologyRep_mem_classesIn g hx]
  exact iSup_congr fun q => (map_cohomologyRep_classesIn q.out U).symm

end CassonGordon

namespace Knot.CassonGordon.SquareSurface

open CyclicSurface

variable {N : ℕ} [NeZero N]

section Values

variable {G : Type} [CommGroup G] [Fintype G] {φ : Multiplicative (ZMod N) →* G} {χ : G →* Circle}
  {t : ℤ}

/-- The eigen-signatures along a weight are the sums over the pairs. -/
theorem sum_eigenSignature_pairs {b c : ℤ} (hbc : (N : ℤ) ∣ b * c - 1) (F : ZMod N → ℤ) :
    ∑ i : ZMod N, ∑ i' : ZMod N, F (i + (b : ZMod N) * i') *
        (eigenSignature i * eigenSignature i') =
      ∑ s : ZMod N, F s * pairSum N c s.val := by
  have h1 : (b : ZMod N) * c = 1 := by
    have h := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 hbc
    push_cast at h
    exact sub_eq_zero.1 h
  let e : ZMod N → ZMod N ≃ ZMod N := fun i =>
    { toFun := fun i' => i + (b : ZMod N) * i'
      invFun := fun s => (c : ZMod N) * (s - i)
      left_inv := fun i' => by linear_combination i' * h1
      right_inv := fun s => by linear_combination (s - i) * h1 }
  have hP : ∀ s : ZMod N, pairSum N c s.val =
      ∑ i : ZMod N, eigenSignature i * eigenSignature ((c : ZMod N) * (s - i)) := fun s => by
    rw [pairSum_eq_univ, ← Equiv.sum_comp (Equiv.subLeft s) fun i : ZMod N =>
      eigenSignature i * eigenSignature ((c : ZMod N) * (s - i))]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [sawtooth_intCast, Equiv.subLeft_apply, sub_sub_cancel, neg_mul_neg]
    push_cast
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  simp only [hP, Finset.mul_sum]
  rw [Finset.sum_comm (γ := ZMod N) (f := fun s i => F s * (eigenSignature i *
    eigenSignature ((c : ZMod N) * (s - i))))]
  refine Finset.sum_congr rfl fun i _ => Fintype.sum_equiv (e i) _ _ fun i' => ?_
  rw [show (c : ZMod N) * (e i i' - i) = i' from (e i).left_inv i']
  rfl

variable (hT : (χ (φ (ofAdd 1)) : ℂ) = ZMod.stdAddChar (t : ZMod N))

include hT in
omit [Fintype G] in
/-- The character on all elements. -/
theorem character_apply (h : Multiplicative (ZMod N)) :
    (χ (φ h) : ℂ) = ZMod.stdAddChar ((t : ZMod N) * h.toAdd) := by
  conv_lhs => rw [show h = ofAdd (1 : ZMod N) ^ h.toAdd.val from
    toAdd.injective (by simp)]
  rw [map_pow, map_pow, Circle.coe_pow, hT, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul,
    ZMod.natCast_zmod_val, mul_comm]

include hT in
/-- The values of a pulled back weight at the multiples of the character. -/
theorem characterValue_pullWeight_mul (hφ : Surjective φ) (w : MonoidAlgebra ℚ G) (j : ℕ) :
    characterValue (pullWeight φ w) ((j : ZMod N) * (t : ZMod N)) =
      fourierValue χ (MonoidAlgebra.mapRingHom G (Rat.castHom ℝ) w) j := by
  have hterm : ∀ h : Multiplicative (ZMod N),
      ((pullWeight φ w).coeff h : ℝ) *
          (ZMod.stdAddChar ((j : ZMod N) * (t : ZMod N) * h.toAdd)).re =
        (Nat.card φ.ker : ℝ)⁻¹ * (fun g => (w.coeff g : ℝ) * ((χ g : ℂ) ^ j).re) (φ h) := by
    intro h
    simp only [coeff_pullWeight, character_apply hT, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul,
      mul_assoc]
    push_cast
    ring
  rw [characterValue, Finset.sum_congr rfl fun h _ => hterm h, ← Finset.mul_sum,
    MonoidHom.sum_comp_of_surjective φ hφ (fun g => (w.coeff g : ℝ) * ((χ g : ℂ) ^ j).re),
    nsmul_eq_mul,
    inv_mul_cancel_left₀ (Nat.cast_ne_zero.2 Nat.card_pos.ne'), fourierValue]
  simp

omit [Fintype G] in
/-- A pulled back weight vanishes at a character which is not trivial on the kernel. -/
theorem characterValue_pullWeight_eq_zero (w : MonoidAlgebra ℚ G) {s : ZMod N}
    {k : Multiplicative (ZMod N)} (hk : φ k = 1) (hs : s * k.toAdd ≠ 0) :
    characterValue (pullWeight φ w) s = 0 := by
  have hne : ZMod.stdAddChar (s * k.toAdd) ≠ 1 := fun e =>
    hs (ZMod.injective_stdAddChar (e.trans (AddChar.map_zero_eq_one _).symm))
  set Z := ∑ h, ((pullWeight φ w).coeff h : ℂ) * ZMod.stdAddChar (s * h.toAdd)
  have hZ : ZMod.stdAddChar (s * k.toAdd) * Z = Z := by
    rw [Finset.mul_sum]
    refine Fintype.sum_equiv (Equiv.mulRight k) _ _ fun h => ?_
    simp only [Equiv.coe_mulRight, coeff_pullWeight, map_mul φ, hk, mul_one, toAdd_mul, mul_add,
      AddChar.map_add_eq_mul]
    ring
  have h0 : Z = 0 := by
    by_contra h
    exact hne ((mul_eq_right₀ h).1 hZ)
  have hre : characterValue (pullWeight φ w) s = Z.re := by
    simp [characterValue, Z, Complex.re_sum, Complex.mul_re]
  rw [hre, h0, Complex.zero_re]

include hT in
/-- The signs of a pulled back weight, summed against the pairs. -/
theorem sum_sign_characterValue (hφ : Surjective φ) (hχ : Injective χ) (w : MonoidAlgebra ℚ G)
    (c : ℤ) :
    ∑ s : ZMod N, ((SignType.sign (characterValue (pullWeight φ w) s) : SignType) : ℤ) *
        pairSum N c s.val =
      ∑ j ∈ range (Fintype.card G), ((SignType.sign
        (fourierValue χ (MonoidAlgebra.mapRingHom G (Rat.castHom ℝ) w) j) : SignType) : ℤ) *
          pairSum N c (j * t) := by
  classical
  set d := Fintype.card G
  set g := φ (ofAdd 1)
  have hgen : ∀ x : G, x ∈ Subgroup.zpowers g := fun x => by
    obtain ⟨h, rfl⟩ := hφ x
    refine ⟨(h.toAdd.val : ℤ), ?_⟩
    show g ^ (h.toAdd.val : ℤ) = φ h
    rw [zpow_natCast, ← map_pow]
    exact congrArg φ (toAdd.injective (by simp))
  have hinj : Set.InjOn (fun j : ℕ => (j : ZMod N) * (t : ZMod N)) (range d : Finset ℕ) := by
    intro j hj j' hj' e
    have hd : orderOf g = d := by
      rw [orderOf_eq_card_of_forall_mem_zpowers hgen, Nat.card_eq_fintype_card]
    refine pow_injOn_Iio_orderOf (x := g) (by simpa [hd] using hj) (by simpa [hd] using hj')
      (hχ (Subtype.ext ?_))
    rw [map_pow, map_pow, Circle.coe_pow, Circle.coe_pow, hT, ← AddChar.map_nsmul_eq_pow,
      ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, nsmul_eq_mul]
    exact congrArg _ e
  have hk : φ (ofAdd (1 : ZMod N) ^ d) = 1 := by rw [map_pow, pow_card_eq_one]
  set S := univ.filter fun s : ZMod N => d • s = 0
  have himage : (range d).image (fun j : ℕ => (j : ZMod N) * (t : ZMod N)) = S := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro s hs
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hs
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
      have h1 := character_apply hT (ofAdd (1 : ZMod N) ^ d)
      rw [hk, map_one, Circle.coe_one] at h1
      have h2 : (t : ZMod N) * (ofAdd (1 : ZMod N) ^ d).toAdd = 0 :=
        ZMod.injective_stdAddChar (h1.symm.trans (AddChar.map_zero_eq_one _).symm)
      simp only [toAdd_pow, toAdd_ofAdd, nsmul_eq_mul, mul_one] at h2
      rw [nsmul_eq_mul]
      linear_combination (j : ZMod N) * h2
    · rw [Finset.card_image_of_injOn hinj, Finset.card_range]
      exact IsAddCyclic.card_nsmul_eq_zero_le Fintype.card_pos
  rw [← Finset.sum_subset (Finset.subset_univ S) fun s _ hs => ?_, ← himage,
    Finset.sum_image hinj]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [characterValue_pullWeight_mul hT hφ]
    congr 1
    refine pairSum_congr (by simp) ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 ?_)
    simp
  · rw [characterValue_pullWeight_eq_zero w hk, _root_.sign_zero, SignType.coe_zero, zero_mul]
    simpa [S, mul_comm] using hs

include hT in
/-- The sum of the pairs over the characters of one idempotent. -/
theorem sum_filter_pairSum (hχ : Injective χ) (c : ℤ) (i : ℕ)
    [DecidablePred fun j => eigenIdempotent χ j = eigenIdempotent χ i] :
    ∑ j ∈ (range (Fintype.card G)).filter
        (fun j => eigenIdempotent χ j = eigenIdempotent χ i), pairSum N c (j * t) =
      eigenMultiplicity χ i * pairSum N c (i * t) := by
  set F := (range (Fintype.card G)).filter (fun j => eigenIdempotent χ j = eigenIdempotent χ i)
  have hm : ∀ j, (eigenMultiplicity χ j : ℝ) ≠ 0 := fun j =>
    Nat.cast_ne_zero.2 (eigenMultiplicity_pos χ j).ne'
  have hcard : F.card = eigenMultiplicity χ i := by
    have h := congrArg (· * eigenIdempotent χ i) (sum_range_eigenIdempotent χ hχ)
    simp only [Finset.sum_mul, one_mul, smul_mul_assoc] at h
    rw [← Finset.sum_filter_add_sum_filter_not (range (Fintype.card G))
      (fun j => eigenIdempotent χ j = eigenIdempotent χ i), Finset.sum_congr rfl fun j hj => by
        rw [(Finset.mem_filter.1 hj).2, eigenIdempotent_mul_self,
          eigenMultiplicity_congr χ (Finset.mem_filter.1 hj).2],
      Finset.sum_eq_zero
        (s := Finset.filter (fun j => ¬eigenIdempotent χ j = eigenIdempotent χ i) _)
        fun j hj => by rw [eigenIdempotent_mul_of_ne χ (Finset.mem_filter.1 hj).2, smul_zero],
      add_zero, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul] at h
    have h1 := smul_left_injective ℝ (eigenIdempotent_ne_zero χ i)
      (h.trans (one_smul ℝ _).symm)
    rw [← div_eq_mul_inv, div_eq_one_iff_eq (hm i)] at h1
    exact_mod_cast h1
  rw [Finset.sum_congr rfl fun j hj => ?_, Finset.sum_const, hcard, nsmul_eq_mul]
  -- the residues of one idempotent agree up to the sign
  have he := (Finset.mem_filter.1 hj).2
  set g := φ (ofAdd 1)
  have h1 := congrArg (fun w : MonoidAlgebra ℝ G => w.coeff g) he
  simp only [coeff_eigenIdempotent, eigenMultiplicity_congr χ he] at h1
  have hre : ((χ g : ℂ) ^ j).re = ((χ g : ℂ) ^ i).re := by
    have h2 := mul_left_cancel₀ (hm i) h1
    rwa [div_left_inj' (Nat.cast_ne_zero.2 Fintype.card_ne_zero)] at h2
  have hn : ∀ k : ℕ, Complex.normSq ((χ g : ℂ) ^ k) = 1 := fun k => by
    rw [map_pow, Circle.normSq_coe, one_pow]
  have him : ((χ g : ℂ) ^ j).im = ((χ g : ℂ) ^ i).im ∨
      ((χ g : ℂ) ^ j).im = -((χ g : ℂ) ^ i).im := by
    have hj' := hn j
    have hi' := hn i
    rw [Complex.normSq_apply] at hj' hi'
    rw [hre] at hj'
    exact mul_self_eq_mul_self_iff.1 (by linarith)
  rcases him with h | h
  · refine pairSum_congr (by simp) ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 ?_)
    have h2 : ((χ g : ℂ) ^ j) = (χ g : ℂ) ^ i := Complex.ext hre h
    rw [hT, ← AddChar.map_nsmul_eq_pow, ← AddChar.map_nsmul_eq_pow] at h2
    have h3 := ZMod.injective_stdAddChar h2
    rw [nsmul_eq_mul, nsmul_eq_mul] at h3
    push_cast
    linear_combination h3
  · rw [← pairSum_neg_right c ((i : ℤ) * t)]
    refine pairSum_congr (by simp) ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 ?_)
    have h2 : ((χ g : ℂ) ^ j) = (χ g⁻¹ : ℂ) ^ i := by
      rw [pow_inv_eq_conj]
      exact Complex.ext (by rw [Complex.conj_re]; exact hre) (by rw [Complex.conj_im]; exact h)
    rw [map_inv, Circle.coe_inv, hT, ← AddChar.map_neg_eq_inv, ← AddChar.map_nsmul_eq_pow,
      ← AddChar.map_nsmul_eq_pow] at h2
    have h3 := ZMod.injective_stdAddChar h2
    rw [nsmul_eq_mul, nsmul_eq_mul] at h3
    push_cast
    linear_combination h3

variable [Fact (1 < N)]

include hT in
/-- **The square.**  The weighted signature of a pulled back weight, summed over the characters
of `G`. -/
theorem signatureOn_weighted_pullWeight {b c : ℤ} (hbc : (N : ℤ) ∣ b * c - 1) (hφ : Surjective φ)
    (hχ : Injective χ) {w : MonoidAlgebra ℚ G} (hw : w.mapDomain (·⁻¹) = w) :
    ((Oriented.selfPairing (isOrientation_chainOrientation (N := N) (b := (b : ZMod N)))
        (rfl : 2 + 2 = 4)).weighted
      (cohomologyRep (Multiplicative (ZMod N)) (SquareSurface N (b : ZMod N)) 2)
        (pullWeight φ w)).signatureOn ⊤ =
      ∑ j ∈ range (Fintype.card G), ((SignType.sign
        (fourierValue χ (MonoidAlgebra.mapRingHom G (Rat.castHom ℝ) w) j) : SignType) : ℤ) *
          pairSum N c (j * t) := by
  rw [signatureOn_weighted _ (mapDomain_inv_pullWeight φ hw), ← sum_sign_characterValue hT hφ hχ,
    ← sum_eigenSignature_pairs hbc]

end Values

section Cap

variable [Fact (1 < N)] {G : Type} [CommGroup G] [Fintype G] {X : Type} [TopologicalSpace X]
  [T2Space X] [CompactSpace X] [MulAction G X] [ContinuousConstSMul G X]
  {O : singularChain X 4 → X → Prop} {b c : ℤ}

/-- **The defect of a cap.**  See the module docstring. -/
theorem signatureOn_cap_sub (hO : IsOrientation O)
    (hgO : ∀ g : G, MapsOrientation ((Homeomorph.smul g : X ≃ₜ X) : C(X, X)) O O)
    (hbc : (N : ℤ) ∣ b * c - 1) (hb : IsUnit (b : ZMod N))
    {φ : Multiplicative (ZMod N) →* G}
    {e : C(InducedQuotient φ (cornerData hb).Punctured, X)} (he : Topology.IsOpenEmbedding e)
    (hee : ∀ (g : G) x, e (g • x) = g • e x)
    {OP : singularChain (SquareSurface N (b : ZMod N)) 4 → SquareSurface N (b : ZMod N) → Prop}
    (hOP : IsOrientation OP)
    (hneg : Oriented.selfPairing hOP (rfl : 2 + 2 = 4) =
      -Oriented.selfPairing (isOrientation_chainOrientation (N := N) (b := (b : ZMod N))) rfl)
    (hor : MapsOrientation (subsetInclusion ((cornerData hb).puncture : Set _))
      (pullbackOrientation
        (e.comp (inducedClass φ 1) : C((cornerData hb).Punctured, X)) O) OP)
    {χ : G →* Circle} (hχ : Injective χ) {t : ℤ}
    (hT : (χ (φ (ofAdd 1)) : ℂ) = ZMod.stdAddChar (t : ZMod N))
    {w : MonoidAlgebra ℚ G} (hw : w.mapDomain (·⁻¹) = w) {i : ℕ} (hi : i < Fintype.card G)
    (hwneg : ∀ k, eigenIdempotent χ k = eigenIdempotent χ i →
      fourierValue χ (MonoidAlgebra.mapRingHom G (Rat.castHom ℝ) w) k < 0)
    (hwpos : ∀ k, eigenIdempotent χ k ≠ eigenIdempotent χ i →
      0 < fourierValue χ (MonoidAlgebra.mapRingHom G (Rat.castHom ℝ) w) k) :
    ((Oriented.selfPairing hO (rfl : 2 + 2 = 4)).weighted (cohomologyRep G X 2)
        w).signatureOn (classesIn (range e) 2) -
      (Oriented.selfPairing hO (rfl : 2 + 2 = 4)).signatureOn (classesIn (range e) 2) =
      2 * eigenMultiplicity χ i * pairSum N c (i * t) := by
  classical
  have := Oriented.finiteDimensional_middle hO (by norm_num) (rfl : 2 + 2 = 4)
  let C := cornerData (N := N) hb
  let W : Set (SquareSurface N (b : ZMod N)) := C.puncture
  let π₀ : C(C.Punctured, X) := e.comp (inducedClass φ 1)
  let π : C(↥W, X) := π₀
  -- the piece and the subgroup keeping it
  set H := φ.range
  let φ' : Multiplicative (ZMod N) →* H := φ.rangeRestrict
  set ψ : H →* Circle := χ.comp H.subtype
  have : ContinuousConstSMul H X := ⟨fun l => continuous_const_smul (l : G)⟩
  have hfib : ∀ x y : C.Punctured, π₀ x = π₀ y ↔
      ∃ h : Multiplicative (ZMod N), φ h = 1 ∧ h • (y : SquareSurface N (b : ZMod N)) = x := by
    intro x y
    show e (inducedClass φ 1 x) = e (inducedClass φ 1 y) ↔ _
    refine he.injective.eq_iff.trans (inducedClass_eq_iff.trans
      ⟨fun ⟨h, h1, h2⟩ => ⟨h, by simpa using h1, congrArg Subtype.val h2⟩,
        fun ⟨h, h1, h2⟩ => ⟨h, by simp [h1], Subtype.ext h2⟩⟩)
  have hinv : ∀ (h : Multiplicative (ZMod N)), ∀ x ∈ W, h • x ∈ W := fun h x hx =>
    (h • (⟨x, hx⟩ : C.Punctured)).2
  have hπ₀φ : ∀ (h : Multiplicative (ZMod N)) (x : C.Punctured),
      π₀ (h • x) = φ h • π₀ x := fun h x => by
    show e (inducedClass φ 1 (h • x)) = φ h • e (inducedClass φ 1 x)
    rw [← hee, smul_inducedClass, mul_one]
    exact congrArg e (inducedClass_eq_iff.2 ⟨h, mul_inv_cancel (φ h), rfl⟩)
  have hπφ : ∀ (h : Multiplicative (ZMod N)) (x : ↥W),
      π ⟨h • (x : SquareSurface N (b : ZMod N)), hinv h x x.2⟩ = φ' h • π x := fun h x =>
    hπ₀φ h x
  have hlh : IsLocalHomeomorph π₀ :=
    he.isLocalHomeomorph.comp (isLocalHomeomorph_inducedClass 1)
  have hπ : IsOrbitMap W π φ'.ker :=
    { isOpen := C.puncture.isOpen
      mem := fun h x hx => hinv _ x hx
      free := fun h x hx e' => Subtype.ext (C.free _ x hx e')
      isLocalHomeomorph := hlh
      fibre := fun x y => (hfib x y).trans ⟨fun ⟨h, h1, h2⟩ => ⟨⟨h, Subtype.ext h1⟩, h2⟩,
        fun ⟨h, h2⟩ => ⟨h, congrArg Subtype.val (MonoidHom.mem_ker.1 h.2), h2⟩⟩ }
  have hWtop : classesIn W 2 = ⊤ := classesIn_eq_top_of_cover 1 fun p hp => by
    obtain ⟨q, rfl⟩ := not_notMem.1 hp
    exact ⟨q.1, q.2, source_chartAt_cornerPoint (b := (b : ZMod N)) q.1 q.2 ▸ C.centre_mem q⟩
  have hkeep : ∀ g ∈ H, g • range π = range π := by
    rintro _ ⟨h, rfl⟩
    ext x
    rw [mem_smul_set_iff_inv_smul_mem]
    refine ⟨fun ⟨y, hy⟩ => ⟨_, (hπφ h y).trans ?_⟩, fun ⟨y, hy⟩ => ⟨_, (hπφ h⁻¹ y).trans ?_⟩⟩
    · show φ h • π y = x
      rw [hy, smul_inv_smul]
    · show φ h⁻¹ • π y = (φ h)⁻¹ • x
      rw [hy, map_inv]
  have hdisj : ∀ g ∉ H, Disjoint (range π) (g • range π) := fun g hg => by
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨x, rfl⟩ ⟨_, ⟨y, rfl⟩, hxy⟩
    refine hg ?_
    obtain ⟨x', rfl⟩ : ∃ x' : C.Punctured, (x' : ↥W) = x := ⟨x, rfl⟩
    have h1 : inducedClass (Y := C.Punctured) φ (g * 1) y = inducedClass φ 1 x' :=
      he.injective (((congrArg e (smul_inducedClass g 1 (Y := C.Punctured) y)).symm.trans
        (hee g _)).trans hxy)
    obtain ⟨h, h2, -⟩ := inducedClass_eq_iff.1 h1
    exact ⟨h⁻¹, by simpa using h2⟩
  have hcover : range e = ⋃ g : G, g • range π := by
    ext z
    constructor
    · rintro ⟨x, rfl⟩
      obtain ⟨g, y, rfl⟩ := exists_inducedClass_eq x
      refine mem_iUnion.2 ⟨g, π₀ y, ⟨y, rfl⟩, ?_⟩
      show g • e (inducedClass φ 1 y) = _
      rw [← hee, smul_inducedClass, mul_one]
    · intro hz
      obtain ⟨g, _, ⟨y, rfl⟩, rfl⟩ := mem_iUnion.1 hz
      exact ⟨g • inducedClass φ 1 (show C.Punctured from y), hee g _⟩
  have hρP : ∀ (h : Multiplicative (ZMod N)) x y,
      Oriented.selfPairing hOP (rfl : 2 + 2 = 4) (cohomologyRep _ _ 2 h x)
        (cohomologyRep _ _ 2 h y) = Oriented.selfPairing hOP (rfl : 2 + 2 = 4) x y :=
    fun h x y => by
    rw [hneg, LinearMap.neg_apply, LinearMap.neg_apply, LinearMap.neg_apply, LinearMap.neg_apply,
      Oriented.selfPairing_cohomologyRep _ smul_mapsOrientation rfl h x y]
  have hT' : (ψ (φ' (ofAdd 1)) : ℂ) = ZMod.stdAddChar (t : ZMod N) := hT
  have hψ : Injective ψ := hχ.comp Subtype.val_injective
  -- the piece
  have hval : ∀ u : MonoidAlgebra ℚ H, u.mapDomain (·⁻¹) = u →
      ((Oriented.selfPairing hO (rfl : 2 + 2 = 4)).weighted (cohomologyRep H X 2)
        u).signatureOn (classesIn (range π) 2) =
      -∑ j ∈ Finset.range (Fintype.card H), ((SignType.sign
        (fourierValue ψ (MonoidAlgebra.mapRingHom H (Rat.castHom ℝ) u) j) : SignType) : ℤ) *
          pairSum N c (j * t) := fun u hu => by
    rw [_root_.CassonGordon.signatureOn_weighted_classesIn_range hO hOP rfl hρP (by norm_num)
      even_two φ.rangeRestrict_surjective hπ hor hinv hπφ hWtop hu, hneg, weighted_neg,
      signatureOn_neg, signatureOn_weighted_pullWeight hT' hbc φ.rangeRestrict_surjective hψ hu]
  obtain ⟨u, -, hu, huneg, hupos⟩ := exists_rat_weight ψ hψ (j := i)
  have hone := hval 1 (by simp [MonoidAlgebra.one_def])
  rw [weighted_one] at hone
  have hdiff : ((Oriented.selfPairing hO (rfl : 2 + 2 = 4)).weighted (cohomologyRep H X 2)
        u).signatureOn (classesIn (range π) 2) -
      (Oriented.selfPairing hO (rfl : 2 + 2 = 4)).signatureOn (classesIn (range π) 2) =
      2 * eigenMultiplicity ψ i * pairSum N c (i * t) := by
    rw [hval u hu, hone, mul_assoc, ← sum_filter_pairSum hT' hψ c i]
    have h2 : ∀ j, ((SignType.sign
        (fourierValue ψ (MonoidAlgebra.mapRingHom H (Rat.castHom ℝ) u) j) : SignType) : ℤ) =
        1 - 2 * if eigenIdempotent ψ j = eigenIdempotent ψ i then 1 else 0 := fun j => by
      split_ifs with h
      · rw [sign_neg (huneg j h)]; rfl
      · rw [sign_pos (hupos j h)]; rfl
    have h3 : ∀ j, fourierValue ψ
        (MonoidAlgebra.mapRingHom H (Rat.castHom ℝ) (1 : MonoidAlgebra ℚ H)) j = 1 := fun j => by
      rw [map_one, fourierValue, Finset.sum_eq_single 1 (fun g _ hg => by simp [one_def, hg])
        (by simp)]
      simp [one_def]
    simp only [h2, h3, sign_one, SignType.coe_one, one_mul, sub_mul, Finset.sum_sub_distrib,
      mul_assoc, ite_mul, zero_mul, ← Finset.mul_sum, Finset.sum_filter]
    ring
  -- its translates
  have hrep : cohomologyRep H X 2 = (cohomologyRep G X 2).comp H.subtype :=
    MonoidHom.ext fun _ => rfl
  have hopen : IsOpen (range π) := hπ.isLocalHomeomorph.isOpenMap.isOpen_range
  have hA : ∀ g ∈ H, ∀ x ∈ classesIn (range π) 2,
      cohomologyRep G X 2 g x ∈ classesIn (range π) 2 := fun g hg x hx =>
    hkeep g hg ▸ cohomologyRep_mem_classesIn g hx
  rw [hcover, classesIn_iUnion_translates H hopen hkeep hdisj]
  have hind := signatureOn_weighted_sub_induced H χ hχ
    (Oriented.selfPairing_isSymm hO (rfl : 2 + 2 = 4) even_two)
    (Oriented.selfPairing_cohomologyRep hO hgO rfl) hA
    (fun g hg x hx y hy => Oriented.selfPairing_eq_zero_of_disjoint hO rfl (hopen.smul g)
      (hdisj g hg) hx (cohomologyRep_mem_classesIn g hy))
    hw hi hwneg hwpos hu huneg hupos
  rw [← hrep, hdiff] at hind
  refine mul_left_cancel₀ (Nat.cast_ne_zero.2 (eigenMultiplicity_pos ψ i).ne') (hind.trans ?_)
  ring

/-- The reversed square in real coordinates, as it is glued at the corners, has the negative
form. -/
theorem selfPairing_neg_realOrientation {b : ZMod N}
    (hO' : IsOrientation fun (z : singularChain (SquareSurface N b) 4) p =>
      Manifold.IsLocalCycleAt (-realOrientation) z p) :
    Oriented.selfPairing hO' (k := 2) rfl =
      -Oriented.selfPairing (isOrientation_chainOrientation (N := N) (b := b)) rfl := by
  rw [selfPairing_neg_orientation isOrientation_realOrientation hO', selfPairing_realOrientation]

end Cap

end Knot.CassonGordon.SquareSurface
