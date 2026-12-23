import Canon.Other.Proofs.Lemmas.QuantumInvariant.SimpleLie.LevelKirby.AlcoveColour
import Canon.Other.Proofs.Lemmas.QuantumGroup.SimplyLacedAlcove
import Canon.Other.Proofs.Lemmas.QuantumGroup.WeylDenominator
import Canon.Other.Proofs.Lemmas.QuantumGroup.WeylInvariantFunctional

/-!
# Folding coloured numbers at the root of a level

At the root of the level `ℓ` the product of the quantum dimensions of the colours of a closed braid
and its coloured number depends only on the orbits of the highest weights plus `ρ` under the Weyl
group and the trivial weights, one orbit for each colour, and vanishes when one of them is killed
by all alternating sums. So a sum over colourings by the root weights of the alcove is, up to the
order of the Weyl group for each colour, a sum over a box of residues of the root lattice moved
to `ρ`.

## Main results

* `Canon.CartanDatum.IsNormalisedSimple.exists_foldedValue`: the function of the orbits.
* `Canon.CartanDatum.IsNormalisedSimple.card_pow_mul_sum_alcove_root`: the sum over the box.
* `Canon.CartanDatum.IsFiniteType.exists_dominant_root`: every point has a dominant representative.
-/

noncomputable section

namespace Canon.CartanDatum

open LusztigSpecialisation Matrix

variable {I : Type} [Fintype I] {D : CartanDatum I} {ℓ : ℕ}

/-- **Coloured numbers at the root of a level fold.** One function of a weight for each colour
gives the product of quantum dimensions and coloured number at the highest weights plus `ρ`, is
invariant under the Weyl group and the trivial weights in each colour, and is zero where one
weight is killed by all alternating sums. -/
theorem IsNormalisedSimple.exists_foldedValue (hD : D.IsNormalisedSimple)
    (hℓd : D.lacingNumber ∣ ℓ) (hℓ : D.lacingNumber * D.dualCoxeterNumber ≤ ℓ)
    {m : ℕ} {J : Type} [Fintype J] (β : BraidGroup m) (f : Fin m → J)
    (hsurj : Function.Surjective f)
    (hf : ∀ p q, f p = f q ↔ (BraidGroup.toPerm β).SameCycle p q) :
    ∃ G : (J → I → ℤ) → ℂ,
      (∀ (g : J → I → ℕ) (x : ℂ),
        IsColouredInvariant D (D.quantumParameter (D.kirbyLevelRoot ℓ))
          (D.rMatrixRoot (D.kirbyLevelRoot ℓ))
          (fun j => WeylModule D (D.quantumParameter (D.kirbyLevelRoot ℓ)) (g j)) β f x →
        (∏ j, D.weylQuantumDimension (D.quantumParameter (D.kirbyLevelRoot ℓ)) (g j)) * x =
          G fun j => (fun i => (g j i : ℤ)) + D.weylVector) ∧
      (∀ y z : J → I → ℤ, (∀ j, ∃ w ∈ D.weightLattice.weylGroup,
        z j - w (y j) ∈ D.trivialWeights (D.levelRoot ℓ)) → G z = G y) ∧
      ∀ (y : J → I → ℤ) (j : J),
        (∀ x, D.alternatingCharacter (D.levelRoot ℓ) x (y j) = 0) → G y = 0 := by
  classical
  have hfin : D.IsFiniteType := hD.1.1
  obtain ⟨φ, hφ⟩ := hD.1.exists_isHighestShortRoot
  obtain ⟨i₀, hi₀'⟩ := exists_form_eq_two_mul_d hφ.mem_positiveRoots
  have hi₀ : D.d i₀ = 1 := by
    have := hD.2 φ hφ.1
    rw [hi₀'] at this
    omega
  have hℓ0 : 0 < ℓ :=
    lt_of_lt_of_le (Nat.mul_pos hfin.lacingNumber_mem.1 (Nat.succ_pos _)) hℓ
  set s := D.levelRoot ℓ with hsdef
  have hs : IsPrimitiveRoot s (2 * (ℓ * D.weightDenominator)) := D.isPrimitiveRoot_levelRoot hℓ0
  have hsr : D.rMatrixRoot (D.kirbyLevelRoot ℓ) = s := hfin.rMatrixRoot_kirbyLevelRoot ℓ
  let A : Set (I → ℕ) := {n | (fun i => (n i : ℤ)) ∈ D.fundamentalAlcove ℓ}
  let B := {n : I → ℕ // (fun i => (n i : ℤ)) ∈ D.fundamentalAlcove ℓ}
  let iB : Fintype B := (hD.1.finite_natCast_mem_fundamentalAlcove ℓ).fintype
  let _ : Fintype A := iB
  obtain ⟨a, ha, hexp⟩ := hD.exists_alcoveReduction hℓd hℓ
  -- the matrix of the alternating sums at the alcove
  set pt : A → I → ℤ := fun n => (fun i => (n.1 i : ℤ)) + D.weylVector with hpt
  set M : Matrix A A ℂ := Matrix.of fun b n => D.alternatingCharacter s (pt b) (pt n) with hMdef
  have hM : IsUnit M :=
    hD.isUnit_alternatingCharacter_alcove hi₀ hℓd hℓ0 hs (A := A) fun n => Iff.rfl
  have hMdet := (Matrix.isUnit_iff_isUnit_det M).1 hM
  have hρρ : D.alternatingCharacter s D.weylVector D.weylVector ≠ 0 :=
    hD.alternatingCharacter_weylVector_ne_zero hi₀ hℓd hℓ0 hs (A := A) (fun n => Iff.rfl)
      (hD.1.zero_mem_fundamentalAlcove hℓd hℓ)
  set c : (I → ℤ) → A → ℂ :=
    fun y => M⁻¹ *ᵥ fun b => D.alternatingCharacter s (pt b) y with hc
  have hfix : ∀ p, f (BraidGroup.toPerm β p) = f p := fun p =>
    (hf _ p).2 (Equiv.Perm.SameCycle.refl _ _).apply_left
  choose v hv using fun h : J → A =>
    exists_isColouredInvariant_weylModule (k := ℂ) (fun j => (h j).1) hfin
      (hfin.rMatrixRoot_pow (D.kirbyLevelRoot ℓ)) β f hfix
  refine ⟨fun y => (∏ j, D.alternatingCharacter s D.weylVector (y j) /
      D.alternatingCharacter s D.weylVector D.weylVector) * ∑ h, (∏ j, c (y j) (h j)) * v h,
    fun g x hx => ?_, fun y z hyz => ?_, fun y j hj => ?_⟩
  · -- at a dominant weight plus `ρ`
    have hqd : ∀ w : I → ℕ, D.weylQuantumDimension (D.quantumParameter (D.kirbyLevelRoot ℓ)) w =
        D.alternatingCharacter s D.weylVector ((fun i => (w i : ℤ)) + D.weylVector) /
          D.alternatingCharacter s D.weylVector D.weylVector := fun w => by
      rw [← hfin.levelCharacter_zero_eq_quantumDimension, levelCharacter_zero, hsr,
        ← weightedCharacterSum_mul_alternatingCharacter hfin w s D.weylVector,
        mul_div_cancel_right₀ _ hρρ]
    have hcoef : ∀ w : I → ℕ, a w = c ((fun i => (w i : ℤ)) + D.weylVector) := fun w => by
      have e : M *ᵥ a w =
          fun b => D.alternatingCharacter s (pt b) ((fun i => (w i : ℤ)) + D.weylVector) := by
        funext b
        have hab := ha w b
        simp only [levelCharacter, hsr] at hab
        rw [Matrix.mulVec, dotProduct, ← weightedCharacterSum_mul_alternatingCharacter
          (ζ := D.quantumParameter (D.kirbyLevelRoot ℓ)) hfin w s (pt b), hab, Finset.sum_mul]
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [mul_assoc, weightedCharacterSum_mul_alternatingCharacter hfin n.1 s, mul_comm]
        rfl
      rw [hc]
      simp only
      rw [← e, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hMdet, Matrix.one_mulVec]
    rw [hexp m J β f g v x hsurj hf hx hv]
    simp only [hqd, hcoef]
    rfl
  · -- invariance
    choose w hw hz using hyz
    have he : ∀ j x, D.alternatingCharacter s x (z j) =
        ((LinearEquiv.det (w j) : ℤ) : ℂ) * D.alternatingCharacter s x (y j) := fun j x => by
      rw [← add_sub_cancel (w j (y j)) (z j), hfin.alternatingCharacter_add_right x _ (hz j),
        hfin.alternatingCharacter_apply_right x _ (hw j)]
    have hcz : ∀ j, c (z j) = ((LinearEquiv.det (w j) : ℤ) : ℂ) • c (y j) := fun j => by
      simp only [hc]
      rw [← Matrix.mulVec_smul]
      exact congrArg _ (funext fun b => he j _)
    simp only [he, hcz, Pi.smul_apply, smul_eq_mul, mul_div_assoc, Finset.prod_mul_distrib,
      mul_assoc, ← Finset.mul_sum]
    rw [mul_left_comm (∏ j, D.alternatingCharacter s D.weylVector (y j) /
      D.alternatingCharacter s D.weylVector D.weylVector), ← mul_assoc, ← Finset.prod_mul_distrib,
      Finset.prod_eq_one fun j _ => by
        rcases Int.units_eq_one_or (LinearEquiv.det (w j)) with e | e <;> simp [e], one_mul]
  · -- walls
    have h0 : ∏ i, D.alternatingCharacter s D.weylVector (y i) /
        D.alternatingCharacter s D.weylVector D.weylVector = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j) (by rw [hj, zero_div])
    simp only [h0, zero_mul]

/-- If a sum over one finite family is `c` times that over another for every function in a class,
the same holds, with a power of `c`, for functions of several points in the class in each of
them. -/
theorem pow_card_mul_sum_pi {R A B X : Type*} [CommSemiring R] [Fintype A] [Fintype B]
    [Inhabited X] (c : R) (u : A → X) (v : B → X) {P : (X → R) → Prop}
    (h : ∀ F, P F → c * ∑ a, F (u a) = ∑ b, F (v b)) {J : Type*} [Fintype J] [DecidableEq J]
    (G : (J → X) → R) (hG : ∀ y j, P fun x => G (Function.update y j x)) :
    c ^ Fintype.card J * ∑ a : J → A, G (fun j => u (a j)) =
      ∑ b : J → B, G fun j => v (b j) := by
  classical
  suffices key : ∀ n (G : (Fin n → X) → R), (∀ y j, P fun x => G (Function.update y j x)) →
      c ^ n * ∑ a : Fin n → A, G (fun j => u (a j)) = ∑ b : Fin n → B, G fun j => v (b j) by
    have e := Fintype.equivFin J
    have := key _ (fun y => G (y ∘ e)) fun y j => by
      simpa [Function.update_comp_equiv] using hG (y ∘ e) (e.symm j)
    rw [← (Equiv.arrowCongr e (Equiv.refl A)).sum_comp,
      ← (Equiv.arrowCongr e (Equiv.refl B)).sum_comp] at this
    simpa [Function.comp_def] using this
  intro n
  induction n with
  | zero =>
    intro G _
    rw [pow_zero, one_mul, Fintype.sum_unique, Fintype.sum_unique]
    exact congrArg G (Subsingleton.elim _ _)
  | succ n ih =>
    intro G hG
    have hhead : ∀ z : Fin n → X,
        c * ∑ a, G (Fin.cons (u a) z) = ∑ b, G (Fin.cons (v b) z) := fun z =>
      h (fun x => G (Fin.cons x z)) (by
        simpa only [Fin.update_cons_zero] using hG (Fin.cons default z) 0)
    have htail : ∀ b, c ^ n * ∑ a : Fin n → A, G (Fin.cons (v b) fun j => u (a j)) =
        ∑ b' : Fin n → B, G (Fin.cons (v b) fun j => v (b' j)) := fun b =>
      ih (fun z => G (Fin.cons (v b) z)) fun y j => by
        simpa only [Fin.cons_update] using hG (Fin.cons (v b) y) j.succ
    have hu : ∀ (x : A) (y : Fin n → A),
        (fun j => u ((Fin.cons x y : Fin (n + 1) → A) j)) = Fin.cons (u x) fun j => u (y j) :=
      fun x y => funext fun j => by cases j using Fin.cases <;> simp
    have hv : ∀ (x : B) (y : Fin n → B),
        (fun j => v ((Fin.cons x y : Fin (n + 1) → B) j)) = Fin.cons (v x) fun j => v (y j) :=
      fun x y => funext fun j => by cases j using Fin.cases <;> simp
    rw [← (Fin.consEquiv fun _ => A).sum_comp, ← (Fin.consEquiv fun _ => B).sum_comp,
      Fintype.sum_prod_type, Fintype.sum_prod_type]
    simp only [Fin.consEquiv_apply]
    calc c ^ (n + 1) * ∑ x : A, ∑ y : Fin n → A, G (fun j => u ((Fin.cons x y : _ → A) j))
        = c ^ n * ∑ y : Fin n → A, c * ∑ x : A, G (Fin.cons (u x) fun j => u (y j)) := by
          rw [Finset.sum_comm, pow_succ, mul_assoc, Finset.mul_sum]
          simp only [hu]
      _ = ∑ b : B, c ^ n * ∑ y : Fin n → A, G (Fin.cons (v b) fun j => u (y j)) := by
          simp only [hhead]
          rw [Finset.sum_comm, Finset.mul_sum]
      _ = _ := by simp only [htail, hv]

/-- When all symmetrisers are one, the trivial weights at the root of the level are `ℓ` times the
root lattice. -/
theorem IsFiniteType.mem_trivialWeights_levelRoot_iff (h : D.IsFiniteType) [Nonempty I]
    (hd : ∀ i, D.d i = 1) (hℓ : 0 < ℓ) {t : I → ℤ} :
    t ∈ D.trivialWeights (D.levelRoot ℓ) ↔
      ∃ u : I →₀ ℤ, t = D.weightLattice.rootHom ((ℓ : ℤ) • u) := by
  obtain ⟨i₀⟩ := ‹Nonempty I›
  have hdvd : ∀ j, D.d j ∣ ℓ := fun j => by rw [hd j]; exact one_dvd ℓ
  rw [h.trivialWeights_eq_affineTranslations (hd i₀) hdvd (D.isPrimitiveRoot_levelRoot hℓ)]
  refine ⟨fun ht => ?_, ?_⟩
  · induction ht using AddSubgroup.closure_induction with
    | mem x hx =>
      obtain ⟨j, rfl⟩ := hx
      refine ⟨Finsupp.single j 1, ?_⟩
      simp only [translationMultiple_two_mul (hd i₀) (hdvd j), hd j, Nat.div_one, map_smul,
        RootDatum.rootHom_single, one_smul]
    | zero => exact ⟨0, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨u, rfl⟩ := hx
      obtain ⟨v, rfl⟩ := hy
      exact ⟨u + v, by rw [smul_add, map_add]⟩
    | neg x _ hx =>
      obtain ⟨u, rfl⟩ := hx
      exact ⟨-u, by rw [smul_neg, map_neg]⟩
  · rintro ⟨u, rfl⟩
    rw [← Finsupp.sum_single u, Finsupp.smul_sum, map_finsuppSum]
    refine sum_mem fun j _ => ?_
    simp only [map_smul, RootDatum.rootHom_single]
    rw [smul_comm]
    refine AddSubgroup.zsmul_mem _ ?_ _
    refine AddSubgroup.subset_closure ⟨j, ?_⟩
    simp only [translationMultiple_two_mul (hd i₀) (hdvd j), hd j, Nat.div_one]

/-- The box of a sublattice of index prime to `ℓ` moved to `ρ` is a system of representatives of
the weights congruent to `ρ` modulo roots, up to trivial weights. -/
theorem IsFiniteType.sum_quotient_root_eq_sum_box (hfin : D.IsFiniteType) [Nonempty I]
    (hd : ∀ i, D.d i = 1) [NeZero ℓ] [DecidableEq I]
    [Fintype ((I → ℤ) ⧸ D.trivialWeights (D.levelRoot ℓ))] {H : Matrix I I ℤ}
    (hH : IsCoprime H.det (ℓ : ℤ)) (F F' : (I → ℤ) → ℂ)
    (hFt : ∀ y, ∀ t ∈ D.trivialWeights (D.levelRoot ℓ), F' (y + t) = F' y)
    (hF1 : ∀ y, y - D.weylVector ∈ LinearMap.range D.weightLattice.rootHom → F' y = F y)
    (hF2 : ∀ y, y - D.weylVector ∉ LinearMap.range D.weightLattice.rootHom → F' y = 0) :
    ∑ q : (I → ℤ) ⧸ D.trivialWeights (D.levelRoot ℓ), F' q.out =
      ∑ a : I → Fin ℓ, F (D.weylVector + D.weightLattice.rootHom
        (Finsupp.equivFunOnFinite.symm (H *ᵥ fun i => ((a i : ℕ) : ℤ)))) := by
  classical
  have hmem : ∀ {t}, t ∈ D.trivialWeights (D.levelRoot ℓ) ↔
      ∃ u : I →₀ ℤ, t = D.weightLattice.rootHom ((ℓ : ℤ) • u) :=
    fun {t} => hfin.mem_trivialWeights_levelRoot_iff hd (Nat.pos_of_ne_zero (NeZero.ne ℓ))
  set φ := Int.castRingHom (ZMod ℓ)
  have hdet : IsUnit (H.map φ).det := by
    have := hH.map φ
    rw [map_natCast, ZMod.natCast_self, isCoprime_zero_right] at this
    rwa [← RingHom.mapMatrix_apply, ← RingHom.map_det]
  set P : (I → Fin ℓ) → I → ℤ := fun a => D.weylVector + D.weightLattice.rootHom
    (Finsupp.equivFunOnFinite.symm (H *ᵥ fun i => ((a i : ℕ) : ℤ))) with hP
  let e : (I → Fin ℓ) → (I → ℤ) ⧸ D.trivialWeights (D.levelRoot ℓ) :=
    fun a => QuotientAddGroup.mk (P a)
  have hout : ∀ a, F' (e a).out = F (P a) := fun a => by
    obtain ⟨t, ht⟩ := QuotientAddGroup.mk_out_eq_add (D.trivialWeights (D.levelRoot ℓ)) (P a)
    rw [ht, hFt (P a) t t.2]
    exact hF1 _ ⟨_, (add_sub_cancel_left _ _).symm⟩
  have hinj : Function.Injective e := fun a b hab => by
    obtain ⟨u, hu⟩ := hmem.1 (QuotientAddGroup.eq.1 hab)
    rw [hP, neg_add_eq_sub, add_sub_add_left_eq_sub, ← map_sub] at hu
    have hb : ∀ i, φ ((H *ᵥ fun i => ((b i : ℕ) : ℤ)) i) =
        φ ((H *ᵥ fun i => ((a i : ℕ) : ℤ)) i) := fun i => by
      have e := congrArg (fun x : I →₀ ℤ => φ (x i)) (hfin.rootHom_injective hu)
      simpa [sub_eq_zero, φ] using e
    simp only [RingHom.map_mulVec] at hb
    have hv : H.map φ *ᵥ (φ ∘ fun i => ((b i : ℕ) : ℤ)) =
        H.map φ *ᵥ (φ ∘ fun i => ((a i : ℕ) : ℤ)) := funext hb
    have hunit : IsUnit (H.map φ) := (Matrix.isUnit_iff_isUnit_det _).2 hdet
    have := Matrix.mulVec_injective_of_isUnit hunit hv
    funext i
    have hi := congrFun this i
    simp only [Function.comp_apply, φ, map_natCast] at hi
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (b i).2, Nat.mod_eq_of_lt (a i).2] at hi
    exact (Fin.ext hi).symm
  rw [← Finset.sum_subset (f := fun q : (I → ℤ) ⧸ D.trivialWeights (D.levelRoot ℓ) => F' q.out)
    (Finset.subset_univ (Finset.univ.image e)) fun q _ hq => ?_, Finset.sum_image hinj.injOn]
  · exact Finset.sum_congr rfl fun a _ => hout a
  refine hF2 _ fun ⟨u, hu⟩ => hq (Finset.mem_image.2 ?_)
  set c : I → ZMod ℓ := (H.map φ)⁻¹ *ᵥ fun i => φ (u i) with hc
  refine ⟨fun i => ⟨(c i).val, ZMod.val_lt _⟩, Finset.mem_univ _, ?_⟩
  show QuotientAddGroup.mk _ = q
  conv_rhs => rw [← QuotientAddGroup.out_eq' q]
  have hdiv : ∀ i, (ℓ : ℤ) ∣ u i - (H *ᵥ fun j => (((c j).val : ℕ) : ℤ)) i := fun i => by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, sub_eq_zero]
    show φ (u i) = φ _
    rw [RingHom.map_mulVec]
    have : (φ ∘ fun j => (((c j).val : ℕ) : ℤ)) = c := funext fun j => by simp [φ]
    rw [this, hc, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
  choose d hd' using hdiv
  refine QuotientAddGroup.eq.2 (hmem.2 ⟨Finsupp.equivFunOnFinite.symm d, ?_⟩)
  rw [hP, neg_add_eq_sub, sub_add_eq_sub_sub, ← hu, ← map_sub]
  exact congrArg _ (Finsupp.ext fun i => by
    simp only [Finsupp.coe_sub, Finsupp.coe_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      Finsupp.coe_equivFunOnFinite_symm]
    exact hd' i)

/-- **The fold.** Let all symmetrisers be one and the columns of `H` span a sublattice of the
root lattice of index prime to `ℓ`. A function of weights that is invariant under the Weyl group
and the trivial weights and zero where all alternating sums vanish has, over the box of residues
of that sublattice moved to `ρ`, the order of the Weyl group times its sum over the root weights
of the alcove plus `ρ`. -/
theorem IsNormalisedSimple.card_mul_sum_alcove_root (hD : D.IsNormalisedSimple)
    (hd : ∀ i, D.d i = 1) [NeZero ℓ]
    [Fintype {n : I → ℕ // (fun i => (n i : ℤ)) ∈ D.fundamentalAlcove ℓ ∧
      (fun i => (n i : ℤ)) ∈ LinearMap.range D.weightLattice.rootHom}]
    [DecidableEq I] {H : Matrix I I ℤ} (hH : IsCoprime H.det (ℓ : ℤ)) (F : (I → ℤ) → ℂ)
    (hF : ∀ y z, (∃ w ∈ D.weightLattice.weylGroup,
      z - w y ∈ D.trivialWeights (D.levelRoot ℓ)) → F z = F y)
    (hF0 : ∀ y, (∀ x, D.alternatingCharacter (D.levelRoot ℓ) x y = 0) → F y = 0) :
    (Nat.card D.weightLattice.weylGroup : ℂ) *
        ∑ n : {n : I → ℕ // (fun i => (n i : ℤ)) ∈ D.fundamentalAlcove ℓ ∧
            (fun i => (n i : ℤ)) ∈ LinearMap.range D.weightLattice.rootHom},
          F ((fun i => (n.1 i : ℤ)) + D.weylVector) =
      ∑ a : I → Fin ℓ, F (D.weylVector + D.weightLattice.rootHom
        (Finsupp.equivFunOnFinite.symm (H *ᵥ fun i => ((a i : ℕ) : ℤ)))) := by
  classical
  have hfin : D.IsFiniteType := hD.1.1
  have : Nonempty I := hD.1.2.1
  obtain ⟨i₀⟩ := ‹Nonempty I›
  have hℓ0 : 0 < ℓ := Nat.pos_of_ne_zero (NeZero.ne ℓ)
  have hℓd : D.lacingNumber ∣ ℓ := by rw [IsSimple.lacingNumber_eq_one hD.1 hd]; exact one_dvd ℓ
  have hs := D.isPrimitiveRoot_levelRoot hℓ0
  set s := D.levelRoot ℓ
  let R := LinearMap.range D.weightLattice.rootHom
  have hmem : ∀ {t}, t ∈ D.trivialWeights s ↔
      ∃ u : I →₀ ℤ, t = D.weightLattice.rootHom ((ℓ : ℤ) • u) :=
    fun {t} => hfin.mem_trivialWeights_levelRoot_iff hd hℓ0
  have := finite_quotient_trivialWeights (D := D) (s := s)
    (isOfFinOrder_iff_pow_eq_one.2 ⟨_, by have := D.weightDenominator_pos; positivity,
      hs.pow_eq_one⟩)
  cases nonempty_fintype ((I → ℤ) ⧸ D.trivialWeights s)
  let A : Set (I → ℕ) := {n | (fun i => (n i : ℤ)) ∈ D.fundamentalAlcove ℓ}
  let _ : Fintype A := (hD.1.finite_natCast_mem_fundamentalAlcove ℓ).fintype
  -- the function cut off outside `ρ + R`
  let F' : (I → ℤ) → ℂ := fun y => if y - D.weylVector ∈ R then F y else 0
  have hinv : ∀ y z, (∃ w ∈ D.weightLattice.weylGroup, z - w y ∈ D.trivialWeights s) →
      F' z = F' y := fun y z hyz => by
    obtain ⟨w, hw, hz⟩ := id hyz
    obtain ⟨u, hu⟩ := hmem.1 hz
    have hR : z - y ∈ R := by
      rw [← sub_sub_sub_cancel_right z y (w y)]
      exact sub_mem ⟨_, hu.symm⟩ (sub_weylGroup_apply_mem hw y)
    have hiff : z - D.weylVector ∈ R ↔ y - D.weylVector ∈ R := by
      rw [← sub_add_sub_cancel z y D.weylVector]
      exact add_mem_cancel_left hR
    show (if _ then _ else _) = if _ then _ else _
    rw [hF y z hyz]
    by_cases e : y - D.weylVector ∈ R
    · rw [if_pos e, if_pos (hiff.2 e)]
    · rw [if_neg e, if_neg fun e' => e (hiff.1 e')]
  have hfold := hfin.sum_quotient_eq_card_mul (s := s)
    (fun a : A => (fun i => (a.1 i : ℤ)) + D.weylVector)
    (fun a a' w hw h => by
      obtain ⟨e, rfl⟩ := hD.eq_and_eq_one_of_sub_mem_trivialWeights (hd i₀) hℓd hs a.2 a'.2 hw h
      exact ⟨Subtype.ext (funext fun i => by exact_mod_cast congrFun e i), rfl⟩)
    (fun y => (hD.alternatingCharacter_eq_zero_or_exists (hd i₀) hℓd hℓ0 hs y).imp_right
      fun ⟨n, hn, h⟩ => ⟨⟨n, hn⟩, h⟩)
    F' (fun y t ht => hinv y (y + t) ⟨1, one_mem _, by simpa using ht⟩)
    (fun w hw y => hinv y (w y) ⟨w, hw, by simp⟩)
    (fun y hy => by simp [F', hF0 y hy])
  -- the alcove side
  have hA : ∑ a : A, F' ((fun i => (a.1 i : ℤ)) + D.weylVector) =
      ∑ n : {n : I → ℕ // (fun i => (n i : ℤ)) ∈ D.fundamentalAlcove ℓ ∧
          (fun i => (n i : ℤ)) ∈ R}, F ((fun i => (n.1 i : ℤ)) + D.weylVector) := by
    simp only [F', add_sub_cancel_right]
    rw [← Finset.sum_filter]
    exact (Finset.sum_bij (fun n _ => (⟨n.1, n.2.1⟩ : A))
      (fun n _ => Finset.mem_filter.2 ⟨Finset.mem_univ _, n.2.2⟩)
      (fun a _ b _ h => Subtype.ext (congrArg (·.1) h))
      (fun b hb => ⟨⟨b.1, b.2, (Finset.mem_filter.1 hb).2⟩, Finset.mem_univ _, rfl⟩)
      fun n _ => rfl).symm
  rw [← hfin.sum_quotient_root_eq_sum_box hd hH F F'
      (fun y t ht => hinv y (y + t) ⟨1, one_mem _, by simpa using ht⟩)
      (fun y hy => if_pos hy) (fun y hy => if_neg hy), hfold, hA]

/-- **The fold, colour by colour.** -/
theorem IsNormalisedSimple.card_pow_mul_sum_alcove_root (hD : D.IsNormalisedSimple)
    (hd : ∀ i, D.d i = 1) [NeZero ℓ]
    [Fintype {n : I → ℕ // (fun i => (n i : ℤ)) ∈ D.fundamentalAlcove ℓ ∧
      (fun i => (n i : ℤ)) ∈ LinearMap.range D.weightLattice.rootHom}]
    [DecidableEq I] {H : Matrix I I ℤ} (hH : IsCoprime H.det (ℓ : ℤ))
    {J : Type} [Fintype J] [DecidableEq J] (G : (J → I → ℤ) → ℂ)
    (hG : ∀ y z : J → I → ℤ, (∀ j, ∃ w ∈ D.weightLattice.weylGroup,
      z j - w (y j) ∈ D.trivialWeights (D.levelRoot ℓ)) → G z = G y)
    (hG0 : ∀ (y : J → I → ℤ) (j : J),
      (∀ x, D.alternatingCharacter (D.levelRoot ℓ) x (y j) = 0) → G y = 0) :
    (Nat.card D.weightLattice.weylGroup : ℂ) ^ Fintype.card J *
        ∑ h : J → {n : I → ℕ // (fun i => (n i : ℤ)) ∈ D.fundamentalAlcove ℓ ∧
            (fun i => (n i : ℤ)) ∈ LinearMap.range D.weightLattice.rootHom},
          G (fun j => (fun i => ((h j).1 i : ℤ)) + D.weylVector) =
      ∑ a : J → I → Fin ℓ, G fun j => D.weylVector + D.weightLattice.rootHom
        (Finsupp.equivFunOnFinite.symm (H *ᵥ fun i => ((a j i : ℕ) : ℤ))) :=
  pow_card_mul_sum_pi (P := fun F : (I → ℤ) → ℂ =>
      (∀ y z, (∃ w ∈ D.weightLattice.weylGroup,
        z - w y ∈ D.trivialWeights (D.levelRoot ℓ)) → F z = F y) ∧
      ∀ y, (∀ x, D.alternatingCharacter (D.levelRoot ℓ) x y = 0) → F y = 0)
    _ _ _ (fun F hF => hD.card_mul_sum_alcove_root hd hH F hF.1 hF.2) G fun y j =>
    ⟨fun x z hxz => hG _ _ fun i => by
      rcases eq_or_ne i j with rfl | hi
      · simpa only [Function.update_self] using hxz
      · rw [Function.update_of_ne hi, Function.update_of_ne hi]
        exact ⟨1, one_mem _, by simp⟩,
    fun x hx => hG0 _ j (by simpa only [Function.update_self] using hx)⟩

/-- Every weight congruent to `ρ` modulo roots differs by a trivial weight from a dominant root
weight plus `ρ`. -/
theorem IsFiniteType.exists_dominant_root (h : D.IsFiniteType) (hℓ : 0 < ℓ) {y : I → ℤ}
    (hy : y - D.weylVector ∈ LinearMap.range D.weightLattice.rootHom) :
    ∃ n : I → ℕ, (fun i => (n i : ℤ)) ∈ LinearMap.range D.weightLattice.rootHom ∧
      y - ((fun i => (n i : ℤ)) + D.weylVector) ∈ D.trivialWeights (D.levelRoot ℓ) := by
  set B := 2 * (ℓ * D.weightDenominator)
  set S : ℕ := ∑ i, ((y - D.weylVector) i).natAbs
  set v : I → ℤ := (B : ℤ) • (D.connectionIndex • (S : ℤ) • D.weylVector) with hv
  have hBS : ∀ i, 0 ≤ ((y - D.weylVector) + v) i := fun i => by
    have h1 : (((y - D.weylVector) i).natAbs : ℤ) ≤ S := by
      exact_mod_cast Finset.single_le_sum (f := fun i => ((y - D.weylVector) i).natAbs)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    have hBc : (1 : ℤ) ≤ (B : ℤ) * D.connectionIndex := by
      have := h.connectionIndex_pos
      have := D.weightDenominator_pos
      have : 0 < B * D.connectionIndex := by positivity
      exact_mod_cast this
    have hv' : v i = (B : ℤ) * D.connectionIndex * S := by
      simp [hv, weylVector, mul_assoc]
    rw [Pi.add_apply, hv']
    have h2 : -((y - D.weylVector) i) ≤ ((y - D.weylVector) i).natAbs := by omega
    nlinarith
  refine ⟨fun i => (((y - D.weylVector) + v) i).toNat, ?_, ?_⟩
  · rw [show (fun i => ((((y - D.weylVector) + v) i).toNat : ℤ)) = y - D.weylVector + v from
      funext fun i => Int.toNat_of_nonneg (hBS i)]
    exact add_mem hy (Submodule.smul_mem _ _ (connectionIndex_nsmul_mem _))
  · rw [show (fun i => ((((y - D.weylVector) + v) i).toNat : ℤ)) = y - D.weylVector + v from
      funext fun i => Int.toNat_of_nonneg (hBS i),
      show y - (y - D.weylVector + v + D.weylVector) = -v by abel]
    exact neg_mem (zsmul_mem_trivialWeights (D.isPrimitiveRoot_levelRoot hℓ).pow_eq_one _)

end Canon.CartanDatum

end
