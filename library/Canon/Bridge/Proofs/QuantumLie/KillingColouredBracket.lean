/-
The Killing normalised invariant in sums of representations of sl₂ as threaded brackets.
-/
import Canon.Bridge.Proofs.KnotPolynomial.BracketInteger
import Canon.Bridge.Proofs.KnotPolynomial.FramedLinkFunction
import Canon.Bridge.Proofs.QuantumLie.IsotopicVia
import Canon.Bridge.Proofs.QuantumLie.Value
import Canon.Lemmas.LieSuper.SlTwoTrace.Representation
import Canon.Lemmas.QuantumInvariant.KillingSlTwoSum
import Canon.Other.Proofs.Lemmas.QuantumInvariant.KirbyJonesBracket
import Canon.Other.Proofs.Lemmas.QuantumInvariant.LinkColourValue
import Canon.Other.Proofs.Lemmas.QuantumInvariant.RankOneBridge.Value
import Canon.Other.Proofs.Lemmas.QuantumInvariant.SimpleLie.RootColourSlots
import Canon.Other.Proofs.Lemmas.Skein.RootOfUnity.SpectatorFraming

/-!
# The Killing normalised invariant of `sl₂` as a sum of threaded brackets

A sum of irreducible representations of `sl₂` of odd dimensions gives a framed link the sum over
all colourings of the brackets at `A = exp (ħ / 16)` threaded by the Chebyshev polynomials of the
colours.

## Main results

* `QuantumInvariant.injective_evalLaurent_sixteenthExp`: the parameter is transcendental.
* `QuantumInvariant.eq_evalAt_threadValue_of_isColouredInvariant`: one colouring.
* `QuantumInvariant.eq_sum_threadValue_of_isKillingWordValue`: all colourings.
* `QuantumInvariant.eq_sum_threadValue_of_isKillingWordValue_spinRep`: for spin matrices.
-/

noncomputable section

open scoped Manifold LaurentPolynomial
open Canon (SpatialFramedLink)
open Canon.Skein.SpaceBracket

namespace QuantumInvariant

attribute [local instance 100] LieRing.ofAssociativeRing

open QuantumGroup QuantumInvariant.IsLinkValue

local instance charZero_laurentSeries_complex : CharZero (LaurentSeries ℂ) :=
  charZero_of_injective_algebraMap (algebraMap ℂ (LaurentSeries ℂ)).injective

section Parameter

/-- A nonconstant exponential is transcendental. -/
theorem transcendental_rescale_exp {c : ℂ} (hc : c ≠ 0) :
    Transcendental ℚ (PowerSeries.rescale c (PowerSeries.exp ℂ)) := by
  intro h
  have hint := (h.extendScalars (algebraMap ℚ ℂ).injective).isIntegral
  obtain ⟨a, ha⟩ := minpoly.degree_eq_one_iff.1
    (IsAlgClosed.degree_eq_one_of_irreducible ℂ (minpoly.irreducible hint))
  refine hc ?_
  have h1 := congrArg (PowerSeries.coeff 1) ha
  simpa using h1.symm

/-- The parameter `exp (ħ / 8)` satisfies no Laurent polynomial. -/
theorem injective_evalLaurent_sixteenthExp :
    Function.Injective (Canon.evalLaurent (sixteenthExp ^ (CartanDatum.typeA 1).index)) := by
  refine Canon.LusztigSpecialisation.evalLaurent_injective_of_transcendental ?_
  rw [index_typeA_one, zpow_ofNat, Units.val_pow_eq_pow_val, val_sixteenthExp]
  refine Transcendental.pow ?_ two_pos
  intro h
  refine transcendental_rescale_exp (inv_ne_zero (show (16 : ℂ) ≠ 0 by norm_num)) ?_
  exact (isAlgebraic_algHom_iff (HahnSeries.ofPowerSeries ℤ ℂ).toRatAlgHom
    HahnSeries.ofPowerSeries_injective).1 h

end Parameter

section Word

variable {K : Type} [Field K] [CharZero K] {s : Kˣ}
  (hs : Function.Injective (Canon.evalLaurent (s ^ (CartanDatum.typeA 1).index)))
  {ι : Type*} [Fintype ι] [DecidableEq ι]
  {ρ : Uq K (s ^ (CartanDatum.typeA 1).index) (RootDatum.rootLattice (CartanDatum.typeA 1))
    →ₐ[K] Matrix ι ι K}
  {col : ι → Fin 1 → ℤ} (hcol : IsHighestWeightSum (CartanDatum.typeA 1) s ρ col)

include hs hcol in
/-- The state sum with one module on each component is the coloured number of the other
part of the library. -/
theorem isColouredInvariant_braidValue_indicator {J : Type*} [Fintype J] [DecidableEq J]
    (g : J → ℕ) (hg : Function.Injective g) {n : ℕ} (w : List (Fin (n - 1) × Bool))
    (κ : ReshetikhinTuraev.Component w → J) (hr : ∀ c, (fun _ => (g (κ c) : ℤ)) ∈ Set.range col) :
    Canon.LusztigSpecialisation.IsColouredInvariant (Canon.CartanDatum.typeA 1) (s ^ 2) s
      (fun j => Canon.LusztigSpecialisation.WeylModule (Canon.CartanDatum.typeA 1) (s ^ 2)
        fun _ => g j)
      (Canon.BraidGroup.ofWord w) (κ ∘ ReshetikhinTuraev.Component.mk w)
      (braidValue (CartanDatum.typeA 1) s ρ col (braiding (CartanDatum.typeA 1) s ρ ρ [0]) w
        fun c μ => if (fun _ => (g (κ c) : ℤ)) = μ then 1 else 0) := by
  classical
  have hw₀ : (CartanDatum.typeA 1).IsLongestWord [0] := CartanDatum.isLongestWord_typeA_one
  have hidx : (CartanDatum.typeA 1).index = 2 := index_typeA_one
  have hden : (CartanDatum.typeA 1).toOther.weightDenominator = 2 :=
    Canon.NaturalModule.weightDenominator_A1
  have hD := (CartanDatum.typeA 1).isFiniteType_toOther
    (CartanDatum.IsLongestWord.isFiniteType (CartanDatum.typeA 1) hw₀)
  have htL : s ^ (CartanDatum.typeA 1).toOther.weightDenominator =
      s ^ (CartanDatum.typeA 1).index := by
    rw [hden, hidx, zpow_ofNat]
  have ht : s =
      s ^ ((CartanDatum.typeA 1).index / (CartanDatum.typeA 1).toOther.weightDenominator) := by
    rw [hden, hidx]
    exact (zpow_one s).symm
  obtain ⟨σ, hσ⟩ := exists_equiv_weightWord_apply (CartanDatum.typeA 1) hw₀
  let g' : J → Fin 1 → ℕ := fun j _ => g j
  have hneg : ∀ j, (-(CartanDatum.typeA 1).weightWord [0] fun i => (g' j i : ℤ)) =
      fun _ => (g j : ℤ) := fun j =>
    funext fun i => by rw [Pi.neg_apply, hσ, neg_neg]
  obtain ⟨N, b, part, wt, hoff, hsurj, hb, hsum⟩ :=
    exists_basis_isHighestWeightSum_weylModule (CartanDatum.typeA 1) s hs hw₀ g'
  have hsum' := hsum fun a a' h => hg (congrFun h 0)
  obtain ⟨y, hy⟩ := Canon.LusztigSpecialisation.exists_isColouredInvariant_weylModule g' hD htL
    (Canon.BraidGroup.ofWord w) (κ ∘ ReshetikhinTuraev.Component.mk w)
    (Braid.comp_mk_toPerm_ofWord w κ)
  obtain ⟨-, -, -, -, word, R, θ, hR, hθ, -⟩ := hy.exists_eq_trace
  have hname : Function.Injective fun j =>
      -(CartanDatum.typeA 1).weightWord [0] fun i => (g' j i : ℤ) := by
    intro a a' h
    simp only [hneg] at h
    exact hg (by exact_mod_cast congrFun h 0)
  have key := isColouredInvariant_braidValue (CartanDatum.typeA 1) s hs part hoff hb
    (fun j => Canon.LusztigSpecialisation.isTypeOne_weylModule
      (CartanDatum.typeA 1).toOther _ (g' j)) hname
    (w₀ := [0]) hsum' hw₀ ⟨0, rfl⟩ ht hR hθ w κ
  simp only [hneg] at key
  have heq := braidValue_eq_of_isHighestWeightSum (CartanDatum.typeA 1) s ρ
    (dualRep (CartanDatum.typeA 1) s hs b)
    (pow_index_pow_ne_one_of_injective (CartanDatum.typeA 1) s hs) hcol hsum' hw₀ hw₀ w
    (fun c μ => if (fun _ => (g (κ c) : ℤ)) = μ then (1 : K) else 0) fun k μ hμ => by
      have hk : (fun _ => (g (κ k) : ℤ)) = μ := by
        by_contra h
        exact hμ (if_neg h)
      subst hk
      obtain ⟨a, ha⟩ := hsurj (κ k)
      exact ⟨hr k, a, by simp only [hneg, ha]⟩
  rw [heq]
  have hconv : ∀ {q : Kˣ} {y : K}, q = s ^ 2 →
      Canon.LusztigSpecialisation.IsColouredInvariant (Canon.CartanDatum.typeA 1) q s
        (fun j => Canon.LusztigSpecialisation.WeylModule (Canon.CartanDatum.typeA 1) q (g' j))
        (Canon.BraidGroup.ofWord w) (κ ∘ ReshetikhinTuraev.Component.mk w) y →
      Canon.LusztigSpecialisation.IsColouredInvariant (Canon.CartanDatum.typeA 1) (s ^ 2) s
        (fun j => Canon.LusztigSpecialisation.WeylModule (Canon.CartanDatum.typeA 1) (s ^ 2) (g' j))
        (Canon.BraidGroup.ofWord w) (κ ∘ ReshetikhinTuraev.Component.mk w) y := by
    rintro _ y rfl h
    exact h
  simp only [hneg]
  exact hconv (by rw [hidx, zpow_ofNat]) key

end Word

section OneColouring

open Canon Canon.BraidGroup Canon.LusztigSpecialisation

/-- **One colouring.** The coloured number of a labelled closed braid in even colours is the
threaded bracket of its framed closure at `A = s`. -/
theorem eq_evalAt_threadValue_of_isColouredInvariant {k : Type} [Field k] [CharZero k] {s : kˣ}
    {J : Type*} [Fintype J] [DecidableEq J] {n : ℕ} (w : BraidWord n) {F : SpatialFramedLink}
    {lab : Fin n → Fin F.numComponents} (hlab : IsLabelledClosure (ofWord w) F lab) (g : J → ℕ)
    (hg : ∀ j, Even (g j)) (κ : Fin F.numComponents → J) {x : k}
    (hx : IsColouredInvariant (Canon.CartanDatum.typeA 1) (s ^ 2) s
      (fun j => WeylModule (Canon.CartanDatum.typeA 1) (s ^ 2) fun _ => g j) (ofWord w)
      (κ ∘ lab) x) :
    x = evalAt s (threadValue (LaurentPolynomial.isUnit_T (R := ℤ) 1).unit F.toFramedLink
      fun i => Polynomial.Chebyshev.S ℤ[T;T⁻¹] (g (κ i) : ℤ)) := by
  classical
  rcases Nat.lt_or_ge n 2 with hn | hn
  · obtain rfl : w = [] := List.eq_nil_iff_forall_not_mem.2 fun a _ => by
      have := a.1.isLt
      omega
    rw [ofWord_nil] at hx
    obtain ⟨hgen, e, hvia, -⟩ := hlab.exists_closedLink_isIsotopicVia
    have hD : (BraidWord.closureDiagram ([] : BraidWord n)).RepresentsFramed F :=
      ⟨_, BraidWord.isProjectionOf_closedLink _, e, hvia⟩
    obtain ⟨κD, -, hbr⟩ :=
      hD.exists_evalAt_coloredBracket_eq (LaurentPolynomial.isUnit_T (R := ℤ) 1).unit
    have hbij : Function.Bijective lab :=
      ⟨fun a b _ => Fin.ext (by omega), hlab.surjective⟩
    have hterm : ∀ N : ℕ, Even N →
        evalAt s ((Polynomial.Chebyshev.S ℤ (N : ℤ)).eval₂ (Int.castRingHom ℤ[T;T⁻¹])
          circleValue) = Canon.qNat (s ^ 2) (N + 1) := fun N hN => by
      rw [Polynomial.eval₂_eq_eval_map, Polynomial.Chebyshev.map_S,
        show Polynomial.eval circleValue (Polynomial.Chebyshev.S ℤ[T;T⁻¹] (N : ℤ)) =
          unknotColourValue N from rfl, unknotColourValue_eq, hN.neg_one_pow, one_mul]
      exact_mod_cast evalAt_bracketQInt s (N + 1)
    rw [hx.eq_prod_one,
      ← (evalAt_variable _).symm.trans (hbr fun i => (g (κ i) : ℤ)),
      LinkDiagram.coloredBracket_of_numCrossings_eq_zero _ rfl, map_prod]
    simp only [Function.comp_apply, hterm _ (hg _), trace_pivotalElement_weylModule_A1]
    exact (hbij.prod_comp fun i => Canon.qNat (s ^ 2) (g (κ i) + 1)).trans
      (κD.prod_comp fun i => Canon.qNat (s ^ 2) (g (κ i) + 1)).symm
  · obtain ⟨u, hasc, ht, hu⟩ := RankOneBridge.exists_isAscending_ofWord hn (ofWord w)
    rw [← hu] at hlab hx
    obtain ⟨κD, hax, -, hbr⟩ := hlab.exists_componentEquiv_axisComponent ht
    have hcol : ∀ p, (κ ∘ lab) (toPerm (ofWord u) p) = (κ ∘ lab) p := fun p =>
      congrArg κ ((hlab.apply_eq_iff _ _).2 (Equiv.Perm.SameCycle.refl _ _).apply_left)
    rw [(RankOneBridge.isColouredInvariant_iff_eval_framedColoredJones (g := g) (hw := ht) rfl
      (by omega) hasc hcol (nC := fun z => g (κ (κD z)) + 1) (fun p => by simp [hax]) x).1 hx,
      LinkDiagram.framedColoredJones, ← hbr fun i => (g (κ i) : ℤ)]
    refine congrArg (evalAt s) ?_
    rw [Finset.prod_eq_one fun z _ => ?_, map_one, one_mul]
    · congr 1
      funext z
      simp
    · rw [Int.negOnePow_even _ ?_, Units.val_one]
      push_cast
      rw [add_sub_cancel_right]
      exact ((Int.even_coe_nat _).2 (hg _)).mul_right _

end OneColouring

section Sum

open Canon.BraidGroup

variable {J : ℕ} {V : Fin J → Type} [∀ j, AddCommGroup (V j)] [∀ j, Module ℂ (V j)]
  [∀ j, FiniteDimensional ℂ (V j)] {W : Type} [AddCommGroup W] [Module ℂ W]
  [FiniteDimensional ℂ W]

/-- The state sum over all colours is the sum over the colourings. -/
theorem braidValue_evenWeylColour_one {K : Type} [Field K] {s : Kˣ}
    (ρ : Uq K (s ^ (CartanDatum.typeA 1).index) (RootDatum.rootLattice (CartanDatum.typeA 1))
      →ₐ[K] Matrix (Σ j : Fin J, Fin (2 * (j : ℕ) + 1)) (Σ j : Fin J, Fin (2 * (j : ℕ) + 1)) K)
    (c : Matrix ((Σ j : Fin J, Fin (2 * (j : ℕ) + 1)) × (Σ j : Fin J, Fin (2 * (j : ℕ) + 1)))
      ((Σ j : Fin J, Fin (2 * (j : ℕ) + 1)) × (Σ j : Fin J, Fin (2 * (j : ℕ) + 1))) K)
    {n : ℕ} (w : List (Fin (n - 1) × Bool)) :
    braidValue (CartanDatum.typeA 1) s ρ (evenWeylColour J) c w (fun _ _ => 1) =
      ∑ κ : ReshetikhinTuraev.Component w → Fin J,
        braidValue (CartanDatum.typeA 1) s ρ (evenWeylColour J) c w
          fun k μ => if (fun _ => ((2 * (κ k : ℕ) : ℕ) : ℤ)) = μ then 1 else 0 := by
  classical
  set colour : Fin J → Fin 1 → ℤ := fun j _ => ((2 * (j : ℕ) : ℕ) : ℤ)
  set S : Finset (Fin 1 → ℤ) := Finset.univ.image colour
  have hinj : Function.Injective colour := fun a b h => Fin.ext (by
    have := congrFun h 0
    simp only [colour] at this
    omega)
  have hS : ∀ a : Σ j : Fin J, Fin (2 * (j : ℕ) + 1), evenWeylColour J a ∈ S := fun a =>
    Finset.mem_image.2 ⟨a.1, Finset.mem_univ _, funext fun _ => by simp [colour, evenWeylColour]⟩
  have h1 : braidValue (CartanDatum.typeA 1) s ρ (evenWeylColour J) c w (fun _ _ => 1) =
      braidValue (CartanDatum.typeA 1) s ρ (evenWeylColour J) c w
        fun _ μ => if μ ∈ S then 1 else 0 := by
    simp only [braidValue, hS, if_true]
  rw [h1, braidValue_eq_sum_piFinset w ρ (evenWeylColour J) c (fun _ => S) _
    (fun k μ h => by by_contra h'; exact h (if_neg h')), Fintype.piFinset_image,
    Finset.sum_image fun a _ b _ h => funext fun k => hinj (congrFun h k), Fintype.piFinset_univ]
  refine Finset.sum_congr rfl fun κ _ => ?_
  rw [Finset.prod_eq_one fun k _ => if_pos (Finset.mem_image_of_mem _ (Finset.mem_univ _)),
    one_mul]

/-- **The Killing normalised invariant of a sum of irreducible representations of `sl₂` of odd
dimensions** is the sum over all colourings of the threaded brackets at `A = exp (ħ / 16)`. -/
theorem eq_sum_threadValue_of_isKillingWordValue
    (ρ : ∀ j, LieAlgebra.SpecialLinear.sl (Fin 2) ℂ →ₗ⁅ℂ⁆ Module.End ℂ (V j))
    (hirr : ∀ j, ∀ U : Submodule ℂ (V j), (∀ x, ∀ v ∈ U, ρ j x v ∈ U) → U = ⊥ ∨ U = ⊤)
    (hdim : ∀ j, Module.finrank ℂ (V j) = 2 * (j : ℕ) + 1)
    (Φ : W ≃ₗ[ℂ] ∀ j, V j)
    (ρsum : LieAlgebra.SpecialLinear.sl (Fin 2) ℂ →ₗ⁅ℂ⁆ Module.End ℂ W)
    (hsum : ∀ x v j, Φ (ρsum x v) j = ρ j x (Φ v j)) {m : ℕ}
    (L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m)
    {v : Fin m → ℝ → EuclideanSpace ℝ (Fin 3)}
    (hv : ∀ i, Canon.IsFraming (L.toLink.toPeriodOne.curve i) (v i))
    (hf : ∀ i, (⟨L.toLink.toPeriodOne, v, hv⟩ : SpatialFramedLink).framingNumber i = L.framing i)
    (A : (PowerSeries ℂ)ˣ)
    (hA : (A : PowerSeries ℂ) = PowerSeries.rescale (1 / 16 : ℂ) (PowerSeries.exp ℂ))
    {x : PowerSeries ℂ} (hx : IsKillingWordValue ρsum L.toSphere x) :
    x = ∑ κ : Fin m → Fin J,
      threadValue A (⟨L.toLink.toPeriodOne, v, hv⟩ : SpatialFramedLink).toFramedLink
        fun i : Fin m => Polynomial.Chebyshev.S (PowerSeries ℂ) ((2 * (κ i : ℕ) : ℕ) : ℤ) := by
  classical
  obtain ⟨n, w, e, hC, hval⟩ :=
    exists_eq_braidValue_of_isKillingWordValue_sum ρ hirr hdim Φ ρsum hsum hx
  obtain ⟨L₀, v₀, hv₀, g, hiso, hlab, heg, hfr⟩ := hC.exists_isLabelledClosure
  set F : SpatialFramedLink := ⟨L.toLink.toPeriodOne, v, hv⟩
  set F₀ : SpatialFramedLink := ⟨L₀.toPeriodOne, v₀, hv₀⟩
  have hvia : F₀.IsIsotopicVia F ((Equiv.refl (Fin m)).symm.trans (Equiv.refl (Fin m))) := by
    refine Knot.IntFramedLink.isIsotopicVia_of_isotopicB_toLink (n := m) (F := F₀) (G := F)
      (a := Equiv.refl _) (b := Equiv.refl _) ?_ fun i => (hfr i).trans (hf i).symm
    change (Knot.Link.ofPeriodOne L₀.toPeriodOne (Equiv.refl _)).toSphere.IsotopicB
      (Knot.Link.ofPeriodOne L.toLink.toPeriodOne (Equiv.refl _)).toSphere
    rw [Knot.Link.ofPeriodOne_toPeriodOne, Knot.Link.ofPeriodOne_toPeriodOne]
    exact hiso.symm
  have hlab' : IsLabelledClosure (ofWord w) F g := hlab.of_isIsotopicVia hvia
  let q : Fin m ≃ ReshetikhinTuraev.Component w := Equiv.ofBijective e hC.bijective
  have hq : ∀ p, q.symm (ReshetikhinTuraev.Component.mk w p) = g p := fun p => by
    rw [← heg p]
    exact q.symm_apply_apply (g p)
  set φ : PowerSeries ℂ →+* LaurentSeries ℂ := HahnSeries.ofPowerSeries ℤ ℂ
  set U := (LaurentPolynomial.isUnit_T (R := ℤ) 1).unit with hU
  have hAU : Units.map (evalAt A : ℤ[T;T⁻¹] →* PowerSeries ℂ) U = A :=
    Units.ext (by simp [evalAt, hU])
  have hAs : Units.map (φ : PowerSeries ℂ →* LaurentSeries ℂ) A = sixteenthExp := Units.ext (by
    rw [Units.coe_map, MonoidHom.coe_coe, hA, val_sixteenthExp, one_div])
  have heval : φ.comp (evalAt A) = evalAt sixteenthExp := by
    refine RingHom.ext fun p => ?_
    induction p using LaurentPolynomial.induction_on' with
    | add a b ha hb => simp only [map_add, ha, hb]
    | C_mul_T d a =>
      rw [map_mul, map_mul, RingHom.comp_apply, RingHom.comp_apply]
      congr 1
      · simp [evalAt]
      · rw [← hAs]
        simp only [evalAt, LaurentPolynomial.eval₂_T, ← map_zpow]
        rfl
  refine HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := ℂ) ?_
  rw [hval, braidValue_evenWeylColour_one, map_sum]
  refine Fintype.sum_equiv (Equiv.arrowCongr q.symm (Equiv.refl _)) _ _ fun κ => ?_
  have hκ : κ ∘ ReshetikhinTuraev.Component.mk w = (κ ∘ q) ∘ g := funext fun p => by
    rw [Function.comp_apply, Function.comp_apply, Function.comp_apply, ← hq p,
      Equiv.apply_symm_apply]
  have hinv := isColouredInvariant_braidValue_indicator injective_evalLaurent_sixteenthExp
    (isHighestWeightSum_evenWeylSum sixteenthExp sixteenthExp_pow_four_ne_one J
      not_isOfFinOrder_sixteenthExp) (fun j : Fin J => 2 * (j : ℕ))
    (fun a b h => Fin.ext (by simp only at h; omega)) w κ
    fun c => ⟨⟨κ c, 0⟩, funext fun _ => by simp [evenWeylColour]⟩
  rw [hκ] at hinv
  rw [eq_evalAt_threadValue_of_isColouredInvariant w hlab' _ (fun j => even_two_mul _) (κ ∘ q) hinv,
    ← heval, RingHom.comp_apply, ← threadValue_map, hAU]
  simp [Polynomial.Chebyshev.map_S, φ]
  rfl

end Sum

section Spin

open SlTwoTrace

/-- The spin matrices of each dimension act irreducibly. -/
theorem eq_bot_or_eq_top_of_forall_spinMatrix_mem {n : ℕ} (U : Submodule ℂ (Fin n → ℂ))
    (hU : ∀ a, ∀ v ∈ U, (spinMatrix n a).mulVec v ∈ U) : U = ⊥ ∨ U = ⊤ := by
  classical
  refine or_iff_not_imp_left.2 fun hbot => ?_
  obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).1 hbot
  have hE : ∀ v ∈ U, (rep n (0 : ℂ) 1 0).mulVec v ∈ U ∧ (rep n (0 : ℂ) 0 1).mulVec v ∈ U := by
    intro v hv
    have e : rep n (0 : ℂ) 1 0 = (-Complex.I) • spinMatrix n 0 + spinMatrix n 1 ∧
        rep n (0 : ℂ) 0 1 = (-Complex.I) • spinMatrix n 0 - spinMatrix n 1 := by
      constructor <;> ext i j <;>
        simp only [spinMatrix, rep, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.add_apply,
          Matrix.sub_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul] <;>
        split_ifs <;> grind [Complex.I_mul_I]
    rw [e.1, e.2, Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec]
    exact ⟨U.add_mem (U.smul_mem _ (hU 0 v hv)) (hU 1 v hv),
      U.sub_mem (U.smul_mem _ (hU 0 v hv)) (hU 1 v hv)⟩
  have hn : 0 < n := Nat.pos_of_ne_zero fun h => hv0 (funext fun i => (h ▸ i : Fin 0).elim0)
  have hlow : ∀ k, ∀ v ∈ U, v ≠ 0 → (∀ i : Fin n, k < (i : ℕ) → v i = 0) →
      Pi.single (⟨0, hn⟩ : Fin n) (1 : ℂ) ∈ U := by
    intro k
    induction k with
    | zero =>
      intro v hv hv0 hk
      have hv' : v = v ⟨0, hn⟩ • Pi.single (⟨0, hn⟩ : Fin n) (1 : ℂ) := funext fun i => by
        rcases Nat.eq_zero_or_pos (i : ℕ) with h | h
        · obtain rfl : i = ⟨0, hn⟩ := Fin.ext h
          simp
        · rw [hk i h, Pi.smul_apply, Pi.single_eq_of_ne (Fin.ne_of_val_ne h.ne'), smul_zero]
      have hne : v ⟨0, hn⟩ ≠ 0 := fun h => hv0 (by rw [hv', h, zero_smul])
      exact (U.smul_mem_iff hne).1 (hv' ▸ hv)
    | succ k ih =>
      intro v hv hv0 hk
      by_cases hlast : ∀ i : Fin n, (i : ℕ) = k + 1 → v i = 0
      · exact ih v hv hv0 fun i hi => (Nat.eq_or_lt_of_le (Nat.succ_le_of_lt hi)).elim
          (fun h => hlast i h.symm) (hk i)
      push Not at hlast
      obtain ⟨j, hj, hvj⟩ := hlast
      have happly : ∀ i : Fin n, (rep n (0 : ℂ) 1 0).mulVec v i =
          if h : (i : ℕ) + 1 < n then (((i : ℕ) + 1 : ℕ) : ℂ) * v ⟨i + 1, h⟩ else 0 := by
        intro i
        rw [Matrix.mulVec, dotProduct]
        split_ifs with h
        · rw [Finset.sum_eq_single ⟨(i : ℕ) + 1, h⟩]
          · simp [rep, Fin.ext_iff]
          · intro b _ hb
            have hb' : (b : ℕ) ≠ i + 1 := fun e => hb (Fin.ext e)
            simp [rep, hb']
          · simp
        · refine Finset.sum_eq_zero fun b _ => ?_
          have hb' : (b : ℕ) ≠ i + 1 := by omega
          simp [rep, hb']
      refine ih _ (hE v hv).1 (fun h0 => ?_) fun i hi => ?_
      · have h := (happly ⟨k, by omega⟩).symm.trans (congrFun h0 _)
        rw [dif_pos (show k + 1 < n by omega), Pi.zero_apply, mul_eq_zero] at h
        refine h.elim (Nat.cast_ne_zero.2 (Nat.succ_ne_zero k)) fun h => hvj ?_
        rw [show j = ⟨k + 1, by omega⟩ from Fin.ext hj]
        exact h
      · rw [happly]
        split_ifs with h
        · rw [hk ⟨(i : ℕ) + 1, h⟩ (Nat.succ_lt_succ hi), mul_zero]
        · rfl
  have h0 := hlow n v hv hv0 fun i hi => absurd i.2 (by omega)
  have hall : ∀ k (hk : k < n), Pi.single (⟨k, hk⟩ : Fin n) (1 : ℂ) ∈ U := by
    intro k
    induction k with
    | zero => exact fun _ => h0
    | succ k ih =>
      intro hk
      have h := (hE _ (ih (by omega))).2
      rw [Matrix.mulVec_single_one] at h
      have hcol : (rep n (0 : ℂ) 0 1).col ⟨k, by omega⟩ =
          (((n : ℤ) - 1 - (k : ℕ) : ℤ) : ℂ) • Pi.single (⟨k + 1, hk⟩ : Fin n) (1 : ℂ) := by
        funext i
        simp only [Matrix.col_apply, rep, Matrix.of_apply, Pi.smul_apply, Pi.single_apply,
          Fin.ext_iff, smul_eq_mul]
        split_ifs <;> first | omega | simp
      rw [hcol] at h
      exact (U.smul_mem_iff (Int.cast_ne_zero.2 (by omega))).1 h
  refine eq_top_iff.2 fun u _ => ?_
  rw [pi_eq_sum_univ' u]
  exact U.sum_mem fun i _ => U.smul_mem _ (hall i i.2)

/-- **The Killing normalised invariant of the spin representations of odd dimensions** is the sum
over all colourings of the threaded brackets at `A = exp (ħ / 16)`. -/
theorem eq_sum_threadValue_of_isKillingWordValue_spinRep {m J : ℕ}
    (L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m)
    (v : Fin m → ℝ → EuclideanSpace ℝ (Fin 3))
    (hv : ∀ i, Canon.IsFraming (L.toLink.toPeriodOne.curve i) (v i))
    (hf : ∀ i, (⟨L.toLink.toPeriodOne, v, hv⟩ : SpatialFramedLink).framingNumber i = L.framing i)
    (A : (PowerSeries ℂ)ˣ)
    (hA : (A : PowerSeries ℂ) = PowerSeries.rescale (1 / 16 : ℂ) (PowerSeries.exp ℂ))
    (x : PowerSeries ℂ)
    (hx : IsKillingWordValue (spinRep fun j : Fin J => 2 * (j : ℕ) + 1) L.toSphere x) :
    x = ∑ κ : Fin m → Fin J,
      threadValue A (⟨L.toLink.toPeriodOne, v, hv⟩ : SpatialFramedLink).toFramedLink
        fun i : Fin m => Polynomial.Chebyshev.S (PowerSeries ℂ) ((2 * (κ i : ℕ) : ℕ) : ℤ) := by
  classical
  let d : Fin J → ℕ := fun j => 2 * (j : ℕ) + 1
  let Φ : ((Σ j : Fin J, Fin (d j)) → ℂ) ≃ₗ[ℂ] ∀ j : Fin J, Fin (d j) → ℂ :=
    LinearEquiv.piCurry ℂ fun _ _ => ℂ
  let M : ∀ j : Fin J, LieAlgebra.SpecialLinear.sl (Fin 2) ℂ →ₗ[ℂ] Module.End ℂ (Fin (d j) → ℂ) :=
    fun j => killingBasis.constr ℂ fun a =>
      Matrix.toLinAlgEquiv' (killingScale • spinMatrix (d j) a)
  have hblock : ∀ y w j, Φ (spinRep d y w) j = M j y (Φ w j) := by
    intro y w j
    let P := (LinearMap.proj j).comp Φ.toLinearMap
    refine LinearMap.congr_fun (killingBasis.ext (f₁ := P.comp
      ((LinearMap.applyₗ w).comp (spinRep d).toLinearMap))
      (f₂ := (LinearMap.applyₗ (Φ w j)).comp (M j)) fun a => ?_) y
    funext i
    change spinRep d (killingBasis a) w ⟨j, i⟩ = M j (killingBasis a) (Φ w j) i
    simp only [M, Module.Basis.constr_basis, spinRep_killingBasis, Matrix.toLinAlgEquiv'_apply,
      Matrix.mulVec, dotProduct, Fintype.sum_sigma]
    rw [Finset.sum_eq_single j (fun b _ hb => Finset.sum_eq_zero fun c _ => by
      rw [Matrix.blockDiagonal'_apply_ne _ _ _ (Ne.symm hb), zero_mul]) (by simp)]
    exact Finset.sum_congr rfl fun c _ => by rw [Matrix.blockDiagonal'_apply_eq]; rfl
  let ρ : ∀ j : Fin J,
      LieAlgebra.SpecialLinear.sl (Fin 2) ℂ →ₗ⁅ℂ⁆ Module.End ℂ (Fin (d j) → ℂ) := fun j =>
    { M j with
      map_lie' := fun {y z} => LinearMap.ext fun u => by
        obtain ⟨w, rfl⟩ : ∃ w, Φ w j = u :=
          ⟨Φ.symm (Pi.single j u), by rw [LinearEquiv.apply_symm_apply, Pi.single_eq_same]⟩
        change M j ⁅y, z⁆ (Φ w j) = M j y (M j z (Φ w j)) - M j z (M j y (Φ w j))
        simp only [← hblock, LieHom.map_lie, LieRing.of_associative_ring_bracket,
          LinearMap.sub_apply, Module.End.mul_apply, map_sub, Pi.sub_apply] }
  refine eq_sum_threadValue_of_isKillingWordValue ρ (fun j U hU => ?_)
    (fun j => Module.finrank_fin_fun ℂ) Φ (spinRep d) hblock L hv hf A hA hx
  refine eq_bot_or_eq_top_of_forall_spinMatrix_mem U fun a u hu =>
    (U.smul_mem_iff killingScale_ne_zero).1 ?_
  have h := hU (killingBasis a) u hu
  change M j (killingBasis a) u ∈ U at h
  rw [show M j (killingBasis a) = Matrix.toLinAlgEquiv' (killingScale • spinMatrix (d j) a) from
    killingBasis.constr_basis ℂ _ a, Matrix.toLinAlgEquiv'_apply, Matrix.smul_mulVec] at h
  exact h

end Spin

end QuantumInvariant

end
