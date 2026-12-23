/-
The PSU(n) invariant as the number of the root lattice colour of a surgery presentation.
-/
import Canon.Bridge.Proofs.QuantumLie.ClosureValue
import Canon.Bridge.Proofs.QuantumLie.PSUModular
import Canon.Bridge.Proofs.ReshetikhinTuraev.Surgery
import Canon.Bridge.Proofs.WRT.PerturbativePSU.SplitUnionValue
import Canon.Lemmas.RootSystem.HighestExists
import Canon.Other.Proofs.Lemmas.QuantumInvariant.PeriodicTorus.LevelDictionary
import Canon.WRT.PerturbativeInvariant.Proofs.PSUWeight

/-!
# The values of the `PSU(n)` invariant on framed links

At a level the Kirby colour of `PSU(n)` is the colour of the other part of the library whose coefficients are
the quantum dimensions of the weights of the alcove in the root lattice.  If it is a Kirby colour
there, its normalised values on framed links are one number for each link, multiply under split
union, are kept by Kirby moves and are the values of the invariant on surgery presentations.

## Main definitions

* `WRT.psuColour m p`: the colour of the weights of the alcove in the root lattice.

## Main results

* `WRT.isPSUValue_iff_isKirbyColourValue`
* `WRT.isPSULinkValue_of_isKirbyColour`
-/

noncomputable section

open scoped Manifold ContDiff
open Metric QuantumGroup QuantumInvariant

namespace WRT

open Canon.CartanDatum (suLevelRoot)

open Classical in
/-- The colour whose coefficient at a weight of the alcove of `p` in the root lattice is its
quantum dimension at the root of the level. -/
def psuColour (m p : ℕ) : Canon.CartanDatum.Colour (Fin m) ℂ :=
  ∑ w ∈ (Fintype.piFinset fun _ : Fin m => Finset.range p) with
      (fun i => (w i : ℤ)) ∈ (Canon.CartanDatum.typeA m).fundamentalAlcove p ∧
        (fun i => (w i : ℤ)) ∈
          LinearMap.range (Canon.CartanDatum.typeA m).weightLattice.rootHom,
    Finsupp.single w ((Canon.CartanDatum.typeA m).weylQuantumDimension
      ((Canon.CartanDatum.typeA m).quantumParameter
        ((Canon.CartanDatum.typeA m).kirbyLevelRoot p)) w)

open Classical in
/-- Above `m + 1` the colour has the quantum dimensions at all weights of the alcove in the root
lattice and is zero elsewhere. -/
theorem psuColour_apply {m p : ℕ} [NeZero m] (hp : m + 1 < p) (w : Fin m → ℕ) :
    psuColour m p w =
      if (fun i => (w i : ℤ)) ∈ (Canon.CartanDatum.typeA m).fundamentalAlcove p ∧
          (fun i => (w i : ℤ)) ∈
            LinearMap.range (Canon.CartanDatum.typeA m).weightLattice.rootHom
      then (Canon.CartanDatum.typeA m).weylQuantumDimension
        ((Canon.CartanDatum.typeA m).quantumParameter
          ((Canon.CartanDatum.typeA m).kirbyLevelRoot p)) w
      else 0 := by
  obtain ⟨k, rfl⟩ : ∃ k, p = k + (m + 1) := ⟨p - (m + 1), by omega⟩
  simp only [psuColour, Finsupp.finsetSum_apply, Finsupp.single_apply, Finset.sum_ite_eq',
    Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
  refine if_congr ⟨fun h => h.2, fun h => ⟨fun i => ?_, h⟩⟩ rfl rfl
  have := (Canon.CartanDatum.TypeA.mem_fundamentalAlcove_iff_sum_le k w).1 h.1
  have := Finset.single_le_sum (fun j _ => Nat.zero_le (w j)) (Finset.mem_univ i)
  omega

variable {m k N : ℕ} [NeZero m]
  {ρ : Uq (RatFunc ℂ) (Lie.ratParam ^ (CartanDatum.typeA m).index)
      (RootDatum.rootLattice (CartanDatum.typeA m)) →ₐ[RatFunc ℂ]
    Matrix (Fin N) (Fin N) (RatFunc ℂ)}
  {col : Fin N → Fin m → ℤ} {w₀ : List (Fin m)}

open Classical in
/-- The level invariant of a word is the value of its closure in the colour of the root
lattice. -/
theorem isColourValue_linkValue (hk : 0 < k)
    (hmod : Lie.IsLevelValue.IsModule (CartanDatum.typeA m) k ρ col w₀) {n : ℕ}
    (w : List (Fin (n - 1) × Bool)) :
    (Canon.CartanDatum.typeA m).IsColourValue
      ((Canon.CartanDatum.typeA m).kirbyLevelRoot (k + (m + 1))) (Canon.BraidGroup.ofWord w)
      (ReshetikhinTuraev.Component.mk w) (fun _ => psuColour m (k + (m + 1)))
      (Lie.IsLevelValue.linkValue (CartanDatum.typeA m) k (IsPSUValue.rootWeights (m + 1)) ρ col
        (braiding (CartanDatum.typeA m) Lie.ratParam ρ ρ w₀) w) := by
  obtain ⟨hρ, hw₀, hlev⟩ := hmod
  have hm : 1 ≤ m := NeZero.one_le
  have hfin : (CartanDatum.typeA m).IsFiniteType := CartanDatum.isFiniteType_typeA m
  have hC : (CartanDatum.typeA m).IsSimple := ⟨hfin,
    CartanDatum.isIndecomposable_typeA hm, ⟨⟨0, hm⟩, rfl⟩⟩
  have hd : ∃ i, (CartanDatum.typeA m).d i = 1 := ⟨⟨0, hm⟩, rfl⟩
  obtain ⟨σ, hσ⟩ := exists_equiv_weightWord_apply _ hw₀
  have hneg : ∀ b : Fin m → ℕ, (-(CartanDatum.typeA m).weightWord w₀ fun i => (b i : ℤ)) =
      fun i => (b (σ i) : ℤ) := fun b => funext fun i => by rw [Pi.neg_apply, hσ, neg_neg]
  have hroot : ∀ b : Fin m → ℕ,
      (fun i => (b i : ℤ)) ∈ LinearMap.range (Canon.CartanDatum.typeA m).weightLattice.rootHom ↔
        (-(CartanDatum.typeA m).weightWord w₀ fun i => (b i : ℤ)) ∈
          IsPSUValue.rootWeights (m + 1) := by
    intro b
    have h1 := (CartanDatum.typeA m).mem_range_rootHom_toOther_iff fun i => (b i : ℤ)
    rw [CartanDatum.toOther_typeA] at h1
    refine h1.trans (Iff.trans ?_ IsPSUValue.mem_rootWeights_iff.symm)
    constructor
    · rintro ⟨β, hβ⟩
      refine ⟨-(CartanDatum.typeA m).wordProd w₀ (Finsupp.equivFunOnFinite.symm β), ?_⟩
      rw [CartanDatum.toWeight_neg, CartanDatum.toWeight_wordProd,
        Finsupp.coe_equivFunOnFinite_symm, hβ]
    · rintro ⟨β, hβ⟩
      refine ⟨(CartanDatum.typeA m).wordProd w₀.reverse (Finsupp.equivFunOnFinite.symm (-β)), ?_⟩
      rw [CartanDatum.toWeight_wordProd, Finsupp.coe_equivFunOnFinite_symm,
        CartanDatum.toWeight_neg, hβ, neg_neg,
        (CartanDatum.typeA m).weightWord_reverse_weightWord]
  have halc : ∀ b : Fin m → ℕ,
      (fun i => (b i : ℤ)) ∈ (Canon.CartanDatum.typeA m).fundamentalAlcove (k + (m + 1)) ↔
        (-(CartanDatum.typeA m).weightWord w₀ fun i => (b i : ℤ)) ∈
          (CartanDatum.typeA m).levelWeights k := by
    intro b
    rw [Canon.CartanDatum.TypeA.mem_fundamentalAlcove_iff_sum_le,
      CartanDatum.typeA_mem_levelWeights_iff hm, hneg, σ.sum_comp fun i => (b i : ℤ)]
    exact ⟨fun h => ⟨fun i => Int.natCast_nonneg _, by exact_mod_cast h⟩,
      fun h => by exact_mod_cast h.2⟩
  set ζ := (Canon.CartanDatum.typeA m).kirbyLevelRoot (k + (m + 1)) with hζ
  have hparam : Lie.IsLevelValue.param (CartanDatum.typeA m) k = (ζ : ℂ) := by
    rw [hζ, Canon.CartanDatum.kirbyLevelRoot_typeA]
    exact CartanDatum.exp_level_typeA hC k
  let S := (Fintype.piFinset fun _ : Fin m => Finset.range (k + (m + 1))).filter fun b =>
    (fun i => (b i : ℤ)) ∈ (Canon.CartanDatum.typeA m).fundamentalAlcove (k + (m + 1)) ∧
      (fun i => (b i : ℤ)) ∈ LinearMap.range (Canon.CartanDatum.typeA m).weightLattice.rootHom
  have hmem : ∀ b, b ∈ S ↔
      (-(CartanDatum.typeA m).weightWord w₀ fun i => (b i : ℤ)) ∈
          (CartanDatum.typeA m).levelWeights k ∧
        (-(CartanDatum.typeA m).weightWord w₀ fun i => (b i : ℤ)) ∈
          IsPSUValue.rootWeights (m + 1) := by
    intro b
    simp only [S, Finset.mem_filter, ← halc, ← hroot, Fintype.mem_piFinset, Finset.mem_range]
    refine ⟨fun h => h.2, fun h => ⟨fun i => ?_, h⟩⟩
    have := (Canon.CartanDatum.TypeA.mem_fundamentalAlcove_iff_sum_le k b).1 h.1
    have := Finset.single_le_sum (fun j _ => Nat.zero_le (b j)) (Finset.mem_univ i)
    omega
  have h := isColourValue_eval_braidValue hρ hw₀ hd w ζ (fun _ => psuColour m (k + (m + 1)))
    (fun _ => S) (fun _ b hb => ?_) (fun _ b hb => hlev ((hmem b).1 hb).1)
    (fun _ => Lie.IsLevelValue.colour (CartanDatum.typeA m) k (IsPSUValue.rootWeights (m + 1))
      ρ col) (fun _ μ hμ => ?_) fun _ b hb => ?_
  · rw [CartanDatum.toOther_typeA] at h
    rw [Lie.IsLevelValue.linkValue, hparam]
    exact h
  · rw [Finsupp.mem_support_iff, psuColour_apply (by omega)] at hb
    have hP := (ite_ne_right_iff.1 hb).1
    exact (hmem b).2 ⟨(halc b).1 hP.1, (hroot b).1 hP.2⟩
  · rw [Lie.IsLevelValue.colour, ite_ne_right_iff] at hμ
    have hpos := ((CartanDatum.typeA_mem_levelWeights_iff hm).1 hμ.1.1).1
    have he : (-(CartanDatum.typeA m).weightWord w₀
        fun i => ((μ (σ.symm i)).toNat : ℤ)) = μ := by
      rw [hneg]
      funext i
      simp [Int.toNat_of_nonneg (hpos _)]
    exact ⟨_, (hmem _).2 (he.symm ▸ hμ.1), he⟩
  · obtain ⟨hl, hL⟩ := (hmem b).1 hb
    obtain ⟨h1, h2⟩ := eval_quantumDim hρ hw₀ hd ζ b (hlev hl)
    rw [Lie.IsLevelValue.colour, if_pos ⟨hl, hL⟩, psuColour_apply (by omega),
      if_pos ⟨(halc b).2 hl, (hroot b).2 hL⟩]
    exact ⟨h1, h2⟩

/-- The surgery formula of a word that presents a manifold is the normalised value of a framed
link presenting every bundled copy of it. -/
theorem exists_isKirbyColourValue_formula (hk : 0 < k)
    (hΩ : (Canon.CartanDatum.typeA m).IsKirbyColour
      ((Canon.CartanDatum.typeA m).kirbyLevelRoot (k + (m + 1))) (psuColour m (k + (m + 1))))
    (hmod : Lie.IsLevelValue.IsModule (CartanDatum.typeA m) k ρ col w₀)
    {n : ℕ} {w : List (Fin (n - 1) × Bool)}
    {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
    (hs : Braid.IsClosureSurgery w M o) {T : Canon.ClosedOrientedManifold 3}
    (hT : o.Diffeomorphic (Manifold.Orientation.ofOther T.orientation)) :
    ∃ F : Canon.SpatialFramedLink, T.IsPresentedBy F ∧
      F.IsKirbyColourValue (Canon.CartanDatum.typeA m)
        ((Canon.CartanDatum.typeA m).kirbyLevelRoot (k + (m + 1))) (psuColour m (k + (m + 1)))
        (Lie.IsLevelValue.formula (CartanDatum.typeA m) k (IsPSUValue.rootWeights (m + 1)) ρ col
          (braiding (CartanDatum.typeA m) Lie.ratParam ρ ρ w₀) w) := by
  classical
  obtain ⟨c, L, e, hcl, hsur⟩ := hs
  have hD := hΩ.1.1.1
  obtain ⟨L₀, v, hv, g, hiso, hlab, heg, hfr⟩ := hcl.exists_isLabelledClosure
  have hLF : L.IsotopicB
      (Knot.IntFramedLink.ofPeriodOne ⟨L₀.toPeriodOne, v, hv⟩ (Equiv.refl (Fin c))).toSphere := by
    refine Knot.IntFramedLink.isotopicB_of_toLink ?_ fun i => hfr i
    refine hiso.trans (Knot.Link.IsotopicB.of_eq ?_)
    exact (congrArg Knot.Link.toSphere (Knot.Link.ofPeriodOne_toPeriodOne L₀)).symm
  have hy : (Canon.CartanDatum.typeA m).IsLinkColourValue
      ((Canon.CartanDatum.typeA m).kirbyLevelRoot (k + (m + 1))) ⟨L₀.toPeriodOne, v, hv⟩
      (fun _ => psuColour m (k + (m + 1)))
      (Lie.IsLevelValue.linkValue (CartanDatum.typeA m) k (IsPSUValue.rootWeights (m + 1)) ρ col
        (braiding (CartanDatum.typeA m) Lie.ratParam ρ ρ w₀) w) := by
    refine ⟨hD, n, _, g, hlab, ?_⟩
    have h' := (isColourValue_linkValue hk hmod w).rename hD
      (Equiv.ofBijective e hcl.bijective).symm
    have hcomp : (Equiv.ofBijective e hcl.bijective).symm ∘ ReshetikhinTuraev.Component.mk w = g :=
      funext fun p => (Equiv.symm_apply_eq _).2 (heg p).symm
    rw [hcomp] at h'
    exact h'
  refine ⟨⟨L₀.toPeriodOne, v, hv⟩, hsur.isPresentedBy_other hT hLF rfl fun i => rfl, _,
    fun ε => Lie.IsLevelValue.linkValue (CartanDatum.typeA m) k (IsPSUValue.rootWeights (m + 1))
      ρ col (braiding (CartanDatum.typeA m) Lie.ratParam ρ ρ w₀)
      ([(0, decide (ε = 1))] : List (Fin (2 - 1) × Bool)), hy, fun ε => ?_, ?_⟩
  · set u : List (Fin (2 - 1) × Bool) := [(0, decide (ε = 1))] with hu
    have h1 : ∀ a b : ReshetikhinTuraev.Component u, a = b := by
      intro a b
      obtain ⟨a, rfl⟩ := ReshetikhinTuraev.Component.mk_surjective u a
      obtain ⟨b, rfl⟩ := ReshetikhinTuraev.Component.mk_surjective u b
      exact Braid.component_kink_eq _ a b
    let r : ReshetikhinTuraev.Component u ≃ Unit :=
      ⟨fun _ => (), fun _ => ReshetikhinTuraev.Component.mk u 0, fun a => h1 _ a, fun _ => rfl⟩
    have hσ : Canon.BraidGroup.ofWord u = Canon.BraidGroup.σ (n := 2) 0 ^ (ε : ℤ) := by
      rcases Int.units_eq_one_or ε with rfl | rfl <;>
        simp [hu, Canon.BraidGroup.ofWord, Canon.BraidGroup.σ]
      · exact (zpow_one _).symm
      · exact (zpow_neg_one _).symm
    have h := (isColourValue_linkValue hk hmod u).rename hD r
    rw [hσ] at h
    obtain ⟨x, hx0, hx⟩ := hΩ.2 ε
    obtain ⟨-, value, hval, he⟩ := h
    obtain ⟨-, value', hval', he'⟩ := id hx
    refine ⟨?_, ⟨hx.1, value, hval, he⟩⟩
    beta_reduce
    rwa [show Lie.IsLevelValue.linkValue _ k _ ρ col _ u = x from he.trans (.trans
      (Finset.sum_congr rfl fun f hf => congrArg _ ((hval f hf).unique hD (hval' f hf))) he'.symm)]
  · rw [Lie.IsLevelValue.formula, hcl.posInertia_linkingMatrix, hcl.negInertia_linkingMatrix,
      ← hLF.posInertia_linkingMatrix_eq, ← hLF.negInertia_linkingMatrix_eq]
    erw [Knot.IntFramedLink.posInertia_linkingMatrix_ofPeriodOne,
      Knot.IntFramedLink.negInertia_linkingMatrix_ofPeriodOne]
    simp

/-- At a level prime to `n` the values of the invariant of a closed connected manifold are the
values of the root lattice colour on each presentation. -/
theorem isPSUValue_iff_isKirbyColourValue {p : ℕ} (hmp : m + 1 < p) (hp : p.Coprime (m + 1))
    (hΩ : (Canon.CartanDatum.typeA m).IsKirbyColour
      ((Canon.CartanDatum.typeA m).kirbyLevelRoot p) (psuColour m p))
    {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    (o : Manifold.Orientation (𝓡 3) M) {T : Canon.ClosedOrientedManifold 3}
    (hT : o.Diffeomorphic (Manifold.Orientation.ofOther T.orientation))
    {F : Canon.SpatialFramedLink} (hF : T.IsPresentedBy F) (s : ℂ) :
    IsPSUValue (m + 1) p M o s ↔ F.IsKirbyColourValue (Canon.CartanDatum.typeA m)
      ((Canon.CartanDatum.typeA m).kirbyLevelRoot p) (psuColour m p) s := by
  obtain ⟨k, rfl⟩ : ∃ k, p = k + (m + 1) := ⟨p - (m + 1), by omega⟩
  have hk : 0 < k := by omega
  obtain ⟨x, hx⟩ := Canon.SpatialFramedLink.exists_isKirbyColourValue hΩ F
  -- every value of the invariant is that of `F`
  have key : ∀ z, IsPSUValue (m + 1) (k + (m + 1)) M o z → z = x := by
    rintro z ⟨-, -, -, -, -, N, ρ, col, w₀, n, w, hmod, -, hw, rfl⟩
    simp only [Nat.add_sub_cancel] at hmod ⊢
    obtain ⟨F', hF', hv⟩ := exists_isKirbyColourValue_formula hk hΩ hmod hw hT
    exact (hF'.isKirbyEquivalent hF).isKirbyColourValue_eq hΩ hv hx
  refine ⟨fun h => key s h ▸ hx, fun h => ?_⟩
  obtain rfl := h.unique hx
  -- some value exists
  obtain ⟨n, w, hw⟩ := Braid.exists_isClosureSurgery o
  have hm : 1 ≤ m := NeZero.one_le
  have hC : (CartanDatum.typeA m).IsSimple := ⟨CartanDatum.isFiniteType_typeA m,
    CartanDatum.isIndecomposable_typeA hm, ⟨⟨0, hm⟩, rfl⟩⟩
  obtain ⟨w₀, hw₀⟩ := hC.1.exists_isLongestWord
  have hfin := (CartanDatum.typeA m).finite_levelWeights
    ⟨_, hC.1.isGreatest_highestRoot hC.2.1⟩ k
  obtain ⟨N, ρ, col, hρ, hcol⟩ := exists_isHighestWeightSum (CartanDatum.typeA m) Lie.ratParam hC.1
    (fun j hj => QuantumInvariant.pow_index_pow_ne_one (CartanDatum.typeA m) Lie.ratParam hC.1
      QuantumInvariant.not_isOfFinOrder_ratFuncX j hj)
    hfin.toFinset fun μ hμ => (hfin.mem_toFinset.1 hμ).2.2.1
  have hmod : Lie.IsLevelValue.IsModule (CartanDatum.typeA m) k ρ col w₀ :=
    ⟨hρ, hw₀, fun μ hμ => (hcol μ).1 (hfin.mem_toFinset.2 hμ)⟩
  have hval : IsPSUValue (m + 1) (k + (m + 1)) M o
      (Lie.IsLevelValue.formula (CartanDatum.typeA m) k (IsPSUValue.rootWeights (m + 1)) ρ col
        (braiding (CartanDatum.typeA m) Lie.ratParam ρ ρ w₀) w) := by
    have hmodular := IsPSUValue.isModular hp hmod
    refine ⟨by omega, by omega, ?_⟩
    simp only [Nat.add_sub_cancel]
    exact ⟨hC, hk, fun i => AddSubgroup.subset_closure ⟨i, rfl⟩, N, ρ, col, w₀, n, w, hmod,
      Or.inr hmodular, hw, rfl⟩
  exact key _ hval ▸ hval

/-- **The root lattice colours give the `PSU(n)` invariant of presentations.**  If they are Kirby
colours at large primes, their normalised values are one number for each link, multiply under
split union, are kept by Kirby moves and are the values of the invariant. -/
theorem isPSULinkValue_of_isKirbyColour {P : ℕ}
    (hΩ : ∀ p : ℕ, p.Prime → P < p → (Canon.CartanDatum.typeA m).IsKirbyColour
      ((Canon.CartanDatum.typeA m).kirbyLevelRoot p) (psuColour m p)) :
    IsPSULinkValue (m + 1) fun p F v => F.IsKirbyColourValue (Canon.CartanDatum.typeA m)
      ((Canon.CartanDatum.typeA m).kirbyLevelRoot p) (psuColour m p) v := by
  refine ⟨max P (m + 1), fun p hp hlt => ?_⟩
  have hK := hΩ p hp ((le_max_left _ _).trans_lt hlt)
  have hmp : m + 1 < p := (le_max_right _ _).trans_lt hlt
  refine ⟨fun F => ?_, fun A U C x y h hx hy => h.isKirbyColourValue_mul hx hy,
    fun A C x h hx => ?_, fun M hM F _ T hT hF s => ?_⟩
  · obtain ⟨v, hv⟩ := Canon.SpatialFramedLink.exists_isKirbyColourValue hK F
    exact ⟨v, hv, fun v' hv' => hv'.unique hv⟩
  · obtain ⟨y, hy⟩ := Canon.SpatialFramedLink.exists_isKirbyColourValue hK C
    exact (h.isKirbyColourValue_eq hK hx hy) ▸ hy
  · obtain ⟨-, _, _, _, -, -⟩ := id hM
    obtain ⟨-, _, _, -, _, -⟩ := id hM
    exact isPSUValue_iff_isKirbyColourValue hmp
      (Nat.coprime_of_lt_prime (by omega) hmp hp) hK
      M.orientation hT hF s

end WRT

end
