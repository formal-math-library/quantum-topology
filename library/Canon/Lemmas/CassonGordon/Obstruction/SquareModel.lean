/-
No closed model from the square of the Fermat surface and covers of discs.
-/
import Canon.Lemmas.CassonGordon.Obstruction.Contradiction
import Canon.Lemmas.CassonGordon.Obstruction.FreePart
import Canon.Lemmas.CassonGordon.Obstruction.FreeValues

/-!
# The closed model from the square of the Fermat surface

A cyclic group of order `p ^ (a + 1)` acts on a closed 4-manifold so that all weights see one
signature.  The manifold is cut into the translates of a quotient of a part of the square of the
Fermat surface of degree `d²` by the subgroup of index `p`, and `d ^ 4` equivariantly embedded
copies of a free cover of a space without rational cohomology of degree two, with a bounded
primitive signature.  This is impossible.

## Main results

* `Knot.CassonGordon.exists_pow_eq_of_orderOf_eq`: a generator above an element of order `p`.
* `Knot.CassonGordon.false_of_squareModel`.
-/

open Set Function Pointwise AlgebraicTopology LinearMap.BilinForm

noncomputable section

namespace Knot.CassonGordon

/-- In a cyclic group of order `p ^ (a + 1)` an element of order `p` is the `p ^ a`-th power of a
generator. -/
theorem exists_pow_eq_of_orderOf_eq {G : Type*} [Group G] [Fintype G] [IsCyclic G] {p a : ℕ}
    (hp : p.Prime) (hcard : Fintype.card G = p ^ (a + 1)) {k : G} (hk : orderOf k = p) :
    ∃ g : G, orderOf g = p ^ (a + 1) ∧ g ^ p ^ a = k := by
  obtain ⟨g₀, hg₀⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := G)
  rw [Nat.card_eq_fintype_card, hcard] at hg₀
  have hfin : IsOfFinOrder g₀ := isOfFinOrder_of_finite g₀
  have hgen : Subgroup.zpowers g₀ = ⊤ := Subgroup.eq_top_of_card_eq _ (by
    rw [Nat.card_zpowers, hg₀, Nat.card_eq_fintype_card, hcard])
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, g₀ ^ m = k :=
    hfin.mem_powers_iff_mem_zpowers.2 (hgen ▸ Subgroup.mem_top k)
  have h1 : p ^ (a + 1) ∣ m * p := by
    rw [← hg₀, orderOf_dvd_iff_pow_eq_one, pow_mul]
    conv_lhs => arg 2; rw [← hk]
    exact pow_orderOf_eq_one _
  obtain ⟨c, rfl⟩ : p ^ a ∣ m := by
    rw [pow_succ] at h1
    exact Nat.dvd_of_mul_dvd_mul_right hp.pos h1
  refine ⟨g₀ ^ c, ?_, by rw [← pow_mul, mul_comm c]⟩
  have : Fact p.Prime := ⟨hp⟩
  refine orderOf_eq_prime_pow (fun h => ?_) ?_
  · rw [← pow_mul, mul_comm c] at h
    rw [h, orderOf_one] at hk
    exact hp.one_lt.ne hk
  · rw [← pow_mul, mul_comm, pow_mul, ← hg₀, pow_orderOf_eq_one, one_pow]

/-- **No closed model from the square of the Fermat surface.** -/
theorem false_of_squareModel {d p a : ℕ} [NeZero (d ^ 2)] [Fact (1 < d ^ 2)] (hd : Odd d)
    (hd₅ : 5 ≤ d) (hp : p.Prime) (hpd : p ∣ d) {G : Type} [CommGroup G] [Fintype G] [IsCyclic G]
    (hcard : Fintype.card G = p ^ (a + 1)) {X : Type} [TopologicalSpace X] [T2Space X]
    [CompactSpace X] [MulAction G X] [ContinuousConstSMul G X]
    {O : singularChain X 4 → X → Prop} (hO : IsOrientation O)
    (hg : ∀ g : G, MapsOrientation ((Homeomorph.smul g : X ≃ₜ X) : C(X, X)) O O)
    (hfree : ∀ (g : G) (x : X), g • x = x → g = 1)
    (hall : ∀ w : MonoidAlgebra ℚ G, IsUnit w → w.mapDomain (·⁻¹) = w →
      (Fintype.card G : ℤ) * ((Oriented.selfPairing hO (k := 2) rfl).weighted
          (cohomologyRep G X 2) w).signatureOn ⊤ =
        (MonoidAlgebra.circulantForm w).signatureOn ⊤ *
          (Oriented.selfPairing hO (k := 2) rfl).signatureOn ⊤)
    -- the free part
    {k₀ : G} (hk₀ : orderOf k₀ = p) {W : Set (SquareSurface (d ^ 2) 2)} {π : C(↥W, X)}
    (hπ : _root_.CassonGordon.IsOrbitMap W π
      ↥(Subgroup.zpowers (Multiplicative.ofAdd (p : ZMod (d ^ 2)))))
    (hor : MapsOrientation (subsetInclusion W) (pullbackOrientation π O)
      SquareSurface.chainOrientation)
    (hW : ∀ x ∈ W, Multiplicative.ofAdd (1 : ZMod (d ^ 2)) • x ∈ W) (hWtop : classesIn W 2 = ⊤)
    (hπγ : ∀ (x : ↥W) (h : Multiplicative.ofAdd (1 : ZMod (d ^ 2)) • (x : SquareSurface (d ^ 2) 2) ∈ W),
      π ⟨_, h⟩ = k₀ • π x)
    (hdisj : ∀ g ∉ Subgroup.zpowers k₀, Disjoint (range π) (g • range π))
    -- the copies of the cover
    {B Y : Type} [TopologicalSpace B] [MulAction G B] [TopologicalSpace Y] [T2Space Y]
    [Subsingleton (singularCohomologyB ℚ Y ℚ 2)] {q : C(B, Y)} (hq : IsLocalHomeomorph q)
    (hqs : Surjective q) (hqf : ∀ x y : B, q x = q y ↔ ∃ g : G, g • y = x)
    {j : ZMod (d ^ 2) × ZMod (d ^ 2) → C(B, X)} (hj : ∀ i, Topology.IsOpenEmbedding (j i))
    (hje : ∀ i (g : G) (x : B), j i (g • x) = g • j i x)
    (hjd : Pairwise (onFun Disjoint fun i => range (j i)))
    (hUj : ∀ i, Disjoint (⋃ g : G, g • range π) (range (j i)))
    (hprim : ∀ (g : G) i, orderOf g = p ^ (a + 1) →
      ((Oriented.selfPairing hO (k := 2) rfl).signatureOn (classesIn (range (j i)) 2 ⊓
        _root_.CassonGordon.primitivePart (p ^ (a + 1)) (cohomologyRep G X 2 g))).natAbs ≤
          (p ^ (a + 1)).totient)
    -- the seam
    {S : Set X} (hS : IsOpen S) (hcov : (⋃ g : G, g • range π) ∪ (⋃ i, range (j i)) ∪ S = univ)
    (hext : ∀ b ∈ singularCocyclesB ℚ X ℚ 2, b ∈ coboundariesOn (⋃ g : G, g • range π) 2 →
      b ∈ coboundariesOn (⋃ i, range (j i)) 2 → b ∈ coboundariesOn S 2) : False := by
  classical
  obtain ⟨g, hgord, hgk⟩ := exists_pow_eq_of_orderOf_eq hp hcard hk₀
  obtain ⟨ε, hε, hval⟩ := exists_signatureOn_fixedPart_sub (d := d) hpd
  obtain ⟨hgen, hγ⟩ := zpowers_ofAdd_sup_eq_top (N := d ^ 2) p
  have hfp := freePart_defect hO hg
    (SquareSurface.isOrientation_chainOrientation (N := d ^ 2) (b := 2)) (by norm_num)
    (k := 2) rfl (⟨1, rfl⟩ : Even 2) _ hgen (k₀ := k₀) (by rw [hk₀]; exact hγ) hπ hor hW hWtop
    hπγ hdisj
  have hindex : (Subgroup.zpowers k₀).index = p ^ a := by
    have h := (Subgroup.zpowers k₀).card_mul_index
    rw [Nat.card_zpowers, hk₀, Nat.card_eq_fintype_card, hcard, pow_succ'] at h
    exact mul_left_cancel₀ hp.ne_zero h
  rw [hk₀, hindex, hval] at hfp
  have hopen : IsOpen (⋃ g : G, g • range π) :=
    isOpen_iUnion fun g => hπ.isLocalHomeomorph.isOpenMap.isOpen_range.smul g
  have hinv : ∀ h : G, h • (⋃ g : G, g • range π) = ⋃ g : G, g • range π := fun h => by
    rw [smul_set_iUnion]
    exact (iUnion_congr fun g => smul_smul h g _).trans
      ((Equiv.mulLeft h).surjective.iUnion_comp fun g => g • range π)
  have hinv' : ∀ i (h : G), h • range (j i) = range (j i) := fun i h => by
    ext x
    rw [mem_smul_set_iff_inv_smul_mem]
    exact ⟨fun ⟨y, hy⟩ => ⟨h • y, by rw [hje, hy, smul_inv_smul]⟩,
      fun ⟨y, hy⟩ => ⟨h⁻¹ • y, by rw [hje, hy]⟩⟩
  -- the invariant classes of the copies
  have hfix : ∀ i, (Oriented.selfPairing hO (k := 2) rfl).signatureOn
      (classesIn (range (j i)) 2 ⊓ fixedPart ⊤ (cohomologyRep G X 2)) = 0 := fun i => by
    let e : B ≃ₜ ↥(range (j i)) := (hj i).isEmbedding.toHomeomorph
    have he : ∀ x, (e x : X) = j i x := fun x => rfl
    have hef : ∀ y : ↥(range (j i)), j i (e.symm y) = y := fun y => by
      rw [← he, e.apply_symm_apply]
    refine _root_.CassonGordon.signatureOn_inf_fixedPart_eq_zero (π := q.comp e.symm) (i := 1)
      ⟨(hj i).isOpen_range, fun h x hx => (hinv' i h).le (smul_mem_smul_set hx),
        fun h x _ => hfree h x, hq.comp e.symm.isLocalHomeomorph, fun x y => ?_⟩
      (hqs.comp e.symm.surjective) hO (by norm_num) rfl
    show q (e.symm x) = q (e.symm y) ↔ _
    rw [hqf]
    exact exists_congr fun h => by rw [← (hj i).injective.eq_iff, hje, hef, hef]
  subst hgk
  exact false_of_model hO hg hall hd hd₅ hp hpd hcard hgord (ι := ZMod (d ^ 2) × ZMod (d ^ 2))
    (by rw [Fintype.card_prod, ZMod.card, ← sq]) hopen (fun i => (hj i).isOpen_range) hS hcov hUj
    hjd hinv hinv' hext hfix (fun i => hprim g i hgord) hε hfp

end Knot.CassonGordon
