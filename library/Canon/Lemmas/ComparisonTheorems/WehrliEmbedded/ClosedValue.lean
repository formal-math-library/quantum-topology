/-
The value of a closed surface with dots, a polynomial over the field with two elements.
-/
import Canon.Lemmas.ComparisonTheorems.WehrliEmbedded.NeckPieces
import Canon.Lemmas.Jordan.Arc
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Basic

/-!
# The value of a closed dotted surface in `𝔽₂[t]`

A closed surface in space with dots on it has as value the product over its components of a
polynomial over the field with two elements: `t ^ m` for a sphere with `2 m + 1` dots, and `0` for a
sphere with an even number of dots and for a component of positive genus.  The value respects the
sphere, dot and neck-cutting relations, and `t` is the value of a sphere with three dots.

## Main definitions and results

* `ComparisonTheorems.WehrliEmbedded.closedValue F P`: the value of `F` with dots at the points of `P`.
* `closedValue_image`: it does not change under embeddings.
* `closedValue_of_sphere`, `closedValue_of_neck`: the relations.
-/

open Set AlgebraicTopology Topology Module Polynomial FurtherNotions

noncomputable section

namespace ComparisonTheorems.WehrliEmbedded

/-- The value of a closed connected surface of Euler characteristic `χ` with `n` dots. -/
def closedFactor (χ : ℤ) (n : ℕ) : (ZMod 2)[X] :=
  if χ = 2 ∧ Odd n then X ^ (n / 2) else 0

/-- **The value of a closed surface** `F` with dots at the points of `P`. -/
def closedValue (F P : Set (ℂ × ℝ)) : (ZMod 2)[X] :=
  ∏ᶠ K ∈ pieces F, closedFactor (eulerCharacteristic K) (P ∩ K).ncard

/-- The value of a connected surface. -/
theorem closedValue_of_isConnected {F P : Set (ℂ × ℝ)} (h : IsConnected F) :
    closedValue F P = closedFactor (eulerCharacteristic F) (P ∩ F).ncard := by
  rw [closedValue, pieces_of_isConnected h, finprod_mem_singleton]

/-- The value of the empty surface is `1`. -/
theorem closedValue_empty (P : Set (ℂ × ℝ)) : closedValue ∅ P = 1 := by
  rw [closedValue, pieces, image_empty, finprod_mem_empty]

/-- Only the dots on the surface matter. -/
theorem closedValue_congr {F P Q : Set (ℂ × ℝ)} (h : ∀ x ∈ F, x ∈ P ↔ x ∈ Q) :
    closedValue F P = closedValue F Q := by
  refine finprod_mem_congr rfl fun K hK => ?_
  rw [show P ∩ K = Q ∩ K from
    ext fun x => and_congr_left fun hx => h x (subset_of_mem_pieces hK hx)]

/-! ### Embeddings -/

section Image

variable {E E' : Type*} [TopologicalSpace E] [TopologicalSpace E'] [T2Space E'] {h : E → E'}
  {F K : Set E}

/-- The components of the image of a compact set under a continuous injective map are the images of
its components. -/
theorem pieces_image_of_injOn (hF : IsCompact F) (hc : ContinuousOn h F) (hi : InjOn h F) :
    pieces (h '' F) = image h '' pieces F := by
  have key : ∀ x ∈ F, connectedComponentIn (h '' F) (h x) = h '' connectedComponentIn F x := by
    intro x hx
    have : Nonempty E := ⟨x⟩
    set g := Function.invFunOn h F
    have hg : ∀ y ∈ F, g (h y) = y := fun y hy => hi.leftInvOn_invFunOn hy
    have hgc : ContinuousOn g (h '' F) := Jordan.continuousOn_invFunOn hF hc hi
    refine Subset.antisymm (fun y hy => ?_) ?_
    · have h1 : g '' connectedComponentIn (h '' F) (h x) ⊆ connectedComponentIn F x := by
        refine (isPreconnected_connectedComponentIn.image g
          (hgc.mono (connectedComponentIn_subset _ _))).subset_connectedComponentIn
          ⟨h x, mem_connectedComponentIn (mem_image_of_mem h hx), hg x hx⟩ ?_
        rintro _ ⟨z, hz, rfl⟩
        obtain ⟨w, hw, rfl⟩ := connectedComponentIn_subset _ _ hz
        rwa [hg w hw]
      obtain ⟨w, hw, rfl⟩ := connectedComponentIn_subset _ _ hy
      exact ⟨w, hg w hw ▸ h1 (mem_image_of_mem g hy), rfl⟩
    · exact (isPreconnected_connectedComponentIn.image h
        (hc.mono (connectedComponentIn_subset _ _))).subset_connectedComponentIn
        (mem_image_of_mem h (mem_connectedComponentIn hx))
        (image_mono (connectedComponentIn_subset _ _))
  ext L
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨_, mem_image_of_mem _ hx, (key x hx).symm⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨h x, mem_image_of_mem h hx, key x hx⟩

/-- A compact set is homeomorphic to its image under a continuous injective map. -/
def homeomorphImageOfInjOn (hK : IsCompact K) (hc : ContinuousOn h K) (hi : InjOn h K) :
    K ≃ₜ ↥(h '' K) :=
  have := isCompact_iff_compactSpace.1 hK
  Continuous.homeoOfEquivCompactToT2 (f := Equiv.Set.imageOfInjOn h K hi)
    (hc.domRestrict.subtype_mk fun x => mem_image_of_mem h x.2)

end Image

/-- **The value does not change under embeddings.** -/
theorem closedValue_image {h : ℂ × ℝ → ℂ × ℝ} {F P : Set (ℂ × ℝ)} (hF : IsCompact F)
    (hc : ContinuousOn h F) (hi : InjOn h F) (hP : P ⊆ F) :
    closedValue (h '' F) (h '' P) = closedValue F P := by
  have hsub : ∀ K ∈ pieces F, K ⊆ F := fun K => subset_of_mem_pieces
  have hinj : InjOn (image h) (pieces F) := fun K hK L hL hKL =>
    (hi.image_eq_image_iff (hsub K hK) (hsub L hL)).1 hKL
  rw [closedValue, pieces_image_of_injOn hF hc hi, finprod_mem_image hinj]
  refine finprod_mem_congr rfl fun K hK => ?_
  have hKc : IsCompact K :=
    hF.of_isClosed_subset (isClosed_of_mem_pieces hF.isClosed hK) (hsub K hK)
  rw [← hi.image_inter hP (hsub K hK),
    (hi.mono (inter_subset_left.trans hP)).ncard_image,
    eulerCharacteristic_eq_of_homeomorph (homeomorphImageOfInjOn hKc (hc.mono (hsub K hK))
      (hi.mono (hsub K hK))).symm]

/-! ### The relations -/

open FurtherNotions.AnnularCobordism

variable {F F' P P' : Set (ℂ × ℝ)} {e : ℂ × ℝ → ℂ × ℝ} {p q : ℂ × ℝ}

/-- The Euler characteristic of a component of a compact hypersurface of space is even and at most
`2`. -/
theorem exists_genus_of_mem_pieces (hF : IsHypersurface F) (hFc : IsCompact F) {K : Set (ℂ × ℝ)}
    (hK : K ∈ pieces F) : ∃ g : ℕ, (∃ N, IsHomologyFinite K N) ∧
      eulerCharacteristic K = 2 - 2 * g := by
  have := hF.locallyConnectedSpace finrank_complex_prod_real hFc.isClosed
  have hKF := subset_of_mem_pieces hK
  have hKc := isClosed_of_mem_pieces hFc.isClosed hK
  have hU : F = K ∪ F \ K := (union_sdiff_cancel hKF).symm
  obtain ⟨x, hx, rfl⟩ := id hK
  exact ((hU ▸ hF).left_of_union (isClosed_sdiff_of_mem_pieces hFc.isClosed hK)
    disjoint_sdiff_right).exists_genus finrank_complex_prod_real
    (hFc.of_isClosed_subset hKc hKF) (isConnected_connectedComponentIn_iff.2 hx)

/-- The value of a surface of genus `g`. -/
theorem closedFactor_genus (g n : ℕ) :
    closedFactor (2 - 2 * g) n = if g = 0 ∧ Odd n then X ^ (n / 2) else 0 := by
  unfold closedFactor
  congr 1
  rw [eq_iff_iff]
  refine and_congr_left fun _ => ?_
  omega

/-- How the value of a surface of genus `g + h` with `m + n` dots comes from surfaces of genus `g`
and `h`. -/
theorem closedFactor_add (g h m n : ℕ) : closedFactor (2 - 2 * ((g + h : ℕ) : ℤ)) (m + n) =
    closedFactor (2 - 2 * g) (m + 1) * closedFactor (2 - 2 * h) n +
      closedFactor (2 - 2 * g) m * closedFactor (2 - 2 * h) (n + 1) := by
  have even : ∀ a : ℕ, (if Odd (2 * a) then X ^ (2 * a / 2) else 0 : (ZMod 2)[X]) = 0 := fun a =>
    if_neg (by simp)
  have odd : ∀ a : ℕ, (if Odd (2 * a + 1) then X ^ ((2 * a + 1) / 2) else 0 : (ZMod 2)[X]) =
      X ^ a := fun a => by
    rw [if_pos (by simp), show (2 * a + 1) / 2 = a by omega]
  simp only [closedFactor_genus, add_eq_zero]
  by_cases hg : g = 0 <;> by_cases hh : h = 0 <;> simp only [hg, hh, true_and, false_and, and_false,
    if_false, mul_zero, zero_mul, add_zero]
  obtain ⟨a, rfl | rfl⟩ := m.even_or_odd' <;> obtain ⟨b, rfl | rfl⟩ := n.even_or_odd'
  · rw [← mul_add, even, even, even, mul_zero, zero_mul, add_zero]
  · rw [show 2 * a + (2 * b + 1) = 2 * (a + b) + 1 by ring, odd, odd, odd, even, zero_mul, add_zero,
      pow_add]
  · rw [show 2 * a + 1 + 2 * b = 2 * (a + b) + 1 by ring, odd, odd, odd, even, mul_zero, zero_add,
      pow_add]
  · rw [show 2 * a + 1 + (2 * b + 1) = 2 * (a + b + 1) by ring,
      show 2 * a + 1 + 1 = 2 * (a + 1) by ring, show 2 * b + 1 + 1 = 2 * (b + 1) by ring, even,
      even, even, zero_mul, mul_zero, add_zero]

/-- **A sphere in a window.**  The value is the product of that of the sphere and that of the
rest. -/
theorem closedValue_of_sphere (hF : IsHypersurface F) (hFc : IsCompact F) (he : IsOpenEmbedding e)
    (h : e ⁻¹' F = sphere) :
    closedValue F P = closedFactor 2 (P ∩ e '' sphere).ncard * closedValue (F \ range e) P := by
  have := hF.locallyConnectedSpace finrank_complex_prod_real hFc.isClosed
  obtain ⟨h1, h2⟩ := pieces_of_sphere hFc.isClosed he h
  have hfin : (pieces (F \ range e)).Finite := by
    refine (finite_pieces hFc).subset ?_
    rw [h1]
    exact subset_insert _ _
  rw [closedValue, h1, finprod_mem_insert _ h2 hfin,
    eulerCharacteristic_eq_of_homeomorph (he.isEmbedding.homeomorphImage sphere).symm,
    eulerCharacteristic_sphere]
  rfl

/-- **Cutting a neck.**  The value of a surface with a neck in a window is the sum of the values of
the two surfaces in which the neck is replaced by two caps, one of which gets a dot. -/
theorem closedValue_of_neck (hF : IsHypersurface F) (hFc : IsCompact F) (hF' : IsHypersurface F')
    (hFc' : IsCompact F') (he : IsOpenEmbedding e) (h : e ⁻¹' F = neck) (h' : e ⁻¹' F' = caps)
    (hout : F \ range e = F' \ range e) (hP : P.Finite) (hPe : Disjoint P (range e))
    (hp : p ∈ caps) (hp0 : 0 < p.2) (hq : q ∈ caps) (hq0 : q.2 < 0) :
    closedValue F P = closedValue F' (insert (e p) P) + closedValue F' (insert (e q) P) := by
  have := hF.locallyConnectedSpace finrank_complex_prod_real hFc.isClosed
  have := hF'.locallyConnectedSpace finrank_complex_prod_real hFc'.isClosed
  obtain ⟨K, hK, L₀, hL₀, L₁, hL₁, -, hD₀, hD₁, hR, hKL, hχ⟩ :=
    exists_pieces_of_neck hFc.isClosed hFc'.isClosed he h h' hout
  obtain ⟨g, ⟨N, hN⟩, hg⟩ := exists_genus_of_mem_pieces hF hFc hK
  obtain ⟨g₀, -, hg₀⟩ := exists_genus_of_mem_pieces hF' hFc' hL₀
  obtain ⟨g₁, -, hg₁⟩ := exists_genus_of_mem_pieces hF' hFc' hL₁
  replace hχ := (hχ N hN).2
  have hpL : e p ∈ L₀ := hD₀ (mem_image_of_mem e ⟨hp, hp0⟩)
  have hqL : e q ∈ L₁ := hD₁ (mem_image_of_mem e ⟨hq, hq0⟩)
  have hpP : e p ∉ P := fun h => hPe.le_bot ⟨h, mem_range_self p⟩
  have hqP : e q ∉ P := fun h => hPe.le_bot ⟨h, mem_range_self q⟩
  have hPK : P ∩ K = P ∩ (L₀ ∪ L₁) := by
    ext x
    refine and_congr_right fun hx => ?_
    have hxe : x ∉ range e := fun h => hPe.le_bot ⟨hx, h⟩
    simpa only [mem_sdiff, hxe, not_false_eq_true, and_true] using Set.ext_iff.1 hKL x
  have hins : ∀ {r : ℂ × ℝ} {L : Set (ℂ × ℝ)}, r ∉ P → r ∈ L →
      (insert r P ∩ L).ncard = (P ∩ L).ncard + 1 := fun hr hrL => by
    rw [insert_inter_of_mem hrL, ncard_insert_of_notMem (fun h => hr h.1) (hP.inter_of_left _)]
  have hins' : ∀ {r : ℂ × ℝ} {L : Set (ℂ × ℝ)}, r ∉ L →
      (insert r P ∩ L).ncard = (P ∩ L).ncard := fun hr => by rw [insert_inter_of_notMem hr]
  -- the other components
  set R := pieces F \ {K}
  have hRf : R.Finite := (finite_pieces hFc).sdiff
  have hKR : K ∉ R := fun h => h.2 rfl
  have hFR : pieces F = insert K R := (insert_sdiff_self_of_mem hK).symm
  have hrest : ∀ {r : ℂ × ℝ}, r ∈ L₀ ∪ L₁ →
      ∏ᶠ L ∈ R, closedFactor (eulerCharacteristic L) (insert r P ∩ L).ncard =
        ∏ᶠ L ∈ R, closedFactor (eulerCharacteristic L) (P ∩ L).ncard := by
    intro r hr
    refine finprod_mem_congr rfl fun L hL => ?_
    rw [hR] at hL
    rw [hins' fun hrL => hL.2 ?_]
    refine hr.imp (fun h0 => ?_) fun h0 => ?_
    · by_contra hne
      exact (disjoint_of_mem_pieces hL.1 hL₀ hne).le_bot ⟨hrL, h0⟩
    · by_contra hne
      exact (disjoint_of_mem_pieces hL.1 hL₁ hne).le_bot ⟨hrL, h0⟩
  have hF'R : pieces F' = insert L₀ (insert L₁ R) := by
    rw [hR]
    ext L
    simp only [mem_insert_iff, mem_sdiff, mem_singleton_iff]
    constructor
    · tauto
    · rintro (rfl | rfl | h)
      exacts [hL₀, hL₁, h.1]
  have hL₁R : L₁ ∉ R := fun h => by
    rw [hR] at h
    exact h.2 (Or.inr rfl)
  have hL₀R : L₀ ∉ R := fun h => by
    rw [hR] at h
    exact h.2 (Or.inl rfl)
  by_cases h01 : L₀ = L₁
  · subst h01
    rw [if_pos rfl] at hχ
    have hF'R' : pieces F' = insert L₀ R := by rw [hF'R, insert_idem]
    have hg0 : g ≠ 0 := by omega
    rw [closedValue, closedValue, closedValue, hFR, hF'R', finprod_mem_insert _ hKR hRf,
      finprod_mem_insert _ hL₀R hRf, finprod_mem_insert _ hL₀R hRf, hrest (Or.inl hpL),
      hrest (Or.inl hqL), hins hpP hpL, hins hqP hqL, CharTwo.add_self_eq_zero, hg,
      closedFactor_genus, if_neg fun h => hg0 h.1, zero_mul]
  · rw [if_neg h01] at hχ
    have hd := disjoint_of_mem_pieces hL₀ hL₁ h01
    have hL₀' : L₀ ∉ insert L₁ R := fun h => h.elim h01 hL₀R
    have hcard : (P ∩ K).ncard = (P ∩ L₀).ncard + (P ∩ L₁).ncard := by
      rw [hPK, inter_union_distrib_left, ncard_union_eq (hd.mono inter_subset_right
        inter_subset_right) (hP.inter_of_left _) (hP.inter_of_left _)]
    have hf := hRf.insert L₁
    rw [closedValue, closedValue, closedValue, hFR, hF'R, finprod_mem_insert _ hKR hRf,
      finprod_mem_insert _ hL₀' hf, finprod_mem_insert _ hL₀' hf, finprod_mem_insert _ hL₁R hRf,
      finprod_mem_insert _ hL₁R hRf, hrest (Or.inl hpL), hrest (Or.inr hqL), hins hpP hpL,
      hins hqP hqL, hins' fun h => hd.le_bot ⟨hpL, h⟩, hins' fun h => hd.le_bot ⟨h, hqL⟩, hcard,
      ← mul_assoc, ← mul_assoc, ← add_mul]
    congr 1
    obtain rfl : g = g₀ + g₁ := by omega
    rw [hg, hg₀, hg₁, closedFactor_add]

end ComparisonTheorems.WehrliEmbedded
