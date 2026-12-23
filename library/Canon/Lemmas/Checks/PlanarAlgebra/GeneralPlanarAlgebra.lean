import Canon.Lemmas.Checks.PlanarAlgebra.BoxTangle.AnnularWord
import Canon.Lemmas.Checks.PlanarAlgebra.BoxTangle.Extension
import Canon.Lemmas.Checks.PlanarAlgebra.BoxTangle.Product
import Canon.Lemmas.Checks.PlanarAlgebra.BoxTangle.Surrounded
import Canon.Lemmas.PlanarAlgebra.PresentedWords
import Canon.PlanarAlgebra.Basic

/-!
# General planar algebras

Jones defines a general planar algebra as a filtered algebra with a surjective homomorphism from the
universal planar algebra `P(L)` on a set `L` of labels whose kernel is invariant under annular
tangles. The vector space `P_k(L)` has the isotopy classes of labelled planar `k`-tangles as a
basis. Two tangles are multiplied by putting the first above the second, and `P_k(L)` is included in
`P_{k+1}(L)` by adding a vertical string on the right.

## Main results

* `Checks.BoxTangle.exists_equiv_presentation`: presentations of a filtered algebra are these
  homomorphisms.

## See more

* V. F. R. Jones, *Planar algebras, I*, Definitions 1.8 to 1.12.
-/

open PlanarAlgebra PlanarAlgebraB Finsupp

noncomputable section

namespace Checks.BoxTangle

universe u v w

variable {K : Type w} [CommRing K] {L : ℕ → Type u} {P : ℕ → Type v} [∀ k, Ring (P k)]
  [∀ k, Algebra K (P k)] {incl : ∀ k, P k →ₐ[K] P (k + 1)}

/-- **The presentations of a filtered algebra `P` on a set `L` of labels are the surjective
homomorphisms of filtered algebras `Φ : P(L) → P` whose kernel is invariant under annular tangles**:
if `Φ` maps a combination of tangles to zero, then it maps to zero the combination of the same
tangles surrounded with an annular tangle. A presentation and the corresponding homomorphism agree
on the tangle that a list of slices describes. There are no boxes of size `0`, as in the source,
whose sets of labels are `L 1`, `L 2`, ... -/
theorem exists_equiv_presentation [IsEmpty (L 0)] : ∃ e : Presentation K L P incl ≃
    {Φ : ∀ k, (LabelledBoxTangleClasses L k →₀ K) →ₗ[K] P k //
      (∀ k, Function.Injective (incl k)) ∧ (∀ k, Function.Surjective (Φ k)) ∧
      (∀ (k : ℕ) (T₁ T₂ T : LabelledBoxTangle L k), T₁.IsProduct T₂ T →
        Φ k (single ⟦T⟧ 1) = Φ k (single ⟦T₁⟧ 1) * Φ k (single ⟦T₂⟧ 1)) ∧
      (∀ (k : ℕ) (T : LabelledBoxTangle L k) (T' : LabelledBoxTangle L (k + 1)), T.IsExtension T' →
        Φ (k + 1) (single ⟦T'⟧ 1) = incl k (Φ k (single ⟦T⟧ 1))) ∧
      ∀ (j k : ℕ) (A : LabelledAnnulusTangle L j k) (n : ℕ) (a : Fin n → K)
        (T : Fin n → LabelledBoxTangle L j) (T' : Fin n → LabelledBoxTangle L k),
        (∀ i, A.IsSurrounded (T i) (T' i)) → Φ j (∑ i, single ⟦T i⟧ (a i)) = 0 →
          Φ k (∑ i, single ⟦T' i⟧ (a i)) = 0},
    ∀ Φ k w hw T, IsDrawnAs T w →
      (e Φ).1 k (single ⟦T⟧ 1) = Φ.toFun k (MonoidAlgebra.of K _ (TangleB.ofWord w hw)) := by
  choose e he using fun k => exists_equiv_labelledBoxTangleClasses (L := L) k
  have hT : ∀ {k : ℕ} (T : LabelledBoxTangle L k), ∃ w, Valid false k w k ∧ HasWord T w := fun T =>
    let ⟨w, T', h1, h2⟩ := exists_isDrawnAs_isotopic T
    ⟨w, h1, T', h2⟩
  have hsum : ∀ {k n : ℕ} (Ψ : (LabelledBoxTangleClasses L k →₀ K) →ₗ[K] P k)
      (Φ : MonoidAlgebra K (TangleB L false k k) →ₐ[K] P k) (a : Fin n → K)
      (T : Fin n → LabelledBoxTangle L k) (τ : Fin n → TangleB L false k k),
      (∀ i, Ψ (single ⟦T i⟧ 1) = Φ (MonoidAlgebra.of K _ (τ i))) →
      Ψ (∑ i, single ⟦T i⟧ (a i)) = Φ (∑ i, a i • MonoidAlgebra.of K _ (τ i)) := by
    intro k n Ψ Φ a T τ h
    simp only [map_sum, map_smul, ← h]
    exact Finset.sum_congr rfl fun i _ =>
      (congrArg Ψ (smul_single_one _ _).symm).trans (map_smul Ψ _ _)
  have hact : ∀ {j k n : ℕ} (A : AnnularTangle L j k) (a : Fin n → K)
      (τ : Fin n → TangleB L false j j),
      MonoidAlgebra.mapDomain A.act (∑ i, a i • MonoidAlgebra.of K _ (τ i)) =
        ∑ i, a i • MonoidAlgebra.of K _ (A.act (τ i)) := fun A a τ => by
    refine (map_sum (MonoidAlgebra.mapDomainLinearMap K K A.act) _ _).trans ?_
    simp
  let F (Φ : Presentation K L P incl) (k : ℕ) : (LabelledBoxTangleClasses L k →₀ K) →ₗ[K] P k :=
    linearCombination K fun τ => Φ.toFun k (MonoidAlgebra.of K _ ((e k).symm τ))
  have hE : ∀ Φ k τ, F Φ k (single (e k τ) 1) = Φ.toFun k (MonoidAlgebra.of K _ τ) := by
    intro Φ k τ
    simp only [F, linearCombination_single, one_smul, Equiv.symm_apply_apply]
  have hF : ∀ Φ k w hw T, HasWord T w →
      F Φ k (single ⟦T⟧ 1) = Φ.toFun k (MonoidAlgebra.of K _ (TangleB.ofWord w hw)) := by
    intro Φ k w hw T h
    rw [← hE, (he k w hw T).2 h]
  refine ⟨.ofBijective (fun Φ => ⟨F Φ, Φ.incl_injective, fun k y => ?_, fun k T₁ T₂ T h => ?_,
    fun k T T' h => ?_, fun j k A n a T T' h h0 => ?_⟩) ⟨fun Φ Φ' h => ?_, ?_⟩,
    fun Φ k w hw T h => hF Φ k w hw T ⟨T, .refl T, h⟩⟩
  -- a presentation gives a general planar algebra
  · obtain ⟨x, rfl⟩ := Φ.surjective k y
    change _ ∈ LinearMap.range (F Φ k)
    induction x using MonoidAlgebra.induction_on with
    | of τ => exact ⟨_, hE Φ k τ⟩
    | add x y hx hy => rw [map_add]; exact add_mem hx hy
    | smul c x hx => rw [map_smul]; exact Submodule.smul_mem _ c hx
  · obtain ⟨w₁, hw₁, h₁⟩ := hT T₁
    obtain ⟨w₂, hw₂, h₂⟩ := hT T₂
    rw [hF Φ k _ hw₁ _ h₁, hF Φ k _ hw₂ _ h₂, hF Φ k _ (hw₁.append hw₂) _ (h₁.product h₂ hw₁ hw₂ h),
      ← map_mul, ← map_mul]
    rfl
  · obtain ⟨w, hw, h₁⟩ := hT T
    rw [hF Φ k _ hw _ h₁, hF Φ (k + 1) _ (hw.add_right 1) _ (h₁.extension hw h), ← Φ.map_addStrand]
    rfl
  · obtain ⟨w, hw, hj, hA⟩ := exists_annularWord A
    choose t ht h₁ using fun i => hT (T i)
    rw [hsum _ (Φ.toFun j) a T _ fun i => hF Φ j _ (ht i) _ (h₁ i)] at h0
    rw [hsum _ (Φ.toFun k) a T' _ fun i => hF Φ k _ _ _ (hA (ht i) (h₁ i) (h i))]
    have h3 := Φ.annular j k (.ofWord w ⟨hw, hj⟩) _ h0
    rwa [hact] at h3
  -- it is determined by it
  · have h1 : Φ.toFun = Φ'.toFun := by
      refine funext fun k => (MonoidAlgebra.lift K (P k) _).symm.injective ?_
      exact MonoidHom.ext fun τ => (hE Φ k τ).symm.trans
        ((congrArg (fun Ψ => Ψ.1 k (single (e k τ) 1)) h).trans (hE Φ' k τ))
    cases Φ
    cases Φ'
    cases h1
    rfl
  -- every general planar algebra comes from a presentation
  · rintro ⟨Ψ, hi, hs, hm, hx, ha⟩
    have hΨ : ∀ k w hw T, HasWord T w →
        Ψ k (single (e k (TangleB.ofWord w hw)) 1) = Ψ k (single ⟦T⟧ 1) := fun k w hw T h => by
      rw [(he k w hw T).2 h]
    have hmul : ∀ k τ τ', Ψ k (single (e k (τ * τ')) 1) =
        Ψ k (single (e k τ) 1) * Ψ k (single (e k τ') 1) := by
      intro k τ τ'
      obtain ⟨w, hw, rfl⟩ := τ.exists_ofWord
      obtain ⟨w', hw', rfl⟩ := τ'.exists_ofWord
      obtain ⟨T₁, T₂, T, h₁, h₂, h, hp⟩ := exists_isProduct hw hw'
      rw [hΨ k _ hw _ h₁, hΨ k _ hw' _ h₂, ← hm k T₁ T₂ T hp]
      exact hΨ k _ (hw.append hw') T h
    have hone : ∀ k, Ψ k (single (e k 1) 1) = 1 := by
      intro k
      have h1 : ∀ y, Ψ k (single (e k 1) 1) * y = y := by
        intro y
        obtain ⟨x, rfl⟩ := hs k y
        induction x using Finsupp.induction_linear with
        | zero => rw [map_zero, mul_zero]
        | add x x' h h' => rw [map_add, mul_add, h, h']
        | single τ c =>
          obtain ⟨τ, rfl⟩ := (e k).surjective τ
          rw [← smul_single_one _ c, map_smul, mul_smul_comm, ← hmul, one_mul]
      rw [← h1 1, mul_one]
    let G (k : ℕ) : MonoidAlgebra K (TangleB L false k k) →ₐ[K] P k :=
      MonoidAlgebra.lift K (P k) _ ⟨⟨fun τ => Ψ k (single (e k τ) 1), hone k⟩, hmul k⟩
    have hG : ∀ k τ, G k (MonoidAlgebra.of K _ τ) = Ψ k (single (e k τ) 1) := fun k τ =>
      MonoidAlgebra.lift_of _ _
    refine ⟨⟨G, fun k y => ?_, hi, fun k τ => ?_, fun j k A x h0 => ?_⟩, ?_⟩
    · obtain ⟨x, rfl⟩ := hs k y
      change _ ∈ LinearMap.range (G k).toLinearMap
      induction x using Finsupp.induction_linear with
      | zero => rw [map_zero]; exact zero_mem _
      | add x x' h h' => rw [map_add]; exact add_mem h h'
      | single τ c =>
        obtain ⟨τ, rfl⟩ := (e k).surjective τ
        rw [← smul_single_one, map_smul]
        exact Submodule.smul_mem _ c ⟨_, hG k τ⟩
    · obtain ⟨w, hw, rfl⟩ := τ.exists_ofWord
      obtain ⟨T, T', h, h', hT⟩ := exists_isExtension hw
      rw [hG, hG, hΨ k _ hw _ h, ← hx k T T' hT]
      exact hΨ (k + 1) _ (hw.add_right 1) T' h'
    · obtain ⟨n, a, τ, rfl⟩ := Submodule.mem_span_set'.1
        (Submodule.span_mono (Set.image_subset_range _ _) (MonoidAlgebra.mem_span_support_coeff x))
      choose τ' hτ using fun i => (τ i).2
      choose t ht h using fun i => (τ' i).exists_ofWord
      simp only [← hτ, h] at h0 ⊢
      rw [hact]
      obtain ⟨⟨w, hw, hj⟩, rfl⟩ := Quot.exists_rep A
      obtain ⟨A, T, T', h2⟩ := exists_isSurrounded hw hj ht
      rw [← hsum (Ψ j) _ a T _ fun i => ((hG _ _).trans (hΨ j _ (ht i) _ (h2 i).1)).symm] at h0
      exact (hsum (Ψ k) _ a T' _ fun i => ((hG _ _).trans (hΨ k _ _ _ (h2 i).2.1)).symm).symm.trans
        (ha j k A n a T T' (fun i => (h2 i).2.2) h0)
    · refine Subtype.ext (funext fun k => Finsupp.lhom_ext' fun τ => LinearMap.ext_ring ?_)
      obtain ⟨τ, rfl⟩ := (e k).surjective τ
      exact (hE _ k τ).trans (hG k τ)

end Checks.BoxTangle

end
