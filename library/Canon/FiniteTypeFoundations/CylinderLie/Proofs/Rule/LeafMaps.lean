/-
The laws on trees from maps of braids between frames.
-/
import Canon.FiniteTypeFoundations.CylinderLie.YFiltration
import Canon.Lemmas.FiniteTypeFoundations.CylinderLie.BraidNaturality
import Canon.Lemmas.FiniteTypeFoundations.CylinderLie.FormMap
import Canon.Lemmas.FiniteTypeFoundations.CylinderLie.FormSigns

/-!
# The laws on trees from maps of braids between frames

A homomorphism of pure braids that follows a homomorphism `θ` of Drinfeld–Kohno Lie algebras, and
carries the forms at one family of places to congruent forms at another, makes the linear maps
of the forms at the two families agree along `θ`. So restriction and doubling of leaves on trees
follow from such maps.

## Main definitions

* `CylinderLie.HasLeafMap`: such a homomorphism exists.

## Main results

* `CylinderLie.HasLeafMap.apply_eq`: the linear maps agree.
* `CylinderLie.restrictsTrees_of_leafMaps`, `CylinderLie.doublesTrees_of_leafMaps`.
-/

noncomputable section

namespace FiniteTypeFoundations.CylinderLie

open Jacobi Jacobi.Diagram ChordDiagram ChordDiagram.DrinfeldKohnoLieAlgebra ChordRoot
open Braid

variable {g : ℕ} {T : CongruenceFiltration (Cylinder g)} {n m : ℕ}

/-- A homomorphism of pure braids follows `θ` and carries forms of depth `k` at `col` to forms at
`col'` congruent modulo the next step. -/
def HasLeafMap (T : CongruenceFiltration (Cylinder g)) (k : ℕ)
    (θ : DrinfeldKohnoLieAlgebra ℚ n →ₗ⁅ℚ⁆ DrinfeldKohnoLieAlgebra ℚ m)
    (col : Fin n → LeafSite g n) (col' : Fin m → LeafSite g m) : Prop :=
  ∃ ψ : ↥(PureBraidGroup n) →* ↥(PureBraidGroup m),
    (∀ s t : Fin n, s < t →
      infinitesimalClass ℚ 0 (ψ (pureA s t)) = θ (infinitesimalClass ℚ 0 (pureA s t))) ∧
    ∀ c ∈ pureLCS n k, ∀ u v : Cylinder g, IsFrameForm col ↑c u → IsFrameForm col' ↑(ψ c) v →
      T.rel (k + 1) u v

variable (k : ℕ+) (φ : ∀ {n : ℕ}, (Fin n → LeafSite g n) → DrinfeldKohnoLieAlgebra ℚ n →ₗ[ℚ]
    RationalAssociatedGraded T)
  (hφ : ∀ {n} (col : Fin n → LeafSite g n), IsFramePlaces col → ∀ c ∈ pureLCS n k,
    ∀ (u : Cylinder g) (hu : T.rel k u 1), IsFrameForm col ↑c u →
      φ col (infinitesimalClass ℚ k c) = rationalPieceClass T k u hu)
  (hex : ∀ {n} (col : Fin n → LeafSite g n), IsFramePlaces col → ∀ c ∈ pureLCS n k,
    ∃ u : Cylinder g, T.rel k u 1 ∧ IsFrameForm col ↑c u)

include hφ hex

/-- **The linear maps agree along `θ`** in the degree of the forms. -/
theorem HasLeafMap.apply_eq {θ : DrinfeldKohnoLieAlgebra ℚ n →ₗ⁅ℚ⁆ DrinfeldKohnoLieAlgebra ℚ m}
    {col : Fin n → LeafSite g n} {col' : Fin m → LeafSite g m} (hcol : IsFramePlaces col)
    (hcol' : IsFramePlaces col') (h : HasLeafMap T k θ col col')
    {x : DrinfeldKohnoLieAlgebra ℚ n} (hx : x ∈ gradedPart ℚ n ((k : ℕ) + 1)) :
    φ col x = φ col' (θ x) := by
  obtain ⟨ψ, hψ, hrel⟩ := h
  rw [← span_infinitesimalClass_eq ℚ n k] at hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨c, hc, rfl⟩ := hx
    obtain ⟨u, hu, hcu⟩ := hex col hcol c hc
    have hψc : ψ c ∈ pureLCS m k := Subgroup.map_mem_lowerCentralSeries ψ le_top hc
    obtain ⟨v, hv, hcv⟩ := hex col' hcol' (ψ c) hψc
    rw [← DeepBraid.infinitesimalClass_map ψ θ hψ k c hc, hφ col hcol c hc u hu hcu,
      hφ col' hcol' (ψ c) hψc v hv hcv]
    exact rationalClass_eq_of_rel T k hu hv (hrel c hc u v hcu hcv)
  | zero => simp
  | add x y _ _ hx hy => simp only [map_add, hx, hy]
  | smul r x _ hx => simp only [map_smul, hx]

/-- **Restriction on trees**, from the maps of braids that rename the strands. -/
theorem restrictsTrees_of_leafMaps
    (hrename : ∀ {m} (col : Fin m → LeafSite g m), IsFramePlaces col →
      ∀ (f : Fin ((k : ℕ) + 2) → Fin m), Function.Injective f →
      ∀ θ : DrinfeldKohnoLieAlgebra ℚ ((k : ℕ) + 2) →ₗ⁅ℚ⁆ DrinfeldKohnoLieAlgebra ℚ m,
        (∀ p q, θ (genFamily ℚ p q) = genFamily ℚ (f p) (f q)) →
        HasLeafMap T k θ (fun a => (col (f a)).restrict f) col) :
    RestrictsTrees φ k := by
  intro m col hcol f hf D hc hD i
  obtain ⟨θ, hgen, hroot⟩ := exists_rename (R := ℚ) hf
  have hx := fromRoot_word_mem_gradedPart (R := ℚ) hc hD (c := id) Function.injective_id i
  rw [Fintype.card_fin] at hx
  rw [id_eq] at hx
  rw [(hrename col hcol f hf θ hgen).apply_eq k φ hφ hex (hcol.restrict hf) hcol hx, hroot,
    ← word_comp_eq_lift]
  rfl

/-- **Doubling on trees**, from the maps of braids that cable the doubled strands. -/
theorem doublesTrees_of_leafMaps
    (hring : ∀ (col : Fin ((k : ℕ) + 2) → LeafSite g ((k : ℕ) + 2)) (i : Fin ((k : ℕ) + 2))
      (u : LeafSite g ((k : ℕ) + 2)), IsFramePlaces col → col i = .free 0 → u.IsRing →
      ∀ θ : DrinfeldKohnoLieAlgebra ℚ ((k : ℕ) + 2) →ₗ⁅ℚ⁆
        DrinfeldKohnoLieAlgebra ℚ ((k : ℕ) + 2 + 1),
        (∀ p q, p ≠ q → θ (genFamily ℚ p q) = ∑ a ∈ strandsOver (doubling i) p,
          ∑ b ∈ strandsOver (doubling i) q, genFamily ℚ a b) →
        HasLeafMap T k θ col
          (doubleLeaf col i (u.move Fin.castSucc) (u.flip.move Fin.castSucc)))
    (hsplit : ∀ (col : Fin ((k : ℕ) + 2) → LeafSite g ((k : ℕ) + 2)) (i : Fin ((k : ℕ) + 2))
      (t t' : ℤ), IsFramePlaces col → col i = .free (t + t') →
      ∀ θ : DrinfeldKohnoLieAlgebra ℚ ((k : ℕ) + 2) →ₗ⁅ℚ⁆
        DrinfeldKohnoLieAlgebra ℚ ((k : ℕ) + 2 + 1),
        (∀ p q, p ≠ q → θ (genFamily ℚ p q) = ∑ a ∈ strandsOver (doubling i) p,
          ∑ b ∈ strandsOver (doubling i) q, genFamily ℚ a b) →
        HasLeafMap T k θ col (doubleLeaf col i (.free t) (.free t')))
    (hpair : ∃ t : ℤ, t ≠ 0 ∧ ∀ (col : Fin ((k : ℕ) + 2) → LeafSite g ((k : ℕ) + 2))
      (i : Fin ((k : ℕ) + 2)), IsFramePlaces col → col i = .free t →
      ∀ θ : DrinfeldKohnoLieAlgebra ℚ ((k : ℕ) + 2) →ₗ⁅ℚ⁆
        DrinfeldKohnoLieAlgebra ℚ ((k : ℕ) + 2 + 1),
        (∀ p q, p ≠ q → θ (genFamily ℚ p q) = ∑ a ∈ strandsOver (doubling i) p,
          ∑ b ∈ strandsOver (doubling i) q, genFamily ℚ a b) →
        HasLeafMap T k θ col
          (doubleLeaf col i (.pair (Fin.last _) true) (.pair i.castSucc true)))
    (hpairs : ∀ (col : Fin ((k : ℕ) + 2) → LeafSite g ((k : ℕ) + 2))
      (a b : Fin ((k : ℕ) + 2)), IsFramePlaces col → a ≠ b → col a = .free 0 → col b = .free 0 →
      ∀ (θ : DrinfeldKohnoLieAlgebra ℚ ((k : ℕ) + 2) →ₗ⁅ℚ⁆
          DrinfeldKohnoLieAlgebra ℚ ((k : ℕ) + 2 + 1))
        (θ' : DrinfeldKohnoLieAlgebra ℚ ((k : ℕ) + 2 + 1) →ₗ⁅ℚ⁆
          DrinfeldKohnoLieAlgebra ℚ ((k : ℕ) + 2 + 1 + 1)),
        (∀ p q, p ≠ q → θ (genFamily ℚ p q) = ∑ x ∈ strandsOver (doubling a) p,
          ∑ y ∈ strandsOver (doubling a) q, genFamily ℚ x y) →
        (∀ p q, p ≠ q → θ' (genFamily ℚ p q) = ∑ x ∈ strandsOver (doubling b.castSucc) p,
          ∑ y ∈ strandsOver (doubling b.castSucc) q, genFamily ℚ x y) →
        HasLeafMap T k (θ'.comp θ) col (doublePair col a b)) :
    DoublesTrees φ k := by
  have hmem : ∀ (D : Diagram (Fin k) (Fin ((k : ℕ) + 2))), D.Connected → ¬ D.HasCycle → ∀ l,
      fromRoot (genFamily ℚ) l (D.word ℚ id (Sum.inr l)) ∈
        gradedPart ℚ ((k : ℕ) + 2) ((k : ℕ) + 1) := fun D hc hD l => by
    have := fromRoot_word_mem_gradedPart (R := ℚ) hc hD (c := id) Function.injective_id l
    rwa [Fintype.card_fin] at this
  obtain ⟨t₀, ht₀, hpair⟩ := hpair
  refine ⟨fun col i u hcol hi hu θ hθ D hc hD l => ?_,
    fun col i t t' hcol hi θ hθ D hc hD l => ?_,
    ⟨t₀, ht₀, fun col i hcol hi θ hθ D hc hD l => ?_⟩,
    fun col a b hcol hab ha hb θ θ' hθ hθ' D hc hD l => ?_⟩
  · refine (hring col i u hcol hi hu θ hθ).apply_eq k φ hφ hex hcol
      (hcol.doubleLeaf (fun b σ e => by simp [hi] at e) (.inl ⟨fun b σ e => ?_, fun b σ e => ?_⟩))
      (hmem D hc hD l)
    all_goals
      cases hw : u <;> simp [hw, LeafSite.move, LeafSite.flip, LeafSite.IsRing] at e hu
  · exact (hsplit col i t t' hcol hi θ hθ).apply_eq k φ hφ hex hcol
      (hcol.doubleLeaf (fun b σ e => by simp [hi] at e)
        (.inl ⟨fun b σ e => by simp at e, fun b σ e => by simp at e⟩)) (hmem D hc hD l)
  · exact (hpair col i hcol hi θ hθ).apply_eq k φ hφ hex hcol
      (hcol.doubleLeaf (fun b σ e => by simp [hi] at e) (.inr ⟨true, rfl, rfl⟩)) (hmem D hc hD l)
  · exact (hpairs col a b hcol hab ha hb θ θ' hθ hθ').apply_eq k φ hφ hex hcol
      (hcol.doublePair hab (fun c σ e => by simp [ha] at e) fun c σ e => by simp [hb] at e)
      (hmem D hc hD l)

end FiniteTypeFoundations.CylinderLie
