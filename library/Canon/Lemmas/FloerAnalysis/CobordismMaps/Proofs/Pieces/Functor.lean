/-
Maps of pieces give a functor on based cobordisms.
-/
import Canon.Lemmas.Bordism.CylinderHeight
import Canon.Lemmas.FloerAnalysis.CobordismMaps.Proofs.Pieces.CompositeCut
import Canon.Lemmas.FloerAnalysis.CobordismMaps.Proofs.Pieces.CutRules
import Canon.Lemmas.FloerAnalysis.CobordismMaps.Proofs.Pieces.Swap
import Canon.Lemmas.FloerAnalysis.CobordismMaps.Proofs.Pieces.ValueBirth

/-!
# The functor of maps of pieces

The value of maps of pieces on any ordered height is a linear map of a based cobordism which
depends on its equivalence class alone, is the identity on products and carries composites to
composites.

## Main results

* `FloerAnalysis.Piece.IsIso.isOrdered`: isomorphisms carry ordered heights to ordered ones;
* `FloerAnalysis.PieceMaps.value_product`: the value on a product;
* `FloerAnalysis.PieceMaps.exists_value_composite`: the value on a composite;
* `FloerAnalysis.exists_functor_of_pieceMaps`: the functor.
-/

open scoped Manifold ContDiff
open Set Function Manifold

noncomputable section

namespace FloerAnalysis

namespace Piece

variable {X X' Y Y' : BasedThreeManifold}

/-- An isomorphism carries ordered heights to ordered ones. -/
theorem IsIso.isOrdered {P : Piece X X'} {P' : Piece Y Y'} {d : BasedDiffeomorphism X Y}
    {d' : BasedDiffeomorphism X' Y'} (h : P.IsIso P' d d') (hP' : P'.IsOrdered) :
    P.IsOrdered := by
  have hP := h.isHeight hP'.1
  obtain ⟨ψ, -, -, -, hf, -⟩ := h
  refine ⟨hP, fun x hx => ?_⟩
  have e : P'.fn ∘ ψ = P.fn := funext hf
  have hc : IsCriticalPoint (𝓡∂ 4) P'.fn (ψ x) :=
    (isCriticalPoint_comp_iff_of_isLocalDiffeomorphAt (ψ.isLocalDiffeomorph x)
      ((hP'.1.contMDiff _).mdifferentiableAt (by simp))).1 (e.symm ▸ hx)
  have hidx := morseIndex_comp_of_isLocalDiffeomorphAt (ψ.isLocalDiffeomorph x)
    (hP'.1.contMDiff _) hc (hP.isInteriorPoint x hx) (hP'.1.isInteriorPoint _ hc)
  rw [e] at hidx
  rw [hidx, ← hf x]
  exact hP'.2 _ hc

/-- An ordered height without extrema is cut into pieces of index one, two and three, the first
two below. -/
theorem IsOrdered.exists_isCut_pure {P : Piece X X'} (h : P.IsOrdered)
    (hi : P.HasIndices {1, 2, 3}) :
    ∃ (Y Z : BasedThreeManifold) (L : Piece X Y) (B : Piece Y X') (N : Piece Y Z)
      (H : Piece Z X') (v w : ℝ), P.IsCut L B v ∧ B.IsHeight ∧ B.IsCut N H w ∧
        L.HasIndices {1} ∧ N.HasIndices {2} ∧ H.HasIndices {3} := by
  obtain ⟨Y, Z, L, B, N, H, j₁, j₂, k₁, k₂, w, hc, hB, hc', -, -, hL, hN, hH⟩ :=
    h.exists_isCut_three
  have hreg := fun x hx => hc.not_isCriticalPoint (x := x) hL.1 hx
  have hreg' := fun x hx => hc'.not_isCriticalPoint (x := x) hN.1 hx
  have hL' := hc.hasIndices_left h.1 hreg hL.1 (s := {1, 2, 3}) fun x hx _ => hi.2 x hx
  have hB' := hc.hasIndices_right h.1 hreg hB (s := {1, 2, 3}) fun x hx _ => hi.2 x hx
  have hH' := hc'.hasIndices_right hB hreg' hH.1 (s := {1, 2, 3}) fun x hx _ => hB'.2 x hx
  refine ⟨Y, Z, L, B, N, H, _, w, isCut_iff.2 ⟨_, _, hc⟩, hB, isCut_iff.2 ⟨_, _, hc'⟩,
    ⟨hL.1, fun x hx => ?_⟩, hN, ⟨hH.1, fun x hx => ?_⟩⟩
  · have h1 := hL.2 x hx
    have h2 := hL'.2 x hx
    simp [block] at h1 h2 ⊢
    omega
  · have h1 := hH.2 x hx
    have h2 := hH'.2 x hx
    simp [block] at h1 h2 ⊢
    omega

end Piece

namespace PieceMaps

open Piece

variable {R : Type*} [Semiring R] {M : BasedThreeManifold → Type*}
  [∀ X, AddCommMonoid (M X)] [∀ X, Module R (M X)] (D : PieceMaps R M)
  {X X' X'' : BasedThreeManifold}

/-- The value on a product is the identity. -/
theorem value_product (X : BasedThreeManifold) :
    ∃ g, Piece.IsOrdered ⟨BasedCobordism.product X, g⟩ ∧
      D.value ⟨BasedCobordism.product X, g⟩ = LinearMap.id := by
  set W := BasedCobordism.product X
  set g : W.bordism.carrier → ℝ := BordismB.cylinderHeight X.toClosedOrientedManifold
  have hnc : ∀ x, ¬ IsCriticalPoint (𝓡∂ 4) g x :=
    BordismB.not_isCriticalPoint_cylinderHeight X.toClosedOrientedManifold
  have hg : Piece.IsHeight ⟨W, g⟩ := IsHeight.of_adaptedMorseFunction W
    { toFun := g
      contMDiff_toFun := BordismB.contMDiff_cylinderHeight _
      preimage_zero := BordismB.cylinderHeight_preimage_zero _
      preimage_one := BordismB.cylinderHeight_preimage_one _
      mem_Icc := BordismB.cylinderHeight_mem_Icc _
      nondegenerate := fun x hx => absurd hx (hnc x)
      isInteriorPoint := fun x hx => absurd hx (hnc x)
      injOn := fun x hx => absurd hx (hnc x) }
  have ho : Piece.IsOrdered ⟨W, g⟩ := ⟨hg, fun x hx => absurd hx (hnc x)⟩
  refine ⟨g, ho, ?_⟩
  obtain ⟨Y, Z, L, B, N, H, j₁, j₂, k₁, k₂, w, hc, hB, hc', -, -, hL, hN, hH⟩ :=
    ho.exists_isCut_three
  have hreg := fun x hx => hc.not_isCriticalPoint (x := x) hL.1 hx
  have hreg' := fun x hx => hc'.not_isCriticalPoint (x := x) hN.1 hx
  have hL₀ := hc.hasIndices_left hg hreg hL.1 (s := ∅) fun x hx _ => absurd hx (hnc x)
  have hB₀ := hc.hasIndices_right hg hreg hB (s := ∅) fun x hx _ => absurd hx (hnc x)
  have hN₀ := hc'.hasIndices_left hB hreg' hN.1 (s := ∅) fun x hx _ => (hB₀.2 x hx).elim
  have hH₀ := hc'.hasIndices_right hB hreg' hH.1 (s := ∅) fun x hx _ => (hB₀.2 x hx).elim
  have hP₀ : Piece.HasIndices ⟨W, g⟩ ∅ := ⟨hg, fun x hx => absurd hx (hnc x)⟩
  have hs : (∅ : Set ℕ) ⊆ block 0 := empty_subset _
  rw [(D.value_eq hg (isCut_iff.2 ⟨_, _, hc⟩) hB (isCut_iff.2 ⟨_, _, hc'⟩) hL hN hH).2,
    D.map_of_noCritical 2 0 H hH₀, D.map_of_noCritical 1 0 N hN₀,
    ← D.map_cut 0 B N H w (hB₀.mono hs) (hN₀.mono hs) (hH₀.mono hs) (isCut_iff.2 ⟨_, _, hc'⟩),
    ← D.map_cut 0 ⟨W, g⟩ L B _ (hP₀.mono hs) (hL₀.mono hs) (hB₀.mono hs)
      (isCut_iff.2 ⟨_, _, hc⟩)]
  exact D.map_product X 0 g fun p => by
    simp [g, BordismB.cylinderHeight]
    rfl

/-- **The value on a composite** is, for some ordered heights of the three cobordisms, the
composite of the values. -/
theorem exists_value_composite {W₁ : BasedCobordism X X'} {W₂ : BasedCobordism X' X''}
    {W : BasedCobordism X X''} (h : BasedCobordism.IsComposite W₁ W₂ W) :
    ∃ g g₁ g₂, Piece.IsOrdered ⟨W, g⟩ ∧ Piece.IsOrdered ⟨W₁, g₁⟩ ∧
      Piece.IsOrdered ⟨W₂, g₂⟩ ∧
        D.value ⟨W, g⟩ = (D.value ⟨W₂, g₂⟩).comp (D.value ⟨W₁, g₁⟩) := by
  obtain ⟨f, f₁, f₂, hf, hc, hf₁, hf₂⟩ := h.exists_isCut
  obtain ⟨g₁, ho₁, hi₁⟩ := hf₁.exists_isOrdered
  obtain ⟨g₂, ho₂, hi₂⟩ := hf₂.exists_isOrdered
  obtain ⟨YA, ZA, L, B, N, H, v, w, hcL, hB, hcN, hL, hN, hH⟩ := ho₁.exists_isCut_pure hi₁
  obtain ⟨YB, ZB, L', B', N', H', v', w', hcL', hB', hcN', hL', hN', hH'⟩ :=
    ho₂.exists_isCut_pure hi₂
  have h₀ : ({1} : Set ℕ) ⊆ block 0 := singleton_subset_block 0
  have h₁ : ({2} : Set ℕ) ⊆ block 1 := singleton_subset_block 1
  have h₂ : ({3} : Set ℕ) ⊆ block 2 := singleton_subset_block 2
  -- the first function is put on the first part with its lower two classes cut off first
  obtain ⟨E, u, uE, hE, hcE, hEc⟩ :=
    cutRules.assoc_right _ L B N H v w ho₁.1 hL.1 hB hN.1 hH.1 hcL hcN
  obtain ⟨f', a₁, d, v₁, u₁, hf', ha₁, hc₁, hcd, hd⟩ := cutRules.replace_left
    ⟨W, f⟩ ⟨W₁, f₁⟩ ⟨W₂, f₂⟩ g₁ E H _ u hf hf₁.1 hf₂.1 hc ho₁.1 hE hH.1 hcE
  obtain ⟨K, -, hK0, hK1, hK⟩ := hd _ hH
  have hdi : Piece.HasIndices ⟨H.cob, d⟩ {3} := hK1 ▸ hK 1 (right_mem_Icc.2 zero_le_one)
  -- the second one on the second part
  obtain ⟨f'', a₂, c, v₂, u₂, hf'', ha₂, hc₂, hcc, hc'⟩ := cutRules.replace_right
    ⟨W, f'⟩ ⟨W₁, a₁⟩ ⟨W₂, f₂⟩ g₂ L' B' v₁ v' hf' ha₁ hf₂.1 hc₁ ho₂.1 hL'.1 hB' hcL'
  obtain ⟨K', -, hK'0, hK'1, hK'⟩ := hc' _ hL'
  have hci : Piece.HasIndices ⟨L'.cob, c⟩ {1} := hK'1 ▸ hK' 1 (right_mem_Icc.2 zero_le_one)
  obtain ⟨E', u', uE', hE', hcE', hE'c⟩ :=
    cutRules.assoc_right _ ⟨L'.cob, c⟩ B' N' H' u₂ w' ha₂ hci.1 hB' hN'.1 hH'.1 hcc hcN'
  obtain ⟨g, Y, Z, Q, H₀, L₀, N₀, w₀, hgo, hQ, hgc, hQc, hL₀, hN₀, hH₀, e⟩ :=
    Realises.exists_composite D cutRules hf'' hc₂ ha₁ hE hcd hEc hL hN hdi ha₂ hE' hcE' hE'c
      hci hN' hH'
  refine ⟨g, g₁, g₂, hgo, ho₁, ho₂, ?_⟩
  rw [(D.value_eq' hgo.1 hgc hQ hQc (hL₀.mono h₀) (hN₀.mono h₁) (hH₀.mono h₂)).2, e,
    (D.value_eq ho₁.1 hcL hB hcN (hL.mono h₀) (hN.mono h₁) (hH.mono h₂)).2,
    (D.value_eq ho₂.1 hcL' hB' hcN' (hL'.mono h₀) (hN'.mono h₁) (hH'.mono h₂)).2,
    ← D.map_homotopy 2 _ _ _ (hd _ (hH.mono h₂)), ← D.map_homotopy 0 _ _ _ (hc' _ (hL'.mono h₀))]
  simp only [LinearMap.comp_assoc]

end PieceMaps

open Piece in
/-- **Maps of pieces give a functor** on based cobordisms: it depends on the equivalence class
alone, is the identity on products, carries composites to composites, and is computed on every
ordered height as the composite of the three maps. -/
theorem exists_functor_of_pieceMaps {R : Type*} [Semiring R] {M : BasedThreeManifold → Type*}
    [∀ X, AddCommMonoid (M X)] [∀ X, Module R (M X)] (D : PieceMaps R M) :
    ∃ F : ∀ {X X' : BasedThreeManifold}, BasedCobordism X X' → (M X →ₗ[R] M X'),
      (∀ {X X' : BasedThreeManifold} (W W' : BasedCobordism X X'), W.IsEquiv W' → F W = F W') ∧
      (∀ X : BasedThreeManifold, F (BasedCobordism.product X) = LinearMap.id) ∧
      (∀ {X X' X'' : BasedThreeManifold} (W₁ : BasedCobordism X X')
        (W₂ : BasedCobordism X' X'') (W : BasedCobordism X X''),
        BasedCobordism.IsComposite W₁ W₂ W → F W = (F W₂).comp (F W₁)) ∧
      ∀ {X X' : BasedThreeManifold} (W : BasedCobordism X X') (g : W.bordism.carrier → ℝ),
        Piece.IsOrdered ⟨W, g⟩ → F W = D.value ⟨W, g⟩ := by
  let F : ∀ {X X' : BasedThreeManifold}, BasedCobordism X X' → (M X →ₗ[R] M X') :=
    fun W => D.value ⟨W, (exists_isOrdered W).choose⟩
  have hF : ∀ {X X' : BasedThreeManifold} (W : BasedCobordism X X') (g : W.bordism.carrier → ℝ),
      Piece.IsOrdered ⟨W, g⟩ → F W = D.value ⟨W, g⟩ := fun W g hg =>
    D.value_eq_of_isOrdered (exists_isOrdered W).choose_spec hg
  refine ⟨F, fun {X X'} W W' h => ?_, fun X => ?_, fun {X X' X''} W₁ W₂ W h => ?_, hF⟩
  · obtain ⟨g, hg⟩ := exists_isOrdered W'
    obtain ⟨f, hi⟩ := h.exists_isIso g
    show F W = F W'
    rw [hF W f (hi.isOrdered hg), hF W' g hg]
    exact D.value_eq_of_isReparamIso hi.isReparamIso (fun _ => rfl) (fun _ => rfl)
      (PieceMaps.valueProp_of_isOrdered (hi.isOrdered hg)) (PieceMaps.valueProp_of_isOrdered hg)
  · obtain ⟨g, hg, e⟩ := D.value_product X
    exact (hF _ g hg).trans e
  · obtain ⟨g, g₁, g₂, hg, hg₁, hg₂, e⟩ := D.exists_value_composite h
    show F W = (F W₂).comp (F W₁)
    rw [hF W g hg, hF W₁ g₁ hg₁, hF W₂ g₂ hg₂, e]

end FloerAnalysis
