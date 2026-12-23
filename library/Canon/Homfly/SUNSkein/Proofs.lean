/-
Modularity of Blanchet's category `H^{N,K}`: proof.
-/
import Canon.Homfly.SUNSkein.Statements
import Canon.Lemmas.Homfly.SUNSkein.Descent
import Canon.Lemmas.Homfly.SUNSkein.YoungImage
import Canon.Lemmas.TensorCat.RibbonTracePairing
import Canon.Lemmas.VerlindeSL.ModularVer
import Canon.Lemmas.VerlindeSL.ModularTransport
import Canon.Lemmas.VerlindeSL.SkeinFunctorFull
import Canon.Lemmas.VerlindeSL.SkeinFunctor

/-!
# `H^{N,K}` is a modular category: the proof

The skein category with coupons maps fully onto the Verlinde category of `SL_N` at `q = s`.
Since the endomorphisms of its empty object are scalars and the Verlinde category has no
negligible morphisms, this identifies `H^{N,K}` with a full subcategory of the Verlinde category,
in which the Young objects are the simple objects.
-/

open CategoryTheory MonoidalCategory KazhdanWenzl

noncomputable section

namespace Homfly

/-- **Modularity of Blanchet's `SU(N)` Hecke skein category.**

Route: Blanchet shows that the matrix of the Hopf link times its conjugate is a multiple of the unit
matrix. He uses that the admissible diagrams dominate, that a meridian with Kirby's colour kills
every colour except the empty diagram (by handle slides and the braiding of the Young idempotents),
and Erlijman's sum of the squares of the quantum dimensions. Departure: none of these results is
used. The category is embedded fully faithfully in the Verlinde category of quantum `SL_N` at
`q = s` (`Homfly.SUNSkeinCategory.exists_lift`, with fullness from
`VerlindeSL.Ver.map_surjective_of_braided`), where the Young idempotents cut out the simple objects
(`Homfly.CouponSkeinCategory.exists_retract_map_youngMorphism`). The Verlinde category is modular
(`VerlindeSL.Ver.isModular_twist`), and modularity is carried back
(`VerlindeSL.Ver.modular_transport`). -/
theorem sunSkeinCategory_modular_proved (N K : ℕ) (hN : 2 ≤ N) (hK : 1 ≤ K) (x s : ℂˣ)
    (_hs : IsPrimitiveRoot s (2 * (N + K))) (hxs : x ^ N = s⁻¹)
    (hx : IsPrimitiveRoot x (2 * N * (N + K))) :
    let θ := SUNSkeinCategory.twist (k := ℂ) (N := N) x s
    let V := fun μ : YoungDiagram => SUNSkeinCategory.young (k := ℂ) (N := N) x s μ
    TensorCat.IsRibbon θ ∧
      (∀ μ ∈ YoungDiagram.admissible N K, IsSimpleObject ℂ (V μ)) ∧
      (∀ μ ∈ YoungDiagram.admissible N K, ∀ ν ∈ YoungDiagram.admissible N K,
        Nonempty (V μ ≅ V ν) → μ = ν) ∧
      (YoungDiagram.admissible N K).Finite ∧
      TensorCat.Dominates ℂ (fun μ : YoungDiagram.admissible N K => V μ) ∧
      Nonempty (V ⊥ ≅ 𝟙_ (SUNSkeinCategory ℂ N x s)) ∧
      (∀ μ ∈ YoungDiagram.admissible N K,
        YoungDiagram.sunDual N μ ∈ YoungDiagram.admissible N K ∧
          Nonempty (((V μ)ᘁ : SUNSkeinCategory ℂ N x s) ≅ V (YoungDiagram.sunDual N μ))) ∧
      ∀ (Γ : Finset YoungDiagram), (∀ μ, μ ∈ Γ ↔ μ ∈ YoungDiagram.admissible N K) →
        open scoped Classical in
        (Matrix.of fun μ ν : Γ =>
          SUNSkeinCategory.hopfInvariant (k := ℂ) (N := N) x s μ.1 ν.1).det ≠ 0 := by
  intro θ V
  have hx' : IsPrimitiveRoot (x : ℂ) (2 * N * (N + K)) :=
    hx.map_of_injective (f := Units.coeHom ℂ) Units.val_injective
  have hq : (s : ℂ) = ((x : ℂ) ^ N)⁻¹ := by
    rw [← Units.val_pow_eq_pow_val, ← Units.val_inv_eq_inv_val, hxs, inv_inv]
  have hc : (x : ℂ) ^ N * (s : ℂ) = 1 := by
    rw [hq, mul_inv_cancel₀ (pow_ne_zero _ x.ne_zero)]
  have hl : orderOf (s ^ 2) = N + K :=
    VerlindeSL.orderOf_sq_of_isPrimitiveRoot (by omega) (by omega) hx' hq
  have hF : TensorCat.IsFusion ℂ (VerlindeSL.Ver s N).1 :=
    VerlindeSL.Ver.isFusion s N hN (by omega)
  obtain ⟨hR⟩ := hF.toIsMultitensor.rigid
  let _ := VerlindeSL.Ver.braided hc
  let _ : RightRigidCategory (VerlindeSL.Ver s N).1 := hR.toRightRigidCategory
  have := VerlindeSL.Ver.isIdempotentComplete s N
  obtain ⟨P, hP, hidem, -⟩ :=
    VerlindeSL.Ver.exists_alcovePieri_idem s N hN hl (show N < N + K by omega)
  obtain ⟨G, hGb, hGa, hGl, hGt, ⟨e⟩⟩ :=
    VerlindeSL.Ver.exists_couponSkeinFunctor hc hN (by omega) hR.toRightRigidCategory
  have : G.Full :=
    ⟨fun {A B} => VerlindeSL.Ver.map_surjective_of_braided hc hN (by omega) G e A B⟩
  obtain ⟨H, hHb, hHa, hHl, hHf, hHF, hHt, hHy⟩ :=
    SUNSkeinCategory.exists_lift x s (by omega) G hGt
      (fun h => (hF.unit_end.1.ne (one_ne_zero (α := ℂ))) (by
        rw [map_one, map_zero]; exact h))
      (fun f hf => by
        by_contra h0
        obtain ⟨g, hg⟩ := TensorCat.exists_ribbonTrace_comp_ne_zero ℂ (VerlindeSL.Ver.twist hc) h0
        exact hg (hf g))
  have hV : ∀ μ (h : μ ∈ YoungDiagram.admissible N K), Nonempty (H.obj (V μ) ≅
      VerlindeSL.Ver.reducedObj P ⟨μ, VerlindeSL.mem_reduced_of_admissible h⟩) := by
    intro μ h
    obtain ⟨hidem', i, r, hir, hri⟩ :=
      CouponSkeinCategory.exists_retract_map_youngMorphism hc hN hl (by omega) P hidem G e
        ⟨μ, VerlindeSL.mem_reduced_of_admissible h⟩
    obtain ⟨i', r', hir', hri'⟩ := hHy μ (mem_completionLabels_of_reduced hl h.2
      (by rw [Nat.add_sub_cancel_left]; exact h.1)) hidem'
    exact ⟨{ hom := i' ≫ r
             inv := i ≫ r'
             hom_inv_id := by
               rw [Category.assoc, ← Category.assoc r i, hri, ← hri', Category.assoc,
                 reassoc_of% hir', hir']
             inv_hom_id := by
               rw [Category.assoc, ← Category.assoc r' i', hri', ← hri, Category.assoc,
                 reassoc_of% hir, hir] }⟩
  have hsd : ∀ μ, YoungDiagram.sunDual N μ = YoungDiagram.rotatedComplement N μ := fun μ =>
    YoungDiagram.ext rfl
  refine ⟨SUNSkeinCategory.isRibbon_twist x s, ?_⟩
  simp only [hsd]
  exact VerlindeSL.Ver.modular_transport hN hK hx hc θ H hHt hP hidem V hV

end Homfly

end
