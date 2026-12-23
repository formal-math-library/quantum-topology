/-
Blanchet's category gives the Witten–Reshetikhin–Turaev theory of `SU(N)`: proof.
-/
import Canon.Bridge.Proofs.Homfly.SUNModel
import Canon.Bridge.Proofs.ReshetikhinTuraev.LevelModel
import Canon.Bridge.Proofs.ReshetikhinTuraev.Phase
import Canon.Bridge.Proofs.ReshetikhinTuraev.TimesCircle.Sum
import Canon.Homfly.GraphBasis.Proofs.Category.Modular
import Canon.Homfly.SUNTQFT.Proofs.RestrictedTheory
import Canon.Homfly.SUNTQFT.Statements
import Canon.Lemmas.Bordism.BentCylinderTrace
import Canon.Lemmas.ReshetikhinTuraev.Diffeomorphic
import Canon.Lemmas.TensorCat.VerlindeGenus
import Canon.ReshetikhinTuraev.StateSpace

/-!
# The field theory of `H^{N,K}` and the `SU(N)` invariants: the proof

The completed category is modular and equivalent to the quantum group category of the level, so
it has the invariants of that category.  The universal construction on its closed values with
coloured graphs is a field theory, whose restriction to surfaces without points has these
invariants as numbers and so the dimensions of the state spaces of Reshetikhin and Turaev.
-/

noncomputable section

open CategoryTheory MonoidalCategory BordismB DGGPR QuantumGroup
open scoped Manifold ContDiff TensorProduct

namespace SkeinStructure.SUNTQFT

/-- A closed extended bordism is orientation-preservingly diffeomorphic to a closed manifold. -/
theorem exists_closedManifold_preserves
    (X : ExtendedBordismB BordismB.ExtendedSurface.empty BordismB.ExtendedSurface.empty) :
    ∃ (M : ClosedOrientedManifold 3) (Φ : M.carrier ≃ₘ^∞⟮𝓡 3, 𝓡∂ 3⟯ X.toBordismB.carrier),
      M.orientation.Preserves X.toBordismB.orientation Φ := by
  have : IsEmpty BordismB.ExtendedSurface.empty.surface.toOther.carrier :=
    inferInstanceAs (IsEmpty Empty)
  obtain ⟨M, κ, hκ⟩ := X.toBordismB.toOther.exists_closedOrientedManifold_diffeomorph
  exact ⟨ClosedOrientedManifold.ofOther M, κ.trans X.toBordismB.toOtherDiffeomorph.symm, fun x =>
    (Manifold.ModelChange.preserves_equiv_symm _ _ X.toBordismB.orientation (κ x)).comp
      (((Manifold.Orientation.ofOther M.orientation).preserves_toOther_iff
        (OverCollarModel.orientation X.toBordismB.carrier X.toBordismB.orientation) κ).1 hκ x)
      (X.toBordismB.toOtherDiffeomorph.symm.mdifferentiable (by simp) _)
      (κ.mdifferentiable (by simp) _)⟩

/-- The parameters of level `K`: `x` is a primitive root of order `2N(N+K)` and `s = x^{-N}`. -/
theorem isPrimitiveRoot_of_exp (N K : ℕ) (hN : 2 ≤ N) (hK : 1 ≤ K) (x s : ℂˣ)
    (hs : (s : ℂ) = Complex.exp (Real.pi * Complex.I / (N + K)))
    (hx : (x : ℂ) = Complex.exp (-(Real.pi * Complex.I) / (N * (N + K)))) :
    IsPrimitiveRoot (x : ℂ) (2 * N * (N + K)) ∧ s = (x ^ N)⁻¹ := by
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hNK0 : (N : ℂ) + K ≠ 0 := by exact_mod_cast (show N + K ≠ 0 by omega)
  refine ⟨?_, eq_inv_of_mul_eq_one_right (Units.ext ?_)⟩
  · have h := (Complex.isPrimitiveRoot_exp (2 * N * (N + K)) (by positivity)).inv
    rwa [← Complex.exp_neg, show -(2 * (Real.pi : ℂ) * Complex.I / ↑(2 * N * (N + K))) =
      -((Real.pi : ℂ) * Complex.I) / (N * (N + K)) by push_cast; field_simp, ← hx] at h
  · rw [Units.val_mul, Units.val_pow_eq_pow_val, hx, hs, ← Complex.exp_nat_mul, ← Complex.exp_add,
      Units.val_one, ← Complex.exp_zero]
    congr 1
    field_simp
    ring

end SkeinStructure.SUNTQFT

namespace Homfly

open SkeinStructure.SUNTQFT

/-- **Blanchet's Hecke-algebra theory recovers the `SU(N)` Witten–Reshetikhin–Turaev
invariants.**

Route: Blanchet quotes the quantum group side.  `H^{N,K}` is modular
(`SkeinStructure.GraphBasis.isModular_additiveCompletion_sunSkein`).  Kirby's theorem, by which the
surgery formula is an invariant, enters through `ReshetikhinTuraev.exists_closedInvariant`.  The
invariants are those of the quantum group category through an equivalence
(`Homfly.exists_unitaryModel_sunSkein`), in place of Yokota's link invariants.  The theory is the
universal construction (`SkeinStructure.GraphBasis.exists_graphTheory`, spanned by fillings by
`SkeinStructure.GraphBasis.exists_spansBeside`), restricted to surfaces without points
(`SkeinStructure.SUNTQFT.exists_restrictedTheory`).  Departs from the handlebody bases in one
point: `V(S)` is identified with the state space by counting dimensions, as the number of
`S × S¹`, a phase being of modulus one in a unitary model. -/
theorem sunSkein_tqft_eq_wrt_proved (N K : ℕ) (hN : 2 ≤ N) (hK : 1 ≤ K) (x s : ℂˣ)
    (hs : (s : ℂ) = Complex.exp (Real.pi * Complex.I / (N + K)))
    (hx : (x : ℂ) = Complex.exp (-(Real.pi * Complex.I) / (N * (N + K))))
    (C : CartanDatum (Fin (N - 1))) (hC : C.cartan = CartanMatrix.A (N - 1))
    (hd : ∀ i, C.d i = 1) :
    let H := TensorCat.additiveCompletion (SUNSkeinCategory ℂ N x s)
    let θ : 𝟭 H ≅ 𝟭 H := TensorCat.additiveTwist (SUNSkeinCategory.twist x s)
    TensorCat.IsModular ℂ θ ∧
    (∃ e : YoungDiagram.admissible N K ≃ TensorCat.SimpleClass H,
      ∀ μ : YoungDiagram.admissible N K,
        Nonempty ((e μ).out ≅
          (TensorCat.additiveCompletion.embedding (SUNSkeinCategory ℂ N x s)).obj
            (SUNSkeinCategory.young x s μ.1))) ∧
    ∀ D : ℂ, D ^ 2 = TensorCat.premodularDim ℂ θ →
      ∃ (_ : BraidedCategory (Tilting.quantumGroupCategory C (x⁻¹ ^ C.index)))
        (_ : RightRigidCategory (Tilting.quantumGroupCategory C (x⁻¹ ^ C.index)))
        (θQ : 𝟭 (Tilting.quantumGroupCategory C (x⁻¹ ^ C.index)) ≅
          𝟭 (Tilting.quantumGroupCategory C (x⁻¹ ^ C.index))),
        Tilting.quantumGroupCategory.IsRMatrixRibbon C x⁻¹ θQ ∧
        TensorCat.IsModular ℂ θQ ∧
        D ^ 2 = TensorCat.premodularDim ℂ θQ ∧
        (∀ (M : ClosedOrientedManifold 3) (z : ℂ),
          ReshetikhinTuraev.IsInvariant ℂ θ D M.carrier M.orientation z ↔
            ReshetikhinTuraev.IsInvariant ℂ θQ D M.carrier M.orientation z) ∧
        ∃ (_ : Finite (TensorCat.SimpleClass H))
          (obj : DecoratedSurface H → ModuleCat.{0} ℂ)
          (map : ∀ {S T : DecoratedSurface H}, DecoratedCobordism S T → (obj S ⟶ obj T))
          (μ : ∀ S T : DecoratedSurface H, (obj S ⊗ obj T : ModuleCat.{0} ℂ) ≅ obj (S.sum T))
          (u : 𝟙_ (ModuleCat.{0} ℂ) ≅ obj DecoratedSurface.empty),
          ReshetikhinTuraev.IsGraphTQFT ℂ θ D obj map μ u ∧
          let V : BordismB.ExtendedSurface → ModuleCat.{0} ℂ := fun S =>
            obj ⟨S, ∅, Set.finite_empty, Set.injOn_empty _⟩
          ∃ Z : ExtendedTQFTB fun S => V S,
            Z.unit.symm 1 = u.hom.hom (1 : ℂ) ∧
            (∀ (S S' : BordismB.ExtendedSurface) (X : ExtendedBordismB S S'),
              ∃ M : DecoratedCobordism (C := H) ⟨S, ∅, Set.finite_empty, Set.injOn_empty _⟩
                  ⟨S', ∅, Set.finite_empty, Set.injOn_empty _⟩,
                M.toBordismB = X.toBordismB ∧ M.weight = X.weight ∧ M.graph.nhd = ∅ ∧
                Z.map X = (map M).hom) ∧
            (∀ (S S' : BordismB.ExtendedSurface)
              (M : DecoratedCobordism (C := H)
                (DecoratedSurface.sum ⟨S, ∅, Set.finite_empty, Set.injOn_empty _⟩
                  ⟨S', ∅, Set.finite_empty, Set.injOn_empty _⟩)
                ⟨S.sum S', ∅, Set.finite_empty, Set.injOn_empty _⟩),
              M.IsMappingCylinder (Diffeomorph.refl _ (S.sum S').surface.carrier _) →
              ∀ (v : V S) (w : V S'),
                Z.tensor S S' (v ⊗ₜ[ℂ] w) = (map M).hom ((μ _ _).hom.hom (v ⊗ₜ[ℂ] w))) ∧
            (∀ S : BordismB.ExtendedSurface, Module.Finite ℂ (V S)) ∧
            (∀ (g : ℕ) (S : BordismB.ExtendedSurface), Surface.IsOfType S.surface.carrier g 0 0 →
              Nonempty (V S ≃ₗ[ℂ] ReshetikhinTuraev.stateSpace ℂ H g)) ∧
            ∀ X : ExtendedBordismB BordismB.ExtendedSurface.empty BordismB.ExtendedSurface.empty,
              ∃ z : ℂ, ReshetikhinTuraev.IsInvariant ℂ θQ D X.toBordismB.carrier
                X.toBordismB.orientation z ∧
              Z.unit (Z.map X (Z.unit.symm 1)) =
                (D / TensorCat.gaussSum ℂ θQ (-1)) ^ X.weight * z := by
  intro H θ
  obtain ⟨hxprim, hsx⟩ := isPrimitiveRoot_of_exp N K hN hK x s hs hx
  obtain ⟨hmodH, e, he⟩ :=
    SkeinStructure.GraphBasis.isModular_additiveCompletion_sunSkein (k := ℂ) hN hK x s hxprim hsx
  refine ⟨hmodH, ⟨e, he⟩, fun D hD => ?_⟩
  obtain ⟨⟨bQ, rQ, θQ, hθQ, hmodQ, hdimQ, hgauss, hinv⟩, U, i₁, i₂, i₃, i₄, i₅, i₆,
      i₇, i₈, i₉, i₁₀, E, iE, hU, hpU, hE, hE', hE'', hpos⟩ :=
    exists_unitaryModel_sunSkein N K hN hK x s hs hx C hC hd hmodH (Nat.card_congr e).symm
  have hfinH : Finite (TensorCat.SimpleClass H) := hmodH.2.1
  let _ : Fintype (TensorCat.SimpleClass H) := Fintype.ofFinite _
  have hnorm : ‖D / TensorCat.gaussSum ℂ θ (-1)‖ = 1 := by
    have := Canon.IsMultifusionCategory.finite_simpleClass (k := ℂ) (C := U)
    let _ : Fintype (Canon.SimpleClass U) := Fintype.ofFinite _
    obtain ⟨hdim, -⟩ := ReshetikhinTuraev.isInvariant_iff_of_equivalence hmodH hpos hpU E
    have htw : TensorCat.PreservesTwist E (TensorCat.otherTwist U) θ := fun Y =>
      ReshetikhinTuraev.map_twist_of_isModular hmodH hpos hpU E Y
    have hg := TensorCat.otherGaussSumInv_eq ℂ (TensorCat.isRibbon_otherTwist U)
      ((TensorCat.isPremodular_iff_of_preservesTwist ℂ E htw).2 hmodH.1)
    rw [TensorCat.toOtherRibbonCategory_otherTwist] at hg
    rw [TensorCat.gaussSum_map ℂ E htw, ← hg,
      ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, ← Complex.normSq_eq_norm_sq]
    exact Complex.ofReal_injective (by
      rw [← Complex.mul_conj, hpU.mul_conj_phase hU (hD.trans hdim.symm), Complex.ofReal_one])
  obtain ⟨obj, map, μ, u, hgraph, Z, hu, hZmap, hZtensor, hfin, hnum⟩ :=
    exists_restrictedTheory hmodH hD
  choose M Φ hΦ using exists_closedManifold_preserves
  have hclosed : ∀ (Y : ExtendedBordismB BordismB.ExtendedSurface.empty
      BordismB.ExtendedSurface.empty) {z : ℂ}, ReshetikhinTuraev.IsInvariant ℂ θ D
        Y.toBordismB.carrier Y.toBordismB.orientation z →
      ReshetikhinTuraev.IsInvariant ℂ θ D (M Y).carrier (M Y).orientation z := fun Y z hz =>
    hz.map_diffeomorph _ (hΦ Y).diffeomorph_symm finrank_euclideanSpace_fin
  refine ⟨bQ, rQ, θQ, hθQ, hmodQ, hD.trans hdimQ, fun M z => hinv D M z, hfinH, obj, map, μ, u,
    hgraph, Z, hu, hZmap, hZtensor, fun S => hfin _, fun g S hS' => ?_, fun X => ?_⟩
  · have := hmodH.1.1
    have := TensorCat.IsLocallyFinite.finite_hom (k := ℂ) (C := H)
    have : Module.Finite ℂ (ReshetikhinTuraev.stateSpace ℂ H g) := inferInstanceAs
      (Module.Finite ℂ (𝟙_ H ⟶ BraidRep.tensorPow (ReshetikhinTuraev.handleObject H) g))
    obtain ⟨B, hB, hv⟩ := Z.exists_closed_prod_circle_eq_finrank S
    obtain ⟨z, hz, hz'⟩ := hnum B
    have h := congrArg (‖·‖) ((hv.symm.trans hz').trans
      (congrArg ((D / TensorCat.gaussSum ℂ θ (-1)) ^ B.weight * ·)
        ((ReshetikhinTuraev.IsInvariant.eq_sum_of_homeomorph_prod_circle (hclosed B hz) hS'
            ⟨(Φ B).toHomeomorph.trans hB.some⟩).trans
          (hmodH.natCast_finrank_unit_hom_tensorPow ℂ hD g).symm)))
    simp only [norm_mul, norm_zpow, hnorm, one_zpow, one_mul, Complex.norm_natCast,
      Nat.cast_inj] at h
    have := hfin (DGGPR.DecoratedSurface.ofExtended (C := H) S)
    exact ⟨LinearEquiv.ofFinrankEq _ _ h⟩
  · obtain ⟨z, hz, hz'⟩ := hnum X
    exact ⟨z, ((hinv D _ z).1 (hclosed X hz)).map_diffeomorph (Φ X) (hΦ X)
      finrank_euclideanSpace_fin, hgauss (-1) ▸ hz'⟩

end Homfly

end
