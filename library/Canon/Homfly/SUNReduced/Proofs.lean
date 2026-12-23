/-
Blanchet's reduced `SU(N)` modular category and theory for coprime rank and level: proof.
-/
import Canon.Bridge.Proofs.Homfly.SUNModel
import Canon.Bridge.Proofs.ReshetikhinTuraev.DeligneInvariant
import Canon.Bridge.Proofs.ReshetikhinTuraev.SubcategoryModel
import Canon.Homfly.SUNReduced.Proofs.Category
import Canon.Homfly.SUNReduced.Proofs.FieldTheory
import Canon.Homfly.SUNReduced.Statements
import Canon.Homfly.SUNReduced.Proofs.Antisymmetriser
import Canon.Lemmas.FurtherTheory.RestrictedTheory
import Canon.Lemmas.StatementNotions.SUNReduced.RowDegree
import Canon.Lemmas.TensorCat.NormalisedModularRelation

/-!
# The reduced theory of `H^{N,K}`, `gcd(N, K) = 1`: the proof

The part of degree zero has its graph field theory, whose restriction is the reduced theory; it
inherits a unitary model from that of the whole category, which gives the state spaces.  The
invariants factor along the Deligne product; those of the whole category are the invariants of
the quantum group category of the level.
-/

noncomputable section

open CategoryTheory MonoidalCategory BordismB DGGPR QuantumGroup
open scoped Manifold ContDiff

namespace Homfly

/-- **Blanchet's reduced `SU(N)` category and theory, coprime case.**

Route: for the braiding, framing and dimension of the column `(1^N)`,
`Homfly.antisymmetriser_negligibleQuotient`: a functor to the Verlinde category of `SL_N` kills
only negligible morphisms and sends that object to the unit.  The rows of degree divisible by `N`
are reduced to diagrams by the scalar double braiding with the simple current
(`Homfly.SUNSkeinCategory.sum_rows_iff_sum_young`).  Simple objects,
invertible rectangles, free orbits and modularity are read through the equivalence with the
Verlinde category (`Homfly.SUNSkeinCategory.exists_verlindeEquivalence`, in
`Homfly.sunSkein_reduced_category`), where Blanchet uses sliding and Kirby colours; modularity of
the whole category there is `VerlindeSL.Ver.isModular_twist`, and `H` splits by
`TensorCat.exists_isModularDeligneProduct_of_isModularSubcategory`.  Departs from Blanchet's proof
of the reduction formula by spin refinements and cabling: the invariant factors along the Deligne
product (`ReshetikhinTuraev.exists_isInvariant_of_isModularDeligneProduct`).  For the theory
Blanchet quotes Turaev; here it is the restriction of the graph theory of the part of degree zero
(`SkeinStructure.SUNTQFT.exists_restrictedTheory_of_unitaryModel`), whose state spaces are counted
with a unitary model of that part
(`ReshetikhinTuraev.exists_unitaryEquivalence_of_isModularSubcategory`) taken from that of `H`
(`Homfly.exists_unitaryModel_sunSkein`, also used for the invariant of `SU(N)`). -/
theorem sunSkein_reduced_proved (N K : ℕ) (x s : ℂˣ)
    (hNK : 2 ≤ N ∧ 1 ≤ K ∧ Nat.Coprime N K ∧
      (s : ℂ) = Complex.exp (Real.pi * Complex.I / (N + K)) ∧
      (x : ℂ) = Complex.exp (-(Real.pi * Complex.I) / (N * (N + K)))) :
    let H := (TensorCat.additiveCompletion (SUNSkeinCategory ℂ N x s)).carrier
    let θ : 𝟭 H ≅ 𝟭 H := TensorCat.additiveTwist (SUNSkeinCategory.twist x s)
    let V : YoungDiagram → H := fun μ =>
      (TensorCat.additiveCompletion.embedding (SUNSkeinCategory ℂ N x s)).obj
        (SUNSkeinCategory.young x s μ)
    let rect : ℕ → ℕ → YoungDiagram := fun j a =>
      YoungDiagram.ofRowLens (List.replicate j a)
        (List.sortedGE_iff_pairwise.2 (List.pairwise_replicate.2 (Or.inr le_rfl)))
    let Γ : Set YoungDiagram := YoungDiagram.admissible N K
    let Γ₀ : Set YoungDiagram := {μ | μ ∈ Γ ∧ N ∣ μ.cells.card}
    let P₀ : ObjectProperty H := SUNSkeinCategory.reducedSubcategory ℂ N x s
    let v : ℂˣ := (s ^ N)⁻¹
    let z : ℂ := (s : ℂ) - (↑s⁻¹ : ℂ)
    let d : ℂ := QuantumGroup.qInt s N
    let S := SkeinCategory ℂ x v z d
    let θS : 𝟭 (TensorCat.idempotentCompletion S) ≅ 𝟭 (TensorCat.idempotentCompletion S) :=
      TensorCat.karoubiTwist (SkeinCategory.twist x v z d)
    let o : S := SkeinCategory.obj x v z d [false]
    let g := antisymmetriser x s o N
    let V₁ := V (rect 1 1)
    let W := V (rect 1 K)
    let 𝕄 := ClosedOrientedManifold 3
    let τ := fun (D : ℂ) (M : 𝕄) (c : ℂ) =>
      ReshetikhinTuraev.IsInvariant ℂ θ D M.carrier M.orientation c
    let act := fun j μ => V (rect j K) ⊗ V μ
    ((((↑v⁻¹ : ℂ) - v) / z = d ∧ x ^ N = s⁻¹ ∧
      ∃ (hθ : TensorCat.IsTwist θS) (hg : g ≫ g = g),
        let X : TensorCat.idempotentCompletion S :=
          (⟨BraidRep.tensorPow o N, g, hg⟩ : Idempotents.Karoubi S)
        letI := TensorCat.twistPivotal θS hθ
        let I := TensorIdeal.negligible ℂ (TensorCat.idempotentCompletion S)
        let A := I.quotientMonoidalFunctor.1.obj X
        TensorCat.ribbonScalarDim ℂ θS X = 1 ∧
          TensorCat.IsInvertible A ∧
          (TensorIdeal.Quotient.natIsoId I θS).hom.app A = 𝟙 A ∧
          BraidedCategory.IsTransparent A) ∧
    (Nonempty (V (rect N 1) ≅ 𝟙_ H) ∧
      TensorCat.ribbonScalarDim ℂ θ V₁ = d ∧
      TensorCat.twistScalar ℂ θ V₁ =
        Complex.exp (Real.pi * Complex.I * (N - 1 / (N : ℂ)) / (N + K))) ∧
    (∀ (C : CartanDatum (Fin (N - 1))) (D : ℂ),
      C.cartan = CartanMatrix.A (N - 1) ∧ C.d = 1 ∧ D ^ (2 : ℕ) = TensorCat.premodularDim ℂ θ →
        let Q := (Tilting.quantumGroupCategory C (x⁻¹ ^ C.index)).carrier
        ∃ (_ : BraidedCategory Q) (_ : RightRigidCategory Q) (θQ : 𝟭 Q ≅ 𝟭 Q),
          Tilting.quantumGroupCategory.IsRMatrixRibbon C x⁻¹ θQ ∧
          TensorCat.IsModular ℂ θQ ∧
          D ^ 2 = TensorCat.premodularDim ℂ θQ ∧
          ∀ (M : 𝕄) (z : ℂ),
            τ D M z ↔
              ReshetikhinTuraev.IsInvariant ℂ θQ D M.carrier M.orientation z)) ∧
    ∃ _ : TensorCat.IsFusion ℂ H,
      let P := TensorCat.maximalPointedSubcategory ℂ H
      (((TensorCat.IsRibbon θ ∧
          ∃ e : Γ ≃ TensorCat.SimpleClass H, ∀ μ : Γ, Nonempty ((e μ).out ≅ V μ.1)) ∧
        (∀ μ ∈ Γ, TensorCat.IsInvertible (V μ) ↔ ∃ j, j < N ∧ μ = rect j K) ∧
        (∀ j < N, Nonempty (BraidRep.tensorPow W j ≅ V (rect j K))) ∧
        Nonempty (BraidRep.tensorPow W N ≅ 𝟙_ H)) ∧
      -- (1), (2), (3)
      ((∀ μ ∈ Γ, ∀ j < N, Nonempty (act j μ ≅ V μ) → j = 0) ∧
        (∀ μ ∈ Γ, ∃! ν : YoungDiagram, ν ∈ Γ₀ ∧
          ∃ j, j < N ∧ Nonempty (act j μ ≅ V ν)) ∧
        (∀ X : H, Simple X → P₀ X → ∃! μ : YoungDiagram, μ ∈ Γ₀ ∧ Nonempty (X ≅ V μ)) ∧
        ∀ μ ∈ Γ₀, P₀ (V μ)) ∧
      (TensorCat.IsModularSubcategory ℂ θ P₀ ∧ TensorCat.IsModularSubcategory ℂ θ P)) ∧
      let C₀ := P₀.FullSubcategory
      let CP := P.FullSubcategory
      let 𝒮 := DecoratedSurface C₀
      let ES := BordismB.ExtendedSurface
      let e : ES → 𝒮 := fun S => ⟨S, ∅, Set.finite_empty, Set.injOn_empty _⟩
      ∃ (_ : P₀.IsMonoidal) (_ : RightRigidCategory C₀)
        (_ : P.IsMonoidal) (_ : RightRigidCategory CP)
        (_ : Limits.HasFiniteBiproducts C₀)
        (_ : Finite (TensorCat.SimpleClass C₀)),
        let θ₀ := TensorCat.restrictTwist P₀ θ
        let θP := TensorCat.restrictTwist P θ
        (∃ (T : C₀ × CP ⥤ H) (_ : T.Monoidal),
          TensorCat.IsModularDeligneProduct ℂ T θ₀ θP θ) ∧
        -- (4)
        ∀ D₀ : ℂ, D₀ ^ (2 : ℕ) = TensorCat.premodularDim ℂ θ₀ →
          (∀ DP : ℂ, DP ^ (2 : ℕ) = TensorCat.premodularDim ℂ θP →
            ∀ M : 𝕄, ∃ z₀ zP : ℂ,
              ReshetikhinTuraev.IsInvariant ℂ θ₀ D₀ M.carrier M.orientation z₀ ∧
              ReshetikhinTuraev.IsInvariant ℂ θP DP M.carrier M.orientation zP ∧
              τ (D₀ * DP) M (z₀ * zP)) ∧
          ∃ (obj : 𝒮 → ModuleCat.{0} ℂ)
            (map : ∀ {S T : 𝒮}, DecoratedCobordism S T → (obj S ⟶ obj T))
            (μ : ∀ S T : 𝒮, obj S ⊗ obj T ≅ obj (S.sum T))
            (u : 𝟙_ (ModuleCat.{0} ℂ) ≅ obj DecoratedSurface.empty),
            ReshetikhinTuraev.IsGraphTQFT ℂ θ₀ D₀ obj @map μ u ∧
            ∃ Z : ExtendedTQFTB fun S => obj (e S),
              FurtherTheory.IsRestriction obj @map μ u Z ∧
              (∀ (g : ℕ) (S : ES), Surface.IsOfType S.surface.carrier g 0 0 →
                Nonempty (obj (e S) ≃ₗ[ℂ] ReshetikhinTuraev.stateSpace ℂ C₀ g)) ∧
              ∀ X : ExtendedBordismB BordismB.ExtendedSurface.empty BordismB.ExtendedSurface.empty,
                ∃ z : ℂ,
                ReshetikhinTuraev.IsInvariant ℂ θ₀ D₀ X.toBordismB.carrier
                  X.toBordismB.orientation z ∧
                Z.unit (Z.map X (Z.unit.symm 1)) =
                  (D₀ / TensorCat.gaussSum ℂ θ₀ (-1)) ^ X.weight * z := by
  intro H θ V rect Γ Γ₀ P₀ v z d S θS o g V₁ W 𝕄 τ act
  obtain ⟨hN, hK, -, hs, hx⟩ := id hNK
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hNK0 : (N : ℂ) + K ≠ 0 := by exact_mod_cast (show N + K ≠ 0 by omega)
  have hxprim : IsPrimitiveRoot (x : ℂ) (2 * N * (N + K)) := by
    have h := (Complex.isPrimitiveRoot_exp (2 * N * (N + K)) (by positivity)).inv
    rwa [← Complex.exp_neg, show -(2 * (Real.pi : ℂ) * Complex.I / ↑(2 * N * (N + K))) =
      -((Real.pi : ℂ) * Complex.I) / (N * (N + K)) by push_cast; field_simp, ← hx] at h
  have hc : (x : ℂ) ^ N * (s : ℂ) = 1 := by
    rw [hx, hs, ← Complex.exp_nat_mul, ← Complex.exp_add, ← Complex.exp_zero]
    congr 1
    field_simp
    ring
  have hl : orderOf (s ^ 2) = N + K :=
    VerlindeSL.orderOf_sq_of_isPrimitiveRoot (by omega) (by omega) hxprim
      (eq_inv_of_mul_eq_one_right hc)
  have hxs : x ^ N = s⁻¹ := Units.ext (by
    rw [Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val]
    exact eq_inv_of_mul_eq_one_left hc)
  have hiff := SUNSkeinCategory.sum_rows_iff_sum_young hN hK hxs
    (IsPrimitiveRoot.coe_units_iff.1 hxprim)
  have hP₀eq : P₀ = fun X : H => ∃ (n : ℕ) (f : Fin n → Γ₀), ∃ b : Limits.Bicone fun i => V (f i).1,
      Nonempty b.IsBilimit ∧ Nonempty (b.pt ≅ X) := funext fun X => propext (hiff X)
  obtain ⟨hmodH, hfirst, hfus, ⟨⟨hrib, e, he⟩, hinvb, hpow, hpowN⟩, hclauses, ⟨hP₀, hPP⟩, hrest⟩ :=
    sunSkein_reduced_category N K x s hNK
  rw [← hP₀eq] at hclauses hP₀
  rw [← hP₀eq] at hrest
  obtain ⟨iM₀, iR₀, iMP, iRP, iB₀, iF₀, ⟨T, iT, hT⟩, -⟩ := hrest
  have hmem : ∀ μ ∈ Γ₀, P₀ (V μ) := fun μ hμ => by
    let b : Limits.Bicone fun _ : Fin 1 => V μ :=
      { pt := V μ
        π := fun _ => 𝟙 _
        ι := fun _ => 𝟙 _
        ι_π := fun i j => by obtain rfl := Subsingleton.elim i j; simp }
    exact (hiff _).2 ⟨1, fun _ => ⟨μ, hμ⟩, b,
      ⟨Limits.isBilimitOfTotal b (by simp [b])⟩, ⟨Iso.refl _⟩⟩
  have : P₀.IsMonoidal := iM₀
  let _ : RightRigidCategory P₀.FullSubcategory := iR₀
  have : Limits.HasFiniteBiproducts P₀.FullSubcategory := iB₀
  have : Finite (TensorCat.SimpleClass P₀.FullSubcategory) := iF₀
  refine ⟨⟨antisymmetriser_negligibleQuotient hN hxs (by omega), hfirst,
    fun C D hCD => ?_⟩, hfus, ⟨⟨⟨hrib, e, he⟩, hinvb, hpow, hpowN⟩,
    ⟨hclauses.1, hclauses.2.1, hclauses.2.2, hmem⟩, ⟨hP₀, hPP⟩⟩,
    iM₀, iR₀, iMP, iRP, iB₀, iF₀, ⟨T, iT, hT⟩, fun D₀ hD₀ => ⟨fun DP hDP M =>
      ReshetikhinTuraev.exists_isInvariant_of_isModularDeligneProduct T hmodH hT hD₀ hDP M, ?_⟩⟩
  · obtain ⟨hC, hd, hD⟩ := hCD
    obtain ⟨⟨bQ, rQ, θQ, hθQ, hmodQ, hdimQ, -, hinv⟩, -⟩ :=
      exists_unitaryModel_sunSkein N K hN hK x s hs hx C hC (congrFun hd) hmodH
        (Nat.card_congr e).symm
    exact ⟨bQ, rQ, θQ, hθQ, hmodQ, hD.trans hdimQ, fun M z => hinv D M z⟩
  obtain ⟨-, U, i₁, i₂, i₃, i₄, i₅, i₆, i₇, i₈, i₉, i₁₀, E, iE, hU, hpU, hE, hE', hE'', hpos⟩ :=
    exists_unitaryModel_sunSkein N K hN hK x s hs hx (QuantumGroup.CartanDatum.typeA (N - 1)) rfl
      (fun _ => rfl) hmodH (Nat.card_congr e).symm
  obtain ⟨hmod₀, U₀, j₁, j₂, j₃, j₄, j₅, j₆, j₇, j₈, j₉, j₁₀, F₀, iF, hU₀, hpU₀, hF, hF', hF'',
      hpos₀⟩ := ReshetikhinTuraev.exists_unitaryEquivalence_of_isModularSubcategory hmodH hU hpU E
    hpos P₀ hP₀
  obtain ⟨obj, map, μ, u, hG, Z, hunit, hmap, htensor, -, hspace, hnum⟩ :=
    SkeinStructure.SUNTQFT.exists_restrictedTheory_of_unitaryModel hmod₀ hU₀ hpU₀ F₀ hpos₀ hD₀
  exact ⟨obj, map, μ, u, hG, Z, FurtherTheory.isRestriction_of_representatives hG.1
    (fun S S' X => (hmap S S' X).imp fun M h =>
      ⟨h.1, h.2.1, FurtherTheory.figure_of_nhd_eq_empty _ h.2.2.1, h.2.2.2⟩) hunit htensor,
    hspace, hnum⟩

end Homfly

end
