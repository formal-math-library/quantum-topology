/-
The graph invariant on all closed decorated cobordisms.
-/
import Canon.DefectTQFT.Proofs.RT.Surgery.Invariance
import Canon.DefectTQFT.Proofs.RT.Surgery.PartValue
import Canon.DefectTQFT.Proofs.RT.Surgery.Substitution
import Canon.DGGPR.Proofs.Local.FamilyParts
import Canon.DGGPR.Proofs.Spanning.Setting

/-!
# The graph invariant of closed decorated cobordisms

The surgery invariant of graphs in connected closed manifolds of a modular category gives a
number to every closed decorated cobordism.  It is multiplicative, it does not change under
linear relations in a cube, and on admissible cobordisms it is the closed invariant of the
universal construction of admissible cobordisms.

## Main results

* `DefectTQFT.RT.exists_closedValue`: the invariant with its properties.
-/

open CategoryTheory MonoidalCategory BordismB DGGPR DGGPR.Spanning
open scoped Manifold ContDiff

noncomputable section

universe v

namespace DefectTQFT.RT

variable {k : Type v} [Field k] [IsAlgClosed k] {C : Type (v + 1)} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [BraidedCategory C] [RigidCategory C] {θ : 𝟭 C ≅ 𝟭 C}

/-- **The graph invariant on closed decorated cobordisms.** -/
theorem exists_closedValue (hθ : TensorCat.IsModular k θ) {D : k}
    (hD : D ^ 2 = TensorCat.premodularDim k θ) :
    ∃ Z : ClosedGraphCobordism C → k,
      (∀ X X' : ClosedGraphCobordism C, X.IsDiffeomorphic X' → Z X = Z X') ∧
      (∀ M N X : ClosedGraphCobordism C, M.IsGluing N X → Z X = Z M * Z N) ∧
      (∀ I : ClosedGraphCobordism C,
        I.IsMappingCylinder (Diffeomorph.refl (𝓡 2)
          (DecoratedSurface.empty (C := C)).surface.carrier ∞) → Z I = 1) ∧
      (∀ X : ClosedGraphCobordism C, ConnectedSpace X.toBordismB.carrier →
        ∃ T : RibbonGraphB.InManifold C X.toBordismB.orientation, X.HasClosedGraph T ∧
          (∃ z, ReshetikhinTuraev.IsGraphInvariant k θ D T 0 z) ∧
          ∀ z, ReshetikhinTuraev.IsGraphInvariant k θ D T 0 z →
            Z X = ReshetikhinTuraev.anomalyFactor k θ D X.weight * z) ∧
      (∀ (d : SurgeryData k θ) (Z' : ClosedGraphCobordism C → k),
        IsInvariantExtension θ d.hF d.Λ d.t D (TensorCat.gaussSum k θ (-1)) Z' →
          ∀ X : ClosedGraphCobordism C, X.IsAdmissible → Z X = Z' X) ∧
      ∀ {ι : Type} [Fintype ι] {X Y : FreeMonoidalCategory (C × Bool)}
        (W : ι → ClosedGraphCobordism C) (E : ι → RibbonDiagramB C X Y) (c : ι → k),
        IsCubeFamily W E → ∑ a, c a • RibbonDiagramB.eval θ (E a) = 0 →
          ∑ a, c a * Z (W a) = 0 := by
  obtain ⟨d⟩ := nonempty_surgeryData k hθ
  have hδ : D / TensorCat.gaussSum k θ (-1) ≠ 0 :=
    div_ne_zero (d.ne_zero hD) (right_ne_zero_of_mul (d.hd ▸ d.hd0))
  set Z := componentProduct (D / TensorCat.gaussSum k θ (-1))
    (graphPartValue (C := C) θ D) with hZ
  have hnat := isNaturalValue_graphPartValue (C := C) (θ := θ) (D := D)
  have hinv : ∀ (N N' : BordismB.ClosedOrientedManifold 3) [ConnectedSpace N.carrier]
      [ConnectedSpace N'.carrier] (T : RibbonGraphB.InManifold C N.orientation)
      (T' : RibbonGraphB.InManifold C N'.orientation)
      (f : N.carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ N'.carrier),
      Lyubashenko.IsPairDiffeomorphism f T T' → ∀ z z' : k,
        ReshetikhinTuraev.IsGraphInvariant k θ D T 0 z →
          ReshetikhinTuraev.IsGraphInvariant k θ D T' 0 z' → z = z' :=
    fun N N' _ _ T T' f hf z z' => eq_of_isPairDiffeomorphism hθ hf
  have hclosed : ∀ X : ClosedGraphCobordism C, ConnectedSpace X.toBordismB.carrier →
      ∃ T : RibbonGraphB.InManifold C X.toBordismB.orientation, X.HasClosedGraph T ∧
        (∃ z, ReshetikhinTuraev.IsGraphInvariant k θ D T 0 z) ∧
        ∀ z, ReshetikhinTuraev.IsGraphInvariant k θ D T 0 z →
          Z X = ReshetikhinTuraev.anomalyFactor k θ D X.weight * z := by
    intro X hc
    obtain ⟨T, hT, hiff⟩ := exists_connected_graphPartValue (θ := θ) (D := D) X
    have hex := exists_isGraphPartValue hθ hD (X := X) (U := ⊤)
      ⟨isClosed_univ, isConnected_univ⟩
    refine ⟨T, hT, hex.imp fun z => (hiff z).2, fun z hz => ?_⟩
    rw [hZ, componentProduct_connected, graphPartValue, dif_pos hex,
      hex.choose_spec.unique hinv ((hiff z).1 hz)]
    rfl
  have hmul : ∀ M N X : ClosedGraphCobordism C, M.IsGluing N X → Z X = Z M * Z N :=
    fun M N X h => componentProduct_mul hnat hδ h
  refine ⟨Z, fun X X' h => componentProduct_congr hnat h, hmul,
    fun I h => componentProduct_one h, hclosed, fun e Z' hZ' X hX => ?_, ?_⟩
  · rw [hZ'.parts X, hZ, componentProduct]
    exact congrArg _ (finprod_mem_congr rfl fun U hU => graphPartValue_eq_partValue e hθ hD hX hU)
  intro ι _ A B W E c hW hsum
  cases isEmpty_or_nonempty ι
  · exact Finset.sum_eq_zero fun a _ => isEmptyElim a
  obtain ⟨P, Q, hP, hPQ⟩ := hW.exists_parts
  choose Tc hTc _ hval using fun a => hclosed (P a) (hPQ a).1
  obtain ⟨n, z, hz, h0⟩ := exists_graphInvariants_sum_eq_zero hθ hD c hsum hP
    (fun a => (hPQ a).1)
    Tc hTc
  have hW' : ∀ a, Z (W a) = ReshetikhinTuraev.anomalyFactor k θ D n * z a * Z Q := fun a => by
    rw [hmul _ _ _ (hPQ a).2.1, hval a (z a) (hz a).2, (hz a).1]
  calc ∑ a, c a * Z (W a)
      = ∑ a, ReshetikhinTuraev.anomalyFactor k θ D n * Z Q * (c a * z a) :=
        Finset.sum_congr rfl fun a _ => by rw [hW' a]; ring
    _ = 0 := by rw [← Finset.mul_sum, h0, mul_zero]

end DefectTQFT.RT
