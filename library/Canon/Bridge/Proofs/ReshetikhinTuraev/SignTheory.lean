/-
The theory of the other square root of the dimension, from that of one of them.
-/
import Canon.Lemmas.Bordism.BentCylinderTrace
import Canon.Lemmas.Bordism.CylinderUnitLeft
import Canon.Lemmas.Bordism.ExtendedTQFTProduct
import Canon.Lemmas.CGP.EmptyCobordism
import Canon.Lemmas.WRT.LevelThreeSurgeryValue
import Canon.TensorCat.GaussSum
import Canon.WRT.TQFT.Proofs

/-!
# The theory of the other square root

The theory of Blanchet, Habegger, Masbaum and Vogel at `p = 3` and `A = exp (-π i / 3)` is
invertible: its numbers of closed extended bordisms are signs, so its spaces are lines, and on a
closed bordism of weight `w` whose components are presented by closures with `m` components and
signature `σ` it is `(-1) ^ w ∏ (-1) ^ (σ + m + 1)`.  These are the signs by which the invariant of
Reshetikhin and Turaev and its anomaly change with the sign of the square root `D`, so the product
with this theory carries a theory for `D` to one for `-D` on the same spaces.

## Main results

* `WRT.exists_signTheory`: the invertible theory.
* `ReshetikhinTuraev.exists_extendedTQFT_neg`: the theory for `-D`.
-/

open scoped Manifold ContDiff TensorProduct
open CategoryTheory BordismB Set Function TopologicalSpace

noncomputable section

universe v u

namespace WRT

/-- A value of a pair at level three without link is a sign. -/
private theorem isSign_of_isPairValue {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I 1 M] {o : Manifold.Orientation I M}
    {Λ : Skein.FramedLink I M} (hΛ : (Λ : Set M) = ∅) {z : ℂ}
    (h : IsPairValue 3 signRoot M o Λ z) : z = 1 ∨ z = -1 := by
  obtain ⟨D, oD, f, c, ⟨k, l, L, T, e, g, -, -, hc, -, himg⟩, rfl⟩ := h
  obtain rfl : l = 0 := by
    by_contra h
    rw [hΛ, eq_comm, image_eq_empty, eq_empty_iff_forall_notMem] at himg
    exact himg _ ⟨⟨0, Nat.pos_of_ne_zero h⟩, 0, 0, by norm_num, rfl⟩
  obtain rfl : c = fun _ => true := funext fun a => (hc a).2 ⟨e a, Fin.ext rfl⟩
  rw [pairDiagramValue_three]
  exact (Int.even_or_odd _).imp (fun h => h.neg_one_zpow) fun h => h.neg_one_zpow

/-- A value of a closed extended bordism at level three without link is a sign. -/
private theorem isSign_of_isExtendedValue {E E' : ExtendedSurface} {X : ExtendedBordismB E E'}
    {z : ℂ} (h : IsExtendedValue 3 signRoot X ∅ z) : z = 1 ∨ z = -1 := by
  obtain ⟨-, -, n, U, v, -, -, -, hv, rfl⟩ := h
  rw [kappa_three]
  refine mul_self_eq_one_iff.1 ?_
  rw [mul_mul_mul_comm, ← Finset.prod_mul_distrib, ← mul_zpow, neg_mul_neg, one_mul, one_zpow,
    one_mul]
  refine Finset.prod_eq_one fun i _ => mul_self_eq_one_iff.2 ?_
  obtain ⟨oU, Λ, -, hΛ, hpair⟩ := hv i
  exact isSign_of_isPairValue (by rw [hΛ, Skein.FramedLink.coe_empty, preimage_empty]) hpair

/-- **The invertible theory at level three**: its spaces are lines and the number of a closed
extended bordism is its value at `exp (-π i / 3)`. -/
theorem exists_signTheory :
    ∃ W : ExtendedTQFTB (StateSpace 3 signRoot),
      (∀ S, Module.finrank ℂ (StateSpace 3 signRoot S) = 1) ∧
      ∀ (X : ExtendedBordismB ExtendedSurface.empty ExtendedSurface.empty) (z : ℂ),
        IsExtendedValue 3 signRoot X ∅ z → W.unit (W.map X (W.unit.symm 1)) = z := by
  obtain ⟨huniq, -, ⟨Z, hact, -, hunit⟩, -⟩ :=
    exists_tqft_proved 3 le_rfl signRoot orderOf_signRoot
  let C := ExtendedBordismB.cylinder ExtendedSurface.empty.surface
    ExtendedSurface.empty.isLagrangian ExtendedSurface.empty.isLagrangian
  have : IsEmpty (ExtendedSurface.empty.surface.carrier) := inferInstanceAs (IsEmpty Empty)
  have : IsEmpty C.toBordismB.carrier :=
    ⟨fun x => isEmptyElim (cylinderDiffeomorph ExtendedSurface.empty.surface x).2⟩
  have hone : Z.unit (StateSpace.mk 3 signRoot C ∅) = 1 :=
    hunit _ C ∅ 1 ⟨inferInstance, inferInstance, 0, fun i => i.elim0, fun i => i.elim0,
      fun i => i.elim0, fun i => i.elim0, eq_univ_of_forall fun x => isEmptyElim x,
      fun i => i.elim0, by simp [C, ExtendedBordismB.cylinder]⟩
  have hC : StateSpace.mk 3 signRoot C ∅ = Z.unit.symm 1 := Z.unit.eq_symm_apply.2 hone
  have hval : ∀ (X : ExtendedBordismB ExtendedSurface.empty ExtendedSurface.empty) (z : ℂ),
      IsExtendedValue 3 signRoot X ∅ z → Z.unit (Z.map X (Z.unit.symm 1)) = z := by
    intro X z hz
    obtain ⟨j₁, j₂, hG⟩ := exists_isGluing_cylinder_left X.toBordismB C.toBordismB
      (cylinderDiffeomorph ExtendedSurface.empty.surface) (cylinderDiffeomorph_inCollar _)
      (cylinderDiffeomorph_outCollar _)
    obtain ⟨β, hβ, -⟩ := ExtendedSurface.empty.isLagrangian
    have : Subsingleton
        (AlgebraicTopology.singularCohomologyB ℝ ExtendedSurface.empty.surface.carrier ℝ 1) := by
      have := AlgebraicTopology.isEmpty_singularSimplex
        (X := ExtendedSurface.empty.surface.carrier) 1
      unfold AlgebraicTopology.singularCohomologyB
      infer_instance
    have hE : C.IsGluing X X j₁ j₂ :=
      ⟨hG, β, hβ, by
        rw [LinearMap.BilinForm.maslovIndex_of_subsingleton]
        simp [C, ExtendedBordismB.cylinder]⟩
    rw [← Z.linkMap_empty X, ← hC, hact _ _ X ∅ _ C ∅ X ∅ j₁ j₂ hE (by simp)]
    exact hunit _ X ∅ z hz
  refine ⟨Z.toExtendedTQFTB, fun S => ?_, hval⟩
  obtain ⟨X, -, hX⟩ := Z.toExtendedTQFTB.exists_closed_prod_circle_eq_finrank S
  obtain ⟨z, hz, -⟩ := huniq ExtendedSurface.empty ExtendedSurface.empty X ∅
  rw [hval X z hz] at hX
  rcases isSign_of_isExtendedValue hz with h | h
  · exact_mod_cast hX.symm.trans h
  · exfalso
    have h' := congrArg Complex.re (hX.symm.trans h)
    simp at h'
    linarith [Nat.cast_nonneg (α := ℝ) (Module.finrank ℂ (StateSpace 3 signRoot S))]

end WRT

namespace ReshetikhinTuraev

/-- The value of a surgery presentation for `-D` is the sign of the presentation times that for
`D`. -/
private theorem braidClosureValue_neg {Q : Type u} [Category.{v} Q] [MonoidalCategory Q]
    [BraidedCategory Q] [RightRigidCategory Q] [Preadditive Q] [Linear ℂ Q] (θ : 𝟭 Q ≅ 𝟭 Q)
    [Fintype (TensorCat.SimpleClass Q)]
    [Limits.HasBiproduct fun a : TensorCat.SimpleClass Q => a.out] (D : ℂ) {n : ℕ}
    (w : List (Fin (n - 1) × Bool)) :
    braidClosureValue ℂ θ (-D) w =
      (-1) ^ (braidClosureValue.signature w + (Fintype.card (Component w) : ℤ) + 1) *
        braidClosureValue ℂ θ D w := by
  have hD : (-D) ^ (-braidClosureValue.signature w - (Fintype.card (Component w) : ℤ) - 1) =
      (-1 : ℂ) ^ (braidClosureValue.signature w + (Fintype.card (Component w) : ℤ) + 1) *
        D ^ (-braidClosureValue.signature w - (Fintype.card (Component w) : ℤ) - 1) := by
    rw [neg_eq_neg_one_mul D, mul_zpow]
    congr 1
    conv_lhs => rw [show ∀ a b : ℤ, -a - b - 1 = -(a + b + 1) from fun a b => by ring, zpow_neg,
      ← inv_zpow, inv_neg, inv_one]
  unfold braidClosureValue braidClosureValue.ofFamily
  rw [hD]
  ring

/-- **The theory of the other square root.**  A theory whose numbers are the anomaly
`(D / Δ) ^ w` times the invariants for `D` gives one on the same spaces whose numbers are those
for `-D`. -/
theorem exists_extendedTQFT_neg {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q]
    [MonoidalCategory Q] [BraidedCategory Q] [RightRigidCategory Q]
    {θ : 𝟭 Q ≅ 𝟭 Q} {D : ℂ}
    {V : ExtendedSurface → Type*} [∀ S, AddCommGroup (V S)] [∀ S, Module ℂ (V S)]
    (Z : ExtendedTQFTB V)
    (hnum : ∀ X : ExtendedBordismB ExtendedSurface.empty ExtendedSurface.empty, ∃ z : ℂ,
      IsInvariant ℂ θ D X.toBordismB.carrier X.toBordismB.orientation z ∧
        Z.unit (Z.map X (Z.unit.symm 1)) = (D / TensorCat.gaussSum ℂ θ (-1)) ^ X.weight * z) :
    ∃ Z' : ExtendedTQFTB V,
      ∀ X : ExtendedBordismB ExtendedSurface.empty ExtendedSurface.empty, ∃ z : ℂ,
        IsInvariant ℂ θ (-D) X.toBordismB.carrier X.toBordismB.orientation z ∧
          Z'.unit (Z'.map X (Z'.unit.symm 1)) =
            (-D / TensorCat.gaussSum ℂ θ (-1)) ^ X.weight * z := by
  classical
  obtain ⟨W, hdim, hW⟩ := WRT.exists_signTheory
  obtain ⟨Z', hZ'⟩ := Z.exists_product_line W hdim
  refine ⟨Z', fun X => ?_⟩
  obtain ⟨z, ⟨hmod, hD2, hfr, hcpt, τ, hτ, rfl⟩, hz⟩ := hnum X
  choose U hU n w hw iF iB hval using hτ
  have hopen : ∀ c, IsOpen (ConnectedComponents.mk ⁻¹' {c} : Set X.toBordismB.carrier) :=
    fun c => hU c ▸ (U c).isOpen
  have : DiscreteTopology (ConnectedComponents X.toBordismB.carrier) :=
    discreteTopology_iff_isOpen_singleton.2 fun c =>
      ConnectedComponents.isQuotientMap_coe.isOpen_preimage.1 (hopen c)
  have : Finite (ConnectedComponents X.toBordismB.carrier) := finite_of_compact_of_discrete
  have : Fintype (ConnectedComponents X.toBordismB.carrier) := Fintype.ofFinite _
  let s : ConnectedComponents X.toBordismB.carrier → ℂ := fun c =>
    (-1) ^ (braidClosureValue.signature (w c) + (Fintype.card (Component (w c)) : ℤ) + 1)
  refine ⟨∏ᶠ c, s c * τ c, ⟨hmod, by rw [neg_sq, hD2], hfr, hcpt, fun c => s c * τ c,
    fun c => ⟨U c, hU c, n c, w c, hw c, iF c, iB c, ?_⟩, rfl⟩, ?_⟩
  · show s c * τ c = _
    rw [hval c]
    let _ := iF c
    have := iB c
    exact (braidClosureValue_neg θ D (w c)).symm
  -- the sign is the value of the level three theory
  let e := (Fintype.equivFin (ConnectedComponents X.toBordismB.carrier)).symm
  have hext : WRT.IsExtendedValue 3 WRT.signRoot X ∅
      (WRT.kappa 3 WRT.signRoot ^ X.weight * ∏ i, s (e i)) := by
    refine ⟨inferInstanceAs (IsEmpty Empty), inferInstanceAs (IsEmpty Empty), _,
      fun i => U (e i), fun i => s (e i), fun i => ?_, fun i j hij => ?_, ?_, fun i => ?_, rfl⟩
    · obtain ⟨x, hx⟩ := ConnectedComponents.surjective_coe (e i)
      rw [hU (e i), ← hx, connectedComponents_preimage_singleton]
      exact isConnected_connectedComponent
    · rw [← Opens.coe_disjoint, hU, hU]
      exact (disjoint_singleton.2 (e.injective.ne hij)).preimage _
    · exact eq_univ_of_forall fun x => mem_iUnion.2 ⟨e.symm (ConnectedComponents.mk x), by
        simp [hU]⟩
    · exact ⟨_, ∅, X.toBordismB.orientation.restrictOpens_preserves (U (e i)),
        by rw [Skein.FramedLink.coe_empty, Skein.FramedLink.coe_empty, preimage_empty],
        WRT.isPairValue_three_of_isClosureSurgery (hw (e i)) Skein.FramedLink.coe_empty⟩
  rw [hZ' X, hW X _ hext, hz, WRT.kappa_three, Equiv.prod_comp e s,
    finprod_eq_prod_of_fintype, finprod_eq_prod_of_fintype, Finset.prod_mul_distrib,
    neg_div, neg_eq_neg_one_mul (D / TensorCat.gaussSum ℂ θ (-1)), mul_zpow]
  ring

end ReshetikhinTuraev

end
