import Canon.AlgebraicTopology.AdamsSpectralSequence.PowerOperationClass
import Canon.AlgebraicTopology.AdamsSpectralSequence.HInfinity.Sanity
import Canon.AlgebraicTopology.AdamsSpectralSequence.Sphere.Sanity
import Canon.AlgebraicTopology.Spectrum.SmashProduct.Sanity
import Canon.Lemmas.SphereCells.Spheres

universe u v

open CategoryTheory Limits Opposite MonoidalCategory Pretriangulated

namespace EuclideanSpace

/-- The basepoint `(x₀, x₀)` lies in every stage of the product filtration. -/
theorem base_mem_diskSquareFiltrationProd {n : ℕ}
    (x₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) (i : Fin 3) :
    (sphereToBall x₀, sphereToBall x₀) ∈ diskSquareFiltrationProd n i := by
  have h := x₀.2
  fin_cases i <;> simp_all [diskSquareFiltrationProd, sphereToBall]

/-- `a ∧ b ∈ Γᵢ` iff `(a, b)` lies in the product stage or in the wedge
`Dⁿ × {x₀} ∪ {x₀} × Dⁿ` (collapsed to the basepoint, which lies in every stage). -/
theorem mk_mem_diskSquareFiltration {n : ℕ}
    (x₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) (i : Fin 3)
    (a b : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) :
    SmashProduct.mk _ _ a b ∈ diskSquareFiltration n x₀ i ↔
      (a, b) ∈ diskSquareFiltrationProd n i ∨ a = sphereToBall x₀ ∨ b = sphereToBall x₀ := by
  let F : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 ×
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 → Prop := fun p =>
    p ∈ diskSquareFiltrationProd n i ∨ p.1 = sphereToBall x₀ ∨ p.2 = sphereToBall x₀
  have hF : ∀ p q, (p.1 = sphereToBall x₀ ∨ p.2 = sphereToBall x₀) ∧
      (q.1 = sphereToBall x₀ ∨ q.2 = sphereToBall x₀) → F p = F q := fun p q h =>
    propext ⟨fun _ => Or.inr h.2, fun _ => Or.inr h.1⟩
  constructor
  · rintro ⟨q, hq, he⟩
    have : F q = F (a, b) := congrArg (Quot.lift F hF) he
    exact cast this (Or.inl hq)
  · rintro (h | h)
    · exact ⟨(a, b), h, rfl⟩
    · refine ⟨(sphereToBall x₀, sphereToBall x₀), base_mem_diskSquareFiltrationProd x₀ i, ?_⟩
      exact Quot.sound ⟨Or.inl rfl, h⟩

/-- Each `Γᵢ` is invariant under the `Σ₂`-action swapping the factors of `Dⁿ ∧ Dⁿ`. -/
theorem diskSquareFiltration_swap (n : ℕ) (x₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)
    (i : Fin 3) :
    SmashProduct.swap _ _ ⁻¹' diskSquareFiltration n x₀ i = diskSquareFiltration n x₀ i := by
  ext z
  induction z using Quot.ind with
  | mk p =>
    obtain ⟨a, b⟩ := p
    change SmashProduct.mk (sphereToBall x₀) (sphereToBall x₀) b a ∈ diskSquareFiltration n x₀ i ↔
      SmashProduct.mk (sphereToBall x₀) (sphereToBall x₀) a b ∈ diskSquareFiltration n x₀ i
    rw [mk_mem_diskSquareFiltration, mk_mem_diskSquareFiltration]
    fin_cases i <;> simp only [diskSquareFiltrationProd] <;> simp <;> tauto

/-- The filtration is decreasing: `Γ₂ ⊆ Γ₁ ⊆ Γ₀`. -/
theorem diskSquareFiltration_antitone (n : ℕ)
    (x₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    diskSquareFiltration n x₀ 2 ⊆ diskSquareFiltration n x₀ 1 ∧
      diskSquareFiltration n x₀ 1 ⊆ diskSquareFiltration n x₀ 0 := by
  refine ⟨Set.image_mono fun p hp => ?_, Set.image_mono fun p _ => ?_⟩ <;>
    simp_all [diskSquareFiltrationProd]

/-- The `n = 0` convention: `S⁻¹ = ∅` has no point, so there is no basepoint `x₀` and no
filtration of `D⁰ ∧ D⁰`. -/
theorem diskSquareFiltration_zero : IsEmpty (Metric.sphere (0 : EuclideanSpace ℝ (Fin 0)) 1) :=
  ⟨fun x => by
    have h : ‖x.1‖ = 1 := mem_sphere_zero_iff_norm.1 x.2
    rw [Subsingleton.elim x.1 0, norm_zero] at h
    exact zero_ne_one h⟩

/-- The basepoint `x₀ ∧ x₀` (the class of the wedge) lies in the bottom stage `Γ₂`. -/
theorem base_mem_diskSquareFiltration (n : ℕ)
    (x₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    SmashProduct.base _ _ ∈ diskSquareFiltration n x₀ 2 :=
  ⟨_, base_mem_diskSquareFiltrationProd x₀ 2, rfl⟩

/-- For `n ≥ 1` the filtration is strict: `(-x₀) ∧ 0 ∈ Γ₁ \ Γ₂`, and the centre `0 ∧ 0` is not in
`Γ₁`. -/
theorem diskSquareFiltration_strict (n : ℕ)
    (x₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    ∃ p ∈ diskSquareFiltration (n + 1) x₀ 1, p ∉ diskSquareFiltration (n + 1) x₀ 2 ∧
      ∃ q, q ∉ diskSquareFiltration (n + 1) x₀ 1 := by
  have h₁ : ‖x₀.1‖ = 1 := mem_sphere_zero_iff_norm.1 x₀.2
  have hne : x₀.1 ≠ 0 := by rintro h; simp [h] at h₁
  let e : Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 := ⟨-x₀.1, by simp [h₁]⟩
  let o : Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 := ⟨0, by simp⟩
  have heo : e ≠ sphereToBall x₀ := fun h => by
    have : -x₀.1 = x₀.1 := congrArg Subtype.val h
    have h2 : (2 : ℝ) • x₀.1 = 0 := by rw [two_smul]; nth_rw 1 [← this]; exact neg_add_cancel _
    exact hne ((smul_eq_zero.1 h2).resolve_left two_ne_zero)
  have hoo : o ≠ sphereToBall x₀ := fun h => hne (congrArg Subtype.val h).symm
  refine ⟨SmashProduct.mk _ _ e o, ?_, ?_, SmashProduct.mk _ _ o o, ?_⟩ <;>
    simp only [mk_mem_diskSquareFiltration, heo, hoo] <;>
    simp [diskSquareFiltrationProd, e, o, h₁]

end EuclideanSpace

namespace ComplementaryLemmas

open CoordinateFree

/-- The tower `P` ends in a point: beyond filtration `2s` its stages are one-point spaces. -/
theorem subsingleton_stuntedTower_stage {n s k : ℕ} (hn : 1 ≤ n) (hk : 2 * s < k) :
    Subsingleton (StuntedProjectiveSpace n (stuntedTowerDim n s k)) := by
  obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  exact StuntedProjectiveSpace.subsingleton_of_lt
    (Nat.cast_lt.2 (by omega : n + 2 * s - (k + 1) < n))

/-- In filtration `2s` the tower `P` has the stage `P_n^n`, which is not a point. -/
theorem nontrivial_stuntedTower_stage (n s : ℕ) :
    Nontrivial (StuntedProjectiveSpace n (stuntedTowerDim n s (2 * s))) := by
  have hm : (n : ℕ∞) ≤ stuntedTowerDim n s (2 * s) := by
    rcases s with - | s
    · exact le_top
    · exact Nat.cast_le.2 (by simp only [Nat.mul_eq]; omega)
  refine ⟨⟨Quot.mk _ (.inl (RealProjectiveSpace.mk _ ⟨Finsupp.single n 1, by simp, fun i hi => ?_⟩)),
    StuntedProjectiveSpace.basepoint _ _, ?_⟩⟩
  · exact Finsupp.single_eq_of_ne (fun h => by subst h; exact absurd hm (not_le.2 hi))
  · exact StuntedProjectiveSpace.mk_ne_basepoint _ le_rfl (by simp)

/-- The map of suspension spectra induced by `g` is `Σ^∞g` on points. -/
theorem suspensionSpectrumMap_unit {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    {A : IndexingSet U} {X X' : Type*} [TopologicalSpace X] [TopologicalSpace X'] {x₀ : X}
    {x₀' : X'} (E' : SuspensionSpectrum.{u, _, v} A x₀') (E : SuspensionSpectrum.{u, _, v} A x₀)
    (g : C(X', X)) (hg : g x₀' = x₀) (V : A) (v : OnePoint ↥V.1) (x : X') :
    (suspensionSpectrumMap E' E g hg).hom.map V (E'.unit.map V (v, x)) = E.unit.map V (v, g x) :=
  DFunLike.congr_fun ((E'.universal E.spectrum _).choose_spec.1 V) (v, x)

/-- A real example: over every universe the tower `P` of stunted projective spectra exists. -/
theorem nonempty_stuntedTower_suspension {U : Type u} [NormedAddCommGroup U]
    [InnerProductSpace ℝ U] (n s : ℕ) :
    Nonempty (∀ k, SuspensionSpectrum.{u, 0, u} (IndexingSet.univ : IndexingSet U)
      (StuntedProjectiveSpace.basepoint n (stuntedTowerDim n s k))) :=
  ⟨fun k => by
    have h := exists_isFreeAt (zeroLevel U)
      (StuntedProjectiveSpace.basepoint n (stuntedTowerDim n s k))
    exact h.choose_spec.choose_spec.shiftDesuspension.toSuspensionSpectrum⟩

/-- Beyond filtration `2s` the tower `P` of spectra is zero, if `L` takes initial spectra to zero
objects (as the localisation at the weak equivalences does). -/
theorem isZero_stuntedTower {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    {SH : Type*} [Category SH] [HasShift SH ℤ]
    {L : Spectrum.{u, v} (IndexingSet.univ : IndexingSet U) ⥤ SH}
    (hL : ∀ E, Nonempty (IsInitial E) → IsZero (L.obj E)) {n s k : ℕ} (hn : 1 ≤ n) (hk : 2 * s < k)
    (E : ∀ k, SuspensionSpectrum.{u, 0, v} (IndexingSet.univ : IndexingSet U)
      (StuntedProjectiveSpace.basepoint n (stuntedTowerDim n s k))) :
    IsZero ((stuntedTower L n s E).obj (op k)) := by
  have := subsingleton_stuntedTower_stage hn hk
  have h0 : IsZero (L.obj (E k).spectrum) := by
    refine hL _ ⟨IsInitial.ofUniqueHom (fun Y => ((E k).universal Y
      { map := fun V => .const _ (Y.obj.base V)
        map_infty := fun _ _ => rfl
        map_base := fun _ _ => rfl
        map_structureMap := fun V W h v a x => (Y.obj.structureMap_base V W h _).symm }).choose)
      fun Y f => ?_⟩
    have := CoordinateFree.Sanity.SuspensionSpectrum.subsingleton_hom_of_subsingleton (E k) Y
    exact Subsingleton.elim _ _
  let e := shiftEquiv SH (n : ℤ)
  exact ⟨fun Y => (h0.unique_to (e.inverse.obj Y)).map fun i =>
      @Equiv.unique _ _ i (e.toAdjunction.homEquiv (L.obj (E k).spectrum) Y),
    fun Y => (h0.unique_from (e.inverse.obj Y)).map fun i =>
      @Equiv.unique _ _ i (e.symm.toAdjunction.homEquiv Y (L.obj (E k).spectrum)).symm⟩

/-- Maps in `ℕᵒᵖ` are equal. -/
private theorem natOp_hom_ext {a b : ℕᵒᵖ} (f g : a ⟶ b) : f = g :=
  Quiver.Hom.unop_inj (Subsingleton.elim _ _)

/-- The bottom of the delayed Adams tower of `Z_•` is `Z₀`: the map `Z₀ → Y₀` is an isomorphism. -/
theorem isIso_delayedBottom {C : Type*} [Category C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [MonoidalCategory C]
    {V : Type*} [Category V] [MonoidalCategory V] [HasColimitsOfSize.{0, 0} V]
    [HomotopicalAlgebra.CategoryWithCofibrations V]
    [HomotopicalAlgebra.CategoryWithWeakEquivalences V] {γ : V ⥤ C} {p : ℕ} [Fact p.Prime] {H : C}
    {S Z : ℕᵒᵖ ⥤ V} (D : DelayedAdamsTower γ p H S Z) : IsIso (delayedBottom D) := by
  have ht : IsTerminal (CostructuredArrow.mk (S := towerAdd) (Y := (op 0, op 0)) (𝟙 (op 0))) :=
    IsTerminal.ofUniqueHom
      (fun g => CostructuredArrow.homMk ((homOfLE (Nat.zero_le _)).op, (homOfLE (Nat.zero_le _)).op)
        (natOp_hom_ext _ _))
      (fun g m => CostructuredArrow.hom_ext _ _ (Prod.ext (natOp_hom_ext _ _) (natOp_hom_ext _ _)))
  have h : IsIso ((towerAdd.pointwiseLeftKanExtensionUnit (S.prod Z ⋙ tensor V)).app
      (op 0, op 0)) := by
    have := isIso_ι_of_isTerminal ht
      (CostructuredArrow.proj towerAdd (op 0) ⋙ (S.prod Z ⋙ tensor V))
    exact this
  have h' : IsIso (γ.map ((towerAdd.pointwiseLeftKanExtensionUnit (S.prod Z ⋙ tensor V)).app
    (op 0, op 0))) := inferInstance
  exact IsIso.comp_isIso' inferInstance (IsIso.comp_isIso' inferInstance
    (IsIso.comp_isIso' inferInstance (IsIso.comp_isIso' h' (D.iso 0).isIso_inv)))

end ComplementaryLemmas

namespace CoordinateFree

open ComplementaryLemmas

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [IsUniverse U]

set_option hygiene false in
local notation "𝕌" => (IndexingSet.univ : IndexingSet U)

variable {SH : Type*} [Category SH] [HasZeroObject SH] [HasShift SH ℤ] [Preadditive SH]
  [∀ n : ℤ, (shiftFunctor SH n).Additive] [Pretriangulated SH] [MonoidalCategory SH]
  {L : Spectrum.{u, v} 𝕌 ⥤ SH} {V : Type*} [Category V] [MonoidalCategory V]
  [HasColimitsOfSize.{0, 0} V] [HomotopicalAlgebra.CategoryWithCofibrations V]
  [HomotopicalAlgebra.CategoryWithWeakEquivalences V] {γ : V ⥤ SH} {H : SH}

set_option hygiene false in
local notation "𝓗" T:max => TriangleTower.exactCouple T (preadditiveCoyoneda.obj (op (𝟙_ SH)))

end CoordinateFree
