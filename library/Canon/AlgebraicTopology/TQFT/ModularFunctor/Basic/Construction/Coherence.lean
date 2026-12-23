import Canon.AlgebraicTopology.TQFT.ModularFunctor.Basic.Construction
import Canon.Lemmas.FundamentalGroup.Sphere

/-!
# Symmetry, compatibility and the sphere for the gauge theory of `ℤ/n`

The isomorphisms of the gauge theory of `ℤ/n` for disjoint unions are inverse to products of
functions of connections and those for gluings to restrictions along the quotient maps.  Hence the
first commute with the flip of the factors and the two commute with each other.  On a sphere
without circles every connection is a coboundary, so the space is a line.

## Main statements

* `DijkgraafWitten.dwDuIso_symm`: the flip of the two summands.
* `DijkgraafWitten.dwGlIso_dwDuIso`: gluing in two summands.
* `DijkgraafWitten.dwSphere`: the sphere has a line.
-/

noncomputable section
open CategoryTheory Geometry Geometry.SimplicialComplex Set Topology TensorProduct
open ExtendedSurface ModularFunctor.LabelSet

namespace DijkgraafWitten

open PreFunctor Axioms

namespace Coherence

section Algebra

variable {ι ι₁ ι₂ : Type} [DecidableEq ι₁] [DecidableEq ι₂] {M : ι → Type} {M₁ : ι₁ → Type}
  {M₂ : ι₂ → Type} [∀ i, AddCommGroup (M i)] [∀ i, Module ℂ (M i)] [∀ i, AddCommGroup (M₁ i)]
  [∀ i, Module ℂ (M₁ i)] [∀ i, AddCommGroup (M₂ i)] [∀ i, Module ℂ (M₂ i)] {V V₁ V₂ : Type}
  [AddCommGroup V] [Module ℂ V] [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂] [Module ℂ V₂]

/-- A component of a splitting of a tensor product into sums is known from its values on the
tensors of two single summands. -/
lemma component_eq_map (gl : V ≃ₗ[ℂ] DirectSum ι M) (gl₁ : V₁ ≃ₗ[ℂ] DirectSum ι₁ M₁)
    (gl₂ : V₂ ≃ₗ[ℂ] DirectSum ι₂ M₂) (du : V ≃ₗ[ℂ] V₁ ⊗[ℂ] V₂) {i : ι} {i₁ : ι₁} {i₂ : ι₂}
    (duM : M i ≃ₗ[ℂ] M₁ i₁ ⊗[ℂ] M₂ i₂)
    (heq : ∀ a b, gl (du.symm (gl₁.symm (DirectSum.lof ℂ _ _ i₁ a) ⊗ₜ[ℂ]
      gl₂.symm (DirectSum.lof ℂ _ _ i₂ b))) i = duM.symm (a ⊗ₜ[ℂ] b))
    (hne : ∀ j₁ j₂ a b, ¬(j₁ = i₁ ∧ j₂ = i₂) → gl (du.symm (gl₁.symm (DirectSum.lof ℂ _ _ j₁ a)
      ⊗ₜ[ℂ] gl₂.symm (DirectSum.lof ℂ _ _ j₂ b))) i = 0)
    (x : V) :
    duM (gl x i) = TensorProduct.map ((DirectSum.component ℂ ι₁ M₁ i₁).comp gl₁.toLinearMap)
      ((DirectSum.component ℂ ι₂ M₂ i₂).comp gl₂.toLinearMap) (du x) := by
  obtain ⟨t, rfl⟩ := du.symm.surjective x
  rw [LinearEquiv.apply_symm_apply]
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add a b iha ihb => simp only [map_add, DirectSum.add_apply, iha, ihb]
  | tmul a b =>
    obtain ⟨β₁, rfl⟩ := gl₁.symm.surjective a
    obtain ⟨β₂, rfl⟩ := gl₂.symm.surjective b
    simp only [TensorProduct.map_tmul, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.apply_symm_apply]
    induction β₁ using DirectSum.induction_on with
    | zero => simp
    | add a b iha ihb =>
      simp only [map_add, TensorProduct.add_tmul, DirectSum.add_apply, iha, ihb]
    | of j₁ a =>
      induction β₂ using DirectSum.induction_on with
      | zero => simp
      | add a b iha ihb =>
        simp only [map_add, TensorProduct.tmul_add, DirectSum.add_apply, iha, ihb]
      | of j₂ b =>
        rw [← DirectSum.lof_eq_of ℂ, ← DirectSum.lof_eq_of ℂ]
        by_cases h : j₁ = i₁ ∧ j₂ = i₂
        · obtain ⟨rfl, rfl⟩ := h
          rw [heq, LinearEquiv.apply_symm_apply, DirectSum.component.lof_self,
            DirectSum.component.lof_self]
        · rw [hne j₁ j₂ a b h, map_zero, DirectSum.component.of, DirectSum.component.of]
          by_cases h₁ : j₁ = i₁
          · rw [dif_neg (fun h₂ => h ⟨h₁, h₂⟩), TensorProduct.tmul_zero]
          · rw [dif_neg h₁, TensorProduct.zero_tmul]

end Algebra

section Union

variable {n : ℕ}

/-- A circle of a union lies on one circle of the first summand at most. -/
lemma inl_unique {Y Y₁ Y₂ : ExtendedSurface} (eY : Y.carrier ≃ₜ Y₁.carrier ⊕ Y₂.carrier)
    {j : Y.boundaryIndex} {i i' : Y₁.boundaryIndex}
    (h : ∀ t, eY (Y.param j t) = .inl (Y₁.param i t))
    (h' : ∀ t, eY (Y.param j t) = .inl (Y₁.param i' t)) : i = i' :=
  by_contra fun hne => Set.disjoint_left.1 (Y₁.param_disjoint hne) (mem_range_self (vtx 0))
    ⟨vtx 0, (Sum.inl.inj ((h (vtx 0)).symm.trans (h' (vtx 0)))).symm⟩

/-- A circle of a union lies on one circle of the second summand at most. -/
lemma inr_unique {Y Y₁ Y₂ : ExtendedSurface} (eY : Y.carrier ≃ₜ Y₁.carrier ⊕ Y₂.carrier)
    {j : Y.boundaryIndex} {i i' : Y₂.boundaryIndex}
    (h : ∀ t, eY (Y.param j t) = .inr (Y₂.param i t))
    (h' : ∀ t, eY (Y.param j t) = .inr (Y₂.param i' t)) : i = i' :=
  by_contra fun hne => Set.disjoint_left.1 (Y₂.param_disjoint hne) (mem_range_self (vtx 0))
    ⟨vtx 0, (Sum.inr.inj ((h (vtx 0)).symm.trans (h' (vtx 0)))).symm⟩

open scoped Classical in
/-- Labels of the circles of a union that restrict to given labels of the summands. -/
def unionLabel {Y Y₁ Y₂ : ExtendedSurface} (eY : Y.carrier ≃ₜ Y₁.carrier ⊕ Y₂.carrier)
    (l₁ : Y₁.boundaryIndex → Lab n) (l₂ : Y₂.boundaryIndex → Lab n) (j : Y.boundaryIndex) :
    Lab n :=
  if h : ∃ i, ∀ t, eY (Y.param j t) = .inl (Y₁.param i t) then l₁ h.choose
  else if h' : ∃ i, ∀ t, eY (Y.param j t) = .inr (Y₂.param i t) then l₂ h'.choose else one

/-- A circle of the first summand keeps its label in the union. -/
lemma unionLabel_inl {Y Y₁ Y₂ : ExtendedSurface} (eY : Y.carrier ≃ₜ Y₁.carrier ⊕ Y₂.carrier)
    (l₁ : Y₁.boundaryIndex → Lab n) (l₂ : Y₂.boundaryIndex → Lab n) {j : Y.boundaryIndex}
    {i : Y₁.boundaryIndex} (h : ∀ t, eY (Y.param j t) = .inl (Y₁.param i t)) :
    unionLabel eY l₁ l₂ j = l₁ i := by
  have hex : ∃ i, ∀ t, eY (Y.param j t) = .inl (Y₁.param i t) := ⟨i, h⟩
  rw [unionLabel, dif_pos hex, inl_unique eY hex.choose_spec h]

/-- A circle of the second summand keeps its label in the union. -/
lemma unionLabel_inr {Y Y₁ Y₂ : ExtendedSurface} (eY : Y.carrier ≃ₜ Y₁.carrier ⊕ Y₂.carrier)
    (l₁ : Y₁.boundaryIndex → Lab n) (l₂ : Y₂.boundaryIndex → Lab n) {j : Y.boundaryIndex}
    {i : Y₂.boundaryIndex} (h : ∀ t, eY (Y.param j t) = .inr (Y₂.param i t)) :
    unionLabel eY l₁ l₂ j = l₂ i := by
  have hno : ¬ ∃ i, ∀ t, eY (Y.param j t) = .inl (Y₁.param i t) := fun ⟨i', h'⟩ =>
    Sum.inl_ne_inr ((h' (vtx 0)).symm.trans (h (vtx 0)))
  have hex : ∃ i, ∀ t, eY (Y.param j t) = .inr (Y₂.param i t) := ⟨i, h⟩
  rw [unionLabel, dif_neg hno, dif_pos hex, inr_unique eY hex.choose_spec h]

end Union

section Sphere

variable (n : ℕ) [NeZero n]

open EmptyDisk in
/-- A simply connected surface without circles carries a line. -/
lemma finrank_Vsp_of_simplyConnected (Y : LES n)
    [SimplyConnectedSpace Y.toExtendedSurface.carrier]
    [IsEmpty Y.toExtendedSurface.boundaryIndex] : Module.finrank ℂ (Vsp n Y) = 1 := by
  obtain ⟨x₀⟩ := (inferInstance : Nonempty Y.toExtendedSurface.carrier)
  have hwt : ∀ g, wt n Y g = 1 := fun g => finprod_of_isEmpty _
  have hone : (fun _ => (1 : ℂ)) ∈ Vsp n Y :=
    ⟨fun ρ g => by rw [hwt, one_mul], fun ρ i => isEmptyElim i⟩
  let f : Vsp n Y →ₗ[ℂ] ℂ :=
    { toFun := fun φ => φ.1 0
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have happ : ∀ (φ : Vsp n Y) ρ, φ.1 ρ = φ.1 0 := fun φ ρ => by
    have h := φ.2.equiv 0 (fun x => ev ρ (PathConnectedSpace.somePath x₀ x))
    rwa [zero_add, ← eq_cob x₀ ρ, hwt, one_mul] at h
  have hf : Function.Bijective f := by
    refine ⟨fun φ ψ h => Subtype.ext (funext fun ρ => ?_), fun c => ⟨c • ⟨_, hone⟩, ?_⟩⟩
    · rw [happ φ ρ, happ ψ ρ]
      exact h
    · show c * 1 = c
      rw [mul_one]
  rw [(LinearEquiv.ofBijective f hf).finrank_eq, Module.finrank_self]

end Sphere

end Coherence

variable (n : ℕ) [NeZero n]

/-- In the gauge theory of `ℤ/n` a sphere without circles carries a line. -/
theorem dwSphere (Y : LabeledExtendedSurface (Lab n))
    (hY : Nonempty (Y.toExtendedSurface.carrier ≃ₜ
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
    (hb : IsEmpty Y.toExtendedSurface.boundaryIndex) :
    Module.finrank ℂ ((dwPre n).space Y) = 1 := by
  obtain ⟨φ⟩ := hY
  have := EuclideanSpace.simplyConnectedSpace_sphere (n := 2) le_rfl
  have := φ.toHomotopyEquiv.simplyConnectedSpace
  exact Coherence.finrank_Vsp_of_simplyConnected n Y

/-- The isomorphisms of the gauge theory for disjoint unions commute with the flip. -/
theorem dwDuIso_symm {Y₁ Y₂ Z : LabeledExtendedSurface (Lab n)} (e : _ ≃ₜ _ ⊕ _)
    (he : Y₁.IsDisjointUnionVia Y₂ Z e)
    (he' : Y₂.IsDisjointUnionVia Y₁ Z (e.trans (Homeomorph.sumComm _ _)))
    (x : (dwPre n).space Z) :
    dwDuIso n (e.trans (Homeomorph.sumComm _ _)) he' x =
      TensorProduct.comm ℂ _ _ (dwDuIso n e he x) := by
  show Axioms.duIso (duMem n) (duBij n) (e.trans (Homeomorph.sumComm _ _)) he' x =
    TensorProduct.comm ℂ _ _ (Axioms.duIso (duMem n) (duBij n) e he x)
  have key : ∀ t, duBack (duMem n) (e.trans (Homeomorph.sumComm _ _)) he'
      (TensorProduct.comm ℂ _ _ t) = duBack (duMem n) e he t := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      apply Subtype.ext
      rw [TensorProduct.comm_tmul, duBack_tmul, duBack_tmul, mul_comm]
      rfl
    | add a b iha ihb => simp only [map_add, iha, ihb]
  refine ((duBij n _ _ _ _ he').1 ?_)
  exact (Axioms.duBack_duIso (duMem n) (duBij n) _ he' x).trans
    ((key _).trans (Axioms.duBack_duIso (duMem n) (duBij n) e he x)).symm

namespace Coherence

omit [NeZero n] in
open scoped Classical in
/-- Two labellings of the seams of the summands make one of the seams of the union, and the given
labelling of the union comes from the given pair alone. -/
lemma exists_unionLabelling {Y Y₁ Y₂ : ExtendedSurface} {τ : Equiv.Perm Y.boundaryIndex}
    {τ₁ : Equiv.Perm Y₁.boundaryIndex} {τ₂ : Equiv.Perm Y₂.boundaryIndex}
    {Z Z₁ Z₂ : LabeledExtendedSurface (Lab n)}
    (e : Z.toExtendedSurface.carrier ≃ₜ Y.GluedSpace τ)
    (e₁ : Z₁.toExtendedSurface.carrier ≃ₜ Y₁.GluedSpace τ₁)
    (e₂ : Z₂.toExtendedSurface.carrier ≃ₜ Y₂.GluedSpace τ₂)
    (eZ : _ ≃ₜ _ ⊕ _) (hZ : Z₁.IsDisjointUnionVia Z₂ Z eZ)
    (eY : Y.carrier ≃ₜ Y₁.carrier ⊕ Y₂.carrier) (m : Y.GluingLabelings τ Z e)
    (m₁ : Y₁.GluingLabelings τ₁ Z₁ e₁) (m₂ : Y₂.GluingLabelings τ₂ Z₂ e₂)
    (hY : LabeledExtendedSurface.IsDisjointUnionVia ⟨Y₁, m₁.1⟩ ⟨Y₂, m₂.1⟩ ⟨Y, m.1⟩ eY)
    (hτ₁ : ∀ j i, (∀ t, eY (Y.param j t) = .inl (Y₁.param i t)) →
      ∀ t, eY (Y.param (τ j) t) = .inl (Y₁.param (τ₁ i) t))
    (hτ₂ : ∀ j i, (∀ t, eY (Y.param j t) = .inr (Y₂.param i t)) →
      ∀ t, eY (Y.param (τ j) t) = .inr (Y₂.param (τ₂ i) t))
    (hq : ∀ y, eZ (e.symm (Y.gluingMap τ y)) = Sum.map
      (fun y₁ => e₁.symm (Y₁.gluingMap τ₁ y₁)) (fun y₂ => e₂.symm (Y₂.gluingMap τ₂ y₂)) (eY y))
    (n₁ : Y₁.GluingLabelings τ₁ Z₁ e₁) (n₂ : Y₂.GluingLabelings τ₂ Z₂ e₂) :
    ∃ m' : Y.GluingLabelings τ Z e,
      LabeledExtendedSurface.IsDisjointUnionVia ⟨Y₁, n₁.1⟩ ⟨Y₂, n₂.1⟩ ⟨Y, m'.1⟩ eY ∧
        (m' = m ↔ n₁ = m₁ ∧ n₂ = m₂) := by
  obtain ⟨hgeo, hl, hr⟩ := hY
  have hYd := hgeo.2.2.2.2.2.2
  have hmem : ∀ (n₁ : Y₁.GluingLabelings τ₁ Z₁ e₁) (n₂ : Y₂.GluingLabelings τ₂ Z₂ e₂),
      (∀ i, τ i ≠ i → Coherence.unionLabel eY n₁.1 n₂.1 (τ i) =
        dual (Coherence.unionLabel eY n₁.1 n₂.1 i)) ∧
      ∀ j i, τ i = i →
        (∀ t, e (Z.toExtendedSurface.param j t) = Y.gluingMap τ (Y.param i t)) →
          Coherence.unionLabel eY n₁.1 n₂.1 i = Z.label j := by
    intro n₁ n₂
    refine ⟨fun i hi => ?_, fun j i hi hj => ?_⟩
    · rcases hYd.1 i with ⟨k, hk⟩ | ⟨k, hk⟩
      · have hne : τ₁ k ≠ k := fun h => hi <| by
          by_contra hne
          have h' := hτ₁ i k hk
          rw [h] at h'
          exact Set.disjoint_left.1 (Y.param_disjoint hne) (mem_range_self (vtx 0))
            ⟨vtx 0, eY.injective ((hk (vtx 0)).trans (h' (vtx 0)).symm)⟩
        rw [Coherence.unionLabel_inl eY _ _ hk, Coherence.unionLabel_inl eY _ _ (hτ₁ i k hk),
          n₁.2.1 k hne]
      · have hne : τ₂ k ≠ k := fun h => hi <| by
          by_contra hne
          have h' := hτ₂ i k hk
          rw [h] at h'
          exact Set.disjoint_left.1 (Y.param_disjoint hne) (mem_range_self (vtx 0))
            ⟨vtx 0, eY.injective ((hk (vtx 0)).trans (h' (vtx 0)).symm)⟩
        rw [Coherence.unionLabel_inr eY _ _ hk, Coherence.unionLabel_inr eY _ _ (hτ₂ i k hk),
          n₂.2.1 k hne]
    · have hz : ∀ t, Z.toExtendedSurface.param j t = e.symm (Y.gluingMap τ (Y.param i t)) :=
        fun t => e.eq_symm_apply.2 (hj t)
      rcases hYd.1 i with ⟨k, hk⟩ | ⟨k, hk⟩
      · have hfix : τ₁ k = k := by
          have h' := hτ₁ i k hk
          rw [hi] at h'
          exact Coherence.inl_unique eY h' hk
        have hzk : ∀ t, eZ (Z.toExtendedSurface.param j t) =
            .inl (e₁.symm (Y₁.gluingMap τ₁ (Y₁.param k t))) := fun t => by
          rw [hz, hq, hk]; rfl
        rcases hZ.1.2.2.2.2.2.2.1 j with ⟨j₁, hj₁⟩ | ⟨j₂, hj₂⟩
        · rw [Coherence.unionLabel_inl eY _ _ hk, hZ.2.1 j j₁ hj₁]
          exact n₁.2.2 j₁ k hfix fun t =>
            e₁.eq_symm_apply.1 (Sum.inl.inj ((hj₁ t).symm.trans (hzk t)))
        · exact absurd ((hzk (vtx 0)).symm.trans (hj₂ (vtx 0))) Sum.inl_ne_inr
      · have hfix : τ₂ k = k := by
          have h' := hτ₂ i k hk
          rw [hi] at h'
          exact Coherence.inr_unique eY h' hk
        have hzk : ∀ t, eZ (Z.toExtendedSurface.param j t) =
            .inr (e₂.symm (Y₂.gluingMap τ₂ (Y₂.param k t))) := fun t => by
          rw [hz, hq, hk]; rfl
        rcases hZ.1.2.2.2.2.2.2.1 j with ⟨j₁, hj₁⟩ | ⟨j₂, hj₂⟩
        · exact absurd ((hj₁ (vtx 0)).symm.trans (hzk (vtx 0))) Sum.inl_ne_inr
        · rw [Coherence.unionLabel_inr eY _ _ hk, hZ.2.2 j j₂ hj₂]
          exact n₂.2.2 j₂ k hfix fun t =>
            e₂.eq_symm_apply.1 (Sum.inr.inj ((hj₂ t).symm.trans (hzk t)))
  let mu : Y₁.GluingLabelings τ₁ Z₁ e₁ → Y₂.GluingLabelings τ₂ Z₂ e₂ →
      Y.GluingLabelings τ Z e := fun n₁ n₂ => ⟨_, hmem n₁ n₂⟩
  have huni : ∀ n₁ n₂, LabeledExtendedSurface.IsDisjointUnionVia
      ⟨Y₁, n₁.1⟩ ⟨Y₂, n₂.1⟩ ⟨Y, (mu n₁ n₂).1⟩ eY := fun n₁ n₂ =>
    ⟨hgeo, fun j i h => Coherence.unionLabel_inl eY _ _ h,
      fun j i h => Coherence.unionLabel_inr eY _ _ h⟩
  have hm : ∀ n₁ n₂, mu n₁ n₂ = m ↔ n₁ = m₁ ∧ n₂ = m₂ := by
    intro n₁ n₂
    constructor
    · intro h
      have hval : ∀ j, Coherence.unionLabel eY n₁.1 n₂.1 j = m.1 j := fun j =>
        congrFun (congrArg Subtype.val h) j
      refine ⟨Subtype.ext (funext fun i => ?_), Subtype.ext (funext fun i => ?_)⟩
      · obtain ⟨j, hj⟩ := hYd.2.1 i
        rw [← Coherence.unionLabel_inl eY n₁.1 n₂.1 hj, hval]
        exact hl j i hj
      · obtain ⟨j, hj⟩ := hYd.2.2 i
        rw [← Coherence.unionLabel_inr eY n₁.1 n₂.1 hj, hval]
        exact hr j i hj
    · rintro ⟨rfl, rfl⟩
      refine Subtype.ext (funext fun j => ?_)
      rcases hYd.1 j with ⟨i, hi⟩ | ⟨i, hi⟩
      · exact (Coherence.unionLabel_inl eY _ _ hi).trans (hl j i hi).symm
      · exact (Coherence.unionLabel_inr eY _ _ hi).trans (hr j i hi).symm
  exact ⟨mu n₁ n₂, huni n₁ n₂, hm n₁ n₂⟩

open scoped Classical in
/-- A product of two functions restricted to the glued summands is the restriction of their
product on the union. -/
lemma duBack_glueBack_of {Y Y₁ Y₂ : ExtendedSurface} {τ : Equiv.Perm Y.boundaryIndex}
    {τ₁ : Equiv.Perm Y₁.boundaryIndex} {τ₂ : Equiv.Perm Y₂.boundaryIndex}
    {Z Z₁ Z₂ : LabeledExtendedSurface (Lab n)}
    (e : Z.toExtendedSurface.carrier ≃ₜ Y.GluedSpace τ)
    (he : Y.IsGluingVia τ Z.toExtendedSurface e)
    (e₁ : _ ≃ₜ Y₁.GluedSpace τ₁) (he₁ : Y₁.IsGluingVia τ₁ Z₁.toExtendedSurface e₁)
    (e₂ : _ ≃ₜ Y₂.GluedSpace τ₂) (he₂ : Y₂.IsGluingVia τ₂ Z₂.toExtendedSurface e₂)
    (eZ : _ ≃ₜ _ ⊕ _) (hZ : Z₁.IsDisjointUnionVia Z₂ Z eZ)
    (eY : Y.carrier ≃ₜ Y₁.carrier ⊕ Y₂.carrier)
    (hq : ∀ y, eZ (e.symm (Y.gluingMap τ y)) = Sum.map
      (fun y₁ => e₁.symm (Y₁.gluingMap τ₁ y₁)) (fun y₂ => e₂.symm (Y₂.gluingMap τ₂ y₂)) (eY y))
    (n' : Y.GluingLabelings τ Z e) (n₁ : Y₁.GluingLabelings τ₁ Z₁ e₁)
    (n₂ : Y₂.GluingLabelings τ₂ Z₂ e₂)
    (hY : LabeledExtendedSurface.IsDisjointUnionVia ⟨Y₁, n₁.1⟩ ⟨Y₂, n₂.1⟩ ⟨Y, n'.1⟩ eY)
    (φ₁ : Vsp n ⟨Y₁, n₁.1⟩) (φ₂ : Vsp n ⟨Y₂, n₂.1⟩) :
    duBack (duMem n) eZ hZ
        (glueBack (glueMem n) e₁ he₁
            (DirectSum.lof ℂ _ (fun m => Vsp n ⟨Y₁, m.1⟩) n₁ φ₁) ⊗ₜ[ℂ]
          glueBack (glueMem n) e₂ he₂
            (DirectSum.lof ℂ _ (fun m => Vsp n ⟨Y₂, m.1⟩) n₂ φ₂)) =
      glueBack (glueMem n) e he (DirectSum.lof ℂ _ (fun m => Vsp n ⟨Y, m.1⟩) n'
        (duBack (duMem n) (Y₁ := ⟨Y₁, n₁.1⟩) (Y₂ := ⟨Y₂, n₂.1⟩) (Z := ⟨Y, n'.1⟩) eY hY
          (φ₁ ⊗ₜ[ℂ] φ₂))) := by
  have hyl : ∀ y, e.symm (Y.gluingMap τ (eY.symm (.inl y))) =
      eZ.symm (.inl (e₁.symm (Y₁.gluingMap τ₁ y))) := fun y => by
    rw [Homeomorph.eq_symm_apply eZ, hq, eY.apply_symm_apply]; rfl
  have hyr : ∀ y, e.symm (Y.gluingMap τ (eY.symm (.inr y))) =
      eZ.symm (.inr (e₂.symm (Y₂.gluingMap τ₂ y))) := fun y => by
    rw [Homeomorph.eq_symm_apply eZ, hq, eY.apply_symm_apply]; rfl
  have cl : (inlC eZ).comp (qmap Y₁ τ₁ Z₁.toExtendedSurface e₁) =
      (qmap Y τ Z.toExtendedSurface e).comp (inlC eY) := by
    ext y; exact (hyl y).symm
  have cr : (inrC eZ).comp (qmap Y₂ τ₂ Z₂.toExtendedSurface e₂) =
      (qmap Y τ Z.toExtendedSurface e).comp (inrC eY) := by
    ext y; exact (hyr y).symm
  apply Subtype.ext
  simp only [glueBack, DirectSum.toModule_lof, duBack_tmul]
  show res (inlC eZ) (res (qmap Y₁ τ₁ Z₁.toExtendedSurface e₁) φ₁.1) *
      res (inrC eZ) (res (qmap Y₂ τ₂ Z₂.toExtendedSurface e₂) φ₂.1) =
    res (qmap Y τ Z.toExtendedSurface e) (res (inlC eY) φ₁.1 * res (inrC eY) φ₂.1)
  rw [res_mul, ← res_comp, ← res_comp, ← res_comp, ← res_comp, cl, cr]

/-- The gluing isomorphism undoes the sum of the restrictions. -/
lemma glIso_glueBack {Y : ExtendedSurface} {τ : Equiv.Perm Y.boundaryIndex} {Z : LES n}
    (e : Z.toExtendedSurface.carrier ≃ₜ Y.GluedSpace τ)
    (he : Y.IsGluingVia τ Z.toExtendedSurface e)
    (β : DirectSum (Y.GluingLabelings τ Z e) fun m => Vsp n ⟨Y, m.1⟩) :
    Axioms.glIso (glueMem n) (glueBij n) e he (glueBack (glueMem n) e he β) = β :=
  (LinearEquiv.ofBijective (glueBack (glueMem n) e he) (glueBij n _ _ _ e he)).symm_apply_apply β

-- the instances on the nested spaces of functions are slow to unify
set_option maxHeartbeats 1600000 in
open scoped Classical in
/-- The compatibility of the two isomorphisms, on the spaces of functions of connections. -/
lemma glIso_duIso {Y Y₁ Y₂ : ExtendedSurface} {τ : Equiv.Perm Y.boundaryIndex}
    {τ₁ : Equiv.Perm Y₁.boundaryIndex} {τ₂ : Equiv.Perm Y₂.boundaryIndex}
    {Z Z₁ Z₂ : LabeledExtendedSurface (Lab n)}
    (e : _ ≃ₜ Y.GluedSpace τ) (he : Y.IsGluingVia τ Z.toExtendedSurface e)
    (e₁ : _ ≃ₜ Y₁.GluedSpace τ₁) (he₁ : Y₁.IsGluingVia τ₁ Z₁.toExtendedSurface e₁)
    (e₂ : _ ≃ₜ Y₂.GluedSpace τ₂) (he₂ : Y₂.IsGluingVia τ₂ Z₂.toExtendedSurface e₂)
    (eZ : _ ≃ₜ _ ⊕ _) (hZ : Z₁.IsDisjointUnionVia Z₂ Z eZ)
    (eY : Y.carrier ≃ₜ Y₁.carrier ⊕ Y₂.carrier) (m : Y.GluingLabelings τ Z e)
    (m₁ : Y₁.GluingLabelings τ₁ Z₁ e₁) (m₂ : Y₂.GluingLabelings τ₂ Z₂ e₂)
    (hY : LabeledExtendedSurface.IsDisjointUnionVia ⟨Y₁, m₁.1⟩ ⟨Y₂, m₂.1⟩ ⟨Y, m.1⟩ eY)
    (hτ₁ : ∀ j i, (∀ t, eY (Y.param j t) = .inl (Y₁.param i t)) →
      ∀ t, eY (Y.param (τ j) t) = .inl (Y₁.param (τ₁ i) t))
    (hτ₂ : ∀ j i, (∀ t, eY (Y.param j t) = .inr (Y₂.param i t)) →
      ∀ t, eY (Y.param (τ j) t) = .inr (Y₂.param (τ₂ i) t))
    (hq : ∀ y, eZ (e.symm (Y.gluingMap τ y)) = Sum.map
      (fun y₁ => e₁.symm (Y₁.gluingMap τ₁ y₁)) (fun y₂ => e₂.symm (Y₂.gluingMap τ₂ y₂)) (eY y))
    (x : Vsp n Z) :
    Axioms.duIso (duMem n) (duBij n) (Y₁ := ⟨Y₁, m₁.1⟩) (Y₂ := ⟨Y₂, m₂.1⟩) (Z := ⟨Y, m.1⟩)
        eY hY (Axioms.glIso (glueMem n) (glueBij n) e he x m) =
      TensorProduct.map
        ((DirectSum.component ℂ _ (fun m => Vsp n ⟨Y₁, m.1⟩) m₁).comp
          (Axioms.glIso (glueMem n) (glueBij n) e₁ he₁).toLinearMap)
        ((DirectSum.component ℂ _ (fun m => Vsp n ⟨Y₂, m.1⟩) m₂).comp
          (Axioms.glIso (glueMem n) (glueBij n) e₂ he₂).toLinearMap)
        (Axioms.duIso (duMem n) (duBij n) eZ hZ x) :=
  component_eq_map (M := fun m : Y.GluingLabelings τ Z e => Vsp n ⟨Y, m.1⟩)
    (M₁ := fun m : Y₁.GluingLabelings τ₁ Z₁ e₁ => Vsp n ⟨Y₁, m.1⟩)
    (M₂ := fun m : Y₂.GluingLabelings τ₂ Z₂ e₂ => Vsp n ⟨Y₂, m.1⟩) (Axioms.glIso (glueMem n) (glueBij n) e he)
    (Axioms.glIso (glueMem n) (glueBij n) e₁ he₁) (Axioms.glIso (glueMem n) (glueBij n) e₂ he₂)
    (Axioms.duIso (duMem n) (duBij n) eZ hZ)
    (Axioms.duIso (duMem n) (duBij n) (Y₁ := ⟨Y₁, m₁.1⟩) (Y₂ := ⟨Y₂, m₂.1⟩) (Z := ⟨Y, m.1⟩) eY hY)
    (fun a b => ((congrArg (fun v => Axioms.glIso (glueMem n) (glueBij n) e he v m)
        (duBack_glueBack_of n e he e₁ he₁ e₂ he₂ eZ hZ eY hq m m₁ m₂ hY a b)).trans
      (congrArg (fun v => v m) (glIso_glueBack n e he _))).trans
      (DirectSum.component.lof_self ℂ m _))
    (fun j₁ j₂ a b hj =>
      have h := exists_unionLabelling n e e₁ e₂ eZ hZ eY m m₁ m₂ hY hτ₁ hτ₂ hq j₁ j₂
      ((congrArg (fun v => Axioms.glIso (glueMem n) (glueBij n) e he v m)
        (duBack_glueBack_of n e he e₁ he₁ e₂ he₂ eZ hZ eY hq h.choose j₁ j₂ h.choose_spec.1
          a b)).trans
      (congrArg (fun v => v m) (glIso_glueBack n e he _))).trans
      ((DirectSum.component.of ℂ m h.choose _).trans
        (dif_neg fun he' => hj (h.choose_spec.2.1 he'))))
    x

end Coherence

open scoped Classical in
/-- In the gauge theory of `ℤ/n` gluing in two summands is gluing in their disjoint union. -/
theorem dwGlIso_dwDuIso {Y Y₁ Y₂ : ExtendedSurface} {τ : Equiv.Perm Y.boundaryIndex}
    {τ₁ : Equiv.Perm Y₁.boundaryIndex} {τ₂ : Equiv.Perm Y₂.boundaryIndex}
    {Z Z₁ Z₂ : LabeledExtendedSurface (Lab n)}
    (e : _ ≃ₜ Y.GluedSpace τ) (he : Y.IsGluingVia τ Z.toExtendedSurface e)
    (e₁ : _ ≃ₜ Y₁.GluedSpace τ₁) (he₁ : Y₁.IsGluingVia τ₁ Z₁.toExtendedSurface e₁)
    (e₂ : _ ≃ₜ Y₂.GluedSpace τ₂) (he₂ : Y₂.IsGluingVia τ₂ Z₂.toExtendedSurface e₂)
    (eZ : _ ≃ₜ _ ⊕ _) (hZ : Z₁.IsDisjointUnionVia Z₂ Z eZ)
    (eY : Y.carrier ≃ₜ Y₁.carrier ⊕ Y₂.carrier) (m : Y.GluingLabelings τ Z e)
    (m₁ : Y₁.GluingLabelings τ₁ Z₁ e₁) (m₂ : Y₂.GluingLabelings τ₂ Z₂ e₂)
    (hY : LabeledExtendedSurface.IsDisjointUnionVia ⟨Y₁, m₁.1⟩ ⟨Y₂, m₂.1⟩ ⟨Y, m.1⟩ eY)
    (hτ₁ : ∀ j i, (∀ t, eY (Y.param j t) = .inl (Y₁.param i t)) →
      ∀ t, eY (Y.param (τ j) t) = .inl (Y₁.param (τ₁ i) t))
    (hτ₂ : ∀ j i, (∀ t, eY (Y.param j t) = .inr (Y₂.param i t)) →
      ∀ t, eY (Y.param (τ j) t) = .inr (Y₂.param (τ₂ i) t))
    (hq : ∀ y, eZ (e.symm (Y.gluingMap τ y)) = Sum.map
      (fun y₁ => e₁.symm (Y₁.gluingMap τ₁ y₁)) (fun y₂ => e₂.symm (Y₂.gluingMap τ₂ y₂)) (eY y))
    (x : (dwPre n).space Z) :
    dwDuIso n (Y₁ := ⟨Y₁, m₁.1⟩) (Y₂ := ⟨Y₂, m₂.1⟩) (Z := ⟨Y, m.1⟩) eY hY
        (dwGlIso n e he x m) =
      TensorProduct.map
        ((DirectSum.component ℂ _ (fun m => (dwPre n).space ⟨Y₁, m.1⟩) m₁).comp
          (dwGlIso n e₁ he₁).toLinearMap)
        ((DirectSum.component ℂ _ (fun m => (dwPre n).space ⟨Y₂, m.1⟩) m₂).comp
          (dwGlIso n e₂ he₂).toLinearMap)
        (dwDuIso n eZ hZ x) := by
  exact Coherence.glIso_duIso n e he e₁ he₁ e₂ he₂ eZ hZ eY m m₁ m₂ hY hτ₁ hτ₂ hq x

end DijkgraafWitten
