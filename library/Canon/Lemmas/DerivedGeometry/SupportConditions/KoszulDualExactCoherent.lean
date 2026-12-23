import Canon.DerivedGeometry.DG.Coherent
import Canon.Lemmas.DerivedGeometry.DGModule.Component
import Canon.Lemmas.DerivedGeometry.SupportConditions.KoszulDualExact
import Canon.Lemmas.DerivedGeometry.SupportConditions.KoszulKernelFinite
import Mathlib.RingTheory.Polynomial.Basic

/-!
# The Koszul dual of a finite graded module is coherent

Over a Noetherian ring the homology of the Koszul dual of a finite graded module is finite over
the base, so finitely many classes, each with finitely many homogeneous parts, generate it: it
lies in finitely many degrees, finitely generated in each.  So the restriction along a map of
algebras that reaches every scalar by a cycle of degree zero is coherent.

## Main results

* `DerivedGeometry.SupportConditions.PolyGrading.isCoherent_restrictScalars_koszulDual`.
-/

universe u

open CategoryTheory DirectSum MvPolynomial

namespace DerivedGeometry.SupportConditions.PolyGrading

variable {k : Type u} [CommRing k] {C : Type u} [CommRing C] [Algebra k C] {n : ℕ} {N : Type u}
  [AddCommGroup N] [Module C N] [Module (MvPolynomial (Fin n) C) N]
  [IsScalarTower C (MvPolynomial (Fin n) C) N] (G : PolyGrading C n N)

/-- Finitely many cycles of the families generate all of them over the base, up to the image of
the differential. -/
theorem exists_finset_generators_differential [IsNoetherianRing C]
    [Module.Finite (MvPolynomial (Fin n) C) N] :
    ∃ g : Finset (Finset (Fin n) → N), (∀ z ∈ g, differential C n N z = 0) ∧
      ∀ z, differential C n N z = 0 → z ∈ Submodule.span C (g : Set (Finset (Fin n) → N)) ⊔
        LinearMap.range (differential C n N) := by
  classical
  let K := koszulFamily (MvPolynomial (Fin n) C) n N
  have : Module.Finite C (koszulHomology K (X : Fin n → MvPolynomial (Fin n) C)) :=
    finite_koszulHomology K X MvPolynomial.adjoin_range_X
  obtain ⟨t, ht⟩ := Module.Finite.fg_top
    (R := C) (M := koszulHomology K (X : Fin n → MvPolynomial (Fin n) C))
  choose z hz using fun c : t => Submodule.Quotient.mk_surjective _ c.1
  refine ⟨Finset.univ.image fun c => (z c).1, fun x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 hx
    exact (z c).2
  · suffices h : ∀ q ∈ Submodule.span C (t : Set (koszulHomology K X)),
        ∀ y : LinearMap.ker (K.d (X : Fin n → MvPolynomial (Fin n) C) n),
          Submodule.Quotient.mk y = q → y.1 ∈ Submodule.span C
            ((Finset.univ.image fun c => (z c).1 : Finset _) : Set (Finset (Fin n) → N)) ⊔
              LinearMap.range (differential C n N) from
      h _ (ht ▸ Submodule.mem_top) ⟨x, hx⟩ rfl
    intro q hq
    have key : ∃ w : LinearMap.ker (K.d (X : Fin n → MvPolynomial (Fin n) C) n),
        Submodule.Quotient.mk w = q ∧ w.1 ∈ Submodule.span C
          ((Finset.univ.image fun c => (z c).1 : Finset _) : Set (Finset (Fin n) → N)) := by
      induction hq using Submodule.span_induction with
      | mem c hc => exact ⟨z ⟨c, hc⟩, hz _, Submodule.subset_span
          (Finset.mem_coe.2 (Finset.mem_image_of_mem _ (Finset.mem_univ _)))⟩
      | zero => exact ⟨0, rfl, zero_mem _⟩
      | add a b _ _ ha hb =>
        obtain ⟨v, rfl, hv⟩ := ha
        obtain ⟨w, rfl, hw⟩ := hb
        exact ⟨v + w, rfl, add_mem hv hw⟩
      | smul c a _ ha =>
        obtain ⟨v, rfl, hv⟩ := ha
        exact ⟨c • v, rfl, Submodule.smul_mem _ c hv⟩
    obtain ⟨w, hw, hwspan⟩ := key
    intro y hy
    obtain ⟨e, he⟩ := (Submodule.Quotient.eq _).1 (hy.trans hw.symm)
    refine Submodule.mem_sup.2 ⟨w.1, hwspan, y.1 - w.1, ⟨e, ?_⟩, add_sub_cancel _ _⟩
    exact he

/-- **The Koszul dual of a finite graded module over a Noetherian ring is coherent** over any
algebra whose cycles of degree zero reach all scalars. -/
theorem isCoherent_restrictScalars_koszulDual [IsNoetherianRing C]
    [Module.Finite (MvPolynomial (Fin n) C) N] {R : DGAlgCat.{u} k}
    (ρ : R ⟶ (exteriorDG k C (Fin n → C)).obj)
    (hρ : ∀ c : C, ∃ a ∈ R.deg 0, R.d a = 0 ∧
      ρ.toAlgHom a = algebraMap C (ExteriorAlgebra C (Fin n → C)) c) :
    ((G.koszulDual k).restrictScalars ρ).IsCoherent := by
  classical
  obtain ⟨g, hg, hgen⟩ := exists_finset_generators_differential (C := C) (n := n) (N := N)
  let M := (G.koszulDual k).restrictScalars ρ
  let S : ℤ → Finset M.carrier := fun d => g.image (M.component d)
  have hS : ∀ d, (S d : Set M.carrier) ⊆ M.cycles d := fun d x hx => by
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hx
    refine ⟨M.component_mem d z, ?_⟩
    obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by ring⟩
    exact (M.component_d e z).symm.trans ((congrArg (M.component e) (hg z hz)).trans (map_zero _))
  have hscal : ∀ c : C, ∃ a ∈ R.deg 0, R.d a = 0 ∧
      ∀ η : M.carrier, a • η = c • (show Finset (Fin n) → N from η) := fun c => by
    obtain ⟨a, ha, hda, hρa⟩ := hρ c
    refine ⟨a, ha, hda, fun (η : Finset (Fin n) → N) => ?_⟩
    show G.exteriorAction.act (ρ.toAlgHom a) η = c • η
    rw [hρa, AlgHom.commutes, Module.algebraMap_end_apply]
  let Q : ℤ → AddSubgroup M.carrier := fun d => AddSubgroup.closure
    {y | ∃ a ∈ R.deg 0, R.d a = 0 ∧ ∃ x ∈ S d, a • x = y} ⊔ M.boundaries d
  have hmem : ∀ d, ∀ η ∈ Submodule.span C (g : Set (Finset (Fin n) → N)),
      ∀ c : C, M.component d (c • η : Finset (Fin n) → N) ∈ Q d := by
    intro d η hη
    induction hη using Submodule.span_induction with
    | mem z hz =>
      intro c
      obtain ⟨a, ha, hda, e⟩ := hscal c
      have h : M.component d (c • z : Finset (Fin n) → N) =
          a • M.component d (show M.carrier from z) :=
        (congrArg (M.component d) (e z)).symm.trans (M.component_smul_zero ha d z)
      exact h.symm ▸ AddSubgroup.mem_sup_left (AddSubgroup.subset_closure
        ⟨a, ha, hda, _, Finset.mem_image_of_mem _ hz, rfl⟩)
    | zero =>
      intro c
      rw [smul_zero]
      exact (map_zero (M.component d)).symm ▸ zero_mem _
    | add a b _ _ ha hb =>
      intro c
      rw [smul_add]
      exact (map_add (M.component d) _ _).symm ▸ add_mem (ha c) (hb c)
    | smul b a _ ha =>
      intro c
      rw [smul_smul]
      exact ha _
  have hcyc : ∀ d, M.cycles d ≤ Q d := fun d y hy => by
    obtain ⟨v, hv, _, ⟨w, rfl⟩, hvw⟩ := Submodule.mem_sup.1 (hgen y hy.2)
    let v' : M.carrier := v
    let w' : M.carrier := w
    have h : y = M.component d v' + M.d (M.component (d + 1) w') := by
      rw [← M.component_d, ← map_add, ← M.component_of_mem hy.1]
      exact congrArg (M.component d) hvw.symm
    rw [h]
    refine add_mem ?_ (AddSubgroup.mem_sup_right ⟨_, M.component_mem _ _, rfl⟩)
    have := hmem d v hv 1
    rwa [one_smul] at this
  choose b c hbc using fun z : g => M.exists_component_eq_zero z.1
  let B : ℕ := ∑ z : g, ((b z).natAbs + (c z).natAbs)
  refine ⟨⟨-(B : ℤ), B, fun d hd => le_trans (hcyc d) (sup_le ?_ le_rfl)⟩,
    fun d => ⟨S d, hS d, hcyc d⟩⟩
  refine (AddSubgroup.closure_le _).2 ?_
  rintro _ ⟨a, -, -, x, hx, rfl⟩
  obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hx
  have hB : (b ⟨z, hz⟩).natAbs + (c ⟨z, hz⟩).natAbs ≤ B :=
    Finset.single_le_sum (f := fun z : g => (b z).natAbs + (c z).natAbs) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ _)
  rw [hbc ⟨z, hz⟩ d (by omega), smul_zero]
  exact zero_mem _

end DerivedGeometry.SupportConditions.PolyGrading
