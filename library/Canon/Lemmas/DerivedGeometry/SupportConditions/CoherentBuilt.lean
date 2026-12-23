import Canon.DerivedGeometry.DG.HomologyModule
import Canon.Lemmas.DerivedGeometry.DGModule.CoherentDevissage
import Canon.Lemmas.DerivedGeometry.DGModule.Component
import Canon.Lemmas.DerivedGeometry.DGModule.ConnectiveCover
import Canon.Lemmas.DerivedGeometry.DGModule.Heart
import Canon.Lemmas.DerivedGeometry.FlatDescent.CoherentBaseChange
import Canon.Lemmas.DerivedGeometry.SupportConditions.CofibreClosed
import Canon.Lemmas.DerivedGeometry.SupportConditions.KoszulDualExactPolynomial
import Canon.Lemmas.DerivedGeometry.SupportConditions.KoszulResolved

/-!
# Coherent modules are built from Koszul duals

Let `ρ : R → Λ` be a map from a connective algebra to the exterior algebra on `n` generators over
`C` that is an isomorphism `H₀ R = C` in degree zero.  A module with homology in one degree, the
module `V` over `C`, is the restriction of `V` with the generators acting by zero, hence resolves
the Koszul dual of the free graded module on `V`.  So every class closed under cofibres that
contains the Koszul resolved modules contains all coherent modules.

## Main results

* `DerivedGeometry.SupportConditions.exists_isKoszulResolved_quasiIso`: homology in one degree.
* `DerivedGeometry.SupportConditions.prop_of_isCoherent`: coherent modules.
-/

universe u

open CategoryTheory
open scoped TensorProduct

namespace DerivedGeometry.SupportConditions

open DGModule (quasiIsomorphisms)

variable {k C : Type u} [CommRing k] [CommRing C] [Algebra k C] {n : ℕ} {R : CommDGAlgCat.{u} k}

/-- A module whose homology is finitely generated and lives in one degree has a resolution which
resolves the restricted Koszul dual of a finitely generated graded module. -/
theorem exists_isKoszulResolved_quasiIso (hR : ∀ e < 0, R.obj.deg e = ⊥)
    (ρ : R.obj ⟶ (exteriorDG k C (Fin n → C)).obj)
    (e : CommDGAlgCat.zeroHomology R ≃ₐ[k] C)
    (hρ : ∀ a : CommDGAlgCat.zeroCycles R, ρ.toAlgHom a.1 =
      algebraMap C (ExteriorAlgebra C (Fin n → C)) (e (CommDGAlgCat.toZeroHomology R a)))
    (M : DGModule R.obj) (m : ℤ) (hM : ∀ i ≠ m, M.HomologyVanishes i)
    (hfin : M.HasFiniteHomology m) :
    ∃ (P : SemifreeModule R.obj) (f : P.toDGModule ⟶ M),
      quasiIsomorphisms R.obj f ∧ IsKoszulResolved ρ ∅ P := by
  classical
  let V := M.homology m
  let _ : Module C V := Module.compHom V e.symm.toRingEquiv.toRingHom
  have hcV : ∀ (c : C) (v : V), c • v = e.symm c • v := fun _ _ => rfl
  have hV : Module.Finite C V := by
    obtain ⟨s, hs⟩ := ((DGModule.hasFiniteHomology_iff_finite (M := M) m).1 hfin).fg_top
    refine ⟨⟨s, eq_top_iff.2 fun v hv' => ?_⟩⟩
    have hv : v ∈ Submodule.span (CommDGAlgCat.zeroHomology R) (s : Set V) := hs ▸ trivial
    clear hv'
    induction hv using Submodule.span_induction with
    | mem x hx => exact Submodule.subset_span hx
    | zero => exact zero_mem _
    | add x y _ _ hx hy => exact add_mem hx hy
    | smul r x _ hx =>
      have h := Submodule.smul_mem _ (e r) hx
      rwa [hcV, e.symm_apply_apply] at h
  let C₀ := M.connectiveCover m hR
  have hmem : ∀ x : C₀.carrier, M.component m x.1 ∈ M.cycles m := fun x =>
    DGModule.coverPiece_self (M := M) (n := m) ▸ DGModule.component_mem_coverPiece hR x.2 m
  let cls : C₀.carrier →+ V := AddMonoidHom.mk'
    (fun x => QuotientAddGroup.mk (⟨M.component m x.1, hmem x⟩ : M.cycles m))
    fun x y => (congrArg (fun z : M.cycles m => (QuotientAddGroup.mk z : V))
      (Subtype.ext (map_add (M.component m) x.1 y.1) :
        (⟨_, hmem (x + y)⟩ : M.cycles m) = ⟨_, hmem x⟩ + ⟨_, hmem y⟩)).trans rfl
  have hcls0 : ∀ x, M.component m x.1 ∈ M.boundaries m → cls x = 0 := fun x hx =>
    (QuotientAddGroup.eq_zero_iff _).2 hx
  let K := ExteriorAction.trivial C (Fin n → C) V
  have hlin : ∀ a x, cls (a • x) = K.act (ρ.toAlgHom a) (cls x) := fun a x => by
    induction a using DirectSum.Decomposition.inductionOn R.obj.deg with
    | zero => simp
    | add a b ha hb => simp only [add_smul, map_add, LinearMap.add_apply, ha, hb]
    | @homogeneous i a =>
      obtain ⟨a, ha⟩ := a
      rcases lt_trichotomy i 0 with hi | rfl | hi
      · have : a = 0 := by simpa [hR i hi] using ha
        simp [this]
      · have hac : a ∈ CommDGAlgCat.zeroCycles R := DGModule.smul_mem_cycles_zero hR ha
        rw [hρ ⟨a, hac⟩, AlgHom.commutes, Module.algebraMap_end_apply, hcV,
          e.symm_apply_apply]
        exact congrArg (fun z : M.cycles m => (QuotientAddGroup.mk z : V))
          (Subtype.ext (DGModule.component_smul_zero M ha m x.1))
      · have hzero : M.component m (a • x.1) = 0 := by
          have hx : x.1 ∈ ⨆ j, M.coverPiece m j := x.2
          refine AddSubgroup.iSup_induction (M.coverPiece m)
            (C := fun y => M.component m (a • y) = 0) hx (fun j y hy => ?_) (by simp)
            fun y z hy hz => by rw [smul_add, map_add, hy, hz, add_zero]
          rcases eq_or_ne (i + j) m with h | h
          · rw [DGModule.coverPiece_of_gt (show j < m by omega), AddSubgroup.mem_bot] at hy
            simp [hy]
          · exact M.component_of_mem_ne (M.smul_mem ha (DGModule.coverPiece_le hy)) h
        rw [hcls0 _ (hzero.symm ▸ zero_mem _)]
        obtain ⟨i, rfl⟩ := Int.eq_ofNat_of_zero_le hi.le
        have h := K.act_mem (i := i) (n := 0) (mem_exteriorDeg.1 (ρ.map_mem ha))
          (x := cls x) ((ExteriorAction.mem_trivial_deg C (Fin n → C) V).2 (Or.inl rfl))
        exact (((ExteriorAction.mem_trivial_deg C (Fin n → C) V).1 h).resolve_left (by omega)).symm
  let G := PolyGrading.tensor C n V
  let T := (G.shift m).koszulDual k
  let π : C₀ ⟶ T.restrictScalars ρ :=
    { toLinearMap :=
        { toFun := fun x => PolyGrading.constantFamily C n V (cls x)
          map_add' := fun x y => by rw [map_add, map_add]; rfl
          map_smul' := fun a x =>
            letI := ((ExteriorAction.trivial C (Fin n → C) V).toDGModule k).module
            letI := ((PolyGrading.tensor C n V).koszulDual k).module
            (congrArg (PolyGrading.constantFamily C n V) (hlin a x)).trans
              ((PolyGrading.tensorIncl k C n V).toLinearMap.map_smul (ρ.toAlgHom a) (cls x)) }
      map_mem := fun {j x} hx => by
        rcases eq_or_ne j m with rfl | hj
        · intro s
          have h := (PolyGrading.tensorIncl k C n V).map_mem (x := cls x) (n := 0)
            ((ExteriorAction.mem_trivial_deg C (Fin n → C) V).2 (Or.inl rfl))
          show _ ∈ G.piece (j + s.card - j)
          rw [show j + (s.card : ℤ) - j = 0 + s.card by ring]
          exact h s
        · have h : cls x = 0 := hcls0 x (by
            have hx' : x.1 ∈ M.deg j := hx
            rw [M.component_of_mem_ne hx' hj]
            exact zero_mem _)
          change PolyGrading.constantFamily C n V (cls x) ∈ T.deg j
          rw [h, map_zero]
          exact zero_mem _
      map_d := fun x => by
        have h : cls (C₀.d x) = 0 := hcls0 _
          ⟨_, M.component_mem (m + 1) x.1, (DGModule.component_d M m x.1).symm⟩
        change PolyGrading.constantFamily C n V (cls (C₀.d x)) = _
        rw [h]
        exact (PolyGrading.tensorIncl k C n V).map_d (cls x) }
  have hq := PolyGrading.quasiIsomorphisms_tensorIncl k C n V
  have hdeg : ∀ {i j : ℤ}, i = j + m → ∀ y, y ∈ T.deg i ↔ y ∈ (G.koszulDual k).deg j :=
    fun {i j} hij y => forall_congr' fun s => by
      show _ ∈ G.piece _ ↔ _
      rw [show i + (s.card : ℤ) - m = j + s.card by omega]
  have hcyc : ∀ {j : ℤ} {y}, y ∈ T.cycles j ↔ y ∈ (G.koszulDual k).cycles (j - m) :=
    fun {j y} => and_congr (hdeg (sub_add_cancel j m).symm y) Iff.rfl
  have hbd : ∀ {j : ℤ} {y}, y ∈ T.boundaries j ↔ y ∈ (G.koszulDual k).boundaries (j - m) :=
    fun {j y} => exists_congr fun w => and_congr (hdeg (by omega) w) Iff.rfl
  have hπ : quasiIsomorphisms R.obj π := fun j => by
    refine ⟨fun y hy => ?_, fun x hx hb => ?_⟩
    · obtain ⟨v, hv, hvy⟩ := (hq (j - m)).1 y (hcyc.1 hy)
      rcases eq_or_ne j m with rfl | hj
      · obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective v
        have hz : z.1 ∈ M.coverPiece j j := by rw [DGModule.coverPiece_self]; exact z.2
        refine ⟨⟨z.1, DGModule.coverPiece_mem hR hz⟩, ⟨z.2.1, Subtype.ext z.2.2⟩, hbd.2 ?_⟩
        have e' : cls ⟨z.1, DGModule.coverPiece_mem hR hz⟩ = QuotientAddGroup.mk z :=
          congrArg QuotientAddGroup.mk (Subtype.ext (DGModule.component_of_mem z.2.1))
        change PolyGrading.constantFamily C n V (cls _) -
          (show Finset (Fin n) → MvPolynomial (Fin n) C ⊗[C] V from y) ∈
            (G.koszulDual k).boundaries _
        rw [e']
        exact hvy
      · refine ⟨0, zero_mem _, hbd.2 ?_⟩
        obtain rfl : v = 0 :=
          ((ExteriorAction.mem_trivial_deg C (Fin n → C) V).1 hv.1).resolve_left (by omega)
        rw [map_zero] at hvy
        rw [map_zero]
        exact hvy
    · rcases eq_or_ne j m with rfl | hj
      · have h0 : cls x = 0 := by
          obtain ⟨w, -, hw⟩ := (hq (j - j)).2 (cls x)
            ⟨(ExteriorAction.mem_trivial_deg C (Fin n → C) V).2 (Or.inl (sub_self j)), rfl⟩
            (hbd.1 hb)
          exact hw.symm
        refine DGModule.connectiveCoverι_injOn hR le_rfl ?_
        have h := (QuotientAddGroup.eq_zero_iff _).1 h0
        have hx' : x.1 ∈ M.deg j := hx.1
        show x.1 ∈ M.boundaries j
        rw [← M.component_of_mem hx']
        exact h
      · exact (hM j hj).connectiveCover hR hx
  have hι : quasiIsomorphisms R.obj (M.connectiveCoverι m hR) := fun j => by
    rcases le_or_gt m j with hj | hj
    · exact ⟨fun y hy => DGModule.connectiveCoverι_surjOn hR hj hy,
        fun x _ hb => DGModule.connectiveCoverι_injOn hR hj hb⟩
    · exact ⟨fun y hy => ⟨0, zero_mem _, by simpa using neg_mem (hM j hj.ne hy)⟩,
        fun x hx _ => DGModule.homologyVanishes_connectiveCover hR hj hx⟩
  obtain ⟨P, g, hg⟩ := DGModule.exists_semifree_resolution C₀
  refine ⟨P, g ≫ M.connectiveCoverι m hR,
    (quasiIsomorphisms R.obj).comp_mem _ _ hg.quasiIsomorphisms hι,
    MvPolynomial (Fin n) C ⊗[C] V, inferInstance, inferInstance, inferInstance, inferInstance,
    G.shift m, g ≫ π, inferInstance, fun _ hg => hg.elim,
    (quasiIsomorphisms R.obj).comp_mem _ _ hg.quasiIsomorphisms hπ⟩

/-- **A class closed under cofibres which contains the Koszul resolved modules contains the
coherent modules.** -/
theorem prop_of_isCoherent (hR : ∀ e < 0, R.obj.deg e = ⊥)
    (ρ : R.obj ⟶ (exteriorDG k C (Fin n → C)).obj)
    (e : CommDGAlgCat.zeroHomology R ≃ₐ[k] C)
    (hρ : ∀ a : CommDGAlgCat.zeroCycles R, ρ.toAlgHom a.1 =
      algebraMap C (ExteriorAlgebra C (Fin n → C)) (e (CommDGAlgCat.toZeroHomology R a)))
    {Q : SemifreeModule R.obj → Prop} (hQ : SemifreeModule.IsCofibreClosed Q)
    (hG : ∀ X, IsKoszulResolved ρ ∅ X → Q X) (c : SemifreeModule R.obj)
    (hc : c.toDGModule.IsCoherent) : Q c :=
  SemifreeModule.prop_of_isCoherent hR (fun f hf => (hQ.quasiIso f hf).1) hQ.middle
    (fun M m hM hfin => by
      obtain ⟨X, u, hu, hX⟩ := exists_isKoszulResolved_quasiIso hR ρ e hρ M.toDGModule m hM hfin
      exact (hQ.quasiIso u hu).1 (hG X hX)) hc

end DerivedGeometry.SupportConditions
