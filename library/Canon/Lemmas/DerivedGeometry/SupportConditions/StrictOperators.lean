import Canon.Lemmas.DerivedGeometry.DGHom.AtiyahDerivation
import Canon.Lemmas.DerivedGeometry.SingularSupport.ConeStep
import Canon.Lemmas.DerivedGeometry.SingularSupport.PrescribedSupport.Action
import Canon.Lemmas.DerivedGeometry.SupportConditions.ConeQuotient

/-!
# Operators strictly natural for quotients by cells

The operator `d δ + δ d` of an odd derivation is built from the derivation coefficient by
coefficient, so it commutes on the nose with inclusions of cells and projections from them.  Hence
a homogeneous element of the singularity ring acts by a strictly natural family of cycles, and the
cones of that family carry quotients by cells to quotients by cells.

## Main results

* `DerivedGeometry.SemifreeModule.IsStrictFamily`: the naturality.
* `DerivedGeometry.DG.exists_strict_class`: homogeneous elements act strictly.
* `DerivedGeometry.SemifreeModule.operatorMap`: an operator as a map from a shift, with
  `DerivedGeometry.SemifreeModule.IsCellQuotient.exists_operatorCone`.
-/

universe u

open CategoryTheory DirectSum DerivedGeometry.DGModule

namespace DerivedGeometry

namespace SemifreeModule

variable {k : Type*} [CommRing k] {A : DGAlgCat.{u} k}

/-- A family of operators commutes on the nose with inclusions and projections of cells. -/
def IsStrictFamily (Φ : ∀ P : SemifreeModule A, P.toDGModule.carrier →+ P.toDGModule.carrier) :
    Prop :=
  ∀ {L K P : SemifreeModule A} {i : L.toDGModule ⟶ K.toDGModule}
    {q : K.toDGModule ⟶ P.toDGModule} {h : L.basis → K.basis} {e : P.basis → K.basis},
    IsCellQuotient i q h e →
      (∀ x, i.toLinearMap (Φ L x) = Φ K (i.toLinearMap x)) ∧
        ∀ x, q.toLinearMap (Φ K x) = Φ P (q.toLinearMap x)

/-- The operator of an odd derivation is strictly natural. -/
theorem isStrictFamily_chiMap (δ : oddDerivations A) :
    IsStrictFamily fun P : SemifreeModule A => P.chiMap δ := fun {_ _ _ i q _ _} hq => by
  refine ⟨fun x => ?_, fun x => ?_⟩
  · simp only [chiMap_apply, map_add, i.map_d]
    exact congrArg₂ (· + ·) (congrArg _ (hq.incl_mapRange (τ := δ.1.toAddMonoidHom) x))
      ((hq.incl_mapRange (τ := δ.1.toAddMonoidHom) _).trans (congrArg _ (i.map_d x)))
  · simp only [chiMap_apply, map_add, q.map_d]
    exact congrArg₂ (· + ·) (congrArg _ (hq.proj_mapRange (τ := δ.1.toAddMonoidHom) x))
      ((hq.proj_mapRange (τ := δ.1.toAddMonoidHom) _).trans (congrArg _ (q.map_d x)))

/-- An operator of degree `d` on a semifree module as a map from the shift by `d`. -/
noncomputable def operatorMap (F : SemifreeModule A) {d : ℤ}
    (Φ : homCycles F.toDGModule F.toDGModule d) : (F.shift d).toDGModule ⟶ F.toDGModule :=
  (F.shift d).lift (fun j : F.basis => Φ.1 (F.gen j).val) (fun j => Φ.2.1.1 (F.gen_mem j))
    fun (j : F.basis) => by
      have e : homD F.toDGModule F.toDGModule d Φ.1 (F.gen j).val = 0 :=
        DFunLike.congr_fun Φ.2.2 _
      rw [homD_apply, sub_eq_zero, F.d_gen] at e
      refine e.trans ?_
      show _ = Finsupp.linearCombination A.carrier (fun j : F.basis => Φ.1 (F.gen j).val)
        ((d.negOnePow : ℤ) • F.suspend d (F.differential j))
      rw [map_zsmul]
      refine congrArg _ (Eq.trans ?_ (extendDeg_eq_linearCombination d _ _))
      exact apply_congr Φ.2.1 (extendDeg_mem d fun j => Φ.2.1.1 (F.gen_mem j)) _
        fun j _ => (extendDeg_gen d (fun j : F.basis => Φ.1 (F.gen j).val) j).symm

theorem operatorMap_gen (F : SemifreeModule A) {d : ℤ} (Φ : homCycles F.toDGModule F.toDGModule d)
    (j : F.basis) :
    (F.operatorMap Φ).toLinearMap ((F.shift d).gen j).val = Φ.1 (F.gen j).val :=
  (F.shift d).lift_gen _ _ _ j

namespace IsCellQuotient

variable {L K P : SemifreeModule A} {i : L.toDGModule ⟶ K.toDGModule}
  {q : K.toDGModule ⟶ P.toDGModule} {h : L.basis → K.basis} {e : P.basis → K.basis}

/-- **The cones of a strictly natural family carry quotients by cells to quotients by cells.** -/
theorem exists_operatorCone (hq : IsCellQuotient i q h e) {d : ℤ}
    {Φ : ∀ F : SemifreeModule A, F.toDGModule.carrier →+ F.toDGModule.carrier}
    (hs : IsStrictFamily Φ) (hΦ : ∀ F, Φ F ∈ homCycles F.toDGModule F.toDGModule d) :
    ∃ (I : (cone (L.operatorMap ⟨Φ L, hΦ L⟩)).toDGModule ⟶
          (cone (K.operatorMap ⟨Φ K, hΦ K⟩)).toDGModule)
      (J : (cone (K.operatorMap ⟨Φ K, hΦ K⟩)).toDGModule ⟶
          (cone (P.operatorMap ⟨Φ P, hΦ P⟩)).toDGModule),
      IsCellQuotient I J (Sum.map h h) (Sum.map e e) := by
  obtain ⟨i', q', hq', hi', hp'⟩ := hq.exists_shift d
  obtain ⟨hsi, hsp⟩ := hs hq
  refine hq'.exists_cone hq _ _ _ ((L.shift d).hom_ext fun l => ?_)
    ((K.shift d).hom_ext fun b => ?_)
  · rw [DGModule.comp_apply, DGModule.comp_apply, hq'.map_gen]
    refine (operatorMap_gen K _ (h l)).trans (Eq.trans ?_
      (congrArg i.toLinearMap (operatorMap_gen L _ l)).symm)
    exact (congrArg (Φ K) (hq.map_gen l)).symm.trans (hsi _).symm
  · rw [DGModule.comp_apply, DGModule.comp_apply]
    refine (congrArg q.toLinearMap (operatorMap_gen K _ b)).trans ((hsp _).trans ?_)
    obtain ⟨l, rfl⟩ | ⟨p, rfl⟩ := hq.eq_incl_or_eq_section b
    · exact (congrArg (Φ P) (hq.proj_incl l)).trans ((map_zero _).trans
        ((congrArg _ (hq'.proj_incl l)).trans (map_zero _)).symm)
    · exact (congrArg (Φ P) (hq.proj_gen p)).trans ((operatorMap_gen P ⟨Φ P, hΦ P⟩ p).symm.trans
        (congrArg _ (hq'.proj_gen p)).symm)

end IsCellQuotient

end SemifreeModule

namespace DG

variable {k : Type u} [CommRing k] {R : CommDGAlgCat.{u} k}

/-- **A homogeneous element of the singularity ring acts by a strictly natural family.** -/
theorem exists_strict_class [Fact (IsSemifree R)] {j : ℕ} {f : SingularityRing R}
    (hf : f ∈ degreeTwoPart R ^ j) {d : ℤ} (hd : d = -2 * j) :
    ∃ (Φ : ∀ F : SemifreeModule R.obj, F.toDGModule.carrier →+ F.toDGModule.carrier)
      (hΦ : ∀ F, Φ F ∈ homCycles F.toDGModule F.toDGModule d),
      SemifreeModule.IsStrictFamily Φ ∧
        ∀ (F G : SemifreeModule R.obj) (n l : ℤ) (h₂ : d + n = l)
          (y : homHomology F.toDGModule G.toDGModule n),
          f • DirectSum.of (fun m => homHomology F.toDGModule G.toDGModule m) n y =
            DirectSum.of _ l (homComp h₂ y (homClass ⟨Φ F, hΦ F⟩)) := by
  induction hf using Submodule.pow_induction_on_left' generalizing d with
  | algebraMap r =>
    obtain rfl : d = 0 := by simpa using hd
    obtain ⟨a, rfl⟩ := toZeroHomology_surjective r
    refine ⟨fun F => (scalarCycle F.toDGModule a).1, fun F => (scalarCycle F.toDGModule a).2,
      fun {_ _ _ i q _ _} _ => ⟨fun x => i.toLinearMap.map_smul a.1 x,
        fun x => q.toLinearMap.map_smul a.1 x⟩, fun F G n l h₂ y => ?_⟩
    obtain rfl : n = l := by simpa using h₂
    change singularityAction F G _ _ = _
    rw [AlgHom.commutes, Module.algebraMap_end_apply, ← DirectSum.of_smul, smul_homHomology,
      ← scalarCycle_comm]
  | add x y i _ _ ihx ihy =>
    obtain ⟨Φ, hΦ, hs, hΦ'⟩ := ihx hd
    obtain ⟨Ψ, hΨ, ht, hΨ'⟩ := ihy hd
    refine ⟨fun F => Φ F + Ψ F, fun F => add_mem (hΦ F) (hΨ F), fun {_ _ _ _ _ _ _} hq =>
      ⟨fun x => ?_, fun x => ?_⟩, fun F G n l h₂ z => ?_⟩
    · simp only [AddMonoidHom.add_apply, map_add, (hs hq).1, (ht hq).1]
    · simp only [AddMonoidHom.add_apply, map_add, (hs hq).2, (ht hq).2]
    · rw [add_smul, hΦ' F G n l h₂, hΨ' F G n l h₂, ← map_add, ← map_add]
      rfl
  | mem_mul m hm i x _ ih =>
    obtain ⟨ξ, rfl⟩ := hm
    obtain ⟨ξ, rfl⟩ : ∃ ξ', homClass ξ' = ξ := QuotientAddGroup.mk_surjective ξ
    obtain ⟨e, rfl⟩ : ∃ e, d = -2 + e := ⟨d + 2, by omega⟩
    have he : e = -2 * (i : ℤ) := by
      push_cast at hd
      omega
    obtain ⟨Φ, hΦ, hs, hΦ'⟩ := ih he
    refine ⟨fun F => (Φ F).comp (F.chiMap (derivationOfCycle ξ)),
      fun F => comp_mem_homCycles rfl (hΦ F) (F.chiMap_mem _), fun {_ _ _ _ _ _ _} hq =>
      ⟨fun x => ?_, fun x => ?_⟩, fun F G n l h₂ z => ?_⟩
    · exact ((hs hq).1 _).trans (congrArg _
        ((SemifreeModule.isStrictFamily_chiMap (derivationOfCycle ξ) hq).1 x))
    · exact ((hs hq).2 _).trans (congrArg _
        ((SemifreeModule.isStrictFamily_chiMap (derivationOfCycle ξ) hq).2 x))
    · have c₅ : e + n = n + e := add_comm e n
      rw [mul_smul, hΦ' F G n (n + e) c₅ z, ι_smul_of, contractAtiyah_homClass]
      obtain rfl : n + e - 2 = l := by omega
      exact congrArg (DirectSum.of _ _) (homComp_assoc rfl c₅ h₂ (by omega) z
        (homClass ⟨Φ F, hΦ F⟩) (F.chi (derivationOfCycle ξ))).symm

end DG

end DerivedGeometry
