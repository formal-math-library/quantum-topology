/-
The crystals `B(∞)` and `B(λ)` inside `L / q L` as abstract crystals.
-/
import Canon.Lemmas.Crystal.Loop.TensorCrystal
import Canon.Lemmas.Crystal.Transport
import Canon.Lemmas.Crystal.CrystalImage
import Canon.Lemmas.Crystal.InfinityImage
import Canon.Lemmas.Crystal.HighestWeightImage

/-!
# The crystals `B(∞)` and `B(λ)` inside `L / q L` as abstract crystals

The crystal structures of `B(∞)` and `B(λ)` are constructed on the images `crystalImage` of these
sets in the quotient of the whole space by `q L`
(`QuantumGroup.crystalBasis_abstractCrystal_of_loopInv`).  This file carries them, with all their
properties, to the sets `QuantumGroup.LusztigAlgebraB.crystal C` and
`QuantumGroup.IntegrableModule.RootForm.crystal C n` of classes in `L / q L` themselves, along the
bijections `crystalEquiv` induced by the inclusion of `L / q L` in the quotient of the whole
space.

## Main results

* `QuantumGroup.LusztigAlgebraB.crystalEquiv`, `QuantumGroup.IntegrableModule.RootForm.crystalEquiv`: the
  bijections from `B(∞)` and `B(λ)` onto their images.
* `QuantumGroup.crystal_abstractCrystal_of_loopInv`: the crystals `B(∞)` and `B(λ)`, from the
  grand loop, on the sets of classes in `L / q L`.
-/

namespace Crystal

open scoped Pointwise

variable {V : Type*} [AddCommGroup V] [Module (RatFunc ℚ) V] {L : Submodule regularAtZero V}

/-- A vector whose class in `V / q L` is the image of a class of `L / q L` lies in `L`, and that
class is its class in `L / q L`. -/
theorem exists_eq_mk_of_mk_eq_toAmbient {y : V}
    {c : ↥L ⧸ Submodule.comap L.subtype ((RatFunc.X : RatFunc ℚ) • L)}
    (hy : (Submodule.Quotient.mk y : V ⧸ (RatFunc.X : RatFunc ℚ) • L) = toAmbient L c) :
    ∃ z : L, (z : V) = y ∧ c = Submodule.Quotient.mk z := by
  obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  rw [toAmbient_mk, Submodule.Quotient.eq] at hy
  have hyL : y ∈ L := by
    have h1 := L.add_mem (X_smul_le L hy) w.2
    rwa [sub_add_cancel] at h1
  refine ⟨⟨y, hyL⟩, rfl, ?_⟩
  refine (mk_eq_mk_iff w ⟨y, hyL⟩).mpr ?_
  exact ((Submodule.Quotient.eq _).mpr hy).symm

variable {B : Set (↥L ⧸ Submodule.comap L.subtype ((RatFunc.X : RatFunc ℚ) • L))}
  {B' : Set (V ⧸ (RatFunc.X : RatFunc ℚ) • L)}

/-- For a bijection `ψ` from a set `B` of classes of `L / q L` onto a set of classes of
`V / q L` that is induced by the natural map, an element of the second set or `0`, carried back
along `ψ`, has that element as its image in `V / q L`. -/
theorem toAmbient_elim_map_symm (ψ : B ≃ B')
    (hψ : ∀ b : B, (ψ b : V ⧸ (RatFunc.X : RatFunc ℚ) • L) = toAmbient L b) (o : Option B') :
    toAmbient L ((o.map ψ.symm).elim 0 Subtype.val) = o.elim 0 Subtype.val := by
  cases o with
  | none => exact map_zero _
  | some c =>
    change toAmbient L (ψ.symm c : B) = c
    rw [← hψ, Equiv.apply_symm_apply]

end Crystal

namespace QuantumGroup

open scoped Pointwise

namespace LusztigAlgebraB

variable {I : Type*} (C : CartanDatum I)

/-- The bijection from the crystal `B(∞)`, a set of classes in `L(∞) / q L(∞)`, onto its image in
the quotient of the negative part by `q L(∞)`. -/
noncomputable def crystalEquiv : crystal C ≃ crystalImage C :=
  (Equiv.Set.image (Crystal.toAmbient (crystalLattice C)) (crystal C)
    (Crystal.toAmbient_injective _)).trans (Equiv.setCongr (image_toAmbient_crystal C))

theorem crystalEquiv_apply (b : crystal C) :
    (crystalEquiv C b : LusztigAlgebraB C ⧸ (RatFunc.X : RatFunc ℚ) • crystalLattice C) =
      Crystal.toAmbient (crystalLattice C) b :=
  rfl

end LusztigAlgebraB

namespace IntegrableModule.RootForm

variable {I : Type*} (C : CartanDatum I) (n : I → ℕ)

/-- The bijection from the crystal `B(λ)`, a set of classes in `L(λ) / q L(λ)`, onto its image in
the quotient of the module by `q L(λ)`. -/
noncomputable def crystalEquiv : crystal C n ≃ crystalImage C n :=
  (Equiv.Set.image (Crystal.toAmbient (crystalLattice C n)) (crystal C n)
    (Crystal.toAmbient_injective _)).trans (Equiv.setCongr (image_toAmbient_crystal C n))

theorem crystalEquiv_apply (b : crystal C n) :
    (crystalEquiv C n b : IntegrableModule.RootForm C n ⧸ (RatFunc.X : RatFunc ℚ) • crystalLattice C n) =
      Crystal.toAmbient (crystalLattice C n) b :=
  rfl

end IntegrableModule.RootForm

end QuantumGroup

namespace QuantumGroup

open scoped Pointwise

/-- **The crystals `B(∞)` and `B(λ)` in `L / q L`, from the grand loop.**  If the induction
hypothesis of Kashiwara's grand loop holds at every height and `(L(∞), B(∞))` is a crystal basis
of the negative part, then the sets `B(∞)` and `B(λ)` of classes in `L(∞) / q L(∞)` and
`L(λ) / q L(λ)` are abstract crystals with the operators induced by Kashiwara's operators;
`B(λ)` is a normal highest weight crystal whose highest weight element, the class of `v_λ`, is
its only element of weight `λ` and its only element killed by every `ẽ_i`; the family `B(λ)` is
closed under tensor products; and every closed family of normal highest weight crystals is
isomorphic to it (Joseph). -/
theorem crystal_abstractCrystal_of_loopInv {I : Type*} {C : CartanDatum I}
    (hloop : ∀ l, IntegrableModule.RootForm.LoopInv C l)
    (hinf : Crystal.IsCrystalBasis
      (fun _ : Unit => (⊤ : Submodule (RatFunc ℚ) (LusztigAlgebraB C)))
      (LusztigAlgebraB.kashiwaraE C) (LusztigAlgebraB.kashiwaraF C) (LusztigAlgebraB.crystalLattice C)
      (LusztigAlgebraB.crystalImage C))
    {P : Type*} [AddCommGroup P] (α : I → P) (h : I → P →+ ℤ)
    (hC : ∀ i j, h i (α j) = C.cartan i j) (hα : LinearIndependent ℤ α)
    (hω : ∀ i, ∃ ω : P, h i ω = 1 ∧ ∀ j, j ≠ i → h j ω = 0) :
    (∃ K : AbstractCrystal α h (LusztigAlgebraB.crystal C),
      K.IsUpperNormal ∧
        (∀ b : LusztigAlgebraB.crystal C, ∀ x : LusztigAlgebraB.crystalLattice C,
          Submodule.Quotient.mk x = b.1 →
            (∀ ν, x.1 ∈ LusztigAlgebraB.weightSpace C ν →
              K.wt b = -ν.sum fun i k => k • α i) ∧
              ∀ i, (∃ y : LusztigAlgebraB.crystalLattice C,
                    y.1 = LusztigAlgebraB.kashiwaraE C i x.1 ∧
                      (K.e i b).elim 0 Subtype.val = Submodule.Quotient.mk y) ∧
                ∃ y : LusztigAlgebraB.crystalLattice C,
                  y.1 = LusztigAlgebraB.kashiwaraF C i x.1 ∧
                    (K.f i b).elim 0 Subtype.val = Submodule.Quotient.mk y) ∧
        ∃ u : LusztigAlgebraB.crystal C,
          (∃ y : LusztigAlgebraB.crystalLattice C,
            y.1 = 1 ∧ u.1 = Submodule.Quotient.mk y) ∧
            K.wt u = 0 ∧ K.generatedBy u = Set.univ) ∧
      ∃ (K : ∀ lam : P,
          AbstractCrystal α h (IntegrableModule.RootForm.crystal C fun i => (h i lam).toNat))
        (u : ∀ lam : P, IntegrableModule.RootForm.crystal C fun i => (h i lam).toNat),
        (∀ lam : P, (∀ i, 0 ≤ h i lam) →
          (∀ b, ∀ x : IntegrableModule.RootForm.crystalLattice C fun i => (h i lam).toNat,
            Submodule.Quotient.mk x = b.1 →
              (∀ ν, ∀ p ∈ LusztigAlgebraB.weightSpace C ν,
                p • IntegrableModule.RootForm.vector C _ = x.1 →
                  (K lam).wt b = lam - ν.sum fun i k => k • α i) ∧
                ∀ i, (∃ y : IntegrableModule.RootForm.crystalLattice C _,
                      y.1 = IntegrableModule.RootForm.kashiwaraE C _ i x.1 ∧
                        ((K lam).e i b).elim 0 Subtype.val = Submodule.Quotient.mk y) ∧
                  ∃ y : IntegrableModule.RootForm.crystalLattice C _,
                    y.1 = IntegrableModule.RootForm.kashiwaraF C _ i x.1 ∧
                      ((K lam).f i b).elim 0 Subtype.val = Submodule.Quotient.mk y) ∧
            (K lam).IsNormal ∧
            (∃ y : IntegrableModule.RootForm.crystalLattice C _,
              y.1 = IntegrableModule.RootForm.vector C _ ∧
                (u lam).1 = Submodule.Quotient.mk y) ∧
            (K lam).IsHighestWeight lam (u lam) ∧
            (∀ b, (K lam).wt b = lam → b = u lam) ∧
            ∀ b, (∀ i, (K lam).e i b = none) → b = u lam) ∧
          (∀ lam mu : P, (∀ i, 0 ≤ h i lam) → (∀ i, 0 ≤ h i mu) →
            ∃ ψ : ((K lam).tensor (K mu)).generatedBy (u lam, u mu) ≃
                IntegrableModule.RootForm.crystal C fun i => (h i (lam + mu)).toNat,
              (((K lam).tensor (K mu)).restrict
                (((K lam).tensor (K mu)).generatedBy (u lam, u mu))).IsIso (K (lam + mu)) ψ) ∧
          ∀ (B' : P → Type*) (K' : ∀ lam, AbstractCrystal α h (B' lam)) (b' : ∀ lam, B' lam),
            (∀ lam, (∀ i, 0 ≤ h i lam) →
              (K' lam).IsNormal ∧ (K' lam).IsHighestWeight lam (b' lam)) →
            (∀ lam mu, (∀ i, 0 ≤ h i lam) → (∀ i, 0 ≤ h i mu) →
              ∃ ψ : ((K' lam).tensor (K' mu)).generatedBy (b' lam, b' mu) ≃ B' (lam + mu),
                (((K' lam).tensor (K' mu)).restrict
                  (((K' lam).tensor (K' mu)).generatedBy (b' lam, b' mu))).IsIso
                    (K' (lam + mu)) ψ) →
            ∀ lam, (∀ i, 0 ≤ h i lam) →
              ∃ ψ : B' lam ≃ IntegrableModule.RootForm.crystal C fun i => (h i lam).toNat,
                (K' lam).IsIso (K lam) ψ ∧ ψ (b' lam) = u lam := by
  obtain ⟨⟨Kinf, hupinf, hindinf, uinf, huinf, hwtinf, hgeninf⟩, K, u, hK, hclosed, hjoseph⟩ :=
    crystalBasis_abstractCrystal_of_loopInv hloop hinf α h hC hα hω
  refine ⟨?_, ?_⟩
  · -- the crystal `B(∞)`
    have hiso := AbstractCrystal.isIso_ofEquiv Kinf (LusztigAlgebraB.crystalEquiv C)
    refine ⟨Kinf.ofEquiv (LusztigAlgebraB.crystalEquiv C), hiso.symm.isUpperNormal hupinf,
      fun b x hxb => ?_, (LusztigAlgebraB.crystalEquiv C).symm uinf, ?_, ?_, ?_⟩
    · have hxb' : (Submodule.Quotient.mk (x : LusztigAlgebraB C) :
          LusztigAlgebraB C ⧸ (RatFunc.X : RatFunc ℚ) • LusztigAlgebraB.crystalLattice C) =
          (LusztigAlgebraB.crystalEquiv C b).1 := by
        rw [LusztigAlgebraB.crystalEquiv_apply, ← hxb, Crystal.toAmbient_mk]
      obtain ⟨hwt, hop⟩ := hindinf (LusztigAlgebraB.crystalEquiv C b) x x.2 hxb'
      refine ⟨hwt, fun i => ⟨?_, ?_⟩⟩
      · obtain ⟨y, hy, hy'⟩ := Crystal.exists_eq_mk_of_mk_eq_toAmbient
          ((hop i).1.symm.trans (Crystal.toAmbient_elim_map_symm (LusztigAlgebraB.crystalEquiv C)
            (LusztigAlgebraB.crystalEquiv_apply C) _).symm)
        exact ⟨y, hy, hy'⟩
      · obtain ⟨y, hy, hy'⟩ := Crystal.exists_eq_mk_of_mk_eq_toAmbient
          ((hop i).2.symm.trans (Crystal.toAmbient_elim_map_symm (LusztigAlgebraB.crystalEquiv C)
            (LusztigAlgebraB.crystalEquiv_apply C) _).symm)
        exact ⟨y, hy, hy'⟩
    · refine Crystal.exists_eq_mk_of_mk_eq_toAmbient ?_
      rw [← LusztigAlgebraB.crystalEquiv_apply, Equiv.apply_symm_apply]
      exact huinf.symm
    · change Kinf.wt (LusztigAlgebraB.crystalEquiv C ((LusztigAlgebraB.crystalEquiv C).symm uinf)) = 0
      rw [Equiv.apply_symm_apply]
      exact hwtinf
    · rw [Set.eq_univ_iff_forall]
      intro b
      refine (hiso.mem_generatedBy_iff _ b).1 ?_
      rw [Equiv.apply_symm_apply, hgeninf]
      exact Set.mem_univ _
  · -- the crystals `B(λ)`
    have hiso : ∀ lam : P, ((K lam).ofEquiv (IntegrableModule.RootForm.crystalEquiv C _)).IsIso (K lam)
        (IntegrableModule.RootForm.crystalEquiv C fun i => (h i lam).toNat) := fun lam =>
      AbstractCrystal.isIso_ofEquiv (K lam) (IntegrableModule.RootForm.crystalEquiv C _)
    refine ⟨fun lam => (K lam).ofEquiv (IntegrableModule.RootForm.crystalEquiv C _),
      fun lam => (IntegrableModule.RootForm.crystalEquiv C _).symm (u lam), fun lam hlam => ?_,
      fun lam mu hlam hmu => ?_, fun B' K' b' hK' hKc' lam hlam => ?_⟩
    · obtain ⟨hind, hnorm, hu, hhw, hwtu, heu⟩ := hK lam hlam
      refine ⟨fun b x hxb => ?_, (hiso lam).symm.isNormal hnorm, ?_,
        (hiso lam).symm.isHighestWeight hhw, fun b hb => ?_, fun b hb => ?_⟩
      · have hxb' : (Submodule.Quotient.mk (x : IntegrableModule.RootForm C _) :
            IntegrableModule.RootForm C _ ⧸ (RatFunc.X : RatFunc ℚ) • IntegrableModule.RootForm.crystalLattice C _) =
            (IntegrableModule.RootForm.crystalEquiv C _ b).1 := by
          rw [IntegrableModule.RootForm.crystalEquiv_apply, ← hxb, Crystal.toAmbient_mk]
        obtain ⟨hwt, hop⟩ := hind (IntegrableModule.RootForm.crystalEquiv C _ b) x x.2 hxb'
        refine ⟨hwt, fun i => ⟨?_, ?_⟩⟩
        · obtain ⟨y, hy, hy'⟩ := Crystal.exists_eq_mk_of_mk_eq_toAmbient
            ((hop i).1.symm.trans (Crystal.toAmbient_elim_map_symm
              (IntegrableModule.RootForm.crystalEquiv C _) (IntegrableModule.RootForm.crystalEquiv_apply C _)
              _).symm)
          exact ⟨y, hy, hy'⟩
        · obtain ⟨y, hy, hy'⟩ := Crystal.exists_eq_mk_of_mk_eq_toAmbient
            ((hop i).2.symm.trans (Crystal.toAmbient_elim_map_symm
              (IntegrableModule.RootForm.crystalEquiv C _) (IntegrableModule.RootForm.crystalEquiv_apply C _)
              _).symm)
          exact ⟨y, hy, hy'⟩
      · refine Crystal.exists_eq_mk_of_mk_eq_toAmbient ?_
        rw [← IntegrableModule.RootForm.crystalEquiv_apply, Equiv.apply_symm_apply]
        exact hu.symm
      · exact (Equiv.eq_symm_apply _).2 (hwtu _ hb)
      · refine (Equiv.eq_symm_apply _).2 (heu _ fun i => ?_)
        exact Option.map_eq_none_iff.1 (hb i)
    · refine (hiso lam).exists_isIso_restrict_tensor_generatedBy (hiso mu) (hiso (lam + mu)) _ _ ?_
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      exact hclosed lam mu hlam hmu
    · obtain ⟨ψ, hψ, hψb⟩ := hjoseph B' K' b' hK' hKc' lam hlam
      refine ⟨ψ.trans (IntegrableModule.RootForm.crystalEquiv C _).symm, hψ.trans (hiso lam).symm, ?_⟩
      rw [Equiv.trans_apply, hψb]

end QuantumGroup
