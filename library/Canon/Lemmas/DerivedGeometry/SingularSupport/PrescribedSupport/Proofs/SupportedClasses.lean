import Canon.Bridge.Proofs.DerivedGeometry.ModuleTStructure
import Canon.Lemmas.DerivedGeometry.SingularSupport.CoherentClosure
import Canon.Lemmas.DerivedGeometry.SingularSupport.PrescribedSupport.KilledClasses
import Canon.Lemmas.DerivedGeometry.SingularSupport.PrescribedSupport.Proofs.ValueClasses
import Canon.Lemmas.DerivedGeometry.SingularSupport.PrescribedSupport.SupportedAlong

/-!
# Supported objects as those whose maps from coherent modules factor

Let `j` be a fully faithful map of the coherent modules into a quasicategory whose homotopy
category is triangulated, in which a cone of a map between images is an image.  An object has
singular support in a conic closed `N` exactly when every map to it from the image of a coherent
module factors through the image of a coherent module with singular support in `N`.  One way, a
power of each function vanishing on `N` kills the middle module; the other way, one cones off
powers of finitely many equations of `N`.  In particular a coherent module is supported in `N`
exactly when its singular support lies there.

## Main results

* `DerivedGeometry.exists_eq_coherentVertex`: the vertices of the coherent modules.
* `DerivedGeometry.mem_supportedObjects_iff`: the condition on classes.
* `DerivedGeometry.mem_supportedObjects_iff_factors`: the criterion.
* `DerivedGeometry.coherentVertex_mem_supportedCoherentObjects_iff`: coherent modules.
-/

universe u

open CategoryTheory Opposite Simplicial Limits Pretriangulated SSet InfinityCat
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

noncomputable section

namespace DerivedGeometry

open DGModule (homClass homCycleOfHom homCycles homComp homId homHomology)

variable {k : Type u} [Field k] [CharZero k] {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}

omit [CharZero k] in
/-- A vertex of the coherent modules is a coherent semifree module. -/
theorem exists_eq_coherentVertex (x : (coherentModules R : SSet.{u + 1}) _⦋0⦌) :
    ∃ (P : SemifreeModule R.1.obj) (hP : P.toDGModule.IsCoherent), x = coherentVertex P hP := by
  obtain ⟨P, hP⟩ := exists_eq_moduleObject x.1
  have h : ∀ a, ((tupleOf ((moduleCategoryIncl R).app _ x.1)).obj a).toDGModule.IsCoherent :=
    coherentModules_vertex_mem x
  rw [tupleOf_moduleCategoryIncl R x.1] at h
  have hc : (moduleOf R x.1).toDGModule.IsCoherent := h (⟨0, Nat.one_pos⟩ : Fin 1)
  rw [hP, moduleOf_moduleObject] at hc
  exact ⟨P, hc, Subtype.ext hP⟩

omit [CharZero k] in
/-- Powers of functions of weight `p`. -/
theorem DG.pow_mem_degreePart {R : CommDGAlgCat.{u} k} [Fact (IsSemifree R)] {p : ℕ}
    {f : DG.SingularityRing R} (hf : f ∈ DG.degreePart R p) (e : ℕ) :
    f ^ e ∈ DG.degreePart R (p * e) := by
  rw [DG.degreePart, pow_mul]
  exact Submodule.pow_mem_pow _ hf e

variable {C : SSet.{u + 1}} [Quasicategory C] [Quasicategory (coherentModules R : SSet.{u + 1})]
  {j : coherentModules R ⟶ C} (hff : SSet.Quasicategory.IsFullyFaithful j)
  {Ψ : C ⟶ moduleCategory R}
  (hψ : AreNaturallyEquivalent (j ≫ Ψ) (coherentModulesIncl R))
  [Preadditive (hoFunctor.obj C)] {P K : SemifreeModule R.1.obj}
  (hP : P.toDGModule.IsCoherent) (hK : K.toDGModule.IsCoherent)

include hff hψ

/-- The condition on classes: a function kills a map when its operator composed with the map is
zero. -/
theorem mem_supportedObjects_iff {N : Set (PrimeSpectrum (DG.SingularityRing R.1))} (F : C _⦋0⦌) :
    F ∈ supportedAlong j N ↔ ∀ (p : ℕ) (f : DG.SingularityRing R.1),
      f ∈ DG.degreePart R.1 p → f ∈ PrimeSpectrum.vanishingIdeal N →
      ∀ (P : SemifreeModule R.1.obj) (hP : P.toDGModule.IsCoherent)
        (y : (hoObj (j.app _ (coherentVertex P hP)) : hoFunctor.obj C) ⟶ hoObj F),
        ∃ (e : ℕ) (g : homCycles (P.shift (-(2 * ((p * e : ℕ) : ℤ)))).toDGModule P.toDGModule 0),
          homClass g = supportOperator P ((p * e : ℕ) : ℤ) (f ^ e) ∧
            valueClass j (SemifreeModule.isCoherent_shift hP _) hP g ≫ y = 0 := by
  have h0 {q : ℕ} {P : SemifreeModule R.1.obj} (hP : P.toDGModule.IsCoherent)
      (y : (hoObj (j.app _ (coherentVertex P hP)) : hoFunctor.obj C) ⟶ hoObj F)
      {g₀ : homCycles (P.shift (-(2 * (q : ℤ)))).toDGModule P.toDGModule 0}
      (hg₀ : homClass g₀ = supportOperator P (q : ℤ) 0) :
      valueClass j (SemifreeModule.isCoherent_shift hP _) hP g₀ ≫ y = 0 :=
    (congrArg (· ≫ y) ((valueClass_eq_zero_iff _ hP hψ hff).2
      (hg₀.trans (supportOperator_zero P _)))).trans zero_comp
  refine ⟨fun hF p f hf hN P hP y => ?_, fun hF p f hf hN P x hx y => ?_⟩
  · obtain ⟨e, x', φ, φ₀, ⟨g, hg, hφ⟩, ⟨g₀, hg₀, hφ₀⟩, h⟩ :=
      hF p f hf hN P (coherentVertex P hP) rfl y
    obtain rfl : x' = coherentVertex _ (SemifreeModule.isCoherent_shift hP _) := by
      refine Subtype.ext ((congrArg Subtype.val φ.src_eq).symm.trans ?_)
      exact (congrArg ((moduleCategory R).δ 1) hφ).trans (chainMapEdge (R := R) g).src_eq
    obtain rfl : φ = coherentEdge (x := coherentVertex _ (SemifreeModule.isCoherent_shift hP _))
        (y := coherentVertex P hP) (chainMapEdge (R := R) g) :=
      SSet.Edge.ext (Subtype.ext hφ)
    obtain rfl : φ₀ = coherentEdge (x := coherentVertex _ (SemifreeModule.isCoherent_shift hP _))
        (y := coherentVertex P hP) (chainMapEdge (R := R) g₀) :=
      SSet.Edge.ext (Subtype.ext hφ₀)
    exact ⟨e, g, hg, h.trans (h0 hP y hg₀)⟩
  · obtain ⟨Q, hQ, rfl⟩ := exists_eq_coherentVertex x
    obtain rfl : Q = P := by
      have h := congrArg (moduleOf R) hx
      rwa [moduleOf_moduleObject, show (coherentVertex Q hQ).1 = moduleObject R Q from rfl,
        moduleOf_moduleObject] at h
    obtain ⟨e, g, hg, h⟩ := hF p f hf hN Q hQ y
    have hg₀ := (QuotientAddGroup.mk_zero _).trans (supportOperator_zero Q ((p * e : ℕ) : ℤ)).symm
    exact ⟨e, coherentVertex _ (SemifreeModule.isCoherent_shift hQ _),
      coherentEdge (chainMapEdge (R := R) g), coherentEdge (chainMapEdge (R := R) 0),
      ⟨g, hg, rfl⟩, ⟨0, hg₀, rfl⟩, h.trans (h0 hQ y hg₀).symm⟩

/-- An operator composed with a map to a module killed by the function is zero. -/
theorem valueClass_supportOperator_comp_eq_zero {q : ℕ} {f : DG.SingularityRing R.1}
    (hf : f ∈ DG.degreePart R.1 q)
    (h0 : f • DirectSum.of (fun m => homHomology K.toDGModule K.toDGModule m) 0
      (homId K.toDGModule) = 0)
    {g : homCycles (P.shift (-(2 * (q : ℤ)))).toDGModule P.toDGModule 0}
    (hg : homClass g = supportOperator P (q : ℤ) f)
    (a : (hoObj (j.app _ (coherentVertex P hP)) : hoFunctor.obj C) ⟶
      hoObj (j.app _ (coherentVertex K hK))) :
    valueClass j (SemifreeModule.isCoherent_shift hP _) hP g ≫ a = 0 := by
  obtain ⟨c, rfl⟩ := exists_valueClass_eq j hP hK hff a
  refine (valueClass_comp j _ hP hK g c).trans ((valueClass_eq_zero_iff _ hK hψ hff).2 ?_)
  refine (DGModule.homComp_homClass (add_zero 0) c g).symm.trans ?_
  rw [hg]
  exact (DG.homComp_supportOperator_eq_zero_iff hf _).2
    (DG.smul_eq_zero_of_smul_id_eq_zero_right h0 _)

variable [HasShift (hoFunctor.obj C) ℤ] [HasZeroObject (hoFunctor.obj C)]
  [∀ n : ℤ, (shiftFunctor (hoFunctor.obj C) n).Additive] [Pretriangulated (hoFunctor.obj C)]
  (hcone : ∀ T ∈ distTriang (hoFunctor.obj C),
    (∃ x, Nonempty (hoObj (j.app _ x) ≅ T.obj₁)) → (∃ x, Nonempty (hoObj (j.app _ x) ≅ T.obj₂)) →
      ∃ x, Nonempty (hoObj (j.app _ x) ≅ T.obj₃))

include hcone

set_option maxHeartbeats 400000 in
/-- A map killed by a power of a function extends to a module killed by a further power. -/
theorem exists_supported_extension {q : ℕ} {f : DG.SingularityRing R.1} (hf : f ∈ DG.degreePart R.1 q)
    [IsNoetherianRing (CommDGAlgCat.zeroHomology R.1)] {F : C _⦋0⦌}
    (y : (hoObj (j.app _ (coherentVertex P hP)) : hoFunctor.obj C) ⟶ hoObj F)
    {g : homCycles (P.shift (-(2 * (q : ℤ)))).toDGModule P.toDGModule 0}
    (hg : homClass g = supportOperator P (q : ℤ) f)
    (h0 : valueClass j (SemifreeModule.isCoherent_shift hP _) hP g ≫ y = 0) :
    ∃ (K : SemifreeModule R.1.obj) (hK : K.toDGModule.IsCoherent)
      (a : (hoObj (j.app _ (coherentVertex P hP)) : hoFunctor.obj C) ⟶
        hoObj (j.app _ (coherentVertex K hK))) (b : _ ⟶ hoObj F),
      a ≫ b = y ∧
      f ^ 2 • DirectSum.of (fun m => homHomology K.toDGModule K.toDGModule m) 0
        (homId K.toDGModule) = 0 ∧
      ∀ s : DG.SingularityRing R.1,
        s • DirectSum.of (fun m => homHomology P.toDGModule P.toDGModule m) 0
          (homId P.toDGModule) = 0 →
        s ^ 2 • DirectSum.of (fun m => homHomology K.toDGModule K.toDGModule m) 0
          (homId K.toDGModule) = 0 := by
  obtain ⟨K, i, -, hext, hsq, hs, hcoh⟩ := DG.exists_killedCone hf P
  have hK := hcoh hP
  obtain ⟨i, rfl⟩ := QuotientAddGroup.mk_surjective i
  obtain ⟨X, m₂, m₃, hT⟩ := distinguished_cocone_triangle
    (valueClass j (SemifreeModule.isCoherent_shift hP _) hP g :
      (hoObj (j.app _ (coherentVertex _ (SemifreeModule.isCoherent_shift hP _))) :
        hoFunctor.obj C) ⟶ hoObj (j.app _ (coherentVertex P hP)))
  obtain ⟨w, ⟨ι⟩⟩ := hcone _ hT ⟨_, ⟨Iso.refl _⟩⟩ ⟨_, ⟨Iso.refl _⟩⟩
  obtain ⟨W, hW, rfl⟩ := exists_eq_coherentVertex w
  obtain ⟨c, hc⟩ := exists_valueClass_eq j hP hW hff (m₂ ≫ ι.inv)
  obtain ⟨u', hu'⟩ := hext W (homClass c) (by
    rw [← DG.homComp_supportOperator_eq_zero_iff hf, ← hg, DGModule.homComp_homClass,
      ← valueClass_eq_zero_iff (SemifreeModule.isCoherent_shift hP _) hW hψ hff]
    refine (valueClass_comp j (SemifreeModule.isCoherent_shift hP _) hP hW g c).symm.trans ?_
    rw [hc]
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ ι.inv) (comp_distTriang_mor_zero₁₂ _ hT)).trans zero_comp))
  obtain ⟨c', rfl⟩ := QuotientAddGroup.mk_surjective u'
  obtain ⟨b, hb⟩ := Triangle.yoneda_exact₂ _ hT y h0
  refine ⟨K, hK, valueClass j hP hK i, valueClass j hK hW c' ≫ ι.hom ≫ b, ?_, hsq, hs⟩
  rw [← Category.assoc]
  refine (congrArg (· ≫ ι.hom ≫ b) ((valueClass_comp j hP hK hW i c').trans
    (((valueClass_eq_iff hP hW hψ).2
      ((DGModule.homComp_homClass (add_zero 0) c' i).symm.trans hu')).trans hc))).trans ?_
  exact (Category.assoc _ _ _).trans ((congrArg (m₂ ≫ ·) (ι.inv_hom_id_assoc b)).trans hb.symm)

/-- **The criterion.** -/
theorem mem_supportedObjects_iff_factors {N : Set (PrimeSpectrum (DG.SingularityRing R.1))}
    (hN : DG.IsConicClosed N) [IsNoetherianRing (DG.SingularityRing R.1)]
    [IsNoetherianRing (CommDGAlgCat.zeroHomology R.1)] (F : C _⦋0⦌) :
    F ∈ supportedAlong j N ↔ ∀ (P : SemifreeModule R.1.obj) (hP : P.toDGModule.IsCoherent)
      (y : (hoObj (j.app _ (coherentVertex P hP)) : hoFunctor.obj C) ⟶ hoObj F),
      ∃ (K : SemifreeModule R.1.obj) (hK : K.toDGModule.IsCoherent)
        (a : (hoObj (j.app _ (coherentVertex P hP)) : hoFunctor.obj C) ⟶
          hoObj (j.app _ (coherentVertex K hK))) (b : _ ⟶ hoObj F),
        DG.mapSupport K ⊆ N ∧ a ≫ b = y := by
  classical
  rw [mem_supportedObjects_iff hff hψ]
  refine ⟨fun hF P hP y => ?_, fun hF p f hf hfN P hP y => ?_⟩
  · obtain ⟨T, hT, hsupp⟩ := hN.exists_finite_equations
    suffices ∀ T' ⊆ T, ∃ (K : SemifreeModule R.1.obj) (hK : K.toDGModule.IsCoherent)
        (a : (hoObj (j.app _ (coherentVertex P hP)) : hoFunctor.obj C) ⟶
          hoObj (j.app _ (coherentVertex K hK))) (b : _ ⟶ hoObj F), a ≫ b = y ∧
        ∀ t ∈ T', ∃ e : ℕ, t.2 ^ e • DirectSum.of
          (fun m => homHomology K.toDGModule K.toDGModule m) 0 (homId K.toDGModule) = 0 by
      obtain ⟨K, hK, a, b, hab, hkill⟩ := this T subset_rfl
      exact ⟨K, hK, a, b, hsupp K hkill, hab⟩
    intro T'
    induction T' using Finset.induction_on with
    | empty => exact fun _ => ⟨P, hP, 𝟙 _, y, Category.id_comp _, by simp⟩
    | insert t T' _ ih =>
      intro hsub
      obtain ⟨K, hK, a, b, hab, hkill⟩ := ih fun s hs => hsub (Finset.mem_insert_of_mem hs)
      obtain ⟨ht, htN⟩ := hT t (hsub (Finset.mem_insert_self t T'))
      obtain ⟨e, g, hg, h0⟩ := hF t.1 t.2 ht htN K hK b
      obtain ⟨K', hK', a', b', hab', hsq, hsq'⟩ :=
        exists_supported_extension hff hψ hK hcone (DG.pow_mem_degreePart ht e) b hg h0
      refine ⟨K', hK', a ≫ a', b', (Category.assoc _ _ _).trans
        ((congrArg (a ≫ ·) hab').trans hab), fun s hs => ?_⟩
      obtain rfl | hs := Finset.mem_insert.1 hs
      · exact ⟨e * 2, by rw [pow_mul]; exact hsq⟩
      · obtain ⟨e', he'⟩ := hkill s hs
        exact ⟨e' * 2, by rw [pow_mul]; exact hsq' _ he'⟩
  · obtain ⟨K, hK, a, b, hsub, rfl⟩ := hF P hP y
    obtain ⟨e, he⟩ := (DG.mapSupport_subset_iff hN hK).1 hsub p f hf hfN
    obtain ⟨g, hg⟩ := QuotientAddGroup.mk_surjective
      (supportOperator P ((p * e : ℕ) : ℤ) (f ^ e))
    refine ⟨e, g, hg, (Category.assoc _ _ _).symm.trans ?_⟩
    rw [valueClass_supportOperator_comp_eq_zero hff hψ hP hK (DG.pow_mem_degreePart hf e) he hg a,
      zero_comp]

/-- A coherent module is supported in `N` exactly when its singular support lies there. -/
theorem coherentVertex_mem_supportedCoherentObjects_iff
    {N : Set (PrimeSpectrum (DG.SingularityRing R.1))} (hN : DG.IsConicClosed N)
    [IsNoetherianRing (DG.SingularityRing R.1)]
    [IsNoetherianRing (CommDGAlgCat.zeroHomology R.1)] :
    coherentVertex P hP ∈ supportedCoherentAlong j N ↔ DG.mapSupport P ⊆ N := by
  refine (mem_supportedObjects_iff_factors hff hψ hcone hN _).trans
    ⟨fun h => ?_, fun h Q hQ y => ⟨P, hP, y, 𝟙 _, h, Category.comp_id _⟩⟩
  obtain ⟨K, hK, a, b, hsub, hab⟩ := h P hP (𝟙 _)
  obtain ⟨c, rfl⟩ := exists_valueClass_eq j hP hK hff a
  obtain ⟨d, rfl⟩ := exists_valueClass_eq j hK hP hff b
  refine (DG.mapSupport_subset_of_retract (add_zero 0) (homClass c) (homClass d) ?_).trans hsub
  refine (DGModule.homComp_homClass _ _ _).trans (((valueClass_eq_iff hP hP hψ).1
    ((valueClass_comp j hP hK hP c d).symm.trans (hab.trans (valueClass_id j hP).symm))).trans ?_)
  exact congrArg homClass (Subtype.ext (AddMonoidHom.ext fun _ => rfl))

end DerivedGeometry

end
