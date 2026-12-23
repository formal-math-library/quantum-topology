import Canon.Lemmas.DerivedGeometry.EtaleLift.BaseChangeLocal
import Canon.Lemmas.DerivedGeometry.EtaleLift.LiftZeroHomology
import Canon.Lemmas.DerivedGeometry.EtaleLift.ModelComparison
import Canon.Lemmas.DerivedGeometry.EtaleLift.PathIntegral
import Canon.Lemmas.DerivedGeometry.EtaleLift.SmoothModel
import Canon.Lemmas.DerivedGeometry.EtaleLift.SmoothTests

/-!
# Extensions with null tests that are smooth on `H₀` are flat

Where the extension is standard smooth on `H₀`, it maps to the standard smooth model and back by
obstruction lifting.  The composite on the model is the identity on homology as the model is flat
over the base, and the composite on the localisation is, as it is homotopic to the identity on
the extension.  So both have the homology of the model, and flatness is local on `H₀`.

## Main results

* `CommDGAlgCat.homologyModuleMap_eq_of_homotopy`: homotopic maps agree on homology.
* `DerivedGeometry.CellExtension.isHomologyBaseChange_comp_of_nullTests`: the local statement.
* `DerivedGeometry.CellExtension.isFlatMap_of_nullTests_of_smooth`: flatness.
-/

universe u

open CategoryTheory DerivedGeometry

namespace CommDGAlgCat

variable {k : Type u} [CommRing k] [Algebra ℚ k] {A B : CommDGAlgCat.{u} k}

/-- Homotopic maps agree on homology. -/
theorem homologyModuleMap_eq_of_homotopy {F₀ F₁ : A ⟶ B} (H : A ⟶ PathForms.obj B)
    (h₀ : H ≫ PathForms.eval B 0 = F₀) (h₁ : H ≫ PathForms.eval B 1 = F₁) (q : ℤ)
    (x : A.homologyModule q) : homologyModuleMap F₀ q x = homologyModuleMap F₁ q x := by
  obtain ⟨z, rfl⟩ := toHomologyModule_surjective q x
  subst h₀ h₁
  rw [homologyModuleMap_toHomologyModule, homologyModuleMap_toHomologyModule, eq_comm,
    ← sub_eq_zero, ← map_sub, toHomologyModule_eq_zero_iff]
  refine ⟨PathForms.integral B (H.hom.toAlgHom z.1),
    PathForms.integral_mem (H.hom.map_mem z.2.1), ?_⟩
  have h := PathForms.integral_d (H.hom.toAlgHom z.1)
  rw [← H.hom.map_d, z.2.2, map_zero, map_zero, eq_comm, sub_eq_zero] at h
  exact h.symm

omit [Algebra ℚ k] in
/-- A map with a left inverse over a base over which it is flat, and a right inverse over an
algebra over which its target is flat, is bijective on homology. -/
theorem bijective_homologyModuleMap_of_inverse {R S M C : CommDGAlgCat.{u} k} {ψ : R ⟶ M}
    {L : S ⟶ C} (m : M ⟶ C) (g : C ⟶ M) (hψ : IsHomologyBaseChange ψ)
    (hL : IsHomologyBaseChange L) (hψu : ψ ≫ m ≫ g = ψ)
    (h₁ : ∀ c, homologyZeroMap g (homologyZeroMap m c) = c)
    (h₂ : ∀ c, homologyZeroMap m (homologyZeroMap g c) = c) (q : ℤ)
    (hv : ∀ y, homologyModuleMap (L ≫ g ≫ m) q y = homologyModuleMap L q y) :
    Function.Bijective (homologyModuleMap m q) := by
  have hu : ∀ x, homologyModuleMap g q (homologyModuleMap m q x) = x := fun x => by
    refine Eq.trans ?_ ((hψ q).eq_self_of_apply (σ := homologyZeroMap (m ≫ g))
      (u := homologyModuleMap (m ≫ g) q) (fun c => ?_) (fun y => ?_) x)
    · obtain ⟨x, rfl⟩ := toHomologyModule_surjective q x
      rfl
    · rw [homologyZeroMap_comp, RingHom.comp_apply, h₁]
    · obtain ⟨y, rfl⟩ := toHomologyModule_surjective q y
      rw [homologyModuleMap_toHomologyModule, homologyModuleMap_toHomologyModule]
      refine congrArg (toHomologyModule M q) (Subtype.ext ?_)
      exact congrArg (fun G : R ⟶ M => G.hom.toAlgHom y.1) hψu
  have hw : ∀ x, homologyModuleMap m q (homologyModuleMap g q x) = x := fun x => by
    refine Eq.trans ?_ ((hL q).eq_self_of_apply (σ := homologyZeroMap (g ≫ m))
      (u := homologyModuleMap (g ≫ m) q) (fun c => ?_) (fun y => ?_) x)
    · obtain ⟨x, rfl⟩ := toHomologyModule_surjective q x
      rfl
    · rw [homologyZeroMap_comp, RingHom.comp_apply, h₂]
    · refine Eq.trans ?_ (hv y)
      obtain ⟨y, rfl⟩ := toHomologyModule_surjective q y
      rfl
  exact ⟨Function.LeftInverse.injective hu, fun x => ⟨_, hw x⟩⟩

omit [Algebra ℚ k] in
/-- `mapZeroHomology` and `homologyZeroMap` agree under the comparison of the two readings. -/
theorem homologyZeroMap_zeroHomologyEquiv {eA : A.zeroHomology ≃+* A.homologyZero}
    {eB : B.zeroHomology ≃+* B.homologyZero}
    (heA : ∀ z, eA (A.toZeroHomology z) = zeroCycleClass A z)
    (heB : ∀ z, eB (B.toZeroHomology z) = zeroCycleClass B z) (f : A ⟶ B) (t : A.zeroHomology) :
    homologyZeroMap f (eA t) = eB (mapZeroHomology f t) := by
  obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective (I := A.zeroBoundaries) t
  exact (congrArg (homologyZeroMap f) (heA z)).trans
    ((homologyZeroMap_zeroCycleClass f z).trans (heB (zeroCyclesMap f z)).symm)

end CommDGAlgCat

namespace DerivedGeometry.CellExtension

open CommDGAlgCat

attribute [local instance] CellExtension.order

variable {k : Type u} [CommRing k] [Algebra ℚ k] {R : CommDGAlgCat.{u} k} {E : CellExtension R}
  (GA : FreeGenerators E.total) {C : CommDGAlgCat.{u} k} {L : E.total ⟶ C} {n : ℕ}
  {f : Fin n → MvPolynomial (Fin n) (zeroCycles E.total)}

/-- Where it is standard smooth on `H₀`, an extension with null tests has the homology of the
standard smooth model. -/
theorem isHomologyBaseChange_comp_of_nullTests (P : SquareExtension L f) (hR : IsSemifree R)
    (hL : IsHomologyBaseChange L) (hs : (homologyZeroMap (E.incl ≫ L)).IsStandardSmooth)
    (hT : ∀ j : ℕ, 1 ≤ j → NullTests E.incl GA.classZero j) :
    IsHomologyBaseChange (E.incl ≫ L) := by
  obtain ⟨GR⟩ := FreeGenerators.nonempty_of_isSemifree hR
  have hneg : ∀ i : ℤ, i < 0 → ∀ a ∈ R.obj.deg i, a = 0 := fun i hi a ha => GR.eq_zero_of_neg hi ha
  have hB := CellExtension.isSemifree_total E hR
  have hC := P.isSemifree hB
  obtain ⟨d, n', f', M, F, e, he, hM, Q, -, -⟩ :=
    exists_standard_smooth_model (A := R) (B₀ := C.homologyZero) (homologyZeroMap (E.incl ≫ L)) hs
  obtain ⟨m, hm, hm₀⟩ := exists_map_of_zeroCycleClass hR Q (E.incl ≫ L) e he
  obtain ⟨GS⟩ := FreeGenerators.nonempty_of_isSemifree
    (Q.isSemifree (isSemifree_adjoinVariables hR d))
  obtain ⟨GC⟩ := FreeGenerators.nonempty_of_isSemifree hC
  obtain ⟨eM, heM⟩ := exists_zeroHomologyEquiv M
  obtain ⟨eB, heB⟩ := exists_zeroHomologyEquiv E.total
  obtain ⟨eC, heC⟩ := exists_zeroHomologyEquiv C
  set ψ := toAdjoinVariables R (Fin d) ≫ F
  have hm₀' : Function.Bijective (mapZeroHomology m) := by
    rw [show (⇑(mapZeroHomology m) : M.zeroHomology → C.zeroHomology) =
        eC.symm ∘ homologyZeroMap m ∘ eM from funext fun t => by
      rw [Function.comp_apply, Function.comp_apply, homologyZeroMap_zeroHomologyEquiv heM heC,
        RingEquiv.symm_apply_apply]]
    exact eC.symm.bijective.comp (hm₀.comp eM.bijective)
  let Ψ : E.total.zeroHomology →ₐ[k] M.zeroHomology :=
    (AlgEquiv.ofBijective (mapZeroHomology m) hm₀').symm.toAlgHom.comp (mapZeroHomology L)
  have hΨ : ∀ t, mapZeroHomology m (Ψ t) = mapZeroHomology L t := fun t =>
    (AlgEquiv.ofBijective (mapZeroHomology m) hm₀').apply_symm_apply _
  -- the map back
  obtain ⟨g₀, hg₀, hg₀'⟩ := exists_lift_zeroHomology GA GS hneg ψ Ψ (AlgHom.ext fun r => by
    refine hm₀'.1 ((hΨ _).trans ?_)
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective (I := R.zeroBoundaries) r
    exact congrArg C.toZeroHomology (Subtype.ext
      (congrArg (fun G : R ⟶ C => G.hom.toAlgHom z.1) hm).symm)) fun j hj => hT j (by omega)
  have hmg₀ : ∀ z : zeroCycles E.total, homologyZeroMap m (zeroCycleClass M (zeroCyclesMap g₀ z)) =
      zeroCycleClass C (zeroCyclesMap L z) := fun z => by
    rw [← homologyZeroMap_zeroCycleClass g₀, ← homologyZeroMap_zeroCycleClass L, ← heB,
      homologyZeroMap_zeroHomologyEquiv heB heM, hg₀', homologyZeroMap_zeroHomologyEquiv heM heC,
      hΨ, ← homologyZeroMap_zeroHomologyEquiv heB heC]
  choose a ha using fun i => (hm₀.comp eM.bijective).2 (zeroCycleClass C (P.x i))
  choose b hb using fun i => zeroCycleClass_surjective (eM (a i))
  have hb' : ∀ i, homologyZeroMap m (zeroCycleClass M (b i)) = zeroCycleClass C (P.x i) := fun i =>
    (congrArg (homologyZeroMap m) (hb i)).trans (ha i)
  obtain ⟨g, hg, hgx⟩ := P.exists_map M g₀ b fun l => by
    have h₀ : zeroCycleClass M (MvPolynomial.eval₂ (zeroCyclesMap g₀).toRingHom b (f l)) = 0 := by
      refine hm₀.1 (Eq.trans ?_ (map_zero (homologyZeroMap m)).symm)
      show ((homologyZeroMap m).comp (zeroCycleClass M)) _ = 0
      rw [MvPolynomial.eval₂_comp_left,
        show ((homologyZeroMap m).comp (zeroCycleClass M)).comp (zeroCyclesMap g₀).toRingHom =
          (zeroCycleClass C).comp (zeroCyclesMap L).toRingHom from RingHom.ext hmg₀,
        show ⇑((homologyZeroMap m).comp (zeroCycleClass M)) ∘ b = ⇑(zeroCycleClass C) ∘ P.x from
          funext hb', ← MvPolynomial.eval₂_comp_left,
        (zeroCycleClass_eq_zero_iff _).2 ⟨(P.y l).1, by simp, P.d_y l⟩]
    obtain ⟨y, hy, hdy⟩ := (zeroCycleClass_eq_zero_iff _).1 h₀
    exact ⟨y, by simpa using hy, hdy⟩
  have hclass : ∀ (A : CommDGAlgCat.{u} k) (c : k),
      zeroCycleClass A (algebraMap k (zeroCycles A) c) = algebraMap k A.homologyZero c := fun A c =>
    Subtype.ext ((RingCon.mkₐ k A.obj.homologyIdeal.ringCon).commutes c)
  have hmg : ∀ c, homologyZeroMap m (homologyZeroMap g c) = c := fun c => by
    let φ₁ : zeroCycles C →ₐ[k] C.homologyZero :=
      { toRingHom := (zeroCycleClass C).comp
          ((zeroCyclesMap m).toRingHom.comp (zeroCyclesMap g).toRingHom)
        commutes' := fun r => by
          show zeroCycleClass C (zeroCyclesMap m (zeroCyclesMap g (algebraMap k _ r))) = _
          rw [AlgHom.commutes, AlgHom.commutes, hclass] }
    let φ₂ : zeroCycles C →ₐ[k] C.homologyZero :=
      { toRingHom := zeroCycleClass C, commutes' := fun r => hclass C r }
    obtain ⟨z, rfl⟩ := zeroCycleClass_surjective c
    refine AlgHom.congr_fun (P.zeroHomology_hom_ext hB hC (φ := φ₁) (φ' := φ₂) (fun w hw => ?_)
      (fun w hw => ?_) (fun w => ?_) fun i => ?_) z
    · obtain ⟨y, hy, hyw⟩ := hw
      refine (zeroCycleClass_eq_zero_iff _).2
        ⟨m.hom.toAlgHom (g.hom.toAlgHom y), by simpa using m.hom.map_mem (g.hom.map_mem hy), ?_⟩
      rw [← m.hom.map_d, ← g.hom.map_d, hyw]
      rfl
    · obtain ⟨y, hy, hyw⟩ := hw
      exact (zeroCycleClass_eq_zero_iff w).2 ⟨y, by simpa using hy, hyw⟩
    · show homologyZeroMap m (zeroCycleClass M (zeroCyclesMap g (zeroCyclesMap L w))) = _
      refine Eq.trans (congrArg (fun t => homologyZeroMap m (zeroCycleClass M t))
        (Subtype.ext ?_)) (hmg₀ w)
      exact congrArg (fun G : E.total ⟶ M => G.hom.toAlgHom w.1) hg
    · show homologyZeroMap m (zeroCycleClass M (zeroCyclesMap g (P.x i))) = _
      rw [hgx]
      exact hb' i
  have hψu : ψ ≫ m ≫ g = ψ := by
    rw [← Category.assoc, hm, Category.assoc, hg, hg₀]
  -- the composite on the localisation is homotopic to the identity on the extension
  obtain ⟨H, -, hH₀, hH₁⟩ := exists_homotopy_of_zeroHomology_eq GA GC hneg (g₀ ≫ m) L
    (by rw [← Category.assoc, hg₀, hm]) (AlgHom.ext fun t => by
      refine Eq.trans ?_ (hΨ t)
      rw [← hg₀']
      obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective (I := E.total.zeroBoundaries) t
      rfl) hT
  have hgm : L ≫ g ≫ m = g₀ ≫ m := by rw [← Category.assoc, hg]
  have hbij : ∀ q, Function.Bijective (homologyModuleMap m q) := fun q =>
    bijective_homologyModuleMap_of_inverse m g hM.2 hL hψu
      (fun c => hm₀.1 (hmg (homologyZeroMap m c))) hmg q fun y => by
        rw [hgm]
        exact homologyModuleMap_eq_of_homotopy H hH₀ hH₁ q y
  intro q
  rw [← hm]
  have : RingHomCompTriple (homologyZeroMap ψ) (homologyZeroMap m) (homologyZeroMap (ψ ≫ m)) :=
    ⟨(homologyZeroMap_comp ψ m).symm⟩
  have hcomp : (homologyModuleMap m q).comp (homologyModuleMap ψ q) =
      homologyModuleMap (ψ ≫ m) q :=
    LinearMap.ext fun x => by obtain ⟨x, rfl⟩ := toHomologyModule_surjective q x; rfl
  rw [← hcomp]
  exact (hM.2 q).comp (LinearMap.IsSemilinearBaseChange.of_bijective hm₀ (hbij q))

/-- A smooth map of rings is standard smooth on localisations of its target at functions that
generate the unit ideal. -/
theorem exists_away_isStandardSmooth {A B : Type u} [CommRing A] [CommRing B] {φ : A →+* B}
    (hφ : φ.Smooth) : ∃ s : Set B, Ideal.span s = ⊤ ∧ ∀ r : s,
      ∃ (T : Type u) (_ : CommRing T) (_ : Algebra B T), IsLocalization.Away r.1 T ∧
        (algebraMap B T).Etale ∧ ((algebraMap B T).comp φ).IsStandardSmooth := by
  obtain ⟨s, hspan, hstd⟩ := RingHom.Smooth.locally_isStandardSmooth hφ
  exact ⟨s, hspan, fun r => ⟨Localization.Away r.1, inferInstance, inferInstance, inferInstance,
    RingHom.etale_algebraMap.2 (Algebra.Etale.of_isLocalizationAway r.1), hstd r.1 r.2⟩⟩

/-- **Extensions with null tests of positive degree that are smooth on `H₀` are flat.** -/
theorem isFlatMap_of_nullTests_of_smooth (hR : IsSemifree R)
    (hs : (mapZeroHomology E.incl).toRingHom.Smooth)
    (hT : ∀ j : ℕ, 1 ≤ j → NullTests E.incl GA.classZero j) : IsFlatMap E.incl := by
  obtain ⟨eR, heR⟩ := exists_zeroHomologyEquiv R
  obtain ⟨eB, heB⟩ := exists_zeroHomologyEquiv E.total
  have hs' : (homologyZeroMap E.incl).Smooth := by
    rw [show homologyZeroMap E.incl = eB.toRingHom.comp
        ((mapZeroHomology E.incl).toRingHom.comp eR.symm.toRingHom) from RingHom.ext fun c => by
      obtain ⟨t, rfl⟩ := eR.surjective c
      exact (homologyZeroMap_zeroHomologyEquiv heR heB E.incl t).trans
        (congrArg eB (congrArg (mapZeroHomology E.incl) (eR.symm_apply_apply t).symm))]
    exact ((RingHom.Smooth.of_bijective (f := eR.symm.toRingHom) eR.symm.bijective).comp hs).comp
      (RingHom.Smooth.of_bijective (f := eB.toRingHom) eB.bijective)
  refine ⟨(show (homologyZeroMap E.incl).Flat by
    let _ := (homologyZeroMap E.incl).toAlgebra
    exact @Algebra.Smooth.flat R.homologyZero E.total.homologyZero _ _ _ hs'), fun q => ?_⟩
  obtain ⟨s, hspan, hs⟩ := exists_away_isStandardSmooth hs'
  choose T _ _ hloc hT' hstd using hs
  choose n f C L e he hL P using fun r : s =>
    exists_standard_model (algebraMap E.total.homologyZero (T r)) (hT' r)
  have hbc : ∀ r : s, IsHomologyBaseChange (E.incl ≫ L r) := fun r => by
    obtain ⟨P, -⟩ := P r
    refine isHomologyBaseChange_comp_of_nullTests GA P hR (hL r).2 ?_ hT
    rw [homologyZeroMap_comp, show homologyZeroMap (L r) =
        (e r).toRingHom.comp (algebraMap E.total.homologyZero (T r)) from
      RingHom.ext fun z => (he r z).symm, RingHom.comp_assoc]
    exact RingHom.isStandardSmooth_respectsIso.1 _ (e r) (hstd r)
  have htriple : ∀ r : s, RingHomCompTriple (homologyZeroMap E.incl) (homologyZeroMap (L r))
      (homologyZeroMap (E.incl ≫ L r)) := fun r => ⟨(homologyZeroMap_comp E.incl (L r)).symm⟩
  refine LinearMap.IsSemilinearBaseChange.of_localization_span (homologyModuleMap E.incl q) s
    hspan (fun r => (C r).homologyZero) (fun r => homologyZeroMap (L r))
    (fun r => homologyZeroMap (E.incl ≫ L r)) (fun r => ?_) (fun r => (C r).homologyModule q)
    (fun r => homologyModuleMap (L r) q) (fun r => (hL r).2 q) fun r => ?_
  · let _ := (homologyZeroMap (L r)).toAlgebra
    have := hloc r
    exact IsLocalization.isLocalization_of_algEquiv (Submonoid.powers r.1)
      (AlgEquiv.ofRingEquiv (f := e r) (he r))
  · rw [show (homologyModuleMap (L r) q).comp (homologyModuleMap E.incl q) =
        homologyModuleMap (E.incl ≫ L r) q from
      LinearMap.ext fun x => by obtain ⟨x, rfl⟩ := toHomologyModule_surjective q x; rfl]
    exact hbc r q

end DerivedGeometry.CellExtension
