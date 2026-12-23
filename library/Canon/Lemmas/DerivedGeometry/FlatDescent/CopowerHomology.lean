import Canon.Lemmas.DerivedGeometry.AnimatedDG.HomotopyLifting
import Canon.Lemmas.DerivedGeometry.FlatDescent.CellCopowers
import Canon.Lemmas.DerivedGeometry.FlatDescent.CellHomology

/-!
# Homology of the copowers of a flat extension

Let `E` be a cell extension of a semifree algebra `R` with flat inclusion.  The copowers are flat
over `R`, the maps between them given by injections of finite sets are flat, and on `H₀` the
copower of `n + 1` copies is the pushout of those of one and of `n` copies.

## Main results

* `CommDGAlgCat.IsFlatMap.of_comp_bijective`: flatness and maps bijective on homology.
* `DerivedGeometry.CellExtension.isFlatMap_copowerBase`.
* `DerivedGeometry.CellExtension.isFlatMap_copowerMap_succAbove`.
* `DerivedGeometry.CellExtension.isPushout_zeroRing_copower`.
-/

universe u

open CategoryTheory DirectSum DerivedGeometry CommDGAlgCat

/-- A bijective map over a bijective map of rings is a base change. -/
theorem LinearMap.isSemilinearBaseChange_of_bijective {R S M N : Type*} [CommRing R] [CommRing S]
    {φ : R →+* S} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module S N] (g : M →ₛₗ[φ] N)
    (hφ : Function.Bijective φ) (hg : Function.Bijective g) : g.IsSemilinearBaseChange := by
  let := φ.toAlgebra
  have hone : ∀ x : TensorProduct R S M, ∃ m, x = 1 ⊗ₜ[R] m := fun x => by
    induction x using TensorProduct.induction_on with
    | zero => exact ⟨0, (TensorProduct.tmul_zero _ _).symm⟩
    | tmul s m =>
      obtain ⟨r, rfl⟩ := hφ.2 s
      refine ⟨r • m, ?_⟩
      rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul']
      exact congrArg (· ⊗ₜ[R] m) (mul_one _).symm
    | add x y hx hy =>
      obtain ⟨a, rfl⟩ := hx
      obtain ⟨b, rfl⟩ := hy
      exact ⟨a + b, (TensorProduct.tmul_add _ _ _).symm⟩
  refine (LinearMap.isSemilinearBaseChange_iff g).2
    ⟨(injective_iff_map_eq_zero _).2 fun x hx => ?_, fun y => ?_⟩
  · obtain ⟨m, rfl⟩ := hone x
    rw [LinearMap.tensorLift_tmul, one_smul, ← map_zero g] at hx
    rw [hg.1 hx, TensorProduct.tmul_zero]
  · obtain ⟨m, rfl⟩ := hg.2 y
    exact ⟨1 ⊗ₜ[R] m, one_smul _ _⟩

/-- A map is a base change when its composite with a bijection over a bijection of rings is. -/
theorem LinearMap.IsSemilinearBaseChange.of_comp_bijective {R S T M N O : Type*} [CommRing R]
    [CommRing S] [CommRing T] {φ : R →+* S} {ψ : S →+* T} {χ : R →+* T}
    [RingHomCompTriple φ ψ χ] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module S N]
    [AddCommGroup O] [Module T O] {f : M →ₛₗ[φ] N} {g : N →ₛₗ[ψ] O} (hψ : Function.Bijective ψ)
    (hg : Function.Bijective g) (h : (g.comp f : M →ₛₗ[χ] O).IsSemilinearBaseChange) :
    f.IsSemilinearBaseChange := by
  let e := RingEquiv.ofBijective ψ hψ
  let eN : N ≃+ O := AddEquiv.ofBijective g.toAddMonoidHom hg
  refine h.of_equiv f (RingHom.id _) e.symm.toRingHom (AddMonoidHom.id _) eN.symm.toAddMonoidHom
    e.symm.surjective Function.surjective_id eN.symm.bijective (fun r => ?_) (fun _ _ => rfl)
    (fun s x => ?_) fun m => eN.symm_apply_apply (f m)
  · exact e.symm_apply_eq.2 (RingHomCompTriple.comp_apply (σ₁₂ := φ) (σ₂₃ := ψ)).symm
  · refine eN.symm_apply_eq.2 ?_
    show s • x = g (e.symm s • eN.symm x)
    rw [map_smulₛₗ]
    exact congrArg₂ (· • ·) (e.apply_symm_apply s).symm (eN.apply_symm_apply x).symm

namespace CommDGAlgCat

variable {k : Type u} [CommRing k] {A B C : CommDGAlgCat.{u} k}

/-- A map bijective on homology is bijective in every degree. -/
theorem bijective_homologyModuleMap_of_isHomologyBijective {g : A ⟶ B}
    (hg : IsHomologyBijective g) (n : ℤ) : Function.Bijective (homologyModuleMap g n) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun x hx => ?_, fun y => ?_⟩
  · obtain ⟨z, rfl⟩ := toHomologyModule_surjective n x
    obtain ⟨b, -, hb⟩ := (toHomologyModule_eq_zero_iff _).1
      ((homologyModuleMap_toHomologyModule g n z).symm.trans hx)
    obtain ⟨c, hc⟩ := hg.2 z.1 z.2.2 ⟨b, hb⟩
    refine (toHomologyModule_eq_zero_iff z).2
      ⟨(decompose A.obj.deg c (n + 1)).1, (decompose A.obj.deg c (n + 1)).2, ?_⟩
    rw [d_decompose, hc, add_sub_cancel_right, decompose_of_mem_same _ z.2.1]
  · obtain ⟨z, rfl⟩ := toHomologyModule_surjective n y
    obtain ⟨a, b, hda, e⟩ := hg.1 z.1 z.2.2
    let a' : homogeneousCycles A n := ⟨(decompose A.obj.deg a n).1, (decompose A.obj.deg a n).2, by
      show A.obj.d _ = 0
      rw [d_decompose, hda, decompose_zero]
      rfl⟩
    refine ⟨toHomologyModule A n a', ?_⟩
    rw [homologyModuleMap_toHomologyModule, ← sub_eq_zero, ← map_sub, toHomologyModule_eq_zero_iff]
    refine ⟨-(decompose B.obj.deg b (n + 1)).1, neg_mem (decompose B.obj.deg b (n + 1)).2, ?_⟩
    show _ = g.hom.toAlgHom (decompose A.obj.deg a n).1 - z.1
    rw [map_neg, d_decompose, add_sub_cancel_right, map_decompose]
    have h := congrArg (fun x => ((decompose B.obj.deg x) n : B.obj.carrier)) e
    rw [decompose_add, DirectSum.add_apply, Submodule.coe_add,
      decompose_of_mem_same _ z.2.1] at h
    exact neg_eq_iff_eq_neg.2 ((eq_sub_of_add_eq' h).trans (neg_sub _ _).symm)

/-- A map bijective on homology is bijective on `H₀`. -/
theorem bijective_homologyZeroMap_of_isHomologyBijective {g : A ⟶ B}
    (hg : IsHomologyBijective g) : Function.Bijective (homologyZeroMap g) := by
  have h := (zeroDegreeClass_bijective (A := B)).comp
    (bijective_homologyModuleMap_of_isHomologyBijective hg 0)
  exact (Function.Bijective.of_comp_iff _ (zeroDegreeClass_bijective (A := A))).1 h

/-- A map bijective on homology is bijective on homology rings of degree zero. -/
theorem bijective_zeroHomologyMap_of_isHomologyBijective {g : A ⟶ B}
    (hg : IsHomologyBijective g) : Function.Bijective (zeroHomologyMap g) := by
  have h := ((zeroClassEquiv B).symm.bijective.comp
    (bijective_homologyZeroMap_of_isHomologyBijective hg)).comp (zeroClassEquiv A).bijective
  convert h using 1
  funext r
  exact ((zeroClassEquiv B).symm_apply_apply _).symm.trans
    (congrArg (zeroClassEquiv B).symm (zeroClassEquiv_zeroHomologyMap g r))

/-- A map bijective on homology is flat. -/
theorem isFlatMap_of_isHomologyBijective {g : A ⟶ B} (hg : IsHomologyBijective g) : IsFlatMap g :=
  ⟨RingHom.Flat.of_bijective (bijective_homologyZeroMap_of_isHomologyBijective hg), fun n =>
    (homologyModuleMap g n).isSemilinearBaseChange_of_bijective
      (bijective_homologyZeroMap_of_isHomologyBijective hg)
      (bijective_homologyModuleMap_of_isHomologyBijective hg n)⟩

/-- An identity is bijective on homology. -/
theorem isHomologyBijective_id (A : CommDGAlgCat.{u} k) : IsHomologyBijective (𝟙 A) :=
  ⟨fun y hy => ⟨y, 0, hy, by rw [map_zero, add_zero]; rfl⟩, fun _ _ h => h⟩

/-- An isomorphism is bijective on homology. -/
theorem isHomologyBijective_of_inverse {f : A ⟶ B} {g : B ⟶ A} (h₁ : f ≫ g = 𝟙 A)
    (h₂ : g ≫ f = 𝟙 B) : IsHomologyBijective f := by
  refine ⟨fun y hy => ⟨g.hom.toAlgHom y, 0, by rw [← g.hom.map_d, hy, map_zero], ?_⟩,
    fun a _ ⟨b, hb⟩ => ⟨g.hom.toAlgHom b, ?_⟩⟩
  · rw [map_zero, add_zero]
    exact congrArg (fun F : B ⟶ B => F.hom.toAlgHom y) h₂
  · rw [← g.hom.map_d, hb]
    exact congrArg (fun F : A ⟶ A => F.hom.toAlgHom a) h₁

/-- A map is flat when its composite with one bijective on homology is. -/
theorem IsFlatMap.of_comp_bijective {f : A ⟶ B} {g : B ⟶ C} (hg : IsHomologyBijective g)
    (h : IsFlatMap (f ≫ g)) : IsFlatMap f := by
  let e : B.homologyZero ≃+* C.homologyZero :=
    RingEquiv.ofBijective _ (bijective_homologyZeroMap_of_isHomologyBijective hg)
  have he : ∀ r, e.symm (homologyZeroMap (f ≫ g) r) = homologyZeroMap f r := fun r =>
    e.symm_apply_eq.2 (DFunLike.congr_fun (homologyZeroMap_comp f g) r)
  refine ⟨?_, fun n => ?_⟩
  · rw [show homologyZeroMap f = e.symm.toRingHom.comp (homologyZeroMap (f ≫ g)) from
      RingHom.ext fun r => (he r).symm]
    exact RingHom.Flat.respectsIso.1 _ e.symm h.1
  · have : RingHomCompTriple (homologyZeroMap f) (homologyZeroMap g) (homologyZeroMap (f ≫ g)) :=
      ⟨(homologyZeroMap_comp f g).symm⟩
    have hn := h.2 n
    rw [show homologyModuleMap (f ≫ g) n = (homologyModuleMap g n).comp (homologyModuleMap f n)
      from LinearMap.ext fun x => by obtain ⟨x, rfl⟩ := toHomologyModule_surjective n x; rfl] at hn
    exact LinearMap.IsSemilinearBaseChange.of_comp_bijective (f := homologyModuleMap f n)
      (g := homologyModuleMap g n) (bijective_homologyZeroMap_of_isHomologyBijective hg)
      (bijective_homologyModuleMap_of_isHomologyBijective hg n) hn

/-- Faithful flatness on `H₀` passes to a composite. -/
theorem faithfullyFlat_homologyZeroMap_comp {f : A ⟶ B} {g : B ⟶ C}
    (hf : (homologyZeroMap f).FaithfullyFlat) (hg : (homologyZeroMap g).FaithfullyFlat) :
    (homologyZeroMap (f ≫ g)).FaithfullyFlat :=
  homologyZeroMap_comp f g ▸ RingHom.FaithfullyFlat.stableUnderComposition _ _ hf hg

/-- Faithful flatness on `H₀` cancels a map bijective on homology. -/
theorem faithfullyFlat_of_comp_bijective {f : A ⟶ B} {g : B ⟶ C} (hg : IsHomologyBijective g)
    (h : (homologyZeroMap (f ≫ g)).FaithfullyFlat) : (homologyZeroMap f).FaithfullyFlat := by
  let e : B.homologyZero ≃+* C.homologyZero :=
    RingEquiv.ofBijective _ (bijective_homologyZeroMap_of_isHomologyBijective hg)
  rw [show homologyZeroMap f = e.symm.toRingHom.comp (homologyZeroMap (f ≫ g)) from
    RingHom.ext fun r => (e.symm_apply_eq.2 (DFunLike.congr_fun (homologyZeroMap_comp f g) r)).symm]
  exact RingHom.FaithfullyFlat.respectsIso.1 _ e.symm h

/-- The maps of rings `H₀` compose. -/
theorem zeroRingMap_comp (f : A ⟶ B) (g : B ⟶ C) :
    zeroRingMap (f ≫ g) = zeroRingMap f ≫ zeroRingMap g :=
  CommRingCat.hom_ext (homologyZeroMap_comp f g)

/-- The map of rings `H₀` of an identity. -/
theorem zeroRingMap_id (A : CommDGAlgCat.{u} k) : zeroRingMap (𝟙 A) = 𝟙 _ := by
  refine CommRingCat.hom_ext (RingHom.ext fun c => ?_)
  obtain ⟨c, rfl⟩ := zeroCycleClass_surjective c
  rfl

end CommDGAlgCat

namespace DerivedGeometry.CellExtension

variable {k : Type u} [CommRing k] [Algebra ℚ k] {R : CommDGAlgCat.{u} k} {E : CellExtension R}

/-- A copower of an extension of a semifree algebra is connective. -/
theorem copower_eq_zero_of_neg (hR : IsSemifree R) (n : ℕ) (m : ℤ) (hm : m < 0)
    (a : (E.copower n).obj.carrier) (ha : a ∈ (E.copower n).obj.deg m) : a = 0 :=
  (FreeGenerators.nonempty_of_isSemifree (isSemifree_copower hR n)).some.eq_zero_of_neg hm ha

/-- The first point is an isomorphism. -/
theorem isHomologyBijective_copowerOneDesc : IsHomologyBijective E.copowerOneDesc :=
  isHomologyBijective_of_inverse E.copowerOneDesc_copowerPoint E.copowerPoint_copowerOneDesc

/-- The first copower is flat exactly through the inclusion of the extension. -/
theorem isFlatMap_incl_of_copowerBase_one (h : IsFlatMap (E.copowerBase 1)) :
    IsFlatMap E.incl := by
  rw [← E.incl_copowerPoint 1 0] at h
  exact h.of_comp_bijective
    (isHomologyBijective_of_inverse E.copowerPoint_copowerOneDesc E.copowerOneDesc_copowerPoint)

variable (hR : IsSemifree R) (hE : IsFlatMap E.incl)
include hR hE

/-- **The copowers are flat over the base.** -/
theorem isFlatMap_copowerBase : ∀ n, IsFlatMap (E.copowerBase n)
  | 0 => isFlatMap_of_isHomologyBijective (isHomologyBijective_id R)
  | n + 1 => by
    rw [copowerBase_succ]
    exact (isFlatMap_copowerBase n).comp (E.isFlatMap_incl_push
      (fun m hm a ha => copower_eq_zero_of_neg (E := E) hR 0 m hm a ha) hE
      (isFlatMap_copowerBase n))

/-- The inclusion of a copower in the next one is flat. -/
theorem isFlatMap_copowerIncl (n : ℕ) : IsFlatMap (E.copowerIncl n) :=
  E.isFlatMap_incl_push (fun m hm a ha => copower_eq_zero_of_neg (E := E) hR 0 m hm a ha) hE
    (isFlatMap_copowerBase hR hE n)

omit hR hE in
/-- The inclusion of a copower is the map of the successor. -/
theorem copowerMap_succ (n : ℕ) : E.copowerMap (Fin.succ : Fin n → Fin (n + 1)) = E.copowerIncl n :=
  E.copower_hom_ext ((E.copowerBase_copowerMap _).trans (E.copowerBase_succ n)) fun i =>
    (E.copowerPoint_copowerMap _ i).trans (E.copowerPoint_succ n i)

omit hR hE in
/-- The maps of copowers compose. -/
theorem copowerMap_comp {l m n : ℕ} (α : Fin l → Fin m) (β : Fin m → Fin n) :
    E.copowerMap α ≫ E.copowerMap β = E.copowerMap (β ∘ α) :=
  E.copower_hom_ext (by
    rw [← Category.assoc, copowerBase_copowerMap, copowerBase_copowerMap, copowerBase_copowerMap])
    fun i => by
      rw [← Category.assoc, copowerPoint_copowerMap, copowerPoint_copowerMap,
        copowerPoint_copowerMap]
      rfl

omit hR hE in
/-- The map of the identity is the identity. -/
theorem copowerMap_id (n : ℕ) : E.copowerMap (id : Fin n → Fin n) = 𝟙 _ :=
  E.copower_hom_ext (by rw [copowerBase_copowerMap, Category.comp_id]) fun i => by
    rw [copowerPoint_copowerMap, Category.comp_id]
    rfl

/-- **The cofaces are flat.** -/
theorem isFlatMap_copowerMap_succAbove (n : ℕ) (i : Fin (n + 1)) :
    IsFlatMap (E.copowerMap i.succAbove) := by
  let e : Equiv.Perm (Fin (n + 1)) := i.cycleRange.symm
  have h : i.succAbove = e ∘ Fin.succ := funext fun j => (i.cycleRange_symm_succ j).symm
  rw [h, ← copowerMap_comp, copowerMap_succ]
  refine (isFlatMap_copowerIncl hR hE n).comp (isFlatMap_of_isHomologyBijective
    (isHomologyBijective_of_inverse (g := E.copowerMap e.symm) ?_ ?_))
  all_goals rw [copowerMap_comp]
  · rw [e.symm_comp_self, copowerMap_id]
  · rw [e.self_comp_symm, copowerMap_id]

omit hE in
/-- A faithfully flat extension has faithfully flat copowers. -/
theorem faithfullyFlat_copowerBase_succ (hE : IsFlatMap E.incl)
    (h : (homologyZeroMap E.incl).FaithfullyFlat) :
    ∀ n, (homologyZeroMap (E.copowerBase n)).FaithfullyFlat
  | 0 => RingHom.FaithfullyFlat.of_bijective
      (bijective_homologyZeroMap_of_isHomologyBijective (isHomologyBijective_id R))
  | n + 1 => by
    rw [← E.incl_copowerPoint (n + 1) 0, copowerPoint_zero]
    exact faithfullyFlat_homologyZeroMap_comp h
      (E.isFaithfullyFlatMap_pushHom (fun m hm a ha => copower_eq_zero_of_neg (E := E) hR 0 m hm a ha)
        (isFlatMap_copowerBase hR hE n) (faithfullyFlat_copowerBase_succ hE h n)).1

/-- **On `H₀` the copowers form the Amitsur object.** -/
theorem isPushout_zeroRing_copower (n : ℕ) :
    IsPushout (zeroRingMap (E.copowerBase 1)) (zeroRingMap (E.copowerBase n))
      (zeroRingMap (E.copowerMap fun _ : Fin 1 => (0 : Fin (n + 1))))
      (zeroRingMap (E.copowerMap (Fin.succ : Fin n → Fin (n + 1)))) := by
  have h := (E.isPushout_homologyZero_push
    (fun m hm a ha => copower_eq_zero_of_neg (E := E) hR 0 m hm a ha)
    (isFlatMap_copowerBase hR hE n)).flip
  let i : zeroRing E.total ≅ zeroRing (E.copower 1) :=
    { hom := zeroRingMap (E.copowerPoint 1 0)
      inv := zeroRingMap E.copowerOneDesc
      hom_inv_id := by rw [← zeroRingMap_comp, copowerPoint_copowerOneDesc, zeroRingMap_id]
      inv_hom_id := by rw [← zeroRingMap_comp, copowerOneDesc_copowerPoint, zeroRingMap_id] }
  refine h.of_iso (Iso.refl _) i (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
  · exact (zeroRingMap_comp _ _).symm.trans ((congrArg zeroRingMap (E.incl_copowerPoint 1 0)).trans
      (Category.id_comp _).symm)
  · exact (Category.comp_id _).trans (Category.id_comp _).symm
  · exact (Category.comp_id _).trans ((congrArg zeroRingMap ((E.copowerPoint_copowerMap
      (fun _ : Fin 1 => (0 : Fin (n + 1))) 0).trans (E.copowerPoint_zero n))).symm.trans
        (zeroRingMap_comp (E.copowerPoint 1 0) _))
  · exact (Category.comp_id _).trans ((congrArg zeroRingMap (E.copowerMap_succ n)).symm.trans
      (Category.id_comp _).symm)

end DerivedGeometry.CellExtension
