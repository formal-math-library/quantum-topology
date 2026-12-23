import Canon.Lemmas.DerivedGeometry.AnimatedDG.Conservative
import Canon.Lemmas.DerivedGeometry.AnimatedDG.ResolvedPoints
import Canon.Lemmas.DerivedGeometry.BaseChange.FlatPushout
import Canon.Lemmas.DerivedGeometry.FlatDescent.CopowerHomology
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.OriginCoordinates.SmoothIndecomposables

/-!
# Flat pushouts of resolutions of algebras

The resolution of a flat map of algebras is flat.  So when the resolutions of a flat map and of
another map with the same source are factored through cell extensions, the pushout of the
extensions has the homology of the pushout of algebras.

## Main results

* `DerivedGeometry.isPushout_ringMap`: pushouts of algebras are pushouts of rings.
* `DerivedGeometry.isFlatMap_resolvedObj`: the resolution of a flat map is flat.
* `DerivedGeometry.exists_bijective_semifreePushout`: the comparison of pushouts.
-/

universe u

open CategoryTheory CommDGAlgCat Limits

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

/-- A pushout of algebras is a pushout of rings. -/
theorem isPushout_ringMap {B A C D : CommAlgCat.{u} k} {φ : B ⟶ A} {ψ : B ⟶ C} {i : A ⟶ D}
    {j : C ⟶ D} (h : IsPushout φ ψ i j) :
    IsPushout (CommRingCat.ofHom φ.hom.toRingHom) (CommRingCat.ofHom ψ.hom.toRingHom)
      (CommRingCat.ofHom i.hom.toRingHom) (CommRingCat.ofHom j.hom.toRingHom) := by
  have w : ∀ b, i.hom (φ.hom b) = j.hom (ψ.hom b) := fun b =>
    congrArg (fun f : B ⟶ D => f.hom b) h.w
  have key : ∀ s : PushoutCocone (CommRingCat.ofHom φ.hom.toRingHom)
      (CommRingCat.ofHom ψ.hom.toRingHom), ∃ l : CommRingCat.of D ⟶ s.pt,
      (∀ a, l (i.hom a) = s.inl a) ∧ (∀ c, l (j.hom c) = s.inr c) ∧
        ∀ m : CommRingCat.of D ⟶ s.pt, (∀ a, m (i.hom a) = s.inl a) →
          (∀ c, m (j.hom c) = s.inr c) → m = l := by
    intro s
    let := (s.inl.hom.comp (algebraMap k A)).toAlgebra
    have hs : ∀ b, s.inl (φ.hom b) = s.inr (ψ.hom b) := fun b =>
      congrArg (fun f : CommRingCat.of B ⟶ s.pt => f b) s.condition
    let f : A ⟶ CommAlgCat.of k s.pt :=
      CommAlgCat.ofHom { s.inl.hom with commutes' := fun _ => rfl }
    let g : C ⟶ CommAlgCat.of k s.pt := CommAlgCat.ofHom
      { s.inr.hom with
        commutes' := fun r => by
          change s.inr (algebraMap k C r) = s.inl (algebraMap k A r)
          rw [← ψ.hom.commutes, ← φ.hom.commutes]
          exact (hs _).symm }
    have hfg : φ ≫ f = ψ ≫ g := CommAlgCat.hom_ext (AlgHom.ext hs)
    refine ⟨CommRingCat.ofHom (h.desc f g hfg).hom.toRingHom,
      fun a => congrArg (fun l : A ⟶ CommAlgCat.of k s.pt => l.hom a) (h.inl_desc f g hfg),
      fun c => congrArg (fun l : C ⟶ CommAlgCat.of k s.pt => l.hom c) (h.inr_desc f g hfg),
      fun m hi hj => ?_⟩
    let m' : D ⟶ CommAlgCat.of k s.pt := CommAlgCat.ofHom
      { m.hom with
        commutes' := fun r => by
          change m (algebraMap k D r) = s.inl (algebraMap k A r)
          rw [← i.hom.commutes]
          exact hi _ }
    have : m' = h.desc f g hfg := h.hom_ext
      ((CommAlgCat.hom_ext (AlgHom.ext hi) : i ≫ m' = f).trans (h.inl_desc f g hfg).symm)
      ((CommAlgCat.hom_ext (AlgHom.ext hj) : j ≫ m' = g).trans (h.inr_desc f g hfg).symm)
    exact CommRingCat.hom_ext (RingHom.ext fun d =>
      congrArg (fun l : D ⟶ CommAlgCat.of k s.pt => l.hom d) this)
  choose l hl hr hu using key
  refine ⟨⟨CommRingCat.hom_ext (RingHom.ext w)⟩, ⟨PushoutCocone.IsColimit.mk _ l
    (fun s => CommRingCat.hom_ext (RingHom.ext (hl s)))
    (fun s => CommRingCat.hom_ext (RingHom.ext (hr s))) fun s m h₁ h₂ =>
      hu s m (fun a => congrArg (fun f : CommRingCat.of A ⟶ s.pt => f a) h₁)
        fun c => congrArg (fun f : CommRingCat.of C ⟶ s.pt => f c) h₂⟩⟩

variable [Algebra ℚ k]

/-- A cycle of nonzero degree of a resolved algebra bounds. -/
theorem mem_homogeneousBoundaries_resolvedObj (A : CommAlgCat.{u} k) {q : ℤ} (hq : q ≠ 0)
    (z : homogeneousCycles (resolvedObj k A).1 q) :
    z.1 ∈ homogeneousBoundaries (resolvedObj k A).1 q := by
  obtain hn | ⟨n, rfl⟩ : q < 0 ∨ ∃ n : ℕ, q = n :=
    (lt_or_ge q 0).imp id fun h => ⟨q.toNat, (Int.toNat_of_nonneg h).symm⟩
  · rw [eq_zero_of_isSemifree_of_neg (resolvedObj k A).2 q hn _ (mem_homogeneousCycles.1 z.2).1]
    exact zero_mem _
  · exact mem_homogeneousBoundaries_resolvedAlgebras k A (by omega) z

/-- The map from `H₀` of a resolved algebra to the algebra. -/
def resolvedZeroProj (A : CommAlgCat.{u} k) : (resolvedObj k A).1.zeroHomology →ₐ[k] A :=
  Ideal.Quotient.liftₐ (zeroBoundaries (resolvedObj k A).1)
    ((resolutionProj ((degreeZeroAlgebras k).obj A)).hom.toAlgHom.comp
      (zeroCycles (resolvedObj k A).1).val)
    fun z ⟨y, _, hy⟩ => by
      show (resolutionProj ((degreeZeroAlgebras k).obj A)).hom.toAlgHom z.1 = 0
      rw [← hy]
      exact (resolutionProj ((degreeZeroAlgebras k).obj A)).hom.map_d y

/-- `H₀` of a resolved algebra maps bijectively onto the algebra. -/
theorem bijective_resolvedZeroProj (A : CommAlgCat.{u} k) :
    Function.Bijective (resolvedZeroProj A) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun t ht => ?_, fun a => ?_⟩
  · obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective t
    obtain ⟨c, -, hc⟩ := resolutionProj_exists_primitive ((degreeZeroAlgebras k).obj A) z.1 ht z.2.2
    refine Ideal.Quotient.eq_zero_iff_mem.2
      ⟨_, (DirectSum.decompose (resolvedObj k A).1.obj.deg c 1).2, ?_⟩
    exact (d_decompose (A := (resolvedObj k A).1) c 1).trans
      ((congrArg (fun x => ((DirectSum.decompose (resolvedObj k A).1.obj.deg x (1 - 1)) :
        (resolvedObj k A).1.obj.carrier)) hc).trans
          (DirectSum.decompose_of_mem_same _ (show z.1 ∈ _ from z.2.1)))
  · obtain ⟨x, hx, e⟩ := CellExtension.Factorization.exists_proj_eq (fromGround ((degreeZeroAlgebras k).obj A))
      (fun m hm b hb => eq_zero_of_mem_degreeZeroDeg (k := k) (A := A) hm.ne hb) 0 a
      (mem_degreeZeroDeg_zero a)
    exact ⟨CommDGAlgCat.toZeroHomology (resolvedObj k A).1 ⟨x, hx, eq_zero_of_isSemifree_of_neg (resolvedObj k A).2 _ (by omega) _
      ((resolvedObj k A).1.obj.d_mem hx)⟩, e⟩

/-- `H₀` of a resolved algebra is the algebra. -/
def resolvedZeroRingIso (A : CommAlgCat.{u} k) :
    zeroRing (resolvedObj k A).1 ≅ CommRingCat.of A :=
  ((zeroClassEquiv (resolvedObj k A).1).symm.trans (RingEquiv.ofBijective
    (resolvedZeroProj A).toRingHom (bijective_resolvedZeroProj A))).toCommRingCatIso

/-- `H₀` of a resolved map is the map. -/
theorem zeroRingMap_resolvedObj {A B : CommAlgCat.{u} k} (f : A ⟶ B) :
    zeroRingMap (resolutionMap ((degreeZeroAlgebras k).map f)) ≫ (resolvedZeroRingIso B).hom =
      (resolvedZeroRingIso A).hom ≫ CommRingCat.ofHom f.hom.toRingHom := by
  refine CommRingCat.hom_ext (RingHom.ext fun c => ?_)
  obtain ⟨r, rfl⟩ := (zeroClassEquiv (resolvedObj k A).1).surjective c
  obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective r
  change resolvedZeroProj B ((zeroClassEquiv (resolvedObj k B).1).symm (homologyZeroMap
    (A := (resolvedObj k A).1) (B := (resolvedObj k B).1)
    (resolutionMap ((degreeZeroAlgebras k).map f))
    (zeroClassEquiv (resolvedObj k A).1 (Ideal.Quotient.mk _ z)))) = f.hom (resolvedZeroProj A
      ((zeroClassEquiv (resolvedObj k A).1).symm
        (zeroClassEquiv (resolvedObj k A).1 (Ideal.Quotient.mk _ z))))
  erw [← zeroClassEquiv_zeroHomologyMap, RingEquiv.symm_apply_apply, RingEquiv.symm_apply_apply]
  exact congrArg (fun φ : (resolvedObj k A).1 ⟶ _ => φ.hom.toAlgHom z.1)
    (resolutionMap_proj ((degreeZeroAlgebras k).map f))

/-- **The resolution of a flat map of algebras is flat.** -/
theorem isFlatMap_resolvedObj {A B : CommAlgCat.{u} k} (f : A ⟶ B)
    (hf : f.hom.toRingHom.Flat) :
    IsFlatMap (A := (resolvedObj k A).1) (B := (resolvedObj k B).1)
      (resolutionMap ((degreeZeroAlgebras k).map f)) := by
  refine isFlatMap_of_flat_mapZeroHomology _ ?_
    (fun q hq z => mem_homogeneousBoundaries_resolvedObj A hq z)
    fun q hq z => mem_homogeneousBoundaries_resolvedObj B hq z
  let eA := RingEquiv.ofBijective (resolvedZeroProj A).toRingHom
    (bijective_resolvedZeroProj A)
  let eB := RingEquiv.ofBijective (resolvedZeroProj B).toRingHom
    (bijective_resolvedZeroProj B)
  have e : (mapZeroHomology (resolutionMap ((degreeZeroAlgebras k).map f))).toRingHom =
      (eB.symm.toRingHom.comp f.hom.toRingHom).comp eA.toRingHom := by
    refine RingHom.ext fun r => ?_
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective r
    refine eB.eq_symm_apply.2 ?_
    exact congrArg (fun φ : (resolvedObj k A).1 ⟶ _ => φ.hom.toAlgHom z.1)
      (resolutionMap_proj ((degreeZeroAlgebras k).map f))
  rw [e]
  exact RingHom.Flat.respectsIso.2 _ eA (RingHom.Flat.respectsIso.1 _ eB.symm hf)

open CellExtension in
/-- **The pushout of extensions resolving a flat pushout resolves it.** -/
theorem exists_bijective_semifreePushout {B A C D : CommAlgCat.{u} k} {φ : B ⟶ A} {ψ : B ⟶ C}
    {i : A ⟶ D} {j : C ⟶ D} (h : IsPushout φ ψ i j) (hφ : φ.hom.toRingHom.Flat)
    {E F : CellExtension (resolvedObj k B).1} {p : E.total ⟶ (resolvedObj k A).1}
    {q : F.total ⟶ (resolvedObj k C).1} (hp : IsHomologyBijective p) (hq : IsHomologyBijective q)
    (hpφ : E.incl ≫ p = resolutionMap ((degreeZeroAlgebras k).map φ))
    (hqψ : F.incl ≫ q = resolutionMap ((degreeZeroAlgebras k).map ψ)) :
    ∃ u : (semifreePushout E F).1 ⟶ (resolvedObj k D).1, IsHomologyBijective u ∧
      (F.push E.incl).incl ≫ u = p ≫ resolutionMap ((degreeZeroAlgebras k).map i) ∧
      F.pushHom E.incl ≫ u = q ≫ resolutionMap ((degreeZeroAlgebras k).map j) := by
  let R : ∀ {X Y : CommAlgCat.{u} k} (f : X ⟶ Y), (resolvedObj k X).1 ⟶ (resolvedObj k Y).1 :=
    fun f => resolutionMap ((degreeZeroAlgebras k).map f)
  have hR : ∀ {X Y Z : CommAlgCat.{u} k} (f : X ⟶ Y) (g : Y ⟶ Z), R (f ≫ g) = R f ≫ R g :=
    fun f g => (congrArg resolutionMap ((degreeZeroAlgebras k).map_comp f g)).trans
      (resolutionMap_comp _ _)
  have hsq : F.incl ≫ q ≫ R j = E.incl ≫ p ≫ R i := by
    rw [← Category.assoc, hqψ, ← Category.assoc, hpφ]
    exact (hR ψ j).symm.trans ((congrArg R h.w.symm).trans (hR φ i))
  have sq := F.isPushout_pushHom E.incl
  let u : (semifreePushout E F).1 ⟶ (resolvedObj k D).1 := sq.desc (q ≫ R j) (p ≫ R i) hsq
  refine ⟨u, ?_, sq.inr_desc _ _ hsq, sq.inl_desc _ _ hsq⟩
  have hE : IsFlatMap E.incl :=
    CommDGAlgCat.IsFlatMap.of_comp_bijective hp (hpφ ▸ isFlatMap_resolvedObj φ hφ)
  refine isHomologyBijective_of_bijective_homologyModuleMap u fun n => ?_
  by_cases hn : n = 0
  · subst hn
    have hB : ∀ m : ℤ, m < 0 → ∀ a ∈ (resolvedObj k B).1.obj.deg m, a = 0 :=
      eq_zero_of_isSemifree_of_neg (resolvedObj k B).2
    have h₀ := F.isPushout_homologyZero_push hB hE
    let ea : zeroRing E.total ≅ CommRingCat.of A :=
      ((RingEquiv.ofBijective _ (bijective_homologyZeroMap_of_isHomologyBijective hp)
        ).toCommRingCatIso) ≪≫ resolvedZeroRingIso A
    let ec : zeroRing F.total ≅ CommRingCat.of C :=
      ((RingEquiv.ofBijective _ (bijective_homologyZeroMap_of_isHomologyBijective hq)
        ).toCommRingCatIso) ≪≫ resolvedZeroRingIso C
    have nat : ∀ {X Y : CommAlgCat.{u} k} (f : X ⟶ Y) {G : CommDGAlgCat.{u} k}
        (r : G ⟶ (resolvedObj k X).1),
        zeroRingMap (r ≫ R f) ≫ (resolvedZeroRingIso Y).hom =
          (zeroRingMap r ≫ (resolvedZeroRingIso X).hom) ≫ CommRingCat.ofHom f.hom.toRingHom :=
      fun f G r => by rw [zeroRingMap_comp, Category.assoc, Category.assoc, zeroRingMap_resolvedObj]
    have hD := (isPushout_ringMap h).of_iso (resolvedZeroRingIso B).symm ea.symm ec.symm (Iso.refl _)
      (f' := zeroRingMap E.incl) (g' := zeroRingMap F.incl)
      (inl' := ea.hom ≫ CommRingCat.ofHom i.hom.toRingHom)
      (inr' := ec.hom ≫ CommRingCat.ofHom j.hom.toRingHom)
      (by
        rw [Iso.symm_hom, Iso.symm_hom, Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq]
        refine (zeroRingMap_resolvedObj φ).symm.trans ?_
        change zeroRingMap (R φ) ≫ _ = _
        rw [show R φ = E.incl ≫ p from hpφ.symm, zeroRingMap_comp, Category.assoc]
        rfl)
      (by
        rw [Iso.symm_hom, Iso.symm_hom, Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq]
        refine (zeroRingMap_resolvedObj ψ).symm.trans ?_
        change zeroRingMap (R ψ) ≫ _ = _
        rw [show R ψ = F.incl ≫ q from hqψ.symm, zeroRingMap_comp, Category.assoc]
        rfl)
      (by simp) (by simp)
    have key : zeroRingMap u ≫ (resolvedZeroRingIso D).hom = (h₀.isoIsPushout _ _ hD).hom := by
      refine h₀.hom_ext ?_ ?_
      · rw [IsPushout.inl_isoIsPushout_hom, ← Category.assoc, ← zeroRingMap_comp, sq.inr_desc, nat]
        rfl
      · rw [IsPushout.inr_isoIsPushout_hom, ← Category.assoc, ← zeroRingMap_comp, sq.inl_desc, nat]
        rfl
    have hiso : IsIso (zeroRingMap u) := by
      have : IsIso (zeroRingMap u ≫ (resolvedZeroRingIso D).hom) := key ▸ inferInstance
      exact IsIso.of_isIso_comp_right _ (resolvedZeroRingIso D).hom
    have hb : Function.Bijective (homologyZeroMap u) := ConcreteCategory.bijective_of_isIso (zeroRingMap u)
    exact (Function.Bijective.of_comp_iff (homologyModuleMap u 0) zeroDegreeClass_bijective).1
      (zeroDegreeClass_bijective.comp hb)
  · have hsub : ∀ X : CommAlgCat.{u} k, Subsingleton ((resolvedObj k X).1.homologyModule n) :=
      fun X => subsingleton_of_forall_eq 0 fun c => by
        obtain ⟨z, rfl⟩ := toHomologyModule_surjective n c
        exact (toHomologyModule_eq_zero_iff z).2 (mem_homogeneousBoundaries_resolvedObj X hn z)
    have : Subsingleton ((resolvedObj k D).1.homologyModule n) := hsub D
    have := hsub C
    have : Subsingleton ((semifreePushout E F).1.homologyModule n) :=
      subsingleton_homologyModule_push E F hE n
        ((bijective_homologyModuleMap_of_isHomologyBijective hq n).1.subsingleton (β := (resolvedObj k C).1.homologyModule n))
    exact ⟨fun _ _ _ => Subsingleton.elim _ _, fun y => ⟨0, Subsingleton.elim _ _⟩⟩

end DerivedGeometry
