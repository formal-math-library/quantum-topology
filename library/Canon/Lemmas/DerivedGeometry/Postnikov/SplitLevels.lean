import Canon.Lemmas.DerivedGeometry.Postnikov.LevelUnits
import Canon.Lemmas.DerivedGeometry.Postnikov.SplitFamily
import Canon.Lemmas.DerivedGeometry.Postnikov.SplitShiftHomology
import Canon.Lemmas.DerivedGeometry.Sieves.EtaleCobaseChange

/-!
# Levels of the families of squares of split extensions

A semifree algebra `S` under `S₀` maps to `H₀(S) ⊕ (H₀(S) ⊗_T N)[m]` by the classes of degree
zero.  The maps to the levels of the square are bijective on `H₀`, but for the apex with `m = 0`,
where they have a retraction with square-zero kernel, and every level keeps flat maps flat and
sends them to pushouts on `H₀`.

## Main definitions and results

* `DerivedGeometry.splitUnit`: the map to the apex.
* `DerivedGeometry.isPushout_splitUnit`, `DerivedGeometry.isFlatMap_splitFamily`,
  `DerivedGeometry.exists_retraction_splitUnit_star`.
-/

universe u

open CategoryTheory Limits TrivSqZeroExt CommDGAlgCat

noncomputable section

namespace DerivedGeometry

open DGQuotient SquareZeroIdeals

variable {k : Type u} [CommRing k] {T : Type u} [CommRing T] [Algebra k T]

/-- The map `n ↦ 1 ⊗ n` to an extended module. -/
def ExtendedModule.oneTmul {A : Type u} [CommRing A] [Algebra k A] (φ : T →ₐ[k] A) (N : Type u)
    [AddCommGroup N] [Module T N] : N →ₛₗ[φ.toRingHom] ExtendedModule φ N :=
  letI := φ.toRingHom.toAlgebra
  { toFun := fun n => (1 : A) ⊗ₜ[T] n
    map_add' := fun n n' => TensorProduct.tmul_add _ n n'
    map_smul' := fun t n => (TensorProduct.smul_tmul t (1 : A) n).symm.trans
      ((congrArg (· ⊗ₜ[T] n) (Algebra.smul_def t (1 : A))).trans
        (TensorProduct.smul_tmul' (R := T) (algebraMap T A t) (1 : A) n).symm) }

/-- Extended modules are base changes. -/
theorem ExtendedModule.isSemilinearBaseChange_oneTmul {A : Type u} [CommRing A] [Algebra k A]
    (φ : T →ₐ[k] A) (N : Type u) [AddCommGroup N] [Module T N] :
    (ExtendedModule.oneTmul φ N).IsSemilinearBaseChange := by
  unfold LinearMap.IsSemilinearBaseChange
  let _ := φ.toRingHom.toAlgebra
  exact TensorProduct.isBaseChange T N A

/-- A base change is one along a map of algebras under `T`. -/
theorem ExtendedModule.isSemilinearBaseChange_map {A B : Type u} [CommRing A] [Algebra k A]
    [CommRing B] [Algebra k B] {φ : T →ₐ[k] A} {φ' : T →ₐ[k] B} {N : Type u} [AddCommGroup N]
    [Module T N] (g : A →ₐ[k] B) (h : g.comp φ = φ') :
    (semilinearOf g (ExtendedModule.map (N := N) g h)
      (ExtendedModule.map_smul g h)).IsSemilinearBaseChange := by
  have : RingHomCompTriple φ.toRingHom g.toRingHom φ'.toRingHom :=
    ⟨congrArg AlgHom.toRingHom h⟩
  refine (ExtendedModule.isSemilinearBaseChange_oneTmul φ N).of_comp (χ := φ'.toRingHom) ?_
  have e : ((semilinearOf g (ExtendedModule.map (N := N) g h)
      (ExtendedModule.map_smul g h)).comp (ExtendedModule.oneTmul φ N) :
        N →ₛₗ[φ'.toRingHom] ExtendedModule φ' N) = ExtendedModule.oneTmul φ' N :=
    LinearMap.ext fun n => (ExtendedModule.map_tmul g h 1 n).trans
      (congrArg (fun b => ExtendedModule.tmul φ' b n) (map_one g))
  rw [e]
  exact ExtendedModule.isSemilinearBaseChange_oneTmul φ' N

/-- Flatness on `H₀` of algebras in the two forms of `H₀`. -/
theorem flat_zeroHomologyMap {A B : CommDGAlgCat.{u} k} {f : A ⟶ B}
    (hf : (homologyZeroMap f).Flat) : (zeroHomologyMap f).toRingHom.Flat :=
  (RingHom.Flat.respectsIso.iff_of_square (R' := A.homologyZero) (S' := B.homologyZero)
    (zeroClassEquiv A) (zeroClassEquiv B) (fun r => zeroClassEquiv_zeroHomologyMap f r)).2 hf

/-- The comparison of the base of a square with the next extension is bijective on homology. -/
theorem isHomologyBijective_splitBaseMap (A N : Type u) [CommRing A] [Algebra k A] [AddCommGroup N]
    [Module k N] [Module A N] [Module Aᵐᵒᵖ N] [IsCentralScalar A N] [IsScalarTower k A N] (j : ℤ) :
    IsHomologyBijective (splitBaseMap k A N j) :=
  isHomologyBijective_of_surjective _ (splitBaseMap_bijective k A N j).2
    fun a ha _ => ⟨0, map_zero _, by
      rw [(splitBaseMap_bijective k A N j).1 (ha.trans (map_zero _).symm), map_zero]⟩

variable {S₀ : StrictSemifree k} (e : S₀.obj.zeroHomology ≃ₐ[k] T) (N : Type u) [AddCommGroup N]
  [Module T N] (m : ℕ)

/-- Free generators of a semifree algebra. -/
abbrev StrictSemifree.generators (S : StrictSemifree k) : FreeGenerators S.obj :=
  (FreeGenerators.nonempty_of_isSemifree S.property).some

/-- The map to a split extension by classes of degree zero. -/
def splitUnitApp (c : Under S₀) :
    c.right.obj ⟶ squareZeroShift k c.right.obj.zeroHomology (underModule e N c) m :=
  ObjectProperty.homMk
    { toAlgHom := (inlAlgHom k _ (underModule e N c)).comp c.right.generators.classZero
      map_mem := fun hx => ⟨fun hi => (fst_inl (underModule e N c) _).trans
          (c.right.generators.classZero_of_ne hi hx), fun _ => snd_inl (underModule e N c) _⟩
      map_d := fun x => (congrArg inl (c.right.generators.classZero_d x)).trans (inl_zero _) }

/-- **The map to the apex of the square.** -/
def splitUnit : underInclusion S₀ ⟶ (splitFamily e N m).flip.obj WithInitial.star where
  app := splitUnitApp e N m
  naturality c c' f := hom_ext_apply fun x => by
    show (inl (c'.right.generators.classZero (f.right.hom.hom.toAlgHom x)) :
        TrivSqZeroExt c'.right.obj.zeroHomology (underModule e N c')) =
      extensionMap _ (underModuleMap e N f) (ExtendedModule.map_smul _ _)
        (inl (c.right.generators.classZero x))
    have h : c'.right.generators.classZero (f.right.hom.hom.toAlgHom x) =
        zeroHomologyMap f.right.hom (c.right.generators.classZero x) :=
      (classZero_map c'.right.generators c.right.generators f.right.hom x).trans
        (AlgHom.congr_fun (mapZeroHomology_eq_zeroHomologyMap f.right.hom) _)
    exact TrivSqZeroExt.ext
      ((fst_inl _ _).trans (h.trans ((congrArg _ (fst_inl _ _).symm).trans
        (fst_extensionMap _ _ _ _).symm)))
      ((snd_inl _ _).trans ((map_zero _).symm.trans ((congrArg _ (snd_inl _ _).symm).trans
        (snd_extensionMap _ _ _ _).symm)))

/-- A map by classes of degree zero, on classes. -/
theorem homologyZeroMap_eq_shiftZeroClass {A : CommDGAlgCat.{u} k} (G : FreeGenerators A)
    {M : Type u} [AddCommGroup M] [Module k M] [Module A.zeroHomology M]
    [Module A.zeroHomologyᵐᵒᵖ M] [IsCentralScalar A.zeroHomology M]
    [IsScalarTower k A.zeroHomology M] {j : ℤ} (f : A ⟶ squareZeroShift k A.zeroHomology M j)
    (hf : ∀ x, f.hom.toAlgHom x = (inl (G.classZero x) : TrivSqZeroExt A.zeroHomology M))
    (r : A.zeroHomology) :
    homologyZeroMap f (zeroClassEquiv A r) = shiftZeroClass k A.zeroHomology M j r := by
  obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective (I := A.zeroBoundaries) r
  refine Eq.trans (congrArg (homologyZeroMap f) (zeroClassEquiv_toZeroHomology z)) ?_
  rw [homologyZeroMap_zeroCycleClass]
  refine congrArg (zeroCycleClass (squareZeroShift k A.zeroHomology M j)) (Subtype.ext ?_)
  exact (hf z.1).trans (congrArg inl
    (congrArg A.toZeroHomology (Subtype.ext (DirectSum.decompose_of_mem_same _ z.2.1))))

/-- The map to the apex on classes. -/
theorem homologyZeroMap_splitUnitApp (c : Under S₀) (r : c.right.obj.zeroHomology) :
    homologyZeroMap (splitUnitApp e N m c) (zeroClassEquiv c.right.obj r) =
      shiftZeroClass k _ (underModule e N c) m r :=
  homologyZeroMap_eq_shiftZeroClass c.right.generators (splitUnitApp e N m c) (fun _ => rfl) r

/-- The map to the apex is bijective on `H₀` for `m ≠ 0`. -/
theorem bijective_splitUnitApp (hm : (m : ℤ) ≠ 0) (c : Under S₀) :
    Function.Bijective (homologyZeroMap (splitUnitApp e N m c)) :=
  (Function.Bijective.of_comp_iff _ (zeroClassEquiv c.right.obj).bijective).1
    (by
      rw [show homologyZeroMap (splitUnitApp e N m c) ∘ zeroClassEquiv c.right.obj =
        shiftZeroClass k _ (underModule e N c) m from funext (homologyZeroMap_splitUnitApp e N m c)]
      exact bijective_shiftZeroClass hm)

/-- The map of the apexes is flat along flat maps. -/
theorem isFlatMap_underShiftNat {c c' : Under S₀} (f : c ⟶ c') (hf : IsFlatMap f.right.hom)
    (j : ℤ) : IsFlatMap (underShiftNat e N f j) :=
  isFlatMap_shiftNat _ _ _ (flat_zeroHomologyMap hf.1)
    (ExtendedModule.isSemilinearBaseChange_map _ _)

/-- The levels are connective. -/
theorem splitFamily_connective (l : WithInitial WalkingCospan) (c : Under S₀) :
    ∀ i < 0, (((splitFamily e N m).flip.obj l).obj c).obj.deg i = ⊥ := by
  have h := squareZeroShift_connective k c.right.obj.zeroHomology (underModule e N c)
    (Int.natCast_nonneg m)
  match l with
  | WithInitial.star => exact h
  | WithInitial.of WalkingCospan.left => exact cover_connective _ h
  | WithInitial.of WalkingCospan.right => exact commQuotient_connective _ h
  | WithInitial.of WalkingCospan.one => exact commQuotient_connective _ (cover_connective _ h)

/-- A quotient by the module is `H₀` alone. -/
private theorem bijective_splitUnitApp_quotient (c : Under S₀) :
    Function.Bijective (homologyZeroMap (splitUnitApp e N m c ≫
      commQuotientMap (splitSquareZero k _ (underModule e N c) m).isDGIdeal_ann)) := by
  refine bijective_homologyZeroMap _ (fun b => ?_) fun a ha => ?_
  · obtain ⟨y, -, hyb⟩ := exists_commQuotientMap_eq b.2.1
    obtain ⟨x, hx, hxy⟩ := c.right.generators.exists_classZero_eq
      (TrivSqZeroExt.fst (y : TrivSqZeroExt c.right.obj.zeroHomology (underModule e N c)))
    refine ⟨⟨x, hx, eq_zero_of_connective c.right.deg_eq_bot (by omega)
      (c.right.obj.obj.d_mem hx)⟩, ?_⟩
    show (commQuotientMap _).hom.toAlgHom _ - b.1 ∈ _
    rw [← hyb, ← map_sub]
    refine (congrArg (· ∈ _) (commQuotientMap_eq_zero_iff.2 (mem_shiftIdeal.2 ?_))).mpr
      (zero_mem _)
    exact (fst_sub _ _).trans (sub_eq_zero.2 ((fst_inl _ _).trans hxy))
  · obtain ⟨w, hw, hdw⟩ := ha
    have hw0 : w = 0 := (Submodule.mem_bot k).1 ((splitSquareZero_quotient_discrete k
      c.right.obj.zeroHomology (underModule e N c) m (0 + 1) (by omega)).le hw)
    rw [hw0, map_zero] at hdw
    have h := (fst_inl _ _).symm.trans (mem_shiftIdeal.1 (commQuotientMap_eq_zero_iff.1 hdw.symm))
    exact (c.right.generators.classZero_eq_zero_iff a.2.1).1 h

/-- The maps to the corners are bijective on `H₀`. -/
theorem bijective_splitUnit (l : WalkingCospan) (c : Under S₀) :
    Function.Bijective
      (homologyZeroMap ((levelUnit (splitUnit e N m) (WithInitial.of l)).app c)) := by
  let S := splitSquareZero k c.right.obj.zeroHomology (underModule e N c) (m : ℤ)
  have hq := bijective_splitUnitApp_quotient e N m c
  match l with
  | WalkingCospan.left =>
    show Function.Bijective (homologyZeroMap (splitUnitApp e N m c ≫ S.incl))
    have hb : IsHomologyBijective S.toQuot :=
      isHomologyBijective_of_surjective _ S.toQuot_surjective
        fun _ ha hda => S.exists_toQuot_primitive' ha hda
    refine (Function.Bijective.of_comp_iff'
      (bijective_homologyZeroMap_of_isHomologyBijective hb) _).1 ?_
    rw [← RingHom.coe_comp, ← homologyZeroMap_comp]
    exact (congrArg (fun g => Function.Bijective (homologyZeroMap g))
      ((Category.assoc _ _ _).trans (congrArg (splitUnitApp e N m c ≫ ·) S.incl_toQuot))).mpr hq
  | WalkingCospan.right => exact hq
  | WalkingCospan.one =>
    show Function.Bijective (homologyZeroMap (splitUnitApp e N m c ≫ S.incl ≫ S.toBase))
    have hb := isHomologyBijective_splitBaseMap (k := k) c.right.obj.zeroHomology
      (underModule e N c) (m : ℤ)
    refine (Function.Bijective.of_comp_iff'
      (bijective_homologyZeroMap_of_isHomologyBijective hb) _).1 ?_
    rw [← RingHom.coe_comp, ← homologyZeroMap_comp]
    have e' : (splitUnitApp e N m c ≫ S.incl ≫ S.toBase) ≫ splitBaseMap k _ _ (m : ℤ) =
        splitUnitApp e N (m + 1) c := by
      refine hom_ext_apply fun x => ?_
      show (inl _ + inr _ : TrivSqZeroExt c.right.obj.zeroHomology (underModule e N c)) = inl _
      exact TrivSqZeroExt.ext (by simp; rfl) (by simp; rfl)
    rw [e']
    exact bijective_splitUnitApp e N (m + 1) (by omega) c

/-- The levels keep flat maps flat. -/
theorem isFlatMap_splitFamily (l : WithInitial WalkingCospan) {c c' : Under S₀} (f : c ⟶ c')
    (hf : IsFlatMap f.right.hom) : IsFlatMap (((splitFamily e N m).flip.obj l).map f) := by
  have hflat : ∀ o : WalkingCospan,
      (homologyZeroMap (((splitFamily e N m).flip.obj (WithInitial.of o)).map f)).Flat :=
    fun o => by
    let η := levelUnit (splitUnit e N m) (WithInitial.of o)
    let eR := RingEquiv.ofBijective _ (bijective_splitUnit e N m o c)
    let eS := RingEquiv.ofBijective _ (bijective_splitUnit e N m o c')
    have hw : ∀ r, eS (homologyZeroMap f.right.hom r) =
        homologyZeroMap (((splitFamily e N m).flip.obj (WithInitial.of o)).map f) (eR r) :=
      fun r => DFunLike.congr_fun ((homologyZeroMap_comp f.right.hom (η.app c')).symm.trans
        ((congrArg homologyZeroMap (η.naturality f)).trans (homologyZeroMap_comp (η.app c) _))) r
    rw [show homologyZeroMap (((splitFamily e N m).flip.obj (WithInitial.of o)).map f) =
        eS.toRingHom.comp ((homologyZeroMap f.right.hom).comp eR.symm.toRingHom) from
      RingHom.ext fun r => ((hw (eR.symm r)).trans (congrArg _ (eR.apply_symm_apply r))).symm]
    exact RingHom.Flat.respectsIso.1 _ eS (RingHom.Flat.respectsIso.2 _ eR.symm hf.1)
  have hdisc : ∀ (c : Under S₀), ∀ q ≠ 0, Subsingleton ((commQuotient (splitSquareZero k
      c.right.obj.zeroHomology (underModule e N c) (m : ℤ)).isDGIdeal_ann).homologyModule q) :=
    fun c q hq => subsingleton_homologyModule fun a ha =>
      (Submodule.mem_bot k).1 ((splitSquareZero_quotient_discrete k c.right.obj.zeroHomology
        (underModule e N c) m q hq).le ha)
  have hb := fun c : Under S₀ => isHomologyBijective_splitBaseMap (k := k) c.right.obj.zeroHomology
    (underModule e N c) (m : ℤ)
  match l with
  | WithInitial.star => exact isFlatMap_underShiftNat e N f hf m
  | WithInitial.of WalkingCospan.right =>
    exact isFlatMap_of_subsingleton _ (hflat WalkingCospan.right) (hdisc c) (hdisc c')
  | WithInitial.of WalkingCospan.left =>
    have hs : ∀ (c : Under S₀), ∀ q ≠ 0, Subsingleton ((splitSquareZero k
        c.right.obj.zeroHomology (underModule e N c) (m : ℤ)).cover.homologyModule q) :=
      fun c q hq =>
        have : Subsingleton ((commQuotient (splitSquareZero k c.right.obj.zeroHomology
            (underModule e N c) (m : ℤ)).isDGIdeal_ker).homologyModule q) := hdisc c q hq
        (bijective_homologyModuleMap_of_isHomologyBijective
          (isHomologyBijective_of_surjective _ (splitSquareZero k c.right.obj.zeroHomology
            (underModule e N c) (m : ℤ)).toQuot_surjective
            fun _ ha hda => SquareZeroIdeals.exists_toQuot_primitive' _ ha hda) q).1.subsingleton
    exact isFlatMap_of_subsingleton _ (hflat WalkingCospan.left) (hs c) (hs c')
  | WithInitial.of WalkingCospan.one =>
    refine IsFlatMap.of_comp_bijective (hb c') ?_
    show IsFlatMap (splitBaseNat _ (underModuleMap e N f) (ExtendedModule.map_smul _ _) m ≫
      splitBaseMap k _ _ (m : ℤ))
    rw [splitBaseNat_splitBaseMap]
    exact (isFlatMap_of_isHomologyBijective (hb c)).comp (isFlatMap_underShiftNat e N f hf _)


/-- **Flat maps give pushouts on `H₀` at every level.** -/
theorem isPushout_splitUnit (l : WithInitial WalkingCospan) {c c' : Under S₀} (f : c ⟶ c') :
    IsPushout (zeroRingMap ((levelUnit (splitUnit e N m) l).app c)) (zeroRingMap f.right.hom)
      (zeroRingMap (((splitFamily e N m).flip.obj l).map f))
      (zeroRingMap ((levelUnit (splitUnit e N m) l).app c')) := by
  match l with
  | WithInitial.of o =>
    exact CellExtension.isPushout_zeroRingMap_of_bijective
      ((levelUnit (splitUnit e N m) (WithInitial.of o)).naturality f).symm
      (bijective_splitUnit e N m o c) (bijective_splitUnit e N m o c')
  | WithInitial.star =>
    have hs : ∀ c : Under S₀,
        (levelUnit (splitUnit e N m) WithInitial.star).app c = splitUnitApp e N m c :=
      fun c => Category.comp_id _
    rw [hs, hs]
    show IsPushout _ _ (zeroRingMap (underShiftNat e N f m)) _
    by_cases hm : (m : ℤ) = 0
    · let i : CommRingCat.of c.right.obj.zeroHomology ≅ zeroRing c.right.obj :=
        (zeroClassEquiv c.right.obj).toCommRingCatIso
      let i' : CommRingCat.of c'.right.obj.zeroHomology ≅ zeroRing c'.right.obj :=
        (zeroClassEquiv c'.right.obj).toCommRingCatIso
      refine (isPushout_shiftZeroClass _ _ (ExtendedModule.map_smul _ _)
        (ExtendedModule.isSemilinearBaseChange_map _
          (zeroHomologyMap_comp_underZeroMap (e := e) f)) hm).of_iso
        i (Iso.refl _) i' (Iso.refl _) ?_ ?_ ?_ ?_
      · exact CommRingCat.hom_ext (RingHom.ext fun r =>
          (homologyZeroMap_splitUnitApp e N m c r).symm)
      · exact CommRingCat.hom_ext (RingHom.ext fun r =>
          zeroClassEquiv_zeroHomologyMap f.right.hom r)
      · exact (Category.comp_id _).trans (Category.id_comp _).symm
      · exact CommRingCat.hom_ext (RingHom.ext fun r =>
          (homologyZeroMap_splitUnitApp e N m c' r).symm)
    · exact CellExtension.isPushout_zeroRingMap_of_bijective
        ((splitUnit e N m).naturality f).symm
        (bijective_splitUnitApp e N m hm c) (bijective_splitUnitApp e N m hm c')

/-- A split extension of degree zero has a retraction on `H₀` with square-zero kernel. -/
theorem exists_retraction_shiftZeroClass (A N : Type u) [CommRing A] [Algebra k A] [AddCommGroup N]
    [Module k N] [Module A N] [Module Aᵐᵒᵖ N] [IsCentralScalar A N] [IsScalarTower k A N] {j : ℤ}
    (hj : j = 0) : ∃ π : (squareZeroShift k A N j).homologyZero →+* A,
      (∀ a, π (shiftZeroClass k A N j a) = a) ∧ ∀ x y, π x = 0 → π y = 0 → x * y = 0 := by
  let b := RingEquiv.ofBijective _
    (bijective_zeroCycleClass_shiftAllCycle (k := k) (T := A) (N := N) hj)
  refine ⟨(fstHom k A N).toRingHom.comp b.symm.toRingHom, fun a => ?_, fun x y hx hy => ?_⟩
  · show TrivSqZeroExt.fst (b.symm (shiftZeroClass k A N j a)) = a
    rw [show shiftZeroClass k A N j a = b (inl a) from
        congrArg (zeroCycleClass (squareZeroShift k A N j)) (Subtype.ext rfl),
      b.symm_apply_apply, fst_inl]
  · replace hx : TrivSqZeroExt.fst (b.symm x) = 0 := hx
    replace hy : TrivSqZeroExt.fst (b.symm y) = 0 := hy
    refine b.symm.injective ?_
    rw [map_mul, map_zero]
    exact TrivSqZeroExt.ext (by simp [hx]) (by simp [hx, hy])

/-- The kernel of an injective map is nilpotent. -/
theorem isNilpotent_ker_of_injective {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S)
    (hf : Function.Injective f) : IsNilpotent (RingHom.ker f) :=
  ⟨1, by rw [pow_one, (RingHom.injective_iff_ker_eq_bot f).1 hf, Ideal.zero_eq_bot]⟩

/-- A kernel of square zero is nilpotent. -/
theorem isNilpotent_ker_of_mul_eq_zero {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S)
    (hf : ∀ x y, f x = 0 → f y = 0 → x * y = 0) : IsNilpotent (RingHom.ker f) :=
  ⟨2, by
    rw [pow_two, Ideal.zero_eq_bot, eq_bot_iff, Ideal.mul_le]
    exact fun x hx y hy => Ideal.mem_bot.2 (hf x y (RingHom.mem_ker.1 hx) (RingHom.mem_ker.1 hy))⟩

/-- The map to the apex has a retraction on `H₀` with nilpotent kernel. -/
theorem exists_retraction_splitUnit_star (c : Under S₀) :
    ∃ π : (((splitFamily e N m).flip.obj WithInitial.star).obj c).homologyZero →+*
        c.right.obj.homologyZero,
      π.comp (homologyZeroMap ((levelUnit (splitUnit e N m) WithInitial.star).app c)) =
          RingHom.id _ ∧ IsNilpotent (RingHom.ker π) := by
  rw [show (levelUnit (splitUnit e N m) WithInitial.star).app c = splitUnitApp e N m c from
    Category.comp_id _]
  by_cases hm : (m : ℤ) = 0
  · obtain ⟨π, h₁, h₂⟩ := exists_retraction_shiftZeroClass (k := k) c.right.obj.zeroHomology
      (underModule e N c) hm
    let zc := zeroClassEquiv c.right.obj
    refine ⟨zc.toRingHom.comp π, RingHom.ext fun x => ?_,
      isNilpotent_ker_of_mul_eq_zero _ fun x y hx hy => ?_⟩
    · obtain ⟨r, rfl⟩ := zc.surjective x
      exact congrArg zc ((congrArg π (homologyZeroMap_splitUnitApp e N m c r)).trans (h₁ r))
    · exact h₂ x y (zc.injective (hx.trans (map_zero zc).symm))
        (zc.injective (hy.trans (map_zero zc).symm))
  · let r := RingEquiv.ofBijective _ (bijective_splitUnitApp e N m hm c)
    exact ⟨r.symm.toRingHom, RingHom.ext fun x => r.symm_apply_apply x,
      isNilpotent_ker_of_injective _ r.symm.injective⟩

end DerivedGeometry

end
