import Canon.Lemmas.DerivedGeometry.FlatDescent.CopowerHomology
import Canon.Lemmas.DerivedGeometry.HomotopyGroups.ToAnimatedEtale
import Canon.Lemmas.DerivedGeometry.Postnikov.Functorial
import Canon.Lemmas.DerivedGeometry.Postnikov.ZeroHomology
import Canon.Lemmas.DerivedGeometry.Postnikov.MappingSquare
import Canon.Lemmas.DerivedGeometry.Postnikov.Comparison
import Canon.Lemmas.DerivedGeometry.Postnikov.Lifting
import Canon.Lemmas.DerivedGeometry.Cells.SemifreeFactorization

/-!
# Homology of Postnikov stages and of the corners of their squares

The stage `n` has the homology of the algebra up to degree `n`, the cover of a square has that of
the smaller stage, the lower left corner has `H₀` alone, and the base has `H₀` in degree zero and
`H_{n+1}` of the algebra in degree `n + 2`.  So each of them keeps flat maps flat.

## Main results

* `CommDGAlgCat.isFlatMap_of_square`: flatness moves along comparisons of homology.
* `DerivedGeometry.isFlatMap_postnikovNat`, `DerivedGeometry.isFlatMap_coverNat`,
  `DerivedGeometry.isFlatMap_quotientNat_ann`, `DerivedGeometry.isFlatMap_baseNat`.
-/

universe u

open CategoryTheory DirectSum

noncomputable section

namespace CommDGAlgCat

variable {k : Type u} [CommRing k] {A B A' B' : CommDGAlgCat.{u} k}

set_option synthInstance.maxHeartbeats 100000 in
/-- **Flatness moves along a square** whose horizontal maps are bijective on `H₀`, when in each
degree the homology of the targets vanishes or is that of the sources in some degree, compatibly
with the maps. -/
theorem isFlatMap_of_square {u : A ⟶ A'} {u' : B ⟶ B'} {f : A ⟶ B} {g : A' ⟶ B'}
    (w : f ≫ u' = u ≫ g) (hu : Function.Bijective (homologyZeroMap u))
    (hu' : Function.Bijective (homologyZeroMap u'))
    (hH : ∀ q, (Subsingleton (A'.homologyModule q) ∧ Subsingleton (B'.homologyModule q)) ∨
      ∃ (p : ℤ) (eA : A.homologyModule p →ₛₗ[homologyZeroMap u] A'.homologyModule q)
        (eB : B.homologyModule p →ₛₗ[homologyZeroMap u'] B'.homologyModule q),
        Function.Bijective eA ∧ Function.Bijective eB ∧
        ∀ x, eB (homologyModuleMap f p x) = homologyModuleMap g q (eA x))
    (hf : IsFlatMap f) : IsFlatMap g := by
  have hw : ∀ r, homologyZeroMap u' (homologyZeroMap f r) =
      homologyZeroMap g (homologyZeroMap u r) := fun r => by
    have h := DFunLike.congr_fun (homologyZeroMap_comp f u') r
    rw [w] at h
    exact h.symm.trans (DFunLike.congr_fun (homologyZeroMap_comp u g) r)
  let eR := RingEquiv.ofBijective _ hu
  let eS := RingEquiv.ofBijective _ hu'
  refine ⟨?_, fun q => ?_⟩
  · rw [show homologyZeroMap g = eS.toRingHom.comp ((homologyZeroMap f).comp eR.symm.toRingHom) from
      RingHom.ext fun r => (congrArg (homologyZeroMap g) (eR.apply_symm_apply r).symm).trans
        (hw (eR.symm r)).symm]
    exact RingHom.Flat.respectsIso.1 _ eS (RingHom.Flat.respectsIso.2 _ eR.symm hf.1)
  · rcases hH q with ⟨_, _⟩ | ⟨p, eA, eB, hA, hB, h⟩
    · exact LinearMap.isSemilinearBaseChange_of_subsingleton _
    · exact (LinearMap.isSemilinearBaseChange_iff_of_equiv eR eS
        (AddEquiv.ofBijective eA.toAddMonoidHom hA) (AddEquiv.ofBijective eB.toAddMonoidHom hB) hw
        eA.map_smulₛₗ eB.map_smulₛₗ h).1 (hf.2 p)

/-- A square of maps gives one in homology. -/
theorem homologyModuleMap_square {u : A ⟶ A'} {u' : B ⟶ B'} {f : A ⟶ B} {g : A' ⟶ B'}
    (w : f ≫ u' = u ≫ g) (q : ℤ) (x : A.homologyModule q) :
    homologyModuleMap u' q (homologyModuleMap f q x) =
      homologyModuleMap g q (homologyModuleMap u q x) := by
  obtain ⟨z, rfl⟩ := toHomologyModule_surjective q x
  simp only [homologyModuleMap_toHomologyModule]
  exact congrArg (toHomologyModule B' q) (Subtype.ext
    (congrArg (fun F : A ⟶ B' => F.hom.toAlgHom z.1) w))

/-- Without elements in a degree there are no classes in it. -/
theorem subsingleton_homologyModule {q : ℤ} (h : ∀ a ∈ A.obj.deg q, a = 0) :
    Subsingleton (A.homologyModule q) :=
  ⟨fun x y => by
    obtain ⟨a, rfl⟩ := toHomologyModule_surjective q x
    obtain ⟨b, rfl⟩ := toHomologyModule_surjective q y
    exact congrArg _ (Subtype.ext ((h _ a.2.1).trans (h _ b.2.1).symm))⟩

/-- In degree zero a map is bijective on classes when it is on `H₀`. -/
theorem bijective_homologyModuleMap_zero {u : A ⟶ A'}
    (hu : Function.Bijective (homologyZeroMap u)) :
    Function.Bijective (homologyModuleMap u 0) := by
  have h := hu.comp (zeroDegreeClass_bijective (A := A))
  exact (Function.Bijective.of_comp_iff' (zeroDegreeClass_bijective (A := A')) _).1 h

end CommDGAlgCat

namespace DerivedGeometry

open CommDGAlgCat DGQuotient SquareZeroIdeals

variable {k : Type u} [CommRing k] {A A' : CommDGAlgCat.{u} k}
  (hA : ∀ i < 0, A.obj.deg i = ⊥) (hA' : ∀ i < 0, A'.obj.deg i = ⊥) (f : A ⟶ A')

/-- Up to degree `n` the stage `n` has the homology of the algebra. -/
theorem bijective_homologyModuleMap_postnikovMap {n : ℕ} {q : ℤ} (hq : q ≤ n) :
    Function.Bijective (homologyModuleMap (postnikovMap hA n) q) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun x hx => ?_, fun y => ?_⟩
  · obtain ⟨z, rfl⟩ := toHomologyModule_surjective q x
    rw [homologyModuleMap_toHomologyModule, toHomologyModule_eq_zero_iff] at hx
    obtain ⟨w, hw, hdw⟩ := hx
    obtain ⟨w', hw', rfl⟩ := exists_eq_postnikovMap hA hw
    have hd : A.obj.d w' ∈ A.obj.deg q := by simpa using A.obj.d_mem hw'
    have h : z.1 - A.obj.d w' ∈ postnikovDeg A n q :=
      (postnikovMap_eq_zero_iff hA (sub_mem z.2.1 hd)).1
        (by rw [map_sub, (postnikovMap hA n).hom.map_d, hdw, sub_self])
    refine (toHomologyModule_eq_zero_iff z).2 ?_
    rcases hq.lt_or_eq with hq | rfl
    · exact ⟨w', hw', (sub_eq_zero.1 (eq_zero_of_mem_postnikovDeg hq h)).symm⟩
    · rw [postnikovDeg_self] at h
      obtain ⟨c, hc, hdc⟩ := h
      exact ⟨w' + c, add_mem hw' hc, by rw [map_add, hdc, add_sub_cancel]⟩
  · obtain ⟨z, rfl⟩ := toHomologyModule_surjective q y
    obtain ⟨a, ha, haz⟩ := exists_eq_postnikovMap hA z.2.1
    have hda : A.obj.d a = 0 := eq_zero_of_mem_postnikovDeg (show q - 1 < n by omega)
      ((postnikovMap_eq_zero_iff hA (A.obj.d_mem ha)).1
        (((postnikovMap hA n).hom.map_d a).trans ((congrArg _ haz).trans z.2.2)))
    exact ⟨toHomologyModule A q ⟨a, ha, hda⟩, (homologyModuleMap_toHomologyModule _ q _).trans
      (congrArg _ (Subtype.ext haz))⟩

/-- The stages keep flat maps flat. -/
theorem isFlatMap_postnikovNat (n : ℕ) (hf : IsFlatMap f) :
    IsFlatMap (postnikovNat hA hA' f n) := by
  refine isFlatMap_of_square (postnikovMap_postnikovNat hA hA' f n).symm
    (bijective_homologyZeroMap_postnikovMap hA n) (bijective_homologyZeroMap_postnikovMap hA' n)
    (fun q => ?_) hf
  by_cases hq : q ≤ (n : ℤ)
  · exact Or.inr ⟨q, (homologyModuleMap (postnikovMap hA n) q),
      (homologyModuleMap (postnikovMap hA' n) q),
      bijective_homologyModuleMap_postnikovMap hA hq,
      bijective_homologyModuleMap_postnikovMap hA' hq,
      homologyModuleMap_square (postnikovMap_postnikovNat hA hA' f n).symm q⟩
  · exact Or.inl ⟨subsingleton_homologyModule fun _ => eq_zero_of_lt_deg hA (lt_of_not_ge hq),
      subsingleton_homologyModule fun _ => eq_zero_of_lt_deg hA' (lt_of_not_ge hq)⟩

variable (n : ℕ)

/-- The cover of a step is bijective on homology to the smaller stage. -/
theorem isHomologyBijective_toQuot_forget :
    IsHomologyBijective ((postnikovSquareZero hA n).toQuot ≫ postnikovForget hA n) :=
  (isHomologyBijective_of_surjective _ (postnikovSquareZero hA n).toQuot_surjective
    fun _ ha hda => (postnikovSquareZero hA n).exists_toQuot_primitive' ha hda).trans
    (isHomologyBijective_of_surjective _ (postnikovForget_surjective hA n)
      fun _ ha hda => exists_postnikovForget_primitive' hA ha hda)

/-- The covers keep flat maps flat. -/
theorem isFlatMap_coverNat (hf : IsFlatMap f) :
    IsFlatMap (coverNat (postnikovNat hA hA' f (n + 1))
      (map_mem_postnikovSquareZero_ker hA hA' f n)) := by
  refine IsFlatMap.of_comp_bijective (isHomologyBijective_toQuot_forget hA' n) ?_
  have e : coverNat (postnikovNat hA hA' f (n + 1)) (map_mem_postnikovSquareZero_ker hA hA' f n) ≫
      (postnikovSquareZero hA' n).toQuot ≫ postnikovForget hA' n =
      ((postnikovSquareZero hA n).toQuot ≫ postnikovForget hA n) ≫ postnikovNat hA hA' f n := by
    rw [coverNat_toQuot_assoc, Category.assoc]
    refine congrArg ((postnikovSquareZero hA n).toQuot ≫ ·) (DGQuotient.hom_ext ?_)
    rw [commQuotientMap_quotientNat_assoc, commQuotientMap_postnikovForget,
      commQuotientMap_postnikovForget_assoc]
    exact postnikovNat_step hA hA' f n
  rw [e]
  exact (isFlatMap_of_isHomologyBijective (isHomologyBijective_toQuot_forget hA n)).comp
    (isFlatMap_postnikovNat hA hA' f n hf)

/-- The map to the lower left corner of a square. -/
abbrev annMap : A ⟶ commQuotient (postnikovSquareZero hA n).isDGIdeal_ann :=
  postnikovMap hA (n + 1) ≫ commQuotientMap (postnikovSquareZero hA n).isDGIdeal_ann

/-- The lower left corner lives in degree zero. -/
theorem eq_zero_of_mem_annQuotient {q : ℤ} (hq : q ≠ 0)
    {x : (commQuotient (postnikovSquareZero hA n).isDGIdeal_ann).obj.carrier}
    (hx : x ∈ (commQuotient (postnikovSquareZero hA n).isDGIdeal_ann).obj.deg q) : x = 0 := by
  obtain ⟨y, hy, rfl⟩ := exists_commQuotientMap_eq hx
  exact commQuotientMap_eq_zero_iff.2 (mem_ann_of_ne_zero hA hq hy)

/-- The map to the lower left corner is bijective on `H₀`. -/
theorem bijective_homologyZeroMap_annMap :
    Function.Bijective (homologyZeroMap (annMap hA n)) := by
  refine bijective_homologyZeroMap _ (fun b => ?_) fun a ha => ?_
  · obtain ⟨y, hy, hyb⟩ := exists_commQuotientMap_eq b.2.1
    obtain ⟨a, ha, rfl⟩ := exists_eq_postnikovMap hA hy
    refine ⟨⟨a, ha, eq_zero_of_connective hA (by omega) (A.obj.d_mem ha)⟩, ?_⟩
    show (commQuotientMap _).hom.toAlgHom ((postnikovMap hA (n + 1)).hom.toAlgHom a) - b.1 ∈ _
    rw [hyb, sub_self]
    exact zero_mem _
  · obtain ⟨w, hw, hdw⟩ := ha
    rw [eq_zero_of_mem_annQuotient hA n (by omega) hw, map_zero] at hdw
    obtain ⟨v, hv, hdv⟩ :=
      mem_boundaries_of_mem_ann hA a.2.1 (commQuotientMap_eq_zero_iff.1 hdw.symm)
    exact ⟨v, by simpa using hv, hdv⟩

/-- The maps to the lower left corners are natural. -/
theorem annMap_quotientNat : f ≫ annMap hA' n = annMap hA n ≫
    quotientNat (postnikovSquareZero hA n).isDGIdeal_ann (postnikovSquareZero hA' n).isDGIdeal_ann
      (postnikovNat hA hA' f (n + 1)) (map_mem_postnikovSquareZero_ann hA hA' f n) := by
  rw [Category.assoc, commQuotientMap_quotientNat, postnikovMap_postnikovNat_assoc]

/-- The lower left corners keep flat maps flat. -/
theorem isFlatMap_quotientNat_ann (hf : IsFlatMap f) :
    IsFlatMap (quotientNat (postnikovSquareZero hA n).isDGIdeal_ann
      (postnikovSquareZero hA' n).isDGIdeal_ann (postnikovNat hA hA' f (n + 1))
      (map_mem_postnikovSquareZero_ann hA hA' f n)) := by
  refine isFlatMap_of_square (annMap_quotientNat hA hA' f n)
    (bijective_homologyZeroMap_annMap hA n) (bijective_homologyZeroMap_annMap hA' n)
    (fun q => ?_) hf
  by_cases hq : q = 0
  · subst hq
    exact Or.inr ⟨0, (homologyModuleMap (annMap hA n) 0),
      (homologyModuleMap (annMap hA' n) 0),
      bijective_homologyModuleMap_zero (bijective_homologyZeroMap_annMap hA n),
      bijective_homologyModuleMap_zero (bijective_homologyZeroMap_annMap hA' n),
      homologyModuleMap_square (annMap_quotientNat hA hA' f n) 0⟩
  · exact Or.inl ⟨subsingleton_homologyModule fun _ => eq_zero_of_mem_annQuotient hA n hq,
      subsingleton_homologyModule fun _ => eq_zero_of_mem_annQuotient hA' n hq⟩

/-- The map to the base of a square. -/
abbrev baseMap : A ⟶ (postnikovSquareZero hA n).base :=
  annMap hA n ≫ (postnikovSquareZero hA n).bottom

/-- The second coefficient of a homogeneous element of the cover. -/
theorem coverVal_snd_mem_topCycles {q : ℤ} {c : (postnikovSquareZero hA n).cover.obj.carrier}
    (hc : c ∈ (postnikovSquareZero hA n).cover.obj.deg q) :
    ((postnikovSquareZero hA n).coverVal c).snd ∈ topCycles hA n (q - 1) :=
  mem_of_mem_homogeneousIdeal (hl := mul_mem_topCycles hA n) (hr := mul_mem_topCycles' hA n)
    (topCycles_le hA n) hc.2 ((postnikovSquareZero hA n).coverVal_snd_mem c)

/-- Away from degrees zero and `n + 2` the base is zero. -/
theorem eq_zero_of_mem_base {q : ℤ} (h₀ : q ≠ 0) (h₂ : q ≠ n + 2)
    {x : (postnikovSquareZero hA n).base.obj.carrier}
    (hx : x ∈ (postnikovSquareZero hA n).base.obj.deg q) : x = 0 := by
  obtain ⟨c, hc, rfl⟩ := exists_commQuotientMap_eq hx
  refine commQuotientMap_eq_zero_iff.2 ((postnikovSquareZero hA n).mem_coverAnn.2
    ⟨mem_ann_of_ne_zero hA h₀ hc.1, ?_⟩)
  obtain h | ⟨h, -⟩ := mem_topCycles hA (coverVal_snd_mem_topCycles hA n hc)
  · exact h
  · omega

/-- The zero section is bijective on `H₀`. -/
theorem bijective_homologyZeroMap_baseMap :
    Function.Bijective (homologyZeroMap (baseMap hA n)) := by
  rw [homologyZeroMap_comp, RingHom.coe_comp]
  refine Function.Bijective.comp ⟨?_, fun y => ?_⟩ (bijective_homologyZeroMap_annMap hA n)
  · refine Function.LeftInverse.injective
      (g := homologyZeroMap (postnikovSquareZero hA n).baseRetraction) fun x => ?_
    obtain ⟨c, rfl⟩ := zeroCycleClass_surjective x
    rw [homologyZeroMap_zeroCycleClass, homologyZeroMap_zeroCycleClass]
    refine congrArg (zeroCycleClass (commQuotient (postnikovSquareZero hA n).isDGIdeal_ann))
      (Subtype.ext ?_)
    exact congrArg
      (fun F : commQuotient (postnikovSquareZero hA n).isDGIdeal_ann ⟶ _ => F.hom.toAlgHom c.1)
      (postnikovSquareZero hA n).bottom_baseRetraction
  · obtain ⟨c, rfl⟩ := zeroCycleClass_surjective y
    refine ⟨zeroCycleClass (commQuotient (postnikovSquareZero hA n).isDGIdeal_ann)
        (zeroCyclesMap (postnikovSquareZero hA n).baseRetraction c), ?_⟩
    rw [homologyZeroMap_zeroCycleClass]
    exact congrArg (zeroCycleClass (postnikovSquareZero hA n).base)
      (Subtype.ext (bottom_baseRetraction_eq hA (by omega) c.2.1))

/-- A cycle of the top degree, as an element of the cover. -/
theorem mem_ker_of_cycle (z : homogeneousCycles (postnikov hA (n + 1)) ((n : ℤ) + 1)) :
    z.1 ∈ (postnikovSquareZero hA n).ker :=
  show z.1 ∈ homogeneousIdeal (topCycles hA n) (mul_mem_topCycles hA n) (mul_mem_topCycles' hA n)
  from mem_homogeneousIdeal_of_mem (i := (n : ℤ) + 1) (by
    rw [topCycles, if_pos rfl]
    exact ⟨z.2.1, z.2.2⟩)

/-- A cycle `b` of the top degree gives the cycle `e b` of the base. -/
def baseCycle (z : homogeneousCycles (postnikov hA (n + 1)) ((n : ℤ) + 1)) :
    homogeneousCycles (postnikovSquareZero hA n).base ((n : ℤ) + 2) :=
  ⟨(postnikovSquareZero hA n).toBase.hom.toAlgHom
      ((postnikovSquareZero hA n).coverMk 0 z.1 (mem_ker_of_cycle hA n z)),
    (postnikovSquareZero hA n).toBase.hom.map_mem ⟨zero_mem _, by
      show z.1 ∈ (postnikov hA (n + 1)).obj.deg ((n : ℤ) + 2 - 1)
      rw [show (n : ℤ) + 2 - 1 = n + 1 by omega]
      exact z.2.1⟩,
    by
      show (postnikovSquareZero hA n).base.obj.d _ = 0
      rw [← (postnikovSquareZero hA n).toBase.hom.map_d]
      refine commQuotientMap_eq_zero_iff.2 ((postnikovSquareZero hA n).mem_coverAnn.2 ⟨?_, ?_⟩)
      · show (postnikov hA (n + 1)).obj.d 0 + 1 * z.1 ∈ (postnikovSquareZero hA n).ann
        rw [map_zero, zero_add, one_mul]
        exact mem_ann_of_ne_zero hA (by omega) z.2.1
      · show -(postnikov hA (n + 1)).obj.d z.1 = 0
        rw [show (postnikov hA (n + 1)).obj.d z.1 = 0 from z.2.2, neg_zero]⟩

/-- The classes of degree `n + 1` of the stage as classes of degree `n + 2` of the base. -/
def baseClass : homogeneousCycles (postnikov hA (n + 1)) ((n : ℤ) + 1) →+
    (postnikovSquareZero hA n).base.homologyModule ((n : ℤ) + 2) :=
  (toHomologyModule _ _).comp
    { toFun := baseCycle hA n
      map_zero' := Subtype.ext (map_zero (postnikovSquareZero hA n).toBase.hom.toAlgHom)
      map_add' := fun z z' => Subtype.ext (by
        refine (congrArg (postnikovSquareZero hA n).toBase.hom.toAlgHom
          ((postnikovSquareZero hA n).cover_ext ?_ ?_)).trans
            (map_add (postnikovSquareZero hA n).toBase.hom.toAlgHom _ _)
        · exact (add_zero (0 : (postnikov hA (n + 1)).obj.carrier)).symm
        · rfl) }

/-- The classes of degree `n + 2` of the base are the cycles of degree `n + 1` of the stage. -/
theorem bijective_baseClass : Function.Bijective (baseClass hA n) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun z hz => ?_, fun y => ?_⟩
  · replace hz : toHomologyModule (postnikovSquareZero hA n).base _ (baseCycle hA n z) = 0 := hz
    obtain ⟨w, hw, hdw⟩ := (toHomologyModule_eq_zero_iff (baseCycle hA n z)).1 hz
    rw [eq_zero_of_mem_base hA n (by omega) (by omega) hw, map_zero] at hdw
    exact Subtype.ext ((postnikovSquareZero hA n).mem_coverAnn.1
      (commQuotientMap_eq_zero_iff.1 hdw.symm)).2
  · obtain ⟨x, rfl⟩ := toHomologyModule_surjective _ y
    obtain ⟨c, hc, hcx⟩ := exists_commQuotientMap_eq x.2.1
    have hb := coverVal_snd_mem_topCycles hA n hc
    rw [show (n : ℤ) + 2 - 1 = n + 1 by omega, topCycles, if_pos rfl] at hb
    refine ⟨⟨_, hb.1, hb.2⟩, ?_⟩
    show toHomologyModule (postnikovSquareZero hA n).base _ (baseCycle hA n _) = _
    refine congrArg (toHomologyModule (postnikovSquareZero hA n).base ((n : ℤ) + 2))
      (Subtype.ext ?_)
    refine Eq.trans ?_ hcx
    refine sub_eq_zero.1 ((map_sub _ _ _).symm.trans (commQuotientMap_eq_zero_iff.2
      ((postnikovSquareZero hA n).mem_coverAnn.2 ⟨?_, sub_self _⟩)))
    show 0 - ((postnikovSquareZero hA n).coverVal c).fst ∈ _
    exact sub_mem (zero_mem _) (mem_ann_of_ne_zero hA (by omega) hc.1)

set_option synthInstance.maxHeartbeats 100000 in
/-- A class of degree zero acts on `e b` through `b`. -/
theorem baseClass_mul (z : homogeneousCycles A ((n : ℤ) + 1)) (c : zeroCycles A) :
    baseClass hA n ⟨_, map_mem_cycles (postnikovMap hA (n + 1)) (mul_zeroCycle_mem_cycles z.2 c)⟩ =
      zeroCycleClass (postnikovSquareZero hA n).base (zeroCyclesMap (baseMap hA n) c) •
        baseClass hA n ⟨_, map_mem_cycles (postnikovMap hA (n + 1)) z.2⟩ := by
  show toHomologyModule (postnikovSquareZero hA n).base _ (baseCycle hA n _) =
    _ • toHomologyModule (postnikovSquareZero hA n).base _ (baseCycle hA n _)
  refine Eq.trans (congrArg (toHomologyModule (postnikovSquareZero hA n).base ((n : ℤ) + 2))
      (Subtype.ext ?_))
    (toHomologyModule_mul _ (baseCycle hA n _) _)
  refine (congrArg (postnikovSquareZero hA n).toBase.hom.toAlgHom
    ((postnikovSquareZero hA n).cover_ext ?_ ?_)).trans (map_mul
      (postnikovSquareZero hA n).toBase.hom.toAlgHom _
      ((postnikovSquareZero hA n).incl.hom.toAlgHom
        ((postnikovMap hA (n + 1)).hom.toAlgHom c.1)))
  · exact (zero_mul _).symm
  · show (postnikovMap hA (n + 1)).hom.toAlgHom (z.1 * c.1) =
      (postnikovMap hA (n + 1)).hom.toAlgHom z.1 * (postnikovMap hA (n + 1)).hom.toAlgHom c.1 +
        Twist.twist _ 0 * 0
    rw [map_mul, mul_zero, add_zero]

/-- In the top degree of a stage every class is one cycle. -/
def topClassEquiv : homogeneousCycles (postnikov hA (n + 1)) ((n : ℤ) + 1) ≃+
    (postnikov hA (n + 1)).homologyModule ((n : ℤ) + 1) :=
  AddEquiv.ofBijective (toHomologyModule _ _) <| by
    refine ⟨(injective_iff_map_eq_zero _).2 fun z hz => ?_, toHomologyModule_surjective _⟩
    obtain ⟨w, hw, hdw⟩ := (toHomologyModule_eq_zero_iff z).1 hz
    rw [eq_zero_of_lt_deg hA (by push_cast; omega) hw, map_zero] at hdw
    exact Subtype.ext hdw.symm

/-- The classes of degree `n + 1` of the algebra as classes of degree `n + 2` of the base,
additively. -/
def baseClassHom : A.homologyModule ((n : ℤ) + 1) →+
    (postnikovSquareZero hA n).base.homologyModule ((n : ℤ) + 2) :=
  ((baseClass hA n).comp (topClassEquiv hA n).symm.toAddMonoidHom).comp
    (homologyModuleMap (postnikovMap hA (n + 1)) ((n : ℤ) + 1)).toAddMonoidHom

/-- The map on the class of a cycle. -/
theorem baseClassHom_toHomologyModule (z : homogeneousCycles A ((n : ℤ) + 1)) :
    baseClassHom hA n (toHomologyModule A _ z) =
      baseClass hA n ⟨_, map_mem_cycles (postnikovMap hA (n + 1)) z.2⟩ :=
  congrArg (baseClass hA n) ((topClassEquiv hA n).symm_apply_apply
    ⟨_, map_mem_cycles (postnikovMap hA (n + 1)) z.2⟩)

/-- The map to the classes of degree `n + 2` of the base is bijective. -/
theorem bijective_baseClassHom : Function.Bijective (baseClassHom hA n) :=
  ((bijective_baseClass hA n).comp (topClassEquiv hA n).symm.bijective).comp
    (bijective_homologyModuleMap_postnikovMap hA (n := n + 1) (q := (n : ℤ) + 1)
      (by push_cast; omega))

set_option synthInstance.maxHeartbeats 100000 in
-- unifying the scalar actions on the two homology modules is slow
set_option maxHeartbeats 800000 in
/-- The map to the classes of the base on a multiple of a class. -/
theorem baseClassHom_smul (c : zeroCycles A) (z : homogeneousCycles A ((n : ℤ) + 1)) :
    baseClassHom hA n (zeroCycleClass A c • toHomologyModule A ((n : ℤ) + 1) z) =
      zeroCycleClass (postnikovSquareZero hA n).base (zeroCyclesMap (baseMap hA n) c) •
        baseClassHom hA n (toHomologyModule A ((n : ℤ) + 1) z) := by
  rw [← toHomologyModule_mul, baseClassHom_toHomologyModule, baseClassHom_toHomologyModule]
  exact baseClass_mul hA n z c

set_option synthInstance.maxHeartbeats 100000 in
/-- The classes of degree `n + 1` of the algebra as classes of degree `n + 2` of the base. -/
def baseClassMap : A.homologyModule ((n : ℤ) + 1) →ₛₗ[homologyZeroMap (baseMap hA n)]
    (postnikovSquareZero hA n).base.homologyModule ((n : ℤ) + 2) where
  toFun := baseClassHom hA n
  map_add' := map_add (baseClassHom hA n)
  map_smul' r x := by
    obtain ⟨z, rfl⟩ := toHomologyModule_surjective _ x
    obtain ⟨c, rfl⟩ := zeroCycleClass_surjective r
    exact baseClassHom_smul hA n c z

set_option synthInstance.maxHeartbeats 100000 in
/-- The maps to the classes of the bases are natural. -/
theorem baseClassMap_natural (x : A.homologyModule ((n : ℤ) + 1)) :
    baseClassMap hA' n (homologyModuleMap f _ x) =
      homologyModuleMap (baseNat (postnikovNat hA hA' f (n + 1))
        (map_mem_postnikovSquareZero_ker hA hA' f n)
        (map_mem_postnikovSquareZero_ann hA hA' f n)) _ (baseClassMap hA n x) := by
  obtain ⟨z, rfl⟩ := toHomologyModule_surjective _ x
  rw [homologyModuleMap_toHomologyModule]
  refine (baseClassHom_toHomologyModule hA' n _).trans (Eq.trans ?_
    (congrArg _ (baseClassHom_toHomologyModule hA n z)).symm)
  refine Eq.trans ?_ (homologyModuleMap_toHomologyModule _ _ (baseCycle hA n _)).symm
  refine congrArg (toHomologyModule (postnikovSquareZero hA' n).base ((n : ℤ) + 2))
    (Subtype.ext ?_)
  refine congrArg (postnikovSquareZero hA' n).toBase.hom.toAlgHom
    ((postnikovSquareZero hA' n).cover_ext (map_zero _).symm ?_)
  exact (congrArg (fun F : A ⟶ postnikov hA' (n + 1) => F.hom.toAlgHom z.1)
    (postnikovMap_postnikovNat hA hA' f (n + 1))).symm

/-- The maps to the bases are natural. -/
theorem baseMap_baseNat : f ≫ baseMap hA' n = baseMap hA n ≫
    baseNat (postnikovNat hA hA' f (n + 1)) (map_mem_postnikovSquareZero_ker hA hA' f n)
      (map_mem_postnikovSquareZero_ann hA hA' f n) := by
  rw [← Category.assoc, annMap_quotientNat hA hA' f n]
  refine ((Category.assoc _ _ _).trans (congrArg (annMap hA n ≫ ·) ?_)).trans
    (Category.assoc _ _ _).symm
  exact (bottom_baseNat _ _ _).symm

set_option synthInstance.maxHeartbeats 100000 in
/-- The bases keep flat maps flat. -/
theorem isFlatMap_baseNat (hf : IsFlatMap f) :
    IsFlatMap (baseNat (postnikovNat hA hA' f (n + 1))
      (map_mem_postnikovSquareZero_ker hA hA' f n)
      (map_mem_postnikovSquareZero_ann hA hA' f n)) := by
  refine isFlatMap_of_square (baseMap_baseNat hA hA' f n)
    (bijective_homologyZeroMap_baseMap hA n) (bijective_homologyZeroMap_baseMap hA' n)
    (fun q => ?_) hf
  by_cases h₀ : q = 0
  · subst h₀
    exact Or.inr ⟨0, (homologyModuleMap (baseMap hA n) 0),
      (homologyModuleMap (baseMap hA' n) 0),
      bijective_homologyModuleMap_zero (bijective_homologyZeroMap_baseMap hA n),
      bijective_homologyModuleMap_zero (bijective_homologyZeroMap_baseMap hA' n),
      homologyModuleMap_square (baseMap_baseNat hA hA' f n) 0⟩
  by_cases h₂ : q = (n : ℤ) + 2
  · subst h₂
    exact Or.inr ⟨_, baseClassMap hA n, baseClassMap hA' n, bijective_baseClassHom hA n,
      bijective_baseClassHom hA' n, baseClassMap_natural hA hA' f n⟩
  · exact Or.inl ⟨subsingleton_homologyModule fun _ => eq_zero_of_mem_base hA n h₀ h₂,
      subsingleton_homologyModule fun _ => eq_zero_of_mem_base hA' n h₀ h₂⟩

end DerivedGeometry

end
