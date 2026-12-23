/-
The weight filtrations of a smooth hypercovering and of its truncation agree.
-/
import Canon.Lemmas.DeligneWeight.Descent.LocallyContractible
import Canon.Lemmas.DeligneWeight.Descent.OpenLevels
import Canon.Lemmas.DeligneWeight.SheafForm.Classes
import Canon.Lemmas.DeligneWeight.SheafForm.ConstantSections
import Canon.Lemmas.DeligneWeight.SheafForm.Existence
import Canon.Lemmas.DeligneWeight.SheafForm.SingularSections
import Canon.Lemmas.DeligneWeight.SheafForm.TotalSections
import Canon.Lemmas.DeligneWeight.Total.Augmentation
import Canon.Lemmas.DeligneWeight.Total.Cochain
import Canon.Lemmas.DeligneWeight.Total.OpenPart
import Canon.FurtherNotions.DeligneWeight.TruncatedHypercovering

/-!
# The weight filtration of a truncated hypercovering

Deligne's weight filtration is defined by Godement's resolutions on all levels of a smooth
hypercovering `S`, and that of the library by singular cochains and Čech coverings on the first
levels.  On each level both compute `R j_* ℚ` with its canonical truncations, by the derived
sections of the presheaves of singular cochains.  So the two filtrations agree.

## Main result

* `FurtherNotions.DeligneWeight.weightFiltration_truncate`
-/

open AlgebraicTopology ComparisonTheorems.DeligneWeight CategoryTheory FarTopology.CochainSheaf Opposite
  FurtherNotions.WeightFiltration TopologicalSpace Topology

noncomputable section

namespace FurtherNotions.DeligneWeight

attribute [local instance] Module.Grassmannian.classicalTopology

variable {M : Type} [TopologicalSpace M] {X : ComplexVariety M} (S : SmoothHypercovering X) {i : ℕ}

variable (M) in
/-- The map of `M` to a point. -/
abbrev toPoint : Arrow TopCat.{0} :=
  Arrow.mk (TopCat.ofHom (⟨fun _ => PUnit.unit, continuous_const⟩ : C(M, PUnit.{1})))

variable (i) in
/-- The map of the level `0` to the variety. -/
def toBaseMap : (inclusions S (i + 2)).obj ⟨0, by omega⟩ ⟶ toPoint M :=
  Arrow.homMk (S.augmentation 0) (TopCat.ofHom ⟨fun _ => PUnit.unit, continuous_const⟩) rfl

variable (i) in
theorem face_toBaseMap : (inclusions S (i + 2)).face 0 (by omega) 0 ≫ toBaseMap S i =
    (inclusions S (i + 2)).face 0 (by omega) 1 ≫ toBaseMap S i := rfl

instance (p : Fin (i + 2)) : T2Space ((inclusions S (i + 2)).obj p).right :=
  inferInstanceAs (T2Space (S.level p).points)

instance (p : Fin (i + 2)) : ParacompactSpace ((inclusions S (i + 2)).obj p).right :=
  inferInstanceAs (ParacompactSpace (S.level p).points)

/-! ### The classes of singular cochains -/

/-- The weights of the truncated hypercovering are those of the singular cochains. -/
theorem mem_weightLE_iff_hasWeight {k : ℕ} {a : singularCocyclesB ℚ M ℚ i} :
    Submodule.mkQ _ a ∈ (S.truncate (i + 1)).weightLE k ↔
      (singularFunctor ℚ).HasWeight (face_toBaseMap S i) i (k - i)
        (Pi.single i a.1 : ∀ q, singularCochain M ℚ q) := by
  have h : cochainEquiv (S.truncate (i + 1)) ((S.truncate (i + 1)).pullback i a) =
      ((singularFunctor ℚ).levels (inclusions S (i + 2))).constHom.total
        ((singularFunctor ℚ).augment (face_toBaseMap S i)
          (Pi.single i a.1 : ∀ q, singularCochain M ℚ q)) := by
    refine (cochainEquiv_pullback _).trans ?_
    funext ⟨p, hp⟩
    cases p with
    | zero =>
      refine (Pi.single_eq_same (0 : Fin (i + 2)) _).trans (congrArg (LocalComplex.cechConst _)
        (funext fun q => (Pi.apply_single (fun q (a : singularCochain M ℚ q) =>
          singularCochainMap ℤ ℚ q (S.truncate (i + 1)).openPartMap a)
            (fun q => map_zero _) i a.1 q).symm))
    | succ p =>
      exact (Pi.single_eq_of_ne (by simp) _).trans (map_zero (LocalComplex.cechConst _)).symm
  constructor
  · intro ha
    obtain ⟨z, hz, hza⟩ := exists_sub_mem_of_mem_weightLE ha
    exact ⟨i, FilteredComplex.mem_coboundaries.2 ⟨z, hz, by rwa [← h]⟩⟩
  · rintro ⟨m', ha⟩
    obtain ⟨z, -, hza⟩ := FilteredComplex.mem_coboundaries.1 ha
    exact mem_weightLE_of_sub_mem (z := z) (by rwa [h])

/-- The smooth levels are metrizable. -/
theorem metrizableSpace_openPart (p : ℕ) : MetrizableSpace (S.openPart p) := by
  obtain ⟨n, P, -, ⟨e⟩⟩ :=
    (S.level p).isZariskiClosed.exists_homeomorph_zeroSet (Module.finBasis ℂ _)
  exact (e.isEmbedding.comp
    ((S.truncate p).isOpenEmbedding_openPart (Fin.last p)).isEmbedding).metrizableSpace

/-- The smooth levels are locally contractible. -/
theorem locallyContractibleSpace_openPart (p : ℕ) : LocallyContractibleSpace (S.openPart p) := by
  have : StronglyLocallyContractibleSpace ((S.truncate p).levels.obj (Fin.last p)).points :=
    stronglyLocallyContractibleSpace_of_charts fun x =>
      let ⟨d, e, hx, _⟩ := exists_isHolomorphicChart (S.level p).isNonsingular x
      ⟨d, e, hx⟩
  have : StronglyLocallyContractibleSpace (S.openPart p) :=
    ((S.truncate p).isOpenEmbedding_openPart (Fin.last p)).stronglyLocallyContractibleSpace
  exact StronglyLocallyContractibleSpace.locallyContractible (X := S.openPart p)

theorem isBoundedBelow_singularFunctor (j : Arrow TopCat.{0}) :
    ((singularFunctor ℚ).obj j).IsBoundedBelow :=
  LocalComplex.IsBoundedBelow.truncate fun _ => ⟨0, fun _ _ hn a ha => by
    rw [show a = 0 from funext fun q => (LocalComplex.mem_singular.1 ha).1 q (by omega)]
    exact zero_mem _⟩

theorem isBoundedBelow_nearFunctor (j : Arrow TopCat.{0}) : (nearFunctor.obj j).IsBoundedBelow :=
  LocalComplex.IsBoundedBelow.truncate fun _ => ⟨0, fun _ _ hn a ⟨_, _, _, ha⟩ => by
    rw [show a = 0 from funext fun q => (LocalComplex.mem_singular.1 ha).1 q (by omega)]
    exact zero_mem _⟩

theorem isBoundedBelow_cochainFunctor (j : Arrow TopCat.{0}) :
    (cochainFunctor.obj j).IsBoundedBelow :=
  LocalComplex.IsBoundedBelow.truncate fun m =>
    (isBoundedBelow_derivedSections (cochainPresheafD_comp j.left) coarseSteps m).imp
      fun _ h _ => h _

theorem isBoundedBelow_sectionsFunctor (j : Arrow TopCat.{0}) :
    (sectionsFunctor.obj j).IsBoundedBelow :=
  LocalComplex.IsBoundedBelow.truncate fun _ => ⟨0, fun _ _ hn a ha => by
    rw [show a = 0 from funext fun q => (ha q).1 (by omega)]
    exact zero_mem _⟩

theorem isBoundedBelow_derivedFunctor (j : Arrow TopCat.{0}) :
    (derivedFunctor.obj j).IsBoundedBelow :=
  isBoundedBelow_derivedSections (derivedImageCoboundary_comp j) canonicalSteps

theorem single_mem_nearFunctor (j : Arrow TopCat.{0}) (a : singularCochain j.left ℚ i) :
    (Pi.single i a : ∀ q, singularCochain j.left ℚ q) ∈
      (nearFunctor.obj j).P Set.univ i (i + 1) :=
  LocalComplex.mem_truncate_of_lt ((mem_nearSingular isOpen_univ).2 (LocalComplex.mem_singular.2
    ⟨single_mem_singularDegree a, fun h => (h.ne rfl).elim⟩)) (by omega)

/-- The weights of singular cochains are those of their germs in the derived sections. -/
theorem hasWeight_singular_iff {m : ℤ} {a : singularCochain M ℚ i}
    (ha : singularCoboundary ℚ M ℚ i a = 0) :
    (singularFunctor ℚ).HasWeight (face_toBaseMap S i) i m
        (Pi.single i a : ∀ q, singularCochain M ℚ q) ↔
      cochainFunctor.HasWeight (face_toBaseMap S i) i m
        (familyGerms (TopCat.of M) (Pi.single i a)) := by
  have hz := single_mem_nearFunctor (toPoint M) a
  have hdz : (nearFunctor.obj (toPoint M)).d (Pi.single i a : ∀ q, singularCochain M ℚ q) = 0 :=
    (singularD_single a).trans ((congrArg (Pi.single (i + 1)) ha).trans (Pi.single_zero _))
  have h₁ := MapFunctor.hasWeight_app_iff (face_toBaseMap S i) (m := m) (φ := nearToSingular)
    (fun p => isLocalQuasiIso_nearToSingular _) (fun _ => isBoundedBelow_nearFunctor _)
      (fun _ => isBoundedBelow_singularFunctor _) hz hdz
  have h₂ := MapFunctor.hasWeight_app_iff (face_toBaseMap S i) (m := m) (φ := nearToCochain)
    (fun p => by
      have : MetrizableSpace ((inclusions S (i + 2)).obj p).left := metrizableSpace_openPart S p
      refine isLocalQuasiIso_nearToCochain _ fun V => ?_
      have : MetrizableSpace V := IsEmbedding.subtypeVal.metrizableSpace
      let := metrizableSpaceMetric V
      infer_instance) (fun _ => isBoundedBelow_nearFunctor _)
      (fun _ => isBoundedBelow_cochainFunctor _) hz hdz
  exact h₁.trans h₂.symm

/-! ### The classes of the constant sheaf -/

/-- A section of Godement's resolution of `ℚ` on `M` as a family of sections of all degrees. -/
abbrev sectionFamily (s : (godement (constantPresheaf (TopCat.of M)) (i + 1)).obj (op ⊤)) :
    ∀ q, (derivedImage (toPoint M) q).obj (op ⊤) :=
  Pi.single (M := fun q => (derivedImage (toPoint M) q).obj (op ⊤)) i s

theorem apply_sectionFamily {B : ℕ → Type} [∀ q, Zero (B q)]
    (f : ∀ q, (derivedImage (toPoint M) q).obj (op ⊤) → B q) (hf : ∀ q, f q 0 = 0)
    (s : (godement (constantPresheaf (TopCat.of M)) (i + 1)).obj (op ⊤)) (q : ℕ) :
    f q (sectionFamily s q) = (Pi.single i (f i s) : ∀ q, B q) q :=
  Pi.apply_single f hf i s q

/-- The weights of the cocycles of the constant sheaf in the derived sections of the singular
cochains are those of Deligne's complex. -/
theorem hasWeight_constant_iff {m : ℤ}
    {s : (godement (constantPresheaf (TopCat.of M)) (i + 1)).obj (op ⊤)}
    (hs : (godementCoboundary (constantPresheaf (TopCat.of M)) (i + 1)).app (op ⊤) s = 0) :
    cochainFunctor.HasWeight (face_toBaseMap S i) i m
        ((constantsToCochains.app (toPoint M)).f (sectionFamily s)) ↔
      S.pullback i s ∈ S.weightSubcomplex m ⊔ LinearMap.range S.coboundary := by
  have hz : sectionFamily s ∈ (sectionsFunctor.obj (toPoint M)).P Set.univ i (i + 1) :=
    LocalComplex.mem_truncate_of_lt (mem_globalSections_zero_iff.2 fun q hq =>
      Pi.single_eq_of_ne (mod_cast hq) _) (by omega)
  have hdz : (sectionsFunctor.obj (toPoint M)).d (sectionFamily s) = 0 := by
    funext q
    rcases q with _ | q
    · rfl
    · refine (apply_sectionFamily (fun q => (derivedImageCoboundary (toPoint M) q).app (op ⊤))
        (fun q => map_zero _) s q).trans ?_
      exact (congrArg (fun t => Pi.single i t q) hs).trans (congrFun (Pi.single_zero i) q)
  have hz' := (sectionsToDerived.app (toPoint M)).f_mem hz
  have hdz' : (derivedFunctor.obj (toPoint M)).d
      ((sectionsToDerived.app (toPoint M)).f (sectionFamily s)) = 0 :=
    ((sectionsToDerived.app (toPoint M)).f_d _).symm.trans
      ((congrArg (sectionsToDerived.app (toPoint M)).f hdz).trans (map_zero _))
  have h₁ := MapFunctor.hasWeight_app_iff (face_toBaseMap S i) (m := m) (φ := constantsToCochains)
    (fun p => isLocalQuasiIso_constantsToCochains (locallyContractibleSpace_openPart S p))
      (fun _ => isBoundedBelow_sectionsFunctor _) (fun _ => isBoundedBelow_cochainFunctor _) hz hdz
  have h₂ := MapFunctor.hasWeight_app_iff (face_toBaseMap S i) (m := m) (φ := sectionsToDerived)
    (fun p => isLocalQuasiIso_sectionsToDerived _)
      (fun _ => isBoundedBelow_sectionsFunctor _) (fun _ => isBoundedBelow_derivedFunctor _) hz hdz
  have h₃ := MapFunctor.hasWeight_iff_global (face_toBaseMap S i) (m := m) (F := derivedFunctor)
    (fun _ => isFine_derivedSections (derivedImageCoboundary_comp _) canonicalSteps)
      (fun _ => isBoundedBelow_derivedFunctor _) hz' hdz'
  refine h₁.trans (h₂.symm.trans (h₃.trans ?_))
  rw [pullback_mem_sup_range_coboundary_iff]
  have e : derivedFunctor.augment (face_toBaseMap S i)
      ((sectionsToDerived.app (toPoint M)).f (sectionFamily s)) =
        fun p : Fin (i + 2) => S.pullback i s p := by
    funext ⟨p, hp⟩
    cases p with
    | zero =>
      refine ((sectionsToDerived.app_map (toBaseMap S i) (sectionFamily s)).symm).trans ?_
      exact congrArg (Pi.single 0) (funext fun q => apply_sectionFamily
        (fun q t => (toDiscontinuous (S.directImage 0 q)).app (op ⊤)
          (pullSection (derivedImageMap (toBaseMap S i)) 0 q t))
        (fun q => (congrArg _ (map_zero _)).trans (map_zero _)) s q)
    | succ p => rfl
  rw [e]
  rfl

/-! ### The comparison -/

/-- A coboundary of one degree is the coboundary of an element of one degree. -/
theorem exists_coboundary_eq_of_degree {U : TopCat.{0}} {A : ℕ → RationalPresheaf U}
    {d : ∀ q, A q ⟶ A (q + 1)} {n : ℕ} {v : DerivedSections A}
    (hv : ∀ b q, b + q ≠ n → DerivedSections.coboundary d v b q = 0) :
    ∃ w : DerivedSections A, (∀ b q, b + q + 1 ≠ n → w b q = 0) ∧
      DerivedSections.coboundary d w = DerivedSections.coboundary d v := by
  let w : DerivedSections A := fun b q => if b + q + 1 = n then v b q else 0
  have h₁ (b q : ℕ) : innerSum d w b q = if b + q = n then innerSum d v b q else 0 := by
    rcases q with _ | q
    · exact (ite_self _).symm
    · change DerivedSections.coefficientCoboundary d b q (if b + q + 1 = n then v b q else 0) = _
      rw [apply_ite (DerivedSections.coefficientCoboundary d b q), map_zero]
      rfl
  have h₂ (b q : ℕ) : outerSum w b q = if b + q = n then outerSum v b q else 0 := by
    rcases b with _ | b
    · exact (ite_self _).symm
    · simp only [show b + 1 + q = n ↔ b + q + 1 = n by omega]
      change ((godementCoboundary (A q) (b + 1)).app (op ⊤)).hom
        (if b + q + 1 = n then v b q else 0) = _
      rw [apply_ite ((godementCoboundary (A q) (b + 1)).app (op ⊤)).hom, map_zero]
      rfl
  refine ⟨w, fun b q h => if_neg h, funext fun b => funext fun q => ?_⟩
  by_cases h : b + q = n
  · rw [coboundary_apply, coboundary_apply, h₁, h₂, if_pos h, if_pos h]
  · rw [hv b q h, coboundary_apply, h₁, h₂, if_neg h, if_neg h, smul_zero, add_zero]

/-- The germs of a singular cochain of one degree. -/
theorem familyGerms_single (a : singularCochain M ℚ i) :
    familyGerms (TopCat.of M) (Pi.single i a) = ofSingular i a := by
  have h : (LocalComplex.singularPullBack ℚ (openInclusion (⊤ : Opens (TopCat.of M)))).f
      (Pi.single i a) = Pi.single i (singularCochainMap ℤ ℚ i (openInclusion _) a) :=
    funext fun q => Pi.apply_single (fun q (a : singularCochain M ℚ q) =>
      singularCochainMap ℤ ℚ q (openInclusion (⊤ : Opens (TopCat.of M))) a)
        (fun _ => map_zero _) i a q
  exact (congrArg (germsOver ⊤) h).trans (germsOver_single _ _)

theorem constantsToCochains_sectionFamily
    (s : (godement (constantPresheaf (TopCat.of M)) (i + 1)).obj (op ⊤)) :
    (constantsToCochains.app (toPoint M)).f (sectionFamily s) = ofConstant i s :=
  funext fun b => apply_sectionFamily (fun b t => (Pi.single 0 (constantGerms ⊤ t) :
    ∀ q, (godement (cochainPresheaf ℚ (TopCat.of M) q) (b + 1)).obj (op ⊤)))
      (fun _ => (congrArg (Pi.single 0) (map_zero _)).trans (Pi.single_zero 0)) s b

/-- Cocycles of the singular cochains and of the constant sheaf that are cohomologous have the same
weights. -/
theorem hasWeight_iff_of_eq {m : ℤ} {a : singularCochain M ℚ i}
    {s : (godement (constantPresheaf (TopCat.of M)) (i + 1)).obj (op ⊤)}
    {v : DerivedSections (cochainPresheaf ℚ (TopCat.of M))}
    (h : ofSingular i a =
      ofConstant i s + DerivedSections.coboundary (cochainPresheafD ℚ (TopCat.of M)) v) :
    cochainFunctor.HasWeight (face_toBaseMap S i) i m
        (familyGerms (TopCat.of M) (Pi.single i a)) ↔
      cochainFunctor.HasWeight (face_toBaseMap S i) i m
        ((constantsToCochains.app (toPoint M)).f (sectionFamily s)) := by
  obtain ⟨w, hw, hwv⟩ := exists_coboundary_eq_of_degree (n := i) (v := v)
    (d := cochainPresheafD ℚ (TopCat.of M)) fun b q hbq => by
      have h₁ : ofSingular i a b q = 0 :=
        single_single_of_add_ne (i := 0) (j := i) (i' := b) (j' := q) (by omega) _
      have h₂ : ofConstant i s b q = 0 :=
        single_single_of_add_ne (i := i) (j := 0) (i' := b) (j' := q) (by omega) _
      rw [← sub_eq_iff_eq_add'.2 h]
      exact (congrArg₂ (· - ·) h₁ h₂).trans (sub_zero 0)
  rw [familyGerms_single, constantsToCochains_sectionFamily, h, ← hwv]
  refine MapFunctor.hasWeight_add_d (face_toBaseMap S i) (F := cochainFunctor) (l := i) (w := w)
    (LocalComplex.mem_truncate_of_lt (fun b q => ⟨fun h => hw b q (by omega), fun x _ => ?_⟩)
      (by omega))
  rw [stalkTruncation_coarseSteps_of_nonneg le_rfl]
  trivial

/-- **Deligne's weight filtration** from a smooth hypercovering is that of its first levels. -/
theorem weightFiltration_truncate :
    (S.truncate (i + 1)).weightFiltration = S.weightFiltration i := by
  have key {a : singularCocyclesB ℚ M ℚ i} {k : ℕ}
      {s : (godement (constantPresheaf (TopCat.of M)) (i + 1)).obj (op ⊤)}
      (hs : (godementCoboundary (constantPresheaf (TopCat.of M)) (i + 1)).app (op ⊤) s = 0)
      {v : DerivedSections (cochainPresheaf ℚ (TopCat.of M))}
      (h : ofSingular i a.1 =
        ofConstant i s + DerivedSections.coboundary (cochainPresheafD ℚ (TopCat.of M)) v) :
      Submodule.mkQ _ a ∈ (S.truncate (i + 1)).weightLE k ↔
        S.pullback i s ∈ S.weightSubcomplex (k - i) ⊔ LinearMap.range S.coboundary :=
    (mem_weightLE_iff_hasWeight S).trans ((hasWeight_singular_iff S a.2).trans
      ((hasWeight_iff_of_eq S h).trans (hasWeight_constant_iff S hs)))
  refine (IncreasingFiltration.mk.injEq _ _ _ _).mpr (funext fun k => SetLike.ext fun x => ?_)
  obtain ⟨a, rfl⟩ := Submodule.mkQ_surjective _ x
  refine Iff.trans ?_ (mem_singularClasses_iff a).symm
  constructor
  · intro ha
    obtain ⟨s, v, hs, h⟩ := exists_ofSingular_eq X.locallyContractibleSpace a.2
    exact ⟨s, (key hs h).1 ha, hs, v, h⟩
  · rintro ⟨s, hs', hs, v, h⟩
    exact (key hs h).2 hs'

end FurtherNotions.DeligneWeight

end
