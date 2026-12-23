import Canon.AlgebraicTopology.Spectrum.Thom.Pin2.Transfer
import Canon.AlgebraicTopology.Spectrum.Thom.Pin2.Transfer.HPInfinity
import Mathlib.Algebra.Homology.HomotopyCategory.Pretriangulated
import Mathlib.Algebra.Homology.HomotopyCategory.HomologicalFunctor
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.LinearAlgebra.Finsupp.Pi
import Mathlib.Algebra.Homology.HomotopyCategory.ShiftSequence
import Mathlib.Algebra.Homology.Embedding.Extend
import Mathlib.AlgebraicTopology.SingularHomology.Basic
import Mathlib.Topology.Homotopy.Contractible
import Mathlib.Algebra.Category.Grp.Zero
import Canon.AlgebraicTopology.Spectrum.Thom.Pin2.Transfer.Sanity


noncomputable section

namespace HT.Witnesses.AlgebraicTopology.Spectrum.Thom.Pin2.Transfer
open CategoryTheory Limits Pretriangulated Quaternion

abbrev KF2 : Type 1 := HomotopyCategory (ModuleCat.{0} (ZMod 2)) (ComplexShape.up ℤ)

abbrev homologyF2 (k : ℤ) : KF2 ⥤ AddCommGrpCat.{0} :=
  HomotopyCategory.homologyFunctor (ModuleCat.{0} (ZMod 2)) (ComplexShape.up ℤ) (-k) ⋙
    forget₂ (ModuleCat.{0} (ZMod 2)) AddCommGrpCat

def zeroDiff (M : ℤ → ModuleCat.{0} (ZMod 2)) : CochainComplex (ModuleCat.{0} (ZMod 2)) ℤ where
  X := M
  d _ _ := 0

@[simp] theorem zeroDiff_d (M : ℤ → ModuleCat.{0} (ZMod 2)) (i j : ℤ) : (zeroDiff M).d i j = 0 :=
  rfl

def pointChainsCx : TopCat.{0} ⥤ CochainComplex (ModuleCat.{0} (ZMod 2)) ℤ where
  obj Y := zeroDiff fun i => ModuleCat.of (ZMod 2) (PLift (i = 0) → (Y →₀ ZMod 2))
  map f :=
    { f := fun i => ModuleCat.ofHom
        (LinearMap.compLeft (Finsupp.lmapDomain (ZMod 2) (ZMod 2) f.hom) _)
      comm' := by intros; simp [zeroDiff] }
  map_id Y := by
    ext i x : 3
    simp only [TopCat.hom_id, ContinuousMap.coe_id, Finsupp.lmapDomain_id]
    rfl
  map_comp f g := by
    ext i x : 3
    funext j
    simp only [TopCat.hom_comp, ContinuousMap.coe_comp]
    exact Finsupp.mapDomain_comp

def pointChainsF2 : TopCat.{0} ⥤ KF2 :=
  pointChainsCx ⋙ HomotopyCategory.quotient _ _

def cellLin (p q : Prop) [Decidable p] :
    (PLift p → ZMod 2) →ₗ[ZMod 2] (PLift q → ZMod 2) where
  toFun f _ := if h : p then f ⟨h⟩ else 0
  map_add' f g := by funext x; by_cases h : p <;> simp [h]
  map_smul' c f := by funext x; by_cases h : p <;> simp [h]

theorem cellLin_apply (p q : Prop) [Decidable p] (f : PLift p → ZMod 2) (x : PLift q) :
    cellLin p q f x = if h : p then f ⟨h⟩ else 0 := rfl

theorem cellLin_self (p : Prop) [Decidable p] : cellLin p p = LinearMap.id := by
  refine LinearMap.ext fun f => funext fun x => ?_
  simp [cellLin_apply, x.down]

theorem cellLin_comp {p q r : Prop} [Decidable p] [Decidable q] (h : p → r → q) :
    cellLin q r ∘ₗ cellLin p q = cellLin p r := by
  refine LinearMap.ext fun f => funext fun x => ?_
  by_cases hp : p
  · simp [cellLin_apply, hp, h hp x.down]
  · simp [cellLin_apply, hp]

theorem cellLin_eq_zero {p q : Prop} [Decidable p] (h : p → ¬ q) : cellLin p q = 0 := by
  refine LinearMap.ext fun f => funext fun x => ?_
  have hp : ¬ p := fun hp => h hp x.down
  simp [cellLin_apply, hp]

theorem cellLin_split {p q r : Prop} [Decidable p] [Decidable q] [Decidable r]
    (h : p → (q ∨ r)) (hqr : ¬ (q ∧ r)) :
    cellLin q p ∘ₗ cellLin p q + cellLin r p ∘ₗ cellLin p r = LinearMap.id := by
  refine LinearMap.ext fun f => funext fun x => ?_
  have hp := x.down
  rcases h hp with h1 | h1
  · have h2 : ¬ r := fun h2 => hqr ⟨h1, h2⟩
    simp [cellLin_apply, h1, h2, hp]
  · have h2 : ¬ q := fun h2 => hqr ⟨h2, h1⟩
    simp [cellLin_apply, h1, h2, hp]

abbrev cellCx (P : ℤ → Prop) : CochainComplex (ModuleCat.{0} (ZMod 2)) ℤ :=
  zeroDiff fun i => ModuleCat.of (ZMod 2) (PLift (P i) → ZMod 2)

theorem cellCx_d (P : ℤ → Prop) (i j : ℤ) : (cellCx P).d i j = 0 := rfl

def cellMap (P Q : ℤ → Prop) [DecidablePred P] : cellCx P ⟶ cellCx Q where
  f i := ModuleCat.ofHom (cellLin (P i) (Q i))
  comm' := by intros; exact comp_zero.trans zero_comp.symm

theorem cellMap_f (P Q : ℤ → Prop) [DecidablePred P] (i : ℤ) :
    (cellMap P Q).f i = ModuleCat.ofHom (cellLin (P i) (Q i)) := rfl

theorem cellMap_self (P : ℤ → Prop) [DecidablePred P] : cellMap P P = 𝟙 _ := by
  ext i : 2
  exact cellLin_self _

theorem cellMap_comp {P Q R : ℤ → Prop} [DecidablePred P] [DecidablePred Q]
    (h : ∀ i, P i → R i → Q i) : cellMap P Q ≫ cellMap Q R = cellMap P R := by
  ext i : 2
  exact cellLin_comp (h i)

theorem cellMap_eq_zero {P Q : ℤ → Prop} [DecidablePred P] (h : ∀ i, P i → ¬ Q i) :
    cellMap P Q = 0 := by
  ext i : 2
  exact cellLin_eq_zero (h i)

theorem cellMap_split {P Q R : ℤ → Prop} [DecidablePred P] [DecidablePred Q] [DecidablePred R]
    (h : ∀ i, P i → (Q i ∨ R i)) (hqr : ∀ i, ¬ (Q i ∧ R i)) :
    cellMap P Q ≫ cellMap Q P + cellMap P R ≫ cellMap R P = 𝟙 _ := by
  ext i : 2
  exact cellLin_split (h i) (hqr i)

abbrev cellD (P : ℤ → Prop) : KF2 := (HomotopyCategory.quotient _ _).obj (cellCx P)

abbrev qmap (P Q : ℤ → Prop) [DecidablePred P] : cellD P ⟶ cellD Q :=
  (HomotopyCategory.quotient _ _).map (cellMap P Q)

theorem qmap_self (P : ℤ → Prop) [DecidablePred P] : qmap P P = 𝟙 _ := by
  dsimp only [qmap]
  rw [cellMap_self, CategoryTheory.Functor.map_id]

@[reassoc]
theorem qmap_comp {P Q R : ℤ → Prop} [DecidablePred P] [DecidablePred Q]
    (h : ∀ i, P i → R i → Q i) : qmap P Q ≫ qmap Q R = qmap P R := by
  dsimp only [qmap]
  rw [← CategoryTheory.Functor.map_comp, cellMap_comp h]

theorem qmap_eq_zero {P Q : ℤ → Prop} [DecidablePred P] (h : ∀ i, P i → ¬ Q i) :
    qmap P Q = 0 := by
  dsimp only [qmap]
  rw [cellMap_eq_zero h, CategoryTheory.Functor.map_zero]

def cellHomologyIso (P : ℤ → Prop) (i : ℤ) : (cellCx P).X i ≅ (cellCx P).homology i :=
  ((cellCx P).iCyclesIso i (i + 1) (CochainComplex.next ℤ i) (cellCx_d P _ _)).symm ≪≫
    (cellCx P).isoHomologyπ (i - 1) i (CochainComplex.prev ℤ i) (cellCx_d P _ _)

theorem cellHomologyIso_naturality (P Q : ℤ → Prop) [DecidablePred P] (i : ℤ) :
    (cellHomologyIso P i).hom ≫ HomologicalComplex.homologyMap (cellMap P Q) i =
      (cellMap P Q).f i ≫ (cellHomologyIso Q i).hom := by
  have key : ((cellCx P).iCyclesIso i (i + 1) (CochainComplex.next ℤ i) (cellCx_d P _ _)).inv ≫
      HomologicalComplex.cyclesMap (cellMap P Q) i = (cellMap P Q).f i ≫
        ((cellCx Q).iCyclesIso i (i + 1) (CochainComplex.next ℤ i) (cellCx_d Q _ _)).inv := by
    rw [← cancel_mono ((cellCx Q).iCycles i)]
    simp
  simp only [cellHomologyIso, Iso.trans_hom, Iso.symm_hom, HomologicalComplex.isoHomologyπ_hom,
    Category.assoc, HomologicalComplex.homologyπ_naturality]
  rw [reassoc_of% key]

def cellHomologyF2 (P : ℤ → Prop) (k : ℤ) :
    (homologyF2 k).obj (cellD P) ≅
      (forget₂ (ModuleCat.{0} (ZMod 2)) AddCommGrpCat).obj ((cellCx P).X (-k)) :=
  (forget₂ (ModuleCat.{0} (ZMod 2)) AddCommGrpCat).mapIso
    ((HomotopyCategory.homologyFunctorFactors _ _ (-k)).app (cellCx P) ≪≫
      (cellHomologyIso P (-k)).symm)

theorem cellHomologyF2_naturality (P Q : ℤ → Prop) [DecidablePred P] (k : ℤ) :
    (homologyF2 k).map (qmap P Q) ≫ (cellHomologyF2 Q k).hom =
      (cellHomologyF2 P k).hom ≫
        (forget₂ (ModuleCat.{0} (ZMod 2)) AddCommGrpCat).map ((cellMap P Q).f (-k)) := by
  have h1 := (HomotopyCategory.homologyFunctorFactors (ModuleCat.{0} (ZMod 2))
    (ComplexShape.up ℤ) (-k)).hom.naturality (cellMap P Q)
  have h2 : HomologicalComplex.homologyMap (cellMap P Q) (-k) ≫ (cellHomologyIso Q (-k)).inv =
      (cellHomologyIso P (-k)).inv ≫ (cellMap P Q).f (-k) := by
    rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp, cellHomologyIso_naturality]
  simp only [Functor.comp_obj, Functor.comp_map, HomologicalComplex.homologyFunctor_map] at h1
  have key : (HomotopyCategory.homologyFunctor (ModuleCat.{0} (ZMod 2)) (ComplexShape.up ℤ)
      (-k)).map (qmap P Q) ≫ ((HomotopyCategory.homologyFunctorFactors _ _ (-k)).app (cellCx Q) ≪≫
        (cellHomologyIso Q (-k)).symm).hom =
      ((HomotopyCategory.homologyFunctorFactors _ _ (-k)).app (cellCx P) ≪≫
        (cellHomologyIso P (-k)).symm).hom ≫ (cellMap P Q).f (-k) := by
    exact (Category.assoc _ _ _).symm.trans ((h1 =≫ (cellHomologyIso Q (-k)).inv).trans
      ((Category.assoc _ _ _).trans ((_ ≫= h2).trans (Category.assoc _ _ _).symm)))
  change (forget₂ (ModuleCat.{0} (ZMod 2)) AddCommGrpCat).map _ ≫
    (forget₂ (ModuleCat.{0} (ZMod 2)) AddCommGrpCat).map _ = _
  rw [← CategoryTheory.Functor.map_comp, key, CategoryTheory.Functor.map_comp]
  rfl

theorem homologyF2_qmap_bijective (P Q : ℤ → Prop) [DecidablePred P] [DecidablePred Q] (k : ℤ)
    (h : P (-k) ↔ Q (-k)) : Function.Bijective ((homologyF2 k).map (qmap P Q)).hom := by
  have hiso : IsIso ((cellMap P Q).f (-k)) :=
    ⟨(cellMap Q P).f (-k),
      ModuleCat.hom_ext ((cellLin_comp fun hp _ => h.1 hp).trans (cellLin_self _)),
      ModuleCat.hom_ext ((cellLin_comp fun hq _ => h.2 hq).trans (cellLin_self _))⟩
  have : IsIso ((homologyF2 k).map (qmap P Q)) := by
    have e := cellHomologyF2_naturality P Q k
    rw [← Iso.eq_comp_inv] at e
    rw [e]
    infer_instance
  exact ConcreteCategory.bijective_of_isIso _

def cellHomologyEquiv (P : ℤ → Prop) (k : ℤ) (h : P (-k)) :
    (homologyF2 k).obj (cellD P) ≃+ ZMod 2 :=
  letI : Unique (PLift (P (-k))) := { default := ⟨h⟩, uniq := fun _ => rfl }
  (cellHomologyF2 P k).addCommGroupIsoToAddEquiv.trans
    (LinearEquiv.funUnique (PLift (P (-k))) (ZMod 2) (ZMod 2)).toAddEquiv

theorem cellHomology_subsingleton (P : ℤ → Prop) (k : ℤ) (h : ¬ P (-k)) :
    Subsingleton ((homologyF2 k).obj (cellD P)) := by
  have : Subsingleton (PLift (P (-k)) → ZMod 2) := ⟨fun _ _ => funext fun x => absurd x.down h⟩
  exact Equiv.subsingleton (β := PLift (P (-k)) → ZMod 2)
    (cellHomologyF2 P k).addCommGroupIsoToAddEquiv.toEquiv

def thomCells (i : ℤ) : Prop := i ≤ -3 ∧ (i + 3) % 4 = 0

instance : DecidablePred thomCells := fun _ => inferInstanceAs (Decidable (_ ∧ _))

def skelCells (n : ℕ) (i : ℤ) : Prop := -(4 * (n : ℤ) + 3) ≤ i ∧ thomCells i

instance (n : ℕ) : DecidablePred (skelCells n) := fun _ => inferInstanceAs (Decidable (_ ∧ _))

def sphereCell (m : ℤ) (i : ℤ) : Prop := i + m = 0

instance (m : ℤ) : DecidablePred (sphereCell m) := fun _ => inferInstanceAs (Decidable (_ = _))

abbrev thomHPF2 : KF2 := cellD thomCells

def sphereCellIso (m : ℤ) : cellD (sphereCell m) ≅ (pointChainsF2.obj (TopCat.of PUnit))⟦m⟧ :=
  (HomotopyCategory.quotient _ _).mapIso
    (HomologicalComplex.Hom.isoOfComponents
      (C₂ := (pointChainsCx.obj (TopCat.of PUnit))⟦m⟧)
      (fun i => LinearEquiv.toModuleIso (LinearEquiv.piCongrRight fun _ =>
        (Finsupp.uniqueLinearEquiv (ZMod 2) (ZMod 2) PUnit.unit).symm))
      (by intros; simp [pointChainsCx])) ≪≫
    ((HomotopyCategory.quotient _ _).commShiftIso m).app _

theorem skel_split (n : ℕ) (i : ℤ) :
    skelCells (n + 1) i ↔ skelCells n i ∨ sphereCell (4 * n + 7) i := by
  simp only [skelCells, thomCells, sphereCell]; push_cast; omega

theorem skel_le (n : ℕ) (i : ℤ) (h : skelCells n i) : skelCells (n + 1) i :=
  (skel_split n i).2 (Or.inl h)

theorem sphere_le (n : ℕ) (i : ℤ) (h : sphereCell (4 * n + 7) i) : skelCells (n + 1) i :=
  (skel_split n i).2 (Or.inr h)

theorem skel_sphere_disjoint (n : ℕ) (i : ℤ) (h : skelCells n i) :
    ¬ sphereCell (4 * n + 7) i := by
  simp only [skelCells, thomCells, sphereCell] at *; omega

theorem sphere_skel_disjoint (n : ℕ) (i : ℤ) (h : sphereCell (4 * n + 7) i) :
    ¬ skelCells n i := fun h' => skel_sphere_disjoint n i h' h

theorem skel_le_thom (n : ℕ) (i : ℤ) (h : skelCells n i) : thomCells i := h.2

theorem skel_zero_iff (i : ℤ) : skelCells 0 i ↔ sphereCell 3 i := by
  simp only [skelCells, thomCells, sphereCell]; omega

theorem skel_qmap_inl (n : ℕ) :
    qmap (skelCells n) (skelCells (n + 1)) ≫ qmap (skelCells (n + 1)) (skelCells n) = 𝟙 _ := by
  rw [qmap_comp fun i h _ => skel_le n i h, qmap_self]

theorem skel_qmap_inl_snd (n : ℕ) (f : cellD (sphereCell (4 * n + 7)) ⟶ pointChainsF2.obj
      (TopCat.of PUnit)⟦(4 * n + 7 : ℤ)⟧) :
    qmap (skelCells n) (skelCells (n + 1)) ≫ qmap (skelCells (n + 1)) (sphereCell (4 * n + 7)) ≫
      f = 0 := by
  rw [qmap_comp_assoc fun i h _ => skel_le n i h, qmap_eq_zero (skel_sphere_disjoint n),
    zero_comp]

def skelSplitIso (n : ℕ) : cellD (skelCells (n + 1)) ≅
    cellD (skelCells n) ⊞ (pointChainsF2.obj (TopCat.of PUnit))⟦(4 * n + 7 : ℤ)⟧ where
  hom := biprod.lift (qmap _ (skelCells n))
    (qmap _ (sphereCell (4 * n + 7)) ≫ (sphereCellIso _).hom)
  inv := biprod.desc (qmap _ _) ((sphereCellIso _).inv ≫ qmap (sphereCell (4 * n + 7)) _)
  hom_inv_id := by
    rw [biprod.lift_desc, Category.assoc, Iso.hom_inv_id_assoc]
    dsimp only [qmap]
    rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp,
      ← CategoryTheory.Functor.map_add,
      cellMap_split (fun i h => (skel_split n i).1 h)
        (fun i h => skel_sphere_disjoint n i h.1 h.2), CategoryTheory.Functor.map_id]
  inv_hom_id := by
    apply biprod.hom_ext' <;> apply biprod.hom_ext <;>
      simp only [biprod.inl_desc_assoc, biprod.inr_desc_assoc, biprod.lift_fst, biprod.lift_snd,
        Category.assoc, Category.comp_id, biprod.inl_fst, biprod.inl_snd, biprod.inr_fst,
        biprod.inr_snd]
    · exact skel_qmap_inl n
    · exact skel_qmap_inl_snd n _
    · rw [qmap_comp fun i h _ => sphere_le n i h, qmap_eq_zero (sphere_skel_disjoint n),
        comp_zero]
    · rw [qmap_comp_assoc fun i h _ => sphere_le n i h, qmap_self, Category.id_comp,
        Iso.inv_hom_id]

theorem skelSplitIso_inl (n : ℕ) :
    qmap (skelCells n) (skelCells (n + 1)) ≫ (skelSplitIso n).hom = biprod.inl := by
  apply biprod.hom_ext <;>
    simp only [skelSplitIso, Category.assoc, biprod.lift_fst, biprod.lift_snd, biprod.inl_fst,
      biprod.inl_snd]
  · exact skel_qmap_inl n
  · exact skel_qmap_inl_snd n _

def thomHPInfinityCells : ThomHPCells homologyF2 pointChainsF2 thomHPF2 where
  skel n := cellD (skelCells n)
  skelι n := qmap _ _
  skelMap n := qmap _ _
  skelMap_ι n := qmap_comp fun i h _ => skel_le n i h
  bottom := (HomotopyCategory.quotient _ _).mapIso
      { hom := cellMap (skelCells 0) (sphereCell 3)
        inv := cellMap (sphereCell 3) (skelCells 0)
        hom_inv_id := by
          rw [cellMap_comp fun i h _ => (skel_zero_iff i).1 h, cellMap_self]
        inv_hom_id := by
          rw [cellMap_comp fun i h _ => (skel_zero_iff i).2 h, cellMap_self] } ≪≫
    sphereCellIso 3
  attach n := ⟨(skelSplitIso n).hom ≫ biprod.snd, 0, isomorphic_distinguished _
    (binaryBiproductTriangle_distinguished _ _) _
    (Triangle.isoMk _ _ (Iso.refl _) (skelSplitIso n) (Iso.refl _)
      ((skelSplitIso_inl n).trans (Category.id_comp _).symm)
      (Category.comp_id _) (zero_comp.trans comp_zero.symm))⟩
  skelι_bijective n k hk := homologyF2_qmap_bijective _ _ k (by
    simp only [skelCells, thomCells]; omega)
  cellHomology n := ⟨cellHomologyEquiv _ _ (by simp only [thomCells]; omega)⟩
  cellHomology_zero k hk := cellHomology_subsingleton _ _ (by
    simp only [thomCells]
    intro h
    exact hk ((k - 3) / 4).toNat (by omega))


local notation "SU₂" => (⊤ : Subgroup (unitary ℍ[ℝ]))

def seqShift (x : ℕ → ℍ[ℝ]) : ℕ → ℍ[ℝ] := fun n => if n = 0 then 0 else x (n - 1)

theorem continuous_seqShift : Continuous seqShift :=
  continuous_pi fun n => by
    by_cases h : n = 0
    · simp only [seqShift, h, if_true]; exact continuous_const
    · simp only [seqShift, h, if_false]; exact continuous_apply _

theorem seqShift_ne_zero {x : ℕ → ℍ[ℝ]} (hx : x ≠ 0) : seqShift x ≠ 0 := by
  intro h; apply hx; funext n
  simpa [seqShift] using congrFun h (n + 1)

abbrev NonzeroSeq : Type := {x : ℕ → ℍ[ℝ] // x ≠ 0}

theorem line_shift_ne_zero (t : ℝ) {x : ℕ → ℍ[ℝ]} (hx : x ≠ 0) :
    (1 - t) • x + t • seqShift x ≠ 0 := by
  intro h; apply hx
  have hc : ∀ n, (1 - t) • x n + t • seqShift x n = 0 := fun n => congrFun h n
  by_cases ht : t = 1
  · subst ht; funext n; simpa [seqShift] using hc (n + 1)
  · have h1 : (1 - t) ≠ 0 := sub_ne_zero.2 (Ne.symm ht)
    funext n
    induction n with
    | zero => simpa [seqShift, h1] using hc 0
    | succ n ih => simpa [seqShift, ih, h1] using hc (n + 1)

def seqE0 : ℕ → ℍ[ℝ] := Pi.single 0 1

theorem line_e0_ne_zero (t : ℝ) {x : ℕ → ℍ[ℝ]} (hx : x ≠ 0) :
    (1 - t) • seqShift x + t • seqE0 ≠ 0 := by
  intro h
  by_cases ht : t = 0
  · subst ht; exact seqShift_ne_zero hx (by simpa using h)
  · have := congrFun h 0
    simp [seqShift, seqE0, ht] at this

def shiftMap : C(NonzeroSeq, NonzeroSeq) :=
  ⟨fun x => ⟨seqShift x.1, seqShift_ne_zero x.2⟩,
    (continuous_seqShift.comp continuous_subtype_val).subtype_mk _⟩

def homotopyIdShift : ContinuousMap.Homotopy (ContinuousMap.id NonzeroSeq) shiftMap where
  toFun p := ⟨(1 - (p.1 : ℝ)) • p.2.1 + (p.1 : ℝ) • seqShift p.2.1,
    line_shift_ne_zero _ p.2.2⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    have h1 : Continuous fun p : unitInterval × NonzeroSeq => (p.1 : ℝ) :=
      continuous_subtype_val.comp continuous_fst
    have h2 : Continuous fun p : unitInterval × NonzeroSeq => p.2.1 :=
      continuous_subtype_val.comp continuous_snd
    exact ((continuous_const.sub h1).smul h2).add (h1.smul (continuous_seqShift.comp h2))
  map_zero_left x := by simp
  map_one_left x := by simp [shiftMap]

def homotopyShiftConst : ContinuousMap.Homotopy shiftMap
    (ContinuousMap.const NonzeroSeq ⟨seqE0, by
      intro h; simpa [seqE0] using congrFun h 0⟩) where
  toFun p := ⟨(1 - (p.1 : ℝ)) • seqShift p.2.1 + (p.1 : ℝ) • seqE0,
    line_e0_ne_zero _ p.2.2⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    have h1 : Continuous fun p : unitInterval × NonzeroSeq => (p.1 : ℝ) :=
      continuous_subtype_val.comp continuous_fst
    have h2 : Continuous fun p : unitInterval × NonzeroSeq => p.2.1 :=
      continuous_subtype_val.comp continuous_snd
    exact ((continuous_const.sub h1).smul (continuous_seqShift.comp h2)).add
      (h1.smul continuous_const)
  map_zero_left x := by simp [shiftMap]
  map_one_left x := by simp

instance : ContractibleSpace NonzeroSeq :=
  (contractible_iff_id_nullhomotopic _).2
    ⟨_, ContinuousMap.Homotopic.trans ⟨homotopyIdShift⟩ ⟨homotopyShiftConst⟩⟩

theorem smul_ne_zero_seq (q : SU₂) (x : NonzeroSeq) :
    (fun i => ((q : unitary ℍ[ℝ]) : ℍ[ℝ]) * x.1 i) ≠ 0 := by
  intro h; apply x.2; funext i
  have := congrFun h i
  simpa [(Unitary.isUnit_coe (U := (q : unitary ℍ[ℝ]))).ne_zero] using this

def sp1FreeSpace : Action TopCat.{0} SU₂ where
  V := TopCat.of NonzeroSeq
  ρ :=
    { toFun q := TopCat.ofHom
        ⟨fun x => ⟨fun i => ((q : unitary ℍ[ℝ]) : ℍ[ℝ]) * x.1 i, smul_ne_zero_seq q x⟩, by
          apply Continuous.subtype_mk
          exact continuous_pi fun i => continuous_const.mul
            ((continuous_apply i).comp continuous_subtype_val)⟩
      map_one' := TopCat.ext fun x => Subtype.ext (funext fun i => one_mul (x.1 i))
      map_mul' q r := TopCat.ext fun x => Subtype.ext (funext fun i => mul_assoc _ _ (x.1 i)) }

theorem sp1FreeSpace_free (g : SU₂) (x : sp1FreeSpace.V) :
    (sp1FreeSpace.ρ g).hom x = x → g = 1 := by
  intro h
  change NonzeroSeq at x
  obtain ⟨i, hi⟩ : ∃ i, x.1 i ≠ 0 := Function.ne_iff.1 x.2
  have h1 : ((g : unitary ℍ[ℝ]) : ℍ[ℝ]) * x.1 i = x.1 i := congrFun (congrArg Subtype.val h) i
  have h2 : ((g : unitary ℍ[ℝ]) : ℍ[ℝ]) = 1 := by
    have := mul_right_cancel₀ hi (h1.trans (one_mul _).symm)
    exact this
  exact Subtype.ext (Subtype.ext h2)

def homologyShiftIso (d k : ℤ) :
    shiftFunctor KF2 d ⋙ homologyF2 k ≅ homologyF2 (k - d) :=
  Functor.isoWhiskerRight ((HomotopyCategory.homologyFunctor (ModuleCat.{0} (ZMod 2))
    (ComplexShape.up ℤ) 0).shiftIso d (-k) (-(k - d)) (by omega))
    (forget₂ (ModuleCat.{0} (ZMod 2)) AddCommGrpCat)

theorem zmod2_two_nsmul {M : Type} [AddCommGroup M] [Module (ZMod 2) M] (y : M) :
    2 • y = 0 := by
  rw [← Nat.cast_smul_eq_nsmul (ZMod 2)]
  exact (congrArg (· • y) (by decide : ((2 : ℕ) : ZMod 2) = 0)).trans (zero_smul _ _)

theorem forget₂_two_nsmul (M : ModuleCat.{0} (ZMod 2))
    (y : (forget₂ (ModuleCat.{0} (ZMod 2)) AddCommGrpCat).obj M) : 2 • y = 0 :=
  zmod2_two_nsmul (M := M) y

theorem homologyF2_two_nsmul (k : ℤ) (Y : KF2) (y : (homologyF2 k).obj Y) : 2 • y = 0 :=
  forget₂_two_nsmul _ y

def singularChainsF2 : TopCat.{0} ⥤ KF2 :=
  (AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{0} (ZMod 2))).obj
      (ModuleCat.of (ZMod 2) (ZMod 2)) ⋙
    ComplexShape.embeddingDownNat.extendFunctor _ ⋙
    HomotopyCategory.quotient _ _

def orbitRestrictionInv (E : Action TopCat.{0} SU₂) :
    Unitary.orbitQuotient E ⟶
      Unitary.orbitQuotient ((Action.res TopCat.{0} (Subgroup.inclusion (le_refl SU₂))).obj E) :=
  TopCat.ofHom ⟨Quot.map id fun _ _ ⟨g, h⟩ => ⟨g, h⟩,
    continuous_quot_lift _ (continuous_quot_mk.comp continuous_id)⟩

theorem orbitRestrictionInv_comp (E : Action TopCat.{0} SU₂) :
    orbitRestrictionInv E ≫ Unitary.orbitRestrictionMap (le_refl SU₂) E = 𝟙 _ := by
  ext x
  obtain ⟨x, rfl⟩ := Quot.exists_rep x
  rfl

abbrev dimSU2 : ℤ := (Module.finrank ℝ (Unitary.lieAlgebra SU₂) : ℤ)

theorem isCompact_unitaryQuaternion : IsCompact {x : ℍ[ℝ] | x ∈ unitary ℍ[ℝ]} := by
  haveI : ProperSpace ℍ[ℝ] := FiniteDimensional.proper_real ℍ[ℝ]
  have hclosed : IsClosed {x : ℍ[ℝ] | x ∈ unitary ℍ[ℝ]} :=
    (isClosed_eq (continuous_star.mul continuous_id) continuous_const).inter
      (isClosed_eq (continuous_id.mul continuous_star) continuous_const)
  refine Metric.isCompact_of_isClosed_isBounded hclosed ?_
  refine (Metric.isBounded_closedBall (x := (0 : ℍ[ℝ])) (r := 1)).subset fun x hx => ?_
  exact mem_closedBall_zero_iff.2 (CStarRing.norm_of_mem_unitary hx).le

theorem compactSpace_SU2 : CompactSpace SU₂ := by
  haveI : CompactSpace (unitary ℍ[ℝ]) :=
    isCompact_iff_compactSpace.1 isCompact_unitaryQuaternion
  have h : IsCompact ((SU₂ : Subgroup (unitary ℍ[ℝ])) : Set (unitary ℍ[ℝ])) := by
    rw [Subgroup.coe_top]
    exact isCompact_univ
  exact isCompact_iff_compactSpace.1 h

theorem pointChains_homology_subsingleton (Y : TopCat.{0}) (k : ℤ) (hk : k ≠ 0) :
    Subsingleton ((homologyF2 k).obj (pointChainsF2.obj Y)) := by
  have : Subsingleton (PLift (-k = 0) → (Y →₀ ZMod 2)) :=
    ⟨fun _ _ => funext fun x => absurd x.down (by omega)⟩
  have hX : IsZero ((pointChainsCx.obj Y).X (-k)) :=
    ModuleCat.isZero_of_subsingleton (ModuleCat.of (ZMod 2) (PLift (-k = 0) → (Y →₀ ZMod 2)))
  have hH : IsZero ((pointChainsCx.obj Y).homology (-k)) :=
    ShortComplex.isZero_homology_of_isZero_X₂ _ hX
  have e := (forget₂ (ModuleCat.{0} (ZMod 2)) AddCommGrpCat).mapIso
    ((HomotopyCategory.homologyFunctorFactors _ _ (-k)).app (pointChainsCx.obj Y))
  have hZ : IsZero ((forget₂ (ModuleCat.{0} (ZMod 2)) AddCommGrpCat).obj
    ((pointChainsCx.obj Y).homology (-k))) :=
    (forget₂ (ModuleCat.{0} (ZMod 2)) AddCommGrpCat).map_isZero hH
  exact AddCommGrpCat.subsingleton_of_isZero (hZ.of_iso e)

end HT.Witnesses.AlgebraicTopology.Spectrum.Thom.Pin2.Transfer
