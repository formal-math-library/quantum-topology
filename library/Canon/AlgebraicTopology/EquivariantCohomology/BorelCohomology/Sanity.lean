import Canon.AlgebraicTopology.EquivariantCohomology.BorelCohomology
import Canon.AlgebraicTopology.GeneralizedCohomology.Theory.Sanity
import Canon.Lemmas.Topology.GSpace.CircleUniversalSphere
import Canon.Lemmas.Topology.GSpace.MapsToContractible
import Canon.Lemmas.Topology.WeakHomotopyEquivProdInterval
import Canon.Models.CircleCohomology
import Canon.Topology.GSpace.UniversalFree.Sanity
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Tests for Borel equivariant cohomology

* Two models of `EG` give naturally isomorphic theories.
* For the trivial group the theory is `E` itself.
* On a free orbit `G × X` the value is `Eⁿ(X)`, for every topological group.
* On the empty `G`-space the value is zero.
* `EG ×_G ∅` is empty, `G ×_G pt` and `pt ×_G G` are points, and `BS¹` is not.
* For the integers, with `EG` the real line and singular cohomology, the first group of a point is
  not zero: it is that of the circle. So the theory is neither the cohomology of the orbit space
  nor that of the underlying space.
* For the circle, a compact Lie group, with `EG` the infinite sphere and singular cohomology, the
  first group of the free orbit vanishes although the circle has non-zero first cohomology.
-/

section BorelCohomologyTests

universe u

open CategoryTheory MonoidalCategory Opposite TopCat unitInterval

namespace TopGSpace

variable {G : Type u} [Group G] [TopologicalSpace G]

/-- The class `[e, a]` of a pair in `EG ×_G A`. -/
noncomputable def borelClass (EG A : TopGSpace G) :
    C(EG.obj.V × A.obj.V, (borelConstruction EG).obj A) :=
  ⟨fun p => Quot.mk _ p, continuous_quot_mk⟩

/-- `[g e, g a] = [e, a]`. -/
theorem borelClass_smul (EG A : TopGSpace G) (g : G) (e : EG.obj.V) (a : A.obj.V) :
    borelClass EG A ((EG.obj.ρ g).hom e, (A.obj.ρ g).hom a) = borelClass EG A (e, a) :=
  (Quot.sound ⟨g, rfl⟩).symm

/-- Two classes are equal exactly when the pairs are in one orbit of the diagonal action. -/
theorem borelClass_eq_iff (EG A : TopGSpace G) (p q : EG.obj.V × A.obj.V) :
    borelClass EG A p = borelClass EG A q ↔
      ∃ g : G, (EG.obj.ρ g).hom p.1 = q.1 ∧ (A.obj.ρ g).hom p.2 = q.2 := by
  refine ⟨fun h => ?_, fun ⟨g, h₁, h₂⟩ => ?_⟩
  · let r : EG.obj.V × A.obj.V → EG.obj.V × A.obj.V → Prop :=
      fun p q => ∃ g : G, (EG.obj.ρ g).hom p.1 = q.1 ∧ (A.obj.ρ g).hom p.2 = q.2
    have hr : Equivalence r := by
      refine ⟨fun p => ⟨1, ?_, ?_⟩, fun {p q} ⟨g, h₁, h₂⟩ => ⟨g⁻¹, ?_, ?_⟩,
        fun {p q s} ⟨g, h₁, h₂⟩ ⟨k, k₁, k₂⟩ => ⟨k * g, ?_, ?_⟩⟩
      · simp
      · simp
      · rw [← h₁, ← ConcreteCategory.comp_apply, ← End.mul_def, ← map_mul, inv_mul_cancel]
        simp
      · rw [← h₂, ← ConcreteCategory.comp_apply, ← End.mul_def, ← map_mul, inv_mul_cancel]
        simp
      · rw [map_mul, End.mul_def, ConcreteCategory.comp_apply, h₁, k₁]
      · rw [map_mul, End.mul_def, ConcreteCategory.comp_apply, h₂, k₂]
    have := congrArg (Quot.lift (fun p => Quot.mk r p) fun a b ⟨g, hg⟩ => Quot.sound
      ⟨g, congrArg Prod.fst hg, congrArg Prod.snd hg⟩) h
    exact (hr.eqvGen_iff).1 (Quot.eqvGen_exact this)
  · exact Quot.sound ⟨g, Prod.ext h₁ h₂⟩

/-- The quotient map to `EG ×_G A` is open. -/
theorem isOpenQuotientMap_borelClass (EG A : TopGSpace G) :
    IsOpenQuotientMap (borelClass EG A) := by
  refine ⟨fun z => Quot.inductionOn z fun p => ⟨p, rfl⟩, (borelClass EG A).continuous,
    fun U hU => ?_⟩
  refine (show Topology.IsQuotientMap (borelClass EG A) from
    isQuotientMap_quot_mk).isOpen_preimage.1 ?_
  have e : borelClass EG A ⁻¹' (borelClass EG A '' U) =
      ⋃ g : G, (fun p : EG.obj.V × A.obj.V =>
        ((EG.obj.ρ g).hom p.1, (A.obj.ρ g).hom p.2)) ⁻¹' U := by
    ext p
    rw [Set.mem_preimage, Set.mem_image, Set.mem_iUnion]
    constructor
    · rintro ⟨q, hq, h⟩
      obtain ⟨g, h₁, h₂⟩ := (borelClass_eq_iff EG A p q).1 h.symm
      exact ⟨g, by rw [Set.mem_preimage, h₁, h₂]; exact hq⟩
    · rintro ⟨g, hg⟩
      exact ⟨_, hg, borelClass_smul EG A g p.1 p.2⟩
  rw [e]
  exact isOpen_iUnion fun g => hU.preimage (by fun_prop)

/-- An equivariant map `f : EG → EG'` induces `[e, a] ↦ [f e, a]`. -/
noncomputable def borelMap {EG EG' : TopGSpace G} (f : EG ⟶ EG') :
    borelConstruction EG ⟶ borelConstruction EG' :=
  Functor.whiskerLeft (Action.actionMapContinuous G).ι
    (Functor.whiskerRight ((tensoringLeft _).map f.hom) Action.orbitSpace)

/-- The value of `borelMap`. -/
theorem borelMap_app_class {EG EG' : TopGSpace G} (f : EG ⟶ EG') (A : TopGSpace G)
    (e : EG.obj.V) (a : A.obj.V) :
    (borelMap f).app A (borelClass EG A (e, a)) = borelClass EG' A (f.hom.hom e, a) :=
  rfl

/-- The value of the Borel construction on an equivariant map. -/
theorem borelConstruction_map_class (EG : TopGSpace G) {A B : TopGSpace G} (φ : A ⟶ B)
    (e : EG.obj.V) (a : A.obj.V) :
    (borelConstruction EG).map φ (borelClass EG A (e, a)) = borelClass EG B (e, φ.hom.hom a) :=
  rfl

/-- An equivariant homotopy between maps `EG → EG'` gives a homotopy of the maps of Borel
constructions. -/
theorem exists_homotopy_borelMap {EG EG' : TopGSpace G} (f₀ f₁ : EG ⟶ EG')
    (H : C(I × EG.obj.V, EG'.obj.V)) (h₀ : ∀ x, H (0, x) = f₀.hom.hom x)
    (h₁ : ∀ x, H (1, x) = f₁.hom.hom x)
    (hH : ∀ (g : G) t x, H (t, (EG.obj.ρ g).hom x) = (EG'.obj.ρ g).hom (H (t, x)))
    (A : TopGSpace G) :
    ContinuousMap.Homotopic ((borelMap f₀).app A).hom ((borelMap f₁).app A).hom := by
  let K : I × (borelConstruction EG).obj A → (borelConstruction EG').obj A := fun z =>
    Quot.lift (fun p : EG.obj.V × A.obj.V => borelClass EG' A (H (z.1, p.1), p.2))
      (fun p q ⟨g, hg⟩ => by
        obtain rfl : ((EG.obj.ρ g).hom p.1, (A.obj.ρ g).hom p.2) = q := hg
        dsimp only
        rw [hH, borelClass_smul]) z.2
  have hK : Continuous K := by
    refine ((IsOpenQuotientMap.id.prodMap
      (isOpenQuotientMap_borelClass EG A)).isQuotientMap.continuous_iff).2 ?_
    exact (borelClass EG' A).continuous.comp
      ((H.continuous.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).prodMk
        (continuous_snd.comp continuous_snd))
  exact ⟨{
    toFun := K
    continuous_toFun := hK
    map_zero_left := Quot.ind fun p => congrArg (fun e => borelClass EG' A (e, p.2)) (h₀ p.1)
    map_one_left := Quot.ind fun p => congrArg (fun e => borelClass EG' A (e, p.2)) (h₁ p.1) }⟩

end TopGSpace

namespace TopPair.GeneralizedCohomologyTheory

/-- Homotopic maps induce equal maps on the absolute groups. -/
theorem map_eq_of_homotopic (T : GeneralizedCohomologyTheory.{u}) (n : ℤ) {X Y : TopCat.{u}}
    {f g : X ⟶ Y} (h : ContinuousMap.Homotopic f.hom g.hom) :
    (T.A n).map (incl.map f).op = (T.A n).map (incl.map g).op := by
  obtain ⟨H⟩ := h
  let C : TopCat.{u} := TopCat.of (I × X)
  let i (t : I) : X ⟶ C := TopCat.ofHom ⟨fun x => (t, x), by fun_prop⟩
  let p : C ⟶ X := TopCat.ofHom ContinuousMap.snd
  let K : C ⟶ Y := TopCat.ofHom H.toContinuousMap
  have := T.weakEquiv n p (ContinuousMap.isWeakHomotopyEquiv_snd_unitInterval X)
  have hi (t : I) : (T.A n).map (incl.map (i t)).op = inv ((T.A n).map (incl.map p).op) := by
    refine IsIso.eq_inv_of_hom_inv_id ?_
    rw [← Functor.map_comp, ← op_comp, ← Functor.map_comp, show i t ≫ p = 𝟙 X from rfl,
      CategoryTheory.Functor.map_id, op_id, CategoryTheory.Functor.map_id]
  have hf : f = i 0 ≫ K := TopCat.ext fun x => (H.apply_zero x).symm
  have hg : g = i 1 ≫ K := TopCat.ext fun x => (H.apply_one x).symm
  rw [hf, hg, incl.map_comp, incl.map_comp, op_comp, op_comp, (T.A n).map_comp,
    (T.A n).map_comp, hi 0, hi 1]

/-- A map with a homotopy inverse induces isomorphisms on the absolute groups. -/
theorem isIso_map_of_homotopy_inverse (T : GeneralizedCohomologyTheory.{u}) (n : ℤ)
    {X Y : TopCat.{u}} (f : X ⟶ Y) (g : Y ⟶ X)
    (hfg : ContinuousMap.Homotopic (f ≫ g).hom (𝟙 X : X ⟶ X).hom)
    (hgf : ContinuousMap.Homotopic (g ≫ f).hom (𝟙 Y : Y ⟶ Y).hom) :
    IsIso ((T.A n).map (incl.map f).op) := by
  refine ⟨(T.A n).map (incl.map g).op, ?_, ?_⟩
  · have h := T.map_eq_of_homotopic n hgf
    rw [incl.map_comp, op_comp, (T.A n).map_comp] at h
    rw [h, incl.map_id, op_id, (T.A n).map_id]
  · have h := T.map_eq_of_homotopic n hfg
    rw [incl.map_comp, op_comp, (T.A n).map_comp] at h
    rw [h, incl.map_id, op_id, (T.A n).map_id]

end TopPair.GeneralizedCohomologyTheory

namespace Action

open TopGSpace

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (E : TopPair.GeneralizedCohomologyTheory.{u})

/-- An equivariant map between models of `EG` induces isomorphisms, whatever the map. -/
theorem isIso_borelCohomology_change {EG EG' : TopGSpace G}
    (hEG : TopGSpace.IsUniversalFree G EG) (hEG' : TopGSpace.IsUniversalFree G EG') (n : ℤ)
    (f : EG ⟶ EG') (A : TopGSpace G) :
    IsIso ((E.A n).map (TopPair.incl.map ((borelMap f).app A)).op) := by
  have := hEG.2
  have := hEG'.2
  obtain ⟨g⟩ := hEG'.1.nonempty_hom EG
  obtain ⟨H, h₀, h₁, hH⟩ := hEG.1.exists_homotopy (f ≫ g) (𝟙 EG)
  obtain ⟨K, k₀, k₁, hK⟩ := hEG'.1.exists_homotopy (g ≫ f) (𝟙 EG')
  refine E.isIso_map_of_homotopy_inverse n _ ((borelMap g).app A) ?_ ?_
  · convert exists_homotopy_borelMap (f ≫ g) (𝟙 EG) H h₀ h₁ hH A using 2
    · ext z
      exact Quot.inductionOn z fun _ => rfl
    · ext z
      exact Quot.inductionOn z fun _ => rfl
  · convert exists_homotopy_borelMap (g ≫ f) (𝟙 EG') K k₀ k₁ hK A using 2
    · ext z
      exact Quot.inductionOn z fun _ => rfl
    · ext z
      exact Quot.inductionOn z fun _ => rfl

/-- The construction does not depend on the universal free `G`-space: two models give naturally
isomorphic Borel cohomology. -/
theorem nonempty_borelCohomology_iso {EG EG' : TopGSpace G}
    (hEG : TopGSpace.IsUniversalFree G EG) (hEG' : TopGSpace.IsUniversalFree G EG') (n : ℤ) :
    Nonempty (borelCohomology E EG' hEG' n ≅ borelCohomology E EG hEG n) := by
  have := hEG'.2
  obtain ⟨f⟩ := hEG.1.nonempty_hom EG'
  let φ : borelCohomology E EG' hEG' n ⟶ borelCohomology E EG hEG n :=
    Functor.whiskerRight (NatTrans.op (Functor.whiskerRight (borelMap f) TopPair.incl)) (E.A n)
  have : ∀ A, IsIso (φ.app A) := fun A =>
    isIso_borelCohomology_change E hEG hEG' n f A.unop
  have := NatIso.isIso_of_isIso_app φ
  exact ⟨asIso φ⟩

/-- On a free orbit `G × X` the Borel cohomology is `Eⁿ(X)`, naturally in `X`, for every
topological group and every model of `EG`. -/
theorem nonempty_borelCohomology_translation_iso (EG : TopGSpace G)
    (hEG : TopGSpace.IsUniversalFree G EG) (n : ℤ) :
    Nonempty (TopPair.incl.op ⋙ E.A n ≅
      (TopGSpace.translation G).op ⋙ borelCohomology E EG hEG n) := by
  let π : TopGSpace.translation G ⋙ borelConstruction EG ⟶ 𝟭 TopCat.{u} :=
    { app X := TopCat.ofHom ⟨Quot.lift (fun p : EG.obj.V × (G × X) => p.2.2)
          fun p q ⟨g, hg⟩ => by
            obtain rfl : ((EG.obj.ρ g).hom p.1, ((g * p.2.1, p.2.2) : G × X)) = q := hg
            rfl,
        continuous_quot_lift _ (continuous_snd.comp continuous_snd)⟩
      naturality X Y f := TopCat.ext fun z => Quot.inductionOn z fun _ => rfl }
  let φ : TopPair.incl.op ⋙ E.A n ⟶
      (TopGSpace.translation G).op ⋙ borelCohomology E EG hEG n :=
    Functor.whiskerRight (NatTrans.op (Functor.whiskerRight π TopPair.incl)) (E.A n)
  have := hEG.2
  obtain ⟨e₀⟩ := hEG.nonempty
  obtain ⟨c⟩ := (inferInstance : ContractibleSpace EG.obj.V).hequiv_unit
  obtain ⟨y₀, ⟨L⟩⟩ := id_nullhomotopic EG.obj.V
  have hiso : ∀ X : TopCat.{u}, IsIso (φ.app (op X)) := fun X => by
    let s : X ⟶ (borelConstruction EG).obj ((TopGSpace.translation G).obj X) := TopCat.ofHom
      ((borelClass EG ((TopGSpace.translation G).obj X)).comp
        ⟨fun x => (y₀, ((1, x) : G × X)),
          continuous_const.prodMk (continuous_const.prodMk continuous_id)⟩)
    refine E.isIso_map_of_homotopy_inverse n (π.app X) s ?_ (.refl _)
    let T := (TopGSpace.translation G).obj X
    let norm : EG.obj.V × (G × X) → EG.obj.V := fun p => (EG.obj.ρ p.2.1⁻¹).hom p.1
    let K : I × (borelConstruction EG).obj T → (borelConstruction EG).obj T := fun z =>
      Quot.lift (fun p : EG.obj.V × (G × X) =>
        borelClass EG T (L (σ z.1, norm p), ((1, p.2.2) : G × X)))
        (fun p q ⟨g, hg⟩ => by
          obtain rfl : ((EG.obj.ρ g).hom p.1, ((g * p.2.1, p.2.2) : G × X)) = q := hg
          have e : norm ((EG.obj.ρ g).hom p.1, ((g * p.2.1, p.2.2) : G × X)) = norm p := by
            simp only [norm, mul_inv_rev]
            rw [← ConcreteCategory.comp_apply, ← End.mul_def, ← map_mul, inv_mul_cancel_right]
          simp only [e]) z.2
    have hnorm : Continuous norm := EG.property.comp
      ((continuous_fst.comp continuous_snd).inv.prodMk continuous_fst)
    have hK : Continuous K := by
      refine ((IsOpenQuotientMap.id.prodMap
        (isOpenQuotientMap_borelClass EG T)).isQuotientMap.continuous_iff).2 ?_
      exact (borelClass EG T).continuous.comp
        ((L.continuous.comp ((continuous_symm.comp continuous_fst).prodMk
          (hnorm.comp continuous_snd))).prodMk
          (continuous_const.prodMk (continuous_snd.comp (continuous_snd.comp continuous_snd))))
    exact ⟨{
      toFun := K
      continuous_toFun := hK
      map_zero_left := Quot.ind fun p => by
        change borelClass EG T (L (σ 0, norm p), ((1, p.2.2) : G × X)) = _
        rw [unitInterval.symm_zero, L.apply_one]
        rfl
      map_one_left := Quot.ind fun p => by
        change borelClass EG T (L (σ 1, norm p), ((1, p.2.2) : G × X)) = borelClass EG T p
        rw [unitInterval.symm_one, L.apply_zero]
        refine (borelClass_eq_iff EG T _ p).2 ⟨p.2.1, ?_, Prod.ext (mul_one _) rfl⟩
        simp only [norm, ContinuousMap.id_apply]
        rw [← ConcreteCategory.comp_apply, ← End.mul_def, ← map_mul, mul_inv_cancel]
        simp }⟩
  have : ∀ X, IsIso (φ.app X) := fun X => hiso X.unop
  have := NatIso.isIso_of_isIso_app φ
  exact ⟨asIso φ⟩

/-- The Borel cohomology of the empty `G`-space is trivial. -/
theorem subsingleton_borelCohomology_empty (EG : TopGSpace G)
    (hEG : TopGSpace.IsUniversalFree G EG) (n : ℤ) :
    Subsingleton ((borelCohomology E EG hEG n).obj (op (TopGSpace.empty G))) := by
  let Z := (borelConstruction EG).obj (TopGSpace.empty G)
  have : IsEmpty Z := ⟨Quot.ind fun p : EG.obj.V × PEmpty => p.2.elim⟩
  let e : Z ≅ TopCat.of PEmpty.{u + 1} := TopCat.isoOfHomeo
    { toEquiv := Equiv.equivOfIsEmpty Z PEmpty
      continuous_toFun := continuous_of_const fun z => isEmptyElim z
      continuous_invFun := continuous_of_discreteTopology }
  have := E.subsingleton_obj_empty n
  exact ((E.A n).mapIso (TopPair.incl.mapIso e).op).addCommGroupIsoToAddEquiv.symm.subsingleton

/-- For the trivial group Borel cohomology is the cohomology of the underlying space. -/
theorem nonempty_borelCohomology_trivialGroup_iso [Subsingleton G] (EG : TopGSpace G)
    (hEG : TopGSpace.IsUniversalFree G EG) (n : ℤ) :
    Nonempty (borelCohomology E EG hEG n ≅
      ((actionMapContinuous G).ι ⋙ Action.forget TopCat.{u} G ⋙ TopPair.incl).op ⋙ E.A n) := by
  obtain ⟨i⟩ := nonempty_borelCohomology_iso E (isUniversalFree_point G) hEG n
  let pr : ∀ A : TopGSpace G,
      (borelConstruction ⟨Action.trivial G (TopCat.of PUnit.{u + 1}), continuous_snd⟩).obj A ≅
        A.obj.V := fun A =>
    TopCat.isoOfHomeo
      { toFun := Quot.lift (fun p : PUnit.{u + 1} × A.obj.V => p.2) fun p q ⟨g, hg⟩ => by
          obtain rfl := Subsingleton.elim g 1
          simpa using congrArg Prod.snd hg
        invFun := fun a => Quot.mk _ ((PUnit.unit, a) : PUnit.{u + 1} × A.obj.V)
        left_inv := Quot.ind fun _ => rfl
        right_inv := fun _ => rfl
        continuous_toFun := continuous_quot_lift _ continuous_snd
        continuous_invFun := continuous_quot_mk.comp
          (continuous_const.prodMk continuous_id) }
  let nt : borelConstruction ⟨Action.trivial G (TopCat.of PUnit.{u + 1}), continuous_snd⟩ ≅
      (actionMapContinuous G).ι ⋙ Action.forget TopCat.{u} G :=
    NatIso.ofComponents pr fun {A B} f => TopCat.ext (Quot.ind fun _ => rfl)
  exact ⟨i ≪≫ Functor.isoWhiskerRight
    (NatIso.op (Functor.isoWhiskerRight nt.symm TopPair.incl)) (E.A n)⟩

/-! ### The integers: the classifying space is the circle -/

/-- The translation line as a model of `Eℤ`. -/
abbrev lineModel : TopGSpace (Multiplicative ℤ) :=
  ⟨Models.TranslationLine.realLine, actionMapContinuous_of_discrete _ _⟩

/-- Coefficients in the integers. -/
noncomputable abbrev integralCohomology : TopPair.GeneralizedCohomologyTheory.{0} :=
  TopPair.GeneralizedCohomologyTheory.singular ℤ (ModuleCat.of ℤ ℤ)

/-- For `G = ℤ` the homotopy orbit space of a point is the circle. -/
theorem nonempty_borelConstruction_lineModel_point_iso :
    Nonempty ((borelConstruction lineModel).obj (TopGSpace.point (Multiplicative ℤ)) ≅
      TopCat.of Circle) := by
  let q : C(ℝ, (borelConstruction lineModel).obj (TopGSpace.point (Multiplicative ℤ))) :=
    (borelClass lineModel (TopGSpace.point _)).comp
      ⟨fun t => (t, PUnit.unit), continuous_id.prodMk continuous_const⟩
  let P : (borelConstruction lineModel).obj (TopGSpace.point (Multiplicative ℤ)) →
      AddCircle (1 : ℝ) :=
    Quot.lift (fun p : ℝ × PUnit.{1} => (p.1 : AddCircle (1 : ℝ))) fun (p r : ℝ × PUnit.{1})
      ⟨g, hg⟩ => by
      obtain rfl : (((g.toAdd : ℝ) + p.1, PUnit.unit) : ℝ × PUnit.{1}) = r := hg
      change (p.1 : AddCircle (1 : ℝ)) = (((g.toAdd : ℝ) + p.1 : ℝ) : AddCircle (1 : ℝ))
      rw [AddCircle.coe_add, show ((g.toAdd : ℝ) : AddCircle (1 : ℝ)) = 0 from
        (AddCircle.coe_eq_zero_iff (1 : ℝ)).2 ⟨g.toAdd, by simp⟩, zero_add]
  let mk : C(ℝ, AddCircle (1 : ℝ)) := ⟨fun t => (t : AddCircle (1 : ℝ)), AddCircle.continuous_mk' 1⟩
  have hmk : Topology.IsQuotientMap mk := QuotientAddGroup.isQuotientMap_mk _
  have hq : Function.FactorsThrough q mk := fun a b h => by
    obtain ⟨k, hk⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).1
      (show ((b - a : ℝ) : AddCircle (1 : ℝ)) = 0 by
        rw [AddCircle.coe_sub, sub_eq_zero]; exact h.symm)
    refine Quot.sound ⟨Multiplicative.ofAdd k, Prod.ext ?_ rfl⟩
    change (k : ℝ) + a = b
    rw [zsmul_eq_mul, mul_one] at hk
    linarith
  have hl : ∀ t, hmk.lift q hq (mk t) = q t := fun t =>
    congrArg (fun k : C(ℝ, _) => k t) (hmk.lift_comp q hq)
  exact ⟨TopCat.isoOfHomeo (Homeomorph.trans
    { toFun := P
      invFun := hmk.lift q hq
      left_inv := Quot.ind fun p : ℝ × PUnit.{1} => hl p.1
      right_inv := fun z => QuotientAddGroup.induction_on z fun t => congrArg P (hl t)
      continuous_toFun := continuous_quot_lift _
        ((AddCircle.continuous_mk' _).comp continuous_fst)
      continuous_invFun := (hmk.lift q hq).continuous }
    (AddCircle.homeomorphCircle one_ne_zero))⟩

/-- With integral singular cohomology, the first Borel group of a point for the group `ℤ` is not
zero. -/
theorem nontrivial_borelCohomology_int_point :
    Nontrivial ((borelCohomology (TopPair.GeneralizedCohomologyTheory.singular ℤ (ModuleCat.of ℤ ℤ))
      (⟨Models.TranslationLine.realLine, actionMapContinuous_of_discrete _ _⟩ :
        TopGSpace (Multiplicative ℤ)) isUniversalFree_realLine 1).obj
      (op (TopGSpace.point (Multiplicative ℤ)))) := by
  obtain ⟨i⟩ := nonempty_borelConstruction_lineModel_point_iso
  obtain ⟨x, hx⟩ := CircleCohomology.exists_ne_zero ℤ
  have : Nontrivial ((integralCohomology.A 1).obj (op (TopPair.incl.obj (TopCat.of Circle)))) :=
    ⟨⟨x, 0, hx⟩⟩
  exact ((integralCohomology.A 1).mapIso
    (TopPair.incl.mapIso i).op).addCommGroupIsoToAddEquiv.symm.toEquiv.nontrivial

/-- Borel cohomology is not the cohomology of the orbit space: for `ℤ` acting on a point the
latter vanishes in degree one. -/
theorem not_iso_borelCohomology_orbitSpace :
    ¬ Nonempty (borelCohomology integralCohomology lineModel isUniversalFree_realLine 1 ≅
      ((actionMapContinuous (Multiplicative ℤ)).ι ⋙ Action.orbitSpace ⋙ TopPair.incl).op ⋙
        integralCohomology.A 1) := by
  rintro ⟨i⟩
  have := nontrivial_borelCohomology_int_point
  let p : Action.orbitSpace.obj (TopGSpace.point (Multiplicative ℤ)).obj ≅ TopCat.of PUnit :=
    TopCat.isoOfHomeo
      { toFun := fun _ => PUnit.unit
        invFun := fun _ => Quot.mk _ PUnit.unit
        left_inv := Quot.ind fun _ => rfl
        right_inv := fun _ => rfl
        continuous_toFun := continuous_const
        continuous_invFun := continuous_const }
  have := TopPair.GeneralizedCohomologyTheory.subsingleton_singular_point ℤ (ModuleCat.of ℤ ℤ) 1
    one_ne_zero
  let w : (borelCohomology integralCohomology lineModel isUniversalFree_realLine 1).obj
      (op (TopGSpace.point (Multiplicative ℤ))) ≅
      (integralCohomology.A 1).obj (op (TopPair.incl.obj (TopCat.of PUnit.{1}))) :=
    i.app (op (TopGSpace.point (Multiplicative ℤ))) ≪≫
      (integralCohomology.A 1).mapIso (TopPair.incl.mapIso p.symm).op
  exact not_subsingleton _ w.addCommGroupIsoToAddEquiv.subsingleton

/-- Borel cohomology does not forget the action: for `ℤ` acting on a point it differs from the
cohomology of the underlying space. -/
theorem not_iso_borelCohomology_forget :
    ¬ Nonempty (borelCohomology integralCohomology lineModel isUniversalFree_realLine 1 ≅
      ((actionMapContinuous (Multiplicative ℤ)).ι ⋙ Action.forget TopCat.{0} (Multiplicative ℤ) ⋙
        TopPair.incl).op ⋙ integralCohomology.A 1) := by
  rintro ⟨i⟩
  have := nontrivial_borelCohomology_int_point
  have := TopPair.GeneralizedCohomologyTheory.subsingleton_singular_point ℤ (ModuleCat.of ℤ ℤ) 1
    one_ne_zero
  let w : (borelCohomology integralCohomology lineModel isUniversalFree_realLine 1).obj
      (op (TopGSpace.point (Multiplicative ℤ))) ≅
      (integralCohomology.A 1).obj (op (TopPair.incl.obj (TopCat.of PUnit.{1}))) :=
    i.app (op (TopGSpace.point (Multiplicative ℤ)))
  exact not_subsingleton _ w.addCommGroupIsoToAddEquiv.subsingleton

/-! ### The space `EG ×_G A` -/

/-- `EG ×_G ∅` is empty, for every `G`-space `EG`. -/
theorem isEmpty_borelConstruction_empty {G : Type} [Group G] [TopologicalSpace G]
    (EG : TopGSpace G) : IsEmpty ((borelConstruction EG).obj (TopGSpace.empty G)) :=
  ⟨Quot.ind fun p : EG.obj.V × PEmpty.{1} => p.2.elim⟩

/-- `G ×_G pt` is a point: the product is divided by the action. -/
theorem subsingleton_borelConstruction_orbit_point :
    Subsingleton ((borelConstruction ((TopGSpace.translation Circle).obj (TopCat.of PUnit.{1}))).obj
      (TopGSpace.point Circle)) :=
  ⟨Quot.ind fun p => Quot.ind fun q => by
    obtain ⟨⟨g, x⟩, a⟩ := (p : (Circle × PUnit.{1}) × PUnit.{1})
    obtain ⟨⟨h, y⟩, b⟩ := (q : (Circle × PUnit.{1}) × PUnit.{1})
    exact Quot.sound ⟨h * g⁻¹, Prod.ext (Prod.ext (inv_mul_cancel_right h g) rfl) rfl⟩⟩

/-- `pt ×_G G` is a point: the action on the second factor is used. -/
theorem subsingleton_borelConstruction_point_orbit :
    Subsingleton ((borelConstruction (TopGSpace.point Circle)).obj
      ((TopGSpace.translation Circle).obj (TopCat.of PUnit.{1}))) :=
  ⟨Quot.ind fun p => Quot.ind fun q => by
    obtain ⟨a, g, x⟩ := (p : PUnit.{1} × (Circle × PUnit.{1}))
    obtain ⟨b, h, y⟩ := (q : PUnit.{1} × (Circle × PUnit.{1}))
    exact Quot.sound ⟨h * g⁻¹, Prod.ext rfl (Prod.ext (inv_mul_cancel_right h g) rfl)⟩⟩

/-- The classifying space `BS¹ = S^∞ ×_{S¹} pt` has more than one point: the absolute value of
the first coordinate is invariant. -/
theorem nontrivial_borelConstruction_circle_point :
    Nontrivial ((borelConstruction TopGSpace.CircleUniversalSphere.space).obj
      (TopGSpace.point Circle)) := by
  let P := TopGSpace.CircleUniversalSphere.Point
  let z₀ : P := ⟨TopGSpace.CircleUniversalSphere.first, 1,
    TopGSpace.CircleUniversalSphere.first_mem 0⟩
  let z₁ : P := ⟨TopGSpace.CircleUniversalSphere.shift z₀.1, 2,
    TopGSpace.CircleUniversalSphere.shift_mem (TopGSpace.CircleUniversalSphere.first_mem 0)⟩
  refine ⟨⟨borelClass _ _ (z₀, PUnit.unit), borelClass _ _ (z₁, PUnit.unit), fun h => ?_⟩⟩
  obtain ⟨g, hg, -⟩ := (borelClass_eq_iff _ _ _ _).1 h
  have h0 : (g : ℂ) * z₀.1 0 = z₁.1 0 := congrArg (fun z : P => z.1 0) hg
  simp [z₀, z₁, TopGSpace.CircleUniversalSphere.first, TopGSpace.CircleUniversalSphere.shift] at h0

/-! ### The circle group -/

/-- The infinite sphere is a model for the circle, a compact Lie group. -/
theorem exists_isUniversalFree_circle :
    ∃ EG : TopGSpace Circle, TopGSpace.IsUniversalFree Circle EG :=
  ⟨TopGSpace.CircleUniversalSphere.space, TopGSpace.CircleUniversalSphere.isUniversalFree⟩

/-- The circle as a free orbit of itself. -/
noncomputable abbrev circleOrbit : TopGSpace Circle :=
  (TopGSpace.translation Circle).obj (TopCat.of PUnit.{1})

/-- On the free orbit of the circle the first Borel group in singular cohomology vanishes. -/
theorem subsingleton_borelCohomology_circleOrbit :
    Subsingleton ((borelCohomology (TopPair.GeneralizedCohomologyTheory.singular ℤ (ModuleCat.of ℤ ℤ))
      TopGSpace.CircleUniversalSphere.space TopGSpace.CircleUniversalSphere.isUniversalFree 1).obj
      (op ((TopGSpace.translation Circle).obj (TopCat.of PUnit.{1})))) := by
  obtain ⟨i⟩ := nonempty_borelCohomology_translation_iso integralCohomology
    TopGSpace.CircleUniversalSphere.space TopGSpace.CircleUniversalSphere.isUniversalFree 1
  have := TopPair.GeneralizedCohomologyTheory.subsingleton_singular_point ℤ (ModuleCat.of ℤ ℤ) 1
    one_ne_zero
  let w : (integralCohomology.A 1).obj (op (TopPair.incl.obj (TopCat.of PUnit.{1}))) ≅
      (borelCohomology integralCohomology TopGSpace.CircleUniversalSphere.space
        TopGSpace.CircleUniversalSphere.isUniversalFree 1).obj (op circleOrbit) :=
    i.app (op (TopCat.of PUnit.{1}))
  exact w.addCommGroupIsoToAddEquiv.symm.subsingleton

/-- For the circle, Borel cohomology is not the cohomology of the underlying space: on the free
orbit the latter is the non-zero first cohomology of the circle. -/
theorem not_iso_borelCohomology_circle_forget :
    ¬ Nonempty (borelCohomology integralCohomology TopGSpace.CircleUniversalSphere.space
        TopGSpace.CircleUniversalSphere.isUniversalFree 1 ≅
      ((actionMapContinuous Circle).ι ⋙ Action.forget TopCat.{0} Circle ⋙ TopPair.incl).op ⋙
        integralCohomology.A 1) := by
  rintro ⟨i⟩
  have := subsingleton_borelCohomology_circleOrbit
  obtain ⟨x, hx⟩ := CircleCohomology.exists_ne_zero ℤ
  have : Nontrivial ((integralCohomology.A 1).obj (op (TopPair.incl.obj (TopCat.of Circle)))) :=
    ⟨⟨x, 0, hx⟩⟩
  let e : TopCat.of (Circle × PUnit.{1}) ≅ TopCat.of Circle :=
    TopCat.isoOfHomeo (Homeomorph.prodUnique Circle PUnit.{1})
  let w : (borelCohomology integralCohomology TopGSpace.CircleUniversalSphere.space
      TopGSpace.CircleUniversalSphere.isUniversalFree 1).obj (op circleOrbit) ≅
      (integralCohomology.A 1).obj (op (TopPair.incl.obj (TopCat.of Circle))) :=
    i.app (op circleOrbit) ≪≫ (integralCohomology.A 1).mapIso (TopPair.incl.mapIso e.symm).op
  exact not_subsingleton _ w.addCommGroupIsoToAddEquiv.symm.subsingleton

end Action

end BorelCohomologyTests
