import Canon.InfinityCat.FibrewiseIndCompletion
import Canon.Lemmas.DerivedGeometry.SingularSupport.CopowerSupport
import Canon.Lemmas.DerivedGeometry.SingularSupport.VertexInvariance
import Canon.Lemmas.DerivedGeometry.SupportConditions.CartesianHom.SupportedFibre
import Canon.Lemmas.DerivedGeometry.SupportConditions.CartesianHom.SupportedPairs
import Canon.Lemmas.InfinityCat.FullyFaithfulHo
import Canon.Lemmas.InfinityCat.SegalFibrationHomotopy

/-!
# Maps between the values of supported modules

Let `q` be a fibrewise Ind-completion of the family of supported modules over the affines smooth
over `Y` and `j` a diagram of them.  Between the values of supported semifree modules over one
algebra the maps in the homotopy category of the fibre of `q` are the homotopy classes of chain
maps, additively, so the degree zero homology of the algebra acts on these values.

## Main definitions and results

* `DerivedGeometry.Prestack.pairValue`: the value of a supported module.
* `DerivedGeometry.Prestack.pairMap`, `DerivedGeometry.Prestack.pairMap_bijective`,
  `DerivedGeometry.Prestack.pairMapEquiv`: the maps.
* `DerivedGeometry.Prestack.pairScalars`, `DerivedGeometry.Prestack.pairScalars_comm`: the action.
-/

universe u

open CategoryTheory Opposite Simplicial SSet InfinityCat
open SSet.Truncated (HomotopyCategory)
open InfinityCat.SegalFibration (mapHo mapHo_comp)

namespace DerivedGeometry

namespace DGModule

variable {k : Type u} [CommRing k] {R : CommDGAlgCat.{u} k} {M N : SemifreeModule R.obj}

/-- Composition after a multiple of the identity is multiplication. -/
theorem homComp_smul_homId_left (r : CommDGAlgCat.zeroHomology R) {n : ℤ}
    (y : homHomology M.toDGModule N.toDGModule n) :
    homComp (add_zero n) (r • homId N.toDGModule) y = r • y := by
  obtain ⟨a, rfl⟩ := DG.toZeroHomology_surjective r
  rw [DG.smul_homHomology, DG.smul_homHomology,
    ← homComp_assoc (hab := add_zero n) (h := add_zero n), DG.homComp_homId_left]

/-- Composition before a multiple of the identity is multiplication. -/
theorem homComp_smul_homId_right (r : CommDGAlgCat.zeroHomology R) {n : ℤ}
    (y : homHomology M.toDGModule N.toDGModule n) :
    homComp (zero_add n) y (r • homId M.toDGModule) = r • y := by
  obtain ⟨a, rfl⟩ := DG.toZeroHomology_surjective r
  rw [DG.smul_homHomology, DG.smul_homHomology,
    homComp_assoc (hbc := zero_add n) (h' := zero_add n), DG.scalarCycle_comm,
    DG.homComp_homId_right]

end DGModule

namespace Prestack

open DGModule (homClass homCycleOfHom homCycles homComp homId homHomology)

variable {k : Type u} [CommRing k] {Y : Prestack k} [Algebra ℚ k] {D : Type (u + 1)}
  [Category.{u + 1} D] {j : nerve D ⟶ (smoothPoints Y : SSet.{u + 1})} {N : SupportCondition Y}
  {d : D} {M M' M'' : SemifreeModule (levelAlgebra j d).1.obj}

omit [Algebra ℚ k] in
/-- The two supports of a coherent module lie in the same sets. -/
private theorem coherent_support_iff (M : SemifreeModule (levelAlgebra j d).1.obj)
    {S : Set (PrimeSpectrum (DG.SingularityRing (levelAlgebra j d).1))} :
    haveI := Fact.mk (levelAlgebra j d).2
    M.toDGModule.IsCoherent ∧ DG.singularSupport M ⊆ S ↔
      M.toDGModule.IsCoherent ∧ DG.mapSupport M ⊆ S := by
  have := Fact.mk (levelAlgebra j d).2
  refine and_congr_right fun hM => ?_
  have h : DG.mapSupport M = DG.singularSupport M := by
    first
    | exact DG.mapSupport_eq_singularSupport hM
    | exact (DG.singularSupport_eq_mapSupport hM).symm
    | apply DG.mapSupport_eq_support <;> assumption
  rw [h]

omit [Algebra ℚ k] in
/-- A pair is supported exactly when its module is. -/
theorem isSupportedPair_iff (M : SemifreeModule (levelAlgebra j d).1.obj) :
    haveI : Fact (IsSemifree (levelAlgebra j d).1) := ⟨(levelAlgebra j d).2⟩
    IsSupportedPair j N d ⟨levelAlgebra j d, M⟩ ↔ M.toDGModule.IsCoherent ∧
      DG.mapSupport M ⊆ N (j.app (op ⦋0⦌) (nerveEquiv.symm d)) := by
  refine Iff.trans (Iff.of_eq ?_)
    (isCoherentWithSupport_moduleObject_iff M)
  refine congrArg (IsCoherentWithSupport _ _) ((CoherentNerve.eq_vertexOf_obj _).trans ?_)
  exact (CoherentNerve.eq_vertexOf_obj ((moduleCategoryIncl (levelAlgebra j d)).app (op ⦋0⦌)
    (moduleObject (levelAlgebra j d) M))).symm

/-- The supported modules over the algebra at an object. -/
noncomputable abbrev levelModules (j : nerve D ⟶ (smoothPoints Y : SSet.{u + 1}))
    (N : SupportCondition Y) (d : D) :=
  InfinityCat.fullSubcomplex (moduleCategory (levelAlgebra j d))
    (supportedModuleObjects Y N (j.app (op ⦋0⦌) (nerveEquiv.symm d)))

/-- A supported module as an object of the supported modules over its algebra. -/
noncomputable def levelVertex (hM : IsSupportedPair j N d ⟨levelAlgebra j d, M⟩) :
    (levelModules j N d : SSet.{u + 1}) _⦋0⦌ :=
  ⟨moduleObject (levelAlgebra j d) M, (InfinityCat.vertex_mem_fullSubcomplex_iff _).2
    ((isCoherentWithSupport_moduleObject_iff M).2
      ((isSupportedPair_iff M).1 hM))⟩

/-- A chain map between supported modules as an edge of them. -/
noncomputable def levelEdge (hM : IsSupportedPair j N d ⟨levelAlgebra j d, M⟩)
    (hM' : IsSupportedPair j N d ⟨levelAlgebra j d, M'⟩)
    (c : homCycles M.toDGModule M'.toDGModule 0) :
    Edge (levelVertex hM) (levelVertex hM') :=
  Edge.mk ⟨(chainMapEdge c).edge, edge_mem_fullSubcomplex_of_mem (chainMapEdge c)
      ((InfinityCat.vertex_mem_fullSubcomplex_iff _).1 (levelVertex hM).2)
      ((InfinityCat.vertex_mem_fullSubcomplex_iff _).1 (levelVertex hM').2)⟩
    (Subtype.ext (chainMapEdge c).src_eq) (Subtype.ext (chainMapEdge c).tgt_eq)

/-- A map followed by a split sum. -/
theorem comp_split {C : Type*} [Category C] [Preadditive C] {x w : C} {a a' c : x ⟶ w}
    {b b' : w ⟶ x} {r r' : x ⟶ x} (h : c ≫ b = r) (h' : c ≫ b' = r') :
    c ≫ (b ≫ a + b' ≫ a') = r ≫ a + r' ≫ a' := by
  rw [Preadditive.comp_add, ← Category.assoc, ← Category.assoc, h, h']

variable {Z : SSet.{u + 1}} {q : Z ⟶ (smoothPoints Y : SSet.{u + 1})}
  {i : (supportedModules Y N : SSet.{u + 1}) ⟶ Z} (hi : i ≫ q = supportedModulesProj Y N)

variable (d) in
/-- The supported modules over the algebra at an object, in the fibre of `q`. -/
noncomputable def toFibre :
    (levelModules j N d : SSet.{u + 1}) ⟶
      (fibre q (j.app (op ⦋0⦌) (nerveEquiv.symm d)) : SSet.{u + 1}) :=
  supportedFibreMap Y N (j.app (op ⦋0⦌) (nerveEquiv.symm d)) ≫ fibreMap i hi _

/-- **The value of a supported module**, in the homotopy category of the fibre. -/
noncomputable abbrev pairValue (hM : IsSupportedPair j N d ⟨levelAlgebra j d, M⟩) :
    ((truncation 2).obj
      (fibre q (j.app (op ⦋0⦌) (nerveEquiv.symm d)) : SSet.{u + 1})).HomotopyCategory :=
  (mapHo (toFibre d hi)).obj (HomotopyCategory.mk (levelVertex hM))

variable (hM : IsSupportedPair j N d ⟨levelAlgebra j d, M⟩)
  (hM' : IsSupportedPair j N d ⟨levelAlgebra j d, M'⟩)
  (hM'' : IsSupportedPair j N d ⟨levelAlgebra j d, M''⟩)

/-- The class of a chain map among the supported modules. -/
noncomputable abbrev levelClass (c : homCycles M.toDGModule M'.toDGModule 0) :
    HomotopyCategory.mk (V := (truncation 2).obj (levelModules j N d : SSet.{u + 1}))
      (levelVertex hM) ⟶ HomotopyCategory.mk (levelVertex hM') :=
  HomotopyCategory.homMk (levelEdge hM hM' c).toTruncated

/-- Classes among the supported modules are those of chain maps. -/
theorem levelClass_eq_iff {c c' : homCycles M.toDGModule M'.toDGModule 0} :
    levelClass hM hM' c = levelClass hM hM' c' ↔ homClass c = homClass c' := by
  have := quasicategory_moduleCategory (levelAlgebra j d)
  have := faithful_mapHomotopyCategory_ι
    (supportedModuleObjects Y N (j.app (op ⦋0⦌) (nerveEquiv.symm d)))
  exact ⟨fun h => homMk_chainMapEdge_eq_iff.1
      (congrArg (mapHo (levelModules j N d).ι).map h),
    fun h => (mapHo (levelModules j N d).ι).map_injective (homMk_chainMapEdge_eq_iff.2 h)⟩

/-- **The maps between values of supported modules.** -/
noncomputable def pairMap (y : homHomology M.toDGModule M'.toDGModule 0) :
    pairValue hi hM ⟶ pairValue hi hM' :=
  Quotient.liftOn' y (fun c => (mapHo (toFibre d hi)).map (levelClass hM hM' c))
    fun _ _ h => congrArg _ ((levelClass_eq_iff hM hM').2 (Quotient.sound' h))

/-- The map of a class is that of the chain map. -/
theorem pairMap_homClass (c : homCycles M.toDGModule M'.toDGModule 0) :
    pairMap hi hM hM' (homClass c) = (mapHo (toFibre d hi)).map (levelClass hM hM' c) :=
  rfl

/-- Composites. -/
theorem pairMap_comp (y : homHomology M.toDGModule M'.toDGModule 0)
    (y' : homHomology M'.toDGModule M''.toDGModule 0) :
    pairMap hi hM hM' y ≫ pairMap hi hM' hM'' y' =
      pairMap hi hM hM'' (homComp (add_zero 0) y' y) := by
  obtain ⟨c, rfl⟩ := QuotientAddGroup.mk_surjective y
  obtain ⟨c', rfl⟩ := QuotientAddGroup.mk_surjective y'
  refine ((mapHo (toFibre d hi)).map_comp _ _).symm.trans (congrArg _ ?_)
  have := quasicategory_moduleCategory (levelAlgebra j d)
  have := faithful_mapHomotopyCategory_ι
    (supportedModuleObjects Y N (j.app (op ⦋0⦌) (nerveEquiv.symm d)))
  exact (mapHo (levelModules j N d).ι).map_injective
    (((mapHo _).map_comp _ _).trans (homMk_chainMapEdge_comp c c'))

/-- Identities. -/
theorem pairMap_homId : pairMap hi hM hM (homId M.toDGModule) = 𝟙 (pairValue hi hM) := by
  refine (congrArg (mapHo (toFibre d hi)).map ?_).trans ((mapHo (toFibre d hi)).map_id _)
  have := quasicategory_moduleCategory (levelAlgebra j d)
  have := faithful_mapHomotopyCategory_ι
    (supportedModuleObjects Y N (j.app (op ⦋0⦌) (nerveEquiv.symm d)))
  refine (mapHo (levelModules j N d).ι).map_injective
    (Eq.trans ?_ ((mapHo (levelModules j N d).ι).map_id _).symm)
  exact (homMk_chainMapEdge_eq_iff.2 (congrArg homClass (Subtype.ext rfl))).trans
    (homMk_chainMapEdge_id (R := levelAlgebra j d))

variable (hind : ∀ s, IsIndCompletion.{u} (fibreMap i hi s))

include hind in
/-- **Maps between values are classes of chain maps.** -/
theorem pairMap_bijective : Function.Bijective (pairMap hi hM hM') := by
  have := quasicategory_moduleCategory (levelAlgebra j d)
  obtain ⟨hq₁, hq₂, -, hff, -⟩ := hind (j.app (op ⦋0⦌) (nerveEquiv.symm d))
  have := faithful_mapHomotopyCategory_of_isFullyFaithful hff
  have := full_mapHomotopyCategory_of_isFullyFaithful hff
  have := isIso_supportedFibreMap Y N (j.app (op ⦋0⦌) (nerveEquiv.symm d))
  let e := asIso (supportedFibreMap Y N (j.app (op ⦋0⦌) (nerveEquiv.symm d)))
  have hid : ∀ {A B : SSet.{u + 1}} (f : A ⟶ B) (g : B ⟶ A), f ≫ g = 𝟙 A →
      mapHo f ⋙ mapHo g = 𝟭 _ := fun f g h => by
    rw [← mapHo_comp, h]
    exact HomotopyCategory.functor_ext (fun _ => rfl) fun _ _ _ =>
      ((Category.id_comp _).trans (Category.comp_id _)).symm
  let E := CategoryTheory.Equivalence.mk (mapHo e.hom) (mapHo e.inv)
    (eqToIso (hid _ _ e.hom_inv_id).symm) (eqToIso (hid _ _ e.inv_hom_id))
  have : (mapHo e.hom).Full := inferInstanceAs E.functor.Full
  have : (mapHo e.hom).Faithful := inferInstanceAs E.functor.Faithful
  refine ⟨fun y y' h => ?_, fun f => ?_⟩
  · obtain ⟨c, rfl⟩ := QuotientAddGroup.mk_surjective y
    obtain ⟨c', rfl⟩ := QuotientAddGroup.mk_surjective y'
    refine (levelClass_eq_iff hM hM').1 ((mapHo e.hom).map_injective
      ((mapHo (fibreMap i hi (j.app (op ⦋0⦌) (nerveEquiv.symm d)))).map_injective ?_))
    exact h
  · obtain ⟨g, hg⟩ :=
      (mapHo (fibreMap i hi (j.app (op ⦋0⦌) (nerveEquiv.symm d)))).map_surjective
        (X := (mapHo e.hom).obj (HomotopyCategory.mk (levelVertex hM)))
        (Y := (mapHo e.hom).obj (HomotopyCategory.mk (levelVertex hM'))) f
    obtain ⟨g', rfl⟩ := (mapHo e.hom).map_surjective g
    have : Quasicategory (levelModules j N d : SSet.{u + 1}) := quasicategory_fullSubcomplex _
    obtain ⟨E', rfl⟩ := TwoCells.exists_homMk_eq g'
    obtain ⟨c, hc⟩ := exists_chainMapEdge_eq (E'.map (levelModules j N d).ι)
    obtain rfl : E' = levelEdge hM hM' c :=
      Edge.ext (Subtype.ext (congrArg Edge.edge hc))
    exact ⟨homClass c, hg⟩

variable [Preadditive ((truncation 2).obj
  (fibre q (j.app (op ⦋0⦌) (nerveEquiv.symm d)) : SSet.{u + 1})).HomotopyCategory]

include hind in
/-- The zero class gives zero. -/
theorem pairMap_zero : pairMap hi hM hM' 0 = 0 := by
  obtain ⟨g, hg⟩ := (pairMap_bijective hi hM hM' hind).2 0
  have h : homComp (add_zero 0) g 0 = g := (pairMap_bijective hi hM hM' hind).1
    ((pairMap_comp hi hM hM hM' 0 g).symm.trans (by rw [hg, Limits.comp_zero]))
  rw [map_zero] at h
  exact (congrArg _ h).trans hg

include hind in
/-- A module split by two classes has the sum of the two inclusions as the sum of their maps. -/
theorem pairMap_add_of_split {S : SemifreeModule (levelAlgebra j d).1.obj}
    (hS : IsSupportedPair j N d ⟨levelAlgebra j d, S⟩)
    {a a' : homHomology M.toDGModule S.toDGModule 0}
    {b b' : homHomology S.toDGModule M.toDGModule 0}
    (h₁ : homComp (add_zero 0) b a = homId M.toDGModule) (h₂ : homComp (add_zero 0) b' a = 0)
    (h₃ : homComp (add_zero 0) b a' = 0) (h₄ : homComp (add_zero 0) b' a' = homId M.toDGModule)
    (h : homComp (add_zero 0) a b + homComp (add_zero 0) a' b' = homId S.toDGModule) :
    pairMap hi hM hS (a + a') = pairMap hi hM hS a + pairMap hi hM hS a' := by
  have hb : ∀ c, pairMap hi hM hS c ≫ pairMap hi hS hM b =
      pairMap hi hM hM (homComp (add_zero 0) b c) := fun c => pairMap_comp hi hM hS hM c b
  have hb' : ∀ c, pairMap hi hM hS c ≫ pairMap hi hS hM b' =
      pairMap hi hM hM (homComp (add_zero 0) b' c) := fun c => pairMap_comp hi hM hS hM c b'
  have h1 : pairMap hi hM hM (homId M.toDGModule) = 𝟙 (pairValue hi hM) := pairMap_homId hi hM
  have h0 : pairMap hi hM hM 0 = 0 := pairMap_zero hi hM hM hind
  obtain ⟨e, he⟩ := (pairMap_bijective hi hS hS hind).2
    (pairMap hi hS hM b ≫ pairMap hi hM hS a + pairMap hi hS hM b' ≫ pairMap hi hM hS a')
  have ha : homComp (add_zero 0) e a = a :=
    (pairMap_bijective hi hM hS hind).1 <| (pairMap_comp hi hM hS hS a e).symm.trans <|
      (congrArg (pairMap hi hM hS a ≫ ·) he).trans <|
        (comp_split ((hb a).trans ((congrArg _ h₁).trans h1))
          ((hb' a).trans ((congrArg _ h₂).trans h0))).trans <|
          (congrArg₂ (· + ·) (Category.id_comp _) Limits.zero_comp).trans (add_zero _)
  have ha' : homComp (add_zero 0) e a' = a' :=
    (pairMap_bijective hi hM hS hind).1 <| (pairMap_comp hi hM hS hS a' e).symm.trans <|
      (congrArg (pairMap hi hM hS a' ≫ ·) he).trans <|
        (comp_split ((hb a').trans ((congrArg _ h₃).trans h0))
          ((hb' a').trans ((congrArg _ h₄).trans h1))).trans <|
          (congrArg₂ (· + ·) Limits.zero_comp (Category.id_comp _)).trans (zero_add _)
  have hid : homComp (add_zero 0) e (homId S.toDGModule) = homId S.toDGModule := by
    rw [← h, map_add, DGModule.homComp_assoc (hbc := add_zero 0) (h' := add_zero 0),
      DGModule.homComp_assoc (hbc := add_zero 0) (h' := add_zero 0), ha, ha']
  rw [DG.homComp_homId_right] at hid
  have he' := he.symm.trans ((congrArg _ hid).trans (pairMap_homId hi hS))
  have hl : homComp (add_zero 0) b (a + a') = homId M.toDGModule := by
    rw [map_add, h₁, h₃, add_zero]
  have hr : homComp (add_zero 0) b' (a + a') = homId M.toDGModule := by
    rw [map_add, h₂, h₄, zero_add]
  exact (Category.comp_id _).symm.trans <| (congrArg (pairMap hi hM hS (a + a') ≫ ·) he').symm.trans
    <| (comp_split ((hb (a + a')).trans ((congrArg _ hl).trans h1))
      ((hb' (a + a')).trans ((congrArg _ hr).trans h1))).trans
      (congrArg₂ (· + ·) (Category.id_comp _) (Category.id_comp _))

omit [Algebra ℚ k] [Preadditive ((truncation 2).obj
  (fibre q (j.app (op ⦋0⦌) (nerveEquiv.symm d)) : SSet.{u + 1})).HomotopyCategory] in
include hM in
/-- A supported module is a summand of a supported module split by two copies of it. -/
theorem exists_split : ∃ (S : SemifreeModule (levelAlgebra j d).1.obj)
    (_ : IsSupportedPair j N d ⟨levelAlgebra j d, S⟩)
    (a a' : homHomology M.toDGModule S.toDGModule 0)
    (b b' : homHomology S.toDGModule M.toDGModule 0),
    homComp (add_zero 0) b a = homId M.toDGModule ∧ homComp (add_zero 0) b' a = 0 ∧
      homComp (add_zero 0) b a' = 0 ∧ homComp (add_zero 0) b' a' = homId M.toDGModule ∧
      homComp (add_zero 0) a b + homComp (add_zero 0) a' b' = homId S.toDGModule := by
  have : Fact (IsSemifree (levelAlgebra j d).1) := ⟨(levelAlgebra j d).2⟩
  let ι := fun b : ULift.{u} Bool =>
    homCycleOfHom (SemifreeModule.sigmaIncl (fun _ : ULift.{u} Bool => M) b)
  let π := fun b : ULift.{u} Bool => homCycleOfHom (SemifreeModule.copowerProj M b)
  have hπι : ∀ b b', homComp (add_zero 0) (homClass (π b')) (homClass (ι b)) =
      if b = b' then homId M.toDGModule else 0 := fun b b' => by
    refine (DGModule.homComp_homClass _ _ _).trans ?_
    split_ifs with h
    · refine congrArg homClass (Subtype.ext (AddMonoidHom.ext fun x => ?_))
      exact (SemifreeModule.copowerProj_sigmaIncl M b' b x).trans (if_pos h)
    · refine (congrArg homClass (Subtype.ext (AddMonoidHom.ext fun x => ?_) :
        _ = (0 : homCycles M.toDGModule M.toDGModule 0))).trans (QuotientAddGroup.mk_zero _)
      exact (SemifreeModule.copowerProj_sigmaIncl M b' b x).trans (if_neg h)
  refine ⟨SemifreeModule.sigma fun _ : ULift.{u} Bool => M, (isSupportedPair_iff _).2
    ⟨SemifreeModule.isCoherent_copower M ((isSupportedPair_iff M).1 hM).1,
      (DG.mapSupport_copower_subset M).trans ((isSupportedPair_iff M).1 hM).2⟩,
    homClass (ι ⟨true⟩), homClass (ι ⟨false⟩), homClass (π ⟨true⟩), homClass (π ⟨false⟩),
    (hπι _ _).trans (if_pos rfl), (hπι _ _).trans (if_neg (by decide)),
    (hπι _ _).trans (if_neg (by decide)), (hπι _ _).trans (if_pos rfl), ?_⟩
  rw [DGModule.homComp_homClass, DGModule.homComp_homClass]
  refine (QuotientAddGroup.mk_add _ _ _).symm.trans
    (congrArg homClass (Subtype.ext (AddMonoidHom.ext fun x => ?_)))
  refine Eq.trans ?_ (SemifreeModule.sum_sigmaIncl_copowerProj M x)
  refine Eq.trans ?_ (Equiv.ulift.symm.sum_comp _)
  rw [Fintype.sum_bool]
  rfl

include hind in
/-- **The maps are additive.** -/
theorem pairMap_add (f g : homHomology M.toDGModule M'.toDGModule 0) :
    pairMap hi hM hM' (f + g) = pairMap hi hM hM' f + pairMap hi hM hM' g := by
  obtain ⟨S, hS, a, a', b, b', h₁, h₂, h₃, h₄, h⟩ := exists_split hM
  let u := homComp (add_zero 0) f b + homComp (add_zero 0) g b'
  have hua : homComp (add_zero 0) u a = f := by
    simp only [u, map_add, AddMonoidHom.add_apply]
    rw [← DGModule.homComp_assoc (hab := add_zero 0) (h := add_zero 0),
      ← DGModule.homComp_assoc (hab := add_zero 0) (h := add_zero 0), h₁, h₂, map_zero,
      DG.homComp_homId_right, add_zero]
  have hua' : homComp (add_zero 0) u a' = g := by
    simp only [u, map_add, AddMonoidHom.add_apply]
    rw [← DGModule.homComp_assoc (hab := add_zero 0) (h := add_zero 0),
      ← DGModule.homComp_assoc (hab := add_zero 0) (h := add_zero 0), h₃, h₄, map_zero,
      DG.homComp_homId_right, zero_add]
  have hfg : f + g = homComp (add_zero 0) u (a + a') := by rw [map_add, hua, hua']
  rw [hfg, ← pairMap_comp hi hM hS hM' (a + a') u,
    pairMap_add_of_split hi hM hind hS h₁ h₂ h₃ h₄ h, Preadditive.add_comp, pairMap_comp,
    pairMap_comp, hua, hua']

/-- **The maps between values as a group.** -/
noncomputable def pairMapEquiv :
    homHomology M.toDGModule M'.toDGModule 0 ≃+ (pairValue hi hM ⟶ pairValue hi hM') :=
  AddEquiv.mk' (Equiv.ofBijective _ (pairMap_bijective hi hM hM' hind))
    (pairMap_add hi hM hM' hind)

/-- **The action of degree zero homology on a value.** -/
noncomputable def pairScalars :
    CommDGAlgCat.zeroHomology (levelAlgebra j d).1 →+* End (pairValue hi hM) :=
  RingHom.mk'
    { toFun := fun r => pairMap hi hM hM (r • homId M.toDGModule)
      map_one' := (congrArg (pairMap hi hM hM) (one_smul _ _)).trans (pairMap_homId hi hM)
      map_mul' := fun r s =>
        ((congrArg (pairMap hi hM hM) (mul_smul r s (homId M.toDGModule))).trans
          (congrArg (pairMap hi hM hM) (DGModule.homComp_smul_homId_left r _)).symm).trans
          (pairMap_comp hi hM hM hM _ _).symm }
    fun r s => (congrArg (pairMap hi hM hM) (add_smul r s (homId M.toDGModule))).trans
      (pairMap_add hi hM hM hind _ _)

/-- Multiples of classes are composites with scalars. -/
theorem pairMap_smul (r : CommDGAlgCat.zeroHomology (levelAlgebra j d).1)
    (y : homHomology M.toDGModule M'.toDGModule 0) :
    pairMap hi hM hM' (r • y) = pairScalars hi hM hind r ≫ pairMap hi hM hM' y :=
  ((pairMap_comp hi hM hM hM' _ _).trans
    (congrArg _ (DGModule.homComp_smul_homId_right r y))).symm

/-- **The action commutes with every map of values.** -/
theorem pairScalars_comm (r : CommDGAlgCat.zeroHomology (levelAlgebra j d).1)
    (f : pairValue hi hM ⟶ pairValue hi hM') :
    pairScalars hi hM hind r ≫ f = f ≫ pairScalars hi hM' hind r := by
  obtain ⟨y, rfl⟩ := (pairMap_bijective hi hM hM' hind).2 f
  refine (pairMap_smul hi hM hM' hind r y).symm.trans ?_
  exact ((pairMap_comp hi hM hM' hM' _ _).trans
    (congrArg _ (DGModule.homComp_smul_homId_left r y))).symm

end Prestack

end DerivedGeometry
