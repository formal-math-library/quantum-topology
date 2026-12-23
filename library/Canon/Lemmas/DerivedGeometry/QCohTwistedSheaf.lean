import Canon.Lemmas.DerivedGeometry.AffineSheaves.InitialPoint
import Canon.Lemmas.DerivedGeometry.DG.ModuleFamilyLifts
import Canon.Lemmas.DerivedGeometry.DG.TupleConstantForms
import Canon.Lemmas.InfinityCat.CoCartesianSections
import Canon.Lemmas.InfinityCat.UnderlyingMap
import Mathlib.CategoryTheory.CodiscreteCategory

/-!
# Homotopic maps of prestacks with different pullbacks

Over `ℚ` let `Y` be the prestack whose space of points over every algebra is the contractible
groupoid on two objects.  The point has two homotopic maps to `Y`, and a sheaf on `Y` may take
isomorphic but different modules at the two: here the free modules on one generator of rank `0`
and of rank `1`.

## Main result

* `DerivedGeometry.Prestack.exists_homotopy_pullback_ne`
-/

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet
open InfinityCat (NFin FinPtd)

noncomputable section

namespace DerivedGeometry.Prestack

/-- Evaluation of a pulled back sheaf at a dg point is evaluation at its image. -/
theorem coCartesianSectionsEval_pullback {k : Type} [CommRing k] [Algebra ℚ k] {X Y : Prestack k}
    (f : X ⟶ Y) (x : (dgPoints X : SSet.{1}) _⦋0⦌) (s : (QCohTensor Y : SSet.{1}) _⦋0⦌) :
    (InfinityCat.coCartesianSectionsEval (moduleFamilyProj k)
        (dgPoints.algebra X ▷ NFin.{1}) x).app _ ((pullback f).app _ s) =
      (InfinityCat.coCartesianSectionsEval (moduleFamilyProj k)
        (dgPoints.algebra Y ▷ NFin.{1}) ((dgPointsMap f).app _ x)).app _ s :=
  congrArg (fun p => (MonoidalClosed.uncurry ((QCohTensor Y).ι ≫ fst _ _)).app (op ⦋0⦌) (p, s))
    (NatTrans.naturality_apply (dgPointsMap f) (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op x)

namespace TwistedSheaf

/-- A constant map sends a vertex to its value. -/
theorem const_app_vertex {A B : SSet.{1}} (y : B _⦋0⦌) (x : A _⦋0⦌) :
    (SSet.const y : A ⟶ B).app _ x = y := by
  change B.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op y = y
  rw [SimplexCategory.const_eq_id, op_id, Functor.map_id_apply]

/-- The free module on one generator of degree zero, with the rank of the generator chosen by a
boolean. -/
def line (b : Bool) : SemifreeModule (groundSemifree ℚ).1.obj where
  basis := Unit
  degree _ := 0
  rank _ := if b then 0 else 1
  differential _ := 0
  differential_mem _ _ := zero_mem _
  rank_lt _ _ h := absurd rfl h
  differential_sq _ := map_zero _

/-- The tuple of one line. -/
def lineTuple (b : Bool) : SemifreeTuple ℚ :=
  ⟨groundSemifree ℚ, FinPtd.of 1, fun _ => line b⟩

/-- The two lines as a functor from the contractible groupoid on two objects: their dg modules
are the same. -/
def lines : Codiscrete (ULift.{1} Bool) ⥤ SemifreeTuples ℚ where
  obj b := lineTuple b.as.down
  map {a _} _ := InducedCategory.homMk (𝟙 (lineTuple a.as.down).toModuleTuple)
  map_id _ := rfl
  map_comp _ _ := InducedCategory.hom_ext (Category.id_comp _).symm

/-- The space with two connected vertices. -/
abbrev Interval : SSet.{1} := nerve (Codiscrete (ULift.{1} Bool))

/-- A vertex of the space with two vertices. -/
abbrev bit (b : Bool) : Interval _⦋0⦌ := nerveEquiv.symm ⟨⟨b⟩⟩

/-- The path of lines. -/
def linePath : Interval ⟶ moduleFamily ℚ :=
  nerveMap (lines ⋙ tupleConstantForms ℚ) ≫ CoherentNerve.ofNerve (moduleTuples ℚ).Obj

/-- The path of lines lies over the ground algebra and one position. -/
theorem linePath_proj :
    linePath ≫ moduleFamilyProj ℚ =
      lift (SSet.const (algebraVertex (groundSemifree ℚ))) (SSet.const (NFin.pt.{1} 1)) := by
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, moduleFamilyProj, lift_fst, lift_fst]
    ext d x
    refine EnrichedFunctor.ext _ (fun _ => rfl) fun i j => (Category.comp_id _).trans ?_
    ext e σ
    exact Subtype.ext (Functor.functorHom_ext fun n θ =>
      (tupleExtension_algHom _ n).trans (formsMap_id _ _))
  · rw [Category.assoc, moduleFamilyProj, lift_snd, lift_snd]
    ext d x
    refine (CoherentNerve.toNerveApp_ofOrderFunctor
      (isConstantOnEdges_moduleTuplesToFinPtd ℚ) d.unop.len
      ((show ComposableArrows _ d.unop.len from x) ⋙ lines ⋙ tupleConstantForms ℚ)).trans ?_
    exact Functor.hext (fun _ => rfl) fun p q φ => heq_of_eq (tupleExtension_indexHom _ (op ⦋0⦌))

/-- The rank of the generator tells the two lines apart. -/
theorem linePath_injective :
    linePath.app _ (bit true) ≠ linePath.app _ (bit false) := by
  intro h
  have h' : lineTuple true = lineTuple false :=
    congrArg (fun F : (moduleFamily ℚ) _⦋0⦌ =>
      (show EnrichedFunctor SSet.{0} (SimplicialThickening (ULift.{0} (Fin 1)))
        (moduleTuples ℚ).Obj from F).obj ⟨⟨0⟩⟩) h
  have h'' : ∀ X Y : SemifreeTuple ℚ, X = Y →
      ((∀ a i, (X.obj a).rank i = 0) ↔ ∀ a i, (Y.obj a).rank i = 0) := by
    rintro X _ rfl
    exact Iff.rfl
  exact Nat.one_ne_zero ((h'' _ _ h').1 (fun _ _ => rfl) ⟨0, Nat.one_pos⟩ ())

/-- The projection away from the contractible space is a left fibration. -/
theorem leftFibrations_fst_interval :
    SSet.leftFibrations (fst (animatedAlgebras ℚ) Interval) := by
  classical
  rintro _ _ _ ⟨i, hi⟩
  refine ⟨fun {f g} sq => ?_⟩
  rename_i n
  let c : Fin (n + 2) → Codiscrete (ULift.{1} Bool) := fun j =>
    if hj : stdSimplex.obj₀Equiv.symm j ∈ (Λ[n + 1, i] : (Δ[n + 1] : SSet.{1}).Subcomplex).obj (op ⦋0⦌) then
      nerveEquiv (show (Interval : SSet.{1}) _⦋0⦌ from (f ≫ snd _ _).app (op ⦋0⦌) ⟨_, hj⟩) else ⟨⟨true⟩⟩
  let σ : Δ[n + 1] ⟶ Interval :=
    SSet.yonedaEquiv.symm ({ obj := c, map := fun _ => (),
                             map_id := fun _ => rfl,
                             map_comp := fun _ _ => rfl } : Fin (n + 2) ⥤ _)
  refine ⟨⟨⟨lift g σ, CartesianMonoidalCategory.hom_ext _ _ ?_ ?_, lift_fst _ _⟩⟩⟩
  · rw [Category.assoc, lift_fst]
    exact sq.w.symm
  · rw [Category.assoc, lift_snd]
    ext d ⟨x, hx⟩ j
    refine congrArg (fun z : Codiscrete (ULift.{1} Bool) => z.as.down) ?_
    let θ : ⦋0⦌ ⟶ d.unop := SimplexCategory.const _ _ j
    have hv := (Λ[n + 1, i] : (Δ[n + 1] : SSet.{1}).Subcomplex).map θ.op hx
    have h := ConcreteCategory.congr_hom ((f ≫ snd _ _).naturality θ.op) ⟨x, hx⟩
    have e : stdSimplex.obj₀Equiv.symm ((stdSimplex.objEquiv x).toOrderHom j) =
        (Δ[n + 1] : SSet.{1}).map θ.op x :=
      stdSimplex.obj₀Equiv.injective ((Equiv.apply_symm_apply _ _).trans rfl)
    change c ((stdSimplex.objEquiv x).toOrderHom j) = ((f ≫ snd _ _).app d ⟨x, hx⟩).obj j
    have hm : stdSimplex.obj₀Equiv.symm ((stdSimplex.objEquiv x).toOrderHom j) ∈
        (Λ[n + 1, i] : (Δ[n + 1] : SSet.{1}).Subcomplex).obj (op ⦋0⦌) := by rw [e]; exact hv
    refine (dif_pos hm).trans ?_
    refine Eq.trans ?_ (congrArg nerveEquiv h)
    exact congrArg (fun z => nerveEquiv (show (Interval : SSet.{1}) _⦋0⦌ from (f ≫ snd _ _).app (op ⦋0⦌) z)) (Subtype.ext e)

/-- The prestack with two connected points over every algebra. -/
def twoPoints : Prestack ℚ :=
  ⟨Over.mk (fst (animatedAlgebras ℚ) Interval), leftFibrations_fst_interval⟩

/-- The map of the point at one of the two points. -/
def atBit (b : Bool) : point ℚ ⟶ twoPoints :=
  ObjectProperty.homMk (Over.homMk (lift (𝟙 _) (SSet.const (bit b))) (lift_fst _ _))

/-- The path from one of the two points to the other. -/
def pathEdge (a b : Bool) : (Interval : SSet.{1}).Edge (bit a) (bit b) :=
  nerve.edgeMk (C := Codiscrete (ULift.{1} Bool)) ()

/-- The homotopy between the two maps of the point. -/
def pathHomotopy : (point ℚ).points ⊗ Δ[1] ⟶ twoPoints.points :=
  lift (fst _ _) (snd _ _ ≫ SSet.yonedaEquiv.symm (pathEdge true false).edge)

/-- The homotopy lies over the algebras. -/
theorem pathHomotopy_proj : pathHomotopy ≫ twoPoints.proj = fst _ _ ≫ (point ℚ).proj :=
  (lift_fst _ _).trans (Category.comp_id _).symm

/-- The homotopy starts at the first point. -/
theorem ι₀_pathHomotopy : ι₀ ≫ pathHomotopy = Hom.points (atBit true) := by
  apply CartesianMonoidalCategory.hom_ext
  · exact (Category.assoc _ _ _).trans ((congrArg (ι₀ ≫ ·) (lift_fst _ _)).trans
      ((ι₀_fst _).trans (lift_fst _ _).symm))
  · refine (Category.assoc _ _ _).trans ((congrArg (ι₀ ≫ ·) (lift_snd _ _)).trans ?_)
    rw [← Category.assoc]
    exact (congrArg (· ≫ _) (ι₀_snd _)).trans
      (((SSet.const_comp _ _).trans (congrArg SSet.const
        ((InfinityCat.yonedaEquiv_symm_app_zero _).trans (pathEdge true false).src_eq))).trans
          (lift_snd _ _).symm)

/-- The homotopy ends at the second point. -/
theorem ι₁_pathHomotopy : ι₁ ≫ pathHomotopy = Hom.points (atBit false) := by
  apply CartesianMonoidalCategory.hom_ext
  · exact (Category.assoc _ _ _).trans ((congrArg (ι₁ ≫ ·) (lift_fst _ _)).trans
      ((ι₁_fst _).trans (lift_fst _ _).symm))
  · refine (Category.assoc _ _ _).trans ((congrArg (ι₁ ≫ ·) (lift_snd _ _)).trans ?_)
    rw [← Category.assoc]
    exact (congrArg (· ≫ _) (ι₁_snd _)).trans
      (((SSet.const_comp _ _).trans (congrArg SSet.const
        ((InfinityCat.yonedaEquiv_symm_app_one _).trans (pathEdge true false).tgt_eq))).trans
          (lift_snd _ _).symm)

/-- The base of the family of modules is a quasicategory. -/
theorem quasicategory_base : Quasicategory (DGAlgebra ℚ ⊗ NFin.{1}) := by
  have := quasicategory_dgAlgebra ℚ
  exact ⟨fun n i σ h0 hn => by
    obtain ⟨l₁, h₁⟩ := Quasicategory.hornFilling h0 hn (σ ≫ fst _ _)
    obtain ⟨l₂, h₂⟩ := Quasicategory.hornFilling h0 hn (σ ≫ snd _ _)
    exact ⟨lift l₁ l₂, CartesianMonoidalCategory.hom_ext _ _ (by simpa using h₁)
      (by simpa using h₂)⟩⟩

/-- The path of lines extends to a family of sheaves on the point. -/
theorem exists_lineFamily :
    ∃ F : (dgPoints (point ℚ) : SSet.{1}) ⊗ Interval ⟶ moduleFamily ℚ,
      F ≫ moduleFamilyProj ℚ =
          lift (fst _ _ ≫ dgPoints.algebra (point ℚ)) (SSet.const (NFin.pt.{1} 1)) ∧
        (∀ (e : (dgPoints (point ℚ) : SSet.{1}) _⦋1⦌) (l : Interval _⦋0⦌),
          InfinityCat.IsCoCartesianEdge (moduleFamilyProj ℚ)
            (F.app _ (e, (Interval : SSet.{1}).σ 0 l))) ∧
        lift (SSet.const (groundPoint ℚ)) (𝟙 _) ≫ F = linePath := by
  have := quasicategory_base
  have hy : InfinityCat.IsStronglyInitial (groundPoint ℚ) :=
    (isStronglyInitial_dgPoint_iff (point ℚ) trivialFibrations_point (groundPoint ℚ)).1
      (isStronglyInitial_groundSemifree ℚ)
  have hlift := rlp_evaluation_of_isStronglyInitial
    (isCoCartesianFibration_moduleFamilyProj ℚ) (point ℚ) hy
  have hle : Subcomplex.range linePath ≤
      Mod ((dgPoints.algebra (point ℚ)).app _ (groundPoint ℚ)) :=
    InfinityCat.range_le_fibre _ _ _ (by
      rw [← lift_fst (moduleFamilyToAlgebra ℚ) (moduleFamilyToNFin ℚ), ← Category.assoc,
        ← moduleFamilyProj, linePath_proj, lift_fst]
      rfl)
  obtain ⟨⟨⟨w, -, hw⟩⟩⟩ := (hlift _ (MorphismProperty.monomorphisms.infer_property
    ((⊥ : (Interval : SSet.{1}).Subcomplex).ι))).sq_hasLift
      (f := Subcomplex.isInitialBot.to _) (g := Subcomplex.lift linePath hle)
      ⟨Subcomplex.isInitialBot.hom_ext _ _⟩
  have hwp : w ≫ qcohProj (point ℚ) = SSet.const (NFin.pt.{1} 1) := by
    rw [← evaluation_proj (point ℚ) (groundPoint ℚ), ← Category.assoc, hw]
    exact (Subcomplex.lift_ι_assoc _ _ _).trans ((congrArg (· ≫ snd _ _)
      linePath_proj).trans (lift_snd _ _) :)
  refine ⟨MonoidalClosed.uncurry (w ≫ (QCohTensor (point ℚ)).ι ≫ fst _ _), ?_, fun e l => ?_, ?_⟩
  · refine (InfinityCat.uncurry_coCartesianFamilies_comp w).trans ?_
    refine (congrArg (fun m => (dgPoints (point ℚ) : SSet.{1}) ◁ m ≫
      dgPoints.algebra (point ℚ) ▷ NFin.{1}) hwp).trans ?_
    apply CartesianMonoidalCategory.hom_ext <;> simp
  · exact InfinityCat.isCoCartesianEdge_uncurry_coCartesianFamilies w e l
  · have h := (congrArg (· ≫ (Mod _).ι) hw).trans (Subcomplex.lift_ι _ _)
    refine Eq.trans ?_ h
    rw [Category.assoc]
    refine Eq.trans ?_ (congrArg (w ≫ ·) (Subcomplex.lift_ι _ _)).symm
    rw [InfinityCat.coCartesianSectionsEval, MonoidalClosed.uncurry_natural_left]
    exact (InfinityCat.comp_lift_const_assoc (groundPoint ℚ) w _).symm

/-- The family of sheaves gives a sheaf on the prestack with two points: every edge goes to a
coCartesian one, being the composite of an edge with constant parameter and an invertible one.
Its values at the two points with the ground algebra differ. -/
theorem exists_twistedSheaf_values :
    ∃ s : (QCoh twoPoints : SSet.{1}) _⦋0⦌,
      (InfinityCat.coCartesianSectionsEval (moduleFamilyProj ℚ)
          (dgPoints.algebra (point ℚ) ▷ NFin.{1}) (groundPoint ℚ)).app _
            ((pullback (atBit true)).app _ s.1) ≠
        (InfinityCat.coCartesianSectionsEval (moduleFamilyProj ℚ)
          (dgPoints.algebra (point ℚ) ▷ NFin.{1}) (groundPoint ℚ)).app _
            ((pullback (atBit false)).app _ s.1) := by
  obtain ⟨F, hF, hFe, hF₀⟩ := exists_lineFamily
  have := quasicategory_base
  have hq := (isCoCartesianFibration_moduleFamilyProj ℚ).1
  let a : (dgPoints twoPoints : SSet.{1}) ⟶ (dgPoints (point ℚ) : SSet.{1}) ⊗ Interval :=
    lift (dgPointsMap (toPoint twoPoints)) ((dgPoints twoPoints).ι ≫ fst _ _ ≫ snd _ _)
  have hs : (a ≫ F) ≫ moduleFamilyProj ℚ =
      lift (dgPoints.algebra twoPoints) (SSet.const (NFin.pt.{1} 1)) := by
    rw [Category.assoc, hF, comp_lift, ← Category.assoc, lift_fst, dgPointsMap_algebra,
      SSet.comp_const]
  have he : ∀ z : (dgPoints twoPoints : SSet.{1}) _⦋1⦌,
      InfinityCat.IsCoCartesianEdge (moduleFamilyProj ℚ) ((a ≫ F).app _ z) := by
    intro z
    let P : SSet.{1} := (dgPoints (point ℚ) : SSet.{1})
    let e : P _⦋1⦌ := (a.app _ z).1
    let l : Interval _⦋1⦌ := (a.app _ z).2
    let t : (P ⊗ Interval) _⦋2⦌ := (P.σ 1 e, (Interval : SSet.{1}).σ 0 l)
    have h₁ : (P ⊗ Interval).δ 1 t = a.app _ z :=
      Prod.ext (δ_comp_σ_self_apply (i := 1) e) (δ_comp_σ_succ_apply (i := 0) l)
    have h₂ : (P ⊗ Interval).δ 2 t = (e, (Interval : SSet.{1}).σ 0 ((Interval : SSet.{1}).δ 1 l)) :=
      Prod.ext (δ_comp_σ_succ_apply (i := 1) e)
        (δ_comp_σ_of_gt_apply (i := 1) (j := 0) (by decide) l)
    have h₀ : (P ⊗ Interval).δ 0 t = (P.σ 0 (P.δ 0 e), l) :=
      Prod.ext (δ_comp_σ_of_le_apply (i := 0) (j := 0) (by decide) e)
        (δ_comp_σ_self_apply (i := 0) l)
    change InfinityCat.IsCoCartesianEdge _ (F.app _ (a.app _ z))
    rw [← h₁, δ_naturality_apply]
    refine InfinityCat.IsCoCartesianEdge.long_of_triangle hq _ ?_ ?_
    · rw [← δ_naturality_apply, h₂]
      exact hFe _ _
    · rw [← δ_naturality_apply, h₀]
      let J : Interval ⟶ P ⊗ Interval := lift (SSet.const (P.δ 0 e)) (𝟙 _)
      have hJ : F.app _ (P.σ 0 (P.δ 0 e), l) = (J ≫ F).app _ l :=
        congrArg (fun p => F.app _ ((p, l) : (P ⊗ Interval) _⦋1⦌))
          (InfinityCat.const_app_one (P.δ 0 e) l).symm
      rw [hJ]
      let E : (Interval : SSet.{1}).Edge ((Interval : SSet.{1}).δ 1 l)
          ((Interval : SSet.{1}).δ 0 l) := Edge.mk l rfl rfl
      refine InfinityCat.isCoCartesianEdge_of_isInvertibleEdge hq (E.map (J ≫ F)) ?_
      obtain ⟨x, hx⟩ := nerveEquiv.symm.surjective ((Interval : SSet.{1}).δ 1 l)
      obtain ⟨y, hy⟩ := nerveEquiv.symm.surjective ((Interval : SSet.{1}).δ 0 l)
      let E' : (Interval : SSet.{1}).Edge (nerveEquiv.symm x) (nerveEquiv.symm y) :=
        Edge.mk l hx.symm hy.symm
      obtain ⟨f, hf⟩ := nerve.edgeMk_surjective E'
      let I : Edge.InvStruct (nerve.edgeMk f) :=
        { inv := nerve.edgeMk ((Codiscrete.iso y x).hom)
          homInvId := ((nerve.nonempty_compStruct_iff f (Codiscrete.iso y x).hom (𝟙 x)).2
            rfl).some.ofEq rfl rfl (Edge.ext_iff.1 (nerve.edgeMk_id x))
          invHomId := ((nerve.nonempty_compStruct_iff (Codiscrete.iso y x).hom f (𝟙 y)).2
            rfl).some.ofEq rfl rfl (Edge.ext_iff.1 (nerve.edgeMk_id y)) }
      exact ⟨(I.map (J ≫ F)).ofEq
        (congrArg ((J ≫ F).app _) (congrArg Edge.edge hf))⟩
  obtain ⟨c, hc, hc'⟩ := InfinityCat.exists_hom_coCartesianSections
    (q := moduleFamilyProj ℚ) (g := dgPoints.algebra twoPoints ▷ NFin.{1})
    (L := (Δ[0] : SSet.{1})) (fst _ _ ≫ a ≫ F) (SSet.const (NFin.pt.{1} 1))
    (by
      rw [Category.assoc, hs, comp_lift, SSet.comp_const]
      apply CartesianMonoidalCategory.hom_ext <;> simp)
    fun e _ => he e
  let σ₀ : (Δ[0] : SSet.{1}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  refine ⟨⟨c.app _ σ₀, (InfinityCat.vertex_mem_fibre_iff _ _ _).2
    (ConcreteCategory.congr_hom (NatTrans.congr_app hc' _) σ₀)⟩, fun h => linePath_injective ?_⟩
  have key : ∀ b : Bool,
      (InfinityCat.coCartesianSectionsEval (moduleFamilyProj ℚ)
        (dgPoints.algebra (point ℚ) ▷ NFin.{1}) (groundPoint ℚ)).app _
          ((pullback (atBit b)).app _ (c.app _ σ₀)) = linePath.app _ (bit b) := by
    intro b
    let x := (dgPointsMap (atBit b)).app (op ⦋0⦌) (groundPoint ℚ)
    have hax : a.app (op ⦋0⦌) x = (groundPoint ℚ, bit b) := Prod.ext (Subtype.ext rfl) rfl
    refine (coCartesianSectionsEval_pullback (atBit b) (groundPoint ℚ) _).trans ?_
    refine (NatTrans.comp_app_apply _ _ _ _).trans ?_
    have hx : ((lift (SSet.const x) (𝟙 (QCohTensor twoPoints : SSet.{1}))).app (op ⦋0⦌))
        (c.app (op ⦋0⦌) σ₀) = (x, c.app (op ⦋0⦌) σ₀) :=
      Prod.ext (const_app_vertex x (c.app (op ⦋0⦌) σ₀)) rfl
    refine (congrArg _ hx).trans ?_
    refine Eq.trans (b := (MonoidalClosed.uncurry (c ≫ (QCohTensor twoPoints).ι ≫ fst _ _)).app
      (op ⦋0⦌) (x, σ₀)) ?_ ?_
    · rw [MonoidalClosed.uncurry_natural_left]
      rfl
    · refine (ConcreteCategory.congr_hom (NatTrans.congr_app hc (op ⦋0⦌))
        ((x, σ₀) : ((dgPoints twoPoints : SSet.{1}) ⊗ (Δ[0] : SSet.{1})).obj (op ⦋0⦌))).trans ?_
      refine (NatTrans.comp_app_apply (fst _ _) (a ≫ F) _ _).trans ?_
      refine (NatTrans.comp_app_apply a F _ _).trans ?_
      refine (congrArg (F.app (op ⦋0⦌)) hax).trans ?_
      have h₀ := ConcreteCategory.congr_hom (NatTrans.congr_app hF₀ (op ⦋0⦌)) (bit b)
      replace h₀ := (NatTrans.comp_app_apply _ F _ _).symm.trans h₀
      refine Eq.trans (congrArg (F.app (op ⦋0⦌)) ?_) h₀
      exact Prod.ext (const_app_vertex (groundPoint ℚ) (bit b)).symm rfl
  exact (key true).symm.trans (h.trans (key false))

/-- The pullbacks of the twisted sheaf to the two points differ. -/
theorem exists_twistedSheaf :
    ∃ s : (QCoh twoPoints : SSet.{1}) _⦋0⦌,
      (underlyingPullback (atBit true)).app _ s ≠ (underlyingPullback (atBit false)).app _ s := by
  obtain ⟨s, hs⟩ := exists_twistedSheaf_values
  refine ⟨s, fun h => hs ?_⟩
  exact congrArg (fun z => (InfinityCat.coCartesianSectionsEval (moduleFamilyProj ℚ)
    (dgPoints.algebra (point ℚ) ▷ NFin.{1}) (groundPoint ℚ)).app (op ⦋0⦌) z)
      (congrArg Subtype.val h)

end TwistedSheaf

open TwistedSheaf in
/-- Two homotopic maps of prestacks may pull a quasi-coherent sheaf back to two different
sheaves. -/
theorem exists_homotopy_pullback_ne :
    ∃ (Y : Prestack ℚ) (f g : point ℚ ⟶ Y) (h : (point ℚ).points ⊗ Δ[1] ⟶ Y.points)
      (_ : h ≫ Y.proj = fst _ _ ≫ (point ℚ).proj), ι₀ ≫ h = Hom.points f ∧
        ι₁ ≫ h = Hom.points g ∧ underlyingPullback f ≠ underlyingPullback g :=
  by
  obtain ⟨s, hs⟩ := exists_twistedSheaf
  refine ⟨twoPoints, atBit true, atBit false, pathHomotopy, pathHomotopy_proj, ι₀_pathHomotopy,
    ι₁_pathHomotopy, fun h => hs ?_⟩
  rw [h]

end DerivedGeometry.Prestack

end
