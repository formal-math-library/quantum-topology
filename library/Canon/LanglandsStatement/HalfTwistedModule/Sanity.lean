import Canon.AlgebraicTopology.Quasicategory.Presentable.Foundations.Sanity
import Canon.LanglandsStatement.HalfTwist.Sanity
import Canon.LanglandsStatement.HalfTwistedModule
import Canon.LanglandsStatement.TwistedCohomology.Sanity
import Canon.Lemmas.DerivedGeometry.AffineSheaves.InitialPoint
import Canon.Lemmas.DerivedGeometry.AnimatedDG.MappingKan
import Canon.Lemmas.DerivedGeometry.DG.ModuleFamilySegal
import Canon.Lemmas.DerivedGeometry.DGModule.ModuleZeroVertex
import Canon.Lemmas.DerivedGeometry.NegatedSheavesEdge
import Canon.Lemmas.DerivedGeometry.NegatedSheavesZero
import Canon.Lemmas.DerivedGeometry.QCohInitialPoint
import Canon.Lemmas.DerivedGeometry.QCohPointValues
import Canon.Lemmas.DerivedGeometry.QCohSymmetricMonoidal
import Canon.Lemmas.DerivedGeometry.UnitSheaf
import Canon.Lemmas.DerivedGeometry.ZeroSheafPoint
import Canon.Lemmas.InfinityCat.BaseChange
import Canon.Lemmas.InfinityCat.CoCartesianDegenerate
import Canon.Lemmas.InfinityCat.EquivalentOver
import Canon.Lemmas.InfinityCat.FullSubcomplex
import Canon.Lemmas.InfinityCat.FunctorModuleVertices
import Canon.Lemmas.InfinityCat.InitialValues
import Canon.Lemmas.InfinityCat.ModuleUnit.SelfDomain
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.RestrictionAdjoint
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.SectionsRestrictionHom
import Canon.Lemmas.InfinityCat.SectionsTStructure
import Canon.Lemmas.InfinityCat.Stable.ZeroSuspension
import Canon.Lemmas.InfinityCat.TrivialFibrationSpan
import Canon.Lemmas.InfinityCat.UnitObjectExists
import Canon.Lemmas.LanglandsStatement.HalfTwistedModule.CorepresentedFibre
import Canon.Lemmas.LanglandsStatement.HalfTwistedModule.FibreFunctor
import Canon.Lemmas.LanglandsStatement.HalfTwistedModule.Untwisting
import Canon.Lemmas.LanglandsStatement.SquareRootGerbe.EmptyLine

/-!
# Tests of half-twisted D-modules as a module

An object with no acting complexes lies in the module exactly when its marked entry is
half-twisted, and every half-twisted D-module is such an entry; the structure sheaf of the gerbe
of the trivial line on the final prestack is not.  Half-twisted D-modules are a module over
complexes, and taking their fibre at a point of the gerbe is linear.

On the gerbe of a line on the prestack without points, a functor to complexes is compactly
corepresented when its value is the zero complex and not when its value is the ground ring, and
the latter functor is not linear over complexes.
-/

noncomputable section

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet InfinityCat

namespace LanglandsStatement.HalfTwistedModuleSanity

open DerivedGeometry TwistedCohomologySanity

variable {k : Type u} [CommRing k] [Algebra ℚ k] {X : ClassicalPrestack k} (L : StackLine X)

theorem isMonoidal (Y : Prestack k) : IsSymmetricMonoidal (Prestack.qcohProj Y) :=
  have := quasicategory_dgAlgebra k
  Prestack.isSymmetricMonoidal_qcohProj (isCoCartesianFamily_moduleFamilyProj k) Y

/-- The de Rham prestack of the gerbe of square roots of a line. -/
abbrev gerbe : Prestack k :=
  (squareRootGerbe L).deRham

/-- The marked entry of an object of the module of all D-modules. -/
abbrev marked : (Prestack.sheafModule (gerbe L) : SSet.{u + 1}) ⟶ Prestack.QCohTensor (gerbe L) :=
  functorModule.marked (Prestack.qcohProj (gerbe L))
    (Prestack.pullback (Prestack.toPoint (gerbe L)))

/-- The marked sets of an object of the module of all D-modules. -/
abbrev base : (Prestack.sheafModule (gerbe L) : SSet.{u + 1}) ⟶ NMarked.{u + 1} Unit :=
  functorModule.toBase (Prestack.qcohProj (gerbe L))
    (Prestack.pullback (Prestack.toPoint (gerbe L)))

theorem innerFibration_base : InnerFibration (base L) :=
  functorModule.innerFibration_toBase
    (isMonoidal (gerbe L)).isCoCartesianFibration
    (isMonoidal (Prestack.point k)).isCoCartesianFibration.1
    (Prestack.pullback_proj _)

/-- An object with no acting complexes is in the module exactly when its marked entry is
half-twisted. -/
theorem vertex_mem_iff {w : (Prestack.sheafModule (gerbe L) : SSet.{u + 1}) _⦋0⦌}
    (hw : (base L).app _ w = NMarked.pt.{u + 1} 0) :
    w ∈ (halfTwistedModule L).obj (op ⦋0⦌) ↔
      ∃ F : (halfTwisted L : SSet.{u + 1}) _⦋0⦌, F.1.1 = (marked L).app _ w := by
  have hid : (NMarked.forgetEdge.{u + 1} Unit 0).edge =
      (NMarked.{u + 1} Unit).σ 0 (NMarked.pt 0) := by
    refine Eq.trans ?_ (nerve.σ₀_mk₀_eq (MarkedFin.of.{u + 1} (ι := Unit) 0)).symm
    exact congrArg ComposableArrows.mk₁ (funext fun i : Fin 0 => i.elim0)
  refine (vertex_mem_fullSubcomplex_iff _).trans ⟨fun h => ?_, ?_⟩
  · exact h 0 ((Prestack.sheafModule (gerbe L) : SSet.{u + 1}).σ 0 w)
      ((SSet.σ_naturality_apply (base L) 0 w).trans (by rw [hw, hid]))
      (isCoCartesianEdge_σ_zero (innerFibration_base L) w)
      (δ_comp_σ_succ_apply (i := (0 : Fin 1)) w) ⟨w, (vertex_mem_fibre_iff _ _ _).2 hw⟩
      (δ_comp_σ_self_apply (i := (0 : Fin 1)) w).symm
  · rintro ⟨F, hF⟩ n e he hc hsrc y hy
    obtain rfl : n = 0 := by
      have h' : NMarked.pt.{u + 1} (ι := Unit) n = NMarked.pt 0 :=
        ((NMarked.forgetEdge.{u + 1} Unit n).src_eq.symm.trans
          (congrArg ((NMarked.{u + 1} Unit).δ 1) he.symm)).trans
            ((SSet.δ_naturality_apply (base L) 1 e).symm.trans
              ((congrArg ((base L).app _) hsrc).trans hw))
      exact congrArg (fun c => (c.obj 0).card) h'
    obtain ⟨⟨I⟩, hb⟩ := functorModule.exists_invertibleEdge_marked
      (isMonoidal (gerbe L)).isCoCartesianFibration
      (isMonoidal (Prestack.point k)).isCoCartesianFibration.1
      (Prestack.pullback_proj _) he hc
    have hE : (marked L).app _ e ∈ (Prestack.QCoh (gerbe L)).obj (op ⦋1⦌) :=
      (Subcomplex.mem_ofSimplex_obj_iff _ _).2 ⟨SimplexCategory.σ 0, hb.symm⟩
    let h : Edge F.1 ((Prestack.QCoh (gerbe L) : SSet.{u + 1}).δ 0 ⟨_, hE⟩) :=
      Edge.mk ⟨_, hE⟩
      (Subtype.ext (((SSet.δ_naturality_apply (marked L) 1 e).symm.trans
        (congrArg ((marked L).app _) hsrc)).trans hF.symm)) rfl
    have hi : (Prestack.QCoh (gerbe L) : SSet.{u + 1}).IsInvertibleEdge h.edge := by
      have hcc := Straightening.isCoCartesianEdge_of_vertical_invertible
        (isMonoidal (gerbe L)).isCoCartesianFibration _
        ⟨I.inv, I.inv, ⟨I.homInvId⟩, ⟨I.invHomId⟩⟩ hb
      have := (isMonoidal (gerbe L)).isCoCartesianFibration.1
      exact IsCoCartesianEdge.invStruct_fibre (Edge.mk' (⟨_, hE⟩ :
        (fibre (Prestack.qcohProj (gerbe L)) (NFin.pt.{u + 1} 1) : SSet.{u + 1}) _⦋1⦌)) hcc
    refine ⟨⟨_, mem_halfTwisted_of_invertibleEdge h ((isInvertibleEdge_iff_edge h).2 hi) F.2⟩, ?_⟩
    change (Prestack.QCohTensor (gerbe L) : SSet.{u + 1}).δ 0 ((marked L).app _ e) =
      (marked L).app _ y.1
    rw [← SSet.δ_naturality_apply, hy]

/-- Every half-twisted D-module is the marked entry of an object of the module with no acting
complexes. -/
theorem exists_vertex (F : (halfTwisted L : SSet.{u + 1}) _⦋0⦌) :
    ∃ w : (halfTwistedModule L : SSet.{u + 1}) _⦋0⦌,
      (halfTwistedModule.toBase L).app _ w = NMarked.pt.{u + 1} 0 ∧
        (marked L).app _ w.1 = F.1.1 := by
  let C : SymmetricMonoidalInfinityCategory.{u + 1} :=
    ⟨_, Prestack.qcohProj (Prestack.point k), isMonoidal _⟩
  obtain ⟨v⟩ := C.nonempty_fibre_zero
  obtain ⟨w, hw, hF⟩ := functorModule.exists_vertex (isMonoidal (gerbe L))
    (Prestack.pullback_proj (Prestack.toPoint (gerbe L))) ((vertex_mem_fibre_iff _ _ _).1 v.2)
    ((vertex_mem_fibre_iff _ _ _).1 F.1.2)
  exact ⟨⟨w, (vertex_mem_iff L hw).2 ⟨F, hF.symm⟩⟩, hw, hF⟩

/-- For the trivial line on the final prestack the structure sheaf is the marked entry of an
object that is not in the module. -/
theorem exists_not_mem [Nontrivial k] :
    ∃ w : (Prestack.sheafModule
        (squareRootGerbe (StackLine.trivial (ClassicalPrestack.base k))).deRham :
          SSet.{u + 1}) _⦋0⦌,
      (base _).app _ w = NMarked.pt.{u + 1} 0 ∧
        w ∉ (halfTwistedModule (StackLine.trivial (ClassicalPrestack.base k))).obj (op ⦋0⦌) := by
  let L₀ := StackLine.trivial (ClassicalPrestack.base k)
  let O := Prestack.structureSheaf (squareRootGerbe L₀).deRham
  let C : SymmetricMonoidalInfinityCategory.{u + 1} :=
    ⟨_, Prestack.qcohProj (Prestack.point k), isMonoidal _⟩
  obtain ⟨v⟩ := C.nonempty_fibre_zero
  obtain ⟨w, hw, hO⟩ := functorModule.exists_vertex (isMonoidal (squareRootGerbe L₀).deRham)
    (Prestack.pullback_proj (Prestack.toPoint (squareRootGerbe L₀).deRham))
    ((vertex_mem_fibre_iff _ _ _).1 v.2) ((vertex_mem_fibre_iff _ _ _).1 O.2)
  refine ⟨w, hw, fun hmem => ?_⟩
  obtain ⟨F, hF⟩ := (vertex_mem_iff L₀ hw).1 hmem
  have hOF : F.1 = O := Subtype.ext (hF.trans hO)
  let a : (animatedAlgebras k) _⦋0⦌ := (toAnimated k).app _ (groundVertex k)
  let A : CommAlgCat.{u} k :=
    ComposableArrows.obj' ((animatedAlgebras.reducedPiZero k).app _ a) 0
  obtain ⟨P, hP, -⟩ := SquareRootGerbeSanity.exists_trivial_root
    (X := ClassicalPrestack.base k) A
  let q : (squareRootGerbe L₀).deRham.points _⦋0⦌ :=
    ⟨(ComposableArrows.mk₀ P, a), ComposableArrows.ext₀ hP⟩
  refine HalfTwistSanity.pullback_not_mem L₀ O
    (Prestack.dgPoints.algebra _ ≫ unitSection k) ?_ ⟨(q, groundVertex k), rfl⟩ ?_
    (hOF ▸ F.2)
  · refine (InfinityCat.homVertexEquiv _ _).symm_apply_apply _ |>.trans ?_
    rw [← Category.assoc, Prestack.dgPointsMap_algebra]
  · refine (ConcreteCategory.congr_hom (NatTrans.congr_app
      ((InfinityCat.homVertexEquiv _ _).symm_apply_apply
        (Prestack.dgPoints.algebra (squareRootGerbe L₀).deRham ≫ unitSection k))
      (op ⦋0⦌)) _).trans ?_
    exact (unitSection_algebraVertex (groundSemifree k)).trans rfl

/-- The zero D-module is half-twisted, and is the marked entry of an object of the module. -/
theorem exists_vertex_zeroSheaf :
    ∃ w : (halfTwistedModule L : SSet.{u + 1}) _⦋0⦌,
      (halfTwistedModule.toBase L).app _ w = NMarked.pt.{u + 1} 0 ∧
        (marked L).app _ w.1 = (Prestack.zeroSheaf (gerbe L)).1 :=
  exists_vertex L ⟨Prestack.zeroSheaf (gerbe L), (vertex_mem_fullSubcomplex_iff _).2
    fun e he => by
    obtain ⟨-, -, R, -, hR⟩ := he
    exact Prestack.isNegatedBy_zeroSheaf e R hR⟩

/-- Complexes act on the half-twisted D-modules, which are the objects with no acting complexes. -/
theorem isCommutativeModule_halfTwistedModule :
    IsCommutativeModule (Prestack.qcohProj (Prestack.point k)) (halfTwistedModule.toBase L)
        (halfTwistedModule.toAlgebra L) ∧
      ∃ o : (fibre (halfTwistedModule.toBase L) (NMarked.pt.{u + 1} 0) : SSet.{u + 1}) ⟶
        halfTwisted L, InfinityCat.IsEquivalence o :=
  ⟨halfTwistedModule.isCommutativeModule,
    halfTwistedModule.exists_isEquivalence_underlying.imp fun _ h => h.1⟩

/-- A complex tensored with a half-twisted D-module is half-twisted. -/
theorem exists_tensor (F : (halfTwisted L : SSet.{u + 1}) _⦋0⦌) :
    ∃ Ψ : (Prestack.QCoh (Prestack.point k) : SSet.{u + 1}) ⟶ halfTwisted L,
      IsTensorWith F.1 (Prestack.underlyingPullback (Prestack.toPoint (gerbe L)))
        (Ψ ≫ (halfTwisted L).ι) :=
  exists_isTensorWith_halfTwisted F

/-- If half-twisted D-modules pull back to a prestack by an equivalence, as to the base of a
trivialised line (`LanglandsTheory.isEquivalence_halfTwisted_sqrtSection`), they are its sheaves as
modules over complexes. -/
theorem exists_isEquivalence_sheafModule {Y : Prestack k} (g : Y ⟶ gerbe L)
    (hg : InfinityCat.IsEquivalence ((halfTwisted L).ι ≫ Prestack.underlyingPullback g)) :
    ∃ Θ : (halfTwistedModule L : SSet.{u + 1}) ⟶ Prestack.sheafModule Y,
      InfinityCat.IsEquivalence Θ ∧
        IsCocontinuousModuleFunctor.{u} (halfTwistedModule.toBase L) (halfTwistedModule.toAlgebra L)
          (functorModule.toBase _ _) (functorModule.toAlgebra _ _) Θ :=
  (halfTwistedModule.exists_isEquivalence_of_pullback g hg).imp fun _ h => ⟨h.1, h.2.1⟩

/-- Linearity over complexes only depends on the functor up to natural equivalence. -/
theorem isVectLinear_congr 
    {c c' : (halfTwisted L : SSet.{u + 1}) ⟶ Prestack.QCoh (Prestack.point k)}
    (h : AreNaturallyEquivalent c c') (hc : IsVectLinear c) : IsVectLinear c' := by
  have := quasicategory_dgAlgebra k
  have := (isMonoidal (Prestack.point k)).isCoCartesianFibration.1
  have : Quasicategory NFin.{u + 1} := inferInstanceAs (Quasicategory (nerve _))
  have := quasicategory_of_innerFibration (Prestack.qcohProj (Prestack.point k))
  obtain ⟨Λ, hΛ, hb, o, ho, he⟩ := hc
  exact ⟨Λ, hΛ, hb, o, ho, he.trans ((h.comp_right _).comp_left o)⟩

/-- Objects of the infinity-category of sheaves that are naturally equivalent as families of
sheaves are isomorphic. -/
theorem nonempty_iso_of_areNaturallyEquivalent_ι {A : SSet.{u + 1}} {Y : Prestack k}
    {F G : A ⟶ Prestack.QCoh Y}
    (h : AreNaturallyEquivalent (F ≫ (Prestack.QCoh Y).ι) (G ≫ (Prestack.QCoh Y).ι))
    (a : A _⦋0⦌) : Nonempty (hoObj (F.app _ a) ≅ hoObj (G.app _ a)) := by
  obtain ⟨H, h₀, h₁, hH⟩ := h
  have := (isMonoidal Y).isCoCartesianFibration.1
  let x := (F.app _ a).1
  let y := (G.app _ a).1
  let f : Edge x y := Edge.mk (SSet.yonedaEquiv (lift (SSet.const a) (𝟙 Δ[1]) ≫ H))
    ((δ_one_component H a).trans (congrArg (fun z : A ⟶ _ => z.app _ a) h₀))
    ((δ_zero_component H a).trans (congrArg (fun z : A ⟶ _ => z.app _ a) h₁))
  have hf : InfinityCat.IsInvertibleEdge f :=
    isInvertibleEdge_of_edge_eq (f := Edge.mk' _) rfl (hH a)
  have hx : (Prestack.qcohProj Y).app _ x = NFin.pt 1 :=
    (vertex_mem_fibre_iff _ _ _).1 (F.app _ a).2
  have hy : (Prestack.qcohProj Y).app _ y = NFin.pt 1 :=
    (vertex_mem_fibre_iff _ _ _).1 (G.app _ a).2
  have hs : (Prestack.qcohProj Y).app _ f.edge = NFin.σ 0 (NFin.pt.{u + 1} 1) := by
    obtain ⟨g, -, ⟨c⟩, -⟩ := hf.map (Prestack.qcohProj Y)
    let eφ : Edge (NFin.pt.{u + 1} 1) (NFin.pt.{u + 1} 1) :=
      Edge.mk ((Prestack.qcohProj Y).app _ f.edge)
        ((f.map _).src_eq.trans hx) ((f.map _).tgt_eq.trans hy)
    let eψ : Edge (NFin.pt.{u + 1} 1) (NFin.pt.{u + 1} 1) :=
      Edge.mk g.edge (g.src_eq.trans hy) (g.tgt_eq.trans hx)
    let φ : FinPtd.of.{u + 1} 1 ⟶ FinPtd.of 1 := nerve.homEquiv eφ
    let ψ : FinPtd.of.{u + 1} 1 ⟶ FinPtd.of 1 := nerve.homEquiv eψ
    have hc : φ ≫ ψ = 𝟙 _ :=
      (nerve.homEquiv_comp (show Edge.CompStruct eφ eψ (Edge.id _) from
        Edge.CompStruct.mk c.simplex c.d₂ c.d₀ (c.d₁.trans (congrArg (NFin.σ 0) hx)))).trans
        (nerve.homEquiv_id _)
    have hφ : φ = 𝟙 _ := funext fun i => by
      obtain rfl : i = 0 := Subsingleton.elim _ _
      rcases hv : φ 0 with _ | j
      · have := congrFun hc 0
        change (φ 0).bind ψ = some 0 at this
        rw [hv] at this
        exact absurd this (by simp)
      · exact congrArg some (Subsingleton.elim _ _)
    exact congrArg Edge.edge (nerve.homEquiv.injective
      (show nerve.homEquiv eφ = nerve.homEquiv (Edge.id (NFin.pt.{u + 1} 1)) from
        hφ.trans (nerve.homEquiv_id (NFin.pt.{u + 1} 1)).symm))
  obtain ⟨e, he, hi⟩ := exists_invertible_fibre_edge hf hs
  obtain ⟨i⟩ := nonempty_iso_of_invertible hi
  exact ⟨eqToIso (congrArg hoObj (Subtype.ext (f.src_eq.symm.trans
    (congrArg ((Prestack.QCohTensor Y : SSet.{u + 1}).δ 1) he.symm)))) ≪≫ i ≪≫
    eqToIso (congrArg hoObj (Subtype.ext ((congrArg ((Prestack.QCohTensor Y : SSet.{u + 1}).δ 0)
      he).trans f.tgt_eq)))⟩

section SelfModule

variable {B : SSet.{u + 1}} (q : B ⟶ NFin.{u + 1})

/-- Over pointed finite sets themselves a module over itself is the marked sets. -/
theorem rlp_selfModule_toBase (hq : IsCoCartesianFibration q) [IsIso q] :
    (MorphismProperty.monomorphisms SSet.{u + 1}).rlp (selfModule.toBase q) :=
  (show TransformationArrows.start q MarkedFin.forgetMarked ≫ Limits.pullback.snd _ _ =
      selfModule.toBase q from Limits.pullback.lift_snd _ _ _) ▸
    MorphismProperty.comp_mem _ _ _ (TransformationArrows.rlp_start hq)
      (@MorphismProperty.rlp_of_isIso _ _ _ _ _ 
        (Limits.pullback.snd q (nerveMap MarkedFin.withMarked))
        (Limits.pullback_snd_iso_of_left_iso _ _))

end SelfModule

section Empty

/-- Without points every object with no acting complexes is initial among those of the module. -/
theorem isStronglyInitial_fibre_zero
    (y : (fibre (halfTwistedModule.toBase (emptyLine k)) (NMarked.pt.{u + 1} 0) :
      SSet.{u + 1}) _⦋0⦌) :
    IsStronglyInitial y := by
  intro n σ _
  let qB := Prestack.qcohProj (emptyGerbe k)
  let f := Prestack.pullback (Prestack.toPoint (emptyGerbe k))
  let qV := Prestack.qcohProj (Prestack.point k)
  have hf : f ≫ qB = qV := Prestack.pullback_proj _
  have : IsIso qB := Prestack.isIso_qcohProj_of_isEmpty
    isEmpty_points
  let C : SymmetricMonoidalInfinityCategory.{u + 1} := ⟨_, qV, isMonoidal _⟩
  let m := NMarked.pt.{u + 1} (ι := Unit) 0
  let G : NMarked.{u + 1} Unit ⟶ NFin.{u + 1} := nerveMap MarkedFin.collapse
  have hG : functorModule.toAlgebra qB f ≫ qV = functorModule.toBase qB f ≫ G :=
    (congrArg (functorModule.toAlgebra qB f ≫ ·) hf.symm).trans
      (((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ qB)
        Limits.pullback.condition.symm).trans
        (Category.assoc _ _ _))).trans ((congrArg (Limits.pullback.fst _ _ ≫ ·)
          (selfModule.toAlgebra_comp qB)).trans (Category.assoc _ _ _).symm))
  have hGm : G.app _ m = NFin.pt.{u + 1} 0 := ComposableArrows.ext₀ rfl
  let a : (∂Δ[n + 1] : SSet.{u + 1}) ⟶ functorModule qB f :=
    σ ≫ (fibre _ _).ι ≫ (halfTwistedModule (emptyLine k)).ι
  have ha : a ≫ functorModule.toBase qB f = SSet.const m := by
    have := σ ≫= fibre_ι_comp (halfTwistedModule.toBase (emptyLine k)) m
    rw [SSet.comp_const] at this
    exact ((Category.assoc _ _ _).trans (congrArg (σ ≫ ·) (Category.assoc _ _ _))).trans this
  obtain ⟨g₂, hg₂⟩ := Operators.exists_extension_fibre_zero C ∂Δ[n + 1].ι
    (Subcomplex.lift (a ≫ functorModule.toAlgebra qB f) 
      (range_le_fibre qV (NFin.pt.{u + 1} 0) _ (by
      rw [Category.assoc, hG, reassoc_of% ha, SSet.const_comp, hGm])))
  have := rlp_selfModule_toBase qB (isMonoidal (emptyGerbe k)).isCoCartesianFibration
    ∂Δ[n + 1].ι
    (MorphismProperty.monomorphisms.infer_property _)
  have sq : CommSq (a ≫ Limits.pullback.fst _ _) ∂Δ[n + 1].ι (selfModule.toBase qB)
      (SSet.const m) :=
    ⟨((Category.assoc _ _ _).trans ha).trans (SSet.comp_const _ _).symm⟩
  have hl : sq.lift ≫ selfModule.toBase qB = SSet.const m := sq.fac_right
  let g : Δ[n + 1] ⟶ functorModule qB f := Limits.pullback.lift sq.lift
    (g₂ ≫ (fibre qV (NFin.pt.{u + 1} 0)).ι) (by
      refine (cancel_mono qB).1 ((((Category.assoc _ _ _).trans ((congrArg (sq.lift ≫ ·)
        (selfModule.toAlgebra_comp qB)).trans (Category.assoc _ _ _).symm)).trans
          ((congrArg (· ≫ G) hl).trans (SSet.const_comp _ _))).trans ?_)
      refine (congrArg SSet.const hGm).trans ?_
      rw [Category.assoc, Category.assoc, hf, fibre_ι_comp, SSet.comp_const])
  have hgb : g ≫ functorModule.toBase qB f = SSet.const m := by
    rw [functorModule.toBase, Limits.pullback.lift_fst_assoc, hl]
  have hg : ∂Δ[n + 1].ι ≫ g = a := by
    refine Limits.pullback.hom_ext ?_ ?_
    · rw [Category.assoc, Limits.pullback.lift_fst, sq.fac_left]
    · rw [Category.assoc, Limits.pullback.lift_snd, reassoc_of% hg₂, Subcomplex.lift_ι]
      rfl
  have hr : Subcomplex.range g ≤ halfTwistedModule (emptyLine k) :=
    range_le_fullSubcomplex g fun z => by
      have hz : (base (emptyLine k)).app _ (g.app _ z) = m :=
        (ConcreteCategory.congr_hom (NatTrans.congr_app hgb (op ⦋0⦌)) z).trans
          (InfinityCat.const_app_zero m z)
      exact ((vertex_mem_fullSubcomplex_iff _).1 ((vertex_mem_iff (emptyLine k) hz).2
        ⟨⟨⟨_, functorModule.marked_mem_underlying _ _ hz⟩, 
          mem_halfTwisted_empty _⟩, rfl⟩))
  refine ⟨Subcomplex.lift (Subcomplex.lift g hr) (range_le_fibre _ _ _ ?_), ?_⟩
  · rw [halfTwistedModule.toBase, ← Category.assoc, Subcomplex.lift_ι]
    exact hgb
  · rw [← cancel_mono (fibre _ _).ι, ← cancel_mono (halfTwistedModule (emptyLine k)).ι,
      Category.assoc, Category.assoc, Subcomplex.lift_ι_assoc, Subcomplex.lift_ι]
    exact hg

/-- On the point the structure sheaf has more than one endomorphism. -/
theorem not_subsingleton_end_structureSheaf [Nontrivial k] :
    ¬ Subsingleton (hoObj (Prestack.structureSheaf (Prestack.point k)) ⟶
      hoObj (Prestack.structureSheaf (Prestack.point k))) := fun h => by
  have hq : IsCoCartesianFibration (moduleFamilyProj k) :=
    (isCoCartesianFamily_moduleFamilyProj k).1
  let y := Prestack.groundPoint k
  have hy : (Prestack.dgPoints.algebra (Prestack.point k)).app _ y =
    algebraVertex (groundSemifree k) := rfl
  have hE := Prestack.isEquivalence_pointValue hq hy
    ((Prestack.isStronglyInitial_dgPoint_iff _ Prestack.trivialFibrations_point y).1
      (isStronglyInitial_groundSemifree k))
  have hO : (Prestack.pointValue hy).app _ (Prestack.structureSheaf (Prestack.point k)) =
      moduleObject (groundSemifree k) (SemifreeModule.unit (groundSemifree k).1.obj) := by
    refine Subtype.ext (Subtype.ext ?_)
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app
      (Prestack.pointValue_incl hy) (op ⦋0⦌)) _).trans ?_
    refine Eq.trans ?_ ((congrArg ((unitSection k).app _) hy).trans
      (unitSection_algebraVertex (groundSemifree k)))
    refine Eq.trans ?_ (congrArg (fun s : (Prestack.dgPoints (Prestack.point k) : SSet.{u + 1}) ⟶
        moduleFamily k => s.app (op ⦋0⦌) y) ((InfinityCat.homVertexEquiv _ _).symm_apply_apply
      (Prestack.dgPoints.algebra (Prestack.point k) ≫ unitSection k)))
    refine Eq.trans ?_ (congrArg (fun s => s.app (op ⦋0⦌) y)
      (Prestack.sectionMap_eq_qcohFamily (Prestack.structureSheaf (Prestack.point k))).symm)
    let O := Prestack.structureSheaf (Prestack.point k)
    change (Prestack.qcohFamily _).app (op ⦋0⦌)
        ((SSet.const y : (Prestack.QCoh (Prestack.point k) : SSet.{u + 1}) ⟶ _).app _ O, O) =
      (Prestack.qcohFamily _).app (op ⦋0⦌)
        (y, (SSet.const O : (Prestack.dgPoints (Prestack.point k) : SSet.{u + 1}) ⟶ _).app _ y)
    rw [InfinityCat.const_app_zero, InfinityCat.const_app_zero]
  refine Prestack.ZeroOnPoint.not_subsingleton_end_ground (k := k) ?_
  rw [← hO]
  exact ⟨fun f g => by
    obtain ⟨f, rfl⟩ := (hE.bijective_map _ _).2 f
    obtain ⟨g, rfl⟩ := (hE.bijective_map _ _).2 g
    exact congrArg _ (@Subsingleton.elim _ h f g)⟩

/-- Without points the constant functor at the structure sheaf of the point is not linear over
complexes: a colimit-preserving functor sends initial objects to initial objects. -/
theorem not_isVectLinear_const [Nontrivial k] :
    ¬ IsVectLinear (SSet.const (Prestack.structureSheaf (Prestack.point k)) :
      (halfTwisted (emptyLine k) : SSet.{u + 1}) ⟶ _) := by
  rintro ⟨Λ, ⟨-, _, -, hcol⟩, hb, o, -, he⟩
  have := quasicategory_dgAlgebra k
  have hP := (isMonoidal (Prestack.point k)).isCoCartesianFibration
  have := hP.1
  have : Quasicategory NFin.{u + 1} := inferInstanceAs (Quasicategory (nerve _))
  have := quasicategory_of_innerFibration (Prestack.qcohProj (Prestack.point k))
  have : Quasicategory (Prestack.QCoh (Prestack.point k) : SSet.{u + 1}) :=
    quasicategory_fibre (Prestack.qcohProj (Prestack.point k)) (NFin.pt 1)
  obtain ⟨w, hw, -⟩ := exists_vertex_zeroSheaf (emptyLine k)
  let y : (fibre (halfTwistedModule.toBase (emptyLine k)) (NMarked.pt.{u + 1} 0) :
    SSet.{u + 1}) _⦋0⦌ := ⟨w, (vertex_mem_fibre_iff _ _ _).2 hw⟩
  have hi := isHomInitial_app_of_preservesSmallColimits hcol
    (isStronglyInitial_fibre_zero y).isHomInitial
  let qP := Prestack.qcohProj (Prestack.point k)
  let r : (fibre (selfModule.toBase qP) (NMarked.pt.{u + 1} 0) : SSet.{u + 1}) ⟶
      Prestack.QCoh (Prestack.point k) :=
    TransformationArrows.fibreStart (p := qP) (α := MarkedFin.forgetMarked) _ _
      (ComposableArrows.ext₀ rfl)
  have hr : SSet.trivialFibrations r := TransformationArrows.rlp_fibreStart hP _ _ _
  have := quasicategory_of_trivialFibrations hr
  have hrz := ((isStronglyInitial_app_iff_of_trivialFibration hr _).2
    (isStronglyInitial_of_isHomInitial hi)).isHomInitial
  have heq : fibreMap Λ hb (NMarked.pt.{u + 1} 0) ≫ (fibre _ (NMarked.pt.{u + 1} 0)).ι ≫
      selfModule.arrow qP ≫ arrowEnd _ 0 =
      (fibreMap Λ hb (NMarked.pt.{u + 1} 0) ≫ r) ≫ (Prestack.QCoh (Prestack.point k)).ι := by
    rw [Category.assoc]
    exact congrArg (fibreMap Λ hb (NMarked.pt.{u + 1} 0) ≫ ·)
      (TransformationArrows.fibreStart_ι _ _ _).symm
  rw [heq, ← Category.assoc o] at he
  obtain ⟨φ⟩ := nonempty_iso_of_areNaturallyEquivalent_ι he y
  have h1 : (o ≫ SSet.const (Prestack.structureSheaf (Prestack.point k))).app (op ⦋0⦌) y =
      Prestack.structureSheaf (Prestack.point k) := by
    rw [SSet.comp_const]
    exact InfinityCat.const_app_zero _ _
  rw [h1] at φ
  have : Subsingleton (hoObj ((fibreMap Λ hb (NMarked.pt.{u + 1} 0) ≫ r).app (op ⦋0⦌) y) ⟶
      hoObj ((fibreMap Λ hb (NMarked.pt.{u + 1} 0) ≫ r).app (op ⦋0⦌) y)) :=
    subsingleton_hom_of_isHomInitial hrz _
  exact not_subsingleton_end_structureSheaf (φ.homCongr φ).symm.subsingleton

/-- Without points an object over a half-twisted D-module is an object. -/
theorem isIso_overObjects_base
    (Ψ : (Prestack.QCoh (Prestack.point k) : SSet.{u + 1}) ⟶ halfTwisted (emptyLine k))
    (F : (halfTwisted (emptyLine k) : SSet.{u + 1}) _⦋0⦌) :
    IsIso (overObjects.base Ψ F) :=
  ⟨overObjects.mk (𝟙 _) (SSet.const F) (hom_halfTwisted_ext _ _) (hom_halfTwisted_ext _ _),
    overObjects.hom_ext (by rw [Category.assoc, overObjects.mk_base, Category.id_comp,
      Category.comp_id]) (hom_halfTwisted_ext _ _),
    overObjects.mk_base _ _ _ _⟩

/-- Without points the constant functor at the structure sheaf of the point is not corepresented:
right adjoints send final objects to final objects. -/
theorem not_isCompactlyCorepresented_const [Nontrivial k] :
    ¬ IsCompactlyCorepresented (SSet.const (Prestack.structureSheaf (Prestack.point k)) :
      (halfTwisted (emptyLine k) : SSet.{u + 1}) ⟶ _) := by
  rintro ⟨A, Ψ, -, -, ε, -, -, hv⟩
  have := quasicategory_dgAlgebra k
  have := (isMonoidal (Prestack.point k)).isCoCartesianFibration.1
  have : Quasicategory NFin.{u + 1} := inferInstanceAs (Quasicategory (nerve _))
  have := quasicategory_of_innerFibration (Prestack.qcohProj (Prestack.point k))
  have : Quasicategory (Prestack.QCoh (Prestack.point k) : SSet.{u + 1}) :=
    quasicategory_fibre (Prestack.qcohProj (Prestack.point k)) (NFin.pt 1)
  obtain ⟨v, hv, hb⟩ : ∃ v : (overObjects Ψ A) _⦋0⦌, SSet.IsHomTerminal _ v ∧
      (overObjects.base Ψ A).app _ v = (SSet.const (Prestack.structureSheaf (Prestack.point k)) :
        (halfTwisted (emptyLine k) : SSet.{u + 1}) ⟶ _).app _ A := by
    obtain ⟨v, hv, hb, -⟩ := hv A
    exact ⟨v, hv, hb⟩
  have := isIso_overObjects_base Ψ A
  have hr : SSet.trivialFibrations (overObjects.base Ψ A) := MorphismProperty.rlp_of_isIso _ _
  have := quasicategory_of_trivialFibrations hr
  have hO := IsStronglyFinal.app_of_trivialFibration hr
    ((isStronglyFinal_iff_isHomTerminal v).2 hv)
  rw [hb, InfinityCat.const_app_zero] at hO
  exact not_subsingleton_end_structureSheaf (k := k) ⟨fun f g => by
    obtain ⟨f, rfl⟩ := TwoCells.exists_homMk_eq f
    obtain ⟨g, rfl⟩ := TwoCells.exists_homMk_eq g
    exact homMk_eq_of_isStronglyFinal hO f g⟩

/-- Without points the constant functor at a final sheaf of the point is corepresented by the
only object. -/
theorem isCompactlyCorepresented_const
    {z : (Prestack.QCoh (Prestack.point k) : SSet.{u + 1}) _⦋0⦌}
    (hz : IsHomTerminal (Prestack.QCoh (Prestack.point k) : SSet.{u + 1}) z) :
    IsCompactlyCorepresented
      (SSet.const z : (halfTwisted (emptyLine k) : SSet.{u + 1}) ⟶ _) := by
  have := quasicategory_dgAlgebra k
  have := (isMonoidal (Prestack.point k)).isCoCartesianFibration.1
  have : Quasicategory NFin.{u + 1} := inferInstanceAs (Quasicategory (nerve _))
  have := quasicategory_of_innerFibration (Prestack.qcohProj (Prestack.point k))
  have : Quasicategory (Prestack.QCoh (Prestack.point k) : SSet.{u + 1}) :=
    quasicategory_fibre (Prestack.qcohProj (Prestack.point k)) (NFin.pt 1)
  have : IsIso (Prestack.qcohProj (emptyGerbe k)) := Prestack.isIso_qcohProj_of_isEmpty
    isEmpty_points
  let A : (halfTwisted (emptyLine k) : SSet.{u + 1}) _⦋0⦌ :=
    ⟨Prestack.zeroSheaf (emptyGerbe k), mem_halfTwisted_empty _⟩
  have : IsIso (toUnit (halfTwisted (emptyLine k) : SSet.{u + 1})) :=
    ⟨SSet.const A, hom_halfTwisted_ext _ _, toUnit_unique _ _⟩
  refine ⟨A, SSet.const A,
    SSet.FoundationsSanity.isCardinalCompact_of_contractible (MorphismProperty.rlp_of_isIso _ _)
      _ _, isTensorWith_empty _ _ _, ?_⟩
  · refine ⟨fst _ _, hom_halfTwisted_ext _ _, hom_halfTwisted_ext _ _, fun x => ?_⟩
    let x' : (halfTwisted (emptyLine k) : SSet.{u + 1}) _⦋0⦌ := x
    have := isIso_overObjects_base (SSet.const A :
      (Prestack.QCoh (Prestack.point k) : SSet.{u + 1}) ⟶ halfTwisted (emptyLine k)) x'
    have hr : SSet.trivialFibrations (overObjects.base (SSet.const A :
        (Prestack.QCoh (Prestack.point k) : SSet.{u + 1}) ⟶ halfTwisted (emptyLine k)) x') :=
      MorphismProperty.rlp_of_isIso _ _
    have := quasicategory_of_trivialFibrations hr
    have hv := (ConcreteCategory.congr_hom (NatTrans.congr_app (IsIso.inv_hom_id
      (overObjects.base (SSet.const A :
        (Prestack.QCoh (Prestack.point k) : SSet.{u + 1}) ⟶ halfTwisted (emptyLine k)) x'))
      (op ⦋0⦌)) z)
    let v : (overObjects (SSet.const A :
        (Prestack.QCoh (Prestack.point k) : SSet.{u + 1}) ⟶ halfTwisted (emptyLine k)) x') _⦋0⦌ :=
      (inv (overObjects.base _ x')).app (op ⦋0⦌) z
    have hv' : (overObjects.base _ x').app (op ⦋0⦌) v = z := hv
    exact ⟨v, (isStronglyFinal_iff_isHomTerminal v).1 (IsStronglyFinal.of_trivialFibration hr
      (hv'.symm ▸ (isStronglyFinal_iff_isHomTerminal z).2 hz)), hv'.trans
        (InfinityCat.const_app_zero z x).symm, hom_halfTwisted_ext _ _⟩

end Empty

/-- Over a field of characteristic zero the zero sheaf of the point is final. -/
theorem isHomTerminal_zeroSheaf_point (k : Type u) [Field k] [CharZero k] :
    IsHomTerminal (Prestack.QCoh (Prestack.point k) : SSet.{u + 1})
      (Prestack.zeroSheaf (Prestack.point k)) := by
  have := quasicategory_dgAlgebra k
  have hP := (isMonoidal (Prestack.point k)).isCoCartesianFibration
  have := hP.1
  have : Quasicategory NFin.{u + 1} := inferInstanceAs (Quasicategory (nerve _))
  have := quasicategory_of_innerFibration (Prestack.qcohProj (Prestack.point k))
  have : Quasicategory (Prestack.QCoh (Prestack.point k) : SSet.{u + 1}) :=
    quasicategory_fibre (Prestack.qcohProj (Prestack.point k)) (NFin.pt 1)
  have := quasicategory_tensor_NFin (DGAlgebra k)
  let y := Prestack.groundPoint k
  let e := Prestack.evaluation (Prestack.point k) y
  have hr : (MorphismProperty.monomorphisms SSet.{u + 1}).rlp e :=
    Prestack.rlp_evaluation_of_isStronglyInitial (isCoCartesianFamily_moduleFamilyProj k).1 _
      ((Prestack.isStronglyInitial_dgPoint_iff _ Prestack.trivialFibrations_point y).1
        (isStronglyInitial_groundSemifree k))
  have : IsEmpty (zeroSemifree (groundSemifree k)).basis := inferInstanceAs (IsEmpty PEmpty.{u + 1})
  have := quasicategory_moduleCategory (groundSemifree k)
  have hz := (isStronglyFinal_iff_isHomTerminal _).2
    (isZeroVertex_moduleObject_of_isEmpty (zeroSemifree (groundSemifree k))).2
  have hv : ((e.app _ (Prestack.zeroSheaf (Prestack.point k)).1).1) =
      (moduleObject (groundSemifree k) (zeroSemifree (groundSemifree k))).1.1 :=
    (Prestack.evaluation_zeroSheaf _ y).trans ((CoherentNerve.eq_vertexOf_obj
      (C := (moduleTuples k).Obj) _).trans (CoherentNerve.eq_vertexOf_obj
        (C := (moduleTuples k).Obj)
          (moduleObject (groundSemifree k) (zeroSemifree (groundSemifree k))).1.1).symm)
  refine (isStronglyFinal_iff_isHomTerminal _).1 fun n σ hσ => ?_
  let σ' : (∂Δ[n + 1] : SSet.{u + 1}) ⟶ moduleCategory (groundSemifree k) :=
    σ ≫ Prestack.underlyingEvaluation (Prestack.point k) y
  obtain ⟨τ, hτ⟩ := hz n σ' (Subtype.ext (Subtype.ext ((congrArg
    (fun w : (Prestack.QCoh (Prestack.point k) : SSet.{u + 1}) _⦋0⦌ => (e.app _ w.1).1) hσ).trans
      hv)))
  have := hr ∂Δ[n + 1].ι (MorphismProperty.monomorphisms.infer_property _)
  have sq : CommSq (σ ≫ (Prestack.QCoh (Prestack.point k)).ι) ∂Δ[n + 1].ι e
      (τ ≫ (underlying (modProj (algebraVertex (groundSemifree k)))).ι) :=
    ⟨((Category.assoc _ _ _).trans ((congrArg (σ ≫ ·) (Subcomplex.lift_ι _ _).symm).trans
      (Category.assoc _ _ _).symm)).trans ((congrArg (· ≫ _) hτ.symm).trans (Category.assoc _ _ _))⟩
  refine ⟨Subcomplex.lift sq.lift (range_le_fibre _ _ _ ?_), ?_⟩
  · refine (congrArg (sq.lift ≫ ·) (Prestack.evaluation_proj (Prestack.point k) y).symm).trans ?_
    refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ modProj _) sq.fac_right)).trans ?_
    exact (Category.assoc _ _ _).trans ((congrArg (τ ≫ ·) (fibre_ι_comp _ _)).trans
      (SSet.comp_const _ _))
  · rw [← cancel_mono (Prestack.QCoh (Prestack.point k)).ι, Category.assoc, Subcomplex.lift_ι,
      sq.fac_left]

/-- Over a field of characteristic zero there is a compactly corepresented functor. -/
theorem exists_isCompactlyCorepresented (k : Type u) [Field k] [CharZero k] :
    ∃ c : (halfTwisted (emptyLine k) : SSet.{u + 1}) ⟶ Prestack.QCoh (Prestack.point k),
      IsCompactlyCorepresented c :=
  ⟨_, isCompactlyCorepresented_const (isHomTerminal_zeroSheaf_point k)⟩

/-- For the trivial line on the final prestack the fibre at a point of the gerbe is linear over
complexes, and it is the ground ring for some half-twisted D-module. -/
theorem exists_isVectLinear (k : Type u) [Field k] [CharZero k] :
    ∃ (c : (halfTwisted (StackLine.trivial (ClassicalPrestack.base k)) : SSet.{u + 1}) ⟶
        Prestack.QCoh (Prestack.point k))
      (F : (halfTwisted (StackLine.trivial (ClassicalPrestack.base k)) : SSet.{u + 1}) _⦋0⦌),
      IsVectLinear c ∧ Nonempty (hoObj (c.app _ F) ≅
        hoObj (Prestack.structureSheaf (Prestack.point k))) := by
  obtain ⟨x, F, h⟩ := exists_point_halfTwisted_fibre_iso
    (StackLine.Iso.refl (StackLine.trivial (ClassicalPrestack.base k)))
  exact ⟨_, F, isVectLinear_fibre x, h⟩

/-- Where the fibre at a point of the gerbe is an equivalence, as for the trivial line on the final
prestack (`LanglandsTheory.isEquivalence_halfTwisted_sqrtSection`), it is corepresented by a compact
object that is not zero. -/
theorem exists_corepresenting [Nontrivial k] (p : Prestack.point k ⟶ gerbe L)
    (hp : InfinityCat.IsEquivalence ((halfTwisted L).ι ≫ Prestack.underlyingPullback p)) :
    IsCompactlyCorepresented ((halfTwisted L).ι ≫ Prestack.underlyingPullback p) ∧
      ∃ A : (halfTwisted L : SSet.{u + 1}) _⦋0⦌,
        (∀ B, Nonempty ((hoObj (Prestack.structureSheaf (Prestack.point k)) ⟶
          hoObj (((halfTwisted L).ι ≫ Prestack.underlyingPullback p).app _ B)) ≃
            (hoObj A ⟶ hoObj B))) ∧ ∃ B, ¬ Subsingleton (hoObj A ⟶ hoObj B) := by
  have h := isCompactlyCorepresented_fibre p hp
  obtain ⟨A, -, hA⟩ := h.exists_homEquiv
  obtain ⟨G, -, hG⟩ := hp.2.2
  let O := Prestack.structureSheaf (Prestack.point k)
  obtain ⟨o⟩ := nonempty_hoObj_iso_of_areNaturallyEquivalent hG O
  refine ⟨h, A, hA, G.app _ O, fun hs => not_subsingleton_end_structureSheaf (k := k) ?_⟩
  obtain ⟨a⟩ := hA (G.app _ O)
  exact (a.symm.trans ((Iso.refl _).homCongr o)).symm.subsingleton

/-- If `F` keeps compact objects and commutes with tensoring by complexes, its right adjoint
followed by a corepresented functor is corepresented. -/
theorem isCompactlyCorepresented_comp {L : StackLine X} {X' : ClassicalPrestack k}
    {L' : StackLine X'}
    {c : (halfTwisted L : SSet.{u + 1}) ⟶ Prestack.QCoh (Prestack.point k)}
    (hc : IsCompactlyCorepresented c) {F : (halfTwisted L : SSet.{u + 1}) ⟶ halfTwisted L'}
    {G : (halfTwisted L' : SSet.{u + 1}) ⟶ halfTwisted L} (hG : IsRightAdjointOn F (𝟙 _) G)
    (hF : ∀ (A : (halfTwisted L : SSet.{u + 1}) _⦋0⦌)
      (Ψ : (Prestack.QCoh (Prestack.point k) : SSet.{u + 1}) ⟶ halfTwisted L),
      IsTensorWith A.1 (Prestack.underlyingPullback (Prestack.toPoint (gerbe L)))
          (Ψ ≫ (halfTwisted L).ι) →
        IsTensorWith (F.app _ A).1 (Prestack.underlyingPullback (Prestack.toPoint (gerbe L')))
          ((Ψ ≫ F) ≫ (halfTwisted L').ι))
    (hF' : ∀ A : (halfTwisted L : SSet.{u + 1}) _⦋0⦌,
      SSet.IsCardinalCompact.{u} Cardinal.aleph0.{u} A →
        SSet.IsCardinalCompact.{u} Cardinal.aleph0.{u} (F.app _ A)) :
    IsCompactlyCorepresented (G ≫ c) :=
  hc.comp_rightAdjoint hG hF hF'

end LanglandsStatement.HalfTwistedModuleSanity

end
