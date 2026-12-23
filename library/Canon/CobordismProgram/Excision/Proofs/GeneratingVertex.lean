import Canon.CobordismProgram.Excision.Proofs.BasePoint
import Canon.CobordismProgram.Excision.Proofs.SpectrumSquares
import Canon.CobordismProgram.InvertibleTheories.Proofs.Spectra.Assembly.Equivalence
import Canon.CobordismProgram.InvertibleTheories.Proofs.Spectra.PicardOmega
import Canon.CobordismProgram.InvertibleTheories.Proofs.Spectra.SphereModel

/-!
# A point generating a spectrum generates its Γ-space

When the free spectrum on a point of the level zero of a spectrum without negative homotopy maps
to its singular complex by weak equivalences, the vertex of that point generates the Γ-space of
the infinite loop space up to group-local maps: into the spectrum of a grouplike target maps of
spectra are evaluated at the point by a weak equivalence, and along the comparisons of coherent
maps with maps of spectra this evaluation is the one at the vertex.

## Main definitions

* `CobordismProgram.evalVertexMap K x`: evaluation of maps of spectra at a vertex of the level `0`.
* `CobordismProgram.Excision.stageVertex c`: the vertex of a point of the level zero.

## Main results

* `CobordismProgram.evalVertexMap_eq_of_π₀_mk_eq`
* `CobordismProgram.Excision.isGroupLocal_elementMap_stageVertex`
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat

noncomputable section

namespace CobordismProgram

open CoherentSpectrumMap

/-! ### Evaluation of maps of spectra at a vertex -/

section Eval

variable {A B : SSet.Spectrum.{0}} (K : SSet.Spectrum.{0})

/-- The values of maps of spectra at the simplices of the level `0`. -/
def evalPairing : A.X 0 ⊗ coherentMapsSpace A K ⟶ K.X 0 where
  app k := ↾fun p : (A.X 0).obj k × CoherentSpectrumMap A K (SSet.stdSimplex.obj k.unop) =>
    (p.2.app 0).app k (p.1, genericSimplex k)
  naturality k l f := by
    refine ConcreteCategory.hom_ext _ _ fun p => ?_
    exact NatTrans.naturality_apply (CoherentSpectrumMap.app p.2 0) f
      ((p.1, genericSimplex k) : (A.X 0 ⊗ SSet.stdSimplex.obj k.unop : SSet.{0}).obj k)

/-- Evaluation of maps of spectra at a vertex of the level `0`. -/
def evalVertexMap (x : (A.X 0) _⦋0⦌) : coherentMapsSpace A K ⟶ K.X 0 :=
  lift (SSet.const x) (𝟙 _) ≫ evalPairing K

/-- Evaluation after restriction is evaluation at the image. -/
theorem restriction_evalVertexMap (g : A ⟶ B) (x : (A.X 0) _⦋0⦌) :
    coherentMapsSpace.restriction g K ≫ evalVertexMap K x =
      evalVertexMap K ((g.app 0).app (op ⦋0⦌) x) := by
  refine SSet.hom_ext fun k => ConcreteCategory.hom_ext _ _ fun c => ?_
  exact congrArg (fun y => (CoherentSpectrumMap.app
    (c : CoherentSpectrumMap B K (SSet.stdSimplex.obj k.unop)) 0).app k (y, genericSimplex k))
      (NatTrans.naturality_apply (g.app 0) (SimplexCategory.const k.unop ⦋0⦌ 0).op x)

/-- Evaluations at the ends of an edge are homotopic, by evaluation along it. -/
def evalVertexHomotopy (σ : (A.X 0) _⦋1⦌) :
    SSet.Homotopy (evalVertexMap K ((A.X 0).map (SimplexCategory.δ (1 : Fin 2)).op σ))
      (evalVertexMap K ((A.X 0).map (SimplexCategory.δ (0 : Fin 2)).op σ)) where
  h := lift (snd _ _ ≫ SSet.yonedaEquiv.symm σ) (fst _ _) ≫ evalPairing K
  h₀ := by
    rw [SimplexCategory.δ_one_eq_const]
    refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ evalPairing K) ?_)
    ext : 1 <;> simp [SSet.const_comp]
    rfl
  h₁ := by
    rw [SimplexCategory.δ_zero_eq_const]
    refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ evalPairing K) ?_)
    ext : 1 <;> simp [SSet.const_comp]
    rfl
  rel := by
    ext _ ⟨⟨_, hx⟩, _⟩
    simp at hx

/-- Vertices of one component evaluate homotopically. -/
theorem evalVertexMap_eq_of_π₀_mk_eq {x y : (A.X 0) _⦋0⦌}
    (h : SSet.π₀.mk x = SSet.π₀.mk y) :
    HomotopyClass.mk (evalVertexMap K x) = HomotopyClass.mk (evalVertexMap K y) := by
  refine congrArg (SSet.π₀.lift (fun z => HomotopyClass.mk (evalVertexMap K z)) fun a b e => ?_) h
  refine (congrArg (fun z => HomotopyClass.mk (evalVertexMap K z)) e.src_eq.symm).trans ?_
  refine Eq.trans ?_ (congrArg (fun z => HomotopyClass.mk (evalVertexMap K z)) e.tgt_eq)
  exact HomotopyClass.mk_eq_of_homotopy (evalVertexHomotopy K e.edge)

variable {K}

/-- Evaluation at a vertex freely generating a spectrum is a weak equivalence. -/
theorem isWeakEquivalence_evalVertexMap (hK : ∀ n, SSet.KanComplex (K.X n))
    {x : (A.X 0) _⦋0⦌} (hx : ∀ q, IsWeakEquivalence ((FreeSpectrum.vertexMap x).app q)) :
    IsWeakEquivalence (evalVertexMap K x) := by
  refine (congrArg IsWeakEquivalence ?_).mp
    ((coherentMapsSpace.isWeakEquivalence_restriction _ hx hK).comp
      (isWeakEquivalence_evalLevel hK 0))
  refine SSet.hom_ext fun k => ?_
  obtain ⟨k⟩ := k
  refine ConcreteCategory.hom_ext _ _ fun c => ?_
  refine congrArg (fun y => (CoherentSpectrumMap.app
    (c : CoherentSpectrumMap A K (SSet.stdSimplex.obj k)) 0).app (op k) (y, genericSimplex (op k)))
        ?_
  refine (FreeSpectrum.iterate_self A _ _ _).trans ?_
  have hx₀ : (SSet.yonedaEquiv.symm x : Δ[0] ⟶ A.X 0) = SSet.const x := by
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply]
    exact (congrArg (fun f => (A.X 0).map f x) (Subsingleton.elim _ (𝟙 (op ⦋0⦌)))).trans
      (Functor.map_id_apply _ _ _) |>.symm
  rw [hx₀]
  rfl

/-- Evaluation passes along a map whose restriction is a weak equivalence. -/
theorem isWeakEquivalence_evalVertexMap_iff {g : A ⟶ B}
    (hg : IsWeakEquivalence (coherentMapsSpace.restriction g K)) (x : (A.X 0) _⦋0⦌) :
    IsWeakEquivalence (evalVertexMap K ((g.app 0).app (op ⦋0⦌) x)) ↔
      IsWeakEquivalence (evalVertexMap K x) := by
  rw [← restriction_evalVertexMap]
  exact ⟨fun h => IsWeakEquivalence.of_comp_left hg h, fun h => hg.comp h⟩

/-- The value of a strictified family at the generator. -/
theorem evalLevel_strictify {X F : SSet.Spectrum.{0}}
    (f : CoherentSpectrumMap X F (SSet.stdSimplex.obj ⦋0⦌)) (n : ℕ) (x : (X.X n) _⦋0⦌) :
    (evalLevel F n).app (op ⦋0⦌) (((strictify f).app n).app (op ⦋0⦌) x) =
      (f.app n).app (op ⦋0⦌) (x, (SSet.stdSimplex.isTerminalObj₀.from
        (SSet.stdSimplex.obj ⦋0⦌)).app (op ⦋0⦌) (genericSimplex (op ⦋0⦌))) :=
  congrArg (fun g : CoherentSpectrumMap X F (SSet.stdSimplex.obj ⦋0⦌) =>
    (g.app n).app (op ⦋0⦌) (x, (SSet.stdSimplex.isTerminalObj₀.from
      (SSet.stdSimplex.obj ⦋0⦌)).app (op ⦋0⦌) (genericSimplex (op ⦋0⦌)))) (source_strictify f)

end Eval

/-- The map out of the pointed maps out of `⟨1⟩` of a vertex. -/
def representableVertex {G : SegalGamma ⥤ SSet.{0}} (x : (G.obj (1 : ℕ)) _⦋0⦌) :
    representableGamma (1 : ℕ) ⟶ G where
  app r :=
    { app := fun k => ↾fun f => (G.map f).app k
        ((G.obj (1 : ℕ)).map (SimplexCategory.const k.unop ⦋0⦌ 0).op x)
      naturality := fun k l θ => by
        ext f
        refine Eq.trans ?_ (NatTrans.naturality_apply (G.map f) θ _)
        exact congrArg ((G.map f).app l) (by
          rw [← Functor.map_comp_apply]
          rfl) }
  naturality r s g := by
    ext k f
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (G.map_comp f g) k) _

namespace Excision

open CobordismLow
open CobordismLow.Slices (elementMap)

variable {E : SequentialSpectrum.{0}} (c : E.space 0)

/-- The vertex of a point of the level zero, at the stage zero. -/
def stageVertex : ((gammaDiagram E).obj (objectIndex 0)) _⦋0⦌ :=
  (Limits.colimit.ι (loopSystem ((smashFiniteSet E).obj (1 : ℕ))) 0).app _
    (TopCat.toSSetObj₀Equiv.symm
      (⟨ContinuousMap.const _ (Quot.mk _ (c, (1 : Fin 2))), fun _ h => h.choose.elim0⟩ :
        GenLoop (Fin 0) (((smashFiniteSet E).obj (1 : ℕ)).space 0)
          (((smashFiniteSet E).obj (1 : ℕ)).base 0)))

/-- The point at which diagrams are evaluated, as the pointed maps out of `⟨1⟩`. -/
def pointRepresentable : Local.corep (objectIndex 0) ⟶
    CategoryTheory.Prod.fst SegalGamma (Fin 0 → SimplexCategory)ᵒᵖ ⋙
      representableGamma (1 : ℕ) :=
  elementMap (F := CategoryTheory.Prod.fst SegalGamma (Fin 0 → SimplexCategory)ᵒᵖ ⋙
    representableGamma (1 : ℕ)) (d := objectIndex 0) (CategoryStruct.id (obj := SegalGamma) (1 : ℕ))

/-- In dimension zero the point is the pointed maps out of `⟨1⟩`. -/
theorem isIso_pointRepresentable : IsIso pointRepresentable := by
  have : ∀ e, IsIso (pointRepresentable.app e) := fun e => by
    have : ∀ l, IsIso ((pointRepresentable.app e).app l) := fun l => by
      refine (isIso_iff_bijective _).2 ⟨fun f g h => Prod.ext ?_ ?_, fun p =>
        ⟨Prod.mkHom p (Quiver.Hom.op (fun i => i.elim0 : e.2.unop ⟶ zeroIndex 0)),
          Category.id_comp p⟩⟩
      · exact (Category.id_comp f.1).symm.trans (h.trans (Category.id_comp g.1))
      · exact Quiver.Hom.unop_inj (funext fun i => i.elim0)
    exact NatIso.isIso_of_isIso_app _
  exact NatIso.isIso_of_isIso_app _

/-- The assembly of the vertex is the interchange of the stabilised point. -/
theorem assembly_stageVertex :
    ((assembly E).app 0).app (op ⦋0⦌)
        (((deloopingSpectrumSSet.map (representableVertex
          (G := infiniteLoopGamma E) (stageVertex c))).app 0).app (op ⦋0⦌)
            (representableGeneric (op ⦋0⦌))) =
      (interchange.level E 0).app (op ⦋0⦌)
        (((stabilisationUnit.app E).app 0).app (op ⦋0⦌) (FreeSpectrum.pointVertex₀ c)) := by
  show assembly.levelFun E 0 (op ⦋0⦌)
    (((infiniteLoopGamma E).map (CategoryStruct.id (obj := SegalGamma) (1 : ℕ))).app _
      (((infiniteLoopGamma E).obj (1 : ℕ)).map
        (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op (stageVertex c))) = _
  rw [(infiniteLoopGamma E).map_id,
    show SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ from Subsingleton.elim _ _,
    op_id, Functor.map_id_apply]
  refine (assembly.levelFun_ι E 0 0 (op ⦋0⦌) _).trans (Eq.trans ?_
    (interchange.level_ι E 0 0 0 rfl _).symm)
  refine congrArg ((Limits.colimit.ι (loopSystem (sphereSmash E 0)) 0).app (op ⦋0⦌)) ?_
  apply (TopCat.toSSetObjEquiv _ (op ⦋0⦌)).injective
  ext z : 1
  exact GenLoop.ext _ _ fun v => congrArg (sphereMk E 0 0 c) (Subsingleton.elim _ _)

variable (hneg : ∀ k : ℤ, k < 0 → Subsingleton (E.homotopyGroup k))
  (hc : ∀ q, HigherCat.IsWeakEquivalence
    ((FreeSpectrum.vertexMap (FreeSpectrum.pointVertex₀ c)).app q))

include hneg hc in
/-- Restriction of maps into an Ω-spectrum with Kan levels along the map of spectra of the vertex
is a weak equivalence. -/
theorem isWeakEquivalence_restriction_stageVertex {K : SSet.Spectrum.{0}}
    (hK : ∀ n, SSet.KanComplex (K.X n))
    (hΩ : ∀ n, HigherCat.IsWeakEquivalence (K.adjointStructureMap n)) :
    HigherCat.IsWeakEquivalence (coherentMapsSpace.restriction (deloopingSpectrumSSet.map
      (representableVertex (G := infiniteLoopGamma E) (stageVertex c))) K) := by
  have hF : ∀ n, SSet.KanComplex ((sphereLevels.obj E).X n) :=
    fun _ => SphereGamma.kanComplex_infiniteLoop_obj _
  have h₁ := (isWeakEquivalence_evalVertexMap_iff
    (coherentMapsSpace.isWeakEquivalence_restriction_stabilisationUnit hK hΩ E)
      (FreeSpectrum.pointVertex₀ c)).2 (isWeakEquivalence_evalVertexMap hK hc)
  have h₂ := (isWeakEquivalence_evalVertexMap_iff
    (coherentMapsSpace.isWeakEquivalence_restriction (strictify (interchange E))
      (isWeakEquivalence_strictify_interchange E) hK) _).2 h₁
  set x := ((deloopingSpectrumSSet.map (representableVertex
    (G := infiniteLoopGamma E) (stageVertex c))).app 0).app (op ⦋0⦌)
      (representableGeneric (op ⦋0⦌)) with hx
  have hπ : SSet.π₀.mk (((strictify (interchange E)).app 0).app (op ⦋0⦌)
      (((stabilisationUnit.app E).app 0).app (op ⦋0⦌) (FreeSpectrum.pointVertex₀ c))) =
      SSet.π₀.mk (((strictUnit (sphereLevels.obj E)).app 0).app (op ⦋0⦌)
        (((assembly E).app 0).app (op ⦋0⦌) x)) := by
    refine (isWeakEquivalence_evalLevel hF 0).bijective_mapπ₀.1 (congrArg SSet.π₀.mk ?_)
    refine (evalLevel_strictify _ 0 _).trans (Eq.trans ?_ (ConcreteCategory.congr_hom
      (NatTrans.congr_app (strictUnit_evalLevel (sphereLevels.obj E) 0) (op ⦋0⦌)) _).symm)
    exact (assembly_stageVertex c).symm
  have h₃ := (isWeakEquivalence_evalVertexMap_iff
    (coherentMapsSpace.isWeakEquivalence_restriction (strictUnit (sphereLevels.obj E))
      (fun n => isWeakEquivalence_strictUnit hF n) hK) _).1
    (h₂.of_homotopyClass_eq (evalVertexMap_eq_of_π₀_mk_eq K hπ))
  have h₄ := (isWeakEquivalence_evalVertexMap_iff
    (coherentMapsSpace.isWeakEquivalence_restriction (assembly E)
      (isWeakEquivalence_assembly E hneg) hK) x).1 h₃
  have hgen : evalGeneric K = evalVertexMap K (representableGeneric (op ⦋0⦌)) :=
    SSet.hom_ext fun k => ConcreteCategory.hom_ext _ _ fun _ => rfl
  rw [hx, ← restriction_evalVertexMap, ← hgen] at h₄
  exact IsWeakEquivalence.of_comp_right (isWeakEquivalence_evalGeneric hK) h₄

include hneg hc in
/-- **A point generating a spectrum generates its Γ-space** up to group-local maps. -/
theorem isGroupLocal_elementMap_stageVertex :
    IsGroupLocal (elementMap (F := gammaDiagram E) (stageVertex c)) := by
  let γ := representableVertex (G := infiniteLoopGamma E) (stageVertex c)
  let Ψ := CategoryTheory.Prod.fst SegalGamma (Fin 0 → SimplexCategory)ᵒᵖ
  have e : elementMap (F := gammaDiagram E) (stageVertex c) =
      pointRepresentable ≫ Functor.whiskerLeft Ψ γ := by
    refine ((CobordismGeneral.Slices.elementMap_comp (F := Ψ ⋙ representableGamma (1 : ℕ))
      (G := gammaDiagram E) (d := objectIndex 0) _ (Functor.whiskerLeft Ψ γ)).trans
        (congrArg elementMap ?_)).symm
    show ((infiniteLoopGamma E).map (CategoryStruct.id (obj := SegalGamma) (1 : ℕ))).app _
      (((infiniteLoopGamma E).obj (1 : ℕ)).map
        (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op (stageVertex c)) = stageVertex c
    rw [(infiniteLoopGamma E).map_id,
      show SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ from Subsingleton.elim _ _,
      op_id, Functor.map_id_apply]
    rfl
  rw [e]
  have := isIso_pointRepresentable
  refine (isGroupLocal_of_isLocal (Local.isLocal_of_isIso pointRepresentable)).comp ?_
  intro C hC
  let P := targetGamma C
  let K := targetSpectrum P
  have hP := isGrouplikeSpecial_targetGamma hC
  have hkan : ∀ m, SSet.KanComplex (P.obj m) :=
    fun m => hC.target.kan (m, op (zeroIndex 0))
  have hKan : ∀ n, SSet.KanComplex (K.X n) := fun n => kanComplex_singularSpectrum _ n
  have hM : ∀ m, SSet.KanComplex ((mappingGamma.obj K).obj m) := fun _ =>
    coherentMapsSpace.kanComplex hKan _
  -- coherent maps into the maps into the spectrum
  have h₁ : HigherCat.IsWeakEquivalence (coherentNat.precomp γ (mappingGamma.obj K)) := by
    refine IsWeakEquivalence.of_comp_left
      (isWeakEquivalence_coherentComparison (infiniteLoopGamma E) hKan) ?_
    refine (congrArg HigherCat.IsWeakEquivalence
      (NatTrans.congr_app (coherentComparison_natural γ) K)).mp ?_
    exact (isWeakEquivalence_restriction_stageVertex c hneg hc hKan
      (isWeakEquivalence_adjointStructureMap_realised hP)).comp
        (isWeakEquivalence_coherentComparison _ hKan)
  have hu := isWeakEquivalence_mappingUnit P hP.segal
    (isWeakEquivalence_segal_mappingGamma_realised hP)
  have h₂ : HigherCat.IsWeakEquivalence (coherentNat.precomp γ P) := by
    refine IsWeakEquivalence.of_comp_right
      (HigherCat.Bridge.isWeakEquivalence_postcomp (representableGamma (1 : ℕ)) hu hkan hM) ?_
    rw [← coherentNat.precomp_postcomp]
    exact (HigherCat.Bridge.isWeakEquivalence_postcomp _ hu hkan hM).comp h₁
  -- the indices of dimension zero
  have := isEquivalence_fst
  have h₃ : HigherCat.IsWeakEquivalence
      (coherentNat.precomp (Functor.whiskerLeft Ψ γ) (Ψ ⋙ P)) := by
    refine IsWeakEquivalence.of_comp_left
      (isWeakEquivalence_restrictIndex Ψ (infiniteLoopGamma E) hkan) ?_
    rw [← precomp_restrictIndex]
    exact h₂.comp (isWeakEquivalence_restrictIndex Ψ _ hkan)
  have := Powers.isIso_coherentNat_postcomp (gammaDiagram E) (targetGammaIso C)
  have := Powers.isIso_coherentNat_postcomp (Ψ ⋙ representableGamma (1 : ℕ)) (targetGammaIso C)
  refine IsWeakEquivalence.of_comp_left
    (isWeakEquivalence_of_isIso (coherentNat.postcomp (gammaDiagram E) (targetGammaIso C).hom)) ?_
  rw [coherentNat.precomp_postcomp]
  exact h₃.comp (isWeakEquivalence_of_isIso _)

end Excision

end CobordismProgram
