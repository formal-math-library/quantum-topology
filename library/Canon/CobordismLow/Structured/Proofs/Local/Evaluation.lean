import Canon.Bridge.Proofs.HigherCat.HomotopyPullback
import Canon.CobordismLow.Structured.Proofs.Local.Faces
import Canon.Lemmas.HigherCat.SegalSpaceIso
import Canon.Other.Proofs.Lemmas.HigherCategory.Fibration.InjectiveReplacement
import Canon.Other.Proofs.Lemmas.HigherCategory.HomotopyPullback.FibreComparison
import Canon.Other.Proofs.Lemmas.HigherCategory.WeakEquivalence.Product

/-!
# The conditions on the targets as local maps

Coherent transformations out of a corepresentable diagram form a space weakly equivalent to the
level at its index, naturally.  Each condition on a target thus makes some maps local: the empty
diagram in `corep(⟨0⟩, k)`, the copies of `corep(⟨1⟩, k)` in `corep(⟨r⟩, k)`, and two intervals
with a common end in one direction.

## Main results

* `CobordismLow.Local.isLocal_empty_corep`, `isLocal_sigmaDesc_segal`: the symmetric monoidal
  condition.
* `CobordismLow.Local.isLocal_of_isHomotopyPullback`: locality of maps out of pushouts.
* `CobordismLow.Local.isHomotopyPullback_levels`: the Segal squares in each direction.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits HigherCat HomotopicalAlgebra
open SSet.modelCategoryQuillen

namespace CobordismLow.Local

variable {N : ℕ} {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} N} {d d' : Index N} {r : ℕ}
  {k k' k'' : Fin N → SimplexCategory}

/-- The maps out of a corepresentable diagram are the level of the replacement at its index. -/
noncomputable def evalModel (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} N) (d : (Index N)) :
    Canon.mapSpace (corep d) (model C) ≅ (model C).obj d :=
  Canon.mapSpace.evalCorep d (model C)

/-- Restriction along a map of corepresentable diagrams is the map of levels. -/
theorem precomp_evalModel (f : d ⟶ d') :
    Canon.mapSpace.precomp (corepMap f) (model C) ≫ (evalModel C d').hom =
      (evalModel C d).hom ≫ (model C).map f :=
  Canon.mapSpace.precomp_corepMap f (model C)

/-- The space at an index, in the maps out of the diagram it corepresents. -/
noncomputable def levelMap (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} N) (d : (Index N)) :
    (Functor.uncurry.obj C).obj d ⟶ Canon.mapSpace (corep d) (model C) :=
  (Canon.InjectiveReplacement.unit (Functor.uncurry.obj C)).app d ≫ (evalModel C d).inv

/-- The space at an index is weakly equivalent to the maps out of the diagram it corepresents. -/
theorem isWeakEquivalence_levelMap (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} N) (d : (Index N)) :
    Canon.IsWeakEquivalence (levelMap C d) :=
  (Canon.InjectiveReplacement.isLevelwiseWeakEquivalence_unit _ d).comp
    (Canon.IsWeakEquivalence.of_isIso _)

/-- The comparison is natural in the index. -/
theorem levelMap_naturality (f : d ⟶ d') :
    levelMap C d ≫ Canon.mapSpace.precomp (corepMap f) (model C) =
      (Functor.uncurry.obj C).map f ≫ levelMap C d' := by
  refine (cancel_mono (evalModel C d').hom).1 ?_
  simp only [levelMap, Category.assoc, precomp_evalModel, Iso.inv_hom_id_assoc, Iso.inv_hom_id,
    Category.comp_id, NatTrans.naturality]

/-! ### The symmetric monoidal condition -/

/-- The maps out of a diagram without simplices form the point. -/
theorem isIso_terminalFrom_mapSpace {X : (Diagram N)} (hX : ∀ d l, IsEmpty ((X.obj d).obj l))
    (Z : (Diagram N)) : IsIso (terminal.from (Canon.mapSpace X Z)) := by
  have hsub : ∀ l, Subsingleton ((Canon.mapSpace X Z).obj l) := fun l ↦
    ⟨fun φ ψ ↦ NatTrans.ext (funext fun d ↦ SSet.hom_ext fun n ↦ ConcreteCategory.hom_ext _ _
      fun x ↦ (hX d n).elim x.1)⟩
  let φ (l : SimplexCategoryᵒᵖ) : (Canon.mapSpace X Z).obj l :=
    { app := fun d ↦
        { app := fun n ↦ ↾fun x ↦ (hX d n).elim x.1
          naturality := fun n _ _ ↦ ConcreteCategory.hom_ext _ _ fun x ↦ (hX d n).elim x.1 }
      naturality := fun d _ _ ↦ SSet.hom_ext fun n ↦ ConcreteCategory.hom_ext _ _
        fun x ↦ (hX d n).elim x.1 }
  exact ⟨{ app := fun l ↦ ↾fun _ ↦ φ l
           naturality := fun _ _ _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦
             (hsub _).elim _ _ },
    SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ (hsub l).elim _ _,
    terminal.hom_ext _ _⟩

/-- The empty diagram is local in the diagram corepresented by `(⟨0⟩, [k])`. -/
theorem isLocal_empty_corep (k : Fin N → SimplexCategory) :
    IsLocal (Sub.empty (corep (Index.mk 0 k))).ι :=
  isLocal_iff.2 fun C hC ↦ by
    let d := Index.mk 0 k
    have := isIso_terminalFrom_mapSpace (X := (Sub.empty (corep d)).toDiagram)
      (fun _ _ ↦ ⟨fun x ↦ x.2⟩) (model C)
    refine (Canon.IsWeakEquivalence.comp_iff_left (Canon.IsWeakEquivalence.of_isIso
      (terminal.from (Canon.mapSpace (Sub.empty (corep d)).toDiagram (model C))))).1 ?_
    rw [terminal.comp_from]
    refine (Canon.IsWeakEquivalence.comp_iff_right (isWeakEquivalence_levelMap C d)).1 ?_
    rw [terminal.comp_from]
    let P := fun β : Fin 0 ↦ (C.obj (1 : ℕ)).obj d.2
    have : IsIso (terminal.from (∏ᶜ P)) :=
      ⟨Pi.lift fun β : Fin 0 ↦ β.elim0, Pi.hom_ext _ _ fun β ↦ β.elim0, terminal.hom_ext _ _⟩
    have e := (Bridge.isWeakEquivalence_iff _).2 (hC.special 0 d.2)
    have := e.comp (Canon.IsWeakEquivalence.of_isIso (terminal.from (∏ᶜ P)))
    rwa [terminal.comp_from] at this

/-- The index map of a Segal morphism. -/
def segalIndex (r : ℕ) (k : Fin N → SimplexCategory) (β : Fin r) : Index.mk r k ⟶ Index.mk 1 k :=
  (SegalGamma.segalMorphism r β, 𝟙 _)

/-- Maps out of a disjoint union form the product of the maps out of the summands. -/
theorem isIso_mapSpace_sigma {ι : Type} (X : ι → (Diagram N)) (Z : (Diagram N)) :
    IsIso (Pi.lift fun i ↦ Canon.mapSpace.precomp (sigmaι (X := X) i) Z) := by
  let P := fun i ↦ Canon.mapSpace (X i) Z
  let glue : sigmaDiagram X ⟶ Z ⋙ ihom (∏ᶜ P) :=
    sigmaDesc fun i ↦ Canon.mapSpace.cotensorEquiv (∏ᶜ P) (Pi.π P i)
  let glueMap := (Canon.mapSpace.cotensorEquiv (∏ᶜ P)).symm glue
  have hglue : ∀ i, glueMap ≫ Canon.mapSpace.precomp (sigmaι (X := X) i) Z = Pi.π P i :=
    fun i ↦ (Canon.mapSpace.cotensorEquiv (∏ᶜ P)).injective (by
      rw [Canon.mapSpace.cotensorEquiv_precomp, Equiv.apply_symm_apply]
      rfl)
  refine ⟨glueMap, ?_, Pi.hom_ext _ _ fun i ↦ by
    rw [Category.assoc, Pi.lift_π, Category.id_comp, hglue]⟩
  refine (Canon.mapSpace.cotensorEquiv _).injective (sigma_hom_ext fun i ↦ ?_)
  rw [← Canon.mapSpace.cotensorEquiv_precomp, ← Canon.mapSpace.cotensorEquiv_precomp,
    Category.assoc, hglue, Pi.lift_π, Category.id_comp]

/-- The labels are local: the copies of `corep(⟨1⟩, [k])` map to `corep(⟨r⟩, [k])` by a local
map. -/
theorem isLocal_sigmaDesc_segal (r : ℕ) (k : Fin N → SimplexCategory) :
    IsLocal (sigmaDesc fun β : Fin r ↦ corepMap (segalIndex r k β)) :=
  isLocal_iff.2 fun C hC ↦ by
    let Z := model C
    let F := sigmaDesc fun β : Fin r ↦ corepMap (segalIndex r k β)
    let κ := Pi.lift fun β : Fin r ↦
      Canon.mapSpace.precomp (sigmaι (X := fun _ : Fin r ↦ corep (Index.mk 1 k)) β) Z
    have : IsIso κ := isIso_mapSpace_sigma _ Z
    refine (Canon.IsWeakEquivalence.comp_iff_left (Canon.IsWeakEquivalence.of_isIso κ)).1 ?_
    refine (Canon.IsWeakEquivalence.comp_iff_right
      (isWeakEquivalence_levelMap C (Index.mk r k))).1 ?_
    have e : levelMap C (Index.mk r k) ≫ Canon.mapSpace.precomp F Z ≫ κ =
        (Pi.lift fun β : Fin r ↦ (C.map (SegalGamma.segalMorphism r β)).app (Index.mk r k).2) ≫
          Limits.Pi.map fun _ ↦ levelMap C (Index.mk 1 k) := by
      refine Pi.hom_ext _ _ fun β ↦ ?_
      simp only [κ, Category.assoc, Pi.lift_π, ← Canon.mapSpace.precomp_comp]
      have e₁ : (Functor.uncurry.obj C).map (segalIndex r k β) =
          (C.map (SegalGamma.segalMorphism r β)).app (Index.mk r k).2 := by
        change _ ≫ (C.obj (1 : ℕ)).map (𝟙 (Index.mk r k).2) = _
        rw [CategoryTheory.Functor.map_id]
        exact Category.comp_id _
      refine ((levelMap_naturality (segalIndex r k β)).trans (congrArg (· ≫ _) e₁)).trans ?_
      refine Eq.trans ?_ (congrArg
        ((Pi.lift fun β : Fin r ↦ (C.map (SegalGamma.segalMorphism r β)).app _) ≫ ·)
        (Limits.Pi.map_π (fun _ ↦ levelMap C (Index.mk 1 k)) β)).symm
      exact (Pi.lift_π_assoc
        (fun β : Fin r ↦ (C.map (SegalGamma.segalMorphism r β)).app (Index.mk r k).2) β
        (levelMap C (Index.mk 1 k))).symm
    exact e ▸ ((Bridge.isWeakEquivalence_iff _).2 (hC.special r _)).comp
      (Canon.isWeakEquivalence_piMap _ fun _ ↦ isWeakEquivalence_levelMap C _)

/-! ### Pushouts and the Segal squares -/

/-- A map out of a pushout along a monomorphism is local when the mapping spaces of the four
corners form homotopy pullback squares. -/
theorem isLocal_of_isHomotopyPullback {P Q R S F : (Diagram N)} {a : P ⟶ Q} {b : P ⟶ R} {c : Q ⟶ S}
    {e' : R ⟶ S} (sq : IsPushout a b c e') [Mono b] (e : S ⟶ F)
    (h : ∀ C, IsTarget C →
      IsHomotopyPullback (Canon.mapSpace.precomp (e' ≫ e) (model C))
        (Canon.mapSpace.precomp (c ≫ e) (model C)) (Canon.mapSpace.precomp b (model C))
        (Canon.mapSpace.precomp a (model C))) : IsLocal e :=
  isLocal_iff.2 fun C hC ↦ by
    have := fibration_precomp_model b hC
    have := kanComplex_mapSpace_model hC P
    have := kanComplex_mapSpace_model hC Q
    have := kanComplex_mapSpace_model hC R
    have pb := (Canon.mapSpace.isPullback_precomp sq (model C)).flip
    have hl := Canon.isWeakEquivalence_pullback_lift _ _ pb
    have := Bridge.isIso_fibreProductComparison
      (Canon.mapSpace.precomp b (model C)) (Canon.mapSpace.precomp a (model C))
    have hl' : Canon.IsWeakEquivalence (hoPullback.lift pb.w) := by
      rw [← Bridge.lift_fibreProductComparison _ _ pb.w]
      exact hl.comp (Canon.IsWeakEquivalence.of_isIso _)
    refine (Canon.IsWeakEquivalence.comp_iff_left hl').1 ?_
    have he : hoPullback.lift (h C hC).w =
        Canon.mapSpace.precomp e (model C) ≫ hoPullback.lift pb.w := by
      apply hoPullback.hom_ext <;>
        simp only [Category.assoc, hoPullback.lift_fst, hoPullback.lift_snd, hoPullback.lift_path,
          Canon.mapSpace.precomp_comp]
    exact he ▸ (Bridge.isWeakEquivalence_iff _).2 (h C hC).isWeakEquivalence_lift

/-- The index map of a map of multi-indices. -/
def vertexIndex (r : ℕ) (g : k' ⟶ k) : Index.mk r k ⟶ Index.mk r k' :=
  (𝟙 (Index.mk r k).1, g.op)

/-- Index maps of maps of multi-indices compose. -/
theorem vertexIndex_comp (r : ℕ) (g : k' ⟶ k) (g' : k'' ⟶ k') :
    vertexIndex r g ≫ vertexIndex r g' = vertexIndex r (g' ≫ g) :=
  Prod.ext (Category.id_comp _) rfl

/-- The map of levels of an index map of a map of multi-indices. -/
theorem uncurry_map_vertexIndex (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} N) (r : ℕ)
    (g : k' ⟶ k) :
    (Functor.uncurry.obj C).map (vertexIndex r g) = (C.obj (r : ℕ)).map g.op := by
  change (C.map (𝟙 (Index.mk r k).1)).app _ ≫ _ = _
  rw [CategoryTheory.Functor.map_id]
  exact Category.id_comp _

/-- The map of multi-indices which acts in the direction `i` alone. -/
abbrev sliceMap (i : Fin N) (k : Fin N → SimplexCategory) {a b : SimplexCategory} (g : a ⟶ b) :
    (sliceFunctor i k).obj a ⟶ (sliceFunctor i k).obj b :=
  (sliceFunctor i k).map g

/-- The square of two intervals with a common end in one direction is a homotopy pullback square
of levels. -/
theorem isHomotopyPullback_levels (hC : IsTarget C) (r : ℕ) (i : Fin N)
    (k : Fin N → SimplexCategory) (m n : ℕ) :
    IsHomotopyPullback
      ((Functor.uncurry.obj C).map
        (vertexIndex r (sliceMap i k (SimplexCategory.subinterval (n := m + n) 0 m (by omega)))))
      ((Functor.uncurry.obj C).map
        (vertexIndex r (sliceMap i k (SimplexCategory.subinterval (n := m + n) m n le_rfl))))
      ((Functor.uncurry.obj C).map
        (vertexIndex r (sliceMap i k (SimplexCategory.const ⦋0⦌ ⦋m⦌ (Fin.last m)))))
      ((Functor.uncurry.obj C).map
        (vertexIndex r (sliceMap i k (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0)))) := by
  simp only [uncurry_map_vertexIndex]
  exact ((hC.segal r i k).2 m n)

/-! ### Maps of levels -/

end CobordismLow.Local
