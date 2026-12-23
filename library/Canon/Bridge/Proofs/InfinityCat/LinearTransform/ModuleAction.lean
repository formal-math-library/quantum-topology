import Canon.Bridge.Proofs.InfinityCat.ExteriorProduct.BarComponents
import Canon.Bridge.Proofs.InfinityCat.ExteriorProduct.Ends
import Canon.Bridge.Proofs.InfinityCat.ExteriorProduct.FibreTransformations
import Canon.Bridge.Proofs.InfinityCat.LinearTransform.LeftTensored
import Canon.Lemmas.InfinityCat.ForgetConservative
import Canon.Lemmas.InfinityCat.LinearTransform.ModuleFibration
import Canon.Lemmas.InfinityCat.Operators.Evaluation
import Canon.Lemmas.InfinityCat.Operators.MonoidalModuleAction

/-!
# The action on the modules of a monoidal functor in homotopy categories

Let `g : A ⟶ D` be a monoidal functor into a symmetric monoidal infinity-category and let `y` be
an object over `[1]` of `D`, as tensored over `A`, with coCartesian edges to `v₀` and `v₁` over
the two faces.  Then in the homotopy category of `D` the marked object of the face that keeps
both entries is the tensor product of the image of the entry and the marked object of the other
face, naturally in `y`.

See more: Lurie, *Higher algebra*, Example 4.2.2.4.

## Main definitions and results

* `InfinityCat.leftModuleOfFunctor.actionIso`, `InfinityCat.leftModuleOfFunctor.actionIso_natural`:
  left modules, `a ⊗ m`.
* `InfinityCat.rightModuleOfFunctor.actionIso`,
  `InfinityCat.rightModuleOfFunctor.actionIso_natural`: right modules, `m ⊗ a`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory Opposite Limits
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

namespace InfinityCat

open Operators SymmetricMonoidalInfinityCategory

/-- Adding a last vertex to an edge of a map of `Δ`. -/
theorem NDelta.addMarked_app_edgeOf {a b : SimplexCategory} (φ : a ⟶ b) :
    NDelta.addMarked.{u}.app _ (NDelta.edgeOf φ).edge =
      (NDelta.edgeOf (SimplexCategory.addTop.map φ)).edge :=
  nerveMap_app_mk₁ _ _

/-- Adding a first vertex to an edge of a map of `Δ`. -/
theorem NDelta.addMarkedFirst_app_edgeOf {a b : SimplexCategory} (φ : a ⟶ b) :
    NDelta.addMarkedFirst.{u}.app _ (NDelta.edgeOf φ).edge =
      (NDelta.edgeOf (SimplexCategory.addBottom.map φ)).edge :=
  nerveMap_app_mk₁ _ _

variable {D : SymmetricMonoidalInfinityCategory.{u}} {A : SSet.{u}} {p : A ⟶ NDelta.{u} 1}
  {g : A ⟶ associativeMonoidalTotal D.proj}

/-- The image of an object of `A` over `[1]`, as an object over `{*, 1}` of `D`. -/
noncomputable def entryColours (hg : g ≫ associativeMonoidal D.proj = p) :
    ((truncation 2).obj (deltaUnderlying 1 p : SSet.{u})).HomotopyCategory ⥤
      Colours (isOperatorCategory_homotopyIndex D) :=
  mapHomotopyCategory ((truncation 2).map (fibreMap g hg (NDelta.corolla 1))) ⋙ assocColours D

section Functoriality

variable {C : SymmetricMonoidalInfinityCategory.{u}} {f : C.total ⟶ D.total}
  {h : associativeMonoidalTotal C.proj ⟶ associativeMonoidalTotal D.proj}

/-- A symmetric monoidal functor and the monoidal functor that it gives agree on the objects over
`{*, 1}`. -/
theorem assocColours_comp_colourFunctor (hf : IsSymmetricMonoidalFunctor C D f)
    (hh : h ≫ associativeMonoidal D.proj = associativeMonoidal C.proj)
    (hhf : h ≫ pullback.fst D.proj (NDelta.cut 1) = pullback.fst C.proj (NDelta.cut 1) ≫ f) :
    assocColours C ⋙ colourFunctor (isOperatorCategory_homotopyIndex C)
        (isOperatorCategory_homotopyIndex D) (ofSymMon hf) =
      mapHomotopyCategory ((truncation 2).map (fibreMap h hh (NDelta.corolla 1))) ⋙
        assocColours D := by
  refine HomotopyCategory.functor_ext
    (fun x => Subtype.ext (congrArg (fun φ : associativeMonoidalTotal C.proj ⟶ D.total =>
      HomotopyCategory.mk (V := (truncation 2).obj D.total) (φ.app _ x.1)) hhf).symm)
    fun x y e => ?_
  let e' : Edge (X := (deltaUnderlying 1 (associativeMonoidal C.proj) : SSet.{u})) x y :=
    Edge.ofTruncated e
  refine Subtype.ext (Eq.trans ?_ (transport_colour_val D _ _ _).symm)
  exact (TwoCells.eqToHom_homMk_eqToHom (E := D.total)
    (((e'.map (fibreMap h hh (NDelta.corolla 1))).map
      (associativeUnderlying D.proj)).map (underlying D.proj).ι).toTruncated
    (((e'.map (associativeUnderlying C.proj)).map (underlying C.proj).ι).map f).toTruncated
    (congrArg (fun φ : associativeMonoidalTotal C.proj ⟶ D.total =>
      φ.app _ e'.edge.1) hhf) _ _).symm

/-- The entries of a composite functor are the images of the entries. -/
theorem entryColours_comp_colourFunctor {g' : A ⟶ associativeMonoidalTotal C.proj}
    (hf : IsSymmetricMonoidalFunctor C D f)
    (hh : h ≫ associativeMonoidal D.proj = associativeMonoidal C.proj)
    (hhf : h ≫ pullback.fst D.proj (NDelta.cut 1) = pullback.fst C.proj (NDelta.cut 1) ≫ f)
    (hg' : g' ≫ associativeMonoidal C.proj = p) (hg : g ≫ associativeMonoidal D.proj = p)
    (hcomp : g' ≫ h = g) :
    entryColours hg' ⋙ colourFunctor (isOperatorCategory_homotopyIndex C)
        (isOperatorCategory_homotopyIndex D) (ofSymMon hf) =
      entryColours hg := by
  subst hcomp
  have e := congrArg (mapHomotopyCategory ((truncation 2).map
    (fibreMap g' hg' (NDelta.corolla 1))) ⋙ ·) (assocColours_comp_colourFunctor hf hh hhf)
  refine (CategoryTheory.Functor.assoc _ _ _).trans (e.trans
    ((CategoryTheory.Functor.assoc _ _ _).symm.trans (congrArg (· ⋙ assocColours D) ?_)))
  exact HomotopyCategory.functor_ext (fun _ => rfl)
    fun _ _ _ => ((Category.id_comp _).trans (Category.comp_id _)).symm

end Functoriality

namespace leftModuleOfFunctor

variable (hg : IsMonoidalFunctor p (associativeMonoidal D.proj) g)

/-- The marked objects of `D`, as left tensored over `A`, as objects over `{*, 1}`. -/
noncomputable def markedColours (hg : g ≫ associativeMonoidal D.proj = p) :
    ((truncation 2).obj (tensoredUnderlying p
        (toAlgebra (associativeMonoidal D.proj) g) : SSet.{u})).HomotopyCategory ⥤
      Colours (isOperatorCategory_homotopyIndex D) :=
  mapHomotopyCategory ((truncation 2).map (fibreSource hg 0)) ⋙ assocColours D

/-- The entry of an object over `[1]`. -/
noncomputable abbrev entry :
    (fibre (toAlgebra (associativeMonoidal D.proj) g ≫ p) (NDelta.pt fun _ => ⦋1⦌) : SSet.{u}) ⟶
      (deltaUnderlying 1 p : SSet.{u}) :=
  fibreMap (toAlgebra (associativeMonoidal D.proj) g) rfl (NDelta.corolla 1)

variable {y : (fibre (toAlgebra (associativeMonoidal D.proj) g ≫ p)
    (NDelta.pt fun _ => ⦋1⦌) : SSet.{u}) _⦋0⦌}
  {v₀ v₁ : (tensoredUnderlying p (toAlgebra (associativeMonoidal D.proj) g) : SSet.{u}) _⦋0⦌}

/-- The edge of an object over `[1]` to the image of its entry. -/
noncomputable def entryEdge (y : (fibre (toAlgebra (associativeMonoidal D.proj) g ≫ p)
      (NDelta.pt fun _ => ⦋1⦌) : SSet.{u}) _⦋0⦌) :
    Edge ((source (associativeMonoidal D.proj) g).app _ y.1)
      (g.app _ ((toAlgebra (associativeMonoidal D.proj) g).app _ y.1)) :=
  let e := arrowOf ((arrow (associativeMonoidal D.proj) g).app _ y.1)
  Edge.mk e.edge e.src_eq (e.tgt_eq.trans (congrArg (fun φ : leftModuleOfFunctor _ g ⟶
    associativeMonoidalTotal D.proj => φ.app _ y.1) pullback.condition).symm)

include hg in
/-- A face pair gives a tensor triple of the entry and the two marked objects. -/
theorem isTensorTriple (hp : IsCoCartesianFibration p)
    (E : FacePair (toAlgebra (associativeMonoidal D.proj) g ≫ p) y v₀ v₁) :
    D.IsTensorTriple
      (a := ((associativeUnderlying D.proj).app _
        ((fibreMap g hg.1 (NDelta.corolla 1)).app _ (entry.app _ y))).1)
      (b := ((associativeUnderlying D.proj).app _ ((fibreSource hg.1 0).app _ v₀)).1)
      (w := ((associativeUnderlying D.proj).app _ ((fibreSource hg.1 0).app _ v₁)).1)
      ((entryEdge y).map (pullback.fst D.proj (NDelta.cut 1)))
      ((E.face₀.map (source (associativeMonoidal D.proj) g)).map
        (pullback.fst D.proj (NDelta.cut 1)))
      ((E.face₁.map (source (associativeMonoidal D.proj) g)).map
        (pullback.fst D.proj (NDelta.cut 1))) := by
  have hq := isDeltaMonoidal_associativeMonoidal (hq := D.isSymmetricMonoidal) D.proj
  have hc := hq.isCoCartesianFibration
  have hs : ∀ e, (associativeMonoidal D.proj).app (op ⦋1⦌)
      ((source (associativeMonoidal D.proj) g).app _ e) = NDelta.addMarked.app _
        ((toAlgebra (associativeMonoidal D.proj) g ≫ p).app _ e) := fun e =>
    congrArg (fun φ : leftModuleOfFunctor _ g ⟶ NDelta.{u} 1 => φ.app _ e) (source_comp hg.1)
  have hy : (selfTensored.toBase (associativeMonoidal D.proj)).app _
      ((pullback.snd g _ : leftModuleOfFunctor (associativeMonoidal D.proj) g ⟶ _).app _ y.1) =
        NDelta.pt fun _ => ⦋1⦌ :=
    (congrArg (fun φ : leftModuleOfFunctor _ g ⟶ NDelta.{u} 1 => φ.app _ y.1)
      (snd_toBase hg.1)).trans ((vertex_mem_fibre_iff _ _ _).1 y.2)
  refine isTensorTriple_associativeMonoidal (l := entryEdge y)
    (a := (fibreMap g hg.1 (NDelta.corolla 1)).app _ (entry.app _ y))
    (b := (fibreSource hg.1 0).app _ v₀) (c := (fibreSource hg.1 0).app _ v₁)
    (r := E.face₀.map (source _ g)) (m := E.face₁.map (source _ g)) ?_ ?_ ?_ ?_
    ((hg.isCoCartesianEdge_module_iff hp hc _).1 E.isCoCartesian_face₀).2
    ((hg.isCoCartesianEdge_module_iff hp hc _).1 E.isCoCartesian_face₁).2
  · change (associativeMonoidal D.proj).app _ (arrowOf _).edge = _
    rw [arrowOf_edge, ← ihomEdge_ihomMap]
    refine (congrArg ihomEdge ((congrArg (fun φ : (selfTensored (associativeMonoidal D.proj) :
      SSet.{u}) ⟶ _ => φ.app _ _) (selfTensored.ι_map
        (p := associativeMonoidal D.proj))).trans ?_)).trans (NDelta.ihomEdge_markedArrow 1)
    exact congrArg (NDelta.markedArrow.app _) hy
  · refine (hs _).trans ((congrArg _ E.app_face₀).trans ((NDelta.addMarked_app_edgeOf _).trans
      (congrArg (fun φ : ⦋1⦌ ⟶ ⦋2⦌ => (NDelta.edgeOf φ).edge) ?_)))
    exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => by fin_cases i <;> rfl))
  · refine (hs _).trans ((congrArg _ E.app_face₁).trans ((NDelta.addMarked_app_edgeOf _).trans
      (congrArg (fun φ : ⦋1⦌ ⟶ ⦋2⦌ => (NDelta.edgeOf φ).edge) ?_)))
    exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => by fin_cases i <;> rfl))
  · refine (arrowOf_edge _).symm ▸ ?_
    exact selfTensored.isCoCartesianEdge_vertex _

/-- The action: the marked object of the face `v₁` is the image of the entry tensored with that
of `v₀`. -/
noncomputable def actionIso (hp : IsCoCartesianFibration p)
    (E : FacePair (toAlgebra (associativeMonoidal D.proj) g ≫ p) y v₀ v₁) :
    (markedColours hg.1).obj (HomotopyCategory.mk v₁) ≅
      (entryColours hg.1).obj (HomotopyCategory.mk (entry.app _ y)) ⊗
        (markedColours hg.1).obj (HomotopyCategory.mk v₀) :=
  tripleIso (a := (associativeUnderlying D.proj).app _
      ((fibreMap g hg.1 (NDelta.corolla 1)).app _ (entry.app _ y)))
    (b := (associativeUnderlying D.proj).app _ ((fibreSource hg.1 0).app _ v₀))
    (w := (associativeUnderlying D.proj).app _ ((fibreSource hg.1 0).app _ v₁))
    (isTensorTriple hg hp E)

/-- The action is natural in the object over `[1]`. -/
theorem actionIso_natural (hp : IsCoCartesianFibration p)
    {z : (fibre (toAlgebra (associativeMonoidal D.proj) g ≫ p)
      (NDelta.pt fun _ => ⦋1⦌) : SSet.{u}) _⦋0⦌}
    {w₀ w₁ : (tensoredUnderlying p (toAlgebra (associativeMonoidal D.proj) g) : SSet.{u}) _⦋0⦌}
    (E : FacePair (toAlgebra (associativeMonoidal D.proj) g ≫ p) y v₀ v₁)
    (E' : FacePair (toAlgebra (associativeMonoidal D.proj) g ≫ p) z w₀ w₁)
    (u : Edge y z) (u₀ : Edge v₀ w₀) (u₁ : Edge v₁ w₁)
    (h₀ : HomotopyCategory.homMk E.face₀.toTruncated ≫
        HomotopyCategory.homMk (u₀.map (fibre _ _).ι).toTruncated =
      HomotopyCategory.homMk (u.map (fibre _ _).ι).toTruncated ≫
        HomotopyCategory.homMk E'.face₀.toTruncated)
    (h₁ : HomotopyCategory.homMk E.face₁.toTruncated ≫
        HomotopyCategory.homMk (u₁.map (fibre _ _).ι).toTruncated =
      HomotopyCategory.homMk (u.map (fibre _ _).ι).toTruncated ≫
        HomotopyCategory.homMk E'.face₁.toTruncated) :
    (markedColours hg.1).map (HomotopyCategory.homMk u₁.toTruncated) ≫
        (actionIso hg hp E').hom =
      (actionIso hg hp E).hom ≫
        ((entryColours hg.1).map (HomotopyCategory.homMk (u.map entry).toTruncated) ⊗ₘ
          (markedColours hg.1).map (HomotopyCategory.homMk u₀.toTruncated)) := by
  let F := mapHomotopyCategory ((truncation 2).map
    (source (associativeMonoidal D.proj) g ≫ pullback.fst D.proj (NDelta.cut 1)))
  refine tripleIso_natural (isTensorTriple hg hp E) (isTensorTriple hg hp E')
    (F.map (HomotopyCategory.homMk (u.map (fibre _ _).ι).toTruncated)) ?_ ?_ ?_
  · exact ((HoCat.square_congr (homMk_arrowOf_square (((u.map (fibre _ _).ι).map
      (arrow (associativeMonoidal D.proj) g)).map ((ihom (Δ[1] : SSet.{u})).map
        (pullback.fst D.proj (NDelta.cut 1)))))
      (by rw [arrowOf_edge, ihomEdge_ihomMap]; exact congrArg _ (arrowOf_edge _).symm)
      (by
        refine (congrArg (fun φ : (ihom (Δ[1] : SSet.{u})).obj _ ⟶ _ => φ.app _ _)
          (map_arrowEnd (pullback.fst D.proj (NDelta.cut 1)) 1)).trans ?_
        exact congrArg ((pullback.fst D.proj (NDelta.cut 1)).app _)
          (congrArg (fun φ : leftModuleOfFunctor _ g ⟶ associativeMonoidalTotal D.proj =>
            φ.app _ u.edge.1) pullback.condition).symm)
      (congrArg (fun φ : (ihom (Δ[1] : SSet.{u})).obj _ ⟶ _ => φ.app _ _)
          (map_arrowEnd (pullback.fst D.proj (NDelta.cut 1)) 0))
      (by rw [arrowOf_edge, ihomEdge_ihomMap]; exact congrArg _ (arrowOf_edge _).symm))).symm
  · exact ((F.map_comp _ _).symm.trans
      ((congrArg F.map h₀).symm.trans (F.map_comp _ _)))
  · exact ((F.map_comp _ _).symm.trans
      ((congrArg F.map h₁).symm.trans (F.map_comp _ _)))

end leftModuleOfFunctor

namespace rightModuleOfFunctor

/-- The map to the self-tensored infinity-category lies over the base. -/
theorem snd_toBase {B : SSet.{u}} {q : B ⟶ NDelta.{u} 1} {f : A ⟶ B} (hf : f ≫ q = p) :
    (pullback.snd _ _ : rightModuleOfFunctor q f ⟶ _) ≫ rightSelfTensored.toBase q =
      toAlgebra q f ≫ p := by
  rw [rightSelfTensored.toBase, ← Category.assoc, ← pullback.condition, Category.assoc, hf]
  rfl

/-- The marked source on the fibre over `[0]`. -/
noncomputable abbrev markedSource {B : SSet.{u}} {q : B ⟶ NDelta.{u} 1} {f : A ⟶ B}
    (hf : f ≫ q = p) :
    (tensoredUnderlying p (toAlgebra q f) : SSet.{u}) ⟶ fibre q (NDelta.corolla 1) :=
  fibreMapTo (source q f) (source_comp hf) (NDelta.addMarkedFirst_pt 0)

variable (hg : IsMonoidalFunctor p (associativeMonoidal D.proj) g)

/-- The marked objects of `D`, as right tensored over `A`, as objects over `{*, 1}`. -/
noncomputable def markedColours (hg : g ≫ associativeMonoidal D.proj = p) :
    ((truncation 2).obj (tensoredUnderlying p
        (toAlgebra (associativeMonoidal D.proj) g) : SSet.{u})).HomotopyCategory ⥤
      Colours (isOperatorCategory_homotopyIndex D) :=
  mapHomotopyCategory ((truncation 2).map (markedSource hg)) ⋙ assocColours D

/-- The entry of an object over `[1]`. -/
noncomputable abbrev entry :
    (fibre (toAlgebra (associativeMonoidal D.proj) g ≫ p) (NDelta.pt fun _ => ⦋1⦌) : SSet.{u}) ⟶
      (deltaUnderlying 1 p : SSet.{u}) :=
  fibreMap (toAlgebra (associativeMonoidal D.proj) g) rfl (NDelta.corolla 1)

variable {y : (fibre (toAlgebra (associativeMonoidal D.proj) g ≫ p)
    (NDelta.pt fun _ => ⦋1⦌) : SSet.{u}) _⦋0⦌}
  {v₀ v₁ : (tensoredUnderlying p (toAlgebra (associativeMonoidal D.proj) g) : SSet.{u}) _⦋0⦌}

/-- The edge of an object over `[1]` to the image of its entry. -/
noncomputable def entryEdge (y : (fibre (toAlgebra (associativeMonoidal D.proj) g ≫ p)
      (NDelta.pt fun _ => ⦋1⦌) : SSet.{u}) _⦋0⦌) :
    Edge ((source (associativeMonoidal D.proj) g).app _ y.1)
      (g.app _ ((toAlgebra (associativeMonoidal D.proj) g).app _ y.1)) :=
  let e := arrowOf ((arrow (associativeMonoidal D.proj) g).app _ y.1)
  Edge.mk e.edge e.src_eq (e.tgt_eq.trans (congrArg (fun φ : rightModuleOfFunctor _ g ⟶
    associativeMonoidalTotal D.proj => φ.app _ y.1) pullback.condition).symm)

include hg in
/-- A face pair gives a tensor triple of the entry and the two marked objects. -/
theorem isTensorTriple (hp : IsCoCartesianFibration p)
    (E : FacePair (toAlgebra (associativeMonoidal D.proj) g ≫ p) y v₀ v₁) :
    D.IsTensorTriple
      (a := ((associativeUnderlying D.proj).app _ ((markedSource hg.1).app _ v₁)).1)
      (b := ((associativeUnderlying D.proj).app _
        ((fibreMap g hg.1 (NDelta.corolla 1)).app _ (entry.app _ y))).1)
      (w := ((associativeUnderlying D.proj).app _ ((markedSource hg.1).app _ v₀)).1)
      ((E.face₁.map (source (associativeMonoidal D.proj) g)).map
        (pullback.fst D.proj (NDelta.cut 1)))
      ((entryEdge y).map (pullback.fst D.proj (NDelta.cut 1)))
      ((E.face₀.map (source (associativeMonoidal D.proj) g)).map
        (pullback.fst D.proj (NDelta.cut 1))) := by
  have hq := isDeltaMonoidal_associativeMonoidal (hq := D.isSymmetricMonoidal) D.proj
  have hc := hq.isCoCartesianFibration
  have hs : ∀ e, (associativeMonoidal D.proj).app (op ⦋1⦌)
      ((source (associativeMonoidal D.proj) g).app _ e) = NDelta.addMarkedFirst.app _
        ((toAlgebra (associativeMonoidal D.proj) g ≫ p).app _ e) := fun e =>
    congrArg (fun φ : rightModuleOfFunctor _ g ⟶ NDelta.{u} 1 => φ.app _ e) (source_comp hg.1)
  have hy : (rightSelfTensored.toBase (associativeMonoidal D.proj)).app _
      ((pullback.snd g _ : rightModuleOfFunctor (associativeMonoidal D.proj) g ⟶ _).app _ y.1) =
        NDelta.pt fun _ => ⦋1⦌ :=
    (congrArg (fun φ : rightModuleOfFunctor _ g ⟶ NDelta.{u} 1 => φ.app _ y.1)
      (snd_toBase hg.1)).trans ((vertex_mem_fibre_iff _ _ _).1 y.2)
  refine isTensorTriple_associativeMonoidal (r := entryEdge y)
    (b := (fibreMap g hg.1 (NDelta.corolla 1)).app _ (entry.app _ y))
    (a := (markedSource hg.1).app _ v₁) (c := (markedSource hg.1).app _ v₀)
    (l := E.face₁.map (source _ g)) (m := E.face₀.map (source _ g)) ?_ ?_ ?_
    (hg.isCoCartesianEdge_rightModule_source hp hc E.isCoCartesian_face₁) ?_
    (hg.isCoCartesianEdge_rightModule_source hp hc E.isCoCartesian_face₀)
  · refine (hs _).trans ((congrArg _ E.app_face₁).trans
      ((NDelta.addMarkedFirst_app_edgeOf _).trans
        (congrArg (fun φ : ⦋1⦌ ⟶ ⦋2⦌ => (NDelta.edgeOf φ).edge) ?_)))
    exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => by fin_cases i <;> rfl))
  · change (associativeMonoidal D.proj).app _ (arrowOf _).edge = _
    rw [arrowOf_edge, ← ihomEdge_ihomMap]
    refine (congrArg ihomEdge ((congrArg (fun φ : (rightSelfTensored (associativeMonoidal D.proj) :
      SSet.{u}) ⟶ _ => φ.app _ _) (rightSelfTensored.ι_map
        (p := associativeMonoidal D.proj))).trans ?_)).trans (NDelta.ihomEdge_markedFirstArrow 1)
    exact congrArg (NDelta.markedFirstArrow.app _) hy
  · refine (hs _).trans ((congrArg _ E.app_face₀).trans
      ((NDelta.addMarkedFirst_app_edgeOf _).trans
        (congrArg (fun φ : ⦋1⦌ ⟶ ⦋2⦌ => (NDelta.edgeOf φ).edge) ?_)))
    exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => by fin_cases i <;> rfl))
  · refine (arrowOf_edge _).symm ▸ ?_
    exact rightSelfTensored.isCoCartesianEdge_vertex _

/-- The action: the marked object of the face `v₀` is that of `v₁` tensored with the image of
the entry. -/
noncomputable def actionIso (hp : IsCoCartesianFibration p)
    (E : FacePair (toAlgebra (associativeMonoidal D.proj) g ≫ p) y v₀ v₁) :
    (markedColours hg.1).obj (HomotopyCategory.mk v₀) ≅
      (markedColours hg.1).obj (HomotopyCategory.mk v₁) ⊗
        (entryColours hg.1).obj (HomotopyCategory.mk (entry.app _ y)) :=
  tripleIso (b := (associativeUnderlying D.proj).app _
      ((fibreMap g hg.1 (NDelta.corolla 1)).app _ (entry.app _ y)))
    (a := (associativeUnderlying D.proj).app _ ((markedSource hg.1).app _ v₁))
    (w := (associativeUnderlying D.proj).app _ ((markedSource hg.1).app _ v₀))
    (isTensorTriple hg hp E)

/-- The action is natural in the object over `[1]`. -/
theorem actionIso_natural (hp : IsCoCartesianFibration p)
    {z : (fibre (toAlgebra (associativeMonoidal D.proj) g ≫ p)
      (NDelta.pt fun _ => ⦋1⦌) : SSet.{u}) _⦋0⦌}
    {w₀ w₁ : (tensoredUnderlying p (toAlgebra (associativeMonoidal D.proj) g) : SSet.{u}) _⦋0⦌}
    (E : FacePair (toAlgebra (associativeMonoidal D.proj) g ≫ p) y v₀ v₁)
    (E' : FacePair (toAlgebra (associativeMonoidal D.proj) g ≫ p) z w₀ w₁)
    (u : Edge y z) (u₀ : Edge v₀ w₀) (u₁ : Edge v₁ w₁)
    (h₀ : HomotopyCategory.homMk E.face₀.toTruncated ≫
        HomotopyCategory.homMk (u₀.map (fibre _ _).ι).toTruncated =
      HomotopyCategory.homMk (u.map (fibre _ _).ι).toTruncated ≫
        HomotopyCategory.homMk E'.face₀.toTruncated)
    (h₁ : HomotopyCategory.homMk E.face₁.toTruncated ≫
        HomotopyCategory.homMk (u₁.map (fibre _ _).ι).toTruncated =
      HomotopyCategory.homMk (u.map (fibre _ _).ι).toTruncated ≫
        HomotopyCategory.homMk E'.face₁.toTruncated) :
    (markedColours hg.1).map (HomotopyCategory.homMk u₀.toTruncated) ≫
        (actionIso hg hp E').hom =
      (actionIso hg hp E).hom ≫
        ((markedColours hg.1).map (HomotopyCategory.homMk u₁.toTruncated) ⊗ₘ
          (entryColours hg.1).map (HomotopyCategory.homMk (u.map entry).toTruncated)) := by
  let F := mapHomotopyCategory ((truncation 2).map
    (source (associativeMonoidal D.proj) g ≫ pullback.fst D.proj (NDelta.cut 1)))
  refine tripleIso_natural (isTensorTriple hg hp E) (isTensorTriple hg hp E')
    (F.map (HomotopyCategory.homMk (u.map (fibre _ _).ι).toTruncated)) ?_ ?_ ?_
  · exact ((F.map_comp _ _).symm.trans
      ((congrArg F.map h₁).symm.trans (F.map_comp _ _)))
  · exact ((HoCat.square_congr (homMk_arrowOf_square (((u.map (fibre _ _).ι).map
      (arrow (associativeMonoidal D.proj) g)).map ((ihom (Δ[1] : SSet.{u})).map
        (pullback.fst D.proj (NDelta.cut 1)))))
      (by rw [arrowOf_edge, ihomEdge_ihomMap]; exact congrArg _ (arrowOf_edge _).symm)
      (by
        refine (congrArg (fun φ : (ihom (Δ[1] : SSet.{u})).obj _ ⟶ _ => φ.app _ _)
          (map_arrowEnd (pullback.fst D.proj (NDelta.cut 1)) 1)).trans ?_
        exact congrArg ((pullback.fst D.proj (NDelta.cut 1)).app _)
          (congrArg (fun φ : rightModuleOfFunctor _ g ⟶ associativeMonoidalTotal D.proj =>
            φ.app _ u.edge.1) pullback.condition).symm)
      (congrArg (fun φ : (ihom (Δ[1] : SSet.{u})).obj _ ⟶ _ => φ.app _ _)
          (map_arrowEnd (pullback.fst D.proj (NDelta.cut 1)) 0))
      (by rw [arrowOf_edge, ihomEdge_ihomMap]; exact congrArg _ (arrowOf_edge _).symm))).symm
  · exact ((F.map_comp _ _).symm.trans
      ((congrArg F.map h₀).symm.trans (F.map_comp _ _)))

end rightModuleOfFunctor

end InfinityCat
