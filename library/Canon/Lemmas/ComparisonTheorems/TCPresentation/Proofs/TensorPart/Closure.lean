/-
Labelled unions of components are closed under composites and products.
-/
import Canon.Bridge.Proofs.TensorCat.TC.Composite
import Canon.Bridge.Proofs.TensorCat.TC.Universe.TensorMorita.Model.MoritaCells
import Canon.Bridge.Proofs.TensorCat.TC.Universe.TensorMorita.Model.TupleHom
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.TensorPart.Triangles
import Canon.Lemmas.HigherCat.HoCatSegalFunctor

/-!
# Labelled unions of components are closed under composites and products

Let `A` be a functor from Segal's category `Γ` to 3-uple simplicial spaces and let `T` be a union of
path components of `A` at every level, labelled by the strings of finite tensor categories.  The
finite bimodule categories have relative tensor products and external products, and the strings
contain these.  So the objects and the 1-morphisms of `T` are closed under the composites and the
products that the Segal conditions define in `A`.

## Main results

* `ComparisonTheorems.TCPresentation.mem_range_composite`: composites of 1-morphisms.
* `ComparisonTheorems.TCPresentation.mem_range_map_unit`: units.
* `ComparisonTheorems.TCPresentation.mem_range_map_objects`, `mem_range_map_edges`: products.
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat
  HigherCat.Bridge Canon Canon.MultiSimplicialSpace CobordismLow.DualLink
open BraidedDualizability.BrTensModel.Small (UTrans UHom)

universe w v a b

namespace ComparisonTheorems.TCPresentation

section Edges

variable {n : ℕ} {D : MultiSimplicialSpace.{v} (n + 1)}

/-- Every edge lies in the component of a labelled cell. -/
theorem exists_labelled_edge (hD : MultiSimplicialSpace.HasFibrantEnds D)
    (kD : ∀ k, SSet.KanComplex (D.obj k)) {O : Type a} {o : O → D.Object}
    (ho : Function.Surjective fun i => SSet.π₀.mk (o i))
    {M : O → O → Type a} {β : ∀ {i j}, M i j → (Hom (o i) (o j)).Object}
    (hβ : ∀ i j, Function.Surjective fun m : M i j => SSet.π₀.mk (β m)) (x : D.Simplices 1) :
    ∃ (i j : O) (l : M i j), SSet.π₀.mk x = SSet.π₀.mk (β l).1 := by
  let y : D.Simplices 1 := Object.map (D.slice.map (SimplexCategory.σ (0 : Fin 1)).op)
    (Object.map D.targetMap x)
  have h : Object.map D.sourceMap y = Object.map D.targetMap x := by
    have e : D.slice.map (SimplexCategory.σ (0 : Fin 1)).op ≫ D.sourceMap = 𝟙 _ := by
      refine (D.slice.map_comp _ _).symm.trans (Eq.trans ?_ (D.slice.map_id _))
      exact congrArg (fun f : (⦋0⦌ : SimplexCategory) ⟶ ⦋0⦌ => D.slice.map f.op)
        (Subsingleton.elim _ _)
    exact congrArg (fun f => Object.map f (Object.map D.targetMap x)) e
  obtain ⟨i, j, k, l, l', z, hz, -, h⟩ := exists_labelled_pair hD kD ho hβ ⟨(x, y), h.symm⟩
  have h := congrArg (SSet.mapπ₀ ((samePairs (D.targetMap.app (op (MultiSimplex.zero n)))
    (D.sourceMap.app (op (MultiSimplex.zero n)))).ι ≫ fst _ _)) h
  exact ⟨i, j, l, h.trans (congrArg SSet.π₀.mk hz)⟩

end Edges

section Gamma

variable {T A : HigherCat.SegalGamma ⥤ NUpleSimplicialSpace.{v} 3} {i : T ⟶ A}
  (hi : ∀ m K, IsComponentInclusion ((i.app m).app K))

include hi

/-- The image under a morphism of a point over `⟨m⟩` lies in a union of components when its
components do and this union contains a point with components in the same components. -/
theorem mem_range_map_of_pi_lift {m : ℕ} {K : (Fin 3 → SimplexCategory)ᵒᵖ}
    (hA : HigherCat.IsWeakEquivalence
      (Limits.Pi.lift fun β : Fin m => (A.map (HigherCat.SegalGamma.segalMorphism m β)).app K))
    {y : ((A.obj m).obj K) _⦋0⦌} {z : ((T.obj m).obj K) _⦋0⦌}
    (h : ∀ β, SSet.π₀.mk (((A.map (HigherCat.SegalGamma.segalMorphism m β)).app K).app _ y) =
      SSet.π₀.mk (((i.app (1 : ℕ)).app K).app _
        (((T.map (HigherCat.SegalGamma.segalMorphism m β)).app K).app _ z)))
    {m' : HigherCat.SegalGamma} (φ : @Quiver.Hom HigherCat.SegalGamma _ m m') :
    ((A.map φ).app K).app _ y ∈ Set.range (((i.app m').app K).app (op ⦋0⦌)) := by
  have e : ∀ {m' : HigherCat.SegalGamma} (φ : @Quiver.Hom HigherCat.SegalGamma _ m m')
      (z : ((T.obj m).obj K) _⦋0⦌), ((A.map φ).app K).app _ (((i.app m).app K).app _ z) =
        ((i.app m').app K).app _ (((T.map φ).app K).app _ z) := fun φ z =>
    (ConcreteCategory.congr_hom
      (NatTrans.congr_app (NatTrans.congr_app (i.naturality φ) K) (op ⦋0⦌)) z).symm
  have key : SSet.π₀.mk y = SSet.π₀.mk (((i.app m).app K).app _ z) :=
    (bijective_π₀_of_pi_lift _ hA).1
      (funext fun β => (h β).trans (congrArg SSet.π₀.mk (e _ z).symm))
  obtain ⟨x, rfl⟩ := ((hi m K).mem_range_of_π₀_eq key).2 ⟨z, rfl⟩
  exact ⟨_, (e φ x).symm⟩

end Gamma

section Simplices

variable {n m : ℕ} {X : MultiSimplicialSpace.{a} (n + 1)} {Y : MultiSimplicialSpace.{b} (n + 1)}

/-- The image of a simplex of the first direction under a natural family of maps. -/
def onSimplices (T : UTrans X Y) (x : X.Simplices m) : Y.Simplices m :=
  (T.app (op ((MultiSimplex.cons n).obj (⦋m⦌, MultiSimplex.zero n)))).app (op ⦋0⦌) x

/-- The faces of the image of a simplex are the images of its faces. -/
theorem face_onSimplices (T : UTrans X Y) (i : Fin (m + 2)) (x : X.Simplices (m + 1)) :
    face i (onSimplices T x) = onSimplices T (face i x) :=
  (T.natural (((MultiSimplex.cons n).map (X := (⦋m⦌, MultiSimplex.zero n))
    (Y := (⦋m + 1⦌, MultiSimplex.zero n)) (SimplexCategory.δ i, 𝟙 _)).op) (op ⦋0⦌) x).symm

end Simplices

section Labelled

variable {k : Type w} [Field k] {P : TensorMoritaDiagram.{w}} {d : TensorMoritaCellData k P}
  {T A : HigherCat.SegalGamma ⥤ NUpleSimplicialSpace.{v} 3}
  {U : UTrans P.stringSpace.anchored (toGammaSpace T)}

/-- The components of the image of a point. -/
theorem map_segalMorphism_app (m : ℕ) (β : Fin m) {K : (Canon.MultiSimplex 3)ᵒᵖ}
    (x : (P.stringSpace.anchored.obj (Canon.SegalGamma.mk m, K)) _⦋0⦌) :
    ((T.map (HigherCat.SegalGamma.segalMorphism m β)).app K).app _
        ((U.app (Canon.SegalGamma.mk m, K)).app (op ⦋0⦌) x) =
      (U.app (Canon.SegalGamma.mk 1, K)).app (op ⦋0⦌)
        (((P.stringSpace.anchored.levelMap (Canon.SegalGamma.proj m β)).app K).app _ x) := by
  have h : ((toGammaSpace T).levelMap (Canon.SegalGamma.proj m β)).app K =
      (T.map (HigherCat.SegalGamma.segalMorphism m β)).app K := by
    have e : fromCanonGamma.map (Canon.SegalGamma.proj m β) =
        HigherCat.SegalGamma.segalMorphism m β :=
      (congrArg (fun f => fromCanonGamma.map f) (toCanonGamma_map_segalMorphism m β).symm).trans
        (fromCanonGamma_map_toCanonGamma _)
    exact (congrArg₂ (· ≫ ·) (congrArg (fun f => (T.map f).app K) e)
      ((T.obj (1 : ℕ)).map_id K)).trans (Category.comp_id _)
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋0⦌)) _).symm.trans
    (U.natural (j := (Canon.SegalGamma.mk m, K)) (j' := (Canon.SegalGamma.mk 1, K))
      (Canon.SegalGamma.proj m β, 𝟙 K) (op ⦋0⦌) x).symm

variable {i : T ⟶ A} (hi : ∀ m K, IsComponentInclusion ((i.app m).app K))

include hi

/-- The image under a morphism of a point over `⟨m⟩` lies in a union of components when its
components are those of an anchored string. -/
theorem mem_range_map_of_string {m : ℕ} {K : (Canon.MultiSimplex 3)ᵒᵖ}
    (hA : HigherCat.IsWeakEquivalence
      (Limits.Pi.lift fun β : Fin m => (A.map (HigherCat.SegalGamma.segalMorphism m β)).app K))
    {y : ((A.obj m).obj K) _⦋0⦌} (z : P.stringSpace.anchored.obj (Canon.SegalGamma.mk m, K) _⦋0⦌)
    (h : ∀ β, ∃ (x : ((T.obj (1 : ℕ)).obj K) _⦋0⦌)
      (c : P.stringSpace.anchored.obj (Canon.SegalGamma.mk 1, K) _⦋0⦌),
        ((i.app (1 : ℕ)).app K).app _ x =
          ((A.map (HigherCat.SegalGamma.segalMorphism m β)).app K).app _ y ∧
        ((P.stringSpace.anchored.levelMap (Canon.SegalGamma.proj m β)).app K).app _ z = c ∧
        SSet.π₀.mk x = SSet.π₀.mk ((U.app (Canon.SegalGamma.mk 1, K)).app (op ⦋0⦌) c))
    {m' : HigherCat.SegalGamma} (φ : @Quiver.Hom HigherCat.SegalGamma _ m m') :
    ((A.map φ).app K).app _ y ∈ Set.range (((i.app m').app K).app (op ⦋0⦌)) := by
  refine mem_range_map_of_pi_lift hi hA (z := (U.app (Canon.SegalGamma.mk m, K)).app (op ⦋0⦌) z)
    (fun β => ?_) φ
  obtain ⟨x, c, hx, rfl, h⟩ := h β
  rw [← hx, map_segalMorphism_app]
  exact congrArg (SSet.mapπ₀ ((i.app (1 : ℕ)).app K)) h

variable (d U) in
include d U in
/-- The units lie in the labelled part. -/
theorem mem_range_map_unit {K : (Fin 3 → SimplexCategory)ᵒᵖ}
    (hA : HigherCat.IsWeakEquivalence
      (Limits.Pi.lift fun β : Fin 0 => (A.map (HigherCat.SegalGamma.segalMorphism 0 β)).app K))
    (y : ((A.obj (0 : ℕ)).obj K) _⦋0⦌) {m' : HigherCat.SegalGamma}
    (φ : @Quiver.Hom HigherCat.SegalGamma _ (0 : ℕ) m') :
    ((A.map φ).app K).app _ y ∈ Set.range (((i.app m').app K).app (op ⦋0⦌)) :=
  mem_range_map_of_string (U := U) hi hA
    ((P.stringSpace.anchored.map (X := (Canon.SegalGamma.mk 1, op (Canon.MultiSimplex.zero 3)))
      (Y := (Canon.SegalGamma.mk 0, K))
      (⟨fun _ => none⟩, (Canon.MultiSimplex.toZero K.unop).op)).app _
        (d.cells.anchor.obj (FiniteTensorCat.vect k))) (fun β => β.elim0) φ

variable (hU : IsLabelling d U)

include hU

/-- A triangle whose two outer sides lie in the labelled part lies in it. -/
theorem mem_range_of_faces_labelled (hA : IsNUpleSegal (A.obj (1 : ℕ)))
    {t : Simplices (A.obj (1 : ℕ)) 2} {x y : Simplices (T.obj (1 : ℕ)) 1}
    (hx : Object.map (sliceMap (i.app (1 : ℕ)) _) x = face 2 t)
    (hy : Object.map (sliceMap (i.app (1 : ℕ)) _) y = face 0 t) :
    t ∈ Set.range (Object.map (sliceMap (i.app (1 : ℕ)) (op ⦋2⦌))) := by
  let j : (toGammaSpace T).level 1 ⟶ A.obj (1 : ℕ) := (toGammaSpaceLevel T 1).hom ≫ i.app (1 : ℕ)
  have hj : ∀ K, j.app K = (i.app (1 : ℕ)).app K := fun K => Category.id_comp _
  have e : ∀ (m : ℕ) (x : Simplices (T.obj (1 : ℕ)) m), Object.map (sliceMap j (op ⦋m⦌)) x =
      Object.map (sliceMap (i.app (1 : ℕ)) _) x := fun m x =>
    ConcreteCategory.congr_hom (NatTrans.congr_app (hj _) _) x
  have h := mem_range_of_faces hA (i := j) (fun K => (hj K).symm ▸ hi _ K) hU.hasFibrantEnds.1
    hU.isExhaustive.1 (fun C D => (hU.isExhaustive.2 C D).1) (fun {C D E} M N => by
      obtain ⟨R, B, hB⟩ := FiniteBimoduleCat.exists_isComposite M N
      obtain ⟨h₂, h₀, -⟩ := d.bimoduleComposites.anchor.isComposite_comp B hB
      exact ⟨onSimplices (levelTrans U 1) (d.bimoduleComposites.anchor.comp B hB),
        (face_onSimplices _ _ _).trans (congrArg (onSimplices _) h₂),
        (face_onSimplices _ _ _).trans (congrArg (onSimplices _) h₀)⟩) (t := t) (x := x) (y := y)
    ((e 1 x).trans hx) ((e 1 y).trans hy)
  obtain ⟨w, rfl⟩ := h
  exact ⟨w, (e 2 w).symm⟩

/-- The composite of two edges of the labelled part lies in it. -/
theorem mem_range_composite (hA : IsNUpleSegal (A.obj (1 : ℕ)))
    {L : SimplexCategory ⥤ (Fin 3 → SimplexCategory)}
    (hL : L = CategoryTheory.Prod.sectL SimplexCategory (Canon.MultiSimplex.zero 2) ⋙
      Canon.MultiSimplex.cons 2) (t : ((A.obj (1 : ℕ)).obj (op (L.obj ⦋2⦌))) _⦋0⦌)
    (h₂ : ((A.obj (1 : ℕ)).map (L.map (SimplexCategory.δ 2)).op).app _ t ∈
      Set.range (((i.app (1 : ℕ)).app (op (L.obj ⦋1⦌))).app (op ⦋0⦌)))
    (h₀ : ((A.obj (1 : ℕ)).map (L.map (SimplexCategory.δ 0)).op).app _ t ∈
      Set.range (((i.app (1 : ℕ)).app (op (L.obj ⦋1⦌))).app (op ⦋0⦌))) :
    ((A.obj (1 : ℕ)).map (L.map (SimplexCategory.δ 1)).op).app _ t ∈
      Set.range (((i.app (1 : ℕ)).app (op (L.obj ⦋1⦌))).app (op ⦋0⦌)) := by
  subst hL
  obtain ⟨x, hx⟩ := h₂
  obtain ⟨y, hy⟩ := h₀
  obtain ⟨z, rfl⟩ := mem_range_of_faces_labelled hi hU hA hx hy
  exact ⟨_, ConcreteCategory.congr_hom
    (NatTrans.congr_app ((i.app (1 : ℕ)).naturality _) (op ⦋0⦌)) z⟩

variable [PerfectField k]

/-- The product of two objects of the labelled part lies in it. -/
theorem mem_range_map_objects
    (hA : HigherCat.IsWeakEquivalence (Limits.Pi.lift fun β : Fin 2 =>
      (A.map (HigherCat.SegalGamma.segalMorphism 2 β)).app (op (Canon.MultiSimplex.zero 3))))
    {y : ((A.obj (2 : ℕ)).obj (op (Canon.MultiSimplex.zero 3))) _⦋0⦌}
    (h : ∀ β, ((A.map (HigherCat.SegalGamma.segalMorphism 2 β)).app _).app _ y ∈
      Set.range (((i.app (1 : ℕ)).app (op (Canon.MultiSimplex.zero 3))).app (op ⦋0⦌)))
    {m' : HigherCat.SegalGamma} (φ : @Quiver.Hom HigherCat.SegalGamma _ (2 : ℕ) m') :
    ((A.map φ).app _).app _ y ∈
      Set.range (((i.app m').app (op (Canon.MultiSimplex.zero 3))).app (op ⦋0⦌)) := by
  obtain ⟨x₀, h₀⟩ := h 0
  obtain ⟨x₁, h₁⟩ := h 1
  obtain ⟨C, hC⟩ := hU.isExhaustive.1 (SSet.π₀.mk x₀)
  obtain ⟨C', hC'⟩ := hU.isExhaustive.1 (SSet.π₀.mk x₁)
  obtain ⟨Q, ⟨e⟩⟩ := FiniteTensorCat.exists_externalProduct C C'
  obtain ⟨e₀, e₁, -⟩ := d.productCells.anchor.faces_objProd e
  refine mem_range_map_of_string (U := U) hi hA (d.productCells.anchor.objProd e) (fun β => ?_) φ
  fin_cases β
  · exact ⟨x₀, _, h₀, e₀, hC.symm⟩
  · exact ⟨x₁, _, h₁, e₁, hC'.symm⟩

/-- The product of two edges of the labelled part lies in it. -/
theorem mem_range_map_edges (kT : ∀ K, SSet.KanComplex ((T.obj (1 : ℕ)).obj K))
    {K : (Fin 3 → SimplexCategory)ᵒᵖ}
    (hK : K = op ((Canon.MultiSimplex.cons 2).obj (⦋1⦌, Canon.MultiSimplex.zero 2)))
    (hA : HigherCat.IsWeakEquivalence (Limits.Pi.lift fun β : Fin 2 =>
      (A.map (HigherCat.SegalGamma.segalMorphism 2 β)).app K))
    {y : ((A.obj (2 : ℕ)).obj K) _⦋0⦌}
    (h : ∀ β, ((A.map (HigherCat.SegalGamma.segalMorphism 2 β)).app K).app _ y ∈
      Set.range (((i.app (1 : ℕ)).app K).app (op ⦋0⦌)))
    {m' : HigherCat.SegalGamma} (φ : @Quiver.Hom HigherCat.SegalGamma _ (2 : ℕ) m') :
    ((A.map φ).app K).app _ y ∈ Set.range (((i.app m').app K).app (op ⦋0⦌)) := by
  subst hK
  obtain ⟨x₀, h₀⟩ := h 0
  obtain ⟨x₁, h₁⟩ := h 1
  obtain ⟨C, D, M, hM⟩ := exists_labelled_edge hU.hasFibrantEnds.1 kT hU.isExhaustive.1
    (fun C D => (hU.isExhaustive.2 C D).1) x₀
  obtain ⟨C', D', M', hM'⟩ := exists_labelled_edge hU.hasFibrantEnds.1 kT hU.isExhaustive.1
    (fun C D => (hU.isExhaustive.2 C D).1) x₁
  obtain ⟨Q, ⟨e⟩⟩ := FiniteTensorCat.exists_externalProduct C C'
  obtain ⟨Q', ⟨e'⟩⟩ := FiniteTensorCat.exists_externalProduct D D'
  obtain ⟨R, ⟨f⟩⟩ := FiniteBimoduleCat.exists_externalProduct e e' M M'
  obtain ⟨e₀, e₁, -⟩ := d.productCells.anchor.faces_bimoduleProd f
  refine mem_range_map_of_string (U := U) hi hA (d.productCells.anchor.bimoduleProd f).1
    (fun β => ?_) φ
  fin_cases β
  · exact ⟨x₀, _, h₀, e₀, hM⟩
  · exact ⟨x₁, _, h₁, e₁, hM'⟩

end Labelled

end ComparisonTheorems.TCPresentation
