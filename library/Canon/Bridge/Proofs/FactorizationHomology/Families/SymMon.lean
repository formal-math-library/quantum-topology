/-
Coherent data on families of surfaces whose values at covers are universal.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Families.AllMorphisms
import Canon.Bridge.Proofs.FactorizationHomology.Families.Cover
import Canon.Bridge.Proofs.FactorizationHomology.StandardAlgebra.UniversalEdges
import Canon.Bridge.Proofs.InfinityCat.Rectification.CoCartesianEdges

/-!
# Symmetric monoidal maps from coherent data on families of surfaces

* `FactorizationHomology.Bridge.IsCoverHom`: the members sent to each member cover it.
* `isUniversalHom_of_inverse`: a morphism with an inverse up to isomorphism is universal.
* `FamPseudoOn.isSymMonFunctor_toMap`: coherent data on all families of surfaces with universal
  values at covers give a symmetric monoidal functor.
-/

universe w

open CategoryTheory Simplicial Opposite InfinityCat

noncomputable section

namespace FactorizationHomology.Bridge

open PrTensor PrTensor.PrOp.Fam OperadicNerve

/-- The members sent to each member of the target cover it. -/
def IsCoverHom {X Y : OperadicNerve.Fam (Surface.forget.{w + 1} false)
    (Surface.continuous_comp.{w + 1} false)} (F : X ⟶ Y) : Prop :=
  ∀ j : Fin Y.1, IsCover (D := fun i : {i // OperadicNerve.Fam.Hom.index F i = some j} => X.2 i.1)
    (K := Y.2 j) fun i => slot F i.2

/-- Disjoint unions give covers. -/
theorem isCoverHom_pushHom {X : OperadicNerve.Fam (Surface.forget.{w + 1} false)
    (Surface.continuous_comp.{w + 1} false)} {m : ℕ} (α : Fin X.1 → Option (Fin m))
    (S : Fin m → Surface.{w + 1} false) (inc : ∀ j, ∀ i : {i // α i = some j}, X.2 i.1 ⟶ S j)
    (h : ∀ j, IsDisjointUnion (Surface.forget.{w + 1} false) (fun i : {i // α i = some j} => X.2 i.1)
      (S j) (inc j)) :
    IsCoverHom (OperadicNerve.Fam.pushHom X α S inc h) := by
  intro j
  have key : ∀ {i : Fin X.1} (hi : OperadicNerve.Fam.Hom.index
      (OperadicNerve.Fam.pushHom X α S inc h) i = some j),
      ∃ hi', slot (OperadicNerve.Fam.pushHom X α S inc h) hi = inc j ⟨i, hi'⟩ := fun {i} hi => by
    have hi' : α i = some j :=
      (congrFun (OperadicNerve.Fam.index_pushHom X α S inc h) i).symm.trans hi
    exact ⟨hi', slot_eq _ _ (OperadicNerve.Fam.pushHom_apply_of_eq_some X α S inc h hi')⟩
  refine ⟨fun i i' hii' => ?_, fun y => ?_⟩
  · obtain ⟨hi, e⟩ := key i.2
    obtain ⟨hi', e'⟩ := key i'.2
    dsimp only
    rw [e, e']
    refine (h j).2.1 (i := ⟨i.1, hi⟩) (j := ⟨i'.1, hi'⟩) ?_
    exact fun hh => hii' (Subtype.ext (congrArg (fun q : {l // α l = some j} => q.1) hh))
  · obtain ⟨i, x, hx⟩ := Set.mem_iUnion.1 ((h j).2.2.1 ▸ Set.mem_univ y)
    have hi := (congrFun (OperadicNerve.Fam.index_pushHom X α S inc h) i.1).trans i.2
    obtain ⟨_, e⟩ := key hi
    exact ⟨⟨i.1, hi⟩, x, (congrArg (fun φ => Surface.Hom.toContinuousMap φ x) e).trans hx⟩

variable {k : Type w}

/-- A morphism of families with an inverse up to isomorphism has universal coordinates. -/
theorem isUniversalHom_of_inverse [CommRing k] {X Y : PrOp.Fam.{w} k} {f : X ⟶ Y} (g : Y ⟶ X)
    (a : 𝟙 X ⟶ f ≫ g) (b : 𝟙 Y ⟶ g ≫ f) : IsUniversalHom f := by
  refine isUniversalHom_of_isCoCartesianEdge f
    (isCoCartesianEdge_of_isEquivalenceEdge PrOp.innerFibration_proj ?_)
  let e : ∀ {A B : PrOp.Fam.{w} k}, (A ⟶ B) → SSet.Edge (PrOp.vertex A) (PrOp.vertex B) :=
    fun {A B} h => SSet.Edge.mk (PrOp.edge h) (PrOp.δ_one_edge h) (PrOp.δ_zero_edge h)
  refine SSet.isEquivalenceEdge_of_edge_eq (e := e f) rfl ⟨⟨e g, ?_, ?_⟩⟩
  · exact SSet.Edge.CompStruct.mk (PrOp.triangle f g a) (PrOp.δ_two_triangle f g a)
      (PrOp.δ_zero_triangle f g a) ((PrOp.δ_one_triangle f g a).trans (PrOp.σ_zero_vertex X).symm)
  · exact SSet.Edge.CompStruct.mk (PrOp.triangle g f b) (PrOp.δ_two_triangle g f b)
      (PrOp.δ_zero_triangle g f b) ((PrOp.δ_one_triangle g f b).trans (PrOp.σ_zero_vertex Y).symm)

namespace FamPseudoOn

/-- The value of the map at an edge is the value of its morphism. -/
theorem toMap_app_edge [CommRing k] {C : Type (w + 2)} [Category.{w + 1} C]
    [∀ X Y : C, TopologicalSpace (X ⟶ Y)] {U : C ⥤ Type (w + 1)}
    {hC : ∀ X Y Z : C, Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2} {Q : FamClass U hC}
    (W : FamPseudoOn k Q fun _ => True)
    (hQ : ∀ {X Y : OperadicNerve.Fam U hC} (F : X ⟶ Y), Q.mem F)
    {X Y : OperadicNerve.Fam U hC} (F : X ⟶ Y) :
    (W.toMap (𝟙 _) (fun _ _ => trivial) fun _ => hQ _).app (op ⦋1⦌) (OperadicNerve.edge F) =
      PrOp.edge ((W.val ⟨⟨X⟩, fun _ => trivial⟩ ⟨⟨Y⟩, fun _ => trivial⟩).obj ⟨⟨F, hQ F⟩⟩) := by
  refine Eq.trans (PrOp.edge_hom _).symm ?_
  refine congrArg (fun f => PrOp.edge f) ((CellMap.underlying_toFunctor_map _ _).trans ?_)
  exact W.val_congr (X := ⟨⟨X⟩, fun _ => trivial⟩) (Y := ⟨⟨Y⟩, fun _ => trivial⟩)
    (FamClass.wide_ext (CoherentNerve.underlying_ofOrderFunctor_map_edgePath _ _ _ _))

variable [CommRing k]
  (W : FamPseudoOn k (allClass (Surface.forget.{w + 1} false)
    (Surface.continuous_comp.{w + 1} false)) fun _ => True)

/-- **Coherent data on all families of surfaces with universal values at covers give a symmetric
monoidal functor.** -/
theorem isSymMonFunctor_toMap
    (hW : ∀ (X Y : OperadicNerve.Fam (Surface.forget.{w + 1} false)
    (Surface.continuous_comp.{w + 1} false)) (F : X ⟶ Y), IsCoverHom F →
      IsUniversalHom ((W.val ⟨⟨X⟩, fun _ => trivial⟩ ⟨⟨Y⟩, fun _ => trivial⟩).obj
        ⟨⟨F, trivial⟩⟩)) :
    IsSymMonFunctor (Mfld2Op.{w + 1} false).2 (PrOp.proj k)
      (W.toMap (𝟙 _) (fun _ _ => trivial) fun _ => trivial) := by
  refine ⟨(W.toMap_proj _ _ _).trans (Category.id_comp _), fun e he => ?_⟩
  obtain ⟨X, Y, F, rfl⟩ := OperadicNerve.exists_edge_eq e
  refine (congrArg (IsCoCartesianEdge (PrOp.proj k))
    (toMap_app_edge W (fun _ => trivial) F)).mpr (IsUniversalHom.isCoCartesianEdge ?_)
  choose S inc _ hY using fun j : Fin Y.1 =>
    exists_isDisjointUnion (U := Surface.forget.{w + 1} false)
      (Surface.continuous_comp.{w + 1} false) (fun _ => True)
      ⟨(Surface.plane.{w + 1} false).restrict ⊥, trivial, Surface.isEmpty_restrict_bot _,
        fun Z => Surface.nonempty_unique_hom_of_isEmpty _ Z⟩
      (fun A B _ _ => let ⟨S, inl, inr, _, _, h⟩ := Surface.exists_isBinaryDisjointUnion A B
        ⟨S, inl, inr, trivial, h⟩)
      {i : Fin X.1 // OperadicNerve.Fam.Hom.index F i = some j} (fun i => X.2 i) fun _ => trivial
  let P : OperadicNerve.Fam (Surface.forget.{w + 1} false)
    (Surface.continuous_comp.{w + 1} false) := OperadicNerve.Fam.ofFn _ _ S
  let u : X ⟶ P := OperadicNerve.Fam.pushHom X (OperadicNerve.Fam.Hom.index F) S inc hY
  obtain ⟨g, g', γ₁, γ₂, hg, h₁, h₁', h₂, h₂'⟩ :=
    CoherentNerve.exists_homotopyInverse_of_isCoCartesianEdge_fullSubcomplex
      (OperadicNerve.Fam.indexFunctor (Surface.forget.{w + 1} false)
        (Surface.continuous_comp.{w + 1} false))
      (OperadicNerve.Fam.isConstantOnEdges_indexFunctor _ _) (OperadicNerve.proj _ _)
      (fun _ _ => rfl) Set.univ u
      (OperadicNerve.Fam.isStrictlyCoCartesian_pushHom X _ S inc hY) F (𝟙 _) (𝟙 _)
      (Category.id_comp _) (Category.id_comp _)
      ((Category.comp_id _).trans (OperadicNerve.Fam.index_pushHom X _ S inc hY))
      (fun _ => Set.mem_univ _) (fun _ => Set.mem_univ _)
      (isCoCartesianEdge_fullSubcomplex_ι_comp _ _ _ he)
  have hcell : ∀ {Z : OperadicNerve.Fam (Surface.forget.{w + 1} false)
    (Surface.continuous_comp.{w + 1} false)} (h : Z ⟶ Z) (γ : (SimplicialCategory.sHom Z Z) _⦋1⦌),
      (SimplicialCategory.sHom Z Z).δ 1 γ = SimplicialCategory.homEquiv' Z Z (𝟙 Z) →
      (SimplicialCategory.sHom Z Z).δ 0 γ = SimplicialCategory.homEquiv' Z Z h →
      Nonempty (𝟙 _ ⟶ (W.val ⟨⟨Z⟩, fun _ => trivial⟩ ⟨⟨Z⟩, fun _ => trivial⟩).obj
        ⟨⟨h, trivial⟩⟩) := fun {Z} h γ e1 e0 => by
    have hj : Joined (𝟙 Z) h := joined_of_edge γ
      (by rw [← OperadicNerve.Fam.homEquiv'_symm_eq]
          exact (congrArg _ e1).trans (Equiv.symm_apply_apply _ _))
      (by rw [← OperadicNerve.Fam.homEquiv'_symm_eq]
          exact (congrArg _ e0).trans (Equiv.symm_apply_apply _ _))
    obtain ⟨p⟩ := hj
    let p' : Path (X := (⟨Z⟩ : (allClass (Surface.forget.{w + 1} false)
        (Surface.continuous_comp.{w + 1} false)).Wide) ⟶ ⟨Z⟩) (𝟙 _) ⟨h, trivial⟩ :=
      FamClass.liftPath p
    exact ⟨eqToHom (W.val_id ⟨⟨Z⟩, fun _ => trivial⟩).symm ≫
      (W.val ⟨⟨Z⟩, fun _ => trivial⟩ ⟨⟨Z⟩, fun _ => trivial⟩).map
        (X := ⟨𝟙 _⟩) (Y := ⟨⟨h, trivial⟩⟩) (Path.Homotopic.Quotient.mk p')⟩
  obtain ⟨a⟩ := hcell _ γ₁ h₁ h₁'
  obtain ⟨b⟩ := hcell _ γ₂ h₂ h₂'
  have hgu : IsUniversalHom
      ((W.val ⟨⟨P⟩, fun _ => trivial⟩ ⟨⟨Y⟩, fun _ => trivial⟩).obj ⟨⟨g, trivial⟩⟩) :=
    isUniversalHom_of_inverse _
      (a ≫ W.comp (X := ⟨⟨P⟩, fun _ => trivial⟩) (Y := ⟨⟨Y⟩, fun _ => trivial⟩)
        (Z := ⟨⟨P⟩, fun _ => trivial⟩) ⟨g, trivial⟩ ⟨g', trivial⟩)
      (b ≫ W.comp (X := ⟨⟨Y⟩, fun _ => trivial⟩) (Y := ⟨⟨P⟩, fun _ => trivial⟩)
        (Z := ⟨⟨Y⟩, fun _ => trivial⟩) ⟨g', trivial⟩ ⟨g, trivial⟩)
  exact isUniversalHom_comp (hW X P u (isCoverHom_pushHom _ S inc hY)) hgu
    (eqToHom (W.val_congr (FamClass.wide_ext hg.symm)) ≫
      W.comp (X := ⟨⟨X⟩, fun _ => trivial⟩) (Y := ⟨⟨P⟩, fun _ => trivial⟩)
        (Z := ⟨⟨Y⟩, fun _ => trivial⟩) ⟨u, trivial⟩ ⟨g, trivial⟩)

end FamPseudoOn

end FactorizationHomology.Bridge

end
