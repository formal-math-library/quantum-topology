/-
The strings of 2-vector spaces are strings of right exact functors.
-/
import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.CatC.EdgeEquivalence
import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.CatC.RepresentedHoms

/-!
# Strings of 2-vector spaces as strings of right exact functors

A diagram of strings over Segal's category `Γ` whose 1-morphisms are families of those over `⟨1⟩`,
and these the ones of 2-vector spaces, maps to the diagram of strings of right exact functors. The
map is strict, and over `⟨1⟩` it is an equivalence on the strings of length one with given ends.

## Main definitions

* `FurtherProofs.CatC.rexCell hb hC`: the functors of strings.

## Main results

* `FurtherProofs.CatC.bijective_rexCell`, `exists_rexCell_iso`: the 2-morphisms and the
  1-morphisms are those of right exact functors.
* `FurtherProofs.CatC.exists_stringFunctors`
-/

open CategoryTheory CategoryTheory.Limits HigherCat Simplicial Opposite Bicategory

noncomputable section

namespace FurtherProofs.CatC

variable {Q : SegalGamma × SimplexCategoryᵒᵖ ⥤ Cat.{0, 0}}

/-- The images of an object, on morphisms. -/
theorem Images.lift_map_bijective {F : SegalGamma ⥤ Cat.{0, 0}} {m : SegalGamma} (x y : F.obj m) :
    Function.Bijective fun f : x ⟶ y => (Images.lift m F).map f := by
  have h := (Functor.FullyFaithful.ofFullyFaithful (Images.eval F m)).map_bijective
    ((Images.lift m F).obj x) ((Images.lift m F).obj y)
  refine (Function.Bijective.of_comp_iff' h _).1 ?_
  change Function.Bijective fun f : x ⟶ y => (F.map (𝟙 m)).toFunctor.map f
  rw [F.map_id]
  exact Function.bijective_id

theorem Images.lift_eval {F : SegalGamma ⥤ Cat.{0, 0}} {m : SegalGamma} (x : Images F m) :
    (Images.lift m F).obj ((Images.eval F m).obj x) = x :=
  Images.eval_injective (x.map_val (𝟙 m) (𝟙 m))

/-- The ends of an edge with its images. -/
theorem vertex_lift {m : SegalGamma} {x y : Q.obj (m, op ⦋0⦌)}
    (s : Strings (C := (Functor.curry.obj Q).obj m) ![x, y]) (i : Fin 2) :
    (vertex i).obj ((Images.lift m ((Functor.curry.obj Q).flip.obj (op ⦋1⦌))).obj s.obj) =
      (Images.lift m ((Functor.curry.obj Q).flip.obj (op ⦋0⦌))).obj (![x, y] i) :=
  (Functor.congr_obj (map_lift (((𝟙 m, (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op)) :
    (m, op ⦋1⦌) ⟶ (m, op ⦋0⦌))) s.obj).symm.trans
      (congrArg (Images.lift m ((Functor.curry.obj Q).flip.obj (op ⦋0⦌))).obj (s.property i))

variable [IsStringGamma Q] [HasEdgeFamilies Q] {b : ∀ k, StringBicat Q k}
  (hb : ∀ {k l : SegalGamma} (g : k ⟶ l), (Images.push g).obj (b k) = b l)
  [Preadditive (b (1 : ℕ) ⟶ b (1 : ℕ))] [Linear ℂ (b (1 : ℕ) ⟶ b (1 : ℕ))]
  (hC : IsTwoVect (b (1 : ℕ)))

/-- Strings of 1-morphisms of 2-vector spaces as strings of right exact functors. -/
abbrev rexCell (p : SegalGamma × SimplexCategoryᵒᵖ) : Q.obj p ⥤ rexDiagram.obj p :=
  stringCell rexEdge.toCondition b _ (Skeleton.prop_represented hb hC) p

/-- 2-morphisms of 2-vector spaces are transformations of right exact functors. -/
theorem bijective_rexCell {x y : Q.obj ((1 : ℕ), op ⦋0⦌)}
    (s s' : Strings (C := (Functor.curry.obj Q).obj (1 : ℕ)) ![x, y]) :
    Function.Bijective fun u : s.obj ⟶ s'.obj => (rexCell hb hC ((1 : ℕ), op ⦋1⦌)).map u :=
  (bijective_cellFunctor hb hC ((vertex_lift s' 0).trans (vertex_lift s 0).symm)
    ((vertex_lift s' 1).trans (vertex_lift s 1).symm)).comp (Images.lift_map_bijective
      (F := (Functor.curry.obj Q).flip.obj (op ⦋1⦌)) (m := (1 : ℕ)) s.obj s'.obj)

omit [HasEdgeFamilies Q] in
/-- The displayed functor of an edge is composition with it. -/
theorem nonempty_fib_iso {m : SegalGamma} (b : ∀ k, Simplices Q 0 k)
    (sc : ℂ → (one.obj (b (1 : ℕ)) ⟶ one.obj (b (1 : ℕ)))) {A B : Skeleton Q m (Fin 1)}
    (X : Skeleton Q m (Fin 2)) (hA : X.restrict (𝟙 m) (OrderHom.const (Fin 1) 0) = A)
    (hB : X.restrict (𝟙 m) (OrderHom.const (Fin 1) 1) = B)
    {F : A.represented b sc ⟶ B.represented b sc} {e : Displayed.mapEdge F ≅ X.represented b sc}
    (he : Displayed.IsVertical e.hom)
    {f : StringBicat.of ((Images.push (𝟙 m)).obj (A.pt 0)) ⟶
      StringBicat.of ((Images.push (𝟙 m)).obj (B.pt 0))}
    (hf : f.val = X.edge (Fin.zero_le 1)) :
    Nonempty (postcomp (StringBicat.of (b m)) f ⋙ B.homFunctor b sc 0 (𝟙 m) ≅
      A.homFunctor b sc 0 (𝟙 m) ⋙ Displayed.Map.fib F 0 (𝟙 m)) := by
  subst hA hB
  obtain ⟨_, _, _⟩ := f
  subst hf
  let π := (Displayed.edgePush F (𝟙 m)).ofIso e
  obtain ⟨κ⟩ := Displayed.nonempty_pushFunctor_iso he π
  obtain ⟨ι⟩ := X.nonempty_homFunctor_iso b sc π
  exact ⟨ι ≪≫ Functor.isoWhiskerLeft (X.homFunctor b sc 0 (𝟙 m)) κ⟩

include hb hC in
/-- Right exact displayed functors between 2-vector spaces are 1-morphisms. -/
theorem exists_edge_iso {A B : Skeleton Q (1 : ℕ) (Fin 1)}
    (F : Displayed.RexHom (A.represented b fun z => z • 𝟙 (𝟙 (b (1 : ℕ))))
      (B.represented b fun z => z • 𝟙 (𝟙 (b (1 : ℕ))))) :
    ∃ v : Simplices Q 1 (1 : ℕ), (vertex 0).obj v = A.pt 0 ∧ (vertex 1).obj v = B.pt 0 ∧
      ∀ X : Skeleton Q (1 : ℕ) (Fin 2), X.restrict (𝟙 _) (OrderHom.const (Fin 1) 0) = A →
        X.restrict (𝟙 _) (OrderHom.const (Fin 1) 1) = B → v = X.edge (Fin.zero_le 1) →
          ∃ (F' : Displayed.RexHom (A.represented b fun z => z • 𝟙 (𝟙 (b (1 : ℕ))))
            (B.represented b fun z => z • 𝟙 (𝟙 (b (1 : ℕ))))) (_ : F' ≅ F)
            (e : Displayed.mapEdge F'.map ≅ X.represented b fun z => z • 𝟙 (𝟙 (b (1 : ℕ)))),
              Displayed.IsVertical e.hom := by
  let sc : ℂ → (one.obj (b (1 : ℕ)) ⟶ one.obj (b (1 : ℕ))) := fun z => z • 𝟙 (𝟙 (b (1 : ℕ)))
  let EA := A.fibEquivalence b sc 0 (𝟙 _)
  let EB := B.fibEquivalence b sc 0 (𝟙 _)
  let G := EA.inverse ⋙ Displayed.Map.fib F.map 0 (𝟙 _) ⋙ EB.functor
  have hG : PreservesFiniteColimits G := by
    have := F.isRexMap.preservesFiniteColimits 0 (𝟙 _)
    have h := comp_preservesFiniteColimits (Displayed.Map.fib F.map 0 (𝟙 _)) EB.functor
    exact comp_preservesFiniteColimits _ _
  have hs (D : Skeleton Q (1 : ℕ) (Fin 1)) (u : b (1 : ℕ) ⟶ D.image 0 (𝟙 _)) (z : ℂ) :
      (D.fibEquivalence b sc 0 (𝟙 _)).inverse.map (scalar u z) =
        (D.represented b sc).scal ((D.fibEquivalence b sc 0 (𝟙 _)).inverse.obj u) z :=
    congrArg (D.fibEquivalence b sc 0 (𝟙 _)).inverse.map (StringBicat.scalar_eq u z)
  have hs' (w : (B.represented b sc).Fib 0 (𝟙 _)) (z : ℂ) :
      EB.functor.map ((B.represented b sc).scal w z : w ⟶ w) = scalar (EB.functor.obj w) z := by
    refine EB.inverse.map_injective ((EB.inv_fun_map w w _).trans (Eq.trans ?_ (hs B _ z).symm))
    refine (Category.assoc _ _ _).symm.trans ((Iso.comp_inv_eq (EB.unitIso.symm.app w)).2 ?_)
    exact (B.scal_comp b sc (EB.unitInv.app w) z).symm
  obtain ⟨⟨v, s₀, s₁⟩, ⟨ψ⟩⟩ := hC.exists_postcomp_iso G fun u z => by
    refine Eq.trans ?_ (hs' _ z)
    refine congrArg EB.functor.map (Eq.trans ?_ (F.isRexMap.map_scal _ z))
    exact congrArg F.map.map (hs A u z)
  refine ⟨v, s₀, s₁, fun X hA hB hX => ?_⟩
  obtain ⟨F', hF', e', he'⟩ := (Skeleton.isRexEdge_represented hb hC X).exists_mapEdge
    (V := A.represented b sc) (V' := B.represented b sc)
    ((X.represented_restrict b sc _ _).symm.trans (congrArg (fun D => D.represented b sc) hA))
    ((X.represented_restrict b sc _ _).symm.trans (congrArg (fun D => D.represented b sc) hB))
  obtain ⟨κ⟩ := nonempty_fib_iso b sc X hA hB he' (f := ⟨v, s₀, s₁⟩) hX
  let ι : EA.inverse ⋙ Displayed.Map.fib F' 0 (𝟙 _) ≅
      EA.inverse ⋙ Displayed.Map.fib F.map 0 (𝟙 _) :=
    κ.symm ≪≫ Functor.isoWhiskerRight ψ EB.inverse ≪≫
      Functor.isoWhiskerLeft (EA.inverse ⋙ Displayed.Map.fib F.map 0 (𝟙 _)) EB.unitIso.symm
  have key (r : @Quiver.Hom SegalGamma _ (1 : ℕ) (1 : ℕ)) (hr : r = 𝟙 _) :
      Nonempty (Displayed.Map.fib F' 0 r ≅ Displayed.Map.fib F.map 0 r) := by
    subst hr
    exact ⟨Functor.isoWhiskerRight EA.unitIso (Displayed.Map.fib F' 0 (𝟙 _)) ≪≫
      Functor.isoWhiskerLeft EA.functor ι ≪≫
        Functor.isoWhiskerRight EA.unitIso.symm (Displayed.Map.fib F.map 0 (𝟙 _))⟩
  obtain ⟨ε⟩ := (Skeleton.isRexFamily_represented hb hC A).nonempty_iso
    (Skeleton.isRexFamily_represented hb hC B) (F := ⟨F', hF'⟩) (G := F) fun j =>
      (key _ (Displayed.segalMorphism_one j)).some
  exact ⟨⟨F', hF'⟩, ε, e', he'⟩

/-- Strings with isomorphic displayed categories are isomorphic. -/
theorem nonempty_edgeString_iso {x y : RexPoint (1 : ℕ)} (F : Displayed.RexHom x.val y.val)
    (X : Skeleton Q (1 : ℕ) (Fin 2))
    (e : Displayed.mapEdge F.map ≅ X.represented b fun z => z • 𝟙 (𝟙 (b (1 : ℕ))))
    (he : Displayed.IsVertical e.hom) :
    Nonempty (((edgeString x y).obj F).obj ≅ (Skeleton.cellFunctor rexEdge.toCondition b _
      (Skeleton.prop_represented hb hC)).obj X) :=
  ⟨Condition.cellIso e he⟩

/-- Right exact functors between 2-vector spaces are 1-morphisms. -/
theorem exists_rexCell_iso (x y : Q.obj ((1 : ℕ), op ⦋0⦌))
    (e : Strings (C := column rexDiagram (1 : ℕ)) ![(rexCell hb hC ((1 : ℕ), op ⦋0⦌)).obj x,
      (rexCell hb hC ((1 : ℕ), op ⦋0⦌)).obj y]) :
    ∃ s : Strings (C := (Functor.curry.obj Q).obj (1 : ℕ)) ![x, y],
      Nonempty ((rexCell hb hC ((1 : ℕ), op ⦋1⦌)).obj s.obj ≅ e.obj) := by
  let px : RexPoint (1 : ℕ) := (rexCell hb hC ((1 : ℕ), op ⦋0⦌)).obj x
  let py : RexPoint (1 : ℕ) := (rexCell hb hC ((1 : ℕ), op ⦋0⦌)).obj y
  let L := Images.lift (1 : ℕ) ((Functor.curry.obj Q).flip.obj (op ⦋0⦌))
  have := isEquivalence_edgeString px py
  obtain ⟨v, s₀, s₁, hv⟩ := exists_edge_iso hb hC (A := Skeleton.ofString (L.obj x))
    (B := Skeleton.ofString (L.obj y)) ((edgeString px py).objPreimage e)
  have hp (p : Simplices Q 0 (1 : ℕ)) : (vertex 0).obj p = p :=
    (Triangle.face_eq (Subsingleton.elim _ (𝟙 _)) p).trans (Functor.congr_obj (face_id 0) p)
  have h₀ := s₀.trans (hp _)
  have h₁ := s₁.trans (hp _)
  obtain ⟨F', ε, e', he'⟩ := hv (Skeleton.ofString v)
    ((Functor.congr_obj (Skeleton.stringFunctor_comp (𝟙 _) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0))
      v).symm.trans (congrArg Skeleton.ofString h₀))
    ((Functor.congr_obj (Skeleton.stringFunctor_comp (𝟙 _) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1))
      v).symm.trans (congrArg Skeleton.ofString h₁))
    ((Triangle.face_eq (SimplexCategory.Hom.ext_one_left _ (𝟙 _)) v).trans
      (Functor.congr_obj (face_id 1) v)).symm
  obtain ⟨i₂⟩ := nonempty_edgeString_iso hb hC (x := px) (y := py) F' (Skeleton.ofString v) e' he'
  have he (p : Q.obj ((1 : ℕ), op ⦋0⦌)) : (Images.eval _ _).obj (L.obj p) = p :=
    Functor.congr_obj (congrArg Cat.Hom.toFunctor
      (((Functor.curry.obj Q).flip.obj (op ⦋0⦌)).map_id (1 : ℕ))) p
  refine ⟨⟨(Images.eval _ _).obj v, Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩, ⟨?_⟩⟩
  · exact (congrArg (Images.eval _ _).obj h₀).trans (he x)
  · exact (congrArg (Images.eval _ _).obj h₁).trans (he y)
  · have i₁ : (rexCell hb hC ((1 : ℕ), op ⦋1⦌)).obj ((Images.eval _ _).obj v) =
        (Skeleton.cellFunctor rexEdge.toCondition b _ (Skeleton.prop_represented hb hC)).obj
          (Skeleton.ofString v) :=
      congrArg (Skeleton.stringFunctor Q (1 : ℕ) 1 ⋙ Skeleton.cellFunctor rexEdge.toCondition b _
        (Skeleton.prop_represented hb hC)).obj
          (Images.lift_eval (F := (Functor.curry.obj Q).flip.obj (op ⦋1⦌)) (m := (1 : ℕ)) v)
    exact eqToIso i₁ ≪≫ i₂.symm ≪≫ (ObjectProperty.ι _).mapIso
      ((edgeString px py).mapIso ε ≪≫ (edgeString px py).objObjPreimageIso e)

/-- When the strings over `⟨1⟩` are those of 2-vector spaces with the given unit, all strings are
strings of right exact functors, fully faithfully over `⟨1⟩`. -/
theorem exists_stringFunctors {Q : SegalGamma × SimplexCategoryᵒᵖ ⥤ Cat.{0, 0}} [IsStringGamma Q]
    (hQ : HasEdgeFamilies Q) (b : Simplices Q 0 (0 : ℕ)) {u : StringBicat Q (1 : ℕ)}
    (hu : (Images.push (SegalGamma.unitHom (1 : ℕ))).obj b = u) [Preadditive (u ⟶ u)]
    [Linear ℂ (u ⟶ u)] (h : IsTwoVect u) :
    ∃ J : ∀ p, Q.obj p ⥤ rexDiagram.obj p,
      (∀ {p p' : SegalGamma × SimplexCategoryᵒᵖ} (f : p ⟶ p'),
        (Q.map f).toFunctor ⋙ J p' = J p ⋙ (rexDiagram.map f).toFunctor) ∧
      (∀ {x y : Q.obj ((1 : ℕ), op ⦋0⦌)}
        (s s' : Strings (C := (Functor.curry.obj Q).obj (1 : ℕ)) ![x, y]),
        Function.Bijective fun u : s.obj ⟶ s'.obj => (J ((1 : ℕ), op ⦋1⦌)).map u) ∧
      ∀ (x y : Q.obj ((1 : ℕ), op ⦋0⦌)) (e : Strings (C := column rexDiagram (1 : ℕ))
          ![(J ((1 : ℕ), op ⦋0⦌)).obj x, (J ((1 : ℕ), op ⦋0⦌)).obj y]),
        ∃ s : Strings (C := (Functor.curry.obj Q).obj (1 : ℕ)) ![x, y],
          Nonempty ((J ((1 : ℕ), op ⦋1⦌)).obj s.obj ≅ e.obj) := by
  subst hu
  let b' (k : SegalGamma) : StringBicat Q k := (Images.push (SegalGamma.unitHom k)).obj b
  have hb {k l : SegalGamma} (g : k ⟶ l) : (Images.push g).obj (b' k) = b' l :=
    congrArg (fun r => (Images.push r).obj b)
      (SegalGamma.hom_zero_ext (SegalGamma.unitHom k ≫ g) (SegalGamma.unitHom l))
  exact ⟨rexCell (b := b') hb h, fun f => map_stringCell rexEdge.toCondition b' _
    (Skeleton.prop_represented hb h) f, bijective_rexCell hb h,
    exists_rexCell_iso hb h⟩

end FurtherProofs.CatC
