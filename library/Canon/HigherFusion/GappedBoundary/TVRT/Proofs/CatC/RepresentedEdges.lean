/-
Represented displayed categories of edges come from right exact linear functors.
-/
import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.CatC.Pushes
import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.CatC.RepresentedFamilies
import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.CatC.SwapReading

/-!
# Represented edges

Moving the objects of the displayed category that a string of 1-morphisms represents along an edge
is composition with this edge. Morphisms are linear for the action of the endomorphisms of the unit.

## Main results

* `FurtherProofs.CatC.Skeleton.scal_comp`: morphisms are linear.
* `FurtherProofs.CatC.Skeleton.nonempty_homFunctor_iso`: moving objects is composition.
-/

open CategoryTheory CategoryTheory.Limits HigherCat Simplicial Opposite

noncomputable section

namespace FurtherProofs.CatC

variable {Q : SegalGamma × SimplexCategoryᵒᵖ ⥤ Cat.{0, 0}} [IsStringGamma Q] {m k l : SegalGamma}

/-- The action of an endomorphism of the identity on a morphism. -/
abbrev actLeft {p : Simplices Q 0 m} {u : Simplices Q 1 m} (hu : (vertex 0).obj u = p)
    (s : one.obj p ⟶ one.obj p) : u ⟶ u :=
  (Triangle.left hu).map (Triangle.left hu) s (𝟙 u)

theorem map_actLeft {p : Simplices Q 0 m} {u f c : Simplices Q 1 m} (V : Triangle u f c)
    (hu : (vertex 0).obj u = p) (hc : (vertex 0).obj c = p) (s : one.obj p ⟶ one.obj p) :
    V.map V (actLeft hu s) (𝟙 f) = actLeft hc s := by
  rw [(IsTetra.start V hu hc).map_map (IsTetra.start V hu hc), Triangle.map_self]

theorem actLeft_comp {p : Simplices Q 0 m} {u w : Simplices Q 1 m} (hu : (vertex 0).obj u = p)
    (hw : (vertex 0).obj w = p) (s : one.obj p ⟶ one.obj p) (a : u ⟶ w) :
    actLeft hu s ≫ a = a ≫ actLeft hw s := by
  have h := Triangle.left_map_left hu hw a rfl
  rw [eqToHom_refl] at h
  rw [← h, Triangle.map_comp, Triangle.map_comp]
  simp

namespace Skeleton

variable {P : Type} [Preorder P] (x : Skeleton Q m P) (b : ∀ k, Simplices Q 0 k)
  (sc : ℂ → (one.obj (b (1 : ℕ)) ⟶ one.obj (b (1 : ℕ))))

/-- Morphisms are linear. -/
theorem scal_comp {i j : P} {h : i ≤ j} {r : m ⟶ (1 : ℕ)} {u : (x.represented b sc).Ob i r}
    {w : (x.represented b sc).Ob j r} (a : (x.represented b sc).Hom h (𝟙 _) u w) (z : ℂ) :
    ((x.represented b sc).comp ((x.represented b sc).scal u z) a :
      (x.represented b sc).Hom h (𝟙 _) u w) =
        (x.represented b sc).comp a ((x.represented b sc).scal w z) := by
  refine (ofMap_comp (g := 𝟙 _) (g' := 𝟙 _) (w := u) (z := w) (actLeft u.2.1 (sc z)) a).trans
    (Eq.trans ?_ (comp_ofMap (g := 𝟙 _) (g' := 𝟙 _) (u := u) (w := w) (z := w) a
      (actLeft w.2.1 (sc z))).symm)
  let V := compTriangle u.1 ((Images.push r).obj (x.edge h)) (x.vertex_eq_zero h u.2.2)
  have hc := V.vertex_long_zero.trans u.2.1
  exact (congrArg (· ≫ a) (map_actLeft V u.2.1 hc (sc z))).trans (actLeft_comp hc w.2.1 (sc z) a)

/-- The image of an edge as a 1-morphism. -/
def edgeHom {i j : P} (h : i ≤ j) (r : m ⟶ k) : StringBicat.of ((Images.push r).obj (x.pt i)) ⟶
    StringBicat.of ((Images.push r).obj (x.pt j)) :=
  ⟨(Images.push r).obj (x.edge h), congrArg (Images.push r).obj (x.vertex_zero h),
    congrArg (Images.push r).obj (x.vertex_one h)⟩

/-- Moving objects along an edge is composition with it. -/
theorem nonempty_homFunctor_iso {i j : P} {h : i ≤ j} {r : m ⟶ k}
    (F : (x.represented b sc).PushFunctor h r (𝟙 k)) :
    Nonempty (Bicategory.postcomp (StringBicat.of (b k)) (x.edgeHom h r) ⋙ x.homFunctor b sc j r ≅
      x.homFunctor b sc i r ⋙ F.functor) := by
  let S := x.homFunctor b sc i r
  let A := Bicategory.postcomp (StringBicat.of (b k)) (x.edgeHom h r) ⋙ x.homFunctor b sc j r
  obtain ⟨κ, -⟩ := Displayed.exists_iso_of_isCocart (h := h) (g := 𝟙 k) (S := S) (A := A)
    (B := S ⋙ F.functor)
    (a := fun u => 𝟙 (comp u.val ((Images.push r).obj (x.edge h)) (x.vertex_eq_zero h u.target)))
    (b := fun u => F.arrow _)
    (fun u {_} h₁ _ g' z => x.isCocart_of_isIso b sc _ (IsIso.id _) h₁ g' z)
    (fun u => F.isCocart _) (fun {u v} φ => by
      refine (ofMap_comp (g := 𝟙 k) (g' := 𝟙 k) (u := S.obj u) (w := S.obj v) (z := A.obj v) φ
        (𝟙 _)).trans (Eq.trans ?_ (comp_ofMap (h := h) (g := 𝟙 k) (g' := 𝟙 k) (u := S.obj u)
          (w := A.obj u) (z := A.obj v) (𝟙 _) ((Bicategory.postcomp _ (x.edgeHom h r)).map φ)).symm)
      exact (Category.comp_id _).trans (Category.id_comp _).symm)
    (fun {u v} φ => F.naturality _)
  exact ⟨κ⟩

/-- Moving objects over a map to `⟨1⟩` along an edge is right exact. -/
theorem preservesFiniteColimits_functor {i j : P} {h : i ≤ j} {r : m ⟶ k}
    (F : (x.represented b sc).PushFunctor h r (𝟙 k))
    [PreservesFiniteColimits (Bicategory.postcomp (StringBicat.of (b k)) (x.edgeHom h r))] :
    PreservesFiniteColimits F.functor := by
  obtain ⟨e⟩ := x.nonempty_homFunctor_iso b sc F
  let S := x.homFunctor b sc i r
  have h₁ := @preservesFiniteColimits_of_natIso _ _ _ _ _ _ e (comp_preservesFiniteColimits _ _)
  have h₂ := @comp_preservesFiniteColimits _ _ _ _ _ _ S.inv (S ⋙ F.functor) _ h₁
  exact @preservesFiniteColimits_of_natIso _ _ _ _ _ _ ((Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight S.asEquivalence.counitIso F.functor ≪≫ F.functor.leftUnitor) h₂

theorem hasFiniteColimits_fib (i : P) (r : m ⟶ k)
    [HasFiniteColimits (StringBicat.of (b k) ⟶ StringBicat.of ((Images.push r).obj (x.pt i)))] :
    HasFiniteColimits ((x.represented b sc).Fib i r) :=
  ⟨fun _ _ _ => Adjunction.hasColimitsOfShape_of_equivalence (x.homFunctor b sc i r).inv⟩

end Skeleton

end FurtherProofs.CatC

end
