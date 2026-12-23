/-
The zero algebra on the 2-simplices of two morphisms of families of surfaces and a path.
-/
import Canon.Lemmas.FactorizationHomology.ZeroAlgebraEdge
import Canon.Lemmas.InfinityCat.CoherentFullCoCartesian
import Canon.InfinityCat.CoherentTriangle
import Canon.PrTensor.OperadTriangles

/-!
# The zero algebra on 2-simplices

* `CoherentNerve.triangle_constSimplex`: the 2-simplex of two maps and the constant homotopy is
  that of the chain of the two maps.
* `PrTensor.PrOp.triangle_zeroFam`: a 2-simplex of `PrOp k` with last vertex a family of copies
  of the zero category does not depend on its isomorphism.
* `FactorizationHomology.zeroAlgebra_app_triangle`: the value of the zero algebra on the
  2-simplex of two morphisms and a path.
-/

universe w v u

open CategoryTheory Simplicial SimplicialCategory Opposite InfinityCat

namespace CoherentNerve

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] {X Y Z : C}

/-- The map of a constant edge read along paths is the constant map. -/
theorem triangleMap_eq_constMap {J : Type v} [LinearOrder J] (x : J ⥤ C) {a b : J} (c : J)
    (hab : a ≤ b) (e : (sHom (x.obj a) (x.obj b)) _⦋1⦌)
    (he : e = constSimplex (x.map (homOfLE hab)) (op ⦋1⦌)) (i j : SimplicialThickening J) :
    triangleMap x c e i j = constMap x i j := by
  by_cases h : i.as ≤ a ∧ b ≤ j.as
  · ext d σ
    have hij : i.as ≤ j.as := SimplicialThickening.Path.le (σ.obj 0)
    have h1 : (indicatorMap c e i j).app d σ = constSimplex (x.map (homOfLE hab)) d := by
      rw [he]
      exact map_constSimplex _ _
    refine (triangleMap_app_of x c e h d σ).trans ?_
    unfold triangleApp
    rw [h1, sHomComp_constSimplex, sHomComp_constSimplex, ← x.map_comp, ← x.map_comp]
    rfl
  · exact triangleMap_of_not x c e h

/-- The 2-simplex of two maps and the constant homotopy is that of the chain of the two maps. -/
theorem triangle_constSimplex (f : X ⟶ Y) (g : Y ⟶ Z) {e : (sHom X Z) _⦋1⦌}
    (he' : e = constSimplex (f ≫ g) (op ⦋1⦌))
    (he : (sHom X Z).δ 0 e = homEquiv' X Z (f ≫ g)) :
    triangle f g e he = (ofNerve C).app (op ⦋2⦌) (ComposableArrows.mk₂ f g) :=
  EnrichedFunctor.ext _ (fun _ => rfl) fun i j => (Category.comp_id _).trans
    (triangleMap_eq_constMap (triangleChain f g) (a := ⟨0⟩) (b := ⟨2⟩) ⟨1⟩
      (show (⟨0⟩ : ULift.{v} (Fin 3)) ≤ ⟨2⟩ from Fin.zero_le (2 : Fin 3)) e he' i j)

end CoherentNerve

namespace PrTensor.PrOp

variable {k : Type w} [CommRing k]

/-- Two isomorphisms of morphisms to a family of copies of the zero category are equal. -/
theorem zeroFam_hom₂_subsingleton {X : PrOp.Fam.{w} k} {n : ℕ} {f g : X ⟶ zeroFam.{w} k n}
    (a b : f ⟶ g) : a = b :=
  Fam.hom₂_ext (NatTrans.ext (funext fun _ => funext fun _ => Subsingleton.elim _ _))

/-- A 2-simplex with last vertex a family of copies of the zero category is that of the chain
of its two maps. -/
theorem triangle_zeroFam {X Y Z : PrOp.Fam.{w} k} {n : ℕ} (hZ : Z = zeroFam k n)
    (f : X ⟶ Y) (g : Y ⟶ Z) {h : X ⟶ Z} (a : h ⟶ f ≫ g) :
    triangle f g a = (CoherentNerve.ofNerve (PrOp.Fam.{w} k)).app (op ⦋2⦌)
      (ComposableArrows.mk₂ f g) := by
  subst hZ
  obtain rfl : h = f ≫ g := zeroFam_hom_ext k (funext fun i => congrFun a.2 (some i))
  refine CoherentNerve.triangle_constSimplex f g ?_ _
  exact ComposableArrows.ext₁ rfl rfl (zeroFam_hom₂_subsingleton _ _)

end PrTensor.PrOp

namespace FactorizationHomology

open PrTensor PrTensor.PrOp.Fam

variable {k : Type w} [CommRing k]

/-- The zero algebra sends the 2-simplex of two morphisms of families of surfaces and a path to
the 2-simplex of any morphisms of families of copies of the zero category with the same index
maps. -/
theorem zeroAlgebra_app_triangle
    {X Y Z : OperadicNerve.Fam (Surface.forget.{w+1} false) (Surface.continuous_comp.{w+1} false)}
    (f : X ⟶ Y) (g : Y ⟶ Z) {h : X ⟶ Z} (γ : Path h (f ≫ g))
    {D₀ : Fin X.1 → Pr.{w, w, w+1} k} {D₁ : Fin Y.1 → Pr.{w, w, w+1} k}
    {D₂ : Fin Z.1 → Pr.{w, w, w+1} k} (hD₀ : ∀ i, D₀ i = PrCat.zero k)
    (hD₁ : ∀ i, D₁ i = PrCat.zero k) (hD₂ : ∀ i, D₂ i = PrCat.zero k)
    (f' : (PrOp.Fam.of D₀) ⟶ PrOp.Fam.of D₁) (g' : (PrOp.Fam.of D₁) ⟶ PrOp.Fam.of D₂)
    {h' : (PrOp.Fam.of D₀) ⟶ PrOp.Fam.of D₂} (a : h' ⟶ f' ≫ g')
    (hf : PrOp.Fam.Hom.index f' = OperadicNerve.Fam.Hom.index f)
    (hg : PrOp.Fam.Hom.index g' = OperadicNerve.Fam.Hom.index g) :
    (zeroAlgebra k false).app (op ⦋2⦌) (OperadicNerve.triangle f g γ) =
      PrOp.triangle f' g' a := by
  obtain rfl : D₀ = fun _ => PrCat.zero k := funext hD₀
  obtain rfl : D₁ = fun _ => PrCat.zero k := funext hD₁
  obtain rfl : D₂ = fun _ => PrCat.zero k := funext hD₂
  let F : ComposableArrows FinPtd.{w + 2} 2 :=
    (Mfld2Op.{w + 1} false).2.app (op ⦋2⦌) (OperadicNerve.triangle f g γ)
  have hF : F = ComposableArrows.mk₂ (X₀ := FinPtd.of X.1) (X₁ := FinPtd.of Y.1)
      (X₂ := FinPtd.of Z.1) (OperadicNerve.Fam.Hom.index f) (OperadicNerve.Fam.Hom.index g) :=
    CoherentNerve.eq_mk₂_of_δ_two_of_δ_zero _ _ F
      ((SSet.δ_naturality_apply _ 2 _).symm.trans
        ((congrArg _ (OperadicNerve.δ_two_triangle f g γ)).trans (OperadicNerve.proj_app_edge f)))
      ((SSet.δ_naturality_apply _ 0 _).symm.trans
        ((congrArg _ (OperadicNerve.δ_zero_triangle f g γ)).trans (OperadicNerve.proj_app_edge g)))
  change (CoherentNerve.ofNerve (PrOp.Fam.{w} k)).app (op ⦋2⦌) (F ⋙ PrOp.zeroFunctor k) = _
  rw [hF, PrOp.triangle_zeroFam rfl f' g' a]
  have e₁ : PrOp.zeroHom k (OperadicNerve.Fam.Hom.index f) = f' :=
    PrOp.zeroFam_hom_ext k hf.symm
  have e₂ : PrOp.zeroHom k (OperadicNerve.Fam.Hom.index g) = g' :=
    PrOp.zeroFam_hom_ext k hg.symm
  subst e₁ e₂
  exact congrArg ((CoherentNerve.ofNerve (PrOp.Fam.{w} k)).app (op ⦋2⦌))
    (ComposableArrows.ext₂ rfl rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
      ((Category.id_comp _).trans (Category.comp_id _)).symm)

end FactorizationHomology
