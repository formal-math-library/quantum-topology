import Canon.Lemmas.DerivedGeometry.Cotangent.Formal.Families
import Canon.Lemmas.DerivedGeometry.Cotangent.Formal.ZeroSection
import Canon.Lemmas.InfinityCat.SubcomplexGlue
import Canon.Lemmas.SSet.HomotopyEdge

/-!
# The zero derivation as an object under the triangle of a map

For a map `f : A ⟶ B` of animated algebras the square-zero triangle of `B` with the zero module is
constant at `B`, and `f` with two identities is an arrow to it from the triangle `A ⟶ B ⟶ B`.
The diagrams on the prism of families under that triangle consist of animated algebras.

## Main definitions and results

* `DerivedGeometry.Cotangent.zeroVertex`: this object under the triangle.
* `DerivedGeometry.Cotangent.exists_algebraFamily`: diagrams of families as diagrams of animated
  algebras.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial Opposite

noncomputable section

namespace DerivedGeometry.Cotangent

open Prism

variable {k : Type u} [CommRing k] (f : (animatedAlgebraMaps k) _⦋0⦌)

/-- The map to the interval of the prism that only takes the first vertex of the top row to `0`. -/
def cornerMap : prism.{u + 1} ⟶ Δ[1] :=
  InfinityCat.mapOfPair ⟨fun a => if a.1 = 0 ∧ a.2 = 0 then 0 else 1, by decide⟩

theorem row_zero_cornerMap : row.{u + 1} 0 ≫ cornerMap = SSet.stdSimplex.σ 1 := by
  refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun y => ?_)
  refine SSet.stdSimplex.ext _ _ fun i => ?_
  have key : ∀ a : Fin 3, (if a = 0 ∧ (0 : Fin 2) = 0 then (0 : Fin 2) else 1) =
      Fin.predAbove 1 a := by decide
  exact key _

theorem row_one_cornerMap :
    row.{u + 1} 1 ≫ cornerMap = SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1) := by
  refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun y => ?_)
  refine SSet.stdSimplex.ext _ _ fun i => ?_
  have key : ∀ a : Fin 3, (if a = 0 ∧ (1 : Fin 2) = 0 then (0 : Fin 2) else 1) = 1 := by decide
  exact key _

/-- The target of a map of animated algebras. -/
abbrev targetAlgebra : (animatedAlgebras k) _⦋0⦌ :=
  (SSet.homOfVertex f).app _ (SSet.stdSimplex.obj₀Equiv.symm 1)

theorem mapHom_eq : mapHom f = SSet.homOfVertex f ≫ animatedAlgebras.ι k := by
  rw [mapHom, SSet.homOfVertex, SSet.homOfVertex, ← SSet.yonedaEquiv_symm_comp,
    uncurry_natural_right, Category.assoc]

theorem const_one_mapHom {T : SSet.{u + 1}} :
    (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1) : T ⟶ Δ[1]) ≫ mapHom f =
      SSet.const ((animatedAlgebras.ι k).app _ (targetAlgebra f)) := by
  rw [mapHom_eq, ← Category.assoc, SSet.const_comp, SSet.const_comp]

/-- The triangle `B ⟶ B ⟶ B` under the triangle `A ⟶ B ⟶ B`, with the zero module. -/
def zeroVertex : (Δ[0] : SSet.{u + 1}) ⟶ trianglesUnder f :=
  ofPrism (SSet.const ((zeroSection k).app _ (targetAlgebra f)))
    (fst _ _ ≫ cornerMap ≫ mapHom f)
    (by rw [whiskerRight_fst_assoc, reassoc_of% row_zero_cornerMap, topTriangle])
    (by
      rw [whiskerRight_fst_assoc, reassoc_of% row_one_cornerMap, const_one_mapHom, SSet.comp_const,
        ← SSet.const_comp (X := Δ[0]) (targetAlgebra f) (zeroSection k), Category.assoc,
        zeroSection_squareZeroTriangle, uncurry_natural_left, uncurry_natural_left, uncurry_curry,
        ← SSet.const_comp (targetAlgebra f)]
      rfl)

theorem pairOf_zeroVertex :
    pairOf (zeroVertex f) = SSet.const ((zeroSection k).app _ (targetAlgebra f)) :=
  pairOf_ofPrism _ _ _ _

theorem prismFamily_zeroVertex :
    prismFamily (zeroVertex f) = fst _ _ ≫ cornerMap ≫ mapHom f :=
  prismFamily_ofPrism _ _ _ _

variable {f} {T : SSet.{u + 1}}

/-- The diagram of a family under the triangle consists of animated algebras. -/
theorem exists_algebraFamily (e : T ⟶ trianglesUnder f) :
    ∃ H : prism ⊗ T ⟶ animatedAlgebras k, H ≫ animatedAlgebras.ι k = prismFamily e := by
  have h : SSet.Subcomplex.range (prismFamily e) ≤ InfinityCat.fullSubcomplex _
      {F | IsProductPreservingAlgebra k (SSet.homOfVertex F)} := by
    refine InfinityCat.range_le_fullSubcomplex _ fun c => ?_
    obtain ⟨⟨i, r⟩, t⟩ := c
    obtain ⟨r, rfl⟩ := SSet.stdSimplex.obj₀Equiv.symm.surjective r
    obtain ⟨i, rfl⟩ := SSet.stdSimplex.obj₀Equiv.symm.surjective i
    have hc : ((SSet.stdSimplex.obj₀Equiv.symm i, SSet.stdSimplex.obj₀Equiv.symm r), t) =
        (row r ▷ T).app _ (SSet.stdSimplex.obj₀Equiv.symm i, t) :=
      Prod.ext (Prod.ext rfl (InfinityCat.const_app_vertex (X := Δ[2]) _
        (SSet.stdSimplex.obj₀Equiv.symm i)).symm) rfl
    refine (congrArg (fun c => (prismFamily e).app _ c ∈
      {F | IsProductPreservingAlgebra k (SSet.homOfVertex F)}) hc).mpr ?_
    show (row r ▷ T ≫ prismFamily e).app _ _ ∈ _
    obtain rfl | rfl : r = 0 ∨ r = 1 := (by decide : ∀ j : Fin 2, j = 0 ∨ j = 1) r
    · rw [row_zero_prismFamily, topTriangle, mapHom_eq]
      exact (InfinityCat.vertex_mem_fullSubcomplex_iff _).1
        ((fst _ _ ≫ SSet.stdSimplex.σ 1 ≫ SSet.homOfVertex f).app _
          ((SSet.stdSimplex.obj₀Equiv.symm i, t) : ((Δ[2] : SSet.{u + 1}) ⊗ T) _⦋0⦌)).2
    · rw [row_one_prismFamily]
      have e' : (uncurry (pairOf e ≫ squareZeroTriangle k)).app _
          ((SSet.stdSimplex.obj₀Equiv.symm i, t) : ((Δ[2] : SSet.{u + 1}) ⊗ T) _⦋0⦌) =
          (squareZeroTriangle k ≫ SSet.evalAt _ (SSet.stdSimplex.obj₀Equiv.symm i)).app _
            ((pairOf e).app _ t) := by
        rw [← NatTrans.comp_app_apply (pairOf e), ← Category.assoc, InfinityCat.comp_evalAt]
        exact congrArg _ (Prod.ext (InfinityCat.const_app_vertex _ _).symm rfl)
      rw [e']
      have hv : ∃ g : animatedModules k ⟶ animatedAlgebras k, squareZeroTriangle k ≫
          SSet.evalAt _ (SSet.stdSimplex.obj₀Equiv.symm i) = g ≫ animatedAlgebras.ι k := by
        obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 :=
          (by decide : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2) i
        · exact ⟨_, (squareZeroTriangle_vertex k 0).trans (toAlgebra_ι k).symm⟩
        · exact ⟨_, squareZeroTriangle_vertex_one k⟩
        · exact ⟨_, (squareZeroTriangle_vertex k 2).trans (toAlgebra_ι k).symm⟩
      obtain ⟨g, hg⟩ := hv
      rw [hg]
      exact (InfinityCat.vertex_mem_fullSubcomplex_iff _).1 (g.app _ ((pairOf e).app _ t)).2
  exact ⟨SSet.Subcomplex.lift _ h, SSet.Subcomplex.lift_ι _ _⟩

end DerivedGeometry.Cotangent
