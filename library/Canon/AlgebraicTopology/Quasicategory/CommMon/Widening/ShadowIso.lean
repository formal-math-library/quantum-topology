import Canon.AlgebraicTopology.Quasicategory.CommMon
import Mathlib.AlgebraicTopology.SimplicialSet.HoFunctorMonoidal

/-!
# Isomorphic vertices of a functor complex have isomorphic shadows

For simplicial sets `K` and `X`, a vertex `F` of the functor complex `Fun(K, X)` has a shadow
`hK ⥤ hX`, the image of the map `homOfVertex F : K ⟶ X` under the homotopy category functor. Since
that functor is monoidal, evaluation gives a functor `hK × h(Fun(K, X)) ⥤ hX` whose restriction to
the object `F` is the shadow of `F` (`FunctorComplex.hoFunctor_map_homOfVertex`). Hence two
vertices that are isomorphic in the homotopy category of `Fun(K, X)` have naturally isomorphic
shadows (`FunctorComplex.shadowIso`).

Being a commutative monoid object passes along a natural isomorphism of shadows
(`FunctorComplex.isSegalCommMonoid_of_iso`); `CommMon/Sanity.lean` concludes that the commutative
monoid objects are closed under equivalence in `Fun(N(Fin_*), X)`.
-/

universe u

open CategoryTheory Limits Opposite MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Simplicial SSet Functor.LaxMonoidal Functor.Monoidal

noncomputable section

namespace CommMonSanity

namespace FunctorComplex

variable {K X Y : SSet.{u}}

/-- The evaluation functor `hK × h(Fun(K, X)) ⥤ hX`. -/
def evHo (K X : SSet.{u}) :
    hoFunctor.obj K ⊗ hoFunctor.obj ((ihom K).obj X) ⟶ hoFunctor.obj X :=
  μ hoFunctor K ((ihom K).obj X) ≫ hoFunctor.map ((ihom.ev K).app X)

/-- The shadow of a vertex `F` of `Fun(K, X)` is evaluation at the object `F`. -/
theorem hoFunctor_map_homOfVertex (F : ((ihom K).obj X) _⦋0⦌) :
    hoFunctor.map (homOfVertex F) =
      lift (𝟙 _) (hoFunctor.map (SSet.const F)) ≫ evHo K X := by
  rw [homOfVertex, uncurry_eq, ← Category.assoc, lift_whiskerLeft, yonedaEquiv_symm_zero,
    comp_const, Functor.map_comp, ← lift_μ_assoc, CategoryTheory.Functor.map_id, evHo]

theorem toFunctor_hoFunctor_map_homOfVertex (F : ((ihom K).obj X) _⦋0⦌) :
    (hoFunctor.map (homOfVertex F)).toFunctor =
      Functor.prod' (𝟭 _) (hoFunctor.map (SSet.const F)).toFunctor ⋙ (evHo K X).toFunctor :=
  congrArg Cat.Hom.toFunctor (hoFunctor_map_homOfVertex F)

theorem const_app_zero (F : Y _⦋0⦌) (k : K _⦋0⦌) :
    (SSet.const F : K ⟶ Y).app (op ⦋0⦌) k = F := by
  rw [const_app]
  change Y.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op F = F
  rw [show SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ from SimplexCategory.isTerminalZero.hom_ext _ _]
  simp

theorem hoFunctor_map_const_obj (F : Y _⦋0⦌) (d : hoFunctor.obj K) :
    (hoFunctor.map (SSet.const F : K ⟶ Y)).toFunctor.obj d = Truncated.HomotopyCategory.mk F := by
  obtain ⟨x, rfl⟩ := Truncated.HomotopyCategory.mk_surjective d
  exact congrArg (Truncated.HomotopyCategory.mk (V := (truncation 2).obj Y)) (const_app_zero F x)

/-- The constant functors from the homotopy category of the point at two isomorphic objects are
isomorphic. -/
def pointIso {F F' : Y _⦋0⦌}
    (e : (Truncated.HomotopyCategory.mk F : hoFunctor.obj Y) ≅ Truncated.HomotopyCategory.mk F') :
    (hoFunctor.map (SSet.const F : Δ[0] ⟶ Y)).toFunctor ≅
      (hoFunctor.map (SSet.const F' : Δ[0] ⟶ Y)).toFunctor :=
  NatIso.ofComponents (fun d => eqToIso (hoFunctor_map_const_obj F d) ≪≫ e ≪≫
      eqToIso (hoFunctor_map_const_obj F' d).symm) (by
    intro d d' g
    have : Unique (hoFunctor.obj (Δ[0] : SSet.{u})) :=
      inferInstanceAs (Unique ((truncation.{u} 2).obj Δ[0]).HomotopyCategory)
    have hd : IsDiscrete (hoFunctor.obj (Δ[0] : SSet.{u})) :=
      inferInstanceAs (IsDiscrete ((truncation.{u} 2).obj Δ[0]).HomotopyCategory)
    obtain rfl : d = d' := Subsingleton.elim _ _
    obtain rfl : g = 𝟙 d := (hd.subsingleton d d).elim _ _
    simp)

/-- A constant map factors through the point. -/
theorem hoFunctor_map_const (K : SSet.{u}) (F : Y _⦋0⦌) :
    hoFunctor.map (SSet.const F : K ⟶ Y) =
      hoFunctor.map (stdSimplex.isTerminalObj₀.from K) ≫ hoFunctor.map (SSet.const F) := by
  rw [← Functor.map_comp, comp_const]

/-- The constant functors `hK ⥤ hY` at two isomorphic objects are isomorphic. -/
def constIso (K : SSet.{u}) {F F' : Y _⦋0⦌}
    (e : (Truncated.HomotopyCategory.mk F : hoFunctor.obj Y) ≅ Truncated.HomotopyCategory.mk F') :
    (hoFunctor.map (SSet.const F : K ⟶ Y)).toFunctor ≅
      (hoFunctor.map (SSet.const F' : K ⟶ Y)).toFunctor :=
  eqToIso (congrArg Cat.Hom.toFunctor (hoFunctor_map_const K F)) ≪≫
    Functor.isoWhiskerLeft (hoFunctor.map (stdSimplex.isTerminalObj₀.from K)).toFunctor
      (pointIso e) ≪≫
    eqToIso (congrArg Cat.Hom.toFunctor (hoFunctor_map_const K F')).symm

/-- The shadows `hK ⥤ hX` of two vertices of `Fun(K, X)` that are isomorphic in its homotopy
category are isomorphic. -/
def shadowIso {F F' : ((ihom K).obj X) _⦋0⦌}
    (e : (Truncated.HomotopyCategory.mk F : hoFunctor.obj ((ihom K).obj X)) ≅
      Truncated.HomotopyCategory.mk F') :
    (hoFunctor.map (homOfVertex F)).toFunctor ≅ (hoFunctor.map (homOfVertex F')).toFunctor :=
  eqToIso (toFunctor_hoFunctor_map_homOfVertex F) ≪≫
    Functor.isoWhiskerRight (NatIso.ofComponents
      (fun c => Iso.prod (Iso.refl c) ((constIso K e).app c))
      (fun g => Prod.ext (by simp) ((constIso K e).hom.naturality g))) (evHo K X).toFunctor ≪≫
    eqToIso (toFunctor_hoFunctor_map_homOfVertex F').symm

/-- Being a commutative monoid object passes along a natural isomorphism of shadows
`Fin_* ⥤ hX`. -/
theorem isSegalCommMonoid_of_iso {M M' : nerve (AsSmall.{u} FinBasedSet.Skel) ⟶ X}
    (e : segalDiagram M ≅ segalDiagram M') (h : IsSegalCommMonoid M) : IsSegalCommMonoid M' := by
  intro n K
  obtain ⟨hl⟩ := h n K
  exact ⟨((IsLimit.mapConeEquiv (Functor.isoWhiskerRight e
    (hoFunctor.map (curry (snd K X))).toFunctor)
    (hl.ofIsoLimit (Functor.mapConeMapCone _))).ofIsoLimit (Functor.mapConeMapCone _).symm)⟩

end FunctorComplex

end CommMonSanity
