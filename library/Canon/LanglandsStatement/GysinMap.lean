import Canon.ClassicalLanglands.DModule.PushforwardModule
import Canon.LanglandsStatement.TotalPushforward
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map

/-!
# The Gysin map of a class

Let `i : X ⟶ Y` be a morphism of smooth schemes whose direct image `i_*` of D-modules is exact, for
instance a closed immersion of codimension `c`. A class in `Ext^c(O_Y, i_*O_X)` carries `H^e(X, M)`
to `H^e(Y, i_*M)`, for a closed immersion and `M = O_X` the cohomology of `Y` with support in `X`: a
class is pushed forward and composed with it, the components of dimension `n` of `X` going to those
of dimension `n + c` of `Y`.

## Main definitions

* `LanglandsStatement.gysinMap`, `LanglandsStatement.totalGysinMap`: the map of a class.
* `LanglandsStatement.IsFundamentalClass`: the classes whose map is bijective.
-/

universe u v v' w w'

noncomputable section

open DirectSum

namespace CategoryTheory.Functor

variable {k : Type u} [CommRing k] {C : Type w} [Category.{v} C] {D : Type w'} [Category.{v'} D]
  {H : ℤ → C ⥤ ModuleCat.{u} k} {F : C ⥤ D} {H' : ℤ → D ⥤ ModuleCat.{u} k}

/-- The natural map of sums given by natural maps `H e ⟶ F ⋙ H' e`. -/
def integerSumMap (η : ∀ e, H e ⟶ F ⋙ H' e) : integerSum H ⟶ F ⋙ integerSum H' where
  app M := ModuleCat.ofHom (DirectSum.lmap fun e => ((η e).app M).hom)
  naturality M _ f := ModuleCat.hom_ext (LinearMap.ext fun (x : ⨁ e, (H e).obj M) =>
    DFinsupp.ext fun e =>
      LinearMap.congr_fun (congrArg ModuleCat.Hom.hom ((η e).naturality f)) (x e))

end CategoryTheory.Functor

namespace LanglandsStatement

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits AlgebraicGeometry DerivedGeometry
open ClassicalLanglands

attribute [local instance] SheafOfModules.hasExt

variable {k : Type u} [Field k] [CharZero k] {X Y : Over (Spec (CommRingCat.of k))}
  [Smooth X.hom] [Smooth Y.hom] {i : X ⟶ Y} [PreservesFiniteLimits (pushforwardDModule i)]
  [PreservesFiniteColimits (pushforwardDModule i)] {c : ℕ}
  (γ : Ext (structureModule Y) ((pushforwardDModule i).obj (structureModule X)) c)

/-- The part of a class in `Ext^c(O_Y, i_*O_X)` from the components of dimension `p` of `Y` to
those of dimension `n` of `X`. -/
def gysinClassPart (p n : ℕ) :
    Ext (structureModuleOfDim Y p) ((pushforwardDModule i).obj (structureModuleOfDim X n)) c :=
  (Ext.mk₀ (sectionsSupportedInι (structureModule Y) (dimensionLocus Y p))).comp
    (γ.comp (Ext.mk₀ ((pushforwardDModule i).map (structureModuleRetraction X n))) (add_zero c))
      (zero_add c)

/-- Pushforward followed by composition with a class, in integer degrees. -/
def gysinInDegree {O : SheafOfModules.{u} (differentialOperatorSheaf X)}
    {O' : SheafOfModules.{u} (differentialOperatorSheaf Y)}
    (g : Ext O' ((pushforwardDModule i).obj O) c) (a b : ℤ) (h : a + c = b)
    (M : SheafOfModules.{u} (differentialOperatorSheaf X)) :
    IntExt O M a →ₗ[k] IntExt O' ((pushforwardDModule i).obj M) b :=
  LinearMap.pi fun m =>
    if hm : c ≤ m.1 then
      g.precompOfLinear k ((pushforwardDModule i).obj M) (Nat.add_sub_of_le hm) ∘ₗ
        (pushforwardDModule i).mapExtLinearMap k O M (m.1 - c) ∘ₗ
          LinearMap.proj (⟨m.1 - c, by have := m.2; omega⟩ : { l : ℕ // (l : ℤ) = a })
    else 0

theorem gysinInDegree_postcomp {O : SheafOfModules.{u} (differentialOperatorSheaf X)}
    {O' : SheafOfModules.{u} (differentialOperatorSheaf Y)}
    (g : Ext O' ((pushforwardDModule i).obj O) c) (a b : ℤ) (h : a + c = b)
    {M N : SheafOfModules.{u} (differentialOperatorSheaf X)} (f : M ⟶ N) (x : IntExt O M a) :
    gysinInDegree g a b h N (IntExt.postcomp (k := k) O f a x) =
      IntExt.postcomp (k := k) O' ((pushforwardDModule i).map f) b (gysinInDegree g a b h M x) := by
  funext m
  simp only [gysinInDegree, IntExt.postcomp, LinearMap.pi_apply, LinearMap.coe_mk, AddHom.coe_mk]
  split_ifs with hm
  · simp only [Ext.precompOfLinear, Ext.bilinearCompOfLinear, LinearMap.comp_apply,
      LinearMap.proj_apply, LinearMap.coe_mk, AddHom.coe_mk, Functor.mapExtLinearMap_apply,
      Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀]
    exact (Ext.comp_assoc_of_third_deg_zero g _ (Ext.mk₀ ((pushforwardDModule i).map f))
      (Nat.add_sub_of_le hm)).symm
  · simp

/-- The component of the Gysin map at the components of dimension `p` of `Y`. -/
def gysinPart (e : ℤ) (p : ℕ) (M : SheafOfModules.{u} (differentialOperatorSheaf X)) :
    (∀ n : ℕ, IntExt (structureModuleOfDim X n) M ((n : ℤ) + e)) →ₗ[k]
      IntExt (structureModuleOfDim Y p) ((pushforwardDModule i).obj M) ((p : ℤ) + e) :=
  if hp : c ≤ p then
    gysinInDegree (gysinClassPart γ p (p - c)) (((p - c : ℕ) : ℤ) + e) ((p : ℤ) + e) (by omega) M
      ∘ₗ LinearMap.proj (p - c)
  else 0

theorem gysinPart_postcomp (e : ℤ) (p : ℕ)
    {M N : SheafOfModules.{u} (differentialOperatorSheaf X)} (f : M ⟶ N)
    (x : ∀ n : ℕ, IntExt (structureModuleOfDim X n) M ((n : ℤ) + e)) :
    gysinPart γ e p N (fun n => IntExt.postcomp (k := k) _ f _ (x n)) =
      IntExt.postcomp (k := k) _ ((pushforwardDModule i).map f) _ (gysinPart γ e p M x) := by
  unfold gysinPart
  split_ifs with hp
  · exact gysinInDegree_postcomp (gysinClassPart γ p (p - c)) _ _ (by omega) f (x (p - c))
  · simp

/-- The Gysin map `H^e(X, M) ⟶ H^e(Y, i_*M)` of a class in `Ext^c(O_Y, i_*O_X)`, for a morphism
`i : X ⟶ Y` with exact direct image: a class is pushed forward and composed with the given one, the
components of dimension `n` of `X` going to those of dimension `n + c` of `Y`.

Original citation: Hotta, Takeuchi, Tanisaki, D-modules, perverse sheaves, and representation theory.
See more: standard notion (Stacks Project, Tag 0G82)
Convention: the Gysin map of `i` is that of its fundamental class, into cohomology with supports, `H_X(Y)` for `M = O_X` (Milne, Lectures on Étale Cohomology, p. 144). `i` may be any morphism with exact direct image, and components of `X` whose codimension in `Y` is not `c` are sent to zero. -/
def gysinMap (e : ℤ) : pointPushforward X e ⟶ pushforwardDModule i ⋙ pointPushforward Y e where
  app M := ModuleCat.ofHom (LinearMap.pi fun p => gysinPart γ e p M)
  naturality _ _ f := ModuleCat.hom_ext (LinearMap.ext fun x => funext fun p =>
    gysinPart_postcomp γ e p f x)

/-- The Gysin map on the total pushforwards to the point, preserving degrees.

Original citation: Hotta, Takeuchi, Tanisaki, D-modules, perverse sheaves, and representation theory.
See more: standard notion (Stacks Project, Tag 0G82)
Convention: as for `gysinMap`, the Gysin map of `i` is that of its fundamental class, into cohomology with supports, `H_X(Y)` for `M = O_X`, and `i` may be any morphism with exact direct image. -/
def totalGysinMap : totalPointPushforward X ⟶ pushforwardDModule i ⋙ totalPointPushforward Y :=
  Functor.integerSumMap (gysinMap γ)

/-- A class in `Ext^c(O_Y, i_*O_X)` is fundamental when its Gysin map identifies the cohomology of
every module on `X` with that of its direct image: `(Y → pt)_* i_* ≅ (X → pt)_*`. For a closed
immersion of a nonempty `X` this forces its degree `c` to be the codimension.

Original citation: Hotta, Takeuchi, Tanisaki, D-modules, perverse sheaves, and representation theory.
See more: standard notion (Colliot-Thélène and Skorobogatov, The Brauer–Grothendieck group (31 Oct 2019 draft),
2.3.2)
Convention: for a closed immersion these are the non-zero multiples, on each component, of the usual fundamental class in `H_X^{2c}(Y) = Ext^c(O_Y, i_*O_X)`, characterised by its Gysin isomorphisms `H(X, M) ≅ H(Y, i_*M)`. As for `gysinMap`, `i` may be any morphism with exact direct image. -/
def IsFundamentalClass : Prop :=
  ∀ (e : ℤ) (M : SheafOfModules.{u} (differentialOperatorSheaf X)),
    Function.Bijective ((gysinMap γ e).app M)

end LanglandsStatement

end
