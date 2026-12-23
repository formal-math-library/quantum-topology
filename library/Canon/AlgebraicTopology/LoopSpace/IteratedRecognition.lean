import Canon.AlgebraicTopology.LoopSpace.Basic
import Canon.AlgebraicTopology.Operad.Augmentation
import Canon.AlgebraicTopology.Operad.LittleCubes
import Canon.AlgebraicTopology.SimplicialSpace.GeometricRealization
import Canon.CategoryTheory.Monoidal.Cartesian.Grp
import Mathlib.Algebra.Category.MonCat.Colimits

universe u

open CategoryTheory Limits

namespace Operad

/-- May's `𝒟ₙ = 𝒞 × 𝒞ₙ`, the product of an operad `𝒞` (an `E∞` operad in May) with the little
`n`-cubes operad; `αₙ = prodSnd : 𝒟ₙ → 𝒞ₙ` is the projection.
See more: May, The Geometry of Iterated Loop Spaces, §14, unnumbered, prose preceding Lemma 14.1.
Catalogue: ht-con-the-operads-d-n-and-d-c-m-used-in-the-recognition-principle. -/
def prodLittleCubes (C : Operad.{0}) (n : ℕ) : Operad.{0} := C.prod (littleCubes n)

/-- May's `𝒟_∞ = 𝒞 × 𝒞_∞`.
See more: May, The Geometry of Iterated Loop Spaces, §14, unnumbered, prose preceding Lemma 14.1.
Catalogue: ht-con-the-operads-d-n-and-d-c-m-used-in-the-recognition-principle. -/
def prodLittleCubesInfty (C : Operad.{0}) : Operad.{0} := C.prod littleCubesInfty

/-- The inclusion `𝒟ₙ → 𝒟ₙ₊₁`, `1 × uₙ`, induced by the inclusions of Definition 4.1(e).
See more: May, The Geometry of Iterated Loop Spaces, §14, unnumbered, prose preceding Lemma 14.1.
Catalogue: ht-con-the-operads-d-n-and-d-c-m-used-in-the-recognition-principle. -/
def prodLittleCubesStabilize (C : Operad.{0}) (n : ℕ) :
    (C.prodLittleCubes n).Hom (C.prodLittleCubes (n + 1)) where
  app j := (ContinuousMap.id (C.ops j)).prodMap ((littleCubesStabilize n).app j)
  map_one := Prod.ext rfl (littleCubesStabilize n).map_one
  map_relabel e c := Prod.ext rfl ((littleCubesStabilize n).map_relabel e c.2)
  map_comp js c d := Prod.ext rfl ((littleCubesStabilize n).map_comp js c.2 fun i ↦ (d i).2)

/-- The inclusion `𝒟ₙ → 𝒟_∞`, `1 × ιₙ`.
See more: May, The Geometry of Iterated Loop Spaces, §14, unnumbered, prose preceding Lemma 14.1.
Catalogue: ht-con-the-operads-d-n-and-d-c-m-used-in-the-recognition-principle. -/
def prodLittleCubesInftyIncl (C : Operad.{0}) (n : ℕ) :
    (C.prodLittleCubes n).Hom C.prodLittleCubesInfty where
  app j := (ContinuousMap.id (C.ops j)).prodMap ((littleCubesInftyIncl n).app j)
  map_one := Prod.ext rfl (littleCubesInftyIncl n).map_one
  map_relabel e c := Prod.ext rfl ((littleCubesInftyIncl n).map_relabel e c.2)
  map_comp js c d := Prod.ext rfl ((littleCubesInftyIncl n).map_comp js c.2 fun i ↦ (d i).2)

end Operad

namespace PointedTopCat

/-- The `0`-sphere `S⁰ = {false, true}` (discrete), based at `false`.
See more: May, The Geometry of Iterated Loop Spaces, §8, unnumbered, p. 73 prose.
Catalogue: ht-con-the-monoid-f-n-of-self-maps-of-s-n-and-its-stable-colimit-f. -/
def sphereZero : PointedTopCat.{u} := of (ULift.{u} Bool) ⟨false⟩

/-- The `n`-sphere `Sⁿ = ΣⁿS⁰` (iterated reduced suspension).
See more: May, The Geometry of Iterated Loop Spaces, §8, unnumbered, p. 73 prose.
Catalogue: ht-con-the-monoid-f-n-of-self-maps-of-s-n-and-its-stable-colimit-f. -/
def sphere (n : ℕ) : PointedTopCat.{u} := (iteratedSuspension n).obj sphereZero

/-- May's `F̃(n)`: the based maps `Sⁿ → Sⁿ`, a monoid under composition (`f * g = f ∘ g`), with
the compact-open topology.
See more: May, The Geometry of Iterated Loop Spaces, §8, unnumbered, p. 73 prose.
Catalogue: ht-con-the-monoid-f-n-of-self-maps-of-s-n-and-its-stable-colimit-f. -/
def SphereSelfMap (n : ℕ) : Type u := End (sphere.{u} n)

/-- The monoid structure of `F̃(n)`: composition of based maps, `f * g = f ∘ g` (`End Sⁿ`).
See more: May, The Geometry of Iterated Loop Spaces, §8, unnumbered, p. 73 prose.
Catalogue: ht-con-the-monoid-f-n-of-self-maps-of-s-n-and-its-stable-colimit-f. -/
instance (n : ℕ) : Monoid (SphereSelfMap.{u} n) := inferInstanceAs (Monoid (End _))

/-- The topology of `F̃(n)`: the compact-open topology, induced from `C(Sⁿ, Sⁿ)`.
See more: May, The Geometry of Iterated Loop Spaces, §8, unnumbered, p. 73 prose.
Catalogue: ht-con-the-monoid-f-n-of-self-maps-of-s-n-and-its-stable-colimit-f. -/
instance (n : ℕ) : TopologicalSpace (SphereSelfMap.{u} n) :=
  .induced (fun f : End (sphere.{u} n) ↦ f.right.hom) inferInstance

namespace SphereSelfMap

/-- May's `F(n) = F̃₁(n) ∪ F̃₋₁(n)`: the self-maps of degree `±1`, i.e. the based homotopy
equivalences (units of `End Sⁿ` in the based homotopy category).
See more: May, The Geometry of Iterated Loop Spaces, §8, unnumbered, p. 73 prose.
Catalogue: ht-con-the-monoid-f-n-of-self-maps-of-s-n-and-its-stable-colimit-f. -/
def homotopyEquivs (n : ℕ) : Submonoid (SphereSelfMap.{u} n) :=
  (IsUnit.submonoid _).comap ((Quotient.functor homotopic.{u}).mapEnd (sphere n))

/-- May's `SF(n) = F̃₁(n)`: the self-maps of degree `1`, i.e. based homotopic to the identity.
See more: May, The Geometry of Iterated Loop Spaces, §8, unnumbered, p. 73 prose.
Catalogue: ht-con-the-monoid-f-n-of-self-maps-of-s-n-and-its-stable-colimit-f. -/
def homotopicToId (n : ℕ) : Submonoid (SphereSelfMap.{u} n) :=
  (⊥ : Submonoid _).comap ((Quotient.functor homotopic.{u}).mapEnd (sphere n))

/-- The stabilization `S : F̃(n) → F̃(n + 1)`, `f ↦ Σf`, a homomorphism of monoids.
See more: May, The Geometry of Iterated Loop Spaces, §8, unnumbered, p. 73 prose.
Catalogue: ht-con-the-monoid-f-n-of-self-maps-of-s-n-and-its-stable-colimit-f. -/
def suspend (n : ℕ) : SphereSelfMap.{u} n →* SphereSelfMap.{u} (n + 1) :=
  suspension.mapEnd (sphere n)

end SphereSelfMap

/-- May's stable monoid `F̃ = colimₙ F̃(n)` along the stabilizations `S`, as a monoid; its
topology is `stableSphereSelfMap.instTopologicalSpace`.
See more: May, The Geometry of Iterated Loop Spaces, §8, unnumbered, p. 73 prose.
Catalogue: ht-con-the-monoid-f-n-of-self-maps-of-s-n-and-its-stable-colimit-f. -/
noncomputable def stableSphereSelfMap : MonCat.{u} :=
  colimit (Functor.ofSequence fun n ↦ MonCat.ofHom (SphereSelfMap.suspend.{u} n))

/-- The topology of `F̃ = colimₙ F̃(n)`: the colimit (final) topology of the colimit injections
`F̃(n) → F̃`, in which `F̃` is identified with `QS⁰` as a space.
See more: May, The Geometry of Iterated Loop Spaces, §8, unnumbered, p. 73 prose.
Catalogue: ht-con-the-monoid-f-n-of-self-maps-of-s-n-and-its-stable-colimit-f. -/
noncomputable instance stableSphereSelfMap.instTopologicalSpace :
    TopologicalSpace stableSphereSelfMap.{u} :=
  ⨆ n, .coinduced
    (colimit.ι (Functor.ofSequence fun n ↦ MonCat.ofHom (SphereSelfMap.suspend.{u} n)) n).hom
    (inferInstanceAs (TopologicalSpace (SphereSelfMap.{u} n)))

/-- Points of a based space `Y` are the based maps `S⁰ → Y`, `g ↦ g(true)`.
See more: May, The Geometry of Iterated Loop Spaces, §8, unnumbered, p. 73 prose.
Catalogue: ht-con-right-action-of-f-n-on-omega-n-x-by-composition-and-its-stab. -/
def sphereZeroHomEquiv (Y : PointedTopCat.{u}) : (sphereZero.{u} ⟶ Y) ≃ Y.right where
  toFun g := g.right.hom ⟨true⟩
  invFun y := Under.homMk (TopCat.ofHom ⟨fun b ↦ if b.down then y else Y.pt,
    continuous_of_discreteTopology⟩) (by ext ⟨⟩; rfl)
  left_inv g := by
    have hg : g.right.hom ⟨false⟩ = Y.pt := ConcreteCategory.congr_hom (Under.w g) PUnit.unit
    ext ⟨b⟩
    cases b
    exacts [hg.symm, rfl]
  right_inv _ := rfl

/-- May's identification of `ΩⁿX` with the based maps `Sⁿ → X`, via `Σⁿ ⊣ Ωⁿ`.
See more: May, The Geometry of Iterated Loop Spaces, §8, unnumbered, p. 73 prose.
Catalogue: ht-con-right-action-of-f-n-on-omega-n-x-by-composition-and-its-stab. -/
def iteratedLoopHomEquiv (n : ℕ) (X : PointedTopCat.{u}) :
    ((iteratedLoop n).obj X).right ≃ (sphere.{u} n ⟶ X) :=
  (sphereZeroHomEquiv _).symm.trans ((iteratedSuspensionLoopAdjunction n).homEquiv _ _).symm

/-- May's right action `cₙ : ΩⁿX × F̃(n) → ΩⁿX`, `cₙ(x, f) = x ∘ f`; `F(n)` acts by restriction.
See more: May, The Geometry of Iterated Loop Spaces, §8, unnumbered, p. 73 prose.
Catalogue: ht-con-right-action-of-f-n-on-omega-n-x-by-composition-and-its-stab. -/
instance iteratedLoopMulAction (n : ℕ) (X : PointedTopCat.{u}) :
    MulAction (SphereSelfMap.{u} n)ᵐᵒᵖ ((iteratedLoop n).obj X).right where
  smul f x := (iteratedLoopHomEquiv n X).symm
    ((show sphere n ⟶ sphere n from f.unop) ≫ iteratedLoopHomEquiv n X x)
  one_smul x := by
    change (iteratedLoopHomEquiv n X).symm (𝟙 _ ≫ _) = x
    rw [Category.id_comp, Equiv.symm_apply_apply]
  mul_smul f g x := by
    change (iteratedLoopHomEquiv n X).symm
      (((show sphere n ⟶ sphere n from f.unop) ≫ (show sphere n ⟶ sphere n from g.unop)) ≫ _) =
      (iteratedLoopHomEquiv n X).symm (_ ≫ (iteratedLoopHomEquiv n X)
        ((iteratedLoopHomEquiv n X).symm (_ ≫ _)))
    rw [Equiv.apply_symm_apply, Category.assoc]

end PointedTopCat

namespace Operad

open SimplicialObject

/-- The map `|D_*f| : |D_*A| → |D_*B|` induced by `f : A → B` (May's `D_*`, then realization).
See more: May, The Geometry of Iterated Loop Spaces, Construction 15.1.
Catalogue: ht-con-the-operad-q-built-from-an-operad-by-levelwise-realization-o. -/
noncomputable def realizedCechMap {A B : Type u} [TopologicalSpace A] [TopologicalSpace B]
    (f : C(A, B)) :
    C(geometricRealization.obj (cechNerveTerminalFromFunctor.obj (TopCat.of A)),
      geometricRealization.obj (cechNerveTerminalFromFunctor.obj (TopCat.of B))) :=
  (geometricRealization.map (cechNerveTerminalFromFunctor.map (TopCat.ofHom f))).hom

/-- May's `Q𝒞`, `Q𝒞(j) = |D_*𝒞(j)|`: an operad with homeomorphisms `Q𝒞(j) ≅ |D_*𝒞(j)|` under
which (c) `Σⱼ` acts by `|D_*σ|`, (b) the unit is the image of `|D_*(∗)| → |D_*𝒞(1)|`, `∗ ↦ 1`,
and (a) `γ` is `|D_*γ|` read through `|D_*(𝒞(k) × ∏ 𝒞(jᵢ))| → Q𝒞(k) × ∏ Q𝒞(jᵢ)`.
See more: May, The Geometry of Iterated Loop Spaces, Construction 15.1.
Catalogue: ht-con-the-operad-q-built-from-an-operad-by-levelwise-realization-o. -/
structure LevelwiseRealization (C : Operad.{u}) where
  /-- The operad `Q𝒞`. -/
  op : Operad.{u}
  /-- `Q𝒞(j) ≅ |D_*𝒞(j)|`. -/
  equiv : ∀ j, op.ops j ≃ₜ geometricRealization.obj (cechNerveTerminalFromFunctor.obj
    (TopCat.of (C.ops j)))
  equiv_relabel : ∀ {m n : ℕ} (e : Fin m ≃ Fin n) (c : op.ops m),
    equiv n (op.relabel e c) = realizedCechMap ⟨C.relabel e, C.continuous_relabel e⟩ (equiv m c)
  equiv_one : ∀ z, equiv 1 op.one = realizedCechMap (.const PUnit.{u + 1} C.one) z
  equiv_comp : ∀ {k : ℕ} (js : Fin k → ℕ) (z : geometricRealization.obj
      (cechNerveTerminalFromFunctor.obj (TopCat.of (C.ops k × ∀ i, C.ops (js i))))),
    equiv (∑ i, js i) (op.comp js ((equiv k).symm
        (realizedCechMap (ContinuousMap.fst : C(C.ops k × ∀ i, C.ops (js i), C.ops k)) z))
        fun i ↦ (equiv (js i)).symm (realizedCechMap
          (⟨fun p ↦ p.2 i, (continuous_apply i).comp continuous_snd⟩ :
            C(C.ops k × ∀ i, C.ops (js i), C.ops (js i))) z)) =
      realizedCechMap (⟨fun p ↦ C.comp js p.1 p.2, C.continuous_comp js⟩ :
        C(C.ops k × ∀ i, C.ops (js i), C.ops (∑ i, js i))) z

/-- Barratt's (the Barratt–Eccles) `E∞` operad `QΣ_∞`, `QΣ_∞(j) = |D_*Σⱼ|`: Construction 15.1
applied to the operad `Σ_∞ = associative` of symmetric groups.
See more: May, The Geometry of Iterated Loop Spaces, §15, unnumbered (specialization of Construction
15.1 to ℭ = Σ_∞).
Catalogue: ht-con-the-e-operad-q-and-the-induced-topological-monoid-structure. -/
abbrev BarrattEccles : Type 1 := associative.LevelwiseRealization

namespace BarrattEccles

/-- May's pairing `QΣ_∞(j) × QΣ_∞(k) → QΣ_∞(j + k)`, `(c, c') ↦ c ⊗ c' = γ(e₂; c, c')`, for a
point `e₂ ∈ QΣ_∞(2)` (any point: `QΣ_∞(2)` is contractible).
See more: May, The Geometry of Iterated Loop Spaces, §15, unnumbered (specialization of Construction
15.1 to ℭ = Σ_∞).
Catalogue: ht-con-the-e-operad-q-and-the-induced-topological-monoid-structure. -/
def pairing (Q : BarrattEccles) (e₂ : Q.op.ops 2) {j k : ℕ} (c : Q.op.ops j)
    (c' : Q.op.ops k) : Q.op.ops (∑ i, ![j, k] i) :=
  Q.op.comp ![j, k] e₂ (Fin.cons (α := fun i ↦ Q.op.ops (![j, k] i)) c
    (Fin.cons (α := fun i ↦ Q.op.ops (![j, k] i.succ)) c' finZeroElim))

end BarrattEccles

end Operad
