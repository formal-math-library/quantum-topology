import Canon.AlgebraicTopology.TQFT.TopologicalOrder.SymmetryAction
import Canon.AlgebraicTopology.LoopSpace.Basic

universe u v

open CategoryTheory

noncomputable section

namespace HomotopyGroup

variable {N : Type*} [DecidableEq N] [Nonempty N] {X : Type u} [TopologicalSpace X] {x : X}
  {Y : Type v} [TopologicalSpace Y] {y : Y}

/-- The pushforward `[p] ↦ [g ∘ p]` on Mathlib's cube-model homotopy groups along a based map
`g : (X, x) → (Y, y)`, a group homomorphism: post-composition commutes with concatenation of
generalized loops along a coordinate.

See more: Schommer-Pries, Dualizability in low-dimensional higher category theory, pdf p. 44.
Catalogue: qt-def-the-element-q-2-r-s. -/
def mapMonoidHom (g : C(X, Y)) (hg : g x = y) : HomotopyGroup N X x →* HomotopyGroup N Y y where
  toFun := Quotient.map
    (fun p => ⟨g.comp p.1, by
      intro t ht
      exact (congrArg g (GenLoop.boundary p t ht)).trans hg⟩)
    fun _ _ ⟨H⟩ => ⟨H.compContinuousMap g⟩
  map_one' := by
    rw [one_def, one_def]
    exact congrArg (Quotient.mk _) (GenLoop.ext _ _ fun _ => hg)
  map_mul' a b := by
    induction a using Quotient.inductionOn with | h p => ?_
    induction b using Quotient.inductionOn with | h q => ?_
    refine (congrArg (Quotient.map _ _)
      (mul_spec (i := Classical.arbitrary N) (p := p) (q := q))).trans ?_
    refine Eq.trans ?_ (mul_spec (i := Classical.arbitrary N)).symm
    refine congrArg (Quotient.mk _) (GenLoop.ext _ _ fun t => ?_)
    simp only [GenLoop.mk_apply, ContinuousMap.comp_apply, GenLoop.coe_coe, GenLoop.transAt,
      GenLoop.coe_copy]
    split_ifs <;> rfl

end HomotopyGroup

namespace SphereHomotopyClass

variable {n : ℕ} {X : Type u} [TopologicalSpace X] {x : X} {Y : Type v} [TopologicalSpace Y]
  {y : Y}

/-- The pushforward `g_* : πₙ(X, x) → πₙ(Y, y)`, `[α] ↦ [g ∘ α]`, along a based map
`g : (X, x) → (Y, y)` (sphere model).

See more: Schommer-Pries, Dualizability in low-dimensional higher category theory, pdf p. 44.
Catalogue: qt-def-the-element-q-2-r-s. -/
def map (g : C(X, Y)) (hg : g x = y) : SphereHomotopyClass n X x → SphereHomotopyClass n Y y :=
  Quotient.map (fun f => ⟨g.comp f.1, by rw [ContinuousMap.comp_apply, f.2, hg]⟩)
    fun _ _ ⟨H⟩ => ⟨H.compContinuousMap g⟩

/-- The pushforward commutes with the passage to Mathlib's cube model.

See more: Schommer-Pries, Dualizability in low-dimensional higher category theory, pdf p. 44.
Catalogue: qt-def-the-element-q-2-r-s. -/
theorem equivHomotopyGroup_map (g : C(X, Y)) (hg : g x = y)
    (α : SphereHomotopyClass (n + 1) X x) :
    equivHomotopyGroup (n + 1) Y y (map g hg α) =
      HomotopyGroup.mapMonoidHom g hg (equivHomotopyGroup (n + 1) X x α) := by
  induction α using Quotient.inductionOn with | h f => rfl

/-- The pushforward `g_* : πₙ₊₁(X, x) →* πₙ₊₁(Y, y)` as a group homomorphism (sphere model, the
group structure transported from Mathlib's cube model); it is `map g hg` (`mapHom_apply`).

See more: Schommer-Pries, Dualizability in low-dimensional higher category theory, pdf p. 44.
Catalogue: qt-def-the-element-q-2-r-s. -/
def mapHom (g : C(X, Y)) (hg : g x = y) :
    SphereHomotopyClass (n + 1) X x →* SphereHomotopyClass (n + 1) Y y :=
  (mulEquivHomotopyGroup n Y y).symm.toMonoidHom.comp
    ((HomotopyGroup.mapMonoidHom g hg).comp (mulEquivHomotopyGroup n X x).toMonoidHom)

/-- The homomorphism `mapHom g hg` is the pushforward `map g hg`.

See more: Schommer-Pries, Dualizability in low-dimensional higher category theory, pdf p. 44.
Catalogue: qt-def-the-element-q-2-r-s. -/
theorem mapHom_apply (g : C(X, Y)) (hg : g x = y) (α : SphereHomotopyClass (n + 1) X x) :
    mapHom g hg α = map g hg α := by
  apply (equivHomotopyGroup (n + 1) Y y).injective
  rw [equivHomotopyGroup_map]
  exact (equivHomotopyGroup (n + 1) Y y).apply_symm_apply _

end SphereHomotopyClass

namespace PointedTopCat

/-- The carrier bridge: morphisms `(X, x) ⟶ Ω(Z, z)` of based spaces (`PointedTopCat.loop`) are
the based maps `(X, x) → (LoopSpace Z z, Path.refl z)`; the carrier of `loop.obj (of Z z)` is
`Path z z`, Mathlib's `LoopSpace Z z`.

See more: Schommer-Pries, Dualizability in low-dimensional higher category theory, pdf p. 44.
Catalogue: qt-def-the-element-q-2-r-s. -/
def homLoopEquiv (X : Type u) [TopologicalSpace X] (x : X) (Z : Type u) [TopologicalSpace Z]
    (z : Z) :
    (of X x ⟶ loop.obj (of Z z)) ≃ {f : C(X, LoopSpace Z z) // f x = Path.refl z} where
  toFun φ := ⟨φ.right.hom, ConcreteCategory.congr_hom (Under.w φ) PUnit.unit⟩
  invFun f := Under.homMk (TopCat.ofHom f.1) (by ext ⟨⟩; exact f.2)
  left_inv _ := rfl
  right_inv _ := rfl

/-- `ℝP²`, lifted to the universe `u`, based at the image of `e₀`: the space whose reduced
suspension `ΣℝP² = S² ∪₂ e³` carries the `(S, R)`-part of an action.

See more: Schommer-Pries, Dualizability in low-dimensional higher category theory, pdf p. 44.
Catalogue: qt-def-the-element-q-2-r-s. -/
abbrev realProjectivePlane : PointedTopCat.{u} :=
  of (ULift.{u} (EuclideanRealProjectiveSpace 2))
    (ULift.up (EuclideanRealProjectiveSpace.proj 2 (sphereBasepoint 2)))

end PointedTopCat

namespace ContinuousMap

open PointedTopCat

variable {Z : Type u} [TopologicalSpace Z] {z : Z}

/-- The loop extension `Ω f̃ : ΩΣℝP² → Ω Z` of the `(S, R)`-part `f : ℝP² → Ω Z`: `Ω` applied to
the adjoint `f̃ : ΣℝP² → Z` of `f` under the suspension–loop adjunction `Σ ⊣ Ω`.

See more: Schommer-Pries, Dualizability in low-dimensional higher category theory, pdf p. 44.
Catalogue: qt-def-the-element-q-2-r-s. -/
def loopExtend (f : C(EuclideanRealProjectiveSpace 2, LoopSpace Z z))
    (hf : f (EuclideanRealProjectiveSpace.proj 2 (sphereBasepoint 2)) = Path.refl z) :
    C(LoopSpace (suspension.obj realProjectivePlane.{u}).right
      (suspension.obj realProjectivePlane.{u}).pt, LoopSpace Z z) :=
  (loop.map ((suspensionLoopAdjunction.homEquiv _ _).symm
    ((homLoopEquiv _ _ Z z).symm ⟨f.comp ⟨ULift.down, continuous_uliftDown⟩, hf⟩))).right.hom

/-- `Ω f̃` is based: it sends the constant loop to the constant loop.

See more: Schommer-Pries, Dualizability in low-dimensional higher category theory, pdf p. 44.
Catalogue: qt-def-the-element-q-2-r-s. -/
theorem loopExtend_refl (f : C(EuclideanRealProjectiveSpace 2, LoopSpace Z z))
    (hf : f (EuclideanRealProjectiveSpace.proj 2 (sphereBasepoint 2)) = Path.refl z) :
    loopExtend f hf (Path.refl _) = Path.refl z :=
  ConcreteCategory.congr_hom (Under.w (loop.map ((suspensionLoopAdjunction.homEquiv _ _).symm
    ((homLoopEquiv _ _ Z z).symm ⟨f.comp ⟨ULift.down, continuous_uliftDown⟩, hf⟩)))) PUnit.unit

/-- The triangle identity: `Ω f̃ ∘ u = f` on `ℝP²`, `u : ℝP² → ΩΣℝP²` the unit of `Σ ⊣ Ω`.

See more: Schommer-Pries, Dualizability in low-dimensional higher category theory, pdf p. 44.
Catalogue: qt-def-the-element-q-2-r-s. -/
theorem loopExtend_unit (f : C(EuclideanRealProjectiveSpace 2, LoopSpace Z z))
    (hf : f (EuclideanRealProjectiveSpace.proj 2 (sphereBasepoint 2)) = Path.refl z)
    (w : EuclideanRealProjectiveSpace 2) :
    loopExtend f hf
      ((suspensionLoopAdjunction.unit.app realProjectivePlane.{u}).right.hom (ULift.up w)) =
      f w := by
  have h := (suspensionLoopAdjunction.homEquiv_unit
    (f := (suspensionLoopAdjunction.homEquiv _ _).symm
      ((homLoopEquiv _ _ Z z).symm ⟨f.comp ⟨ULift.down, continuous_uliftDown⟩, hf⟩))).symm
  rw [Equiv.apply_symm_apply] at h
  exact ConcreteCategory.congr_hom (congrArg CommaMorphism.right h) (ULift.up w)

/-- The image of `π₃(ΩΣℝP²) ≅ π₄(ΣℝP²)` in `π₃(Ω Z, refl)` under `(Ω f̃)_*`, for the `(S, R)`-part
`f : ℝP² → Ω Z` of an action: the subgroup that `ηq/2(R, S)` generates (`zpowers_etaQHalf`).
See more: Schommer-Pries, Dualizability in low-dimensional higher category theory, pdf p. 44.
Catalogue: qt-def-the-element-q-2-r-s. -/
def etaQHalfSubgroup (f : C(EuclideanRealProjectiveSpace 2, LoopSpace Z z))
    (hf : f (EuclideanRealProjectiveSpace.proj 2 (sphereBasepoint 2)) = Path.refl z) :
    Subgroup (SphereHomotopyClass 3 (LoopSpace Z z) (Path.refl z)) :=
  Subgroup.map (SphereHomotopyClass.mapHom (n := 2) (loopExtend f hf) (loopExtend_refl f hf)) ⊤

/-- The generators `φ` of `π₃(ΩΣℝP²) ≅ π₄(ΣℝP²)`: the source states that this group is cyclic of
order four and that the attaching map of the `5`-cell is a generator, neither of which is proved
here.

See more: Schommer-Pries, Dualizability in low-dimensional higher category theory, pdf p. 44.
Catalogue: qt-def-the-element-q-2-r-s. -/
abbrev AttachingClass : Type u :=
  { φ : SphereHomotopyClass 3 (LoopSpace (suspension.obj realProjectivePlane.{u}).right
      (suspension.obj realProjectivePlane.{u}).pt) (Path.refl _) // ∀ α, α ∈ Subgroup.zpowers φ }

/-- `ηq/2(R, S) ∈ π₃(Ω Z, refl)` for the `(S, R)`-part `f : ℝP² → Ω Z` of an action, `Ω Z` a loop
space (the source's `Aut₀(C) = Ω BAut₀(C)`, pointed at `Id`): the image under `(Ω f̃)_*` of the
generator `φ` of `π₃(ΩΣℝP²)`. Another generator may give another element, but one that vanishes
in the same cases (`etaQHalf_eq_one_iff`).
See more: Schommer-Pries, Dualizability in low-dimensional higher category theory, p. 44, prose.
Catalogue: qt-def-the-element-q-2-r-s. -/
def etaQHalf (φ : AttachingClass.{u}) (f : C(EuclideanRealProjectiveSpace 2, LoopSpace Z z))
    (hf : f (EuclideanRealProjectiveSpace.proj 2 (sphereBasepoint 2)) = Path.refl z) :
    SphereHomotopyClass 3 (LoopSpace Z z) (Path.refl z) :=
  SphereHomotopyClass.mapHom (n := 2) (loopExtend f hf) (loopExtend_refl f hf) φ.1

/-- `ηq/2(R, S)` generates `etaQHalfSubgroup`. -/
theorem zpowers_etaQHalf (φ : AttachingClass.{u})
    (f : C(EuclideanRealProjectiveSpace 2, LoopSpace Z z))
    (hf : f (EuclideanRealProjectiveSpace.proj 2 (sphereBasepoint 2)) = Path.refl z) :
    Subgroup.zpowers (etaQHalf φ f hf) = etaQHalfSubgroup f hf := by
  have h : Subgroup.zpowers φ.1 = ⊤ := eq_top_iff.2 fun α _ => φ.2 α
  rw [etaQHalf, ← MonoidHom.map_zpowers, h, etaQHalfSubgroup]

/-- Whether `ηq/2(R, S) = 0` does not depend on the generator. -/
theorem etaQHalf_eq_one_iff (φ : AttachingClass.{u})
    (f : C(EuclideanRealProjectiveSpace 2, LoopSpace Z z))
    (hf : f (EuclideanRealProjectiveSpace.proj 2 (sphereBasepoint 2)) = Path.refl z) :
    etaQHalf φ f hf = 1 ↔ etaQHalfSubgroup f hf = ⊥ := by
  rw [← zpowers_etaQHalf φ, Subgroup.zpowers_eq_bot]

end ContinuousMap
