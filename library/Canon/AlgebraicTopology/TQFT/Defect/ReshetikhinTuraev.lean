import Canon.AlgebraicTopology.TQFT.Defect.Functor
import Canon.CategoryTheory.Monoidal.Fusion.Multiplicity
import Canon.Geometry.Manifold.Bordism.Cobordism

open Set Topology CategoryTheory MonoidalCategory Manifold
open scoped Manifold ContDiff

noncomputable section

universe u v w u'

/-- A `C`-marked surface: a closed oriented surface `Σ` with finitely many distinct marked points,
each labelled by an object of `C`, a sign `ε ∈ {±}` and a nonzero tangent vector.
See more: Carqueville–Meusburger–Schaumann, 3-dimensional defect TQFTs, §4.2, prose.
Catalogue: qt-def-c-marked-surface. -/
structure CMarkedSurface (C : Type u) where
  /-- The closed oriented surface `Σ`. -/
  surface : ClosedOrientedManifold.{0} 2
  /-- The index type of the marked points. -/
  Point : Type
  [fintypePoint : Fintype Point]
  /-- The marked point `pᵢ ∈ Σ`. -/
  point : Point → surface
  point_injective : Function.Injective point
  /-- The label `cᵢ ∈ C` of each marked point. -/
  label : Point → C
  /-- The sign `εᵢ` of each marked point (`1` for `+`). -/
  sign : Point → ℤˣ
  /-- The tangent vector at each marked point. -/
  tangent : ∀ p, TangentSpace (𝓡 2) (point p)
  tangent_ne_zero : ∀ p, tangent p ≠ 0

attribute [instance] CMarkedSurface.fintypePoint

namespace CMarkedSurface

variable {C : Type u}

/-- An equivalence `φ : Σ → Σ'`: a homeomorphism carrying the marked points bijectively onto the
marked points, preserving labels and signs.
See more: Carqueville–Meusburger–Schaumann, 3-dimensional defect TQFTs, §4.2, prose.
Catalogue: qt-def-c-marked-surface. -/
structure Equiv (S S' : CMarkedSurface C) where
  /-- The homeomorphism `φ`. -/
  toHomeomorph : S.surface ≃ₜ S'.surface
  /-- The induced bijection of marked points. -/
  pointEquiv : S.Point ≃ S'.Point
  map_point : ∀ p, toHomeomorph (S.point p) = S'.point (pointEquiv p)
  label_eq : ∀ p, S'.label (pointEquiv p) = S.label p
  sign_eq : ∀ p, S'.sign (pointEquiv p) = S.sign p

/-- `φ` preserves the tangent vectors up to a nonzero scalar: it is differentiable at each marked
point and `dφ(vₚ) = c vφ(p)` for some `c ≠ 0` (required for equivalences of standard spheres).
See more: Carqueville–Meusburger–Schaumann, 3-dimensional defect TQFTs, §4.2, prose.
Catalogue: qt-def-c-marked-surface. -/
def Equiv.PreservesTangents {S S' : CMarkedSurface C} (f : S.Equiv S') : Prop :=
  ∀ p, MDifferentiableAt (𝓡 2) (𝓡 2) f.toHomeomorph (S.point p) ∧ ∃ c : ℝ, c ≠ 0 ∧
    mfderiv (𝓡 2) (𝓡 2) f.toHomeomorph (S.point p) (S.tangent p) = c • S'.tangent (f.pointEquiv p)

/-- `φ` is an equivalence of `C`-marked spheres in the sense of the RT action: an
orientation-preserving diffeomorphism (smooth with smooth inverse, `dφ` carrying the orientation
of `Σ` to that of `Σ'`) preserving the tangent vectors up to a nonzero scalar.
See more: Carqueville–Meusburger–Schaumann, 3-dimensional defect TQFTs, §4.2, prose (p. 46);
  see also §4.4.
Catalogue: qt-def-c-marked-surface. -/
def Equiv.IsAdmissible {S S' : CMarkedSurface C} (f : S.Equiv S') : Prop :=
  ContMDiff (𝓡 2) (𝓡 2) ∞ f.toHomeomorph ∧ ContMDiff (𝓡 2) (𝓡 2) ∞ f.toHomeomorph.symm ∧
    S.surface.orientation.IsPreservedBy S'.surface.orientation f.toHomeomorph ∧
    f.PreservesTangents

/-- The `j`-th point of `S_t` (`m = |t|`): `pⱼ = (½, 1 - (j+1)/(m+1), 1)` on the top face of the
unit cube, projected radially from the centre `(½, ½, ½)` onto the unit sphere.
See more: Carqueville–Meusburger–Schaumann, 3-dimensional defect TQFTs, §4.2, eq. (4.2).
Catalogue: qt-con-standard-marked-sphere-st. -/
def standardSpherePoint (m : ℕ) (j : Fin m) : EuclideanSpace ℝ (Fin 3) :=
  let w : EuclideanSpace ℝ (Fin 3) :=
    WithLp.toLp 2 ![0, 1 / 2 - ((j : ℕ) + 1 : ℝ) / ((m : ℝ) + 1), 1 / 2]
  ‖w‖⁻¹ • w

/-- `S` is the standard marked sphere `S_t`: a smooth injective immersion `φ : Σ → ℝ³` onto `S²`,
orientation `det(φ x, dφ b₀, dφ b₁) > 0` (outward normal first), the marked points in order going to
`standardSpherePoint`, labelled `tⱼ = (cⱼ, εⱼ)`, with `dφ(vⱼ)` a positive multiple of the projected
`e_y`, i.e. of `e_y - ⟨e_y, pⱼ⟩ pⱼ`.
See more: Carqueville–Meusburger–Schaumann, 3-dimensional defect TQFTs, §4.2, eq. (4.2).
Catalogue: qt-con-standard-marked-sphere-st. -/
def IsStandardSphere (S : CMarkedSurface C) (t : List (C × ℤˣ)) : Prop :=
  ∃ (φ : S.surface → EuclideanSpace ℝ (Fin 3)) (e : S.Point ≃ Fin t.length),
    ContMDiff (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ φ ∧ Function.Injective φ ∧
    range φ = Metric.sphere 0 1 ∧
    (∀ x, Function.Injective (mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) φ x)) ∧
    (∀ x (b : Module.Basis (Fin 2) ℝ (TangentSpace (𝓡 2) x)),
      b.orientation = S.surface.orientation.toFun x ↔
        0 < (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det
          ![φ x, mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) φ x (b 0),
            mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) φ x (b 1)]) ∧
    ∀ p, φ (S.point p) = standardSpherePoint t.length (e p) ∧
      (S.label p, S.sign p) = t.get (e p) ∧ ∃ c : ℝ, 0 < c ∧
        mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) φ (S.point p) (S.tangent p) =
          c • (EuclideanSpace.single 1 1 - inner ℝ (EuclideanSpace.single 1 (1 : ℝ))
            (standardSpherePoint t.length (e p)) • standardSpherePoint t.length (e p))

/-- A presentation of `S` as a standard marked sphere: a tuple `t`, a standard sphere `S_t` and an
admissible equivalence `S_t → S` (an equivalence of `C`-marked spheres).
See more: Carqueville–Meusburger–Schaumann, 3-dimensional defect TQFTs, §4.2, prose
  (after eq. (4.2)).
Catalogue: qt-con-reshetikhin-turaev-state-space-of-a-c-marked-sphere. -/
structure StandardPresentation (S : CMarkedSurface C) where
  /-- The tuple `t`. -/
  tuple : List (C × ℤˣ)
  /-- The standard sphere `S_t`. -/
  sphere : CMarkedSurface C
  isStandard : sphere.IsStandardSphere tuple
  /-- The equivalence `S_t → S`. -/
  equiv : sphere.Equiv S
  equiv_isAdmissible : equiv.IsAdmissible

end CMarkedSurface

/-- `c_t = c₁^{ε₁} ⊗ ⋯ ⊗ c_m^{ε_m}` (bracketed to the right, `c_∅ = 𝟙`), `c⁺ = c`, `c⁻ = cᘁ`.
See more: Carqueville–Meusburger–Schaumann, 3-dimensional defect TQFTs, §4.2, prose
  (after eq. (4.2)).
Catalogue: qt-con-reshetikhin-turaev-state-space-of-a-c-marked-sphere. -/
def CategoryTheory.MonoidalCategory.tupleObject {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [RightRigidCategory C] (t : List (C × ℤˣ)) : C :=
  tensorList (t.map fun x => if x.2 = 1 then x.1 else x.1ᘁ)

namespace ReshetikhinTuraev

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [RightRigidCategory C] [Preadditive C] [Linear k C]

/-- `F(S_t) = Hom_C(𝟙, c_t)`, the RT state space of the standard marked sphere.
See more: Carqueville–Meusburger–Schaumann, 3-dimensional defect TQFTs, §4.2, prose
  (after eq. (4.2)).
Catalogue: qt-con-reshetikhin-turaev-state-space-of-a-c-marked-sphere. -/
def standardStateSpace (t : List (C × ℤˣ)) : ModuleCat.{v} k :=
  ModuleCat.of k (𝟙_ C ⟶ tupleObject t)

/-- The RT construction on equivalences of standard marked spheres: `F(f) : F(S_t) ≅ F(S_t')` for
every admissible `f` (an orientation-preserving diffeomorphism preserving the marked points and
the tangent vectors up to a scalar), functorial (a parameter: the library has no RT functor for
modular categories).
See more: Carqueville–Meusburger–Schaumann, 3-dimensional defect TQFTs, §4.2, prose
  (after eq. (4.2)).
Catalogue: qt-con-reshetikhin-turaev-state-space-of-a-c-marked-sphere. -/
structure StandardSphereFunctor where
  /-- `F(f)`. -/
  map : ∀ {t t' : List (C × ℤˣ)} {S S' : CMarkedSurface C}, S.IsStandardSphere t →
    S'.IsStandardSphere t' → ∀ f : S.Equiv S', f.IsAdmissible →
      standardStateSpace k t ≃ₗ[k] standardStateSpace k t'
  map_id : ∀ {t} {S : CMarkedSurface C} (h : S.IsStandardSphere t) (f : S.Equiv S) (hf),
    (∀ x, f.toHomeomorph x = x) → map h h f hf = LinearEquiv.refl k _
  map_comp : ∀ {t t' t''} {S S' S'' : CMarkedSurface C} (h : S.IsStandardSphere t)
    (h' : S'.IsStandardSphere t') (h'' : S''.IsStandardSphere t'') (f : S.Equiv S')
    (g : S'.Equiv S'') (fg : S.Equiv S'') (hf hg hfg),
    (∀ x, fg.toHomeomorph x = g.toHomeomorph (f.toHomeomorph x)) →
      map h h'' fg hfg = (map h h' f hf).trans (map h' h'' g hg)

/-- The RT state space of a `C`-marked sphere `S`: the projective limit, over presentations
`S_t → S`, of the `F(S_t)`, i.e. the families `(x_P)` with `F(g) x_P = x_Q` whenever the
admissible `g : S_t → S_t'` commutes with the presentations.
See more: Carqueville–Meusburger–Schaumann, 3-dimensional defect TQFTs, §4.2, prose
  (after eq. (4.2)).
Catalogue: qt-con-reshetikhin-turaev-state-space-of-a-c-marked-sphere. -/
def sphereStateSpace (F : StandardSphereFunctor k (C := C)) (S : CMarkedSurface C) :
    Submodule k (∀ P : S.StandardPresentation, standardStateSpace k P.tuple) where
  carrier := {x | ∀ (P Q : S.StandardPresentation) (g : P.sphere.Equiv Q.sphere)
    (hg : g.IsAdmissible), (∀ y, Q.equiv.toHomeomorph (g.toHomeomorph y) =
      P.equiv.toHomeomorph y) → F.map P.isStandard Q.isStandard g hg (x P) = x Q}
  add_mem' ha hb P Q g hg hc := by
    simp only [Pi.add_apply, map_add, ha P Q g hg hc, hb P Q g hg hc]
  zero_mem' P Q g hg _ := by simp only [Pi.zero_apply, map_zero]
  smul_mem' c x hx P Q g hg hc := by simp only [Pi.smul_apply, map_smul, hx P Q g hg hc]

end ReshetikhinTuraev

/-- `D` is undecorated: one bulk label and no others, so `Bord^def_{n+1}(D)` is `Bord_{n+1}`.
See more: Carqueville–Meusburger–Schaumann, 3-dimensional defect TQFTs, Definition 4.1.
Catalogue: qt-def-defect-extension-of-a-set-of-tqfts. -/
def DefectData.IsUndecorated {n : ℕ} (D : DefectData.{u} (n + 1)) : Prop :=
  (∀ j, j ≠ n + 1 → IsEmpty (D.labels j)) ∧ Nonempty (Unique (D.labels (n + 1)))

/-- `Z` is a defect extension of `{Z_α}_{α ∈ D_{n+1}}`: each `Z_α` is a TQFT on `Bord_{n+1}`
(undecorated data) and is isomorphic, as a monoidal functor, to `Z` restricted along the inclusion
`h_α` of the single bulk label as `α`.
See more: Carqueville–Meusburger–Schaumann, 3-dimensional defect TQFTs, Definition 4.1.
Catalogue: qt-def-defect-extension-of-a-set-of-tqfts. -/
def DefectTQFT.IsDefectExtension {n : ℕ} {B : DefectBordismFamily.{u, u', v} n} {k : Type w}
    [Field k] (Z : DefectTQFT B k) (Zα : Z.data.labels (n + 1) → DefectTQFT B k) : Prop :=
  ∀ α, (Zα α).data.IsUndecorated ∧ ∃ h : (Zα α).data ⟶ Z.data, (∀ x, h.1 (n + 1) x = α) ∧
    ∃ φ : (Zα α).toFunctor ≅ B.map h ⋙ Z.toFunctor, NatTrans.IsMonoidal φ.hom
