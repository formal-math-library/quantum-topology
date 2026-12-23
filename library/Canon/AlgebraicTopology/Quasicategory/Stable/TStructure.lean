import Canon.AlgebraicTopology.Quasicategory.Stable
import Canon.AlgebraicTopology.Quasicategory.TStructure
import Mathlib.CategoryTheory.Triangulated.Functor
import Mathlib.CategoryTheory.Triangulated.TStructure.Heart
import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLEGT

universe u

open CategoryTheory Limits Pretriangulated Simplicial

noncomputable section

namespace CategoryTheory

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

namespace Triangulated.TStructure

variable (t : TStructure C)

/-- The homological `D_{≥n} = D_{≥0}[n]` of a t-structure; in Mathlib's cohomological indexing
it is `D^{≤ -n} = t.le (-n)`.
See more: Lurie, Higher Algebra, Notation 1.2.1.2.
See more: Lurie, Higher Algebra, Warning 1.2.1.13.
Catalogue: ht-not-shifted-truncation-notation-d-n-d-n-and-homological-indexing. -/
def homologicalGE (n : ℤ) : ObjectProperty C := t.le (-n)

/-- The homological `D_{≤n} = D_{≤0}[n]` of a t-structure; in Mathlib's cohomological indexing
it is `D^{≥ -n} = t.ge (-n)`.
See more: Lurie, Higher Algebra, Notation 1.2.1.2.
See more: Lurie, Higher Algebra, Warning 1.2.1.13.
Catalogue: ht-not-shifted-truncation-notation-d-n-d-n-and-homological-indexing. -/
def homologicalLE (n : ℤ) : ObjectProperty C := t.ge (-n)

/-- The truncation `τ_{≤n} : D → D_{≤n}` (homological), Mathlib's `τ^{≥ -n}` corestricted to
`D_{≤n} = t.ge (-n)`; it is left adjoint to the inclusion (a result, HA Prop. 1.2.1.5).
See more: Lurie, Higher Algebra, Notation 1.2.1.7.
Catalogue: ht-not-truncation-functor. -/
def homologicalTruncLE (n : ℤ) : C ⥤ (t.ge (-n)).FullSubcategory :=
  (t.ge (-n)).lift (t.truncGE (-n)) fun _ ↦ t.ge_of_isGE _ _

/-- The truncation `τ_{≥n} : D → D_{≥n}` (homological), Mathlib's `τ^{≤ -n}` corestricted to
`D_{≥n} = t.le (-n)`; it is right adjoint to the inclusion (a result, HA Prop. 1.2.1.5).
See more: Lurie, Higher Algebra, Notation 1.2.1.7.
Catalogue: ht-not-truncation-functor. -/
def homologicalTruncGE (n : ℤ) : C ⥤ (t.le (-n)).FullSubcategory :=
  (t.le (-n)).lift (t.truncLE (-n)) fun _ ↦ t.le_of_isLE _ _

/-- The comparison `θ : τ_{≤m} ∘ τ_{≥n} → τ_{≥n} ∘ τ_{≤m}` of endofunctors (homological; in
Mathlib's indices `τ^{≥ -m} τ^{≤ -n} → τ^{≤ -n} τ^{≥ -m}`), the unique map compatible with
`τ_{≥n} X → X → τ_{≤m} X`.
See more: Lurie, Higher Algebra, §1.2.1, unnumbered (construction preceding Proposition 1.2.1.10).
Catalogue: ht-con-the-natural-transformation-m-n-n-m. -/
def homologicalTruncComparison [IsTriangulated C] (m n : ℤ) :
    t.truncGELE (-m) (-n) ⟶ t.truncLEGE (-m) (-n) :=
  t.truncGELTToLTGE (-m) (-n + 1)

/-- The homotopy object functor `πₙ : D → D^♥`, `πₙ X = τ_{≤0} τ_{≥0} (X[-n])` (HA's `πₙ`, BBD's
`H^{-n}`), valued in the heart `D^♥ = D_{≥0} ∩ D_{≤0}` (Mathlib's `t.heart`).
See more: Lurie, Higher Algebra, Definition 1.2.1.11.
See more: Gaitsgory–Rozenblyum, A Study in Derived Algebraic Geometry I, §0.6.3, unnumbered.
See more: Lurie, Higher Algebra, Warning 1.2.1.13.
Catalogue: ht-def-heart-of-a-t-structure. -/
def homotopyObject [IsTriangulated C] (n : ℤ) : C ⥤ t.heart.FullSubcategory :=
  shiftFunctor C (-n) ⋙ t.heart.lift (t.truncGELE 0 0) fun _ ↦
    (t.mem_heart_iff _).2 ⟨inferInstance, inferInstance⟩

end Triangulated.TStructure

namespace Functor

open Triangulated

variable {D : Type*} [Category* D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  (F : C ⥤ D) [F.CommShift ℤ] (t₁ : TStructure C) (t₂ : TStructure D)

/-- `F` is *left t-exact*: exact (triangulated) and carrying `C_{≤0}` into `D_{≤0}`, i.e.
`t₁.ge 0` into `t₂.ge 0` in Mathlib's cohomological indexing. The dual notion, right t-exact, is
`Functor.IsRightTExact` (`Canon.AlgebraicTopology.Quasicategory.TStructure`), of the same shape.
See more: Lurie, Higher Algebra, Definition 1.3.3.1.
See more: Beilinson–Bernstein–Deligne, Faisceaux pervers, 1.3.16.
See more: de Cataldo–Migliorini, The decomposition theorem, perverse sheaves and the topology of
algebraic maps, §5.3, unnumbered (prose).
Catalogue: ht-def-t-exact-functor. -/
structure IsLeftTExact : Prop extends F.IsTriangulated where
  /-- `F (C_{≤0}) ⊆ D_{≤0}`. -/
  ge_zero (X : C) : t₁.ge 0 X → t₂.ge 0 (F.obj X)

end Functor

/-- `P` is *closed under extensions*: for every fiber sequence (distinguished triangle)
`X → Y → Z → X[1]` with `X`, `Z` in `P`, also `Y` is in `P` (strictly, not up to isomorphism:
compare Mathlib's `IsTriangulatedClosed₂`).
See more: Lurie, Higher Algebra, Definition 1.2.1.15.
Catalogue: ht-def-closed-under-extensions. -/
def ObjectProperty.IsExtensionClosed (P : ObjectProperty C) : Prop :=
  ∀ T ∈ distTriang C, P T.obj₁ → P T.obj₃ → P T.obj₂

end CategoryTheory

namespace SSet

variable (C : SSet.{u}) [Preadditive (hoFunctor.obj C)] [HasZeroObject (hoFunctor.obj C)]
  [HasShift (hoFunctor.obj C) ℤ] [∀ n : ℤ, (shiftFunctor (hoFunctor.obj C) n).Additive]
  [Pretriangulated (hoFunctor.obj C)]

/-- The triangulated structure on `hC` is that of the stable ∞-category `C`: the shift of
`x''` is its suspension `y` (a pushout with zero corners `x`, `y''`), and every cofiber sequence
`x'' → x → y` (a pushout with zero corner `y''`) is a distinguished triangle.
See more: Lurie, Higher Algebra, Definition 1.2.1.4.
See more: Gaitsgory–Rozenblyum, A Study in Derived Algebraic Geometry I, §0.6.3, unnumbered.
Catalogue: ht-def-t-structure-3. -/
structure IsHomotopyTriangulation : Prop where
  /-- `C` is a stable ∞-category. -/
  isStableCategory : IsStableCategory C
  /-- `hoObj x''⟦1⟧ ≅ Σ x''`. -/
  shift_iso ⦃x'' x y'' y : C _⦋0⦌⦄ ⦃f'' : Edge x'' y''⦄ ⦃g : Edge y'' y⦄ ⦃g'' : Edge x'' x⦄
    ⦃f : Edge x y⦄ ⦃h : Edge x'' y⦄ (τ₁ : Edge.CompStruct f'' g h) (τ₂ : Edge.CompStruct g'' f h) :
    IsZeroVertex C x → IsZeroVertex C y'' → IsPushoutSquare τ₁ τ₂ →
      Nonempty ((shiftFunctor (hoFunctor.obj C) (1 : ℤ)).obj (hoObj x'') ≅ hoObj y)
  /-- A cofiber sequence `x'' → x → y` extends to a distinguished triangle of `hC`. -/
  distinguished ⦃x'' x y'' y : C _⦋0⦌⦄ ⦃f'' : Edge x'' y''⦄ ⦃g : Edge y'' y⦄ ⦃g'' : Edge x'' x⦄
    ⦃f : Edge x y⦄ ⦃h : Edge x'' y⦄ (τ₁ : Edge.CompStruct f'' g h) (τ₂ : Edge.CompStruct g'' f h) :
    IsZeroVertex C y'' → IsPushoutSquare τ₁ τ₂ →
      ∃ δ : hoObj y ⟶ (shiftFunctor (hoFunctor.obj C) (1 : ℤ)).obj (hoObj x''),
        Triangle.mk (C := hoFunctor.obj C) (Truncated.HomotopyCategory.homMk g''.toTruncated)
          (Truncated.HomotopyCategory.homMk f.toTruncated) δ ∈ distTriang (hoFunctor.obj C)

/-- A *t-structure on a stable ∞-category* `C`: a t-structure on its homotopy category `hC`, for
the triangulated structure of `C`.
See more: Lurie, Higher Algebra, Definition 1.2.1.4.
See more: Gaitsgory–Rozenblyum, A Study in Derived Algebraic Geometry I, §0.6.3, unnumbered.
Catalogue: ht-def-t-structure-3. -/
structure StableTStructure where
  /-- The triangulated structure of `hC` is the one of `C`. -/
  isHomotopyTriangulation : IsHomotopyTriangulation C
  /-- The t-structure on `hC`. -/
  toTStructure : Triangulated.TStructure (hoFunctor.obj C)

variable {C}

/-- `C_{≥n}` (homological): the full subcomplex of `C` on the vertices in `(hC)_{≥n}`.
See more: Lurie, Higher Algebra, Definition 1.2.1.4.
See more: Gaitsgory–Rozenblyum, A Study in Derived Algebraic Geometry I, §0.6.3, unnumbered.
Catalogue: ht-def-t-structure-3. -/
def StableTStructure.subcomplexGE (t : StableTStructure C) (n : ℤ) : C.Subcomplex :=
  fullSubcomplex C fun x ↦ t.toTStructure.homologicalGE n (hoObj x)

/-- `C_{≤n}` (homological): the full subcomplex of `C` on the vertices in `(hC)_{≤n}`.
See more: Lurie, Higher Algebra, Definition 1.2.1.4.
See more: Gaitsgory–Rozenblyum, A Study in Derived Algebraic Geometry I, §0.6.3, unnumbered.
Catalogue: ht-def-t-structure-3. -/
def StableTStructure.subcomplexLE (t : StableTStructure C) (n : ℤ) : C.Subcomplex :=
  fullSubcomplex C fun x ↦ t.toTStructure.homologicalLE n (hoObj x)

end SSet
