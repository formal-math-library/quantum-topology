/-
Families of homeomorphisms of intervals acting through the chains on homeomorphisms.
-/
import Canon.StatementNotions.AInfinityCategory
import Canon.StatementNotions.PLBlobAction
import Canon.StatementNotions.PLCollar

/-!
# Families of homeomorphisms of intervals acting on the blob complex

The chains on the homeomorphisms of a manifold that fix the boundary act on its blob complex.  So
the families of homeomorphisms of the unit interval act on the blob complex of a manifold that
contains the cylinder `Y × [0, 1]`: a family acts as its product with `Y` does.

## Main definitions

* `FurtherNotions.BlobComplex.ExtendsHomeoAction U e`: the map `e` extends the action of single
  homeomorphisms to the chains on homeomorphisms.
* `FurtherNotions.BlobComplex.ActsThrough U κ a`: the families of homeomorphisms of the unit interval
  act by `a` as their products with `Y` do.

## Main results

* `FurtherNotions.BlobComplex.extendsHomeoAction_iff`: single homeomorphisms act as in
  `PLBlob.LocalRelations.homeoAction`.
-/

open CategoryTheory MonoidalCategory Set Topology
open ChainFactorization PLBlob LocalRelations StatementNotions.SimplicialMonoid

universe w

noncomputable section

namespace FurtherNotions.BlobComplex

variable {K : Type w} [CommRing K] {k : ℕ} {Y : Manifold k} {X : Manifold (k + 1)}

/-- Let `X` contain the cylinder `Y × [0, 1]`, embedded by `κ`.  The map `Φ` of `X` is the product
of `Y` and the map `φ` of the interval, **except over** `N`: it is the identity outside the
cylinder, keeps the fibres `{y} × [0, 1]`, and moves their points as `φ` does unless `y` lies in
`N`. -/
def IsProductExcept (κ : Y.cylinder .unit → X) (N : Set Y) (φ : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1)
    (Φ : X → X) : Prop :=
  (∀ x ∉ range κ, Φ x = x) ∧ ∀ q, ∃ q', Φ (κ q) = κ q' ∧
    Y.cylinderProj _ q' = Y.cylinderProj _ q ∧
      (Y.cylinderProj _ q ∉ N → (Y.cylinderHeight _ q' : ℝ) = φ (Y.cylinderHeight _ q))

variable {S : SystemOfFields (k + 1)} (U : LocalRelations S K) {C : Set (S.Field X.boundary)}

/-- The map `e` **extends the action of homeomorphisms** on the blob complex of `X` to the chains on
homeomorphisms: every homeomorphism that fixes the boundary carries the blobs, the field and the
labels of a diagram along. -/
def ExtendsHomeoAction (e : homeoChains K X X 1 ⊗ U.blobComplex C ⟶ U.blobComplex C) : Prop :=
  ∀ f hf, IsPushMap (.homeo f) ((λ_ _).inv ≫ unitHom (homeoChains.single K f hf) ▷ _ ≫ e)

variable {U} in
/-- A map extends the action of homeomorphisms if and only if single homeomorphisms act by it as in
`PLBlob.LocalRelations.homeoAction`. -/
theorem extendsHomeoAction_iff {e : homeoChains K X X 1 ⊗ U.blobComplex C ⟶ U.blobComplex C} :
    ExtendsHomeoAction U e ↔ ∀ f : fixingSubgroup (PLHomeo X.carrier X.carrier)
        (Subtype.val ⁻¹' X.boundary.carrier : Set X.carrier),
      unitHom (homeoChains.single K f.1 (Manifold.apply_incl_of_fixes f.2)) ▷ _ ≫ e =
        (λ_ _).hom ≫ (U.homeoAction C f : U.blobComplex C ⟶ U.blobComplex C) := by
  have key f : IsPushMap (.homeo f.1) (U.homeoMap C f) := U.isPushMap_push _ _
  refine ⟨fun h f => (Iso.inv_comp_eq _).1 (blobComplex_hom_ext fun B x v hx => ?_),
    fun h f hf => (Iso.inv_comp_eq _).2 (h ⟨f, fun x => hf ⟨x.1.1, x.2⟩⟩) ▸ key ⟨f, _⟩⟩
  obtain ⟨B', w, v', ⟨hw, -⟩, hB, e⟩ := h f.1 (Manifold.apply_incl_of_fixes f.2) _ B x v hx
  exact e.trans ((key f).f_chain hx hw.restricts_proj hB).symm

/-- Let `X` contain the cylinder `Y × [0, 1]`, embedded by `κ`, and let the families of embeddings
of the unit interval act on the blob complex of `X` by `a`.  They act **through the homeomorphisms**
of `X` if the action of homeomorphisms extends to the chains on them, and if in every extension each
family of homeomorphisms of the interval acts, up to homotopy, as its product with `Y` does.  If `Y`
has a boundary, then the product moves the side of the cylinder, so it is slowed down over a small
neighbourhood `N` of the boundary of `Y`. -/
def ActsThrough (κ : Y.cylinder .unit → X) {T : Set (Icc (0 : ℝ) 1)}
    (a : (embeddingChains K T).X ⊗ U.blobComplex C ⟶ U.blobComplex C) : Prop :=
  (∃ e, ExtendsHomeoAction U (C := C) e) ∧ ∀ e, ExtendsHomeoAction U (C := C) e →
    ∀ᶠ N in (𝓝ˢ Y.rim).smallSets, ∀ (L : SSet.{w}) (i : L ⟶ simplices.obj (embeddings T))
      (j : L ⟶ SSet.uliftFunctor.obj (homeoSimplices X X 1)),
      (∀ n σ t, IsProductExcept κ N ((i.app n σ).down.1 t)
        (homeoSimplices.eval (j.app n σ).down t)) →
      Nonempty (Homotopy (SSet.chainComplexMap i (ModuleCat.of K K) ▷ U.blobComplex C ≫ a)
        (SSet.chainComplexMap j (ModuleCat.of K K) ▷ U.blobComplex C ≫ e))

end FurtherNotions.BlobComplex

end
