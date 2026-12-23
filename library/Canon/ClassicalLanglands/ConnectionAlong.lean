import Canon.ClassicalLanglands.VectorFieldAlgebra
import Mathlib.AlgebraicGeometry.Modules.Sheaf

/-!
# Connections along one factor

For the product `Z = X ×_k S` of schemes over `k`, with projections `p : Z ⟶ X` and `q : Z ⟶ S`, an
integrable connection relative to `S` on an `O_Z`-module `N` lets the vector fields of `X` act on
the sections of `N` over the opens lying over their domain. It obeys the Leibniz rule for the
functions pulled back from `X` and is linear over the functions pulled back from `S`.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Opposite DerivedGeometry

namespace ClassicalLanglands

variable {k : Type u} [CommRing k] {X Z S : Over (Spec (CommRingCat.of k))}

attribute [local instance] sectionsAlgebra

/-- A function on an open `U` of `X`, pulled back to an open `V` of `Z` lying over `U`. -/
abbrev pullSection (p : Z ⟶ X) {U : X.left.Opens} {V : Z.left.Opens} (h : V ≤ p.left ⁻¹ᵁ U) :
    Γ(X.left, U) →+* Γ(Z.left, V) :=
  (p.left.appLE U V h).hom

/-- Restriction of the sections of a sheaf of modules. -/
abbrev restrictModuleSection {Y : Scheme.{u}} (N : Y.Modules) {V V' : Y.Opens} (i : V' ≤ V) :
    Γ(N, V) →+ Γ(N, V') :=
  (N.presheaf.map (homOfLE i).op).hom

set_option genSizeOf false in
set_option genSizeOfSpec false in
set_option genInjectivity false in
set_option maxHeartbeats 800000 in
-- the auxiliary declarations of this structure are large
/-- An integrable connection relative to `S` on an `O_Z`-module `N`, for the product `Z = X ×_k S`
with projections `p : Z ⟶ X` and `q : Z ⟶ S`: for `V` lying over an open `U` of `X`, the vector
fields on `U` act on the sections of `N` on `V`, linearly over the functions of `U` in the vector
field, by the Leibniz rule on functions from `X`, linearly over functions from `S`, compatibly with
restriction and with the bracket.

See more: standard textbooks
Convention: for `Z = X ×_k S` this is an integrable connection relative to `S`: only the vector fields of `X` are asked to act, as they generate the relative tangent complex if `X` is smooth; `X` may be singular, and `N` need not be quasi-coherent. -/
structure ConnectionAlong (p : Z ⟶ X) (q : Z ⟶ S) (N : Z.left.Modules) where
  /-- `Z` is the product of `X` and `S` over `k`. -/
  isPullback : IsPullback p.left q.left X.hom S.hom
  /-- The action of the vector fields on `U` on the sections over `V`. -/
  act {U : X.left.Opens} {V : Z.left.Opens} (h : V ≤ p.left ⁻¹ᵁ U) :
    vectorFields X U →+ Γ(N, V) →+ Γ(N, V)
  /-- The action commutes with restriction in `Z`. -/
  act_map {U : X.left.Opens} {V V' : Z.left.Opens} (h : V ≤ p.left ⁻¹ᵁ U) (i : V' ≤ V)
    (P : vectorFields X U) (s : Γ(N, V)) :
    restrictModuleSection N i (act h P s) = act (i.trans h) P (restrictModuleSection N i s)
  /-- A vector field and its restriction to a smaller open act in the same way. -/
  act_restrict {U U' : X.left.Opens} {V : Z.left.Opens} (hU : U' ≤ U) (h : V ≤ p.left ⁻¹ᵁ U')
    (P : vectorFields X U) (s : Γ(N, V)) :
    act h (restrictVectorField hU P) s =
      act (h.trans fun _ hz => hU hz) P s
  /-- The action is linear over functions in the vector field. -/
  act_smul {U : X.left.Opens} {V : Z.left.Opens} (h : V ≤ p.left ⁻¹ᵁ U) (a : Γ(X.left, U))
    (P : vectorFields X U) (s : Γ(N, V)) :
    act h (a • P) s = pullSection p h a • act h P s
  /-- The Leibniz rule on functions pulled back from `X`. -/
  act_leibniz {U : X.left.Opens} {V : Z.left.Opens} (h : V ≤ p.left ⁻¹ᵁ U) (a : Γ(X.left, U))
    (P : vectorFields X U) (s : Γ(N, V)) :
    act h P (pullSection p h a • s) =
      pullSection p h (vectorFieldApply P a) • s + pullSection p h a • act h P s
  /-- The action is linear over functions pulled back from `S`. -/
  act_const {U : X.left.Opens} {V : Z.left.Opens} {W : S.left.Opens} (h : V ≤ p.left ⁻¹ᵁ U)
    (hW : V ≤ q.left ⁻¹ᵁ W) (r : Γ(S.left, W)) (P : vectorFields X U) (s : Γ(N, V)) :
    act h P (pullSection q hW r • s) = pullSection q hW r • act h P s
  /-- The curvature vanishes. -/
  act_lie {U : X.left.Opens} {V : Z.left.Opens} (h : V ≤ p.left ⁻¹ᵁ U)
    (P Q : vectorFields X U) (s : Γ(N, V)) :
    act h ⁅P, Q⁆ s = act h P (act h Q s) - act h Q (act h P s)

namespace ConnectionAlong

variable {p : Z ⟶ X} {q : Z ⟶ S} {N : Z.left.Modules} (C : ConnectionAlong p q N)
  {U : X.left.Opens} {V : Z.left.Opens} (h : V ≤ p.left ⁻¹ᵁ U)

/-- The action of a connection as a module with flat connection over the vector fields on `U`. -/
@[implicit_reducible]
def lieRingModule : LieRingModule (vectorFields X U) Γ(N, V) where
  bracket P s := C.act h P s
  add_lie P Q s := DFunLike.congr_fun (map_add (C.act h) P Q) s
  lie_add P s t := map_add (C.act h P) s t
  leibniz_lie P Q s := sub_eq_iff_eq_add.1 (C.act_lie h P Q s).symm

/-- The sections over `V` as a module over the functions on `U`. -/
@[implicit_reducible]
def sectionsModule (N : Z.left.Modules) : Module Γ(X.left, U) Γ(N, V) :=
  Module.compHom Γ(N, V) (pullSection p h)

theorem isFlatConnection :
    letI := C.lieRingModule h
    letI := sectionsModule h N
    IsFlatConnection Γ(X.left, U) (vectorFields X U) Γ(N, V) :=
  letI := C.lieRingModule h
  letI := sectionsModule h N
  { smul_lie := fun a P s => C.act_smul h a P s
    lie_smul := fun P a s => C.act_leibniz h a P s }

end ConnectionAlong

/-- A map `N → g_* N'` of modules with connections, over the map `g = id × b` of products given by a
map `b : S' ⟶ S` of the bases, is horizontal if it carries the covariant derivative along each
vector field of `X` to that along the same vector field.

See more: standard textbooks -/
def IsHorizontal {Z' S' : Over (Spec (CommRingCat.of k))} {p : Z ⟶ X} {q : Z ⟶ S}
    {p' : Z' ⟶ X} {q' : Z' ⟶ S'} {N : Z.left.Modules} {N' : Z'.left.Modules}
    (C : ConnectionAlong p q N) (C' : ConnectionAlong p' q' N') (g : Z' ⟶ Z) (hg : g ≫ p = p')
    (φ : N ⟶ (Scheme.Modules.pushforward g.left).obj N') : Prop :=
  (∃ b : S' ⟶ S, g ≫ q = q' ≫ b) ∧
    ∀ (U : X.left.Opens) (V : Z.left.Opens) (h : V ≤ p.left ⁻¹ᵁ U) (P : vectorFields X U)
      (s : Γ(N, V)),
      (φ.app V).hom (C.act h P s) =
        C'.act (V := g.left ⁻¹ᵁ V)
          (show g.left ⁻¹ᵁ V ≤ p'.left ⁻¹ᵁ U by subst hg; exact fun _ hz => h hz) P
          ((φ.app V).hom s)

end ClassicalLanglands
