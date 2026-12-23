import Canon.ClassicalLanglands.Curve
import Canon.ClassicalLanglands.Curve.CanonicalBundle
import Canon.ClassicalLanglands.Pinning
import Canon.ClassicalLanglands.Representation.Character
import Canon.ClassicalLanglands.TorsorBundle
import Canon.ClassicalLanglands.VectorBundle
import Canon.DerivedGeometry.AffineLinePrestack
import Canon.LanglandsStatement.BunUnipotent
import Canon.LanglandsStatement.ExtensionCharacter.RhoIdentification

/-!
# The character of `Bun_N` given by extension classes

Let `G` be pinned, `B = T N` its Borel subgroup and `α` a simple root.  The pinning gives a
function `a` on `B` with `a (g h) = α (g) a (h) + a (g)`, so a two-dimensional representation of
`B`, an extension of the trivial one by `α`.  For a point of `Bun_{N,F}` over an algebra `R` it
gives an extension of `O` by the inverse image of the line `L_α` of `F` on `C_R`.  If `L_α` is the
canonical bundle `ω`, as for `F = ρ(ω)`, the class of the extension lies in `R ⊗ H¹(C, ω) = R`.  The
character `χ` is the sum of these classes over the simple roots.

The class is read off from two lifts of `1` to the extension, one over the complement of a point of
the curve and one near that point.  It is `r` if lifts can be chosen whose difference is `r dt / t`
for a coordinate `t` at the point.

## Main definitions

* `LanglandsStatement.IsSimpleRootCoordinate`: the functions `α` and `a` on `B`.
* `LanglandsStatement.IsExtensionClass`: the class of the extension that a point gives.
* `LanglandsStatement.IsExtensionCharacter`: the character `χ` to the affine line.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
  ClassicalLanglands HopfAlgebra

namespace LanglandsStatement

variable {k : Type u} [Field k] [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]

/-- The functions on `B` of a simple root `α` of a pinned group: the character `ξ` that is `α` on
`T`, and the additive coordinate `a`, which satisfies `a (g h) = ξ (g) a (h) + a (g)`, is zero on
`T` and takes the value `1` at the root vector.  The source has a reductive group in characteristic
zero; here any affine group scheme with a pinning is allowed, in any characteristic.

See more: glc-i-construction-functor p.12
Convention: the source's projection to the unipotent group of the minimal Levi subgroup of the root is given by its coordinate, normalised by the pinning. -/
structure IsSimpleRootCoordinate (P : Pinning k H X) (α : X) (ξ a : H ⧸ P.borel) : Prop where
  /-- `ξ` is a character. -/
  comul_character : Coalgebra.comul (R := k) ξ = ξ ⊗ₜ[k] ξ
  /-- The restriction of `ξ` to the torus is `α`. -/
  character_torus : Ideal.Quotient.liftₐ P.borel (P.torus : H →ₐ[k] AddMonoidAlgebra k X)
    P.borel_le_ker_torus ξ = AddMonoidAlgebra.single α 1
  /-- `a` is a crossed homomorphism. -/
  comul_coordinate : Coalgebra.comul (R := k) a = ξ ⊗ₜ[k] a + a ⊗ₜ[k] 1
  /-- `a` vanishes on the torus. -/
  coordinate_torus : Ideal.Quotient.liftₐ P.borel (P.torus : H →ₐ[k] AddMonoidAlgebra k X)
    P.borel_le_ker_torus a = 0
  /-- `a` is `1` at the root vector. -/
  coordinate_rootVector : ∀ b : H, Ideal.Quotient.mk P.borel b = a →
    PointDerivation.toForm k H (P.rootVector α) b = 1

variable {P : BorelTorus k H X} {C : Over (Spec (CommRingCat.of k))}
  {F : SchemeTorsor P.torusGroup C} (A : BunUnipotentPoint P C F)

/-- The inverse image in `C_R` of an open of the curve. -/
abbrev preimageOpen (U : C.left.Opens) :
    (C ⊗ (algSpec (CommRingCat.of k)).obj (op A.borel.algebra)).left.Opens :=
  (fst C ((algSpec (CommRingCat.of k)).obj (op A.borel.algebra))).left ⁻¹ᵁ U

/-- The functions on the `B`-bundle of a point over the inverse image of an open of the curve. -/
abbrev borelFunctions (U : C.left.Opens) : CommAlgCat.{u} k :=
  totalSections (C ⊗ (algSpec (CommRingCat.of k)).obj (op A.borel.algebra)).hom
    A.borel.torsor.proj.left (preimageOpen A U)

/-- A function on `F` pulled back to the `B`-bundle of a point. -/
def pullFixed (U : C.left.Opens) :
    totalSections C.hom F.proj.left U →ₐ[k] borelFunctions A U :=
  overMap A.toFixed.left
    (by rw [Over.w F.proj, Over.w A.toFixed]; exact (Over.w A.borel.torsor.proj).symm)
    (by
      rw [← Scheme.Hom.comp_preimage, ← Scheme.Hom.comp_preimage, ← Over.comp_left,
        ← Over.comp_left, A.fixed.comp_proj])

/-- The scalars of a point as functions on its `B`-bundle. -/
def scalarFunctions (U : C.left.Opens) : A.borel.algebra →ₐ[k] borelFunctions A U :=
  (overMap (A.borel.torsor.proj ≫ snd C ((algSpec (CommRingCat.of k)).obj
      (op A.borel.algebra))).left
    ((Over.w _).trans (Over.w A.borel.torsor.proj).symm) le_top).comp
      (toSpecSections A.borel.algebra)

/-- A lift of `1` to the extension of the point: a function `f` on the `B`-bundle with
`ξ (b) f (p b) + a (b) = f (p)`. -/
def IsUnitLift (ξ a : H ⧸ P.borel) (U : C.left.Opens) (f : borelFunctions A U) : Prop :=
  let g := (C ⊗ (algSpec (CommRingCat.of k)).obj (op A.borel.algebra)).hom
  actMap g A.borel.torsor.proj.left A.borel.torsor.schemeAct A.borel.torsor.schemeAct_proj
      (preimageOpen A U) f *
    groupMap g A.borel.torsor.proj.left (preimageOpen A U) ξ +
      groupMap g A.borel.torsor.proj.left (preimageOpen A U) a =
    projMap (H := H ⧸ P.borel) g A.borel.torsor.proj.left (preimageOpen A U) f

/-- A function on the `B`-bundle of a point over an open of the curve, on a smaller open. -/
abbrev borelRes {U V : C.left.Opens} (h : V ≤ U) : borelFunctions A U →ₐ[k] borelFunctions A V :=
  totalRes _ _ ((TopologicalSpace.Opens.map (fst C _).left.base).map (homOfLE h)).le

/-- The value of a morphism to the affine line at a point, in the algebra of the point. -/
def lineValue {Y : DerivedGeometry.ClassicalPrestack k}
    (χ : Y.toBasedCategory ⥤ᵇ (DerivedGeometry.ClassicalPrestack.affineLine k).toBasedCategory)
    (y : Y.obj) : Y.p.obj y :=
  (eqToHom (χ.w_obj y)).hom
    (DerivedGeometry.ClassicalPrestack.affineLine.coord k (χ.obj y))

variable [IsSmoothProjectiveCurve C.hom]

/-- The form `c` is `dt / t` for a coordinate `t` at the point `x`: it is a form on `U ∩ V`, where
`U` is the complement of `x` and `t` is a function on the neighbourhood `V` of `x` that generates
the maximal ideal at `x`. -/
def IsLogDifferential (x : C.left) (U V : C.left.Opens)
    (c : Γ(Scheme.canonicalBundle C.hom, U ⊓ V)) : Prop :=
  (U : Set C.left) = {x}ᶜ ∧ ∃ (hx : x ∈ V) (t : Γ(C.left, V)),
    Ideal.span {C.left.presheaf.germ V x hx t} =
        IsLocalRing.maximalIdeal (C.left.presheaf.stalk x) ∧
      Scheme.Modules.resRing (inf_le_right : U ⊓ V ≤ V) t • c =
        Scheme.Modules.sectionRes _ inf_le_right (Scheme.canonicalDifferential C.hom V t)

/-- The extension that a point gives at the simple root `α` has the class `r`, where `κ` identifies
the line `L_α` with the canonical bundle: there are a lift `f` of `1` over the complement of a point
of the curve and a lift `g` near that point with `f - g = r κ⁻¹ (dt / t)`.

See more: glc-i-construction-functor p.12
Convention: H¹(C, ω) is identified with k by sending the class of dt / t to 1; the class of an extension is that of the lift away from the point minus the lift near it; k has any characteristic and F is any torus bundle whose line at `α` is ω; in the source k has characteristic zero and F = ρ(ω). -/
def IsExtensionClass (P : Pinning k H X) {F : SchemeTorsor P.toBorelTorus.torusGroup C} {α : X}
    (κ : F.associatedBundle (FDComod.character k α) ≅ Scheme.canonicalBundle C.hom)
    (A : BunUnipotentPoint P.toBorelTorus C F) (r : A.borel.algebra) : Prop :=
  ∃ (ξ a : H ⧸ P.borel) (x : C.left) (U V : C.left.Opens)
    (c : Γ(Scheme.canonicalBundle C.hom, U ⊓ V)) (f : borelFunctions A U) (g : borelFunctions A V),
    IsSimpleRootCoordinate P α ξ a ∧ IsLogDifferential x U V c ∧
      IsUnitLift A ξ a U f ∧ IsUnitLift A ξ a V g ∧
      borelRes A inf_le_left f - borelRes A inf_le_right g =
        scalarFunctions A (U ⊓ V) r * pullFixed A (U ⊓ V) (lineFunction (κ.inv.app (U ⊓ V) c))

variable [CharZero k]

/-- A morphism from `Bun_{N,F}` to the affine line is the character `χ`, where the torus bundle `F`
is identified with `ρ(ω)`.  The identification gives an isomorphism of the line of every simple root
with `ω`, and for these isomorphisms the value of `χ` at every point is the sum over the simple
roots of the classes of the extensions that the point gives.

See more: glc-i-construction-functor p.12
Convention: the source's bundle ρ(ω) is given as a torus bundle F with an identification with it, which is fixed for every F together with the square root of ω. Another choice changes χ by the action of the torus, an independent non-zero scalar at each simple root; by the source's footnote 6 it does not matter. -/
def IsExtensionCharacter (P : Pinning k H X) (F : SchemeTorsor P.toBorelTorus.torusGroup C)
    (χ : (bunUnipotentStack P.toBorelTorus C F).toBasedCategory ⥤ᵇ
      (DerivedGeometry.ClassicalPrestack.affineLine k).toBasedCategory) : Prop :=
  ∃ (_ : Nonempty (Σ θ, RhoIdentification P.toBorelTorus θ F)) (κ : ∀ α : P.simpleRoots,
      F.associatedBundle (FDComod.character k α.1) ≅ Scheme.canonicalBundle C.hom),
    (∀ α, (rhoIdentification P.toBorelTorus F).IsRootIso (κ α)) ∧
      ∀ A : BunUnipotentPoint P.toBorelTorus C F, ∃ r : P.simpleRoots → A.borel.algebra,
        (∀ α, IsExtensionClass P (κ α) A (r α)) ∧ lineValue χ A = ∑ᶠ α, r α

end LanglandsStatement

end
