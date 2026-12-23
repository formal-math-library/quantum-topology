import Canon.AlgebraicGeometry.AbelianVariety.GroupVariety
import Canon.ClassicalLanglands.Picard.Degree
import Canon.ClassicalLanglands.VectorBundle
import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
import Mathlib.AlgebraicGeometry.Sites.Etale
import Mathlib.CategoryTheory.Sites.LeftExact
import Mathlib.CategoryTheory.Subfunctor.Basic
import Mathlib.RingTheory.Length

universe u
open CategoryTheory Limits Opposite

namespace AlgebraicGeometry

variable {X Y : Scheme.{u}}

/-- The trivial class `[𝒪_X] ∈ Pic(X)`.
See more: milne-adt, p.326 (pdf p.334), prose, before Theorem C.18.
Catalogue: nt-con-degree-zero-relative-picard-scheme-p-for-a-family-of-curves. -/
noncomputable def Scheme.Pic.trivial (X : Scheme.{u}) : X.Pic :=
  Scheme.Pic.mk (SheafOfModules.unit X.ringCatSheaf) fun _ ↦ ⟨⊤, _root_.trivial,
    ⟨(Scheme.Modules.restrictFunctorIsoPullback _).app _ ≪≫ Scheme.Modules.pullbackUnitIso _⟩⟩

/-- The Picard functor `X ↦ Pic(X)` on schemes, contravariant by pullback `[L] ↦ [f^*L]`
(the pullback of an invertible sheaf is invertible).
See more: milne-adt, p.325 (pdf p.333).
Catalogue: nt-def-relative-picard-functor. -/
noncomputable def Scheme.picFunctor : Scheme.{u}ᵒᵖ ⥤ Type (u + 1) where
  obj X := X.unop.Pic
  map {X X'} f := TypeCat.ofHom <| Quotient.map
    (fun L ↦ ⟨(Scheme.Modules.pullback f.unop).obj L.obj, fun x' ↦ by
      obtain ⟨U, hU, ⟨e⟩⟩ := L.property (f.unop.base x')
      exact ⟨f.unop ⁻¹ᵁ U, hU, ⟨(Scheme.Modules.restrictFunctorIsoPullback _).app _ ≪≫
        (Scheme.Modules.pullbackComp _ _).app _ ≪≫
        (Scheme.Modules.pullbackCongr (morphismRestrict_ι f.unop U).symm).app _ ≪≫
        ((Scheme.Modules.pullbackComp _ _).app _).symm ≪≫
        (Scheme.Modules.pullback _).mapIso
          (((Scheme.Modules.restrictFunctorIsoPullback _).app _).symm ≪≫ e) ≪≫
        Scheme.Modules.pullbackUnitIso _⟩⟩⟩)
    (fun _ _ ⟨e⟩ ↦ ⟨ObjectProperty.isoMk _
      ((Scheme.Modules.pullback f.unop).mapIso ((ObjectProperty.ι _).mapIso e))⟩)
  map_id X := by
    refine ConcreteCategory.hom_ext _ _ fun c ↦ ?_
    induction c using Quotient.inductionOn with
    | h L => exact Quotient.sound ⟨ObjectProperty.isoMk _ ((Scheme.Modules.pullbackId _).app _)⟩
  map_comp f g := by
    refine ConcreteCategory.hom_ext _ _ fun c ↦ ?_
    induction c using Quotient.inductionOn with
    | h L =>
      exact Quotient.sound ⟨ObjectProperty.isoMk _ ((Scheme.Modules.pullbackComp _ _).app _).symm⟩

set_option backward.isDefEq.respectTransparency false in
/-- The Picard presheaf `X' ↦ Pic(X' ×_X Y)` of `π : Y ⟶ X` on the big site of `X`-schemes.
See more: milne-adt, p.325 (pdf p.333).
Catalogue: nt-def-relative-picard-functor. -/
noncomputable def Scheme.Hom.relativePicPresheaf (π : Y ⟶ X) : (Over X)ᵒᵖ ⥤ Type (u + 1) where
  obj X' := Scheme.picFunctor.obj (op (pullback X'.unop.hom π))
  map i := Scheme.picFunctor.map
    (pullback.map _ _ _ _ i.unop.left (𝟙 Y) (𝟙 X) (by simp only [Category.comp_id, Over.w])
      (by simp only [Category.comp_id, Category.id_comp])).op
  map_id _ := by
    simp only [unop_id, Over.id_left, pullback.map_id, op_id, CategoryTheory.Functor.map_id]
  map_comp f g := by
    rw [← Scheme.picFunctor.map_comp, ← op_comp, pullback.map_comp]
    simp only [unop_comp, Over.comp_left, Category.comp_id]

/-- The relative Picard functor `P = Pic_{Y/X}`: the sheaf on the big étale site `X_Et` associated
with `X' ↦ Pic(Y ×_X X')`; Milne's assumptions on `X` and `π` are not needed to define it.
See more: milne-adt, p.325 (pdf p.333).
Catalogue: nt-def-relative-picard-functor. -/
noncomputable def Scheme.Hom.relativePicard (π : Y ⟶ X) :
    Sheaf (Scheme.etaleTopology.over X) (Type (u + 1)) :=
  (presheafToSheaf _ _).obj π.relativePicPresheaf

/-- The functor `P⁰` of a family of curves `π : Y ⟶ X` with a section `s`: to an `X`-scheme `X'` it
assigns the classes of line bundles on `Y ×_X X'` which are trivialised along the section and have
degree zero on each fibre. It is the library's functor of line bundles of a given degree. There the
degree is that of the divisor of any rational section; on the fibres of a family of curves this is
the leading coefficient of `n ↦ χ(Lⁿ)`, which the page takes.
See more: milne-adt, p.326 (pdf p.334), prose, before Theorem C.18.
Catalogue: nt-con-degree-zero-relative-picard-scheme-p-for-a-family-of-curves. -/
noncomputable abbrev Scheme.Hom.relativePicardDegreeZero (π : Y ⟶ X) {s : X ⟶ Y}
    (hs : s ≫ π = 𝟙 X) : (Over X)ᵒᵖ ⥤ Type (u + 1) :=
  picardDegreeFunctor (X := Over.mk π) (Over.homMk s hs) 0

/-- The multiplicity of an irreducible component `Z` of the fibre `Y_x`: the length of the local
ring `𝒪_{Y_x, z}` at its generic point `z` (`0` if the length is infinite).
See more: milne-adt, p.326 (pdf p.334), prose, before Theorem C.16.
Catalogue: nt-def-d-x-the-gcd-of-multiplicities-of-the-fibre-components. -/
noncomputable def Scheme.Hom.fiberComponentMultiplicity (π : Y ⟶ X) (x : X)
    {Z : Set (π.fiber x)} (hZ : Z ∈ irreducibleComponents (π.fiber x)) : ℕ :=
  (Module.length ((π.fiber x).presheaf.stalk hZ.1.genericPoint)
    ((π.fiber x).presheaf.stalk hZ.1.genericPoint)).toNat

/-- `d_x`: the greatest common divisor of the multiplicities of the irreducible components of
the fibre `Y_x`, the largest `d` dividing all of them (`0` for the empty fibre).
See more: milne-adt, p.326 (pdf p.334), before Theorem C.16.
Catalogue: nt-def-d-x-the-gcd-of-multiplicities-of-the-fibre-components. -/
noncomputable def Scheme.Hom.fiberMultiplicityGcd (π : Y ⟶ X) (x : X) : ℕ :=
  sSup {d : ℕ | ∀ (Z : Set (π.fiber x)) (hZ : Z ∈ irreducibleComponents (π.fiber x)),
    d ∣ π.fiberComponentMultiplicity x hZ}

/-- Classes of line bundles on the fibre `Y_x` at a geometric point `x` of `X` are *algebraically
equivalent* when they are joined by a chain of classes, each two neighbours of which are members of
one family: a line bundle on `T ×_X Y`, for a connected scheme `T` of finite type over the field of
`x`, restricted to two of its points. The classes equivalent to the trivial one are the geometric
points of the identity component of the Picard scheme of the fibre.
See more: milne-adt, p.326 (pdf p.334), prose.
Catalogue: nt-def-torsion-component-subsheaf-p-of-the-relative-picard-functor. -/
def _root_.ComplementaryLemmas.AlgebraicallyEquivalent (π : Y ⟶ X) {Ω : Type u} [Field Ω]
    (x : Spec (.of Ω) ⟶ X) : π.relativePicPresheaf.obj (op (Over.mk x)) →
      π.relativePicPresheaf.obj (op (Over.mk x)) → Prop :=
  Relation.EqvGen fun L M => ∃ (T : Scheme.{u}) (p : T ⟶ Spec (.of Ω))
    (s t : Over.mk x ⟶ Over.mk (p ≫ x)) (N : π.relativePicPresheaf.obj (op (Over.mk (p ≫ x)))),
    ConnectedSpace T ∧ LocallyOfFiniteType p ∧ QuasiCompact p ∧
    s.left ≫ p = 𝟙 _ ∧ t.left ≫ p = 𝟙 _ ∧
    π.relativePicPresheaf.map s.op N = L ∧ π.relativePicPresheaf.map t.op N = M

/-- The torsion-component subsheaf `P† ⊆ P`: `P†(X')` is the set of sections `ξ ∈ P(X')` which have
finite order in the component group `P_x/P_x°` of each fibre `P_x`. That is read at the geometric
points of `X'`: there `ξ` is the class of a line bundle `L` on the fibre of `Y`, some power `Lⁿ`,
`n > 0`, of which lies in the identity component, that is, is algebraically equivalent to `𝒪`. Where
infinitely many components of `X'` lie over `x` their orders may be unbounded.
See more: milne-adt, p.326 (pdf p.334), prose.
Catalogue: nt-def-torsion-component-subsheaf-p-of-the-relative-picard-functor. -/
def Scheme.Hom.relativePicardTorsion (π : Y ⟶ X) : Subfunctor π.relativePicard.obj where
  obj X' := {ξ | ∀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (x : Spec (.of Ω) ⟶ X)
    (y : Over.mk x ⟶ X'.unop), ∃ (L : (pullback x π).Modules) (hL : L.IsInvertible) (n : ℕ)
      (hn : (L.tensorPower n).IsInvertible), 0 < n ∧
      π.relativePicard.obj.map y.op ξ =
        (toSheafify (Scheme.etaleTopology.over X) π.relativePicPresheaf).app (op (Over.mk x))
          (Pic.mk L hL : (pullback x π).Pic) ∧
      ComplementaryLemmas.AlgebraicallyEquivalent π x (Pic.mk _ hn) (Pic.trivial _)}
  map i ξ hξ Ω _ _ x y := by
    obtain ⟨L, hL, n, hn, h0, h, h'⟩ := hξ Ω x (y ≫ i.unop)
    refine ⟨L, hL, n, hn, h0, ?_, h'⟩
    rw [← h, op_comp, Quiver.Hom.op_unop, Functor.map_comp_apply]

end AlgebraicGeometry
