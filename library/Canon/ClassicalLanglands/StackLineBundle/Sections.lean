/-
Global sections of modules on a stack over a scheme, and modules pulled back from a scheme.
-/
import Canon.ClassicalLanglands.StackLineBundle
import Canon.ClassicalLanglands.VectorBundle

/-!
# Global sections and descent of modules on a stack

A global section of a module on a stack gives a section at every point, compatible with the
comparison maps. A map `q` from a stack to a scheme pulls modules on the scheme back to the stack.

## Main definitions

* `AlgebraicGeometry.StackModule.sections L`: the global sections `H⁰(Y, L)`.
* `AlgebraicGeometry.StackModule.ofScheme q hq M`: the inverse image of `M` along `q`.
* `AlgebraicGeometry.StackModule.IdentifiesSections`: sections of a descended module agree.
-/

noncomputable section

universe u v v' w w'

open CategoryTheory Limits

namespace AlgebraicGeometry

open scoped Classical ZeroObject in
/-- The module `M` itself if it is quasi-coherent, and zero otherwise. -/
def Scheme.Modules.orZero {X : Scheme.{u}} (M : X.Modules) : X.Modules :=
  if M.IsQuasicoherent then M else 0

theorem Scheme.Modules.orZero_eq {X : Scheme.{u}} (M : X.Modules) [M.IsQuasicoherent] :
    M.orZero = M :=
  if_pos ‹_›

instance {X : Scheme.{u}} (M : X.Modules) : M.orZero.IsQuasicoherent := by
  rw [Scheme.Modules.orZero]
  split_ifs with h
  · exact h
  · exact Scheme.Modules.isQuasicoherent_of_isZero (isZero_zero _)

namespace StackModule

variable {B : Scheme.{u}} {Y : Type w} [Category.{v} Y] {π : Y ⥤ Over B}

/-- The functions on `B` act on the sections at a point through the structure map. -/
instance moduleSections (L : StackModule π) (y : Y) : Module Γ(B, ⊤) Γ(L.obj y, ⊤) :=
  Module.compHom _ (π.obj y).hom.appTop.hom

theorem smul_def (L : StackModule π) (y : Y) (r : Γ(B, ⊤)) (s : Γ(L.obj y, ⊤)) :
    r • s = (π.obj y).hom.appTop.hom r • s :=
  rfl

/-- The **global sections** `H⁰(Y, L)` of a module on a stack: a section on the base of every
point, taken to one another by the comparison maps, as a module over the functions on `B`.

See more: standard notion (global sections of a quasi-coherent sheaf on a stack) -/
def sections (L : StackModule π) : Submodule Γ(B, ⊤) (∀ y, Γ(L.obj y, ⊤)) where
  carrier := {s | ∀ (a b : Y) (f : a ⟶ b),
    (L.map f).app ⊤ (Scheme.Modules.pullbackSec (π.map f).left (L.obj b) ⊤ (s b)) = s a}
  zero_mem' a b f := by
    show (L.map f).app ⊤ (Scheme.Modules.pullbackSec (π.map f).left (L.obj b) ⊤ 0) = 0
    rw [map_zero]; exact map_zero _
  add_mem' {s t} hs ht a b f := by
    show (L.map f).app ⊤ (Scheme.Modules.pullbackSec (π.map f).left (L.obj b) ⊤ (s b + t b)) =
      s a + t a
    rw [map_add, ← hs a b f, ← ht a b f]; exact map_add _ _ _
  smul_mem' r s hs a b f := by
    show (L.map f).app ⊤ (Scheme.Modules.pullbackSec (π.map f).left (L.obj b) ⊤ (r • s b)) =
      r • s a
    rw [smul_def, smul_def, Scheme.Modules.pullbackSec_smul, ← hs a b f]
    refine ((Scheme.Modules.Hom.app_smul (L.map f) _ _)).trans (congrArg (· • _) ?_)
    rw [← Over.w (π.map f), Scheme.Hom.comp_appTop]
    rfl

/-- The comparison maps between the inverse images of a module on `X` along maps over `B` compose. -/
theorem map_comparison_comp_over {X S T U : Over B} (M : X.left.Modules) {p : S ⟶ X} {q : T ⟶ X}
    {r : U ⟶ X} {φ : S ⟶ T} {ψ : T ⟶ U} {χ : S ⟶ U} (hp : φ ≫ q = p) (hq : ψ ≫ r = q)
    (hχ : φ ≫ ψ = χ) (ep : CommaMorphism.left (φ ≫ q) = CommaMorphism.left p)
    (eq : CommaMorphism.left (ψ ≫ r) = CommaMorphism.left q) (eχ : φ.left ≫ ψ.left = χ.left)
    (er : CommaMorphism.left (χ ≫ r) = CommaMorphism.left p) :
    (Scheme.Modules.pullback φ.left).map
          ((Scheme.Modules.pullbackComp ψ.left r.left).hom.app M ≫
              (Scheme.Modules.pullbackCongr eq).hom.app M :
            (Scheme.Modules.pullback ψ.left).obj ((Scheme.Modules.pullback r.left).obj M) ⟶
              (Scheme.Modules.pullback q.left).obj M) ≫
        ((Scheme.Modules.pullbackComp φ.left q.left).hom.app M ≫
            (Scheme.Modules.pullbackCongr ep).hom.app M :
          (Scheme.Modules.pullback φ.left).obj ((Scheme.Modules.pullback q.left).obj M) ⟶
            (Scheme.Modules.pullback p.left).obj M) =
      (Scheme.Modules.pullbackComp φ.left ψ.left).hom.app
          ((Scheme.Modules.pullback r.left).obj M) ≫
        (Scheme.Modules.pullbackCongr eχ).hom.app ((Scheme.Modules.pullback r.left).obj M) ≫
          ((Scheme.Modules.pullbackComp χ.left r.left).hom.app M ≫
              (Scheme.Modules.pullbackCongr er).hom.app M :
            (Scheme.Modules.pullback χ.left).obj ((Scheme.Modules.pullback r.left).obj M) ⟶
              (Scheme.Modules.pullback p.left).obj M) := by
  subst hp hq hχ
  exact FurtherNotions.PullbackCoherence.map_comparison_comp M _ _ _ _

/-- A map `q` from a stack to a scheme is compatible with the maps of bases that arrows give. -/
theorem left_map_comp {X : Over B} {q : ∀ y, π.obj y ⟶ X}
    (hq : ∀ {a b} (f : a ⟶ b), π.map f ≫ q b = q a) {a b : Y} (f : a ⟶ b) :
    CommaMorphism.left (π.map f ≫ q b) = CommaMorphism.left (q a) :=
  congrArg CommaMorphism.left (hq f)

/-- The comparison maps of the inverse image of a module on a scheme compose. -/
theorem ofQuasicoherent_map_comp {X : Over B} {q : ∀ y, π.obj y ⟶ X}
    (hq : ∀ {a b} (f : a ⟶ b), π.map f ≫ q b = q a) (M : X.left.Modules) {a b c : Y} (f : a ⟶ b)
    (g : b ⟶ c) :
    (Scheme.Modules.pullback (π.map f).left).map
          ((Scheme.Modules.pullbackComp (π.map g).left (q c).left).hom.app M ≫
              (Scheme.Modules.pullbackCongr (left_map_comp @hq g)).hom.app M :
            (Scheme.Modules.pullback (π.map g).left).obj
                ((Scheme.Modules.pullback (q c).left).obj M) ⟶
              (Scheme.Modules.pullback (q b).left).obj M) ≫
        ((Scheme.Modules.pullbackComp (π.map f).left (q b).left).hom.app M ≫
            (Scheme.Modules.pullbackCongr (left_map_comp @hq f)).hom.app M :
          (Scheme.Modules.pullback (π.map f).left).obj
              ((Scheme.Modules.pullback (q b).left).obj M) ⟶
            (Scheme.Modules.pullback (q a).left).obj M) =
      (Scheme.Modules.pullbackComp (π.map f).left (π.map g).left).hom.app
          ((Scheme.Modules.pullback (q c).left).obj M) ≫
        (Scheme.Modules.pullbackCongr (show (π.map f).left ≫ (π.map g).left =
            (π.map (f ≫ g)).left by simp)).hom.app ((Scheme.Modules.pullback (q c).left).obj M) ≫
          ((Scheme.Modules.pullbackComp (π.map (f ≫ g)).left (q c).left).hom.app M ≫
              (Scheme.Modules.pullbackCongr (left_map_comp @hq (f ≫ g))).hom.app M :
            (Scheme.Modules.pullback (π.map (f ≫ g)).left).obj
                ((Scheme.Modules.pullback (q c).left).obj M) ⟶
              (Scheme.Modules.pullback (q a).left).obj M) :=
  map_comparison_comp_over M (hq f) (hq g) (π.map_comp f g).symm _ _ _ _

/-- The inverse image on a stack `π : Y ⥤ Over B` of a quasi-coherent module `M` on the scheme `X`
over `B` along a map `q` from the stack to `X`. -/
def ofQuasicoherent {X : Over B} (q : ∀ y, π.obj y ⟶ X)
    (hq : ∀ {a b} (f : a ⟶ b), π.map f ≫ q b = q a) (M : X.left.Modules) [M.IsQuasicoherent] :
    StackModule π where
  obj y := (Scheme.Modules.pullback (q y).left).obj M
  map {_ b} f :=
    (Scheme.Modules.pullbackComp (π.map f).left (q b).left).hom.app M ≫
      (Scheme.Modules.pullbackCongr (left_map_comp @hq f)).hom.app M
  isIso_map _ := inferInstance
  map_comp := @ofQuasicoherent_map_comp _ _ _ _ _ _ @hq M

/-- The inverse image on a stack `π : Y ⥤ Over B` of a quasi-coherent module `M` on the scheme `X`
over `B` along a map `q` from the stack to `X`.

See more: standard textbooks
Convention: if `M` is not quasi-coherent, it is replaced by zero. -/
def ofScheme {X : Over B} (q : ∀ y, π.obj y ⟶ X) (hq : ∀ {a b} (f : a ⟶ b), π.map f ≫ q b = q a)
    (M : X.left.Modules) : StackModule π :=
  ofQuasicoherent q hq M.orZero

theorem ofScheme_eq {X : Over B} (q : ∀ y, π.obj y ⟶ X)
    (hq : ∀ {a b} (f : a ⟶ b), π.map f ≫ q b = q a) (M : X.left.Modules) [M.IsQuasicoherent] :
    ofScheme q hq M = ofQuasicoherent q hq M := by
  have key (N : X.left.Modules) [N.IsQuasicoherent] (h : N = M) :
      ofQuasicoherent q hq N = ofQuasicoherent q hq M := by
    subst h
    rfl
  exact key _ M.orZero_eq

variable {Z : Type w'} [Category.{v'} Z]

/-- The sections of the quasi-coherent module `M` on a scheme are identified with those of the
module `L` on a stack whose inverse image agrees with that of `M`: each global section of `L`
restricts along `F` to the image of exactly one section of `M`, and each section of `M` arises so
from exactly one. -/
def IdentifiesQuasicoherent (L : StackModule π) (F : Z ⥤ Y) {X : Over B}
    (q : ∀ z, (F ⋙ π).obj z ⟶ X) (hq : ∀ {a b} (f : a ⟶ b), (F ⋙ π).map f ≫ q b = q a)
    (M : X.left.Modules) [M.IsQuasicoherent] (i : ofQuasicoherent q hq M ≅ L.pullback F) : Prop :=
  (∀ σ ∈ L.sections, ∃! s : Γ(M, ⊤), ∀ z,
      (i.hom.app z).app ⊤ (Scheme.Modules.pullbackSec (q z).left M ⊤ s) = σ (F.obj z)) ∧
    ∀ s : Γ(M, ⊤), ∃! σ, σ ∈ L.sections ∧ ∀ z,
      (i.hom.app z).app ⊤ (Scheme.Modules.pullbackSec (q z).left M ⊤ s) = σ (F.obj z)

/-- Let `F` be a map to the stack `π` from a stack with a map `q` to the scheme `X`, and let `i`
identify the inverse image of a quasi-coherent module `M` on `X` with that of the module `L` on `π`.
The spaces of sections **are identified** through `i` if each global section of `L` restricts along
`F` to the image of exactly one section of `M`, and each section of `M` arises so from exactly one.

See more: standard notion (comparison of the sections of a descended line bundle)
Convention: if `M` is not quasi-coherent, it is replaced by zero. -/
def IdentifiesSections (L : StackModule π) (F : Z ⥤ Y) {X : Over B}
    (q : ∀ z, (F ⋙ π).obj z ⟶ X) (hq : ∀ {a b} (f : a ⟶ b), (F ⋙ π).map f ≫ q b = q a)
    (M : X.left.Modules) (i : ofScheme q hq M ≅ L.pullback F) : Prop :=
  L.IdentifiesQuasicoherent F q hq M.orZero i

theorem identifiesSections_iff_identifiesQuasicoherent {L : StackModule π} {F : Z ⥤ Y} {X : Over B}
    {q : ∀ z, (F ⋙ π).obj z ⟶ X} {hq : ∀ {a b} (f : a ⟶ b), (F ⋙ π).map f ≫ q b = q a}
    {M : X.left.Modules} [M.IsQuasicoherent] {i : ofScheme q hq M ≅ L.pullback F} :
    L.IdentifiesSections F q hq M i ↔
      L.IdentifiesQuasicoherent F q hq M (eqToIso (ofScheme_eq q hq M).symm ≪≫ i) := by
  have key (N : X.left.Modules) [N.IsQuasicoherent] (h : N = M)
      (j : ofQuasicoherent q hq N ≅ L.pullback F)
      (e : ofQuasicoherent q hq M = ofQuasicoherent q hq N) :
      L.IdentifiesQuasicoherent F q hq N j ↔
        L.IdentifiesQuasicoherent F q hq M (eqToIso e ≪≫ j) := by
    subst h
    rw [eqToIso_refl, Iso.refl_trans]
  exact key _ M.orZero_eq i _

end StackModule

end AlgebraicGeometry

end
