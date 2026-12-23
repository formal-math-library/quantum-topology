import Canon.AlgebraicGeometry.EtaleCohomology.DirectImage
import Canon.AlgebraicGeometry.Perverse.Adic.Sheaf
import Canon.AlgebraicGeometry.Perverse.Weil
import Canon.AlgebraicGeometry.WeilConjectures.Weight
import Mathlib.AlgebraicGeometry.Sites.EtalePoint
import Mathlib.CategoryTheory.Linear.FunctorCategory
import Mathlib.CategoryTheory.MorphismProperty.OverAdjunction
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.Valuation.Basic

universe u

open CategoryTheory Limits Opposite Polynomial

/-- The weight pair `(v(α), v(q^n α⁻¹))` of `α` (pure of weight `n` relative to `q`) at a
(p-adic, p = char F_q) valuation `v` with rational values, normalised by `v(q) = 1` in the
statements; for `α ≠ 0` the two entries sum to `v(q^n) = n`. `α = 0` gives `(⊤, ⊤)`.
See more: Deligne, *La conjecture de Weil. II*, (3.3.7).
Catalogue: rt-con-weight-pair-attached-algebraic-number-valuation. -/
def AddValuation.weightPair {K : Type*} [Field K] (v : AddValuation K (WithTop ℚ)) (q : ℕ)
    (n : ℤ) (α : K) : WithTop ℚ × WithTop ℚ :=
  (v α, v ((q : K) ^ n / α))

/-- The weight-`n` part of the weight grading of an endomorphism `f` (a Frobenius) of a `K`-space:
the sum of the generalised kernels `⋃ₖ ker p(f)^k` over the monic irreducible `p ∈ K[X]` all of
whose roots in `K̄` are pure of weight `n` relative to `q` (`IsWeilNumber q n`), i.e. the sum of
the generalised eigenspaces of the eigenvalues `a` with `|conjugates of a| = q^{n/2}`
(Galois-invariant, so over `K = Q_ℓ` itself).
See more: Deligne, *La conjecture de Weil. II*, (5.3.2).
Catalogue: rt-def-weight-grading. -/
noncomputable def Module.End.frobeniusWeightSpace {K V : Type*} [Field K] [CharZero K]
    [AddCommGroup V] [Module K V] (f : Module.End K V) (q : ℕ) (n : ℤ) : Submodule K V :=
  ⨆ (p : K[X]) (_ : p.Monic ∧ Irreducible p ∧
      ∀ a ∈ p.aroots (AlgebraicClosure K), IsWeilNumber q n a),
    ⨆ k : ℕ, LinearMap.ker (aeval f p ^ k)

namespace ComplementaryLemmas

open AlgebraicGeometry

/-- An additive functor descends to the categories up to `ℓ`-isogeny.
See more: Deligne, *La conjecture de Weil. II*, §1.1.1 c). -/
noncomputable def mapIsogenies {C D : Type*} [Category* C] [Preadditive C] [Category* D]
    [Preadditive D] (F : C ⥤ D) [F.Additive] (ℓ : ℕ) :
    (MorphismProperty.isogenies C ℓ).Localization ⥤ (MorphismProperty.isogenies D ℓ).Localization :=
  Localization.Construction.lift (F ⋙ MorphismProperty.Q _) fun _ _ _ ⟨g, k, h₁, h₂⟩ =>
    Localization.inverts (MorphismProperty.Q _) (MorphismProperty.isogenies _ ℓ) _
      ⟨F.map g, k, by rw [← F.map_comp, h₁, F.map_nsmul, F.map_id],
        by rw [← F.map_comp, h₂, F.map_nsmul, F.map_id]⟩

variable {X : Scheme.{u}} {R : Type u} [CommRing R]

/-- The projective systems of presheaves of `R`-modules on `X_et` up to `ℓ`-isogeny, among
which the `ℓ`-adic sheaves are a full subcategory.
See more: Deligne, *La conjecture de Weil. II*, §1.1.1 c). -/
abbrev EtaleSystem (X : Scheme.{u}) (R : Type u) [CommRing R] (ℓ : ℕ) :=
  (MorphismProperty.isogenies (ℕᵒᵖ ⥤ X.Etaleᵒᵖ ⥤ ModuleCat.{u} R) ℓ).Localization

/-- The projective system of an `ℓ`-adic sheaf.
See more: Deligne, *La conjecture de Weil. II*, §1.1.1 c). -/
noncomputable def toEtaleSystem (I : Ideal R) (ℓ : ℕ) :
    Scheme.EConstructibleSheaf X I ℓ ⥤ EtaleSystem X R ℓ :=
  have : (ObjectProperty.ι (Scheme.constructibleAdicSystems X I) ⋙
    (Functor.whiskeringRight _ _ _).obj (sheafToPresheaf X.smallEtaleTopology _)).Additive := ⟨rfl⟩
  mapIsogenies (ObjectProperty.ι _ ⋙ (Functor.whiskeringRight _ _ _).obj (sheafToPresheaf _ _)) ℓ

/-- The direct image `φ_*` of projective systems, level by level.
See more: Deligne, *La conjecture de Weil. II*, Définition (1.1.10)(i), p. 151. -/
noncomputable def systemDirectImage (φ : X ⟶ X) (R : Type u) [CommRing R] (ℓ : ℕ) :
    EtaleSystem X R ℓ ⥤ EtaleSystem X R ℓ :=
  have : ((Functor.whiskeringRight ℕᵒᵖ _ _).obj
    (φ.etaleDirectImage (ModuleCat.{u} R))).Additive := ⟨rfl⟩
  mapIsogenies ((Functor.whiskeringRight _ _ _).obj (φ.etaleDirectImage (ModuleCat.{u} R))) ℓ

end ComplementaryLemmas

namespace AlgebraicGeometry.Scheme

variable {X : Scheme.{u}} (φ : X ⟶ X) (R : Type u) [CommRing R]

set_option backward.isDefEq.respectTransparency.types false in
/-- The pushforward `φ_* P : U ↦ P(U ×_{X,φ} X)` of a presheaf on the small étale site of `X`.
See more: Deligne, *La conjecture de Weil. II*, Définition (1.1.10)(i), p. 151.
Catalogue: rt-def-weil-sheaf. -/
noncomputable def etalePushforward {A : Type*} [Category A] (P : X.Etaleᵒᵖ ⥤ A) :
    X.Etaleᵒᵖ ⥤ A :=
  (MorphismProperty.Over.pullback (@AlgebraicGeometry.Etale : MorphismProperty Scheme.{u}) ⊤ φ :
    X.Etale ⥤ X.Etale).op ⋙ P

/-- A lax Weil sheaf on `X = X₀ ⊗ F̄_q` for the Frobenius `φ : X ⟶ X`: an étale sheaf `F` of
`R`-modules with a morphism `α : F ⟶ φ_* F` (adjoint to `φ^* F ⟶ F`).
See more: Arinkin–Gaitsgory–Kazhdan–Raskin–Rozenblyum–Varshavsky, *The stack of local systems with
restricted variation and geometric Langlands theory with nilpotent singular support*, §22.1.2,
unnumbered.
Catalogue: rt-def-weil-sheaf. -/
structure LaxWeilSheaf where
  /-- the underlying étale sheaf -/
  sheaf : Sheaf X.smallEtaleTopology (ModuleCat.{u} R)
  /-- the Frobenius structure `α : F ⟶ φ_* F` -/
  frob : sheaf.obj ⟶ etalePushforward φ sheaf.obj

variable {φ R}

set_option backward.isDefEq.respectTransparency.types false in
/-- A morphism of lax Weil sheaves `(F, α_F) ⟶ (G, α_G)`: a morphism of étale sheaves
`f : F ⟶ G` compatible with the Frobenius structures, `α_F ≫ φ_* f = f ≫ α_G`.
See more: Arinkin–Gaitsgory–Kazhdan–Raskin–Rozenblyum–Varshavsky, *The stack of local systems with
restricted variation and geometric Langlands theory with nilpotent singular support*, §22.1.2,
unnumbered.
Catalogue: rt-def-weil-sheaf. -/
@[ext]
structure LaxWeilSheaf.Hom (F G : LaxWeilSheaf φ R) where
  /-- the underlying morphism of étale sheaves -/
  hom : F.sheaf ⟶ G.sheaf
  /-- `f` commutes with the Frobenius structures: `α_F ≫ φ_* f = f ≫ α_G` -/
  comm : F.frob ≫ Functor.whiskerLeft (MorphismProperty.Over.pullback
      (@AlgebraicGeometry.Etale : MorphismProperty Scheme.{u}) ⊤ φ : X.Etale ⥤ X.Etale).op
        hom.hom = hom.hom ≫ G.frob

set_option backward.isDefEq.respectTransparency.types false in
/-- The category of lax Weil sheaves for `φ`, with the morphisms `LaxWeilSheaf.Hom`.
See more: Arinkin–Gaitsgory–Kazhdan–Raskin–Rozenblyum–Varshavsky, *The stack of local systems with
restricted variation and geometric Langlands theory with nilpotent singular support*, §22.1.2,
unnumbered.
Catalogue: rt-def-weil-sheaf. -/
@[simps id_hom comp_hom]
instance LaxWeilSheaf.instCategory : Category (LaxWeilSheaf φ R) where
  Hom := LaxWeilSheaf.Hom
  id F := ⟨𝟙 _, by ext U : 2; exact Category.comp_id _⟩
  comp f g := ⟨f.hom ≫ g.hom, by
    ext U : 2
    have h₁ := congrArg (fun h => h.app U) f.comm
    have h₂ := congrArg (fun h => h.app U) g.comm
    simp only [NatTrans.comp_app, Functor.whiskerLeft_app] at h₁ h₂ ⊢
    rw [ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app, NatTrans.comp_app]
    exact (Category.assoc _ _ _).symm.trans <| (congrArg (· ≫ _) h₁).trans <|
      (Category.assoc _ _ _).trans <| (congrArg (_ ≫ ·) h₂).trans (Category.assoc _ _ _).symm⟩

section Weil

variable (φ) (I : Ideal R) (ℓ : ℕ)

/-- A Weil sheaf on `X = X₀ ⊗ F̄_q`: an `ℓ`-adic sheaf `F` with an isomorphism `F ≅ φ_* F` for the
Frobenius `φ : X ⟶ X`, the action of `Fr_q` on `F` (equivalently `φ^* F ≅ F`). Here `F` is an
`E`-constructible sheaf for a finite extension `E` of `Q_ℓ`, with `R = 𝒪_E` and `I = ℓ𝒪_E`: a
projective system of constructible sheaves of `R / Iⁿ`-modules, up to `ℓ`-isogeny. A Weil sheaf over
`Q̄_ℓ` is one over some `E ⊂ Q̄_ℓ`, as for `QlbarConstructibleSheaf`.
See more: Bernstein, *Algebraic theory of D-modules*, Lecture 6, Stop 4, unnumbered.
See more: Deligne, *La conjecture de Weil. II*, Définition (1.1.10)(i), p. 151.
See more: Frenkel–Gaitsgory–Vilonen, *Whittaker patterns*, §0.3, unnumbered.
Catalogue: rt-def-weil-sheaf. -/
structure StrictWeilSheaf where
  /-- the underlying `ℓ`-adic sheaf -/
  sheaf : EConstructibleSheaf X I ℓ
  /-- the Frobenius structure `F ≅ φ_* F` -/
  frob : (ComplementaryLemmas.toEtaleSystem I ℓ).obj sheaf ≅
    (ComplementaryLemmas.systemDirectImage φ R ℓ).obj ((ComplementaryLemmas.toEtaleSystem I ℓ).obj sheaf)

variable {φ I ℓ}

/-- A morphism of Weil sheaves `(F, α_F) ⟶ (G, α_G)`: a morphism `f : F ⟶ G` of `ℓ`-adic
sheaves compatible with the Frobenius structures, `α_F ≫ φ_* f = f ≫ α_G`.
See more: Deligne, *La conjecture de Weil. II*, Définition (1.1.10)(i), p. 151.
Catalogue: rt-def-weil-sheaf. -/
@[ext]
structure StrictWeilSheaf.Hom (F G : StrictWeilSheaf φ I ℓ) where
  /-- the underlying morphism of `ℓ`-adic sheaves -/
  hom : F.sheaf ⟶ G.sheaf
  /-- `f` commutes with the Frobenius structures -/
  comm : F.frob.hom ≫ (ComplementaryLemmas.systemDirectImage φ R ℓ).map
      ((ComplementaryLemmas.toEtaleSystem I ℓ).map hom) =
    (ComplementaryLemmas.toEtaleSystem I ℓ).map hom ≫ G.frob.hom

/-- The category of Weil sheaves for `φ`, with the morphisms `StrictWeilSheaf.Hom`.
See more: Deligne, *La conjecture de Weil. II*, Définition (1.1.10)(i), p. 151.
Catalogue: rt-def-weil-sheaf. -/
@[simps id_hom comp_hom]
noncomputable instance StrictWeilSheaf.instCategory : Category (StrictWeilSheaf φ I ℓ) where
  Hom := StrictWeilSheaf.Hom
  id F := ⟨𝟙 _, by simp⟩
  comp f g := ⟨f.hom ≫ g.hom, by simp [reassoc_of% f.comm, g.comm]⟩

end Weil

set_option backward.isDefEq.respectTransparency false in
/-- The Frobenius `F_x̄ → (φ_*F)_x̄ → F_x̄` on the stalk at a geometric point `x̄` fixed by `φ`; the
second map sends the germ at `(U, u)` to the germ at `(U ×_{X,φ} X, (u, x̄))`.
See more: Arinkin–Gaitsgory–Kazhdan–Raskin–Rozenblyum–Varshavsky, *The stack of local systems with
restricted variation and geometric Langlands theory with nilpotent singular support*, §22.1.4,
unnumbered.
Catalogue: rt-def-trace-function-weil-sheaf. -/
noncomputable def LaxWeilSheaf.stalkFrobenius (W : LaxWeilSheaf φ R) {Ω : Type u} [Field Ω]
    [IsSepClosed Ω] (x : Spec (.of Ω) ⟶ X) (hx : x ≫ φ = x) :
    (pointSmallEtale x).presheafFiber.obj W.sheaf.obj ⟶
      (pointSmallEtale x).presheafFiber.obj W.sheaf.obj :=
  (pointSmallEtale x).presheafFiber.map W.frob ≫ (pointSmallEtale x).presheafFiberDesc
    (fun U u => (pointSmallEtale x).toPresheafFiber
      ((MorphismProperty.Over.pullback (@AlgebraicGeometry.Etale : MorphismProperty Scheme.{u}) ⊤
        φ : X.Etale ⥤ X.Etale).obj U)
      (Over.homMk (pullback.lift u.left x (by rw [hx]; exact Over.w u)) (pullback.lift_snd _ _ _))
      W.sheaf.obj)
    (fun U V f u => by
      refine ((pointSmallEtale x).toPresheafFiber_w ((MorphismProperty.Over.pullback
        (@AlgebraicGeometry.Etale : MorphismProperty Scheme.{u}) ⊤ φ : X.Etale ⥤ X.Etale).map f)
          _ W.sheaf.obj).trans ?_
      have h : ∀ {A B : X.Etale} (g : A ⟶ B) (e : (pointSmallEtale x).fiber.obj A),
          ((pointSmallEtale x).fiber.map g e).left = e.left ≫ g.left := fun _ _ => rfl
      congr 1
      apply Over.OverMorphism.ext
      apply pullback.hom_ext <;>
        simp only [Over.mk_left, Functor.id_obj, Functor.const_obj_obj, h, Etale.forget_obj_left,
          Over.homMk_left, MorphismProperty.Over.pullback_map_left, Category.assoc, limit.lift_π,
          PullbackCone.mk_π_app, limit.lift_π_assoc, cospan_left])

/-- The trace function `funct(F, α)` of a lax Weil sheaf: at a geometric point `x̄` with
`x̄ ≫ φ = x̄` (here `φ` is the Frobenius coming from an `F_q`-structure `X₀`), the trace of the
Frobenius on the stalk `F_x̄`.
See more: Arinkin–Gaitsgory–Kazhdan–Raskin–Rozenblyum–Varshavsky, *The stack of local systems with
restricted variation and geometric Langlands theory with nilpotent singular support*, §22.1.4,
unnumbered.
Catalogue: rt-def-trace-function-weil-sheaf. -/
noncomputable def LaxWeilSheaf.traceFunction (W : LaxWeilSheaf φ R) (Ω : Type u) [Field Ω]
    [IsSepClosed Ω] (x : {x : Spec (.of Ω) ⟶ X // x ≫ φ = x}) : R :=
  LinearMap.trace R _ (W.stalkFrobenius x.1 x.2).hom

end AlgebraicGeometry.Scheme
