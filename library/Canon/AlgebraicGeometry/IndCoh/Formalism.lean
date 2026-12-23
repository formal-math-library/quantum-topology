import Canon.AlgebraicGeometry.Prestack.QuasiCoherent.Perfect
import Canon.AlgebraicGeometry.IndCoh.ShriekPullback
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.CategoryTheory.Functor.KanExtension.Basic
import Mathlib.CategoryTheory.Limits.Shapes.IsTerminal
import Mathlib.CategoryTheory.MorphismProperty.Composition

universe w v u v₁ u₁ v₂ u₂

open CategoryTheory Limits Opposite

namespace AlgebraicGeometry

/-- The pushforward `f_*^IndCoh : IndCoh(Y₁) → IndCoh(Y₂)` on the maps `f` of a class
`schematic` (the source's schematic quasi-compact maps, closed under composition and containing
the identities), with unit and composition isomorphisms `(𝟙_X)_* ≃ 𝟭`, `(f ≫ g)_* ≃ g_* ∘ f_*`
subject to the associativity and unit laws of a pseudofunctor.
See more: Gaitsgory, Outline of the proof of the geometric Langlands conjecture for GL(2), §2.7.5,
unnumbered.
Catalogue: rt-con-exceptional-shriek-pullback-functor. -/
structure IndCohPushforward (𝒮 : Type u) [Category.{v} 𝒮] (cat : 𝒮 → Type u₁)
    [∀ X, Category.{v₁} (cat X)] (schematic : MorphismProperty 𝒮) [schematic.IsMultiplicative]
    where
  /-- `f_*^IndCoh` for `f` in `schematic`. -/
  push {X Y : 𝒮} (f : X ⟶ Y) (hf : schematic f) : cat X ⥤ cat Y
  /-- `(𝟙_X)_* ≃ 𝟭`. -/
  pushId (X : 𝒮) : push (𝟙 X) (schematic.id_mem X) ≅ 𝟭 (cat X)
  /-- `(f ≫ g)_* ≃ g_* ∘ f_*`. -/
  pushComp {X Y Z : 𝒮} (f : X ⟶ Y) (g : Y ⟶ Z) (hf : schematic f) (hg : schematic g) :
    push (f ≫ g) (schematic.comp_mem f g hf hg) ≅ push f hf ⋙ push g hg
  /-- Associativity of `pushComp`. -/
  pushComp_assoc {W X Y Z : 𝒮} (f : W ⟶ X) (g : X ⟶ Y) (h : Y ⟶ Z) (hf : schematic f)
    (hg : schematic g) (hh : schematic h) (M : cat W) :
    (pushComp (f ≫ g) h (schematic.comp_mem f g hf hg) hh).hom.app M ≫
        (push h hh).map ((pushComp f g hf hg).hom.app M) =
      eqToHom (by simp only [Category.assoc]) ≫
        (pushComp f (g ≫ h) hf (schematic.comp_mem g h hg hh)).hom.app M ≫
          (pushComp g h hg hh).hom.app ((push f hf).obj M)
  /-- Left unitality of `pushComp` with `pushId`. -/
  pushComp_id_left {X Y : 𝒮} (f : X ⟶ Y) (hf : schematic f) (M : cat X) :
    (pushComp (𝟙 X) f (schematic.id_mem X) hf).hom.app M ≫
        (push f hf).map ((pushId X).hom.app M) =
      eqToHom (by simp only [Category.id_comp, Functor.id_obj])
  /-- Right unitality of `pushComp` with `pushId`. -/
  pushComp_id_right {X Y : 𝒮} (f : X ⟶ Y) (hf : schematic f) (M : cat X) :
    (pushComp f (𝟙 Y) hf (schematic.id_mem Y)).hom.app M ≫
        (pushId Y).hom.app ((push f hf).obj M) =
      eqToHom (by simp only [Category.comp_id, Functor.id_obj])

variable {𝒮 : Type u} [Category.{v} 𝒮] {cat : 𝒮 → Type u₁} [∀ X, Category.{v₁} (cat X)]
  {schematic : MorphismProperty 𝒮} [schematic.IsMultiplicative]

/-- The `!`-pullback `f^! : IndCoh(Y₂) → IndCoh(Y₁)` for every map `f`, pseudofunctorial in `f`,
right adjoint to `f_*^IndCoh` for `f` (schematic) proper and left adjoint to `f_*^IndCoh` for `f`
an open embedding.
See more: Gaitsgory, Outline of the proof of the geometric Langlands conjecture for GL(2), §2.7.5,
unnumbered.
Catalogue: rt-con-exceptional-shriek-pullback-functor. -/
structure ExceptionalPullback (P : IndCohPushforward 𝒮 cat schematic)
    (proper isOpen : MorphismProperty 𝒮) where
  /-- `f^!`. -/
  shriek {X Y : 𝒮} (f : X ⟶ Y) : cat Y ⥤ cat X
  /-- `(𝟙_X)^! ≃ 𝟭`. -/
  shriekId (X : 𝒮) : shriek (𝟙 X) ≅ 𝟭 (cat X)
  /-- `(f ≫ g)^! ≃ f^! ∘ g^!`. -/
  shriekComp {X Y Z : 𝒮} (f : X ⟶ Y) (g : Y ⟶ Z) : shriek (f ≫ g) ≅ shriek g ⋙ shriek f
  /-- Associativity of `shriekComp`. -/
  shriekComp_assoc {W X Y Z : 𝒮} (f : W ⟶ X) (g : X ⟶ Y) (h : Y ⟶ Z) (M : cat Z) :
    (shriekComp (f ≫ g) h).hom.app M ≫ (shriekComp f g).hom.app ((shriek h).obj M) =
      eqToHom (by rw [Category.assoc]) ≫ (shriekComp f (g ≫ h)).hom.app M ≫
        (shriek f).map ((shriekComp g h).hom.app M)
  /-- Left unitality of `shriekComp` with `shriekId`. -/
  shriekComp_id_left {X Y : 𝒮} (f : X ⟶ Y) (M : cat Y) :
    (shriekComp (𝟙 X) f).hom.app M ≫ (shriekId X).hom.app ((shriek f).obj M) =
      eqToHom (by simp only [Category.id_comp, Functor.id_obj])
  /-- Right unitality of `shriekComp` with `shriekId`. -/
  shriekComp_id_right {X Y : 𝒮} (f : X ⟶ Y) (M : cat Y) :
    (shriekComp f (𝟙 Y)).hom.app M ≫ (shriek f).map ((shriekId Y).hom.app M) =
      eqToHom (by simp only [Category.comp_id, Functor.id_obj])
  /-- Proper maps are schematic. -/
  proper_le : proper ≤ schematic
  /-- Open embeddings are schematic. -/
  isOpen_le : isOpen ≤ schematic
  /-- `f_* ⊣ f^!` for `f` proper. -/
  adjProper {X Y : 𝒮} {f : X ⟶ Y} (hf : proper f) : P.push f (proper_le f hf) ⊣ shriek f
  /-- `j^! ⊣ j_*` for `j` an open embedding. -/
  adjOpen {X Y : 𝒮} {j : X ⟶ Y} (hj : isOpen j) : shriek j ⊣ P.push j (isOpen_le j hj)

/-- The dualizing sheaf `ω_X = p_X^!(k)`, `p_X : X → pt`, `k ∈ IndCoh(pt) = Vect` the ground field.
See more: Ben-Zvi–Sakellaridis–Venkatesh, Relative Langlands duality, §11.1.1, unnumbered.
Catalogue: rt-con-dualizing-sheaf. -/
def ExceptionalPullback.dualizingSheaf {P : IndCohPushforward 𝒮 cat schematic}
    {proper isOpen : MorphismProperty 𝒮} (E : ExceptionalPullback P proper isOpen) {pt : 𝒮}
    (hpt : IsTerminal pt) (k : cat pt) (X : 𝒮) : cat X :=
  (E.shriek (hpt.from X)).obj k

namespace ConnectiveCommAlgebraModel

variable {k : Type u} [Field k] (M : ConnectiveCommAlgebraModel k) (n : ℕ)

/-- `≤nSch^aff ⊆ Sch^aff`, the `n`-coconnective affine schemes, a full subcategory.
See more: Gaitsgory et al.,
[…] FLE,
§A.4.3, unnumbered.
Catalogue: rt-con-indcoh-2. -/
abbrev CoconnectiveAffine : Type (u + 1) := ObjectProperty.FullSubcategory (M.IsCoconnective n)

/-- `≤nSch^aff_ft ⊆ ≤nSch^aff`, the `n`-coconnective affine schemes of finite type.
See more: Gaitsgory et al.,
[…] FLE,
§A.4.3, unnumbered.
Catalogue: rt-con-indcoh-2. -/
def coconnectiveFiniteType : ObjectProperty (M.CoconnectiveAffine n) :=
  fun S => M.IsFiniteType S.obj

/-- `≤nIndCoh^! : (≤nSch^aff)ᵒᵖ → 𝒟` (`𝒟 = DGCat`): the left Kan extension of
`IndCoh : (≤nSch^aff_ft)ᵒᵖ → 𝒟` (with `!`-pullbacks) along `(≤nSch^aff_ft)ᵒᵖ ⊆ (≤nSch^aff)ᵒᵖ`,
`IndCoh^!(S) = colim_{S → S₀} IndCoh(S₀)`.
See more: Gaitsgory et al.,
[…] FLE,
§A.4.3, unnumbered.
Catalogue: rt-con-indcoh-2. -/
noncomputable def coconnectiveIndCohShriek {𝒟 : Type u₂} [Category.{v₂} 𝒟]
    (IndCoh : (ObjectProperty.FullSubcategory (M.coconnectiveFiniteType n))ᵒᵖ ⥤ 𝒟)
    [(M.coconnectiveFiniteType n).ι.op.HasLeftKanExtension IndCoh] :
    (M.CoconnectiveAffine n)ᵒᵖ ⥤ 𝒟 :=
  (M.coconnectiveFiniteType n).ι.op.leftKanExtension IndCoh

end ConnectiveCommAlgebraModel

end AlgebraicGeometry

/-- `A-mod^{f.g.} ⊆ A-mod`: the objects whose underlying `k`-complex (`U`) has finitely many
non-zero cohomologies, each finite-dimensional over `k`; in the source `A = k[ε]`.
See more: Gaitsgory, Recent progress in geometric Langlands theory (Séminaire Bourbaki), §3.2.1.
Catalogue: rt-def-mod-finite-dimensional-cohomology-k. -/
def CategoryTheory.Functor.finiteCohomology {k : Type u} [Field k] {𝒞 : Type u₂} [Category.{v₂} 𝒞]
    (U : 𝒞 ⥤ CochainComplex (ModuleCat.{u} k) ℤ) : ObjectProperty 𝒞 :=
  fun M => {n : ℤ | ¬ IsZero ((U.obj M).homology n)}.Finite ∧
    ∀ n, Module.Finite k ((U.obj M).homology n)
