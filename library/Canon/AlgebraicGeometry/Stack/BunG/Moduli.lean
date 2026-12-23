import Canon.AlgebraicGeometry.Group.Torsor.Associated
import Canon.AlgebraicGeometry.Stack.BunG.LevelStructure
import Mathlib.CategoryTheory.Bicategory.Basic
import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Monoidal.NaturalTransformation
import Mathlib.Data.List.Forall2
import Mathlib.RingTheory.DedekindDomain.Ideal.Basic
import Mathlib.RingTheory.FractionalIdeal.Inverse

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory

namespace AlgebraicGeometry

variable {X S : Scheme.{u}}

/-- `Bun_G^{levelD}`: `(T, P)` in `Bun_𝒢` with a section of `P` over `D ⊗ (X ×_S T) = D ×_S T`.
See more: gaitsgory-contractibility-rational-maps, §4.1.11, unnumbered.
Catalogue: rt-def-moduli-stack-bundles-level-structure. -/
structure Bun.LevelAt (p : X ⟶ S) (𝒢 : Over X) [GrpObj 𝒢] (D : Over X) where
  /-- The underlying point `(T, P)` of `Bun_𝒢`. -/
  toBun : Bun p 𝒢
  /-- The trivialization: a section of `P` over `D ×_S T`. -/
  triv : D ⊗ (Over.pullback p).obj toBun.base ⟶ toBun.torsor.tot
  triv_proj : triv ≫ toBun.torsor.proj = snd _ _

/-- Morphisms of `Bun_G^{levelD}`: morphisms of `Bun_𝒢` preserving the trivializations.
See more: gaitsgory-contractibility-rational-maps, §4.1.11, unnumbered.
Catalogue: rt-def-moduli-stack-bundles-level-structure. -/
instance (p : X ⟶ S) (𝒢 : Over X) [GrpObj 𝒢] (D : Over X) : Category (Bun.LevelAt p 𝒢 D) where
  Hom a b := {f : a.toBun ⟶ b.toBun //
    a.triv ≫ Bun.Hom.tot f = (D ◁ (Over.pullback p).map (Bun.Hom.base f)) ≫ b.triv}
  id a := ⟨𝟙 a.toBun, by
    change a.triv ≫ 𝟙 _ = (D ◁ (Over.pullback p).map (𝟙 _)) ≫ a.triv
    simp only [Category.comp_id, CategoryTheory.Functor.map_id, whiskerLeft_id, Category.id_comp]⟩
  comp {a b c} f g := ⟨f.1 ≫ g.1, by
    change a.triv ≫ (Bun.Hom.tot f.1 ≫ Bun.Hom.tot g.1) =
      (D ◁ (Over.pullback p).map (Bun.Hom.base f.1 ≫ Bun.Hom.base g.1)) ≫ c.triv
    rw [Functor.map_comp, MonoidalCategory.whiskerLeft_comp, Category.assoc, ← g.2,
      reassoc_of% f.2]⟩
  id_comp f := Subtype.ext (Category.id_comp f.1)
  comp_id f := Subtype.ext (Category.comp_id f.1)
  assoc f g h := Subtype.ext (Category.assoc f.1 g.1 h.1)

/-- The structure map `Bun_G^{levelD} → Bun_G`, `(T, P, triv) ↦ (T, P)`, forgetting the level
structure.
See more: gaitsgory-contractibility-rational-maps, §4.1.11, unnumbered.
Catalogue: rt-def-moduli-stack-bundles-level-structure. -/
def Bun.LevelAt.forget (p : X ⟶ S) (𝒢 : Over X) [GrpObj 𝒢] (D : Over X) :
    Bun.LevelAt p 𝒢 D ⥤ Bun p 𝒢 where
  obj a := a.toBun
  map f := f.1

/-- Restriction of level structures along `i : D ⟶ D'`: `Bun_G^{levelD'} → Bun_G^{levelD}`,
the section over `D' ×_S T` precomposed with `i ×_S T`.
See more: beilinson-drinfeld-hitchin, §2.3.1.
Catalogue: rt-con-moduli-g-bundles-level-formal-trivialization-structure. -/
def Bun.LevelAt.restrict (p : X ⟶ S) (𝒢 : Over X) [GrpObj 𝒢] {D D' : Over X} (i : D ⟶ D') :
    Bun.LevelAt p 𝒢 D' ⥤ Bun.LevelAt p 𝒢 D where
  obj a := ⟨a.toBun, (i ▷ _) ≫ a.triv, by rw [Category.assoc, a.triv_proj, whiskerRight_snd]⟩
  map {a b} f := ⟨f.1, by
    change ((i ▷ _) ≫ a.triv) ≫ Bun.Hom.tot f.1 =
      (D ◁ (Over.pullback p).map (Bun.Hom.base f.1)) ≫ (i ▷ _) ≫ b.triv
    rw [Category.assoc, f.2, whisker_exchange_assoc]⟩

/-- `Bun_{G,nx}`: level structure on the divisor `nx = V(I_x^n)` of `x : S ⟶ X` (`n = 0`:
`V(⊤) = ∅`, `Bun_{G,0x} = Bun_G`; `V(I_x^{n+1}) = x^{(n)}`, so `Bun_{G,x} = lim_n` is
`Bun.LevelStructure`).
See more: beilinson-drinfeld-hitchin, §2.3.1.
Catalogue: rt-con-moduli-g-bundles-level-formal-trivialization-structure. -/
abbrev Bun.LevelMultiple (p : X ⟶ S) (𝒢 : Over X) [GrpObj 𝒢] (x : S ⟶ X) (n : ℕ) :=
  Bun.LevelAt p 𝒢 ((Scheme.IdealSheafData.subschemeFunctor X).obj (Opposite.op (x.ker ^ n)))

/-- The affine projection `Bun_{G,(n+1)x} → Bun_{G,nx}`: restriction along the closed immersion
`nx = V(I_x^n) ⊂ V(I_x^{n+1}) = (n+1)x`.
See more: beilinson-drinfeld-hitchin, §2.3.1.
Catalogue: rt-con-moduli-g-bundles-level-formal-trivialization-structure. -/
def Bun.LevelMultiple.restrictSucc (p : X ⟶ S) (𝒢 : Over X) [GrpObj 𝒢] (x : S ⟶ X) (n : ℕ) :
    Bun.LevelMultiple p 𝒢 x (n + 1) ⥤ Bun.LevelMultiple p 𝒢 x n :=
  Bun.LevelAt.restrict p 𝒢 ((Scheme.IdealSheafData.subschemeFunctor X).map
    (homOfLE (Scheme.IdealSheafData.le_def.2 fun U => by
      simpa only [Scheme.IdealSheafData.ideal_pow, Pi.pow_apply] using
        Ideal.pow_le_pow_right (I := x.ker.ideal U) (by omega))).op)

/-- The torsor induced from `Q` along `μ : 𝒢 → 𝒢'` (`O(μ)`: `Q` the frame torsor of `O_{ℙ¹}(1)`,
`μ : 𝔾_m → T ⊂ G`): a `𝒢'`-torsor `P` with a `μ`-equivariant `Q → P` over `Y`, i.e. `P ≅ μ_* Q`.
See more: zhu-intro-affine-grassmannians, p. 33, prose.
Catalogue: rt-con-g-bundle-o-point-o-bun-g. -/
structure Scheme.Torsor.Induced {Z : Scheme.{u}} {𝒢 𝒢' : Over Z} [GrpObj 𝒢] [GrpObj 𝒢']
    (μ : 𝒢 ⟶ 𝒢') [IsMonHom μ] {Y : Over Z} (Q : Scheme.Torsor 𝒢 Y) where
  /-- The induced torsor `P = μ_* Q`. -/
  torsor : Scheme.Torsor 𝒢' Y
  /-- The map `Q → μ_* Q`, `q ↦ [q, 1]`. -/
  map : Q.tot ⟶ torsor.tot
  map_proj : map ≫ torsor.proj = Q.proj
  map_smul : ModObj.smul (M := 𝒢) (X := Q.tot) ≫ map =
    (μ ⊗ₘ map) ≫ ModObj.smul (M := 𝒢') (X := torsor.tot)

/-- The point `[O(μ)] ∈ Bun_G(T)` of a torsor induced on `X ×_S T`.
See more: zhu-intro-affine-grassmannians, p. 33, prose.
Catalogue: rt-con-g-bundle-o-point-o-bun-g. -/
def Scheme.Torsor.Induced.point {p : X ⟶ S} {𝒢 𝒢' : Over X} [GrpObj 𝒢] [GrpObj 𝒢']
    {μ : 𝒢 ⟶ 𝒢'} [IsMonHom μ] {T : Over S} {Q : Scheme.Torsor 𝒢 ((Over.pullback p).obj T)}
    (E : Scheme.Torsor.Induced μ Q) : Bun p 𝒢' :=
  ⟨T, E.torsor⟩

end AlgebraicGeometry

open TensorProduct in
/-- `ω_(K\Y)` on a chart `Spec A ⊂ Y` (`Y` smooth over `k`, `𝔨 = Lie K`): `det` of the pulled-back
cotangent complex `[Ω_Y → 𝔨^* ⊗ 𝒪_Y]`,
`det Ω_{A/k} ⊗ (det 𝔨^*)^{-1} = det Ω_{A/k} ⊗_A (A ⊗_k det 𝔨)`.
See more: beilinson-drinfeld-hitchin, §7.14.3, unnumbered.
Catalogue: rt-def-pullback-dualizing-line-bundle. -/
abbrev KaehlerDifferential.quotientDualizing (k A 𝔨 : Type*) [Field k] [CommRing A] [Algebra k A]
    [AddCommGroup 𝔨] [Module k 𝔨] :=
  (⋀[A]^(Module.finrank A Ω[A⁄k]) Ω[A⁄k]) ⊗[A] (A ⊗[k] (⋀[k]^(Module.finrank k 𝔨) 𝔨))

/-- The degree `dim K\Y = dim Y - dim K` in which the graded line `ω_(K\Y)` sits.
See more: beilinson-drinfeld-hitchin, §7.14.3, unnumbered.
Catalogue: rt-def-pullback-dualizing-line-bundle. -/
def KaehlerDifferential.quotientDualizingDegree (k A 𝔨 : Type*) [Field k] [CommRing A]
    [Algebra k A] [AddCommGroup 𝔨] [Module k 𝔨] : ℤ :=
  (Module.finrank A Ω[A⁄k] : ℤ) - Module.finrank k 𝔨

/-- `Sym^r` of the affine curve `Spec A` (`A` Dedekind): nonzero ideals with `r` prime factors
(with multiplicity), i.e. effective divisors of degree `r` over `k = k̄`.
See more: ben-zvi-sakellaridis-venkatesh-relative, §10.6.2, unnumbered.
Catalogue: rt-con-tautological-map-symmetric-powers-curve-bun-gm. -/
def Ideal.EffectiveDivisor (A : Type*) [CommRing A] [IsDedekindDomain A] (r : ℕ) : Type _ :=
  {I : Ideal A // I ≠ ⊥ ∧ Multiset.card (UniqueFactorizationMonoid.normalizedFactors I) = r}

/-- `π_r : Sym^r → Bun_{𝔾_m}`, `D ↦ O(D) = I⁻¹ ⊂ K` (with its canonical rational section `1`).
See more: ben-zvi-sakellaridis-venkatesh-relative, §10.6.2, unnumbered.
Catalogue: rt-con-tautological-map-symmetric-powers-curve-bun-gm. -/
def Ideal.EffectiveDivisor.lineBundle {A : Type*} [CommRing A] [IsDedekindDomain A] {r : ℕ}
    (K : Type*) [Field K] [Algebra A K] [IsFractionRing A K] (D : Ideal.EffectiveDivisor A r) :
    FractionalIdeal (nonZeroDivisors A) K :=
  (D.1 : FractionalIdeal (nonZeroDivisors A) K)⁻¹

namespace CategoryTheory

variable {C D E : Type*} [Category C] [Category D] [Category E] [MonoidalCategory C]
  [MonoidalCategory D] [MonoidalCategory E] [SymmetricCategory C] [SymmetricCategory D]
  [SymmetricCategory E]

/-- `Maps(Rep(G), H)^rigid(S)` (`u = Id ⊗ oblv_H`, `φ : Rep(G) → Vect → QCoh(S)` the fibre functor):
symmetric monoidal `F : Rep(G) → QCoh(S) ⊗ H` with a monoidal identification `u ∘ F ≅ φ`.
See more: agkrrv-restricted-variation, §1.8.4, unnumbered.
Catalogue: rt-def-rigidified-prestack-maps-h-rigid. -/
structure Functor.RigidifiedMaps (u : D ⥤ E) [u.Braided] (φ : C ⥤ E) [φ.Braided] where
  /-- The symmetric monoidal functor `F`. -/
  functor : C ⥤ D
  [braided : functor.Braided]
  /-- The identification `u ∘ F ≅ φ`. -/
  iso : functor ⋙ u ≅ φ
  isMonoidal : NatTrans.IsMonoidal iso.hom

attribute [instance] Functor.RigidifiedMaps.braided

/-- Morphisms of `Maps(Rep(G), H)^rigid(S)`: monoidal `F → F'` compatible with the identifications.
See more: agkrrv-restricted-variation, §1.8.4, unnumbered.
Catalogue: rt-def-rigidified-prestack-maps-h-rigid. -/
instance (u : D ⥤ E) [u.Braided] (φ : C ⥤ E) [φ.Braided] :
    Category (Functor.RigidifiedMaps u φ) where
  Hom a b := {τ : a.functor ⟶ b.functor //
    NatTrans.IsMonoidal τ ∧ Functor.whiskerRight τ u ≫ b.iso.hom = a.iso.hom}
  id a := ⟨𝟙 _, inferInstance, by simp only [Functor.whiskerRight_id', Category.id_comp]⟩
  comp f g := ⟨f.1 ≫ g.1, haveI := f.2.1; haveI := g.2.1; inferInstance, by
    rw [Functor.whiskerRight_comp, Category.assoc, g.2.2, f.2.2]⟩
  id_comp f := Subtype.ext (Category.id_comp f.1)
  comp_id f := Subtype.ext (Category.comp_id f.1)
  assoc f g h := Subtype.ext (Category.assoc f.1 g.1 h.1)

/-- `[m,n]~`, co-representing `S ↦ Seq_m(Seq_n(S))`: objects `0, …, n`; a 1-morphism `i → j` is a
string of `j - i` steps, each one of the `m + 1` arrows of a chain `0 ⇒ 1 ⇒ ⋯ ⇒ m` of 2-cells.
See more: gaitsgory-rozenblyum-vol1, §2.6.2.
Catalogue: rt-con-co-representing-objects-m-n-2-cat. -/
structure SqTilde (m n : ℕ) where
  /-- The object `i ∈ {0, …, n}`. -/
  as : Fin (n + 1)

/-- A 1-morphism `i → j` of `[m,n]~`: the labels of its `j - i` steps.
See more: gaitsgory-rozenblyum-vol1, §2.6.2.
Catalogue: rt-con-co-representing-objects-m-n-2-cat. -/
@[ext]
structure SqTilde.Hom {m n : ℕ} (a b : SqTilde m n) where
  /-- The labels of the steps `i → i + 1 → ⋯ → j`. -/
  cells : List (Fin (m + 1))
  length_eq : (a.as : ℕ) + cells.length = b.as

/-- 2-morphisms of `[m,n]~`: `f ≤ g` when every label of `f` is at most the label of `g`.
See more: gaitsgory-rozenblyum-vol1, §2.6.2.
Catalogue: rt-con-co-representing-objects-m-n-2-cat. -/
instance {m n : ℕ} (a b : SqTilde m n) : Preorder (SqTilde.Hom a b) where
  le f g := List.Forall₂ (· ≤ ·) f.cells g.cells
  le_refl f := List.forall₂_same.2 fun _ _ => le_rfl
  le_trans _ _ _ h₁ h₂ := List.forall₂_iff_get.2 ⟨h₁.length_eq.trans h₂.length_eq,
    fun _ hf hh => (h₁.get hf (hf.trans_eq h₁.length_eq)).trans (h₂.get _ hh)⟩

/-- `[m,n]~` as a locally thin strict 2-category.
See more: gaitsgory-rozenblyum-vol1, §2.6.2.
Catalogue: rt-con-co-representing-objects-m-n-2-cat. -/
instance (m n : ℕ) : Bicategory (SqTilde m n) where
  Hom := SqTilde.Hom
  id a := ⟨[], rfl⟩
  comp f g := ⟨f.cells ++ g.cells, by
    rw [List.length_append, ← add_assoc, f.length_eq, g.length_eq]⟩
  homCategory a b := Preorder.smallCategory (SqTilde.Hom a b)
  whiskerLeft f _ _ η := homOfLE (List.rel_append (le_refl (α := SqTilde.Hom _ _) f) (leOfHom η))
  whiskerRight η h := homOfLE (List.rel_append (leOfHom η) (le_refl (α := SqTilde.Hom _ _) h))
  associator _ _ _ := eqToIso (SqTilde.Hom.ext (List.append_assoc _ _ _))
  leftUnitor _ := eqToIso (SqTilde.Hom.ext (List.nil_append _))
  rightUnitor _ := eqToIso (SqTilde.Hom.ext (List.append_nil _))
  whiskerLeft_id := by intros; exact Subsingleton.elim _ _
  whiskerLeft_comp := by intros; exact Subsingleton.elim _ _
  id_whiskerLeft := by intros; exact Subsingleton.elim _ _
  comp_whiskerLeft := by intros; exact Subsingleton.elim _ _
  id_whiskerRight := by intros; exact Subsingleton.elim _ _
  comp_whiskerRight := by intros; exact Subsingleton.elim _ _
  whiskerRight_id := by intros; exact Subsingleton.elim _ _
  whiskerRight_comp := by intros; exact Subsingleton.elim _ _
  whisker_assoc := by intros; exact Subsingleton.elim _ _
  whisker_exchange := by intros; exact Subsingleton.elim _ _
  pentagon := by intros; exact Subsingleton.elim _ _
  triangle := by intros; exact Subsingleton.elim _ _

end CategoryTheory
