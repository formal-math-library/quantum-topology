import Canon.AlgebraicTopology.Spectrum.Symmetric.CofiberSequence
import Canon.AlgebraicTopology.Spectrum.Symmetric.SimplicialEnrichment
import Mathlib.CategoryTheory.Limits.Comma
import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
import Mathlib.CategoryTheory.Functor.OfSequence
import Mathlib.SetTheory.Cardinal.Basic
import Mathlib.Topology.Homotopy.Contractible

universe u v w

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

namespace SSet.SymmetricSpectrum

/-- The underlying set `∐ₙ ∐ₖ (Evₙ X)ₖ` of a symmetric spectrum: all simplices of all levels.
See more: Hovey–Shipley–Smith, Symmetric spectra, p. 30, prose.
Catalogue: ht-def-cardinality-of-a-symmetric-spectrum. -/
abbrev Simplices (X : SSet.SymmetricSpectrum.{u}) : Type u :=
  Σ n : ℕ, Σ k : ℕ, (X.X n).obj (op ⦋k⦌)

/-- The cardinality `|∐ₙ ∐ₖ (Evₙ X)ₖ|` of a symmetric spectrum; it is always infinite.
See more: Hovey–Shipley–Smith, Symmetric spectra, p. 30, prose.
Catalogue: ht-def-cardinality-of-a-symmetric-spectrum. -/
noncomputable def cardinality (X : SSet.SymmetricSpectrum.{u}) : Cardinal.{u} :=
  Cardinal.mk X.Simplices

/-- A symmetric spectrum of simplicial sets is countable if its set of simplices
`X.Simplices` is countable.
See more: Schwede, Symmetric spectra, p. 64, prose (before Proposition 4.8).
Catalogue: ht-def-countable-symmetric-spectrum-of-simplicial-sets. -/
def IsCountable (X : SSet.SymmetricSpectrum.{u}) : Prop := Countable X.Simplices

end SSet.SymmetricSpectrum

namespace PointedSSet

/-- The map `Map_{S∗}(V, X) → Map_{S∗}(U, Y)`, `φ ↦ g ∘ φ ∘ (f × Δ[k])`, restricting along
`f : U → V` and composing with `g : X → Y`.
See more: Hovey–Shipley–Smith, Symmetric spectra, Definition 3.3.4.
Catalogue: ht-con-the-corner-map-map-f-g-for-pointed-simplicial-sets. -/
def mappingSpaceMap {U V X Y : PointedSSet.{u}} (f : U ⟶ V) (g : X ⟶ Y) :
    mappingSpace V X ⟶ mappingSpace U Y :=
  Under.homMk
    { app _ := ↾fun φ => ⟨(f.right ▷ _) ≫ φ.1 ≫ g.right, by
        have h : V.hom ▷ _ ≫ φ.1 = toUnit _ ≫ X.hom := φ.2
        change U.hom ▷ _ ≫ _ = _
        rw [← comp_whiskerRight_assoc, Under.w f, reassoc_of% h, Under.w g]⟩
      naturality _ _ θ := by
        ext φ
        apply Subtype.ext
        change (f.right ▷ _) ≫ ((V.right ◁ SSet.stdSimplex.map θ.unop) ≫ φ.1) ≫ g.right =
          (U.right ◁ SSet.stdSimplex.map θ.unop) ≫ (f.right ▷ _) ≫ φ.1 ≫ g.right
        rw [whisker_exchange_assoc, Category.assoc] }
    (by
      ext k x
      apply Subtype.ext
      change (f.right ▷ _) ≫ (toUnit _ ≫ X.hom) ≫ g.right = toUnit _ ≫ Y.hom
      rw [Category.assoc, Under.w g, ← Category.assoc, comp_toUnit])

/-- The mapping-space bifunctor `Map_{S∗}(−, −) : S∗ᵒᵖ ⥤ S∗ ⥤ S∗`.
See more: Hovey–Shipley–Smith, Symmetric spectra, Definition 3.3.4.
Catalogue: ht-con-the-corner-map-map-f-g-for-pointed-simplicial-sets. -/
def mappingSpaceFunctor : PointedSSet.{u}ᵒᵖ ⥤ PointedSSet.{u} ⥤ PointedSSet.{u} where
  obj V :=
    { obj X := mappingSpace V.unop X
      map g := mappingSpaceMap (𝟙 _) g
      map_id _ := by
        ext k φ; apply Subtype.ext
        change (_ ▷ _) ≫ φ.1 ≫ 𝟙 _ = φ.1
        simp only [Under.id_right, id_whiskerRight, Category.comp_id, Category.id_comp]
      map_comp g g' := by
        ext k φ; apply Subtype.ext
        change (_ ▷ _) ≫ φ.1 ≫ (g ≫ g').right =
          (_ ▷ _) ≫ ((_ ▷ _) ≫ φ.1 ≫ g.right) ≫ g'.right
        simp only [Under.id_right, id_whiskerRight, Under.comp_right, Category.id_comp,
          Category.assoc] }
  map f :=
    { app X := mappingSpaceMap f.unop (𝟙 X)
      naturality _ _ g := by
        ext k φ; apply Subtype.ext
        change (_ ▷ _) ≫ ((_ ▷ _) ≫ φ.1 ≫ g.right) ≫ 𝟙 _ =
          (_ ▷ _) ≫ ((_ ▷ _) ≫ φ.1 ≫ 𝟙 _) ≫ g.right
        simp only [Under.id_right, id_whiskerRight, Category.id_comp, Category.comp_id,
          Category.assoc] }
  map_id _ := by
    ext X k φ; apply Subtype.ext
    change (_ ▷ _) ≫ φ.1 ≫ 𝟙 _ = φ.1
    simp only [unop_id, Under.id_right, id_whiskerRight, Category.comp_id, Category.id_comp]
  map_comp _ _ := by
    ext X k φ; apply Subtype.ext
    change (_ ▷ _) ≫ φ.1 ≫ 𝟙 _ = (_ ▷ _) ≫ ((_ ▷ _) ≫ φ.1 ≫ 𝟙 _) ≫ 𝟙 _
    simp only [unop_comp, Under.comp_right, comp_whiskerRight, Category.comp_id, Category.assoc]

/-- The corner map `Map⟨f,g⟩ : Map(V, X) → Map(U, X) ×_{Map(U, Y)} Map(V, Y)` of `f : U → V` and
`g : X → Y`, induced by the square of `f*` and `g_*`: the Leibniz pullback of `Map_{S∗}(−, −)`.
See more: Hovey–Shipley–Smith, Symmetric spectra, Definition 3.3.4.
Catalogue: ht-con-the-corner-map-map-f-g-for-pointed-simplicial-sets. -/
noncomputable def cornerMap {U V X Y : PointedSSet.{u}} (f : U ⟶ V) (g : X ⟶ Y) :
    Arrow PointedSSet.{u} :=
  (mappingSpaceFunctor.{u}.leibnizPullback.obj (op (Arrow.mk f))).obj (Arrow.mk g)

end PointedSSet

namespace SSet.SymmetricSpectrum

open PointedSSet

/-- The corner map `Hom⟨f,g⟩ : Hom(V, X) → Hom(U, X) ×_{Hom(U, Y)} Hom(V, Y)` of `f : U → V` in
`S∗` and `g : X → Y` in `Sp^Σ`, by prolongation: a map of spectra from the power `X^V` to a
spectrum `P` with based `Pₙ ≅ Map(U, Xₙ) ×_{Map(U, Yₙ)} Map(V, Yₙ)`, level `n` being `Map⟨f, gₙ⟩`,
whose projections to `X^U` and `Y^V` are maps of spectra.
See more: Hovey–Shipley–Smith, Symmetric spectra, §3.3, unnumbered
(paragraph before Proposition 3.3.5).
Catalogue: ht-con-the-corner-map-hom-f-g-for-a-simplicial-map-and-a-symmetric. -/
structure CornerHom {U V : PointedSSet.{u}} {X Y : SSet.SymmetricSpectrum.{u}} (f : U ⟶ V)
    (g : X ⟶ Y) where
  /-- The power `X^V`, the source of `Hom⟨f,g⟩`. -/
  powVX : X.Power V
  /-- The power `X^U`, the target of the first projection. -/
  powUX : X.Power U
  /-- The power `Y^V`, the target of the second projection. -/
  powVY : Y.Power V
  /-- The target `P`, the pullback `X^U ×_{Y^U} Y^V`. -/
  target : SSet.SymmetricSpectrum.{u}
  /-- The based isomorphisms `Pₙ ≅ Map(U, Xₙ) ×_{Map(U, Yₙ)} Map(V, Yₙ)`. -/
  iso (n : ℕ) : target.level n ≅
    (Functor.PullbackObjObj.ofHasPullback mappingSpaceFunctor f (Under.homMk (Hom.app g n)
      (g.base n) : X.level n ⟶ Y.level n)).pt
  /-- The first projection `P → X^U`, a map of spectra. -/
  fst : target ⟶ powUX.spectrum
  /-- The second projection `P → Y^V`, a map of spectra. -/
  snd : target ⟶ powVY.spectrum
  /-- Levelwise, the first projection is the pullback's `Map(U, Xₙ)`-projection. -/
  fst_app (n : ℕ) : Under.homMk (Hom.app fst n) (fst.base n) ≫ (powUX.iso n).hom =
    (iso n).hom ≫ (Functor.PullbackObjObj.ofHasPullback mappingSpaceFunctor f _).fst
  /-- Levelwise, the second projection is the pullback's `Map(V, Yₙ)`-projection. -/
  snd_app (n : ℕ) : Under.homMk (Hom.app snd n) (snd.base n) ≫ (powVY.iso n).hom =
    (iso n).hom ≫ (Functor.PullbackObjObj.ofHasPullback mappingSpaceFunctor f _).snd
  /-- The map `Hom⟨f,g⟩ : X^V → P`, levelwise `Map⟨f, gₙ⟩`. -/
  hom : powVX.spectrum ⟶ target
  /-- Levelwise, `Hom⟨f,g⟩` is the corner map `Map⟨f, gₙ⟩`. -/
  hom_app (n : ℕ) : Under.homMk (Hom.app hom n) (hom.base n) ≫ (iso n).hom =
    (powVX.iso n).hom ≫ (cornerMap f (Under.homMk (Hom.app g n) (g.base n) :
      X.level n ⟶ Y.level n)).hom

end SSet.SymmetricSpectrum

namespace SymmetricSpectrum

/-- The inputs of Schwede's Ω-spectrum replacement on a category `C` of symmetric spectra of
spaces, not formalized in this library, each pinned through the levels `Xₘ` (based spaces with `Σₘ`-actions and
structure maps `σₘ : Xₘ ∧ S¹ → Xₘ₊₁`): free spectra `F_mSⁿ` (maps `F_mSⁿ → X` are based maps
`Sⁿ → Xₘ`), `λⁿₘ : F_{m+1}S^{n+1} → F_mSⁿ` (adjoint to the wedge summand inclusion
`S^{n+1} → (F_mSⁿ)_{m+1}` of the identity), cones `A → CA` (levelwise the reduced cone
`[0,1] ∧ Aₘ = C(id_{Aₘ})` with `A` at the free end `1` and structure maps `[0,1] ∧ σₘ`), `sh`
(`(sh X)ₘ = X₁₊ₘ`), `Ω` (`(ΩX)ₘ = Map∗(S¹, Xₘ)`) and `λ̃_A : A → Ω(sh A)` of (4.16).
The `Σₘ`-actions fix basepoints, iterated structure maps are `Σₘ × Σₙ`-equivariant, and the
structure maps and actions of `CA`, `sh X` and `ΩX` are pinned as above. This is an axiomatic
interface of ours, not Schwede's category `Sp`; `(ΩX)ₘ → Map∗(S¹, Xₘ)` is a continuous bijection
that is a homeomorphism after k-ification.
Not claimed: an instance on the symmetric spectra of spaces of `Basic`.
See more: Schwede, Symmetric spectra, p. 79, prose, before (4.38).
See more: Schwede, Symmetric spectra, (4.16).
Catalogue: ht-con-the-spectrum-km-n-representing-the-n-th-homotopy-group-of-th. -/
structure ReplacementSetting (C : Type u) [Category.{v} C] where
  /-- The level functor `X ↦ Xₘ` to spaces. -/
  level (m : ℕ) : C ⥤ TopCat.{w}
  /-- The basepoint of `Xₘ`. -/
  base (m : ℕ) (X : C) : (level m).obj X
  /-- Maps of spectra are levelwise based. -/
  map_base (m : ℕ) {X Y : C} (f : X ⟶ Y) : (level m).map f (base m X) = base m Y
  /-- The action of `γ ∈ Σₘ` on `Xₘ` (a group action by `act_one`, `act_mul`). -/
  act (m : ℕ) (X : C) (γ : Equiv.Perm (Fin m)) : C((level m).obj X, (level m).obj X)
  /-- Maps of spectra are levelwise equivariant. -/
  act_natural (m : ℕ) {X Y : C} (f : X ⟶ Y) (γ : Equiv.Perm (Fin m)) (x : (level m).obj X) :
    (level m).map f (act m X γ x) = act m Y γ ((level m).map f x)
  /-- The identity of `Σₘ` acts as the identity. -/
  act_one (m : ℕ) (X : C) : act m X 1 = ContinuousMap.id _
  /-- `act` is an action: `(γ * γ') · x = γ · (γ' · x)`. -/
  act_mul (m : ℕ) (X : C) (γ γ' : Equiv.Perm (Fin m)) :
    act m X (γ * γ') = (act m X γ).comp (act m X γ')
  /-- The structure map `σₘ : Xₘ ∧ S¹ → Xₘ₊₁`, read on `Xₘ × S¹`. -/
  σ (m : ℕ) (X : C) : C((level m).obj X × OnePoint.sphere 1, (level (m + 1)).obj X)
  /-- `σₘ` sends `∗ × S¹` to the basepoint. -/
  σ_base (m : ℕ) (X : C) (t : OnePoint.sphere 1) : σ m X (base m X, t) = base (m + 1) X
  /-- `σₘ` sends `Xₘ × ∞` to the basepoint. -/
  σ_infty (m : ℕ) (X : C) (x : (level m).obj X) : σ m X (x, OnePoint.infty) = base (m + 1) X
  /-- Maps of spectra commute with the structure maps. -/
  σ_natural (m : ℕ) {X Y : C} (f : X ⟶ Y) (x : (level m).obj X) (t : OnePoint.sphere 1) :
    (level (m + 1)).map f (σ m X (x, t)) = σ m Y ((level m).map f x, t)
  /-- The free spectrum `F_mSⁿ`. -/
  free (m n : ℕ) : C
  /-- Freeness: maps `F_mSⁿ → X` are the based maps `Sⁿ → Xₘ`. -/
  freeEquiv (m n : ℕ) (X : C) :
    (free m n ⟶ X) ≃ {φ : C(OnePoint.sphere n, (level m).obj X) // φ OnePoint.infty = base m X}
  /-- The freeness bijection is natural in `X`. -/
  freeEquiv_comp (m n : ℕ) {X Y : C} (φ : free m n ⟶ X) (f : X ⟶ Y) :
    (freeEquiv m n Y (φ ≫ f)).1 = ((level m).map f).hom.comp (freeEquiv m n X φ).1
  /-- The map `λⁿₘ : F_{m+1}S^{n+1} → F_mSⁿ`. -/
  lambda (m n : ℕ) : free (m + 1) (n + 1) ⟶ free m n
  /-- `λⁿₘ` is adjoint to the identity summand `S^{n+1} = Sⁿ ∧ S¹ → (F_mSⁿ)_{m+1}`, namely
  `σₘ ∘ (ι ∧ S¹)` with `ι : Sⁿ → (F_mSⁿ)ₘ` adjoint to the identity of `F_mSⁿ`. -/
  lambda_spec (m n : ℕ) (x : OnePoint.sphere n) (t : OnePoint.sphere 1) :
    (freeEquiv (m + 1) (n + 1) (free m n) (lambda m n)).1 (OnePoint.sphereSmash n 1 (x, t)) =
      σ m (free m n) ((freeEquiv m n (free m n) (𝟙 _)).1 x, t)
  /-- The cone functor `A ↦ CA = A ∧ [0,1]`. -/
  cone : C ⥤ C
  /-- The inclusion `A → CA` of the free end. -/
  coneIncl : 𝟭 C ⟶ cone
  /-- The cone is levelwise contractible. -/
  contractible_cone (m : ℕ) (A : C) : ContractibleSpace ((level m).obj (cone.obj A))
  /-- `(CA)ₘ = [0,1] ∧ Aₘ`: level `m` of the cone is the reduced mapping cone `C(id_{Aₘ})`
  (`[0,1]` based at `0`, the free end at `1`). -/
  coneLevel (m : ℕ) (A : C) : (level m).obj (cone.obj A) ≃ₜ
    ContinuousMap.ReducedCone (ContinuousMap.id ((level m).obj A)) (base m A)
  /-- Under `coneLevel`, the cone inclusion `A → CA` is `mappingConeIncl`, `a ↦ [a] = 1 ∧ a`. -/
  coneLevel_coneIncl (m : ℕ) (A : C) (a : (level m).obj A) :
    coneLevel m A ((level m).map (coneIncl.app A) a) = ContinuousMap.mappingConeIncl _ _ a
  /-- `coneLevel` is natural: `(C f)ₘ` is `[0,1] ∧ fₘ`. -/
  coneLevel_natural (m : ℕ) {A B : C} (f : A ⟶ B) (t : unitInterval) (a : (level m).obj A) :
    coneLevel m B ((level m).map (cone.map f) ((coneLevel m A).symm (Quot.mk _ (.inl (t, a))))) =
      Quot.mk _ (.inl (t, (level m).map f a))
  /-- The structure maps of `CA` are `[0,1] ∧ σₘ`: `σₘ(t ∧ a, s) = t ∧ σₘ(a, s)`. -/
  coneLevel_σ (m : ℕ) (A : C) (t : unitInterval) (a : (level m).obj A) (s : OnePoint.sphere 1) :
    coneLevel (m + 1) A (σ m (cone.obj A) ((coneLevel m A).symm (Quot.mk _ (.inl (t, a))), s)) =
      Quot.mk _ (.inl (t, σ m A (a, s)))
  /-- The shift functor `sh`. -/
  shift : C ⥤ C
  /-- `(sh X)ₘ = X₁₊ₘ` (the space `Xₘ₊₁`). -/
  shiftLevel (m : ℕ) (X : C) : (level m).obj (shift.obj X) ≃ₜ (level (m + 1)).obj X
  /-- The identification `(sh X)ₘ = X₁₊ₘ` is natural. -/
  shiftLevel_natural (m : ℕ) {X Y : C} (f : X ⟶ Y) (x : (level m).obj (shift.obj X)) :
    shiftLevel m Y ((level m).map (shift.map f) x) = (level (m + 1)).map f (shiftLevel m X x)
  /-- The loop functor `Ω`. -/
  loop : C ⥤ C
  /-- `(ΩX)ₘ = Map∗(S¹, Xₘ)` as sets, the target with the compact-open topology. -/
  loopLevel (m : ℕ) (X : C) : (level m).obj (loop.obj X) ≃
    {γ : C(OnePoint.sphere 1, (level m).obj X) // γ OnePoint.infty = base m X}
  /-- The identification `(ΩX)ₘ = Map∗(S¹, Xₘ)` is natural. -/
  loopLevel_natural (m : ℕ) {X Y : C} (f : X ⟶ Y) (z : (level m).obj (loop.obj X)) :
    (loopLevel m Y ((level m).map (loop.map f) z)).1 =
      ((level m).map f).hom.comp (loopLevel m X z).1
  /-- The map `λ̃_X : X → Ω(sh X)` of (4.16). -/
  lambdaTilde : 𝟭 C ⟶ shift ⋙ loop
  /-- `λ̃_X` is adjoint to `χ_{m,1} ∘ σₘ : Xₘ ∧ S¹ → Xₘ₊₁ = (sh X)ₘ`. -/
  lambdaTilde_spec (m : ℕ) (X : C) (x : (level m).obj X) (t : OnePoint.sphere 1) :
    (loopLevel m (shift.obj X) ((level m).map (lambdaTilde.app X) x)).1 t =
      (shiftLevel m X).symm (act (m + 1) X (Equiv.Perm.blockShuffle m 1) (σ m X (x, t)))
  /-- `loopLevel` is continuous. -/
  continuous_loopLevel (m : ℕ) (X : C) : Continuous (loopLevel m X)
  /-- `loopLevel` is a homeomorphism after k-ification (the inverse is continuous there). -/
  continuous_loopLevel_symm (m : ℕ) (X : C) : @Continuous _ _
    (TopologicalSpace.compactlyGenerated.{w} {γ : C(OnePoint.sphere 1, (level m).obj X) //
      γ OnePoint.infty = base m X})
      (TopologicalSpace.compactlyGenerated.{w} ((level m).obj (loop.obj X))) (loopLevel m X).symm
  /-- `Σₘ` fixes the basepoint of `Xₘ`. -/
  act_base (m : ℕ) (X : C) (γ : Equiv.Perm (Fin m)) : act m X γ (base m X) = base m X
  /-- The iterated structure map `σⁿ : Xₘ ∧ Sⁿ → Xₘ₊ₙ` is `Σₘ × Σₙ`-equivariant. -/
  iter_equivariant (m n : ℕ) (X : C) (γ : Equiv.Perm (Fin m)) (τ : Equiv.Perm (Fin n))
      (x : (level m).obj X) (p : OnePoint.sphere n) :
    _root_.SymmetricSpectrum.iterStructureMap (X := fun k => (level k).obj X) (fun k => base k X)
        (fun k y t => σ k X (y, t)) m n (act m X γ x) (OnePoint.sphereAct n τ p) =
      act (m + n) X (Equiv.Perm.blockSum m n (γ, τ))
        (_root_.SymmetricSpectrum.iterStructureMap (X := fun k => (level k).obj X)
          (fun k => base k X) (fun k y t => σ k X (y, t)) m n x p)
  /-- `Σₘ` acts on `(CA)ₘ = [0,1] ∧ Aₘ` as `[0,1] ∧ act`. -/
  cone_act (m : ℕ) (A : C) (γ : Equiv.Perm (Fin m)) (t : unitInterval) (a : (level m).obj A) :
    coneLevel m A (act m (cone.obj A) γ ((coneLevel m A).symm (Quot.mk _ (.inl (t, a))))) =
      Quot.mk _ (.inl (t, act m A γ a))
  /-- The structure map of `sh X` is `σ₁₊ₘ` under `(sh X)ₘ = X₁₊ₘ`. -/
  shift_σ (m : ℕ) (X : C) (x : (level m).obj (shift.obj X)) (t : OnePoint.sphere 1) :
    shiftLevel (m + 1) X (σ m (shift.obj X) (x, t)) = σ (m + 1) X (shiftLevel m X x, t)
  /-- `Σₘ` acts on `(sh X)ₘ = X₁₊ₘ` through `1 × − : Σₘ → Σ₁₊ₘ`. -/
  shift_act (m : ℕ) (X : C) (γ : Equiv.Perm (Fin m)) (x : (level m).obj (shift.obj X)) :
    shiftLevel m X (act m (shift.obj X) γ x) = act (m + 1) X
      ((finCongr (Nat.add_comm 1 m)).permCongr (Equiv.Perm.blockSum 1 m (1, γ))) (shiftLevel m X x)
  /-- The structure map of `ΩX` is `(ω, t) ↦ (s ↦ σₘ(ω s, t))` under `(ΩX)ₘ = Map∗(S¹, Xₘ)`. -/
  loop_σ (m : ℕ) (X : C) (z : (level m).obj (loop.obj X)) (t s : OnePoint.sphere 1) :
    (loopLevel (m + 1) X (σ m (loop.obj X) (z, t))).1 s = σ m X ((loopLevel m X z).1 s, t)
  /-- `Σₘ` acts on `(ΩX)ₘ = Map∗(S¹, Xₘ)` pointwise. -/
  loop_act (m : ℕ) (X : C) (γ : Equiv.Perm (Fin m)) (z : (level m).obj (loop.obj X))
      (s : OnePoint.sphere 1) :
    (loopLevel m X (act m (loop.obj X) γ z)).1 s = act m X γ ((loopLevel m X z).1 s)

namespace ReplacementSetting

variable {C : Type u} [Category.{v} C] (S : ReplacementSetting.{u, v, w} C) [HasPushouts C]

/-- `K_{m,n}`, the mapping cone `F_mSⁿ ∪_{λ} C(F_{m+1}S^{n+1})` of `λⁿₘ`.
See more: Schwede, Symmetric spectra, p. 79, prose, before (4.38).
Catalogue: ht-con-the-spectrum-km-n-representing-the-n-th-homotopy-group-of-th. -/
noncomputable def K (m n : ℕ) : C :=
  pushout (S.coneIncl.app (S.free (m + 1) (n + 1))) (S.lambda m n)

variable [HasCoproducts.{v} C]

/-- Coning off all maps from a family `A`: `X ↦ C(ev : ⋁_{i} ⋁_{f : A i → X} A i → X)`,
the pushout of `ev` and the cone inclusion; `φ` sends the summand of `f` to that of `φ ∘ f`.
See more: Schwede, Symmetric spectra, p. 79, prose, after (4.38).
Catalogue: ht-con-coning-off-all-maps-from-km-n-the-spectra-gx-and-g-x. -/
noncomputable def coneOff {ι : Type} (A : ι → C) : C ⥤ C where
  obj X := pushout (S.coneIncl.app (∐ fun p : Σ i, A i ⟶ X => A p.1)) (Sigma.desc fun p => p.2)
  map {X Y} φ := pushout.map _ _ _ _ (S.cone.map (Sigma.desc fun p : Σ i, A i ⟶ X =>
      Sigma.ι (fun q : Σ i, A i ⟶ Y => A q.1) ⟨p.1, p.2 ≫ φ⟩)) φ
    (Sigma.desc fun p : Σ i, A i ⟶ X => Sigma.ι (fun q : Σ i, A i ⟶ Y => A q.1) ⟨p.1, p.2 ≫ φ⟩)
    (S.coneIncl.naturality _).symm (Sigma.hom_ext _ _ fun p => by
      simp only [Functor.id_obj, colimit.ι_desc_assoc, Discrete.functor_obj_eq_as, Cofan.mk_pt,
        Cofan.mk_ι_app, colimit.ι_desc])
  map_id X := by
    have h : (Sigma.desc fun p : Σ i, A i ⟶ X => Sigma.ι (fun q : Σ i, A i ⟶ X => A q.1)
        ⟨p.1, p.2 ≫ 𝟙 X⟩) = 𝟙 _ := Sigma.hom_ext _ _ fun p => by
      simp only [Sigma.ι_desc, Category.comp_id]; rw [Category.comp_id]
    ext
    · simp only [Functor.id_obj, h, CategoryTheory.Functor.map_id, pushout.map_id,
        Category.comp_id]
    · simp only [Functor.id_obj, pushout.inr_desc, Category.id_comp, Category.comp_id]
  map_comp {X Y Z} φ ψ := by
    have h : (Sigma.desc fun p : Σ i, A i ⟶ X => Sigma.ι (fun q : Σ i, A i ⟶ Z => A q.1)
        ⟨p.1, p.2 ≫ φ ≫ ψ⟩) = (Sigma.desc fun p : Σ i, A i ⟶ X => Sigma.ι
          (fun q : Σ i, A i ⟶ Y => A q.1) ⟨p.1, p.2 ≫ φ⟩) ≫ Sigma.desc fun p : Σ i, A i ⟶ Y =>
            Sigma.ι (fun q : Σ i, A i ⟶ Z => A q.1) ⟨p.1, p.2 ≫ ψ⟩ :=
      Sigma.hom_ext _ _ fun p => by
        simp only [Sigma.ι_desc, Sigma.ι_desc_assoc]; rw [Category.assoc]
    ext <;> simp only [Functor.id_obj, h, Functor.map_comp, pushout.inl_desc, pushout.inr_desc,
      Category.assoc, pushout.inl_desc_assoc, pushout.inr_desc_assoc]

/-- The inclusion `i_X : X → C(ev)` into the cone, natural in `X`.
See more: Schwede, Symmetric spectra, p. 79, prose, after (4.38).
Catalogue: ht-con-coning-off-all-maps-from-km-n-the-spectra-gx-and-g-x. -/
noncomputable def coneOffι {ι : Type} (A : ι → C) : 𝟭 C ⟶ S.coneOff A where
  app _ := pushout.inr _ _
  naturality _ _ _ := (pushout.inr_desc _ _ _).symm

/-- The functor `G`: `GX = C(ev : ⋁_{m,n ≥ 0} ⋁_{f : K_{m,n} → X} K_{m,n} → X)`, coning off all
maps from all `K_{m,n}` simultaneously; `i_X : X → GX` is `coneOffι`.
See more: Schwede, Symmetric spectra, p. 79, prose, after (4.38).
Catalogue: ht-con-coning-off-all-maps-from-km-n-the-spectra-gx-and-g-x. -/
noncomputable def G : C ⥤ C := S.coneOff fun p : ℕ × ℕ => S.K p.1 p.2

/-- The iterate `Gᵏ`.
See more: Schwede, Symmetric spectra, p. 79, prose, after (4.38).
Catalogue: ht-con-coning-off-all-maps-from-km-n-the-spectra-gx-and-g-x. -/
noncomputable def gPow (k : ℕ) : C ⥤ C := Nat.rec (𝟭 C) (fun _ F => F ⋙ S.G) k

/-- The sequence `X → GX → G²X → ⋯`, the `k`-th map `i_{GᵏX}`.
See more: Schwede, Symmetric spectra, p. 79, prose, after (4.38).
Catalogue: ht-con-coning-off-all-maps-from-km-n-the-spectra-gx-and-g-x. -/
noncomputable def gSeq : ℕ ⥤ C ⥤ C :=
  Functor.ofSequence (X := S.gPow) fun k =>
    (Functor.rightUnitor _).inv ≫ Functor.whiskerLeft (S.gPow k) (S.coneOffι _)

variable [HasColimitsOfShape ℕ C]

/-- `G^∞X = colim_k GᵏX`, computed objectwise (functor-category colimit).
See more: Schwede, Symmetric spectra, p. 79, prose, after (4.38).
Catalogue: ht-con-coning-off-all-maps-from-km-n-the-spectra-gx-and-g-x. -/
noncomputable def gInfty : C ⥤ C := colimit S.gSeq

/-- The canonical map `X → G^∞X` into the colimit.
See more: Schwede, Symmetric spectra, p. 79, prose, after (4.38).
Catalogue: ht-con-coning-off-all-maps-from-km-n-the-spectra-gx-and-g-x. -/
noncomputable def gInftyι : 𝟭 C ⟶ S.gInfty := colimit.ι S.gSeq 0

/-- The Ω-spectrum replacement `QX = Ω sh(G^∞X)`.
See more: Schwede, Symmetric spectra, p. 79, prose, after the definition of G∞X.
Catalogue: ht-con-fibrant-spectrum-replacement-functor. -/
noncomputable def Q : C ⥤ C := S.gInfty ⋙ S.shift ⋙ S.loop

/-- `η_X : X → G^∞X → Ω sh(G^∞X) = QX`, the canonical map followed by `λ̃_{G^∞X}`.
See more: Schwede, Symmetric spectra, p. 79, prose, after the definition of G∞X.
Catalogue: ht-con-fibrant-spectrum-replacement-functor. -/
noncomputable def η : 𝟭 C ⟶ S.gInfty ⋙ S.shift ⋙ S.loop :=
  S.gInftyι ≫ (Functor.rightUnitor _).inv ≫ Functor.whiskerLeft S.gInfty S.lambdaTilde

end ReplacementSetting

variable {C : Type u} [Category.{v} C]

/-- The geometric realization `|−| : Sp_sS → C` and singular complex `S : C → Sp_sS` of symmetric
spectra, levelwise Mathlib's `|−| ⊣ Sing`: `|Y|ₘ = |Yₘ|`, `(S Z)ₘ = Sing(Zₘ)`, carrying the
`Σₘ`-actions and the structure maps (through `Δ¹ → S¹`, `OnePoint.circleToSphere`, as in
`SymmetricSpectrum.sing`), with unit levelwise the unit of Mathlib's `sSetTopAdj`.
See more: Schwede, Symmetric spectra, p. 79, prose, after the definition of G∞X.
See more: Schwede, Symmetric spectra, §3.1, prose after (3.3).
Catalogue: ht-con-fibrant-spectrum-replacement-functor. -/
structure ReplacementSetting.Realization (S : ReplacementSetting.{u, v, w} C) where
  /-- The geometric realization `|−|`. -/
  real : SSet.SymmetricSpectrum.{w} ⥤ C
  /-- The singular complex `S`. -/
  sing : C ⥤ SSet.SymmetricSpectrum.{w}
  /-- The adjunction `|−| ⊣ S`. -/
  adj : real ⊣ sing
  /-- `|Y|ₘ = |Yₘ|`. -/
  realLevel (m : ℕ) (Y : SSet.SymmetricSpectrum.{w}) :
    (S.level m).obj (real.obj Y) ≅ SSet.toTop.obj (Y.X m)
  /-- `|Y|ₘ = |Yₘ|` is natural in `Y`. -/
  realLevel_natural (m : ℕ) {Y Y' : SSet.SymmetricSpectrum.{w}} (f : Y ⟶ Y') :
    (S.level m).map (real.map f) ≫ (realLevel m Y').hom =
      (realLevel m Y).hom ≫ SSet.toTop.map (SSet.SymmetricSpectrum.Hom.app f m)
  /-- `(S Z)ₘ = Sing(Zₘ)`. -/
  singLevel (m : ℕ) (Z : C) : (sing.obj Z).X m ≅ TopCat.toSSet.obj ((S.level m).obj Z)
  /-- `(S Z)ₘ = Sing(Zₘ)` is natural in `Z`. -/
  singLevel_natural (m : ℕ) {Z Z' : C} (f : Z ⟶ Z') :
    SSet.SymmetricSpectrum.Hom.app (sing.map f) m ≫ (singLevel m Z').hom =
      (singLevel m Z).hom ≫ TopCat.toSSet.map ((S.level m).map f)
  /-- Under `|Y|ₘ = |Yₘ|`, `σₘ` of `|Y|` at `(|fst| z, h(|snd| z))` is `|σₘ| z`, for `z` a point of
  `|Yₘ ⊗ Δ[1]|` and `h : |Δ[1]| → S¹` the preferred map. -/
  realLevel_σ (m : ℕ) (Y : SSet.SymmetricSpectrum.{w}) (z : SSet.toTop.obj (Y.X m ⊗ Δ[1])) :
    S.σ m (real.obj Y) ((realLevel m Y).inv (SSet.toTop.map (fst _ _) z),
      OnePoint.circleToSphere (SimplexCategory.toTopHomeo ⦋1⦌ (SSet.toTop.map (snd _ _) z))) =
        (realLevel (m + 1) Y).inv (SSet.toTop.map (Y.σ m) z)
  /-- Under `|Y|ₘ = |Yₘ|`, `γ ∈ Σₘ` acts on `|Y|ₘ` as `|γ|`. -/
  realLevel_act (m : ℕ) (Y : SSet.SymmetricSpectrum.{w}) (γ : Equiv.Perm (Fin m))
      (y : (S.level m).obj (real.obj Y)) :
    (realLevel m Y).hom (S.act m (real.obj Y) γ y) =
      SSet.toTop.map (Y.act m γ).hom ((realLevel m Y).hom y)
  /-- Under `(S Z)ₘ = Sing(Zₘ)`, `γ ∈ Σₘ` acts on `(S Z)ₘ` as `Sing(γ)`. -/
  singLevel_act (m : ℕ) (Z : C) (γ : Equiv.Perm (Fin m)) :
    ((sing.obj Z).act m γ).hom ≫ (singLevel m Z).hom =
      (singLevel m Z).hom ≫ TopCat.toSSet.map (TopCat.ofHom (S.act m Z γ))
  /-- Under `(S Z)ₘ = Sing(Zₘ)`, the structure map of `S Z` is `(f, t) ↦ (p ↦ σₘ(f p, h(|t| p)))`,
  as for `SymmetricSpectrum.sing`. -/
  singLevel_σ (m : ℕ) (Z : C) (k : SimplexCategoryᵒᵖ) (x : ((sing.obj Z).X m).obj k)
      (t : (Δ[1] : SSet.{w}).obj k) (p : _root_.stdSimplex ℝ (Fin (k.unop.len + 1))) :
    TopCat.toSSetObjEquiv _ k
        ((singLevel (m + 1) Z).hom.app k (((sing.obj Z).σ m).app k (x, t))) p =
      S.σ m Z (TopCat.toSSetObjEquiv _ k ((singLevel m Z).hom.app k x) p,
        OnePoint.circleToSphere (_root_.stdSimplex.map (SSet.stdSimplex.asOrderHom t) p))
  /-- Level `m` of the unit `Y → S|Y|`, read through `singLevel` and `Sing(realLevel)`, is the unit
  `Yₘ → Sing|Yₘ|` of Mathlib's `sSetTopAdj`. -/
  unit_level (m : ℕ) (Y : SSet.SymmetricSpectrum.{w}) :
    SSet.SymmetricSpectrum.Hom.app (adj.unit.app Y) m ≫ (singLevel m (real.obj Y)).hom ≫
      TopCat.toSSet.map (realLevel m Y).hom = sSetTopAdj.unit.app (Y.X m)

namespace ReplacementSetting

variable (S : ReplacementSetting.{u, v, w} C) [HasPushouts C] [HasCoproducts.{v} C]
  [HasColimitsOfShape ℕ C]

/-- For symmetric spectra of simplicial sets, `QX = S(Q|X|)` along realization `|−|` and singular
complex `S`.
See more: Schwede, Symmetric spectra, p. 79, prose, after the definition of G∞X.
Catalogue: ht-con-fibrant-spectrum-replacement-functor. -/
noncomputable def simplicialQ (R : S.Realization) :
    SSet.SymmetricSpectrum.{w} ⥤ SSet.SymmetricSpectrum.{w} :=
  R.real ⋙ S.Q ⋙ R.sing

/-- For simplicial sets, `η_X : X → S|X| → S(Q|X|)`: the unit of `|−| ⊣ S`, then `S(η_{|X|})`.
See more: Schwede, Symmetric spectra, p. 79, prose, after the definition of G∞X.
Catalogue: ht-con-fibrant-spectrum-replacement-functor. -/
noncomputable def simplicialη (R : S.Realization) :
    𝟭 _ ⟶ R.real ⋙ (S.gInfty ⋙ S.shift ⋙ S.loop) ⋙ R.sing :=
  R.adj.unit ≫ Functor.whiskerRight (Functor.whiskerLeft R.real S.η) R.sing

end ReplacementSetting

end SymmetricSpectrum
