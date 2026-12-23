import Canon.AlgebraicTopology.Spectrum.Symmetric.Bimodule
import Canon.AlgebraicTopology.Spectrum.Symmetric.Ring
import Canon.AlgebraicTopology.Spectrum.Symmetric.NonSymmetric
import Canon.AlgebraicTopology.Spectrum.Symmetric.HomotopyGroups
import Canon.AlgebraicTopology.Spectrum.Symmetric.StableModel
import Canon.AlgebraicTopology.Spectrum.Diagram.Module
import Canon.AlgebraicTopology.Spectrum.Diagram.StableModel
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.AlgebraicTopology.SingularHomology.Basic
import Mathlib.Algebra.Category.Grp.Abelian
import Mathlib.Algebra.Homology.ShortComplex.Abelian

open CategoryTheory MonoidalCategory Limits Opposite Topology OnePoint TensorProduct

universe u

namespace SymmetricRingSpectrum

variable {S R : SymmetricRingSpectrum.{u}}

/-- A ring map `f : S → R` as a ring map `S^op → R^op` (the same maps).
See more: Schwede, Symmetric spectra, §1, unnumbered, prose.
Catalogue: ht-con-restriction-of-scalars-3. -/
def Hom.op (f : S ⟶ R) : S.op ⟶ R.op :=
  (⟨f.f, f.f_base, f.f_act, fun n m k _ x y => (f.f_act k _ _).trans
    (congrArg (R.act k _) (f.f_μ m n k _ y x)), f.f_ι₀, f.f_ι₁⟩ : S.op.Hom R.op)

/-- Restriction of scalars (neglect of structure) `f^* : mod-R → mod-S` along `f : S → R`, spectral
case (Schwede §1): `f^*M` has the spaces and actions of `M`, `α(x, s) = α(x, f(s))`; same maps.
See more: Schwede, Symmetric spectra, §1, unnumbered, prose.
Catalogue: ht-con-restriction-of-scalars-3. -/
def restrictScalars (f : S ⟶ R) : R.RightModule ⥤ S.RightModule where
  obj M :=
    { M := M.M, cg := M.cg, wh := M.wh, base := M.base, act := M.act, act_base := M.act_base
      α := fun n m k h x s => M.α n m k h x (f.f m s)
      kcont_α := fun n m k h => ContinuousGeneratedBy.comp (M.kcont_α n m k h)
        ((continuous_fst.prodMk ((f.f m).continuous.comp continuous_snd)).continuousGeneratedBy)
      α_base_left := fun n m k h _ => M.α_base_left n m k h _
      α_base_right := fun n m k h x =>
        (congrArg (M.α n m k h x) (f.f_base m)).trans (M.α_base_right n m k h x)
      α_equivariant := fun n m k h γ τ x s =>
        (congrArg (M.α n m k h _) (f.f_act m τ s)).trans (M.α_equivariant n m k h γ τ x _)
      α_assoc := fun n m p x y z => (M.α_assoc n m p x _ _).trans
        (congrArg (M.α n (m + p) _ _ x) (f.f_μ m p (m + p) rfl y z).symm)
      α_unit := fun n x => (congrArg (M.α n 0 n rfl x) (f.f_ι₀ _)).trans (M.α_unit n x) }
  map φ := ⟨φ.f, φ.f_base, φ.f_act, fun n m k h x s => φ.f_α n m k h x (f.f m s)⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- `R` as a left `S`-module through `f` (a right `S^op`-module), `s · r = µ(f(s), r)`.
See more: Schwede, Symmetric spectra, §1, unnumbered, prose.
Catalogue: ht-con-extension-of-scalars-2. -/
noncomputable def leftModuleVia (f : S ⟶ R) : S.op.RightModule :=
  (restrictScalars (Hom.op f)).obj R.op.toRightModule

/-- `M ↦` the `S`-balanced bimorphisms `b : (N, R) → M` (`R` a left `S`-module via `f`)
that are `R`-linear for the right multiplication, `b(x, µ(r, r')) = α(b(x, r), r')`.
See more: Schwede, Symmetric spectra, §1, unnumbered, prose.
Catalogue: ht-con-extension-of-scalars-2. -/
noncomputable def extendScalarsCorep (f : S ⟶ R) (N : S.RightModule) : R.RightModule ⥤ Type u where
  obj M := {b : (balancedBimorphisms N (leftModuleVia f)).obj (RightModule.toSymmetricSpectrum R M)
    // ∀ p q m x (r : R.R q) (r' : R.R m),
      b.1.b p (q + m) (p + q + m) (Nat.add_assoc p q m).symm x (R.μ q m (q + m) rfl r r') =
        M.α (p + q) m (p + q + m) rfl (b.1.b p q (p + q) rfl x r) r'}
  map φ := TypeCat.ofHom fun b => ⟨(balancedBimorphisms N (leftModuleVia f)).map
      ((RightModule.forgetToSpectrum R).map φ) b.1, fun p q m x r r' =>
    (congrArg (φ.f _) (b.2 p q m x r r')).trans (φ.f_α _ _ _ _ _ _)⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Extension of scalars `f_*N = N ∧_S R` along `f : S → R`, an `R`-module through the right
multiplication of `R`: the `R`-module corepresenting `S`-balanced `R`-linear maps `(N, R) → −`.
See more: Schwede, Symmetric spectra, §1, unnumbered, prose.
Catalogue: ht-con-extension-of-scalars-2. -/
noncomputable def extendScalars (f : S ⟶ R) (N : S.RightModule)
    [(extendScalarsCorep f N).IsCorepresentable] : R.RightModule :=
  (extendScalarsCorep f N).coreprX

/-- `extendScalarsCorep f` is contravariant in `N`: a map `g : N → N'` of right
`S`-modules sends a bimorphism `b : (N', R) → M` to `b ∘ (g × R) : (N, R) → M`.
See more: Schwede, Symmetric spectra, §1, unnumbered, prose.
Catalogue: ht-con-extension-of-scalars-2. -/
noncomputable def extendScalarsCorepMap (f : S ⟶ R) {N N' : S.RightModule} (g : N ⟶ N') :
    extendScalarsCorep f N' ⟶ extendScalarsCorep f N where
  app M := TypeCat.ofHom fun b => ⟨⟨⟨fun p q k h x r => b.1.1.b p q k h (g.f p x) r,
      fun p q k h => ContinuousGeneratedBy.comp (b.1.1.kcont p q k h)
        (((g.f p).continuous.prodMap continuous_id).continuousGeneratedBy),
      fun p q k h y => (congrArg (fun z => b.1.1.b p q k h z y) (g.f_base p)).trans
        (b.1.1.base_left p q k h y),
      fun p q k h x => b.1.1.base_right p q k h _,
      fun p q k h γ τ x y => (congrArg (fun z => b.1.1.b p q k h z _) (g.f_act p γ x)).trans
        (b.1.1.equivariant p q k h γ τ _ y),
      fun p q x y t => b.1.1.σ_right p q _ y t,
      fun p q x y t => (b.1.1.σ_left p q _ y t).trans (congrArg (fun z => _) (by
        exact congrArg (fun z => b.1.1.b (p + 1) q (p + q + 1) (Nat.add_right_comm p 1 q) z y)
          (g.f_α p 1 (p + 1) rfl x (S.ι₁ t)).symm))⟩,
    fun p m q x r y => (congrArg (fun z => b.1.1.b (p + m) q (p + m + q) rfl z y)
      (g.f_α p m (p + m) rfl x r)).trans (b.1.2 p m q _ r y)⟩,
    fun p q m x r r' => b.2 p q m (g.f p x) r r'⟩
  naturality _ _ _ := rfl

/-- Extension of scalars on maps: `f_*(g) : f_*N → f_*N'` for `g : N → N'`, the map that
`extendScalarsCorepMap f g` induces on the corepresenting objects (Yoneda): it sends the universal
bimorphism of `N` to the universal bimorphism of `N'` precomposed with `g`, `x ∧ r ↦ g(x) ∧ r`.
See more: Schwede, Symmetric spectra, §1, unnumbered, prose.
Catalogue: ht-con-extension-of-scalars-2. -/
noncomputable def extendScalarsMap (f : S ⟶ R) {N N' : S.RightModule}
    [(extendScalarsCorep f N).IsCorepresentable] [(extendScalarsCorep f N').IsCorepresentable]
    (g : N ⟶ N') : extendScalars f N ⟶ extendScalars f N' :=
  (extendScalarsCorep f N).corepresentableBy.homEquiv.symm
    ((extendScalarsCorepMap f g).app _ (extendScalarsCorep f N').coreprx)

/-- The extension-of-scalars functor `f_* : mod-S → mod-R`, `N ↦ N ∧_S R`, when every
`extendScalarsCorep f N` is corepresentable.
See more: Schwede, Symmetric spectra, §1, unnumbered, prose.
Catalogue: ht-con-extension-of-scalars-2. -/
noncomputable def extendScalarsFunctor (f : S ⟶ R)
    [∀ N, (extendScalarsCorep f N).IsCorepresentable] : S.RightModule ⥤ R.RightModule where
  obj N := extendScalars f N
  map := extendScalarsMap f
  map_id N := (extendScalarsCorep f N).corepresentableBy.homEquiv.symm_apply_apply _
  map_comp {N N' N''} g h := (extendScalarsCorep f N).corepresentableBy.homEquiv.injective <| by
    have H : (extendScalarsCorep f N').map (extendScalarsMap f h)
        (extendScalarsCorep f N').coreprx =
          (extendScalarsCorepMap f h).app _ (extendScalarsCorep f N'').coreprx :=
      ((extendScalarsCorep f N').corepresentableBy.homEquiv_comp _ (𝟙 _)).symm.trans
        ((congrArg _ (Category.id_comp _)).trans (Equiv.apply_symm_apply _ _))
    refine (Equiv.apply_symm_apply _ _).trans ?_
    refine (congrArg ((extendScalarsCorepMap f g).app _) H).symm.trans ?_
    refine Eq.trans ?_ ((extendScalarsCorep f N).corepresentableBy.homEquiv_comp _ _).symm
    refine Eq.trans (b := (extendScalarsCorep f N).map (extendScalarsMap f h)
      ((extendScalarsCorepMap f g).app _ (extendScalarsCorep f N').coreprx)) rfl ?_
    exact congrArg _ (Equiv.apply_symm_apply (extendScalarsCorep f N).corepresentableBy.homEquiv
      ((extendScalarsCorepMap f g).app _ (extendScalarsCorep f N').coreprx)).symm

/-- `M ↦` the `S`-linear bimorphisms `b : (M, R) → N` (`R` a right `S`-module via `f`)
that are `R`-balanced for the left multiplication, `b(α(x, r), r') = b(x, µ(r, r'))`.
See more: Schwede, Symmetric spectra, §1, unnumbered, prose.
Catalogue: ht-con-coextension-of-scalars. -/
def coextendScalarsRep (f : S ⟶ R) (N : S.RightModule) : R.RightModuleᵒᵖ ⥤ Type u where
  obj M := {b : (linearBimorphisms ((restrictScalars f).obj R.toRightModule) N).obj
      (Opposite.op (RightModule.toSymmetricSpectrum R M.unop)) //
    ∀ p m q x (r : R.R m) (r' : R.R q),
    b.1.b (p + m) q (p + m + q) rfl (M.unop.α p m (p + m) rfl x r) r' =
      b.1.b p (m + q) (p + m + q) (Nat.add_assoc p m q).symm x (R.μ m q (m + q) rfl r r')}
  map φ := TypeCat.ofHom fun b => ⟨(linearBimorphisms ((restrictScalars f).obj R.toRightModule)
      N).map ((RightModule.forgetToSpectrum R).map φ.unop).op b.1, fun p m q x r r' =>
    (congrArg (fun z => b.1.1.b (p + m) q (p + m + q) rfl z r') (φ.unop.f_α p m _ rfl x r)).trans
      (b.2 p m q _ r r')⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Coextension of scalars `f^!N = Hom_S(R, N)` along `f : S → R`, an `R`-module through the left
multiplication of `R`: the `R`-module representing `S`-linear `R`-balanced bimorphisms `(−, R) → N`.
See more: Schwede, Symmetric spectra, §1, unnumbered, prose.
Catalogue: ht-con-coextension-of-scalars. -/
noncomputable def coextendScalars (f : S ⟶ R) (N : S.RightModule)
    [(coextendScalarsRep f N).IsRepresentable] : R.RightModule :=
  (coextendScalarsRep f N).reprX

/-- `coextendScalarsRep f` is covariant in `N`: a map `g : N → N'` of right `S`-modules
sends a bimorphism `b : (M, R) → N` to `g ∘ b : (M, R) → N'`.
See more: Schwede, Symmetric spectra, §1, unnumbered, prose.
Catalogue: ht-con-coextension-of-scalars. -/
def coextendScalarsRepMap (f : S ⟶ R) {N N' : S.RightModule} (g : N ⟶ N') :
    coextendScalarsRep f N ⟶ coextendScalarsRep f N' where
  app _ := TypeCat.ofHom fun b => ⟨⟨⟨fun p q k h x r => g.f k (b.1.1.b p q k h x r),
      fun p q k h => ContinuousGeneratedBy.comp (g.f k).continuous.continuousGeneratedBy
        (b.1.1.kcont p q k h),
      fun p q k h y => (congrArg (g.f k) (b.1.1.base_left p q k h y)).trans (g.f_base k),
      fun p q k h x => (congrArg (g.f k) (b.1.1.base_right p q k h x)).trans (g.f_base k),
      fun p q k h γ τ x y => (congrArg (g.f k) (b.1.1.equivariant p q k h γ τ x y)).trans
        (g.f_act k _ _),
      fun p q x y t => (congrArg (g.f _) (b.1.1.σ_right p q x y t)).trans
        (g.f_α (p + q) 1 (p + q + 1) rfl _ (S.ι₁ t)),
      fun p q x y t => (g.f_α (p + q) 1 (p + q + 1) rfl _ (S.ι₁ t)).symm.trans
        ((congrArg (g.f _) (b.1.1.σ_left p q x y t)).trans (g.f_act _ _ _))⟩,
    fun p q m z x r => (congrArg (g.f _) (b.1.2 p q m z x r)).trans
      (g.f_α (p + q) m (p + q + m) rfl _ r)⟩,
    fun p m q x r r' => congrArg (g.f _) (b.2 p m q x r r')⟩
  naturality _ _ _ := rfl

/-- Coextension of scalars on maps: `f^!(g) : f^!N → f^!N'` for `g : N → N'`, the map that
`coextendScalarsRepMap f g` induces on the representing objects (Yoneda): the universal
bimorphism of `N'` along it is `g` after the universal bimorphism of `N`, `φ ↦ g ∘ φ`.
See more: Schwede, Symmetric spectra, §1, unnumbered, prose.
Catalogue: ht-con-coextension-of-scalars. -/
noncomputable def coextendScalarsMap (f : S ⟶ R) {N N' : S.RightModule}
    [(coextendScalarsRep f N).IsRepresentable] [(coextendScalarsRep f N').IsRepresentable]
    (g : N ⟶ N') : coextendScalars f N ⟶ coextendScalars f N' :=
  (coextendScalarsRep f N').representableBy.homEquiv.symm
    ((coextendScalarsRepMap f g).app _ (coextendScalarsRep f N).reprx)

/-- The coextension-of-scalars functor `f^! : mod-S → mod-R`, `N ↦ Hom_S(R, N)`, when every
`coextendScalarsRep f N` is representable.
See more: Schwede, Symmetric spectra, §1, unnumbered, prose.
Catalogue: ht-con-coextension-of-scalars. -/
noncomputable def coextendScalarsFunctor (f : S ⟶ R)
    [∀ N, (coextendScalarsRep f N).IsRepresentable] : S.RightModule ⥤ R.RightModule where
  obj N := coextendScalars f N
  map := coextendScalarsMap f
  map_id N := (coextendScalarsRep f N).representableBy.homEquiv.symm_apply_apply _
  map_comp {N N' N''} g h := (coextendScalarsRep f N'').representableBy.homEquiv.injective <| by
    have H : (coextendScalarsRep f N').map (coextendScalarsMap f g).op
        (coextendScalarsRep f N').reprx =
          (coextendScalarsRepMap f g).app _ (coextendScalarsRep f N).reprx :=
      ((coextendScalarsRep f N').representableBy.homEquiv_comp _ (𝟙 _)).symm.trans
        ((congrArg _ (Category.comp_id _)).trans (Equiv.apply_symm_apply _ _))
    refine (Equiv.apply_symm_apply _ _).trans ?_
    refine (congrArg ((coextendScalarsRepMap f h).app _) H).symm.trans ?_
    refine Eq.trans ?_ ((coextendScalarsRep f N'').representableBy.homEquiv_comp _ _).symm
    refine Eq.trans (b := (coextendScalarsRep f N'').map (coextendScalarsMap f g).op
      ((coextendScalarsRepMap f h).app _ (coextendScalarsRep f N').reprx)) rfl ?_
    exact congrArg _ (Equiv.apply_symm_apply (coextendScalarsRep f N'').representableBy.homEquiv
      ((coextendScalarsRepMap f h).app _ (coextendScalarsRep f N').reprx)).symm

end SymmetricRingSpectrum

namespace CategoryTheory
variable {C : Type*} [Category C] [MonoidalCategory C] [SymmetricCategory C]

/-- The free `R`-algebra functor `X ↦ TX = ⋁_{i ≥ 0} R ∧ X^{(i)} = R ∧ T(X)` (`X^{(0)}` the unit),
`R` commutative as MMSS's `R`-algebras need: `R` tensored, in `Mon C`, with the tensor algebra; `C`
symmetric, as `AlgObj` (the `R`-algebra structure, `Mon.freeAlgebraAlgObj`) needs.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, p. 39, within the proof
of Theorem 12.1.
Catalogue: ht-con-free-algebra-functor-tensor-algebra-construction. -/
noncomputable def Mon.freeAlgebra [(Mon.forget C).IsRightAdjoint] (R : CommMon C) : C ⥤ Mon C :=
  Mon.tensorAlgebra C ⋙ tensorLeft R.toMon

/-- The free `R`-algebra `TX` as an `R`-algebra: the unit `R ≅ R ∧ S → R ∧ T(X)`, `ρ⁻¹ ≫ R ◁ η`,
a map of monoids, central since `R` is commutative and `C` symmetric.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, p. 39, within the proof
of Theorem 12.1.
Catalogue: ht-con-free-algebra-functor-tensor-algebra-construction. -/
noncomputable def Mon.freeAlgebraAlgObj [(Mon.forget C).IsRightAdjoint] (R : CommMon C) (X : C) :
    AlgObj R.X ((Mon.freeAlgebra R).obj X).X where
  unit := (ρ_ R.X).inv ≫ R.X ◁ MonObj.one
  isMonHom := by
    have key (M : Mon C) : IsMonHom ((ρ_ R.X).inv ≫ R.X ◁ MonObj.one (X := M.X)) :=
      ((ρ_ R.toMon).inv ≫ R.toMon ◁ (Mon.uniqueHomFromTrivial M).default).isMonHom_hom
    exact key _
  central := by
    have key (M : Mon C) : ((ρ_ R.X).inv ≫ R.X ◁ MonObj.one (X := M.X)) ▷ (R.X ⊗ M.X) ≫
        MonObj.mul (X := R.X ⊗ M.X) = (β_ R.X (R.X ⊗ M.X)).hom ≫
          (R.X ⊗ M.X) ◁ ((ρ_ R.X).inv ≫ R.X ◁ MonObj.one) ≫ MonObj.mul (X := R.X ⊗ M.X) := by
      have hl := tensorμ_natural_left (𝟙 R.X) (MonObj.one (X := M.X)) R.X M.X
      have hr := tensorμ_natural_right R.X M.X (𝟙 R.X) (MonObj.one (X := M.X))
      simp only [id_tensorHom, id_whiskerRight] at hl hr
      simp only [MonObj.tensorObj.mul_def, comp_whiskerRight, MonoidalCategory.whiskerLeft_comp,
        Category.assoc]
      rw [reassoc_of% hl, reassoc_of% hr]
      simp only [MonoidalCategory.whiskerLeft_id, ← id_tensorHom (X := R.X ⊗ R.X),
        tensorHom_comp_tensorHom, Category.id_comp, MonObj.one_mul, MonObj.mul_one]
      trans (α_ R.X R.X M.X).inv ≫ MonObj.mul ▷ M.X
      · simp only [tensorμ, tensorHom_def, braiding_tensorUnit_left]
        monoidal
      · conv_rhs => rw [← IsCommMonObj.mul_comm R.X]
        simp only [tensorμ, tensorHom_def]
        simp only [BraidedCategory.braiding_tensor_right_hom, whiskerLeft_rightUnitor_inv,
          whiskerRight_id, whiskerLeft_comp, whiskerLeft_rightUnitor, Category.assoc,
          pentagon_hom_hom_inv_inv_hom, Iso.inv_hom_id_assoc, pentagon_hom_inv_inv_inv_hom_assoc,
          IsCommMonObj.mul_comm, whiskerRight_tensor, Iso.hom_inv_id_assoc, Iso.inv_hom_id,
          Category.comp_id, Iso.cancel_iso_inv_left]
        rw [← MonoidalCategory.whiskerLeft_comp_assoc, SymmetricCategory.symmetry]
        simp only [whiskerLeft_id, Category.id_comp, Iso.hom_inv_id_assoc, ← comp_whiskerRight,
          IsCommMonObj.mul_comm]
    exact key _

end CategoryTheory

namespace SSet.SymmetricSpectrum

/-- The abelian group of `k`-simplices of `HAₙ = A[Sⁿ]`.
See more: Schwede, Symmetric spectra, Example 5.28.
Catalogue: ht-con-lax-monoidal-structure-on-the-eilenberg-maclane-spectrum-fun. -/
noncomputable instance (A : Type u) [AddCommGroup A] (n : ℕ) (k : SimplexCategoryᵒᵖ) :
    AddCommGroup (((eilenbergMacLane A).X n).obj k) :=
  inferInstanceAs (AddCommGroup (ReducedLinearization A _ _))

/-- The lax symmetric monoidal structure of `H : (Ab, ⊗) → (Sp^Σ, ∧)`: bimorphisms
`m_{A,B} : (HA, HB) → H(A ⊗ B)`, biadditive, with `m(a·x, b·y) = (a ⊗ b)·(x ∧ y)` on generators
(`x ∧ y` the concatenation, first factor first), and the unit `S → HZ`, `x ↦ 1·x` (carried).
See more: Schwede, Symmetric spectra, Example 5.28.
Catalogue: ht-con-lax-monoidal-structure-on-the-eilenberg-maclane-spectrum-fun. -/
structure EilenbergMacLaneLaxMonoidal where
  mul : ∀ (A B : Type u) [AddCommGroup A] [AddCommGroup B],
    Bimorphism (eilenbergMacLane A) (eilenbergMacLane B) (eilenbergMacLane (A ⊗[ℤ] B))
  mul_add_left : ∀ (A B : Type u) [AddCommGroup A] [AddCommGroup B] p q k
    (x x' : ((eilenbergMacLane A).X p).obj k) (y : ((eilenbergMacLane B).X q).obj k),
    ((mul A B).b p q (p + q) rfl).app k ⟨x + x', y⟩ =
      ((mul A B).b p q (p + q) rfl).app k ⟨x, y⟩ + ((mul A B).b p q (p + q) rfl).app k ⟨x', y⟩
  mul_add_right : ∀ (A B : Type u) [AddCommGroup A] [AddCommGroup B] p q k
    (x : ((eilenbergMacLane A).X p).obj k) (y y' : ((eilenbergMacLane B).X q).obj k),
    ((mul A B).b p q (p + q) rfl).app k ⟨x, y + y'⟩ =
      ((mul A B).b p q (p + q) rfl).app k ⟨x, y⟩ + ((mul A B).b p q (p + q) rfl).app k ⟨x, y'⟩
  mul_of : ∀ (A B : Type u) [AddCommGroup A] [AddCommGroup B] p q k (a : A) (b : B)
    (x : Option (OpenCube.{u} p k)) (y : Option (OpenCube.{u} q k)),
    ((mul A B).b p q (p + q) rfl).app k
      ⟨ReducedLinearization.of A _ _ a x, ReducedLinearization.of B _ _ b y⟩ =
      ReducedLinearization.of (A ⊗[ℤ] B) _ _ (a ⊗ₜ b) (OpenCube.mul rfl x y)
  unit : Hom sphereSpectrum.{u} (eilenbergMacLane (ULift.{u} ℤ))
  unit_of : ∀ n k (x : Option (OpenCube.{u} n k)),
    (unit.app n).app k x = ReducedLinearization.of (ULift.{u} ℤ) _ _ 1 x

end SSet.SymmetricSpectrum
