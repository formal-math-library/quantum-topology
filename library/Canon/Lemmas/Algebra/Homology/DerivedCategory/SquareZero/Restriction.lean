/-
Restriction between square-zero thickenings of one category.
-/
import Canon.Lemmas.Algebra.Homology.DerivedCategory.SquareZero.Obstruction
import Mathlib.Algebra.Homology.DerivedCategory.Linear

/-!
# Restriction between square-zero thickenings

A restriction of thickenings of one category is an exact functor from the objects of the second
to those of the first which is the identity on the special fibre and carries the second action to
the first, through a map of twists.  It carries the class of the first to the class of the second;
so classes whose maps of twists are combined linearly are combined linearly.

## Main definitions and results

* `CategoryTheory.SquareZeroThickening.Restriction`, `Restriction.mapComplexes`
* `Restriction.classNatTrans_comp`, `Restriction.classNatTrans_combination`
-/

universe w v v' v'' u u' u''

open CategoryTheory Category Limits DerivedCategory

noncomputable section

namespace CategoryTheory.SquareZeroThickening

variable {B : Type u} [Category.{v} B] [Abelian B] {B' : Type u'} [Category.{v'} B'] [Abelian B']
  {B'' : Type u''} [Category.{v''} B''] [Abelian B'']

/-- A restriction from the second thickening to the first. -/
structure Restriction (𝔗 : SquareZeroThickening B B') (𝔖 : SquareZeroThickening B B'') where
  /-- The functor. -/
  R : B'' ⥤ B'
  [additive : R.Additive]
  [preservesFiniteLimits : PreservesFiniteLimits R]
  [preservesFiniteColimits : PreservesFiniteColimits R]
  /-- It is the identity on the special fibre. -/
  incl : 𝔖.i ⋙ R ≅ 𝔗.i
  /-- The map of twists. -/
  twist' : R ⋙ 𝔗.T' ⟶ 𝔖.T' ⋙ R
  /-- The map of twists on the special fibre. -/
  twist : 𝔗.T ⟶ 𝔖.T
  map_ε : ∀ X, twist'.app X ≫ R.map (𝔖.ε.app X) = 𝔗.ε.app (R.obj X)
  twist_comp : ∀ N, 𝔗.T'.map (incl.inv.app N) ≫ twist'.app (𝔖.i.obj N) ≫
    R.map (𝔖.twistIso.hom.app N) ≫ incl.hom.app (𝔖.T.obj N) =
      𝔗.twistIso.hom.app N ≫ 𝔗.i.map (twist.app N)

namespace Restriction

variable {𝔗 : SquareZeroThickening B B'} {𝔖 : SquareZeroThickening B B''} (R : Restriction 𝔗 𝔖)

instance : R.R.Additive := R.additive
instance : PreservesFiniteLimits R.R := R.preservesFiniteLimits
instance : PreservesFiniteColimits R.R := R.preservesFiniteColimits

/-- A map to a restricted object, reduced. -/
theorem exists_red_map {X : B'} {X' : B''} (f : X ⟶ R.R.obj X') :
    ∃ g : 𝔗.red.obj X ⟶ 𝔖.red.obj X',
      𝔗.unit.app X ≫ 𝔗.i.map g = f ≫ R.R.map (𝔖.unit.app X') ≫ R.incl.hom.app _ :=
  𝔗.exists_red_desc _

/-- A restriction, on complexes. -/
def mapComplexes {ι : Type*} (c : ComplexShape ι) :
    Restriction (𝔗.mapComplexes c) (𝔖.mapComplexes c) where
  R := R.R.mapHomologicalComplex c
  incl := NatIso.ofComponents
    (fun X => HomologicalComplex.Hom.isoOfComponents (fun n => R.incl.app (X.X n))
      fun _ _ _ => (R.incl.hom.naturality _).symm)
    fun φ => by ext n; exact R.incl.hom.naturality (φ.f n)
  twist' :=
    { app := fun X =>
        { f := fun n => R.twist'.app (X.X n)
          comm' := fun _ _ _ => (R.twist'.naturality _).symm }
      naturality := fun _ _ φ => by ext n; exact R.twist'.naturality (φ.f n) }
  twist :=
    { app := fun X =>
        { f := fun n => R.twist.app (X.X n)
          comm' := fun _ _ _ => (R.twist.naturality _).symm }
      naturality := fun _ _ φ => by ext n; exact R.twist.naturality (φ.f n) }
  map_ε X := by ext n; exact R.map_ε (X.X n)
  twist_comp N := by ext n; exact R.twist_comp (N.X n)

end Restriction

section Classes

variable [HasDerivedCategory.{w} B]

variable {𝔗 : SquareZeroThickening (CochainComplex B ℤ) B'}
  {𝔖 : SquareZeroThickening (CochainComplex B ℤ) B''} (R : Restriction 𝔗 𝔖)
  (𝔠 : 𝔗.Cover) (𝔠' : 𝔖.Cover)

/-- **A restriction carries one class to the other.** -/
theorem Restriction.classNatTrans_comp (N : CochainComplex B ℤ) :
    𝔠.classNatTrans.app N ≫ (Q.map (R.twist.app N))⟦(2 : ℤ)⟧' = 𝔠'.classNatTrans.app N := by
  let P' := 𝔠'.presentation N
  let π := 𝔠.η.app (R.R.obj P'.W) ≫ R.R.map P'.π ≫ R.incl.hom.app N
  have hπ : Epi π :=
    have : Epi (R.R.map P'.π) := inferInstance
    epi_comp _ _
  let P : 𝔗.Presentation N :=
    { K := kernel π
      W := 𝔠.F.obj (R.R.obj P'.W)
      ι := kernel.ι π
      π := π
      zero := kernel.condition π
      shortExact := { exact := ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel _) }
      isFlat := 𝔠.isFlat _ }
  let η : P.W ⟶ R.R.obj P'.W := 𝔠.η.app (R.R.obj P'.W)
  have hR := P'.shortExact.map_of_exact R.R
  have hk0 : (P.ι ≫ η) ≫ R.R.map P'.π = 0 := by
    rw [← cancel_mono (R.incl.hom.app N), zero_comp]
    simp only [assoc]
    exact P.zero
  have := hR.mono_f
  have : Mono (R.R.map P'.ι) := hR.mono_f
  obtain ⟨k, hk⟩ : ∃ k : P.K ⟶ R.R.obj P'.K, k ≫ R.R.map P'.ι = P.ι ≫ η :=
    ⟨_, hR.exact.lift_f (P.ι ≫ η) hk0⟩
  obtain ⟨a, ha⟩ := R.exists_red_map k
  obtain ⟨b, hb⟩ := R.exists_red_map η
  have := P.mono_left
  have := P.epi_right
  have := P'.mono_left
  have := P'.epi_right
  have hact : P.actK ≫ k = 𝔗.T'.map η ≫ R.twist'.app P'.W ≫ R.R.map P'.actK := by
    rw [← cancel_mono (R.R.map P'.ι), assoc, hk, P.actK_ι_assoc, assoc, assoc, ← R.R.map_comp,
      P'.actK_ι, R.map_ε]
    exact (𝔗.ε.naturality η).symm
  have hleft : P.left ≫ a = R.twist.app N ≫ P'.left := by
    apply 𝔗.i.map_injective
    have hi := R.incl.hom.naturality P'.left
    have ht := R.twist'.naturality P'.π
    simp only [Functor.comp_map] at hi ht
    rw [← cancel_epi (𝔗.twistIso.hom.app N), Functor.map_comp, Functor.map_comp, P.map_left,
      assoc, Iso.hom_inv_id_app_assoc, ← cancel_epi (𝔗.T'.map P.π), P.map_π_left'_assoc, ha,
      reassoc_of% hact, ← reassoc_of% (R.twist_comp N), ← hi, P'.map_left]
    simp only [P, η, π, Functor.map_comp, assoc, Functor.comp_obj]
    rw [← 𝔗.T'.map_comp_assoc (R.incl.hom.app N), Iso.hom_inv_id_app,
      CategoryTheory.Functor.map_id, id_comp, ← R.R.map_comp_assoc (𝔖.twistIso.hom.app N),
      Iso.hom_inv_id_app, CategoryTheory.Functor.map_id, id_comp, reassoc_of% ht,
      ← R.R.map_comp_assoc, ← R.R.map_comp_assoc, P'.map_π_left']
  have hmid : P.mid ≫ b = a ≫ P'.mid := by
    apply 𝔗.i.map_injective
    have hi := R.incl.hom.naturality P'.mid
    simp only [Functor.comp_map] at hi
    rw [Functor.map_comp, Functor.map_comp, ← cancel_epi (𝔗.unit.app P.K), P.unit_map_mid_assoc, hb,
      reassoc_of% ha, ← hi, ← R.R.map_comp_assoc, P'.unit_map_mid, R.R.map_comp, assoc,
      reassoc_of% hk]
  have hright : P.right ≫ 𝟙 N = b ≫ P'.right := by
    apply 𝔗.i.map_injective
    have hi := R.incl.hom.naturality P'.right
    simp only [Functor.comp_map] at hi
    rw [Functor.map_comp, Functor.map_comp, CategoryTheory.Functor.map_id, comp_id,
      ← cancel_epi (𝔗.unit.app P.W), P.unit_map_right, reassoc_of% hb, ← hi,
      ← R.R.map_comp_assoc, P'.unit_map_right]
  rw [𝔠.classNatTrans_app_eq P, 𝔠'.classNatTrans_app_eq P']
  refine (CochainComplex.FourTerm.cls_naturality P.fourTerm P'.fourTerm (R.twist.app N) a b (𝟙 N)
    hleft ?_ hright).trans ((congrArg (· ≫ _) (Q.map_id N)).trans (id_comp _))
  simp only [Presentation.fourTerm, CochainComplex.FourTerm.mid_ofExact]
  exact hmid

/-- **Classes of linearly combined twists are linearly combined.** -/
theorem classNatTrans_combination {k : Type*} [Ring k] [Linear k B] {B₁ : Type u''}
    [Category.{v''} B₁] [Abelian B₁] {B₂ : Type u''} [Category.{v''} B₂] [Abelian B₂]
    {𝔖₁ : SquareZeroThickening (CochainComplex B ℤ) B₁}
    {𝔖₂ : SquareZeroThickening (CochainComplex B ℤ) B₂} (R₁ : Restriction 𝔗 𝔖₁)
    (R₂ : Restriction 𝔗 𝔖₂) (𝔠₁ : 𝔖₁.Cover) (𝔠₂ : 𝔖₂.Cover) (r s : k)
    {N Y : CochainComplex B ℤ} (j : 𝔖.T.obj N ⟶ Y) (j₁ : 𝔖₁.T.obj N ⟶ Y) (j₂ : 𝔖₂.T.obj N ⟶ Y)
    (h : R.twist.app N ≫ j = r • (R₁.twist.app N ≫ j₁) + s • (R₂.twist.app N ≫ j₂))
    (𝔠 : 𝔗.Cover) :
    𝔠'.classNatTrans.app N ≫ (Q.map j)⟦(2 : ℤ)⟧' =
      r • (𝔠₁.classNatTrans.app N ≫ (Q.map j₁)⟦(2 : ℤ)⟧' ) +
        s • (𝔠₂.classNatTrans.app N ≫ (Q.map j₂)⟦(2 : ℤ)⟧' ) := by
  simp only [← R.classNatTrans_comp 𝔠 𝔠', ← R₁.classNatTrans_comp 𝔠 𝔠₁,
    ← R₂.classNatTrans_comp 𝔠 𝔠₂, assoc, ← Functor.map_comp, h, Functor.map_add, Functor.map_smul,
    Preadditive.comp_add, Linear.comp_smul]

end Classes

end CategoryTheory.SquareZeroThickening

end
