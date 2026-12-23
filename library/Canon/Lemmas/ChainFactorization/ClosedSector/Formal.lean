/-
Formality of chain complexes over a field.
-/
import Canon.ChainFactorization.TensorPower
import Mathlib.Algebra.Homology.BifunctorHomotopy
import Mathlib.Algebra.Homology.Localization
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Module.Projective
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Formality of chain complexes over a field

Over a field a chain complex is homotopy equivalent to its homology with differential zero, and
tensor products keep homotopy equivalences.  So a tensor power of a complex is, up to
quasi-isomorphism, the tensor power of its homology, and is known as soon as its homology is.

* `ChainFactorization.ClosedSector.nonempty_homotopyEquiv_homologyComplex`: formality.
* `ChainFactorization.ClosedSector.nonempty_Q_iso_chainTensorPower`: recognition of a tensor
  power in the localisation at quasi-isomorphisms.
-/

universe u

noncomputable section

namespace ChainFactorization.ClosedSector

open CategoryTheory HomologicalComplex

variable {K : Type u} [Field K]

section Splitting

variable (Y : ChainComplex (ModuleCat.{u} K) ℤ) (n : ℤ)

/-- The cycles of degree `n`. -/
abbrev cyclesAt : Submodule K (Y.X n) := LinearMap.ker (Y.d n (n - 1)).hom

/-- The boundaries of degree `n`. -/
abbrev boundariesAt : Submodule K (Y.X n) := LinearMap.range (Y.d (n + 1) n).hom

theorem d_d_apply (a b c : ℤ) (x : Y.X a) : (Y.d b c).hom ((Y.d a b).hom x) = 0 :=
  congrArg (fun φ => φ.hom x) (Y.d_comp_d a b c)

theorem boundariesAt_le : boundariesAt Y n ≤ cyclesAt Y n := by
  rintro _ ⟨x, rfl⟩
  exact d_d_apply Y _ _ _ x

/-- Cycles modulo boundaries. -/
abbrev CyclesModBoundaries : ModuleCat.{u} K :=
  ModuleCat.of K (cyclesAt Y n ⧸ (boundariesAt Y n).comap (cyclesAt Y n).subtype)

/-- The homology as cycles modulo boundaries. -/
theorem nonempty_homology_iso : Nonempty (Y.homology n ≅ CyclesModBoundaries Y n) := by
  refine ⟨Y.homologyIsoSc' (n + 1) n (n - 1) (by simp) (by simp) ≪≫
    (Y.sc' (n + 1) n (n - 1)).moduleCatHomologyIso ≪≫
    (Submodule.quotEquivOfEq _ _ ?_).toModuleIso⟩
  exact LinearMap.range_codRestrict _ _ _

/-- Complexes with differential zero and isomorphic terms are isomorphic. -/
theorem nonempty_iso_of_d_eq_zero {V W : ChainComplex (ModuleCat.{u} K) ℤ}
    (hV : ∀ i j, V.d i j = 0) (hW : ∀ i j, W.d i j = 0)
    (h : ∀ n, Nonempty (V.X n ≅ W.X n)) : Nonempty (V ≅ W) :=
  ⟨HomologicalComplex.Hom.isoOfComponents (fun n => (h n).some) fun i j _ => by
    rw [hV, hW, Limits.zero_comp, Limits.comp_zero]⟩

theorem homologyComplex_d (i j : ℤ) : (homologyComplex Y).d i j = 0 := by
  by_cases h : j + 1 = i
  · subst h
    simp [homologyComplex]
    rfl
  · exact (homologyComplex Y).shape i j h

/-- **Formality over a field.** -/
theorem nonempty_homotopyEquiv_homologyComplex :
    Nonempty (HomotopyEquiv (homologyComplex Y) Y) := by
  have hs : ∀ n, ∃ s : boundariesAt Y n →ₗ[K] Y.X (n + 1),
      ∀ b, (Y.d (n + 1) n).hom (s b) = b := fun n => by
    obtain ⟨s, hs⟩ := Module.projective_lifting_property (Y.d (n + 1) n).hom.rangeRestrict
      LinearMap.id (LinearMap.surjective_rangeRestrict _)
    exact ⟨s, fun b => congrArg Subtype.val (LinearMap.congr_fun hs b)⟩
  choose s hs using hs
  have hπ : ∀ n, ∃ π : Y.X n →ₗ[K] boundariesAt Y n, π ∘ₗ (boundariesAt Y n).subtype =
      LinearMap.id :=
    fun n => LinearMap.exists_leftInverse_of_injective _ (Submodule.ker_subtype _)
  choose π hπ using hπ
  have hσ : ∀ n, ∃ σ : CyclesModBoundaries Y n →ₗ[K] cyclesAt Y n,
      Submodule.mkQ _ ∘ₗ σ = LinearMap.id := fun n =>
    Module.projective_lifting_property _ LinearMap.id (Submodule.mkQ_surjective _)
  choose σ hσ using hσ
  let next (n : ℤ) : Y.X n →ₗ[K] boundariesAt Y (n - 1) :=
    LinearMap.codRestrict _ (Y.d n (n - 1)).hom fun x => by
      have : n - 1 + 1 = n := by ring
      exact ⟨(Y.XIsoOfEq this.symm).hom.hom x, by
        rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, XIsoOfEq_hom_comp_d]⟩
  -- the idempotent `1 - d h - h d`
  let back (n : ℤ) : Y.X n →ₗ[K] Y.X n :=
    (Y.XIsoOfEq (show n - 1 + 1 = n by ring)).hom.hom ∘ₗ s (n - 1) ∘ₗ next n
  have d_back : ∀ n x, (Y.d n (n - 1)).hom (back n x) = (Y.d n (n - 1)).hom x := fun n x => by
    show ((Y.XIsoOfEq _).hom ≫ Y.d n (n - 1)).hom (s (n - 1) (next n x)) = _
    rw [XIsoOfEq_hom_comp_d]
    exact hs _ _
  have d_π : ∀ n x, (Y.d n (n - 1)).hom (π n x : Y.X n) = 0 := fun n x =>
    boundariesAt_le Y n (π n x).2
  let clean (n : ℤ) : Y.X n →ₗ[K] cyclesAt Y n := LinearMap.codRestrict _
    (LinearMap.id - (boundariesAt Y n).subtype ∘ₗ π n - back n) fun x => by
      simp [LinearMap.mem_ker, d_π, d_back]
  have π_self : ∀ n (b : boundariesAt Y n), π n b = b := fun n b => LinearMap.congr_fun (hπ n) b
  have next_zero : ∀ n x, (Y.d n (n - 1)).hom x = 0 → next n x = 0 := fun n x hx => Subtype.ext hx
  have clean_cycle : ∀ n (z : cyclesAt Y n), (clean n z : Y.X n) = z - π n z := fun n z => by
    show (z : Y.X n) - π n z - back n z = _
    simp only [back, LinearMap.comp_apply, next_zero n z z.2, map_zero, sub_zero]
  have clean_boundary : ∀ n (b : Y.X n), b ∈ boundariesAt Y n → clean n b = 0 := fun n b hb => by
    refine Subtype.ext ?_
    rw [clean_cycle n ⟨b, boundariesAt_le Y n hb⟩, π_self n ⟨b, hb⟩, sub_self]
    rfl
  let q (n : ℤ) : Y.X n →ₗ[K] CyclesModBoundaries Y n := Submodule.mkQ _ ∘ₗ clean n
  let j (n : ℤ) : CyclesModBoundaries Y n →ₗ[K] Y.X n := (cyclesAt Y n).subtype ∘ₗ σ n
  have q_j : ∀ n y, q n (j n y) = y := fun n y => by
    refine Eq.trans ?_ (LinearMap.congr_fun (hσ n) y)
    refine (Submodule.Quotient.eq _).2 ?_
    show ((clean n (σ n y : Y.X n) : Y.X n) - σ n y) ∈ boundariesAt Y n
    rw [clean_cycle, sub_sub_cancel_left]
    exact neg_mem (π n _).2
  have diff_mem : ∀ n x, (clean n x : Y.X n) - j n (q n x) ∈ boundariesAt Y n := fun n x => by
    have h := LinearMap.congr_fun (hσ n) (q n x)
    exact Submodule.mem_comap.1 ((Submodule.Quotient.eq _).1 h.symm)
  let D (n : ℤ) : Y.X n →ₗ[K] boundariesAt Y n := LinearMap.codRestrict _
    ((cyclesAt Y n).subtype ∘ₗ clean n - j n ∘ₗ q n) (diff_mem n)
  let h (n : ℤ) : Y.X n →ₗ[K] Y.X (n + 1) := -(s n ∘ₗ (π n + D n))
  have e : ∀ n, Nonempty ((homologyComplex Y).X n ≅ CyclesModBoundaries Y n) :=
    fun n => nonempty_homology_iso Y n
  let i : homologyComplex Y ⟶ Y :=
    { f := fun n => (e n).some.hom ≫ ModuleCat.ofHom (j n)
      comm' := fun a b hab => by
        obtain rfl : b = a - 1 := by change b + 1 = a at hab; omega
        rw [homologyComplex_d, Limits.zero_comp, Category.assoc]
        exact (congrArg ((e a).some.hom ≫ ·) (show ModuleCat.ofHom (j a) ≫ Y.d a (a - 1) = 0 from
          ModuleCat.hom_ext (LinearMap.ext fun y => (σ a y).2))).trans Limits.comp_zero }
  let p : Y ⟶ homologyComplex Y :=
    { f := fun n => ModuleCat.ofHom (q n) ≫ (e n).some.inv
      comm' := fun a b hab => by
        rw [homologyComplex_d, Limits.comp_zero, ← Category.assoc]
        refine ((congrArg (· ≫ (e b).some.inv) (ModuleCat.hom_ext
          (LinearMap.ext fun x => ?_))).trans Limits.zero_comp).symm
        obtain rfl : a = b + 1 := hab.symm
        show q b ((Y.d (b + 1) b).hom x) = 0
        simp only [q, LinearMap.comp_apply, clean_boundary b _ ⟨x, rfl⟩, map_zero] }
  let hom (a b : ℤ) : Y.X a ⟶ Y.X b :=
    if hab : a + 1 = b then ModuleCat.ofHom (h a) ≫ (Y.XIsoOfEq hab).hom else 0
  refine ⟨⟨i, p, Homotopy.ofEq ?_, { hom := hom, zero := fun a b hab => dif_neg hab, comm := ?_ }⟩⟩
  · ext n : 1
    simp only [i, p, comp_f, id_f, Category.assoc]
    rw [← Category.assoc (ModuleCat.ofHom (j n)), show ModuleCat.ofHom (j n) ≫ ModuleCat.ofHom (q n)
        = 𝟙 _ from ModuleCat.hom_ext (LinearMap.ext (q_j n)), Category.id_comp, Iso.hom_inv_id]
  · intro n
    rw [dNext_eq hom (show (ComplexShape.down ℤ).Rel n (n - 1) from sub_add_cancel n 1),
      prevD_eq hom (show (ComplexShape.down ℤ).Rel (n + 1) n from rfl)]
    simp only [i, p, comp_f, id_f, Category.assoc, Iso.inv_hom_id_assoc, hom,
      dif_pos (sub_add_cancel n 1), dif_pos rfl, XIsoOfEq_rfl, Iso.refl_hom, Category.comp_id]
    refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
    show j n (q n x) = (Y.XIsoOfEq _).hom.hom (h (n - 1) ((Y.d n (n - 1)).hom x)) +
      (Y.d (n + 1) n).hom (h n x) + x
    have hD : D (n - 1) ((Y.d n (n - 1)).hom x) = 0 := Subtype.ext <| by
      show (clean _ (next n x : Y.X (n - 1)) : Y.X (n - 1)) - j _ (q _ (next n x : Y.X (n - 1))) = 0
      rw [show q (n - 1) (next n x : Y.X (n - 1)) = 0 by
        simp only [q, LinearMap.comp_apply, clean_boundary _ _ (next n x).2, map_zero],
        clean_boundary _ _ (next n x).2]
      simp
    have h1 : π (n - 1) ((Y.d n (n - 1)).hom x) = next n x := π_self _ (next n x)
    simp only [h, LinearMap.neg_apply, map_neg, LinearMap.comp_apply, LinearMap.add_apply, hD,
      h1, add_zero, map_add, hs]
    have hD' : (D n x : Y.X n) = x - π n x - back n x - j n (q n x) := rfl
    rw [hD']
    simp only [back, LinearMap.comp_apply]
    abel

end Splitting

theorem tensorHom_id (V W : ChainComplex (ModuleCat.{u} K) ℤ) :
    tensorHom (𝟙 V) (𝟙 W) = 𝟙 (tensorObj V W) := by
  ext n : 1
  refine mapBifunctor.hom_ext fun p q h => ?_
  simp

theorem tensorHom_comp {V V' V'' W W' W'' : ChainComplex (ModuleCat.{u} K) ℤ} (f : V ⟶ V')
    (g : V' ⟶ V'') (f' : W ⟶ W') (g' : W' ⟶ W'') :
    tensorHom f f' ≫ tensorHom g g' = tensorHom (f ≫ g) (f' ≫ g') := by
  ext n : 1
  refine mapBifunctor.hom_ext fun p q h => ?_
  simp [MonoidalCategory.whisker_exchange_assoc]

/-- Tensor products keep homotopy equivalences. -/
def tensorHomotopyEquiv {V V' W W' : ChainComplex (ModuleCat.{u} K) ℤ} (e : HomotopyEquiv V V')
    (e' : HomotopyEquiv W W') :
    HomotopyEquiv (tensorObj V W) (tensorObj V' W') where
  hom := tensorHom e.hom e'.hom
  inv := tensorHom e.inv e'.inv
  homotopyHomInvId :=
    ((Homotopy.ofEq (tensorHom_comp _ _ _ _)).trans (mapBifunctorMapHomotopy₁ e.homotopyHomInvId
      (e'.hom ≫ e'.inv) _ _)).trans
    ((mapBifunctorMapHomotopy₂ (𝟙 V) e'.homotopyHomInvId _ _).trans
      (Homotopy.ofEq (tensorHom_id _ _)))
  homotopyInvHomId :=
    ((Homotopy.ofEq (tensorHom_comp _ _ _ _)).trans (mapBifunctorMapHomotopy₁ e.homotopyInvHomId
      (e'.inv ≫ e'.hom) _ _)).trans
    ((mapBifunctorMapHomotopy₂ (𝟙 V') e'.homotopyInvHomId _ _).trans
      (Homotopy.ofEq (tensorHom_id _ _)))

/-- Tensor powers keep homotopy equivalences. -/
def tensorPowerHomotopyEquiv {V W : ChainComplex (ModuleCat.{u} K) ℤ} (e : HomotopyEquiv V W) :
    ∀ C : ℕ, HomotopyEquiv (chainTensorPower V C) (chainTensorPower W C)
  | 0 => HomotopyEquiv.refl _
  | C + 1 => tensorHomotopyEquiv e (tensorPowerHomotopyEquiv e C)

/-- A tensor product of complexes with differential zero has differential zero. -/
theorem tensorObj_d_eq_zero {V W : ChainComplex (ModuleCat.{u} K) ℤ} (hV : ∀ i j, V.d i j = 0)
    (hW : ∀ i j, W.d i j = 0) (n m : ℤ) : (tensorObj V W).d n m = 0 := by
  refine mapBifunctor.hom_ext fun p q h => ?_
  simp only [mapBifunctor.d_eq, Preadditive.comp_add, mapBifunctor.ι_D₁, mapBifunctor.ι_D₂,
    Limits.comp_zero]
  by_cases hp : (ComplexShape.down ℤ).Rel p ((ComplexShape.down ℤ).next p)
  · by_cases hq : (ComplexShape.down ℤ).Rel q ((ComplexShape.down ℤ).next q)
    · rw [mapBifunctor.d₁_eq' V W _ _ hp, mapBifunctor.d₂_eq' V W _ _ p hq, hV, hW]
      simp
    · exact absurd (by simp) hq
  · exact absurd (by simp) hp

theorem chainTensorPower_d_eq_zero {V : ChainComplex (ModuleCat.{u} K) ℤ}
    (hV : ∀ i j, V.d i j = 0) : ∀ (C : ℕ) (n m : ℤ), (chainTensorPower V C).d n m = 0
  | 0, n, m =>
    HomologicalComplex.single_obj_d _ _ _ n m
  | C + 1, n, m => tensorObj_d_eq_zero hV (chainTensorPower_d_eq_zero hV C) n m

variable (Y : ChainComplex (ModuleCat.{u} K) ℤ) (C : ℕ)

/-- **Recognition of a tensor power**: a complex with the homology of the tensor power of the
homology of `Y` is isomorphic to the tensor power of `Y` after inverting quasi-isomorphisms. -/
theorem nonempty_Q_iso_chainTensorPower (V : ChainComplex (ModuleCat.{u} K) ℤ)
    (h : ∀ n, Nonempty (V.homology n ≅ (chainTensorPower (homologyComplex Y) C).X n)) :
    Nonempty ((HomologicalComplex.quasiIso (ModuleCat.{u} K) (ComplexShape.down ℤ)).Q.obj V ≅
      (HomologicalComplex.quasiIso (ModuleCat.{u} K) (ComplexShape.down ℤ)).Q.obj
        (chainTensorPower Y C)) := by
  obtain ⟨e⟩ := nonempty_homotopyEquiv_homologyComplex Y
  obtain ⟨e'⟩ := nonempty_homotopyEquiv_homologyComplex V
  obtain ⟨i⟩ := nonempty_iso_of_d_eq_zero (homologyComplex_d V)
    (chainTensorPower_d_eq_zero (homologyComplex_d Y) C) h
  let W := HomologicalComplex.quasiIso (ModuleCat.{u} K) (ComplexShape.down ℤ)
  let inv {A B : ChainComplex (ModuleCat.{u} K) ℤ} (f : HomotopyEquiv A B) :
      W.Q.obj A ≅ W.Q.obj B :=
    Localization.isoOfHom W.Q W f.hom (homotopyEquivalences_le_quasiIso _ _ _ ⟨f, rfl⟩)
  exact ⟨(inv e').symm ≪≫ W.Q.mapIso i ≪≫ inv (tensorPowerHomotopyEquiv e C)⟩

end ChainFactorization.ClosedSector
