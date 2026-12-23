import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Category.ModuleCat.ProjectiveDimension
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.CategoryTheory.Linear.LinearFunctor
import Mathlib.CategoryTheory.ObjectProperty.Retract
import Mathlib.CategoryTheory.Triangulated.Subcategory
import Mathlib.RingTheory.Finiteness.Projective
import Mathlib.RingTheory.Noetherian.Basic

/-!
# Bounded coherent objects over a ring of finite projective dimensions are perfect

Let `U` be an object of an `R`-linear pretriangulated category with `Hom(U, U) = R`, no other
shifted endomorphisms, and detecting zero objects. An object whose groups `Hom(U, X⟦m⟧)` are
finitely generated and vanish outside a finite range lies in every thick subcategory containing
`U`, when every finitely generated `R`-module has finite projective dimension. For modules over a
polynomial algebra this says that coherent objects are perfect.

* `prop_of_hasProjectiveDimensionLT`: the case of one non-zero group, by syzygies.
* `prop_of_bounded_of_finite`: the general case, by induction on the range.
-/

open CategoryTheory Category Limits Pretriangulated

universe v u u'

namespace CategoryTheory.PerfectGeneration

variable {C : Type u'} [Category.{v} C] [Preadditive C] {R : Type u} [CommRing R] [Linear R C]

section Shift

variable [HasShift C ℤ]

/-- `Hom(U, (X⟦a⟧)⟦b⟧) ≅ Hom(U, X⟦c⟧)` for `a + b = c`. -/
noncomputable def shiftHomEquiv (U X : C) (a b c : ℤ) (h : a + b = c) :
    (U ⟶ X⟦a⟧⟦b⟧) ≃ₗ[R] (U ⟶ X⟦c⟧) :=
  Linear.homCongr R (Iso.refl U) ((shiftFunctorAdd' C a b c h).symm.app X)

/-- `Hom(U, X⟦0⟧) ≅ Hom(U, X)`. -/
noncomputable def shiftZeroHomEquiv (U X : C) : (U ⟶ X⟦(0 : ℤ)⟧) ≃ₗ[R] (U ⟶ X) :=
  Linear.homCongr R (Iso.refl U) ((shiftFunctorZero C ℤ).app X)

end Shift

variable [HasZeroObject C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C]

/-- A finite sum of copies of `U`. -/
noncomputable abbrev free (U : C) (r : ℕ) : C := ⨁ (fun _ : Fin r => U)

/-- There are no maps from `U` to shifted sums of copies of `U` in degree other than zero. -/
theorem free_shift_hom_eq_zero {U : C} (r : ℕ) {m : ℤ} (h : ∀ f : U ⟶ U⟦m⟧, f = 0)
    (f : U ⟶ (free U r)⟦m⟧) : f = 0 := by
  rw [← comp_id f, ← (shiftFunctor C m).map_id, ← biproduct.total, Functor.map_sum,
    Preadditive.comp_sum]
  exact Finset.sum_eq_zero fun i _ => by
    rw [Functor.map_comp, ← assoc, h (f ≫ _), zero_comp]

variable {U : C}

/-- Maps from `U` to a finite sum of copies of `U` are vectors of scalars. -/
noncomputable def freeHomEquiv (hend : Function.Bijective fun r : R => r • 𝟙 U) (r : ℕ) :
    (Fin r → R) ≃ₗ[R] (U ⟶ free U r) :=
  LinearEquiv.ofBijective
    { toFun := fun v => ∑ i, v i • biproduct.ι (fun _ : Fin r => U) i
      map_add' := fun v w => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun c v => by simp [Finset.smul_sum, smul_smul] } (by
    constructor
    · intro v w hvw
      funext i
      apply hend.1
      have := congrArg (fun f => f ≫ biproduct.π (fun _ : Fin r => U) i) hvw
      simpa [Preadditive.sum_comp, Linear.smul_comp, biproduct.ι_π] using this
    · intro f
      choose v hv using fun i => hend.2 (f ≫ biproduct.π (fun _ : Fin r => U) i)
      refine ⟨v, ?_⟩
      change ∑ i, v i • biproduct.ι (fun _ : Fin r => U) i = f
      rw [← comp_id f, ← biproduct.total, Preadditive.comp_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← assoc, ← hv i, Linear.smul_comp, id_comp])

theorem freeHomEquiv_apply (hend : Function.Bijective fun r : R => r • 𝟙 U) (r : ℕ)
    (v : Fin r → R) :
    freeHomEquiv hend r v = ∑ i, v i • biproduct.ι (fun _ : Fin r => U) i := rfl

/-- A finite module of maps out of `U` is covered by a finite sum of copies of `U`. -/
theorem exists_free_cover (X : C) [Module.Finite R (U ⟶ X)] :
    ∃ (r : ℕ) (q : free U r ⟶ X), Function.Surjective fun g : U ⟶ free U r => g ≫ q := by
  obtain ⟨r, s, hs⟩ := Module.Finite.exists_fin (R := R) (M := U ⟶ X)
  refine ⟨r, biproduct.desc s, fun f => ?_⟩
  have hf : f ∈ Submodule.span R (Set.range s) := hs ▸ Submodule.mem_top
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun R).1 hf
  exact ⟨∑ i, c i • biproduct.ι (fun _ : Fin r => U) i,
    by simp [Preadditive.sum_comp, Linear.smul_comp, biproduct.ι_desc]⟩

/-- The groups of the fibre of a free cover vanish where those of the target one step below do. -/
theorem kernel_vanishing {r : ℕ} {K X : C} {i : K ⟶ free U r} {q : free U r ⟶ X}
    {δ : X ⟶ K⟦(1 : ℤ)⟧} (hT : Triangle.mk i q δ ∈ distTriang C)
    (hU : ∀ m : ℤ, m ≠ 0 → ∀ f : U ⟶ U⟦m⟧, f = 0)
    {m : ℤ} (hm : m ≠ 0) (h : ∀ f : U ⟶ X⟦m⟧⟦(-1 : ℤ)⟧, f = 0) (g : U ⟶ K⟦m⟧) : g = 0 := by
  let T' := (Triangle.shiftFunctor C m).obj (Triangle.mk i q δ)
  obtain ⟨y, hy⟩ := Triangle.coyoneda_exact₂ T'.invRotate
    (inv_rot_of_distTriang _ (Triangle.shift_distinguished _ hT m)) g
    (free_shift_hom_eq_zero r (hU m hm) _)
  rw [hy]
  obtain rfl : y = 0 := h y
  exact zero_comp

/-- A free cover that is onto has a fibre concentrated in degree zero when its target is. -/
theorem kernel_concentrated {r : ℕ} {K X : C} {i : K ⟶ free U r} {q : free U r ⟶ X}
    {δ : X ⟶ K⟦(1 : ℤ)⟧} (hT : Triangle.mk i q δ ∈ distTriang C)
    (hU : ∀ m : ℤ, m ≠ 0 → ∀ f : U ⟶ U⟦m⟧, f = 0)
    (hq : Function.Surjective fun g : U ⟶ free U r => g ≫ q) {m : ℤ} (hm : m ≠ 0)
    (hX : ∀ f : U ⟶ X⟦m - 1⟧, m ≠ 1 → f = 0) (g : U ⟶ K⟦m⟧) : g = 0 := by
  rcases eq_or_ne m 1 with rfl | h1
  · obtain ⟨y, hy⟩ := Triangle.coyoneda_exact₁ _ hT g (free_shift_hom_eq_zero r (hU 1 hm) _)
    obtain ⟨z, rfl⟩ := hq y
    refine hy.trans ?_
    change (z ≫ q) ≫ δ = 0
    rw [assoc, show q ≫ δ = 0 from comp_distTriang_mor_zero₂₃ _ hT, comp_zero]
  · refine kernel_vanishing hT hU hm (fun f => ?_) g
    let e := (shiftFunctorAdd' C m (-1) (m - 1) (by omega)).app X
    exact (cancel_mono e.inv).1 ((hX (f ≫ e.inv) h1).trans zero_comp.symm)

/-- The groups of the fibre of a free cover are finite when those of the target are. -/
theorem kernel_finite [IsNoetherianRing R] {r : ℕ} {K X : C} {i : K ⟶ free U r}
    {q : free U r ⟶ X} {δ : X ⟶ K⟦(1 : ℤ)⟧} (hT : Triangle.mk i q δ ∈ distTriang C)
    (hend : Function.Bijective fun r : R => r • 𝟙 U)
    (hU : ∀ m : ℤ, m ≠ 0 → ∀ f : U ⟶ U⟦m⟧, f = 0)
    (m : ℤ) (hX : Module.Finite R (U ⟶ X⟦m - 1⟧)) : Module.Finite R (U ⟶ K⟦m⟧) := by
  let T' := (Triangle.shiftFunctor C m).obj (Triangle.mk i q δ)
  have hT' : T'.invRotate ∈ distTriang C :=
    inv_rot_of_distTriang _ (Triangle.shift_distinguished _ hT m)
  let φ : (U ⟶ T'.invRotate.obj₁) →ₗ[R] (U ⟶ K⟦m⟧) := Linear.rightComp R U T'.invRotate.mor₁
  let ψ : (U ⟶ K⟦m⟧) →ₗ[R] (U ⟶ (free U r)⟦m⟧) := Linear.rightComp R U T'.invRotate.mor₂
  have : Module.Finite R (U ⟶ T'.invRotate.obj₁) :=
    Module.Finite.equiv (shiftHomEquiv (R := R) U X m (-1) (m - 1) (by omega)).symm
  have : Module.Finite R (U ⟶ (free U r)⟦m⟧) := by
    rcases eq_or_ne m 0 with rfl | hm
    · exact Module.Finite.equiv ((freeHomEquiv hend r).trans (shiftZeroHomEquiv U _).symm)
    · have : Subsingleton (U ⟶ (free U r)⟦m⟧) :=
        ⟨fun a b => (free_shift_hom_eq_zero r (hU m hm) a).trans
          (free_shift_hom_eq_zero r (hU m hm) b).symm⟩
      infer_instance
  refine ⟨Submodule.fg_of_fg_map_of_fg_inf_ker ψ (IsNoetherian.noetherian _) ?_⟩
  have hle : ⊤ ⊓ LinearMap.ker ψ ≤ LinearMap.range φ := fun g hg => by
    obtain ⟨y, hy⟩ := Triangle.coyoneda_exact₂ _ hT' g hg.2
    exact ⟨y, hy.symm⟩
  have := isNoetherian_of_fg_of_noetherian (LinearMap.range φ) (LinearMap.range_eq_map φ ▸
    Module.Finite.fg_top.map φ)
  exact Submodule.FG.of_le (LinearMap.range_eq_map φ ▸ Module.Finite.fg_top.map φ) hle

/-- An endomorphism that fixes every map out of the shifts of a detecting object is invertible. -/
theorem isIso_of_forall_comp_eq
    (hgen : ∀ X : C, (∀ (m : ℤ) (f : U ⟶ X⟦m⟧), f = 0) → IsZero X) {K : C} (u : K ⟶ K)
    (hu : ∀ (a : ℤ) (g : U⟦a⟧ ⟶ K), g ≫ u = g) : IsIso u := by
  obtain ⟨Z, a, b, hZ⟩ := distinguished_cocone_triangle u
  refine (Triangle.isZero₃_iff_isIso₁ _ hZ).1 (hgen _ fun m f => ?_)
  revert f
  change ∀ f : U ⟶ Z⟦m⟧, f = 0
  intro f
  suffices h : ∀ (c : ℤ) (f : U⟦c⟧ ⟶ Z), f = 0 by
    let e : U⟦-m⟧⟦m⟧ ≅ U := (shiftFunctorCompIsoId C (-m) m (by omega)).app U
    obtain ⟨g, hg⟩ := (shiftFunctor C m).map_surjective (e.hom ≫ f)
    exact (cancel_epi e.hom).1 (hg.symm.trans (by rw [h _ g, Functor.map_zero, comp_zero]))
  intro c f
  have hb : f ≫ b = 0 := by
    let e : U⟦c - 1⟧⟦(1 : ℤ)⟧ ≅ U⟦c⟧ := ((shiftFunctorAdd' C (c - 1) 1 c (by omega)).app U).symm
    obtain ⟨g, hg⟩ := (shiftFunctor C (1 : ℤ)).map_surjective (e.hom ≫ f ≫ b)
    have hbu : b ≫ u⟦(1 : ℤ)⟧' = 0 := comp_distTriang_mor_zero₃₁ _ hZ
    have hg0 : g ≫ u = 0 := (shiftFunctor C (1 : ℤ)).map_injective <| by
      rw [Functor.map_comp, hg, assoc, assoc, hbu, comp_zero, comp_zero, Functor.map_zero]
    rw [hu] at hg0
    exact (cancel_epi e.hom).1 (hg.symm.trans (by rw [hg0, Functor.map_zero, comp_zero]))
  obtain ⟨g, hg⟩ : ∃ g : U⟦c⟧ ⟶ K, f = g ≫ a := Triangle.coyoneda_exact₃ _ hZ f hb
  refine hg.trans ?_
  rw [← hu c g, assoc, show u ≫ a = 0 from comp_distTriang_mor_zero₁₂ _ hZ, comp_zero]

variable (P : ObjectProperty C) [P.IsTriangulated] [P.IsStableUnderRetracts]

/-- A finite sum of copies of an object of a thick subcategory lies in it. -/
theorem prop_free (h : P U) (r : ℕ) : P (free U r) :=
  by
  exact P.prop_of_iso (biproduct.isoProduct _).symm (P.prop_product fun _ => h)

variable [IsNoetherianRing R] [Small.{v} R]
  (hend : Function.Bijective fun r : R => r • 𝟙 U)
  (hU : ∀ m : ℤ, m ≠ 0 → ∀ f : U ⟶ U⟦m⟧, f = 0)
  (hgen : ∀ X : C, (∀ (m : ℤ) (f : U ⟶ X⟦m⟧), f = 0) → IsZero X)
  (hP : P U)

include hend hU hgen hP in
/-- An object with a single non-zero, finite group of finite projective dimension is in every
thick subcategory containing `U`. -/
theorem prop_of_hasProjectiveDimensionLT (d : ℕ) (X : C) [Module.Finite R (U ⟶ X)]
    (hX : ∀ m : ℤ, m ≠ 0 → ∀ f : U ⟶ X⟦m⟧, f = 0)
    (hd : HasProjectiveDimensionLT (ModuleCat.of R (U ⟶ X)) (d + 1)) : P X := by
  induction d generalizing X with
  | zero =>
    obtain ⟨r, q, hq⟩ := exists_free_cover (R := R) (U := U) X
    obtain ⟨K, i, δ, hT⟩ := distinguished_cocone_triangle₁ q
    have : Module.Projective R (U ⟶ X) := (IsProjective.iff_projective (U ⟶ X)).2 <|
      projective_iff_hasProjectiveDimensionLT_one.2 hd
    obtain ⟨σ, hσ⟩ := Module.projective_lifting_property
      (Linear.rightComp R U q : (U ⟶ free U r) →ₗ[R] (U ⟶ X)) LinearMap.id hq
    -- the projection of the free object onto the kernel
    let E : free U r ⟶ free U r := biproduct.desc fun j =>
      biproduct.ι (fun _ : Fin r => U) j - σ (biproduct.ι (fun _ : Fin r => U) j ≫ q)
    have hσ' : ∀ f, σ f ≫ q = f := fun f => LinearMap.congr_fun hσ f
    have hE : ∀ g : U ⟶ free U r, g ≫ E = g - σ (g ≫ q) := by
      intro g
      obtain ⟨v, rfl⟩ := (freeHomEquiv hend r).surjective g
      simp [freeHomEquiv_apply, Preadditive.sum_comp, Linear.smul_comp, E, biproduct.ι_desc,
        map_sum, smul_sub, Finset.sum_sub_distrib]
    have hEq : E ≫ q = 0 := biproduct.hom_ext' _ _ fun j => by
      simp [E, Preadditive.sub_comp, hσ']
    obtain ⟨p, hp⟩ : ∃ p : free U r ⟶ K, E = p ≫ i := Triangle.coyoneda_exact₂ _ hT E hEq
    have hK : ∀ m : ℤ, m ≠ 0 → ∀ g : U ⟶ K⟦m⟧, g = 0 := fun m hm =>
      kernel_concentrated hT hU hq hm fun f h1 => hX (m - 1) (by omega) f
    have hinj : ∀ g : U ⟶ K, g ≫ i = 0 → g = 0 := fun g hg => by
      obtain ⟨y, hy⟩ := Triangle.coyoneda_exact₂ _ (inv_rot_of_distTriang _ hT) g hg
      obtain rfl : y = 0 := hX (-1) (by omega) y
      exact hy.trans zero_comp
    have hid : ∀ g : U ⟶ K, g ≫ (i ≫ p) = g := fun g => by
      refine sub_eq_zero.1 (hinj _ ?_)
      have hqi : (g ≫ i) ≫ q = 0 := by
        rw [assoc, show i ≫ q = 0 from comp_distTriang_mor_zero₁₂ _ hT, comp_zero]
      rw [Preadditive.sub_comp, assoc, assoc, ← hp, ← assoc, hE, hqi, map_zero, sub_zero, sub_self]
    have : IsIso (i ≫ p) := isIso_of_forall_comp_eq hgen _ fun c g => by
      rcases eq_or_ne c 0 with rfl | hc
      · rw [← cancel_epi ((shiftFunctorZero C ℤ).inv.app U), ← assoc]
        exact hid _
      · refine (shiftFunctor C (-c)).map_injective ?_
        let e : U ≅ U⟦c⟧⟦-c⟧ := ((shiftFunctorCompIsoId C c (-c) (by omega)).app U).symm
        rw [← cancel_epi e.hom, Functor.map_comp, ← assoc,
          hK _ (by omega) (e.hom ≫ g⟦-c⟧' ), zero_comp]
    have hδ : δ = 0 := by
      have h0 : δ ≫ i⟦(1 : ℤ)⟧' = 0 := comp_distTriang_mor_zero₃₁ _ hT
      have : δ ≫ (i ≫ p)⟦(1 : ℤ)⟧' = 0 := by rw [Functor.map_comp, ← assoc, h0, zero_comp]
      exact (cancel_mono ((i ≫ p)⟦(1 : ℤ)⟧' )).1 (this.trans zero_comp.symm)
    obtain ⟨s, hs⟩ := Triangle.coyoneda_exact₃ _ hT (𝟙 X) (by subst hδ; exact comp_zero)
    exact P.prop_of_retract { i := s, r := q, retract := hs.symm } (prop_free P hP r)
  | succ d ih =>
    obtain ⟨r, q, hq⟩ := exists_free_cover (R := R) (U := U) X
    obtain ⟨K, i, δ, hT⟩ := distinguished_cocone_triangle₁ q
    have hK : ∀ m : ℤ, m ≠ 0 → ∀ g : U ⟶ K⟦m⟧, g = 0 := fun m hm =>
      kernel_concentrated hT hU hq hm fun f h1 => hX (m - 1) (by omega) f
    let α : (U ⟶ K) →ₗ[R] (U ⟶ free U r) := Linear.rightComp R U i
    let β : (U ⟶ free U r) →ₗ[R] (U ⟶ X) := Linear.rightComp R U q
    have hαβ : Function.Exact α β := fun g => by
      refine ⟨fun hg => ?_, ?_⟩
      · obtain ⟨y, hy⟩ := Triangle.coyoneda_exact₂ _ hT g hg
        exact ⟨y, hy.symm⟩
      · rintro ⟨y, rfl⟩
        change (y ≫ i) ≫ q = 0
        rw [assoc, show i ≫ q = 0 from comp_distTriang_mor_zero₁₂ _ hT, comp_zero]
    have hα : Function.Injective α := (injective_iff_map_eq_zero α).2 fun g hg => by
      obtain ⟨y, hy⟩ := Triangle.coyoneda_exact₂ _ (inv_rot_of_distTriang _ hT) g hg
      obtain rfl : y = 0 := hX (-1) (by omega) y
      exact hy.trans zero_comp
    have : Module.Finite R (U ⟶ free U r) := Module.Finite.equiv (freeHomEquiv hend r)
    have : Module.Finite R (U ⟶ K) := Module.Finite.of_injective α hα
    refine P.ext_of_isTriangulatedClosed₃ _ hT (ih K hK ?_) (prop_free P hP r)
    have : Module.Projective R (U ⟶ free U r) := Module.Projective.of_equiv (freeHomEquiv hend r)
    have hproj : Projective (ModuleCat.of R (U ⟶ free U r)) :=
      (IsProjective.iff_projective (U ⟶ free U r)).1 this
    exact (ModuleCat.shortComplex_shortExact
      (ModuleCat.shortComplexOfCompEqZero α β hαβ.linearMap_comp_eq_zero) hαβ hα hq
      ).hasProjectiveDimensionLT_X₃_iff d hproj |>.1 hd

include hend hU hgen hP in
/-- If all finite modules have finite projective dimension, an object with finite groups in the
degrees `-l` to `0` and none outside is in every thick subcategory containing `U`. -/
theorem prop_of_range_of_finite
    (hpd : ∀ M : ModuleCat.{v} R, Module.Finite R M → ∃ d, HasProjectiveDimensionLT M d)
    (l : ℕ) (X : C) (hfin : ∀ m : ℤ, Module.Finite R (U ⟶ X⟦m⟧))
    (hpos : ∀ m : ℤ, 0 < m → ∀ f : U ⟶ X⟦m⟧, f = 0)
    (hneg : ∀ m : ℤ, m < -(l : ℤ) → ∀ f : U ⟶ X⟦m⟧, f = 0) : P X := by
  have := hfin
  have : Module.Finite R (U ⟶ X) := Module.Finite.equiv (shiftZeroHomEquiv (R := R) U X)
  induction l generalizing X with
  | zero =>
    obtain ⟨d, hd⟩ := hpd (ModuleCat.of R (U ⟶ X)) inferInstance
    refine prop_of_hasProjectiveDimensionLT P hend hU hgen hP d X (fun m hm => ?_)
      (hasProjectiveDimensionLT_of_ge _ d (d + 1) (by omega))
    rcases lt_or_gt_of_ne hm with h | h
    · exact hneg m (by omega)
    · exact hpos m h
  | succ l ih =>
    obtain ⟨r, q, hq⟩ := exists_free_cover (R := R) (U := U) X
    obtain ⟨K, i, δ, hT⟩ := distinguished_cocone_triangle₁ q
    have hKfin : ∀ m : ℤ, Module.Finite R (U ⟶ K⟦m⟧) := fun m =>
      kernel_finite hT hend hU m (hfin _)
    have hKpos : ∀ m : ℤ, 0 < m → ∀ g : U ⟶ K⟦m⟧, g = 0 := fun m hm =>
      kernel_concentrated hT hU hq (by omega) fun f h1 => hpos (m - 1) (by omega) f
    have hKneg : ∀ m : ℤ, m < -(l : ℤ) → ∀ g : U ⟶ K⟦m⟧, g = 0 := fun m hm =>
      kernel_concentrated hT hU hq (by omega) fun f _ => hneg (m - 1) (by omega) f
    exact P.ext_of_isTriangulatedClosed₃ _ hT
      (ih K hKfin hKpos hKneg
        hKfin (Module.Finite.equiv (shiftZeroHomEquiv (R := R) U K)))
      (prop_free P hP r)

include hend hU hgen hP in
/-- If all finite modules have finite projective dimension, an object whose groups are finite and
bounded is in every thick subcategory containing `U`: coherent objects are perfect. -/
theorem prop_of_bounded_of_finite
    (hpd : ∀ M : ModuleCat.{v} R, Module.Finite R M → ∃ d, HasProjectiveDimensionLT M d)
    (a b : ℤ) (X : C) (hfin : ∀ m : ℤ, Module.Finite R (U ⟶ X⟦m⟧))
    (hbdd : ∀ m : ℤ, (m < a ∨ b < m) → ∀ f : U ⟶ X⟦m⟧, f = 0) : P X := by
  refine (P.prop_shift_iff_of_isStableUnderShift X b).1
    (prop_of_range_of_finite P hend hU hgen hP hpd (b - a).toNat (X⟦b⟧) (fun m => ?_)
      (fun m hm f => ?_) fun m hm f => ?_)
  · have := hfin (b + m)
    exact Module.Finite.equiv (shiftHomEquiv (R := R) U X b m (b + m) rfl).symm
  all_goals
    exact (shiftHomEquiv (R := R) U X b m (b + m) rfl).injective
      ((hbdd (b + m) (by omega) _).trans (map_zero _).symm)

end CategoryTheory.PerfectGeneration
