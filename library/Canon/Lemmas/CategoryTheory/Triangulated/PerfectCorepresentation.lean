import Canon.Lemmas.CategoryTheory.Triangulated.CompactThick
import Canon.Lemmas.CategoryTheory.Triangulated.UniversalArrowTarget
import Mathlib.CategoryTheory.Idempotents.Basic
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
import Mathlib.CategoryTheory.ObjectProperty.Retract
import Mathlib.CategoryTheory.Abelian.Projective.Dimension
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.RingTheory.Noetherian.Basic

/-!
# Perfect corepresenting objects by attaching cells

Let `G : D ⥤ C` be exact, `X` an object of `C` and `U` an object of `D` without self-extensions
in nonzero degrees, whose ring of endomorphisms `R` is left noetherian of finite global dimension.
If the groups `Hom(X, G(U⟦n⟧))` are finitely generated over `R` and vanish outside finitely many
degrees, then there is an object `A` built from `U` by finitely many cells and one retract with an
arrow `X ⟶ G A` that is universal at every shift of `U`: one attaches cells degree by degree
downwards, and a kernel that is projective is killed by a retract of a finite sum.

## Main results

* `CategoryTheory.PerfectCorepresentation.exists_universalAt`: the object and the arrow.
* `CategoryTheory.Functor.prop_universalAt_sigma`: universality passes to coproducts.
-/

noncomputable section

open CategoryTheory Category Limits Pretriangulated
open ZeroObject

universe w v

namespace CategoryTheory

namespace Functor

open Triangulated.CompactThick

variable {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]
  (F : D ⥤ C) [F.Additive] [HasCoproducts.{w} C] [HasCoproducts.{w} D]
  [∀ J : Type w, PreservesColimitsOfShape (Discrete J) F]

/-- An arrow out of a compact object to the image of a compact object is universal at a coproduct
as soon as it is universal at the summands. -/
theorem bijective_comp_map_sigma {X : C} {L : D} (η : X ⟶ F.obj L)
    (hX : factorsFiniteSums.{w} C X) (hL : factorsFiniteSums.{w} D L) {J : Type w} (Y : J → D)
    (h : ∀ j, Function.Bijective fun φ : L ⟶ Y j => η ≫ F.map φ) :
    Function.Bijective fun φ : L ⟶ ∐ Y => η ≫ F.map φ := by
  classical
  refine ⟨fun f g hfg => sub_eq_zero.1 ?_, fun k => ?_⟩
  · obtain ⟨s, hs⟩ := hL Y (f - g)
    rw [← hs, sigmaRestrict, Preadditive.comp_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    have h₀ : (f - g) ≫ sigmaProj Y j = 0 := (h j).1 (by
      dsimp only at hfg ⊢
      rw [F.map_zero, comp_zero, F.map_comp, F.map_sub, Preadditive.sub_comp,
        Preadditive.comp_sub, ← assoc, hfg, ← assoc, sub_self])
    rw [← assoc, h₀, zero_comp]
  · obtain ⟨s, hs⟩ := hX (fun j => F.obj (Y j)) (k ≫ CategoryTheory.inv (sigmaComparison F Y))
    choose a ha using fun j =>
      (h j).2 ((k ≫ CategoryTheory.inv (sigmaComparison F Y)) ≫ sigmaProj (fun j => F.obj (Y j)) j)
    refine ⟨∑ j ∈ s, a j ≫ Sigma.ι Y j, ?_⟩
    dsimp only at ha ⊢
    rw [← cancel_mono (CategoryTheory.inv (sigmaComparison F Y)), F.map_sum, Preadditive.comp_sum,
      Preadditive.sum_comp]
    refine Eq.trans ?_ hs
    rw [sigmaRestrict, Preadditive.comp_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [F.map_comp, ← assoc η, ha, ← ι_comp_sigmaComparison F Y j]
    simp only [assoc, IsIso.hom_inv_id, comp_id]

variable [HasZeroObject C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C] [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [Pretriangulated D]

omit [HasShift C ℤ] [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  [HasZeroObject D] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] in
/-- The objects at which such an arrow is universal are closed under coproducts. -/
theorem prop_universalAt_sigma {X : C} {L : D} (η : X ⟶ F.obj L)
    (hX : factorsFiniteSums.{w} C X) (hL : factorsFiniteSums.{w} D L) (J : Type w) :
    (F.universalAt η).IsClosedUnderColimitsOfShape (Discrete J) :=
  ⟨fun Z ⟨p⟩ n => by
    let K : J → D := fun j => (p.diag.obj ⟨j⟩)⟦n⟧
    let e : ∐ K ≅ Z⟦n⟧ := IsColimit.coconePointsIsoOfNatIso
      (colimit.isColimit (Discrete.functor K))
      (isColimitOfPreserves (shiftFunctor D n) p.isColimit)
      (Discrete.natIso fun _ => Iso.refl _)
    exact bijective_comp_map_of_iso e
      (F.bijective_comp_map_sigma η hX hL K fun j => p.prop_diag_obj ⟨j⟩ n)⟩

end Functor

namespace PerfectCorepresentation

variable {C D : Type*} [Category* C] [Category.{v} D] [Preadditive C] [HasZeroObject C]
  [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  [Preadditive D] [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [Pretriangulated D] (G : D ⥤ C) [G.CommShift ℤ] [G.IsTriangulated] (U : D)
  {R : Type v} [Ring R] (ρ : R ≃+* End U)

/-- The endomorphisms of `U⟦n⟧` given by the scalars. -/
def scalar (n : ℤ) : R ≃+* End (U⟦n⟧) :=
  ρ.trans
    { Equiv.ofBijective (fun f : End U => (f⟦n⟧' : End (U⟦n⟧)))
        ((Functor.FullyFaithful.ofFullyFaithful (shiftFunctor D n)).map_bijective _ _) with
      map_mul' := fun f g => (shiftFunctor D n).map_comp g f
      map_add' := fun _ _ => (shiftFunctor D n).map_add }

/-- Maps into `U⟦n⟧` as a module over the scalars, acting by composition. -/
@[implicit_reducible]
def homModule (A : D) (n : ℤ) : Module R (A ⟶ U⟦n⟧) :=
  Module.compHom _ (scalar U ρ n).toRingHom

omit [HasZeroObject D] [Pretriangulated D] in
theorem smul_def {A : D} {n : ℤ} (r : R) (x : A ⟶ U⟦n⟧) :
    letI := homModule U ρ A n
    r • x = x ≫ (scalar U ρ n r : U⟦n⟧ ⟶ U⟦n⟧) :=
  rfl

variable (hU : ∀ a b : ℤ, a ≠ b → ∀ f : U⟦a⟧ ⟶ U⟦b⟧, f = 0) (m : ℕ) (c : ℤ)

/-- A finite sum of copies of `U⟦c⟧`. -/
abbrev cells : D := ⨁ fun _ : Fin m => U⟦c⟧

/-- Maps out of a finite sum of cells are tuples of scalars. -/
def cellsEquiv :
    letI := homModule U ρ (cells U m c) c
    (cells U m c ⟶ U⟦c⟧) ≃ₗ[R] (Fin m → R) :=
  letI := homModule U ρ (cells U m c) c
  LinearEquiv.symm
    { toFun := fun r => biproduct.desc fun i => (scalar U ρ c (r i) : U⟦c⟧ ⟶ U⟦c⟧)
      invFun := fun v i =>
        (scalar U ρ c).symm (biproduct.ι (fun _ : Fin m => U⟦c⟧) i ≫ v : U⟦c⟧ ⟶ U⟦c⟧)
      left_inv := fun r => funext fun i => by simp
      right_inv := fun v => biproduct.hom_ext' _ _ fun i => by simp
      map_add' := fun r s => biproduct.hom_ext' _ _ fun i => by
        simp only [Pi.add_apply, map_add, biproduct.ι_desc, Preadditive.comp_add]
      map_smul' := fun a r => biproduct.hom_ext' _ _ fun i => by
        simp only [RingHom.id_apply, smul_def, Pi.smul_apply, smul_eq_mul, biproduct.ι_desc,
          map_mul, End.mul_def, biproduct.ι_desc_assoc] }

variable {U m c}

include hU in
/-- Maps from cells of another degree into a shift of `U` vanish. -/
theorem cells_hom_eq_zero {b : ℤ} (hb : c ≠ b) (v : cells U m c ⟶ U⟦b⟧) : v = 0 :=
  biproduct.hom_ext' _ _ fun _ => (hU c b hb _).trans comp_zero.symm

/-- A tuple of maps into the cells followed by scalars is the combination of the maps. -/
theorem lift_comp_cellsEquiv_symm {A : D} (z : Fin m → (A ⟶ U⟦c⟧)) (r : Fin m → R) :
    letI := homModule U ρ A c
    biproduct.lift z ≫ (cellsEquiv U ρ m c).symm r = ∑ i, r i • z i := by
  simp [cellsEquiv, biproduct.lift_desc, smul_def]

/-- Cells lie in every triangulated property containing `U`. -/
theorem prop_cells (P : ObjectProperty D) [P.IsTriangulated] [P.IsClosedUnderIsomorphisms]
    (hP : P U) : P (cells U m c) :=
  P.prop_of_iso (biproduct.isoProduct _).symm
    (P.prop_limit _ fun _ => P.le_shift c U hP)

section Step

variable {A A' S : D} {u : A' ⟶ A} {z : A ⟶ S} {h : S ⟶ A'⟦(1 : ℤ)⟧}
  (hT : Triangle.mk u z h ∈ distTriang D)

include hT

/-- A map out of the fibre whose translate kills the connecting map comes from the object. -/
theorem exists_eq_comp_of_comp_eq_zero {Y : D} (g : A' ⟶ Y) (hg : h ≫ g⟦(1 : ℤ)⟧' = 0) :
    ∃ f : A ⟶ Y, g = u ≫ f := by
  obtain ⟨f, hf⟩ := (Triangle.mk u z h).rotate.rotate.yoneda_exact₂
    (rot_of_distTriang _ (rot_of_distTriang _ hT)) ((shiftFunctor D (1 : ℤ)).map g) hg
  obtain ⟨f, rfl⟩ := (shiftFunctor D (1 : ℤ)).map_surjective (X := A) (Y := Y) f
  refine ⟨-f, (shiftFunctor D (1 : ℤ)).map_injective ?_⟩
  refine hf.trans ?_
  change (-(shiftFunctor D (1 : ℤ)).map u) ≫ f⟦(1 : ℤ)⟧' = (u ≫ (-f))⟦(1 : ℤ)⟧'
  simp

/-- A map out of the cofibre that kills the object comes from the translate of the fibre. -/
theorem exists_eq_connecting_comp {Y : D} (v : S ⟶ Y) (hv : z ≫ v = 0) :
    ∃ g : A'⟦(1 : ℤ)⟧ ⟶ Y, v = h ≫ g :=
  (Triangle.mk u z h).rotate.yoneda_exact₂ (rot_of_distTriang _ hT) v hv

omit [G.CommShift ℤ] [G.IsTriangulated] in
theorem comp_eq_zero {Y : D} (v : S ⟶ Y) : u ≫ z ≫ v = 0 := by
  rw [show u ≫ z ≫ v = (u ≫ z) ≫ v from (assoc _ _ _).symm,
    show u ≫ z = 0 from comp_distTriang_mor_zero₁₂ _ hT, zero_comp]

end Step

variable (U c) in
/-- An arrow `η : X ⟶ G A` universal at the shifts of `U` above degree `c` and surjective in
degree `c`, where the maps out of `A` are finitely generated and below which there are none. -/
structure IsUniversalAbove {X : C} {A : D} (η : X ⟶ G.obj A) : Prop where
  eq_zero : ∀ n < c, ∀ x : A ⟶ U⟦n⟧, x = 0
  bijective : ∀ n, c < n → Function.Bijective fun x : A ⟶ U⟦n⟧ => η ≫ G.map x
  surjective : Function.Surjective fun x : A ⟶ U⟦c⟧ => η ≫ G.map x
  finite : letI := homModule U ρ A c; Module.Finite R (A ⟶ U⟦c⟧)

include hU in
/-- **Killing a kernel.** Let `K` be the kernel of `Hom(A, U⟦c⟧) → Hom(X, G U⟦c⟧)`, spanned by
the components of `z`. The fibre of `z` is universal in degree `c` and above, has no maps below
degree `c - 1`, and there it has the relations among the components. -/
theorem exists_kill {X : C} {A : D} (η : X ⟶ G.obj A) (hA : IsUniversalAbove G U ρ c η)
    (z : A ⟶ cells U m c) (hz : η ≫ G.map z = 0)
    (hK : ∀ x : A ⟶ U⟦c⟧, η ≫ G.map x = 0 → ∃ v : cells U m c ⟶ U⟦c⟧, x = z ≫ v) :
    ∃ (A' : D) (u : A' ⟶ A) (h : cells U m c ⟶ A'⟦(1 : ℤ)⟧) (η' : X ⟶ G.obj A'),
      Triangle.mk u z h ∈ distTriang D ∧
      η' ≫ G.map u = η ∧
      (∀ n < c - 1, ∀ x : A' ⟶ U⟦n⟧, x = 0) ∧
      (∀ n, c - 1 < n → Function.Bijective fun x : A' ⟶ U⟦n⟧ => η' ≫ G.map x) ∧
      letI := homModule U ρ A' (c - 1)
      ∃ θ : (A' ⟶ U⟦c - 1⟧) →ₗ[R] (Fin m → R), Function.Injective θ ∧
        ∀ r, r ∈ Set.range θ ↔ z ≫ (cellsEquiv U ρ m c).symm r = 0 := by
  obtain ⟨A', u, h, hT⟩ := distinguished_cocone_triangle₁ z
  obtain ⟨η', hη'⟩ : ∃ η' : X ⟶ G.obj A', η = η' ≫ G.map u :=
    (G.mapTriangle.obj (Triangle.mk u z h)).coyoneda_exact₂ (G.map_distinguished _ hT) η hz
  have hδ : ∀ {b : ℤ}, c ≠ b + 1 → ∀ g : A' ⟶ U⟦b⟧, ∃ f : A ⟶ U⟦b⟧, g = u ≫ f :=
    fun {b} hb g => exists_eq_comp_of_comp_eq_zero hT g (by
      rw [← cancel_mono ((shiftFunctorAdd D b 1).inv.app U), zero_comp]
      exact cells_hom_eq_zero hU hb _)
  have hev : ∀ {Y : D} (x : A ⟶ Y), η' ≫ G.map (u ≫ x) = η ≫ G.map x := fun x => by
    rw [G.map_comp, ← assoc, ← hη']
  refine ⟨A', u, h, η', hT, hη'.symm, fun n hn g => ?_,
    fun n hn => ⟨fun g g' hg => ?_, fun y => ?_⟩,
    ?_⟩
  · obtain ⟨f, rfl⟩ := hδ (by omega) g
    rw [hA.eq_zero n (by omega) f, comp_zero]
  · obtain ⟨f, hf⟩ := hδ (by omega) (g - g')
    have h0 : η ≫ G.map f = 0 := by
      rw [← hev, ← hf, G.map_sub, Preadditive.comp_sub, sub_eq_zero]
      exact hg
    rw [← sub_eq_zero, hf]
    rcases eq_or_lt_of_le (show c ≤ n by omega) with rfl | hcn
    · obtain ⟨v, rfl⟩ := hK f h0
      exact comp_eq_zero hT v
    · rw [(hA.bijective n hcn).1 (a₁ := f) (a₂ := 0) (by simp [h0]), comp_zero]
  · rcases eq_or_lt_of_le (show c ≤ n by omega) with rfl | hcn
    · obtain ⟨x, hx⟩ := hA.surjective y
      exact ⟨u ≫ x, (hev x).trans hx⟩
    · obtain ⟨x, hx⟩ := (hA.bijective n hcn).2 y
      exact ⟨u ≫ x, (hev x).trans hx⟩
  · let := homModule U ρ A' (c - 1)
    let := homModule U ρ (cells U m c) c
    let k : (U⟦c - 1⟧)⟦(1 : ℤ)⟧ ⟶ U⟦c⟧ :=
      (shiftFunctorAdd' D (c - 1) 1 c (by omega)).inv.app U
    have hk : ∀ r, (scalar U ρ (c - 1) r : U⟦c - 1⟧ ⟶ U⟦c - 1⟧)⟦(1 : ℤ)⟧' ≫ k =
        k ≫ (scalar U ρ c r : U⟦c⟧ ⟶ U⟦c⟧) := fun r =>
      (shiftFunctorAdd' D (c - 1) 1 c (by omega)).inv.naturality (ρ r)
    let θ₀ : (A' ⟶ U⟦c - 1⟧) →ₗ[R] (cells U m c ⟶ U⟦c⟧) :=
      { toFun := fun g => h ≫ g⟦(1 : ℤ)⟧' ≫ k
        map_add' := fun g g' => by
          simp only [Functor.map_add, Preadditive.add_comp, Preadditive.comp_add]
        map_smul' := fun r g => by
          simp only [smul_def, Functor.map_comp, assoc, RingHom.id_apply, hk] }
    refine ⟨(cellsEquiv U ρ m c).toLinearMap ∘ₗ θ₀, ?_, fun r => ⟨?_, fun hr => ?_⟩⟩
    · refine (injective_iff_map_eq_zero _).2 fun g hg => ?_
      have h0 : (h ≫ (shiftFunctor D (1 : ℤ)).map g) ≫ k = 0 := by
        rw [assoc]
        exact (cellsEquiv U ρ m c).map_eq_zero_iff.1 hg
      obtain ⟨f, rfl⟩ := exists_eq_comp_of_comp_eq_zero hT g
        ((cancel_mono k).1 (h0.trans zero_comp.symm))
      rw [hA.eq_zero (c - 1) (by omega) f, comp_zero]
    · rintro ⟨g, rfl⟩
      rw [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
      change z ≫ h ≫ g⟦(1 : ℤ)⟧' ≫ k = 0
      rw [← assoc, show z ≫ h = 0 from comp_distTriang_mor_zero₂₃ _ hT, zero_comp]
    · obtain ⟨g, hg⟩ := exists_eq_connecting_comp hT _ hr
      obtain ⟨g', hg'⟩ := (shiftFunctor D (1 : ℤ)).map_surjective (g ≫ inv k)
      refine ⟨g', ?_⟩
      show cellsEquiv U ρ m c (h ≫ g'⟦(1 : ℤ)⟧' ≫ k) = r
      rw [hg', assoc, IsIso.inv_hom_id, comp_id, ← hg, LinearEquiv.apply_symm_apply]

variable (U c) in
/-- The kernel of the evaluation at an arrow. -/
def evalKer {X : C} {A : D} (η : X ⟶ G.obj A) :
    letI := homModule U ρ A c
    Submodule R (A ⟶ U⟦c⟧) :=
  letI := homModule U ρ A c
  { carrier := {x | η ≫ G.map x = 0}
    zero_mem' := by simp
    add_mem' := fun {a b} (ha : η ≫ G.map a = 0) (hb : η ≫ G.map b = 0) =>
      show η ≫ G.map (a + b) = 0 by rw [G.map_add, Preadditive.comp_add, ha, hb, add_zero]
    smul_mem' := fun r x (hx : η ≫ G.map x = 0) =>
      show η ≫ G.map (r • x) = 0 by rw [smul_def, G.map_comp, ← assoc, hx, zero_comp] }

omit hU in
/-- An arrow killed by the components kills a tuple. -/
theorem comp_map_lift_eq_zero {X : C} {A : D} (η : X ⟶ G.obj A) (z : Fin m → (A ⟶ U⟦c⟧))
    (hz : ∀ i, η ≫ G.map (z i) = 0) : η ≫ G.map (biproduct.lift z) = 0 := by
  rw [biproduct.lift_eq, G.map_sum, Preadditive.comp_sum]
  exact Finset.sum_eq_zero fun i _ => by rw [G.map_comp, ← assoc, hz, zero_comp]

variable [IsNoetherianRing R]

include hU in
/-- **One degree of cells**: the kernel in degree `c` is killed and generators are added one
degree below. -/
theorem exists_step {X : C} {A : D} (η : X ⟶ G.obj A) (hA : IsUniversalAbove G U ρ c η)
    {p : ℕ} (y : Fin p → (X ⟶ G.obj (U⟦c - 1⟧)))
    (hy : ∀ x, ∃ r : Fin p → R, x = ∑ i, y i ≫ G.map (scalar U ρ (c - 1) (r i))) :
    ∃ (A'' : D) (η'' : X ⟶ G.obj A''), IsUniversalAbove G U ρ (c - 1) η'' ∧
      ∀ (P : ObjectProperty D) [P.IsTriangulated] [P.IsClosedUnderIsomorphisms],
        P U → P A → P A'' := by
  let := homModule U ρ A c
  have := hA.finite
  obtain ⟨m, z, hz⟩ := Submodule.fg_iff_exists_fin_generating_family.1
    (IsNoetherian.noetherian (evalKer G U ρ c η))
  have hzmem : ∀ i, η ≫ G.map (z i) = 0 := fun i =>
    (hz ▸ Submodule.subset_span ⟨i, rfl⟩ : z i ∈ evalKer G U ρ c η)
  obtain ⟨A', u, h, η', hT, -, h₀, hbij, θ, hθ, -⟩ := exists_kill G ρ hU η hA (biproduct.lift z)
    (comp_map_lift_eq_zero G η z hzmem) (fun x hx => by
      obtain ⟨r, hr⟩ := (Submodule.mem_span_range_iff_exists_fun R).1
        (hz.symm ▸ (hx : x ∈ evalKer G U ρ c η) : x ∈ Submodule.span R (Set.range z))
      exact ⟨_, hr.symm.trans (lift_comp_cellsEquiv_symm ρ z r).symm⟩)
  let N := cells U p (c - 1)
  let η'' : X ⟶ G.obj (A' ⊞ N) := η' ≫ G.map biprod.inl +
    ∑ i, y i ≫ G.map (biproduct.ι (fun _ : Fin p => U⟦c - 1⟧) i ≫ biprod.inr)
  have hval : ∀ {Y : D} (x : A' ⊞ N ⟶ Y), η'' ≫ G.map x = η' ≫ G.map (biprod.inl ≫ x) +
      ∑ i, y i ≫ G.map (biproduct.ι (fun _ : Fin p => U⟦c - 1⟧) i ≫ biprod.inr ≫ x) := fun x => by
    simp only [η'', Preadditive.add_comp, Preadditive.sum_comp, G.map_comp, assoc]
    rfl
  refine ⟨A' ⊞ N, η'', ⟨fun n hn x => ?_, fun n hn => ?_, fun x => ?_, ?_⟩, fun P _ _ hPU hPA => ?_⟩
  · exact biprod.hom_ext' _ _ ((h₀ n hn _).trans comp_zero.symm)
      ((cells_hom_eq_zero hU hn.ne' _).trans comp_zero.symm)
  · have e : ∀ x : A' ⊞ N ⟶ U⟦n⟧, η'' ≫ G.map x = η' ≫ G.map (biprod.inl ≫ x) := fun x => by
      have hx : biprod.inr ≫ x = 0 := cells_hom_eq_zero hU hn.ne _
      rw [hval, hx]
      simp
    refine ⟨fun x x' hxx => biprod.hom_ext' _ _ ((hbij n hn).1 ?_)
      ((cells_hom_eq_zero hU hn.ne _).trans (cells_hom_eq_zero hU hn.ne _).symm), fun x => ?_⟩
    · exact (e x).symm.trans (hxx.trans (e x'))
    · obtain ⟨g, hg⟩ := (hbij n hn).2 x
      exact ⟨biprod.desc g 0, (e _).trans (by rw [biprod.inl_desc]; exact hg)⟩
  · obtain ⟨r, rfl⟩ := hy x
    refine ⟨biprod.desc 0 ((cellsEquiv U ρ p (c - 1)).symm r), (hval _).trans ?_⟩
    simp [cellsEquiv]
  · let := homModule U ρ A' (c - 1)
    let := homModule U ρ N (c - 1)
    let := homModule U ρ (A' ⊞ N) (c - 1)
    let l : ∀ {B B' : D} (f : B ⟶ B'),
        letI := homModule U ρ B (c - 1)
        letI := homModule U ρ B' (c - 1)
        (B' ⟶ U⟦c - 1⟧) →ₗ[R] (B ⟶ U⟦c - 1⟧) := fun {B B'} f =>
      letI := homModule U ρ B (c - 1)
      letI := homModule U ρ B' (c - 1)
      { toFun := fun x => f ≫ x
        map_add' := fun x x' => Preadditive.comp_add ..
        map_smul' := fun r x => (assoc _ _ _).symm }
    refine Module.Finite.of_injective
      ((θ ∘ₗ l biprod.inl).prod ((cellsEquiv U ρ p (c - 1)).toLinearMap ∘ₗ l biprod.inr))
      fun x x' hxx => ?_
    obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 hxx
    exact biprod.hom_ext' _ _ (hθ h₁) ((cellsEquiv U ρ p (c - 1)).injective h₂)
  · have hPA' : P A' := P.ext_of_isTriangulatedClosed₁ _ hT hPA (prop_cells P hPU)
    exact P.ext_of_isTriangulatedClosed₂ _ (binaryBiproductTriangle_distinguished A' N) hPA'
      (prop_cells P hPU)

variable [IsIdempotentComplete D] {a : ℤ} {X : C}
  (hlow : ∀ n < a, ∀ x : X ⟶ G.obj (U⟦n⟧), x = 0)

omit [IsNoetherianRing R] in
include hU hlow in
/-- **A projective kernel** is killed by a retract of a finite sum of cells. -/
theorem exists_universalAt_of_projective {A : D} (η : X ⟶ G.obj A)
    (hA : IsUniversalAbove G U ρ c η) (hc : c < a)
    (hproj : letI := homModule U ρ A c; Module.Projective R (A ⟶ U⟦c⟧)) :
    ∃ (L : D) (η' : X ⟶ G.obj L), G.universalAt η' U ∧
      ∀ (P : ObjectProperty D) [P.IsTriangulated] [P.IsClosedUnderIsomorphisms]
        [P.IsStableUnderRetracts], P U → P A → P L := by
  let := homModule U ρ A c
  have := hA.finite
  have := hproj
  obtain ⟨m, π, hπ⟩ := Module.Finite.exists_fin' R (A ⟶ U⟦c⟧)
  obtain ⟨s, hs⟩ := Module.projective_lifting_property π LinearMap.id hπ
  classical
  let z : Fin m → (A ⟶ U⟦c⟧) := fun i => π (Pi.single i 1)
  have hzr : ∀ r, biproduct.lift z ≫ (cellsEquiv U ρ m c).symm r = π r := fun r => by
    rw [lift_comp_cellsEquiv_symm, π.pi_apply_eq_sum_univ]
    exact Finset.sum_congr rfl fun i _ => congrArg (r i • π ·) (funext fun j => by
      simp [Pi.single_apply, eq_comm])
  let := homModule U ρ (cells U m c) c
  let e : cells U m c ⟶ cells U m c :=
    biproduct.lift fun j => (cellsEquiv U ρ m c).symm (s (π (Pi.single j 1)))
  have her : ∀ r, e ≫ (cellsEquiv U ρ m c).symm r =
      (cellsEquiv U ρ m c).symm (s (π r)) := fun r => by
    rw [lift_comp_cellsEquiv_symm]
    simp only [← map_smul, ← map_sum, ← Pi.single_smul, smul_eq_mul, mul_one,
      Finset.univ_sum_single]
  have hπs : ∀ x, π (s x) = x := fun x => LinearMap.congr_fun hs x
  have hext : ∀ {B : D} (v w : B ⟶ cells U m c),
      (∀ r, v ≫ (cellsEquiv U ρ m c).symm r = w ≫ (cellsEquiv U ρ m c).symm r) → v = w :=
    fun v w hvw => biproduct.hom_ext _ _ fun j => by
      have := hvw (cellsEquiv U ρ m c (biproduct.π _ j))
      rwa [LinearEquiv.symm_apply_apply] at this
  obtain ⟨S, i, p, hip, hpi⟩ := IsIdempotentComplete.idempotents_split (cells U m c) e
    (hext _ _ fun r => by rw [assoc, her, her, hπs])
  have hze : biproduct.lift z ≫ e = biproduct.lift z :=
    hext _ _ fun r => by rw [assoc, her, hzr, hzr, hπs]
  have hη : η ≫ G.map (biproduct.lift z) = 0 :=
    comp_map_lift_eq_zero G η z fun i => hlow c hc _
  obtain ⟨L, u, h, hT⟩ := distinguished_cocone_triangle₁ (biproduct.lift z ≫ p)
  obtain ⟨η', hη'⟩ : ∃ η' : X ⟶ G.obj L, η = η' ≫ G.map u :=
    (G.mapTriangle.obj (Triangle.mk u _ h)).coyoneda_exact₂ (G.map_distinguished _ hT) η
      (show η ≫ G.map (biproduct.lift z ≫ p) = 0 by rw [G.map_comp, ← assoc, hη, zero_comp])
  have hv : ∀ {b : ℤ} (v : S ⟶ U⟦b⟧), (biproduct.lift z ≫ p) ≫ v = 0 → v = 0 := fun {b} v hzv => by
    rw [← id_comp v, ← hip, assoc]
    rcases ne_or_eq c b with hb | rfl
    · rw [cells_hom_eq_zero hU hb (p ≫ v), comp_zero]
    · obtain ⟨r, hr⟩ := (cellsEquiv U ρ m c).symm.surjective (p ≫ v)
      rw [assoc, ← hr, hzr] at hzv
      have hev : e ≫ p ≫ v = p ≫ v := by rw [← hpi, assoc, reassoc_of% hip]
      rw [← hev, ← hr, her, hzv, map_zero, map_zero, comp_zero]
  have hδ : ∀ {n : ℤ} (g : L ⟶ U⟦n⟧), ∃ f : A ⟶ U⟦n⟧, g = u ≫ f := fun {n} g =>
    exists_eq_comp_of_comp_eq_zero hT g (by
      rw [← cancel_mono ((shiftFunctorAdd D n 1).inv.app U), zero_comp]
      refine hv _ ?_
      have h0 : (biproduct.lift z ≫ p) ≫ h = 0 := comp_distTriang_mor_zero₂₃ _ hT
      rw [assoc h, ← assoc, h0, zero_comp])
  have hev : ∀ {Y : D} (x : A ⟶ Y), η' ≫ G.map (u ≫ x) = η ≫ G.map x := fun x => by
    rw [G.map_comp, ← assoc, ← hη']
  refine ⟨L, η', fun n => ⟨fun g g' hg => ?_, fun y => ?_⟩, fun P _ _ _ hPU hPA => ?_⟩
  · obtain ⟨f, hf⟩ := hδ (g - g')
    rw [← sub_eq_zero, hf]
    rcases lt_trichotomy n c with hn | rfl | hn
    · rw [hA.eq_zero n hn f, comp_zero]
    · obtain ⟨r, rfl⟩ := hπ f
      have h1 : π r = (biproduct.lift z ≫ p) ≫ i ≫ (cellsEquiv U ρ m _).symm r := by
        rw [assoc, ← assoc p, hpi, ← assoc, hze, hzr]
      rw [h1]
      exact comp_eq_zero hT _
    · rw [(hA.bijective n hn).1 (a₁ := f) (a₂ := 0) (by
        dsimp only
        rw [G.map_zero, comp_zero, ← hev, ← hf, G.map_sub, Preadditive.comp_sub, sub_eq_zero]
        exact hg), comp_zero]
  · rcases le_or_gt n c with hn | hn
    · exact ⟨0, by dsimp only; rw [G.map_zero, comp_zero, hlow n (by omega) y]⟩
    · obtain ⟨x, hx⟩ := (hA.bijective n hn).2 y
      exact ⟨u ≫ x, (hev x).trans hx⟩
  · exact P.ext_of_isTriangulatedClosed₁ _ hT hPA
      (P.prop_of_retract ⟨i, p, hip⟩ (prop_cells P hPU))

include hU hlow in
/-- Below the range of degrees the projective dimension of the maps out drops at each step. -/
theorem exists_universalAt_of_hasProjectiveDimensionLT {A : D} (η : X ⟶ G.obj A)
    (hA : IsUniversalAbove G U ρ c η) (hc : c < a) (k : ℕ)
    (hk : letI := homModule U ρ A c
      HasProjectiveDimensionLT (ModuleCat.of R (A ⟶ U⟦c⟧)) (k + 1)) :
    ∃ (L : D) (η' : X ⟶ G.obj L), G.universalAt η' U ∧
      ∀ (P : ObjectProperty D) [P.IsTriangulated] [P.IsClosedUnderIsomorphisms]
        [P.IsStableUnderRetracts], P U → P A → P L := by
  induction k generalizing A c with
  | zero =>
    let := homModule U ρ A c
    have := hk
    exact exists_universalAt_of_projective G ρ hU hlow η hA hc
      ((IsProjective.iff_projective _).2 (projective_iff_hasProjectiveDimensionLT_one.2 hk))
  | succ k ih =>
    let := homModule U ρ A c
    have := hA.finite
    obtain ⟨m, π, hπ⟩ := Module.Finite.exists_fin' R (A ⟶ U⟦c⟧)
    classical
    let z : Fin m → (A ⟶ U⟦c⟧) := fun i => π (Pi.single i 1)
    have hzr : ∀ r, biproduct.lift z ≫ (cellsEquiv U ρ m c).symm r = π r := fun r => by
      rw [lift_comp_cellsEquiv_symm, π.pi_apply_eq_sum_univ]
      exact Finset.sum_congr rfl fun i _ => congrArg (r i • π ·) (funext fun j => by
        simp [Pi.single_apply, eq_comm])
    obtain ⟨A', u, h, η', hT, -, h₀, hbij, θ, hθ, hrange⟩ := exists_kill G ρ hU η hA
      (biproduct.lift z) (comp_map_lift_eq_zero G η z fun i => hlow c hc _) (fun x _ => by
        obtain ⟨r, rfl⟩ := hπ x
        exact ⟨_, (hzr r).symm⟩)
    let := homModule U ρ A' (c - 1)
    have hA' : IsUniversalAbove G U ρ (c - 1) η' :=
      ⟨h₀, hbij, fun y => ⟨0, by dsimp only; rw [G.map_zero, comp_zero, hlow _ (by omega) y]⟩,
        Module.Finite.of_injective θ hθ⟩
    let S : ShortComplex (ModuleCat R) := ShortComplex.mk (ModuleCat.ofHom θ) (ModuleCat.ofHom π)
      (ModuleCat.hom_ext (LinearMap.ext fun g =>
        (hzr _).symm.trans ((hrange _).1 ⟨g, rfl⟩)))
    have hS : S.ShortExact := ShortComplex.ShortExact.mk' (by
        rw [ShortComplex.ShortExact.moduleCat_exact_iff_function_exact]
        exact fun r => ⟨fun hr => (hrange r).2 ((hzr r).trans hr),
          fun ⟨g, hg⟩ => hg ▸ (hzr _).symm.trans ((hrange _).1 ⟨g, rfl⟩)⟩)
      ((ModuleCat.mono_iff_injective _).2 hθ) ((ModuleCat.epi_iff_surjective _).2 hπ)
    have h₂ : Projective S.X₂ := (IsProjective.iff_projective _).1 inferInstance
    obtain ⟨L, η'', hL, hP⟩ := ih η' hA' (by omega)
      (hS.hasProjectiveDimensionLT_X₁ (k + 1) (inferInstanceAs (HasProjectiveDimensionLT S.X₂ _))
        hk)
    exact ⟨L, η'', hL, fun P _ _ _ hPU hPA =>
      hP P hPU (P.ext_of_isTriangulatedClosed₁ _ hT hPA (prop_cells P hPU))⟩

omit hlow in
include hU in
/-- **A perfect corepresenting object.** If the groups `Hom(X, G(U⟦n⟧))` are finitely generated
over the endomorphisms of `U` and vanish outside finitely many degrees, an arrow from `X` to the
image of an object built from `U` is universal at the shifts of `U`. -/
theorem exists_universalAt {N : ℕ}
    (hR : ∀ (M : Type v) [AddCommGroup M] [Module R M] [Module.Finite R M],
      HasProjectiveDimensionLT (ModuleCat.of R M) N)
    (hfin : ∀ n : ℤ, ∃ (p : ℕ) (y : Fin p → (X ⟶ G.obj (U⟦n⟧))),
      ∀ x, ∃ r : Fin p → R, x = ∑ i, y i ≫ G.map (scalar U ρ n (r i)))
    (a b : ℤ) (hlow : ∀ n < a, ∀ x : X ⟶ G.obj (U⟦n⟧), x = 0)
    (hhigh : ∀ n, b < n → ∀ x : X ⟶ G.obj (U⟦n⟧), x = 0) :
    ∃ (L : D) (η : X ⟶ G.obj L), G.universalAt η U ∧
      ∀ (P : ObjectProperty D) [P.IsTriangulated] [P.IsClosedUnderIsomorphisms]
        [P.IsStableUnderRetracts], P U → P L := by
  have key : ∀ j : ℕ, ∃ (A : D) (η : X ⟶ G.obj A), IsUniversalAbove G U ρ (b + 1 - j) η ∧
      ∀ (P : ObjectProperty D) [P.IsTriangulated] [P.IsClosedUnderIsomorphisms], P U → P A := by
    intro j
    induction j with
    | zero =>
      refine ⟨0, 0, ⟨fun _ _ x => (isZero_zero D).eq_of_src _ _, fun n hn => ⟨fun x x' _ =>
          (isZero_zero D).eq_of_src _ _, fun y => ⟨0, ?_⟩⟩, fun y => ⟨0, ?_⟩, ?_⟩,
        fun P _ _ _ => P.prop_zero⟩
      · rw [hhigh n (by omega) y]; simp
      · rw [hhigh _ (by omega) y]; simp
      · have : Subsingleton ((0 : D) ⟶ U⟦b + 1 - (0 : ℕ)⟧) := ⟨(isZero_zero D).eq_of_src⟩
        infer_instance
    | succ j ih =>
      obtain ⟨A, η, hA, hPA⟩ := ih
      obtain ⟨p, y, hy⟩ := hfin (b + 1 - j - 1)
      obtain ⟨A', η', hA', hP⟩ := exists_step G ρ hU η hA y hy
      rw [show b + 1 - ((j + 1 : ℕ) : ℤ) = b + 1 - j - 1 by omega]
      exact ⟨A', η', hA', fun P _ _ hPU => hP P hPU (hPA P hPU)⟩
  obtain ⟨A, η, hA, hPA⟩ := key (b + 2 - a).toNat
  let := homModule U ρ A (b + 1 - (b + 2 - a).toNat)
  have := hA.finite
  have := hR (A ⟶ U⟦b + 1 - (b + 2 - a).toNat⟧)
  obtain ⟨L, η', hL, hP⟩ := exists_universalAt_of_hasProjectiveDimensionLT G ρ hU hlow η hA
    (by omega) N (hasProjectiveDimensionLT_of_ge _ N (N + 1) N.le_succ)
  exact ⟨L, η', hL, fun P _ _ _ hPU => hP P hPU (hPA P hPU)⟩

end PerfectCorepresentation

end CategoryTheory

end
