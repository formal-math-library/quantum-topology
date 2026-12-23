import Canon.AlgebraicTopology.Spectrum.ModuleSpectrum.Tor
import Canon.Algebra.Homology.ProjectiveResolution
import Canon.CategoryTheory.Abelian.SerreSubcategory
import Mathlib.Algebra.DirectSum.Basic
import Mathlib.CategoryTheory.GradedObject
import Mathlib.LinearAlgebra.Quotient.Basic

universe v₁ v₂ v₃ u₁ u₂ u₃ v u

open CategoryTheory Limits TensorProduct

attribute [local instance 2000] TensorProduct.instModule

noncomputable section

namespace ModuleCat

variable (R : Type u) [Ring R]

/-- The free left `R`-modules, as a property of objects of `ModuleCat R`. Its full subcategory is
the source domain of the additive functors that are left-derived.
See more: Lurie, Higher Algebra, Example 7.2.1.12.
Catalogue: ht-con-left-derived-functor. -/
abbrev freeModules : ObjectProperty (ModuleCat.{v} R) := fun M => Module.Free R M

variable (M : Type v) [AddCommGroup M] [Module Rᵐᵒᵖ M]

/-- `M ⊗_R - = ModuleCat.balancedTensorLeft (A := R) (B := ℤ) M` is additive:
`id ⊗ (f + g) = id ⊗ f + id ⊗ g`. Needed for `tor` to elaborate.
See more: Lurie, Higher Algebra, Example 7.2.1.14.
Catalogue: ht-def-tor-functor. -/
instance : (balancedTensorLeft (A := R) (B := ℤ) M).Additive where
  map_add {_ _ f g} := ModuleCat.hom_ext <| Submodule.linearMap_qext _ <|
    TensorProduct.ext' fun m n => by
      change Submodule.Quotient.mk (m ⊗ₜ (f.hom n + g.hom n)) = _
      rw [TensorProduct.tmul_add]
      rfl

namespace FreeResolution

variable {R} {N : ModuleCat.{v} R} (P : FreeResolution N)

/-- The deleted free resolution `⋯ → P₁ → P₀` as a chain complex in the full subcategory of free
modules: Lurie's category `C⁰` of non-negatively graded complexes of free modules.
See more: Lurie, Higher Algebra, Example 7.2.1.12.
Catalogue: ht-con-left-derived-functor. -/
def freeComplex : ChainComplex (freeModules.{v} R).FullSubcategory ℕ where
  X n := ⟨P.complex.X n, haveI := P.free n; inferInstance⟩
  d i j := ObjectProperty.homMk (P.complex.d i j)
  shape i j h := ObjectProperty.hom_ext _ (P.complex.shape i j h)
  d_comp_d' i j k _ _ := ObjectProperty.hom_ext _ (P.complex.d_comp_d i j k)

/-- The `n`-th left derived functor `L_nF(N)` of an additive functor `F` from free `R`-modules to
an abelian category: the `n`-th homology of `⋯ → F(P₁) → F(P₀)` for the free resolution `P`.
See more: Lurie, Higher Algebra, Example 7.2.1.12.
Catalogue: ht-con-left-derived-functor. -/
def leftDerivedObj {A : Type u₁} [Category.{v₁} A] [Abelian A]
    (F : (freeModules.{v} R).FullSubcategory ⥤ A) [F.Additive] (n : ℕ) : A :=
  HomologicalComplex.homology ((F.mapHomologicalComplex _).obj P.freeComplex) n

/-- `Tor^R_n(M, N)` for a right `R`-module `M`: the `n`-th homology of `⋯ → M ⊗_R P₁ → M ⊗_R P₀`,
i.e. `L_n(M ⊗_R -)(N)` computed on the free resolution `P` of `N`. Here `M ⊗_R -` is the library's
`ModuleCat.balancedTensorLeft (A := R) (B := ℤ) M`.
See more: Lurie, Higher Algebra, §7.2.1, unnumbered (prose preceding Notation 7.2.1.1).
See more: Lurie, Higher Algebra, Example 7.2.1.14.
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, Definition 2.28.
See more: Sharifi, Homological Algebra, Definition 3.5.2, Remark 3.5.4; Miller, Lectures on Algebraic
Topology; Rognes, Lecture Notes on Algebraic Topology II.
See more: Miller, Lectures on Algebraic Topology, Lecture 21, end; Rognes, Lecture Notes on Algebraic
Topology II, 3.3.
Catalogue: ht-def-tor-functor. -/
def tor (n : ℕ) : ModuleCat.{v} ℤ :=
  P.leftDerivedObj ((freeModules.{v} R).ι ⋙ balancedTensorLeft (A := R) (B := ℤ) M) n

end FreeResolution

variable {R} (𝒜 : ℤ → AddSubgroup R)

/-- A graded left `R`-module `(N, 𝒩)` is graded-free: it is isomorphic, degree by degree, to
`⊕_α R[n_α]`, where `R[n]_m = R_{m-n}`. The degree-`m` part of `⊕_α R[n_α]` is the set of
`f : α →₀ R` with `f α ∈ R_{m - n_α}` for every `α`.
See more: Lurie, Higher Algebra, Variant 7.2.1.15, unnumbered definition.
See more: Lurie, Higher Algebra, Variant 7.2.1.15.
Catalogue: ht-def-graded-free-module. -/
def IsGradedFree {N : Type v} [AddCommGroup N] [Module R N] (𝒩 : ℤ → AddSubgroup N) : Prop :=
  ∃ (ι : Type v) (deg : ι → ℤ) (e : (ι →₀ R) ≃ₗ[R] N), ∀ m : ℤ,
    (⨅ i, (𝒜 (m - deg i)).comap (Finsupp.applyAddHom i)).map e.toLinearMap.toAddMonoidHom = 𝒩 m

/-- A resolution of a graded left `R`-module `(N, 𝒩)` by graded-free modules: a free resolution
with gradings on every `P_p` that make each `P_p` graded-free and every map degree-preserving.
See more: Lurie, Higher Algebra, Variant 7.2.1.15.
Catalogue: ht-con-tor-functor-graded-version. -/
structure GradedFreeResolution {N : ModuleCat.{v} R} (𝒩 : ℤ → AddSubgroup N)
    extends FreeResolution N where
  /-- The grading of `P_p`. -/
  grading (p : ℕ) : ℤ → AddSubgroup (complex.X p)
  /-- Each `P_p` is graded-free. -/
  isGradedFree (p : ℕ) : IsGradedFree 𝒜 (grading p)
  /-- The differentials preserve degrees. -/
  d_mem (p q : ℕ) (k : ℤ) {x : complex.X p} (hx : x ∈ grading p k) :
    (complex.d p q).hom x ∈ grading q k
  /-- The augmentation `P₀ → N` preserves degrees. -/
  π_mem (k : ℤ) {x : complex.X 0} (hx : x ∈ grading 0 k) :
    (π.f 0 ≫ (HomologicalComplex.singleObjXSelf (ComplexShape.down ℕ) 0 N).hom).hom x ∈ 𝒩 k

variable {M} (ℳ : ℤ → AddSubgroup M)

/-- The degree-`k` part of `M ⊗_R X` for gradings `ℳ` of `M` and `𝒳` of `X`: spanned by the
`m ⊗ x` with `m ∈ M_i`, `x ∈ X_j` and `i + j = k`.
See more: Lurie, Higher Algebra, Variant 7.2.1.15.
Catalogue: ht-con-tor-functor-graded-version. -/
def tensorDegree {X : ModuleCat.{v} R} (𝒳 : ℤ → AddSubgroup X) (k : ℤ) :
    Submodule ℤ (BalancedTensor (A := R) (B := ℤ) M X) :=
  Submodule.span ℤ {y | ∃ i j : ℤ, i + j = k ∧ ∃ m ∈ ℳ i, ∃ x ∈ 𝒳 j,
    y = Submodule.Quotient.mk (m ⊗ₜ x)}

namespace GradedFreeResolution

variable {𝒜} {N : ModuleCat.{v} R} {𝒩 : ℤ → AddSubgroup N} (G : GradedFreeResolution 𝒜 𝒩)

/-- The degree-`k` part `⋯ → (M ⊗_R P₁)_k → (M ⊗_R P₀)_k` of the complex `M ⊗_R P`.
See more: Lurie, Higher Algebra, Variant 7.2.1.15.
Catalogue: ht-con-tor-functor-graded-version. -/
def tensorDegreeComplex (k : ℤ) : ChainComplex (ModuleCat.{v} ℤ) ℕ where
  X p := ModuleCat.of ℤ (tensorDegree ℳ (G.grading p) k)
  d p q := ModuleCat.ofHom <| LinearMap.restrict
    (((balancedTensorLeft (A := R) (B := ℤ) M).map (G.complex.d p q)).hom :
      BalancedTensor (A := R) (B := ℤ) M (G.complex.X p) →ₗ[ℤ]
        BalancedTensor (A := R) (B := ℤ) M (G.complex.X q))
    fun y hy => (show tensorDegree ℳ (G.grading p) k ≤ (tensorDegree ℳ (G.grading q) k).comap _
      from Submodule.span_le.2 (by
        rintro _ ⟨i, j, hij, m, hm, x, hx, rfl⟩
        exact Submodule.subset_span ⟨i, j, hij, m, hm, _, G.d_mem p q j hx, rfl⟩)) hy
  shape p q h := by
    ext y
    simp only [G.complex.shape p q h, Functor.map_zero, hom_zero, LinearMap.zero_apply,
      ZeroMemClass.coe_zero, ZeroMemClass.coe_eq_zero]
    rfl
  d_comp_d' p q r _ _ := by
    ext y
    have h := congrArg (fun f => f.hom y.1)
      (((balancedTensorLeft (A := R) (B := ℤ) M).map_comp _ _).symm.trans
      (((balancedTensorLeft (A := R) (B := ℤ) M).congr_map (G.complex.d_comp_d p q r)).trans
        (Functor.map_zero _ _ _)))
    exact h

/-- Graded `Tor^R_n(M, N)`: the graded abelian group whose degree-`k` part is the `n`-th homology
of the degree-`k` part of `M ⊗_R P`, for a graded-free resolution `P` of `N`.
See more: Lurie, Higher Algebra, Variant 7.2.1.15.
Catalogue: ht-con-tor-functor-graded-version. -/
def gradedTor (n : ℕ) : GradedObject ℤ (ModuleCat.{v} ℤ) :=
  fun k => (G.tensorDegreeComplex ℳ k).homology n

end GradedFreeResolution

end ModuleCat

namespace ModuleSpectrum.HomotopyData

variable {RMod : Type u₁} {LMod : Type u₂} {Sp : Type u₃} [Category.{v₁} RMod]
  [Category.{v₂} LMod] [Category.{v₃} Sp] [Preadditive RMod] [Preadditive LMod] [Preadditive Sp]
  [HasShift RMod ℤ] [HasShift LMod ℤ] [HasShift Sp ℤ] [∀ n : ℤ, (shiftFunctor Sp n).Additive]
  (D : HomotopyData RMod LMod Sp) (M : RMod) (N : LMod)

/-- The map `⊕_{m+n=k} π_m M ⊗_ℤ π_n N → π_k(M ⊗_R N)`, `x ⊗ y ↦ x ⊗ y` (the pairing
`homotopyPairing`, read in degree `k`), on the unbalanced tensor product over `ℤ`. The canonical map
out of `Tor_0^{π_*R}(π_*M, π_*N)` is its lift `torZeroMap` to the balanced quotient `TorZero`.
See more: Lurie, Higher Algebra, §7.2.1, unnumbered prose (p. 1235).
Catalogue: ht-con-canonical-map-from-algebraic-tor-to-the-homotopy-of-a-relati. -/
def homotopyTensorMap (k : ℤ) :
    (DirectSum {p : ℤ × ℤ // p.1 + p.2 = k}
      fun p => (D.unitRight⟦p.1.1⟧ ⟶ M) ⊗[ℤ] (D.unitLeft⟦p.1.2⟧ ⟶ N)) →+
      (D.sphere⟦k⟧ ⟶ (D.tensor.obj M).obj N) :=
  DirectSum.toAddMonoid fun p =>
    (Preadditive.leftComp _ (eqToHom (by rw [p.2]))).comp <| TensorProduct.liftAddHom
      (AddMonoidHom.mk' (fun x => AddMonoidHom.mk' (fun y => D.homotopyPairing x y)
        (fun y₁ y₂ => by
          have := D.additive_right M
          simp only [homotopyPairing, Functor.comp_obj, Functor.flip_obj_obj, Functor.map_add,
            Preadditive.comp_add, NatTrans.naturality_assoc, Functor.comp_map]))
        (fun x₁ x₂ => by
          have := D.additive_left (D.unitLeft⟦p.1.2⟧)
          have h := (D.tensor.flip.obj (D.unitLeft⟦p.1.2⟧)).map_add (f := x₁) (g := x₂)
          simp only [Functor.flip_obj_map] at h
          ext y
          simp only [homotopyPairing, Functor.comp_obj, Functor.flip_obj_obj, h,
            Preadditive.add_comp, Preadditive.comp_add, NatTrans.naturality_assoc, Functor.comp_map,
            AddMonoidHom.mk'_apply, AddMonoidHom.add_apply]))
      (fun r x y => by simp only [map_zsmul]; rfl)

/-- The right action `x · a ∈ π_{j+m} M` of `a ∈ π_j R` on `x ∈ π_m M`: the composite
`R[j+m] ≃ R[j][m] --a[m]--> R[m] --x--> M`, multiplied by the Koszul sign `(-1)^{mj}`. The sign is
the convention that makes the balancing relation `(x·a) ⊗ y = x ⊗ (a·y)` hold for the pairing:
the pairing commutes the shift `m` of the first variable out after the shift of the second, and
moving the degree `j` of `a` from the first to the second variable costs `(-1)^{mj}`
(`Functor.commShift₂_comm`).
See more: Lurie, Higher Algebra, §7.2.1, unnumbered prose (p. 1235).
Catalogue: ht-con-canonical-map-from-algebraic-tor-to-the-homotopy-of-a-relati. -/
def rightAct {M : RMod} {j m : ℤ} (x : D.unitRight⟦m⟧ ⟶ M) (a : D.unitRight⟦j⟧ ⟶ D.unitRight) :
    D.unitRight⟦j + m⟧ ⟶ M :=
  (m * j).negOnePow • ((shiftFunctorAdd' RMod j m (j + m) rfl).hom.app D.unitRight ≫ a⟦m⟧' ≫ x)

/-- The left action `a · y ∈ π_{j+n} N` of `a ∈ π_j R` on `y ∈ π_n N`: the composite
`R[j+n] ≃ R[j][n] --a[n]--> R[n] --y--> N`, with `a` read as an endomorphism of `_RR` through
`HomotopyData.balance`.
See more: Lurie, Higher Algebra, §7.2.1, unnumbered prose (p. 1235).
Catalogue: ht-con-canonical-map-from-algebraic-tor-to-the-homotopy-of-a-relati. -/
def leftAct {N : LMod} {j n : ℤ} (a : D.unitRight⟦j⟧ ⟶ D.unitRight) (y : D.unitLeft⟦n⟧ ⟶ N) :
    D.unitLeft⟦j + n⟧ ⟶ N :=
  (shiftFunctorAdd' LMod j n (j + n) rfl).hom.app D.unitLeft ≫ (D.balance j a)⟦n⟧' ≫ y

/-- The `π_*R`-balancing relations in degree `k`: the subgroup of `⊕_{m+n=k} π_m M ⊗_ℤ π_n N`
generated by `(x·a) ⊗ y − x ⊗ (a·y)` for `a ∈ π_j R`, `x ∈ π_m M`, `y ∈ π_n N`, `j + m + n = k`.
See more: Lurie, Higher Algebra, §7.2.1, unnumbered prose (p. 1235).
Catalogue: ht-con-canonical-map-from-algebraic-tor-to-the-homotopy-of-a-relati. -/
def torZeroRelations (k : ℤ) :
    AddSubgroup (DirectSum {p : ℤ × ℤ // p.1 + p.2 = k}
      fun p => (D.unitRight⟦p.1.1⟧ ⟶ M) ⊗[ℤ] (D.unitLeft⟦p.1.2⟧ ⟶ N)) :=
  AddSubgroup.closure {z | ∃ (j m n : ℤ) (h₁ : j + m + n = k) (h₂ : m + (j + n) = k)
    (a : D.unitRight⟦j⟧ ⟶ D.unitRight) (x : D.unitRight⟦m⟧ ⟶ M) (y : D.unitLeft⟦n⟧ ⟶ N),
    z = DirectSum.of (fun p : {p : ℤ × ℤ // p.1 + p.2 = k} =>
        (D.unitRight⟦p.1.1⟧ ⟶ M) ⊗[ℤ] (D.unitLeft⟦p.1.2⟧ ⟶ N)) ⟨(j + m, n), h₁⟩
          (D.rightAct x a ⊗ₜ y) -
      DirectSum.of (fun p : {p : ℤ × ℤ // p.1 + p.2 = k} =>
        (D.unitRight⟦p.1.1⟧ ⟶ M) ⊗[ℤ] (D.unitLeft⟦p.1.2⟧ ⟶ N)) ⟨(m, j + n), h₂⟩
          (x ⊗ₜ D.leftAct a y)}

/-- `Tor_0^{π_*R}(π_*M, π_*N)_k = (π_*M ⊗_{π_*R} π_*N)_k`: the quotient of
`⊕_{m+n=k} π_m M ⊗_ℤ π_n N` by the `π_*R`-balancing relations.
See more: Lurie, Higher Algebra, §7.2.1, unnumbered prose (p. 1235).
See more: Lurie, Higher Algebra, Proposition 7.2.1.17.
Catalogue: ht-con-canonical-map-from-algebraic-tor-to-the-homotopy-of-a-relati. -/
abbrev TorZero (k : ℤ) : Type _ :=
  (DirectSum {p : ℤ × ℤ // p.1 + p.2 = k}
    fun p => (D.unitRight⟦p.1.1⟧ ⟶ M) ⊗[ℤ] (D.unitLeft⟦p.1.2⟧ ⟶ N)) ⧸ D.torZeroRelations M N k

/-- The canonical map `Tor_0^{π_*R}(π_*M, π_*N)_k → π_k(M ⊗_R N)`, `x ⊗ y ↦ x ⊗ y`: the map
`homotopyTensorMap` on `⊕_{m+n=k} π_m M ⊗_ℤ π_n N` vanishes on the balancing relations
`(x·a) ⊗ y − x ⊗ (a·y)` (from `HomotopyData.balance_tensor`, carried through the shifts by
`Functor.commShift₂_comm`), so it factors through the quotient.
See more: Lurie, Higher Algebra, §7.2.1, unnumbered prose (p. 1235).
Catalogue: ht-con-canonical-map-from-algebraic-tor-to-the-homotopy-of-a-relati. -/
def torZeroMap (k : ℤ) : D.TorZero M N k →+ (D.sphere⟦k⟧ ⟶ (D.tensor.obj M).obj N) :=
  QuotientAddGroup.lift _ (D.homotopyTensorMap M N k) <| (AddSubgroup.closure_le _).2 <| by
    rintro _ ⟨j, m, n, h₁, h₂, a, x, y, rfl⟩
    have W :
        (((D.tensor.flip.obj D.unitLeft).commShiftIso m).inv.app D.unitRight)⟦j⟧' ≫
          ((D.tensor.obj (D.unitRight⟦m⟧)).commShiftIso j).inv.app D.unitLeft ≫
          ((D.tensor.flip.obj (D.unitLeft⟦j⟧)).commShiftIso m).hom.app D.unitRight =
        (m * j).negOnePow • ((shiftComm ((D.tensor.obj D.unitRight).obj D.unitLeft) m j).hom ≫
          (((D.tensor.obj D.unitRight).commShiftIso j).inv.app D.unitLeft)⟦m⟧')  := by
      have hc := Functor.commShift₂_comm D.tensor .int D.unitRight D.unitLeft m j
      simp only [CommShift₂Setup.int_ε, CatCenter.app_neg_one_zpow] at hc
      rw [← cancel_epi (((D.tensor.obj (D.unitRight⟦m⟧)).commShiftIso j).hom.app D.unitLeft ≫
        (((D.tensor.flip.obj D.unitLeft).commShiftIso m).hom.app D.unitRight)⟦j⟧')]
      simp only [Category.assoc]
      erw [← Functor.map_comp_assoc, Iso.hom_inv_id_app, CategoryTheory.Functor.map_id,
        Category.id_comp, Iso.hom_inv_id_app_assoc]
      rw [reassoc_of% hc]
      simp only [Units.smul_def, Preadditive.comp_zsmul, Preadditive.zsmul_comp, Category.id_comp,
        Iso.inv_hom_id_assoc, ← Functor.map_comp, smul_smul, ← Units.val_mul, Int.units_mul_self,
        Units.val_one, one_smul]
      erw [Iso.hom_inv_id_app, CategoryTheory.Functor.map_id, Category.comp_id]
    have L1 : ∀ (c : ℤ) (hc : j + m + n = c),
        eqToHom (by rw [hc]) ≫ D.one⟦j + m + n⟧' ≫
          (shiftFunctorAdd' Sp (j + m) n (j + m + n) rfl).hom.app _ ≫
          (((D.tensor.flip.obj D.unitLeft).commShiftIso (j + m)).inv.app D.unitRight)⟦n⟧' ≫
          ((D.tensor.obj (D.unitRight⟦j + m⟧)).commShiftIso n).inv.app D.unitLeft ≫
          (D.tensor.map ((shiftFunctorAdd' RMod j m (j + m) rfl).hom.app D.unitRight ≫
            a⟦m⟧')).app _ =
        (shiftFunctorAdd' Sp j (m + n) c (by rw [← hc, add_assoc])).hom.app D.sphere ≫
          (D.one⟦j⟧' ≫ ((D.tensor.flip.obj D.unitLeft).commShiftIso j).inv.app D.unitRight ≫
            (D.tensor.map a).app D.unitLeft)⟦m + n⟧' ≫
          (shiftFunctorAdd' Sp m n (m + n) rfl).hom.app _ ≫
          (((D.tensor.flip.obj D.unitLeft).commShiftIso m).inv.app D.unitRight)⟦n⟧' ≫
          ((D.tensor.obj (D.unitRight⟦m⟧)).commShiftIso n).inv.app D.unitLeft  := by
      intro c hc
      subst hc
      have s1 : ∀ {X X' : RMod} (h : X ⟶ X'),
          ((D.tensor.obj X).commShiftIso n).inv.app D.unitLeft ≫
            (D.tensor.map h).app (D.unitLeft⟦n⟧) =
            ((D.tensor.map h).app D.unitLeft)⟦n⟧' ≫
              ((D.tensor.obj X').commShiftIso n).inv.app D.unitLeft := by
        intro X X' h
        rw [NatTrans.shift_app (D.tensor.map h) n D.unitLeft]
        simp only [Functor.comp_obj, Category.assoc, Iso.hom_inv_id_app, Category.comp_id]
      have nA := (shiftFunctorAdd' Sp (j + m) n (j + m + n) rfl).hom.naturality D.one
      have nB := (shiftFunctorAdd' Sp m n (m + n) rfl).hom.naturality
        (D.one⟦j⟧' ≫ ((D.tensor.flip.obj D.unitLeft).commShiftIso j).inv.app D.unitRight ≫
            (D.tensor.map a).app D.unitLeft)
      have nC := (shiftFunctorAdd' Sp j m (j + m) rfl).hom.naturality D.one
      have nD := ((D.tensor.flip.obj D.unitLeft).commShiftIso m).inv.naturality a
      dsimp at nA nB nC nD
      have hA := shiftFunctorAdd'_assoc_hom_app (C := Sp) j m n (j + m) (m + n) (j + m + n) rfl rfl
        rfl D.sphere
      simp only [eqToHom_refl, Category.id_comp, s1, reassoc_of% nA, reassoc_of% nB,
        ← reassoc_of% hA]
      simp only [← Functor.map_comp_assoc]
      congr 3
      rw [(D.tensor.flip.obj D.unitLeft).commShiftIso_add' (show j + m = j + m from rfl)]
      simp only [Functor.CommShift.isoAdd'_inv_app, Functor.map_comp, Category.assoc]
      erw [reassoc_of% nC]
      rw [NatTrans.comp_app, Functor.flip_obj_map, ← NatTrans.comp_app_assoc, ← Functor.map_comp,
        Iso.inv_hom_id_app]
      erw [CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp, nD]
    have L2 : ∀ (c : ℤ) (hc : m + (j + n) = c),
        eqToHom (by rw [hc]) ≫ D.one⟦m + (j + n)⟧' ≫
          (shiftFunctorAdd' Sp m (j + n) (m + (j + n)) rfl).hom.app _ ≫
          (((D.tensor.flip.obj D.unitLeft).commShiftIso m).inv.app D.unitRight)⟦j + n⟧' ≫
          ((D.tensor.obj (D.unitRight⟦m⟧)).commShiftIso (j + n)).inv.app D.unitLeft ≫
          (D.tensor.obj (D.unitRight⟦m⟧)).map
            ((shiftFunctorAdd' LMod j n (j + n) rfl).hom.app D.unitLeft ≫ (D.balance j a)⟦n⟧') =
        (m * j).negOnePow •
          ((shiftFunctorAdd' Sp j (m + n) c (by rw [← hc]; abel)).hom.app D.sphere ≫
          (D.one⟦j⟧' ≫ ((D.tensor.obj D.unitRight).commShiftIso j).inv.app D.unitLeft ≫
            (D.tensor.obj D.unitRight).map (D.balance j a))⟦m + n⟧' ≫
          (shiftFunctorAdd' Sp m n (m + n) rfl).hom.app _ ≫
          (((D.tensor.flip.obj D.unitLeft).commShiftIso m).inv.app D.unitRight)⟦n⟧' ≫
          ((D.tensor.obj (D.unitRight⟦m⟧)).commShiftIso n).inv.app D.unitLeft)  := by
      intro c hc
      subst hc
      have nb := NatTrans.app_shift (D.tensor.flip.map (D.balance j a)) m D.unitRight
      have nB := (shiftFunctorAdd' Sp m n (m + n) rfl).hom.naturality
        (D.one⟦j⟧' ≫ ((D.tensor.obj D.unitRight).commShiftIso j).inv.app D.unitLeft ≫
            (D.tensor.obj D.unitRight).map (D.balance j a))
      have nE := (shiftFunctorAdd' Sp m (j + n) (m + (j + n)) rfl).hom.naturality D.one
      have nF := (shiftFunctorAdd' Sp j n (j + n) rfl).hom.naturality
        (D.one⟦m⟧' ≫ ((D.tensor.flip.obj D.unitLeft).commShiftIso m).inv.app D.unitRight)
      have nG := ((D.tensor.obj (D.unitRight⟦m⟧)).commShiftIso n).inv.naturality (D.balance j a)
      dsimp at nb nB nE nF nG
      have hA := shiftFunctorAdd'_assoc_hom_app (C := Sp) j m n (j + m) (m + n) (m + (j + n))
        rfl rfl (by abel) D.sphere
      have hB := shiftFunctorAdd'_assoc_hom_app (C := Sp) m j n (j + m) (j + n) (m + (j + n))
        (add_comm m j) rfl (by abel) D.sphere
      simp only [eqToHom_refl, Category.id_comp, reassoc_of% nB, ← reassoc_of% hA]
      rw [(D.tensor.obj (D.unitRight⟦m⟧)).commShiftIso_add' (show j + n = j + n from rfl)]
      simp only [Functor.CommShift.isoAdd'_inv_app, Functor.map_comp, Category.assoc]
      erw [← Functor.map_comp_assoc (D.tensor.obj _)
        ((shiftFunctorAdd' LMod j n (j + n) rfl).inv.app D.unitLeft), Iso.inv_hom_id_app,
        CategoryTheory.Functor.map_id, Category.id_comp]
      rw [← nG, reassoc_of% nE]
      simp only [← Functor.map_comp_assoc]
      rw [reassoc_of% nF, ← reassoc_of% hB]
      have key : (shiftFunctorAdd' Sp m j (j + m) (add_comm m j)).hom.app D.sphere ≫
          (D.one⟦m⟧' ≫ ((D.tensor.flip.obj D.unitLeft).commShiftIso m).inv.app D.unitRight)⟦j⟧' ≫
          ((D.tensor.obj (D.unitRight⟦m⟧)).commShiftIso j).inv.app D.unitLeft ≫
          (D.tensor.obj (D.unitRight⟦m⟧)).map (D.balance j a) =
          (m * j).negOnePow • ((shiftFunctorAdd' Sp j m (j + m) rfl).hom.app D.sphere ≫
            (D.one⟦j⟧' ≫ ((D.tensor.obj D.unitRight).commShiftIso j).inv.app D.unitLeft ≫
              (D.tensor.obj D.unitRight).map (D.balance j a))⟦m⟧' ≫
            ((D.tensor.flip.obj D.unitLeft).commShiftIso m).inv.app D.unitRight) := by
        erw [nb]
        simp only [Functor.map_comp, Category.assoc]
        erw [reassoc_of% W]
        have hS := shiftComm_hom_comp D.one m j
        have hS' := NatTrans.congr_app (congrArg Iso.hom
          (shiftFunctorComm_eq Sp m j (j + m) (add_comm m j))) D.sphere
        simp only [Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app] at hS'
        simp only [Units.smul_def, Preadditive.comp_zsmul, Preadditive.zsmul_comp, Category.assoc]
        congr 1
        rw [← reassoc_of% hS]
        erw [reassoc_of% hS', Iso.hom_inv_id_app_assoc]
      simp only [← Functor.map_comp_assoc]
      rw [key]
      simp only [Units.smul_def, Functor.map_zsmul, Preadditive.comp_zsmul, Preadditive.zsmul_comp]
    have hs : ∀ {X X' : RMod} (g : X ⟶ X') (Y : LMod) (z : ℤ),
        (D.tensor.map (z • g)).app Y = z • (D.tensor.map g).app Y := fun g Y z => by
      have := D.additive_left Y
      exact Functor.map_zsmul (D.tensor.flip.obj Y)
    have key : (m * j).negOnePow • (eqToHom (by rw [h₁]) ≫ D.one⟦j + m + n⟧' ≫
        (shiftFunctorAdd' Sp (j + m) n (j + m + n) rfl).hom.app _ ≫
        (((D.tensor.flip.obj D.unitLeft).commShiftIso (j + m)).inv.app D.unitRight)⟦n⟧' ≫
        ((D.tensor.obj (D.unitRight⟦j + m⟧)).commShiftIso n).inv.app D.unitLeft ≫
        (D.tensor.map ((shiftFunctorAdd' RMod j m (j + m) rfl).hom.app D.unitRight ≫
          a⟦m⟧')).app _) =
        eqToHom (by rw [h₂]) ≫ D.one⟦m + (j + n)⟧' ≫
        (shiftFunctorAdd' Sp m (j + n) (m + (j + n)) rfl).hom.app _ ≫
        (((D.tensor.flip.obj D.unitLeft).commShiftIso m).inv.app D.unitRight)⟦j + n⟧' ≫
        ((D.tensor.obj (D.unitRight⟦m⟧)).commShiftIso (j + n)).inv.app D.unitLeft ≫
        (D.tensor.obj (D.unitRight⟦m⟧)).map
          ((shiftFunctorAdd' LMod j n (j + n) rfl).hom.app D.unitLeft ≫ (D.balance j a)⟦n⟧') := by
      rw [L1 k h₁, L2 k h₂, D.balance_tensor j a]
    have hx := (D.tensor.map x).naturality
      ((shiftFunctorAdd' LMod j n (j + n) rfl).hom.app D.unitLeft ≫ (D.balance j a)⟦n⟧')
    dsimp at hx
    have core : eqToHom (by rw [h₁]) ≫ D.homotopyPairing (D.rightAct x a) y =
        (eqToHom (by rw [h₂]) ≫ D.homotopyPairing x (D.leftAct a y) :
          D.sphere⟦k⟧ ⟶ (D.tensor.obj M).obj N) := by
      have e := key =≫ ((D.tensor.map x).app _ ≫ (D.tensor.obj M).map y)
      simp only [Units.smul_def, Functor.map_comp, NatTrans.comp_app, Preadditive.zsmul_comp,
        Category.assoc] at e
      simp only [homotopyPairing, rightAct, leftAct, Units.smul_def, hs, Functor.map_comp,
        NatTrans.comp_app, Preadditive.comp_zsmul, Preadditive.zsmul_comp, Category.assoc]
      rw [e]
      simp only [Functor.map_comp, Category.assoc] at hx ⊢
      rw [reassoc_of% hx]
    rw [SetLike.mem_coe, AddMonoidHom.mem_ker, map_sub, sub_eq_zero]
    simpa only [homotopyTensorMap, Preadditive.leftComp, DirectSum.toAddMonoid_of,
      AddMonoidHom.coe_comp, AddMonoidHom.mk'_apply, Function.comp_apply, liftAddHom_tmul]
      using core

/-- A left `R`-module `N` is quasi-free: `N ≃ ⊕_α R[n_α]` for integers `n_α`, the coproduct
taken in `hLMod_R`.
See more: Lurie, Higher Algebra, Definition 7.2.1.16.
Catalogue: ht-def-quasi-free-module. -/
def IsQuasiFree : Prop :=
  ∃ (ι : Type v₂) (deg : ι → ℤ) (c : Cofan fun i => D.unitLeft⟦deg i⟧),
    Nonempty (IsColimit c) ∧ Nonempty (c.pt ≅ N)

end ModuleSpectrum.HomotopyData
