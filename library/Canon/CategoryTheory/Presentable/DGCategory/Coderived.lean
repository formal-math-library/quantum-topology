import Canon.CategoryTheory.Presentable.DGCategory.Conventions
import Canon.Algebra.Homology.DerivedCategory.DGAlgebra

open CategoryTheory Limits MonoidalCategory

universe u

namespace DGAlgebra
variable {k : Type u} [CommRing k] (A : CochainComplex (ModuleCat.{u} k) ℤ) [MonObj A]

/-- The multiplication `Aⁱ × Aʲ → Aⁿ` (`i + j = n`) of a dg-algebra `A`, as a bilinear map.
See more: Arinkin–Gaitsgory, *Singular support of coherent sheaves*, §H.3.1, unnumbered.
Catalogue: rt-def-curved-differential-graded-algebra. -/
noncomputable def mulComp (i j n : ℤ) (h : i + j = n) : A.X i →ₗ[k] A.X j →ₗ[k] A.X n :=
  TensorProduct.curry (HomologicalComplex.ιTensorObj A A i j n h ≫ (MonObj.mul : A ⊗ A ⟶ A).f n).hom

/-- The unit `1 ∈ A⁰` of a dg-algebra `A`.
See more: Arinkin–Gaitsgory, *Singular support of coherent sheaves*, §H.3.1, unnumbered.
Catalogue: rt-def-curved-differential-graded-algebra. -/
noncomputable def one : A.X 0 :=
  ((MonObj.one : 𝟙_ _ ⟶ A).f 0).hom ((HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0
    (𝟙_ (ModuleCat.{u} k))).inv.hom (1 : k))

end DGAlgebra

variable {k : Type u} [CommRing k]

/-- A curved dg-algebra `(A, c)` with central curvature: a central `c ∈ A²` with `dc = 0`.
See more: Arinkin–Gaitsgory, *Singular support of coherent sheaves*, §H.3.1, unnumbered.
Catalogue: rt-def-curved-differential-graded-algebra. -/
structure CurvedDGAlgebra (A : CochainComplex (ModuleCat.{u} k) ℤ) [MonObj A] where
  /-- The curvature `c ∈ A²`. -/
  curvature : A.X 2
  d_curvature : (A.d 2 3).hom curvature = 0
  curvature_comm (n : ℤ) (a : A.X n) : DGAlgebra.mulComp A 2 n (2 + n) rfl curvature a =
    DGAlgebra.mulComp A n 2 (2 + n) (add_comm n 2) a curvature

namespace CurvedDGAlgebra
variable {A : CochainComplex (ModuleCat.{u} k) ℤ} [MonObj A] (C : CurvedDGAlgebra A)

/-- A left module over the curved dg-algebra `(A, c)`: a graded module `M` with an associative
unital action of `A` and `d : Mⁿ → Mⁿ⁺¹`, `d(am) = (da)m + (-1)ⁱ a(dm)` and `d(dm) = cm`.
See more: Arinkin–Gaitsgory, *Singular support of coherent sheaves*, §H.3.1, unnumbered.
Catalogue: rt-def-module-curved-dg-algebra. -/
structure CurvedModule where
  X : ℤ → ModuleCat.{u} k
  act (i j n : ℤ) (h : i + j = n) : A.X i →ₗ[k] X j →ₗ[k] X n
  act_assoc (i j l ij jl n : ℤ) (h₁ : i + j = ij) (h₂ : j + l = jl) (h₃ : ij + l = n)
    (h₄ : i + jl = n) (a : A.X i) (b : A.X j) (m : X l) :
    act ij l n h₃ (DGAlgebra.mulComp A i j ij h₁ a b) m = act i jl n h₄ a (act j l jl h₂ b m)
  act_one (j : ℤ) (m : X j) : act 0 j j (zero_add j) (DGAlgebra.one A) m = m
  d (n : ℤ) : X n →ₗ[k] X (n + 1)
  d_act (i j n : ℤ) (h : i + j = n) (a : A.X i) (m : X j) :
    d n (act i j n h a m) = act (i + 1) j (n + 1) (by omega) ((A.d i (i + 1)).hom a) m +
      (i.negOnePow : ℤ) • act i (j + 1) (n + 1) (by omega) a (d j m)
  d_d (n : ℤ) (m : X n) : d (n + 1) (d n m) = act 2 n (n + 1 + 1) (by omega) C.curvature m

variable {C}

/-- A closed degree-zero map of curved modules: `A`-linear and commuting with `d` (a morphism of
`Z⁰(A-mod_c)`).
See more: Arinkin–Gaitsgory, *Singular support of coherent sheaves*, §H.3.1, unnumbered.
Catalogue: rt-def-module-curved-dg-algebra. -/
@[ext]
structure ClosedHom (M N : C.CurvedModule) where
  f (n : ℤ) : M.X n →ₗ[k] N.X n
  f_act (i j n : ℤ) (h : i + j = n) (a : A.X i) (m : M.X j) :
    f n (M.act i j n h a m) = N.act i j n h a (f j m)
  f_d (n : ℤ) (m : M.X n) : f (n + 1) (M.d n m) = N.d n (f n m)

/-- The category `Z⁰(A-mod_c)` of curved modules and closed degree-zero maps.
See more: Arinkin–Gaitsgory, *Singular support of coherent sheaves*, §H.3.1, unnumbered.
Catalogue: rt-def-module-curved-dg-algebra. -/
instance : Category C.CurvedModule where
  Hom := ClosedHom
  id M := ⟨fun _ => LinearMap.id, fun _ _ _ _ _ _ => rfl, fun _ _ => rfl⟩
  comp φ ψ := ⟨fun n => ψ.f n ∘ₗ φ.f n, fun i j n h a m => by
    simp only [LinearMap.coe_comp, Function.comp_apply, φ.f_act, ψ.f_act],
    fun n m => by simp only [LinearMap.coe_comp, Function.comp_apply, φ.f_d, ψ.f_d]⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

/-- Closed maps `φ, ψ : M ⟶ N` are homotopic: `φ - ψ = dh + hd` for an `A`-linear `h` of degree
`-1` (`h(am) = (-1)ⁱ a h(m)`).
See more: Arinkin–Gaitsgory, *Singular support of coherent sheaves*, §H.3.1, unnumbered.
Catalogue: rt-def-module-curved-dg-algebra. -/
def Homotopic {M N : C.CurvedModule} (φ ψ : M ⟶ N) : Prop :=
  ∃ h : ∀ n : ℤ, M.X (n + 1) →ₗ[k] N.X n,
    (∀ (i j n : ℤ) (hij : i + j = n) (a : A.X i) (m : M.X (j + 1)),
      h n (M.act i (j + 1) (n + 1) (by omega) a m) =
        (i.negOnePow : ℤ) • N.act i j n hij a (h j m)) ∧
    ∀ (n : ℤ) (m : M.X (n + 1)),
      φ.f (n + 1) m - ψ.f (n + 1) m = N.d n (h n m) + h (n + 1) (M.d (n + 1) m)

/-- The homotopy equivalences of curved modules.
See more: Arinkin–Gaitsgory, *Singular support of coherent sheaves*, §H.3.1, unnumbered.
Catalogue: rt-def-module-curved-dg-algebra. -/
def homotopyEquivalences (C : CurvedDGAlgebra A) : MorphismProperty C.CurvedModule := fun M N φ =>
  ∃ ψ : N ⟶ M, Homotopic (φ ≫ ψ) (𝟙 M) ∧ Homotopic (ψ ≫ φ) (𝟙 N)

/-- `Ho(A-mod_c)`: curved modules localised at the homotopy equivalences.
See more: Arinkin–Gaitsgory, *Singular support of coherent sheaves*, §H.3.1, unnumbered.
Catalogue: rt-def-module-curved-dg-algebra. -/
abbrev HomotopyCategory (C : CurvedDGAlgebra A) : Type (u + 1) :=
  (homotopyEquivalences C).Localization

/-- `M.dTo n m h : Mⁿ → Mᵐ` is the differential `d` of `M` for `n + 1 = m`.
See more: Arinkin–Gaitsgory, *Singular support of coherent sheaves*, §H.3.1, unnumbered.
Catalogue: rt-def-module-curved-dg-algebra. -/
def CurvedModule.dTo (M : C.CurvedModule) (n m : ℤ) (h : n + 1 = m) : M.X n →ₗ[k] M.X m := by
  subst h
  exact M.d n

/-- The degree-`p` part of the Hom complex `Hom_{A-mod_c}(M, N)`: families `f : Mⁿ → Nᵐ`
(`n + p = m`, indexed by `⟨(n, m), h⟩`) that are `A`-linear with the Koszul sign,
`f(am) = (-1)^{pi} a f(m)` for `a ∈ Aⁱ`.
See more: Arinkin–Gaitsgory, *Singular support of coherent sheaves*, §H.3.1, unnumbered.
Catalogue: rt-def-module-curved-dg-algebra. -/
def homSubmodule (M N : C.CurvedModule) (p : ℤ) :
    Submodule k (∀ x : {x : ℤ × ℤ // x.1 + p = x.2}, M.X x.1.1 →ₗ[k] N.X x.1.2) where
  carrier := {f | ∀ (i j n q r : ℤ) (h : i + j = n) (hq : j + p = q) (hr : n + p = r)
    (h' : i + q = r) (a : A.X i) (x : M.X j),
    f ⟨(n, r), hr⟩ (M.act i j n h a x) =
      ((p * i).negOnePow : ℤ) • N.act i q r h' a (f ⟨(j, q), hq⟩ x)}
  zero_mem' := by
    simp only [Set.mem_ofPred_eq, Pi.zero_apply, LinearMap.zero_apply, map_zero, smul_zero,
      implies_true]
  add_mem' {f g} hf hg := by
    intro i j n q r h hq hr h' a x
    simp only [Pi.add_apply, LinearMap.add_apply, hf i j n q r h hq hr h' a x,
      hg i j n q r h hq hr h' a x, map_add, smul_add]
  smul_mem' c f hf := by
    intro i j n q r h hq hr h' a x
    simp only [Pi.smul_apply, LinearMap.smul_apply, hf i j n q r h hq hr h' a x, smul_comm c,
      map_smul]

/-- The differential `δf = d ∘ f - (-1)^p f ∘ d` of the Hom complex, from degree `p` to degree
`q = p + 1` (on all graded maps; `homSubmodule` is carried into `homSubmodule`).
See more: Arinkin–Gaitsgory, *Singular support of coherent sheaves*, §H.3.1, unnumbered.
Catalogue: rt-def-module-curved-dg-algebra. -/
def homD (M N : C.CurvedModule) (p q : ℤ) (hpq : p + 1 = q) :
    (∀ x : {x : ℤ × ℤ // x.1 + p = x.2}, M.X x.1.1 →ₗ[k] N.X x.1.2) →ₗ[k]
      (∀ x : {x : ℤ × ℤ // x.1 + q = x.2}, M.X x.1.1 →ₗ[k] N.X x.1.2) where
  toFun f x := N.dTo (x.1.1 + p) x.1.2 (by omega) ∘ₗ f ⟨(x.1.1, x.1.1 + p), rfl⟩ -
    (p.negOnePow : ℤ) • (f ⟨(x.1.1 + 1, x.1.2), by omega⟩ ∘ₗ M.d x.1.1)
  map_add' f g := by
    funext x
    ext x
    simp only [Pi.add_apply, LinearMap.sub_apply, LinearMap.coe_comp, Function.comp_apply,
      LinearMap.add_apply, map_add, LinearMap.smul_apply, smul_add]
    abel
  map_smul' c f := by
    funext x
    ext x
    simp only [Pi.smul_apply, LinearMap.sub_apply, LinearMap.coe_comp, LinearMap.coe_smul,
      Function.comp_apply, map_smul, LinearMap.smul_apply, RingHom.id_apply]
    rw [smul_sub, smul_comm ((p.negOnePow : ℤ)) c]

/-- The shift `M[1]`: `M[1]ⁿ = Mⁿ⁺¹`, `a ·₁ x = (-1)ⁱ a x` for `a ∈ Aⁱ`, and `d₁ = -d`.
See more: Arinkin–Gaitsgory, *Singular support of coherent sheaves*, §H.3.1, unnumbered.
Catalogue: rt-def-module-curved-dg-algebra. -/
def shift (M : C.CurvedModule) : C.CurvedModule where
  X n := M.X (n + 1)
  act i j n h := (i.negOnePow : ℤ) • M.act i (j + 1) (n + 1) (by omega)
  act_assoc i j l ij jl n h₁ h₂ h₃ h₄ a b m := by
    subst h₁
    simp only [Int.negOnePow_add, Units.val_mul, mul_smul, LinearMap.smul_apply,
      M.act_assoc i j (l + 1) (i + j) (jl + 1) (n + 1) rfl (by omega) (by omega) (by omega),
      LinearMap.map_smul_of_tower]
  act_one j m := by
    simp only [Int.negOnePow_zero, Units.val_one, one_smul, M.act_one]
  d n := -M.d (n + 1)
  d_act i j n h a m := by
    simp only [LinearMap.smul_apply, LinearMap.neg_apply, LinearMap.map_smul_of_tower, M.d_act,
      smul_add, smul_smul, ← Units.val_mul, Int.units_mul_self, Units.val_one, one_smul,
      neg_add_rev, Int.negOnePow_succ, Units.val_neg, neg_smul, map_neg, smul_neg]
    exact add_comm _ _
  d_d n m := by
    simp only [LinearMap.neg_apply, map_neg, M.d_d, neg_neg, Int.negOnePow_even 2 even_two,
      Units.val_one, one_smul]

/-- The shift `[1]` on `Z⁰(A-mod_c)`: `M ↦ M[1]`, `φ ↦ φ[1]` (`φ[1]ⁿ = φⁿ⁺¹`).
See more: Arinkin–Gaitsgory, *Singular support of coherent sheaves*, §H.3.1, unnumbered.
Catalogue: rt-def-module-curved-dg-algebra. -/
def shiftFunctor (C : CurvedDGAlgebra A) : C.CurvedModule ⥤ C.CurvedModule where
  obj := shift
  map {M N} φ := (ClosedHom.mk (fun n => φ.f (n + 1))
    (fun i j n h a (m : M.X (j + 1)) => by
      change φ.f (n + 1) ((i.negOnePow : ℤ) • M.act i (j + 1) (n + 1) (by omega) a m) =
        (i.negOnePow : ℤ) • N.act i (j + 1) (n + 1) (by omega) a (φ.f (j + 1) m)
      rw [map_zsmul, φ.f_act])
    (fun n (m : M.X (n + 1)) => by
      change φ.f (n + 1 + 1) (-M.d (n + 1) m) = -N.d (n + 1) (φ.f (n + 1) m)
      rw [map_neg, φ.f_d]) :
      ClosedHom (shift M) (shift N))

/-- The shift `[1]` on `Ho(A-mod_c)`, induced by `shiftFunctor` (it preserves homotopies,
`h[1]ⁿ = -hⁿ⁺¹`, hence homotopy equivalences).
See more: Arinkin–Gaitsgory, *Singular support of coherent sheaves*, §H.3.1, unnumbered.
Catalogue: rt-def-module-curved-dg-algebra. -/
noncomputable def homotopyCategoryShift (C : CurvedDGAlgebra A) :
    C.HomotopyCategory ⥤ C.HomotopyCategory :=
  Localization.Construction.lift (shiftFunctor C ⋙ (homotopyEquivalences C).Q) (by
    have hs : ∀ {M N : C.CurvedModule} (φ ψ : M ⟶ N), Homotopic φ ψ →
        Homotopic ((shiftFunctor C).map φ) ((shiftFunctor C).map ψ) := by
      rintro M N φ ψ ⟨h, hact, hd⟩
      refine ⟨fun n => -h (n + 1), fun i j n hij a (m : M.X (j + 1 + 1)) => ?_,
        fun n (m : M.X (n + 1 + 1)) => ?_⟩
      · change -h (n + 1) ((i.negOnePow : ℤ) • M.act i (j + 1 + 1) (n + 1 + 1) (by omega) a m) =
          (i.negOnePow : ℤ) • ((i.negOnePow : ℤ) • N.act i (j + 1) (n + 1) (by omega) a
            (-h (j + 1) m))
        rw [map_zsmul, hact i (j + 1) (n + 1) (by omega),
          map_neg, smul_neg, smul_neg]
      · refine (hd (n + 1) m).trans ?_
        congr 1
        · change _ = -N.d (n + 1) (-h (n + 1) m)
          rw [map_neg, neg_neg]
        · change _ = -h (n + 1 + 1) (-M.d (n + 1 + 1) m)
          rw [map_neg, neg_neg]
    rintro M N φ ⟨ψ, h₁, h₂⟩
    exact Localization.inverts (homotopyEquivalences C).Q (homotopyEquivalences C) _
      ⟨(shiftFunctor C).map ψ,
        by have := hs _ _ h₁; rwa [Functor.map_comp, (shiftFunctor C).map_id] at this,
        by have := hs _ _ h₂; rwa [Functor.map_comp, (shiftFunctor C).map_id] at this⟩)

/-- The cone `N ⊕ M[1]` of a closed map `φ : M ⟶ N`: `a(y, x) = (ay, (-1)ⁱax)`,
`d(y, x) = (dy + φx, -dx)`.
See more: Arinkin–Gaitsgory, *Singular support of coherent sheaves*, Definition H.3.2.
Catalogue: rt-def-coderived-category. -/
noncomputable def cone {M N : C.CurvedModule} (φ : M ⟶ N) : C.CurvedModule where
  X n := ModuleCat.of k (N.X n × M.X (n + 1))
  act i j n h := LinearMap.mk₂ k (fun a p => (N.act i j n h a p.1,
      (i.negOnePow : ℤ) • M.act i (j + 1) (n + 1) (by omega) a p.2))
    (fun _ _ _ => Prod.ext (by simp only [map_add, LinearMap.add_apply, Prod.mk_add_mk])
      (by simp only [map_add, LinearMap.add_apply, smul_add, Prod.mk_add_mk]))
    (fun _ _ _ => Prod.ext (by simp only [map_smul, LinearMap.smul_apply, Prod.smul_mk])
      (by simp only [map_smul, LinearMap.smul_apply, Prod.smul_mk]; exact smul_comm _ _ _))
    (fun _ _ _ => Prod.ext (by simp only [Prod.fst_add, map_add, Prod.mk_add_mk])
      (by simp only [Prod.snd_add, map_add, smul_add, Prod.mk_add_mk]))
    (fun _ _ _ => Prod.ext (by simp only [Prod.smul_fst, map_smul, Prod.smul_mk])
      (by simp only [Prod.smul_snd, map_smul, Prod.smul_mk]; exact smul_comm _ _ _))
  act_assoc i j l ij jl n h₁ h₂ h₃ h₄ a b p := by
    subst h₁
    refine Prod.ext (N.act_assoc ..) ?_
    simp only [Int.negOnePow_add, Units.val_mul, mul_smul, LinearMap.mk₂_apply,
      M.act_assoc i j (l + 1) (i + j) (jl + 1) (n + 1) rfl (by omega) (by omega) (by omega),
      LinearMap.map_smul_of_tower]
  act_one j p := Prod.ext (N.act_one ..) (by
    simp only [Int.negOnePow_zero, Units.val_one, one_smul, LinearMap.mk₂_apply, M.act_one])
  d n := (N.d n ∘ₗ LinearMap.fst k _ _ + φ.f (n + 1) ∘ₗ LinearMap.snd k _ _).prod
    (-(M.d (n + 1) ∘ₗ LinearMap.snd k _ _))
  d_act i j n h a p := Prod.ext
    (by simp only [LinearMap.mk₂_apply, LinearMap.prod_apply, LinearMap.coe_neg, LinearMap.coe_comp,
      LinearMap.coe_snd, Function.prod_apply, LinearMap.add_apply, LinearMap.coe_fst,
      Function.comp_apply, N.d_act, LinearMap.map_smul_of_tower, φ.f_act, add_assoc, Pi.neg_apply,
      map_add, map_neg, smul_neg, Prod.smul_mk, smul_add, Prod.mk_add_mk])
    (by simp only [LinearMap.mk₂_apply, LinearMap.prod_apply, LinearMap.coe_neg, LinearMap.coe_comp,
      LinearMap.coe_snd, Function.prod_apply, LinearMap.add_apply, LinearMap.coe_fst,
      Function.comp_apply, LinearMap.map_smul_of_tower, Pi.neg_apply, M.d_act, smul_add,
      neg_add_rev, Int.negOnePow_succ, Units.val_neg, neg_smul, map_add, map_neg, smul_neg,
      Prod.smul_mk, Prod.mk_add_mk]; exact add_comm _ _)
  d_d n p := Prod.ext
    (by simp only [LinearMap.prod_apply, LinearMap.coe_neg, LinearMap.coe_comp, LinearMap.coe_snd,
      Function.prod_apply, LinearMap.add_apply, LinearMap.coe_fst, Function.comp_apply,
      Pi.neg_apply, map_add, N.d_d, map_neg, φ.f_d, add_neg_cancel_right, neg_neg,
      LinearMap.mk₂_apply])
    (by simp only [LinearMap.prod_apply, LinearMap.coe_neg, LinearMap.coe_comp, LinearMap.coe_snd,
      Function.prod_apply, LinearMap.add_apply, LinearMap.coe_fst, Function.comp_apply,
      Pi.neg_apply, map_add, map_neg, M.d_d, neg_neg, Int.negOnePow_even 2 even_two,
      Units.val_one, one_smul, LinearMap.mk₂_apply])

/-- The triangle map `N ⟶ cone φ`, `y ↦ (y, 0)`.
See more: Arinkin–Gaitsgory, *Singular support of coherent sheaves*, §H.3.1, unnumbered.
Catalogue: rt-def-module-curved-dg-algebra. -/
noncomputable def coneInr {M N : C.CurvedModule} (φ : M ⟶ N) : N ⟶ cone φ :=
  (ClosedHom.mk (fun n => LinearMap.inl k (N.X n) (M.X (n + 1)))
    (fun i j n h a m => Prod.ext rfl (by
      change (0 : M.X (n + 1)) = (i.negOnePow : ℤ) • M.act i (j + 1) (n + 1) (by omega) a 0
      rw [map_zero, smul_zero]))
    (fun n m => Prod.ext
      (by change N.d n m = N.d n m + φ.f (n + 1) 0; rw [map_zero, add_zero])
      (by change (0 : M.X (n + 1 + 1)) = -M.d (n + 1) 0; rw [map_zero, neg_zero])) :
      ClosedHom N (cone φ))

/-- The triangle map `cone φ ⟶ M[1]`, `(y, x) ↦ x`.
See more: Arinkin–Gaitsgory, *Singular support of coherent sheaves*, §H.3.1, unnumbered.
Catalogue: rt-def-module-curved-dg-algebra. -/
noncomputable def coneToShift {M N : C.CurvedModule} (φ : M ⟶ N) : cone φ ⟶ shift M :=
  (ClosedHom.mk (fun n => LinearMap.snd k (N.X n) (M.X (n + 1)))
    (fun _ _ _ _ _ _ => rfl) (fun _ _ => rfl) : ClosedHom (cone φ) (shift M))

/-- A triangle `X → Y → Z → X[1]` in `Ho(A-mod_c)`, for the shift `homotopyCategoryShift`.
See more: Arinkin–Gaitsgory, *Singular support of coherent sheaves*, §H.3.1, unnumbered.
Catalogue: rt-def-module-curved-dg-algebra. -/
structure HoTriangle (C : CurvedDGAlgebra A) where
  /-- The first object `X`. -/
  obj₁ : C.HomotopyCategory
  /-- The second object `Y`. -/
  obj₂ : C.HomotopyCategory
  /-- The third object `Z`. -/
  obj₃ : C.HomotopyCategory
  /-- The map `X ⟶ Y`. -/
  mor₁ : obj₁ ⟶ obj₂
  /-- The map `Y ⟶ Z`. -/
  mor₂ : obj₂ ⟶ obj₃
  /-- The map `Z ⟶ X[1]`. -/
  mor₃ : obj₃ ⟶ (homotopyCategoryShift C).obj obj₁

/-- The cone triangle `M → N → cone φ → M[1]` of a closed map `φ`, in `Ho(A-mod_c)`.
See more: Arinkin–Gaitsgory, *Singular support of coherent sheaves*, §H.3.1, unnumbered.
Catalogue: rt-def-module-curved-dg-algebra. -/
noncomputable def coneTriangle {M N : C.CurvedModule} (φ : M ⟶ N) : HoTriangle C where
  obj₁ := (homotopyEquivalences C).Q.obj M
  obj₂ := (homotopyEquivalences C).Q.obj N
  obj₃ := (homotopyEquivalences C).Q.obj (cone φ)
  mor₁ := (homotopyEquivalences C).Q.map φ
  mor₂ := (homotopyEquivalences C).Q.map (coneInr φ)
  mor₃ := (homotopyEquivalences C).Q.map (coneToShift φ)

/-- The distinguished triangles of `Ho(A-mod_c)`: those isomorphic to a cone triangle.
See more: Arinkin–Gaitsgory, *Singular support of coherent sheaves*, §H.3.1, unnumbered.
Catalogue: rt-def-module-curved-dg-algebra. -/
def distinguishedTriangles (C : CurvedDGAlgebra A) : Set (HoTriangle C) := fun T =>
  ∃ (M N : C.CurvedModule) (φ : M ⟶ N) (e₁ : T.obj₁ ≅ (coneTriangle φ).obj₁)
    (e₂ : T.obj₂ ≅ (coneTriangle φ).obj₂) (e₃ : T.obj₃ ≅ (coneTriangle φ).obj₃),
    T.mor₁ ≫ e₂.hom = e₁.hom ≫ (coneTriangle φ).mor₁ ∧
      T.mor₂ ≫ e₃.hom = e₂.hom ≫ (coneTriangle φ).mor₂ ∧
      T.mor₃ ≫ (homotopyCategoryShift C).map e₁.hom = e₃.hom ≫ (coneTriangle φ).mor₃

/-- The closed map `cone φ ⟶ M₃`, `(y, x) ↦ ψ y`, for `ψ ∘ φ = 0`.
See more: Arinkin–Gaitsgory, *Singular support of coherent sheaves*, Definition H.3.2.
Catalogue: rt-def-coderived-category. -/
noncomputable def coneDesc {M₁ M₂ M₃ : C.CurvedModule} (φ : M₁ ⟶ M₂) (ψ : M₂ ⟶ M₃)
    (w : ∀ n x, ψ.f n (φ.f n x) = 0) : cone φ ⟶ M₃ where
  f n := ψ.f n ∘ₗ LinearMap.fst k _ _
  f_act i j n h a p := ψ.f_act i j n h a p.1
  f_d n p := by
    change ψ.f (n + 1) (M₂.d n p.1 + φ.f (n + 1) p.2) = M₃.d n (ψ.f n p.1)
    rw [map_add, ψ.f_d, w, add_zero]

/-- The total module `cone (cone φ ⟶ M₃)` of `M₁ → M₂ → M₃` (`ψ ∘ φ = 0`).
See more: Arinkin–Gaitsgory, *Singular support of coherent sheaves*, Definition H.3.2.
Catalogue: rt-def-coderived-category. -/
noncomputable def totalization {M₁ M₂ M₃ : C.CurvedModule} (φ : M₁ ⟶ M₂) (ψ : M₂ ⟶ M₃)
    (w : ∀ n x, ψ.f n (φ.f n x) = 0) : C.CurvedModule :=
  cone (coneDesc φ ψ w)

/-- `Acycl^co(A-mod_c)`: the smallest class of curved modules containing the total modules of
short exact sequences, closed under homotopy equivalence, two-out-of-three on cone triangles, and
direct sums.
See more: Arinkin–Gaitsgory, *Singular support of coherent sheaves*, Definition H.3.2.
Catalogue: rt-def-coderived-category. -/
def IsCoacyclic (C : CurvedDGAlgebra A) : ObjectProperty C.CurvedModule := fun X =>
  ∀ P : ObjectProperty C.CurvedModule,
    (∀ {M₁ M₂ M₃ : C.CurvedModule} (φ : M₁ ⟶ M₂) (ψ : M₂ ⟶ M₃) (w : ∀ n x, ψ.f n (φ.f n x) = 0),
      (∀ n, Function.Injective (φ.f n) ∧ Function.Exact (φ.f n) (ψ.f n) ∧
        Function.Surjective (ψ.f n)) → P (totalization φ ψ w)) →
    (∀ {M N : C.CurvedModule} (φ : M ⟶ N), homotopyEquivalences C φ → P M → P N) →
    (∀ {M N : C.CurvedModule} (φ : M ⟶ N), P M → P N → P (cone φ)) →
    (∀ {M N : C.CurvedModule} (φ : M ⟶ N), P M → P (cone φ) → P N) →
    (∀ {M N : C.CurvedModule} (φ : M ⟶ N), P N → P (cone φ) → P M) →
    (∀ (T : Type u) (Y : T → C.CurvedModule) (s : Cofan Y), IsColimit s → (∀ t, P (Y t)) →
      P s.pt) →
    P X

/-- The closed maps whose cone is coacyclic: those inverted in `D^co(A-mod_c)`.
See more: Arinkin–Gaitsgory, *Singular support of coherent sheaves*, Definition H.3.2.
Catalogue: rt-def-coderived-category. -/
def coacyclicW (C : CurvedDGAlgebra A) : MorphismProperty C.CurvedModule :=
  fun _ _ φ => IsCoacyclic C (cone φ)

/-- The coderived category `D^co(A-mod_c) = Ho(A-mod_c)/Acycl^co(A-mod_c)`.
See more: Arinkin–Gaitsgory, *Singular support of coherent sheaves*, Definition H.3.2.
Catalogue: rt-def-coderived-category. -/
abbrev Coderived (C : CurvedDGAlgebra A) : Type (u + 1) := (coacyclicW C).Localization

end CurvedDGAlgebra
