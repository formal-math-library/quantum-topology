/-
The Čech double complex of a prefactorization algebra.
-/
import Canon.FieldTheory.Prefactorization
import Canon.Lemmas.Algebra.Homology.TotalDownUp
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Homology.HomologicalComplexLimits
import Mathlib.CategoryTheory.Limits.Lattice
import Mathlib.CategoryTheory.Sites.SheafCohomology.Cech

/-!
# The Čech double complex of a prefactorization algebra

The complexes of a prefactorization algebra on the intersections of the members of a family of
opens form a simplicial object, the values on Mathlib's Čech object of the family. Its alternating
sums give a double complex, and the maps of the inclusions give a map of the total complex to the
complex of any open that contains the members.

## Main definitions

* `PrefactorizationAlgebra.cechComplex`: the double complex.
* `PrefactorizationAlgebra.cechTotal`: its total complex.
* `PrefactorizationAlgebra.cechTotalDesc`: the map of the total complex.
-/

open CategoryTheory Limits TopologicalSpace

universe u w

attribute [local instance] ComplexShape.totalDownUp

/-- A property of the elements of a module that jointly epic maps reach, additive and true for
the images of these maps, holds for all elements. -/
theorem ModuleCat.induction_of_hom_ext {R : Type u} [Ring R] {M : ModuleCat.{w} R} {A : Type*}
    {N : A → ModuleCat.{w} R} (g : ∀ a, N a ⟶ M)
    (hg : ∀ {T : ModuleCat.{w} R} {f f' : M ⟶ T}, (∀ a, g a ≫ f = g a ≫ f') → f = f')
    {P : M → Prop} (zero : P 0) (add : ∀ x y, P x → P y → P (x + y)) (map : ∀ a y, P (g a y))
    (x : M) : P x := by
  let S : Submodule R M := ⨆ a, LinearMap.range (g a).hom
  have hS : ModuleCat.ofHom S.mkQ = 0 := hg fun a => by
    ext y
    exact (Submodule.Quotient.mk_eq_zero S).2 (Submodule.mem_iSup_of_mem a ⟨y, rfl⟩)
  have hx : x ∈ S := (Submodule.Quotient.mk_eq_zero S).1 (ConcreteCategory.congr_hom hS x)
  induction hx using Submodule.iSup_induction' with
  | mem a x hx =>
    obtain ⟨y, rfl⟩ := hx
    exact map a y
  | zero => exact zero
  | add x y _ _ hx hy => exact add x y hx hy

namespace PrefactorizationAlgebra

variable {R : Type u} [CommRing R] {X : Type w} [TopologicalSpace X]

/-- The complexes of the opens and the maps of the inclusions, as a functor. -/
def toFunctor (F : PrefactorizationAlgebra.{w} R X) :
    Opens X ⥤ CochainComplex (ModuleCat.{w} R) ℤ where
  obj := F.obj
  map f := F.extend (leOfHom f)
  map_id := F.extend_refl
  map_comp f g := (F.extend_trans (leOfHom f) (leOfHom g)).symm

variable (F : PrefactorizationAlgebra.{w} R X) {ι : Type w} (V : ι → Opens X)

/-- The **Čech double complex** of a family of opens: in column `p` it is the direct sum of the
complexes on the intersections of `p + 1` members. -/
noncomputable def cechComplex :
    HomologicalComplex₂ (ModuleCat.{w} R) (ComplexShape.down ℕ) (ComplexShape.up ℤ) :=
  (AlgebraicTopology.alternatingFaceMapComplex _).obj
    ((FormalCoproduct.mk ι V).cech ⋙ (FormalCoproduct.eval _ _).obj F.toFunctor)

/-- The total complex of the Čech double complex: in degree `m` it is the direct sum of the elements
of degree `m + p` on the intersections of `p + 1` members. -/
noncomputable abbrev cechTotal : CochainComplex (ModuleCat.{w} R) ℤ :=
  (F.cechComplex V).total (ComplexShape.up ℤ)

variable {V}

/-- Mathlib's product of opens is their intersection. -/
theorem piObj_eq_iInf {α : Type*} [HasProductsOfShape α (Opens X)] (W : α → Opens X) :
    ∏ᶜ W = ⨅ a, W a :=
  le_antisymm (le_iInf fun a => leOfHom (Pi.π W a))
    (leOfHom (Pi.lift fun a => homOfLE (iInf_le W a)))

/-- The inclusion of the complex on an intersection of `p + 1` members in column `p`. -/
noncomputable def cechι {p : ℕ} (i : Fin (p + 1) → ι) :
    F.obj (⨅ j, V (i j)) ⟶ (F.cechComplex V).X p :=
  F.extend (piObj_eq_iInf (V ∘ i)).ge ≫
    Sigma.ι (fun i : Fin (p + 1) → ι => F.obj (∏ᶜ (V ∘ i))) i

open Classical in
/-- The projection of column `p` to the complex on an intersection of `p + 1` members. -/
noncomputable def cechπ {p : ℕ} (i : Fin (p + 1) → ι) :
    (F.cechComplex V).X p ⟶ F.obj (⨅ j, V (i j)) :=
  Limits.Sigma.π (fun i : Fin (p + 1) → ι => F.obj (∏ᶜ (V ∘ i))) i ≫
    F.extend (piObj_eq_iInf (V ∘ i)).le

/-- The projection to an intersection is the identity on it. -/
theorem cechι_cechπ {p : ℕ} (i : Fin (p + 1) → ι) : F.cechι (V := V) i ≫ F.cechπ i = 𝟙 _ := by
  classical
  have h : (F.extend (piObj_eq_iInf (V ∘ i)).ge ≫
      Sigma.ι (fun i : Fin (p + 1) → ι => F.obj (∏ᶜ (V ∘ i))) i) ≫
      Limits.Sigma.π (fun i : Fin (p + 1) → ι => F.obj (∏ᶜ (V ∘ i))) i ≫
        F.extend (piObj_eq_iInf (V ∘ i)).le = 𝟙 _ := by
    rw [Category.assoc, Limits.Sigma.ι_π_eq_id_assoc, F.extend_trans, F.extend_refl]
  exact h

/-- The projection to an intersection is zero on the other ones. -/
theorem cechι_cechπ_of_ne {p : ℕ} {i i' : Fin (p + 1) → ι} (h : i ≠ i') :
    F.cechι (V := V) i ≫ F.cechπ i' = 0 := by
  classical
  have h : (F.extend (piObj_eq_iInf (V ∘ i)).ge ≫
      Sigma.ι (fun i : Fin (p + 1) → ι => F.obj (∏ᶜ (V ∘ i))) i) ≫
      Limits.Sigma.π (fun i : Fin (p + 1) → ι => F.obj (∏ᶜ (V ∘ i))) i' ≫
        F.extend (piObj_eq_iInf (V ∘ i')).le = 0 := by
    rw [Category.assoc, Limits.Sigma.ι_π_of_ne_assoc _ h, zero_comp, comp_zero]
  exact h

/-- The entries of a column in degree `q` generate it. -/
theorem cechι_hom_ext {p : ℕ} {q : ℤ} {M : ModuleCat.{w} R} {f g : ((F.cechComplex V).X p).X q ⟶ M}
    (h : ∀ i : Fin (p + 1) → ι, (F.cechι i).f q ≫ f = (F.cechι i).f q ≫ g) : f = g := by
  let G : (Fin (p + 1) → ι) → CochainComplex (ModuleCat.{w} R) ℤ := fun i => F.obj (∏ᶜ (V ∘ i))
  have key (f : (∐ G).X q ⟶ M) (i) : (Sigma.ι G i).f q ≫ f =
      (F.extend (piObj_eq_iInf (V ∘ i)).le).f q ≫
        (F.extend (piObj_eq_iInf (V ∘ i)).ge ≫ Sigma.ι G i).f q ≫ f := by
    rw [← Category.assoc, ← HomologicalComplex.comp_f, ← Category.assoc, F.extend_trans,
      F.extend_refl, Category.id_comp]
  refine (isColimitOfPreserves (HomologicalComplex.eval (ModuleCat.{w} R) (ComplexShape.up ℤ) q)
    (colimit.isColimit (Discrete.functor G))).hom_ext fun ⟨i⟩ => ?_
  exact (key f i).trans ((congrArg _ (h i)).trans (key g i).symm)

/-- The differential of the Čech double complex forgets the members in turn. -/
theorem cechι_d {p : ℕ} (i : Fin (p + 2) → ι) :
    F.cechι (V := V) i ≫ (F.cechComplex V).d (p + 1) p = ∑ r : Fin (p + 2), (-1 : ℤ) ^ (r : ℕ) •
      F.extend (le_iInf fun j => iInf_le (fun j => V (i j)) (r.succAbove j)) ≫
        F.cechι (i ∘ r.succAbove) := by
  let S : SimplicialObject (CochainComplex (ModuleCat.{w} R) ℤ) :=
    (FormalCoproduct.mk ι V).cech ⋙ (FormalCoproduct.eval _ _).obj F.toFunctor
  refine ((congrArg (F.cechι (V := V) i ≫ ·)
    (AlgebraicTopology.AlternatingFaceMapComplex.obj_d_eq S p)).trans
      (Preadditive.comp_sum _ _ _)).trans
    (Finset.sum_congr rfl fun r _ => (Preadditive.comp_zsmul _ _ _).trans (congrArg _ ?_))
  have hr : Sigma.ι (fun i : Fin (p + 2) → ι => F.obj (∏ᶜ (V ∘ i))) i ≫ S.δ r =
      F.extend (leOfHom (Pi.lift fun j => Pi.π (V ∘ i) (r.succAbove j))) ≫
        Sigma.ι (fun i : Fin (p + 1) → ι => F.obj (∏ᶜ (V ∘ i))) (i ∘ r.succAbove) :=
    Sigma.ι_desc _ _
  have h : F.extend (piObj_eq_iInf (V ∘ i)).ge ≫
      F.extend (leOfHom (Pi.lift fun j => Pi.π (V ∘ i) (r.succAbove j))) ≫
        Sigma.ι (fun i : Fin (p + 1) → ι => F.obj (∏ᶜ (V ∘ i))) (i ∘ r.succAbove) =
      F.extend (le_iInf fun j => iInf_le (fun j => V (i j)) (r.succAbove j)) ≫
        F.extend (piObj_eq_iInf (V ∘ i ∘ r.succAbove)).ge ≫
          Sigma.ι (fun i : Fin (p + 1) → ι => F.obj (∏ᶜ (V ∘ i))) (i ∘ r.succAbove) := by
    rw [← Category.assoc, ← Category.assoc, F.extend_trans, F.extend_trans]
  exact (Category.assoc _ _ _).trans ((congrArg _ hr).trans h)

/-- The map of column `0` to the complex of an open that contains all members: on each member it is
the map of the inclusion. -/
noncomputable def cechDesc {U : Opens X} (hV : ∀ i, V i ≤ U) : (F.cechComplex V).X 0 ⟶ F.obj U :=
  Sigma.desc fun i : Fin 1 → ι => F.extend ((leOfHom (Pi.π (V ∘ i) 0)).trans (hV (i 0)))

/-- On each member the map of column `0` is the map of the inclusion. -/
theorem cechι_cechDesc {U : Opens X} (hV : ∀ i, V i ≤ U) (i : Fin 1 → ι) :
    F.cechι i ≫ F.cechDesc hV = F.extend ((iInf_le (fun j => V (i j)) 0).trans (hV (i 0))) := by
  exact (Category.assoc _ _ _).trans ((congrArg _ (Sigma.ι_desc _ i)).trans (F.extend_trans _ _))

/-- The map of column `0` vanishes on the image of column `1`. -/
theorem d_cechDesc {U : Opens X} (hV : ∀ i, V i ≤ U) :
    (F.cechComplex V).d 1 0 ≫ F.cechDesc hV = 0 := by
  refine HomologicalComplex.hom_ext _ _ fun q => F.cechι_hom_ext fun i => ?_
  have h : F.cechι i ≫ (F.cechComplex V).d 1 0 ≫ F.cechDesc hV = 0 := by
    rw [← Category.assoc, F.cechι_d, Preadditive.sum_comp, Fin.sum_univ_two]
    simp only [Preadditive.zsmul_comp, Category.assoc, cechι_cechDesc, F.extend_trans]
    simp
  exact (HomologicalComplex.congr_hom h q).trans comp_zero.symm

/-- The map of the total complex of the Čech double complex of a family of opens to the complex of
an open that contains them: on each member it is the map of the inclusion, and it is zero on the
intersections of several members. -/
noncomputable def cechTotalDesc {U : Opens X} (hV : ∀ i, V i ≤ U) : F.cechTotal V ⟶ F.obj U :=
  (F.cechComplex V).totalColumnDesc (F.cechDesc hV) (F.d_cechDesc hV)

/-- Induction on the elements of a column of the Čech double complex. -/
theorem cechComplex_induction {p : ℕ} {q : ℤ} {P : ((F.cechComplex V).X p).X q → Prop} (zero : P 0)
    (add : ∀ x y, P x → P y → P (x + y))
    (map : ∀ (i : Fin (p + 1) → ι) (y : (F.obj (⨅ j, V (i j))).X q), P ((F.cechι i).f q y))
    (x : ((F.cechComplex V).X p).X q) : P x :=
  ModuleCat.induction_of_hom_ext (fun i : Fin (p + 1) → ι => (F.cechι i).f q)
    (fun h => F.cechι_hom_ext h) zero add map x

/-- Induction on the elements of the total complex. -/
theorem cechTotal_induction {m : ℤ}
    {P : (F.cechTotal V).X m → Prop} (zero : P 0) (add : ∀ x y, P x → P y → P (x + y))
    (map : ∀ (p : ℕ) (q : ℤ) (h) (i : Fin (p + 1) → ι) (y : (F.obj (⨅ j, V (i j))).X q),
      P ((F.cechComplex V).ιTotal (ComplexShape.up ℤ) p q m h ((F.cechι i).f q y)))
    (x : (F.cechTotal V).X m) : P x :=
  ModuleCat.induction_of_hom_ext (A := {a : ℕ × ℤ // ComplexShape.π (ComplexShape.down ℕ)
      (ComplexShape.up ℤ) (ComplexShape.up ℤ) a = m})
    (fun a => (F.cechComplex V).ιTotal (ComplexShape.up ℤ) a.1.1 a.1.2 m a.2)
    (fun h => HomologicalComplex₂.total.hom_ext _ fun p q hpq => h ⟨(p, q), hpq⟩) zero add
    (fun a y => F.cechComplex_induction (P := fun y =>
      P ((F.cechComplex V).ιTotal (ComplexShape.up ℤ) a.1.1 a.1.2 m a.2 y))
      (by rw [map_zero]; exact zero) (fun y y' h h' => by rw [map_add]; exact add _ _ h h')
      (map _ _ a.2) y) x

end PrefactorizationAlgebra
