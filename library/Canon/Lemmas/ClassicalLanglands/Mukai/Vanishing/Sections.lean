import Canon.Lemmas.ClassicalLanglands.Coherent.Cech.Resolution
import Mathlib.LinearAlgebra.Pi

/-!
# Sections over the functions of a base

For `f : X ⟶ S` the sections of a module over every open are a module over `Γ(S, ⊤)`, and
restrictions, maps of modules and the components of the Čech complex of sheaves are linear.
-/

universe u

open CategoryTheory TopologicalSpace Opposite Limits

noncomputable section

namespace AlgebraicGeometry.Scheme.Modules

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {X S : Scheme.{u}} (f : X ⟶ S)

/-- The sections over an open as a module over the functions of the base. -/
def baseSectionsModule (M : X.Modules) (W : X.Opens) : ModuleCat.{u} Γ(S, ⊤) :=
  letI := Module.compHom Γ(M, W) (f.appLE ⊤ W le_top).hom
  ModuleCat.of Γ(S, ⊤) Γ(M, W)

lemma res_appLE_top {W V : X.Opens} (h : V ≤ W) (r : Γ(S, ⊤)) :
    X.presheaf.map (homOfLE h).op (f.appLE ⊤ W le_top r) = f.appLE ⊤ V le_top r :=
  ConcreteCategory.congr_hom (f.appLE_map (show W ≤ f ⁻¹ᵁ ⊤ from le_top) (homOfLE h).op) r

/-- Restriction is linear over the functions of the base. -/
def baseSectionsRes (M : X.Modules) {W V : X.Opens} (h : V ≤ W) :
    baseSectionsModule f M W →ₗ[Γ(S, ⊤)] baseSectionsModule f M V where
  toFun x := M.res h x
  map_add' x y := map_add (M.presheaf.map (homOfLE h).op).hom x y
  map_smul' r x := (res_smul h (f.appLE ⊤ W le_top r) _).trans
    (congrArg (fun c : Γ(X, V) ↦ (c • M.res h x : Γ(M, V))) (res_appLE_top f h r))

/-- Maps of modules are linear over the functions of the base. -/
def baseSectionsMap {M N : X.Modules} (φ : M ⟶ N) (W : X.Opens) :
    baseSectionsModule f M W →ₗ[Γ(S, ⊤)] baseSectionsModule f N W where
  toFun x := φ.app W x
  map_add' x y := map_add (φ.app W).hom x y
  map_smul' r x := Hom.app_smul φ (f.appLE ⊤ W le_top r) x

lemma baseSectionsRes_map {M N : X.Modules} (φ : M ⟶ N) {W V : X.Opens} (h : V ≤ W)
    (x : baseSectionsModule f M W) :
    baseSectionsRes f N h (baseSectionsMap f φ W x) =
      baseSectionsMap f φ V (baseSectionsRes f M h x) :=
  res_app φ h x

section Cech

variable {ι : Type} [LinearOrder ι] [Fintype ι] (U : ι → X.Opens) (M : X.Modules) (W : X.Opens)

/-- The component of a section of the Čech complex of sheaves at a simplex. -/
def cechSectionsProj (n : ℕ) (s : Finset ι) :
    baseSectionsModule f ((cechComplex U M).X n) W →ₗ[Γ(S, ⊤)]
      baseSectionsModule f M (s.inf U ⊓ W) where
  toFun x := extendEquiv (s.inf U) M W ((FinsetComplex.proj (cechSystem U M) n s).app W x)
  map_add' x y := (congrArg (extendEquiv (s.inf U) M W) (map_add _ x y)).trans (map_add _ _ _)
  map_smul' r x := by
    refine (congrArg (extendEquiv (s.inf U) M W) (Hom.app_smul _ _ x)).trans
      ((extendEquiv_smul _ _).trans (congrArg (fun c : Γ(X, s.inf U ⊓ W) ↦ (c • _ :
        Γ(M, s.inf U ⊓ W))) ?_))
    exact res_appLE_top f inf_le_right r

/-- The components of a differential. -/
lemma cechSectionsProj_d {n : ℕ} {t : Finset ι} (ht : t.card = n + 2)
    (x : baseSectionsModule f ((cechComplex U M).X n) W) :
    cechSectionsProj f U M W (n + 1) t (baseSectionsMap f ((cechComplex U M).d n (n + 1)) W x) =
      ∑ i ∈ t, FinsetComplex.sign i t •
        baseSectionsRes f M (inf_le_inf_right W (Finset.inf_mono (Finset.erase_subset i t)))
          (cechSectionsProj f U M W n (t.erase i) x) := by
  have h : (cechComplex U M).d n (n + 1) ≫ FinsetComplex.proj (cechSystem U M) (n + 1) t =
      ∑ i ∈ t, FinsetComplex.sign i t • (FinsetComplex.proj (cechSystem U M) n (t.erase i) ≫
        FinsetComplex.trans (cechSystem U M) (Finset.erase_subset i t)) := by
    rw [FinsetComplex.complex_d]
    exact FinsetComplex.d_proj _ n ht
  let Φ : ((cechComplex U M).X n ⟶ extendOpen (t.inf U) M) →+ Γ(M, t.inf U ⊓ W) :=
    AddMonoidHom.mk' (fun φ ↦ extendEquiv (t.inf U) M W (φ.app W x)) fun φ ψ ↦
      map_add (extendEquiv (t.inf U) M W) (φ.app W x) (ψ.app W x)
  refine (congrArg Φ h).trans ((map_sum Φ _ t).trans ?_)
  simp only [map_zsmul]
  refine Finset.sum_congr rfl fun i _ ↦ congrArg (FinsetComplex.sign i t • ·) ?_
  exact extendEquiv_map (Finset.inf_mono (Finset.erase_subset i t)) _

/-- Components commute with restriction. -/
lemma cechSectionsProj_res {V : X.Opens} (h : V ≤ W) {n : ℕ} {s : Finset ι}
    (x : baseSectionsModule f ((cechComplex U M).X n) W) :
    cechSectionsProj f U M V n s (baseSectionsRes f _ h x) =
      baseSectionsRes f M (inf_le_inf_left _ h) (cechSectionsProj f U M W n s x) := by
  refine (congrArg (extendEquiv (s.inf U) M V) (res_app _ h x).symm).trans ?_
  exact extendEquiv_res h _

/-- A section of the Čech complex of sheaves is given by its components. -/
lemma bijective_cechSectionsProj (n : ℕ) :
    Function.Bijective fun (x : baseSectionsModule f ((cechComplex U M).X n) W)
      (s : FinsetComplex.Simplex ι n) ↦ cechSectionsProj f U M W n s.1 x := by
  let e := (cechObjEquiv U M W n).addCommGroupIsoToAddEquiv.toEquiv.trans
    ((Concrete.productEquiv fun s : FinsetComplex.Simplex ι n ↦
      (cechSectionsSystem U M W).obj s.1).trans
        (Equiv.piCongrRight fun s ↦ (extendEquiv (s.1.inf U) M W).toEquiv))
  refine Eq.subst (motive := Function.Bijective) ?_ e.bijective
  funext x s
  refine congrArg (extendEquiv (s.1.inf U) M W) ?_
  refine (Concrete.productEquiv_apply_apply _ _ _).trans ?_
  refine (congr($(piComparison_comp_π (openSectionsFunctor W)
    (fun s : FinsetComplex.Simplex ι n ↦ (cechSystem U M).obj s.1) s) x)).trans ?_
  rw [FinsetComplex.proj, dif_pos s.2]
  rfl

/-- The components of a section of the Čech complex of sheaves, as a linear equivalence. -/
def cechSectionsEquiv (n : ℕ) : baseSectionsModule f ((cechComplex U M).X n) W ≃ₗ[Γ(S, ⊤)]
    ∀ s : FinsetComplex.Simplex ι n, baseSectionsModule f M (s.1.inf U ⊓ W) :=
  let l : baseSectionsModule f ((cechComplex U M).X n) W →ₗ[Γ(S, ⊤)]
      ∀ s : FinsetComplex.Simplex ι n, baseSectionsModule f M (s.1.inf U ⊓ W) :=
    LinearMap.pi fun s ↦ cechSectionsProj f U M W n s.1
  LinearEquiv.ofBijective l (bijective_cechSectionsProj f U M W n)

@[simp]
lemma cechSectionsEquiv_apply (n : ℕ) (x : baseSectionsModule f ((cechComplex U M).X n) W)
    (s : FinsetComplex.Simplex ι n) :
    cechSectionsEquiv f U M W n x s = cechSectionsProj f U M W n s.1 x :=
  rfl

end Cech

end AlgebraicGeometry.Scheme.Modules
