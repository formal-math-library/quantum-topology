/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ClassicalLanglands.FlasqueModules
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent

/-!
# Finite type and finite presentation through sections

A sheaf of modules over a sheaf of rings is of finite type when locally finitely many sections
generate it, and of finite presentation when moreover finitely many relations between them generate
all relations. For a small site this is written out with sections.

## Main definitions and results

* `SheafOfModules.LocallyGenerate`, `SheafOfModules.LocallyPresent`
* `SheafOfModules.isFiniteType_iff`, `SheafOfModules.isFinitePresentation_iff`
-/

universe u

noncomputable section

open CategoryTheory Limits Opposite

namespace SheafOfModules

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{u}}
  {M N : SheafOfModules.{u} R}

/-- A map of sheaves of modules is an epimorphism exactly when it is locally surjective. -/
theorem epi_iff_forall_exists (f : M ⟶ N) : Epi f ↔ ∀ (W : C) (m : N.val.obj (op W)), ∃ T ∈ J W,
    ∀ ⦃V : C⦄ (h : V ⟶ W), T h → ∃ t : M.val.obj (op V),
      f.val.app (op V) t = N.val.map h.op m := by
  have h1 : Epi f ↔ Epi ((toSheaf R).map f) :=
    ⟨fun _ => AlgebraicGeometry.Scheme.Modules.epi_toSheaf_map R f,
      fun h => (toSheaf R).epi_of_epi_map h⟩
  rw [h1, ← Sheaf.isLocallySurjective_iff_epi']
  constructor
  · intro h W m
    have hm := Presheaf.imageSieve_mem J ((toSheaf R).map f).hom (U := op W) m
    exact ⟨_, hm, fun _ _ hg => hg⟩
  · intro h
    refine ⟨fun {W} m => ?_⟩
    obtain ⟨T, hT, h⟩ := h W m
    exact J.superset_covering (fun V g hg => h g hg) hT

/-- A monomorphism is injective on sections. -/
theorem val_app_injective (f : M ⟶ N) [Mono f] (W : Cᵒᵖ) : Function.Injective (f.val.app W) := by
  have : Mono ((evaluation.{u} R W).map f) := inferInstance
  exact (ModuleCat.mono_iff_injective _).1 this

/-- Evaluation of sheaves of modules is additive. -/
instance additive_evaluation (W : Cᵒᵖ) : (evaluation.{u} R W).Additive where
  map_add := rfl

/-- A section that a map kills comes from its kernel. -/
theorem exists_kernel_ι_eq (f : M ⟶ N) {W : Cᵒᵖ} {t : M.val.obj W} (h : f.val.app W t = 0) :
    ∃ k : (kernel f).val.obj W, (kernel.ι f).val.app W k = t := by
  have hS : ((ShortComplex.mk (kernel.ι f) f (kernel.condition f)).map
      (evaluation.{u} R W)).Exact :=
    (ShortComplex.exact_kernel f).map_of_mono_of_preservesKernel _ inferInstance inferInstance
  exact (ShortComplex.moduleCat_exact_iff _).1 hS t h

/-- A sum of maps, on sections. -/
theorem sum_val_app {ι : Type*} (s : Finset ι) (f : ι → (M ⟶ N)) (W : Cᵒᵖ) (y : M.val.obj W) :
    (∑ i ∈ s, f i).val.app W y = ∑ i ∈ s, (f i).val.app W y :=
  map_sum (AddMonoidHom.mk' (fun g : M ⟶ N => g.val.app W y) fun _ _ => rfl) f s

section Restriction

/-- Restriction of sections along a map of the site. -/
def restr {V W : C} (h : V ⟶ W) (m : M.val.obj (op W)) : M.val.obj (op V) :=
  M.val.map h.op m

theorem restr_self {W : C} (m : M.val.obj (op W)) : restr (𝟙 W) m = m :=
  congrArg (fun f : M.val.presheaf.obj (op W) ⟶ M.val.presheaf.obj (op W) => f m)
    (M.val.presheaf.map_id (op W))

theorem restr_restr {U V W : C} (f : U ⟶ V) (g : V ⟶ W) (m : M.val.obj (op W)) :
    restr f (restr g m) = restr (f ≫ g) m :=
  (PresheafOfModules.map_comp_apply M.val g.op f.op m).symm

theorem restr_zero {V W : C} (h : V ⟶ W) : restr h (0 : M.val.obj (op W)) = 0 :=
  map_zero (M.val.map h.op).hom

/-- Restriction of a linear combination. -/
theorem restr_sum_smul {I : Type*} [Fintype I] {V W : C} (h : V ⟶ W) (a : I → R.obj.obj (op W))
    (m : I → M.val.obj (op W)) :
    restr h (∑ i, a i • m i) = ∑ i, R.obj.map h.op (a i) • restr h (m i) :=
  (map_sum (M.val.map h.op).hom _ _).trans
    (Finset.sum_congr rfl fun i _ => PresheafOfModules.map_smul M.val h.op (a i) (m i))

/-- Restriction of functions in two steps. -/
theorem map_map_apply {U V W : C} (f : U ⟶ V) (g : V ⟶ W) (a : R.obj.obj (op W)) :
    R.obj.map f.op (R.obj.map g.op a) = R.obj.map (f ≫ g).op a := by
  rw [op_comp, R.obj.map_comp]
  rfl

end Restriction

section Free

/-- The value of a section of the structure sheaf. -/
def ringEval (c : (unit R).sections) (W : Cᵒᵖ) : R.obj.obj W :=
  PresheafOfModules.sections.eval c W

/-- The coordinate functions of a free sheaf. -/
def freeCoord {I : Type u} [DecidableEq I] (i : I) : free (R := R) I ⟶ unit R :=
  Cofan.IsColimit.desc (isColimitFreeCofan I) fun j => if j = i then 𝟙 _ else 0

theorem ιFree_freeCoord {I : Type u} [DecidableEq I] (i j : I) :
    ιFree j ≫ freeCoord (R := R) i = if j = i then 𝟙 _ else 0 :=
  Cofan.IsColimit.fac (isColimitFreeCofan I) _ j

/-- A free sheaf of finite rank is the sum of its coordinate lines. -/
theorem sum_freeCoord_ιFree {I : Type u} [DecidableEq I] [Fintype I] :
    ∑ i : I, freeCoord (R := R) i ≫ ιFree i = 𝟙 (free I) := by
  refine Cofan.IsColimit.hom_ext (isColimitFreeCofan I) _ _ fun j => ?_
  change ιFree j ≫ (∑ i : I, freeCoord (R := R) i ≫ ιFree i) = ιFree j ≫ 𝟙 (free I)
  rw [Preadditive.comp_sum, Category.comp_id, Finset.sum_eq_single j]
  · rw [← Category.assoc, ιFree_freeCoord, if_pos rfl, Category.id_comp]
  · intro i _ hi
    rw [← Category.assoc, ιFree_freeCoord, if_neg hi.symm, zero_comp]
  · simp

/-- The coordinates of a section of a free sheaf. -/
def coord {I : Type u} [DecidableEq I] {W : Cᵒᵖ} (t : (free (R := R) I).val.obj W) (i : I) :
    R.obj.obj W :=
  (freeCoord i).val.app W t

/-- Coordinates restrict. -/
theorem coord_restr {I : Type u} [DecidableEq I] {V W : C} (h : V ⟶ W)
    (t : (free (R := R) I).val.obj (op W)) (i : I) :
    coord (restr h t) i = R.obj.map h.op (coord t i) :=
  PresheafOfModules.naturality_apply (freeCoord i).val h.op t

variable {I K : Type u} [Fintype I]

/-- A map from a free sheaf of finite rank, on sections. -/
theorem freeHomEquiv_symm_val_app [DecidableEq I] (s : I → M.sections) (W : Cᵒᵖ)
    (t : (free (R := R) I).val.obj W) : (M.freeHomEquiv.symm s).val.app W t =
      ∑ i, coord t i • PresheafOfModules.sections.eval (s i) W := by
  have h : M.freeHomEquiv.symm s = ∑ i, freeCoord i ≫ M.unitHomEquiv.symm (s i) := by
    have h := congrArg (· ≫ M.freeHomEquiv.symm s) (sum_freeCoord_ιFree (R := R) (I := I))
    simp only [Preadditive.sum_comp, Category.id_comp, Category.assoc] at h
    rw [← h]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← unitHomEquiv_symm_freeHomEquiv_apply, Equiv.apply_symm_apply]
  rw [h, sum_val_app]
  rfl

/-- A free sheaf of finite rank has a section with given coordinates. -/
theorem exists_coord_eq [DecidableEq I] (W : Cᵒᵖ) (a : I → R.obj.obj W) :
    ∃ t : (free (R := R) I).val.obj W, coord t = a := by
  refine ⟨∑ j, (ιFree j).val.app W (a j), funext fun i => ?_⟩
  have h (j : I) := congrArg (fun f : unit R ⟶ unit R => f.val.app W (a j))
    (ιFree_freeCoord (R := R) i j)
  rw [coord, map_sum, Finset.sum_eq_single i]
  · have h := h i
    simp only [if_pos] at h
    exact h
  · intro j _ hj
    have h := h j
    simp only [if_neg hj] at h
    exact h
  · simp

/-- A section of a free sheaf of finite rank is determined by its coordinates. -/
theorem coord_injective [DecidableEq I] (W : Cᵒᵖ) :
    Function.Injective (coord : (free (R := R) I).val.obj W → I → R.obj.obj W) := by
  have key (t : (free (R := R) I).val.obj W) : ∑ i, (ιFree i).val.app W (coord t i) = t := by
    have h := congrArg (fun f : free (R := R) I ⟶ free I => f.val.app W t) sum_freeCoord_ιFree
    simp only [sum_val_app] at h
    exact h
  intro t t' h
  rw [← key t, ← key t', h]

/-- The map of free sheaves given by a matrix of functions. -/
def matrixMap (c : K → I → (unit R).sections) : free (R := R) K ⟶ free I :=
  ∑ i, (unit R).freeHomEquiv.symm (fun k => c k i) ≫ ιFree i

/-- It multiplies the coordinates by the matrix. -/
theorem coord_matrixMap [DecidableEq I] [Fintype K] [DecidableEq K]
    (c : K → I → (unit R).sections) {W : Cᵒᵖ} (t : (free (R := R) K).val.obj W) (i : I) :
    coord ((matrixMap c).val.app W t) i = ∑ k, coord t k * ringEval (c k i) W := by
  have h : matrixMap c ≫ freeCoord i = (unit R).freeHomEquiv.symm (fun k => c k i) := by
    rw [matrixMap, Preadditive.sum_comp, Finset.sum_eq_single i]
    · rw [Category.assoc, ιFree_freeCoord, if_pos rfl, Category.comp_id]
    · intro j _ hj
      rw [Category.assoc, ιFree_freeCoord, if_neg hj, comp_zero]
    · simp
  exact (congrArg (fun f : free (R := R) K ⟶ unit R => f.val.app W t) h).trans
    (freeHomEquiv_symm_val_app _ W t)

/-- Every map to a free sheaf of finite rank from a free sheaf is given by a matrix. -/
theorem exists_matrixMap_eq (f : free (R := R) K ⟶ free I) :
    ∃ c : K → I → (unit R).sections, matrixMap c = f := by
  classical
  refine ⟨fun k i => (unit R).unitHomEquiv (ιFree k ≫ f ≫ freeCoord i), ?_⟩
  refine Cofan.IsColimit.hom_ext (isColimitFreeCofan K) _ _ fun k => ?_
  change ιFree k ≫ matrixMap _ = ιFree k ≫ f
  have h := congrArg (fun g => (ιFree k ≫ f) ≫ g) (sum_freeCoord_ιFree (R := R) (I := I))
  simp only [Category.comp_id, Preadditive.comp_sum] at h
  rw [← h, matrixMap, Preadditive.comp_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Category.assoc, ← unitHomEquiv_symm_freeHomEquiv_apply, Equiv.apply_symm_apply,
    Equiv.symm_apply_apply, Category.assoc, Category.assoc, Category.assoc]

variable [Fintype K] (s : I → M.sections) (c : K → I → (unit R).sections)

/-- The rows of a matrix are relations between sections exactly when the maps compose to zero. -/
theorem matrixMap_comp_eq_zero_iff : matrixMap c ≫ M.freeHomEquiv.symm s = 0 ↔
    ∀ k W, ∑ i, ringEval (c k i) W • PresheafOfModules.sections.eval (s i) W = 0 := by
  classical
  have key (W : Cᵒᵖ) (t : (free (R := R) K).val.obj W) :
      (matrixMap c ≫ M.freeHomEquiv.symm s).val.app W t = ∑ k, coord t k •
        ∑ i, ringEval (c k i) W • PresheafOfModules.sections.eval (s i) W := by
    refine (freeHomEquiv_symm_val_app s W ((matrixMap c).val.app W t)).trans ?_
    simp only [coord_matrixMap, Finset.sum_smul, Finset.smul_sum, mul_smul]
    rw [Finset.sum_comm]
  constructor
  · intro h k W
    obtain ⟨t, ht⟩ := exists_coord_eq (R := R) W (Pi.single k 1 : K → R.obj.obj W)
    have h1 := key W t
    rw [h, ht, Finset.sum_eq_single k (fun j _ hj => by rw [Pi.single_eq_of_ne hj, zero_smul])
      (by simp), Pi.single_eq_same, one_smul] at h1
    exact h1.symm
  · intro h
    ext W t
    refine (key W t).trans ?_
    simp only [h, smul_zero, Finset.sum_const_zero]
    rfl

/-- The rows of a matrix generate the kernel exactly when every relation is locally a combination
of them. -/
theorem epi_kernel_lift_iff (H : matrixMap c ≫ M.freeHomEquiv.symm s = 0) :
    Epi (kernel.lift (M.freeHomEquiv.symm s) (matrixMap c) H) ↔
      ∀ (W : C) (a : I → R.obj.obj (op W)),
        ∑ i, a i • PresheafOfModules.sections.eval (s i) (op W) = 0 → ∃ T ∈ J W,
          ∀ ⦃V : C⦄ (h : V ⟶ W), T h → ∃ b : K → R.obj.obj (op V),
            ∀ i, ∑ k, b k * ringEval (c k i) (op V) = R.obj.map h.op (a i) := by
  classical
  let f := M.freeHomEquiv.symm s
  have hlift (V : C) (u : (free (R := R) K).val.obj (op V)) :
      (kernel.ι f).val.app (op V) ((kernel.lift f (matrixMap c) H).val.app (op V) u) =
        (matrixMap c).val.app (op V) u :=
    congrArg (fun g : free (R := R) K ⟶ free I => g.val.app (op V) u) (kernel.lift_ι f _ H)
  have hnat {V W : C} (h : V ⟶ W) (z : (kernel f).val.obj (op W)) :
      (kernel.ι f).val.app (op V) (restr h z) = restr h ((kernel.ι f).val.app (op W) z) :=
    PresheafOfModules.naturality_apply (kernel.ι f).val h.op z
  rw [epi_iff_forall_exists]
  constructor
  · intro hE W a ha
    obtain ⟨t, ht⟩ := exists_coord_eq (R := R) (op W) a
    obtain ⟨z, hz⟩ := exists_kernel_ι_eq f (t := t) (by
      rw [freeHomEquiv_symm_val_app, ht, ha])
    obtain ⟨T, hT, h⟩ := hE W z
    refine ⟨T, hT, fun V g hg => ?_⟩
    obtain ⟨u, hu⟩ := h g hg
    refine ⟨coord u, fun i => ?_⟩
    have h1 : (matrixMap c).val.app (op V) u = restr g t := by
      rw [← hlift, ← hz, ← hnat]
      exact congrArg _ hu
    rw [← coord_matrixMap, h1, coord_restr, ht]
  · intro hE W z
    have hz : ∑ i, coord ((kernel.ι f).val.app (op W) z) i •
        PresheafOfModules.sections.eval (s i) (op W) = 0 := by
      rw [← freeHomEquiv_symm_val_app]
      exact congrArg (fun g : kernel f ⟶ M => g.val.app (op W) z) (kernel.condition f)
    obtain ⟨T, hT, h⟩ := hE W _ hz
    refine ⟨T, hT, fun V g hg => ?_⟩
    obtain ⟨b, hb⟩ := h g hg
    obtain ⟨u, hu⟩ := exists_coord_eq (R := R) (op V) b
    refine ⟨u, val_app_injective (kernel.ι f) (op V) ?_⟩
    refine (hlift V u).trans (Eq.trans ?_ (hnat g z).symm)
    refine coord_injective (op V) (funext fun i => ?_)
    rw [coord_restr, coord_matrixMap, hu, hb]

end Free

variable {X : C}

/-- Finitely many sections over `X` generate a module over `X`: every section over an object over
`X` is locally a combination of their restrictions. -/
def LocallyGenerate {I : Type*} [Fintype I] (s : I → M.val.obj (op X)) : Prop :=
  ∀ ⦃W : C⦄ (g : W ⟶ X) (m : M.val.obj (op W)), ∃ T ∈ J W, ∀ ⦃V : C⦄ (h : V ⟶ W), T h →
    ∃ a : I → R.obj.obj (op V), ∑ i, a i • restr (h ≫ g) (s i) = restr h m

/-- The rows of a matrix are relations between sections over `X`, and every relation between their
restrictions is locally a combination of the restrictions of these rows. -/
def LocallyPresent {I K : Type*} [Fintype I] [Fintype K] (s : I → M.val.obj (op X))
    (r : K → I → R.obj.obj (op X)) : Prop :=
  (∀ k, ∑ i, r k i • s i = 0) ∧
    ∀ ⦃W : C⦄ (g : W ⟶ X) (a : I → R.obj.obj (op W)), ∑ i, a i • restr g (s i) = 0 →
      ∃ T ∈ J W, ∀ ⦃V : C⦄ (h : V ⟶ W), T h → ∃ b : K → R.obj.obj (op V),
        ∀ i, ∑ k, b k * R.obj.map (h ≫ g).op (r k i) = R.obj.map h.op (a i)

section Finite

variable {I I' K K' : Type*} [Fintype I] [Fintype I'] [Fintype K] [Fintype K']
  {s : I → M.val.obj (op X)} {r : K → I → R.obj.obj (op X)}

/-- Restrictions of generating sections generate. -/
theorem LocallyGenerate.restr (hs : LocallyGenerate s) {Z : C} (f : Z ⟶ X) :
    LocallyGenerate fun i => SheafOfModules.restr f (s i) := by
  intro W g m
  obtain ⟨T, hT, h⟩ := hs (g ≫ f) m
  refine ⟨T, hT, fun V k hk => ?_⟩
  obtain ⟨a, ha⟩ := h k hk
  refine ⟨a, ?_⟩
  simp only [restr_restr, Category.assoc]
  exact ha

/-- Restrictions of generating relations generate. -/
theorem LocallyPresent.restr (hs : LocallyPresent s r) {Z : C} (f : Z ⟶ X) :
    LocallyPresent (fun i => SheafOfModules.restr f (s i)) fun k i => R.obj.map f.op (r k i) := by
  refine ⟨fun k => ?_, fun W g a ha => ?_⟩
  · rw [← restr_sum_smul, hs.1 k, restr_zero]
  · simp only [restr_restr] at ha
    obtain ⟨T, hT, h⟩ := hs.2 (g ≫ f) a ha
    refine ⟨T, hT, fun V k hk => ?_⟩
    obtain ⟨b, hb⟩ := h k hk
    refine ⟨b, fun i => ?_⟩
    rw [← hb i]
    refine Finset.sum_congr rfl fun j _ => congrArg (b j * ·) ?_
    rw [map_map_apply, Category.assoc]

/-- Generating sections may be relabelled. -/
theorem LocallyGenerate.reindex (hs : LocallyGenerate s) (e : I' ≃ I) :
    LocallyGenerate fun i => s (e i) := by
  intro W g m
  obtain ⟨T, hT, h⟩ := hs g m
  refine ⟨T, hT, fun V k hk => ?_⟩
  obtain ⟨a, ha⟩ := h k hk
  exact ⟨fun i => a (e i), (e.sum_comp fun i => a i • SheafOfModules.restr (k ≫ g) (s i)).trans ha⟩

/-- Generating relations may be relabelled. -/
theorem LocallyPresent.reindex (hs : LocallyPresent s r) (e : I' ≃ I) (e' : K' ≃ K) :
    LocallyPresent (fun i => s (e i)) fun k i => r (e' k) (e i) := by
  refine ⟨fun k => (e.sum_comp fun i => r (e' k) i • s i).trans (hs.1 _), fun W g a ha => ?_⟩
  obtain ⟨T, hT, h⟩ := hs.2 g (fun i => a (e.symm i)) (by
    rw [← e.sum_comp]
    simpa using ha)
  refine ⟨T, hT, fun V k hk => ?_⟩
  obtain ⟨b, hb⟩ := h k hk
  refine ⟨fun k => b (e' k), fun i => ?_⟩
  have h' := hb (e i)
  rw [e.symm_apply_apply] at h'
  rw [← h']
  exact e'.sum_comp fun j => b j * R.obj.map (k ≫ g).op (r j (e i))

end Finite

section Over

/-- A section over `X`, as a section of the restriction to `X`. -/
def overSection (m : M.val.obj (op X)) : (M.over X).sections :=
  PresheafOfModules.sectionsMk (fun Y => (M.val.map Y.unop.hom.op m : M.val.obj (op Y.unop.left)))
    fun Y Z f => by
      have h := PresheafOfModules.map_comp_apply M.val Y.unop.hom.op f.unop.left.op m
      rw [← op_comp, Over.w] at h
      exact h.symm

/-- Every section of the restriction to `X` is one over `X`. -/
theorem exists_overSection_eq (s : (M.over X).sections) :
    ∃ m : M.val.obj (op X), overSection m = s :=
  ⟨PresheafOfModules.sections.eval s (op (Over.mk (𝟙 X))),
    PresheafOfModules.sections_ext _ _ fun Y => PresheafOfModules.sections_property s
      (Over.homMk Y.unop.hom : Y.unop ⟶ Over.mk (𝟙 X)).op⟩

/-- A function on `X`, as a section of the structure sheaf over `X`. -/
def overFunction (a : R.obj.obj (op X)) : (unit (R.over X)).sections :=
  overSection (M := unit R) a

variable {I K : Type u} [Fintype I] [Fintype K] (s : I → M.val.obj (op X))
  (r : K → I → R.obj.obj (op X))

/-- Sections over `X` generate the restriction to `X` exactly when they do so locally. -/
theorem epi_over_iff :
    Epi ((M.over X).freeHomEquiv.symm fun i => overSection (s i)) ↔ LocallyGenerate s := by
  classical
  rw [epi_iff_forall_exists]
  constructor
  · intro H W g m
    obtain ⟨T, hT, h⟩ := H (Over.mk g) m
    refine ⟨Sieve.overEquiv _ T, hT, fun V f hf => ?_⟩
    rw [Sieve.overEquiv_iff] at hf
    obtain ⟨t, ht⟩ := h _ hf
    rw [freeHomEquiv_symm_val_app] at ht
    let a : I → (R.over X).obj.obj (op (Over.mk (f ≫ (Over.mk g).hom))) := coord t
    exact ⟨a, ht⟩
  · intro H W m
    obtain ⟨T, hT, h⟩ := H W.hom m
    refine ⟨(Sieve.overEquiv _).symm T, ?_, fun V f hf => ?_⟩
    · change Sieve.overEquiv _ _ ∈ J W.left
      rwa [OrderIso.apply_symm_apply]
    · rw [Sieve.overEquiv_symm_iff] at hf
      obtain ⟨a, ha⟩ := h _ hf
      obtain ⟨t, ht⟩ := exists_coord_eq (R := R.over X) (op V) a
      refine ⟨t, ?_⟩
      rw [freeHomEquiv_symm_val_app, ht]
      rw [Over.w] at ha
      exact ha

/-- Relations over `X` give maps over `X` that compose to zero. -/
theorem matrixMap_over_comp_eq_zero_iff : matrixMap (fun k i => overFunction (r k i)) ≫
    (M.over X).freeHomEquiv.symm (fun i => overSection (s i)) = 0 ↔
      ∀ k, ∑ i, r k i • s i = 0 := by
  rw [matrixMap_comp_eq_zero_iff]
  constructor
  · exact fun h k => (restr_self _).symm.trans ((restr_sum_smul (𝟙 X) _ _).trans
      (h k (op (Over.mk (𝟙 X)))))
  · intro h k Y
    refine (restr_sum_smul Y.unop.hom (r k) s).symm.trans ?_
    rw [h k]
    exact restr_zero _

/-- Relations over `X` generate the kernel over `X` exactly when they do so locally. -/
theorem epi_kernel_lift_over_iff (H : matrixMap (fun k i => overFunction (r k i)) ≫
    (M.over X).freeHomEquiv.symm (fun i => overSection (s i)) = 0) :
    Epi (kernel.lift _ _ H) ↔ LocallyPresent s r := by
  rw [epi_kernel_lift_iff, LocallyPresent, ← matrixMap_over_comp_eq_zero_iff, and_iff_right H]
  constructor
  · intro h W g a ha
    obtain ⟨T, hT, h⟩ := h (Over.mk g) a ha
    refine ⟨Sieve.overEquiv _ T, hT, fun V f hf => ?_⟩
    rw [Sieve.overEquiv_iff] at hf
    exact h _ hf
  · intro h W a ha
    obtain ⟨T, hT, h⟩ := h W.hom a ha
    refine ⟨(Sieve.overEquiv _).symm T, ?_, fun V f hf => ?_⟩
    · change Sieve.overEquiv _ _ ∈ J W.left
      rwa [OrderIso.apply_symm_apply]
    · rw [Sieve.overEquiv_symm_iff] at hf
      obtain ⟨b, hb⟩ := h _ hf
      rw [Over.w] at hb
      exact ⟨b, hb⟩

end Over

/-- A finite presentation over `X` gives finitely many sections and relations over `X`. -/
theorem exists_locallyPresent_of_presentation (P : (M.over X).Presentation) [P.IsFinite] :
    ∃ (n m : ℕ) (s : Fin n → M.val.obj (op X)) (r : Fin m → Fin n → R.obj.obj (op X)),
      LocallyGenerate s ∧ LocallyPresent s r := by
  have : Finite P.generators.I := GeneratingSections.IsFiniteType.finite
  have : Finite P.relations.I := GeneratingSections.IsFiniteType.finite
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin P.generators.I
  obtain ⟨m, ⟨e'⟩⟩ := Finite.exists_equiv_fin P.relations.I
  have := Fintype.ofFinite P.generators.I
  have := Fintype.ofFinite P.relations.I
  choose s hs using fun j => exists_overSection_eq (P.generators.s j)
  obtain ⟨c, hc⟩ := exists_matrixMap_eq (P.relations.π ≫ kernel.ι P.generators.π)
  choose r hr using fun k j => exists_overSection_eq (M := unit R) (c k j)
  have key : ∀ (t : P.generators.I → (M.over X).sections)
      (d : P.relations.I → P.generators.I → (unit (R.over X)).sections), t = P.generators.s →
      d = c → ∃ H : matrixMap d ≫ (M.over X).freeHomEquiv.symm t = 0, Epi (kernel.lift _ _ H) := by
    rintro _ d rfl rfl
    have H : matrixMap d ≫ P.generators.π = 0 := by
      rw [hc, Category.assoc, kernel.condition, comp_zero]
    have h : kernel.lift _ _ H = P.relations.π :=
      (cancel_mono (kernel.ι P.generators.π)).1 ((kernel.lift_ι _ _ H).trans hc)
    exact ⟨H, h ▸ P.relations.epi⟩
  obtain ⟨H, hE⟩ := key (fun j => overSection (s j)) (fun k j => overFunction (r k j)) (funext hs)
    (funext fun k => funext (hr k))
  refine ⟨n, m, _, _, ((epi_over_iff s).1 ?_).reindex e.symm,
    ((epi_kernel_lift_over_iff s r H).1 hE).reindex e.symm e'.symm⟩
  rw [show (fun j => overSection (s j)) = P.generators.s from funext hs]
  exact P.generators.epi

/-- Finitely many sections and relations over `X` give a finite presentation over `X`. -/
theorem exists_presentation_of_locallyPresent {n m : ℕ} {s : Fin n → M.val.obj (op X)}
    {r : Fin m → Fin n → R.obj.obj (op X)} (hs : LocallyGenerate s) (hr : LocallyPresent s r) :
    ∃ P : (M.over X).Presentation, P.IsFinite := by
  have hs := (epi_over_iff _).2 (hs.reindex Equiv.ulift.{u})
  have hr := hr.reindex Equiv.ulift.{u} Equiv.ulift.{u}
  have H := (matrixMap_over_comp_eq_zero_iff _ _).2 hr.1
  have hex := (ShortComplex.mk _ _ H).exact_iff_epi_kernel_lift.2
    ((epi_kernel_lift_over_iff _ _ H).2 hr)
  exact ⟨presentationOfIsCokernelFree _ _ H hex.gIsCokernel,
    ⟨Finite.of_fintype (ULift (Fin n))⟩, ⟨Finite.of_fintype (ULift (Fin m))⟩⟩

/-- **Finite type through sections**: a module is of finite type exactly when locally finitely many
sections generate it. -/
theorem isFiniteType_iff : M.IsFiniteType ↔ ∀ Y : C, ∃ S ∈ J Y, ∀ ⦃Z : C⦄ (f : Z ⟶ Y), S f →
    ∃ (n : ℕ) (s : Fin n → M.val.obj (op Z)), LocallyGenerate s := by
  constructor
  · rintro ⟨σ, hσ⟩ Y
    refine ⟨_, σ.coversTop Y, fun Z f hf => ?_⟩
    obtain ⟨i, ⟨g⟩⟩ := hf
    have := hσ.isFiniteType i
    have : Finite (σ.generators i).I := GeneratingSections.IsFiniteType.finite
    obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin (σ.generators i).I
    have := Fintype.ofFinite (σ.generators i).I
    choose m hm using fun j => exists_overSection_eq ((σ.generators i).s j)
    have h : Epi ((M.over (σ.X i)).freeHomEquiv.symm fun j => overSection (m j)) := by
      simp only [hm]
      exact (σ.generators i).epi
    exact ⟨n, _, (((epi_over_iff m).1 h).reindex e.symm).restr g⟩
  · intro h
    let ι : Type u := {Z : C // ∃ (n : ℕ) (s : Fin n → M.val.obj (op Z)), LocallyGenerate s}
    choose n s hs using fun Z : ι => Z.2
    let σ : LocalGeneratorsData.{u} M :=
      { I := ι
        X := Subtype.val
        coversTop := fun Y => by
          obtain ⟨S, hS, h⟩ := h Y
          exact J.superset_covering (fun Z f hf => ⟨⟨Z, h f hf⟩, ⟨𝟙 Z⟩⟩) hS
        generators := fun Z =>
          { I := ULift.{u} (Fin (n Z))
            s := fun i => overSection (s Z i.down)
            epi := (epi_over_iff _).2 ((hs Z).reindex Equiv.ulift.{u}) } }
    have hσ : σ.IsFiniteType :=
      { isFiniteType := fun Z => ⟨Finite.of_fintype (ULift (Fin (n Z)))⟩ }
    exact { exists_localGeneratorsData := ⟨σ, hσ⟩ }

/-- **Finite presentation through sections**: a module is of finite presentation exactly when
locally finitely many sections generate it and finitely many relations between them generate all
relations. -/
theorem isFinitePresentation_iff : M.IsFinitePresentation ↔ ∀ Y : C, ∃ S ∈ J Y,
    ∀ ⦃Z : C⦄ (f : Z ⟶ Y), S f → ∃ (n m : ℕ) (s : Fin n → M.val.obj (op Z))
      (r : Fin m → Fin n → R.obj.obj (op Z)), LocallyGenerate s ∧ LocallyPresent s r := by
  constructor
  · rintro ⟨σ, hσ⟩ Y
    refine ⟨_, σ.coversTop Y, fun Z f hf => ?_⟩
    obtain ⟨i, ⟨g⟩⟩ := hf
    have := hσ.isFinite_presentation i
    obtain ⟨n, m, s, r, hs, hr⟩ := exists_locallyPresent_of_presentation (σ.presentation i)
    exact ⟨n, m, _, _, hs.restr g, hr.restr g⟩
  · intro h
    let ι : Type u := {Z : C // ∃ P : (M.over Z).Presentation, P.IsFinite}
    choose P hP using fun Z : ι => Z.2
    let σ : QuasicoherentData.{u} (R := R) M :=
      { I := ι
        X := Subtype.val
        coversTop := fun Y => by
          obtain ⟨S, hS, h⟩ := h Y
          refine J.superset_covering (fun Z f hf => ?_) hS
          obtain ⟨n, m, s, r, hs, hr⟩ := h f hf
          exact ⟨⟨Z, exists_presentation_of_locallyPresent hs hr⟩, ⟨𝟙 Z⟩⟩
        presentation := P }
    have hσ : σ.IsFinitePresentation := { isFinite_presentation := hP }
    exact { exists_quasicoherentData := ⟨σ, hσ⟩ }

end SheafOfModules

end
