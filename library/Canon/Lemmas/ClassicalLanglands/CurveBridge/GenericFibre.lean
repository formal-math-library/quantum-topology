/-
The generic fibre of a sheaf of modules with frames on an integral scheme.
-/
import Canon.Lemmas.ClassicalLanglands.CurveBridge.LocalFrame
import Mathlib.Algebra.Category.ModuleCat.Stalk
import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.LinearAlgebra.Basis.Basic

/-!
# The generic fibre and the stalks in it

On an integral scheme `X` a module `M` that has frames around every point embeds in its stalk at
the generic point, a vector space over the function field, and the sections over a non-empty open
are the vectors lying in the stalk at each of its points.

## Main definitions

* `CurveBridge.GenericFibre M`, `CurveBridge.toFibre`, `CurveBridge.stalkSubgroup`.

## Main results

* `CurveBridge.toFibre_injective`, `CurveBridge.exists_toFibre_eq`.
* `CurveBridge.IsFrame.fibreBasis`, `CurveBridge.IsFrame.mem_stalkSubgroup_iff`.
-/

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite

noncomputable section

namespace ClassicalLanglands.CurveBridge

/-- The stalk of a presheaf of modules is a module over the stalk of the rings. -/
abbrev stalkModule {T : TopCat.{u}} {R : T.Presheaf CommRingCat.{u}}
    (M : _root_.PresheafOfModules.{u} (R ⋙ forget₂ CommRingCat RingCat)) (x : T) :
    Module ↑(R.stalk x) ↑(TopCat.Presheaf.stalk M.presheaf x) :=
  inferInstance

variable {X : Scheme.{u}} [AlgebraicGeometry.IsIntegral X]

/-- The generic point lies in every non-empty open subset. -/
theorem genericPoint_mem (U : X.Opens) [h : Nonempty U] : genericPoint X ∈ U :=
  ((genericPoint_spec X).mem_open_set_iff U.isOpen).mpr (by simpa using h)

/-- The stalk of a module at the generic point. -/
def GenericFibre (M : X.Modules) : Type u :=
  ↑(M.presheaf.stalk (genericPoint X))

instance (M : X.Modules) : AddCommGroup (GenericFibre M) :=
  inferInstanceAs (AddCommGroup ↑(M.presheaf.stalk (genericPoint X)))

instance (M : X.Modules) : Module X.functionField (GenericFibre M) :=
  stalkModule (R := X.presheaf) M.val (genericPoint X)

variable (M : X.Modules)

/-- A section over a non-empty open, in the generic fibre. -/
def toFibre (U : X.Opens) [Nonempty U] : Γ(M, U) →+ GenericFibre M :=
  (M.presheaf.germ U (genericPoint X) (genericPoint_mem U)).hom

variable {M}

/-- Sections and functions act compatibly in the generic fibre. -/
theorem toFibre_smul {U : X.Opens} [Nonempty U] (a : Γ(X, U)) (s : Γ(M, U)) :
    toFibre M U (a • s) = X.germToFunctionField U a • toFibre M U s :=
  PresheafOfModules.germ_smul (R := X.presheaf) M.val (genericPoint X) U (genericPoint_mem U) a s

/-- Restriction does not change the vector in the generic fibre. -/
theorem toFibre_res {U V : X.Opens} [Nonempty U] [Nonempty V] (h : V ≤ U) (s : Γ(M, U)) :
    toFibre M V (M.presheaf.map (homOfLE h).op s) = toFibre M U s :=
  TopCat.Presheaf.germ_res_apply M.presheaf (homOfLE h) _ (genericPoint_mem V) s

variable (M)

/-- The vectors of the generic fibre which come from a neighbourhood of a point. -/
def stalkSubgroup (x : X) : AddSubgroup (GenericFibre M) :=
  (M.presheaf.stalkSpecializes (genericPoint_specializes x)).hom.range

variable {M}

/-- A vector lies in the stalk at a point when it is a section near the point. -/
theorem mem_stalkSubgroup {x : X} {v : GenericFibre M} :
    v ∈ stalkSubgroup M x ↔
      ∃ (U : X.Opens) (hx : x ∈ U) (s : Γ(M, U)),
        haveI : Nonempty U := ⟨⟨x, hx⟩⟩
        toFibre M U s = v := by
  constructor
  · rintro ⟨t, rfl⟩
    obtain ⟨U, hx, s, rfl⟩ := TopCat.Presheaf.exists_germ_eq M.presheaf t
    exact ⟨U, hx, s, (TopCat.Presheaf.germ_stalkSpecializes_apply M.presheaf hx _ s).symm⟩
  · rintro ⟨U, hx, s, rfl⟩
    exact ⟨M.presheaf.germ U x hx s,
      TopCat.Presheaf.germ_stalkSpecializes_apply M.presheaf hx (genericPoint_specializes x) s⟩

/-- A section gives a vector in the stalks at the points of its open. -/
theorem toFibre_mem_stalkSubgroup {U : X.Opens} [Nonempty U] (s : Γ(M, U)) {x : X} (hx : x ∈ U) :
    toFibre M U s ∈ stalkSubgroup M x :=
  mem_stalkSubgroup.mpr ⟨U, hx, s, rfl⟩

/-- Every vector is a section over some non-empty open. -/
theorem exists_toFibre_eq_of_fibre (v : GenericFibre M) :
    ∃ (U : X.Opens) (hU : genericPoint X ∈ U) (s : Γ(M, U)),
      haveI : Nonempty U := ⟨⟨_, hU⟩⟩
      toFibre M U s = v := by
  obtain ⟨U, hU, s, rfl⟩ := TopCat.Presheaf.exists_germ_eq M.presheaf (x := genericPoint X) v
  exact ⟨U, hU, s, rfl⟩

namespace IsFrame

variable {ι : Type*} [Fintype ι] {U : X.Opens} [Nonempty U] {e : ι → Γ(M, U)}

omit [Fintype ι] in
/-- The image of a combination in the generic fibre. -/
theorem toFibre_frameMap [Fintype ι] {V : X.Opens} [Nonempty V] (h : V ≤ U) (a : ι → Γ(X, V)) :
    toFibre M V (frameMap M e h a) = ∑ i, X.germToFunctionField V (a i) • toFibre M U (e i) := by
  simp only [frameMap, map_sum, toFibre_smul, toFibre_res]

/-- The members of a frame are linearly independent in the generic fibre. -/
theorem linearIndependent_toFibre (he : IsFrame M e) :
    LinearIndependent X.functionField fun i ↦ toFibre M U (e i) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  choose W hW a ha using fun i ↦ X.presheaf.exists_germ_eq (x := genericPoint X) (c i)
  obtain ⟨V, hV, hVU, hVW⟩ : ∃ V : X.Opens, genericPoint X ∈ V ∧ V ≤ U ∧ ∀ i, V ≤ W i :=
    ⟨U ⊓ Finset.univ.inf W, ⟨genericPoint_mem U, by
      simp only [Opens.coe_finset_inf, Finset.inf_set_eq_iInter, Set.mem_iInter]
      exact fun j _ ↦ hW j⟩, inf_le_left,
      fun i ↦ inf_le_right.trans (Finset.inf_le (Finset.mem_univ i))⟩
  have : Nonempty V := ⟨⟨_, hV⟩⟩
  let b : ι → Γ(X, V) := fun i ↦ X.presheaf.map (homOfLE (hVW i)).op (a i)
  have hb (i : ι) : X.germToFunctionField V (b i) = c i := by
    rw [← ha i]
    exact TopCat.Presheaf.germ_res_apply _ _ _ _ _
  have h0 : toFibre M V (frameMap M e hVU b) = toFibre M V 0 := by
    rw [toFibre_frameMap, map_zero]
    simpa only [hb] using hc
  obtain ⟨T, hT, i₁, i₂, heq⟩ :=
    TopCat.Presheaf.germ_eq M.presheaf _ (genericPoint_mem V) (genericPoint_mem V) _ _ h0
  have : Nonempty T := ⟨⟨_, hT⟩⟩
  rw [Subsingleton.elim i₂ i₁, map_zero] at heq
  have hzero : (fun j ↦ X.presheaf.map i₁.op (b j)) = 0 := by
    refine (he T (i₁.le.trans hVU)).1 ?_
    simp only [frameMap, Pi.zero_apply, zero_smul, Finset.sum_const_zero]
    rw [← heq]
    simp only [frameMap, map_sum, Scheme.Modules.map_smul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp]
    rfl
  rw [← hb i, ← TopCat.Presheaf.germ_res_apply X.presheaf i₁ _ hT (b i)]
  exact (congrArg (X.presheaf.germ T (genericPoint X) hT) (congrFun hzero i)).trans (map_zero _)

/-- The vectors from opens inside the frame's open are combinations of the frame. -/
theorem exists_eq_sum (he : IsFrame M e) {V : X.Opens} [Nonempty V] (h : V ≤ U) (s : Γ(M, V)) :
    ∃ a : ι → Γ(X, V),
      toFibre M V s = ∑ i, X.germToFunctionField V (a i) • toFibre M U (e i) := by
  obtain ⟨a, ha⟩ := (he V h).2 s
  exact ⟨a, by rw [← ha, toFibre_frameMap]⟩

/-- The frame spans the generic fibre. -/
theorem span_toFibre_eq_top (he : IsFrame M e) :
    Submodule.span X.functionField (Set.range fun i ↦ toFibre M U (e i)) = ⊤ := by
  refine eq_top_iff.mpr fun v _ ↦ ?_
  obtain ⟨W, hW, s, rfl⟩ := exists_toFibre_eq_of_fibre v
  have : Nonempty W := ⟨⟨_, hW⟩⟩
  have : Nonempty (W ⊓ U : X.Opens) := ⟨⟨_, hW, genericPoint_mem U⟩⟩
  obtain ⟨a, ha⟩ := he.exists_eq_sum inf_le_right
    (M.presheaf.map (homOfLE (inf_le_left : W ⊓ U ≤ W)).op s)
  rw [← toFibre_res (inf_le_left : W ⊓ U ≤ W) s, ha]
  exact Submodule.sum_mem _ fun i _ ↦
    Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))

/-- The basis of the generic fibre given by a frame. -/
def fibreBasis (he : IsFrame M e) : Module.Basis ι X.functionField (GenericFibre M) :=
  Module.Basis.mk he.linearIndependent_toFibre he.span_toFibre_eq_top.ge

/-- The vectors of the basis of a frame. -/
@[simp]
theorem fibreBasis_apply (he : IsFrame M e) (i : ι) : he.fibreBasis i = toFibre M U (e i) := by
  simp [fibreBasis]

/-- The stalk at a point in the generic fibre: the vectors with coordinates in the local ring. -/
theorem mem_stalkSubgroup_iff (he : IsFrame M e) {x : X} (hx : x ∈ U) {v : GenericFibre M} :
    v ∈ stalkSubgroup M x ↔ ∀ i, he.fibreBasis.repr v i ∈
      (algebraMap (X.presheaf.stalk x) X.functionField).range := by
  classical
  constructor
  · intro hv i
    obtain ⟨W, hW, s, rfl⟩ := mem_stalkSubgroup.mp hv
    have : Nonempty W := ⟨⟨_, hW⟩⟩
    have : Nonempty (W ⊓ U : X.Opens) := ⟨⟨x, hW, hx⟩⟩
    obtain ⟨a, ha⟩ := he.exists_eq_sum inf_le_right
      (M.presheaf.map (homOfLE (inf_le_left : W ⊓ U ≤ W)).op s)
    rw [toFibre_res] at ha
    have hrepr : he.fibreBasis.repr (toFibre M W s) i =
        X.germToFunctionField (W ⊓ U) (a i) := by
      rw [ha]
      simp only [← he.fibreBasis_apply, map_sum, map_smul, Module.Basis.repr_self,
        Finsupp.smul_single, smul_eq_mul, mul_one, Finsupp.coe_finsetSum, Finset.sum_apply,
        Finsupp.single_apply, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    exact ⟨X.presheaf.germ (W ⊓ U) x ⟨hW, hx⟩ (a i),
      (Scheme.algebraMap_germ_eq_germToFunctionField X _ (a i)).trans hrepr.symm⟩
  · intro hv
    rw [← he.fibreBasis.sum_repr v]
    refine sum_mem fun i _ ↦ ?_
    obtain ⟨t, ht⟩ := hv i
    obtain ⟨W, hW, a, rfl⟩ := X.presheaf.exists_germ_eq t
    have : Nonempty (W ⊓ U : X.Opens) := ⟨⟨x, hW, hx⟩⟩
    have : Nonempty W := ⟨⟨_, hW⟩⟩
    rw [← ht, Scheme.algebraMap_germ_eq_germToFunctionField X hW a, he.fibreBasis_apply,
      ← toFibre_res (inf_le_right : W ⊓ U ≤ U),
      ← TopCat.Presheaf.germ_res_apply X.presheaf (homOfLE (inf_le_left : W ⊓ U ≤ W)) _
        (genericPoint_mem (W ⊓ U)) a]
    refine (toFibre_smul (M := M) (U := W ⊓ U)
      (X.presheaf.map (homOfLE (inf_le_left : W ⊓ U ≤ W)).op a)
      (M.presheaf.map (homOfLE (inf_le_right : W ⊓ U ≤ U)).op (e i))) ▸ ?_
    exact toFibre_mem_stalkSubgroup (M := M) (U := W ⊓ U) _ ⟨hW, hx⟩

end IsFrame

/-- A module with frames around every point. -/
def HasFrames (M : X.Modules) : Prop :=
  ∀ x : X, ∃ (U : X.Opens) (_ : x ∈ U) (n : ℕ) (e : Fin n → Γ(M, U)), IsFrame M e

omit [AlgebraicGeometry.IsIntegral X] in
/-- A vector bundle has frames around every point. -/
theorem hasFrames_of_isVectorBundle {M : X.Modules} (hM : M.IsVectorBundle) : HasFrames M :=
  exists_frame_of_isVectorBundle hM

/-- A section of a module with frames is determined by its vector in the generic fibre. -/
theorem toFibre_injective (hM : HasFrames M) (V : X.Opens) [Nonempty V] :
    Function.Injective (toFibre M V) := by
  rw [injective_iff_map_eq_zero]
  intro s hs
  refine TopCat.Presheaf.section_ext ⟨M.presheaf, M.isSheaf⟩ V s 0 fun x hx ↦ ?_
  obtain ⟨U, hxU, n, e, he⟩ := hM x
  have : Nonempty U := ⟨⟨x, hxU⟩⟩
  have : Nonempty (V ⊓ U : X.Opens) := ⟨⟨x, hx, hxU⟩⟩
  have hle : V ⊓ U ≤ U := inf_le_right
  obtain ⟨a, ha⟩ := (he (V ⊓ U) hle).2 (M.presheaf.map (homOfLE (inf_le_left : V ⊓ U ≤ V)).op s)
  have h0 : toFibre M (V ⊓ U) (frameMap M e hle a) = 0 := by rw [ha, toFibre_res, hs]
  rw [IsFrame.toFibre_frameMap] at h0
  have ha0 : a = 0 := funext fun i ↦ X.germToFunctionField_injective (V ⊓ U)
    ((Fintype.linearIndependent_iff.mp he.linearIndependent_toFibre _ h0 i).trans
      (map_zero _).symm)
  rw [ha0, show frameMap M e hle (0 : Fin n → Γ(X, V ⊓ U)) = 0 by simp [frameMap]] at ha
  change M.presheaf.germ V x hx s = M.presheaf.germ V x hx 0
  rw [← TopCat.Presheaf.germ_res_apply M.presheaf (homOfLE (inf_le_left : V ⊓ U ≤ V)) x ⟨hx, hxU⟩ s,
    ← ha, map_zero, map_zero]

/-- A vector lying in the stalk at every point of a non-empty open is a section over it. -/
theorem exists_toFibre_eq (hM : HasFrames M) (V : X.Opens) [Nonempty V] {v : GenericFibre M}
    (hv : ∀ x ∈ V, v ∈ stalkSubgroup M x) : ∃ s : Γ(M, V), toFibre M V s = v := by
  choose W hW s hs using fun x : V ↦ mem_stalkSubgroup.mp (hv x.1 x.2)
  let T : V → X.Opens := fun x ↦ W x ⊓ V
  have hT (x : V) : x.1 ∈ T x := ⟨hW x, x.2⟩
  have hcover : V ≤ iSup T := fun x hx ↦ Opens.mem_iSup.mpr ⟨⟨x, hx⟩, hT ⟨x, hx⟩⟩
  let F : TopCat.Sheaf Ab X := ⟨M.presheaf, M.isSheaf⟩
  obtain ⟨t, ht, -⟩ := F.existsUnique_gluing' T V (fun x ↦ homOfLE inf_le_right) hcover
    (fun x ↦ M.presheaf.map (homOfLE inf_le_left).op (s x)) (fun x y ↦ by
      have : Nonempty (T x ⊓ T y : X.Opens) :=
        ⟨⟨genericPoint X, ⟨((genericPoint_spec X).mem_open_set_iff (W x).isOpen).mpr
            ⟨x.1, trivial, hW x⟩, genericPoint_mem V⟩,
          ((genericPoint_spec X).mem_open_set_iff (W y).isOpen).mpr ⟨y.1, trivial, hW y⟩,
            genericPoint_mem V⟩⟩
      have : Nonempty (W x) := ⟨⟨_, hW x⟩⟩
      have : Nonempty (W y) := ⟨⟨_, hW y⟩⟩
      have : Nonempty (T x) := ⟨⟨_, hT x⟩⟩
      have : Nonempty (T y) := ⟨⟨_, hT y⟩⟩
      apply toFibre_injective hM (T x ⊓ T y)
      exact ((toFibre_res _ _).trans ((toFibre_res _ _).trans (hs x))).trans
        ((toFibre_res _ _).trans ((toFibre_res _ _).trans (hs y))).symm)
  obtain ⟨x⟩ := ‹Nonempty V›
  have : Nonempty (T x) := ⟨⟨_, hT x⟩⟩
  have : Nonempty (W x) := ⟨⟨_, hW x⟩⟩
  exact ⟨t, (toFibre_res (inf_le_right : T x ≤ V) t).symm.trans
    ((congrArg (toFibre M (T x)) (ht x)).trans ((toFibre_res _ _).trans (hs x)))⟩

end ClassicalLanglands.CurveBridge
