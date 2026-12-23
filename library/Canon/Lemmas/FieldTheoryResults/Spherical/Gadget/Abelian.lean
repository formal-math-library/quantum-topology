/-
Representations of the gadget quiver form an abelian category.
-/
import Canon.Lemmas.FieldTheoryResults.Spherical.Gadget.Quiver
import Mathlib.CategoryTheory.Abelian.Basic
import Mathlib.CategoryTheory.Limits.Constructions.EpiMono
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.AbelianImages
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels

/-!
# Kernels and cokernels of representations of the gadget

Kernels, cokernels and finite sums of representations are formed vertex by vertex, provided
tensoring with the label `G` preserves finite colimits; so the representations form an abelian
category.

* `FieldTheoryResults.Spherical.Gadget.Rep.single`: the representation with one nonzero vertex.
* `FieldTheoryResults.Spherical.Gadget.Rep.abelian`: the representations form an abelian category.
-/

namespace FieldTheoryResults.Spherical.Gadget.Rep

open CategoryTheory CategoryTheory.Limits MonoidalCategory ZeroObject

universe v u

variable {n : ℕ} {C : Type u} [Category.{v} C] [MonoidalCategory C] [Abelian C]
  [MonoidalPreadditive C] {G : C} {f : Fin n → (G ⊗ G ⟶ G)}

/-- The representation with the object `x` at the vertex `p` and zero elsewhere. -/
noncomputable def single (p : Vert n) (x : C) : Rep G f where
  obj q := if q = p then x else 0
  act _ := 0
  arr _ := 0
  mark _ _ := 0
  rel _ := by simp
  rel' _ := by simp

/-- The representation `single p x` has the object `x` at `p`. -/
theorem single_obj_self (p : Vert n) (x : C) : (single (G := G) (f := f) p x).obj p = x :=
  if_pos rfl

/-- The representation `single p x` vanishes away from `p`. -/
theorem isZero_single_obj {p q : Vert n} (h : q ≠ p) (x : C) :
    IsZero ((single (G := G) (f := f) p x).obj q) :=
  (isZero_zero C).of_iso (eqToIso (if_neg h))

/-- The labelled arrows of `single p x` act by zero. -/
@[simp]
theorem single_act (p : Vert n) (x : C) (e : GArrow n) :
    (single (G := G) (f := f) p x).act e = 0 :=
  rfl

/-- The unlabelled arrows of `single p x` act by zero. -/
@[simp]
theorem single_arr (p : Vert n) (x : C) (e : Arrow n) :
    (single (G := G) (f := f) p x).arr e = 0 :=
  rfl

/-- The arrows of `single p x` to the further vertex act by zero. -/
@[simp]
theorem single_mark (p : Vert n) (x : C) (u : Node n) (j : Fin u.weight) :
    (single (G := G) (f := f) p x).mark u j = 0 :=
  rfl

/-- A representation vanishing at every vertex is a zero object. -/
theorem isZero_of_obj {X : Rep G f} (h : ∀ p, IsZero (X.obj p)) : IsZero X := by
  rw [IsZero.iff_id_eq_zero]
  exact hom_ext fun p => (h p).eq_of_src _ _

/-- There is a zero representation. -/
instance : HasZeroObject (Rep G f) :=
  ⟨⟨{ obj := fun _ => 0
      act := fun _ => 0
      arr := fun _ => 0
      mark := fun _ _ => 0
      rel := fun _ => by simp
      rel' := fun _ => by simp }, isZero_of_obj fun _ => isZero_zero C⟩⟩

section Sum

/-- The sum of two representations. -/
@[reducible]
noncomputable def sum (X Y : Rep G f) : Rep G f where
  obj p := X.obj p ⊞ Y.obj p
  act e := G ◁ biprod.fst ≫ X.act e ≫ biprod.inl + G ◁ biprod.snd ≫ Y.act e ≫ biprod.inr
  arr e := biprod.map (X.arr e) (Y.arr e)
  mark u j := biprod.map (X.mark u j) (Y.mark u j)
  rel i := by
    apply biprod.hom_ext
    · simp only [Preadditive.add_comp, Preadditive.comp_add, Category.assoc, biprod.inl_fst,
        biprod.inr_fst, biprod.map_fst, comp_zero, add_zero, Category.comp_id,
        ← MonoidalCategory.whiskerLeft_comp_assoc, biprod.inl_fst_assoc,
        biprod.inr_fst_assoc, zero_comp]
      rw [MonoidalCategory.whiskerLeft_comp_assoc, X.rel i, associator_inv_naturality_right_assoc,
        whisker_exchange_assoc]
    · simp only [Preadditive.add_comp, Preadditive.comp_add, Category.assoc, biprod.inl_snd,
        biprod.inr_snd, biprod.map_snd, comp_zero, zero_add, Category.comp_id,
        ← MonoidalCategory.whiskerLeft_comp_assoc, biprod.inl_snd_assoc,
        biprod.inr_snd_assoc, zero_comp]
      rw [MonoidalCategory.whiskerLeft_comp_assoc, Y.rel i, associator_inv_naturality_right_assoc,
        whisker_exchange_assoc]
  rel' i := by
    apply biprod.hom_ext
    · simp only [Preadditive.add_comp, Preadditive.comp_add, Category.assoc, biprod.inl_fst,
        biprod.inr_fst, biprod.map_fst, comp_zero, add_zero, Category.comp_id,
        ← MonoidalCategory.whiskerLeft_comp_assoc, biprod.inl_fst_assoc,
        biprod.inr_fst_assoc, zero_comp]
      rw [MonoidalCategory.whiskerLeft_comp_assoc, X.rel' i]
    · simp only [Preadditive.add_comp, Preadditive.comp_add, Category.assoc, biprod.inl_snd,
        biprod.inr_snd, biprod.map_snd, comp_zero, zero_add, Category.comp_id,
        ← MonoidalCategory.whiskerLeft_comp_assoc, biprod.inl_snd_assoc,
        biprod.inr_snd_assoc, zero_comp]
      rw [MonoidalCategory.whiskerLeft_comp_assoc, Y.rel' i]

/-- Sums of two representations exist. -/
instance : HasBinaryBiproducts (Rep G f) where
  has_binary_biproduct X Y := by
    refine ⟨⟨⟨{ pt := sum X Y
                fst := { app := fun p => biprod.fst, comm_act := ?_, comm_arr := ?_,
                         comm_mark := ?_ }
                snd := { app := fun p => biprod.snd, comm_act := ?_, comm_arr := ?_,
                         comm_mark := ?_ }
                inl := { app := fun p => biprod.inl, comm_act := ?_, comm_arr := ?_,
                         comm_mark := ?_ }
                inr := { app := fun p => biprod.inr, comm_act := ?_, comm_arr := ?_,
                         comm_mark := ?_ }
                inl_fst := hom_ext fun p => biprod.inl_fst
                inl_snd := hom_ext fun p => biprod.inl_snd
                inr_fst := hom_ext fun p => biprod.inr_fst
                inr_snd := hom_ext fun p => biprod.inr_snd },
      isBinaryBilimitOfTotal _ (hom_ext fun p => biprod.total)⟩⟩⟩
    all_goals intros; simp only [sum]
    all_goals
      simp [← MonoidalCategory.whiskerLeft_comp_assoc]

/-- Finite sums of representations exist. -/
instance : HasFiniteProducts (Rep G f) :=
  hasFiniteProducts_of_has_binary_and_terminal

end Sum

section Kernel

variable {X Y : Rep G f} (φ : X ⟶ Y)

/-- The kernel of a morphism, vertex by vertex. -/
@[reducible]
noncomputable def kernelRep : Rep G f where
  obj p := kernel (φ.app p)
  act e := kernel.lift _ (G ◁ kernel.ι _ ≫ X.act e) (by
    rw [Category.assoc, ← φ.comm_act, ← MonoidalCategory.whiskerLeft_comp_assoc,
      kernel.condition]
    simp)
  arr e := kernel.map _ _ (X.arr e) (Y.arr e) (φ.comm_arr e)
  mark u j := kernel.map _ _ (X.mark u j) (Y.mark u j) (φ.comm_mark u j)
  rel i := by
    rw [← cancel_mono (kernel.ι _)]
    simp only [Category.assoc, kernel.lift_ι, kernel.lift_ι_assoc,
      ← MonoidalCategory.whiskerLeft_comp_assoc]
    rw [MonoidalCategory.whiskerLeft_comp_assoc, X.rel i,
      associator_inv_naturality_right_assoc, whisker_exchange_assoc]
  rel' i := by
    rw [← cancel_mono (kernel.ι _)]
    simp only [Category.assoc, kernel.lift_ι, kernel.lift_ι_assoc,
      ← MonoidalCategory.whiskerLeft_comp_assoc]
    rw [MonoidalCategory.whiskerLeft_comp_assoc, X.rel' i]

/-- The inclusion of the kernel. -/
noncomputable def kernelι : kernelRep φ ⟶ X where
  app p := kernel.ι (φ.app p)
  comm_act e := by simp [kernelRep]
  comm_arr e := by simp [kernelRep]
  comm_mark u j := by simp [kernelRep]

/-- The kernel fork, vertex by vertex. -/
noncomputable def kernelForkIsLimit :
    IsLimit (KernelFork.ofι (kernelι φ) (hom_ext fun p => kernel.condition (φ.app p) :
      kernelι φ ≫ φ = 0)) :=
  KernelFork.IsLimit.ofι _ _
    (fun {Z} g hg =>
      { app := fun p => kernel.lift _ (g.app p)
          (by simpa using congrArg (fun t => Hom.app t p) hg)
        comm_act := fun e => by
          rw [← cancel_mono (kernel.ι _)]
          simp [kernelRep, ← MonoidalCategory.whiskerLeft_comp_assoc]
        comm_arr := fun e => by
          rw [← cancel_mono (kernel.ι _)]
          simp [kernelRep]
        comm_mark := fun u j => by
          rw [← cancel_mono (kernel.ι _)]
          simp [kernelRep] })
    (fun g hg => hom_ext fun p => kernel.lift_ι _ _ _)
    (fun g hg m hm => hom_ext fun p => by
      rw [← cancel_mono (kernel.ι (φ.app p))]
      simpa [kernelι] using congrArg (fun t => Hom.app t p) hm)

/-- Kernels exist. -/
instance : HasKernels (Rep G f) :=
  ⟨fun φ => ⟨⟨⟨_, kernelForkIsLimit φ⟩⟩⟩⟩

/-- Evaluation preserves kernels. -/
instance (p : Vert n) : PreservesLimit (parallelPair φ 0) (ev p : Rep G f ⥤ C) :=
  preservesLimit_of_preserves_limit_cone (kernelForkIsLimit φ)
    ((KernelFork.isLimitMapConeEquiv _ (ev p)).symm (kernelIsKernel (φ.app p)))

/-- A monomorphism of representations is one at every vertex. -/
theorem mono_app [Mono φ] (p : Vert n) : Mono (φ.app p) := by
  refine Preadditive.mono_of_kernel_zero ?_
  have h : kernelι φ = 0 := (cancel_mono φ).1 (by
    rw [zero_comp]
    exact hom_ext fun q => kernel.condition (φ.app q))
  exact congrArg (fun t => Hom.app t p) h

end Kernel

section Cokernel

variable [PreservesFiniteColimits (tensorLeft G)] {X Y : Rep G f} (φ : X ⟶ Y)

/-- Tensoring the cokernel projection with the label gives an epimorphism. -/
instance (p : Vert n) : Epi (G ◁ cokernel.π (φ.app p)) :=
  (inferInstance : Epi ((tensorLeft G).map (cokernel.π (φ.app p))))

/-- Maps out of the tensor product of the label and a cokernel. -/
noncomputable def whiskerDesc {p : Vert n} {W : C} (h : G ⊗ Y.obj p ⟶ W)
    (w : G ◁ φ.app p ≫ h = 0) : G ⊗ cokernel (φ.app p) ⟶ W :=
  (isColimitOfHasCokernelOfPreservesColimit (tensorLeft G) (φ.app p)).desc
    (CokernelCofork.ofπ h w)

/-- The defining property of a map out of the tensor product with a cokernel. -/
@[reassoc (attr := simp)]
theorem whiskerLeft_π_whiskerDesc {p : Vert n} {W : C} (h : G ⊗ Y.obj p ⟶ W)
    (w : G ◁ φ.app p ≫ h = 0) : G ◁ cokernel.π (φ.app p) ≫ whiskerDesc φ h w = h :=
  (isColimitOfHasCokernelOfPreservesColimit (tensorLeft G) (φ.app p)).fac _
    WalkingParallelPair.one

/-- The cokernel of a morphism, vertex by vertex. -/
@[reducible]
noncomputable def cokernelRep : Rep G f where
  obj p := cokernel (φ.app p)
  act e := whiskerDesc φ (Y.act e ≫ cokernel.π _) (by
    rw [φ.comm_act_assoc, cokernel.condition, comp_zero])
  arr e := cokernel.map _ _ (X.arr e) (Y.arr e) (φ.comm_arr e)
  mark u j := cokernel.map _ _ (X.mark u j) (Y.mark u j) (φ.comm_mark u j)
  rel i := by
    have : Epi (G ◁ G ◁ cokernel.π (φ.app (.node (.s : Node n)))) :=
      (tensorLeft G).map_epi (G ◁ cokernel.π (φ.app (.node .s)))
    rw [← cancel_epi (G ◁ G ◁ cokernel.π (φ.app (.node (.s : Node n))))]
    rw [← MonoidalCategory.whiskerLeft_comp_assoc, whiskerLeft_π_whiskerDesc,
      MonoidalCategory.whiskerLeft_comp_assoc, whiskerLeft_π_whiskerDesc,
      associator_inv_naturality_right_assoc, whisker_exchange_assoc,
      whiskerLeft_π_whiskerDesc_assoc, Category.assoc, cokernel.π_desc]
    simp only [← Category.assoc]
    rw [show (G ◁ Y.act .uc ≫ Y.act (.a i)) = _ from Y.rel i]
    simp only [Category.assoc]
  rel' i := by
    rw [← cancel_epi (G ◁ cokernel.π (φ.app (.node (.s' : Node n))))]
    rw [← MonoidalCategory.whiskerLeft_comp_assoc, cokernel.π_desc,
      MonoidalCategory.whiskerLeft_comp_assoc, whiskerLeft_π_whiskerDesc,
      whiskerLeft_π_whiskerDesc_assoc, Category.assoc, cokernel.π_desc, reassoc_of% Y.rel' i]

/-- The projection to the cokernel. -/
noncomputable def cokernelπ : Y ⟶ cokernelRep φ where
  app p := cokernel.π (φ.app p)
  comm_act e := by simp [cokernelRep]
  comm_arr e := by simp [cokernelRep]
  comm_mark u j := by simp [cokernelRep]

/-- The cokernel cofork, vertex by vertex. -/
noncomputable def cokernelCoforkIsColimit :
    IsColimit (CokernelCofork.ofπ (cokernelπ φ) (hom_ext fun p => cokernel.condition (φ.app p) :
      φ ≫ cokernelπ φ = 0)) :=
  CokernelCofork.IsColimit.ofπ _ _
    (fun {Z} g hg =>
      { app := fun p => cokernel.desc _ (g.app p)
          (by simpa using congrArg (fun t => Hom.app t p) hg)
        comm_act := fun e => by
          rw [← cancel_epi (G ◁ cokernel.π (φ.app (.node e.src)))]
          simp [cokernelRep, ← MonoidalCategory.whiskerLeft_comp_assoc]
        comm_arr := fun e => by
          rw [← cancel_epi (cokernel.π (φ.app (.node e.src)))]
          simp [cokernelRep]
        comm_mark := fun u j => by
          rw [← cancel_epi (cokernel.π (φ.app (.node u)))]
          simp [cokernelRep] })
    (fun g hg => hom_ext fun p => cokernel.π_desc _ _ _)
    (fun g hg m hm => hom_ext fun p => by
      rw [← cancel_epi (cokernel.π (φ.app p))]
      simpa [cokernelπ] using congrArg (fun t => Hom.app t p) hm)

/-- Cokernels exist. -/
instance : HasCokernels (Rep G f) :=
  ⟨fun φ => ⟨⟨⟨_, cokernelCoforkIsColimit φ⟩⟩⟩⟩

/-- Evaluation preserves cokernels. -/
instance (p : Vert n) : PreservesColimit (parallelPair φ 0) (ev p : Rep G f ⥤ C) :=
  preservesColimit_of_preserves_colimit_cocone (cokernelCoforkIsColimit φ)
    ((CokernelCofork.isColimitMapCoconeEquiv _ (ev p)).symm (cokernelIsCokernel (φ.app p)))

/-- An epimorphism of representations is one at every vertex. -/
theorem epi_app [Epi φ] (p : Vert n) : Epi (φ.app p) := by
  refine Preadditive.epi_of_cokernel_zero ?_
  have h : cokernelπ φ = 0 := (cancel_epi φ).1 (by
    rw [comp_zero]
    exact hom_ext fun q => cokernel.condition (φ.app q))
  exact congrArg (fun t => Hom.app t p) h

/-- The representations of the gadget form an abelian category, on their preadditive
structure. -/
@[reducible]
noncomputable def abelian : Abelian (Rep G f) :=
  haveI : ∀ {X Y : Rep G f} (φ : X ⟶ Y), IsIso (Abelian.coimageImageComparison φ) :=
    fun φ => isIso_of_app _ fun p =>
      ((MorphismProperty.isomorphisms C).arrow_mk_iso_iff
        (Abelian.PreservesCoimageImageComparison.iso (ev p) φ)).2
        (inferInstance : IsIso (Abelian.coimageImageComparison ((ev p).map φ)))
  Abelian.ofCoimageImageComparisonIsIso

end Cokernel

end FieldTheoryResults.Spherical.Gadget.Rep
