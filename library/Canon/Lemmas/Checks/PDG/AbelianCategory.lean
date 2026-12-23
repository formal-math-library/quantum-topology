/-
The category of p-DG modules is abelian.
-/
import Canon.Lemmas.PDG.Derived.Kernel
import Canon.Lemmas.PDG.Derived.Sums
import Mathlib.CategoryTheory.Abelian.Basic
import Mathlib.LinearAlgebra.Isomorphisms

/-!
# The category of p-DG modules is abelian

Kernels and cokernels of a morphism of p-DG modules are those of the module map, as it has degree
zero and commutes with the differentials. So the p-DG modules over a p-DG algebra form an abelian
category with arbitrary coproducts, in which the monomorphisms are the injective and the
epimorphisms the surjective morphisms.

## Main definitions

* `Checks.ModuleHom.coker f`: the cokernel of a morphism of p-DG modules.
* `Checks.ModuleHom.abelian A`: the p-DG modules over `A` form an abelian category.

## Main results

* `Checks.ModuleHom.hasCoproducts`: they have arbitrary coproducts.
* `Checks.ModuleHom.mono_iff_injective`, `Checks.ModuleHom.epi_iff_surjective`: monomorphisms and
  epimorphisms.
-/

noncomputable section

open CategoryTheory Limits PDG

namespace Checks.ModuleHom

universe u

variable {k : Type u} [CommRing k] {p : ℕ} {δ : ℤ} {A : Alg k p δ} {M N L : Mod A}

/-- A vector of degree `i` that is in the image up to vectors of other degrees is the image of a
vector of degree `i`. -/
theorem exists_map_eq (f : M ⟶ N) {i : ℤ} {m : M.carrier} {n n' : N.carrier}
    (hn : n ∈ N.grading i) (hn' : n' ∈ ⨆ (j) (_ : j ≠ i), N.grading j)
    (h : f.toLinearMap m = n + n') : ∃ a ∈ M.grading i, f.toLinearMap a = n := by
  have hM := (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).1 M.isInternal
  have hN := (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).1 N.isInternal
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1
    (((iSup_split_single M.grading i).symm.trans hM.2).symm ▸ Submodule.mem_top (x := m))
  have hb' : f.toLinearMap b ∈ ⨆ (j) (_ : j ≠ i), N.grading j := by
    have hle : (⨆ (j) (_ : j ≠ i), M.grading j) ≤
        (⨆ (j) (_ : j ≠ i), N.grading j).comap (Mod.Hom.base f) :=
      iSup₂_le fun j hj x hx =>
        le_iSup₂ (f := fun j (_ : j ≠ i) => N.grading j) j hj (f.map_mem j x hx)
    exact hle hb
  refine ⟨a, ha, sub_eq_zero.1 (Submodule.disjoint_def.1 (hN.1 i) _
    (sub_mem (f.map_mem i a ha) hn) ?_)⟩
  rw [map_add] at h
  rw [show f.toLinearMap a - n = n' - f.toLinearMap b by
    rw [sub_eq_sub_iff_add_eq_add, h, add_comm]]
  exact sub_mem hn' hb'

/-- The projection to the quotient by the image of a morphism. -/
def proj (f : M ⟶ N) : N.carrier →ₗ[k] N.carrier ⧸ LinearMap.range f.toLinearMap :=
  (LinearMap.range f.toLinearMap).mkQ.restrictScalars k

/-- The projection kills exactly the image. -/
theorem proj_eq_zero_iff {f : M ⟶ N} {n : N.carrier} :
    proj f n = 0 ↔ ∃ m, f.toLinearMap m = n :=
  Submodule.Quotient.mk_eq_zero (LinearMap.range f.toLinearMap)

/-- The projection is surjective. -/
theorem proj_surjective (f : M ⟶ N) : Function.Surjective (proj f) :=
  Submodule.mkQ_surjective (LinearMap.range f.toLinearMap)

/-- The differential of the quotient by the image. -/
def quotientD (f : M ⟶ N) : Module.End k (N.carrier ⧸ LinearMap.range f.toLinearMap) :=
  (Submodule.Quotient.restrictScalarsEquiv k (LinearMap.range f.toLinearMap)).toLinearMap ∘ₗ
    Submodule.mapQ _ _ N.d (by
      rintro _ ⟨m, rfl⟩
      exact ⟨M.d m, f.map_d m⟩) ∘ₗ
    (Submodule.Quotient.restrictScalarsEquiv k (LinearMap.range f.toLinearMap)).symm.toLinearMap

/-- The iterated differential of the quotient is induced by that of the module. -/
theorem quotientD_pow_proj (f : M ⟶ N) (j : ℕ) (n : N.carrier) :
    (quotientD f ^ j) (proj f n) = proj f ((N.d ^ j) n) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [pow_succ', pow_succ', Module.End.mul_apply, ih]; rfl

/-- The cokernel of a morphism of p-DG modules: the quotient by the image. -/
def coker (f : M ⟶ N) : Mod A where
  carrier := N.carrier ⧸ LinearMap.range f.toLinearMap
  grading i := (N.grading i).map (proj f)
  d := quotientD f
  isInternal := by
    refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
      (fun i => Submodule.disjoint_def.2 ?_) ?_
    · rintro _ ⟨n, hn, rfl⟩ hx
      simp only [← Submodule.map_iSup] at hx
      obtain ⟨n', hn', h⟩ := hx
      obtain ⟨m, hm⟩ := proj_eq_zero_iff.1 (show proj f (n - n') = 0 by rw [map_sub, h, sub_self])
      obtain ⟨a, -, ha⟩ := exists_map_eq f (m := m) hn (neg_mem hn') (by rw [hm, sub_eq_add_neg])
      exact proj_eq_zero_iff.2 ⟨a, ha⟩
    · rw [← Submodule.map_iSup,
        ((DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).1 N.isInternal).2,
        Submodule.map_top]
      exact LinearMap.range_eq_top.2 (proj_surjective f)
  smul_mem := by
    rintro i j a _ ha ⟨n, hn, rfl⟩
    exact ⟨a • n, N.smul_mem ha hn, rfl⟩
  map_mem := by
    rintro i _ ⟨n, hn, rfl⟩
    exact ⟨N.d n, N.map_mem i n hn, rfl⟩
  leibniz a x := by
    obtain ⟨n, rfl⟩ := proj_surjective f x
    exact congrArg (proj f) (N.leibniz a n)
  pow_eq_zero := by
    refine LinearMap.ext fun x => ?_
    obtain ⟨n, rfl⟩ := proj_surjective f x
    rw [quotientD_pow_proj, N.pow_eq_zero]
    exact map_zero (proj f)

/-- The projection to the cokernel. -/
def cokerπ (f : M ⟶ N) : N ⟶ coker f where
  toLinearMap := (LinearMap.range f.toLinearMap).mkQ
  map_mem _ n hn := ⟨n, hn, rfl⟩
  map_d _ := rfl

/-- A morphism that kills the image of `f` factors through the cokernel of `f`. -/
def cokerDesc (f : M ⟶ N) (g : N ⟶ L) (h : f ≫ g = 0) : coker f ⟶ L where
  toLinearMap := (LinearMap.range f.toLinearMap).liftQ g.toLinearMap (by
    rintro _ ⟨m, rfl⟩
    exact congrArg (fun q : M ⟶ L => q.toLinearMap m) h)
  map_mem := by
    rintro i _ ⟨n, hn, rfl⟩
    exact g.map_mem i n hn
  map_d x := by
    obtain ⟨n, rfl⟩ := proj_surjective f x
    exact g.map_d n

instance : HasKernels (Mod A) where
  has_limit f := ⟨⟨⟨_, KernelFork.IsLimit.ofι (Mod.kerι f)
    (Mod.hom_ext fun x => x.2) (Mod.kerLift f) (fun _ _ => rfl) fun _ _ _ hm =>
      Mod.hom_ext fun l => Subtype.ext (congrArg (fun q => q.toLinearMap l) hm)⟩⟩⟩

/-- A morphism followed by the projection to its cokernel is zero. -/
theorem comp_cokerπ (f : M ⟶ N) : f ≫ cokerπ f = 0 :=
  Mod.hom_ext fun m => proj_eq_zero_iff.2 ⟨m, rfl⟩

instance : HasCokernels (Mod A) where
  has_colimit f := ⟨⟨⟨_, CokernelCofork.IsColimit.ofπ (cokerπ f) (comp_cokerπ f)
    (cokerDesc f) (fun _ _ => rfl) fun _ _ _ hm => Mod.hom_ext fun x => by
      obtain ⟨n, rfl⟩ := proj_surjective f x
      exact congrArg (fun q => q.toLinearMap n) hm⟩⟩⟩

open scoped Classical in
/-- The p-DG modules over a p-DG algebra have arbitrary coproducts, the direct sums. -/
theorem hasCoproducts (A : Alg k p δ) : HasCoproducts.{u} (Mod A) :=
  hasCoproducts_of_colimit_cofans (fun Y => Cofan.mk (Mod.sum Y) (Mod.sumι Y)) fun _ =>
    Cofan.IsColimit.mk _ (fun c => Mod.sumDesc c.inj) (fun _ i => Mod.sumι_desc _ i)
      fun c _ hm => Mod.Hom.ext (DirectSum.linearMap_ext _ fun i => LinearMap.ext fun y =>
        (congrArg (fun q => q.toLinearMap y) (hm i)).trans
          (congrArg (fun q => q.toLinearMap y) (Mod.sumι_desc c.inj i)).symm)

/-- The monomorphisms of p-DG modules are the injective morphisms. -/
theorem mono_iff_injective (f : M ⟶ N) : Mono f ↔ Function.Injective f.toLinearMap := by
  refine ⟨fun h => (injective_iff_map_eq_zero _).2 fun m hm => ?_, fun h => ⟨fun g g' hg =>
    Mod.hom_ext fun l => h (congrArg (fun q => q.toLinearMap l) hg)⟩⟩
  have : Mod.kerι f = 0 := (cancel_mono f).1 (Mod.hom_ext fun x =>
    x.2.trans (map_zero f.toLinearMap).symm)
  exact congrArg (fun q : Mod.ker f ⟶ M => q.toLinearMap ⟨m, hm⟩) this

/-- The epimorphisms of p-DG modules are the surjective morphisms. -/
theorem epi_iff_surjective (f : M ⟶ N) : Epi f ↔ Function.Surjective f.toLinearMap := by
  refine ⟨fun h n => ?_, fun h => ⟨fun g g' hg => Mod.hom_ext fun n => ?_⟩⟩
  · have : cokerπ f = 0 := (cancel_epi f).1 ((comp_cokerπ f).trans comp_zero.symm)
    exact proj_eq_zero_iff.1 (congrArg (fun q => q.toLinearMap n) this)
  · obtain ⟨m, rfl⟩ := h n
    exact congrArg (fun q => q.toLinearMap m) hg

/-- An injective morphism is the kernel of the projection to its cokernel. -/
theorem normalMono (f : M ⟶ N) (hf : Function.Injective f.toLinearMap) :
    Nonempty (NormalMono f) := by
  let e := LinearEquiv.ofInjective f.toLinearMap hf
  have hr : ∀ {L : Mod A} (g : L ⟶ N), g ≫ cokerπ f = 0 → ∀ l,
      g.toLinearMap l ∈ LinearMap.range f.toLinearMap := fun g hg l =>
    proj_eq_zero_iff.1 (congrArg (fun q => q.toLinearMap l) hg)
  have he : ∀ x, f.toLinearMap (e.symm x) = x := fun x =>
    congrArg Subtype.val (e.apply_symm_apply x)
  refine ⟨⟨_, cokerπ f, comp_cokerπ f, KernelFork.IsLimit.ofι f _ (fun {L} g hg =>
    { toLinearMap := e.symm.toLinearMap ∘ₗ g.toLinearMap.codRestrict _ (hr g hg)
      map_mem := fun i l hl => ?_
      map_d := fun l => hf ?_ }) (fun g hg => Mod.hom_ext fun l => he _) fun g hg m hm =>
        Mod.hom_ext fun l => hf ((congrArg (fun q => q.toLinearMap l) hm).trans
          (he ⟨g.toLinearMap l, hr g hg l⟩).symm)⟩⟩
  · obtain ⟨a, ha, h⟩ := exists_map_eq f (m := e.symm ⟨g.toLinearMap l, hr g hg l⟩)
      (g.map_mem i l hl) (zero_mem _) ((he _).trans (add_zero _).symm)
    have := hf (h.trans (he ⟨g.toLinearMap l, hr g hg l⟩).symm)
    exact this ▸ ha
  · refine (he _).trans ((g.map_d l).trans ?_)
    rw [f.map_d]
    exact congrArg N.d (he ⟨g.toLinearMap l, hr g hg l⟩).symm

/-- A surjective morphism is the cokernel of the inclusion of its kernel. -/
theorem normalEpi (f : M ⟶ N) (hf : Function.Surjective f.toLinearMap) :
    Nonempty (NormalEpi f) := by
  let e := f.toLinearMap.quotKerEquivOfSurjective hf
  have hr : ∀ {L : Mod A} (g : M ⟶ L), Mod.kerι f ≫ g = 0 →
      LinearMap.ker f.toLinearMap ≤ LinearMap.ker g.toLinearMap := fun g hg m hm =>
    congrArg (fun q : Mod.ker f ⟶ _ => q.toLinearMap ⟨m, hm⟩) hg
  have he : ∀ m, e.symm (f.toLinearMap m) = Submodule.Quotient.mk m := fun m =>
    (LinearEquiv.symm_apply_eq e).2 rfl
  have hd : ∀ {L : Mod A} (g : M ⟶ L) (hg) (m : M.carrier),
      ((LinearMap.ker f.toLinearMap).liftQ g.toLinearMap (hr g hg) ∘ₗ e.symm.toLinearMap)
        (f.toLinearMap m) = g.toLinearMap m := fun g hg m => congrArg _ (he m)
  refine ⟨⟨_, Mod.kerι f, Mod.hom_ext fun x => x.2, CokernelCofork.IsColimit.ofπ f _
    (fun {L} g hg =>
      { toLinearMap := (LinearMap.ker f.toLinearMap).liftQ g.toLinearMap (hr g hg) ∘ₗ
          e.symm.toLinearMap
        map_mem := fun i n hn => ?_
        map_d := fun n => ?_ }) (fun g hg => Mod.hom_ext (hd g hg)) fun g hg q hq =>
          Mod.hom_ext fun n => ?_⟩⟩
  · obtain ⟨m, hm⟩ := hf n
    obtain ⟨a, ha, rfl⟩ := exists_map_eq f hn (zero_mem _) (hm.trans (add_zero _).symm)
    rw [hd g hg]
    exact g.map_mem i a ha
  · obtain ⟨m, rfl⟩ := hf n
    rw [← f.map_d, hd g hg, hd g hg, g.map_d]
  · obtain ⟨m, rfl⟩ := hf n
    exact (congrArg (fun q => q.toLinearMap m) hq).trans (hd g hg m).symm

/-- The p-DG modules over a p-DG algebra form an abelian category. -/
instance abelian (A : Alg k p δ) : Abelian (Mod A) :=
  have := hasCoproducts A
  have : HasFiniteCoproducts (Mod A) := hasFiniteCoproducts_of_hasCoproducts _
  have : HasFiniteBiproducts (Mod A) := HasFiniteBiproducts.of_hasFiniteCoproducts
  { normalMonoOfMono := fun f hf => normalMono f ((mono_iff_injective f).1 hf)
    normalEpiOfEpi := fun f hf => normalEpi f ((epi_iff_surjective f).1 hf) }

end Checks.ModuleHom
