import Canon.Lemmas.ClassicalLanglands.DerivedTensor.StalkTor
import Mathlib.CategoryTheory.Abelian.Exact
import Mathlib.LinearAlgebra.DFinsupp

/-!
# Modules without higher Tor at a stalk

A module has no higher Tor with the stalk of a bimodule if it is projective, if tensoring with
the stalk keeps injections, or if it is a sum of copies of one without higher Tor.

## Main results

* `ClassicalLanglands.RelativeBimodule.IsTorAcyclicAt.of_projective`
* `ClassicalLanglands.RelativeBimodule.isTorAcyclicAt_of_injective`
* `ClassicalLanglands.RelativeBimodule.IsTorAcyclicAt.finsupp`
-/

noncomputable section

open CategoryTheory Limits TopologicalSpace Opposite

universe u

namespace ModuleCat

variable (A : Type u) [Ring A] (ι : Type u)

/-- `N ↦ ι →₀ N`. -/
def finsuppFunctor : ModuleCat.{u} A ⥤ ModuleCat.{u} A where
  obj N := ModuleCat.of A (ι →₀ N)
  map g := ModuleCat.ofHom (Finsupp.mapRange.linearMap g.hom)
  map_id N := ModuleCat.hom_ext (LinearMap.ext fun c => Finsupp.ext fun _ => rfl)
  map_comp g g' := ModuleCat.hom_ext (LinearMap.ext fun c => Finsupp.ext fun _ => rfl)

instance : (finsuppFunctor A ι).Additive where
  map_add := ModuleCat.hom_ext (LinearMap.ext fun c => Finsupp.ext fun _ => rfl)

theorem exact_mapRange {M N P : Type*} [AddCommGroup M] [AddCommGroup N] [AddCommGroup P]
    (g : M →+ N) (g' : N →+ P) (h : Function.Exact g g') :
    Function.Exact (Finsupp.mapRange.addMonoidHom (ι := ι) g)
      (Finsupp.mapRange.addMonoidHom (ι := ι) g') := by
  classical
  refine fun c => ⟨fun hc => ?_, ?_⟩
  · choose m hm using fun i => (h (c i)).1 (DFunLike.congr_fun hc i)
    refine ⟨Finsupp.onFinset c.support (fun i => if c i = 0 then 0 else m i) fun i hi =>
      Finsupp.mem_support_iff.2 fun h0 => hi (if_pos h0), Finsupp.ext fun i => ?_⟩
    rw [Finsupp.mapRange.addMonoidHom_apply, Finsupp.mapRange_apply, Finsupp.onFinset_apply]
    split_ifs with h0
    · rw [map_zero, h0]
    · exact hm i
  · rintro ⟨d, rfl⟩
    exact Finsupp.ext fun i => h.apply_apply_eq_zero (d i)

theorem preservesHomology_finsuppFunctor : (finsuppFunctor A ι).PreservesHomology :=
  Functor.preservesHomology_of_map_exact _ fun C hC =>
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).2
      (exact_mapRange ι C.f.hom.toAddMonoidHom C.g.hom.toAddMonoidHom
        ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1 hC))

theorem projective_finsuppFunctor_obj (N : ModuleCat.{u} A) [Projective N] :
    Projective ((finsuppFunctor A ι).obj N) := by
  classical
  have : Module.Projective A N := (IsProjective.iff_projective N).2 ‹_›
  exact (IsProjective.iff_projective _).1
    (Module.Projective.of_equiv (finsuppLequivDFinsupp A).symm)

/-- `N ↦ ι →₀ N` on abelian groups. -/
def abFinsuppFunctor : AddCommGrpCat.{u} ⥤ AddCommGrpCat.{u} where
  obj N := AddCommGrpCat.of (ι →₀ N)
  map g := AddCommGrpCat.ofHom (Finsupp.mapRange.addMonoidHom g.hom)
  map_id N := AddCommGrpCat.hom_ext (AddMonoidHom.ext fun c => Finsupp.ext fun _ => rfl)
  map_comp g g' := AddCommGrpCat.hom_ext (AddMonoidHom.ext fun c => Finsupp.ext fun _ => rfl)

instance : (abFinsuppFunctor ι).Additive where
  map_add := AddCommGrpCat.hom_ext (AddMonoidHom.ext fun c => Finsupp.ext fun _ => rfl)

theorem preservesHomology_abFinsuppFunctor : (abFinsuppFunctor ι).PreservesHomology :=
  Functor.preservesHomology_of_map_exact _ fun C hC =>
    (ShortComplex.ab_exact_iff_function_exact _).2
      (exact_mapRange ι C.f.hom C.g.hom ((ShortComplex.ab_exact_iff_function_exact _).1 hC))

end ModuleCat

namespace ClassicalLanglands.RelativeBimodule

open DerivedTensor (ringStalk)

variable {X Y : TopCat.{u}} {f : X ⟶ Y}
  {S : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
  {R : Sheaf (Opens.grothendieckTopology Y) RingCat.{u}}
  (T : RelativeBimodule f S.obj R.obj) {x : X}

variable {T} in
theorem IsTorAcyclicAt.of_iso {N N' : ModuleCat.{u} (ringStalk R.obj (f x))} (e : N ≅ N')
    (h : T.IsTorAcyclicAt x N) : T.IsTorAcyclicAt x N' :=
  fun n => (h n).of_iso (((T.stalkTensor x).leftDerived (n + 1)).mapIso e.symm)

theorem IsTorAcyclicAt.of_projective (N : ModuleCat.{u} (ringStalk R.obj (f x))) [Projective N] :
    T.IsTorAcyclicAt x N :=
  fun n => (T.stalkTensor x).isZero_leftDerived_obj_projective_succ n N

/-- If tensoring with the stalk keeps injections, that is if the stalk is flat from the right,
no module has higher Tor with it. -/
theorem isTorAcyclicAt_of_injective
    (h : ∀ {N N' : ModuleCat.{u} (ringStalk R.obj (f x))} (g : N ⟶ N'),
      Function.Injective g.hom → Function.Injective ((T.stalkTensor x).map g).hom)
    (N : ModuleCat.{u} (ringStalk R.obj (f x))) : T.IsTorAcyclicAt x N := fun n => by
  have : (T.stalkTensor x).PreservesMonomorphisms := ⟨fun g hg =>
    (AddCommGrpCat.mono_iff_injective _).2 (h g ((ModuleCat.mono_iff_injective g).1 hg))⟩
  have := Functor.preservesHomology_of_preservesMonos_and_cokernels (T.stalkTensor x)
  let P := projectiveResolution N
  refine IsZero.of_iso ?_ (P.isoLeftDerivedObj (T.stalkTensor x) (n + 1))
  refine (HomologicalComplex.exactAt_iff_isZero_homology _ _).1 ?_
  exact ShortComplex.Exact.map (P.complex_exactAt_succ n) (T.stalkTensor x)

section Finsupp

open TensorProduct

variable (x) (ι : Type u)

/-- `t ⊗ c ↦ (i ↦ t ⊗ c i)`. -/
def stalkTensorToFinsupp (N : ModuleCat.{u} (ringStalk R.obj (f x))) :
    T.StalkTensorObj x (ι →₀ N) →+ (ι →₀ T.StalkTensorObj x N) :=
  T.stalkTensorLift
    (AddMonoidHom.mk' (fun t => Finsupp.mapRange.addMonoidHom (T.stalkTmul t))
      fun t t' => AddMonoidHom.ext fun c => Finsupp.ext fun i =>
        DFunLike.congr_fun (map_add T.stalkTmul t t') (c i))
    fun t r c => Finsupp.ext fun i => T.stalkTmul_smul t r (c i)

/-- The inclusion of the summands, tensored. -/
def stalkTensorOfFinsupp (N : ModuleCat.{u} (ringStalk R.obj (f x))) :
    (ι →₀ T.StalkTensorObj x N) →+ T.StalkTensorObj x (ι →₀ N) :=
  Finsupp.liftAddHom fun i => ((T.stalkTensor x).map
    (ModuleCat.ofHom (Finsupp.lsingle i : N →ₗ[ringStalk R.obj (f x)] ι →₀ N))).hom

theorem stalkTensorOfFinsupp_single (N : ModuleCat.{u} (ringStalk R.obj (f x))) (i : ι)
    (t : T.RightStalk x) (m : N) :
    T.stalkTensorOfFinsupp x ι N (Finsupp.single i (T.stalkTmul t m)) =
      T.stalkTmul t (Finsupp.single i m) := by
  refine (Finsupp.liftAddHom_apply_single _ i (T.stalkTmul t m)).trans ?_
  rfl

theorem stalkTensorToFinsupp_tmul (N : ModuleCat.{u} (ringStalk R.obj (f x)))
    (t : T.RightStalk x) (c : ι →₀ N) :
    T.stalkTensorToFinsupp x ι N (T.stalkTmul t c) =
      Finsupp.mapRange.addMonoidHom (T.stalkTmul t) c :=
  rfl

theorem stalkTensorOfFinsupp_toFinsupp (N : ModuleCat.{u} (ringStalk R.obj (f x)))
    (t : T.RightStalk x) (c : ι →₀ N) :
    T.stalkTensorOfFinsupp x ι N (T.stalkTensorToFinsupp x ι N (T.stalkTmul t c)) =
      T.stalkTmul t c := by
  refine DFunLike.congr_fun (Finsupp.addHom_ext
    (f := (T.stalkTensorOfFinsupp x ι N).comp
      ((T.stalkTensorToFinsupp x ι N).comp (T.stalkTmul (N := ι →₀ N) t)))
    (g := T.stalkTmul (N := ι →₀ N) t) fun i m => ?_) c
  refine (congrArg (T.stalkTensorOfFinsupp x ι N)
    ((T.stalkTensorToFinsupp_tmul x ι N t _).trans ?_)).trans
      (T.stalkTensorOfFinsupp_single x ι N i t m)
  exact Finsupp.mapRange_single (hf := map_zero (T.stalkTmul t))

theorem stalkTensorToFinsupp_ofFinsupp_single (N : ModuleCat.{u} (ringStalk R.obj (f x))) (i : ι)
    (t : T.RightStalk x) (m : N) :
    T.stalkTensorToFinsupp x ι N
        (T.stalkTensorOfFinsupp x ι N (Finsupp.single i (T.stalkTmul t m))) =
      Finsupp.single i (T.stalkTmul t m) :=
  (congrArg (T.stalkTensorToFinsupp x ι N) (T.stalkTensorOfFinsupp_single x ι N i t m)).trans
    ((T.stalkTensorToFinsupp_tmul x ι N t _).trans
      (Finsupp.mapRange_single (hf := map_zero (T.stalkTmul t))))

/-- Tensoring with the stalk commutes with sums of copies, for one module. -/
def stalkTensorFinsuppEquiv (N : ModuleCat.{u} (ringStalk R.obj (f x))) :
    T.StalkTensorObj x (ι →₀ N) ≃+ (ι →₀ T.StalkTensorObj x N) :=
  AddMonoidHom.toAddEquiv (T.stalkTensorToFinsupp x ι N) (T.stalkTensorOfFinsupp x ι N)
    (T.stalkTensor_ext fun t c => T.stalkTensorOfFinsupp_toFinsupp x ι N t c)
    (Finsupp.addHom_ext' fun i => T.stalkTensor_ext fun t m =>
      T.stalkTensorToFinsupp_ofFinsupp_single x ι N i t m)

/-- Tensoring with the stalk commutes with sums of copies. -/
def stalkTensorFinsuppIso :
    ModuleCat.finsuppFunctor (ringStalk R.obj (f x)) ι ⋙ T.stalkTensor x ≅
      T.stalkTensor x ⋙ ModuleCat.abFinsuppFunctor ι :=
  NatIso.ofComponents (fun N => (T.stalkTensorFinsuppEquiv x ι N).toAddCommGrpIso)
    fun {N N'} g => AddCommGrpCat.hom_ext (T.stalkTensor_ext fun t c => Finsupp.ext fun i => rfl)

variable {T x} in
/-- Sums of copies of a module without higher Tor have none. -/
theorem IsTorAcyclicAt.finsupp {N : ModuleCat.{u} (ringStalk R.obj (f x))}
    (h : T.IsTorAcyclicAt x N) :
    T.IsTorAcyclicAt x ((ModuleCat.finsuppFunctor (ringStalk R.obj (f x)) ι).obj N) := fun n => by
  have := ModuleCat.preservesHomology_finsuppFunctor (ringStalk R.obj (f x)) ι
  have := ModuleCat.preservesHomology_abFinsuppFunctor.{u} ι
  let F := ModuleCat.finsuppFunctor (ringStalk R.obj (f x)) ι
  let P := projectiveResolution N
  let Q : ProjectiveResolution (F.obj N) :=
    { complex := (F.mapHomologicalComplex _).obj P.complex
      projective := fun m => ModuleCat.projective_finsuppFunctor_obj _ ι (P.complex.X m)
      π := (F.mapHomologicalComplex _).map P.π ≫
        (HomologicalComplex.singleMapHomologicalComplex F (ComplexShape.down ℕ) 0).hom.app N }
  refine IsZero.of_iso ?_ (Q.isoLeftDerivedObj (T.stalkTensor x) (n + 1))
  refine (HomologicalComplex.exactAt_iff_isZero_homology _ _).1 ?_
  refine ShortComplex.exact_of_iso
    ((P.complex.sc (n + 1)).mapNatIso (T.stalkTensorFinsuppIso x ι)).symm ?_
  exact ShortComplex.Exact.map ((HomologicalComplex.exactAt_iff_isZero_homology _ _).2
    ((h n).of_iso (P.isoLeftDerivedObj (T.stalkTensor x) (n + 1)).symm))
      (ModuleCat.abFinsuppFunctor ι)

end Finsupp

end ClassicalLanglands.RelativeBimodule
