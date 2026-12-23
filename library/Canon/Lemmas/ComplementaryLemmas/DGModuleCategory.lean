import Canon.CategoryTheory.Linear.DGSymmetricMonoidal
import Canon.DerivedGeometry.DG.HomComplex
import Canon.Lemmas.DerivedGeometry.DGModule.Basic

/-!
# The dg category of dg modules

The dg modules over a dg algebra `A` are the objects of a differential graded category: a morphism
is a finite sum of homogeneous maps, with the differential of the complex of maps.

## Main definitions

* `ComplementaryLemmas.DGModules A`: the dg modules over `A`, as the objects of a dg category.
-/

universe u v

open CategoryTheory DerivedGeometry

noncomputable section

namespace ComplementaryLemmas

variable {k : Type v} [CommRing k] {A : DGAlgCat.{u} k}

namespace DGModules

/-- The sign `x ↦ (-1)^|x| x` of a dg module. -/
def sign (M : DGModule A) : M.carrier →+ M.carrier :=
  letI := M.isInternal.chooseDecomposition
  (DirectSum.toAddMonoid fun n => (n.negOnePow : ℤ) • (M.deg n).subtype).comp
    (DirectSum.decomposeAddEquiv M.deg).toAddMonoidHom

theorem sign_of_mem (M : DGModule A) {n : ℤ} {x : M.carrier} (hx : x ∈ M.deg n) :
    sign M x = (n.negOnePow : ℤ) • x := by
  let := M.isInternal.chooseDecomposition
  lift x to M.deg n using hx
  simp [sign]

/-- The scalars act on a dg module through the algebra. -/
@[reducible] def groundModule (M : DGModule A) : Module k M.carrier :=
  Module.compHom M.carrier (algebraMap k A.carrier)

attribute [local instance] groundModule

theorem smul_eq (M : DGModule A) (c : k) (x : M.carrier) : c • x = algebraMap k A.carrier c • x :=
  rfl

theorem smul_mem (M : DGModule A) (c : k) {n : ℤ} {x : M.carrier} (hx : x ∈ M.deg n) :
    c • x ∈ M.deg n := by
  have := M.smul_mem (SetLike.algebraMap_mem_graded A.deg c) hx
  rwa [zero_add] at this

theorem d_algebraMap (c : k) : A.d (algebraMap k A.carrier c) = 0 := by
  have h : A.d 1 = 0 := by
    simpa using A.d_mul (1 : A.carrier) (SetLike.one_mem_graded A.deg)
  rw [Algebra.algebraMap_eq_smul_one, map_smul, h, smul_zero]

theorem d_smul (M : DGModule A) (c : k) (x : M.carrier) : M.d (c • x) = c • M.d x := by
  rw [smul_eq, M.d_smul x (SetLike.algebraMap_mem_graded A.deg c), d_algebraMap, zero_smul,
    zero_add, Int.negOnePow_zero, Units.val_one, one_smul, smul_eq]

theorem smul_smul_comm (M : DGModule A) (c : k) (a : A.carrier) (x : M.carrier) :
    c • a • x = a • c • x := by
  rw [smul_eq, smul_eq, smul_smul, smul_smul, Algebra.commutes]

/-- The maps of degree `n`, as a submodule. -/
def homSub (M N : DGModule A) (n : ℤ) : Submodule k (M.carrier →+ N.carrier) :=
  { DGModule.gradedHom M N n with
    smul_mem' := fun c f hf => ⟨fun hx => smul_mem N c (hf.1 hx), fun {e a} ha x => by
      simp only [AddMonoidHom.smul_apply, hf.2 ha x]
      rw [smul_comm c, smul_smul_comm]⟩ }

/-- The morphisms of dg modules of all degrees: the finite sums of homogeneous maps. -/
def hom (M N : DGModule A) : Submodule k (M.carrier →+ N.carrier) := ⨆ n, homSub M N n

theorem comp_mem {M N P : DGModule A} {m n : ℤ} {f : M.carrier →+ N.carrier}
    {g : N.carrier →+ P.carrier} (hf : f ∈ homSub M N m) (hg : g ∈ homSub N P n) :
    g.comp f ∈ homSub M P (m + n) := by
  refine ⟨fun {l x} hx => ?_, fun {e a} ha x => ?_⟩
  · have := hg.1 (hf.1 hx)
    rwa [add_assoc] at this
  · rw [AddMonoidHom.comp_apply, hf.2 ha, map_zsmul, hg.2 ha, smul_smul, ← Units.val_mul,
      ← Int.negOnePow_add, ← add_mul]
    rfl

theorem comp_mem_hom {M N P : DGModule A} {f : M.carrier →+ N.carrier}
    {g : N.carrier →+ P.carrier} (hf : f ∈ hom M N) (hg : g ∈ hom N P) : g.comp f ∈ hom M P := by
  induction hf using Submodule.iSup_induction' with
  | mem m f hf =>
    induction hg using Submodule.iSup_induction' with
    | mem n g hg => exact Submodule.mem_iSup_of_mem _ (comp_mem hf hg)
    | zero => exact zero_mem _
    | add g g' _ _ h h' => exact add_mem h h'
  | zero => simp
  | add f f' _ _ h h' => rw [AddMonoidHom.comp_add]; exact add_mem h h'

theorem id_mem (M : DGModule A) : AddMonoidHom.id M.carrier ∈ homSub M M 0 :=
  ⟨fun hx => by rwa [add_zero], fun _ _ => by simp⟩

/-- The part of degree `n` of the morphisms. -/
def homDeg (M N : DGModule A) (n : ℤ) : Submodule k (hom M N) :=
  (homSub M N n).comap (hom M N).subtype

theorem isInternal_homDeg (M N : DGModule A) : DirectSum.IsInternal (homDeg (k := k) M N) := by
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top (fun n => ?_) ?_
  · refine Submodule.disjoint_def.2 fun f hf hf' => Subtype.ext (AddMonoidHom.ext fun x => ?_)
    induction x using DGModule.induction_on with
    | h₀ => rw [map_zero, map_zero]
    | hadd x y hx hy => rw [map_add, hx, hy, map_add]
    | hmem m x hx =>
    have key : ∀ g ∈ ⨆ (j : ℤ) (_ : j ≠ n), homDeg (k := k) M N j,
        N.component (m + n) (g.1 x) = 0 := by
      intro g hg
      induction hg using Submodule.iSup_induction' with
      | mem j g hg =>
        by_cases h : j = n
        · simp only [h, ne_eq, not_true_eq_false, iSup_false, Submodule.mem_bot] at hg
          simp [hg]
        · simp only [ne_eq, h, not_false_eq_true, iSup_pos] at hg
          exact DGModule.component_of_mem_ne (hg.1 hx) fun h' => h (by omega)
      | zero => simp
      | add g g' _ _ h h' => simp only [Submodule.coe_add, AddMonoidHom.add_apply, map_add, h, h',
          add_zero]
    exact (DGModule.component_of_mem (hf.1 hx)).symm.trans (key f hf')
  · refine Submodule.map_injective_of_injective (hom M N).subtype_injective ?_
    rw [Submodule.map_iSup, Submodule.map_top, Submodule.range_subtype]
    exact iSup_congr fun n => Submodule.map_comap_eq_self (by
      rw [Submodule.range_subtype]; exact le_iSup (homSub M N) n)

/-- The differential `f ↦ d f - (-1)^|f| f d` on the morphisms of all degrees. -/
def diff (M N : DGModule A) : (M.carrier →+ N.carrier) →+ (M.carrier →+ N.carrier) :=
  AddMonoidHom.mk' (fun f => N.d.comp f - (sign N).comp (f.comp ((sign M).comp M.d))) fun f g => by
    simp only [AddMonoidHom.comp_add, AddMonoidHom.add_comp]
    abel

theorem diff_of_mem {M N : DGModule A} {n : ℤ} {f : M.carrier →+ N.carrier}
    (hf : f ∈ homSub M N n) : diff M N f = DGModule.homD M N n f := by
  refine AddMonoidHom.ext fun x => ?_
  induction x using DGModule.induction_on with
  | h₀ => rw [map_zero, map_zero]
  | hadd x y hx hy => rw [map_add, hx, hy, map_add]
  | hmem m x hx =>
  have hd := M.d_mem hx
  have h := hf.1 hd
  simp only [diff, AddMonoidHom.mk'_apply, AddMonoidHom.sub_apply, AddMonoidHom.comp_apply,
    DGModule.homD_apply, sign_of_mem M hd, map_zsmul, sign_of_mem N h, smul_smul]
  congr 2
  rw [← Units.val_mul, ← Int.negOnePow_add]
  congr 1
  exact (Int.negOnePow_eq_iff _ _).2 ⟨m - 1, by ring⟩

theorem diff_mem {M N : DGModule A} {n : ℤ} {f : M.carrier →+ N.carrier}
    (hf : f ∈ homSub M N n) : diff M N f ∈ homSub M N (n - 1) :=
  diff_of_mem hf ▸ DGModule.homD_mem M N hf

theorem diff_mem_hom {M N : DGModule A} {f : M.carrier →+ N.carrier} (hf : f ∈ hom M N) :
    diff M N f ∈ hom M N := by
  induction hf using Submodule.iSup_induction' with
  | mem m f hf => exact Submodule.mem_iSup_of_mem _ (diff_mem hf)
  | zero => rw [map_zero]; exact zero_mem _
  | add f f' _ _ h h' => rw [map_add]; exact add_mem h h'

theorem diff_diff {M N : DGModule A} {f : M.carrier →+ N.carrier} (hf : f ∈ hom M N) :
    diff M N (diff M N f) = 0 := by
  induction hf using Submodule.iSup_induction' with
  | mem m f hf => rw [diff_of_mem (diff_mem hf), diff_of_mem hf, DGModule.homD_homD]
  | zero => simp
  | add f f' _ _ h h' => rw [map_add, map_add, h, h', add_zero]

theorem diff_smul {M N : DGModule A} (c : k) {f : M.carrier →+ N.carrier} (hf : f ∈ hom M N) :
    diff M N (c • f) = c • diff M N f := by
  induction hf using Submodule.iSup_induction' with
  | mem m f hf =>
    rw [diff_of_mem hf, diff_of_mem (Submodule.smul_mem _ c hf)]
    ext x
    simp only [DGModule.homD_apply, AddMonoidHom.smul_apply, d_smul, smul_sub]
    rw [smul_comm c]
  | zero => simp
  | add f f' _ _ h h' => rw [smul_add, map_add, map_add, h, h', smul_add]

/-- The morphisms are linear over the scalars. -/
theorem map_smul_of_mem {M N : DGModule A} {f : M.carrier →+ N.carrier} (hf : f ∈ hom M N) (c : k)
    (x : M.carrier) : f (c • x) = c • f x := by
  induction hf using Submodule.iSup_induction' with
  | mem m f hf =>
    have := hf.2 (SetLike.algebraMap_mem_graded A.deg c) x
    rwa [mul_zero, Int.negOnePow_zero, Units.val_one, one_smul] at this
  | zero => simp
  | add f f' _ _ h h' => rw [AddMonoidHom.add_apply, h, h', AddMonoidHom.add_apply, smul_add]

theorem diff_comp {M N P : DGModule A} {n : ℤ} {f : M.carrier →+ N.carrier}
    {g : N.carrier →+ P.carrier} (hf : f ∈ hom M N) (hg : g ∈ homSub N P n) :
    diff M P (g.comp f) = (diff N P g).comp f + n.negOnePow • g.comp (diff M N f) := by
  induction hf using Submodule.iSup_induction' with
  | mem m f hf =>
    rw [diff_of_mem hf, diff_of_mem hg, diff_of_mem (comp_mem hf hg)]
    ext x
    simp only [DGModule.homD_apply, AddMonoidHom.comp_apply, AddMonoidHom.add_apply,
      Units.smul_def, AddMonoidHom.smul_apply, map_sub, map_zsmul, smul_sub, smul_smul,
      ← Units.val_mul, ← Int.negOnePow_add, add_comm m n]
    abel
  | zero => simp
  | add f f' _ _ h h' =>
    rw [AddMonoidHom.comp_add, map_add, h, h', map_add, AddMonoidHom.comp_add,
      AddMonoidHom.comp_add, smul_add]
    abel

end DGModules

/-- The dg modules over `A`, as the objects of a dg category. -/
structure DGModules (A : DGAlgCat.{u} k) where
  /-- The dg module. -/
  toDGModule : DGModule A

namespace DGModules

attribute [local instance] groundModule

instance : Category.{u} (DGModules A) where
  Hom M N := hom M.toDGModule N.toDGModule
  id M := ⟨AddMonoidHom.id _, Submodule.mem_iSup_of_mem 0 (id_mem _)⟩
  comp f g := ⟨g.1.comp f.1, comp_mem_hom f.2 g.2⟩

instance : Preadditive (DGModules A) where
  homGroup M N := inferInstanceAs (AddCommGroup (hom M.toDGModule N.toDGModule))
  add_comp _ _ _ f f' g := Subtype.ext (AddMonoidHom.comp_add g.1 f.1 f'.1)
  comp_add _ _ _ f g g' := Subtype.ext (AddMonoidHom.add_comp g.1 g'.1 f.1)

instance : Linear k (DGModules A) where
  homModule M N := inferInstanceAs (Module k (hom M.toDGModule N.toDGModule))
  smul_comp _ _ _ c f g := Subtype.ext (AddMonoidHom.ext fun x => map_smul_of_mem g.2 c (f.1 x))
  comp_smul _ _ _ _ _ _ := rfl

instance : ChainDGCategory k (DGModules A) where
  homDeg M N := homDeg M.toDGModule N.toDGModule
  decomposition _ _ := (isInternal_homDeg _ _).chooseDecomposition
  d _ _ :=
    { toFun := fun f => ⟨diff _ _ f.1, diff_mem_hom f.2⟩
      map_add' := fun f g => Subtype.ext (map_add _ f.1 g.1)
      map_smul' := fun c f => Subtype.ext (diff_smul c f.2) }
  d_mem := diff_mem
  d_d f := Subtype.ext (diff_diff f.2)
  id_mem M := id_mem M.toDGModule
  comp_mem hf hg := comp_mem hf hg
  d_comp f _ hg := Subtype.ext (diff_comp f.2 hg)

/-- The value of a dg module map on the homogeneous parts. -/
theorem component_map {M N : DGModule A} (f : M ⟶ N) (n : ℤ) (x : M.carrier) :
    N.component n (f.toLinearMap x) = f.toLinearMap (M.component n x) := by
  induction x using DGModule.induction_on with
  | h₀ => simp
  | hadd x y hx hy => simp only [map_add, hx, hy]
  | hmem m x hx =>
    by_cases h : m = n
    · subst h
      rw [DGModule.component_of_mem hx, DGModule.component_of_mem (f.map_mem hx)]
    · rw [DGModule.component_of_mem_ne hx h, DGModule.component_of_mem_ne (f.map_mem hx) h, map_zero]

/-- A bijective map of dg modules is an isomorphism. -/
theorem exists_iso_of_bijective {M N : DGModule A} (f : M ⟶ N)
    (hf : Function.Bijective f.toLinearMap) : ∃ e : M ≅ N, e.hom = f := by
  let e := LinearEquiv.ofBijective f.toLinearMap hf
  have he (y) : f.toLinearMap (e.symm y) = y := e.apply_symm_apply y
  let g : N ⟶ M :=
    { toLinearMap := e.symm.toLinearMap
      map_mem := fun {n y} hy => by
        have : M.component n (e.symm y) = e.symm y := hf.1 (by
          rw [← component_map, he, DGModule.component_of_mem hy])
        exact this ▸ M.component_mem n _
      map_d := fun y => hf.1 (by
        rw [f.map_d]
        exact (he _).trans (congrArg N.d (he y).symm)) }
  exact ⟨⟨f, g, DGModule.hom_ext fun x => e.symm_apply_apply x, DGModule.hom_ext he⟩, rfl⟩

/-- The algebra `A` as a module over itself, as an object of the dg category. -/
abbrev unit (A : DGAlgCat.{u} k) : DGModules A := ⟨DGModule.self A⟩

/-- There is a morphism `A → M` of degree `n` with a given value of degree `n` at `1`. -/
theorem exists_apply_one_of_mem (M : DGModules A) {n : ℤ} {y : M.toDGModule.carrier}
    (hy : y ∈ M.toDGModule.deg n) :
    ∃ φ ∈ ChainDGCategory.homDeg (unit A) M n, φ.1 (1 : A.carrier) = y := by
  let s : A.carrier →+ A.carrier := if Even n then AddMonoidHom.id _ else sign (DGModule.self A)
  have hs {m : ℤ} {a : A.carrier} (ha : a ∈ A.deg m) : s a = ((n * m).negOnePow : ℤ) • a := by
    rcases Int.even_or_odd n with hn | hn
    · simp [s, hn, Int.negOnePow_even _ (hn.mul_right m)]
    · have h : (n * m).negOnePow = m.negOnePow :=
        (Int.negOnePow_eq_iff _ _).2 (by
          obtain ⟨l, rfl⟩ := hn
          exact ⟨l * m, by ring⟩)
      simp only [s, Int.not_even_iff_odd.2 hn, h]
      exact sign_of_mem (DGModule.self A) ha
  have hs' {e : ℤ} {a : A.carrier} (ha : a ∈ A.deg e) (b : A.carrier) :
      s (a * b) = ((n * e).negOnePow : ℤ) • (a * s b) := by
    induction b using DirectSum.Decomposition.inductionOn A.deg with
    | zero => simp
    | add b b' hb hb' => rw [mul_add, map_add, hb, hb', map_add, mul_add, smul_add]
    | @homogeneous m b =>
      rw [hs (SetLike.GradedMul.mul_mem ha b.2), hs b.2, mul_smul_comm, smul_smul, ← Units.val_mul,
        ← Int.negOnePow_add, ← mul_add]
  have h₁ {m : ℤ} {a : A.carrier} (ha : a ∈ A.deg m) : s a • y ∈ M.toDGModule.deg (m + n) := by
    rw [hs ha, smul_assoc]
    exact zsmul_mem (M.toDGModule.smul_mem ha hy) _
  have h₂ {e : ℤ} {a : A.carrier} (ha : a ∈ A.deg e) (b : A.carrier) :
      s (a * b) • y = ((n * e).negOnePow : ℤ) • a • s b • y := by
    rw [hs' ha, smul_assoc, mul_smul]
  have h₃ : s 1 • y = y := by
    rw [hs (SetLike.one_mem_graded A.deg), mul_zero, Int.negOnePow_zero, Units.val_one, one_smul,
      one_smul]
  exact ⟨⟨(AddMonoidHom.flip (smulAddHom A.carrier M.toDGModule.carrier) y).comp s,
    Submodule.mem_iSup_of_mem n ⟨h₁, h₂⟩⟩, ⟨h₁, h₂⟩, h₃⟩

/-- There is a morphism `A → M` with a given value at `1`. -/
theorem exists_apply_one (M : DGModules A) (y : M.toDGModule.carrier) :
    ∃ φ : unit A ⟶ M, φ.1 (1 : A.carrier) = y := by
  induction y using DGModule.induction_on with
  | h₀ => exact ⟨0, rfl⟩
  | hadd x y hx hy =>
    obtain ⟨φ, hφ⟩ := hx
    obtain ⟨ψ, hψ⟩ := hy
    exact ⟨φ + ψ, congrArg₂ (· + ·) hφ hψ⟩
  | hmem n y hy =>
    obtain ⟨φ, -, hφ⟩ := exists_apply_one_of_mem M hy
    exact ⟨φ, hφ⟩

/-- A morphism out of `A` is fixed by its value at `1`. -/
theorem ext_one {M : DGModules A} {φ ψ : unit A ⟶ M}
    (h : φ.1 (1 : A.carrier) = ψ.1 (1 : A.carrier)) : φ = ψ := by
  have hcomp (n : ℤ) (χ : unit A ⟶ M) :
      (DirectSum.decompose (ChainDGCategory.homDeg (unit A) M) χ n).1.1 (1 : A.carrier) =
        M.toDGModule.component n (χ.1 (1 : A.carrier)) := by
    induction χ using DirectSum.Decomposition.inductionOn
      (ChainDGCategory.homDeg (unit A) M) with
    | zero => rw [DirectSum.decompose_zero]; exact (map_zero _).symm
    | add χ χ' hχ hχ' =>
      rw [DirectSum.decompose_add]
      exact (congrArg₂ (· + ·) hχ hχ').trans (map_add _ _ _).symm
    | @homogeneous m χ =>
      have h1 : χ.1.1 (1 : A.carrier) ∈ M.toDGModule.deg m := by
        have := χ.2.1 (SetLike.one_mem_graded A.deg)
        rwa [zero_add] at this
      by_cases hm : m = n
      · subst hm
        rw [DirectSum.decompose_of_mem_same _ χ.2, DGModule.component_of_mem h1]
      · rw [DirectSum.decompose_of_mem_ne _ χ.2 hm, DGModule.component_of_mem_ne h1 hm]
        rfl
  have key (n : ℤ) (χ : unit A ⟶ M) (hχ : χ ∈ ChainDGCategory.homDeg (unit A) M n)
      (h1 : χ.1 (1 : A.carrier) = 0) : χ = 0 := by
    refine Subtype.ext (AddMonoidHom.ext fun (a : A.carrier) => ?_)
    induction a using DirectSum.Decomposition.inductionOn A.deg with
    | zero => exact map_zero χ.1
    | add a b ha hb => exact (map_add χ.1 _ _).trans ((congrArg₂ (· + ·) ha hb).trans (add_zero _))
    | @homogeneous m a =>
      have : χ.1 (a.1 * 1 : A.carrier) = ((n * m).negOnePow : ℤ) • a.1 • χ.1 (1 : A.carrier) :=
        hχ.2 a.2 (1 : A.carrier)
      rw [h1, smul_zero, smul_zero, mul_one] at this
      exact this
  rw [← sub_eq_zero]
  refine (DirectSum.decompose (ChainDGCategory.homDeg (unit A) M)).injective ?_
  rw [DirectSum.decompose_zero]
  refine DFinsupp.ext fun n => Subtype.ext (key n _ (Subtype.property _) ?_)
  rw [hcomp]
  refine (congrArg _ ?_).trans (map_zero (M.toDGModule.component n))
  exact sub_eq_zero.2 h

/-- A morphism out of `A` has the degree of its value at `1`. -/
theorem mem_homDeg_of_apply_one {M : DGModules A} {n : ℤ} {φ : unit A ⟶ M}
    (h : φ.1 (1 : A.carrier) ∈ M.toDGModule.deg n) :
    φ ∈ ChainDGCategory.homDeg (unit A) M n := by
  obtain ⟨ψ, hψ, h'⟩ := exists_apply_one_of_mem M h
  exact ext_one h' ▸ hψ

/-- The differential of a morphism out of `A`, at `1`. -/
theorem d_apply_one {M : DGModules A} (φ : unit A ⟶ M) :
    (ChainDGCategory.d (unit A) M φ).1 (1 : A.carrier) = M.toDGModule.d (φ.1 (1 : A.carrier)) := by
  have h : (DGModule.self A).d (1 : A.carrier) = 0 :=
    (congrArg A.d (map_one (algebraMap k A.carrier)).symm).trans (d_algebraMap 1)
  change M.toDGModule.d (φ.1 (1 : A.carrier)) - sign M.toDGModule (φ.1 (sign (DGModule.self A)
    ((DGModule.self A).d (1 : A.carrier)))) = _
  rw [h, map_zero, map_zero, map_zero, sub_zero]

/-- The value at `1` of a composite of morphisms out of `A`. -/
theorem comp_apply_one {M : DGModules A} {m n : ℤ} {φ : unit A ⟶ unit A} {ψ : unit A ⟶ M}
    {a : A.carrier} (hφ : φ.1 (1 : A.carrier) = a) (ha : a ∈ A.deg m)
    (hψ : ψ ∈ ChainDGCategory.homDeg _ M n) :
    (φ ≫ ψ).1 (1 : A.carrier) = ((m * n).negOnePow : ℤ) • a • ψ.1 (1 : A.carrier) := by
  have : ψ.1 (a * 1 : A.carrier) = _ := hψ.2 ha (1 : A.carrier)
  rw [mul_one, mul_comm n m] at this
  exact (congrArg ψ.1 hφ).trans this

end DGModules

end ComplementaryLemmas
