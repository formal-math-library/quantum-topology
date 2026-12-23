import Canon.ClassicalLanglands.ConnectionLineBundle
import Canon.ClassicalLanglands.DModule.Linear
import Canon.ClassicalLanglands.RelativeDeRham
import Canon.ClassicalLanglands.TensorConnection
import Canon.Lemmas.ClassicalLanglands.Coherent.Cech.Resolution
import Canon.Lemmas.ClassicalLanglands.Fourier.FormsFrame
import Canon.Lemmas.ClassicalLanglands.RelativeTensor.TensorFunctions
import Canon.Lemmas.ClassicalLanglands.VectorField.Glue

/-!
# Modules as kernels over a point

If the base ring `k` has a single prime ideal, then its spectrum, as a scheme over `k`, has no
vector fields. So a module `P` on a scheme `S` over `k`, seen on `S = Spec k ×_k S`, has the zero
connection along `Spec k`, the de Rham complexes have one term, and for the tensor product of `P`
with the functions on the point this term is `P`.

## Main definitions

* `ClassicalLanglands.pointKernel`: the module with its connection.

## Main results

* `ClassicalLanglands.isZero_pointDeRham_X`, `ClassicalLanglands.nonempty_pointDeRham_iso`
* `ClassicalLanglands.exact_constantSmul`: multiplication by a constant `c` on the functions on
  the point is exact if `c` kills only its own multiples.
* `ClassicalLanglands.tensorSheafMap_constantSmul`: a constant that acts as zero on `P` acts as
  zero on tensor products with `P`.
* `ClassicalLanglands.isZero_tensorSheaf`, `ClassicalLanglands.isZero_relativeDeRhamComplex`: tensor
  products with zero and their de Rham complexes are zero.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace DerivedGeometry Limits

namespace ClassicalLanglands

open ConnectionAlong

attribute [local instance] sectionsAlgebra

variable {k : Type u} [CommRing k] {X Z S : Over (Spec (CommRingCat.of k))}

section Constants

/-- A constant acts on D-modules as a function. -/
theorem constantOperator_smul (M : SheafOfModules.{u} (differentialOperatorSheaf X)) (c : k)
    {U : X.left.Opens} (m : DSections M U) :
    constantOperator X (op U) c • m = functionSMul M (algebraMap k Γ(X.left, U) c) m := by
  refine congrArg (fun v : differentialOperatorsOn X U => operatorSMul M v m) (Subtype.ext ?_)
  ext V s
  exact (Algebra.smul_def c s).trans (congrArg (· * s) ((restrictSections X V.2).commutes c).symm)

/-- A constant that acts as zero on `P` acts as zero on `p^* M ⊗ P`. -/
theorem tensorSheafMap_constantSmul (p : Z ⟶ X) (P : Z.left.Modules)
    (M : SheafOfModules.{u} (differentialOperatorSheaf X)) (c : k)
    (hc : ∀ V (t : Γ(P, V)), algebraMap k Γ(Z.left, V) c • t = 0) :
    tensorSheafMap p P (constantSmul c (𝟙 M)) = 0 := by
  refine Scheme.Modules.hom_ext _ _ fun V => ?_
  ext s
  refine tensorSheaf_hom_ext (M := M) (G := tensorAb p P M) (U₀ := ⊤) (V := V)
    (fun _ _ => trivial)
    (a := fun W _ => ((tensorSheafMap p P (constantSmul c (𝟙 M))).app W).hom)
    (b := fun W _ => 0) (fun W W' _ i s => ?_) (fun _ _ _ i _ => ?_) (fun W _ U _ hU t m => ?_)
    le_rfl s
  · exact (ConcreteCategory.congr_hom ((tensorSheafMap p P (constantSmul c (𝟙 M))
      ).mapPresheaf.naturality (homOfLE i).op) s).symm
  · exact map_zero (restrictModuleSection (tensorSheaf p P M) i)
  · refine (tensorSheafMap_tensorSection _ hU t m).trans ?_
    refine (congrArg (tensorSection hU t) (constantOperator_smul M c m)).trans ?_
    refine (pullSection_tensorSection hU _ t m).symm.trans ?_
    rw [pullSection_algebraMap, hc]
    exact map_zero (AddMonoidHom.mk' (fun z : Γ(P, W) => tensorSection hU z m)
      fun z z' => add_tensorSection hU z z' m)

/-- The tensor product with zero is zero. -/
theorem isZero_tensorSheaf (p : Z ⟶ X) {P : Z.left.Modules} (hP : IsZero P)
    (M : SheafOfModules.{u} (differentialOperatorSheaf X)) : IsZero (tensorSheaf p P M) := by
  have h := tensorSheafMap_constantSmul p P M 1 fun V t => by
    rw [map_one, one_smul]
    exact ConcreteCategory.congr_hom (congrArg (·.app V) (hP.eq_of_src (𝟙 P) 0)) t
  refine (IsZero.iff_id_eq_zero _).2 (Eq.trans ?_ h)
  rw [show constantSmul 1 (𝟙 M) = 𝟙 M from one_smul k (𝟙 M)]
  exact ((congrArg (fun f : (forgetAction X).obj M ⟶ (forgetAction X).obj M =>
    (moduleBimodule p P).sheafTensor.map f.val) ((forgetAction X).map_id M)).trans
      ((moduleBimodule p P).sheafTensor.map_id _)).symm

end Constants

section DeRham

variable {p : Z ⟶ X} {q : Z ⟶ S} {N N' : Z.left.Modules} (C : ConnectionAlong p q N) (n : ℕ)

/-- The zero map gives the zero map of de Rham complexes. -/
theorem relativeDeRhamMap_zero (C' : ConnectionAlong p q N') (φ : N ⟶ N') (h : φ = 0)
    (hφ : ∀ {U : X.left.Opens} {V : Z.left.Opens} (h : V ≤ p.left ⁻¹ᵁ U) (v : vectorFields X U)
      (s : Γ(N, V)), (φ.app V).hom (C.act h v s) = C'.act h v ((φ.app V).hom s)) :
    C.relativeDeRhamMap C' n φ hφ = 0 := by
  subst h
  refine (congrArg (fun f => HomologicalComplex.extendMap f _) ?_).trans
    (HomologicalComplex.extendMap_zero _ _ _)
  ext1 i
  exact (congrArg (SheafOfModules.restrictScalars (pulledBackInclusion q.left)).map
    ((relativeForms p i).map_zero _ _)).trans ((SheafOfModules.restrictScalars _).map_zero _ _)

/-- The de Rham complex of zero is zero. -/
theorem isZero_relativeDeRhamComplex (hN : IsZero N) : IsZero (C.relativeDeRhamComplex n) := by
  refine ((ComplexShape.embeddingUpIntGE (-(n : ℤ))).extendFunctor _).map_isZero
    ((IsZero.iff_id_eq_zero C.deRhamComplexNat).2 ?_)
  ext1 i
  exact ((SheafOfModules.restrictScalars _).map_isZero
    ((relativeForms p i).map_isZero hN)).eq_of_src _ _

end DeRham

section DegreeZero

variable (p : Z ⟶ X) {N : Z.left.Modules}

/-- A section as a form of degree zero. -/
def formOfSection {V : Z.left.Opens} (s : Γ(N, V)) : RelativeForm p N 0 V :=
  ⟨fun D => AlternatingMap.constOfIsEmpty Γ(X.left, D.base) (vectorFields X D.base) (Fin 0)
      (restrictModuleSection N D.le s : PullSections p N D.le_preimage),
    fun D _ _ hd _ => (ConcreteCategory.congr_hom
      (N.presheaf.map_comp (homOfLE D.le).op (homOfLE hd).op) s).symm⟩

theorem formOfSection_bijective (V : Z.left.Opens) :
    Function.Bijective (formOfSection p (N := N) (V := V)) := by
  let D₀ : FormDomain p V := .mk ⊤ V le_rfl fun _ _ => trivial
  have hD (s : Γ(N, V)) : (formOfSection p s).eval D₀ Fin.elim0 = s :=
    ConcreteCategory.congr_hom (N.presheaf.map_id (op V)) s
  have hv (η : RelativeForm p N 0 V) (D : FormDomain p V) (v : Fin 0 → vectorFields X D.base) :
      η.eval D v = PullSections.res D.le_preimage D.le (η.eval D₀ Fin.elim0) := by
    rw [η.res_eval D₀ D le_top D.le]
    exact congrArg (η.eval D) (funext fun j => j.elim0)
  refine ⟨fun s t h => ?_, fun η => ⟨η.eval D₀ Fin.elim0, RelativeForm.ext fun D v => ?_⟩⟩
  · rw [← hD s, h, hD t]
  · exact (hv _ D v).trans ((congrArg (PullSections.res D.le_preimage D.le)
      (hD (η.eval D₀ Fin.elim0))).trans (hv η D v).symm)

variable (N)

/-- Forms of degree zero are sections. -/
theorem nonempty_relativeForms_zero_iso : Nonempty (N ≅ (relativeForms p 0).obj N) := by
  let φ : N ⟶ (relativeForms p 0).obj N := Scheme.Modules.homOfSections
    (N := (relativeForms p 0).obj N)
    (fun W => AddMonoidHom.mk' (formOfSection p)
      fun s t => RelativeForm.ext fun D _ => map_add (restrictModuleSection N D.le) s t)
    (fun {W V} h s => RelativeForm.ext fun D _ =>
      (ConcreteCategory.congr_hom (N.presheaf.map_comp (homOfLE h).op (homOfLE D.le).op) s).symm)
    fun W r s => RelativeForm.ext fun D _ => Scheme.Modules.map_smul N (homOfLE D.le) r s
  have : IsIso φ := Scheme.Modules.Hom.isIso_iff_isIso_app.2 fun W =>
    (ConcreteCategory.isIso_iff_bijective _).2 (formOfSection_bijective p W)
  exact ⟨asIso φ⟩

end DegreeZero

section Identity

/-- Restriction to the functions pulled back along the identity, and the direct image. -/
def relativePushforwardIdIso (Y : Scheme.{u}) :
    SheafOfModules.restrictScalars.{u} (pulledBackInclusion (𝟙 Y)) ⋙ relativePushforward (𝟙 Y) ≅
      𝟭 Y.Modules :=
  Scheme.Modules.pushforwardId Y

/-- The direct image along the identity is exact. -/
theorem preservesHomology_relativePushforward_id (Y : Scheme.{u})
    [(relativePushforward (𝟙 Y)).PreservesZeroMorphisms] :
    (relativePushforward (𝟙 Y)).PreservesHomology :=
  Functor.preservesHomology_of_map_exact _ fun _ hT => exact_of_locally_exact _
    fun U s hs x hx => exists_local_preimage_of_exact hT U s hs x hx

end Identity

variable (k) in
/-- The spectrum of the base ring, over itself. -/
abbrev basePoint : Over (Spec (CommRingCat.of k)) := Over.mk (𝟙 _)

/-- The functions on the point are the constants. -/
theorem algebraMap_basePoint_bijective :
    Function.Bijective (algebraMap k Γ((basePoint k).left, ⊤)) := by
  have e : (Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫
      Scheme.Hom.appLE (𝟙 (Spec (CommRingCat.of k))) ⊤ ⊤ le_rfl =
        (Scheme.ΓSpecIso (CommRingCat.of k)).inv := by
    simp [Scheme.Hom.appLE]
  exact (congrArg (fun f => Function.Bijective f.hom) e).mpr
    (ConcreteCategory.bijective_of_isIso _)

/-- A scheme with one point has two opens. -/
theorem eq_bot_or_eq_top_of_subsingleton {Y : Scheme.{u}} [Subsingleton Y] (V : Y.Opens) :
    V = ⊥ ∨ V = ⊤ := by
  rcases V.carrier.eq_empty_or_nonempty with h | ⟨x, hx⟩
  · exact Or.inl (TopologicalSpace.Opens.ext h)
  · exact Or.inr (top_le_iff.1 fun y _ => Subsingleton.elim x y ▸ hx)

variable [Subsingleton (PrimeSpectrum k)]

instance : Subsingleton (basePoint k).left := inferInstanceAs (Subsingleton (PrimeSpectrum k))

/-- A point has no vector fields. -/
theorem vectorField_basePoint_eq_zero {U : (basePoint k).left.Opens}
    (v : vectorFields (basePoint k) U) : v = 0 := by
  refine vectorFields_ext_affine fun W hW _ s => ?_
  rcases eq_bot_or_eq_top_of_subsingleton W with rfl | rfl
  · exact Subsingleton.elim _ _
  obtain ⟨c, rfl⟩ := algebraMap_basePoint_bijective.2 s
  have h := vectorFieldApply_mul (restrictVectorField hW v) 1 1
  simp only [one_mul] at h
  change vectorFieldApply (restrictVectorField hW v) (algebraMap k Γ((basePoint k).left, ⊤) c) = 0
  rw [Algebra.algebraMap_eq_smul_one, map_smul, show vectorFieldApply (restrictVectorField hW v)
    (1 : Γ((basePoint k).left, ⊤)) = 0 by simpa using h, smul_zero]

/-- Multiplication by a constant `c` on the functions on the point is exact if `c` kills only its
own multiples. -/
theorem exact_constantSmul {c : k} (hc : ∀ a, c * a = 0 → c ∣ a)
    (h : constantSmul c (𝟙 (structureModule (basePoint k))) ≫ constantSmul c (𝟙 _) = 0) :
    (ShortComplex.mk _ _ h).Exact := by
  have : (forgetAction (basePoint k)).Faithful := ⟨fun {_ _ _ _} h =>
    SheafOfModules.hom_ext (PresheafOfModules.hom_ext fun U =>
      ModuleCat.hom_ext (LinearMap.ext fun s => congr(($h).val.app U s)))⟩
  have : (forgetAction (basePoint k)).Additive := { map_add := rfl }
  have : (forgetAction (basePoint k)).PreservesHomology :=
    Functor.preservesHomology_of_map_exact _ fun _ hT => exact_of_locally_exact _
      fun U s hs x hx => exists_local_preimage_of_exact hT U s hs x hx
  refine (ShortComplex.exact_map_iff_of_faithful _ (forgetAction (basePoint k))).1
    (exact_of_locally_exact _ fun U (s : Γ((basePoint k).left, U)) hs x hx => ?_)
  obtain rfl : U = ⊤ := (eq_bot_or_eq_top_of_subsingleton U).resolve_left
    fun h => by subst h; exact hx
  obtain ⟨a, rfl⟩ := algebraMap_basePoint_bijective.2 s
  obtain ⟨b, rfl⟩ := hc a (algebraMap_basePoint_bijective.1 (by
    rw [map_mul, map_zero]
    exact (Algebra.smul_def c _).symm.trans hs))
  refine ⟨⊤, le_rfl, hx, algebraMap k Γ((basePoint k).left, ⊤) b, ?_⟩
  exact (Algebra.smul_def c _).trans
    ((map_mul (algebraMap k Γ((basePoint k).left, ⊤)) c b).symm.trans
      (restrictSections_self _ _ _).symm)

/-- A module on `S` with the zero connection along the point. -/
def pointKernel (P : S.left.Modules) :
    ConnectionAlong (Over.homMk S.hom : S ⟶ basePoint k) (𝟙 S) P where
  isPullback := IsPullback.id_vert S.hom
  act _ := 0
  act_map _ _ _ _ := map_zero _
  act_restrict _ _ _ _ := rfl
  act_smul _ _ _ _ := (smul_zero _).symm
  act_leibniz _ a v s := by
    rw [vectorField_basePoint_eq_zero v]
    exact ((congrArg₂ (· + ·) ((congrArg (· • s) (map_zero _)).trans (zero_smul _ s))
      (smul_zero _)).trans (add_zero 0)).symm
  act_const _ _ _ _ _ := (smul_zero _).symm
  act_lie _ _ _ _ := (sub_zero 0).symm

/-- Over a point there are no forms of positive degree. -/
theorem isZero_pointForms (N : S.left.Modules) (i : ℕ) :
    IsZero ((relativeForms (Over.homMk S.hom : S ⟶ basePoint k) (i + 1)).obj N) :=
  (IsZero.iff_id_eq_zero _).2 (SheafOfModules.hom_ext (PresheafOfModules.hom_ext fun _ =>
    ModuleCat.hom_ext (LinearMap.ext fun (η : RelativeForm _ N (i + 1) _) => RelativeForm.ext
      fun D v => (η.eval D).map_coord_zero 0 (vectorField_basePoint_eq_zero (v 0)))))

/-- Over a point the de Rham complexes have one term. -/
theorem isZero_pointDeRham_X {N : S.left.Modules}
    (C : ConnectionAlong (Over.homMk S.hom : S ⟶ basePoint k) (𝟙 S) N) (m : ℤ) (hm : m ≠ 0) :
    IsZero ((C.relativeDeRhamComplex 0).X m) := by
  rcases lt_or_gt_of_ne hm with h | h
  · exact HomologicalComplex.isZero_extend_X _ _ _ fun i (hi : -((0 : ℕ) : ℤ) + i = m) => by omega
  · obtain ⟨i, hi⟩ : ∃ i : ℕ, -((0 : ℕ) : ℤ) + ((i + 1 : ℕ) : ℤ) = m :=
      ⟨(m - 1).toNat, by push_cast; omega⟩
    exact ((SheafOfModules.restrictScalars _).map_isZero (isZero_pointForms N i)).of_iso
      (HomologicalComplex.extendXIso _ _ hi)

/-- The term of the de Rham complex with values in `O ⊗ P` is `P`. -/
theorem nonempty_pointDeRham_iso (P : S.left.Modules) :
    Nonempty ((relativePushforward (𝟙 S : S ⟶ S).left).obj
      ((((pointKernel P).tensor (structureModule (basePoint k))).relativeDeRhamComplex 0).X 0) ≅
        P) := by
  obtain ⟨e₁⟩ := nonempty_tensorSheaf_structureModule_iso
    (Over.homMk S.hom : S ⟶ basePoint k) P
  obtain ⟨e₂⟩ := nonempty_relativeForms_zero_iso (Over.homMk S.hom : S ⟶ basePoint k)
    (tensorSheaf (Over.homMk S.hom) P (structureModule (basePoint k)))
  exact ⟨(relativePushforward (𝟙 S : S ⟶ S).left).mapIso
    (HomologicalComplex.extendXIso _ _ (show -((0 : ℕ) : ℤ) + (0 : ℕ) = 0 by simp)) ≪≫
      (relativePushforwardIdIso S.left).app _ ≪≫ e₂.symm ≪≫ e₁⟩

end ClassicalLanglands

end
