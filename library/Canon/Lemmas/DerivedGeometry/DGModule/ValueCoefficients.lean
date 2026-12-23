import Canon.Lemmas.DerivedGeometry.DGModule.DegreeZero
import Canon.Lemmas.DerivedGeometry.DGModule.ValueFibrations
import Canon.Lemmas.InfinityCat.NerveElements

/-!
# Values over an extension free on cycles of degree zero, as powers

Let `π : R ⟶ B` be a map of commutative dg algebras, `ψ : B ⟶ T` an extension free on cycles of
degree zero and `p : R' ⟶ T` a surjection with acyclic kernel from an algebra under `R`.  For a
semifree module `M` over `R` the projection followed by the coefficients gives maps from the
values of the base change of `M` to `R'` to those of its base change to `B`, and together they are
a trivial fibration onto a finite power.  On a combination of pushed values with cycles over the
basis they return those values times the coefficients.

## Main definitions and results

* `DerivedGeometry.DegreeZeroBasis.ofBasis`: a basis of an algebra in degree zero.
* `DerivedGeometry.DGModule.theta`: the maps.
* `DerivedGeometry.DGModule.rlp_pi_theta`: their product is a trivial fibration.
* `DerivedGeometry.DGModule.theta_sum_scalar_push`: the values on combinations.
-/

universe u w

open CategoryTheory Opposite Simplicial Limits

noncomputable section

namespace SSet

/-- A map into a product that is bijective on every level lifts against monomorphisms. -/
theorem rlp_pi_lift_of_bijective {ι : Type} {X : SSet.{u}} {Y : ι → SSet.{u}} (f : ∀ i, X ⟶ Y i)
    (hf : ∀ d, Function.Bijective fun (x : X.obj d) i => (f i).app d x) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp (Pi.lift f) := by
  have hπ : ∀ d i x, (Pi.π Y i).app d ((Pi.lift f).app d x) = (f i).app d x := fun d i x =>
    congrArg (fun t => t.app d x) (Pi.lift_π f i)
  have : IsIso (Pi.lift f) := by
    rw [NatTrans.isIso_iff_isIso_app]
    intro d
    refine (isIso_iff_bijective _).2 ⟨fun x x' e => (hf d).1 (funext fun i => ?_), fun z => ?_⟩
    · exact ((hπ d i x).symm.trans (congrArg _ e)).trans (hπ d i x')
    · obtain ⟨x, hx⟩ := (hf d).2 fun i => (Pi.π Y i).app d z
      exact ⟨x, InfinityCat.pi_obj_ext _ _ _ fun i => (hπ d i x).trans (congrFun hx i)⟩
  exact fun _ _ _ _ => inferInstance

end SSet

namespace DerivedGeometry

namespace DegreeZeroBasis

variable {k : Type u} [CommRing k] {A B : Type u} [CommRing A] [Algebra k A] [CommRing B]
  [Algebra k B] [Algebra A B] [IsScalarTower k A B] {ι : Type w} [Fintype ι] [DecidableEq ι]

/-- A finite basis of an algebra over another, both in degree zero. -/
def ofBasis (b : Module.Basis ι A B) :
    DegreeZeroBasis (DGModule.degreeZeroHom (IsScalarTower.toAlgHom k A B)) ι where
  coeff i := (b.coord i).restrictScalars k
  elem i := b i
  elem_mem _ := CommDGAlgCat.mem_degreeZeroDeg_zero _
  d_elem _ := rfl
  elem_comm i y := mul_comm (b i) y
  coeff_mem i {n y} hy := by
    by_cases hn : n = 0
    · subst hn
      exact CommDGAlgCat.mem_degreeZeroDeg_zero _
    · rw [CommDGAlgCat.eq_zero_of_mem_degreeZeroDeg hn hy, map_zero]
      exact zero_mem _
  coeff_mul i a y := by
    change b.coord i (algebraMap A B a * y) = a * b.coord i y
    rw [← Algebra.smul_def, map_smul, smul_eq_mul]
  sum_coeff y := by
    change ∑ i, algebraMap A B (b.coord i y) * b i = y
    simp only [← Algebra.smul_def, Module.Basis.coord_apply, b.sum_repr]
  coeff_elem i j := by
    change b.coord i (b j) = if i = j then (1 : A) else 0
    rw [Module.Basis.coord_apply, b.repr_self, Finsupp.single_apply]
    exact ite_cond_congr (propext eq_comm)

end DegreeZeroBasis

namespace DGModule

variable {k : Type u} [CommRing k] {R R' B T : CommDGAlgCat.{u} k} (M : SemifreeModule R.obj)
  {π : R ⟶ B} {φ : R ⟶ R'} {ψ : B ⟶ T} (p : R' ⟶ T) (h : φ ≫ p = π ≫ ψ) {ι : Type}
  [Fintype ι] [DecidableEq ι] (c : DegreeZeroBasis ψ.hom ι)

/-- The projection followed by a coefficient. -/
def theta (i : ι) : valueSpace (M.baseChange φ.hom) ⟶ valueSpace (M.baseChange π.hom) :=
  valueChange M p h ≫ valueCoefficient M c rfl i

section Rational

variable [Algebra ℚ k] (hsurj : Function.Surjective p.hom.toAlgHom)
  (hker : ∀ a, p.hom.toAlgHom a = 0 → R'.obj.d a = 0 →
    ∃ e, p.hom.toAlgHom e = 0 ∧ R'.obj.d e = a)

include hsurj hker in
/-- **The coefficient maps together are a trivial fibration onto the power.** -/
theorem rlp_pi_theta :
    (MorphismProperty.monomorphisms SSet.{u}).rlp
      (Pi.lift fun i => valueSet (theta M p h c i)) := by
  have e : (Pi.lift fun i => valueSet (theta M p h c i)) =
      valueSet (valueChange M p h) ≫
        Pi.lift fun i => valueSet (valueCoefficient M c rfl i) :=
    Pi.hom_ext _ _ fun i => by
      rw [Category.assoc, Pi.lift_π, Pi.lift_π]
      rfl
  rw [e]
  exact MorphismProperty.comp_mem _ _ _ (rlp_valueChange hsurj hker M h)
    (SSet.rlp_pi_lift_of_bijective (fun i => valueSet (valueCoefficient M c rfl i))
      fun d => bijective_valueCoefficient M c rfl d)

end Rational

/-- The change of levels is semilinear. -/
theorem changeLevel_smul {S S' : CommDGAlgCat.{u} k} {f : R ⟶ S} {f' : R ⟶ S'} (χ : S ⟶ S')
    {d : SimplexCategoryᵒᵖ} (r : (levelAlg S d).carrier)
    (x : (levelMod (M.baseChange f.hom) d).toDGModule.carrier) :
    changeLevel (f' := f') M χ d (r • x) =
      ((tensorFormsHom χ).app d).hom.toAlgHom r • changeLevel (f' := f') M χ d x :=
  (levelMod (M.baseChange f.hom) d).toBaseChange_smul ((tensorFormsHom χ).app d).hom r x

/-- Multiplication commutes with the change of values. -/
theorem valueChange_scalar {S S' : CommDGAlgCat.{u} k} {f : R ⟶ S} {f' : R ⟶ S'} (χ : S ⟶ S')
    (hf : f ≫ χ = f') (a : S.obj.carrier) (ha : a ∈ S.obj.deg 0) (hda : S.obj.d a = 0)
    {d : SimplexCategoryᵒᵖ} (g : LevelHom (SemifreeModule.unit S.obj) (M.baseChange f.hom) d) :
    (valueChange M χ hf).app d ((valueScalar (M.baseChange f.hom) a ha hda).app d g) =
      (valueScalar (M.baseChange f'.hom) (χ.hom.toAlgHom a) (χ.hom.map_mem ha)
        ((χ.hom.map_d a).symm.trans ((congrArg _ hda).trans (map_zero _)))).app d
          ((valueChange M χ hf).app d g) := by
  refine ext_of_valueOf ((valueOf_valueChange M χ hf _).trans ?_)
  refine Eq.trans ?_ ((valueOf_valueScalar _ _ _ _).trans
    (congrArg (_ • ·) (valueOf_valueChange M χ hf g))).symm
  refine (congrArg (changeLevel M χ d) (valueOf_valueScalar a ha hda g)).trans ?_
  refine (changeLevel_smul M χ _ _).trans ?_
  exact congrArg (· • changeLevel M χ d (valueOf g)) (formsHom_constIncl χ d a)

/-- **The values on combinations.**  If cycles `z j` lie over `a j` times the basis, the `i`-th
map sends the combination of the pushed values `σ j` with them to `a i` times the image of
`σ i`. -/
theorem theta_sum_scalar_push (z : ι → R'.obj.carrier) (hz : ∀ j, z j ∈ R'.obj.deg 0)
    (hdz : ∀ j, R'.obj.d (z j) = 0) (a : ι → B.obj.carrier) (ha : ∀ j, a j ∈ B.obj.deg 0)
    (hda : ∀ j, B.obj.d (a j) = 0)
    (e : ∀ j, p.hom.toAlgHom (z j) = ψ.hom.toAlgHom (a j) * c.elem j)
    {d : SimplexCategoryᵒᵖ} (σ : ι → (valueSpace M).obj d) (i : ι) :
    (theta M p h c i).app d
        (∑ j, (valueScalar (M.baseChange φ.hom) (z j) (hz j) (hdz j)).app d
          ((valuePush M φ).app d (σ j))) =
      (valueScalar (M.baseChange π.hom) (a i) (ha i) (hda i)).app d
        ((valuePush M π).app d (σ i)) := by
  rw [map_sum]
  have key : ∀ j, (theta M p h c i).app d
      ((valueScalar (M.baseChange φ.hom) (z j) (hz j) (hdz j)).app d
        ((valuePush M φ).app d (σ j))) =
      if i = j then (valueScalar (M.baseChange π.hom) (a j) (ha j) (hda j)).app d
        ((valuePush M π).app d (σ j)) else 0 := fun j => by
    change (valueCoefficient M c rfl i).app d ((valueChange M p h).app d _) = _
    refine (congrArg (fun g => (valueCoefficient M c rfl i).app d g)
      (valueChange_scalar M p h (z j) (hz j) (hdz j) ((valuePush M φ).app d (σ j)))).trans ?_
    refine Eq.trans ?_ (valueCoefficient_scalar M c rfl (a j) (ha j) (hda j) i j
      (p.hom.map_mem (hz j))
      ((p.hom.map_d (z j)).symm.trans ((congrArg _ (hdz j)).trans (map_zero _))) (e j) (σ j))
    exact congrArg (fun g => (valueCoefficient M c rfl i).app d
      ((valueScalar (M.baseChange (π ≫ ψ).hom) (p.hom.toAlgHom (z j)) (p.hom.map_mem (hz j))
        ((p.hom.map_d (z j)).symm.trans ((congrArg _ (hdz j)).trans (map_zero _)))).app d g))
      (congrArg (fun t => t.app d (σ j)) (valuePush_valueChange M p h))
  rw [Finset.sum_congr rfl fun j _ => key j, Finset.sum_ite_eq, if_pos (Finset.mem_univ i)]

section Natural

variable {S₁ S₂ S₃ : CommDGAlgCat.{u} k} {f₁ : R ⟶ S₁} {f₂ : R ⟶ S₂} {f₃ : R ⟶ S₃}

omit [Fintype ι] [DecidableEq ι] in
theorem forms_comp_apply (χ : S₁ ⟶ S₂) (χ' : S₂ ⟶ S₃) (d : SimplexCategoryᵒᵖ)
    (y : (levelAlg S₁ d).carrier) :
    ((tensorFormsHom χ').app d).hom.toAlgHom (((tensorFormsHom χ).app d).hom.toAlgHom y) =
      ((tensorFormsHom (χ ≫ χ')).app d).hom.toAlgHom y :=
  congrArg (fun t : (tensorForms S₁).obj d ⟶ (tensorForms S₃).obj d => t.hom.toAlgHom y)
    ((CommDGAlgCat.tensorMap_comp χ (𝟙 _) χ' (𝟙 _)).symm.trans
      (congrArg (CommDGAlgCat.tensorMap (χ ≫ χ')) (Category.id_comp _)))

omit [Fintype ι] [DecidableEq ι] in
theorem changeLevel_comp (χ : S₁ ⟶ S₂) (χ' : S₂ ⟶ S₃) (d : SimplexCategoryᵒᵖ)
    (x : (levelMod (M.baseChange f₁.hom) d).toDGModule.carrier) :
    changeLevel (f := f₂) (f' := f₃) M χ' d (changeLevel (f := f₁) (f' := f₂) M χ d x) =
      changeLevel (f := f₁) (f' := f₃) M (χ ≫ χ') d x := by
  change M.basis →₀ (levelAlg S₁ d).carrier at x
  exact Finsupp.ext fun l => forms_comp_apply χ χ' d (x l)

/-- Changes of values compose. -/
theorem valueChange_comp (χ : S₁ ⟶ S₂) (χ' : S₂ ⟶ S₃) (h₁ : f₁ ≫ χ = f₂) (h₂ : f₂ ≫ χ' = f₃)
    (χ'' : S₁ ⟶ S₃) (e : χ ≫ χ' = χ'') (h₃ : f₁ ≫ χ'' = f₃) :
    valueChange M χ h₁ ≫ valueChange M χ' h₂ = valueChange M χ'' h₃ := by
  subst e
  refine NatTrans.ext (funext fun d => ?_)
  ext g : 2
  refine ext_of_valueOf ((valueOf_valueChange M χ' h₂ _).trans ?_)
  refine Eq.trans ?_ (valueOf_valueChange M (χ ≫ χ') h₃ g).symm
  refine (congrArg (changeLevel M χ' d) (valueOf_valueChange M χ h₁ g)).trans ?_
  exact changeLevel_comp M χ χ' d (valueOf g)

variable {T' : CommDGAlgCat.{u} k} {ψ' : B ⟶ T'} {ι' : Type} [Fintype ι'] [DecidableEq ι']
  (c' : DegreeZeroBasis ψ'.hom ι') (χ : T ⟶ T') (hχ : ψ ≫ χ = ψ') (r : ι' → ι)
  (hr : ∀ i y, c'.coeff i (χ.hom.toAlgHom y) = c.coeff (r i) y)

include hr in
theorem levelBasis_coeff_change (i : ι') (d : SimplexCategoryᵒᵖ) (y : (levelAlg T d).carrier) :
    (levelBasis c' d).coeff i (((tensorFormsHom χ).app d).hom.toAlgHom y) =
      (levelBasis c d).coeff (r i) y := by
  change CommDGAlgCat.TensorCarrier T ((polynomialForms k).obj d) at y
  change DegreeZeroBasis.tensorFirst _ (c'.coeff i)
      (CommDGAlgCat.tensorMapLinear χ (𝟙 _) y) =
    DegreeZeroBasis.tensorFirst _ (c.coeff (r i)) y
  induction y using CommDGAlgCat.tensor_induction with
  | h0 => simp only [map_zero]
  | hadd x y hx hy => simp only [map_add, hx, hy]
  | h a b y w hy hw => exact congrArg (fun t => CommDGAlgCat.tm t w) (hr i y)

include hr in
theorem coefficientLevel_change (i : ι') (d : SimplexCategoryᵒᵖ)
    (x : (levelMod (M.baseChange (π ≫ ψ).hom) d).toDGModule.carrier) :
    coefficientLevel (f := π) M c' i d
        (changeLevel (f := π ≫ ψ) (f' := π ≫ ψ') M χ d x) =
      coefficientLevel (f := π) M c (r i) d x := by
  change M.basis →₀ (levelAlg T d).carrier at x
  exact Finsupp.ext fun l => levelBasis_coeff_change c c' χ r hr i d (x l)

include hr in
/-- Coefficients are natural in the extension. -/
theorem valueChange_valueCoefficient (i : ι') :
    valueChange M (f := π ≫ ψ) (f' := π ≫ ψ') χ (by rw [Category.assoc, hχ]) ≫
        valueCoefficient M c' rfl i = valueCoefficient M c rfl (r i) := by
  refine NatTrans.ext (funext fun d => ?_)
  ext g : 2
  refine ext_of_valueOf ((valueOf_valueCoefficient M c' rfl i _).trans ?_)
  refine (congrArg (coefficientLevel M c' i d) (valueOf_valueChange M χ _ g)).trans ?_
  refine Eq.trans ?_ (valueOf_valueCoefficient M c rfl (r i) g).symm
  exact coefficientLevel_change M c c' χ r hr i d (valueOf g)

variable {R'' : CommDGAlgCat.{u} k} {φ' : R ⟶ R''} (p' : R'' ⟶ T') (h' : φ' ≫ p' = π ≫ ψ')
  (χ₀ : R' ⟶ R'') (h₀ : φ ≫ χ₀ = φ')

include hr in
/-- The maps to the powers are natural in the extension. -/
theorem valueChange_theta (hχ : ψ ≫ χ = ψ') (hp : χ₀ ≫ p' = p ≫ χ) (i : ι') :
    valueChange M χ₀ h₀ ≫ theta M p' h' c' i = theta M p h c (r i) := by
  have e₁ : φ ≫ p ≫ χ = π ≫ ψ' := by rw [reassoc_of% h, hχ]
  have e₂ : valueChange M χ₀ h₀ ≫ valueChange M p' h' = valueChange M (p ≫ χ) e₁ :=
    valueChange_comp M χ₀ p' h₀ h' (p ≫ χ) hp e₁
  have e₃ : valueChange M p h ≫ valueChange M χ (by rw [Category.assoc, hχ]) =
      valueChange M (p ≫ χ) e₁ :=
    valueChange_comp M p χ h (by rw [Category.assoc, hχ]) (p ≫ χ) rfl e₁
  unfold theta
  rw [← Category.assoc, e₂, ← e₃, Category.assoc,
    valueChange_valueCoefficient M c c' χ hχ r hr i]

end Natural

/-- Multiplication by a unit is bijective. -/
theorem bijective_valueScalar {a b : R.obj.carrier} (ha : a ∈ R.obj.deg 0) (hda : R.obj.d a = 0)
    (hb : b ∈ R.obj.deg 0) (hdb : R.obj.d b = 0) (hab : a * b = 1) (hba : b * a = 1)
    (d : SimplexCategoryᵒᵖ) : Function.Bijective ((valueScalar M a ha hda).app d) := by
  have key : ∀ {x y : R.obj.carrier} (hx : x ∈ R.obj.deg 0) (hdx : R.obj.d x = 0)
      (hy : y ∈ R.obj.deg 0) (hdy : R.obj.d y = 0), x * y = 1 →
      ∀ g, (valueScalar M x hx hdx).app d ((valueScalar M y hy hdy).app d g) = g := by
    intro x y hx hdx hy hdy hxy g
    refine ext_of_valueOf ((valueOf_valueScalar x hx hdx _).trans ?_)
    refine (congrArg (_ • ·) (valueOf_valueScalar y hy hdy g)).trans ?_
    rw [smul_smul, ← map_mul, hxy]
    exact (congrArg (· • valueOf g) (map_one _)).trans (one_smul _ _)
  exact Function.bijective_iff_has_inverse.2 ⟨(valueScalar M b hb hdb).app d,
    key hb hdb ha hda hba, key ha hda hb hdb hab⟩

end DGModule

end DerivedGeometry

end
