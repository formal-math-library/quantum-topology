import Canon.Lemmas.DerivedGeometry.FlatDescent.DescentEffective
import Canon.Lemmas.DerivedGeometry.FlatDescent.PushoutBaseChange
import Canon.Lemmas.DerivedGeometry.FlatDescent.VertexCoboundary

/-!
# Descent data of a cosimplicial diagram of modules over a map of rings

Let a functor `F` send the simplices into the category of a coherent diagram of modules, let the
homology rings of degree zero at its values be algebras over a ring `R`, and let `coeff` be a map
to that at `⦋0⦌` from an `R`-algebra `S` such that the first coface and `coeff` at the first
vertex exhibit the ring of `⦋n + 1⦌` as a pushout of `S` and that of `⦋n⦌`, the first cofaces
acting by base change on homology.  Then the homology groups form descent data along `S`.  When
`S` is faithfully flat their alternating complexes are exact in positive degrees, and when it is
flat the group at `⦋0⦌` is the base change of the kernel of the first coboundary.

## Main definitions and results

* `DerivedGeometry.ModuleDiagram.PushoutSystem`, with `cosimplicial`, `descentEquiv`,
  `isDescentDatum`;
* `DerivedGeometry.ModuleDiagram.PushoutSystem.hasExactVertexHomology`;
* `DerivedGeometry.ModuleDiagram.PushoutSystem.isSemilinearBaseChange`: effectivity;
* `DerivedGeometry.ModuleDiagram.PushoutSystem.exact_of_isSemilinearBaseChange`: augmentations.
-/

universe u

open CategoryTheory Opposite Simplicial TensorProduct CoherentNerve
  AlgebraicTopology.AlternatingCofaceMapComplex

namespace DerivedGeometry.ModuleDiagram

variable {k : Type u} [CommRing k] {P : Type u} [Category.{u} P] (D : ModuleDiagram k P)
  (F : SmallSimplex.{u} ⥤ P)

/-- Algebras over `R` on the homology rings of degree zero and a map to that at `⦋0⦌` from an
`R`-algebra `S`, pushouts along it at the first vertex and the first coface, for which the first
cofaces act by base change on homology. -/
structure PushoutSystem {R S : Type u} [CommRing R] [CommRing S] (base : R →+* S) where
  /-- The structure maps. -/
  scalars : ∀ Δ : SimplexCategory, R →+* D.zeroRing (F.obj (AsSmall.up.obj Δ))
  /-- They are natural. -/
  zeroMap_scalars : ∀ {Δ Δ' : SimplexCategory} (f : Δ ⟶ Δ') (r : R),
    D.zeroMap (simplexArrow F f) (scalars Δ r) = scalars Δ' r
  /-- The map from `S` to the ring at `⦋0⦌`. -/
  coeff : S →+* D.zeroRing (F.obj (smallSimplex 0))
  /-- It is one over `R`. -/
  coeff_base : ∀ r, coeff (base r) = scalars ⦋0⦌ r
  /-- The squares on the first vertex and the first coface are pushouts. -/
  isPushout : ∀ n : ℕ, IsPushout (CommRingCat.ofHom base) (CommRingCat.ofHom (scalars ⦋n⦌))
    (CommRingCat.ofHom ((D.zeroMap (simplexArrow F (firstVertex (n + 1)))).comp coeff))
    (CommRingCat.ofHom (D.zeroMap (simplexArrow F (SimplexCategory.δ (0 : Fin (n + 2))))))
  /-- The first cofaces act by base change. -/
  isSemilinearBaseChange_δ_zero : ∀ (n : ℕ) (e : ℤ),
    (D.homologyMap (simplexArrow F (SimplexCategory.δ (0 : Fin (n + 2)))) e).IsSemilinearBaseChange

namespace PushoutSystem

variable {D F} {R S : Type u} [CommRing R] [CommRing S] {base : R →+* S} [Algebra ℚ k]
  (h : D.PushoutSystem F base)

/-- The scalars of `S` on the homology of a simplex, through its first vertex. -/
@[reducible] noncomputable def coeffModule (e : ℤ) (n : ℕ) :
    Module S (D.homologyGroup (F.obj (smallSimplex n)) e) :=
  Module.compHom _ ((D.zeroMap (simplexArrow F (firstVertex n))).comp h.coeff)

/-- The homology of a simplex as a module over `R`. -/
noncomputable def homologyObj (Δ : SimplexCategory) (e : ℤ) : ModuleCat.{u} R :=
  @ModuleCat.of R _ (D.homologyGroup (F.obj (AsSmall.up.obj Δ)) e) _
    (Module.compHom _ (h.scalars Δ))

/-- The map on homology of a map of simplices, linear over `R`. -/
noncomputable def homologyHom {Δ Δ' : SimplexCategory} (f : Δ ⟶ Δ') (e : ℤ) :
    h.homologyObj Δ e ⟶ h.homologyObj Δ' e :=
  ModuleCat.ofHom (X := h.homologyObj Δ e) (Y := h.homologyObj Δ' e)
    { toFun := fun x => D.homologyMap (simplexArrow F f) e x
      map_add' := map_add (D.homologyMap (simplexArrow F f) e)
      map_smul' := fun r x => ((D.homologyMap (simplexArrow F f) e).map_smulₛₗ _ x).trans
        (congrArg (fun c => c • D.homologyMap (simplexArrow F f) e x) (h.zeroMap_scalars f r)) }

/-- The homology groups as a cosimplicial module. -/
noncomputable def cosimplicial (e : ℤ) : CosimplicialObject (ModuleCat.{u} R) where
  obj Δ := h.homologyObj Δ e
  map f := h.homologyHom f e
  map_id Δ := ModuleCat.hom_ext (LinearMap.ext fun x => by
    show D.homologyMap (simplexArrow F (𝟙 Δ)) e x = x
    rw [show simplexArrow F (𝟙 Δ) = 𝟙 _ from
      (congrArg F.map (AsSmall.up.map_id Δ)).trans (F.map_id _)]
    exact D.homologyMap_id _ e x)
  map_comp f g := ModuleCat.hom_ext (LinearMap.ext fun x => by
    show D.homologyMap (simplexArrow F (f ≫ g)) e x =
      D.homologyMap (simplexArrow F g) e (D.homologyMap (simplexArrow F f) e x)
    rw [show simplexArrow F (f ≫ g) = simplexArrow F f ≫ simplexArrow F g from
      (congrArg F.map (AsSmall.up.map_comp f g)).trans (F.map_comp _ _)]
    exact D.homologyMap_comp _ _ e x)

/-- The differential of the cosimplicial module is the coboundary. -/
theorem objD_cosimplicial_apply (e : ℤ) (n : ℕ) (x : (h.cosimplicial e).obj ⦋n⦌) :
    (objD (h.cosimplicial e) n).hom x = D.homologyCoboundary F e n x := by
  simp only [objD, ModuleCat.hom_sum, ModuleCat.hom_zsmul, LinearMap.coe_sum, Finset.sum_apply,
    LinearMap.smul_apply]
  exact Eq.symm ((AddMonoidHom.finsetSum_apply _ _ _).trans (Finset.sum_congr rfl fun i _ => rfl))

/-- The first coface, semilinear over the structure map of `⦋0⦌`. -/
noncomputable def coface (e : ℤ) (n : ℕ) :
    letI := h.coeffModule e (n + 1)
    ((h.cosimplicial e).obj ⦋n⦌) →ₛₗ[base]
      D.homologyGroup (F.obj (smallSimplex (n + 1))) e :=
  letI := h.coeffModule e (n + 1)
  { toFun := D.homologyMap (simplexArrow F (SimplexCategory.δ (0 : Fin (n + 2)))) e
    map_add' := map_add _
    map_smul' := fun r x =>
      ((D.homologyMap (simplexArrow F (SimplexCategory.δ (0 : Fin (n + 2)))) e).map_smulₛₗ
          _ x).trans
        (congrArg (· • D.homologyMap (simplexArrow F (SimplexCategory.δ (0 : Fin (n + 2)))) e x)
          ((h.zeroMap_scalars _ r).trans ((h.zeroMap_scalars (firstVertex (n + 1)) r).symm.trans
            (congrArg _ (h.coeff_base r).symm)))) }

/-- The first coface is a base change along the structure map of `⦋0⦌`. -/
theorem isSemilinearBaseChange_coface (e : ℤ) (n : ℕ) :
    letI := h.coeffModule e (n + 1)
    (h.coface e n).IsSemilinearBaseChange := by
  let := h.coeffModule e (n + 1)
  let : Module R (D.homologyGroup (F.obj (smallSimplex n)) e) := Module.compHom _ (h.scalars ⦋n⦌)
  exact (h.isSemilinearBaseChange_δ_zero n e).of_isPushout (fun _ _ => rfl) (fun _ _ => rfl)
    (h.isPushout n) (h.coface e n) fun _ => rfl

/-- The isomorphisms of the descent datum: `s ⊗ x ↦ v₀(s) • δ₀ x`. -/
noncomputable def descentEquiv (e : ℤ) (n : ℕ) :
    letI := base.toAlgebra
    S ⊗[R] ((h.cosimplicial e).obj ⦋n⦌) ≃ₗ[R]
      ((h.cosimplicial e).obj ⦋n + 1⦌) :=
  letI := base.toAlgebra
  letI := h.coeffModule e (n + 1)
  letI : Module S ((h.cosimplicial e).obj ⦋n + 1⦌) :=
    h.coeffModule e (n + 1)
  AddEquiv.toLinearEquiv (AddEquiv.ofBijective (h.coface e n).tensorLift
    ((LinearMap.isSemilinearBaseChange_iff _).1 (h.isSemilinearBaseChange_coface e n)))
    fun r x => by
      induction x using TensorProduct.induction_on with
      | zero => simp
      | tmul s m =>
        rw [TensorProduct.smul_tmul']
        show D.zeroMap (simplexArrow F (firstVertex (n + 1))) (h.coeff (base r * s)) •
            h.coface e n m = h.scalars ⦋n + 1⦌ r •
              (D.zeroMap (simplexArrow F (firstVertex (n + 1))) (h.coeff s) • h.coface e n m)
        rw [map_mul, map_mul, h.coeff_base, h.zeroMap_scalars, mul_smul]
      | add x y hx hy => simp only [smul_add, map_add, hx, hy]

/-- The value of the isomorphisms on a pure tensor. -/
theorem descentEquiv_tmul (e : ℤ) (n : ℕ) (s : S)
    (x : D.homologyGroup (F.obj (smallSimplex n)) e) :
    letI := base.toAlgebra
    h.descentEquiv e n (s ⊗ₜ[R] (show (h.cosimplicial e).obj ⦋n⦌ from x)) =
      (D.zeroMap (simplexArrow F (firstVertex (n + 1))) (h.coeff s) •
        D.homologyMap (simplexArrow F (SimplexCategory.δ (0 : Fin (n + 2)))) e x :
          D.homologyGroup (F.obj (smallSimplex (n + 1))) e) :=
  rfl

/-- The homology groups form a descent datum. -/
theorem isDescentDatum (e : ℤ) :
    letI := base.toAlgebra
    IsDescentDatum (fun n => h.descentEquiv e n) := by
  let := base.toAlgebra
  intro n i y
  induction y using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul s x =>
    let δi := simplexArrow F (SimplexCategory.δ i)
    let δs := simplexArrow F (SimplexCategory.δ i.succ)
    let x' : D.homologyGroup (F.obj (smallSimplex n)) e := x
    show D.zeroMap (simplexArrow F (firstVertex (n + 2))) (h.coeff s) •
        D.homologyMap (simplexArrow F (SimplexCategory.δ (0 : Fin (n + 3)))) e
          (D.homologyMap δi e x') =
      D.homologyMap δs e (D.zeroMap (simplexArrow F (firstVertex (n + 1))) (h.coeff s) •
        D.homologyMap (simplexArrow F (SimplexCategory.δ (0 : Fin (n + 2)))) e x')
    rw [LinearMap.map_smulₛₗ, ← D.zeroMap_comp, ← D.homologyMap_comp, ← D.homologyMap_comp]
    have h₁ : firstVertex (n + 1) ≫ SimplexCategory.δ i.succ = firstVertex (n + 2) :=
      SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ =>
        Fin.succ_succAbove_zero i))
    have h₂ : SimplexCategory.δ i ≫ SimplexCategory.δ (0 : Fin (n + 3)) =
        SimplexCategory.δ (0 : Fin (n + 2)) ≫ SimplexCategory.δ i.succ :=
      (SimplexCategory.δ_comp_δ (Fin.zero_le i)).symm
    rw [show δi ≫ simplexArrow F (SimplexCategory.δ (0 : Fin (n + 3))) =
        simplexArrow F (SimplexCategory.δ (0 : Fin (n + 2))) ≫ δs from
      (F.map_comp _ _).symm.trans ((congrArg F.map ((AsSmall.up.map_comp _ _).symm.trans
        ((congrArg AsSmall.up.map h₂).trans (AsSmall.up.map_comp _ _)))).trans (F.map_comp _ _))]
    rw [show simplexArrow F (firstVertex (n + 1)) ≫ δs = simplexArrow F (firstVertex (n + 2)) from
      (F.map_comp _ _).symm.trans (congrArg F.map
        ((AsSmall.up.map_comp _ _).symm.trans (congrArg AsSmall.up.map h₁)))]

/-- Back at `⦋0⦌` the isomorphism is the scalar product. -/
theorem σ_descentEquiv (e : ℤ) (s : S)
    (x : D.homologyGroup (F.obj (smallSimplex 0)) e) :
    letI := base.toAlgebra
    ((h.cosimplicial e).σ (0 : Fin 1)).hom
        (h.descentEquiv e 0 (s ⊗ₜ[R] (show (h.cosimplicial e).obj ⦋0⦌ from x))) =
      (h.coeff s • x : D.homologyGroup (F.obj (smallSimplex 0)) e) := by
  let := base.toAlgebra
  show D.homologyMap (simplexArrow F (SimplexCategory.σ (0 : Fin 1))) e
      (D.zeroMap (simplexArrow F (firstVertex 1)) (h.coeff s) •
        D.homologyMap (simplexArrow F (SimplexCategory.δ (0 : Fin 2))) e x) = h.coeff s • x
  rw [LinearMap.map_smulₛₗ, ← D.zeroMap_comp, ← D.homologyMap_comp,
    show simplexArrow F (firstVertex 1) ≫ simplexArrow F (SimplexCategory.σ (0 : Fin 1)) = 𝟙 _ from
      (F.map_comp _ _).symm.trans ((congrArg F.map ((AsSmall.up.map_comp _ _).symm.trans
        ((congrArg AsSmall.up.map (Subsingleton.elim _ (𝟙 _))).trans
          (AsSmall.up.map_id _)))).trans (F.map_id _)),
    show simplexArrow F (SimplexCategory.δ (0 : Fin 2)) ≫
        simplexArrow F (SimplexCategory.σ (0 : Fin 1)) = 𝟙 _ from
      (F.map_comp _ _).symm.trans ((congrArg F.map ((AsSmall.up.map_comp _ _).symm.trans
        ((congrArg AsSmall.up.map (Subsingleton.elim _ (𝟙 _))).trans
          (AsSmall.up.map_id _)))).trans (F.map_id _)),
    D.zeroMap_id, D.homologyMap_id]

include h in
/-- Along a faithfully flat structure map the homology of the vertices is exact. -/
theorem hasExactVertexHomology (hR : base.FaithfullyFlat) :
    (D.complex.comap F).HasExactVertexHomology := by
  let := base.toAlgebra
  have : Module.FaithfullyFlat R S := hR
  intro e s x hx hdx
  obtain ⟨c, rfl⟩ := D.exists_vertexCycle_eq _ e x hx
  rw [D.comap_vertexCoboundary_vertexCycle F] at hdx
  replace hdx := (D.mk_cycleCoboundary F e (s + 1) c).symm.trans
    ((D.exists_d_eq_vertexCycle_iff _ e _).1 hdx)
  replace hdx := (h.objD_cosimplicial_apply e (s + 1) (QuotientAddGroup.mk c)).trans hdx
  obtain ⟨a, ha⟩ := ((h.isDescentDatum e).exact s _).1 hdx
  obtain ⟨b, rfl⟩ :=
    QuotientAddGroup.mk_surjective (show D.homologyGroup (F.obj (smallSimplex s)) e from a)
  refine ⟨D.vertexCycle _ e b, D.differential_vertexCycle _ e b, ?_⟩
  obtain ⟨y, hy⟩ := (D.exists_d_eq_vertexCycle_iff _ e (c - D.cycleCoboundary F e s b)).2 (by
    rw [QuotientAddGroup.mk_sub, D.mk_cycleCoboundary F]
    exact sub_eq_zero.2
      (((h.objD_cosimplicial_apply e s (QuotientAddGroup.mk b)).symm.trans ha).symm))
  exact ⟨y, hy.trans ((map_sub (D.vertexCycle _ e) _ _).trans
    (congrArg (_ - ·) (D.comap_vertexCoboundary_vertexCycle F e s b).symm))⟩

variable {N : Type u} [AddCommGroup N] [Module R N]

/-- The scalars of `S` on the homology at `⦋0⦌`. -/
@[reducible] noncomputable def zeroModule (e : ℤ) :
    Module S (D.homologyGroup (F.obj (smallSimplex 0)) e) :=
  Module.compHom _ h.coeff

/-- Effectivity: a map that identifies its source with the kernel of the first coboundary is a
base change along a flat structure map. -/
theorem isSemilinearBaseChange {e : ℤ}
    (f : letI := h.zeroModule e; N →ₛₗ[base] D.homologyGroup (F.obj (smallSimplex 0)) e)
    (hR : base.Flat) (hf : Function.Injective f)
    (hker : ∀ x, D.homologyCoboundary F e 0 x = 0 ↔ x ∈ Set.range f) :
    letI := h.zeroModule e
    f.IsSemilinearBaseChange := by
  let := h.zeroModule e
  let := base.toAlgebra
  have : Module.Flat R S := hR
  let : Module S ((h.cosimplicial e).obj ⦋0⦌) := h.zeroModule e
  have : IsScalarTower R S ((h.cosimplicial e).obj ⦋0⦌) :=
    IsScalarTower.of_algebraMap_smul fun r x =>
      congrArg (· • (show D.homologyGroup (F.obj (smallSimplex 0)) e from x)) (h.coeff_base r)
  let f' : N →ₗ[R] (h.cosimplicial e).obj ⦋0⦌ :=
    { toFun := f, map_add' := map_add f, map_smul' := fun r a =>
        Eq.trans (f.map_smulₛₗ r a) (congrArg (fun c => c • f a) (h.coeff_base r)) }
  have hb : IsBaseChange S f' := (h.isDescentDatum e).isBaseChange
    (fun s x => h.σ_descentEquiv e s x) hf
    fun x => by rw [h.objD_cosimplicial_apply]; exact hker x
  refine (LinearMap.isSemilinearBaseChange_iff f).2
    ((congrArg Function.Bijective (funext fun y => ?_)).mp hb.equiv.bijective)
  induction y using TensorProduct.induction_on with
  | zero => exact (map_zero hb.equiv).trans (map_zero f.tensorLift).symm
  | tmul s a => exact hb.equiv_tmul s a
  | add x y hx hy =>
    exact (map_add hb.equiv x y).trans
      ((congrArg₂ (· + ·) hx hy).trans (map_add f.tensorLift x y).symm)

/-- An augmentation by a base change along a faithfully flat structure map is injective and its
image is the kernel of the first coboundary. -/
theorem exact_of_isSemilinearBaseChange {e : ℤ}
    (f : letI := h.zeroModule e; N →ₛₗ[base] D.homologyGroup (F.obj (smallSimplex 0)) e)
    (hR : base.FaithfullyFlat) (hf : letI := h.zeroModule e; f.IsSemilinearBaseChange)
    (hf₀ : ∀ a, D.homologyCoboundary F e 0 (f a) = 0) :
    Function.Injective f ∧ ∀ x, D.homologyCoboundary F e 0 x = 0 → x ∈ Set.range f := by
  let := h.zeroModule e
  let := base.toAlgebra
  have : Module.FaithfullyFlat R S := hR
  let f' : N →ₗ[R] (h.cosimplicial e).obj ⦋0⦌ :=
    { toFun := f, map_add' := map_add f, map_smul' := fun r a =>
        Eq.trans (f.map_smulₛₗ r a) (congrArg (fun c => c • f a) (h.coeff_base r)) }
  have hb : Function.Bijective fun y : S ⊗[R] N =>
      ((h.cosimplicial e).σ (0 : Fin 1)).hom
        (h.descentEquiv e 0 (f'.lTensor S y)) := by
    refine (congrArg Function.Bijective (funext fun y => ?_)).mp
      ((LinearMap.isSemilinearBaseChange_iff f).1 hf)
    induction y using TensorProduct.induction_on with
    | zero => simp only [map_zero]; rfl
    | tmul s a => exact (h.σ_descentEquiv e s (f a)).symm
    | add a b ha hb => simp only [map_add, ha, hb]; rfl
  obtain ⟨hinj, hex⟩ := (h.isDescentDatum e).exact_of_bijective f'
    (LinearMap.ext fun a => (h.objD_cosimplicial_apply e 0 (f a)).trans (hf₀ a)) hb
  exact ⟨hinj, fun x hx => (hex x).1 ((h.objD_cosimplicial_apply e 0 x).trans hx)⟩

end PushoutSystem

end DerivedGeometry.ModuleDiagram
