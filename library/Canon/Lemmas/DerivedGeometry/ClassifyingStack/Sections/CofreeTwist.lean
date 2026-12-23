import Canon.Lemmas.DerivedGeometry.ClassifyingStack.TwistQuasiIso

/-!
# A cofree complex twisted by the points

Let `ε : M → W` be a map of complexes of vector spaces from a complex of comodules to one with
trivial coaction.  A point `g` over an algebra `S` gives the map of extensions of scalars that is
the action of `g` followed by `ε`.  These maps commute with the maps of extensions of scalars of
trivial torsors when the points are related by translation.

## Main definitions and results

* `DerivedGeometry.ComoduleComplex.cofreeHom`, with `cofreeHom_toExtension`;
* `DerivedGeometry.ComoduleComplex.cofreeHom_naturality`.
-/

universe u

open CategoryTheory
open scoped TensorProduct

noncomputable section

namespace DerivedGeometry.ComoduleComplex

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [Bialgebra k H]
  {M W : ComoduleComplex k H} {R S : CommAlgCat.{u} k}

/-- A point acts trivially on a trivial coaction. -/
theorem twist_of_trivial (hW : ∀ w, W.toComod.coact w = w ⊗ₜ[k] (1 : H)) (g : H →ₐ[k] S)
    (w : W.toComod.carrier) : W.twist g w = W.toExtension S w := by
  rw [twist_apply, hW, evalTensor_tmul, map_one, one_smul]

variable (ε : M.toComod.carrier →ₗ[k] W.toComod.carrier)
  (hε : ∀ {n : ℤ} {x : M.toComod.carrier}, x ∈ M.deg n → ε x ∈ W.deg n)
  (hd : ∀ x, ε (M.diff x) = W.diff (ε x))

variable (S) in
/-- The extension of scalars of a map of complexes of vector spaces. -/
def linearExtension : M.extension S ⟶ W.extension S :=
  M.extensionHom (W.toExtension S ∘ₗ ε) (fun {_ _} hx => W.toExtension_mem S (hε hx))
    fun x => (congrArg (W.toExtension S) (hd x)).trans (W.toExtension_diff S (ε x))

theorem linearExtension_toExtension (x : M.toComod.carrier) :
    (linearExtension S ε hε hd).toLinearMap (M.toExtension S x) = W.toExtension S (ε x) :=
  M.extensionHom_toExtension (W.toExtension S ∘ₗ ε) (fun {_ _} hx => W.toExtension_mem S (hε hx))
    (fun x => (congrArg (W.toExtension S) (hd x)).trans (W.toExtension_diff S (ε x))) x

/-- The extension of a linear map on evaluated tensors. -/
theorem linearExtension_evalTensor (g : H →ₐ[k] S) (t : M.toComod.carrier ⊗[k] H) :
    (linearExtension S ε hε hd).toLinearMap (M.evalTensor g t) =
      W.evalTensor g (ε.rTensor H t) := by
  let T : ((Σ n, M.IndexIn n) →₀ S) →ₗ[S] ((Σ n, W.IndexIn n) →₀ S) :=
    (linearExtension S ε hε hd).toLinearMap
  change T (M.evalTensor g t) = _
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul y h =>
    rw [LinearMap.rTensor_tmul, evalTensor_tmul, evalTensor_tmul, map_smul]
    exact congrArg (g h • ·) (linearExtension_toExtension ε hε hd y)
  | add t t' ht ht' => simp only [map_add, ht, ht']

/-- The action of a point followed by `ε`. -/
def cofreeHom (g : H →ₐ[k] S) : M.extension S ⟶ W.extension S :=
  M.twistEnd g ≫ linearExtension S ε hε hd

theorem cofreeHom_toExtension (g : H →ₐ[k] S) (x : M.toComod.carrier) :
    (cofreeHom ε hε hd g).toLinearMap (M.toExtension S x) =
      W.evalTensor g (ε.rTensor H (M.toComod.coact x)) :=
  (congrArg (linearExtension S ε hε hd).toLinearMap (M.twistEnd_toExtension g x)).trans
    (linearExtension_evalTensor ε hε hd g _)

/-- At the unit point it is the extension of `ε`. -/
theorem cofreeHom_one :
    cofreeHom ε hε hd (WithConv.ofConv (1 : WithConv (H →ₐ[k] S))) =
      linearExtension S ε hε hd := by
  rw [cofreeHom, twistEnd_one, Category.id_comp]

/-- A map of dg modules commutes with the scalars. -/
theorem map_smul_of_hom {A : DGAlgCat.{u} k} {P Q : DGModule A} (φ : P ⟶ Q)
    (a : A.carrier) (x : P.carrier) : φ.toLinearMap (a • x) = a • φ.toLinearMap x :=
  φ.toLinearMap.map_smul a x

/-- A scalar extension of a map that preserves the generators acts on evaluated tensors by
the composite point. -/
theorem map_evalTensor (f : R ⟶ S) (g : H →ₐ[k] R)
    (G : W.extension R ⟶ (W.extension S).restrictScalars (CommDGAlgCat.ofAlgebraMap f.hom).hom)
    (hG : ∀ w, G.toLinearMap (W.toExtension R w) = W.toExtension S w)
    (t : W.toComod.carrier ⊗[k] H) :
    G.toLinearMap (W.evalTensor g t) = W.evalTensor (f.hom.comp g) t := by
  let G₀ : ((Σ n, W.IndexIn n) →₀ R) →+ ((Σ n, W.IndexIn n) →₀ S) :=
    G.toLinearMap.toAddMonoidHom
  change G₀ (W.evalTensor g t) = _
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul y a =>
    rw [evalTensor_tmul, evalTensor_tmul]
    exact (map_smul_of_hom G (g a) _).trans (congrArg (fun z : (Σ n, W.IndexIn n) →₀ S => f.hom (g a) • z) (hG y))
  | add t t' ht ht' => simp only [map_add, ht, ht']

/-- The maps commute with the maps of extensions of scalars along a map of algebras `f` and a
point `e` when `g' * e = f ∘ g`. -/
theorem cofreeHom_naturality (f : R ⟶ S) (g : H →ₐ[k] R) (e g' : H →ₐ[k] S)
    (h : WithConv.toConv g' * WithConv.toConv e = WithConv.toConv (f.hom.comp g))
    (F : M.extension R ⟶ (M.extension S).restrictScalars (CommDGAlgCat.ofAlgebraMap f.hom).hom)
    (hF : ∀ x, F.toLinearMap (M.toExtension R x) = M.twist e x)
    (G : W.extension R ⟶ (W.extension S).restrictScalars (CommDGAlgCat.ofAlgebraMap f.hom).hom)
    (hG : ∀ w, G.toLinearMap (W.toExtension R w) = W.toExtension S w) :
    F ≫ DGModule.restrictHom (CommDGAlgCat.ofAlgebraMap f.hom).hom (cofreeHom ε hε hd g') =
      cofreeHom ε hε hd g ≫ G := by
  refine extension_hom_ext fun x => ?_
  refine Eq.trans ?_ ((congrArg G.toLinearMap (cofreeHom_toExtension ε hε hd g x)).trans
    (map_evalTensor f g G hG _)).symm
  let T : (M.extension S).carrier → (W.extension S).carrier :=
    (cofreeHom ε hε hd g').toLinearMap
  refine (congrArg T ((hF x).trans (M.twistEnd_toExtension e x).symm)).trans ?_
  have key := congrArg (fun Φ : M.extension S ⟶ M.extension S =>
    (linearExtension S ε hε hd).toLinearMap (Φ.toLinearMap (M.toExtension S x)))
    (M.twistEnd_comp e g')
  refine key.trans ?_
  rw [h]
  exact (congrArg (linearExtension S ε hε hd).toLinearMap (M.twistEnd_toExtension _ x)).trans
    (linearExtension_evalTensor ε hε hd _ _)

end DerivedGeometry.ComoduleComplex
