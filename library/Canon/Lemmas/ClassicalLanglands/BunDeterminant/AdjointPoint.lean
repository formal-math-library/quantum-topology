import Canon.ClassicalLanglands.BorelTorus.Nilradical
import Canon.Lemmas.ClassicalLanglands.BunDeterminant.PointEval
import Canon.Lemmas.ClassicalLanglands.GLTwoBorelTorus
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Borel.Adjoint

/-!
# Determinants of torus points on Lie algebras

A rational point acts on the adjoint representation by conjugation. For a representation
restricted along a map of groups it acts through its image. The determinant of a point of the
torus is computed on the Lie algebra of `GL₂` and on that of its upper unipotent subgroup.

## Main statements

* `ClassicalLanglands.pointOp_adjointComodule`.
* `HopfAlgebra.GLTwoBorelTorus.det_pointOp_adjoint`, `det_pointOp_radicalComodule`.
-/

noncomputable section

universe u

open TensorProduct WithConv HopfAlgebra

namespace ClassicalLanglands

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]

/-- A point acts on a restricted representation through its image. -/
theorem pointOp_restrict {B : Type u} [CommRing B] [HopfAlgebra k B] (φ : H →ₐc[k] B)
    (V : FDComod.{u, u} k H) (g : B →ₐ[k] k) :
    pointOp (V.restrict φ.toCoalgHom) (toConv g) =
      pointOp V (toConv (g.comp (φ : H →ₐ[k] B))) := by
  refine LinearMap.ext fun v => congrArg (TensorProduct.rid k V) ?_
  exact (LinearMap.lTensor_comp_apply V g.toLinearMap
    (φ : H →ₐ[k] B).toLinearMap (V.coact v)).symm

/-- A representation on which the coaction is trivial has trivial points. -/
theorem pointOp_of_coact_eq {V : FDComod.{u, u} k H}
    (hV : ∀ v : V, V.coact v = v ⊗ₜ[k] (1 : H)) (g : WithConv (H →ₐ[k] k)) :
    pointOp V g = LinearMap.id :=
  LinearMap.ext fun v => by simp [pointOp, hV]

/-- A point acts on the adjoint representation by conjugation. -/
theorem pointOp_adjointComodule [Algebra.FiniteType k H] (g : H →ₐ[k] k)
    (ξ : PointDerivation k H) :
    pointOp (adjointComodule k H) (toConv g) ξ = PointDerivation.adjoint g ξ :=
  convAction_adjointComodule_point g ξ

end ClassicalLanglands

/-- The determinant of an endomorphism that is diagonal in given coordinates. -/
theorem LinearMap.det_eq_prod_of_coordinates {k V ι : Type*} [Field k] [AddCommGroup V]
    [Module k V] [Fintype ι] [DecidableEq ι] (c : V →ₗ[k] ι → k) (hc : Function.Bijective c)
    (T : V →ₗ[k] V) (w : ι → k) (h : ∀ v i, c (T v) i = w i * c v i) :
    LinearMap.det T = ∏ i, w i := by
  let b := Module.Basis.ofEquivFun (LinearEquiv.ofBijective c hc)
  rw [← LinearMap.det_toMatrix b T, ← Matrix.det_diagonal]
  congr 1
  ext i j
  rw [LinearMap.toMatrix_apply, Matrix.diagonal_apply]
  show c (T (b j)) i = _
  rw [h, show c (b j) = Pi.single j 1 from by
    simp [b, Module.Basis.coe_ofEquivFun]]
  rcases eq_or_ne i j with rfl | hij
  · simp
  · simp [hij]

/-- Evaluation of the second factor commutes with a subspace inclusion in the first. -/
theorem Submodule.subtype_rid_lTensor {k M B : Type*} [CommRing k] [AddCommGroup M] [Module k M]
    [AddCommGroup B] [Module k B] (W : Submodule k M) (g : B →ₗ[k] k) (z : W ⊗[k] B) :
    W.subtype (TensorProduct.rid k W (g.lTensor W z)) =
      TensorProduct.rid k M (g.lTensor M (W.subtype.rTensor B z)) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul x a => simp

open ClassicalLanglands

namespace HopfAlgebra.GLTwoBorelTorus

open HopfPoint

variable {k : Type} [Field k] [IsAlgClosed k]

/-- The four entries of a tangent vector of `GL₂`. -/
def entryHom : PointDerivation k (G k) →ₗ[k] (Fin 2 × Fin 2 → k) where
  toFun ξ p := entry p.1 p.2 ξ
  map_add' ξ η := funext fun p => by simp [entry]
  map_smul' c ξ := funext fun p => by simp [entry]

omit [IsAlgClosed k] in
theorem bijective_entryHom : Function.Bijective (entryHom (k := k)) :=
  ⟨fun _ _ h => ext_entry fun i j => congrFun h (i, j),
    fun f => ⟨ofTangent (Matrix.of fun i j => f (i, j)),
      funext fun p => entry_ofTangent _ p.1 p.2⟩⟩

/-- A point of the diagonal torus has determinant one on `Lie GL₂`. -/
theorem det_pointOp_adjoint (s : Multiplicative (ℤ × ℤ) →* k) :
    LinearMap.det (pointOp ((adjointComodule k (G k)).restrict (glTwo k).torus.toCoalgHom)
      (toConv (AddMonoidAlgebra.lift k k (ℤ × ℤ) s))) = 1 := by
  rw [pointOp_restrict]
  refine (LinearMap.det_eq_prod_of_coordinates entryHom bijective_entryHom _
    (fun p => s (Multiplicative.ofAdd (e p.1 - e p.2))) fun ξ p => ?_).trans ?_
  · refine (congrArg (entry p.1 p.2) (pointOp_adjointComodule _ ξ)).trans ?_
    exact entry_adjoint s ξ p.1 p.2
  · rw [← map_prod, ← ofAdd_sum]
    simp [Fintype.sum_prod_type, Fin.sum_univ_two]

/-- The upper tangent vector lies in `n`. -/
theorem unitTangent_mem_radicalLie : unitTangent (k := k) 0 1 ∈ (glTwo k).radicalLie := by
  rw [BorelTorus.mem_radicalLie]
  intro a ha
  have hspan : a ∈ Ideal.span ((Algebra.TensorProduct.includeRight : GLTwo k →ₐ[k] G k) ''
      {(GLTwo.x 1 0 : GLTwo k), GLTwo.x 0 0 - 1, GLTwo.x 1 1 - 1}) := by
    rwa [show (glTwo k).radical = upperUnipotent k from rfl, upperUnipotent, Ideal.map_span] at ha
  have hξ : ∀ i j, PointDerivation.toForm k (G k) (unitTangent (k := k) 0 1)
      ((1 : k) ⊗ₜ[k] GLTwo.x i j) = if 0 = i ∧ 1 = j then 1 else 0 := fun i j =>
    entry_unitTangent i j 0 1
  refine (Submodule.span_induction (p := fun b _ => Coalgebra.counit (R := k) b = 0 ∧
    PointDerivation.toForm k (G k) (unitTangent (k := k) 0 1) b = 0) ?_ ⟨by simp, by simp⟩
    (fun x y _ _ hx hy => ⟨by simp [hx.1, hy.1], by simp [hx.2, hy.2]⟩)
    (fun c x _ hx => ⟨by simp [Bialgebra.counit_mul, hx.1], by
      simp [PointDerivation.toForm_mul, hx.1, hx.2]⟩) hspan).2
  have h1 : PointDerivation.toForm k (G k) (unitTangent (k := k) 0 1)
      ((1 : k) ⊗ₜ[k] (1 : GLTwo k)) = 0 := PointDerivation.toForm_one _
  rintro _ ⟨_, rfl | rfl | rfl, rfl⟩ <;>
    simp [GLTwo.counit_x, TensorProduct.tmul_sub, hξ, h1]

/-- A point of the diagonal torus acts on `n` of `GL₂` by the root `(1, -1)`. -/
theorem det_pointOp_radicalComodule (s : Multiplicative (ℤ × ℤ) →* k) :
    LinearMap.det (pointOp (glTwo k).radicalComodule
      (toConv (AddMonoidAlgebra.lift k k (ℤ × ℤ) s))) = s (Multiplicative.ofAdd (1, -1)) := by
  let c : (glTwo k).radicalLie →ₗ[k] Fin 1 → k :=
    LinearMap.pi fun _ => (LinearMap.proj (0, 1)).comp (entryHom.comp (glTwo k).radicalLie.subtype)
  have hzero : ∀ ξ ∈ (glTwo k).radicalLie, entry 1 0 ξ = 0 ∧ entry 0 0 ξ = 0 ∧ entry 1 1 ξ = 0 :=
    fun ξ hξ => by
    rw [BorelTorus.mem_radicalLie] at hξ
    have h1 : PointDerivation.toForm k (G k) ξ ((1 : k) ⊗ₜ[k] (1 : GLTwo k)) = 0 :=
      PointDerivation.toForm_one ξ
    refine ⟨hξ _ (Ideal.mem_map_of_mem _ (Ideal.subset_span (by simp))), ?_, ?_⟩
    · simpa [Algebra.TensorProduct.includeRight_apply, TensorProduct.tmul_sub, h1, entry] using
        hξ _ (Ideal.mem_map_of_mem _ (Ideal.subset_span (show GLTwo.x 0 0 - 1 ∈ _ by simp)))
    · simpa [Algebra.TensorProduct.includeRight_apply, TensorProduct.tmul_sub, h1, entry] using
        hξ _ (Ideal.mem_map_of_mem _ (Ideal.subset_span (show GLTwo.x 1 1 - 1 ∈ _ by simp)))
  have hc : Function.Bijective c := by
    refine ⟨fun ξ η h => Subtype.ext (ext_entry fun i j => ?_), fun f =>
      ⟨f 0 • ⟨_, unitTangent_mem_radicalLie⟩, funext fun i => ?_⟩⟩
    · have h01 : entry 0 1 (ξ : PointDerivation k (G k)) = entry 0 1 η.1 := congrFun h 0
      obtain ⟨a, b, c⟩ := hzero ξ ξ.2
      obtain ⟨a', b', c'⟩ := hzero η η.2
      fin_cases i <;> fin_cases j <;> simp_all
    · obtain rfl := Subsingleton.elim i 0
      show entry 0 1 (f 0 • unitTangent (k := k) 0 1) = f 0
      rw [← one_mul (f 0)]
      simpa [entry, mul_comm] using congrArg (f 0 * ·) (entry_unitTangent (k := k) 0 1 0 1)
  refine (LinearMap.det_eq_prod_of_coordinates c hc _
    (fun _ => s (Multiplicative.ofAdd (1, -1))) fun ξ _ => ?_).trans (by simp)
  have hsub : (glTwo k).radicalLie.subtype (show (glTwo k).radicalLie from
      pointOp (glTwo k).radicalComodule (toConv (AddMonoidAlgebra.lift k k (ℤ × ℤ) s)) ξ) =
      PointDerivation.adjoint ((glTwo k).torusPoint s) ξ.1 := by
    refine Eq.trans ?_ (pointOp_adjointComodule ((glTwo k).torusPoint s) ξ.1)
    refine Eq.trans ?_ (LinearMap.congr_fun (pointOp_restrict (glTwo k).torus
      (adjointComodule k (G k)) (AddMonoidAlgebra.lift k k (ℤ × ℤ) s)) ξ.1)
    refine Eq.trans ?_ (congrArg (fun z => TensorProduct.rid k (PointDerivation k (G k))
      ((AddMonoidAlgebra.lift k k (ℤ × ℤ) s).toLinearMap.lTensor _ z))
        (FDComod.rTensor_subtype_sub_coact ((adjointComodule k (G k)).restrict (glTwo k).torus.toCoalgHom)
          (glTwo k).radicalLie (glTwo k).radicalLie_coact_mem ξ))
    exact Submodule.subtype_rid_lTensor (glTwo k).radicalLie
      (AddMonoidAlgebra.lift k k (ℤ × ℤ) s).toLinearMap ((glTwo k).radicalComodule.coact ξ)
  show entry 0 1 ((glTwo k).radicalLie.subtype (show (glTwo k).radicalLie from
      pointOp (glTwo k).radicalComodule (toConv (AddMonoidAlgebra.lift k k (ℤ × ℤ) s)) ξ)) =
    _ * entry 0 1 ξ.1
  rw [hsub, entry_adjoint]
  simp [e]

end HopfAlgebra.GLTwoBorelTorus


end
