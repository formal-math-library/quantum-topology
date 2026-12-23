import Canon.Lemmas.DerivedGeometry.AnimatedDG.FormsTensorContraction
import Canon.Lemmas.DerivedGeometry.AnimatedDG.FormsWeights

/-!
# Forms with coefficients in the kernel of a map of complexes

Let `f : S → T` be a map of complexes. The forms with coefficients in `S` that `f` kills fill
spheres, and when the kernel of `f` is acyclic a cycle among them that vanishes on the boundary
of the simplex is the differential of one that vanishes on the boundary.

* `DerivedGeometry.PolynomialForm.exists_kernel_faces_eq`: filling spheres in the kernel.
* `DerivedGeometry.PolynomialForm.exists_kernel_boundary_primitive`: acyclicity relative to the
  boundary.
-/

universe u

open CategoryTheory Simplicial Opposite TensorProduct

namespace DerivedGeometry.PolynomialForm

variable {k : Type u} [CommRing k] {S T : Type u} [AddCommGroup S] [Module k S] [AddCommGroup T]
  [Module k T] (f : S →ₗ[k] T)

theorem rTensor_lTensor {m n : ℕ} (g : PolynomialForm k m →ₗ[k] PolynomialForm k n)
    (x : S ⊗[k] PolynomialForm k m) :
    LinearMap.rTensor (PolynomialForm k n) f (LinearMap.lTensor S g x) =
      LinearMap.lTensor T g (LinearMap.rTensor (PolynomialForm k m) f x) :=
  (LinearMap.congr_fun (LinearMap.rTensor_comp_lTensor _ _ _) x).trans
    (LinearMap.congr_fun (LinearMap.lTensor_comp_rTensor _ _ _) x).symm

/-- The simplicial abelian group of forms with coefficients that `f` kills. -/
noncomputable def formsKernel : SimplicialObject AddCommGrpCat.{u} where
  obj a := AddCommGrpCat.of (LinearMap.ker (LinearMap.rTensor (PolynomialForm k a.unop.len) f))
  map {a b} θ := AddCommGrpCat.ofHom
    ((LinearMap.lTensor S (pullback (k := k) θ.unop.toOrderHom).toLinearMap).restrict
      fun x (hx : x ∈ LinearMap.ker _) => LinearMap.mem_ker.2 (by
        rw [rTensor_lTensor, LinearMap.mem_ker.1 hx, map_zero])).toAddMonoidHom
  map_id a := by
    ext x
    exact ConcreteCategory.congr_hom ((formsTensor k S).map_id a) x.1
  map_comp θ θ' := by
    ext x
    exact ConcreteCategory.congr_hom ((formsTensor k S).map_comp θ θ') x.1

/-- The barycentric coordinates as weights on forms that `f` kills. -/
noncomputable def formsKernelWeights : VertexWeights (formsKernel f) where
  weight n j := ((LinearMap.lTensor S (coordinateMul (k := k) j)).restrict
    fun x (hx : x ∈ LinearMap.ker (LinearMap.rTensor (PolynomialForm k n) f)) =>
      LinearMap.mem_ker.2 (by
        rw [rTensor_lTensor, LinearMap.mem_ker.1 hx, map_zero])).toAddMonoidHom
  sum_weight n := fun x => Subtype.ext
    ((AddSubmonoidClass.coe_finsetSum _ _).trans ((formsTensorWeights k S).sum_weight n x.1))
  δ_weight_self n j x := Subtype.ext ((formsTensorWeights k S).δ_weight_self n j x.1)
  δ_weight n j l x := Subtype.ext ((formsTensorWeights k S).δ_weight n j l x.1)

/-- A sphere of forms that `f` kills bounds such a form. -/
theorem exists_kernel_faces_eq {n : ℕ} {x : Fin (n + 2) → (formsTensor k S) _⦋n⦌}
    (hx : IsSphere x) (hfx : ∀ j, LinearMap.rTensor (PolynomialForm k n) f (x j) = 0) :
    ∃ y : S ⊗[k] PolynomialForm k (n + 1),
      LinearMap.rTensor (PolynomialForm k (n + 1)) f y = 0 ∧
        ∀ j, LinearMap.lTensor S (pullback (k := k) j.succAbove).toLinearMap y = x j := by
  obtain ⟨y, hy⟩ := (formsKernelWeights f).exists_faces_eq
    (x := fun j => ⟨x j, LinearMap.mem_ker.2 (hfx j)⟩) (by
      cases n with
      | zero => trivial
      | succ m => exact fun a b h => Subtype.ext (hx a b h))
  exact ⟨y.1, LinearMap.mem_ker.1 y.2, fun j => congrArg Subtype.val (hy j)⟩

variable {f} {p dS : S →ₗ[k] S} {pT dT : T →ₗ[k] T}

/-- A map of complexes commutes with the total differentials. -/
theorem rTensor_tensorD {m : ℕ} (hfd : ∀ a, f (dS a) = dT (f a)) (hfp : ∀ a, f (p a) = pT (f a))
    (x : S ⊗[k] PolynomialForm k m) :
    LinearMap.rTensor (PolynomialForm k m) f (tensorD p dS x) =
      tensorD pT dT (LinearMap.rTensor (PolynomialForm k m) f x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a w => simp [tensorD_tmul, hfd, hfp]
  | add x y hx hy => simp [hx, hy]

/-- A map of complexes commutes with the contractions. -/
theorem rTensor_tensorContraction {m : ℕ} (v : Fin (m + 1)) (hfp : ∀ a, f (p a) = pT (f a))
    (x : S ⊗[k] PolynomialForm k m) :
    LinearMap.rTensor (PolynomialForm k m) f (tensorContraction p v x) =
      tensorContraction pT v (LinearMap.rTensor (PolynomialForm k m) f x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a w => simp [tensorContraction_tmul, hfp]
  | add x y hx hy => simp [hx, hy]

/-- A constant form vanishes when it does so at a vertex. -/
theorem eq_zero_of_tmul_one {m : ℕ} {a : S} (h : a ⊗ₜ[k] (1 : PolynomialForm k m) = 0) :
    a = 0 := by
  simpa using congrArg
    ((TensorProduct.rid k S).toLinearMap ∘ₗ LinearMap.lTensor S (vertexValue 0).toLinearMap) h

/-- When the kernel of `f` is acyclic, so is the complex of forms that `f` kills and that vanish
on the boundary of the simplex. -/
theorem exists_kernel_boundary_primitive [Algebra ℚ k] (hp : ∀ a, p (p a) = a)
    (hpd : ∀ a, p (dS a) = -dS (p a)) (hd : ∀ a, dS (dS a) = 0)
    (hfd : ∀ a, f (dS a) = dT (f a)) (hfp : ∀ a, f (p a) = pT (f a))
    (hker : ∀ a, f a = 0 → dS a = 0 → ∃ c, f c = 0 ∧ dS c = a) {n : ℕ}
    {x : S ⊗[k] PolynomialForm k n} (hfx : LinearMap.rTensor (PolynomialForm k n) f x = 0)
    (hx : HasNoFaces (A := formsTensor k S) x) (hdx : tensorD p dS x = 0) :
    ∃ y : S ⊗[k] PolynomialForm k n, LinearMap.rTensor (PolynomialForm k n) f y = 0 ∧
      HasNoFaces (A := formsTensor k S) y ∧ tensorD p dS y = x := by
  induction n with
  | zero =>
    obtain ⟨a, y, ha, hda, hy, e⟩ := tensor_exists_constant_add_boundary hp hpd hd 0
      (LinearMap.ker (LinearMap.rTensor (PolynomialForm k 0) f))
      (fun z hz => LinearMap.mem_ker.2 (by
        rw [rTensor_tensorD hfd hfp, LinearMap.mem_ker.1 hz, map_zero]))
      (fun z hz => LinearMap.mem_ker.2 (by
        rw [rTensor_tensorContraction 0 hfp, LinearMap.mem_ker.1 hz, map_zero]))
      (LinearMap.mem_ker.2 hfx) hdx
    have hda' : dS a = 0 := by
      have h := congrArg ((TensorProduct.rid k S).toLinearMap ∘ₗ
        LinearMap.lTensor S (vertexValue 0).toLinearMap) hda
      simpa [tensorD_tmul, vertexValue_d] using h
    obtain ⟨c, hc, rfl⟩ := hker a (eq_zero_of_tmul_one (S := T) (m := 0) (by simpa using ha)) hda'
    refine ⟨c ⊗ₜ[k] 1 + y, ?_, trivial, ?_⟩
    · rw [map_add, LinearMap.mem_ker.1 hy, LinearMap.rTensor_tmul, hc, TensorProduct.zero_tmul,
        add_zero]
    · rw [map_add, e, tensorD_tmul, ← map_one (algebraMap (MvPolynomial (Fin 0) k)
        (PolynomialForm k 0)), d_algebraMap, gradient_one, map_zero, TensorProduct.tmul_zero,
        add_zero]
  | succ n ih =>
    let face (j : Fin (n + 2)) := LinearMap.lTensor S (pullback (k := k) j.succAbove).toLinearMap
    let K : Submodule k (S ⊗[k] PolynomialForm k (n + 1)) :=
      LinearMap.ker (LinearMap.rTensor (PolynomialForm k (n + 1)) f) ⊓
        ⨅ (j : Fin (n + 2)) (_ : j ≠ 0), LinearMap.ker (face j)
    have hK : ∀ z, z ∈ K ↔ LinearMap.rTensor (PolynomialForm k (n + 1)) f z = 0 ∧
        ∀ j, j ≠ 0 → face j z = 0 := by simp [K]
    obtain ⟨a, y, ha, -, hy, e⟩ := tensor_exists_constant_add_boundary hp hpd hd 0 K
      (fun z hz => (hK _).2 ⟨by rw [rTensor_tensorD hfd hfp, ((hK z).1 hz).1, map_zero],
        fun j hj => by rw [lTensor_pullback_tensorD, ((hK z).1 hz).2 j hj, map_zero]⟩)
      (fun z hz => (hK _).2 ⟨by rw [rTensor_tensorContraction 0 hfp, ((hK z).1 hz).1, map_zero],
        fun j hj => by
          obtain ⟨w, hw⟩ := Fin.exists_succAbove_eq (Ne.symm hj)
          have h := lTensor_pullback_tensorContraction (p := p) j.succAbove w z
          rwa [hw, ((hK z).1 hz).2 j hj, map_zero] at h⟩)
      ((hK x).2 ⟨hfx, fun j _ => hx j⟩) hdx
    obtain ⟨j₁, hj₁⟩ : ∃ j : Fin (n + 2), j ≠ 0 := exists_ne 0
    have ha₀ : a = 0 := eq_zero_of_tmul_one (m := n) (by
      simpa [face] using ((hK _).1 ha).2 j₁ hj₁)
    rw [ha₀, TensorProduct.zero_tmul, zero_add] at e
    obtain ⟨hfy, hy⟩ := (hK y).1 hy
    have hw : HasNoFaces (A := formsTensor k S) (face 0 y) := by
      cases n with
      | zero => trivial
      | succ m =>
        intro l
        refine (isSphere_faces (A := formsTensor k S) y 0 l (Fin.zero_le l)).symm.trans ?_
        show LinearMap.lTensor S _ (face l.succ y) = 0
        rw [hy _ (Fin.succ_ne_zero l), map_zero]
    obtain ⟨z', hfz', hz', hdz'⟩ := ih
      (x := face 0 y) (by rw [rTensor_lTensor, hfy, map_zero]) hw
      (by rw [← lTensor_pullback_tensorD, ← e]; exact hx 0)
    obtain ⟨u, hu₀, hu⟩ : ∃ u : Fin (n + 2) → S ⊗[k] PolynomialForm k n,
        u 0 = z' ∧ ∀ j, j ≠ 0 → u j = 0 :=
      ⟨Function.update 0 0 z', Function.update_self .., fun j hj =>
        Function.update_of_ne hj ..⟩
    obtain ⟨z, hfz, hz⟩ := exists_kernel_faces_eq f (x := u) (by
        cases n with
        | zero => trivial
        | succ m =>
          intro i j _
          have h (l : Fin (m + 3)) (i : Fin (m + 2)) : (formsTensor k S).δ i (u l) = 0 := by
            by_cases hl : l = 0
            · subst hl; rw [hu₀]; exact hz' i
            · rw [hu l hl]; exact map_zero _
          exact (h _ _).trans (h _ _).symm)
      (fun j => by
        by_cases hj : j = 0
        · subst hj; rw [hu₀, hfz']
        · rw [hu j hj, map_zero])
    refine ⟨y - tensorD p dS z, ?_, fun j => ?_, ?_⟩
    · rw [map_sub, hfy, rTensor_tensorD hfd hfp, hfz, map_zero, sub_zero]
    · show face j (y - tensorD p dS z) = 0
      rw [map_sub, lTensor_pullback_tensorD, hz]
      by_cases hj : j = 0
      · subst hj; rw [hu₀, hdz', sub_self]
      · rw [hu j hj, hy j hj, map_zero, sub_zero]
    · rw [map_sub, tensorD_tensorD hp hpd hd, sub_zero, ← e]

end DerivedGeometry.PolynomialForm
