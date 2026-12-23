import Canon.Lemmas.DerivedGeometry.AnimatedDG.MappingInvariance

/-!
# Surjections give Kan fibrations of mapping spaces

For a map `S → T` of commutative dg algebras over a `ℚ`-algebra that is surjective in positive
degrees and a semifree `R`, the map from the maps `R → S ⊗ Ω(Δ^•)` to the maps `R → T ⊗ Ω(Δ^•)`
is a Kan fibration: the forms that the map kills fill horns, and those that vanish on a horn form
an acyclic complex.  In degree zero only cycles have to be lifted, and a cycle that vanishes on a
horn is a boundary.

* `DerivedGeometry.PolynomialForm.exists_kernel_horn_primitive`: the acyclicity.
* `DerivedGeometry.fibration_mapsPostcomp_of_surjective_pos`: the fibration.
* `DerivedGeometry.fibration_mapsPostcomp`: the case of a surjection.
-/

universe u v

open CategoryTheory Opposite Simplicial SimplicialCategory DirectSum TensorProduct
open HomotopicalAlgebra SSet.modelCategoryQuillen

namespace DerivedGeometry

namespace PolynomialForm

variable {k : Type u} [CommRing k] {S T : Type u} [AddCommGroup S] [Module k S] [AddCommGroup T]
  [Module k T] {f : S →ₗ[k] T} {p dS : S →ₗ[k] S} {pT dT : T →ₗ[k] T}

/-- The forms that `f` kills and that vanish on all faces but the one opposite `v` form an
acyclic complex. -/
theorem exists_kernel_horn_primitive [Algebra ℚ k] (hp : ∀ a, p (p a) = a)
    (hpd : ∀ a, p (dS a) = -dS (p a)) (hd : ∀ a, dS (dS a) = 0)
    (hfd : ∀ a, f (dS a) = dT (f a)) (hfp : ∀ a, f (p a) = pT (f a)) {n : ℕ} (v : Fin (n + 2))
    {x : S ⊗[k] PolynomialForm k (n + 1)}
    (hfx : LinearMap.rTensor (PolynomialForm k (n + 1)) f x = 0)
    (hx : ∀ j, j ≠ v → LinearMap.lTensor S (pullback (k := k) j.succAbove).toLinearMap x = 0)
    (hdx : tensorD p dS x = 0) :
    ∃ y : S ⊗[k] PolynomialForm k (n + 1),
      LinearMap.rTensor (PolynomialForm k (n + 1)) f y = 0 ∧
        (∀ j, j ≠ v → LinearMap.lTensor S (pullback (k := k) j.succAbove).toLinearMap y = 0) ∧
          tensorD p dS y = x := by
  let K : Submodule k (S ⊗[k] PolynomialForm k (n + 1)) :=
    LinearMap.ker (LinearMap.rTensor (PolynomialForm k (n + 1)) f) ⊓
      ⨅ (j : Fin (n + 2)) (_ : j ≠ v),
        LinearMap.ker (LinearMap.lTensor S (pullback (k := k) j.succAbove).toLinearMap)
  have hK : ∀ z, z ∈ K ↔ LinearMap.rTensor (PolynomialForm k (n + 1)) f z = 0 ∧
      ∀ j, j ≠ v → LinearMap.lTensor S (pullback (k := k) j.succAbove).toLinearMap z = 0 := by
    simp [K]
  obtain ⟨a, y, ha, -, hy, e⟩ := tensor_exists_constant_add_boundary hp hpd hd v K
    (fun z hz => (hK _).2 ⟨by rw [rTensor_tensorD hfd hfp, ((hK z).1 hz).1, map_zero],
      fun j hj => by rw [lTensor_pullback_tensorD, ((hK z).1 hz).2 j hj, map_zero]⟩)
    (fun z hz => (hK _).2 ⟨by rw [rTensor_tensorContraction v hfp, ((hK z).1 hz).1, map_zero],
      fun j hj => by
        obtain ⟨w, hw⟩ := Fin.exists_succAbove_eq (Ne.symm hj)
        have h := lTensor_pullback_tensorContraction (p := p) j.succAbove w z
        rwa [hw, ((hK z).1 hz).2 j hj, map_zero] at h⟩)
    ((hK x).2 ⟨hfx, hx⟩) hdx
  obtain ⟨j, hj⟩ : ∃ j : Fin (n + 2), j ≠ v := exists_ne v
  have ha₀ : a = 0 := eq_zero_of_tmul_one (m := n) (by simpa using ((hK _).1 ha).2 j hj)
  refine ⟨y, ((hK y).1 hy).1, ((hK y).1 hy).2, ?_⟩
  rw [e, ha₀, TensorProduct.zero_tmul, zero_add]

/-- A horn of forms that `f` kills has a filler that `f` kills. -/
theorem exists_kernel_horn_eq {n : ℕ} {v : Fin (n + 2)}
    {x : Fin (n + 2) → (formsTensor k S) _⦋n⦌} (hx : IsHorn v x)
    (hfx : ∀ j, LinearMap.rTensor (PolynomialForm k n) f (x j) = 0) :
    ∃ y : S ⊗[k] PolynomialForm k (n + 1),
      LinearMap.rTensor (PolynomialForm k (n + 1)) f y = 0 ∧
        ∀ j, j ≠ v → LinearMap.lTensor S (pullback (k := k) j.succAbove).toLinearMap y = x j := by
  obtain ⟨y, hy⟩ := exists_horn_eq (A := formsKernel f) (k := v)
    (x := fun j => ⟨x j, LinearMap.mem_ker.2 (hfx j)⟩) (by
      cases n with
      | zero => trivial
      | succ m => exact fun a b h h₁ h₂ => Subtype.ext (hx a b h h₁ h₂))
  exact ⟨y.1, LinearMap.mem_ker.1 y.2, fun j hj => congrArg Subtype.val (hy j hj)⟩

end PolynomialForm

variable {k : Type u} [CommRing k] {R S T : CommDGAlgCat.{u} k} (f : S ⟶ T)

/-- An element of `T ⊗ Ω(Δⁿ⁺¹)` with compatible lifts on the faces of a horn has a lift. -/
theorem exists_horn_preimage {n : ℕ} (v : Fin (n + 2)) {N : ℤ}
    {t : ((tensorForms T).obj (op ⦋n + 1⦌)).obj.carrier}
    (ht : t ∈ ((tensorForms T).obj (op ⦋n + 1⦌)).obj.deg N)
    (hft : t ∈ LinearMap.range ((tensorFormsHom f).app (op ⦋n + 1⦌)).hom.toAlgHom.toLinearMap)
    {x : Fin (n + 2) → formsPart S N _⦋n⦌} (hx : IsHorn v x)
    (hxt : ∀ j, j ≠ v → ((tensorFormsHom f).app (op ⦋n⦌)).hom.toAlgHom (x j).1 =
      ((tensorForms T).map (SimplexCategory.δ j).op).hom.toAlgHom t) :
    ∃ b ∈ ((tensorForms S).obj (op ⦋n + 1⦌)).obj.deg N,
      ((tensorFormsHom f).app (op ⦋n + 1⦌)).hom.toAlgHom b = t ∧
        ∀ j, j ≠ v →
          ((tensorForms S).map (SimplexCategory.δ j).op).hom.toAlgHom b = (x j).1 := by
  classical
  obtain ⟨s, hs⟩ : ∃ s, LinearMap.rTensor (PolynomialForm k (n + 1)) f.hom.toAlgHom.toLinearMap s =
      formsCoefficients T (n + 1) t := by
    obtain ⟨s, rfl⟩ := hft
    exact ⟨_, (formsCoefficients_tensorFormsHom f s).symm⟩
  let z : Fin (n + 2) → (PolynomialForm.formsTensor k S.obj.carrier) _⦋n⦌ := fun j =>
    if j = v then 0 else formsCoefficients S n (x j).1 - LinearMap.lTensor S.obj.carrier
      (PolynomialForm.pullback (k := k) j.succAbove).toLinearMap s
  have hz : ∀ j, j ≠ v → z j = formsCoefficients S n (x j).1 - LinearMap.lTensor S.obj.carrier
      (PolynomialForm.pullback (k := k) j.succAbove).toLinearMap s := fun j hj => if_neg hj
  obtain ⟨y, hfy, hy⟩ := PolynomialForm.exists_kernel_horn_eq
    (f := f.hom.toAlgHom.toLinearMap) (v := v) (x := z) (by
      cases n with
      | zero => trivial
      | succ m =>
        intro a b hab hb ha
        rw [hz _ hb, hz _ ha]
        show LinearMap.lTensor S.obj.carrier
            (PolynomialForm.pullback (k := k) a.succAbove).toLinearMap (_ - _) =
          LinearMap.lTensor S.obj.carrier
            (PolynomialForm.pullback (k := k) b.succAbove).toLinearMap (_ - _)
        rw [map_sub, map_sub]
        have h₁ := congrArg (fun w => formsCoefficients S m w.1) (hx a b hab hb ha)
        have h₂ := isSphere_faces (A := PolynomialForm.formsTensor k S.obj.carrier) s a b hab
        exact congrArg₂ (· - ·)
          ((formsCoefficients_δ S a _).symm.trans (h₁.trans (formsCoefficients_δ S b _))) h₂)
    (fun j => by
      by_cases hj : j = v
      · rw [show z j = 0 from if_pos hj]
        exact map_zero _
      · rw [hz j hj]
        refine (map_sub _ _ _).trans (sub_eq_zero.2 ?_)
        rw [← formsCoefficients_tensorFormsHom, hxt j hj, formsCoefficients_δ, ← hs]
        exact (PolynomialForm.rTensor_lTensor _ _ _).symm)
  obtain ⟨b, hb⟩ := (formsCoefficients S (n + 1)).surjective (s + y)
  refine ⟨(decompose ((tensorForms S).obj (op ⦋n + 1⦌)).obj.deg b N).1,
    (decompose ((tensorForms S).obj (op ⦋n + 1⦌)).obj.deg b N).2, ?_, fun j hj => ?_⟩
  · rw [CommDGAlgCat.map_decompose]
    have h : ((tensorFormsHom f).app (op ⦋n + 1⦌)).hom.toAlgHom b = t := by
      apply (formsCoefficients T (n + 1)).injective
      rw [formsCoefficients_tensorFormsHom, hb, map_add, hfy, add_zero, hs]
    rw [h, decompose_of_mem_same _ ht]
  · rw [CommDGAlgCat.map_decompose]
    have h : ((tensorForms S).map (SimplexCategory.δ j).op).hom.toAlgHom b = (x j).1 := by
      apply (formsCoefficients S n).injective
      rw [formsCoefficients_δ, hb, map_add, hy j hj]
      rw [hz j hj]
      exact add_sub_cancel _ _
    rw [h, decompose_of_mem_same _ (x j).2]

variable [Algebra ℚ k]

/-- The kernel of `S ⊗ Ω → T ⊗ Ω` and of restriction to a horn is acyclic. -/
theorem exists_horn_kernel_primitive_maps {n : ℕ} (v : Fin (n + 2)) {m : ℤ}
    {b : ((tensorForms S).obj (op ⦋n + 1⦌)).obj.carrier}
    (hb : b ∈ ((tensorForms S).obj (op ⦋n + 1⦌)).obj.deg (m - 1))
    (hfb : ((tensorFormsHom f).app (op ⦋n + 1⦌)).hom.toAlgHom b = 0)
    (hvb : ∀ j, j ≠ v → ((tensorForms S).map (SimplexCategory.δ j).op).hom.toAlgHom b = 0)
    (hdb : ((tensorForms S).obj (op ⦋n + 1⦌)).obj.d b = 0) :
    ∃ c ∈ ((tensorForms S).obj (op ⦋n + 1⦌)).obj.deg m,
      ((tensorFormsHom f).app (op ⦋n + 1⦌)).hom.toAlgHom c = 0 ∧
        (∀ j, j ≠ v → ((tensorForms S).map (SimplexCategory.δ j).op).hom.toAlgHom c = 0) ∧
          ((tensorForms S).obj (op ⦋n + 1⦌)).obj.d c = b := by
  obtain ⟨y, hfy, hy, e⟩ := PolynomialForm.exists_kernel_horn_primitive
    (f := f.hom.toAlgHom.toLinearMap) (pT := CommDGAlgCat.degreeSign T) (dT := T.obj.d)
    CommDGAlgCat.degreeSign_degreeSign CommDGAlgCat.degreeSign_d S.obj.d_d f.hom.map_d
    (CommDGAlgCat.map_degreeSign f) v (x := formsCoefficients S (n + 1) b)
    (by rw [← formsCoefficients_tensorFormsHom, hfb, map_zero])
    (fun j hj => by rw [← formsCoefficients_δ, hvb j hj, map_zero])
    (by rw [← formsCoefficients_d, hdb, map_zero])
  obtain ⟨y, rfl⟩ := (formsCoefficients S (n + 1)).surjective y
  rw [← formsCoefficients_d] at e
  refine ⟨(decompose ((tensorForms S).obj (op ⦋n + 1⦌)).obj.deg y m).1,
    (decompose ((tensorForms S).obj (op ⦋n + 1⦌)).obj.deg y m).2, ?_, fun j hj => ?_, ?_⟩
  · rw [CommDGAlgCat.map_decompose]
    have h : ((tensorFormsHom f).app (op ⦋n + 1⦌)).hom.toAlgHom y = 0 := by
      apply (formsCoefficients T (n + 1)).injective
      rw [formsCoefficients_tensorFormsHom, hfy, map_zero]
    rw [h, decompose_zero]
    rfl
  · rw [CommDGAlgCat.map_decompose]
    have h : ((tensorForms S).map (SimplexCategory.δ j).op).hom.toAlgHom y = 0 := by
      apply (formsCoefficients S n).injective
      rw [formsCoefficients_δ, hy j hj, map_zero]
    rw [h, decompose_zero]
    rfl
  · rw [CommDGAlgCat.d_decompose, (formsCoefficients S (n + 1)).injective e,
      decompose_of_mem_same _ hb]

omit [Algebra ℚ k] in
/-- Forms of positive total degree have preimages under a map surjective in positive degrees. -/
theorem mem_range_tensorFormsHom (hsurj : ∀ (m : ℕ), ∀ t ∈ T.obj.deg ((m : ℤ) + 1),
      ∃ s, f.hom.toAlgHom s = t) {n : ℕ} {N : ℤ} (hN : 0 < N)
    {t : ((tensorForms T).obj (op ⦋n⦌)).obj.carrier}
    (ht : t ∈ ((tensorForms T).obj (op ⦋n⦌)).obj.deg N) :
    t ∈ LinearMap.range ((tensorFormsHom f).app (op ⦋n⦌)).hom.toAlgHom.toLinearMap := by
  induction ht using Submodule.span_induction with
  | zero => exact zero_mem _
  | add _ _ _ _ hx hy => exact add_mem hx hy
  | smul c _ _ hx => exact Submodule.smul_mem _ c hx
  | mem x hx =>
    obtain ⟨i, j, a, b, hij, ha, hb, rfl⟩ := hx
    obtain rfl | ⟨p, rfl, -⟩ := PolynomialForm.mem_deg_iff.1 hb
    · exact ⟨0, (map_zero _).trans (CommDGAlgCat.tm_zero a).symm⟩
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, i = (m : ℤ) + 1 := ⟨(i - 1).toNat, by omega⟩
    obtain ⟨s, rfl⟩ := hsurj m a ha
    exact ⟨CommDGAlgCat.tm s b, rfl⟩

/-- A cycle of degree zero on the simplex lifts to an element with given faces on a horn that are
cycles. -/
theorem exists_horn_preimage_cycle (hsurj : ∀ (m : ℕ), ∀ t ∈ T.obj.deg ((m : ℤ) + 1),
      ∃ s, f.hom.toAlgHom s = t) {n : ℕ} (v : Fin (n + 2))
    {N : ℤ} (hN : N = 0)
    {t : ((tensorForms T).obj (op ⦋n + 1⦌)).obj.carrier}
    (ht : t ∈ ((tensorForms T).obj (op ⦋n + 1⦌)).obj.deg N)
    (hdt : ((tensorForms T).obj (op ⦋n + 1⦌)).obj.d t = 0)
    {x : Fin (n + 2) → formsPart S N _⦋n⦌} (hx : IsHorn v x)
    (hdx : ∀ j, j ≠ v → ((tensorForms S).obj (op ⦋n⦌)).obj.d (x j).1 = 0)
    (hxt : ∀ j, j ≠ v → ((tensorFormsHom f).app (op ⦋n⦌)).hom.toAlgHom (x j).1 =
      ((tensorForms T).map (SimplexCategory.δ j).op).hom.toAlgHom t) :
    ∃ b ∈ ((tensorForms S).obj (op ⦋n + 1⦌)).obj.deg N,
      ((tensorFormsHom f).app (op ⦋n + 1⦌)).hom.toAlgHom b = t ∧
        ∀ j, j ≠ v →
          ((tensorForms S).map (SimplexCategory.δ j).op).hom.toAlgHom b = (x j).1 := by
  subst hN
  classical
  let F := ((tensorFormsHom f).app (op ⦋n + 1⦌)).hom
  obtain ⟨y, hy⟩ := exists_horn_eq hx
  have hy' : ∀ j, j ≠ v → ((tensorForms S).map (SimplexCategory.δ j).op).hom.toAlgHom y.1 =
      (x j).1 := fun j hj ↦ congrArg Subtype.val (hy j hj)
  -- a filler that is a cycle
  obtain ⟨c, hc, hc₀, hdc⟩ := exists_horn_primitive S v (m := 0)
    (((tensorForms S).obj (op ⦋n + 1⦌)).obj.d_mem y.2)
    (fun j hj => by
      rw [((tensorForms S).map (SimplexCategory.δ j).op).hom.map_d, hy' j hj, hdx j hj])
    (((tensorForms S).obj (op ⦋n + 1⦌)).obj.d_d _)
  have he : ∀ j, j ≠ v → ((tensorForms T).map (SimplexCategory.δ j).op).hom.toAlgHom
      (t - F.toAlgHom (y.1 - c)) = 0 := fun j hj => by
    have h := congrArg (fun g : (tensorForms S).obj (op ⦋n + 1⦌) ⟶ (tensorForms T).obj (op ⦋n⦌) =>
      g.hom.toAlgHom (y.1 - c)) ((tensorFormsHom f).naturality (SimplexCategory.δ j).op)
    refine (map_sub _ _ _).trans (sub_eq_zero.2 ((hxt j hj).symm.trans (Eq.trans ?_ h)))
    refine congrArg ((tensorFormsHom f).app (op ⦋n⦌)).hom.toAlgHom ?_
    refine ((map_sub _ _ _).trans ?_).symm
    exact (congrArg₂ (· - ·) (hy' j hj) (hc₀ j hj)).trans (sub_zero _)
  -- the error is the boundary of an element that vanishes on the horn, which lifts
  obtain ⟨w, hw, hw₀, hdw⟩ := exists_horn_primitive T v (m := 1)
    (by rw [sub_self]; exact sub_mem ht (F.map_mem (sub_mem y.2 hc))) he
    (by rw [map_sub, hdt, ← F.map_d, map_sub, hdc, sub_self, map_zero, sub_zero])
  obtain ⟨z, hz, hFz, hz₀⟩ := exists_horn_preimage f v hw
    (mem_range_tensorFormsHom f hsurj Int.one_pos hw) (x := 0) (by
      cases n with
      | zero => trivial
      | succ m => exact fun _ _ _ _ _ => (map_zero _).trans (map_zero _).symm)
    (fun j hj => (map_zero _).trans (hw₀ j hj).symm)
  refine ⟨y.1 - c + ((tensorForms S).obj (op ⦋n + 1⦌)).obj.d z,
    add_mem (sub_mem y.2 hc) (by simpa using ((tensorForms S).obj (op ⦋n + 1⦌)).obj.d_mem hz),
    ?_, fun j hj => ?_⟩
  · rw [map_add, F.map_d, hFz, hdw, add_sub_cancel]
  · rw [map_add, map_sub, hy' j hj, hc₀ j hj, sub_zero,
      ((tensorForms S).map (SimplexCategory.δ j).op).hom.map_d, hz₀ j hj]
    exact (congrArg ((x j).1 + ·) (map_zero _)).trans (add_zero _)

/-- A map that is surjective in positive degrees gives a Kan fibration of mapping spaces out of a
semifree algebra. -/
theorem fibration_mapsPostcomp_of_surjective_pos (hR : IsSemifree R)
    (hsurj : ∀ (m : ℕ), ∀ t ∈ T.obj.deg ((m : ℤ) + 1), ∃ s, f.hom.toAlgHom s = t) :
    Fibration (mapsPostcomp R f) := by
  obtain ⟨G⟩ := FreeGenerators.nonempty_of_isSemifree hR
  rw [fibration_iff]
  intro _ _ _ hJ
  simp only [J, MorphismProperty.iSup_iff] at hJ
  obtain ⟨n, ⟨v⟩⟩ := hJ
  refine ⟨fun {b t} sq => ?_⟩
  let g (j : {j // j ≠ v}) : R ⟶ (tensorForms S).obj (op ⦋n⦌) :=
    mapsUnderFormsEquiv R S _ (SSet.yonedaEquiv (SSet.horn.ι v j.1 j.2 ≫ b))
  have hgt (j : {j // j ≠ v}) : g j ≫ (tensorFormsHom f).app _ =
      mapsUnderFormsEquiv R T _ (SSet.yonedaEquiv t) ≫
        (tensorForms T).map (SimplexCategory.δ j.1).op := by
    show mapsUnderFormsEquiv R S _ _ ≫ _ = _
    rw [← mapsUnderFormsEquiv_postcomp, ← mapsUnderFormsEquiv_map, ← SSet.yonedaEquiv_comp,
      Category.assoc, sq.w, ← Category.assoc, SSet.horn.ι_ι,
      SSet.stdSimplex.yonedaEquiv_δ_comp]
    rfl
  let C : Option {j // j ≠ v} → CommDGAlgCat.{u} k := fun o =>
    o.elim ((tensorForms T).obj (op ⦋n + 1⦌)) fun _ => (tensorForms S).obj (op ⦋n⦌)
  let φ : ∀ o, (tensorForms S).obj (op ⦋n + 1⦌) ⟶ C o := fun o =>
    match o with
    | none => (tensorFormsHom f).app _
    | some j => (tensorForms S).map (SimplexCategory.δ j.1).op
  let g' : ∀ o, R ⟶ C o := fun o =>
    match o with
    | none => mapsUnderFormsEquiv R T _ (SSet.yonedaEquiv t)
    | some j => g j
  obtain ⟨h, hh⟩ := G.exists_lift φ g'
    (fun i => by
      let x : Fin (n + 2) → formsPart S (G.degree i : ℤ) _⦋n⦌ := fun j =>
        if hj : j ≠ v then ⟨(g ⟨j, hj⟩).hom.toAlgHom (G.gen i), (g _).hom.map_mem (G.gen_mem i)⟩
        else 0
      have hxj (j : Fin (n + 2)) (hj : j ≠ v) : x j =
          ⟨(g ⟨j, hj⟩).hom.toAlgHom (G.gen i), (g _).hom.map_mem (G.gen_mem i)⟩ := dif_pos hj
      have hx : IsHorn v x := by
        cases n with
        | zero => trivial
        | succ m =>
          intro a c hac hc ha
          have h := congrArg SSet.yonedaEquiv ((SSet.horn.IsCompatible.of_hom b)
            a.castSucc c.succ ha hc (Fin.castSucc_lt_succ_iff.2 hac))
          rw [SSet.stdSimplex.yonedaEquiv_δ_comp, SSet.stdSimplex.yonedaEquiv_δ_comp] at h
          simp only [Fin.pred_succ, Fin.castPred_castSucc] at h
          have h' := congrArg (mapsUnderFormsEquiv R S (op ⦋m⦌)) h
          simp only [SimplicialObject.δ, mapsUnderFormsEquiv_map] at h'
          rw [hxj _ ha, hxj _ hc]
          exact Subtype.ext (congrArg
            (fun s : R ⟶ (tensorForms S).obj (op ⦋m⦌) => s.hom.toAlgHom (G.gen i)) h').symm
      have hxt : ∀ j, j ≠ v → ((tensorFormsHom f).app (op ⦋n⦌)).hom.toAlgHom (x j).1 =
          ((tensorForms T).map (SimplexCategory.δ j).op).hom.toAlgHom
            ((g' none).hom.toAlgHom (G.gen i)) := fun j hj => by
        rw [hxj j hj]
        exact congrArg (fun s : R ⟶ _ => s.hom.toAlgHom (G.gen i)) (hgt ⟨j, hj⟩)
      obtain ⟨y, hy, hfy, hjy⟩ : ∃ y ∈ ((tensorForms S).obj (op ⦋n + 1⦌)).obj.deg (G.degree i : ℤ),
          ((tensorFormsHom f).app (op ⦋n + 1⦌)).hom.toAlgHom y = (g' none).hom.toAlgHom (G.gen i) ∧
            ∀ j, j ≠ v →
              ((tensorForms S).map (SimplexCategory.δ j).op).hom.toAlgHom y = (x j).1 := by
        rcases Nat.eq_zero_or_pos (G.degree i) with hi | hi
        · have hd : R.obj.d (G.gen i) = 0 :=
            G.eq_zero_of_neg (by omega : (G.degree i : ℤ) - 1 < 0) (R.obj.d_mem (G.gen_mem i))
          have hdt : ∀ {A : CommDGAlgCat.{u} k} (φ : R ⟶ A),
              A.obj.d (φ.hom.toAlgHom (G.gen i)) = 0 :=
            fun φ => by rw [← φ.hom.map_d, hd, map_zero]
          have hdx : ∀ j, j ≠ v → ((tensorForms S).obj (op ⦋n⦌)).obj.d (x j).1 = 0 := fun j hj => by
            rw [hxj j hj]
            exact hdt _
          exact exists_horn_preimage_cycle f hsurj v (by omega)
            ((g' none).hom.map_mem (G.gen_mem i)) (hdt _) hx hdx hxt
        · exact exists_horn_preimage f v ((g' none).hom.map_mem (G.gen_mem i))
            (mem_range_tensorFormsHom f hsurj (Int.natCast_pos.2 hi)
              ((g' none).hom.map_mem (G.gen_mem i))) hx hxt
      refine ⟨y, hy, fun o => ?_⟩
      cases o with
      | none => exact hfy
      | some j => exact (hjy j.1 j.2).trans (congrArg Subtype.val (hxj j.1 j.2)))
    (fun m y hy hy₀ hdy => by
      obtain ⟨c, hc, hfc, hjc, hdc⟩ := exists_horn_kernel_primitive_maps f v hy (hy₀ none)
        (fun j hj => hy₀ (some ⟨j, hj⟩)) hdy
      refine ⟨c, hc, fun o => ?_, hdc⟩
      cases o with
      | none => exact hfc
      | some j => exact hjc j.1 j.2)
  refine CommSq.HasLift.mk'
    { l := SSet.yonedaEquiv.symm ((mapsUnderFormsEquiv R S _).symm h)
      fac_left := SSet.horn.hom_ext' fun j hj => SSet.yonedaEquiv.injective ?_
      fac_right := SSet.yonedaEquiv.injective ?_ }
  · rw [← Category.assoc, SSet.horn.ι_ι, SSet.stdSimplex.yonedaEquiv_δ_comp,
      Equiv.apply_symm_apply]
    apply (mapsUnderFormsEquiv R S (op ⦋n⦌)).injective
    rw [SimplicialObject.δ, mapsUnderFormsEquiv_map, Equiv.apply_symm_apply]
    exact hh (some ⟨j, hj⟩)
  · rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    apply (mapsUnderFormsEquiv R T (op ⦋n + 1⦌)).injective
    rw [mapsUnderFormsEquiv_postcomp, Equiv.apply_symm_apply]
    exact hh none

/-- A surjection gives a Kan fibration of mapping spaces out of a semifree algebra. -/
theorem fibration_mapsPostcomp (hR : IsSemifree R)
    (hsurj : Function.Surjective f.hom.toAlgHom) : Fibration (mapsPostcomp R f) :=
  fibration_mapsPostcomp_of_surjective_pos f hR fun _ t _ => hsurj t

end DerivedGeometry
