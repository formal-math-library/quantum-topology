import Canon.Lemmas.DerivedGeometry.DGModule.Basic
import Canon.Lemmas.DerivedGeometry.SupportConditions.GradedFamily
import Canon.Lemmas.DerivedGeometry.SupportConditions.GlobalObjects.ExteriorMap
import Canon.Lemmas.DerivedGeometry.SupportConditions.GlobalObjects.FunctorialKoszul

/-!
# The Koszul dual on a basis

For a basis of the operators the Koszul dual of a graded module with operators is that of the
graded module over the polynomial algebra: a family indexed by subsets goes to the sum of the
increasing products of the basis elements tensor its members.

## Main definitions and results

* `DerivedGeometry.SupportConditions.GradedAction.toFamily`: the graded family of a basis.
* `DerivedGeometry.SupportConditions.GradedAction.fromFamilies`: the map from families.
* `DerivedGeometry.SupportConditions.GradedAction.bijective_fromFamilies`.
* `DerivedGeometry.SupportConditions.GradedAction.basisHom`: the map of dg modules.
-/

universe u

open CategoryTheory DirectSum TensorProduct

/-- An additive map commuting with the actions, the degrees and the differentials, as a map. -/
noncomputable def DerivedGeometry.DGModule.homOfAddHom {k : Type u} [CommRing k]
    {A : DGAlgCat.{u} k} {M N : DerivedGeometry.DGModule A} (f : M.carrier →+ N.carrier)
    (hsmul : ∀ (a : A.carrier) x, f (a • x) = a • f x)
    (hmem : ∀ {n x}, x ∈ M.deg n → f x ∈ N.deg n) (hd : ∀ x, f (M.d x) = N.d (f x)) : M ⟶ N :=
  ⟨{ toFun := f, map_add' := f.map_add, map_smul' := hsmul }, hmem, hd⟩

namespace DerivedGeometry.SupportConditions.GradedAction

variable {C E : Type u} [CommRing C] [AddCommGroup E] [Module C E] {n : ℕ}
  (F : GradedAction C E) (b : Module.Basis (Fin n) C E)

/-- The graded family given by a basis. -/
noncomputable abbrev toFamily : GradedFamily C n where
  obj := F.obj
  x i m := F.act m (b i)
  x_comm i j m v := F.act_comm m (b i) (b j) v

/-- A property of the sum of the family is checked on the pieces. -/
theorem total_induction {P : (F.toFamily b).Total → Prop} (z : (F.toFamily b).Total)
    (of : ∀ m v, P ((F.toFamily b).of m v)) (add : ∀ x y, P x → P y → P (x + y)) : P z := by
  have hz : z ∈ ⨆ m, (F.toFamily b).grading.piece m :=
    (F.toFamily b).grading.isInternal.submodule_iSup_eq_top ▸ Submodule.mem_top
  refine Submodule.iSup_induction _ (motive := P) hz (fun m w hw => ?_) ?_ add
  · obtain ⟨v, rfl⟩ := hw
    exact of m v
  · simpa using of 0 0

/-- The sum of the pieces of the family is that of the graded module. -/
noncomputable def fromTotal : (F.toFamily b).Total →ₗ[C] F.Total :=
  DirectSum.toModule C ℤ F.Total fun m => F.of m

theorem fromTotal_of (m : ℤ) (v : (F.toFamily b).obj m) :
    F.fromTotal b ((F.toFamily b).of m v) = F.of m v :=
  DirectSum.toModule_lof C (M := fun m => (F.toFamily b).obj m) m v

theorem fromTotal_X_smul (i : Fin n) (z : (F.toFamily b).Total) :
    F.fromTotal b ((MvPolynomial.X i : MvPolynomial (Fin n) C) • z) =
      F.actTotal (b i) (F.fromTotal b z) := by
  induction z using F.total_induction b with
  | of m v =>
    rw [GradedFamily.X_smul_of, fromTotal_of, fromTotal_of, actTotal_of]
  | add z z' hz hz' => rw [smul_add, map_add, map_add, map_add, hz, hz']

theorem bijective_fromTotal : Function.Bijective (F.fromTotal b) := by
  let g : F.Total →ₗ[C] (F.toFamily b).Total :=
    DirectSum.toModule C ℤ _ fun m => (F.toFamily b).of m
  have hg : ∀ m (v : F.obj m), g (F.of m v) = (F.toFamily b).of m v :=
    fun m v => DirectSum.toModule_lof C (M := fun m => F.obj m) m v
  refine Function.bijective_iff_has_inverse.2 ⟨g, fun z => ?_, fun z => ?_⟩
  · induction z using F.total_induction b with
    | of m v => rw [fromTotal_of, hg]
    | add z z' hz hz' => rw [map_add, map_add, hz, hz']
  · induction z using DirectSum.induction_on with
    | zero => rw [map_zero, map_zero]
    | of m v => exact (congrArg (F.fromTotal b) (hg m v)).trans (F.fromTotal_of b m v)
    | add z z' hz hz' => rw [map_add, map_add, hz, hz']

/-- The increasing product of the basis elements in a set. -/
noncomputable def monomial (s : Finset (Fin n)) : ExteriorAlgebra C E :=
  ((s.sort (· ≤ ·)).map fun i => ExteriorAlgebra.ι C (b i)).prod

theorem monomial_empty : monomial b (∅ : Finset (Fin n)) = 1 := by
  simp [monomial]

theorem monomial_insert_min {a : Fin n} {s : Finset (Fin n)} (ha : ∀ x ∈ s, a < x) :
    monomial b (insert a s) = ExteriorAlgebra.ι C (b a) * monomial b s := by
  rw [monomial, Finset.sort_insert _ (fun x hx => (ha x hx).le) (fun h => lt_irrefl a (ha a h)),
    List.map_cons, List.prod_cons]
  rfl

theorem monomial_mem (s : Finset (Fin n)) : monomial b s ∈ ⋀[C]^s.card E := by
  induction s using Finset.induction_on_min with
  | empty => rw [monomial_empty, Finset.card_empty]; exact SetLike.one_mem_graded _
  | insert a s ha ih =>
    rw [monomial_insert_min b ha, Finset.card_insert_of_notMem fun h => lt_irrefl a (ha a h)]
    exact (pow_succ' (LinearMap.range (ExteriorAlgebra.ι C (M := E))) _).ge
      (Submodule.mul_mem_mul (LinearMap.mem_range_self _ _) ih)

theorem ι_mul_monomial (i : Fin n) (s : Finset (Fin n)) :
    ExteriorAlgebra.ι C (b i) * monomial b s =
      if i ∈ s then 0 else koszulSign C i s • monomial b (insert i s) := by
  induction s using Finset.induction_on_min generalizing i with
  | empty =>
    rw [if_neg (Finset.notMem_empty i), monomial_insert_min b (by simp), koszulSign]
    simp
  | insert a s ha ih =>
    have has : a ∉ s := fun h => lt_irrefl a (ha a h)
    rcases lt_trichotomy i a with hia | rfl | hia
    · have hlt : ∀ x ∈ insert a s, i < x := fun x hx => by
        rcases Finset.mem_insert.1 hx with rfl | hx
        · exact hia
        · exact hia.trans (ha x hx)
      rw [if_neg fun h => lt_irrefl i (hlt i h), monomial_insert_min b hlt, koszulSign,
        Finset.filter_eq_empty_iff.2 fun {x} hx => (hlt x hx).not_gt, Finset.card_empty, pow_zero,
        one_smul]
    · rw [if_pos (Finset.mem_insert_self _ _), monomial_insert_min b ha, ← mul_assoc,
        ExteriorAlgebra.ι_sq_zero, zero_mul]
    · rw [monomial_insert_min b ha, ← mul_assoc,
        eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap (b i) (b a)), neg_mul,
        mul_assoc, ih]
      by_cases his : i ∈ s
      · rw [if_pos his, if_pos (Finset.mem_insert_of_mem his), mul_zero, neg_zero]
      · have hlt : ∀ x ∈ insert i s, a < x := fun x hx => by
          rcases Finset.mem_insert.1 hx with rfl | hx
          · exact hia
          · exact ha x hx
        rw [if_neg his, if_neg (by simp [his, hia.ne']), mul_smul_comm,
          ← monomial_insert_min b hlt, Finset.insert_comm a i, koszulSign_insert C has,
          if_pos hia, neg_smul]

/-- A sign acts through the scalars. -/
theorem koszulSign_poly_smul (i : Fin n) (s : Finset (Fin n)) (z : (F.toFamily b).Total) :
    koszulSign (MvPolynomial (Fin n) C) i s • z = koszulSign C i s • z := by
  rw [← algebraMap_smul (MvPolynomial (Fin n) C) (koszulSign C i s) z]
  congr 1
  simp only [koszulSign, map_pow, map_neg, map_one]

/-- The map from families to the Koszul dual. -/
noncomputable def fromFamilies : (Finset (Fin n) → (F.toFamily b).Total) →ₗ[C] F.Carrier :=
  ∑ s, TensorProduct.mk C (ExteriorAlgebra C E) F.Total (monomial b s) ∘ₗ
    F.fromTotal b ∘ₗ LinearMap.proj s

theorem fromFamilies_apply (η : Finset (Fin n) → (F.toFamily b).Total) :
    F.fromFamilies b η = ∑ s, monomial b s ⊗ₜ F.fromTotal b (η s) := by
  simp [fromFamilies]

theorem fromFamilies_single (s : Finset (Fin n)) (z : (F.toFamily b).Total) :
    F.fromFamilies b (Pi.single s z) = monomial b s ⊗ₜ F.fromTotal b z := by
  rw [fromFamilies_apply, Finset.sum_eq_single s, Pi.single_eq_same]
  · intro t _ hts
    rw [Pi.single_eq_of_ne hts, map_zero, TensorProduct.tmul_zero]
  · simp

/-- A wedge of a family at one set. -/
theorem familyWedge_single (i : Fin n) (s : Finset (Fin n)) (z : (F.toFamily b).Total) :
    familyWedge (MvPolynomial (Fin n) C) _ i (Pi.single s z) =
      if i ∈ s then 0 else Pi.single (insert i s) (koszulSign C i s • z) := by
  funext t
  rw [familyWedge_apply]
  by_cases his : i ∈ s
  · rw [if_pos his, Pi.zero_apply]
    split_ifs with hit
    · rw [Pi.single_eq_of_ne fun h => Finset.notMem_erase i t (by rwa [h]), smul_zero]
    · rfl
  · rw [if_neg his]
    rcases eq_or_ne t (insert i s) with rfl | ht
    · rw [Pi.single_eq_same, if_pos (Finset.mem_insert_self _ _), Finset.erase_insert his,
        Pi.single_eq_same, koszulSign_insert_self, koszulSign_poly_smul]
    · rw [Pi.single_eq_of_ne ht]
      split_ifs with hit
      · rw [Pi.single_eq_of_ne fun h => ht (by rw [← h, Finset.insert_erase hit]), smul_zero]
      · rfl

/-- Wedges correspond. -/
theorem fromFamilies_familyWedge (i : Fin n) (η : Finset (Fin n) → (F.toFamily b).Total) :
    F.fromFamilies b (familyWedge (MvPolynomial (Fin n) C) _ i η) =
      F.wedge (b i) (F.fromFamilies b η) := by
  rw [← Finset.univ_sum_single η]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [familyWedge_single, fromFamilies_single, wedge_tmul, ι_mul_monomial]
  split_ifs with h
  · rw [map_zero, TensorProduct.zero_tmul]
  · rw [fromFamilies_single, map_smul, TensorProduct.tmul_smul, TensorProduct.smul_tmul']

/-- To prove an equation of linear maps on families it suffices to prove it on families at the
empty set and to show that wedges keep it. -/
theorem families_induction {P : (Finset (Fin n) → (F.toFamily b).Total) → Prop}
    (η : Finset (Fin n) → (F.toFamily b).Total) (one : ∀ z, P (Pi.single ∅ z))
    (add : ∀ x y, P x → P y → P (x + y))
    (wedge : ∀ i x, P x → P (familyWedge (MvPolynomial (Fin n) C) _ i x)) : P η := by
  have hsingle : ∀ s z, P (Pi.single s z) := fun s => by
    induction s using Finset.induction_on_min with
    | empty => exact one
    | insert a s ha ih =>
      intro z
      have h := wedge a _ (ih z)
      rwa [familyWedge_single, if_neg fun h => lt_irrefl a (ha a h), koszulSign,
        Finset.filter_eq_empty_iff.2 fun {x} hx => (ha x hx).not_gt, Finset.card_empty, pow_zero,
        one_smul] at h
  rw [show η = ∑ s, Pi.single s (η s) from (Finset.univ_sum_single η).symm]
  refine Finset.sum_induction _ P (fun x y => add x y) ?_ fun s _ => hsingle s _
  simpa using one 0

/-- The differentials correspond. -/
theorem fromFamilies_differential (η : Finset (Fin n) → (F.toFamily b).Total) :
    F.fromFamilies b (PolyGrading.differential C n _ η) = F.d (F.fromFamilies b η) := by
  induction η using F.families_induction b with
  | one z =>
    rw [fromFamilies_single, monomial_empty, d_one_tmul, PolyGrading.differential_apply,
      Finset.sum_eq_zero, map_zero]
    intro i _
    funext s
    rw [Pi.smul_apply, familyContract_apply, Pi.zero_apply]
    split_ifs
    · rw [smul_zero]
    · rw [Pi.single_eq_of_ne (Finset.insert_ne_empty i s), smul_zero, smul_zero]
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
  | wedge i x hx =>
    rw [fromFamilies_familyWedge, d_wedge,
      eq_sub_of_add_eq (PolyGrading.familyWedge_commutator i x),
      map_sub, fromFamilies_familyWedge, hx]
    congr 1
    rw [fromFamilies_apply, fromFamilies_apply, map_sum]
    exact Finset.sum_congr rfl fun s _ => by
      rw [Pi.smul_apply, fromTotal_X_smul, multiply_tmul]

/-- The contractions correspond. -/
theorem fromFamilies_vectorAction (φ : Module.Dual C E)
    (η : Finset (Fin n) → (F.toFamily b).Total) :
    F.fromFamilies b (PolyGrading.vectorAction C n _ (fun i => φ (b i)) η) =
      F.contract φ (F.fromFamilies b η) := by
  induction η using F.families_induction b with
  | one z =>
    rw [fromFamilies_single, monomial_empty, contract_one_tmul, PolyGrading.vectorAction_apply,
      Finset.sum_eq_zero, map_zero]
    intro i _
    funext s
    rw [Pi.smul_apply, familyContract_apply, Pi.zero_apply]
    split_ifs
    · rw [smul_zero]
    · rw [Pi.single_eq_of_ne (Finset.insert_ne_empty i s), smul_zero, smul_zero]
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
  | wedge i x hx =>
    rw [fromFamilies_familyWedge, contract_wedge,
      eq_sub_of_add_eq
        ((add_comm _ _).trans (PolyGrading.familyWedge_vectorAction i (fun i => φ (b i)) x)),
      map_sub, map_smul, fromFamilies_familyWedge, hx]

/-- **The families give the whole Koszul dual.** -/
theorem bijective_fromFamilies : Function.Bijective (F.fromFamilies b) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun η hη => funext fun s => ?_, fun y => ?_⟩
  · let aug : F.Carrier →ₗ[C] F.Total := (TensorProduct.lid C F.Total).toLinearMap ∘ₗ
      (ExteriorAlgebra.algebraMapInv (M := E)).toLinearMap.rTensor F.Total
    have haug : ∀ η', aug (F.fromFamilies b η') = F.fromTotal b (η' ∅) := fun η' => by
      rw [fromFamilies_apply, map_sum, Finset.sum_eq_single ∅]
      · simp [aug, monomial_empty]
      · intro t _ ht
        have h₀ : ExteriorAlgebra.algebraMapInv (monomial b t) = 0 := by
          induction t using Finset.induction_on_min with
          | empty => exact absurd rfl ht
          | insert a t ha _ =>
            rw [monomial_insert_min b ha, map_mul, ExteriorAlgebra.algebraMapInv,
              ExteriorAlgebra.lift_ι_apply, LinearMap.zero_apply, zero_mul]
        simp [aug, h₀]
      · simp
    induction s using Finset.induction_on generalizing η with
    | empty =>
      exact (F.bijective_fromTotal b).1 (by rw [← haug, hη, map_zero, Pi.zero_apply, map_zero])
    | @insert a s ha ih =>
      have hc : F.fromFamilies b (familyContract (MvPolynomial (Fin n) C) _ a η) = 0 := by
        have h := F.fromFamilies_vectorAction b (b.coord a) η
        rw [hη, map_zero, PolyGrading.vectorAction_apply, Finset.sum_eq_single a] at h
        · simpa using h
        · intro i _ hia
          simp [Finsupp.single_eq_of_ne hia.symm]
        · simp
      have h := congrArg (koszulSign (MvPolynomial (Fin n) C) a s • ·) (ih _ hc)
      rw [familyContract_apply, if_neg ha] at h
      simpa [smul_smul, koszulSign_mul_self] using h
  · induction y using F.wedge_induction with
    | one v =>
      obtain ⟨z, rfl⟩ := (F.bijective_fromTotal b).2 v
      exact ⟨Pi.single ∅ z, by rw [fromFamilies_single, monomial_empty]⟩
    | add x y hx hy =>
      obtain ⟨η, rfl⟩ := hx
      obtain ⟨η', rfl⟩ := hy
      exact ⟨η + η', map_add _ _ _⟩
    | wedge e x hx =>
      obtain ⟨η, rfl⟩ := hx
      refine ⟨∑ i, b.repr e i • familyWedge (MvPolynomial (Fin n) C) _ i η, ?_⟩
      conv_rhs => rw [← b.sum_repr e]
      simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
        fromFamilies_familyWedge]

/-- The degrees correspond. -/
theorem fromFamilies_mem {d : ℤ} {η : Finset (Fin n) → (F.toFamily b).Total}
    (hη : η ∈ (F.toFamily b).grading.familyPiece d) : F.fromFamilies b η ∈ F.piece d := by
  rw [fromFamilies_apply]
  refine sum_mem fun s _ => ?_
  obtain ⟨v, hv⟩ := hη s
  rw [← hv, fromTotal_of]
  exact F.tmul_mem_piece (monomial_mem b s) rfl v

variable {k : Type u} [CommRing k] [Algebra k C] {W : Type u} [AddCommGroup W] [Module C W]
  [Module k W] [IsScalarTower k C W] (pair : W →ₗ[C] Module.Dual C E)

/-- The coordinates of an element of `W` as a form. -/
noncomputable def coordinates : W →ₗ[C] Fin n → C :=
  LinearMap.pi fun i => LinearMap.applyₗ (b i) ∘ₗ pair

theorem coordinates_apply (z : W) : coordinates b pair z = fun i => pair z (b i) :=
  rfl

omit [Module k W] [IsScalarTower k C W] in
theorem coordinates_smul (c : C) (z : W) :
    (coordinates b pair).toAddMonoidHom (c • z) =
      AlgHom.id k C c • (coordinates b pair).toAddMonoidHom z :=
  (coordinates b pair).map_smul c z

/-- The coordinates as a map of the exterior algebras over the ground ring. -/
noncomputable abbrev coordinatesAlgHom : ExteriorAlgebra C W →ₐ[k] ExteriorAlgebra C (Fin n → C) :=
  exteriorAlgHom (AlgHom.id k C) (coordinates b pair).toAddMonoidHom (coordinates_smul b pair)

/-- The actions of the exterior algebras correspond. -/
theorem fromFamilies_act (a : ExteriorAlgebra C W) (η : Finset (Fin n) → (F.toFamily b).Total) :
    F.fromFamilies b ((F.toFamily b).grading.exteriorAction.act
        (coordinatesAlgHom b pair (k := k) a) η) =
      (F.exteriorAction pair).act a (F.fromFamilies b η) := by
  induction a using CliffordAlgebra.induction generalizing η with
  | algebraMap c =>
    rw [show coordinatesAlgHom b pair (k := k) (algebraMap C (ExteriorAlgebra C W) c) =
      algebraMap C (ExteriorAlgebra C (Fin n → C)) c from exteriorAlgHom_algebraMap _ _ _ c]
    rw [AlgHom.commutes, AlgHom.commutes,
      Module.algebraMap_end_apply, Module.algebraMap_end_apply]
    exact map_smul (F.fromFamilies b) c η
  | ι z =>
    rw [exteriorAlgHom_ι, ExteriorAction.act_ι, ExteriorAction.act_ι]
    change F.fromFamilies b (PolyGrading.vectorAction C n _ (coordinates b pair z) η) =
      F.contract (pair z) (F.fromFamilies b η)
    rw [coordinates_apply]
    exact F.fromFamilies_vectorAction b (pair z) η
  | mul x y hx hy =>
    rw [map_mul, map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, hx, hy]
  | add x y hx hy =>
    rw [map_add, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, map_add, hx, hy]

/-- **On a basis the Koszul dual is that of the polynomial module**: the map is bijective by
`bijective_fromFamilies`. -/
noncomputable def basisHom :
    ((F.toFamily b).grading.koszulDual k).restrictScalars
      (exteriorMap (AlgHom.id k C) (coordinates b pair).toAddMonoidHom
        (coordinates_smul b pair)).hom ⟶ F.koszulDual pair k :=
  DGModule.homOfAddHom (F.fromFamilies b).toAddMonoidHom (fun a η => F.fromFamilies_act b pair a η)
    (fun hη => F.fromFamilies_mem b hη) (fun η => F.fromFamilies_differential b η)

end DerivedGeometry.SupportConditions.GradedAction
