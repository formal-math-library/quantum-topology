import Canon.Lemmas.ComplementaryLemmas.Dieudonne.RingModule

/-!
# Primitive elements in the Dieudonné module

The primitive elements of a commutative bialgebra `H` over a perfect field of characteristic `p`
are the elements of its Dieudonné module which `V` kills.
-/

noncomputable section

universe u v

namespace ComplementaryLemmas.Dieudonne

open TruncatedWittVector HopfAlgebra Coalgebra TensorProduct

variable {p : ℕ} [Fact p.Prime] {κ : Type u} [Field κ] {H : Type v} [CommRing H] [Bialgebra κ H]

theorem transitionLE_succ {n m : ℕ} (h : n ≤ m) (f : DieudonneLevel p κ H n) :
    DieudonneLevel.transitionLE p κ H (h.trans m.le_succ) f =
      DieudonneLevel.transition p κ H m (DieudonneLevel.transitionLE p κ H h f) := by
  rw [DieudonneLevel.transitionLE, Nat.leRec_succ _ _ h]
  rfl

theorem transitionLE_self (n : ℕ) (f : DieudonneLevel p κ H n) :
    DieudonneLevel.transitionLE p κ H le_rfl f = f := by
  rw [DieudonneLevel.transitionLE, Nat.leRec_self]
  rfl

instance : DirectedSystem (DieudonneLevel p κ H) fun _ _ h =>
    DieudonneLevel.transitionLE p κ H h where
  map_self n := transitionLE_self n
  map_map k j i hij hjk f := by
    induction k, hjk using Nat.le_induction with
    | base => exact transitionLE_self _ _
    | succ k hk ih =>
      exact (transitionLE_succ hk _).trans ((congrArg _ ih).trans (transitionLE_succ _ _).symm)

theorem verschiebungHom_succ {n : ℕ} (j : Fin n) :
    CoordRing.verschiebungHom p κ n (wittCoordinate p κ j.succ) = wittCoordinate p κ j :=
  CoordRing.bialgHomOfWitt_X p κ _ _ _ j.succ

theorem levelHom_transition_wittCoordinate {n : ℕ} (f : DieudonneLevel p κ H n) (j : Fin n) :
    levelHom (DieudonneLevel.transition p κ H n f) (wittCoordinate p κ j.succ) =
      levelHom f (wittCoordinate p κ j) :=
  congrArg (levelHom f) (verschiebungHom_succ j)

theorem transition_injective (n : ℕ) :
    Function.Injective (DieudonneLevel.transition p κ H n) := fun f g h =>
  levelHom_injective <| coordRing_hom_ext fun j => by
    rw [← levelHom_transition_wittCoordinate, h, levelHom_transition_wittCoordinate]

theorem transitionLE_injective {n m : ℕ} (h : n ≤ m) :
    Function.Injective (DieudonneLevel.transitionLE p κ H h) := by
  induction m, h using Nat.le_induction with
  | base => exact fun f g hfg => by simpa only [transitionLE_self] using hfg
  | succ m h ih =>
    intro f g hfg
    rw [transitionLE_succ h, transitionLE_succ h] at hfg
    exact ih (transition_injective m hfg)

theorem of_injective (n : ℕ) : Function.Injective (DieudonneModule.of p κ H n) :=
  (injective_iff_map_eq_zero _).2 fun f hf => by
    obtain ⟨m, h, hm⟩ := AddCommGroup.DirectLimit.of.zero_exact _ f hf
    exact transitionLE_injective h (hm.trans (map_zero _).symm)

/-- Witt vectors which vanish below `m` add in the coordinate `m`. -/
theorem coeff_add_of_forall_lt {R : Type*} [CommRing R] {m : ℕ} {x y : WittVector p R}
    (hx : ∀ i < m, x.coeff i = 0) (hy : ∀ i < m, y.coeff i = 0) :
    (x + y).coeff m = x.coeff m + y.coeff m := by
  have h (z : WittVector p R) : (WittVector.verschiebung^[m] z).coeff m = z.coeff 0 := by
    simpa using WittVector.iterate_verschiebung_coeff z m 0
  rw [WittVector.eq_iterate_verschiebung hx, WittVector.eq_iterate_verschiebung hy,
    ← iterate_map_add, h, h, h, WittVector.add_coeff_zero]

theorem comul_wittCoordinate {n : ℕ} (j : Fin n) : comul (R := κ) (wittCoordinate p κ j) =
    (WittVector.map (Algebra.TensorProduct.includeLeftRingHom :
        CoordRing p n κ →+* CoordRing p n κ ⊗[κ] CoordRing p n κ) (genericWitt p κ n) +
      WittVector.map (Algebra.TensorProduct.includeRight : CoordRing p n κ →ₐ[κ]
        CoordRing p n κ ⊗[κ] CoordRing p n κ).toRingHom (genericWitt p κ n)).coeff j := by
  refine (MvPolynomial.aeval_X _ j).trans ?_
  congr 2 <;>
  · ext i
    by_cases h : i < n
    · simp [WittVector.extendByZero, genericWitt, h, wittCoordinate]
      rfl
    · simp [WittVector.extendByZero, genericWitt, h]

/-- `f (a_{p^j})` has as coproduct the coordinate `j` of `W ⊗ 1 + 1 ⊗ W`, where
`W = (f(a₁), f(a_p), …)`. -/
theorem comul_levelHom_wittCoordinate {n : ℕ} (f : DieudonneLevel p κ H n) (j : Fin n) :
    comul (R := κ) (levelHom f (wittCoordinate p κ j)) =
      (WittVector.map (Algebra.TensorProduct.includeLeftRingHom : H →+* H ⊗[κ] H)
          (wittImage (levelHom f)) +
        WittVector.map (Algebra.TensorProduct.includeRight : H →ₐ[κ] H ⊗[κ] H).toRingHom
          (wittImage (levelHom f))).coeff j := by
  let g : CoordRing p n κ ⊗[κ] CoordRing p n κ →ₐ[κ] H ⊗[κ] H :=
    Algebra.TensorProduct.map (levelHom f : CoordRing p n κ →ₐ[κ] H) (levelHom f)
  have h : comul (R := κ) (levelHom f (wittCoordinate p κ j)) =
      g (comul (R := κ) (wittCoordinate p κ j)) :=
    (CoalgHomClass.map_comp_comul_apply (levelHom f) _).symm
  rw [h, comul_wittCoordinate]
  refine (WittVector.map_coeff g.toRingHom _ _).symm.trans ?_
  rw [map_add, wittImage]
  congr 2 <;>
  · ext i
    simp [g]

theorem levelHom_zero_wittCoordinate {n : ℕ} (j : Fin n) :
    levelHom (0 : DieudonneLevel p κ H n) (wittCoordinate p κ j) = 0 :=
  (congrArg (algebraMap κ H) (MvPolynomial.aeval_X (fun _ => (0 : κ)) j)).trans (map_zero _)

theorem mem_primitives {h : H} :
    h ∈ Bialgebra.primitives κ H ↔ comul (R := κ) h = h ⊗ₜ[κ] 1 + 1 ⊗ₜ[κ] h := Iff.rfl

theorem coeff_wittImage_eq_zero {m : ℕ} {f : DieudonneLevel p κ H (m + 1)}
    (hf : levelVerschiebung p κ H (m + 1) f = 0) {i : ℕ} (hi : i < m) :
    (wittImage (levelHom f)).coeff i = 0 := by
  have h := levelHom_levelVerschiebung_wittCoordinate f ⟨i + 1, by omega⟩
  rw [hf, levelHom_zero_wittCoordinate, WittVector.verschiebung_coeff_add_one] at h
  exact h.symm

theorem levelHom_mem_primitives {m : ℕ} {f : DieudonneLevel p κ H (m + 1)}
    (hf : levelVerschiebung p κ H (m + 1) f = 0) :
    levelHom f (wittCoordinate p κ (Fin.last m)) ∈ Bialgebra.primitives κ H := by
  rw [mem_primitives, comul_levelHom_wittCoordinate, Fin.val_last, coeff_add_of_forall_lt]
  · rw [WittVector.map_coeff, WittVector.map_coeff,
      show (wittImage (levelHom f)).coeff m = _ from coeff_wittImage _ (Fin.last m)]
    rfl
  all_goals
    intro i hi
    rw [WittVector.map_coeff, coeff_wittImage_eq_zero hf hi, map_zero]

theorem counit_eq_zero_of_mem_primitives {h : H} (hh : h ∈ Bialgebra.primitives κ H) :
    counit (R := κ) h = 0 := by
  have h1 := congrArg (TensorProduct.lid κ H) (rTensor_counit_comul (R := κ) h)
  have h2 := congrArg (counit (R := κ)) h1
  rw [mem_primitives.1 hh] at h2
  simpa using h2

theorem comul_wittCoordinate_zero (j : Fin 1) : comul (R := κ) (wittCoordinate p κ j) =
    wittCoordinate p κ j ⊗ₜ[κ] 1 + 1 ⊗ₜ[κ] wittCoordinate p κ j := by
  rw [comul_wittCoordinate, Fin.val_eq_zero, WittVector.add_coeff_zero, WittVector.map_coeff,
    WittVector.map_coeff, ← Fin.val_eq_zero j, coeff_genericWitt]
  rfl

variable (p κ) in
/-- The algebra map `Wtκ_1 → H`, `a₁ ↦ h`. -/
def coordRingAeval (h : H) : CoordRing p 1 κ →ₐ[κ] H := MvPolynomial.aeval fun _ => h

omit [Fact p.Prime] in
theorem coordRingAeval_wittCoordinate (h : H) (j : Fin 1) :
    coordRingAeval p κ h (wittCoordinate p κ j) = h :=
  MvPolynomial.aeval_X (fun _ => h) j

variable (p) in
/-- The element of `DM(H)₁` which a primitive element `h` of `H` defines: `Wtκ_1 → H`, `a₁ ↦ h`. -/
def ofPrimitive (h : Bialgebra.primitives κ H) : DieudonneLevel p κ H 1 :=
  Additive.ofMul <| WithConv.toConv <| BialgHom.ofAlgHom (coordRingAeval p κ (h : H))
    (MvPolynomial.algHom_ext fun j =>
      (congrArg (counit (R := κ)) (coordRingAeval_wittCoordinate (h : H) j)).trans <|
        (counit_eq_zero_of_mem_primitives h.2).trans
          (MvPolynomial.aeval_X (fun _ => (0 : κ)) j).symm)
    (MvPolynomial.algHom_ext fun j => by
      refine (congrArg (Algebra.TensorProduct.map _ _) (comul_wittCoordinate_zero j)).trans ?_
      rw [map_add, Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul, map_one,
        coordRingAeval_wittCoordinate]
      exact ((congrArg (comul (R := κ)) (coordRingAeval_wittCoordinate (h : H) j)).trans
        (mem_primitives.1 h.2)).symm)

theorem levelHom_ofPrimitive (h : Bialgebra.primitives κ H) (j : Fin 1) :
    levelHom (ofPrimitive p h) (wittCoordinate p κ j) = h :=
  coordRingAeval_wittCoordinate _ j

theorem levelHom_add_wittCoordinate {n : ℕ} (f g : DieudonneLevel p κ H n) (j : Fin n) :
    levelHom (f + g) (wittCoordinate p κ j) =
      (wittImage (levelHom f) + wittImage (levelHom g)).coeff j := by
  let F : CoordRing p n κ →ₐ[κ] H := levelHom f
  let G : CoordRing p n κ →ₐ[κ] H := levelHom g
  let L : CoordRing p n κ ⊗[κ] CoordRing p n κ →ₐ[κ] H :=
    Algebra.TensorProduct.lift F G fun _ _ => Commute.all _ _
  have h : levelHom (f + g) (wittCoordinate p κ j) = L (comul (R := κ) (wittCoordinate p κ j)) :=
    (congrArg (fun φ : WithConv (CoordRing p n κ →ₐ[κ] H) => φ.ofConv (wittCoordinate p κ j))
      (BialgHom.toAlgHom_convMul (Additive.toMul f) (Additive.toMul g))).trans
      (AlgHom.convMul_apply _ _ _)
  rw [h, comul_wittCoordinate]
  refine (WittVector.map_coeff L.toRingHom _ _).symm.trans ?_
  rw [map_add, wittImage, wittImage]
  congr 2 <;>
  · ext i
    simp [L, F, G]

theorem ofPrimitive_add (h h' : Bialgebra.primitives κ H) :
    ofPrimitive p (h + h') = ofPrimitive p h + ofPrimitive p h' :=
  levelHom_injective <| coordRing_hom_ext fun j => by
    rw [levelHom_add_wittCoordinate, levelHom_ofPrimitive, Fin.val_eq_zero,
      WittVector.add_coeff_zero, ← Fin.val_eq_zero j, coeff_wittImage, coeff_wittImage,
      levelHom_ofPrimitive, levelHom_ofPrimitive]
    rfl

theorem levelVerschiebung_ofPrimitive (h : Bialgebra.primitives κ H) :
    levelVerschiebung p κ H 1 (ofPrimitive p h) = 0 :=
  levelHom_injective <| coordRing_hom_ext fun j => by
    rw [levelHom_levelVerschiebung_wittCoordinate, levelHom_zero_wittCoordinate, Fin.val_eq_zero,
      WittVector.verschiebung_coeff_zero]

theorem verschiebungHom_zero (n : ℕ) :
    CoordRing.verschiebungHom p κ n (wittCoordinate p κ 0) = 0 :=
  CoordRing.bialgHomOfWitt_X p κ _ _ _ 0

theorem levelHom_transitionLE_wittCoordinate (g : DieudonneLevel p κ H 1) (m : ℕ)
    (j : Fin (m + 1)) : levelHom (DieudonneLevel.transitionLE p κ H (Nat.le_add_left 1 m) g)
      (wittCoordinate p κ j) = if j = Fin.last m then levelHom g (wittCoordinate p κ 0) else 0 := by
  induction m with
  | zero =>
    obtain rfl : j = 0 := Fin.eq_zero j
    rw [if_pos (Fin.eq_zero (Fin.last 0)).symm]
    exact congrArg (levelHom · (wittCoordinate p κ 0)) (transitionLE_self 1 g)
  | succ m ih =>
    refine (congrArg (levelHom · (wittCoordinate p κ j))
      (transitionLE_succ (Nat.le_add_left 1 m) g)).trans ?_
    cases j using Fin.cases with
    | zero =>
      rw [if_neg (Fin.last_pos' (n := m + 1)).ne]
      exact (congrArg (levelHom _) (verschiebungHom_zero (m + 1))).trans (map_zero _)
    | succ i =>
      refine (levelHom_transition_wittCoordinate _ i).trans ((ih i).trans ?_)
      simp only [← Fin.succ_last, Fin.succ_inj]

variable (p κ H) in
/-- The map `Prim(H) → DM(H)` through the first level. -/
def primitivesHom : Bialgebra.primitives κ H →+ DieudonneModule p κ H :=
  (DieudonneModule.of p κ H 1).comp (AddMonoidHom.mk' (ofPrimitive p) ofPrimitive_add)

theorem verschiebung_primitivesHom (h : Bialgebra.primitives κ H) :
    DieudonneModule.verschiebung p κ H (primitivesHom p κ H h) = 0 :=
  (verschiebung_of _ _).trans <|
    (congrArg _ (levelVerschiebung_ofPrimitive h)).trans (map_zero _)

theorem primitivesHom_injective : Function.Injective (primitivesHom p κ H) := fun h h' hh => by
  have : ofPrimitive p h = ofPrimitive p h' := of_injective 1 hh
  refine Subtype.ext ?_
  rw [← levelHom_ofPrimitive (p := p) h 0, this, levelHom_ofPrimitive]

theorem exists_primitivesHom_eq {x : DieudonneModule p κ H}
    (hx : DieudonneModule.verschiebung p κ H x = 0) : ∃ h, primitivesHom p κ H h = x := by
  obtain ⟨m, f, rfl⟩ : ∃ m f, DieudonneModule.of p κ H (m + 1) f = x := by
    induction x using AddCommGroup.DirectLimit.induction_on with
    | ih n f => exact ⟨n, _, AddCommGroup.DirectLimit.of_f n.le_succ f⟩
  rw [verschiebung_of, map_eq_zero_iff _ (of_injective _)] at hx
  refine ⟨⟨_, levelHom_mem_primitives hx⟩, ?_⟩
  refine (AddCommGroup.DirectLimit.of_f (Nat.le_add_left 1 m) _).symm.trans
    (congrArg (DieudonneModule.of p κ H (m + 1)) ?_)
  refine levelHom_injective (coordRing_hom_ext fun j => ?_)
  refine (levelHom_transitionLE_wittCoordinate _ m j).trans ?_
  split_ifs with hj
  · rw [hj]
    exact levelHom_ofPrimitive _ 0
  · rw [← coeff_wittImage, coeff_wittImage_eq_zero hx (Fin.val_lt_last hj)]

variable (p κ H) in
/-- The primitive elements of `H` are the elements of its Dieudonné module which `V` kills. -/
def primitivesEquiv : Bialgebra.primitives κ H ≃+ (DieudonneModule.verschiebung p κ H).ker :=
  AddEquiv.ofBijective ((primitivesHom p κ H).codRestrict _ verschiebung_primitivesHom)
    ⟨fun _ _ hh => primitivesHom_injective (congrArg Subtype.val hh), fun x =>
      (exists_primitivesHom_eq x.2).imp fun _ hh => Subtype.ext hh⟩

/-- The scalar `a` acts on the primitive elements as its residue `a₀`. -/
theorem smul_primitivesHom [CharP κ p] [PerfectRing κ p] (a : WittVector p κ)
    (h : Bialgebra.primitives κ H) :
    a • primitivesHom p κ H h = primitivesHom p κ H (a.coeff 0 • h) := by
  refine (smul_of a 1 _).trans (congrArg (DieudonneModule.of p κ H 1) ?_)
  refine levelHom_injective (coordRing_hom_ext fun j => ?_)
  rw [levelHom_smul_wittCoordinate, Fin.val_eq_zero, WittVector.mul_coeff_zero,
    WittVector.map_coeff, ← Fin.val_eq_zero j, coeff_wittImage]
  refine (congrArg (_ * ·) (levelHom_ofPrimitive h j)).trans ?_
  refine Eq.trans ?_ (levelHom_ofPrimitive _ j).symm
  rw [Fin.val_eq_zero]
  exact (Algebra.smul_def _ _).symm

/-- `DM(φ)` is `φ` on the primitive elements. -/
theorem map_primitivesHom {H' : Type v} [CommRing H'] [Bialgebra κ H'] (φ : H →ₐc[κ] H')
    (h : Bialgebra.primitives κ H) (h' : Bialgebra.primitives κ H') (hφ : φ h = h') :
    DieudonneModule.map p κ H φ (primitivesHom p κ H h) = primitivesHom p κ H' h' := by
  refine (map_of φ 1 _).trans (congrArg (DieudonneModule.of p κ H' 1) ?_)
  exact levelHom_injective <| coordRing_hom_ext fun j =>
    (congrArg φ (levelHom_ofPrimitive h j)).trans (hφ.trans (levelHom_ofPrimitive h' j).symm)

end ComplementaryLemmas.Dieudonne
