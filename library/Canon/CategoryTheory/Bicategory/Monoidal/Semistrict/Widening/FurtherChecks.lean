import Canon.CategoryTheory.Bicategory.Monoidal.Semistrict

universe w v u

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod

namespace CategoryTheory.Bicategory

section Words

variable {M : Type u}

/-- `concatWord` of `Canon.CategoryTheory.Bicategory.Monoidal.Semistrict` reads letter `t` of
block `j` at the position `finSigmaFinEquiv ⟨j, t⟩`.
Catalogue: qt-def-unbiased-semistrict-symmetric-monoidal-2-category. -/
theorem concatWord_finSigmaFinEquiv {n : ℕ} {m : Fin n → ℕ} (xs : ∀ i, Fin (m i) → M)
    (j : Fin n) (t : Fin (m j)) : concatWord xs (finSigmaFinEquiv ⟨j, t⟩) = xs j t := by
  unfold concatWord
  rw [Equiv.symm_apply_apply]

/-- `concatWord` of `Canon.CategoryTheory.Bicategory.Monoidal.Semistrict` at the position with
value `∑_{i<j} mᵢ + t` is letter `t` of block `j`.
Catalogue: qt-def-unbiased-semistrict-symmetric-monoidal-2-category. -/
theorem concatWord_apply_of_val {n : ℕ} {m : Fin n → ℕ} (xs : ∀ i, Fin (m i) → M)
    (j : Fin n) (t : Fin (m j)) (p : Fin (∑ i, m i))
    (hp : (p : ℕ) = ∑ i : Fin j, m (Fin.castLE j.2.le i) + t) : concatWord xs p = xs j t := by
  have : p = finSigmaFinEquiv ⟨j, t⟩ := Fin.ext (by rw [hp, finSigmaFinEquiv_apply])
  rw [this, concatWord_finSigmaFinEquiv]

end Words

/-- The block sum `⊔τᵢ = Equiv.Perm.blockSlotMap m 1 τ` (module
`Canon.CategoryTheory.Bicategory.Monoidal.Semistrict`) sends letter `s` of block `i` to letter
`τᵢ s` of block `i`.
Catalogue: qt-def-unbiased-semistrict-symmetric-monoidal-2-category. -/
theorem FurtherChecks.blockSlotMap_one_apply {n : ℕ} (m : Fin n → ℕ) (τ : ∀ i, Equiv.Perm (Fin (m i)))
    (i : Fin n) (s : Fin (m i)) :
    Equiv.Perm.blockSlotMap m 1 τ (finSigmaFinEquiv ⟨i, s⟩) = finSigmaFinEquiv ⟨i, τ i s⟩ := by
  show finSigmaFinEquiv (Equiv.sigmaCongrLeft (β := fun i => Fin (m i)) 1
    (Equiv.sigmaCongrRight τ (finSigmaFinEquiv.symm (finSigmaFinEquiv ⟨i, s⟩)))) = _
  rw [Equiv.symm_apply_apply, Equiv.sigmaCongrRight_apply]
  rfl

/-- The block permutation `σ̃ = Equiv.Perm.blockSlotMap m σ 1` (module
`Canon.CategoryTheory.Bicategory.Monoidal.Semistrict`) sends letter `t` of block `j` of the
`σ`-reordered word (blocks of sizes `m (σ j)`) to letter `t` of block `σ j`.
Catalogue: qt-def-unbiased-semistrict-symmetric-monoidal-2-category. -/
theorem FurtherChecks.blockSlotMap_const_one_apply {n : ℕ} (m : Fin n → ℕ) (σ : Equiv.Perm (Fin n))
    (j : Fin n) (t : Fin (m (σ j))) :
    Equiv.Perm.blockSlotMap m σ (fun _ => 1)
        (finCongr (Equiv.sum_comp σ m) (finSigmaFinEquiv ⟨j, t⟩)) =
      finSigmaFinEquiv ⟨σ j, t⟩ := by
  simp only [Equiv.Perm.blockSlotMap, Equiv.trans_apply, Equiv.symm_apply_apply,
    Equiv.sigmaCongrRight_apply, Equiv.Perm.coe_one, id_eq, Equiv.sigmaCongrLeft_apply]

/-- The equality of permutations in the middle of the (USS.5) composite, in Mathlib's product
(`(σ * σ') p = σ (σ' p)`) and the blocks of `Canon.CategoryTheory.Bicategory.Monoidal.Semistrict`:
`σ̃ * ⊔τ_σ = ⊔τ * σ̃`, with `⊔τ_σ` carried along `∑ m (σ i) = ∑ m i`.
Catalogue: qt-def-unbiased-semistrict-symmetric-monoidal-2-category. -/
theorem FurtherChecks.blockSlotMap_mul_comm {n : ℕ} (m : Fin n → ℕ) (σ : Equiv.Perm (Fin n))
    (τ : ∀ i, Equiv.Perm (Fin (m i))) :
    Equiv.Perm.blockSlotMap m σ (fun _ => 1) * (finCongr (Equiv.sum_comp σ m)).permCongr
        (Equiv.Perm.blockSlotMap (fun i => m (σ i)) 1 fun i => τ (σ i)) =
      Equiv.Perm.blockSlotMap m 1 τ * Equiv.Perm.blockSlotMap m σ (fun _ => 1) := by
  refine Equiv.ext fun p => ?_
  obtain ⟨⟨j, t⟩, rfl⟩ : ∃ q, finCongr (Equiv.sum_comp σ m) (finSigmaFinEquiv q) = p :=
    ⟨finSigmaFinEquiv.symm ((finCongr (Equiv.sum_comp σ m)).symm p), by
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]⟩
  rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, Equiv.permCongr_apply, Equiv.symm_apply_apply,
    FurtherChecks.blockSlotMap_one_apply (fun i => m (σ i)), FurtherChecks.blockSlotMap_const_one_apply,
    FurtherChecks.blockSlotMap_const_one_apply, FurtherChecks.blockSlotMap_one_apply]

variable {M : Type u} [Bicategory.{w, v} M] (S : TensorAssociator M) (U : TensorUnit S)

/-- `tensorPow` (module `Canon.CategoryTheory.Bicategory.Monoidal.Semistrict`) is invariant under
re-indexing a word along a cast of its length.
Catalogue: qt-def-unbiased-semistrict-symmetric-monoidal-2-category. -/
theorem tensorPow_comp_cast {n n' : ℕ} (h : n = n') (x : Fin n' → M) :
    tensorPow S U (x ∘ Fin.cast h) = tensorPow S U x := by
  subst h
  rfl

/-- `tensorPow` (module `Canon.CategoryTheory.Bicategory.Monoidal.Semistrict`) on a word
`Fin.cons a w`: `⊗ (a w) = a ⊗ ⊗ w`, with no hypothesis.
Catalogue: qt-def-unbiased-semistrict-symmetric-monoidal-2-category. -/
theorem tensorPow_cons {n : ℕ} (a : M) (w : Fin n → M) :
    tensorPow S U (Fin.cons (α := fun _ => M) a w) = S.tensorObj a (tensorPow S U w) := by
  show S.tensorObj _ (tensorPow S U (Fin.tail (Fin.cons (α := fun _ => M) a w))) = _
  rw [Fin.cons_zero, Fin.tail_cons]

section Gray

variable {S U} [Bicategory.Strict M] {π : Pentagonator S} {ν : TwoUnitors U}

/-- In a Gray monoid the tensor of a one-letter word is its letter: `⊗¹ x = x₀` (`tensorPow` of
`Canon.CategoryTheory.Bicategory.Monoidal.Semistrict`).
Catalogue: qt-def-unbiased-semistrict-symmetric-monoidal-2-category. -/
theorem IsGrayMonoid.tensorPow_one (hG : IsGrayMonoid S π ν) (x : Fin 1 → M) :
    tensorPow S U x = x 0 :=
  hG.tensorObj_unit_right (x 0)

/-- In a Gray monoid the tensor of an appended word is the tensor of the tensors:
`⊗ (x ++ y) = ⊗ x ⊗ ⊗ y` (`tensorPow` of `Canon.CategoryTheory.Bicategory.Monoidal.Semistrict`).
Catalogue: qt-def-unbiased-semistrict-symmetric-monoidal-2-category. -/
theorem IsGrayMonoid.tensorPow_append (hG : IsGrayMonoid S π ν) {m n : ℕ} (x : Fin m → M)
    (y : Fin n → M) :
    tensorPow S U (Fin.append x y) = S.tensorObj (tensorPow S U x) (tensorPow S U y) := by
  induction m with
  | zero =>
    rw [Fin.append_left_nil x y rfl, tensorPow_comp_cast]
    exact (hG.tensorObj_unit_left _).symm
  | succ m ih =>
    rw [← Fin.cons_self_tail x, Fin.append_cons, tensorPow_comp_cast, tensorPow_cons,
      tensorPow_cons, ih, hG.tensorObj_assoc]

/-- In a Gray monoid the unit cell of `⊗ⁿ` is an identity: `⊗ⁿ (1_{xᵢ}) = 1_{⊗ⁿ x}` on the nose
(`tensorPowHom` of `Canon.CategoryTheory.Bicategory.Monoidal.Semistrict`; from the strict
unitality of the cubical `⊗`).
Catalogue: qt-def-unbiased-semistrict-symmetric-monoidal-2-category. -/
theorem IsGrayMonoid.tensorPowHom_id (hG : IsGrayMonoid S π ν) :
    ∀ {n : ℕ} (x : Fin n → M), tensorPowHom S U (fun i => 𝟙 (x i)) = 𝟙 (tensorPow S U x)
  | 0, _ => rfl
  | n + 1, x => by
    show S.tensorHom (𝟙 (x 0)) (tensorPowHom S U fun i : Fin n => 𝟙 (x i.succ)) = _
    rw [hG.tensorPowHom_id (fun i : Fin n => x i.succ)]
    obtain ⟨e, -⟩ := hG.isCubical.1 (x 0, tensorPow S U fun i : Fin n => x i.succ)
    exact e

end Gray

/-- The recursion of the composition cell `tensorPowComp` of
`Canon.CategoryTheory.Bicategory.Monoidal.Semistrict` through the tensorator: at arity `n + 1`,
`⊗(f ≫ g) ≅ ⊗f ≫ ⊗g` is `1 ⊗ (tensorPowComp of the tails)` followed by the inverse of the
tensorator of `S.tensor` at `(f₀, ⊗ tail f)`, `(g₀, ⊗ tail g)`.
Catalogue: qt-def-unbiased-semistrict-symmetric-monoidal-2-category. -/
theorem tensorPowComp_succ {n : ℕ} {x y z : Fin (n + 1) → M} (f : ∀ i, x i ⟶ y i)
    (g : ∀ i, y i ⟶ z i) :
    tensorPowComp S U f g =
      S.tensorHomIso (Iso.refl _) (tensorPowComp S U (fun i => f i.succ) fun i => g i.succ) ≪≫
        (tensorator S.tensor _ _ _ _).symm :=
  rfl

/-- The composition cell `tensorPowComp` of `Canon.CategoryTheory.Bicategory.Monoidal.Semistrict`
at arity `2`: the tensorator of `S.tensor` at `(f₀, f₁ ⊗ 1_I)`, `(g₀, g₁ ⊗ 1_I)` (inverted), after
`1 ⊗ (1 ⊗ λ⁻¹)` on the trailing unit.
Catalogue: qt-def-unbiased-semistrict-symmetric-monoidal-2-category. -/
theorem tensorPowComp_two {x y z : Fin 2 → M} (f : ∀ i, x i ⟶ y i) (g : ∀ i, y i ⟶ z i) :
    tensorPowComp S U f g =
      S.tensorHomIso (Iso.refl (f 0 ≫ g 0))
        (S.tensorHomIso (Iso.refl (f 1 ≫ g 1)) (λ_ (𝟙 U.unit)).symm ≪≫
          (tensorator S.tensor (f 1) (g 1) (𝟙 U.unit) (𝟙 U.unit)).symm) ≪≫
        (tensorator S.tensor (f 0) (g 0) (S.tensorHom (f 1) (𝟙 U.unit))
          (S.tensorHom (g 1) (𝟙 U.unit))).symm :=
  rfl

section GrayComp

variable {S U} [Bicategory.Strict M] {π : Pentagonator S} {ν : TwoUnitors U}

/-- In a Gray monoid the composition cell of `⊗` (module
`Canon.CategoryTheory.Bicategory.Monoidal.Semistrict`) at `(f, F)`, `(1, G)` is an identity, with
the identity 1-cell written as `eqToHom`.
Catalogue: qt-def-unbiased-semistrict-symmetric-monoidal-2-category. -/
theorem FurtherChecks.mapComp_eqToHom_left (hG : IsGrayMonoid S π ν) {a a' a'' b b' b'' : M}
    (f : a ⟶ a') (F : b ⟶ b') (h : a' = a'') (G : b' ⟶ b'') :
    ∃ e, S.tensor.mapComp (f ×ₘ F) (eqToHom h ×ₘ G) = eqToIso e := by
  subst h
  exact hG.isCubical.2.1 f F G

/-- In a Gray monoid the composition cell of `⊗` (module
`Canon.CategoryTheory.Bicategory.Monoidal.Semistrict`) at `(f, 1)`, `(g, G)` is an identity, with
the identity 1-cell written as `eqToHom`.
Catalogue: qt-def-unbiased-semistrict-symmetric-monoidal-2-category. -/
theorem FurtherChecks.mapComp_eqToHom_right (hG : IsGrayMonoid S π ν) {a a' a'' b b' b'' : M}
    (f : a ⟶ a') (h : b = b') (g : a' ⟶ a'') (G : b' ⟶ b'') :
    ∃ e, S.tensor.mapComp (f ×ₘ eqToHom h) (g ×ₘ G) = eqToIso e := by
  subst h
  exact hG.isCubical.2.2 f g G

/-- In a Gray monoid `⊗ⁿ` (`tensorPowHom` of `Canon.CategoryTheory.Bicategory.Monoidal.Semistrict`)
of identity 1-cells, written as `eqToHom`, is an identity.
Catalogue: qt-def-unbiased-semistrict-symmetric-monoidal-2-category. -/
theorem FurtherChecks.tensorPowHom_eqToHom (hG : IsGrayMonoid S π ν) {n : ℕ} {x y : Fin n → M}
    (h : ∀ i, x i = y i) : ∃ e, tensorPowHom S U (fun i => eqToHom (h i)) = eqToHom e := by
  obtain rfl : x = y := funext h
  exact ⟨rfl, hG.tensorPowHom_id x⟩

omit [Bicategory.Strict M] in
/-- `1 ⊗ e` for an identity 2-cell `e` written as `eqToIso` is an identity (`tensorHomIso` of
the monoidal structure used by `Canon.CategoryTheory.Bicategory.Monoidal.Semistrict`).
Catalogue: qt-def-unbiased-semistrict-symmetric-monoidal-2-category. -/
theorem FurtherChecks.tensorHomIso_refl_eqToIso {X X' Y Y' : M} (f : X ⟶ X') {g g' : Y ⟶ Y'}
    (h : g = g') : ∃ e, S.tensorHomIso (Iso.refl f) (eqToIso h) = eqToIso e := by
  subst h
  refine ⟨rfl, Iso.ext ?_⟩
  simp only [TensorAssociator.tensorHomIso, eqToIso_refl, PrelaxFunctor.map₂Iso_hom,
    Iso.prod_hom, Iso.refl_hom]
  exact S.tensor.map₂_id _

/-- The `n`-ary cubical property of `⊗ⁿ` in a Gray monoid: the composition cell
`tensorPowComp f g : ⊗(f ≫ g) ≅ ⊗f ≫ ⊗g` of `Canon.CategoryTheory.Bicategory.Monoidal.Semistrict`
is an identity whenever, for every `i > j`, `fᵢ` or `gⱼ` is an identity (written as `eqToHom`).
Catalogue: qt-def-unbiased-semistrict-symmetric-monoidal-2-category. -/
theorem IsGrayMonoid.tensorPowComp_eq_eqToIso (hG : IsGrayMonoid S π ν) :
    ∀ {n : ℕ} {x y z : Fin n → M} (f : ∀ i, x i ⟶ y i) (g : ∀ i, y i ⟶ z i),
      (∀ i j : Fin n, j < i →
        (∃ h : x i = y i, f i = eqToHom h) ∨ ∃ h : y j = z j, g j = eqToHom h) →
      ∃ e, tensorPowComp S U f g = eqToIso e
  | 0, _, _, _, _, _, _ => ⟨(Bicategory.Strict.id_comp (𝟙 U.unit)).symm, by
      show (λ_ (𝟙 U.unit)).symm = _
      rw [Bicategory.Strict.leftUnitor_eqToIso]
      ext
      rfl⟩
  | n + 1, x, y, z, f, g, hfg => by
    obtain ⟨e₁, he₁⟩ := hG.tensorPowComp_eq_eqToIso (fun i => f i.succ) (fun i => g i.succ)
      fun i j hij => hfg i.succ j.succ (Fin.succ_lt_succ_iff.mpr hij)
    obtain ⟨e₂, he₂⟩ := FurtherChecks.tensorHomIso_refl_eqToIso (S := S) (f 0 ≫ g 0) e₁
    have h₃ : ∃ e, S.tensor.mapComp (f 0 ×ₘ tensorPowHom S U fun i => f i.succ)
        (g 0 ×ₘ tensorPowHom S U fun i => g i.succ) = eqToIso e := by
      by_cases hg : ∃ h : y 0 = z 0, g 0 = eqToHom h
      · obtain ⟨h, hh⟩ := hg
        rw [hh]
        exact FurtherChecks.mapComp_eqToHom_left hG _ _ h _
      · have hf : ∀ i : Fin n, ∃ h : x i.succ = y i.succ, f i.succ = eqToHom h := fun i =>
          (hfg i.succ 0 (Fin.succ_pos i)).resolve_right hg
        choose h hh using hf
        have hfun : (fun i : Fin n => f i.succ) = fun i => eqToHom (h i) := funext hh
        obtain ⟨e, he⟩ := FurtherChecks.tensorPowHom_eqToHom (U := U) hG h
        rw [hfun, he]
        exact FurtherChecks.mapComp_eqToHom_right hG _ e _ _
    obtain ⟨e₃, he₃⟩ := h₃
    rw [tensorPowComp_succ, he₁, he₂, tensorator, Iso.symm_symm_eq, he₃, eqToIso_trans]
    exact ⟨_, rfl⟩

/-- Left unitality of `⊗ⁿ` in a Gray monoid: the composition cell `tensorPowComp` of
`Canon.CategoryTheory.Bicategory.Monoidal.Semistrict` at `(1, g)` is an identity.
Catalogue: qt-def-unbiased-semistrict-symmetric-monoidal-2-category. -/
theorem IsGrayMonoid.tensorPowComp_id_left (hG : IsGrayMonoid S π ν) {n : ℕ} {x y : Fin n → M}
    (g : ∀ i, x i ⟶ y i) : ∃ e, tensorPowComp S U (fun i => 𝟙 (x i)) g = eqToIso e :=
  hG.tensorPowComp_eq_eqToIso _ g fun _ _ _ => Or.inl ⟨rfl, (eqToHom_refl _ _).symm⟩

/-- Right unitality of `⊗ⁿ` in a Gray monoid: the composition cell `tensorPowComp` of
`Canon.CategoryTheory.Bicategory.Monoidal.Semistrict` at `(f, 1)` is an identity.
Catalogue: qt-def-unbiased-semistrict-symmetric-monoidal-2-category. -/
theorem IsGrayMonoid.tensorPowComp_id_right (hG : IsGrayMonoid S π ν) {n : ℕ} {x y : Fin n → M}
    (f : ∀ i, x i ⟶ y i) : ∃ e, tensorPowComp S U f (fun i => 𝟙 (y i)) = eqToIso e :=
  hG.tensorPowComp_eq_eqToIso f _ fun _ _ _ => Or.inr ⟨rfl, (eqToHom_refl _ _).symm⟩

end GrayComp

end CategoryTheory.Bicategory
