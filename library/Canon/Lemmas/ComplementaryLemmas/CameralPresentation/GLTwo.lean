import Canon.Lemmas.ComplementaryLemmas.CameralPresentation.DiagonalMatrices

/-!
# The cameral presentation of the Chevalley quotient for `GL₂`

Over a field in which `2` is invertible, the diagonal torus of `GL₂` and the group of two elements
present the quotient of the `2 × 2` matrices by conjugation, with coordinates trace and determinant,
as the quotient of the diagonal matrices by the permutations of the diagonal entries.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory Opposite
open scoped MonObj MatrixGroups

namespace ComplementaryLemmas.CameralPresentation

variable {k : Type u} [Field k] {T U : Over (Spec (.of k))} {S : Scheme.{u}}
  {p : Spec (.of k) ⟶ S} {x : Γ(Spec (.of k), ⊤)} (hx : HiggsForms.IsCoordinate p x)

/-- If `2` is invertible in `k`, a function on a scheme over `k` that is its own negative
vanishes. -/
theorem eq_zero_of_eq_neg (h2 : (2 : k) ≠ 0) {a : Γ(T.left, ⊤)} (h : a = -a) : a = 0 := by
  have h' : IsUnit (2 : Γ(T.left, ⊤)) :=
    map_ofNat (scalars T) 2 ▸ (IsUnit.mk0 _ h2).map (scalars T)
  refine h'.mul_left_cancel ?_
  rw [mul_zero, two_mul]
  exact add_eq_zero_iff_eq_neg.2 h

variable (T) in
/-- The element `diag(-1, 1)` of the diagonal torus. -/
def reflection : T ⟶ (diagonalTorus k).X := ofTorusCoords ![-1, 1]

theorem toGL_reflection :
    toGL (reflection T ≫ (diagonalTorus k).incl) = diagonalGL ![-1, 1] :=
  (toGL_comp_torusIncl _).trans (congrArg _ (torusCoords_ofTorusCoords _))

theorem IsMonomial.pull {n : U ⟶ generalLinear k} {w : Equiv.Perm (Fin 2)}
    (h : IsMonomial (toGL n) w) (t : T ⟶ U) : IsMonomial (toGL (t ≫ n)) w := fun i j hij => by
  rw [toGL_comp, Matrix.GeneralLinearGroup.map_apply, h i j hij, map_zero]

/-- A section of `GL₂` given by monomial matrices of the permutation `w` acts as `w` on the diagonal
matrices. -/
theorem actsAs_of_isMonomial {n : U ⟶ generalLinear k} {w : Equiv.Perm (Fin 2)}
    (h : IsMonomial (toGL n) w) :
    HiggsCoefficient.ActsAs (A := higgsCoefficient hx) (cartanIncl k) n
      ((Over.map (specOver k (MvPolynomial (Fin 2) k)).hom).map ((symmetricCover k).ρ w)) := by
  have e := toMatrix_comp_cartanIncl (snd U (cartan k) ≫
    (Over.map (specOver k (MvPolynomial (Fin 2) k)).hom).map ((symmetricCover k).ρ w))
  rw [coords_comp_permute] at e
  refine toMatrix_injective ((toMatrix_comp_conjugation (n ⊗ₘ cartanIncl k)).trans
    (Eq.trans ?_ (e.symm.trans (congrArg toMatrix (Category.assoc _ _ _)))))
  rw [tensorHom_fst, tensorHom_snd, toMatrix_comp_cartanIncl, (h.pull _).conj_diagonal]

theorem mul_diagonalGL_apply {R : Type*} [CommRing R] (g : GL (Fin 2) R) (t : Fin 2 → Rˣ)
    (i j : Fin 2) : (g * diagonalGL t) i j = g i j * t j :=
  Matrix.mul_diagonal _ _ _ _

theorem diagonalGL_mul_apply {R : Type*} [CommRing R] (g : GL (Fin 2) R) (t : Fin 2 → Rˣ)
    (i j : Fin 2) : (diagonalGL t * g) i j = t i * g i j :=
  Matrix.diagonal_mul _ _ _ _

/-- An element of the normalizer of the diagonal torus has at most one entry in each row. -/
theorem mul_eq_zero_of_mem_normalizer (h2 : (2 : k) ≠ 0) {n : U ⟶ generalLinear k}
    (hn : n ∈ (GroupScheme.normalizer (diagonalTorus k).incl).obj (op U)) (i : Fin 2) :
    toGL n i 0 * toGL n i 1 = 0 := by
  obtain ⟨h', hh'⟩ := hn (𝟙 U) (reflection U)
  have e : toGL n * diagonalGL ![-1, 1] = diagonalGL (torusCoords h') * toGL n := by
    have := congrArg toGL hh'
    rw [Category.id_comp, toGL_mul, toGL_mul, toGL_inv, toGL_reflection] at this
    rw [← mul_inv_eq_iff_eq_mul, this]
    exact toGL_comp_torusIncl h'
  have h (j) : toGL n i j * (![-1, 1] j : Γ(U.left, ⊤)ˣ) = torusCoords h' i * toGL n i j := by
    rw [← mul_diagonalGL_apply, e, diagonalGL_mul_apply]
  have h0 := h 0
  have h1 := h 1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Units.val_neg, Units.val_one] at h0 h1
  refine eq_zero_of_eq_neg h2 ?_
  linear_combination toGL n i 0 * h1 - toGL n i 1 * h0

/-- An element of `GL₂` that commutes with the diagonal torus is diagonal. -/
theorem mem_torus_of_commute (h2 : (2 : k) ≠ 0) {g : U ⟶ generalLinear k}
    (h : Commute g (reflection U ≫ (diagonalTorus k).incl)) : g ∈ (diagonalTorus k).points U := by
  have e : toGL g * diagonalGL ![-1, 1] = diagonalGL ![-1, 1] * toGL g := by
    rw [← toGL_reflection, ← toGL_mul, ← toGL_mul, h.eq]
  have h (i j) : toGL g i j * (![-1, 1] j : Γ(U.left, ⊤)ˣ) =
      (![-1, 1] i : Γ(U.left, ⊤)ˣ) * toGL g i j := by
    rw [← mul_diagonalGL_apply, e, diagonalGL_mul_apply]
  have h0 := h 0 1
  have h1 := h 1 0
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Units.val_neg, Units.val_one, mul_one,
    neg_mul, one_mul, mul_neg] at h0 h1
  exact exists_comp_torusIncl g (eq_zero_of_eq_neg h2 h0) (eq_zero_of_eq_neg h2 h1.symm)

/-- The diagonal matrices are the points of the scheme of matrices that the diagonal torus
fixes. -/
theorem exists_comp_cartanIncl_iff (h2 : (2 : k) ≠ 0) (f : T ⟶ matrices k) :
    (∃ g, g ≫ cartanIncl k = f) ↔
      ((diagonalTorus k).incl ⊗ₘ f) ≫ conjugation k = snd _ _ ≫ f := by
  constructor
  · rintro ⟨g, rfl⟩
    apply toMatrix_injective
    have e : toGL (fst (diagonalTorus k).X T ≫ (diagonalTorus k).incl) =
        diagonalGL (torusCoords (fst (diagonalTorus k).X T)) := toGL_comp_torusIncl _
    rw [toMatrix_comp_conjugation, tensorHom_fst, tensorHom_snd, ← Category.assoc,
      toMatrix_comp_cartanIncl, e, (isMonomial_diagonalGL _).conj_diagonal]
    rfl
  · intro h
    have e : conj (diagonalGL ![-1, 1]) (toMatrix f) = toMatrix f := by
      have e' := congrArg (fun g => toMatrix (lift (reflection T) (𝟙 T) ≫ g)) h
      simp only [← Category.assoc, lift_snd, toMatrix_comp_conjugation, lift_map, lift_fst,
        toGL_reflection, Category.id_comp] at e'
      exact e'
    rw [conj_eq_iff] at e
    have h (i j) : (![-1, 1] i : Γ(T.left, ⊤)ˣ) * toMatrix f i j =
        toMatrix f i j * (![-1, 1] j : Γ(T.left, ⊤)ˣ) :=
      (Matrix.diagonal_mul _ _ _ _).symm.trans ((congrFun (congrFun e i) j).trans
        (Matrix.mul_diagonal _ _ _ _))
    have h0 := h 0 1
    have h1 := h 1 0
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Units.val_neg, Units.val_one, mul_one,
      neg_mul, one_mul, mul_neg] at h0 h1
    exact exists_comp_cartanIncl f (eq_zero_of_eq_neg h2 h0.symm) (eq_zero_of_eq_neg h2 h1)

/-- A section that acts trivially on the diagonal matrices lies in the torus. -/
theorem mem_torus_of_actsAs {n : U ⟶ generalLinear k}
    (h : HiggsCoefficient.ActsAs (A := higgsCoefficient hx) (cartanIncl k) n (𝟙 _)) :
    n ∈ (diagonalTorus k).points U := by
  let c : U ⟶ cartan k := ofCoords ![1, 0] ≫ (cartanIso k).inv
  have hc : toMatrix (c ≫ cartanIncl k) = Matrix.diagonal ![1, 0] := by
    rw [toMatrix_comp_cartanIncl, Category.assoc, Iso.inv_hom_id, Category.comp_id,
      coords_ofCoords]
  have e : conj (toGL n) (Matrix.diagonal ![1, 0]) = Matrix.diagonal ![1, 0] := by
    have h' : (n ⊗ₘ cartanIncl k) ≫ conjugation k = snd U (cartan k) ≫ 𝟙 _ ≫ cartanIncl k := h
    have e' := congrArg (fun g => toMatrix (lift (𝟙 U) c ≫ g)) h'
    simp only [← Category.assoc, lift_snd, toMatrix_comp_conjugation, lift_map, lift_fst,
      Category.id_comp, hc] at e'
    exact e'
  rw [conj_eq_iff] at e
  have h (i j) : toGL n i j * ![1, 0] j = ![1, 0] i * toGL n i j :=
    (Matrix.mul_diagonal _ _ _ _).symm.trans ((congrFun (congrFun e i) j).trans
      (Matrix.diagonal_mul _ _ _ _))
  have h0 := h 0 1
  have h1 := h 1 0
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, mul_zero, zero_mul, one_mul]
    at h0 h1
  exact exists_comp_torusIncl n h0.symm h1

/-- Monomial matrices normalize the diagonal torus. -/
theorem mem_normalizer_of_isMonomial {n : U ⟶ generalLinear k} {w : Equiv.Perm (Fin 2)}
    (h : IsMonomial (toGL n) w) :
    n ∈ (GroupScheme.normalizer (diagonalTorus k).incl).obj (op U) := by
  intro T f t
  have e : (toGL ((f ≫ n) * (t ≫ (diagonalTorus k).incl) * (f ≫ n)⁻¹)).1 =
      Matrix.diagonal ((fun i => (torusCoords t i : Γ(T.left, ⊤))) ∘ ⇑w⁻¹) := by
    have e' : toGL (t ≫ (diagonalTorus k).incl) = diagonalGL (torusCoords t) :=
      toGL_comp_torusIncl _
    rw [toGL_mul, toGL_mul, toGL_inv, e', ← (h.pull f).conj_diagonal]
    rfl
  obtain ⟨h', hh'⟩ := exists_comp_torusIncl ((f ≫ n) * (t ≫ (diagonalTorus k).incl) * (f ≫ n)⁻¹)
    ((congrFun (congrFun e 0) 1).trans (Matrix.diagonal_apply_ne _ zero_ne_one))
    ((congrFun (congrFun e 1) 0).trans (Matrix.diagonal_apply_ne _ one_ne_zero))
  exact ⟨h', hh'.symm⟩

theorem mem_basicOpen_or {Y : Scheme.{u}} {a b : Γ(Y, ⊤)} (h : IsUnit (a - b)) (y : Y) :
    y ∈ Y.basicOpen a ∨ y ∈ Y.basicOpen b := by
  have h' := h.map (Y.presheaf.germ ⊤ y trivial).hom
  rw [map_sub, sub_eq_add_neg] at h'
  rw [Scheme.mem_basicOpen_top, Scheme.mem_basicOpen_top]
  exact (IsLocalRing.isUnit_or_isUnit_of_isUnit_add h').imp_right fun h => (IsUnit.neg_iff _).1 h

theorem isUnit_appTop_basicOpen {Y : Scheme.{u}} (a : Γ(Y, ⊤)) :
    IsUnit ((Y.basicOpen a).ι.appTop.hom a) := by
  refine (Y.basicOpen a).toScheme.toRingedSpace.isUnit_of_isUnit_germ ⊤ _ fun x _ =>
    (Scheme.mem_basicOpen_top ..).1 ?_
  rw [← Scheme.preimage_basicOpen_top]
  exact x.2

/-- If the product of the functions `a` and `c` vanishes, then `c` vanishes where a multiple of `a`
does not. -/
theorem appTop_eq_zero {Y : Scheme.{u}} {a c d : Γ(Y, ⊤)} (h : a * c = 0) (hd : a ∣ d) :
    (Y.basicOpen d).ι.appTop.hom c = 0 := by
  obtain ⟨b, rfl⟩ := hd
  have := isUnit_appTop_basicOpen (a * b)
  rw [map_mul] at this
  exact (isUnit_of_mul_isUnit_left this).mul_left_cancel (by rw [← map_mul, h, map_zero, mul_zero])

theorem isMonomial_one {R : Type*} [CommRing R] {g : GL (Fin 2) R} (h0 : g 0 1 = 0)
    (h1 : g 1 0 = 0) : IsMonomial g 1 := by
  intro i j hij
  fin_cases i <;> fin_cases j
  exacts [absurd rfl hij, h0, h1, absurd rfl hij]

theorem isMonomial_swap {R : Type*} [CommRing R] {g : GL (Fin 2) R} (h0 : g 0 0 = 0)
    (h1 : g 1 1 = 0) : IsMonomial g (Equiv.swap 0 1) := by
  intro i j hij
  fin_cases i <;> fin_cases j
  exacts [h0, absurd rfl hij, absurd rfl hij, h1]

/-- An element of the normalizer of the diagonal torus is, near each point, a monomial matrix. -/
theorem exists_isMonomial (h2 : (2 : k) ≠ 0) {n : U ⟶ generalLinear k}
    (hn : n ∈ (GroupScheme.normalizer (diagonalTorus k).incl).obj (op U)) (u : U.left) :
    ∃ (V : U.left.Opens) (w : Equiv.Perm (Fin 2)), u ∈ V ∧
      IsMonomial (toGL (Over.homMk V.ι ≫ n : Over.mk (V.ι ≫ U.hom) ⟶ generalLinear k)) w := by
  have hr := mul_eq_zero_of_mem_normalizer h2 hn
  have hd : IsUnit (toGL n 0 0 * toGL n 1 1 - toGL n 0 1 * toGL n 1 0) := by
    have := (Matrix.GeneralLinearGroup.det (toGL n)).isUnit
    rwa [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two] at this
  have key (V : U.left.Opens) (i j : Fin 2) :
      toGL (Over.homMk V.ι ≫ n : Over.mk (V.ι ≫ U.hom) ⟶ generalLinear k) i j =
        V.ι.appTop.hom (toGL n i j) := by
    rw [toGL_comp]
    rfl
  have hr' (i) : toGL n i 1 * toGL n i 0 = 0 := (mul_comm _ _).trans (hr i)
  rcases mem_basicOpen_or hd u with h | h
  · exact ⟨_, 1, h, isMonomial_one
      ((key _ _ _).trans (appTop_eq_zero (hr 0) (dvd_mul_right _ _)))
      ((key _ _ _).trans (appTop_eq_zero (hr' 1) (dvd_mul_left _ _)))⟩
  · exact ⟨_, Equiv.swap 0 1, h, isMonomial_swap
      ((key _ _ _).trans (appTop_eq_zero (hr' 0) (dvd_mul_right _ _)))
      ((key _ _ _).trans (appTop_eq_zero (hr 1) (dvd_mul_left _ _)))⟩

instance : IsCommMonObj (diagonalTorus k).X :=
  inferInstanceAs (IsCommMonObj (splitTorus (Spec (.of k)) 2).X)

theorem isTorus_diagonalTorus : GroupScheme.IsTorus ⟨(diagonalTorus k).X⟩ :=
  isTorus_splitTorus (Spec (.of k)) 2

/-- The presentation of the quotient of the `2 × 2` matrices by conjugation as the quotient of the
diagonal matrices by the permutations of the diagonal entries, for the diagonal torus of `GL₂`. -/
def cameralPresentation (h2 : (2 : k) ≠ 0) :
    (chevalleyQuotient hx).CameralPresentation (Equiv.Perm (Fin 2)) where
  torus := diagonalTorus k
  isTorus := isTorus_diagonalTorus
  mem_torus_of_centralizer g hg := mem_torus_of_commute h2 (by
    simpa using hg (𝟙 _) (reflection _))
  cover := symmetricCover k
  incl := cartanIncl k
  isClosedImmersion_incl := inferInstanceAs (IsClosedImmersion (cartanIncl k).left)
  incl_map := (congrArg CommaMorphism.left cartanIncl_comp_invariants).trans (Category.id_comp _)
  exists_incl_iff f := exists_comp_cartanIncl_iff h2 f
  exists_normalizer w := by
    have h : IsMonomial (toGL (ofGL (T := Over.mk (𝟙 (Spec (.of k)))) (permutationGL w))) w := by
      rw [toGL_ofGL]
      exact isMonomial_permutationGL w
    exact ⟨Over.mk (𝟙 _), ofGL (permutationGL w), inferInstanceAs (Flat (𝟙 _)),
      inferInstanceAs (Surjective (𝟙 _)), inferInstanceAs (LocallyOfFinitePresentation (𝟙 _)),
      mem_normalizer_of_isMonomial h, actsAs_of_isMonomial hx h⟩
  exists_actsAs n hn u := by
    obtain ⟨V, w, hu, hw⟩ := exists_isMonomial h2 hn u
    exact ⟨V, w, hu, actsAs_of_isMonomial hx hw⟩
  mem_torus_of_actsAs n _ h := mem_torus_of_actsAs hx h
  isQuotient f hf := existsUnique_symmetricCover_comp_eq k f hf
  generic := discriminantOpen k
  dense_generic := dense_discriminantOpen k
  isFiniteGroupTorsor_generic := isFiniteGroupTorsor_symmetricCover k

end ComplementaryLemmas.CameralPresentation
