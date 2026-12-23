import Canon.AlgebraicGeometry.Group.Reductive.RegularCentralizer

universe u

open CategoryTheory MonoidalCategory Limits

noncomputable section

namespace AlgebraicGroup.RegularCentralizerSanity

section Centralizer

variable {k : Type u} [CommRing k] (G : CommAlgCat.{u} k ⥤ GrpCat.{u})

/-- The fibre of `I` over `0 ∈ 𝔤(R)` is all of `G(R)` (`I` is not flat over `𝔤`).
Catalogue: nt-con-centralizer-group-scheme. -/
theorem centralizer_one (R : CommAlgCat.{u} k) : lieCentralizer G (1 : lieAlgebraPoints G R) = ⊤ :=
  eq_top_iff.mpr fun g _ => Subgroup.mem_comap.mpr
    (Subgroup.mem_centralizer_singleton_iff.mpr (by simp))

/-- For a commutative `G` (a torus), every fibre `I_x` is all of `G(R)`.
Catalogue: nt-con-centralizer-group-scheme. -/
theorem centralizer_eq_top_of_comm (hG : ∀ (R : CommAlgCat.{u} k) (x y : G.obj R), x * y = y * x)
    {R : CommAlgCat.{u} k} (x : lieAlgebraPoints G R) : lieCentralizer G x = ⊤ :=
  eq_top_iff.mpr fun _ _ => Subgroup.mem_comap.mpr
    (Subgroup.mem_centralizer_singleton_iff.mpr (hG _ _ _))

/-- `(ε ↦ 0) ⊗ k` followed by `k ⊗ k ≅ k` is `k[ε] ⊗ k ≅ k[ε]` followed by `ε ↦ 0`. -/
theorem fstHom_whiskerRight_leftUnitor :
    (CommAlgCat.ofHom (TrivSqZeroExt.fstHom k k k) ▷ CommAlgCat.of k k) ≫
      (λ_ (CommAlgCat.of k k)).hom =
    (ρ_ (CommAlgCat.of k (DualNumber k))).hom ≫ CommAlgCat.ofHom (TrivSqZeroExt.fstHom k k k) := by
  rw [show (λ_ (CommAlgCat.of k k)).hom = (ρ_ (𝟙_ (CommAlgCat.{u} k))).hom from unitors_equal]
  exact rightUnitor_naturality _

/-- At `R = k`, `𝔤(k)` is the library's `Lie(G) = ker(G(k[ε]) → G(k))`, through the right
unitor `k[ε] ⊗ k ≅ k[ε]`.
Catalogue: nt-con-centralizer-group-scheme. -/
theorem lieAlgebraPoints_base : Nonempty (lieAlgebraPoints G (CommAlgCat.of k k) ≃*
    AlgebraicGeometry.AffineGroupScheme.lieAlgebra G) := by
  let e := (G.mapIso (ρ_ (CommAlgCat.of k (DualNumber k)))).groupIsoToMulEquiv
  have h : ∀ y, (G.map ((CommAlgCat.ofHom (TrivSqZeroExt.fstHom k k k) ▷ CommAlgCat.of k k) ≫
      (λ_ (CommAlgCat.of k k)).hom)).hom y =
      (G.map (CommAlgCat.ofHom (TrivSqZeroExt.fstHom k k k))).hom (e y) := fun y => by
    rw [fstHom_whiskerRight_leftUnitor, G.map_comp]; rfl
  exact ⟨{ toFun := fun x => ⟨e x, MonoidHom.mem_ker.mpr ((h x).symm.trans x.2)⟩
           invFun := fun y => ⟨e.symm y, MonoidHom.mem_ker.mpr
             ((h _).trans (by rw [e.apply_symm_apply]; exact y.2))⟩
           left_inv := fun x => Subtype.ext (e.symm_apply_apply x.1)
           right_inv := fun y => Subtype.ext (e.apply_symm_apply y.1)
           map_mul' := fun x y => Subtype.ext (map_mul e x.1 y.1) }⟩

variable {c : CommAlgCat.{u} k ⥤ Type u} (ε : c ⟶ lieAlgebraFunctor G ⋙ forget GrpCat)

/-- Along the zero section `ε = 0`, `J` is the constant group `G`: `J_a ≅ G(R)` for every `a`.
Catalogue: nt-def-regular-centralizer-group-scheme. -/
theorem regularCentralizer_obj_of_zero
    (hε : ∀ (R : CommAlgCat.{u} k) (a : c.obj R), (lieAlgebraPoints G R).subtype (ε.app R a) = 1)
    (R : CommAlgCat.{u} k) (a : c.obj R) :
    Nonempty ((regularCentralizer G ε).obj ⟨R, a⟩ ≃* G.obj R) := by
  have h : lieCentralizer G (show lieAlgebraPoints G R from ε.app R a) = ⊤ := by
    rw [show (show lieAlgebraPoints G R from ε.app R a) = 1 from Subtype.ext (hε R a)]
    exact centralizer_one G R
  exact ⟨(MulEquiv.subgroupCongr h).trans Subgroup.topEquiv⟩

end Centralizer

section GLTwo

open TensorProduct

/-- `GL₂ : R ↦ GL₂(R)`, the units of `2 × 2` matrices, over `ℚ`. -/
def glTwo : CommAlgCat.{0} ℚ ⥤ GrpCat.{0} where
  obj R := GrpCat.of (Matrix (Fin 2) (Fin 2) R)ˣ
  map f := GrpCat.ofHom (Units.map f.hom.toRingHom.mapMatrix.toMonoidHom)
  map_id _ := by ext; simp
  map_comp _ _ := by ext; simp

/-- `εE₁₂ ∈ M₂(ℚ[ε] ⊗ ℚ)`. -/
def epsE : Matrix (Fin 2) (Fin 2) (DualNumber ℚ ⊗[ℚ] ℚ) :=
  Matrix.single 0 1 (DualNumber.eps ⊗ₜ 1)

/-- `(εE₁₂)² = 0`. -/
theorem epsE_mul_epsE : epsE * epsE = 0 := by
  simp [epsE, Matrix.single_mul_single_of_ne]

/-- The nilpotent `x = 1 + εE₁₂ ∈ 𝔤𝔩₂(ℚ)`, as a point of `Lie(GL₂)(ℚ)`. -/
def nilpotentPoint : lieAlgebraPoints glTwo (CommAlgCat.of ℚ ℚ) :=
  ⟨{ val := 1 + epsE
     inv := 1 - epsE
     val_inv := by simp [add_mul, mul_sub, epsE_mul_epsE]
     inv_val := by simp [sub_mul, mul_add, epsE_mul_epsE] }, by
    refine MonoidHom.mem_ker.mpr (Units.ext ?_)
    change Matrix.map (1 + epsE) _ = 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp [epsE]⟩

/-- `g ∈ I_x` for `x = 1 + εE₁₂` forces `g` upper triangular with equal diagonal entries
(`Ad(g) E₁₂ = E₁₂`).
Catalogue: nt-con-centralizer-group-scheme. -/
theorem of_mem_lieCentralizer_nilpotentPoint {g : (Matrix (Fin 2) (Fin 2) ℚ)ˣ}
    (hg : g ∈ lieCentralizer glTwo nilpotentPoint) :
    (g : Matrix (Fin 2) (Fin 2) ℚ) 1 0 = 0 ∧ (g : Matrix (Fin 2) (Fin 2) ℚ) 0 0 = g 1 1 := by
  have hc := Subgroup.mem_centralizer_singleton_iff.mp (Subgroup.mem_comap.mp hg)
  have h := congrArg (fun u : (Matrix (Fin 2) (Fin 2) (DualNumber ℚ ⊗[ℚ] ℚ))ˣ =>
    (Algebra.TensorProduct.rid ℚ ℚ (DualNumber ℚ)).toRingHom.mapMatrix u.val) hc
  change Matrix.map ((g.val.map fun q => (1 : DualNumber ℚ) ⊗ₜ[ℚ] q) * (1 + epsE)) _ =
    Matrix.map ((1 + epsE) * g.val.map fun q => (1 : DualNumber ℚ) ⊗ₜ[ℚ] q) _ at h
  have h01 := congrArg (fun M => TrivSqZeroExt.snd (M 0 1)) h
  have h11 := congrArg (fun M => TrivSqZeroExt.snd (M 1 1)) h
  simp [Matrix.mul_apply, Fin.sum_univ_two, epsE, Matrix.single_apply] at h01 h11
  exact ⟨h11, h01⟩

/-- `diag(2, 1) ∈ GL₂(ℚ)`. -/
def diagTwoOne : (Matrix (Fin 2) (Fin 2) ℚ)ˣ where
  val := !![2, 0; 0, 1]
  inv := !![1 / 2, 0; 0, 1]
  val_inv := by ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply]
  inv_val := by ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply]

/-- `I_x` is a proper subgroup: for `G = GL₂` over `ℚ` and `x = 1 + εE₁₂`,
`diag(2, 1) ∉ I_x` (`Ad(diag(2, 1)) E₁₂ = 2E₁₂`).
Catalogue: nt-con-centralizer-group-scheme. -/
theorem diagTwoOne_not_mem_lieCentralizer :
    diagTwoOne ∉ lieCentralizer glTwo nilpotentPoint := fun h => by
  have := (of_mem_lieCentralizer_nilpotentPoint h).2
  norm_num [diagTwoOne] at this

/-- Any two elements of `I_x`, `x = 1 + εE₁₂`, commute. -/
theorem mul_comm_of_mem_lieCentralizer {g h : (Matrix (Fin 2) (Fin 2) ℚ)ˣ}
    (hg : g ∈ lieCentralizer glTwo nilpotentPoint) (hh : h ∈ lieCentralizer glTwo nilpotentPoint) :
    g.val * h.val = h.val * g.val := by
  obtain ⟨g1, g2⟩ := of_mem_lieCentralizer_nilpotentPoint hg
  obtain ⟨h1, h2⟩ := of_mem_lieCentralizer_nilpotentPoint hh
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, g1, h1, g2, h2] <;>
    ring

/-- For `G = GL₂` over `ℚ` and the section `ε = 𝟙 : 𝔤 → 𝔤`, the fibre `J_x` at the regular
nilpotent `x = 1 + εE₁₂` is commutative (`{a + bE₁₂}`), while `GL₂(ℚ)` is not.
Catalogue: nt-def-regular-centralizer-group-scheme. -/
theorem regularCentralizer_obj_comm
    (g h : (regularCentralizer glTwo (𝟙 (lieAlgebraFunctor glTwo ⋙ forget GrpCat))).obj
      ⟨CommAlgCat.of ℚ ℚ, nilpotentPoint⟩) : g * h = h * g :=
  Subtype.ext (Units.ext (mul_comm_of_mem_lieCentralizer g.2 h.2))

end GLTwo

section Cameral

variable {C : Type u} [CommRing C] (A : Type u) [CommRing A] [Algebra C A]
  (T : CommAlgCat.{u} C ⥤ GrpCat.{u})

/-- `Ω(c) = T(t)`: the points of `Res_{t/c}(T × t)` over the base are the `T`-points of `t`.
Catalogue: nt-con-weil-restriction-of-scalars-6. -/
theorem weilRestriction_obj_base :
    Nonempty ((weilRestriction A T).obj (CommAlgCat.of C C) ≅ T.obj (CommAlgCat.of C A)) :=
  ⟨T.mapIso (ρ_ (CommAlgCat.of C A))⟩

/-- For the trivial cover `t = c`, `Ω ≅ T`.
Catalogue: nt-con-weil-restriction-of-scalars-6. -/
theorem weilRestriction_self : Nonempty (weilRestriction C T ≅ T) :=
  ⟨NatIso.ofComponents (fun R => T.mapIso (λ_ R)) fun {R S} f => by
    change T.map (CommAlgCat.of C C ◁ f) ≫ T.map (λ_ S).hom = T.map (λ_ R).hom ≫ T.map f
    rw [← T.map_comp, ← T.map_comp]
    exact congrArg T.map (leftUnitor_naturality f)⟩

variable {W : Type*} [Group W] (ρ : W →* (A ≃ₐ[C] A)) (act : W →* Aut T)

/-- `f ∈ J¹(R)` iff `f` is `W`-equivariant: `f ∘ (1 × w) = w⁻¹ ∘ f`, i.e.
`T(ρ w ⊗ 1) f = act(w⁻¹) f`, for every `w`.
Catalogue: nt-con-w-fixed-point-subscheme-j1-of. -/
theorem mem_jOnePoints_iff {R : CommAlgCat.{u} C} (f : (tensorLeft (CommAlgCat.of C A) ⋙ T).obj R) :
    f ∈ jOnePoints A T ρ act R ↔ ∀ w, (T.map (CommAlgCat.ofHom (ρ w).toAlgHom ▷ R)).hom f =
      ((act w⁻¹).hom.app (CommAlgCat.of C A ⊗ R)).hom f := by
  refine Subgroup.mem_iInf.trans (forall_congr' fun w => ?_)
  change ((T.map (CommAlgCat.ofHom (ρ w).toAlgHom ▷ R) ≫
    (act w).hom.app (CommAlgCat.of C A ⊗ R)).hom f = f) ↔ _
  have hinv : (act w⁻¹).hom = (act w).inv := by rw [map_inv]; rfl
  rw [hinv, GrpCat.hom_comp]
  have hi (z) : ((act w).inv.app (CommAlgCat.of C A ⊗ R)).hom
      (((act w).hom.app (CommAlgCat.of C A ⊗ R)).hom z) = z :=
    congrArg (fun φ => φ.hom z) ((act w).hom_inv_id_app (CommAlgCat.of C A ⊗ R))
  have hi' (z) : ((act w).hom.app (CommAlgCat.of C A ⊗ R)).hom
      (((act w).inv.app (CommAlgCat.of C A ⊗ R)).hom z) = z :=
    congrArg (fun φ => φ.hom z) ((act w).inv_hom_id_app (CommAlgCat.of C A ⊗ R))
  constructor
  · intro h
    exact (hi ((T.map (CommAlgCat.ofHom (ρ w).toAlgHom ▷ R)).hom f)).symm.trans
      (congrArg ((act w).inv.app (CommAlgCat.of C A ⊗ R)).hom h)
  · intro h
    exact (congrArg ((act w).hom.app (CommAlgCat.of C A ⊗ R)).hom h).trans (hi' f)

/-- If `W` acts trivially on `t`, `J¹(R)` is the `W`-fixed points of `T(A ⊗ R)`.
Catalogue: nt-con-w-fixed-point-subscheme-j1-of. -/
theorem mem_jOnePoints_of_trivial
    (hρ : ∀ w, CommAlgCat.ofHom (ρ w).toAlgHom = 𝟙 (CommAlgCat.of C A)) {R : CommAlgCat.{u} C}
    (f : (tensorLeft (CommAlgCat.of C A) ⋙ T).obj R) :
    f ∈ jOnePoints A T ρ act R ↔ ∀ w, ((act w).hom.app (CommAlgCat.of C A ⊗ R)).hom f = f := by
  refine Subgroup.mem_iInf.trans (forall_congr' fun w => ?_)
  change ((T.map (CommAlgCat.ofHom (ρ w).toAlgHom ▷ R) ≫
    (act w).hom.app (CommAlgCat.of C A ⊗ R)).hom f = f) ↔ _
  rw [hρ w, id_whiskerRight, T.map_id, Category.id_comp]

variable {Φ : Type*} (s : Φ → W) (a : Φ → ∀ K : CommAlgCat.{u} C, T.obj K →* Kˣ)

/-- Away from the root hyperplanes (no geometric point of `Spec R ×_c t` is fixed by a
reflection), `J^♭(R) = J¹(R)`.
Catalogue: nt-def-ng-s-group-scheme-j-flat-donagi-gaitsgory-variant-of-the-reg. -/
theorem jFlat_eq_univ (R : CommAlgCat.{u} C)
    (h : ∀ (i : Φ) (K : Type u) [Field K] [IsAlgClosed K] [Algebra C K]
      (x : CommAlgCat.of C A ⊗ R ⟶ CommAlgCat.of C K),
      CommAlgCat.ofHom (ρ (s i)).toAlgHom ▷ R ≫ x ≠ x) :
    (jFlat A T ρ act s a).obj R = Set.univ :=
  Set.eq_univ_of_forall fun _ => by
    intro i K _ _ _ x hx
    exact absurd hx (h i K x)

/-- A point `f` with `α(f(x)) = -1` at an `s_α`-fixed geometric point `x` is not in `J^♭`.
Catalogue: nt-def-ng-s-group-scheme-j-flat-donagi-gaitsgory-variant-of-the-reg. -/
theorem not_mem_jFlat (R : CommAlgCat.{u} C) (f : jOnePoints A T ρ act R) (i : Φ)
    (K : Type u) [Field K] [IsAlgClosed K] [Algebra C K]
    (x : CommAlgCat.of C A ⊗ R ⟶ CommAlgCat.of C K)
    (hx : CommAlgCat.ofHom (ρ (s i)).toAlgHom ▷ R ≫ x = x)
    (hf : a i (CommAlgCat.of C K) ((T.map x).hom ((jOnePoints A T ρ act R).subtype f)) = -1) :
    f ∉ (jFlat A T ρ act s a).obj R :=
  fun h => h i K x hx hf

/-- When `2` is invertible on `c`, the unit section lies in `J^♭`.
Catalogue: nt-def-ng-s-group-scheme-j-flat-donagi-gaitsgory-variant-of-the-reg. -/
theorem one_mem_jFlat (h2 : IsUnit (2 : C)) (R : CommAlgCat.{u} C) :
    (1 : jOnePoints A T ρ act R) ∈ (jFlat A T ρ act s a).obj R := by
  intro i K _ _ _ x _
  have : Nontrivial (CommAlgCat.of C K) := inferInstanceAs (Nontrivial K)
  have e1 : (T.map x).hom ((jOnePoints A T ρ act R).subtype 1) = 1 :=
    (congrArg (T.map x).hom (map_one (jOnePoints A T ρ act R).subtype)).trans
      (map_one (T.map x).hom)
  rw [e1, map_one]
  intro h
  have h1 := congrArg Units.val h
  rw [Units.val_one, Units.val_neg, Units.val_one] at h1
  have h2' : (2 : CommAlgCat.of C K) = 0 := by
    rw [← one_add_one_eq_two]
    exact add_eq_zero_iff_eq_neg.mpr h1
  exact (h2.map (algebraMap C (CommAlgCat.of C K))).ne_zero (by rw [map_ofNat]; exact h2')

end Cameral

end AlgebraicGroup.RegularCentralizerSanity

namespace AlgebraicGeometry.Scheme.RegularCentralizerSanity

variable {S c t : Scheme.{u}} (π : t ⟶ c) (a : S ⟶ c)

/-- If `t` is empty, every cameral cover is empty: its points map to `t`.
Catalogue: nt-def-cameral-cover. -/
theorem isEmpty_cameralCover [IsEmpty t] : IsEmpty (cameralCover π a).left :=
  ⟨fun x => ‹IsEmpty t›.false ((pullback.snd a π).base x)⟩

/-- The `T'`-points of `S̃_a` over `s : T' → S` are the lifts `x : T' → t` of `a ∘ s` along `π`
(for `T' = Spec K` geometric: the `W`-orbit of elements of `t(K)` over `a(s)`).
Catalogue: nt-def-cameral-cover. -/
theorem cameralCover_points (T' : Scheme.{u}) (s : T' ⟶ S) :
    Nonempty ({y : T' ⟶ (cameralCover π a).left // y ≫ (cameralCover π a).hom = s} ≃
      {x : T' ⟶ t // x ≫ π = s ≫ a}) := by
  change Nonempty ({y : T' ⟶ pullback a π // y ≫ pullback.fst a π = s} ≃ _)
  exact ⟨{ toFun := fun y => ⟨y.1 ≫ pullback.snd a π, by
              rw [Category.assoc, ← pullback.condition, ← Category.assoc, y.2]⟩
           invFun := fun x => ⟨pullback.lift s x.1 x.2.symm, pullback.lift_fst _ _ _⟩
           left_inv := fun y => Subtype.ext
             (pullback.hom_ext ((pullback.lift_fst _ _ _).trans y.2.symm)
               (pullback.lift_snd _ _ _))
           right_inv := fun x => Subtype.ext (pullback.lift_snd _ _ _) }⟩

end AlgebraicGeometry.Scheme.RegularCentralizerSanity
