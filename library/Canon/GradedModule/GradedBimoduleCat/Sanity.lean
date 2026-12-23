import Canon.GradedModule.GradedBimoduleCat
import Mathlib.Algebra.MonoidAlgebra.Grading

/-!
# Tests for the category of graded bimodules

A shift raises the degrees, the middle algebra is the unit of the tensor product, the tensor
product is balanced and adds the degrees, and the tensor product of complexes is the direct sum
with the sign `(-1)^j` on the second differential, so that a square anticommutes.
-/

namespace RightGradedModuleCat.GradedBimodule.Sanity

open CategoryTheory Limits MulOpposite AddMonoidAlgebra

universe u v w

variable {k : Type w} [CommRing k] {A B C : Type u} [Ring A] [Algebra k A] [Ring B] [Algebra k B]
  [Ring C] [Algebra k C] {𝒜 : ℤ → Submodule k A} {ℬ : ℤ → Submodule k B}
  {𝒞 : ℤ → Submodule k C} {Λ : Type v} [AddCommGroupWithOne Λ] [DecidableEq Λ]

/-! ### Shifts -/

/-- An element of degree `z` has degree `z + a` in `M{a}`. -/
theorem mem_shift (G : GradedBimodule 𝒜 ℬ Λ) {a z : Λ} {x : G.carrier} (hx : x ∈ G.deg z) :
    x ∈ (G.shift a).deg (z + a) := by
  show x ∈ G.deg (z + a - a)
  rwa [add_sub_cancel_right]

/-- Shifting by `a` and then by `b` is shifting by `a + b`. -/
theorem deg_shift_shift (G : GradedBimodule 𝒜 ℬ Λ) (a b z : Λ) :
    ((G.shift a).shift b).deg z = (G.shift (a + b)).deg z :=
  congrArg G.deg (by abel)

/-- A graded algebra over itself. -/
noncomputable abbrev regularBimodule (ℬ : ℤ → Submodule k B) [GradedAlgebra ℬ] :
    GradedBimodule ℬ ℬ ℤ where
  carrier := B
  central r p := Algebra.commutes r p
  deg z := (ℬ z).toAddSubgroup
  isInternal := DirectSum.Decomposition.isInternal ℬ
  smul_mem {n z a p} ha hp := by
    simpa using SetLike.mul_mem_graded ha ((Submodule.mem_toAddSubgroup _).1 hp)
  op_smul_mem {n z b p} hb hp := by
    simpa using SetLike.mul_mem_graded ((Submodule.mem_toAddSubgroup _).1 hp) hb
  algebraMap_smul_mem r z p hp := by
    simpa [← Algebra.smul_def] using (ℬ z).smul_mem r hp

/-- In the polynomials in a variable of degree `2`, shifted by `3`, the unit has degree `3` and
not degree `0`, and the variable has degree `5`. -/
theorem shift_polynomial :
    let G := (regularBimodule (gradeBy ℚ (multiplesHom ℤ (2 : ℤ)) : ℤ → Submodule ℚ
      (AddMonoidAlgebra ℚ ℕ))).shift 3
    (single 0 1 : AddMonoidAlgebra ℚ ℕ) ∈ G.deg 3 ∧
      (single 0 1 : AddMonoidAlgebra ℚ ℕ) ∉ G.deg 0 ∧
      (single 1 1 : AddMonoidAlgebra ℚ ℕ) ∈ G.deg 5 := by
  refine ⟨?_, fun h => ?_, ?_⟩
  · show (single 0 1 : AddMonoidAlgebra ℚ ℕ) ∈ gradeBy ℚ (multiplesHom ℤ (2 : ℤ)) (3 - 3)
    simpa using single_mem_gradeBy (multiplesHom ℤ (2 : ℤ)) 0 (1 : ℚ)
  · have h' : (single 0 1 : AddMonoidAlgebra ℚ ℕ) ∈ gradeBy ℚ (multiplesHom ℤ (2 : ℤ)) (0 - 3) := h
    simpa using (mem_gradeBy_iff ℚ _ _ _).1 h'
  · show (single 1 1 : AddMonoidAlgebra ℚ ℕ) ∈ gradeBy ℚ (multiplesHom ℤ (2 : ℤ)) (5 - 3)
    simpa using single_mem_gradeBy (multiplesHom ℤ (2 : ℤ)) 1 (1 : ℚ)

/-! ### The tensor product -/

variable [GradedAlgebra ℬ]

/-- The tensor of homogeneous elements has the sum of their degrees. -/
theorem tmul_mem_tensorOver (G : GradedBimodule 𝒜 ℬ Λ) (H : GradedBimodule ℬ 𝒞 Λ) {a b : Λ}
    {m : G.carrier} {p : H.carrier} (hm : m ∈ G.deg a) (hp : p ∈ H.deg b) :
    tmulHom m p ∈ (((tensorOver 𝒜 ℬ 𝒞 Λ).obj G).obj H).deg (a + b) :=
  AddSubgroup.subset_closure ⟨a, b, m, hm, p, hp, rfl, rfl⟩

/-- The actions are on the outer factors and the middle algebra moves across. -/
theorem smul_tensorOver (G : GradedBimodule 𝒜 ℬ Λ) (H : GradedBimodule ℬ 𝒞 Λ) (a : A) (b : B)
    (c : C) (m : G.carrier) (p : H.carrier) :
    let T := ((tensorOver 𝒜 ℬ 𝒞 Λ).obj G).obj H
    let t : G.carrier → H.carrier → T.carrier := fun m p => tmulHom m p
    a • t m p = t (a • m) p ∧ op c • t m p = t m (op c • p) ∧ t (op b • m) p = t m (b • p) :=
  ⟨rfl, rfl, tmulHom_smul m b p⟩

/-- The tensor of two maps sends `m ⊗ p` to `f m ⊗ g p`, in either order of the two variables. -/
theorem map_tensorOver {G G' : GradedBimodule 𝒜 ℬ Λ} {H H' : GradedBimodule ℬ 𝒞 Λ}
    (f : G ⟶ G') (g : H ⟶ H') (m : G.carrier) (p : H.carrier) :
    ((((tensorOver 𝒜 ℬ 𝒞 Λ).map f).app H ≫ ((tensorOver 𝒜 ℬ 𝒞 Λ).obj G').map g).1
        (tmulHom m p) = tmulHom (f.1 m) (g.1 p)) ∧
      (((tensorOver 𝒜 ℬ 𝒞 Λ).obj G).map g ≫ ((tensorOver 𝒜 ℬ 𝒞 Λ).map f).app H').1
        (tmulHom m p) = tmulHom (f.1 m) (g.1 p) :=
  ⟨rfl, rfl⟩

/-- Every element of the tensor product is a sum of elementary tensors, and maps balanced over the
middle algebra factor through it, so it is the balanced tensor product. -/
theorem universal_tensorOver (G : GradedBimodule 𝒜 ℬ Λ) (H : GradedBimodule ℬ 𝒞 Λ) {X : Type u}
    [AddCommGroup X] (φ : G.carrier →+ H.carrier →+ X)
    (hφ : ∀ m (b : B) p, φ (op b • m) p = φ m (b • p)) :
    ∃! F : (((tensorOver 𝒜 ℬ 𝒞 Λ).obj G).obj H).carrier →+ X,
      ∀ m p, F (tmulHom m p) = φ m p :=
  ⟨BalancedTensorProduct.lift φ hφ, fun _ _ => rfl,
    fun F hF => balanced_ext fun m p => hF m p⟩

/-- `M ⊗_B N` is the quotient by the middle algebra acting as it does, without a sign: it has a
universal balanced biadditive map that commutes with the outer actions. -/
theorem exists_balanced_tensorOver (G : GradedBimodule 𝒜 ℬ Λ) (H : GradedBimodule ℬ 𝒞 Λ) :
    ∃ t : G.carrier →+ H.carrier →+ (((tensorOver 𝒜 ℬ 𝒞 Λ).obj G).obj H).carrier,
      (∀ (a : A) m p, a • t m p = t (a • m) p) ∧ (∀ (c : C) m p, op c • t m p = t m (op c • p)) ∧
      (∀ m (b : B) p, t (op b • m) p = t m (b • p)) ∧
      ∀ {X : Type u} [AddCommGroup X] (φ : G.carrier →+ H.carrier →+ X),
        (∀ m (b : B) p, φ (op b • m) p = φ m (b • p)) →
          ∃! F : (((tensorOver 𝒜 ℬ 𝒞 Λ).obj G).obj H).carrier →+ X,
            ∀ m p, F (t m p) = φ m p :=
  ⟨tmulHom, fun a m p => (smul_tensorOver G H a 1 1 m p).1,
    fun c m p => (smul_tensorOver G H 1 1 c m p).2.1,
    fun m b p => (smul_tensorOver G H 1 b 1 m p).2.2,
    fun φ hφ => universal_tensorOver G H φ hφ⟩

/-- The middle algebra is a unit: `B ⊗_B M ≅ M` by multiplication, with the degrees. -/
theorem exists_unit_iso (H : GradedBimodule ℬ 𝒞 ℤ) :
    ∃ e : ((tensorOver ℬ ℬ 𝒞 ℤ).obj (regularBimodule ℬ)).obj H ≅ H,
      ∀ (b : B) (p : H.carrier),
        e.hom.1 (tmulHom (M := (regularBimodule ℬ).carrier) b p) = b • p := by
  let F : BalancedTensorProduct B (regularBimodule ℬ).carrier H.carrier →+ H.carrier :=
    BalancedTensorProduct.lift
      (AddMonoidHom.mk' (fun b : B => DistribSMul.toAddMonoidHom H.carrier b) fun b b' => by
        ext p; exact add_smul b b' p)
      fun m b p => by
        show (m * b) • p = m • b • p
        exact mul_smul m b p
  let G : H.carrier →+ BalancedTensorProduct B (regularBimodule ℬ).carrier H.carrier :=
    tmulHom (A := B) (M := (regularBimodule ℬ).carrier) (1 : B)
  let f : ((tensorOver ℬ ℬ 𝒞 ℤ).obj (regularBimodule ℬ)).obj H ⟶ H :=
    ⟨F,
      fun a => DFunLike.congr_fun (f := F.comp (leftAct (regularBimodule ℬ) H a))
        (g := (DistribSMul.toAddMonoidHom H.carrier a).comp F) (balanced_ext fun m p => by
          show (a * m : B) • p = a • (m : B) • p
          exact mul_smul a (m : B) p),
      fun c => DFunLike.congr_fun (f := F.comp (rightAct c))
        (g := (DistribSMul.toAddMonoidHom H.carrier c).comp F) (balanced_ext fun m p => by
          show (m : B) • c • p = c • (m : B) • p
          exact smul_comm _ _ _),
      fun z x hx =>
        (AddSubgroup.closure_le (K := (H.deg z).comap F)).2 (by
          rintro _ ⟨c, d, m, hm, p, hp, rfl, rfl⟩
          exact H.smul_mem ((Submodule.mem_toAddSubgroup _).1 hm) hp) hx⟩
  have h1 : ∀ (m : B) (p : H.carrier),
      G ((m : B) • p) = tmulHom (A := B) (M := (regularBimodule ℬ).carrier) m p := fun m p => by
    show tmulHom (A := B) (M := (regularBimodule ℬ).carrier) (1 : B) (m • p) = _
    rw [← tmulHom_smul]
    show tmulHom (A := B) (M := (regularBimodule ℬ).carrier) (1 * m) p = _
    rw [one_mul]
  let g : H ⟶ ((tensorOver ℬ ℬ 𝒞 ℤ).obj (regularBimodule ℬ)).obj H :=
    ⟨G,
      fun a x => (h1 a x).trans (congrArg (fun m : B =>
        tmulHom (A := B) (M := (regularBimodule ℬ).carrier) m x) (mul_one a).symm),
      fun c x => rfl,
      fun z x hx => AddSubgroup.subset_closure
        ⟨0, z, (1 : B), SetLike.GradedOne.one_mem (A := ℬ), x, hx, zero_add z, rfl⟩⟩
  exact ⟨⟨f, g, tensorOverObj_hom_ext h1, hom_ext fun p => one_smul B p⟩, fun b p => rfl⟩

/-- In the square over itself of the polynomials in a variable of degree `2`, the variable moves
across the tensor sign, and it gives a nonzero element of degree `2`. -/
theorem tensorOver_polynomial :
    let P₂ : ℤ → Submodule ℚ (AddMonoidAlgebra ℚ ℕ) := gradeBy ℚ (multiplesHom ℤ (2 : ℤ))
    let T := ((tensorOver P₂ P₂ P₂ ℤ).obj (regularBimodule P₂)).obj (regularBimodule P₂)
    let t : AddMonoidAlgebra ℚ ℕ → AddMonoidAlgebra ℚ ℕ → T.carrier := fun f g =>
      tmulHom (M := (regularBimodule P₂).carrier) (P := (regularBimodule P₂).carrier) f g
    let X : AddMonoidAlgebra ℚ ℕ := single 1 1
    t X 1 = t 1 X ∧ t X 1 ≠ 0 ∧ t X X ≠ t X 1 ∧ t X 1 ∈ T.deg 2 := by
  intro P₂ T t X
  obtain ⟨e, he⟩ := exists_unit_iso (regularBimodule P₂)
  have hX : X ≠ 0 := by simp [X]
  have hval : ∀ f g, e.hom.1 (t f g) = f * g := fun f g => he f g
  refine ⟨?_, fun h => ?_, fun h => ?_, ?_⟩
  · have h := (smul_tensorOver (regularBimodule P₂) (regularBimodule P₂) 1 X 1 1 1).2.2
    simpa [t] using h
  · have h2 := congrArg e.hom.1 h
    rw [hval, map_zero, mul_one] at h2
    exact hX h2
  · have h2 := congrArg e.hom.1 h
    rw [hval, hval, mul_one] at h2
    simp [X, single_mul_single] at h2
    rw [AddMonoidAlgebra.single_inj] at h2
    simp at h2
  · have h := tmul_mem_tensorOver (regularBimodule P₂) (regularBimodule P₂)
      (a := 2) (b := 0) (m := X) (p := (1 : AddMonoidAlgebra ℚ ℕ))
      (by simpa using single_mem_gradeBy (multiplesHom ℤ (2 : ℤ)) 1 (1 : ℚ))
      (SetLike.GradedOne.one_mem (A := P₂))
    exact h

/-- Shifting the first factor shifts the tensor product. -/
theorem deg_tensorOver_shift (G : GradedBimodule 𝒜 ℬ Λ) (H : GradedBimodule ℬ 𝒞 Λ) (a b z : Λ)
    {m : G.carrier} {p : H.carrier} (hm : m ∈ G.deg z) (hp : p ∈ H.deg b) :
    tmulHom (M := (G.shift a).carrier) m p ∈
      (((tensorOver 𝒜 ℬ 𝒞 Λ).obj (G.shift a)).obj H).deg (z + b + a) := by
  have := tmul_mem_tensorOver (G.shift a) H (mem_shift G hm) hp
  rwa [add_right_comm] at this

/-- The differential of the tensor product of complexes on the summand `(p, q)`, for the
inclusions of the chosen coproduct. -/
theorem ι_tensorComplex_d (K : CochainComplex (GradedBimodule 𝒜 ℬ Λ) ℤ)
    (L : CochainComplex (GradedBimodule ℬ 𝒞 Λ) ℤ) (p q n : ℤ) (h : p + q = n) :
    HomologicalComplex.ιMapBifunctor K L (tensorOver 𝒜 ℬ 𝒞 Λ) (ComplexShape.up ℤ) p q n h ≫
        (tensorComplex K L).d n (n + 1) =
      ((tensorOver 𝒜 ℬ 𝒞 Λ).map (K.d p (p + 1))).app (L.X q) ≫
          HomologicalComplex.ιMapBifunctor K L _ (ComplexShape.up ℤ) (p + 1) q (n + 1)
            (show p + 1 + q = n + 1 by omega) +
        ((p.negOnePow : ℤˣ) : ℤ) •
          (((tensorOver 𝒜 ℬ 𝒞 Λ).obj (K.X p)).map (L.d q (q + 1)) ≫
            HomologicalComplex.ιMapBifunctor K L _ (ComplexShape.up ℤ) p (q + 1) (n + 1)
              (show p + (q + 1) = n + 1 by omega)) := by
  show _ ≫ (HomologicalComplex.mapBifunctor K L _ _).d n (n + 1) = _
  rw [HomologicalComplex.mapBifunctor.d_eq, Preadditive.comp_add,
    HomologicalComplex.mapBifunctor.ι_D₁, HomologicalComplex.mapBifunctor.ι_D₂,
    HomologicalComplex.mapBifunctor.d₁_eq K L _ (ComplexShape.up ℤ) (i₁ := p) (i₁' := p + 1)
      (by simp) q (n + 1) (by simp; omega),
    HomologicalComplex.mapBifunctor.d₂_eq K L _ (ComplexShape.up ℤ) p (i₂ := q) (i₂' := q + 1)
      (by simp) (n + 1) (by simp; omega)]
  simp [Units.smul_def]

/-- The tensor product of complexes is the direct sum of the `Kᵖ ⊗ Lq`, with differential
`d ⊗ 1 + (-1)ᵖ (1 ⊗ d)` on the summand `(p, q)`. -/
theorem tensorComplex_spec (K : CochainComplex (GradedBimodule 𝒜 ℬ Λ) ℤ)
    (L : CochainComplex (GradedBimodule ℬ 𝒞 Λ) ℤ) :
    ∃ ι : ∀ p q n : ℤ, p + q = n →
        (((tensorOver 𝒜 ℬ 𝒞 Λ).obj (K.X p)).obj (L.X q) ⟶ (tensorComplex K L).X n),
      (∀ (n : ℤ) (Y : GradedBimodule 𝒜 𝒞 Λ)
        (f : ∀ p q, p + q = n → (((tensorOver 𝒜 ℬ 𝒞 Λ).obj (K.X p)).obj (L.X q) ⟶ Y)),
        ∃! g : (tensorComplex K L).X n ⟶ Y, ∀ p q h, ι p q n h ≫ g = f p q h) ∧
      ∀ (p q n : ℤ) (h : p + q = n), ι p q n h ≫ (tensorComplex K L).d n (n + 1) =
        ((tensorOver 𝒜 ℬ 𝒞 Λ).map (K.d p (p + 1))).app (L.X q) ≫
            ι (p + 1) q (n + 1) (by omega) +
          ((p.negOnePow : ℤˣ) : ℤ) •
            (((tensorOver 𝒜 ℬ 𝒞 Λ).obj (K.X p)).map (L.d q (q + 1)) ≫
              ι p (q + 1) (n + 1) (by omega)) := by
  refine ⟨fun p q n h => HomologicalComplex.ιMapBifunctor K L _ (ComplexShape.up ℤ) p q n h,
    fun n Y f => ⟨HomologicalComplex.mapBifunctorDesc (fun p q h => f p q h),
      fun p q h => HomologicalComplex.ι_mapBifunctorDesc _ p q h,
      fun g hg => HomologicalComplex.mapBifunctor.hom_ext fun p q h => by
        rw [HomologicalComplex.ι_mapBifunctorDesc]; exact hg p q h⟩,
    fun p q n h => ι_tensorComplex_d K L p q n h⟩

/-- The complex whose only differential is an endomorphism `f` from degree `0` to degree `1`. -/
noncomputable abbrev arrowComplex {A B : Type u} [Ring A] [Algebra k A] [Ring B] [Algebra k B]
    {𝒜 : ℤ → Submodule k A} {ℬ : ℤ → Submodule k B} (G : GradedBimodule 𝒜 ℬ Λ) (f : G ⟶ G) :
    CochainComplex (GradedBimodule 𝒜 ℬ Λ) ℤ where
  X _ := G
  d i j := if i = 0 ∧ j = 1 then f else 0
  shape i j hij := if_neg fun h => hij (by simp [h.1, h.2])
  d_comp_d' i j l _ _ := by
    by_cases h : i = 0 ∧ j = 1
    · rw [if_neg (fun h' : j = 0 ∧ l = 1 => by omega)]; simp
    · rw [if_neg h]; simp

/-- The square of an arrow with itself anticommutes: the first differential meets both summands
with the sign one, the second one the summand `(1, 0)` with the sign minus one. -/
theorem tensorComplex_square (G : GradedBimodule ℬ ℬ Λ) :
    let K := arrowComplex G (𝟙 G)
    let ι := fun p q n (h : p + q = n) =>
      HomologicalComplex.ιMapBifunctor K K (tensorOver ℬ ℬ ℬ Λ) (ComplexShape.up ℤ) p q n h
    ι 0 0 0 rfl ≫ (tensorComplex K K).d 0 1 = ι 1 0 1 rfl + ι 0 1 1 rfl ∧
      ι 0 1 1 rfl ≫ (tensorComplex K K).d 1 2 = ι 1 1 2 rfl ∧
      ι 1 0 1 rfl ≫ (tensorComplex K K).d 1 2 = -ι 1 1 2 rfl ∧
      ∃ r : (tensorComplex K K).X 2 ⟶ ((tensorOver ℬ ℬ ℬ Λ).obj G).obj G,
        ι 1 1 2 rfl ≫ r = 𝟙 _ := by
  intro K ι
  refine ⟨?_, ?_, ?_, HomologicalComplex.mapBifunctorDesc fun p q _ =>
    if p = 1 ∧ q = 1 then 𝟙 (((tensorOver ℬ ℬ ℬ Λ).obj G).obj G) else 0, ?_⟩
  · refine (ι_tensorComplex_d K K 0 0 0 rfl).trans ?_
    simp [K, ι]
    rfl
  · refine (ι_tensorComplex_d K K 0 1 1 rfl).trans ?_
    simp [K, ι]
    rfl
  · refine (ι_tensorComplex_d K K 1 0 1 rfl).trans ?_
    simp [K, ι]
    rfl
  · exact (HomologicalComplex.ι_mapBifunctorDesc _ 1 1 rfl).trans (if_pos ⟨rfl, rfl⟩)

end RightGradedModuleCat.GradedBimodule.Sanity
