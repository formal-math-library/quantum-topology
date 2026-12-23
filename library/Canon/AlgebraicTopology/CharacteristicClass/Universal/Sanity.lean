import Canon.AlgebraicTopology.CharacteristicClass.Universal
import Canon.Lemmas.Geometry.OrientedGrassmannianOut
import Canon.Lemmas.Geometry.OrientedGrassmannianFibre
import Canon.Geometry.Manifold.Instances.Grassmannian.StableTopology.DirectLimit

section

open CategoryTheory Opposite Bundle TopPair Module
open scoped Manifold ContDiff

namespace Bundle.CharacteristicClass

variable {𝕜 : Type} [RCLike 𝕜] {k : CohomologyTheory.{0}} {n : ℕ} {q : ℤ}

/-- Equivalent bundles over the same base (a bundle map over `id_B`) have the same class.
Catalogue: ht-def-characteristic-class-2. -/
theorem toFun_eq_of_baseMap_eq_id (c : CharacteristicClass 𝕜 k n q) {B : Type}
    [TopologicalSpace B] (E₁ E₂ : B → Type) [∀ b, AddCommMonoid (E₁ b)] [∀ b, Module 𝕜 (E₁ b)]
    [TopologicalSpace (TotalSpace (EuclideanSpace 𝕜 (Fin n)) E₁)] [∀ b, TopologicalSpace (E₁ b)]
    [FiberBundle (EuclideanSpace 𝕜 (Fin n)) E₁] [VectorBundle 𝕜 (EuclideanSpace 𝕜 (Fin n)) E₁]
    [∀ b, AddCommMonoid (E₂ b)] [∀ b, Module 𝕜 (E₂ b)]
    [TopologicalSpace (TotalSpace (EuclideanSpace 𝕜 (Fin n)) E₂)] [∀ b, TopologicalSpace (E₂ b)]
    [FiberBundle (EuclideanSpace 𝕜 (Fin n)) E₂] [VectorBundle 𝕜 (EuclideanSpace 𝕜 (Fin n)) E₂]
    (g : BundleMap 𝕜 (EuclideanSpace 𝕜 (Fin n)) E₁ (EuclideanSpace 𝕜 (Fin n)) E₂)
    (hg : g.baseMap = id) : c.toFun E₁ = c.toFun E₂ := by
  obtain ⟨f, e, hcont⟩ := g
  subst hg
  have h : ((incl.op ⋙ k.A q).map (𝟙 (TopCat.of B)).op).hom (c.toFun E₂) = c.toFun E₁ :=
    c.map_bundleMap E₁ E₂ ⟨id, e, hcont⟩ continuous_id
  rw [CategoryTheory.op_id, CategoryTheory.Functor.map_id] at h
  simpa using h.symm

/-- The bundle map `B × F → pt × F` of product bundles, the identity on each fibre. -/
def trivialToPoint (B : Type) [TopologicalSpace B] (F : Type) [NormedAddCommGroup F]
    [NormedSpace 𝕜 F] : BundleMap 𝕜 F (Trivial B F) F (Trivial PUnit F) where
  baseMap _ := PUnit.unit
  fiberEquiv _ := LinearEquiv.refl 𝕜 F
  continuous_toFun := by
    have : Continuous fun x : TotalSpace F (Trivial B F) =>
        (Trivial.homeomorphProd PUnit F).symm (PUnit.unit, x.snd) :=
      (Trivial.homeomorphProd PUnit F).symm.continuous.comp
        (continuous_const.prodMk (Trivial.homeomorphProd B F).continuous.snd)
    exact this

/-- The class of the product bundle `B × 𝕜ⁿ` is pulled back from the point along `B → pt`.
Catalogue: ht-def-characteristic-class-2. -/
theorem toFun_trivial_eq_map_const (c : CharacteristicClass 𝕜 k n q) (B : Type)
    [TopologicalSpace B] :
    c.toFun (Trivial B (EuclideanSpace 𝕜 (Fin n))) =
      ((incl.op ⋙ k.A q).map (TopCat.ofHom (ContinuousMap.const B PUnit.unit)).op).hom
        (c.toFun (Trivial PUnit (EuclideanSpace 𝕜 (Fin n)))) :=
  (c.map_bundleMap _ _ (trivialToPoint B _) continuous_const).symm

/-- The zero class `c(ξ) = 0 ∈ k^q(B)`, a characteristic class in every theory. -/
noncomputable def zero (𝕜 : Type) [RCLike 𝕜] (k : CohomologyTheory.{0}) (n : ℕ) (q : ℤ) :
    CharacteristicClass 𝕜 k n q where
  toFun _ := 0
  map_bundleMap _ _ _ _ := by intros; exact map_zero _

/-- The constant zero functor on pairs. -/
abbrev zeroFunctor : TopPairᵒᵖ ⥤ AddCommGrpCat.{0} :=
  (Functor.const TopPairᵒᵖ).obj (AddCommGrpCat.of PUnit)

instance zeroFunctor_subsingleton (P : TopPairᵒᵖ) : Subsingleton (zeroFunctor.obj P) :=
  (inferInstance : Subsingleton PUnit)

/-- The zero cohomology theory, every `Aⁿ(X, Y)` a point (helper for the degenerate witness). -/
def zeroTheory : CohomologyTheory.{0} where
  A _ := zeroFunctor
  δ _ := { app := fun _ => 0, naturality := fun _ _ _ => by ext; exact Subsingleton.elim _ _ }
  homotopy _ _ _ _ _ _ := rfl
  exact_left _ _ _ := ⟨fun _ => ⟨0, Subsingleton.elim _ _⟩, fun _ => Subsingleton.elim _ _⟩
  exact_mid _ _ _ := ⟨fun _ => ⟨0, Subsingleton.elim _ _⟩, fun _ => Subsingleton.elim _ _⟩
  exact_right _ _ _ := ⟨fun _ => ⟨0, Subsingleton.elim _ _⟩, fun _ => Subsingleton.elim _ _⟩
  weakEquiv _ _ _ _ _ := by dsimp; infer_instance
  excision _ _ _ _ _ := by dsimp; infer_instance
  additive _ _ _ := ⟨fun _ _ _ => Subsingleton.elim _ _,
    fun _ => ⟨PUnit.unit, funext fun _ => Subsingleton.elim _ _⟩⟩

/-- Degenerate witness: the zero class of degree `0` for real `0`-plane bundles in the zero
theory. It shows the fields are jointly satisfiable and is not a model: every class is `0`. -/
noncomputable def degenerate : CharacteristicClass ℝ zeroTheory 0 0 := zero ℝ zeroTheory 0 0

end Bundle.CharacteristicClass

/-- Coordinate `2j` of `realify z ∈ ℝ^∞` is `Re z_j`.
Catalogue: ht-con-bu-n-bso-n-and-the-universal-complex-and-oriented-bundles. -/
theorem ComplexInfinity.realify_apply_two_mul (z : ℕ →₀ ℂ) (j : ℕ) :
    ComplexInfinity.realify z (2 * j) = (z j).re := by
  have h : ComplexInfinity.realify z (2 * j) =
      Complex.basisOneI.repr (z (2 * j / 2)) (Fin.ofNat 2 (2 * j)) := rfl
  rw [h, Nat.mul_div_cancel_left j two_pos,
    show Fin.ofNat 2 (2 * j) = 0 from Fin.ext (by simp)]
  simp

/-- Coordinate `2j + 1` of `realify z ∈ ℝ^∞` is `Im z_j` (not `-Im z_j`).
Catalogue: ht-con-bu-n-bso-n-and-the-universal-complex-and-oriented-bundles. -/
theorem ComplexInfinity.realify_apply_two_mul_add_one (z : ℕ →₀ ℂ) (j : ℕ) :
    ComplexInfinity.realify z (2 * j + 1) = (z j).im := by
  have h : ComplexInfinity.realify z (2 * j + 1) =
      Complex.basisOneI.repr (z ((2 * j + 1) / 2)) (Fin.ofNat 2 (2 * j + 1)) := rfl
  rw [h, show (2 * j + 1) / 2 = j by omega,
    show Fin.ofNat 2 (2 * j + 1) = 1 from Fin.ext (by simp)]
  simp

/-- The canonical orientation of the zero plane, the fibre of `γ̃₀`, is the positive one.
Catalogue: ht-con-bu-n-bso-n-and-the-universal-complex-and-oriented-bundles. -/
theorem BSO.orientation_zero (P : BSO 0) : BSO.orientation P = positiveOrientation := by
  unfold BSO.orientation
  exact Module.Basis.orientation_isEmpty _

/-- Over the oriented plane `[v]` of a frame `v`, the fibre of `γ̃_n` is oriented by the basis `v`
itself: the orientation is that of every frame of the class, not only of a chosen one. -/
theorem BSO.orientation_mk {n : ℕ} (v : StiefelManifold ℝ RealInfinity n) :
    BSO.orientation (Quot.mk _ v : BSO n) =
      ((Basis.span v.2).map
        (LinearEquiv.ofEq _ (BSO.toBO n (Quot.mk _ v : BSO n)).1 rfl)).orientation :=
  OrientedGrassmannian.orientation_span_out_eq v _
    (congrArg (BSO.toBO n) (Quot.out_eq (Quot.mk _ v : BSO n))) rfl

/-- `BU(0) = G₀(ℂ^∞)` is a single point, the zero plane.
Catalogue: ht-con-bu-n-bso-n-and-the-universal-complex-and-oriented-bundles. -/
theorem BU.subsingleton_zero : Subsingleton (BU 0) :=
  ⟨fun W W' => Subtype.ext <| (Submodule.rank_eq_zero.1 (W.2.trans Nat.cast_zero)).trans
    (Submodule.rank_eq_zero.1 (W'.2.trans Nat.cast_zero)).symm⟩

/-- Every `n`-plane in `ℝ^∞` admits an orientation: `π_n : BSO(n) → BO(n)` is surjective.
Catalogue: ht-con-the-2-fold-cover-n-bso-n-bo-n-and-mod-2-stiefel-whitney-clas. -/
theorem BSO.toBO_surjective (n : ℕ) : Function.Surjective (BSO.toBO n) := by
  intro X
  have := FiniteDimensional.of_rank_eq_nat X.2
  let b := Module.finBasisOfFinrankEq ℝ X.1 (Module.finrank_eq_of_rank_eq X.2)
  refine ⟨Quot.mk _ ⟨⇑X.1.subtype ∘ ⇑b,
    b.linearIndependent.map' X.1.subtype (Submodule.ker_subtype _)⟩, Subtype.ext ?_⟩
  change Submodule.span ℝ (Set.range (⇑X.1.subtype ∘ ⇑b)) = X.1
  rw [Set.range_comp, ← Submodule.map_span, b.span_eq, Submodule.map_subtype_top]

/-- The 1-frame `(s e₀)` in `ℝ^∞`, `s ≠ 0`.
Catalogue: ht-con-the-2-fold-cover-n-bso-n-bo-n-and-mod-2-stiefel-whitney-clas. -/
noncomputable def BSO.lineFrame (s : ℝ) (hs : s ≠ 0) : StiefelManifold ℝ RealInfinity 1 :=
  ⟨![(Finsupp.single 0 s : ℕ →₀ ℝ)], linearIndependent_unique_iff.2 (by
    change (Finsupp.single 0 s : ℕ →₀ ℝ) ≠ 0
    exact Finsupp.single_ne_zero.2 hs)⟩

/-- The sign of coordinate `0` of an oriented line's frame, well defined on `BSO(1)`.
Catalogue: ht-con-the-2-fold-cover-n-bso-n-bo-n-and-mod-2-stiefel-whitney-clas. -/
noncomputable def BSO.frameSign : BSO 1 → SignType :=
  Quot.lift (fun v : StiefelManifold ℝ RealInfinity 1 => SignType.sign ((v.1 0 : ℕ →₀ ℝ) 0)) (by
    rintro v w ⟨-, g, hg, hw⟩
    have h0 := hw 0
    rw [Matrix.det_unique] at hg
    have hg' : 0 < g 0 0 := hg
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton] at h0
    simp only [h0]
    change SignType.sign ((v.1 0 : ℕ →₀ ℝ) 0) = SignType.sign (g 0 0 * (v.1 0 : ℕ →₀ ℝ) 0)
    rw [sign_mul, sign_pos hg', one_mul])

/-- `π_1 : BSO(1) → BO(1)` is not injective: `(e₀)` and `(-e₀)` span one line with opposite
orientations, so `π_n` is not a bijection.
Catalogue: ht-con-the-2-fold-cover-n-bso-n-bo-n-and-mod-2-stiefel-whitney-clas. -/
theorem BSO.toBO_one_not_injective : ¬ Function.Injective (BSO.toBO 1) := by
  intro h
  have hspan : BSO.toBO 1 (Quot.mk _ (BSO.lineFrame 1 one_ne_zero)) =
      BSO.toBO 1 (Quot.mk _ (BSO.lineFrame (-1) (by norm_num))) := by
    refine Subtype.ext ?_
    change Submodule.span ℝ (Set.range ![(Finsupp.single 0 (1 : ℝ) : ℕ →₀ ℝ)]) =
      Submodule.span ℝ (Set.range ![(Finsupp.single 0 (-1 : ℝ) : ℕ →₀ ℝ)])
    rw [Matrix.range_cons, Matrix.range_cons, Matrix.range_empty, Set.union_empty,
      Set.union_empty, Finsupp.single_neg, ← Set.neg_singleton, Submodule.span_neg]
  have := congrArg BSO.frameSign (h hspan)
  change SignType.sign ((Finsupp.single 0 (1 : ℝ) : ℕ →₀ ℝ) 0) =
    SignType.sign ((Finsupp.single 0 (-1 : ℝ) : ℕ →₀ ℝ) 0) at this
  have h2 : SignType.sign (-1 : ℝ) = -1 := sign_neg (by norm_num)
  rw [Finsupp.single_eq_same, Finsupp.single_eq_same, sign_one, h2] at this
  exact absurd this (by decide)

/-- The real `2n`-plane underlying `r(W)` is `W` itself, `realify(W) ⊂ ℝ^∞`.
Catalogue: ht-con-realification-r-bu-n-bso-2n-and-complexification-c-bo-n-bu-n. -/
theorem BU.toBO_realification {n : ℕ} (W : BU n) :
    (BSO.toBO (2 * n) (BU.realification W)).1 =
      Submodule.map (ComplexInfinity.realify.toLinearMap ∘ₗ W.1.subtype.restrictScalars ℝ) ⊤ := by
  have := FiniteDimensional.of_rank_eq_nat W.2
  set b := Module.finBasisOfFinrankEq ℂ W.1 (Module.finrank_eq_of_rank_eq W.2)
  set σ : Fin (2 * n) → Fin 2 × Fin n :=
    fun j => (((finCongr (Nat.mul_comm 2 n)).trans finProdFinEquiv.symm) j).swap
  set f : W.1 →ₗ[ℝ] RealInfinity :=
    ComplexInfinity.realify.toLinearMap ∘ₗ W.1.subtype.restrictScalars ℝ
  have hB : ⇑(Complex.basisOneI.smulTower b) = fun p => Complex.basisOneI p.1 • b p.2 :=
    funext (Module.Basis.smulTower_apply _ _)
  have key : Set.range ((fun p : Fin 2 × Fin n => Complex.basisOneI p.1 • b p.2) ∘ σ) =
      Set.range (fun p : Fin 2 × Fin n => Complex.basisOneI p.1 • b p.2) := by
    rw [← hB]; exact (Prod.swap_surjective.comp (Equiv.surjective _)).range_comp _
  change Submodule.span ℝ (Set.range (f ∘ (fun p : Fin 2 × Fin n => Complex.basisOneI p.1 • b p.2)
    ∘ σ)) = _
  rw [Set.range_comp, key, ← hB, ← Submodule.map_span, Module.Basis.span_eq]

/-- The complexification `c(X)` contains the real plane `X ⊂ ℝ^∞ ⊂ ℂ^∞`.
Catalogue: ht-con-realification-r-bu-n-bso-2n-and-complexification-c-bo-n-bu-n. -/
theorem Grassmannian.map_le_complexification {n : ℕ} (X : Grassmannian ℝ RealInfinity n) :
    X.1.map (Finsupp.mapRange.linearMap Complex.ofRealAm.toLinearMap :
      (ℕ →₀ ℝ) →ₗ[ℝ] ℕ →₀ ℂ) ≤ (Grassmannian.complexification X).1.restrictScalars ℝ := by
  have := FiniteDimensional.of_rank_eq_nat X.2
  set b := Module.finBasisOfFinrankEq ℝ X.1 (Module.finrank_eq_of_rank_eq X.2)
  set ι : (ℕ →₀ ℝ) →ₗ[ℝ] ℕ →₀ ℂ := Finsupp.mapRange.linearMap Complex.ofRealAm.toLinearMap
  have hX : Submodule.span ℝ (Set.range (⇑X.1.subtype ∘ ⇑b)) = X.1 := by
    rw [Set.range_comp, ← Submodule.map_span, b.span_eq, Submodule.map_subtype_top]
  change X.1.map ι ≤ (Submodule.span ℂ (Set.range (⇑ι ∘ (⇑X.1.subtype ∘ ⇑b)))).restrictScalars ℝ
  refine Submodule.map_le_iff_le_comap.2 (le_trans (le_of_eq hX.symm) (Submodule.span_le.2 ?_))
  rintro _ ⟨j, rfl⟩
  exact Submodule.subset_span ⟨j, rfl⟩

/-- The complex line `ℂ e₀ ⊂ ℂ^∞`, a point of `BU(1)`.
Catalogue: ht-con-realification-r-bu-n-bso-2n-and-complexification-c-bo-n-bu-n. -/
noncomputable def BU.lineZero : BU 1 :=
  ⟨Submodule.span ℂ {show ComplexInfinity from Finsupp.single 0 1}, by
    rw [← Module.finrank_eq_rank, finrank_span_singleton
      (show (show ComplexInfinity from Finsupp.single 0 1) ≠ 0 from
        Finsupp.single_ne_zero.2 one_ne_zero), Nat.cast_one]⟩

/-- The real 2-frame `(e₀, e₁)` in `ℝ^∞`.
Catalogue: ht-con-realification-r-bu-n-bso-2n-and-complexification-c-bo-n-bu-n. -/
noncomputable def BSO.frameZeroOne : StiefelManifold ℝ RealInfinity 2 :=
  ⟨![(Finsupp.single 0 1 : ℕ →₀ ℝ), (Finsupp.single 1 1 : ℕ →₀ ℝ)], by
    refine linearIndependent_fin2.2 ⟨Finsupp.single_ne_zero.2 one_ne_zero, fun a h => ?_⟩
    have h0 : a * (Finsupp.single 1 1 : ℕ →₀ ℝ) 0 = (Finsupp.single 0 1 : ℕ →₀ ℝ) 0 :=
      congrArg (fun x : ℕ →₀ ℝ => x 0) h
    rw [Finsupp.single_apply, Finsupp.single_apply, if_neg one_ne_zero, if_pos rfl, mul_zero] at h0
    exact zero_ne_one h0⟩

/-- `realify (μ e₀) = (Re μ) e₀ + (Im μ) e₁`.
Catalogue: ht-con-realification-r-bu-n-bso-2n-and-complexification-c-bo-n-bu-n. -/
theorem ComplexInfinity.realify_single_zero (μ : ℂ) :
    ComplexInfinity.realify (Finsupp.single 0 μ) =
      (Finsupp.single 0 μ.re + Finsupp.single 1 μ.im : ℕ →₀ ℝ) := by
  refine Finsupp.ext fun k => ?_
  obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' k
  · refine (ComplexInfinity.realify_apply_two_mul (Finsupp.single 0 μ) j).trans ?_
    rcases j with _ | j
    · simp only [Finsupp.single_eq_same, mul_zero, Finsupp.coe_add, Pi.add_apply, ne_eq,
        zero_ne_one, not_false_eq_true, Finsupp.single_eq_of_ne, add_zero]
    · simp only [ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false, not_false_eq_true,
        Finsupp.single_eq_of_ne, Complex.zero_re, Finsupp.coe_add, Pi.add_apply, mul_eq_zero,
        OfNat.ofNat_ne_zero, or_self, mul_eq_one, OfNat.ofNat_ne_one, Nat.add_eq_right, false_and,
        add_zero]
  · refine (ComplexInfinity.realify_apply_two_mul_add_one (Finsupp.single 0 μ) j).trans ?_
    rcases j with _ | j
    · simp only [Finsupp.single_eq_same, mul_zero, zero_add, Finsupp.coe_add, Pi.add_apply, ne_eq,
        one_ne_zero, not_false_eq_true, Finsupp.single_eq_of_ne]
    · simp only [ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false, not_false_eq_true,
        Finsupp.single_eq_of_ne, Complex.zero_im, Finsupp.coe_add, Pi.add_apply, mul_eq_zero,
        OfNat.ofNat_ne_zero, or_self, and_self, Nat.add_eq_right, add_zero]

/-- For any complex basis `(b₀)` of `ℂ e₀`, the frame `(b₀, i b₀)` realified is positively related
to `(e₀, e₁)`.
Catalogue: ht-con-realification-r-bu-n-bso-2n-and-complexification-c-bo-n-bu-n. -/
theorem BU.realification_lineZero_aux (b : Module.Basis (Fin 1) ℂ BU.lineZero.1)
    (hv : LinearIndependent ℝ fun j : Fin (2 * 1) =>
      (ComplexInfinity.realify.toLinearMap ∘ₗ BU.lineZero.1.subtype.restrictScalars ℝ)
        (Complex.basisOneI (((finCongr (Nat.mul_comm 2 1)).trans finProdFinEquiv.symm) j).2 •
          b (((finCongr (Nat.mul_comm 2 1)).trans finProdFinEquiv.symm) j).1)) :
    (Quot.mk _ ⟨_, hv⟩ : BSO (2 * 1)) = (Quot.mk _ BSO.frameZeroOne : BSO 2) := by
  obtain ⟨μ, hμ⟩ := Submodule.mem_span_singleton.1 (b 0).2
  have hμ0 : μ ≠ 0 := by
    rintro rfl
    exact b.ne_zero 0 (Subtype.ext (by rw [← hμ, zero_smul]; rfl))
  have hv' (c : ℂ) : (ComplexInfinity.realify.toLinearMap ∘ₗ
      BU.lineZero.1.subtype.restrictScalars ℝ) (c • b 0) =
      (Finsupp.single 0 (c * μ).re + Finsupp.single 1 (c * μ).im : ℕ →₀ ℝ) := by
    rw [← ComplexInfinity.realify_single_zero]
    change ComplexInfinity.realify (c • (b 0 : ComplexInfinity)) = _
    rw [← hμ, smul_smul]
    exact congrArg ComplexInfinity.realify (Finsupp.smul_single_one 0 (c * μ))
  set g : Matrix (Fin 2) (Fin 2) ℝ := !![μ.re, (Complex.I * μ).re; μ.im, (Complex.I * μ).im]
  have hcomb : ∀ j : Fin 2, (⟨_, hv⟩ : StiefelManifold ℝ RealInfinity (2 * 1)).1 j =
      ∑ i, g i j • BSO.frameZeroOne.1 i := by
    intro j
    fin_cases j
    · change (ComplexInfinity.realify.toLinearMap ∘ₗ BU.lineZero.1.subtype.restrictScalars ℝ)
        (Complex.basisOneI 0 • b 0) = _
      rw [Complex.coe_basisOneI, Matrix.cons_val_zero, hv', one_mul]
      simp only [Complex.mul_re, Complex.I_re, zero_mul, Complex.I_im, one_mul, zero_sub,
        Complex.mul_im, zero_add, Fin.zero_eta, Fin.isValue, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_fin_one, BSO.frameZeroOne, Fin.sum_univ_two,
        Matrix.cons_val, Matrix.cons_val_one, g]
      exact (congrArg₂ (· + ·) (Finsupp.smul_single_one 0 μ.re)
        (Finsupp.smul_single_one 1 μ.im)).symm
    · change (ComplexInfinity.realify.toLinearMap ∘ₗ BU.lineZero.1.subtype.restrictScalars ℝ)
        (Complex.basisOneI 1 • b 0) = _
      rw [Complex.coe_basisOneI, Matrix.cons_val_one, hv']
      simp only [Fin.isValue, Matrix.cons_val_fin_one, Complex.mul_re, Complex.I_re, zero_mul,
        Complex.I_im, one_mul, zero_sub, Finsupp.single_neg, Complex.mul_im, zero_add, Fin.mk_one,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_one, BSO.frameZeroOne, Fin.sum_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val, g]
      exact (congrArg₂ (· + ·) ((Finsupp.smul_single_one 0 (-μ.im)).trans
        (Finsupp.single_neg 0 μ.im)) (Finsupp.smul_single_one 1 μ.re)).symm
  refine (Quot.sound ⟨?_, g, ?_, hcomb⟩).symm
  · have hle : (StiefelManifold.span (⟨_, hv⟩ : StiefelManifold ℝ RealInfinity (2 * 1))).1 ≤
        BSO.frameZeroOne.span.1 := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨j, rfl⟩
      rw [hcomb j]
      exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    have := FiniteDimensional.of_rank_eq_nat BSO.frameZeroOne.span.2
    refine Subtype.ext (Submodule.eq_of_le_of_finrank_eq hle ?_).symm
    rw [Module.finrank_eq_of_rank_eq BSO.frameZeroOne.span.2,
      Module.finrank_eq_of_rank_eq
        (StiefelManifold.span (⟨_, hv⟩ : StiefelManifold ℝ RealInfinity (2 * 1))).2]
  · rw [Matrix.det_fin_two_of, Complex.I_mul_re, Complex.I_mul_im]
    have := Complex.normSq_pos.2 hμ0
    rw [Complex.normSq_apply] at this
    linarith

/-- The realification of the complex line `ℂ e₀` is the real plane `⟨e₀, e₁⟩` with the
orientation of the frame `(e₀, e₁) = (e₀, i e₀)`, the complex orientation (not `(e₁, e₀)`).
Catalogue: ht-con-realification-r-bu-n-bso-2n-and-complexification-c-bo-n-bu-n. -/
theorem BU.realification_lineZero :
    BU.realification BU.lineZero = (Quot.mk _ BSO.frameZeroOne : BSO 2) :=
  BU.realification_lineZero_aux _ _

/-- Degenerate case `n = 0`: `r` sends the point `BU(0)` to the zero plane in `BSO(0)`, and `c`
sends the zero plane of `BO(0)` to the zero plane in `BU(0)`.
Catalogue: ht-con-realification-r-bu-n-bso-2n-and-complexification-c-bo-n-bu-n. -/
theorem BU.realification_complexification_zero (W : BU 0) (X : Grassmannian ℝ RealInfinity 0) :
    (BSO.toBO (2 * 0) (BU.realification W)).1 = ⊥ ∧ (Grassmannian.complexification X).1 = ⊥ :=
  ⟨Submodule.rank_eq_zero.1 ((BSO.toBO (2 * 0) (BU.realification W)).2.trans Nat.cast_zero),
    Submodule.rank_eq_zero.1 ((Grassmannian.complexification X).2.trans Nat.cast_zero)⟩

end

section OrientedPlanes

open Module

namespace RealInfinity

/-- The vector `cos (π t) e₀ + sin (π t) e₁` of `ℝ^∞`. -/
noncomputable def halfTurn (t : ℝ) : RealInfinity :=
  RealInfinity.ofEuclidean 2 (WithLp.toLp 2 ![Real.cos (Real.pi * t), Real.sin (Real.pi * t)])

/-- Coordinate `0` of the half-turn vector. -/
theorem halfTurn_apply_zero (t : ℝ) : halfTurn t 0 = Real.cos (Real.pi * t) := by
  refine (RealInfinity.ofEuclidean_apply 2 _ 0).trans ?_
  rw [dif_pos two_pos]
  rfl

/-- Coordinate `1` of the half-turn vector. -/
theorem halfTurn_apply_one (t : ℝ) : halfTurn t 1 = Real.sin (Real.pi * t) := by
  refine (RealInfinity.ofEuclidean_apply 2 _ 1).trans ?_
  rw [dif_pos one_lt_two]
  rfl

/-- The half-turn vector is never zero. -/
theorem halfTurn_ne_zero (t : ℝ) : halfTurn t ≠ 0 := by
  intro h
  have h0 : Real.cos (Real.pi * t) = 0 := by
    rw [← halfTurn_apply_zero, h]; rfl
  have h1 : Real.sin (Real.pi * t) = 0 := by
    rw [← halfTurn_apply_one, h]; rfl
  have := Real.sin_sq_add_cos_sq (Real.pi * t)
  rw [h0, h1] at this
  norm_num at this

/-- The half-turn vector depends continuously on `t`, for the direct limit topology of `ℝ^∞`. -/
theorem continuous_halfTurn : Continuous halfTurn := by
  refine (RealInfinity.continuous_ofEuclidean 2).comp
    ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_))
  fin_cases i
  · exact Real.continuous_cos.comp (continuous_const.mul continuous_id)
  · exact Real.continuous_sin.comp (continuous_const.mul continuous_id)

/-- The 1-frame `(cos (π t) e₀ + sin (π t) e₁)`. -/
noncomputable def halfTurnFrame (t : ℝ) : StiefelManifold ℝ RealInfinity 1 :=
  ⟨fun _ => halfTurn t, linearIndependent_unique_iff.2 (halfTurn_ne_zero t)⟩

/-- Where the sine vanishes the half-turn vector is `± e₀`. -/
theorem halfTurn_eq_single (t c : ℝ) (hc : Real.cos (Real.pi * t) = c)
    (hs : Real.sin (Real.pi * t) = 0) :
    halfTurn t = (Finsupp.single 0 c : ℕ →₀ ℝ) := by
  refine Finsupp.ext fun i => ?_
  obtain rfl | rfl | hi : i = 0 ∨ i = 1 ∨ 2 ≤ i := by omega
  · exact (halfTurn_apply_zero t).trans (hc.trans Finsupp.single_eq_same.symm)
  · refine (halfTurn_apply_one t).trans (hs.trans ?_)
    rw [Finsupp.single_apply, if_neg zero_ne_one]
  · refine (RealInfinity.ofEuclidean_apply 2 _ i).trans ?_
    rw [dif_neg (by omega), Finsupp.single_apply, if_neg (by omega)]

end RealInfinity

namespace BSO

/-- Every oriented plane is the class of a frame. -/
theorem mk_surjective (n : ℕ) :
    Function.Surjective (BSO.mk : StiefelManifold ℝ RealInfinity n → BSO n) :=
  fun P => Quot.exists_rep P

/-- The plane under the class of a frame is the span of the frame. -/
theorem toBO_mk {n : ℕ} (v : StiefelManifold ℝ RealInfinity n) :
    BSO.toBO n (BSO.mk v) = StiefelManifold.span v :=
  rfl

/-- `BSO(0)` is a point: the zero plane has one orientation as an oriented `0`-plane. -/
theorem subsingleton_zero : Subsingleton (BSO 0) := by
  refine ⟨fun P Q => ?_⟩
  obtain ⟨v, rfl⟩ := Quot.exists_rep P
  obtain ⟨w, rfl⟩ := Quot.exists_rep Q
  have hvw : v = w := Subtype.ext (funext fun i => i.elim0)
  rw [hvw]

/-- For `n ≥ 1` the fibre of `π_n : BSO(n) → BO(n)` over every plane has exactly two points: `π_n`
is two-to-one. -/
theorem ncard_toBO_preimage {n : ℕ} (hn : 1 ≤ n) (X : Grassmannian ℝ RealInfinity n) :
    (BSO.toBO n ⁻¹' {X}).ncard = 2 := by
  obtain ⟨P, Q, hPQ, h⟩ := OrientedGrassmannian.exists_proj_preimage_eq_pair hn X
  exact Set.ncard_eq_two.2 ⟨P, Q, hPQ, h⟩

/-- Two oriented planes over the same plane are equal if and only if they give it the same
orientation: a point of `BSO(n)` is a plane together with an orientation of it. -/
theorem eq_iff_map_orientation_eq {n : ℕ} (P Q : BSO n) (h : BSO.toBO n P = BSO.toBO n Q) :
    P = Q ↔ Orientation.map (Fin n) (LinearEquiv.ofEq (BSO.toBO n P).1 (BSO.toBO n Q).1
      (congrArg Subtype.val h)) (BSO.orientation P) = BSO.orientation Q := by
  constructor
  · rintro rfl
    rw [LinearEquiv.ofEq_rfl, Orientation.map_refl]
    rfl
  · intro ho
    have hP : StiefelManifold.span P.out = BSO.toBO n Q :=
      (congrArg (BSO.toBO n) (Quot.out_eq P)).trans h
    have hQ : StiefelManifold.span Q.out = BSO.toBO n Q := congrArg (BSO.toBO n) (Quot.out_eq Q)
    have key := OrientedGrassmannian.mk_eq_of_orientation_span_eq (BSO.toBO n Q) hP hQ (by
      unfold BSO.orientation at ho
      rw [← Module.Basis.orientation_map] at ho
      exact ho)
    rw [Quot.out_eq, Quot.out_eq] at key
    exact key

/-- The two oriented planes over one plane carry opposite orientations of it. -/
theorem map_orientation_eq_neg_of_ne {n : ℕ} (P Q : BSO n) (h : BSO.toBO n P = BSO.toBO n Q)
    (hPQ : P ≠ Q) :
    Orientation.map (Fin n) (LinearEquiv.ofEq (BSO.toBO n P).1 (BSO.toBO n Q).1
      (congrArg Subtype.val h)) (BSO.orientation P) = -BSO.orientation Q := by
  have := FiniteDimensional.of_rank_eq_nat (BSO.toBO n Q).2
  refine (Orientation.eq_or_eq_neg (M := (BSO.toBO n Q).1) _ _ ?_).resolve_left fun he =>
    hPQ ((eq_iff_map_orientation_eq P Q h).2 he)
  rw [Fintype.card_fin, Module.finrank_eq_of_rank_eq (BSO.toBO n Q).2]

/-- The frames `(e₀)` and `(-e₀)` span the same line of `ℝ^∞`. -/
theorem toBO_mk_lineFrame_neg_one :
    BSO.toBO 1 (BSO.mk (BSO.lineFrame 1 one_ne_zero)) =
      BSO.toBO 1 (BSO.mk (BSO.lineFrame (-1) (neg_ne_zero.2 one_ne_zero))) := by
  refine Subtype.ext ?_
  change Submodule.span ℝ (Set.range ![(Finsupp.single 0 (1 : ℝ) : ℕ →₀ ℝ)]) =
    Submodule.span ℝ (Set.range ![(Finsupp.single 0 (-1 : ℝ) : ℕ →₀ ℝ)])
  rw [Matrix.range_cons, Matrix.range_cons, Matrix.range_empty, Set.union_empty,
    Set.union_empty, Finsupp.single_neg, ← Set.neg_singleton, Submodule.span_neg]

/-- The oriented lines `[e₀]` and `[-e₀]` are two different points of `BSO(1)`: a change of frame
of negative determinant changes the oriented plane. -/
theorem mk_lineFrame_one_ne_neg_one :
    BSO.mk (BSO.lineFrame 1 one_ne_zero) ≠
      BSO.mk (BSO.lineFrame (-1) (neg_ne_zero.2 one_ne_zero)) := by
  intro h
  have := congrArg BSO.frameSign h
  change SignType.sign ((Finsupp.single 0 (1 : ℝ) : ℕ →₀ ℝ) 0) =
    SignType.sign ((Finsupp.single 0 (-1 : ℝ) : ℕ →₀ ℝ) 0) at this
  have h2 : SignType.sign (-1 : ℝ) = -1 := sign_neg (by norm_num)
  rw [Finsupp.single_eq_same, Finsupp.single_eq_same, sign_one, h2] at this
  exact absurd this (by decide)

/-- The oriented lines `[e₀]` and `[2 e₀]` are the same point of `BSO(1)`: a change of frame of
positive determinant, of whatever size, keeps the oriented plane. -/
theorem mk_lineFrame_one_eq_two :
    BSO.mk (BSO.lineFrame 1 one_ne_zero) = BSO.mk (BSO.lineFrame 2 two_ne_zero) := by
  refine Quot.sound ⟨Subtype.ext ?_, Matrix.of fun _ _ => 2, ?_, fun j => ?_⟩
  · change Submodule.span ℝ (Set.range ![(Finsupp.single 0 (1 : ℝ) : ℕ →₀ ℝ)]) =
      Submodule.span ℝ (Set.range ![(Finsupp.single 0 (2 : ℝ) : ℕ →₀ ℝ)])
    rw [Matrix.range_cons, Matrix.range_cons, Matrix.range_empty, Set.union_empty,
      Set.union_empty, ← Finsupp.smul_single_one 0 (2 : ℝ)]
    exact (Submodule.span_singleton_smul_eq (IsUnit.mk0 (2 : ℝ) two_ne_zero) _).symm
  · rw [Matrix.det_unique]
    exact two_pos
  · rw [Subsingleton.elim j 0, Fin.sum_univ_one]
    exact (Finsupp.smul_single_one 0 (2 : ℝ)).symm

/-- The line `ℝ e₀` with the frame `(-e₀)` carries the orientation opposite to the one it carries
with the frame `(e₀)`. -/
theorem orientation_mk_lineFrame_neg_one :
    Orientation.map (Fin 1) (LinearEquiv.ofEq _ _ (congrArg Subtype.val toBO_mk_lineFrame_neg_one))
        (BSO.orientation (BSO.mk (BSO.lineFrame 1 one_ne_zero))) =
      -BSO.orientation (BSO.mk (BSO.lineFrame (-1) (neg_ne_zero.2 one_ne_zero))) :=
  map_orientation_eq_neg_of_ne _ _ toBO_mk_lineFrame_neg_one mk_lineFrame_one_ne_neg_one

/-- `π_n` is a quotient map: `BO(n)` carries the quotient topology of `BSO(n)`. -/
theorem isQuotientMap_toBO (n : ℕ) : Topology.IsQuotientMap (BSO.toBO n) := by
  have hspan : Topology.IsQuotientMap (⇑(BSO.toBO n) ∘ (Quot.mk _ : _ → BSO n)) := by
    refine ⟨⟨rfl⟩, fun X => ?_⟩
    obtain ⟨P, rfl⟩ := BSO.toBO_surjective n X
    obtain ⟨v, rfl⟩ := Quot.exists_rep P
    exact ⟨v, rfl⟩
  exact Topology.IsQuotientMap.of_comp continuous_quot_mk (BSO.toBO n).continuous hspan

/-- The class map from frames to oriented planes is continuous. -/
theorem continuous_mk (n : ℕ) :
    Continuous (BSO.mk : StiefelManifold ℝ RealInfinity n → BSO n) :=
  continuous_quot_mk

/-- A set of oriented planes is open exactly when the frames of its members form an open set of
frames: the topology of `BSO(n)` is the quotient topology of the frames. -/
theorem isOpen_iff_preimage_mk {n : ℕ} (U : Set (BSO n)) :
    IsOpen U ↔ IsOpen (BSO.mk ⁻¹' U) :=
  (isQuotientMap_quot_mk.isOpen_preimage).symm

/-- The half turn `t ↦ [cos (π t) e₀ + sin (π t) e₁]` is a path in `BSO(1)` from `[e₀]` to
`[-e₀]`: the two points of the fibre of `π_1` over the line `ℝ e₀` are joined in `BSO(1)`, which
is therefore not a discrete space. -/
theorem joined_mk_lineFrame_one_neg_one :
    Joined (BSO.mk (BSO.lineFrame 1 one_ne_zero))
      (BSO.mk (BSO.lineFrame (-1) (neg_ne_zero.2 one_ne_zero))) := by
  have hcont : Continuous fun t : unitInterval => BSO.mk (RealInfinity.halfTurnFrame t) :=
    (continuous_mk 1).comp (Continuous.subtype_mk
      (continuous_pi fun _ => RealInfinity.continuous_halfTurn.comp continuous_subtype_val) _)
  refine ⟨⟨⟨_, hcont⟩, ?_, ?_⟩⟩
  · refine congrArg BSO.mk (Subtype.ext (funext fun i => ?_))
    rw [Subsingleton.elim i 0]
    exact RealInfinity.halfTurn_eq_single _ 1 (by simp) (by simp)
  · refine congrArg BSO.mk (Subtype.ext (funext fun i => ?_))
    rw [Subsingleton.elim i 0]
    exact RealInfinity.halfTurn_eq_single _ (-1) (by simp) (by simp)

/-- A basis `b` of the plane `⟨e₀, e₁⟩` of `ℝ^∞` gives it the orientation of the oriented plane
`[e₀, e₁]` if and only if the determinant `b₀₀ b₁₁ - b₁₀ b₀₁` of its coordinates is positive (it
is `1` for the vectors `e₀, e₁` and `-1` for `e₁, e₀`). -/
theorem basis_orientation_eq_orientation_mk_frameZeroOne_iff
    (b : Basis (Fin 2) ℝ (BSO.toBO 2 (BSO.mk BSO.frameZeroOne)).1) :
    b.orientation = BSO.orientation (BSO.mk BSO.frameZeroOne) ↔
      0 < (b 0).1 0 * (b 1).1 1 - (b 1).1 0 * (b 0).1 1 := by
  classical
  set B₀ := (Basis.span BSO.frameZeroOne.2).map
    (LinearEquiv.ofEq _ (BSO.toBO 2 (BSO.mk BSO.frameZeroOne)).1 rfl) with hB₀
  have ho : BSO.orientation (BSO.mk BSO.frameZeroOne) = B₀.orientation :=
    BSO.orientation_mk BSO.frameZeroOne
  have h0 : ((B₀ 0).1 : ℕ →₀ ℝ) = Finsupp.single 0 1 := by
    rw [hB₀, Module.Basis.map_apply]
    exact Module.Basis.coe_span_apply (hli := BSO.frameZeroOne.2) 0
  have h1 : ((B₀ 1).1 : ℕ →₀ ℝ) = Finsupp.single 1 1 := by
    rw [hB₀, Module.Basis.map_apply]
    exact Module.Basis.coe_span_apply (hli := BSO.frameZeroOne.2) 1
  have hx : ∀ x : (BSO.toBO 2 (BSO.mk BSO.frameZeroOne)).1,
      (x.1 : ℕ →₀ ℝ) = B₀.repr x 0 • (Finsupp.single 0 1 : ℕ →₀ ℝ) +
        B₀.repr x 1 • (Finsupp.single 1 1 : ℕ →₀ ℝ) := by
    intro x
    have hsum := congrArg Subtype.val (B₀.sum_repr x)
    rw [Fin.sum_univ_two, Submodule.coe_add, Submodule.coe_smul, Submodule.coe_smul] at hsum
    rw [← h0, ← h1]
    exact hsum.symm
  have hr0 : ∀ x : (BSO.toBO 2 (BSO.mk BSO.frameZeroOne)).1, B₀.repr x 0 = x.1 0 := by
    intro x
    have := congrArg (fun y : ℕ →₀ ℝ => y 0) (hx x)
    simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply,
      Finsupp.single_eq_same, smul_eq_mul, mul_one, Finsupp.single_apply, if_neg one_ne_zero,
      mul_zero, add_zero] at this
    exact this.symm
  have hr1 : ∀ x : (BSO.toBO 2 (BSO.mk BSO.frameZeroOne)).1, B₀.repr x 1 = x.1 1 := by
    intro x
    have := congrArg (fun y : ℕ →₀ ℝ => y 1) (hx x)
    simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply,
      Finsupp.single_eq_same, smul_eq_mul, mul_one, Finsupp.single_apply, if_neg zero_ne_one,
      mul_zero, zero_add] at this
    exact this.symm
  rw [ho, eq_comm, Module.Basis.orientation_eq_iff_det_pos, Module.Basis.det_apply,
    Matrix.det_fin_two]
  simp only [Module.Basis.toMatrix_apply, hr0, hr1]

end BSO

end OrientedPlanes
