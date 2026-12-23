/-
Tests for coordinates of braided fusion categories.
-/
import Canon.FusionTheory.Coordinates
import Canon.Lemmas.FusionTheory.ConjugateScalars
import Canon.Lemmas.FusionTheory.CoordinateChange
import Canon.Lemmas.FusionTheory.Tetrahedral
import Canon.Lemmas.LatticeConjectures.WalkerWangExamples.FibonacciTwist
import Canon.Lemmas.Semisimple.BiadditiveExtension
import Canon.Lemmas.Semisimple.Multiplicity
import Canon.Lemmas.Semisimple.SchurMultiplicity
import Canon.Lemmas.Semisimple.TensorDecomposition
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric

/-!
# Tests for coordinates of braided fusion categories

* `isCoordinatesOf_obj`: every braided fusion theory gives the coordinates of its category of
  sums of labels with its twist and its simple objects, in particular the semions
  (`isCoordinatesOf_semion`), the Fibonacci anyons (`isCoordinatesOf_fibonacci`) and, with
  multiplicities, the representations of the tetrahedral group (`isCoordinatesOf_tetrahedral`).
* `card_eq_finrank`: the splitting spaces have as dimensions the fusion multiplicities. These are
  symmetric and associative (`card_swap`, `sum_card_mul_card`) and give the product of two simple
  objects as a direct sum of simple objects (`nonempty_iso_biproduct`).
* `R_vacuum`, `exists_phase`, `comp_braiding_braiding`: the exchange with the vacuum is trivial,
  antiparticles have the same spin, a phase, and the spins determine the double exchange.
* `eq_topologicalSpin`: the twist determines the spins.
* `exists_change_of_bases`: the category determines the F-symbols and the exchanges up to a change
  of bases.
* `nonempty_rightRigid`, `unit_end_eq_smul`: the category has duals of its simple objects and
  scalar endomorphisms of the unit, `simple_unit`: the unit is simple.
* `exists_finrank_eq`: there are sums of any number of copies of a simple object, and every object
  is a direct sum of simple ones (`nonempty_decomposition`).
* `eq_of_iso`, `isTwist`: that different labels have different objects and that the twist is
  balanced follows from the matrices.
* The semion category does not have the vacuum alone as coordinates, nor the semion theory for
  the trivial twist or the other balanced twist, nor the reversed semion theory, whatever twist
  is taken. Neither does the Fibonacci category have the reversed Fibonacci theory.
* The category of all vector spaces does not have the vacuum as coordinates, nor the semion category
  the semion theory, if complex numbers act on the copies of the semion by their conjugates.
-/


namespace FusionTheory

namespace CoordinatesTest

open CategoryTheory MonoidalCategory Limits

universe u v w

variable {M : Type u} [Fintype M] [DecidableEq M] {T : FusionTheory M}

/-! ### Properties -/

section Properties

variable {C : Type w} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C] {B : T.Braiding} {θ : 𝟭 C ≅ 𝟭 C} {S : M → C}

/-- Property: the fusion multiplicities are the dimensions of the spaces of splittings. -/
theorem card_eq_finrank (h : B.IsCoordinatesOf θ S) (a b c : M) :
    Fintype.card (T.V a b c) = Module.finrank ℂ (S c ⟶ S a ⊗ S b) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, e, -⟩ := h
  exact (Module.finrank_eq_card_basis (e a b c)).symm

/-- Property: two braidings of one theory that give coordinates of one category with twist for
the same objects have the same spins. -/
theorem eq_topologicalSpin {B' : T.Braiding} (h : B.IsCoordinatesOf θ S)
    (h' : B'.IsCoordinatesOf θ S) (a : M) : T.topologicalSpin B a = T.topologicalSpin B' a := by
  obtain ⟨-, -, -, -, hS, -, -, -, -, ht, -⟩ := h
  obtain ⟨-, -, -, -, -, -, -, -, -, ht', -⟩ := h'
  have := hS a
  exact smul_left_injective ℂ (id_nonzero (S a)) ((ht a).symm.trans (ht' a))

/-- Property: the F-symbols and the exchanges of two theories that give coordinates of one category
for the same objects differ by a change of the bases of the spaces of splittings. -/
theorem exists_change_of_bases {T' : FusionTheory M} {B' : T'.Braiding} (h : B.IsCoordinatesOf θ S)
    (h' : B'.IsCoordinatesOf θ S) :
    ∃ (U : ∀ a b c, Matrix (T.V a b c) (T'.V a b c) ℂ)
      (W : ∀ a b c, Matrix (T'.V a b c) (T.V a b c) ℂ),
      (∀ a b c, U a b c * W a b c = 1 ∧ W a b c * U a b c = 1) ∧
      (∀ (a b c u : M) (l : Σ p, T.V a b p × T.V p c u) (q : M) (ξ' : T'.V a q u)
          (η' : T'.V b c q),
        ∑ ξ, ∑ η, T.F a b c u l ⟨q, ξ, η⟩ * (U a q u ξ ξ' * U b c q η η') =
          ∑ ξ, ∑ η, U a b l.1 l.2.1 ξ * U l.1 c u l.2.2 η *
            T'.F a b c u ⟨l.1, ξ, η⟩ ⟨q, ξ', η'⟩) ∧
      ∀ a b c, B.R a b c * U b a c = U a b c * B'.R a b c :=
  h.exists_change_of_bases h'

/-- Property: every simple object has a dual, as in a rigid category. -/
theorem nonempty_rightRigid (h : B.IsCoordinatesOf θ S) {X : C} (hX : Simple X) :
    Nonempty (HasRightDual X) := by
  obtain ⟨-, -, -, -, -, -, hall, -, hd, -⟩ := h
  obtain ⟨a, ⟨f⟩⟩ := hall X hX
  obtain ⟨P⟩ := hd a
  exact ⟨{ rightDual := S (T.dual a), exact := exactPairingCongrLeft (Y := S (T.dual a)) f }⟩

/-- Property: the unit is simple. -/
theorem simple_unit (h : B.IsCoordinatesOf θ S) : Simple (𝟙_ C) := by
  obtain ⟨-, -, -, -, hS, -, -, -, -, -, u, -⟩ := h
  have := hS T.one
  exact Simple.of_iso u.symm

/-- Property: the endomorphisms of the unit are the scalars. -/
theorem unit_end_eq_smul (h : B.IsCoordinatesOf θ S) : Module.finrank ℂ (𝟙_ C ⟶ 𝟙_ C) = 1 := by
  obtain ⟨-, -, -, -, -, -, -, hf, -, -, u, -⟩ := h
  rw [← hf T.one]
  exact (Linear.homCongr ℂ u u).finrank_eq.symm

/-- Property: any number of copies of a simple object have a sum, so that every number is the
dimension of a space of morphisms from it. -/
theorem exists_finrank_eq (h : B.IsCoordinatesOf θ S) (a : M) (n : ℕ) :
    ∃ X : C, Module.finrank ℂ (S a ⟶ X) = n := by
  obtain ⟨-, _, -, -, -, -, -, hf, -⟩ := h
  have : Module.Finite ℂ (S a ⟶ S a) :=
    Module.finite_of_finrank_pos (by rw [hf a]; exact Nat.one_pos)
  refine ⟨⨁ fun _ : Fin n => S a, ?_⟩
  rw [(Semisimple.homBiproductEquiv (k := ℂ) (fun _ : Fin n => S a) (S a)).finrank_eq,
    Module.finrank_pi_fintype]
  simp [hf a]

/-- Property: objects of different labels are not isomorphic, by the fusion rules of the vacuum. -/
theorem eq_of_iso (h : B.IsCoordinatesOf θ S) {a b : M} (f : S a ≅ S b) : a = b := by
  obtain ⟨-, -, -, -, hS, -, -, -, -, -, u, e, -⟩ := h
  have := hS a
  by_contra hab
  have : IsEmpty (T.V b T.one a) := ⟨fun i => hab (T.vacuum_right b a i).symm⟩
  have h0 : f.hom ≫ (ρ_ (S b)).inv ≫ S b ◁ u.inv = 0 :=
    (e b T.one a).ext_elem fun i => isEmptyElim i
  refine id_nonzero (S a) ?_
  rw [← f.hom_inv_id, (cancel_mono ((ρ_ (S b)).inv ≫ S b ◁ u.inv)).1 (h0.trans zero_comp.symm),
    zero_comp]

/-- Property: every object is a direct sum of copies of the objects of the labels. -/
theorem nonempty_decomposition (h : B.IsCoordinatesOf θ S) (X : C) :
    Nonempty (Semisimple.Decomposition S X) := by
  obtain ⟨-, -, hss, -, -, -, hall, -⟩ := h
  obtain ⟨n, P, b, hP, ⟨hb⟩, ⟨f⟩⟩ := hss.isSemisimpleObject X
  choose σ g using fun i => hall (P i) (hP i)
  exact ⟨{
    n := n
    idx := σ
    ι := fun i => (g i).some.inv ≫ b.ι i ≫ f.inv
    π := fun i => f.hom ≫ b.π i ≫ (g i).some.hom
    ι_π := fun i => by simp
    ι_π_ne := fun i j hij => by simp [reassoc_of% bicone_ι_π_ne b hij]
    total := by
      have := congrArg (f.hom ≫ · ≫ f.inv) (IsBilimit.total hb)
      simpa [Preadditive.comp_sum, Preadditive.sum_comp] using this }⟩

/-- Property: there is no morphism but zero between the objects of different labels. -/
theorem homOrthogonal (h : B.IsCoordinatesOf θ S) : HomOrthogonal S := fun _ _ hij =>
  ⟨fun f g => (h.hom_eq_zero hij.symm f).trans (h.hom_eq_zero hij.symm g).symm⟩

/-- Property: the fusion rules. The product of the objects of two labels is the direct sum of the
objects of all labels, each as often as it splits into the two. -/
theorem nonempty_iso_biproduct [HasFiniteBiproducts C] (h : B.IsCoordinatesOf θ S) (a b : M) :
    Nonempty (S a ⊗ S b ≅ ⨁ fun i : Σ c, T.V a b c => S i.1) := by
  obtain ⟨D⟩ := nonempty_decomposition h (S a ⊗ S b)
  have (c : M) : Simple (S c) := h.2.2.2.2.1 c
  let e : Fin D.n ≃ Σ c, T.V a b c := (Equiv.sigmaFiberEquiv D.idx).symm.trans
    (Equiv.sigmaCongrRight fun c => Fintype.equivOfCardEq <|
      (D.finrank_hom (homOrthogonal h) (fun _ f => h.exists_smul_id f)
        (fun c => id_nonzero (S c)) c).symm.trans (card_eq_finrank h a b c).symm)
  exact ⟨D.mapIsoBiproduct (𝟭 C) ≪≫ biproduct.whiskerEquiv
    (f := fun j => (𝟭 C).obj (S (D.idx j))) (g := fun i : Σ c, T.V a b c => S i.1) e
    fun j => Iso.refl (S (D.idx j))⟩

/-- Property: a label splits into two others in both orders in equally many ways. -/
theorem card_swap (h : B.IsCoordinatesOf θ S) (a b c : M) :
    Fintype.card (T.V a b c) = Fintype.card (T.V b a c) := by
  rw [card_eq_finrank h, card_eq_finrank h]
  exact (Linear.homCongr ℂ (Iso.refl (S c)) (β_ (S a) (S b))).finrank_eq

/-- Property: a label splits into three others in equally many ways for both placings of the
brackets. -/
theorem sum_card_mul_card (h : B.IsCoordinatesOf θ S) (a b c u : M) :
    ∑ p, Fintype.card (T.V a b p) * Fintype.card (T.V p c u) =
      ∑ q, Fintype.card (T.V b c q) * Fintype.card (T.V a q u) := by
  obtain ⟨⟨_, _⟩, -, -, -, -, -, -, -, -, -, -, e, -⟩ := id h
  have (c : M) : Simple (S c) := h.2.2.2.2.1 c
  have (i : M) : Module.Finite ℂ (S u ⟶ (tensorLeft (S a)).obj (S i)) :=
    Module.Finite.of_basis (e a i u)
  have (i : M) : Module.Finite ℂ (S u ⟶ (tensorRight (S c)).obj (S i)) :=
    Module.Finite.of_basis (e i c u)
  have key (x y : M) (F : C ⥤ C) [F.Additive] [∀ i, Module.Finite ℂ (S u ⟶ F.obj (S i))] :=
    (nonempty_decomposition h (S x ⊗ S y)).some.finrank_hom_map (k := ℂ) F (homOrthogonal h)
      (fun _ f => h.exists_smul_id f) (fun c => id_nonzero (S c)) (S u)
  simp only [card_eq_finrank h]
  refine (key a b (tensorRight (S c))).symm.trans (Eq.trans ?_ (key b c (tensorLeft (S a))))
  exact (Linear.homCongr ℂ (Iso.refl (S u)) (α_ (S a) (S b) (S c))).finrank_eq

/-- Property: the exchange with the vacuum is trivial, as the braiding with the unit is. -/
theorem R_vacuum (h : B.IsCoordinatesOf θ S) (a : M) :
    B.R a T.one a (T.unitL a) (T.unitR a) = 1 := by
  obtain ⟨-, -, -, -, hS, -, -, -, -, -, u, e, hL, hR, -, hβ⟩ := h
  have := hS a
  have h1 := congrArg (· ≫ u.hom ▷ S a ≫ (λ_ (S a)).hom) (hβ a T.one a (T.unitL a))
  rw [Fintype.sum_eq_single (T.unitR a) fun i hi => absurd (T.unitR_unique a i) hi] at h1
  simp only [Linear.smul_comp, Category.assoc] at h1
  rw [hR, ← BraidedCategory.braiding_naturality_right_assoc, braiding_leftUnitor, hL] at h1
  exact (smul_left_injective ℂ (id_nonzero (S a)) ((one_smul ℂ _).trans h1)).symm

/-- Property: the twist acts on the objects of a label and of its antiparticle by the same phase. -/
theorem exists_phase (h : B.IsCoordinatesOf θ S) (a : M) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ θ.hom.app (S a) = z • 𝟙 (S a) ∧
      θ.hom.app (S (T.dual a)) = z • 𝟙 (S (T.dual a)) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, hθ, -⟩ := h
  exact ⟨_, B.norm_topologicalSpin a, hθ a, B.topologicalSpin_dual a ▸ hθ (T.dual a)⟩

/-- Property: moving one particle around another acts on the splittings of `c` into `a` and `b` by
the quotient of the spin of `c` by those of `a` and `b`. -/
theorem comp_braiding_braiding (h : B.IsCoordinatesOf θ S) {a b c : M} (f : S c ⟶ S a ⊗ S b) :
    f ≫ (β_ (S a) (S b)).hom ≫ (β_ (S b) (S a)).hom =
      (T.topologicalSpin B c / (T.topologicalSpin B a * T.topologicalSpin B b)) • f := by
  obtain ⟨⟨_, _⟩, -, -, ht, -, -, -, -, -, hθ, -⟩ := h
  have h0 := mul_ne_zero (B.topologicalSpin_ne_zero a) (B.topologicalSpin_ne_zero b)
  have hs : θ.hom.app (S a) ⊗ₘ θ.hom.app (S b) =
      (T.topologicalSpin B a * T.topologicalSpin B b) • 𝟙 (S a ⊗ S b) := by
    simp [hθ, tensorHom_def, MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul,
      smul_smul, mul_comm]
  have h1 := θ.hom.naturality f
  simp only [Functor.id_map, Functor.id_obj] at h1
  rw [ht, hs, hθ] at h1
  simp only [Linear.comp_smul, Linear.smul_comp, Category.comp_id, Category.id_comp] at h1
  rw [div_eq_inv_mul, ← smul_smul, ← h1, inv_smul_smul₀ h0]

/-- Property: the twist is balanced, by the relation between the monodromy and the spins. -/
theorem isTwist (h : B.IsCoordinatesOf θ S) : TensorCat.IsTwist θ := by
  have hdec := nonempty_decomposition h
  obtain ⟨⟨_, _⟩, -, -, -, -, -, -, -, -, hθ, -, e, -, -, -, hR⟩ := h
  let τ : MonoidalCategory.tensor C ⟶ MonoidalCategory.tensor C :=
    { app := fun X => θ.hom.app (X.1 ⊗ X.2)
      naturality := fun X Y f => θ.hom.naturality (f.1 ⊗ₘ f.2) }
  let τ' : MonoidalCategory.tensor C ⟶ MonoidalCategory.tensor C :=
    { app := fun X => (β_ X.1 X.2).hom ≫ (β_ X.2 X.1).hom ≫ (θ.hom.app X.1 ⊗ₘ θ.hom.app X.2)
      naturality := fun X Y f => by
        have h1 := θ.hom.naturality f.1
        have h2 := θ.hom.naturality f.2
        simp only [Functor.id_map, Functor.id_obj] at h1 h2
        simp [h1, h2, BraidedCategory.braiding_naturality_assoc] }
  have key : τ = τ' := by
    refine Semisimple.natTrans_ext_of_decomposition hdec hdec ⟨?_, ?_⟩ fun a b => ?_
    · intro _ _ _ _ f f' g
      simp [MonoidalPreadditive.add_tensor]
    · intro _ _ _ _ f g g'
      simp [MonoidalPreadditive.tensor_add]
    · obtain ⟨D⟩ := hdec (S a ⊗ S b)
      have hs : θ.hom.app (S a) ⊗ₘ θ.hom.app (S b) =
          (T.topologicalSpin B a * T.topologicalSpin B b) • 𝟙 (S a ⊗ S b) := by
        rw [hθ, hθ, tensorHom_def, MonoidalLinear.smul_whiskerRight,
          MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul, smul_smul]
        simp
      have hm (c : M) (ψ : T.V a b c) : e a b c ψ ≫ (β_ (S a) (S b)).hom ≫ (β_ (S b) (S a)).hom =
          (T.topologicalSpin B c / (T.topologicalSpin B a * T.topologicalSpin B b)) •
            e a b c ψ := by
        rw [reassoc_of% hR a b c ψ]
        simp only [Preadditive.sum_comp, Linear.smul_comp, hR b a c, Finset.smul_sum, smul_smul]
        rw [Finset.sum_comm]
        simp [← Finset.sum_smul, ← Matrix.mul_apply, B.R_mul_R, Matrix.one_apply]
      have hb (c : M) : Linear.rightComp ℂ (S c) (θ.hom.app (S a ⊗ S b)) =
          Linear.rightComp ℂ (S c) ((β_ (S a) (S b)).hom ≫ (β_ (S b) (S a)).hom ≫
            (θ.hom.app (S a) ⊗ₘ θ.hom.app (S b))) := by
        refine (e a b c).ext fun ψ => ?_
        have h1 := θ.hom.naturality (e a b c ψ)
        simp only [Functor.id_map, Functor.id_obj] at h1
        simp only [Linear.rightComp_apply]
        rw [h1, hθ, hs, reassoc_of% hm, Linear.smul_comp, Linear.smul_comp, Linear.comp_smul,
          smul_smul, div_mul_cancel₀ _ (mul_ne_zero (B.topologicalSpin_ne_zero a)
            (B.topologicalSpin_ne_zero b)), Category.id_comp, Category.comp_id]
      exact (D.total_comp _).symm.trans ((Finset.sum_congr rfl fun j _ =>
        congrArg (D.π j ≫ ·) (LinearMap.congr_fun (hb (D.idx j)) (D.ι j))).trans (D.total_comp _))
  exact fun X Y => congrArg (fun τ : MonoidalCategory.tensor C ⟶ _ => τ.app (X, Y)) key

end Properties

/-! ### The category of a fusion theory -/

/-- Example: a braided fusion theory gives the coordinates of its category. -/
theorem isCoordinatesOf_obj (B : T.Braiding) :
    letI := B.braidedCategory
    B.IsCoordinatesOf B.twistNatIso (simpleObj T) := by
  refine ⟨⟨inferInstance, inferInstance⟩, hasFiniteBiproducts_obj, isSemisimple_obj,
    B.isTwist_twistNatIso, simple_simpleObj, fun a b ⟨e⟩ => by_contra fun h => ?_,
    exists_iso_simpleObj, finrank_end_simpleObj, nonempty_exactPairing_simpleObj,
    fun a => B.twist_simpleObj a, Iso.refl _, splittingBasis, fun a => ?_, fun a => ?_, ?_, ?_⟩
  · refine id_simpleObj_ne_zero (T := T) a ?_
    rw [← e.hom_inv_id, simpleObj_hom_eq_zero h e.hom, Limits.zero_comp]
  · simpa [splittingBasis_apply] using splitting_unitL_comp_rightUnitor (T := T) a
  · simpa [splittingBasis_apply] using splitting_unitR_comp_leftUnitor (T := T) a
  · intro a b c u l
    simp only [splittingBasis_apply]
    exact splitting_comp_associator a b c u l
  · intro a b c ψ
    simp only [splittingBasis_apply]
    exact Braiding.splitting_comp_exchange B.R ψ

/-! ### The semions -/

/-- Example: the semion theory gives the coordinates of the semion category. -/
theorem isCoordinatesOf_semion :
    letI := semionBraiding.braidedCategory
    semionBraiding.IsCoordinatesOf semionBraiding.twistNatIso (simpleObj semion) :=
  isCoordinatesOf_obj semionBraiding

/-- Non-example: the semion theory does not give the coordinates of the semion category with the
trivial twist. -/
theorem not_isCoordinatesOf_semion_refl :
    letI := semionBraiding.braidedCategory
    ¬ semionBraiding.IsCoordinatesOf (Iso.refl (𝟭 semion.Obj)) (simpleObj semion) := by
  rintro ⟨_, _, _, _, _, _, _, _, _, ht, _⟩
  have h := ht (-1)
  simp only [topologicalSpin_semionBraiding, semionPhase, and_self, if_true] at h
  have h1 : (1 : ℂ) • 𝟙 (simpleObj semion (-1)) = Complex.I • 𝟙 (simpleObj semion (-1)) :=
    (one_smul ℂ _).trans h
  have := congrArg Complex.re (smul_left_injective ℂ (id_simpleObj_ne_zero (-1)) h1)
  simp at this

/-- Non-example: the semion theory does not give the coordinates of the semion category with
its other balanced twist, whose spin is `-i`. -/
theorem not_isCoordinatesOf_semion_parity :
    letI := semionBraiding.braidedCategory
    ¬ semionBraiding.IsCoordinatesOf semionParityTwist (simpleObj semion) := by
  rintro ⟨_, _, _, _, _, _, _, _, _, ht, _⟩
  have h := (ht (-1)).trans (semionBraiding.twist_simpleObj (-1)).symm
  have h1 := congrArg (fun f => f (-1 : ℤˣ) (gen semion (-1)) (gen semion (-1))) h
  simp [semionParityTwist, semionParity, Braiding.twistNatIso, Braiding.twist,
    topologicalSpin_semionBraiding, semionPhase] at h1
  have := congrArg Complex.im h1
  norm_num at this

/-! ### The Fibonacci anyons and the tetrahedral group -/

open LatticeConjectures.FibExample in
/-- Example: the Fibonacci theory gives the coordinates of a category in which the product of the
particle with itself contains the unit and the particle once, and the twist of the particle is
`e^{4πi/5}`. -/
theorem isCoordinatesOf_fibonacci :
    letI := braiding.braidedCategory
    braiding.IsCoordinatesOf braiding.twistNatIso (simpleObj fibonacci) ∧
      (∀ c, Module.finrank ℂ
        (simpleObj fibonacci c ⟶ simpleObj fibonacci true ⊗ simpleObj fibonacci true) = 1) ∧
      braiding.twistNatIso.hom.app (simpleObj fibonacci true) =
        Complex.exp (4 * Real.pi * Complex.I / 5) • 𝟙 (simpleObj fibonacci true) := by
  let := braiding.braidedCategory
  have h := isCoordinatesOf_obj braiding
  refine ⟨h, fun c => ?_, ?_⟩
  · rw [← card_eq_finrank h, card_V, if_pos (Anyon.fibN_ττ c)]
  · refine (braiding.twist_simpleObj true).trans (congrArg (· • _) ?_)
    have h1 : fibonacci.topologicalSpin braiding true * Anyon.fibR true true false =
        (fibonacci.qdim true : ℂ) * Anyon.fibF true true true true false false :=
      braiding.topologicalSpin_mul_R (a := true) (a' := true) ⟨Anyon.fibN_ττ _⟩ ⟨Anyon.fibN_ττ _⟩
    rw [Anyon.fibR_ττ.1, qdim_fibonacci, if_pos rfl, Anyon.fibF_amplitude,
      mul_inv_cancel₀ Anyon.fib_goldenRatio_ne_zero, Complex.exp_neg] at h1
    exact (mul_inv_eq_one₀ (Complex.exp_ne_zero _)).1 h1

open LatticeConjectures.FibExample in
/-- Non-example: the Fibonacci theory with the clockwise exchanges does not give the coordinates of
the category of the counterclockwise ones, whatever twist is taken. -/
theorem not_isCoordinatesOf_fibonacci_reversed (B : fibonacci.Braiding)
    (hB : ∀ i j, B.R true true false i j = star (Anyon.fibR true true false))
    (θ : 𝟭 fibonacci.Obj ≅ 𝟭 fibonacci.Obj) :
    letI := braiding.braidedCategory
    ¬ B.IsCoordinatesOf θ (simpleObj fibonacci) := by
  rintro ⟨_, _, _, _, _, _, _, _, _, _, _, e, _, _, _, hR⟩
  let i₀ : fibonacci.V true true false := ⟨Anyon.fibN_ττ _⟩
  have h := (hR true true false i₀).trans ((Fintype.sum_subsingleton _ i₀).trans
    (congrArg (· • _) (hB i₀ i₀)))
  have h0 : splitting i₀ ≫ exchange braiding.R (simpleObj fibonacci true)
      (simpleObj fibonacci true) = Anyon.fibR true true false • splitting i₀ :=
    (Braiding.splitting_comp_exchange braiding.R i₀).trans (Fintype.sum_subsingleton _ i₀)
  have h1 : e true true false i₀ ≫ exchange braiding.R (simpleObj fibonacci true)
      (simpleObj fibonacci true) = Anyon.fibR true true false • e true true false i₀ := by
    rw [← (splittingBasis (T := fibonacci) true true false).sum_repr (e true true false i₀),
      Fintype.sum_subsingleton _ i₀, splittingBasis_apply, Linear.smul_comp, h0, smul_comm]
  have h2 := congrArg Complex.im (smul_left_injective ℂ ((e true true false).ne_zero i₀)
    (h1.symm.trans h))
  rw [Complex.star_def, Complex.conj_im, Anyon.fibR_ττ.1, Anyon.fib_cexp_neg_four, Complex.neg_im,
    show (Real.pi * Complex.I / 5 : ℂ) = (Real.pi / 5 : ℝ) * Complex.I by push_cast; ring,
    Complex.exp_ofReal_mul_I_im] at h2
  linarith [Real.sin_pos_of_pos_of_lt_pi (x := Real.pi / 5) (by positivity)
    (by linarith [Real.pi_pos])]

/-- Example: with multiplicities. The representations of the tetrahedral group give the coordinates
of a category in which the product of the three-dimensional one with itself contains it twice. -/
theorem isCoordinatesOf_tetrahedral :
    letI := Tetrahedral.family.braiding.braidedCategory
    let S := simpleObj Tetrahedral.family.theory
    Tetrahedral.family.braiding.IsCoordinatesOf Tetrahedral.family.braiding.twistNatIso S ∧
      Module.finrank ℂ (S none ⟶ S none ⊗ S none) = 2 := by
  let := Tetrahedral.family.braiding.braidedCategory
  have h := isCoordinatesOf_obj Tetrahedral.family.braiding
  exact ⟨h, (card_eq_finrank h none none none).symm⟩

/-! ### Other categories -/

/-- Non-example: the vacuum alone does not give the coordinates of the semion category, in which
the semion is a second simple object. -/
theorem not_isCoordinatesOf_vacuum (B : trivial.Braiding) :
    letI := semionBraiding.braidedCategory
    ¬ B.IsCoordinatesOf semionBraiding.twistNatIso (fun _ => simpleObj semion 1) := by
  rintro ⟨_, _, _, _, _, _, hall, _⟩
  obtain ⟨_, ⟨e⟩⟩ := hall (simpleObj semion (-1)) (simple_simpleObj _)
  refine id_simpleObj_ne_zero (T := semion) (-1 : ℤˣ) ?_
  rw [← e.hom_inv_id, simpleObj_hom_eq_zero (by decide) e.hom, Limits.zero_comp]

/-- Non-example: the vacuum alone does not give the coordinates of the category of all complex
vector spaces, in which a space of infinite dimension is no finite direct sum of lines. -/
theorem not_isCoordinatesOf_moduleCat (B : trivial.Braiding)
    (θ : 𝟭 (ModuleCat.{0} ℂ) ≅ 𝟭 (ModuleCat.{0} ℂ)) :
    ¬ B.IsCoordinatesOf θ fun _ => 𝟙_ (ModuleCat.{0} ℂ) := by
  intro h
  obtain ⟨D⟩ := nonempty_decomposition h (ModuleCat.of ℂ (ℕ →₀ ℂ))
  let f : (ℕ →₀ ℂ) →ₗ[ℂ] Fin D.n → ℂ := LinearMap.pi fun j => (D.π j).hom
  have hf : Function.Injective f := fun x y hxy => by
    have ht (x : ℕ →₀ ℂ) : ∑ j, (D.ι j).hom (f x j) = x := by
      have := congrArg (fun g => g.hom x) D.total
      simpa [f, ModuleCat.hom_sum] using this
    rw [← ht x, hxy, ht y]
  exact (Module.finite_finsupp_self_iff.1 (Module.Finite.of_injective f hf)).elim
    (fun _ => not_subsingleton ℂ ‹_›) fun _ => not_finite ℕ

/-- Non-example: the reversed semion theory, exchanging two semions with `-i`, does not give the
coordinates of the semion category, whatever twist is taken. -/
theorem not_isCoordinatesOf_reversed (B : semion.Braiding)
    (hB : ∀ i j, B.R (-1) (-1) 1 i j = -Complex.I) (θ : 𝟭 semion.Obj ≅ 𝟭 semion.Obj) :
    letI := semionBraiding.braidedCategory
    ¬ B.IsCoordinatesOf θ (simpleObj semion) := by
  rintro ⟨_, _, _, _, _, _, _, _, _, _, _, e, _, _, _, hR⟩
  let i₀ : semion.V (-1) (-1) 1 := ⟨by decide⟩
  have h := hR (-1) (-1) 1 i₀
  rw [sum_V_semion, dif_pos (by decide)] at h
  have h2 := (comp_braiding_semion (e (-1) (-1) 1 i₀)).symm.trans
    (h.trans (congrArg (fun z => z • _) (hB i₀ _)))
  have h3 := congrArg Complex.im (smul_left_injective ℂ ((e (-1) (-1) 1).ne_zero i₀) h2)
  norm_num at h3

/-- Non-example: where complex numbers act on the copies of the semion by their conjugates, the
product of morphisms is not bilinear, as two semions fuse to the vacuum. -/
theorem not_isCoordinatesOf_conjLinear :
    letI := semionBraiding.braidedCategory
    letI := conjLinear
    ¬ semionBraiding.IsCoordinatesOf semionParityTwist (simpleObj semion) := by
  rintro ⟨⟨_, hl⟩, _⟩
  let s := simpleObj semion (-1)
  let i₀ : semion.V (-1) (-1) 1 := ⟨by decide⟩
  have h := congrArg (splitting i₀ ≫ ·) (hl.smul_whiskerRight Complex.I (𝟙 s) s)
  have h₁ : splitting i₀ ≫ (letI := conjLinear; Complex.I • 𝟙 s) ▷ s =
      -Complex.I • splitting i₀ := by
    rw [conjLinear_smul_eq, MonoidalLinear.smul_whiskerRight, id_whiskerRight, Linear.comp_smul,
      Category.comp_id, conjScalar, if_pos rfl]
    exact congrArg (· • _) Complex.conj_I
  have h₂ : splitting i₀ ≫ (letI := conjLinear; Complex.I • 𝟙 s ▷ s) =
      Complex.I • splitting i₀ := by
    refine (@Linear.comp_smul ℂ _ semion.Obj _ _ conjLinear _ _ _ (splitting i₀) Complex.I
      (𝟙 s ▷ s)).trans ?_
    rw [id_whiskerRight, Category.comp_id]
    exact conjLinear_smul_eq _ _
  have h₀ : splitting i₀ ≠ 0 := splittingBasis_apply i₀ ▸ (splittingBasis (-1) (-1) 1).ne_zero i₀
  have h₃ := congrArg Complex.im (smul_left_injective ℂ h₀ (h₁.symm.trans (h.trans h₂)))
  norm_num at h₃

end CoordinatesTest

end FusionTheory
