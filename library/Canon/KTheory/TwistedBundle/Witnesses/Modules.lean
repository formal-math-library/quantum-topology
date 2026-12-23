import Canon.KTheory.CliffordTwisting.Sanity
import Canon.KTheory.TwistedBundle.Witnesses.Momenta
import Canon.KTheory.TwistedBundle.Witnesses.Point
import Canon.Lemmas.KTheory.CliffordModule
import Canon.Lemmas.KTheory.TwistedGroupAlgebra
import Canon.Lemmas.Superalgebra.GradedEnd
import Canon.Lemmas.Superalgebra.SimpleEnd

/-!
# Examples of graded modules

Bundles of modules over the complex Clifford algebra on one generator, groups acting on the algebra
of endomorphisms of a plane and on a Clifford algebra, with a graded module over each, the sign rule
for odd elements of the group as a change of the action on the algebras, and the conditions under
which a vector bundle with operators is a graded twisted bundle.
-/

noncomputable section

open Bundle AltlandZirnbauer

namespace KTheory.TwistedSanity

/-! ### One Clifford generator -/

section OneGenerator

variable {X : Type} [TopologicalSpace X] {ξ : ComplexVectorBundle X}
  {η γ : ∀ x, ξ.E x →ₗ[ℂ] ξ.E x}

/-- The group of order two acting trivially on a space, linearly, its generator odd. -/
abbrev oddSpaceTwist (X : Type) [TopologicalSpace X] : EquivariantTwist :=
  splitTwist X (1 : ℤˣ →* ℤˣ) (MonoidHom.id ℤˣ) (fun _ => ContinuousMap.id _)
    (fun _ => rfl) fun _ _ _ => rfl

/-- The graded twisted bundles for this group. -/
abbrev OddGraded (X : Type) [TopologicalSpace X] : Type 1 :=
  GradedTwistedBundle (oddSpaceTwist X) (.trivial _)

/-- A vector bundle with two continuous anticommuting involutions: the gradation `η` and the action
`γ` of a generator of square one make it a bundle of graded modules over the complex Clifford
algebra on one generator. -/
structure IsCliffordModule (ξ : ComplexVectorBundle X) (η γ : ∀ x, ξ.E x →ₗ[ℂ] ξ.E x) : Prop where
  continuous_gradation : Continuous fun p : TotalSpace ℂ ξ.E =>
    (⟨p.proj, η p.proj p.snd⟩ : TotalSpace ℂ ξ.E)
  continuous_generator : Continuous fun p : TotalSpace ℂ ξ.E =>
    (⟨p.proj, γ p.proj p.snd⟩ : TotalSpace ℂ ξ.E)
  gradation_gradation : ∀ x v, η x (η x v) = v
  generator_generator : ∀ x v, γ x (γ x v) = v
  generator_gradation : ∀ x v, γ x (η x v) = -η x (γ x v)

/-- The operator of an element of the split extension on a bundle with one Clifford generator. -/
def cliffordOp (γ : ∀ x, ξ.E x →ₗ[ℂ] ξ.E x) (e : Circle ⋊[signAut (1 : ℤˣ →* ℤˣ)] ℤˣ) {x y : X}
    (h : y = x) : ξ.E x →ₗ[ℂ] ξ.E y := by
  subst h
  exact ((e.left : Circle) : ℂ) • if e.right = 1 then LinearMap.id else γ y

theorem cliffordOp_self (e : Circle ⋊[signAut (1 : ℤˣ →* ℤˣ)] ℤˣ) {x : X} (h : x = x)
    (v : ξ.E x) :
    cliffordOp γ e h v = ((e.left : Circle) : ℂ) • (if e.right = 1 then v else γ x v) := by
  show (((e.left : Circle) : ℂ) • if e.right = 1 then LinearMap.id else γ x : _ →ₗ[ℂ] _) v = _
  split_ifs <;> rfl

theorem cliffordOp_smul (e : Circle ⋊[signAut (1 : ℤˣ →* ℤˣ)] ℤˣ) {x y : X} (h : y = x) (a : ℂ)
    (v : ξ.E x) : cliffordOp γ e h (a • v) = signConj 1 a • cliffordOp γ e h v :=
  map_smul (cliffordOp γ e h) a v

theorem cliffordOp_mul (hγ : ∀ x v, γ x (γ x v) = v)
    (e e' : Circle ⋊[signAut (1 : ℤˣ →* ℤˣ)] ℤˣ) {x y z : X} (h : y = x) (h' : z = y) (h'' : z = x)
    (v : ξ.E x) : cliffordOp γ (e * e') h'' v = cliffordOp γ e h' (cliffordOp γ e' h v) := by
  subst h h'
  rw [cliffordOp_self, cliffordOp_self, cliffordOp_self, SemidirectProduct.mul_right,
    SemidirectProduct.mul_left, signAut_one_apply]
  rcases Int.units_eq_one_or e.right with hg | hg <;>
    rcases Int.units_eq_one_or e'.right with hg' | hg' <;>
    simp [hg, hg', smul_smul, hγ, mul_comm]

theorem cliffordOp_inl (z : Circle) {x : X} (h : x = x) (v : ξ.E x) :
    cliffordOp γ (SemidirectProduct.inl z) h v = (z : ℂ) • v := by
  rw [cliffordOp_self]
  simp

theorem cliffordOp_parity (hc : ∀ x v, γ x (η x v) = -η x (γ x v))
    (e : Circle ⋊[signAut (1 : ℤˣ →* ℤˣ)] ℤˣ) {x y : X} (h : y = x) (v : ξ.E x) :
    cliffordOp γ e h (η x v) = (((e.right : ℤˣ) : ℤ) : ℂ) • η y (cliffordOp γ e h v) := by
  subst h
  rw [cliffordOp_self, cliffordOp_self]
  rcases Int.units_eq_one_or e.right with hg | hg <;> simp [hg, hc]

theorem continuous_cliffordOp
    (hγ : Continuous fun p : TotalSpace ℂ ξ.E => (⟨p.proj, γ p.proj p.snd⟩ : TotalSpace ℂ ξ.E))
    (e : Circle ⋊[signAut (1 : ℤˣ →* ℤˣ)] ℤˣ) : Continuous fun p : TotalSpace ℂ ξ.E =>
      (⟨p.proj, cliffordOp γ e rfl p.snd⟩ : TotalSpace ℂ ξ.E) := by
  simp only [cliffordOp_self]
  rcases Int.units_eq_one_or e.right with hg | hg
  · simpa [hg] using continuous_smul_total ξ ((e.left : Circle) : ℂ)
  · have h : Continuous fun p : TotalSpace ℂ ξ.E =>
        (⟨p.proj, ((e.left : Circle) : ℂ) • γ p.proj p.snd⟩ : TotalSpace ℂ ξ.E) :=
      (continuous_smul_total ξ ((e.left : Circle) : ℂ)).comp hγ
    simpa [hg] using h

/-- A bundle of graded modules over the Clifford algebra on one generator as a graded twisted
bundle. -/
def cliffordGraded (h : IsCliffordModule ξ η γ) : OddGraded X :=
  .ofGradation (E :=
    { bundle := ξ
      op := fun e _ _ h => ⟨⟨cliffordOp γ e h, map_add _⟩, cliffordOp_smul e h⟩
      op_mul := cliffordOp_mul h.generator_generator
      op_inl := cliffordOp_inl
      op_lift := fun _ => cliffordOp_inl 1
      continuous_op := continuous_cliffordOp h.continuous_generator })
    ⟨η, h.gradation_gradation, h.continuous_gradation, cliffordOp_parity h.generator_gradation⟩

end OneGenerator

/-! ### The Clifford algebra as a twisted group algebra -/

/-- The exchange of the two factors of the algebra `ℂ × ℂ`. -/
def exchange : (Fin 2 → ℂ) ≃ₐ[ℂ] (Fin 2 → ℂ) where
  toFun a i := a (Equiv.swap 0 1 i)
  invFun a i := a (Equiv.swap 0 1 i)
  left_inv a := by ext i; simp
  right_inv a := by ext i; simp
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

/-- The trivial bundle of complex Clifford algebras on one generator: the algebra is `ℂ × ℂ`, its
generator `(1, -1)` has square one and is odd, as the grade involution exchanges the factors. -/
def cliffordLine (X : Type) [TopologicalSpace X] :
    Bundle.GradedAlgebraBundle (Fin 2 → ℂ) (Trivial X (Fin 2 → ℂ)) :=
  GroupAlgebra.trivialAlgebra X exchange exchange.left_inv

/-- The element of the Clifford algebra by which an element of the extended group acts: the
generator for the odd element of the group. -/
def cliffordUnit : (Circle ⋊[signAut (1 : ℤˣ →* ℤˣ)] ℤˣ) →* (Fin 2 → ℂ) where
  toFun e := ((e.left : Circle) : ℂ) • if e.right = 1 then 1 else ![1, -1]
  map_one' := by simp
  map_mul' e e' := by
    rw [SemidirectProduct.mul_right, SemidirectProduct.mul_left, signAut_one_apply]
    rcases Int.units_eq_one_or e.right with hg | hg <;>
      rcases Int.units_eq_one_or e'.right with hg' | hg' <;>
      ext i <;> fin_cases i <;> simp [hg, hg']

theorem exchange_apply (a : Fin 2 → ℂ) : exchange a = ![a 1, a 0] := by
  ext i; fin_cases i <;> rfl

theorem exchange_cliffordUnit (e : Circle ⋊[signAut (1 : ℤˣ →* ℤˣ)] ℤˣ) :
    exchange (cliffordUnit e) = (((e.right : ℤˣ) : ℤ) : ℂ) • cliffordUnit e := by
  show exchange (((e.left : Circle) : ℂ) • if e.right = 1 then 1 else ![1, -1]) =
    (((e.right : ℤˣ) : ℤ) : ℂ) • ((e.left : Circle) : ℂ) • if e.right = 1 then 1 else ![1, -1]
  rcases Int.units_eq_one_or e.right with hg | hg <;>
    ext i <;> fin_cases i <;> simp [hg, exchange_apply]

/-- The unit and the generator are a basis of the Clifford algebra. -/
theorem exists_cliffordBasis : ∃ b : Module.Basis ℤˣ ℂ (Fin 2 → ℂ), ∀ g,
    b g = cliffordUnit (SemidirectProduct.inr g) := by
  let f : (Fin 2 → ℂ) ≃ₗ[ℂ] (ℤˣ → ℂ) :=
    { toFun := fun a g => (a 0 + ((g : ℤ) : ℂ) * a 1) / 2
      map_add' := fun a b => by ext g; simp; ring
      map_smul' := fun z a => by ext g; simp; ring
      invFun := fun c => ![c 1 + c (-1), c 1 - c (-1)]
      left_inv := fun a => by
        ext i
        fin_cases i
        · simp; ring
        · simp; ring
      right_inv := fun c => by
        ext g
        rcases Int.units_eq_one_or g with rfl | rfl
        · simp
        · simp; ring }
  refine ⟨.ofEquivFun f, fun g => f.injective ?_⟩
  rw [Module.Basis.coe_ofEquivFun, f.apply_symm_apply]
  show _ = f (((1 : Circle) : ℂ) • if g = 1 then 1 else ![1, -1])
  ext k
  rcases Int.units_eq_one_or g with rfl | rfl <;> rcases Int.units_eq_one_or k with rfl | rfl <;>
    simp [f]

/-! ### Conditions on vector bundles with operators -/

section Conditions

variable {τ : EquivariantTwist}

/-- Isomorphisms from the fibres of a bundle to those of a twisted bundle. -/
abbrev FibreIso (E : τ.space → Type) [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)]
    (P : TwistedBundle τ) : Type := ∀ x, E x ≃ₗ[ℂ] P.bundle.E x

/-- They form a homeomorphism of the total spaces. -/
def IsTotalIso (F : Type) {E : τ.space → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)]
    [TopologicalSpace (TotalSpace F E)] (P : TwistedBundle τ) (f : FibreIso E P) : Prop :=
  IsHomeomorph fun p : TotalSpace F E => (⟨p.proj, f p.proj p.snd⟩ : TotalSpace ℂ P.bundle.E)

/-- An action of the extended group on the total space of a vector bundle that covers the action on
the space, is scalar on the circle, and carries the fibres linearly to one another, or
conjugate-linearly if the element is antilinear. -/
structure IsTotalAction (ξ : ComplexVectorBundle τ.space)
    (a : τ.extension.carrier → TotalSpace ℂ ξ.E → TotalSpace ℂ ξ.E) : Prop where
  continuous : ∀ e, Continuous (a e)
  mul : ∀ e e' p, a (e * e') p = a e (a e' p)
  semilinear : ∀ e x, ∃ L : ξ.E x →ₛₗ[signConj (τ.antilinearSign (τ.extension.ext.rightHom e))]
    ξ.E (τ.act (τ.extension.ext.rightHom e) x), ∀ v, a e ⟨x, v⟩ = ⟨_, L v⟩
  scalar : ∀ (z : Circle) x v, a (τ.extension.ext.inl z) ⟨x, v⟩ = ⟨x, (z : ℂ) • v⟩

/-- Isomorphisms of the fibres carry a bundle twisted by an algebra to a graded twisted bundle: the
grade involution to the gradation, and the element `u e` of the algebra to the action of `e`. -/
def IsTwistedForm (hact : ∀ g x, τ.act g x = x) {A : Type} [NormedRing A] [NormedAlgebra ℂ A]
    (u : τ.extension.carrier → A) {G : Bundle.GradedAlgebraBundle A (Trivial τ.space A)} {F : Type}
    [NormedAddCommGroup F] [NormedSpace ℂ F] {E : τ.space → Type} [∀ x, AddCommGroup (E x)]
    [∀ x, Module ℂ (E x)] [TopologicalSpace (TotalSpace F E)] [∀ x, TopologicalSpace (E x)]
    [FiberBundle F E] [VectorBundle ℂ F E] (T : TwistedVectorBundle A (Trivial τ.space A) G F E)
    (P : GradedTwistedBundle τ (.trivial τ)) (f : FibreIso E P.toTwistedBundle) : Prop :=
  (∀ x v, P.grading.toFun x (f x v) = f x (T.gradeInvolution x v)) ∧
    ∀ e x v, P.toTwistedBundle.op e (hact _ x).symm (f x v) = f x (T.act x (u e) v)

/-- Isomorphisms of the fibres that form a homeomorphism carry operators `ε` and an action `ρ` of
the algebras to the gradation and the action of a graded twisted bundle. -/
def IsModuleMap {A : AlgebraTwist τ} (P : GradedTwistedBundle τ A) (F : Type) {E : τ.space → Type}
    [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)] [TopologicalSpace (TotalSpace F E)]
    (ε : ∀ x, E x →ₗ[ℂ] E x) (ρ : ∀ x, (A.fiber x).carrier →ₐ[ℂ] Module.End ℂ (E x))
    (f : FibreIso E P.toTwistedBundle) : Prop :=
  IsTotalIso F P.toTwistedBundle f ∧ (∀ x v, P.grading.toFun x (f x v) = f x (ε x v)) ∧
    ∀ x a v, P.moduleStructure.smul x a (f x v) = f x (ρ x a v)

open TensorProduct

variable {P N : τ.space → Type} [∀ s, AddCommGroup (P s)] [∀ s, Module ℝ (P s)]
  [∀ s, AddCommGroup (N s)] [∀ s, Module ℝ (N s)]

/-- The vectors of `P` and `N` act on a vector bundle with an involution `ε` by odd operators that
square to the squared length on `P` and to its negative on `N`, continuously in the frames. -/
def IsCliffordAction (A : LinearAtlas P) (B : LinearAtlas N) {ξ : ComplexVectorBundle τ.space}
    (ε : ∀ s, ξ.E s →ₗ[ℂ] ξ.E s) (c : ∀ s, P s × N s →ₗ[ℝ] Module.End ℂ (ξ.E s)) : Prop :=
  (∀ s w, ε s (ε s w) = w) ∧
    Continuous (fun p : TotalSpace ℂ ξ.E => (⟨p.proj, ε p.proj p.snd⟩ : TotalSpace ℂ ξ.E)) ∧
    (∀ s v w, ε s (c s v w) = -c s v (ε s w)) ∧
    (∀ s v w, c s v (c s v w) = (LinearAtlas.virtualForm A B s v : ℂ) • w) ∧
    ∀ (i : A.Chart) (j : B.Chart) (v : (Fin (A.rank i) → ℝ) × (Fin (B.rank j) → ℝ)),
      Continuous fun p : {p : TotalSpace ℂ ξ.E // p.proj ∈ A.dom i ∩ B.dom j} =>
        (⟨p.1.proj, c _ (A.frame i _ p.2.1 v.1, B.frame j _ p.2.2 v.2) p.1.snd⟩ :
          TotalSpace ℂ ξ.E)

/-- Isomorphisms of the fibres that form a homeomorphism carry the involution `ε` and the operators
`c` of the vectors of `P` and `N` to the gradation and the action of a graded twisted bundle. -/
def IsCliffordMap [Subsingleton τ.sym] {A : LinearAtlas P} {B : LinearAtlas N}
    {hA : A.IsOrthogonal} {hB : B.IsOrthogonal} {ξ : ComplexVectorBundle τ.space}
    (T : GradedTwistedBundle τ (.clifford hA hB))
    (ε : ∀ s, ξ.E s →ₗ[ℂ] ξ.E s) (c : ∀ s, P s × N s →ₗ[ℝ] Module.End ℂ (ξ.E s))
    (f : FibreIso ξ.E T.toTwistedBundle) : Prop :=
  IsTotalIso ℂ T.toTwistedBundle f ∧ (∀ s w, T.grading.toFun s (f s w) = f s (ε s w)) ∧
    ∀ s v w, T.moduleStructure.smul s
      (CliffordAlgebra.ι ((LinearAtlas.virtualForm A B s).baseChange ℂ) (1 ⊗ₜ v)) (f s w) =
        f s (c s v w)

end Conditions

/-! ### Odd antilinear elements -/

section Antilinear

variable {τ : EquivariantTwist}

/-- A conjugate-linear map of square `-1` exists only in even dimension. -/
theorem even_finrank_of_sq_neg {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (J : V →ₛₗ[starRingEnd ℂ] V) (h : ∀ v, J (J v) = -v) : Even (Module.finrank ℂ V) := by
  let b := Module.finBasis ℂ V
  let A : Matrix (Fin (Module.finrank ℂ V)) (Fin (Module.finrank ℂ V)) ℂ :=
    .of fun i j => b.repr (J (b j)) i
  have hA : A * (starRingEnd ℂ).mapMatrix A = -1 := by
    ext i j
    have hj : J (b j) = ∑ k, A k j • b k := (b.sum_repr (J (b j))).symm
    have h₁ : b.repr (J (J (b j))) i = (A * (starRingEnd ℂ).mapMatrix A) i j := by
      rw [hj, map_sum, map_sum, Finset.sum_apply', Matrix.mul_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [LinearMap.map_smulₛₗ, map_smul, Finsupp.smul_apply, smul_eq_mul, mul_comm]
      rfl
    rw [← h₁, h]
    simp [Matrix.one_apply, Finsupp.single_apply, eq_comm]
  have hd := congrArg Matrix.det hA
  rw [Matrix.det_mul, ← RingHom.map_det, Matrix.det_neg, Matrix.det_one, mul_one,
    Complex.mul_conj, Fintype.card_fin] at hd
  by_contra hodd
  rw [Nat.not_even_iff_odd] at hodd
  rw [hodd.neg_one_pow] at hd
  have h₂ : Complex.normSq A.det = -1 := by exact_mod_cast hd
  linarith [Complex.normSq_nonneg A.det]

/-- The conjugate-linear map by which an antilinear element acts on the fibre over a point that it
fixes. -/
def antilinearOp (E : TwistedBundle τ) (e : τ.extension.carrier) {x : τ.space}
    (hφ : τ.antilinearSign (τ.extension.ext.rightHom e) = -1)
    (hx : x = τ.act (τ.extension.ext.rightHom e) x) :
    E.bundle.E x →ₛₗ[starRingEnd ℂ] E.bundle.E x where
  toFun := E.op e hx
  map_add' := map_add _
  map_smul' a v := (LinearMap.map_smulₛₗ _ a v).trans
    (congrArg (fun f : ℂ →+* ℂ => f a • E.op e hx v)
      (show signConj _ = starRingEnd ℂ by simp [signConj, hφ]))

theorem antilinearOp_sq (E : TwistedBundle τ) {e : τ.extension.carrier} (he : e * e = 1)
    {x : τ.space} (hφ : τ.antilinearSign (τ.extension.ext.rightHom e) = -1)
    (hx : x = τ.act (τ.extension.ext.rightHom e) x) (v : E.bundle.E x) :
    antilinearOp E e hφ hx (antilinearOp E e hφ hx v) = v := by
  have h1 : x = τ.act (τ.extension.ext.rightHom (e * e)) x := by rw [he, map_one, τ.act_one]
  have key : ∀ (g : τ.extension.carrier) (_ : g = τ.extension.ext.inl 1)
      (h : x = τ.act (τ.extension.ext.rightHom g) x), E.op g h v = v := by
    rintro _ rfl h
    rw [E.op_inl]
    exact one_smul ℂ v
  exact (E.op_mul e e hx hx h1 v).symm.trans (key _ (by rw [he, map_one]) h1)

/-- A gradation anticommutes with an odd antilinear element. -/
theorem antilinearOp_gradation {E : TwistedBundle τ} (η : E.Gradation) {e : τ.extension.carrier}
    {x : τ.space} (hφ : τ.antilinearSign (τ.extension.ext.rightHom e) = -1)
    (hc : τ.paritySign (τ.extension.ext.rightHom e) = -1)
    (hx : x = τ.act (τ.extension.ext.rightHom e) x) (v : E.bundle.E x) :
    antilinearOp E e hφ hx (η.toFun x v) = -η.toFun x (antilinearOp E e hφ hx v) :=
  (η.op_toFun e hx v).trans (by rw [hc]; simp [antilinearOp])

/-- An odd antilinear element of square `1` makes the number of bands even. -/
theorem even_finrank_of_odd (P : GradedTwistedBundle τ (.trivial τ)) {e : τ.extension.carrier}
    (he : e * e = 1) {x : τ.space} (hφ : τ.antilinearSign (τ.extension.ext.rightHom e) = -1)
    (hc : τ.paritySign (τ.extension.ext.rightHom e) = -1)
    (hx : x = τ.act (τ.extension.ext.rightHom e) x) :
    Even (Module.finrank ℂ (P.toTwistedBundle.bundle.E x)) := by
  have := fibre_finite P.toTwistedBundle x
  refine even_finrank_of_sq_neg
    ((P.grading.toFun x).comp (antilinearOp P.toTwistedBundle e hφ hx)) fun v => ?_
  show P.grading.toFun x (antilinearOp _ e hφ hx (P.grading.toFun x (antilinearOp _ e hφ hx v))) =
    -v
  rw [antilinearOp_gradation _ hφ hc, antilinearOp_sq _ he, map_neg, P.grading.toFun_toFun]

/-- An antilinear element that fixes a point acts on a non-zero fibre as no element of an algebra
over the complex numbers does. -/
theorem exists_op_ne (E : TwistedBundle τ) (e : τ.extension.carrier)
    {x : τ.space} (h : x = τ.act (τ.extension.ext.rightHom e) x)
    (hφ : τ.antilinearSign (τ.extension.ext.rightHom e) = -1) {v : E.bundle.E x} (hv : v ≠ 0)
    {A : Type} [Ring A] [Algebra ℂ A] (ρ : A →ₐ[ℂ] Module.End ℂ (E.bundle.E x)) (a : A) :
    ∃ w, ρ a w ≠ E.op e h w := by
  by_contra! hρ
  have h₁ : E.op e h (Complex.I • v) = -(Complex.I • E.op e h v) := by
    rw [LinearMap.map_smulₛₗ]
    simp [hφ, signConj]
  rw [← hρ, ← hρ, map_smul, eq_neg_iff_add_eq_zero, ← two_smul ℂ, smul_smul] at h₁
  have h₂ : E.op e h v = 0 := by
    rw [← hρ]
    exact (smul_eq_zero.1 h₁).resolve_left (by simp)
  have h' : x = τ.act (τ.extension.ext.rightHom e⁻¹) x := by
    rw [map_inv]; exact ((congrArg _ h).trans (inv_act_act _ x)).symm
  refine hv ?_
  rw [← op_inv_op E e h h' v, h₂, map_zero]

end Antilinear

/-! ### The particle-hole exchange -/

theorem particleHoleOp_diagSign (e : RealExt) (v : Fin 2 → ℂ) :
    particleHoleOp e (diagSign v) = (((e.right : ℤˣ) : ℤ) : ℂ) • diagSign (particleHoleOp e v) := by
  rcases Int.units_eq_one_or e.right with hg | hg <;>
    ext i <;> fin_cases i <;> simp [particleHoleOp, hg, diagSign_apply]

/-- The even and the odd line exchanged by the particle-hole element. -/
def particleHole : GradedTwistedBundle particleHoleTwist (.trivial _) :=
  .ofGradation (E := particleHolePlane)
    ⟨fun _ => diagSign, fun _ => diagSign_sq, continuous_pointMap diagSign,
      fun e _ _ _ => particleHoleOp_diagSign e⟩

/-! ### Groups acting on one algebra -/

/-- A group acting on one central simple graded algebra acts on the constant bundle with this
fibre. -/
def constAlgebra (τ : EquivariantTwist) (B : TenfoldWay.SuperAlgebra ℂ) [Module.Finite ℂ B.carrier]
    (hs : BrauerWall.IsCentralSimple B.grading) (α : τ.sym →* RingAut B.carrier)
    (hα : ∀ g z b, α g (z • b) = signConj (τ.antilinearSign g) z • α g b)
    (hB : ∀ g i, ∀ b ∈ B.grading i, α g b ∈ B.grading i) (hN : ∀ n ∈ τ.kernel, α n = 1) :
    AlgebraTwist τ where
  toGradedAlgebraBundle := constBundle τ.space B
  isCentralSimple _ := hs
  act g _ _ _ := RingEquiv.toRingHom (α g)
  act_smul g _ _ _ := hα g
  act_mem g _ _ _ := hB g
  act_mul g k _ _ _ _ _ _ a := by rw [map_mul]; rfl
  act_kernel n hn _ _ a := by rw [hN n hn]; rfl
  continuous_act g _ _ a f := continuous_const (y := f (α g a))

theorem swap_symm : swap.symm = swap :=
  LinearEquiv.ext fun v => swap.symm_apply_eq.2 (swap_swap v).symm

/-- The group of order two acting on the endomorphisms of `ℂ²`, by conjugation with the exchange of
the coordinates. -/
def exchangeSign : ℤˣ →* RingAut (Module.End ℂ (Fin 2 → ℂ)) where
  toFun g := if g = 1 then 1 else (swap.conjAlgEquiv ℂ).toRingEquiv
  map_one' := if_pos rfl
  map_mul' g k := by
    rcases Int.units_eq_one_or g with rfl | rfl <;>
      rcases Int.units_eq_one_or k with rfl | rfl <;> simp
    ext a : 1
    exact LinearMap.ext fun v => by simp [LinearEquiv.conjAlgEquiv_apply, swap_symm, swap_swap]

/-- An endomorphism of `ℂ²`, all of it even, is even. -/
theorem mem_endGrading_iff {i : ZMod 2} {a : Module.End ℂ (Fin 2 → ℂ)} :
    a ∈ BrauerWall.endGrading (TenfoldWay.pureEvenGrading ℂ (Fin 2 → ℂ)) i ↔ i = 0 ∨ a = 0 := by
  refine ⟨fun ha => or_iff_not_imp_left.2 fun hi => LinearMap.ext fun v => ?_, ?_⟩
  · simpa [TenfoldWay.pureEvenGrading, hi] using ha 0 v (by simp [TenfoldWay.pureEvenGrading])
  · rintro (rfl | rfl)
    · intro j v hv
      by_cases hj : j = 0
      · simp [TenfoldWay.pureEvenGrading, hj]
      · obtain rfl : v = 0 := by simpa [TenfoldWay.pureEvenGrading, hj] using hv
        simp
    · exact Submodule.zero_mem _

theorem exchangeSign_smul (g : ℤˣ) (z : ℂ) (b : Module.End ℂ (Fin 2 → ℂ)) :
    exchangeSign g (z • b) = signConj 1 z • exchangeSign g b := by
  rcases Int.units_eq_one_or g with rfl | rfl
  · rfl
  · exact map_smul (swap.conjAlgEquiv ℂ) z b

theorem exchangeSign_mem (g : ℤˣ) (i : ZMod 2) (b : Module.End ℂ (Fin 2 → ℂ))
    (hb : b ∈ BrauerWall.endGrading (TenfoldWay.pureEvenGrading ℂ (Fin 2 → ℂ)) i) :
    exchangeSign g b ∈ BrauerWall.endGrading (TenfoldWay.pureEvenGrading ℂ (Fin 2 → ℂ)) i :=
  mem_endGrading_iff.2 ((mem_endGrading_iff.1 hb).imp_right fun h => by
    rw [h]
    exact map_zero (exchangeSign g))

/-- The algebra of endomorphisms of `ℂ²` over a point, all of it even, with the group of order two
exchanging the coordinates. -/
def exchangeAlgebra : AlgebraTwist pointTwist :=
  constAlgebra pointTwist ⟨Module.End ℂ (Fin 2 → ℂ), BrauerWall.endGrading
      (TenfoldWay.pureEvenGrading ℂ (Fin 2 → ℂ))⟩
    (BrauerWall.isCentralSimple_endGrading _) exchangeSign exchangeSign_smul exchangeSign_mem
    fun _ hn => (congrArg exchangeSign (Subgroup.mem_bot.1 hn)).trans exchangeSign.map_one

/-- All of `End ℂ²` is even. -/
theorem end_smul {i : ZMod 2} {a : Module.End ℂ (Fin 2 → ℂ)}
    (ha : a ∈ BrauerWall.endGrading (TenfoldWay.pureEvenGrading ℂ (Fin 2 → ℂ)) i)
    (v : Fin 2 → ℂ) : a v = (-1 : ℂ) ^ i.val • a v := by
  rcases mem_endGrading_iff.1 ha with rfl | rfl
  · exact (one_smul ℂ (a v)).symm
  · exact (smul_zero (A := Fin 2 → ℂ) ((-1 : ℂ) ^ i.val)).symm

theorem pointOp_exchangeSign (e : Circle ⋊[signAut (1 : ℤˣ →* ℤˣ)] ℤˣ)
    (a : Module.End ℂ (Fin 2 → ℂ)) (v : Fin 2 → ℂ) :
    pointOp swap.toLinearMap e (a v) =
      exchangeSign e.right a (pointOp swap.toLinearMap e v) := by
  rcases Int.units_eq_one_or e.right with hg | hg
  · simp [pointOp, hg]
  · simp [pointOp, hg, exchangeSign, LinearEquiv.conjAlgEquiv_apply, swap_symm, swap_swap]

/-- The plane `ℂ²`, on which its endomorphisms act and the group of order two exchanges the
coordinates. -/
def exchangeModule : GradedTwistedBundle pointTwist exchangeAlgebra where
  toTwistedBundle := pointBundle 2 swap.toLinearMap swap_swap
  grading := pointGradation 2 swap.toLinearMap swap_swap LinearMap.id (fun _ => rfl) fun _ => rfl
  moduleStructure :=
    { smul := fun _ => AlgHom.id ℂ (Module.End ℂ (Fin 2 → ℂ))
      toFun_smul := fun _ _ _ ha => end_smul ha
      continuous_smul := fun _ a => (continuous_pointMap a).comp continuous_subtype_val }
  op_smul e _ _ _ := pointOp_exchangeSign e

/-- An involution as an action of the Clifford algebra on one generator. -/
def cliffordAct {V : Type} [AddCommGroup V] [Module ℂ V] (γ : V →ₗ[ℂ] V) (h : ∀ v, γ (γ v) = v) :
    (Fin 2 → ℂ) →ₐ[ℂ] Module.End ℂ V :=
  AlgHom.ofLinearMap
    ((LinearMap.proj 0).smulRight ((2⁻¹ : ℂ) • (LinearMap.id + γ)) +
      (LinearMap.proj 1).smulRight ((2⁻¹ : ℂ) • (LinearMap.id - γ)))
    (LinearMap.ext fun v => by simp; module)
    fun a b => LinearMap.ext fun v => by
      simp only [LinearMap.add_apply, LinearMap.smulRight_apply, LinearMap.proj_apply, Pi.mul_apply,
        LinearMap.smul_apply, LinearMap.id_apply, LinearMap.sub_apply, Module.End.mul_apply,
        map_add, map_sub, map_smul, h]
      module

theorem cliffordAct_apply {V : Type} [AddCommGroup V] [Module ℂ V] (γ : V →ₗ[ℂ] V)
    (h : ∀ v, γ (γ v) = v) (a : Fin 2 → ℂ) (v : V) :
    cliffordAct γ h a v = ((a 0 + a 1) * 2⁻¹) • v + ((a 0 - a 1) * 2⁻¹) • γ v := by
  show a 0 • (2⁻¹ : ℂ) • (v + γ v) + a 1 • (2⁻¹ : ℂ) • (v - γ v) = _
  module

theorem cliffordAct_generator {V : Type} [AddCommGroup V] [Module ℂ V] (γ : V →ₗ[ℂ] V)
    (h : ∀ v, γ (γ v) = v) (v : V) : cliffordAct γ h ![1, -1] v = γ v := by
  rw [cliffordAct_apply]
  norm_num

/-- The group of order two conjugating `ℂ × ℂ`. -/
def conjSign : ℤˣ →* RingAut (Fin 2 → ℂ) where
  toFun g := if g = 1 then 1 else starRingAut
  map_one' := if_pos rfl
  map_mul' g k := by
    rcases Int.units_eq_one_or g with rfl | rfl <;>
      rcases Int.units_eq_one_or k with rfl | rfl <;> simp
    ext a i
    exact (star_star (a i)).symm

/-- The Clifford algebra on one generator is central simple. -/
theorem isCentralSimple_exchange : BrauerWall.IsCentralSimple
    (AlgebraTwist.superAlgebraOfInvolution exchange exchange.left_inv).grading := by
  classical
  let C := AlgebraTwist.superAlgebraOfInvolution exchange exchange.left_inv
  have hC : ∀ i, ∀ a : Fin 2 → ℂ, a ∈ C.grading i → a 1 = (-1 : ℂ) ^ i.val * a 0 :=
    fun i a ha => congrFun (AlgebraTwist.mem_involutionGrading.1 ha) 0
  refine ⟨inferInstanceAs (Nontrivial (Fin 2 → ℂ)), inferInstanceAs (Module.Finite ℂ (Fin 2 → ℂ)),
    fun I _ hI => or_iff_not_imp_left.2 fun h => ?_, fun i (z : Fin 2 → ℂ) hz h => ?_⟩
  · obtain ⟨a, ha, h₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
    obtain ⟨i, hi⟩ : ∃ i, (DirectSum.decompose C.grading a i : C.carrier) ≠ 0 := by
      by_contra! h
      exact h₀ ((DirectSum.sum_support_decompose C.grading a).symm.trans
        (Finset.sum_eq_zero fun i _ => h i))
    let b : Fin 2 → ℂ := (DirectSum.decompose C.grading a i : C.carrier)
    have hb : b 1 = (-1 : ℂ) ^ i.val * b 0 := hC i b (DirectSum.decompose C.grading a i).2
    have h₁ : b 0 ≠ 0 := fun h => hi (show b = 0 by
      ext j
      fin_cases j
      · exact h
      · exact hb.trans (by rw [h, mul_zero]; rfl))
    refine I.eq_top_of_isUnit_mem (hI i ha) ((Pi.isUnit_iff (x := b)).2 fun j => ?_)
    fin_cases j
    · exact h₁.isUnit
    · exact (hb.trans_ne (mul_ne_zero (pow_ne_zero _ (by norm_num)) h₁)).isUnit
  · obtain rfl | rfl := (by decide : ∀ i : ZMod 2, i = 0 ∨ i = 1) i
    · refine ⟨z 0, funext fun j : Fin 2 => ?_⟩
      fin_cases j
      · rfl
      · exact ((hC 0 z hz).trans (one_mul _)).symm
    · have h₁ : z 0 * z 0 = -(z 0 * z 0) :=
        (congrFun (h 1 z hz) 0).trans (by simp [ZMod.val_one]; rfl)
      have h₂ : z 0 = 0 := mul_self_eq_zero.1 (self_eq_neg.1 h₁)
      refine ⟨0, funext fun j : Fin 2 => ?_⟩
      fin_cases j
      · exact h₂.symm
      · exact ((hC 1 z hz).trans (by rw [h₂, mul_zero]; rfl)).symm

theorem conjSign_smul (g : ℤˣ) (z : ℂ) (b : Fin 2 → ℂ) :
    conjSign g (z • b) = signConj g z • conjSign g b := by
  rcases Int.units_eq_one_or g with rfl | rfl
  · rfl
  · exact star_smul z b

theorem conjSign_mem (g : ℤˣ) (i : ZMod 2) (b : Fin 2 → ℂ)
    (hb : b ∈ AlgebraTwist.involutionGrading exchange i) :
    conjSign g b ∈ AlgebraTwist.involutionGrading exchange i := by
  rcases Int.units_eq_one_or g with rfl | rfl
  · exact hb
  · refine AlgebraTwist.mem_involutionGrading.2
      ((congrArg (star : (Fin 2 → ℂ) → _) (AlgebraTwist.mem_involutionGrading.1 hb)).trans ?_)
    rw [star_smul, star_pow, star_neg, star_one]
    rfl

instance : Module.Finite ℂ
    (AlgebraTwist.superAlgebraOfInvolution exchange exchange.left_inv).carrier :=
  inferInstanceAs (Module.Finite ℂ (Fin 2 → ℂ))

/-- The Clifford algebra on one generator over a point, with an antilinear element of order two that
fixes the generator. -/
def realClifford : AlgebraTwist particleHoleTwist :=
  constAlgebra particleHoleTwist (AlgebraTwist.superAlgebraOfInvolution exchange exchange.left_inv)
    isCentralSimple_exchange conjSign conjSign_smul conjSign_mem
    fun _ hn => (congrArg conjSign (Subgroup.mem_bot.1 hn)).trans conjSign.map_one

/-- An involution that anticommutes with the generator is a gradation for it. -/
theorem cliffordAct_gradation {V : Type} [AddCommGroup V] [Module ℂ V] {γ η : V →ₗ[ℂ] V}
    (h : ∀ v, γ (γ v) = v) (hη : ∀ v, η (γ v) = -γ (η v)) {i : ZMod 2} {a : Fin 2 → ℂ}
    (ha : a ∈ AlgebraTwist.involutionGrading exchange i) (v : V) :
    η (cliffordAct γ h a v) = (-1 : ℂ) ^ i.val • cliffordAct γ h a (η v) := by
  have h₀ : a 1 = (-1 : ℂ) ^ i.val * a 0 := congrFun (AlgebraTwist.mem_involutionGrading.1 ha) 0
  rw [cliffordAct_apply, cliffordAct_apply, map_add, map_smul, map_smul, hη, h₀]
  obtain rfl | rfl := (by decide : ∀ i : ZMod 2, i = 0 ∨ i = 1) i
  · simp [ZMod.val_zero]
  · simp [ZMod.val_one]

theorem particleHoleOp_cliffordAct (e : RealExt) (a v : Fin 2 → ℂ) :
    particleHoleOp e (cliffordAct swap.toLinearMap swap_swap a v) =
      cliffordAct swap.toLinearMap swap_swap (conjSign e.right a) (particleHoleOp e v) := by
  rcases Int.units_eq_one_or e.right with hg | hg
  · simp [particleHoleOp, hg]
  · have hs : ∀ j, conjSign (-1) a j = starRingEnd ℂ (a j) := fun _ => rfl
    rw [cliffordAct_apply, cliffordAct_apply, hg, hs, hs]
    ext j
    fin_cases j <;> simp [particleHoleOp, hg, swap_apply, map_ofNat] <;> ring

/-- The plane of `particleHole`, on which the generator of the Clifford algebra exchanges the even
and the odd line, as a graded module. -/
def particleHoleClifford : GradedTwistedBundle particleHoleTwist realClifford where
  toTwistedBundle := particleHolePlane
  grading := particleHole.grading
  moduleStructure :=
    { smul := fun _ => cliffordAct swap.toLinearMap swap_swap
      toFun_smul := fun _ _ _ ha => cliffordAct_gradation swap_swap
        (fun v => neg_eq_iff_eq_neg.1 (swap_diagSign v).symm) ha
      continuous_smul := fun _ (a : Fin 2 → ℂ) => (continuous_pointMap
        (cliffordAct swap.toLinearMap swap_swap a)).comp continuous_subtype_val }
  op_smul e _ _ _ := particleHoleOp_cliffordAct e

/-! ### The sign rule for odd elements -/

section Koszul

/-- The automorphism of a graded algebra that multiplies the odd elements by a sign. -/
def signHom (C : TenfoldWay.SuperAlgebra ℂ) (s : ℤˣ) : C.carrier →ₐ[ℂ] C.carrier :=
  (DirectSum.toAlgebra ℂ (fun i => C.grading i)
    (fun i => ((s : ℤ) : ℂ) ^ i.val • (C.grading i).subtype) (by simp) fun {i j} a b => by
      have h : ((s : ℤ) : ℂ) ^ 2 = 1 := by
        rcases Int.units_eq_one_or s with rfl | rfl <;> simp
      change ((s : ℤ) : ℂ) ^ (i + j).val • (a * b : C.carrier) =
        (((s : ℤ) : ℂ) ^ i.val • (a : C.carrier)) * (((s : ℤ) : ℂ) ^ j.val • (b : C.carrier))
      rw [ZMod.val_add, ← pow_eq_pow_mod _ h, pow_add, smul_mul_smul_comm]).comp
    (DirectSum.decomposeAlgEquiv C.grading).toAlgHom

theorem signHom_apply {C : TenfoldWay.SuperAlgebra ℂ} (s : ℤˣ) {i : ZMod 2} {a : C.carrier}
    (ha : a ∈ C.grading i) : signHom C s a = ((s : ℤ) : ℂ) ^ i.val • a := by
  simp only [signHom, AlgHom.comp_apply, AlgEquiv.toAlgHom_apply, DirectSum.decomposeAlgEquiv_apply,
    DirectSum.decompose_of_mem _ ha, DirectSum.toAlgebra_apply]
  exact DirectSum.toSemiring_of _ _ _ i _

/-- Ring homomorphisms from a graded algebra agree if they do so on the even and odd elements. -/
theorem eq_of_homogeneous {C : TenfoldWay.SuperAlgebra ℂ} {M : Type} [AddCommMonoid M]
    {f g : C.carrier →+ M} (h : ∀ i, ∀ a ∈ C.grading i, f a = g a) (a : C.carrier) : f a = g a :=
  DirectSum.Decomposition.inductionOn C.grading (by simp) (fun {i} a => h i a a.2)
    (fun a b ha hb => by rw [map_add, map_add, ha, hb]) a

variable {τ : EquivariantTwist} (A : AlgebraTwist τ)

theorem act_sign (g : τ.sym) {x y : τ.space} (h : y = τ.act g x) (s : ℤˣ) (n : ℕ)
    (a : (A.fiber x).carrier) :
    A.act g h (((s : ℤ) : ℂ) ^ n • a) = ((s : ℤ) : ℂ) ^ n • A.act g h a := by
  rw [A.act_smul, map_pow, map_intCast]

theorem signHom_triv_symm (s : ℤˣ) (c : A.Chart) {x : τ.space} (hx : x ∈ A.dom c)
    (a : (A.model c).carrier) :
    signHom (A.fiber x) s ((A.triv c x hx).symm a) = (A.triv c x hx).symm (signHom _ s a) := by
  refine eq_of_homogeneous
    (f := AddMonoidHomClass.toAddMonoidHom ((signHom _ s).comp (A.triv c x hx).symm.toAlgHom))
    (g := AddMonoidHomClass.toAddMonoidHom ((A.triv c x hx).symm.toAlgHom.comp (signHom _ s)))
    (fun i a ha => ?_) a
  obtain ⟨b, hb, rfl⟩ := (A.map_grading c x hx i).ge ha
  refine (congrArg (signHom _ s) ((A.triv c x hx).symm_apply_apply b)).trans
    ((signHom_apply s hb).trans (Eq.symm ?_))
  exact (congrArg (A.triv c x hx).symm (signHom_apply s ha)).trans
    ((map_smul (A.triv c x hx).symm _ _).trans
      (congrArg _ ((A.triv c x hx).symm_apply_apply b)))

/-- The action of `g` on the algebras with one more sign if `g` and the element are odd. -/
def koszulAct (g : τ.sym) {x y : τ.space} (h : y = τ.act g x) :
    (A.fiber x).carrier →+* (A.fiber y).carrier :=
  (A.act g h).comp (signHom _ (τ.paritySign g)).toRingHom

theorem koszulAct_apply (g : τ.sym) {x y : τ.space} (h : y = τ.act g x) {i : ZMod 2}
    {a : (A.fiber x).carrier} (ha : a ∈ (A.fiber x).grading i) :
    koszulAct A g h a = ((τ.paritySign g : ℤ) : ℂ) ^ i.val • A.act g h a :=
  (congrArg (A.act g h) (signHom_apply _ ha)).trans (act_sign A g h _ _ a)

theorem koszulAct_mem (g : τ.sym) {x y : τ.space} (h : y = τ.act g x) (i : ZMod 2)
    (a : (A.fiber x).carrier) (ha : a ∈ (A.fiber x).grading i) :
    koszulAct A g h a ∈ (A.fiber y).grading i := by
  rw [koszulAct_apply A g h ha]
  exact Submodule.smul_mem _ _ (A.act_mem g h i a ha)

theorem koszulAct_mul (g k : τ.sym) {x y z : τ.space} (h : y = τ.act k x) (h' : z = τ.act g y)
    (h'' : z = τ.act (g * k) x) (a : (A.fiber x).carrier) :
    koszulAct A (g * k) h'' a = koszulAct A g h' (koszulAct A k h a) := by
  refine eq_of_homogeneous (f := (koszulAct A (g * k) h'').toAddMonoidHom)
    (g := ((koszulAct A g h').comp (koszulAct A k h)).toAddMonoidHom) (fun i a ha => ?_) a
  change koszulAct A (g * k) h'' a = koszulAct A g h' (koszulAct A k h a)
  rw [koszulAct_apply A _ _ (koszulAct_mem A k h i a ha), koszulAct_apply A _ _ ha,
    koszulAct_apply A _ _ ha, act_sign, A.act_mul g k h h', smul_smul, map_mul, ← mul_pow]
  push_cast
  rfl

theorem koszulAct_kernel (n : τ.sym) (hn : n ∈ τ.kernel) {x : τ.space} (h : x = τ.act n x)
    (a : (A.fiber x).carrier) : koszulAct A n h a = a := by
  refine (A.act_kernel n hn h _).trans ?_
  rw [τ.paritySign_kernel n hn]
  exact eq_of_homogeneous (f := (signHom (A.fiber x) 1 : _ →+ _)) (g := .id _)
    (fun i a ha => (signHom_apply 1 ha).trans (by simp)) a

/-- The bundle `A` of graded algebras with the action of the group in which the odd elements of the
group act on the odd elements of the algebras with one more sign. -/
def koszul : AlgebraTwist τ where
  __ := A.toGradedAlgebraBundle
  isCentralSimple := A.isCentralSimple
  act := koszulAct A
  act_smul g _ _ h z a :=
    (congrArg (A.act g h) (map_smul (signHom _ _) z a)).trans (A.act_smul g h z _)
  act_mem := koszulAct_mem A
  act_mul := koszulAct_mul A
  act_kernel := koszulAct_kernel A
  continuous_act g c c' a f := (A.continuous_act g c c' (signHom _ (τ.paritySign g) a) f).congr
    fun s => congrArg (fun b => f (A.triv c' _ s.2.2 (A.act g rfl b)))
      (signHom_triv_symm A _ c s.2.1 a).symm

end Koszul

end KTheory.TwistedSanity

end
