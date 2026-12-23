import Canon.AlgebraicTopology.Spectrum.Symmetric.TopologicalModel

open CategoryTheory MonoidalCategory CartesianMonoidalCategory HomotopicalAlgebra

universe u w

namespace TopologicalModelSanity

section SigmaCofibration

/-- Over `Σ0` (the trivial group) every action is trivial. -/
lemma rho_eq_id {V : Type*} [Category V] (X : Action V (Equiv.Perm (Fin 0)))
    (g : Equiv.Perm (Fin 0)) : X.ρ g = 𝟙 X.V := by
  rw [Subsingleton.elim g 1, map_one]
  rfl

/-- Over `Σ0` every map of underlying objects is equivariant. -/
def homOfPermZero {V : Type*} [Category V] {X Y : Action V (Equiv.Perm (Fin 0))}
    (f : X.V ⟶ Y.V) : X ⟶ Y :=
  ⟨f, fun g => by rw [rho_eq_id, rho_eq_id, Category.id_comp, Category.comp_id]⟩

open TopCat.modelCategoryQuillen in
/-- `Σ0` is the trivial group, so the `Σ0`-cofibrations are exactly the maps whose underlying map
is a Quillen cofibration of `T*`.
Catalogue: ht-def-n-cofibration. -/
theorem sigmaCofibrations_zero_iff {X Y : Action PointedCGWHTop.{u, w} (Equiv.Perm (Fin 0))}
    (f : X ⟶ Y) :
    PointedCGWHTop.sigmaCofibrations 0 f ↔ cofibrations PointedCGWHTop.{u, w} f.hom := by
  constructor
  · intro h E B p hp
    refine ⟨fun {a b} sq => ?_⟩
    have sq' : CommSq (homOfPermZero (X := X) (Y := Action.trivial _ E) a) f
        (homOfPermZero (X := Action.trivial _ E) (Y := Action.trivial _ B) p)
        (homOfPermZero (X := Y) (Y := Action.trivial _ B) b) := ⟨Action.Hom.ext sq.w⟩
    have := h (homOfPermZero (X := Action.trivial _ E) (Y := Action.trivial _ B) p) hp
    exact ⟨⟨⟨sq'.lift.hom, congrArg Action.Hom.hom sq'.fac_left,
      congrArg Action.Hom.hom sq'.fac_right⟩⟩⟩
  · intro h E B p hp
    refine ⟨fun {a b} sq => ?_⟩
    have sq' : CommSq a.hom f.hom p.hom b.hom := ⟨congrArg Action.Hom.hom sq.w⟩
    have := h p.hom hp
    exact ⟨⟨⟨homOfPermZero sq'.lift, Action.Hom.ext sq'.fac_left,
      Action.Hom.ext sq'.fac_right⟩⟩⟩

/-- `Σn`-cofibrations are closed under composition.
Catalogue: ht-def-n-cofibration. -/
theorem sigmaCofibrations_comp (n : ℕ) {X Y Z : Action PointedCGWHTop.{u, w} (Equiv.Perm (Fin n))}
    (f : X ⟶ Y) (g : Y ⟶ Z) (hf : PointedCGWHTop.sigmaCofibrations n f)
    (hg : PointedCGWHTop.sigmaCofibrations n g) : PointedCGWHTop.sigmaCofibrations n (f ≫ g) := by
  intro E B p hp
  have := hf p hp
  have := hg p hp
  infer_instance

/-- Over `Σ1` (the trivial group) every action is trivial. -/
lemma rho_eq_id_one {V : Type*} [Category V] (X : Action V (Equiv.Perm (Fin 1)))
    (g : Equiv.Perm (Fin 1)) : X.ρ g = 𝟙 X.V := by
  rw [Subsingleton.elim g 1, map_one]
  rfl

/-- Over `Σ1` every map of underlying objects is equivariant. -/
def homOfPermOne {V : Type*} [Category V] {X Y : Action V (Equiv.Perm (Fin 1))}
    (f : X.V ⟶ Y.V) : X ⟶ Y :=
  ⟨f, fun g => by rw [rho_eq_id_one, rho_eq_id_one, Category.id_comp, Category.comp_id]⟩

open TopCat.modelCategoryQuillen in
/-- `Σ1` is the trivial group too, so the `Σ1`-cofibrations are exactly the maps whose underlying
map is a Quillen cofibration of `T*`.
Catalogue: ht-def-n-cofibration. -/
theorem sigmaCofibrations_one_iff {X Y : Action PointedCGWHTop.{u, w} (Equiv.Perm (Fin 1))}
    (f : X ⟶ Y) :
    PointedCGWHTop.sigmaCofibrations 1 f ↔ cofibrations PointedCGWHTop.{u, w} f.hom := by
  constructor
  · intro h E B p hp
    refine ⟨fun {a b} sq => ?_⟩
    have sq' : CommSq (homOfPermOne (X := X) (Y := Action.trivial _ E) a) f
        (homOfPermOne (X := Action.trivial _ E) (Y := Action.trivial _ B) p)
        (homOfPermOne (X := Y) (Y := Action.trivial _ B) b) := ⟨Action.Hom.ext sq.w⟩
    have := h (homOfPermOne (X := Action.trivial _ E) (Y := Action.trivial _ B) p) hp
    exact ⟨⟨⟨sq'.lift.hom, congrArg Action.Hom.hom sq'.fac_left,
      congrArg Action.Hom.hom sq'.fac_right⟩⟩⟩
  · intro h E B p hp
    refine ⟨fun {a b} sq => ?_⟩
    have sq' : CommSq a.hom f.hom p.hom b.hom := ⟨congrArg Action.Hom.hom sq.w⟩
    have := h p.hom hp
    exact ⟨⟨⟨homOfPermOne sq'.lift, Action.Hom.ext sq'.fac_left,
      Action.Hom.ext sq'.fac_right⟩⟩⟩

end SigmaCofibration

section Stable

open SymmetricSpectrum

/-- Every identity of a topological symmetric spectrum is a stable equivalence.
Catalogue: ht-def-stable-equivalence-stable-fibration-stable-cofibration-for-t. -/
theorem stableEquivalences_id (X : SymmetricSpectrum.{u}) : stableEquivalences (𝟙 X) := by
  show SSet.SymmetricSpectrum.IsStableEquivalence (singFunctor.map (𝟙 X))
  rw [CategoryTheory.Functor.map_id]
  intro E _ _
  exact ⟨fun a => ⟨a, by rw [Category.id_comp]⟩,
    fun b b' h => by simpa only [Category.id_comp] using h⟩

/-- Stable cofibrations lift on the left against stable trivial fibrations (the lifting condition
with the stable cofibration on the left).
Catalogue: ht-def-stable-equivalence-stable-fibration-stable-cofibration-for-t. -/
theorem stableCofibrations_hasLiftingProperty {A B E Y : SymmetricSpectrum.{u}} {i : A ⟶ B}
    {p : E ⟶ Y} (hi : stableCofibrations i) (hp₁ : stableFibrations p)
    (hp₂ : stableEquivalences p) : HasLiftingProperty i p :=
  hi p ⟨hp₁, hp₂⟩

/-- Stable fibrations are closed under composition (`Sing` is a functor and right lifting
properties compose).
Catalogue: ht-def-stable-equivalence-stable-fibration-stable-cofibration-for-t. -/
theorem stableFibrations_comp {X Y Z : SymmetricSpectrum.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    (hf : stableFibrations f) (hg : stableFibrations g) : stableFibrations (f ≫ g) := by
  intro A B i hi
  show HasLiftingProperty i (singFunctor.map (f ≫ g))
  rw [CategoryTheory.Functor.map_comp]
  have := hf i hi
  have := hg i hi
  infer_instance

/-- The trivial topological symmetric spectrum `∗`, every level the one-point space. -/
def trivialSpectrum : SymmetricSpectrum.{u} where
  X _ := PUnit
  cg _ := inferInstance
  wh _ _ _ := Set.Subsingleton.isClosed fun _ _ _ _ => rfl
  base _ := PUnit.unit
  act _ := 1
  act_base _ _ := rfl
  σ _ _ _ := PUnit.unit
  kcont_σ _ := (continuous_const (y := PUnit.unit)).continuousGeneratedBy
  σ_base _ _ := rfl
  σ_infty _ _ := rfl
  equivariant _ _ _ _ _ _ := rfl

/-- The unique map `∗ → X`, levelwise the basepoint. -/
def fromTrivialSpectrum (X : SymmetricSpectrum.{u}) : trivialSpectrum.{u} ⟶ X :=
  ⟨fun n => ContinuousMap.const _ (X.base n), fun _ => rfl, fun n γ _ => (X.act_base n γ).symm,
    fun n _ t => (X.σ_base n t).symm⟩

/-- Maps out of `∗` are unique (each is levelwise the basepoint). -/
theorem trivialSpectrum_hom_ext {X : SymmetricSpectrum.{u}} (f g : trivialSpectrum.{u} ⟶ X) :
    f = g :=
  Hom.ext (funext fun n => ContinuousMap.ext fun _ => (f.base n).trans (g.base n).symm)

/-- Degenerate case: the trivial spectrum `∗` is stably cofibrant (`∗ → ∗` is an identity).
Catalogue: ht-def-stable-equivalence-stable-fibration-stable-cofibration-for-t. -/
theorem isStablyCofibrant_trivialSpectrum : IsStablyCofibrant trivialSpectrum.{u} :=
  fun E _ _ _ _ => ⟨fromTrivialSpectrum E, trivialSpectrum_hom_ext _ _⟩

/-- Characterisation: `A` is stably cofibrant iff `∗ → A` is a stable cofibration.
Catalogue: ht-def-stable-equivalence-stable-fibration-stable-cofibration-for-t. -/
theorem isStablyCofibrant_iff_stableCofibrations (A : SymmetricSpectrum.{u}) :
    IsStablyCofibrant A ↔ stableCofibrations (fromTrivialSpectrum A) := by
  constructor
  · intro hA E B p hp
    refine ⟨fun {f g} sq => ?_⟩
    obtain ⟨h, hh⟩ := hA p hp g
    exact ⟨⟨⟨h, trivialSpectrum_hom_ext _ _, hh⟩⟩⟩
  · intro hA E B p hp g
    have := hA p hp
    have sq : CommSq (fromTrivialSpectrum E) (fromTrivialSpectrum A) p g :=
      ⟨trivialSpectrum_hom_ext _ _⟩
    exact ⟨sq.lift, sq.fac_right⟩

open SSet in
/-- Precomposition of a simplicial homotopy. -/
noncomputable def homotopyPrecomp {W P K : SSet.{u}} (s : W ⟶ P) {a b : P ⟶ K}
    (H : SSet.Homotopy a b) : SSet.Homotopy (s ≫ a) (s ≫ b) :=
  RelativeMorphism.Homotopy.precomp H (RelativeMorphism.botEquiv.symm s)
    (Subcomplex.isInitialBot.hom_ext _ _)

/-- `homotopyPrecomp s H` is `s ▷ Δ[1]` followed by `H`. -/
theorem homotopyPrecomp_h {W P K : SSet.{u}} (s : W ⟶ P) {a b : P ⟶ K}
    (H : SSet.Homotopy a b) : (homotopyPrecomp s H).h = s ▷ _ ≫ H.h := rfl

/-- Precomposition of a homotopy of maps of simplicial symmetric spectra. -/
noncomputable def precompHomotopy {A' A X : SSet.SymmetricSpectrum.{u}} (k : A' ⟶ A)
    {f g : A ⟶ X} (H : SSet.SymmetricSpectrum.Homotopy f g) :
    SSet.SymmetricSpectrum.Homotopy (k ≫ f) (k ≫ g) where
  app n := homotopyPrecomp (SSet.SymmetricSpectrum.Hom.app k n) (H.app n)
  base n := by
    simp only [homotopyPrecomp_h]
    rw [← comp_whiskerRight_assoc, SSet.SymmetricSpectrum.Hom.base, H.base]
  act n γ := by
    simp only [homotopyPrecomp_h]
    rw [← comp_whiskerRight_assoc, SSet.SymmetricSpectrum.Hom.act, comp_whiskerRight_assoc,
      H.act, Category.assoc]
  σ n := by
    simp only [homotopyPrecomp_h, comp_whiskerRight, Category.assoc, H.σ]
    rw [← comp_whiskerRight_assoc (A'.σ n), SSet.SymmetricSpectrum.Hom.σ, comp_whiskerRight]
    simp only [← Category.assoc]
    congr 1

/-- Every isomorphism of topological symmetric spectra is a stable equivalence.
Catalogue: ht-def-stable-equivalence-stable-fibration-stable-cofibration-for-t. -/
theorem stableEquivalences_of_isIso {A B : SymmetricSpectrum.{u}} (f : A ⟶ B) [IsIso f] :
    stableEquivalences f := by
  show SSet.SymmetricSpectrum.IsStableEquivalence (singFunctor.map f)
  intro E _ _
  refine ⟨fun a => ⟨inv (singFunctor.map f) ≫ a, by rw [IsIso.hom_inv_id_assoc]⟩,
    fun b b' h => ?_⟩
  have e := congrArg (Quot.lift (fun c => (Quot.mk _ (inv (singFunctor.map f) ≫ c) :
    SSet.SymmetricSpectrum.HomotopyClasses _ E))
      (fun _ _ ⟨H⟩ => Quot.sound ⟨precompHomotopy _ H⟩)) h
  simpa only [IsIso.inv_hom_id_assoc] using e

/-- The identity map is a weak homotopy equivalence. -/
lemma isWeakHomotopyEquiv_id (X : Type u) [TopologicalSpace X] :
    (ContinuousMap.id X).IsWeakHomotopyEquiv := by
  refine ⟨Function.bijective_iff_has_inverse.2 ⟨id, fun q => ?_, fun q => ?_⟩, fun n x =>
    Function.bijective_iff_has_inverse.2 ⟨id, fun q => ?_, fun q => ?_⟩⟩
  · induction q
    rfl
  · induction q
    rfl
  · exact Quotient.inductionOn q fun _ => rfl
  · exact Quotient.inductionOn q fun _ => rfl

/-- The identity of a stably cofibrant topological symmetric spectrum is a candidate stable
equivalence: it is its own cofibrant approximation, and `Map(id, X)` is the identity.
Catalogue: ht-def-candidate-stable-equivalence-for-topological-symmetric-spect. -/
theorem isCandidateStableEquivalence_id (X : SymmetricSpectrum.{u}) (hX : IsStablyCofibrant X) :
    IsCandidateStableEquivalence (𝟙 X) :=
  ⟨X, X, 𝟙 X, 𝟙 X, 𝟙 X, hX, hX, fun n => isWeakHomotopyEquiv_id (X.X n),
    fun n => isWeakHomotopyEquiv_id (X.X n), rfl,
    fun Y _ => isWeakHomotopyEquiv_id (MapSpace X Y)⟩

/-- The identity of the trivial spectrum `∗` is a candidate stable equivalence (no hypothesis).
Catalogue: ht-def-candidate-stable-equivalence-for-topological-symmetric-spect. -/
theorem isCandidateStableEquivalence_id_trivialSpectrum :
    IsCandidateStableEquivalence (𝟙 trivialSpectrum.{u}) :=
  isCandidateStableEquivalence_id _ isStablyCofibrant_trivialSpectrum

/-- A map with a two-sided inverse is a weak homotopy equivalence. -/
theorem isWeakHomotopyEquiv_of_inverse {A B : Type*} [TopologicalSpace A]
    [TopologicalSpace B] (f : C(A, B)) (g : C(B, A)) (hgf : ∀ x, g (f x) = x)
    (hfg : ∀ y, f (g y) = y) : f.IsWeakHomotopyEquiv := by
  refine ⟨⟨?_, ?_⟩, fun k a => ⟨?_, ?_⟩⟩
  · rintro ⟨x⟩ ⟨y⟩ h
    obtain ⟨γ⟩ := Quotient.exact h
    exact Quotient.sound ⟨(γ.map g.continuous).cast (hgf x).symm (hgf y).symm⟩
  · rintro ⟨y⟩
    exact ⟨ZerothHomotopy.mk (g y), congrArg ZerothHomotopy.mk (hfg y)⟩
  · rintro ⟨p⟩ ⟨q⟩ h
    obtain ⟨H⟩ := Quotient.exact h
    refine Quotient.sound ⟨(H.compContinuousMap g).cast ?_ ?_⟩ <;>
      exact ContinuousMap.ext fun t => hgf _
  · rintro ⟨p⟩
    exact ⟨Quot.mk _ ⟨g.comp p.1, fun t ht => (congrArg g (p.2 t ht)).trans (hgf a)⟩,
      congrArg (Quot.mk _) (GenLoop.ext _ _ fun t => hfg _)⟩

/-- Every isomorphism between stably cofibrant topological symmetric spectra is a candidate
stable equivalence: it is its own cofibrant approximation, and `Map(f, X)` is a homeomorphism.
Catalogue: ht-def-candidate-stable-equivalence-for-topological-symmetric-spect. -/
theorem isCandidateStableEquivalence_of_isIso {A B : SymmetricSpectrum.{u}} (f : A ⟶ B)
    [IsIso f] (hA : IsStablyCofibrant A) (hB : IsStablyCofibrant B) :
    IsCandidateStableEquivalence f :=
  ⟨A, B, f, 𝟙 A, 𝟙 B, hA, hB, fun n => isWeakHomotopyEquiv_id (A.X n),
    fun n => isWeakHomotopyEquiv_id (B.X n), by rw [Category.comp_id, Category.id_comp],
    fun X _ => isWeakHomotopyEquiv_of_inverse _ (MapSpace.precomp (inv f) X)
      (fun g => IsIso.inv_hom_id_assoc f g) (fun g => IsIso.hom_inv_id_assoc f g)⟩

end Stable

section StronglyInjective

namespace RightModuleSanity

open SSet.SymmetricRingSpectrum

variable {R : SSet.SymmetricRingSpectrum.{u}}

variable (R) in
/-- The trivial right `R`-module, every level the one-point simplicial set. -/
def trivialModule : R.RightModule where
  M _ := 𝟙_ SSet.{u}
  base _ := 𝟙 _
  act _ := 1
  act_base _ _ := toUnit_unique _ _
  action _ _ _ _ := toUnit _
  action_base_left _ _ _ _ := toUnit_unique _ _
  action_base_right _ _ _ _ := toUnit_unique _ _
  action_equivariant _ _ _ _ _ _ := toUnit_unique _ _
  action_assoc _ _ _ := toUnit_unique _ _
  action_unit _ := toUnit_unique _ _

/-- The trivial (one-point) module is strongly injective: the constant map extends anything.
Catalogue: ht-def-strongly-injective-module-over-a-symmetric-ring-spectrum. -/
theorem trivialModule_isStronglyInjective : (trivialModule R).IsStronglyInjective := by
  intro A B i _ _ g
  exact ⟨⟨fun _ => toUnit _, fun _ => toUnit_unique _ _, fun _ _ => toUnit_unique _ _,
    fun _ _ _ _ => toUnit_unique _ _⟩, fun _ => toUnit_unique _ _⟩

/-- A retract of a strongly injective module is strongly injective.
Catalogue: ht-def-strongly-injective-module-over-a-symmetric-ring-spectrum. -/
theorem isStronglyInjective_of_retract {M N : R.RightModule} (s : RightModule.Hom M N)
    (r : RightModule.Hom N M) (hsr : ∀ n, s.app n ≫ r.app n = 𝟙 _)
    (hN : N.IsStronglyInjective) : M.IsStronglyInjective := by
  intro A B i hmono hwe g
  obtain ⟨h, hh⟩ := hN i hmono hwe (show A ⟶ N from g ≫ s)
  refine ⟨show B ⟶ M from h ≫ r, fun n => ?_⟩
  change i.app n ≫ h.app n ≫ r.app n = g.app n
  rw [← Category.assoc, hh n]
  change (g.app n ≫ s.app n) ≫ r.app n = g.app n
  rw [Category.assoc, hsr n, Category.comp_id]

variable (R) in
/-- `R` as a right module over itself (`R_R`), the action being the multiplication
`μₙ,ₘ : Rₙ ∧ Rₘ → Rₙ₊ₘ` (Schwede, Symmetric spectra, §1, after Definition 1.5). -/
def regularModule : R.RightModule where
  M := R.R
  base := R.base
  act := R.act
  act_base := R.act_base
  action := R.μ
  action_base_left := R.μ_base_left
  action_base_right := R.μ_base_right
  action_equivariant := R.μ_equivariant
  action_assoc := R.μ_assoc
  action_unit := R.μ_unit_right

variable (R) in
/-- The product `M × N` of two right `R`-modules: levels `Mₙ × Nₙ`, diagonal
`Σn`-actions, and `R` acting on both factors. -/
def prodModule (M N : R.RightModule) : R.RightModule where
  M n := M.M n ⊗ N.M n
  base n := lift (M.base n) (N.base n)
  act n :=
    { toFun := fun γ => tensorIso (M.act n γ) (N.act n γ)
      map_one' := by
        rw [map_one, map_one]
        exact Iso.ext (MonoidalCategory.id_tensorHom_id _ _)
      map_mul' := fun γ τ => by
        rw [map_mul, map_mul]
        exact Iso.ext (MonoidalCategory.tensorHom_comp_tensorHom _ _ _ _).symm }
  act_base n γ := by
    ext k z
    · exact ConcreteCategory.congr_hom (NatTrans.congr_app (M.act_base n γ) k) z
    · exact ConcreteCategory.congr_hom (NatTrans.congr_app (N.act_base n γ) k) z
  action n m k h := lift ((fst _ _ ▷ R.R m) ≫ M.action n m k h)
    ((snd _ _ ▷ R.R m) ≫ N.action n m k h)
  action_base_left n m k h := by
    ext j ⟨u, r⟩
    · exact ConcreteCategory.congr_hom (NatTrans.congr_app (M.action_base_left n m k h) j) ⟨u, r⟩
    · exact ConcreteCategory.congr_hom (NatTrans.congr_app (N.action_base_left n m k h) j) ⟨u, r⟩
  action_base_right n m k h := by
    ext j ⟨⟨x, y⟩, u⟩
    · exact ConcreteCategory.congr_hom (NatTrans.congr_app (M.action_base_right n m k h) j) ⟨x, u⟩
    · exact ConcreteCategory.congr_hom (NatTrans.congr_app (N.action_base_right n m k h) j) ⟨y, u⟩
  action_equivariant n m k h γ τ := by
    ext j ⟨⟨x, y⟩, r⟩
    · exact ConcreteCategory.congr_hom
        (NatTrans.congr_app (M.action_equivariant n m k h γ τ) j) ⟨x, r⟩
    · exact ConcreteCategory.congr_hom
        (NatTrans.congr_app (N.action_equivariant n m k h γ τ) j) ⟨y, r⟩
  action_assoc n m p := by
    ext j ⟨⟨⟨x, y⟩, r⟩, s⟩
    · exact ConcreteCategory.congr_hom (NatTrans.congr_app (M.action_assoc n m p) j) ⟨⟨x, r⟩, s⟩
    · exact ConcreteCategory.congr_hom (NatTrans.congr_app (N.action_assoc n m p) j) ⟨⟨y, r⟩, s⟩
  action_unit n := by
    ext j ⟨⟨x, y⟩, u⟩
    · exact ConcreteCategory.congr_hom (NatTrans.congr_app (M.action_unit n) j) ⟨x, u⟩
    · exact ConcreteCategory.congr_hom (NatTrans.congr_app (N.action_unit n) j) ⟨y, u⟩

/-- The diagonal homomorphism `M → M × M`, `x ↦ (x, x)`. -/
def diagHom (M : R.RightModule) : M ⟶ prodModule R M M where
  app _ := lift (𝟙 _) (𝟙 _)
  base _ := rfl
  act _ _ := rfl
  action _ _ _ _ := rfl

/-- The simplicial sphere spectrum `S` (`Sₙ = Δ[1]ⁿ/∂`) as a right module over itself, the
action being the concatenation multiplication of `S`.
See more: Schwede, Symmetric spectra, Exercise E.IV.14; §1 (the free module `R` over `R`).
Catalogue: ht-def-strongly-injective-module-over-a-symmetric-ring-spectrum. -/
noncomputable def sphereModule :
    SSet.SymmetricRingSpectrum.sphereSpectrum.{u}.RightModule :=
  regularModule _

/-- The diagonal homomorphism `S → S × S`, `x ↦ (x, x)`, of right modules over the sphere
spectrum, from the regular module `S_S` to the product `S_S × S_S`: neither an identity nor
constant at the basepoint.
See more: Schwede, Symmetric spectra, Exercise E.IV.14; §1 (the free module `R` over `R`).
Catalogue: ht-def-strongly-injective-module-over-a-symmetric-ring-spectrum. -/
noncomputable def sphereDiagHom :
    RightModule.Hom sphereModule.{u} (prodModule _ sphereModule.{u} sphereModule.{u}) :=
  diagHom _

end RightModuleSanity

end StronglyInjective

end TopologicalModelSanity
