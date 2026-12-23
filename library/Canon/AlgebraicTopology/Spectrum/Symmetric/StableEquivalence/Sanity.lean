import Canon.AlgebraicTopology.Spectrum.Symmetric.StableEquivalence

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial

universe u v w

namespace CategoryTheory.NatTrans.Sanity

/-- The discrete two-point space as a one-object diagram of spaces. -/
abbrev boolDiagram : Discrete PUnit.{1} ⥤ TopCat.{0} := (Functor.const _).obj (TopCat.of Bool)

/-- The swap `Bool → Bool` as an endomorphism of `boolDiagram`. -/
def swapBool : boolDiagram ⟶ boolDiagram :=
  (Functor.const _).map (TopCat.ofHom ⟨not, continuous_of_discreteTopology⟩)

/-- Non-instance: the identity and the swap of the discrete two-point diagram are not homotopic
(a homotopy from `f` must end at `g`, and `[0, 1]` is connected).
Catalogue: ht-def-homotopy-of-maps. -/
theorem not_homotopy_id_swapBool : IsEmpty (Homotopy (𝟙 boolDiagram) swapBool) := by
  refine ⟨fun H => ?_⟩
  have hc : @Continuous unitInterval Bool _ _ fun t => H.app ⟨⟨⟩⟩ (t, true) :=
    (H.app ⟨⟨⟩⟩).continuous.comp (continuous_id.prodMk continuous_const)
  have h := PreconnectedSpace.constant inferInstance hc (x := 0) (y := 1)
  simp only [ContinuousMap.Homotopy.apply_zero, ContinuousMap.Homotopy.apply_one] at h
  change true = false at h
  exact Bool.noConfusion h

/-- Characterisation: on a constant diagram, a self-homotopy of the identity is the same homotopy
at the source and at the target of every morphism of the index category (naturality in `c`).
Catalogue: ht-def-homotopy-of-maps. -/
theorem homotopy_const_app_eq {C : Type u} [Category.{u} C] (Z : TopCat.{u}) {c d : C}
    (φ : c ⟶ d) (H : Homotopy (𝟙 ((Functor.const C).obj Z)) (𝟙 _)) (t : unitInterval) (z : Z) :
    H.app c (t, z) = H.app d (t, z) :=
  H.naturality φ t z

/-- Admission: every morphism of diagrams of spaces is homotopic to itself through the constant
homotopy `(t, x) ↦ f_c(x)`.
Catalogue: ht-def-homotopy-of-maps. -/
theorem nonempty_homotopy_refl {C : Type u} [Category.{v} C] {X Y : C ⥤ TopCat.{w}}
    (f : X ⟶ Y) : Nonempty (Homotopy f f) :=
  ⟨{ app := fun _ => ContinuousMap.Homotopy.refl _
     naturality := fun _ _ _ _ _ => by simp }⟩

end CategoryTheory.NatTrans.Sanity

namespace SSet.SymmetricSpectrum.Sanity

variable {A B X : SSet.SymmetricSpectrum.{u}}

/-- The unique morphism `X → ∗` to the trivial spectrum. -/
def toTrivial (X : SSet.SymmetricSpectrum.{u}) : X ⟶ trivial.{u} where
  app _ := toUnit _
  base _ := toUnit_unique _ _
  act _ _ := toUnit_unique _ _
  σ _ := toUnit_unique _ _

/-- A morphism out of the trivial spectrum is `fromTrivial`. -/
theorem fromTrivial_unique (f : trivial.{u} ⟶ X) : f = fromTrivial X := by
  apply Hom.ext; funext n; exact (Category.id_comp _).symm.trans (Hom.base f n)

/-- Agreement: a homotopy of spectra is levelwise a Mathlib simplicial homotopy starting at `fₙ`
(vertex `0`) and ending at `gₙ` (vertex `1`).
Catalogue: ht-def-homotopy-of-maps-2. -/
theorem homotopy_ends {f g : A ⟶ X} (H : Homotopy f g) (n : ℕ) :
    SSet.ι₀ ≫ (H.app n).h = Hom.app f n ∧ SSet.ι₁ ≫ (H.app n).h = Hom.app g n :=
  ⟨(H.app n).h₀, (H.app n).h₁⟩

/-- Every morphism is homotopic to itself through the constant homotopy `(a, t) ↦ f(a)`; this
fails if the structure-map condition confuses the cylinder and the suspension coordinates.
Catalogue: ht-def-homotopy-of-maps-2. -/
theorem homotopy_refl (f : A ⟶ X) : Nonempty (Homotopy f f) :=
  ⟨{ app := fun n => RelativeMorphism.Homotopy.refl _
     base := fun n => by
       change (A.base n ▷ Δ[1]) ≫ fst _ _ ≫ Hom.app f n = _
       rw [whiskerRight_fst_assoc, Hom.base]
       exact congrArg (· ≫ X.base n) (toUnit_unique _ _)
     act := fun n γ => by
       change ((A.act n γ).hom ▷ Δ[1]) ≫ fst _ _ ≫ Hom.app f n =
         (fst _ _ ≫ Hom.app f n) ≫ (X.act n γ).hom
       rw [whiskerRight_fst_assoc, Hom.act, Category.assoc]
     σ := fun n => by
       change ((fst _ _ ≫ Hom.app f n) ▷ Δ[1]) ≫ X.σ n =
         _ ≫ (A.σ n ▷ Δ[1]) ≫ fst _ _ ≫ Hom.app f (n + 1)
       rw [comp_whiskerRight, Category.assoc, whiskerRight_fst_assoc, lift_fst_assoc, Hom.σ]
       congr 1 }⟩

/-- Degenerate case: `[∗, X]` is a single point, `∗` the trivial spectrum.
Catalogue: ht-not-set-of-homotopy-classes-a-x. -/
theorem homotopyClasses_trivial_subsingleton (X : SSet.SymmetricSpectrum.{u}) :
    Subsingleton (HomotopyClasses trivial.{u} X) :=
  ⟨fun a b => Quot.induction_on₂ a b fun f g => by rw [fromTrivial_unique f, fromTrivial_unique g]⟩

/-- Homotopic morphisms have the same class in `[A, X]`.
Catalogue: ht-not-set-of-homotopy-classes-a-x. -/
theorem homotopyClasses_eq_of_homotopy {f g : A ⟶ X} (H : Homotopy f g) :
    (Quot.mk _ f : HomotopyClasses A X) = Quot.mk _ g :=
  Quot.sound ⟨H⟩

/-- The levels of `boolZero`, the constant simplicial set on two points in level `0` and
the point above. -/
def boolZeroLevel (n : ℕ) : SSet.{u} :=
  match n with
  | 0 => (Functor.const SimplexCategoryᵒᵖ).obj (ULift.{u} Bool)
  | _ + 1 => 𝟙_ SSet.{u}

/-- The basepoints of `boolZero` (`false` in level `0`). -/
def boolZeroBase (n : ℕ) : 𝟙_ SSet.{u} ⟶ boolZeroLevel.{u} n :=
  match n with
  | 0 => SSet.const (show ULift.{u} Bool from ⟨false⟩)
  | _ + 1 => 𝟙 _

/-- The spectrum with `X₀` the constant simplicial set on the pointed set
`{false, true}` and `Xₙ = ∗` for `n ≥ 1`, trivial actions and structure maps. -/
def boolZero : SSet.SymmetricSpectrum.{u} where
  X := boolZeroLevel
  base := boolZeroBase
  act _ := 1
  act_base _ _ := Category.comp_id _
  σ _ := toUnit _
  σ_base _ := toUnit_unique _ _
  σ_boundary _ := toUnit_unique _ _
  equivariant n m γ τ k x v := by
    cases m with
    | zero => rfl
    | succ m => exact SSet.yonedaEquiv.symm.injective (toUnit_unique _ _)

/-- A simplicial homotopy into a constant simplicial set agrees with its ends on
vertices (the two faces of a `1`-simplex of a constant simplicial set coincide). -/
theorem homotopy_const_vertex {K : SSet.{u}} {S : Type u}
    {a b : K ⟶ (Functor.const SimplexCategoryᵒᵖ).obj S} (H : SSet.Homotopy a b)
    (x : K _⦋0⦌) : a.app _ x = b.app _ x := by
  have H' := H.toSimplicialObjectHomotopy
  have h₀ := ConcreteCategory.congr_hom (H'.h_last_comp_δ_last 0) x
  have h₁ := ConcreteCategory.congr_hom (H'.h_zero_comp_δ_zero 0) x
  exact h₀.symm.trans h₁

/-- The value of an endomorphism of `boolZero` at the non-base vertex of level `0`. -/
def vertexValue (f : boolZero.{u} ⟶ boolZero.{u}) : ULift.{u} Bool :=
  (Hom.app f 0).app _ (show (boolZero.{u}.X 0) _⦋0⦌ from ⟨true⟩)

/-- `vertexValue` is invariant under homotopy. -/
theorem vertexValue_eq_of_homotopy {f g : boolZero.{u} ⟶ boolZero.{u}} (H : Homotopy f g) :
    vertexValue f = vertexValue g :=
  homotopy_const_vertex (H.app 0) _

/-- `vertexValue` separates the identity from `boolZero → ∗ → boolZero`. -/
theorem vertexValue_id_ne :
    vertexValue (𝟙 boolZero.{u}) ≠ vertexValue (toTrivial boolZero ≫ fromTrivial boolZero) := by
  change (⟨true⟩ : ULift.{u} Bool) ≠ ⟨false⟩
  simp

/-- Non-instance: the identity of `boolZero` is not homotopic to `boolZero → ∗ → boolZero` (a
level-`0` homotopy into a constant simplicial set is constant along `Δ[1]`).
Catalogue: ht-def-homotopy-of-maps-2. -/
theorem isEmpty_homotopy_id_boolZero :
    IsEmpty (Homotopy (𝟙 boolZero.{u}) (toTrivial boolZero ≫ fromTrivial boolZero)) :=
  ⟨fun H => vertexValue_id_ne (vertexValue_eq_of_homotopy H)⟩

/-- Non-collapse: `[boolZero, boolZero]` has two distinct classes, those of the identity and of
`boolZero → ∗ → boolZero` (`vertexValue` descends to the generated relation).
Catalogue: ht-not-set-of-homotopy-classes-a-x. -/
theorem nontrivial_homotopyClasses_boolZero :
    Nontrivial (HomotopyClasses boolZero.{u} boolZero) := by
  refine ⟨Quot.mk _ (𝟙 _), Quot.mk _ (toTrivial boolZero ≫ fromTrivial boolZero), fun h => ?_⟩
  exact vertexValue_id_ne
    (congrArg (Quot.lift vertexValue fun _ _ ⟨H⟩ => vertexValue_eq_of_homotopy H) h)

/-- Precomposition of a simplicial homotopy. -/
noncomputable def homotopyPrecomp {W P K : SSet.{u}} (s : W ⟶ P) {a b : P ⟶ K}
    (H : SSet.Homotopy a b) : SSet.Homotopy (s ≫ a) (s ≫ b) :=
  RelativeMorphism.Homotopy.precomp H (RelativeMorphism.botEquiv.symm s)
    (Subcomplex.isInitialBot.hom_ext _ _)

/-- Precomposition preserves the equivalence relation generated by homotopy. -/
theorem eqvGen_precomp {W P K : SSet.{u}} (s : W ⟶ P) {a b : P ⟶ K}
    (h : Relation.EqvGen (fun a b : P ⟶ K ↦ Nonempty (SSet.Homotopy a b)) a b) :
    Relation.EqvGen (fun a b : W ⟶ K ↦ Nonempty (SSet.Homotopy a b)) (s ≫ a) (s ≫ b) := by
  induction h with
  | rel a b hab => exact .rel _ _ (hab.map (homotopyPrecomp s))
  | refl => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂

/-- `homotopyPrecomp s H` is `s ▷ Δ[1]` followed by `H`. -/
theorem homotopyPrecomp_h {W P K : SSet.{u}} (s : W ⟶ P) {a b : P ⟶ K}
    (H : SSet.Homotopy a b) : (homotopyPrecomp s H).h = s ▷ _ ≫ H.h := rfl

/-- Precomposition of a homotopy of symmetric-spectrum morphisms. -/
noncomputable def precompHomotopy {A' : SSet.SymmetricSpectrum.{u}} (k : A' ⟶ A) {f g : A ⟶ X}
    (H : Homotopy f g) : Homotopy (k ≫ f) (k ≫ g) where
  app n := homotopyPrecomp (Hom.app k n) (H.app n)
  base n := by
    simp only [homotopyPrecomp_h]
    rw [← comp_whiskerRight_assoc, Hom.base, H.base]
  act n γ := by
    simp only [homotopyPrecomp_h]
    rw [← comp_whiskerRight_assoc, Hom.act, comp_whiskerRight_assoc, H.act, Category.assoc]
  σ n := by
    simp only [homotopyPrecomp_h, comp_whiskerRight, Category.assoc, H.σ]
    rw [← comp_whiskerRight_assoc (A'.σ n), Hom.σ, comp_whiskerRight]
    simp only [← Category.assoc]
    congr 1

/-- The induced map `[f, X] : [B, X] → [A, X]` on homotopy classes. -/
noncomputable def precompClass (f : A ⟶ B) : HomotopyClasses B X → HomotopyClasses A X :=
  Quot.lift (fun b => (Quot.mk _ (f ≫ b) : HomotopyClasses A X))
    (fun _ _ ⟨H⟩ => Quot.sound ⟨precompHomotopy f H⟩)

/-- A map `f : P → Q` with a map `r : Q → P` is a weak equivalence when `P` and `Q` have
only one endomorphism each. -/
theorem isWeakEquivalence_of_unique {P Q : SSet.{u}} (f : P ⟶ Q) (r : Q ⟶ P)
    (hP : ∀ a b : P ⟶ P, a = b) (hQ : ∀ a b : Q ⟶ Q, a = b) : IsWeakEquivalence f := by
  intro K _
  refine ⟨fun g => ⟨r ≫ g, ?_⟩, fun h h' hh => ?_⟩
  · rw [← Category.assoc, hP (f ≫ r) (𝟙 P), Category.id_comp]; exact .refl _
  · have e := eqvGen_precomp r hh
    rwa [← Category.assoc, ← Category.assoc, hQ (r ≫ f) (𝟙 Q), Category.id_comp,
      Category.id_comp] at e

/-- Maps into the loop simplicial set of the point are unique. -/
theorem loopLevel_unit_hom_ext {Z : SSet.{u}} (y : 𝟙_ SSet.{u} ⟶ 𝟙_ SSet.{u})
    (a b : Z ⟶ loopLevel (𝟙_ SSet.{u}) y) : a = b := by
  ext k z
  exact Subtype.ext (toUnit_unique _ _)

/-- Characterisation: every simplex of `ΩK` is a based loop, constant at the basepoint on
`Δ[k] ⊗ ∂Δ[1]`.
Catalogue: ht-def-spectrum-16. -/
theorem loopLevel_boundary {K : SSet.{u}} (y : 𝟙_ SSet.{u} ⟶ K) {k : SimplexCategoryᵒᵖ}
    (l : (loopLevel K y).obj k) :
    (SSet.stdSimplex.obj k.unop ◁ (∂Δ[1]).ι) ≫ l.1 = toUnit _ ≫ y :=
  l.2

/-- Degenerate case: the trivial spectrum is an Ω-spectrum.
Catalogue: ht-def-spectrum-16. -/
theorem isOmegaSpectrum_trivial : IsOmegaSpectrum trivial.{u} := by
  intro n
  refine ⟨?_, isWeakEquivalence_of_unique _ (toUnit _) (fun a b => toUnit_unique a b)
    (fun a b => loopLevel_unit_hom_ext _ a b)⟩
  show KanComplex (𝟙_ SSet.{u})
  have : IsIso (Limits.terminal.from (𝟙_ SSet.{u})) :=
    Limits.isIso_of_isTerminal isTerminalTensorUnit Limits.terminalIsTerminal _
  infer_instance

/-- Characterisation: the levels of an Ω-spectrum are Kan complexes.
Catalogue: ht-def-spectrum-16. -/
theorem IsOmegaSpectrum.kanComplex (hX : IsOmegaSpectrum X) (n : ℕ) : KanComplex (X.X n) :=
  (hX n).1

/-- Non-instance: `boolZero` is not an Ω-spectrum. Its level-`0` adjoint structure map goes from
the discrete two-point set to `Ω∗`, which has one simplex in each degree, so it is not a weak
equivalence: a homotopy inverse of it up to the generated relation would identify the two
vertices of the constant simplicial set `X₀`.
Catalogue: ht-def-spectrum-16. -/
theorem not_isOmegaSpectrum_boolZero : ¬ IsOmegaSpectrum boolZero.{u} := by
  intro hX
  have := (hX 0).1
  obtain ⟨h, hh⟩ := ((hX 0).2 (boolZero.X 0)).1 (𝟙 _)
  have inv : ∀ a b : boolZero.{u}.X 0 ⟶ boolZero.X 0,
      Relation.EqvGen (fun a b ↦ Nonempty (SSet.Homotopy a b)) a b →
        ∀ x, a.app (Opposite.op ⦋0⦌) x = b.app _ x := by
    intro a b hab x
    induction hab with
    | rel a b hab => exact homotopy_const_vertex hab.some x
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  have hf : (adjointStructureMap boolZero.{u} 0).app (Opposite.op ⦋0⦌) ⟨true⟩ =
      (adjointStructureMap boolZero 0).app _ ⟨false⟩ :=
    Subtype.ext (toUnit_unique _ _)
  have e := (inv _ _ hh ⟨true⟩).symm.trans
    ((congrArg (h.app _) hf).trans (inv _ _ hh ⟨false⟩))
  exact Bool.noConfusion (congrArg ULift.down e)

/-- Degenerate case: the trivial spectrum is injective.
Catalogue: ht-def-injective-symmetric-spectrum. -/
theorem isInjective_trivial : IsInjective trivial.{u} := by
  intro _ B i
  intros
  refine ⟨toTrivial B, ?_⟩
  apply Hom.ext; funext n; exact toUnit_unique _ _

/-- The codiscrete simplicial set on `S`, whose `k`-simplices are `(k+1)`-tuples in `S`. -/
def codiscrete (S : Type u) : SSet.{u} where
  obj k := Fin (k.unop.len + 1) → S
  map θ := ↾fun x => x ∘ θ.unop.toOrderHom
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The map into `codiscrete S` with vertex function `g`. -/
def codiscreteLift (Y : SSet.{u}) {S : Type u} (g : Y _⦋0⦌ → S) : Y ⟶ codiscrete S where
  app k := ↾fun y i => g (Y.map (SimplexCategory.const ⦋0⦌ k.unop i).op y)
  naturality k k' θ := by
    ext y
    funext i
    change g (Y.map (SimplexCategory.const ⦋0⦌ k'.unop i).op (Y.map θ y)) =
      g (Y.map (SimplexCategory.const ⦋0⦌ k.unop (θ.unop.toOrderHom i)).op y)
    rw [← Functor.map_comp_apply]
    rfl

/-- `codiscreteLift Y g` has vertex function `g`. -/
theorem codiscreteLift_app_zero (Y : SSet.{u}) {S : Type u} (g : Y _⦋0⦌ → S) (y : Y _⦋0⦌) :
    (codiscreteLift Y g).app _ y 0 = g y := by
  change g (Y.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op y) = g y
  rw [SimplexCategory.const_eq_id, op_id, Functor.map_id_apply]

/-- A map into `codiscrete S` is determined by its vertex function. -/
theorem codiscrete_hom_ext {Y : SSet.{u}} {S : Type u} {φ ψ : Y ⟶ codiscrete S}
    (h : ∀ y : Y _⦋0⦌, φ.app _ y 0 = ψ.app _ y 0) : φ = ψ := by
  ext k y
  funext i
  have key : ∀ χ : Y ⟶ codiscrete S,
      χ.app k y i = χ.app _ (Y.map (SimplexCategory.const ⦋0⦌ k.unop i).op y) 0 := fun χ =>
    (congrFun (ConcreteCategory.congr_hom
      (χ.naturality (SimplexCategory.const ⦋0⦌ k.unop i).op) y) 0).symm
  exact (key φ).trans ((h _).trans (key ψ).symm)

/-- The vertex `false` of `codiscrete (ULift Bool)`. -/
def codiscreteBase : (codiscrete (ULift.{u} Bool)) _⦋0⦌ := fun _ => ⟨false⟩

/-- The levelwise-codiscrete spectrum on `ULift Bool`, based at `false`, with trivial
`Σn`-actions and constant structure maps. -/
def codiscreteBool : SSet.SymmetricSpectrum.{u} where
  X _ := codiscrete (ULift.{u} Bool)
  base _ := SSet.const codiscreteBase
  act _ := 1
  act_base _ _ := Category.comp_id _
  σ _ := SSet.const codiscreteBase
  σ_base _ := rfl
  σ_boundary _ := rfl
  equivariant n m γ τ k x v := by
    cases m with
    | zero => rfl
    | succ m => rfl

/-- `act γ⁻¹` undoes `act γ`. -/
theorem act_inv_act_app (X : SSet.SymmetricSpectrum.{u}) (n : ℕ) (γ : Equiv.Perm (Fin n))
    {k : SimplexCategoryᵒᵖ} (x : (X.X n).obj k) :
    (X.act n γ⁻¹).hom.app k ((X.act n γ).hom.app k x) = x := by
  rw [map_inv]
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (X.act n γ).hom_inv_id k) x

/-- Every vertex of `Δ[1]` lies in `∂Δ[1]`. -/
theorem mem_boundary_one (t : Δ[1] _⦋0⦌) : t ∈ (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).obj _ :=
  fun hs => by simpa using Fintype.card_le_of_surjective _ hs

/-- Non-degenerate case: the levelwise-codiscrete spectrum on two points is injective. A morphism
into it is its vertex function; `g : A → E` extends along a levelwise mono `i` by `g` on the
image of `i` (well defined since `i` is injective) and by the basepoint off it. Without the mono
hypothesis this fails: `𝟙` does not extend along the level equivalence `codiscreteBool → ∗`.
Catalogue: ht-def-injective-symmetric-spectrum. -/
theorem isInjective_codiscreteBool : IsInjective codiscreteBool.{u} := by
  classical
  intro A B i hmono _ g
  have hinj : ∀ n, Function.Injective ((Hom.app i n).app (Opposite.op ⦋0⦌)) := fun n =>
    have := (NatTrans.mono_iff_mono_app _).1 (hmono n) (Opposite.op ⦋0⦌)
    injective_of_mono _
  let v : ∀ n, B.X n _⦋0⦌ → ULift.{u} Bool := fun n b =>
    ⟨decide (∃ a, (Hom.app i n).app _ a = b ∧ ((Hom.app g n).app _ a 0).down = true)⟩
  have hv : ∀ n a, v n ((Hom.app i n).app _ a) = (Hom.app g n).app _ a 0 := by
    intro n a
    apply ULift.ext
    change decide _ = _
    cases h : ((Hom.app g n).app _ a 0).down
    · simp only [decide_eq_false_iff_not, not_exists, not_and]
      intro a' ha' hg
      rw [hinj n ha'] at hg
      simp [h] at hg
    · exact decide_eq_true ⟨a, rfl, h⟩
  have hbase : ∀ n y, v n ((B.base n).app _ y) = ⟨false⟩ := by
    intro n y
    rw [← Hom.base i n]
    exact (hv n _).trans (congrFun (ConcreteCategory.congr_hom
      (NatTrans.congr_app (Hom.base g n) _) y) 0)
  have hact : ∀ n γ b, v n ((B.act n γ).hom.app _ b) = v n b := by
    intro n γ b
    have hg : ∀ γ' a, (Hom.app g n).app _ ((A.act n γ').hom.app _ a) = (Hom.app g n).app _ a :=
      fun γ' a =>
        ConcreteCategory.congr_hom (NatTrans.congr_app (Hom.act g n γ') (Opposite.op ⦋0⦌)) a
    have hi : ∀ γ' a, (Hom.app i n).app _ ((A.act n γ').hom.app _ a) =
        (B.act n γ').hom.app _ ((Hom.app i n).app _ a) :=
      fun γ' a =>
        ConcreteCategory.congr_hom (NatTrans.congr_app (Hom.act i n γ') (Opposite.op ⦋0⦌)) a
    apply ULift.ext
    apply decide_eq_decide.2
    constructor
    · rintro ⟨a, ha, hga⟩
      refine ⟨(A.act n γ⁻¹).hom.app _ a, ?_, by rwa [hg]⟩
      rw [hi, ha, act_inv_act_app]
    · rintro ⟨a, rfl, hga⟩
      exact ⟨(A.act n γ).hom.app _ a, hi γ a, by rwa [hg]⟩
  refine ⟨{ app := fun n => codiscreteLift _ (v n)
            base := fun n => codiscrete_hom_ext fun y => ?_
            act := fun n γ => codiscrete_hom_ext fun y => ?_
            σ := fun n => codiscrete_hom_ext fun y => ?_ }, ?_⟩
  · change (codiscreteLift _ (v n)).app _ ((B.base n).app _ y) 0 = ⟨false⟩
    rw [codiscreteLift_app_zero, hbase]
  · change (codiscreteLift _ (v n)).app _ ((B.act n γ).hom.app _ y) 0 =
      (codiscreteLift _ (v n)).app _ y 0
    rw [codiscreteLift_app_zero, codiscreteLift_app_zero, hact]
  · change (codiscreteLift _ (v (n + 1))).app _ ((B.σ n).app _ y) 0 = ⟨false⟩
    have hσ := ConcreteCategory.congr_hom (NatTrans.congr_app (B.σ_boundary n) _)
      ((y.1, ⟨y.2, mem_boundary_one y.2⟩) : (B.X n ⊗ (∂Δ[1] : SSet.{u})) _⦋0⦌)
    change (B.σ n).app _ y = _ at hσ
    rw [codiscreteLift_app_zero, hσ]
    exact hbase _ _
  · apply Hom.ext
    funext n
    refine codiscrete_hom_ext fun a => ?_
    change (codiscreteLift _ (v n)).app _ ((Hom.app i n).app _ a) 0 = _
    rw [codiscreteLift_app_zero]
    exact hv n a

/-- Test (a level equivalence, here the identity, is a stable equivalence).
Catalogue: ht-def-stable-equivalence-of-symmetric-spectra. -/
theorem isStableEquivalence_id (A : SSet.SymmetricSpectrum.{u}) : IsStableEquivalence (𝟙 A) :=
  fun _ _ _ => ⟨fun a => ⟨a, by rw [Category.id_comp]⟩,
    fun b b' h => by simpa only [Category.id_comp] using h⟩

/-- Characterisation: a stable equivalence `f : A → B` out of an injective Ω-spectrum has a
homotopy left inverse `g` (`[g ∘ f] = [id]` in `[A, A]`).
Catalogue: ht-def-stable-equivalence-of-symmetric-spectra. -/
theorem IsStableEquivalence.exists_leftInverse {f : A ⟶ B} (hf : IsStableEquivalence f)
    (hA : IsInjective A) (hA' : IsOmegaSpectrum A) :
    ∃ g : B ⟶ A, (Quot.mk _ (f ≫ g) : HomotopyClasses A A) = Quot.mk _ (𝟙 A) :=
  (hf A hA hA').1 (𝟙 A)

/-- Characterisation: isomorphisms are stable equivalences (`[e.hom, E]` has inverse
`[e.inv, E]`, precomposition being well defined on homotopy classes).
Catalogue: ht-def-stable-equivalence-of-symmetric-spectra. -/
theorem isStableEquivalence_of_iso (e : A ≅ B) : IsStableEquivalence e.hom := by
  intro E _ _
  refine ⟨fun a => ⟨e.inv ≫ a, by rw [Iso.hom_inv_id_assoc]⟩, fun b b' h => ?_⟩
  have h' := congrArg (precompClass (X := E) e.inv) h
  simp only [precompClass, Iso.inv_hom_id_assoc] at h'
  exact h'

/-- Characterisation (2-out-of-3, composition part): stable equivalences compose.
Catalogue: ht-def-stable-equivalence-of-symmetric-spectra. -/
theorem isStableEquivalence_comp {C : SSet.SymmetricSpectrum.{u}} {f : A ⟶ B} {g : B ⟶ C}
    (hf : IsStableEquivalence f) (hg : IsStableEquivalence g) :
    IsStableEquivalence (f ≫ g) := by
  intro E hE hO
  obtain ⟨hf1, hf2⟩ := hf E hE hO
  obtain ⟨hg1, hg2⟩ := hg E hE hO
  refine ⟨fun a => ?_, fun c c' h => ?_⟩
  · obtain ⟨b, hb⟩ := hf1 a
    obtain ⟨c, hc⟩ := hg1 b
    refine ⟨c, ?_⟩
    have h' := congrArg (precompClass (X := E) f) hc
    simp only [precompClass] at h'
    rw [Category.assoc, h', hb]
  · exact hg2 c c' (hf2 _ _ (by simpa only [Category.assoc] using h))

/-- Characterisation: a stably contractible injective Ω-spectrum `X` is contractible, the identity
and `X → ∗ → X` having the same class in `[X, X]`.
Catalogue: ht-def-stably-contractible-symmetric-spectrum. -/
theorem IsStablyContractible.id_class_eq (hX : IsStablyContractible X) (hi : IsInjective X)
    (hΩ : IsOmegaSpectrum X) :
    (Quot.mk _ (𝟙 X) : HomotopyClasses X X) = Quot.mk _ (toTrivial X ≫ fromTrivial X) :=
  (hX X hi hΩ).2 _ _ (congrArg _ ((fromTrivial_unique _).trans (fromTrivial_unique _).symm))

/-- The trivial spectrum is stably contractible (`∗ → ∗` is the identity).
Catalogue: ht-def-stably-contractible-symmetric-spectrum. -/
theorem isStablyContractible_trivial : IsStablyContractible trivial.{u} := by
  unfold IsStablyContractible
  rw [← fromTrivial_unique (𝟙 trivial)]
  exact isStableEquivalence_id _

end SSet.SymmetricSpectrum.Sanity

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial TypeCat

namespace HT.Witnesses.AlgebraicTopology.Spectrum.Symmetric.StableEquivalence

/-- The constant `ℕ`-diagram of spaces on the unit interval. -/
abbrev intervalDiagram : ℕ ⥤ TopCat.{0} := (Functor.const ℕ).obj (TopCat.of unitInterval)

/-- The endomorphism of `intervalDiagram` constant at `0 ∈ [0, 1]`. -/
def toZero : intervalDiagram ⟶ intervalDiagram :=
  (Functor.const ℕ).map (TopCat.ofHom (ContinuousMap.const _ 0))

/-- The contraction `(t, x) ↦ (1 - t) x` of `[0, 1]` to `0`. -/
def intervalHomotopy :
    ContinuousMap.Homotopy (ContinuousMap.id unitInterval) (ContinuousMap.const _ 0) where
  toFun p := ⟨(unitInterval.symm p.1 : ℝ) * p.2,
    unitInterval.mul_mem (unitInterval.symm p.1).2 p.2.2⟩
  continuous_toFun := by fun_prop
  map_zero_left x := by ext; simp
  map_one_left x := by ext; simp

/-- The contraction `(t, x) ↦ (1 - t) x` of `[0, 1]` to `0`, objectwise on the constant
`ℕ`-diagram of spaces on `[0, 1]`: a homotopy from the identity to the constant morphism at `0`
(Schwede, Global homotopy theory, §1.1, p. 11). -/
def intervalContraction : CategoryTheory.NatTrans.Homotopy (𝟙 intervalDiagram) toZero where
  app _ := intervalHomotopy
  naturality _ _ _ _ _ := rfl

/-- A constant map of simplicial sets takes the value `v` on vertices. -/
theorem const_app_zero {X Y : SSet.{u}} (v : Y _⦋0⦌) (x : X _⦋0⦌) :
    (SSet.const v : X ⟶ Y).app _ x = v := by
  change Y.map _ v = v
  rw [SimplexCategory.const_eq_id, op_id, Functor.map_id_apply]

open SSet.SymmetricSpectrum SSet.SymmetricSpectrum.Sanity in
/-- The level maps of the contraction of `codiscreteBool`: the map
`codiscrete Bool ⊗ Δ[1] → codiscrete Bool` with vertex function `(x, 0) ↦ x`,
`(x, 1) ↦ false`. -/
def contractionLevel : codiscrete (ULift.{u} Bool) ⊗ Δ[1] ⟶ codiscrete (ULift.{u} Bool) :=
  codiscreteLift _ fun p => if SSet.stdSimplex.obj₀Equiv p.2 = 1 then ⟨false⟩ else p.1 0

open SSet.SymmetricSpectrum.Sanity in
/-- The vertex function of `contractionLevel`. -/
theorem contractionLevel_app_zero (p : (codiscrete (ULift.{u} Bool) ⊗ Δ[1]) _⦋0⦌) :
    contractionLevel.app _ p 0 =
      if SSet.stdSimplex.obj₀Equiv p.2 = 1 then ⟨false⟩ else p.1 0 :=
  codiscreteLift_app_zero _ _ p

/-- `ι₀` puts a vertex at the vertex `0` of `Δ[1]`. -/
theorem ι₀_app_zero {X : SSet.{u}} (x : X _⦋0⦌) :
    SSet.stdSimplex.obj₀Equiv (SSet.ι₀.app _ x).2 = 0 := by
  change SSet.stdSimplex.obj₀Equiv ((SSet.const _ : X ⟶ Δ[1]).app _ x) = 0
  rw [const_app_zero, Equiv.apply_symm_apply]

/-- `ι₁` puts a vertex at the vertex `1` of `Δ[1]`. -/
theorem ι₁_app_zero {X : SSet.{u}} (x : X _⦋0⦌) :
    SSet.stdSimplex.obj₀Equiv (SSet.ι₁.app _ x).2 = 1 := by
  change SSet.stdSimplex.obj₀Equiv ((SSet.const _ : X ⟶ Δ[1]).app _ x) = 1
  rw [const_app_zero, Equiv.apply_symm_apply]

open SSet.SymmetricSpectrum SSet.SymmetricSpectrum.Sanity in
/-- The contraction of the levelwise-codiscrete symmetric spectrum on two points: a homotopy
from its identity to `codiscreteBool → ∗ → codiscreteBool`, levelwise the map
`Aₙ ⊗ Δ[1] → Aₙ` with vertex function `(x, 0) ↦ x`, `(x, 1) ↦ ∗`
(Schwede, Symmetric spectra, Definition 4.5). -/
def codiscreteBoolContraction :
    SSet.SymmetricSpectrum.Homotopy (𝟙 codiscreteBool.{u})
      (toTrivial codiscreteBool ≫ fromTrivial codiscreteBool) where
  app n :=
    { h := contractionLevel
      h₀ := codiscrete_hom_ext fun y => by
        refine (contractionLevel_app_zero (SSet.ι₀.app _ y)).trans ?_
        refine (if_neg ((ι₀_app_zero y).trans_ne zero_ne_one)).trans ?_
        rfl
      h₁ := codiscrete_hom_ext fun y => by
        refine (contractionLevel_app_zero (SSet.ι₁.app _ y)).trans ?_
        refine (if_pos (ι₁_app_zero y)).trans ?_
        rfl
      rel := by
        ext k ⟨⟨x, hx⟩, _⟩
        exact hx.elim }
  base n := codiscrete_hom_ext fun y => by
    refine (contractionLevel_app_zero _).trans ?_
    split_ifs <;> rfl
  act n γ := rfl
  σ n := codiscrete_hom_ext fun y => by
    refine Eq.trans ?_ (contractionLevel_app_zero _).symm
    split_ifs <;> rfl

end HT.Witnesses.AlgebraicTopology.Spectrum.Symmetric.StableEquivalence

