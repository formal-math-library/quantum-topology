import Canon.AlgebraicTopology.Spectrum.Symmetric.Permutative

open CategoryTheory MonoidalCategory FinBasedSet Opposite SSet.SymmetricSpectrum

namespace CategoryTheory.PermutativeCategory.Sanity

/-- In a permutative category the symmetry `τ_{0,a} : a = 0 ⊕ a → a ⊕ 0 = a` is the identity
(Schwede's axiom (iv)). -/
theorem braiding_unit_left {C : Type*} [Category C] [MonoidalCategory C] [SymmetricCategory C]
    [PermutativeCategory C] (X : C) :
    (β_ (𝟙_ C) X).hom = eqToHom ((unit_tensor X).trans (tensor_unit X).symm) := by
  have h := braiding_rightUnitor X
  rw [rightUnitor_hom, leftUnitor_hom] at h
  rw [← cancel_mono (eqToHom (tensor_unit X)), h, eqToHom_trans]

/-- In a permutative category `⊕` is strictly associative on morphisms:
`(f ⊕ g) ⊕ h = f ⊕ (g ⊕ h)` up to the identities `(a ⊕ b) ⊕ c = a ⊕ (b ⊕ c)` (axiom (i)). -/
theorem tensorHom_assoc {C : Type*} [Category C] [MonoidalCategory C] [SymmetricCategory C]
    [PermutativeCategory C] {X Y Z X' Y' Z' : C} (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z') :
    (f ⊗ₘ g) ⊗ₘ h = eqToHom (tensor_assoc X Y Z) ≫ (f ⊗ₘ (g ⊗ₘ h)) ≫
      eqToHom (tensor_assoc X' Y' Z').symm := by
  have e := associator_naturality f g h
  rw [associator_hom, associator_hom] at e
  rw [← Category.assoc, ← e, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]

/-- In `Ā` for `A = ℕ`, `⊕` is addition: `2 ⊕ 3 = 5`, and the unit is `0`. -/
theorem discrete_nat_tensor :
    ((⟨2⟩ : Discrete ℕ) ⊗ (⟨3⟩ : Discrete ℕ) : DiscretePermutative ℕ) = (⟨5⟩ : Discrete ℕ) ∧
      (𝟙_ (DiscretePermutative ℕ) : Discrete ℕ) = ⟨0⟩ := ⟨rfl, rfl⟩

/-- The discrete permutative category of the trivial monoid has a single object. -/
theorem discrete_punit_subsingleton (X Y : DiscretePermutative PUnit) : X = Y :=
  Discrete.ext (Subsingleton.elim (X : Discrete PUnit).as (Y : Discrete PUnit).as)

/-- `ℕ̄` is not a strict Picard category: `1` has no `⊕`-inverse. -/
theorem discrete_nat_not_picard : ¬ PicardCategory (DiscretePermutative ℕ) := by
  intro h
  obtain ⟨Y, ⟨e⟩⟩ := h.exists_tensor_iso_unit (⟨1⟩ : Discrete ℕ)
  have h1 : 1 + (Y : Discrete ℕ).as = 0 := e.hom.down.down
  omega

/-- `η(a) = ε^{a²}` in Schwede's category on `ℤ` with symmetry `τ_{a,b} = ε^{ab}`. -/
theorem intSign_eta_val {ε : ℤˣ} (a : IntSignCategory ε) :
    (PicardCategory.eta a).hom.1 = ε ^ (a.as * a.as) := by
  have hφ := congrArg Subtype.val
    (PicardCategory.exists_tensor_iso_unit (a ⊗ a)).choose_spec.some.inv_hom_id
  change _ * _ = (1 : ℤˣ) at hφ
  change _ * (ε ^ (a.as * a.as) * _) = _
  rw [mul_left_comm, Iso.symm_hom, hφ, mul_one]

/-- In `C^nat` the element `η(1)` is the non-trivial sign `-1` (Example 7.38). -/
theorem intSign_nat_eta_one : (PicardCategory.eta (⟨1⟩ : IntSignCategory (-1))).hom.1 = -1 := by
  rw [intSign_eta_val]; decide

/-- In `C^tr` every `η(a)` is trivial. -/
theorem intSign_tr_eta (a : IntSignCategory 1) : (PicardCategory.eta a).hom.1 = 1 := by
  rw [intSign_eta_val, one_zpow]

/-- `iFin` is not trivially symmetric: `τ_{1,1}` is the transposition of `{0, 1}`. -/
theorem iFin_braiding_one_one :
    (β_ (PermutationCategory.mk 1) (PermutationCategory.mk 1)).hom ≠ 𝟙 _ := fun h =>
  absurd (congrArg (fun e : Fin 2 ≃ Fin 2 => e 0) h) (by decide)

/-- The subsets `{1}` and `{2}` of `2₊ = {∗, 1, 2}`. -/
def s₁ : Index (plus 2) := ⟨{some 0}, by simp⟩

/-- The subset `{2}` of `2₊`. -/
def s₂ : Index (plus 2) := ⟨{some 1}, by simp⟩

/-- In a `2₊`-indexed sum diagram in `C^nat` with `X_{1} = X_{2} = 1`, the symmetry condition
forces `ρ_{{1},{2}} = -ρ_{{2},{1}}` (so the two can never agree). -/
theorem sumDiagram_nat_rho (X : SumDiagram (IntSignCategory (-1)) (plus 2))
    (h : Disjoint s₁.1 s₂.1) (h1 : (X.X s₁).as = 1) (h2 : (X.X s₂).as = 1) :
    (X.ρ s₁ s₂ h).hom.1 = -(X.ρ s₂ s₁ h.symm).hom.1 := by
  have e {a b : IntSignCategory (-1)} (p : a = b) : (eqToHom p).1 = 1 := by subst p; rfl
  have c := congrArg Subtype.val (X.ρ_comm s₁ s₂ h)
  change (-1 : ℤˣ) ^ ((X.X s₁).as * (X.X s₂).as) * _ = _ * _ at c
  rw [e, h1, h2, mul_one, mul_one] at c
  rw [← c]
  simp

/-- `C(0₊)` is terminal at every simplicial level of its nerve (the `K`-theory Γ-space is
reduced, Proposition 7.29 at `A = 0₊`). -/
theorem gamma_zero_subsingleton (C : Type*) [Category C] [MonoidalCategory C]
    [SymmetricCategory C] [PermutativeCategory C] (k : SimplexCategoryᵒᵖ)
    (x y : (nerve (SumDiagram C (plus 0))).obj k) : x = y :=
  Subsingleton.elim x y

section CountingDiagram

variable {A : FinBasedSet}

/-- The sign carried by a morphism of `C^tr`; composition multiplies. -/
theorem tr_val_comp {a b c : IntSignCategory 1} (f : a ⟶ b) (g : b ⟶ c) :
    (f ≫ g).1 = f.1 * g.1 := rfl

/-- `eqToHom` in `C^tr` carries the sign `1`. -/
theorem tr_val_eqToHom {a b : IntSignCategory 1} (p : a = b) : (eqToHom p).1 = 1 := by
  subst p; rfl

/-- Whiskering in `C^tr` keeps the sign. -/
theorem tr_val_whiskerLeft (a : IntSignCategory 1) {b c : IntSignCategory 1} (f : b ⟶ c) :
    (a ◁ f).1 = f.1 := rfl

/-- Whiskering in `C^tr` keeps the sign. -/
theorem tr_val_whiskerRight {a b : IntSignCategory 1} (f : a ⟶ b) (c : IntSignCategory 1) :
    (f ▷ c).1 = f.1 := rfl

/-- The right unitor of `C^tr` carries the sign `1`. -/
theorem tr_val_rightUnitor (a : IntSignCategory 1) : (ρ_ a).hom.1 = 1 := rfl

/-- The associator of `C^tr` carries the sign `1`. -/
theorem tr_val_associator (a b c : IntSignCategory 1) : (α_ a b c).hom.1 = 1 := rfl

/-- The isomorphism of `C^tr` with sign `1` between equal integers. -/
def trIso {a b : IntSignCategory 1} (h : a.as = b.as) : a ≅ b :=
  ⟨⟨1, h⟩, ⟨1, h.symm⟩, Subtype.ext (one_mul _), Subtype.ext (one_mul _)⟩

/-- Cardinality is additive on disjoint subsets of a finite based set. -/
theorem ncard_union_index (S T : Index A) (h : Disjoint S.1 T.1) :
    ((S.union T).1.ncard : ℤ) = S.1.ncard + T.1.ncard := by
  have : Finite A.obj.X := A.property
  change ((S.1 ∪ T.1).ncard : ℤ) = _
  rw [Set.ncard_union_eq h (Set.toFinite _) (Set.toFinite _), Nat.cast_add]

/-- The counting sum diagram over any `A`: `X_S = |S|` in `C^tr`, `ρ_{S,T}` the sign `1`.
-/
noncomputable def countingDiagramOf (A : FinBasedSet) : SumDiagram (IntSignCategory 1) A where
  X S := ⟨S.1.ncard⟩
  ρ S T h := trIso (ncard_union_index S T h).symm
  X_empty := by
    change (⟨((∅ : Set A.obj.X).ncard : ℤ)⟩ : IntSignCategory 1) = ⟨0⟩
    rw [Set.ncard_empty, Nat.cast_zero]
  ρ_empty _ _ := Subtype.ext (by
    simp only [tr_val_comp, tr_val_whiskerLeft, tr_val_eqToHom, tr_val_rightUnitor]
    rfl)
  ρ_comm _ _ _ := Subtype.ext (by
    simp only [tr_val_comp, tr_val_eqToHom]
    change (1 : ℤˣ) ^ _ * 1 = 1 * 1
    rw [one_zpow])
  ρ_assoc _ _ _ _ _ _ _ := Subtype.ext (by
    simp only [tr_val_comp, tr_val_whiskerLeft, tr_val_whiskerRight, tr_val_eqToHom,
      tr_val_associator]
    rfl)

/-- The sign automorphism `f_S = (-1)^{|S|}` of the counting diagram over any `A`. -/
noncomputable def signAutOf (A : FinBasedSet) :
    SumDiagram.Hom (countingDiagramOf A) (countingDiagramOf A) where
  f S := ⟨(-1) ^ S.1.ncard, rfl⟩
  f_empty := Subtype.ext (by
    rw [tr_val_eqToHom]
    change (-1 : ℤˣ) ^ (∅ : Set A.obj.X).ncard = 1
    rw [Set.ncard_empty, pow_zero])
  comm S T h := Subtype.ext (by
    rw [tr_val_comp, tr_val_comp]
    change 1 * (-1 : ℤˣ) ^ (S.1 ∪ T.1).ncard = (-1) ^ S.1.ncard * (-1) ^ T.1.ncard * 1
    have : Finite A.obj.X := A.property
    rw [Set.ncard_union_eq h (Set.toFinite _) (Set.toFinite _), pow_add, one_mul, mul_one])

end CountingDiagram

/-- Test of the permutative node: `iFin` (finite sets and bijections under disjoint union) is
permutative, with `0 = ∅`. -/
theorem permutative_test :
    PermutativeCategory PermutationCategory ∧ (𝟙_ PermutationCategory).len = 0 :=
  ⟨inferInstance, rfl⟩

/-- Degenerate case: the one-object category `PUnit̄` is permutative with identity symmetry. -/
theorem discrete_punit_permutative :
    PermutativeCategory (DiscretePermutative PUnit) ∧
      ∀ X : DiscretePermutative PUnit, (β_ X X).hom = 𝟙 (X ⊗ X) :=
  ⟨inferInstance, fun _ => Subsingleton.elim _ _⟩

/-- Test of the Picard node: `C^nat` is a strict Picard category whose isomorphism classes are
the integers. -/
theorem picard_test : PicardCategory (IntSignCategory (-1)) ∧
    ∀ a b : IntSignCategory (-1), Nonempty (a ≅ b) ↔ a.as = b.as :=
  ⟨inferInstance, fun _ _ => ⟨fun ⟨e⟩ => e.hom.2, fun h =>
    ⟨⟨⟨1, h⟩, ⟨1, h.symm⟩, Subtype.ext (one_mul _), Subtype.ext (one_mul _)⟩⟩⟩⟩

/-- Every morphism of a strict Picard category is an isomorphism. -/
theorem picard_isIso {C : Type*} [Category C] [MonoidalCategory C] [SymmetricCategory C]
    [PicardCategory C] {X Y : C} (f : X ⟶ Y) : IsIso f :=
  IsGroupoid.all_isIso f

/-- `η(0) = 1`: the η-homomorphism is unital. -/
theorem eta_unit {C : Type*} [Category C] [MonoidalCategory C] [SymmetricCategory C]
    [PicardCategory C] : PicardCategory.eta (𝟙_ C) = 1 :=
  (PicardCategory.etaHom C).map_one

/-- In `C^nat` the η-homomorphism sends the class of `1` to the non-trivial sign `-1`. -/
theorem etaHom_nat_one :
    ((PicardCategory.etaHom (IntSignCategory (-1))) (toSkeleton ⟨1⟩)).hom.1 = -1 :=
  intSign_nat_eta_one

/-- In `iFin` the shuffle `χ_{2,1} : 2 + 1 → 1 + 2` sends `0 ↦ 1` and `2 ↦ 0`. -/
theorem iFin_shuffle_two_one :
    (show Fin 3 ≃ Fin 3 from (β_ (PermutationCategory.mk 2) (PermutationCategory.mk 1)).hom) 0 = 1 ∧
      (show Fin 3 ≃ Fin 3 from (β_ (PermutationCategory.mk 2) (PermutationCategory.mk 1)).hom) 2 =
        0 := by
  decide

/-- `K(C)₁` in simplicial degree `0` is a single point: `S¹₀ = {∗}`. -/
theorem kTheory_one_zero_subsingleton (C : Type) [SmallCategory C] [MonoidalCategory C]
    [SymmetricCategory C] [PermutativeCategory C]
    (x y : ((kTheory C).X 1).obj (op (SimplexCategory.mk 0))) : x = y := by
  let F := gammaCategory C ⋙ nerveFunctor
  let A := (sphereFinBased 1).obj (op (SimplexCategory.mk 0))
  have hA : (𝟙 A : A ⟶ A) = (ObjectProperty.homMk ⟨fun _ => none, rfl⟩ : A ⟶ plus 0) ≫
      ObjectProperty.homMk ⟨fun _ => none, rfl⟩ :=
    InducedCategory.hom_ext (Pointed.Hom.ext (funext fun a => by
      obtain _ | ⟨v, hv⟩ := a
      · rfl
      · exact absurd (by rw [SSet.boundary_obj_eq_univ 0 1]; trivial) (hv 0)))
  have key (z : ((kTheory C).X 1).obj (op (SimplexCategory.mk 0))) :
      z = (F.map (ObjectProperty.homMk ⟨fun _ => none, rfl⟩ : plus 0 ⟶ A)).app _
        (default : (nerve (SumDiagram C (plus 0))).obj (op (SimplexCategory.mk 0))) := by
    have e : (F.map (𝟙 A)).app _ z = z := by rw [F.map_id]; rfl
    rw [← e, hA, F.map_comp]
    exact congrArg (fun w => (F.map _).app _ w)
      (Subsingleton.elim (α := (nerve (SumDiagram C (plus 0))).obj _) _ _)
  rw [key x, key y]

/-- `K` of the terminal permutative category `PUnit̄` is a point in every level and degree. -/
theorem kTheory_punit_subsingleton (n : ℕ) (k : SimplexCategoryᵒᵖ)
    (x y : ((kTheory (DiscretePermutative PUnit)).X n).obj k) : x = y := by
  have hO {A : FinBasedSet} (X Y : SumDiagram (DiscretePermutative PUnit) A) : X = Y := by
    obtain ⟨X, ρ, hX, hρ, c, a⟩ := X
    obtain ⟨Y, σ, hY, hσ, c', a'⟩ := Y
    obtain rfl : X = Y := funext fun S => Discrete.ext (Subsingleton.elim _ _)
    obtain rfl : ρ = σ := funext fun S => funext fun T => funext fun h =>
      Iso.ext (Subsingleton.elim _ _)
    rfl
  have hH {A : FinBasedSet} {X Y : SumDiagram (DiscretePermutative PUnit) A}
      (F G : SumDiagram.Hom X Y) : F = G :=
    SumDiagram.Hom.ext (funext fun _ => Subsingleton.elim _ _)
  exact Functor.ext (fun _ => hO _ _) (fun _ _ _ => hH _ _)

/-- `etaHom` on the class of `a` is `η(a)`: the η-homomorphism's own copy of the η formula agrees
with `PicardCategory.eta`. -/
theorem etaHom_mk {C : Type*} [Category C] [MonoidalCategory C] [SymmetricCategory C]
    [PicardCategory C] (a : C) : PicardCategory.etaHom C (toSkeleton a) = PicardCategory.eta a :=
  rfl

/-- The counting sum diagram over any `A` in `ℕ̄`: `X_S = |S|`, every `ρ_{S,T}` the
identity `|S| + |T| = |S ∪ T|`. -/
noncomputable def natCountingDiagramOf (A : FinBasedSet) :
    SumDiagram (DiscretePermutative ℕ) A where
  X S := Discrete.mk S.1.ncard
  ρ S T h := eqToIso (Discrete.ext (by
    have : Finite A.obj.X := A.property
    exact (Set.ncard_union_eq h (Set.toFinite _) (Set.toFinite _)).symm))
  X_empty := Discrete.ext (Set.ncard_empty _)
  ρ_empty _ _ := Subsingleton.elim (α := ULift (PLift _)) _ _
  ρ_comm _ _ _ := Subsingleton.elim (α := ULift (PLift _)) _ _
  ρ_assoc _ _ _ _ _ _ _ := Subsingleton.elim (α := ULift (PLift _)) _ _

/-- The counting diagram has `X_S = |S|`. -/
theorem natCountingDiagramOf_X (A : FinBasedSet) (S : Index A) :
    ((natCountingDiagramOf A).X S : Discrete ℕ).as = S.1.ncard := rfl

/-- `K(ℕ̄)₀` in simplicial degree `0` is not a point: `S⁰₀ = 1₊` and `N₀ ℕ̄(1₊)` contains the
counting diagram (`X_{1} = 1`) and the zero diagram (`X_{1} = 0`). -/
theorem kTheory_zero_nontrivial :
    ∃ x y : ((kTheory (DiscretePermutative ℕ)).X 0).obj (op (SimplexCategory.mk 0)), x ≠ y := by
  let A := (sphereFinBased 0).obj (op (SimplexCategory.mk 0))
  obtain ⟨S, hS⟩ : ∃ S : Index A, S.1.ncard = 1 :=
    ⟨⟨{some ⟨Fin.elim0, fun i => i.elim0⟩}, fun h =>
      Option.some_ne_none _ (Set.mem_singleton_iff.mp h).symm⟩, Set.ncard_singleton _⟩
  change ∃ x y : ComposableArrows (SumDiagram (DiscretePermutative ℕ) A) 0, x ≠ y
  refine ⟨ComposableArrows.mk₀ (natCountingDiagramOf A),
    ComposableArrows.mk₀ (SumDiagram.zero _ A), fun h => ?_⟩
  have h1 : ((natCountingDiagramOf A).X S : Discrete ℕ).as =
      ((SumDiagram.zero (DiscretePermutative ℕ) A).X S : Discrete ℕ).as :=
    congrArg (fun F : ComposableArrows (SumDiagram (DiscretePermutative ℕ) A) 0 =>
      ((F.obj 0).X S : Discrete ℕ).as) h
  rw [natCountingDiagramOf_X, hS] at h1
  exact one_ne_zero h1

open Simplicial in
/-- The structure map `σ₀` of `K(ℕ̄)` is not null: the `1`-simplex `(x, t)` of `K(ℕ̄)₀ ∧ Δ[1]`,
with `x` the identity `1`-simplex at the counting diagram on `S⁰₁ = 1₊` (`X_{1} = 1`) and `t` the
non-degenerate `1`-simplex, is sent off the basepoint of `K(ℕ̄)₁`: `σ(−, t)` sends the non-base
point of `S⁰₁` to a non-base point of `S¹₁`, so the image is non-zero there. -/
theorem kTheory_sigma_nontrivial :
    ∃ (x : ((kTheory (DiscretePermutative ℕ)).X 0).obj (op (SimplexCategory.mk 1)))
      (t : (Δ[1] : SSet.{0}).obj (op (SimplexCategory.mk 1))),
      ∀ u : (𝟙_ SSet.{0}).obj (op (SimplexCategory.mk 1)),
        ((kTheory (DiscretePermutative ℕ)).σ 0).app _ (x, t) ≠
          ((kTheory (DiscretePermutative ℕ)).base 1).app _ u := by
  let A := (sphereFinBased 0).obj (op (SimplexCategory.mk 1))
  let B := (sphereFinBased 1).obj (op (SimplexCategory.mk 1))
  let t : (Δ[1] : SSet.{0}).obj (op (SimplexCategory.mk 1)) := SSet.stdSimplex.objMk .id
  have ht : SSet.CubeInterior _ t := SSet.stdSimplex.notMem_boundary 1
  let S : Index B := ⟨{b | b ≠ none}, fun h => h rfl⟩
  let v : A.obj.X := some ⟨Fin.elim0, fun i => i.elim0⟩
  have hv : (SSet.sphereLevelσ.{0} 0).app _ ⟨v, t⟩ ≠ none := by
    change SSet.OpenCube.normalize _ ≠ none
    rw [SSet.OpenCube.normalize, dif_pos fun i => Fin.lastCases (by
      dsimp only; rw [Fin.snoc_last]; exact ht)
      (fun j => j.elim0) i]
    exact Option.some_ne_none _
  refine ⟨ComposableArrows.mk₁ (𝟙 (natCountingDiagramOf A)), t, fun u h => ?_⟩
  have h1 := congrArg (fun F : ComposableArrows (SumDiagram (DiscretePermutative ℕ) B) 1 =>
    ((F.obj 0).X S : Discrete ℕ).as) h
  change (Set.ncard (Set.ofPred fun a : A.obj.X =>
    (SSet.sphereLevelσ.{0} 0).app _ ⟨a, t⟩ ≠ none)) = 0 at h1
  have : Finite A.obj.X := A.property
  exact ((Set.ncard_pos (Set.toFinite _)).mpr ⟨v, hv⟩).ne' h1

/-- In `Fin` (all maps) the sum `f + 1₁` of the non-injective fold `f : 2 → 1` with the identity
of `1` sends `1 ↦ 0` and `2 ↦ 1`; the symmetry `χ_{2,1}` of `Fin` sends `0 ↦ 1` and `2 ↦ 0`, as
in `iFin` (`iFin_shuffle_two_one`). -/
theorem fin_sum_fold_shuffle :
    let f : FintypeCat.Skeleton.mk.{0} 2 ⟶ FintypeCat.Skeleton.mk 1 :=
      fun _ => ⟨⟨0, Nat.one_pos⟩⟩
    ((f ⊗ₘ 𝟙 (FintypeCat.Skeleton.mk 1)) ⟨⟨1, by decide⟩⟩).down.val = 0 ∧
      ((f ⊗ₘ 𝟙 (FintypeCat.Skeleton.mk 1)) ⟨⟨2, by decide⟩⟩).down.val = 1 ∧
      ((β_ (FintypeCat.Skeleton.mk.{0} 2) (FintypeCat.Skeleton.mk 1)).hom
        ⟨⟨0, by decide⟩⟩).down.val = 1 ∧
      ((β_ (FintypeCat.Skeleton.mk.{0} 2) (FintypeCat.Skeleton.mk 1)).hom
        ⟨⟨2, by decide⟩⟩).down.val = 0 := by
  decide

end CategoryTheory.PermutativeCategory.Sanity

namespace PermutativeSanity

open CategoryTheory CategoryTheory.PermutativeCategory CategoryTheory.PermutativeCategory.Sanity

/-- `iFin` (Canon's `Σ`: the standard finite sets `n` and bijections, `⊕` the block sum, `τ` the
shuffles) is a permutative category, Schwede's Example 7.34 (finite sets
under disjoint union, with `0 = ∅`). -/
theorem permutation_permutative : PermutativeCategory PermutationCategory := inferInstance

/-- `C^nat`, Schwede's category on `ℤ` with automorphism groups `C₂` and symmetry
`τ_{a,b} = (-1)^{ab}`, is a strict Picard category (Example 7.38). -/
theorem intSign_nat_picard : PicardCategory (IntSignCategory (-1)) := inferInstance

/-- The object `1` of `C^nat` (Schwede, Example 7.38), the generator of `π₀ = ℤ`. -/
def intSignNatOne : IntSignCategory (-1) := ⟨1⟩

/-- A `2₊`-indexed sum diagram in `C^tr` (Schwede, Construction 7.28, Example 7.38): `X_S = |S|`,
so `X_{1} = X_{2} = 1` and `X_{1,2} = 2`, with every `ρ_{S,T}` the sign `1`; it is the image of
the object `1` under `C(1₊) → C(2₊)` along the fold map. -/
noncomputable def countingDiagram : SumDiagram (IntSignCategory 1) (plus 2) :=
  Sanity.countingDiagramOf (plus 2)

/-- The morphism of `2₊`-indexed sum diagrams `countingDiagram → countingDiagram` that is the sign
`-1` on each singleton (Schwede, Construction 7.28, where a morphism is determined by a restricted
set of its components), so `f_S = (-1)^{|S|}`; it is not the identity. -/
noncomputable def countingSignAut : SumDiagram.Hom countingDiagram countingDiagram :=
  Sanity.signAutOf (plus 2)

/-- `countingSignAut` is `-1` on the singleton `{1}`, hence not the identity morphism. -/
theorem countingSignAut_s₁ : (countingSignAut.f s₁).1 = -1 := by
  change (-1 : ℤˣ) ^ ({some 0} : Set (Option (Fin 2))).ncard = -1
  rw [Set.ncard_singleton, pow_one]

end PermutativeSanity
