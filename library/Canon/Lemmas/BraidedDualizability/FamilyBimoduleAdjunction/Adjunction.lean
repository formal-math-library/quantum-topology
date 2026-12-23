/-
An adjunction between bimodules of families of vector spaces along a map of index types.
-/
import Canon.BraidedDualizability.BimoduleAdjunction
import Canon.Lemmas.BraidedDualizability.FamilyBimoduleAdjunction.Restriction
import Canon.Lemmas.BraidedDualizability.UnitBimodComposite

/-!
# An adjunction of bimodules of families

For an injective `i : K → L` the families on `K`, from an algebra of families on `L` to the one
on `K`, are left adjoint to the same families read backwards, along 1-morphisms, in the whole
Morita theory.

* `FamilyDual.exists_bimoduleAdjunction`: the adjunction; one composite is the families on `K`
  through `i` twice.
-/

namespace BraidedDualizability.FamilyDual

open CategoryTheory MonoidalCategory PrTensor
open scoped MonoidalLeftAction MonoidalRightAction

universe u

variable {k : Type u} [Field k] {S T K L : Type u} (f : L → S) (g : L → T) (i : K → L)

attribute [local instance] famPreadditive famLinear

variable (k)

/-- The families on `K` from the algebra on `L` to the one on `K`. -/
noncomputable abbrev restrictTo :
    CenteredBimod (famAlg (k := k) f g) (famAlg (f ∘ i) (g ∘ i)) :=
  famCentered f g (f ∘ i) (g ∘ i) i id (fun _ => rfl) fun _ => rfl

/-- The families on `K` from the algebra on `K` to the one on `L`. -/
noncomputable abbrev restrictFrom :
    CenteredBimod (famAlg (k := k) (f ∘ i) (g ∘ i)) (famAlg f g) :=
  famCentered (f ∘ i) (g ∘ i) f g id i (fun _ => rfl) fun _ => rfl

/-- The families on `K` through `i` twice, over the algebra on `L`. -/
noncomputable abbrev restrictTwice : CenteredBimod (famAlg (k := k) f g) (famAlg f g) :=
  famCentered f g f g i i (fun _ => rfl) fun _ => rfl

/-- The families on `K` over the algebra on `K`. -/
noncomputable abbrev restrictNone :
    CenteredBimod (famAlg (k := k) (f ∘ i) (g ∘ i)) (famAlg (f ∘ i) (g ∘ i)) :=
  famCentered (f ∘ i) (g ∘ i) (f ∘ i) (g ∘ i) id id (fun _ => rfl) fun _ => rfl

/-- The identity, from the families on `K` to the identity 2-morphism of their algebra. -/
noncomputable def restrictCounit :
    restrictNone k f g i ⟶ CenteredBimod.regular (famAlg (k := k) (f ∘ i) (g ∘ i)) where
  toHom := restrictBimodHom (k := k) id id id
  centering_comm p m := funext fun j => by
    change (centeringAt p.1 p.2 (rfl : f (i j) = f (i j)) rfl (m j)).hom ≫ 𝟙 _ =
      𝟙 _ ≫ (β_ (p.1 (f (i j)) ⊗ p.2 (g (i j))) (m j)).hom
    simp [centeringAt_rfl]

variable {i}

/-- The left zigzag: the four presentations of the triple composite are associated by the
identity, and the counit induces the identity. -/
theorem restrict_left (hi : Function.Injective i) :
    ∃ (cQ : CenteredBimod.Composite (restrictTo k f g i) (restrictNone k f g i)
        (restrictTo k f g i)),
      TensorCat.IsAssociator (restrictComposite (k := k) f g i).toComposite.functor
        (restrictTriple f g i hi).toComposite.functor
        (restrictCompositeBack f g i hi).toComposite.functor cQ.toComposite.functor
        (Bicategory.Equivalence.id (restrictTo k f g i)).hom.toHom.toBimoduleFunctor ∧
      CenteredBimod.IsInducedFunctor cQ (CenteredBimod.Composite.ofRightAction _) (𝟙 _)
        (restrictCounit k f g i) (𝟙 _) := by
  let c := famCenteredComposite (k := k) (f := f) (g := g) (f' := f ∘ i) (g' := g ∘ i)
    (f'' := f ∘ i) (g'' := g ∘ i) (a := i) (b := id) (q := id) (c := id) (α := id) (β := id)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    Function.injective_id Function.injective_id fun x _ _ => ⟨x, rfl⟩
  refine ⟨c, ?_, ?_⟩
  · refine ⟨(restrictComposite f g i).toComposite.bimoduleStructure.2,
      (restrictTriple f g i hi).toComposite.bimoduleStructure.2,
      (restrictCompositeBack f g i hi).toComposite.bimoduleStructure.2,
      c.toComposite.bimoduleStructure.2,
      fun m n x => isoMk fun j => α_ (m j) (n j) (x j), ?_, ?_, ?_, ?_, ?_⟩
    · intro m m' n n' x x' u v w; funext j
      change ((u j ▷ n j ≫ m' j ◁ v j) ▷ x j ≫ (m' j ⊗ n' j) ◁ w j) ≫
          (α_ (m' j) (n' j) (x' j)).hom =
        (α_ (m j) (n j) (x j)).hom ≫ u j ▷ (n j ⊗ x j) ≫ m' j ◁ (v j ▷ x j ≫ n' j ◁ w j)
      simp
    · intro m b n x; funext j
      change (balancingAt (m j) b (rfl : j = j) (n j)).hom ▷ x j ≫
          (α_ (m j) (b j ⊗ n j) (x j)).hom ≫ m j ◁ (α_ (b j) (n j) (x j)).hom =
        (α_ (m j ⊗ b j) (n j) (x j)).hom ≫ (balancingAt (m j) b (rfl : j = j) (n j ⊗ x j)).hom
      simp [balancingAt]
    · intro m n c x; funext j
      change ((α_ (m j) (n j) (c (i j))).inv ▷ x j ≫
            (balancingAt (m j ⊗ n j) c (rfl : i j = i j) (x j)).hom) ≫
          (α_ (m j) (n j) (c (i j) ⊗ x j)).hom =
        (α_ (m j) (n j ⊗ c (i j)) (x j)).hom ≫
          m j ◁ (balancingAt (n j) c (rfl : i j = i j) (x j)).hom
      simp [balancingAt]
    · intro a m n x; funext j
      change ((α_ (a (i j)) (m j) (n j)).hom ▷ x j ≫ (α_ (a (i j)) (m j ⊗ n j) (x j)).hom) ≫
          𝟙 _ ≫ a (i j) ◁ (α_ (m j) (n j) (x j)).hom =
        (α_ (a (i j) ⊗ m j) (n j) (x j)).hom ≫ (α_ (a (i j)) (m j) (n j ⊗ x j)).hom
      simp
    · intro m n x d; funext j
      change (α_ (m j ⊗ n j) (x j) (d j)).inv ≫ 𝟙 _ ≫ (α_ (m j) (n j) (x j)).hom ▷ d j =
        (α_ (m j) (n j) (x j ⊗ d j)).hom ≫ m j ◁ (α_ (n j) (x j) (d j)).inv ≫
          (α_ (m j) (n j ⊗ x j) (d j)).inv
      simp
  · refine ⟨fun m n => Iso.refl _,
      fun {_ _ _ _} _ _ => (Category.comp_id _).trans (Category.id_comp _).symm,
      fun m b n => funext fun j => ?_, fun a m n => funext fun j => ?_,
      fun m n d => funext fun j => ?_⟩
    · change (balancingAt (m j) b (rfl : j = j) (n j)).hom ≫ 𝟙 _ ≫ m j ◁ 𝟙 _ =
        𝟙 _ ≫ 𝟙 _ ▷ n j ≫ (α_ (m j) (b j) (n j)).hom
      simp [balancingAt]
    · change (α_ (a (i j)) (m j) (n j)).hom ≫ 𝟙 _ ≫ a (i j) ◁ 𝟙 _ =
        𝟙 _ ≫ 𝟙 _ ▷ n j ≫ (α_ (a (i j)) (m j) (n j)).hom
      simp
    · change (α_ (m j) (n j) (d j)).inv ≫ 𝟙 _ ≫ 𝟙 _ ▷ d j =
        𝟙 _ ≫ m j ◁ 𝟙 _ ≫ (α_ (m j) (n j) (d j)).inv
      simp

/-- The right zigzag: restriction and the counit induce identities on the triple composite. -/
theorem restrict_right (hi : Function.Injective i) :
    ∃ (cP : CenteredBimod.Composite (restrictFrom k f g i) (restrictTwice k f g i)
        (restrictFrom k f g i))
      (cQ : CenteredBimod.Composite (restrictNone k f g i) (restrictFrom k f g i)
        (restrictFrom k f g i)),
      CenteredBimod.IsInducedFunctor (CenteredBimod.Composite.ofRightAction _) cP (𝟙 _)
        (restrictRegularHom f g i) (𝟙 _) ∧
      TensorCat.IsAssociator (restrictCompositeBack (k := k) f g i hi).toComposite.functor
        cQ.toComposite.functor (restrictComposite f g i).toComposite.functor
        cP.toComposite.functor
        (Bicategory.Equivalence.id (restrictFrom k f g i)).hom.toHom.toBimoduleFunctor ∧
      CenteredBimod.IsInducedFunctor cQ (CenteredBimod.Composite.ofLeftAction _)
        (restrictCounit k f g i) (𝟙 _) (𝟙 _) := by
  let cP := famCenteredComposite (k := k) (f := f ∘ i) (g := g ∘ i) (f' := f) (g' := g)
    (f'' := f) (g'' := g) (a := id) (b := i) (q := i) (c := i) (α := id) (β := id)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    Function.injective_id hi fun x _ _ => ⟨x, rfl⟩
  let cQ := famCenteredComposite (k := k) (f := f ∘ i) (g := g ∘ i) (f' := f ∘ i) (g' := g ∘ i)
    (f'' := f) (g'' := g) (a := id) (b := id) (q := id) (c := i) (α := id) (β := id)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    Function.injective_id Function.injective_id fun x _ _ => ⟨x, rfl⟩
  refine ⟨cP, cQ, ?_, ?_, ?_⟩
  · refine ⟨fun n c => Iso.refl _,
      fun {_ _ _ _} _ _ => (Category.comp_id _).trans (Category.id_comp _).symm,
      fun n b c => funext fun j => ?_, fun a n c => funext fun j => ?_,
      fun n c d => funext fun j => ?_⟩
    · change (α_ (n j) (b (i j)) (c (i j))).hom ≫ 𝟙 _ ≫ n j ◁ 𝟙 _ =
        𝟙 _ ≫ 𝟙 _ ▷ c (i j) ≫ (balancingAt (n j) b (rfl : i j = i j) (c (i j))).hom
      simp [balancingAt]
    · change (α_ (a j) (n j) (c (i j))).hom ≫ 𝟙 _ ≫ a j ◁ 𝟙 _ =
        𝟙 _ ≫ 𝟙 _ ▷ c (i j) ≫ (α_ (a j) (n j) (c (i j))).hom
      simp
    · change (α_ (n j) (c (i j)) (d (i j))).inv ≫ 𝟙 _ ≫ 𝟙 _ ▷ d (i j) =
        𝟙 _ ≫ n j ◁ 𝟙 _ ≫ (α_ (n j) (c (i j)) (d (i j))).inv
      simp
  · refine ⟨(restrictCompositeBack f g i hi).toComposite.bimoduleStructure.2,
      cQ.toComposite.bimoduleStructure.2,
      (restrictComposite f g i).toComposite.bimoduleStructure.2,
      cP.toComposite.bimoduleStructure.2,
      fun n m x => isoMk fun j => α_ (n j) (m j) (x j), ?_, ?_, ?_, ?_, ?_⟩
    · intro m m' n n' x x' u v w; funext j
      change ((u j ▷ n j ≫ m' j ◁ v j) ▷ x j ≫ (m' j ⊗ n' j) ◁ w j) ≫
          (α_ (m' j) (n' j) (x' j)).hom =
        (α_ (m j) (n j) (x j)).hom ≫ u j ▷ (n j ⊗ x j) ≫ m' j ◁ (v j ▷ x j ≫ n' j ◁ w j)
      simp
    · intro m b n x; funext j
      change (balancingAt (m j) b (rfl : i j = i j) (n j)).hom ▷ x j ≫
          (α_ (m j) (b (i j) ⊗ n j) (x j)).hom ≫ m j ◁ (α_ (b (i j)) (n j) (x j)).hom =
        (α_ (m j ⊗ b (i j)) (n j) (x j)).hom ≫
          (balancingAt (m j) b (rfl : i j = i j) (n j ⊗ x j)).hom
      simp [balancingAt]
    · intro m n c x; funext j
      change ((α_ (m j) (n j) (c j)).inv ▷ x j ≫
            (balancingAt (m j ⊗ n j) c (rfl : j = j) (x j)).hom) ≫
          (α_ (m j) (n j) (c j ⊗ x j)).hom =
        (α_ (m j) (n j ⊗ c j) (x j)).hom ≫ m j ◁ (balancingAt (n j) c (rfl : j = j) (x j)).hom
      simp [balancingAt]
    · intro a m n x; funext j
      change ((α_ (a j) (m j) (n j)).hom ▷ x j ≫ (α_ (a j) (m j ⊗ n j) (x j)).hom) ≫
          𝟙 _ ≫ a j ◁ (α_ (m j) (n j) (x j)).hom =
        (α_ (a j ⊗ m j) (n j) (x j)).hom ≫ (α_ (a j) (m j) (n j ⊗ x j)).hom
      simp
    · intro m n x d; funext j
      change (α_ (m j ⊗ n j) (x j) (d (i j))).inv ≫ 𝟙 _ ≫ (α_ (m j) (n j) (x j)).hom ▷ d (i j) =
        (α_ (m j) (n j) (x j ⊗ d (i j))).hom ≫ m j ◁ (α_ (n j) (x j) (d (i j))).inv ≫
          (α_ (m j) (n j ⊗ x j) (d (i j))).inv
      simp
  · refine ⟨fun m n => Iso.refl _,
      fun {_ _ _ _} _ _ => (Category.comp_id _).trans (Category.id_comp _).symm,
      fun m b n => funext fun j => ?_, fun a m n => funext fun j => ?_,
      fun m n d => funext fun j => ?_⟩
    · change (balancingAt (m j) b (rfl : j = j) (n j)).hom ≫ 𝟙 _ ≫ m j ◁ 𝟙 _ =
        𝟙 _ ≫ 𝟙 _ ▷ n j ≫ (α_ (m j) (b j) (n j)).hom
      simp [balancingAt]
    · change (α_ (a j) (m j) (n j)).hom ≫ 𝟙 _ ≫ a j ◁ 𝟙 _ =
        𝟙 _ ≫ 𝟙 _ ▷ n j ≫ (α_ (a j) (m j) (n j)).hom
      simp
    · change (α_ (m j) (n j) (d (i j))).inv ≫ 𝟙 _ ≫ 𝟙 _ ▷ d (i j) =
        𝟙 _ ≫ m j ◁ 𝟙 _ ≫ (α_ (m j) (n j) (d (i j))).inv
      simp

/-- For an injective `i : K → L` the families on `K`, from the algebra on `L` to the one on
`K`, are left adjoint to the same families read backwards. The composite on the algebra on `L`
is the families on `K` through `i` twice. -/
theorem exists_bimoduleAdjunction (hi : Function.Injective i) :
    ∃ h : BimoduleAdjunction (⊤ : SubBrTens k) (X := ⟨famBr k S, trivial⟩)
        (Y := ⟨famBr k T, trivial⟩) (C := ⟨famAlg f g, trivial⟩)
        (D := ⟨famAlg (f ∘ i) (g ∘ i), trivial⟩) ⟨restrictTo k f g i, trivial⟩
        ⟨restrictFrom k f g i, trivial⟩,
      h.MN.1 = restrictTwice k f g i := by
  obtain ⟨cQ, hA, hC⟩ := restrict_left k f g hi
  obtain ⟨cP', cQ', hU', hA', hC'⟩ := restrict_right k f g hi
  exact ⟨
    { MN := ⟨restrictTwice k f g i, trivial⟩
      compMN := restrictComposite f g i
      NM := ⟨restrictNone k f g i, trivial⟩
      compNM := restrictCompositeBack f g i hi
      unit := ⟨restrictRegularHom f g i, trivial⟩
      counit := ⟨restrictCounit k f g i, trivial⟩
      left_zigzag := ⟨_, _, ⟨restrictTo k f g i, trivial⟩, ⟨restrictTo k f g i, trivial⟩,
        restrictTriple f g i hi, cQ, ⟨𝟙 _, trivial⟩, Bicategory.Equivalence.id _,
        ⟨𝟙 _, trivial⟩, isLeftUnitBimodComposite_ofLeftAction _,
        isRightUnitBimodComposite_ofRightAction _, isInducedFunctor_restrict f g i hi, hA, trivial, trivial, hC,
        ⟨Bicategory.leftUnitor _ ≪≫ Bicategory.leftUnitor _⟩⟩
      right_zigzag := ⟨_, _, ⟨restrictFrom k f g i, trivial⟩, ⟨restrictFrom k f g i, trivial⟩,
        cP', cQ', ⟨𝟙 _, trivial⟩, Bicategory.Equivalence.id _, ⟨𝟙 _, trivial⟩,
        isRightUnitBimodComposite_ofRightAction _, isLeftUnitBimodComposite_ofLeftAction _, hU', hA',
        trivial, trivial, hC', ⟨Bicategory.leftUnitor _ ≪≫ Bicategory.leftUnitor _⟩⟩ },
    rfl⟩

end BraidedDualizability.FamilyDual
