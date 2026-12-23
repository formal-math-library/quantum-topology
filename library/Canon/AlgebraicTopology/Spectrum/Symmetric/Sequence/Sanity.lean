import Canon.AlgebraicTopology.HomotopyColimit.Basic.Sanity
import Canon.AlgebraicTopology.Spectrum.Diagram.Basic
import Canon.AlgebraicTopology.Spectrum.Symmetric.Sequence
import Mathlib.Data.Fintype.Perm

universe u

section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

namespace SymmetricSequence.Sanity

/-- Maps of symmetric sequences are the families of `Σₙ`-equivariant maps `Xₙ → Yₙ`
(`S∗^Σ(X, Y) = ∏ₚ S∗^{Σₚ}(Xₚ, Yₚ)`): the hom-sets of `Σ` between different levels
are empty. -/
theorem hom_equiv_equivariant_families {C : Type*} [Category C] (X Y : SymmetricSequence C) :
    Nonempty ((X ⟶ Y) ≃ {f : ∀ n : ℕ, X.obj ⟨n⟩ ⟶ Y.obj ⟨n⟩ //
      ∀ (n : ℕ) (σ : Equiv.Perm (Fin n)),
      X.map (show (⟨n⟩ : PermutationCategory) ⟶ ⟨n⟩ from σ) ≫ f n =
        f n ≫ Y.map (show (⟨n⟩ : PermutationCategory) ⟶ ⟨n⟩ from σ)}) :=
  ⟨{ toFun := fun α => ⟨fun n => α.app ⟨n⟩, fun _ σ => α.naturality σ⟩
     invFun := fun f =>
      { app := fun n => f.1 n.len
        naturality := by
          rintro ⟨m⟩ ⟨n⟩ σ
          obtain rfl : m = n := Fin.equiv_iff_eq.mp ⟨σ⟩
          exact f.2 m σ }
     left_inv := fun _ => rfl
     right_inv := fun _ => rfl }⟩

/-- The representable symmetric set `Σ(3, −)` has `3! = 6` elements at level `3` (the free
`Σ₃`-set on one generator). -/
theorem card_representable_three :
    Nat.card ((coyoneda.obj (op (⟨3⟩ : PermutationCategory)) :
      SymmetricSequence (Type)).obj ⟨3⟩) = 6 := by
  change Nat.card (Equiv.Perm (Fin 3)) = 6
  rw [Nat.card_eq_fintype_card, Fintype.card_perm]
  rfl

/-- `Ev₀` of the symmetric set `Σ(0, −)` is nonempty. -/
theorem eval_zero_representable_zero :
    Nonempty ((eval (Type) 0).obj (coyoneda.obj (op (⟨0⟩ : PermutationCategory)))) :=
  ⟨Equiv.refl (Fin 0)⟩

/-- `Ev₁` of the symmetric set `Σ(0, −)` is empty: there is no bijection `∅ ≃ {0}`. -/
theorem eval_one_representable_zero :
    IsEmpty ((eval (Type) 1).obj (coyoneda.obj (op (⟨0⟩ : PermutationCategory)))) :=
  ⟨fun e => (e.symm 0).elim0⟩

/-- `G_n ⊣ Evₙ`: the free functor is left adjoint to evaluation at the same level. -/
theorem free_adjunction_eval (n : ℕ) : Nonempty (free (Type) n ⊣ eval (Type) n) :=
  ⟨evaluationAdjunctionRight _ _⟩

/-- `(G₁ K)₂` is empty (initial) in sets: `G_n K` is concentrated at level `n`. -/
theorem free_one_obj_two_isEmpty : IsEmpty (((free (Type) 1).obj PUnit).obj ⟨2⟩) :=
  ⟨fun x => PEmpty.elim ((Sigma.desc fun e : (⟨1⟩ : PermutationCategory) ⟶ ⟨2⟩ =>
    absurd (Fin.equiv_iff_eq.mp ⟨e⟩) (by decide) : _ ⟶ PEmpty) x)⟩

/-- Level isomorphisms are exactly the isomorphisms of symmetric sequences. -/
theorem levelEquivalences_isomorphisms {C : Type*} [Category C] :
    levelEquivalences C (MorphismProperty.isomorphisms C) =
      MorphismProperty.isomorphisms (SymmetricSequence C) := by
  ext X Y f
  exact (NatTrans.isIso_iff_isIso_app f).symm

/-- The empty symmetric set. -/
def emptySeq : SymmetricSequence (Type) := (Functor.const _).obj PEmpty

/-- The unique map from the empty symmetric set to `Σ(0, −)`. -/
def emptyToRepZero : emptySeq ⟶ coyoneda.obj (op (⟨0⟩ : PermutationCategory)) where
  app _ := ↾fun x => PEmpty.elim x
  naturality _ _ _ := by ext x; exact PEmpty.elim x

/-- `∅ → Σ(0, −)` is a bijection at every level `n ≥ 1` but not at level `0`, so it is not
a level isomorphism: level `0` counts. -/
theorem not_level_emptyToRepZero :
    ¬ levelEquivalences (Type) (MorphismProperty.isomorphisms (Type)) emptyToRepZero := by
  intro h
  obtain ⟨x, -⟩ := ((isIso_iff_bijective _).mp (h ⟨0⟩)).2 (Equiv.refl (Fin 0))
  exact PEmpty.elim x

/-- In `X ∧ Y` the axis `∗ × Y` is collapsed to the basepoint. -/
theorem smash_collapses_left_axis (X Y : PointedSSet.{u}) :
    lift (toUnit _ ≫ X.hom) (𝟙 _) ≫ pushout.inl (PointedSSet.wedgeInclusion X Y) (toUnit _) =
      toUnit _ ≫ (PointedSSet.smash.obj (X, Y)).hom := by
  simpa [PointedSSet.wedgeInclusion, PointedSSet.smash, coprod.inr_desc,
    coprod.inr_desc_assoc] using
    coprod.inr ≫= pushout.condition (f := PointedSSet.wedgeInclusion X Y) (g := toUnit _)

/-- In `X ∧ Y` the axis `X × ∗` is collapsed to the basepoint. -/
theorem smash_collapses_right_axis (X Y : PointedSSet.{u}) :
    lift (𝟙 _) (toUnit _ ≫ Y.hom) ≫ pushout.inl (PointedSSet.wedgeInclusion X Y) (toUnit _) =
      toUnit _ ≫ (PointedSSet.smash.obj (X, Y)).hom := by
  simpa [PointedSSet.wedgeInclusion, PointedSSet.smash, coprod.inl_desc,
    coprod.inl_desc_assoc] using
    coprod.inl ≫= pushout.condition (f := PointedSSet.wedgeInclusion X Y) (g := toUnit _)

/-- `(X ∧ K)ₙ = Xₙ ∧ K` with `σ ∈ Σₙ` acting as `σ ∧ id_K`. -/
theorem smashRight_map (K : PointedSSet.{u}) (X : SymmetricSequence PointedSSet.{u}) (n : ℕ)
    (σ : Equiv.Perm (Fin n)) :
    ((smashRight.obj K).obj X).map (show (⟨n⟩ : PermutationCategory) ⟶ ⟨n⟩ from σ) =
      PointedSSet.smash.map
        ((X.map (show (⟨n⟩ : PermutationCategory) ⟶ ⟨n⟩ from σ), 𝟙 K) :
          (X.obj ⟨n⟩, K) ⟶ (X.obj ⟨n⟩, K)) :=
  rfl

/-- Universal property of `X ⊗ Y`: maps `X ⊗ Y → Z` are the natural families
`Xₚ ∧ Y_q → Z_{p+q}` (bimorphisms), equivariant for `Σₚ × Σ_q ⊆ Σ_{p+q}`. -/
theorem dayConvolution_hom_equiv (X Y Z : SymmetricSequence PointedSSet.{u}) :
    Nonempty ((dayConvolution.obj (X, Y) ⟶ Z) ≃
      (X.prod Y ⋙ PointedSSet.smash ⟶ tensor PermutationCategory ⋙ Z)) :=
  ⟨Functor.homEquivOfIsLeftKanExtension _ ((tensor _).lanUnit.app (externalSmash.obj (X, Y))) Z⟩

/-- The twist on the summand `Xₚ ∧ Y_q`: swap the factors, include into `(Y ⊗ X)_{q+p}`, then
apply the shuffle `β_{q,p} = ρ_{q,p}`. -/
theorem twist_fac (X Y : SymmetricSequence PointedSSet.{u}) :
    (tensor _).lanUnit.app (externalSmash.obj (X, Y)) ≫
        Functor.whiskerLeft (tensor PermutationCategory) (twist X Y) =
      Functor.whiskerLeft (X.prod Y) PointedSSet.smashSwap ≫
        Functor.whiskerLeft (CategoryTheory.Prod.swap _ _)
          ((tensor _).lanUnit.app (externalSmash.obj (Y, X))) ≫
        Functor.whiskerRight (NatTrans.mk (fun p => (β_ p.2 p.1).hom)
          (fun _ _ f => BraidedCategory.braiding_naturality f.2 f.1) :
          CategoryTheory.Prod.swap _ _ ⋙ tensor PermutationCategory ⟶
            tensor PermutationCategory)
          (dayConvolution.obj (Y, X)) :=
  Functor.descOfIsLeftKanExtension_fac _ _ _ _

/-- The naive swap `Fin (2 + 1) = Fin (1 + 2)` without the shuffle is not natural: it does not
intertwine `σ ⊕ id₁` and `id₁ ⊕ σ` for the transposition `σ ∈ Σ₂`. -/
theorem naive_swap_not_natural :
    ((Equiv.swap 0 1 : Equiv.Perm (Fin 2)) ⊗ₘ (𝟙 (⟨1⟩ : PermutationCategory))) ≫
        (finCongr (Nat.add_comm 2 1) : Fin (2 + 1) ≃ Fin (1 + 2)) ≠
      (finCongr (Nat.add_comm 2 1) : Fin (2 + 1) ≃ Fin (1 + 2)) ≫
        ((𝟙 (⟨1⟩ : PermutationCategory)) ⊗ₘ (Equiv.swap 0 1 : Equiv.Perm (Fin 2))) := by
  intro h
  have := Equiv.congr_fun h 0
  revert this
  decide

/-- The `k`-simplices of `Map(X, Y)` are the maps `X ∧ Δ[k]₊ → Y`. -/
theorem mappingSpace_simplices (X Y : SymmetricSequence PointedSSet.{u}) (k : ℕ) :
    ((mappingSpace Y).obj (op X)).right.obj (op ⦋k⦌) =
      ((smashRight.obj ((disjointBasepoint SSet.{u}).obj Δ[k])).obj X ⟶ Y) :=
  rfl

/-- The basepoint of `Map(X, Y)` is the constant map `X ∧ Δ[k]₊ → ∗ → Y`. -/
theorem mappingSpace_basepoint (X Y : SymmetricSequence PointedSSet.{u}) (k : ℕ)
    (x : (𝟙_ SSet.{u}).obj (op ⦋k⦌)) :
    ((mappingSpace Y).obj (op X)).hom.app (op ⦋k⦌) x = constHom _ _ :=
  rfl

/-- `Hom^Σ(X, Y)ₙ = Map(X ⊗ Σ[n]₊, Y)`. -/
theorem internalHom_obj (X Y : SymmetricSequence PointedSSet.{u}) (n : ℕ) :
    (internalHom X Y).obj ⟨n⟩ =
      (mappingSpace Y).obj (op (dayConvolution.obj (X, representable.obj (op ⟨n⟩)))) :=
  rfl

/-- `(Σ[n]₊)ₘ = Σ(n, m)₊`, the discrete simplicial set on the bijections `n → m` plus a
basepoint. -/
theorem representable_obj (n m : ℕ) :
    (representable.{u}.obj (op ⟨n⟩)).obj ⟨m⟩ =
      (disjointBasepoint SSet.{u}).obj ((Functor.const SimplexCategoryᵒᵖ).obj
        (ULift.{u} ((⟨n⟩ : PermutationCategory) ⟶ ⟨m⟩))) :=
  rfl

/-- The one-point pointed simplicial set `∗ = Δ[0]`. -/
abbrev point : PointedSSet.{u} := Under.mk (𝟙 (𝟙_ SSet.{u}))

/-- The symmetric sequence `∗` that is the point at every level. -/
abbrev pointSeq : SymmetricSequence PointedSSet.{u} := (Functor.const _).obj point

/-- `∗` is terminal in `S∗`. -/
instance (P : PointedSSet.{u}) : Subsingleton (P ⟶ point) :=
  ⟨fun _ _ => Under.UnderMorphism.ext (toUnit_unique _ _)⟩

/-- `∗` is terminal in `S∗^Σ`. -/
instance (X : SymmetricSequence PointedSSet.{u}) : Subsingleton (X ⟶ pointSeq) :=
  ⟨fun _ _ => NatTrans.ext (funext fun n => Subsingleton.elim (α := X.obj n ⟶ point) _ _)⟩

/-- A pointed simplicial set whose basepoint inclusion is an isomorphism is a point, so
maps out of it are unique. -/
theorem hom_ext_of_isIso_hom {P Q : PointedSSet.{u}} (h : IsIso P.hom) (f g : P ⟶ Q) :
    f = g := by
  apply Under.UnderMorphism.ext
  rw [← cancel_epi P.hom, Under.w f, Under.w g]

/-- `A ∧ ∗` is a point (`X ∧ Δ⁰ ≅ Δ⁰`). -/
theorem smash_point_right (A : PointedSSet.{u}) :
    IsIso (PointedSSet.smash.obj (A, point)).hom := by
  refine ⟨⟨toUnit _, toUnit_unique _ _, ?_⟩⟩
  change toUnit _ ≫ pushout.inr _ _ = 𝟙 _
  have h : lift (𝟙 A.right) (toUnit _ ≫ point.hom) ≫
      pushout.inl (PointedSSet.wedgeInclusion A point) (toUnit _) =
        toUnit _ ≫ pushout.inr _ _ := by
    have := coprod.inl ≫= pushout.condition (f := PointedSSet.wedgeInclusion A point)
      (g := toUnit _)
    simp only [PointedSSet.wedgeInclusion, coprod.inl_desc_assoc] at this
    exact this
  have e : (fst _ _ ≫ lift (𝟙 A.right) (toUnit _ ≫ point.hom) :
      A.right ⊗ point.right ⟶ _) = 𝟙 _ := by
    apply CartesianMonoidalCategory.hom_ext
    · simp
    · exact toUnit_unique _ _
  apply pushout.hom_ext
  · dsimp only
    rw [Category.comp_id, ← Category.id_comp (pushout.inl _ _), ← e]
    simp only [Category.assoc, h, comp_toUnit_assoc]
  · rw [← Category.assoc, toUnit_unique (pushout.inr _ _ ≫ toUnit _) (𝟙 _),
      Category.id_comp, Category.comp_id]

/-- `∗ ∧ K` is a point. -/
theorem smash_point_left (K : PointedSSet.{u}) :
    IsIso (PointedSSet.smash.obj (point, K)).hom := by
  refine ⟨⟨toUnit _, toUnit_unique _ _, ?_⟩⟩
  change toUnit _ ≫ pushout.inr _ _ = 𝟙 _
  have h : lift (toUnit _ ≫ point.hom) (𝟙 K.right) ≫
      pushout.inl (PointedSSet.wedgeInclusion point K) (toUnit _) =
        toUnit _ ≫ pushout.inr _ _ := by
    have := coprod.inr ≫= pushout.condition (f := PointedSSet.wedgeInclusion point K)
      (g := toUnit _)
    simp only [PointedSSet.wedgeInclusion, coprod.inr_desc_assoc] at this
    exact this
  have e : (snd _ _ ≫ lift (toUnit _ ≫ point.hom) (𝟙 K.right) :
      point.right ⊗ K.right ⟶ _) = 𝟙 _ := by
    apply CartesianMonoidalCategory.hom_ext
    · exact toUnit_unique _ _
    · simp
  apply pushout.hom_ext
  · dsimp only
    rw [Category.comp_id, ← Category.id_comp (pushout.inl _ _), ← e]
    simp only [Category.assoc, h, comp_toUnit_assoc]
  · rw [← Category.assoc, toUnit_unique (pushout.inr _ _ ≫ toUnit _) (𝟙 _),
      Category.id_comp, Category.comp_id]

/-- Degenerate case of `X ∧ K`: every level of `X ∧ ∗` is a point. -/
theorem smashRight_point_isIso (X : SymmetricSequence PointedSSet.{u}) (n : ℕ) :
    IsIso (((smashRight.obj point).obj X).obj ⟨n⟩).hom :=
  smash_point_right (X.obj ⟨n⟩)

/-- Degenerate case of the Day convolution: `∗ ⊗ Y` is initial, i.e. the zero symmetric
sequence, since each summand `∗ ∧ Y_q` is a point. -/
theorem dayConvolution_point_isInitial (Y : SymmetricSequence PointedSSet.{u}) :
    Nonempty (IsInitial (dayConvolution.obj (pointSeq, Y))) :=
  ⟨IsInitial.ofUniqueHom (fun Z => constHom _ Z) fun Z f => by
    apply (Functor.homEquivOfIsLeftKanExtension _
      ((tensor _).lanUnit.app (externalSmash.obj (pointSeq, Y))) Z).injective
    ext ⟨p, q⟩ : 2
    exact hom_ext_of_isIso_hom (smash_point_left (Y.obj q)) _ _⟩

/-- `Map(X, ∗)` has at most one simplex in each degree. -/
theorem mappingSpace_point_subsingleton (X : SymmetricSequence PointedSSet.{u}) (k : ℕ) :
    Subsingleton (((mappingSpace pointSeq).obj (op X)).right.obj (op ⦋k⦌)) :=
  inferInstanceAs (Subsingleton (_ ⟶ pointSeq))

/-- Maps out of `∗ ∧ K` are unique. -/
theorem subsingleton_smashRight_point_hom (K : PointedSSet.{u})
    (Y : SymmetricSequence PointedSSet.{u}) :
    Subsingleton ((smashRight.obj K).obj pointSeq ⟶ Y) :=
  ⟨fun _ _ => NatTrans.ext (funext fun _ => hom_ext_of_isIso_hom (smash_point_left K) _ _)⟩

/-- `Map(∗, Y)` has at most one simplex in each degree, since `∗ ∧ Δ[k]₊ = ∗`. -/
theorem mappingSpace_from_point_subsingleton (Y : SymmetricSequence PointedSSet.{u}) (k : ℕ) :
    Subsingleton (((mappingSpace Y).obj (op pointSeq)).right.obj (op ⦋k⦌)) :=
  subsingleton_smashRight_point_hom _ Y

/-- Degenerate case of the internal hom: `Hom^Σ(X, ∗)ₙ` has at most one simplex in
each degree. -/
theorem internalHom_point_subsingleton (X : SymmetricSequence PointedSSet.{u}) (n k : ℕ) :
    Subsingleton (((internalHom X pointSeq).obj ⟨n⟩).right.obj (op ⦋k⦌)) :=
  mappingSpace_point_subsingleton _ k

/-- `Hom^Σ(∗, Y)ₙ = Map(∗ ⊗ Σ[n]₊, Y)` has at most one simplex in each degree, since
`∗ ⊗ Σ[n]₊` is the zero sequence. -/
theorem internalHom_from_point_subsingleton (Y : SymmetricSequence PointedSSet.{u}) (n k : ℕ) :
    Subsingleton (((internalHom pointSeq Y).obj ⟨n⟩).right.obj (op ⦋k⦌)) := by
  obtain ⟨hW⟩ := dayConvolution_point_isInitial (representable.{u}.obj (op ⟨n⟩))
  let F := smashRight.obj ((disjointBasepoint SSet.{u}).obj Δ[k])
  have := subsingleton_smashRight_point_hom ((disjointBasepoint SSet.{u}).obj Δ[k]) Y
  refine ⟨fun (f g : F.obj (dayConvolution.obj (pointSeq, representable.obj (op ⟨n⟩))) ⟶
    Y) => ?_⟩
  have e := hW.hom_ext (constHom _ pointSeq ≫ constHom pointSeq _) (𝟙 _)
  rw [← Category.id_comp f, ← Category.id_comp g, ← F.map_id, ← e, F.map_comp,
    Category.assoc, Category.assoc, Subsingleton.elim (F.map (constHom pointSeq _) ≫ f)]

/-- `∅ ⨿ B ≅ B` through the right inclusion. -/
theorem isIso_coprod_inr_of_isInitial {A B : SSet.{u}} (hA : IsInitial A) :
    IsIso (coprod.inr : B ⟶ A ⨿ B) := by
  refine ⟨⟨coprod.desc (hA.to _) (𝟙 _), coprod.inr_desc _ _, ?_⟩⟩
  apply coprod.hom_ext
  · rw [coprod.inl_desc_assoc, Category.comp_id]; exact hA.hom_ext _ _
  · rw [coprod.inr_desc_assoc, Category.id_comp, Category.comp_id]

/-- `Σ[n]₊` at a level `m ≠ n` is the point `∅₊`: there are no bijections `n → m`. -/
theorem representable_ne_isIso {n m : ℕ} (h : n ≠ m) :
    IsIso ((representable.{u}.obj (op ⟨n⟩)).obj ⟨m⟩).hom := by
  have hE : IsEmpty (ULift.{u} ((⟨n⟩ : PermutationCategory) ⟶ ⟨m⟩)) :=
    ⟨fun e => h (Fin.equiv_iff_eq.mp ⟨e.down⟩)⟩
  have hA : IsInitial ((Functor.const SimplexCategoryᵒᵖ).obj
      (uliftFunctor.{u}.obj ((coyoneda.obj (op (⟨n⟩ : PermutationCategory))).obj ⟨m⟩)) :
        SSet.{u}) :=
    IsInitial.ofUniqueHom (fun Z => { app := fun _ => ↾fun x => (hE.false x).elim
                                      naturality := fun _ _ _ => by
                                        ext x; exact (hE.false x).elim })
      fun Z f => by ext _ x; exact (hE.false x).elim
  exact isIso_coprod_inr_of_isInitial hA

/-- Positive case of HSS's level equivalences: identities are level weak equivalences. -/
theorem levelWeakEquivalences_id (X : SymmetricSequence PointedSSet.{u}) :
    levelWeakEquivalences (𝟙 X) :=
  fun _ => HomotopyColimitSanity.isWeakEquivalence_id _

/-- The discrete simplicial set on a type. -/
abbrev discreteSSet (T : Type u) : SSet.{u} := (Functor.const SimplexCategoryᵒᵖ).obj T

theorem app_map_discrete {Y : SSet.{u}} {T : Type u} (φ : Y ⟶ discreteSSet T)
    {m n : SimplexCategoryᵒᵖ} (θ : m ⟶ n) (y : Y.obj m) : φ.app n (Y.map θ y) = φ.app m y :=
  NatTrans.naturality_apply φ θ y

theorem app_stdSimplex_discrete {m : ℕ} {T : Type u} (φ : Δ[m] ⟶ discreteSSet T)
    {k : SimplexCategoryᵒᵖ} (y : Δ[m].obj k) : φ.app k y = SSet.yonedaEquiv φ := by
  have hy : y = Δ[m].map (SSet.stdSimplex.objEquiv y).op (SSet.yonedaEquiv (𝟙 Δ[m])) := by
    rw [SSet.stdSimplex.map_objEquiv_op_apply, Equiv.symm_apply_apply]; rfl
  rw [hy, app_map_discrete, ← SSet.yonedaEquiv_comp, Category.id_comp]

/-- Discrete simplicial sets are Kan complexes. -/
instance kanComplex_discrete (T : Type u) : SSet.KanComplex (discreteSSet T) := by
  rw [SSet.KanComplex.iff]
  intro n i f hf
  obtain ⟨j, hj⟩ := exists_ne i
  have key : ∀ k (hk : k ≠ i), SSet.yonedaEquiv (f k hk) = SSet.yonedaEquiv (f j hj) := by
    intro k hk
    cases n with
    | zero => obtain rfl : k = j := by omega
              rfl
    | succ n =>
      have hδ : ∀ (a : Fin (n + 2)) (g : Δ[n + 1] ⟶ discreteSSet T),
          SSet.yonedaEquiv (SSet.stdSimplex.δ a ≫ g) = SSet.yonedaEquiv g := fun a g => by
        rw [SSet.yonedaEquiv_comp, app_stdSimplex_discrete]
      rcases lt_trichotomy k j with h | rfl | h
      · rw [← hδ (j.pred (Fin.ne_zero_of_lt h)) (f k hk),
          ← hδ (k.castPred (Fin.ne_last_of_lt h)) (f j hj), hf k j hk hj h]
      · rfl
      · rw [← hδ (j.castPred (Fin.ne_last_of_lt h)) (f k hk),
          ← hδ (k.pred (Fin.ne_zero_of_lt h)) (f j hj), hf j k hj hk h]
  refine ⟨SSet.yonedaEquiv.symm (show T from SSet.yonedaEquiv (f j hj)), fun k hk => ?_⟩
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp, app_stdSimplex_discrete, Equiv.apply_symm_apply, key k hk]

/-- Homotopic maps into a discrete simplicial set are equal. -/
theorem eq_of_homotopy_discrete {A : SSet.{u}} {T : Type u} {f g : A ⟶ discreteSSet T}
    (H : SSet.Homotopy f g) : f = g := by
  have h0 : ∀ a : A _⦋0⦌, f.app _ a = g.app _ a := by
    intro a
    let z : (A ⊗ Δ[1] : SSet.{u}) _⦋1⦌ :=
      (A.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op a, SSet.yonedaEquiv (𝟙 Δ[1]))
    have e0 : SSet.ι₀.app _ a = (A ⊗ Δ[1] : SSet.{u}).map (SimplexCategory.δ 1).op z := by
      refine Prod.ext ?_ ?_
      · change a = A.map _ (A.map _ a)
        rw [← Functor.map_comp_apply, ← op_comp, Subsingleton.elim (_ ≫ _) (𝟙 ⦋0⦌), op_id,
          Functor.map_id_apply]
      · ext j; fin_cases j; rfl
    have e1 : SSet.ι₁.app _ a = (A ⊗ Δ[1] : SSet.{u}).map (SimplexCategory.δ 0).op z := by
      refine Prod.ext ?_ ?_
      · change a = A.map _ (A.map _ a)
        rw [← Functor.map_comp_apply, ← op_comp, Subsingleton.elim (_ ≫ _) (𝟙 ⦋0⦌), op_id,
          Functor.map_id_apply]
      · ext j; fin_cases j; rfl
    have hf := congrArg (fun φ : A ⟶ discreteSSet T => φ.app (op ⦋0⦌) a) H.h₀
    have hg := congrArg (fun φ : A ⟶ discreteSSet T => φ.app (op ⦋0⦌) a) H.h₁
    refine hf.symm.trans (Eq.trans ?_ hg)
    change H.h.app _ (SSet.ι₀.app _ a) = H.h.app _ (SSet.ι₁.app _ a)
    rw [e0, e1, app_map_discrete, app_map_discrete]
  ext n a
  exact (app_map_discrete f (SimplexCategory.const ⦋0⦌ n.unop 0).op a).symm.trans
    ((h0 _).trans (app_map_discrete g _ a))

/-- Maps into a discrete simplicial set related by chains of homotopies are equal. -/
theorem eq_of_eqvGen_discrete {A : SSet.{u}} {T : Type u} {f g : A ⟶ discreteSSet T}
    (h : Relation.EqvGen (fun a b : A ⟶ discreteSSet T ↦ Nonempty (SSet.Homotopy a b)) f g) :
    f = g := by
  induction h with
  | rel _ _ H => exact eq_of_homotopy_discrete H.some
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- The constant map with value `v` into a discrete simplicial set. -/
def constTo (A : SSet.{u}) {T : Type u} (v : T) : A ⟶ discreteSSet T where
  app _ := ↾fun _ => v

/-- The basepoint inclusion `∗ → A₊` is not a weak equivalence when `A` has a vertex: tested
against the discrete Kan complex on `{0, 1}`, the maps `A₊ → {0, 1}` sending `A` to `1`, resp.
`0`, and the basepoint to `0` agree on `∗` but are not homotopic. -/
theorem not_isWeakEquivalence_basepoint_plus {A : SSet.{u}} (a : A _⦋0⦌) :
    ¬ SSet.IsWeakEquivalence (toUnit (𝟙_ SSet.{u}) ≫
      ((disjointBasepoint SSet.{u}).obj A).hom) := fun h => by
  let K := discreteSSet (ULift.{u} Bool)
  have := (h K).2 (coprod.desc (constTo A ⟨true⟩) (constTo _ ⟨false⟩))
    (constTo _ ⟨false⟩) (by
      rw [toUnit_unit, Category.id_comp]
      change Relation.EqvGen _ (coprod.inr ≫ _) (coprod.inr ≫ _)
      rw [coprod.inr_desc]
      exact .refl _)
  have e := congrArg (fun φ : ((disjointBasepoint SSet.{u}).obj A).right ⟶ K =>
    (coprod.inl ≫ φ).app (op ⦋0⦌) a) (eq_of_eqvGen_discrete this)
  simp only [coprod.inl_desc] at e
  exact Bool.noConfusion (congrArg ULift.down e : true = false)

/-- The map `∗ → Σ[0]₊ = G₀ S⁰` of symmetric sequences, which at level `0` is
`∗ → S⁰ = Δ[0]₊`. -/
noncomputable def pointToRepZero : pointSeq.{u} ⟶ representable.obj (op ⟨0⟩) :=
  constHom _ _

/-- Exclusion: `∗ → Σ[0]₊` is not a level weak equivalence; at level `0` it is the basepoint
inclusion `∗ → S⁰`, which the discrete Kan complex on two points detects. -/
theorem not_levelWeakEquivalences_pointToRepZero :
    ¬ levelWeakEquivalences pointToRepZero.{u} := fun h =>
  not_isWeakEquivalence_basepoint_plus (A := (Functor.const SimplexCategoryᵒᵖ).obj
    (ULift.{u} ((⟨0⟩ : PermutationCategory) ⟶ ⟨0⟩))) ⟨𝟙 _⟩ (h ⟨0⟩)

/-- The symmetry of `∧` is an involution. -/
theorem smashSwap_swap (A B : PointedSSet.{u}) :
    PointedSSet.smashSwap.app (A, B) ≫ PointedSSet.smashSwap.app (B, A) = 𝟙 _ := by
  apply Under.UnderMorphism.ext
  apply pushout.hom_ext
  · erw [Under.comp_right, pushout.inl_desc_assoc, Category.assoc, pushout.inl_desc,
      SymmetricCategory.symmetry_assoc]
  · erw [Under.comp_right, pushout.inr_desc_assoc, Category.id_comp, pushout.inr_desc,
      Category.id_comp]

/-- The summand inclusion `Xₚ ∧ Y_q → (X ⊗ Y)_{p+q}` (the unit of the Kan extension). -/
noncomputable def incl (X Y : SymmetricSequence PointedSSet.{u}) (p q : PermutationCategory) :
    PointedSSet.smash.obj (X.obj p, Y.obj q) ⟶
      (dayConvolution.obj (X, Y)).obj ((tensor PermutationCategory).obj (p, q)) :=
  ((tensor _).lanUnit.app (externalSmash.obj (X, Y))).app (p, q)

/-- The factor swap `A ∧ B → B ∧ A`. -/
noncomputable def swapApp (A B : PointedSSet.{u}) :
    PointedSSet.smash.obj (A, B) ⟶ PointedSSet.smash.obj (B, A) :=
  PointedSSet.smashSwap.app (A, B)

/-- The block shuffle `β_{q,p} : q + p → p + q` of `Σ`. -/
def shuffle (p q : PermutationCategory) :
    (tensor PermutationCategory).obj (q, p) ⟶ (tensor PermutationCategory).obj (p, q) :=
  (β_ q p).hom

/-- `β_{p,q} ∘ β_{q,p} = id`. -/
theorem shuffle_shuffle (p q : PermutationCategory) :
    shuffle q p ≫ shuffle p q = 𝟙 _ :=
  SymmetricCategory.symmetry _ _

/-- The factor swap is an involution. -/
theorem swapApp_swap (A B : PointedSSet.{u}) : swapApp A B ≫ swapApp B A = 𝟙 _ :=
  smashSwap_swap A B

/-- The factor swap is natural. -/
theorem swapApp_naturality {A A' B B' : PointedSSet.{u}} (f : A ⟶ A') (g : B ⟶ B') :
    PointedSSet.smash.map ((f, g) : (A, B) ⟶ (A', B')) ≫ swapApp A' B' =
      swapApp A B ≫ PointedSSet.smash.map ((g, f) : (B, A) ⟶ (B', A')) :=
  PointedSSet.smashSwap.naturality ((f, g) : (A, B) ⟶ (A', B'))

/-- The twist on the summand `Xₚ ∧ Y_q`, componentwise. -/
theorem twist_fac_app (X Y : SymmetricSequence PointedSSet.{u}) (p q : PermutationCategory) :
    incl X Y p q ≫ (twist X Y).app ((tensor _).obj (p, q)) =
      swapApp (X.obj p) (Y.obj q) ≫ incl Y X q p ≫
        (dayConvolution.obj (Y, X)).map (shuffle p q) :=
  NatTrans.congr_app (Functor.descOfIsLeftKanExtension_fac _ _ _ _) (p, q)

/-- `f ⊗ g` on the summand `Xₚ ∧ Y_q` is `fₚ ∧ g_q`. -/
theorem incl_dayConvolution_map {X X' Y Y' : SymmetricSequence PointedSSet.{u}}
    (f : X ⟶ X') (g : Y ⟶ Y') (p q : PermutationCategory) :
    incl X Y p q ≫
        (dayConvolution.map ((f, g) : (X, Y) ⟶ (X', Y'))).app ((tensor _).obj (p, q)) =
      PointedSSet.smash.map ((f.app p, g.app q) : (X.obj p, Y.obj q) ⟶ (X'.obj p, Y'.obj q)) ≫
        incl X' Y' p q :=
  (NatTrans.congr_app ((tensor _).lanUnit.naturality
    (externalSmash.map ((f, g) : (X, Y) ⟶ (X', Y')))) (p, q)).symm

/-- The twist is an isomorphism, inverse to the twist the other way:
`τ_{Y,X} ∘ τ_{X,Y} = id` (the symmetry of `S∗^Σ`). -/
theorem twist_twist (X Y : SymmetricSequence PointedSSet.{u}) :
    twist X Y ≫ twist Y X = 𝟙 _ := by
  apply Functor.hom_ext_of_isLeftKanExtension _
    ((tensor _).lanUnit.app (externalSmash.obj (X, Y)))
  ext ⟨p, q⟩ : 2
  change incl X Y p q ≫ (twist X Y).app _ ≫ (twist Y X).app _ = incl X Y p q ≫ 𝟙 _
  rw [reassoc_of% (twist_fac_app X Y p q), (twist Y X).naturality,
    reassoc_of% (twist_fac_app Y X q p), ← Functor.map_comp, shuffle_shuffle,
    CategoryTheory.Functor.map_id, Category.comp_id,
    reassoc_of% (swapApp_swap (X.obj p) (Y.obj q))]

/-- The twist is natural in `(X, Y)`: `τ ∘ (f ⊗ g) = (g ⊗ f) ∘ τ`. -/
theorem twist_naturality {X X' Y Y' : SymmetricSequence PointedSSet.{u}} (f : X ⟶ X')
    (g : Y ⟶ Y') :
    dayConvolution.map ((f, g) : (X, Y) ⟶ (X', Y')) ≫ twist X' Y' =
      twist X Y ≫ dayConvolution.map ((g, f) : (Y, X) ⟶ (Y', X')) := by
  apply Functor.hom_ext_of_isLeftKanExtension _
    ((tensor _).lanUnit.app (externalSmash.obj (X, Y)))
  ext ⟨p, q⟩ : 2
  change incl X Y p q ≫ (dayConvolution.map _).app _ ≫ (twist X' Y').app _ =
    incl X Y p q ≫ (twist X Y).app _ ≫ (dayConvolution.map _).app _
  rw [reassoc_of% (incl_dayConvolution_map f g p q), twist_fac_app,
    reassoc_of% (twist_fac_app X Y p q),
    (dayConvolution.map ((g, f) : (Y, X) ⟶ (Y', X'))).naturality (shuffle p q),
    reassoc_of% (incl_dayConvolution_map g f q p),
    reassoc_of% (swapApp_naturality (f.app p) (g.app q))]

/-- Test, level clause: the sphere sequence `S = (S⁰, S¹, …)` in `TopCat` is a
symmetric sequence whose level `n` is `Sⁿ = OnePoint ℝⁿ`. -/
theorem sphereFunctor_obj (n : ℕ) :
    Nonempty ((eval TopCat.{0} n).obj PermutationCategory.sphereFunctor ≅
      TopCat.of (OnePoint.sphere n)) :=
  ⟨Iso.refl _⟩

/-- Test, action clause: the transposition of `Σ₂` acts nontrivially on `S²`; it
swaps the coordinates of `(1, 0)`. -/
theorem sphereFunctor_swap_ne_id :
    PermutationCategory.sphereFunctor.map
      (show (⟨2⟩ : PermutationCategory) ⟶ ⟨2⟩ from Equiv.swap 0 1) ≠ 𝟙 _ := by
  intro h
  have h1 := ConcreteCategory.congr_hom h (OnePoint.some ![1, 0])
  have h2 : (fun i => ![(1 : ℝ), 0] ((Equiv.swap (0 : Fin 2) 1).symm i)) = ![1, 0] :=
    OnePoint.coe_injective h1
  have h3 := congrFun h2 0
  simp at h3

/-- `Σ → core(FintypeCat)` is faithful. -/
theorem toCoreFintypeCat_faithful : PermutationCategory.toCoreFintypeCat.Faithful :=
  ⟨fun h => FintypeCat.equivEquivIso.injective (congrArg CoreHom.iso h)⟩

/-- `Σ → core(FintypeCat)` is full: every bijection `Fin m ≃ Fin n` comes from `Σ`. -/
theorem toCoreFintypeCat_full : PermutationCategory.toCoreFintypeCat.Full :=
  ⟨fun f => ⟨FintypeCat.equivEquivIso.symm f.iso,
    CoreHom.ext (FintypeCat.equivEquivIso.apply_symm_apply _)⟩⟩

/-- `Σ → core(FintypeCat)` is essentially surjective: `A ≅ Fin |A|`; with the two
previous propositions, `Σ` is a skeleton of finite sets and bijections. -/
theorem toCoreFintypeCat_essSurj : PermutationCategory.toCoreFintypeCat.EssSurj :=
  ⟨fun A => ⟨⟨Nat.card A.of⟩, ⟨Core.isoMk (x := PermutationCategory.toCoreFintypeCat.obj
    ⟨Nat.card A.of⟩) (y := A) (FintypeCat.equivEquivIso (Finite.equivFin A.of).symm)⟩⟩⟩

/-- The extension of `X` to finite sets and bijections restricts back to `X` along
`Σ → core(FintypeCat)`. -/
theorem extendToFinite_restrict {C : Type*} [Category C] (X : SymmetricSequence C) :
    Nonempty (PermutationCategory.toCoreFintypeCat ⋙ (extendToFinite C).obj X ≅ X) := by
  let e : PermutationCategory.toCoreFintypeCat ⋙ PermutationCategory.ofCoreFintypeCat ≅
      𝟭 PermutationCategory :=
    NatIso.ofComponents (fun n => ⟨(Finite.equivFin (Fin n.len)).symm, Finite.equivFin _,
      Equiv.symm_trans_self _, Equiv.self_trans_symm _⟩) fun {m n} τ => Equiv.ext fun x => by
        change (Finite.equivFin (Fin n.len)).symm (Finite.equivFin (Fin n.len)
          ((FintypeCat.equivEquivIso.symm (FintypeCat.equivEquivIso (A := FintypeCat.of (Fin m.len))
            (B := FintypeCat.of (Fin n.len)) τ))
              ((Finite.equivFin (Fin m.len)).symm x))) =
              (show Fin m.len ≃ Fin n.len from τ) ((Finite.equivFin (Fin m.len)).symm x)
        simp only [Equiv.symm_apply_apply]
  exact ⟨(Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight e X ≪≫ X.leftUnitor⟩

/-- Non-instance, stated for every map: no map from the empty symmetric set to `Σ(0, −)` is a
level isomorphism. Such a map is a bijection at every level `n ≥ 1` (both sides are empty), so
this catches level equivalences that skip level `0`.
Catalogue: ht-def-level-equivalence-2. -/
theorem not_level_iso_empty_to_repZero
    (f : (Functor.const PermutationCategory).obj PEmpty ⟶
      coyoneda.obj (op (⟨0⟩ : PermutationCategory))) :
    ¬ levelEquivalences (Type) (MorphismProperty.isomorphisms (Type)) f := by
  intro h
  obtain ⟨x, -⟩ := ((isIso_iff_bijective _).mp (h ⟨0⟩)).2 (Equiv.refl (Fin 0))
  exact PEmpty.elim x

/-- `(G₂ ∗)₂ = ∐_{Σ₂} ∗` in sets has `2! = 2` elements (the free `Σ₂`-set on a point).
Catches a carrier that drops the permutation actions (`Discrete ℕ ⥤ C`), where it has one.
Catalogue: ht-def-symmetric-sequence. -/
theorem card_free_two_two : Nat.card ((eval (Type) 2).obj ((free (Type) 2).obj PUnit)) = 2 := by
  change Nat.card (∐ fun _ : (⟨2⟩ : PermutationCategory) ⟶ ⟨2⟩ => PUnit.{1}) = 2
  rw [Nat.card_congr ((Types.coproductIso _).toEquiv.trans (Equiv.sigmaPUnit _))]
  change Nat.card (Equiv.Perm (Fin 2)) = 2
  rw [Nat.card_eq_fintype_card, Fintype.card_perm]
  rfl

/-- Functoriality of `X ∧ K` in `K` acts on the `K` factor: at the constant sequence on `K`,
`(X ∧ f)ₙ = id ∧ f`. Catches `X ∧ K` taken as `K ∧ Xₙ`, where it is `f ∧ id`.
Catalogue: ht-def-smash-product-of-a-symmetric-sequence-with-a-pointed-simplic. -/
theorem smashRight_map_const_app (K : PointedSSet.{u}) (f : K ⟶ K) (n : ℕ) :
    ((smashRight.map f).app ((Functor.const PermutationCategory).obj K)).app ⟨n⟩ =
      PointedSSet.smash.map ((𝟙 K, f) : (K, K) ⟶ (K, K)) :=
  rfl

/-- The codiscrete simplicial set on `Bool`, whose `k`-simplices are the
`(k + 1)`-tuples of booleans. -/
def codiscreteBool : SSet.{0} where
  obj k := Fin (k.unop.len + 1) → Bool
  map θ := ↾fun x => x ∘ θ.unop.toOrderHom

/-- `S⁰` as the discrete simplicial set on `Bool`, pointed at `false`. -/
abbrev boolPt : PointedSSet.{0} := Under.mk (constTo _ false)

/-- The constant tuple `false` in `codiscreteBool`. -/
def codiscreteFalse : 𝟙_ SSet.{0} ⟶ codiscreteBool where
  app _ := ↾fun _ _ => false

/-- The codiscrete simplicial set on `Bool`, pointed at the constant tuple `false`. -/
abbrev codiscretePt : PointedSSet.{0} := Under.mk codiscreteFalse

/-- `Δ[1] → codiscreteBool`, a simplex `s` going to the tuple `j ↦ (s j = 1)`. -/
def pathToCodiscrete : Δ[1] ⟶ codiscreteBool where
  app _ := ↾fun s j => decide ((SSet.stdSimplex.objEquiv s).toOrderHom j = 1)

/-- `(b, x) ↦ (j ↦ b ∧ x j)`. -/
def andMap : boolPt.right ⊗ codiscreteBool ⟶ codiscreteBool where
  app _ := ↾fun p j => p.1 && p.2 j

/-- The map `boolPt ∧ Δ[1]₊ → codiscretePt` on the product, `(b, s) ↦ b ∧ s`. -/
noncomputable def pathSmashAux : boolPt.right ⊗ ((disjointBasepoint SSet.{0}).obj Δ[1]).right ⟶
    codiscreteBool :=
  lift (fst _ _) (snd _ _ ≫ coprod.desc pathToCodiscrete codiscreteFalse) ≫ andMap

/-- `pathSmashAux` sends the wedge `boolPt ∨ Δ[1]₊` to the basepoint, so it descends to
`boolPt ∧ Δ[1]₊`. -/
theorem pathSmashAux_wedge :
    PointedSSet.wedgeInclusion boolPt ((disjointBasepoint SSet.{0}).obj Δ[1]) ≫ pathSmashAux =
      toUnit _ ≫ codiscreteFalse := by
  have hr : ((disjointBasepoint SSet.{0}).obj Δ[1]).hom ≫
      coprod.desc pathToCodiscrete codiscreteFalse = codiscreteFalse := coprod.inr_desc _ _
  apply coprod.hom_ext
  · rw [PointedSSet.wedgeInclusion, coprod.inl_desc_assoc, pathSmashAux]
    ext k b
    refine funext fun j => ?_
    cases b
    · rfl
    · exact congr_fun (ConcreteCategory.congr_hom (NatTrans.congr_app hr k) ⟨⟩) j
  · rw [PointedSSet.wedgeInclusion, coprod.inr_desc_assoc, pathSmashAux]
    ext k x
    rfl

/-- The 1-simplex of `Map(boolPt, codiscretePt)` (constant sequences) given by
`pathSmashAux` at every level. -/
noncomputable def pathMap :
    (smashRight.obj ((disjointBasepoint SSet.{0}).obj Δ[1])).obj
      ((Functor.const PermutationCategory).obj boolPt) ⟶
      (Functor.const PermutationCategory).obj codiscretePt where
  app _ := Under.homMk (pushout.desc pathSmashAux codiscreteFalse pathSmashAux_wedge)
    (pushout.inr_desc _ _ _)
  naturality _ _ _ := by
    change PointedSSet.smash.map (𝟙 (boolPt, (disjointBasepoint SSet.{0}).obj Δ[1])) ≫ _ =
      _ ≫ 𝟙 codiscretePt
    erw [CategoryTheory.Functor.map_id, Category.id_comp]

/-- On the summand `boolPt × Δ[0]₊` of `boolPt ∧ Δ[0]₊`, restricting `pathMap` along
`id ∧ a` is `pathSmashAux ∘ (id × a)`. -/
theorem pathMap_inl
    (a : (disjointBasepoint SSet.{0}).obj Δ[0] ⟶ (disjointBasepoint SSet.{0}).obj Δ[1]) :
    pushout.inl (PointedSSet.wedgeInclusion boolPt ((disjointBasepoint SSet.{0}).obj Δ[0]))
      (toUnit _) ≫ (PointedSSet.smash.map ((𝟙 boolPt, a) : (boolPt, _) ⟶ (boolPt, _))).right ≫
        (pathMap.app ⟨0⟩).right = (𝟙 boolPt.right ⊗ₘ a.right) ≫ pathSmashAux := by
  change pushout.inl _ _ ≫ pushout.desc _ _ _ ≫ pushout.desc _ _ _ = _
  erw [pushout.inl_desc_assoc, Category.assoc, pushout.inl_desc]
  rfl

/-- Non-degeneracy of the simplicial directions of `Map(X, Y)`: for `X` the constant sequence on
`S⁰ = boolPt` and `Y` the constant sequence on `codiscretePt`, the two face maps
`d₀, d₁ : Map(X, Y)₁ → Map(X, Y)₀` differ on the path `pathMap`. Catches a mapping space built
from `Δ[0]` in every degree (all faces equal), or one whose `k`-simplices ignore `Δ[k]`.
Catalogue: ht-def-mapping-space-simplicial-enrichment. -/
theorem mappingSpace_faces_ne :
    ∃ X Y : SymmetricSequence PointedSSet.{0},
      ((mappingSpace Y).obj (op X)).right.map (SimplexCategory.δ (n := 0) 0).op ≠
        ((mappingSpace Y).obj (op X)).right.map (SimplexCategory.δ (n := 0) 1).op := by
  refine ⟨(Functor.const _).obj boolPt, (Functor.const _).obj codiscretePt, fun h => ?_⟩
  have e := ConcreteCategory.congr_hom h pathMap
  change (smashRight.map ((disjointBasepoint SSet).map
      (SSet.stdSimplex.map (SimplexCategory.δ 0)))).app _ ≫ pathMap =
    (smashRight.map ((disjointBasepoint SSet).map
      (SSet.stdSimplex.map (SimplexCategory.δ 1)))).app _ ≫ pathMap at e
  have hC : ∀ f : Δ[0] ⟶ Δ[1], coprod.inl ≫ coprod.map f (𝟙 (𝟙_ SSet.{0})) ≫
      coprod.desc pathToCodiscrete codiscreteFalse = f ≫ pathToCodiscrete := by
    intro f
    rw [coprod.inl_map_assoc, coprod.inl_desc]
  have e0 := fun i : Fin 2 => pathMap_inl ((disjointBasepoint SSet.{0}).map
    (SSet.stdSimplex.map (SimplexCategory.δ (n := 0) i)))
  have e1 : pushout.inl (PointedSSet.wedgeInclusion boolPt ((disjointBasepoint SSet.{0}).obj Δ[0]))
      (toUnit _) ≫ (PointedSSet.smash.map ((𝟙 boolPt, (disjointBasepoint SSet.{0}).map
        (SSet.stdSimplex.map (SimplexCategory.δ (n := 0) 0))) : (boolPt, _) ⟶ (boolPt, _))).right ≫
          (pathMap.app ⟨0⟩).right =
      pushout.inl (PointedSSet.wedgeInclusion boolPt ((disjointBasepoint SSet.{0}).obj Δ[0]))
      (toUnit _) ≫ (PointedSSet.smash.map ((𝟙 boolPt, (disjointBasepoint SSet.{0}).map
        (SSet.stdSimplex.map (SimplexCategory.δ (n := 0) 1))) : (boolPt, _) ⟶ (boolPt, _))).right ≫
          (pathMap.app ⟨0⟩).right :=
    congrArg (fun φ => pushout.inl _ _ ≫ Under.Hom.right (NatTrans.app φ ⟨0⟩)) e
  rw [e0, e0] at e1
  let v : Δ[0] _⦋0⦌ := SSet.stdSimplex.const 0 0 _
  have e2 := congr_fun (ConcreteCategory.congr_hom (NatTrans.congr_app e1 (op ⦋0⦌))
    (show (boolPt.right ⊗ ((disjointBasepoint SSet.{0}).obj Δ[0]).right) _⦋0⦌ from
      ((true, (coprod.inl : Δ[0] ⟶ Δ[0] ⨿ 𝟙_ SSet.{0}).app _ v) :
        Bool × (Δ[0] ⨿ 𝟙_ SSet.{0}) _⦋0⦌))) 0
  have e3 := (congr_fun (ConcreteCategory.congr_hom (NatTrans.congr_app
    (hC (SSet.stdSimplex.map (SimplexCategory.δ (n := 0) 0))) _) v) 0).symm.trans
      (e2.trans (congr_fun (ConcreteCategory.congr_hom (NatTrans.congr_app
        (hC (SSet.stdSimplex.map (SimplexCategory.δ (n := 0) 1))) _) v) 0))
  exact Bool.noConfusion e3

/-- `A ∧ ∗ = ∗` with the point `∗ = Δ[0]` written out as `Under.mk (𝟙 (𝟙_ SSet))`. Catches the
unreduced product `A × ∗ ≅ A` in place of the smash product, which is a point only when `A` is.
Catalogue: ht-def-smash-product-of-a-symmetric-sequence-with-a-pointed-simplic. -/
theorem smash_unit_right_isIso (A : PointedSSet.{u}) :
    IsIso (PointedSSet.smash.obj (A, Under.mk (𝟙 (𝟙_ SSet.{u})))).hom :=
  smash_point_right A

/-- The retraction `core(FintypeCat) → Σ` keeps the bijection, so the transposition of
`Fin 2` goes to a non-identity permutation of `Fin |Fin 2|`. Catches a retraction that keeps
only the cardinality and sends every bijection `A ≃ B` to the cast `Fin |A| ≃ Fin |B|`, under
which the extension of `X` to finite sets carries the trivial action.
Catalogue: ht-con-tensor-product-and-twist-isomorphism-via-functors-on-finite. -/
theorem ofCoreFintypeCat_map_swap_ne_id :
    PermutationCategory.ofCoreFintypeCat.map (PermutationCategory.toCoreFintypeCat.map
      (show (⟨2⟩ : PermutationCategory) ⟶ ⟨2⟩ from Equiv.swap (0 : Fin 2) 1)) ≠ 𝟙 _ := by
  intro h
  have h1 := Equiv.ext_iff.mp h (Finite.equivFin (Fin 2) 0)
  change Finite.equivFin (Fin 2) (FintypeCat.equivEquivIso.symm (FintypeCat.equivEquivIso
    (A := FintypeCat.of (Fin 2)) (B := FintypeCat.of (Fin 2)) (Equiv.swap 0 1))
      ((Finite.equivFin (Fin 2)).symm (Finite.equivFin (Fin 2) 0))) =
        Finite.equivFin (Fin 2) 0 at h1
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, Equiv.swap_apply_left] at h1
  exact absurd ((Finite.equivFin (Fin 2)).injective h1) (by decide)

/-- In `A ⨿ B` no vertex of `A` meets a vertex of `B`. -/
theorem coprod_inl_app_ne_inr_app {A B : SSet.{u}} (a : A _⦋0⦌) (b : B _⦋0⦌) :
    (coprod.inl : A ⟶ A ⨿ B).app _ a ≠ (coprod.inr : B ⟶ A ⨿ B).app _ b := by
  intro h
  have h1 := ConcreteCategory.congr_hom (NatTrans.congr_app (coprod.inl_desc
    (constTo A (⟨true⟩ : ULift.{u} Bool)) (constTo B ⟨false⟩)) (op ⦋0⦌)) a
  have h2 := ConcreteCategory.congr_hom (NatTrans.congr_app (coprod.inr_desc
    (constTo A (⟨true⟩ : ULift.{u} Bool)) (constTo B ⟨false⟩)) (op ⦋0⦌)) b
  rw [NatTrans.comp_app, ConcreteCategory.comp_apply, h] at h1
  rw [NatTrans.comp_app, ConcreteCategory.comp_apply] at h2
  exact Bool.noConfusion (congrArg ULift.down (h1.symm.trans h2) : true = false)

/-- The range of `⟨𝟙, ∗ ↦ y⟩ : X → X × Y` is `X × {y}`. -/
theorem range_lift_id_toUnit_comp (X : SSet.{u}) {Y : SSet.{u}} (y : 𝟙_ SSet.{u} ⟶ Y) :
    SSet.Subcomplex.range (lift (𝟙 X) (toUnit _ ≫ y)) =
      (⊤ : X.Subcomplex).prod (SSet.Subcomplex.range y) := by
  have e : lift (𝟙 X) (toUnit _ ≫ y) = (ρ_ X).inv ≫ (𝟙 X ⊗ₘ y) := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [lift_fst, Category.assoc, tensorHom_fst, rightUnitor_inv_fst_assoc]
    · rw [lift_snd, Category.assoc, tensorHom_snd, rightUnitor_inv_snd_assoc]
  rw [e, SSet.Subcomplex.range_comp, SSet.Subcomplex.range_eq_top, SSet.Subcomplex.image_top,
    SSet.Subcomplex.range_tensorHom, SSet.Subcomplex.range_eq_top (𝟙 X)]

/-- The range of `⟨∗ ↦ x, 𝟙⟩ : Y → X × Y` is `{x} × Y`. -/
theorem range_lift_toUnit_comp_id {X : SSet.{u}} (Y : SSet.{u}) (x : 𝟙_ SSet.{u} ⟶ X) :
    SSet.Subcomplex.range (lift (toUnit _ ≫ x) (𝟙 Y)) =
      (SSet.Subcomplex.range x).prod (⊤ : Y.Subcomplex) := by
  have e : lift (toUnit _ ≫ x) (𝟙 Y) = (λ_ Y).inv ≫ (x ⊗ₘ 𝟙 Y) := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [lift_fst, Category.assoc, tensorHom_fst, leftUnitor_inv_fst_assoc]
    · rw [lift_snd, Category.assoc, tensorHom_snd, leftUnitor_inv_snd_assoc]
  rw [e, SSet.Subcomplex.range_comp, SSet.Subcomplex.range_eq_top, SSet.Subcomplex.image_top,
    SSet.Subcomplex.range_tensorHom, SSet.Subcomplex.range_eq_top (𝟙 Y)]

/-- The range of `A ⨿ B → Z` is the union of the ranges of its two components. -/
theorem range_coprod_desc {A B Z : SSet.{u}} (a : A ⟶ Z) (b : B ⟶ Z) :
    SSet.Subcomplex.range (coprod.desc a b) =
      SSet.Subcomplex.range a ⊔ SSet.Subcomplex.range b := by
  apply le_antisymm
  · have f : coprod.desc a b = coprod.desc (SSet.Subcomplex.lift a le_sup_left)
        (SSet.Subcomplex.lift b le_sup_right) ≫
          (SSet.Subcomplex.range a ⊔ SSet.Subcomplex.range b).ι := by
      apply coprod.hom_ext
      · rw [coprod.inl_desc, coprod.inl_desc_assoc, SSet.Subcomplex.lift_ι]
      · rw [coprod.inr_desc, coprod.inr_desc_assoc, SSet.Subcomplex.lift_ι]
    rw [f]
    exact (Subfunctor.range_comp_le _ _).trans (Subfunctor.range_ι _).le
  · have hl := Subfunctor.range_comp_le (coprod.inl : A ⟶ A ⨿ B) (coprod.desc a b)
    have hr := Subfunctor.range_comp_le (coprod.inr : B ⟶ A ⨿ B) (coprod.desc a b)
    rw [coprod.inl_desc] at hl
    rw [coprod.inr_desc] at hr
    exact sup_le hl hr

/-- `X ⨿ Y → X × Y` is the map `X ⨿ Y → X ∨ Y` followed by the inclusion of the wedge.
Catalogue: ht-def-smash-product-2. -/
theorem toWedge_wedgeι (X Y : PointedSSet.{u}) :
    PointedSSet.toWedge X Y ≫ PointedSSet.wedgeι X Y = PointedSSet.wedgeInclusion X Y :=
  rfl

/-- `X ⨿ Y → X ∨ Y` is an epimorphism.
Catalogue: ht-def-smash-product-2. -/
theorem toWedge_epi (X Y : PointedSSet.{u}) : Epi (PointedSSet.toWedge X Y) :=
  inferInstance

/-- The image of the wedge inclusion in `X × Y` is the union of the subcomplexes
`X × range Y.hom` and `range X.hom × Y`, i.e. of the two copies of `X` and `Y` through the
basepoints.
Catalogue: ht-def-smash-product-2. -/
theorem range_wedgeι (X Y : PointedSSet.{u}) :
    SSet.Subcomplex.range (PointedSSet.wedgeι X Y) =
      (⊤ : X.right.Subcomplex).prod (SSet.Subcomplex.range Y.hom) ⊔
        (SSet.Subcomplex.range X.hom).prod (⊤ : Y.right.Subcomplex) := by
  have e : SSet.Subcomplex.range (PointedSSet.wedgeι X Y) =
      SSet.Subcomplex.range (PointedSSet.wedgeInclusion X Y) :=
    Subfunctor.range_ι (SSet.Subcomplex.range (PointedSSet.wedgeInclusion X Y))
  rw [e, PointedSSet.wedgeInclusion, range_coprod_desc, range_lift_id_toUnit_comp,
    range_lift_toUnit_comp_id]

/-- The smash product is the printed pushout (3.8.8.2) of `X × Y ← X ∨ Y → ∗`: the square of
`smash` along `X ⨿ Y → X × Y` is also a pushout square along the inclusion of the wedge.
Catalogue: ht-def-smash-product-2. -/
theorem isPushout_wedgeι (X Y : PointedSSet.{u}) :
    IsPushout (PointedSSet.wedgeι X Y) (toUnit _)
      (pushout.inl (PointedSSet.wedgeInclusion X Y) (toUnit _))
      (pushout.inr (PointedSSet.wedgeInclusion X Y) (toUnit _)) := by
  have w : PointedSSet.wedgeι X Y ≫ pushout.inl (PointedSSet.wedgeInclusion X Y) (toUnit _) =
      toUnit _ ≫ pushout.inr (PointedSSet.wedgeInclusion X Y) (toUnit _) := by
    apply (cancel_epi (PointedSSet.toWedge X Y)).1
    rw [reassoc_of% (toWedge_wedgeι X Y), pushout.condition, comp_toUnit_assoc]
  refine IsPushout.of_isColimit (c := PushoutCocone.mk _ _ w) ?_
  refine PushoutCocone.IsColimit.mk _
    (fun s => pushout.desc s.inl s.inr (by
      rw [← toWedge_wedgeι, Category.assoc, s.condition, comp_toUnit_assoc]))
    (fun s => pushout.inl_desc _ _ _) (fun s => pushout.inr_desc _ _ _) ?_
  intro s m h1 h2
  apply pushout.hom_ext
  · exact h1.trans (pushout.inl_desc _ _ _).symm
  · exact h2.trans (pushout.inr_desc _ _ _).symm

/-- `X ⨿ Y → X × Y` is never a monomorphism: the basepoints of the two summands are distinct
vertices of `X ⨿ Y` with the same image `(x, y)`.
Catalogue: ht-def-smash-product-2. -/
theorem not_mono_wedgeInclusion (X Y : PointedSSet.{u}) :
    ¬ Mono (PointedSSet.wedgeInclusion X Y) := by
  intro h
  have e : X.hom ≫ (coprod.inl : X.right ⟶ X.right ⨿ Y.right) = Y.hom ≫ coprod.inr := by
    refine h.right_cancellation _ _ ?_
    simp only [PointedSSet.wedgeInclusion, Category.assoc, coprod.inl_desc, coprod.inr_desc]
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, lift_fst, Category.assoc, lift_fst, Category.comp_id,
        ← Category.assoc, toUnit_unique (Y.hom ≫ toUnit _) (𝟙 _), Category.id_comp]
    · rw [Category.assoc, lift_snd, Category.assoc, lift_snd, Category.comp_id,
        ← Category.assoc, toUnit_unique (X.hom ≫ toUnit _) (𝟙 _), Category.id_comp]
  exact coprod_inl_app_ne_inr_app _ _
    (ConcreteCategory.congr_hom (NatTrans.congr_app e (op ⦋0⦌)) PUnit.unit)

/-- The fold map `∗ ⨿ ∗ → ∗ × ∗` is not a monomorphism, where the printed
arrow `∗ ∨ ∗ → ∗ × ∗` is an isomorphism.
Catalogue: ht-def-smash-product-2. -/
theorem not_mono_wedgeInclusion_pt :
    ¬ Mono (PointedSSet.wedgeInclusion (Under.mk (𝟙 (𝟙_ SSet.{u})))
      (Under.mk (𝟙 (𝟙_ SSet.{u})))) :=
  not_mono_wedgeInclusion _ _

/-- The inclusion `S⁰ ∨ S⁰ → S⁰ × S⁰` of the wedge is a monomorphism, with
`S⁰ = ∗ ⨿ ∗` pointed at its second vertex.
Catalogue: ht-def-smash-product-2. -/
theorem mono_wedgeι_sphereZero :
    Mono (PointedSSet.wedgeι (Under.mk (coprod.inr : 𝟙_ SSet.{u} ⟶ 𝟙_ SSet.{u} ⨿ 𝟙_ SSet.{u}))
      (Under.mk (coprod.inr : 𝟙_ SSet.{u} ⟶ 𝟙_ SSet.{u} ⨿ 𝟙_ SSet.{u}))) :=
  inferInstance

/-- The wedge `S⁰ ∨ S⁰` is a proper part of `S⁰ × S⁰`: it misses the vertex `(a, a)`, where `a`
is the vertex of `S⁰ = ∗ ⨿ ∗` other than the basepoint.
Catalogue: ht-def-smash-product-2. -/
theorem exists_vertex_not_mem_wedge_sphereZero :
    ∃ z : ((Under.mk (coprod.inr : 𝟙_ SSet.{u} ⟶ 𝟙_ SSet.{u} ⨿ 𝟙_ SSet.{u})).right ⊗
        (Under.mk (coprod.inr : 𝟙_ SSet.{u} ⟶ 𝟙_ SSet.{u} ⨿ 𝟙_ SSet.{u})).right : SSet.{u}) _⦋0⦌,
      z ∉ (SSet.Subcomplex.range (PointedSSet.wedgeι
        (Under.mk (coprod.inr : 𝟙_ SSet.{u} ⟶ 𝟙_ SSet.{u} ⨿ 𝟙_ SSet.{u}))
        (Under.mk (coprod.inr : 𝟙_ SSet.{u} ⟶ 𝟙_ SSet.{u} ⨿ 𝟙_ SSet.{u})))).obj (op ⦋0⦌) := by
  refine ⟨((coprod.inl : 𝟙_ SSet.{u} ⟶ 𝟙_ SSet.{u} ⨿ 𝟙_ SSet.{u}).app _ PUnit.unit,
    (coprod.inl : 𝟙_ SSet.{u} ⟶ 𝟙_ SSet.{u} ⨿ 𝟙_ SSet.{u}).app _ PUnit.unit), ?_⟩
  rw [range_wedgeι]
  rintro (⟨-, t, ht⟩ | ⟨⟨t, ht⟩, -⟩)
  · exact coprod_inl_app_ne_inr_app _ _ ht.symm
  · exact coprod_inl_app_ne_inr_app _ _ ht.symm

/-- Dictionary at `α = 1`: on the summand `Xₚ ∧ Y_q` the twist is `(x, y) ↦ (y, x)` into
`(Y ⊗ X)_{q+p}` followed by `finAddFlip : q + p → p + q`, HSS's shuffle `ρ_{q,p}`.
Catalogue: ht-def-twist-isomorphism-symmetry-natural-transformation-of-a-monoi. -/
theorem twist_fac_app_finAddFlip (X Y : SymmetricSequence PointedSSet.{u}) (p q : ℕ) :
    incl X Y ⟨p⟩ ⟨q⟩ ≫ (twist X Y).app ((tensor _).obj (⟨p⟩, ⟨q⟩)) =
      swapApp (X.obj ⟨p⟩) (Y.obj ⟨q⟩) ≫ incl Y X ⟨q⟩ ⟨p⟩ ≫
        (dayConvolution.obj (Y, X)).map
          (show (tensor PermutationCategory).obj (⟨q⟩, ⟨p⟩) ⟶
            (tensor PermutationCategory).obj (⟨p⟩, ⟨q⟩) from
              (finAddFlip : Fin (q + p) ≃ Fin (p + q))) :=
  twist_fac_app X Y ⟨p⟩ ⟨q⟩

/-- `ρ_{q,p}(i) = i + p` on the first block `1 ≤ i ≤ q` (here `0`-indexed).
Catalogue: ht-def-twist-isomorphism-symmetry-natural-transformation-of-a-monoi. -/
theorem shuffle_castAdd (p q : ℕ) (i : Fin q) :
    (show Fin (q + p) ≃ Fin (p + q) from shuffle ⟨p⟩ ⟨q⟩) (Fin.castAdd p i) = Fin.natAdd p i :=
  finAddFlip_apply_castAdd i p

/-- `ρ_{q,p}(i) = i - q` on the second block `q < i ≤ p + q` (here `0`-indexed).
Catalogue: ht-def-twist-isomorphism-symmetry-natural-transformation-of-a-monoi. -/
theorem shuffle_natAdd (p q : ℕ) (j : Fin p) :
    (show Fin (q + p) ≃ Fin (p + q) from shuffle ⟨p⟩ ⟨q⟩) (Fin.natAdd q j) = Fin.castAdd q j :=
  finAddFlip_apply_natAdd j q

/-- Inside the domain: `ρ_{1,2}(1) = 3` (`0 ↦ 2` here).
Catalogue: ht-def-twist-isomorphism-symmetry-natural-transformation-of-a-monoi. -/
theorem shuffle_one_two_zero : (show Fin 3 ≃ Fin 3 from shuffle ⟨2⟩ ⟨1⟩) 0 = 2 := by
  decide

/-- At the edge `i = p + q`: `ρ_{1,2}(3) = 2` (`2 ↦ 1` here).
Catalogue: ht-def-twist-isomorphism-symmetry-natural-transformation-of-a-monoi. -/
theorem shuffle_one_two_two : (show Fin 3 ≃ Fin 3 from shuffle ⟨2⟩ ⟨1⟩) 2 = 1 := by
  decide

/-- The twist's shuffle is not the inverse shuffle: `ρ_{1,2} ≠ ρ_{1,2}⁻¹ = ρ_{2,1}`.
Catalogue: ht-def-twist-isomorphism-symmetry-natural-transformation-of-a-monoi. -/
theorem shuffle_one_two_ne_symm :
    (show Fin 3 ≃ Fin 3 from shuffle ⟨2⟩ ⟨1⟩) ≠ (show Fin 3 ≃ Fin 3 from shuffle ⟨2⟩ ⟨1⟩).symm := by
  intro h
  have := Equiv.congr_fun h 0
  revert this
  decide

end SymmetricSequence.Sanity

end
