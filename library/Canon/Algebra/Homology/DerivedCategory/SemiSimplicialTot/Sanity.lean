import Canon.Algebra.Homology.DerivedCategory.SemiSimplicialTot

universe v u

open CategoryTheory Limits Simplicial

namespace SimplicialFiberedSystem.Sanity

/-- The face map `δ₀ : [0] → [1]` (image `{1}`).
Catalogue: rt-con-cosimplicial-realization-functor-e-tot. -/
def δ₀ : Fin 1 ↪o Fin 2 :=
  ⟨⟨fun _ ↦ 1, fun a b _ ↦ Subsingleton.elim a b⟩, fun {a b} ↦ by simp [Subsingleton.elim a b]⟩

/-- The face map `δ₁ : [0] → [1]` (image `{0}`).
Catalogue: rt-con-cosimplicial-realization-functor-e-tot. -/
def δ₁ : Fin 1 ↪o Fin 2 :=
  ⟨⟨fun _ ↦ 0, fun a b _ ↦ Subsingleton.elim a b⟩, fun {a b} ↦ by simp [Subsingleton.elim a b]⟩

/-- The face signs are `(-1)^i`: `δ₀ ↦ 1`, `δ₁ ↦ -1`.
Catalogue: rt-con-cosimplicial-realization-functor-e-tot. -/
theorem faceSign_δ :
    SemiSimplexCategory.faceSign δ₀ = 1 ∧ SemiSimplexCategory.faceSign δ₁ = -1 := by
  decide

variable {B : Type u} [Category.{v} B] [Preadditive B]

variable (B) in
/-- The strict system: every fibre is `B`, every inverse image is the identity functor and every
comparison isomorphism is the identity.
Catalogue: rt-con-cosimplicial-realization-functor-e-tot. -/
def strictSystem : SimplicialFiberedSystem B where
  fiber _ := B
  pull _ := 𝟭 B
  pullComp _ _ := Iso.refl _
  pullId _ := Iso.refl _
  pullComp_assoc _ _ _ _ := by simp
  pullComp_id_left _ _ := by simp
  pullComp_id_right _ _ := by simp
  pullBase _ := 𝟭 B
  pushBase _ := 𝟭 B
  adj _ := Adjunction.id
  pullBaseComp _ := Iso.refl _
  pullBaseComp_comp _ _ _ := by simp
  pullBaseComp_id _ _ := by simp

variable (S : SimplicialFiberedSystem B)

/-- The higher components `d(a)`, `b(a) - s(a) > 1`, of `e^*K` vanish.
Catalogue: rt-con-cosimplicial-realization-functor-e-tot. -/
theorem eStarD_higher (K : CochainComplex B ℤ) (q : ℤ) {n m : ℕ} (a : ⦋n⦌ₛ ⟶ ⦋m⦌ₛ)
    (h : n + 2 ≤ m) : S.eStarD K q n m a = 0 := by
  simp [SimplicialFiberedSystem.eStarD, show m ≠ n by omega, show m ≠ n + 1 by omega]
  exact comp_zero

/-- On row `1` the identity component of `e^*K` is `-p(e_1)^* d_K`: the sign `(-1)^n`.
Catalogue: rt-con-cosimplicial-realization-functor-e-tot. -/
theorem eStarD_id_one (K : CochainComplex B ℤ) (q : ℤ) (a : ⦋1⦌ₛ ⟶ ⦋1⦌ₛ) :
    S.eStarD K q 1 1 a = (S.pullBaseComp a).hom.app _ ≫
      (-(S.pullBase 1).map (K.d (q - ((1 : ℕ) : ℤ)) (q + 1 - ((1 : ℕ) : ℤ)))) := by
  simp only [SimplicialFiberedSystem.eStarD, ↓reduceIte, pow_one, neg_smul, one_smul]
  rfl

variable [S.IsCoherent]

/-- For `K` strictly bounded below by `M`, `e^*K` lies in `C(tot A₊)⁺` (`K^{n,m} = p(e_n)^*K^m`).
Catalogue: rt-def-bounded-below-total-complexes-direct-image-functor-e. -/
theorem eStar_totPlus (K : CochainComplex B ℤ) (M : ℤ) [K.IsStrictlyGE M] :
    S.totPlus (S.eStar K) :=
  ⟨M, fun n _ _ ↦ (S.pullBase n).map_isZero (K.isZero_of_isStrictlyGE M _ (by omega))⟩

/-- `e_#` of a zero complex is zero in every degree: each summand `p(e_n)_#(0)` vanishes.
Catalogue: rt-def-bounded-below-total-complexes-direct-image-functor-e. -/
theorem isZero_eSharpX [HasFiniteBiproducts B] (K : S.totPlus.FullSubcategory)
    (hK : IsZero K.obj) (p : ℤ) : IsZero (eSharpX K p) := by
  have h : ∀ n : ℕ, IsZero ((S.pushBase n).obj ((K.obj.X p).obj n)) := fun n ↦ by
    have := (S.adj n).isRightAdjoint
    exact (S.pushBase n).map_isZero
      ((S.row n).map_isZero ((HomologicalComplex.eval _ _ p).map_isZero hK))
  rw [IsZero.iff_id_eq_zero]
  exact biproduct.hom_ext _ _ fun j ↦ (h j).eq_of_tgt _ _

/-- Identities are quasi-isomorphisms of `C(tot A₊)`.
Catalogue: rt-def-quasi-isomorphisms-derived-category-d. -/
theorem quasiIso_id [∀ n, CategoryWithHomology (S.fiber n)] (K : CochainComplex S.Tot ℤ) :
    S.quasiIso (𝟙 K) := fun n ↦ by rw [CategoryTheory.Functor.map_id]; infer_instance

/-- Isomorphisms are quasi-isomorphisms of `C(tot A₊)`.
Catalogue: rt-def-quasi-isomorphisms-derived-category-d. -/
theorem quasiIso_of_isIso [∀ n, CategoryWithHomology (S.fiber n)] {K L : CochainComplex S.Tot ℤ}
    (f : K ⟶ L) [IsIso f] : S.quasiIso f := fun _ ↦ inferInstance

/-- The zero endomorphism of a complex one of whose rows has nonzero homology is not a
quasi-isomorphism.
Catalogue: rt-def-quasi-isomorphisms-derived-category-d. -/
theorem not_quasiIso_zero [∀ n, CategoryWithHomology (S.fiber n)] (K : CochainComplex S.Tot ℤ)
    (n : ℕ) (i : ℤ) (hK : ¬ IsZero ((((S.row n).mapHomologicalComplex _).obj K).homology i)) :
    ¬ S.quasiIso (0 : K ⟶ K) := by
  intro h
  have h₁ := h n
  rw [Functor.map_zero] at h₁
  have h₂ := (quasiIsoAt_iff_isIso_homologyMap _ i).1 (h₁.quasiIsoAt i)
  rw [HomologicalComplex.homologyMap_zero] at h₂
  refine hK ((IsZero.iff_id_eq_zero _).2 ?_)
  set A := (((S.row n).mapHomologicalComplex _).obj K).homology i
  rw [← IsIso.hom_inv_id (0 : A ⟶ A), zero_comp]

end SimplicialFiberedSystem.Sanity

namespace SimplicialFiberedSystem.Sanity.SemiSimplicialTotNew

open SimplicialFiberedSystem.Sanity

variable {B : Type u} [Category.{v} B] [Preadditive B]

/-- The identity of `tot(A₊)` has `Id`-component the identity in every row, for every system
(no `IsCoherent` assumed); catches `TotHom.id` decided as zero.
Catalogue: rt-con-total-category-tot. -/
theorem idComponent_totHomId (S : SimplicialFiberedSystem B) (X : S.Tot) (n : ℕ) :
    (TotHom.id X).idComponent n = 𝟙 (X.obj n) := by
  simp [TotHom.idComponent, TotHom.id]

/-- The identity of `tot(A₊)` vanishes off the identities: its component at `a : Δ_n → Δ_m`,
`n ≠ m`, is zero.
Catalogue: rt-con-total-category-tot. -/
theorem totHomId_apply_of_ne (S : SimplicialFiberedSystem B) (X : S.Tot) {n m : ℕ}
    (a : ⦋n⦌ₛ ⟶ ⦋m⦌ₛ) (h : n ≠ m) : TotHom.id X n m a = 0 := by
  simp [TotHom.id, h]

/-- On the strict system the `Id_{Δ_0}`-component of a composite in `tot(A₊)` is the composite of
the `Id_{Δ_0}`-components (the only factorisation of `Id_{Δ_0}` is `Id ≫ Id`); catches a sign or
a wrong summand in the composition law.
Catalogue: rt-con-total-category-tot. -/
theorem strict_totHomComp_zero_zero {X Y Z : (strictSystem B).Tot}
    (f : (strictSystem B).TotHom X Y) (g : (strictSystem B).TotHom Y Z) :
    f.comp g 0 0 (𝟙 _) = f 0 0 (𝟙 _) ≫ g 0 0 (𝟙 _) := by
  have hhom : ∀ (k : Fin 1) (γ γ' : ⦋0⦌ₛ ⟶ ⦋(k : ℕ)⦌ₛ), γ = γ' := fun k γ γ' ↦ by
    obtain rfl : k = 0 := Subsingleton.elim _ _
    refine SemiSimplexCategory.hom_ext (DFunLike.coe_injective (funext fun i ↦ ?_))
    exact Fin.ext (by simp only [Fin.isValue, Fin.val_zero] at *; omega)
  have hhom' : ∀ (k : Fin 1) (β β' : ⦋(k : ℕ)⦌ₛ ⟶ ⦋0⦌ₛ), β = β' := fun k β β' ↦ by
    obtain rfl : k = 0 := Subsingleton.elim _ _
    refine SemiSimplexCategory.hom_ext (DFunLike.coe_injective (funext fun i ↦ ?_))
    exact Fin.ext (by simp only [Fin.isValue, Fin.val_zero] at *; omega)
  let x₀ : SemiSimplexCategory.Factorization (𝟙 ⦋0⦌ₛ) := ⟨⟨0, 𝟙 _, 𝟙 _⟩, Category.comp_id _⟩
  have hx : ∀ x : SemiSimplexCategory.Factorization (𝟙 ⦋0⦌ₛ), x = x₀ := by
    rintro ⟨⟨k, γ, β⟩, hγβ⟩
    obtain rfl : k = 0 := Fin.fin_one_eq_zero k
    obtain rfl := hhom 0 γ (𝟙 _)
    obtain rfl := hhom' 0 β (𝟙 _)
    rfl
  let := Fintype.ofFinite (SemiSimplexCategory.Factorization (𝟙 ⦋0⦌ₛ))
  have : Subsingleton (SemiSimplexCategory.Factorization (𝟙 ⦋0⦌ₛ)) :=
    ⟨fun x y ↦ (hx x).trans (hx y).symm⟩
  simp only [TotHom.comp]
  convert Fintype.sum_subsingleton _ x₀
  show _ = 𝟙 _ ≫ 𝟙 _ ≫ f 0 0 (𝟙 _) ≫ g 0 0 (𝟙 _)
  rw [Category.id_comp, Category.id_comp]

/-- Membership in `C(tot A₊)⁺` read in total degrees: `K` lies in it iff for some `M` the row-`n`
part of `K^p` vanishes whenever `p < n + M` (the vanishing region moves up with `n`); catches the
bound read in degree `m` instead of `n + m`.
Catalogue: rt-def-bounded-below-total-complexes-direct-image-functor-e. -/
theorem totPlus_iff (S : SimplicialFiberedSystem B) [S.IsCoherent]
    (K : CochainComplex S.Tot ℤ) :
    S.totPlus K ↔ ∃ M : ℤ, ∀ (n : ℕ) (p : ℤ), p < n + M → IsZero ((K.X p).obj n) := by
  refine ⟨fun ⟨M, hM⟩ ↦ ⟨M, fun n p hp ↦ ?_⟩, fun ⟨M, hM⟩ ↦ ⟨M, fun n m hm ↦ hM n _ (by omega)⟩⟩
  simpa using hM n (p - n) (by omega)

end SimplicialFiberedSystem.Sanity.SemiSimplicialTotNew

namespace SimplicialFiberedSystem.Sanity.EStarFaces

variable {B : Type u} [Category.{v} B] [Preadditive B]

/-- Test (e^* node, characterisation 3): the face components of `d(e^*K)` on the strict system
are `+1` at `δ₀` and `-1` at `δ₁` times the identification `K^q = K^{q+1-1}`. -/
theorem strict_eStarD_δ₀ (K : CochainComplex B ℤ) (q : ℤ) :
    (Sanity.strictSystem B).eStarD K q 0 1 (SemiSimplexCategory.homEquiv.symm Sanity.δ₀) =
      (K.XIsoOfEq (by omega : q - ((0 : ℕ) : ℤ) = q + 1 - ((1 : ℕ) : ℤ))).hom := by
  simp [SimplicialFiberedSystem.eStarD, Sanity.strictSystem, Sanity.faceSign_δ.1]
  erw [Category.id_comp, one_smul]

theorem strict_eStarD_δ₁ (K : CochainComplex B ℤ) (q : ℤ) :
    (Sanity.strictSystem B).eStarD K q 0 1 (SemiSimplexCategory.homEquiv.symm Sanity.δ₁) =
      -(K.XIsoOfEq (by omega : q - ((0 : ℕ) : ℤ) = q + 1 - ((1 : ℕ) : ℤ))).hom := by
  simp [SimplicialFiberedSystem.eStarD, Sanity.strictSystem, Sanity.faceSign_δ.2]
  erw [Category.id_comp]
  exact neg_one_smul ℤ (M := (K.X (q - 0) ⟶ K.X (q + 1 - 1))) _

/-- Row `n` of the differential of `e^*K` is `(-1)^n p(e_n)^* d_K`.
Catalogue: rt-con-cosimplicial-realization-functor-e-tot. -/
theorem row_eStar (S : SimplicialFiberedSystem B) [S.IsCoherent] (K : CochainComplex B ℤ)
    (q : ℤ) (n : ℕ) :
    (S.row n).map ((S.eStar K).d q (q + 1)) =
      ((-1 : ℤ) ^ n) • (S.pullBase n).map (K.d (q - n) (q + 1 - n)) := by
  have h : (S.eStar K).d q (q + 1) = S.eStarD K q := by simp [SimplicialFiberedSystem.eStar]
  rw [h]
  show (S.eStarD K q).idComponent n = _
  simp [SimplicialFiberedSystem.eStarD, SimplicialFiberedSystem.TotHom.idComponent]
  rw [S.pullBaseComp_id]
  exact (S.pullId n).inv_hom_id_app_assoc _ _

end SimplicialFiberedSystem.Sanity.EStarFaces

namespace SimplicialFiberedSystem.Sanity.DerivedPlusQuasiIso

variable {B : Type u} [Category.{v} B] [Preadditive B]

variable (S : SimplicialFiberedSystem B) [S.IsCoherent]

/-- Test (quasi-isomorphism node): the class `DerivedPlus` inverts contains every
quasi-isomorphism of `C(tot A₊)` between objects of `C(tot A₊)⁺`. -/
theorem derivedPlus_class_of_quasiIso [∀ n, CategoryWithHomology (S.fiber n)]
    {K L : CochainComplex S.Tot ℤ} (g : K ⟶ L)
    (hK : S.homotopyPlus ((HomotopyCategory.quotient _ _).obj K))
    (hL : S.homotopyPlus ((HomotopyCategory.quotient _ _).obj L)) (hg : S.quasiIso g) :
    (MorphismProperty.inverseImage (fun _ _ f ↦ ∀ n, HomotopyCategory.quasiIso _ _
      (((S.row n).mapHomotopyCategory _).map f)) S.homotopyPlus.ι)
      (ObjectProperty.homMk (P := S.homotopyPlus) (X := ⟨_, hK⟩) (Y := ⟨_, hL⟩)
        ((HomotopyCategory.quotient _ _).map g)) := by
  intro n
  change HomotopyCategory.quasiIso _ _
    (((S.row n).mapHomotopyCategory _).map ((HomotopyCategory.quotient _ _).map g))
  rw [Functor.mapHomotopyCategory_map]
  exact (HomotopyCategory.quotient_map_mem_quasiIso_iff _).2
    ((HomologicalComplex.mem_quasiIso_iff _).2 (hg n))

/-- ... and the localisation functor sends it to an isomorphism. -/
theorem isIso_Q_of_quasiIso [∀ n, CategoryWithHomology (S.fiber n)]
    {K L : CochainComplex S.Tot ℤ} (g : K ⟶ L)
    (hK : S.homotopyPlus ((HomotopyCategory.quotient _ _).obj K))
    (hL : S.homotopyPlus ((HomotopyCategory.quotient _ _).obj L)) (hg : S.quasiIso g) :
    IsIso ((MorphismProperty.Q _).map
      (ObjectProperty.homMk (P := S.homotopyPlus) (X := ⟨_, hK⟩) (Y := ⟨_, hL⟩)
        ((HomotopyCategory.quotient _ _).map g)) : _ ⟶ (_ : S.DerivedPlus)) :=
  MorphismProperty.Q_inverts _ _ (derivedPlus_class_of_quasiIso S g hK hL hg)

/-- The quasi-isomorphism condition is invariant under homotopy.
Catalogue: rt-def-quasi-isomorphisms-derived-category-d. -/
theorem quasiIso_iff_of_homotopy [∀ n, CategoryWithHomology (S.fiber n)]
    {K L : CochainComplex S.Tot ℤ} {f g : K ⟶ L} (h : Homotopy f g) :
    S.quasiIso f ↔ S.quasiIso g :=
  forall_congr' fun n => by
    simp only [quasiIso_iff, quasiIsoAt_iff_isIso_homologyMap,
      ((S.row n).mapHomotopy h).homologyMap_eq]

end SimplicialFiberedSystem.Sanity.DerivedPlusQuasiIso

namespace SimplicialFiberedSystem.Sanity.TotEmbedding

/-- The only endomorphism of `⦋n⦌ₛ` is the identity. -/
theorem hom_self_eq_id {n : ℕ} (f : ⦋n⦌ₛ ⟶ ⦋n⦌ₛ) : f = 𝟙 _ := by
  have hs : ∀ {p : ℕ} (h : Fin p ↪o Fin p), Set.range h = Set.univ := fun h ↦
    Set.range_eq_univ.2 (Finite.injective_iff_surjective.1 h.injective)
  ext1
  rw [← OrderEmbedding.range_inj, hs, hs]

variable {B : Type u} [Category.{v} B] [Preadditive B]

/-- Test (tot(A₊)): on the strict system the composite at a face `a : [0] → [1]` is the sum
over its two factorisations, through `[0]` and through `[1]`; catches a composition law that
keeps only the identity factorisations or drops the cross terms.
Catalogue: rt-con-total-category-tot. -/
theorem strict_totHomComp_face {X Y Z : (strictSystem B).Tot}
    (f : (strictSystem B).TotHom X Y) (g : (strictSystem B).TotHom Y Z) (a : ⦋0⦌ₛ ⟶ ⦋1⦌ₛ) :
    f.comp g 0 1 a = (f 0 0 (𝟙 _) ≫ g 0 1 a : ((strictSystem B).pull a).obj (X.obj 0) ⟶ _) +
      f 0 1 a ≫ g 1 1 (𝟙 _) := by
  let := Fintype.ofFinite (SemiSimplexCategory.Factorization a)
  simp only [TotHom.comp]
  rw [Fintype.sum_eq_add (α := SemiSimplexCategory.Factorization a)
    ⟨⟨0, 𝟙 _, a⟩, Category.id_comp _⟩ ⟨⟨1, a, 𝟙 _⟩, Category.comp_id _⟩
    (fun h ↦ by simpa using congrArg (fun x : SemiSimplexCategory.Factorization a ↦ (x.1.1 : ℕ)) h)]
  · congr 1 <;> exact (Category.id_comp _).trans (Category.id_comp _)
  · rintro ⟨⟨⟨k, hk⟩, γ, β⟩, hx⟩ ⟨h1, h2⟩
    exfalso
    obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
    · obtain rfl := hom_self_eq_id γ
      have hβ : β = a := (Category.id_comp β).symm.trans hx
      subst hβ
      exact h1 rfl
    · obtain rfl := hom_self_eq_id β
      have hγ : γ = a := (Category.comp_id γ).symm.trans hx
      subst hγ
      exact h2 rfl

variable {S : SimplicialFiberedSystem B} [S.IsCoherent] [∀ k, HasZeroObject (S.fiber k)]

/-- The embedded object `A` sits in degree `n`. -/
theorem single_obj_self (n : ℕ) (A : S.fiber n) : ((S.single n).obj A).obj n = A :=
  dif_pos rfl

/-- The image of `A ∈ A(n)` in `tot(A₊)` has zero component in every degree `k ≠ n`.
Catalogue: rt-con-total-category-tot. -/
theorem isZero_single_obj {n k : ℕ} (A : S.fiber n) (h : k ≠ n) :
    IsZero (((S.single n).obj A).obj k) :=
  (isZero_zero _).of_iso (eqToIso (dif_neg (Ne.symm h)))

/-- The `Id_{Δ_n}`-component of the image of `f` is `p(Id)^* A ≅ A` followed by `f`.
Catalogue: rt-con-total-category-tot. -/
theorem single_map_self (n : ℕ) {A A' : S.fiber n} (f : A ⟶ A') :
    (S.single n).map f n n (𝟙 _) = (S.pullId n).hom.app _ ≫
      eqToHom (single_obj_self n A) ≫ f ≫ eqToHom (single_obj_self n A').symm := by
  simp [single, TotHom.id]

/-- The row-`n` functor undoes the embedding: `row n (single n f) = f` up to `A_n = A`.
Catalogue: rt-con-total-category-tot. -/
theorem row_single_map (n : ℕ) {A A' : S.fiber n} (f : A ⟶ A') :
    (S.row n).map ((S.single n).map f) =
      eqToHom (single_obj_self n A) ≫ f ≫ eqToHom (single_obj_self n A').symm := by
  show (S.pullId n).inv.app _ ≫ (S.single n).map f n n (𝟙 _) = _
  rw [single_map_self]
  exact (S.pullId n).inv_hom_id_app_assoc _ _

/-- Test (tot(A₊), the embedding): on the strict system the `Id_{Δ_0}`-component of the
image of `f` is `f` itself (up to `A_0 = A`), not the zero of the other components.
Catalogue: rt-con-total-category-tot. -/
theorem strict_single_map_self [(strictSystem B).IsCoherent]
    [∀ k, HasZeroObject ((strictSystem B).fiber k)] {A A' : (strictSystem B).fiber 0}
    (f : A ⟶ A') :
    ((strictSystem B).single 0).map f 0 0 (𝟙 _) =
      eqToHom (single_obj_self (S := strictSystem B) 0 A) ≫ f ≫
        eqToHom (single_obj_self (S := strictSystem B) 0 A').symm := by
  exact (single_map_self (S := strictSystem B) 0 f).trans (Category.id_comp _)

end SimplicialFiberedSystem.Sanity.TotEmbedding

namespace SimplicialFiberedSystem.Sanity.ESharpPins

variable {B : Type u} [Category.{v} B] [Preadditive B] (S : SimplicialFiberedSystem B)

/-- The direct image of an arrow over `a = Id_{Δ_n}` is `p(e_n)_#` of the arrow, after the unit
comparison `p(Id)^* ≅ Id`; catches a `transfer` that drops the counit or the comparison.
Catalogue: rt-def-bounded-below-total-complexes-direct-image-functor-e. -/
theorem transfer_id [S.IsCoherent] {n : ℕ} {X Y : S.fiber n} (f : (S.pull (𝟙 _)).obj X ⟶ Y) :
    SimplicialFiberedSystem.transfer (S := S) (𝟙 _) f =
      (S.pushBase n).map ((S.pullId n).inv.app X ≫ f) := by
  have h1 : ∀ Z : B, (S.pullBaseComp (𝟙 _)).inv.app Z =
      (S.pullId n).inv.app ((S.pullBase n).obj Z) := fun Z => by
    rw [← cancel_mono ((S.pullBaseComp (𝟙 _)).hom.app Z), Iso.inv_hom_id_app,
      S.pullBaseComp_id, Iso.inv_hom_id_app]
    rfl
  have h2 := (S.pullId n).inv.naturality ((S.adj n).counit.app X)
  simp only [Functor.id_map] at h2
  simp only [SimplicialFiberedSystem.transfer, h1, Adjunction.homEquiv_unit]
  rw [reassoc_of% h2.symm]
  simp

/-- Below the bound of `K ∈ C(tot A₊)⁺`, the term `(e_#K)^p` vanishes.
Catalogue: rt-def-bounded-below-total-complexes-direct-image-functor-e. -/
theorem isZero_eSharpX_of_lt [S.IsCoherent] [HasFiniteBiproducts B]
    (K : S.totPlus.FullSubcategory) (p : ℤ)
    (hp : p < SimplicialFiberedSystem.totPlusBound K) :
    IsZero (SimplicialFiberedSystem.eSharpX K p) := by
  rw [IsZero.iff_id_eq_zero]
  apply biproduct.hom_ext
  intro j
  unfold SimplicialFiberedSystem.totPlusBound at hp
  have hspec := K.property.choose_spec
  have h0 := hspec (j : ℕ) (p - (j : ℕ)) (by omega)
  rw [show ((j : ℕ) : ℤ) + (p - ((j : ℕ) : ℤ)) = p by omega] at h0
  have hz : IsZero ((S.pushBase j).obj ((K.obj.X p).obj j)) := by
    rw [IsZero.iff_id_eq_zero]
    exact ((S.adj _).homEquiv _ _).symm.injective (h0.eq_of_tgt _ _)
  exact hz.eq_of_tgt _ _

/-- Test (e_#): on the strict system the `n = 0` component of `a : K → e_#e^*K` is the
identification `K^p = K^{p-0}` (the unit of `p(e_0)^* ⊣ p(e_0)_#` into the `n = 0` summand);
catches a wrong summand or a missing unit.
Catalogue: rt-def-bounded-below-total-complexes-direct-image-functor-e. -/
theorem strict_unitApp_π [HasFiniteBiproducts B] [(strictSystem B).IsCoherent]
    (K : CochainComplex B ℤ) (M : ℤ) [K.IsStrictlyGE M] (p : ℤ) :
    unitApp (strictSystem B) K M p ≫ biproduct.π _ ⟨0, Nat.succ_pos _⟩ =
      (K.XIsoOfEq (by simp)).hom := by
  rw [unitApp]
  first
  | (simp only [Category.assoc, biproduct.ι_π_self, Category.comp_id]; exact Category.id_comp _)
  | (erw [Category.assoc, Category.assoc, biproduct.ι_π_self, Category.comp_id]
     exact Category.id_comp _)

end SimplicialFiberedSystem.Sanity.ESharpPins

namespace SimplicialFiberedSystem.Sanity.EStarMapPins

variable {B : Type u} [Category.{v} B] [Preadditive B]

/-- `e^*φ` vanishes off the identities: its component at `a : Δ_n → Δ_m`, `m ≠ n`, is zero, for
every system; catches an `e^*φ` with stray off-diagonal components.
Catalogue: rt-con-cosimplicial-realization-functor-e-tot. -/
theorem eStarMap_apply_of_ne (S : SimplicialFiberedSystem B) {K L : CochainComplex B ℤ}
    (φ : K ⟶ L) (q : ℤ) {n m : ℕ} (a : ⦋n⦌ₛ ⟶ ⦋m⦌ₛ) (h : m ≠ n) :
    S.eStarMap φ q n m a = 0 := by
  exact (congrArg (_ ≫ ·) (dif_neg h)).trans comp_zero

/-- Test (e^*, morphisms): on the strict system the `Id_{Δ_n}`-component of `e^*φ` is
`φ` in degree `q - n`; catches an `e^*φ` sent to zero or dropping `φ` at the identity.
Catalogue: rt-con-cosimplicial-realization-functor-e-tot. -/
theorem strict_eStarMap_self {K L : CochainComplex B ℤ} (φ : K ⟶ L) (q : ℤ) (n : ℕ) :
    ((strictSystem B).eStarMap φ q n n (𝟙 ⦋n⦌ₛ) : K.X (q - n) ⟶ L.X (q - n)) =
      φ.f (q - n) ≫ (L.XIsoOfEq (rfl : q - (n : ℤ) = q - n)).hom := by
  exact (Category.id_comp _).trans (dif_pos rfl)

end SimplicialFiberedSystem.Sanity.EStarMapPins

