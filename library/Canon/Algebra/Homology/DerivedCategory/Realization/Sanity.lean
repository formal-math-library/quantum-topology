import Canon.Algebra.Homology.DerivedCategory.Realization

universe v u

open CategoryTheory Limits Simplicial

namespace SimplicialFiberedSystem.ChainLevelCounit.Sanity

variable {B : Type u} [Category.{v} B] [Preadditive B] [HasFiniteBiproducts B]
  {S : SimplicialFiberedSystem B} [S.IsCoherent]

/-- `e_#` sends a chain map whose underlying map is zero to zero in every degree: each
`p(a)_#(0)` vanishes. -/
private lemma eSharpMap_eq_zero {K L : S.totPlus.FullSubcategory} (f : K ⟶ L) (hf : f.hom = 0)
    (p : ℤ) : eSharpMap f p = 0 := by
  have ht : ∀ {n m : ℕ} (a : ⦋n⦌ₛ ⟶ ⦋m⦌ₛ) {X : S.fiber n} {Y : S.fiber m},
      transfer (S := S) a (0 : (S.pull a).obj X ⟶ Y) = 0 := fun {_ m} a ↦ by
    have := (S.adj m).isRightAdjoint
    simp only [transfer, Functor.comp_obj, Functor.id_obj, comp_zero, Adjunction.homEquiv_unit,
      Functor.map_zero, implies_true]
  refine biproduct.hom_ext _ _ fun m ↦ biproduct.hom_ext' _ _ fun n ↦ ?_
  refine (biproduct.ι_matrix_assoc _ _ _).trans ((biproduct.lift_π _ _).trans ?_)
  refine (Finset.sum_eq_zero fun a _ ↦ ?_).trans ?_
  · rw [hf]
    exact ht a
  · erw [zero_comp, comp_zero]

/-- Non-instance: the zero chain map `e^*e_#L ⟶ L` is not a chain-level counit as soon as `e_#L`
is nonzero in some degree.
Catalogue: rt-con-explicit-chain-level-counit-b-∞-e-e-l-l. -/
theorem hom_ne_zero {L : S.totPlus.FullSubcategory}
    {hL : ∀ p, eSharpD L p ≫ eSharpD L (p + 1) = 0} {M : ℤ} [(eSharp L hL).IsStrictlyGE M]
    (c : ChainLevelCounit L hL M) (p : ℤ) (hp : ¬ IsZero (eSharpX L p)) : c.hom ≠ 0 := by
  intro h
  have h0 := eSharpMap_eq_zero (ObjectProperty.homMk c.hom :
      S.eStarPlus (eSharp L hL) M ⟶ L) h p
  refine hp ((IsZero.iff_id_eq_zero _).2 ((c.unitApp_comp_eSharpMap p).symm.trans ?_))
  rw [h0]
  exact comp_zero

/-- In every degree, `e_#(b)` is a retraction of the unit `a_{e_#L} : e_#L → e_#e^*e_#L`, so `a`
is a split monomorphism and `e_#(b)` a split epimorphism.
Catalogue: rt-con-explicit-chain-level-counit-b-∞-e-e-l-l. -/
theorem isSplitMono_unitApp_and_isSplitEpi_eSharpMap {L : S.totPlus.FullSubcategory}
    {hL : ∀ p, eSharpD L p ≫ eSharpD L (p + 1) = 0} {M : ℤ} [(eSharp L hL).IsStrictlyGE M]
    (c : ChainLevelCounit L hL M) (p : ℤ) :
    IsSplitMono (unitApp S (eSharp L hL) M p) ∧
      IsSplitEpi (eSharpMap c.homPlus p) :=
  ⟨IsSplitMono.mk' ⟨_, c.unitApp_comp_eSharpMap p⟩,
    IsSplitEpi.mk' ⟨_, c.unitApp_comp_eSharpMap p⟩⟩

/-- Degenerate case: at the zero complex `L = 0` of `C(tot A₊)⁺` the zero chain map is a
chain-level counit.
Catalogue: rt-con-explicit-chain-level-counit-b-∞-e-e-l-l. -/
theorem nonempty_of_isZero (L : S.totPlus.FullSubcategory)
    (hL : ∀ p, eSharpD L p ≫ eSharpD L (p + 1) = 0) (M : ℤ) [(eSharp L hL).IsStrictlyGE M]
    (h : IsZero L.obj) : Nonempty (ChainLevelCounit L hL M) := by
  have hX : ∀ p, IsZero (eSharpX L p) := fun p ↦ by
    have h' : ∀ n : ℕ, IsZero ((S.pushBase n).obj ((L.obj.X p).obj n)) := fun n ↦ by
      have := (S.adj n).isRightAdjoint
      exact (S.pushBase n).map_isZero
        ((S.row n).map_isZero ((HomologicalComplex.eval _ _ p).map_isZero h))
    rw [IsZero.iff_id_eq_zero]
    exact biproduct.hom_ext _ _ fun j ↦ (h' j).eq_of_tgt _ _
  exact ⟨⟨0, fun p ↦ (hX p).eq_of_src _ _⟩⟩

end SimplicialFiberedSystem.ChainLevelCounit.Sanity

namespace SimplicialFiberedSystem.Sanity

variable {B : Type u} [Category.{v} B] [Preadditive B] [HasFiniteBiproducts B]
  {S : SimplicialFiberedSystem B} [S.IsCoherent]

omit [HasFiniteBiproducts B] in
/-- Vanishing off the simplices at vertex `0`: `b_∞(α)` is zero on every summand of `e_#L`
unless `α(0) = 0`, as the vertex list `(0, β_1(0), …)` of a chain starts at `0`.
Catalogue: rt-con-explicit-chain-level-counit-b-∞-e-e-l-l. -/
theorem bInftyTerm_eq_zero_of_ne_zero (L : CochainComplex S.Tot ℤ) (j : ℕ) (q : ℤ) {n m : ℕ}
    (α : ⦋n⦌ₛ ⟶ ⦋m⦌ₛ) (h : SemiSimplexCategory.homEquiv α 0 ≠ 0) : bInftyTerm L j q α = 0 := by
  cases n <;> simp [bInftyTerm, h]

omit [HasFiniteBiproducts B] in
/-- The empty chain (`k = 0`): at the vertex map `Δ_0 → Δ_m`, `0 ↦ 0`, the part of `b_∞` on the
summand `p(e_m)_# L^m` is the counit of `p(e_m)^* ⊣ p(e_m)_#`, and on every other summand
`p(e_j)_# L^j`, `j ≠ m`, it is zero.
Catalogue: rt-con-explicit-chain-level-counit-b-∞-e-e-l-l. -/
theorem bInftyTerm_vertex_zero (L : CochainComplex S.Tot ℤ) (q : ℤ) {m : ℕ}
    (α : ⦋0⦌ₛ ⟶ ⦋m⦌ₛ) (h : SemiSimplexCategory.homEquiv α 0 = 0) :
    bInftyTerm L m q α =
        (S.adj m).counit.app _ ≫ eqToHom (by rw [Nat.cast_zero, add_zero]; rfl) ∧
      ∀ j ≠ m, bInftyTerm L j q α = 0 := by
  refine ⟨?_, fun j hj ↦ ?_⟩
  · rw [bInftyTerm, dif_pos ⟨rfl, h⟩]
  · simp [bInftyTerm, hj]

omit [HasFiniteBiproducts B] [S.IsCoherent] in
/-- The unit of `p(e_0)^* ⊣ p(e_0)_#` followed by `p_#` of an `a`-arrow `a : Δ_0 → Δ_m` that
factors through `p(a)^* p(e_0)^* ≅ p(e_m)^*` is the unit of `p(e_m)^* ⊣ p(e_m)_#`. -/
private lemma unit_comp_transfer {m : ℕ} (a : ⦋0⦌ₛ ⟶ ⦋m⦌ₛ) (Y : B) {Z : S.fiber m}
    (g : (S.pullBase m).obj Y ⟶ Z) :
    (S.adj 0).unit.app Y ≫ transfer a ((S.pullBaseComp a).hom.app Y ≫ g) =
      (S.adj m).unit.app Y ≫ (S.pushBase m).map g := by
  simp only [transfer, Adjunction.homEquiv_unit, Functor.map_comp]
  have h1 := (S.adj m).unit.naturality ((S.adj 0).unit.app Y)
  have h2 : (S.pullBase m).map ((S.adj 0).unit.app Y) ≫ (S.pullBaseComp a).inv.app _ ≫
      (S.pull a).map ((S.adj 0).counit.app _) ≫ (S.pullBaseComp a).hom.app Y = 𝟙 _ := by
    erw [(S.pullBaseComp a).inv.naturality_assoc]
    simp only [Functor.comp_map, ← Functor.map_comp_assoc]
    erw [Adjunction.left_triangle_components]
    simp
  simp only [Functor.id_obj, Functor.id_map, Functor.comp_obj, Functor.comp_map] at h1
  rw [reassoc_of% h1]
  congr 1
  simp only [← Functor.map_comp]
  erw [reassoc_of% h2]

/-- The component `m` of `e_#(f) ∘ a_K` in degree `p`: only the summand `p(e_0)_# p(e_0)^* K^p`
of `(e_#e^*K)^p` is hit by `a_K`, and `e_#(f)` sends it through the `a`-arrows `Δ_0 → Δ_m`. -/
private lemma unitApp_comp_eSharpMap_π (K : CochainComplex B ℤ) (M : ℤ) [K.IsStrictlyGE M]
    {L : S.totPlus.FullSubcategory} (f : S.eStarPlus K M ⟶ L) (p : ℤ)
    (m : Fin ((p - totPlusBound L).toNat + 1)) :
    unitApp S K M p ≫ eSharpMap f p ≫ biproduct.π _ m =
      (K.XIsoOfEq (by rw [Nat.cast_zero, sub_zero])).hom ≫
        (S.adj 0).unit.app (K.X (p - (0 : ℕ))) ≫
        letI := Fintype.ofFinite (⦋0⦌ₛ ⟶ ⦋(m : ℕ)⦌ₛ)
        ∑ a : ⦋0⦌ₛ ⟶ ⦋(m : ℕ)⦌ₛ, transfer a ((show S.TotHom _ _ from f.hom.f p) 0 m a) := by
  have h0 : p = p - ((0 : ℕ) : ℤ) := by rw [Nat.cast_zero, sub_zero]
  refine (congrArg (unitApp S K M p ≫ ·) (biproduct.matrix_π _ _)).trans ?_
  refine (Category.assoc (obj := B) _ _ _).trans ?_
  refine (congrArg (fun x ↦ (S.adj 0).unit.app (K.X p) ≫ x)
    (Category.assoc (obj := B) _ _ _)).trans ?_
  refine (congrArg (fun x ↦ (S.adj 0).unit.app (K.X p) ≫
    (S.pushBase 0).map ((S.pullBase 0).map (K.XIsoOfEq h0).hom) ≫ x)
    (biproduct.ι_desc (f := fun n : Fin ((p - totPlusBound (S.eStarPlus K M)).toNat + 1) ↦
      (S.pushBase n).obj (((S.eStarPlus K M).obj.X p).obj n)) _ _)).trans ?_
  exact ((S.adj 0).unit.naturality_assoc (K.XIsoOfEq h0).hom _).symm

omit [HasFiniteBiproducts B] [S.IsCoherent] in
/-- The right triangle identity of `p(e_m)^* ⊣ p(e_m)_#`, with trailing morphisms. -/
private lemma unit_comp_pushBase_map_counit {m : ℕ} {X : B} {Y Z Z' : S.fiber m}
    (π : X ⟶ (S.pushBase m).obj Y) (e₁ : Y ⟶ Z) (e₂ : Z ⟶ Z') :
    (S.adj m).unit.app X ≫
      (S.pushBase m).map ((S.pullBase m).map π ≫ ((S.adj m).counit.app Y ≫ e₁) ≫ e₂) =
      π ≫ (S.pushBase m).map (e₁ ≫ e₂) := by
  simp

/-- Reindexing a projection of `e_#L` along `p = q`. -/
private lemma eqToHom_comp_π (L : S.totPlus.FullSubcategory) {p q : ℤ} (h : p = q)
    (m : Fin ((p - totPlusBound L).toNat + 1)) (hm : (m : ℕ) < (q - totPlusBound L).toNat + 1)
    {Z : S.fiber m} (H₁ : (L.obj.X q).obj m = Z) (H₂ : Z = (L.obj.X p).obj m) :
    eqToHom (congrArg (eSharpX L) h) ≫
      biproduct.π (fun n : Fin ((q - totPlusBound L).toNat + 1) ↦
        (S.pushBase n).obj ((L.obj.X q).obj n)) ⟨m, hm⟩ ≫
        (S.pushBase m).map (eqToHom H₁ ≫ eqToHom H₂) =
      biproduct.π (fun n : Fin ((p - totPlusBound L).toNat + 1) ↦
        (S.pushBase n).obj ((L.obj.X p).obj n)) m := by
  subst h H₂
  simp only [eqToHom_refl, Category.id_comp, Fin.eta]
  refine Eq.trans ?_ (Category.comp_id (obj := B) _)
  exact congrArg (CategoryStruct.comp _) (CategoryTheory.Functor.map_id _ _)

/-- The triangle identity for BBD's `b_∞` (3.2.14): in every degree `p`, the composite of
`a_{e_#L} : (e_#L)^p → (e_#e^*e_#L)^p` and `e_#(b_∞)` is the identity of `(e_#L)^p`.
Catalogue: rt-con-explicit-chain-level-counit-b-∞-e-e-l-l. -/
theorem unitApp_comp_eSharpMap_bInfty (L : S.totPlus.FullSubcategory)
    (hL : ∀ p, eSharpD L p ≫ eSharpD L (p + 1) = 0)
    (hcomm : ∀ p, bInftyF L hL p ≫ L.obj.d p (p + 1) =
      (S.eStar (eSharp L hL)).d p (p + 1) ≫ bInftyF L hL (p + 1))
    (M : ℤ) [(eSharp L hL).IsStrictlyGE M] (p : ℤ) :
    unitApp S (eSharp L hL) M p ≫
      eSharpMap (ObjectProperty.homMk (bInfty L hL hcomm) :
        S.eStarPlus (eSharp L hL) M ⟶ L) p = 𝟙 _ := by
  refine biproduct.hom_ext _ _ fun m ↦ ?_
  refine (Category.assoc (obj := B) _ _ _).trans ?_
  refine (unitApp_comp_eSharpMap_π _ _ _ _ m).trans ?_
  rw [Preadditive.comp_sum, Preadditive.comp_sum]
  have h0 : p = p - ((0 : ℕ) : ℤ) := by rw [Nat.cast_zero, sub_zero]
  have hY : ∀ a : ⦋0⦌ₛ ⟶ ⦋(m : ℕ)⦌ₛ,
      (S.adj 0).unit.app ((eSharp L hL).X (p - (0 : ℕ))) ≫ transfer a
        ((show S.TotHom _ _ from (ObjectProperty.homMk (bInfty L hL hcomm) :
          S.eStarPlus (eSharp L hL) M ⟶ L).hom.f p) 0 m a) =
      (S.adj m).unit.app _ ≫ (S.pushBase m).map
        (∑ j : Fin ((p - ((0 : ℕ) : ℤ) - totPlusBound L).toNat + 1),
          (S.pullBase m).map (biproduct.π (fun i : Fin ((p - ((0 : ℕ) : ℤ) -
            totPlusBound L).toNat + 1) ↦ (S.pushBase i).obj ((L.obj.X (p - (0 : ℕ))).obj i)) j) ≫
            bInftyTerm L.obj j (p - (0 : ℕ)) a ≫ eqToHom (by rw [sub_add_cancel])) :=
    fun a ↦ unit_comp_transfer a _ _
  refine (Finset.sum_congr rfl fun a _ ↦
    congrArg (fun x ↦ ((eSharp L hL).XIsoOfEq h0).hom ≫ x) (hY a)).trans ?_
  let a0 : ⦋0⦌ₛ ⟶ ⦋(m : ℕ)⦌ₛ :=
    SemiSimplexCategory.homEquiv.symm (Fin.castLEOrderEmb (Nat.succ_le_succ (Nat.zero_le _)))
  have ha0 : SemiSimplexCategory.homEquiv a0 0 = 0 := rfl
  rw [Finset.sum_eq_single a0]
  rotate_left
  · intro b _ hb
    have hb0 : SemiSimplexCategory.homEquiv b 0 ≠ 0 := by
      refine fun h ↦ hb (SemiSimplexCategory.hom_ext (DFunLike.ext _ _ fun i ↦ ?_))
      rw [show i = 0 from Subsingleton.elim (α := Fin 1) i 0, h]
      rfl
    have := (S.adj m).isRightAdjoint
    simp [bInftyTerm_eq_zero_of_ne_zero _ _ _ _ hb0]
    exact comp_zero
  · simp
  have hm : (m : ℕ) < (p - ((0 : ℕ) : ℤ) - totPlusBound L).toNat + 1 := by
    rw [Nat.cast_zero, sub_zero]
    exact m.isLt
  rw [Finset.sum_eq_single ⟨m, hm⟩]
  rotate_left
  · intro j _ hj
    rw [(bInftyTerm_vertex_zero L.obj _ a0 ha0).2 j (fun h ↦ hj (Fin.ext h))]
    simp
  · simp
  erw [(bInftyTerm_vertex_zero L.obj (p - (0 : ℕ)) a0 ha0).1, unit_comp_pushBase_map_counit]
  exact (eqToHom_comp_π L h0 m hm _ _).trans (Category.id_comp (obj := B) _).symm

end SimplicialFiberedSystem.Sanity
