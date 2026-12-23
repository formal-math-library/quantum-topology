import Canon.AlgebraicTopology.Quasicategory.Presentable.Adjointable
import Mathlib.AlgebraicTopology.SimplicialSet.HornColimits
import Mathlib.CategoryTheory.Bicategory.Adjunction.Cat
import Canon.AlgebraicTopology.Quasicategory.Cocartesian

universe w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Limits Simplicial
  Bicategory Opposite

namespace SSet.AdjointableSanity

/-- The empty simplicial set. -/
abbrev emptySSet : SSet.{u} := ((⊥ : (Δ[0] : SSet.{u}).Subcomplex) : SSet.{u})

instance (n : SimplexCategoryᵒᵖ) : IsEmpty (emptySSet.{u}.obj n) := ⟨fun x => x.2⟩

/-- Degenerate case `κ = 0`: no diagram is `0`-small, so every simplicial set is `0`-cocomplete.
Catalogue: ht-def-cocomplete-category. -/
theorem isCardinalCocomplete_zero (X : SSet.{u}) : IsCardinalCocomplete.{w} 0 X :=
  fun _ _ h => by simp at h

/-- Non-instance: the empty ∞-category is not `κ`-cocomplete for `κ ≠ 0` (the empty diagram is
`κ`-small and has no colimit: there is no initial object).
Catalogue: ht-def-cocomplete-category. -/
theorem not_isCardinalCocomplete_empty {κ : Cardinal.{w}} (hκ : κ ≠ 0) :
    ¬ IsCardinalCocomplete κ emptySSet.{u} := fun h => by
  have : IsEmpty (Σ n : ℕ, emptySSet.{u}.nonDegenerate n) := ⟨fun x => isEmptyElim x.2.1⟩
  obtain ⟨c, -⟩ := h emptySSet (𝟙 _) (by
    simpa only [Cardinal.mk_eq_zero, Cardinal.lift_zero, pos_iff_ne_zero, ne_eq,
      Cardinal.lift_eq_zero] using hκ)
  exact isEmptyElim (coconeApex c)

/-- A simplicial set with a vertex `Δ⁰ ⟶ Y`, into which any two maps agree, is
terminal. -/
def isTerminalOfPoint {Y : SSet.{u}} (pt : Δ[0] ⟶ Y) (h : ∀ ⦃Z : SSet.{u}⦄ (f g : Z ⟶ Y), f = g) :
    IsTerminal Y :=
  IsTerminal.ofUniqueHom (fun Z => stdSimplex.isTerminalObj₀.from Z ≫ pt) fun _ _ => h _ _

/-- An exponential of a terminal simplicial set is terminal. -/
def isTerminalIhom (K : SSet.{u}) {Y : SSet.{u}} (hY : IsTerminal Y) :
    IsTerminal ((ihom K).obj Y) :=
  isTerminalOfPoint (curry (hY.from _)) fun _ f g => by
    rw [← curry_uncurry f, ← curry_uncurry g, hY.hom_ext (uncurry f) (uncurry g)]

/-- A product of terminal simplicial sets is terminal. -/
def isTerminalTensor {P Q : SSet.{u}} (hP : IsTerminal P) (hQ : IsTerminal Q) :
    IsTerminal (P ⊗ Q) :=
  isTerminalOfPoint (lift (hP.from _) (hQ.from _)) fun _ _ _ =>
    CartesianMonoidalCategory.hom_ext _ _ (hP.hom_ext _ _) (hQ.hom_ext _ _)

/-- A pullback of terminal simplicial sets is terminal. -/
noncomputable def isTerminalPullback {P Q R : SSet.{u}} (f : P ⟶ R) (g : Q ⟶ R)
    (hP : IsTerminal P) (hQ : IsTerminal Q) (hR : IsTerminal R) : IsTerminal (pullback f g) :=
  isTerminalOfPoint (pullback.lift (hP.from _) (hQ.from _) (hR.hom_ext _ _)) fun _ _ _ =>
    pullback.hom_ext (hP.hom_ext _ _) (hQ.hom_ext _ _)

/-- Every vertex of a terminal simplicial set is an initial vertex (its mapping spaces
are points). -/
theorem isHomInitial_of_isTerminal {Q : SSet.{u}} (hQ : IsTerminal Q) (c : Q _⦋0⦌) :
    IsHomInitial Q c := fun w => by
  have hH : IsTerminal (Q.homSpace c w) :=
    isTerminalPullback _ _ (isTerminalIhom _ hQ) stdSimplex.isTerminalObj₀ (isTerminalTensor hQ hQ)
  intro _ _ _ _
  exact ⟨fun _ => ⟨⟨{ l := hH.from _
                      fac_left := hH.hom_ext _ _
                      fac_right := Subsingleton.elim _ _ }⟩⟩⟩

/-- Positive instance at every `κ`, in particular `κ ≠ 0`: the point `Δ⁰` is `κ`-cocomplete (the
cocone space of every diagram in `Δ⁰` is a point, so its vertex is a colimit cocone).
Catalogue: ht-def-cocomplete-category. -/
theorem isCardinalCocomplete_stdSimplex_zero (κ : Cardinal.{w}) :
    IsCardinalCocomplete κ (Δ[0] : SSet.{u}) := fun K p _ => by
  have h0 := stdSimplex.isTerminalObj₀.{u}
  have hC : IsTerminal (coconeSpace p) :=
    isTerminalPullback _ _ (isTerminalIhom K (isTerminalIhom Δ[1] h0)) h0
      (isTerminalTensor (isTerminalIhom K (isTerminalIhom Δ[0] h0))
        (isTerminalIhom K (isTerminalIhom Δ[0] h0)))
  exact ⟨yonedaEquiv (hC.from Δ[0]), isHomInitial_of_isTerminal hC _⟩

section QCatSquares

/-- Positive instance: the identity square of an ∞-category is left adjointable (`F = F' = 𝟙`,
the mate is the unitor composite).
Catalogue: ht-def-beck-chevalley-condition-6. -/
theorem isLeftAdjointableSquare_id (a : QCat.{u}) :
    IsLeftAdjointableSquare (Iso.refl (𝟙 a ≫ 𝟙 a)) := by
  refine ⟨𝟙 a, 𝟙 a, Bicategory.Adjunction.id a, Bicategory.Adjunction.id a, ?_⟩
  have h : (Iso.refl (𝟙 a ≫ 𝟙 a)).hom =
      (Bicategory.rightUnitor (𝟙 a)).hom ≫ (Bicategory.leftUnitor (𝟙 a)).inv := by
    simp only [Iso.refl_hom, Bicategory.unitors_inv_equal, Iso.hom_inv_id]
  rw [h, ← mateEquiv_leftUnitor_hom_rightUnitor_inv, Equiv.symm_apply_apply]
  infer_instance

/-- Positive instance: the identity square of an ∞-category is right adjointable.
Catalogue: ht-def-beck-chevalley-condition-6, ht-def-beck-chevalley-condition. -/
theorem isRightAdjointableSquare_id (a : QCat.{u}) :
    IsRightAdjointableSquare (Iso.refl (𝟙 a ≫ 𝟙 a)) := by
  refine ⟨𝟙 a, 𝟙 a, Bicategory.Adjunction.id a, Bicategory.Adjunction.id a, ?_⟩
  have h : (Iso.refl (𝟙 a ≫ 𝟙 a)).inv =
      (Bicategory.leftUnitor (𝟙 a)).hom ≫ (Bicategory.rightUnitor (𝟙 a)).inv := by
    simp only [Iso.refl_inv, Bicategory.unitors_equal, Iso.hom_inv_id]
  rw [h, mateEquiv_leftUnitor_hom_rightUnitor_inv]
  infer_instance

variable {a b c d : QCat.{u}} [IsEmpty ((a.obj) _⦋0⦌)] {G : a ⟶ b} {U : a ⟶ c} {V : b ⟶ d}
  {G' : c ⟶ d}

/-- Non-instance: in `QCat`, if `G : a ⟶ b` has empty source and `b` has a vertex, the square is
not left adjointable (`G` has no left adjoint `b ⟶ a`), whatever its 2-cell.
Catalogue: ht-def-beck-chevalley-condition-6. -/
theorem not_isLeftAdjointableSquare_of_isEmpty (y : (b.obj) _⦋0⦌) (α : G ≫ V ≅ U ≫ G') :
    ¬ IsLeftAdjointableSquare α := by
  rintro ⟨F, -, -, -, -⟩
  exact isEmptyElim (F.hom.app _ y)

/-- Non-instance: in `QCat`, if `G : a ⟶ b` has empty source and `b` has a vertex, the square is
not right adjointable (`G` has no right adjoint `b ⟶ a`).
Catalogue: ht-def-beck-chevalley-condition-6, ht-def-beck-chevalley-condition. -/
theorem not_isRightAdjointableSquare_of_isEmpty (y : (b.obj) _⦋0⦌) (α : G ≫ V ≅ U ≫ G') :
    ¬ IsRightAdjointableSquare α := by
  rintro ⟨H, -, -, -, -⟩
  exact isEmptyElim (H.hom.app _ y)

end QCatSquares

section CatSquares

/-- The poset `[1]` as an object of the 2-category `Cat`. -/
abbrev catOne : Cat.{0, 0} := Cat.of (Fin 2)

/-- The constant functor `[1] ⟶ [1]` at `i`. -/
abbrev constCat (i : Fin 2) : catOne ⟶ catOne := ((Functor.const (Fin 2)).obj i).toCatHom

/-- `const 0 ⊣ const 1` on `[1]` (`0 ≤ x` and `y ≤ 1` for all `x`, `y`). -/
def constAdj : constCat 0 ⊣ constCat 1 :=
  Adjunction.toCat (Adjunction.mkOfUnitCounit
    { unit := { app := fun X => homOfLE (Fin.le_last X) }
      counit := { app := fun X => homOfLE (Fin.zero_le X) } })

/-- Non-instance with adjoints: on `[1]`, `G = G' = U = const 1`, `V = 𝟙`, `α` the identity.
`G`, `G'` have the left adjoint `const 0`, but the mate `V ≫ F' = const 0 ⟶ const 1 = F ≫ U` is
not invertible.
Catalogue: ht-def-beck-chevalley-condition-6. -/
theorem not_isLeftAdjointableSquare_const :
    Nonempty (constCat 0 ⊣ constCat 1) ∧ ¬ IsLeftAdjointableSquare (G := constCat 1)
      (U := constCat 1) (V := 𝟙 catOne) (G' := constCat 1) (Iso.refl _) := by
  refine ⟨⟨constAdj⟩, ?_⟩
  rintro ⟨F, F', adj, adj', h⟩
  have e : (1 : Fin 2) ⟶ F'.toFunctor.obj (0 : Fin 2) :=
    (@asIso _ _ _ _ _ h).inv.toNatTrans.app (0 : Fin 2)
  have f : F'.toFunctor.obj (0 : Fin 2) ⟶ (0 : Fin 2) :=
    ((Adjunction.ofCat adj').homEquiv (0 : Fin 2) (0 : Fin 2)).symm
      (show (0 : Fin 2) ⟶ (1 : Fin 2) from homOfLE (Fin.zero_le _))
  exact absurd (leOfHom (show (1 : Fin 2) ⟶ (0 : Fin 2) from e ≫ f)) (by decide)

/-- Non-instance with adjoints: on `[1]`, `G = G' = U = const 0`, `V = 𝟙`, `α` the identity.
`G`, `G'` have the right adjoint `const 1`, but the mate `H ≫ U = const 0 ⟶ const 1 = V ≫ H'`
is not invertible.
Catalogue: ht-def-beck-chevalley-condition-6, ht-def-beck-chevalley-condition. -/
theorem not_isRightAdjointableSquare_const :
    Nonempty (constCat 0 ⊣ constCat 1) ∧ ¬ IsRightAdjointableSquare (G := constCat 0)
      (U := constCat 0) (V := 𝟙 catOne) (G' := constCat 0) (Iso.refl _) := by
  refine ⟨⟨constAdj⟩, ?_⟩
  rintro ⟨H, H', adj, adj', h⟩
  have e : H'.toFunctor.obj (0 : Fin 2) ⟶ (0 : Fin 2) :=
    (@asIso _ _ _ _ _ h).inv.toNatTrans.app (0 : Fin 2)
  have f : (1 : Fin 2) ⟶ H'.toFunctor.obj (0 : Fin 2) :=
    (Adjunction.ofCat adj').homEquiv (1 : Fin 2) (0 : Fin 2)
      (show (0 : Fin 2) ⟶ (0 : Fin 2) from 𝟙 _)
  exact absurd (leOfHom (show (1 : Fin 2) ⟶ (0 : Fin 2) from f ≫ e)) (by decide)

end CatSquares

section FunAd

variable {S : SSet.{u}} {M M' : CatValuedFunctor S}

/-- Degenerate case: over a simplicial set without edges every functor lies in `Fun^{LAd}` and
in `Fun^{RAd}`.
Catalogue: ht-def-subcategories-fun-lad-s-cat-and-fun-rad-s-cat-of-adjointable. -/
theorem CatValuedFunctor.isLeftAdjointable_and_isRightAdjointable_of_isEmpty
    [IsEmpty (S _⦋1⦌)] (M : CatValuedFunctor S) : M.IsLeftAdjointable ∧ M.IsRightAdjointable :=
  ⟨fun e => isEmptyElim e, fun e => isEmptyElim e⟩

/-- The ∞-category `N([n])`, the nerve of the poset `[n]`. -/
def nerveFin (n : ℕ) : QCat.{u} := ⟨nerve (ULift.{u} (Fin (n + 1))), inferInstance⟩

/-- The functor `N(f) : N([m]) ⟶ N([n])` of a monotone map `f : [m] → [n]`. -/
def nerveFinMap {m n : ℕ} (f : Fin (m + 1) →o Fin (n + 1)) : nerveFin.{u} m ⟶ nerveFin.{u} n :=
  ObjectProperty.homMk (nerveMap (Monotone.functor (f := fun i : ULift.{u} (Fin (m + 1)) =>
    (ULift.up (f i.down) : ULift.{u} (Fin (n + 1)))) fun _ _ h => f.monotone h))

open Classical in
/-- The edge functor `N([n]) ⟶ N([n])` over an edge of `Δ¹`: `N(const i)` on the
non-degenerate edge `0 → 1`, the identity on the two degenerate edges. -/
noncomputable def edgeMap (n : ℕ) (i : Fin (n + 1)) (s : (Δ[1] : SSet.{u}) _⦋1⦌) :
    nerveFin.{u} n ⟶ nerveFin.{u} n :=
  if s = stdSimplex.edge 1 0 1 (by decide) then nerveFinMap (OrderHom.const _ i) else 𝟙 _

/-- The functor `Δ¹ → Cat∞` constant at `N([n])` on vertices, with `N(const i)` on the
non-degenerate edge and identities on the degenerate edges. -/
noncomputable def constEdge (n : ℕ) (i : Fin (n + 1)) : CatValuedFunctor (Δ[1] : SSet.{u}) where
  obj _ := nerveFin n
  map := edgeMap n i

/-- The edge functor of `constEdge 1 1` (`map := edgeMap 1 1`) on the non-degenerate edge
is not the identity (it sends the vertex `0` to `1`). -/
theorem edgeMap_edge_ne_id : edgeMap.{u} 1 1 (stdSimplex.edge 1 0 1 (by decide)) ≠ 𝟙 _ := by
  intro h
  have e : edgeMap.{u} 1 1 (stdSimplex.edge 1 0 1 (by decide)) =
      nerveFinMap (OrderHom.const _ 1) := if_pos rfl
  rw [e] at h
  have := congrArg (fun F : nerveFin.{u} 1 ⟶ nerveFin.{u} 1 =>
    ((F.hom.app (op ⦋0⦌) (ComposableArrows.mk₀ (ULift.up 0))).obj 0).down) h
  exact absurd this (by decide)

/-- The face functor `N(d⁰) : N([1]) ⟶ N([2])`, `i ↦ i + 1`. -/
def faceNerve : nerveFin.{u} 1 ⟶ nerveFin.{u} 2 :=
  nerveFinMap ⟨Fin.succ, Fin.strictMono_succ.monotone⟩

/-- The strict squares `N(const 1) ≫ N(d⁰) = N(d⁰) ≫ N(const 2)` (both are
`N(const 2)`) and `𝟙 ≫ N(d⁰) = N(d⁰) ≫ 𝟙`, whichever branch the condition `b` selects. -/
theorem ite_comp_faceNerve (b : Prop) [Decidable b] :
    (if b then nerveFinMap.{u} (OrderHom.const _ 1) else 𝟙 _) ≫ faceNerve =
      faceNerve ≫ (if b then nerveFinMap (OrderHom.const _ 2) else 𝟙 _) := by
  cases ‹Decidable b› <;> rfl

end FunAd

/-- Agreement with `coCart_{/C}`: a coCartesian fibration over an ∞-category `C` is an object of
`Funct^coCart([1], 1-Cat)`.
Catalogue: ht-def-full-subcategory-of-cocartesian-fibrations-in-funct-1-1-cat. -/
theorem exists_cocartArrow_of_cocartOver {C : SSet.{u}} (hC : C.Quasicategory) (Y : CocartOver C) :
    ∃ F : CocartArrow.{u}, F.obj = Arrow.mk Y.obj.hom :=
  ⟨⟨Arrow.mk Y.obj.hom, hC, Y.property⟩, rfl⟩

/-- Non-instance: the vertex `{0} : Δ⁰ ⟶ Δ¹` is not an object of `Funct^coCart([1], 1-Cat)`
(the edge `0 → 1` has no lift at the unique vertex, let alone a coCartesian one).
Catalogue: ht-def-full-subcategory-of-cocartesian-fibrations-in-funct-1-1-cat. -/
theorem not_exists_cocartArrow_vertex :
    ¬ ∃ F : CocartArrow.{u},
      F.obj = Arrow.mk (const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) := by
  rintro ⟨⟨F, -, -, hF⟩, rfl⟩
  obtain ⟨f, -, hf, -⟩ := hF (stdSimplex.obj₀Equiv.symm 0) (stdSimplex.edge 1 0 1 (by decide))
    (stdSimplex.obj₀Equiv.injective rfl)
  have := congrArg (fun s => ((stdSimplex.objEquiv s).toOrderHom 1 : Fin 2)) hf
  change (0 : Fin 2) = 1 at this
  exact absurd this (by decide)

/-- Every edge is coCartesian for an identity map (the base simplex is the filler). -/
theorem isCocartesianEdge_id {C : SSet.{u}} (e : C _⦋1⦌) : IsCocartesianEdge (𝟙 C) e :=
  fun _ _ τ _ sq => ⟨⟨{ l := τ, fac_left := by simpa only [Category.comp_id] using sq.w.symm }⟩⟩

/-- The identity of a simplicial set is a coCartesian fibration (every edge is its own
coCartesian lift). -/
theorem isCocartesianFibration_id (C : SSet.{u}) : IsCocartesianFibration (𝟙 C) :=
  ⟨fun _ _ _ _ => inferInstance, fun _ g hg => ⟨g, hg, rfl, isCocartesianEdge_id g⟩⟩

/-- `Δ[n]` is a quasi-category (it is isomorphic to the nerve of `Fin (n + 1)`). -/
instance quasicategory_stdSimplex (n : ℕ) : (Δ[n] : SSet.{u}).Quasicategory where
  hornFilling' _ _ σ₀ h0 hn := by
    obtain ⟨σ, hσ⟩ :=
      SSet.Quasicategory.hornFilling' (σ₀ ≫ (stdSimplex.isoNerve.{u} n).hom) h0 hn
    exact ⟨σ ≫ (stdSimplex.isoNerve.{u} n).inv, by
      rw [← Category.assoc, ← hσ, Category.assoc, Iso.hom_inv_id, Category.comp_id]⟩

/-- Positive instance: the identity `𝟙 : Δ¹ ⟶ Δ¹` is an object of `Funct^coCart([1], 1-Cat)`.
Catalogue: ht-def-full-subcategory-of-cocartesian-fibrations-in-funct-1-1-cat. -/
theorem exists_cocartArrow_id :
    ∃ F : CocartArrow.{u}, F.obj = Arrow.mk (𝟙 (Δ[1] : SSet.{u})) :=
  ⟨⟨Arrow.mk (𝟙 Δ[1]), quasicategory_stdSimplex 1, isCocartesianFibration_id _⟩, rfl⟩

/-- Positive instance: every square into the identity fibration `𝟙 : C ⟶ C` of an ∞-category is
strict (every edge of `C` is `𝟙`-coCartesian).
Catalogue: ht-def-strict-subcategory-of-cocartesian-fibrations. -/
theorem CocartArrow.strict_of_id {F₁ : CocartArrow.{u}} {C : SSet.{u}} (hC : C.Quasicategory)
    (φ : F₁ ⟶ ⟨Arrow.mk (𝟙 C), hC, isCocartesianFibration_id C⟩) :
    CocartArrow.strict φ :=
  fun _ _ => isCocartesianEdge_id _

/-- The value at `j` of a simplex of a horn in `Δ¹` is the value of its `j`-th vertex. -/
theorem horn_app_apply {n d : ℕ} {i : Fin (n + 3)} (σ : (Λ[n + 2, i] : SSet.{u}) ⟶ Δ[1])
    (s : (Λ[n + 2, i] : SSet.{u}) _⦋d⦌) (j : Fin (d + 1)) :
    σ.app _ s j = σ.app _ (horn.const n i (s.1 j) (op ⦋0⦌)) 0 := by
  have e : (Λ[n + 2, i] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋d⦌ j).op s =
      horn.const n i (s.1 j) (op ⦋0⦌) :=
    Subtype.ext (stdSimplex.ext _ _ fun k => by fin_cases k; rfl)
  rw [← e, NatTrans.naturality_apply]
  rfl

/-- A horn `Λ[n + 2, i] ⟶ Δ¹` whose vertices increase has a filler. -/
theorem exists_filler_stdSimplex_one {n : ℕ} {i : Fin (n + 3)}
    (σ : (Λ[n + 2, i] : SSet.{u}) ⟶ Δ[1])
    (hσ : Monotone fun k => σ.app _ (horn.const n i k (op ⦋0⦌)) 0) :
    ∃ l : Δ[n + 2] ⟶ Δ[1], Λ[n + 2, i].ι ≫ l = σ :=
  ⟨SSet.stdSimplex.{u}.map (SimplexCategory.mkHom ⟨_, hσ⟩), by
    ext ⟨⟨d⟩⟩ s j
    exact congrArg Fin.val (horn_app_apply σ s j).symm⟩

/-- A degenerate edge of `Δ¹` is coCartesian for `Δ¹ ⟶ Δ⁰` (an outer horn `Λ[n + 2, 0]`
of `Δ¹` whose first edge is degenerate has increasing vertices, hence a filler). -/
theorem isCocartesianEdge_toUnit_σ (x : (Δ[1] : SSet.{u}) _⦋0⦌) :
    IsCocartesianEdge (stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u})) (Δ[1].σ 0 x) := by
  intro n σ τ he _
  have hle (a b : Fin (n + 3)) (hab : a ≤ b) (H : Finset.card {0, a, b} ≤ n + 2) :
      σ.app _ (horn.const n 0 a (op ⦋0⦌)) 0 ≤ σ.app _ (horn.const n 0 b (op ⦋0⦌)) 0 := by
    have h0 : σ.app _ (horn.edge (n + 2) 0 a b hab H) 0 =
        σ.app _ (horn.const n 0 a (op ⦋0⦌)) 0 := horn_app_apply σ _ 0
    have h1 : σ.app _ (horn.edge (n + 2) 0 a b hab H) 1 =
        σ.app _ (horn.const n 0 b (op ⦋0⦌)) 0 := horn_app_apply σ _ 1
    rw [← h0, ← h1]
    exact stdSimplex.monotone_apply _ (Fin.zero_le 1)
  have h01 : σ.app _ (horn.const n 0 0 (op ⦋0⦌)) 0 = σ.app _ (horn.const n 0 1 (op ⦋0⦌)) 0 := by
    have H : ({0, 0, 1} : Finset (Fin (n + 3))).card ≤ n + 2 := by
      rw [Finset.insert_eq_of_mem (Finset.mem_insert_self _ _)]
      exact Finset.card_le_two.trans (by omega)
    have h0 : σ.app _ (horn.edge (n + 2) 0 0 1 (Fin.zero_le _) H) 0 =
        σ.app _ (horn.const n 0 0 (op ⦋0⦌)) 0 := horn_app_apply σ _ 0
    have h1 : σ.app _ (horn.edge (n + 2) 0 0 1 (Fin.zero_le _) H) 1 =
        σ.app _ (horn.const n 0 1 (op ⦋0⦌)) 0 := horn_app_apply σ _ 1
    rw [← h0, ← h1, he]
    rfl
  have hmono : Monotone fun k => σ.app _ (horn.const n 0 k (op ⦋0⦌)) 0 := by
    intro a b hab
    obtain _ | n := n
    · fin_cases a <;> fin_cases b
      all_goals first
        | exact le_rfl
        | exact absurd hab (by decide)
        | exact h01.le
        | exact hle 0 2 (by decide) (by decide)
        | exact h01.symm.le.trans (hle 0 2 (by decide) (by decide))
    · exact hle a b hab (Finset.card_le_three.trans (by omega))
  obtain ⟨l, hl⟩ := exists_filler_stdSimplex_one σ hmono
  exact ⟨⟨{ l := l
            fac_left := hl
            fac_right := stdSimplex.isTerminalObj₀.hom_ext _ _ }⟩⟩

/-- `Δ¹ ⟶ Δ⁰` is a coCartesian fibration (over the only edge of `Δ⁰`, the degenerate
edges are coCartesian lifts). -/
theorem isCocartesianFibration_toUnit :
    IsCocartesianFibration (stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u})) := by
  refine ⟨fun _ _ _ hi => ?_, fun x g _ => ⟨Δ[1].σ 0 x, ?_, ?_, isCocartesianEdge_toUnit_σ x⟩⟩
  · obtain ⟨i, h0, hn⟩ := hi
    exact ⟨fun {f _} _ => by
      obtain ⟨l, hl⟩ := Quasicategory.hornFilling h0 hn f
      exact ⟨⟨{ l := l
                fac_left := hl.symm
                fac_right := stdSimplex.isTerminalObj₀.hom_ext _ _ }⟩⟩⟩
  · exact stdSimplex.ext _ _ fun k => by fin_cases k; rfl
  · exact stdSimplex.ext _ _ fun _ => Subsingleton.elim (α := Fin 1) _ _

/-- The edge `Δ¹ ⟶ Δ¹` constant at the vertex `0`. -/
noncomputable abbrev constZero : (Δ[1] : SSet.{u}) ⟶ Δ[1] := const (stdSimplex.obj₀Equiv.symm 0)

/-- `δ¹ ≫ const 0 = δ¹ : Δ⁰ ⟶ Δ¹`. -/
theorem stdSimplex_δ_one_comp_constZero :
    stdSimplex.{u}.δ (1 : Fin 2) ≫ constZero.{u} = stdSimplex.δ 1 :=
  yonedaEquiv.injective (stdSimplex.obj₀Equiv.injective rfl)

/-- The horn `Λ[2, 0] ⟶ Δ¹` with edges `0 → 1` (the identity of `Δ¹`) and `0 → 0`. -/
noncomputable def edgeHorn : (Λ[2, 0] : SSet.{u}) ⟶ Δ[1] :=
  horn₂₀.isPushout.desc (𝟙 _) constZero (by rw [stdSimplex_δ_one_comp_constZero, Category.comp_id])

/-- The edge `0 → 1` of `Δ¹` is not coCartesian for `Δ¹ ⟶ Δ⁰`: `edgeHorn` has no filler,
which would need a monotone `[2] → [1]` with values `0, 1, 0`. -/
theorem not_isCocartesianEdge_toUnit :
    ¬ IsCocartesianEdge (stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u}))
      (yonedaEquiv (𝟙 Δ[1])) := by
  intro h
  have hedge : edgeHorn.app _ (horn.edge 2 0 0 1 (Fin.zero_le _) (by
      rw [Finset.insert_eq_of_mem (Finset.mem_insert_self _ _)]
      exact Finset.card_le_two.trans (by omega))) = yonedaEquiv (𝟙 Δ[1]) := by
    have : horn.edge 2 0 0 1 (Fin.zero_le _) (by
        rw [Finset.insert_eq_of_mem (Finset.mem_insert_self _ _)]
        exact Finset.card_le_two.trans (by omega)) = yonedaEquiv horn₂₀.ι₀₁.{u} :=
      Subtype.ext (stdSimplex.objEquiv.injective (by decide))
    rw [this, ← yonedaEquiv_comp, edgeHorn, horn₂₀.isPushout.inl_desc]
  obtain ⟨⟨⟨l, hl, -⟩⟩⟩ := h 0 edgeHorn (stdSimplex.isTerminalObj₀.from _) hedge
    ⟨stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  have e1 : stdSimplex.δ 2 ≫ l = 𝟙 _ := by
    rw [← horn.ι_ι 0 2 (by decide), Category.assoc, hl, edgeHorn, horn₂₀.isPushout.inl_desc]
  have e2 : stdSimplex.δ 1 ≫ l = constZero := by
    rw [← horn.ι_ι 0 1 (by decide), Category.assoc, hl, edgeHorn, horn₂₀.isPushout.inr_desc]
  have h1 := congrArg (fun s => (stdSimplex.objEquiv s).toOrderHom 1)
    ((stdSimplex.yonedaEquiv_δ_comp _ _).symm.trans (congrArg yonedaEquiv e1))
  have h2 := congrArg (fun s => (stdSimplex.objEquiv s).toOrderHom 1)
    ((stdSimplex.yonedaEquiv_δ_comp _ _).symm.trans (congrArg yonedaEquiv e2))
  change (stdSimplex.objEquiv (yonedaEquiv l)).toOrderHom 1 = 1 at h1
  change (stdSimplex.objEquiv (yonedaEquiv l)).toOrderHom 2 = 0 at h2
  have hm := (stdSimplex.objEquiv (yonedaEquiv l)).toOrderHom.monotone
    (show (1 : Fin 3) ≤ 2 by decide)
  rw [h1, h2] at hm
  exact absurd hm (by decide)

/-- Non-instance: the square from `𝟙 : Δ¹ ⟶ Δ¹` to `Δ¹ ⟶ Δ⁰`, both proved objects, with `𝟙` on
top, is not strict: the edge `0 → 1` is `𝟙`-coCartesian but not `(Δ¹ ⟶ Δ⁰)`-coCartesian.
Catalogue: ht-def-strict-subcategory-of-cocartesian-fibrations. -/
theorem CocartArrow.not_strict_toUnit :
    ¬ CocartArrow.strict (ObjectProperty.homMk (Arrow.homMk (𝟙 _)
      (stdSimplex.isTerminalObj₀.from _) (stdSimplex.isTerminalObj₀.hom_ext _ _)) :
        (⟨Arrow.mk (𝟙 Δ[1]), quasicategory_stdSimplex 1, isCocartesianFibration_id _⟩ :
          CocartArrow.{u}) ⟶
          ⟨Arrow.mk (stdSimplex.isTerminalObj₀.from Δ[1]), quasicategory_stdSimplex 0,
            isCocartesianFibration_toUnit⟩) :=
  fun h => not_isCocartesianEdge_toUnit (h _ (isCocartesianEdge_id _))

/-- Test for the endpoint: for `W = {0} × A` over `Δ¹ × A`, the target `c₁^* W` of `t^* W` has
no vertices (`t^*` evaluates at `1`, not at `0`).
Catalogue: ht-con-adjunction-t-arr-sset-a-sset-delta-1-x-a-t. -/
theorem tStar_obj_right_empty (A : SSet.{u})
    (x : ((tStar A).obj (Over.mk (endpointSection A 0))).right.left _⦋0⦌) : False := by
  change (pullback (endpointSection A 0) (endpointSection A 1)) _⦋0⦌ at x
  have key (ε : Fin 2) (f : pullback (endpointSection A 0) (endpointSection A 1) ⟶ A) :
      yonedaEquiv.symm x ≫ (f ≫ endpointSection A ε) ≫ fst _ _ =
        const (stdSimplex.obj₀Equiv.symm ε) :=
    (whisker_eq _ ((Category.assoc _ _ _).trans (whisker_eq f (lift_fst _ _)))).trans rfl
  have h := whisker_eq (yonedaEquiv.symm x) (eq_whisker
    (pullback.condition (f := endpointSection A 0) (g := endpointSection A 1)) (fst Δ[1] A))
  exact absurd ((key 0 _).symm.trans (h.trans (key 1 _))) (by decide)

/-- The adjunction `Δ¹ × - ⊣ p_*` as Mathlib composes it (`Over.map` of `curry 𝟙`, then
`Δ¹ ⊗ -`, then the counit). -/
noncomputable def projMapAdj (A : SSet.{u}) :
    Over.map (curry (𝟙 (Δ[1] ⊗ A))) ⋙
        Over.post (tensorLeft Δ[1]) ⋙ Over.map ((ihom.adjunction Δ[1]).counit.app (Δ[1] ⊗ A)) ⊣
      projPushforward A :=
  (Over.mapPullbackAdj (curry (𝟙 (Δ[1] ⊗ A)))).comp
    (Over.postAdjunctionRight (ihom.adjunction Δ[1]))

/-- `Δ¹ × X ≅ (Δ¹ × A) ×_A X`. -/
noncomputable def prodPullbackIso {A : SSet.{u}} (X : Over A) :
    Δ[1] ⊗ X.left ≅ pullback X.hom (snd Δ[1] A) where
  hom := pullback.lift (snd _ _) (Δ[1] ◁ X.hom) (by simp)
  inv := lift (pullback.snd _ _ ≫ fst _ _) (pullback.fst _ _)
  hom_inv_id := by
    apply CartesianMonoidalCategory.hom_ext
    · simp only [Category.assoc, lift_fst, Category.id_comp]
      erw [pullback.lift_snd_assoc]
      simp only [whiskerLeft_fst]
    · simp only [Category.assoc, lift_snd, Category.id_comp]
      erw [pullback.lift_fst]
  inv_hom_id := by
    apply pullback.hom_ext
    · simp only [Category.assoc, Category.id_comp]
      erw [pullback.lift_fst]
      simp only [lift_snd]
    · simp only [Category.assoc, Category.id_comp]
      erw [pullback.lift_snd]
      apply CartesianMonoidalCategory.hom_ext
      · simp only [lift_whiskerLeft, lift_fst]
      · simp only [lift_whiskerLeft, pullback.condition, lift_comp_fst_snd]

/-- The composite of `projMapAdj` is `p^* = Over.pullback pr₂`. -/
noncomputable def projMapIso (A : SSet.{u}) :
    Over.map (curry (𝟙 (Δ[1] ⊗ A))) ⋙
        Over.post (tensorLeft Δ[1]) ⋙ Over.map ((ihom.adjunction Δ[1]).counit.app (Δ[1] ⊗ A)) ≅
      Over.pullback (snd Δ[1] A) :=
  NatIso.ofComponents (fun X => Over.isoMk (prodPullbackIso X)
    ((pullback.lift_snd _ _ _).trans (by
      change _ = (Δ[1] ◁ (X.hom ≫ curry (𝟙 _))) ≫ (ihom.ev Δ[1]).app _
      rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, ← uncurry_eq, uncurry_curry,
        Category.comp_id]))) (by
      intro X Y f
      ext : 1
      dsimp [prodPullbackIso]
      apply pullback.hom_ext
      · simp only [Category.assoc]
        erw [pullback.lift_fst, pullback.lift_fst, pullback.lift_fst_assoc]
        exact whiskerLeft_snd _ _
      · change Δ[1] ◁ f.left ≫ pullback.lift (snd _ _) (Δ[1] ◁ Y.hom) _ ≫ pullback.snd _ _ =
          pullback.lift (snd _ _) (Δ[1] ◁ X.hom) _ ≫
            pullback.lift (pullback.fst _ _ ≫ f.left) (pullback.snd _ _) _ ≫ pullback.snd _ _
        rw [pullback.lift_snd, pullback.lift_snd, pullback.lift_snd,
          ← MonoidalCategory.whiskerLeft_comp, Over.w f])

/-- `p^* ⊣ p_*` along `p = pr₂ : Δ¹ × A ⟶ A`: `p_*(W) = A ×_{(Δ¹×A)^{Δ¹}} W^{Δ¹}` is right
adjoint to the pullback along `pr₂` (the source half of `t^*`).
Catalogue: ht-con-adjunction-t-arr-sset-a-sset-delta-1-x-a-t. -/
theorem nonempty_projPullback_adj (A : SSet.{u}) :
    Nonempty (Over.pullback (snd Δ[1] A) ⊣ projPushforward A) :=
  ⟨(projMapAdj A).ofNatIsoLeft (projMapIso A)⟩

section ArrowLeftAdjoint

variable {C D : Type*} [Category C] [Category D] [HasPushouts D] (G : D ⥤ Arrow C)
  {LP LQ : C ⥤ D} (adjP : LP ⊣ G ⋙ Arrow.leftFunc) (adjQ : LQ ⊣ G ⋙ Arrow.rightFunc)

/-- The comparison `L_Q X ⟶ L_P X`, the transpose of `X ⟶ P(L_P X) ⟶ Q(L_P X)`. -/
def arrowSigma (X : C) : LQ.obj X ⟶ LP.obj X :=
  (adjQ.homEquiv _ _).symm (adjP.unit.app X ≫ (G.obj (LP.obj X)).hom)

omit [HasPushouts D] in
/-- Transposing `σ_X ≫ u` along `L_Q ⊣ Q` is `u^♭ ≫ G(W).hom`. -/
theorem arrowSigma_homEquiv {X : C} {W : D} (u : LP.obj X ⟶ W) :
    adjQ.homEquiv _ _ (arrowSigma G adjP adjQ X ≫ u) = adjP.homEquiv _ _ u ≫ (G.obj W).hom := by
  refine (adjQ.homEquiv_naturality_right _ _).trans ?_
  refine (congrArg (· ≫ (G.map u).right) ((adjQ.homEquiv _ _).apply_symm_apply _)).trans ?_
  refine (Category.assoc _ _ _).trans ((whisker_eq _ (G.map u).w.symm).trans ?_)
  exact (Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ (G.obj W).hom) (adjP.homEquiv_unit _ _ _).symm)

/-- Maps out of `L_P X ⊔_{L_Q X} L_Q Y` are maps of arrows `(X ⟶ Y) ⟶ G(W)`. -/
noncomputable def arrowLeftHomEquiv (f : Arrow C) (W : D) :
    (pushout (arrowSigma G adjP adjQ f.left) (LQ.map f.hom) ⟶ W) ≃ (f ⟶ G.obj W) where
  toFun g := Arrow.homMk (adjP.homEquiv _ _ (pushout.inl _ _ ≫ g))
    (adjQ.homEquiv _ _ (pushout.inr _ _ ≫ g)) (by
      refine (arrowSigma_homEquiv G adjP adjQ _).symm.trans ?_
      refine (congrArg (adjQ.homEquiv _ _) ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ g) pushout.condition).trans (Category.assoc _ _ _)))).trans ?_
      exact adjQ.homEquiv_naturality_left _ _)
  invFun φ := pushout.desc ((adjP.homEquiv _ _).symm φ.left) ((adjQ.homEquiv _ _).symm φ.right)
    ((adjQ.homEquiv _ _).injective (by
      refine (arrowSigma_homEquiv G adjP adjQ _).trans ?_
      refine (congrArg (· ≫ (G.obj W).hom) ((adjP.homEquiv _ _).apply_symm_apply _)).trans ?_
      refine φ.w.trans ?_
      refine Eq.trans ?_ (adjQ.homEquiv_naturality_left _ _).symm
      exact congrArg (f.hom ≫ ·) ((adjQ.homEquiv _ _).apply_symm_apply _).symm))
  left_inv g := by
    apply pushout.hom_ext
    · exact (pushout.inl_desc _ _ _).trans ((adjP.homEquiv _ _).symm_apply_apply _)
    · exact (pushout.inr_desc _ _ _).trans ((adjQ.homEquiv _ _).symm_apply_apply _)
  right_inv φ := by
    apply Arrow.hom_ext
    · exact (congrArg (adjP.homEquiv _ _) (pushout.inl_desc _ _ _)).trans
        ((adjP.homEquiv _ _).apply_symm_apply _)
    · exact (congrArg (adjQ.homEquiv _ _) (pushout.inr_desc _ _ _)).trans
        ((adjQ.homEquiv _ _).apply_symm_apply _)

/-- The left adjoint `(X ⟶ Y) ↦ L_P X ⊔_{L_Q X} L_Q Y` of `G`. -/
noncomputable def arrowLeft : Arrow C ⥤ D :=
  Adjunction.leftAdjointOfEquiv (arrowLeftHomEquiv G adjP adjQ) (fun f W W' g h => by
    apply Arrow.hom_ext
    · exact (congrArg (adjP.homEquiv _ _) (Category.assoc _ _ _).symm).trans
        (adjP.homEquiv_naturality_right _ g)
    · exact (congrArg (adjQ.homEquiv _ _) (Category.assoc _ _ _).symm).trans
        (adjQ.homEquiv_naturality_right _ g))

/-- `L_P ⊔_{L_Q} L_Q ⊣ G`. -/
noncomputable def arrowLeftAdj : arrowLeft G adjP adjQ ⊣ G :=
  Adjunction.adjunctionOfEquivLeft _ _

end ArrowLeftAdjoint

/-- `t_! ⊣ t^*` exists over every simplicial set `A`, with
`t_!(X ⟶ Y) = (Δ¹ × X) ⊔_{{1} × X} ({1} × Y)`: the pushout of `p^* X ← c_{1,!} X ⟶ c_{1,!} Y`
built from `p^* ⊣ p_*` and `c_{1,!} ⊣ c_1^*` (Cisinski, (5.4.2.2)).
Catalogue: ht-con-adjunction-t-arr-sset-a-sset-delta-1-x-a-t. -/
theorem nonempty_arrowSliceAdjunction (A : SSet.{u}) : Nonempty (ArrowSliceAdjunction A) :=
  ⟨{ tShriek := arrowLeft (tStar A) ((projMapAdj A).ofNatIsoLeft (projMapIso A))
        (Over.mapPullbackAdj (endpointSection A 1))
     adj := arrowLeftAdj (tStar A) ((projMapAdj A).ofNatIsoLeft (projMapIso A))
        (Over.mapPullbackAdj (endpointSection A 1)) }⟩

/-- Every vertex of `Δ¹/0` lies over `0`: `Δ¹/0` is the point `{0}` (the slice over `0`), not the
coslice `0/Δ¹ ≅ Δ¹`.
Catalogue: ht-con-the-simplicial-set-w-epsilon-over-a-for-w-over-delta-1-x-a-a. -/
theorem intervalSliceProj_zero_app (y : (nerve (Over (ULift.up.{u} (0 : Fin 2)))) _⦋0⦌) :
    stdSimplex.obj₀Equiv ((intervalSliceProj 0).app _ y) = 0 :=
  nonpos_iff_eq_zero.1 (ULift.down_le.2 (leOfHom (y.obj 0).hom))

instance : Subsingleton (Over (ULift.up.{u} (0 : Fin 2))) := ⟨fun x y => by
  obtain ⟨xl, ⟨⟨⟩⟩, xh⟩ := x
  obtain ⟨yl, ⟨⟨⟩⟩, yh⟩ := y
  have hx : xl.down = 0 := Fin.le_zero_iff.1 (ULift.down_le.2 (leOfHom xh))
  have hy : yl.down = 0 := Fin.le_zero_iff.1 (ULift.down_le.2 (leOfHom yh))
  obtain rfl : xl = yl := ULift.ext _ _ (hx.trans hy.symm)
  obtain rfl : xh = yh := Subsingleton.elim _ _
  rfl⟩

instance (x y : Over (ULift.up.{u} (0 : Fin 2))) : Subsingleton (x ⟶ y) :=
  ⟨fun _ _ => Over.OverMorphism.ext (Subsingleton.elim _ _)⟩

/-- `Δ¹/0`, the nerve of the slice `[1]/0`, is a point: maps into it agree. -/
theorem nerve_overZero_hom_ext {Z : SSet.{u}}
    (f g : Z ⟶ nerve (Over (ULift.up.{u} (0 : Fin 2)))) : f = g := by
  ext n : 3
  funext x
  exact CategoryTheory.Functor.ext (fun _ => Subsingleton.elim _ _)
    (fun _ _ _ => Subsingleton.elim _ _)

/-- `A ≅ Δ¹/0 × A`. -/
noncomputable def overZeroProdIso (A : SSet.{u}) :
    A ≅ nerve (Over (ULift.up.{u} (0 : Fin 2))) ⊗ A where
  hom := lift (const (ComposableArrows.mk₀ (Over.mk (𝟙 _)))) (𝟙 A)
  inv := snd _ _
  hom_inv_id := lift_snd _ _
  inv_hom_id := CartesianMonoidalCategory.hom_ext _ _ (nerve_overZero_hom_ext _ _)
    (by simp only [Category.assoc, lift_snd, Category.comp_id, Category.id_comp])

/-- `c₀ : A ⟶ Δ¹ × A` factors as `A ≅ Δ¹/0 × A ⟶ Δ¹ × A`. -/
theorem overZeroProdIso_hom_whiskerRight (A : SSet.{u}) :
    (overZeroProdIso A).hom ≫ intervalSliceProj 0 ▷ A = endpointSection A 0 := by
  refine (lift_whiskerRight _ _ _).trans (congrArg (lift · (𝟙 A)) ((const_comp _ _).trans ?_))
  exact congrArg const (stdSimplex.obj₀Equiv.injective
    ((intervalSliceProj_zero_app _).trans (Equiv.apply_symm_apply _ _).symm))

/-- Characterisation at the degenerate endpoint: `W/0` is `c₀^* W = {0} ×_{Δ¹} W` over `A`
(`Δ¹/0` is a point).
Catalogue: ht-con-the-simplicial-set-w-epsilon-over-a-for-w-over-delta-1-x-a-a. -/
theorem nonempty_overEndpoint_zero_iso {A : SSet.{u}} (W : Over (Δ[1] ⊗ A)) :
    Nonempty (overEndpoint W 0 ≅ (Over.pullback (endpointSection A 0)).obj W) := by
  have h₁ : W.hom ≫ 𝟙 _ = 𝟙 _ ≫ W.hom := by rw [Category.id_comp, Category.comp_id]
  have h₂ : intervalSliceProj 0 ▷ A ≫ 𝟙 _ = (overZeroProdIso A).inv ≫ endpointSection A 0 := by
    rw [← overZeroProdIso_hom_whiskerRight, Iso.inv_hom_id_assoc, Category.comp_id]
  have hi : IsIso (pullback.map W.hom (intervalSliceProj 0 ▷ A) W.hom (endpointSection A 0) (𝟙 _)
      (overZeroProdIso A).inv (𝟙 _) h₁ h₂) :=
    pullback.map_isIso _ _ _ _ _ _ _ _ _
  exact ⟨Over.isoMk (@asIso _ _ _ _ _ hi) (pullback.lift_snd _ _ _)⟩

/-- Catalogue: ht-con-the-simplicial-set-w-epsilon-over-a-for-w-over-delta-1-x-a-a. -/
theorem overEndpoint_hom {A : SSet.{u}} (W : Over (Δ[1] ⊗ A)) (ε : Fin 2) :
    (overEndpoint W ε).hom = pullback.fst _ _ ≫ W.hom ≫ snd _ _ :=
  (whisker_eq _ (whiskerRight_snd _ _).symm).trans ((Category.assoc _ _ _).symm.trans
    ((eq_whisker pullback.condition.symm _).trans (Category.assoc _ _ _)))

/-- The inverse `[1] ⥤ [1]/1` of the forgetful functor (`1` is the top element). -/
def overTopInv : ULift.{u} (Fin 2) ⥤ Over (ULift.up.{u} (1 : Fin 2)) where
  obj y := Over.mk (homOfLE (ULift.down_le.1 (Fin.le_last y.down)))
  map f := Over.homMk f (Subsingleton.elim _ _)

instance : IsIso (intervalSliceProj.{u} 1) := by
  have : IsIso (nerveMap (Over.forget (ULift.up.{u} (1 : Fin 2)))) :=
    ⟨nerveMap overTopInv, rfl, rfl⟩
  unfold intervalSliceProj
  infer_instance

/-- Characterisation: `W/1` is `W` itself, viewed over `A` by `W ⟶ Δ¹ × A ⟶ A` (`Δ¹/1 ≅ Δ¹`).
Catalogue: ht-con-the-simplicial-set-w-epsilon-over-a-for-w-over-delta-1-x-a-a. -/
theorem nonempty_overEndpoint_one_iso {A : SSet.{u}} (W : Over (Δ[1] ⊗ A)) :
    Nonempty (overEndpoint W 1 ≅ Over.mk (W.hom ≫ snd _ _)) :=
  have : IsIso (intervalSliceProj.{u} 1 ▷ A) := inferInstance
  ⟨Over.isoMk (@asIso _ _ _ _ (pullback.fst W.hom (intervalSliceProj 1 ▷ A))
    (pullback_fst_iso_of_right_iso _ _)) (by
      simp only [asIso_hom, Over.mk_hom, overEndpoint, ← Category.assoc, pullback.condition]
      simp only [Category.assoc, whiskerRight_snd])⟩

end SSet.AdjointableSanity
