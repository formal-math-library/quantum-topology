import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.Cells.NormalStrings
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.Points.StringPoint

/-!
# Chains of icons of the strings of the Morita 3-category

A vertex of the space of normal strings of the Morita 3-category is a chain of icons of normal
strings of level diagrams with fixed vertices, and gives a point of the `Γ`-object of all maps into
the powers of the rows of `Rex_k`.

## Main definitions and results

* `ComparisonTheorems.TCPresentation.Points.stringChain`: the chain of icons.
* `ComparisonTheorems.TCPresentation.Points.exists_stringPoint`: the point.
-/

universe w

noncomputable section

open CategoryTheory Simplicial Opposite Canon Canon.LevelCondition

namespace ComparisonTheorems.TCPresentation.Points

section

variable {I : Type*} {C : I → Type*} [∀ i, Category (C i)] {J : Type*} [Category J]

/-- A functor to a disjoint union of categories all of whose objects lie in one of them. -/
theorem exists_comp_incl_eq (Z : J ⥤ Σ i, C i) (i₀ : I) (h : ∀ j, (Z.obj j).1 = i₀) :
    ∃ X : J ⥤ C i₀, X ⋙ Sigma.incl i₀ = Z := by
  have hx (z : Σ i, C i) (hz : z.1 = i₀) : ∃ x : C i₀, (Sigma.incl i₀).obj x = z := by
    obtain ⟨i, x⟩ := z
    subst hz
    exact ⟨x, rfl⟩
  choose x hx using fun j => hx (Z.obj j) (h j)
  refine ⟨{ obj := x
            map := fun f => (Sigma.incl i₀).preimage
              (eqToHom (hx _) ≫ Z.map f ≫ eqToHom (hx _).symm)
            map_id := fun j => (Sigma.incl i₀).map_injective (by
              rw [Functor.map_preimage, CategoryTheory.Functor.map_id,
                CategoryTheory.Functor.map_id, Category.id_comp, eqToHom_trans, eqToHom_refl])
            map_comp := fun f g => (Sigma.incl i₀).map_injective (by
              rw [(Sigma.incl i₀).map_comp, Functor.map_preimage, Functor.map_preimage,
                Functor.map_preimage, Functor.map_comp, Category.assoc, Category.assoc,
                Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]) },
    CategoryTheory.Functor.ext hx fun j j' f => (Sigma.incl i₀).map_preimage _⟩

/-- The functor to one of the categories of a disjoint union is unique. -/
theorem comp_incl_unique [Nonempty J] {i i' : I} {X : J ⥤ C i} {X' : J ⥤ C i'}
    (h : X ⋙ Sigma.incl i = X' ⋙ Sigma.incl i') : i = i' ∧ X ≍ X' := by
  obtain rfl : i = i' := congrArg Sigma.fst (Functor.congr_obj h (Classical.arbitrary J))
  refine ⟨rfl, heq_of_eq ?_⟩
  have hx (j : J) : X.obj j = X'.obj j := eq_of_heq (Sigma.mk.inj (Functor.congr_obj h j)).2
  refine CategoryTheory.Functor.ext hx fun j j' f => (Sigma.incl i).map_injective ?_
  rw [Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map]
  exact Functor.congr_hom h f

end

variable {k : Type w} [Field k] {m m' a a' : ℕ} {R R' : Type} [Preorder R] [Preorder R']
  {C : LevelCondition k}

/-- A constant string is normal. -/
theorem isNormal_of_eq_constString {x : C.StringCat m (Fin (a + 1)) R}
    {L : C.Obj m (Fin (a + 1))} (h : x = constString L) : IsNormal x.2 := by
  subst h
  exact fun β => ⟨rfl, rfl⟩

/-- Restrictions of normal strings are normal. -/
theorem IsNormal.pullback {V : R → LevelData k m (Fin (a + 1))} {x : LevelString V}
    (hx : IsNormal x) (φ : ColourMap m' m) (f : Fin (a' + 1) →o Fin (a + 1)) (g : R' →o R) :
    IsNormal (x.pullback φ f g) := fun β => by
  obtain ⟨h, e⟩ := hx (g β)
  exact ⟨congrArg (LevelHom.pullbackFunctor φ f).obj h,
    (congrArg (LevelHom.pullbackFunctor φ f).mapIso e).trans (eqToIso_map _ _)⟩

/-- The strings with constant points are normal. -/
theorem isNormal_of_mem {X : SegalGamma × SimplexCategoryᵒᵖ × SimplexCategoryᵒᵖ}
    {x : C.stringDiagram.obj X} (hx : (constPoints C).strings.mem x) : IsNormal (Sigma.snd x) :=
  fun β => by
    obtain ⟨L, hL⟩ := hx (SimplexCategory.const ⦋0⦌ X.2.2.unop β).op
    exact isNormal_of_eq_constString hL (0 : Fin 1)

/-- Every chain of strings has fixed vertices. -/
theorem exists_comp_stringIncl_eq {c : ℕ} (Z : Fin (c + 1) ⥤ C.StringCat m (Fin (a + 1)) R) :
    ∃ (V : R → C.Obj m (Fin (a + 1))) (X : Fin (c + 1) ⥤ C.StringsWith V),
      X ⋙ C.stringIncl V = Z :=
  ⟨_, exists_comp_incl_eq Z _ fun j => (fst_eq (Z.map (homOfLE (Fin.zero_le j)))).symm⟩

section

variable {γ γ' : SegalGamma} {K K' : Fin 3 → SimplexCategory}

/-- The chain of icons of strings of a vertex of the space of normal strings. -/
def stringChain (z : ((normalMorita k).stringSpace.obj (γ, op K)) _⦋0⦌) :
    Fin ((K 2).len + 1) ⥤ (moritaCondition k).StringCat γ.card (Fin ((K 0).len + 1))
      (Fin ((K 1).len + 1)) :=
  ((show ComposableArrows (Core (ComposableArrows ((normalMorita k).obj (γ, op (K 0), op (K 1)))
      (K 2).len)) 0 from z).obj (0 : Fin 1)).of ⋙
    (constPoints (moritaCondition k)).strings.incl (γ, op (K 0), op (K 1))

/-- The strings of a vertex of the space of normal strings are normal. -/
theorem isNormal_stringChain (z : ((normalMorita k).stringSpace.obj (γ, op K)) _⦋0⦌)
    (i : Fin ((K 2).len + 1)) : IsNormal ((stringChain z).obj i).2 :=
  isNormal_of_mem (X := (γ, op (K 0), op (K 1)))
    (((show ComposableArrows (Core (ComposableArrows ((normalMorita k).obj (γ, op (K 0), op (K 1)))
      (K 2).len)) 0 from z).obj (0 : Fin 1)).of.obj i).2

/-- The chain of icons of strings is natural. -/
theorem stringChain_map (u : ((γ, op K) : SegalGamma × (MultiSimplex 3)ᵒᵖ) ⟶ (γ', op K'))
    (z : ((normalMorita k).stringSpace.obj (γ, op K)) _⦋0⦌) :
    stringChain (((normalMorita k).stringSpace.map u).app _ z) =
      (u.2.unop 2).toOrderHom.monotone.functor ⋙ stringChain z ⋙
        restrictStrings (SegalGamma.colour u.1) (u.2.unop 0).toOrderHom (u.2.unop 1).toOrderHom :=
  rfl

/-- A chain of icons with given vertices that a vertex of the space of normal strings is consists of
normal strings. -/
theorem isNormal_of_comp_eq {z : ((normalMorita k).stringSpace.obj (γ, op K)) _⦋0⦌}
    {V : Fin ((K 1).len + 1) → (moritaCondition k).Obj γ.card (Fin ((K 0).len + 1))}
    {X : Fin ((K 2).len + 1) ⥤ (moritaCondition k).StringsWith V}
    (h : X ⋙ (moritaCondition k).stringIncl V = stringChain z) (i : Fin ((K 2).len + 1)) :
    IsNormal (X.obj i) := by
  have := isNormal_stringChain z i
  rw [← h] at this
  exact this

/-- Restriction of strings with given vertices. -/
theorem stringIncl_comp_restrictStrings (V : R → C.Obj m (Fin (a + 1))) (φ : ColourMap m' m)
    (f : Fin (a' + 1) →o Fin (a + 1)) (g : R' →o R) :
    C.stringIncl V ⋙ restrictStrings φ f g = LevelString.pullbackFunctor φ f g ⋙
      C.stringIncl fun β => (V (g β)).pullback φ f :=
  CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ _ => HEq.rfl

/-- The point of a vertex of the space of normal strings. -/
theorem exists_stringPoint (z : ((normalMorita k).stringSpace.obj (γ, op K)) _⦋0⦌) :
    ∃ y : (((HigherCat.rowsAmbient (rows (RexOp.{w} k)) 1).obj γ.card).obj (op K)) _⦋0⦌,
      ∀ (V : Fin ((K 1).len + 1) → (moritaCondition k).Obj γ.card (Fin ((K 0).len + 1)))
        (X : Fin ((K 2).len + 1) ⥤ (moritaCondition k).StringsWith V)
        (hX : ∀ i, IsNormal (X.obj i)), X ⋙ (moritaCondition k).stringIncl V = stringChain z →
          y = stringPoint X hX := by
  obtain ⟨V, X, h⟩ := exists_comp_stringIncl_eq (stringChain z)
  refine ⟨stringPoint X (isNormal_of_comp_eq h), fun V' X' hX' h' => ?_⟩
  obtain ⟨rfl, hX⟩ := comp_incl_unique (h.trans h'.symm)
  obtain rfl := eq_of_heq hX
  rfl

end

end ComparisonTheorems.TCPresentation.Points
