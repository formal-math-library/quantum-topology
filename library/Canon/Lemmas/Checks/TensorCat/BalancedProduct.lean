/-
Balanced functors out of a Deligne–Kelly product of two module categories.
-/
import Canon.Lemmas.HigherFusion.GappedBoundary.DeligneKellyGenerators
import Canon.TensorCat.BalancedCategory
import Canon.TensorCat.RelativeDeligneKelly

/-!
# Right exact balanced functors out of a Deligne–Kelly product

Let a monoidal category `C` act on `M` from the right and on `N` from the left. A `C`-balanced
functor out of `M ⊠ N` is a right exact linear functor `F` out of the Deligne–Kelly product, with
isomorphisms `F ((m ⊙ᵣ c) ⊠ n) ≅ F (m ⊠ (c ⊙ₗ n))`. `TensorCat.BalancedFunctor` has a functor of two
variables in place of `F`. Both forms are the same, and so are the relative tensor products that
they define.

## Main statements

* `Checks.RexBalanced`: balanced functors out of a Deligne–Kelly product, a category.
* `Checks.RexBalanced.isEquivalence_toBalanced`: their category is that of balanced functors of two
  variables.
* `Checks.RexBalanced.isRelativeDeligneKellyProduct_iff`: a balanced functor out of the product is
  universal exactly when its functor of two variables is.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat HigherFusion

open scoped MonoidalLeftAction MonoidalRightAction

universe w v u

namespace Checks

variable {k : Type w} [Field k]
variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
variable {M : Type u} [Category.{v} M] [Preadditive M] [Linear k M] [MonoidalRightAction C M]
variable {N : Type u} [Category.{v} N] [Preadditive N] [Linear k N] [MonoidalLeftAction C N]
variable {P : Type u} [Category.{v} P] [Preadditive P] [Linear k P]

variable (k C) in
/-- A `C`-balanced functor out of `P`, where `T : M × N → P` is the universal functor of a
Deligne–Kelly product: a right exact linear functor `F` with isomorphisms
`F ((m ⊙ᵣ c) ⊠ n) ≅ F (m ⊠ (c ⊙ₗ n))`, natural and compatible with the associators and the unitors
of the two actions. -/
structure RexBalanced (T : M ⥤ N ⥤ P) (L : Type u) [Category.{v} L] [Preadditive L]
    [Linear k L] where
  /-- The functor out of the product. -/
  functor : P ⥤ L
  /-- It is right exact and linear. -/
  isRightExactLinear : IsRightExactLinear k functor
  /-- The balancing. -/
  balancing (m : M) (c : C) (n : N) :
    functor.obj ((T.obj (m ⊙ᵣ c)).obj n) ≅ functor.obj ((T.obj m).obj (c ⊙ₗ n))
  balancing_naturality {m m' : M} {c c' : C} {n n' : N} (f : m ⟶ m') (g : c ⟶ c') (h : n ⟶ n') :
    functor.map ((T.map (f ⊙ᵣₘ g)).app n) ≫ functor.map ((T.obj (m' ⊙ᵣ c')).map h) ≫
        (balancing m' c' n').hom =
      (balancing m c n).hom ≫ functor.map ((T.map f).app (c ⊙ₗ n)) ≫
        functor.map ((T.obj m').map (g ⊙ₗₘ h))
  pentagon (m : M) (c c' : C) (n : N) :
    functor.map ((T.map (αᵣ m c c').hom).app n) ≫ (balancing (m ⊙ᵣ c) c' n).hom ≫
        (balancing m c (c' ⊙ₗ n)).hom =
      (balancing m (c ⊗ c') n).hom ≫ functor.map ((T.obj m).map (αₗ c c' n).hom)
  triangle (m : M) (n : N) :
    (balancing m (𝟙_ C) n).hom ≫ functor.map ((T.obj m).map (λₗ n).hom) =
      functor.map ((T.map (ρᵣ m).hom).app n)

namespace RexBalanced

variable {T : M ⥤ N ⥤ P} {L : Type u} [Category.{v} L] [Preadditive L] [Linear k L]

/-- A transformation of balanced functors out of the product commutes with the balancings. -/
@[ext]
structure Hom (F G : RexBalanced k C T L) where
  /-- The natural transformation. -/
  natTrans : F.functor ⟶ G.functor
  comm (m : M) (c : C) (n : N) :
    (F.balancing m c n).hom ≫ natTrans.app ((T.obj m).obj (c ⊙ₗ n)) =
      natTrans.app ((T.obj (m ⊙ᵣ c)).obj n) ≫ (G.balancing m c n).hom

instance category : Category (RexBalanced k C T L) where
  Hom := Hom
  id F := ⟨𝟙 F.functor, fun m c n => by simp⟩
  comp η θ := ⟨η.natTrans ≫ θ.natTrans, fun m c n => by
    rw [NatTrans.comp_app, NatTrans.comp_app, reassoc_of% η.comm, θ.comm, Category.assoc]⟩

/-- Balanced functors out of the product, as balanced functors of two variables. -/
def toBalanced (hT : rexBifunctors k M N P T) :
    RexBalanced k C T L ⥤ BalancedFunctor k C M N L where
  obj F :=
    { functor := T ⋙ (Functor.whiskeringRight N P L).obj F.functor
      isRightExactBilinear :=
        ⟨fun m => rexFunctors_comp k L (hT.1 m) F.isRightExactLinear,
          fun n => rexFunctors_comp k L (hT.2 n) F.isRightExactLinear⟩
      balancing := F.balancing
      balancing_naturality := F.balancing_naturality
      pentagon := F.pentagon
      triangle := F.triangle }
  map η :=
    { natTrans := Functor.whiskerLeft T ((Functor.whiskeringRight N P L).map η.natTrans)
      comm := η.comm }

section ofIso

variable (B : BalancedFunctor k C M N L) {G : P ⥤ L}
  (e : T ⋙ (Functor.whiskeringRight N P L).obj G ≅ B.functor)

/-- The isomorphism at a pair of objects. -/
private def pairIso (m : M) (n : N) : G.obj ((T.obj m).obj n) ≅ (B.functor.obj m).obj n :=
  (e.app m).app n

omit [Preadditive P] [Linear k P] in
private theorem map_fst_comp {m m' : M} (f : m ⟶ m') (n : N) :
    G.map ((T.map f).app n) ≫ (pairIso B e m' n).hom =
      (pairIso B e m n).hom ≫ (B.functor.map f).app n :=
  congrArg (fun t => t.app n) (e.hom.naturality f)

omit [Preadditive P] [Linear k P] in
private theorem map_snd_comp (m : M) {n n' : N} (g : n ⟶ n') :
    G.map ((T.obj m).map g) ≫ (pairIso B e m n').hom =
      (pairIso B e m n).hom ≫ (B.functor.obj m).map g :=
  (e.hom.app m).naturality g

/-- A right exact linear functor out of the product that agrees with a balanced functor of two
variables on pairs is balanced. -/
def ofIso (hG : IsRightExactLinear k G) : RexBalanced k C T L where
  functor := G
  isRightExactLinear := hG
  balancing m c n :=
    pairIso B e (m ⊙ᵣ c) n ≪≫ B.balancing m c n ≪≫ (pairIso B e m (c ⊙ₗ n)).symm
  balancing_naturality {m m' c c' n n'} f g h := by
    have h₁ := B.balancing_naturality f g h
    rw [← cancel_mono (pairIso B e m' (c' ⊙ₗ n')).hom]
    simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [reassoc_of% map_snd_comp B e, reassoc_of% map_fst_comp B e, h₁, map_snd_comp B e,
      reassoc_of% map_fst_comp B e, Iso.inv_hom_id_assoc]
  pentagon m c c' n := by
    have h₁ := B.pentagon m c c' n
    rw [← cancel_mono (pairIso B e m (c ⊙ₗ c' ⊙ₗ n)).hom]
    simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id, Category.comp_id,
      Iso.inv_hom_id_assoc]
    rw [reassoc_of% map_fst_comp B e, h₁, map_snd_comp B e, Iso.inv_hom_id_assoc]
  triangle m n := by
    have h₁ := B.triangle m n
    rw [← cancel_mono (pairIso B e m n).hom]
    simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc]
    rw [map_snd_comp B e, map_fst_comp B e, Iso.inv_hom_id_assoc, h₁]

end ofIso

/-- A balanced functor out of the product, followed by a right exact linear functor. -/
def postcomp {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear k Q] (B : RexBalanced k C T Q)
    (L : Type u) [Category.{v} L] [Preadditive L] [Linear k L] :
    (rightExactLinear k Q L).FullSubcategory ⥤ RexBalanced k C T L where
  obj G :=
    { functor := B.functor ⋙ G.obj
      isRightExactLinear := rexFunctors_comp k L B.isRightExactLinear G.property
      balancing := fun m c n => G.obj.mapIso (B.balancing m c n)
      balancing_naturality := fun f g h => by
        have := congrArg G.obj.map (B.balancing_naturality f g h)
        simp only [Functor.map_comp] at this
        exact this
      pentagon := fun m c c' n => by
        have := congrArg G.obj.map (B.pentagon m c c' n)
        simp only [Functor.map_comp] at this
        exact this
      triangle := fun m n => by
        have := congrArg G.obj.map (B.triangle m n)
        simp only [Functor.map_comp] at this
        exact this }
  map η :=
    { natTrans := Functor.whiskerLeft B.functor η.hom
      comm := fun m c n => η.hom.naturality (B.balancing m c n).hom }

variable (hT : IsDeligneKellyProduct k T)

/-- Balanced functors out of a Deligne–Kelly product are the same as balanced functors of two
variables. -/
theorem isEquivalence_toBalanced [HasFiniteColimits L] :
    (toBalanced (C := C) (L := L) hT.rexBifunctor).IsEquivalence where
  faithful := ⟨fun {F G η θ} h => by
    have : HasFiniteBiproducts L := HasFiniteBiproducts.of_hasFiniteCoproducts
    have := hasBinaryBiproducts_of_finite_biproducts L
    refine Hom.ext (natTrans_ext_of_isDeligneKellyProduct hT F.isRightExactLinear
      G.isRightExactLinear fun m n => ?_)
    exact congrArg (fun t => ((BalancedFunctor.Hom.natTrans t).app m).app n) h⟩
  full := ⟨fun {F G} φ => by
    have : HasFiniteBiproducts L := HasFiniteBiproducts.of_hasFiniteCoproducts
    have := hasBinaryBiproducts_of_finite_biproducts L
    obtain ⟨γ, hγ⟩ := exists_natTrans_of_isDeligneKellyProduct hT F.isRightExactLinear
      G.isRightExactLinear φ.natTrans
    refine ⟨⟨γ, fun m c n => ?_⟩, BalancedFunctor.Hom.ext ?_⟩
    · rw [hγ, hγ]
      exact φ.comm m c n
    · ext m n
      exact hγ m n⟩
  essSurj := ⟨fun B => by
    obtain ⟨G, hG, ⟨e⟩⟩ := exists_factorization_of_isDeligneKellyProduct hT B.functor
      B.isRightExactBilinear
    refine ⟨ofIso B e hG, ⟨BalancedFunctor.isoMk e ?_⟩⟩
    intro m c n
    change (pairIso B e (m ⊙ᵣ c) n ≪≫ B.balancing m c n ≪≫
      (pairIso B e m (c ⊙ₗ n)).symm).hom ≫ (pairIso B e m (c ⊙ₗ n)).hom =
        (pairIso B e (m ⊙ᵣ c) n).hom ≫ _
    simp⟩

/-- The relative Deligne–Kelly tensor product may be read with balanced functors out of the product
`M ⊠ N`: such a functor is universal among these exactly when its functor of two variables is a
relative Deligne–Kelly tensor product. -/
theorem isRelativeDeligneKellyProduct_iff {Q : Type u} [Category.{v} Q] [Preadditive Q]
    [Linear k Q] (B : RexBalanced k C T Q) :
    IsRelativeDeligneKellyProduct k ((toBalanced hT.rexBifunctor).obj B) ↔
      HasFiniteColimits Q ∧ ∀ (L : Type u) [Category.{v} L] [Preadditive L] [Linear k L]
        [HasFiniteColimits L], (B.postcomp L).IsEquivalence := by
  have key (L : Type u) [Category.{v} L] [Preadditive L] [Linear k L] [HasFiniteColimits L] :
      (B.postcomp L).IsEquivalence ↔
        (((toBalanced hT.rexBifunctor).obj B).postcompFunctor L).IsEquivalence := by
    have := isEquivalence_toBalanced (C := C) (L := L) hT
    let i : B.postcomp L ⋙ toBalanced hT.rexBifunctor ≅
        ((toBalanced hT.rexBifunctor).obj B).postcompFunctor L := Iso.refl _
    constructor
    · intro h
      exact Functor.isEquivalence_of_iso i
    · intro h
      have := Functor.isEquivalence_of_iso i.symm
      exact Functor.isEquivalence_of_comp_right _ (toBalanced hT.rexBifunctor)
  exact ⟨fun h => ⟨h.hasFiniteColimits, fun L _ _ _ _ => (key L).2 (h.isEquivalence L)⟩,
    fun h => ⟨h.1, fun L _ _ _ _ => (key L).1 (h.2 L)⟩⟩

end RexBalanced

end Checks
