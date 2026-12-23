import Canon.HigherCat.InvertibleTheories
import Canon.HigherCat.InvertibleTheory.Sanity
import Canon.HigherCat.PicardSubgroupoid.Sanity
import Canon.Lemmas.Bordism.Higher.PointCountTheory
import Canon.Lemmas.HigherCat.CoherentNat
import Canon.Lemmas.HigherCat.LaxArrowOrdered
import Canon.Lemmas.HigherCat.TargetComposition

/-!
# Tests of the space of invertible theories

Its vertices are the invertible theories: the inclusion of `ℕ` in `ℤ` is one and the identity of
`ℕ` is none, nor is that of the ordered integers, all of whose objects are invertible. The comparison lands in it, sends a strict functor to its composite, and is natural
in the target. Composition with maps of targets is functorial, the identity law included, and
commutes with restriction along maps of sources, and acts on the values of a theory, in every
degree, by the map: with the doubling of `ℤ` the inclusion of `ℕ` becomes `a ↦ 2a`. The theory
comes first and the map second, as the endomorphisms of `ℤ × ℤ` show. The field theory that
counts framed points with a weight goes to the one with the image of the weight, and invertible
theories stay invertible.
-/

noncomputable section

namespace HigherCat.InvertibleTheoriesSanity

open CategoryTheory Simplicial Opposite MonoidalCategory InvertibleTheorySanity PicardSubgroupoidSanity

universe u

variable {n : ℕ}

/-- The vertices are the invertible theories. -/
theorem mem_vertices_iff {A B : SegalGamma ⥤ NUpleSimplicialSpace.{u} n}
    (Z : (symmMonoidalFun A B).Obj) :
    Z ∈ (symmMonoidalFun.invertibleTheories A B).obj (op ⦋0⦌) ↔
      symmMonoidalFun.IsInvertibleTheory Z := by
  refine ⟨fun h => ?_, fun h v => ?_⟩
  · have := h (𝟙 ⦋0⦌)
    rwa [op_id, CategoryTheory.Functor.map_id] at this
  · rw [Subsingleton.elim v (𝟙 ⦋0⦌), op_id, CategoryTheory.Functor.map_id]
    exact h

/-- A simplex belongs exactly when all its vertices are invertible. -/
theorem mem_iff {A B : SegalGamma ⥤ NUpleSimplicialSpace.{u} n} {Δ : SimplexCategoryᵒᵖ}
    (s : (symmMonoidalFun A B).core.obj Δ) :
    s ∈ (symmMonoidalFun.invertibleTheories A B).obj Δ ↔
      ∀ v : ⦋0⦌ ⟶ Δ.unop, (symmMonoidalFun A B).core.map v.op s ∈
        (symmMonoidalFun.invertibleTheories A B).obj (op ⦋0⦌) :=
  ⟨fun h v => (mem_vertices_iff _).2 (h v), fun h v => (mem_vertices_iff _).1 (h v)⟩

/-- The inclusion of `ℕ` in `ℤ` is a point of the space. -/
theorem natCast_mem (n : ℕ) :
    symmMonoidalFun.ofNatTrans ((gammaConst n).map (AddCommMonCat.ofHom (Nat.castAddMonoidHom ℤ))) ∈
      (symmMonoidalFun.invertibleTheories ((gammaConst n).obj (AddCommMonCat.of ℕ))
        ((gammaConst n).obj (AddCommMonCat.of ℤ))).obj (op ⦋0⦌) :=
  (mem_vertices_iff _).2 (isInvertibleTheory_gammaConst_natCast n)

/-- The identity of `ℕ` is no point of it. -/
theorem id_nat_notMem (n : ℕ) :
    symmMonoidalFun.ofNatTrans (𝟙 ((gammaConst n).obj (AddCommMonCat.of ℕ))) ∉
      (symmMonoidalFun.invertibleTheories ((gammaConst n).obj (AddCommMonCat.of ℕ))
        ((gammaConst n).obj (AddCommMonCat.of ℕ))).obj (op ⦋0⦌) := fun h =>
  not_isInvertibleTheory_id_gammaConst_nat n ((mem_vertices_iff _).1 h)

/-- Invertible values on objects are not enough: the identity of the integers ordered by `≤`, a
category whose morphisms are the inequalities, has invertible values on all objects and is no
point of the space. -/
theorem id_orderedInt_notMem :
    (∀ x : ((orderedGamma (Multiplicative ℤ)).obj (1 : ℕ)).Obj,
      IsInvertibleObj (orderedGamma (Multiplicative ℤ))
        ((symmMonoidalFun.evalAt (orderedGamma (Multiplicative ℤ)) (op (zeroIndex 1)) x).app
          (op ⦋0⦌) (symmMonoidalFun.ofNatTrans (𝟙 (orderedGamma (Multiplicative ℤ)))))) ∧
      symmMonoidalFun.ofNatTrans (𝟙 (orderedGamma (Multiplicative ℤ))) ∉
        (symmMonoidalFun.invertibleTheories (orderedGamma (Multiplicative ℤ))
          (orderedGamma (Multiplicative ℤ))).obj (op ⦋0⦌) :=
  ⟨isInvertibleObj_evalAt_id_orderedGamma_int, fun h =>
    not_isInvertibleTheory_id_orderedGamma_int ((mem_vertices_iff _).1 h)⟩

/-- The identity of the natural numbers up to parity, whose morphisms need not be identities, is
a point of the space. -/
theorem id_parityNat_mem :
    symmMonoidalFun.ofNatTrans (𝟙 (orderedGamma ParityNat)) ∈
      (symmMonoidalFun.invertibleTheories (orderedGamma ParityNat)
        (orderedGamma ParityNat)).obj (op ⦋0⦌) :=
  (mem_vertices_iff _).2 isInvertibleTheory_id_orderedGamma_parityNat.1

/-- The comparison takes values in the invertible theories. -/
theorem picardComparison_mem {A R : SegalGamma ⥤ NUpleSimplicialSpace.{u} n} (a : A ⟶ R)
    (B : SegalGamma ⥤ NUpleSimplicialSpace.{u} n) {Δ : SimplexCategoryᵒᵖ}
    (s : (symmMonoidalFun R (picardSubgroupoid B)).core.obj Δ) :
    (symmMonoidalFun.picardComparison a B).app Δ s ∈
      (symmMonoidalFun.invertibleTheories A B).obj Δ := by
  intro v
  rw [← NatTrans.naturality_apply (symmMonoidalFun.picardComparison a B) v.op s]
  exact isInvertibleTheory_postcomp_inclusion B
    ((coherentNat.precomp (Functor.uncurry.map a ▷ _) _).app (op ⦋0⦌)
      ((symmMonoidalFun R (picardSubgroupoid B)).core.map v.op s))

/-- A strict functor goes to the composite with `a` and the inclusion. -/
theorem picardComparison_ofNatTrans {A R : SegalGamma ⥤ NUpleSimplicialSpace.{u} n} (a : A ⟶ R)
    (B : SegalGamma ⥤ NUpleSimplicialSpace.{u} n) (G : R ⟶ picardSubgroupoid B) :
    (symmMonoidalFun.picardComparison a B).app (op ⦋0⦌) (symmMonoidalFun.ofNatTrans G) =
      symmMonoidalFun.ofNatTrans (a ≫ G ≫ picardSubgroupoid.inclusion B) := by
  show (coherentNat.postcomp _ _).app _ ((coherentNat.precomp _ _).app _ _) = _
  rw [symmMonoidalFun.ofNatTrans, coherentNat.precomp_ofNatTrans, coherentNat.postcomp_ofNatTrans]
  unfold symmMonoidalFun.ofNatTrans
  congr 1

/-- **Example.** Along `ℕ → ℤ`, the group completion, the comparison sends the identification of
`ℤ` with its maximal Picard subgroupoid to the inclusion of `ℕ` in `ℤ`. -/
theorem picardComparison_natCast (n : ℕ) :
    haveI := isIso_inclusion_gammaConst_int n
    (symmMonoidalFun.picardComparison
        ((gammaConst n).map (AddCommMonCat.ofHom (Nat.castAddMonoidHom ℤ)))
        ((gammaConst n).obj (AddCommMonCat.of ℤ))).app (op ⦋0⦌)
        (symmMonoidalFun.ofNatTrans
          (inv (picardSubgroupoid.inclusion ((gammaConst n).obj (AddCommMonCat.of ℤ))))) =
      symmMonoidalFun.ofNatTrans
        ((gammaConst n).map (AddCommMonCat.ofHom (Nat.castAddMonoidHom ℤ))) := by
  rw [picardComparison_ofNatTrans, IsIso.inv_hom_id, Category.comp_id]

/-- Composition with `f` sends a strict functor to its composite with `f`. -/
theorem postcomp_ofNatTrans {A B B' : SegalGamma ⥤ NUpleSimplicialSpace.{u} n} (G : A ⟶ B)
    (f : B ⟶ B') :
    (symmMonoidalFun.postcomp A f).app (op ⦋0⦌) (symmMonoidalFun.ofNatTrans G) =
      symmMonoidalFun.ofNatTrans (G ≫ f) := by
  show (coherentNat.postcomp _ _).app _ _ = _
  rw [symmMonoidalFun.ofNatTrans, coherentNat.postcomp_ofNatTrans]
  unfold symmMonoidalFun.ofNatTrans
  congr 1

/-- Composition with a composite is the composite of the two compositions. -/
theorem postcomp_comp (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} n)
    {B B' B'' : SegalGamma ⥤ NUpleSimplicialSpace.{u} n} (f : B ⟶ B') (g : B' ⟶ B'') :
    symmMonoidalFun.postcomp A (f ≫ g) =
      symmMonoidalFun.postcomp A f ≫ symmMonoidalFun.postcomp A g :=
  coherentNat.postcomp_comp _ (Functor.uncurry.map f) (Functor.uncurry.map g)

/-- Composition with the identity of the target changes no theory, in any degree. -/
theorem postcomp_identity (A B : SegalGamma ⥤ NUpleSimplicialSpace.{u} n) :
    symmMonoidalFun.postcomp A (𝟙 B) = 𝟙 (symmMonoidalFun A B).core :=
  symmMonoidalFun.postcomp_id A B

/-- Composition with a map of targets commutes with restriction along a map of sources. -/
theorem postcomp_precomp_comm {A A' B B' : SegalGamma ⥤ NUpleSimplicialSpace.{u} n}
    (ι : A ⟶ A') (f : B ⟶ B') :
    symmMonoidalFun.postcomp A' f ≫ (symmMonoidalFun.precomp ι B').app (op (zeroIndex n)) =
      (symmMonoidalFun.precomp ι B).app (op (zeroIndex n)) ≫ symmMonoidalFun.postcomp A f :=
  symmMonoidalFun.postcomp_precomp ι f

/-- In every degree, the value at an object of a composed theory is the image under `f` of the
value of the theory. -/
theorem evalAt_postcomp {A B B' : SegalGamma ⥤ NUpleSimplicialSpace.{u} n} (f : B ⟶ B')
    (k : (Fin n → SimplexCategory)ᵒᵖ) (p : ((A.obj (1 : ℕ)).obj k) _⦋0⦌) :
    symmMonoidalFun.postcomp A f ≫ symmMonoidalFun.evalAt B' k p =
      symmMonoidalFun.evalAt B k p ≫ (f.app (1 : ℕ)).app k := by
  refine NatTrans.ext (funext fun Δ => ConcreteCategory.hom_ext _ _ fun φ => ?_)
  refine (congrArg SSet.yonedaEquiv (CoherentFamily.evalAt_postcomp (Functor.uncurry.map f) _ _ _)).trans ?_
  rfl

/-- **Example.** Composed with the doubling of `ℤ`, the inclusion of `ℕ` in `ℤ` is the theory
that has the value `2a` at each object `a`. -/
theorem postcomp_double_natCast (n a : ℕ) :
    gammaConst.toElement
      ((symmMonoidalFun.evalAt ((gammaConst n).obj (AddCommMonCat.of ℤ)) (op (zeroIndex n))
          (gammaConst.ofElement n (op (zeroIndex n)) a)).app (op ⦋0⦌)
        ((symmMonoidalFun.postcomp ((gammaConst n).obj (AddCommMonCat.of ℕ))
            ((gammaConst n).map
              (AddCommMonCat.ofHom (AddMonoidHom.mulLeft (2 : ℤ))))).app (op ⦋0⦌)
          (symmMonoidalFun.ofNatTrans
            ((gammaConst n).map (AddCommMonCat.ofHom (Nat.castAddMonoidHom ℤ)))))) = 2 * (a : ℤ) := by
  rw [postcomp_ofNatTrans]
  have h : ∀ {A B : SegalGamma ⥤ NUpleSimplicialSpace n} (F : A ⟶ B)
      (k : (Fin n → SimplexCategory)ᵒᵖ) (p : ((A.obj (1 : ℕ)).obj k) _⦋0⦌),
      (symmMonoidalFun.evalAt B k p).app (op ⦋0⦌) (symmMonoidalFun.ofNatTrans F) =
        ((F.app (1 : ℕ)).app k).app (op ⦋0⦌) p :=
    fun F k p => coherentNat.evalAt_ofNatTrans _ _ _
  rw [h]
  rfl

/-- **Example.** The theory comes first and the map second: the first projection of `ℤ × ℤ`,
composed with the exchange of the two factors, has the value `(0, a)` at `(a, b)`. -/
theorem postcomp_swap_projection (n : ℕ) (a b : ℤ) :
    gammaConst.toElement
      ((symmMonoidalFun.evalAt ((gammaConst n).obj (AddCommMonCat.of (ℤ × ℤ))) (op (zeroIndex n))
          (gammaConst.ofElement n (op (zeroIndex n)) (a, b))).app (op ⦋0⦌)
        ((symmMonoidalFun.postcomp ((gammaConst n).obj (AddCommMonCat.of (ℤ × ℤ)))
            ((gammaConst n).map (AddCommMonCat.ofHom
              ((AddMonoidHom.snd ℤ ℤ).prod (AddMonoidHom.fst ℤ ℤ))))).app (op ⦋0⦌)
          (symmMonoidalFun.ofNatTrans ((gammaConst n).map (AddCommMonCat.ofHom
            ((AddMonoidHom.inl ℤ ℤ).comp (AddMonoidHom.fst ℤ ℤ))))))) = ((0 : ℤ), a) := by
  rw [postcomp_ofNatTrans]
  have h : ∀ {A B : SegalGamma ⥤ NUpleSimplicialSpace n} (F : A ⟶ B)
      (p : ((A.obj (1 : ℕ)).obj (op (zeroIndex n))) _⦋0⦌),
      (symmMonoidalFun.evalAt B _ p).app (op ⦋0⦌) (symmMonoidalFun.ofNatTrans F) =
        ((F.app (1 : ℕ)).app _).app (op ⦋0⦌) p := fun F p => coherentNat.evalAt_ofNatTrans _ _ _
  rw [h]
  rfl

/-- **Example.** The field theory on framed points that has the value `c` at the point, followed
by a homomorphism `φ` of the values, is the one that has the value `φ c` there. -/
theorem postcomp_countTrans {M N : Type} [AddCommMonoid M] [AddCommMonoid N] (φ : M →+ N) (c : M) :
    (symmMonoidalFun.postcomp (HigherBord.PBordFrGamma 0 0)
        ((gammaConst 0).map (AddCommMonCat.ofHom φ))).app (op ⦋0⦌)
        (symmMonoidalFun.ofNatTrans (HigherBord.PBordStrGamma.countTrans _ _ c)) =
      symmMonoidalFun.ofNatTrans (HigherBord.PBordStrGamma.countTrans _ _ (φ c)) := by
  refine (postcomp_ofNatTrans (A := HigherBord.PBordFrGamma 0 0) _ _).trans
    (congrArg symmMonoidalFun.ofNatTrans ?_)
  ext m K L p
  funext β
  exact map_nsmul φ _ _

/-- Composition with a map of targets keeps the invertible theories. -/
theorem postcomp_mem_invertibleTheories {A B B' : SegalGamma ⥤ NUpleSimplicialSpace.{u} n}
    (f : B ⟶ B') {Δ : SimplexCategoryᵒᵖ} {s : (symmMonoidalFun A B).core.obj Δ}
    (hs : s ∈ (symmMonoidalFun.invertibleTheories A B).obj Δ) :
    (symmMonoidalFun.postcomp A f).app Δ s ∈ (symmMonoidalFun.invertibleTheories A B').obj Δ := by
  intro v
  rw [← NatTrans.naturality_apply (symmMonoidalFun.postcomp A f) v.op s]
  exact isInvertibleTheory_postcomp f (hs v)

/-- The induced map of maximal Picard subgroupoids is the restriction of the map. -/
theorem map_comp_inclusion {B B' : SegalGamma ⥤ NUpleSimplicialSpace.{u} n} (f : B ⟶ B') :
    picardSubgroupoid.map f ≫ picardSubgroupoid.inclusion B' =
      picardSubgroupoid.inclusion B ≫ f :=
  rfl

/-- The induced map of an identity is the identity, and that of a composite the composite. -/
theorem map_id_and_comp {B B' B'' : SegalGamma ⥤ NUpleSimplicialSpace.{u} n} (f : B ⟶ B')
    (g : B' ⟶ B'') : picardSubgroupoid.map (𝟙 B) = 𝟙 (picardSubgroupoid B) ∧
      picardSubgroupoid.map (f ≫ g) = picardSubgroupoid.map f ≫ picardSubgroupoid.map g :=
  ⟨rfl, rfl⟩

/-- The comparison is natural in the target. -/
theorem picardComparison_natural {A R : SegalGamma ⥤ NUpleSimplicialSpace.{u} n} (a : A ⟶ R)
    {B B' : SegalGamma ⥤ NUpleSimplicialSpace.{u} n} (f : B ⟶ B') :
    symmMonoidalFun.picardComparison a B ≫ symmMonoidalFun.postcomp A f =
      symmMonoidalFun.postcomp R (picardSubgroupoid.map f) ≫
        symmMonoidalFun.picardComparison a B' := by
  show (coherentNat.precomp _ _ ≫ coherentNat.postcomp _ _) ≫ coherentNat.postcomp _ _ =
    coherentNat.postcomp _ _ ≫ coherentNat.precomp _ _ ≫ coherentNat.postcomp _ _
  rw [Category.assoc, ← coherentNat.postcomp_comp, ← Functor.map_comp, ← map_comp_inclusion,
    Functor.map_comp, coherentNat.postcomp_comp, ← Category.assoc,
    ← coherentNat.precomp_postcomp, Category.assoc]

end HigherCat.InvertibleTheoriesSanity

end
