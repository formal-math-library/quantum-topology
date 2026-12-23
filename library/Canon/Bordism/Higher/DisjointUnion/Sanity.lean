import Canon.Bordism.Higher.DisjointUnion
import Canon.Bordism.Higher.BordGamma.Sanity
import Canon.Bordism.Higher.Gamma.Sanity
import Canon.Lemmas.HigherCat.GammaMonoidComplete
import Canon.Lemmas.Bordism.Higher.Box

/-!
# Tests for the disjoint union structure on the bordism category

* Examples: for `n = 0` such a structure exists, on every bordism category; for every `n` a
  bordism category with equivalences as Segal maps carries one.
* What it gives: a map from the tuples of disjoint bordisms under which the product of the
  entries of a pair is their union, the exchange swaps them, the unit is the empty bordism and
  every object is reached up to equivalence; so any finitely many objects are represented by
  pairwise disjoint bordisms.
* Values: for `n = 0` the point and the empty bordism differ; the open box for every `n`; the cup
  with a line beside it for `n = 1`.
* Non-example: the structure of the trivial monoid, whose space has one object.
* Any two structures are joined by a zigzag of equivalences at every level under the bordisms.
-/

namespace HigherBord

namespace DisjointUnionSanity

open CategoryTheory Opposite Simplicial HigherCat NUpleSimplicialSpace PBordGammaSanity

variable {n : ℕ} {C : NUpleSimplicialSpace.{0} n}

/-! ### Examples -/

/-- A bordism category whose Segal maps are equivalences carries the disjoint union
structure. -/
theorem exists_of_isSymmetricMonoidal (B : BordGamma n n) (h : IsSymmetricMonoidal B.obj) :
    ∃ S : SymmMonoidalStructure (B.obj.obj (1 : ℕ)),
      S.gamma = B.obj ∧ IsDisjointUnionStructure S :=
  ⟨⟨B.obj, ⟨h, fun m => BordGammaSanity.isCompleteNFoldSegal_obj B m⟩, Iso.refl _⟩, rfl, B,
    ⟨Iso.refl _⟩⟩

/-- For `n = 0` every bordism category carries the disjoint union structure. -/
theorem exists_on_bordGamma_zero (B : BordGamma 0 0) :
    ∃ S : SymmMonoidalStructure (B.obj.obj (1 : ℕ)),
      S.gamma = B.obj ∧ IsDisjointUnionStructure S :=
  exists_of_isSymmetricMonoidal B (BordGammaSanity.isSymmetricMonoidal_zero B)

/-- For `n = 0` the structure exists: the spaces of tuples of disjoint finite sets of points in
`ℝ^∞`, replaced by Kan complexes. -/
theorem exists_zero :
    ∃ (C : NUpleSimplicialSpace.{0} 0) (S : SymmMonoidalStructure C),
      IsDisjointUnionStructure S :=
  let ⟨B⟩ := BordGammaSanity.nonempty_zero 0
  let ⟨S, _, h⟩ := exists_on_bordGamma_zero B
  ⟨_, S, h⟩

/-! ### What the structure gives -/

/-- The structure lives on a complete `n`-fold Segal space, a copy of a bordism category. -/
theorem exists_bordGamma_iso (S : SymmMonoidalStructure C) (h : IsDisjointUnionStructure S) :
    IsCompleteNFoldSegal C ∧ ∃ B : BordGamma n n, Nonempty (B.obj.obj (1 : ℕ) ≅ C) :=
  let ⟨B, ⟨e⟩⟩ := h
  ⟨IsCompleteNFoldSegal.of_iso S.underlyingIso (S.isSymmetricMonoidalComplete.2 _), B,
    ⟨e.app _ ≪≫ S.underlyingIso⟩⟩

/-- There is a map `f` from the tuples of disjoint bordisms under which, at every multi-index and
over every simplex, the Segal morphisms pick the entries, the product of the entries of a pair
is their union, the exchange swaps them and the unit is the empty bordism, and which reaches
every class of objects. -/
theorem exists_incl (S : SymmMonoidalStructure C) (h : IsDisjointUnionStructure S) :
    ∃ f : PBordGamma n n ⟶ S.gamma,
      (∀ K L (p : (((PBordGamma n n).obj (2 : ℕ)).obj K).obj L),
        ∃ q : (((PBordGamma n n).obj (1 : ℕ)).obj K).obj L,
          PBordGamma.intervals q = PBordGamma.intervals p ∧
            PBordGamma.total q 0 = PBordGamma.total p 0 ∪ PBordGamma.total p 1 ∧
            ((S.gamma.map fold).app K).app L (((f.app (2 : ℕ)).app K).app L p) =
              ((f.app (1 : ℕ)).app K).app L q) ∧
      (∀ K L (p : (((PBordGamma n n).obj (2 : ℕ)).obj K).obj L),
        ∃ q : (((PBordGamma n n).obj (2 : ℕ)).obj K).obj L,
          PBordGamma.total q 0 = PBordGamma.total p 1 ∧
            PBordGamma.total q 1 = PBordGamma.total p 0 ∧
            ((S.gamma.map swap).app K).app L (((f.app (2 : ℕ)).app K).app L p) =
              ((f.app (2 : ℕ)).app K).app L q) ∧
      (∀ K L (p : (((PBordGamma n n).obj (0 : ℕ)).obj K).obj L)
        (g : @Quiver.Hom SegalGamma _ (0 : ℕ) (1 : ℕ)),
        ∃ q : (((PBordGamma n n).obj (1 : ℕ)).obj K).obj L, PBordGamma.total q 0 = ∅ ∧
          ((S.gamma.map g).app K).app L (((f.app (0 : ℕ)).app K).app L p) =
            ((f.app (1 : ℕ)).app K).app L q) ∧
      (∀ (m : ℕ) (β : Fin m) K L (p : (((PBordGamma n n).obj m).obj K).obj L),
        ∃ q : (((PBordGamma n n).obj (1 : ℕ)).obj K).obj L,
          PBordGamma.intervals q = PBordGamma.intervals p ∧
            PBordGamma.total q 0 = PBordGamma.total p β ∧
            ((S.gamma.map (SegalGamma.segalMorphism m β)).app K).app L
                (((f.app m).app K).app L p) =
              ((f.app (1 : ℕ)).app K).app L q) ∧
      ∀ m : SegalGamma, Function.Surjective (Quot.map (objMap (f.app m))
        fun _ _ h => IsEquivalentObj.map (f.app m) h) := by
  obtain ⟨B, ⟨e⟩⟩ := h
  have nat : ∀ {a b : SegalGamma} (g : a ⟶ b) K L (p : (((PBordGamma n n).obj a).obj K).obj L),
      ((S.gamma.map g).app K).app L ((((B.incl ≫ e.hom).app a).app K).app L p) =
        (((B.incl ≫ e.hom).app b).app K).app L ((((PBordGamma n n).map g).app K).app L p) :=
    fun g K L p => (congrFun (congrArg (fun t => (t.app K).app L)
      ((B.incl ≫ e.hom).naturality g)) p).symm
  refine ⟨B.incl ≫ e.hom, fun K L p => ⟨_, (map_fold p).1, (map_fold p).2, nat _ K L p⟩,
    fun K L p => ⟨_, (map_swap p).1, (map_swap p).2, nat _ K L p⟩,
    fun K L p g => ⟨_, ?_, nat g K L p⟩,
    fun m β K L p => ⟨_, intervals_map _ p, PBordGammaSanity.map_segalMorphism p β,
      nat _ K L p⟩, fun m => ?_⟩
  · show (⋃ β : Fin 0, ⋃ _ : _, PBordGamma.total p β) = ∅
    exact Set.iUnion_of_empty _
  · intro c
    induction c using Quot.ind with | _ y => ?_
    obtain ⟨a, ha⟩ := BordGammaSanity.surjective_quot_map B m (Quot.mk _ (objMap (e.inv.app m) y))
    induction a using Quot.ind with | _ x => ?_
    refine ⟨Quot.mk _ x, ?_⟩
    have := congrArg (Quot.map (objMap (e.hom.app m))
      fun _ _ h => IsEquivalentObj.map (e.hom.app m) h) ha
    refine this.trans (congrArg (Quot.mk _) ?_)
    exact congrArg (fun t => objMap t y) (e.inv_hom_id_app m)

/-- Any finitely many objects are, up to equivalence, the images of the entries of one tuple of
pairwise disjoint bordisms: so any two objects have their disjoint union as product. -/
theorem exists_disjoint_representatives (S : SymmMonoidalStructure C)
    (h : IsDisjointUnionStructure S) (m : ℕ) (y : Fin m → (S.gamma.obj (1 : ℕ)).Obj) :
    ∃ (f : PBordGamma n n ⟶ S.gamma) (p : NUpleSimplicialSpace.Obj ((PBordGamma n n).obj m)),
      Pairwise (Function.onFun Disjoint (PBordGamma.total p)) ∧
        ∀ β, Quot.mk (IsEquivalentObj (S.gamma.obj (1 : ℕ)))
          (objMap (S.gamma.map (SegalGamma.segalMorphism m β)) (objMap (f.app m) p)) =
            Quot.mk _ (y β) := by
  obtain ⟨f, -, -, -, -, hf⟩ := exists_incl S h
  obtain ⟨B, ⟨e⟩⟩ := h
  obtain ⟨x, hx⟩ := BordGammaSanity.exists_quot_mk_objMap_segalMorphism B m
    fun β => objMap (e.inv.app (1 : ℕ)) (y β)
  obtain ⟨a, ha⟩ := hf m (Quot.mk _ (objMap (e.hom.app m) x))
  induction a using Quot.ind with | _ p => ?_
  refine ⟨f, p, fun β β' hne => PBordGammaSanity.disjoint_total p hne, fun β => ?_⟩
  refine (congrArg (Quot.map (objMap (S.gamma.map (SegalGamma.segalMorphism m β)))
    fun _ _ h => IsEquivalentObj.map _ h) ha).trans ?_
  have := congrArg (Quot.map (objMap (e.hom.app (1 : ℕ)))
    fun _ _ h => IsEquivalentObj.map (e.hom.app (1 : ℕ)) h) (hx β)
  refine (congrArg (Quot.mk _) ?_).trans (this.trans (congrArg (Quot.mk _) ?_))
  · exact congrArg (fun t => objMap t x) (e.hom.naturality (SegalGamma.segalMorphism m β)).symm
  · exact congrArg (fun t => objMap t (y β)) (e.inv_hom_id_app (1 : ℕ))

/-! ### Values -/

/-- For every `n` the open box spanned by given intervals is a bordism of the structure: the
point as an object, the cube as an `n`-morphism. -/
theorem exists_box (S : SymmMonoidalStructure C) (h : IsDisjointUnionStructure S)
    {K : (Fin n → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ}
    (I : ∀ i : Fin n, IntSimplex (K.unop i).len L.unop.len) :
    ∃ (f : PBordGamma n n ⟶ S.gamma) (p : (((PBordGamma n n).obj (1 : ℕ)).obj K).obj L),
      PBordGamma.intervals p = I ∧ PBordGamma.total p 0 = {x | x.1 = 0 ∧ x.2 ∈ boxFamily I} ∧
        ∀ m : SegalGamma, Function.Surjective (Quot.map (objMap (f.app m))
          fun _ _ h => IsEquivalentObj.map (f.app m) h) := by
  obtain ⟨f, -, -, -, -, hf⟩ := exists_incl S h
  refine ⟨f, ⟨(I, fun _ => Total.toInf '' (PBordSimplex.box I).M),
    ⟨0, fun _ => ⟨PBordSimplex.box I, rfl, rfl⟩⟩,
    fun β β' h => absurd (Subsingleton.elim (α := Fin 1) β β') h⟩, rfl, ?_, hf⟩
  show Total.toInf '' _ = _
  rw [Total.toInf_image_zero]
  rfl

/-- For `n = 1` the product of the cup and the vertical line beside it is the union of the two
curves. -/
theorem exists_cup_product {D : NUpleSimplicialSpace.{0} 1} (S : SymmMonoidalStructure D)
    (h : IsDisjointUnionStructure S) :
    ∃ (f : PBordGamma 1 1 ⟶ S.gamma)
      (p : (((PBordGamma 1 1).obj (2 : ℕ)).obj (op fun _ => ⦋1⦌)).obj (op ⦋0⦌))
      (q : (((PBordGamma 1 1).obj (1 : ℕ)).obj (op fun _ => ⦋1⦌)).obj (op ⦋0⦌)),
      ((S.gamma.map fold).app _).app _ (((f.app (2 : ℕ)).app _).app _ p) =
          ((f.app (1 : ℕ)).app _).app _ q ∧
        PBordGamma.total q 0 =
          {x | ((x.2.1 0 = 1 / 2 + 2 * x.1 0 ^ 2 ∧ x.2.1 0 < 1) ∨
            (x.1 0 = 1 ∧ 0 < x.2.1 0 ∧ x.2.1 0 < 1)) ∧ ∀ i ≥ 1, x.1 i = 0} := by
  obtain ⟨f, hfold, -⟩ := exists_incl S h
  obtain ⟨p, h0, h1⟩ := PBordGammaSanity.exists_cup_pair
  obtain ⟨q, -, hq, e⟩ := hfold _ _ p
  refine ⟨f, p, q, e, hq.trans ?_⟩
  rw [h0, h1]
  exact Set.ext fun x => or_and_right.symm

/-- For `n = 0` the point and the empty bordism are different objects. -/
theorem exists_not_isEquivalentObj {D : NUpleSimplicialSpace.{0} 0} (S : SymmMonoidalStructure D)
    (h : IsDisjointUnionStructure S) : ∃ x y : D.Obj, ¬ IsEquivalentObj D x y := by
  obtain ⟨B, ⟨e⟩⟩ := h
  obtain ⟨x, y, -, -, hxy⟩ := BordGammaSanity.exists_not_isEquivalentObj_zero B
  let i : B.obj.obj (1 : ℕ) ≅ D := e.app _ ≪≫ S.underlyingIso
  refine ⟨objMap i.hom (objMap (B.incl.app (1 : ℕ)) x), objMap i.hom (objMap (B.incl.app (1 : ℕ)) y),
    fun he => hxy ?_⟩
  have := IsEquivalentObj.map i.inv he
  have hi : ∀ z, objMap i.inv (objMap i.hom z) = z := fun z =>
    congrArg (fun t => objMap t z) i.hom_inv_id
  rwa [hi, hi] at this

/-! ### Non-example -/

/-- The structure of the trivial monoid is not the disjoint union structure for `n = 0`: its
space has a single object, and there the point differs from the empty bordism. -/
theorem not_isDisjointUnionStructure_trivial :
    ¬ IsDisjointUnionStructure
      (⟨_, isSymmetricMonoidalComplete_gammaConst 0 PUnit, Iso.refl _⟩ :
        SymmMonoidalStructure (((gammaConst 0).obj (AddCommMonCat.of PUnit)).obj (1 : ℕ))) := by
  intro h
  obtain ⟨x, y, hxy⟩ := exists_not_isEquivalentObj _ h
  have : x = y := funext fun _ => rfl
  subst this
  exact hxy rfl

/-! ### Uniqueness -/

/-- Two disjoint union structures are joined by a zigzag: their `Γ`-objects map, compatibly with
the maps from the bordisms, by weak homotopy equivalences at every level to completions of one
replacement of the bordisms. -/
theorem exists_zigzag {D : NUpleSimplicialSpace.{0} n} (S : SymmMonoidalStructure C)
    (h : IsDisjointUnionStructure S) (T : SymmMonoidalStructure D)
    (h' : IsDisjointUnionStructure T) :
    ∃ (Q A A' : SegalGamma ⥤ NUpleSimplicialSpace.{0} n) (f : PBordGamma n n ⟶ S.gamma)
      (f' : PBordGamma n n ⟶ T.gamma) (j : PBordGamma n n ⟶ Q) (g : Q ⟶ A) (g' : Q ⟶ A')
      (a : S.gamma ⟶ A) (a' : T.gamma ⟶ A'),
      f ≫ a = j ≫ g ∧ f' ≫ a' = j ≫ g' ∧
        (∀ m K, IsWeakEquivalence ((a.app m).app K)) ∧
        (∀ m K, IsWeakEquivalence ((a'.app m).app K)) ∧
        ∀ m, IsCompletion (g.app m) ∧ IsCompletion (g'.app m) := by
  obtain ⟨B, ⟨e⟩⟩ := h
  obtain ⟨B', ⟨e'⟩⟩ := h'
  obtain ⟨Q, A, A', j, g, g', a, a', w, w', ha, ha', hg⟩ :=
    BordGammaSanity.exists_zigzag_isCompletion B B'
  refine ⟨Q, A, A', B.incl ≫ e.hom, B'.incl ≫ e'.hom, j, g, g', e.inv ≫ a, e'.inv ≫ a',
    by simpa using w, by simpa using w', fun m K => ?_, fun m K => ?_, hg⟩
  · exact (isWeakEquivalence_of_isIso ((e.inv.app m).app K)).comp (ha m K)
  · exact (isWeakEquivalence_of_isIso ((e'.inv.app m).app K)).comp (ha' m K)

end DisjointUnionSanity

end HigherBord
