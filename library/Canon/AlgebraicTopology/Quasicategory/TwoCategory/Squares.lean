import Canon.Lemmas.ComplementaryLemmas.TwoCategory.EnrichedEvaluation

/-!
# Squares in (∞,2)-categories

The Gray products `[m] ⊛ [n]` of two chains are written down as (∞,2)-categories, and the squares of
an (∞,2)-category are the functors out of them.

## Main definitions

* `ComplementaryLemmas.TwoCategory.gray`: the (∞,2)-categories `[m] ⊛ [n]`.
* `ComplementaryLemmas.TwoCategory.squares`: the bisimplicial space `Sq(S)` of an (∞,2)-category `S`.
* `ComplementaryLemmas.TwoCategory.pairSquares`: its part whose vertical 1-morphisms lie in a given class.
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory

namespace ComplementaryLemmas.TwoCategory

/-- A simplex of `[m] ⊛ [n]`: `p` composable 1-morphisms, with `q` composable 2-morphisms from each
to the next one. The objects are the places of a grid with rows `0, …, m` and columns `0, …, n`.
The 1-morphisms are the paths in the grid that go right and down. Such a path is given by the
columns in which it crosses from the rows above to the rows below, for each way to cut the rows in
two. There is one 2-morphism to every path from the paths with the same ends that go down later.

See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, Chapter 10, §3.2. -/
@[ext]
structure GraySimplex (m n p q : SimplexCategory) where
  /-- The rows of the `p + 1` objects. -/
  row : p ⟶ m
  /-- The columns of the `p + 1` objects. -/
  col : p ⟶ n
  /-- The column in which the `l`-th path crosses from the rows with `c = 0` to those with
  `c = 1`. -/
  height : Fin (q.len + 1) → (m ⟶ ⦋1⦌) → Fin (n.len + 1)
  height_mono (l : Fin (q.len + 1)) (c c' : m ⟶ ⦋1⦌) :
    (∀ x, c'.toOrderHom x ≤ c.toOrderHom x) → height l c ≤ height l c'
  height_anti (c : m ⟶ ⦋1⦌) : Antitone fun l => height l c
  col_zero_le (l : Fin (q.len + 1)) (c : m ⟶ ⦋1⦌) : col.toOrderHom 0 ≤ height l c
  le_col_last (l : Fin (q.len + 1)) (c : m ⟶ ⦋1⦌) :
    height l c ≤ col.toOrderHom (Fin.last p.len)
  height_le (l : Fin (q.len + 1)) (c : m ⟶ ⦋1⦌) (a : Fin (p.len + 1)) :
    c.toOrderHom (row.toOrderHom a) = 1 → height l c ≤ col.toOrderHom a
  le_height (l : Fin (q.len + 1)) (c : m ⟶ ⦋1⦌) (a : Fin (p.len + 1)) :
    c.toOrderHom (row.toOrderHom a) = 0 → col.toOrderHom a ≤ height l c

namespace GraySimplex

variable {m n p q m' n' p' q' : SimplexCategory}

/-- The composites of the 1-morphisms given by a map `p' ⟶ p`: the path is cut off at the first and
the last object that are left. -/
def restrict (θ : p' ⟶ p) (s : GraySimplex m n p q) : GraySimplex m n p' q where
  row := θ ≫ s.row
  col := θ ≫ s.col
  height l c := max (s.col.toOrderHom (θ.toOrderHom 0))
    (min (s.height l c) (s.col.toOrderHom (θ.toOrderHom (Fin.last p'.len))))
  height_mono l c c' h := max_le_max le_rfl (min_le_min (s.height_mono l c c' h) le_rfl)
  height_anti c _ _ h := max_le_max le_rfl (min_le_min (s.height_anti c h) le_rfl)
  col_zero_le _ _ := le_max_left _ _
  le_col_last _ _ := max_le (s.col.toOrderHom.monotone (θ.toOrderHom.monotone (Fin.zero_le _)))
    (min_le_right _ _)
  height_le l c _ h := max_le (s.col.toOrderHom.monotone (θ.toOrderHom.monotone (Fin.zero_le _)))
    ((min_le_left _ _).trans (s.height_le l c _ h))
  le_height l c _ h := le_max_of_le_right (le_min (s.le_height l c _ h)
    (s.col.toOrderHom.monotone (θ.toOrderHom.monotone (Fin.le_last _))))

/-- The composites of the 2-morphisms given by a map `q' ⟶ q`. -/
def reindex (θ : q' ⟶ q) (s : GraySimplex m n p q) : GraySimplex m n p q' where
  row := s.row
  col := s.col
  height l := s.height (θ.toOrderHom l)
  height_mono _ := s.height_mono _
  height_anti c _ _ h := s.height_anti c (θ.toOrderHom.monotone h)
  col_zero_le _ := s.col_zero_le _
  le_col_last _ := s.le_col_last _
  height_le _ := s.height_le _
  le_height _ := s.le_height _

/-- The functor `[m] ⊛ [n] ⟶ [m'] ⊛ [n']` of two monotone maps. -/
def map (α : m ⟶ m') (β : n ⟶ n') (s : GraySimplex m n p q) : GraySimplex m' n' p q where
  row := s.row ≫ α
  col := s.col ≫ β
  height l c := β.toOrderHom (s.height l (α ≫ c))
  height_mono _ _ _ h := β.toOrderHom.monotone (s.height_mono _ _ _ fun _ => h _)
  height_anti _ _ _ h := β.toOrderHom.monotone (s.height_anti _ h)
  col_zero_le _ _ := β.toOrderHom.monotone (s.col_zero_le _ _)
  le_col_last _ _ := β.toOrderHom.monotone (s.le_col_last _ _)
  height_le l c a h := β.toOrderHom.monotone (s.height_le l (α ≫ c) a h)
  le_height l c a h := β.toOrderHom.monotone (s.le_height l (α ≫ c) a h)

theorem clamp_clamp {α : Type*} [LinearOrder α] {a a' b b' h : α} (ha : a ≤ a') (hab : a' ≤ b')
    (hb : b' ≤ b) : max a' (min (max a (min h b)) b') = max a' (min h b') := by
  rcases le_total a (min h b) with h' | h'
  · rw [max_eq_right h', min_assoc, min_eq_right hb]
  · rw [max_eq_left h', min_eq_left (ha.trans hab), max_eq_left ha]
    refine (max_eq_left ?_).symm
    rcases min_le_iff.1 h' with h' | h'
    · exact (min_le_left _ _).trans (h'.trans ha)
    · exact (min_le_right _ _).trans (hb.trans (h'.trans ha))

theorem restrict_id (s : GraySimplex m n p q) : s.restrict (𝟙 p) = s :=
  GraySimplex.ext (Category.id_comp _) (Category.id_comp _) (funext fun l => funext fun c =>
    (max_eq_right (le_min (s.col_zero_le l c)
      ((s.col_zero_le l c).trans (s.le_col_last l c)))).trans (min_eq_left (s.le_col_last l c)))

theorem restrict_restrict {p'' : SimplexCategory} (θ : p' ⟶ p) (θ' : p'' ⟶ p')
    (s : GraySimplex m n p q) : (s.restrict θ).restrict θ' = s.restrict (θ' ≫ θ) :=
  GraySimplex.ext (Category.assoc _ _ _).symm (Category.assoc _ _ _).symm
    (funext fun _ => funext fun _ => clamp_clamp
      (s.col.toOrderHom.monotone (θ.toOrderHom.monotone (Fin.zero_le _)))
      (s.col.toOrderHom.monotone (θ.toOrderHom.monotone (θ'.toOrderHom.monotone (Fin.zero_le _))))
      (s.col.toOrderHom.monotone (θ.toOrderHom.monotone (Fin.le_last _))))

theorem map_id (s : GraySimplex m n p q) : s.map (𝟙 m) (𝟙 n) = s :=
  GraySimplex.ext (Category.comp_id _) (Category.comp_id _)
    (funext fun l => funext fun c => congrArg (s.height l) (Category.id_comp c))

theorem map_map {m'' n'' : SimplexCategory} (α : m ⟶ m') (β : n ⟶ n') (α' : m' ⟶ m'')
    (β' : n' ⟶ n'') (s : GraySimplex m n p q) :
    (s.map α β).map α' β' = s.map (α ≫ α') (β ≫ β') :=
  GraySimplex.ext (Category.assoc _ _ _) (Category.assoc _ _ _)
    (funext fun l => funext fun c =>
      congrArg (fun d => β'.toOrderHom (β.toOrderHom (s.height l d))) (Category.assoc α α' c).symm)

theorem map_restrict (α : m ⟶ m') (β : n ⟶ n') (θ : p' ⟶ p) (s : GraySimplex m n p q) :
    (s.restrict θ).map α β = (s.map α β).restrict θ :=
  GraySimplex.ext (Category.assoc _ _ _) (Category.assoc _ _ _)
    (funext fun _ => funext fun _ =>
      (β.toOrderHom.monotone.map_max).trans (congrArg _ β.toOrderHom.monotone.map_min))

end GraySimplex

/-- The Gray products `[m] ⊛ [n]` of two chains, functorially in `m` and `n`. The objects are pairs
`(i, j)`. For `i ≤ i'` and `j ≤ j'`, the path from `(i, j)` through `(i, j')` to `(i', j')` and the
one through `(i', j)` are different 1-morphisms, with a 2-morphism from the first to the second.

See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, Chapter 10, §3.2. -/
def gray : SimplexCategory × SimplexCategory ⥤ SimplicialObject SSet.{u} where
  obj d :=
    { obj p :=
        { obj q := ULift.{u} (GraySimplex d.1 d.2 p.unop q.unop)
          map θ := TypeCat.ofHom fun s => ⟨s.down.reindex θ.unop⟩ }
      map θ := { app q := TypeCat.ofHom fun s => ⟨s.down.restrict θ.unop⟩ }
      map_id p := by
        ext q s : 4
        exact congrArg ULift.up s.down.restrict_id
      map_comp θ θ' := by
        ext q s : 4
        exact congrArg ULift.up (s.down.restrict_restrict θ.unop θ'.unop).symm }
  map f :=
    { app p := { app q := TypeCat.ofHom fun s => ⟨s.down.map f.1 f.2⟩ }
      naturality p p' θ := by
        ext q s : 4
        exact congrArg ULift.up (s.down.map_restrict f.1 f.2 θ.unop) }
  map_id d := by
    ext p q s : 5
    exact congrArg ULift.up s.down.map_id
  map_comp f g := by
    ext p q s : 5
    exact congrArg ULift.up (s.down.map_map f.1 f.2 g.1 g.2).symm

/-- The bisimplicial space `Sq(S)` of squares in an (∞,2)-category `S`: `Sq_{m,n}(S)` is the space
of functors `[m] ⊛ [n] ⟶ S`, the core of the ∞-category of maps of simplicial objects. The first
index is the vertical one.

See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, Chapter 10, §4.1.1.
Convention: `S` is given by a Joyal–Reedy fibrant simplicial object, as every (∞,2)-category is up to equivalence: then all functors are maps of simplicial objects. For other `S` the same formula is a default. -/
noncomputable def squares :
    SimplicialObject SSet.{u} ⥤ (SimplexCategoryᵒᵖ × SimplexCategoryᵒᵖ ⥤ SSet.{u}) :=
  letI := Enriched.FunctorCategory.enrichedOrdinaryCategory (V := SSet.{u}) (C := SSet.{u})
    (J := SimplexCategoryᵒᵖ)
  (eHomFunctor SSet.{u} (SimplexCategoryᵒᵖ ⥤ SSet.{u})).flip ⋙
    (Functor.whiskeringLeft _ _ _).obj ((prodOpEquiv _).inverse ⋙ gray.op) ⋙
      (Functor.whiskeringRight _ _ _).obj SSet.coreFunctor

/-- The value of the squares of `S` on a string of 1-morphisms of `[m] ⊛ [n]`. -/
noncomputable def squareValue (S : SimplicialObject SSet.{u}) {m n p : SimplexCategory}
    (s : GraySimplex m n p ⦋0⦌) : (squares.obj S).obj (op m, op n) ⟶ S.obj (op p) :=
  (SimplicialObject.strictMaps (gray.obj (m, n)) S).isoCore.ι ≫
    Enriched.FunctorCategory.enrichedHomπ SSet.{u} (gray.obj (m, n)) S (op p) ≫
      SSet.evalAt (K := (gray.obj (m, n)).obj (op p)) _ ⟨s⟩

theorem map_squareValue (S : SimplicialObject SSet.{u}) {m n m' n' p : SimplexCategory}
    (α : m ⟶ m') (β : n ⟶ n') (s : GraySimplex m n p ⦋0⦌) :
    (squares.obj S).map (X := (op m', op n')) (Y := (op m, op n)) (α.op, β.op) ≫
      squareValue S s = squareValue S (s.map α β) := by
  let _ := Enriched.FunctorCategory.enrichedOrdinaryCategory (V := SSet.{u}) (C := SSet.{u})
    (J := SimplexCategoryᵒᵖ)
  have h := eHomWhiskerRight_π (gray.map (X := (m, n)) (Y := (m', n')) (α, β)) S (op p)
  have h' := eHomWhiskerRight_evalAt
    ((gray.map (X := (m, n)) (Y := (m', n')) (α, β)).app (op p)) (S.obj (op p)) ⟨s⟩
  exact (congrArg (fun φ => (SimplicialObject.strictMaps (gray.obj (m', n')) S).isoCore.ι ≫
      φ ≫ SSet.evalAt (K := (gray.obj (m, n)).obj (op p)) _ ⟨s⟩) h).trans
    (congrArg (fun φ => (SimplicialObject.strictMaps (gray.obj (m', n')) S).isoCore.ι ≫
      Enriched.FunctorCategory.enrichedHomπ SSet.{u} (gray.obj (m', n')) S (op p) ≫ φ) h')

/-- The squares in `S` all of whose vertical 1-morphisms lie in the class `adm`. -/
noncomputable def pairSubcomplex (S : SimplicialObject SSet.{u}) (adm : (S _⦋1⦌) _⦋0⦌ → Prop)
    (m n : SimplexCategory) : ((squares.obj S).obj (op m, op n)).Subcomplex where
  obj k := {σ | ∀ (i : ⦋0⦌ ⟶ k.unop) (s : GraySimplex m n ⦋1⦌ ⦋0⦌),
    s.col.toOrderHom 0 = s.col.toOrderHom 1 → adm ((squareValue S s).app (op ⦋0⦌)
      (((squares.obj S).obj (op m, op n)).map i.op σ))}
  map θ σ hσ i s hs := by
    simpa only [Set.mem_ofPred_eq, op_comp, Quiver.Hom.op_unop, Functor.map_comp_apply] using
      hσ (i ≫ θ.unop) s hs

/-- The bisimplicial space `SqPair(S, C)` of the squares in an (∞,2)-category `S` whose vertical
1-morphisms lie in `C`; here `adm` says which 1-morphisms of `S` lie in `C`.

See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, Chapter 10, §4.3.3. -/
noncomputable def pairSquares (S : SimplicialObject SSet.{u}) (adm : (S _⦋1⦌) _⦋0⦌ → Prop) :
    SimplexCategoryᵒᵖ × SimplexCategoryᵒᵖ ⥤ SSet.{u} where
  obj d := pairSubcomplex S adm d.1.unop d.2.unop
  map {d d'} f := SSet.Subcomplex.lift ((pairSubcomplex S adm d.1.unop d.2.unop).ι ≫
    (squares.obj S).map f) (by
      rintro k _ ⟨⟨σ, hσ⟩, rfl⟩ i s hs
      have h := hσ i (s.map f.1.unop f.2.unop) (congrArg f.2.unop.toOrderHom hs)
      rw [← map_squareValue, NatTrans.comp_app, ConcreteCategory.comp_apply] at h
      change adm ((squareValue S s).app (op ⦋0⦌)
        (((squares.obj S).obj d').map i.op (((squares.obj S).map f).app k σ)))
      rw [← NatTrans.naturality_apply]
      exact h)
  map_id d := by
    ext k σ
    exact Subtype.ext (by simp only [CategoryTheory.Functor.map_id]; rfl)
  map_comp f g := by
    ext k σ
    exact Subtype.ext (by simp only [CategoryTheory.Functor.map_comp]; rfl)

/-- Two maps `F ⟶ G` of diagrams of simplicial sets are homotopic when they are joined by finitely
many homotopies with parameter the walking equivalence. -/
def Homotopic {J : Type} [SmallCategory J] {F G : J ⥤ SSet.{u}} (f g : F ⟶ G) : Prop :=
  Relation.EqvGen (fun f g => ∃ H : F ⟶ G ⋙ ihom SSet.coherentIso.{u},
    ∀ j, H.app j ≫ SSet.evalAt (G.obj j) SSet.coherentIso.x₀ = f.app j ∧
      H.app j ≫ SSet.evalAt (G.obj j) SSet.coherentIso.x₁ = g.app j) f g

end ComplementaryLemmas.TwoCategory
