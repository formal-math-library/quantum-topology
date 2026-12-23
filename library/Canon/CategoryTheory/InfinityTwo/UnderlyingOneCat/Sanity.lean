import Canon.CategoryTheory.InfinityTwo.Basic.Sanity
import Canon.CategoryTheory.InfinityTwo.UnderlyingOneCat

/-!
# Tests for the underlying `(∞,1)`-category

The functor comes with maps `S^(1-Cat) → S` which are monomorphisms in every level and natural in
`S`, and through which every map from a simplicial object of Kan complexes factors exactly once:
this is the universal property of the right adjoint of the inclusion of `(∞,1)`-categories. On a
simplicial object of Kan complexes it changes nothing, and for an `(∞,2)`-category it keeps the
space of objects, the core of the underlying `(∞,1)`-category.

For the 2-category with one object given by a partially ordered monoid `M`
(`HigherCat.monoidChainNerve M`) the value is the monoid: every level is discrete, with one
vertex for each string of elements, and the middle face of the level `2` multiplies. For the
natural numbers under multiplication the 2-morphism `1 ≤ 2` is lost.
-/

namespace CategoryTheory.SimplicialObject.Sanity

universe u

open Simplicial Opposite HigherCat

/-- In every level there is an inclusion into the level of `S`, natural in the level and in `S`,
whose image consists of the simplices all of whose edges are invertible. -/
theorem exists_inclusion :
    ∃ ε : ∀ E : SimplicialObject SSet.{u}, underlyingOneCatFunctor.obj E ⟶ E,
      (∀ (E E' : SimplicialObject SSet.{u}) (f : E ⟶ E'),
        underlyingOneCatFunctor.map f ≫ ε E' = ε E ≫ f) ∧
      ∀ (E : SimplicialObject SSet.{u}) (n : SimplexCategoryᵒᵖ), Mono ((ε E).app n) ∧
        ∀ (U : SimplexCategoryᵒᵖ) (σ : (E.obj n).obj U),
          (∃ τ, ((ε E).app n).app U τ = σ) ↔
            ∀ f : ⦋1⦌ ⟶ U.unop, (E.obj n).IsInvertibleEdge ((E.obj n).map f.op σ) := by
  obtain ⟨ε, hε, h⟩ := SSet.Sanity.exists_rightAdjoint_universal_property.{u}
  exact ⟨ε, hε, fun E n => ⟨(h E).2.1 n, (h E).1 n⟩⟩

/-- The universal property of the right adjoint: a map to `S` from a simplicial object of Kan
complexes factors exactly once through `S^(1-Cat) → S`. -/
theorem exists_universal_property (E : SimplicialObject SSet.{u}) :
    ∃ ε : underlyingOneCatFunctor.obj E ⟶ E,
      ∀ K : SimplicialObject SSet.{u}, (∀ n, (K.obj n).KanComplex) →
        ∀ g : K ⟶ E, ∃! h : K ⟶ underlyingOneCatFunctor.obj E, h ≫ ε = g := by
  obtain ⟨ε, -, h⟩ := SSet.Sanity.exists_rightAdjoint_universal_property.{u}
  exact ⟨ε E, (h E).2.2⟩

/-- On a simplicial object of Kan complexes, an `(∞,1)`-category, nothing changes. -/
theorem exists_iso_of_kanComplex (K : SimplicialObject SSet.{u})
    (hK : ∀ n, (K.obj n).KanComplex) : Nonempty (underlyingOneCatFunctor.obj K ≅ K) := by
  have h : ∀ n, (K.obj n).isoCore = ⊤ := fun n => by
    ext U σ
    simp only [Subfunctor.top_obj, Set.top_eq_univ, Set.mem_univ, iff_true]
    intro f
    have := hK n
    exact ⟨trivial, SSet.isInvertibleEdge_of_kanComplex _ _⟩
  have : ∀ n, IsIso ((K.obj n).isoCore).ι := fun n =>
    ⟨SSet.Subcomplex.lift (𝟙 (K.obj n)) (by rw [h n]; exact le_top),
      (cancel_mono ((K.obj n).isoCore).ι).1 rfl, rfl⟩
  exact ⟨NatIso.ofComponents (fun n => @asIso _ _ _ _ ((K.obj n).isoCore).ι (this n)) fun _ => rfl⟩

/-- The space of objects of an `(∞,2)`-category is that of its underlying `(∞,1)`-category, and
it is the core `S_Spc`. -/
theorem nonempty_objects_iso (E : SimplicialObject SSet.{u}) (hE : E.IsInfinityTwoCategory) :
    Nonempty ((underlyingOneCatFunctor.obj E) _⦋0⦌ ≅ E _⦋0⦌) := by
  have := hE.kanComplex_zero
  have h : (E _⦋0⦌).isoCore = ⊤ := by
    ext U σ
    simp only [Subfunctor.top_obj, Set.top_eq_univ, Set.mem_univ, iff_true]
    exact fun f => ⟨trivial, SSet.isInvertibleEdge_of_kanComplex _ _⟩
  have : IsIso (E _⦋0⦌).isoCore.ι :=
    ⟨SSet.Subcomplex.lift (𝟙 (E _⦋0⦌)) (by rw [h]; exact le_top),
      (cancel_mono (E _⦋0⦌).isoCore.ι).1 rfl, rfl⟩
  exact ⟨@asIso _ _ _ _ (E _⦋0⦌).isoCore.ι this⟩

/-! ### The 2-category of a partially ordered monoid -/

variable {M : Type u} [Monoid M] [PartialOrder M]

/-- An invertible edge of a level is a loop. -/
theorem δ_eq_of_isInvertibleEdge (n : ℕ) (τ : ((monoidChainNerve M) _⦋n⦌) _⦋1⦌)
    (h : ((monoidChainNerve M) _⦋n⦌).IsInvertibleEdge τ) :
    ((monoidChainNerve M) _⦋n⦌).δ 1 τ = ((monoidChainNerve M) _⦋n⦌).δ 0 τ :=
  let : PartialOrder (MonoidChain M n) :=
    { MonoidChain.instPreorder M n with
      le_antisymm := fun _ _ h h' =>
        Subtype.ext (funext fun i => funext fun j => le_antisymm (h i j) (h' i j)) }
  @SSet.Sanity.δ_eq_of_isInvertibleEdge_nerve (MonoidChain M n) this τ h

/-- The levels are discrete: every edge is a loop, and a simplex is determined by its first
vertex. -/
theorem discrete_monoidChainNerve (n : ℕ) :
    (∀ e : ((underlyingOneCatFunctor.obj (monoidChainNerve M)) _⦋n⦌) _⦋1⦌,
      ((underlyingOneCatFunctor.obj (monoidChainNerve M)) _⦋n⦌).δ 1 e =
        ((underlyingOneCatFunctor.obj (monoidChainNerve M)) _⦋n⦌).δ 0 e) ∧
    ∀ k : ℕ, Function.Injective fun τ :
        ((underlyingOneCatFunctor.obj (monoidChainNerve M)) _⦋n⦌) _⦋k⦌ =>
      ((underlyingOneCatFunctor.obj (monoidChainNerve M)) _⦋n⦌).map
        (SimplexCategory.const ⦋0⦌ ⦋k⦌ 0).op τ := by
  refine ⟨fun e => Subtype.ext ?_, fun k τ τ' h => Subtype.ext ?_⟩
  · have he := (e.2 (𝟙 _)).2
    rw [op_id, Functor.map_id_apply] at he
    exact δ_eq_of_isInvertibleEdge n e.1 he
  · have key : ∀ (σ : ((underlyingOneCatFunctor.obj (monoidChainNerve M)) _⦋n⦌) _⦋k⦌) i,
        σ.1.obj i = σ.1.obj 0 := fun σ i => by
      have hi := (σ.2 (SimplexCategory.mkOfLe 0 i (Fin.zero_le i))).2
      exact (congrArg (fun t => t.obj 0)
        (δ_eq_of_isInvertibleEdge n _ hi)).symm
    have h0 : τ.1.obj 0 = τ'.1.obj 0 := monoidChainNerve.vertex_injective
      (((monoidChainNerve.map_const τ.1 0).symm.trans (congrArg Subtype.val h)).trans
        (monoidChainNerve.map_const τ'.1 0))
    exact nerve.ext_of_isThin (funext fun i => (key τ i).trans (h0.trans (key τ' i).symm))

/-- The vertices of the level `n` are the strings of `n` elements, and the middle face of the
level `2` sends the string of `a` and `b` to the string of `a * b`, while the two outer faces send
it to those of `b` and of `a`. -/
theorem exists_vertices_monoidChainNerve :
    ∃ v : ∀ n, MonoidChain M n ≃ ((underlyingOneCatFunctor.obj (monoidChainNerve M)) _⦋n⦌) _⦋0⦌,
      ∀ (m : MonoidChain M 2) (i : Fin 3),
        ((underlyingOneCatFunctor.obj (monoidChainNerve M)).δ i).app (op ⦋0⦌) (v 2 m) =
          v 1 (MonoidChain.face i m) := by
  refine ⟨fun n => Equiv.ofBijective
    (fun c => ⟨monoidChainNerve.vertex c, (SSet.Sanity.mem_isoSubcomplex_zero_iff _ _ _).2 trivial⟩)
    ⟨fun c c' h => monoidChainNerve.vertex_injective (congrArg Subtype.val h), fun v => ?_⟩,
    fun m i => Subtype.ext (monoidChainNerve.δ_vertex i m)⟩
  obtain ⟨c, hc⟩ := monoidChainNerve.exists_vertex_eq v.1
  exact ⟨c, Subtype.ext hc⟩

/-- For the natural numbers under multiplication the 2-morphism `1 ≤ 2` is lost: no edge of the
level `1` has different ends, although the `(∞,2)`-category has such an edge. -/
theorem exists_lost_two_morphism :
    (monoidChainNerve ℕ).IsInfinityTwoCategory ∧
      (∃ e : ((monoidChainNerve ℕ) _⦋1⦌) _⦋1⦌,
        ((monoidChainNerve ℕ) _⦋1⦌).δ 1 e ≠ ((monoidChainNerve ℕ) _⦋1⦌).δ 0 e) ∧
      ∀ e : ((underlyingOneCatFunctor.obj (monoidChainNerve ℕ)) _⦋1⦌) _⦋1⦌,
        ((underlyingOneCatFunctor.obj (monoidChainNerve ℕ)) _⦋1⦌).δ 1 e =
          ((underlyingOneCatFunctor.obj (monoidChainNerve ℕ)) _⦋1⦌).δ 0 e := by
  refine ⟨SSet.Sanity.isInfinityTwoCategory_monoidChainNerve_nat.1, ?_,
    (discrete_monoidChainNerve 1).1⟩
  have h : MonoidChain.ofList [1] 1 ≤ MonoidChain.ofList [2] 1 := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [MonoidChain.ofList_apply]
  refine ⟨(nerve.edgeMk (homOfLE h)).edge, fun he => ?_⟩
  replace he := ((nerve.edgeMk (homOfLE h)).src_eq.symm.trans he).trans
    (nerve.edgeMk (homOfLE h)).tgt_eq
  have := congrArg (fun c : MonoidChain ℕ 1 => c.1 0 1) (nerveEquiv.symm.injective he)
  simp [MonoidChain.ofList_one_entry] at this

end CategoryTheory.SimplicialObject.Sanity
