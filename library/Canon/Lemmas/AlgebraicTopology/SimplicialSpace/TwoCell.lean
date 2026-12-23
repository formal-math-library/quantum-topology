/-
The 2-fold simplicial space of the 2-category with one invertible 2-cell between two parallel
1-morphisms.
-/
import Canon.Lemmas.AlgebraicTopology.SimplicialSpace.ConstantPaths

/-!
# The 2-fold simplicial space of an invertible 2-cell

Let `C` be the 2-category with two objects `x`, `y`, two 1-morphisms `f, g : x ⟶ y` beside the
identities, and one invertible 2-cell `f ⟹ g` beside the identities.  Its 2-fold nerve `X` is a
2-fold simplicial set: a simplex of bidegree `(a, b)` is a chain of `a` composable 1-morphisms
together with `b` composable 2-cells between such chains, that is, a monotone map
`ρ : [a] → [1]` and, where `ρ` jumps from `x` to `y`, a map `τ : [b] → {f, g}`.  With discrete
levels it is a 2-fold Segal space whose slices `X_{•,c}` and `X_{0,•}` are complete, while
`X_{1,•}`, the category of 1-morphisms and 2-cells, is not: the 2-cell is invertible and not an
identity.

## Main definitions

* `CategoryTheory.NFoldSimplicialObject.TwoCellSimplex`: the simplices of bidegree `(a, b)`.
* `CategoryTheory.NFoldSimplicialObject.twoCell`: the 2-fold simplicial space `X`.
* `CategoryTheory.NFoldSimplicialObject.twoCellRow`, `twoCellColumn`: the slices `X_{•,c}` and
  `X_{c,•}`.

## Main statements

* `CategoryTheory.SimplicialObject.isInvertible_of_faces`: an edge of a simplicial space with
  an edge back and two 2-simplices composing them to degenerate edges is invertible.
* `CategoryTheory.SimplicialObject.exists_σ_eq_of_isComplete`: in a complete simplicial space
  in which every path of `X₁` is constant, every invertible edge is degenerate.
* `CategoryTheory.NFoldSimplicialObject.isSegalSpace_slice_twoCell`: every slice of `X` in one
  direction is a Segal space.
* `CategoryTheory.NFoldSimplicialObject.weq_degeneracy_twoCell`: `X` is globular.
* `CategoryTheory.NFoldSimplicialObject.isComplete_twoCellRow`, `isComplete_twoCellColumn_zero`:
  the slices `X_{•,c}` and `X_{0,•}` are complete.
* `CategoryTheory.NFoldSimplicialObject.not_isComplete_twoCellColumn_one`: the slice `X_{1,•}`
  is not complete.
-/

universe u

open CategoryTheory Opposite Simplicial SimplexCategory unitInterval

namespace CategoryTheory.SimplicialObject

variable {X : SimplicialObject TopCat.{u}}

/-- **An edge with a two-sided inverse is invertible.**  Let `f` be an edge of a simplicial
space and `g` an edge from the target of `f` to its source.  If a 2-simplex has the faces `f`,
`g` and the degenerate edge of the source of `f`, and another one the faces `g`, `f` and the
degenerate edge of the target of `f`, then `f` is invertible. -/
theorem isInvertible_of_faces {f g : X _⦋1⦌} (hg₁ : X.δ 1 g = X.δ 0 f) (hg₀ : X.δ 0 g = X.δ 1 f)
    (s s' : X _⦋2⦌) (h₂ : X.δ 2 s = f) (h₀ : X.δ 0 s = g) (h₁ : X.δ 1 s = X.σ 0 (X.δ 1 f))
    (h₂' : X.δ 2 s' = g) (h₀' : X.δ 0 s' = f) (h₁' : X.δ 1 s' = X.σ 0 (X.δ 0 f)) :
    X.IsInvertible f := by
  have d₁ : ∀ x : X _⦋0⦌, X.δ 1 (X.σ 0 x) = x := fun x => by
    have := ConcreteCategory.congr_hom (X.δ_comp_σ_succ (n := 0) (i := 0)) x
    rwa [ConcreteCategory.comp_apply, ConcreteCategory.id_apply] at this
  have ha : X.IsClassOf f (ZerothHomotopy.mk (ContinuousMap.toHomotopyPullback
      ((X.δ 1).hom.prodMk (X.δ 0).hom) (ContinuousMap.const PUnit (X.δ 1 f, X.δ 0 f))
      ⟨(f, PUnit.unit), rfl⟩)) := ⟨rfl, rfl⟩
  have hb : X.IsClassOf g (ZerothHomotopy.mk (ContinuousMap.toHomotopyPullback
      ((X.δ 1).hom.prodMk (X.δ 0).hom) (ContinuousMap.const PUnit (X.δ 0 f, X.δ 1 f))
      ⟨(g, PUnit.unit), Prod.ext hg₁ hg₀⟩)) := ⟨Prod.ext hg₁ hg₀, rfl⟩
  have hx : ∀ x : X _⦋0⦌, X.IsClassOf (X.σ 0 x) (ZerothHomotopy.mk
      (ContinuousMap.toHomotopyPullback ((X.δ 1).hom.prodMk (X.δ 0).hom)
        (ContinuousMap.const PUnit (x, x))
        ⟨(X.σ 0 x, PUnit.unit), Prod.ext (d₁ x) (X.δ_zero_σ_zero x)⟩)) :=
    fun x => ⟨Prod.ext (d₁ x) (X.δ_zero_σ_zero x), rfl⟩
  exact ⟨X.δ 1 f, X.δ 0 f, _, _, _, _, ha, hx _, hx _,
    X.composes_of_faces s (by rw [h₂]; exact ha) (by rw [h₀]; exact hb) (by rw [h₁]; exact hx _),
    X.composes_of_faces s' (by rw [h₂']; exact hb) (by rw [h₀']; exact ha)
      (by rw [h₁']; exact hx _)⟩

/-- **Invertible edges of a complete space without paths.**  Let `X` be a complete simplicial
space such that every path of `X₁` is constant.  Then every invertible edge of `X` is
degenerate: the map `s₀` onto the space of invertible edges is surjective on path components,
and these are points. -/
theorem exists_σ_eq_of_isComplete (h₁ : ∀ a b : X _⦋1⦌, Joined a b → a = b) (hX : X.IsComplete)
    {f : X _⦋1⦌} (hf : X.IsInvertible f) : ∃ x : X _⦋0⦌, X.σ 0 x = f := by
  obtain ⟨h, hw⟩ := hX
  obtain ⟨c, hc⟩ := hw.1.2 (.mk ⟨f, hf⟩)
  induction c with | mk a => ?_
  have key : ∀ a b : TopCat.toDeltaGenerated.obj (TopCat.of X.invertibles), Joined a b → a = b :=
    TopCat.eq_of_joined_toDeltaGenerated fun a b hab =>
      Subtype.ext (h₁ _ _ (hab.map continuous_subtype_val))
  exact ⟨a, congrArg Subtype.val (key _ _ (Quotient.exact hc))⟩

end CategoryTheory.SimplicialObject

namespace CategoryTheory.NFoldSimplicialObject

/-- A monotone map `[a] → [1]` is constant as soon as its two ends agree. -/
theorem eq_of_zero_eq_last {a : ℕ} (ρ : Fin (a + 1) →o Fin 2) (h : ρ 0 = ρ (Fin.last a))
    (i : Fin (a + 1)) : ρ i = ρ 0 :=
  le_antisymm (h ▸ ρ.monotone (Fin.le_last i)) (ρ.monotone (Fin.zero_le i))

/-- The simplices of bidegree `(a, b)` of the 2-category `C`: a monotone map `ρ : [a] → [1]`,
the chain of objects, and a map `τ : [b] → Bool`, the chain of 1-morphisms `x ⟶ y` at the place
where `ρ` jumps; `τ` is `false` if `ρ` does not jump. -/
def TwoCellSimplex (a b : ℕ) : Type :=
  {z : (Fin (a + 1) →o Fin 2) × (Fin (b + 1) → Bool) //
    z.1 0 = z.1 (Fin.last a) → z.2 = fun _ => false}

namespace TwoCellSimplex

variable {a b a' b' : ℕ}

/-- Two simplices of bidegree `(a, b)` are equal when their monotone maps `ρ` agree and their maps
`τ` agree. -/
@[ext]
theorem ext {z z' : TwoCellSimplex a b} (h₁ : z.1.1 = z'.1.1) (h₂ : z.1.2 = z'.1.2) : z = z' :=
  Subtype.ext (Prod.ext h₁ h₂)

/-- The action of a pair of monotone maps on the simplices. -/
def pull (φ : Fin (a' + 1) →o Fin (a + 1)) (ψ : Fin (b' + 1) →o Fin (b + 1))
    (z : TwoCellSimplex a b) : TwoCellSimplex a' b' :=
  ⟨(z.1.1.comp φ, if (z.1.1.comp φ) 0 = (z.1.1.comp φ) (Fin.last a') then fun _ => false
    else z.1.2 ∘ ψ), fun h => if_pos h⟩

/-- The map `τ` of the pulled-back simplex `pull φ ψ z` is either the map `τ` of `z` composed with
`ψ` or constantly `false`. -/
theorem pull_snd (φ : Fin (a' + 1) →o Fin (a + 1)) (ψ : Fin (b' + 1) →o Fin (b + 1))
    (z : TwoCellSimplex a b) :
    (pull φ ψ z).1.2 = z.1.2 ∘ ψ ∨ (pull φ ψ z).1.2 = fun _ => false := by
  by_cases h : (z.1.1.comp φ) 0 = (z.1.1.comp φ) (Fin.last a')
  · exact Or.inr (if_pos h)
  · exact Or.inl (if_neg h)

/-- If the map `ρ` of `z` composed with `φ` jumps, the map `τ` of `pull φ ψ z` is the map `τ` of `z`
composed with `ψ`. -/
theorem pull_snd_of_ne (φ : Fin (a' + 1) →o Fin (a + 1)) (ψ : Fin (b' + 1) →o Fin (b + 1))
    (z : TwoCellSimplex a b) (h : z.1.1 (φ 0) ≠ z.1.1 (φ (Fin.last a'))) :
    (pull φ ψ z).1.2 = z.1.2 ∘ ψ :=
  if_neg h

/-- If the map `ρ` of `z` composed with `φ` does not jump, the map `τ` of `pull φ ψ z` is constantly
`false`. -/
theorem pull_snd_of_eq (φ : Fin (a' + 1) →o Fin (a + 1)) (ψ : Fin (b' + 1) →o Fin (b + 1))
    (z : TwoCellSimplex a b) (h : z.1.1 (φ 0) = z.1.1 (φ (Fin.last a'))) :
    (pull φ ψ z).1.2 = fun _ => false :=
  if_pos h

/-- Along the identity of the first coordinate the second component is composed with `ψ`. -/
theorem pull_id_snd (ψ : Fin (b' + 1) →o Fin (b + 1)) (z : TwoCellSimplex a b) :
    (pull OrderHom.id ψ z).1.2 = z.1.2 ∘ ψ := by
  by_cases h : z.1.1 0 = z.1.1 (Fin.last a)
  · rw [pull_snd_of_eq _ _ _ h, z.2 h]
    rfl
  · exact pull_snd_of_ne _ _ _ h

/-- Pulling a simplex back along the two identity maps gives the same simplex. -/
theorem pull_id (z : TwoCellSimplex a b) : pull OrderHom.id OrderHom.id z = z :=
  ext rfl (pull_id_snd _ z)

/-- Pulling a simplex back twice is pulling it back along the composites of the monotone maps. -/
theorem pull_pull {a'' b'' : ℕ} (φ : Fin (a' + 1) →o Fin (a + 1))
    (ψ : Fin (b' + 1) →o Fin (b + 1)) (φ' : Fin (a'' + 1) →o Fin (a' + 1))
    (ψ' : Fin (b'' + 1) →o Fin (b' + 1)) (z : TwoCellSimplex a b) :
    pull φ' ψ' (pull φ ψ z) = pull (φ.comp φ') (ψ.comp ψ') z := by
  refine ext rfl ?_
  by_cases h : z.1.1 (φ (φ' 0)) = z.1.1 (φ (φ' (Fin.last a'')))
  · rw [pull_snd_of_eq _ _ _ (show (pull φ ψ z).1.1 (φ' 0) = (pull φ ψ z).1.1 (φ' (Fin.last a''))
      from h), pull_snd_of_eq (φ.comp φ') (ψ.comp ψ') z h]
  · have h' : z.1.1 (φ 0) ≠ z.1.1 (φ (Fin.last a')) := fun h0 =>
      h ((eq_of_zero_eq_last (z.1.1.comp φ) h0 _).trans
        (eq_of_zero_eq_last (z.1.1.comp φ) h0 _).symm)
    rw [pull_snd_of_ne _ _ _ (show (pull φ ψ z).1.1 (φ' 0) ≠ (pull φ ψ z).1.1 (φ' (Fin.last a''))
      from h), pull_snd_of_ne φ ψ z h', pull_snd_of_ne (φ.comp φ') (ψ.comp ψ') z h]
    rfl

end TwoCellSimplex

/-- The 2-fold simplicial set of the 2-category `C`. -/
def twoCellSet : (Fin 2 → SimplexCategoryᵒᵖ) ⥤ Type where
  obj k := TwoCellSimplex (k 0).unop.len (k 1).unop.len
  map θ := TypeCat.ofHom (TwoCellSimplex.pull (θ 0).unop.toOrderHom (θ 1).unop.toOrderHom)
  map_id _ := ConcreteCategory.hom_ext _ _ fun z => TwoCellSimplex.pull_id z
  map_comp _ _ := ConcreteCategory.hom_ext _ _ fun z =>
    (TwoCellSimplex.pull_pull _ _ _ _ z).symm

/-- The 2-fold simplicial space of the 2-category `C`, with discrete levels. -/
def twoCell : NFoldSimplicialObject 2 DeltaGenerated.{0} :=
  twoCellSet ⋙ TopCat.discrete ⋙ TopCat.toDeltaGenerated

/-! ### Jumps of a monotone map to `[1]` -/

/-- A monotone map `[a + 1] → [1]` whose two ends differ jumps somewhere. -/
theorem exists_jump {a : ℕ} (ρ : Fin (a + 2) →o Fin 2) (h : ρ 0 ≠ ρ (Fin.last (a + 1))) :
    ∃ i : Fin (a + 1), ρ i.castSucc ≠ ρ i.succ := by
  by_contra hne
  have hc : ∀ j : Fin (a + 2), ρ j = ρ 0 := fun j => by
    induction j using Fin.induction with
    | zero => rfl
    | succ i ih => exact (not_not.1 fun hi => hne ⟨i, hi⟩).symm.trans ih
  exact h (hc _).symm

/-- A monotone map `[a + 1] → [1]` jumps at most once. -/
theorem jump_unique {a : ℕ} (ρ : Fin (a + 2) →o Fin 2) {i j : Fin (a + 1)}
    (hi : ρ i.castSucc ≠ ρ i.succ) (hj : ρ j.castSucc ≠ ρ j.succ) : i = j := by
  have key : ∀ {i j : Fin (a + 1)}, ρ i.castSucc ≠ ρ i.succ → ρ j.castSucc ≠ ρ j.succ →
      ¬ i < j := fun {i j} hi hj hij => by
    have h1 : ρ i.succ ≤ ρ j.castSucc := ρ.monotone (by
      rw [Fin.le_def]
      simpa using Nat.succ_le_of_lt hij)
    have h2 : ρ i.castSucc ≤ ρ i.succ := ρ.monotone (Fin.castSucc_lt_succ (i := i)).le
    have h3 : ρ j.castSucc ≤ ρ j.succ := ρ.monotone (Fin.castSucc_lt_succ (i := j)).le
    generalize ρ i.castSucc = x at hi h2
    generalize ρ i.succ = y at hi h1 h2
    generalize ρ j.castSucc = z at hj h1 h3
    generalize ρ j.succ = w at hj h3
    revert x y z w
    decide
  rcases lt_trichotomy i j with h | h | h
  · exact absurd h (key hi hj)
  · exact h
  · exact absurd h (key hj hi)

namespace TwoCellSimplex

variable {b : ℕ}

/-! ### Spines in the first direction -/

/-- A simplex is determined by its edges in the first direction. -/
theorem row_spine_injective {n : ℕ} (s t : TwoCellSimplex (n + 1) b)
    (h : ∀ i : Fin (n + 1), pull (mkOfSucc i).toOrderHom OrderHom.id s =
      pull (mkOfSucc i).toOrderHom OrderHom.id t) : s = t := by
  have h1 : s.1.1 = t.1.1 :=
    OrderHom.ext_of_chain (congrArg (fun z : TwoCellSimplex 1 b => z.1.1 0) (h 0))
      (fun i => congrArg (fun z : TwoCellSimplex 1 b => z.1.1 1) (h i))
  refine ext h1 ?_
  by_cases hc : s.1.1 0 = s.1.1 (Fin.last (n + 1))
  · exact (s.2 hc).trans (t.2 (h1 ▸ hc)).symm
  · obtain ⟨i, hi⟩ := exists_jump _ hc
    have h2 := congrArg (fun z : TwoCellSimplex 1 b => z.1.2) (h i)
    have h3 : (pull (mkOfSucc i).toOrderHom OrderHom.id s).1.2 = s.1.2 ∘ OrderHom.id :=
      pull_snd_of_ne _ _ _ hi
    have h4 : (pull (mkOfSucc i).toOrderHom OrderHom.id t).1.2 = t.1.2 ∘ OrderHom.id :=
      pull_snd_of_ne _ _ _ (h1 ▸ hi)
    exact h3.symm.trans (h2.trans h4)

/-- Every chain of edges in the first direction is the spine of a simplex. -/
theorem row_spine_surjective {n : ℕ} (e : Fin (n + 1) → TwoCellSimplex 1 b)
    (h : ∀ i : Fin n, pull (SimplexCategory.δ 0).toOrderHom OrderHom.id (e i.castSucc) =
      pull (SimplexCategory.δ 1).toOrderHom OrderHom.id (e i.succ)) :
    ∃ s : TwoCellSimplex (n + 1) b, ∀ i, pull (mkOfSucc i).toOrderHom OrderHom.id s = e i := by
  obtain ⟨F, hF⟩ := OrderHom.exists_chain (P := Fin 2) (fun i => (e i).1.1)
    (fun i => congrArg (fun z : TwoCellSimplex 0 b => z.1.1 0) (h i))
  have hfst : ∀ i : Fin (n + 1), F.comp (mkOfSucc i).toOrderHom = (e i).1.1 := fun i =>
    OrderHom.ext _ _ (funext fun j => by
      fin_cases j
      exacts [(hF i).1, (hF i).2])
  have hflat : ∀ i : Fin (n + 1), F i.castSucc = F i.succ → (e i).1.2 = fun _ => false :=
    fun i hi => (e i).2 (((hF i).1.symm.trans hi).trans (hF i).2)
  by_cases hc : F 0 = F (Fin.last (n + 1))
  · refine ⟨⟨(F, fun _ => false), fun _ => rfl⟩, fun i => ext (hfst i) ?_⟩
    have hi : F i.castSucc = F i.succ :=
      (eq_of_zero_eq_last F hc _).trans (eq_of_zero_eq_last F hc _).symm
    rw [hflat i hi]
    rcases pull_snd (mkOfSucc i).toOrderHom OrderHom.id
      (⟨(F, fun _ => false), fun _ => rfl⟩ : TwoCellSimplex (n + 1) b) with h' | h'
    · exact h'
    · exact h'
  · obtain ⟨i₀, hi₀⟩ := exists_jump F hc
    refine ⟨⟨(F, (e i₀).1.2), fun h' => absurd h' hc⟩, fun i => ext (hfst i) ?_⟩
    by_cases hi : F i.castSucc = F i.succ
    · rw [hflat i hi]
      exact pull_snd_of_eq _ _ _ hi
    · obtain rfl := jump_unique F hi hi₀
      exact pull_snd_of_ne _ _ _ hi

/-! ### Spines in the second direction -/

variable {a : ℕ}

/-- A simplex is determined by its edges in the second direction. -/
theorem column_spine_injective {n : ℕ} (s t : TwoCellSimplex a (n + 1))
    (h : ∀ i : Fin (n + 1), pull OrderHom.id (mkOfSucc i).toOrderHom s =
      pull OrderHom.id (mkOfSucc i).toOrderHom t) : s = t := by
  refine ext (congrArg (fun z : TwoCellSimplex a 1 => z.1.1) (h 0)) (funext fun j => ?_)
  have h2 : ∀ i : Fin (n + 1), s.1.2 ∘ (mkOfSucc i).toOrderHom = t.1.2 ∘ (mkOfSucc i).toOrderHom :=
    fun i => by
      rw [← pull_id_snd, ← pull_id_snd, h i]
  induction j using Fin.cases with
  | zero => exact congrFun (h2 0) 0
  | succ i => exact congrFun (h2 i) 1

/-- Every chain of edges in the second direction is the spine of a simplex. -/
theorem column_spine_surjective {n : ℕ} (e : Fin (n + 1) → TwoCellSimplex a 1)
    (h : ∀ i : Fin n, pull OrderHom.id (SimplexCategory.δ 0).toOrderHom (e i.castSucc) =
      pull OrderHom.id (SimplexCategory.δ 1).toOrderHom (e i.succ)) :
    ∃ s : TwoCellSimplex a (n + 1), ∀ i, pull OrderHom.id (mkOfSucc i).toOrderHom s = e i := by
  have h1 : ∀ i : Fin (n + 1), (e i).1.1 = (e 0).1.1 := fun i => by
    induction i using Fin.induction with
    | zero => rfl
    | succ i ih => exact (congrArg (fun z : TwoCellSimplex a 0 => z.1.1) (h i)).symm.trans ih
  have h2 : ∀ i : Fin n, (e i.castSucc).1.2 1 = (e i.succ).1.2 0 := fun i => by
    have := congrArg (fun z : TwoCellSimplex a 0 => z.1.2 0) (h i)
    simp only [pull_id_snd] at this
    exact this
  refine ⟨⟨((e 0).1.1, Fin.cases ((e 0).1.2 0) fun i => (e i).1.2 1), fun hc => ?_⟩,
    fun i => ext (h1 i).symm ?_⟩
  · have hf : ∀ i : Fin (n + 1), (e i).1.2 = fun _ => false := fun i => (e i).2 (h1 i ▸ hc)
    funext j
    induction j using Fin.cases with
    | zero => exact congrFun (hf 0) 0
    | succ i => exact congrFun (hf i) 1
  · refine (pull_id_snd _ _).trans (funext fun j => ?_)
    fin_cases j
    · induction i using Fin.cases with
      | zero => rfl
      | succ i => exact h2 i
    · rfl

/-! ### Degenerate edges -/

/-- In the first direction, an edge with an edge back is degenerate: no 1-morphism of `C` but
the identities has an inverse. -/
theorem row_degenerate_of_reverse (f g : TwoCellSimplex 1 b)
    (h₁ : pull (SimplexCategory.δ 1).toOrderHom OrderHom.id g =
      pull (SimplexCategory.δ 0).toOrderHom OrderHom.id f)
    (h₀ : pull (SimplexCategory.δ 0).toOrderHom OrderHom.id g =
      pull (SimplexCategory.δ 1).toOrderHom OrderHom.id f) :
    ∃ x : TwoCellSimplex 0 b, pull (SimplexCategory.σ 0).toOrderHom OrderHom.id x = f := by
  have e₁ : g.1.1 0 = f.1.1 1 := congrArg (fun z : TwoCellSimplex 0 b => z.1.1 0) h₁
  have e₀ : g.1.1 1 = f.1.1 0 := congrArg (fun z : TwoCellSimplex 0 b => z.1.1 0) h₀
  have hf : f.1.1 0 = f.1.1 1 :=
    le_antisymm (f.1.1.monotone (by decide)) (e₁ ▸ e₀ ▸ g.1.1.monotone (by decide))
  refine ⟨⟨(OrderHom.const (Fin 1) (f.1.1 0), fun _ => false), fun _ => rfl⟩, ext ?_ ?_⟩
  · refine OrderHom.ext _ _ (funext fun j => ?_)
    fin_cases j
    exacts [rfl, hf]
  · rw [f.2 hf]
    rcases pull_snd (SimplexCategory.σ 0).toOrderHom OrderHom.id
      (⟨(OrderHom.const (Fin 1) (f.1.1 0), fun _ => false), fun _ => rfl⟩ :
        TwoCellSimplex 0 b) with h | h
    · exact h
    · exact h

/-- Over a single object, every edge in the second direction is degenerate. -/
theorem column_degenerate (f : TwoCellSimplex 0 1) :
    ∃ x : TwoCellSimplex 0 0, pull OrderHom.id (SimplexCategory.σ 0).toOrderHom x = f :=
  ⟨⟨(f.1.1, fun _ => false), fun _ => rfl⟩, ext rfl ((pull_id_snd _ _).trans (f.2 rfl).symm)⟩

/-- Over a single object, the simplices in the second direction do not depend on the degree. -/
theorem bijective_pull_zero {b' : ℕ} (ψ : Fin (b' + 1) →o Fin (b + 1)) :
    Function.Bijective (pull (a := 0) (a' := 0) OrderHom.id ψ) := by
  refine ⟨fun z z' h => ext (congrArg (fun w : TwoCellSimplex 0 b' => w.1.1) h)
    ((z.2 rfl).trans (z'.2 rfl).symm), fun w => ⟨⟨(w.1.1, fun _ => false), fun _ => rfl⟩,
      ext rfl ((pull_id_snd _ _).trans (w.2 rfl).symm)⟩⟩

/-- The identities act by the identity. -/
theorem bijective_pull_id :
    Function.Bijective (pull (a := a) (b := b) OrderHom.id OrderHom.id) := by
  rw [show pull (a := a) (b := b) OrderHom.id OrderHom.id = id from funext pull_id]
  exact Function.bijective_id

/-- The 2-cell of `C` from `f` to `g`, an edge in the second direction over the edge `x ⟶ y`. -/
def flip : TwoCellSimplex 1 1 :=
  ⟨(OrderHom.id, ![false, true]), fun h => absurd h (by decide)⟩

/-- The 2-cell of `C` from `f` to `g` is not an identity. -/
theorem pull_σ_ne_flip (x : TwoCellSimplex 1 0) :
    pull OrderHom.id (SimplexCategory.σ 0).toOrderHom x ≠ flip := fun h => by
  have h2 := (pull_id_snd (SimplexCategory.σ 0).toOrderHom x).symm.trans
    (congrArg (fun z : TwoCellSimplex 1 1 => z.1.2) h)
  exact absurd ((congrFun h2 0).symm.trans (congrFun h2 1)) (by decide)

end TwoCellSimplex

/-! ### The slices of the 2-fold simplicial space -/

/-- The horizontal slice `X_{•,c}` of the 2-fold simplicial space of `C`. -/
abbrev twoCellRow (c : SimplexCategoryᵒᵖ) : SimplicialObject TopCat.{0} :=
  Functor.pi' (fun j : Fin 2 => if j = 0 then 𝟭 _ else (Functor.const _).obj c) ⋙ twoCell ⋙
    DeltaGenerated.deltaGeneratedToTop

/-- The vertical slice `X_{c,•}` of the 2-fold simplicial space of `C`. -/
abbrev twoCellColumn (c : SimplexCategoryᵒᵖ) : SimplicialObject TopCat.{0} :=
  Functor.pi' (fun j : Fin 2 => if j = 1 then 𝟭 _ else (Functor.const _).obj c) ⋙ twoCell ⋙
    DeltaGenerated.deltaGeneratedToTop

/-- Every path in a level of the 2-fold simplicial space of `C` is constant. -/
theorem eq_of_joined_twoCell {a b : ℕ}
    (x y : TopCat.toDeltaGenerated.obj (TopCat.discrete.obj (TwoCellSimplex a b)))
    (h : Joined x y) : x = y :=
  TopCat.eq_of_joined_toDeltaGenerated (T := TopCat.discrete.obj (TwoCellSimplex a b))
    TopCat.eq_of_joined_discrete x y h

/-- The horizontal slices `X_{•,c}` are Segal spaces. -/
theorem isSegalSpace_twoCellRow (c : SimplexCategoryᵒᵖ) : (twoCellRow c).IsSegalSpace :=
  SimplicialObject.isSegalSpace_of_forall_joined_eq _ eq_of_joined_twoCell eq_of_joined_twoCell
    (fun _ s t h => TwoCellSimplex.row_spine_injective (b := c.unop.len) s t h)
    (fun _ e h => TwoCellSimplex.row_spine_surjective (b := c.unop.len) e h)

/-- The vertical slices `X_{c,•}` are Segal spaces. -/
theorem isSegalSpace_twoCellColumn (c : SimplexCategoryᵒᵖ) : (twoCellColumn c).IsSegalSpace :=
  SimplicialObject.isSegalSpace_of_forall_joined_eq _ eq_of_joined_twoCell eq_of_joined_twoCell
    (fun _ s t h => TwoCellSimplex.column_spine_injective (a := c.unop.len) s t h)
    (fun _ e h => TwoCellSimplex.column_spine_surjective (a := c.unop.len) e h)


/-- The horizontal slices `X_{•,c}` are complete: an invertible edge has an edge back, and no
1-morphism of `C` but the identities has one. -/
theorem isComplete_twoCellRow (c : SimplexCategoryᵒᵖ) : (twoCellRow c).IsComplete :=
  SimplicialObject.isComplete_of_forall_joined_eq eq_of_joined_twoCell fun f hf => by
    obtain ⟨g, h₁, h₀⟩ := SimplicialObject.exists_reverse_of_isInvertible eq_of_joined_twoCell hf
    exact TwoCellSimplex.row_degenerate_of_reverse (b := c.unop.len) f g h₁ h₀

/-- The vertical slice `X_{0,•}` over the objects is complete: all its edges are degenerate. -/
theorem isComplete_twoCellColumn_zero : (twoCellColumn (op ⦋0⦌)).IsComplete :=
  SimplicialObject.isComplete_of_forall_joined_eq eq_of_joined_twoCell fun f _ =>
    TwoCellSimplex.column_degenerate f

/-- The 2-cell of `C` from `f` to `g` is invertible in the vertical slice `X_{1,•}`. -/
theorem isInvertible_flip : (twoCellColumn (op ⦋1⦌)).IsInvertible TwoCellSimplex.flip := by
  let g : TwoCellSimplex 1 1 := ⟨(OrderHom.id, ![true, false]), fun h => absurd h (by decide)⟩
  let s : TwoCellSimplex 1 2 :=
    ⟨(OrderHom.id, ![false, true, false]), fun h => absurd h (by decide)⟩
  let s' : TwoCellSimplex 1 2 :=
    ⟨(OrderHom.id, ![true, false, true]), fun h => absurd h (by decide)⟩
  refine SimplicialObject.isInvertible_of_faces (X := twoCellColumn (op ⦋1⦌)) (g := g) ?_ ?_ s s'
    ?_ ?_ ?_ ?_ ?_ ?_
  all_goals exact TwoCellSimplex.ext rfl (funext fun j => by fin_cases j <;> rfl)

/-- The vertical slice `X_{1,•}` over the edges is not complete: the 2-cell of `C` is invertible
and not an identity. -/
theorem not_isComplete_twoCellColumn_one : ¬ (twoCellColumn (op ⦋1⦌)).IsComplete := fun h => by
  obtain ⟨x, hx⟩ := SimplicialObject.exists_σ_eq_of_isComplete eq_of_joined_twoCell h
    isInvertible_flip
  exact TwoCellSimplex.pull_σ_ne_flip x hx

/-! ### The conditions of an n-fold Segal space -/

/-- A family of two functors, the identity and a constant one, gives a horizontal slice. -/
theorem pi'_comp_twoCell_eq_row {F : Fin 2 → SimplexCategoryᵒᵖ ⥤ SimplexCategoryᵒᵖ}
    {c : SimplexCategoryᵒᵖ} (h₀ : F 0 = 𝟭 _) (h₁ : F 1 = (Functor.const _).obj c) :
    Functor.pi' F ⋙ twoCell ⋙ DeltaGenerated.deltaGeneratedToTop = twoCellRow c := by
  obtain rfl : F = fun j => if j = 0 then 𝟭 _ else (Functor.const _).obj c :=
    funext (Fin.forall_fin_two.2 ⟨h₀, h₁⟩)
  rfl

/-- A family of two functors, a constant one and the identity, gives a vertical slice. -/
theorem pi'_comp_twoCell_eq_column {F : Fin 2 → SimplexCategoryᵒᵖ ⥤ SimplexCategoryᵒᵖ}
    {c : SimplexCategoryᵒᵖ} (h₀ : F 0 = (Functor.const _).obj c) (h₁ : F 1 = 𝟭 _) :
    Functor.pi' F ⋙ twoCell ⋙ DeltaGenerated.deltaGeneratedToTop = twoCellColumn c := by
  obtain rfl : F = fun j => if j = 1 then 𝟭 _ else (Functor.const _).obj c :=
    funext (Fin.forall_fin_two.2 ⟨h₀, h₁⟩)
  rfl

/-- The 2-fold simplicial space of `C` is a Segal space in each direction. -/
theorem isSegalSpace_slice_twoCell (p : Fin 2) (k : Fin 2 → SimplexCategoryᵒᵖ) :
    SimplicialObject.IsSegalSpace
      (Functor.pi' (fun j => if j = p then 𝟭 _ else (Functor.const _).obj (k j)) ⋙ twoCell ⋙
        DeltaGenerated.deltaGeneratedToTop) :=
  match p with
  | 0 => by
    rw [pi'_comp_twoCell_eq_row (c := k 1) (by rfl) (by rfl)]
    exact isSegalSpace_twoCellRow (k 1)
  | 1 => by
    rw [pi'_comp_twoCell_eq_column (c := k 0) (by rfl) (by rfl)]
    exact isSegalSpace_twoCellColumn (k 0)

/-- The 2-fold simplicial space of `C` is globular: `X_{0,•}` is essentially constant, the
space of 1-morphisms between objects being discrete, and so is every space `X_{c,0}`. -/
theorem weq_degeneracy_twoCell (p : Fin 2) (k : Fin 2 → SimplexCategoryᵒᵖ) :
    ∀ l, DeltaGenerated.weakHomotopyEquivalences
      ((Functor.pi' (fun j => if j < p then (Functor.const _).obj (k j) else if j = p then
        (Functor.const _).obj (op ⦋0⦌) else Pi.eval (fun _ => SimplexCategoryᵒᵖ) j) ⋙
          twoCell).map (fun j => (const (l j).unop ⦋0⦌ 0).op : (fun _ => op ⦋0⦌) ⟶ l)) :=
  fun _ => DeltaGenerated.weakHomotopyEquivalences_of_bijective _ eq_of_joined_twoCell <|
    match p with
    | 0 => TwoCellSimplex.bijective_pull_zero _
    | 1 => TwoCellSimplex.bijective_pull_id

end CategoryTheory.NFoldSimplicialObject
