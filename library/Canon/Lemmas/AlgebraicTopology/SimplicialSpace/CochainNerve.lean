/-
The nerve of the simplicial group of 2-cochains of the simplices, a 2-fold simplicial space.
-/
import Canon.Lemmas.AlgebraicTopology.SimplicialSpace.ConstantPaths

/-!
# The nerve of the simplicial group of 2-cochains

For `a ≥ 0` let `M_a` be the group of normalised integral 2-cochains of the `a`-simplex: the
integer functions on the monotone maps `[2] → [a]` that vanish on the maps that are not
injective.  A monotone map `[a'] → [a]` pulls cochains back, so `a ↦ M_a` is a simplicial abelian
group, with `M_0 = M_1 = 0` and `M_2 = ℤ`.  Its nerve `X` is a 2-fold simplicial set: a simplex
of bidegree `(a, b)` is a chain `0 = u_0, u_1, …, u_b` of elements of `M_a`, the partial sums of
`b` composable elements of the group `M_a`.

Give the levels the discrete topology.  The slices `X_{a,•}` in the second direction are Segal
spaces, being nerves of groups.  The slice `X_{•,0}` is a point, and so is `X_{0,•}`, so that `X`
is globular.  But the slice `X_{•,1} = M_•` is not a Segal space: `M_2` has more than one element
over the one point of `M_1 ×_{M_0} M_1`.  So in a 2-fold simplicial space the Segal condition in
the first direction over the first row `X_{•,0}` does not give it over the other rows.

## Main definitions

* `CategoryTheory.NFoldSimplicialObject.CochainSimplex`: the simplices of bidegree `(a, b)`.
* `CategoryTheory.NFoldSimplicialObject.cochainNerve`: the 2-fold simplicial space `X`.
* `CategoryTheory.NFoldSimplicialObject.cochainRow`, `cochainColumn`: the slices `X_{•,c}` and
  `X_{c,•}`.

## Main statements

* `DeltaGenerated.injective_of_weakHomotopyEquivalences`: a weak homotopy equivalence from a
  space in which every path is constant is injective.
* `CategoryTheory.NFoldSimplicialObject.isSegalSpace_cochainRow_zero`,
  `isSegalSpace_cochainColumn`: the slices `X_{•,0}` and `X_{c,•}` are Segal spaces.
* `CategoryTheory.NFoldSimplicialObject.weq_degeneracy_cochainNerve`: `X` is globular.
* `CategoryTheory.NFoldSimplicialObject.not_isSegalSpace_cochainRow_one`: the slice `X_{•,1}`
  is not a Segal space.
-/

universe u

open CategoryTheory Opposite Simplicial SimplexCategory unitInterval

namespace DeltaGenerated

/-- A weak homotopy equivalence from a space in which every path is constant is injective: two
points with the same image lie in one path component of the source. -/
theorem injective_of_weakHomotopyEquivalences {A B : DeltaGenerated.{u}} (f : A ⟶ B)
    (hA : ∀ a b : A, Joined a b → a = b) (hf : weakHomotopyEquivalences f) :
    Function.Injective f.hom.hom := fun a b h =>
  hA a b (Quotient.exact (hf.1.1 (a₁ := ZerothHomotopy.mk a) (a₂ := ZerothHomotopy.mk b)
    (congrArg ZerothHomotopy.mk h)))

end DeltaGenerated

namespace CategoryTheory.NFoldSimplicialObject

/-- The simplices of bidegree `(a, b)` of the nerve of the simplicial group of 2-cochains: a
chain `u_0, …, u_b` of normalised integral 2-cochains of the `a`-simplex, functions on the
monotone maps `[2] → [a]` that vanish on the maps that are not injective, with `u_0 = 0`. -/
def CochainSimplex (a b : ℕ) : Type :=
  {u : Fin (b + 1) → (Fin 3 →o Fin (a + 1)) → ℤ //
    u 0 = 0 ∧ ∀ (i : Fin (b + 1)) (s : Fin 3 →o Fin (a + 1)), ¬ Function.Injective s → u i s = 0}

namespace CochainSimplex

variable {a b a' b' : ℕ}

/-- Two simplices of bidegree `(a, b)` with the same values are equal. -/
@[ext]
theorem ext {u v : CochainSimplex a b}
    (h : ∀ (i : Fin (b + 1)) (s : Fin 3 →o Fin (a + 1)), u.1 i s = v.1 i s) : u = v :=
  Subtype.ext (funext fun i => funext fun s => h i s)

/-- The chain of zero cochains. -/
instance : Zero (CochainSimplex a b) :=
  ⟨⟨0, rfl, fun _ _ _ => rfl⟩⟩

/-- The action of a pair of monotone maps on the simplices: the cochains are pulled back along
`φ`, and the chain along `ψ`, made to start at `0` again. -/
def pull (φ : Fin (a' + 1) →o Fin (a + 1)) (ψ : Fin (b' + 1) →o Fin (b + 1))
    (u : CochainSimplex a b) : CochainSimplex a' b' :=
  ⟨fun i s => u.1 (ψ i) (φ.comp s) - u.1 (ψ 0) (φ.comp s), funext fun _ => sub_self _,
    fun i s hs => by
      have h : ¬ Function.Injective (φ.comp s) := fun h => hs (Function.Injective.of_comp h)
      show u.1 (ψ i) (φ.comp s) - u.1 (ψ 0) (φ.comp s) = 0
      rw [u.2.2 _ _ h, u.2.2 _ _ h, sub_zero]⟩

/-- The value of `pull φ ψ u` at `i` and `s` is `u (ψ i) (φ ∘ s) - u (ψ 0) (φ ∘ s)`. -/
theorem pull_apply (φ : Fin (a' + 1) →o Fin (a + 1)) (ψ : Fin (b' + 1) →o Fin (b + 1))
    (u : CochainSimplex a b) (i : Fin (b' + 1)) (s : Fin 3 →o Fin (a' + 1)) :
    (pull φ ψ u).1 i s = u.1 (ψ i) (φ.comp s) - u.1 (ψ 0) (φ.comp s) :=
  rfl

/-- The pair of the identity maps acts on the simplices as the identity. -/
theorem pull_id (u : CochainSimplex a b) : pull OrderHom.id OrderHom.id u = u :=
  ext fun i s => by
    rw [pull_apply, show u.1 (OrderHom.id 0) (OrderHom.id.comp s) = 0 from congrFun u.2.1 s,
      sub_zero]
    rfl

/-- Pulling back along `(φ, ψ)` and then along `(φ', ψ')` is pulling back along the composites. -/
theorem pull_pull {a'' b'' : ℕ} (φ : Fin (a' + 1) →o Fin (a + 1))
    (ψ : Fin (b' + 1) →o Fin (b + 1)) (φ' : Fin (a'' + 1) →o Fin (a' + 1))
    (ψ' : Fin (b'' + 1) →o Fin (b' + 1)) (u : CochainSimplex a b) :
    pull φ' ψ' (pull φ ψ u) = pull (φ.comp φ') (ψ.comp ψ') u :=
  ext fun i s => by
    simp only [pull_apply]
    exact sub_sub_sub_cancel_right _ _ _

/-- The 2-cochains of a vertex or an edge are zero: the chains of such cochains are all equal. -/
theorem subsingleton_of_le_one (ha : a ≤ 1) : Subsingleton (CochainSimplex a b) :=
  ⟨fun u v => ext fun i s => by
    have hs : ¬ Function.Injective s := fun h => by
      have := Fintype.card_le_of_injective _ h
      simp only [Fintype.card_fin] at this
      omega
    rw [u.2.2 i s hs, v.2.2 i s hs]⟩

/-- A chain of length `0` is the zero cochain alone. -/
instance subsingleton_zero : Subsingleton (CochainSimplex a 0) :=
  ⟨fun u v => ext fun i s => by
    obtain rfl : i = 0 := Fin.fin_one_eq_zero i
    exact (congrFun u.2.1 s).trans (congrFun v.2.1 s).symm⟩

/-! ### Spines in the second direction -/

/-- A simplex is determined by its edges in the second direction: a chain of cochains starting
at `0` is determined by its successive differences. -/
theorem column_spine_injective {n : ℕ} (u v : CochainSimplex a (n + 1))
    (h : ∀ i : Fin (n + 1), pull OrderHom.id (mkOfSucc i).toOrderHom u =
      pull OrderHom.id (mkOfSucc i).toOrderHom v) : u = v := by
  refine ext fun j s => ?_
  induction j using Fin.induction with
  | zero => rw [congrFun u.2.1 s, congrFun v.2.1 s]
  | succ i ih =>
    have h1 := congrArg (fun w : CochainSimplex a 1 => w.1 1 s) (h i)
    simp only [pull_apply] at h1
    have e1 : (mkOfSucc i).toOrderHom 1 = i.succ := rfl
    have e0 : (mkOfSucc i).toOrderHom 0 = i.castSucc := rfl
    rw [e1, e0, show OrderHom.id.comp s = s from rfl, ih] at h1
    exact sub_left_injective h1

/-- The chain of the partial sums of a sequence of cochains, given as chains of length `1`. -/
def ofDifferences {n : ℕ} (e : Fin (n + 1) → CochainSimplex a 1) : CochainSimplex a (n + 1) :=
  ⟨fun j s => ∑ k ∈ Finset.range (j : ℕ), if h : k < n + 1 then (e ⟨k, h⟩).1 1 s else 0,
    funext fun _ => Finset.sum_empty, fun _ s hs => Finset.sum_eq_zero fun k _ => by
      split_ifs with h
      · exact (e ⟨k, h⟩).2.2 1 s hs
      · rfl⟩

/-- The difference of two consecutive cochains of the chain `ofDifferences e` is the cochain of the
corresponding member of `e`. -/
theorem ofDifferences_succ_sub {n : ℕ} (e : Fin (n + 1) → CochainSimplex a 1) (i : Fin (n + 1))
    (s : Fin 3 →o Fin (a + 1)) :
    (ofDifferences e).1 i.succ s - (ofDifferences e).1 i.castSucc s = (e i).1 1 s := by
  change (∑ k ∈ Finset.range (i.succ : ℕ), if h : k < n + 1 then (e ⟨k, h⟩).1 1 s else 0) -
    (∑ k ∈ Finset.range (i.castSucc : ℕ), if h : k < n + 1 then (e ⟨k, h⟩).1 1 s else 0) = _
  rw [Fin.val_succ, Fin.val_castSucc, Finset.sum_range_succ, add_sub_cancel_left,
    dif_pos i.isLt]

/-- Every chain of edges in the second direction is the spine of a simplex: the partial sums of
a sequence of cochains. -/
theorem column_spine_surjective {n : ℕ} (e : Fin (n + 1) → CochainSimplex a 1) :
    ∃ u : CochainSimplex a (n + 1), ∀ i, pull OrderHom.id (mkOfSucc i).toOrderHom u = e i := by
  refine ⟨ofDifferences e, fun i => ext fun j s => ?_⟩
  have e1 : (mkOfSucc i).toOrderHom 1 = i.succ := rfl
  have e0 : (mkOfSucc i).toOrderHom 0 = i.castSucc := rfl
  induction j using Fin.cases with
  | zero =>
    change (ofDifferences e).1 ((mkOfSucc i).toOrderHom 0) s -
      (ofDifferences e).1 ((mkOfSucc i).toOrderHom 0) s = (e i).1 0 s
    rw [sub_self, congrFun (e i).2.1 s]
    rfl
  | succ j =>
    obtain rfl : j = 0 := Fin.fin_one_eq_zero j
    change (ofDifferences e).1 ((mkOfSucc i).toOrderHom 1) s -
      (ofDifferences e).1 ((mkOfSucc i).toOrderHom 0) s = (e i).1 1 s
    rw [e1, e0, ofDifferences_succ_sub]

/-! ### Degrees without cochains -/

/-- Over a vertex the simplices in the second direction do not depend on the degree: there is
one in each degree. -/
theorem bijective_pull_zero (ψ : Fin (b' + 1) →o Fin (b + 1)) :
    Function.Bijective (pull (a := 0) (a' := 0) OrderHom.id ψ) :=
  have := subsingleton_of_le_one (a := 0) (b := b) zero_le_one
  have := subsingleton_of_le_one (a := 0) (b := b') zero_le_one
  ⟨fun _ _ _ => Subsingleton.elim _ _, fun _ => ⟨0, Subsingleton.elim _ _⟩⟩

/-- The identities act by the identity. -/
theorem bijective_pull_id :
    Function.Bijective (pull (a := a) (b := b) OrderHom.id OrderHom.id) := by
  rw [show pull (a := a) (b := b) OrderHom.id OrderHom.id = id from funext pull_id]
  exact Function.bijective_id

open Classical in
/-- The 2-cochain of the 2-simplex with the value `1` on its non-degenerate 2-simplex, as a
chain of length `1`. -/
noncomputable def fundamental : CochainSimplex 2 1 :=
  ⟨fun i s => if i = 1 then (if s = OrderHom.id then 1 else 0) else 0,
    funext fun _ => if_neg (by decide), fun i s hs => by
      have h : s ≠ OrderHom.id := fun h => hs (h ▸ Function.injective_id)
      show (if i = 1 then (if s = OrderHom.id then (1 : ℤ) else 0) else 0) = 0
      rw [if_neg h, ite_self]⟩

/-- The chain `fundamental` is not the zero chain. -/
theorem fundamental_ne_zero : fundamental ≠ 0 := fun h => by
  have h1 : fundamental.1 1 OrderHom.id = 1 := by
    show (if (1 : Fin 2) = 1 then (if (OrderHom.id : Fin 3 →o Fin 3) = OrderHom.id then (1 : ℤ)
      else 0) else 0) = 1
    rw [if_pos rfl, if_pos rfl]
  rw [h] at h1
  exact zero_ne_one h1

end CochainSimplex

/-- The 2-fold simplicial set of the chains of 2-cochains of the simplices. -/
def cochainSet : (Fin 2 → SimplexCategoryᵒᵖ) ⥤ Type where
  obj k := CochainSimplex (k 0).unop.len (k 1).unop.len
  map θ := TypeCat.ofHom (CochainSimplex.pull (θ 0).unop.toOrderHom (θ 1).unop.toOrderHom)
  map_id _ := ConcreteCategory.hom_ext _ _ fun u => CochainSimplex.pull_id u
  map_comp _ _ := ConcreteCategory.hom_ext _ _ fun u =>
    (CochainSimplex.pull_pull _ _ _ _ u).symm

/-- The nerve of the simplicial group of 2-cochains of the simplices, a 2-fold simplicial space
with discrete levels. -/
def cochainNerve : NFoldSimplicialObject 2 DeltaGenerated.{0} :=
  cochainSet ⋙ TopCat.discrete ⋙ TopCat.toDeltaGenerated

/-! ### The slices of the 2-fold simplicial space -/

/-- The horizontal slice `X_{•,c}` of the nerve of the group of 2-cochains. -/
abbrev cochainRow (c : SimplexCategoryᵒᵖ) : SimplicialObject TopCat.{0} :=
  Functor.pi' (fun j : Fin 2 => if j = 0 then 𝟭 _ else (Functor.const _).obj c) ⋙ cochainNerve ⋙
    DeltaGenerated.deltaGeneratedToTop

/-- The vertical slice `X_{c,•}` of the nerve of the group of 2-cochains. -/
abbrev cochainColumn (c : SimplexCategoryᵒᵖ) : SimplicialObject TopCat.{0} :=
  Functor.pi' (fun j : Fin 2 => if j = 1 then 𝟭 _ else (Functor.const _).obj c) ⋙ cochainNerve ⋙
    DeltaGenerated.deltaGeneratedToTop

/-- Every path in a level of the nerve of the group of 2-cochains is constant. -/
theorem eq_of_joined_cochainNerve {a b : ℕ}
    (x y : TopCat.toDeltaGenerated.obj (TopCat.discrete.obj (CochainSimplex a b)))
    (h : Joined x y) : x = y :=
  TopCat.eq_of_joined_toDeltaGenerated (T := TopCat.discrete.obj (CochainSimplex a b))
    TopCat.eq_of_joined_discrete x y h

/-- The horizontal slice `X_{•,0}` is a Segal space: all its levels are points. -/
theorem isSegalSpace_cochainRow_zero : (cochainRow (op ⦋0⦌)).IsSegalSpace :=
  SimplicialObject.isSegalSpace_of_forall_joined_eq _ eq_of_joined_cochainNerve
    eq_of_joined_cochainNerve
    (fun n u v _ => Subsingleton.elim (α := CochainSimplex (n + 1) 0) u v)
    (fun n _ _ => ⟨(0 : CochainSimplex (n + 1) 0), fun _ =>
      Subsingleton.elim (α := CochainSimplex 1 0) _ _⟩)

/-- The vertical slices `X_{c,•}` are Segal spaces: nerves of groups. -/
theorem isSegalSpace_cochainColumn (c : SimplexCategoryᵒᵖ) : (cochainColumn c).IsSegalSpace :=
  SimplicialObject.isSegalSpace_of_forall_joined_eq _ eq_of_joined_cochainNerve
    eq_of_joined_cochainNerve
    (fun _ u v h => CochainSimplex.column_spine_injective (a := c.unop.len) u v h)
    (fun _ e _ => CochainSimplex.column_spine_surjective (a := c.unop.len) e)

/-- The horizontal slice `X_{•,1}` is not a Segal space.  Its 2-simplices are the 2-cochains of
the 2-simplex, its edges and vertices are points.  So the homotopy Segal map in degree 2 sends
the two cochains `0` and `1` to the same point, and it is not injective, which a weak homotopy
equivalence between spaces without paths has to be. -/
theorem not_isSegalSpace_cochainRow_one : ¬ (cochainRow (op ⦋1⦌)).IsSegalSpace := fun h => by
  have hinj := DeltaGenerated.injective_of_weakHomotopyEquivalences _
    (TopCat.eq_of_joined_toDeltaGenerated (T := (cochainRow (op ⦋1⦌)) _⦋2⦌)
      (eq_of_joined_cochainNerve (a := 2) (b := 1))) (h 1)
  have h1 := CochainSimplex.subsingleton_of_le_one (a := 1) (b := 1) le_rfl
  have h0 := CochainSimplex.subsingleton_of_le_one (a := 0) (b := 1) zero_le_one
  refine CochainSimplex.fundamental_ne_zero (hinj (Subtype.ext (Prod.ext (funext fun i => ?_)
    (funext fun i => ContinuousMap.ext fun t => ?_))))
  · exact Subsingleton.elim (α := CochainSimplex 1 1) _ _
  · exact Subsingleton.elim (α := CochainSimplex 0 1) _ _

/-! ### The conditions of an n-fold Segal space -/

/-- A family of two functors, the identity and a constant one, gives a horizontal slice. -/
theorem pi'_comp_cochainNerve_eq_row {F : Fin 2 → SimplexCategoryᵒᵖ ⥤ SimplexCategoryᵒᵖ}
    {c : SimplexCategoryᵒᵖ} (h₀ : F 0 = 𝟭 _) (h₁ : F 1 = (Functor.const _).obj c) :
    Functor.pi' F ⋙ cochainNerve ⋙ DeltaGenerated.deltaGeneratedToTop = cochainRow c := by
  obtain rfl : F = fun j => if j = 0 then 𝟭 _ else (Functor.const _).obj c :=
    funext (Fin.forall_fin_two.2 ⟨h₀, h₁⟩)
  rfl

/-- A family of two functors, a constant one and the identity, gives a vertical slice. -/
theorem pi'_comp_cochainNerve_eq_column {F : Fin 2 → SimplexCategoryᵒᵖ ⥤ SimplexCategoryᵒᵖ}
    {c : SimplexCategoryᵒᵖ} (h₀ : F 0 = (Functor.const _).obj c) (h₁ : F 1 = 𝟭 _) :
    Functor.pi' F ⋙ cochainNerve ⋙ DeltaGenerated.deltaGeneratedToTop = cochainColumn c := by
  obtain rfl : F = fun j => if j = 1 then 𝟭 _ else (Functor.const _).obj c :=
    funext (Fin.forall_fin_two.2 ⟨h₀, h₁⟩)
  rfl

/-- The nerve of the group of 2-cochains is globular: `X_{0,•}` is essentially constant, a point
in every degree, and so is every space `X_{c,0}`. -/
theorem weq_degeneracy_cochainNerve (p : Fin 2) (k : Fin 2 → SimplexCategoryᵒᵖ) :
    ∀ l, DeltaGenerated.weakHomotopyEquivalences
      ((Functor.pi' (fun j => if j < p then (Functor.const _).obj (k j) else if j = p then
        (Functor.const _).obj (op ⦋0⦌) else Pi.eval (fun _ => SimplexCategoryᵒᵖ) j) ⋙
          cochainNerve).map (fun j => (const (l j).unop ⦋0⦌ 0).op : (fun _ => op ⦋0⦌) ⟶ l)) :=
  fun _ => DeltaGenerated.weakHomotopyEquivalences_of_bijective _ eq_of_joined_cochainNerve <|
    match p with
    | 0 => CochainSimplex.bijective_pull_zero _
    | 1 => CochainSimplex.bijective_pull_id

end CategoryTheory.NFoldSimplicialObject
