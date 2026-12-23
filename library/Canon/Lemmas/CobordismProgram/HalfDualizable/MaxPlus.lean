import Canon.HigherCat.Gamma
import Canon.Lemmas.CobordismProgram.HalfDualizable.OrderedNerve
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Pi

/-!
# Max-plus bimodules over powers of the three-point space

The test target has as objects the finite sets, read as tensor powers of the space of three points
at distance `1` from each other, and as morphisms the bimodules with integer values: the functions
of two assignments of points that change by at most the distance moved.  Composition takes the
maximum of the sums, and morphisms are compared value by value.  A finite set with a colour at
each element is a tuple of objects, and forgetting or identifying colours adds the values, so the
tuples depend strictly functorially on the pointed set of colours.

## Main definitions

* `CobordismProgram.HalfDualizableTarget.Colouring m`: the category of tuples.
* `CobordismProgram.HalfDualizableTarget.colouringGamma`: the functor from Segal's category.
-/

open CategoryTheory Finset HigherCat

namespace CobordismProgram.HalfDualizableTarget

/-- A colouring of the natural numbers that is `0` outside a finite set: an `m`-tuple of finite
sets. -/
@[ext]
structure Colouring (m : ℕ) where
  /-- The colour, `0` outside the tuple. -/
  colour : ℕ → Fin (m + 1)
  /-- The tuple is finite. -/
  finite : {i | colour i ≠ 0}.Finite

namespace Colouring

variable {m n : ℕ} {c d e : Colouring m}

/-- The union of the sets of a tuple. -/
noncomputable def support (c : Colouring m) : Finset ℕ := c.finite.toFinset

/-- The elements of a tuple are those with a colour other than `0`. -/
theorem mem_support {i : ℕ} : i ∈ c.support ↔ c.colour i ≠ 0 := c.finite.mem_toFinset

/-- The distance of two assignments of points to the elements of colour `j`. -/
noncomputable def dist (c : Colouring m) (j : Fin (m + 1)) (a b : ℕ → Fin 3) : ℤ :=
  ∑ i ∈ c.support, if c.colour i = j ∧ a i ≠ b i then 1 else 0

/-- Assignments that agree at the elements of a colour have distance `0` there. -/
theorem dist_eq_zero {j : Fin (m + 1)} {a b : ℕ → Fin 3}
    (h : ∀ i ∈ c.support, c.colour i = j → a i = b i) : c.dist j a b = 0 :=
  sum_eq_zero fun i hi => if_neg fun h' => h'.2 (h i hi h'.1)

/-- An assignment has distance `0` from itself. -/
@[simp]
theorem dist_self (j : Fin (m + 1)) (a : ℕ → Fin 3) : c.dist j a a = 0 :=
  dist_eq_zero fun _ _ _ => rfl

/-- Nothing has colour `0`. -/
@[simp]
theorem dist_zero (a b : ℕ → Fin 3) : c.dist 0 a b = 0 :=
  dist_eq_zero fun _ hi h => (mem_support.1 hi h).elim

/-- The distance of assignments is symmetric. -/
theorem dist_comm (j : Fin (m + 1)) (a b : ℕ → Fin 3) : c.dist j a b = c.dist j b a :=
  sum_congr rfl fun i _ => by simp only [ne_comm]

/-- The triangle inequality for the distance of assignments. -/
theorem dist_triangle (j : Fin (m + 1)) (a b z : ℕ → Fin 3) :
    c.dist j a z ≤ c.dist j a b + c.dist j b z := by
  rw [dist, dist, dist, ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  split_ifs <;> grind

/-- A bimodule between two tuples: one function of two assignments for each colour, changing by
at most the distance moved. -/
@[ext]
structure Hom (c d : Colouring m) where
  /-- The values. -/
  val : Fin (m + 1) → (ℕ → Fin 3) → (ℕ → Fin 3) → ℤ
  /-- There is nothing of colour `0`. -/
  val_zero : ∀ a b, val 0 a b = 0
  /-- The values change by at most the distance. -/
  le_add_dist : ∀ j a a' b b', val j a b ≤ val j a' b' + c.dist j a a' + d.dist j b b'

namespace Hom

instance : PartialOrder (Hom c d) :=
  PartialOrder.lift Hom.val fun _ _ h => Hom.ext h

/-- Bimodules are compared value by value. -/
theorem le_def {f g : Hom c d} : f ≤ g ↔ ∀ j a b, f.val j a b ≤ g.val j a b := Iff.rfl

/-- Values at assignments that agree on the tuples are equal. -/
theorem val_congr (f : Hom c d) {j : Fin (m + 1)} {a a' b b' : ℕ → Fin 3}
    (ha : c.dist j a a' = 0) (hb : d.dist j b b' = 0) : f.val j a b = f.val j a' b' := by
  have h := f.le_add_dist j a a' b b'
  have h' := f.le_add_dist j a' a b' b
  rw [dist_comm j a', dist_comm j b'] at h'
  omega

end Hom

/-- A function of assignments that only sees a finite set has a greatest value. -/
theorem exists_max {S : Finset ℕ} {g : (ℕ → Fin 3) → ℤ}
    (hg : ∀ b b', (∀ i ∈ S, b i = b' i) → g b = g b') : ∃ b₀, ∀ b, g b ≤ g b₀ := by
  obtain ⟨x, -, hx⟩ := exists_max_image univ
    (fun x : S → Fin 3 => g fun i => if h : i ∈ S then x ⟨i, h⟩ else 0) univ_nonempty
  exact ⟨_, fun b => (hg b _ fun i hi => by simp [hi]).trans_le
    (hx (fun i => b i.1) (mem_univ _))⟩

/-- Some assignment in the middle gives the greatest sum. -/
theorem exists_middle (f : Hom c d) (g : Hom d e) (j : Fin (m + 1)) (a z : ℕ → Fin 3) :
    ∃ b, ∀ b', f.val j a b' + g.val j b' z ≤ f.val j a b + g.val j b z :=
  exists_max (S := d.support) fun b b' h => by
    have hd : d.dist j b b' = 0 := dist_eq_zero fun i hi _ => h i hi
    rw [f.val_congr (dist_self j a) hd, g.val_congr hd (dist_self j z)]

/-- The composite values: the greatest sum over the assignments in the middle. -/
noncomputable def compVal (f : Hom c d) (g : Hom d e) (j : Fin (m + 1)) (a z : ℕ → Fin 3) : ℤ :=
  f.val j a (exists_middle f g j a z).choose + g.val j (exists_middle f g j a z).choose z

/-- A composite value is a sum through some middle assignment, the greatest one. -/
theorem exists_compVal_eq (f : Hom c d) (g : Hom d e) (j : Fin (m + 1)) (a z : ℕ → Fin 3) :
    ∃ b, compVal f g j a z = f.val j a b + g.val j b z ∧
      ∀ b', f.val j a b' + g.val j b' z ≤ f.val j a b + g.val j b z :=
  ⟨_, rfl, (exists_middle f g j a z).choose_spec⟩

/-- A composite value is at least every sum through a middle assignment. -/
theorem le_compVal (f : Hom c d) (g : Hom d e) (j : Fin (m + 1)) (a b z : ℕ → Fin 3) :
    f.val j a b + g.val j b z ≤ compVal f g j a z :=
  (exists_middle f g j a z).choose_spec b

/-- A bound of all the sums bounds the composite value. -/
theorem compVal_le {f : Hom c d} {g : Hom d e} {j : Fin (m + 1)} {a z : ℕ → Fin 3} {r : ℤ}
    (h : ∀ b, f.val j a b + g.val j b z ≤ r) : compVal f g j a z ≤ r :=
  h _

noncomputable instance (m : ℕ) : SmallCategory (Colouring m) where
  Hom := Hom
  id c :=
    { val := fun j a b => -c.dist j a b
      val_zero := by simp
      le_add_dist := fun j a a' b b' => by
        have := dist_triangle (c := c) j a' a b'
        have := dist_triangle (c := c) j a b b'
        have := dist_comm (c := c) j a a'
        omega }
  comp {c d e} f g :=
    { val := compVal f g
      val_zero := fun a z => by
        obtain ⟨b, h, -⟩ := exists_compVal_eq f g 0 a z
        rw [h, f.val_zero, g.val_zero, add_zero]
      le_add_dist := fun j a a' z z' => by
        obtain ⟨b, h, -⟩ := exists_compVal_eq f g j a z
        have := le_compVal f g j a' b z'
        have := f.le_add_dist j a a' b b
        have := g.le_add_dist j b b z z'
        simp only [dist_self, add_zero] at *
        omega }
  id_comp {c d} f := Hom.ext <| funext fun j => funext fun a => funext fun z => by
    refine le_antisymm (compVal_le fun b => ?_) ?_
    · have := f.le_add_dist j b a z z
      rw [dist_self, dist_comm] at this
      dsimp only
      omega
    · refine le_trans ?_ (le_compVal _ f j a a z)
      simp
  comp_id {c d} f := Hom.ext <| funext fun j => funext fun a => funext fun z => by
    refine le_antisymm (compVal_le fun b => ?_) ?_
    · have := f.le_add_dist j a a b z
      rw [dist_self] at this
      dsimp only
      omega
    · refine le_trans ?_ (le_compVal f _ j a z z)
      simp
  assoc f g h := Hom.ext <| funext fun j => funext fun a => funext fun z => by
    refine le_antisymm (compVal_le fun y => ?_) (compVal_le fun x => ?_)
    · obtain ⟨x, e, -⟩ := exists_compVal_eq f g j a y
      refine le_trans ?_ (le_compVal f _ j a x z)
      have := le_compVal g h j x y z
      dsimp only at *
      omega
    · obtain ⟨y, e, -⟩ := exists_compVal_eq g h j x z
      refine le_trans ?_ (le_compVal _ h j a y z)
      have := le_compVal f g j a x y
      dsimp only at *
      omega

/-- The identity has the negatives of the distances as values. -/
theorem id_val (c : Colouring m) (j : Fin (m + 1)) (a b : ℕ → Fin 3) :
    (𝟙 c : c ⟶ c).val j a b = -c.dist j a b := rfl

/-- The values of a composite are the composite values. -/
theorem comp_val (f : c ⟶ d) (g : d ⟶ e) (j : Fin (m + 1)) (a z : ℕ → Fin 3) :
    (f ≫ g).val j a z = compVal f g j a z := rfl

/-- The category of `m`-tuples, ordered value by value. -/
noncomputable abbrev ordered (m : ℕ) : OrderedCat where
  α := Colouring m
  order c d := inferInstanceAs (PartialOrder (Hom c d))
  comp_le {_ _ _ _ f' _ g'} hf hg := fun j a z =>
    compVal_le fun b => (add_le_add (Hom.le_def.1 hf j a b) (Hom.le_def.1 hg j b z)).trans
      (le_compVal f' g' j a b z)

section Push

variable (φ : Fin (m + 1) → Fin (n + 1)) (hφ : φ 0 = 0)

/-- The tuple of the unions along a map of colours. -/
def push (c : Colouring m) : Colouring n where
  colour i := φ (c.colour i)
  finite := c.finite.subset fun i (hi : φ (c.colour i) ≠ 0) (h : c.colour i = 0) =>
    hi (h ▸ hφ)

/-- The elements of one new colour are those of the old colours over it. -/
theorem dist_push (c : Colouring m) {k : Fin (n + 1)} (hk : k ≠ 0) (a b : ℕ → Fin 3) :
    (c.push φ hφ).dist k a b = ∑ j ∈ univ.filter (φ · = k), c.dist j a b := by
  simp only [dist]
  rw [sum_comm]
  refine (sum_subset (fun i hi => mem_support.2 fun h => mem_support.1 hi ?_)
    (fun i _ hi => if_neg fun h => hi (mem_support.2 (h.1.symm ▸ hk)))).trans
      (sum_congr rfl fun i _ => ?_)
  · exact (congrArg φ h).trans hφ
  · rw [show (c.push φ hφ).colour i = φ (c.colour i) from rfl]
    simp only [ite_and, sum_ite_eq, mem_filter, mem_univ, true_and]

/-- The bimodule of the sums along a map of colours. -/
noncomputable def pushHom (f : c ⟶ d) : c.push φ hφ ⟶ d.push φ hφ where
  val k a b := if k = 0 then 0 else ∑ j ∈ univ.filter (φ · = k), f.val j a b
  val_zero _ _ := if_pos rfl
  le_add_dist k a a' b b' := by
    by_cases hk : k = 0
    · simp [hk]
    · simp only [if_neg hk, dist_push φ hφ _ hk, ← sum_add_distrib]
      exact sum_le_sum fun j _ => f.le_add_dist j a a' b b'

/-- The value at a new colour is the sum of those at the old colours over it. -/
theorem pushHom_val (f : c ⟶ d) {k : Fin (n + 1)} (hk : k ≠ 0) (a b : ℕ → Fin 3) :
    (pushHom φ hφ f).val k a b = ∑ j ∈ univ.filter (φ · = k), f.val j a b :=
  if_neg hk

/-- Taking unions along a map of colours, as a monotone functor. -/
noncomputable def pushFunctor : ordered m ⟶ ordered n where
  functor :=
    { obj := push φ hφ
      map := pushHom φ hφ
      map_id := fun c => Hom.ext <| funext fun k => funext fun a => funext fun b => by
        by_cases hk : k = 0
        · subst hk
          exact (Hom.val_zero _ a b).trans (Hom.val_zero _ a b).symm
        · rw [pushHom_val φ hφ _ hk, id_val, dist_push φ hφ c hk, ← sum_neg_distrib]
          rfl
      map_comp := fun {c d e} f g => Hom.ext <| funext fun k => funext fun a => funext fun z => by
        by_cases hk : k = 0
        · subst hk
          exact (Hom.val_zero _ a z).trans (Hom.val_zero _ a z).symm
        choose b hb _ using fun j => exists_compVal_eq f g j a z
        refine le_antisymm ?_ (compVal_le fun y => ?_)
        · refine le_trans ?_ (le_compVal _ _ k a (fun i => b (d.colour i) i) z)
          rw [pushHom_val φ hφ _ hk, pushHom_val φ hφ _ hk, pushHom_val φ hφ _ hk,
            ← sum_add_distrib]
          refine (sum_congr rfl fun j _ => ?_).le
          have hd : d.dist j (b j) (fun i => b (d.colour i) i) = 0 :=
            dist_eq_zero fun i _ hi => by rw [hi]
          rw [comp_val, hb, f.val_congr (dist_self j a) hd, g.val_congr hd (dist_self j z)]
        · rw [pushHom_val φ hφ _ hk, pushHom_val φ hφ _ hk, pushHom_val φ hφ _ hk,
            ← sum_add_distrib]
          exact sum_le_sum fun j _ => le_compVal f g j a y z }
  map_le {c d f g} h := fun k a b => by
    by_cases hk : k = 0
    · simp [hk, (pushHom φ hφ f).val_zero, (pushHom φ hφ g).val_zero]
    · rw [pushHom_val φ hφ _ hk, pushHom_val φ hφ _ hk]
      exact sum_le_sum fun j _ => h j a b

end Push

/-- Taking unions along the identity changes nothing. -/
theorem pushFunctor_id (m : ℕ) : pushFunctor (id : Fin (m + 1) → _) rfl = 𝟙 (ordered m) := by
  refine OrderedCat.Hom.ext (CategoryTheory.Functor.ext (fun _ => rfl) fun c d f => ?_)
  refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
  refine Hom.ext <| funext fun k => funext fun a => funext fun b => ?_
  change (pushHom (id : Fin (m + 1) → _) rfl f).val k a b = f.val k a b
  by_cases hk : k = 0
  · simp [hk, pushHom, f.val_zero]
  · simp [pushHom_val _ _ _ hk, Finset.filter_eq']

/-- Taking unions twice is taking them along the composite. -/
theorem pushFunctor_comp {p : ℕ} (φ : Fin (m + 1) → Fin (n + 1)) (hφ : φ 0 = 0)
    (ψ : Fin (n + 1) → Fin (p + 1)) (hψ : ψ 0 = 0) :
    pushFunctor (ψ ∘ φ) (by simp [hφ, hψ]) = pushFunctor φ hφ ≫ pushFunctor ψ hψ := by
  refine OrderedCat.Hom.ext (CategoryTheory.Functor.ext (fun _ => rfl) fun c d f => ?_)
  refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
  refine Hom.ext <| funext fun k => funext fun a => funext fun b => ?_
  change (pushHom (ψ ∘ φ) (by simp [hφ, hψ]) f).val k a b =
    (pushHom ψ hψ (pushHom φ hφ f)).val k a b
  by_cases hk : k = 0
  · simp [hk, pushHom]
  · have hl : ∀ l ∈ univ.filter (ψ · = k), l ≠ 0 := fun l hl h =>
      hk (((mem_filter.1 hl).2.symm.trans (congrArg ψ h)).trans hψ)
    rw [pushHom_val _ _ _ hk, pushHom_val _ _ _ hk,
      sum_congr rfl fun l hl' => pushHom_val φ hφ f (hl l hl') a b]
    refine Eq.trans (sum_congr (by ext; simp) fun _ _ => rfl) (sum_fiberwise_eq_sum_filter univ
      (univ.filter (ψ · = k)) φ fun j => f.val j a b).symm

end Colouring

/-- The functor from Segal's category: tuples, with unions along maps of colours. -/
noncomputable def colouringGamma : SegalGamma ⥤ OrderedCat where
  obj m := Colouring.ordered (m : ℕ)
  map φ := Colouring.pushFunctor φ.hom.toFun φ.hom.map_point
  map_id _ := Colouring.pushFunctor_id _
  map_comp φ ψ := Colouring.pushFunctor_comp φ.hom.toFun φ.hom.map_point ψ.hom.toFun
    ψ.hom.map_point

end CobordismProgram.HalfDualizableTarget
