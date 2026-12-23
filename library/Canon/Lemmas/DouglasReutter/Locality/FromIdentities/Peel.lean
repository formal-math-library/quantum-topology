/-
Sums over labellings, one simplex at a time.
-/
import Canon.Lemmas.DouglasReutter.Locality.Sum
import Canon.Lemmas.DouglasReutter.Moves.Basic

/-!
# Peeling the labellings of a local move

The sum over the labellings of a set of simplices, listed so that faces come first, is an
iterated sum: over the representatives of each edge and of each triangle with their weights and
over a basis for each tetrahedron.  The representatives of a complete choice on one edge or
triangle form complete families in the sense of the identities of the moves.

* `DouglasReutter.Locality.Choice.IsComplete.objFamily`,
  `DouglasReutter.Locality.Choice.IsComplete.homFamily`: the families.
* `DouglasReutter.Locality.complexSum_insert_edge` and its companions for the other dimensions.
* `DouglasReutter.Locality.weight_quint`: the weight of a 4-simplex on listed vertices.
* `DouglasReutter.Locality.exists_edge_label` and its companions: labels with weight not zero.
-/

namespace DouglasReutter.Locality

open CategoryTheory Bicategory SemistrictMonoidal

universe w' w v u

variable {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B]
  [∀ a b : B, Preadditive (a ⟶ b)] {M : SemistrictMonoidal B} {ω : Palette M}
  {k : Type w'} [Field k] [∀ a b : B, Linear k (a ⟶ b)] [IsAlgClosed k]
  (h : M.IsPrefusion k) {P : M.PlanarPivotal} (S : Pivotal P)
  {V : Type*} [LinearOrder V]

section Families

variable {R : Choice ω V} (hR : R.IsComplete)

/-- The objects of an edge, counted. -/
noncomputable def Choice.objEquiv (R : Choice ω V) (e : Finset V) :
    Fin (Nat.card (R.obj e)) ≃ R.obj e :=
  have := (ω.finite_obj.subset (R.obj_subset e)).to_subtype
  (Finite.equivFin _).symm

/-- The 1-morphisms of a triangle with given objects, counted. -/
noncomputable def Choice.homEquiv (R : Choice ω V) (t : Finset V) (A X Y : B) :
    Fin (Nat.card (R.hom t A X Y)) ≃ R.hom t A X Y :=
  have := ((ω.finite_hom A X Y).subset (R.hom_subset t A X Y)).to_subtype
  (Finite.equivFin _).symm

include hR

/-- The representatives on an edge as a complete family. -/
noncomputable def Choice.IsComplete.objFamily {e : Finset V} (he : e.card = 2) :
    Moves.ObjectFamily B where
  card := Nat.card (R.obj e)
  obj i := (R.objEquiv e i).1
  isSimple i := ω.isSimple_of_mem (R.obj_subset e (R.objEquiv e i).2)
  eq_of_equivalence i j hij := (R.objEquiv e).injective <| Subtype.ext <|
    (hR.1 e he _ (ω.isSimple_of_mem (R.obj_subset e (R.objEquiv e i).2))).unique
      ⟨(R.objEquiv e i).2, ⟨Bicategory.Equivalence.id _⟩⟩ ⟨(R.objEquiv e j).2, hij⟩
  exists_equivalence A hA := by
    obtain ⟨X, ⟨hX, hAX⟩, -⟩ := hR.1 e he A hA
    exact ⟨(R.objEquiv e).symm ⟨X, hX⟩, by rwa [Equiv.apply_symm_apply]⟩

/-- The representatives on a triangle with given objects on its edges as a complete family. -/
noncomputable def Choice.IsComplete.homFamily {x y z : V} (hxy : x < y) (hyz : y < z)
    {A X Y : B} (hA : A ∈ R.obj {x, y}) (hX : X ∈ R.obj {y, z}) (hY : Y ∈ R.obj {x, z}) :
    Moves.HomFamily (M.tensorObj A X) Y where
  card := Nat.card (R.hom {x, y, z} A X Y)
  hom i := (R.homEquiv _ A X Y i).1
  simple i := ω.simple_of_mem (R.hom_subset _ _ _ _ (R.homEquiv _ A X Y i).2)
  eq_of_iso i j hij := (R.homEquiv _ A X Y).injective <| Subtype.ext <|
    (hR.2 x y z hxy hyz A hA X hX Y hY _
      (ω.simple_of_mem (R.hom_subset _ _ _ _ (R.homEquiv _ A X Y i).2))).unique
      ⟨(R.homEquiv _ A X Y i).2, ⟨Iso.refl _⟩⟩ ⟨(R.homEquiv _ A X Y j).2, hij⟩
  exists_iso f hf := by
    obtain ⟨g, ⟨hg, hfg⟩, -⟩ := hR.2 x y z hxy hyz A hA X hX Y hY f hf
    exact ⟨(R.homEquiv _ A X Y).symm ⟨g, hg⟩, by rwa [Equiv.apply_symm_apply]⟩

omit [IsAlgClosed k] in
/-- An object of the family is one of the edge. -/
theorem Choice.IsComplete.objFamily_mem {e : Finset V} (he : e.card = 2)
    (i : Fin (hR.objFamily he).card) : (hR.objFamily he).obj i ∈ R.obj e :=
  (R.objEquiv e i).2

/-- A member of the family as a 1-morphism of the palette. -/
noncomputable def Choice.IsComplete.homLabel {x y z : V} (hxy : x < y) (hyz : y < z)
    {A X Y : B} (hA : A ∈ R.obj {x, y}) (hX : X ∈ R.obj {y, z}) (hY : Y ∈ R.obj {x, z})
    (i : Fin (hR.homFamily hxy hyz hA hX hY).card) : ω.hom A X Y :=
  ⟨(hR.homFamily hxy hyz hA hX hY).hom i, R.hom_subset _ _ _ _ (R.homEquiv _ A X Y i).2⟩

end Families

/-- The label of an edge by an object of the choice. -/
abbrev Label.ofObj (R : Choice ω V) {e : Finset V} {A : B} (hA : A ∈ R.obj e) : Label ω k :=
  .inl ⟨A, R.obj_subset e hA⟩

section Weights

variable (R : Choice ω V) (σ : Finset V → ℤˣ) (f : Finset V → Label ω k)

/-- The listing of three vertices. -/
theorem orderEmbOfFin_triple {x y z : V} (hxy : x < y) (hyz : y < z)
    (hc : ({x, y, z} : Finset V).card = 3) :
    (({x, y, z} : Finset V).orderEmbOfFin hc : Fin 3 → V) = ![x, y, z] :=
  (Finset.orderEmbOfFin_unique hc (by intro i; fin_cases i <;> simp)
    (by simp [Fin.strictMono_iff_lt_succ, Fin.forall_fin_succ, hxy, hyz])).symm

/-- The weight of a triangle `x < y < z`. -/
theorem weight_triple {x y z : V} (hxy : x < y) (hyz : y < z) :
    weight h S R σ f {x, y, z} =
      triWeight h S (R.hom {x, y, z}) (f {x, y}) (f {y, z}) (f {x, z}) (f {x, y, z}) := by
  have hc : ({x, y, z} : Finset V).card = 3 := by
    simp [hxy.ne, hyz.ne, (hxy.trans hyz).ne]
  rw [weight, if_neg (by omega), if_neg (by omega), dif_pos hc]
  simp only [orderEmbOfFin_triple hxy hyz hc]
  rfl

/-- The listing of four vertices. -/
theorem orderEmbOfFin_quad {x y z u : V} (hxy : x < y) (hyz : y < z) (hzu : z < u)
    (hc : ({x, y, z, u} : Finset V).card = 4) :
    (({x, y, z, u} : Finset V).orderEmbOfFin hc : Fin 4 → V) = ![x, y, z, u] :=
  (Finset.orderEmbOfFin_unique hc (by intro i; fin_cases i <;> simp)
    (by simp [Fin.strictMono_iff_lt_succ, Fin.forall_fin_succ, hxy, hyz, hzu])).symm

/-- The weight of a tetrahedron `x < y < z < u`. -/
theorem weight_quad {x y z u : V} (hxy : x < y) (hyz : y < z) (hzu : z < u) :
    weight h S R σ f {x, y, z, u} =
      tetWeight (f {y, z, u}) (f {x, z, u}) (f {x, y, u}) (f {x, y, z}) (f {x, y, z, u}) := by
  have := hxy.trans hyz
  have := hyz.trans hzu
  have := hxy.trans (hyz.trans hzu)
  have hc : ({x, y, z, u} : Finset V).card = 4 := by simp [ne_of_lt, *]
  rw [weight, if_neg (by omega), if_neg (by omega), dif_neg (by omega), dif_pos hc]
  simp only [orderEmbOfFin_quad hxy hyz hzu hc]
  congr 1 <;> refine congrArg f ?_ <;> ext a <;>
    simp only [Matrix.cons_val, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton] <;>
    grind

/-- The weight of a 4-simplex `x < y < z < u < v`. -/
theorem weight_quint {x y z u v : V} (hxy : x < y) (hyz : y < z) (hzu : z < u) (huv : u < v) :
    weight h S R σ f {x, y, z, u, v} = pentWeight h S (decide (σ {x, y, z, u, v} = 1))
      ![f {y, z, u, v}, f {x, z, u, v}, f {x, y, u, v}, f {x, y, z, v}, f {x, y, z, u}] := by
  have := hxy.trans hyz
  have := hyz.trans hzu
  have := hzu.trans huv
  have := hxy.trans (hyz.trans hzu)
  have := hyz.trans (hzu.trans huv)
  have := hxy.trans (hyz.trans (hzu.trans huv))
  have hc : ({x, y, z, u, v} : Finset V).card = 5 := by simp [ne_of_lt, *]
  rw [weight, if_neg (by omega), if_neg (by omega), dif_neg (by omega), dif_neg (by omega),
    dif_pos hc]
  have hv : (({x, y, z, u, v} : Finset V).orderEmbOfFin hc : Fin 5 → V) = ![x, y, z, u, v] :=
    (Finset.orderEmbOfFin_unique hc (by intro i; fin_cases i <;> simp)
      (by simp [Fin.strictMono_iff_lt_succ, Fin.forall_fin_succ, hxy, hyz, hzu, huv])).symm
  refine congrArg (pentWeight h S _) (funext fun i => ?_)
  rw [hv]
  fin_cases i <;> refine congrArg f ?_ <;> ext a <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton] <;>
    grind

/-- An edge with weight not zero carries an object of the choice. -/
theorem exists_edge_label {e : Finset V} (he : e.card = 2) (hw : weight h S R σ f e ≠ 0) :
    ∃ (A : B) (hA : A ∈ R.obj e), f e = Label.ofObj R hA := by
  classical
  rw [weight, if_neg (by omega), if_pos he] at hw
  cases hl : f e with
  | inl a =>
    rw [hl, edgeWeight] at hw
    exact ⟨a.1, (ite_ne_right_iff.1 hw).1, rfl⟩
  | inr l => simp [hl, edgeWeight] at hw

/-- A triangle with weight not zero carries a 1-morphism between the objects of its edges. -/
theorem exists_tri_label {x y z : V} (hxy : x < y) (hyz : y < z) {A X Y : B}
    {hA : A ∈ R.obj {x, y}} {hX : X ∈ R.obj {y, z}} {hY : Y ∈ R.obj {x, z}}
    (ha : f {x, y} = Label.ofObj R hA) (hb : f {y, z} = Label.ofObj R hX)
    (hc : f {x, z} = Label.ofObj R hY) (hw : weight h S R σ f {x, y, z} ≠ 0) :
    ∃ g : ω.hom A X Y, f {x, y, z} = Label.ofTri g := by
  classical
  rw [weight_triple h S R σ f hxy hyz, ha, hb, hc] at hw
  cases hl : f {x, y, z} with
  | inl a => simp [hl, triWeight] at hw
  | inr l =>
    cases l with
    | inr l => simp [hl, triWeight] at hw
    | inl l =>
      obtain ⟨A', X', Y', g⟩ := l
      rw [hl, triWeight] at hw
      obtain ⟨rfl, rfl, rfl, -⟩ := (ite_ne_right_iff.1 hw).1
      exact ⟨g, rfl⟩

omit [IsAlgClosed k] in
/-- Labels of triangles are equal only if all their parts are. -/
theorem ofTri_eq {A X Y A' X' Y' : B} {g : ω.hom A X Y} {g' : ω.hom A' X' Y'}
    (he : (Label.ofTri g : Label ω k) = Label.ofTri g') :
    A = A' ∧ X = X' ∧ Y = Y' ∧ HEq g g' := by
  have h' := Sum.inl_injective (Sum.inr_injective he)
  cases h'
  exact ⟨rfl, rfl, rfl, HEq.rfl⟩

/-- A tetrahedron with weight not zero carries the state of its triangles with an index. -/
theorem exists_tet_label {x y z u : V} (hxy : x < y) (hyz : y < z) (hzu : z < u)
    {o₀₁ o₁₂ o₂₃ o₀₂ o₁₃ o₀₃ : B} {t₁₂₃ : ω.hom o₁₂ o₂₃ o₁₃} {t₀₂₃ : ω.hom o₀₂ o₂₃ o₀₃}
    {t₀₁₃ : ω.hom o₀₁ o₁₃ o₀₃} {t₀₁₂ : ω.hom o₀₁ o₁₂ o₀₂}
    (h₀ : f {y, z, u} = Label.ofTri t₁₂₃) (h₁ : f {x, z, u} = Label.ofTri t₀₂₃)
    (h₂ : f {x, y, u} = Label.ofTri t₀₁₃) (h₃ : f {x, y, z} = Label.ofTri t₀₁₂)
    (hw : weight h S R σ f {x, y, z, u} ≠ 0) :
    ∃ i, f {x, y, z, u} =
      Label.ofTet ⟨o₀₁, o₁₂, o₂₃, o₀₂, o₁₃, o₀₃, t₀₁₂, t₀₂₃, t₁₂₃, t₀₁₃⟩ i := by
  classical
  rw [weight_quad h S R σ f hxy hyz hzu, h₀, h₁, h₂, h₃] at hw
  cases hl : f {x, y, z, u} with
  | inl a => simp [hl, tetWeight] at hw
  | inr l =>
    cases l with
    | inl l => simp [hl, tetWeight] at hw
    | inr l =>
      obtain ⟨⟨a₀₁, a₁₂, a₂₃, a₀₂, a₁₃, a₀₃, g₀₁₂, g₀₂₃, g₁₂₃, g₀₁₃⟩, i⟩ := l
      rw [hl, tetWeight] at hw
      obtain ⟨e₀, e₁, e₂, e₃⟩ := (ite_ne_right_iff.1 hw).1
      obtain ⟨rfl, rfl, rfl, e₀⟩ := ofTri_eq e₀
      obtain ⟨rfl, -, rfl, e₁⟩ := ofTri_eq e₁
      obtain ⟨rfl, -, -, e₂⟩ := ofTri_eq e₂
      obtain ⟨-, -, -, e₃⟩ := ofTri_eq e₃
      cases e₀; cases e₁; cases e₂; cases e₃
      exact ⟨i, rfl⟩

end Weights

section Peel

variable {R : Choice ω V} {σ : Finset V → ℤˣ} {D : Finset (Finset V)} {f : Finset V → Label ω k}

/-- The sum over no simplices is one. -/
theorem complexSum_empty : complexSum h S R σ ∅ f = 1 := by
  rw [complexSum, labelled, Finset.filter_empty, sumOver_empty, Finset.prod_empty]

/-- A labelled simplex whose other faces are outside is summed first. -/
theorem complexSum_insert {s : Finset V} (hs : 2 ≤ s.card) (hs' : s.card ≤ 4)
    (hD : ∀ t ∈ D, ¬t ⊆ s) :
    complexSum h S R σ (insert s D) f = ∑ᶠ l : Label ω k,
      weight h S R σ (Function.update f s l) s *
        complexSum h S R σ D (Function.update f s l) := by
  classical
  have hnot : s ∉ D := fun hm => hD s hm subset_rfl
  have hu : insert s D = {s} ∪ D := Finset.insert_eq s D
  rw [hu, complexSum_union h S R (Finset.disjoint_singleton_left.2 hnot) (fun a ha t ht hm => by
    rw [Finset.mem_singleton] at ha; subst ha; exact hD t hm ht)]
  simp only [Finset.prod_singleton]
  rw [labelled, Finset.filter_singleton, if_pos ⟨hs, hs'⟩, sumOver]
  have : Unique ({s} : Finset (Finset V)) :=
    ⟨⟨⟨s, Finset.mem_singleton_self s⟩⟩, fun a => Subtype.ext (Finset.mem_singleton.1 a.2)⟩
  refine finsum_eq_of_bijective (Equiv.funUnique ({s} : Finset (Finset V)) (Label ω k))
    (Equiv.bijective _) fun g => ?_
  have hg : (fun a => if ha : a ∈ ({s} : Finset (Finset V)) then g ⟨a, ha⟩ else f a) =
      Function.update f s (Equiv.funUnique ({s} : Finset (Finset V)) (Label ω k) g) := by
    funext a
    by_cases ha : a = s
    · subst ha
      rw [dif_pos (Finset.mem_singleton_self _), Function.update_self]
      exact congrArg g (Subsingleton.elim _ _)
    · rw [dif_neg (mt Finset.mem_singleton.1 ha), Function.update_of_ne ha]
  rw [hg]

/-- A simplex without a label contributes its weight. -/
theorem complexSum_insert_unlabelled {s : Finset V} (hs : s.card < 2 ∨ 4 < s.card)
    (hD : ∀ t ∈ D, ¬t ⊆ s) :
    complexSum h S R σ (insert s D) f = weight h S R σ f s * complexSum h S R σ D f := by
  classical
  have hnot : s ∉ D := fun hm => hD s hm subset_rfl
  rw [Finset.insert_eq, complexSum_union h S R (Finset.disjoint_singleton_left.2 hnot)
    (fun a ha t ht hm => by rw [Finset.mem_singleton] at ha; subst ha; exact hD t hm ht), labelled,
    Finset.filter_singleton, if_neg (by omega), sumOver_empty, Finset.prod_singleton]

/-- A vertex contributes the inverse of the global dimension. -/
theorem complexSum_insert_vertex (x : V) (hD : ∀ t ∈ D, ¬t ⊆ {x}) :
    complexSum h S R σ (insert {x} D) f =
      (Bicategory.dim B k)⁻¹ * complexSum h S R σ D f := by
  rw [complexSum_insert_unlabelled h S (Or.inl (by simp)) hD, weight,
    if_pos (Finset.card_singleton x)]
  rfl

/-- The objects of an edge are summed with their weights. -/
theorem complexSum_insert_edge (hR : R.IsComplete) {e : Finset V} (he : e.card = 2)
    (hD : ∀ t ∈ D, ¬t ⊆ e) :
    complexSum h S R σ (insert e D) f = ∑ i : Fin (hR.objFamily he).card,
      (h.simpleDim S ⟨(hR.objFamily he).obj i, (hR.objFamily he).isSimple i⟩)⁻¹ *
        complexSum h S R σ D
          (Function.update f e (Label.ofObj R (hR.objFamily_mem he i))) := by
  classical
  have := finite_label (ω := ω) (k := k)
  rw [complexSum_insert h S he.ge (by omega) hD, ← finsum_eq_sum_of_fintype]
  let ι : Fin (hR.objFamily he).card → Label ω k := fun i =>
    Label.ofObj R (hR.objFamily_mem he i)
  have hι : Function.Injective ι := fun i j hij => by
    refine (R.objEquiv e).injective (Subtype.ext ?_)
    simp only [ι, Label.ofObj, Sum.inl.injEq, Subtype.mk.injEq] at hij
    exact hij
  rw [← finsum_mem_univ, ← finsum_mem_inter_support,
    Set.inter_comm, show (Function.support fun l =>
      weight h S R σ (Function.update f e l) e *
        complexSum h S R σ D (Function.update f e l)) ∩ Set.univ =
      Set.range ι ∩ (Function.support fun l =>
      weight h S R σ (Function.update f e l) e *
        complexSum h S R σ D (Function.update f e l)) from ?_,
    finsum_mem_inter_support, finsum_mem_range hι]
  · refine finsum_congr fun i => ?_
    rw [weight, if_neg (by omega), if_pos he, Function.update_self, edgeWeight]
    exact congrArg (· * _) (if_pos (hR.objFamily_mem he i))
  · ext l
    simp only [Set.inter_univ, Set.mem_inter_iff, Function.mem_support]
    refine ⟨fun hl => ⟨?_, hl⟩, And.right⟩
    obtain ⟨A, hA, hfA⟩ := exists_edge_label h S R σ _ he (left_ne_zero_of_mul hl)
    rw [Function.update_self] at hfA
    subst hfA
    refine ⟨(R.objEquiv e).symm ⟨A, hA⟩, congrArg Sum.inl (Subtype.ext ?_)⟩
    have e' := congrArg Subtype.val ((R.objEquiv e).apply_symm_apply ⟨A, hA⟩)
    exact e'

/-- The 1-morphisms of a triangle are summed with their weights. -/
theorem complexSum_insert_tri (hR : R.IsComplete) {x y z : V} (hxy : x < y) (hyz : y < z)
    {A X Y : B} {hA : A ∈ R.obj {x, y}} {hX : X ∈ R.obj {y, z}} {hY : Y ∈ R.obj {x, z}}
    (ha : f {x, y} = Label.ofObj R hA) (hb : f {y, z} = Label.ofObj R hX)
    (hc : f {x, z} = Label.ofObj R hY) (hD : ∀ t ∈ D, ¬t ⊆ {x, y, z}) :
    complexSum h S R σ (insert {x, y, z} D) f =
      ∑ i : Fin (hR.homFamily hxy hyz hA hX hY).card,
        h.dim S ((hR.homFamily hxy hyz hA hX hY).hom i) * complexSum h S R σ D
          (Function.update f {x, y, z} (Label.ofTri (hR.homLabel hxy hyz hA hX hY i))) := by
  classical
  have := finite_label (ω := ω) (k := k)
  have hcard : ({x, y, z} : Finset V).card = 3 := by
    simp [hxy.ne, hyz.ne, (hxy.trans hyz).ne]
  have hz : ∀ p : Finset V, p.card = 2 →
      ∀ l : Label ω k, Function.update f {x, y, z} l p = f p :=
    fun p hp l => Function.update_of_ne (by rintro rfl; omega) _ _
  rw [complexSum_insert h S (by omega) (by omega) hD, ← finsum_eq_sum_of_fintype]
  let ι : Fin (hR.homFamily hxy hyz hA hX hY).card → Label ω k := fun i =>
    Label.ofTri (hR.homLabel hxy hyz hA hX hY i)
  have hι : Function.Injective ι := fun i j hij => by
    refine (R.homEquiv _ A X Y).injective (Subtype.ext ?_)
    have e' := congrArg Subtype.val (eq_of_heq (ofTri_eq hij).2.2.2)
    exact e'
  set F : Label ω k → k := fun l => weight h S R σ (Function.update f {x, y, z} l) {x, y, z} *
    complexSum h S R σ D (Function.update f {x, y, z} l) with hF
  have hsupp : Set.univ ∩ Function.support F = Set.range ι ∩ Function.support F := by
    ext l
    simp only [Set.univ_inter, Set.mem_inter_iff, Function.mem_support]
    refine ⟨fun hl => ⟨?_, hl⟩, And.right⟩
    have hw := left_ne_zero_of_mul hl
    rw [weight_triple h S R σ _ hxy hyz, hz _ (Finset.card_pair hxy.ne),
      hz _ (Finset.card_pair hyz.ne), hz _ (Finset.card_pair (hxy.trans hyz).ne),
      Function.update_self, ha, hb, hc] at hw
    match l, hw with
    | .inl a, hw => simp [triWeight] at hw
    | .inr (.inr a), hw => simp [triWeight] at hw
    | .inr (.inl ⟨A', X', Y', g⟩), hw =>
      rw [triWeight] at hw
      obtain ⟨rfl, rfl, rfl, hg⟩ := (ite_ne_right_iff.1 hw).1
      refine ⟨(R.homEquiv _ A X Y).symm ⟨g.1, hg⟩, ?_⟩
      have e := congrArg Subtype.val ((R.homEquiv _ A X Y).apply_symm_apply ⟨g.1, hg⟩)
      exact congrArg (fun g => (Label.ofTri g : Label ω k))
        (Subtype.ext e : hR.homLabel hxy hyz hA hX hY _ = g)
  rw [← finsum_mem_univ, ← finsum_mem_inter_support, hsupp, finsum_mem_inter_support,
    finsum_mem_range hι]
  refine finsum_congr fun i => ?_
  simp only [hF]
  rw [weight_triple h S R σ _ hxy hyz, hz _ (Finset.card_pair hxy.ne),
    hz _ (Finset.card_pair hyz.ne), hz _ (Finset.card_pair (hxy.trans hyz).ne),
    Function.update_self, ha, hb, hc]
  exact congrArg (· * _) (if_pos ⟨rfl, rfl, rfl, (R.homEquiv _ A X Y i).2⟩)

/-- The basis of a tetrahedron is summed. -/
theorem complexSum_insert_tet {x y z u : V} (hxy : x < y) (hyz : y < z) (hzu : z < u)
    {o₀₁ o₁₂ o₂₃ o₀₂ o₁₃ o₀₃ : B} {t₁₂₃ : ω.hom o₁₂ o₂₃ o₁₃} {t₀₂₃ : ω.hom o₀₂ o₂₃ o₀₃}
    {t₀₁₃ : ω.hom o₀₁ o₁₃ o₀₃} {t₀₁₂ : ω.hom o₀₁ o₁₂ o₀₂}
    (h₀ : f {y, z, u} = Label.ofTri t₁₂₃) (h₁ : f {x, z, u} = Label.ofTri t₀₂₃)
    (h₂ : f {x, y, u} = Label.ofTri t₀₁₃) (h₃ : f {x, y, z} = Label.ofTri t₀₁₂)
    (hD : ∀ t ∈ D, ¬t ⊆ {x, y, z, u}) :
    complexSum h S R σ (insert {x, y, z, u} D) f =
      ∑ i : Fin (Module.finrank k
          (assocLeft M t₀₁₂.1 t₀₂₃.1 ⟶ assocRight M t₁₂₃.1 t₀₁₃.1)),
        complexSum h S R σ D (Function.update f {x, y, z, u}
          (Label.ofTet ⟨o₀₁, o₁₂, o₂₃, o₀₂, o₁₃, o₀₃, t₀₁₂, t₀₂₃, t₁₂₃, t₀₁₃⟩ i)) := by
  classical
  have := finite_label (ω := ω) (k := k)
  have := hxy.trans hyz
  have := hyz.trans hzu
  have := hxy.trans (hyz.trans hzu)
  have hcard : ({x, y, z, u} : Finset V).card = 4 := by simp [ne_of_lt, *]
  have hz : ∀ p : Finset V, p.card = 3 →
      ∀ l : Label ω k, Function.update f {x, y, z, u} l p = f p :=
    fun p hp l => Function.update_of_ne (by rintro rfl; omega) _ _
  have c₀ : ({y, z, u} : Finset V).card = 3 := by simp [ne_of_lt, *]
  have c₁ : ({x, z, u} : Finset V).card = 3 := by simp [ne_of_lt, *]
  have c₂ : ({x, y, u} : Finset V).card = 3 := by simp [ne_of_lt, *]
  have c₃ : ({x, y, z} : Finset V).card = 3 := by simp [ne_of_lt, *]
  rw [complexSum_insert h S (by omega) (by omega) hD, ← finsum_eq_sum_of_fintype]
  let τ : TetLabel ω := ⟨o₀₁, o₁₂, o₂₃, o₀₂, o₁₃, o₀₃, t₀₁₂, t₀₂₃, t₁₂₃, t₀₁₃⟩
  let ι : Fin (Module.finrank k (τ.left ⟶ τ.right)) → Label ω k := fun i => Label.ofTet τ i
  have hι : Function.Injective ι := fun i j hij => by
    simp only [ι, Sum.inr.injEq, Sigma.mk.injEq, heq_eq_eq, true_and] at hij
    exact hij
  set F : Label ω k → k := fun l => weight h S R σ (Function.update f {x, y, z, u} l) {x, y, z, u} *
    complexSum h S R σ D (Function.update f {x, y, z, u} l) with hF
  have hsupp : Set.univ ∩ Function.support F = Set.range ι ∩ Function.support F := by
    ext l
    simp only [Set.univ_inter, Set.mem_inter_iff, Function.mem_support]
    refine ⟨fun hl => ⟨?_, hl⟩, And.right⟩
    obtain ⟨i, hi⟩ := exists_tet_label h S R σ _ hxy hyz hzu ((hz _ c₀ l).trans h₀)
      ((hz _ c₁ l).trans h₁) ((hz _ c₂ l).trans h₂) ((hz _ c₃ l).trans h₃)
      (left_ne_zero_of_mul hl)
    rw [Function.update_self] at hi
    exact ⟨i, hi.symm⟩
  rw [← finsum_mem_univ, ← finsum_mem_inter_support, hsupp, finsum_mem_inter_support,
    finsum_mem_range hι]
  refine finsum_congr fun i => ?_
  simp only [hF]
  rw [weight_quad h S R σ _ hxy hyz hzu, hz _ c₀, hz _ c₁, hz _ c₂, hz _ c₃, Function.update_self,
    h₀, h₁, h₂, h₃]
  exact (congrArg (· * _) (if_pos ⟨rfl, rfl, rfl, rfl⟩)).trans (one_mul _)

end Peel

end DouglasReutter.Locality
