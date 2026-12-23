import Canon.Lemmas.DeligneProduct.Solvable.Defs
import Canon.Lemmas.DeligneProduct.Solvable.Fusion
import Canon.Lemmas.DeligneProduct.VecUnit
import Canon.Lemmas.SemisimpleAbelian.Indecomposable
import Canon.Lemmas.TensorCat.Grading

/-!
# The grading of a Deligne product through its first factor

Let `T : C × D ⥤ E` exhibit `E` as a Deligne
product, multiplicatively, and let `γ` be a grading of `C` by a group `G`.  The objects of
degree `g` of `E` are the direct sums of objects `T (X, Y)` with `X` of degree `g`
(`TensorCat.IsDeligneProduct.leftDegree`), and these classes form a grading of `E`.

An object is of degree `g` exactly when it has finitely many inclusions `ι a` of objects
`T (X a, Y a)`, with `X a` of degree `g`, and projections `π a` with `ι a ≫ π a = 𝟙`,
`ι a ≫ π a' = 0` for `a ≠ a'` and `∑ a, π a ≫ ι a = 𝟙`; all the closure properties are
computed with such families.

* `TensorCat.exists_decomposition_of_isBilimit`: a bilimit bicone gives such a family.
* `TensorCat.IsDeligneProduct.leftDegree_of_decomposition`,
  `TensorCat.IsDeligneProduct.leftDegree.exists_decomposition`: the criterion.
* `TensorCat.IsDeligneProduct.leftDegree_map`, `.leftDegree_bicone_pt`: the objects `T (X, Y)`
  with `X` of degree `g` have degree `g`, and the class is closed under finite direct sums.
* `TensorCat.IsDeligneProduct.eq_zero_of_leftDegree_of_ne`: no morphisms between different
  degrees.
* `TensorCat.IsDeligneProduct.exists_leftDegree_decomposition`: every object is a direct sum
  of objects of the classes.
* `TensorCat.IsMultiplicativeDeligneProduct.leftDegree_tensor`: the tensor product multiplies
  the degrees.
* `TensorCat.IsMultiplicativeDeligneProduct.exists_grading`: the grading.
-/

universe w v u₁ u₂ u₃ u₄ u₅ x

open CategoryTheory CategoryTheory.Limits MonoidalCategory

namespace TensorCat

section Decomposition

variable {E : Type u₃} [Category.{v} E] [Preadditive E]

/-- A bilimit bicone of a finite family whose point is isomorphic to `Z` gives inclusions and
projections of `Z` that are orthogonal and sum to the identity. -/
theorem exists_decomposition_of_isBilimit {J : Type*} [Fintype J] {F : J → E} (b : Bicone F)
    (hb : b.IsBilimit) {Z : E} (e : b.pt ≅ Z) :
    ∃ (ι : ∀ j, F j ⟶ Z) (π : ∀ j, Z ⟶ F j), (∀ j, ι j ≫ π j = 𝟙 (F j)) ∧
      (∀ j j', j ≠ j' → ι j ≫ π j' = 0) ∧ ∑ j, π j ≫ ι j = 𝟙 Z := by
  classical
  refine ⟨fun j => b.ι j ≫ e.hom, fun j => e.inv ≫ b.π j, fun j => ?_, fun j j' hj => ?_, ?_⟩
  · rw [Category.assoc, e.hom_inv_id_assoc, bicone_ι_π_self]
  · rw [Category.assoc, e.hom_inv_id_assoc, bicone_ι_π_ne b hj]
  · have h : ∑ j, (e.inv ≫ b.π j) ≫ b.ι j ≫ e.hom = e.inv ≫ (∑ j, b.π j ≫ b.ι j) ≫ e.hom := by
      rw [Preadditive.sum_comp, Preadditive.comp_sum]
      exact Finset.sum_congr rfl fun j _ => by simp only [Category.assoc]
    rw [h, IsBilimit.total hb, Category.id_comp, e.inv_hom_id]

end Decomposition

section LeftDegree

variable {C : Type u₁} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v} D] {E : Type u₃} [Category.{v} E] [Preadditive E]
  {T : C × D ⥤ E} {G : Type x} [Group G] {γ : Grading G C} {g : G} {Z : E}

/-- An object with finitely many orthogonal inclusions of objects `T (X a, Y a)`, with `X a`
of degree `g`, whose projections sum to the identity, has degree `g`. -/
theorem IsDeligneProduct.leftDegree_of_decomposition {α : Type*} [Fintype α] (X : α → C)
    (Y : α → D) (ι : ∀ a, T.obj (X a, Y a) ⟶ Z) (π : ∀ a, Z ⟶ T.obj (X a, Y a))
    (hX : ∀ a, γ.component g (X a)) (h1 : ∀ a, ι a ≫ π a = 𝟙 (T.obj (X a, Y a)))
    (h2 : ∀ a a', a ≠ a' → ι a ≫ π a' = 0) (h3 : ∑ a, π a ≫ ι a = 𝟙 Z) :
    IsDeligneProduct.leftDegree T γ g Z := by
  obtain ⟨n, c, b, hb, hpt⟩ :=
    SemisimpleAbelian.exists_bicone_of_decomposition (fun a => T.obj (X a, Y a)) ι π h1 h2 h3
  exact ⟨n, fun j => X (c j), fun j => Y (c j), b, fun j => hX (c j), hb, ⟨eqToIso hpt⟩⟩

/-- An object of degree `g` has finitely many orthogonal inclusions of objects
`T (X a, Y a)`, with `X a` of degree `g`, whose projections sum to the identity. -/
theorem IsDeligneProduct.leftDegree.exists_decomposition
    (h : IsDeligneProduct.leftDegree T γ g Z) :
    ∃ (n : ℕ) (X : Fin n → C) (Y : Fin n → D) (ι : ∀ a, T.obj (X a, Y a) ⟶ Z)
      (π : ∀ a, Z ⟶ T.obj (X a, Y a)), (∀ a, γ.component g (X a)) ∧
      (∀ a, ι a ≫ π a = 𝟙 (T.obj (X a, Y a))) ∧ (∀ a a', a ≠ a' → ι a ≫ π a' = 0) ∧
      ∑ a, π a ≫ ι a = 𝟙 Z := by
  obtain ⟨n, X, Y, b, hX, ⟨hb⟩, ⟨e⟩⟩ := h
  obtain ⟨ι, π, h1, h2, h3⟩ := exists_decomposition_of_isBilimit b hb e
  exact ⟨n, X, Y, ι, π, hX, h1, h2, h3⟩

/-- The object `T (X, Y)` has degree `g` when `X` has degree `g`. -/
theorem IsDeligneProduct.leftDegree_map {X : C} (hX : γ.component g X) (Y : D) :
    IsDeligneProduct.leftDegree T γ g (T.obj (X, Y)) :=
  IsDeligneProduct.leftDegree_of_decomposition (α := Fin 1) (fun _ => X) (fun _ => Y)
    (fun _ => 𝟙 _) (fun _ => 𝟙 _) (fun _ => hX) (fun _ => Category.id_comp _)
    (fun a a' h => absurd (Subsingleton.elim a a') h) (by simp)

/-- The objects of degree `g` are closed under finite direct sums: the point of a bilimit
bicone of objects of degree `g` has degree `g`. -/
theorem IsDeligneProduct.leftDegree_bicone_pt {n : ℕ} {W : Fin n → E} (b : Bicone W)
    (hb : b.IsBilimit) (hW : ∀ i, IsDeligneProduct.leftDegree T γ g (W i)) :
    IsDeligneProduct.leftDegree T γ g b.pt := by
  classical
  choose m X Y ι π hX h1 h2 h3 using fun i => (hW i).exists_decomposition
  refine IsDeligneProduct.leftDegree_of_decomposition (α := Σ i, Fin (m i))
    (fun s => X s.1 s.2) (fun s => Y s.1 s.2) (fun s => ι s.1 s.2 ≫ b.ι s.1)
    (fun s => b.π s.1 ≫ π s.1 s.2) (fun s => hX s.1 s.2) ?_ ?_ ?_
  · rintro ⟨i, j⟩
    change (ι i j ≫ b.ι i) ≫ b.π i ≫ π i j = 𝟙 _
    rw [Category.assoc, bicone_ι_π_self_assoc]
    exact h1 i j
  · rintro ⟨i, j⟩ ⟨i', j'⟩ hne
    change (ι i j ≫ b.ι i) ≫ b.π i' ≫ π i' j' = 0
    by_cases hi : i = i'
    · subst hi
      rw [Category.assoc, bicone_ι_π_self_assoc]
      exact h2 i j j' fun hj => hne (by rw [hj])
    · rw [Category.assoc, bicone_ι_π_ne_assoc b hi, zero_comp, comp_zero]
  · rw [Fintype.sum_sigma]
    have key : ∀ i, ∑ j, (b.π i ≫ π i j) ≫ ι i j ≫ b.ι i = b.π i ≫ b.ι i := by
      intro i
      have h : ∑ j, (b.π i ≫ π i j) ≫ ι i j ≫ b.ι i =
          b.π i ≫ (∑ j, π i j ≫ ι i j) ≫ b.ι i := by
        rw [Preadditive.sum_comp, Preadditive.comp_sum]
        exact Finset.sum_congr rfl fun j _ => by simp only [Category.assoc]
      rw [h, h3 i, Category.id_comp]
    rw [Finset.sum_congr rfl fun i _ => key i, IsBilimit.total hb]

end LeftDegree

section DeligneProduct

variable {k : Type w} [Field k]
  {C : Type u₁} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v} D] [Preadditive D] [Linear k D]
  {E : Type u₃} [Category.{v} E] [Preadditive E] [Linear k E]
  {T : C × D ⥤ E} {G : Type x} [Group G] {γ : Grading G C}

/-- There is no non-zero morphism between objects of different degrees of a Deligne product
graded through its first factor. -/
theorem IsDeligneProduct.eq_zero_of_leftDegree_of_ne (hT : IsDeligneProduct k T) {g h : G}
    (hgh : g ≠ h) {Z Z' : E} (hZ : IsDeligneProduct.leftDegree T γ g Z)
    (hZ' : IsDeligneProduct.leftDegree T γ h Z') (f : Z ⟶ Z') : f = 0 := by
  obtain ⟨n, X, Y, ι, π, hX, -, -, h3⟩ := hZ.exists_decomposition
  obtain ⟨m, X', Y', ι', π', hX', -, -, h3'⟩ := hZ'.exists_decomposition
  rw [← Category.id_comp f, ← Category.comp_id (𝟙 Z ≫ f), ← h3, ← h3', Preadditive.sum_comp,
    Preadditive.sum_comp]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [Preadditive.comp_sum]
  refine Finset.sum_eq_zero fun j _ => ?_
  have h0 : ι i ≫ f ≫ π' j = 0 :=
    hT.eq_zero_of_left (fun φ => γ.eq_zero_of_ne hgh (hX i) (hX' j) φ) _
  rw [Category.assoc, Category.assoc, ← Category.assoc f, ← Category.assoc (ι i), h0,
    zero_comp, comp_zero]

/-- Every object of a Deligne product is a finite direct sum of objects that are homogeneous
for the degrees of the first factor. -/
theorem IsDeligneProduct.exists_leftDegree_decomposition (hT : IsDeligneProduct k T)
    (γ : Grading G C) (Z : E) :
    ∃ (n : ℕ) (g : Fin n → G) (W : Fin n → E) (b : Bicone W),
      (∀ i, IsDeligneProduct.leftDegree T γ (g i) (W i)) ∧ Nonempty b.IsBilimit ∧
        Nonempty (Z ≅ b.pt) := by
  classical
  obtain ⟨n, A, B, b₀, ⟨hb₀⟩, ⟨e₀⟩⟩ := hT.exists_biproduct Z
  choose m deg A' c hdeg hc e using fun i => γ.exists_decomposition (A i)
  choose ι π h1 h2 h3 using fun i =>
    exists_decomposition_of_isBilimit (c i) (hc i).some (e i).some.symm
  have hcomp : ∀ (i : Fin n) {P Q R : C} (p : P ⟶ Q) (q : Q ⟶ R),
      T.map (Prod.mkHom p (𝟙 (B i))) ≫ T.map (Prod.mkHom q (𝟙 (B i))) =
        T.map (Prod.mkHom (p ≫ q) (𝟙 (B i))) := by
    intro i P Q R p q
    rw [← T.map_comp]
    congr 1
    exact Prod.ext rfl (Category.comp_id _)
  have key : ∃ (n' : ℕ) (s : Fin n' → Σ i, Fin (m i))
      (b : Bicone fun j => T.obj (A' (s j).1 (s j).2, B (s j).1)),
      Nonempty b.IsBilimit ∧ b.pt = Z := by
    refine SemisimpleAbelian.exists_bicone_of_decomposition
      (α := Σ i, Fin (m i)) (fun s => T.obj (A' s.1 s.2, B s.1))
      (fun s => T.map (Prod.mkHom (ι s.1 s.2) (𝟙 (B s.1))) ≫ b₀.ι s.1 ≫ e₀.hom)
      (fun s => e₀.inv ≫ b₀.π s.1 ≫ T.map (Prod.mkHom (π s.1 s.2) (𝟙 (B s.1)))) ?_ ?_ ?_
    · rintro ⟨i, j⟩
      change (T.map (Prod.mkHom (ι i j) (𝟙 (B i))) ≫ b₀.ι i ≫ e₀.hom) ≫
        e₀.inv ≫ b₀.π i ≫ T.map (Prod.mkHom (π i j) (𝟙 (B i))) = 𝟙 _
      rw [Category.assoc, Category.assoc, e₀.hom_inv_id_assoc, bicone_ι_π_self_assoc, hcomp,
        h1]
      exact T.map_id (A' i j, B i)
    · rintro ⟨i, j⟩ ⟨i', j'⟩ hne
      change (T.map (Prod.mkHom (ι i j) (𝟙 (B i))) ≫ b₀.ι i ≫ e₀.hom) ≫
        e₀.inv ≫ b₀.π i' ≫ T.map (Prod.mkHom (π i' j') (𝟙 (B i'))) = 0
      rw [Category.assoc, Category.assoc, e₀.hom_inv_id_assoc]
      by_cases hi : i = i'
      · subst hi
        rw [bicone_ι_π_self_assoc, hcomp, h2 i j j' fun hj => hne (by rw [hj]),
          hT.map_mkHom_zero_left]
      · rw [bicone_ι_π_ne_assoc b₀ hi, zero_comp, comp_zero]
    · rw [Fintype.sum_sigma]
      have key : ∀ i, ∑ j, (e₀.inv ≫ b₀.π i ≫ T.map (Prod.mkHom (π i j) (𝟙 (B i)))) ≫
          T.map (Prod.mkHom (ι i j) (𝟙 (B i))) ≫ b₀.ι i ≫ e₀.hom =
            e₀.inv ≫ (b₀.π i ≫ b₀.ι i) ≫ e₀.hom := by
        intro i
        have h : ∑ j, (e₀.inv ≫ b₀.π i ≫ T.map (Prod.mkHom (π i j) (𝟙 (B i)))) ≫
            T.map (Prod.mkHom (ι i j) (𝟙 (B i))) ≫ b₀.ι i ≫ e₀.hom =
              e₀.inv ≫ b₀.π i ≫ (∑ j, T.map (Prod.mkHom (π i j ≫ ι i j) (𝟙 (B i)))) ≫
                b₀.ι i ≫ e₀.hom := by
          simp only [Preadditive.comp_sum, Preadditive.sum_comp, Category.assoc]
          exact Finset.sum_congr rfl fun j _ => by rw [← hcomp, Category.assoc]
        rw [h, ← hT.map_mkHom_sum_left, h3 i]
        have hid : T.map (Prod.mkHom (𝟙 (A i)) (𝟙 (B i))) = 𝟙 _ := T.map_id (A i, B i)
        rw [hid, Category.id_comp, Category.assoc]
      rw [Finset.sum_congr rfl fun i _ => key i, ← Preadditive.comp_sum,
        ← Preadditive.sum_comp, IsBilimit.total hb₀, Category.id_comp, e₀.inv_hom_id]
  obtain ⟨n', s, b, hb, hpt⟩ := key
  exact ⟨n', fun j => deg (s j).1 (s j).2, fun j => T.obj (A' (s j).1 (s j).2, B (s j).1), b,
    fun j => IsDeligneProduct.leftDegree_map (hdeg (s j).1 (s j).2) _, hb,
    ⟨eqToIso hpt.symm⟩⟩

end DeligneProduct

section Tensor

variable {k : Type w} [Field k]
  {C : Type u₁} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  {E : Type u₃} [Category.{v} E] [Preadditive E] [Linear k E] [MonoidalCategory E]
  {T : C × D ⥤ E} {G : Type x} [Group G] {γ : Grading G C}

/-- In a multiplicative Deligne product graded through its first factor, the tensor product
of objects of degrees `g` and `h` has degree `g * h`. -/
theorem IsMultiplicativeDeligneProduct.leftDegree_tensor [MonoidalPreadditive E]
    (hT : IsMultiplicativeDeligneProduct k T) {g h : G} {Z Z' : E}
    (hZ : IsDeligneProduct.leftDegree T γ g Z) (hZ' : IsDeligneProduct.leftDegree T γ h Z') :
    IsDeligneProduct.leftDegree T γ (g * h) (Z ⊗ Z') := by
  obtain ⟨n, X, Y, ι, π, hX, h1, h2, h3⟩ := hZ.exists_decomposition
  obtain ⟨m, X', Y', ι', π', hX', h1', h2', h3'⟩ := hZ'.exists_decomposition
  let φ : ∀ p : Fin n × Fin m, T.obj (X p.1, Y p.1) ⊗ T.obj (X' p.2, Y' p.2) ≅
      T.obj (X p.1 ⊗ X' p.2, Y p.1 ⊗ Y' p.2) := fun p => (hT.tensor _ _ _ _).some
  refine IsDeligneProduct.leftDegree_of_decomposition (α := Fin n × Fin m)
    (fun p => X p.1 ⊗ X' p.2) (fun p => Y p.1 ⊗ Y' p.2)
    (fun p => (φ p).inv ≫ (ι p.1 ⊗ₘ ι' p.2)) (fun p => (π p.1 ⊗ₘ π' p.2) ≫ (φ p).hom)
    (fun p => γ.tensor_mem (hX p.1) (hX' p.2)) ?_ ?_ ?_
  · intro p
    rw [Category.assoc, tensorHom_comp_tensorHom_assoc, h1, h1', id_tensorHom_id,
      Category.id_comp, Iso.inv_hom_id]
  · intro p p' hne
    rw [Category.assoc, tensorHom_comp_tensorHom_assoc]
    by_cases hp : p.1 = p'.1
    · have hp2 : p.2 ≠ p'.2 := fun hp2 => hne (Prod.ext hp hp2)
      rw [h2' _ _ hp2, MonoidalPreadditive.tensor_zero, zero_comp, comp_zero]
    · rw [h2 _ _ hp, MonoidalPreadditive.zero_tensor, zero_comp, comp_zero]
  · have h : ∀ p : Fin n × Fin m, ((π p.1 ⊗ₘ π' p.2) ≫ (φ p).hom) ≫ (φ p).inv ≫
        (ι p.1 ⊗ₘ ι' p.2) = (π p.1 ≫ ι p.1) ⊗ₘ (π' p.2 ≫ ι' p.2) := fun p => by
      rw [Category.assoc, Iso.hom_inv_id_assoc, tensorHom_comp_tensorHom]
    rw [Finset.sum_congr rfl fun p _ => h p, Fintype.sum_prod_type, ← id_tensorHom_id, ← h3,
      ← h3', sum_tensor]
    exact Finset.sum_congr rfl fun i _ =>
      (tensor_sum Finset.univ (π i ≫ ι i) fun j => π' j ≫ ι' j).symm

end Tensor

variable {k : Type w} [Field k]
  {C : Type u₁} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  {E : Type u₃} [Category.{v} E] [Preadditive E] [Linear k E] [MonoidalCategory E]

variable [IsAlgClosed k] [IsFusion k C] [IsFusion k D] [IsFusion k E]

omit [IsAlgClosed k] [IsFusion k C] [IsFusion k D] in
/-- A grading of the first factor of a
multiplicative Deligne product of fusion categories induces a grading of the product. -/
theorem IsMultiplicativeDeligneProduct.exists_grading {T : C × D ⥤ E}
    (hT : IsMultiplicativeDeligneProduct k T) {G : Type x} [Group G] (γ : Grading G C) :
    ∃ γE : Grading G E, ∀ (g : G) (Z : E),
      γE.component g Z ↔ IsDeligneProduct.leftDegree T γ g Z := by
  have : MonoidalPreadditive E := IsMultitensor.monoidalPreadditiveB (k := k)
  exact ⟨Grading.ofTensorAdditive (fun g => IsDeligneProduct.leftDegree T γ g)
    (fun hZ hZ' => hT.leftDegree_tensor hZ hZ')
    (fun hgh _ _ hZ hZ' f => hT.toIsDeligneProduct.eq_zero_of_leftDegree_of_ne hgh hZ hZ' f)
    (fun Z => hT.toIsDeligneProduct.exists_leftDegree_decomposition γ Z)
    (fun _ _ _ b hb hW => IsDeligneProduct.leftDegree_bicone_pt b hb hW),
    fun _ _ => Iff.rfl⟩

end TensorCat
