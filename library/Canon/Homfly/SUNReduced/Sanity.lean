/-
Tests for Blanchet's category of degree zero modulo the rank.
-/
import Canon.Homfly.SUNReduced
import Canon.Lemmas.Homfly.SUNSkein.YoungObjects
import Canon.Lemmas.VerlindeSL.CurrentOrbit
import Canon.Lemmas.StatementNotions.SUNReduced.RowDegree

/-!
# Tests: the reduced subcategory

* The degree of a row: downward points count negatively, concatenation adds, the dual row has the
  opposite degree, and a diagram counts with all its cells.
* For coprime `N` and `K` exactly one shift of a row by points of `K` cells has degree `0`
  modulo `N`.
* The objects with the property are closed under isomorphism and contain the zero objects, the
  unit, every finite direct sum of rows of degree `0` modulo `N`, and with two such rows their
  tensor product and their duals; a labelled point next to its dual has the property.
* A diagram of `C_{N,K}` with a multiple of `N` cells has it, as do `N` boxes and the sum of two
  members; an object with a diagram of another degree as a summand, such as the unit plus the
  box, does not have it.
* At the parameters of the source these are the finite direct sums of the diagrams of `Γ_{N,K}`
  with a multiple of `N` cells: at `N = 2`, `K = 3` the row of two cells has it, the rows of one
  and of three cells, the latter invertible, do not.
-/


noncomputable section

namespace Homfly.SUNSkeinCategory.ReducedTest

universe w

open CategoryTheory CategoryTheory.Limits MonoidalCategory

/-- The object of a diagram in the completion by direct sums. -/
abbrev obj' (k : Type w) [Field k] (N : ℕ) (x s : kˣ) (μ : YoungDiagram) :
    (TensorCat.additiveCompletion (SUNSkeinCategory k N x s)).carrier :=
  (TensorCat.additiveCompletion.embedding (SUNSkeinCategory k N x s)).obj (young x s μ)

/-- A row of signed labelled points in `H^{N,K}`. -/
abbrev row' (k : Type w) [Field k] (N : ℕ) (x s : kˣ) (l : List (completionLabels s × Bool)) :
    SUNSkeinCategory k N x s :=
  signedRow (fun μ : completionLabels s => young (k := k) (N := N) x s μ.1) l

/-- The one-row diagram of length `a`. -/
def row (a : ℕ) : YoungDiagram :=
  YoungDiagram.ofRowLens [a] (by simp [List.sortedGE_iff_pairwise])

variable {k : Type w} [Field k] {N : ℕ} {x s : kˣ}

/-- The empty row has degree `0`. -/
theorem degree_nil : expandedDegree ([] : List (completionLabels s × Bool)) = 0 := rfl

/-- The degree of concatenated rows is the sum of the degrees. -/
theorem degree_append (l m : List (completionLabels s × Bool)) :
    expandedDegree (l ++ m) = expandedDegree l + expandedDegree m := by
  simp [expandedDegree]

/-- A single upward point counts with the cells of its label. -/
theorem degree_point (μ : completionLabels s) :
    expandedDegree [(μ, false)] = (μ.1.cells.card : ℤ) := by
  simp [expandedDegree]

/-- A downward box has degree `-1`. -/
theorem degree_box_down :
    expandedDegree [((⟨row 1, mem_completionLabels_of_card_le_one (by decide)⟩ :
      completionLabels s), true)] = -1 := by
  simp [expandedDegree, show (row 1).cells.card = 1 by decide]

/-- The row of two cells has degree `2`, though it is a single point. -/
theorem degree_row_two (h : row 2 ∈ completionLabels s) :
    expandedDegree [((⟨row 2, h⟩ : completionLabels s), false)] = 2 := by
  simp [expandedDegree, show (row 2).cells.card = 2 by decide]

/-- The reversed row of opposite signs, the dual one, has the opposite degree. -/
theorem degree_dual : ∀ l : List (completionLabels s × Bool),
    expandedDegree (l.reverse.map fun p => (p.1, !p.2)) = -expandedDegree l
  | [] => rfl
  | (μ, b) :: l => by
    rw [List.reverse_cons, List.map_append, degree_append, degree_dual l,
      show (μ, b) :: l = [(μ, b)] ++ l from rfl, degree_append]
    cases b <;> simp [expandedDegree]

/-- For coprime `N` and `K` every row has exactly one degree `0` shift by points of `K` cells:
the chosen representative of its orbit in the reduced category. -/
theorem existsUnique_shift_degree {K : ℕ} (hN : 0 < N) (hcop : Nat.Coprime N K)
    (μ : completionLabels s) (hμ : μ.1.cells.card = K) (l : List (completionLabels s × Bool)) :
    ∃! j, j < N ∧ (N : ℤ) ∣ expandedDegree (List.replicate j (μ, false) ++ l) := by
  have hr : ∀ j, expandedDegree (List.replicate j (μ, false)) = (j * K : ℤ) := fun j => by
    simp [expandedDegree, hμ]
  have hN' : (0 : ℤ) < N := by exact_mod_cast hN
  have hm : (((expandedDegree l % N).toNat : ℤ)) = expandedDegree l % N :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ hN'.ne')
  have hiff : ∀ j, (N : ℤ) ∣ expandedDegree (List.replicate j (μ, false) ++ l) ↔
      N ∣ j * K + (expandedDegree l % N).toNat := fun j => by
    rw [degree_append, hr, ← Int.natCast_dvd_natCast]
    push_cast
    rw [hm, Int.dvd_iff_emod_eq_zero, Int.dvd_iff_emod_eq_zero, Int.add_emod_emod]
  simp only [hiff]
  exact VerlindeSL.existsUnique_shift hN hcop _

/-- Membership only depends on the isomorphism class. -/
theorem mem_of_iso {X Y : (TensorCat.additiveCompletion (SUNSkeinCategory k N x s)).carrier}
    (e : X ≅ Y) (h : reducedSubcategory k N x s X) : reducedSubcategory k N x s Y := by
  obtain ⟨n, f, b, hb, ⟨i⟩⟩ := h
  exact ⟨n, f, b, hb, ⟨i ≪≫ e⟩⟩

/-- Every finite biproduct of rows of degree `0` modulo `N` is a member: the empty one, single
rows and repeated ones included. -/
theorem mem_biproduct {n : ℕ} (l : Fin n → List (completionLabels s × Bool))
    (hl : ∀ i, (N : ℤ) ∣ expandedDegree (l i)) :
    reducedSubcategory k N x s (⨁ fun i =>
      (TensorCat.additiveCompletion.embedding (SUNSkeinCategory k N x s)).obj
        (row' k N x s (l i))) :=
  ⟨n, fun i => ⟨l i, hl i⟩, biproduct.bicone _, ⟨biproduct.isBilimit _⟩, ⟨Iso.refl _⟩⟩

/-- A zero object is a member: the sum of no rows. -/
theorem mem_of_isZero {X : (TensorCat.additiveCompletion (SUNSkeinCategory k N x s)).carrier}
    (hX : IsZero X) : reducedSubcategory k N x s X := by
  exact ⟨0, fun i => i.elim0, ⟨X, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩,
    ⟨isBilimitOfTotal _ (hX.eq_of_src _ _)⟩, ⟨Iso.refl _⟩⟩

/-- An object isomorphic to a row of degree `0` modulo `N` is a member. -/
theorem mem_row (l : List (completionLabels s × Bool)) (hl : (N : ℤ) ∣ expandedDegree l)
    {A : SUNSkeinCategory k N x s} (e : row' k N x s l ≅ A) :
    reducedSubcategory k N x s
      ((TensorCat.additiveCompletion.embedding (SUNSkeinCategory k N x s)).obj A) := by
  let E := TensorCat.additiveCompletion.embedding (SUNSkeinCategory k N x s)
  refine mem_of_iso (E.mapIso e) ?_
  let b : Bicone fun _ : Fin 1 => E.obj (row' k N x s l) :=
    { pt := E.obj (row' k N x s l)
      π := fun _ => 𝟙 _
      ι := fun _ => 𝟙 _
      ι_π := fun i j => by obtain rfl := Subsingleton.elim i j; simp }
  exact ⟨1, fun _ => ⟨l, hl⟩, b, ⟨isBilimitOfTotal b (by simp [b])⟩, ⟨Iso.refl _⟩⟩

/-- The unit object is a member. -/
theorem mem_unit : reducedSubcategory k N x s
    ((TensorCat.additiveCompletion.embedding (SUNSkeinCategory k N x s)).obj (𝟙_ _)) :=
  mem_row [] (dvd_zero _) (Iso.refl _)

/-- The tensor product of two rows of degree `0` modulo `N` is a member. -/
theorem mem_tensor {l m : List (completionLabels s × Bool)} (hl : (N : ℤ) ∣ expandedDegree l)
    (hm : (N : ℤ) ∣ expandedDegree m) : reducedSubcategory k N x s
      ((TensorCat.additiveCompletion.embedding (SUNSkeinCategory k N x s)).obj
        (row' k N x s l ⊗ row' k N x s m)) :=
  mem_row (l ++ m) (degree_append l m ▸ dvd_add hl hm) (nonempty_signedRow_append_iso _ l m).some

/-- The dual of a row of degree `0` modulo `N` is a member. -/
theorem mem_dual {l : List (completionLabels s × Bool)} (hl : (N : ℤ) ∣ expandedDegree l) :
    reducedSubcategory k N x s
      ((TensorCat.additiveCompletion.embedding (SUNSkeinCategory k N x s)).obj
        ((row' k N x s l)ᘁ : SUNSkeinCategory k N x s)) :=
  mem_row _ (by rw [degree_dual]; exact (dvd_neg).2 hl)
    (nonempty_signedRow_dual_iso (fun μ : completionLabels s => young (k := k) (N := N) x s μ.1)
      l).some.symm

/-- A labelled point next to its dual is a member, whatever its number of cells. -/
theorem mem_point_dual (μ : completionLabels s) : reducedSubcategory k N x s
    ((TensorCat.additiveCompletion.embedding (SUNSkeinCategory k N x s)).obj
      (row' k N x s [(μ, false), (μ, true)])) :=
  mem_row _ (by simp [expandedDegree]) (Iso.refl _)

/-- The object of a label with a multiple of `N` cells is a member. -/
theorem mem_young {μ : YoungDiagram} (h : μ ∈ completionLabels s) (hd : N ∣ μ.cells.card) :
    reducedSubcategory k N x s (obj' k N x s μ) :=
  mem_row [(⟨μ, h⟩, false)] (degree_point (s := s) ⟨μ, h⟩ ▸ Int.natCast_dvd_natCast.2 hd) (ρ_ _)

/-- `N` upward boxes have degree `N`, so their row is a member. -/
theorem mem_boxes (h : row 1 ∈ completionLabels s) : reducedSubcategory k N x s
    ((TensorCat.additiveCompletion.embedding (SUNSkeinCategory k N x s)).obj
      (row' k N x s (List.replicate N (⟨row 1, h⟩, false)))) :=
  mem_row _ (by simp [expandedDegree, show (row 1).cells.card = 1 by decide]) (Iso.refl _)

/-- The direct sum of two members is a member. -/
theorem mem_biprod {X Y : (TensorCat.additiveCompletion (SUNSkeinCategory k N x s)).carrier}
    (hX : reducedSubcategory k N x s X) (hY : reducedSubcategory k N x s Y)
    [HasBinaryBiproduct X Y] : reducedSubcategory k N x s (X ⊞ Y) := by
  obtain ⟨n, l, b, ⟨hb⟩, ⟨e⟩⟩ := hX
  obtain ⟨m, l', b', ⟨hb'⟩, ⟨e'⟩⟩ := hY
  let E := fun j : Fin n ⊕ Fin m =>
    (TensorCat.additiveCompletion.embedding (SUNSkeinCategory k N x s)).obj
      (row' k N x s (Sum.elim l l' j).1)
  let B : Bicone E :=
    { pt := X ⊞ Y
      π := fun
        | Sum.inl i => biprod.fst ≫ e.inv ≫ b.π i
        | Sum.inr i => biprod.snd ≫ e'.inv ≫ b'.π i
      ι := fun
        | Sum.inl i => b.ι i ≫ e.hom ≫ biprod.inl
        | Sum.inr i => b'.ι i ≫ e'.hom ≫ biprod.inr
      ι_π := by
        rintro (i | i) (j | j)
        · rcases eq_or_ne i j with rfl | h
          · (simp [E]; rfl)
          · (simp [E, h]; rfl)
        · (simp [E]; rfl)
        · (simp [E]; rfl)
        · rcases eq_or_ne i j with rfl | h
          · (simp [E]; rfl)
          · (simp [E, h]; rfl) }
  have hB : B.IsBilimit := isBilimitOfTotal B (by
    have h1 : (∑ i, b.π i ≫ b.ι i) = 𝟙 b.pt := IsBilimit.total hb
    have h2 : (∑ i, b'.π i ≫ b'.ι i) = 𝟙 b'.pt := IsBilimit.total hb'
    rw [Fintype.sum_sum_type, ← biprod.total]
    congr 1
    · calc ∑ i, (biprod.fst ≫ e.inv ≫ b.π i) ≫ (b.ι i ≫ e.hom ≫ biprod.inl) =
          biprod.fst ≫ e.inv ≫ (∑ i, b.π i ≫ b.ι i) ≫ e.hom ≫ biprod.inl := by
            simp [Preadditive.sum_comp, Preadditive.comp_sum]
        _ = _ := by rw [h1]; simp
    · calc ∑ i, (biprod.snd ≫ e'.inv ≫ b'.π i) ≫ (b'.ι i ≫ e'.hom ≫ biprod.inr) =
          biprod.snd ≫ e'.inv ≫ (∑ i, b'.π i ≫ b'.ι i) ≫ e'.hom ≫ biprod.inr := by
            simp [Preadditive.sum_comp, Preadditive.comp_sum]
        _ = _ := by rw [h2]; simp)
  exact ⟨n + m, fun i => Sum.elim l l' (finSumFinEquiv.symm i),
    B.whisker finSumFinEquiv.symm, ⟨(Bicone.whiskerIsBilimitIff B _).symm hB⟩, ⟨Iso.refl _⟩⟩

/-- At the parameters of the source the members are exactly the finite direct sums of the objects
of diagrams of `Γ_{N,K}` with a multiple of `N` cells, the simple objects of degree `0`. -/
theorem mem_iff_sum_young {N K : ℕ} (hN : 2 ≤ N) (hK : 1 ≤ K) {x s : ℂˣ} (hxs : x ^ N = s⁻¹)
    (hx : IsPrimitiveRoot x (2 * N * (N + K)))
    (X : (TensorCat.additiveCompletion (SUNSkeinCategory ℂ N x s)).carrier) :
    reducedSubcategory ℂ N x s X ↔
      ∃ (n : ℕ)
        (f : Fin n →
          ({μ | μ ∈ YoungDiagram.admissible N K ∧ N ∣ μ.cells.card} : Set YoungDiagram)),
        ∃ b : Bicone fun i => obj' ℂ N x s (f i).1,
          Nonempty b.IsBilimit ∧ Nonempty (b.pt ≅ X) :=
  sum_rows_iff_sum_young hN hK hxs hx X

/-- At the parameters of the source no member has a diagram of another degree as a direct
summand. -/
theorem not_mem_of_retract {N K : ℕ} (hN : 2 ≤ N) (hK : 1 ≤ K) {x s : ℂˣ} (hxs : x ^ N = s⁻¹)
    (hx : IsPrimitiveRoot x (2 * N * (N + K))) {μ : YoungDiagram}
    (hμ : μ ∈ YoungDiagram.admissible N K) (hd : ¬ N ∣ μ.cells.card)
    {X : (TensorCat.additiveCompletion (SUNSkeinCategory ℂ N x s)).carrier}
    (r : Retract (obj' ℂ N x s μ) X) : ¬ reducedSubcategory ℂ N x s X := by
  rw [mem_iff_sum_young hN hK hxs hx]
  rintro ⟨n, f, b, ⟨hb⟩, ⟨e⟩⟩
  have hz : ∀ (i : Fin n) (g : obj' ℂ N x s μ ⟶ obj' ℂ N x s (f i).1), g = 0 := fun i g => by
    obtain ⟨g', rfl⟩ := (show (Mat_.embedding (SUNSkeinCategory ℂ N x s).carrier).Full from
      inferInstance).map_surjective g
    rw [young_hom_eq_zero hN hK hxs hx hμ (f i).2.1 (fun h => hd (h ▸ (f i).2.2)) g']
    exact (Mat_.embedding (SUNSkeinCategory ℂ N x s).carrier).map_zero _ _
  have hid : 𝟙 (obj' ℂ N x s μ) = 0 := by
    have h1 : (r.i ≫ e.inv) ≫ 𝟙 b.pt ≫ e.hom ≫ r.r = 𝟙 (obj' ℂ N x s μ) := by simp
    rw [← h1, ← IsBilimit.total hb, Preadditive.sum_comp, Preadditive.comp_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [show (r.i ≫ e.inv) ≫ (b.π i ≫ b.ι i) ≫ e.hom ≫ r.r =
        ((r.i ≫ e.inv) ≫ b.π i) ≫ b.ι i ≫ e.hom ≫ r.r by simp,
      hz i ((r.i ≫ e.inv) ≫ b.π i), zero_comp]
  refine (exists_smul_id_young hN hK hxs hx hμ).1
    ((Mat_.embedding (SUNSkeinCategory ℂ N x s).carrier).map_injective ?_)
  rw [CategoryTheory.Functor.map_zero, CategoryTheory.Functor.map_id]
  exact hid

/-- At the parameters of the source a diagram of `Γ_{N,K}` gives a member only if its number of
cells is a multiple of `N`, and then it does. -/
theorem mem_young_iff {N K : ℕ} (hN : 2 ≤ N) (hK : 1 ≤ K) {x s : ℂˣ} (hxs : x ^ N = s⁻¹)
    (hx : IsPrimitiveRoot x (2 * N * (N + K))) {μ : YoungDiagram}
    (hμ : μ ∈ YoungDiagram.admissible N K) :
    reducedSubcategory ℂ N x s (obj' ℂ N x s μ) ↔ N ∣ μ.cells.card := by
  refine ⟨fun h => of_not_not fun hd =>
    not_mem_of_retract hN hK hxs hx hμ hd (Retract.refl _) h, fun hd => ?_⟩
  rw [mem_iff_sum_young hN hK hxs hx]
  let b : Bicone fun _ : Fin 1 => obj' ℂ N x s μ :=
    { pt := obj' ℂ N x s μ
      π := fun _ => 𝟙 _
      ι := fun _ => 𝟙 _
      ι_π := fun i j => by obtain rfl := Subsingleton.elim i j; simp }
  exact ⟨1, fun _ => ⟨μ, hμ, hd⟩, b, ⟨isBilimitOfTotal b (by simp [b])⟩, ⟨Iso.refl _⟩⟩

/-- For every rank, at the parameters of the source, the fundamental object is no member, nor is
its sum with the unit. -/
theorem not_mem_box {N K : ℕ} (hN : 2 ≤ N) (hK : 1 ≤ K) {x s : ℂˣ} (hxs : x ^ N = s⁻¹)
    (hx : IsPrimitiveRoot x (2 * N * (N + K))) (h1 : row 1 ∈ YoungDiagram.admissible N K) :
    ¬ reducedSubcategory ℂ N x s (obj' ℂ N x s (row 1)) ∧
      ∀ [HasBinaryBiproduct (obj' ℂ N x s ⊥) (obj' ℂ N x s (row 1))],
        ¬ reducedSubcategory ℂ N x s (obj' ℂ N x s ⊥ ⊞ obj' ℂ N x s (row 1)) := by
  have hd : ¬ N ∣ (row 1).cells.card := fun h => by
    rw [show (row 1).cells.card = 1 by decide, Nat.dvd_one] at h
    omega
  refine ⟨not_mem_of_retract hN hK hxs hx h1 hd (Retract.refl _), fun {_} => ?_⟩
  exact not_mem_of_retract hN hK hxs hx h1 hd ⟨biprod.inr, biprod.snd, by simp⟩

/-- A row of between one and three cells is in `Γ_{2,3}`. -/
theorem row_mem {a : ℕ} (ha : 1 ≤ a) (h3 : a ≤ 3) : row a ∈ YoungDiagram.admissible 2 3 := by
  refine ⟨?_, ?_⟩ <;> by_contra h
  · have h' : ((0, 3) : ℕ × ℕ) ∈ row a := YoungDiagram.mem_iff_lt_rowLen.2 (by omega)
    simp [row, YoungDiagram.mem_ofRowLens] at h'
    omega
  · have h' : ((1, 0) : ℕ × ℕ) ∈ row a := YoungDiagram.mem_iff_lt_colLen.2 (by omega)
    simp [row, YoungDiagram.mem_ofRowLens] at h'

/-- At `N = 2`, `K = 3` the row of two cells is a member and the rows of one and three are not. -/
theorem two_three {x s : ℂˣ} (hxs : x ^ 2 = s⁻¹) (hx : IsPrimitiveRoot x 20) :
    reducedSubcategory ℂ 2 x s (obj' ℂ 2 x s (row 2)) ∧
      ¬reducedSubcategory ℂ 2 x s (obj' ℂ 2 x s (row 1)) ∧
      ¬reducedSubcategory ℂ 2 x s (obj' ℂ 2 x s (row 3)) := by
  have h : ∀ a, 1 ≤ a → a ≤ 3 →
      (reducedSubcategory ℂ 2 x s (obj' ℂ 2 x s (row a)) ↔ 2 ∣ a) := fun a ha h3 => by
    rw [mem_young_iff (K := 3) le_rfl (by norm_num) hxs hx (μ := row a)]
    · interval_cases a <;> decide
    · exact row_mem ha h3
  exact ⟨(h 2 (by norm_num) (by norm_num)).2 (by norm_num),
    fun h1 => absurd ((h 1 le_rfl (by norm_num)).1 h1) (by norm_num),
    fun h1 => absurd ((h 3 (by norm_num) le_rfl).1 h1) (by norm_num)⟩

end Homfly.SUNSkeinCategory.ReducedTest

end
