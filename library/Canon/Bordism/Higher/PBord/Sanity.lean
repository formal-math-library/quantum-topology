import Canon.Bordism.Higher.PBord
import Canon.Lemmas.Bordism.Higher.Cup
import Canon.Lemmas.AdditionalLemmas.PBordSegal.KanReplacement
import Canon.Lemmas.HigherCat.Strictification

/-!
# Tests for the space of bordisms embedded in `ℝ^r × ℝ^d`

The simplices of `HigherBord.PBordV r n d` are the families of bordisms, with their structure
maps.  Values: the space of `0`-dimensional bordisms in a point has two objects, the empty set
and the point.  Examples: the boxes, the cup as a `1`-morphism with empty source, and a path
from an interval to a longer one.  The simplicial structure maps select intervals and cut the
manifold, the spatial ones take fibres; every member of a family is an object.  Bordisms glue
along common intervals in every direction: their families form a `d`-fold Segal space.
Non-example: the whole line is not an object.
-/

namespace HigherBord

namespace PBordVSanity

open CategoryTheory Opposite Simplicial

variable {r n d : ℕ} {K : (Fin d → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ}

/-! ### Values -/

/-- The space of `0`-dimensional bordisms embedded in a point, with no box directions, has
exactly two objects: the empty set and the point. -/
theorem card_point (K : (Fin 0 → SimplexCategory)ᵒᵖ) :
    Nat.card (((PBordV 0 0 0).obj K).obj (op ⦋0⦌)) = 2 := by
  rw [Nat.card_eq_two_iff]
  let I : ∀ i : Fin 0, IntSimplex (K.unop i).len 0 := fun i => i.elim0
  have hne : PBordSimplex.empty 0 0 I ≠ PBordSimplex.box I := by
    intro h
    have hmem : ((0, 0, ExtSimplex.vertex 0) : Total 0 0 0) ∈ (PBordSimplex.box I).M := by
      rw [PBordSimplex.box_M]
      exact fun i => i.elim0
    rw [← h, PBordSimplex.empty_M] at hmem
    exact hmem
  refine ⟨PBordSimplex.empty 0 0 I, PBordSimplex.box I, hne, ?_⟩
  refine Set.eq_univ_of_forall fun σ => ?_
  have hI : σ.I = I := funext fun i => i.elim0
  rcases Set.eq_empty_or_nonempty σ.M with hM | ⟨x, hx⟩
  · exact Or.inl (PBordSimplex.ext hI (hM.trans (PBordSimplex.empty_M 0 0 I).symm))
  · refine Or.inr (PBordSimplex.ext hI ?_)
    rw [PBordSimplex.box_M]
    ext y
    exact ⟨fun _ i => i.elim0, fun _ => Subsingleton.elim x y ▸ hx⟩

/-- The objects, and all simplices with one interval in each direction, of the space of
`n`-dimensional bordisms in `d > n` box directions are empty. -/
theorem M_eq_empty_of_lt (σ : ((PBordV r n d).obj (op fun _ => ⦋0⦌)).obj L) (h : n < d) :
    σ.M = ∅ :=
  PBordSimplex.eq_empty_of_lt σ h

/-! ### Examples -/

/-- The boxes: for any intervals, the family of open boxes that they span is a family of
`d`-dimensional bordisms in `ℝ^0 × ℝ^d`. -/
theorem exists_box (I : ∀ i : Fin d, IntSimplex (K.unop i).len L.unop.len) :
    ∃ σ : ((PBordV 0 d d).obj K).obj L, σ.I = I ∧ σ.M = Prod.snd ⁻¹' boxFamily I :=
  ⟨PBordSimplex.box I, rfl, PBordSimplex.box_M I⟩

/-- The cup, the arc `t = 1/2 + 2 v^2`, `t < 1` in the plane, with the intervals
`[0, 1/4] ≤ [3/4, 1]`, is a `1`-morphism of the space of `1`-dimensional bordisms embedded in
`ℝ × ℝ`; its source is empty and its target is the part of the cup above the level `3/4`, two
arcs. -/
theorem exists_cup :
    ∃ σ : ((PBordV 1 1 1).obj (op fun _ => ⦋1⦌)).obj (op ⦋0⦌),
      σ.M = {x | x.2.1 0 = 1 / 2 + 2 * x.1 0 ^ 2 ∧ x.2.1 0 < 1} ∧
      (((PBordV 1 1 1).map (Quiver.Hom.op fun _ => SimplexCategory.δ 1 :
        op (fun _ : Fin 1 => ⦋1⦌) ⟶ op fun _ => ⦋0⦌)).app (op ⦋0⦌) σ).M = ∅ ∧
      (((PBordV 1 1 1).map (Quiver.Hom.op fun _ => SimplexCategory.δ 0 :
        op (fun _ : Fin 1 => ⦋1⦌) ⟶ op fun _ => ⦋0⦌)).app (op ⦋0⦌) σ).M =
          {x | x ∈ σ.M ∧ 3 / 4 < x.2.1 0} := by
  refine ⟨PBordSimplex.cup, rfl, ?_, ?_⟩
  · refine Set.eq_empty_of_forall_notMem ?_
    rintro x ⟨hx, hbox⟩
    have h1 : x.2.1 0 = 1 / 2 + 2 * x.1 0 ^ 2 := hx.1
    have h2 : x.2.1 0 < 1 / 4 := (hbox 0).2
    nlinarith [sq_nonneg (x.1 0)]
  · ext x
    constructor
    · rintro ⟨hx, hbox⟩
      exact ⟨hx, (hbox 0).1⟩
    · rintro ⟨hx, h34⟩
      refine ⟨hx, fun i => ?_⟩
      rw [Fin.fin_one_eq_zero i]
      exact ⟨h34, hx.2⟩

/-! ### Structure maps -/

/-- A simplicial structure map selects, in each direction, the intervals named by the map, and
keeps the part of the manifold over the box that the selected intervals span. -/
theorem map_app {K' : (Fin d → SimplexCategory)ᵒᵖ} (g : K ⟶ K')
    (σ : ((PBordV r n d).obj K).obj L) :
    (∀ i, (((PBordV r n d).map g).app L σ).I i = (σ.I i).reindex (g.unop i).toOrderHom) ∧
      (((PBordV r n d).map g).app L σ).M =
        {x | x ∈ σ.M ∧ x.2 ∈ boxFamily (((PBordV r n d).map g).app L σ).I} :=
  ⟨fun _ => rfl, rfl⟩

/-- The simplicial structure maps send boxes to boxes: the box spanned by the selected
intervals. -/
theorem map_box {K' : (Fin d → SimplexCategory)ᵒᵖ} (g : K ⟶ K')
    (σ : ((PBordV 0 d d).obj K).obj L) (hσ : σ.M = Prod.snd ⁻¹' boxFamily σ.I) :
    (((PBordV 0 d d).map g).app L σ).M =
      Prod.snd ⁻¹' boxFamily (((PBordV 0 d d).map g).app L σ).I := by
  change σ.M ∩ Prod.snd ⁻¹' boxFamily (fun i => (σ.I i).reindex (g.unop i).toOrderHom) = _
  rw [hσ]
  exact Set.inter_eq_right.2 (Set.preimage_mono (boxFamily_reindex_subset σ.I _))

/-- A spatial structure map pulls the family back: the member of the new family over a point
`s` of the extended simplex is the member of the old family over the image of `s`, with the
intervals there. -/
theorem obj_map {L' : SimplexCategoryᵒᵖ} (f : L ⟶ L') (σ : ((PBordV r n d).obj K).obj L) :
    (∀ i j s, ((((PBordV r n d).obj K).map f σ).I i).a j s =
        (σ.I i).a j (ExtSimplex.map f.unop.toOrderHom s)) ∧
      (∀ i j s, ((((PBordV r n d).obj K).map f σ).I i).b j s =
        (σ.I i).b j (ExtSimplex.map f.unop.toOrderHom s)) ∧
      (((PBordV r n d).obj K).map f σ).M =
        {y | (y.1, y.2.1, ExtSimplex.map f.unop.toOrderHom y.2.2) ∈ σ.M} :=
  ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, rfl⟩

/-- The `j`-th vertex of an `l`-simplex is the member of the family over the `j`-th vertex of
the extended simplex. -/
theorem map_const {l : ℕ} (σ : ((PBordV r n d).obj K).obj (op ⦋l⦌)) (j : Fin (l + 1)) :
    (((PBordV r n d).obj K).map (SimplexCategory.const ⦋0⦌ ⦋l⦌ j).op σ).M =
      {y | (y.1, y.2.1, ExtSimplex.vertex j) ∈ σ.M} := by
  ext y
  change (y.1, y.2.1, ExtSimplex.map _ y.2.2) ∈ σ.M ↔ _
  rw [Subsingleton.elim y.2.2 (ExtSimplex.vertex 0), ExtSimplex.map_vertex]
  rfl

/-- A path: the intervals `(0, 1 + s^2)`, `s` the second coordinate of the extended `1`-simplex,
form a `1`-simplex of the space of `1`-dimensional bordisms, a path from the interval `(0, 1)`
to the interval `(0, 2)`: a bordism and the same bordism with a piece of its end cut off are
joined by a path. -/
theorem exists_path :
    ∃ σ : ((PBordV 0 1 1).obj (op fun _ => ⦋0⦌)).obj (op ⦋1⦌),
      (((PBordV 0 1 1).obj (op fun _ => ⦋0⦌)).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op σ).M =
        {y | 0 < y.2.1 0 ∧ y.2.1 0 < 1} ∧
      (((PBordV 0 1 1).obj (op fun _ => ⦋0⦌)).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op σ).M =
        {y | 0 < y.2.1 0 ∧ y.2.1 0 < 2} := by
  let I : ∀ _ : Fin 1, IntSimplex 0 1 := fun _ =>
    { a := fun _ _ => 0
      b := fun _ s => 1 + s.1 1 * s.1 1
      smooth_a := fun _ => ExtSimplex.isSmooth_const _
      smooth_b := fun _ => (ExtSimplex.isSmooth_const 1).add
        ((ExtSimplex.isSmooth_coord 1).mul (ExtSimplex.isSmooth_coord 1))
      lt := fun _ s => by nlinarith [mul_self_nonneg (s.1 1)]
      a_mono := fun _ _ _ _ => le_rfl
      b_mono := fun _ _ _ _ => le_rfl }
  have hmem : ∀ (j : Fin 2) (y : Total 0 1 0),
      (y.1, y.2.1, ExtSimplex.vertex j) ∈ (PBordSimplex.box I).M ↔
        0 < y.2.1 0 ∧ y.2.1 0 < 1 + (ExtSimplex.vertex j).1 1 * (ExtSimplex.vertex j).1 1 := by
    intro j y
    rw [PBordSimplex.box_M]
    exact ⟨fun h => h 0, fun h i => by rw [Fin.fin_one_eq_zero i]; exact h⟩
  have hconst := map_const (r := 0) (n := 1) (d := 1) (K := op fun _ => ⦋0⦌) (l := 1)
    (PBordSimplex.box I)
  refine ⟨PBordSimplex.box I, (hconst 0).trans ?_, (hconst 1).trans ?_⟩
  · ext y
    rw [Set.mem_ofPred_eq, hmem]
    simp [ExtSimplex.vertex]
  · ext y
    rw [Set.mem_ofPred_eq, hmem]
    simp only [ExtSimplex.vertex, Pi.single_eq_same, mul_one, Set.mem_ofPred_eq]
    norm_num

/-- The member of a family over any point `s` of the extended simplex is an object, with the
intervals at `s`. -/
theorem exists_fibre (σ : ((PBordV r n d).obj K).obj L) (s : ExtSimplex L.unop.len) :
    ∃ τ : ((PBordV r n d).obj K).obj (op ⦋0⦌),
      (∀ i j t, (τ.I i).a j t = (σ.I i).a j s ∧ (τ.I i).b j t = (σ.I i).b j s) ∧
        τ.M = {y | (y.1, y.2.1, s) ∈ σ.M} :=
  PBordSimplex.exists_fibre σ s

/-- The space does not depend on the linear coordinates of `V = ℝ^r`: a linear automorphism of
`V` carries simplices to simplices, with the same intervals. -/
theorem exists_image_linearEquiv (σ : ((PBordV r n d).obj K).obj L)
    (A : (Fin r → ℝ) ≃L[ℝ] (Fin r → ℝ)) :
    ∃ τ : ((PBordV r n d).obj K).obj L, τ.I = σ.I ∧ τ.M = {x | (A.symm x.1, x.2) ∈ σ.M} :=
  PBordSimplex.exists_image_linearEquiv σ A

/-! ### The strict Segal condition -/

/-- Gluing, the strict Segal condition in one cutting direction: two families of composable
bordisms, with `p + 1` and with `q + 1` intervals, the last interval of the first being the first
interval of the second and the two manifolds agreeing over it, are the front and the back part
of exactly one family with `p + q + 1` intervals. -/
theorem existsUnique_glue (p q : ℕ) (σ₁ : ((PBordV r n 1).obj (op fun _ => ⦋p⦌)).obj L)
    (σ₂ : ((PBordV r n 1).obj (op fun _ => ⦋q⦌)).obj L)
    (h : ((PBordV r n 1).map (Quiver.Hom.op fun _ => SimplexCategory.const ⦋0⦌ ⦋p⦌ (Fin.last p) :
          op (fun _ : Fin 1 => ⦋p⦌) ⟶ op fun _ => ⦋0⦌)).app L σ₁ =
        ((PBordV r n 1).map (Quiver.Hom.op fun _ => SimplexCategory.const ⦋0⦌ ⦋q⦌ 0 :
          op (fun _ : Fin 1 => ⦋q⦌) ⟶ op fun _ => ⦋0⦌)).app L σ₂) :
    ∃! σ : ((PBordV r n 1).obj (op fun _ => ⦋p + q⦌)).obj L,
      ((PBordV r n 1).map
          (Quiver.Hom.op fun _ => SimplexCategory.subinterval 0 p (by omega) :
            op (fun _ : Fin 1 => ⦋p + q⦌) ⟶ op fun _ => ⦋p⦌)).app L σ = σ₁ ∧
        ((PBordV r n 1).map (Quiver.Hom.op fun _ => SimplexCategory.subinterval p q le_rfl :
            op (fun _ : Fin 1 => ⦋p + q⦌) ⟶ op fun _ => ⦋q⦌)).app L σ = σ₂ := by
  obtain ⟨σ, ⟨⟨hf, hfM⟩, ⟨hb, hbM⟩⟩, huniq⟩ := PBordSimplex.existsUnique_glue
    (SimplexCategory.const ⦋0⦌ ⦋p⦌ (Fin.last p)).toOrderHom
    (SimplexCategory.const ⦋0⦌ ⦋q⦌ 0).toOrderHom
    (SimplexCategory.subinterval (n := p + q) 0 p (by omega)).toOrderHom
    (SimplexCategory.subinterval (n := p + q) p q le_rfl).toOrderHom
    rfl rfl (fun j => rfl) (fun j => rfl) σ₁ σ₂
    (congrArg PBordSimplex.I h) (congrArg PBordSimplex.M h)
  refine ⟨σ, ⟨PBordSimplex.ext hf hfM, PBordSimplex.ext hb hbM⟩, ?_⟩
  rintro τ ⟨h1, h2⟩
  exact huniq τ ⟨⟨congrArg PBordSimplex.I h1, congrArg PBordSimplex.M h1⟩,
    ⟨congrArg PBordSimplex.I h2, congrArg PBordSimplex.M h2⟩⟩

/-- The embedded bordisms form a `d`-uple Segal space: without parameters and with discrete levels,
they glue along common intervals in each of the `d` directions. -/
theorem isNUpleSegal_vertices (r n d : ℕ) :
    HigherCat.IsNUpleSegal
      (PBordV r n d ⋙ (evaluation _ _).obj (op ⦋0⦌) ⋙ HigherCat.discrete) :=
  AdditionalLemmas.PBordSegal.isNUpleSegal_vertices r n d

/-- The smooth families of embedded bordisms form a `d`-fold Segal space, once their levels are
replaced by weakly equivalent Kan complexes. -/
theorem isNFoldSegal_kanReplacement (r n d : ℕ) :
    HigherCat.IsNFoldSegal (PBordV r n d ⋙ HigherCat.kanReplacement) :=
  AdditionalLemmas.PBordSegal.isNFoldSegal_of_isWeakEquivalence
    (φ := Functor.whiskerLeft (PBordV r n d) HigherCat.kanReplacementUnit)
    (fun _ => HigherCat.isWeakEquivalence_kanReplacementUnit_app _)
    fun _ => HigherCat.kanComplex_kanReplacement_obj _

/-! ### Non-examples -/

/-- The whole line is not an object of the space of bordisms embedded in `ℝ`: the manifolds are
closed, so bounded. -/
theorem not_exists_univ (n : ℕ) (K : (Fin 0 → SimplexCategory)ᵒᵖ) :
    ¬ ∃ σ : ((PBordV 1 n 0).obj K).obj (op ⦋0⦌), σ.M = Set.univ := by
  rintro ⟨σ, hσ⟩
  have hb : Bornology.IsBounded (Prod.fst '' σ.M) := σ.isBounded
  have hu : Prod.fst '' σ.M = Set.univ :=
    Set.eq_univ_of_forall fun v => ⟨(v, 0, ExtSimplex.vertex 0), hσ ▸ Set.mem_univ _, rfl⟩
  rw [hu] at hb
  exact NormedSpace.unbounded_univ ℝ (Fin 1 → ℝ) hb

end PBordVSanity

end HigherBord
