import Canon.AlgebraicTopology.Quasicategory.FibrationCategory.FibrantObjects

universe u

open CategoryTheory Simplicial

namespace SSet

namespace FibrantObjectsSanity

variable {X : SSet.{u}}

/-- With the degenerate edges as fibrations, a vertex `x ≠ e` is not fibrant. -/
theorem not_isFibrantVertex_degenerate {x e : X _⦋0⦌} (hx : x ≠ e) :
    ¬ IsFibrantVertex (Set.range (X.σ 0)) e x := by
  rintro ⟨t, v, hv⟩
  have h1 := t.src_eq
  have h0 := t.tgt_eq
  rw [← hv] at h1 h0
  have a : X.δ 1 (X.σ 0 v) = v := (Edge.id v).src_eq
  have b : X.δ 0 (X.σ 0 v) = v := (Edge.id v).tgt_eq
  exact hx (h1.symm.trans (a.trans (b.symm.trans h0)))

/-- In the nerve of a category, a commutative triangle of morphisms gives a 2-simplex. -/
theorem nonempty_compStruct_of_comp {C : Type u} [Category.{u} C] {x₀ x₁ x₂ : (nerve C) _⦋0⦌}
    {a : Edge x₀ x₁} {b : Edge x₁ x₂} {c : Edge x₀ x₂}
    (h : nerve.homEquiv a ≫ nerve.homEquiv b = nerve.homEquiv c) :
    Nonempty (Edge.CompStruct a b c) := by
  obtain ⟨x₀, rfl⟩ := nerveEquiv.symm.surjective x₀
  obtain ⟨x₁, rfl⟩ := nerveEquiv.symm.surjective x₁
  obtain ⟨x₂, rfl⟩ := nerveEquiv.symm.surjective x₂
  obtain ⟨f, rfl⟩ := nerve.edgeMk_surjective a
  obtain ⟨g, rfl⟩ := nerve.edgeMk_surjective b
  obtain ⟨k, rfl⟩ := nerve.edgeMk_surjective c
  simp only [nerve.homEquiv_edgeMk] at h
  exact (nerve.nonempty_compStruct_iff _ _ _).2 h

/-- Agreement (Example 7.5.9, trivial homotopy theory): an ∞-category with a final object, maps to
it and all pull-backs, every map a weak equivalence and a fibration, is an ∞-category of fibrant
objects. -/
theorem isCategoryOfFibrantObjects_univ [Quasicategory X] {e : X _⦋0⦌} (he : IsHomTerminal X e)
    (hpb : ∀ ⦃x y y' : X _⦋0⦌⦄ (f : Edge x y) (v : Edge y' y), ∃ (x' : X _⦋0⦌) (f' : Edge x' y')
      (u : Edge x' x) (h : Edge x' y) (τ₁ : Edge.CompStruct f' v h) (τ₂ : Edge.CompStruct u f h),
      IsPullbackSquare τ₁ τ₂) (hto : ∀ x : X _⦋0⦌, Nonempty (Edge x e)) :
    (FibrationData.mk e Set.univ Set.univ).IsCategoryOfFibrantObjects where
  quasicategory := inferInstance
  isHomTerminal := he
  id_mem _ := trivial
  comp_mem := by intros; trivial
  exists_isPullbackSquare := by intro x y y' f v _ _ _ _; exact hpb f v
  mem_of_isPullbackSquare := by intros; trivial
  id_mem_weakEquivalences _ := trivial
  twoOutOfThree := by intros; exact ⟨fun _ _ => trivial, fun _ _ => trivial, fun _ _ => trivial⟩
  weakEquivalences_of_isPullbackSquare := by intros; trivial
  factorization := by
    intro x y f _
    exact ⟨x, Edge.id x, f, trivial, trivial, ⟨Edge.CompStruct.idComp f⟩⟩
  isFibrant x := ⟨(hto x).some, trivial⟩

/-- Non-instance: if the fibrations are only the identities (degenerate edges) and some vertex
differs from the final object, this is not an ∞-category of fibrant objects, whatever `W` is
(e.g. `N(Fin 2)` with `W` all maps is a fibration category, but `0` is not fibrant). -/
theorem not_isCategoryOfFibrantObjects_of_degenerate {x e : X _⦋0⦌} (hx : x ≠ e)
    (W : Set (X _⦋1⦌)) :
    ¬ (FibrationData.mk e W (Set.range (X.σ 0))).IsCategoryOfFibrantObjects :=
  fun h => not_isFibrantVertex_degenerate hx (h.isFibrant x)

/-- Non-instance (dual): if the cofibrations are only the identities and some vertex differs
from the initial object, this is not an ∞-category of cofibrant objects. -/
theorem not_isCategoryOfCofibrantObjects_of_degenerate {x e : X.op _⦋0⦌} (hx : x ≠ e)
    (W : Set (X.op _⦋1⦌)) :
    ¬ (FibrationData.mk e W (Set.range (X.op.σ 0))).IsCategoryOfCofibrantObjects :=
  not_isCategoryOfFibrantObjects_of_degenerate hx W

/-- Test (Example 7.5.9): `y --1--> y --(1,1)--> y × y` is a path object of `y` whenever the
diagonal `(1, 1)` is a fibration (e.g. all maps are fibrations) and `1_y` a weak equivalence. -/
theorem nonempty_pathObject_id {S : FibrationData X} {y pr : X _⦋0⦌} (fst snd : Edge pr y)
    (t : Edge y S.final) (h : Edge pr S.final) (τ₁ : Edge.CompStruct snd t h)
    (τ₂ : Edge.CompStruct fst t h) (hpb : IsPullbackSquare τ₁ τ₂) (diag : Edge y pr)
    (d₀ : Nonempty (Edge.CompStruct diag fst (.id y)))
    (d₁ : Nonempty (Edge.CompStruct diag snd (.id y)))
    (hW : (Edge.id y).edge ∈ S.weakEquivalences) (hF : diag.edge ∈ S.fibrations) :
    Nonempty (S.PathObject y) :=
  ⟨{ prod := pr, fst := fst, snd := snd, toFinal := t, prodToFinal := h, τ₁ := τ₁, τ₂ := τ₂,
     isPullbackSquare := hpb, P := y, ι := .id y, p := diag, p₀ := .id y, p₁ := .id y,
     diag := diag, p_fst := d₀, p_snd := d₁, diag_fst := d₀, diag_snd := d₁,
     ι_p := ⟨Edge.CompStruct.idComp diag⟩, ι_mem := hW, p_mem := hF }⟩

/-- Characterisation: in the nerve of a category, both `d₀` and `d₁` are retractions of `s`:
`d₀ ∘ s = 1_y = d₁ ∘ s`. -/
theorem pathObject_ι_p_nerve {C : Type u} [Category.{u} C] {S : FibrationData (nerve C)}
    {y : (nerve C) _⦋0⦌} (Q : S.PathObject y) :
    nerve.homEquiv Q.ι ≫ nerve.homEquiv Q.p₀ = 𝟙 _ ∧
      nerve.homEquiv Q.ι ≫ nerve.homEquiv Q.p₁ = 𝟙 _ := by
  obtain ⟨h₀⟩ := Q.p_fst
  obtain ⟨h₁⟩ := Q.p_snd
  obtain ⟨d₀⟩ := Q.diag_fst
  obtain ⟨d₁⟩ := Q.diag_snd
  obtain ⟨i⟩ := Q.ι_p
  constructor
  · rw [← nerve.homEquiv_comp h₀, ← Category.assoc, nerve.homEquiv_comp i,
      nerve.homEquiv_comp d₀]
    exact nerve.homEquiv_id _
  · rw [← nerve.homEquiv_comp h₁, ← Category.assoc, nerve.homEquiv_comp i,
      nerve.homEquiv_comp d₁]
    exact nerve.homEquiv_id _

/-- Non-instance: with no fibrations there is no path object (`(d₀, d₁)` must be a fibration). -/
theorem isEmpty_pathObject_of_fibrations_empty (e : X _⦋0⦌) (W : Set (X _⦋1⦌)) (y : X _⦋0⦌) :
    IsEmpty ((FibrationData.mk e W ∅).PathObject y) :=
  ⟨fun Q => by simpa using Q.p_mem⟩

/-- In the nerve of a category whose identities are trivial fibrations, every map is
path-homotopic to itself (`π = 1_x`, `h = s ∘ f`). -/
theorem pathHomotopic_refl_nerve {C : Type u} [Category.{u} C] {S : FibrationData (nerve C)}
    (hF : ∀ x, (Edge.id x).edge ∈ S.fibrations) (hW : ∀ x, (Edge.id x).edge ∈ S.weakEquivalences)
    {x y : (nerve C) _⦋0⦌} (Q : S.PathObject y) (f : Edge x y) :
    FibrationData.PathHomotopic Q f f := by
  have e := pathObject_ι_p_nerve Q
  refine ⟨x, Edge.id x, nerve.homEquiv.symm (nerve.homEquiv f ≫ nerve.homEquiv Q.ι), hF x, hW x,
    ⟨f, ?_, ⟨Edge.CompStruct.idComp f⟩⟩, ⟨f, ?_, ⟨Edge.CompStruct.idComp f⟩⟩⟩
  · exact nonempty_compStruct_of_comp (by rw [Equiv.apply_symm_apply, Category.assoc, e.1,
      Category.comp_id])
  · exact nonempty_compStruct_of_comp (by rw [Equiv.apply_symm_apply, Category.assoc, e.2,
      Category.comp_id])

/-- Non-instance: in the nerve of a category whose weak equivalences are isomorphisms, distinct
maps are never path-homotopic (path-homotopy uses both ends and a trivial fibration). -/
theorem eq_of_pathHomotopic_nerve {C : Type u} [Category.{u} C] {S : FibrationData (nerve C)}
    (hW : ∀ (a b : (nerve C) _⦋0⦌) (w : Edge a b), w.edge ∈ S.weakEquivalences →
      IsIso (nerve.homEquiv w))
    {x y : (nerve C) _⦋0⦌} (Q : S.PathObject y) {f₀ f₁ : Edge x y}
    (h : FibrationData.PathHomotopic Q f₀ f₁) : f₀ = f₁ := by
  obtain ⟨x', π, h, -, hπ, ⟨k, ⟨c₁⟩, ⟨c₂⟩⟩, ⟨k', ⟨c₃⟩, ⟨c₄⟩⟩⟩ := h
  have hι := hW _ _ Q.ι Q.ι_mem
  have hπi := hW _ _ π hπ
  obtain ⟨e₀, e₁⟩ := pathObject_ι_p_nerve Q
  have hp : nerve.homEquiv Q.p₀ = nerve.homEquiv Q.p₁ := by
    rw [← cancel_epi (nerve.homEquiv Q.ι), e₀, e₁]
  have s₀ := (nerve.homEquiv_comp c₁).trans (nerve.homEquiv_comp c₂).symm
  have s₁ := (nerve.homEquiv_comp c₃).trans (nerve.homEquiv_comp c₄).symm
  apply nerve.homEquiv.injective
  rw [← cancel_epi (nerve.homEquiv π), ← s₀, ← s₁, hp]

/-- Test (corrected, Example 7.5.9): if every object is fibrant, every map is a fibration and
identities are weak equivalences, the identity data (`R = 1`, `S(u) = x`, `σ(u) = q(u) = 1_x`,
`p(u) = u`) is a cleavage. -/
theorem nonempty_cleavage_id {S : FibrationData X} (hF : S.fibrations = Set.univ)
    (hW : ∀ x, (Edge.id x).edge ∈ S.weakEquivalences) (hf : ∀ x, S.IsFibrant x) :
    Nonempty S.Cleavage :=
  ⟨{ rep := fun x => x, toRep := fun x => Edge.id x, toRep_mem := hW, isFibrant_rep := hf,
     toRep_of_isFibrant := fun _ _ => rfl, spanObj := fun x _ _ => x,
     spanι := fun x _ _ => Edge.id x, spanFst := fun x _ _ => Edge.id x,
     spanSnd := fun _ _ u => u, spanι_mem := fun x _ _ => hW x,
     spanFst_mem := fun _ _ _ => by simp [hF], spanSnd_mem := fun _ _ _ => by simp [hF],
     spanι_spanFst := fun x _ _ => ⟨Edge.CompStruct.idCompId x⟩,
     spanι_spanSnd := fun _ _ u => ⟨u, ⟨Edge.CompStruct.idComp u⟩, ⟨Edge.CompStruct.compId u⟩⟩,
     spanFst_id := fun _ => rfl, spanSnd_id := fun _ => rfl }⟩

/-- Non-instance: if some object `x` has no map to any fibrant object, there is no cleavage
(the replacement `j_x : x ⟶ R(x)` must land in a fibrant object). -/
theorem isEmpty_cleavage_of_no_fibrant_target {S : FibrationData X} (x : X _⦋0⦌)
    (h : ∀ y, S.IsFibrant y → IsEmpty (Edge x y)) : IsEmpty S.Cleavage :=
  ⟨fun c => (h _ (c.isFibrant_rep x)).false (c.toRep x)⟩

/-- Characterisation (normalisation (a)): a cleavage does not move fibrant objects,
`R(x) = x` for `x` fibrant. -/
theorem cleavage_rep_of_isFibrant {S : FibrationData X} (c : S.Cleavage) {x : X _⦋0⦌}
    (hx : S.IsFibrant x) : c.rep x = x := by
  rw [← (c.toRep x).tgt_eq, c.toRep_of_isFibrant x hx]
  exact (Edge.id x).tgt_eq

end FibrantObjectsSanity

end SSet
