import Canon.Lemmas.ComplementaryLemmas.CategoricalEquivalence
import Canon.Lemmas.ComplementaryLemmas.CompositionMap.Fan
import Canon.Lemmas.InfinityCat.TrivialFibrationSpan

/-!
# Composition with an edge of a quasicategory

Let `f : x ⟶ y` be an edge of a quasicategory `X` and `z` a vertex.  Composition with `f` is a map
`φ : Hom^L_X(y, z) ⟶ Hom^L_X(x, z)` together with simplices `σ g` of `X`, natural in `g`, with
first edge `f`, with `g` as the face opposite to the first vertex and with `φ g` as the face
opposite to the second one.  Such a map exists, as the simplices with first edge `f` form a trivial
fibration over `Hom^L_X(y, z)`.  For the same reason two of them are naturally equivalent.  If `f`
is invertible, they are equivalences.

All this is shown for full subcomplexes `S` and `T` of the two mapping spaces that correspond under
composition with `f`, such as the whole mapping spaces.

## Main results

* `ComplementaryLemmas.CompositionMap.exists_isComposition`: composition with `f` exists.
* `ComplementaryLemmas.CompositionMap.IsComposition.areNaturallyEquivalent`: it is unique up to natural
  equivalence.
* `ComplementaryLemmas.CompositionMap.IsComposition.isCategoricalEquivalence_iff`: whether it is an
  equivalence does not depend on the choice.
* `ComplementaryLemmas.CompositionMap.IsComposition.isCategoricalEquivalence`: it is one if `f` is
  invertible.
-/

universe u

open CategoryTheory Simplicial Opposite SSet SimplexCategory

noncomputable section

namespace ComplementaryLemmas.CompositionMap

/-- A trivial fibration restricts to one over a part of its target. -/
theorem trivialFibrations_restrict {E B : SSet.{u}} {p : E ⟶ B} (hp : trivialFibrations p)
    {R : E.Subcomplex} {S : B.Subcomplex} (h : S.preimage p ≤ R) {q : (R : SSet.{u}) ⟶ S}
    (hq : q ≫ S.ι = R.ι ≫ p) : trivialFibrations q := by
  intro A A' i hi
  constructor
  intro u v sq
  have := hp i hi
  have sq' : CommSq (u ≫ R.ι) i p (v ≫ S.ι) := ⟨by
    rw [Category.assoc, ← hq, ← Category.assoc, sq.w, Category.assoc]⟩
  have hl : Subcomplex.range sq'.lift ≤ R := by
    refine le_trans ?_ h
    rintro n _ ⟨a, rfl⟩
    exact (congrArg (fun g : A' ⟶ B ↦ g.app n a ∈ S.obj n) sq'.fac_right).mpr (v.app n a).2
  refine ⟨⟨{ l := Subcomplex.lift sq'.lift hl, fac_left := ?_, fac_right := ?_ }⟩⟩
  · rw [← cancel_mono R.ι, Category.assoc, Subcomplex.lift_ι, sq'.fac_left]
  · rw [← cancel_mono S.ι, Category.assoc, hq, Subcomplex.lift_ι_assoc, sq'.fac_right]

/-- A subcomplex is full if it contains each simplex with all its vertices. -/
def IsFull {K : SSet.{u}} (S : K.Subcomplex) : Prop :=
  ∀ ⦃n : SimplexCategoryᵒᵖ⦄ (s : K.obj n),
    (∀ v : ⦋0⦌ ⟶ n.unop, K.map v.op s ∈ S.obj (op ⦋0⦌)) → s ∈ S.obj n

/-- The whole simplicial set is full. -/
theorem isFull_top {K : SSet.{u}} : IsFull (⊤ : K.Subcomplex) :=
  fun _ _ _ ↦ trivial

/-- A full subcomplex of a quasicategory is a quasicategory. -/
theorem IsFull.quasicategory {K : SSet.{u}} [Quasicategory K] {S : K.Subcomplex} (hS : IsFull S) :
    Quasicategory (S : SSet.{u}) := by
  have h : S = InfinityCat.fullSubcomplex K {v | v ∈ S.obj (op ⦋0⦌)} :=
    le_antisymm (by intro n s hs v; exact S.map v.op hs) fun n s hs ↦ hS s hs
  rw [h]
  infer_instance

variable {X : SSet.{u}} {x y z : X _⦋0⦌}

/-- `φ` is composition with `f`, by the simplices `σ`: the simplex `σ g` has first edge `f`, the
face opposite to its first vertex is `g`, and the face opposite to its second vertex is `φ g`. -/
def IsComposition {S : (homL X y z : SSet.{u}).Subcomplex} {T : (homL X x z : SSet.{u}).Subcomplex}
    (f : X _⦋1⦌) (φ : (S : SSet.{u}) ⟶ T) (σ : (S : SSet.{u}) ⟶ (addBottom ⋙ addBottom).op ⋙ X) :
    Prop :=
  ∀ (n : ℕ) (g : (S : SSet.{u}) _⦋n⦌),
    X.map (SimplexCategory.mkOfLe 0 1 (Fin.zero_le _)).op (σ.app _ g : X _⦋n + 2⦌) = f ∧
      X.δ 0 (σ.app _ g : X _⦋n + 2⦌) = g.1.1 ∧ X.δ 1 (σ.app _ g : X _⦋n + 2⦌) = (φ.app _ g).1.1

section

variable {f : X _⦋1⦌} {S : (homL X (X.δ 0 f) z : SSet.{u}).Subcomplex}
  {T : (homL X (X.δ 1 f) z : SSet.{u}).Subcomplex}

/-- If the composites of `f` with the vertices of `S` lie in `T`, so do the composites of `f` with
all the simplices of `S`. -/
theorem preimage_le (hT : IsFull T)
    (hST : ∀ (t : X _⦋2⦌) (g : (homL X (X.δ 0 f) z : SSet.{u}) _⦋0⦌)
      (h : (homL X (X.δ 1 f) z : SSet.{u}) _⦋0⦌), X.δ 2 t = f → X.δ 0 t = g.1 → X.δ 1 t = h.1 →
        g ∈ S.obj (op ⦋0⦌) → h ∈ T.obj (op ⦋0⦌)) :
    S.preimage (face f z 0) ≤ T.preimage (face f z 1) := by
  intro n s hs
  refine hT _ fun v ↦ ?_
  rw [← NatTrans.naturality_apply]
  let s' : (fan f z : SSet.{u}) _⦋0⦌ := (fan f z : SSet.{u}).map v.op s
  refine hST s'.1 ((face f z 0).app _ s') _ ?_ rfl rfl ?_
  · refine Eq.trans ?_ s'.2.1
    exact congrArg (fun g : ⦋1⦌ ⟶ ⦋2⦌ ↦ X.map g.op s'.1) (Hom.ext_one_left _ _ rfl rfl)
  · rw [NatTrans.naturality_apply]
    exact S.map v.op hs

/-- If only the vertices of `S` have composites with `f` in `T`, the same holds for all
simplices. -/
theorem preimage_ge (hS : IsFull S)
    (hST : ∀ (t : X _⦋2⦌) (g : (homL X (X.δ 0 f) z : SSet.{u}) _⦋0⦌)
      (h : (homL X (X.δ 1 f) z : SSet.{u}) _⦋0⦌), X.δ 2 t = f → X.δ 0 t = g.1 → X.δ 1 t = h.1 →
        h ∈ T.obj (op ⦋0⦌) → g ∈ S.obj (op ⦋0⦌)) :
    T.preimage (face f z 1) ≤ S.preimage (face f z 0) := by
  intro n s hs
  refine hS _ fun v ↦ ?_
  rw [← NatTrans.naturality_apply]
  let s' : (fan f z : SSet.{u}) _⦋0⦌ := (fan f z : SSet.{u}).map v.op s
  refine hST s'.1 _ ((face f z 1).app _ s') ?_ rfl rfl ?_
  · refine Eq.trans ?_ s'.2.1
    exact congrArg (fun g : ⦋1⦌ ⟶ ⦋2⦌ ↦ X.map g.op s'.1) (Hom.ext_one_left _ _ rfl rfl)
  · rw [NatTrans.naturality_apply]
    exact T.map v.op hs

variable (hle : S.preimage (face f z 0) ≤ T.preimage (face f z 1))

/-- The map that leaves out the second vertex of the simplices with first edge `f` over `S`. -/
def secondFace : (S.preimage (face f z 0) : SSet.{u}) ⟶ T :=
  Subcomplex.homOfLE hle ≫ T.fromPreimage (face f z 1)

/-- A section of the projection to `S` gives composition with `f`. -/
theorem isComposition_of_section {l : (S : SSet.{u}) ⟶ S.preimage (face f z 0)}
    (hl : l ≫ S.fromPreimage (face f z 0) = 𝟙 _) :
    IsComposition f (l ≫ secondFace hle) (l ≫ (S.preimage (face f z 0)).ι ≫ (fan f z).ι) := by
  refine fun n g ↦ ⟨?_, ?_, rfl⟩
  · refine Eq.trans ?_ (l.app (op ⦋n⦌) g).1.2.1
    exact congrArg (fun g' : ⦋1⦌ ⟶ ⦋n + 2⦌ ↦ X.map g'.op (l.app (op ⦋n⦌) g).1.1) rfl
  · exact congrArg (fun k : (S : SSet.{u}) ⟶ S ↦ (k.app (op ⦋n⦌) g).1.1) hl

/-- Composition with `f` comes from a section. -/
theorem exists_section {φ : (S : SSet.{u}) ⟶ T}
    {σ : (S : SSet.{u}) ⟶ (addBottom ⋙ addBottom).op ⋙ X} (h : IsComposition f φ σ) :
    ∃ l : (S : SSet.{u}) ⟶ S.preimage (face f z 0),
      l ≫ S.fromPreimage (face f z 0) = 𝟙 _ ∧ l ≫ secondFace hle = φ := by
  have hσ : Subcomplex.range σ ≤ fan f z := by
    rintro ⟨n⟩ _ ⟨g, rfl⟩
    obtain ⟨h₁, h₂, -⟩ := h n.len g
    refine ⟨h₁, ?_⟩
    refine (Functor.map_comp_apply X (δ (0 : Fin (n.len + 3))).op _ _).trans ?_
    exact (congrArg (X.map (δ (0 : Fin (n.len + 2))).op) h₂).trans g.1.2.2
  have h₀ (n : SimplexCategory) (g : (S : SSet.{u}).obj (op n)) :
      (face f z 0).app (op n) ((Subcomplex.lift σ hσ).app (op n) g) = g.1 :=
    Subtype.ext (h n.len g).2.1
  refine ⟨Subcomplex.lift (Subcomplex.lift σ hσ) ?_, ?_, ?_⟩
  · rintro ⟨n⟩ _ ⟨g, rfl⟩
    exact (congrArg (· ∈ S.obj (op n)) (h₀ n g)).mpr g.2
  · ext ⟨n⟩ g
    exact Subtype.ext (h₀ n g)
  · ext ⟨n⟩ g
    exact Subtype.ext (Subtype.ext (h n.len g).2.2)

end

section

variable [Quasicategory X] {f : X _⦋1⦌} {S : (homL X y z : SSet.{u}).Subcomplex}
  {T : (homL X x z : SSet.{u}).Subcomplex}

/-- **Composition with an edge exists.** -/
theorem exists_isComposition (hx : X.δ 1 f = x) (hy : X.δ 0 f = y) (hT : IsFull T)
    (hST : ∀ (t : X _⦋2⦌) (g : (homL X y z : SSet.{u}) _⦋0⦌) (h : (homL X x z : SSet.{u}) _⦋0⦌),
      X.δ 2 t = f → X.δ 0 t = g.1 → X.δ 1 t = h.1 → g ∈ S.obj (op ⦋0⦌) → h ∈ T.obj (op ⦋0⦌)) :
    ∃ (φ : (S : SSet.{u}) ⟶ T) (σ : (S : SSet.{u}) ⟶ (addBottom ⋙ addBottom).op ⋙ X),
      IsComposition f φ σ := by
  subst hx hy
  obtain ⟨l, hl⟩ := exists_section_of_trivialFibrations (trivialFibrations_restrict
    (trivialFibrations_face_zero f z) le_rfl (Subcomplex.fromPreimage_ι S (face f z 0)))
  exact ⟨_, _, isComposition_of_section (preimage_le hT hST) hl⟩

variable {φ φ' : (S : SSet.{u}) ⟶ T} {σ σ' : (S : SSet.{u}) ⟶ (addBottom ⋙ addBottom).op ⋙ X}

/-- **Composition with an edge is unique up to natural equivalence.** -/
theorem IsComposition.areNaturallyEquivalent (hx : X.δ 1 f = x) (hy : X.δ 0 f = y) (hT : IsFull T)
    (hST : ∀ (t : X _⦋2⦌) (g : (homL X y z : SSet.{u}) _⦋0⦌) (h : (homL X x z : SSet.{u}) _⦋0⦌),
      X.δ 2 t = f → X.δ 0 t = g.1 → X.δ 1 t = h.1 → g ∈ S.obj (op ⦋0⦌) → h ∈ T.obj (op ⦋0⦌))
    (h : IsComposition f φ σ) (h' : IsComposition f φ' σ') :
    InfinityCat.AreNaturallyEquivalent φ φ' := by
  subst hx hy
  obtain ⟨l, hl, rfl⟩ := exists_section (preimage_le hT hST) h
  obtain ⟨l', hl', rfl⟩ := exists_section (preimage_le hT hST) h'
  exact (InfinityCat.areNaturallyEquivalent_of_comp_eq (trivialFibrations_restrict
    (trivialFibrations_face_zero f z) le_rfl (Subcomplex.fromPreimage_ι S (face f z 0)))
    (hl.trans hl'.symm)).comp_right _

/-- Whether composition with an edge is an equivalence does not depend on the choice of the
composites. -/
theorem IsComposition.isCategoricalEquivalence_iff (hx : X.δ 1 f = x) (hy : X.δ 0 f = y)
    (hS : IsFull S) (hT : IsFull T)
    (hST : ∀ (t : X _⦋2⦌) (g : (homL X y z : SSet.{u}) _⦋0⦌) (h : (homL X x z : SSet.{u}) _⦋0⦌),
      X.δ 2 t = f → X.δ 0 t = g.1 → X.δ 1 t = h.1 → g ∈ S.obj (op ⦋0⦌) → h ∈ T.obj (op ⦋0⦌))
    (h : IsComposition f φ σ) (h' : IsComposition f φ' σ') :
    IsCategoricalEquivalence φ ↔ IsCategoricalEquivalence φ' := by
  have := hS.quasicategory
  have := hT.quasicategory
  have e := h.areNaturallyEquivalent hx hy hT hST h'
  rw [isCategoricalEquivalence_iff_isEquivalence, isCategoricalEquivalence_iff_isEquivalence]
  exact ⟨fun i ↦ i.of_areNaturallyEquivalent e, fun i ↦ i.of_areNaturallyEquivalent e.symm⟩

/-- **Composition with an invertible edge is an equivalence.** -/
theorem IsComposition.isCategoricalEquivalence (hx : X.δ 1 f = x) (hy : X.δ 0 f = y)
    (hf : X.IsInvertibleEdge f) (hS : IsFull S) (hT : IsFull T)
    (hST : ∀ (t : X _⦋2⦌) (g : (homL X y z : SSet.{u}) _⦋0⦌) (h : (homL X x z : SSet.{u}) _⦋0⦌),
      X.δ 2 t = f → X.δ 0 t = g.1 → X.δ 1 t = h.1 → (g ∈ S.obj (op ⦋0⦌) ↔ h ∈ T.obj (op ⦋0⦌)))
    (h : IsComposition f φ σ) : IsCategoricalEquivalence φ := by
  subst hx hy
  have := hS.quasicategory
  have := hT.quasicategory
  have hle := preimage_le hT fun t g h h₂ h₀ h₁ ↦ (hST t g h h₂ h₀ h₁).1
  have hge := preimage_ge hS fun t g h h₂ h₀ h₁ ↦ (hST t g h h₂ h₀ h₁).2
  obtain ⟨l, hl, rfl⟩ := exists_section hle h
  have h₀ := trivialFibrations_restrict (trivialFibrations_face_zero f z) le_rfl
    (Subcomplex.fromPreimage_ι S (face f z 0))
  have h₁ := trivialFibrations_restrict (trivialFibrations_face_one z hf) hge
    (q := secondFace hle) rfl
  exact isCategoricalEquivalence_iff_isEquivalence.2 ((InfinityCat.isEquivalence_spanMap h₀
    h₁).of_areNaturallyEquivalent (InfinityCat.areNaturallyEquivalent_spanMap h₀ l hl))

end

end ComplementaryLemmas.CompositionMap
