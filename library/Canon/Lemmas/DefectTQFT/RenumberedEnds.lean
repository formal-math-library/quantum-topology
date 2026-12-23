/-
The relative state sum of a triangulated cobordism with renumbered ends.
-/
import Canon.DefectTQFT.RelativeStateSum

/-!
# The relative state sum with renumbered ends

The numbering of the vertices of a triangulated surface matters for a state sum through the
directions of the edges only.

## Main definitions

* `DefectTQFT.Colouring.rename`: the colourings of a complex with renamed vertices.

## Main results

* `DefectTQFT.relativeStateSum_rename`: the relative state sum of a triangulated cobordism does not
  depend on the numbering of its ends.
-/

open CategoryTheory MonoidalCategory PreAbstractSimplicialComplex

universe u v u₁ w'

noncomputable section

namespace DefectTQFT

section Rename

variable {U U' : Type} [LinearOrder U] [LinearOrder U'] {K : PreAbstractSimplicialComplex U}
  {K' : PreAbstractSimplicialComplex U'} {π : U ≃ U'}
  (hπ : ∀ a b, a < b → {a, b} ∈ K.faces → π a < π b)
  (hK : ∀ s : Finset U, s.map π.toEmbedding ∈ K'.faces ↔ s ∈ K.faces)

include hπ in
/-- A bijection that keeps the order on the edges reflects it there. -/
theorem lt_of_apply_lt {a b : U} (hab : π a < π b) (h : {a, b} ∈ K.faces) : a < b :=
  (lt_trichotomy a b).resolve_right fun h' => h'.elim (fun e => hab.ne (congrArg π e))
    fun h' => hab.not_gt (hπ b a h' (Finset.pair_comm a b ▸ h))

/-- The edges of a complex with renamed vertices. -/
def renameEdge : K.OrdEdge ≃ K'.OrdEdge where
  toFun e := ⟨(π e.1.1, π e.1.2), hπ _ _ e.2.1 e.2.2, by
    simpa [Finset.map_insert] using (hK _).2 e.2.2⟩
  invFun e :=
    have h : {π.symm e.1.1, π.symm e.1.2} ∈ K.faces := (hK _).1 (by
      simpa [Finset.map_insert] using e.2.2)
    ⟨(π.symm e.1.1, π.symm e.1.2), lt_of_apply_lt hπ (by simpa using e.2.1) h, h⟩
  left_inv e := Subtype.ext (by simp)
  right_inv e := Subtype.ext (by simp)

/-- The triangles of a complex with renamed vertices. -/
def renameTriangle : K.OrdTriangle ≃ K'.OrdTriangle where
  toFun t := ⟨(π t.1.1, π t.1.2.1, π t.1.2.2), (renameEdge hπ hK t.edge2).2.1,
    (renameEdge hπ hK t.edge0).2.1, by simpa [Finset.map_insert] using (hK _).2 t.2.2.2⟩
  invFun t :=
    ⟨(π.symm t.1.1, π.symm t.1.2.1, π.symm t.1.2.2), ((renameEdge hπ hK).symm t.edge2).2.1,
      ((renameEdge hπ hK).symm t.edge0).2.1, (hK _).1 (by
        simpa [Finset.map_insert] using t.2.2.2)⟩
  left_inv t := Subtype.ext (by simp)
  right_inv t := Subtype.ext (by simp)

variable (k : Type u) [Field k] {C : Type u₁} [Category.{v} C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [IsAdditiveSpherical k C]
  {J : Type w'} (S : J → {X : C // IsSimpleObject k X}) (A : Finset J)

/-- The colourings of a complex with renamed vertices. -/
def Colouring.rename [Fintype U] [Fintype U'] :
    Colouring k S K' (fun _ => A) ≃ Colouring k S K fun _ => A :=
  Equiv.sigmaCongr ((renameEdge hπ hK).symm.arrowCongr (Equiv.refl _)) fun _ =>
    Equiv.piCongrLeft' _ (renameTriangle hπ hK).symm

variable {k S A} in
/-- Renamed colourings have the same restrictions. -/
theorem restricts_rename [Fintype U] [Fintype U'] {V : Type} [LinearOrder V] [Fintype V]
    {L : PreAbstractSimplicialComplex V} {B : L.OrdEdge → Finset J} {ι : U → V} {ι' : U' → V}
    (hι : ∀ a, ι' (π a) = ι a) {c : Colouring k S L B} {c' : Colouring k S K' fun _ => A} :
    Restricts ι c (Colouring.rename hπ hK k S A c') ↔ Restricts ι' c c' := by
  refine and_congr ((renameEdge hπ hK).forall_congr fun e => forall_congr' fun e' => ?_)
    ((renameTriangle hπ hK).forall_congr fun t => forall_congr' fun t' => ?_)
  · exact imp_congr_left (by rw [← hι, ← hι]; rfl)
  · exact imp_congr_left (by rw [← hι, ← hι, ← hι]; rfl)

end Rename

/-- The relative state sum does not depend on the order of the vertices of the ends, as long as it
is the same on every edge. -/
theorem relativeStateSum_rename (k : Type u) [Field k] {C : Type u₁} [Category.{v} C]
    [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C]
    [MonoidalPreadditive C] [MonoidalLinear k C] [IsAdditiveSpherical k C] {J : Type w'}
    (S : J → {X : C // IsSimpleObject k X}) (A J₁ : Finset J) {V U₀ U₀' U₁ U₁' : Type}
    [LinearOrder V] [Fintype V] [LinearOrder U₀] [Fintype U₀] [LinearOrder U₀'] [Fintype U₀']
    [LinearOrder U₁] [Fintype U₁] [LinearOrder U₁'] [Fintype U₁']
    {L : PreAbstractSimplicialComplex V} (B : L.OrdEdge → Finset J) (P : Set (Fin 4 → V))
    {K₀ : PreAbstractSimplicialComplex U₀} {K₀' : PreAbstractSimplicialComplex U₀'}
    {K₁ : PreAbstractSimplicialComplex U₁} {K₁' : PreAbstractSimplicialComplex U₁'}
    {π₀ : U₀ ≃ U₀'} (hπ₀ : ∀ a b, a < b → {a, b} ∈ K₀.faces → π₀ a < π₀ b)
    (hK₀ : ∀ s : Finset U₀, s.map π₀.toEmbedding ∈ K₀'.faces ↔ s ∈ K₀.faces)
    {π₁ : U₁ ≃ U₁'} (hπ₁ : ∀ a b, a < b → {a, b} ∈ K₁.faces → π₁ a < π₁ b)
    (hK₁ : ∀ s : Finset U₁, s.map π₁.toEmbedding ∈ K₁'.faces ↔ s ∈ K₁.faces)
    {ι₀ : U₀ → V} {ι₀' : U₀' → V} (hι₀ : ∀ a, ι₀' (π₀ a) = ι₀ a)
    {ι₁ : U₁ → V} {ι₁' : U₁' → V} (hι₁ : ∀ a, ι₁' (π₁ a) = ι₁ a)
    (c₁ : Colouring k S K₁' fun _ => A) (c₀ : Colouring k S K₀' fun _ => A) :
    relativeStateSum k S J₁ L B P K₀ (fun _ => A) ι₀ K₁ (fun _ => A) ι₁
        (Colouring.rename hπ₁ hK₁ k S A c₁) (Colouring.rename hπ₀ hK₀ k S A c₀) =
      relativeStateSum k S J₁ L B P K₀' (fun _ => A) ι₀' K₁' (fun _ => A) ι₁' c₁ c₀ := by
  classical
  rw [relativeStateSum, relativeStateSum, Fintype.card_congr π₁]
  refine congrArg _ (Finset.sum_congr rfl fun c _ => ?_)
  simp only [restricts_rename hπ₀ hK₀ hι₀, restricts_rename hπ₁ hK₁ hι₁]
  refine if_congr Iff.rfl (congrArg _ (finprod_congr fun e => if_congr ?_ rfl rfl)) rfl
  exact (renameEdge hπ₁ hK₁).exists_congr fun e₁ => by rw [← hι₁, ← hι₁]; rfl

end DefectTQFT
