import Canon.Bridge.Proofs.HigherCat.PointedMorita.Formal.HoPoint
import Canon.HigherCat.Adjoints
import Canon.Lemmas.HigherCat.AdjunctionUnit

/-!
# Horizontal composition of globular cells

Let `W` be a bisimplicial space whose rows are Segal spaces, whose row of objects has at most one
class of arrows between two points and whose triangles and tetrahedra are determined, in the
homotopy categories of the rows, by the classes over their spines.  Then horizontal composition of
2-cells between the edges of a simplex is an operation, strictly associative, unital and
satisfying the interchange law.

## Main definitions and results

* `HigherCat.Bridge.IsPinned W`: the hypothesis on `W`.
* `HigherCat.Bridge.IsPinned.hcomp`: horizontal composition.
* `HigherCat.Bridge.IsPinned.hcomp_comp`, `hcomp_assoc`, `hcomp_thin_left`, `hcomp_thin_right`.
-/

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat.Bridge

variable {W : SimplicialObject (SimplicialObject SSet.{u})}

/-- The points of the level `(a, 0)` of a bisimplicial space. -/
abbrev levelPoint (W : SimplicialObject (SimplicialObject SSet.{u})) (a : ℕ) : Type u :=
  ((W _⦋a⦌) _⦋0⦌) _⦋0⦌

/-- The image of a point of the level `(a, 0)` under an operator of the first direction. -/
abbrev levelMap {a c : ℕ} (θ : ⦋c⦌ ⟶ ⦋a⦌) (x : levelPoint W a) : levelPoint W c :=
  ((W.map θ.op).app (op ⦋0⦌)).app (op ⦋0⦌) x

/-- The rows are Segal spaces, the row of objects is thin, and 2-cells over a triangle or a
tetrahedron correspond to the pairs of cells over its first edge and its last face. -/
structure IsPinned (W : SimplicialObject (SimplicialObject SSet.{u})) : Prop where
  segal : ∀ a : ℕ, IsSegalSpace (W _⦋a⦌)
  thin : ∀ x y : levelPoint W 0, Subsingleton (SSet.π₀ (mapSpace (W _⦋0⦌) x y))
  bijective_two : ∀ s t : levelPoint W 2, Function.Bijective fun c =>
    (SSet.mapπ₀ (mapSpace.map (W.δ (2 : Fin 3)) s t) c,
      SSet.mapπ₀ (mapSpace.map (W.δ (0 : Fin 3)) s t) c)
  bijective_three : ∀ s t : levelPoint W 3, Function.Bijective fun c =>
    (SSet.mapπ₀ (mapSpace.map (W.map (SimplexCategory.mkOfLe (n := 3) 0 1 (by decide)).op) s t) c,
      SSet.mapπ₀ (mapSpace.map (W.δ (0 : Fin 4)) s t) c)

namespace IsPinned

variable (hW : IsPinned W) {a c : ℕ}

/-- The 2-cells between two points of the level `(a, 0)`. -/
abbrev Cell (hW : IsPinned W) {a : ℕ} (x y : levelPoint W a) : Type u :=
  (⟨x⟩ : HoPoint (hW.segal a)) ⟶ ⟨y⟩

/-- The image of a cell under an operator, between given names of the images of its ends. -/
noncomputable def face (θ : ⦋c⦌ ⟶ ⦋a⦌) {x y : levelPoint W a} {x' y' : levelPoint W c}
    (hx : levelMap θ x = x') (hy : levelMap θ y = y') (f : hW.Cell x y) : hW.Cell x' y' := by
  subst hx hy
  exact (HoPoint.map (W.map θ.op)).map f

/-- The arrow of the image of a cell is the image of its arrow. -/
theorem arrow_face (θ : ⦋c⦌ ⟶ ⦋a⦌) {x y : levelPoint W a} {x' y' : levelPoint W c}
    (hx : levelMap θ x = x') (hy : levelMap θ y = y') (f : hW.Cell x y) :
    HoPoint.arrow (hW.face θ hx hy f) = (HoPoint.arrow f).map (W.map θ.op) := by
  subst hx hy
  rfl

/-- Images of composites are composites of images. -/
theorem face_comp (θ : ⦋c⦌ ⟶ ⦋a⦌) {x y z : levelPoint W a} {x' y' z' : levelPoint W c}
    (hx : levelMap θ x = x') (hy : levelMap θ y = y') (hz : levelMap θ z = z')
    (f : hW.Cell x y) (g : hW.Cell y z) :
    hW.face θ hx hz (f ≫ g) = hW.face θ hx hy f ≫ hW.face θ hy hz g := by
  subst hx hy hz
  exact (HoPoint.map (W.map θ.op)).map_comp f g

/-- Images of identities are identities. -/
theorem face_id (θ : ⦋c⦌ ⟶ ⦋a⦌) {x : levelPoint W a} {x' : levelPoint W c}
    (hx : levelMap θ x = x') : hW.face θ hx hx (𝟙 _) = 𝟙 _ := by
  subst hx
  exact (HoPoint.map (W.map θ.op)).map_id _

/-- Images of invertible cells are invertible. -/
theorem isIso_face (θ : ⦋c⦌ ⟶ ⦋a⦌) {x y : levelPoint W a} {x' y' : levelPoint W c}
    (hx : levelMap θ x = x') (hy : levelMap θ y = y') (f : hW.Cell x y) [IsIso f] :
    IsIso (hW.face θ hx hy f) :=
  ⟨hW.face θ hy hx (inv f), by rw [← hW.face_comp, IsIso.hom_inv_id, hW.face_id],
    by rw [← hW.face_comp, IsIso.inv_hom_id, hW.face_id]⟩

/-- Images along two operators that agree with those along two others agree. -/
theorem face_face_eq {d d' : ℕ} (θ : ⦋d⦌ ⟶ ⦋a⦌) (φ : ⦋c⦌ ⟶ ⦋d⦌) (θ' : ⦋d'⦌ ⟶ ⦋a⦌)
    (φ' : ⦋c⦌ ⟶ ⦋d'⦌) (e : φ ≫ θ = φ' ≫ θ') {x y : levelPoint W a} {x₁ y₁ : levelPoint W d}
    {x₁' y₁' : levelPoint W d'} {x₂ y₂ : levelPoint W c} (h₁ : levelMap θ x = x₁)
    (k₁ : levelMap θ y = y₁) (h₂ : levelMap φ x₁ = x₂) (k₂ : levelMap φ y₁ = y₂)
    (h₁' : levelMap θ' x = x₁') (k₁' : levelMap θ' y = y₁') (h₂' : levelMap φ' x₁' = x₂)
    (k₂' : levelMap φ' y₁' = y₂) (f : hW.Cell x y) :
    hW.face φ h₂ k₂ (hW.face θ h₁ k₁ f) = hW.face φ' h₂' k₂' (hW.face θ' h₁' k₁' f) := by
  apply HoPoint.arrow_injective
  rw [arrow_face, arrow_face, arrow_face, arrow_face, HoArrow.map_map, HoArrow.map_map,
    ← Functor.map_comp, ← Functor.map_comp, ← op_comp, ← op_comp, e]

/-- Cells between objects are unique. -/
theorem cell_zero_eq {x y : levelPoint W 0} (f g : hW.Cell x y) : f = g :=
  (hW.thin x y).elim f g

/-- A cell over a triangle is determined by its two short sides, which are arbitrary. -/
theorem existsUnique_two {s t : levelPoint W 2} {x y x' y' : levelPoint W 1}
    (hx : levelMap (SimplexCategory.δ (2 : Fin 3)) s = x)
    (hy : levelMap (SimplexCategory.δ (0 : Fin 3)) s = y)
    (hx' : levelMap (SimplexCategory.δ (2 : Fin 3)) t = x')
    (hy' : levelMap (SimplexCategory.δ (0 : Fin 3)) t = y') (α : hW.Cell x x')
    (β : hW.Cell y y') :
    ∃! w : hW.Cell s t, hW.face _ hx hx' w = α ∧ hW.face _ hy hy' w = β := by
  subst hx hy hx' hy'
  obtain ⟨w, hw, huniq⟩ := (hW.bijective_two s t).existsUnique (α, β)
  exact ⟨w, ⟨congrArg Prod.fst hw, congrArg Prod.snd hw⟩,
    fun w' h => huniq w' (Prod.ext h.1 h.2)⟩

/-- A cell over a tetrahedron with given first side and last face. -/
theorem exists_three {s t : levelPoint W 3} {x x' : levelPoint W 1} {y y' : levelPoint W 2}
    (hx : levelMap (SimplexCategory.mkOfLe (n := 3) 0 1 (by decide)) s = x)
    (hy : levelMap (SimplexCategory.δ (0 : Fin 4)) s = y)
    (hx' : levelMap (SimplexCategory.mkOfLe (n := 3) 0 1 (by decide)) t = x')
    (hy' : levelMap (SimplexCategory.δ (0 : Fin 4)) t = y') (α : hW.Cell x x')
    (β : hW.Cell y y') :
    ∃ w : hW.Cell s t, hW.face _ hx hx' w = α ∧ hW.face _ hy hy' w = β := by
  subst hx hy hx' hy'
  obtain ⟨w, hw⟩ := (hW.bijective_three s t).2 (α, β)
  exact ⟨w, congrArg Prod.fst hw, congrArg Prod.snd hw⟩

/-- Images along two operators compose to the image along their composite. -/
theorem levelMap_levelMap {a c d : ℕ} {θ : ⦋d⦌ ⟶ ⦋a⦌} {φ : ⦋c⦌ ⟶ ⦋d⦌} {ψ : ⦋c⦌ ⟶ ⦋a⦌}
    (e : φ ≫ θ = ψ) (x : levelPoint W a) : levelMap φ (levelMap θ x) = levelMap ψ x := by
  subst e
  exact map_op_map_op θ φ x

section Simplex

variable {N : ℕ} {ω : levelPoint W N}

/-- The first side of a triangle of a simplex. -/
theorem levelMap_δ_two (ω : levelPoint W N) (i j k : Fin (N + 1)) :
    levelMap (SimplexCategory.δ (2 : Fin 3)) (triangleOf W ω i j k) = edgeOf W ω i j :=
  δ_two_triangleOf ω i j k

/-- The second side of a triangle of a simplex. -/
theorem levelMap_δ_zero (ω : levelPoint W N) {i j k : Fin (N + 1)} (hij : i ≤ j) (hjk : j ≤ k) :
    levelMap (SimplexCategory.δ (0 : Fin 3)) (triangleOf W ω i j k) = edgeOf W ω j k :=
  δ_zero_triangleOf ω hij hjk

/-- The long side of a triangle of a simplex. -/
theorem levelMap_δ_one (ω : levelPoint W N) {i j k : Fin (N + 1)} (hij : i ≤ j) (hjk : j ≤ k) :
    levelMap (SimplexCategory.δ (1 : Fin 3)) (triangleOf W ω i j k) = edgeOf W ω i k := by
  have h : SimplexCategory.δ (1 : Fin 3) ≫ SimplexCategory.mkOfLeComp i (i ⊔ j) (i ⊔ j ⊔ k)
      le_sup_left le_sup_left = SimplexCategory.mkOfLe i (i ⊔ k) le_sup_left := by
    ext q
    fin_cases q <;> simp [SimplexCategory.δ, SimplexCategory.mkOfLeComp, SimplexCategory.mkOfLe,
      sup_of_le_right hij, sup_of_le_right hjk, sup_of_le_right (hij.trans hjk)]
  unfold triangleOf edgeOf
  rw [← h]
  exact map_op_map_op _ _ ω

variable {i j k l i' j' k' l' : Fin (N + 1)}

/-- The cell over a triangle with the given short sides. -/
noncomputable def fillTriangle (hij : i ≤ j) (hjk : j ≤ k) (hij' : i' ≤ j') (hjk' : j' ≤ k')
    (α : hW.Cell (edgeOf W ω i j) (edgeOf W ω i' j'))
    (β : hW.Cell (edgeOf W ω j k) (edgeOf W ω j' k')) :
    hW.Cell (triangleOf W ω i j k) (triangleOf W ω i' j' k') :=
  (hW.existsUnique_two (levelMap_δ_two ω i j k) (levelMap_δ_zero ω hij hjk)
    (levelMap_δ_two ω i' j' k') (levelMap_δ_zero ω hij' hjk') α β).exists.choose

/-- The horizontal composite of two cells between the edges of a simplex. -/
noncomputable def hcomp (hij : i ≤ j) (hjk : j ≤ k) (hij' : i' ≤ j') (hjk' : j' ≤ k')
    (α : hW.Cell (edgeOf W ω i j) (edgeOf W ω i' j'))
    (β : hW.Cell (edgeOf W ω j k) (edgeOf W ω j' k')) :
    hW.Cell (edgeOf W ω i k) (edgeOf W ω i' k') :=
  hW.face _ (levelMap_δ_one ω hij hjk) (levelMap_δ_one ω hij' hjk')
    (hW.fillTriangle hij hjk hij' hjk' α β)

variable {hij : i ≤ j} {hjk : j ≤ k} {hij' : i' ≤ j'} {hjk' : j' ≤ k'}
  {α : hW.Cell (edgeOf W ω i j) (edgeOf W ω i' j')}
  {β : hW.Cell (edgeOf W ω j k) (edgeOf W ω j' k')}

/-- The sides of the cell over a triangle. -/
theorem face_fillTriangle :
    hW.face _ (levelMap_δ_two ω i j k) (levelMap_δ_two ω i' j' k')
        (hW.fillTriangle hij hjk hij' hjk' α β) = α ∧
      hW.face _ (levelMap_δ_zero ω hij hjk) (levelMap_δ_zero ω hij' hjk')
        (hW.fillTriangle hij hjk hij' hjk' α β) = β :=
  (hW.existsUnique_two (levelMap_δ_two ω i j k) (levelMap_δ_zero ω hij hjk)
    (levelMap_δ_two ω i' j' k') (levelMap_δ_zero ω hij' hjk') α β).exists.choose_spec

/-- A cell over a triangle has the horizontal composite of its short sides as long side. -/
theorem hcomp_eq_face (w : hW.Cell (triangleOf W ω i j k) (triangleOf W ω i' j' k'))
    (h₂ : hW.face _ (levelMap_δ_two ω i j k) (levelMap_δ_two ω i' j' k') w = α)
    (h₀ : hW.face _ (levelMap_δ_zero ω hij hjk) (levelMap_δ_zero ω hij' hjk') w = β) :
    hW.hcomp hij hjk hij' hjk' α β =
      hW.face _ (levelMap_δ_one ω hij hjk) (levelMap_δ_one ω hij' hjk') w :=
  congrArg (hW.face _ _ _) ((hW.existsUnique_two _ _ _ _ α β).unique hW.face_fillTriangle
    ⟨h₂, h₀⟩)

/-- Horizontal composites of identities are identities. -/
theorem hcomp_id (hij : i ≤ j) (hjk : j ≤ k) :
    hW.hcomp (ω := ω) hij hjk hij hjk (𝟙 _) (𝟙 _) = 𝟙 _ := by
  rw [hW.hcomp_eq_face (𝟙 _) (hW.face_id _ _) (hW.face_id _ _), face_id]

/-- The interchange law. -/
theorem hcomp_comp {i'' j'' k'' : Fin (N + 1)} {hij'' : i'' ≤ j''} {hjk'' : j'' ≤ k''}
    {α' : hW.Cell (edgeOf W ω i' j') (edgeOf W ω i'' j'')}
    {β' : hW.Cell (edgeOf W ω j' k') (edgeOf W ω j'' k'')} :
    hW.hcomp hij hjk hij' hjk' α β ≫ hW.hcomp hij' hjk' hij'' hjk'' α' β' =
      hW.hcomp hij hjk hij'' hjk'' (α ≫ α') (β ≫ β') := by
  rw [hW.hcomp_eq_face (α := α ≫ α') (β := β ≫ β')
    (hW.fillTriangle hij hjk hij' hjk' α β ≫ hW.fillTriangle hij' hjk' hij'' hjk'' α' β')]
  · exact (hW.face_comp _ _ _ _ _ _).symm
  · rw [hW.face_comp _ _ (levelMap_δ_two ω i' j' k'), hW.face_fillTriangle.1,
      hW.face_fillTriangle.1]
  · rw [hW.face_comp _ _ (levelMap_δ_zero ω hij' hjk'), hW.face_fillTriangle.2,
      hW.face_fillTriangle.2]

/-- The tetrahedron on four vertices of a simplex. -/
def tetrahedronMap (i j k l : Fin (N + 1)) : ⦋3⦌ ⟶ ⦋N⦌ :=
  SimplexCategory.mkHom ⟨![i, i ⊔ j, i ⊔ j ⊔ k, i ⊔ j ⊔ k ⊔ l], by
    rw [Fin.monotone_iff_le_succ]
    intro q
    fin_cases q
    · exact le_sup_left
    · exact le_sup_left
    · exact le_sup_left⟩

/-- Horizontal composition is associative. -/
theorem hcomp_assoc (hkl : k ≤ l) (hkl' : k' ≤ l')
    (γ : hW.Cell (edgeOf W ω k l) (edgeOf W ω k' l')) :
    hW.hcomp (hij.trans hjk) hkl (hij'.trans hjk') hkl' (hW.hcomp hij hjk hij' hjk' α β) γ =
      hW.hcomp hij (hjk.trans hkl) hij' (hjk'.trans hkl') α
        (hW.hcomp hjk hkl hjk' hkl' β γ) := by
  have side : ∀ {i j k l : Fin (N + 1)}, i ≤ j → j ≤ k → k ≤ l →
      ∀ (a b c : Fin (N + 1)) (θ : ⦋2⦌ ⟶ ⦋3⦌), (∀ q : Fin 3,
        (tetrahedronMap i j k l).toOrderHom (θ.toOrderHom q) = ![a, a ⊔ b, a ⊔ b ⊔ c] q) →
      levelMap θ (levelMap (tetrahedronMap i j k l) ω) = triangleOf W ω a b c := by
    intro i j k l _ _ _ a b c θ h
    refine levelMap_levelMap ?_ ω
    ext q
    exact congrArg Fin.val ((h q).trans (by fin_cases q <;> rfl))
  have first : ∀ {i j k l : Fin (N + 1)}, i ≤ j → j ≤ k → k ≤ l →
      levelMap (SimplexCategory.mkOfLe (n := 3) 0 1 (by decide))
        (levelMap (tetrahedronMap i j k l) ω) = edgeOf W ω i j := by
    intro i j k l _ _ _
    refine levelMap_levelMap ?_ ω
    ext q
    fin_cases q <;> rfl
  have s3 : ∀ {i j k l : Fin (N + 1)}, i ≤ j → j ≤ k → k ≤ l →
      levelMap (SimplexCategory.δ (3 : Fin 4)) (levelMap (tetrahedronMap i j k l) ω) =
        triangleOf W ω i j k := fun h h' h'' => side h h' h'' _ _ _ _ fun q => by
    fin_cases q <;> rfl
  have s0 : ∀ {i j k l : Fin (N + 1)}, i ≤ j → j ≤ k → k ≤ l →
      levelMap (SimplexCategory.δ (0 : Fin 4)) (levelMap (tetrahedronMap i j k l) ω) =
        triangleOf W ω j k l := fun h h' h'' => side h h' h'' _ _ _ _ fun q => by
    fin_cases q <;>
      simp [tetrahedronMap, SimplexCategory.δ, sup_of_le_right h, sup_of_le_right h',
        sup_of_le_right h'']
  have s1 : ∀ {i j k l : Fin (N + 1)}, i ≤ j → j ≤ k → k ≤ l →
      levelMap (SimplexCategory.δ (1 : Fin 4)) (levelMap (tetrahedronMap i j k l) ω) =
        triangleOf W ω i k l := fun h h' h'' => side h h' h'' _ _ _ _ fun q => by
    fin_cases q
    · rfl
    · simp [tetrahedronMap, SimplexCategory.δ, sup_of_le_right h, sup_of_le_right h',
        sup_of_le_right (h.trans h')]
    · simp [tetrahedronMap, SimplexCategory.δ, sup_of_le_right h, sup_of_le_right h',
        sup_of_le_right h'', sup_of_le_right (h.trans h')]
      rfl
  have s2 : ∀ {i j k l : Fin (N + 1)}, i ≤ j → j ≤ k → k ≤ l →
      levelMap (SimplexCategory.δ (2 : Fin 4)) (levelMap (tetrahedronMap i j k l) ω) =
        triangleOf W ω i j l := fun h h' h'' => side h h' h'' _ _ _ _ fun q => by
    fin_cases q <;>
      simp [tetrahedronMap, SimplexCategory.δ, sup_of_le_right h, sup_of_le_right h',
        sup_of_le_right h'', sup_of_le_right (h'.trans h'')] <;>
      rfl
  obtain ⟨V, hV₁, hV₀⟩ := hW.exists_three (first hij hjk hkl) (s0 hij hjk hkl)
    (first hij' hjk' hkl') (s0 hij' hjk' hkl') α (hW.fillTriangle hjk hkl hjk' hkl' β γ)
  have e₃ : hW.face _ (levelMap_δ_one ω hij hjk) (levelMap_δ_one ω hij' hjk')
      (hW.face _ (s3 hij hjk hkl) (s3 hij' hjk' hkl') V) = hW.hcomp hij hjk hij' hjk' α β := by
    refine (hW.hcomp_eq_face _ ?_ ?_).symm
    · refine Eq.trans ?_ hV₁
      apply HoPoint.arrow_injective
      rw [arrow_face, arrow_face, arrow_face, HoArrow.map_map, ← Functor.map_comp, ← op_comp]
      congr 3
      ext q
      fin_cases q <;> rfl
    · refine Eq.trans (hW.face_face_eq _ _ (SimplexCategory.δ (0 : Fin 4))
        (SimplexCategory.δ (2 : Fin 3)) (by ext q; fin_cases q <;> rfl) _ _ _ _ (s0 hij hjk hkl)
        (s0 hij' hjk' hkl') (levelMap_δ_two ω j k l) (levelMap_δ_two ω j' k' l') V) ?_
      rw [hV₀]
      exact hW.face_fillTriangle.1
  rw [hW.hcomp_eq_face (α := hW.hcomp hij hjk hij' hjk' α β) (β := γ)
    (hW.face _ (s1 hij hjk hkl) (s1 hij' hjk' hkl') V),
    hW.hcomp_eq_face (α := α) (β := hW.hcomp hjk hkl hjk' hkl' β γ)
    (hW.face _ (s2 hij hjk hkl) (s2 hij' hjk' hkl') V)]
  · exact hW.face_face_eq _ _ _ _ (by ext q; fin_cases q <;> rfl) _ _ _ _ _ _ _ _ V
  · refine Eq.trans ?_ hV₁
    apply HoPoint.arrow_injective
    rw [arrow_face, arrow_face, arrow_face, HoArrow.map_map, ← Functor.map_comp, ← op_comp]
    congr 3
    ext q
    fin_cases q <;> rfl
  · refine (hW.face_face_eq _ _ (SimplexCategory.δ (0 : Fin 4)) (SimplexCategory.δ (1 : Fin 3))
      (by ext q; fin_cases q <;> rfl) _ _ _ _ (s0 hij hjk hkl) (s0 hij' hjk' hkl')
      (levelMap_δ_one ω hjk hkl) (levelMap_δ_one ω hjk' hkl') V).trans ?_
    rw [hV₀]
    rfl
  · refine Eq.trans (hW.face_face_eq _ _ (SimplexCategory.δ (3 : Fin 4))
      (SimplexCategory.δ (1 : Fin 3)) (by ext q; fin_cases q <;> rfl) _ _ _ _ (s3 hij hjk hkl)
      (s3 hij' hjk' hkl') (levelMap_δ_one ω hij hjk) (levelMap_δ_one ω hij' hjk') V) ?_
    exact e₃
  · refine (hW.face_face_eq _ _ (SimplexCategory.δ (0 : Fin 4)) (SimplexCategory.δ (0 : Fin 3))
      (by ext q; fin_cases q <;> rfl) _ _ _ _ (s0 hij hjk hkl) (s0 hij' hjk' hkl')
      (levelMap_δ_zero ω hjk hkl) (levelMap_δ_zero ω hjk' hkl') V).trans ?_
    rw [hV₀]
    exact hW.face_fillTriangle.2

/-- The degenerate cell on a cell between two objects. -/
noncomputable def degenerateCell (i i' : Fin (N + 1))
    (κ : hW.Cell (levelMap (SimplexCategory.const ⦋0⦌ ⦋N⦌ i) ω)
      (levelMap (SimplexCategory.const ⦋0⦌ ⦋N⦌ i') ω)) :
    hW.Cell (edgeOf W ω i i) (edgeOf W ω i' i') :=
  have h : ∀ i : Fin (N + 1), levelMap (SimplexCategory.σ (0 : Fin 1))
      (levelMap (SimplexCategory.const ⦋0⦌ ⦋N⦌ i) ω) = edgeOf W ω i i := fun i => by
    refine levelMap_levelMap ?_ ω
    ext q
    fin_cases q <;> simp [SimplexCategory.mkOfLe, SimplexCategory.σ]
  hW.face _ (h i) (h i') κ

/-- Opposite degenerate cells are inverse to each other. -/
theorem degenerateCell_comp (i i' : Fin (N + 1))
    (κ : hW.Cell (levelMap (SimplexCategory.const ⦋0⦌ ⦋N⦌ i) ω)
      (levelMap (SimplexCategory.const ⦋0⦌ ⦋N⦌ i') ω))
    (κ' : hW.Cell (levelMap (SimplexCategory.const ⦋0⦌ ⦋N⦌ i') ω)
      (levelMap (SimplexCategory.const ⦋0⦌ ⦋N⦌ i) ω)) :
    hW.degenerateCell i i' κ ≫ hW.degenerateCell i' i κ' = 𝟙 _ := by
  refine (hW.face_comp _ _ _ _ κ κ').symm.trans ?_
  rw [hW.cell_zero_eq (κ ≫ κ') (𝟙 _)]
  exact hW.face_id _ _

/-- A degenerate cell on an identity is an identity. -/
theorem degenerateCell_id (i : Fin (N + 1)) :
    hW.degenerateCell (ω := ω) i i (𝟙 _) = 𝟙 _ :=
  hW.face_id _ _

/-- The arrow of a degenerate cell is the degenerate arrow. -/
theorem arrow_degenerateCell (i i' : Fin (N + 1))
    (κ : hW.Cell (levelMap (SimplexCategory.const ⦋0⦌ ⦋N⦌ i) ω)
      (levelMap (SimplexCategory.const ⦋0⦌ ⦋N⦌ i') ω)) :
    HoPoint.arrow (hW.degenerateCell i i' κ) = (HoPoint.arrow κ).map (W.σ 0) :=
  hW.arrow_face _ _ _ _

/-- Horizontal composition with a degenerate cell on the left. -/
theorem hcomp_thin_left (hik : i ≤ k) (hik' : i' ≤ k')
    (κ : hW.Cell (levelMap (SimplexCategory.const ⦋0⦌ ⦋N⦌ i) ω)
      (levelMap (SimplexCategory.const ⦋0⦌ ⦋N⦌ i') ω))
    (β : hW.Cell (edgeOf W ω i k) (edgeOf W ω i' k')) :
    hW.hcomp le_rfl hik le_rfl hik' (hW.degenerateCell i i' κ) β = β := by
  have h : ∀ {i k : Fin (N + 1)}, i ≤ k →
      levelMap (SimplexCategory.σ (0 : Fin 2)) (edgeOf W ω i k) = triangleOf W ω i i k := by
    intro i k hik
    refine levelMap_levelMap ?_ ω
    ext q
    fin_cases q <;>
      simp [SimplexCategory.mkOfLe, SimplexCategory.mkOfLeComp, SimplexCategory.σ,
        sup_of_le_right hik]
  have hv : ∀ {i k : Fin (N + 1)}, i ≤ k →
      levelMap (SimplexCategory.δ (1 : Fin 2)) (edgeOf W ω i k) =
        levelMap (SimplexCategory.const ⦋0⦌ ⦋N⦌ i) ω := by
    intro i k _
    refine levelMap_levelMap ?_ ω
    ext q
    fin_cases q
    rfl
  rw [hW.hcomp_eq_face (hW.face _ (h hik) (h hik') β)]
  · apply HoPoint.arrow_injective
    rw [arrow_face, arrow_face, HoArrow.map_map, ← Functor.map_comp, ← op_comp,
      show SimplexCategory.δ (1 : Fin 3) ≫ SimplexCategory.σ (0 : Fin 2) = 𝟙 _ by
        ext q; fin_cases q <;> rfl, op_id, CategoryTheory.Functor.map_id]
    exact HoPoint.map_id_arrow_eq _
  · rw [hW.cell_zero_eq κ (hW.face _ (hv hik) (hv hik') β)]
    exact hW.face_face_eq _ _ _ _ (by ext q; fin_cases q <;> rfl) _ _ _ _ _ _ _ _ β
  · apply HoPoint.arrow_injective
    rw [arrow_face, arrow_face, HoArrow.map_map, ← Functor.map_comp, ← op_comp,
      show SimplexCategory.δ (0 : Fin 3) ≫ SimplexCategory.σ (0 : Fin 2) = 𝟙 _ by
        ext q; fin_cases q <;> rfl, op_id, CategoryTheory.Functor.map_id]
    exact HoPoint.map_id_arrow_eq _

/-- Horizontal composition with a degenerate cell on the right. -/
theorem hcomp_thin_right (hik : i ≤ k) (hik' : i' ≤ k')
    (κ : hW.Cell (levelMap (SimplexCategory.const ⦋0⦌ ⦋N⦌ k) ω)
      (levelMap (SimplexCategory.const ⦋0⦌ ⦋N⦌ k') ω))
    (α : hW.Cell (edgeOf W ω i k) (edgeOf W ω i' k')) :
    hW.hcomp hik le_rfl hik' le_rfl α (hW.degenerateCell k k' κ) = α := by
  have h : ∀ {i k : Fin (N + 1)}, i ≤ k →
      levelMap (SimplexCategory.σ (1 : Fin 2)) (edgeOf W ω i k) = triangleOf W ω i k k := by
    intro i k hik
    refine levelMap_levelMap ?_ ω
    ext q
    fin_cases q <;>
      simp [SimplexCategory.mkOfLe, SimplexCategory.mkOfLeComp, SimplexCategory.σ,
        sup_of_le_right hik] <;>
      rfl
  have hv : ∀ {i k : Fin (N + 1)}, i ≤ k →
      levelMap (SimplexCategory.δ (0 : Fin 2)) (edgeOf W ω i k) =
        levelMap (SimplexCategory.const ⦋0⦌ ⦋N⦌ k) ω := by
    intro i k hik
    refine levelMap_levelMap ?_ ω
    ext q
    fin_cases q
    exact congrArg Fin.val (sup_of_le_right hik)
  rw [hW.hcomp_eq_face (hW.face _ (h hik) (h hik') α)]
  · apply HoPoint.arrow_injective
    rw [arrow_face, arrow_face, HoArrow.map_map, ← Functor.map_comp, ← op_comp,
      show SimplexCategory.δ (1 : Fin 3) ≫ SimplexCategory.σ (1 : Fin 2) = 𝟙 _ by
        ext q; fin_cases q <;> rfl, op_id, CategoryTheory.Functor.map_id]
    exact HoPoint.map_id_arrow_eq _
  · apply HoPoint.arrow_injective
    rw [arrow_face, arrow_face, HoArrow.map_map, ← Functor.map_comp, ← op_comp,
      show SimplexCategory.δ (2 : Fin 3) ≫ SimplexCategory.σ (1 : Fin 2) = 𝟙 _ by
        ext q; fin_cases q <;> rfl, op_id, CategoryTheory.Functor.map_id]
    exact HoPoint.map_id_arrow_eq _
  · rw [hW.cell_zero_eq κ (hW.face _ (hv hik) (hv hik') α)]
    exact hW.face_face_eq _ _ _ _ (by ext q; fin_cases q <;> rfl) _ _ _ _ _ _ _ _ α

/-- A cell beside the identity of a degenerate edge on the left is unchanged. -/
theorem hcomp_id_left (hik : i ≤ k) (hik' : i ≤ k')
    (β : hW.Cell (edgeOf W ω i k) (edgeOf W ω i k')) :
    hW.hcomp le_rfl hik le_rfl hik' (𝟙 _) β = β := by
  rw [← hW.degenerateCell_id i, hW.hcomp_thin_left]

/-- A cell beside the identity of a degenerate edge on the right is unchanged. -/
theorem hcomp_id_right (hik : i ≤ k) (hik' : i' ≤ k)
    (α : hW.Cell (edgeOf W ω i k) (edgeOf W ω i' k)) :
    hW.hcomp hik le_rfl hik' le_rfl α (𝟙 _) = α := by
  rw [← hW.degenerateCell_id k, hW.hcomp_thin_right]

end Simplex

end IsPinned

end HigherCat.Bridge
