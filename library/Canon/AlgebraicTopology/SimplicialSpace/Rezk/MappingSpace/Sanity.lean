import Canon.AlgebraicTopology.SimplicialSpace.Rezk.MappingSpace

universe u

open CategoryTheory Opposite Simplicial SimplicialObject

namespace RezkMappingSpaceSanity

/-- A `0`-simplex pulled back along the unique `[0] ⟶ [0]` is itself. -/
lemma vertex_eq {K : SSet.{u}} (v : K _⦋0⦌) (f : ⦋0⦌ ⟶ ⦋0⦌) : K.map f.op v = v := by
  obtain rfl : f = 𝟙 _ := Subsingleton.elim _ _
  simp

lemma mem_ofSimplex_zero_iff {X : SSet.{u}} (x y : X _⦋0⦌) :
    y ∈ (SSet.Subcomplex.ofSimplex x).obj (op ⦋0⦌) ↔ y = x := by
  rw [SSet.Subcomplex.mem_ofSimplex_obj_iff]
  constructor
  · rintro ⟨f, rfl⟩
    exact vertex_eq x f
  · rintro rfl
    exact ⟨𝟙 _, vertex_eq _ _⟩

lemma mem_mappingSpace_zero_iff (W : SimplicialObject SSet.{u}) (x y : (W _⦋0⦌) _⦋0⦌)
    (p : (W _⦋1⦌) _⦋0⦌) :
    p ∈ (W.mappingSpace x y).obj (op ⦋0⦌) ↔ (W.δ 1).app _ p = x ∧ (W.δ 0).app _ p = y := by
  simp only [mappingSpace, Subfunctor.min_obj, Set.mem_inter_iff, SSet.Subcomplex.preimage_obj,
    Set.mem_preimage, mem_ofSimplex_zero_iff]

/-- Points of `map_W(x, y)` are the edges `x ⟶ y` of `row₀ W`. -/
def pointEquivEdge (W : SimplicialObject SSet.{u}) (x y : (W _⦋0⦌) _⦋0⦌) :
    (W.mappingSpace x y : SSet.{u}) _⦋0⦌ ≃ (row0.obj W).Edge x y where
  toFun p := SSet.Edge.mk p.1 ((mem_mappingSpace_zero_iff W x y p.1).1 p.2).1
    ((mem_mappingSpace_zero_iff W x y p.1).1 p.2).2
  invFun e := ⟨e.edge, (mem_mappingSpace_zero_iff W x y e.edge).2 ⟨e.src_eq, e.tgt_eq⟩⟩
  left_inv _ := rfl
  right_inv _ := SSet.Edge.ext rfl

/-- In a discrete space, points in the same path component are equal. -/
lemma eq_of_π₀_mk_eq_discrete {K : SSet.{u}} {m : SimplexCategoryᵒᵖ}
    {a b : ((SSet.discreteSpace.obj K).obj m) _⦋0⦌} (h : SSet.π₀.mk a = SSet.π₀.mk b) :
    a = b := by
  have key : ∀ ⦃a b : ((SSet.discreteSpace.obj K).obj m) _⦋0⦌⦄, SSet.Edge a b → a = b :=
    fun _ _ e => e.src_eq.symm.trans e.tgt_eq
  simpa using congrArg (SSet.π₀.lift (fun a => a) key) h

/-- In a subspace of a discrete space, points in the same path component are equal. -/
lemma eq_of_π₀_mk_eq {K : SSet.{u}} {m : SimplexCategoryᵒᵖ}
    {A : ((SSet.discreteSpace.obj K).obj m).Subcomplex} {a b : (A : SSet.{u}) _⦋0⦌}
    (h : SSet.π₀.mk a = SSet.π₀.mk b) : a = b := by
  have h' := congrArg (SSet.mapπ₀ A.ι) h
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk] at h'
  exact Subtype.ext (eq_of_π₀_mk_eq_discrete h')

/-- Agreement with Mathlib: a composition of `f` and `g` with result `h` is a `2`-simplex of
`row₀ W` in Mathlib's `SSet.Edge.CompStruct f g h` (faces `d₂ = f`, `d₀ = g`, `d₁ = h`).
Catalogue: ht-def-composition-in-a-segal-space. -/
theorem composition_compStruct (W : SimplicialObject SSet.{u}) {x y z : (W _⦋0⦌) _⦋0⦌}
    {f : (W.mappingSpace x y : SSet.{u}) _⦋0⦌} {g : (W.mappingSpace y z : SSet.{u}) _⦋0⦌}
    {h : (W.mappingSpace x z : SSet.{u}) _⦋0⦌} (k : W.Composition f g h) :
    Nonempty (SSet.Edge.CompStruct (pointEquivEdge W x y f) (pointEquivEdge W y z g)
      (pointEquivEdge W x z h)) :=
  ⟨SSet.Edge.CompStruct.mk k.1 k.2.1 k.2.2.1 k.2.2.2⟩

section DiscreteNerve

variable {C : Type u} [SmallCategory C]

/-- The discrete nerve of a small category. -/
abbrev dN (C : Type u) [SmallCategory C] : SimplicialObject SSet.{u} :=
  discreteNerve.obj (Cat.of C)

/-- The morphism of `C` named by a point of a mapping space of `discnerve C`. -/
def toHom {x y : ComposableArrows C 0} (f : ((dN C).mappingSpace x y : SSet.{u}) _⦋0⦌) :
    nerveEquiv x ⟶ nerveEquiv y :=
  nerve.homEquiv (pointEquivEdge (dN C) x y f)

/-- `map_{discnerve C}(x, y) ≈ hom_C(x, y)` on points.
Catalogue: ht-def-mapping-space-of-a-segal-space. -/
theorem mappingSpace_discreteNerve (x y : ComposableArrows C 0) :
    Nonempty ((((dN C).mappingSpace x y : SSet.{u}) _⦋0⦌) ≃ (nerveEquiv x ⟶ nerveEquiv y)) :=
  ⟨(pointEquivEdge (dN C) x y).trans nerve.homEquiv⟩

/-- `ob(discnerve C) ≈ ob C`.
Catalogue: ht-def-objects-of-a-segal-space. -/
theorem objects_discreteNerve : Nonempty ((dN C).Objects ≃ C) :=
  ⟨nerveEquiv⟩

/-- Composition in a discrete nerve is composition in `C` (`k` is the string `x → y → z`).
Catalogue: ht-def-composition-in-a-segal-space. -/
theorem composition_discreteNerve {x y z : ComposableArrows C 0}
    {f : ((dN C).mappingSpace x y : SSet.{u}) _⦋0⦌} {g : ((dN C).mappingSpace y z : SSet.{u}) _⦋0⦌}
    {h : ((dN C).mappingSpace x z : SSet.{u}) _⦋0⦌} (k : (dN C).Composition f g h) :
    toHom f ≫ toHom g = toHom h :=
  nerve.homEquiv_comp (composition_compStruct (dN C) k).some

/-- The identity `id_x` of `discnerve C` is the identity of `x` in `C`.
Catalogue: ht-def-identity-map-in-a-segal-space. -/
theorem toHom_idPoint (x : ComposableArrows C 0) : toHom ((dN C).idPoint x) = 𝟙 _ := by
  have e : pointEquivEdge (dN C) x x ((dN C).idPoint x) =
      SSet.Edge.id (X := row0.obj (dN C)) x := SSet.Edge.ext rfl
  rw [toHom, e]
  exact nerve.homEquiv_id x

/-- The mapping spaces of `discnerve C` are discrete: homotopic points are equal.
Catalogue: ht-def-homotopic-1-morphisms-in-a-segal-space. -/
theorem mapHomotopic_discreteNerve_iff {x y : ComposableArrows C 0}
    (f g : ((dN C).mappingSpace x y : SSet.{u}) _⦋0⦌) : (dN C).MapHomotopic f g ↔ f = g :=
  ⟨fun h => eq_of_π₀_mk_eq h, fun h => h ▸ rfl⟩

/-- In `discnerve C` the component `map(x, y)_f` is the single point `f`.
Catalogue: ht-not-component-notation-map-x-y-f-and-map-x0-xk-f1-fk. -/
theorem mem_mappingSpaceComponent_discreteNerve_iff {x y : ComposableArrows C 0}
    (f g : ((dN C).mappingSpace x y : SSet.{u}) _⦋0⦌) :
    g ∈ ((dN C).mappingSpaceComponent f).obj (op ⦋0⦌) ↔ g = f := by
  simp only [mappingSpaceComponent, SSet.Subcomplex.ofComponents, Set.mem_ofPred_eq,
    Set.mem_singleton_iff, vertex_eq]
  exact ⟨fun h => eq_of_π₀_mk_eq (h 0), fun h _ => h ▸ rfl⟩

/-- In `discnerve C` a point `p` of `map(x₀, …, xₙ)` lies in `map(x₀, …, xₙ)_{f₁, …, fₙ}` iff its
edge `(i, i + 1)` is `fᵢ₊₁` for every `i` (for `n = 2`: its two edges are `f 0` and `f 1`).
Catalogue: ht-not-component-notation-map-x-y-f-and-map-x0-xk-f1-fk. -/
theorem mem_iteratedMappingSpaceComponent_discreteNerve_iff {n : ℕ}
    (x : Fin (n + 1) → ComposableArrows C 0)
    (f : ∀ i : Fin n, ((dN C).mappingSpace (x i.castSucc) (x i.succ) : SSet.{u}) _⦋0⦌)
    (p : ((dN C).iteratedMappingSpace x : SSet.{u}) _⦋0⦌) :
    p ∈ ((dN C).iteratedMappingSpaceComponent x f).obj (op ⦋0⦌) ↔
      ∀ i : Fin n, ((dN C).map (SimplexCategory.mkOfSucc i).op).app _ p.1 = (f i).1 := by
  simp only [iteratedMappingSpaceComponent, SSet.Subcomplex.ofComponents, Set.mem_ofPred_eq,
    vertex_eq]
  constructor
  · intro h i
    obtain ⟨q, hq, hf⟩ := h 0
    obtain rfl := eq_of_π₀_mk_eq hq
    obtain ⟨_, hh⟩ := hf i
    exact congrArg Subtype.val ((mapHomotopic_discreteNerve_iff _ _).1 hh)
  · intro h _
    exact ⟨p, rfl, fun i => ⟨by rw [h i]; exact (f i).2,
      (mapHomotopic_discreteNerve_iff _ _).2 (Subtype.ext (h i))⟩⟩

/-- A homotopy equivalence of `discnerve C` is an isomorphism of `C`.
Catalogue: ht-def-homotopy-equivalence-in-a-segal-space. -/
theorem isIso_of_isHomotopyEquivalence {x y : ComposableArrows C 0}
    (g : ((dN C).mappingSpace x y : SSet.{u}) _⦋0⦌) (hg : (dN C).IsHomotopyEquivalence g) :
    IsIso (toHom g) := by
  obtain ⟨⟨f, c, ⟨k⟩, hc⟩, ⟨f', c', ⟨k'⟩, hc'⟩⟩ := hg
  rw [mapHomotopic_discreteNerve_iff] at hc hc'
  subst hc hc'
  have e₁ := composition_discreteNerve k
  have e₂ := composition_discreteNerve k'
  rw [toHom_idPoint] at e₁ e₂
  have e : toHom f' = toHom f := by
    rw [← Category.id_comp (toHom f'), ← e₁, Category.assoc, e₂, Category.comp_id]
  exact ⟨⟨toHom f', e₂, by rw [e]; exact e₁⟩⟩

/-- No point of `map(x, y)` from `0` to `1` in `discnerve (Fin 2)` is a homotopy equivalence. -/
lemma not_isHomotopyEquivalence_fin_two {x y : ComposableArrows (Fin 2) 0}
    (hx : nerveEquiv x = 0) (hy : nerveEquiv y = 1)
    (g : ((dN (Fin 2)).mappingSpace x y : SSet.{0}) _⦋0⦌) :
    ¬ (dN (Fin 2)).IsHomotopyEquivalence g := fun hg => by
  have := isIso_of_isHomotopyEquivalence g hg
  have hle := leOfHom (inv (toHom g))
  rw [hx, hy] at hle
  exact absurd hle (by decide)

/-- The point `0 ⟶ 1` of `map(0, 1)` in `discnerve (Fin 2)`. -/
def arrow01 : ((dN (Fin 2)).mappingSpace ((nerveEquiv (C := Fin 2)).symm 0)
    ((nerveEquiv (C := Fin 2)).symm 1) :
    SSet.{0}) _⦋0⦌ :=
  (pointEquivEdge _ _ _).symm (nerve.homEquiv.symm (homOfLE (by simp)))

/-- Non-instance: the non-invertible arrow `0 ⟶ 1` of `Fin 2` is not a homotopy equivalence.
Catalogue: ht-def-homotopy-equivalence-in-a-segal-space. -/
theorem not_isHomotopyEquivalence_arrow01 : ¬ (dN (Fin 2)).IsHomotopyEquivalence arrow01 :=
  not_isHomotopyEquivalence_fin_two (Equiv.apply_symm_apply _ _) (Equiv.apply_symm_apply _ _) _

/-- Non-instance: the point `0 ⟶ 1` of `W₁` for `W = discnerve (Fin 2)` is not in `W_hoequiv`.
Catalogue: ht-def-space-of-homotopy-equivalences. -/
theorem arrow01_not_mem_hoEquivSpace :
    arrow01.1 ∉ (dN (Fin 2)).hoEquivSpace.obj (op ⦋0⦌) := fun h => by
  obtain ⟨hp, hhe⟩ := h 0 arrow01.1 (by rw [vertex_eq])
  have hx := ((mem_mappingSpace_zero_iff _ _ _ _).1 arrow01.2).1
  have hy := ((mem_mappingSpace_zero_iff _ _ _ _).1 arrow01.2).2
  exact not_isHomotopyEquivalence_fin_two (by rw [hx]; exact Equiv.apply_symm_apply _ _)
    (by rw [hy]; exact Equiv.apply_symm_apply _ _) _ hhe

/-- Non-instance: `0 ⟶ 1` does not lie in `hoequiv(0, 1)` of `discnerve (Fin 2)`.
Catalogue: ht-def-subspace-of-homotopy-equivalences-between-two-fixed-objects. -/
theorem arrow01_not_mem_hoEquivMappingSpace :
    arrow01 ∉ ((dN (Fin 2)).hoEquivMappingSpace _ _).obj (op ⦋0⦌) := fun h => by
  obtain ⟨g, -, hg⟩ := h 0
  exact not_isHomotopyEquivalence_fin_two (Equiv.apply_symm_apply _ _)
    (Equiv.apply_symm_apply _ _) g hg

/-- `0` and `1` are not isomorphic in `Ho(discnerve (Fin 2))`: `ob W/∼` has two distinct points
(it would be a single point if `∼` were ⸢some map exists⸣).
Catalogue: ht-def-set-of-isomorphism-classes-of-objects. -/
theorem isoClasses_fin_two_ne :
    (Quot.mk _ ((nerveEquiv (C := Fin 2)).symm 0) : (dN (Fin 2)).IsoClasses) ≠
      Quot.mk _ ((nerveEquiv (C := Fin 2)).symm 1) :=
  fun h => by
    have compat : ∀ a b : ComposableArrows (Fin 2) 0,
        (∃ g : ((dN (Fin 2)).mappingSpace a b : SSet.{0}) _⦋0⦌,
          (dN (Fin 2)).IsHomotopyEquivalence g) → nerveEquiv a = nerveEquiv b := by
      rintro a b ⟨g, hg⟩
      have := isIso_of_isHomotopyEquivalence g hg
      exact le_antisymm (leOfHom (toHom g)) (leOfHom (inv (toHom g)))
    have := congrArg (Quot.lift (fun a : ComposableArrows (Fin 2) 0 => nerveEquiv a) compat) h
    exact absurd ((Equiv.apply_symm_apply _ _).symm.trans
      (this.trans (Equiv.apply_symm_apply _ _))) (by decide)

/-- Degenerate case: the empty category has no objects, so `ob W/∼` is empty.
Catalogue: ht-def-set-of-isomorphism-classes-of-objects. -/
theorem isEmpty_isoClasses_empty : IsEmpty (dN (Discrete PEmpty.{u + 1})).IsoClasses :=
  ⟨fun q => Quot.ind (β := fun _ => False) (fun x => (nerveEquiv x).as.elim) q⟩

/-- `discnerve([n]) ≅ F(n)`.
Catalogue: ht-con-discrete-nerve. -/
theorem discreteNerve_simplex (n : ℕ) :
    Nonempty (dN (ULift.{u} (Fin (n + 1))) ≅ SSet.representableSpace.{u}.obj ⦋n⦌) :=
  ⟨SSet.discreteSpace.mapIso (SSet.stdSimplex.isoNerve n).symm⟩

/-- The simplices of `(discnerve C)₁` in every space degree are the arrows of `C`: its space of
`1`-simplices is discrete, with points the arrows.
Catalogue: ht-con-discrete-nerve. -/
theorem discreteNerve_one_simplices (m : SimplexCategoryᵒᵖ) :
    Nonempty ((((dN C) _⦋1⦌).obj m) ≃ Arrow C) :=
  ⟨ComposableArrows.arrowEquiv⟩

end DiscreteNerve

section General

variable (W : SimplicialObject SSet.{u})

/-- Agreement with Mathlib: the edge of `row₀ W` given by `id_x` is Mathlib's `SSet.Edge.id x`.
Catalogue: ht-def-identity-map-in-a-segal-space. -/
theorem pointEquivEdge_idPoint (x : (W _⦋0⦌) _⦋0⦌) :
    pointEquivEdge W x x (W.idPoint x) = SSet.Edge.id (X := row0.obj W) x :=
  SSet.Edge.ext rfl

/-- A composition of `id_x` with itself: the doubly degenerate `2`-simplex `s₀ s₀ x`. -/
def idComposition (x : (W _⦋0⦌) _⦋0⦌) :
    W.Composition (W.idPoint x) (W.idPoint x) (W.idPoint x) :=
  let c := SSet.Edge.CompStruct.idCompId (X := row0.obj W) x
  ⟨c.simplex, c.d₂, c.d₀, c.d₁⟩

/-- `id_x ∘ id_x = id_x` is witnessed by a composition in every simplicial space.
Catalogue: ht-def-composition-in-a-segal-space. -/
theorem nonempty_composition_idPoint (x : (W _⦋0⦌) _⦋0⦌) :
    Nonempty (W.Composition (W.idPoint x) (W.idPoint x) (W.idPoint x)) :=
  ⟨idComposition W x⟩

/-- `id_x` is a homotopy equivalence.
Catalogue: ht-def-homotopy-equivalence-in-a-segal-space. -/
theorem isHomotopyEquivalence_idPoint (x : (W _⦋0⦌) _⦋0⦌) :
    W.IsHomotopyEquivalence (W.idPoint x) :=
  ⟨⟨_, _, ⟨idComposition W x⟩, rfl⟩, ⟨_, _, ⟨idComposition W x⟩, rfl⟩⟩

/-- The identity lies in `hoequiv(x, x)`.
Catalogue: ht-def-subspace-of-homotopy-equivalences-between-two-fixed-objects. -/
theorem idPoint_mem_hoEquivMappingSpace (x : (W _⦋0⦌) _⦋0⦌) :
    (W.idPoint x) ∈ (W.hoEquivMappingSpace x x).obj (op ⦋0⦌) := by
  simp only [hoEquivMappingSpace, SSet.Subcomplex.ofComponents, Set.mem_ofPred_eq]
  intro j
  exact ⟨W.idPoint x, by rw [vertex_eq], isHomotopyEquivalence_idPoint W x⟩

/-- Homotopy of maps is an equivalence relation on the points of `map_W(x, y)`.
Catalogue: ht-def-homotopic-1-morphisms-in-a-segal-space. -/
theorem mapHomotopic_equivalence (x y : (W _⦋0⦌) _⦋0⦌) :
    Equivalence (W.MapHomotopic (x := x) (y := y)) :=
  ⟨fun _ => rfl, fun h => h.symm, fun h h' => h.trans h'⟩

/-- Every point `f` of `map_W(x, y)` lies in its component `map(x, y)_f`.
Catalogue: ht-not-component-notation-map-x-y-f-and-map-x0-xk-f1-fk. -/
theorem mem_mappingSpaceComponent_self {x y : (W _⦋0⦌) _⦋0⦌}
    (f : (W.mappingSpace x y : SSet.{u}) _⦋0⦌) :
    f ∈ (W.mappingSpaceComponent f).obj (op ⦋0⦌) := fun j => by
  simp only [Set.mem_singleton_iff]
  rw [vertex_eq]

/-- Degenerate case `n = 0`: with no arrows to constrain, `map(x₀)_{}` is all of `map(x₀)`.
Catalogue: ht-not-component-notation-map-x-y-f-and-map-x0-xk-f1-fk. -/
theorem iteratedMappingSpaceComponent_zero (x : Fin 1 → (W _⦋0⦌) _⦋0⦌) :
    W.iteratedMappingSpaceComponent x (fun i => i.elim0) = ⊤ := by
  ext m σ
  simp only [Subfunctor.top_obj, Set.top_eq_univ, Set.mem_univ, iff_true]
  intro j
  simp only [Set.mem_ofPred_eq]
  exact ⟨_, rfl, fun i => i.elim0⟩

/-- `map_W(x, y)` is `map_W(x₀, x₁)` for `(x₀, x₁) = (x, y)`: `d₁`, `d₀` are the vertices `0`, `1`.
Catalogue: ht-def-mapping-space-of-a-segal-space. -/
theorem mappingSpace_eq_iteratedMappingSpace (x y : (W _⦋0⦌) _⦋0⦌) :
    W.mappingSpace x y = W.iteratedMappingSpace ![x, y] := by
  have h₁ : SimplexCategory.δ (1 : Fin 2) = SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 :=
    SimplexCategory.Hom.ext_zero_left _ _
  have h₀ : SimplexCategory.δ (0 : Fin 2) = SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 :=
    SimplexCategory.Hom.ext_zero_left _ _
  ext m σ
  simp [mappingSpace, iteratedMappingSpace, Fin.forall_fin_two, SimplicialObject.δ_def, h₀, h₁]

/-- Degenerate case `n = 0`: `map_W(x)` is the point `x` of `W₀`.
Catalogue: ht-def-iterated-mapping-space-of-a-segal-space. -/
theorem iteratedMappingSpace_zero (x : (W _⦋0⦌) _⦋0⦌) :
    W.iteratedMappingSpace ![x] = SSet.Subcomplex.ofSimplex x := by
  ext m σ
  simp [iteratedMappingSpace]

end General

/-- The objects of the constant simplicial space on `nerve (Fin 2)` are the two points of its
`W₀`, not its single path component.
Catalogue: ht-def-objects-of-a-segal-space. -/
theorem objects_const_nontrivial :
    ∃ a b : SimplicialObject.Objects ((Functor.const SimplexCategoryᵒᵖ).obj (nerve (Fin 2))),
      a ≠ b :=
  ⟨nerveEquiv.symm 0, nerveEquiv.symm 1, fun h => by simpa using congrArg nerveEquiv h⟩

/-- The degenerate edge `s₀ x` of `discnerve C` lies in `W_hoequiv`.
Catalogue: ht-def-space-of-homotopy-equivalences. -/
theorem σ_mem_hoEquivSpace_discreteNerve {C : Type u} [SmallCategory C]
    (x : ComposableArrows C 0) : ((dN C).σ 0).app _ x ∈ (dN C).hoEquivSpace.obj (op ⦋0⦌) := by
  intro j p hp
  rw [vertex_eq] at hp
  obtain rfl : p = ((dN C).σ 0).app _ x := eq_of_π₀_mk_eq_discrete (K := nerve C) (m := op ⦋1⦌) hp
  have key : ∀ (a b : ComposableArrows C 0)
      (hm : ((dN C).σ 0).app _ x ∈ ((dN C).mappingSpace a b).obj (op ⦋0⦌)), a = x → b = x →
      (dN C).IsHomotopyEquivalence ⟨_, hm⟩ := by
    rintro a b hm rfl rfl
    exact isHomotopyEquivalence_idPoint (dN C) _
  exact ⟨(mem_mappingSpace_zero_iff _ _ _ _).2 ⟨rfl, rfl⟩,
    key _ _ _ ((row0.obj (dN C)).δ_comp_σ_succ_apply 0 x)
      ((row0.obj (dN C)).δ_comp_σ_self_apply 0 x)⟩

end RezkMappingSpaceSanity
