import Canon.AlgebraicTopology.TQFT.OpenClosed.Knowledgeable
import Mathlib.CategoryTheory.Monoidal.Discrete
import Mathlib.Algebra.FreeMonoid.Basic

noncomputable section KnowledgeableTests

universe u v w w'

open CategoryTheory MonoidalCategory MonObj ComonObj
open OpenClosedObject OpenClosedCobordismCategory

/-- Two objects of `2Cob^ext(S)` of length `0` are equal. -/
theorem OpenClosedObject.eq_of_length_eq_zero {S : Type v} {x y : OpenClosedObject S}
    (hx : x.length = 0) (hy : y.length = 0) : x = y := by
  cases x; cases y
  simp only at hx hy
  subst hx hy
  congr 1 <;> funext i <;> exact i.elim0

/-- Two objects of `2Cob^ext(S)` whose data agree along `Fin.cast` of the lengths are
equal. -/
theorem OpenClosedObject.eq_of_cast {S : Type v} {x y : OpenClosedObject S}
    (h : x.length = y.length) (hs : ∀ i, x.seq i = y.seq (Fin.cast h i))
    (hp : ∀ i, x.colourPlus i = y.colourPlus (Fin.cast h i))
    (hm : ∀ i, x.colourMinus i = y.colourMinus (Fin.cast h i)) : x = y := by
  cases x; cases y
  simp only at h
  subst h
  simp only [Fin.cast_eq_self] at hs hp hm
  obtain rfl := funext hs
  obtain rfl := funext hp
  obtain rfl := funext hm
  rfl

/-- `Fin.append a b` read through the inverse of `finAddFlip` is `Fin.append b a`. -/
theorem OpenClosedObject.append_finAddFlip_symm {α : Type*} {m n : ℕ} (a : Fin m → α)
    (b : Fin n → α) (j : Fin (n + m)) : Fin.append a b (finAddFlip.symm j) = Fin.append b a j := by
  refine Fin.addCases (fun k => ?_) (fun k => ?_) j
  · rw [(Equiv.symm_apply_eq _).mpr (finAddFlip_apply_natAdd k m).symm, Fin.append_right,
      Fin.append_left]
  · rw [(Equiv.symm_apply_eq _).mpr (finAddFlip_apply_castAdd k n).symm, Fin.append_left,
      Fin.append_right]

/-- The block swap carries `x ⊔ y` to `y ⊔ x`. -/
theorem OpenClosedObject.permute_append_swapPerm {S : Type v} (x y : OpenClosedObject S) :
    (x.append y).permute (swapPerm x y) = y.append x := by
  refine eq_of_cast (Nat.add_comm _ _) (fun i => ?_) (fun i => ?_) (fun i => ?_) <;>
    simp only [permute, append, swapPerm] <;>
    exact append_finAddFlip_symm _ _ _

/-- A functor carries `HEq` morphisms between equal objects to `HEq` morphisms. -/
theorem CategoryTheory.Functor.heq_map_of_heq {D E : Type*} [Category D] [Category E] (F : D ⥤ E)
    {X Y X' Y' : D} (hX : X = X') (hY : Y = Y') {f : X ⟶ Y} {f' : X' ⟶ Y'} (h : HEq f f') :
    HEq (F.map f) (F.map f') := by
  subst hX hY
  rw [eq_of_heq h]

/-- A coloured free union has a representative in which the two pieces have complementary
images, so in particular disjoint ones. -/
theorem OpenClosedObject.Hom.IsColouredFreeUnion.exists_isCompl
    {x y x' y' x'' y'' : OpenClosedObject Unit} {h : Hom.{u} x'' y''} {f : Hom.{u} x y}
    {g : Hom.{u} x' y'} (H : h.IsColouredFreeUnion f g) :
    ∃ (T : HomRep.{u} x'' y'') (P : HomRep.{u} x y) (Q : HomRep.{u} x' y')
      (j : P.cob.carrier → T.cob.carrier) (j' : Q.cob.carrier → T.cob.carrier),
      Quot.mk _ T = h ∧ Quot.mk _ P = f ∧ Quot.mk _ Q = g ∧ Topology.IsOpenEmbedding j ∧
        Topology.IsOpenEmbedding j' ∧ IsCompl (Set.range j) (Set.range j') := by
  obtain ⟨-, -, T, P, Q, j, j', hT, hP, hQ, -, hj, -, -, hj', -, -, -, hc, -⟩ := H
  exact ⟨T, P, Q, j, j', hT, hP, hQ, hj, hj', hc⟩

/-- Characterisation, easiest instance: the block swap moves `(0) ⊔ (1, 1)` to `(1, 1, 0)`, i.e.
the symmetry of `x ⊔ y` ends at `y ⊔ x` (its inverse would give `(1, 0, 1)`).
Catalogue: qt-con-s-coloured-open-closed-cobordism-category. -/
theorem OpenClosedObject.swapPerm_circle_intervals :
    ∀ i : Fin 3, (((ofSeq ![(0 : Fin 2)]).append (ofSeq ![1, 1])).permute
      (swapPerm _ _)).seq i = ![(1 : Fin 2), 1, 0] i := by
  intro i; fin_cases i <;> rfl

section Coloured

variable {S : Type v} (C : OpenClosedCobordismCategory.{u, v} S) [MonoidalCategory C.Carrier]
  [SymmetricCategory C.Carrier] [C.IsDisjointUnionMonoidal]

/-- Characterisation: the identity cylinder on `x ⊔ y` is the free union of the identity
cylinders on `x` and on `y`, in this order.
Catalogue: qt-con-s-coloured-open-closed-cobordism-category. -/
theorem OpenClosedCobordismCategory.id_isColouredFreeUnion (x y : C.Carrier) :
    Hom.IsColouredFreeUnion (x'' := (x ⊗ y).obj) (y'' := (x ⊗ y).obj) (𝟙 (x ⊗ y))
      (𝟙 x) (𝟙 y) := by
  have h := IsDisjointUnionMonoidal.tensorHom_isFreeUnion (C := C) (𝟙 x) (𝟙 y)
  rwa [MonoidalCategory.id_tensorHom_id] at h

variable (𝒞 : Type w) [Category.{w'} 𝒞] [MonoidalCategory 𝒞] [SymmetricCategory 𝒞]

/-- Degenerate case: an open-closed TQFT with boundary labels sends every object of length `0`
(the empty 1-manifold) to an object isomorphic to the unit `𝟙` of `𝒞`.
Catalogue: qt-def-open-closed-tqfts-with-boundary-labels. -/
theorem ColouredOpenClosedTQFT.nonempty_iso_of_length_eq_zero (Z : ColouredOpenClosedTQFT C 𝒞)
    (x : C.Carrier) (hx : x.obj.length = 0) : Nonempty (Z.toFunctor.obj x ≅ 𝟙_ 𝒞) :=
  ⟨eqToIso (congrArg Z.toFunctor.obj (Carrier.ext (eq_of_length_eq_zero hx
    (IsDisjointUnionMonoidal.tensorUnit_length (C := C))))) ≪≫
    (Functor.Monoidal.εIso Z.toFunctor).symm⟩

/-- Characterisation: an open-closed TQFT with boundary labels carries the geometric block swap
`σ = C.symm (x ⊔ y) (swapPerm x y) : x ⊔ y → y ⊔ x` of `2Cob^ext(S)` to the symmetry of `𝒞` on
`Z(x)`, `Z(y)`, read through `δ` and `μ` of `Z`.
Catalogue: qt-def-open-closed-tqfts-with-boundary-labels. -/
theorem ColouredOpenClosedTQFT.map_symm_swapPerm (Z : ColouredOpenClosedTQFT C 𝒞) (x y : C.Carrier) :
    HEq (Z.toFunctor.map (X := ⟨append x.obj y.obj⟩)
      (Y := ⟨(append x.obj y.obj).permute (swapPerm x.obj y.obj)⟩)
      (C.symm (append x.obj y.obj) (swapPerm x.obj y.obj)))
      (Functor.OplaxMonoidal.δ Z.toFunctor x y ≫ (β_ (Z.toFunctor.obj x) (Z.toFunctor.obj y)).hom ≫
        Functor.LaxMonoidal.μ Z.toFunctor y x) := by
  rw [← Functor.map_braiding]
  exact Functor.heq_map_of_heq _ (Carrier.ext (IsDisjointUnionMonoidal.tensorObj_eq (C := C) x y)).symm
    (Carrier.ext ((permute_append_swapPerm x.obj y.obj).trans
      (IsDisjointUnionMonoidal.tensorObj_eq (C := C) y x).symm))
    (IsDisjointUnionMonoidal.braiding_heq x y).symm

end Coloured

section Unlabelled

variable (C : OpenClosedCobordismCategory.{u, 0} Unit) [MonoidalCategory C.Carrier]
  [SymmetricCategory C.Carrier] [C.IsDisjointUnionMonoidal]
  (𝒞 : Type w) [Category.{w'} 𝒞] [MonoidalCategory 𝒞] [SymmetricCategory 𝒞]

/-- The circle `(0)` as an object of `2Cob^ext`. -/
abbrev circleObj : C.Carrier := ⟨ofSeq [(0 : Fin 2)].get⟩

/-- The interval `(1)` as an object of `2Cob^ext`. -/
abbrev intervalObj : C.Carrier := ⟨ofSeq [(1 : Fin 2)].get⟩

/-- Characterisation, easiest instance: `Z(circle ⊔ interval) ≅ Z(circle) ⊗ Z(interval)`, the
circle first, for an open-closed TQFT.
Catalogue: qt-def-open-closed-topological-quantum-field-theory. -/
theorem OpenClosedCobordismCategory.UncolouredTQFT.obj_circle_append_interval (Z : OpenClosedCobordismCategory.UncolouredTQFT C 𝒞) :
    Nonempty (Z.toFunctor.obj ⟨(ofSeq ![(0 : Fin 2)]).append (ofSeq ![1])⟩ ≅
      Z.toFunctor.obj ⟨ofSeq ![(0 : Fin 2)]⟩ ⊗ Z.toFunctor.obj ⟨ofSeq ![(1 : Fin 2)]⟩) :=
  ⟨eqToIso (congrArg Z.toFunctor.obj (Carrier.ext (IsDisjointUnionMonoidal.tensorObj_eq (C := C)
    ⟨ofSeq ![(0 : Fin 2)]⟩ ⟨ofSeq ![(1 : Fin 2)]⟩)).symm) ≪≫
    (Functor.Monoidal.μIso Z.toFunctor _ _).symm⟩

/-- Degenerate case: an open-closed TQFT sends the empty object `()` to the unit `𝟙` of `𝒞`, up to
isomorphism.
Catalogue: qt-def-open-closed-topological-quantum-field-theory. -/
theorem OpenClosedCobordismCategory.UncolouredTQFT.nonempty_iso_empty (Z : OpenClosedCobordismCategory.UncolouredTQFT C 𝒞) :
    Nonempty (Z.toFunctor.obj ⟨ofSeq (![] : Fin 0 → Fin 2)⟩ ≅ 𝟙_ 𝒞) :=
  ⟨eqToIso (congrArg Z.toFunctor.obj (Carrier.ext (eq_of_length_eq_zero (y := (𝟙_ C.Carrier).obj) rfl
    (IsDisjointUnionMonoidal.tensorUnit_length (C := C))))) ≪≫
    (Functor.Monoidal.εIso Z.toFunctor).symm⟩

variable {C 𝒞} {Z : C.Carrier ⥤ 𝒞} [Z.Braided] {K : KnowledgeableFrobenius 𝒞}

/-- `Ξ(∅) ≅ 𝟙` (through `ε`), `Ξ(interval) = A`, `Ξ(circle) = C` for the knowledgeable
Frobenius algebra `(A, C, ı, ı*)`.
Catalogue: qt-con-the-functor-realizing-the-equivalence-2cobext-th-k-frob. -/
theorem OpenClosedCobordismCategory.IsGeneratedBy.obj_empty_interval_circle
    (h : C.IsGeneratedBy Z K) : Nonempty (Z.obj ⟨ofSeq ([] : List (Fin 2)).get⟩ ≅ 𝟙_ 𝒞) ∧
      Z.obj ⟨ofSeq [(1 : Fin 2)].get⟩ = K.A ∧ Z.obj ⟨ofSeq [(0 : Fin 2)].get⟩ = K.C :=
  ⟨⟨eqToIso (congrArg Z.obj (Carrier.ext (eq_of_length_eq_zero (y := (𝟙_ C.Carrier).obj) rfl
    (IsDisjointUnionMonoidal.tensorUnit_length (C := C))))) ≪≫ (Functor.Monoidal.εIso Z).symm⟩,
    h.obj_interval, h.obj_circle⟩

/-- Characterisation: `Ξ` brackets to the left, `Ξ(0, 1, 1) = (C ⊗ A) ⊗ A`, and `Z(0, 1, 1) ≅
Ξ(0, 1, 1)` through `μ` of `Z`, with no strictness of `𝒞`.
Catalogue: qt-con-the-functor-realizing-the-equivalence-2cobext-th-k-frob. -/
theorem OpenClosedCobordismCategory.IsGeneratedBy.obj_circle_interval_interval
    (h : C.IsGeneratedBy Z K) : K.word [0, 1, 1] = (K.C ⊗ K.A) ⊗ K.A ∧
      Nonempty (Z.obj ⟨ofSeq [(0 : Fin 2), 1, 1].get⟩ ≅ K.word [0, 1, 1]) := by
  have e : (⟨ofSeq [(0 : Fin 2), 1, 1].get⟩ : C.Carrier) =
      (circleObj C ⊗ intervalObj C) ⊗ intervalObj C := by
    refine Carrier.ext ?_
    rw [IsDisjointUnionMonoidal.tensorObj_eq (C := C),
      IsDisjointUnionMonoidal.tensorObj_eq (C := C)]
    refine eq_of_cast rfl (fun i => ?_) (fun i => ?_) (fun i => ?_) <;> fin_cases i <;> rfl
  have hc : Z.obj (circleObj C) = K.C := h.obj_circle
  have ha : Z.obj (intervalObj C) = K.A := h.obj_interval
  exact ⟨rfl, ⟨eqToIso (congrArg Z.obj e) ≪≫ (Functor.Monoidal.μIso Z _ _).symm ≪≫
    whiskerRightIso (Functor.Monoidal.μIso Z _ _).symm _ ≪≫ eqToIso (by rw [hc, ha]; rfl)⟩⟩

/-- Characterisation: `Ξ` sends the open counit `ε_A` (a realisation of the generator), read
through `η` of `Z`, to the counit `ε[A]` of the open algebra, not to `ı* ≫ ε[C]`.
Catalogue: qt-con-the-functor-realizing-the-equivalence-2cobext-th-k-frob. -/
theorem OpenClosedCobordismCategory.IsGeneratedBy.map_counitOpen_heq_counit
    (h : C.IsGeneratedBy Z K) (f : intervalObj C ⟶ 𝟙_ C.Carrier)
    (f₀ : OpenClosedObject.Hom.{u} (ofSeq OpenClosedGenerator.counitOpen.sourceSeq.get)
      (ofSeq OpenClosedGenerator.counitOpen.targetSeq.get)) (hf : HEq f f₀)
    (hf₀ : OpenClosedGenerator.counitOpen.IsRealisedBy f₀) :
    HEq (Z.map f ≫ Functor.OplaxMonoidal.η Z) ε[K.A] :=
  h.map_counitOpen f f₀ hf hf₀

/-- Characterisation: `Ξ` sends the symmetry of two circles to the symmetry `τ_{C,C}` of `𝒞`,
conjugated by `μ` and `δ` of `Z` (a braided `Z` with `Z(0) = C`; `𝒞` need not be strict).
Catalogue: qt-con-the-functor-realizing-the-equivalence-2cobext-th-k-frob. -/
theorem OpenClosedCobordismCategory.IsGeneratedBy.map_braiding_circle (h : C.IsGeneratedBy Z K) :
    HEq (Functor.LaxMonoidal.μ Z (circleObj C) (circleObj C) ≫
      Z.map (β_ (circleObj C) (circleObj C)).hom ≫
        Functor.OplaxMonoidal.δ Z (circleObj C) (circleObj C)) (β_ K.C K.C).hom := by
  have hc : Z.obj (circleObj C) = K.C := h.obj_circle
  simp only [Functor.map_braiding, Category.assoc, Functor.Monoidal.μ_δ, Category.comp_id,
    Functor.Monoidal.μ_δ_assoc]
  rw [hc]

end Unlabelled

section Inhabitants

/-- Obstruction to a degenerate witness: in any `2Cob^ext(S)` the identity of every object `x` has
a representative `(f, Φ)`, a compact cobordism with black boundary `C_n⃗* ⊔ C_n⃗`.
Catalogue: qt-con-s-coloured-open-closed-cobordism-category. -/
theorem OpenClosedCobordismCategory.nonempty_homRep_id {S : Type v}
    (C : OpenClosedCobordismCategory.{u, v} S) (x : OpenClosedObject S) :
    Nonempty (OpenClosedObject.HomRep.{u} x x) :=
  (Quot.exists_rep (C.id x)).elim fun P _ => ⟨P⟩

/-- Obstruction, easiest instance: any `2Cob^ext` has a representative of the identity cylinder
`[0,1] × S¹` of the circle `(0)`, a nonempty compact `⟨2⟩`-surface, which Mathlib lacks.
Catalogue: qt-con-s-coloured-open-closed-cobordism-category. -/
theorem OpenClosedCobordismCategory.nonempty_homRep_circle
    (C : OpenClosedCobordismCategory.{u, 0} Unit) :
    Nonempty (OpenClosedObject.HomRep.{u} (ofSeq ![(0 : Fin 2)]) (ofSeq ![0])) :=
  C.nonempty_homRep_id _

end Inhabitants

end KnowledgeableTests
