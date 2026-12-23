import Canon.Lemmas.DerivedGeometry.Cotangent.Formal.BaseChange
import Canon.Lemmas.InfinityCat.CoCartesianFunctorEdge
import Canon.Lemmas.InfinityCat.Stable.ParallelCoCartesian

/-!
# Transitivity of cotangent complexes

For a triangle `A ⟶ B ⟶ C` of algebras the universal derivations of its three maps and the zero
module of `B` lie over a pushout square of triangles of algebras.  So their modules form a pushout
square of pairs over the square of algebras `B ⟶ C`, `B ⟶ C`.  It is the composite of the square
of coCartesian maps along `B ⟶ C` with a square of modules over `C`, which is therefore a pushout
square of modules over `C`.

## Main results

* `DerivedGeometry.Cotangent.isCofibreSequenceAlong_of_isMapOver`: transitivity.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial Opposite
  Limits

noncomputable section

namespace DerivedGeometry.Cotangent

open InfinityCat CoCartesianOfPushout
open SSet (unitSquareTriangle unitSquareEdge unitSquareVertex)

attribute [local instance] SSet.quasicategory_infinityCategoryOfSpaces

variable {k : Type u} [CommRing k]

/-- A family on an interval at a simplex all of whose vertices are `i` is its value at `i`. -/
theorem app_eq_const {X : SSet.{u}} (f : (Δ[1] : SSet.{u}) ⟶ X) {i : Fin 2} {d}
    {y : (Δ[1] : SSet.{u}).obj d} (hy : y ∈ (vertexPart 1 i).obj d) :
    f.app d y = X.map
      (SimplexCategory.const d.unop ⦋0⦌ 0).op (f.app _ (SSet.stdSimplex.obj₀Equiv.symm i)) := by
  rw [show y = (Δ[1] : SSet.{u}).map (SimplexCategory.const d.unop ⦋0⦌ 0).op
    (SSet.stdSimplex.obj₀Equiv.symm i) from SSet.stdSimplex.ext _ _ fun l => hy l]
  exact NatTrans.naturality_apply f _ _

/-- The vertex of the triangle under a vertex of a triangle and the first coordinate of the
square: the first vertex, or the one after the coordinate. -/
def nextVertex : (Δ[2] : SSet.{u + 1}) ⊗ Δ[1] ⟶ Δ[2] :=
  mapOfPair ⟨fun p => if p.1 = 0 then 0 else ![1, 2] p.2, fun x y h => by
    obtain ⟨a, b⟩ := x
    obtain ⟨a', b'⟩ := y
    obtain ⟨h₁, h₂⟩ := Prod.mk_le_mk.1 h
    revert h₁ h₂
    revert a a' b b'
    decide⟩

/-- The first vertex replaced by the second coordinate of the square. -/
def firstVertex : (Δ[2] : SSet.{u + 1}) ⊗ Δ[1] ⟶ Δ[2] :=
  mapOfPair ⟨fun p => if p.1 = 0 then ![0, 1] p.2 else p.1, fun x y h => by
    obtain ⟨a, b⟩ := x
    obtain ⟨a', b'⟩ := y
    obtain ⟨h₁, h₂⟩ := Prod.mk_le_mk.1 h
    revert h₁ h₂
    revert a a' b b'
    decide⟩

/-- The square of triangles of a triangle `A ⟶ B ⟶ C`: the triangles of `A ⟶ B`, `A ⟶ C`,
`B ⟶ B` and `B ⟶ C`, the first coordinate along `B ⟶ C`. -/
def transitivityTriangles (s : (Δ[2] : SSet.{u + 1}) ⟶ animatedAlgebras k) :
    (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ (ihom (Δ[2] : SSet.{u + 1})).obj (animatedAlgebras k) :=
  curry (lift (Δ[2] ◁ fst _ _ ≫ nextVertex) (snd _ _ ≫ snd _ _) ≫ firstVertex ≫ s)

variable {s : (Δ[2] : SSet.{u + 1}) ⟶ animatedAlgebras k}

/-- The first vertices of the triangles. -/
theorem transitivityTriangles_evalAt_zero :
    transitivityTriangles s ≫ SSet.evalAt _ (SSet.stdSimplex.obj₀Equiv.symm 0) =
      snd _ _ ≫ SSet.stdSimplex.δ 2 ≫ s := by
  rw [InfinityCat.comp_evalAt, transitivityTriangles, uncurry_curry]
  refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun p => ?_)
  refine congrArg (s.app d) (SSet.stdSimplex.ext _ _ fun l => ?_)
  have key : ∀ a b : Fin 2, (if (if (0 : Fin 3) = 0 then (0 : Fin 3) else ![1, 2] b) = 0
      then (![0, 1] a : Fin 3) else if (0 : Fin 3) = 0 then 0 else ![1, 2] b) =
        Fin.succAbove 2 a := by decide
  exact key _ (SSet.stdSimplex.asOrderHom p.1 l)

/-- The other vertices of the triangles. -/
theorem transitivityTriangles_evalAt (i : Fin 3) (hi : i ≠ 0) :
    transitivityTriangles s ≫ SSet.evalAt _ (SSet.stdSimplex.obj₀Equiv.symm i) =
      fst _ _ ≫ SSet.stdSimplex.δ 0 ≫ s := by
  rw [InfinityCat.comp_evalAt, transitivityTriangles, uncurry_curry]
  refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun p => ?_)
  refine congrArg (s.app d) (SSet.stdSimplex.ext _ _ fun l => ?_)
  have key : ∀ (i : Fin 3) (a b : Fin 2), i ≠ 0 → (if (if i = 0 then (0 : Fin 3) else ![1, 2] b) = 0
      then (![0, 1] a : Fin 3) else if i = 0 then 0 else ![1, 2] b) =
        Fin.succAbove 0 b := by decide
  exact key i (SSet.stdSimplex.asOrderHom p.2 l) _ hi

/-- On the first side the triangles are those of the first square. -/
theorem transitivityTriangles_first (σ : (animatedAlgebras k) _⦋2⦌) :
    lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) ≫
        transitivityTriangles (SSet.yonedaEquiv.symm σ) ≫
          (ihom (Δ[2] : SSet.{u + 1})).map (animatedAlgebras.ι k) =
      SSet.yonedaEquiv.symm (firstSquare σ) ≫ mapTriangle k := by
  rw [firstSquare, Equiv.symm_apply_apply, mapTriangle, ← curry_natural_right_assoc, curry_pre_app,
    transitivityTriangles, ← curry_natural_right, ← curry_natural_left]
  refine congrArg curry (NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun p => ?_))
  refine congrArg (fun z => (animatedAlgebras.ι k).app d ((SSet.yonedaEquiv.symm σ).app d z))
    (SSet.stdSimplex.ext _ _ fun l => ?_)
  have key : ∀ (i : Fin 3) (b : Fin 2), (if (if i = 0 then (0 : Fin 3) else ![1, 2] b) = 0
      then (![0, 1] (0 : Fin 2) : Fin 3) else if i = 0 then 0 else ![1, 2] b) =
        (![![0, 0], ![1, 2]] (Fin.predAbove (1 : Fin 2) i) b : Fin 3) := by decide
  exact key _ _

/-- On the last side the triangles are those of the second square. -/
theorem transitivityTriangles_second (σ : (animatedAlgebras k) _⦋2⦌) :
    lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫
        transitivityTriangles (SSet.yonedaEquiv.symm σ) ≫
          (ihom (Δ[2] : SSet.{u + 1})).map (animatedAlgebras.ι k) =
      SSet.yonedaEquiv.symm (secondSquare σ) ≫ mapTriangle k := by
  rw [secondSquare, Equiv.symm_apply_apply, mapTriangle, ← curry_natural_right_assoc,
    curry_pre_app, transitivityTriangles, ← curry_natural_right, ← curry_natural_left]
  refine congrArg curry (NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun p => ?_))
  refine congrArg (fun z => (animatedAlgebras.ι k).app d ((SSet.yonedaEquiv.symm σ).app d z))
    (SSet.stdSimplex.ext _ _ fun l => ?_)
  have key : ∀ (i : Fin 3) (a : Fin 2),
      (if (if i = 0 then (0 : Fin 3) else ![1, 2] (1 : Fin 2)) = 0
        then (![0, 1] a : Fin 3) else if i = 0 then 0 else ![1, 2] (1 : Fin 2)) =
        (![![0, 1], ![2, 2]] (Fin.predAbove (1 : Fin 2) i) a : Fin 3) := by decide
  exact key _ _

/-- At the remaining corner the triangle is constant at `B`. -/
theorem transitivityTriangles_corner :
    ((transitivityTriangles s ≫ (ihom (Δ[2] : SSet.{u + 1})).map (animatedAlgebras.ι k)).app _
        (SSet.stdSimplex.obj₀Equiv.symm 0, SSet.stdSimplex.obj₀Equiv.symm 1)) =
      (squareZeroTriangle k).app _ ((zeroSection k).app _
        (s.app _ (SSet.stdSimplex.obj₀Equiv.symm 1))) := by
  let j : (Δ[0] : SSet.{u + 1}) ⟶ (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] :=
    SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0, SSet.stdSimplex.obj₀Equiv.symm 1)
  let B : (Δ[0] : SSet.{u + 1}) ⟶ animatedAlgebras k :=
    SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1) ≫ s
  suffices h : j ≫ transitivityTriangles s ≫
      (ihom (Δ[2] : SSet.{u + 1})).map (animatedAlgebras.ι k) =
        B ≫ zeroSection k ≫ squareZeroTriangle k by
    let v : (Δ[0] : SSet.{u + 1}) _⦋0⦌ := SSet.stdSimplex.obj₀Equiv.symm 0
    refine ((congrArg ((transitivityTriangles s ≫
      (ihom (Δ[2] : SSet.{u + 1})).map (animatedAlgebras.ι k)).app _)
        (const_app_vertex _ v)).symm.trans (congrArg (fun φ => φ.app _ v) h)).trans ?_
    exact congrArg (fun x => (squareZeroTriangle k).app _ ((zeroSection k).app _ (s.app _ x)))
      (const_app_vertex _ v)
  rw [zeroSection_squareZeroTriangle, transitivityTriangles, ← curry_natural_right,
    ← curry_natural_left, ← curry_natural_left, ← curry_natural_left, whiskerLeft_snd,
    whiskerLeft_snd_assoc]
  refine congrArg curry (NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun p => ?_))
  refine congrArg (fun z => (animatedAlgebras.ι k).app d (s.app d z))
    (SSet.stdSimplex.ext _ _ fun l => ?_)
  have key : ∀ i : Fin 3, (if (if i = 0 then (0 : Fin 3) else ![1, 2] (0 : Fin 2)) = 0
      then (![0, 1] (1 : Fin 2) : Fin 3) else if i = 0 then 0 else ![1, 2] (0 : Fin 2)) = 1 := by
    decide
  exact key _

/-- **Rectification.**  A pushout square of pairs whose arrows are constant at the last vertex
over a part with all the vertices is changed, off that part, into one whose algebras are the last
vertices of the triangles. -/
theorem exists_rectified_square (w : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ triangleArrows k)
    (w' : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ (ihom (Δ[2] : SSet.{u + 1})).obj (animatedAlgebras k))
    (hw : w ≫ arrowsBase k = w' ≫ (ihom (Δ[2] : SSet.{u + 1})).map (animatedAlgebras.ι k))
    (A : ((Δ[1] : SSet.{u + 1}) ⊗ Δ[1] : SSet.{u + 1}).Subcomplex)
    (hA : ∀ b : ((Δ[1] : SSet.{u + 1}) ⊗ Δ[1] : SSet.{u + 1}) _⦋0⦌, b ∈ A.obj (op ⦋0⦌))
    (hc : A.ι ≫ w ≫ lastArrows k = A.ι ≫ w ≫ constantLast k)
    (h : IsInitialExtension squareSpan.ι (w ≫ pullback.fst _ _)) :
    ∃ z : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ animatedModules k,
      IsInitialExtension squareSpan.ι z ∧ A.ι ≫ z = A.ι ≫ w ≫ pullback.fst _ _ ∧
        z ≫ animatedModules.toAlgebra k =
          w' ≫ SSet.evalAt _ (SSet.stdSimplex.obj₀Equiv.symm 2) := by
  have := innerFibration_toAlgebra (k := k)
  have := quasicategory_animatedAlgebras k
  obtain ⟨K, h₀, h₁, hK⟩ := exists_algebraHomotopy w w' hw
  obtain ⟨l, hl, hl₁, hlK⟩ := exists_lift_homotopy_one (p := animatedModules.toAlgebra k) A hA
    (snd _ _ ≫ A.ι ≫ w ≫ pullback.fst _ _) (w ≫ pullback.fst _ _) K
    (by rw [lift_snd_assoc, Category.id_comp])
    (by rw [hK A.ι hc]; simp only [Category.assoc])
    h₁.symm
    (fun n b _ _ => by
      let y : (A : SSet.{u + 1}) _⦋0⦌ := ⟨_, hA (((Δ[1] : SSet.{u + 1}) ⊗ Δ[1] : SSet.{u + 1}).map
        (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ (Fin.last _)).op b)⟩
      have e : lift (𝟙 (Δ[1] : SSet.{u + 1})) (SSet.const y) ≫
          snd _ _ ≫ A.ι ≫ w ≫ pullback.fst _ _ =
            SSet.const ((A.ι ≫ w ≫ pullback.fst _ _).app _ y) := by
        rw [lift_snd_assoc]
        exact SSet.const_comp _ _
      exact ⟨(SSet.Edge.InvStruct.invStructId ((A.ι ≫ w ≫ pullback.fst _ _).app _ y)).ofEq
        ((SSet.Edge.id_edge _).trans ((congrArg SSet.yonedaEquiv e).trans
          (SSet.yonedaEquiv_const_one _)).symm)⟩)
  refine ⟨HomInitial.endMap 0 _ ≫ l, ?_, ?_, ?_⟩
  · refine (isInitialExtension_iff_of_constant_components l rfl hl₁ fun b => ?_).2 h
    refine ⟨(A.ι ≫ w ≫ pullback.fst _ _).app _ ⟨b, hA b⟩, ?_⟩
    have e : lift (𝟙 (Δ[1] : SSet.{u + 1})) (SSet.const b) =
        lift (𝟙 _) (SSet.const (⟨b, hA b⟩ : (A : SSet.{u + 1}) _⦋0⦌)) ≫ Δ[1] ◁ A.ι := by
      rw [lift_whiskerLeft]
      exact congrArg (lift (𝟙 _))
        (NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun t => rfl))
    rw [e, Category.assoc, hl, lift_snd_assoc]
    exact SSet.const_comp _ _
  · have h' := HomInitial.endMap 0 (A : SSet.{u + 1}) ≫= hl
    refine Eq.trans rfl (h'.trans ?_)
    exact (lift_snd_assoc _ _ _).trans (Category.id_comp _)
  · rw [Category.assoc, hlK, h₀]

/-- **The square of pairs of a triangle of algebras.**  It is a pushout square over the square
`B ⟶ C`, `B ⟶ C`, with the pairs of the two maps as sides and the zero module of `B` as the
remaining corner. -/
theorem exists_transitivitySquare
    (hu : ∀ U, ∃ x : (underObjects (squareZeroTriangle k) U) _⦋0⦌, IsStronglyInitial x)
    (σ : (animatedAlgebras k) _⦋2⦌)
    (dF : (derivationsOf ((animatedAlgebraMaps k).δ 1 (firstSquare σ))) _⦋0⦌)
    (dH : (derivationsOf ((animatedAlgebraMaps k).δ 0 (firstSquare σ))) _⦋0⦌)
    (dG : (derivationsOf ((animatedAlgebraMaps k).δ 0 (secondSquare σ))) _⦋0⦌)
    (hF : IsCotangentComplex _ dF) (hH : IsCotangentComplex _ dH) (hG : IsCotangentComplex _ dG)
    {e₁ e₂ : (derivations k : SSet.{u + 1}) _⦋1⦌}
    (h₁ : derivations.IsMapOver (firstSquare σ) dF dH e₁)
    (h₂ : derivations.IsMapOver (secondSquare σ) dH dG e₂) :
    ∃ z : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ animatedModules k,
      IsInitialExtension squareSpan.ι z ∧
        z ≫ animatedModules.toAlgebra k =
          fst _ _ ≫ SSet.stdSimplex.δ 0 ≫ SSet.yonedaEquiv.symm σ ∧
        lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) ≫ z =
          SSet.yonedaEquiv.symm ((derivations.toPair k).app _ e₁) ∧
        lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ z =
          SSet.yonedaEquiv.symm ((derivations.toPair k).app _ e₂) ∧
        z.app _ (SSet.stdSimplex.obj₀Equiv.symm 0, SSet.stdSimplex.obj₀Equiv.symm 1) =
          (zeroSection k).app _ ((SSet.yonedaEquiv.symm σ).app _
            (SSet.stdSimplex.obj₀Equiv.symm 1)) := by
  let sq : SSet.{u + 1} := (Δ[1] : SSet.{u + 1}) ⊗ Δ[1]
  let s : (Δ[2] : SSet.{u + 1}) ⟶ animatedAlgebras k := SSet.yonedaEquiv.symm σ
  let γ₁ : (Δ[1] : SSet.{u + 1}) ⟶ (derivations k : SSet.{u + 1}) := SSet.yonedaEquiv.symm e₁
  let γ₂ : (Δ[1] : SSet.{u + 1}) ⟶ (derivations k : SSet.{u + 1}) := SSet.yonedaEquiv.symm e₂
  have hends : ∀ {f f' : (animatedAlgebraMaps k) _⦋0⦌} {t : (animatedAlgebraMaps k) _⦋1⦌}
      {d : (derivationsOf f) _⦋0⦌} {d' : (derivationsOf f') _⦋0⦌}
      {e : (derivations k : SSet.{u + 1}) _⦋1⦌}, derivations.IsMapOver t d d' e →
      (SSet.yonedaEquiv.symm e).app _ (SSet.stdSimplex.obj₀Equiv.symm 0) = d.1 ∧
        (SSet.yonedaEquiv.symm e).app _ (SSet.stdSimplex.obj₀Equiv.symm 1) = d'.1 ∧
          SSet.yonedaEquiv.symm e ≫ derivations.toMap k = SSet.yonedaEquiv.symm t := by
    intro f f' t d d' e he
    refine ⟨?_, ?_, ?_⟩
    · exact ((δ_one_yonedaEquiv _).symm.trans
        (congrArg _ (Equiv.apply_symm_apply _ e))).trans he.2.1
    · exact ((δ_zero_yonedaEquiv _).symm.trans
        (congrArg _ (Equiv.apply_symm_apply _ e))).trans he.2.2
    · apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply, he.1]
  obtain ⟨hF₁, hH₁, hs₁⟩ := hends h₁
  obtain ⟨hH₂, hG₂, hs₂⟩ := hends h₂
  let B₀ : (animatedAlgebras k) _⦋0⦌ := s.app _ (SSet.stdSimplex.obj₀Equiv.symm 1)
  let P₁ : sq.Subcomplex := (vertexPart 1 0).preimage (snd _ _)
  let P₂ : sq.Subcomplex := (vertexPart 1 1).preimage (fst _ _)
  let P₃ : sq.Subcomplex :=
    (vertexPart 1 0).preimage (fst _ _) ⊓ (vertexPart 1 1).preimage (snd _ _)
  let a₁ : (Δ[1] : SSet.{u + 1}) ⟶ triangleArrows k := γ₁ ≫ derivationArrows k
  let a₂ : (Δ[1] : SSet.{u + 1}) ⟶ triangleArrows k := γ₂ ≫ derivationArrows k
  let a₃ : (Δ[1] : SSet.{u + 1}) ⟶ triangleArrows k :=
    SSet.const ((zeroSection k).app _ B₀) ≫ identityArrows k
  obtain ⟨g', hg₁, hg₂⟩ := exists_glue P₁ P₂ (P₁ ⊔ P₂) le_rfl (P₁.ι ≫ fst _ _ ≫ a₁)
    (P₂.ι ≫ snd _ _ ≫ a₂) (fun d x hx₁ hx₂ => by
      change (derivationArrows k).app d (γ₁.app d x.1) = (derivationArrows k).app d (γ₂.app d x.2)
      refine congrArg ((derivationArrows k).app d) ?_
      exact (app_eq_const γ₁ hx₂).trans
        ((congrArg _ (hH₁.trans hH₂.symm)).trans (app_eq_const γ₂ hx₁).symm))
  obtain ⟨g, hg₁₂, hg₃⟩ := exists_glue (P₁ ⊔ P₂) P₃ (P₁ ⊔ P₂ ⊔ P₃) le_rfl g'
    (P₃.ι ≫ fst _ _ ≫ a₃) (fun d x hx h₃ => by
      rcases hx with h | h
      · exact absurd ((h 0).symm.trans (h₃.2 0)) (by decide)
      · exact absurd ((h₃.1 0).symm.trans (h 0)) (by decide))
  let A : sq.Subcomplex := P₁ ⊔ P₂ ⊔ P₃
  have hA : ∀ b : sq _⦋0⦌, b ∈ A.obj (op ⦋0⦌) := fun b => by
    have hv : ∀ (y : (Δ[1] : SSet.{u + 1}) _⦋0⦌) (i : Fin 2),
        SSet.stdSimplex.asOrderHom y 0 = i → y ∈ (vertexPart 1 i).obj (op ⦋0⦌) := fun y i h l =>
      (congrArg _ (Subsingleton.elim (α := Fin 1) l 0)).trans h
    rcases (by decide : ∀ a : Fin 2, a = 0 ∨ a = 1) (SSet.stdSimplex.asOrderHom b.2 0) with h | h
    · exact Or.inl (Or.inl (hv _ _ h))
    · rcases (by decide : ∀ a : Fin 2, a = 0 ∨ a = 1) (SSet.stdSimplex.asOrderHom b.1 0)
        with h' | h'
      · exact Or.inr ⟨hv _ _ h', hv _ _ h⟩
      · exact Or.inl (Or.inr (hv _ _ h'))
  -- the parts, as families
  have hcase : ∀ {d} (x : sq.obj d) (hx : x ∈ A.obj d),
      (x ∈ P₁.obj d ∧ g.app d ⟨x, hx⟩ = a₁.app d x.1) ∨
      (x ∈ P₂.obj d ∧ g.app d ⟨x, hx⟩ = a₂.app d x.2) ∨
      (x ∈ P₃.obj d ∧ g.app d ⟨x, hx⟩ = a₃.app d x.1) := fun {d} x hx => by
    rcases hx with (h | h) | h
    · exact Or.inl ⟨h, (hg₁₂ d x _ (Or.inl h)).trans (hg₁ d x _ h)⟩
    · exact Or.inr (Or.inl ⟨h, (hg₁₂ d x _ (Or.inr h)).trans (hg₂ d x _ h)⟩)
    · exact Or.inr (Or.inr ⟨h, hg₃ d x _ h⟩)
  -- the arrows at the vertices are initial
  have hinit : ∀ b : sq _⦋0⦌, IsInitialOver (arrowsBase k) (g.app _ ⟨b, hA b⟩) := fun b => by
    rcases hcase b (hA b) with ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ <;> rw [h]
    · obtain ⟨i, hi⟩ := SSet.stdSimplex.obj₀Equiv.symm.surjective b.1
      rw [← hi]
      obtain rfl | rfl : i = 0 ∨ i = 1 := (by decide : ∀ j : Fin 2, j = 0 ∨ j = 1) i
      · convert isInitialOver_derivationArrows hu hF using 1
        exact congrArg ((derivationArrows k).app _) hF₁
      · convert isInitialOver_derivationArrows hu hH using 1
        exact congrArg ((derivationArrows k).app _) hH₁
    · obtain ⟨i, hi⟩ := SSet.stdSimplex.obj₀Equiv.symm.surjective b.2
      rw [← hi]
      obtain rfl | rfl : i = 0 ∨ i = 1 := (by decide : ∀ j : Fin 2, j = 0 ∨ j = 1) i
      · convert isInitialOver_derivationArrows hu hH using 1
        exact congrArg ((derivationArrows k).app _) hH₂
      · convert isInitialOver_derivationArrows hu hG using 1
        exact congrArg ((derivationArrows k).app _) hG₂
    · convert isInitialOver_identityArrows B₀ using 1
      exact congrArg ((identityArrows k).app _) (const_app_vertex _ _)
  obtain ⟨w, hwA, hw⟩ := IsInitialOver.exists_extension (π := arrowsBase k) A hA g
    (transitivityTriangles s ≫ (ihom (Δ[2] : SSet.{u + 1})).map (animatedAlgebras.ι k))
    (by
      refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun ⟨x, hx⟩ => ?_)
      change (arrowsBase k).app d (g.app d ⟨x, hx⟩) = _
      rcases hcase x hx with ⟨h, e⟩ | ⟨h, e⟩ | ⟨h, e⟩ <;> rw [e]
      · have hb := (congrArg (γ₁ ≫ ·) (derivationArrows_base k)).trans
          ((congrArg (· ≫ mapTriangle k) hs₁).trans (transitivityTriangles_first σ).symm)
        refine (congrArg (fun φ => φ.app d x.1) hb).trans ?_
        exact congrArg ((transitivityTriangles s ≫
          (ihom (Δ[2] : SSet.{u + 1})).map (animatedAlgebras.ι k)).app d)
          (Prod.ext rfl (SSet.stdSimplex.ext _ _ fun l => (h l).symm))
      · have hb := (congrArg (γ₂ ≫ ·) (derivationArrows_base k)).trans
          ((congrArg (· ≫ mapTriangle k) hs₂).trans (transitivityTriangles_second σ).symm)
        refine (congrArg (fun φ => φ.app d x.2) hb).trans ?_
        exact congrArg ((transitivityTriangles s ≫
          (ihom (Δ[2] : SSet.{u + 1})).map (animatedAlgebras.ι k)).app d)
          (Prod.ext (SSet.stdSimplex.ext _ _ fun l => (h l).symm) rfl)
      · have hb : a₃ ≫ arrowsBase k = SSet.const ((transitivityTriangles s ≫
            (ihom (Δ[2] : SSet.{u + 1})).map (animatedAlgebras.ι k)).app _
              (SSet.stdSimplex.obj₀Equiv.symm 0, SSet.stdSimplex.obj₀Equiv.symm 1)) := by
          rw [Category.assoc, identityArrows_base, SSet.const_comp]
          exact congrArg (fun x => SSet.const x) transitivityTriangles_corner.symm
        refine (congrArg (fun φ => φ.app d x.1) hb).trans ?_
        refine (congrArg (fun φ => φ.app d x.1) (SSet.const_comp (X := (Δ[1] : SSet.{u + 1}))
          (SSet.stdSimplex.obj₀Equiv.symm 0, SSet.stdSimplex.obj₀Equiv.symm 1)
          (transitivityTriangles s ≫
            (ihom (Δ[2] : SSet.{u + 1})).map (animatedAlgebras.ι k))).symm).trans ?_
        exact congrArg ((transitivityTriangles s ≫
          (ihom (Δ[2] : SSet.{u + 1})).map (animatedAlgebras.ι k)).app d)
          (Prod.ext (SSet.stdSimplex.ext _ _ fun l => (h.1 l).symm)
            (SSet.stdSimplex.ext _ _ fun l => (h.2 l).symm)))
    (fun n b _ _ => hinit _)
  have hwA' : ∀ b : sq _⦋0⦌, w.app _ b = g.app _ ⟨b, hA b⟩ := fun b =>
    congrArg (fun φ => φ.app _ ⟨b, hA b⟩) hwA
  -- the pushout of pairs
  have hz := isInitialExtension_fst (S := squareSpan) w (transitivityTriangles s) hw
    (fun b => (hwA' b).symm ▸ hinit b) fun i => by
      by_cases hi : i = 0
      · subst hi
        rw [transitivityTriangles_evalAt_zero]
        exact isInitialExtension_firstColumn_span _
      · rw [transitivityTriangles_evalAt i hi]
        have h := isInitialExtension_squareSpan_swap
          (isInitialExtension_firstColumn_span (SSet.stdSimplex.δ 0 ≫ s))
        rwa [lift_snd_assoc] at h
  have hc : A.ι ≫ w ≫ lastArrows k = A.ι ≫ w ≫ constantLast k := by
    rw [reassoc_of% hwA, reassoc_of% hwA]
    refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun ⟨x, hx⟩ => ?_)
    change (lastArrows k).app d (g.app d ⟨x, hx⟩) = (constantLast k).app d (g.app d ⟨x, hx⟩)
    rcases hcase x hx with ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ <;> rw [e]
    · exact congrArg (fun φ => φ.app d (γ₁.app d x.1)) (derivationArrows_lastArrows k)
    · exact congrArg (fun φ => φ.app d (γ₂.app d x.2)) (derivationArrows_lastArrows k)
    · exact congrArg (fun φ => φ.app d
        ((SSet.const ((zeroSection k).app _ B₀) : (Δ[1] : SSet.{u + 1}) ⟶ _).app d x.1))
        (identityArrows_lastArrows k)
  obtain ⟨z, hzi, hzA, hza⟩ :=
    exists_rectified_square w (transitivityTriangles s) hw A hA hc hz
  have hzx : ∀ {d} (x : sq.obj d) (hx : x ∈ A.obj d),
      z.app d x = (pullback.fst _ _ : triangleArrows k ⟶ _).app d (g.app d ⟨x, hx⟩) :=
    fun {d} x hx => (congrArg (fun φ => φ.app d ⟨x, hx⟩) hzA).trans
      (congrArg (fun φ => (pullback.fst _ _ : triangleArrows k ⟶ _).app d (φ.app d ⟨x, hx⟩)) hwA)
  refine ⟨z, hzi, hza.trans (transitivityTriangles_evalAt 2 (by decide)), ?_, ?_, ?_⟩
  · refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun t => ?_)
    have h : (lift (𝟙 (Δ[1] : SSet.{u + 1}))
        (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0))).app d t ∈ P₁.obj d := fun _ => rfl
    refine (hzx _ (Or.inl (Or.inl h))).trans ?_
    refine (congrArg _ ((hg₁₂ _ _ _ (Or.inl h)).trans (hg₁ _ _ _ h))).trans ?_
    exact (congrArg (fun φ => φ.app d (γ₁.app d t)) (derivationArrows_fst k)).trans
      (congrArg (fun φ => φ.app d t) (SSet.yonedaEquiv_symm_comp e₁ (derivations.toPair k)))
  · refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun t => ?_)
    have h : (lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1))
        (𝟙 (Δ[1] : SSet.{u + 1}))).app d t ∈ P₂.obj d := fun _ => rfl
    refine (hzx _ (Or.inl (Or.inr h))).trans ?_
    refine (congrArg _ ((hg₁₂ _ _ _ (Or.inr h)).trans (hg₂ _ _ _ h))).trans ?_
    exact (congrArg (fun φ => φ.app d (γ₂.app d t)) (derivationArrows_fst k)).trans
      (congrArg (fun φ => φ.app d t) (SSet.yonedaEquiv_symm_comp e₂ (derivations.toPair k)))
  · have h : (SSet.stdSimplex.obj₀Equiv.symm 0, SSet.stdSimplex.obj₀Equiv.symm 1) ∈
        P₃.obj (op ⦋0⦌) := ⟨fun _ => rfl, fun _ => rfl⟩
    refine (hzx _ (Or.inr h)).trans ?_
    refine (congrArg _ (hg₃ _ _ _ h)).trans ?_
    refine (congrArg (fun φ => φ.app _ ((SSet.const ((zeroSection k).app _ B₀) :
      (Δ[1] : SSet.{u + 1}) ⟶ _).app _ (SSet.stdSimplex.obj₀Equiv.symm 0)))
        (identityArrows_fst k)).trans ?_
    exact const_app_vertex ((zeroSection k).app _ B₀)
      (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 2))

/-- **Transitivity.**  The maps of the cotangent complexes of a triangle of algebras form a
cofibre sequence along its last edge. -/
theorem isCofibreSequenceAlong_of_isMapOver
    (hu : ∀ U, ∃ x : (underObjects (squareZeroTriangle k) U) _⦋0⦌, IsStronglyInitial x)
    (hlift : ∀ (g : (animatedAlgebras k) _⦋1⦌) (m : (animatedModules k) _⦋0⦌),
      (animatedModules.toAlgebra k).app _ m = (animatedAlgebras k).δ 1 g →
        ∃ c, IsCoCartesianEdge (animatedModules.toAlgebra k) c ∧
          (animatedModules.toAlgebra k).app _ c = g ∧ (animatedModules k).δ 1 c = m)
    (σ : (animatedAlgebras k) _⦋2⦌)
    (dF : (derivationsOf ((animatedAlgebraMaps k).δ 1 (firstSquare σ))) _⦋0⦌)
    (dH : (derivationsOf ((animatedAlgebraMaps k).δ 0 (firstSquare σ))) _⦋0⦌)
    (dG : (derivationsOf ((animatedAlgebraMaps k).δ 0 (secondSquare σ))) _⦋0⦌)
    (hF : IsCotangentComplex _ dF) (hH : IsCotangentComplex _ dH) (hG : IsCotangentComplex _ dG)
    {e₁ e₂ : (derivations k : SSet.{u + 1}) _⦋1⦌}
    (h₁ : derivations.IsMapOver (firstSquare σ) dF dH e₁)
    (h₂ : derivations.IsMapOver (secondSquare σ) dH dG e₂) :
    animatedModules.IsCofibreSequenceAlong ((animatedAlgebras k).δ 0 σ)
      ((derivations.toPair k).app _ e₁) ((derivations.toPair k).app _ e₂) := by
  have := innerFibration_toAlgebra (k := k)
  have := quasicategory_animatedAlgebras k
  obtain ⟨z, hz, hza, hz₁, hz₂, hz₀⟩ := exists_transitivitySquare hu σ dF dH dG hF hH hG h₁ h₂
  let gA : (Δ[1] : SSet.{u + 1}) ⟶ animatedAlgebras k :=
    SSet.stdSimplex.δ 0 ≫ SSet.yonedaEquiv.symm σ
  have hgA : SSet.yonedaEquiv gA = (animatedAlgebras k).δ 0 σ := by
    rw [yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
  let B₀ := (SSet.yonedaEquiv.symm σ).app _ (SSet.stdSimplex.obj₀Equiv.symm (1 : Fin 3))
  -- the coCartesian maps along the edge
  obtain ⟨c, hc, hca, hc₁⟩ := hlift ((animatedAlgebras k).δ 0 σ)
    (z.app _ (SSet.stdSimplex.obj₀Equiv.symm 0, SSet.stdSimplex.obj₀Equiv.symm 0)) (by
      rw [← hgA, δ_one_yonedaEquiv]
      exact congrArg (fun φ => φ.app _
        (SSet.stdSimplex.obj₀Equiv.symm 0, SSet.stdSimplex.obj₀Equiv.symm 0)) hza)
  let P₀ : ((Δ[1] : SSet.{u + 1}) ⊗ Δ[1] : SSet.{u + 1}).Subcomplex :=
    (vertexPart 1 0).preimage (snd _ _)
  let P₁ : ((Δ[1] : SSet.{u + 1}) ⊗ Δ[1] : SSet.{u + 1}).Subcomplex :=
    (vertexPart 1 1).preimage (snd _ _)
  let f₀ : (Δ[1] : SSet.{u + 1}) ⟶ animatedModules k := SSet.yonedaEquiv.symm c
  let f₁ : (Δ[1] : SSet.{u + 1}) ⟶ animatedModules k := gA ≫ zeroSection k
  obtain ⟨G₀, hG₀, hG₁⟩ := exists_glue P₀ P₁ (P₀ ⊔ P₁) le_rfl (P₀.ι ≫ fst _ _ ≫ f₀)
    (P₁.ι ≫ fst _ _ ≫ f₁) (fun d x h h' => absurd ((h 0).symm.trans (h' 0)) (by decide))
  let V : (Δ[1] : SSet.{u + 1}).Subcomplex := vertexPart 1 0 ⊔ vertexPart 1 1
  let toP : (Δ[1] : SSet.{u + 1}) ⊗ (V : SSet.{u + 1}) ⟶ (P₀ ⊔ P₁ :) :=
    SSet.Subcomplex.lift (Δ[1] ◁ V.ι) (by
      rintro d _ ⟨⟨t, a, ha⟩, rfl⟩
      exact ha)
  have hV : ∀ b : (Δ[1] : SSet.{u + 1}) _⦋0⦌, b ∈ V.obj (op ⦋0⦌) := fun b =>
    ((by decide : ∀ a : Fin 2, a = 0 ∨ a = 1) (SSet.stdSimplex.asOrderHom b 0)).imp
      (fun h l => (congrArg _ (Subsingleton.elim (α := Fin 1) l 0)).trans h)
      fun h l => (congrArg _ (Subsingleton.elim (α := Fin 1) l 0)).trans h
  have hf₀ : f₀ ≫ animatedModules.toAlgebra k = gA := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, hca, hgA]
  have hf₁ : f₁ ≫ animatedModules.toAlgebra k = gA := by
    rw [Category.assoc, zeroSection_toAlgebra, Category.comp_id]
  have hstart₀ : f₀.app _ (SSet.stdSimplex.obj₀Equiv.symm 0) =
      z.app _ (SSet.stdSimplex.obj₀Equiv.symm 0, SSet.stdSimplex.obj₀Equiv.symm 0) :=
    ((δ_one_yonedaEquiv _).symm.trans (congrArg _ (Equiv.apply_symm_apply _ c))).trans hc₁
  have hstart₁ : f₁.app _ (SSet.stdSimplex.obj₀Equiv.symm 0) =
      z.app _ (SSet.stdSimplex.obj₀Equiv.symm 0, SSet.stdSimplex.obj₀Equiv.symm 1) := by
    refine Eq.trans ?_ hz₀.symm
    exact congrArg (fun x => (zeroSection k).app _ ((SSet.yonedaEquiv.symm σ).app _ x))
      (SSet.stdSimplex.ext _ _ fun _ => rfl)
  obtain ⟨L, hL, hL₀, hLa⟩ := exists_lift_homotopy_zero (p := animatedModules.toAlgebra k) V hV
    (toP ≫ G₀) (lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ z) (fst _ _ ≫ gA)
    (by
      refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun ⟨a, ha⟩ => ?_)
      let t := (SSet.const (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 2)) :
        (Δ[1] : SSet.{u + 1}) ⟶ Δ[1]).app d a
      change G₀.app d ⟨(t, a), ha⟩ = z.app d (t, a)
      rcases ha with h | h
      · refine (hG₀ d (t, a) _ h).trans ?_
        refine (app_eq_const f₀ (i := 0) (fun _ => rfl)).trans ?_
        rw [hstart₀]
        refine (NatTrans.naturality_apply z _ _).symm.trans (congrArg (z.app d) ?_)
        exact Prod.ext (SSet.stdSimplex.ext _ _ fun _ => rfl)
          (SSet.stdSimplex.ext _ _ fun l => (h l).symm)
      · refine (hG₁ d (t, a) _ h).trans ?_
        refine (app_eq_const f₁ (i := 0) (fun _ => rfl)).trans ?_
        rw [hstart₁]
        refine (NatTrans.naturality_apply z _ _).symm.trans (congrArg (z.app d) ?_)
        exact Prod.ext (SSet.stdSimplex.ext _ _ fun _ => rfl)
          (SSet.stdSimplex.ext _ _ fun l => (h l).symm))
    (by
      refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun ⟨t, a, ha⟩ => ?_)
      change (animatedModules.toAlgebra k).app d (G₀.app d ⟨(t, a), ha⟩) = gA.app d t
      rcases ha with h | h
      · exact (congrArg _ (hG₀ d (t, a) _ h)).trans (congrArg (fun φ => φ.app d t) hf₀)
      · exact (congrArg _ (hG₁ d (t, a) _ h)).trans (congrArg (fun φ => φ.app d t) hf₁))
    (by rw [Category.assoc, hza, lift_fst_assoc])
    (fun n b _ hb => by
      have h0 : SSet.stdSimplex.asOrderHom b 0 = 0 := by
        by_contra h
        exact hb (Or.inr fun l => le_antisymm (Fin.le_last _)
          (((by decide : ∀ a : Fin 2, a ≠ 0 → a = 1) _ h).symm.le.trans
            ((SSet.stdSimplex.asOrderHom b).monotone (Fin.zero_le l))))
      refine (congrArg (IsCoCartesianEdge _) ?_).mpr hc
      refine (congrArg SSet.yonedaEquiv ?_).trans (Equiv.apply_symm_apply _ c)
      refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun t => ?_)
      let y := toP.app d ((lift (𝟙 (Δ[1] : SSet.{u + 1})) (SSet.const (⟨_, hV
        ((Δ[1] : SSet.{u + 1}).map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ 0).op b)⟩ :
          (V : SSet.{u + 1}) _⦋0⦌))).app d t)
      have m : y.1.2 ∈ (vertexPart 1 0).obj d := fun _ => h0
      exact hG₀ d y.1 y.2 m)
  have hLf : ∀ {i : Fin 2} (f : (Δ[1] : SSet.{u + 1}) ⟶ animatedModules k),
      (∀ {d} (x : ((Δ[1] : SSet.{u + 1}) ⊗ Δ[1] : SSet.{u + 1}).obj d)
        (hx : x.2 ∈ (vertexPart 1 i).obj d),
        G₀.app d ⟨x, (by
          obtain rfl | rfl : i = 0 ∨ i = 1 := (by decide : ∀ j : Fin 2, j = 0 ∨ j = 1) i
          exacts [Or.inl hx, Or.inr hx])⟩ = f.app d x.1) →
      lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) ≫ L = f := fun {i} f hf => by
    refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun t => ?_)
    let a := (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i) :
      (Δ[1] : SSet.{u + 1}) ⟶ Δ[1]).app d t
    have ha : a ∈ V.obj d := by
      obtain rfl | rfl : i = 0 ∨ i = 1 := (by decide : ∀ j : Fin 2, j = 0 ∨ j = 1) i
      exacts [Or.inl fun _ => rfl, Or.inr fun _ => rfl]
    exact (congrArg (fun φ => φ.app d (t, ⟨a, ha⟩)) hL).trans (hf (t, a) fun _ => rfl)
  have hLc : lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) ≫ L = f₀ :=
    hLf f₀ fun x hx => hG₀ _ x _ hx
  have hLz : lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) ≫ L = f₁ :=
    hLf f₁ fun x hx => hG₁ _ x _ hx
  have he : ∀ a : Fin 2, IsCoCartesianEdge (animatedModules.toAlgebra k)
      (SSet.yonedaEquiv (lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm a)) ≫ L)) :=
    fun a => by
      obtain rfl | rfl : a = 0 ∨ a = 1 := (by decide : ∀ j : Fin 2, j = 0 ∨ j = 1) a
      · rw [hLc, Equiv.apply_symm_apply]
        exact hc
      · rw [hLz, SSet.yonedaEquiv_comp]
        exact isCoCartesianEdge_zeroSection _
  have hflat : IsInitialExtension squareSpan.ι (fst (Δ[1] : SSet.{u + 1}) Δ[1] ≫ gA) := by
    have h := isInitialExtension_squareSpan_swap (isInitialExtension_firstColumn_span gA)
    rwa [lift_snd_assoc] at h
  have hLi : IsInitialExtension squareSpan.ι L :=
    isInitialExtension_of_isCoCartesianEdge_sides L (by rw [hLa]; exact hflat) he
  -- the rectangle
  let rect : SSet.{u + 1} := (Δ[2] : SSet.{u + 1}) ⊗ Δ[1]
  obtain ⟨G, hGL, hGz⟩ := exists_glue (omitColumn 2 : rect.Subcomplex) (omitColumn 1)
    (omitColumn 2 ⊔ omitColumn 1) le_rfl
    ((omitColumn 2).ι ≫ columnRetraction 2 ≫ L) ((omitColumn 1).ι ≫ columnRetraction 1 ≫ z)
    (fun d x h₂ h₁ => by
      have h0 : ∀ l, SSet.stdSimplex.asOrderHom x.1 l = 0 := fun l =>
        (by decide : ∀ a : Fin 3, a ≠ 2 → a ≠ 1 → a = 0) _ (h₂ l) (h₁ l)
      let t := (SSet.const (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 2)) :
        (Δ[1] : SSet.{u + 1}) ⟶ Δ[1]).app d x.2
      have e : ∀ i, (columnRetraction i).app d x = (t, x.2) := fun i =>
        Prod.ext (SSet.stdSimplex.ext _ _ fun l => (congrArg (fun a =>
          (![![0, 0, 1], ![0, 1, 1], ![0, 1, 1]] i a : Fin 2)) (h0 l)).trans
            ((by decide : ∀ i : Fin 3,
              (![![0, 0, 1], ![0, 1, 1], ![0, 1, 1]] i 0 : Fin 2) = 0) i)) rfl
      change L.app d ((columnRetraction 2).app d x) = z.app d ((columnRetraction 1).app d x)
      rw [e, e]
      exact congrArg (fun φ => φ.app d x.2) hL₀)
  let horn : (Δ[2] : SSet.{u + 1}).Subcomplex := Λ[0 + 2, 0]
  let toT : (Δ[1] : SSet.{u + 1}) ⊗ (horn : SSet.{u + 1}) ⟶
      (omitColumn 2 ⊔ omitColumn 1 : rect.Subcomplex) :=
    SSet.Subcomplex.lift (Δ[1] ◁ horn.ι ≫ lift (snd _ _) (fst _ _)) (by
      rintro d _ ⟨⟨a, j, hj⟩, rfl⟩
      by_contra h
      obtain ⟨l₂, hl₂⟩ := not_forall.1 (not_or.1 h).1
      obtain ⟨l₁, hl₁⟩ := not_forall.1 (not_or.1 h).2
      refine hj (Set.eq_univ_of_forall fun i => ?_)
      obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 :=
        (by decide : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2) i
      exacts [Or.inr rfl, Or.inl ⟨l₁, not_not.1 hl₁⟩, Or.inl ⟨l₂, not_not.1 hl₂⟩])
  obtain ⟨D', hD', hD'a⟩ := exists_lift_horn_zero_family (p := animatedModules.toAlgebra k)
    inferInstance (L := (Δ[1] : SSet.{u + 1})) (n := 0) (toT ≫ G)
    (snd _ _ ≫ SSet.stdSimplex.σ 1 ≫ gA)
    (by
      refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun ⟨a, j, hj⟩ => ?_)
      change (animatedModules.toAlgebra k).app d (G.app d ⟨(j, a), _⟩) = _
      rcases (toT.app d (a, ⟨j, hj⟩)).2 with h | h
      · refine (congrArg _ (hGL d (j, a) _ h)).trans ?_
        refine (congrArg (fun φ => φ.app d ((columnRetraction 2).app d (j, a))) hLa).trans ?_
        exact congrArg (gA.app d) (SSet.stdSimplex.ext _ _ fun l =>
          (by decide : ∀ b : Fin 3, (![![0, 0, 1], ![0, 1, 1], ![0, 1, 1]] 2 b : Fin 2) =
            Fin.predAbove (1 : Fin 2) b) (SSet.stdSimplex.asOrderHom j l))
      · refine (congrArg _ (hGz d (j, a) _ h)).trans ?_
        refine (congrArg (fun φ => φ.app d ((columnRetraction 1).app d (j, a))) hza).trans ?_
        exact congrArg (gA.app d) (SSet.stdSimplex.ext _ _ fun l =>
          (by decide : ∀ b : Fin 3, (![![0, 0, 1], ![0, 1, 1], ![0, 1, 1]] 1 b : Fin 2) =
            Fin.predAbove (1 : Fin 2) b) (SSet.stdSimplex.asOrderHom j l)))
    (fun a => by
      obtain ⟨i, rfl⟩ := SSet.stdSimplex.obj₀Equiv.symm.surjective a
      refine (congrArg (IsCoCartesianEdge _) ?_).mpr (he i)
      have h : ((hornInitialEdge 0).1, (Δ[1] : SSet.{u + 1}).σ 0
          (SSet.stdSimplex.obj₀Equiv.symm i)) ∈ (omitColumn 2 : rect.Subcomplex).obj (op ⦋1⦌) :=
        fun l e => (by decide : ∀ a : Fin 2, (![0, 1] a : Fin 3) ≠ 2) l
          (by fin_cases l <;> exact e)
      refine (hGL _ _ _ h).trans (congrArg (L.app _) ?_)
      exact Prod.ext (SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl)
        (SSet.stdSimplex.ext _ _ fun l => rfl))
  let D : rect ⟶ animatedModules k := lift (snd _ _) (fst _ _) ≫ D'
  have hDG : ∀ {d} (x : rect.obj d)
      (hx : x ∈ (omitColumn 2 ⊔ omitColumn 1 : rect.Subcomplex).obj d),
      D.app d x = G.app d ⟨x, hx⟩ := fun {d} x hx => by
    have hj : x.1 ∈ horn.obj d := fun hu => by
      rcases hx with h | h
      · rcases Set.eq_univ_iff_forall.1 hu 2 with ⟨l, hl⟩ | hl
        · exact h l hl
        · exact absurd hl (by decide)
      · rcases Set.eq_univ_iff_forall.1 hu 1 with ⟨l, hl⟩ | hl
        · exact h l hl
        · exact absurd hl (by decide)
    exact congrArg (fun φ => φ.app d (x.2, ⟨x.1, hj⟩)) hD'
  have hD₂ : SSet.stdSimplex.δ 2 ▷ (Δ[1] : SSet.{u + 1}) ≫ D = L := by
    refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_)
    let y := (SSet.stdSimplex.δ 2 ▷ (Δ[1] : SSet.{u + 1})).app d x
    have hy : y ∈ (omitColumn 2 : rect.Subcomplex).obj d := fun l => Fin.succAbove_ne 2 _
    exact ((hDG y (Or.inl hy)).trans (hGL d y _ hy)).trans
      (congrArg (fun φ => L.app d (φ.app d x)) (columnInclusion_retraction 2))
  have hD₁ : SSet.stdSimplex.δ 1 ▷ (Δ[1] : SSet.{u + 1}) ≫ D = z := by
    refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_)
    let y := (SSet.stdSimplex.δ 1 ▷ (Δ[1] : SSet.{u + 1})).app d x
    have hy : y ∈ (omitColumn 1 : rect.Subcomplex).obj d := fun l => Fin.succAbove_ne 1 _
    exact ((hDG y (Or.inr hy)).trans (hGz d y _ hy)).trans
      (congrArg (fun φ => z.app d (φ.app d x)) (columnInclusion_retraction 1))
  -- the square of modules over the last algebra
  let C : (animatedAlgebras k) _⦋0⦌ := (animatedAlgebras k).δ 0 ((animatedAlgebras k).δ 0 σ)
  let R₀ := SSet.stdSimplex.δ 0 ▷ (Δ[1] : SSet.{u + 1}) ≫ D
  have hC : gA.app _ (SSet.stdSimplex.obj₀Equiv.symm 1) = C := by
    rw [← δ_zero_yonedaEquiv, hgA]
  have hDa : D ≫ animatedModules.toAlgebra k = fst _ _ ≫ SSet.stdSimplex.σ 1 ≫ gA := by
    rw [Category.assoc, hD'a, lift_snd_assoc]
  have hR₀ : R₀ ≫ animatedModules.toAlgebra k = SSet.const C := by
    rw [Category.assoc, hDa, whiskerRight_fst_assoc, ← hC, ← SSet.const_comp, ← Category.assoc,
      ← Category.assoc]
    refine congrArg (· ≫ gA) (NatTrans.ext (funext fun d =>
      ConcreteCategory.hom_ext _ _ fun x => SSet.stdSimplex.ext _ _ fun l => ?_))
    exact (by decide : ∀ a : Fin 2, Fin.predAbove (1 : Fin 2) (Fin.succAbove 0 a) = 1) _
  let R : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ (modulesOver C : SSet.{u + 1}) :=
    SSet.Subcomplex.lift R₀ (range_le_fibre _ _ _ hR₀)
  have hRpush : SSet.IsPushoutSquare ((unitSquareTriangle 0 1).map R)
      ((unitSquareTriangle 1 0).map R) := by
    refine isPushoutSquare_fibre R ?_ ?_
    · rw [SSet.Subcomplex.lift_ι, ← isPushoutSquare_iff_isInitialExtension]
      refine isPushoutSquare_right ?_ ?_
      · rw [hD₂, isPushoutSquare_iff_isInitialExtension]
        exact hLi
      · rw [hD₁, isPushoutSquare_iff_isInitialExtension]
        exact hz
    · have h := isInitialExtension_firstColumn_span
        (SSet.const C : (Δ[1] : SSet.{u + 1}) ⟶ animatedAlgebras k)
      rwa [SSet.comp_const] at h
  have hzero : SSet.IsZeroVertex (modulesOver C : SSet.{u + 1})
      (R.app _ (unitSquareVertex 0 1)) := by
    convert isZeroVertex_zeroObject C using 1
    refine Subtype.ext ?_
    let x : rect _⦋0⦌ := (SSet.stdSimplex.obj₀Equiv.symm 1, SSet.stdSimplex.obj₀Equiv.symm 1)
    have hx : x ∈ (omitColumn 2 : rect.Subcomplex).obj (op ⦋0⦌) := fun _ =>
      (by decide : (1 : Fin 3) ≠ 2)
    refine (congrArg (D.app _) (show _ = x from Prod.ext (SSet.stdSimplex.ext _ _ fun _ => rfl)
      (SSet.stdSimplex.ext _ _ fun _ => rfl))).trans ?_
    refine (hDG x (Or.inl hx)).trans ((hGL _ x _ hx).trans ?_)
    refine Eq.trans ?_ (congrArg ((zeroSection k).app _) hC)
    refine Eq.trans ?_ (congrArg (fun φ => φ.app _ (SSet.stdSimplex.obj₀Equiv.symm 1)) hLz)
    exact congrArg (L.app _) (Prod.ext (SSet.stdSimplex.ext _ _ fun _ => rfl)
      (SSet.stdSimplex.ext _ _ fun _ => rfl))
  -- the triangle
  let row : (Δ[2] : SSet.{u + 1}) ⟶ rect :=
    lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0))
  have hrow : ∀ i : Fin 3, (animatedModules k).δ i (SSet.yonedaEquiv (row ≫ D)) =
      SSet.yonedaEquiv (lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) ≫
        SSet.stdSimplex.δ i ▷ (Δ[1] : SSet.{u + 1}) ≫ D) := fun i => by
    rw [← yonedaEquiv_δ_comp]
    rfl
  have hd₂ : (animatedModules k).δ 2 (SSet.yonedaEquiv (row ≫ D)) = c := by
    rw [hrow, hD₂, hLc, Equiv.apply_symm_apply]
  refine ⟨SSet.yonedaEquiv (row ≫ D), ?_, hd₂.symm ▸ hc, ?_, ?_⟩
  · rw [← SSet.yonedaEquiv_comp, Category.assoc, hDa, lift_fst_assoc, Category.id_comp,
      SSet.stdSimplex.yonedaEquiv_σ_comp, hgA]
  · rw [hrow, hD₁, hz₁, Equiv.apply_symm_apply]
  refine ⟨_, _, _, _, (unitSquareEdge 0 0 1 0).map R, (unitSquareEdge 1 0 1 1).map R,
    (unitSquareEdge 0 0 0 1).map R, (unitSquareEdge 0 1 1 1).map R,
    (unitSquareEdge 0 0 1 1).map R, (unitSquareTriangle 0 1).map R,
    (unitSquareTriangle 1 0).map R, ?_, ?_, hzero, hRpush⟩
  · rw [hrow]
    exact congrArg (R₀.app _) (Prod.ext
      (SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl)
      (SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl))
  · refine Eq.trans ?_ ((congrArg SSet.yonedaEquiv hz₂).trans (Equiv.apply_symm_apply _ _))
    rw [← hD₁]
    exact congrArg (D.app _) (Prod.ext
      (SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl)
      (SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl))

end DerivedGeometry.Cotangent
