import Canon.InfinityCat.IntegralTransform
import Canon.Lemmas.InfinityCat.LeftModuleConservative

/-!
# The data of an integral transform are covariant in the target

A monoidal functor `w : E ⟶ E'` carries the coCartesian squares that define an integral transform
with values in `E` to those with values in `E'`, the kernels by `w`.

## Main results

* `InfinityCat.selfTensored.exists_map`: a functor over `N(Δᵒᵖ)` that keeps coCartesian edges acts
  on the infinity-categories tensored over themselves.
* `InfinityCat.transformSquares.exists_map`: it acts on the squares of an integral transform.
* `InfinityCat.transformData.exists_map`: it acts on the data of an integral transform.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open SSet

namespace InfinityCat

namespace selfTensored

variable {X Y : SSet.{u}} {q : X ⟶ NDelta.{u} 1} {q' : Y ⟶ NDelta.{u} 1} {h : X ⟶ Y}

/-- A functor over `N(Δᵒᵖ)` that keeps coCartesian edges maps the marked edges to marked
edges. -/
theorem exists_map (hq : h ≫ q' = q)
    (hc : ∀ e : X _⦋1⦌, IsCoCartesianEdge q e → IsCoCartesianEdge q' (h.app _ e)) :
    ∃ k : (selfTensored q : SSet.{u}) ⟶ (selfTensored q' : SSet.{u}),
      k ≫ (selfTensored q').ι = (selfTensored q).ι ≫ (ihom (Δ[1] : SSet.{u})).map h := by
  refine ⟨Subcomplex.lift _ (range_le _ ?_ fun x => ?_), Subcomplex.lift_ι _ _⟩
  · rw [Category.assoc, ← Functor.map_comp, hq, ι_map]
    simp only [Category.assoc]
    rw [reassoc_of% map_arrowEnd h, reassoc_of% hq]
    rfl
  · change IsCoCartesianEdge q' (ihomEdge (((ihom (Δ[1] : SSet.{u})).map h).app _ x.1))
    rw [ihomEdge_ihomMap]
    exact hc _ (isCoCartesianEdge_vertex x)

variable {k : (selfTensored q : SSet.{u}) ⟶ (selfTensored q' : SSet.{u})}
  (hk : k ≫ (selfTensored q').ι = (selfTensored q).ι ≫ (ihom (Δ[1] : SSet.{u})).map h)

include hk in
/-- The map of marked edges applies the functor to the families without the marked entry. -/
theorem map_toOperad : k ≫ toOperad q' = toOperad q ≫ h := by
  rw [toOperad, reassoc_of% hk, map_arrowEnd]
  rfl

include hk in
/-- The map of marked edges applies the functor to marked sources. -/
theorem map_source : k ≫ source q' = source q ≫ h := by
  rw [source, reassoc_of% hk, map_arrowEnd]
  rfl

include hk in
/-- The map of marked edges lies over `N(Δᵒᵖ)`. -/
theorem map_toBase (hq : h ≫ q' = q) : k ≫ toBase q' = toBase q := by
  rw [toBase, reassoc_of% map_toOperad hk, hq]
  rfl

include hk in
/-- The map of marked edges keeps coCartesian edges. -/
theorem isCoCartesianEdge_map (hp : IsCoCartesianFibration q) (hp' : IsCoCartesianFibration q')
    (hc : ∀ e : X _⦋1⦌, IsCoCartesianEdge q e → IsCoCartesianEdge q' (h.app _ e))
    {e : (selfTensored q : SSet.{u}) _⦋1⦌} (he : IsCoCartesianEdge (toBase q) e) :
    IsCoCartesianEdge (toBase q') (k.app _ e) := by
  refine isCoCartesianEdge_toBase hp' ?_
  rw [← NatTrans.comp_app_apply, map_source hk, NatTrans.comp_app_apply]
  exact hc _ (isCoCartesianEdge_source hp he)

end selfTensored

variable {A B E E' : SSet.{u}} {qB : B ⟶ NDelta.{u} 1} {qE : E ⟶ NDelta.{u} 1}
  {qE' : E' ⟶ NDelta.{u} 1} {f : A ⟶ B} {hB : B ⟶ E} {w : E ⟶ E'}

/-- A monoidal functor acts on the squares of an integral transform, on inputs and outputs by
itself. -/
theorem transformSquares.exists_map (hE : IsCoCartesianFibration qE)
    (hE' : IsCoCartesianFibration qE') (hw : IsMonoidalFunctor qE qE' w) :
    ∃ t : transformSquares qE ⟶ transformSquares qE',
      t ≫ inputs qE' = inputs qE ≫ ((ihom (Δ[1] : SSet.{u})).map w ⊗ₘ w) ∧
        t ≫ output qE' ≫ (selfTensored qE').ι =
          output qE ≫ (selfTensored qE).ι ≫ (ihom (Δ[1] : SSet.{u})).map w := by
  obtain ⟨k, hk⟩ := selfTensored.exists_map hw.1 hw.2
  obtain ⟨K, hK⟩ := selfTensored.exists_map (selfTensored.map_toBase hk hw.1)
    fun _ he => selfTensored.isCoCartesianEdge_map hk hE hE' hw.2 he
  have hle : Subcomplex.range ((coCartesianArrows qE).ι ≫ (ihom (Δ[1] : SSet.{u})).map w) ≤
      coCartesianArrows qE' := range_le_fullSubcomplex _ fun x => by
    change IsCoCartesianEdge qE' (ihomEdge (((ihom (Δ[1] : SSet.{u})).map w).app _ x.1))
    rw [ihomEdge_ihomMap]
    exact hw.2 _ ((vertex_mem_fullSubcomplex_iff _).1 x.2)
  refine ⟨pullback.lift (pullback.fst _ _ ≫ Subcomplex.lift _ hle) (pullback.snd _ _ ≫ K) ?_,
    ?_, ?_⟩
  · have hc₀ := congrArg (· ≫ fst _ _) (pullback.condition
      (f := (coCartesianArrows qE).ι ≫
        CartesianMonoidalCategory.lift (arrowEnd E 0) ((ihom (Δ[1] : SSet.{u})).map qE))
      (g := CartesianMonoidalCategory.lift
        (selfTensored.source (selfTensored.toBase qE) ≫ selfTensored.source qE)
        (selfTensored.toBase (selfTensored.toBase qE) ≫ NDelta.lastIntervalArrow)))
    have hc₁ := congrArg (· ≫ snd _ _) (pullback.condition
      (f := (coCartesianArrows qE).ι ≫
        CartesianMonoidalCategory.lift (arrowEnd E 0) ((ihom (Δ[1] : SSet.{u})).map qE))
      (g := CartesianMonoidalCategory.lift
        (selfTensored.source (selfTensored.toBase qE) ≫ selfTensored.source qE)
        (selfTensored.toBase (selfTensored.toBase qE) ≫ NDelta.lastIntervalArrow)))
    simp only [Category.assoc, lift_fst, lift_snd] at hc₀ hc₁
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · simp only [Category.assoc, lift_fst, Subcomplex.lift_ι_assoc, map_arrowEnd]
      rw [reassoc_of% hc₀, reassoc_of% selfTensored.map_source hK,
        selfTensored.map_source hk]
    · simp only [Category.assoc, lift_snd, Subcomplex.lift_ι_assoc]
      rw [← Functor.map_comp, hw.1, hc₁,
        reassoc_of% selfTensored.map_toBase hK (selfTensored.map_toBase hk hw.1)]
  · refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · simp only [inputs, Category.assoc, lift_fst, tensorHom_fst, lift_fst_assoc,
        pullback.lift_snd_assoc]
      rw [reassoc_of% hK, ← Functor.map_comp, selfTensored.map_toOperad hk, Functor.map_comp]
    · simp only [inputs, Category.assoc, lift_snd, tensorHom_snd, lift_snd_assoc,
        pullback.lift_fst_assoc, Subcomplex.lift_ι_assoc, map_arrowEnd]
  · simp only [output, Category.assoc, pullback.lift_snd_assoc]
    rw [reassoc_of% selfTensored.map_toOperad hK, hk]

/-- A monoidal functor acts on the data of an integral transform, by itself on the kernels and on
the outputs. -/
theorem transformData.exists_map (hE : IsCoCartesianFibration qE)
    (hE' : IsCoCartesianFibration qE') (hw : IsMonoidalFunctor qE qE' w) :
    ∃ d : transformData qB f hB qE ⟶ transformData qB f (hB ≫ w) qE',
      d ≫ pullback.fst _ _ =
          pullback.fst _ _ ≫ (_ ◁ fibreMap w hw.1 (NDelta.corolla 1)) ∧
        d ≫ pullback.snd _ _ ≫ transformSquares.output qE' ≫ (selfTensored qE').ι =
          pullback.snd _ _ ≫ transformSquares.output qE ≫ (selfTensored qE).ι ≫
            (ihom (Δ[1] : SSet.{u})).map w := by
  obtain ⟨t, hti, hto⟩ := transformSquares.exists_map hE hE' hw
  refine ⟨pullback.lift (pullback.fst _ _ ≫ (_ ◁ fibreMap w hw.1 (NDelta.corolla 1)))
    (pullback.snd _ _ ≫ t) ?_, pullback.lift_fst _ _ _, ?_⟩
  · rw [Category.assoc, Category.assoc, hti, ← pullback.condition_assoc, tensorHom_comp_tensorHom,
      whiskerLeft_comp_tensorHom, Functor.map_comp, Category.assoc]
    rfl
  · rw [pullback.lift_snd_assoc, Category.assoc, hto]

end InfinityCat
