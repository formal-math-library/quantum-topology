import Canon.Lemmas.ComplementaryLemmas.Ambidexterity.Diagonal
import Canon.Lemmas.ComplementaryLemmas.Ambidexterity.PrismMap
import Canon.Lemmas.InfinityCat.CompactObjects.SquareTriangles
import Canon.AlgebraicTopology.Quasicategory.Ambidexterity.Basic

/-!
# The cylinder of a kernel pair

The diagonal of a kernel pair of `f : x ⟶ y` gives a cylinder on the square: it starts at the square
with two identity edges of `x`, ends at the pullback square and moves only the first corner.  If two
squares with cylinders of this kind are joined by a family of squares, so are the cylinders, because
a pullback square is final over its cospan.

## Main results

* `ComplementaryLemmas.exists_kernelPairCylinder`: the cylinder of a kernel pair.
* `ComplementaryLemmas.exists_extension_of_isPullbackSquare`: extension of families of squares.
* `ComplementaryLemmas.exists_cylinderMap`: maps of cylinders.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat
open FoundationalLemmas.Spectrification

namespace ComplementaryLemmas

variable {X : SSet.{u}}

/-- The vertex `0` of the interval, as a simplicial subset. -/
def intervalStart : (Δ[1] : SSet.{u}).Subcomplex where
  obj _ := {s | ∀ l, stdSimplex.asOrderHom s l = 0}
  map φ _ hs l := hs (φ.unop.toOrderHom l)

/-- The map `Δ[1] ⊗ Δ[2] ⟶ Δ[3]` that keeps the last two vertices of the triangle and sends the
first one to an edge. -/
def spreadFirst : (Δ[1] : SSet.{u}) ⊗ Δ[2] ⟶ Δ[3] :=
  mapOfPair ⟨fun x => if x.2 = 0 then (if x.1 = 0 then 0 else 1) else if x.2 = 1 then 2 else 3,
    by unfold Monotone; decide⟩

/-- Simplices of a standard simplex in a face. -/
theorem yonedaEquiv_symm_app_face {n : ℕ} (t : X _⦋n + 1⦌) (i : Fin (n + 2)) {d : SimplexCategoryᵒᵖ}
    {x : (Δ[n + 1] : SSet.{u}).obj d} {y : (Δ[n] : SSet.{u}).obj d}
    (h : ∀ l, stdSimplex.asOrderHom x l = i.succAbove (stdSimplex.asOrderHom y l)) :
    (SSet.yonedaEquiv.symm t).app d x = (SSet.yonedaEquiv.symm (X.δ i t)).app d y := by
  rw [← stdSimplex.δ_comp_yonedaEquiv_symm]
  exact congrArg ((SSet.yonedaEquiv.symm t).app d) (SSet.stdSimplex.ext _ _ h)

/-- The faces of a simplex, as values of the map that it names. -/
theorem yonedaEquiv_symm_app_succAbove {n : ℕ} (t : X _⦋n + 1⦌) (i : Fin (n + 2))
    {x : (Δ[n + 1] : SSet.{u}) _⦋n⦌} (h : ∀ l, stdSimplex.asOrderHom x l = i.succAbove l) :
    (SSet.yonedaEquiv.symm t).app _ x = X.δ i t :=
  (yonedaEquiv_symm_app_face t i (y := stdSimplex.objEquiv.symm (𝟙 _)) h).trans
    (SSet.yonedaEquiv.apply_symm_apply (X.δ i t))

/-- Two 3-simplices with a common face give a cylinder on the square. -/
theorem exists_diagonalCylinder {t₁ t₂ : X _⦋3⦌} (h : X.δ 2 t₁ = X.δ 2 t₂) :
    ∃ F : ((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[1] ⟶ X, ∀ d (i j s : (Δ[1] : SSet.{u}).obj d),
      ((∀ l, stdSimplex.asOrderHom i l ≤ stdSimplex.asOrderHom j l) → F.app d ((i, j), s) =
        (SSet.yonedaEquiv.symm t₁).app d (spreadFirst.app d (s, squareRetraction.app d (j, i)))) ∧
      ((∀ l, stdSimplex.asOrderHom j l ≤ stdSimplex.asOrderHom i l) → F.app d ((i, j), s) =
        (SSet.yonedaEquiv.symm t₂).app d
          (spreadFirst.app d (s, squareRetraction.app d (i, j)))) := by
  obtain ⟨Q, hl, hu⟩ := exists_square (T := Δ[1]) (spreadFirst ≫ SSet.yonedaEquiv.symm t₂)
    (spreadFirst ≫ SSet.yonedaEquiv.symm t₁) (by
      ext d ⟨s, a⟩
      let y : (Δ[2] : SSet.{u}).obj d := (mapOfPair ⟨fun x : Fin 2 × Fin 2 =>
        if x.2 = 0 then (if x.1 = 0 then 0 else 1) else 2, by unfold Monotone; decide⟩).app d (s, a)
      have hy : ∀ l, stdSimplex.asOrderHom (spreadFirst.app d (s, (stdSimplex.δ 1).app d a)) l =
          (2 : Fin 4).succAbove (stdSimplex.asOrderHom y l) := fun l =>
        (by decide : ∀ s a : Fin 2, (if (1 : Fin 3).succAbove a = 0 then (if s = 0 then (0 : Fin 4)
          else 1) else if (1 : Fin 3).succAbove a = 1 then 2 else 3) = (2 : Fin 4).succAbove
            (if a = 0 then (if s = 0 then (0 : Fin 3) else 1) else 2)) _ _
      exact (yonedaEquiv_symm_app_face t₂ 2 hy).trans
        ((congrArg (fun t => (SSet.yonedaEquiv.symm t).app d y) h.symm).trans
          (yonedaEquiv_symm_app_face t₁ 2 hy).symm))
  refine ⟨lift (lift (snd _ _) (fst _ _ ≫ fst _ _)) (fst _ _ ≫ snd _ _) ≫ Q, fun d i j s =>
    ⟨fun hij => ?_, fun hij => ?_⟩⟩
  · exact (congrArg (Q.app d) (upperTriangle_retraction s i j hij)).symm.trans
      (congrArg (fun φ : (Δ[1] : SSet.{u}) ⊗ Δ[2] ⟶ X => φ.app d _) hu)
  · exact (congrArg (Q.app d) (lowerTriangle_retraction s i j hij)).symm.trans
      (congrArg (fun φ : (Δ[1] : SSet.{u}) ⊗ Δ[2] ⟶ X => φ.app d _) hl)

/-- The cylinder that the diagonal of a kernel pair gives: it joins the square with two identity
edges to the pullback square and moves only the first corner. -/
theorem exists_kernelPairCylinder {x y : X _⦋0⦌} {f : Edge x y} (K : KernelPair f) :
    ∃ F : ((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[1] ⟶ X,
      (∀ d (i j s : (Δ[1] : SSet.{u}).obj d), (∀ l, stdSimplex.asOrderHom i l = 1 ∨
        stdSimplex.asOrderHom j l = 1 ∨ stdSimplex.asOrderHom s l = 0) →
          F.app d ((i, j), s) = (SSet.yonedaEquiv.symm f.edge).app d (minTime.app d (i, j))) ∧
      F.app _ ((chain₂ 0 0 1, chain₂ 0 1 1), chain₂ 1 1 1) = K.τ₁.simplex ∧
      F.app _ ((chain₂ 0 1 1, chain₂ 0 0 1), chain₂ 1 1 1) = K.τ₂.simplex ∧
      F.app _ ((chain₂ 0 0 0, chain₂ 0 0 1), chain₂ 0 1 1) = K.diag₁.simplex ∧
      F.app _ ((chain₂ 0 0 1, chain₂ 0 0 0), chain₂ 0 1 1) = K.diag₂.simplex := by
  obtain ⟨k, ⟨t₁, h₀, h₁, h₂, h₃⟩, t₂, k₀, k₁, k₂, k₃⟩ := K.isDiagonal
  obtain ⟨F, hF⟩ := exists_diagonalCylinder (h₂.trans k₂.symm)
  have key : ∀ {d} (t : X _⦋3⦌) (_ : X.δ 1 t = X.σ 0 f.edge) (i j s : (Δ[1] : SSet.{u}).obj d)
      (_ : ∀ l, stdSimplex.asOrderHom i l ≤ stdSimplex.asOrderHom j l)
      (_ : ∀ l, stdSimplex.asOrderHom i l = 1 ∨ stdSimplex.asOrderHom j l = 1 ∨
        stdSimplex.asOrderHom s l = 0),
      (SSet.yonedaEquiv.symm t).app d (spreadFirst.app d (s, squareRetraction.app d (j, i))) =
        (SSet.yonedaEquiv.symm f.edge).app d i := by
    intro d t ht i j s hij hs
    refine (yonedaEquiv_symm_app_face t 1 (y := squareRetraction.app d (j, i)) fun l => ?_).trans ?_
    · exact (by decide : ∀ i j s : Fin 2, i ≤ j → (i = 1 ∨ j = 1 ∨ s = 0) →
        (if (if j = 0 then (0 : Fin 3) else if i = 0 then 1 else 2) = 0 then
          (if s = 0 then (0 : Fin 4) else 1) else if (if j = 0 then (0 : Fin 3) else
            if i = 0 then 1 else 2) = 1 then 2 else 3) = (1 : Fin 4).succAbove
              (if j = 0 then (0 : Fin 3) else if i = 0 then 1 else 2)) _ _ _ (hij l) (hs l)
    · rw [ht, ← stdSimplex.σ_comp_yonedaEquiv_symm]
      refine congrArg ((SSet.yonedaEquiv.symm f.edge).app d) (SSet.stdSimplex.ext _ _ fun l => ?_)
      exact (by decide : ∀ i j : Fin 2, i ≤ j → Fin.predAbove (0 : Fin 2)
        (if j = 0 then (0 : Fin 3) else if i = 0 then 1 else 2) = i) _ _ (hij l)
  refine ⟨F, ?_, ?_, ?_, ?_, ?_⟩
  · intro d i j s h
    obtain hij | hij := forall_le_or_forall_le j i
    · refine ((hF d i j s).1 hij).trans ((key t₁ h₁ i j s hij h).trans ?_)
      exact congrArg _ (SSet.stdSimplex.ext _ _ fun l => (min_eq_left (hij l)).symm)
    · refine ((hF d i j s).2 hij).trans
        ((key t₂ k₁ j i s hij fun l => or_left_comm.1 (h l)).trans ?_)
      exact congrArg _ (SSet.stdSimplex.ext _ _ fun l => (min_eq_right (hij l)).symm)
  · exact ((hF _ _ _ _).1 (by decide)).trans
      ((yonedaEquiv_symm_app_succAbove t₁ 0 (by decide)).trans h₀)
  · exact ((hF _ _ _ _).2 (by decide)).trans
      ((yonedaEquiv_symm_app_succAbove t₂ 0 (by decide)).trans k₀)
  · exact ((hF _ _ _ _).1 (by decide)).trans
      ((yonedaEquiv_symm_app_succAbove t₁ 3 (by decide)).trans h₃)
  · exact ((hF _ _ _ _).2 (by decide)).trans
      ((yonedaEquiv_symm_app_succAbove t₂ 3 (by decide)).trans k₃)

/-- Families of squares, given on the cospan and over a part of the parameters, extend when the
squares at the last vertices of the other simplices are pullback squares. -/
theorem exists_extension_of_isPullbackSquare [Quasicategory X] {Q : SSet.{u}} (P : Q.Subcomplex)
    (hP : ∀ q : Q _⦋0⦌, q ∈ P.obj (op ⦋0⦌)) (f : (squareCospan.unionProd P : SSet.{u}) ⟶ X)
    (hf : ∀ (n : ℕ) (b : Q _⦋n + 1⦌), b ∈ Q.nonDegenerate (n + 1) → b ∉ P.obj (op ⦋n + 1⦌) →
      ∃ z : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ X, lift (𝟙 _) (const (⟨Q.map
        (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ (Fin.last (n + 1))).op b, hP _⟩ : (P : SSet.{u}) _⦋0⦌)) ≫
          Subcomplex.unionProd.ι₁ _ _ ≫ f = z ∧
        IsPullbackSquare ((unitSquareTriangle 0 1).map z) ((unitSquareTriangle 1 0).map z)) :
    ∃ F : ((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⊗ Q ⟶ X, (squareCospan.unionProd P).ι ≫ F = f := by
  obtain ⟨l, hl, hlπ⟩ := IsFinalOver.exists_extension
    (π := (MonoidalClosed.pre squareCospan.ι).app X) P hP
    (MonoidalClosed.curry (Subcomplex.unionProd.ι₁ _ _ ≫ f))
    (MonoidalClosed.curry (Subcomplex.unionProd.ι₂ _ _ ≫ f))
    (MonoidalClosed.uncurry_injective (by
      rw [uncurry_comp_pre, MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry,
        MonoidalClosed.uncurry_curry]
      simpa using (Subcomplex.unionProd.isPushout squareCospan P).toCommSq.w =≫ f))
    (fun n b hb hbP => by
      obtain ⟨z, hz, hz'⟩ := hf n b hb hbP
      convert isFinalOver_pre_squareCospan z hz' using 1
      refine (Equiv.symm_apply_eq _).1 ?_
      refine (homVertexEquiv_symm_app_eq_lift_comp_uncurry _ _).trans ?_
      rw [MonoidalClosed.uncurry_curry]
      exact hz)
  refine ⟨MonoidalClosed.uncurry l, (Subcomplex.unionProd.isPushout squareCospan P).hom_ext ?_ ?_⟩
  · rw [Subcomplex.unionProd.ι₁_ι_assoc, ← MonoidalClosed.uncurry_natural_left, hl,
      MonoidalClosed.uncurry_curry]
  · rw [Subcomplex.unionProd.ι₂_ι_assoc, ← uncurry_comp_pre, hlπ, MonoidalClosed.uncurry_curry]

/-- Two cylinders on the square that are constant on the cospan and start from squares joined by `J`
are joined by a family when the second ends in a pullback square. -/
theorem exists_cylinderMap [Quasicategory X] (J : ((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[1] ⟶ X)
    (F₀ F₁ : ((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[1] ⟶ X)
    (h₀ : ∀ d x s, (x, s) ∈ (squareCospan.unionProd intervalStart).obj d →
      F₀.app d (x, s) = J.app d (x, endSimplex d 0))
    (h₁ : ∀ d x s, (x, s) ∈ (squareCospan.unionProd intervalStart).obj d →
      F₁.app d (x, s) = J.app d (x, endSimplex d 1))
    (hF : IsPullbackSquare ((unitSquareTriangle 0 1).map (ι₁ ≫ F₁))
      ((unitSquareTriangle 1 0).map (ι₁ ≫ F₁))) :
    ∃ Ψ : (((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[1]) ⊗ Δ[1] ⟶ X, ι₀ ≫ Ψ = F₀ ∧ ι₁ ≫ Ψ = F₁ ∧
      ∀ d x s t, (x, s) ∈ (squareCospan.unionProd intervalStart).obj d →
        Ψ.app d ((x, s), t) = J.app d (x, t) := by
  let K : (((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[1] : SSet.{u}).Subcomplex :=
    squareCospan.unionProd intervalStart
  obtain ⟨f, hf₀, hf₁, hfK⟩ := exists_glueEnds K
    (K.ι ▷ Δ[1] ≫ fst _ _ ▷ Δ[1] ≫ J) F₀ F₁
    (by ext d ⟨⟨x, s⟩, hx⟩; exact (h₀ d x s hx).symm)
    (by ext d ⟨⟨x, s⟩, hx⟩; exact (h₁ d x s hx).symm)
  let P : ((Δ[1] : SSet.{u}) ⊗ Δ[1] : SSet.{u}).Subcomplex := intervalStart.unionProd ∂Δ[1]
  let a : (squareCospan.unionProd P : SSet.{u}) ⟶ (K.unionProd ∂Δ[1] : SSet.{u}) :=
    Subcomplex.lift (lift (lift (Subfunctor.ι _ ≫ fst _ _) (Subfunctor.ι _ ≫ snd _ _ ≫ fst _ _))
      (Subfunctor.ι _ ≫ snd _ _ ≫ snd _ _)) (by
        rintro d _ ⟨⟨x, hx⟩, rfl⟩
        refine (Subcomplex.mem_unionProd_iff _ _ _).2 ?_
        rcases (Subcomplex.mem_unionProd_iff _ _ _).1 hx with h | h
        · exact ((Subcomplex.mem_unionProd_iff _ _ _).1 h).imp_right
            fun h => (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl h)
        · exact Or.inr ((Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr h)))
  have hP : ∀ q, q ∈ P.obj (op ⦋0⦌) := fun q =>
    (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl (by simp [boundary_obj_eq_univ]))
  obtain ⟨F, hF'⟩ := exists_extension_of_isPullbackSquare P hP (a ≫ f) (fun n b _ hb => by
    refine ⟨_, ?_, hF⟩
    have hb' := not_or.1 fun h => hb ((Subcomplex.mem_unionProd_iff _ _ _).2 h)
    have hs : stdSimplex.asOrderHom b.1 (Fin.last _) = 1 := by
      by_contra h
      exact hb'.2 fun l => le_antisymm (((stdSimplex.asOrderHom b.1).monotone (Fin.le_last l)).trans
        (Fin.le_zero_iff.2 (by_contra fun h' => h (Fin.eq_one_of_ne_zero _ h')))) (Fin.zero_le _)
    have ht : stdSimplex.asOrderHom b.2 (Fin.last _) = 1 := by
      by_contra h
      refine hb'.1 fun h' => ?_
      obtain ⟨l, hl⟩ := h' 1
      exact h (le_antisymm (Fin.le_last _)
        (hl.ge.trans ((stdSimplex.asOrderHom b.2).monotone (Fin.le_last l))))
    ext d x
    refine (hf₁ d _ ?_).trans (congrArg (F₁.app d) (Prod.ext rfl ?_)) <;>
      refine SSet.stdSimplex.ext _ _ fun _ => ?_
    exacts [ht, hs])
  have hF'' : ∀ d x s t (h : (x, (s, t)) ∈ (squareCospan.unionProd P).obj d),
      F.app d (x, (s, t)) = f.app d (a.app d ⟨(x, (s, t)), h⟩) := fun d x s t h =>
    congrArg (fun φ => φ.app d ⟨(x, (s, t)), h⟩) hF'
  refine ⟨(α_ _ _ _).hom ≫ F, ?_, ?_, ?_⟩
  · ext d ⟨x, s⟩
    exact (hF'' d x s (endSimplex d 0) ((Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl
      ((Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl fun h => (h 1).elim fun _ hl =>
        absurd (show (0 : Fin 2) = 1 from hl) (by decide)))))).trans
        (hf₀ d _ rfl)
  · ext d ⟨x, s⟩
    exact (hF'' d x s (endSimplex d 1) ((Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl
      ((Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl fun h => (h 0).elim fun _ hl =>
        absurd (show (1 : Fin 2) = 0 from hl) (by decide)))))).trans
        (hf₁ d _ rfl)
  · intro d x s t h
    exact (hF'' d x s t ((Subcomplex.mem_unionProd_iff _ _ _).2
      (((Subcomplex.mem_unionProd_iff _ _ _).1 h).imp_left fun h =>
        (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr h)))).trans (hfK d _ h)

end ComplementaryLemmas
