/-
The path fibration of a Kan complex.
-/
import Canon.Lemmas.InfinityCat.CoCartesianCones
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.PushoutProduct
import Mathlib.AlgebraicTopology.SimplicialSet.KanComplex

/-!
# The path fibration of a Kan complex

For a simplicial set `X` and a vertex `v`, the simplicial set `SSet.pathSSet X v` consists of the
cones with cone point `v` (`InfinityCat.conesFrom`): its simplices of dimension `n` are the
simplices of dimension `n + 1` of `X` whose vertex `0` is `v`.
For a Kan complex the zeroth face is a Kan fibration `SSet.pathProj X v` from a simplicial set
in which every sphere bounds, and it reaches every simplex whose vertex `0` is joined to `v`.

## Main results

* `SSet.fibration_pathProj`: the projection is a Kan fibration.
* `SSet.exists_boundary_extend_pathSSet`: every sphere in the path space bounds.
* `SSet.kanComplex_pathSSet`: the path space is a Kan complex.
* `SSet.exists_extend_of_boundary_extend`: maps into such a simplicial set extend along
  monomorphisms.
* `SSet.mem_range_pathProj_of_vertex`: the projection reaches every simplex at `v`.
-/

noncomputable section

universe u

open CategoryTheory Simplicial Opposite Limits MonoidalCategory HomotopicalAlgebra
open SSet.modelCategoryQuillen

namespace SSet

open InfinityCat (conesFrom decalageTail)

variable {X : SSet.{u}}

/-- The composite of two face or degeneracy operations on a simplex. -/
private theorem map_map_apply {a b c : SimplexCategory} (f : a ⟶ b) (g : b ⟶ c)
    (x : X.obj (op c)) : X.map f.op (X.map g.op x) = X.map (f ≫ g).op x := by
  simp

/-- The simplicial set of paths from `v`: its simplices of dimension `n` are the simplices of
dimension `n + 1` of `X` with vertex `0` equal to `v`. -/
abbrev pathSSet (X : SSet.{u}) (v : X _⦋0⦌) : SSet.{u} :=
  (conesFrom v).toSSet

/-- The projection from the paths at `v` to their end points: the zeroth face. -/
def pathProj (X : SSet.{u}) (v : X _⦋0⦌) : pathSSet X v ⟶ X :=
  (conesFrom v).ι ≫ decalageTail X

variable {v : X _⦋0⦌} {n : ℕ}

/-- The simplex of `X` underlying a simplex of the path space. -/
def pathVal (x : (pathSSet X v) _⦋n⦌) : X _⦋n + 1⦌ :=
  x.1

/-- The simplex of the path space given by a simplex of `X` with vertex `0` equal to `v`. -/
def pathMk (y : X _⦋n + 1⦌) (h : X.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ 0).op y = v) :
    (pathSSet X v) _⦋n⦌ :=
  ⟨y, h⟩

/-- The simplex underlying `SSet.pathMk`. -/
@[simp] theorem pathVal_pathMk (y : X _⦋n + 1⦌)
    (h : X.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ 0).op y = v) : pathVal (pathMk y h) = y :=
  rfl

/-- A simplex of the path space is determined by the underlying simplex. -/
theorem pathVal_injective : Function.Injective (pathVal (X := X) (v := v) (n := n)) :=
  fun _ _ h => Subtype.ext h

/-- The vertex `0` of a simplex of the path space is `v`. -/
theorem vertex_pathVal (x : (pathSSet X v) _⦋n⦌) :
    X.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ 0).op (pathVal x) = v :=
  x.2

/-- The value of the projection. -/
theorem pathProj_app (x : (pathSSet X v) _⦋n⦌) :
    (pathProj X v).app (op ⦋n⦌) x = X.δ (0 : Fin (n + 2)) (pathVal x) :=
  rfl

/-- The faces in the path space are the higher faces. -/
theorem pathVal_δ (j : Fin (n + 2)) (x : (pathSSet X v) _⦋n + 1⦌) :
    pathVal ((pathSSet X v).δ j x) = X.δ j.succ (pathVal x) :=
  congrArg (fun g : ⦋n + 1⦌ ⟶ ⦋n + 2⦌ => X.map g.op (pathVal x))
    (InfinityCat.consHom_δ j)

/-- A simplex with a higher face in the path space has vertex `0` equal to `v`. -/
theorem vertex_eq_of_δ {j : Fin (n + 2)} {y : X _⦋n + 2⦌} (x : (pathSSet X v) _⦋n⦌)
    (h : X.δ j.succ y = pathVal x) :
    X.map (SimplexCategory.const ⦋0⦌ ⦋n + 2⦌ 0).op y = v := by
  have hj : SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ 0 ≫ SimplexCategory.δ j.succ =
      SimplexCategory.const ⦋0⦌ ⦋n + 2⦌ 0 :=
    SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ => Fin.succ_succAbove_zero j))
  rw [← hj, ← map_map_apply]
  exact (congrArg _ h).trans (vertex_pathVal x)

/-- A compatible family of simplices on a horn of a Kan complex has a filler. -/
theorem exists_filler [KanComplex X] (i : Fin (n + 3))
    (x : Fin (n + 3) → X _⦋n + 1⦌)
    (hx : ∀ (j k : Fin (n + 3)), j ≠ i → k ≠ i → (hjk : j < k) →
      X.δ (k.pred (Fin.ne_zero_of_lt hjk)) (x j) =
        X.δ (j.castPred (Fin.ne_last_of_lt hjk)) (x k)) :
    ∃ y : X _⦋n + 2⦌, ∀ j, j ≠ i → X.δ j y = x j := by
  have hf : horn.IsCompatible (X := X) (i := i) fun j _ => yonedaEquiv.symm (x j) := by
    rw [horn.isCompatible_iff]
    intro j k hj hk hjk
    rw [stdSimplex.δ_comp_yonedaEquiv_symm, stdSimplex.δ_comp_yonedaEquiv_symm, hx j k hj hk hjk]
  obtain ⟨φ, hφ⟩ := hf.exists_lift_of_kanComplex
  exact ⟨yonedaEquiv φ, fun j hj => by
    rw [← stdSimplex.yonedaEquiv_δ_comp, hφ j hj, Equiv.apply_symm_apply]⟩

/-- The vertices of a path with one edge are `v` and its end point. -/
theorem δ_one_pathVal (x : (pathSSet X v) _⦋0⦌) :
    X.δ (1 : Fin 2) (pathVal x) = v := by
  have h : SimplexCategory.δ (1 : Fin 2) = SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 :=
    SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun a => by fin_cases a; rfl))
  show X.map (SimplexCategory.δ (1 : Fin 2)).op (pathVal x) = v
  rw [h]
  exact x.2

/-- The projection from the path space lifts horns. -/
theorem hasLiftingProperty_pathProj [KanComplex X] (i : Fin (n + 2)) :
    HasLiftingProperty Λ[n + 1, i].ι (pathProj X v) := by
  refine ⟨fun {t b} sq => ?_⟩
  let x : ∀ (j : Fin (n + 2)), j ≠ i → (pathSSet X v) _⦋n⦌ := fun j hj =>
    yonedaEquiv (horn.ι i j hj ≫ t)
  have hsq : ∀ (j : Fin (n + 2)) (hj : j ≠ i),
      X.δ j (yonedaEquiv b) = X.δ 0 (pathVal (x j hj)) := fun j hj => by
    rw [← stdSimplex.yonedaEquiv_δ_comp, ← horn.ι_ι i j hj, Category.assoc, ← sq.w,
      ← Category.assoc, yonedaEquiv_comp]
    rfl
  let x' : Fin (n + 2) → X _⦋n + 1⦌ := fun j =>
    if hj : j = i then yonedaEquiv b else pathVal (x j hj)
  have hx : ∀ j (hj : j ≠ i), x' j = pathVal (x j hj) := fun j hj => dif_neg hj
  obtain ⟨y, hy⟩ := exists_filler i.succ (Fin.cases (yonedaEquiv b) x') fun a c ha hc hac => by
    induction c using Fin.cases with
    | zero => exact absurd hac (by simp)
    | succ k =>
      have hk : k ≠ i := fun h => hc (by rw [h])
      induction a using Fin.cases with
      | zero =>
        rw [Fin.cases_zero, Fin.cases_succ, hx k hk]
        simpa only [Fin.pred_succ, Fin.castPred_zero] using! hsq k hk
      | succ j =>
        have hj : j ≠ i := fun h => ha (by rw [h])
        rw [Fin.succ_lt_succ_iff] at hac
        rw [Fin.cases_succ, Fin.cases_succ, hx j hj, hx k hk]
        obtain _ | m := n
        · exfalso; omega
        · have h := congrArg (fun g => pathVal (yonedaEquiv g))
            ((horn.IsCompatible.of_hom t).δ_pred_comp j k hj hk hac)
          simp only [stdSimplex.yonedaEquiv_δ_comp, pathVal_δ] at h
          simpa only [Fin.pred_succ, Fin.succ_pred, Fin.succ_castPred_eq_castPred_succ, x] using! h
  obtain ⟨j, hj⟩ := exists_ne i
  have hys : ∀ k (hk : k ≠ i), X.δ k.succ y = pathVal (x k hk) := fun k hk =>
    (hy k.succ fun h => hk (Fin.succ_injective _ h)).trans
      ((Fin.cases_succ k).trans (hx k hk))
  let z := pathMk y (vertex_eq_of_δ (x j hj) (hys j hj))
  have hz : ∀ k (hk : k ≠ i), (pathSSet X v).δ k z = x k hk := fun k hk =>
    pathVal_injective ((pathVal_δ k z).trans (hys k hk))
  refine ⟨⟨{ l := yonedaEquiv.symm z, fac_left := ?_, fac_right := ?_ }⟩⟩
  · refine horn.hom_ext' fun k hk => ?_
    rw [horn.ι_ι_assoc, stdSimplex.δ_comp_yonedaEquiv_symm, hz k hk]
    exact Equiv.symm_apply_apply _ _
  · exact (yonedaEquiv_symm_comp z _).trans
      (yonedaEquiv.symm_apply_eq.2 (hy 0 (Fin.succ_ne_zero i).symm))

/-- The projection from the path space of a Kan complex is a Kan fibration. -/
instance fibration_pathProj [KanComplex X] : Fibration (pathProj X v) := by
  rw [fibration_iff]
  intro A B f hf
  simp only [J, MorphismProperty.iSup_iff] at hf
  obtain ⟨m, ⟨i⟩⟩ := hf
  exact hasLiftingProperty_pathProj i

/-- The vertex `0` of the degenerate edge at `v` is `v`. -/
theorem vertex_σ (v : X _⦋0⦌) :
    X.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op (X.σ (0 : Fin 1) v) = v := by
  show X.map _ (X.map (SimplexCategory.σ (0 : Fin 1)).op v) = v
  rw [map_map_apply, Subsingleton.elim
    (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 ≫ SimplexCategory.σ (0 : Fin 1)) (𝟙 _)]
  simp

/-- Every sphere in the path space of a Kan complex bounds. -/
theorem exists_boundary_extend_pathSSet [KanComplex X]
    (g : (∂Δ[n] : SSet.{u}) ⟶ pathSSet X v) :
    ∃ h : Δ[n] ⟶ pathSSet X v, ∂Δ[n].ι ≫ h = g := by
  obtain _ | m := n
  · exact ⟨yonedaEquiv.symm (pathMk (X.σ (0 : Fin 1) v) (vertex_σ v)), boundary.hom_ext₀⟩
  let x : Fin (m + 2) → X _⦋m + 1⦌ := fun j => pathVal (yonedaEquiv (boundary.ι j ≫ g))
  obtain ⟨y, hy⟩ := exists_filler 0 (Fin.cases (x 0) x) fun a c ha hc hac => by
    induction a using Fin.cases with
    | zero => exact absurd rfl ha
    | succ j =>
      induction c using Fin.cases with
      | zero => exact absurd hac (by simp)
      | succ k =>
        rw [Fin.succ_lt_succ_iff] at hac
        rw [Fin.cases_succ, Fin.cases_succ]
        obtain _ | m := m
        · have hj : j = 0 := Fin.ext (show (j : ℕ) = 0 by omega)
          have hk : k = 1 := Fin.ext (show (k : ℕ) = 1 by omega)
          subst hj hk
          exact (δ_one_pathVal _).trans (δ_one_pathVal _).symm
        · have h₁ : stdSimplex.δ (k.pred (Fin.ne_zero_of_lt hac)) ≫ boundary.ι j =
              stdSimplex.δ (j.castPred (Fin.ne_last_of_lt hac)) ≫ boundary.ι.{u} k := by
            obtain ⟨j, rfl⟩ := j.eq_castSucc_of_ne_last (Fin.ne_last_of_lt hac)
            obtain ⟨k, rfl⟩ := k.eq_succ_of_ne_zero (Fin.ne_zero_of_lt hac)
            rw [← cancel_mono (Subcomplex.ι _), Category.assoc, Category.assoc, boundary.ι_ι,
              boundary.ι_ι, Fin.pred_succ, Fin.castPred_castSucc,
              stdSimplex.δ_comp_δ (by grind)]
          have h := congrArg (fun f => pathVal (yonedaEquiv f)) (congrArg (· ≫ g) h₁)
          simp only [Category.assoc, stdSimplex.yonedaEquiv_δ_comp, pathVal_δ] at h
          simpa only [Fin.pred_succ, Fin.succ_pred, Fin.succ_castPred_eq_castPred_succ, x] using! h
  have hys : ∀ k : Fin (m + 2), X.δ k.succ y = x k := fun k =>
    (hy k.succ (Fin.succ_ne_zero k)).trans (Fin.cases_succ k)
  let z := pathMk y (vertex_eq_of_δ _ (hys 0))
  refine ⟨yonedaEquiv.symm z, boundary.hom_ext fun k => ?_⟩
  rw [boundary.ι_ι_assoc, stdSimplex.δ_comp_yonedaEquiv_symm,
    pathVal_injective ((pathVal_δ k z).trans (hys k))]
  exact Equiv.symm_apply_apply _ _

/-- Maps into a simplicial set in which every sphere bounds extend along monomorphisms. -/
theorem exists_extend_of_boundary_extend {Y : SSet.{u}}
    (hY : ∀ (n : ℕ) (g : (∂Δ[n] : SSet.{u}) ⟶ Y), ∃ h : Δ[n] ⟶ Y, ∂Δ[n].ι ≫ h = g)
    {A B : SSet.{u}} (i : A ⟶ B) [Mono i] (g : A ⟶ Y) : ∃ h : B ⟶ Y, i ≫ h = g := by
  have hI : I.rlp (terminal.from Y) := by
    rintro _ _ _ ⟨n⟩
    refine ⟨fun {t b} sq => ?_⟩
    obtain ⟨h, hh⟩ := hY n t
    exact ⟨⟨{ l := h, fac_left := hh, fac_right := terminal.hom_ext _ _ }⟩⟩
  rw [← rlp_monomorphisms] at hI
  have := hI i ‹Mono i›
  have sq : CommSq g i (terminal.from Y) (terminal.from B) := ⟨terminal.hom_ext _ _⟩
  exact ⟨sq.lift, sq.fac_left⟩

/-- The path space of a Kan complex is a Kan complex. -/
instance kanComplex_pathSSet [KanComplex X] : KanComplex (pathSSet X v) := by
  rw [KanComplex.iff]
  intro m i f hf
  obtain ⟨h, hh⟩ := exists_extend_of_boundary_extend
    (fun _ => exists_boundary_extend_pathSSet (X := X) (v := v)) Λ[m + 1, i].ι hf.desc
  exact ⟨h, fun j hj => by rw [← horn.ι_ι i j hj, Category.assoc, hh, horn.IsCompatible.ι_desc]⟩

/-- The inclusion of the end `0` of the interval is an anodyne extension. -/
theorem anodyneExtensions_stdSimplex_δ_one :
    anodyneExtensions.{u} (stdSimplex.δ (1 : Fin 2) : Δ[0] ⟶ Δ[1]) := by
  intro E B p hp
  rw [← HomotopicalAlgebra.fibration_iff] at hp
  refine ⟨fun {t b} sq => ?_⟩
  have hne : ∀ j : Fin 2, j ≠ 0 → j = 1 := by decide
  have hf : horn.IsCompatible (X := E) (i := (0 : Fin 2)) fun _ _ => t := trivial
  obtain ⟨φ, hφ, hφp⟩ := hf.exists_lift p b fun j hj => by rw [hne j hj]; exact sq.w
  exact ⟨⟨{ l := φ, fac_left := hφ 1 (by decide), fac_right := hφp }⟩⟩

/-- The contraction of the standard simplex to its vertex `0`. -/
def stdSimplexContraction (n : ℕ) : (Δ[n] ⊗ Δ[1] : SSet.{u}) ⟶ Δ[n] where
  app m := TypeCat.ofHom fun z => stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
    ⟨fun i => if stdSimplex.asOrderHom z.2 i = 0 then 0 else stdSimplex.asOrderHom z.1 i,
      fun i j h => by
        dsimp only
        split_ifs with hi hj hj
        · exact le_rfl
        · exact Fin.zero_le _
        · exact absurd (Fin.le_zero_iff.1 (hj ▸ (stdSimplex.asOrderHom z.2).monotone h)) hi
        · exact (stdSimplex.asOrderHom z.1).monotone h⟩)
  naturality m m' f := by
    ext z
    exact stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
      (funext fun i => rfl)))

/-- A simplex is the zeroth face of a path from `v` if its vertex `0` is. -/
theorem mem_range_pathProj_of_vertex [KanComplex X] {n : ℕ} (x : X _⦋n⦌)
    (p₀ : (pathSSet X v) _⦋0⦌)
    (h₀ : (pathProj X v).app (op ⦋0⦌) p₀ = X.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0).op x) :
    ∃ y : (pathSSet X v) _⦋n⦌, (pathProj X v).app (op ⦋n⦌) y = x := by
  have hp : (fibrations SSet.{u}) (pathProj X v) :=
    (HomotopicalAlgebra.fibration_iff _).1 inferInstance
  have := (anodyneExtensions_stdSimplex_δ_one.{u}.whiskerLeft Δ[n]) _ hp
  have sq : CommSq (SemiCartesianMonoidalCategory.snd Δ[n] Δ[0] ≫ yonedaEquiv.symm p₀)
      (Δ[n] ◁ stdSimplex.δ (1 : Fin 2)) (pathProj X v)
      (stdSimplexContraction n ≫ yonedaEquiv.symm x) := by
    refine ⟨?_⟩
    ext m z
    show (pathProj X v).app m ((yonedaEquiv.symm p₀).app m z.2) = _
    rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app,
      show yonedaEquiv.symm p₀ ≫ pathProj X v = yonedaEquiv.symm _ from
        (yonedaEquiv_symm_comp p₀ _).trans (congrArg _ h₀)]
    show X.map (stdSimplex.objEquiv z.2).op
        (X.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0).op x) = X.map _ x
    rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp]
    congr 3
    refine congrArg Quiver.Hom.op
      (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => ?_)))
    exact (if_pos ((congrArg (Fin.succAbove (1 : Fin 2))
      (Fin.eq_zero (stdSimplex.asOrderHom z.2 i))).trans rfl)).symm
  let s : (Δ[n] ⊗ Δ[1] : SSet.{u}) _⦋n⦌ :=
    (stdSimplex.objEquiv.symm (𝟙 ⦋n⦌),
      stdSimplex.objEquiv.symm (SimplexCategory.const ⦋n⦌ ⦋1⦌ 1))
  refine ⟨sq.lift.app _ s, ?_⟩
  rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, sq.fac_right]
  show X.map _ x = x
  refine (congrArg (fun g : ⦋n⦌ ⟶ ⦋n⦌ => X.map g.op x)
    (show stdSimplex.objEquiv ((stdSimplexContraction n).app (op ⦋n⦌) s) = 𝟙 ⦋n⦌ from
      SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i =>
        (if_neg (by decide) : (if (1 : Fin 2) = 0 then 0 else i) = i))))).trans ?_
  simp

end SSet
