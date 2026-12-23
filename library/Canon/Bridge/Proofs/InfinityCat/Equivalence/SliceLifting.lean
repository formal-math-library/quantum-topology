import Canon.Bridge.Proofs.FactorizationHomology.Finality.HomEquivalence
import Canon.Lemmas.InfinityCat.Boundary
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.OverVertexFibration
import Mathlib.AlgebraicTopology.Quasicategory.InnerFibration

/-!
# Lifting problems in slices over a vertex

For a map `p : X ⟶ S` and a vertex `x`, a lifting problem against a horn or a boundary for
`X_{/x} ⟶ X ×_S S_{/p x}` is one for `p` in one dimension more.

## Main results

* `SSet.overVertex.exists_lift_horn_of_innerFibration`: the horns of positive index lift for an
  inner fibration `p`.
* `SSet.overVertex.exists_lift_boundary_of_rlp`: boundaries lift if they do for `p`.
* `SSet.exists_lift_boundary_succ_of_slice`: conversely, boundaries lift for `p` if they do in
  the slices.

See more: Lurie, *Higher topos theory*, Proposition 2.1.2.1.
-/

universe u

open CategoryTheory Simplicial Opposite Limits

namespace SSet

namespace overVertex

variable {X S : SSet.{u}} {p : X ⟶ S} {x : X _⦋0⦌}

/-- Two simplices of the slice that are faces of one map into it have the faces of their cones
that correspond to the common face equal. -/
theorem δ_cone_eq {n : ℕ} {Z : SSet.{u}} (a : Z ⟶ Δ[n + 1]) [Mono a] (f : Z ⟶ overVertex x)
    {j k : Fin (n + 2)} (hjk : j < k) {ιj ιk : Δ[n] ⟶ Z} (hj : ιj ≫ a = stdSimplex.δ j)
    (hk : ιk ≫ a = stdSimplex.δ k) :
    X.δ (k.castSucc.pred (Fin.ne_zero_of_lt (Fin.castSucc_lt_castSucc_iff.2 hjk)))
        (yonedaEquiv (ιj ≫ f)).1 =
      X.δ (j.castSucc.castPred (Fin.castSucc_lt_last j).ne) (yonedaEquiv (ιk ≫ f)).1 := by
  obtain _ | n := n
  · have e : ∀ (σ : (overVertex x) _⦋0⦌) (l : Fin 2), l = 0 → X.δ l σ.1 = x := by
      rintro σ _ rfl
      refine Eq.trans ?_ σ.2
      exact congrArg (fun θ ↦ X.map (Quiver.Hom.op θ) σ.1)
        (SimplexCategory.Hom.ext_zero_left _ _ rfl)
    have h : (j : ℕ) = 0 ∧ (k : ℕ) = 1 := by
      have : (j : ℕ) < k := hjk
      omega
    rw [e _ _ (Fin.ext (by simp [h.2])), e _ _ (Fin.ext (by simp [h.1]))]
  · have hk₀ : k ≠ 0 := Fin.ne_zero_of_lt hjk
    have hj₀ : j ≠ Fin.last _ := Fin.ne_last_of_lt hjk
    have e : stdSimplex.δ (k.pred hk₀) ≫ ιj = stdSimplex.δ (j.castPred hj₀) ≫ ιk := by
      rw [← cancel_mono a, Category.assoc, Category.assoc, hj, hk]
      obtain ⟨j, rfl⟩ := j.eq_castSucc_of_ne_last hj₀
      obtain ⟨k, rfl⟩ := k.eq_succ_of_ne_zero hk₀
      rw [Fin.pred_succ, Fin.castPred_castSucc]
      exact (CosimplicialObject.δ_comp_δ (X := SSet.stdSimplex)
        (Fin.castSucc_lt_succ_iff.1 hjk)).symm
    have h := congrArg (fun g ↦ (yonedaEquiv (g ≫ f)).1) e
    simp only [Category.assoc, stdSimplex.yonedaEquiv_δ_comp, overVertex.δ_val] at h
    exact (congrArg (fun l ↦ X.δ l _) (Fin.ext rfl)).trans
      (h.trans (congrArg (fun l ↦ X.δ l _) (Fin.ext rfl)))

/-- The base of a simplex of the slice that is a face of a map into it is the face of the base. -/
theorem δ_last_cone_eq {n : ℕ} {Z : SSet.{u}} {a : Z ⟶ Δ[n + 1]} {f : Z ⟶ overVertex x}
    {s : Δ[n + 1] ⟶ X} (h : f ≫ forget x = a ≫ s) {j : Fin (n + 2)} {ιj : Δ[n] ⟶ Z}
    (hj : ιj ≫ a = stdSimplex.δ j) :
    X.δ (Fin.last (n + 1)) (yonedaEquiv (ιj ≫ f)).1 = X.δ j (yonedaEquiv s) := by
  rw [← overVertex.forget_app_eq_δ, ← yonedaEquiv_comp, Category.assoc, h, ← Category.assoc, hj,
    stdSimplex.yonedaEquiv_δ_comp]

/-- A simplex one dimension up with a face ending at the vertex ends at it. -/
theorem vertex_last_of_δ_eq {n : ℕ} {t : X _⦋n + 2⦌} {j : Fin (n + 2)}
    {σ : (overVertex x) _⦋n⦌} (h : X.δ j.castSucc t = σ.1) :
    X.map (SimplexCategory.const ⦋0⦌ ⦋n + 2⦌ (Fin.last _)).op t = x := by
  have e : SimplexCategory.const ⦋0⦌ ⦋n + 2⦌ (Fin.last _) =
      SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ (Fin.last _) ≫ SimplexCategory.δ j.castSucc :=
    SimplexCategory.Hom.ext_zero_left _ _
      (Fin.succAbove_ne_last_last (Fin.castSucc_lt_last j).ne).symm
  rw [e, op_comp, Functor.map_comp_apply]
  exact (congrArg _ h).trans σ.2

/-- Horns of positive index lift in the slices of an inner fibration relative to the slices of
the base. -/
theorem exists_lift_horn_of_innerFibration [InnerFibration p] {n : ℕ} {i : Fin (n + 2)}
    (hi : 0 < i) (f : (Λ[n + 1, i] : SSet.{u}) ⟶ overVertex x) (s : Δ[n + 1] ⟶ X)
    (g : Δ[n + 1] ⟶ overVertex (p.app _ x)) (h₁ : f ≫ forget x = Λ[n + 1, i].ι ≫ s)
    (h₂ : f ≫ mapTo p x = Λ[n + 1, i].ι ≫ g) (h₃ : g ≫ forget _ = s ≫ p) :
    ∃ l : Δ[n + 1] ⟶ overVertex x,
      Λ[n + 1, i].ι ≫ l = f ∧ l ≫ forget x = s ∧ l ≫ mapTo p x = g := by
  let G : ∀ j : Fin (n + 2), j ≠ i → (overVertex x) _⦋n⦌ := fun j hj ↦
    yonedaEquiv (horn.ι i j hj ≫ f)
  let F : ∀ j : Fin (n + 3), j ≠ i.castSucc → (Δ[n + 1] ⟶ X) :=
    Fin.lastCases (motive := fun j ↦ j ≠ i.castSucc → (Δ[n + 1] ⟶ X)) (fun _ ↦ s)
      (fun j hj ↦ yonedaEquiv.symm (G j fun e ↦ hj (congrArg Fin.castSucc e)).1)
  have Fl : ∀ h, F (Fin.last _) h = s := fun h ↦
    congrFun (Fin.lastCases_last (motive := fun j ↦ j ≠ i.castSucc → (Δ[n + 1] ⟶ X))) h
  have Fc : ∀ (j : Fin (n + 2)) hj, F j.castSucc hj =
      yonedaEquiv.symm (G j fun e ↦ hj (congrArg Fin.castSucc e)).1 := fun j hj ↦
    congrFun (Fin.lastCases_castSucc (motive := fun j ↦ j ≠ i.castSucc → (Δ[n + 1] ⟶ X)) j) hj
  have hF : horn.IsCompatible F := by
    rw [horn.isCompatible_iff]
    intro j k hj hk hjk
    obtain ⟨j, rfl⟩ := j.eq_castSucc_of_ne_last (Fin.ne_last_of_lt hjk)
    refine yonedaEquiv.injective ?_
    rw [stdSimplex.yonedaEquiv_δ_comp, stdSimplex.yonedaEquiv_δ_comp, Fc, Equiv.apply_symm_apply]
    induction k using Fin.lastCases with
    | last =>
      rw [Fl]
      refine Eq.trans ?_ ((δ_last_cone_eq h₁ (horn.ι_ι i j fun e ↦ hj (congrArg Fin.castSucc e))).trans ?_) <;>
        exact congrArg (fun l ↦ X.δ l _) (Fin.ext rfl)
    | cast k =>
      rw [Fc, Equiv.apply_symm_apply]
      exact δ_cone_eq Λ[n + 1, i].ι f (Fin.castSucc_lt_castSucc_iff.1 hjk)
        (horn.ι_ι i j fun e ↦ hj (congrArg Fin.castSucc e))
        (horn.ι_ι i k fun e ↦ hk (congrArg Fin.castSucc e))
  have hw : hF.desc ≫ p = Λ[n + 2, i.castSucc].ι ≫ yonedaEquiv.symm (yonedaEquiv g).1 := by
    refine horn.hom_ext' fun j hj ↦ yonedaEquiv.injective ?_
    rw [← Category.assoc, hF.ι_desc, ← Category.assoc, horn.ι_ι, yonedaEquiv_comp,
      stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
    induction j using Fin.lastCases with
    | last =>
      rw [Fl, ← yonedaEquiv_comp, ← h₃, yonedaEquiv_comp]
      exact overVertex.forget_app_eq_δ _
    | cast j =>
      have hji : j ≠ i := fun e ↦ hj (congrArg Fin.castSucc e)
      rw [Fc, Equiv.apply_symm_apply]
      refine (congrArg Subtype.val
        (yonedaEquiv_comp (horn.ι i j hji ≫ f) (mapTo p x)).symm).trans ?_
      rw [Category.assoc, h₂, ← Category.assoc, horn.ι_ι, stdSimplex.yonedaEquiv_δ_comp,
        overVertex.δ_val]
  have : HasLiftingProperty (Λ[n + 2, i.castSucc]).ι p := (‹InnerFibration p›).mem _
    (horn_ι_mem_innerHornInclusions (Fin.castSucc_pos_iff.2 hi) (Fin.castSucc_lt_last i))
  have sq : CommSq hF.desc Λ[n + 2, i.castSucc].ι p (yonedaEquiv.symm (yonedaEquiv g).1) := ⟨hw⟩
  let t := yonedaEquiv sq.lift
  have ht : ∀ j hj, X.δ j t = yonedaEquiv (F j hj) := fun j hj ↦ by
    rw [← stdSimplex.yonedaEquiv_δ_comp, ← horn.ι_ι i.castSucc j hj, Category.assoc, sq.fac_left,
      hF.ι_desc]
  obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin (n + 2), j₀ ≠ i := exists_ne i
  have hj₀' : j₀.castSucc ≠ i.castSucc := fun e ↦ hj₀ (Fin.castSucc_injective _ e)
  have hlast := vertex_last_of_δ_eq (x := x) (σ := G j₀ hj₀) (j := j₀) (t := t) (by
    rw [ht _ hj₀', Fc, Equiv.apply_symm_apply])
  refine ⟨yonedaEquiv.symm (⟨t, hlast⟩ : (overVertex x) _⦋n + 1⦌), ?_, ?_, ?_⟩
  · refine horn.hom_ext' fun j hj ↦ yonedaEquiv.injective (Subtype.ext ?_)
    have hj' : j.castSucc ≠ i.castSucc := fun e ↦ hj (Fin.castSucc_injective _ e)
    rw [← Category.assoc, horn.ι_ι, stdSimplex.yonedaEquiv_δ_comp]
    refine (congrArg (fun z ↦ ((overVertex x).δ j z).1) (Equiv.apply_symm_apply _ _)).trans ?_
    refine (overVertex.δ_val j _).trans ?_
    exact (ht _ hj').trans ((congrArg yonedaEquiv (Fc j hj')).trans (Equiv.apply_symm_apply _ _))
  · refine yonedaEquiv.injective ?_
    rw [yonedaEquiv_comp]
    refine (congrArg ((forget x).app _) (Equiv.apply_symm_apply _ _)).trans ?_
    refine (overVertex.forget_app_eq_δ _).trans ?_
    exact (ht _ (Fin.castSucc_lt_last i).ne').trans (congrArg yonedaEquiv (Fl _))
  · refine yonedaEquiv.injective (Subtype.ext ?_)
    rw [yonedaEquiv_comp]
    refine (congrArg (fun z ↦ ((mapTo p x).app _ z).1) (Equiv.apply_symm_apply _ _)).trans ?_
    exact (yonedaEquiv_comp sq.lift p).symm.trans
      ((congrArg yonedaEquiv sq.fac_right).trans (Equiv.apply_symm_apply _ _))

/-- If boundaries lift against `p`, they lift in the slices relative to the slices of the
base. -/
theorem exists_lift_boundary_of_rlp (hp : (MorphismProperty.monomorphisms SSet.{u}).rlp p) {n : ℕ}
    (f : (∂Δ[n] : SSet.{u}) ⟶ overVertex x) (s : Δ[n] ⟶ X)
    (g : Δ[n] ⟶ overVertex (p.app _ x)) (h₁ : f ≫ forget x = ∂Δ[n].ι ≫ s)
    (h₂ : f ≫ mapTo p x = ∂Δ[n].ι ≫ g) (h₃ : g ≫ forget _ = s ≫ p) :
    ∃ l : Δ[n] ⟶ overVertex x, ∂Δ[n].ι ≫ l = f ∧ l ≫ forget x = s ∧ l ≫ mapTo p x = g := by
  obtain _ | n := n
  · obtain ⟨β, hβ⟩ := boundary.exists_desc₁ ![yonedaEquiv.symm x, s]
    have hb₀ : boundary.ι 0 ≫ β = yonedaEquiv.symm x := hβ 0
    have hb₁ : boundary.ι 1 ≫ β = s := hβ 1
    have hw : β ≫ p = ∂Δ[1].ι ≫ yonedaEquiv.symm (yonedaEquiv g).1 := by
      refine boundary.hom_ext fun j ↦ yonedaEquiv.injective ?_
      rw [← Category.assoc, ← Category.assoc, boundary.ι_ι, stdSimplex.yonedaEquiv_δ_comp,
        Equiv.apply_symm_apply, yonedaEquiv_comp]
      obtain rfl | rfl := Fin.exists_fin_two.1 ⟨j, rfl⟩
      · rw [hb₀, Equiv.apply_symm_apply]
        refine Eq.trans ?_ (congrArg (fun θ ↦ S.map (Quiver.Hom.op θ) (yonedaEquiv g).1)
          (SimplexCategory.Hom.ext_zero_left (SimplexCategory.const ⦋0⦌ ⦋1⦌ (Fin.last _))
            (SimplexCategory.δ (0 : Fin 2)) rfl))
        exact (yonedaEquiv g).2.symm
      · rw [hb₁, ← yonedaEquiv_comp, ← h₃, yonedaEquiv_comp]
        exact overVertex.forget_app_eq_δ _
    have : HasLiftingProperty ∂Δ[1].ι p := hp _ (MorphismProperty.monomorphisms.infer_property _)
    have sq : CommSq β ∂Δ[1].ι p (yonedaEquiv.symm (yonedaEquiv g).1) := ⟨hw⟩
    let t := yonedaEquiv sq.lift
    have ht : ∀ j, X.δ j t = yonedaEquiv (boundary.ι j ≫ β) := fun j ↦ by
      rw [← stdSimplex.yonedaEquiv_δ_comp, ← boundary.ι_ι, Category.assoc, sq.fac_left]
    have hlast : X.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ (Fin.last _)).op t = x := by
      refine (congrArg (fun θ ↦ X.map (Quiver.Hom.op θ) t) (SimplexCategory.Hom.ext_zero_left
        (SimplexCategory.const ⦋0⦌ ⦋1⦌ (Fin.last _)) (SimplexCategory.δ (0 : Fin 2)) rfl)).trans ?_
      exact (ht 0).trans (by rw [hb₀, Equiv.apply_symm_apply])
    refine ⟨yonedaEquiv.symm (⟨t, hlast⟩ : (overVertex x) _⦋0⦌), boundary.hom_ext₀, ?_, ?_⟩
    · refine yonedaEquiv.injective ?_
      rw [yonedaEquiv_comp]
      refine (congrArg ((forget x).app _) (Equiv.apply_symm_apply _ _)).trans ?_
      exact (overVertex.forget_app_eq_δ _).trans ((ht 1).trans (congrArg yonedaEquiv hb₁))
    · refine yonedaEquiv.injective (Subtype.ext ?_)
      rw [yonedaEquiv_comp]
      refine (congrArg (fun z ↦ ((mapTo p x).app _ z).1) (Equiv.apply_symm_apply _ _)).trans ?_
      exact (yonedaEquiv_comp sq.lift p).symm.trans
        ((congrArg yonedaEquiv sq.fac_right).trans (Equiv.apply_symm_apply _ _))
  · let G : Fin (n + 2) → (overVertex x) _⦋n⦌ := fun j ↦ yonedaEquiv (boundary.ι j ≫ f)
    let F : Fin (n + 3) → (Δ[n + 1] ⟶ X) :=
      Fin.lastCases (motive := fun _ ↦ Δ[n + 1] ⟶ X) s fun j ↦ yonedaEquiv.symm (G j).1
    have Fl : F (Fin.last _) = s := Fin.lastCases_last (motive := fun _ ↦ Δ[n + 1] ⟶ X)
    have Fc : ∀ j : Fin (n + 2), F j.castSucc = yonedaEquiv.symm (G j).1 :=
      Fin.lastCases_castSucc (motive := fun _ ↦ Δ[n + 1] ⟶ X)
    obtain ⟨β, hβ⟩ := boundary.exists_desc F (fun j k hjk ↦ by
      obtain ⟨j, rfl⟩ := j.eq_castSucc_of_ne_last (Fin.ne_last_of_lt hjk)
      refine yonedaEquiv.injective ?_
      rw [stdSimplex.yonedaEquiv_δ_comp, stdSimplex.yonedaEquiv_δ_comp, Fc,
        Equiv.apply_symm_apply]
      induction k using Fin.lastCases with
      | last =>
        rw [Fl]
        refine Eq.trans ?_ ((δ_last_cone_eq h₁ (boundary.ι_ι j)).trans ?_) <;>
          exact congrArg (fun l ↦ X.δ l _) (Fin.ext rfl)
      | cast k =>
        rw [Fc, Equiv.apply_symm_apply]
        exact δ_cone_eq ∂Δ[n + 1].ι f (Fin.castSucc_lt_castSucc_iff.1 hjk) (boundary.ι_ι j)
          (boundary.ι_ι k))
    have hw : β ≫ p = ∂Δ[n + 2].ι ≫ yonedaEquiv.symm (yonedaEquiv g).1 := by
      refine boundary.hom_ext fun j ↦ yonedaEquiv.injective ?_
      rw [← Category.assoc, hβ, ← Category.assoc, boundary.ι_ι, yonedaEquiv_comp,
        stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
      induction j using Fin.lastCases with
      | last =>
        rw [Fl, ← yonedaEquiv_comp, ← h₃, yonedaEquiv_comp]
        exact overVertex.forget_app_eq_δ _
      | cast j =>
        rw [Fc, Equiv.apply_symm_apply]
        refine (congrArg Subtype.val
          (yonedaEquiv_comp (boundary.ι j ≫ f) (mapTo p x)).symm).trans ?_
        rw [Category.assoc, h₂, ← Category.assoc, boundary.ι_ι, stdSimplex.yonedaEquiv_δ_comp,
          overVertex.δ_val]
    have : HasLiftingProperty ∂Δ[n + 2].ι p :=
      hp _ (MorphismProperty.monomorphisms.infer_property _)
    have sq : CommSq β ∂Δ[n + 2].ι p (yonedaEquiv.symm (yonedaEquiv g).1) := ⟨hw⟩
    let t := yonedaEquiv sq.lift
    have ht : ∀ j, X.δ j t = yonedaEquiv (F j) := fun j ↦ by
      rw [← stdSimplex.yonedaEquiv_δ_comp, ← boundary.ι_ι, Category.assoc, sq.fac_left, hβ]
    have hlast := vertex_last_of_δ_eq (x := x) (σ := G 0) (j := 0) (t := t) (by
      rw [ht, Fc, Equiv.apply_symm_apply])
    refine ⟨yonedaEquiv.symm (⟨t, hlast⟩ : (overVertex x) _⦋n + 1⦌), ?_, ?_, ?_⟩
    · refine boundary.hom_ext fun j ↦ yonedaEquiv.injective (Subtype.ext ?_)
      rw [← Category.assoc, boundary.ι_ι, stdSimplex.yonedaEquiv_δ_comp]
      refine (congrArg (fun z ↦ ((overVertex x).δ j z).1) (Equiv.apply_symm_apply _ _)).trans ?_
      refine (overVertex.δ_val j _).trans ?_
      exact (ht _).trans ((congrArg yonedaEquiv (Fc j)).trans (Equiv.apply_symm_apply _ _))
    · refine yonedaEquiv.injective ?_
      rw [yonedaEquiv_comp]
      refine (congrArg ((forget x).app _) (Equiv.apply_symm_apply _ _)).trans ?_
      exact (overVertex.forget_app_eq_δ _).trans ((ht _).trans (congrArg yonedaEquiv Fl))
    · refine yonedaEquiv.injective (Subtype.ext ?_)
      rw [yonedaEquiv_comp]
      refine (congrArg (fun z ↦ ((mapTo p x).app _ z).1) (Equiv.apply_symm_apply _ _)).trans ?_
      exact (yonedaEquiv_comp sq.lift p).symm.trans
        ((congrArg yonedaEquiv sq.fac_right).trans (Equiv.apply_symm_apply _ _))

end overVertex

open overVertex in
/-- Boundaries of dimension `n + 1` lift against a map as soon as boundaries of dimension `n` lift
in its slices over vertices relative to the slices of the base. -/
theorem exists_lift_boundary_succ_of_slice {X S : SSet.{u}} {p : X ⟶ S} {n : ℕ}
    (hq : ∀ (y : X _⦋0⦌) (f : (∂Δ[n] : SSet.{u}) ⟶ overVertex y) (s : Δ[n] ⟶ X)
      (g : Δ[n] ⟶ overVertex (p.app _ y)), f ≫ forget y = ∂Δ[n].ι ≫ s →
        f ≫ mapTo p y = ∂Δ[n].ι ≫ g → g ≫ forget _ = s ≫ p →
          ∃ l : Δ[n] ⟶ overVertex y, ∂Δ[n].ι ≫ l = f ∧ l ≫ forget y = s ∧ l ≫ mapTo p y = g)
    (β : (∂Δ[n + 1] : SSet.{u}) ⟶ X) (σ : Δ[n + 1] ⟶ S) (w : β ≫ p = ∂Δ[n + 1].ι ≫ σ) :
    ∃ τ : Δ[n + 1] ⟶ X, ∂Δ[n + 1].ι ≫ τ = β ∧ τ ≫ p = σ := by
  let v : (∂Δ[n + 1] : SSet.{u}) _⦋0⦌ :=
    ⟨stdSimplex.obj₀Equiv.symm (Fin.last (n + 1)), by
      rw [boundary_obj_eq_univ 0 (n + 1) (by omega)]; trivial⟩
  let y : X _⦋0⦌ := β.app _ v
  have hmem : ∀ {m : SimplexCategoryᵒᵖ} (z : (∂Δ[n] : SSet.{u}).obj m),
      stdSimplex.objEquiv.symm (extendLast (stdSimplex.objEquiv z.1)) ∈
        (∂Δ[n + 1] : (Δ[n + 1] : SSet.{u}).Subcomplex).obj (op ⦋m.unop.len + 1⦌) := by
    intro m z hz
    refine z.2 fun j ↦ ?_
    obtain ⟨i, hi⟩ := hz j.castSucc
    induction i using Fin.lastCases with
    | last => exact absurd (hi.symm.trans (extendLast_last _)) (Fin.castSucc_lt_last j).ne
    | cast i => exact ⟨i, Fin.castSucc_injective _ ((extendLast_castSucc _ i).symm.trans hi)⟩
  let f : (∂Δ[n] : SSet.{u}) ⟶ overVertex y :=
    { app := fun m ↦ ↾fun z ↦ ⟨β.app _ ⟨_, hmem z⟩, by
        refine (NatTrans.naturality_apply β _ _).symm.trans (congrArg (β.app _) (Subtype.ext ?_))
        refine stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext_zero_left _ _ ?_)
        exact extendLast_last _⟩
      naturality := fun m m' θ ↦ ConcreteCategory.hom_ext _ _ fun z ↦ Subtype.ext (by
        refine Eq.trans ?_ (NatTrans.naturality_apply β (extendLast θ.unop).op
          (⟨_, hmem z⟩ : (∂Δ[n + 1] : SSet.{u}).obj (op ⦋m.unop.len + 1⦌)))
        refine congrArg (β.app _) (Subtype.ext ?_)
        refine stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _
          (OrderHom.ext _ _ (funext fun i ↦ ?_)))
        induction i using Fin.lastCases with
        | last =>
          exact (extendLast_last _).trans ((congrArg (extendLast _).toOrderHom
            (extendLast_last θ.unop)).trans (extendLast_last _)).symm
        | cast i =>
          exact (extendLast_castSucc _ i).trans ((congrArg (extendLast _).toOrderHom
            (extendLast_castSucc θ.unop i)).trans (extendLast_castSucc _ _)).symm) }
  have hg : S.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ (Fin.last _)).op (yonedaEquiv σ) =
      p.app _ y := by
    refine Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app w (op ⦋0⦌)) v).symm
    refine (NatTrans.naturality_apply σ _ _).symm.trans (congrArg (σ.app _) ?_)
    exact stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext_zero_left _ _ rfl)
  let g : Δ[n] ⟶ overVertex (p.app _ y) :=
    yonedaEquiv.symm (⟨yonedaEquiv σ, hg⟩ : (overVertex (p.app _ y)) _⦋n⦌)
  obtain ⟨l, hl, hls, hlg⟩ := hq y f (boundary.ι (Fin.last _) ≫ β) g (by
      refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun z ↦ ?_
      refine (NatTrans.naturality_apply β (initialFace m.unop).op
        (⟨_, hmem z⟩ : (∂Δ[n + 1] : SSet.{u}).obj (op ⦋m.unop.len + 1⦌))).symm.trans ?_
      refine congrArg (β.app _) (Subtype.ext (stdSimplex.objEquiv.injective
        (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i ↦ ?_)))))
      exact (extendLast_castSucc _ i).trans (congrFun Fin.succAbove_last _).symm) (by
      refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun z ↦ Subtype.ext ?_
      refine (ConcreteCategory.congr_hom (NatTrans.congr_app w _) ⟨_, hmem z⟩).trans ?_
      change σ.app _ (stdSimplex.objEquiv.symm (extendLast (stdSimplex.objEquiv z.1))) =
        (S.map (extendLast (stdSimplex.objEquiv z.1)).op (yonedaEquiv σ))
      refine Eq.trans (congrArg (σ.app _) ?_) (NatTrans.naturality_apply σ _ _)
      exact stdSimplex.objEquiv.injective (Category.comp_id _).symm) (by
      refine yonedaEquiv.injective ?_
      rw [yonedaEquiv_comp, Category.assoc, w, ← Category.assoc, boundary.ι_ι,
        stdSimplex.yonedaEquiv_δ_comp]
      refine (congrArg ((forget _).app _) (Equiv.apply_symm_apply _ _)).trans ?_
      exact overVertex.forget_app_eq_δ _)
  refine ⟨yonedaEquiv.symm (yonedaEquiv l).1, ?_, ?_⟩
  · refine boundary.hom_ext fun j ↦ yonedaEquiv.injective ?_
    rw [← Category.assoc, boundary.ι_ι, stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
    induction j using Fin.lastCases with
    | last =>
      rw [← hls, yonedaEquiv_comp]
      exact (overVertex.forget_app_eq_δ _).symm
    | cast j =>
      obtain _ | n := n
      · obtain rfl : j = 0 := Fin.ext (by omega)
        refine ((congrArg (fun θ ↦ X.map (Quiver.Hom.op θ) (yonedaEquiv l).1)
          (SimplexCategory.Hom.ext_zero_left (SimplexCategory.δ (Fin.castSucc (0 : Fin 1)))
            (SimplexCategory.const ⦋0⦌ ⦋1⦌ (Fin.last _)) rfl)).trans (yonedaEquiv l).2).trans ?_
        exact congrArg (β.app _) (Subtype.ext (stdSimplex.objEquiv.injective
          (SimplexCategory.Hom.ext_zero_left _ _ rfl)))
      · rw [← overVertex.δ_val, ← stdSimplex.yonedaEquiv_δ_comp, ← boundary.ι_ι,
          Category.assoc, hl, yonedaEquiv_comp]
        refine congrArg (β.app _) (Subtype.ext ?_)
        refine congrArg stdSimplex.objEquiv.symm ((congrArg extendLast ?_).trans
          (extendLast_δ j))
        exact Category.id_comp (SimplexCategory.δ j)
  · refine yonedaEquiv.injective ?_
    rw [yonedaEquiv_comp, Equiv.apply_symm_apply]
    exact (congrArg Subtype.val (yonedaEquiv_comp l (mapTo p y))).symm.trans
      ((congrArg (fun q : Δ[n] ⟶ overVertex (p.app _ y) ↦ (yonedaEquiv q).1) hlg).trans
        (congrArg Subtype.val (Equiv.apply_symm_apply _ _)))

end SSet
