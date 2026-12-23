import Canon.AlgebraicTopology.Quasicategory.Deformation.SquareZero
import Canon.Lemmas.Quasicategory.NerveLimit
import Canon.Lemmas.SSet.ArrowVertex
import Canon.Lemmas.InfinityCat.FullSubfamily
import Canon.Lemmas.InfinityCat.CoCartesian
import Canon.Lemmas.InfinityCat.Stable.StableEquivalence
import Canon.Lemmas.InfinityCat.Stable.DegenerateSquare

/-!
# Extended derivations: tests

The four corners of an extended derivation `Ã ⟶ A` over `0 ⟶ M` lie over `Ã`, `A`, `A` and `A`.
In a preorder every spectrum object is zero, so there the square-zero extensions are the
isomorphisms.
-/

section

universe w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Limits Simplicial
  Opposite SSet SSet.NerveLimit InfinityCat

namespace SSet.SquareZeroTests

section Corners

variable {C T : SSet.{u}} {G : T ⟶ (ihom Δ[1]).obj C}

/-- The vertex `i` of the interval. -/
abbrev v (i : Fin 2) : (Δ[1] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm i

/-- The collapse of the square onto its first edge is the larger of the two coordinates. -/
theorem derivationCollapse_eq : derivationCollapse.{u} = squareMax := rfl

theorem derivationCollapse_vertex (i j : Fin 2) :
    derivationCollapse.{u}.app _ (unitSquareVertex i j) = v (max i j) := by
  apply stdSimplex.obj₀Equiv.injective
  fin_cases i <;> fin_cases j <;> rfl

/-- The corner `(i, j)` of an extended derivation lies over the end `j` of the interval, and over
`Ã` for `(0, 0)` and `A` for the other three corners. -/
theorem proj_corner {hG : IsTangentBundle.{w} C G}
    {σ : Δ[1] ⊗ Δ[1] ⟶ tangentCorrespondence C G hG} {f : Δ[1] ⟶ C}
    (h : IsExtendedDerivation hG σ f) (i j : Fin 2) :
    (tangentCorrespondence.proj C G hG).app _ (σ.app _ (unitSquareVertex i j)) =
      (v j, f.app _ (v (max i j))) := by
  rw [← derivationCollapse_vertex]
  exact congrArg (fun g : Δ[1] ⊗ Δ[1] ⟶ Δ[1] ⊗ C => g.app _ (unitSquareVertex i j)) h.1

end Corners

/-- A square in the nerve of a preorder is a pullback square iff its first corner is the meet. -/
theorem isPullbackSquare_nerve_iff {Q : Type u} [Preorder Q] (z : Δ[1] ⊗ Δ[1] ⟶ nerve Q) :
    IsPullbackSquare ((unitSquareTriangle 0 1).map z) ((unitSquareTriangle 1 0).map z) ↔
    ∀ b, b ≤ nerveEquiv (z.app _ (unitSquareVertex 1 0)) →
      b ≤ nerveEquiv (z.app _ (unitSquareVertex 0 1)) →
      b ≤ nerveEquiv (z.app _ (unitSquareVertex 0 0)) := by
  rw [isPullbackSquare_iff_isFinalCone]
  obtain ⟨c, he, hx⟩ := exists_coneCylinder_eq (p := hornCospan _ _) (cospanCollapse ≫ z) _
      (ι₀_cospanCollapse_comp z) (ι₁_cospanCollapse_comp z)
  rw [← he, ← hx, ← isLimitCone_iff_isFinalCone c, isLimitCone_iff_isGLB _ c]
  let q := hornCospan ((unitSquareEdge 1 0 1 1).map z) ((unitSquareEdge 0 1 1 1).map z)
  have e1 : q.app _ (horn₂₂.ι₀₂.app _ (stdSimplex.obj₀Equiv.symm 0)) =
      z.app _ (unitSquareVertex 1 0) := by
    rw [← NatTrans.comp_app_apply]
    simp only [q]
    rw [hornCospan, horn₂₂.isPushout.inl_desc]
    exact Edge.yonedaEquiv_symm_app_zero _
  have e2 : q.app _ (horn₂₂.ι₁₂.app _ (stdSimplex.obj₀Equiv.symm 0)) =
      z.app _ (unitSquareVertex 0 1) := by
    rw [← NatTrans.comp_app_apply]
    simp only [q]
    rw [hornCospan, horn₂₂.isPushout.inr_desc]
    exact Edge.yonedaEquiv_symm_app_zero _
  have e3 : q.app _ (horn₂₂.ι₀₂.app _ (stdSimplex.obj₀Equiv.symm 1)) =
      z.app _ (unitSquareVertex 1 1) := by
    rw [← NatTrans.comp_app_apply]
    simp only [q]
    rw [hornCospan, horn₂₂.isPushout.inl_desc]
    exact Edge.yonedaEquiv_symm_app_one _
  constructor
  · intro h b h1 h2
    refine h.2 ?_
    rintro _ ⟨k, rfl⟩
    change b ≤ nerveEquiv (q.app _ k)
    have hk : k = horn₂₂.ι₀₂.app _ (stdSimplex.obj₀Equiv.symm 0) ∨
        k = horn₂₂.ι₁₂.app _ (stdSimplex.obj₀Equiv.symm 0) ∨
        k = horn₂₂.ι₀₂.app _ (stdSimplex.obj₀Equiv.symm 1) := by
      have h3 : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide
      rcases h3 (stdSimplex.obj₀Equiv k.1) with h | h | h
      · exact Or.inl (Subtype.ext (stdSimplex.obj₀Equiv.injective (h.trans rfl)))
      · exact Or.inr (Or.inl (Subtype.ext (stdSimplex.obj₀Equiv.injective (h.trans rfl))))
      · exact Or.inr (Or.inr (Subtype.ext (stdSimplex.obj₀Equiv.injective (h.trans rfl))))
    rcases hk with rfl | rfl | rfl
    · rw [e1]; exact h1
    · rw [e2]; exact h2
    · rw [e3]; exact h1.trans (edge_le ((unitSquareEdge 1 0 1 1).map z))
  · intro h
    refine ⟨?_, fun b hb => h b ?_ ?_⟩
    · rintro _ ⟨k, rfl⟩
      exact coneApex_le _ c k
    · rw [← e1]; exact hb ⟨_, rfl⟩
    · rw [← e2]; exact hb ⟨_, rfl⟩

variable (P : Type u) [Preorder P]

/-- The tangent bundle `c ↦ id_c` of a preorder: every spectrum object is zero. -/
noncomputable abbrev G : nerve P ⟶ (ihom Δ[1]).obj (nerve P) := curry (snd Δ[1] (nerve P))

variable (hG : IsTangentBundle.{w} (nerve P) (G P))

theorem le_of_mem {A : SSet.{u}} (σ : A ⟶ Δ[1]) (x : (deltaOneBar σ : SSet.{u}) _⦋0⦌) :
    stdSimplex.obj₀Equiv x.1.1 ≤ stdSimplex.obj₀Equiv (σ.app _ x.1.2) :=
  SSet.ArrowVertex.mem_largestWith_zero.1 x.2

theorem values {A : SSet.{u}} (σ : A ⟶ Δ[1]) (τ : (deltaOneBar σ : SSet.{u}) ⟶ nerve P)
    (y : (fiberOverOne σ : SSet.{u}) ⟶ nerve P)
    (h : fiberOverOneToBar σ ≫ τ = uncurry (y ≫ G P)) :
    τ = (deltaOneBar σ).ι ≫ snd _ _ ≫ deltaOneBarIncl σ ≫ τ ∧
      y = (fiberOverOne σ).ι ≫ deltaOneBarIncl σ ≫ τ := by
  have h' : fiberOverOneToBar σ ≫ τ = snd _ _ ≫ y := by
    rw [h, uncurry_natural_left, uncurry_curry, whiskerLeft_snd]
  have hv : ∀ (t : (Δ[1] : SSet.{u}) _⦋0⦌) (a : (fiberOverOne σ : SSet.{u}) _⦋0⦌),
      τ.app _ ((fiberOverOneToBar σ).app _ (t, a)) = y.app _ a := fun t a =>
    congrArg (fun g : (Δ[1] ⊗ (fiberOverOne σ : SSet.{u}) : SSet.{u}) ⟶ nerve P => g.app _ (t, a)) h'
  constructor
  · refine vertexSeparated_nerve P _ _ fun x => ?_
    change τ.app _ x = τ.app _ ((deltaOneBarIncl σ).app _ x.1.2)
    have hx := le_of_mem σ x
    by_cases h1 : stdSimplex.obj₀Equiv (σ.app _ x.1.2) = 1
    · have ha : x.1.2 ∈ (fiberOverOne σ).obj (op ⦋0⦌) := by
        refine (stdSimplex.obj₀Equiv_symm_mem_face_iff {1} _).2 ?_ |> fun h => by
          rwa [Equiv.symm_apply_apply] at h
        exact Finset.mem_singleton.2 h1
      refine Eq.trans (?_ : _ = y.app _ ⟨x.1.2, ha⟩) ?_
      · exact hv x.1.1 ⟨x.1.2, ha⟩
      · exact (hv (σ.app _ x.1.2) ⟨x.1.2, ha⟩).symm
    · congr 1
      refine Subtype.ext (Prod.ext (stdSimplex.obj₀Equiv.injective ?_) rfl)
      change _ = stdSimplex.obj₀Equiv (σ.app _ x.1.2)
      exact (by decide : ∀ s t : Fin 2, s ≤ t → ¬ t = 1 → s = t) _ _ hx h1
  · refine vertexSeparated_nerve P _ _ fun a => ?_
    exact (hv (σ.app _ a.1) a).symm

theorem proj_bijective (n : SimplexCategoryᵒᵖ) :
    Function.Bijective ((tangentCorrespondence.proj (nerve P) (G P) hG).app n) := by
  constructor
  · rintro ⟨σ, ⟨τ, y⟩, h⟩ ⟨σ', ⟨τ', y'⟩, h'⟩ e
    obtain rfl : σ = σ' := SSet.yonedaEquiv.injective (congrArg Prod.fst e)
    have e2 : deltaOneBarIncl σ ≫ (show (deltaOneBar σ : SSet.{u}) ⟶ nerve P from τ) =
      deltaOneBarIncl σ ≫ (show (deltaOneBar σ : SSet.{u}) ⟶ nerve P from τ') :=
      SSet.yonedaEquiv.injective (congrArg Prod.snd e)
    obtain ⟨a, b⟩ := values P σ τ y h
    obtain ⟨a', b'⟩ := values P σ τ' y' h'
    have hτ : τ = τ' := by
      refine a.trans (Eq.trans ?_ a'.symm)
      exact congrArg (fun g => (deltaOneBar σ).ι ≫ snd _ _ ≫ g) e2
    have hy : y = y' := by
      refine b.trans (Eq.trans ?_ b'.symm)
      exact congrArg (fun g => (fiberOverOne σ).ι ≫ g) e2
    subst hτ hy
    rfl
  · rintro ⟨a, c⟩
    let σ : SSet.stdSimplex.obj n.unop ⟶ Δ[1] := SSet.yonedaEquiv.symm a
    let c' : SSet.stdSimplex.obj n.unop ⟶ nerve P := SSet.yonedaEquiv.symm c
    refine ⟨⟨σ, ⟨((deltaOneBar σ).ι ≫ snd _ _ ≫ c', (fiberOverOne σ).ι ≫ c'), ?_⟩⟩, ?_⟩
    · change fiberOverOneToBar σ ≫ (deltaOneBar σ).ι ≫ snd _ _ ≫ c' =
        uncurry (((fiberOverOne σ).ι ≫ c') ≫ G P)
      rw [uncurry_natural_left, uncurry_curry, whiskerLeft_snd]
      rfl
    · refine Prod.ext (SSet.yonedaEquiv.apply_symm_apply a) ?_
      exact (congrArg SSet.yonedaEquiv
        (show deltaOneBarIncl σ ≫ (deltaOneBar σ).ι ≫ snd _ _ ≫ c' = c' from rfl)).trans
        (SSet.yonedaEquiv.apply_symm_apply c)

/-- The tangent correspondence of a preorder `C` is `Δ¹ × C`. -/
instance : IsIso (tangentCorrespondence.proj (nerve P) (G P) hG) := by
  have (n : SimplexCategoryᵒᵖ) : IsIso ((tangentCorrespondence.proj (nerve P) (G P) hG).app n) :=
    (isIso_iff_bijective _).2 (proj_bijective P hG n)
  exact NatIso.isIso_of_isIso_app _

/-- The preorder `[1] × P`. -/
def Q := ULift.{u} (Fin 2) × P
instance : Preorder (Q P) := inferInstanceAs (Preorder (ULift.{u} (Fin 2) × P))

/-- `Δ¹ × N(P)` is the nerve of the preorder `[1] × P`. -/
noncomputable def prodNerve : (Δ[1] ⊗ nerve P : SSet.{u}) ⟶ nerve (Q P) where
  app n := ↾fun x => (Monotone.functor
    (f := fun i => ((((stdSimplex.isoNerve.{u} 1).hom.app n x.1).obj i, x.2.obj i) : Q P))
    (fun _ _ h => ⟨leOfHom (((stdSimplex.isoNerve.{u} 1).hom.app n x.1).map (homOfLE h)),
      leOfHom (x.2.map (homOfLE h))⟩) : ComposableArrows (Q P) n.unop.len)
  naturality _ _ _ := rfl

theorem functor_ext {R : Type u} [Preorder R] {k : ℕ} {a b : ComposableArrows R k}
    (h : ∀ i, a.obj i = b.obj i) : a = b :=
  CategoryTheory.Functor.ext h fun _ _ _ => Subsingleton.elim _ _

instance : IsIso (prodNerve P) := by
  have (n : SimplexCategoryᵒᵖ) : IsIso ((prodNerve P).app n) := by
    refine (isIso_iff_bijective _).2 ⟨?_, fun F => ?_⟩
    · rintro ⟨a, b⟩ ⟨a', b'⟩ e
      have e' (i : Fin (n.unop.len + 1)) := congrArg (fun F : ComposableArrows (Q P) _ => F.obj i) e
      refine Prod.ext (SSet.stdSimplex.ext _ _ fun i => ?_)
        (functor_ext fun i => congrArg (fun t : Q P => t.2) (e' i))
      exact congrArg (fun t : Q P => t.1.down) (e' i)
    · let F : ComposableArrows (Q P) n.unop.len := F
      let a : ComposableArrows (ULift.{u} (Fin 2)) n.unop.len :=
        F ⋙ (Monotone.functor (f := fun t : Q P => t.1) fun _ _ h => h.1)
      let b : ComposableArrows P n.unop.len :=
        F ⋙ (Monotone.functor (f := fun t : Q P => t.2) fun _ _ h => h.2)
      exact ⟨((stdSimplex.isoNerve.{u} 1).inv.app n a, b), functor_ext fun i => rfl⟩
  exact NatIso.isIso_of_isIso_app _

/-- The isomorphism of the tangent correspondence of `P` with the nerve of `[1] × P`. -/
noncomputable abbrev toNerve := tangentCorrespondence.proj (nerve P) (G P) hG ≫ prodNerve P

/-- Pullback squares of the tangent correspondence of `P`, read in `[1] × P`. -/
theorem isPullbackSquare_iff (σ : Δ[1] ⊗ Δ[1] ⟶ tangentCorrespondence (nerve P) (G P) hG) :
    IsPullbackSquare ((unitSquareTriangle 0 1).map σ) ((unitSquareTriangle 1 0).map σ) ↔
      IsPullbackSquare ((unitSquareTriangle 0 1).map (σ ≫ toNerve P hG))
        ((unitSquareTriangle 1 0).map (σ ≫ toNerve P hG)) := by
  have : Quasicategory (tangentCorrespondence (nerve P) (G P) hG) :=
    (isEquivalence_of_isIso (inv (toNerve P hG))).2.1
  exact ((isEquivalence_of_isIso (toNerve P hG)).isPullbackSquare_comp_iff σ).symm

/-- In a preorder an arrow `Ã ⟶ A` carries an extended derivation iff it is invertible. -/
theorem exists_isExtendedDerivation_iff (f : Δ[1] ⟶ nerve P) :
    (∃ σ, IsExtendedDerivation hG σ f) ↔
      nerveEquiv (f.app _ (v 1)) ≤ nerveEquiv (f.app _ (v 0)) := by
  have val (σ : Δ[1] ⊗ Δ[1] ⟶ tangentCorrespondence (nerve P) (G P) hG)
      (h : σ ≫ tangentCorrespondence.proj (nerve P) (G P) hG =
        lift (snd Δ[1] Δ[1]) (derivationCollapse ≫ f)) (i j : Fin 2) :
      nerveEquiv ((σ ≫ toNerve P hG).app _ (unitSquareVertex i j)) =
        ((ULift.up j, nerveEquiv (f.app _ (v (max i j)))) : Q P) := by
    have e : σ ≫ toNerve P hG = lift (snd Δ[1] Δ[1]) (derivationCollapse ≫ f) ≫ prodNerve P := by
      rw [← h, Category.assoc]
    rw [e, ← derivationCollapse_vertex]
    rfl
  constructor
  · rintro ⟨σ, h, -, hp⟩
    replace hp : IsPullbackSquare ((unitSquareTriangle 0 1).map σ)
        ((unitSquareTriangle 1 0).map σ) := by
      obtain ⟨_, _, _, _, _, _, _, _, _, τ₁, τ₂, h₁, h₂, hp⟩ := hp
      exact (NerveSquare.isPullbackSquare_congr (h₁.trans (squareTriangle_eq σ).1)
        (h₂.trans (squareTriangle_eq σ).2)).1 hp
    replace hp := (isPullbackSquare_nerve_iff _).1 ((isPullbackSquare_iff P hG σ).1 hp)
      (ULift.up 0, nerveEquiv (f.app _ (v 1)))
    rw [val σ h, val σ h, val σ h] at hp
    exact (hp ⟨le_rfl, le_rfl⟩ ⟨Fin.zero_le _, le_rfl⟩).2
  · intro hf
    let s : (Δ[1] ⊗ Δ[1] : SSet.{u}) ⟶ Δ[1] ⊗ nerve P :=
      lift (snd Δ[1] Δ[1]) (derivationCollapse ≫ f)
    let σ := s ≫ inv (tangentCorrespondence.proj (nerve P) (G P) hG)
    have hσ : σ ≫ tangentCorrespondence.proj (nerve P) (G P) hG = s := by simp [σ]
    refine ⟨σ, hσ, ?_, ?_⟩
    · set x := σ.app _ (SSet.squareVertex 0 1) with hx
      let p := tangentCorrespondence.proj (nerve P) (G P) hG
      have hsep : VertexSeparated (fiber p (p.app _ x)) := fun A F G _ => by
        rw [← cancel_mono (pullback.snd p (const (X := Δ[0]) (p.app _ x)))]
        exact stdSimplex.isTerminalObj₀.hom_ext _ _
      let z' : Δ[0] ⟶ fiber p (p.app _ x) := pullback.lift (const x) (𝟙 _) (by
        rw [const_comp, Category.id_comp])
      refine ⟨z'.app _ (stdSimplex.obj₀Equiv.symm 0), ?_, ?_⟩
      · rw [← NatTrans.comp_app_apply, pullback.lift_fst, SSet.ArrowVertex.const_app]
      · have key (a b : (fiber p (p.app _ x)) _⦋0⦌) : a = b := by
          apply SSet.yonedaEquiv.symm.injective
          rw [← cancel_mono (pullback.snd p (const (X := Δ[0]) (p.app _ x)))]
          exact stdSimplex.isTerminalObj₀.hom_ext _ _
        exact ⟨fun w => hsep.trivialFibrations_toUnit_homSpace (const w) (key _ _) (key _ _),
          fun w => hsep.trivialFibrations_toUnit_homSpace (const w) (key _ _) (key _ _)⟩
    · refine ⟨_, _, _, _, _, _, _, _, _, (unitSquareTriangle 0 1).map σ,
        (unitSquareTriangle 1 0).map σ, (squareTriangle_eq σ).1.symm, (squareTriangle_eq σ).2.symm,
        ?_⟩
      refine (isPullbackSquare_iff P hG σ).2 ((isPullbackSquare_nerve_iff _).2 ?_)
      rintro ⟨i, b⟩ h1 h2
      rw [val σ hσ] at h1 h2 ⊢
      exact ⟨h1.1, h2.2.trans hf⟩

end SSet.SquareZeroTests

end
