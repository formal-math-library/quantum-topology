import Canon.AlgebraicGeometry.Spectral.MappingSpace
import Canon.AlgebraicTopology.Quasicategory.CoherentNerve
import Canon.Lemmas.InfinityCat.Cylinder
import Canon.Lemmas.InfinityCat.MapEdges
import Mathlib.AlgebraicTopology.Quasicategory.Nerve

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial

namespace AlgebraicGeometry.Spectral.MappingSpaceSanity

/-- An option over a subsingleton type is determined by whether it is `some`. -/
lemma option_eq_of_isSome_iff {α : Type*} [Subsingleton α] {o₁ o₂ : Option α}
    (h : o₁.isSome ↔ o₂.isSome) : o₁ = o₂ := by
  rcases o₁ with _ | a <;> rcases o₂ with _ | b
  · rfl
  · simp only [Option.isSome_none, Bool.false_eq_true, Option.isSome_some, iff_true] at h
  · simp only [Option.isSome_some, Option.isSome_none, Bool.false_eq_true, iff_false,
      not_true_eq_false] at h
  · rw [Subsingleton.elim a b]

/-- The discrete simplicial set on `Bool`: two objects, no morphism between them. -/
abbrev boolDiscrete : SSet.{u} := (Functor.const SimplexCategoryᵒᵖ).obj (ULift.{u} Bool)

/-- Degenerate (`Λ = 0`, so `Mod_Λ` is a point): when `M` is terminal every `Map(X_A, Y_A)` is a
point, so `Map_Λ(X, Y) → Spec R` is a bijection on `n`-simplices for every `n`.
Catalogue: ht-con-the-relative-mapping-space-functor-map-x-y-over-spec-r. -/
theorem relativeMappingSpace_proj_bijective_of_isTerminal {C M : SSet.{u}} (hM : IsTerminal M)
    (X Y : C ⟶ M) (n : SimplexCategoryᵒᵖ) :
    Function.Bijective ((SSet.relativeMappingSpace.proj X Y).app n) := by
  classical
  have hs : ∀ {K : SSet.{u}} (f g : K ⟶ M), f = g := fun f g ↦ hM.hom_ext f g
  have : ∀ K : SSet.{u}, Subsingleton (K ⟶ M) := fun _ ↦ ⟨hs⟩
  refine ⟨fun p q hpq ↦ ?_, fun s ↦ ?_⟩
  · have h1 : p.1.1 = q.1.1 := SSet.yonedaEquiv.injective hpq
    refine Subtype.ext (Prod.ext h1 ?_)
    funext k a τ
    apply option_eq_of_isSome_iff
    rw [p.2.1, q.2.1, h1]
  · refine ⟨⟨(SSet.yonedaEquiv.symm s, fun k a τ ↦
        if SSet.ι₀ ≫ τ = (SSet.stdSimplex.{u}).map a ≫ SSet.yonedaEquiv.symm s then
          some (hM.from _) else none),
      fun k a τ ↦ ?_, fun k j b a τ θ h ↦ ?_, fun k a τ θ _ ↦ ⟨hs _ _, hs _ _⟩⟩, ?_⟩
    · dsimp only
      by_cases hτ : SSet.ι₀ ≫ τ = (SSet.stdSimplex.{u}).map a ≫ SSet.yonedaEquiv.symm s
      · rw [if_pos hτ]
        exact ⟨fun _ ↦ hτ, fun _ ↦ rfl⟩
      · rw [if_neg hτ]
        exact ⟨fun h ↦ (Bool.false_ne_true h).elim, fun h ↦ (hτ h).elim⟩
    · dsimp only at h ⊢
      have hτ : SSet.ι₀ ≫ τ = (SSet.stdSimplex.{u}).map a ≫ SSet.yonedaEquiv.symm s := by
        by_contra hτ
        rw [if_neg hτ] at h
        exact nomatch h
      rw [if_pos]
      · exact congrArg some (hs _ _)
      · rw [SSet.ι₀_comp_assoc, hτ, (SSet.stdSimplex.{u}).map_comp b a, Category.assoc]
    · exact SSet.yonedaEquiv.apply_symm_apply s

open InfinityCat in
/-- Over the base `Δ⁰` the points of `Map(X, Y)` are the edges from `X` to `Y`.
Catalogue: ht-con-the-relative-mapping-space-functor-map-x-y-over-spec-r. -/
theorem nonempty_relativeMappingSpace_iff {M : SSet.{u}} (a b : M _⦋0⦌) :
    Nonempty ((SSet.relativeMappingSpace (C := Δ[0]) (SSet.const a) (SSet.const b)) _⦋0⦌) ↔
      Nonempty (SSet.Edge a b) := by
  refine ⟨fun ⟨p⟩ ↦ ?_, fun ⟨e⟩ ↦ ?_⟩
  · obtain ⟨θ, hθ⟩ := Option.isSome_iff_exists.1
      ((p.2.1 ⦋0⦌ (𝟙 _) (SSet.stdSimplex.isTerminalObj₀.from _)).2
        (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _))
    obtain ⟨h0, h1⟩ := p.2.2.2 _ _ _ θ hθ
    rw [SSet.comp_const, SSet.comp_const] at h0 h1
    have e := MapEdge.component θ h0 h1 (SSet.stdSimplex.obj₀Equiv.symm 0)
    exact ⟨e.ofEq (const_app_vertex _ _) (const_app_vertex _ _)⟩
  · let t := SSet.yonedaEquiv.symm e.edge
    have h₀ : t.app _ (SSet.stdSimplex.obj₀Equiv.symm 0) = a := by
      refine Eq.trans (congrArg (M.map · e.edge) (Quiver.Hom.unop_inj (SimplexCategory.Hom.ext _ _
        (OrderHom.ext _ _ (funext fun j ↦ ?_))))) e.src_eq
      obtain rfl := Subsingleton.elim (α := Fin 1) j 0
      rfl
    have h₁ : t.app _ (SSet.stdSimplex.obj₀Equiv.symm 1) = b := by
      refine Eq.trans (congrArg (M.map · e.edge) (Quiver.Hom.unop_inj (SimplexCategory.Hom.ext _ _
        (OrderHom.ext _ _ (funext fun j ↦ ?_))))) e.tgt_eq
      obtain rfl := Subsingleton.elim (α := Fin 1) j 0
      rfl
    refine ⟨⟨(𝟙 _, fun k a τ ↦ some (snd _ _ ≫ t)),
      fun k a τ ↦ ⟨fun _ ↦ SSet.stdSimplex.isTerminalObj₀.hom_ext _ _, fun _ ↦ rfl⟩,
      fun k j b a τ θ h ↦ ?_, fun k a τ θ h ↦ ?_⟩⟩
    · obtain rfl := Option.some.inj h
      simp only [whiskerRight_snd_assoc]
    · obtain rfl := Option.some.inj h
      rw [SSet.ι₀_snd_assoc, SSet.ι₁_snd_assoc, SSet.const_comp, SSet.const_comp, h₀, h₁,
        SSet.comp_const, SSet.comp_const, SSet.comp_const, SSet.comp_const]
      exact ⟨rfl, rfl⟩

/-- Test (direction): over the base `Δ⁰`, with target `Δ¹` and `X`, `Y` constant at the vertices
`0` and `1`, `Map(X, Y)` has a point.
Catalogue: ht-con-the-relative-mapping-space-functor-map-x-y-over-spec-r. -/
theorem nonempty_relativeMappingSpace_zero_one :
    Nonempty ((SSet.relativeMappingSpace (C := Δ[0]) (M := Δ[1])
      (SSet.const (SSet.stdSimplex.obj₀Equiv.{u}.symm 0))
      (SSet.const (SSet.stdSimplex.obj₀Equiv.{u}.symm 1))) _⦋0⦌) :=
  (nonempty_relativeMappingSpace_iff _ _).2 ⟨SSet.Edge.mk (SSet.yonedaEquiv (𝟙 _))
    InfinityCat.stdSimplex_δ_one_id InfinityCat.stdSimplex_δ_zero_id⟩

/-- Non-instance (direction): with `X`, `Y` constant at the vertices `1` and `0` of `Δ¹`,
`Map(X, Y)` is empty.
Catalogue: ht-con-the-relative-mapping-space-functor-map-x-y-over-spec-r. -/
theorem isEmpty_relativeMappingSpace_one_zero :
    IsEmpty ((SSet.relativeMappingSpace (C := Δ[0]) (M := Δ[1])
      (SSet.const (SSet.stdSimplex.obj₀Equiv.{u}.symm 1))
      (SSet.const (SSet.stdSimplex.obj₀Equiv.{u}.symm 0))) _⦋0⦌) := by
  refine ⟨fun p ↦ ?_⟩
  obtain ⟨e⟩ := (nonempty_relativeMappingSpace_iff _ _).1 ⟨p⟩
  have h := (SSet.stdSimplex.objEquiv e.edge).toOrderHom.monotone (Fin.zero_le (1 : Fin 2))
  have h₀ : (SSet.stdSimplex.objEquiv e.edge).toOrderHom 0 = 1 :=
    congrArg (fun t ↦ (SSet.stdSimplex.objEquiv t).toOrderHom 0) e.src_eq
  have h₁ : (SSet.stdSimplex.objEquiv e.edge).toOrderHom 1 = 0 :=
    congrArg (fun t ↦ (SSet.stdSimplex.objEquiv t).toOrderHom 0) e.tgt_eq
  rw [h₀, h₁] at h
  exact absurd h (by decide)

/-- Non-instance (the ends are imposed): over the base `Δ⁰`, with the discrete target on `Bool`
and `X`, `Y` constant at `false` and `true`, `Map(X, Y)` is empty, as there is no morphism between
distinct objects of a discrete space.
Catalogue: ht-con-the-relative-mapping-space-functor-map-x-y-over-spec-r. -/
theorem isEmpty_relativeMappingSpace_false_true :
    IsEmpty ((SSet.relativeMappingSpace (C := Δ[0]) (M := boolDiscrete.{u})
      (SSet.const (ULift.up false)) (SSet.const (ULift.up true))) _⦋0⦌) := by
  refine ⟨fun p ↦ ?_⟩
  obtain ⟨e⟩ := (nonempty_relativeMappingSpace_iff _ _).1 ⟨p⟩
  exact Bool.false_ne_true (congrArg ULift.down (e.src_eq.symm.trans e.tgt_eq))

end AlgebraicGeometry.Spectral.MappingSpaceSanity
