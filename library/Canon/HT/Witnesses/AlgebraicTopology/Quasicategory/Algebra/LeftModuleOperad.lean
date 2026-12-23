import Canon.HT.Witnesses.AlgebraicTopology.Quasicategory.Algebra.LeftModule

/-!
# `LM^⊗` is an ∞-operad

The forgetful map `SSet.lmProj : N(LM^⊗) ⟶ N(Fin∗)`, which sends a pair `(⟨n⟩, S)` to `⟨n⟩`,
is an ∞-operad (Lurie, *Higher Algebra*, Definition 4.2.1.7 with Example 2.1.1.21): it is the
nerve of a functor between ordinary categories, hence an inner fibration; an inert map
`⟨n⟩ → ⟨n'⟩` lifts to the morphism out of `(⟨n⟩, S)` whose fibres are single points, and that
morphism is coCartesian; the morphisms `(⟨n⟩, S) → (⟨1⟩, S ∩ {i})` over the maps `ρⁱ` exhibit
`(⟨n⟩, S)` as a product relative to the projection; and a family of `n` colours is the family of
colours of one object over `⟨n⟩`.

## Main results

* `lmRelProd`: the morphisms `lmLeg x i` form a product cone relative to `LM^⊗ → Fin∗`.
* `isInfinityOperad_lmProj`: `SSet.lmProj` is an ∞-operad.
-/

open CategoryTheory Simplicial Opposite SSet
open HT.Witnesses.AlgebraicTopology.Quasicategory.Algebra.LeftModule

noncomputable section

namespace HT.Witnesses.AlgebraicTopology.Quasicategory.Algebra.LeftModuleOperad

/-- The projection `N(LM^⊗) → N(Fin∗)` is the nerve of the composite functor
`LM^⊗ → Assoc^⊗ → Fin∗`, read through the `ULift` wrappers of the two nerves. -/
theorem lmProj_eq_down_comp : lmProj.{0} =
    down (nerve LM) ≫ nerveMap (LM.toAss ⋙ Ass.toFinPointed) ≫ up (nerve FinPointed) := rfl

/-- The value of the projection on the edge of a morphism of `LM^⊗`. -/
theorem lmProj_app_up_mk₁ {x y : LM} (φ : x ⟶ y) :
    lmProj.{0}.app (op ⦋1⦌) (ULift.up (ComposableArrows.mk₁ φ)) =
      ULift.up (ComposableArrows.mk₁ ((LM.toAss ⋙ Ass.toFinPointed).map φ)) :=
  congrArg ULift.up (ComposableArrows.ext₁ rfl rfl (by simp; rfl))

/-- The morphisms `lmLeg x i : (⟨n⟩, S) → (⟨1⟩, S ∩ {i})` form a product cone relative to the
functor `LM^⊗ → Fin∗`. -/
theorem lmRelProd (x : LM) : IsRelProd (LM.toAss ⋙ Ass.toFinPointed) (lmLeg x) := by
  intro y β g hg
  have hg' : ∀ i, (g i).toAss.toFinPointed = β ≫ FinPointed.proj x.n i := hg
  let h : Ass.Hom y.n x.n :=
    { toFinPointed := β
      fibre i := (g i).toAss.fibre (0 : Fin 1)
      nodup i := (g i).toAss.nodup (0 : Fin 1)
      mem_fibre a i := by
        refine ((g i).toAss.mem_fibre a (0 : Fin 1)).trans ?_
        rw [hg']
        change (β.hom.toFun (some a)).bind
            (fun (j : Fin x.n) => if j = i then some 0 else none) =
          some (0 : Fin 1) ↔ β.hom.toFun (some a) = some i
        cases β.hom.toFun (some a) with
        | none => exact ⟨fun h => (by cases h), fun h => (by cases h)⟩
        | some j =>
          change (if (show Fin x.n from j) = i then some (0 : Fin 1) else none) = some 0 ↔
            some j = some i
          by_cases hj : j = i
          · subst hj
            exact ⟨fun _ => rfl, fun _ => if_pos rfl⟩
          · refine ⟨fun h => ?_, fun h => absurd (Option.some_injective _ h) hj⟩
            split at h
            · exact absurd ‹_› hj
            · cases h }
  let H : y ⟶ x := ⟨h, fun i => (g i).coloring (0 : Fin 1)⟩
  refine ⟨H, ⟨rfl, fun i => ?_⟩, ?_⟩
  · refine LM.Hom.ext (assHom_ext_fibre (funext fun j => ?_))
    obtain rfl : j = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    exact List.flatMap_singleton _ _
  · rintro h₁ ⟨-, hc⟩
    refine LM.Hom.ext (assHom_ext_fibre (funext fun i => ?_))
    have := congrArg (fun φ : y ⟶ _ => φ.toAss.fibre (0 : Fin 1)) (hc i)
    exact (List.flatMap_singleton _ _).symm.trans this

/-- A morphism of `LM^⊗` over `ρⁱ` is `lmLeg x i`. -/
theorem mk₁_eq_lmLeg (x : LM) (i : Fin x.n) {y : LM} (φ : x ⟶ y)
    (h : lmProj.{0}.app (op ⦋1⦌) (ULift.up (ComposableArrows.mk₁ φ)) =
      finStarEdge (FinPointed.proj x.n i)) :
    (ComposableArrows.mk₁ φ : (nerve LM) _⦋1⦌) = ComposableArrows.mk₁ (lmLeg x i) := by
  rw [lmProj_app_up_mk₁] at h
  obtain ⟨n, col⟩ := y
  obtain rfl : n = 1 := congrArg (fun z : finPointedNerve.{0} _⦋1⦌ => z.down.obj 1) h
  have hα : φ.toAss.toFinPointed = FinPointed.proj x.n i :=
    arrow_eq (congrArg (fun z : finPointedNerve.{0} _⦋1⦌ => Arrow.mk z.down.hom) h)
  have hfib : φ.toAss.fibre (0 : Fin 1) = [i] := by
    have hmem : ∀ l, l ∈ φ.toAss.fibre (0 : Fin 1) ↔ l ∈ [i] := fun l => by
      rw [φ.toAss.mem_fibre, hα]
      exact ((assLeg x.n i).mem_fibre l (0 : Fin 1)).symm
    exact List.perm_singleton.1
      ((List.perm_ext_iff_of_nodup (φ.toAss.nodup (0 : Fin 1)) (List.nodup_singleton i)).2 hmem)
  have hcol : x.col i = col 0 := by
    have := φ.coloring (0 : Fin 1)
    rw [hfib] at this
    exact col_eq_of_coloring this
  obtain rfl : col = fun _ => x.col i :=
    funext fun j => by rw [Subsingleton.elim (α := Fin 1) j 0]; exact hcol.symm
  congr 1
  exact LM.Hom.ext (assHom_ext_fibre (funext fun j => by
    rw [Subsingleton.elim j 0, hfib]; rfl))

/-- An object of `LM^⊗` over `⟨1⟩` is one of the two colours. -/
theorem lm_eq_ofColor (y : LM) (h : y.n = 1) : ∃ c : LM.Color, y = LM.ofColor c := by
  obtain ⟨n, col⟩ := y
  change n = 1 at h
  subst h
  exact ⟨col (0 : Fin 1), congrArg (LM.mk 1)
    (funext fun j => by rw [Subsingleton.elim (α := Fin 1) j 0])⟩

/-- A relative product cone for `p` remains one for `p` composed with the isomorphism
`ULift X ≅ X`. -/
theorem isDiscreteRelativeLimit_down_comp {X Y : SSet.{0}} (p : X ⟶ Y)
    (x : (uliftFunctor.obj X) _⦋0⦌) {n : ℕ} (e : Fin n → (uliftFunctor.obj X) _⦋1⦌)
    (h : IsDiscreteRelativeLimit p ((down X).app _ x) fun i => (down X).app _ (e i)) :
    IsDiscreteRelativeLimit (down X ≫ p) x e := by
  intro k ω₀ σ τ₀ τ hω hσe hσω hτ₀ hτ hττ
  obtain ⟨ω, h1, h2, h3⟩ := h k (ω₀ ≫ down X) (fun i => σ i ≫ down X) τ₀ τ
    (fun v hv => by
      change (down X).app _ (ω₀.app _ v) = _
      rw [hω v hv])
    (fun i => by
      change (down X).app _ ((σ i).app _ _) = _
      rw [hσe i])
    (fun i m s t ht => by
      change (down X).app _ ((σ i).app m t) = (down X).app _ (ω₀.app m s)
      rw [hσω i m s t ht])
    (by rw [Category.assoc]; exact hτ₀) (fun i => by rw [Category.assoc]; exact hτ i) hττ
  refine ⟨ω ≫ up X, ?_, ?_, fun i => ?_⟩
  · rw [← Category.assoc, h1, Category.assoc, down_up, Category.comp_id]
  · rw [Category.assoc, ← Category.assoc (up X), up_down, Category.id_comp, h2]
  · obtain ⟨σ', s1, s2, s3⟩ := h3 i
    refine ⟨σ' ≫ up X, ?_, ?_, ?_⟩
    · rw [← Category.assoc, s1, Category.assoc, down_up, Category.comp_id]
    · rw [Category.assoc, ← Category.assoc (up X), up_down, Category.id_comp, s2]
    · rw [← Category.assoc, s3]

/-- An inner fibration remains one after composition with the isomorphism `ULift X ≅ X`. -/
theorem innerFibrations_down_comp {X Y : SSet.{0}} (p : X ⟶ Y) (h : innerFibrations p) :
    innerFibrations (down X ≫ p) := by
  have : IsIso (down X) := ⟨up X, down_up X, up_down X⟩
  exact (MorphismProperty.cancel_left_of_respectsIso innerFibrations (down X) p).2 h

/-- **`LM^⊗` is an ∞-operad**: the forgetful map `N(LM^⊗) → N(Fin∗)` is an ∞-operad. -/
theorem isInfinityOperad_lmProj : IsInfinityOperad lmProj.{0} := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [lmProj_eq_down_comp]
    exact innerFibrations_down_comp _ (innerFibrations_nerveMap _)
  · intro x g hg hx
    obtain ⟨x⟩ := x
    obtain ⟨X, rfl⟩ := ComposableArrows.mk₀_surjective x
    obtain ⟨g⟩ := g
    obtain ⟨b, c, φ, rfl⟩ := ComposableArrows.mk₁_surjective g
    have hb : b = X.n := congrArg (fun z : finPointedNerve.{0} _⦋0⦌ => z.down.obj 0) hx
    subst hb
    obtain ⟨s, hs⟩ := exists_inert_section φ hg
    let y : LM := ⟨show ℕ from c, fun j => X.col (s j)⟩
    let α : X ⟶ y := ⟨inertLift φ s hs, fun j => LM.IsColoring.singleton X.col (s j)⟩
    refine ⟨ULift.up (ComposableArrows.mk₁ α), congrArg ULift.up (ComposableArrows.ext₀ rfl),
      (lmProj_app_up_mk₁ α).trans rfl, ?_⟩
    exact isCocartesianEdge_down_comp _ _ (isCocartesianEdge_comp_up _ _
      (isCocartesianEdge_nerveMap _ _ (isStrongCocart_lm_of_fibre α s fun _ => rfl)))
  · intro m x e hx he
    obtain ⟨x⟩ := x
    obtain ⟨X, rfl⟩ := ComposableArrows.mk₀_surjective x
    have hX : X.n = m := congrArg (fun z : finPointedNerve.{0} _⦋0⦌ => z.down.obj 0) hx
    subst hX
    have he' : e = fun i => ULift.up (ComposableArrows.mk₁ (lmLeg X i)) := funext fun i => by
      obtain ⟨h1, h2, -⟩ := he i
      obtain ⟨b, c, φ, hφ⟩ := ComposableArrows.mk₁_surjective (e i).down
      have hφ' : e i = ULift.up (ComposableArrows.mk₁ φ) := congrArg ULift.up hφ
      rw [hφ'] at h1 h2 ⊢
      have hb : b = X := congrArg (fun z : lmNerve.{0} _⦋0⦌ => z.down.obj 0) h1
      subst hb
      exact congrArg ULift.up (mk₁_eq_lmLeg _ i φ h2)
    rw [he']
    exact isDiscreteRelativeLimit_down_comp _ _ _
      (isDiscreteRelativeLimit_nerve (LM.toAss ⋙ Ass.toFinPointed) (lmLeg X) (lmRelProd X))
  · intro m c hc
    have hn : ∀ i, ((c i).down.obj 0).n = 1 := fun i =>
      congrArg (fun z : finPointedNerve.{0} _⦋0⦌ => z.down.obj 0) (hc i)
    choose col hcl using fun i => lm_eq_ofColor _ (hn i)
    let X : LM := ⟨m, col⟩
    refine ⟨ULift.up (ComposableArrows.mk₀ X), fun i => ULift.up (ComposableArrows.mk₁ (lmLeg X i)),
      rfl, fun i => ⟨congrArg ULift.up (ComposableArrows.ext₀ rfl),
        congrArg ULift.up (ComposableArrows.ext₀ (hcl i).symm),
        (lmProj_app_up_mk₁ _).trans rfl, isCocartesianEdge_down_comp _ _
          (isCocartesianEdge_comp_up _ _ (isCocartesianEdge_nerveMap _ _
            (isStrongCocart_lm_of_fibre (lmLeg X i) (fun _ => i) fun _ => rfl)))⟩⟩

end HT.Witnesses.AlgebraicTopology.Quasicategory.Algebra.LeftModuleOperad
