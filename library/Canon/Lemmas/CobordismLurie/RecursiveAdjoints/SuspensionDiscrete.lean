import Canon.Lemmas.HigherCat.DiscreteDouble
import Canon.Lemmas.HigherCat.SuspensionSegal

/-!
# The suspension of a fold Segal space with discrete levels

When the levels of an n-fold Segal space are sets, so are the levels of its suspension: the level
`(m, k)` is the sum over the monotone maps from `⦋m⦌` to `⦋1⦌` of the level `k` for the maps that
are not constant and of a point for the constant ones. Each condition in a later direction holds
summand by summand, so the suspension is an (n+1)-fold Segal space: a category with two objects
whose only category of arrows between different objects is the given one.

## Main results

* `CobordismLurie.isNFoldSegal_suspension_comp_discrete`
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace

namespace CobordismLurie

variable {n : ℕ} (W : (Fin n → SimplexCategory)ᵒᵖ ⥤ Type u)

/-- The functor that forgets the first entry of a multi-index. -/
def restFunctor (n : ℕ) : (Fin (n + 1) → SimplexCategory) ⥤ (Fin n → SimplexCategory) :=
  Functor.pi' fun i => Pi.eval (fun _ : Fin (n + 1) => SimplexCategory) i.succ

/-- With discrete levels the operators of the internal degree act as identities on the simplices
of a level of the suspension. -/
theorem mapSimplex_suspension_discrete {K : Fin (n + 1) → SimplexCategory}
    {j j' : SimplexCategoryᵒᵖ} (θ : j ⟶ j') (p : SuspensionSimplex (W ⋙ discrete) K j) :
    (SuspensionSimplex.mapSimplex θ p : SuspensionSimplex (W ⋙ discrete) K j') = p := by
  obtain ⟨⟨c, z⟩, hp⟩ := p
  cases z <;> rfl

/-- A slice of the suspension in a later direction is a Segal space when the slice of the given
space is a strict Segal simplicial set. -/
theorem isSegalSpace_slice_succ_suspension (i : Fin n) (K : Fin (n + 1) → SimplexCategory)
    (hW : SSet.IsStrictSegal ((sliceFunctor i (restIndex K)).op ⋙ W)) :
    IsSegalSpace ((suspension.obj (W ⋙ discrete)).slice i.succ K) := by
  let R := sliceFunctor i.succ K ⋙ restFunctor n
  have hR : R = sliceFunctor i (restIndex K) := Functor.pi_ext _ _ fun j => by
    show (if j.succ = i.succ then 𝟭 SimplexCategory else (Functor.const _).obj (K j.succ)) =
      if j = i then 𝟭 SimplexCategory else (Functor.const _).obj (restIndex K j)
    simp only [Fin.succ_inj]
    rfl
  rw [← hR] at hW
  let S : SimplicialObject SSet.{u} := (suspension.obj (W ⋙ discrete)).slice i.succ K
  let Y : SSet.{u} := S ⋙ (evaluation _ _).obj (op ⦋0⦌)
  have e : Y ⋙ discrete ≅ S := NatIso.ofComponents
    (fun a => NatIso.ofComponents (fun _ => Iso.refl _) fun θ => by
      ext p
      exact (mapSimplex_suspension_discrete W θ p).symm) (fun f => by ext; rfl)
  refine IsSegalSpace.of_iso e ((isSegalSpace_comp_discrete_iff_isStrictSegal Y).2 ?_)
  refine isStrictSegal_of_existsUnique_glue fun m y z h => ?_
  obtain ⟨⟨⟨c⟩, a⟩, hy⟩ := y
  obtain ⟨⟨⟨d⟩, b⟩, hz⟩ := z
  obtain rfl : c = d :=
    (Category.id_comp c).symm.trans ((congrArg (fun p => p.1.1.down) h).trans (Category.id_comp d))
  by_cases hc : IsConstantMap c
  · refine ⟨⟨(⟨c⟩, none), iff_of_true rfl hc⟩,
      ⟨SuspensionSimplex.ext_of_isConstantMap (Category.id_comp c) (hc.comp _),
        SuspensionSimplex.ext_of_isConstantMap (Category.id_comp c) (hc.comp _)⟩, ?_⟩
    rintro ⟨⟨⟨c'⟩, x⟩, hx⟩ ⟨h₁, -⟩
    obtain rfl : c' = c := (Category.id_comp c').symm.trans (congrArg (fun p => p.1.1.down) h₁)
    exact SuspensionSimplex.ext rfl (hx.2 hc)
  · cases a with
    | none => exact absurd (hy.1 rfl) hc
    | some a =>
      cases b with
      | none => exact absurd (hz.1 rfl) hc
      | some b =>
        have hs : ∀ {s t : SimplexCategory} (f : s ⟶ t) (x),
            (if IsConstantMap (((sliceFunctor i.succ K).map f) 0 ≫ c) then none
              else (some x).map (W.map (R.map f).op)) = some (W.map (R.map f).op x) :=
          fun f x => if_neg fun h' => hc (Category.id_comp c ▸ h')
        have hab : W.map (R.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ (Fin.last m))).op a =
            W.map (R.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)).op b :=
          Option.some.inj ((hs _ a).symm.trans ((congrArg (fun p => p.1.2) h).trans (hs _ b)))
        obtain ⟨x, ⟨hx₁, hx₂⟩, hux⟩ := existsUnique_glue_of_strictSegal
          (@SSet.StrictSegal.ofIsStrictSegal _ hW) m 1 a b hab
        refine ⟨⟨(⟨c⟩, some x), iff_of_false (Option.some_ne_none x) hc⟩,
          ⟨SuspensionSimplex.ext (Category.id_comp c) ((hs _ x).trans (congrArg some hx₁)),
            SuspensionSimplex.ext (Category.id_comp c) ((hs _ x).trans (congrArg some hx₂))⟩, ?_⟩
        rintro ⟨⟨⟨c'⟩, x'⟩, hx'⟩ ⟨h₁, h₂⟩
        obtain rfl : c' = c :=
          (Category.id_comp c').symm.trans (congrArg (fun p => p.1.1.down) h₁)
        cases x' with
        | none => exact absurd (hx'.1 rfl) hc
        | some x' =>
          refine SuspensionSimplex.ext rfl (congrArg some (hux x' ⟨?_, ?_⟩))
          · exact Option.some.inj ((hs _ x').symm.trans (congrArg (fun p => p.1.2) h₁))
          · exact Option.some.inj ((hs _ x').symm.trans (congrArg (fun p => p.1.2) h₂))

/-- The suspension of a fold Segal space with discrete levels is a fold Segal space. -/
theorem isNFoldSegal_suspension_comp_discrete (hW : IsNFoldSegal (W ⋙ discrete)) :
    IsNFoldSegal (suspension.obj (W ⋙ discrete)) := by
  obtain ⟨hS, hB⟩ := (isNFoldSegal_comp_discrete_iff W).1 hW
  refine ⟨fun i K => ?_, fun i K l => ?_⟩
  · refine Fin.cases ?_ (fun i => isSegalSpace_slice_succ_suspension W i K (hS i _)) i
    have : SSet.KanComplex ((W ⋙ discrete).obj (op (restIndex K))) := discrete_kanComplex _
    have h := isSegalSpace_suspension_curry_comp_evaluation (W ⋙ discrete) (op (restIndex K))
    rw [curry_comp_evaluation (suspension.obj (W ⋙ discrete)) (restIndex K) ⦋0⦌] at h
    have e : sliceFunctor (0 : Fin (n + 1)) ((consAt n ⦋0⦌).obj (restIndex K)) =
        sliceFunctor 0 K := Functor.pi_ext _ _ fun j => by
      induction j using Fin.cases <;> rfl
    change IsSegalSpace ((sliceFunctor 0 ((consAt n ⦋0⦌).obj (restIndex K))).op ⋙ _) at h
    rw [e] at h
    exact h
  · have : ∀ j, IsIso ((((freezeFunctor i K).op ⋙ suspension.obj (W ⋙ discrete)).map
        (toZero l).op).app j) := fun j => (isIso_iff_bijective _).2 ?_
    · have := NatIso.isIso_of_isIso_app
        (((freezeFunctor i K).op ⋙ suspension.obj (W ⋙ discrete)).map (toZero l).op)
      exact isWeakEquivalence_of_isIso _
    refine Fin.cases ?_ (fun i => ?_) i
    · have hconst : ∀ c : ⦋0⦌ ⟶ ⦋1⦌, IsConstantMap c := fun c => rfl
      exact ⟨fun p q h => SuspensionSimplex.ext_of_isConstantMap
        ((Category.id_comp _).symm.trans ((congrArg (fun p => p.1.1.down) h).trans
          (Category.id_comp _))) (hconst _),
        fun p => ⟨⟨(⟨p.1.1.down⟩, none), iff_of_true rfl (hconst _)⟩,
          SuspensionSimplex.ext_of_isConstantMap (Category.id_comp _) (hconst _)⟩⟩
    · let R := freezeFunctor i.succ K ⋙ restFunctor n
      have hR : R = restFunctor n ⋙ freezeFunctor i (restIndex K) :=
        Functor.pi_ext _ _ fun j => by
          show (if j.succ < i.succ then (Functor.const _).obj (K j.succ)
              else if j.succ = i.succ then (Functor.const _).obj ⦋0⦌
              else Pi.eval (fun _ : Fin (n + 1) => SimplexCategory) j.succ) =
            restFunctor n ⋙ (if j < i then (Functor.const _).obj (restIndex K j)
              else if j = i then (Functor.const _).obj ⦋0⦌
              else Pi.eval (fun _ : Fin n => SimplexCategory) j)
          simp only [Fin.succ_lt_succ_iff, Fin.succ_inj]
          split_ifs <;> rfl
      have hb : Function.Bijective (W.map (R.map (toZero l)).op) := by
        rw [hR]
        have h := hB i (restIndex K) ((restFunctor n).obj l)
        rwa [hom_zeroIndex_ext (toZero ((restFunctor n).obj l)) ((restFunctor n).map (toZero l))]
          at h
      have hs : ∀ (c : K 0 ⟶ ⦋1⦌), ¬ IsConstantMap c → ∀ x,
          (if IsConstantMap (((freezeFunctor i.succ K).map (toZero l)) 0 ≫ c) then none
            else (some x).map (W.map (R.map (toZero l)).op)) =
              some (W.map (R.map (toZero l)).op x) :=
        fun c hc x => if_neg fun h' => hc (Category.id_comp c ▸ h')
      refine ⟨fun p q h => ?_, fun p => ?_⟩
      · obtain ⟨⟨⟨c⟩, x⟩, hp⟩ := p
        obtain ⟨⟨⟨d⟩, y⟩, hq⟩ := q
        obtain rfl : c = d :=
          (Category.id_comp c).symm.trans
            ((congrArg (fun p => p.1.1.down) h).trans (Category.id_comp d))
        refine SuspensionSimplex.ext rfl ?_
        by_cases hc : IsConstantMap c
        · exact (hp.2 hc).trans (hq.2 hc).symm
        · cases x with
          | none => exact absurd (hp.1 rfl) hc
          | some x =>
            cases y with
            | none => exact absurd (hq.1 rfl) hc
            | some y =>
              exact congrArg some (hb.1 (Option.some.inj
                ((hs c hc x).symm.trans ((congrArg (fun p => p.1.2) h).trans (hs c hc y)))))
      · obtain ⟨⟨⟨c⟩, y⟩, hq⟩ := p
        by_cases hc : IsConstantMap c
        · exact ⟨⟨(⟨c⟩, none), iff_of_true rfl hc⟩,
            SuspensionSimplex.ext_of_isConstantMap (Category.id_comp c) (hc.comp _)⟩
        · cases y with
          | none => exact absurd (hq.1 rfl) hc
          | some y =>
            obtain ⟨x, hx⟩ := hb.2 y
            exact ⟨⟨(⟨c⟩, some x), iff_of_false (Option.some_ne_none x) hc⟩,
              SuspensionSimplex.ext (Category.id_comp c) ((hs c hc x).trans (congrArg some hx))⟩

end CobordismLurie
