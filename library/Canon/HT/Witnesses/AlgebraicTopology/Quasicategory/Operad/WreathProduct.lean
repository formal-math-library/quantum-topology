import Canon.AlgebraicTopology.Quasicategory.Operad.WreathProduct
import Mathlib.AlgebraicTopology.SimplicialSet.NerveAdjunction
import Mathlib.AlgebraicTopology.SimplicialSet.Coskeletal

open CategoryTheory Limits Simplicial SSet Opposite

noncomputable section

namespace HT.Witnesses.AlgebraicTopology.Quasicategory.Operad.WreathProduct

/-- A based map `⟨a⟩ → ⟨b⟩` as a partial map `ℕ → Option ℕ` (undefined off `{0, …, a - 1}`). -/
def code {A B : FinPointed} (f : A ⟶ B) (k : ℕ) : Option ℕ :=
  if h : k < (show ℕ from A) then (f.hom.toFun (some ⟨k, h⟩)).map Fin.val else none

theorem code_comp {A B C : FinPointed} (f : A ⟶ B) (g : B ⟶ C) :
    code (f ≫ g) = fun k => (code f k).bind (code g) := by
  funext k
  unfold code
  split_ifs with h
  · change (g.hom.toFun (f.hom.toFun _)).map _ = _
    rcases f.hom.toFun (some ⟨k, h⟩) with _ | j
    · simpa using g.hom.map_point
    · simp [j.isLt]
  · rfl

theorem code_lt {A B : FinPointed} (f : A ⟶ B) {k b : ℕ} (h : code f k = some b) :
    b < (show ℕ from B) := by
  unfold code at h
  split_ifs at h
  obtain ⟨c, -, rfl⟩ := Option.map_eq_some_iff.1 h
  exact c.isLt

theorem code_id (A : FinPointed) (k : ℕ) (h : k < (show ℕ from A)) : code (𝟙 A) k = some k := by
  simp [code, h]

theorem eq_of_code {z z' : ComposableArrows FinPointed 1} (h₀ : z.obj 0 = z'.obj 0)
    (h₁ : z.obj 1 = z'.obj 1) (hc : code z.hom = code z'.hom) : z = z' := by
  obtain ⟨a, b, f, rfl⟩ := ComposableArrows.mk₁_surjective z
  obtain ⟨a', b', f', rfl⟩ := ComposableArrows.mk₁_surjective z'
  change a = a' at h₀
  change b = b' at h₁
  subst h₀ h₁
  congr 1
  apply InducedCategory.hom_ext
  apply Pointed.Hom.ext
  funext x
  rcases x with _ | ⟨k, hk⟩
  · exact f.hom.map_point.trans f'.hom.map_point.symm
  · have := congrFun hc k
    change (if h : k < a then _ else none) = (if h : k < a then _ else none) at this
    rw [dif_pos hk, dif_pos hk] at this
    exact Option.map_injective Fin.val_injective this

theorem code_δ₁ (y : ComposableArrows FinPointed 2) :
    code ((nerve FinPointed).δ 1 y).hom =
      fun k => (code ((nerve FinPointed).δ 2 y).hom k).bind
        (code ((nerve FinPointed).δ 0 y).hom) := by
  change code (y.map' 0 2) = fun k => (code (y.map' 0 1) k).bind (code (y.map' 1 2))
  rw [y.map'_comp 0 1 2, code_comp]

variable {D : SSet.{0}} (pD : D ⟶ finPointedNerve.{0})

/-- `Φ` of the `p_D`-image of an edge `g` of `(D^⊗)^⊔`, as a based map. -/
abbrev phi (g : (coproductOperad D) _⦋1⦌) :
    FinPointed.of (∑ i, coproductOperad.colourCard pD g 0 i) ⟶
      FinPointed.of (∑ j, coproductOperad.colourCard pD g 1 j) :=
  FinPointed.ofPartial (coproductOperad.edgeSumMap pD g)

theorem code_phi (g : (coproductOperad D) _⦋1⦌)
    (p : Σ i, Fin (coproductOperad.colourCard pD g 0 i)) :
    code (phi pD g) (finSigmaFinEquiv p : ℕ) =
      (coproductOperad.edgeSumMap pD g (finSigmaFinEquiv p)).map Fin.val := by
  unfold code
  rw [dif_pos (finSigmaFinEquiv p).isLt]
  rfl

theorem code_phi_ge (g : (coproductOperad D) _⦋1⦌) (k : ℕ)
    (hk : ¬ k < ∑ i, coproductOperad.colourCard pD g 0 i) : code (phi pD g) k = none := by
  unfold code
  rw [dif_neg hk]

theorem edgeSumMap_none (g : (coproductOperad D) _⦋1⦌)
    (i : Fin ((RelativeSections.Simplex.base g).down.obj 0))
    (a : Fin (coproductOperad.colourCard pD g 0 i))
    (h : (RelativeSections.Simplex.base g).down.hom.hom.toFun (some i) = none) :
    coproductOperad.edgeSumMap pD g (finSigmaFinEquiv ⟨i, a⟩) = none := by
  unfold coproductOperad.edgeSumMap
  have hq : finSigmaFinEquiv.symm (finSigmaFinEquiv (⟨i, a⟩ :
      Σ i, Fin (coproductOperad.colourCard pD g 0 i))) = ⟨i, a⟩ :=
    Equiv.symm_apply_apply _ _
  dsimp only
  generalize finSigmaFinEquiv.symm (finSigmaFinEquiv ⟨i, a⟩) = q at hq ⊢
  subst hq
  dsimp only
  split
  · rfl
  · rename_i j hj
    rw [h] at hj
    cases hj

theorem edgeSumMap_some (g : (coproductOperad D) _⦋1⦌)
    (i : Fin ((RelativeSections.Simplex.base g).down.obj 0))
    (a : Fin (coproductOperad.colourCard pD g 0 i))
    (j : Fin ((RelativeSections.Simplex.base g).down.obj 1))
    (h : (RelativeSections.Simplex.base g).down.hom.hom.toFun (some i) = some j) (e : D _⦋1⦌)
    (he : RelativeSections.Simplex.sec g ⦋1⦌ (𝟙 _) (ULift.up (ComposableArrows.mk₁
      (⟨(RelativeSections.Simplex.base g).down.hom, h⟩ :
        (⟨(RelativeSections.Simplex.base g).down.left, i⟩ : FinPointed.Marked) ⟶
          ⟨(RelativeSections.Simplex.base g).down.right, j⟩))) = some e) :
    (coproductOperad.edgeSumMap pD g (finSigmaFinEquiv ⟨i, a⟩)).map Fin.val =
      (code (pD.app _ e).down.hom a).bind fun b =>
        if hb : b < coproductOperad.colourCard pD g 1 j then
          some (finSigmaFinEquiv ⟨j, ⟨b, hb⟩⟩ : ℕ) else none := by
  unfold coproductOperad.edgeSumMap
  have hq : finSigmaFinEquiv.symm (finSigmaFinEquiv (⟨i, a⟩ :
      Σ i, Fin (coproductOperad.colourCard pD g 0 i))) = ⟨i, a⟩ :=
    Equiv.symm_apply_apply _ _
  dsimp only
  generalize finSigmaFinEquiv.symm (finSigmaFinEquiv ⟨i, a⟩) = q at hq ⊢
  subst hq
  dsimp only
  split
  · rename_i hj
    rw [h] at hj
    cases hj
  · rename_i j' hj
    obtain rfl : j' = j := Option.some_injective _ (hj.symm.trans h)
    rw [he]
    simp only [Option.bind_some]
    unfold code
    split_ifs with ha
    · rcases (pD.app _ e).down.hom.hom.toFun (some ⟨a, ha⟩) with _ | b
      · rfl
      · simp only [Option.bind_some, Option.map_some]
        split_ifs <;> rfl
    · rw [(pD.app _ e).down.hom.hom.map_point]
      rfl

theorem exists_sec {n : ℕ} (σ : (coproductOperad D) _⦋n⦌)
    (x : (uliftFunctor.{0, 0}.obj (nerve FinPointed.Marked)) _⦋n⦌)
    (hx : markedNerveProj.app _ x = RelativeSections.Simplex.base σ) :
    ∃ c, RelativeSections.Simplex.sec σ ⦋n⦌ (𝟙 _) x = some c :=
  Option.isSome_iff_exists.1 ((RelativeSections.Simplex.isSome_sec_iff σ _ _ _).2 (by simp [hx]))

theorem exists_sec_one (g : (coproductOperad D) _⦋1⦌)
    (i : Fin ((RelativeSections.Simplex.base g).down.obj 0))
    (j : Fin ((RelativeSections.Simplex.base g).down.obj 1))
    (h : (RelativeSections.Simplex.base g).down.hom.hom.toFun (some i) = some j) :
    ∃ e, RelativeSections.Simplex.sec g ⦋1⦌ (𝟙 _) (ULift.up (ComposableArrows.mk₁
      (⟨(RelativeSections.Simplex.base g).down.hom, h⟩ :
        (⟨(RelativeSections.Simplex.base g).down.left, i⟩ : FinPointed.Marked) ⟶
          ⟨(RelativeSections.Simplex.base g).down.right, j⟩))) = some e :=
  exists_sec g _ (congrArg ULift.up ((nerveMap_app_mk₁ _ _).trans
    (ComposableArrows.mk₁_hom _)))

/-- The `2`-simplex of `N(Γ∗)` of a thread `i ↦ j ↦ l` through `τ`. -/
abbrev thread (τ : ComposableArrows FinPointed 2) (i : Fin (τ.obj' 0)) (j : Fin (τ.obj' 1))
    (l : Fin (τ.obj' 2)) (hα : (τ.map' 0 1).hom.toFun (some i) = some j)
    (hβ : (τ.map' 1 2).hom.toFun (some j) = some l) :
    (uliftFunctor.{0, 0}.obj (nerve FinPointed.Marked)) _⦋2⦌ :=
  ULift.up (ComposableArrows.mk₂ (⟨_, hα⟩ : (⟨_, i⟩ : FinPointed.Marked) ⟶ ⟨_, j⟩)
    (⟨_, hβ⟩ : (⟨_, j⟩ : FinPointed.Marked) ⟶ ⟨_, l⟩))

/-- The base `⟨k₀⟩ → ⟨k₁⟩ → ⟨k₂⟩` of a `2`-simplex of `(D^⊗)^⊔`. -/
abbrev tau (σ : (coproductOperad D) _⦋2⦌) : ComposableArrows FinPointed 2 :=
  (RelativeSections.Simplex.base σ).down

theorem exists_sec_two (σ : (coproductOperad D) _⦋2⦌)
    (i : Fin ((tau σ).obj' 0))
    (j : Fin ((tau σ).obj' 1))
    (l : Fin ((tau σ).obj' 2))
    (hα : ((tau σ).map' 0 1).hom.toFun (some i) = some j)
    (hβ : ((tau σ).map' 1 2).hom.toFun (some j) = some l) :
    ∃ s, RelativeSections.Simplex.sec σ ⦋2⦌ (𝟙 _)
      (thread (tau σ) i j l hα hβ) = some s :=
  exists_sec σ _ (congrArg ULift.up (ComposableArrows.ext₂ rfl rfl rfl (by simp; rfl)
    (by simp; rfl)))

/-- The `p_D`-image of a `2`-simplex of `D`. -/
abbrev ys (s : D _⦋2⦌) : ComposableArrows FinPointed 2 := (pD.app (op ⦋2⦌) s).down

/-- `Φ` is functorial on `2`-simplices: on the long edge it is the composite of the short ones. -/
theorem code_phi_δ₁ (σ : (coproductOperad D) _⦋2⦌) :
    code (phi pD ((coproductOperad D).δ 1 σ)) = fun k =>
      (code (phi pD ((coproductOperad D).δ 2 σ)) k).bind
        (code (phi pD ((coproductOperad D).δ 0 σ))) := by
  funext k
  by_cases hk : k < ∑ i, coproductOperad.colourCard pD ((coproductOperad D).δ 2 σ) 0 i
  swap
  · rw [code_phi_ge pD ((coproductOperad D).δ 1 σ) k hk, code_phi_ge pD _ k hk]
    rfl
  obtain ⟨⟨i, a⟩, hp⟩ := finSigmaFinEquiv.surjective (⟨k, hk⟩ : Fin _)
  obtain rfl : k = (finSigmaFinEquiv (⟨i, a⟩ : Σ i, Fin
      (coproductOperad.colourCard pD ((coproductOperad D).δ 2 σ) 0 i)) : ℕ) := by rw [hp]
  refine (code_phi pD ((coproductOperad D).δ 1 σ) ⟨i, a⟩).trans ?_
  rw [code_phi pD ((coproductOperad D).δ 2 σ) ⟨i, a⟩]
  have hγ : ((tau σ).map' 0 2).hom.toFun (some i) =
      ((tau σ).map' 1 2).hom.toFun (((tau σ).map' 0 1).hom.toFun (some i)) := by
    rw [(tau σ).map'_comp 0 1 2]
    rfl
  rcases hα : ((tau σ).map' 0 1).hom.toFun (some i) with _ | j
  · rw [hα, ((tau σ).map' 1 2).hom.map_point] at hγ
    rw [edgeSumMap_none pD ((coproductOperad D).δ 1 σ) i a hγ,
      edgeSumMap_none pD ((coproductOperad D).δ 2 σ) i a hα]
    rfl
  rcases hβ : ((tau σ).map' 1 2).hom.toFun (some j) with _ | l
  · rw [hα, hβ] at hγ
    rw [edgeSumMap_none pD ((coproductOperad D).δ 1 σ) i a hγ]
    obtain ⟨e, he⟩ := exists_sec_one ((coproductOperad D).δ 2 σ) i j hα
    rw [edgeSumMap_some pD ((coproductOperad D).δ 2 σ) i a j hα e he]
    rcases code (pD.app _ e).down.hom a with _ | b
    · rfl
    · simp only [Option.bind_some]
      split_ifs with hb
      · simp only [Option.bind_some]
        exact (congrArg (Option.map Fin.val) (edgeSumMap_none pD ((coproductOperad D).δ 0 σ) j
          ⟨b, hb⟩ hβ)).symm.trans (code_phi pD ((coproductOperad D).δ 0 σ) ⟨j, ⟨b, hb⟩⟩).symm
      · rfl
  rw [hα, hβ] at hγ
  obtain ⟨s, hs⟩ := exists_sec_two σ i j l hα hβ
  have e01 : RelativeSections.Simplex.sec ((coproductOperad D).δ 2 σ) ⦋1⦌ (𝟙 _)
      (ULift.up (ComposableArrows.mk₁ (⟨(tau σ).map' 0 1, hα⟩ :
        (⟨_, i⟩ : FinPointed.Marked) ⟶ ⟨_, j⟩))) = some (D.δ 2 s) := by
    have := RelativeSections.Simplex.sec_map σ ⦋2⦌ ⦋1⦌ (SimplexCategory.δ 2) (𝟙 _) _ s hs
    have hx : (uliftFunctor.{0, 0}.obj (nerve FinPointed.Marked)).map (SimplexCategory.δ 2).op
        (thread (tau σ) i j l hα hβ) = ULift.up (ComposableArrows.mk₁
          (⟨(tau σ).map' 0 1, hα⟩ : (⟨_, i⟩ : FinPointed.Marked) ⟶ ⟨_, j⟩)) :=
      congrArg ULift.up (nerve.δ₂_mk₂_eq _ _)
    rw [Category.comp_id, hx] at this
    exact this
  have e12 : RelativeSections.Simplex.sec ((coproductOperad D).δ 0 σ) ⦋1⦌ (𝟙 _)
      (ULift.up (ComposableArrows.mk₁ (⟨(tau σ).map' 1 2, hβ⟩ :
        (⟨_, j⟩ : FinPointed.Marked) ⟶ ⟨_, l⟩))) = some (D.δ 0 s) := by
    have := RelativeSections.Simplex.sec_map σ ⦋2⦌ ⦋1⦌ (SimplexCategory.δ 0) (𝟙 _) _ s hs
    have hx : (uliftFunctor.{0, 0}.obj (nerve FinPointed.Marked)).map (SimplexCategory.δ 0).op
        (thread (tau σ) i j l hα hβ) = ULift.up (ComposableArrows.mk₁
          (⟨(tau σ).map' 1 2, hβ⟩ : (⟨_, j⟩ : FinPointed.Marked) ⟶ ⟨_, l⟩)) :=
      congrArg ULift.up (nerve.δ₀_mk₂_eq _ _)
    rw [Category.comp_id, hx] at this
    exact this
  have e02 : RelativeSections.Simplex.sec ((coproductOperad D).δ 1 σ) ⦋1⦌ (𝟙 _)
      (ULift.up (ComposableArrows.mk₁ (⟨(tau σ).map' 0 2, hγ⟩ :
        (⟨_, i⟩ : FinPointed.Marked) ⟶ ⟨_, l⟩))) = some (D.δ 1 s) := by
    have := RelativeSections.Simplex.sec_map σ ⦋2⦌ ⦋1⦌ (SimplexCategory.δ 1) (𝟙 _) _ s hs
    have hx : (uliftFunctor.{0, 0}.obj (nerve FinPointed.Marked)).map (SimplexCategory.δ 1).op
        (thread (tau σ) i j l hα hβ) = ULift.up (ComposableArrows.mk₁
          (⟨(tau σ).map' 0 2, hγ⟩ : (⟨_, i⟩ : FinPointed.Marked) ⟶ ⟨_, l⟩)) :=
      congrArg ULift.up ((nerve.δ₁_mk₂_eq _ _).trans (congrArg ComposableArrows.mk₁
        (Subtype.ext ((tau σ).map'_comp 0 1 2).symm)))
    rw [Category.comp_id, hx] at this
    exact this
  have hc1 : coproductOperad.colourCard pD ((coproductOperad D).δ 2 σ) 1 j =
      (ys pD s).obj' 1 := by
    have := RelativeSections.Simplex.sec_map σ ⦋2⦌ ⦋0⦌ (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1) (𝟙 _)
      _ s hs
    have hx : (uliftFunctor.{0, 0}.obj (nerve FinPointed.Marked)).map
        (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1).op (thread (tau σ) i j l hα hβ) =
          ULift.up (ComposableArrows.mk₀ (⟨_, j⟩ : FinPointed.Marked)) :=
      congrArg ULift.up (ComposableArrows.ext₀ rfl)
    rw [Category.comp_id, hx] at this
    unfold coproductOperad.colourCard
    erw [this]
    dsimp only [Option.elim]
    rw [NatTrans.naturality_apply]
    rfl
  rw [edgeSumMap_some pD ((coproductOperad D).δ 1 σ) i a l hγ (D.δ 1 s) e02,
    edgeSumMap_some pD ((coproductOperad D).δ 2 σ) i a j hα (D.δ 2 s) e01]
  have h1 : code (pD.app _ (D.δ 1 s)).down.hom a =
      (code (pD.app _ (D.δ 2 s)).down.hom a).bind (code (pD.app _ (D.δ 0 s)).down.hom) := by
    rw [δ_naturality_apply pD 1 s, δ_naturality_apply pD 2 s, δ_naturality_apply pD 0 s]
    exact congrFun (code_δ₁ (ys pD s)) a
  rw [h1]
  rcases hb : code (pD.app _ (D.δ 2 s)).down.hom a with _ | b
  · rfl
  have hb' : b < coproductOperad.colourCard pD ((coproductOperad D).δ 2 σ) 1 j := by
    have h2 := hb
    rw [δ_naturality_apply pD 2 s] at h2
    rw [hc1]
    exact code_lt _ h2
  simp only [Option.bind_some, hb', dite_true]
  refine Eq.trans ?_ (code_phi pD ((coproductOperad D).δ 0 σ) ⟨j, ⟨b, hb'⟩⟩).symm
  rw [edgeSumMap_some pD ((coproductOperad D).δ 0 σ) j ⟨b, hb'⟩ l hβ (D.δ 0 s) e12]
  rfl

/-- `Φ` sends degenerate edges to identities. -/
theorem code_phi_σ (v : (coproductOperad D) _⦋0⦌) :
    code (phi pD ((coproductOperad D).σ 0 v)) =
      code (𝟙 (FinPointed.of
        (∑ i, coproductOperad.colourCard pD ((coproductOperad D).σ 0 v) 0 i))) := by
  funext k
  by_cases hk : k < ∑ i, coproductOperad.colourCard pD ((coproductOperad D).σ 0 v) 0 i
  swap
  · rw [code_phi_ge pD _ k hk]
    unfold code
    rw [dif_neg hk]
  obtain ⟨⟨i, a⟩, hp⟩ := finSigmaFinEquiv.surjective (⟨k, hk⟩ : Fin _)
  obtain rfl : k = (finSigmaFinEquiv (⟨i, a⟩ : Σ i, Fin
      (coproductOperad.colourCard pD ((coproductOperad D).σ 0 v) 0 i)) : ℕ) := by rw [hp]
  rw [code_phi, code_id _ _ (finSigmaFinEquiv _).isLt]
  have hid : ((RelativeSections.Simplex.base v).down.map (𝟙 0)) = 𝟙 _ :=
    (RelativeSections.Simplex.base v).down.map_id 0
  have hα : (RelativeSections.Simplex.base ((coproductOperad D).σ 0 v)).down.hom.hom.toFun
      (some i) = some i := by
    change ((RelativeSections.Simplex.base v).down.map (𝟙 0)).hom.toFun (some i) = some i
    rw [hid]
    rfl
  obtain ⟨c, hc⟩ := exists_sec v (ULift.up (ComposableArrows.mk₀
    (⟨_, i⟩ : FinPointed.Marked))) (congrArg ULift.up (ComposableArrows.ext₀ rfl))
  have he : RelativeSections.Simplex.sec ((coproductOperad D).σ 0 v) ⦋1⦌ (𝟙 _)
      (ULift.up (ComposableArrows.mk₁ (⟨_, hα⟩ : (⟨_, i⟩ : FinPointed.Marked) ⟶ ⟨_, i⟩))) =
        some (D.σ 0 c) := by
    have := RelativeSections.Simplex.sec_map v ⦋0⦌ ⦋1⦌ (SimplexCategory.σ 0) (𝟙 _) _ c hc
    have hx : (uliftFunctor.{0, 0}.obj (nerve FinPointed.Marked)).map (SimplexCategory.σ 0).op
        (ULift.up (ComposableArrows.mk₀ (⟨_, i⟩ : FinPointed.Marked))) =
          ULift.up (ComposableArrows.mk₁ (⟨_, hα⟩ :
            (⟨_, i⟩ : FinPointed.Marked) ⟶ ⟨_, i⟩)) :=
      congrArg ULift.up ((nerve.σ₀_mk₀_eq _).trans (congrArg ComposableArrows.mk₁
        (Subtype.ext hid.symm)))
    rw [Category.comp_id, hx] at this
    exact this
  have hconst : SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 ≫ SimplexCategory.σ 0 = 𝟙 _ := by
    ext x : 3
    exact Subsingleton.elim (α := Fin 1) _ _
  have hcc : coproductOperad.colourCard pD ((coproductOperad D).σ 0 v) 0 i =
      (pD.app _ c).down.obj' 0 := by
    unfold coproductOperad.colourCard
    change Option.elim (RelativeSections.Simplex.sec v ⦋0⦌
      (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 ≫ SimplexCategory.σ 0) _) 0 _ = _
    rw [hconst]
    erw [hc]
    rfl
  rw [edgeSumMap_some pD _ i a i hα (D.σ 0 c) he, σ_naturality_apply pD 0 c]
  have hid' : ((nerve FinPointed).σ 0 (pD.app _ c).down).hom = 𝟙 _ :=
    (pD.app _ c).down.map_id 0
  have ha : (a : ℕ) < (pD.app _ c).down.obj' 0 := hcc ▸ a.isLt
  have hca : code ((nerve FinPointed).σ 0 (pD.app _ c).down).hom a = some a := by
    rw [hid']
    exact code_id _ _ ha
  change (code ((nerve FinPointed).σ 0 (pD.app _ c).down).hom a).bind _ = _
  have ha1 : (a : ℕ) < coproductOperad.colourCard pD ((coproductOperad D).σ 0 v) 1 i := a.isLt
  rw [hca]
  change (some (a : ℕ)).bind _ = _
  rw [Option.bind_some, dif_pos ha1]
  rfl

/-- `Φ` on the `2`-truncation of `(D^⊗)^⊔`: vertices and edges, functorial on `2`-simplices. -/
def phiTrunc : (truncation 2).obj (coproductOperad D) ⟶ (truncation 2).obj (nerve FinPointed) :=
  Truncated.liftOfStrictSegal
    (fun (v : (coproductOperad D) _⦋0⦌) => ComposableArrows.mk₀
      (FinPointed.of (∑ i, coproductOperad.colourCard pD ((coproductOperad D).σ 0 v) 0 i)))
    (fun (g : (coproductOperad D) _⦋1⦌) => ComposableArrows.mk₁ (phi pD g))
    (fun _ => ComposableArrows.ext₀ rfl)
    (fun _ => ComposableArrows.ext₀ rfl)
    (fun (x : (coproductOperad D) _⦋2⦌) (y : ComposableArrows FinPointed 2) h₂ h₀ => by
      have c₂ := congrArg (fun z : ComposableArrows FinPointed 1 => code z.hom) h₂
      have c₀ := congrArg (fun z : ComposableArrows FinPointed 1 => code z.hom) h₀
      have o₂ := congrArg (fun z : ComposableArrows FinPointed 1 => z.obj 0) h₂
      have o₀ := congrArg (fun z : ComposableArrows FinPointed 1 => z.obj 1) h₀
      refine eq_of_code o₂ o₀ ?_
      refine (code_phi_δ₁ pD x).trans (Eq.trans ?_ (code_δ₁ y).symm)
      exact congrArg₂ (fun (F : ℕ → Option ℕ) (G : ℕ → Option ℕ) k => (F k).bind G) c₂ c₀)
    (fun (v : (coproductOperad D) _⦋0⦌) => eq_of_code rfl rfl (by
      refine (code_phi_σ pD v).trans (Eq.trans ?_ (congrArg
        (fun z : ComposableArrows FinPointed 1 => code z.hom) (nerve.σ₀_mk₀_eq _)).symm)
      rfl))
    ((Nerve.strictSegal FinPointed).truncation 1)

/-- `Φ : (D^⊗)^⊔ → N(Fin∗)`, extended from the `2`-truncation (`N(Fin∗)` is `2`-coskeletal). -/
def phiMap : coproductOperad D ⟶ nerve FinPointed :=
  (nerve FinPointed).liftOfIsRightKanExtension
    (𝟙 ((SimplexCategory.Truncated.inclusion 2).op ⋙ nerve FinPointed)) (coproductOperad D)
    (phiTrunc pD)

open SimplexCategory.Truncated in
theorem phiMap_app_one (g : (coproductOperad D) _⦋1⦌) :
    (phiMap pD).app _ g = ComposableArrows.mk₁ (phi pD g) := by
  have := congrArg (fun φ => φ g) (congrArg ConcreteCategory.hom
    ((nerve FinPointed).liftOfIsRightKanExtension_fac_app
      (𝟙 ((SimplexCategory.Truncated.inclusion 2).op ⋙ nerve FinPointed)) (coproductOperad D)
      (phiTrunc pD) (op ⦋1⦌₂)))
  simp only [NatTrans.id_app] at this
  exact this.trans rfl

/-- `N(Fin∗) ≅ ULift N(Fin∗)`, forward. -/
def upNerve : nerve FinPointed ⟶ finPointedNerve.{0} where
  app _ := TypeCat.ofHom ULift.up

/-- `π : C^⊗ ≀ D^⊗ → (D^⊗)^⊔ →Φ N(Fin∗)` for any `p_C`, `p_D`, with its law on edges. -/
def wreathProjection {C : SSet.{0}} (pC : C ⟶ finPointedNerve.{0}) : WreathProjection pC pD where
  toHom := pullback.snd pC (coproductOperad.proj D) ≫ phiMap pD ≫ upNerve
  app_one _ := congrArg ULift.up (phiMap_app_one pD _)

/-- The projection `π : Comm^⊗ ≀ Comm^⊗ → N(Fin∗)` of the wreath product of the commutative
∞-operad `Comm^⊗ = N(Fin∗)` (structure map `𝟙`) with itself (Lurie, *Higher Algebra*, §2.4.4,
p. 305): an edge `(α, (αᵢ : ⟨lᵢ⟩ → ⟨l''_{α(i)}⟩))` goes to `Φ`, `⟨Σ lᵢ⟩ → ⟨Σ l''ⱼ⟩`. -/
def commWreathComm : WreathProjection (𝟙 finPointedNerve.{0}) (𝟙 finPointedNerve.{0}) :=
  wreathProjection (𝟙 finPointedNerve.{0}) (𝟙 finPointedNerve.{0})

end HT.Witnesses.AlgebraicTopology.Quasicategory.Operad.WreathProduct
