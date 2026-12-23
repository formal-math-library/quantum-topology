/-
A criterion for the strong part of a Γ-object of composite algebras.
-/
import Canon.Lemmas.ComparisonTheorems.TCPresentation.StrongArrows.Part

/-!
# The strong part in terms of endomorphisms of multi-indices

A simplex is constant in the last directions if an idempotent endomorphism of its multi-index fixes
it, and the values at the vertices are restrictions along such endomorphisms too.

## Main results

* `ComparisonTheorems.TCPresentation.mem_constantPart_iff`
* `ComparisonTheorems.TCPresentation.strongPart.mem_level_iff`
-/

universe u

open CategoryTheory SSet Simplicial Opposite HigherCat

namespace ComparisonTheorems.TCPresentation

variable {m n : ℕ} {Y : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1 + m)} {k : SegalGamma}
  {K : Fin (n + 1 + m) → SimplexCategory} {Δ : SimplexCategoryᵒᵖ}

/-- The endomorphism of a multi-index that is constant in its last `m` entries. -/
def constantEnd (K : Fin (n + 1 + m) → SimplexCategory) : K ⟶ K :=
  Fin.addCases (motive := fun i => K i ⟶ K i) (fun _ => 𝟙 _) fun _ => SimplexCategory.const _ _ 0

/-- The endomorphism of a multi-index that is constant at a vertex in the entry before the last
`m` ones. -/
def vertexEnd (K : Fin (n + 1 + m) → SimplexCategory)
    (v : ⦋0⦌ ⟶ K (Fin.castAdd m (Fin.last n))) : K ⟶ K :=
  Function.update (fun i => 𝟙 (K i)) (Fin.castAdd m (Fin.last n)) (SimplexCategory.const _ ⦋0⦌ 0 ≫ v)

/-- An endomorphism of a multi-index that is constant in some entries and the identity in the
others factors through a multi-index with zeros in these entries. -/
theorem exists_factor_of_const {d : ℕ} {K : Fin d → SimplexCategory} (S : Fin d → Prop) (e : K ⟶ K)
    (h : ∀ i, S i ∧ (∃ w : ⦋0⦌ ⟶ K i, e i = SimplexCategory.const _ ⦋0⦌ 0 ≫ w) ∨
      ¬ S i ∧ e i = 𝟙 (K i)) :
    ∃ (K' : Fin d → SimplexCategory) (g : K ⟶ K') (s : K' ⟶ K),
      (∀ i, S i → K' i = ⦋0⦌) ∧ g ≫ s = e := by
  have h' (i) : ∃ (a : SimplexCategory) (g : K i ⟶ a) (s : a ⟶ K i), (S i → a = ⦋0⦌) ∧
      g ≫ s = e i := by
    obtain ⟨-, w, hw⟩ | ⟨hS, hi⟩ := h i
    · exact ⟨_, _, w, fun _ => rfl, hw.symm⟩
    · exact ⟨_, 𝟙 _, 𝟙 _, fun h => absurd h hS, (Category.comp_id _).trans hi.symm⟩
  choose a g s ha hs using h'
  exact ⟨a, g, s, ha, funext hs⟩

/-- A simplex is constant in the last `m` directions if its restriction along the constant
endomorphism is the simplex itself. -/
theorem mem_constantPart_iff {x : ((Y.obj k).obj (op K)).obj Δ} :
    x ∈ (constantPart Y k K).obj Δ ↔ ((Y.obj k).map (constantEnd K).op).app Δ x = x := by
  constructor
  · rintro ⟨K', g, z, h, rfl⟩
    have e : constantEnd K ≫ g = g := funext fun i => by
      induction i using Fin.addCases with
      | left i =>
        have e : constantEnd K (Fin.castAdd m i) = 𝟙 _ :=
          Fin.addCases_left (motive := fun i => K i ⟶ K i) i
        exact (congrArg (· ≫ _) e).trans (Category.id_comp _)
      | right i =>
        have h' : K' (Fin.natAdd (n + 1) i) = ⦋0⦌ := congrFun h i
        have : Subsingleton (K (Fin.natAdd (n + 1) i) ⟶ K' (Fin.natAdd (n + 1) i)) := by
          rw [h']
          exact ⟨SimplexCategory.isTerminalZero.hom_ext⟩
        exact Subsingleton.elim _ _
    refine (congrArg (fun α => α.app Δ z) ((Y.obj k).map_comp g.op (constantEnd K).op)).symm.trans ?_
    exact congrArg (fun f : K ⟶ K' => ((Y.obj k).map f.op).app Δ z) e
  · intro h
    obtain ⟨K', g, s, hK', e⟩ := exists_factor_of_const (fun i => ∃ j, i = Fin.natAdd (n + 1) j)
      (constantEnd K) fun i => by
        induction i using Fin.addCases with
        | left i =>
          exact Or.inr ⟨fun ⟨j, h⟩ => by simp [Fin.ext_iff] at h; omega,
            Fin.addCases_left (motive := fun i => K i ⟶ K i) i⟩
        | right i =>
          refine Or.inl ⟨⟨i, rfl⟩, SimplexCategory.const _ _ 0,
            (Fin.addCases_right (motive := fun i => K i ⟶ K i) i).trans ?_⟩
          rfl
    refine ⟨K', g, ((Y.obj k).map s.op).app Δ x, funext fun i => hK' _ ⟨i, rfl⟩, ?_⟩
    refine (congrArg (fun α => α.app Δ x) ((Y.obj k).map_comp s.op g.op)).symm.trans (Eq.trans ?_ h)
    exact congrArg (fun f : K ⟶ K => ((Y.obj k).map f.op).app Δ x) e

/-- Restrictions of constant simplices are constant. -/
theorem map_mem_constantPart {K' : Fin (n + 1 + m) → SimplexCategory} (g : K ⟶ K')
    {x : ((Y.obj k).obj (op K')).obj Δ} (hx : x ∈ (constantPart Y k K').obj Δ) :
    ((Y.obj k).map g.op).app Δ x ∈ (constantPart Y k K).obj Δ := by
  obtain ⟨K'', h, z, h₀, rfl⟩ := hx
  exact ⟨K'', g ≫ h, z, h₀, congrArg (fun α => α.app Δ z) ((Y.obj k).map_comp h.op g.op)⟩

/-- A simplex belongs to the strong part if its restrictions to all vertices of the direction before
the last `m` ones are constant in these. -/
theorem strongPart.mem_level_iff {y : ((Y.obj k).obj (op K)).obj Δ} :
    y ∈ (strongPart.level Y k (op K)).obj Δ ↔
      ∀ v, ((Y.obj k).map (vertexEnd K v).op).app Δ y ∈ (constantPart Y k K).obj Δ := by
  refine ⟨fun h v => ?_, fun h K' g hK' => ?_⟩
  · obtain ⟨K', g, s, hK', e⟩ := exists_factor_of_const (fun i => i = Fin.castAdd m (Fin.last n))
      (vertexEnd K v) fun i => by
        by_cases hi : i = Fin.castAdd m (Fin.last n)
        · subst hi
          exact Or.inl ⟨rfl, v, Function.update_self _ _ _⟩
        · exact Or.inr ⟨hi, Function.update_of_ne hi _ _⟩
    refine Set.mem_of_eq_of_mem ?_ (map_mem_constantPart g (h K' s (hK' _ rfl)))
    refine Eq.trans ?_ (congrArg (fun α => α.app Δ y) ((Y.obj k).map_comp s.op g.op))
    exact congrArg (fun f : K ⟶ K => ((Y.obj k).map f.op).app Δ y) e.symm
  · let v : ⦋0⦌ ⟶ K (Fin.castAdd m (Fin.last n)) := eqToHom hK'.symm ≫ g (Fin.castAdd m (Fin.last n))
    have e : g ≫ vertexEnd K v = g := funext fun i => by
      by_cases hi : i = Fin.castAdd m (Fin.last n)
      · subst hi
        have e₀ : vertexEnd K v (Fin.castAdd m (Fin.last n)) = SimplexCategory.const _ ⦋0⦌ 0 ≫ v :=
          Function.update_self _ _ _
        refine (congrArg (g _ ≫ ·) e₀).trans (Eq.trans ?_ (Category.id_comp (g _)))
        refine (Category.assoc _ _ _).symm.trans ((Category.assoc _ _ _).symm.trans
          (congrArg (· ≫ g _) ?_))
        have h₀ : K' (Fin.castAdd m (Fin.last n)) = ⦋0⦌ := hK'
        have : Subsingleton (K' (Fin.castAdd m (Fin.last n)) ⟶ K' (Fin.castAdd m (Fin.last n))) := by
          rw [h₀]
          exact ⟨SimplexCategory.isTerminalZero.hom_ext⟩
        exact Subsingleton.elim _ _
      · have e₀ : vertexEnd K v i = 𝟙 (K i) := Function.update_of_ne hi _ _
        exact (congrArg (g i ≫ ·) e₀).trans (Category.comp_id _)
    refine Set.mem_of_eq_of_mem ?_ (map_mem_constantPart g (h v))
    refine Eq.trans ?_ (congrArg (fun α => α.app Δ y) ((Y.obj k).map_comp (vertexEnd K v).op g.op))
    exact congrArg (fun f : K' ⟶ K => ((Y.obj k).map f.op).app Δ y) e.symm

/-- The inclusion of the zero multi-index at the first vertices. -/
def zeroVertex {m : ℕ} (l : Fin m → SimplexCategory) : zeroIndex m ⟶ l :=
  fun _ => SimplexCategory.const _ _ 0

/-- The constant endomorphism is the identity in the first entries. -/
theorem take_constantEnd : (takeFunctor (n + 1) m).map (constantEnd K) = 𝟙 _ :=
  funext fun i => by
    have e : constantEnd K (Fin.castAdd m i) = 𝟙 _ :=
      Fin.addCases_left (motive := fun i => K i ⟶ K i) i
    exact e

/-- The constant endomorphism factors through zero in the last entries. -/
theorem drop_constantEnd : (dropFunctor (n + 1) m).map (constantEnd K) =
    toZero _ ≫ zeroVertex _ :=
  funext fun i => by
    have e : constantEnd K (Fin.natAdd (n + 1) i) = SimplexCategory.const _ _ 0 :=
      Fin.addCases_right (motive := fun i => K i ⟶ K i) i
    exact e

/-- The endomorphism at a vertex is the identity in the first entries. -/
theorem init_take_vertexEnd (v : ⦋0⦌ ⟶ K (Fin.castAdd m (Fin.last n))) :
    (initFunctor n).map ((takeFunctor (n + 1) m).map (vertexEnd K v)) = 𝟙 _ :=
  funext fun i => by
    have e : vertexEnd K v (Fin.castAdd m i.castSucc) = 𝟙 _ := Function.update_of_ne
      (fun h => (Fin.castSucc_lt_last i).ne (Fin.castAdd_injective _ _ h)) _ _
    exact e

/-- The endomorphism at a vertex is the identity in the last entries. -/
theorem drop_vertexEnd (v : ⦋0⦌ ⟶ K (Fin.castAdd m (Fin.last n))) :
    (dropFunctor (n + 1) m).map (vertexEnd K v) = 𝟙 _ :=
  funext fun i => by
    have e : vertexEnd K v (Fin.natAdd (n + 1) i) = 𝟙 _ := Function.update_of_ne
      (fun h => by simp [Fin.ext_iff] at h; omega) _ _
    exact e

/-- The endomorphism at a vertex is constant in the entry between these. -/
theorem take_vertexEnd_last (v : ⦋0⦌ ⟶ K (Fin.castAdd m (Fin.last n))) :
    (takeFunctor (n + 1) m).map (vertexEnd K v) (Fin.last n) =
      SimplexCategory.const _ ⦋0⦌ 0 ≫ v := by
  have e : vertexEnd K v (Fin.castAdd m (Fin.last n)) = SimplexCategory.const _ ⦋0⦌ 0 ≫ v :=
    Function.update_self _ _ _
  exact e

end ComparisonTheorems.TCPresentation
