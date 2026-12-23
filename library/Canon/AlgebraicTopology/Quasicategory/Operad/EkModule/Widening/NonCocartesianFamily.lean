import Canon.AlgebraicTopology.Quasicategory.Operad.EkModule

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Simplicial
  Opposite

noncomputable section

namespace EkModuleWideningFibre

open SSet

/-- The vertex `0` of `Δ¹`. -/
abbrev v₀ : (Δ[1] : SSet.{0}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0

/-- The edge `0 → 1` of `Δ¹`. -/
abbrev e₀₁ : (Δ[1] : SSet.{0}) _⦋1⦌ := stdSimplex.edge 1 0 1 (by decide)

/-- The map of the instance: `N(Fin∗) ⟶ N(Fin∗) × Δ¹`, the identity on the first factor and the
vertex `0` on the second. -/
abbrev q₀ : finPointedNerve.{0} ⟶ finPointedNerve.{0} ⊗ Δ[1] :=
  lift (𝟙 _) (const v₀)

/-- The source of `ρ¹ : ⟨2⟩ → ⟨1⟩` in `N(Fin∗)` is `⟨2⟩`. -/
theorem δ_one_finStarEdge_proj :
    finPointedNerve.{0}.δ 1 (finStarEdge (FinPointed.proj 2 0)) = finStarVertex 2 :=
  ULift.ext _ _ (ComposableArrows.ext₀ rfl)

/-- The source of `0 → 1` in `Δ¹` is the vertex `0`, as `q₀` puts it. -/
theorem δ_one_e₀₁ :
    Δ[1].δ 1 e₀₁ = (const v₀ : finPointedNerve.{0} ⟶ Δ[1]).app _ (finStarVertex 2) := by
  ext i : 1
  fin_cases i
  rfl

/-- No edge of `N(Fin∗)` is carried by `q₀` onto the edge `0 → 1` of `Δ¹`: `q₀` is constant
at `0` there. -/
theorem const_v₀_app_ne (f : finPointedNerve.{0} _⦋1⦌) :
    (const v₀ : finPointedNerve.{0} ⟶ Δ[1]).app _ f ≠ e₀₁ := by
  intro hf
  have h0 : ((const v₀ : finPointedNerve.{0} ⟶ Δ[1]).app _ f) 1 = (0 : Fin 2) := rfl
  have h1 : e₀₁ 1 = (1 : Fin 2) := rfl
  have h01 : (0 : Fin 2) = 1 :=
    h0.symm.trans ((congrArg (fun z : (Δ[1] : SSet.{0}) _⦋1⦌ => z 1) hf).trans h1)
  exact absurd h01 (by decide)

/-- The source's standing assumption fails at `q₀`: it is not a coCartesian fibration (written
out: an inner fibration with a coCartesian lift of every edge of the base at every object over
its source). The edge `(ρ¹, 0 → 1)` at the object `⟨2⟩` has no lift at all. -/
theorem q₀_not_cocartesianFibration :
    ¬ (innerFibrations q₀ ∧ ∀ (x : finPointedNerve.{0} _⦋0⦌)
      (g : (finPointedNerve.{0} ⊗ Δ[1] : SSet.{0}) _⦋1⦌),
      (finPointedNerve.{0} ⊗ Δ[1] : SSet.{0}).δ 1 g = q₀.app _ x →
        ∃ f : finPointedNerve.{0} _⦋1⦌, finPointedNerve.{0}.δ 1 f = x ∧ q₀.app _ f = g ∧
          IsCocartesianEdge q₀ f) := by
  rintro ⟨-, h⟩
  obtain ⟨f, -, hf, -⟩ := h (finStarVertex 2) (finStarEdge (FinPointed.proj 2 0), e₀₁)
    (Prod.ext δ_one_finStarEdge_proj δ_one_e₀₁)
  exact const_v₀_app_ne f (congrArg Prod.snd hf)

/-- The fibre of `q₀` over `0` receives all of `N(Fin∗)`. -/
def toFibre : finPointedNerve.{0} ⟶ fiber (q₀ ≫ snd _ _) v₀ :=
  pullback.lift (𝟙 _) (stdSimplex.isTerminalObj₀.from _) (by simp)

/-- The map `fiber (q₀ ≫ snd) 0 ⟶ N(Fin∗)` inside `IsInertInFibre q₀ (𝟙 _) 0`. -/
abbrev fibreMap : fiber (q₀ ≫ snd _ _) v₀ ⟶ finPointedNerve.{0} :=
  pullback.fst _ _ ≫ q₀ ≫ fst _ (Δ[1] : SSet.{0}) ≫ 𝟙 _

/-- `toFibre` is a section of the fibre's map to `N(Fin∗)`. -/
theorem toFibre_fibreMap : toFibre ≫ fibreMap = 𝟙 _ := by
  have h : toFibre ≫ pullback.fst _ _ = 𝟙 _ := pullback.lift_fst _ _ _
  rw [fibreMap, reassoc_of% h, lift_fst_assoc, Category.comp_id]

/-- `toFibre` is also a retraction: the fibre's map to `N(Fin∗)` is an isomorphism. -/
theorem fibreMap_toFibre : fibreMap ≫ toFibre = 𝟙 _ := by
  have h : toFibre ≫ pullback.fst _ _ = 𝟙 _ := pullback.lift_fst _ _ _
  apply pullback.hom_ext
  · rw [Category.assoc, h, Category.comp_id, Category.id_comp, fibreMap, lift_fst_assoc,
      Category.id_comp, Category.comp_id]
  · exact stdSimplex.isTerminalObj₀.hom_ext _ _

/-- The declaration at the instance, for every edge: an edge of `N(Fin∗)` whose map of `Fin∗` is
inert is inert in the fibre of `q₀` over `0`, although `q₀` is no coCartesian family. -/
theorem isInertInFibre_q₀ (e : finPointedNerve.{0} _⦋1⦌) (he : FinPointed.inert e.down.hom) :
    IsInertInFibre q₀ (𝟙 _) v₀ e := by
  have happ : fibreMap.app _ (toFibre.app _ e) = e :=
    congrArg (fun φ => φ.app _ e) toFibre_fibreMap
  refine ⟨toFibre.app _ e, happ, ?_, ?_⟩
  · rw [happ]
    exact he
  · intro n σ τ _ sq
    refine ⟨⟨{ l := τ ≫ toFibre, fac_left := ?_, fac_right := ?_ }⟩⟩
    · rw [← Category.assoc, ← sq.w, Category.assoc, fibreMap_toFibre, Category.comp_id]
    · rw [Category.assoc, toFibre_fibreMap, Category.comp_id]

/-- The declaration at the named instance: the projection `ρ¹ : ⟨2⟩ → ⟨1⟩`, a non-degenerate
edge, is inert in the fibre of `q₀` over `0`. -/
theorem isInertInFibre_q₀_proj :
    IsInertInFibre q₀ (𝟙 _) v₀ (finStarEdge (FinPointed.proj 2 0)) := by
  have hp : ∀ {m n : ℕ} (f : Fin m → Option (Fin n)) (x : Option (Fin m)),
      (FinPointed.ofPartial f).hom.toFun x = x.bind f := fun _ _ => rfl
  have hinert : FinPointed.inert (FinPointed.proj 2 0) := by
    intro j
    obtain rfl : j = 0 := Subsingleton.elim _ _
    refine ⟨some 0, by simp [FinPointed.proj, hp], fun x hx => ?_⟩
    rcases x with _ | k
    · simp [FinPointed.proj, hp] at hx
    · by_cases hk : k = 0
      · rw [hk]
      · simp [FinPointed.proj, hp, hk] at hx
  exact isInertInFibre_q₀ _ hinert

end EkModuleWideningFibre
