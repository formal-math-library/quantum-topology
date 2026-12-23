import Canon.ChainFactorization.ModuleEnvelope
import Canon.Lemmas.InfinityCat.Operators.PointwiseFibre
import Canon.Lemmas.InfinityCat.Segal.PullbackEdges
import Canon.Lemmas.InfinityCat.SegalConservative

/-!
# Powers of a map to pointed finite sets along a family of functors

For `β : O × K ⟶ N(Fin_*)` and `q : V ⟶ N(Fin_*)` the power of `q` along `β` lies over `K`: over `k`
are the maps from `O` to `V` over `x ↦ β (x, k)`, so a map to it over `c` is a map of two variables
over `β (x, c y)` (Lurie, *Higher algebra*, 2.1.3.4 and 2.2.5.3).  Its coCartesian edges are the
pointwise ones.  The cases in use are the smash products with a map `r : O ⟶ N(Fin_*)` on either
side and the second projection.

## Main definitions and results

* `FieldTheoryResults.DefectTriple.powers`, with `powers.proj` and `powers.eval`
* `FieldTheoryResults.DefectTriple.exists_powers_hom`, `FieldTheoryResults.DefectTriple.powers_hom_ext`
* `FieldTheoryResults.DefectTriple.isCoCartesianFibration_powers`
* `FieldTheoryResults.DefectTriple.isCoCartesianEdge_powers_iff`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open InfinityCat ChainFactorization

noncomputable section

namespace FieldTheoryResults.DefectTriple

variable {O L V K : SSet.{u}} (q : V ⟶ NFin.{u}) (β : O ⊗ K ⟶ NFin.{u})

/-- The power of `q` along `β`. -/
def powers : SSet.{u} :=
  pullback ((ihom O).map q) (MonoidalClosed.curry β)

/-- Its map to `K`. -/
def powers.proj : powers q β ⟶ K :=
  pullback.snd _ _

/-- Its simplices as diagrams on `O`. -/
def powers.toDiagram : powers q β ⟶ (ihom O).obj V :=
  pullback.fst _ _

/-- The value of a simplex of the power at a simplex of `O`. -/
def powers.eval : O ⊗ powers q β ⟶ V :=
  MonoidalClosed.uncurry (powers.toDiagram q β)

/-- The square which defines the power. -/
theorem isPullback_powers :
    IsPullback (powers.toDiagram q β) (powers.proj q β) ((ihom O).map q) (MonoidalClosed.curry β) :=
  IsPullback.of_hasPullback _ _

/-- A smash product with a map is the one with the identity after it. -/
theorem whiskerLeft_smashProj (r : O ⟶ NFin.{u}) (c : L ⟶ NFin.{u}) :
    O ◁ c ≫ smashProj r (𝟙 NFin.{u}) = smashProj r c := by
  rw [smashProj, smashProj, ← Category.assoc, ← id_tensorHom, tensorHom_comp_tensorHom,
    Category.id_comp, Category.comp_id]

/-- The smash product with a map on the right, read with the parameters first. -/
theorem whiskerLeft_braiding_smashProj (r : O ⟶ NFin.{u}) (c : L ⟶ NFin.{u}) :
    O ◁ c ≫ (β_ O NFin.{u}).hom ≫ smashProj (𝟙 NFin.{u}) r = (β_ O L).hom ≫ smashProj c r := by
  rw [BraidedCategory.braiding_naturality_right_assoc, smashProj, smashProj, ← Category.assoc
    (c ▷ O), ← tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id]

/-- The values of the power lie over the smash product. -/
theorem powers.eval_comp : powers.eval q β ≫ q = O ◁ powers.proj q β ≫ β := by
  rw [powers.eval, ← MonoidalClosed.uncurry_natural_right, (isPullback_powers q β).w,
    MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry]

/-- A map to the power over `c` is a map of two variables over `β (x, c y)`. -/
theorem exists_powers_hom (c : L ⟶ K) (F : O ⊗ L ⟶ V) (h : F ≫ q = O ◁ c ≫ β) :
    ∃ l : L ⟶ powers q β, l ≫ powers.proj q β = c ∧ O ◁ l ≫ powers.eval q β = F := by
  have hw : MonoidalClosed.curry F ≫ (ihom O).map q = c ≫ MonoidalClosed.curry β := by
    rw [← MonoidalClosed.curry_natural_right, h, ← MonoidalClosed.curry_natural_left]
  refine ⟨(isPullback_powers q β).lift _ _ hw, (isPullback_powers q β).lift_snd _ _ _, ?_⟩
  rw [powers.eval, ← MonoidalClosed.uncurry_natural_left,
    (isPullback_powers q β).lift_fst _ _ hw, MonoidalClosed.uncurry_curry]

variable {q β} in
/-- Maps to the power are determined by their values and their projections. -/
theorem powers_hom_ext {l l' : L ⟶ powers q β} (h₁ : l ≫ powers.proj q β = l' ≫ powers.proj q β)
    (h₂ : O ◁ l ≫ powers.eval q β = O ◁ l' ≫ powers.eval q β) : l = l' := by
  refine (isPullback_powers q β).hom_ext (MonoidalClosed.uncurry_injective ?_) h₁
  rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_natural_left]
  exact h₂

instance quasicategory_nFin : Quasicategory NFin.{u} :=
  inferInstanceAs (Quasicategory (nerve FinPtd.{u}))

variable {q β}

/-- The power of a coCartesian fibration is one. -/
theorem isCoCartesianFibration_powers (hq : IsCoCartesianFibration q) :
    IsCoCartesianFibration (powers.proj q β) :=
  (hq.ihom_map O).of_isPullback (isPullback_powers q β)

/-- An edge of the power with coCartesian values is coCartesian. -/
theorem isCoCartesianEdge_powers (hq : IsCoCartesianFibration q) {e : (powers q β) _⦋1⦌}
    (he : ∀ o : O _⦋0⦌, IsCoCartesianEdge q ((powers.eval q β).app _ (O.σ 0 o, e))) :
    IsCoCartesianEdge (powers.proj q β) e :=
  have := hq.1
  (isCoCartesianEdge_ihom_map inferInstance ((powers.toDiagram q β).app _ e) fun o => by
    have h := he o
    rw [powers.eval, MonoidalClosed.uncurry_eq] at h
    exact h).of_isPullback (isPullback_powers q β)

/-- An edge out of the projection of a vertex has a lift with coCartesian values. -/
theorem exists_powers_lift (hq : IsCoCartesianFibration q) (x : (powers q β) _⦋0⦌)
    (f : K _⦋1⦌) (hf : K.δ 1 f = (powers.proj q β).app _ x) :
    ∃ e : (powers q β) _⦋1⦌, (powers q β).δ 1 e = x ∧ (powers.proj q β).app _ e = f ∧
      ∀ o : O _⦋0⦌, IsCoCartesianEdge q ((powers.eval q β).app _ (O.σ 0 o, e)) := by
  have hsq := isPullback_powers q β
  obtain ⟨e, he₁, he₂, he₃⟩ := hq.exists_ihom_lift O ((powers.toDiagram q β).app _ x)
    ((MonoidalClosed.curry β).app _ f)
    (by rw [← δ_naturality_apply, hf]; exact (congrArg (fun φ => φ.app _ x) hsq.w).symm)
  obtain ⟨e', hfst, hsnd⟩ := exists_app_of_isPullback hsq e f he₂
  refine ⟨e', app_ext_of_isPullback hsq ?_ ?_, hsnd, fun o => ?_⟩
  · exact (δ_naturality_apply _ 1 e').trans ((congrArg _ hfst).trans he₁)
  · exact (δ_naturality_apply _ 1 e').trans ((congrArg _ hsnd).trans hf)
  · rw [powers.eval, MonoidalClosed.uncurry_eq]
    exact cast (congrArg (fun z => IsCoCartesianEdge q (((ihom.ev O).app V).app _ (O.σ 0 o, z)))
      hfst.symm) (he₃ o)

/-- **The coCartesian edges of the power are the pointwise ones.** -/
theorem isCoCartesianEdge_powers_iff [Quasicategory K] (hq : IsCoCartesianFibration q)
    (e : (powers q β) _⦋1⦌) :
    IsCoCartesianEdge (powers.proj q β) e ↔
      ∀ o : O _⦋0⦌, IsCoCartesianEdge q ((powers.eval q β).app _ (O.σ 0 o, e)) := by
  refine ⟨fun he o => ?_, isCoCartesianEdge_powers hq⟩
  let p := powers.proj q β
  have := hq.1
  have := (isCoCartesianFibration_powers (β := β) hq).1
  obtain ⟨h, hh₁, hh₂, hh₃⟩ := exists_powers_lift hq _ (p.app _ e) (δ_naturality_apply p 1 e).symm
  have hhc := isCoCartesianEdge_powers hq hh₃
  obtain ⟨σ, hσ₂, hσ₁, hσ⟩ := hhc.exists_two_simplex e hh₁.symm
    (K.σ 1 (p.app _ e))
    ((δ_comp_σ_succ_apply (i := 1) _).trans hh₂.symm) (δ_comp_σ_self_apply (i := 1) _)
  have hr : IsCoCartesianEdge p ((powers q β).δ 0 σ) :=
    IsCoCartesianEdge.second_of_triangle inferInstance σ (hσ₂ ▸ hhc) (hσ₁ ▸ he)
  obtain ⟨I⟩ := hr.invStruct_of_degenerate (s := K.δ 0 (p.app _ e))
    ((δ_naturality_apply p 0 σ).trans ((congrArg (K.δ 0) hσ).trans
      (δ_comp_σ_of_le_apply (n := 0) (i := 0) (j := 0) le_rfl _)))
  let c : powers q β ⟶ V := lift (SSet.const o) (𝟙 _) ≫ powers.eval q β
  have hc : ∀ w, c.app _ w = (powers.eval q β).app _ (O.σ 0 o, w) := fun w =>
    congrArg (fun z => (powers.eval q β).app _ (z, w)) (const_app_one o w)
  rw [← hc, ← hσ₁, δ_naturality_apply]
  refine IsCoCartesianEdge.long_of_triangle hq.1 _ ?_ ?_
  · rw [← δ_naturality_apply, hσ₂, hc]
    exact hh₃ o
  · rw [← δ_naturality_apply]
    intro n σ₀ τ w hd
    exact SSet.JoyalHorn.exists_lift_horn_zero_of_isEquivalenceEdge σ₀ τ w (hornInitialEdge n)
      rfl rfl ⟨(I.map c).ofEq hd.symm⟩

end FieldTheoryResults.DefectTriple

end
