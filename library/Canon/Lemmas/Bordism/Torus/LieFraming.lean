import Canon.Lemmas.Bordism.Torus.ProductBase
import Canon.Lemmas.Bordism.Torus.ProductCuts

/-!
# Tori with the framing of a Lie group, carried to a point of `X`

On a product of `k` circles times a line the angular speeds and the speed along the line
trivialise the tangent spaces.  Composed with an isomorphism of `ℝᵏ × ℝ` with the fibre over a
point `x`, they give a structure whose map to `X` is constantly `x`: the framing of the torus as a
Lie group, carried to `x`.

## Main results

* `HigherBord.Torus.exists_isClosedOneMorphism_lieTorus`: over every point of `X` the torus with
  this structure is a closed 1-morphism.
-/

noncomputable section

open Bundle Set Function CategoryTheory Simplicial Opposite HigherCat HigherCat.TwoFold
open scoped Manifold ContDiff

namespace HigherBord.Torus

variable {κ : Type}

/-- The angular speeds of a vector at a point of the product of the circles, and its speed along
the line. -/
def lieSpeed (z : LineSpace fun _ : κ => 1) :
    (LineSpace fun _ : κ => 1) →ₗ[ℝ] (κ → ℝ) × ℝ where
  toFun u := (fun i => z.1 i 0 * u.1 i 1 - z.1 i 1 * u.1 i 0, u.2)
  map_add' u w := Prod.ext (funext fun i => by simp; ring) rfl
  map_smul' c u := Prod.ext (funext fun i => by simp; ring) rfl

/-- The vectors with given angular speeds. -/
def lieVector (z : LineSpace fun _ : κ => 1) (w : (κ → ℝ) × ℝ) :
    LineSpace fun _ : κ => 1 :=
  (fun i => ![-(w.1 i * z.1 i 1), w.1 i * z.1 i 0], w.2)

/-- The vectors with given speeds are tangent. -/
theorem lieVector_mem [Fintype κ] {z : LineSpace fun _ : κ => 1}
    (hz : z.1 ∈ sphereProd fun _ : κ => 1) (w : (κ → ℝ) × ℝ) :
    lieVector z w ∈ tangentSpace (sphereProd (fun _ : κ => 1) ×ˢ (univ : Set ℝ)) z := by
  refine (mem_tangentSpace_sphereProd hz).2 fun i => ?_
  rw [Fin.sum_univ_two]
  simp [lieVector]
  ring

/-- The tangent spaces trivialised by the speeds. -/
def lieTriv [Fintype κ] (z : LineSpace fun _ : κ => 1) (hz : z.1 ∈ sphereProd fun _ : κ => 1) :
    tangentSpace (sphereProd (fun _ : κ => 1) ×ˢ (univ : Set ℝ)) z ≃ₗ[ℝ] (κ → ℝ) × ℝ :=
  { (lieSpeed z).comp (Submodule.subtype _) with
    invFun := fun w => ⟨lieVector z w, lieVector_mem hz w⟩
    left_inv := fun u => by
      refine Subtype.ext (Prod.ext (funext fun i => ?_) rfl)
      have h : z.1 i 0 * (u : LineSpace fun _ : κ => 1).1 i 0 +
          z.1 i 1 * (u : LineSpace fun _ : κ => 1).1 i 1 = 0 :=
        (Fin.sum_univ_two _).symm.trans ((mem_tangentSpace_sphereProd hz).1 u.2 i)
      have h1 : z.1 i 0 ^ 2 + z.1 i 1 ^ 2 = 1 := (Fin.sum_univ_two _).symm.trans (hz i)
      funext j
      fin_cases j
      · show -((z.1 i 0 * (u : LineSpace fun _ : κ => 1).1 i 1 -
          z.1 i 1 * (u : LineSpace fun _ : κ => 1).1 i 0) * z.1 i 1) =
            (u : LineSpace fun _ : κ => 1).1 i 0
        linear_combination -(z.1 i 0) * h + (u : LineSpace fun _ : κ => 1).1 i 0 * h1
      · show (z.1 i 0 * (u : LineSpace fun _ : κ => 1).1 i 1 -
          z.1 i 1 * (u : LineSpace fun _ : κ => 1).1 i 0) * z.1 i 0 =
            (u : LineSpace fun _ : κ => 1).1 i 1
        linear_combination -(z.1 i 1) * h + (u : LineSpace fun _ : κ => 1).1 i 1 * h1
    right_inv := fun w => Prod.ext (funext fun i => by
      have h1 : z.1 i 0 ^ 2 + z.1 i 1 ^ 2 = 1 := (Fin.sum_univ_two _).symm.trans (hz i)
      show z.1 i 0 * (w.1 i * z.1 i 0) - z.1 i 1 * -(w.1 i * z.1 i 1) = w.1 i
      linear_combination w.1 i * h1) rfl }

variable {k : ℕ} {X : Type} [TopologicalSpace X] {F : Type} [NormedAddCommGroup F]
  [NormedSpace ℝ F] {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [∀ x, TopologicalSpace (E x)] [FiberBundle F E]
  [VectorBundle ℝ F E]

/-- The product of the circles and the line with the Lie group framing carried to `x` by `L`. -/
def lieSubset (x : X) (L : ((Fin k → ℝ) × ℝ) ≃L[ℝ] E x) :
    StructuredSubset F E (1 + k) (LineSpace fun _ : Fin k => 1) where
  carrier := sphereProd (fun _ : Fin k => 1) ×ˢ univ
  isSubmanifold := by
    have h := isSubmanifold_sphereProd (W := ℝ) (fun _ : Fin k => 1)
    simpa [add_comm] using h
  base _ := x
  continuous_base := continuous_const
  triv v := (lieTriv v.1 v.2.1).trans L.toLinearEquiv
  continuous_triv := by
    refine (FiberBundle.totalSpaceMk_isInducing F E x).continuous.comp (L.continuous.comp ?_)
    have h1 : ∀ (i : Fin k) (j : Fin 2), Continuous fun q :
        {w : (LineSpace fun _ : Fin k => 1) × (LineSpace fun _ : Fin k => 1) //
          w.1 ∈ sphereProd (fun _ : Fin k => 1) ×ˢ univ ∧
            w.2 ∈ tangentSpace (sphereProd (fun _ : Fin k => 1) ×ˢ univ) w.1} =>
        q.1.1.1 i j := fun i j =>
      (continuous_apply j).comp ((continuous_apply i).comp
        (continuous_fst.comp (continuous_fst.comp continuous_subtype_val)))
    have h2 : ∀ (i : Fin k) (j : Fin 2), Continuous fun q :
        {w : (LineSpace fun _ : Fin k => 1) × (LineSpace fun _ : Fin k => 1) //
          w.1 ∈ sphereProd (fun _ : Fin k => 1) ×ˢ univ ∧
            w.2 ∈ tangentSpace (sphereProd (fun _ : Fin k => 1) ×ˢ univ) w.1} =>
        q.1.2.1 i j := fun i j =>
      (continuous_apply j).comp ((continuous_apply i).comp
        (continuous_fst.comp (continuous_snd.comp continuous_subtype_val)))
    exact (continuous_pi fun i => ((h1 i 0).mul (h2 i 1)).sub ((h1 i 1).mul (h2 i 0))).prodMk
      (continuous_snd.comp (continuous_snd.comp continuous_subtype_val))

/-- The intervals on the two sides of the value `0`, and one interval around it. -/
def lieCuts : Cuts 1 0 :=
  Cuts.mk (IntSimplex.ofEnds ![-2, 1] ![-1, 2] (by intro j; fin_cases j <;> norm_num)
    (by intro i j h; fin_cases i <;> fin_cases j <;> norm_num at *)
    (by intro i j h; fin_cases i <;> fin_cases j <;> norm_num at *))
    (IntSimplex.const 0 0 (-1) 1 (by norm_num))

/-- **The torus with the framing of a Lie group carried to a point `x` is a closed 1-morphism**:
some 1-morphism is the torus, and every point of its graph lies over `x`. -/
theorem exists_isClosedOneMorphism_lieTorus (hF : Module.finrank ℝ F = 1 + k) (x : X) :
    ∃ (p : ((((PBordStrGamma F E (1 + k) (1 + 1)).obj (1 : ℕ)).obj
      (op ((cellIndexFunctor 1 (1 + 1)).obj (⦋1⦌, ⦋0⦌))))) _⦋0⦌)
      (M : Unoriented.BordismB.ClosedManifold k),
      Nonempty (M.carrier ≃ₘ⟮𝓡 k, ModelWithCorners.pi fun _ : Fin k => 𝓡 1⟯ (Fin k → Circle)) ∧
        PBordStrGamma.IsClosedOneMorphism p M ∧ (p.1.2 0).Nonempty ∧
          ∀ z ∈ p.1.2 0, z.2.proj = x := by
  have : FiniteDimensional ℝ F := Module.finite_of_finrank_pos (by omega)
  let e : ((Fin k → ℝ) × ℝ) ≃L[ℝ] F := ContinuousLinearEquiv.ofFinrankEq (by
    rw [hF, Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_self, add_comm])
  let L : ((Fin k → ℝ) × ℝ) ≃L[ℝ] E x :=
    e.trans ((trivializationAt F E x).continuousLinearEquivAt ℝ x
      (mem_baseSet_trivializationAt F E x)).symm
  let N := lieSubset (F := F) x L
  have hI : Between (fun _ : LineSpace fun _ : Fin k => 1 => (0 : ℝ)) lieCuts := fun v _ => by
    change ((-1 : ℝ) < 0) ∧ ((0 : ℝ) < 1)
    norm_num
  refine ⟨N.cell (lineFun fun _ => 0) (contDiff_lineFun contDiff_const) lieCuts
      (hI.fits N rfl contDiff_const), flatTorusManifold k, ⟨Manifold.FlatTorus.piCircle⟩,
    isClosedOneMorphism_cell_circles (Equiv.refl _) N rfl _ contDiff_const _ hI, ?_, ?_⟩
  · have hv : (((fun _ => ![1, 0], 0)) : LineSpace fun _ : Fin k => 1) ∈
        sphereProd (fun _ : Fin k => 1) ×ˢ (univ : Set ℝ) :=
      ⟨fun i => by simp [Fin.sum_univ_two], mem_univ _⟩
    refine ⟨_, ⟨_, hv⟩, ExtSimplex.vertex 0, 0, (lieCuts.mem_boxFamily_iff _ _).2 ?_, rfl⟩
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · change ((-2 : ℝ) < 0) ∧ ((0 : ℝ) < 2)
      norm_num
    · change ((-1 : ℝ) < 0) ∧ ((0 : ℝ) < 1)
      norm_num
  · rintro z ⟨v, s, u, -, rfl⟩
    rfl

end HigherBord.Torus
