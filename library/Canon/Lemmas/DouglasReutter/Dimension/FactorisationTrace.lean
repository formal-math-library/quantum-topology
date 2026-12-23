/-
Traces of the maps that composition induces on spaces of 2-morphisms.
-/
import Canon.Lemmas.Bicategory.Presemisimple.DimNonzero
import Canon.Lemmas.DouglasReutter.Moves.Basic
import Canon.Lemmas.Bicategory.Semistrict.Dimension

/-!
# Traces on spaces of 2-morphisms

In a prefusion 2-category with a pivotal structure the 2-spherical trace of an endomorphism `φ`
of a 1-morphism is the sum over a complete family of simple 1-morphisms `g` of `dim g` times the
linear trace of precomposition with `φ` on the 2-morphisms to `g`.  Moving a factor of the target
to the source by an adjunction gives the forms of this in which the target is a composite with a
fixed 1-morphism on either side; these are the steps behind Lemmas B.6 and B.7 of Douglas and
Reutter.

## Main results

* `CategoryTheory.Bicategory.PlanarPivotal.rightTrace_whiskerLeft`: the right planar trace of a
  2-endomorphism whiskered on the left.
* `DouglasReutter.Moves.contraction_backTrace_comp`: contraction against a trace is a linear
  trace.
* `DouglasReutter.Moves.sum_dim_mul_trace_leftComp`: the expansion of the 2-spherical trace.
* `DouglasReutter.Moves.sum_dim_smul_homBasis_comp_homDual`: the sum over the factorisations
  through a fixed 1-morphism is its loop.
* `DouglasReutter.Moves.objDim_mul_backTrace_whiskerRight`: whiskering on the right out of a
  simple object multiplies the trace by a scalar.
-/

universe w' w v u u₁

namespace CategoryTheory.Bicategory

variable {B : Type u} [Bicategory.{w, v} B]

/-- The loop of `p ◁ φ` around the composite of two loops is the loop of `φ` after the loop of
`p`. -/
theorem loopTrace_whiskerLeft {a b c : B} {p : a ⟶ b} {p' : b ⟶ a} {e : b ⟶ c} {e' : c ⟶ b}
    (ηp : 𝟙 b ⟶ p' ≫ p) (εp : p' ≫ p ⟶ 𝟙 b) (ηe : 𝟙 c ⟶ e' ≫ e) (εe : e' ≫ e ⟶ 𝟙 c)
    (φ : e ⟶ e) :
    loopTrace (ηe ⊗≫ e' ◁ ηp ▷ e ⊗≫ 𝟙 ((e' ≫ p') ≫ p ≫ e))
        (𝟙 ((e' ≫ p') ≫ p ≫ e) ⊗≫ e' ◁ εp ▷ e ⊗≫ εe) (p ◁ φ) =
      loopTrace ηe εe ((λ_ e).inv ≫ loopTrace ηp εp (𝟙 p) ▷ e ≫ (λ_ e).hom ≫ φ) := by
  dsimp only [loopTrace]
  calc
    _ = ηe ⊗≫ e' ◁ (ηp ▷ e ≫ ((p' ≫ p) ◁ φ ≫ εp ▷ e)) ⊗≫ εe := by bicategory
    _ = ηe ⊗≫ e' ◁ (ηp ▷ e ≫ (εp ▷ e ≫ 𝟙 b ◁ φ)) ⊗≫ εe := by rw [whisker_exchange]
    _ = _ := by
      simp only [whiskerLeft_id, Category.id_comp]
      bicategory

/-- The right planar trace of `p ◁ φ` is that of `φ` after the loop of `p`. -/
theorem PlanarPivotal.rightTrace_whiskerLeft (P : PlanarPivotal B) {a b c : B} (p : a ⟶ b)
    {e : b ⟶ c} (φ : e ⟶ e) :
    P.rightTrace (p ◁ φ) =
      P.rightTrace ((λ_ e).inv ≫ P.rightTrace (𝟙 p) ▷ e ≫ (λ_ e).hom ≫ φ) := by
  rw [rightTrace_eq_loopTrace, unitL_comp, counit_comp', loopTrace_eqToHom (P.dual_comp p e),
    loopTrace_whiskerLeft, ← rightTrace_eq_loopTrace, ← rightTrace_eq_loopTrace]

end CategoryTheory.Bicategory

namespace DouglasReutter.Moves

open CategoryTheory Bicategory SemistrictMonoidal

variable {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B]
  [∀ a b : B, Preadditive (a ⟶ b)] {M : SemistrictMonoidal B} {k : Type w'} [Field k]
  [∀ a b : B, Linear k (a ⟶ b)] [IsAlgClosed k] (h : M.IsPrefusion k) {P : M.PlanarPivotal}
  (S : Pivotal P)

/-- The dual family pairs with a 2-morphism to its coordinate, read on the source. -/
theorem backTrace_comp_homDual {A X : B} (f g : A ⟶ X) (i : Fin (Module.finrank k (f ⟶ g)))
    (a : f ⟶ g) :
    h.endUnitEquiv (S.backTrace (a ≫ homDual h S f g i)) = (homBasis h f g).repr a i := by
  have := h.isPerfPair_tracePairing S g f
  exact (LinearMap.congr_fun
    ((h.tracePairing S g f).apply_symm_toPerfPair_self ((homBasis h f g).coord i)) a).trans
    ((homBasis h f g).coord_apply i a)

/-- Contraction against the trace with an endomorphism of the source is the linear trace of
precomposition. -/
theorem contraction_backTrace_comp {A X : B} {f : A ⟶ X} (φ : f ⟶ f) (g : A ⟶ X) :
    contraction h S f g (fun a b => h.endUnitEquiv (S.backTrace (φ ≫ a ≫ b))) =
      LinearMap.trace k (f ⟶ g) (Linear.leftComp k g φ) := by
  rw [LinearMap.trace_eq_matrix_trace k (homBasis h f g), Matrix.trace]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply]
  change h.endUnitEquiv (S.backTrace (φ ≫ _ ≫ _)) = _
  rw [← Category.assoc, backTrace_comp_homDual]
  rfl

/-- **The trace over a complete family**: the 2-spherical trace of an endomorphism is the sum of
`dim g` times the linear trace of precomposition on the 2-morphisms to `g`. -/
theorem sum_dim_mul_trace_leftComp {Y Z : B} (G : HomFamily Y Z) {u : Y ⟶ Z} (ψ : u ⟶ u) :
    ∑ i, h.dim S (G.hom i) * LinearMap.trace k _ (Linear.leftComp k (G.hom i) ψ) =
      h.endUnitEquiv (S.backTrace ψ) := by
  classical
  have := (h.isFiniteSemisimpleCategory Y Z).toIsSemisimpleCategory
  obtain ⟨D⟩ := SimpleDecomposition.nonempty G.exists_iso u
  have hsc : ∀ i (χ : G.hom i ⟶ G.hom i), ∃ c : k, χ = c • 𝟙 (G.hom i) := fun i χ =>
    have := G.simple i
    h.exists_eq_smul_id (G.hom i) χ
  let T : (u ⟶ u) →+ k := AddMonoidHom.mk' (fun χ => h.endUnitEquiv (S.backTrace χ)) fun χ χ' => by
    rw [h.backTrace_add]
    exact map_add h.endUnitEquiv _ _
  have hsum : h.endUnitEquiv (S.backTrace ψ) =
      ∑ j, h.endUnitEquiv (S.backTrace (D.incl j ≫ ψ ≫ D.π j)) := by
    change T ψ = _
    conv_lhs => rw [← Category.comp_id ψ, ← D.total, Preadditive.comp_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    change h.endUnitEquiv (S.backTrace (ψ ≫ D.π j ≫ D.incl j)) = _
    rw [← Category.assoc, S.backTrace_comp_comm]
  rw [hsum, ← Finset.sum_fiberwise_of_maps_to (g := D.kind) (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun i _ => ?_
  have := D.trace_smul_eq_sum_hom_to G.simple (fun a b e => G.eq_of_iso a b e) hsc
    (fun i => Linear.leftComp k (G.hom i) ψ) i
  let T' : (G.hom i ⟶ G.hom i) →+ k :=
    AddMonoidHom.mk' (fun χ => h.endUnitEquiv (S.backTrace χ)) fun χ χ' => by
      rw [h.backTrace_add]
      exact map_add h.endUnitEquiv _ _
  have h1 := congrArg T' this
  have h2 : T' (LinearMap.trace k _ (Linear.leftComp k (G.hom i) ψ) • 𝟙 (G.hom i)) =
      LinearMap.trace k _ (Linear.leftComp k (G.hom i) ψ) * h.dim S (G.hom i) := by
    change h.endUnitEquiv (S.backTrace _) = _
    rw [h.backTrace_smul, map_smul]
    rfl
  rw [h2, map_sum, mul_comm] at h1
  rw [h1, Finset.sum_subtype _ (p := fun j => D.kind j = i) (by simp)]
  refine Finset.sum_congr rfl fun j _ => ?_
  obtain ⟨l, rfl⟩ := j
  simp [T']

variable {X Y Z : B}

omit [IsAlgClosed k] in
include h in
/-- Bending the first factor of the target turns precomposition with `φ` into precomposition
with `φ` whiskered by the dual. -/
theorem trace_leftComp_comp (p : X ⟶ Y) {f : X ⟶ Z} (φ : f ⟶ f) (g : Y ⟶ Z) :
    LinearMap.trace k _ (Linear.leftComp k (p ≫ g) φ) =
      LinearMap.trace k _ (Linear.leftComp k g (P.dual p ◁ φ)) := by
  have := h.locallyLinear
  let e := Adjunction.homEquivLinear k (P.adj p) f g
  rw [← LinearMap.trace_conj' (Linear.leftComp k g (P.dual p ◁ φ)) e]
  congr 1
  refine LinearMap.ext fun γ => ?_
  obtain ⟨μ, rfl⟩ := e.surjective γ
  rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply]
  change φ ≫ (P.adj p).homEquiv₁.symm μ = (P.adj p).homEquiv₁.symm (P.dual p ◁ φ ≫ μ)
  rw [Adjunction.homEquiv₁_symm_apply, Adjunction.homEquiv₁_symm_apply]
  calc
    _ = 𝟙 f ⊗≫ ((𝟙 X) ◁ φ ≫ (P.adj p).unit ▷ f) ⊗≫ p ◁ μ := by bicategory
    _ = 𝟙 f ⊗≫ ((P.adj p).unit ▷ f ≫ (p ≫ P.dual p) ◁ φ) ⊗≫ p ◁ μ := by rw [whisker_exchange]
    _ = _ := by bicategory

omit [IsAlgClosed k] in
include h in
/-- Bending the second factor of the target turns precomposition with `φ` into precomposition
with `φ` whiskered by the dual. -/
theorem trace_leftComp_comp' (g : Y ⟶ Z) {q : X ⟶ Z} (φ : q ⟶ q) (f : X ⟶ Y) :
    LinearMap.trace k _ (Linear.leftComp k (f ≫ g) φ) =
      LinearMap.trace k _ (Linear.leftComp k f (φ ▷ P.dual g)) := by
  have := h.locallyLinear
  let adj := (P.biadjunction g).leftAdj
  let e : (q ≫ P.dual g ⟶ f) ≃ₗ[k] (q ⟶ f ≫ g) :=
    { adj.homEquiv₂ with
      map_add' := fun α β => by
        simp [Adjunction.homEquiv₂_apply, LocallyLinear.add_whiskerRight (k := k)]
      map_smul' := fun r α => by
        simp [Adjunction.homEquiv₂_apply, LocallyLinear.smul_whiskerRight] }
  rw [← LinearMap.trace_conj' (Linear.leftComp k f (φ ▷ P.dual g)) e]
  congr 1
  refine LinearMap.ext fun γ => ?_
  obtain ⟨μ, rfl⟩ := e.surjective γ
  rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply]
  change φ ≫ adj.homEquiv₂ μ = adj.homEquiv₂ (φ ▷ P.dual g ≫ μ)
  rw [Adjunction.homEquiv₂_apply, Adjunction.homEquiv₂_apply]
  calc
    _ = 𝟙 q ⊗≫ (φ ▷ 𝟙 Z ≫ q ◁ adj.unit) ⊗≫ μ ▷ g := by bicategory
    _ = 𝟙 q ⊗≫ (q ◁ adj.unit ≫ φ ▷ (P.dual g ≫ g)) ⊗≫ μ ▷ g := by rw [whisker_exchange]
    _ = _ := by bicategory

/-- **The factorisations through a fixed 1-morphism**: over a complete family of second factors
their sum, weighted by the dimensions, is the loop of the first factor. -/
theorem sum_dim_smul_homBasis_comp_homDual (p : X ⟶ Y) (f : X ⟶ Z) (G : HomFamily Y Z) :
    ∑ i, h.dim S (G.hom i) •
        ∑ m, homBasis h f (p ≫ G.hom i) m ≫ homDual h S f (p ≫ G.hom i) m =
      (λ_ f).inv ≫ P.rightTrace (𝟙 (P.dual p)) ▷ f ≫ (λ_ f).hom := by
  rw [← sub_eq_zero]
  refine h.eq_zero_of_tracePairing_left S f f _ fun φ => ?_
  rw [map_sub, LinearMap.sub_apply, sub_eq_zero, map_sum, LinearMap.sum_apply]
  change _ = h.endUnitEquiv (S.backTrace (φ ≫ _))
  rw [S.backTrace_comp_comm, Category.assoc, Category.assoc, ← S.backTrace_rightTrace,
    ← P.toPlanarPivotal.rightTrace_whiskerLeft, S.backTrace_rightTrace,
    ← sum_dim_mul_trace_leftComp h S G (P.dual p ◁ φ)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, LinearMap.smul_apply, smul_eq_mul, map_sum, LinearMap.sum_apply,
    ← trace_leftComp_comp h p φ, ← contraction_backTrace_comp h S φ]
  exact congrArg _ (Finset.sum_congr rfl fun m _ => rfl)

include h in
/-- Whiskering on the right with a 1-morphism out of a simple object multiplies the trace by the
ratio of the dimensions. -/
theorem objDim_mul_backTrace_whiskerRight (hY : IsSimple Y) {q : X ⟶ Y} (φ : q ⟶ q)
    (e : Y ⟶ Z) :
    h.objDim S Y * h.endUnitEquiv (S.backTrace (φ ▷ e)) =
      h.dim S e * h.endUnitEquiv (S.backTrace φ) := by
  have := h.locallyLinear
  have := h.isPresemisimple.simple_id_of_isSimple hY
  obtain ⟨c, hc⟩ := h.exists_eq_smul_id (𝟙 Y) (P.rightTrace φ)
  have h1 : S.backTrace φ = c • S.backTrace (𝟙 (𝟙 Y)) := by
    rw [← S.backTrace_rightTrace φ, hc, h.backTrace_smul]
  have h2 : S.backTrace (φ ▷ e) = c • S.backTrace (𝟙 e) := by
    rw [← S.backTrace_rightTrace, P.toPlanarPivotal.rightTrace_whiskerRight,
      S.backTrace_rightTrace, hc, LocallyLinear.smul_whiskerRight, Linear.smul_comp,
      Linear.comp_smul, id_whiskerRight, Category.id_comp (λ_ e).hom, Iso.inv_hom_id,
      h.backTrace_smul]
  rw [h1, h2, map_smul, map_smul]
  change h.objDim S Y * (c * h.dim S e) = h.dim S e * (c * h.objDim S Y)
  ring

end DouglasReutter.Moves
