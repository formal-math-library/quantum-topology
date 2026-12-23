import Canon.Bridge.Proofs.HigherCat.Morita.PredicateSpace
import Canon.Bridge.Proofs.InfinityCat.CompositeTransfer.TrivialFibration
import Canon.Bridge.Proofs.InfinityCat.Powers.Composition
import Canon.Bridge.Proofs.InfinityCat.Powers.Restrictions

/-!
# The powers are coCartesian fibrations over the base

The projection of the coCartesian sections along a category with an initial object to the nerve
of a category is a coCartesian fibration. So are the projections of the powers.

## Main results

* `InfinityCat.IsCoCartesianEdge.app_of_isPullback`
* `InfinityCat.isCoCartesianFibration_slicePower_proj`
* `InfinityCat.isCoCartesianFibration_deltaPower_proj`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

section Base

variable {D : Type u} [Category.{0} D] {X : SSet.{u}} {q : X ⟶ nerve D}

/-- A coCartesian edge over a degenerate one is followed by another one to a degenerate edge. -/
theorem IsCoCartesianEdge.exists_right_inverse (hq : InnerFibration q) {v : X _⦋1⦌}
    (hv : IsCoCartesianEdge q v) {s : (nerve D) _⦋0⦌} (h : q.app _ v = (nerve D).σ 0 s) :
    ∃ (u : X _⦋1⦌) (t : X _⦋2⦌), IsCoCartesianEdge q u ∧ q.app _ u = (nerve D).σ 0 s ∧
      X.δ 2 t = v ∧ X.δ 0 t = u ∧ X.δ 1 t = X.σ 0 (X.δ 1 v) := by
  have hh : q.app _ (X.σ 0 (X.δ 1 v)) = (nerve D).σ 0 s := by
    rw [σ_naturality_apply, δ_naturality_apply, h]
    exact congrArg _ (δ_comp_σ_succ_apply 0 s)
  obtain ⟨t, h₂, h₁, ht⟩ := hv.exists_two_simplex (X.σ 0 (X.δ 1 v))
    (δ_comp_σ_succ_apply 0 _) ((nerve D).σ 0 ((nerve D).σ 0 s))
    (((δ_comp_σ_of_gt_apply (i := (1 : Fin 2)) (j := (0 : Fin 1)) (by decide) _).trans
      (congrArg _ (δ_comp_σ_succ_apply 0 s))).trans h.symm)
    ((δ_comp_σ_succ_apply 0 _).trans hh.symm)
  refine ⟨X.δ 0 t, t, .of_triangle hq t (h₂ ▸ hv) (h₁ ▸ isCoCartesianEdge_σ_zero hq _), ?_,
    h₂, rfl, h₁⟩
  rw [δ_naturality_apply, ht]
  exact δ_comp_σ_self_apply 0 _

/-- A coCartesian edge over a degenerate one is an equivalence. -/
theorem IsCoCartesianEdge.isEquivalenceEdge_of_degenerate (hq : InnerFibration q)
    {v : X _⦋1⦌} (hv : IsCoCartesianEdge q v) {s : (nerve D) _⦋0⦌}
    (h : q.app _ v = (nerve D).σ 0 s) : SSet.IsEquivalenceEdge_o (Edge.mk' v) := by
  have := hq
  have : Quasicategory X := quasicategory_of_innerFibration q
  obtain ⟨u, t, hu, hus, ht₂, ht₀, ht₁⟩ := hv.exists_right_inverse hq h
  obtain ⟨w, r, -, -, hr₂, hr₀, hr₁⟩ := hu.exists_right_inverse hq hus
  have su : X.δ 1 u = X.δ 0 v := by
    rw [← ht₀, ← ht₂]
    exact (δ_comp_δ_apply (i := (0 : Fin 2)) (j := 1) (Fin.zero_le _) t).symm
  have tu : X.δ 0 u = X.δ 1 v := by
    rw [← ht₀]
    refine (δ_comp_δ_self_apply (i := (0 : Fin 2)) t).trans ?_
    exact (congrArg (X.δ 0) ht₁).trans (δ_comp_σ_self_apply 0 _)
  have sw : X.δ 1 w = X.δ 1 v := by
    rw [← tu, ← hr₀, ← hr₂]
    exact (δ_comp_δ_apply (i := (0 : Fin 2)) (j := 1) (Fin.zero_le _) r).symm
  have tw : X.δ 0 w = X.δ 0 v := by
    rw [← su, ← hr₀]
    refine (δ_comp_δ_self_apply (i := (0 : Fin 2)) r).trans ?_
    exact (congrArg (X.δ 0) hr₁).trans (δ_comp_σ_self_apply 0 _)
  let eu : Edge (X.δ 0 v) (X.δ 1 v) := (Edge.mk' u).ofEq su tu
  let ew : Edge (X.δ 1 v) (X.δ 0 v) := (Edge.mk' w).ofEq sw tw
  have c₁ : Edge.CompStruct eu ew (Edge.id (X.δ 0 v)) :=
    Edge.CompStruct.mk r hr₂ hr₀ (hr₁.trans (by rw [su, Edge.id_edge]))
  have c₂ : Edge.CompStruct (Edge.mk' v) eu (Edge.id (X.δ 1 v)) :=
    Edge.CompStruct.mk t ht₂ ht₀ (ht₁.trans (Edge.id_edge _).symm)
  have := (Canon.isEquivalenceEdge_iff_isIso_homMk eu).1
    ((isInvertibleEdge_iff_isEquivalenceEdge eu).1 ⟨ew, Edge.mk' v, ⟨c₁⟩, ⟨c₂⟩⟩)
  rw [Canon.isEquivalenceEdge_iff_isIso_homMk]
  exact IsIso.of_isIso_fac_right (h := 𝟙 _) c₂.toTruncated.homotopyCategory₂_fac

/-- The image
of a coCartesian edge of a pullback of a coCartesian fibration is coCartesian. -/
theorem IsCoCartesianEdge.app_of_isPullback {B : Type u} [Category.{0} B] {Y : SSet.{u}}
    {t : Y ⟶ X} {π : Y ⟶ nerve B} {g : nerve B ⟶ nerve D} (sq : IsPullback t π q g)
    (hq : IsCoCartesianFibration q) {x : Y _⦋1⦌} (hx : IsCoCartesianEdge π x) :
    IsCoCartesianEdge q (t.app _ x) := by
  have hπ : IsCoCartesianFibration π := .of_isPullback sq hq
  have hw : ∀ (Δ : SimplexCategoryᵒᵖ) (a : Y.obj Δ),
      q.app Δ (t.app Δ a) = g.app Δ (π.app Δ a) :=
    fun Δ a => congrArg (fun φ => φ.app Δ a) sq.w
  obtain ⟨c, hc₁, hc₂, hc₃⟩ := hq.2 (X.δ 1 (t.app _ x)) (q.app _ (t.app _ x))
    (δ_naturality_apply q 1 _).symm
  obtain ⟨c', hc't, hc'π⟩ := exists_app_of_isPullback sq (Δ := op ⦋1⦌) c (π.app _ x)
    (hc₂.trans (hw _ x))
  have hc' : IsCoCartesianEdge π c' := .of_isPullback sq (hc't.symm ▸ hc₃)
  have hs : Y.δ 1 c' = Y.δ 1 x := by
    apply app_ext_of_isPullback sq
    · rw [δ_naturality_apply, δ_naturality_apply, hc't, hc₁]
    · rw [δ_naturality_apply, δ_naturality_apply, hc'π]
  obtain ⟨r, hr₂, hr₁, hr⟩ := hc'.exists_two_simplex x hs.symm ((nerve B).σ 1 (π.app _ x))
    ((δ_comp_σ_succ_apply 1 _).trans hc'π.symm) (δ_comp_σ_self_apply 1 _)
  have hv : π.app _ (Y.δ 0 r) = (nerve B).σ 0 ((nerve B).δ 0 (π.app _ x)) := by
    rw [δ_naturality_apply, hr]
    exact δ_comp_σ_of_le_apply (i := (0 : Fin 2)) (j := (0 : Fin 1)) le_rfl _
  obtain ⟨I⟩ := IsCoCartesianEdge.isEquivalenceEdge_of_degenerate hπ.1
    (.of_triangle hπ.1 r (hr₂ ▸ hc') (hr₁ ▸ hx)) hv
  have := IsCoCartesianEdge.comp_triangle hq.1 (t.app _ r)
    (by rw [← δ_naturality_apply, hr₂, hc't]; exact hc₃)
    (by
      rw [← δ_naturality_apply]
      exact isCoCartesianEdge_of_isEquivalenceEdge hq.1
        (SSet.isEquivalenceEdge_of_edge_eq (e := (Edge.mk' (Y.δ 0 r)).map t) rfl ⟨I.map t⟩))
  rwa [← δ_naturality_apply, hr₁] at this

end Base

section Sections

variable {P B D : Type u} [Category.{0} P] [Category.{0} B] [Category.{0} D] {X : SSet.{u}}
  {q : X ⟶ nerve D} {g : nerve P ⊗ nerve B ⟶ nerve D}

/-- The projection of coCartesian sections to the base is a coCartesian fibration. -/
theorem isCoCartesianFibration_coCartesianSections (hq : IsCoCartesianFibration q) {x₀ : P}
    (h₀ : IsInitial x₀) :
    IsCoCartesianFibration ((coCartesianSections q g).ι ≫ snd _ _) := by
  have sq := IsPullback.of_hasPullback q (lift (SSet.const (nerveEquiv.symm x₀)) (𝟙 _) ≫ g)
  obtain ⟨e, h₁, -, he⟩ := hq.exists_evaluation_trivialFibration (g := g) h₀ sq
  rw [← h₁, isCoCartesianFibration_comp_iff_of_rlp he]
  exact .of_isPullback sq hq

end Sections

section Delta

variable {n m : ℕ} {C' : SSet.{u}} {p' : C' ⟶ NDelta.{u} (n + m)}

/-- The projection of a power is a coCartesian fibration. -/
theorem isCoCartesianFibration_slicePower_proj (hp : IsCoCartesianFibration p')
    (J : Fin m → SimplexCategory) : IsCoCartesianFibration (slicePower.proj n p' J) :=
  isCoCartesianFibration_coCartesianSections (P := (Over (DeltaN.of.{u} J))ᵒᵖ)
    (B := (DeltaN.{u} n)ᵒᵖ) (g := sliceBase.{u} n J) hp (sliceIdInitial J)

end Delta

section Symmetric

variable {n : ℕ} {V : SSet.{u}} {q : V ⟶ NFin.{u}}

/-- The projection of a power of a symmetric monoidal infinity-category is a coCartesian
fibration. -/
theorem isCoCartesianFibration_deltaPower_proj (hq : IsCoCartesianFibration q)
    (m : HigherCat.SegalGamma) : IsCoCartesianFibration (deltaPower.proj q n m) :=
  isCoCartesianFibration_coCartesianSections (P := Under (FinPtd.ofGamma.{u}.obj m))
    (B := (DeltaN.{u} n)ᵒᵖ) (g := gammaBase.{u} n m) hq Under.mkIdInitial

end Symmetric

end InfinityCat
