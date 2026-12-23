import Canon.Lemmas.CobordismProgram.SpectrumMaps.Family

/-!
# Homotopies into Kan complexes with prescribed values on a subobject

Maps into a Kan complex that agree on a subobject including by a weak equivalence are homotopic
relative to it, and the ends of a homotopy can be moved along homotopies that are constant on a
subobject without changing its values there.

## Main statements

* `CobordismProgram.Extension.exists_homotopy_rel`
* `CobordismProgram.Extension.exists_homotopy_moved_ends`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat
  HomotopicalAlgebra

open scoped SSet.modelCategoryQuillen

noncomputable section

namespace CobordismProgram.Extension

variable {Z W Y : SSet.{u}} (U : Z.Subcomplex) (H : (Z ⊗ Δ[1]) ⊗ W ⟶ Y) (f g : Z ⊗ W ⟶ Y)

open Classical in
/-- The values of `H` over `U`, of `f` at the end `0` and of `g` at the end `1`. -/
def endsValue (k : SimplexCategoryᵒᵖ) (p : ((Z ⊗ Δ[1]) ⊗ W : SSet.{u}).obj k) : Y.obj k :=
  if p.1.1 ∈ U.obj k then H.app k p
  else if SSet.stdSimplex.asOrderHom p.1.2 0 = 0 then f.app k (p.1.1, p.2)
  else g.app k (p.1.1, p.2)

variable (hf : ∀ k z w, z ∈ U.obj k → H.app k ((z, intervalEnd 0 k), w) = f.app k (z, w))
  (hg : ∀ k z w, z ∈ U.obj k → H.app k ((z, intervalEnd 1 k), w) = g.app k (z, w))

include hf in
/-- The value at the end `0`. -/
theorem endsValue_zero (k : SimplexCategoryᵒᵖ) (z : Z.obj k) (w : W.obj k) :
    endsValue U H f g k ((z, intervalEnd 0 k), w) = f.app k (z, w) := by
  unfold endsValue
  split_ifs with hz h0
  · exact hf k z w hz
  · rfl
  · exact absurd rfl h0

include hg in
/-- The value at the end `1`. -/
theorem endsValue_one (k : SimplexCategoryᵒᵖ) (z : Z.obj k) (w : W.obj k) :
    endsValue U H f g k ((z, intervalEnd 1 k), w) = g.app k (z, w) := by
  unfold endsValue
  split_ifs with hz h1
  · exact hg k z w hz
  · exact absurd (show (1 : Fin 2) = 0 from h1) (by decide)
  · rfl

/-- The value over `U`. -/
theorem endsValue_of_mem (k : SimplexCategoryᵒᵖ) {z : Z.obj k} (hz : z ∈ U.obj k)
    (e : (Δ[1] : SSet.{u}).obj k) (w : W.obj k) :
    endsValue U H f g k ((z, e), w) = H.app k ((z, e), w) := by
  unfold endsValue
  exact if_pos hz

/-- The prescribed map on the union of `U × Δ[1]` and the two ends. -/
def endsMap : (U.unionProd (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex) : SSet.{u}) ⊗ W ⟶ Y where
  app k := ↾fun p => endsValue U H f g k (p.1.1, p.2)
  naturality k l θ := by
    ext ⟨⟨⟨z, e⟩, hp⟩, w⟩
    change endsValue U H f g l ((Z.map θ z, (Δ[1] : SSet.{u}).map θ e), W.map θ w) =
      Y.map θ (endsValue U H f g k ((z, e), w))
    rcases (SSet.Subcomplex.mem_unionProd_iff _ _ _).1 hp with he | hz
    · obtain ⟨i, rfl⟩ := exists_eq_intervalEnd he
      fin_cases i
      · exact ((endsValue_zero U H f g hf l _ _).trans
          (NatTrans.naturality_apply f θ ((z, w) : (Z ⊗ W).obj k))).trans
            (congrArg (Y.map θ) (endsValue_zero U H f g hf k z w).symm)
      · exact ((endsValue_one U H f g hg l _ _).trans
          (NatTrans.naturality_apply g θ ((z, w) : (Z ⊗ W).obj k))).trans
            (congrArg (Y.map θ) (endsValue_one U H f g hg k z w).symm)
    · exact ((endsValue_of_mem U H f g l (U.map θ hz) _ _).trans
        (NatTrans.naturality_apply H θ (((z, e), w) : ((Z ⊗ Δ[1]) ⊗ W).obj k))).trans
          (congrArg (Y.map θ) (endsValue_of_mem U H f g k hz e w).symm)

/-- **Maps that agree on a weakly equivalent subobject are homotopic relative to it.** -/
theorem exists_homotopy_rel [SSet.KanComplex Y] (hU : IsWeakEquivalence U.ι) (p q : Z ⟶ Y)
    (h : ∀ k z, z ∈ U.obj k → p.app k z = q.app k z) :
    ∃ G : Z ⊗ Δ[1] ⟶ Y, (∀ k z, G.app k (z, intervalEnd 0 k) = p.app k z) ∧
      (∀ k z, G.app k (z, intervalEnd 1 k) = q.app k z) ∧
      ∀ k z e, z ∈ U.obj k → G.app k (z, e) = p.app k z := by
  let H : (Z ⊗ Δ[1]) ⊗ 𝟙_ SSet.{u} ⟶ Y := fst _ _ ≫ fst _ _ ≫ p
  obtain ⟨G, hG⟩ := exists_extension _ (hU.unionProd_ι (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex))
    (lift (𝟙 _) (toUnit _) ≫ endsMap U H (fst _ _ ≫ p) (fst _ _ ≫ q) (fun _ _ _ _ => rfl)
      fun k z _ hz => h k z hz)
  have key : ∀ k z e, (z, e) ∈ (U.unionProd (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex)).obj k →
      G.app k (z, e) = endsValue U H (fst _ _ ≫ p) (fst _ _ ≫ q) k ((z, e), PUnit.unit) :=
    fun k z e hze => congrArg (fun t => t.app k ⟨(z, e), hze⟩) hG
  exact ⟨G,
    fun k z => (key k z _ ((SSet.Subcomplex.mem_unionProd_iff _ _ _).2
      (Or.inl (intervalEnd_mem_boundary 0 k)))).trans
        (endsValue_zero _ _ _ _ (fun _ _ _ _ => rfl) k z _),
    fun k z => (key k z _ ((SSet.Subcomplex.mem_unionProd_iff _ _ _).2
      (Or.inl (intervalEnd_mem_boundary 1 k)))).trans
        (endsValue_one _ _ _ _ (fun k z _ hz => h k z hz) k z _),
    fun k z e hz => (key k z e ((SSet.Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr hz))).trans
      (endsValue_of_mem _ _ _ _ k hz e _)⟩

/-- **The ends of a homotopy move** along homotopies that are constant on `U`, and the values
over `U` stay. -/
theorem exists_homotopy_moved_ends [SSet.KanComplex Y] (G P₀ P₁ : Z ⊗ Δ[1] ⟶ Y)
    (h₀ : ∀ k z, G.app k (z, intervalEnd 0 k) = P₀.app k (z, intervalEnd 0 k))
    (h₁ : ∀ k z, G.app k (z, intervalEnd 1 k) = P₁.app k (z, intervalEnd 0 k))
    (hP₀ : ∀ k z e, z ∈ U.obj k → P₀.app k (z, e) = P₀.app k (z, intervalEnd 0 k))
    (hP₁ : ∀ k z e, z ∈ U.obj k → P₁.app k (z, e) = P₁.app k (z, intervalEnd 0 k)) :
    ∃ G' : Z ⊗ Δ[1] ⟶ Y,
      (∀ k z, G'.app k (z, intervalEnd 0 k) = P₀.app k (z, intervalEnd 1 k)) ∧
      (∀ k z, G'.app k (z, intervalEnd 1 k) = P₁.app k (z, intervalEnd 1 k)) ∧
      ∀ k z e, z ∈ U.obj k → G'.app k (z, e) = G.app k (z, e) := by
  let H : (Z ⊗ Δ[1]) ⊗ Δ[1] ⟶ Y := fst _ _ ≫ G
  have hf : ∀ k z w, z ∈ U.obj k → H.app k ((z, intervalEnd 0 k), w) = P₀.app k (z, w) :=
    fun k z w hz => (h₀ k z).trans (hP₀ k z w hz).symm
  have hg : ∀ k z w, z ∈ U.obj k → H.app k ((z, intervalEnd 1 k), w) = P₁.app k (z, w) :=
    fun k z w hz => (h₁ k z).trans (hP₁ k z w hz).symm
  let V := U.unionProd (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex)
  have : Fibration (Limits.terminal.from Y) := (isFibrant_iff _).1 inferInstance
  obtain ⟨K, -, hK, hK₀⟩ := exists_lift_cylinder_of_mono V.ι (p := Limits.terminal.from Y)
    (Limits.terminal.from _) (endsMap U H P₀ P₁ hf hg) 0 G (Limits.terminal.hom_ext _ _)
    (Limits.terminal.hom_ext _ _) (by
      ext k ⟨⟨z, e⟩, hp⟩
      change G.app k (z, e) = endsValue U H P₀ P₁ k ((z, e), intervalEnd 0 k)
      rcases (SSet.Subcomplex.mem_unionProd_iff _ _ _).1 hp with he | hz
      · obtain ⟨i, rfl⟩ := exists_eq_intervalEnd he
        fin_cases i
        · exact (h₀ k z).trans (endsValue_zero U H P₀ P₁ hf k z _).symm
        · exact (h₁ k z).trans (endsValue_one U H P₀ P₁ hg k z _).symm
      · exact (endsValue_of_mem U H P₀ P₁ k hz e _).symm)
  let G' : Z ⊗ Δ[1] ⟶ Y :=
    lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm (1 : Fin 2))) ≫ K
  have key : ∀ k z e, (z, e) ∈ V.obj k →
      G'.app k (z, e) = endsValue U H P₀ P₁ k ((z, e), intervalEnd 1 k) :=
    fun k z e hze => congrArg (fun t => t.app k (⟨(z, e), hze⟩, intervalEnd 1 k)) hK
  exact ⟨G',
    fun k z => (key k z _ ((SSet.Subcomplex.mem_unionProd_iff _ _ _).2
      (Or.inl (intervalEnd_mem_boundary 0 k)))).trans (endsValue_zero U H P₀ P₁ hf k z _),
    fun k z => (key k z _ ((SSet.Subcomplex.mem_unionProd_iff _ _ _).2
      (Or.inl (intervalEnd_mem_boundary 1 k)))).trans (endsValue_one U H P₀ P₁ hg k z _),
    fun k z e hz => (key k z e ((SSet.Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr hz))).trans
      (endsValue_of_mem U H P₀ P₁ k hz e _)⟩

end CobordismProgram.Extension
