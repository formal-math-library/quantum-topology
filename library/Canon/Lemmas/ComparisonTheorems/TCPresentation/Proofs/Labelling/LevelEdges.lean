/-
Edges in the spaces of algebras with given values.
-/
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.Labelling.LevelLifts
import Canon.Lemmas.CobordismLow.DimensionOne.ComponentInclusion
import Canon.Lemmas.InfinityCat.Filtered.Eventual

/-!
# Edges with given values

Let `T` be a union of path components of the spaces of composite algebras in the rows.  Families of
values lift to `T` as soon as they do so on the vertices.  In particular two points of `T` whose
values are joined by an invertible homotopy over the base are joined by an edge with this value,
which is degenerate on every face on which the two points agree and the homotopy is constant.

## Main results

* `ComparisonTheorems.TCPresentation.exists_lift_levelValue_part`
* `ComparisonTheorems.TCPresentation.exists_edge_levelValue`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open SSet hiding core coreMap kanComplex_core rlp_coreMap coreMap_id coreMap_comp
open InfinityCat HigherCat HigherCat.Bridge CobordismLow.DualLink

namespace ComparisonTheorems.TCPresentation

section Boundary

variable {X : SSet.{u}}

/-- A simplex of the boundary of the interval is constant at an end. -/
theorem eq_const_endVertex {Δ : SimplexCategoryᵒᵖ} (s : (∂Δ[1] : SSet.{u}).obj Δ) :
    ∃ ε, s = (∂Δ[1] : SSet.{u}).map (SimplexCategory.const Δ.unop ⦋0⦌ 0).op
      (Eventual.endVertex ε) := by
  refine ⟨stdSimplex.asOrderHom s.1 0, Subtype.ext (stdSimplex.objEquiv.injective ?_)⟩
  ext i
  exact congrArg Fin.val (Eventual.boundary_one_const s i)

/-- Maps out of the boundary of the interval are determined by the two ends. -/
theorem boundary_one_hom_ext {f f' : (∂Δ[1] : SSet.{u}) ⟶ X}
    (h : ∀ ε, f.app _ (Eventual.endVertex ε) = f'.app _ (Eventual.endVertex ε)) : f = f' := by
  ext Δ s
  obtain ⟨ε, rfl⟩ := eq_const_endVertex s
  exact (NatTrans.naturality_apply f _ _).trans ((congrArg _ (h ε)).trans
    (NatTrans.naturality_apply f' _ _).symm)

/-- Two vertices are the ends of a map out of the boundary of the interval. -/
theorem exists_hom_boundary_one (x : Fin 2 → X _⦋0⦌) :
    ∃ f : (∂Δ[1] : SSet.{u}) ⟶ X, ∀ ε, f.app _ (Eventual.endVertex ε) = x ε := by
  refine ⟨{ app := fun Δ => ↾fun s => X.map (SimplexCategory.const Δ.unop ⦋0⦌ 0).op
              (x (stdSimplex.asOrderHom s.1 0))
            naturality := fun Δ Δ' θ => ?_ }, fun ε => ?_⟩
  · ext s
    have e : stdSimplex.asOrderHom ((∂Δ[1] : SSet.{u}).map θ s).1 0 =
        stdSimplex.asOrderHom s.1 0 := Eventual.boundary_one_const s _
    change X.map _ (x (stdSimplex.asOrderHom ((∂Δ[1] : SSet.{u}).map θ s).1 0)) =
      X.map θ (X.map _ (x (stdSimplex.asOrderHom s.1 0)))
    rw [e, ← Functor.map_comp_apply]
    rfl
  · change X.map _ (x ε) = x ε
    rw [show SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ from Subsingleton.elim _ _, op_id,
      Functor.map_id_apply]

/-- The inclusions of the ends of the interval. -/
theorem endVertex_ι : SSet.yonedaEquiv.symm (Eventual.endVertex.{u} 0) ≫ ∂Δ[1].ι = stdSimplex.δ 1 ∧
    SSet.yonedaEquiv.symm (Eventual.endVertex.{u} 1) ≫ ∂Δ[1].ι = stdSimplex.δ 0 := by
  refine ⟨SSet.yonedaEquiv.injective ?_, SSet.yonedaEquiv.injective ?_⟩
  · rw [SSet.yonedaEquiv_symm_comp, Equiv.apply_symm_apply, stdSimplex.δ_one_eq_const,
      SSet.yonedaEquiv_const]
    rfl
  · rw [SSet.yonedaEquiv_symm_comp, Equiv.apply_symm_apply, stdSimplex.δ_zero_eq_const,
      SSet.yonedaEquiv_const]
    rfl

/-- An edge of the interval is the interval or degenerate. -/
theorem eq_id_or_eq_σ (e : (Δ[1] : SSet.{u}) _⦋1⦌) :
    e = stdSimplex.objEquiv.symm (𝟙 _) ∨ ∃ t, e = (Δ[1] : SSet.{u}).σ 0 t := by
  have h := (stdSimplex.asOrderHom e).monotone (Fin.zero_le (1 : Fin 2))
  have hz : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide
  have he : ∀ e' : (Δ[1] : SSet.{u}) _⦋1⦌,
      stdSimplex.asOrderHom e 0 = stdSimplex.asOrderHom e' 0 →
        stdSimplex.asOrderHom e 1 = stdSimplex.asOrderHom e' 1 → e = e' := fun e' h₀ h₁ => by
    ext t
    fin_cases t
    · exact congrArg Fin.val h₀
    · exact congrArg Fin.val h₁
  rcases hz (stdSimplex.asOrderHom e 0) with h₀ | h₀ <;>
    rcases hz (stdSimplex.asOrderHom e 1) with h₁ | h₁
  · exact Or.inr ⟨stdSimplex.obj₀Equiv.symm 0, he _ h₀ h₁⟩
  · exact Or.inl (he _ h₀ h₁)
  · rw [h₀, h₁] at h
    exact absurd h (by decide)
  · exact Or.inr ⟨stdSimplex.obj₀Equiv.symm 1, he _ h₀ h₁⟩

end Boundary

section Rows

variable {n m : ℕ} {𝒱 : (Fin m → SimplexCategory)ᵒᵖ ⥤ SSet.{u}}
  {π : 𝒱 ⟶ (Functor.const _).obj NFin.{u}}
  (hπ : ∀ l, InfinityCat.IsSymmetricMonoidal (π.app l))
  {Y T : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1 + m)} {ι : Y ⟶ rowsAmbient 𝒱 n}
  (hι : IsAlgRowsEmbedding π ι) {i : T ⟶ Y} (hi : ∀ K, IsComponentInclusion ((i.app (1 : ℕ)).app K))
  {K : Fin (n + 1 + m) → SimplexCategory}

include hπ hι hi

/-- A family of values over the base, with invertible edges, is that of a family in a union of path
components `T` of the space of algebras which is given on a part with all vertices.  On every face
on which the given data are constant the family is constant. -/
theorem exists_lift_levelValue_part {L : SSet.{u}} {A : L.Subcomplex}
    (hA : ∀ x : L _⦋0⦌, x ∈ A.obj (op ⦋0⦌)) (x₀ : L _⦋0⦌)
    {g : (A : SSet.{u}) ⟶ (T.obj (1 : ℕ)).obj (op K)}
    {h : chainDomain n m K ⊗ L ⟶ 𝒱.obj (op ((dropFunctor (n + 1) m).obj K))}
    (hg : levelValue (g ≫ (i.app (1 : ℕ)).app (op K) ≫ (ι.app (1 : ℕ)).app (op K)) = _ ◁ A.ι ≫ h)
    (hb : h ≫ π.app _ = fst _ _ ≫ fst _ _ ≫ valueBase (1 : ℕ) _)
    (he : ∀ (x : (chainDomain n m K) _⦋0⦌) (e : L _⦋1⦌),
      IsEquivalenceEdge_o (Edge.mk' (h.app _ ((chainDomain n m K).σ 0 x, e)))) :
    ∃ G : L ⟶ (T.obj (1 : ℕ)).obj (op K), A.ι ≫ G = g ∧
      levelValue (G ≫ (i.app (1 : ℕ)).app (op K) ≫ (ι.app (1 : ℕ)).app (op K)) = h ∧
        ∀ {K' : Fin (n + 1 + m) → SimplexCategory} (w : K' ⟶ K)
          [IsIso ((dropFunctor (n + 1) m).map w)] (y : ((T.obj (1 : ℕ)).obj (op K')) _⦋0⦌)
          (v : chainDomain n m K' ⟶ 𝒱.obj (op ((dropFunctor (n + 1) m).obj K))),
          g ≫ (T.obj (1 : ℕ)).map w.op = SSet.const y → chainDomainMap w ▷ L ≫ h = fst _ _ ≫ v →
            G ≫ (T.obj (1 : ℕ)).map w.op = SSet.const y := by
  have : ∀ K, Mono ((i.app (1 : ℕ)).app K) := fun K => (hi K).mono
  obtain ⟨G', hG', hGh, hGw⟩ := exists_lift_levelValue hπ hι hA x₀
    ((congrArg levelValue (Category.assoc _ _ _)).trans hg) hb he
  obtain ⟨G, rfl⟩ := (hi (op K)).exists_lift G' fun x =>
    ⟨g.app _ ⟨x, hA x⟩, (congrArg (fun φ => φ.app (op ⦋0⦌) ⟨x, hA x⟩) hG').symm⟩
  have hn : ∀ {M : SSet.{u}} (G : M ⟶ (T.obj (1 : ℕ)).obj (op K))
      {K' : Fin (n + 1 + m) → SimplexCategory} (w : K' ⟶ K),
      (G ≫ (i.app (1 : ℕ)).app (op K)) ≫ (Y.obj (1 : ℕ)).map w.op =
        (G ≫ (T.obj (1 : ℕ)).map w.op) ≫ (i.app (1 : ℕ)).app (op K') := fun {M} G {K'} w => by
    rw [Category.assoc, Category.assoc, (i.app (1 : ℕ)).naturality]
  refine ⟨G, ?_, (congrArg levelValue (Category.assoc _ _ _)).symm.trans hGh,
    fun w _ y v hy hv => ?_⟩
  · rw [← cancel_mono ((i.app (1 : ℕ)).app (op K)), Category.assoc, hG']
  · rw [← cancel_mono ((i.app (1 : ℕ)).app _), ← hn,
      hGw w (((i.app (1 : ℕ)).app _).app _ y) v (by rw [hn, hy, const_comp]) hv, const_comp]

/-- Points of a union of path components `T` of the space of algebras whose values are joined by an
invertible homotopy over the base are joined by an edge with this value, which is degenerate on
every face on which the points agree and the homotopy is constant. -/
theorem exists_edge_levelValue {y y' : ((T.obj (1 : ℕ)).obj (op K)) _⦋0⦌}
    {h : chainDomain n m K ⊗ Δ[1] ⟶ 𝒱.obj (op ((dropFunctor (n + 1) m).obj K))}
    (h₀ : _ ◁ stdSimplex.δ 1 ≫ h = levelValue (SSet.yonedaEquiv.symm y ≫
      (i.app (1 : ℕ)).app (op K) ≫ (ι.app (1 : ℕ)).app (op K)))
    (h₁ : _ ◁ stdSimplex.δ 0 ≫ h = levelValue (SSet.yonedaEquiv.symm y' ≫
      (i.app (1 : ℕ)).app (op K) ≫ (ι.app (1 : ℕ)).app (op K)))
    (hb : h ≫ π.app _ = fst _ _ ≫ fst _ _ ≫ valueBase (1 : ℕ) _)
    (he : ∀ x : (chainDomain n m K) _⦋0⦌, IsEquivalenceEdge_o
      (Edge.mk' (h.app _ ((chainDomain n m K).σ 0 x, stdSimplex.objEquiv.symm (𝟙 _))))) :
    ∃ e : Edge y y', levelValue (SSet.yonedaEquiv.symm e.edge ≫
        (i.app (1 : ℕ)).app (op K) ≫ (ι.app (1 : ℕ)).app (op K)) = h ∧
      ∀ {K' : Fin (n + 1 + m) → SimplexCategory} (w : K' ⟶ K)
        [IsIso ((dropFunctor (n + 1) m).map w)]
        (v : chainDomain n m K' ⟶ 𝒱.obj (op ((dropFunctor (n + 1) m).obj K))),
        ((T.obj (1 : ℕ)).map w.op).app _ y = ((T.obj (1 : ℕ)).map w.op).app _ y' →
          chainDomainMap w ▷ Δ[1] ≫ h = fst _ _ ≫ v →
            SSet.yonedaEquiv.symm e.edge ≫ (T.obj (1 : ℕ)).map w.op =
              SSet.const (((T.obj (1 : ℕ)).map w.op).app _ y) := by
  obtain ⟨g, hg⟩ := exists_hom_boundary_one ![y, y']
  let κ := (i.app (1 : ℕ)).app (op K) ≫ (ι.app (1 : ℕ)).app (op K)
  have hc : ∀ (C : SSet.{u}) ε, Eventual.endIncl C ε =
      lift (𝟙 _) (SSet.const (stdSimplex.objEquiv.symm (𝟙 ⦋0⦌))) ≫
        C ◁ SSet.yonedaEquiv.symm (Eventual.endVertex ε) := fun C ε => by
    rw [CartesianMonoidalCategory.lift_whiskerLeft, const_comp]
    exact congrArg (fun v => lift (𝟙 C) (SSet.const v))
      (SSet.yonedaEquiv.apply_symm_apply (Eventual.endVertex ε)).symm
  have hy : ∀ ε, levelValue (SSet.yonedaEquiv.symm (![y, y'] ε) ≫ κ) =
      levelValue (SSet.yonedaEquiv.symm (Eventual.endVertex ε) ≫ g ≫ κ) :=
    fun ε => congrArg levelValue ((congrArg (· ≫ κ) ((SSet.yonedaEquiv_symm_comp _ _).trans
      (congrArg SSet.yonedaEquiv.symm (hg ε))).symm).trans (Category.assoc _ _ _))
  have hε : ∀ ε, _ ◁ SSet.yonedaEquiv.symm (Eventual.endVertex ε) ≫ _ ◁ ∂Δ[1].ι ≫ h =
      levelValue (SSet.yonedaEquiv.symm (Eventual.endVertex ε) ≫ g ≫ κ) := fun ε => by
    rw [← hy, ← whiskerLeft_comp_assoc]
    fin_cases ε
    · exact (congrArg (fun t => _ ◁ t ≫ h) endVertex_ι.1).trans h₀
    · exact (congrArg (fun t => _ ◁ t ≫ h) endVertex_ι.2).trans h₁
  have hgh : levelValue (g ≫ κ) = _ ◁ (∂Δ[1] : Subcomplex _).ι ≫ h := by
    refine Eventual.ends_hom_ext' fun ε => ?_
    rw [hc, Category.assoc, Category.assoc, ← levelValue_comp, hε]
  obtain ⟨G, hG, hGh, hGw⟩ := exists_lift_levelValue_part hπ hι hi (A := ∂Δ[1])
    (fun x => by
      obtain ⟨ε, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective x
      exact (Eventual.endVertex ε).2) (Eventual.endVertex 0).1 hgh hb
    fun x e => by
      obtain rfl | ⟨t, rfl⟩ := eq_id_or_eq_σ e
      · exact he x
      · exact isEquivalenceEdge_of_edge_eq (e := Edge.mk' _)
          (SSet.σ_naturality_apply h 0 (x, t)).symm (isEquivalenceEdge_σ _)
  have hGε : ∀ ε, SSet.yonedaEquiv (SSet.yonedaEquiv.symm (Eventual.endVertex ε) ≫ ∂Δ[1].ι ≫ G) =
      ![y, y'] ε := fun ε => by
    rw [hG, SSet.yonedaEquiv_symm_comp, Equiv.apply_symm_apply, hg]
  refine ⟨Edge.mk (SSet.yonedaEquiv G) ?_ ?_, ?_, fun w _ v hw hv => ?_⟩
  · refine (stdSimplex.yonedaEquiv_δ_comp G 1).symm.trans (Eq.trans ?_ (hGε 0))
    rw [← endVertex_ι.1, Category.assoc]
  · refine (stdSimplex.yonedaEquiv_δ_comp G 0).symm.trans (Eq.trans ?_ (hGε 1))
    rw [← endVertex_ι.2, Category.assoc]
  · exact (congrArg (fun t => levelValue (t ≫ κ)) (SSet.yonedaEquiv.symm_apply_apply G)).trans hGh
  · refine (congrArg (· ≫ _) (SSet.yonedaEquiv.symm_apply_apply G)).trans
      (hGw w _ v (boundary_one_hom_ext fun ε => ?_) hv)
    refine (congrArg _ (hg ε)).trans (Eq.trans ?_ (InitialVertex.const_app_zero _ _).symm)
    fin_cases ε
    · rfl
    · exact hw.symm

end Rows

end ComparisonTheorems.TCPresentation
