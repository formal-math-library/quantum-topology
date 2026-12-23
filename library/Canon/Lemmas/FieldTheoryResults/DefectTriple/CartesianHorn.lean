/-
Horns at the last vertex in families of vertices of a map of coCartesian fibrations.
-/
import Canon.Lemmas.InfinityCat.RestrictionOfScalars.CartesianFibration

/-!
# Families over a base lifted at a horn at the last vertex

Let `r : M ⟶ A` be an isofibration over a quasicategory `K` from a coCartesian fibration to one
that preserves coCartesian edges, and suppose that over every vertex of `K` it becomes a product
with a further quasicategory.  A family over `K ⊗ Δ[n + 2]`, given on a part that contains the
horn at the last vertex and is stable under the pinch of the last edge to its end, extends over a
given image in `A` when the last edge has invertible second component over every vertex of `K`
(Lurie, *Higher topos theory*, 3.1.2.1, for Cartesian edges).

## Main results

* `FieldTheoryResults.DefectTriple.exists_lift_lastHorn`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat
open InfinityCat.LeftModulesCartesian InfinityCat.CartesianLifts

noncomputable section

namespace FieldTheoryResults.DefectTriple

/-- An edge between the last two vertices lies in the horn at the last vertex. -/
theorem mem_horn_of_last_le {n : ℕ} (l : (Δ[n + 2] : SSet.{u}) _⦋1⦌)
    (hl : ∀ j, (Fin.last (n + 1)).castSucc ≤ stdSimplex.asOrderHom l j) :
    l ∈ (Λ[n + 2, Fin.last (n + 2)] : (Δ[n + 2] : SSet.{u}).Subcomplex).obj (op ⦋1⦌) := by
  rw [mem_horn_iff]
  intro h
  have h0 : (0 : Fin (n + 3)) < (Fin.last (n + 1)).castSucc := by simp [Fin.lt_def]
  rcases h.ge (Set.mem_univ (0 : Fin (n + 3))) with ⟨j, hj⟩ | hj
  · exact absurd ((hl j).trans hj.le) (not_le.2 h0)
  · exact absurd hj (by simp [Fin.ext_iff])

/-- **Lifting at the last horn.**  A family given on a part containing the horn at the last vertex
and stable under the pinch extends over its image when the last edge has invertible second
component at every vertex of the base. -/
theorem exists_lift_lastHorn {K A M : SSet.{u}} [Quasicategory K] {p : A ⟶ K} {r : M ⟶ A}
    (hr : InfinityCat.IsIsofibration r) (hp : IsCoCartesianFibration p)
    (hq : IsCoCartesianFibration (r ≫ p))
    (hmap : ∀ e : M _⦋1⦌, IsCoCartesianEdge (r ≫ p) e → IsCoCartesianEdge p (r.app _ e))
    (N : K _⦋0⦌ → SSet.{u}) [∀ k, Quasicategory (N k)]
    (F : ∀ k, (fibre (r ≫ p) k : SSet.{u}) ⟶ N k)
    (hF : ∀ k, IsEquivalence (lift (fibreMap (p := r ≫ p) (q := p) r rfl k) (F k)))
    {n : ℕ} (D : (K ⊗ Δ[n + 2] : SSet.{u}).Subcomplex)
    (hhorn : Λ[n + 2, Fin.last (n + 2)].preimage (snd K Δ[n + 2]) ≤ D)
    (hpinch : Subcomplex.range ((Δ[1] : SSet.{u}) ◁ D.ι ≫ spread K _ ≫
      K ◁ mapOfPair (lastPinch n)) ≤ D)
    (f : (D : SSet.{u}) ⟶ M) (T : K ⊗ Δ[n + 2] ⟶ A) (hfr : f ≫ r = D.ι ≫ T)
    (hT : T ≫ p = fst _ _)
    (hinv : ∀ (k : K _⦋0⦌) (l : (Δ[n + 2] : SSet.{u}) _⦋1⦌)
      (hl : ∀ j, (Fin.last (n + 1)).castSucc ≤ stdSimplex.asOrderHom l j)
      (h : f.app _ ⟨(K.σ 0 k, l), hhorn _ (mem_horn_of_last_le l hl)⟩ ∈
        (fibre (r ≫ p) k).obj (op ⦋1⦌)),
      stdSimplex.asOrderHom l 1 = Fin.last (n + 2) →
        (N k).IsInvertibleEdge ((F k).app _ ⟨_, h⟩)) :
    ∃ L : K ⊗ Δ[n + 2] ⟶ M, D.ι ≫ L = f ∧ L ≫ r = T := by
  have := hq.1
  have := hp.1
  have : InnerFibration r := hr.2.2.1
  let Hn : (Δ[n + 2] : SSet.{u}).Subcomplex := Λ[n + 2, Fin.last (n + 2)]
  let B : SSet.{u} := K ⊗ Δ[n + 2]
  let R : Δ[1] ⊗ Δ[n + 2] ⟶ (Δ[n + 2] : SSet.{u}) := mapOfPair (lastPinch n)
  let RD : Δ[1] ⊗ (D : SSet.{u}) ⟶ (D : SSet.{u}) :=
    Subcomplex.lift ((Δ[1] : SSet.{u}) ◁ D.ι ≫ spread K _ ≫ K ◁ R) hpinch
  have hRD : RD ≫ D.ι = (Δ[1] : SSet.{u}) ◁ D.ι ≫ spread K _ ≫ K ◁ R := Subcomplex.lift_ι _ _
  let e₁ : B ⟶ (D : SSet.{u}) := Subcomplex.lift (K ◁ (endIncl 1 _ ≫ R)) (by
    rintro d _ ⟨a, rfl⟩
    exact hhorn _ (range_endIncl_one_lastPinch_le _ ⟨a.2, rfl⟩))
  have he₁ : e₁ ≫ D.ι = K ◁ (endIncl 1 _ ≫ R) := Subcomplex.lift_ι _ _
  have hRD₀ : endIncl 0 _ ≫ RD = 𝟙 (D : SSet.{u}) := by
    rw [← cancel_mono D.ι, Category.assoc, hRD, ← endIncl_naturality_assoc, endIncl_spread_assoc,
      ← MonoidalCategory.whiskerLeft_comp, endIncl_zero_lastPinch,
      MonoidalCategory.whiskerLeft_id, Category.comp_id, Category.id_comp]
  have hRD₁ : endIncl 1 _ ≫ RD = D.ι ≫ e₁ := by
    rw [← cancel_mono D.ι, Category.assoc, hRD, ← endIncl_naturality_assoc, endIncl_spread_assoc,
      ← MonoidalCategory.whiskerLeft_comp, Category.assoc, he₁]
  obtain ⟨W, hW⟩ : ∃ W : Δ[1] ⊗ B ⟶ A, W = spread K _ ≫ K ◁ R ≫ T := ⟨_, rfl⟩
  obtain ⟨H, hH⟩ : ∃ H : Δ[1] ⊗ (D : SSet.{u}) ⟶ M, H = RD ≫ f := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y : B ⟶ M, y = e₁ ≫ f := ⟨_, rfl⟩
  have hWp : W ≫ p = snd _ _ ≫ fst _ _ := by
    rw [hW, Category.assoc, Category.assoc, hT, whiskerLeft_fst, spread_fst]
  have hHr : H ≫ r = (Δ[1] : SSet.{u}) ◁ D.ι ≫ W := by
    rw [hH, hW, Category.assoc, hfr, reassoc_of% hRD]
  have hW₁ : endIncl 1 B ≫ W = y ≫ r := by
    rw [hW, hy, Category.assoc, hfr, endIncl_spread_assoc, reassoc_of% he₁]
    simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  obtain ⟨m₀, hm₀₀, hm₀₁, hm₀a⟩ := vertArrows.exists_lift (q := r ≫ p) (f₀ := 𝟙 M) (f₁ := 𝟙 M)
    f (D.ι ≫ y) H (by rw [hH, reassoc_of% hRD₀, Category.comp_id])
    (by rw [hH, reassoc_of% hRD₁, hy, Category.comp_id]) (by
      rw [Category.id_comp, ← Category.assoc f, ← Category.assoc H, hHr, hfr]
      simp only [Category.assoc, hWp, hT, whiskerLeft_snd_assoc])
  obtain ⟨t, ht₀, ht₁, hta⟩ := vertArrows.exists_lift (q := p) (f₀ := 𝟙 A) (f₁ := r)
    (endIncl 0 B ≫ W) y W (Category.comp_id _).symm hW₁ (by
      rw [Category.id_comp, Category.assoc, hWp, lift_snd_assoc, Category.id_comp])
  have hmt : m₀ ≫ arrowImage p r = D.ι ≫ t := by
    refine vertArrows.hom_ext ?_ ?_ ?_
    · rw [Category.assoc, arrowImage_π₀, reassoc_of% hm₀₀, Category.assoc, ht₀,
        endIncl_naturality_assoc, ← hHr, hH, Category.assoc, reassoc_of% hRD₀]
    · rw [Category.assoc, arrowImage_π₁, hm₀₁, Category.assoc, ht₁]
    · rw [arrow_comp_arrowImage, hm₀a, vertArrows.arrow_comp, hta, hHr]
  have hD : ∀ b : B _⦋0⦌, b ∈ D.obj (op ⦋0⦌) := fun b => hhorn _ (by
    change b.2 ∈ Hn.obj _
    rw [show Hn = Λ[n + 2, Fin.last (n + 2)] from rfl, horn_obj_eq_univ _ 0]
    exact Set.mem_univ _)
  -- the arrows at the last two vertices are final
  have hfinal : ∀ b : B _⦋0⦌,
      ((Fin.last (n + 1)).castSucc : Fin (n + 3)) ≤ stdSimplex.asOrderHom b.2 0 →
      IsFinalOver (arrowImage p r) (m₀.app _ ⟨b, hD b⟩) := fun b hb => by
    let z := m₀.app _ (⟨b, hD b⟩ : (D : SSet.{u}) _⦋0⦌)
    have hzs : (r ≫ p).app _ ((vertArrows.π₀ (r ≫ p) (𝟙 M) (𝟙 M)).app _ z) = b.1 :=
      congrArg (fun φ => φ.app _ (⟨b, hD b⟩ : (D : SSet.{u}) _⦋0⦌))
        (show m₀ ≫ vertArrows.π₀ (r ≫ p) (𝟙 M) (𝟙 M) ≫ r ≫ p = D.ι ≫ fst _ _ by
          rw [reassoc_of% hm₀₀, ← Category.assoc, hfr, Category.assoc, hT])
    refine isFinalOver_arrowImage hr hp hq hmap z hzs (hF b.1) fun hmem => ?_
    let l : (Δ[n + 2] : SSet.{u}) _⦋1⦌ :=
      SSet.yonedaEquiv (lift (𝟙 Δ[1]) (SSet.const b.2) ≫ R)
    have hl₀ : stdSimplex.asOrderHom l 0 = stdSimplex.asOrderHom b.2 0 := lastPinch_zero _
    have hl₁ : stdSimplex.asOrderHom l 1 = Fin.last (n + 2) := lastPinch_one hb
    have hl : ∀ j, (Fin.last (n + 1)).castSucc ≤ stdSimplex.asOrderHom l j := fun j => by
      fin_cases j
      · exact hb.trans hl₀.ge
      · exact (Fin.le_last _).trans hl₁.ge
    have hedge : vertArrowEdge p r z =
        f.app _ ⟨(K.σ 0 b.1, l), hhorn _ (mem_horn_of_last_le l hl)⟩ := by
      refine (vertArrowEdge_app p r m₀ (⟨b, hD b⟩ : (D : SSet.{u}) _⦋0⦌)).trans ?_
      rw [hm₀a, hH]
      refine ((cylinderEdge_comp RD f _).trans ?_)
      refine congrArg (f.app _) (Subtype.ext ?_)
      refine ((cylinderEdge_comp RD D.ι _).symm.trans ?_)
      rw [hRD]
      refine (cylinderEdge_whiskerLeft _ _ _).trans (Prod.ext ?_ ?_)
      · exact congrArg (fun g : ⦋1⦌ ⟶ ⦋0⦌ => K.map g.op b.1) (Subsingleton.elim _ _)
      · rfl
    have h := hinv b.1 l hl (hedge ▸ hmem) hl₁
    rwa [show (⟨vertArrowEdge p r z, hmem⟩ : (fibre (r ≫ p) b.1 : SSet.{u}) _⦋1⦌) =
      ⟨_, hedge ▸ hmem⟩ from Subtype.ext hedge]
  obtain ⟨m, hmC, hmt'⟩ := IsFinalOver.exists_extension (π := arrowImage p r) D hD m₀ t hmt
    fun d b _ hbD => hfinal _ (by
      change _ ≤ stdSimplex.asOrderHom ((Δ[n + 2] : SSet.{u}).map _ b.2) 0
      exact last_le_of_notMem_horn b.2 fun hb => hbD (hhorn _ hb))
  let s : B ⟶ Δ[1] ⊗ B := lift (snd _ _ ≫ collapse n) (𝟙 _)
  have hsR : s ≫ spread K _ ≫ K ◁ R = 𝟙 B := by
    refine CartesianMonoidalCategory.hom_ext _ _ (by simp [s, spread, B]) ?_
    simp only [Category.assoc, whiskerLeft_snd, Category.id_comp]
    have e : s ≫ spread K _ ≫ snd _ _ = snd _ _ ≫ lift (collapse n) (𝟙 _) :=
      CartesianMonoidalCategory.hom_ext _ _ (by simp [s, spread, B]) (by simp [s, spread, B])
    rw [reassoc_of% e, lift_collapse_lastPinch, Category.comp_id]
  refine ⟨s ≫ vertArrows.arrow m, ?_, ?_⟩
  · have e : D.ι ≫ s = lift (D.ι ≫ snd _ _ ≫ collapse n) (𝟙 _) ≫ (Δ[1] : SSet.{u}) ◁ D.ι :=
      CartesianMonoidalCategory.hom_ext _ _ (by simp [s, B]) (by simp [s, B])
    rw [reassoc_of% e, ← vertArrows.arrow_comp, hmC, hm₀a, hH]
    have e' : lift (D.ι ≫ snd _ _ ≫ collapse n) (𝟙 (D : SSet.{u})) ≫ RD = 𝟙 _ := by
      rw [← cancel_mono D.ι, Category.assoc, hRD, ← reassoc_of% e, hsR, Category.comp_id,
        Category.id_comp]
    rw [reassoc_of% e']
  · rw [Category.assoc, ← arrow_comp_arrowImage, hmt', hta, hW, reassoc_of% hsR]

end FieldTheoryResults.DefectTriple

end
