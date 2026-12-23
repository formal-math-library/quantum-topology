/-
Vertices over the two diagrams of a triple, joined by a triangle step.
-/
import Canon.Lemmas.FloerAnalysis.Diagram.AnalyticTriple
import Canon.Lemmas.FloerAnalysis.HS.MultiDataExists
import Canon.Lemmas.FloerAnalysis.HS.PairData
import Canon.Lemmas.FloerAnalysis.Naturality.Proofs.StageVertex
import Canon.Lemmas.FloerAnalysis.Naturality.Proofs.StepVectors
import Canon.Lemmas.HeegaardFloer.Conjugation.TriangleStep

/-!
# The two records of a triple

Let a further system on the surface of a stage cross both families of the stage without triple
points, and form a diagram with one of them.  One complex structure is generic for the generators
of both diagrams and one triple of
marked points, open set and metric serves all three families.  The two diagrams with these data
and any generic paths are the ends of a triangle step, if the further system is equivalent to the
family that it replaces and the triple is admissible.

## Main results

* `FloerAnalysis.MOV.Stage.exists_triangleStep`: the two vertices and the step.
-/

open Set Function Topology Canon HeegaardFloer
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.MOV

open HeegaardFloer.CurveFamily HeegaardFloer.Conjugation

namespace Stage

variable {X : BasedThreeManifold} {f : Flavour} {s : X.SpinClass} (A : Stage X.toClosed)
  {γ a' b' : Fin A.diagram.d → Circle → A.diagram.Surface}

/-- **The records of a triple and their step.**  The second pair changes one of the two families
for the third; the step is the upper or the lower one accordingly. -/
theorem exists_triangleStep (hside : IsSide A.side) (g : A.IsSystemPair a' b')
    (hγ : IsSystem (range A.diagram.w) γ) (hxl : Crosses A.diagram.lower γ)
    (hx : Crosses A.diagram.upper γ)
    (h3 : ∀ i j l, range (A.diagram.lower i) ∩ range (A.diagram.upper j) ∩ range (γ l) = ∅)
    (hpair : a' = A.diagram.lower ∧ b' = γ ∨ a' = γ ∧ b' = A.diagram.upper)
    (hw : A.map '' range A.diagram.w = {X.basepoint}) (m₀ : Fin A.diagram.k)
    (hadm : ∀ D : AnalyticDiagram X.orientation, A.IsOver D → D.IsAdmissibleFor f s)
    (hadm' : ∀ D : AnalyticDiagram X.orientation, g.stage.IsOver D → D.IsAdmissibleFor f s)
    (hgen : ∀ D : AnalyticDiagram X.orientation, (GenericPaths D).Nonempty) :
    ∃ n n' : FloerVertex X f s, A.IsOver n.diagram ∧ g.stage.IsOver n'.diagram ∧
      (a' = A.diagram.lower → b' = γ →
        AreEquivalentFamilies (A.diagram.w m₀) A.diagram.upper γ →
        IsAdmissibleForPairings (closure A.side ∩ A.sideᶜ)
          (fun i => A.map ∘ A.diagram.lower i) (fun i => A.map ∘ A.diagram.upper i)
          (fun i => A.map ∘ γ i) X.basepoint
          (fun P k => HasChernPairing X.orientation (closure A.side) A.sideᶜ
            (fun i => A.map ∘ A.diagram.lower i) (fun i => A.map ∘ A.diagram.upper i) P s k)
          (fun _ k => k = 0)
          (fun P k => HasChernPairing X.orientation (closure A.side) A.sideᶜ
            (fun i => A.map ∘ A.diagram.lower i) (fun i => A.map ∘ γ i) P s k) f →
        Nonempty (UpperTriangleStep f s n.diagram n.path n'.diagram n'.path)) ∧
      (a' = γ → b' = A.diagram.upper →
        AreEquivalentFamilies (A.diagram.w m₀) A.diagram.lower γ →
        IsAdmissibleForPairings (closure A.side ∩ A.sideᶜ)
          (fun i => A.map ∘ γ i) (fun i => A.map ∘ A.diagram.lower i)
          (fun i => A.map ∘ A.diagram.upper i) X.basepoint
          (fun _ k => k = 0)
          (fun P k => HasChernPairing X.orientation (closure A.side) A.sideᶜ
            (fun i => A.map ∘ A.diagram.lower i) (fun i => A.map ∘ A.diagram.upper i) P s k)
          (fun P k => HasChernPairing X.orientation (closure A.side) A.sideᶜ
            (fun i => A.map ∘ γ i) (fun i => A.map ∘ A.diagram.upper i) P s k) f →
        Nonempty (LowerTriangleStep f s n.diagram n.path n'.diagram n'.path)) := by
  classical
  have e := A.d_eq_genus_add_one_sub_one
  have hm : ∀ m, m = m₀ := fun m => by
    have : Subsingleton (Fin A.diagram.k) := by rw [A.k_eq_one]; infer_instance
    exact Subsingleton.elim m m₀
  have hrw : range A.diagram.w = {A.diagram.w m₀} :=
    Subset.antisymm (range_subset_iff.2 fun m => congrArg A.diagram.w (hm m))
      (singleton_subset_iff.2 (mem_range_self _))
  have hpt : A.map (A.diagram.w m₀) = X.basepoint := by
    rw [hrw, image_singleton] at hw
    exact singleton_eq_singleton_iff.1 hw
  -- the smooth diagrams
  obtain ⟨Y, _, _, _, oY, C, d, hlev, hsm⟩ := A.exists_isSmoothDiagram hside
  have : CompactSpace Y := hsm.isOfType.compactSpace
  have : T2Space Y := hsm.isOfType.t2Space
  set a : Fin (A.diagram.genus + 1 - 1) → Circle → Y :=
    fun i => d ∘ A.diagram.lower (Fin.cast e.symm i) with ha
  set b : Fin (A.diagram.genus + 1 - 1) → Circle → Y :=
    fun i => d ∘ A.diagram.upper (Fin.cast e.symm i) with hb
  set a₁ : Fin (A.diagram.genus + 1 - 1) → Circle → Y :=
    fun i => d ∘ a' (Fin.cast e.symm i) with ha₁
  set c : Fin (A.diagram.genus + 1 - 1) → Circle → Y :=
    fun i => d ∘ b' (Fin.cast e.symm i) with hc
  set z : Y := d (A.diagram.w (Fin.cast A.k_eq_one.symm 0)) with hz
  have hle : ∀ u : Circle → A.diagram.Surface, (Diag.level C ∘ (d ∘ u)) = A.map ∘ u :=
    fun u => funext fun v => hlev _
  have hsm' : Diag.IsSmoothDiagram (_root_.Manifold.Orientation.ofOther X.toClosed.orientation)
      A.diagram.genus 1 oY C (closure A.side) A.sideᶜ a₁ c (fun _ => z) :=
    { hsm with
      lower_isSmoothEmbedding := fun i =>
        Surgery.isSmoothEmbedding_symm_comp d (g.lower.isSmoothEmbedding _)
      upper_isSmoothEmbedding := fun i =>
        Surgery.isSmoothEmbedding_symm_comp d (g.upper.isSmoothEmbedding _)
      exists_chart := fun i j u v huv => by
        have hback : ∀ r : Circle → A.diagram.Surface, d.symm ∘ d ∘ r = r := fun r =>
          funext fun _ => d.symm_apply_apply _
        exact Surgery.exists_axesChart_of_velocity d
          (Surgery.isSmoothEmbedding_symm_comp d (g.lower.isSmoothEmbedding _))
          (Surgery.isSmoothEmbedding_symm_comp d (g.upper.isSmoothEmbedding _)) huv
          (by rw [hback, hback]; exact g.crosses _ _ _ _ (d.injective huv))
      isPointed := by
        have key : ∀ {k : ℕ} (hk : k = 1) {p q : Fin (A.diagram.genus + k - 1) → Circle → X.carrier}
            {v : Fin k → X.carrier},
            Manifold3.IsPointedHeegaardDiagram A.diagram.genus k (closure A.side) A.sideᶜ p q v →
              Manifold3.IsPointedHeegaardDiagram A.diagram.genus 1 (closure A.side) A.sideᶜ
                (fun i => p (Fin.cast (by rw [hk]) i)) (fun i => q (Fin.cast (by rw [hk]) i))
                fun m => v (Fin.cast hk.symm m) := by
          intro k hk p q v h
          subst hk
          exact h
        have hwz : (Diag.level C ∘ fun _ : Fin 1 => z) =
            fun m => A.map (A.diagram.w (Fin.cast A.k_eq_one.symm m)) := funext fun m => by
          rw [Subsingleton.elim m 0]
          exact hlev _
        simp only [ha₁, hc, hle, hwz]
        exact key A.k_eq_one (g.stage.isComplexHeegaardDiagram hside).isPointed }
  -- one complex structure, generic for both diagrams
  obtain ⟨S, tS, cS, rS, hT, hne, hcpt, hconn, oS, Φ, hoS, -, hΦ, hgenS⟩ :=
    Diag.exists_generic_complexStructure hsm.isOfType oY
      (P := (⋃ i, ⋃ j, range (a i) ∩ range (b j)) ∪ ⋃ i, ⋃ j, range (a₁ i) ∩ range (c j))
      ((finite_iUnion fun i => finite_iUnion fun j => hsm.finite_inter i j).union
        (finite_iUnion fun i => finite_iUnion fun j => hsm'.finite_inter i j))
  have := SmoothEmbedding.isManifold_real S
  have := SmoothEmbedding.isManifold_real A.diagram.Surface
  let ψ : A.diagram.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S := d.trans Φ.symm
  let ι : S → X.carrier := Diag.level (C ∘ Prod.map Φ id)
  have hψi : Injective ψ := ψ.injective
  have hι : ∀ u : Circle → A.diagram.Surface, ι ∘ (ψ ∘ u) = A.map ∘ u := fun u =>
    funext fun v => (congrArg (fun y => C (y, 0)) (Φ.apply_symm_apply _)).trans (hlev _)
  have hιw : ι (ψ (A.diagram.w m₀)) = X.basepoint :=
    ((congrArg (fun y => C (y, 0)) (Φ.apply_symm_apply _)).trans (hlev _)).trans hpt
  have hzw : Φ.symm z = ψ (A.diagram.w m₀) := by
    rw [hz, hm (Fin.cast A.k_eq_one.symm 0)]
    rfl
  set aS : Fin (A.diagram.genus + 1 - 1) → Circle → S :=
    fun i => ψ ∘ A.diagram.lower (Fin.cast e.symm i) with haS
  set bS : Fin (A.diagram.genus + 1 - 1) → Circle → S :=
    fun i => ψ ∘ A.diagram.upper (Fin.cast e.symm i) with hbS
  set cS' : Fin (A.diagram.genus + 1 - 1) → Circle → S :=
    fun i => ψ ∘ γ (Fin.cast e.symm i) with hcS
  set aT : Fin (A.diagram.genus + 1 - 1) → Circle → S :=
    fun i => ψ ∘ a' (Fin.cast e.symm i) with haT
  set bT : Fin (A.diagram.genus + 1 - 1) → Circle → S :=
    fun i => ψ ∘ b' (Fin.cast e.symm i) with hbT
  have hwl : ∀ u : Circle → A.diagram.Surface,
      Diag.level C ∘ (d ∘ u) = ι ∘ (ψ ∘ u) := fun u => (hle u).trans (hι u).symm
  have hwp : (Diag.level C ∘ fun _ : Fin 1 => z) = fun _ => ι (ψ (A.diagram.w m₀)) :=
    funext fun _ => by
      rw [comp_apply, hz, hm (Fin.cast A.k_eq_one.symm 0), hιw]
      exact (hlev _).trans hpt
  have hD := hsm.isComplexHeegaardDiagram hoS hΦ
  have hD' := hsm'.isComplexHeegaardDiagram hoS hΦ
  simp only [ha, hb, ha₁, hc, hwl, hwp] at hD hD'
  have hdis : ∀ {q : Fin A.diagram.d → Circle → A.diagram.Surface},
      (Pairwise fun i j => Disjoint (range (q i)) (range (q j))) →
      Pairwise fun i j => Disjoint (range (ψ ∘ q (Fin.cast e.symm i)))
        (range (ψ ∘ q (Fin.cast e.symm j))) := fun hq i j hij => by
    simp only [range_comp]
    exact disjoint_image_of_injective hψi
      (hq fun h => hij ((Fin.cast_injective _) h))
  have hcr : ∀ {q r : Fin A.diagram.d → Circle → A.diagram.Surface},
      (∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (q i)) →
      (∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (r i)) → Crosses q r →
      Crosses (fun i : Fin (A.diagram.genus + 1 - 1) => ψ ∘ q (Fin.cast e.symm i))
        fun i => ψ ∘ r (Fin.cast e.symm i) := fun hq hr h i j =>
    crosses_comp ψ (fun i => (hq i).contMDiff) (fun i => (hr i).contMDiff) h _ _
  have hsph : ∀ {p q : Fin A.diagram.d → Circle → A.diagram.Surface},
      (∀ i j, range (p i) ∩ range (q j) ⊆
        d ⁻¹' ((⋃ i, ⋃ j, range (a i) ∩ range (b j)) ∪ ⋃ i, ⋃ j, range (a₁ i) ∩ range (c j))) →
      ∀ i j, range (ψ ∘ p (Fin.cast e.symm i)) ∩ range (ψ ∘ q (Fin.cast e.symm j)) ⊆
          Φ ⁻¹' ((⋃ i, ⋃ j, range (a i) ∩ range (b j)) ∪
            ⋃ i, ⋃ j, range (a₁ i) ∩ range (c j)) := by
    intro p q hq i j
    rw [range_comp, range_comp, ← image_inter hψi]
    rintro _ ⟨x, hx, rfl⟩
    rw [mem_preimage, show Φ (ψ x) = d x from Φ.apply_symm_apply _]
    exact hq _ _ hx
  have hpairs : ∀ {p q : Fin A.diagram.d → Circle → A.diagram.Surface}
      {r r' : Fin (A.diagram.genus + 1 - 1) → Circle → Y}
      (_ : r = fun i => d ∘ p (Fin.cast e.symm i)) (_ : r' = fun i => d ∘ q (Fin.cast e.symm i))
      (i j : Fin A.diagram.d),
      d '' (range (p i) ∩ range (q j)) ⊆ ⋃ i, ⋃ j, range (r i) ∩ range (r' j) := by
    rintro p q r r' rfl rfl i j
    rw [image_inter (show Injective d from d.injective), ← range_comp, ← range_comp]
    exact subset_iUnion₂_of_subset (Fin.cast e i) (Fin.cast e j) (by simp)
  obtain ⟨B₀, V₀, η₀, hwB, hmeet₀, hV₀, hJ₀⟩ := Diag.exists_analyticData (a := aS) (b := bS)
    (Diag.isCurveFamily_of_isSmoothEmbedding
      (fun i => (A.diagram.lower_isSmoothEmbedding _).diffeomorph_comp ψ)
      (hdis A.diagram.lower_disjoint))
    (Diag.isCurveFamily_of_isSmoothEmbedding
      (fun i => (A.diagram.upper_isSmoothEmbedding _).diffeomorph_comp ψ)
      (hdis A.diagram.upper_disjoint))
    (hcr A.diagram.lower_isSmoothEmbedding A.diagram.upper_isSmoothEmbedding A.diagram.transverse)
    (finite_singleton (ψ (A.diagram.w m₀)))
    (disjoint_singleton_left.2 fun hmem => by
      simp only [haS, hbS, mem_iUnion, mem_union, range_comp,
        hψi.mem_set_image] at hmem
      obtain ⟨i, hi | hi⟩ := hmem
      · exact A.diagram.w_notMem m₀ (.inl (mem_iUnion.2 ⟨_, hi⟩))
      · exact A.diagram.w_notMem m₀ (.inr (mem_iUnion.2 ⟨_, hi⟩)))
  -- the preliminary record and the triple
  let D₀ : AnalyticDiagram X.orientation :=
    { genus := A.diagram.genus
      lowerBody := closure A.side
      upperBody := A.sideᶜ
      Surface := S
      inclusion := ι
      lower := aS
      upper := bS
      basepoint := ψ (A.diagram.w m₀)
      isDiagram := hD
      sphere_eq_const := Diag.forall_eq_apply_zero_of_mem_torus_inter
        (hdis A.diagram.lower_disjoint) (hsph fun i j => (image_subset_iff.1
          ((hpairs ha hb i j).trans subset_union_left))) hgenS
      marked := B₀
      nearDiagonal := V₀
      metric := η₀
      exists_isNearlySymmetric := hJ₀
      meetsEveryRegion := hmeet₀
      basepoint_mem_marked := hwB rfl
      disjoint_closure := hV₀ }
  have hd : 0 < D₀.genus + 1 - 1 := by
    show 0 < A.diagram.genus + 1 - 1
    rw [← e]
    exact A.diagram.d_pos
  have hzc : D₀.basepoint ∉ ⋃ i, range (cS' i) := by
    show ψ (A.diagram.w m₀) ∉ _
    simp only [hcS, mem_iUnion, range_comp, hψi.mem_set_image]
    rintro ⟨i, hi⟩
    exact disjoint_left.1 (hγ.disjoint_avoid _) hi (mem_range_self _)
  have hcomp : ∀ p ∉ ⋃ i, range (cS' i),
      D₀.basepoint ∈ connectedComponentIn (⋃ i, range (cS' i))ᶜ p := by
    intro p hp
    have hpre : IsPreconnected (⋃ i, range (cS' i))ᶜ := by
      have h := (hγ.map ψ).isPreconnected_compl
      rwa [← (finCongr e.symm).surjective.iUnion_comp fun i => range (ψ ∘ γ i)] at h
    exact hpre.subset_connectedComponentIn hp subset_rfl hzc
  obtain ⟨Δ⟩ := (AnalyticBridge.tripleOf hd (γ := cS')
    (fun i => (hγ.isSmoothEmbedding _).diffeomorph_comp ψ) (hdis hγ.disjoint)
    (hcr A.diagram.lower_isSmoothEmbedding hγ.isSmoothEmbedding hxl)
    (hcr A.diagram.upper_isSmoothEmbedding hγ.isSmoothEmbedding hx)
    (fun i j l => by
      show range (ψ ∘ _) ∩ range (ψ ∘ _) ∩ range (ψ ∘ _) = ∅
      rw [range_comp, range_comp, range_comp, ← image_inter hψi, ← image_inter hψi, h3,
        image_empty])
    hzc hcomp).nonempty_multiAnalyticData
  obtain ⟨J₃, hJ₃⟩ := Δ.exists_isNearlySymmetric
  -- the two records
  let D : AnalyticDiagram X.orientation :=
    { D₀ with
      marked := Δ.marked
      nearDiagonal := Δ.nearDiagonal
      metric := Δ.metric
      exists_isNearlySymmetric := ⟨J₃, hJ₃ 0 1⟩
      meetsEveryRegion := (Δ.pairData 0 1 (by decide)).meetsEveryRegion
      basepoint_mem_marked := Δ.w_mem 0
      disjoint_closure := (Δ.pairData 0 1 (by decide)).disjoint_closure }
  obtain ⟨i₀, j₀, hij, hi₀, hj₀⟩ : ∃ i₀ j₀ : Fin 3, ∃ _ : i₀ ≠ j₀,
      ![aS, bS, cS'] i₀ = aT ∧ ![aS, bS, cS'] j₀ = bT := by
    rcases hpair with ⟨hp, hq⟩ | ⟨hp, hq⟩ <;> subst hp hq
    · exact ⟨0, 2, by decide, rfl, rfl⟩
    · exact ⟨2, 1, by decide, rfl, rfl⟩
  have hD₁ := (Δ.pairData i₀ j₀ hij).meetsEveryRegion
  have hD₂ := (Δ.pairData i₀ j₀ hij).disjoint_closure
  have hD₃ := hJ₃ i₀ j₀
  change ∀ p ∉ ⋃ l, range (![aS, bS, cS'] i₀ l) ∪ range (![aS, bS, cS'] j₀ l),
    ∃ q ∈ Δ.marked, q ∈ connectedComponentIn
      (⋃ l, range (![aS, bS, cS'] i₀ l) ∪ range (![aS, bS, cS'] j₀ l))ᶜ p at hD₁
  change Disjoint (closure Δ.nearDiagonal) (torus (range ∘ ![aS, bS, cS'] i₀) ∪
    torus (range ∘ ![aS, bS, cS'] j₀)) at hD₂
  change HeegaardFloer.IsNearlySymmetric (range ∘ ![aS, bS, cS'] i₀) (range ∘ ![aS, bS, cS'] j₀)
    Δ.marked Δ.nearDiagonal Δ.metric J₃ at hD₃
  simp only [hi₀, hj₀] at hD₁ hD₂ hD₃
  let D' : AnalyticDiagram X.orientation :=
    { genus := A.diagram.genus
      lowerBody := closure A.side
      upperBody := A.sideᶜ
      Surface := S
      inclusion := ι
      lower := aT
      upper := bT
      basepoint := ψ (A.diagram.w m₀)
      isDiagram := hD'
      sphere_eq_const := Diag.forall_eq_apply_zero_of_mem_torus_inter
        (hdis g.lower.disjoint) (hsph fun i j => (image_subset_iff.1
          ((hpairs ha₁ hc i j).trans subset_union_right))) hgenS
      marked := Δ.marked
      nearDiagonal := Δ.nearDiagonal
      metric := Δ.metric
      exists_isNearlySymmetric := ⟨J₃, hD₃⟩
      meetsEveryRegion := hD₁
      basepoint_mem_marked := Δ.w_mem 0
      disjoint_closure := hD₂ }
  have hcast : ∀ q : Fin A.diagram.d → Circle → A.diagram.Surface,
      (range fun i => range (ι ∘ (ψ ∘ q (Fin.cast e.symm i)))) =
        range fun i => range (A.map ∘ q i) := fun q => by
    simp only [hι]
    exact (finCongr e.symm).surjective.range_comp fun i => range (A.map ∘ q i)
  have hbase : ∀ z' : X.carrier, z' = ι (ψ (A.diagram.w m₀)) →
      A.map '' range A.diagram.w = {z'} := by
    rintro _ rfl
    rw [hw, hιw]
  have hover : A.IsOver D :=
    ⟨rfl, rfl, hcast A.diagram.lower, hcast A.diagram.upper, hbase _ rfl⟩
  have hover' : g.stage.IsOver D' := ⟨rfl, rfl, hcast a', hcast b', hbase _ rfl⟩
  obtain ⟨J, hJ⟩ := hgen D
  obtain ⟨J', hJ'⟩ := hgen D'
  let htriangle : TripleData D :=
    { third := cS'
      isTripleDiagram := isTripleDiagram_of_third (fun i =>
        (hγ.isSmoothEmbedding _).diffeomorph_comp ψ) (hdis hγ.disjoint) hcomp
      transverse_lower := hcr A.diagram.lower_isSmoothEmbedding hγ.isSmoothEmbedding hxl
      transverse_upper := hcr A.diagram.upper_isSmoothEmbedding hγ.isSmoothEmbedding hx
      no_triple_point := fun i j l => by
        show range (ψ ∘ _) ∩ range (ψ ∘ _) ∩ range (ψ ∘ _) = ∅
        rw [range_comp, range_comp, range_comp, ← image_inter hψi, ← image_inter hψi, h3,
          image_empty]
      marked := Δ.marked
      basepoint_mem := Δ.w_mem 0
      nearDiagonal := Δ.nearDiagonal
      metric := Δ.metric
      exists_isNearlySymmetric := ⟨J₃, hJ₃ 0 1, hJ₃ 1 2, hJ₃ 2 0⟩
      meetsEveryRegion := fun p hp => by
        have h := Δ.meetsEveryRegion p
        rw [AnalyticBridge.iUnion_three] at h
        exact h hp
      disjoint_closure := disjoint_union_right.2
        ⟨disjoint_union_right.2 ⟨Δ.disjoint_closure 0, Δ.disjoint_closure 1⟩,
          Δ.disjoint_closure 2⟩ }
  refine ⟨⟨D, J, hιw, hadm D hover, hJ⟩, ⟨D', J', hιw, hadm' D' hover', hJ'⟩, hover, hover',
    fun hp hq heq htri => ?_, fun hp hq heq htri => ?_⟩
  · subst hp hq
    have htri' := property_cast₃ e.symm
      (fun _ p q r => IsAdmissibleForPairings (closure A.side ∩ A.sideᶜ) p q r X.basepoint
        (fun P k => HasChernPairing X.orientation (closure A.side) A.sideᶜ p q P s k)
        (fun _ k => k = 0)
        (fun P k => HasChernPairing X.orientation (closure A.side) A.sideᶜ p r P s k) f) htri
    simp only [← hι] at htri'
    rw [← hιw] at htri'
    have heq' := property_cast e.symm (fun _ p q => AreEquivalentFamilies (ψ (A.diagram.w m₀)) p q)
      (areEquivalentFamilies_map heq ψ)
    exact ⟨
      { toTripleData := htriangle
        surfaceEquiv := Homeomorph.refl _
        holomorphic := ⟨mdifferentiable_id, mdifferentiable_id⟩
        bodies_eq := ⟨rfl, rfl⟩
        inclusion_eq := ⟨rfl, rfl⟩
        lower_eq := rfl
        upper_eq := rfl
        isEquivalent := heq'
        isAdmissible := htriangle.exists_isAdmissible_upper heq' D'.isDiagram.isPointed htri'
        output := J'
        intertwines := intertwinesPaths_id J'
        isNearlySymmetric := ⟨hJ.1, hJ'.1⟩ }⟩
  · subst hp hq
    have htri' := property_cast₃ e.symm
      (fun _ p q r => IsAdmissibleForPairings (closure A.side ∩ A.sideᶜ) p q r X.basepoint
        (fun _ k => k = 0)
        (fun P k => HasChernPairing X.orientation (closure A.side) A.sideᶜ q r P s k)
        (fun P k => HasChernPairing X.orientation (closure A.side) A.sideᶜ p r P s k) f) htri
    simp only [← hι] at htri'
    rw [← hιw] at htri'
    have heq' := property_cast e.symm (fun _ p q => AreEquivalentFamilies (ψ (A.diagram.w m₀)) p q)
      (areEquivalentFamilies_map heq ψ)
    exact ⟨
      { toTripleData := htriangle
        surfaceEquiv := Homeomorph.refl _
        holomorphic := ⟨mdifferentiable_id, mdifferentiable_id⟩
        bodies_eq := ⟨rfl, rfl⟩
        inclusion_eq := ⟨rfl, rfl⟩
        lower_eq := rfl
        upper_eq := rfl
        isEquivalent := heq'
        isAdmissible := htriangle.exists_isAdmissible_lower heq' D'.isDiagram.isPointed htri'
        output := J'
        intertwines := intertwinesPaths_id J'
        isNearlySymmetric := ⟨hJ.1, hJ'.1⟩ }⟩

end Stage

end FloerAnalysis.MOV

end
