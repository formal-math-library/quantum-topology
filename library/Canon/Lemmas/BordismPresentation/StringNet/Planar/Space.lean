import Canon.Lemmas.BordismPresentation.StringNet.Normal.Realise.Class
import Canon.Lemmas.BordismPresentation.StringNet.Planar.Evaluation

/-!
# String nets of the plane and of a disc

When the unit is simple the string-net space of the plane, and that of the interior of a disc, is
the field: the class of a graph is its value times the class of the empty graph (Example 3.3 of
Kirillov).

## Main results

* `BordismPresentation.StringNets.exists_netSpace_equiv`: a part exhausted by discs.
* `BordismPresentation.StringNets.exists_netSpace_openDisc_equiv`: the interior of a disc.
* `BordismPresentation.StringNets.exists_netSpace_plane_equiv`: the plane.
* `BordismPresentation.StringNets.inclusion_bijective`: inclusions of such parts.
* `BordismPresentation.StringNets.netClass_eq_zero_of_subsingleton`: relation (3.3).
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory Filter
open Set hiding inclusion
open _root_.BordismPresentation.StringNet
open scoped Manifold Topology

universe w s v u

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C] {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S} {U : Set S} {h : ℂ → S}

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- A graph inside a disc with a scalar as value there is that scalar times the empty graph. -/
theorem netClass_eq_smul_of_hasValue (hd : IsEmbeddedDisc σ U h) (G : ColouredGraph C σ U)
    (hG : G.support ⊆ h '' unitSquare) (d : k) {c : 𝟙_ C ⟶ 𝟙_ C}
    (hc : HasValue G.toGraphData h unitSquare [] c) (hcd : c = d • 𝟙 (𝟙_ C)) :
    netClass k σ (Finsupp.single G 1) = d • netClass k σ
        (Finsupp.single (ColouredGraph.empty σ U) 1) := by
  have hin : ∀ e, ∀ t ∈ Icc (0 : ℝ) 1, G.edge e t ∈ h '' unitSquare := fun e t ht =>
    hG (.inr (mem_iUnion.2 ⟨e, mem_image_of_mem _ ht⟩))
  have hag : G.AgreeOutside (ColouredGraph.empty (C := C) σ U).toGraphData (h '' unitSquare) :=
    ⟨⟨fun e a ha b _ hab hn => absurd (hin e a ha) (hn a (left_mem_Icc.2 hab.le)),
      fun v hv => absurd (hG (.inl ⟨v, rfl⟩)) hv⟩, ⟨fun e => e.elim0, fun v => v.elim0⟩⟩
  have hE : HasValue (ColouredGraph.empty (C := C) σ U).toGraphData h unitSquare [] (𝟙 (𝟙_ C)) :=
    .empty (by simp [GraphData.support, ColouredGraph.empty])
  have := sum_smul_netClass_eq_zero hd ![(1 : k), -d] ![G, ColouredGraph.empty σ U] (L := [])
    ![c, 𝟙 (𝟙_ C)]
    (fun i => by fin_cases i <;> assumption)
    (fun i j => by
      fin_cases i <;> fin_cases j
      exacts [agreeOutside_self _ _, hag, ⟨hag.2, hag.1⟩, agreeOutside_self _ _])
    (by simp [Fin.sum_univ_two, hcd])
  simpa [Fin.sum_univ_two, ← sub_eq_add_neg, sub_eq_zero] using this

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- **Relation (3.3) of Kirillov**: a graph that leaves a disc by legs of which the product has no
morphism from the unit, as a single leg with a simple colour other than the unit, is zero,
whatever lies inside. -/
theorem netClass_eq_zero_of_subsingleton (hd : IsEmbeddedDisc σ U h) (G : ColouredGraph C σ U)
    {L : List (Leg C)} [Subsingleton (𝟙_ C ⟶ legsObj L)] {c : 𝟙_ C ⟶ legsObj L}
    (hc : HasValue G.toGraphData h unitSquare L c) : netClass k σ (Finsupp.single G 1) = 0 := by
  have := sum_smul_netClass_eq_zero hd ![(1 : k)] ![G] (fun _ => c)
    (fun i => by fin_cases i; exact hc) (fun i j => by
      fin_cases i; fin_cases j; exact agreeOutside_self _ _) (Subsingleton.elim _ _)
  simpa using this

/-- **The string nets of a part exhausted by discs are the field**, a graph going to its value in
any disc round it. -/
theorem exists_netSpace_equiv [T2Space S]
    (hk : Function.Bijective (algebraMap k (End (𝟙_ C))))
    (hex : ∀ K, IsCompact K → K ⊆ U → ∃ g, IsEmbeddedDisc σ U g ∧ K ⊆ g '' openUnitSquare) :
    ∃ e : NetSpace k C σ U ≃ₗ[k] k, e (netClass k σ (Finsupp.single (ColouredGraph.empty σ U) 1)) =
        1 ∧
      ∀ (G : ColouredGraph C σ U) (g : ℂ → S) (c : 𝟙_ C ⟶ 𝟙_ C), IsEmbeddedDisc σ U g →
        G.support ⊆ g '' openUnitSquare → HasValue G.toGraphData g unitSquare [] c →
          c = e (netClass k σ (Finsupp.single G 1)) • 𝟙 (𝟙_ C) := by
  obtain ⟨ev, hev, hval⟩ :=
    exists_evaluation (k := k) (isUnitCentral_of_surjective k hk.surjective) hex
  let a : k ≃ₗ[k] (𝟙_ C ⟶ 𝟙_ C) := LinearEquiv.ofBijective (Algebra.linearMap k (End (𝟙_ C))) hk
  have ha : ∀ d, a d = d • 𝟙 (𝟙_ C) := fun d => Algebra.algebraMap_eq_smul_one (A := End (𝟙_ C)) d
  let φ : NetSpace k C σ U →ₗ[k] k := a.symm.toLinearMap ∘ₗ ev
  let ψ : k →ₗ[k] NetSpace k C σ U :=
    LinearMap.toSpanSingleton k _ (netClass k σ (Finsupp.single (ColouredGraph.empty σ U) 1))
  have hone : φ (netClass k σ (Finsupp.single (ColouredGraph.empty σ U) 1)) = 1 :=
      a.symm_apply_eq.2 (by
    rw [hev, ha, one_smul])
  have hφ : ∀ G g c, IsEmbeddedDisc σ U g → G.support ⊆ g '' openUnitSquare →
      HasValue G.toGraphData g unitSquare [] c → c = φ (netClass k σ (Finsupp.single G 1)) •
          𝟙 (𝟙_ C) :=
    fun G g c hd hs hc => by
      rw [← ha]
      exact ((a.apply_symm_apply _).trans (hval G g c hd hs hc)).symm
  refine ⟨LinearEquiv.ofLinearMap φ ψ (LinearMap.ext_ring (by simp [ψ, hone])) ?_, hone, hφ⟩
  refine Submodule.linearMap_qext _ (Finsupp.lhom_ext' fun G => LinearMap.ext_ring ?_)
  change ψ (φ (netClass k σ (Finsupp.single G 1))) = netClass k σ (Finsupp.single G 1)
  rw [show ψ (φ (netClass k σ (Finsupp.single G 1))) =
    φ (netClass k σ (Finsupp.single G 1)) • netClass k σ
        (Finsupp.single (ColouredGraph.empty σ U) 1) from rfl]
  obtain ⟨g, hg, hs⟩ := hex G.support (isCompact_support G) (support_subset_part G)
  obtain ⟨c, hc⟩ := exists_hasValue_of_support_subset hg G hs
  exact (netClass_eq_smul_of_hasValue hg G (hs.trans (image_mono openUnitSquare_subset))
    _ hc (hφ G g c hg hs hc)).symm

/-- **An inclusion of parts exhausted by discs is an isomorphism**, for example that of a smaller
disc into a larger one or into the plane. -/
theorem inclusion_bijective [T2Space S] (hk : Function.Bijective (algebraMap k (End (𝟙_ C))))
    {U' : Set S}
    (hex : ∀ K, IsCompact K → K ⊆ U → ∃ g, IsEmbeddedDisc σ U g ∧ K ⊆ g '' openUnitSquare)
    (hex' : ∀ K, IsCompact K → K ⊆ U' → ∃ g, IsEmbeddedDisc σ U' g ∧ K ⊆ g '' openUnitSquare)
    (hU : U ⊆ U') : Function.Bijective (inclusion k (C := C) σ hU) := by
  obtain ⟨e, he, -⟩ := exists_netSpace_equiv (k := k) (C := C) (σ := σ) hk hex
  obtain ⟨e', he', -⟩ := exists_netSpace_equiv (k := k) (C := C) (σ := σ) hk hex'
  have key : inclusion k (C := C) σ hU = e'.symm.toLinearMap ∘ₗ e.toLinearMap := by
    refine (LinearMap.cancel_right e.symm.surjective).1 (LinearMap.ext_ring ?_)
    have h1 : e.symm 1 = netClass k σ (Finsupp.single (ColouredGraph.empty σ U) 1) :=
        e.symm_apply_eq.2 he.symm
    have h1' : e'.symm 1 = netClass k σ (Finsupp.single (ColouredGraph.empty σ U') 1) :=
        e'.symm_apply_eq.2 he'.symm
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, h1, he, h1']
    exact inclusion_netClass hU _
  rw [key]
  exact e'.symm.bijective.comp e.bijective

/-- **The string nets of the interior of a disc are the field.** -/
theorem exists_netSpace_openDisc_equiv [T2Space S]
    (hk : Function.Bijective (algebraMap k (End (𝟙_ C)))) (hd : IsEmbeddedDisc σ univ h) :
    ∃ e : NetSpace k C σ (h '' openUnitSquare) ≃ₗ[k] k,
      e (netClass k σ (Finsupp.single (ColouredGraph.empty σ (h '' openUnitSquare)) 1)) = 1 ∧
      ∀ (G : ColouredGraph C σ (h '' openUnitSquare)) (g : ℂ → S) (c : 𝟙_ C ⟶ 𝟙_ C),
        IsEmbeddedDisc σ (h '' openUnitSquare) g → G.support ⊆ g '' openUnitSquare →
          HasValue G.toGraphData g unitSquare [] c → c = e (netClass k σ (Finsupp.single G 1)) •
              𝟙 (𝟙_ C) :=
  exists_netSpace_equiv hk fun _ hK hKU => exists_disc_inside hd hK hKU

/-- **The string nets of the plane are the field** (Example 3.3), for an orientation of the plane
in which the affine maps of positive determinant are discs. -/
theorem exists_netSpace_plane_equiv (hk : Function.Bijective (algebraMap k (End (𝟙_ C))))
    (τ : SurfaceOrientation ℂ) (hτ : ∀ A : ℂ →ᵃ[ℝ] ℂ, 0 < LinearMap.det A.linear →
      IsEmbeddedDisc τ univ A) :
    ∃ e : NetSpace k C τ univ ≃ₗ[k] k,
      e (netClass k τ (Finsupp.single (ColouredGraph.empty τ univ) 1)) = 1 ∧
      ∀ (G : ColouredGraph C τ univ) (g : ℂ → ℂ) (c : 𝟙_ C ⟶ 𝟙_ C),
        IsEmbeddedDisc τ univ g → G.support ⊆ g '' openUnitSquare →
          HasValue G.toGraphData g unitSquare [] c →
            c = e (netClass k τ (Finsupp.single G 1)) • 𝟙 (𝟙_ C) := by
  refine exists_netSpace_equiv hk fun K hK _ => ?_
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
  let r : ℝ := |R| + 1
  have hr : 0 < r := by positivity
  let A : ℂ →ᵃ[ℝ] ℂ := ((2 * r) • LinearMap.id).toAffineMap +
    AffineMap.const ℝ ℂ (r • (⟨-1, -1⟩ : ℂ))
  refine ⟨A, hτ A (by simp [A]; positivity), fun x hx => ?_⟩
  have hx' := hR hx
  rw [mem_closedBall_zero_iff] at hx'
  have h1 := abs_le.1 ((Complex.abs_re_le_norm x).trans hx')
  have h2 := abs_le.1 ((Complex.abs_im_le_norm x).trans hx')
  have hR' := le_abs_self R
  refine ⟨⟨(x.re + r) / (2 * r), (x.im + r) / (2 * r)⟩, ⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_⟩
  · exact div_pos (by linarith [h1.1]) (by linarith)
  · exact (div_lt_one (by linarith)).2 (by linarith [h1.2])
  · exact div_pos (by linarith [h2.1]) (by linarith)
  · exact (div_lt_one (by linarith)).2 (by linarith [h2.2])
  · apply Complex.ext <;> simp [A] <;> field_simp <;> ring

end BordismPresentation.StringNets
