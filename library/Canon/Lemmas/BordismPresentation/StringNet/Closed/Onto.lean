import Canon.Lemmas.BordismPresentation.StringNet.Cells.ChartDisc
import Canon.Lemmas.BordismPresentation.StringNet.Closed.Agreement
import Canon.Lemmas.BordismPresentation.StringNet.Invariance.Generic
import Canon.Lemmas.BordismPresentation.StringNet.Invariance.Link
import Canon.Lemmas.BordismPresentation.StringNet.Invariance.Local
import Canon.Lemmas.BordismPresentation.StringNet.Normal.Affine
import Canon.Lemmas.BordismPresentation.StringNet.Surgery.Avoid
import Canon.Lemmas.BordismPresentation.StringNet.Value.Congr
import Canon.Lemmas.BordismPresentation.StringNet.Value.Exists

/-!
# String nets of a surface avoid finitely many points

Every string net of a surface comes from the surface without finitely many points:
in a small disc round such a point a graph is replaced by a vertex with straight legs that miss
the points, and a graph that misses them is a graph in the complement.

## Main results

* `BordismPresentation.StringNets.IsLocalIn.exists_eq_of_finite`: graphs that avoid the points.
* `BordismPresentation.StringNets.inclusion_surjective`: the inclusion of the complement of
  finitely many points is onto.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory BordismPresentation.StringNet Filter Topology
open Set hiding inclusion
open scoped Manifold

universe w s v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C] {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S} {U : Set S}

variable {k : Type w} [Field k] [Preadditive C] [Linear k C] [T2Space S]

/-- **Graphs avoid finitely many points**: a local function has its value at a graph also at one
that misses given finitely many points and agrees with it near the other fixed points. -/
theorem IsLocalIn.exists_eq_of_finite {M : Type*} [AddCommGroup M] [Module k M] {P Q : Set S}
    {f : ColouredGraph C σ univ → M} (hf : IsLocalIn k (Q \ P)ᶜ f) (hQ : Q.Finite) (hPQ : P ⊆ Q)
    (G : ColouredGraph C σ univ) :
    ∃ G' : ColouredGraph C σ univ, Disjoint G'.support P ∧ f G = f G' ∧
      ∃ K, IsClosed K ∧ Disjoint K (Q \ P) ∧ G.AgreeOutside G'.toGraphData K := by
  have hP := hQ.subset hPQ
  induction hn : (P ∩ G.support).ncard using Nat.strong_induction_on generalizing G with
  | _ n IH => ?_
  rcases (P ∩ G.support).eq_empty_or_nonempty with hempty | ⟨p, hpP, hpG⟩
  · exact ⟨G, disjoint_left.2 fun y hy hyP => (hempty ▸ ⟨hyP, hy⟩ : y ∈ (∅ : Set S)), rfl, ∅,
      isClosed_empty, empty_disjoint _, agreeOutside_self G ∅⟩
  -- a disc round the point with no other point
  have hO : (Q \ {p})ᶜ ∈ 𝓝 p := (hQ.subset sdiff_subset).isClosed.isOpen_compl.mem_nhds
    fun h => h.2 rfl
  obtain ⟨g, hgc, -, -, hdisc⟩ :=
    exists_chartDisc (σ := σ) hO isCompact_unitSquare squareCentre
  have hd : IsEmbeddedDisc σ (Q \ {p})ᶜ g := by
    simpa using hdisc (AffineMap.id ℝ ℂ) (by simp) (mapsTo_id _)
  have hd₀ : IsEmbeddedDisc σ univ g := hd.mono (subset_univ _)
  obtain ⟨b, hre, him, htr⟩ := exists_isTransverse_box (fun _ : Unit => G) hd₀
    (m := squareCentre) (s := 1 / 4) (δ := 1 / 8) (by norm_num) (by norm_num) fun y hy => by
      obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hy
      norm_num [squareCentre] at h1 h2 h3 h4
      exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  let A : ℂ →ᵃ[ℝ] ℂ := ((1 / 2 : ℝ) • LinearMap.id).toAffineMap +
    AffineMap.const ℝ ℂ (b - (1 / 2 : ℝ) • squareCentre)
  have hA : 0 < LinearMap.det A.linear := by
    simp [A]
  obtain ⟨B, hB, hBdet⟩ := exists_affineEquiv A hA
  have hBA : ⇑B = ⇑A := congrArg (fun F : ℂ →ᵃ[ℝ] ℂ => ⇑F) hB
  have hsq : ∀ y, A y ∈ centredBox b (1 / 4) ↔ y ∈ unitSquare := fun y => by
    simp only [centredBox, unitSquare, Complex.mem_reProdIm, mem_Icc, A, squareCentre]
    norm_num [Complex.real_smul, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im]
    constructor <;> rintro ⟨⟨h1, h2⟩, h3, h4⟩ <;> refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  have himage : B '' unitSquare = centredBox b (1 / 4) := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [hBA]
      exact (hsq x).2 hx
    · intro hy
      exact ⟨B.symm y, (hsq _).1 (by rwa [← hBA, B.apply_symm_apply]), B.apply_symm_apply y⟩
  have hsub : centredBox b (1 / 4) ⊆ unitSquare := fun y hy => by
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hy
    simp only [abs_lt] at hre him
    norm_num [squareCentre] at hre him
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  have hd' : IsEmbeddedDisc σ (Q \ {p})ᶜ (g ∘ A) :=
    hdisc A hA fun y hy => hsub ((hsq y).2 hy)
  obtain ⟨L₀, c₀, hv₀⟩ := exists_hasValue G hd₀ (isPiece_centredBox hsub) (htr ())
  rw [← himage] at hv₀
  have hv' := hasValue_of_image_affine B hBdet hv₀
  rw [hBA] at hv'
  obtain ⟨L, c, hv⟩ : ∃ L c, HasValue G.toGraphData (g ∘ A) unitSquare L c := ⟨_, _, hv'⟩
  clear hv'
  obtain ⟨w, hw, hwc⟩ : squareCentre ∈ A '' interior unitSquare := by
    rw [← hBA, ← (affineEquiv_frontier B unitSquare).2, himage, interior_centredBox]
    simp only [squareCentre, abs_lt] at hre him ⊢
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  have hone : ∀ x ∈ unitSquare, g (A x) ∈ P → g (A x) = p := fun x hx hxP =>
    by_contra fun hne => hd'.mapsTo hx ⟨hPQ hxP, hne⟩
  have hL : ∀ x ∈ L, g (A x.point) ∉ P := fun x hx hxP => by
    have hxf := (hasLegs_of_hasValue G (hd'.mono (subset_univ _)) hv
      isPiece_unitSquare).mem_frontier
      x hx
    have hxs := isPiece_unitSquare.frontier_subset hxf
    have := hd'.injOn hxs (interior_subset hw) ((hone _ hxs hxP).trans (by rw [← hgc, ← hwc]; rfl))
    exact hxf.2 (this ▸ hw)
  obtain ⟨G', v, z, ha, hv', -, hdisj⟩ :=
    exists_starReplace_avoid G (hd'.mono (subset_univ _)) hv hP hL c
  have hlt : P ∩ G'.support ⊂ P ∩ G.support := by
    refine (ssubset_iff_of_subset ?_).2 ⟨p, ⟨hpP, hpG⟩, fun h =>
      disjoint_left.1 hdisj ⟨h.2, ?_⟩ hpP⟩
    · rintro y ⟨hyP, hy⟩
      refine ⟨hyP, support_sdiff_subset (isCompact_unitSquare.image_of_continuousOn
        (continuousOn_disc (hd'.mono (subset_univ _)))).isClosed
        ha.2 ⟨hy, fun hyK => disjoint_left.1 hdisj ⟨hy, hyK⟩ hyP⟩⟩
    · exact ⟨w, interior_subset hw, by rw [Function.comp_apply, hwc, hgc]⟩
  obtain ⟨G'', hG'', he, K, hK, hKQ, haK⟩ :=
    IH _ (hn ▸ ncard_lt_ncard hlt (hP.subset inter_subset_left)) G' rfl
  have hdQ : IsEmbeddedDisc σ (Q \ P)ᶜ (g ∘ A) :=
    hd'.mono (compl_subset_compl.2 (sdiff_subset_sdiff_right (singleton_subset_iff.2 hpP)))
  exact ⟨G'', hG'', (hf.eq_of_hasValue hdQ hv hv' ha).trans he, (g ∘ A) '' unitSquare ∪ K,
    (isCompact_unitSquare.image_of_continuousOn (continuousOn_disc hdQ)).isClosed.union hK,
    disjoint_union_left.2 ⟨disjoint_left.2 fun _ ⟨_, hz, e⟩ hq => hdQ.mapsTo hz (e ▸ hq), hKQ⟩,
    AgreeOutside.trans (agreeOutside_mono subset_union_left ha)
      (agreeOutside_mono subset_union_right haK)⟩

/-- **The complement of finitely many points carries every string net.** -/
theorem inclusion_surjective {P : Set S} (hP : P.Finite) :
    Function.Surjective (inclusion (C := C) k σ (subset_univ Pᶜ)) := by
  rw [← LinearMap.range_eq_top, eq_top_iff]
  rintro x -
  obtain ⟨c, rfl⟩ := Submodule.mkQ_surjective _ x
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
  | single G a =>
    obtain ⟨G', hG', he, -⟩ := (isLocalIn_netClass (k := k)).mono (subset_univ _)
      |>.exists_eq_of_finite hP Subset.rfl G
    obtain ⟨H, hH⟩ := exists_graph_inter G' hP.isClosed.isOpen_compl
      (subset_compl_iff_disjoint_right.2 hG')
    have hcl : inclusion k σ (subset_univ Pᶜ)
        (netClass k σ (Finsupp.single (H.ofSubset inter_subset_right) 1)) = netClass k σ
            (Finsupp.single G 1) := by
      rw [he, ← colouredGraph_ext (G := (H.ofSubset inter_subset_right).ofSubset
        (subset_univ Pᶜ)) (G' := G') hH]
      exact inclusion_netClass _ _
    rw [← Finsupp.smul_single_one, map_smul]
    exact Submodule.smul_mem _ _ ⟨_, hcl⟩

end BordismPresentation.StringNets
