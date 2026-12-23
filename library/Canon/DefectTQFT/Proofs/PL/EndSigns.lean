/-
The boundary of the signs of a triangulated bordism at the simplices of its ends.
-/
import Canon.DefectTQFT.Orbifold.Triangulation
import Canon.Lemmas.Bordism.FundamentalCycleRel
import Canon.DefectTQFT.Proofs.PL.Chains.SignOrientation
import Canon.Lemmas.DefectTQFT.Orbifold.DiscreteChains
import Canon.Lemmas.Manifold.RealFundamentalClass
import Canon.Lemmas.Triangulation.BoundarySigns

/-!
# The signs at the ends of a triangulated bordism

The boundary of a fundamental cycle of a bordism is a fundamental cycle of the target minus one of
the source, both carried into the bordism. For the signs of a triangulated bordism this says that
the simplicial boundary of the signs takes at each top simplex of the target its sign, and at each
top simplex of the source the opposite of its sign.

* `DefectTQFT.BordismTriangulation.finsum_push_inVertex`: the source.
* `DefectTQFT.BordismTriangulation.finsum_push_outVertex`: the target.
-/

open Finset Function AlgebraicTopology CategoryTheory Simplicial Opposite
open Canon.Stellar (push)
open scoped Manifold ContDiff

noncomputable section

namespace DefectTQFT

variable {m : ℕ} {X Y S S' : BordismB.ClosedOrientedManifold m} {W : BordismB X Y}

/-- **The coefficient at a simplex of an end.** If the boundary of a signed chain of a bordism is
`e` times a fundamental cycle of an end plus a chain off that end, then the boundary of the signs
at a simplex of the end is `e` times the sign of that simplex. -/
theorem finsum_push_of_boundary_eq {T : TriangulationB W.carrier}
    {ε : T.Simplex (m + 1) → ℤˣ} (τ : OrderedTriangulation S) {j : C(S.carrier, W.carrier)}
    (hj : Injective j) {j' : C(S'.carrier, W.carrier)} (hdisj : ∀ a b, j a ≠ j' b)
    {y : singularChain S.carrier m} (hy : Manifold.IsFundamentalCycle S.orientation y)
    {y' : singularChain S'.carrier m} {e : ℤ}
    (hbd : singularChainBoundary W.carrier (m + 1) (T.signedChain ε) =
      e • singularChainPush m j y + singularChainPush m j' y')
    {ι : Fin τ.toTriangulation.numVertices → Fin T.numVertices} (hι : StrictMono ι)
    (hmem : ∀ s ∈ τ.toTriangulation.faces, s.image ι ∈ T.faces)
    (happly : ∀ (z : τ.toTriangulation.complex.stdRealization) (z' : T.complex.stdRealization),
      (∀ v, (z' : Fin T.numVertices → ℝ) (ι v) =
        (z : Fin τ.toTriangulation.numVertices → ℝ) v) →
      T.toHomeomorph z' = j (τ.toTriangulation.toHomeomorph z))
    {V : Type*} (φ : Fin T.numVertices ↪ V) (r : τ.toTriangulation.Simplex m) :
    ∑ᶠ v, push φ (signedTuples T ε) (Fin.cons v (φ ∘ ι ∘ r.vertex)) =
      e * (τ.sign r : ℤ) := by
  classical
  let t : T.Simplex m :=
    ⟨r.1.image ι, hmem _ r.2.1, by rw [card_image_of_injective _ hι.injective]; exact r.2.2⟩
  have hv : (t.vertex : Fin (m + 1) → Fin T.numVertices) = ι ∘ r.vertex :=
    (orderEmbOfFin_unique t.2.2
      (fun i => mem_image_of_mem ι (orderEmbOfFin_mem r.1 r.2.2 i))
      (hι.comp r.vertex.strictMono)).symm
  have hts : ∀ q, t.toSingular q = j (r.toSingular q) := fun q => by
    refine happly _ _ fun v => ?_
    show (stdSimplex.map t.vertex q : Fin T.numVertices → ℝ) (ι v) =
      (stdSimplex.map r.vertex q : Fin τ.toTriangulation.numVertices → ℝ) v
    rw [stdSimplex.map_coe, stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply,
      FunOnFinite.linearMap_apply_apply, hv]
    exact Finset.sum_congr (Finset.filter_congr fun k _ => by simp [hι.injective.eq_iff])
      fun _ _ => rfl
  have hpush : singularSimplexMap m j r.toSSet = t.toSSet :=
    SingularSimplex.ext_toMap fun q => by
      rw [toMap_singularSimplexMap, TriangulationB.Simplex.toMap_toSSet,
        TriangulationB.Simplex.toMap_toSSet]
      exact (hts q).symm
  -- the coefficient at the simplex
  set c : ℤ := ∑ s : T.Simplex (m + 1), ∑ i : Fin (m + 2),
    (if s.face i = t then (-1) ^ (i : ℕ) * ((ε s : ℤˣ) : ℤ) else 0) with hc
  have hfs : ∑ᶠ v, push φ (signedTuples T ε) (Fin.cons v (φ ∘ ι ∘ r.vertex)) = c := by
    have h := finsum_push_signedTuples_cons (φ := φ) (ε := ε) t 1
    simpa [hv, ← hc] using h
  rw [hfs]
  let b : stdSimplex ℝ (Fin (m + 1)) := stdSimplex.barycenter
  have hb : ∀ i, b i ≠ 0 := fun i => by
    show b.1 i ≠ 0
    simp [b, stdSimplex.barycenter_apply, Nat.cast_add_one_ne_zero]
  set x : S.carrier := r.toSingular b with hx
  -- the boundary is the simplex off that point of the end
  set D : singularChain W.carrier m := singularChainBoundary W.carrier (m + 1) (T.signedChain ε)
  have hD : D = e • singularChainPush m j y + singularChainPush m j' y' := hbd
  have hsum : D = ∑ t' : T.Simplex m, Finsupp.single t'.toSSet (∑ s : T.Simplex (m + 1),
      ∑ i : Fin (m + 2), if s.1.erase (s.vertex i) = t'.1 then (-1) ^ (i : ℕ) *
        ((ε s : ℤˣ) : ℤ) else 0) :=
    TriangulationB.singularChainBoundary_signedChain ε
  have hrest : D - Finsupp.single t.toSSet c ∈ singularChainsIn W.carrier {j x}ᶜ m := by
    rw [hsum, ← Finset.add_sum_erase _ _ (mem_univ t),
      show (∑ s : T.Simplex (m + 1), ∑ i : Fin (m + 2),
        if s.1.erase (s.vertex i) = t.1 then (-1) ^ (i : ℕ) * ((ε s : ℤˣ) : ℤ) else 0) = c from
      sum_congr rfl fun s _ => sum_congr rfl fun i _ =>
        if_congr (by rw [Subtype.ext_iff]; rfl) rfl rfl, add_sub_cancel_left]
    refine Submodule.sum_mem _ fun t' ht' => single_mem_singularChainsIn_of_forall_mem t'.toSSet
      (fun q => Set.mem_compl_singleton_iff.2 fun hq => (mem_erase.1 ht').1 ?_) _
    rw [TriangulationB.Simplex.toMap_toSSet] at hq
    exact TriangulationB.Simplex.eq_of_toSingular_eq hb (hq.trans (hts b).symm)
  have hother : singularChainPush m j' y' ∈ singularChainsIn W.carrier {j x}ᶜ m := by
    refine (mem_singularChainsIn_iff _).2 fun σ hσ q hq => ?_
    obtain ⟨σ', -, rfl⟩ := mem_image.1 (Finsupp.mapDomain_support hσ)
    rw [toMap_singularSimplexMap] at hq
    exact hdisj x _ hq.symm
  have hlift : e • y - Finsupp.single r.toSSet c ∈ singularChainsIn S.carrier {x}ᶜ m := by
    have hW : singularChainPush m j (e • y - Finsupp.single r.toSSet c) ∈
        singularChainsIn W.carrier {j x}ᶜ m := by
      rw [map_sub, map_smul, singularChainPush_single, hpush,
        show e • singularChainPush m j y - Finsupp.single t.toSSet c =
          D - Finsupp.single t.toSSet c - singularChainPush m j' y' by rw [hD]; abel]
      exact Submodule.sub_mem _ hrest hother
    refine (mem_singularChainsIn_iff _).2 fun σ hσ q hq => ?_
    refine (mem_singularChainsIn_iff _).1 hW (singularSimplexMap m j σ) ?_ q ?_
    · rw [Finsupp.mem_support_iff] at hσ ⊢
      rwa [singularChainPush, Finsupp.lmapDomain_apply,
        Finsupp.mapDomain_apply (singularSimplexMap_injective m hj)]
    · rw [toMap_singularSimplexMap]
      exact congrArg j hq
  -- both chains represent the orientation at the point
  have hxi : (𝓡 m).IsInteriorPoint x := BoundarylessManifold.isInteriorPoint
  have hyr : HomologousRel {x}ᶜ y (Finsupp.single r.toSSet (τ.sign r : ℤ)) :=
    (Manifold.IsLocalCycleAt.homologousRel hy.1 hxi (hy.2.2 x hxi)
      (τ.isFundamentalCycle.2.2 x hxi)).trans
      (TriangulationB.homologousRel_signedChain_single τ.sign r hb).symm
  have h0 : HomologousRel {x}ᶜ (Finsupp.single r.toSSet (c - e * (τ.sign r : ℤ))) 0 := by
    have h₁ : HomologousRel {x}ᶜ (Finsupp.single r.toSSet c) (e • y) :=
      .of_sub (.of_mem hlift)
    have h₂ := (h₁.trans (hyr.zsmul e)).add
      (HomologousRel.refl {x}ᶜ (-Finsupp.single r.toSSet (e * (τ.sign r : ℤ))))
    rw [Finsupp.smul_single, smul_eq_mul, add_neg_cancel] at h₂
    rwa [Finsupp.single_sub, sub_eq_add_neg]
  refine sub_eq_zero.1 ?_
  cases m with
  | zero =>
    have : DiscreteTopology S.carrier :=
      ChartedSpace.discreteTopology (EuclideanSpace ℝ (Fin 0)) S.carrier
    exact eq_zero_of_homologousRel_zero_of_discrete
      (by rw [TriangulationB.Simplex.toMap_toSSet]) h0
  | succ d =>
    by_contra hN
    refine Manifold.IsLocalCycleAt.zsmul_not_homologousRel_zero finrank_euclideanSpace_fin hxi
      (hy.2.2 x hxi) (mul_ne_zero hN (τ.sign r).ne_zero) ((hyr.zsmul _).trans ?_)
    rwa [Finsupp.smul_single, smul_eq_mul, mul_assoc, ← Units.val_mul, Int.units_mul_self,
      Units.val_one, mul_one]

variable {τ₁ : OrderedTriangulation X} {τ₂ : OrderedTriangulation Y} {V : Type*}

/-- **The signs at the source.** The boundary of the signs of a triangulated bordism takes at
each top simplex of the source the opposite of its sign. -/
theorem BordismTriangulation.finsum_push_inVertex (t : BordismTriangulation W τ₁ τ₂)
    (φ : Fin t.toTriangulation.numVertices ↪ V) (r : τ₁.toTriangulation.Simplex m) :
    ∑ᶠ v, push φ (signedTuples t.toTriangulation t.sign)
      (Fin.cons v (φ ∘ t.inVertex ∘ r.vertex)) = -(τ₁.sign r : ℤ) := by
  obtain ⟨y, y', hy, -, hbd⟩ := W.exists_isFundamentalCycle_ends t.isFundamentalCycle
  rw [← neg_one_mul]
  exact finsum_push_of_boundary_eq τ₁ W.isClosedEmbedding_inCollar_zero.injective
    (j' := W.outEnd) (fun a b => W.inCollar_ne_outCollar _ _) hy
    (by rw [hbd, neg_one_smul]; exact sub_eq_neg_add _ _)
    t.strictMono_inVertex t.inVertex_mem
    (fun z z' hz => t.inVertex_apply z z' _ (Manifold.halfLineCoord_mk_of_nonneg le_rfl) hz) φ r

/-- **The signs at the target.** The boundary of the signs of a triangulated bordism takes at
each top simplex of the target its sign. -/
theorem BordismTriangulation.finsum_push_outVertex (t : BordismTriangulation W τ₁ τ₂)
    (φ : Fin t.toTriangulation.numVertices ↪ V) (r : τ₂.toTriangulation.Simplex m) :
    ∑ᶠ v, push φ (signedTuples t.toTriangulation t.sign)
      (Fin.cons v (φ ∘ t.outVertex ∘ r.vertex)) = (τ₂.sign r : ℤ) := by
  obtain ⟨y, y', -, hy', hbd⟩ := W.exists_isFundamentalCycle_ends t.isFundamentalCycle
  rw [← one_mul (τ₂.sign r : ℤ)]
  exact finsum_push_of_boundary_eq τ₂ W.isClosedEmbedding_outCollar_zero.injective
    (j' := W.inEnd) (y' := -y) (fun a b (h : W.outCollar _ = W.inCollar _) => W.inCollar_ne_outCollar _ _ h.symm) hy'
    (by rw [hbd, one_smul, map_neg, sub_eq_add_neg])
    t.strictMono_outVertex t.outVertex_mem
    (fun z z' hz => t.outVertex_apply z z' _ (Manifold.halfLineCoord_mk_of_nonneg le_rfl) hz) φ r

end DefectTQFT
