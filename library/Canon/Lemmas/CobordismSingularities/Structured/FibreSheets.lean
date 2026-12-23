import Canon.Bordism.Higher.FrameRestriction
import Canon.Lemmas.CobordismSingularities.Structured.FiniteCovering
import Canon.Lemmas.CobordismSingularities.Structured.LengthZero
import Mathlib.Topology.Homotopy.Lifting

/-!
# The sheets of a datum of length one along a family of frames

A datum of length one is a finite covering of the singular labels.  Over an extended simplex of
frames, which is simply connected, the covering splits: the fibres are the values of finitely many
continuous sections, and the structures on a sheet are a continuous family of isomorphisms.

## Main results

* `StructuredSingularityDatum.exists_sheets`: the sheets.
* `StructuredSingularityDatum.exists_sheetValues`: the structures on the sheets.
-/

open Bundle HigherBord

open scoped Topology

namespace CobordismSingularities

/-- The directions of a link of codimension one are all directions, linearly. -/
theorem exists_linkDirection_equiv {n : ℕ} (hn : 0 < n) :
    ∃ D : (ℝ × EuclideanSpace ℝ (Fin (n - (0 + 1)))) ≃ₗ[ℝ] (Fin n → ℝ),
      ∀ b v, D (b, v) = linkDirection n 0 b v := by
  let L : (ℝ × EuclideanSpace ℝ (Fin (n - (0 + 1)))) →ₗ[ℝ] (Fin n → ℝ) :=
    { toFun := fun p => linkDirection n 0 p.1 p.2
      map_add' := fun p q => by
        funext c
        simp only [linkDirection, Prod.fst_add, Prod.snd_add, Pi.add_apply]
        split_ifs <;> simp
      map_smul' := fun c p => by
        funext d
        simp only [linkDirection, Prod.smul_fst, Prod.smul_snd, RingHom.id_apply, Pi.smul_apply]
        split_ifs <;> simp }
  refine ⟨LinearEquiv.ofBijective L ⟨fun p q h => ?_, fun d => ?_⟩, fun b v => rfl⟩
  · obtain ⟨h1, h2⟩ := linkDirection_inj hn h
    exact Prod.ext h1 h2
  · obtain ⟨b, v, hd⟩ := exists_linkDirection_zero d
    exact ⟨(b, v), hd⟩

/-- A stratum without corners followed by a continuous family, over the parameters, of fibrewise
isomorphisms of bundles is a stratum. -/
theorem IsBundleStratum.post {n j l m : ℕ} {K : Fin n → ℕ} {B B' : Type} [TopologicalSpace B]
    [TopologicalSpace B'] {E : B → Type} {E' : B' → Type}
    [∀ b, AddCommGroup (E b)] [∀ b, Module ℝ (E b)] [∀ b, TopologicalSpace (E b)]
    [∀ b, AddCommGroup (E' b)] [∀ b, Module ℝ (E' b)] [∀ b, TopologicalSpace (E' b)]
    [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin (n - j))) E)]
    [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin (n - j))) E')]
    [FiberBundle (EuclideanSpace ℝ (Fin (n - j))) E]
    [VectorBundle ℝ (EuclideanSpace ℝ (Fin (n - j))) E]
    [FiberBundle (EuclideanSpace ℝ (Fin (n - j))) E']
    [VectorBundle ℝ (EuclideanSpace ℝ (Fin (n - j))) E']
    {I : ∀ d : Fin n, IntSimplex (K d) l}
    {G : Fin m → Set (GraphInf (EuclideanSpace ℝ (Fin (n - j))) E n l)}
    (h : IsBundleStratum 0 I G)
    {Φ : ExtSimplex l × TotalSpace (EuclideanSpace ℝ (Fin (n - j))) E →
      TotalSpace (EuclideanSpace ℝ (Fin (n - j))) E'} (hΦ : IsFibrewiseIso Φ) :
    IsBundleStratum 0 I fun β => GraphInf.post Φ '' G β := by
  obtain ⟨⟨r, hr⟩, hdisj⟩ := (isBundleStratum_zero_iff _ _).1 h
  refine (isBundleStratum_zero_iff _ _).2 ⟨⟨r, fun β => ?_⟩, fun β β' hne => ?_⟩
  · obtain ⟨σ, hI, hG⟩ := hr β
    obtain ⟨τ, hτI, -, hτG⟩ := σ.exists_postcomp hΦ
    exact ⟨τ, hτI.trans hI, hτG.trans (congrArg _ hG)⟩
  · have := hdisj hne
    rwa [Function.onFun, ← GraphInf.support_image_post Φ, ← GraphInf.support_image_post Φ] at this

namespace StructuredSingularityDatum

variable {l n m : ℕ} (X : StructuredSingularityDatum n 1)

/-- In length one the vectors of the fibres are zero. -/
theorem linkVectors_snd_eq_zero {x : (X.bundle (Fin.succ (0 : Fin 1))).Base} {v : PointVector}
    (h : (x, v) ∈ X.toStructuredShape.linkVectors 0 0) : v.2 = 0 := by
  obtain ⟨⟨⟨e, p⟩, y⟩, hz, he⟩ := h
  obtain ⟨-, rfl⟩ := Prod.ext_iff.1 he
  exact X.link_vector_eq_zero hz

/-- Over a family of frames the fibres are the values of finitely many continuous sections, the
sheets of a covering of the extended simplex. -/
theorem exists_sheets (β : C(ExtSimplex l, X.TopFrame)) :
    ∃ (m : ℕ) (e : Fin m → C(ExtSimplex l, ℕ → ℝ)),
      (∀ s, Function.Injective fun a => e a s) ∧
      ∀ s (v : PointVector), ((β s).proj, v) ∈ X.toStructuredShape.linkVectors 0 0 ↔
        ∃ a, v = (e a s, 0) := by
  have : ContractibleSpace (ExtSimplex l) := (ExtendedSimplex.chart l).contractibleSpace
  have : LocallyPathConnectedSpace (ExtSimplex l) :=
    (ExtendedSimplex.chart l).isOpenEmbedding.locallyPathConnectedSpace
  let f : C(ExtSimplex l, (X.bundle (Fin.succ (0 : Fin 1))).Base) :=
    ⟨fun s => (β s).proj, OrthonormalFrameB.continuous_proj.comp β.continuous⟩
  let s₀ : ExtSimplex l := ExtSimplex.vertex 0
  choose G hG hu using fun s (y : X.linkPointsAt (f s)) =>
    X.isCoveringMap_linkPoints.existsUnique_continuousMap_lifts f s ⟨(f s, y.1), y.2⟩ rfl
  have hfst : ∀ s y t, (G s y t).1.1 = f t := fun s y t => congrFun (hG s y).2 t
  have := (X.finite_linkPointsAt (f s₀)).to_subtype
  let i := (Finite.equivFin (X.linkPointsAt (f s₀))).symm
  refine ⟨_, fun a => ⟨fun s => (G s₀ (i a) s).1.2,
    continuous_snd.comp (continuous_subtype_val.comp (G s₀ (i a)).continuous)⟩,
    fun s a b hab => i.injective (Subtype.ext ?_), fun s v => ⟨fun hv => ?_, ?_⟩⟩
  · let p := G s₀ (i a) s
    have hp : p.1.2 ∈ X.linkPointsAt (f s) := by
      have := p.2
      rwa [← hfst s₀ (i a) s]
    have h : ∀ c, (G s₀ (i c) s).1.2 = p.1.2 → G s₀ (i c) = G s ⟨p.1.2, hp⟩ := fun c hc =>
      hu s ⟨p.1.2, hp⟩ _ ⟨Subtype.ext (Prod.ext (hfst _ _ _) hc), (hG s₀ (i c)).2⟩
    have h' := DFunLike.congr_fun ((h a rfl).trans (h b hab.symm).symm) s₀
    rw [(hG s₀ (i a)).1, (hG s₀ (i b)).1] at h'
    exact congrArg (fun q : X.linkPoints => q.1.2) h'
  · have h0 := X.linkVectors_snd_eq_zero hv
    have hy : v.1 ∈ X.linkPointsAt (f s) := by
      show ((β s).proj, (v.1, (0 : ℕ → ℝ))) ∈ X.toStructuredShape.linkVectors 0 0
      rwa [← h0]
    let H := G s ⟨v.1, hy⟩
    have hH : (H s₀).1.2 ∈ X.linkPointsAt (f s₀) := by
      have := (H s₀).2
      rwa [← hfst s ⟨v.1, hy⟩ s₀]
    obtain ⟨a, ha⟩ := i.surjective ⟨_, hH⟩
    have h := hu s₀ ⟨_, hH⟩ H ⟨Subtype.ext (Prod.ext (hfst _ _ _) rfl), (hG s ⟨v.1, hy⟩).2⟩
    refine ⟨a, Prod.ext ?_ h0⟩
    show v.1 = (G s₀ (i a) s).1.2
    rw [ha, ← h]
    exact (congrArg (fun q : X.linkPoints => q.1.2) (hG s ⟨v.1, hy⟩).1).symm
  · rintro ⟨a, rfl⟩
    have := (G s₀ (i a) s).2
    show ((β s).proj, ((G s₀ (i a) s).1.2, (0 : ℕ → ℝ))) ∈ X.toStructuredShape.linkVectors 0 0
    rwa [← show (G s₀ (i a) s).1.1 = (β s).proj from hfst _ _ _]

/-- Near every label the fibres lie in finitely many coordinates. -/
theorem exists_isOpen_linkVectors (x₀ : (X.bundle (Fin.succ (0 : Fin 1))).Base) :
    ∃ (U : Set (X.bundle (Fin.succ (0 : Fin 1))).Base) (r : ℕ), IsOpen U ∧ x₀ ∈ U ∧
      ∀ x ∈ U, ∀ v, (x, v) ∈ X.toStructuredShape.linkVectors 0 0 →
        ∃ e : Fin r → ℝ, v.1 = extendZero r e := by
  obtain ⟨U, r, -, hU, hx₀, -, htriv, -⟩ := (X.isLinkBundle 0).2.2.2 x₀
  obtain ⟨h, g, -, -, hinv, ψ, -, hr⟩ := htriv 0
  refine ⟨U, r, hU, hx₀, fun x hx v hv => ?_⟩
  obtain ⟨h1, h2⟩ := (hinv x hx).2 v hv
  obtain ⟨e, u, -, h3⟩ := hr x hx _ h1
  exact ⟨ψ x e, congrArg Prod.fst (h2.symm.trans h3)⟩

/-- Along a family of frames the values of the fibres on a sheet are a continuous family of linear
isomorphisms of the directions of the box with the fibres of the regular bundle. -/
theorem exists_sheetValues (β : C(ExtSimplex l, X.TopFrame)) {e : Fin m → C(ExtSimplex l, ℕ → ℝ)}
    (he : ∀ a s, ((β s).proj, ((e a s, 0) : PointVector)) ∈ X.toStructuredShape.linkVectors 0 0) :
    ∃ Φ : ExtSimplex l × TotalSpace (EuclideanSpace ℝ (Fin n))
        (Trivial (WithDiscreteTopology (Fin m)) (EuclideanSpace ℝ (Fin n))) → (X.bundle 0).Total,
      IsFibrewiseIso Φ ∧ ∀ s a b v y,
        (((e a s, 0), (b, (⟨(β s).proj, (β s).basis.repr.symm v⟩ : X.topBundle.Total))), y) ∈
          X.link 0 0 ↔ y = Φ (s, ⟨WithTopology.toTopology ⊥ a,
            (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm (linkDirection n 0 b v)⟩) := by
  obtain ⟨f, E, hf, hlink⟩ := X.exists_label_equiv
  obtain ⟨F, hF, hlinkF⟩ := (X.isLinkBundle 0).1 0
  obtain ⟨D, hD⟩ := exists_linkDirection_equiv ((0 : Fin 1).isLt.trans_le X.length_le)
  let pt : ExtSimplex l → Fin m → X.linkPoints := fun s a => ⟨((β s).proj, e a s), he a s⟩
  let N : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] ℝ × EuclideanSpace ℝ (Fin (n - (0 + 1))) :=
    (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).trans D.symm
  let Ψ : ∀ (s : ExtSimplex l) (c : WithDiscreteTopology (Fin m)),
      EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] (X.bundle 0).Fiber (f (pt s c.ofTopology)) := fun s c =>
    N.trans (((LinearEquiv.refl ℝ ℝ).prodCongr (β s).basis.repr.symm.toLinearEquiv).trans
      (E (pt s c.ofTopology)))
  let q : ExtSimplex l → Fin m → EuclideanSpace ℝ (Fin n) →
      PointVector × (ℝ × X.topBundle.Total) := fun s a w =>
    ((e a s, 0), ((N w).1, ⟨(β s).proj, (β s).basis.repr.symm (N w).2⟩))
  have hmem : ∀ s (c : WithDiscreteTopology (Fin m)) w, (q s c.ofTopology w,
      (⟨f (pt s c.ofTopology), Ψ s c w⟩ : (X.bundle 0).Total)) ∈ X.link 0 0 := by
    intro s c w
    rw [hlink]
    exact ⟨⟨pt s c.ofTopology, ((N w).1, (β s).basis.repr.symm (N w).2)⟩, rfl⟩
  have huniq : ∀ {p} {y y' : (X.bundle 0).Total},
      (p, y) ∈ X.link 0 0 → (p, y') ∈ X.link 0 0 → y = y' := by
    intro p y y' h h'
    rw [show X.link 0 0 = _ from hlinkF] at h h'
    obtain ⟨u, hu⟩ := h
    obtain ⟨u', hu'⟩ := h'
    obtain rfl : u = u' := Subtype.ext
      ((congrArg Prod.fst hu).trans (congrArg Prod.fst hu').symm)
    exact (congrArg Prod.snd hu).symm.trans (congrArg Prod.snd hu')
  have hN : ∀ b v, N ((WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm (linkDirection n 0 b v)) =
      (b, v) := fun b v => by
    simp only [N, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
    rw [← hD, LinearEquiv.symm_apply_apply]
  have hq : ∀ a, Continuous fun p : ExtSimplex l × EuclideanSpace ℝ (Fin n) => q p.1 a p.2 := by
    intro a
    have hNc : Continuous N := N.toLinearMap.continuous_of_finiteDimensional
    refine (((e a).continuous.comp continuous_fst).prodMk continuous_const).prodMk
      ((continuous_fst.comp (hNc.comp continuous_snd)).prodMk ?_)
    exact (isFibrewiseIso_frameTotal β).1.comp (continuous_fst.prodMk
      ((Trivial.homeomorphProd PUnit (EuclideanSpace ℝ _)).symm.continuous.comp
        ((continuous_const (y := PUnit.unit)).prodMk
          (continuous_snd.comp (hNc.comp continuous_snd)))))
  refine ⟨fun p => ⟨f (pt p.1 p.2.proj.ofTopology), Ψ p.1 p.2.proj p.2.snd⟩,
    ⟨?_, fun s c => f (pt s c.ofTopology), Ψ, ?_, fun p => rfl⟩, fun s a b v y => ?_⟩
  · have h : Continuous fun p : WithDiscreteTopology (Fin m) ×
        (ExtSimplex l × EuclideanSpace ℝ (Fin n)) =>
        (⟨f (pt p.2.1 p.1.ofTopology), Ψ p.2.1 p.1 p.2.2⟩ : (X.bundle 0).Total) := by
      refine continuous_prod_of_discrete_left.2 fun c => ?_
      refine (hF.comp ((hq c.ofTopology).subtype_mk fun p => ⟨_, hmem p.1 c p.2, rfl⟩)).congr
        fun p => huniq ?_ (hmem p.1 c p.2)
      rw [show X.link 0 0 = _ from hlinkF]
      exact ⟨⟨q p.1 c.ofTopology p.2, _, hmem p.1 c p.2, rfl⟩, rfl⟩
    have h' := (Trivial.homeomorphProd (WithDiscreteTopology (Fin m))
      (EuclideanSpace ℝ (Fin n))).continuous.comp (continuous_snd (X := ExtSimplex l))
    exact h.comp ((continuous_fst.comp h').prodMk (continuous_fst.prodMk (continuous_snd.comp h')))
  · refine continuous_prod_of_discrete_right.2 fun c => hf.comp (Continuous.subtype_mk
      ((OrthonormalFrameB.continuous_proj.comp β.continuous).prodMk (e c.ofTopology).continuous) _)
  · have h := hmem s (WithTopology.toTopology ⊥ a)
      ((WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm (linkDirection n 0 b v))
    simp only [q, hN] at h
    exact ⟨fun h' => huniq h' h, fun h' => h' ▸ h⟩

end StructuredSingularityDatum

end CobordismSingularities
