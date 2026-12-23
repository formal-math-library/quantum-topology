import Canon.Lemmas.CobordismProgram.StrictLifts.Contractible
import Canon.Lemmas.CobordismProgram.StrictLifts.FrameMap

/-!
# Lifts of Gauss maps as maps of the space of points

A structured family with a lift of its Gauss map through a tangential structure `q : Y → BO(d)` is
the family with a map of the space of its points to `Y` over `BO(d)`.  So maps of tangential
structures over `BO(d)` act on the lifts, and homotopic ones act by homotopic maps.

## Main definitions

* `CobordismProgram.StrictLifts.liftGraph q c`: the graph of the bundle map of a lift `c`.

## Main results

* `CobordismProgram.StrictLifts.isStructuredFamily_liftGraph`
-/

open Bundle CobordismProgram.Theta CobordismProgram.Topological HigherBord TopCat Topology

noncomputable section

namespace CobordismProgram.StrictLifts

variable {k l d : ℕ} {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {θ : C(X, infiniteGrassmannian d)} {Ω : Set ((Fin k → ℝ) × ExtSimplex l)}
  {G : Set (GraphInf (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ) k l)}

/-- The graph of the bundle map to `q*γ_d` that sends each vector to itself, over the map `c` of the
space of points to `Y`. -/
def liftGraph {S : Set (TotalInf k l)} (q : C(Y, infiniteGrassmannian d)) (c : S → Y) :
    Set (GraphInf (EuclideanSpace ℝ (Fin d)) (TangentialFibre q) k l) :=
  {z | ∃ hz : z.1.1 ∈ S, z.2.proj = c ⟨z.1.1, hz⟩ ∧ ⇑(TangentialFibre.vec z.2.snd) = place z.1.2}

/-- The plane of the frame of a structured family is its vertical tangent space. -/
theorem IsFrameAt.frames_eq {r : ℕ} {U : Set (ExtSimplex l)} {M : Set (Total r k l)}
    {f : verticalBundle M → TotalSpace (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ)}
    (hM : IsFamily d (Ω ∩ Prod.snd ⁻¹' U) M) (hfG : bundleGraph f = G ∩ {z | z.1.1.2.2 ∈ U})
    (x : M) {e : FrameSpace θ} (he : IsFrameAt G x.1.toInf e) : frames θ e = hM.gaussMap x := by
  refine Subtype.ext (Submodule.ext fun w ↦ ⟨fun hw ↦ ?_, ?_⟩)
  · obtain ⟨v, hv⟩ := place_surjective (k := k) w
    obtain ⟨⟨⟨x', v'⟩, hx', hv'⟩, hq⟩ := hfG.superset
      ⟨(he v _).2 ⟨⟨w, hw⟩, hv.symm, rfl⟩, (hM.mem_domain _ x.2).2⟩
    obtain rfl : x' = x := Total.toInf_injective (congrArg (fun z ↦ z.1.1) hq)
    obtain rfl : _ = v := congrArg (fun z ↦ z.1.2) hq
    exact ⟨v', hv', DFunLike.coe_injective hv⟩
  · rintro ⟨v, hv, rfl⟩
    obtain ⟨w', hw', -⟩ := (he _ _).1 (hfG.subset ⟨⟨(x.1, v), x.2, hv⟩, rfl⟩).1
    exact (DFunLike.coe_injective hw' : w'.1 = placeFinite r k v) ▸ w'.2

/-- **Lifts of the Gauss map give structured families.** -/
theorem isStructuredFamily_liftGraph {q : C(Y, infiniteGrassmannian d)}
    (hG : IsStructuredFamily (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ) d Ω G)
    {g : Points G → FrameSpace θ} (hg : ∀ x, IsFrameAt G x.1 (g x)) (c : C(Points G, Y))
    (hc : ∀ x, q (c x) = frames θ (g x)) :
    IsStructuredFamily (EuclideanSpace ℝ (Fin d)) (TangentialFibre q) d Ω (liftGraph q c) :=
  fun s ↦ by
    obtain ⟨U, hU, hs, r, M, f, hM, hf, hfG, hMG, hGM⟩ := hG.exists_points s
    have hinf : Continuous (Total.toInf : Total r k l → TotalInf k l) :=
      ((continuous_extendZero r).comp continuous_fst).prodMk continuous_snd
    obtain ⟨f', hf', h⟩ := hM.exists_isBundleMap (θ := q)
      ⟨fun x : M ↦ c ⟨x.1.toInf, hMG _ x.2⟩, c.continuous.comp
        ((hinf.comp continuous_subtype_val).subtype_mk _)⟩ fun x ↦
          (hc _).trans ((hg ⟨x.1.toInf, hMG _ x.2⟩).frames_eq hM hfG x)
    refine ⟨U, hU, hs, r, M, f', hM, hf', ?_⟩
    ext ⟨⟨y, v⟩, t⟩
    constructor
    · rintro ⟨p, hp⟩
      obtain rfl : _ = y := congrArg (fun z ↦ z.1.1) hp
      obtain rfl : _ = v := congrArg (fun z ↦ z.1.2) hp
      obtain rfl : _ = t := congrArg Prod.snd hp
      exact ⟨⟨hMG _ p.2.1, (h p).1, congrArg DFunLike.coe (h p).2⟩, (hM.mem_domain _ p.2.1).2⟩
    · rintro ⟨⟨hy, ht, hv⟩, hyU⟩
      obtain ⟨hm, hmy⟩ := hGM y hy hyU
      obtain ⟨x, hx, rfl⟩ : ∃ x, ∃ hx : x ∈ M, x.toInf = y := ⟨_, hm, hmy⟩
      have ht' : q t.proj = hM.gaussMap ⟨x, hx⟩ :=
        (congrArg q ht).trans ((hc _).trans ((hg ⟨_, hy⟩).frames_eq hM hfG ⟨x, hx⟩))
      obtain ⟨v', hv', e⟩ : TangentialFibre.vec t.snd ∈ (hM.gaussMap ⟨x, hx⟩).1 :=
        ht' ▸ TangentialFibre.vec_mem t.snd
      obtain rfl : _ = v := place_injective ((congrArg DFunLike.coe e).trans hv)
      exact ⟨⟨(x, v'), hx, hv'⟩, Prod.ext rfl (ext_total ((h _).1.trans ht.symm) ((h _).2.trans e))⟩

/-- The frames of a lift are the identity isomorphisms. -/
theorem isFrameAt_liftGraph {S : Set (TotalInf k l)} (c : S → X) (x : S) :
    IsFrameAt (liftGraph θ c) x.1 (toFrames θ (c x)) := fun v t ↦ by
  have h : ∀ w : (θ (c x)).1, TangentialFibre.vec (framePoint (toFrames θ (c x)) w).snd = w :=
    fun w ↦ congrArg (fun L : (θ (c x)).1 ≃ₗ[ℝ] (θ (c x)).1 ↦ (L.symm w : ℕ →₀ ℝ))
      (frameEquiv_toFrames θ (c x))
  constructor
  · rintro ⟨hx, ht, hv⟩
    have hw : TangentialFibre.vec t.snd ∈ (θ (c x)).1 :=
      (congrArg θ ht : θ t.proj = θ (c x)) ▸ TangentialFibre.vec_mem t.snd
    exact ⟨⟨_, hw⟩, hv, ext_total ht (h ⟨_, hw⟩).symm⟩
  · rintro ⟨w, hw, rfl⟩
    exact ⟨x.2, rfl, (congrArg DFunLike.coe (h w)).trans hw⟩

/-- **A lift of the Gauss map is a map of the space of points.** -/
theorem IsLift.exists_eq_liftGraph
    (hG : IsStructuredFamily (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ) d Ω G)
    (hl : IsLift G) : ∃ c : C(Points G, X),
      G = liftGraph θ c ∧ ∀ x, IsFrameAt G x.1 (toFrames θ (c x)) := by
  obtain ⟨g, hg⟩ := exists_frameMap hG
  let c : C(Points G, X) := ⟨fun x ↦ (g x).1.1, by fun_prop⟩
  have e : G = liftGraph θ c := by
    ext ⟨⟨x, v⟩, t⟩
    constructor
    · intro h
      have hx : x ∈ (fun z ↦ z.1.1) '' G := ⟨_, h, rfl⟩
      obtain ⟨w, -, rfl⟩ := (hg ⟨x, hx⟩ v t).1 h
      exact ⟨hx, rfl, hl _ h⟩
    · rintro ⟨hx, ht, hv⟩
      have hu : TangentialFibre.vec t.snd ∈ (θ (g ⟨x, hx⟩).1.1).1 :=
        (congrArg θ ht : θ t.proj = θ (g ⟨x, hx⟩).1.1) ▸ TangentialFibre.vec_mem t.snd
      obtain ⟨v', hv'⟩ := place_surjective (k := k) (frameEquiv θ (g ⟨x, hx⟩) ⟨_, hu⟩).1
      have e : framePoint (g ⟨x, hx⟩) (frameEquiv θ (g ⟨x, hx⟩) ⟨_, hu⟩) = t :=
        ext_total ht.symm
          (congrArg Subtype.val ((frameEquiv θ (g ⟨x, hx⟩)).symm_apply_apply ⟨_, hu⟩))
      have h : ((x, v'), t) ∈ G := (hg ⟨x, hx⟩ v' t).2 ⟨_, hv'.symm, e.symm⟩
      have e' : v' = v := place_injective ((hl _ h).symm.trans hv)
      exact e' ▸ h
  exact ⟨c, e, fun x v t ↦ (Set.ext_iff.1 e _).trans (isFrameAt_liftGraph c x v t)⟩

end CobordismProgram.StrictLifts
