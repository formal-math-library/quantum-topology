import Canon.Bordism.Higher.Structured
import Canon.Lemmas.Bordism.Higher.Calculus

/-!
# Families of bordisms from local models

A closed and bounded family over the boxes of given intervals that near each of its points
coincides with a family of bordisms is one.  In the same way a set of triples of points, vectors
and values is the graph of a framed family when near each of its points it is the graph of a
framing of a family of bordisms there.

## Main definitions

* `HigherBord.IsFramedOver σ U G`: over `U` the set `G` is the graph of a framing of `σ`.

## Main results

* `HigherBord.exists_pBordSimplex_of_local`: a family of bordisms from local models.
* `HigherBord.exists_strSimplex_of_local`: a framed family from local models.
-/

open Bundle Filter Topology

namespace HigherBord

variable {r n d l : ℕ} {k : Fin d → ℕ}

/-- Two families that coincide near a point coincide in an open subset of the ambient vector
space. -/
theorem exists_isOpen_ambient_inter_eq {M N : Set (Total r d l)} {x : Total r d l}
    (h : ∀ᶠ y in 𝓝 x, y ∈ M ↔ y ∈ N) :
    ∃ W : Set (Ambient r d l), IsOpen W ∧ x.toAmbient ∈ W ∧
      Total.toAmbient '' M ∩ W = Total.toAmbient '' N ∩ W := by
  rw [Total.isInducing_toAmbient.nhds_eq_comap, eventually_comap] at h
  obtain ⟨W, hW, hWo, hxW⟩ := eventually_nhds_iff.1 h
  refine ⟨W, hWo, hxW, ?_⟩
  ext z
  constructor
  · rintro ⟨⟨y, hy, rfl⟩, hz⟩
    exact ⟨⟨y, (hW _ hz y rfl).1 hy, rfl⟩, hz⟩
  · rintro ⟨⟨y, hy, rfl⟩, hz⟩
    exact ⟨⟨y, (hW _ hz y rfl).2 hy, rfl⟩, hz⟩

/-- Two families that coincide near a point have the same vertical tangent space there. -/
theorem verticalSpace_eq_of_eventually {M N : Set (Total r d l)} {x : Total r d l}
    (h : ∀ᶠ y in 𝓝 x, y ∈ M ↔ y ∈ N) : verticalSpace M x = verticalSpace N x := by
  obtain ⟨W, hW, hxW, hWeq⟩ := exists_isOpen_ambient_inter_eq h
  exact verticalSpace_congr_inter hW hxW hWeq

/-- A bounded family, closed in the boxes of the intervals `I`, that near each of its points
coincides with a family of bordisms with these intervals is one itself. -/
theorem exists_pBordSimplex_of_local (I : ∀ i : Fin d, IntSimplex (k i) l) {M : Set (Total r d l)}
    (hbox : ∀ x ∈ M, x.2 ∈ boxFamily I) (hbdd : Bornology.IsBounded (Prod.fst '' M))
    (hclosed : ∀ x ∈ closure M, x.2 ∈ boxFamily I → x ∈ M)
    (hloc : ∀ x ∈ M, ∃ σ : PBordSimplex r n d k l, σ.I = I ∧ ∀ᶠ y in 𝓝 x, y ∈ M ↔ y ∈ σ.M) :
    ∃ τ : PBordSimplex r n d k l, τ.I = I ∧ τ.M = M := by
  refine ⟨
    { I := I
      M := M
      subset_box := hbox
      isBounded := hbdd
      isClosed := hclosed
      proper := fun _ hK hKc => isCompact_inter_preimage_of_isBounded hbdd hclosed hK hKc
      submersion := fun x hx => ?_
      cut_submersive := fun i j x hx h1 h2 => ?_ }, rfl, rfl⟩
  · obtain ⟨σ, -, hσ⟩ := hloc x hx
    obtain ⟨W, hW, hxW, hWeq⟩ := exists_isOpen_ambient_inter_eq hσ
    exact (σ.submersion x (hσ.self_of_nhds.1 hx)).congr_inter hW hxW hWeq.symm
  · obtain ⟨σ, rfl, hσ⟩ := hloc x hx
    obtain ⟨W, hW, hxW, hWeq⟩ := exists_isOpen_ambient_inter_eq hσ
    exact (σ.cut_submersive i j x (hσ.self_of_nhds.1 hx) h1 h2).congr_inter hW hxW hWeq.symm

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Over the set `U` the triples of `G` are the graph of a framing of the family `σ`: they consist
of a point, a vertical vector there and its value, which is continuous and at every point a linear
isomorphism onto `F`. -/
def IsFramedOver (σ : PBordSimplex r n d k l) (U : Set (Total r d l))
    (G : Set (GraphInf F (Bundle.Trivial PUnit F) d l)) : Prop :=
  ∃ T : Total r d l × ((Fin r → ℝ) × (Fin d → ℝ)) → F,
    ContinuousOn T {q | q ∈ verticalBundle σ.M ∧ q.1 ∈ U} ∧
    (∀ y ∈ σ.M, y ∈ U → ∃ e : verticalSpace σ.M y ≃ₗ[ℝ] F, ∀ u, T (y, u.1) = e u) ∧
    ∀ y ∈ U, ∀ v f, ((y.toInf, v), f) ∈ G ↔
      ∃ u, (y, u) ∈ verticalBundle σ.M ∧ (extendZero r u.1, u.2) = v ∧ f = ⟨PUnit.unit, T (y, u)⟩

/-- A framing over a set is one over its subsets, and is only read over the set. -/
theorem IsFramedOver.mono {σ : PBordSimplex r n d k l} {U U' : Set (Total r d l)}
    {G G' : Set (GraphInf F (Bundle.Trivial PUnit F) d l)} (h : IsFramedOver σ U G) (hU : U' ⊆ U)
    (hG : ∀ y ∈ U', ∀ v f, ((y.toInf, v), f) ∈ G' ↔ ((y.toInf, v), f) ∈ G) :
    IsFramedOver σ U' G' := by
  obtain ⟨T, h1, h2, h3⟩ := h
  exact ⟨T, h1.mono fun q hq => ⟨hq.1, hU hq.2⟩, fun y hy hyU => h2 y hy (hU hyU),
    fun y hy v f => (hG y hy v f).trans (h3 y (hU hy) v f)⟩

/-- A set of triples `G` over a bounded family, closed in the boxes of the intervals `I`, is the
graph of a framed family with these intervals when near each point it is the graph of a framing of
a family of bordisms with these intervals. -/
theorem exists_strSimplex_of_local (I : ∀ i : Fin d, IntSimplex (k i) l)
    {G : Set (GraphInf F (Bundle.Trivial PUnit F) d l)} {M : Set (Total r d l)}
    (hG : GraphInf.support F (Bundle.Trivial PUnit F) G = Total.toInf '' M)
    (hbox : ∀ x ∈ M, x.2 ∈ boxFamily I) (hbdd : Bornology.IsBounded (Prod.fst '' M))
    (hclosed : ∀ x ∈ closure M, x.2 ∈ boxFamily I → x ∈ M)
    (hloc : ∀ x ∈ M, ∃ (σ : PBordSimplex r n d k l) (U : Set (Total r d l)), σ.I = I ∧
      IsOpen U ∧ x ∈ U ∧ IsFramedOver σ U G) :
    ∃ τ : StrSimplex F (Bundle.Trivial PUnit F) r n d k l, τ.I = I ∧ τ.M = M ∧ τ.graphInf = G := by
  have hmem : ∀ x : Total r d l, x ∈ M ↔ ∃ v f, ((x.toInf, v), f) ∈ G := fun x => by
    constructor
    · intro hx
      obtain ⟨z, hz, hzx⟩ : x.toInf ∈ GraphInf.support F (Bundle.Trivial PUnit F) G :=
        hG ▸ Set.mem_image_of_mem _ hx
      exact ⟨z.1.2, z.2, hzx ▸ hz⟩
    · rintro ⟨v, f, h⟩
      obtain ⟨y, hy, hyx⟩ : x.toInf ∈ Total.toInf '' M := hG ▸ ⟨_, h, rfl⟩
      exact Total.toInf_injective hyx ▸ hy
  choose! σ U hσI hU hxU T hT hlin hgr using hloc
  have hUM : ∀ x (hx : x ∈ M), ∀ y ∈ U x, y ∈ M ↔ y ∈ (σ x hx).M := fun x hx y hy => by
    rw [hmem]
    constructor
    · rintro ⟨v, f, h⟩
      obtain ⟨u, hu, -⟩ := (hgr x hx y hy v f).1 h
      exact hu.1
    · intro h
      exact ⟨_, _, (hgr x hx y hy _ _).2 ⟨0, ⟨h, Submodule.zero_mem _⟩, rfl, rfl⟩⟩
  have hev : ∀ x (hx : x ∈ M), ∀ y ∈ U x, ∀ᶠ z in 𝓝 y, z ∈ M ↔ z ∈ (σ x hx).M :=
    fun x hx y hy => Filter.mem_of_superset ((hU x hx).mem_nhds hy) (hUM x hx)
  obtain ⟨τ, hτI, rfl⟩ := exists_pBordSimplex_of_local I hbox hbdd hclosed fun x hx =>
    ⟨σ x hx, hσI x hx, hev x hx x (hxU x hx)⟩
  have hV : ∀ x (hx : x ∈ τ.M), ∀ y ∈ U x,
      verticalSpace τ.M y = verticalSpace (σ x hx).M y :=
    fun x hx y hy => verticalSpace_eq_of_eventually (hev x hx y hy)
  -- the value of a vertical vector does not depend on the model
  have hTG : ∀ x ∈ τ.M, ∀ q ∈ verticalBundle τ.M, q.1 ∈ U x →
      ∀ f, ((q.1.toInf, (extendZero r q.2.1, q.2.2)), f) ∈ G ↔ f = ⟨PUnit.unit, T x q⟩ := by
    intro x hx q hq hqU f
    rw [hgr x hx q.1 hqU]
    constructor
    · rintro ⟨u, -, hu, rfl⟩
      obtain ⟨hu1, hu2⟩ := Prod.mk.inj hu
      obtain rfl : u = q.2 := Prod.ext (extendZero_injective r hu1) hu2
      rfl
    · rintro rfl
      exact ⟨q.2, ⟨(hUM x hx _ hqU).1 hq.1, hV x hx _ hqU ▸ hq.2⟩, rfl, rfl⟩
  choose e he using fun x : τ.M => hlin x.1 x.2 x.1 ((hUM _ x.2 _ (hxU _ x.2)).1 x.2) (hxU _ x.2)
  let t : ∀ x : τ.M, verticalSpace τ.M x.1 ≃ₗ[ℝ] F := fun x =>
    (LinearEquiv.ofEq _ _ (hV x.1 x.2 x.1 (hxU _ x.2))).trans (e x)
  have ht : ∀ q : verticalBundle τ.M, t ⟨q.1.1, q.2.1⟩ ⟨q.1.2, q.2.2⟩ = T q.1.1 q.1 := fun q =>
    (he ⟨q.1.1, q.2.1⟩ ⟨q.1.2, _⟩).symm
  have hTT : ∀ x ∈ τ.M, ∀ q : verticalBundle τ.M, q.1.1 ∈ U x → T q.1.1 q.1 = T x q.1 := by
    intro x hx q hqU
    have h := (hTG _ q.2.1 q.1 q.2 (hxU _ q.2.1) _).2 rfl
    rw [hTG x hx q.1 q.2 hqU] at h
    exact TotalSpace.mk_inj.1 h
  have hcont : Continuous fun q : verticalBundle τ.M => T q.1.1 q.1 := by
    rw [continuous_iff_continuousAt]
    intro q
    have hO : IsOpen {q' : verticalBundle τ.M | q'.1.1 ∈ U q.1.1} :=
      (hU _ q.2.1).preimage (continuous_fst.comp continuous_subtype_val)
    have hon : ContinuousOn (fun q' : verticalBundle τ.M => T q.1.1 q'.1)
        {q' | q'.1.1 ∈ U q.1.1} :=
      (hT _ q.2.1).comp continuous_subtype_val.continuousOn fun q' hq' =>
        ⟨⟨(hUM _ q.2.1 _ hq').1 q'.2.1, hV _ q.2.1 _ hq' ▸ q'.2.2⟩, hq'⟩
    refine (hon.continuousAt (hO.mem_nhds (hxU _ q.2.1))).congr ?_
    exact Filter.mem_of_superset (hO.mem_nhds (hxU _ q.2.1)) fun q' hq' =>
      (hTT _ q.2.1 q' hq').symm
  refine ⟨StrSimplex.ofContinuous τ (fun _ => PUnit.unit) continuous_const t ?_, hτI, rfl, ?_⟩
  · rw [(Trivial.isInducing_toProd PUnit F).continuous_iff]
    refine continuous_const.prodMk (hcont.congr fun q => (ht q).symm)
  · ext z
    constructor
    · rintro ⟨q, rfl⟩
      refine (hTG q.1.1 q.2.1 q.1 q.2 (hxU _ q.2.1) _).2 ?_
      exact congrArg (TotalSpace.mk' F PUnit.unit) (ht q)
    · intro hz
      obtain ⟨x, hx, hxz⟩ : z.1.1 ∈ Total.toInf '' τ.M := hG ▸ ⟨z, hz, rfl⟩
      have hz' : ((x.toInf, z.1.2), z.2) ∈ G := by rw [hxz]; exact hz
      obtain ⟨u, hu, huz, hf⟩ := (hgr x hx x (hxU x hx) _ _).1 hz'
      have hq : (x, u) ∈ verticalBundle τ.M := ⟨hx, hV x hx x (hxU x hx) ▸ hu.2⟩
      refine ⟨⟨(x, u), hq⟩, Prod.ext (Prod.ext hxz huz) (Eq.trans ?_ hf.symm)⟩
      exact congrArg (TotalSpace.mk' F PUnit.unit) (ht ⟨(x, u), hq⟩)

end HigherBord
