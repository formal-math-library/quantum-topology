import Canon.Lemmas.CobordismSingularities.Structured.LinkCompact
import Canon.Lemmas.Tangle.Higher.Colimit.Family

/-!
# The collar of a stratum of a bordism with structured singularities

Clause (v) of the definition of manifolds with singularities, for the model with the open cone
neighbourhoods removed.  The points of the pullback of the links to the stratum of codimension
`i + 1` are the pairs of a point of that stratum and a point of the link at its label.  The
identification of the wall sends them to the wall, over the stratum; moved by the radial
coordinate this is an embedding of the product of the pullback with the half-line, and near the
wall its image is exactly the stratum above.

## Main results

* `StructuredSingularityDatum.isCompact_pullbackPoints`: the pullback of the links is compact over
  compact parts of the box, for any space of labels.
* `StructuredSingularityDatum.exists_collar`: the collar.
-/

open Bundle HigherBord Filter

open scoped Topology

namespace CobordismSingularities.StructuredSingularityDatum

variable {n k m l : ℕ} {K : Fin n → ℕ} (X : StructuredSingularityDatum n k)
  (p : X.toStructuredShape.Tuple m K l) (i : Fin k) (j : Fin ((i : ℕ) + 1)) (β : Fin m)

/-- With a point of a stratum its zero vector lies in it. -/
theorem zero_mem_strata (j : Fin (k + 1)) {z : X.toStructuredShape.Graph j l}
    (hz : z ∈ p.strata j β) :
    ∃ z' ∈ p.strata j β, z'.1 = (z.1.1, 0) ∧ z'.2.proj = z.2.proj := by
  obtain ⟨r, σ, -, hσ⟩ := p.2.1 j
  obtain ⟨F, -, hlin, hG⟩ := (hσ β).2.2
  show ∃ z' ∈ p.1.2.1 j β, _
  change z ∈ p.1.2.1 j β at hz
  rw [hG] at hz ⊢
  obtain ⟨q, rfl⟩ := hz
  let q₀ : cornerBundle (σ β).M (k - (j : ℕ)) :=
    ⟨(q.1.1, 0), ⟨q.2.1.1, Submodule.zero_mem _⟩, q.2.2⟩
  obtain ⟨a, e, he⟩ := hlin q.1.1 q.2.1.1 q.2.2
  refine ⟨_, ⟨q₀, rfl⟩, ?_, ?_⟩
  · refine Prod.ext rfl (Prod.ext ?_ rfl)
    funext c
    simp [q₀, extendZero]
  · show (F q₀).proj = (F q).proj
    rw [he q₀ rfl, he q rfl]

/-- At a point of a link the zero vector is a vector of the link. -/
theorem zero_vector_mem_linkVectors {x : (X.bundle i.succ).Base} {e : PointVector}
    (h : (x, e) ∈ X.toStructuredShape.linkVectors i j) :
    (x, (e.1, 0)) ∈ X.toStructuredShape.linkVectors i j := by
  obtain ⟨⟨⟨e, b, ⟨x', w⟩⟩, y⟩, hz, he⟩ := h
  obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 he
  obtain ⟨α, hα⟩ := (X.bundle i.succ).exists_frame x'
  obtain ⟨t, hh, ht⟩ := exists_mem_boxFamily_linkIntervals n i
  let s : ExtSimplex 0 := ExtSimplex.vertex 0
  obtain ⟨x₀, B⟩ := α
  obtain rfl : x₀ = x' := hα
  have hc := (X.mem_frameCylinder_iff i j ⟨x₀, B⟩ (ht s) hh e b (B.repr w) y).2
    ((congrArg (fun v => ((e, (b, (⟨x₀, v⟩ : (X.bundle i.succ).Total))), y) ∈ X.link i j)
      (LinearIsometryEquiv.symm_apply_apply B.repr w)).mpr hz)
  obtain ⟨r, σ, -, hσ⟩ := (X.isLink i ⟨x₀, B⟩).1 j
  obtain ⟨F, -, -, hG⟩ := (hσ 0).2.2
  rw [show X.toStructuredShape.frameCylinder i ⟨x₀, B⟩ j = _ from hG] at hc
  obtain ⟨q, hq⟩ := hc
  let q₀ : cornerBundle (σ 0).M (i - (j : ℕ)) :=
    ⟨(q.1.1, 0), ⟨q.2.1.1, Submodule.zero_mem _⟩, q.2.2⟩
  have hm : ((q₀.1.1.toInf, (extendZero r q₀.1.2.1, q₀.1.2.2)), F q₀) ∈
      X.toStructuredShape.frameCylinder i ⟨x₀, B⟩ j := by
    rw [show X.toStructuredShape.frameCylinder i ⟨x₀, B⟩ j = _ from hG]
    exact ⟨q₀, rfl⟩
  obtain ⟨-, -, b₀, v₀, -, hl⟩ := hm
  refine ⟨_, hl, Prod.ext rfl (Prod.ext ?_ ?_)⟩
  · exact congrArg (fun z => z.1.1.1) hq
  · funext c
    simp [q₀, extendZero]

/-- The points of the pullback of the stratum `j` of the links to the stratum of codimension
`i + 1` over a compact part of the box form a compact set. -/
theorem isCompact_pullbackPoints {T : Set ((Fin n → ℝ) × ExtSimplex l)}
    (hT : T ⊆ boxFamily p.intervals) (hTc : IsCompact T) :
    IsCompact {q : TotalInf n l × (ℕ → ℝ) | q.1.2 ∈ T ∧ ∃ zS ∈ p.strata i.succ β,
      ∃ e, (zS.2.proj, e) ∈ X.toStructuredShape.linkVectors i j ∧ q = (zS.1.1, e.1)} := by
  obtain ⟨r, σ, -, hσ⟩ := p.2.1 i.succ
  obtain ⟨hI, -, F, hF, hlin, hG⟩ := hσ β
  let S : Set (Total r n l) :=
    (σ β).M ∩ Prod.snd ⁻¹' T ∩ {x | ∀ q : Fin r, (q : ℕ) < k - ((i.succ : Fin (k + 1)) : ℕ)
        → 0 ≤ x.1 q}
  have hS : IsCompact S := by
    refine ((σ β).proper T (hI ▸ hT) hTc).inter_right ?_
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun q => isClosed_iInter fun _ =>
      isClosed_le continuous_const ((continuous_apply q).comp continuous_fst)
  have : CompactSpace S := isCompact_iff_compactSpace.1 hS
  let lift : S → cornerBundle (σ β).M (k - ((i.succ : Fin (k + 1)) : ℕ)) := fun x =>
    ⟨(x.1, 0), ⟨x.2.1.1, Submodule.zero_mem _⟩, x.2.2⟩
  let lab : S → (X.bundle i.succ).Base := fun x => (F (lift x)).proj
  have hlab : Continuous lab := by
    refine (FiberBundle.continuous_proj _ _).comp (hF.comp ?_)
    exact (continuous_subtype_val.prodMk continuous_const).subtype_mk _
  have hlabF : ∀ (x : S) (q : cornerBundle (σ β).M (k - ((i.succ : Fin (k + 1)) : ℕ))),
      q.1.1 = x.1 → (F q).proj = lab x := by
    intro x q hq
    obtain ⟨a, e, he⟩ := hlin x.1 x.2.1.1 x.2.2
    show (F q).proj = (F (lift x)).proj
    rw [he q hq, he (lift x) rfl]
  choose U R ε hU hxU _ htriv _ using fun x => (X.isLinkBundle i).2.2.2 x
  -- a compact neighbourhood of every point over a trivialising set
  have hV : ∀ x : S, ∃ V : Set S, V ∈ 𝓝 x ∧ V ⊆ lab ⁻¹' U (lab x) ∧ IsCompact V := fun x =>
    local_compact_nhds (hlab.continuousAt.preimage_mem_nhds ((hU _).mem_nhds (hxU _)))
  choose V hVn hVU hVc using hV
  obtain ⟨t, -, ht⟩ := (isCompact_univ (X := S)).elim_nhds_subcover V fun x _ => hVn x
  choose h g hh _ hhg ψ _ hψ using fun x => htriv x j
  have htoInf : Continuous (Total.toInf : Total r n l → TotalInf n l) := by
    refine Continuous.prodMk (continuous_pi fun q => ?_) continuous_snd
    unfold extendZero
    split
    · exact (continuous_apply _).comp continuous_fst
    · exact continuous_const
  let E : (X.bundle i.succ).Base → Set (ℕ → ℝ) := fun x =>
    {e | ∃ z ∈ X.link i j, z.1.2.2.proj = x ∧ z.1.1.1 = e}
  have hE0 : ∀ x e, e ∈ E x → (x, (e, 0)) ∈ X.toStructuredShape.linkVectors i j := by
    rintro x e ⟨z, hz, rfl, rfl⟩
    exact X.zero_vector_mem_linkVectors i j (e := z.1.1) ⟨z, hz, rfl⟩
  let G : ∀ x₀ : S, S × (ℕ → ℝ) → TotalInf n l × (ℕ → ℝ) := fun x₀ q =>
    (q.1.1.toInf, (h (lab x₀) (lab q.1, (q.2, 0))).1)
  have hcpt : ∀ x₀ : S, IsCompact (G x₀ '' (V x₀ ×ˢ E (lab x₀))) := fun x₀ =>
    ((hVc x₀).prod (X.isCompact_linkPoints i j (lab x₀))).image_of_continuousOn
      (((htoInf.comp (continuous_subtype_val.comp continuous_fst)).continuousOn).prodMk
        ((hh (lab x₀)).comp ((hlab.comp continuous_fst).prodMk
            (continuous_snd.prodMk continuous_const)).continuousOn
          fun q hq => ⟨hVU x₀ hq.1, hE0 _ _ hq.2⟩).fst)
  convert t.isCompact_biUnion (fun x₀ _ => hcpt x₀) using 1
  ext ⟨s, e⟩
  simp only [Set.mem_iUnion, exists_prop]
  constructor
  · rintro ⟨hsT, zS, hS', ⟨e', u⟩, hu, he⟩
    change zS ∈ p.1.2.1 i.succ β at hS'
    rw [hG] at hS'
    obtain ⟨q, rfl⟩ := hS'
    rw [he] at hsT ⊢
    let x : S := ⟨q.1.1, ⟨q.2.1.1, hsT⟩, q.2.2⟩
    obtain ⟨x₀, hx₀, hxV⟩ := Set.mem_iUnion₂.1 (ht (Set.mem_univ x))
    have hx' : lab x ∈ U (lab x₀) := hVU x₀ hxV
    replace hu : (lab x, (e', u)) ∈ X.toStructuredShape.linkVectors i j := hlabF x q rfl ▸ hu
    obtain ⟨hb, hback⟩ := (hhg (lab x₀) (lab x) hx').2 _ hu
    obtain ⟨z, hz, hze⟩ := id hb
    obtain ⟨hz1, hz2⟩ := Prod.ext_iff.1 hze
    have hE : (g (lab x₀) (lab x, (e', u))).1 ∈ E (lab x₀) :=
      ⟨z, hz, hz1, congrArg Prod.fst hz2⟩
    refine ⟨x₀, hx₀, (x, _), ⟨hxV, hE⟩, Prod.ext rfl ?_⟩
    obtain ⟨e₁, u₁, h1, h2⟩ := hψ (lab x₀) (lab x) hx' _ hb
    obtain ⟨e₂, u₂, h3, h4⟩ := hψ (lab x₀) (lab x) hx' _ (hE0 _ _ hE)
    have e12 : e₂ = e₁ := extendZero_injective _
      ((congrArg Prod.fst h3).symm.trans (congrArg Prod.fst h1))
    show (h (lab x₀) (lab x, (_, 0))).1 = e'
    rw [h4, e12]
    exact ((congrArg Prod.fst h2).symm.trans (congrArg Prod.fst hback))
  · rintro ⟨x₀, -, ⟨x, e₀⟩, ⟨hxV, he₀⟩, he⟩
    rw [← he]
    refine ⟨x.2.1.2, ((x.1.toInf, (extendZero r (lift x).1.2.1, 0)), F (lift x)), ?_,
      h (lab x₀) (lab x, (e₀, 0)), ?_, rfl⟩
    · show _ ∈ p.1.2.1 i.succ β
      rw [hG]
      exact ⟨lift x, rfl⟩
    · exact ((hhg (lab x₀) (lab x) (hVU x₀ hxV)).1 _ (hE0 _ _ he₀)).1

/-- **The collar.** The identification of a wall gives a map `ι` of the points of the pullback of
the links to points at radial coordinate zero over the stratum.  Moved by the radial coordinate it
embeds the product of the pullback with the half-line, and where that coordinate is less than some
positive continuous `ε` its image is exactly the stratum above. -/
theorem exists_collar :
    ∃ (ε : (Fin n → ℝ) × ExtSimplex l → ℝ) (ι : TotalInf n l × (ℕ → ℝ) → ℕ → ℝ),
      let Q := {q : TotalInf n l × (ℕ → ℝ) | ∃ zS ∈ p.strata i.succ β,
        ∃ e, (zS.2.proj, e) ∈ X.toStructuredShape.linkVectors i j ∧ q = (zS.1.1, e.1)}
      let f : ℝ × (TotalInf n l × (ℕ → ℝ)) → TotalInf n l := fun x =>
        (Pi.single (radialCoord k i) x.1 + ι x.2, x.2.1.2)
      ContinuousOn ε (boxFamily p.intervals) ∧ (∀ q ∈ boxFamily p.intervals, 0 < ε q) ∧
        (∀ q ∈ Q, ι q (radialCoord k i) = 0 ∧
          (stratumCoords k (i + 1)).indicator (ι q) = q.1.1) ∧
        Topology.IsEmbedding ((Set.Ici (0 : ℝ) ×ˢ Q).domRestrict f) ∧
        f '' {x | x ∈ Set.Ici (0 : ℝ) ×ˢ Q ∧ x.1 < ε x.2.1.2} =
          {y | (∃ z ∈ p.strata (j.castLE (Nat.succ_le_succ i.isLt.le)) β, z.1.1 = y) ∧
            y.1 (radialCoord k i) < ε y.2} := by
  obtain ⟨ι₀, hW, hc₀, hinj₀, hproj₀, hpt₀, hlin₀, -⟩ := p.2.2.2.1 i j β
  obtain ⟨ε, hεc, hεpos, hε⟩ := p.2.2.2.2.1 i j β
  let pad : TotalInf n l × (ℕ → ℝ) → FamilyVector n l × PointVector := fun q =>
    ((q.1, 0), (q.2, 0))
  refine ⟨ε, fun q => (ι₀ (pad q)).1, ?_⟩
  intro Q f
  let D := X.toStructuredShape.wallDomain i j (p.strata i.succ β)
  have hpad : ∀ q ∈ Q, pad q ∈ D := by
    rintro _ ⟨zS, hS, e, he, rfl⟩
    obtain ⟨z₀, hz₀, h1, h2⟩ := X.zero_mem_strata p β i.succ hS
    obtain ⟨zE, hzE, hze⟩ := X.zero_vector_mem_linkVectors i j he
    exact ⟨z₀, hz₀, zE, hzE, (congrArg Prod.fst hze).trans h2.symm,
      Prod.ext h1.symm (congrArg Prod.snd hze).symm⟩
  have hvec : ∀ q ∈ Q, (ι₀ (pad q)).2 = 0 := fun q hq => by
    obtain ⟨L, hL⟩ := hlin₀ q.1 q.2
    rw [hL _ (hpad q hq) rfl rfl]
    exact L.map_zero
  have hrad : ∀ q ∈ Q, (ι₀ (pad q)).1 (radialCoord k i) = 0 := fun q hq =>
    (hproj₀ _ (hpad q hq)).2.2.1
  have ha : ∀ x ∈ Set.Ici (0 : ℝ) ×ˢ Q, (f x).1 (radialCoord k i) = x.1 := fun x hx => by
    show (Pi.single (radialCoord k i) x.1 + (ι₀ (pad x.2)).1 : ℕ → ℝ) (radialCoord k i) = x.1
    rw [Pi.add_apply, Pi.single_eq_same, hrad _ hx.2, add_zero]
  have hinj : ∀ x ∈ Set.Ici (0 : ℝ) ×ˢ Q, ∀ x' ∈ Set.Ici (0 : ℝ) ×ˢ Q, f x = f x' → x = x' := by
    intro x hx x' hx' he
    have h1 : x.1 = x'.1 := by rw [← ha x hx, ← ha x' hx', he]
    have ht : x.2.1.2 = x'.2.1.2 := (congrArg (fun y : TotalInf n l => y.2) he :)
    have h2 : (ι₀ (pad x.2)).1 = (ι₀ (pad x'.2)).1 := by
      have := congrArg Prod.fst he
      simp only [f, h1] at this
      exact add_left_cancel this
    have h3 : pad x.2 = pad x'.2 := hinj₀ (hpad _ hx.2) (hpad _ hx'.2)
      (Prod.ext (Prod.ext h2 ((hvec _ hx.2).trans (hvec _ hx'.2).symm)) (Prod.ext ht rfl))
    exact Prod.ext h1 (Prod.ext (congrArg (fun y => y.1.1) h3) (congrArg (fun y => y.2.1) h3))
  have hsingle : Continuous fun a : ℝ => (Pi.single (radialCoord k i) a : ℕ → ℝ) :=
    continuous_single (A := fun _ : ℕ => ℝ) _
  have hpadc : Continuous pad :=
    (continuous_fst.prodMk continuous_const).prodMk (continuous_snd.prodMk continuous_const)
  have hf : ContinuousOn f (Set.Ici (0 : ℝ) ×ˢ Q) :=
    (((hsingle.comp continuous_fst).continuousOn).add
      (((hc₀.comp hpadc.continuousOn hpad).fst).comp continuous_snd.continuousOn
        fun x hx => hx.2)).prodMk
      (continuous_snd.comp (continuous_fst.comp continuous_snd)).continuousOn
  refine ⟨hεc, hεpos, fun q hq => ⟨hrad q hq, (hproj₀ _ (hpad q hq)).1⟩, ⟨?_, ?_⟩, ?_⟩
  · -- the inverse is continuous, the pullback being proper
    refine Topology.isInducing_iff_nhds.2 fun y => le_antisymm
      ((map_le_iff_le_comap).1 hf.domRestrict.continuousAt) ?_
    rw [le_iff_ultrafilter]
    intro 𝒰 h𝒰
    have hlim : Tendsto (fun x : ↥(Set.Ici (0 : ℝ) ×ˢ Q) => f x.1) (𝒰 : Filter _) (𝓝 (f y.1)) :=
      map_le_iff_le_comap.2 h𝒰
    have hbox : y.1.2.1.2 ∈ boxFamily p.intervals := by
      obtain ⟨zS, hS, e, -, he⟩ := y.2.2
      rw [show y.1.2.1 = zS.1.1 from congrArg Prod.fst he]
      exact p.subset_box i.succ β hS
    have : LocallyCompactSpace (ExtSimplex l) := ExtSimplex.isLocallyCompactSpace l
    obtain ⟨T, hT, hTsub, hTc⟩ := local_compact_nhds ((isOpen_boxes p.intervals).mem_nhds hbox)
    have hUT : ∀ᶠ x : ↥(Set.Ici (0 : ℝ) ×ˢ Q) in (𝒰 : Filter _), x.1.2.1.2 ∈ T :=
      ((continuous_snd.tendsto _).comp hlim).eventually hT
    obtain ⟨q₁, hq₁, hlimq⟩ := (X.isCompact_pullbackPoints p i j β hTsub hTc).ultrafilter_le_nhds
      (𝒰.map fun x => x.1.2) (le_principal_iff.2 (Filter.mem_map.2 (by
        filter_upwards [hUT] with x hx
        exact ⟨hx, x.2.2⟩)))
    have hlima : Tendsto (fun x : ↥(Set.Ici (0 : ℝ) ×ˢ Q) => x.1.1) (𝒰 : Filter _)
        (𝓝 y.1.1) := by
      have h1 := ((continuous_apply (radialCoord k i)).comp continuous_fst).tendsto (f y.1)
      have h2 := h1.comp hlim
      simp only [Function.comp_def, ha _ y.2] at h2
      exact h2.congr fun x => ha _ x.2
    let y₁ : ↥(Set.Ici (0 : ℝ) ×ˢ Q) := ⟨(y.1.1, q₁), y.2.1, hq₁.2⟩
    have hy₁ : Tendsto id (𝒰 : Filter _) (𝓝 y₁) :=
      tendsto_subtype_rng.2 (hlima.prodMk_nhds hlimq)
    have hfy : f y₁.1 = f y.1 :=
      tendsto_nhds_unique ((hf.domRestrict.continuousAt (x := y₁)).tendsto.comp hy₁) hlim
    rw [← Subtype.ext (hinj _ y₁.2 _ y.2 hfy) (a1 := y₁) (a2 := y)]
    exact hy₁
  · exact fun x x' he => Subtype.ext (hinj _ x.2 _ x'.2 he)
  · ext x
    constructor
    · rintro ⟨⟨a, q⟩, ⟨hx, hlt⟩, rfl⟩
      have hr : (f (a, q)).1 (radialCoord k i) < ε (f (a, q)).2 := by
        rw [ha _ hx]
        exact hlt
      refine ⟨?_, hr⟩
      obtain ⟨zS, hS, zE, hE, hproj, hpq⟩ := hpad q hx.2
      obtain ⟨y', hy'⟩ := X.exists_link_value i j (e := zE.1.1) (p := zE.1.2) hE 0
        (hproj ▸ zS.2.2)
      have hv : (⟨zE.1.2.2.proj, hproj ▸ zS.2.2⟩ : (X.bundle i.succ).Total) = zS.2 := by
        obtain ⟨⟨e₀, b₀, ⟨x₀, w₀⟩⟩, y₀⟩ := zE
        obtain ⟨z₁, ⟨x₁, w₁⟩⟩ := zS
        obtain rfl : x₀ = x₁ := hproj
        rfl
      rw [hv] at hy'
      refine ⟨((((Pi.single (radialCoord k i) a + (ι₀ (pad q)).1), q.1.2),
        (Pi.single (radialCoord k i) 0 + (ι₀ (pad q)).2, zS.1.2.2)), y'),
        (hε _ hr).2 ⟨zS, hS, _, hy', ι₀ (pad q), ?_, a, 0, hx.1, rfl, ?_, rfl, rfl⟩, rfl⟩
      · rw [hW]
        exact ⟨pad q, hpad q hx.2, Prod.ext hpq rfl⟩
      · exact Prod.ext rfl (congrArg (fun y => y.1.1.2) hpq :)
    · rintro ⟨⟨z, hz, rfl⟩, hlt⟩
      obtain ⟨zS, hS, zE, hE, pt, hpt, a, b, ha0, hb, h1, -, -⟩ := (hε z hlt).1 hz
      let q : TotalInf n l × (ℕ → ℝ) := (zS.1.1, zE.1.1.1)
      have hq : q ∈ Q := ⟨zS, hS, zE.1.1, ⟨zE, hE,
        Prod.ext (congrArg (fun y => y.2.proj) hb :) rfl⟩, rfl⟩
      rw [hW] at hpt
      obtain ⟨s, hs, hse⟩ := hpt
      have he : pt.1 = (ι₀ (pad q)).1 := by
        rw [← show ι₀ s = pt from congrArg Prod.snd hse]
        exact hpt₀ s hs (pad q) (hpad q hq)
          (congrArg (fun y => y.1.1.1) hse :) (congrArg (fun y => y.1.2.1) hse :)
      have hfz : f (a, q) = z.1.1 := by
        rw [h1, he]
      refine ⟨(a, q), ⟨⟨ha0, hq⟩, ?_⟩, hfz⟩
      have hxa := ha (a, q) ⟨ha0, hq⟩
      rw [hfz] at hxa
      show a < ε q.1.2
      rw [show a = z.1.1.1 (radialCoord k i) from hxa.symm,
        show q.1.2 = z.1.1.2 from (congrArg (fun y : TotalInf n l => y.2) hfz :)]
      exact hlt

end CobordismSingularities.StructuredSingularityDatum
