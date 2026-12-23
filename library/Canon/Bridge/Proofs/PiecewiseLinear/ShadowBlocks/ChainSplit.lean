/-
A chain through the centre of a face, cut into its parts inside and around the face.
-/
import Canon.Bridge.Proofs.PiecewiseLinear.Ends.Derived

/-!
# Chains through a centre

A face of a derived subdivision that has the centre of a face `σ` as a vertex is a chain through
`σ`.  It is the union of the part of the faces inside `σ` and the part of the faces around `σ`,
which meet only in the centre of `σ`, and any two such parts make a face.

## Main definitions and results

* `HandleCalculus.lowPart`, `HandleCalculus.upPart`: the two parts.
* `HandleCalculus.lowChains`, `HandleCalculus.upChains`: the chains that are their own part.
* `HandleCalculus.lowPart_union_upPart`, `HandleCalculus.union_mem_derived`,
  `HandleCalculus.lowPart_union`, `HandleCalculus.upPart_union`: parts and unions.
-/

noncomputable section

open Set Geometry Canon.Ends

namespace HandleCalculus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]

/-- The centres of the faces inside `σ` in a set of centres. -/
def lowPart (c : Finset E → E) (σ r : Finset E) : Finset E :=
  r ∩ (σ.powerset.erase ∅).image c

/-- A set of centres less those of the proper faces of `σ`. -/
def upPart (c : Finset E → E) (σ r : Finset E) : Finset E :=
  r \ ((σ.powerset.erase ∅).erase σ).image c

/-- The chains through the centre of `σ` of faces inside it. -/
def lowChains (K : SimplicialComplex ℝ E) (c : Finset E → E) (σ : Finset E) : Set (Finset E) :=
  {r | c σ ∈ r ∧ ∀ τ ∈ K.faces, c τ ∈ r → τ ⊆ σ}

/-- The chains through the centre of `σ` of faces containing it. -/
def upChains (K : SimplicialComplex ℝ E) (c : Finset E → E) (σ : Finset E) : Set (Finset E) :=
  {r | c σ ∈ r ∧ ∀ τ ∈ K.faces, c τ ∈ r → σ ⊆ τ}

variable {K : SimplicialComplex ℝ E} {c : Finset E → E} {σ τ r r' a b : Finset E}

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- The part inside is monotone. -/
theorem lowPart_mono (h : r ⊆ r') : lowPart c σ r ⊆ lowPart c σ r' :=
  Finset.inter_subset_inter h subset_rfl

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- The part around is monotone. -/
theorem upPart_mono (h : r ⊆ r') : upPart c σ r ⊆ upPart c σ r' :=
  Finset.sdiff_subset_sdiff h subset_rfl

/-- The vertices of a chain through the centre of `σ` are centres of faces inside or around it. -/
theorem exists_eq_centre (hc : IsCentreMap K c) (hσ : σ ∈ K.faces)
    (hr : r ∈ (derived K c hc).faces) (hσr : c σ ∈ r) {z : E} (hz : z ∈ r) :
    ∃ τ ∈ K.faces, c τ = z ∧ (τ ⊆ σ ∨ σ ⊆ τ) := by
  obtain ⟨C, hC, -, rfl⟩ := mem_derived.1 hr
  obtain ⟨τ, hτ, rfl⟩ := Finset.mem_image.1 hz
  obtain ⟨σ', hσ', he⟩ := Finset.mem_image.1 hσr
  obtain rfl := hc.injOn (hC.1 σ' hσ') hσ he
  exact ⟨τ, hC.1 τ hτ, rfl, hC.2 τ hτ σ' hσ'⟩

/-- The members of the part inside. -/
theorem mem_lowPart (hc : IsCentreMap K c) (hσ : σ ∈ K.faces) (hτ : τ ∈ K.faces) :
    c τ ∈ lowPart c σ r ↔ c τ ∈ r ∧ τ ⊆ σ := by
  simp only [lowPart, Finset.mem_inter, Finset.mem_image, Finset.mem_erase, Finset.mem_powerset]
  refine and_congr_right fun _ ↦ ⟨?_, fun h ↦
    ⟨τ, ⟨(K.nonempty_of_mem_faces hτ).ne_empty, h⟩, rfl⟩⟩
  rintro ⟨u, ⟨hu, huσ⟩, he⟩
  exact hc.injOn (K.down_closed hσ huσ (Finset.nonempty_iff_ne_empty.2 hu)) hτ he ▸ huσ

/-- The members of the part around. -/
theorem mem_upPart (hc : IsCentreMap K c) (hσ : σ ∈ K.faces)
    (hr : r ∈ (derived K c hc).faces) (hσr : c σ ∈ r) (hτ : τ ∈ K.faces) :
    c τ ∈ upPart c σ r ↔ c τ ∈ r ∧ σ ⊆ τ := by
  simp only [upPart, Finset.mem_sdiff, Finset.mem_image, Finset.mem_erase, Finset.mem_powerset]
  refine and_congr_right fun hτr ↦ ⟨fun h ↦ ?_, ?_⟩
  · obtain ⟨τ', hτ', he, hor⟩ := exists_eq_centre hc hσ hr hσr hτr
    obtain rfl := hc.injOn hτ' hτ he
    refine hor.elim (fun hsub ↦ ?_) id
    by_contra hne
    exact h ⟨τ', ⟨fun he ↦ hne he.ge, (K.nonempty_of_mem_faces hτ).ne_empty, hsub⟩, rfl⟩
  · rintro h ⟨u, ⟨hne, hu, huσ⟩, he⟩
    obtain rfl := hc.injOn (K.down_closed hσ huσ (Finset.nonempty_iff_ne_empty.2 hu)) hτ he
    exact hne (huσ.antisymm h)

/-- The part inside is a chain of faces inside, through the centre. -/
theorem lowPart_mem (hc : IsCentreMap K c) (hσ : σ ∈ K.faces)
    (hr : r ∈ (derived K c hc).faces) (hσr : c σ ∈ r) :
    lowPart c σ r ∈ (derived K c hc).faces ∧ lowPart c σ r ∈ lowChains K c σ := by
  have hm : c σ ∈ lowPart c σ r := (mem_lowPart hc hσ hσ).2 ⟨hσr, subset_rfl⟩
  exact ⟨(derived K c hc).down_closed hr Finset.inter_subset_left ⟨_, hm⟩,
    hm, fun τ hτ h ↦ ((mem_lowPart hc hσ hτ).1 h).2⟩

/-- The part around is a chain of faces around, through the centre. -/
theorem upPart_mem (hc : IsCentreMap K c) (hσ : σ ∈ K.faces)
    (hr : r ∈ (derived K c hc).faces) (hσr : c σ ∈ r) :
    upPart c σ r ∈ (derived K c hc).faces ∧ upPart c σ r ∈ upChains K c σ := by
  have hm : c σ ∈ upPart c σ r := (mem_upPart hc hσ hr hσr hσ).2 ⟨hσr, subset_rfl⟩
  exact ⟨(derived K c hc).down_closed hr Finset.sdiff_subset ⟨_, hm⟩,
    hm, fun τ hτ h ↦ ((mem_upPart hc hσ hr hσr hτ).1 h).2⟩

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- The two parts make up the chain. -/
theorem lowPart_union_upPart : lowPart c σ r ∪ upPart c σ r = r := by
  refine Finset.Subset.antisymm
    (Finset.union_subset Finset.inter_subset_left Finset.sdiff_subset) fun z hz ↦ ?_
  simp only [lowPart, upPart, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
  by_cases h : z ∈ ((σ.powerset.erase ∅).erase σ).image c
  · exact .inl ⟨hz, Finset.image_subset_image (Finset.erase_subset _ _) h⟩
  · exact .inr ⟨hz, h⟩

/-- The two parts meet in the centre. -/
theorem eq_centre_of_mem_lowPart_of_mem_upPart (hc : IsCentreMap K c) (hσ : σ ∈ K.faces)
    (hr : r ∈ (derived K c hc).faces) (hσr : c σ ∈ r) {z : E} (h : z ∈ lowPart c σ r)
    (h' : z ∈ upPart c σ r) : z = c σ := by
  obtain ⟨τ, hτ, rfl, -⟩ := exists_eq_centre hc hσ hr hσr (Finset.mem_inter.1 h).1
  rw [((mem_lowPart hc hσ hτ).1 h).2.antisymm ((mem_upPart hc hσ hr hσr hτ).1 h').2]

/-- A chain inside and a chain around make a chain. -/
theorem union_mem_derived (hc : IsCentreMap K c) (ha : a ∈ (derived K c hc).faces)
    (ha' : a ∈ lowChains K c σ) (hb : b ∈ (derived K c hc).faces) (hb' : b ∈ upChains K c σ) :
    a ∪ b ∈ (derived K c hc).faces := by
  obtain ⟨C, hC, hne, rfl⟩ := mem_derived.1 ha
  obtain ⟨D, hD, -, rfl⟩ := mem_derived.1 hb
  have hCσ : ∀ q ∈ C, q ⊆ σ := fun q hq ↦ ha'.2 q (hC.1 q hq) (Finset.mem_image_of_mem c hq)
  have hDσ : ∀ q ∈ D, σ ⊆ q := fun q hq ↦ hb'.2 q (hD.1 q hq) (Finset.mem_image_of_mem c hq)
  refine mem_derived.2 ⟨C ∪ D, ⟨fun q hq ↦ (Finset.mem_union.1 hq).elim (hC.1 q) (hD.1 q),
    fun q hq q' hq' ↦ ?_⟩, hne.mono Finset.subset_union_left, Finset.image_union ..⟩
  rcases Finset.mem_union.1 hq with h | h <;> rcases Finset.mem_union.1 hq' with h' | h'
  · exact hC.2 q h q' h'
  · exact .inl ((hCσ q h).trans (hDσ q' h'))
  · exact .inr ((hCσ q' h').trans (hDσ q h))
  · exact hD.2 q h q' h'

/-- The part inside of a union of a chain inside and a chain around. -/
theorem lowPart_union (hc : IsCentreMap K c) (hσ : σ ∈ K.faces)
    (ha : a ∈ (derived K c hc).faces) (ha' : a ∈ lowChains K c σ)
    (hb : b ∈ (derived K c hc).faces) (hb' : b ∈ upChains K c σ) :
    lowPart c σ (a ∪ b) = a := by
  ext z
  constructor
  · intro hz
    obtain ⟨τ, hτ, rfl, -⟩ := exists_eq_centre hc hσ (union_mem_derived hc ha ha' hb hb')
      (Finset.mem_union_left b ha'.1) (Finset.mem_inter.1 hz).1
    obtain ⟨hz, hle⟩ := (mem_lowPart hc hσ hτ).1 hz
    refine (Finset.mem_union.1 hz).elim id fun h ↦ ?_
    rw [hle.antisymm (hb'.2 τ hτ h)]
    exact ha'.1
  · intro hz
    obtain ⟨τ, hτ, rfl, -⟩ := exists_eq_centre hc hσ ha ha'.1 hz
    exact (mem_lowPart hc hσ hτ).2 ⟨Finset.mem_union_left b hz, ha'.2 τ hτ hz⟩

/-- The part around of a union of a chain inside and a chain around. -/
theorem upPart_union (hc : IsCentreMap K c) (hσ : σ ∈ K.faces)
    (ha : a ∈ (derived K c hc).faces) (ha' : a ∈ lowChains K c σ)
    (hb : b ∈ (derived K c hc).faces) (hb' : b ∈ upChains K c σ) :
    upPart c σ (a ∪ b) = b := by
  have hu := union_mem_derived hc ha ha' hb hb'
  have hσu := Finset.mem_union_left b ha'.1
  ext z
  constructor
  · intro hz
    obtain ⟨τ, hτ, rfl, -⟩ := exists_eq_centre hc hσ hu hσu (Finset.mem_sdiff.1 hz).1
    obtain ⟨hz, hle⟩ := (mem_upPart hc hσ hu hσu hτ).1 hz
    refine (Finset.mem_union.1 hz).elim (fun h ↦ ?_) id
    rw [(ha'.2 τ hτ h).antisymm hle]
    exact hb'.1
  · intro hz
    obtain ⟨τ, hτ, rfl, -⟩ := exists_eq_centre hc hσ hb hb'.1 hz
    exact (mem_upPart hc hσ hu hσu hτ).2 ⟨Finset.mem_union_right a hz, hb'.2 τ hτ hz⟩

omit [DecidableEq E] in
/-- The centre alone is a chain inside. -/
theorem singleton_mem_lowChains (hc : IsCentreMap K c) (hσ : σ ∈ K.faces) :
    {c σ} ∈ lowChains K c σ :=
  ⟨Finset.mem_singleton_self _, fun _ hτ h ↦ (hc.injOn hτ hσ (Finset.mem_singleton.1 h)).le⟩

omit [DecidableEq E] in
/-- The centre alone is a chain around. -/
theorem singleton_mem_upChains (hc : IsCentreMap K c) (hσ : σ ∈ K.faces) :
    {c σ} ∈ upChains K c σ :=
  ⟨Finset.mem_singleton_self _, fun _ hτ h ↦ (hc.injOn hτ hσ (Finset.mem_singleton.1 h)).ge⟩

/-- A chain inside is its part inside, and its part around is the centre. -/
theorem parts_of_mem_lowChains (hc : IsCentreMap K c) (hσ : σ ∈ K.faces)
    (hr : r ∈ (derived K c hc).faces) (h : r ∈ lowChains K c σ) :
    lowPart c σ r = r ∧ upPart c σ r = {c σ} := by
  have hp : ({c σ} : Finset E) ∈ (derived K c hc).faces :=
    singleton_mem_derived.2 ⟨σ, hσ, rfl⟩
  have he : r ∪ {c σ} = r := Finset.union_eq_left.2 (Finset.singleton_subset_iff.2 h.1)
  have hl := lowPart_union hc hσ hr h hp (singleton_mem_upChains hc hσ)
  have hu := upPart_union hc hσ hr h hp (singleton_mem_upChains hc hσ)
  rw [he] at hl hu
  exact ⟨hl, hu⟩

/-- A chain around is its part around, and its part inside is the centre. -/
theorem parts_of_mem_upChains (hc : IsCentreMap K c) (hσ : σ ∈ K.faces)
    (hr : r ∈ (derived K c hc).faces) (h : r ∈ upChains K c σ) :
    lowPart c σ r = {c σ} ∧ upPart c σ r = r := by
  have hp : ({c σ} : Finset E) ∈ (derived K c hc).faces :=
    singleton_mem_derived.2 ⟨σ, hσ, rfl⟩
  have he : {c σ} ∪ r = r := Finset.union_eq_right.2 (Finset.singleton_subset_iff.2 h.1)
  have hl := lowPart_union hc hσ hp (singleton_mem_lowChains hc hσ) hr h
  have hu := upPart_union hc hσ hp (singleton_mem_lowChains hc hσ) hr h
  rw [he] at hl hu
  exact ⟨hl, hu⟩

end HandleCalculus
