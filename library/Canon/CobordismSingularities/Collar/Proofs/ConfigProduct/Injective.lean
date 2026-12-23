import Canon.CobordismSingularities.Collar.Proofs.ConfigProduct.Coordinates
import Canon.CobordismSingularities.Collar.Proofs.PointDatum
import Canon.CobordismSingularities.Collar.Proofs.SliceLink
import Canon.CobordismSingularities.Proofs.Excision.LinkVectors
import Canon.CobordismSingularities.Proofs.Excision.StrataExt

/-!
# A product of a configuration with a link determines the configuration

When some stratum of the link at `x` is not empty, a set of points with frames of a collar is
determined by its product with the link: positions split in one way, and the vectors of a
product determine the frame.  So two configurations of the point with the same product are
equal.  Conversely a configuration has at most one product, and products commute with pullbacks.

## Main results

* `CobordismSingularities.Collar.subset_of_productSet_subset`: the product of sets of points with
  frames is injective.
* `CobordismSingularities.Collar.IsProductConfig.injective`: the product determines the factor.
* `CobordismSingularities.Collar.IsProductConfig.unique`: there is at most one product.
* `CobordismSingularities.Collar.IsProductConfig.of_pullback`, `IsProductConfig.reindex`:
  products commute with pullbacks.
-/

open CategoryTheory Set Canon.Bordism
open CobordismLow
open CobordismLow.Opens (value)
open CobordismSingularities.Excision

noncomputable section

namespace CobordismSingularities.Collar

variable {n k l : ℕ} {X : SingularityShape n (k + 1)} {x : X.Label (Fin.last k).succ}

/-- The points with frames which a collar factor may contain. -/
def IsCollarPoint (k : ℕ) (w : Point n l × (Fin n → Ambient n)) : Prop :=
  (∀ p ∉ collarCoords k, w.1.1.1 p = 0) ∧ IsCollarFrame k w.2

/-- **The product of sets of points with frames is injective** when some stratum of the link is
not empty. -/
theorem subset_of_productSet_subset (hx : X.IsLink (Fin.last k) x) (hn : k < n) {j : Fin (k + 1)}
    (hne : (X.link (Fin.last k) x j).Nonempty) {W W' : Set (Point n l × (Fin n → Ambient n))}
    (hW : ∀ w ∈ W, IsCollarPoint k w) (hW' : ∀ w ∈ W', IsCollarPoint k w)
    (h : productSet x W ⊆ productSet x W') : W ⊆ W' := by
  obtain ⟨r, P, hP₀⟩ := exists_linkPiece_link X (Fin.last k) x hx hn j
  have hP : X.link (Fin.last k) x j = P.graph k ∩
      {z | z.1.1 ∈ {y : HigherBord.TotalInf n 0 | (∀ d : Fin n, (d : ℕ) < k → y.2.1 d = 1 / 2) ∧
        y.2 ∈ HigherBord.boxFamily (linkIntervals n k)}} := hP₀
  obtain ⟨zE, hE⟩ := hne
  intro w hw
  -- the point of the product over `w` and `zE`
  choose e he hu using fun d : Fin (n - (j : ℕ)) ↦
    existsUnique_isLinkVector P hP hn ⟨zE, hE, rfl⟩ w.2 d
  let z : Point n l × ConfigValue X :=
    (((linkEmb (k + 1) k zE.1.1.1 + w.1.1.1, w.1.1.2), w.1.2),
      (WithTopology.toTopology ⊥ ⟨j.castSucc, zE.2.proj.ofTopology⟩,
        fun d ↦ if hd : (d : ℕ) < n - (j : ℕ) then e ⟨d, hd⟩ else 0))
  have hz : z ∈ productSet x W := ⟨w, hw, j, zE, hE, rfl, rfl, fun d ↦ by
    by_cases hd : (d : ℕ) < n - (j : ℕ)
    · rw [dif_pos hd]
      simpa [z, hd] using he ⟨d, hd⟩
    · rw [dif_neg hd]
      simp [z, hd]⟩
  obtain ⟨w', hw', j', zE', hE', hpos, hlab, hvec⟩ := h hz
  obtain rfl : j = j' := Fin.castSucc_injective _ (congrArg Sigma.fst hlab)
  simp only [z, Prod.ext_iff] at hpos
  have hw1 : w.1.1.1 = w'.1.1.1 := funext fun p ↦ by
    by_cases hp : p ∈ collarCoords k
    · have := congrFun hpos.1.1 p
      simpa [linkEmb_apply_of_mem_collarCoords _ hp] using this
    · rw [(hW w hw).1 p hp, (hW' w' hw').1 p hp]
  have hxE : zE.1.1.1 = zE'.1.1.1 :=
    linkEmb_injective k.le_succ (add_right_cancel (hpos.1.1.trans (by rw [hw1])))
  -- the vectors of the product at `zE` are also those at `zE'`
  have he' : ∀ d, IsLinkVector x j zE'.1.1 w.2 d (e d) := fun d ↦ by
    obtain ⟨zV, hV, hV1, hval, hrest⟩ := (isLinkVector_iff hn x j _ _ _ _).1 (he d)
    refine (isLinkVector_iff hn x j _ _ _ _).2 ⟨((zE'.1.1, zV.1.2), zV.2), ?_, rfl, hval, hrest⟩
    rw [hP] at hV hE' ⊢
    obtain ⟨⟨q, u, h₁, h₂⟩, -⟩ := hV
    refine ⟨⟨q, u, ?_, h₂⟩, hE'.2⟩
    rw [← hxE, ← h₁, hV1]
  have hv : ∀ d, IsLinkVector x j zE'.1.1 w'.2 d (e d) := fun d ↦ by
    have := hvec ⟨d, d.2.trans_le (Nat.sub_le _ _)⟩
    rw [dif_pos d.2] at this
    simpa [z, d.2] using this
  obtain ⟨c, -, hc⟩ := exists_collarFrame_coeff P hP hn (xE := zE'.1.1) ⟨zE', hE', rfl⟩
  have hf : w.2 = w'.2 := funext fun q ↦ by
    rcases lt_or_ge (q : ℕ) (n - k) with hq | hq
    · have hq' : (q : ℕ) < n - (k + 1) + 1 := by omega
      have hq₁ := (hc w.2 e he' (EuclideanSpace.single ⟨q, hq'⟩ 1)).trans
        (hc w'.2 e hv (EuclideanSpace.single ⟨q, hq'⟩ 1)).symm
      simpa [collarComb, Pi.single_apply] using hq₁
    · rw [((hW w hw).2 q).2 hq, ((hW' w' hw').2 q).2 hq]
  rwa [show w = w' from Prod.ext (Prod.ext (Prod.ext hw1 hpos.1.2) hpos.2) hf]

variable {m m' : ℕ} {K K' : Fin n → ℕ} {a b : SimplexCategory}

/-- The coordinates of the greatest codimension are among those of the double of the point
datum. -/
theorem notMem_stratumCoords_top {p : ℕ} (hp : p ∉ stratumCoords (k + 1) k) :
    p ∉ stratumCoords (k + 1) (k + 1) := fun h ↦
  hp (h.elim (fun h ↦ absurd h (by omega))
    fun h ↦ Or.inr ⟨h.1, (pow_dvd_pow 2 k.le_succ).trans h.2⟩)

/-- The values of the point of codimension `k + 1` have codimension `k` or `k + 1`. -/
theorem codim_pointShape (v : ConfigValue (pointShape n k)) : codim v = k ∨ codim v = k + 1 := by
  have h₁ : k ≤ codim v := v.1.ofTopology.2.down
  have h₂ : codim v ≤ k + 1 := Fin.is_le _
  omega

/-- A point of the strata of a configuration of the point uses only the coordinates of the
double, and so does its frame, whose vectors beyond `n - k` vanish. -/
theorem strata_support_pointShape (hn : k < n)
    {σ : StructuredFamily (fieldStructure (configType (pointShape n k))) m K a} (hσ : IsConfig σ)
    {β : Fin m} {zS : Point n a.len × ConfigValue (pointShape n k)} (h : zS ∈ strata σ β) :
    (∀ p ∉ stratumCoords (k + 1) k, zS.1.1.1 p = 0) ∧
      ∀ q : Fin n, (∀ p ∉ stratumCoords (k + 1) k, (zS.2.2 q).1 p = 0) ∧
        (n - k ≤ q → zS.2.2 q = 0) := by
  have hc := codim_pointShape zS.2
  obtain ⟨hs, hf⟩ := (hσ β).strata_support (by omega) h
  have hnot : ∀ p ∉ stratumCoords (k + 1) k, p ∉ stratumCoords (k + 1) (codim zS.2) :=
    fun p hp ↦ hc.elim (fun e ↦ e.symm ▸ hp) fun e ↦ e.symm ▸ notMem_stratumCoords_top hp
  exact ⟨fun p hp ↦ hs p (hnot p hp),
    fun q ↦ ⟨fun p hp ↦ (hf q).1 p (hnot p hp), fun hq ↦ (hf q).2 (by omega)⟩⟩

/-- Points of the strata of configurations of the point with the same codimension and the same
moved point and frame are equal. -/
theorem eq_of_moveFactor_eq (hn : k < n)
    {σ σ' : StructuredFamily (fieldStructure (configType (pointShape n k))) m K a}
    (hσ : IsConfig σ) (hσ' : IsConfig σ') {β : Fin m}
    {z z' : Point n a.len × ConfigValue (pointShape n k)} (hz : z ∈ strata σ β)
    (hz' : z' ∈ strata σ' β) (hc : codim z.2 = codim z'.2)
    (h : moveFactor k z = moveFactor k z') : z = z' := by
  obtain ⟨hs, hf⟩ := strata_support_pointShape hn hσ hz
  obtain ⟨hs', hf'⟩ := strata_support_pointShape hn hσ' hz'
  simp only [moveFactor, moveFrame, Prod.ext_iff, funext_iff] at h
  refine Prod.ext (Prod.ext (Prod.ext (collarMove_injOn hs hs' (funext h.1.1.1)) (funext h.1.1.2))
    h.1.2) (Prod.ext ?_ (funext fun q ↦ Prod.ext
      (collarMove_injOn (hf q).1 (hf' q).1 (funext (h.2 q).1)) (funext (h.2 q).2)))
  have : ∀ i, Subsingleton ((pointShape n k).Label i) := fun i ↦
    inferInstanceAs (Subsingleton (PLift _))
  exact WithTopology.ofTopology_injective _
    (Sigma.ext (Fin.ext hc) (Subsingleton.helim (by rw [Fin.ext hc]) _ _))

/-- The moved points of the double are collar points. -/
theorem isCollarPoint_moveFactor (hn : k < n)
    {σ : StructuredFamily (fieldStructure (configType (pointShape n k))) m K a} (hσ : IsConfig σ)
    {β : Fin m} {zS : Point n a.len × ConfigValue (pointShape n k)} (h : zS ∈ strata σ β) :
    IsCollarPoint k (moveFactor k zS) := by
  refine ⟨fun p hp ↦ collarMove_eq_zero _ hp, fun q ↦ ⟨fun p hp ↦ collarMove_eq_zero _ hp,
    fun hq ↦ ?_⟩⟩
  show (collarMove k (zS.2.2 q).1, (zS.2.2 q).2) = 0
  rw [((strata_support_pointShape hn hσ h).2 q).2 hq]
  exact Prod.ext (push_zero (wallCoord_injective k)) rfl

/-- When the link is not empty, strata with a smaller product are smaller. -/
theorem strata_subset_of_productStrata_subset (hx : X.IsLink (Fin.last k) x) (hn : k < n)
    {j : Fin (k + 1)} (hne : (X.link (Fin.last k) x j).Nonempty)
    {σ σ' : StructuredFamily (fieldStructure (configType (pointShape n k))) m K a}
    (hσ : IsConfig σ) (hσ' : IsConfig σ') {β : Fin m}
    (h : productStrata x (strata σ β) ⊆ productStrata x (strata σ' β)) :
    strata σ β ⊆ strata σ' β := by
  intro zS hS
  rcases codim_pointShape zS.2 with hc | hc
  · have hsub : productSet x (moveFactor k '' {z | z ∈ strata σ β ∧ codim z.2 = k}) ⊆
        productSet x (moveFactor k '' {z | z ∈ strata σ' β ∧ codim z.2 = k}) := fun z hz ↦
      (h (Or.inr hz)).resolve_left fun h' ↦ by
        have hle := codim_le_of_mem_productSet hz
        simp [codim, h'.1] at hle
    obtain ⟨zS', ⟨hS', hc'⟩, e⟩ := subset_of_productSet_subset hx hn hne
      (forall_mem_image.2 fun z hz ↦ isCollarPoint_moveFactor hn hσ hz.1)
      (forall_mem_image.2 fun z hz ↦ isCollarPoint_moveFactor hn hσ' hz.1) hsub
      (mem_image_of_mem _ ⟨hS, hc⟩)
    rwa [eq_of_moveFactor_eq hn hσ hσ' hS hS' (hc.trans hc'.symm) e.symm]
  · let z : Point n a.len × ConfigValue X :=
      ((moveFactor k zS).1, (WithTopology.toTopology ⊥ ⟨(Fin.last k).succ, x⟩,
        (moveFactor k zS).2))
    rcases h (show z ∈ productStrata x (strata σ β) from Or.inl ⟨rfl, zS, hS, hc, rfl⟩)
      with ⟨-, zS', hS', hc', e⟩ | h'
    · rwa [eq_of_moveFactor_eq hn hσ hσ' hS hS' (hc.trans hc'.symm) e]
    · have := codim_le_of_mem_productSet h'
      simp [z, codim] at this

/-- **The product determines the factor.** Configurations of the point with the same product with
a link which is not empty are equal. -/
theorem IsProductConfig.injective (hx : X.IsLink (Fin.last k) x) (hn : k < n) {j : Fin (k + 1)}
    (hne : (X.link (Fin.last k) x j).Nonempty)
    {σ σ' : StructuredFamily (fieldStructure (configType (pointShape n k))) m K a}
    {τ : StructuredFamily (fieldStructure (configType X)) m K a} (hσ : IsConfig σ)
    (hσ' : IsConfig σ') (h : IsProductConfig x σ τ) (h' : IsProductConfig x σ' τ) : σ = σ' :=
  hσ.eq_of_strata_eq hσ' (h.intervals_eq.symm.trans h'.intervals_eq) fun β ↦
    have e : productStrata x (strata σ β) = productStrata x (strata σ' β) :=
      (h.strata_eq β).symm.trans (h'.strata_eq β)
    (strata_subset_of_productStrata_subset hx hn hne hσ hσ' e.le).antisymm
      (strata_subset_of_productStrata_subset hx hn hne hσ' hσ e.ge)

variable {Y : SingularityShape n (k + 1)}

/-- A configuration has at most one product with a link. -/
theorem IsProductConfig.unique {σ : StructuredFamily (fieldStructure (configType Y)) m K a}
    {τ τ' : StructuredFamily (fieldStructure (configType X)) m K a} (h : IsProductConfig x σ τ)
    (h' : IsProductConfig x σ τ') (hτ : IsConfig τ) (hτ' : IsConfig τ') : τ = τ' :=
  hτ.eq_of_strata_eq hτ' (h.intervals_eq.trans h'.intervals_eq.symm) fun β ↦
    (h.strata_eq β).trans (h'.strata_eq β).symm

/-- Products commute with unions of parts pulled back along maps of parameters. -/
theorem IsProductConfig.of_pullback {σ : StructuredFamily (fieldStructure (configType Y)) m K a}
    {τ : StructuredFamily (fieldStructure (configType X)) m K a} (h : IsProductConfig x σ τ)
    {σ' : StructuredFamily (fieldStructure (configType Y)) m' K' b}
    {τ' : StructuredFamily (fieldStructure (configType X)) m' K' b}
    (hI : τ'.family.intervals = σ'.family.intervals)
    {c : C(Canon.TopologicalSimplex b.len, Canon.TopologicalSimplex a.len)}
    {S : Fin m' → Finset (Fin m)}
    (hσpart : ∀ γ p, p ∈ σ'.family.part γ ↔
      timeParam p ∈ σ'.family.intervals.box ∧ ∃ β ∈ S γ, (p.1, c p.2) ∈ σ.family.part β)
    (hσvalue : ∀ (p : σ'.family.total) (hp : (p.1.1, c p.1.2) ∈ σ.family.total),
      value σ' p = value σ ⟨(p.1.1, c p.1.2), hp⟩)
    (hτpart : ∀ γ p, p ∈ τ'.family.part γ ↔
      timeParam p ∈ τ'.family.intervals.box ∧ ∃ β ∈ S γ, (p.1, c p.2) ∈ τ.family.part β)
    (hτvalue : ∀ (p : τ'.family.total) (hp : (p.1.1, c p.1.2) ∈ τ.family.total),
      value τ' p = value τ ⟨(p.1.1, c p.1.2), hp⟩) : IsProductConfig x σ' τ' := by
  refine ⟨hI, fun γ ↦ ?_⟩
  ext z
  rw [mem_strata_pullback_iff hτpart hτvalue, hI]
  simp only [h.strata_eq, productStrata, productSet, mem_union, mem_ofPred_eq, mem_image,
    mem_strata_pullback_iff hσpart hσvalue]
  constructor
  · rintro ⟨hb, β, hβ, ⟨hx, zS, hS, hc, e⟩ | ⟨w, ⟨zS, ⟨hS, hc⟩, rfl⟩, j, zE, hE, e, hrest⟩⟩
    · simp only [moveFactor, Prod.ext_iff] at e
      refine Or.inl ⟨hx, ((zS.1.1, z.1.2), zS.2), ⟨?_, β, hβ, ?_⟩, hc,
        Prod.ext (Prod.ext (Prod.ext e.1.1.1 e.1.1.2) rfl) e.2⟩
      · show (zS.1.1.2, z.1.2) ∈ σ'.family.intervals.box
        rw [← e.1.1.2]
        exact hb
      · rw [show ((zS.1.1, c z.1.2), zS.2) = zS from Prod.ext (Prod.ext rfl e.1.2) rfl]
        exact hS
    · simp only [moveFactor, Prod.ext_iff] at e
      refine Or.inr ⟨_, ⟨((zS.1.1, z.1.2), zS.2), ⟨⟨?_, β, hβ, ?_⟩, hc⟩, rfl⟩, j, zE, hE,
        Prod.ext (Prod.ext e.1.1 e.1.2) rfl, hrest⟩
      · show (zS.1.1.2, z.1.2) ∈ σ'.family.intervals.box
        rw [← e.1.2]
        exact hb
      · rw [show ((zS.1.1, c z.1.2), zS.2) = zS from Prod.ext (Prod.ext rfl e.2) rfl]
        exact hS
  · rintro (⟨hx, zS, ⟨hb, β, hβ, hS⟩, hc, e⟩ |
      ⟨w, ⟨zS, ⟨⟨hb, β, hβ, hS⟩, hc⟩, rfl⟩, j, zE, hE, e, hrest⟩)
    · simp only [moveFactor, Prod.ext_iff] at e
      refine ⟨?_, β, hβ, Or.inl ⟨hx, _, hS, hc,
        Prod.ext (Prod.ext (Prod.ext e.1.1.1 e.1.1.2) (congrArg c e.1.2)) e.2⟩⟩
      show (z.1.1.2, z.1.2) ∈ σ'.family.intervals.box
      rw [e.1.1.2, e.1.2]
      exact hb
    · simp only [moveFactor, Prod.ext_iff] at e
      refine ⟨?_, β, hβ, Or.inr ⟨_, ⟨_, ⟨hS, hc⟩, rfl⟩, j, zE, hE,
        Prod.ext (Prod.ext e.1.1 e.1.2) (congrArg c e.2), hrest⟩⟩
      show (z.1.1.2, z.1.2) ∈ σ'.family.intervals.box
      rw [e.1.2, e.2]
      exact hb

/-- Products commute with the structure maps of the diagram of bordisms with fields. -/
theorem IsProductConfig.reindex {σ : StructuredFamily (fieldStructure (configType Y)) m K b}
    {τ : StructuredFamily (fieldStructure (configType X)) m K b} (h : IsProductConfig x σ τ)
    (φ : Fin m → Option (Fin m')) (g : ∀ i, Fin (K' i + 1) →o Fin (K i + 1)) (f : a ⟶ b) :
    IsProductConfig x (σ.reindex φ g f) (τ.reindex φ g f) :=
  h.of_pullback (c := Canon.TopologicalSimplex.map f)
    (S := fun γ ↦ Finset.univ.filter fun β ↦ φ β = some γ)
    (congrArg (fun I : IntervalGrid K b.len ↦ I.reindex g f) h.intervals_eq :)
    (fun _ _ ↦ ⟨fun ⟨hb, β, hφ, hp⟩ ↦ ⟨hb, β, Finset.mem_filter.2 ⟨Finset.mem_univ _, hφ⟩, hp⟩,
      fun ⟨hb, β, hφ, hp⟩ ↦ ⟨hb, β, (Finset.mem_filter.1 hφ).2, hp⟩⟩) (fun _ _ ↦ rfl)
    (fun _ _ ↦ ⟨fun ⟨hb, β, hφ, hp⟩ ↦ ⟨hb, β, Finset.mem_filter.2 ⟨Finset.mem_univ _, hφ⟩, hp⟩,
      fun ⟨hb, β, hφ, hp⟩ ↦ ⟨hb, β, (Finset.mem_filter.1 hφ).2, hp⟩⟩) (fun _ _ ↦ rfl)

end CobordismSingularities.Collar
