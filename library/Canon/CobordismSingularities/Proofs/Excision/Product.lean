import Canon.CobordismSingularities.Proofs.Excision.Band
import Canon.CobordismSingularities.Proofs.Excision.ConfigSplit
import Canon.CobordismSingularities.Proofs.Excision.SingleBand
import Canon.CobordismSingularities.Proofs.Excision.TopLinkage

/-!
# The allowed sets of the band and their products

A point with its value is allowed off the deepest stratum and its wall, or, for a label `x`, on
the deepest stratum with that label and where the band has positive weight at `x`.  These sets are
open.  A family inside the set of `x` is the product
with the link at `x` part by part, and one inside the other set has no deepest stratum.  The
linkage of the band joins no two parts.

## Main definitions

* `CobordismSingularities.Excision.bandLower X`, `bandUpper X x`: the allowed sets of points with
  values.
* `CobordismSingularities.Excision.bandParts X`: the parts inside one of them.

## Main results

* `CobordismSingularities.Excision.isPartProperty_bandParts`.
* `CobordismSingularities.Excision.IsBand.isProductPart`: allowed families are products.
* `CobordismSingularities.Excision.IsBand.mem_part_of_linked`: parts respect the linkage.
* `CobordismSingularities.Excision.forget_mem_lowerSub`, `forget_mem_collarPartSub`: the single
  families of the two kinds.
-/

open CategoryTheory Simplicial Opposite Set Canon Canon.Bordism
open CobordismLow.Opens (fieldBord value)
open CobordismLow.Generic (atParam)
open CobordismSingularities.Generic (InLevel)

noncomputable section

namespace CobordismSingularities.Excision

open CobordismLow
open CobordismLow.Tower (PartProperty IsPartProperty singleSub)

variable {n k : ℕ}

variable (X : SingularityShape n (k + 1))

/-- The allowed set of the lower part: off the deepest stratum and its wall. -/
def bandLower : Set (Canon.Bordism.Ambient n × BandValue X) :=
  {z | codim z.2.1 ≤ k ∧ coordPart n z.1.1 0 ≠ 0}

/-- The allowed set of a label: the deepest stratum with that label and the band where it has
positive weight at the label. -/
def bandUpper (x : X.Label (Fin.last k).succ) : Set (Canon.Bordism.Ambient n × BandValue X) :=
  {z | z.2.1.1.ofTopology = ⟨(Fin.last k).succ, x⟩} ∪ {z | codim z.2.1 ≤ k ∧ 0 < z.2.2 x}

/-- A property of the label of a value is open. -/
theorem isOpen_labelProperty (P : WithDiscreteTopology (Σ j, X.Label j) → Prop) :
    IsOpen (Set.ofPred fun z : Canon.Bordism.Ambient n × BandValue X ↦ P z.2.1.1) :=
  (isOpen_discrete {l | P l}).preimage (continuous_fst.comp (continuous_fst.comp continuous_snd))

/-- The lower set is open. -/
theorem isOpen_bandLower : IsOpen (bandLower X) :=
  (isOpen_labelProperty X fun l ↦ (l.ofTopology.1 : ℕ) ≤ k).inter (isOpen_ne.preimage
    ((continuous_apply (n + 2 + 0)).comp (continuous_fst.comp continuous_fst)))

/-- The sets of the labels are open. -/
theorem isOpen_bandUpper (x : X.Label (Fin.last k).succ) : IsOpen (bandUpper X x) :=
  (isOpen_labelProperty X fun l ↦ l.ofTopology = ⟨(Fin.last k).succ, x⟩).union
    ((isOpen_labelProperty X fun l ↦ (l.ofTopology.1 : ℕ) ≤ k).inter (isOpen_lt continuous_const
      ((continuous_apply x).comp (continuous_snd.comp continuous_snd))))

/-- The parts inside one of the allowed sets. -/
def bandParts : PartProperty (bandType X) :=
  valueParts (D := bandType X) (labelSets (D := bandType X) (bandLower X) (bandUpper X))

/-- The parts inside one of the allowed sets form a property of parts. -/
theorem isPartProperty_bandParts : IsPartProperty (bandParts X) :=
  isPartProperty_valueParts (D := bandType X)
    (isOpen_labelSets (D := bandType X) (isOpen_bandLower X) (isOpen_bandUpper X))

variable {X} {m : ℕ} {K : Fin n → ℕ} {a : SimplexCategory}

/-- Members of the class have a configuration under them and a band at every parameter. -/
theorem mem_bandSub_iff {d : Local.Index n} {L : SimplexCategoryᵒᵖ}
    (σ : ((fieldBord (bandType X)).obj d).obj L) : (bandSub X).Mem σ ↔
      (∀ s, IsBand (atParam (σ : StructuredFamily (fieldStructure (bandType X)) _ _ _) s)) ∧
        IsConfig (forgetBand (σ : StructuredFamily (fieldStructure (bandType X)) _ _ _)) :=
  Iff.rfl

variable {σ : StructuredFamily (fieldStructure (bandType X)) m K a}

/-- A family all of whose members have the band has it. -/
theorem IsBand.of_atParam (h : ∀ s, IsBand (atParam σ s)) : IsBand σ := by
  let pt : Canon.TopologicalSimplex 0 := stdSimplex.vertex 0
  let up : ∀ p : σ.family.total, (atParam σ p.1.2).family.total := fun p ↦ ⟨(p.1.1, pt),
    let ⟨β, hβ⟩ := mem_iUnion.1 p.2; mem_iUnion.2 ⟨β, hβ⟩⟩
  let down : ∀ s, (atParam σ s).family.total → σ.family.total := fun s p ↦ ⟨(p.1.1, s),
    let ⟨β, hβ⟩ := mem_iUnion.1 p.2; mem_iUnion.2 ⟨β, hβ⟩⟩
  have hcol : ∀ p q : σ.family.total, ∀ e : collarPoint k q.1 = collarPoint k p.1,
      ∃ q' : (atParam σ p.1.2).family.total, down _ q' = q ∧
        collarPoint k q'.1 = collarPoint k (up p).1 := by
    rintro p ⟨⟨y, s⟩, hq⟩ e
    obtain rfl : s = p.1.2 := (congrArg Prod.snd e :)
    exact ⟨up ⟨(y, p.1.2), hq⟩, rfl,
      Prod.ext (congrArg (fun w : Point n a.len ↦ w.1) e :) rfl⟩
  refine ⟨fun p hp hr ↦ ?_, fun p q hp hq hr e β hβ ↦ ?_, fun p q hp hr e x hx ↦ ?_,
    fun p hp ↦ (h p.1.2).off (up p) hp⟩
  · obtain ⟨x, f, hf, hall, hex⟩ := (h p.1.2).product (up p) hp hr
    refine ⟨x, f, hf, fun q e hq ↦ ?_, fun z hz ↦ ?_⟩
    · obtain ⟨q, rfl, e'⟩ := hcol p q e
      obtain ⟨⟨w, hw, j, zE, hE, h₁, h₂, h₃⟩, hband⟩ := hall q e' hq
      obtain rfl := hw
      exact ⟨⟨_, rfl, j, zE, hE,
        Prod.ext (congrArg (fun w : Point n 0 ↦ w.1) h₁ :) rfl, h₂, h₃⟩, hband⟩
    · obtain ⟨w, rfl, j, zE, hE, h₁, h₂, h₃⟩ := hz
      obtain ⟨q, hq, hqz⟩ := hex ((z.1.1, pt), z.2)
        ⟨_, rfl, j, zE, hE, Prod.ext (congrArg (fun z : Point n a.len ↦ z.1) h₁ :) rfl, h₂, h₃⟩
      refine ⟨down _ q, Prod.ext (congrArg (fun w : Point n 0 ↦ w.1) hq :) rfl,
        Prod.ext (Prod.ext (congrArg (fun w : Point n 0 × ConfigValue X ↦ w.1.1) hqz :) ?_)
          (congrArg Prod.snd hqz :)⟩
      exact (congrArg (fun z : Point n a.len ↦ z.2) h₁ :).symm
  · obtain ⟨q, rfl, e'⟩ := hcol p q e
    exact (h p.1.2).part (up p) q hp hq hr e' β hβ
  · obtain ⟨q, rfl, e'⟩ := hcol p q e
    exact (h p.1.2).wall (up p) q hp hr e' x hx

variable {l : ℕ}

/-- Points at one time and parameter with the same absolute top radial and top coordinates lie
over one point of the collar. -/
theorem collarPoint_eq_of_coords {p q : Point n l} (ht : timeParam p = timeParam q)
    (h₀ : |coordPart n p.1.1 0| = |coordPart n q.1.1 0|)
    (h : ∀ r, InLevel (k + 1) (k + 1) r → coordPart n p.1.1 r = coordPart n q.1.1 r) :
    collarPoint k p = collarPoint k q := by
  refine Prod.ext (Prod.ext (funext fun r ↦ ?_) (congrArg Prod.fst ht :)) (congrArg Prod.snd ht :)
  by_cases hr : r ∈ collarCoords k
  · show indicator _ _ r = indicator _ _ r
    rw [indicator_of_mem hr, indicator_of_mem hr]
    rcases mem_insert_iff.1 hr with rfl | hr'
    · simpa [fold] using h₀
    · rcases hr' with hr' | hr'
      · omega
      · have : ¬ r < 1 := by omega
        simp [fold, this, h r (Or.inr hr')]
  · show indicator _ _ r = indicator _ _ r
    rw [indicator_of_notMem hr, indicator_of_notMem hr]

/-- **Allowed families are products.** A part of a configuration with the band all of whose
points lie in the set of a label is the product with the link at it. -/
theorem IsBand.isProductPart (hσ : IsBand σ) {x : X.Label (Fin.last k).succ} {β : Fin m}
    (h : ∀ p : σ.family.total, p.1 ∈ σ.family.part β →
      (p.1.1, value σ p) ∈ bandUpper X x) : IsProductPart x (forgetBand σ) β := by
  refine ⟨fun z hz hk ↦ ?_, ?_⟩
  · obtain ⟨p, hp, rfl⟩ := hz
    rcases h ⟨p, σ.family.mem_total_of_mem_part hp⟩ hp with h | ⟨h, -⟩
    · exact h
    · exact absurd h (not_le.2 hk)
  have key : ∀ p : σ.family.total, p.1 ∈ σ.family.part β → codim (value σ p).1 ≤ k →
      |coordPart n p.1.1.1 0| ≤ 1 ∧ ∃ f, IsCollarFrame k f ∧
        foldedPoint p.1 (value σ p).1 ∈ productSet x {(collarPoint k p.1, f)} ∧
        ∀ z ∈ productSet x {(collarPoint k p.1, f)}, ∃ q : σ.family.total,
          q.1 ∈ σ.family.part β ∧ foldedPoint q.1 (value σ q).1 = z := fun p hp hk ↦ by
    have hpos : 0 < (value σ p).2 x := by
      rcases h p hp with h | ⟨-, h⟩
      · refine absurd hk (not_le.2 ?_)
        simp [codim, show (value σ p).1.1.ofTopology = ⟨(Fin.last k).succ, x⟩ from h]
      · exact h
    have hr : |coordPart n p.1.1.1 0| < 1 := not_le.1 fun hr ↦ by
      simp [hσ.off p (Or.inr hr)] at hpos
    obtain ⟨y, f, hf, hall, hex⟩ := hσ.product p hk hr.le
    obtain ⟨hmem, hband⟩ := hall p rfl hk
    obtain rfl : x = y := by
      by_contra hne
      simp [hband, bandWeight, indicator_of_notMem (show x ∉ ({y} : Set _) from hne)] at hpos
    refine ⟨hr.le, f, hf, hmem, fun z hz ↦ ?_⟩
    obtain ⟨q, hq, rfl⟩ := hex z hz
    exact ⟨q, hσ.part p q hk (codim_le_of_mem_productSet hz) hr.le hq β hp, rfl⟩
  refine ⟨{w | ∃ p : σ.family.total, p.1 ∈ σ.family.part β ∧ codim (value σ p).1 ≤ k ∧
    IsCollarFrame k w.2 ∧ w.1 = collarPoint k p.1 ∧
      ∀ z ∈ productSet x {w}, ∃ q : σ.family.total,
        q.1 ∈ σ.family.part β ∧ foldedPoint q.1 (value σ q).1 = z},
    fun w ⟨p, _, _, hf, hw, _⟩ ↦ ⟨fun r hr ↦ by rw [hw]; exact indicator_of_notMem hr _, hf⟩,
    fun z hz ↦ ⟨fun hmem ↦ ?_, fun hmem ↦ ?_⟩⟩
  · obtain ⟨p, hp, rfl⟩ := hmem
    obtain ⟨-, f, hf, ⟨w, rfl, hprod⟩, hex⟩ :=
      key ⟨p, σ.family.mem_total_of_mem_part hp⟩ hp hz
    exact ⟨_, ⟨⟨p, σ.family.mem_total_of_mem_part hp⟩, hp, hz, hf, rfl, hex⟩, hprod⟩
  · obtain ⟨w, ⟨p, hp, hk, hf, hw, hex⟩, hprod⟩ := hmem
    obtain ⟨q, hq, rfl⟩ := hex z ⟨w, rfl, hprod⟩
    exact ⟨q.1, hq, rfl⟩

/-- **Parts respect the linkage.** Two linked points of a configuration with the band lie in the
same part. -/
theorem IsBand.mem_part_of_linked (hσ : IsBand σ) (hc : IsConfig (forgetBand σ))
    {p q : σ.family.total} (hs : p.1.2 = q.1.2)
    (hR : (pointValue σ p, pointValue σ q) ∈ bandLinkage (bandType X) k) {β : Fin m}
    (hp : p.1 ∈ σ.family.part β) : q.1 ∈ σ.family.part β := by
  obtain ⟨ht, h₀, hle, hbody⟩ := hR
  have ht' : timeParam p.1 = timeParam q.1 := Prod.ext ht hs
  have h₀' : |coordPart n p.1.1.1 0| = |coordPart n q.1.1.1 0| :=
    (sq_eq_sq_iff_abs_eq_abs _ _).1 h₀
  obtain ⟨γ, hγ⟩ := mem_iUnion.1 q.2
  have hr : |coordPart n p.1.1.1 0| ≤ 1 := (sq_le_one_iff_abs_le_one _).1 hle
  -- the top radial vanishes on the deepest stratum
  have htop : ∀ (u : σ.family.total) (δ : Fin m), u.1 ∈ σ.family.part δ →
      k < codim (value σ u).1 → coordPart n u.1.1.1 0 = 0 := fun u δ hu hk ↦
    (hc δ).support u hu 0 fun hmem ↦ by
      rcases hmem with h | ⟨h, -⟩
      · have : codim (value (forgetBand σ) u) = codim (value σ u).1 := rfl
        omega
      · omega
  -- a point with vanishing top radial is linked with the point of the deepest stratum below it
  have hcone : ∀ (u v : σ.family.total) (δ ε : Fin m), u.1 ∈ σ.family.part δ →
      v.1 ∈ σ.family.part ε → k < codim (value σ v).1 → coordPart n u.1.1.1 0 = 0 →
      (∀ r, InLevel (k + 1) (k + 1) r → coordPart n u.1.1.1 r = coordPart n v.1.1.1 r) →
      (pointValue (forgetBand σ) u, pointValue (forgetBand σ) v) ∈ coneLinkage X :=
    fun u v δ ε hu hv hk h0 hb ↦ by
      refine ⟨(value σ u).1.1.ofTopology.1, Fin.last (k + 1), Fin.le_last _,
        ((hc δ).standIn u hu).tag, ?_, fun _ ↦ ?_, fun r hmem ↦ ?_⟩
      · refine ((hc ε).standIn v hv).tag.trans ?_
        have hle : codim (value σ v).1 ≤ k + 1 := Nat.lt_succ_iff.1 (Fin.isLt _)
        show ((codim (value σ v).1 : ℕ) : ℝ) = ((Fin.last (k + 1) : ℕ) : ℝ)
        rw [show codim (value σ v).1 = k + 1 by omega, Fin.val_last]
      · show coordPart n u.1.1.1 (k + 1 - (Fin.last (k + 1) : ℕ)) = 0
        rwa [Fin.val_last, Nat.sub_self]
      · simp only [Fin.val_last, Nat.sub_self] at hmem ⊢
        rcases hmem with h | h
        · omega
        · simpa [fold, pointValue] using hb r (Or.inr h)
  rcases lt_or_ge k (codim (value σ q).1) with hkq | hkq
  · exact hc.mem_part_of_linked hs ht (hcone p q β γ hp hγ hkq
      (abs_eq_zero.1 (by rw [h₀', htop q γ hγ hkq, abs_zero])) hbody) hp
  rcases lt_or_ge k (codim (value σ p).1) with hkp | hkp
  · have hpγ : p.1 ∈ σ.family.part γ := hc.mem_part_of_linked hs.symm ht.symm
      (hcone q p γ β hγ hp hkp (abs_eq_zero.1 (by rw [← h₀', htop p β hp hkp, abs_zero]))
        fun r hr ↦ (hbody r hr).symm) hγ
    obtain rfl : β = γ := by
      by_contra hne
      exact Set.disjoint_left.1 (σ.family.disjoint hne) hp hpγ
    exact hγ
  exact hσ.part p q hkp hkq hr (collarPoint_eq_of_coords ht' h₀' hbody).symm β hp

/-- The labels of a configuration with the band respect the linkage. -/
theorem IsBand.isLinkedConst_part (hσ : IsBand σ) (hc : IsConfig (forgetBand σ)) :
    IsLinkedConst (bandLinkage (bandType X) k) σ (Tower.labelAt σ.family) := fun p _ hs _ hR ↦
  (Tower.labelAt_eq (hσ.mem_part_of_linked hc hs hR (Tower.mem_part_labelAt σ.family p))).symm

/-- A point of a family with the band is in the sets of two labels only if they are equal. -/
theorem IsBand.label_unique (hσ : IsBand σ) (p : σ.family.total) {x y : X.Label (Fin.last k).succ}
    (hx : (p.1.1, value σ p) ∈ bandUpper X x) (hy : (p.1.1, value σ p) ∈ bandUpper X y) :
    x = y := by
  rcases lt_or_ge k (codim (value σ p).1) with hk | hk
  · rcases hx with hx | ⟨hx, -⟩
    · rcases hy with hy | ⟨hy, -⟩
      · exact eq_of_heq (Sigma.mk.inj_iff.1 (hx.symm.trans hy)).2
      · exact absurd hy (not_le.2 hk)
    · exact absurd hx (not_le.2 hk)
  have hpos : ∀ z, (p.1.1, value σ p) ∈ bandUpper X z → 0 < (value σ p).2 z := by
    rintro z (h | ⟨-, h⟩)
    · refine absurd hk (not_le.2 ?_)
      simp [codim, show (value σ p).1.1.ofTopology = ⟨(Fin.last k).succ, z⟩ from h]
    · exact h
  have hr : |coordPart n p.1.1.1 0| < 1 := not_le.1 fun hr ↦ by
    simpa [hσ.off p (Or.inr hr)] using hpos x hx
  obtain ⟨w, f, -, hall, -⟩ := hσ.product p hk hr.le
  have hw : ∀ z, (p.1.1, value σ p) ∈ bandUpper X z → z = w := fun z hz ↦ by
    by_contra hne
    simpa [(hall p rfl hk).2, bandWeight, indicator_of_notMem (show z ∉ ({w} : Set _) from hne)]
      using hpos z hz
  rw [hw x hx, hw y hy]

/-- The single families of the lower set forget to configurations without deepest stratum. -/
theorem forget_mem_lowerSub {d : Local.Index n} {L : SimplexCategoryᵒᵖ}
    (σ : ((fieldBord (bandType X)).obj d).obj L)
    (h : (valueSetSub (D := bandType X) (bandLower X) (isOpen_bandLower X) (bandSub X)).Mem σ) :
    (lowerSub X).Mem (((forgetWeight (configType X) (BandWeight X)).app d).app L σ) :=
  ⟨h.2.2, fun p ↦ (h.1 p).1⟩

/-- The single families of a label forget to products with its link. -/
theorem forget_mem_collarPartSub {d : Local.Index n} {L : SimplexCategoryᵒᵖ}
    {x : X.Label (Fin.last k).succ} (σ : ((fieldBord (bandType X)).obj d).obj L)
    (h : (valueSetSub (D := bandType X) (bandUpper X x) (isOpen_bandUpper X x) (bandSub X)).Mem σ) :
    (collarPartSub X x).Mem (((forgetWeight (configType X) (BandWeight X)).app d).app L σ) :=
  ⟨h.2.2, fun _ ↦ (IsBand.of_atParam ((mem_bandSub_iff σ).1 h.2).1).isProductPart
    fun p _ ↦ h.1 p⟩

/-- The single families of two labels meet in the lower part. -/
theorem valueSetSub_bandUpper_inter_le (x y : X.Label (Fin.last k).succ) (hne : x ≠ y) :
    Local.Sub.inter
        (valueSetSub (D := bandType X) (bandUpper X x) (isOpen_bandUpper X x) (bandSub X))
        (valueSetSub (D := bandType X) (bandUpper X y) (isOpen_bandUpper X y) (bandSub X)) ≤
      valueSetSub (D := bandType X) (bandLower X) (isOpen_bandLower X) (bandSub X) :=
  fun _ _ σ h ↦ ⟨fun p ↦ (hne ((IsBand.of_atParam ((mem_bandSub_iff σ).1 h.1.2).1).label_unique p
    (h.1.1 p) (h.2.1 p))).elim, h.1.2⟩

end CobordismSingularities.Excision
