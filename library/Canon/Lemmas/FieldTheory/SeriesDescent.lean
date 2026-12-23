/-
Descent for Weiss covers with sums taken coefficient by coefficient.
-/
import Canon.FieldTheory.WeissDescent

/-!
# Descent with coefficientwise sums

The complexes considered here are cut out, for each open set and each degree, of one product
`Π a, P a`: the series with one coefficient for each index `a`.  In the Čech complex of a Weiss
cover a family of series is summable when, for each index, all but finitely many of the coefficients
vanish.  The descent of observables is proved in this form: descent for formal series modulo terms
of high degree and descent with completed direct sums follow from it.

## Main definitions

* `SeriesDescent.IsCechCochain`, `SeriesDescent.cechDifferential`,
  `SeriesDescent.cechAugmentation`: the Čech complex with coefficientwise sums.
* `SatisfiesSeriesDescent`: descent for all Weiss covers.

## Main results

* `SeriesDescent.isCosheaf_iff`: for series with coefficients in a finite set of indices this is
  descent with finite sums.
-/

open TopologicalSpace WeissDescent

noncomputable section

universe u v w

namespace SeriesDescent

variable {X : Type w} [TopologicalSpace X] {α : Type u} {P : α → Type v} [∀ a, AddCommGroup (P a)]
  {ι : Type w}

/-- For every `p` and every `p + 1` members of the cover a series of degree `m + p` on their
intersection, such that for each index only finitely many coefficients are nonzero. -/
def IsCechCochain (S : Opens X → ℤ → Set ((a : α) → P a)) (V : ι → Opens X) (m : ℤ)
    (c : CechFamily ((a : α) → P a) ι) : Prop :=
  (∀ (p : ℕ) (i : Fin (p + 1) → ι), c p i ∈ S (⨅ j, V (i j)) (m + p)) ∧
    ∀ a, {σ : Σ p : ℕ, Fin (p + 1) → ι | c σ.1 σ.2 a ≠ 0}.Finite

/-- The total differential of the Čech complex on degree `m`, with coefficientwise sums. -/
def cechDifferential (d : ((a : α) → P a) → (a : α) → P a) (m : ℤ)
    (c : CechFamily ((a : α) → P a) ι) : CechFamily ((a : α) → P a) ι :=
  fun p i a => d (c p i) a +
    m.negOnePow • ∑ q : Fin (p + 2), ∑ᶠ j : ι,
      (q : ℤ).negOnePow • c (p + 1) (Fin.insertNth q j i) a

/-- The map of the Čech complex to the series on the whole: the coefficientwise sum over the single
members. -/
def cechAugmentation (c : CechFamily ((a : α) → P a) ι) : (a : α) → P a :=
  fun a => ∑ᶠ j : ι, c 0 (fun _ => j) a

end SeriesDescent

/-- For every Weiss cover of an open `U` the map of the Čech complex with coefficientwise sums to
the complex of `U` is a quasi-isomorphism. -/
def SatisfiesSeriesDescent {X : Type w} [TopologicalSpace X] {α : Type u} {P : α → Type v}
    [∀ a, AddCommGroup (P a)] (S : Opens X → ℤ → Set ((a : α) → P a))
    (d : ((a : α) → P a) → (a : α) → P a) : Prop :=
  ∀ (U : Opens X) (ι : Type w) (V : ι → Opens X), U.IsWeissCover V →
    IsQuasiIsoOn (fun m => {c | SeriesDescent.IsCechCochain S V m c})
      (SeriesDescent.cechDifferential d) (S U) (fun _ => d) SeriesDescent.cechAugmentation

/-- A quasi-isomorphism stays one when the differential of the source and the map are changed
outside its pieces. -/
theorem IsQuasiIsoOn.congr {A B : Type*} [AddCommGroup A] [AddCommGroup B] {C : ℤ → Set A}
    {dC dC' : ℤ → A → A} {D : ℤ → Set B} {dD : ℤ → B → B} {f f' : A → B}
    (h : IsQuasiIsoOn C dC D dD f) (hd : ∀ m, ∀ c ∈ C m, dC' m c = dC m c)
    (hf : ∀ m, ∀ c ∈ C m, f' c = f c) : IsQuasiIsoOn C dC' D dD f' where
  source :=
    { zero_mem := h.source.zero_mem
      sub_mem := h.source.sub_mem
      d_mem := fun m c hc => hd m c hc ▸ h.source.d_mem m c hc
      d_sub := fun m a ha b hb => by
        rw [hd m a ha, hd m b hb, hd m _ (h.source.sub_mem m a ha b hb), h.source.d_sub m a ha b hb]
      d_d := fun m c hc => by
        rw [hd m c hc, hd _ _ (h.source.d_mem m c hc), h.source.d_d m c hc] }
  target := h.target
  map_mem m c hc := hf m c hc ▸ h.map_mem m c hc
  map_sub m a ha b hb := by
    rw [hf m a ha, hf m b hb, hf m _ (h.source.sub_mem m a ha b hb), h.map_sub m a ha b hb]
  map_d m c hc := by
    rw [hd m c hc, hf m c hc, hf _ _ (h.source.d_mem m c hc), h.map_d m c hc]
  exists_cocycle m x hx hdx := by
    obtain ⟨c, hc, hdc, y, hy, e⟩ := h.exists_cocycle m x hx hdx
    exact ⟨c, hc, (hd m c hc).trans hdc, y, hy, by rw [hf m c hc, e]⟩
  exists_primitive m c hc hdc y hy e := by
    obtain ⟨b, hb, e'⟩ := h.exists_primitive m c hc ((hd m c hc).symm.trans hdc) y hy
      ((hf m c hc).symm.trans e)
    exact ⟨b, hb, (hd _ b hb).trans e'⟩

namespace SeriesDescent

variable {X : Type w} [TopologicalSpace X] {α : Type u} {P : α → Type v} [∀ a, AddCommGroup (P a)]
  {S : Opens X → ℤ → Set ((a : α) → P a)} {s : Finset α}

/-- A family of series with coefficients in a finite set is summable when it is finite. -/
theorem isCechCochain_iff (hs : ∀ U q, ∀ x ∈ S U q, ∀ a ∉ s, x a = 0) {ι : Type w}
    {V : ι → Opens X} {m : ℤ} {c : CechFamily ((a : α) → P a) ι} :
    IsCechCochain S V m c ↔ WeissDescent.IsCechCochain S V m c := by
  refine and_congr_right fun hc => ⟨fun h => (s.finite_toSet.biUnion fun a _ => h a).subset
    fun σ hσ => ?_, fun h a => h.subset fun σ hσ h0 => hσ (congrFun h0 a)⟩
  obtain ⟨a, ha⟩ := Function.ne_iff.1 hσ
  exact Set.mem_biUnion (not_imp_comm.1 (hs _ _ _ (hc σ.1 σ.2) a) ha) ha

/-- **Coefficientwise and finite sums.**  For series with coefficients in a finite set of indices
descent with coefficientwise sums is descent with finite sums. -/
theorem isCosheaf_iff {d : ((a : α) → P a) → (a : α) → P a}
    (hs : ∀ U q, ∀ x ∈ S U q, ∀ a ∉ s, x a = 0) : IsCosheaf S d ↔ SatisfiesSeriesDescent S d := by
  have happ {J : Type w} {f : J → (a : α) → P a} (hf : Function.HasFiniteSupport f) (a : α) :
      (∑ᶠ j, f j) a = ∑ᶠ j, f j a := map_finsum (Pi.evalAddMonoidHom P a) hf
  have hfin {ι : Type w} {V : ι → Opens X} {m : ℤ} {c : CechFamily ((a : α) → P a) ι}
      (hc : WeissDescent.IsCechCochain S V m c) (p : ℕ) : Function.HasFiniteSupport (c p) :=
    hc.2.preimage (f := fun i => (⟨p, i⟩ : Σ p : ℕ, Fin (p + 1) → ι))
      fun _ _ _ _ h => eq_of_heq (Sigma.mk.inj h).2
  have hd {ι : Type w} {V : ι → Opens X} (m : ℤ) (c : CechFamily ((a : α) → P a) ι)
      (hc : WeissDescent.IsCechCochain S V m c) :
      WeissDescent.cechDifferential d m c = cechDifferential d m c := by
    funext p i a
    simp only [WeissDescent.cechDifferential, cechDifferential, Pi.add_apply, Pi.smul_apply,
      Finset.sum_apply]
    congr 2
    refine Finset.sum_congr rfl fun r _ => ?_
    have hr : Function.HasFiniteSupport fun j => c (p + 1) (Fin.insertNth r j i) :=
      (hfin hc (p + 1)).preimage (f := fun j => Fin.insertNth (α := fun _ => ι) r j i)
        fun j _ j' _ h => by simpa using congrFun h r
    rw [happ hr, smul_finsum' _ (hr.subset fun j hj h => hj (congrFun h a))]
  have ha {ι : Type w} {V : ι → Opens X} (m : ℤ) (c : CechFamily ((a : α) → P a) ι)
      (hc : WeissDescent.IsCechCochain S V m c) :
      WeissDescent.cechAugmentation c = cechAugmentation c :=
    funext fun a => happ ((hfin hc 0).preimage (f := fun j _ => j) fun _ _ _ _ h => congrFun h 0) a
  refine forall_congr' fun U => forall_congr' fun ι => forall_congr' fun V =>
    forall_congr' fun hV => ?_
  simp only [isCechCochain_iff hs]
  exact ⟨fun h => h.congr (fun m c hc => (hd m c hc).symm) fun m c hc => (ha m c hc).symm,
    fun h => h.congr hd ha⟩

end SeriesDescent
