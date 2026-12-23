/-
Small open parts of complexes around a point.
-/
import Canon.Lemmas.DefectTQFT.Bord.OpenStar
import Canon.Lemmas.DefectTQFT.SmoothBord.OpenPartTransport
import Canon.Lemmas.DefectTQFT.SmoothBord.VertexCharts

/-!
# Small open parts of complexes

Open parts of a complex around a point go along with isomorphisms of the complex, and with
isomorphisms of the link if the point is a vertex in a stratum of positive dimension.

## Main definition and results

* `DefectTQFT.StratifiedComplex.IsLocally`: a complex looks around a point like a stratified
  Euclidean space of a given set.
* `DefectTQFT.StratifiedComplex.of_equivalent_link`: what depends on the open star of a vertex is
  determined by the label and the link.
* `DefectTQFT.StratifiedComplex.IsLocally.iso`, `DefectTQFT.StratifiedComplex.IsLocally.of_link`:
  invariance.
-/

open Set Filter Topology SignedModel OrientedStratified

noncomputable section

universe u v

namespace DefectTQFT.StratifiedComplex

variable {n c d : ℕ} {L : Fin (n + 1) → Type u} {P Q : StratifiedComplex L c}
  {C : ∀ j, Set (Fin j → ℝ)}

section OpenPart

variable {X : Type v} [TopologicalSpace X] {S : Stratification C d X} {l : X → Σ i, L i}
  {f : X → P.Space}

/-- The open star of a vertex in complexes that agree around it. -/
def AgreeAround.star {v : ℕ} (h : AgreeAround P Q v) :
    {w : P.Space | 0 < w.1 v} ≃ₜ {w : Q.Space | 0 < w.1 v} where
  toFun w := ⟨⟨w.1.1, h.mem_points w.2⟩, w.2⟩
  invFun w := ⟨⟨w.1.1, h.symm.mem_points w.2⟩, w.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- An open part in the open star of a vertex is one of each complex that agrees there. -/
theorem AgreeAround.isOpenPart {v : ℕ} (hA : AgreeAround P Q v) (h : P.IsOpenPart S l f)
    (hv : ∀ z, 0 < (f z).1 v) :
    Q.IsOpenPart S l fun z => ⟨(f z).1, hA.mem_points (hv z)⟩ := by
  have key {k : ℕ} {Z : Type v} [TopologicalSpace Z] {C : Set (Fin k → ℝ)} {g : Z → X}
      {e : OpenPartialHomeomorph Z (SignedModel C)} (he : P.IsOriented (f ∘ g) e) :
      Q.IsOriented (fun z => ⟨(f (g z)).1, hA.mem_points (hv (g z))⟩) e := by
    intro s hs hsQ z hz hzs hi
    have hsup : P.support (f (g z)).1 = s := (hA.support_eq (hv (g z))).symm.trans hzs
    have hvs : v ∈ s := hsup ▸ (ne_zero_iff_mem_support (f (g z)) v).1 (hv (g z)).ne'
    have hT : P.IsTop s := by
      obtain ⟨y, hy, hyc⟩ := hsQ
      exact ⟨y, (hA.label_eq _ hvs).trans hy, hyc⟩
    rw [← hA.orient_eq _ hvs hT]
    exact he hs hT z hz hsup hi
  refine ⟨?_, fun x => ?_, h.mem_stratum, fun he => key (g := id) (h.isOriented he),
    fun he => key (g := Subtype.val) (h.isOriented_stratum he)⟩
  · exact ((isOpen_star v).isOpenEmbedding_subtypeVal.comp hA.star.isOpenEmbedding).comp
      (.of_comp (fun z => (⟨f z, hv z⟩ : {w : P.Space | 0 < w.1 v}))
        (isOpen_star v).isOpenEmbedding_subtypeVal h.isOpenEmbedding)
  · rw [labelAt, hA.support_eq (hv x), ← hA.label_eq _ ((ne_zero_iff_mem_support _ v).1 (hv x).ne')]
    exact h.labelAt_eq x

end OpenPart

/-- What depends on the open star of a vertex alone is the same at vertices of a stratum of positive
dimension that have equivalent links and the same label. -/
theorem of_equivalent_link {motive : ∀ {P : StratifiedComplex L c}, P.Space → Prop}
    (iso : ∀ {P Q : StratifiedComplex L c} (E : Iso P Q) {p}, motive p → motive (E.toHomeomorph p))
    (star : ∀ {P Q : StratifiedComplex L c} {v} (_ : AgreeAround P Q v) {p : P.Space} {q : Q.Space},
      0 < p.1 v → q.1 = p.1 → motive p → motive q)
    {v w : ℕ} {x : Σ i, L i} (hx : c < x.1) (hv : P.label {v} = some x) (hw : Q.label {w} = some x)
    (e : Equivalent (P.link v) (Q.link w)) {p : P.Space} (hp : p.1 = Pi.single v 1) {q : Q.Space}
    (hq : q.1 = Pi.single w 1) (h : motive p) : motive q := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt hx
  have hk' : k + 1 + c = x.1 := by omega
  obtain ⟨e⟩ := e
  have hvl (R : StratifiedComplex L c) (a : ℕ) : a ∉ (R.link a).vertices := fun h =>
    (mem_faces_link.1 h).1 (Finset.mem_singleton_self a)
  have hP := agreeAround_coneOver hv hk' k.succ_pos
  have hQ := agreeAround_coneOver hw hk' k.succ_pos
  obtain ⟨E, hE, -⟩ := exists_iso_coneOver e (hvl P v) (hvl Q w) x (by omega)
  have hpv : 0 < p.1 v := by simp [hp]
  have h2 := hE ⟨p.1, hP.mem_points hpv⟩ (by simp [hp])
  exact star hQ.symm (by simp [h2]) (hq.trans h2.symm)
    (iso E (star hP (q := ⟨p.1, hP.mem_points hpv⟩) hpv rfl h))

/-- Around the point `p` the complex `P` has arbitrarily small open parts in `N`. -/
def IsLocally (P : StratifiedComplex L c)
    (N : Set (Stratification C d (Euc d) × (Euc d → Σ i, L i))) (p : P.Space) : Prop :=
  ∀ U ∈ 𝓝 p, ∃ T ∈ N, ∃ f : Euc d → P.Space, p ∈ range f ∧ range f ⊆ U ∧ P.IsOpenPart T.1 T.2 f

variable {N : Set (Stratification C d (Euc d) × (Euc d → Σ i, L i))} {p : P.Space}

namespace IsLocally

theorem mono (h : P.IsLocally N p) {N' : Set (Stratification C d (Euc d) × (Euc d → Σ i, L i))}
    (hN : N ⊆ N') : P.IsLocally N' p := fun U hU =>
  let ⟨T, hT, hf⟩ := h U hU
  ⟨T, hN hT, hf⟩

theorem iso (h : P.IsLocally N p) (hd : d + c = n) (E : Iso P Q) :
    Q.IsLocally N (E.toHomeomorph p) := fun U hU => by
  obtain ⟨T, hT, f, ⟨y, rfl⟩, hfU, hf⟩ := h _ (E.toHomeomorph.continuous.continuousAt hU)
  exact ⟨T, hT, E.toHomeomorph ∘ f, ⟨y, rfl⟩, by rintro - ⟨z, rfl⟩; exact hfU ⟨z, rfl⟩,
    hf.comp_iso hd E⟩

theorem of_agreeAround (h : P.IsLocally N p) {v : ℕ} (hA : AgreeAround P Q v) {q : Q.Space}
    (hp : 0 < p.1 v) (hq : q.1 = p.1) : Q.IsLocally N q := fun U hU => by
  obtain rfl : q = ⟨p.1, hA.mem_points hp⟩ := Subtype.ext hq
  have hU' : Subtype.val '' ((fun w : {w : P.Space | 0 < w.1 v} => (hA.star w).1) ⁻¹' U) ∈ 𝓝 p :=
    (isOpen_star v).isOpenEmbedding_subtypeVal.isOpenMap.image_mem_nhds (x := ⟨p, hp⟩)
      ((continuous_subtype_val.comp hA.star.continuous).continuousAt hU)
  obtain ⟨T, hT, f, ⟨y, rfl⟩, hfU, hf⟩ := h _ hU'
  have hv (z) : 0 < (f z).1 v ∧ ∀ h, (⟨(f z).1, h⟩ : Q.Space) ∈ U := by
    obtain ⟨w, hw, hwz⟩ := hfU ⟨z, rfl⟩
    exact hwz ▸ ⟨w.2, fun _ => hw⟩
  exact ⟨T, hT, _, ⟨y, rfl⟩, by rintro - ⟨z, rfl⟩; exact (hv z).2 _,
    hA.isOpenPart hf fun z => (hv z).1⟩

/-- Around a vertex in a stratum of positive dimension a complex is determined by the link and the
label. -/
theorem of_link (h : P.IsLocally N p) (hd : d + c = n) {v w : ℕ} {x : Σ i, L i} (hx : c < x.1)
    (hv : P.label {v} = some x) (hw : Q.label {w} = some x)
    (e : Equivalent (P.link v) (Q.link w)) (hp : p.1 = Pi.single v 1) {q : Q.Space}
    (hq : q.1 = Pi.single w 1) : Q.IsLocally N q :=
  of_equivalent_link (motive := fun {P} => P.IsLocally N) (fun E _ h => h.iso hd E)
    (fun hA _ _ hp hq h => h.of_agreeAround hA hp hq) hx hv hw e hp hq h

end IsLocally

end DefectTQFT.StratifiedComplex
