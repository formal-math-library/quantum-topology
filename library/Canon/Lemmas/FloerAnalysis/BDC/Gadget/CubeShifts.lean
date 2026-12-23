/-
The shifts of the cube of a code with strips.
-/
import Canon.Lemmas.FloerAnalysis.BDC.Gadget.ShiftRules
import Canon.Lemmas.FloerAnalysis.BDC.Gadget.VertexTransfer

/-!
# The shifts in the cube of a code

Resolving all but one or two strips brings the rules for one edge and for one square to the cube
of a code with any number of strips: on the torsion classes of the vertices the degree changes by
one number along an edge, and by one sum along the two sides of a square from a vertex without
periodic domains through vertices with some.

Ozsváth and Szabó, *On the Heegaard Floer homology of branched double-covers*, Section 6.

## Main results

* `FloerAnalysis.Gadget.degree_eq_of_cubeMatrix`: one shift on an edge.
* `FloerAnalysis.Gadget.degree_square_of_cubeMatrix`: one shift along the sides of a square.
-/

open Finset Function HeegaardFloer Module

namespace FloerAnalysis.Gadget

open CodeDarts (IsDartCode)

variable {m g : ℕ} {edge : Fin m × ZMod 4 → Fin m × ZMod 4} {circ : Fin m × Bool → Fin g}
  {P : Finset (Fin m × ZMod 4)} {hc : IsDartCode edge circ}

section Reindex

variable {ι ι₂ : Type*} [Fintype ι] [Fintype ι₂] {a b : ι → Fin m} {s : ι → Bool}
  {f : Fin m × ZMod 4 → ℤ} {x y : Finset (Fin m)} {w : ι → ℤ} (σ : ι₂ ≃ ι)

/-- A domain of a vertex with the pairs numbered in another way. -/
theorem isVertexDomain_comp_equiv :
    IsVertexDomain edge P (a ∘ σ) (b ∘ σ) (s ∘ σ) f x y (w ∘ σ) ↔
      IsVertexDomain edge P a b s f x y w := by
  refine and_congr (and_congr_right fun _ => and_congr_right fun _ => forall_congr' fun p => ?_)
    ⟨fun h j => ?_, fun h i => h (σ i)⟩
  · rw [← Equiv.sum_comp σ fun j => w j * _]
    rfl
  · obtain ⟨i, rfl⟩ := σ.surjective j
    exact h i

/-- The twisted index with the pairs numbered in another way. -/
theorem twistedIndex_comp_equiv (hc : IsDartCode edge circ) :
    twistedIndex hc (a ∘ σ) (b ∘ σ) f x y (w ∘ σ) = twistedIndex hc a b f x y w := by
  rw [twistedIndex, twistedIndex, ← Equiv.sum_comp σ fun j => w j * _]
  rfl

/-- Degrees with the pairs numbered in another way. -/
theorem hasDegree_comp_equiv {δ : ℤ} :
    HasDegree hc P (a ∘ σ) (b ∘ σ) (s ∘ σ) x y δ ↔ HasDegree hc P a b s x y δ := by
  constructor
  · rintro ⟨f, v, h, rfl⟩
    obtain ⟨w, rfl⟩ : ∃ w, w ∘ σ = v := ⟨v ∘ σ.symm, by ext i; simp⟩
    exact ⟨f, w, (isVertexDomain_comp_equiv σ).1 h, (twistedIndex_comp_equiv σ hc).symm⟩
  · rintro ⟨f, w, h, rfl⟩
    exact ⟨f, _, (isVertexDomain_comp_equiv σ).2 h, twistedIndex_comp_equiv σ hc⟩

/-- Torsion with the pairs numbered in another way. -/
theorem isTorsion_comp_equiv :
    IsTorsion hc P (a ∘ σ) (b ∘ σ) (s ∘ σ) x ↔ IsTorsion hc P a b s x := by
  constructor
  · intro h f w hf
    rw [← twistedIndex_comp_equiv σ hc]
    exact h f _ ((isVertexDomain_comp_equiv σ).2 hf)
  · intro h f v hf
    obtain ⟨w, rfl⟩ : ∃ w, w ∘ σ = v := ⟨v ∘ σ.symm, by ext i; simp⟩
    rw [twistedIndex_comp_equiv σ hc]
    exact h f w ((isVertexDomain_comp_equiv σ).1 hf)

/-- The periodic domains with the pairs numbered in another way. -/
theorem finrank_periodicDomains_comp_equiv :
    finrank ℤ (periodicDomains edge P (a ∘ σ) (b ∘ σ) (s ∘ σ)) =
      finrank ℤ (periodicDomains edge P a b s) := by
  refine (LinearEquiv.ofBijective
    { toFun := fun p => ⟨(p.1.1, p.1.2 ∘ σ), (isVertexDomain_comp_equiv σ).2 p.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl } ⟨fun p q hpq => ?_, fun p => ?_⟩).finrank_eq.symm
  · have e := congrArg Subtype.val hpq
    refine Subtype.ext (Prod.ext (congrArg Prod.fst e :) (funext fun j => ?_))
    obtain ⟨i, rfl⟩ := σ.surjective j
    exact congrFun (congrArg Prod.snd e :) i
  · exact ⟨⟨(p.1.1, p.1.2 ∘ σ.symm), (isVertexDomain_comp_equiv σ).1 (by
      simpa [comp_assoc] using mem_periodicDomains.1 p.2)⟩, Subtype.ext (Prod.ext rfl (by
      ext i; simp))⟩

variable {o : ι → Fin m × ZMod 4} {L k N : ι → ℕ}
  (h : ∀ j, IsStrip hc (o j) P (L j) (k j) (N j))
  (hdist : Injective fun j => circ ((o j).1, false))

omit [Fintype ι] [Fintype ι₂] in
/-- The changes of basis with the strips numbered in another way. -/
theorem changeBasisAll_map (s : Finset ι₂) :
    changeBasisAll (fun i => h (σ i)) (hdist.comp σ.injective) s =
      changeBasisAll h hdist (s.map σ.toEmbedding) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [map_empty]
    exact (noncommProd_empty _ _).trans (noncommProd_empty _ _).symm
  | insert i s hi ih =>
    rw [map_insert, changeBasisAll_insert (fun i => h (σ i)) _ hi,
      changeBasisAll_insert h hdist (by simpa using hi), ih]

/-- The cube with the strips numbered in another way. -/
theorem cubeMatrix_comp_equiv :
    cubeMatrix (fun i => h (σ i)) (hdist.comp σ.injective) = cubeMatrix h hdist := by
  rw [cubeMatrix, cubeMatrix, changeBasisAll_map σ h hdist, map_univ_equiv]

end Reindex

variable {ι : Type} [Fintype ι] {o : ι → Fin m × ZMod 4} {L k N : ι → ℕ}
  (h : ∀ i, IsStrip hc (o i) P (L i) (k i) (N i))
  (hdist : Injective fun i => circ ((o i).1, false)) (hgood : IsRigidBase edge P)
  {a b : ι → Fin m} (hab : ∀ i, a i = pt hc (o i) (k i) ∧ b i = pt hc (o i) 0)

include hgood hab

/-- **One shift on an edge of the cube.** -/
theorem degree_eq_of_cubeMatrix [DecidableEq ι] {l : ι} {s : ι → Bool} (hs : s l = false)
    {x x' y y' : Gen circ} (hx : cubePos h x = s) (hx' : cubePos h x' = s)
    (hy : cubePos h y = update s l true) (hy' : cubePos h y' = update s l true)
    (hxy : cubeMatrix h hdist x y ≠ 0) (hxy' : cubeMatrix h hdist x' y' ≠ 0) {δ ε : ℤ}
    (hδ : HasDegree hc P a b s x.1 x'.1 δ)
    (hε : HasDegree hc P a b (update s l true) y.1 y'.1 ε)
    (htx : IsTorsion hc P a b s x.1) (hty : IsTorsion hc P a b (update s l true) y.1)
    (hrank : finrank ℤ (periodicDomains edge P a b s) ≠
      finrank ℤ (periodicDomains edge P a b (update s l true))) : ε = δ := by
  classical
  set S := univ.erase l with hS
  have hl : l ∉ S := notMem_erase l univ
  have hne : ∀ j ∈ S, j ≠ l := fun j hj => ne_of_mem_erase hj
  have hK : MeetsCircles circ (keptSet hc o L k S s) := fun c p => by
    obtain ⟨q, hq⟩ := card_eq_one.1 (x.2 c (circ (p, c)))
    have hq' := mem_filter.1 (hq.symm ▸ mem_singleton_self q)
    exact ⟨q, (subset_keptSet_iff h).2 (fun j _ => congrFun hx j) hq'.1, hq'.2⟩
  obtain ⟨m', e, he, edge', P', hc', o', h', hdist', -, -, hgood', -, -, hpos, hrange,
    hcube, htr⟩ :=
    exists_vertexCode h hdist hab hgood S s hK
  have hlift : ∀ {z : Gen circ}, (∀ j ∈ S, cubePos h z j = s j) → ∃ z', liftGen he z' = z :=
    fun hz => (hrange _).2 hz
  have hup : ∀ j ∈ S, update s l true j = s j := fun j hj => update_of_ne (hne j hj) _ _
  obtain ⟨x₁, rfl⟩ := hlift fun j _ => congrFun hx j
  obtain ⟨x₁', rfl⟩ := hlift fun j _ => congrFun hx' j
  obtain ⟨y₁, rfl⟩ := hlift fun j hj => (congrFun hy j).trans (hup j hj)
  obtain ⟨y₁', rfl⟩ := hlift fun j hj => (congrFun hy' j).trans (hup j hj)
  have hTs := htr s fun j _ => rfl
  have hTt := htr (update s l true) hup
  have : Unique {j // j ∉ S} :=
    ⟨⟨⟨l, hl⟩⟩, fun j => Subtype.ext (by
      by_contra hj
      exact j.2 (mem_erase.2 ⟨hj, mem_univ _⟩))⟩
  let σ : Fin 1 ≃ {j // j ∉ S} := Equiv.ofUnique _ _
  have hσ : ∀ i, (σ i).1 = l := fun i =>
    congrArg Subtype.val (Subsingleton.elim (σ i) ⟨l, hl⟩)
  -- positions in the code with one strip
  have hpt : ∀ j n, e (pt hc' (o' j) n) = pt hc (o j.1) n := fun j n =>
    congrArg Prod.fst (hpos j n)
  have hpl : ∀ z, cubePos h' z (σ 0) = cubePos h (liftGen he z) l := fun z => by
    rw [← hσ 0]
    simp only [cubePos, inFirstArc_liftGen he (h (σ 0).1) (h' (σ 0)) (hpt (σ 0))]
  have hpx : ∀ z, cubePos h (liftGen he z) = s → ¬ InFirstArc (h' (σ 0)) z := fun z hz hz' => by
    have e1 := (hpl z).trans ((congrFun hz l).trans hs)
    rw [(cubePos_eq_true_iff h').2 hz'] at e1
    exact Bool.noConfusion e1
  have hpy : ∀ z, cubePos h (liftGen he z) = update s l true → InFirstArc (h' (σ 0)) z :=
    fun z hz => (cubePos_eq_true_iff h').1 <| (hpl z).trans ((congrFun hz l).trans (update_self ..))
  have hM : ∀ u v, cubePos h (liftGen he u) = s → cubePos h (liftGen he v) = update s l true →
      cubeMatrix h hdist (liftGen he u) (liftGen he v) ≠ 0 → countMatrix hc' P' u v ≠ 0 :=
    fun u v hu hv hne' => by
      have e1 : ∀ j, cubePos h' u j = false := fun j => by
        rw [Subsingleton.elim j (σ 0), hpl, hu, hs]
      have e2 : ∀ j, cubePos h' v j = true := fun j => by
        rw [Subsingleton.elim j (σ 0), hpl, hv, update_self]
      have e0 : changeBasisAll h' hdist' ∅ = 1 := noncommProd_empty _ _
      rw [hcube, cubeMatrix_apply] at hne'
      simpa [filter_false_of_mem, e1, e2, e0] using hne'
  have hbit : ∀ t : ι → Bool, (fun j : {j // j ∉ S} => t j.1) ∘ σ = fun _ => t l := fun t =>
    funext fun i => congrArg t (hσ i)
  have hgen := fun z : Gen fun p : Fin m' × Bool => circ (e p.1, p.2) => z.2
  refine (h' (σ 0)).degree_eq_of_countMatrix (hgood'.isBinary (hc := hc'))
    (a := (fun j => pt hc' (o' j) (k j.1)) ∘ σ) (b := (fun j => pt hc' (o' j) 0) ∘ σ) ⟨rfl, rfl⟩
    (hpx x₁ hx) (hpx x₁' hx') (hpy y₁ hy) (hpy y₁' hy') (hM _ _ hx hy hxy) (hM _ _ hx' hy' hxy')
    ?_ ?_ ?_ ?_ ?_
  · rw [← hs, ← hbit s, hasDegree_comp_equiv]
    exact (hTs.degree (hgen x₁) (hgen x₁') δ).1 hδ
  · rw [show (fun _ : Fin 1 => true) = fun _ => update s l true l from by rw [update_self],
      ← hbit (update s l true), hasDegree_comp_equiv]
    exact (hTt.degree (hgen y₁) (hgen y₁') ε).1 hε
  · rw [← hs, ← hbit s, isTorsion_comp_equiv]
    exact (hTs.torsion (hgen x₁)).1 htx
  · rw [show (fun _ : Fin 1 => true) = fun _ => update s l true l from by rw [update_self],
      ← hbit (update s l true), isTorsion_comp_equiv]
    exact (hTt.torsion (hgen y₁)).1 hty
  · rw [← hs, ← hbit s, finrank_periodicDomains_comp_equiv,
      show (fun _ : Fin 1 => true) = fun _ => update s l true l from by rw [update_self],
      ← hbit (update s l true), finrank_periodicDomains_comp_equiv,
      ← hTs.rank (hgen x₁), ← hTt.rank (hgen y₁)]
    exact hrank

/-- **One shift along the sides of a square of the cube**, from a vertex without periodic domains
through two vertices with some. -/
theorem degree_square_of_cubeMatrix [DecidableEq ι] {l₀ l₁ : ι} (hl : l₀ ≠ l₁) {s : ι → Bool}
    (hs₀ : s l₀ = false) (hs₁ : s l₁ = false) {x x' y y' u u' z z' : Gen circ}
    (hx : cubePos h x = s) (hx' : cubePos h x' = s) (hy : cubePos h y = update s l₀ true)
    (hy' : cubePos h y' = update s l₀ true) (hu : cubePos h u = update s l₁ true)
    (hu' : cubePos h u' = update s l₁ true)
    (hz : cubePos h z = update (update s l₀ true) l₁ true)
    (hz' : cubePos h z' = update (update s l₀ true) l₁ true)
    (hxy : cubeMatrix h hdist x y ≠ 0) (hyz : cubeMatrix h hdist y' z ≠ 0)
    (hxu : cubeMatrix h hdist x' u ≠ 0) (huz : cubeMatrix h hdist u' z' ≠ 0) {δx δy δu δz : ℤ}
    (hdx : HasDegree hc P a b s x.1 x'.1 δx)
    (hdy : HasDegree hc P a b (update s l₀ true) y.1 y'.1 δy)
    (hdu : HasDegree hc P a b (update s l₁ true) u.1 u'.1 δu)
    (hdz : HasDegree hc P a b (update (update s l₀ true) l₁ true) z.1 z'.1 δz)
    (hty : IsTorsion hc P a b (update s l₀ true) y'.1)
    (htu : IsTorsion hc P a b (update s l₁ true) u'.1)
    (hzero : finrank ℤ (periodicDomains edge P a b s) = 0)
    (hne₁ : finrank ℤ (periodicDomains edge P a b (update s l₀ true)) ≠ 0)
    (hne₂ : finrank ℤ (periodicDomains edge P a b (update s l₁ true)) ≠ 0) :
    δy + δz = δx + δu := by
  classical
  set S := univ.filter fun j => j ≠ l₀ ∧ j ≠ l₁ with hS
  have hmem : ∀ {j}, j ∈ S ↔ j ≠ l₀ ∧ j ≠ l₁ := fun {j} => by simp [hS]
  have hK : MeetsCircles circ (keptSet hc o L k S s) := fun c p => by
    obtain ⟨q, hq⟩ := card_eq_one.1 (x.2 c (circ (p, c)))
    have hq' := mem_filter.1 (hq.symm ▸ mem_singleton_self q)
    exact ⟨q, (subset_keptSet_iff h).2 (fun j _ => congrFun hx j) hq'.1, hq'.2⟩
  obtain ⟨m', e, he, edge', P', hc', o', h', hdist', -, -, hgood', -, -, hpos, hrange,
    hcube, htr⟩ :=
    exists_vertexCode h hdist hab hgood S s hK
  have up₀ : ∀ j ∈ S, update s l₀ true j = s j := fun j hj => update_of_ne (hmem.1 hj).1 _ _
  have up₁ : ∀ j ∈ S, update s l₁ true j = s j := fun j hj => update_of_ne (hmem.1 hj).2 _ _
  have up₀₁ : ∀ j ∈ S, update (update s l₀ true) l₁ true j = s j := fun j hj =>
    (update_of_ne (hmem.1 hj).2 _ _).trans (up₀ j hj)
  have hlift : ∀ {z : Gen circ} {t : ι → Bool}, cubePos h z = t → (∀ j ∈ S, t j = s j) →
      ∃ z', liftGen he z' = z := fun {z t} hz ht =>
    (hrange _).2 fun j hj => (congrFun hz j).trans (ht j hj)
  obtain ⟨x₁, rfl⟩ := hlift hx fun j _ => rfl
  obtain ⟨x₁', rfl⟩ := hlift hx' fun j _ => rfl
  obtain ⟨y₁, rfl⟩ := hlift hy up₀
  obtain ⟨y₁', rfl⟩ := hlift hy' up₀
  obtain ⟨u₁, rfl⟩ := hlift hu up₁
  obtain ⟨u₁', rfl⟩ := hlift hu' up₁
  obtain ⟨z₁, rfl⟩ := hlift hz up₀₁
  obtain ⟨z₁', rfl⟩ := hlift hz' up₀₁
  -- the two open strips
  let φ : Fin 2 → {j // j ∉ S} :=
    ![⟨l₀, fun h0 => (hmem.1 h0).1 rfl⟩, ⟨l₁, fun h1 => (hmem.1 h1).2 rfl⟩]
  have hφ : Bijective φ := by
    refine ⟨fun i j hij => ?_, fun ⟨j, hj⟩ => ?_⟩
    · fin_cases i <;> fin_cases j <;> simp_all [φ, hl.symm]
    · rw [hmem, not_and_or, not_not, not_not] at hj
      rcases hj with rfl | rfl
      exacts [⟨0, Subtype.ext rfl⟩, ⟨1, Subtype.ext rfl⟩]
  set σ := Equiv.ofBijective φ hφ with hσ
  have hσ₀ : (σ 0).1 = l₀ := rfl
  have hσ₁ : (σ 1).1 = l₁ := rfl
  have hpt : ∀ j n, e (pt hc' (o' j) n) = pt hc (o j.1) n := fun j n =>
    congrArg Prod.fst (hpos j n)
  set h₂ := fun i => h' (σ i)
  have hpl : ∀ z, cubePos h₂ z = ![cubePos h (liftGen he z) l₀, cubePos h (liftGen he z) l₁] :=
    fun z => funext fun i => by
      have e1 : cubePos h₂ z i = cubePos h (liftGen he z) (σ i).1 := by
        simp only [cubePos, inFirstArc_liftGen he (h (σ i).1) (h' (σ i)) (hpt (σ i))]
      rw [e1]
      fin_cases i <;> rfl
  have hcube₂ : ∀ u v, cubeMatrix h hdist (liftGen he u) (liftGen he v) =
      cubeMatrix h₂ (hdist'.comp σ.injective) u v := fun u v => by
    rw [hcube, ← cubeMatrix_comp_equiv σ h' hdist']
  have hbit : ∀ t : ι → Bool, (fun j : {j // j ∉ S} => t j.1) ∘ σ = ![t l₀, t l₁] := fun t =>
    funext fun i => by fin_cases i <;> rfl
  have b₀ : ![s l₀, s l₁] = ![false, false] := by rw [hs₀, hs₁]
  have b₁ : ![update s l₀ true l₀, update s l₀ true l₁] = ![true, false] := by
    rw [update_self, update_of_ne hl.symm, hs₁]
  have b₂ : ![update s l₁ true l₀, update s l₁ true l₁] = ![false, true] := by
    rw [update_self, update_of_ne hl, hs₀]
  have b₃ : ![update (update s l₀ true) l₁ true l₀, update (update s l₀ true) l₁ true l₁] =
      ![true, true] := by rw [update_self, update_of_ne hl, update_self]
  have pos : ∀ {z : Gen fun p : Fin m' × Bool => circ (e p.1, p.2)} {t : ι → Bool}
      {v : Fin 2 → Bool}, cubePos h (liftGen he z) = t → ![t l₀, t l₁] = v → cubePos h₂ z = v :=
    fun {z t v} hz hv => by rw [hpl, hz, hv]
  rw [hcube₂] at hxy hyz hxu huz
  have hT₀ := htr s fun j _ => rfl
  have hT₁ := htr _ up₀
  have hT₂ := htr _ up₁
  have hT₃ := htr _ up₀₁
  refine degree_square_eq h₂ (hdist'.comp σ.injective) hgood'
    (a := (fun j => pt hc' (o' j) (k j.1)) ∘ σ) (b := (fun j => pt hc' (o' j) 0) ∘ σ)
    (fun i => ⟨rfl, rfl⟩) (pos hx b₀) (pos hx' b₀) (pos hy b₁) (pos hy' b₁) (pos hu b₂)
    (pos hu' b₂) (pos hz b₃) (pos hz' b₃) hxy hyz hxu huz ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [← b₀, ← hbit s, hasDegree_comp_equiv]
    exact (hT₀.degree x₁.2 x₁'.2 δx).1 hdx
  · rw [← b₁, ← hbit (update s l₀ true), hasDegree_comp_equiv]
    exact (hT₁.degree y₁.2 y₁'.2 δy).1 hdy
  · rw [← b₂, ← hbit (update s l₁ true), hasDegree_comp_equiv]
    exact (hT₂.degree u₁.2 u₁'.2 δu).1 hdu
  · rw [← b₃, ← hbit (update (update s l₀ true) l₁ true), hasDegree_comp_equiv]
    exact (hT₃.degree z₁.2 z₁'.2 δz).1 hdz
  · rw [← b₁, ← hbit (update s l₀ true), isTorsion_comp_equiv]
    exact (hT₁.torsion y₁'.2).1 hty
  · rw [← b₂, ← hbit (update s l₁ true), isTorsion_comp_equiv]
    exact (hT₂.torsion u₁'.2).1 htu
  · refine Submodule.finrank_eq_zero.1 ?_
    rw [← b₀, ← hbit s, finrank_periodicDomains_comp_equiv, ← hT₀.rank x₁.2]
    exact hzero
  · intro hbot
    refine hne₁ ?_
    rw [hT₁.rank y₁'.2, ← finrank_periodicDomains_comp_equiv σ, hbit, b₁, hbot, finrank_bot]
  · intro hbot
    refine hne₂ ?_
    rw [hT₂.rank u₁'.2, ← finrank_periodicDomains_comp_equiv σ, hbit, b₂, hbot, finrank_bot]

end FloerAnalysis.Gadget
