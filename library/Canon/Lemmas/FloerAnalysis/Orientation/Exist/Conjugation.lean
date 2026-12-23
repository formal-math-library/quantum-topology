/-
Framings, relative signs and transported signs under linear changes of the sections.
-/
import Canon.InstantonFloer.Orientation
import Canon.Lemmas.InstantonFloer.TransportCompose

/-!
# Orientations of conjugate operators

A linear bijection of the good right-hand sides and one of the good unknowns that intertwine two
maps carry framings to framings and keep relative and transported signs.

## Main definitions

* `FloerAnalysis.Orientation.SectionChange`: such a pair of linear bijections.

## Main results

* `FloerAnalysis.Orientation.SectionChange.isFraming`: framings go to framings.
* `FloerAnalysis.Orientation.SectionChange.relSign_transport`: relative signs are kept.
* `FloerAnalysis.Orientation.SectionChange.transportSign`: transported signs are kept.
-/

open Set SingularInstanton

noncomputable section

namespace FloerAnalysis.Orientation

variable {U T : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup T] [Module ℝ T]

/-- A change of sections: a linear map of right-hand sides forwards and one of unknowns backwards,
bijective between the good ones, under which the admitted forms correspond. -/
structure SectionChange (U0 : Submodule ℝ U) (T0 : Submodule ℝ T) (Q0 : Set (U → ℝ))
    (U0' : Submodule ℝ U) (T0' : Submodule ℝ T) (Q0' : Set (U → ℝ)) where
  /-- The map of right-hand sides. -/
  out : T →ₗ[ℝ] T
  /-- The map of unknowns. -/
  back : U →ₗ[ℝ] U
  bijOn_out : BijOn out T0 T0'
  bijOn_back : BijOn back U0' U0
  form_mem : ∀ q ∈ Q0, (fun u => q (back u)) ∈ Q0'
  exists_form : ∀ q' ∈ Q0', ∃ q ∈ Q0, ∀ u ∈ U0', q' u = q (back u)

variable {U0 : Submodule ℝ U} {T0 : Submodule ℝ T} {Q0 : Set (U → ℝ)}
  {U0' : Submodule ℝ U} {T0' : Submodule ℝ T} {Q0' : Set (U → ℝ)}

/-- The maps `D` and `D'` correspond under the change of sections. -/
structure SectionChange.Intertwines (C : SectionChange U0 T0 Q0 U0' T0' Q0') (D : U → T)
    (D' : U → T) : Prop where
  isLinearMap : IsLinearMap ℝ fun u : U0 => D u
  mapsTo : ∀ u ∈ U0, D u ∈ T0
  eq : ∀ u ∈ U0', D' u = C.out (D (C.back u))

namespace SectionChange

variable (C : SectionChange U0 T0 Q0 U0' T0' Q0') {D : U → T} {D' : U → T}

/-- The changed map is linear on the good unknowns. -/
theorem Intertwines.isLinearMap' {C : SectionChange U0 T0 Q0 U0' T0' Q0'}
    (h : C.Intertwines D D') : IsLinearMap ℝ fun u : U0' => D' u := by
  have hb : ∀ u : U0', C.back u ∈ U0 := fun u => C.bijOn_back.mapsTo u.2
  constructor
  · intro u v
    have h1 := h.isLinearMap.map_add ⟨_, hb u⟩ ⟨_, hb v⟩
    simp only [Submodule.coe_add] at h1
    simp only [Submodule.coe_add, h.eq _ u.2, h.eq _ v.2, h.eq _ (U0'.add_mem u.2 v.2), map_add, h1]
  · intro c u
    have h1 := h.isLinearMap.map_smul c ⟨_, hb u⟩
    simp only [SetLike.val_smul] at h1
    simp only [SetLike.val_smul, h.eq _ u.2, h.eq _ (U0'.smul_mem c u.2), map_smul, h1]

/-- The solutions of the extended equation correspond. -/
theorem extend_eq_iff (h : C.Intertwines D D') {μ ν : ℕ} {ψ : Fin μ → T}
    (hψ : ∀ j, ψ j ∈ T0) (Q : U → Fin ν → ℝ) (M : Matrix (Fin ν) (Fin μ) ℝ) {u : U}
    (hu : u ∈ U0') (p : Fin μ → ℝ) {f : T} (hf : f ∈ T0) (y : Fin ν → ℝ) :
    Border.extend D' (fun j => C.out (ψ j)) (fun u => Q (C.back u)) M (u, p) = (C.out f, y) ↔
      Border.extend D ψ Q M (C.back u, p) = (f, y) := by
  have hm : D (C.back u) + ∑ j, p j • ψ j ∈ T0 :=
    T0.add_mem (h.mapsTo _ (C.bijOn_back.mapsTo hu)) (T0.sum_mem fun j _ => T0.smul_mem _ (hψ j))
  simp only [Border.extend, Prod.mk.injEq, h.eq u hu, ← map_smul, ← map_sum, ← map_add,
    C.bijOn_out.injOn.eq_iff hm hf]

/-- Unique solvability is carried along. -/
theorem existsUnique_extend (h : C.Intertwines D D') {μ ν : ℕ} {ψ : Fin μ → T}
    (hψ : ∀ j, ψ j ∈ T0) (Q : U → Fin ν → ℝ) (M : Matrix (Fin ν) (Fin μ) ℝ) {f : T} (hf : f ∈ T0)
    (y : Fin ν → ℝ)
    (hu : ∃! x : U × (Fin μ → ℝ), x.1 ∈ U0 ∧ Border.extend D ψ Q M x = (f, y)) :
    ∃! x : U × (Fin μ → ℝ), x.1 ∈ U0' ∧
      Border.extend D' (fun j => C.out (ψ j)) (fun u => Q (C.back u)) M x = (C.out f, y) := by
  obtain ⟨⟨u, p⟩, ⟨hu0, hx⟩, hun⟩ := hu
  obtain ⟨u', hu', rfl⟩ := C.bijOn_back.surjOn hu0
  refine ⟨(u', p), ⟨hu', (C.extend_eq_iff h hψ Q M hu' p hf y).2 hx⟩, ?_⟩
  rintro ⟨v, q⟩ ⟨hv, hvx⟩
  obtain ⟨e1, e2⟩ := Prod.mk.inj (hun (C.back v, q)
    ⟨C.bijOn_back.mapsTo hv, (C.extend_eq_iff h hψ Q M hv q hf y).1 hvx⟩)
  exact Prod.ext (C.bijOn_back.injOn hv hu' e1) e2

/-- A change of sections carries framings to framings. -/
theorem isFraming (h : C.Intertwines D D') {b : Border U T}
    (hb : b.IsFraming D U0 T0 Q0) : (b.transport C.out C.back).IsFraming D' U0' T0' Q0' := by
  obtain ⟨m, n, ψ, Q, M⟩ := b
  obtain ⟨hψ, hQ, hadd, hsmul, hsol⟩ := hb
  refine ⟨fun j => C.bijOn_out.mapsTo (hψ j), fun i => C.form_mem _ (hQ i),
    fun u hu v hv => ?_, fun c u hu => ?_, fun f hf y => ?_⟩
  · show Q (C.back (u + v)) = Q (C.back u) + Q (C.back v)
    rw [map_add]
    exact hadd _ (C.bijOn_back.mapsTo hu) _ (C.bijOn_back.mapsTo hv)
  · show Q (C.back (c • u)) = c • Q (C.back u)
    rw [map_smul]
    exact hsmul c _ (C.bijOn_back.mapsTo hu)
  · obtain ⟨f, hf0, rfl⟩ := C.bijOn_out.surjOn hf
    exact C.existsUnique_extend h hψ Q M hf0 y (hsol f hf0 y)

/-- The vectors of a transported border brought to a larger level. -/
theorem padψ_transport (b : Border U T) (μ : ℕ) :
    (b.transport C.out C.back).padψ μ = fun j => C.out (b.padψ μ j) := by
  obtain ⟨m, n, ψ, Q, M⟩ := b
  funext j
  show (if h : (j : ℕ) < m then _ else _) = C.out (if h : (j : ℕ) < m then _ else _)
  split
  · rfl
  · exact C.out.map_zero.symm

/-- The functions of a transported border brought to a larger level. -/
theorem padQ_transport (b : Border U T) (ν : ℕ) :
    (b.transport C.out C.back).padQ ν = fun u => b.padQ ν (C.back u) := by
  obtain ⟨m, n, ψ, Q, M⟩ := b
  rfl

/-- The matrix of a transported border brought to a larger level. -/
theorem padM_transport (b : Border U T) (μ ν : ℕ) :
    (b.transport C.out C.back).padM μ ν = b.padM μ ν := by
  obtain ⟨m, n, ψ, Q, M⟩ := b
  rfl

/-- The two levels of a transported border. -/
theorem transport_level (b : Border U T) :
    (b.transport C.out C.back).m = b.m ∧ (b.transport C.out C.back).n = b.n := by
  obtain ⟨m, n, ψ, Q, M⟩ := b
  exact ⟨rfl, rfl⟩

/-- A change of sections keeps relative signs. -/
theorem relSign_transport (h : C.Intertwines D D') {f g : Border U T}
    (hf : f.IsFraming D U0 T0 Q0) (hg : g.IsFraming D U0 T0 Q0) :
    relSign D' (U0' : Set U) T0' Q0' (f.transport C.out C.back) (g.transport C.out C.back) =
      relSign D (U0 : Set U) T0 Q0 f g := by
  have hi := hf.index_eq h.isLinearMap hg
  obtain ⟨μ, hμ⟩ : ∃ μ, μ = f.m + g.m := ⟨_, rfl⟩
  obtain ⟨ν, hν⟩ : ∃ ν, ν = f.n + g.m := ⟨_, rfl⟩
  have hgμ : μ = g.m + f.m := by omega
  have hgν : ν = g.n + f.m := by omega
  rw [relSign_eq h.isLinearMap hf hg hμ hν hgμ hgν,
    relSign_eq h.isLinearMap' (C.isFraming h hf) (C.isFraming h hg) (μ := μ) (ν := ν) (a := g.m)
      (b := f.m)
      (by rw [(C.transport_level f).1]; exact hμ) (by rw [(C.transport_level f).2]; exact hν)
      (by rw [(C.transport_level g).1]; exact hgμ) (by rw [(C.transport_level g).2]; exact hgν),
    C.padψ_transport, C.padψ_transport, C.padQ_transport, C.padQ_transport, C.padM_transport,
    C.padM_transport]
  refine congrArg (fun A : Matrix (Fin μ ⊕ Fin ν) (Fin μ ⊕ Fin ν) ℝ =>
    (SignType.sign A.det : ℤ)) ?_
  have H := hg.isUniquelySolvable_pad f.m hgμ hgν
  have hψf := (hf.isUniquelySolvable_pad g.m hμ hν).mem
  have key : ∀ (w : T) (_ : w ∈ T0) (y : Fin ν → ℝ), ∃ x : U × (Fin μ → ℝ), ∃ u' ∈ U0',
      C.back u' = x.1 ∧
      Border.solve D U0 (g.padψ μ) (g.padQ ν) (g.padM μ ν) (w, y) = x ∧
      Border.solve D' U0' (fun j => C.out (g.padψ μ j)) (fun u => g.padQ ν (C.back u))
        (g.padM μ ν) (C.out w, y) = (u', x.2) := by
    intro w hw y
    obtain ⟨hx0, hx⟩ := Border.solve_spec (H.existsUnique w hw y).exists
    obtain ⟨u', hu', he⟩ := C.bijOn_back.surjOn hx0
    refine ⟨_, u', hu', he, rfl, Border.solve_eq
      (C.existsUnique_extend h H.mem _ _ hw y (H.existsUnique w hw y)) ⟨hu', ?_⟩⟩
    rw [C.extend_eq_iff h H.mem _ _ hu' _ hw y, he]
    exact hx
  ext l k
  simp only [Border.compMatrix, Matrix.of_apply]
  congr 1
  rcases k with j | i
  · obtain ⟨x, u', -, hb, hs, hs'⟩ := key (f.padψ μ j - g.padψ μ j)
      (T0.sub_mem (hψf j) (H.mem j)) 0
    simp only [Sum.elim_inl, ← map_sub, hs, hs', hb]
  · obtain ⟨x, u', -, hb, hs, hs'⟩ := key 0 T0.zero_mem (Pi.single i 1)
    rw [map_zero] at hs'
    simp only [Sum.elim_inr, hs, hs', hb]

/-- A change of sections keeps the continuity of the inverse of a framing. -/
theorem continuousOn_solve_transport {D : ℝ → U → T} {D' : ℝ → U → T} {S : Set ℝ}
    (h : ∀ t ∈ S, C.Intertwines (D t) (D' t)) {g : Border U T}
    (hg : ∀ t ∈ S, g.IsFraming (D t) U0 T0 Q0)
    (hc : ∀ f ∈ T0, ∀ y : Fin g.n → ℝ,
      ContinuousOn (fun t => (Border.solve (D t) U0 g.ψ g.Q g.M (f, y)).2) S ∧
        ∀ q ∈ Q0, ContinuousOn (fun t => q (Border.solve (D t) U0 g.ψ g.Q g.M (f, y)).1) S) :
    ∀ f ∈ T0', ∀ y : Fin (g.transport C.out C.back).n → ℝ,
      ContinuousOn (fun t => (Border.solve (D' t) U0' (g.transport C.out C.back).ψ
          (g.transport C.out C.back).Q (g.transport C.out C.back).M (f, y)).2) S ∧
        ∀ q ∈ Q0', ContinuousOn (fun t => q (Border.solve (D' t) U0' (g.transport C.out C.back).ψ
          (g.transport C.out C.back).Q (g.transport C.out C.back).M (f, y)).1) S := by
  obtain ⟨m, n, ψ, Q, M⟩ := g
  intro w hw y
  obtain ⟨w, hw0, rfl⟩ := C.bijOn_out.surjOn hw
  have hs : ∀ t ∈ S, ∃ u' ∈ U0', C.back u' = (Border.solve (D t) U0 ψ Q M (w, y)).1 ∧
      Border.solve (D' t) U0' (fun j => C.out (ψ j)) (fun u => Q (C.back u)) M (C.out w, y) =
        (u', (Border.solve (D t) U0 ψ Q M (w, y)).2) := by
    intro t ht
    have hb := hg t ht
    obtain ⟨hx0, hx⟩ := Border.solve_spec (hb.2.2.2.2 w hw0 y).exists
    obtain ⟨u', hu', he⟩ := C.bijOn_back.surjOn hx0
    refine ⟨u', hu', he, Border.solve_eq
      (C.existsUnique_extend (h t ht) hb.1 _ _ hw0 y (hb.2.2.2.2 w hw0 y)) ⟨hu', ?_⟩⟩
    refine (C.extend_eq_iff (h t ht) hb.1 Q M hu' _ hw0 y).2 ?_
    rw [he]
    exact hx
  obtain ⟨c1, c2⟩ := hc w hw0 y
  refine ⟨c1.congr fun t ht => ?_, fun q' hq' => ?_⟩
  · obtain ⟨u', -, -, e⟩ := hs t ht
    exact (congrArg Prod.snd e :)
  · obtain ⟨q, hq, hqe⟩ := C.exists_form q' hq'
    refine (c2 q hq).congr fun t ht => ?_
    obtain ⟨u', hu', he, e⟩ := hs t ht
    exact (congrArg q' (congrArg Prod.fst e :)).trans ((hqe u' hu').trans (by rw [he]; rfl))

/-- A change of sections keeps the sign of transport along a family. -/
theorem transportSign {D : ℝ → U → T} {D' : ℝ → U → T}
    (h : ∀ t ∈ Icc (0 : ℝ) 1, C.Intertwines (D t) (D' t)) {f0 f1 : Border U T} {s : ℤ}
    (hf0 : f0.IsFraming (D 0) U0 T0 Q0) (hf1 : f1.IsFraming (D 1) U0 T0 Q0)
    (hs : TransportSign D (U0 : Set U) T0 Q0 f0 f1 s) :
    TransportSign D' (U0' : Set U) T0' Q0' (f0.transport C.out C.back)
      (f1.transport C.out C.back) s := by
  obtain ⟨-, N, r, g, h0, h1, hm, hfr, hc, rfl⟩ := hs
  have hr : ∀ i, r i ∈ Icc (0 : ℝ) 1 := fun i =>
    ⟨h0 ▸ hm.monotone (Fin.zero_le i), h1 ▸ hm.monotone (Fin.le_last i)⟩
  have hsub : ∀ (i : Fin (N + 1)), Icc (r i.castSucc) (r i.succ) ⊆ Icc 0 1 := fun i =>
    Icc_subset_Icc (hr _).1 (hr _).2
  refine ⟨fun t ht => ⟨⟨U0', rfl, (h t ht).isLinearMap'⟩, T0', rfl⟩, N, r,
    fun i => (g i).transport C.out C.back, h0, h1, hm,
    fun i t ht => C.isFraming (h t (hsub i ht)) (hfr i t ht), fun i => ?_, ?_⟩
  · exact C.continuousOn_solve_transport (fun t ht => h t (hsub i ht)) (hfr i) (hc i)
  · have hm' : ∀ i : Fin (N + 1), r i.castSucc ≤ r i.succ := fun i =>
      hm.monotone (Fin.castSucc_le_succ i)
    have h00 : (0 : ℝ) ∈ Icc (r (Fin.castSucc 0)) (r (Fin.succ (0 : Fin (N + 1)))) :=
      ⟨by simp [h0], (hr _).1⟩
    have h11 : (1 : ℝ) ∈ Icc (r (Fin.last N).castSucc) (r (Fin.last N).succ) :=
      ⟨(hr _).2, by rw [Fin.succ_last, h1]⟩
    have e0 := hfr 0 0 h00
    have e1 := hfr _ 1 h11
    rw [C.relSign_transport (h 0 (hsub 0 h00)) hf0 e0,
      C.relSign_transport (h 1 (hsub _ h11)) e1 hf1,
      Finset.prod_congr rfl fun i _ => ?_]
    have a := hfr i.castSucc (r i.succ.castSucc) ⟨hm' i.castSucc, le_of_eq rfl⟩
    have b := hfr i.succ (r i.succ.castSucc) ⟨le_rfl, hm' i.succ⟩
    exact C.relSign_transport (h _ (hr _)) a b

end SectionChange

end FloerAnalysis.Orientation
