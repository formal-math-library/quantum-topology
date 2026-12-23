import Canon.Bridge.Proofs.HigherCat.PointedMorita.Formal.SplitBlocks
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Formal.WeakCalculus
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Formal.ZigzagChain

/-!
# Adjunction chains along isomorphisms of chains

A unit and a counit on a chain move along an invertible arrow of chains which is the same on the
two triangles and is an identity at the first two vertices.  So the second side of an adjunction
chain can be replaced by any edge isomorphic to it by an arrow with identity sides.

## Main results

* `HigherCat.PointedMorita.SquareData.IsZigzagChain.of_iso`
* `HigherCat.PointedMorita.SquareCalculus.exists_isZigzagChain_of_iso`
-/

universe u

open CategoryTheory Simplicial

namespace HigherCat.PointedMorita

namespace SquareData

variable {C : SquareData.{u}} {k m n : ℕ}

/-- An invertible arrow can be cancelled in front. -/
theorem Commutes.unique {p a a' b q : C.Mor n} (hp : C.IsIso p) (h : C.Commutes p a b q)
    (h' : C.Commutes p a' b q) : a = a' := by
  obtain ⟨g, hg, hg', -, e⟩ := hp
  obtain ⟨k₁, l₁, e₁⟩ := h
  obtain ⟨k₂, l₂, e₂⟩ := h'
  calc a = C.comp (C.one (C.tgt p)) a (by rw [C.tgt_one, k₁]) := (C.one_comp' _).symm
    _ = C.comp (C.comp g p hg') a (by rw [C.tgt_comp, k₁]) := C.comp_congr e.symm rfl _
    _ = C.comp g (C.comp p a k₁) (by rw [C.src_comp, hg']) := C.assoc _ _ _ hg' k₁
    _ = C.comp g (C.comp p a' k₂) (by rw [C.src_comp, hg']) :=
      C.comp_congr rfl (e₁.trans e₂.symm) _
    _ = C.comp (C.comp g p hg') a' (by rw [C.tgt_comp, k₂]) := (C.assoc _ _ _ hg' k₂).symm
    _ = C.comp (C.one (C.tgt p)) a' (by rw [C.tgt_one, k₂]) := C.comp_congr e rfl _
    _ = a' := C.one_comp' _

/-- Every arrow between restrictions of the source of an invertible arrow of chains has one
between those of its target which commutes with it. -/
theorem exists_transport {Φ : C.Mor n} (hΦ : C.IsIso Φ) (θ φ : ⦋m⦌ ⟶ ⦋n⦌) (f : C.Mor m)
    (hs : C.src f = C.res θ (C.src Φ)) (ht : C.tgt f = C.res φ (C.src Φ)) :
    ∃ g, C.src g = C.res θ (C.tgt Φ) ∧ C.tgt g = C.res φ (C.tgt Φ) ∧
      C.Commutes (C.resM θ Φ) g f (C.resM φ Φ) := by
  obtain ⟨p, h₁, h₂, e₁, -⟩ := hΦ.resM θ
  have k₁ : C.tgt f = C.src (C.resM φ Φ) := by rw [ht, C.src_resM]
  have k₂ : C.tgt p = C.src (C.comp f (C.resM φ Φ) k₁) := by
    rw [C.src_comp, hs, h₂, C.src_resM]
  refine ⟨C.comp p _ k₂, by rw [C.src_comp, ← h₁, C.tgt_resM],
    by rw [C.tgt_comp, C.tgt_comp, C.tgt_resM], h₁.trans (C.src_comp _ _ k₂).symm, k₁, ?_⟩
  rw [← C.assoc _ p _ h₁ k₂, C.comp_congr e₁ rfl]
  exact C.one_comp' _

/-- The restriction of a commuting square of restrictions. -/
theorem Commutes.restrict {Φ : C.Mor n} {θ φ : ⦋m⦌ ⟶ ⦋n⦌} {g f : C.Mor m} (ψ : ⦋k⦌ ⟶ ⦋m⦌)
    {θ' φ' : ⦋k⦌ ⟶ ⦋n⦌} (hθ : ψ ≫ θ = θ') (hφ : ψ ≫ φ = φ')
    (h : C.Commutes (C.resM θ Φ) g f (C.resM φ Φ)) :
    C.Commutes (C.resM θ' Φ) (C.resM ψ g) (C.resM ψ f) (C.resM φ' Φ) := by
  have := h.resM ψ
  rwa [C.resM_resM_eq ψ θ hθ, C.resM_resM_eq ψ φ hφ] at this

/-- An arrow commuting with an identity between equal arrows is an identity. -/
theorem Commutes.isOne {p g f q : C.Mor n} (hp : C.IsIso p) (h : C.Commutes p g f q)
    (hf : C.IsOne f) (hq : q = p) : C.IsOne g := by
  subst hq
  refine .of_eq (x := C.tgt q) (Commutes.unique hp h ⟨(C.src_one _).symm, h.2.1, ?_⟩)
  rw [C.comp_one']
  exact (hf.comp_left _).symm

/-- An arrow commuting with a split arrow is split. -/
theorem Commutes.isSplitEpi {p g f q : C.Mor n} (hq : C.IsIso q) (h : C.Commutes p g f q)
    (hf : C.IsSplitEpi f) : C.IsSplitEpi g := by
  obtain ⟨k₁, k₂, e⟩ := h
  exact (e.symm ▸ hf.comp_isIso hq k₂ : C.IsSplitEpi (C.comp p g k₁)).of_comp

/-- A unit and a counit move along an invertible arrow of chains. -/
theorem IsZigzagChain.of_iso {ω : C.Ob 4} {η ε : C.Mor 1} (h : C.IsZigzagChain ω η ε)
    {Φ : C.Mor 4} (hs : C.src Φ = ω) (hΦ : C.IsIso Φ)
    (e : C.resM (vtx ![2, 3, 4]) Φ = C.resM (vtx ![0, 1, 2]) Φ)
    (h₀ : C.IsOne (C.resM (vtx ![0]) Φ)) (h₁ : C.IsOne (C.resM (vtx ![1]) Φ)) :
    ∃ η' ε', C.IsZigzagChain (C.tgt Φ) η' ε' := by
  subst hs
  have tri : ∀ {l : ℕ} (ψ : ⦋l⦌ ⟶ ⦋2⦌) {θ φ : ⦋l⦌ ⟶ ⦋4⦌}, ψ ≫ vtx ![2, 3, 4] = θ →
      ψ ≫ vtx ![0, 1, 2] = φ → C.resM θ Φ = C.resM φ Φ := fun ψ _ _ hθ hφ => by
    rw [← C.resM_resM_eq _ _ hθ, e, C.resM_resM_eq _ _ hφ]
  have h₂ : C.IsOne (C.resM (vtx ![2]) Φ) :=
    (tri (vtx ![0]) (θ := vtx ![2]) (φ := vtx ![0]) (by decide) (by decide)).symm ▸ h₀
  have h₃ : C.IsOne (C.resM (vtx ![3]) Φ) :=
    (tri (vtx ![1]) (θ := vtx ![3]) (φ := vtx ![1]) (by decide) (by decide)).symm ▸ h₁
  have eq₁₃ : C.resM (vtx ![3, 3]) Φ = C.resM (vtx ![1, 1]) Φ :=
    tri (vtx ![1, 1]) (by decide) (by decide)
  have eq₀₂ : C.resM (vtx ![2, 4]) Φ = C.resM (vtx ![0, 2]) Φ :=
    tri (vtx ![0, 2]) (by decide) (by decide)
  have eq₂ : C.resM (vtx ![2, 2]) Φ = C.resM (vtx ![0, 0]) Φ :=
    tri (vtx ![0, 0]) (by decide) (by decide)
  obtain ⟨η', ηs, ηt, cη⟩ := exists_transport hΦ _ _ η h.src_unit h.tgt_unit
  obtain ⟨ε', εs, εt, cε⟩ := exists_transport hΦ _ _ ε h.src_counit h.tgt_counit
  have side : ∀ {p g f q : C.Mor 0}, C.Commutes p g f q → C.IsOne p → C.IsOne q → C.IsOne f →
      C.IsOne g := fun {p g f q} hc hp hq hf => by
    obtain ⟨a, b, c⟩ := hc
    rw [hp.comp_left, hq.comp_right] at c
    exact c ▸ hf
  refine ⟨η', ε', ⟨ηs, ηt, ⟨?_, ?_⟩, εs, εt, ⟨?_, ?_⟩, ?_, ?_⟩⟩
  · exact side (cη.restrict (vtx ![0]) (θ' := vtx ![1]) (φ' := vtx ![1]) (by decide) (by decide))
      h₁ h₁ h.unit_sides.1
  · exact side (cη.restrict (vtx ![1]) (θ' := vtx ![1]) (φ' := vtx ![3]) (by decide) (by decide))
      h₁ h₃ h.unit_sides.2
  · exact side (cε.restrict (vtx ![0]) (θ' := vtx ![0]) (φ' := vtx ![2]) (by decide) (by decide))
      h₀ h₂ h.counit_sides.1
  · exact side (cε.restrict (vtx ![1]) (θ' := vtx ![2]) (φ' := vtx ![2]) (by decide) (by decide))
      h₂ h₂ h.counit_sides.2
  · obtain ⟨W, V, Ws, Wt, W₁, W₂, Vs, Vt, V₁, V₂, hz⟩ := h.right_zigzag
    obtain ⟨W', W's, W't, cW⟩ := exists_transport hΦ _ _ W Ws Wt
    obtain ⟨V', V's, V't, cV⟩ := exists_transport hΦ _ _ V Vs Vt
    refine ⟨W', V', W's, W't, ?_, ?_, V's, V't, ?_, ?_, fun k => ?_⟩
    · exact (cW.restrict (vtx ![0, 1]) (θ' := vtx ![0, 1]) (φ' := vtx ![0, 1]) (by decide)
        (by decide)).isOne (hΦ.resM _) W₁ rfl
    · have c := cW.restrict (vtx ![1, 2]) (θ' := vtx ![1, 1]) (φ' := vtx ![1, 3]) (by decide)
        (by decide)
      rw [W₂] at c
      exact c.unique (hΦ.resM _) cη
    · have c := cV.restrict (vtx ![0, 1]) (θ' := vtx ![0, 2]) (φ' := vtx ![2, 2]) (by decide)
        (by decide)
      rw [V₁] at c
      exact c.unique (hΦ.resM _) cε
    · exact (cV.restrict (vtx ![1, 2]) (θ' := vtx ![2, 3]) (φ' := vtx ![2, 3]) (by decide)
        (by decide)).isOne (hΦ.resM _) V₂ rfl
    · have a := cW.restrict (vtx ![0, 2]) (θ' := vtx ![0, 1]) (φ' := vtx ![0, 3]) (by decide)
        (by decide)
      have b := cV.restrict (vtx ![0, 2]) (θ' := vtx ![0, 3]) (φ' := vtx ![2, 3]) (by decide)
        (by decide)
      have kf : C.tgt (C.resM (vtx ![0, 2]) W) = C.src (C.resM (vtx ![0, 2]) V) := by
        rw [C.tgt_resM, C.src_resM, Wt, Vs, C.res_res, C.res_res]
        exact C.res_congr (by decide) _
      obtain ⟨k₁, k₂, e'⟩ := a.comp b k kf
      exact IsIso.of_comp_left (hΦ.resM _) (e'.symm ▸ (hz kf).comp (hΦ.resM _) k₂)
  · obtain ⟨W, V, Ws, Wt, W₁, W₂, Vs, Vt, V₁, V₂, hz⟩ := h.left_zigzag
    obtain ⟨W', W's, W't, cW⟩ := exists_transport hΦ _ _ W Ws Wt
    obtain ⟨V', V's, V't, cV⟩ := exists_transport hΦ _ _ V Vs Vt
    refine ⟨W', V', W's, W't, ?_, ?_, V's, V't, ?_, ?_, fun k => ?_⟩
    · have c := cW.restrict (vtx ![0, 1]) (θ' := vtx ![3, 3]) (φ' := vtx ![1, 3]) (by decide)
        (by decide)
      rw [W₁, eq₁₃] at c
      exact c.unique (hΦ.resM _) cη
    · exact (cW.restrict (vtx ![1, 2]) (θ' := vtx ![3, 4]) (φ' := vtx ![3, 4]) (by decide)
        (by decide)).isOne (hΦ.resM _) W₂ rfl
    · exact (cV.restrict (vtx ![0, 1]) (θ' := vtx ![1, 2]) (φ' := vtx ![1, 2]) (by decide)
        (by decide)).isOne (hΦ.resM _) V₁ rfl
    · have c := cV.restrict (vtx ![1, 2]) (θ' := vtx ![2, 4]) (φ' := vtx ![2, 2]) (by decide)
        (by decide)
      rw [V₂, eq₀₂] at c
      exact c.unique (hΦ.resM _) cε
    · have a := cW.restrict (vtx ![0, 2]) (θ' := vtx ![3, 4]) (φ' := vtx ![1, 4]) (by decide)
        (by decide)
      have b := cV.restrict (vtx ![0, 2]) (θ' := vtx ![1, 4]) (φ' := vtx ![1, 2]) (by decide)
        (by decide)
      have kf : C.tgt (C.resM (vtx ![0, 2]) W) = C.src (C.resM (vtx ![0, 2]) V) := by
        rw [C.tgt_resM, C.src_resM, Wt, Vs, C.res_res, C.res_res]
        exact C.res_congr (by decide) _
      exact (a.comp b k kf).isSplitEpi (hΦ.resM _) (hz kf)

end SquareData

namespace SquareCalculus

open SquareData

variable {C : SquareCalculus.{u}}

/-- Two triangles glued at a vertex. -/
theorem isCover_four_middle :
    IsCover (n := 4) (vtx (m := 2) ![0, 1, 2]) (vtx (m := 2) ![2, 3, 4]) (vtx (m := 0) ![2])
      (vtx (m := 0) ![0]) :=
  isCover_interval' 2 0 2 rfl rfl rfl rfl (by decide) (by decide) (by decide) (by decide)

/-- The second side of an adjunction chain with equal triangles can be replaced by an isomorphic
edge. -/
theorem exists_isZigzagChain_of_iso {ω : C.Ob 4} {η ε : C.Mor 1}
    (h : C.IsZigzagChain ω η ε)
    (hω : C.res (vtx ![2, 3, 4]) ω = C.res (vtx ![0, 1, 2]) ω) {r : C.Mor 1} (hr : C.IsIso r)
    (rs : C.src r = C.res (vtx ![1, 2]) ω) (r₀ : C.IsOne (C.resM (vtx ![0]) r))
    (r₁ : C.IsOne (C.resM (vtx ![1]) r)) :
    ∃ (ω' : C.Ob 4) (η' ε' : C.Mor 1), C.res (vtx ![1, 2]) ω' = C.tgt r ∧
      C.res (vtx ![2, 3]) ω' = C.res (vtx ![2, 3]) ω ∧
      C.res (vtx ![2, 3, 4]) ω' = C.res (vtx ![0, 1, 2]) ω' ∧ C.IsZigzagChain ω' η' ε' := by
  let x := C.res (vtx ![0, 1, 2]) ω
  let E := C.res (vtx ![0, 1]) ω
  have x₁ : C.res (vtx ![0, 1]) x = E := C.res_res_eq _ _ (by decide) ω
  have x₂ : C.res (vtx ![1, 2]) x = C.src r := (C.res_res_eq _ _ (by decide) ω).trans rs.symm
  have er : C.resM (vtx ![0]) r = C.one (C.res (vtx ![1]) E) := by
    rw [r₀, C.src_resM, rs]
    simp only [E, C.res_res]
    exact congrArg C.one (C.res_congr (by decide) ω)
  obtain ⟨T, T₁, T₂⟩ := C.exists_glue isCover_two E (C.tgt r)
    (by rw [← C.tgt_resM, er, C.tgt_one])
  obtain ⟨w, ws, wt, w₁, w₂⟩ := C.exists_lift isCover_two x T (C.one E) r
    (by rw [C.src_one, x₁]) (by rw [C.tgt_one, T₁]) x₂.symm T₂.symm (by rw [C.resM_one, er])
  have hw : C.IsIso w := C.isIso_of_cover isCover_two w (w₁ ▸ C.isIso_one _) (w₂ ▸ hr)
  have wv : C.resM (vtx ![2]) w = C.resM (vtx ![0]) w := by
    have a : C.IsOne (C.resM (vtx ![2]) w) := by
      rw [← C.resM_resM_eq (vtx ![1]) (vtx ![1, 2]) (φ := vtx ![2]) (by decide) w, w₂]
      exact r₁
    have b : C.IsOne (C.resM (vtx ![0]) w) := by
      rw [← C.resM_resM_eq (vtx ![0]) (vtx ![0, 1]) (φ := vtx ![0]) (by decide) w, w₁]
      exact (isOne_one E).resM _
    refine a.trans (Eq.trans (congrArg C.one ?_) b.symm)
    simp only [C.src_resM, ws, x, C.res_res]
    have := congrArg (C.res (vtx (m := 0) ![0])) hω
    simp only [C.res_res] at this
    exact ((C.res_congr (by decide) ω).trans this)
  obtain ⟨ω', ω₁, ω₂⟩ := C.exists_glue isCover_four_middle T T (by
    rw [← wt, ← C.tgt_resM, ← C.tgt_resM, wv])
  obtain ⟨Φ, Φs, Φt, Φ₁, Φ₂⟩ := C.exists_lift isCover_four_middle ω ω' w w ws
    (wt.trans ω₁.symm) (ws.trans hω.symm) (wt.trans ω₂.symm) wv
  have hΦ : C.IsIso Φ := C.isIso_of_cover isCover_four_middle Φ (Φ₁ ▸ hw) (Φ₂ ▸ hw)
  obtain ⟨η', ε', h'⟩ := h.of_iso Φs hΦ (Φ₂.trans Φ₁.symm)
    (by
      rw [← C.resM_resM_eq (vtx ![0]) (vtx ![0, 1, 2]) (φ := vtx ![0]) (by decide) Φ, Φ₁,
        ← C.resM_resM_eq (vtx ![0]) (vtx ![0, 1]) (φ := vtx ![0]) (by decide) w, w₁]
      exact (isOne_one E).resM _)
    (by
      rw [← C.resM_resM_eq (vtx ![1]) (vtx ![0, 1, 2]) (φ := vtx ![1]) (by decide) Φ, Φ₁,
        ← C.resM_resM_eq (vtx ![1]) (vtx ![0, 1]) (φ := vtx ![1]) (by decide) w, w₁]
      exact (isOne_one E).resM _)
  rw [Φt] at h'
  refine ⟨ω', η', ε', ?_, ?_, ω₂.trans ω₁.symm, h'⟩
  · rw [← C.res_res_eq (vtx ![1, 2]) (vtx ![0, 1, 2]) (φ := vtx ![1, 2]) (by decide) ω', ω₁, T₂]
  · rw [← C.res_res_eq (vtx ![0, 1]) (vtx ![2, 3, 4]) (φ := vtx ![2, 3]) (by decide) ω', ω₂, T₁,
      ← C.res_res_eq (vtx ![0, 1]) (vtx ![2, 3, 4]) (φ := vtx ![2, 3]) (by decide) ω, hω, x₁]

end SquareCalculus

end HigherCat.PointedMorita
