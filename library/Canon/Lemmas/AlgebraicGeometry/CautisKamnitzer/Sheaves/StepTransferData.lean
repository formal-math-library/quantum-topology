/-
The line bundles moved between chains.
-/
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Loci.StepTransfer
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Sheaves.ZigzagPairing

/-!
# The line bundles moved between chains

At a point where a linear map of coordinates carries the members of one chain around a step into
those of another, and bases of the steps to units, it carries the line bundle of the first step to
that of the second, and likewise for the dual bundles.  The identity, moving coordinates up and `z`
do so for equal members and for members that are preimages under `z`.

## Main results

* `AlgebraicGeometry.GradedRingDiagram.Subquotient.transfer_pullback`
* `CautisKamnitzer.transfer_pullback_lineData`, `CautisKamnitzer.transfer_pullback_dualLineData`
* `CautisKamnitzer.transfer_lineData`, `CautisKamnitzer.transfer_dualLineData`, with the forms
  `transfer_lineData_self`, `transfer_dualLineData_self` at equal points
* `CautisKamnitzer.isUnit_shiftUp`, `CautisKamnitzer.isUnit_shift` and their dual forms.
-/

noncomputable section

open AlgebraicGeometry GradedRingDiagram Matrix

namespace AlgebraicGeometry.GradedRingDiagram.Subquotient

variable {P Q P' Q' : Type} [Preorder P] [Preorder Q] [Preorder P'] [Preorder Q']
  {X : GradedRingDiagram P} {X' : GradedRingDiagram P'} {Y : GradedRingDiagram Q}
  {Y' : GradedRingDiagram Q'} {σ τ : Type} [Fintype σ] [Fintype τ]
  {C : Type} [CommRing C]

/-- **A map of coordinates carrying one bundle to another at a point** does so for their
pullbacks. -/
theorem transfer_pullback (S : X'.Subquotient σ) (T : Y'.Subquotient τ) (F : Map X X')
    (G : Map Y Y') {U : P} {V : Q} (χ : X.ring U →+* C) (χ' : Y.ring V →+* C)
    (f : (σ → C) →ₗ[C] (τ → C))
    (hnum : ∀ x ∈ S.num (F.base U), f ((χ.comp (F.app U).toRingHom) ∘ x) ∈ Submodule.span C
      ((χ'.comp (G.app V).toRingHom ∘ ·) '' (T.num (G.base V) : Set _)))
    (hden : ∀ x ∈ S.den (F.base U), f ((χ.comp (F.app U).toRingHom) ∘ x) ∈ Submodule.span C
      ((χ'.comp (G.app V).toRingHom ∘ ·) '' (T.den (G.base V) : Set _)))
    (h : ∃ g φ η g' φ' η', S.IsTrivialisedBy (F.base U) g φ η ∧
      T.IsTrivialisedBy (G.base V) g' φ' η' ∧
      IsUnit ((χ'.comp (G.app V).toRingHom ∘ φ') ⬝ᵥ f ((χ.comp (F.app U).toRingHom) ∘ g))) :
    (∀ x ∈ (S.pullbackSpan F).num U,
        f (χ ∘ x) ∈ Submodule.span C ((χ' ∘ ·) '' ((T.pullbackSpan G).num V : Set _))) ∧
      (∀ x ∈ (S.pullbackSpan F).den U,
        f (χ ∘ x) ∈ Submodule.span C ((χ' ∘ ·) '' ((T.pullbackSpan G).den V : Set _))) ∧
      ∃ g φ η g' φ' η', (S.pullbackSpan F).IsTrivialisedBy U g φ η ∧
        (T.pullbackSpan G).IsTrivialisedBy V g' φ' η' ∧ IsUnit ((χ' ∘ φ') ⬝ᵥ f (χ ∘ g)) := by
  have key {M : Submodule (X'.ring (F.base U)) (σ → X'.ring (F.base U))}
      {N : Submodule (Y'.ring (G.base V)) (τ → Y'.ring (G.base V))}
      (hMN : ∀ x ∈ M, f ((χ.comp (F.app U).toRingHom) ∘ x) ∈ Submodule.span C
        ((χ'.comp (G.app V).toRingHom ∘ ·) '' (N : Set _))) :
      ∀ x ∈ Submodule.span (X.ring U) ((F.app U ∘ ·) '' (M : Set _)),
        f (χ ∘ x) ∈ Submodule.span C ((fun z : τ → Y.ring V => χ' ∘ z) ''
          SetLike.coe (Submodule.span (Y.ring V)
            ((G.app V ∘ ·) '' (N : Set (τ → Y'.ring (G.base V)))))) := by
    intro x hx
    refine comp_mem_of_mem_span χ (M := (Submodule.span C _).comap f) ?_ hx
    rintro _ ⟨y, hy, rfl⟩
    refine Submodule.span_mono ?_ (hMN y hy)
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨_, Submodule.subset_span ⟨z, hz, rfl⟩, rfl⟩
  obtain ⟨g, φ, η, g', φ', η', h₁, h₂, hu⟩ := h
  exact ⟨key hnum, key hden, _, _, _, _, _, _, h₁.pullback F, h₂.pullback G, hu⟩

end AlgebraicGeometry.GradedRingDiagram.Subquotient

namespace CautisKamnitzer

open Chain

variable {N m n : ℕ} {hm : m + 2 ≤ N} {hn : n + 2 ≤ N} {d : ℤ} {w : Fin 2 → ℤ}
  {U : ChartSet (m + 2)} {V : ChartSet (n + 2)} {C : Type} [CommRing C]
  (ρ : chartOverlap hm U →+* C) (ρ' : chartOverlap hn V →+* C) {k : Fin (m + 2)} {l : Fin (n + 2)}
  (f : (Fin 2 × Fin N → C) →ₗ[C] (Fin 2 × Fin N → C))

/-- **A map carrying the members around a step** carries the line bundle of the step. -/
theorem transfer_lineData
    (hmem : ∀ r ≤ 1, ∀ x ∈ ((chartChain hm U).map ρ).member ((k : ℕ) + r),
      f x ∈ ((chartChain hn V).map ρ').member ((l : ℕ) + r))
    (hunit : ∀ c e c' e', IsStepBasis ((chartChain hm U).map ρ) k c e →
      IsStepBasis ((chartChain hn V).map ρ') l c' e' → IsUnit (c' ⬝ᵥ f e)) :
    (∀ x ∈ (lineData hm d w k).num U,
        f (ρ ∘ x) ∈ Submodule.span C ((ρ' ∘ ·) '' SetLike.coe ((lineData hn d w l).num V))) ∧
      (∀ x ∈ (lineData hm d w k).den U,
        f (ρ ∘ x) ∈ Submodule.span C ((ρ' ∘ ·) '' SetLike.coe ((lineData hn d w l).den V))) ∧
      ∃ g φ η g' φ' η', (lineData hm d w k).IsTrivialisedBy U g φ η ∧
        (lineData hn d w l).IsTrivialisedBy V g' φ' η' ∧ IsUnit ((ρ' ∘ φ') ⬝ᵥ f (ρ ∘ g)) := by
  refine ⟨fun x hx => mem_span_member_of_mem_map ρ' _
      (hmem 1 le_rfl _ ((member_map _ _ _).ge (Submodule.comp_mem_coordMap hx))),
    fun x hx => mem_span_member_of_mem_map ρ' _
      (hmem 0 zero_le_one _ ((member_map _ _ _).ge (Submodule.comp_mem_coordMap hx))), ?_⟩
  obtain ⟨c, e, η, hb, he, hc⟩ := exists_isStepBasis_homogeneous hm d w U k.2
  obtain ⟨c', e', η', hb', he', hc'⟩ := exists_isStepBasis_homogeneous hn d w V l.2
  exact ⟨e, c, η, e', c', η', isTrivialisedBy_lineData hm d w hb he hc,
    isTrivialisedBy_lineData hn d w hb' he' hc', hunit _ _ _ _ (hb.map ρ) (hb'.map ρ')⟩

/-- **A map carrying the annihilators around a step** carries the dual bundle of the step. -/
theorem transfer_dualLineData
    (hmem : ∀ r ≤ 1, ∀ x ∈ annihilatorVectors (((chartChain hm U).map ρ).member ((k : ℕ) + r)),
      f x ∈ annihilatorVectors (((chartChain hn V).map ρ').member ((l : ℕ) + r)))
    (hunit : ∀ c e c' e', IsStepBasis ((chartChain hm U).map ρ) k c e →
      IsStepBasis ((chartChain hn V).map ρ') l c' e' → IsUnit (e' ⬝ᵥ f c)) :
    (∀ x ∈ (dualLineData hm d w k).num U,
        f (ρ ∘ x) ∈ Submodule.span C ((ρ' ∘ ·) '' SetLike.coe ((dualLineData hn d w l).num V))) ∧
      (∀ x ∈ (dualLineData hm d w k).den U,
        f (ρ ∘ x) ∈ Submodule.span C ((ρ' ∘ ·) '' SetLike.coe ((dualLineData hn d w l).den V))) ∧
      ∃ g φ η g' φ' η', (dualLineData hm d w k).IsTrivialisedBy U g φ η ∧
        (dualLineData hn d w l).IsTrivialisedBy V g' φ' η' ∧
          IsUnit ((ρ' ∘ φ') ⬝ᵥ f (ρ ∘ g)) := by
  refine ⟨fun x hx => mem_span_annihilator_of_mem_map ρ' _ (hmem 0 zero_le_one _ ?_),
    fun x hx => mem_span_annihilator_of_mem_map ρ' _ (hmem 1 le_rfl _ ?_), ?_⟩
  · exact comp_mem_annihilatorVectors ρ hx
  · exact comp_mem_annihilatorVectors ρ hx
  obtain ⟨c, e, η, hb, he, hc⟩ := exists_isStepBasis_homogeneous hm d w U k.2
  obtain ⟨c', e', η', hb', he', hc'⟩ := exists_isStepBasis_homogeneous hn d w V l.2
  exact ⟨c, e, -η, c', e', -η', isTrivialisedBy_dualLineData hm d w hb he hc,
    isTrivialisedBy_dualLineData hn d w hb' he' hc', hunit _ _ _ _ (hb.map ρ) (hb'.map ρ')⟩

variable {a b i i' : ℕ} {M : Chain C N a} {L : Chain C N b}
  {c e c' e' : Fin 2 × Fin N → C}

/-- Bases of equal steps correspond up to units. -/
theorem isUnit_of_member_eq (h : ∀ r ≤ 1, L.member (i' + r) = M.member (i + r))
    (hb : IsStepBasis M i c e) (hb' : IsStepBasis L i' c' e') :
    IsUnit (c' ⬝ᵥ e) ∧ IsUnit (e' ⬝ᵥ c) := by
  have h' := dotProduct_mul_eq_one hb hb' (h 0 zero_le_one) (h 1 le_rfl)
  refine ⟨IsUnit.of_mul_eq_one _ h', ?_⟩
  rw [dotProduct_comm]
  exact IsUnit.of_mul_eq_one_right _ h'

section Pullback

variable {P Q : Type} [Preorder P] [Preorder Q] {X : GradedRingDiagram P}
  {Y : GradedRingDiagram Q} (F : Map X (chartDiagram hm d w)) (G : Map Y (chartDiagram hn d w))
  {U₀ : P} {V₀ : Q} (χ : X.ring U₀ →+* C) (χ' : Y.ring V₀ →+* C)

/-- A map carrying the members around a step carries the pullbacks of the line bundle. -/
theorem transfer_pullback_lineData
    (hmem : ∀ r ≤ 1, ∀ x ∈ ((chartChain hm (F.base U₀)).map
      (χ.comp (F.app U₀).toRingHom)).member ((k : ℕ) + r),
      f x ∈ ((chartChain hn (G.base V₀)).map
        (χ'.comp (G.app V₀).toRingHom)).member ((l : ℕ) + r))
    (hunit : ∀ c e c' e',
      IsStepBasis ((chartChain hm (F.base U₀)).map (χ.comp (F.app U₀).toRingHom)) k c e →
      IsStepBasis ((chartChain hn (G.base V₀)).map (χ'.comp (G.app V₀).toRingHom)) l c' e' →
        IsUnit (c' ⬝ᵥ f e)) :
    (∀ x ∈ ((lineData hm d w k).pullbackSpan F).num U₀, f (χ ∘ x) ∈ Submodule.span C
        ((χ' ∘ ·) '' SetLike.coe (((lineData hn d w l).pullbackSpan G).num V₀))) ∧
      (∀ x ∈ ((lineData hm d w k).pullbackSpan F).den U₀, f (χ ∘ x) ∈ Submodule.span C
        ((χ' ∘ ·) '' SetLike.coe (((lineData hn d w l).pullbackSpan G).den V₀))) ∧
      ∃ g φ η g' φ' η', ((lineData hm d w k).pullbackSpan F).IsTrivialisedBy U₀ g φ η ∧
        ((lineData hn d w l).pullbackSpan G).IsTrivialisedBy V₀ g' φ' η' ∧
          IsUnit ((χ' ∘ φ') ⬝ᵥ f (χ ∘ g)) :=
  have h := transfer_lineData (d := d) (w := w) (χ.comp (F.app U₀).toRingHom)
    (χ'.comp (G.app V₀).toRingHom) f hmem hunit
  Subquotient.transfer_pullback _ _ F G χ χ' f h.1 h.2.1 h.2.2

/-- A map carrying the annihilators around a step carries the pullbacks of the dual bundle. -/
theorem transfer_pullback_dualLineData
    (hmem : ∀ r ≤ 1, ∀ x ∈ annihilatorVectors (((chartChain hm (F.base U₀)).map
      (χ.comp (F.app U₀).toRingHom)).member ((k : ℕ) + r)),
      f x ∈ annihilatorVectors (((chartChain hn (G.base V₀)).map
        (χ'.comp (G.app V₀).toRingHom)).member ((l : ℕ) + r)))
    (hunit : ∀ c e c' e',
      IsStepBasis ((chartChain hm (F.base U₀)).map (χ.comp (F.app U₀).toRingHom)) k c e →
      IsStepBasis ((chartChain hn (G.base V₀)).map (χ'.comp (G.app V₀).toRingHom)) l c' e' →
        IsUnit (e' ⬝ᵥ f c)) :
    (∀ x ∈ ((dualLineData hm d w k).pullbackSpan F).num U₀, f (χ ∘ x) ∈ Submodule.span C
        ((χ' ∘ ·) '' SetLike.coe (((dualLineData hn d w l).pullbackSpan G).num V₀))) ∧
      (∀ x ∈ ((dualLineData hm d w k).pullbackSpan F).den U₀, f (χ ∘ x) ∈ Submodule.span C
        ((χ' ∘ ·) '' SetLike.coe (((dualLineData hn d w l).pullbackSpan G).den V₀))) ∧
      ∃ g φ η g' φ' η', ((dualLineData hm d w k).pullbackSpan F).IsTrivialisedBy U₀ g φ η ∧
        ((dualLineData hn d w l).pullbackSpan G).IsTrivialisedBy V₀ g' φ' η' ∧
          IsUnit ((χ' ∘ φ') ⬝ᵥ f (χ ∘ g)) :=
  have h := transfer_dualLineData (d := d) (w := w) (χ.comp (F.app U₀).toRingHom)
    (χ'.comp (G.app V₀).toRingHom) f hmem hunit
  Subquotient.transfer_pullback _ _ F G χ χ' f h.1 h.2.1 h.2.2

end Pullback

variable (j : Fin (m + 2)) {σ σ' : chartOverlap hm U →+* C}

/-- The line bundle stays at equal points. -/
theorem transfer_lineData_self (hσ : σ = σ') :
    (∀ x ∈ (lineData hm d w j).num U,
        LinearMap.id (R := C) (σ ∘ x) ∈
          Submodule.span C ((σ' ∘ ·) '' SetLike.coe ((lineData hm d w j).num U))) ∧
      (∀ x ∈ (lineData hm d w j).den U,
        LinearMap.id (R := C) (σ ∘ x) ∈
          Submodule.span C ((σ' ∘ ·) '' SetLike.coe ((lineData hm d w j).den U))) ∧
      ∃ g φ η g' φ' η', (lineData hm d w j).IsTrivialisedBy U g φ η ∧
        (lineData hm d w j).IsTrivialisedBy U g' φ' η' ∧
          IsUnit ((σ' ∘ φ') ⬝ᵥ LinearMap.id (R := C) (σ ∘ g)) := by
  subst hσ
  exact transfer_lineData σ σ LinearMap.id (fun _ _ _ h => h)
    fun _ _ _ _ hb hb' => (isUnit_of_member_eq (fun _ _ => rfl) hb hb').1

/-- The dual bundle stays at equal points. -/
theorem transfer_dualLineData_self (hσ : σ = σ') :
    (∀ x ∈ (dualLineData hm d w j).num U,
        LinearMap.id (R := C) (σ ∘ x) ∈
          Submodule.span C ((σ' ∘ ·) '' SetLike.coe ((dualLineData hm d w j).num U))) ∧
      (∀ x ∈ (dualLineData hm d w j).den U,
        LinearMap.id (R := C) (σ ∘ x) ∈
          Submodule.span C ((σ' ∘ ·) '' SetLike.coe ((dualLineData hm d w j).den U))) ∧
      ∃ g φ η g' φ' η', (dualLineData hm d w j).IsTrivialisedBy U g φ η ∧
        (dualLineData hm d w j).IsTrivialisedBy U g' φ' η' ∧
          IsUnit ((σ' ∘ φ') ⬝ᵥ LinearMap.id (R := C) (σ ∘ g)) := by
  subst hσ
  exact transfer_dualLineData σ σ LinearMap.id (fun _ _ _ h => h)
    fun _ _ _ _ hb hb' => (isUnit_of_member_eq (fun _ _ => rfl) hb hb').2

variable (hi : i + 1 ≤ a) (hN : i + 1 < N)
  (h : ∀ r ≤ 1, L.member (i' + r) = (M.member (i + r)).comap (shift C N))

include hi hN h

/-- Moving up matches bases of steps related by `z`. -/
theorem isUnit_shiftUp (hb : IsStepBasis M i c e) (hb' : IsStepBasis L i' c' e') :
    IsUnit (c' ⬝ᵥ shiftUp C N e) ∧ IsUnit (e' ⬝ᵥ shiftUp C N c) := by
  have h' := dotProduct_shift_mul_eq_one hi hN hb hb' (h 0 zero_le_one) (h 1 le_rfl)
  refine ⟨IsUnit.of_mul_eq_one _ h', ?_⟩
  rw [dotProduct_comm, dotProduct_shiftUp]
  exact IsUnit.of_mul_eq_one_right _ h'

/-- `z` matches bases of steps related by it. -/
theorem isUnit_shift (hb : IsStepBasis M i c e) (hb' : IsStepBasis L i' c' e') :
    IsUnit (c ⬝ᵥ shift C N e') ∧ IsUnit (e ⬝ᵥ shift C N c') := by
  have h' := dotProduct_shift_mul_eq_one hi hN hb hb' (h 0 zero_le_one) (h 1 le_rfl)
  refine ⟨IsUnit.of_mul_eq_one_right _ h', ?_⟩
  rw [dotProduct_comm, dotProduct_shift]
  exact IsUnit.of_mul_eq_one _ h'

end CautisKamnitzer

end
