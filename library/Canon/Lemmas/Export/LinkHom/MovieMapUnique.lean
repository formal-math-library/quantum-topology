/-
The chain maps of a movie agree up to homotopy and are kept by a change of coefficients.
-/
import Canon.Lemmas.ClarkMorrisonWalker.LiesOn
import Canon.Lemmas.Export.LinkHom.BaseChangeStepMap
import Canon.Lemmas.Export.LinkHom.BigonMapUnique
import Canon.Lemmas.FurtherTheory.ClarkMorrisonWalker.ThirdMoveUnique

/-!
# The chain maps of movies, up to homotopy and under a change of coefficients

Over every ring and at every unit two chain maps of one step of a movie of link diagrams are
homotopic, and so are two chain maps of one movie.  A ring map that carries the parameter to the
parameter carries the chain maps of a movie to chain maps of that movie.

## Main results

* `Export.homotopic_of_isStepMap`, `Export.homotopic_of_isMovieMap`;
* `Export.isMovieMap_baseChange`.
-/

noncomputable section

open CategoryTheory ClarkMorrisonWalker BarNatan

namespace Export

variable {R S : Type} [CommRing R] [CommRing S] {f : R →+* S} {ω : Rˣ} {ω' : Sˣ}
  {X Y : OrientedTangleDiagram []}

/-- Chain maps with the same entries are equal. -/
theorem hom_ext_chainEntry {φ ψ : recordComplex R ω X ⟶ recordComplex R ω Y}
    (h : ∀ s t, chainEntry φ s t = chainEntry ψ s t) : φ = ψ :=
  HomologicalComplex.hom_ext _ _ fun _ => Mat_.hom_ext _ _ fun p q =>
    (chainEntry_eq_f φ p q).symm.trans ((h p.1 q.1).trans (chainEntry_eq_f ψ p q))

/-- Homotopy equivalences with homotopic inverses are homotopic. -/
theorem homotopic_of_inv (e e' : HomotopyEquiv (recordComplex R ω X) (recordComplex R ω Y))
    (H : Homotopy e.inv e'.inv) : Nonempty (Homotopy e.hom e'.hom) :=
  ⟨((Homotopy.ofEq (Category.comp_id _).symm).trans
    ((e'.homotopyInvHomId.symm.compLeft e.hom).trans
      (Homotopy.ofEq (Category.assoc _ _ _).symm))).trans
    ((((H.symm.compLeft e.hom).trans e.homotopyHomInvId).compRight e'.hom).trans
      (Homotopy.ofEq (Category.id_comp _)))⟩

/-- A class of a state surface is determined by its seams, its joins and the point with the dot. -/
theorem eq_of_isStateSurfaceClass {P P' : Diagram.PD} {o : P.Orientation} {o' : P'.Orientation}
    {s : P.State} {s' : P'.State}
    {mate : P.StateMark o s ⊕ P'.StateMark o' s' → P.StateMark o s ⊕ P'.StateMark o' s'}
    {join dot} {x y : (DisCob.of (P.disorientedSmoothing o s) : DisCob R ω) ⟶
      DisCob.of (P'.disorientedSmoothing o' s')}
    (hx : IsStateSurfaceClass mate join dot x) (hy : IsStateSurfaceClass mate join dot y) :
    x = y := by
  cases dot with
  | none => exact eq_of_isStateSurfaceClass_none hx hy
  | some p =>
    obtain ⟨_, e, he, rfl⟩ := hx
    obtain ⟨_, e', he', rfl⟩ := hy
    cases he with
    | inl he => cases he' with | inl he' => rw [Diagram.PD.liesOn_unique he he']
    | inr he => cases he' with | inr he' => rw [Diagram.PD.liesOn_unique he he']

section Act

variable {d : ℕ} {ss : Fin d → List Bool} {T : ∀ j, OrientedTangleDiagram (ss j)}

/-- At most one chain map adds a given curl. -/
theorem eq_of_isKinkMap {b a : Bool}
    {D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString [a, !a] ss) []}
    {m J ν hJ m' J' ν' hJ'}
    {φ ψ : recordComplex R ω (D.composite (withActive (.strand a) T) (m := m) J ν hJ) ⟶
      recordComplex R ω (D.composite (withActive (.kink b a) T) (m := m') J' ν' hJ')}
    (hφ : IsKinkMap b a φ) (hψ : IsKinkMap b a ψ) : φ = ψ := by
  refine hom_ext_chainEntry fun s t => ?_
  rcases hφ s t with ⟨hs, hx⟩ | ⟨hs, hx⟩ <;> rcases hψ s t with ⟨hs', hy⟩ | ⟨hs', hy⟩
  · rcases hx with ⟨hneg, hx⟩ | ⟨k, y, z, hk, hy₁, hz₁, hx⟩ <;>
      rcases hy with ⟨hneg', hy⟩ | ⟨k', y', z', hk', hy₂, hz₂, hy⟩
    · exact eq_of_isStateSurfaceClass hx hy
    · exact absurd hk' (hneg k')
    · exact absurd hk (hneg' k)
    · obtain rfl : k = k' := Subsingleton.elim (α := Fin 1) k k'
      rw [hx, hy, eq_of_isStateSurfaceClass hy₁ hy₂, eq_of_isStateSurfaceClass hz₁ hz₂]
  · exact absurd hs hs'
  · exact absurd hs' hs
  · exact hx.trans hy.symm

variable {s₀ : List Bool} {D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString s₀ ss) []}
  {L L' : OrientedTangleDiagram s₀}
  {m : ℕ} {J : D.PieceRegion (withActive L T) → Fin m}
  {ν : Fin (Fintype.card (D.SeamLoop (withActive L T))) ≃ D.SeamLoop (withActive L T)}
  {hJ : D.IsRegionGluing (withActive L T) J}
  {m' : ℕ} {J' : D.PieceRegion (withActive L' T) → Fin m'}
  {ν' : Fin (Fintype.card (D.SeamLoop (withActive L' T))) ≃ D.SeamLoop (withActive L' T)}
  {hJ' : D.IsRegionGluing (withActive L' T) J'}

/-- At most one chain map belongs to a birth, a death or a saddle inside a diagram. -/
theorem eq_of_isMorseMap
    {φ ψ : recordComplex R ω (D.composite (withActive L T) J ν hJ) ⟶
      recordComplex R ω (D.composite (withActive L' T) J' ν' hJ')}
    (hφ : IsMorseMap φ) (hψ : IsMorseMap ψ) : φ = ψ := by
  refine hom_ext_chainEntry fun s t => ?_
  rcases hφ.2 s t with ⟨ha, k, mate, join, hp, _, hx⟩ | ⟨hno, hx⟩ <;>
    rcases hψ.2 s t with ⟨ha', k', mate', join', hp', _, hy⟩ | ⟨hno', hy⟩
  · obtain ⟨rfl, rfl, rfl⟩ := hp
    obtain ⟨rfl, rfl, rfl⟩ := hp'
    exact hx.trans hy.symm
  · exact absurd hp (hno' ha _ _ _)
  · exact absurd hp' (hno ha' _ _ _)
  · exact hx.trans hy.symm

end Act

/-- **Two chain maps of one step are homotopic.** -/
theorem homotopic_of_isStepMap {σ : MovieStep X Y}
    {φ ψ : recordComplex R ω X ⟶ recordComplex R ω Y} (hφ : IsStepMap σ φ) (hψ : IsStepMap σ ψ) :
    Nonempty (Homotopy φ ψ) := by
  cases σ with
  | relabel e r π h =>
    refine ⟨Homotopy.ofEq (hom_ext_chainEntry fun s t => ?_)⟩
    rcases (hφ s t).2 with ⟨ht, _, hx⟩ | ⟨ht, hx⟩ <;>
      rcases (hψ s t).2 with ⟨ht', _, hy⟩ | ⟨ht', hy⟩
    exacts [hx.trans hy.symm, absurd ht ht', absurd ht' ht, hx.trans hy.symm]
  | act D σ T J ν hJ J' ν' hJ' =>
    cases σ with
    | r1 b a =>
      obtain ⟨-, e, rfl, he⟩ := hφ
      obtain ⟨-, e', rfl, he'⟩ := hψ
      exact homotopic_of_inv e e' (Homotopy.ofEq (eq_of_isKinkMap he he'))
    | r1Inv b a => exact ⟨Homotopy.ofEq (eq_of_isKinkMap hφ.2 hψ.2)⟩
    | r2 a c =>
      obtain ⟨h2, e, rfl, he⟩ := hφ
      obtain ⟨-, e', rfl, he'⟩ := hψ
      exact homotopic_of_inv e e'
        (Homotopy.ofEq (eq_of_isStepMap_r2Inv D T J' ν' hJ' J ν hJ ⟨h2, he⟩ ⟨h2, he'⟩))
    | r2Inv a c => exact ⟨Homotopy.ofEq (eq_of_isStepMap_r2Inv D T J ν hJ J' ν' hJ' hφ hψ)⟩
    | r3 h a b c => exact hφ.2.homotopic hψ.2
    | r3Inv h a b c =>
      obtain ⟨-, e, rfl, he⟩ := hφ
      obtain ⟨-, e', rfl, he'⟩ := hψ
      exact homotopic_of_inv e e' (he.homotopic he').some
    | birth b => exact ⟨Homotopy.ofEq (eq_of_isMorseMap hφ hψ)⟩
    | death b => exact ⟨Homotopy.ofEq (eq_of_isMorseMap hφ hψ)⟩
    | saddle a => exact ⟨Homotopy.ofEq (eq_of_isMorseMap hφ hψ)⟩

/-- **Two chain maps of one movie are homotopic.** -/
theorem homotopic_of_isMovieMap {m : Movie X Y} {φ ψ : recordComplex R ω X ⟶ recordComplex R ω Y}
    (hφ : IsMovieMap m φ) (hψ : IsMovieMap m ψ) : Nonempty (Homotopy φ ψ) := by
  induction m with
  | nil => exact ⟨Homotopy.ofEq (Eq.trans hφ (Eq.symm hψ))⟩
  | cons m σ ih =>
    obtain ⟨φ₁, φ₂, h₁, h₂, rfl⟩ := hφ
    obtain ⟨ψ₁, ψ₂, h₁', h₂', rfl⟩ := hψ
    exact ⟨(ih h₁ h₁').some.comp (homotopic_of_isStepMap h₂ h₂').some⟩

/-- A chain map of a movie stays one over the other coefficients. -/
theorem isMovieMap_baseChange (hω : f ω = ω') {m : Movie X Y}
    {φ : recordComplex R ω X ⟶ recordComplex R ω Y} (hφ : IsMovieMap m φ) :
    IsMovieMap m (baseChangeChainMap hω φ) := by
  induction m with
  | nil =>
    obtain rfl : φ = 𝟙 _ := hφ
    exact baseChangeChainMap_id hω
  | cons m σ ih =>
    obtain ⟨ψ, χ, hψ, hχ, rfl⟩ := hφ
    exact ⟨_, _, ih hψ, isStepMap_baseChange hω hχ, baseChangeChainMap_comp hω ψ χ⟩

end Export

end
