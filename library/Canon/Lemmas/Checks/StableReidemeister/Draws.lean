/-
Diagrams of links in thickened surfaces, up to isotopy of the link.
-/
import Canon.Lemmas.Checks.StableReidemeister.Relation
import Canon.Lemmas.Checks.StableReidemeister.Thicken
import Canon.Lemmas.Skein.Fibred.CoreFamilyOps
import Canon.Lemmas.Skein.FiniteGeneration.ModelTransfer
import Canon.Lemmas.Skein.MarkedReidemeister.CoreFamilyMoves
import Canon.Lemmas.Skein.MarkedReidemeister.Flip.Main
import Canon.Lemmas.Virtual.ExampleIsotopies

/-!
# Diagrams of a link up to isotopy

A diagram on a compact oriented surface draws a link in a thickened closed surface when it is a
diagram of a link which is isotopic to the given one.  Two diagrams which draw the same link
differ by Reidemeister moves on a copy of its surface, by the theorem of Reidemeister for marked
diagrams on a surface.
-/

open Set Function Diagram Skein.Fibred
open scoped Manifold ContDiff

noncomputable section

namespace Checks.StableReidemeister

section Reindex

variable {E H E' H' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [TopologicalSpace F] [ChartedSpace H' F] {m n : ℕ}

/-- A relabelled core system is a core system. -/
theorem isCoreSystem_reindex {c : Fin n → ℝ → M} (hc : IsCoreSystem I c) (e : Fin m ≃ Fin n) :
    IsCoreSystem I fun i => c (e i) :=
  ⟨fun i => hc.1 (e i), fun i => hc.2.1 (e i), fun i => hc.2.2.1 (e i), fun i j s s' h =>
    (hc.2.2.2.1 (e i) (e j) s s' h).imp (fun h => e.injective h) id, fun i => hc.2.2.2.2 (e i)⟩

/-- A relabelled family of core systems is a family of core systems. -/
theorem isCoreFamily_reindex {C : ℝ → Fin n → ℝ → M} (hC : IsCoreFamily I C)
    (e : Fin m ≃ Fin n) : IsCoreFamily I fun u i => C u (e i) :=
  ⟨fun i => hC.1 (e i), fun u hu => isCoreSystem_reindex (hC.2 u hu) e⟩

/-- The relabelled diagram is a marked shadow of the relabelled curves. -/
theorem isMarkedShadow_reindex [IsManifold I ∞ M] {o : Manifold.Orientation I M} {p : M → F}
    {c : Fin n → ℝ → M} {D : MarkedDiagram J F n} (h : D.IsMarkedShadow o p c)
    (e : Fin m ≃ Fin n) : (D.reindex e).IsMarkedShadow o p fun i => c (e i) :=
  ⟨fun i => h.1 (e i), fun e' ψ hψ i j s t hst hne =>
    h.2 e' ψ hψ (e i) (e j) s t hst fun h => hne ⟨e.injective h.1, h.2⟩⟩

end Reindex

section Joined

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {m n : ℕ}
  {c c' c'' : Fin n → ℝ → M}

variable (I) in
/-- Two systems of disjoint embedded closed curves, of period `2π`, are **joined** when a smooth
family of such systems leads from the first to the second. -/
def Joined (c c' : Fin n → ℝ → M) : Prop :=
  ∃ C : ℝ → Fin n → ℝ → M, MarkedDiagram.IsCoreFamily2π I C ∧ C 0 = c ∧ C 1 = c'

/-- The first of two joined systems of curves is a core system. -/
theorem Joined.left (h : Joined I c c') : IsCoreSystem I fun i s => c i (2 * Real.pi * s) := by
  obtain ⟨C, hC, rfl, -⟩ := h
  exact hC.2 0 (left_mem_Icc.2 zero_le_one)

/-- The second of two joined systems of curves is a core system. -/
theorem Joined.right (h : Joined I c c') : IsCoreSystem I fun i s => c' i (2 * Real.pi * s) := by
  obtain ⟨C, hC, -, rfl⟩ := h
  exact hC.2 1 (right_mem_Icc.2 zero_le_one)

/-- A core system is joined to itself. -/
theorem joined_refl (hc : IsCoreSystem I fun i s => c i (2 * Real.pi * s)) : Joined I c c :=
  ⟨fun _ => c, hc.isCoreFamily_const, rfl, rfl⟩

/-- A family run backwards. -/
theorem Joined.symm (h : Joined I c c') : Joined I c' c := by
  obtain ⟨C, hC, rfl, rfl⟩ := h
  exact ⟨fun u => C (1 - u), IsCoreFamily.symm hC, congrArg C (sub_zero 1), congrArg C (sub_self 1)⟩

/-- A family of core systems of period `1` joins its ends, run through at the slower speed. -/
theorem joined_of_isCoreFamily {C : ℝ → Fin n → ℝ → M} (hC : IsCoreFamily I C)
    (h₀ : ∀ i s, C 0 i s = c i (2 * Real.pi * s)) (h₁ : ∀ i s, C 1 i s = c' i (2 * Real.pi * s)) :
    Joined I c c' := by
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  refine ⟨fun u i t => C u i (t / (2 * Real.pi)), ?_, ?_, ?_⟩
  · have h : (fun u i s => C u i (2 * Real.pi * s / (2 * Real.pi))) = C := by
      funext u i s
      rw [mul_div_cancel_left₀ s hpi]
    show IsCoreFamily I fun u i s => C u i (2 * Real.pi * s / (2 * Real.pi))
    rw [h]
    exact hC
  · funext i t
    exact (h₀ i _).trans (by rw [mul_div_cancel₀ t hpi])
  · funext i t
    exact (h₁ i _).trans (by rw [mul_div_cancel₀ t hpi])

/-- Two families one after the other. -/
theorem Joined.trans (h : Joined I c c') (h' : Joined I c' c'') : Joined I c c'' := by
  obtain ⟨C, hC, rfl, h1⟩ := h
  obtain ⟨C', hC', h2, rfl⟩ := h'
  obtain ⟨C'', h3, h4, h5⟩ := IsCoreFamily.trans hC hC' (by rw [h1, h2])
  exact joined_of_isCoreFamily h3 (fun i s => congrFun (congrFun h4 i) s)
    fun i s => congrFun (congrFun h5 i) s

/-- Relabelled joined systems are joined. -/
theorem Joined.reindex (h : Joined I c c') (e : Fin m ≃ Fin n) :
    Joined I (fun i => c (e i)) fun i => c' (e i) := by
  obtain ⟨C, hC, rfl, rfl⟩ := h
  exact ⟨fun u i => C u (e i), isCoreFamily_reindex hC e, rfl, rfl⟩

end Joined

section Thicken

variable {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  {H₁ H₂ : Type*} [TopologicalSpace H₁] [TopologicalSpace H₂]
  {I₁ : ModelWithCorners ℝ E₁ H₁} {I₂ : ModelWithCorners ℝ E₂ H₂}
  {F₁ F₂ : Type*} [TopologicalSpace F₁] [TopologicalSpace F₂] [ChartedSpace H₁ F₁]
  [ChartedSpace H₂ F₂] [IsManifold I₁ ∞ F₁] [IsManifold I₂ ∞ F₂]
  {o₁ : Manifold.Orientation I₁ F₁} {o₂ : Manifold.Orientation I₂ F₂} {f : F₁ → F₂} {n : ℕ}

/-- An embedding of surfaces carries joined systems of curves in the thickened surfaces to joined
ones. -/
theorem Joined.map {c c' : Fin n → ℝ → F₁ × unitInterval} (h : Joined (I₁.prod (𝓡∂ 1)) c c')
    (hf : IsOrientedEmbedding o₁ o₂ f) :
    Joined (I₂.prod (𝓡∂ 1)) (fun i s => (Prod.map f id (c i s) : F₂ × unitInterval))
      fun i s => Prod.map f id (c' i s) := by
  obtain ⟨C, hC, rfl, rfl⟩ := h
  exact ⟨fun u i s => Prod.map f id (C u i s), hf.isCoreFamily hC, rfl, rfl⟩

end Thicken

/-- **Reidemeister's theorem on a compact oriented surface**, for diagrams of isotopic links:
marked shadows of joined systems of curves in the thickened surface differ by isotopies and
Reidemeister moves. -/
theorem reidemeisterRelated_of_joined (Z : CompactSurface) {n : ℕ}
    {c c' : Fin n → ℝ → Z.carrier × unitInterval} (h : Joined ((𝓡∂ 2).prod (𝓡∂ 1)) c c')
    {D D' : MarkedDiagram (𝓡∂ 2) Z.carrier n}
    (hD : D.IsMarkedShadow (thick Z.orientation) Prod.fst c)
    (hD' : D'.IsMarkedShadow (thick Z.orientation) Prod.fst c') :
    ReidemeisterRelated D D' := by
  obtain ⟨C, hC, rfl, rfl⟩ := h
  have hE : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := finrank_euclideanSpace_fin
  obtain ⟨D'', h1, h2⟩ := MarkedDiagram.exists_moveChain_of_isCoreFamily (finrank_thick hE) hE
    (thick Z.orientation) (isIBundle (𝓡∂ 2) Z.carrier) hC hD hD'
  exact reidemeisterRelated_of_moveChain (h1.trans h2.moveChain)

/-- The surface of a link in a thickened surface is a compact oriented surface in the sense of
this folder, up to an orientation preserving diffeomorphism. -/
theorem exists_compactSurface (P : Virtual.SurfaceLink) :
    ∃ (Z : CompactSurface) (Φ : P.S ≃ₘ^∞⟮P.model, 𝓡∂ 2⟯ Z.carrier),
      P.orientation.Preserves Z.orientation Φ := by
  obtain ⟨S, _, _, _, o, Φ, hΦ⟩ := Manifold.exists_overHalfSpace P.finrank_eq P.orientation
  have : T2Space S := Φ.toHomeomorph.t2Space
  have : CompactSpace S := Φ.toHomeomorph.compactSpace
  exact ⟨⟨S, o⟩, Φ, hΦ⟩

/-- An orientation preserving diffeomorphism is an orientation preserving embedding. -/
theorem isOrientedEmbedding_diffeomorph {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] {H₁ H₂ : Type*} [TopologicalSpace H₁]
    [TopologicalSpace H₂] {I₁ : ModelWithCorners ℝ E₁ H₁} {I₂ : ModelWithCorners ℝ E₂ H₂}
    {F₁ F₂ : Type*} [TopologicalSpace F₁] [TopologicalSpace F₂] [ChartedSpace H₁ F₁]
    [ChartedSpace H₂ F₂] [IsManifold I₁ ∞ F₁] [IsManifold I₂ ∞ F₂]
    {o₁ : Manifold.Orientation I₁ F₁} {o₂ : Manifold.Orientation I₂ F₂}
    {Φ : F₁ ≃ₘ^∞⟮I₁, I₂⟯ F₂} (h : o₁.Preserves o₂ Φ) : IsOrientedEmbedding o₁ o₂ Φ :=
  ⟨Φ.contMDiff, Φ.injective, h⟩

namespace DiagramPair

/-- The diagram `X` **draws** the link `P` in a thickened closed surface: it is the diagram, on a
surface embedded in the surface of `P`, of a link which is isotopic to `P`. -/
def Draws (X : DiagramPair) (P : Virtual.SurfaceLink) : Prop :=
  ∃ (f : X.surface.carrier → P.S)
    (hf : IsOrientedEmbedding X.surface.orientation P.orientation f) (e : Fin X.n ≃ Fin P.n)
    (c : Fin X.n → ℝ → P.S × unitInterval),
    Joined (P.model.prod (𝓡∂ 1)) (fun i => P.link (e i)) c ∧
      (imageDiagram P.finrank_eq hf X.diagram).IsMarkedShadow P.thickenedOrientation Prod.fst c

variable {X Y : DiagramPair} {P Q : Virtual.SurfaceLink}

/-- **Two diagrams which draw the same link are related.** -/
theorem Draws.related (hX : X.Draws P) (hY : Y.Draws P) : X.Related Y := by
  obtain ⟨f, hf, e, c, hc, hD⟩ := hX
  obtain ⟨g, hg, e', c', hc', hD'⟩ := hY
  obtain ⟨Z, Φ, hΦ⟩ := exists_compactSurface P
  have hΦ' := isOrientedEmbedding_diffeomorph hΦ
  have h1 : Joined (P.model.prod (𝓡∂ 1)) c fun i => c' ((e.trans e'.symm) i) := by
    have h2 := hc'.reindex (e.trans e'.symm)
    simp only [Equiv.trans_apply, Equiv.apply_symm_apply] at h2
    exact hc.symm.trans h2
  have h3 := hΦ'.isMarkedShadow P.finrank_eq finrank_euclideanSpace_fin hc.right hD
  have h4 := hΦ'.isMarkedShadow P.finrank_eq finrank_euclideanSpace_fin hc'.right hD'
  exact ⟨Z, _, _, hΦ'.comp hf, hΦ'.comp hg, e.trans e'.symm,
    reidemeisterRelated_of_joined Z (h1.map hΦ') h3 (isMarkedShadow_reindex h4 _)⟩

end DiagramPair

end Checks.StableReidemeister
