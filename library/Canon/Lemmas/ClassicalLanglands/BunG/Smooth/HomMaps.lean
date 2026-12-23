/-
Maps of families compared through their components.
-/
import Canon.Lemmas.ClassicalLanglands.BunG.Frames.BaseChange
import Canon.Lemmas.ClassicalLanglands.BunG.Smooth.FrameTwist

/-!
# Components of maps of families and frames of trivialised deformations

Maps of families over different maps of parameters are compared through their components.  If a
deformation `T` over `k ⊕ W` of a family `T₀` over `k` receives a compatible map from `T₀`, the
frames of `T` over a frame of `T₀` are its image twisted by exactly the matrices `1 + X`.

* `ClassicalLanglands.BunG.TwoChartTorsor.Hom.maps`: the components.
* `ClassicalLanglands.BunG.TwoChartTorsor.Hom.exists_factor`: factorisation through a map.
* `ClassicalLanglands.BunG.TwoChartTorsor.existsUnique_oneAddInr`: frames of trivialised
  deformations.
-/

noncomputable section

open ClassicalLanglands.Picard (TwoChartCurve)

universe u

namespace ClassicalLanglands.BunG.TwoChartTorsor

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {C : TwoChartCurve k} {n : ℕ}
  {c : Fin n → Fin n → H}

namespace Hom

variable {R R' R'' : Type u} [CommRing R] [Algebra k R] [CommRing R'] [Algebra k R'] [CommRing R'']
  [Algebra k R''] {f f' : R →ₐ[k] R'} {g g' : R' →ₐ[k] R''} {T : TwoChartTorsor H C R}
  {T' : TwoChartTorsor H C R'} {T'' : TwoChartTorsor H C R''}

/-- The three components of a map of families. -/
def maps (h : Hom f T T') :
    (T.P₀ →ₐ[k] T'.P₀) × (T.P₁ →ₐ[k] T'.P₁) × (T.P →ₐ[k] T'.P) :=
  (h.map₀, h.map₁, h.map)

/-- Composition depends only on the components. -/
theorem maps_comp_congr {h₁ : Hom f T T'} {h₂ : Hom f' T T'} {e₁ : Hom g T' T''}
    {e₂ : Hom g' T' T''} (hh : h₁.maps = h₂.maps) (he : e₁.maps = e₂.maps) :
    (e₁.comp h₁).maps = (e₂.comp h₂).maps := by
  simp only [maps, Prod.mk.injEq] at hh he
  simp [maps, comp, hh, he]

/-- The map of sections depends only on the components. -/
theorem mapPair_congr {h₁ : Hom f T T'} {h₂ : Hom f' T T'} (hh : h₁.maps = h₂.maps)
    (x : T.P₀.rows c × T.P₁.rows c) : h₁.mapPair x = h₂.mapPair x := by
  simp only [maps, Prod.mk.injEq] at hh
  exact Prod.ext (Subtype.ext (funext fun j ↦ DFunLike.congr_fun hh.1 _))
    (Subtype.ext (funext fun j ↦ DFunLike.congr_fun hh.2.1 _))

/-- The map of sections of a composite. -/
theorem mapPair_comp (h : Hom f T T') (h' : Hom g T' T'') (x : T.P₀.rows c × T.P₁.rows c) :
    (h'.comp h).mapPair x = h'.mapPair (h.mapPair x) :=
  Prod.ext (Subtype.ext rfl) (Subtype.ext rfl)

/-- The sections along a composite with prescribed components. -/
theorem mapPair_comp_eq {χ : R →ₐ[k] R''} {h : Hom f T T'} {h' : Hom g T' T''}
    {e : Hom χ T T''} (he : (h'.comp h).maps = e.maps) {p : ℕ}
    (x : Fin p → T.P₀.rows c × T.P₁.rows c) :
    h'.mapPair ∘ h.mapPair ∘ x = e.mapPair ∘ x :=
  funext fun i ↦ (mapPair_comp h h' (x i)).symm.trans (mapPair_congr he _)

/-- The identity acts trivially on sections. -/
theorem mapPair_id {p : ℕ} (x : Fin p → T.P₀.rows c × T.P₁.rows c) :
    (Hom.id T).mapPair ∘ x = x :=
  funext fun _ ↦ Prod.ext (Subtype.ext rfl) (Subtype.ext rfl)

/-- Transport along an equality of maps of parameters. -/
def copy (h : Hom f T T') (e : f' = f) : Hom f' T T' where
  map₀ := h.map₀
  map₁ := h.map₁
  map := h.map
  map_algebraMap₀ := e ▸ h.map_algebraMap₀
  map_algebraMap₁ := e ▸ h.map_algebraMap₁
  map_algebraMap := e ▸ h.map_algebraMap
  isEquivariant₀ := h.isEquivariant₀
  isEquivariant₁ := h.isEquivariant₁
  isEquivariant := h.isEquivariant
  comm₀ := h.comm₀
  comm₁ := h.comm₁

/-- Maps out of the target of a map agree if their composites with it do. -/
theorem maps_eq_of_comp (h : Hom f T T') {e₁ : Hom g T' T''} {e₂ : Hom g' T' T''} (hg : g' = g)
    (he : (e₁.comp h).maps = (e₂.comp h).maps) : e₁.maps = e₂.maps := by
  obtain ⟨e, -, hu⟩ := h.existsUnique_factor (χ := g) (χ' := g.comp f) (fun _ ↦ rfl) (e₁.comp h)
  have h₁ : e₁ = e := hu e₁ ⟨rfl, rfl, rfl⟩
  have h₂ : e₂.copy hg.symm = e := by
    simp only [maps, Prod.mk.injEq, comp] at he
    exact hu _ ⟨he.1.symm, he.2.1.symm, he.2.2.symm⟩
  exact (congrArg maps h₁).trans (congrArg maps h₂).symm

/-- A map factors through a map with prescribed composite. -/
theorem exists_factor (h : Hom f T T') {χ : R' →ₐ[k] R''} {χ' : R →ₐ[k] R''}
    (hχ : χ' = χ.comp f) (e : Hom χ' T T'') : ∃ e' : Hom χ T' T'', (e'.comp h).maps = e.maps := by
  obtain ⟨e', ⟨h₀, h₁, h₂⟩, -⟩ := h.existsUnique_factor (fun r ↦ DFunLike.congr_fun hχ r) e
  exact ⟨e', Prod.ext h₀ (Prod.ext h₁ h₂)⟩

end Hom

section Trivialised

variable {W : Type u} [AddCommGroup W] [Module k W] [Module kᵐᵒᵖ W] [IsCentralScalar k W]
  {T₀ : TwoChartTorsor H C k} {T : TwoChartTorsor H C (TrivSqZeroExt k W)}

/-- A twist by `1 + X` reduces to the frame it started from. -/
theorem mapPair_twistFrame_oneAddInr (h : Hom (TrivSqZeroExt.fstHom k k W) T T₀)
    (s : Hom (TrivSqZeroExt.inlAlgHom k k W) T₀ T) (hs : (h.comp s).maps = (Hom.id T₀).maps)
    {p : ℕ} (X : Matrix (Fin p) (Fin p) W) (x : Fin p → T₀.P₀.rows c × T₀.P₁.rows c) :
    h.mapPair ∘ T.twistFrame c (oneAddInr k X).1 (s.mapPair ∘ x) = x := by
  rw [h.mapPair_twistFrame, map_fst_oneAddInr, twistFrame_one, Hom.mapPair_comp_eq hs,
    Hom.mapPair_id]

/-- The frames of a trivialised deformation over a frame are its twists by the `1 + X`. -/
theorem existsUnique_oneAddInr (hc : FDComod.IsComatrix (k := k) c)
    (h : Hom (TrivSqZeroExt.fstHom k k W) T T₀) (s : Hom (TrivSqZeroExt.inlAlgHom k k W) T₀ T)
    (hs : (h.comp s).maps = (Hom.id T₀).maps) {j : ℤ} (hj : Function.Surjective (T₀.cech c j))
    {p : ℕ} {x : Fin p → T₀.P₀.rows c × T₀.P₁.rows c} (hx : T₀.IsFrame c j x)
    {y : Fin p → T.P₀.rows c × T.P₁.rows c} (hy : T.IsFrame c j y) (hxy : h.mapPair ∘ y = x) :
    ∃! X : Matrix (Fin p) (Fin p) W,
      T.twistFrame c (oneAddInr k X).1 (s.mapPair ∘ x) = y := by
  obtain ⟨M, hM, hMu⟩ := (s.isFrame hc hj hx).existsUnique_changeFrame hy
  have hM' : T.twistFrame c M.1 (s.mapPair ∘ x) = y := funext hM
  have e₁ : T₀.twistFrame c (M.1.map (TrivSqZeroExt.fstHom k k W)) x = x := by
    have := congrArg (h.mapPair ∘ ·) hM'
    simp only [h.mapPair_twistFrame, Hom.mapPair_comp_eq hs, Hom.mapPair_id, hxy] at this
    exact this
  have h1 : Units.map (TrivSqZeroExt.fstHom k k W).toRingHom.mapMatrix.toMonoidHom M = 1 :=
    (hx.existsUnique_changeFrame hx).unique (congr_fun e₁) (congr_fun (twistFrame_one _))
  have hone : M.1.map (TrivSqZeroExt.fstHom k k W) = 1 := congrArg Units.val h1
  refine ⟨_, (congrArg (T.twistFrame c · _) (eq_oneAddInr_of_map_fst hone)).symm.trans hM',
    fun X hX ↦ oneAddInr_injective (k := k) ?_⟩
  exact (hMu _ (congr_fun hX)).trans (Units.ext (eq_oneAddInr_of_map_fst hone))

end Trivialised

end ClassicalLanglands.BunG.TwoChartTorsor
