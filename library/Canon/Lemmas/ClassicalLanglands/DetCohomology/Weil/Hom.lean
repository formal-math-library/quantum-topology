import Canon.Lemmas.ClassicalLanglands.DetCohomology.Weil.BaseMap
import Canon.Lemmas.ClassicalLanglands.DetCohomology.Weil.SideRatio
import Canon.Lemmas.ClassicalLanglands.DetCohomology.TwoTerm.BaseChange

/-!
# Change of base of bundles on two charts

Bundles on two charts, their twists and maps of twists over a ring `R` and over an algebra `S`,
with maps that are changes of base on the overlap and carry each chart to a spanning set. The Čech
complexes, their resolutions and the cokernels of maps change base with them.

## Main definitions

* `DetCohomology.Weil.Charts.Hom`, `DetCohomology.Weil.Bundle.Hom`,
  `DetCohomology.Weil.Twisted.Hom`, `DetCohomology.Weil.Map.Comm`.
* `DetCohomology.Weil.Twisted.Hom.resX`, `DetCohomology.Weil.Twisted.Hom.resY`,
  `DetCohomology.Weil.Twisted.Hom.resZ`.
-/

open Module

universe u

namespace DetCohomology.Weil

variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
  {P P' : Type u} [CommRing P] [Algebra R P] [CommRing P'] [Algebra S P'] [Algebra R P']
  [IsScalarTower R S P'] {r : ℕ}

theorem Charts.free (Q : Charts R P) : Module.Free R P :=
  .of_basis Q.zero.basis

/-- A change of base of the charts. -/
structure Charts.Hom (S : Type u) [CommRing S] [Algebra R S] [Algebra S P'] [IsScalarTower R S P']
    (Q : Charts R P) (Q' : Charts S P') where
  /-- The map of the rings of the overlaps. -/
  φ : P →ₐ[R] P'
  isBaseChange : IsBaseChange S φ.toLinearMap
  map_t : φ Q.t = (Q'.t : P')
  zero : Spans S φ (Q.zero.ring : Set P) (Q'.zero.ring : Set P')
  infty : Spans S φ (Q.infty.ring : Set P) (Q'.infty.ring : Set P')

variable {Q : Charts R P} {Q' : Charts S P'}

theorem Charts.Hom.map_t_inv (h : Q.Hom S Q') : h.φ ((Q.t⁻¹ : Pˣ) : P) = ((Q'.t⁻¹ : P'ˣ) : P') := by
  apply Q'.t.isUnit.mul_left_cancel
  rw [← h.map_t, ← map_mul, Units.mul_inv, map_one, h.map_t, Units.mul_inv]

/-- A change of base of a bundle with its determinant. -/
structure Bundle.Hom (h : Q.Hom S Q') (E : Bundle Q r) (E' : Bundle Q' r) where
  /-- The map of the bundle. -/
  mapE : BaseMap S h.φ E.S.E E'.S.E
  /-- The map of the determinant. -/
  mapK : BaseMap S h.φ E.S.K E'.S.K
  map_α : ∀ v, mapK.toLin (E.S.α v) = E'.S.α fun i ↦ mapE.toLin (v i)
  zero : Spans S mapE.toLin (E.E₀ : Set E.S.E.carrier) (E'.E₀ : Set E'.S.E.carrier)
  infty : Spans S mapE.toLin (E.E₁ : Set E.S.E.carrier) (E'.E₁ : Set E'.S.E.carrier)

variable {h : Q.Hom S Q'} {E : Bundle Q r} {E' : Bundle Q' r}

/-- A change of base of a line bundle with its twists. -/
structure Twisted.Hom (g : Bundle.Hom h E E') (L : Twisted E) (L' : Twisted E') where
  /-- The map of the line bundle. -/
  mapY : BaseMap S h.φ L.T.Y L'.T.Y
  /-- The map of the twist of the bundle. -/
  mapX : BaseMap S h.φ L.T.X L'.T.X
  /-- The map of the twist of the determinant. -/
  mapZ : BaseMap S h.φ L.T.Z L'.T.Z
  map_β : ∀ v y, mapX.toLin (L.T.β v y) = L'.T.β (g.mapE.toLin v) (mapY.toLin y)
  map_γ : ∀ z y, mapZ.toLin (L.T.γ z y) = L'.T.γ (g.mapK.toLin z) (mapY.toLin y)
  zero : Spans S mapY.toLin (L.Y₀ : Set L.T.Y.carrier) (L'.Y₀ : Set L'.T.Y.carrier)
  infty : Spans S mapY.toLin (L.Y₁ : Set L.T.Y.carrier) (L'.Y₁ : Set L'.T.Y.carrier)

namespace Twisted.Hom

variable {g : Bundle.Hom h E E'} {L : Twisted E} {L' : Twisted E'} (m : Twisted.Hom g L L')

theorem spanX₀ : Spans S m.mapX.toLin (L.T.spanX E.E₀ L.Y₀ : Set L.T.X.carrier)
    (L'.T.spanX E'.E₀ L'.Y₀ : Set L'.T.X.carrier) :=
  Spans.span_image2 m.mapX.map_smul h.zero L.T.β L'.T.β m.map_β g.zero m.zero

theorem spanX₁ : Spans S m.mapX.toLin (L.T.spanX E.E₁ L.Y₁ : Set L.T.X.carrier)
    (L'.T.spanX E'.E₁ L'.Y₁ : Set L'.T.X.carrier) :=
  Spans.span_image2 m.mapX.map_smul h.infty L.T.β L'.T.β m.map_β g.infty m.infty

theorem spanZ₀ : Spans S m.mapZ.toLin (L.T.spanZ E.E₀ L.Y₀ : Set L.T.Z.carrier)
    (L'.T.spanZ E'.E₀ L'.Y₀ : Set L'.T.Z.carrier) :=
  Spans.span_alternating m.mapZ.map_smul h.zero E.S.α E'.S.α g.map_α L.T.γ L'.T.γ m.map_γ
    g.zero m.zero

theorem spanZ₁ : Spans S m.mapZ.toLin (L.T.spanZ E.E₁ L.Y₁ : Set L.T.Z.carrier)
    (L'.T.spanZ E'.E₁ L'.Y₁ : Set L'.T.Z.carrier) :=
  Spans.span_alternating m.mapZ.map_smul h.infty E.S.α E'.S.α g.map_α L.T.γ L'.T.γ m.map_γ
    g.infty m.infty

end Twisted.Hom

section Complex

variable {M M' : Type u} [AddCommGroup M] [AddCommGroup M'] [Module R M] [Module R M'] [Module S M']
  [IsScalarTower R S M'] {j : M →ₗ[R] M'} {M₀ M₁ : Submodule R M} {M₀' M₁' : Submodule S M'}

/-- The map of Čech cochains of degree `0`. -/
def cechMap (h₀ : Spans S j M₀ M₀') (h₁ : Spans S j M₁ M₁') :
    M₀ × M₁ →ₗ[R] M₀' × M₁' :=
  h₀.restrict.prodMap h₁.restrict

theorem cech_cechMap (h₀ : Spans S j M₀ M₀') (h₁ : Spans S j M₁ M₁') (x : M₀ × M₁) :
    cech M₀' M₁' (cechMap h₀ h₁ x) = j (cech M₀ M₁ x) :=
  (map_add j (x.1 : M) x.2).symm

theorem isBaseChange_cechMap (hj : IsBaseChange S j) (h₀ : Spans S j M₀ M₀')
    (h₁ : Spans S j M₁ M₁') {T₀ T₁ : M →ₗ[R] M} (hT₀ : ∀ x, T₀ x ∈ M₀)
    (hT₀' : ∀ x ∈ M₀, T₀ x = x) (hT₁ : ∀ x, T₁ x ∈ M₁) (hT₁' : ∀ x ∈ M₁, T₁ x = x) :
    IsBaseChange S (cechMap h₀ h₁) :=
  IsBaseChange.prodMap _ _ (h₀.isBaseChange_restrict hj hT₀ hT₀')
    (h₁.isBaseChange_restrict hj hT₁ hT₁')

end Complex

section Cover

variable {M : Obj P} {M' : Obj P'} {n : ℕ}

theorem Cover.isBaseChange_restrict {u : Pˣ} (C : Chart R u) {U : Submodule C.ring M.carrier}
    (K : Cover C.ring U n) {A' : Subalgebra S P'} {U' : Submodule A' M'.carrier}
    {j : M.carrier →ₗ[R] M'.carrier} (hj : IsBaseChange S j)
    (hs : Spans S j (U.restrictScalars R : Set M.carrier) (U'.restrictScalars S : Set M'.carrier)) :
    IsBaseChange S hs.restrict := by
  obtain ⟨T, hT, hT'⟩ := K.exists_projection C rfl
  exact hs.isBaseChange_restrict hj hT hT'

theorem Cover.cechMap_isBaseChange {u v : Pˣ} (C₀ : Chart R u) (C₁ : Chart R v)
    {U : Submodule C₀.ring M.carrier} {V : Submodule C₁.ring M.carrier} (K₀ : Cover C₀.ring U n)
    (K₁ : Cover C₁.ring V n) {j : M.carrier →ₗ[R] M'.carrier} (hj : IsBaseChange S j)
    {U' V' : Submodule S M'.carrier}
    (h₀ : Spans S j (U.restrictScalars R : Set M.carrier) (U' : Set M'.carrier))
    (h₁ : Spans S j (V.restrictScalars R : Set M.carrier) (V' : Set M'.carrier)) :
    IsBaseChange S (cechMap (M₀ := U.restrictScalars R) (M₁ := V.restrictScalars R) h₀ h₁) := by
  obtain ⟨T₀, hT₀, hT₀'⟩ := K₀.exists_projection C₀ rfl
  obtain ⟨T₁, hT₁, hT₁'⟩ := K₁.exists_projection C₁ rfl
  exact isBaseChange_cechMap hj h₀ h₁ hT₀ hT₀' hT₁ hT₁'

end Cover

namespace Twisted.Hom

variable {g : Bundle.Hom h E E'} {L : Twisted E} {L' : Twisted E'} (m : Twisted.Hom g L L')

/-- The cochains of `E ⊗ L` of degree `0`. -/
noncomputable abbrev cochainX :=
  cechMap (M₀ := (L.T.spanX E.E₀ L.Y₀).restrictScalars R)
    (M₁ := (L.T.spanX E.E₁ L.Y₁).restrictScalars R)
    (M₀' := (L'.T.spanX E'.E₀ L'.Y₀).restrictScalars S)
    (M₁' := (L'.T.spanX E'.E₁ L'.Y₁).restrictScalars S) m.spanX₀ m.spanX₁

/-- The cochains of `L` of degree `0`. -/
noncomputable abbrev cochainY :=
  cechMap (M₀ := L.Y₀.restrictScalars R) (M₁ := L.Y₁.restrictScalars R)
    (M₀' := L'.Y₀.restrictScalars S) (M₁' := L'.Y₁.restrictScalars S) m.zero m.infty

/-- The cochains of `det E ⊗ L` of degree `0`. -/
noncomputable abbrev cochainZ :=
  cechMap (M₀ := (L.T.spanZ E.E₀ L.Y₀).restrictScalars R)
    (M₁ := (L.T.spanZ E.E₁ L.Y₁).restrictScalars R)
    (M₀' := (L'.T.spanZ E'.E₀ L'.Y₀).restrictScalars S)
    (M₁' := (L'.T.spanZ E'.E₁ L'.Y₁).restrictScalars S) m.spanZ₀ m.spanZ₁

theorem isBaseChange_cochainX : IsBaseChange S m.cochainX :=
  L.cover₀.coverX.cechMap_isBaseChange Q.zero Q.infty L.cover₁.coverX m.mapX.isBaseChange _ _

theorem isBaseChange_cochainY : IsBaseChange S m.cochainY :=
  L.cover₀.coverY.cechMap_isBaseChange Q.zero Q.infty L.cover₁.coverY m.mapY.isBaseChange _ _

theorem isBaseChange_cochainZ : IsBaseChange S m.cochainZ :=
  L.cover₀.coverZ.cechMap_isBaseChange Q.zero Q.infty L.cover₁.coverZ m.mapZ.isBaseChange _ _

/-- The change of base of a resolution of the complex of `E ⊗ L`. -/
noncomputable def resX (a : Res L.dX) : Res L'.dX :=
  haveI := Q.free
  haveI := L.cover₀.coverX.projective
  a.baseChange (j₀ := m.cochainX) (j₁ := m.mapX.toLin) (cech_cechMap _ _) m.isBaseChange_cochainX
    m.mapX.isBaseChange

/-- The change of base of a resolution of the complex of `L`. -/
noncomputable def resY (a : Res L.dY) : Res L'.dY :=
  haveI := Q.free
  haveI := L.cover₀.coverY.projective
  a.baseChange (j₀ := m.cochainY) (j₁ := m.mapY.toLin) (cech_cechMap _ _) m.isBaseChange_cochainY
    m.mapY.isBaseChange

/-- The change of base of a resolution of the complex of `det E ⊗ L`. -/
noncomputable def resZ (a : Res L.dZ) : Res L'.dZ :=
  haveI := Q.free
  haveI := L.cover₀.coverZ.projective
  a.baseChange (j₀ := m.cochainZ) (j₁ := m.mapZ.toLin) (cech_cechMap _ _) m.isBaseChange_cochainZ
    m.mapZ.isBaseChange

end Twisted.Hom

/-- Maps of twists commute with changes of base. -/
structure Map.Comm {g : Bundle.Hom h E E'} {L L₂ : Twisted E} {L' L₂' : Twisted E'}
    (m : Twisted.Hom g L L') (m₂ : Twisted.Hom g L₂ L₂') (f : Map L L₂) (f' : Map L' L₂') : Prop where
  Y : ∀ x, m₂.mapY.toLin (f.σ.Y x) = f'.σ.Y (m.mapY.toLin x)
  X : ∀ x, m₂.mapX.toLin (f.σ.X x) = f'.σ.X (m.mapX.toLin x)
  Z : ∀ x, m₂.mapZ.toLin (f.σ.Z x) = f'.σ.Z (m.mapZ.toLin x)

theorem Map.Comm.good₀ {g : Bundle.Hom h E E'} {L L₂ : Twisted E} {L' L₂' : Twisted E'}
    {m : Twisted.Hom g L L'} {m₂ : Twisted.Hom g L₂ L₂'} {f : Map L L₂} {f' : Map L' L₂'}
    (hc : Map.Comm m m₂ f f') (hf : f.Good₀) : f'.Good₀ := by
  intro y hy
  have hy' := m₂.zero.mem_span y hy
  clear hy
  induction hy' using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨x, hx, rfl⟩ := hy
    obtain ⟨w, hw, z, hz, rfl⟩ := hf x hx
    exact ⟨_, m.zero.mapsTo w hw, _, m₂.zero.mapsTo z hz, by
      rw [map_add, hc.Y, m₂.mapY.map_smul, h.map_t]⟩
  | zero => exact ⟨0, zero_mem _, 0, zero_mem _, by simp⟩
  | add a b _ _ ha hb =>
    obtain ⟨w, hw, z, hz, rfl⟩ := ha
    obtain ⟨w', hw', z', hz', rfl⟩ := hb
    exact ⟨w + w', add_mem hw hw', z + z', add_mem hz hz', by rw [map_add, smul_add]; abel⟩
  | smul c a _ ha =>
    obtain ⟨w, hw, z, hz, rfl⟩ := ha
    exact ⟨c • w, (L'.Y₀.restrictScalars S).smul_mem c hw, c • z,
      (L₂'.Y₀.restrictScalars S).smul_mem c hz,
      by rw [smul_add, LinearMap.map_smul_of_tower, smul_comm]⟩

theorem Map.Comm.good₁ {g : Bundle.Hom h E E'} {L L₂ : Twisted E} {L' L₂' : Twisted E'}
    {m : Twisted.Hom g L L'} {m₂ : Twisted.Hom g L₂ L₂'} {f : Map L L₂} {f' : Map L' L₂'}
    (hc : Map.Comm m m₂ f f') (hf : f.Good₁) : f'.Good₁ := by
  intro y hy
  have hy' := m₂.infty.mem_span y hy
  clear hy
  induction hy' using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨x, hx, rfl⟩ := hy
    obtain ⟨w, hw, z, hz, rfl⟩ := hf x hx
    exact ⟨_, m.infty.mapsTo w hw, _, m₂.infty.mapsTo z hz, by
      rw [map_add, hc.Y, m₂.mapY.map_smul, h.map_t_inv]⟩
  | zero => exact ⟨0, zero_mem _, 0, zero_mem _, by simp⟩
  | add a b _ _ ha hb =>
    obtain ⟨w, hw, z, hz, rfl⟩ := ha
    obtain ⟨w', hw', z', hz', rfl⟩ := hb
    exact ⟨w + w', add_mem hw hw', z + z', add_mem hz hz', by rw [map_add, smul_add]; abel⟩
  | smul c a _ ha =>
    obtain ⟨w, hw, z, hz, rfl⟩ := ha
    exact ⟨c • w, (L'.Y₁.restrictScalars S).smul_mem c hw, c • z,
      (L₂'.Y₁.restrictScalars S).smul_mem c hz,
      by rw [smul_add, LinearMap.map_smul_of_tower, smul_comm]⟩

end DetCohomology.Weil
