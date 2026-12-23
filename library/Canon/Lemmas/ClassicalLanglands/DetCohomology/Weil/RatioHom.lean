import Canon.Lemmas.ClassicalLanglands.DetCohomology.Weil.FrameHom

/-!
# Change of base of the ratio

Over an algebra, the image of the ratio of a map of twists in a frame of its cokernels is the ratio
of the changed map in the changed resolutions and frame.

## Main statements

* `DetCohomology.Weil.Map.Comm.algebraMap_frameRatio₀`,
  `DetCohomology.Weil.Map.Comm.algebraMap_frameRatio₁`.
-/

open Module

universe u

namespace DetCohomology.Weil

open CokernelFrame (cokernel)

variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
  {P P' : Type u} [CommRing P] [Algebra R P] [CommRing P'] [Algebra S P'] [Algebra R P']
  [IsScalarTower R S P'] {r : ℕ} {Q : Charts R P} {Q' : Charts S P'} {h : Q.Hom S Q'}
  {E : Bundle Q r} {E' : Bundle Q' r} {g : Bundle.Hom h E E'}
  {L L₂ : Twisted E} {L' L₂' : Twisted E'} {m : Twisted.Hom g L L'} {m₂ : Twisted.Hom g L₂ L₂'}
  {f : Map L L₂} {f' : Map L' L₂'}

/-- The change of base of the six resolutions. -/
noncomputable abbrev Resolutions.baseChange (m : Twisted.Hom g L L') (m₂ : Twisted.Hom g L₂ L₂')
    (A : Resolutions L.dX L₂.dX L.dY L₂.dY L.dZ L₂.dZ) :
    Resolutions L'.dX L₂'.dX L'.dY L₂'.dY L'.dZ L₂'.dZ :=
  ⟨m.resX A.aE, m₂.resX A.bE, m.resY A.aL, m₂.resY A.bL, m.resZ A.aK, m₂.resZ A.bK⟩

section Cech

variable {φ : P →ₐ[R] P'} {M N : Obj P} {M' N' : Obj P'} {σ : M.carrier →ₗ[P] N.carrier}
  {σ' : M'.carrier →ₗ[P'] N'.carrier} (jM : BaseMap S φ M M') (jN : BaseMap S φ N N')
  (hc : ∀ x, jN.toLin (σ x) = σ' (jM.toLin x))
  {A₀ A₁ : Subalgebra R P} {A₀' A₁' : Subalgebra S P'}
  {U₀ : Submodule A₀ M.carrier} {U₁ : Submodule A₁ M.carrier}
  {V₀ : Submodule A₀ N.carrier} {V₁ : Submodule A₁ N.carrier}
  {U₀' : Submodule A₀' M'.carrier} {U₁' : Submodule A₁' M'.carrier}
  {V₀' : Submodule A₀' N'.carrier} {V₁' : Submodule A₁' N'.carrier}
  (sU₀ : Spans S jM.toLin (U₀ : Set M.carrier) (U₀' : Set M'.carrier))
  (sU₁ : Spans S jM.toLin (U₁ : Set M.carrier) (U₁' : Set M'.carrier))
  (sV₀ : Spans S jN.toLin (V₀ : Set N.carrier) (V₀' : Set N'.carrier))
  (sV₁ : Spans S jN.toLin (V₁ : Set N.carrier) (V₁' : Set N'.carrier))
  {h₀ : ∀ x ∈ U₀.restrictScalars R, σ.restrictScalars R x ∈ V₀.restrictScalars R}
  {h₁ : ∀ x ∈ U₁.restrictScalars R, σ.restrictScalars R x ∈ V₁.restrictScalars R}
  {hσ : Function.Injective (σ.restrictScalars R)}
  {hgen : LinearMap.range (σ.restrictScalars R) ⊔ V₀.restrictScalars R ⊔ V₁.restrictScalars R = ⊤}
  {h₀' : ∀ x ∈ U₀'.restrictScalars S, σ'.restrictScalars S x ∈ V₀'.restrictScalars S}
  {h₁' : ∀ x ∈ U₁'.restrictScalars S, σ'.restrictScalars S x ∈ V₁'.restrictScalars S}
  {hσ' : Function.Injective (σ'.restrictScalars S)}
  {hgen' : LinearMap.range (σ'.restrictScalars S) ⊔ V₀'.restrictScalars S ⊔
    V₁'.restrictScalars S = ⊤}

/-- The scalar of a twist, in classes on the second chart, commutes with base change. -/
theorem twistScalar_baseChange_snd [Module.Projective R M.carrier] [Module.Projective R N.carrier]
    (bM : IsBaseChange S (cechMap (M₀ := U₀.restrictScalars R) (M₁ := U₁.restrictScalars R)
      (M₀' := U₀'.restrictScalars S) (M₁' := U₁'.restrictScalars S) sU₀ sU₁))
    (bN : IsBaseChange S (cechMap (M₀ := V₀.restrictScalars R) (M₁ := V₁.restrictScalars R)
      (M₀' := V₀'.restrictScalars S) (M₁' := V₁'.restrictScalars S) sV₀ sV₁))
    (hs : LinearMap.range (σ.restrictScalars R) ⊔ V₀.restrictScalars R = ⊤)
    (hk : ∀ y, σ.restrictScalars R y ∈ V₀.restrictScalars R → y ∈ U₀.restrictScalars R)
    (hs' : LinearMap.range (σ'.restrictScalars S) ⊔ V₀'.restrictScalars S = ⊤)
    (hk' : ∀ y, σ'.restrictScalars S y ∈ V₀'.restrictScalars S → y ∈ U₀'.restrictScalars S)
    {n : ℕ} (β : Basis (Fin n) R (cokernel σ U₁ V₁))
    (β' : Basis (Fin n) S (cokernel σ' U₁' V₁'))
    (hβ : ∀ k, β' k = mapCokernel hc sU₁ sV₁ (β k))
    (a : Res (cech (U₀.restrictScalars R) (U₁.restrictScalars R)))
    (b : Res (cech (V₀.restrictScalars R) (V₁.restrictScalars R))) :
    ((classesSnd (h₀ := h₀') (h₁ := h₁') (hσ := hσ') (hgen := hgen') hs' hk').map
        (cokernelEquiv σ' U₁' V₁')).twistScalar
        (a.baseChange (cech_cechMap _ _) bM jM.isBaseChange)
        (b.baseChange (cech_cechMap _ _) bN jN.isBaseChange) β' =
      algebraMap R S (((classesSnd (h₀ := h₀) (h₁ := h₁) (hσ := hσ) (hgen := hgen) hs hk).map
        (cokernelEquiv σ U₁ V₁)).twistScalar a b β) :=
  Inclusion.Classes.twistScalar_baseChange _ _ (cech_cechMap _ _) bM jM.isBaseChange
    (cech_cechMap _ _) bN jN.isBaseChange
    (fun _ ↦ Prod.ext (Subtype.ext (hc _).symm) (Subtype.ext (hc _).symm))
    (fun x ↦ (hc x).symm) (fun _ _ ↦ rfl) β β' hβ a b

/-- The scalar of a twist, in classes on the first chart, commutes with base change. -/
theorem twistScalar_baseChange_fst [Module.Projective R M.carrier] [Module.Projective R N.carrier]
    (bM : IsBaseChange S (cechMap (M₀ := U₀.restrictScalars R) (M₁ := U₁.restrictScalars R)
      (M₀' := U₀'.restrictScalars S) (M₁' := U₁'.restrictScalars S) sU₀ sU₁))
    (bN : IsBaseChange S (cechMap (M₀ := V₀.restrictScalars R) (M₁ := V₁.restrictScalars R)
      (M₀' := V₀'.restrictScalars S) (M₁' := V₁'.restrictScalars S) sV₀ sV₁))
    (hs : LinearMap.range (σ.restrictScalars R) ⊔ V₁.restrictScalars R = ⊤)
    (hk : ∀ y, σ.restrictScalars R y ∈ V₁.restrictScalars R → y ∈ U₁.restrictScalars R)
    (hs' : LinearMap.range (σ'.restrictScalars S) ⊔ V₁'.restrictScalars S = ⊤)
    (hk' : ∀ y, σ'.restrictScalars S y ∈ V₁'.restrictScalars S → y ∈ U₁'.restrictScalars S)
    {n : ℕ} (β : Basis (Fin n) R (cokernel σ U₀ V₀))
    (β' : Basis (Fin n) S (cokernel σ' U₀' V₀'))
    (hβ : ∀ k, β' k = mapCokernel hc sU₀ sV₀ (β k))
    (a : Res (cech (U₀.restrictScalars R) (U₁.restrictScalars R)))
    (b : Res (cech (V₀.restrictScalars R) (V₁.restrictScalars R))) :
    ((classesFst (h₀ := h₀') (h₁ := h₁') (hσ := hσ') (hgen := hgen') hs' hk').map
        (cokernelEquiv σ' U₀' V₀')).twistScalar
        (a.baseChange (cech_cechMap _ _) bM jM.isBaseChange)
        (b.baseChange (cech_cechMap _ _) bN jN.isBaseChange) β' =
      algebraMap R S (((classesFst (h₀ := h₀) (h₁ := h₁) (hσ := hσ) (hgen := hgen) hs hk).map
        (cokernelEquiv σ U₀ V₀)).twistScalar a b β) :=
  Inclusion.Classes.twistScalar_baseChange _ _ (cech_cechMap _ _) bM jM.isBaseChange
    (cech_cechMap _ _) bN jN.isBaseChange
    (fun _ ↦ Prod.ext (Subtype.ext (hc _).symm) (Subtype.ext (hc _).symm))
    (fun x ↦ (hc x).symm)
    (fun _ _ ↦ by
      simp only [Inclusion.Classes.map, classesFst, LinearMap.comp_apply, LinearMap.neg_apply,
        LinearEquiv.coe_coe, map_neg, Submodule.coe_subtype, LinearMap.fst_apply,
        Submodule.mkQ_apply]
      rfl) β β' hβ a b

end Cech

namespace Map.Comm

variable (hc : Map.Comm m m₂ f f')

include hc in
theorem chartHom₁ : ChartHom f.σ f'.σ E.E₁ L.Y₁ L₂.Y₁ E'.E₁ L'.Y₁ L₂'.Y₁ g.mapE m.mapY m₂.mapY :=
  ⟨hc.Y, f.mapsTo₁, h.infty, g.infty, m.infty, m₂.infty⟩

include hc in
theorem chartHom₀ : ChartHom f.σ f'.σ E.E₀ L.Y₀ L₂.Y₀ E'.E₀ L'.Y₀ L₂'.Y₀ g.mapE m.mapY m₂.mapY :=
  ⟨hc.Y, f.mapsTo₀, h.zero, g.zero, m.zero, m₂.zero⟩

variable (A : Resolutions L.dX L₂.dX L.dY L₂.dY L.dZ L₂.dZ) {d : ℕ}

theorem algebraMap_twistScalarX₀
    (hf : f.Good₀) (hf' : f'.Good₀)
    (F : CokernelFrame f.σ E.E₁ L.Y₁ L₂.Y₁)
    (b : Basis (Fin d) R (Q.infty.ring ⧸ f.σ.ideal L.Y₁ L₂.Y₁))
    (b' : Basis (Fin d) S (Q'.infty.ring ⧸ f'.σ.ideal L'.Y₁ L₂'.Y₁))
    (hb : ∀ i, b' i = hc.chartHom₁.mapQuot (b i)) :
    (f'.clsX₀ hf').twistScalar (m.resX A.aE) (m₂.resX A.bE)
      (frameBasis b' ((hc.chartHom₁.mapFrame F).frames L₂'.cover₁).E) =
      algebraMap R S ((f.clsX₀ hf).twistScalar A.aE A.bE
        (frameBasis b (F.frames L₂.cover₁).E)) :=
  haveI := Q.free
  haveI := L.cover₀.coverX.projective
  haveI := L₂.cover₀.coverX.projective
  twistScalar_baseChange_snd m.mapX m₂.mapX hc.X m.spanX₀ m.spanX₁ m₂.spanX₀ m₂.spanX₁
    m.isBaseChange_cochainX m₂.isBaseChange_cochainX
    _ _ _ _
    (frameBasis b (F.frames L₂.cover₁).E)
    (frameBasis b' ((hc.chartHom₁.mapFrame F).frames L₂'.cover₁).E)
    (map_frameBasis b b' hc.chartHom₁.mapQuot hb (map_zero _) _ _ _
      (hc.chartHom₁.mapX_frame F hc.X m.spanX₁ m₂.spanX₁ m₂.map_β)) A.aE A.bE

theorem algebraMap_twistScalarY₀
    (hf : f.Good₀) (hf' : f'.Good₀)
    (F : CokernelFrame f.σ E.E₁ L.Y₁ L₂.Y₁)
    (b : Basis (Fin d) R (Q.infty.ring ⧸ f.σ.ideal L.Y₁ L₂.Y₁))
    (b' : Basis (Fin d) S (Q'.infty.ring ⧸ f'.σ.ideal L'.Y₁ L₂'.Y₁))
    (hb : ∀ i, b' i = hc.chartHom₁.mapQuot (b i)) :
    (f'.clsY₀ hf').twistScalar (m.resY A.aL) (m₂.resY A.bL)
      (frameBasis b' ((hc.chartHom₁.mapFrame F).frames L₂'.cover₁).L) =
      algebraMap R S ((f.clsY₀ hf).twistScalar A.aL A.bL
        (frameBasis b (F.frames L₂.cover₁).L)) :=
  haveI := Q.free
  haveI := L.cover₀.coverY.projective
  haveI := L₂.cover₀.coverY.projective
  twistScalar_baseChange_snd m.mapY m₂.mapY hc.Y m.zero m.infty m₂.zero m₂.infty
    m.isBaseChange_cochainY m₂.isBaseChange_cochainY
    _ _ _ _
    (frameBasis b (F.frames L₂.cover₁).L)
    (frameBasis b' ((hc.chartHom₁.mapFrame F).frames L₂'.cover₁).L)
    (map_frameBasis b b' hc.chartHom₁.mapQuot hb (map_zero _) _ _ _
      (hc.chartHom₁.mapY_frame F)) A.aL A.bL

theorem algebraMap_twistScalarZ₀
    (hf : f.Good₀) (hf' : f'.Good₀)
    (F : CokernelFrame f.σ E.E₁ L.Y₁ L₂.Y₁)
    (b : Basis (Fin d) R (Q.infty.ring ⧸ f.σ.ideal L.Y₁ L₂.Y₁))
    (b' : Basis (Fin d) S (Q'.infty.ring ⧸ f'.σ.ideal L'.Y₁ L₂'.Y₁))
    (hb : ∀ i, b' i = hc.chartHom₁.mapQuot (b i)) :
    (f'.clsZ₀ hf').twistScalar (m.resZ A.aK) (m₂.resZ A.bK)
      (frameBasis b' ((hc.chartHom₁.mapFrame F).frames L₂'.cover₁).K) =
      algebraMap R S ((f.clsZ₀ hf).twistScalar A.aK A.bK
        (frameBasis b (F.frames L₂.cover₁).K)) :=
  haveI := Q.free
  haveI := L.cover₀.coverZ.projective
  haveI := L₂.cover₀.coverZ.projective
  twistScalar_baseChange_snd m.mapZ m₂.mapZ hc.Z m.spanZ₀ m.spanZ₁ m₂.spanZ₀ m₂.spanZ₁
    m.isBaseChange_cochainZ m₂.isBaseChange_cochainZ
    _ _ _ _
    (frameBasis b (F.frames L₂.cover₁).K)
    (frameBasis b' ((hc.chartHom₁.mapFrame F).frames L₂'.cover₁).K)
    (map_frameBasis b b' hc.chartHom₁.mapQuot hb (map_zero _) _ _ _
      (hc.chartHom₁.mapZ_frame F hc.Z m.spanZ₁ m₂.spanZ₁ m₂.map_γ g.map_α)) A.aK A.bK

/-- The ratio of a map bijective along the zeros commutes with base change. -/
theorem algebraMap_frameRatio₀ (hf : f.Good₀) (hf' : f'.Good₀)
    (F : CokernelFrame f.σ E.E₁ L.Y₁ L₂.Y₁)
    (b : Basis (Fin d) R (Q.infty.ring ⧸ f.σ.ideal L.Y₁ L₂.Y₁))
    (b' : Basis (Fin d) S (Q'.infty.ring ⧸ f'.σ.ideal L'.Y₁ L₂'.Y₁))
    (hb : ∀ i, b' i = hc.chartHom₁.mapQuot (b i)) :
    algebraMap R S
        (frameRatio (f.clsX₀ hf) (f.clsY₀ hf) (f.clsZ₀ hf) L₂.cover₁ A F b) =
      frameRatio (f'.clsX₀ hf') (f'.clsY₀ hf') (f'.clsZ₀ hf') L₂'.cover₁ (A.baseChange m m₂)
        (hc.chartHom₁.mapFrame F) b' := by
  refine eq_ratio _ _ _ _ _ _ ?_
  erw [hc.algebraMap_twistScalarX₀ A hf hf' F b b' hb,
    hc.algebraMap_twistScalarY₀ A hf hf' F b b' hb,
    hc.algebraMap_twistScalarZ₀ A hf hf' F b b' hb]
  rw [← map_mul, ← map_pow, ← map_mul, ← map_mul]
  exact congrArg _ (ratio_mul _ _ _ _ _ _).symm

theorem algebraMap_twistScalarX₁
    (hf : f.Good₁) (hf' : f'.Good₁)
    (F : CokernelFrame f.σ E.E₀ L.Y₀ L₂.Y₀)
    (b : Basis (Fin d) R (Q.zero.ring ⧸ f.σ.ideal L.Y₀ L₂.Y₀))
    (b' : Basis (Fin d) S (Q'.zero.ring ⧸ f'.σ.ideal L'.Y₀ L₂'.Y₀))
    (hb : ∀ i, b' i = hc.chartHom₀.mapQuot (b i)) :
    (f'.clsX₁ hf').twistScalar (m.resX A.aE) (m₂.resX A.bE)
      (frameBasis b' ((hc.chartHom₀.mapFrame F).frames L₂'.cover₀).E) =
      algebraMap R S ((f.clsX₁ hf).twistScalar A.aE A.bE
        (frameBasis b (F.frames L₂.cover₀).E)) :=
  haveI := Q.free
  haveI := L.cover₀.coverX.projective
  haveI := L₂.cover₀.coverX.projective
  twistScalar_baseChange_fst m.mapX m₂.mapX hc.X m.spanX₀ m.spanX₁ m₂.spanX₀ m₂.spanX₁
    m.isBaseChange_cochainX m₂.isBaseChange_cochainX
    _ _ _ _
    (frameBasis b (F.frames L₂.cover₀).E)
    (frameBasis b' ((hc.chartHom₀.mapFrame F).frames L₂'.cover₀).E)
    (map_frameBasis b b' hc.chartHom₀.mapQuot hb (map_zero _) _ _ _
      (hc.chartHom₀.mapX_frame F hc.X m.spanX₀ m₂.spanX₀ m₂.map_β)) A.aE A.bE

theorem algebraMap_twistScalarY₁
    (hf : f.Good₁) (hf' : f'.Good₁)
    (F : CokernelFrame f.σ E.E₀ L.Y₀ L₂.Y₀)
    (b : Basis (Fin d) R (Q.zero.ring ⧸ f.σ.ideal L.Y₀ L₂.Y₀))
    (b' : Basis (Fin d) S (Q'.zero.ring ⧸ f'.σ.ideal L'.Y₀ L₂'.Y₀))
    (hb : ∀ i, b' i = hc.chartHom₀.mapQuot (b i)) :
    (f'.clsY₁ hf').twistScalar (m.resY A.aL) (m₂.resY A.bL)
      (frameBasis b' ((hc.chartHom₀.mapFrame F).frames L₂'.cover₀).L) =
      algebraMap R S ((f.clsY₁ hf).twistScalar A.aL A.bL
        (frameBasis b (F.frames L₂.cover₀).L)) :=
  haveI := Q.free
  haveI := L.cover₀.coverY.projective
  haveI := L₂.cover₀.coverY.projective
  twistScalar_baseChange_fst m.mapY m₂.mapY hc.Y m.zero m.infty m₂.zero m₂.infty
    m.isBaseChange_cochainY m₂.isBaseChange_cochainY
    _ _ _ _
    (frameBasis b (F.frames L₂.cover₀).L)
    (frameBasis b' ((hc.chartHom₀.mapFrame F).frames L₂'.cover₀).L)
    (map_frameBasis b b' hc.chartHom₀.mapQuot hb (map_zero _) _ _ _
      (hc.chartHom₀.mapY_frame F)) A.aL A.bL

theorem algebraMap_twistScalarZ₁
    (hf : f.Good₁) (hf' : f'.Good₁)
    (F : CokernelFrame f.σ E.E₀ L.Y₀ L₂.Y₀)
    (b : Basis (Fin d) R (Q.zero.ring ⧸ f.σ.ideal L.Y₀ L₂.Y₀))
    (b' : Basis (Fin d) S (Q'.zero.ring ⧸ f'.σ.ideal L'.Y₀ L₂'.Y₀))
    (hb : ∀ i, b' i = hc.chartHom₀.mapQuot (b i)) :
    (f'.clsZ₁ hf').twistScalar (m.resZ A.aK) (m₂.resZ A.bK)
      (frameBasis b' ((hc.chartHom₀.mapFrame F).frames L₂'.cover₀).K) =
      algebraMap R S ((f.clsZ₁ hf).twistScalar A.aK A.bK
        (frameBasis b (F.frames L₂.cover₀).K)) :=
  haveI := Q.free
  haveI := L.cover₀.coverZ.projective
  haveI := L₂.cover₀.coverZ.projective
  twistScalar_baseChange_fst m.mapZ m₂.mapZ hc.Z m.spanZ₀ m.spanZ₁ m₂.spanZ₀ m₂.spanZ₁
    m.isBaseChange_cochainZ m₂.isBaseChange_cochainZ
    _ _ _ _
    (frameBasis b (F.frames L₂.cover₀).K)
    (frameBasis b' ((hc.chartHom₀.mapFrame F).frames L₂'.cover₀).K)
    (map_frameBasis b b' hc.chartHom₀.mapQuot hb (map_zero _) _ _ _
      (hc.chartHom₀.mapZ_frame F hc.Z m.spanZ₀ m₂.spanZ₀ m₂.map_γ g.map_α)) A.aK A.bK

/-- The ratio of a map bijective along the poles commutes with base change. -/
theorem algebraMap_frameRatio₁ (hf : f.Good₁) (hf' : f'.Good₁)
    (F : CokernelFrame f.σ E.E₀ L.Y₀ L₂.Y₀)
    (b : Basis (Fin d) R (Q.zero.ring ⧸ f.σ.ideal L.Y₀ L₂.Y₀))
    (b' : Basis (Fin d) S (Q'.zero.ring ⧸ f'.σ.ideal L'.Y₀ L₂'.Y₀))
    (hb : ∀ i, b' i = hc.chartHom₀.mapQuot (b i)) :
    algebraMap R S
        (frameRatio (f.clsX₁ hf) (f.clsY₁ hf) (f.clsZ₁ hf) L₂.cover₀ A F b) =
      frameRatio (f'.clsX₁ hf') (f'.clsY₁ hf') (f'.clsZ₁ hf') L₂'.cover₀ (A.baseChange m m₂)
        (hc.chartHom₀.mapFrame F) b' := by
  refine eq_ratio _ _ _ _ _ _ ?_
  erw [hc.algebraMap_twistScalarX₁ A hf hf' F b b' hb,
    hc.algebraMap_twistScalarY₁ A hf hf' F b b' hb,
    hc.algebraMap_twistScalarZ₁ A hf hf' F b b' hb]
  rw [← map_mul, ← map_pow, ← map_mul, ← map_mul]
  exact congrArg _ (ratio_mul _ _ _ _ _ _).symm

end Map.Comm

end DetCohomology.Weil
