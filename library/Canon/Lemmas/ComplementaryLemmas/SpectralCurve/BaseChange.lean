import Canon.Lemmas.ComplementaryLemmas.SpectralCurve.Sections

/-!
# Base change of spectral curves

For `f : T ⟶ Y` and sections `a₁, …, aᵣ` of the powers of a line bundle `D` on `Y`, the spectral
curve of their pullbacks is the pullback of the spectral curve.

On charts with generators `e` of `f^* D` and `e'` of `D`, the point `t e` of the total space goes to
the point `t h e'`, where `e = h f^* e'`. These maps are glued.

## Main definitions

* `ComplementaryLemmas.SpectralCurve.pullbackCoeff`: the pullbacks of the sections.
* `ComplementaryLemmas.SpectralCurve.baseChange`: the map of the two curves.

## Main results

* `ComplementaryLemmas.SpectralCurve.isPullback_baseChange`: the square of the two curves is a pullback.
-/

noncomputable section

universe u

open CategoryTheory Limits Polynomial AlgebraicGeometry Scheme.Modules TopologicalSpace

namespace ComplementaryLemmas.SpectralCurve

variable {T Y : Scheme.{u}} (f : T ⟶ Y) {D : Y.Modules} {r : ℕ}
  (a : ∀ i : Fin r, Γ(tensorPower D (i + 1), ⊤))

/-- The pullbacks of the coefficients of the equation of a spectral curve. -/
def pullbackCoeff (i : Fin r) :
    Γ(tensorPower ((Scheme.Modules.pullback f).obj D) (i + 1), ⊤) :=
  (tensorPowerPullback f D (i + 1)).app ⊤
    (pullbackSectionHom f _ (show ⊤ ≤ f ⁻¹ᵁ ⊤ from f.preimage_top.ge) (a i))

variable {f} (hD : D.IsInvertible) {b b' : Chart ((Scheme.Modules.pullback f).obj D)}
  {c c' : Chart D}

namespace Chart

include hD in
/-- The pullback of the generator on a chart is a generator on every open that maps to it. -/
theorem isGenerator_pullback (h : b.opens ≤ f ⁻¹ᵁ c.opens) :
    IsGenerator ((Scheme.Modules.pullback f).obj D) (pullbackSectionHom f D h c.gen) :=
  c.isGenerator.pullbackSection_of_le f hD.isQuasicoherent h

/-- The function `h` with `e = h f^* e'` for the generators on a chart and on a chart it maps to. -/
def ratioOver (h : b.opens ≤ f ⁻¹ᵁ c.opens) : Γ(T, b.opens) :=
  coord (isGenerator_pullback hD h) b.gen

/-- The defining property of `ratioOver`. -/
theorem ratioOver_smul (h : b.opens ≤ f ⁻¹ᵁ c.opens) :
    ratioOver hD h • pullbackSectionHom f D h c.gen = b.gen :=
  coord_smul _ _

/-- The ratio of two generators is a unit. -/
theorem isUnit_ratioOver (h : b.opens ≤ f ⁻¹ᵁ c.opens) : IsUnit (ratioOver hD h) := by
  refine IsUnit.of_mul_eq_one (coord b.isGenerator (pullbackSectionHom f D h c.gen)) ?_
  refine (b.isGenerator b.opens le_rfl).1 ?_
  simp only [res_self]
  rw [mul_smul, coord_smul, ratioOver_smul, one_smul]

/-- The coefficients `αᵢ` of the equation on a chart pull back to `h ^ i` times those of the
pullbacks. -/
theorem coeff_pullback (h : b.opens ≤ f ⁻¹ᵁ c.opens) (i : Fin r) :
    f.appLE c.opens b.opens h (c.coeff a i) =
      ratioOver hD h ^ (i.1 + 1) * b.coeff (pullbackCoeff f a) i := by
  have h1 : f.appLE c.opens b.opens h (c.coeff a i) •
      powSection (pullbackSectionHom f D h c.gen) (i.1 + 1) =
        (tensorPower ((Scheme.Modules.pullback f).obj D) (i + 1)).res le_top
          (pullbackCoeff f a i) := by
    have h2 := congrArg (fun s => (tensorPowerPullback f D (i + 1)).app b.opens
      (pullbackSectionHom f (tensorPower D (i + 1)) h s))
        (coord_smul (c.isGenerator.powSection (i + 1)) ((tensorPower D (i + 1)).res le_top (a i)))
    dsimp only at h2
    rw [pullbackSection_smul, Hom.app_smul, tensorPowerPullback_app_powSection,
      pullbackSection_res] at h2
    refine h2.trans ?_
    rw [pullbackCoeff, res_app, res_pullbackSection]
  have h3 : b.coeff (pullbackCoeff f a) i • powSection b.gen (i.1 + 1) =
      (tensorPower ((Scheme.Modules.pullback f).obj D) (i + 1)).res le_top (pullbackCoeff f a i) :=
    coord_smul _ _
  refine ((isGenerator_pullback hD h).powSection (i.1 + 1) b.opens le_rfl).1 ?_
  simp only [res_self]
  rw [mul_comm, mul_smul, ← powSection_smul, ratioOver_smul]
  exact h1.trans h3.symm

/-- The equation on a chart pulls back to that of the pullbacks with roots scaled by `h`. -/
theorem equation_pullback (h : b.opens ≤ f ⁻¹ᵁ c.opens) :
    (c.equation a).map (f.appLE c.opens b.opens h).hom =
      (b.equation (pullbackCoeff f a)).scaleRoots (ratioOver hD h) := by
  rw [equation, equation, map_eval_map, map_eval_scaleRoots]
  exact congrArg (fun α => (spectralPolynomial r _).map (MvPolynomial.eval α))
    (funext fun i => coeff_pullback a hD h i)

/-- The map of the curves over a chart and over a chart it maps to. -/
def mapOver (h : b.opens ≤ f ⁻¹ᵁ c.opens) : b.curve (pullbackCoeff f a) ⟶ c.curve a :=
  Spec.map (CommRingCat.ofHom (rootHom _ (equation_pullback a hD h)))

/-- Over charts the curve of the pullbacks is the pullback of the curve. -/
theorem isPullback_mapOver (h : b.opens ≤ f ⁻¹ᵁ c.opens) :
    IsPullback (mapOver a hD h) (b.proj _) (c.proj a) (Spec.map (f.appLE c.opens b.opens h)) :=
  (isPullback_SpecMap_of_isPushout _ _ _ _
    (isPushout_rootHom _ (equation_pullback a hD h) (isUnit_ratioOver hD h))).flip

/-- The ratios of generators on smaller and larger charts agree. -/
theorem ratioOver_res (h : b'.opens ≤ f ⁻¹ᵁ c'.opens) (h₀ : b.opens ≤ f ⁻¹ᵁ c.opens)
    (hb : b ≤ b') (hc : c ≤ c') : T.presheaf.map (homOfLE hb).op (ratioOver hD h) * ratio hb =
      f.appLE c.opens b.opens h₀ (ratio hc) * ratioOver hD h₀ := by
  have h1 : b.opens ≤ f ⁻¹ᵁ c'.opens := (show b.opens ≤ b'.opens from hb).trans h
  refine (isGenerator_pullback hD h1 b.opens le_rfl).1 ?_
  simp only [res_self]
  have h2 := congrArg (((Scheme.Modules.pullback f).obj D).res (show b.opens ≤ b'.opens from hb))
    (ratioOver_smul hD h)
  rw [res_smul, res_pullbackSection] at h2
  have h3 := congrArg (pullbackSectionHom f D h₀) (ratio_smul hc)
  rw [pullbackSection_smul, pullbackSection_res] at h3
  rw [mul_comm, mul_smul, mul_comm, mul_smul]
  refine (congrArg (ratio hb • ·) h2).trans ((ratio_smul hb).trans ?_)
  refine Eq.trans ?_ (congrArg (ratioOver hD h₀ • ·) h3).symm
  exact (ratioOver_smul hD h₀).symm

/-- The maps over smaller and larger charts agree. -/
theorem map_mapOver (h : b'.opens ≤ f ⁻¹ᵁ c'.opens) (h₀ : b.opens ≤ f ⁻¹ᵁ c.opens) (hb : b ≤ b')
    (hc : c ≤ c') :
    b.map (pullbackCoeff f a) hb ≫ mapOver a hD h = mapOver a hD h₀ ≫ c.map a hc := by
  have key : (rootHom _ (equation_map (pullbackCoeff f a) hb)).comp
      (rootHom _ (equation_pullback a hD h)) =
      (rootHom _ (equation_pullback a hD h₀)).comp (rootHom _ (equation_map a hc)) := by
    refine AdjoinRoot.ringHom_ext (RingHom.ext fun x => ?_) ?_
    · have h1 : T.presheaf.map (homOfLE hb).op (f.appLE c'.opens b'.opens h x) =
          f.appLE c.opens b.opens h₀ (Y.presheaf.map (homOfLE hc).op x) := by
        rw [← CommRingCat.comp_apply, ← CommRingCat.comp_apply, f.appLE_map, f.map_appLE]
      refine (congrArg (rootHom _ (equation_map (pullbackCoeff f a) hb))
        (RingHom.congr_fun (rootHom_comp_of _ (equation_pullback a hD h)) x)).trans ?_
      refine (RingHom.congr_fun
        (rootHom_comp_of _ (equation_map (pullbackCoeff f a) hb)) _).trans ?_
      refine (congrArg (AdjoinRoot.of _) h1).trans ?_
      refine (RingHom.congr_fun (rootHom_comp_of _ (equation_pullback a hD h₀)) _).symm.trans ?_
      exact congrArg (rootHom _ (equation_pullback a hD h₀))
        (RingHom.congr_fun (rootHom_comp_of _ (equation_map a hc)) x).symm
    · refine (congrArg (rootHom _ (equation_map (pullbackCoeff f a) hb))
        (rootHom_root _ (equation_pullback a hD h))).trans ?_
      refine Eq.trans ?_ (congrArg (rootHom _ (equation_pullback a hD h₀))
        (rootHom_root _ (equation_map a hc))).symm
      rw [map_mul, map_mul, rootHom_root, rootHom_root, ← mul_assoc, ← mul_assoc]
      refine congrArg (· * AdjoinRoot.root _) ?_
      refine (congrArg (· * _) (RingHom.congr_fun
        (rootHom_comp_of _ (equation_map (pullbackCoeff f a) hb)) _)).trans ?_
      refine Eq.trans ?_ (congrArg (· * _) (RingHom.congr_fun
        (rootHom_comp_of _ (equation_pullback a hD h₀)) _)).symm
      exact (map_mul (AdjoinRoot.of _) _ _).symm.trans ((congrArg (AdjoinRoot.of _)
        (ratioOver_res hD h h₀ hb hc)).trans (map_mul (AdjoinRoot.of _) _ _))
  have h1 := Spec.map_comp (CommRingCat.ofHom (rootHom _ (equation_pullback a hD h)))
    (CommRingCat.ofHom (rootHom _ (equation_map (pullbackCoeff f a) hb)))
  have h2 := Spec.map_comp (CommRingCat.ofHom (rootHom _ (equation_map a hc)))
    (CommRingCat.ofHom (rootHom _ (equation_pullback a hD h₀)))
  exact h1.symm.trans ((congrArg Spec.map (CommRingCat.hom_ext key)).trans h2)

end Chart

/-- The points of the spectral curve over a chart. -/
theorem exists_incl_eq {c : Chart D} {z : (spectralCurve hD a).left}
    (hz : (spectralCurve hD a).hom z ∈ c.opens) : ∃ y, incl a hD c y = z := by
  have h := (gluingData a hD).toBase_preimage_eq_opensRange_ι c
  have hz' : (spectralCurve hD a).hom z ∈ c.isAffineOpen.fromSpec.opensRange :=
    c.isAffineOpen.opensRange_fromSpec.ge hz
  exact h.le hz'

/-- The part of the spectral curve over a chart lies over that chart. -/
theorem hom_incl_mem (c : Chart D) (y : c.curve a) :
    (spectralCurve hD a).hom (incl a hD c y) ∈ c.opens := by
  rw [← Scheme.Hom.comp_apply, (isPullback_incl a hD c).w, Scheme.Hom.comp_apply]
  exact c.isAffineOpen.opensRange_fromSpec.le ⟨_, rfl⟩

instance (c : Chart D) : IsOpenImmersion (incl a hD c) :=
  MorphismProperty.of_isPullback (P := @IsOpenImmersion) (isPullback_incl a hD c).flip inferInstance

include hD in
/-- The part over a smaller chart is open in that over a larger one. -/
theorem isOpenImmersion_map {c c' : Chart D} (h : c ≤ c') : IsOpenImmersion (c.map a h) := by
  have : IsOpenImmersion (c.map a h ≫ incl a hD c') := by
    rw [map_incl]
    infer_instance
  exact IsOpenImmersion.of_comp _ (incl a hD c')

variable (f) in
/-- A chart of the pullback of `D` with a chart of `D` that it maps to. -/
abbrev ChartOver (D : Y.Modules) :=
  {p : Chart ((Scheme.Modules.pullback f).obj D) × Chart D // p.1.opens ≤ f ⁻¹ᵁ p.2.opens}

include hD in
/-- Such pairs of charts exist in every neighbourhood of a point. -/
theorem exists_chartOver {U : T.Opens} {V : Y.Opens} {t : T} (hU : t ∈ U) (hV : f t ∈ V) :
    ∃ p : ChartOver f D, t ∈ p.1.1.opens ∧ p.1.1.opens ≤ U ∧ p.1.2.opens ≤ V := by
  obtain ⟨c, hc, hcV⟩ := exists_chart hD hV
  obtain ⟨b, hb, hbU⟩ := exists_chart (hD.pullback f) (show t ∈ U ⊓ f ⁻¹ᵁ c.opens from ⟨hU, hc⟩)
  exact ⟨⟨(b, c), hbU.trans inf_le_right⟩, hb, hbU.trans inf_le_left, hcV⟩

variable (f) in
/-- The cover of the spectral curve of the pullbacks by its parts over such charts. -/
def coverOver : (spectralCurve (hD.pullback f) (pullbackCoeff f a)).left.OpenCover where
  I₀ := ChartOver f D
  X p := p.1.1.curve (pullbackCoeff f a)
  f p := incl (pullbackCoeff f a) (hD.pullback f) p.1.1
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    refine ⟨fun x => ?_, fun p => inferInstanceAs (IsOpenImmersion (incl _ _ p.1.1))⟩
    obtain ⟨p, hp, -, -⟩ := exists_chartOver (f := f) hD (Opens.mem_top
      ((spectralCurve (hD.pullback f) (pullbackCoeff f a)).hom x)) (Opens.mem_top _)
    exact ⟨p, exists_incl_eq _ _ hp⟩

instance : Preorder (coverOver f a hD).I₀ := inferInstanceAs (Preorder (ChartOver f D))

instance : (coverOver f a hD).LocallyDirected where
  trans {p q} h := p.1.1.map (pullbackCoeff f a) (leOfHom h).1
  trans_id p := Chart.map_self _ _
  trans_comp h h' := Chart.map_trans _ _ _
  w h := map_incl _ _ _
  directed {p q} x := by
    let a' := pullbackCoeff f a
    let i := incl a' (hD.pullback f) p.1.1
    let j := incl a' (hD.pullback f) q.1.1
    let z := (pullback.fst i j ≫ i) x
    have hp : (spectralCurve (hD.pullback f) a').hom z ∈ p.1.1.opens :=
      hom_incl_mem a' (hD.pullback f) p.1.1 (pullback.fst i j x)
    have hq : (spectralCurve (hD.pullback f) a').hom z ∈ q.1.1.opens := by
      have h := hom_incl_mem a' (hD.pullback f) q.1.1 (pullback.snd i j x)
      rwa [show z = (pullback.snd i j ≫ j) x by rw [← pullback.condition]]
    obtain ⟨k, hk, hkU, hkV⟩ := exists_chartOver (f := f) hD
      (U := p.1.1.opens ⊓ q.1.1.opens) (V := p.1.2.opens ⊓ q.1.2.opens) ⟨hp, hq⟩ ⟨p.2 hp, q.2 hq⟩
    obtain ⟨y, hy⟩ := exists_incl_eq a' (hD.pullback f) hk
    refine ⟨k, homOfLE ⟨hkU.trans inf_le_left, hkV.trans inf_le_left⟩,
      homOfLE ⟨hkU.trans inf_le_right, hkV.trans inf_le_right⟩, y, ?_⟩
    have hk1 : k.1.1 ≤ p.1.1 := hkU.trans inf_le_left
    have hk2 : k.1.1 ≤ q.1.1 := hkU.trans inf_le_right
    have hw : k.1.1.map a' hk1 ≫ i = k.1.1.map a' hk2 ≫ j :=
      (map_incl _ _ _).trans (map_incl _ _ _).symm
    refine (pullback.fst i j ≫ i).isOpenEmbedding.injective ?_
    change (pullback.fst i j ≫ i) (pullback.lift (k.1.1.map a' hk1) (k.1.1.map a' hk2) hw y) = z
    rw [← hy, ← Scheme.Hom.comp_apply, pullback.lift_fst_assoc, map_incl]
  property_trans h := isOpenImmersion_map _ (hD.pullback f) _

/-- The maps from the parts over charts to the spectral curve agree. -/
theorem map_mapOver_incl (h : b'.opens ≤ f ⁻¹ᵁ c'.opens) (h₀ : b.opens ≤ f ⁻¹ᵁ c.opens)
    (hb : b ≤ b') (hc : c ≤ c') :
    b.map (pullbackCoeff f a) hb ≫ Chart.mapOver a hD h ≫ incl a hD c' =
      Chart.mapOver a hD h₀ ≫ incl a hD c := by
  rw [← Category.assoc, Chart.map_mapOver a hD h h₀ hb hc, Category.assoc, map_incl]

variable (f) in
/-- The map from the spectral curve of the pullbacks to the spectral curve. -/
def baseChange : (spectralCurve (hD.pullback f) (pullbackCoeff f a)).left ⟶
    (spectralCurve hD a).left :=
  (coverOver f a hD).glueMorphismsOfLocallyDirected
    (fun p => Chart.mapOver a hD p.2 ≫ incl a hD p.1.2)
    fun {p q} h => map_mapOver_incl a hD q.2 p.2 (leOfHom h).1 (leOfHom h).2

/-- Over charts `baseChange` is the map `t e ↦ t h e'`. -/
theorem incl_baseChange (h : b.opens ≤ f ⁻¹ᵁ c.opens) :
    incl (pullbackCoeff f a) (hD.pullback f) b ≫ baseChange f a hD =
      Chart.mapOver a hD h ≫ incl a hD c :=
  Scheme.OpenCover.map_glueMorphismsOfLocallyDirected (coverOver f a hD) _
    (fun {p q} h => map_mapOver_incl a hD q.2 p.2 (leOfHom h).1 (leOfHom h).2) ⟨(b, c), h⟩

variable (f) in
/-- The charts of the pullback of `D` that map to a chart of `D`, as a cover. -/
def baseCoverOver : T.OpenCover where
  I₀ := ChartOver f D
  X p := Spec Γ(T, p.1.1.opens)
  f p := p.1.1.isAffineOpen.fromSpec
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    refine ⟨fun x => ?_, fun _ => inferInstance⟩
    obtain ⟨p, hp, -, -⟩ := exists_chartOver (f := f) hD (Opens.mem_top x) (Opens.mem_top _)
    exact ⟨p, p.1.1.isAffineOpen.opensRange_fromSpec.ge hp⟩

/-- The spectral curve of the pullbacks is the pullback of the spectral curve. -/
theorem isPullback_baseChange :
    IsPullback (spectralCurve (hD.pullback f) (pullbackCoeff f a)).hom (baseChange f a hD) f
      (spectralCurve hD a).hom := by
  refine Scheme.isPullback_of_openCover _ _ _ _ (baseCoverOver f hD) fun p => ?_
  have h1 := ((Chart.isPullback_mapOver a hD p.2).paste_horiz (isPullback_incl a hD p.1.2)).flip
  rw [p.1.2.isAffineOpen.SpecMap_appLE_fromSpec f p.1.1.isAffineOpen p.2] at h1
  have h2 := isPullback_incl (pullbackCoeff f a) (hD.pullback f) p.1.1
  refine h1.of_iso h2.isoPullback (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
  · exact (Category.comp_id _).trans h2.isoPullback_hom_snd.symm
  · refine (Category.comp_id _).trans ((incl_baseChange a hD p.2).symm.trans ?_)
    exact (congrArg (· ≫ baseChange f a hD) h2.isoPullback_hom_fst.symm).trans
      (Category.assoc _ _ _)
  · exact (Category.comp_id _).trans (Category.id_comp _).symm
  · exact (Category.comp_id _).trans (Category.id_comp _).symm

end ComplementaryLemmas.SpectralCurve
