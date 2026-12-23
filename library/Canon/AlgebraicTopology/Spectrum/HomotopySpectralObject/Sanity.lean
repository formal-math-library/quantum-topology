import Canon.AlgebraicTopology.Spectrum.HomotopySpectralObject
import Canon.Lemmas.ComplementaryLemmas.HomotopySpectralObject.BasedSpaces
import Canon.Lemmas.ComplementaryLemmas.HomotopySpectralObject.ThirdGroup

/-!
# Tests for spectral objects of homotopy groups

* The homotopy fibre of an isomorphism has no homotopy, so the spectral object vanishes on the
  arrows that a diagram sends to isomorphisms.
* Every element of every page of the spectral sequence is given by a cube in a homotopy fibre, and
  its differential by the boundary of the cube.
* The spectral object is unique in the degrees that a level reaches.
* A diagram of isomorphisms has the zero spectral object.
* Over the universe `ℝ⁰`, where spectra are based spaces, every diagram has a spectral object. That
  of `∗ ⟶ S³ ⟶ ∗` has a connecting homomorphism that is not its own negative.
-/

noncomputable section

namespace ComplementaryLemmas

universe u v w w'

open CategoryTheory Limits ComposableArrows Module Topology.Homotopy unitInterval ZeroObject

/-- A cube in the homotopy fibre of an isomorphism contracts: each path is shrunk to its start. -/
theorem homotopic_const_of_isIso {X Y : PointedTopCat.{v}} (f : X ⟶ Y) [IsIso f] {k : ℕ}
    (γ : Ω^ (Fin k) (PointedTopCat.homotopyFiber f).right (PointedTopCat.homotopyFiber f).pt) :
    GenLoop.Homotopic GenLoop.const γ := by
  have hfg (y : Y.right) : f.right.hom ((inv f).right.hom y) = y :=
    ConcreteCategory.congr_hom (congrArg CommaMorphism.right (IsIso.inv_hom_id f)) y
  have hgf (x : X.right) : (inv f).right.hom (f.right.hom x) = x :=
    ConcreteCategory.congr_hom (congrArg CommaMorphism.right (IsIso.hom_inv_id f)) x
  let y (t : Fin k → I) : C(I, Y.right) := (γ t).1.2
  have hy : Continuous y := continuous_snd.comp (continuous_subtype_val.comp γ.1.continuous)
  have hy₀ (t : Fin k → I) : y t 0 = Y.pt := (γ t).2.1
  have hy₁ (t : Fin k → I) : y t 1 = f.right.hom (γ t).1.1 := (γ t).2.2
  let z : C(I × (Fin k → I), C(I, Y.right)) := ContinuousMap.curry
    ⟨fun p => y p.1.2 (p.1.1 * p.2), (hy.comp (continuous_snd.comp continuous_fst)).eval
      ((continuous_fst.comp continuous_fst).mul continuous_snd)⟩
  have hz (s : I) (t : Fin k → I) (u : I) : z (s, t) u = y t (s * u) := rfl
  refine ⟨⟨⟨⟨fun p => ⟨((inv f).right.hom (z p 1), z p), ?_, ?_⟩, ?_⟩, ?_, ?_⟩, ?_⟩⟩
  · exact (congrArg (y p.2) (mul_zero p.1)).trans (hy₀ p.2)
  · exact (hfg _).symm
  · exact ((((inv f).right.hom.continuous.comp (z.continuous.eval continuous_const))).prodMk
      z.continuous).subtype_mk _
  · intro t
    refine Subtype.ext (Prod.ext ?_ (ContinuousMap.ext fun u => ?_))
    · exact (congrArg (inv f).right.hom ((congrArg (y t) (zero_mul 1)).trans (hy₀ t))).trans
        (basedMap_pt (inv f))
    · exact (congrArg (y t) (zero_mul u)).trans (hy₀ t)
  · intro t
    refine Subtype.ext (Prod.ext ?_ (ContinuousMap.ext fun u => congrArg (y t) (one_mul u)))
    exact (congrArg (inv f).right.hom ((congrArg (y t) (one_mul 1)).trans (hy₁ t))).trans (hgf _)
  · intro s t ht
    have h : y t = .const I Y.pt := congrArg (fun p => p.1.2) (γ.2 t ht)
    refine Subtype.ext (Prod.ext ?_ (ContinuousMap.ext fun u => congrArg (fun c => c (s * u)) h))
    exact (congrArg (inv f).right.hom (congrArg (fun c => c (s * 1)) h)).trans (basedMap_pt (inv f))

/-- The homotopy fibre of an isomorphism has no homotopy. -/
theorem subsingleton_homotopyFiber {X Y : PointedTopCat.{v}} (f : X ⟶ Y) [IsIso f] (k : ℕ) :
    Subsingleton (HomotopyGroup (Fin k) (PointedTopCat.homotopyFiber f).right
      (PointedTopCat.homotopyFiber f).pt) :=
  ⟨Quotient.ind₂ fun γ γ' => Quotient.sound
    ((homotopic_const_of_isIso f γ).symm.trans (homotopic_const_of_isIso f γ'))⟩

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  {A : CoordinateFree.IndexingSet U} {ι : Type w} [Category.{w'} ι]
  {T : ι ⥤ CoordinateFree.Spectrum.{u, v} A}

/-- The groups of a diagram vanish on the arrows that it sends to isomorphisms. -/
theorem isZero_fibreHomotopy {i j : ι} (f : i ⟶ j) [IsIso (T.map f)] (V : A) (d : ℕ) :
    IsZero ((fibreHomotopy T V d).obj (mk₁ f)) :=
  have : IsIso ((levelSpace V).map (T.map f)) := inferInstance
  have : Subsingleton ((fibreHomotopy T V d).obj (mk₁ f)) :=
    subsingleton_homotopyFiber ((levelSpace V).map (T.map f)) (d + 2)
  ModuleCat.isZero_of_subsingleton _

namespace HomotopySpectralObject

variable (H : HomotopySpectralObject T)

/-- The spectral object vanishes on the arrows that the diagram sends to isomorphisms. -/
theorem isZero_of_isIso {i j : ι} (f : i ⟶ j) [IsIso (T.map f)] (n : ℤ) (V : A) (d : ℕ)
    (hd : (d : ℤ) + 2 = finrank ℝ V.1 - n) : IsZero ((H.obj.H n).obj (mk₁ f)) :=
  (isZero_fibreHomotopy f V d).of_iso ((H.iso n V d hd).app (mk₁ f))

/-- Every element of the groups of a diagram is the class of a cube. -/
theorem exists_fibreClass {i j : ι} (f : i ⟶ j) (V : A) (d : ℕ)
    (x : (fibreHomotopy T V d).obj (mk₁ f)) :
    ∃ γ : Ω^ (Fin (d + 2)) (levelFibre T V f).right (levelFibre T V f).pt, fibreClass γ = x :=
  Quotient.exists_rep (Additive.toMul x)

/-- The connecting homomorphism of the class of a cube is the class of its boundary. -/
theorem δ_fibreClass {i j k : ι} (f : i ⟶ j) (g : j ⟶ k) (n n' : ℤ) (h : n + 1 = n')
    (V : A) (d : ℕ) (hd : (d : ℤ) + 2 = finrank ℝ V.1 - n')
    (hd' : ((d + 1 : ℕ) : ℤ) + 2 = finrank ℝ V.1 - n)
    (γ : Ω^ (Fin (d + 3)) (levelFibre T V g).right (levelFibre T V g).pt) :
    H.obj.δ f g n n' h ((H.iso n V (d + 1) hd').inv.app (mk₁ g) (fibreClass γ)) =
      (H.iso n' V d hd).inv.app (mk₁ f) (fibreClass (fibreBoundary _ _ γ)) := by
  subst h
  rw [← H.δ_class f g n V d (by omega) γ]
  exact (ConcreteCategory.congr_hom (Iso.hom_inv_id_app (H.iso (n + 1) V d hd) (mk₁ f)) _).symm

/-- Two spectral objects of homotopy groups of the same diagram have isomorphic groups in the
degrees that a level reaches. -/
def levelIso (H' : HomotopySpectralObject T) (n : ℤ) (V : A) (d : ℕ)
    (hd : (d : ℤ) + 2 = finrank ℝ V.1 - n) : H.obj.H n ≅ H'.obj.H n :=
  H.iso n V d hd ≪≫ (H'.iso n V d hd).symm

/-- These isomorphisms commute with the connecting homomorphisms. -/
theorem δ_levelIso (H' : HomotopySpectralObject T) {i j k : ι} (f : i ⟶ j) (g : j ⟶ k) (n n' : ℤ)
    (h : n + 1 = n') (V : A) (d : ℕ) (hd : (d : ℤ) + 2 = finrank ℝ V.1 - n')
    (hd' : ((d + 1 : ℕ) : ℤ) + 2 = finrank ℝ V.1 - n) :
    H.obj.δ f g n n' h ≫ (H.levelIso H' n' V d hd).hom.app (mk₁ f) =
      (H.levelIso H' n V (d + 1) hd').hom.app (mk₁ g) ≫ H'.obj.δ f g n n' h := by
  refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
  obtain ⟨γ, hγ⟩ := exists_fibreClass g V (d + 1) ((H.iso n V (d + 1) hd').hom.app (mk₁ g) x)
  have hx : x = (H.iso n V (d + 1) hd').inv.app (mk₁ g) (fibreClass γ) := by
    rw [hγ]
    exact (ConcreteCategory.congr_hom (Iso.hom_inv_id_app (H.iso n V (d + 1) hd') (mk₁ g)) x).symm
  have h₁ : (H.levelIso H' n' V d hd).hom.app (mk₁ f) (H.obj.δ f g n n' h x) =
      (H'.iso n' V d hd).inv.app (mk₁ f) (fibreClass (fibreBoundary _ _ γ)) := by
    rw [hx, H.δ_fibreClass f g n n' h V d hd hd' γ]
    exact congrArg ((H'.iso n' V d hd).inv.app (mk₁ f))
      (ConcreteCategory.congr_hom (Iso.inv_hom_id_app (H.iso n' V d hd) (mk₁ f)) _)
  refine h₁.trans ((H'.δ_fibreClass f g n n' h V d hd hd' γ).symm.trans ?_)
  rw [hγ]
  rfl

/-- A sequence of two maps whose middle object is zero is exact. -/
theorem exact_mk₂_of_isZero {C : Type*} [Category C] [Abelian C] {X Y Z : C} (f : X ⟶ Y)
    (g : Y ⟶ Z) (h : IsZero Y) : (mk₂ f g).Exact :=
  (ShortComplex.exact_of_isZero_X₂ (.mk f g (by rw [h.eq_of_tgt f 0, zero_comp]))
    h).exact_toComposableArrows

/-- **Example.** A diagram of isomorphisms has the zero spectral object. -/
def ofIsIso (hT : ∀ {i j : ι} (f : i ⟶ j), IsIso (T.map f)) : HomotopySpectralObject T where
  obj :=
    { H _ := (Functor.const _).obj 0
      δ' _ _ _ := 0
      exact₁' _ _ _ _ := exact_mk₂_of_isZero _ _ (isZero_zero _)
      exact₂' _ _ := exact_mk₂_of_isZero _ _ (isZero_zero _)
      exact₃' _ _ _ _ := exact_mk₂_of_isZero _ _ (isZero_zero _) }
  iso n V d hd := IsZero.iso ((Functor.isZero_iff _).2 fun _ => isZero_zero _)
    ((Functor.isZero_iff _).2 fun D =>
      let f := D.map' 0 1
      have : IsIso (T.map f) := hT f
      isZero_fibreHomotopy f V d)
  δ_class f _ _ V d _ _ :=
    have : IsIso (T.map f) := hT f
    have : Subsingleton ((fibreHomotopy T V d).obj (mk₁ f)) :=
      ModuleCat.subsingleton_of_isZero (isZero_fibreHomotopy f V d)
    Subsingleton.elim _ _

end HomotopySpectralObject

section BasedSpaces

open BasedSetModel

/-- **Example.** Over the universe `ℝ⁰` every diagram has a spectral object of homotopy groups. -/
def HomotopySpectralObject.ofBasedSpaces {ι : Type w} [Category.{w'} ι]
    (T : ι ⥤ CoordinateFree.Spectrum.{0, 0} univR0) : HomotopySpectralObject T where
  obj := diagramSpectralObject (T ⋙ levelSpace V0)
  iso n V d hd := eqToIso (diagramGroup_eq T n V d hd)
  δ_class f g n V d hd γ := by
    obtain rfl : V = V0 := Subsingleton.elim _ _
    obtain rfl : n = .negSucc (d + 2) := by
      have h : finrank ℝ V0.1 = 0 := finrank_bot ℝ R0
      omega
    rfl

/-- **Example.** In every spectral object of `∗ ⟶ S³ ⟶ ∗` the connecting homomorphism
`H^{-3}(S³ ⟶ ∗) ⟶ H^{-2}(∗ ⟶ S³)` is not its own negative. -/
theorem HomotopySpectralObject.δ_sphereDiagram_ne_neg (H : HomotopySpectralObject sphereDiagram) :
    H.obj.δ (homOfLE (by decide) : (0 : Fin 3) ⟶ 1) (homOfLE (by decide) : (1 : Fin 3) ⟶ 2)
        (-3) (-2) rfl ≠
      -H.obj.δ (homOfLE (by decide) : (0 : Fin 3) ⟶ 1) (homOfLE (by decide) : (1 : Fin 3) ⟶ 2)
        (-3) (-2) rfl := by
  intro h
  have h₀ : finrank ℝ V0.1 = 0 := finrank_bot ℝ R0
  obtain ⟨γ, hγ⟩ := exists_two_nsmul_boundary_ne_zero
  have h₁ := H.δ_fibreClass (homOfLE (by decide) : (0 : Fin 3) ⟶ 1)
    (homOfLE (by decide) : (1 : Fin 3) ⟶ 2) (-3) (-2) rfl V0 0 (by rw [h₀]; rfl) (by rw [h₀]; rfl) γ
  have h₂ := h₁.symm.trans ((ConcreteCategory.congr_hom h _).trans (congrArg Neg.neg h₁))
  let e := (H.iso (-2) V0 0 (by rw [h₀]; rfl)).app
    (mk₁ (homOfLE (by decide) : (0 : Fin 3) ⟶ 1))
  refine hγ (((ModuleCat.mono_iff_injective e.inv).1 inferInstance) ?_)
  rw [two_nsmul, map_add, map_zero]
  exact eq_neg_iff_add_eq_zero.1 h₂

end BasedSpaces

section Page

variable {C : Type*} [Category C] [Abelian C] {ι κ : Type*} [Preorder ι]
  (E : Abelian.SpectralObject C ι) {c : ℤ → ComplexShape κ} {r₀ : ℤ}
  (data : Abelian.SpectralObject.SpectralSequenceDataCore ι c r₀) [E.HasSpectralSequence data]

/-- The map from `H^n(i₀ ≤ i₂)` onto the object of page `r` at `pq`, for the first and the third
index of `pq`. -/
def toPage (r : ℤ) (hr : r₀ ≤ r) (pq : κ) {i j : ι} (f : i ⟶ j) (hi : i = data.i₀ r pq)
    (hj : j = data.i₂ pq) (n : ℤ) (hn : n = data.deg pq) :
    (E.H n).obj (mk₁ f) ⟶ ((E.spectralSequence data).page r).X pq :=
  E.toCycles (homOfLE (data.le₀₁' r hr pq hi rfl)) (homOfLE (data.le₁₂' pq rfl hj)) f
      (Subsingleton.elim _ _) n ≫
    E.πE _ _ (homOfLE (data.le₂₃' r hr pq hj rfl)) (n - 1) n (n + 1) ≫
      (E.spectralSequencePageXIso data r hr pq _ _ _ _ hi rfl hj rfl _ _ _ hn).inv

/-- The map from `H^n(i₀ ≤ i₂)` to page `r` is onto. -/
theorem epi_toPage (r : ℤ) (hr : r₀ ≤ r) (pq : κ) {i j : ι} (f : i ⟶ j) (hi : i = data.i₀ r pq)
    (hj : j = data.i₂ pq) (n : ℤ) (hn : n = data.deg pq) :
    Epi (toPage E data r hr pq f hi hj n hn) := by
  unfold toPage
  infer_instance

/-- The map to page `r` does not depend on the way its indices are written. -/
theorem toPage_eq (r : ℤ) (hr : r₀ ≤ r) (pq : κ) {i i₁ j i₃ : ι} (f : i ⟶ j)
    (hi : i = data.i₀ r pq) (h₁ : i₁ = data.i₁ pq) (hj : j = data.i₂ pq) (h₃ : i₃ = data.i₃ r pq)
    (n₀ n n₂ : ℤ) (hn : n = data.deg pq) (hn₀ : n₀ + 1 = n) (hn₂ : n + 1 = n₂) :
    E.toCycles (homOfLE (data.le₀₁' r hr pq hi h₁)) (homOfLE (data.le₁₂' pq h₁ hj)) f
        (Subsingleton.elim _ _) n ≫
      E.πE _ _ (homOfLE (data.le₂₃' r hr pq hj h₃)) n₀ n n₂ hn₀ hn₂ ≫
        (E.spectralSequencePageXIso data r hr pq _ _ _ _ hi h₁ hj h₃ _ _ _ hn hn₀ hn₂).inv =
      toPage E data r hr pq f hi hj n hn := by
  obtain rfl : n₀ = n - 1 := by omega
  subst h₁ h₃ hn₂
  rfl

/-- The differential of page `r` comes from the connecting homomorphism of `i₀ ≤ i₂ ≤ i₂'`. -/
theorem toPage_d (r : ℤ) (hr : r₀ ≤ r) (pq pq' : κ) (hpq : (c r).Rel pq pq') {i j k : ι}
    (f : i ⟶ j) (g : j ⟶ k) (hi : i = data.i₀ r pq') (hj : j = data.i₀ r pq)
    (hj' : j = data.i₂ pq') (hk : k = data.i₂ pq) (n n' : ℤ) (hn : n = data.deg pq)
    (hn' : n' = data.deg pq') (h : n + 1 = n') :
    toPage E data r hr pq g hj hk n hn ≫ ((E.spectralSequence data).page r).d pq pq' =
      E.δ f g n n' h ≫ toPage E data r hr pq' f hi hj' n' hn' := by
  subst h
  rw [E.spectralSequence_page_d_eq data r hr pq pq' hpq
    (homOfLE (data.le₀₁' r hr pq' hi rfl)) (homOfLE (data.le₁₂' pq' rfl hj'))
    (homOfLE (data.le₀₁' r hr pq hj rfl)) (homOfLE (data.le₁₂' pq rfl hk))
    (homOfLE (data.le₂₃' r hr pq hk rfl)) hi rfl hj rfl hk rfl (n - 1) n (n + 1) (n + 1 + 1) hn]
  simp only [toPage, Category.assoc, Iso.inv_hom_id_assoc]
  rw [E.toCycles_πE_d_assoc (homOfLE (data.le₀₁' r hr pq' hi rfl))
    (homOfLE (data.le₁₂' pq' rfl hj'))
    (homOfLE (data.le₀₁' r hr pq hj rfl)) (homOfLE (data.le₁₂' pq rfl hk))
    (homOfLE (data.le₂₃' r hr pq hk rfl)) f (Subsingleton.elim _ _) g (Subsingleton.elim _ _)
    (n - 1) n (n + 1) (n + 1 + 1)]
  exact congrArg (E.δ f g n (n + 1) rfl ≫ ·) (toPage_eq E data r hr pq' f hi rfl hj'
    (data.hc₁₃ r pq pq' hpq) n (n + 1) (n + 1 + 1) hn' rfl rfl)

end Page

namespace HomotopySpectralObject

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  {A : CoordinateFree.IndexingSet U} {ι : Type w} [Preorder ι]
  {T : ι ⥤ CoordinateFree.Spectrum.{u, v} A} (H : HomotopySpectralObject T)
  {κ : Type*} {c : ℤ → ComplexShape κ} {r₀ : ℤ}
  (data : Abelian.SpectralObject.SpectralSequenceDataCore ι c r₀) [H.obj.HasSpectralSequence data]
  (r : ℤ) (hr : r₀ ≤ r)

/-- The element of page `r` given by a cube in the homotopy fibre `F(T(i₀) ⟶ T(i₂))`. -/
def pageClass (pq : κ) {i j : ι} (f : i ⟶ j) (hi : i = data.i₀ r pq) (hj : j = data.i₂ pq)
    (V : A) (d : ℕ) (hd : (d : ℤ) + 2 = finrank ℝ V.1 - data.deg pq)
    (γ : Ω^ (Fin (d + 2)) (levelFibre T V f).right (levelFibre T V f).pt) :
    ((H.obj.spectralSequence data).page r).X pq :=
  toPage H.obj data r hr pq f hi hj _ rfl ((H.iso _ V d hd).inv.app (mk₁ f) (fibreClass γ))

/-- Every element of page `r` is given by a cube, at a level of large enough dimension. -/
theorem exists_pageClass (pq : κ) {i j : ι} (f : i ⟶ j) (hi : i = data.i₀ r pq)
    (hj : j = data.i₂ pq) (V : A) (d : ℕ) (hd : (d : ℤ) + 2 = finrank ℝ V.1 - data.deg pq)
    (x : ((H.obj.spectralSequence data).page r).X pq) :
    ∃ γ, pageClass H data r hr pq f hi hj V d hd γ = x := by
  obtain ⟨y, rfl⟩ := (ModuleCat.epi_iff_surjective _).1
    (epi_toPage H.obj data r hr pq f hi hj _ rfl) x
  obtain ⟨γ, hγ⟩ := exists_fibreClass f V d ((H.iso _ V d hd).hom.app (mk₁ f) y)
  refine ⟨γ, congrArg (toPage H.obj data r hr pq f hi hj _ rfl) ?_⟩
  rw [hγ]
  exact ConcreteCategory.congr_hom (Iso.hom_inv_id_app (H.iso _ V d hd) (mk₁ f)) y

/-- The differential of the element of a cube is the element of its boundary. -/
theorem d_pageClass (pq pq' : κ) (hpq : (c r).Rel pq pq') {i j k : ι} (f : i ⟶ j) (g : j ⟶ k)
    (hi : i = data.i₀ r pq') (hj : j = data.i₀ r pq) (hj' : j = data.i₂ pq')
    (hk : k = data.i₂ pq) (V : A) (d : ℕ) (hd : (d : ℤ) + 2 = finrank ℝ V.1 - data.deg pq')
    (hd' : ((d + 1 : ℕ) : ℤ) + 2 = finrank ℝ V.1 - data.deg pq)
    (γ : Ω^ (Fin (d + 3)) (levelFibre T V g).right (levelFibre T V g).pt) :
    ((H.obj.spectralSequence data).page r).d pq pq'
        (pageClass H data r hr pq g hj hk V (d + 1) hd' γ) =
      pageClass H data r hr pq' f hi hj' V d hd (fibreBoundary _ _ γ) := by
  have h := data.hc r pq pq' hpq
  exact (ConcreteCategory.congr_hom
    (toPage_d H.obj data r hr pq pq' hpq f g hi hj hj' hk _ _ rfl rfl h) _).trans
      (congrArg (toPage H.obj data r hr pq' f hi hj' _ rfl) (H.δ_fibreClass f g _ _ h V d hd hd' γ))

end HomotopySpectralObject

end ComplementaryLemmas

end
