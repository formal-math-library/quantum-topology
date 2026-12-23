/-
Shells of reversed ribbon concordances act onto Khovanov–Rozansky homology.
-/
import Canon.Bridge.Proofs.Lasagna.Twist.Signs
import Canon.Bridge.Proofs.LevineZemke.Assembly
import Canon.Khovanov.RibbonConcordance.Proofs
import Canon.Lasagna.KhovanovTheory.Proofs.Charts
import Canon.Lemmas.Lasagna.GlTwo.Split.TrackUnion
import Canon.Lemmas.Lasagna.RibbonAnnulus.Concordance
import Canon.Lemmas.Lasagna.RibbonAnnulus.Shell
import Canon.Lemmas.Lasagna.ShellLaw
import Canon.Lemmas.Lasagna.Twist.Shells.OfCollars

/-!
# Shells of reversed ribbon concordances

The map of a reversed ribbon concordance undoes that of the concordance up to sign, in any charts
of the two links, and both keep the quantum degree.  So in a lasagna algebra of `gl₂`
Khovanov–Rozansky homology the shell of a reversed ribbon concordance between drawn links keeps
every bidegree and maps onto it.

## Main results

* `Lasagna.GlTwo.Chart.exists_sign_value_comp_value_reverse`: the left inverse in any charts.
* `Lasagna.Diagram.IsShellOf.degree_eq`: shells of Euler characteristic zero keep the bidegrees.
* `Lasagna.Theory.IsKhRTwo.surjective_evaluate_ribbonShell`: the shell is onto.
* `Lasagna.Theory.IsKhRTwo.exists_evaluate_eq_of_isRibbonAnnulus`: so is a ribbon annulus.
-/

open BarNatan CategoryTheory
open scoped Manifold TensorProduct DirectSum

noncomputable section

-- the instance that the statements find, ahead of one that the lemmas import
attribute [local instance 1100] CategoryTheory.CategoryStruct.toQuiver

namespace Lasagna.GlTwo.Chart

variable (so : StateOrders) {L M : SpaceLink}

/-- The chart of a diagram choice. -/
def ofDiagramChoice (D : ClarkMorrisonWalker.DiagramChoice L.2) : Chart L :=
  ⟨⟨D.diagram, D.frame, D.showsFrame⟩, D.track, D.track_isTrack⟩

/-- In the charts of chosen diagrams a cobordism has the map of a movie presenting it, up to
sign. -/
theorem exists_sign_value_of_isPresentedBy {D : ClarkMorrisonWalker.DiagramChoice L.2}
    {D' : ClarkMorrisonWalker.DiagramChoice M.2} {S : Knot.LinkCobordism L.2 M.2}
    {m : Movie D.diagram D'.diagram} (hm : ClarkMorrisonWalker.IsPresentedBy D D' S m) :
    ∃ ε : ℤˣ, ∀ r, (ofDiagramChoice D).value so (ofDiagramChoice D') S r =
      (ε : ℤ) • (m.homologyMap khFunctor so r).hom := by
  obtain ⟨J, S', -, hrep, hiso⟩ := hm
  obtain ⟨ε, hε⟩ := DrawnRecord.exists_sign_value (X := (ofDiagramChoice D).record)
    (Y := (ofDiagramChoice D').record) so hrep (Knot.LinkCobordism.IsotopicB.refl S')
  refine ⟨ε, fun r => ((congrFun (DrawnRecord.value_eq_of_toHom so ?_) r).trans (hε r))⟩
  have e := Knot.LinkCobordism.toHom_toCollared_eq hiso
  simp only [Knot.LinkCobordism.toHom_toCollared_stack] at e
  rw [toHom_carried]
  show D.track.reverse.toCollared.toHom ≫ _ ≫ D'.track.toCollared.toHom = _
  rw [← e, ← Category.assoc, D.track_isTrack.toHom_reverse_comp, Category.id_comp]
  rfl

/-- A cobordism read in two charts, through two others. -/
theorem value_eq_change (c c₀ : Chart L) (d d₀ : Chart M) (S : Knot.LinkCobordism L.2 M.2)
    (r : ℤ) :
    c.value so d S r = d₀.value so d (Knot.LinkCobordism.cylinder M.2) r ∘ₗ
      c₀.value so d₀ S r ∘ₗ c.value so c₀ (Knot.LinkCobordism.cylinder L.2) r := by
  rw [← c.value_stack so c₀ d₀, ← c.value_stack so d₀ d]
  exact congrFun (c.value_isotopic so d (Knot.LinkCobordism.IsotopicB.comp
    (Knot.LinkCobordism.isotopic_cylinder_stack S)
    (Knot.LinkCobordism.isotopic_stack_cylinder _))) r

/-- **The reverse of a ribbon concordance is a left inverse** up to sign in any charts. -/
theorem exists_sign_value_comp_value_reverse (c : Chart L) (d : Chart M)
    {C : Knot.LinkCobordism L.2 M.2}
    (hC : ∃ C' : Knot.LinkCobordism L.2 M.2, C.IsotopicB C' ∧ C'.IsRibbonConcordance) :
    ∃ ε : ℤˣ, ∀ r, d.value so c C.reverse r ∘ₗ c.value so d C r =
      (ε : ℤ) • LinearMap.id := by
  obtain ⟨-, ⟨D₀⟩, ⟨D₁⟩, h⟩ :=
    KhovanovB.reverse_leftInverse_of_isRibbonConcordance_proved so C hC
  obtain ⟨⟨m, hm⟩, ⟨m', hm'⟩, _, _, -, -, hall⟩ := h D₀ D₁
  obtain ⟨-, hid, -⟩ := hall m m' hm hm'
  obtain ⟨a, ha⟩ := exists_sign_value_of_isPresentedBy so hm
  obtain ⟨b, hb⟩ := exists_sign_value_of_isPresentedBy so hm'
  obtain ⟨e, he⟩ : ∃ e : ℤˣ, ∀ r, (m'.homologyMap khFunctor so r).hom ∘ₗ
      (m.homologyMap khFunctor so r).hom = (e : ℤ) • LinearMap.id := by
    rcases hid with h | h
    · exact ⟨1, fun r => by
        rw [← ModuleCat.hom_comp, show m.homologyMap khFunctor so r ≫
          m'.homologyMap khFunctor so r = 𝟙 _ from h r, ModuleCat.hom_id, Units.val_one,
          one_smul]⟩
    · exact ⟨-1, fun r => by
        rw [← ModuleCat.hom_comp, show m.homologyMap khFunctor so r ≫
          m'.homologyMap khFunctor so r = -𝟙 _ from h r, ModuleCat.hom_neg, ModuleCat.hom_id,
          Units.val_neg, Units.val_one, neg_one_smul]⟩
  refine ⟨b * a * e, fun r => LinearMap.ext fun x => ?_⟩
  let u := c.value so (ofDiagramChoice D₀) (Knot.LinkCobordism.cylinder L.2) r
  let v := (ofDiagramChoice D₀).value so c (Knot.LinkCobordism.cylinder L.2) r
  have h₁ : ∀ y, d.value so (ofDiagramChoice D₁) (Knot.LinkCobordism.cylinder M.2) r
      ((ofDiagramChoice D₁).value so d (Knot.LinkCobordism.cylinder M.2) r y) = y :=
    LinearMap.congr_fun ((ofDiagramChoice D₁).value_change so r d)
  have h₀ : v (u x) = x := LinearMap.congr_fun (c.value_change so r (ofDiagramChoice D₀)) x
  rw [value_eq_change so c (ofDiagramChoice D₀) d (ofDiagramChoice D₁),
    value_eq_change so d (ofDiagramChoice D₁) c (ofDiagramChoice D₀)]
  simp only [LinearMap.comp_apply]
  rw [h₁]
  show v ((ofDiagramChoice D₁).value so (ofDiagramChoice D₀) C.reverse r
    ((ofDiagramChoice D₀).value so (ofDiagramChoice D₁) C r (u x))) = ((b * a * e : ℤˣ) : ℤ) • x
  have h₂ : (ofDiagramChoice D₁).value so (ofDiagramChoice D₀) C.reverse r
      ((ofDiagramChoice D₀).value so (ofDiagramChoice D₁) C r (u x)) =
      (b : ℤ) • (a : ℤ) • (e : ℤ) • u x := by
    refine (congrArg _ (LinearMap.congr_fun (ha r) (u x))).trans ((map_zsmul _ _ _).trans ?_)
    refine (congrArg ((a : ℤ) • ·) ((LinearMap.congr_fun (hb r) _).trans
      (congrArg ((b : ℤ) • ·) (LinearMap.congr_fun (he r) (u x))))).trans ?_
    show (a : ℤ) • (b : ℤ) • ((e : ℤ) • u x) = (b : ℤ) • (a : ℤ) • ((e : ℤ) • u x)
    exact smul_comm (M := ℤ) (N := ℤ) (α := khTotal so D₀.diagram r) (a : ℤ) (b : ℤ) _
  rw [h₂, map_zsmul, map_zsmul, map_zsmul, h₀, smul_smul, smul_smul, Units.val_mul,
    Units.val_mul, mul_assoc]

/-- The chart of a drawn link by the product. -/
def ofRecord (X : DrawnRecord) : Chart ⟨X.frame.n, X.link⟩ :=
  ⟨X, Knot.LinkCobordism.cylinder X.link, GlTwo.isTrack_cylinder ⟨X.frame.n, X.link⟩⟩

/-- In the charts of drawn links by products a cobordism has its own map. -/
theorem value_ofRecord {X Y : DrawnRecord} (S : Knot.LinkCobordism X.link Y.link) (r : ℤ) :
    (ofRecord X).value so (ofRecord Y) S r = DrawnRecord.value so X Y S r := by
  refine congrFun (DrawnRecord.value_eq_of_toHom so ?_) r
  have h := (ofRecord X).isTrack'.toHom_reverse_comp
  rw [toHom_carried]
  change (Knot.LinkCobordism.cylinder X.link).reverse.toCollared.toHom ≫ S.toCollared.toHom ≫
    (Knot.LinkCobordism.cylinder Y.link).toCollared.toHom = _
  change (Knot.LinkCobordism.cylinder X.link).reverse.toCollared.toHom ≫
    (Knot.LinkCobordism.cylinder X.link).toCollared.toHom = _ at h
  rw [Knot.LinkCobordism.toHom_cylinder, Category.comp_id] at h
  rw [Knot.LinkCobordism.toHom_cylinder]
  erw [h, Category.id_comp, Category.comp_id]
  rfl

end Lasagna.GlTwo.Chart

namespace Lasagna

/-- A surface and its shell are homeomorphic, so a shell of a cobordism of Euler characteristic
zero keeps every bidegree. -/
theorem Diagram.IsShellOf.degree_eq {K K' : SphereLink} {m m' : ℕ}
    {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m}
    {L' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m'} {S : Knot.LinkCobordism L L'}
    {E : Diagram (fun _ : Unit => K) K'} (hE : E.IsShellOf S)
    (hχ : AlgebraicTopology.eulerCharacteristic S.surface = 0) (M : ℕ) (p : ℤ × ℤ) :
    E.surface.degree M (fun _ : Unit => p) = p := by
  obtain ⟨e⟩ := hE.nonempty_homeomorph_carrier
  have h := AlgebraicTopology.eulerCharacteristic_congr e
  simp [Surface.degree, ← h, hχ]

namespace Theory.IsKhRTwo

variable {k : Type} [Field k] [CharZero k] {A : Theory.{0} k 2}

/-- **The shell of a reversed ribbon concordance is onto**, in every bidegree, which it keeps. -/
theorem surjective_evaluate_ribbonShell (hA : A.IsKhRTwo) {X Y : DrawnRecord}
    {S : Knot.LinkCobordism X.link Y.link} {C : Knot.LinkCobordism Y.link X.link}
    (hC : C.IsRibbonConcordance) (hS : S.IsotopicB C.reverse) {K K' : SphereLink}
    (hK : IsVerticalMirror K X.link) (hK' : IsVerticalMirror K' Y.link)
    {E : Diagram (fun _ : Unit => K) K'} (hE : E.IsShellOf S) (p : ℤ × ℤ) :
    E.surface.degree 2 (fun _ : Unit => p) = p ∧
      Function.Surjective fun x : A.space K p => A.evaluate E (fun _ => p) fun _ => x := by
  classical
  have hχC : AlgebraicTopology.eulerCharacteristic C.surface = 0 := by
    rw [AlgebraicTopology.eulerCharacteristic_eq_other]
    exact hC.1.hasEulerChar.eulerCharacteristic_eq
  have hdeg : ∀ q, E.surface.degree 2 (fun _ : Unit => q) = q := hE.degree_eq (by
    obtain ⟨e⟩ := hS.nonempty_homeomorph_surface
    rw [AlgebraicTopology.eulerCharacteristic_congr e,
      Knot.LinkCobordism.eulerCharacteristic_reverse, hχC]) 2
  refine ⟨hdeg p, fun z => ?_⟩
  let so : StateOrders := fun Z => LinearOrder.lift' (Fintype.equivFin _) (Equiv.injective _)
  obtain ⟨e, he⟩ := hA.shellLaw so
  obtain ⟨m, J, hm, hJ⟩ := BarNatan.exists_movie_represents X.frame Y.frame
    ((OrientedTangleDiagram.isPlaneRecord_iff _ _).1 X.shows')
    ((OrientedTangleDiagram.isPlaneRecord_iff _ _).1 Y.shows') S
  obtain ⟨ε, hε⟩ := DrawnRecord.exists_sign_value so hm (Knot.LinkCobordism.IsotopicB.refl S)
  obtain ⟨δ, hδ⟩ := (GlTwo.Chart.ofRecord Y).exists_sign_value_comp_value_reverse so
    (GlTwo.Chart.ofRecord X) (C := C) ⟨C, Knot.LinkCobordism.IsotopicB.refl C, hC⟩
  -- the map of the movie has a right inverse in every quantum degree
  let f := fun r => (m.homologyMap khFunctor so r).hom
  have hfg : ∀ r, (f r).baseChange k ∘ₗ ((δ : ℤ) • (ε : ℤ) •
      DrawnRecord.value so Y X C r).baseChange k = LinearMap.id := fun r => by
    rw [← LinearMap.baseChange_comp]
    refine (congrArg (LinearMap.baseChange k) ?_).trans LinearMap.baseChange_id
    have h₁ := hδ r
    rw [GlTwo.Chart.value_ofRecord, GlTwo.Chart.value_ofRecord,
      ← DrawnRecord.value_eq_of_toHom so (Knot.LinkCobordism.toHom_toCollared_eq hS),
      hε r] at h₁
    refine LinearMap.ext fun x => ?_
    have h₂ : (ε : ℤ) • f r (DrawnRecord.value so Y X C r x) = (δ : ℤ) • x :=
      LinearMap.congr_fun h₁ x
    show f r ((δ : ℤ) • (ε : ℤ) • DrawnRecord.value so Y X C r x) = x
    rw [map_zsmul, map_zsmul, h₂, smul_smul, Int.units_coe_mul_self, one_smul]
  have hg : ∀ r j, ∀ w ∈ (khPart so Y.diagram r j).baseChange k,
      ((δ : ℤ) • (ε : ℤ) • DrawnRecord.value so Y X C r).baseChange k w ∈
        (khPart so X.diagram r j).baseChange k := fun r j => by
    intro w hw
    suffices h : ((khPart so Y.diagram r j).baseChange k).map
        (((δ : ℤ) • (ε : ℤ) • DrawnRecord.value so Y X C r).baseChange k) ≤
          (khPart so X.diagram r j).baseChange k from h (Submodule.mem_map_of_mem hw)
    rw [Submodule.baseChange_eq_span, Submodule.map_span, Submodule.span_le]
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    refine Submodule.tmul_mem_baseChange_of_mem (1 : k) ?_
    show (δ : ℤ) • (ε : ℤ) • DrawnRecord.value so Y X C r x ∈ khPart so X.diagram r j
    refine Submodule.smul_of_tower_mem _ _ (Submodule.smul_of_tower_mem _ _ ?_)
    have h := DrawnRecord.map_khPart_le so C r j ⟨x, hx, rfl⟩
    rwa [hχC, add_zero] at h
  let shift : DrawnRecord → ℤ := fun Z => (Z.diagram.numNegative : ℤ) - Z.diagram.numPositive
  let eX := e X.diagram X.frame X.shows' K hK
  let eY := e Y.diagram Y.frame Y.shows' K' hK'
  obtain ⟨s, hs, hsE⟩ := he X.diagram Y.diagram X.frame Y.frame X.shows' Y.shows' K K' hK hK' S S
    m J E hJ hm (Knot.LinkCobordism.IsotopicB.refl S) hE
  have hs2 : s * s = 1 := by rcases hs with rfl | rfl <;> simp
  -- the two writhes agree, as some class survives
  have hshift : shift X = shift Y := by
    obtain ⟨p₀, z₀, hz₀⟩ := hA.exists_space_ne_zero_of_isVerticalMirror Y hK'
    let w : k ⊗[ℤ] khTotal so Y.diagram p₀.1 := (eY p₀ z₀).val
    let p₁ : ℤ × ℤ := (p₀.1, p₀.2 + shift Y - shift X)
    have hu : ((δ : ℤ) • (ε : ℤ) • DrawnRecord.value so Y X C p₀.1).baseChange k w ∈
        (khRTwoPart so X.diagram p₁).baseChange k := by
      have h := hg p₀.1 (-p₀.2 - shift Y) w (eY p₀ z₀).2
      rw [show -p₀.2 - shift Y = -p₁.2 - shift X by simp only [p₁]; ring] at h
      exact h
    have h₁ := hsE p₁ ((eX p₁).symm ⟨_, hu⟩)
    rw [LinearEquiv.apply_symm_apply,
      show (f p₁.1).baseChange k _ = w from LinearMap.congr_fun (hfg p₀.1) w] at h₁
    have key : ∀ q, q = p₁ → ∀ y : A.space K' q,
        DirectSum.lof k ℤ (fun h => k ⊗[ℤ] khTotal so Y.diagram h) q.1 (eY q y).val =
          s • DirectSum.lof k ℤ (fun h => k ⊗[ℤ] khTotal so Y.diagram h) p₀.1 w →
        s • w ∈ (khPart so Y.diagram p₀.1 (-p₁.2 - shift Y)).baseChange k := by
      rintro q rfl y h
      rw [← map_smul] at h
      rw [← DirectSum.of_injective _ h]
      exact (eY p₁ y).2
    have hw := key _ (hdeg p₁) _ h₁
    by_contra hne
    have hd := (GlTwo.isInternal_khPart_baseChange so k Y.diagram p₀.1).submodule_iSupIndep
      |>.pairwiseDisjoint (show -p₁.2 - shift Y ≠ -p₀.2 - shift Y by
        simp only [p₁]
        exact fun h => hne (by linarith))
    have h0 : s • w = 0 :=
      Submodule.disjoint_def.1 hd _ hw (Submodule.smul_mem _ s (eY p₀ z₀).2)
    refine hz₀ ((eY p₀).map_eq_zero_iff.1 (Subtype.ext ?_))
    have := congrArg (s • ·) h0
    have hw0 : w = 0 := by simpa [smul_smul, hs2] using this
    exact hw0
  have key : ∀ q, q = p → ∀ y : A.space K' q, ∃ x : A.space K p,
      DirectSum.lof k ℤ (fun h => k ⊗[ℤ] khTotal so Y.diagram h) q.1 (eY q y).val =
        s • DirectSum.lof k ℤ (fun h => k ⊗[ℤ] khTotal so Y.diagram h) p.1
          ((f p.1).baseChange k (eX p x).val) := by
    rintro q rfl y
    have hu : ((δ : ℤ) • (ε : ℤ) • DrawnRecord.value so Y X C q.1).baseChange k (eY q y).val ∈
        (khRTwoPart so X.diagram q).baseChange k := by
      have h := hg q.1 (-q.2 - shift Y) _ (eY q y).2
      rw [← hshift] at h
      exact h
    refine ⟨s • (eX q).symm ⟨_, hu⟩, ?_⟩
    rw [map_smul, Submodule.coe_smul, LinearEquiv.apply_symm_apply, map_smul, map_smul,
      show (f q.1).baseChange k _ = (eY q y).val from LinearMap.congr_fun (hfg q.1) _,
      smul_smul, hs2, one_smul]
  obtain ⟨x, hx⟩ := key _ (hdeg p) z
  exact ⟨x, (eY _).injective (Subtype.ext (DirectSum.of_injective
    (β := fun h => k ⊗[ℤ] khTotal so Y.diagram h) _
    ((hsE p x).trans hx.symm)))⟩

/-- **A ribbon annulus is onto**, in every bidegree. -/
theorem exists_evaluate_eq_of_isRibbonAnnulus (hA : A.IsKhRTwo) {K M : SphereLink}
    {E : Diagram (fun _ : Unit => K) M} (hE : E.IsRibbonAnnulus) (p : ℤ × ℤ) (u : A.space M p) :
    ∃ v : A.space K p, DirectSum.of (fun q => A.space M q) (E.surface.degree 2 fun _ => p)
      (A.evaluate E (fun _ => p) fun _ => v) = DirectSum.of (fun q => A.space M q) p u := by
  obtain ⟨D, D', F, F', K', M', S, E', hD, hD', hK', hM', hS, hC, h⟩ := hE.exists_shell
  refine h A (fun p u => ?_) p u
  have hiso : S.IsotopicB S.reverse.reverse := by
    rw [S.reverse_reverse]
    exact Knot.LinkCobordism.IsotopicB.refl S
  obtain ⟨hdeg, hsurj⟩ := hA.surjective_evaluate_ribbonShell (X := ⟨D, F, hD⟩) (Y := ⟨D', F', hD'⟩)
    (S := S) hC hiso hK' hM' hS p
  have cast : ∀ q, q = p → ∃ z : A.space M' q,
      DirectSum.of (fun q => A.space M' q) q z = DirectSum.of (fun q => A.space M' q) p u := by
    rintro q rfl
    exact ⟨u, rfl⟩
  obtain ⟨z, hz⟩ := cast _ hdeg
  obtain ⟨v, hv⟩ := hsurj z
  exact ⟨v, (congrArg _ hv).trans hz⟩

end Theory.IsKhRTwo

end Lasagna

end
