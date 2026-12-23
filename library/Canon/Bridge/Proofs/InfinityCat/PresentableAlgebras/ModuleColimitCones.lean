import Canon.Bridge.Proofs.InfinityCat.PresentableAlgebras.ActionColimits
import Canon.Bridge.Proofs.InfinityCat.PresentableAlgebras.ConeTransformations
import Canon.Lemmas.InfinityCat.Presentable.ColimitApex
import Canon.Lemmas.InfinityCat.RestrictionOfScalars.CartesianArrows
import Canon.Lemmas.InfinityCat.Straightening.AssociatedUnique
import Canon.Lemmas.InfinityCat.TensoredRelativeColimit

/-!
# Cones in a presentably left-tensored infinity-category

In a presentably left-tensored infinity-category every small diagram over an object of the
monoidal part has a cone over it whose marked last entry is a colimit cocone, and transports of
such cones are again of this kind (Lurie, *Higher algebra*, Corollary 4.2.3.5).

## Main results

* `InfinityCat.IsLeftTensored.exists_action_of_isTransportEdge`
* `InfinityCat.IsPresentablyLeftTensored.isUnderlyingColimit_of_isTransportEdge`
* `InfinityCat.IsLeftTensored.exists_isUnderlyingColimit_of_exists`
* `InfinityCat.IsPresentablyLeftTensored.exists_isUnderlyingColimit`
-/

universe w u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open SSet hiding core coreMap kanComplex_core rlp_coreMap coreMap_id coreMap_comp

namespace InfinityCat

variable {A M L : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {r : M ⟶ A}

/-- Every vertex of `N(Δᵒᵖ)` is some `[m]`. -/
theorem NDelta.exists_eq_len (s : (NDelta.{u} 1) _⦋0⦌) :
    ∃ m : ℕ, s = NDelta.pt fun _ => ⦋m⦌ :=
  ⟨((nerveEquiv s).unop.shape 0).len, (nerveEquiv.symm_apply_apply s).symm.trans
    (congrArg (fun I => NDelta.pt.{u} I)
      (funext fun j => by rw [Subsingleton.elim j 0]; rfl))⟩

/-- Maps out of a cone on a shape compose cylinder and point at once. -/
private theorem coneDesc_comp {X Y : SSet.{u}} {h : L ⊗ Δ[1] ⟶ X} {x : X _⦋0⦌}
    (hx : ι₁ ≫ h = SSet.const x) (g : X ⟶ Y) :
    coneDesc h x hx ≫ g = coneDesc (h ≫ g) (g.app _ x) (by rw [reassoc_of% hx, const_comp]) := by
  refine pushout.hom_ext ?_ ?_
  · rw [coneDesc, coneDesc, pushout.inl_desc_assoc, pushout.inl_desc]
  · rw [coneDesc, coneDesc, pushout.inr_desc_assoc, pushout.inr_desc, const_comp]

/-- A natural equivalence has invertible edges as components. -/
private theorem exists_edge_of_areNaturallyEquivalent {X Y : SSet.{u}} {f g : X ⟶ Y}
    (h : AreNaturallyEquivalent f g) (x : X _⦋0⦌) :
    ∃ ε : Edge (f.app _ x) (g.app _ x), IsInvertibleEdge ε := by
  obtain ⟨H, H₀, H₁, hH⟩ := h
  refine ⟨Edge.mk (SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ H)) ?_ ?_,
    isInvertibleEdge_of_edge_eq (f := Edge.mk' _) rfl (hH x)⟩
  · refine (yonedaEquiv_symm_app_zero _).symm.trans ?_
    rw [Equiv.symm_apply_apply]
    exact (congrArg (fun z => H.app _ (z, stdSimplex.obj₀Equiv.symm 0))
      (const_app_vertex x (stdSimplex.obj₀Equiv.symm 0 : (Δ[1] : SSet.{u}) _⦋0⦌))).trans
      (congrArg (fun φ : X ⟶ Y => φ.app _ x) H₀)
  · refine (yonedaEquiv_symm_app_one _).symm.trans ?_
    rw [Equiv.symm_apply_apply]
    exact (congrArg (fun z => H.app _ (z, stdSimplex.obj₀Equiv.symm 1))
      (const_app_vertex x (stdSimplex.obj₀Equiv.symm 1 : (Δ[1] : SSet.{u}) _⦋0⦌))).trans
      (congrArg (fun φ : X ⟶ Y => φ.app _ x) H₁)

open relativeCones in
/-- **Transports act through the action**: the underlying cone of the transport of a cone is,
up to natural equivalence, that of the cone followed by the action with one object fixed. -/
theorem IsLeftTensored.exists_action_of_isTransportEdge (hlt : IsLeftTensored p r)
    (z z' : (relativeCones r L) _⦋0⦌) (e : Edge z z') (he : IsTransportEdge p e.edge) {m' : ℕ}
    {F' : (fibre (r ≫ p) (NDelta.pt fun _ => ⦋m'⦌) : SSet.{u}) ⟶ tensoredUnderlying p r}
    (hF' : IsAssociatedFunctor (r ≫ p) (NDelta.lastVertexEdge m') F')
    {h' : L ⊗ Δ[1] ⟶ (fibre (r ≫ p) (NDelta.pt fun _ => ⦋m'⦌) : SSet.{u})}
    {x' : (fibre (r ≫ p) (NDelta.pt fun _ => ⦋m'⦌) : SSet.{u}) _⦋0⦌}
    (hh' : h' ≫ (fibre (r ≫ p) _).ι = coneAt z') (hx' : x'.1 = apexAt z') :
    ∃ (m : ℕ) (F : (fibre (r ≫ p) (NDelta.pt fun _ => ⦋m⦌) : SSet.{u}) ⟶ tensoredUnderlying p r)
      (h : L ⊗ Δ[1] ⟶ (fibre (r ≫ p) (NDelta.pt fun _ => ⦋m⦌) : SSet.{u}))
      (x : (fibre (r ≫ p) (NDelta.pt fun _ => ⦋m⦌) : SSet.{u}) _⦋0⦌),
      IsAssociatedFunctor (r ≫ p) (NDelta.lastVertexEdge m) F ∧
        h ≫ (fibre (r ≫ p) _).ι = coneAt z ∧ x.1 = apexAt z ∧
        ∃ T, IsActionFunctor p r T ∧
          ∃ a : (deltaUnderlying 1 p : SSet.{u}) _⦋0⦌,
            ∀ (Y : SSet.{u}) [Quasicategory Y] (Φ : (tensoredUnderlying p r : SSet.{u}) ⟶ Y),
              IsColimitCocone ((h ≫ F) ≫
                  (lift (SSet.const a) (𝟙 (tensoredUnderlying p r : SSet.{u})) ≫ T) ≫ Φ)
                (((lift (SSet.const a) (𝟙 (tensoredUnderlying p r : SSet.{u})) ≫ T) ≫ Φ).app _
                  (F.app _ x)) →
              IsColimitCocone (h' ≫ F' ≫ Φ) ((F' ≫ Φ).app _ x') := by
  have hq := hlt.isCoCartesianFibration
  have := hq.1
  have : Quasicategory (NDelta.{u} 1) := inferInstanceAs (Quasicategory (nerve _))
  have : Quasicategory (tensoredUnderlying p r : SSet.{u}) := inferInstance
  let c : Δ[1] ⟶ relativeCones r L := SSet.yonedaEquiv.symm e.edge
  have hc₀ : c.app _ (stdSimplex.obj₀Equiv.symm 0) = z :=
    (yonedaEquiv_symm_app_zero _).trans e.src_eq
  have hc₁ : c.app _ (stdSimplex.obj₀Equiv.symm 1) = z' :=
    (yonedaEquiv_symm_app_one _).trans e.tgt_eq
  obtain ⟨m, hm⟩ := NDelta.exists_eq_len ((r ≫ p).app _ (apexAt z))
  let s : (NDelta.{u} 1) _⦋0⦌ := NDelta.pt fun _ => ⦋m⦌
  let s' : (NDelta.{u} 1) _⦋0⦌ := NDelta.pt fun _ => ⦋m'⦌
  -- the cone at the start, in its fibre
  have hzr : coneAt z ≫ r = SSet.const (r.app _ (apexAt z)) := by
    rw [← hc₀, coneAt_app, Category.assoc, cone_comp, ← Category.assoc, whiskerRight_fst,
      Category.assoc, lift_snd_assoc, const_comp, comp_const]
    rfl
  have hz₀ : coneAt z ≫ r ≫ p = SSet.const s := by
    rw [reassoc_of% hzr, const_comp]
    exact congrArg SSet.const hm
  let h : L ⊗ Δ[1] ⟶ (fibre (r ≫ p) s : SSet.{u}) :=
    Subcomplex.lift _ (range_le_fibre _ _ _ hz₀)
  let x : (fibre (r ≫ p) s : SSet.{u}) _⦋0⦌ := ⟨apexAt z, (vertex_mem_fibre_iff _ _ _).2 hm⟩
  let t : (fibre p s : SSet.{u}) _⦋0⦌ :=
    ⟨r.app _ (apexAt z), (vertex_mem_fibre_iff _ _ _).2 hm⟩
  have hx : ι₁ ≫ h = SSet.const x := by
    rw [← cancel_mono (fibre (r ≫ p) s).ι, Category.assoc, Subcomplex.lift_ι, const_comp]
    change ι₁ ≫ coneAt z = SSet.const (apexAt z)
    rw [coneAt, ι₁_comp_assoc, ι₁_cone, lift_snd_assoc, apex, Category.id_comp, const_comp]
  have hx₁ : ι₁ ≫ h' = SSet.const x' := by
    rw [← cancel_mono (fibre (r ≫ p) s').ι, Category.assoc, const_comp]
    change ι₁ ≫ h' ≫ _ = SSet.const x'.1
    rw [hh', hx', coneAt, ι₁_comp_assoc, ι₁_cone, lift_snd_assoc, apex, Category.id_comp,
      const_comp]
  -- the edge of the base
  let f : Δ[1] ⟶ NDelta.{u} 1 := apex c ≫ r ≫ p
  have hf₀ : f.app _ (stdSimplex.obj₀Equiv.symm 0) = s :=
    (congrArg (fun y => (r ≫ p).app _ (apexAt y)) hc₀).trans hm
  have hf₁ : f.app _ (stdSimplex.obj₀Equiv.symm 1) = s' :=
    (congrArg (fun y => (r ≫ p).app _ (apexAt y)) hc₁).trans
      ((congrArg ((r ≫ p).app _) hx'.symm).trans ((vertex_mem_fibre_iff _ _ _).1 x'.2))
  obtain ⟨g, hg⟩ : ∃ g : Edge s s', g.edge = SSet.yonedaEquiv f :=
    ⟨Edge.mk (SSet.yonedaEquiv f)
      ((yonedaEquiv_symm_app_zero _).symm.trans (by rw [Equiv.symm_apply_apply, hf₀]))
      ((yonedaEquiv_symm_app_one _).symm.trans (by rw [Equiv.symm_apply_apply, hf₁])), rfl⟩
  obtain ⟨φ, rfl⟩ : ∃ φ : (⦋m'⦌ : SimplexCategory) ⟶ ⦋m⦌, g = NDelta.edgeOf φ :=
    ⟨(nerve.homEquiv g).unop 0, nerve.homEquiv.injective (by
      refine Eq.trans ?_ (nerve.homEquiv.apply_symm_apply _).symm
      refine Quiver.Hom.unop_inj (funext fun j => ?_)
      rw [Subsingleton.elim j 0]
      rfl)⟩
  have hgf : SSet.yonedaEquiv.symm (NDelta.edgeOf.{u} φ).edge = f := by
    rw [hg, Equiv.symm_apply_apply]
  -- the transformation of the cones
  let H : (L ⊗ Δ[1]) ⊗ Δ[1] ⟶ M := MonoidalClosed.uncurry (c ≫ pullback.fst _ _)
  have hcone : ∀ d l a b, (relativeCones.cone c).app d ((l, b), a) = H.app d ((l, a), b) :=
    fun d l a b => rfl
  have hHr : ∀ d y b, r.app d (H.app d (y, b)) = r.app d ((apex c).app d b) := fun d y b =>
    congrArg (fun φ : (L ⊗ Δ[1]) ⊗ Δ[1] ⟶ A => φ.app d ((y.1, b), y.2))
      (relativeCones.cone_comp c)
  obtain ⟨W, hW₀, hW₁, hWo, hWP⟩ := exists_coneTransformation H (apex c) (by
    ext d ⟨l, b⟩
    exact congrArg (fun φ : L ⊗ Δ[1] ⟶ M => φ.app d (l, b)) (relativeCones.ι₁_cone c))
  have hWq : W ≫ r ≫ p = snd _ _ ≫ f := hWo _ _ _ (by
    ext d ⟨y, b⟩
    exact congrArg (p.app d) (hHr d y b)) rfl
  obtain ⟨hpath, hbase⟩ := he
  have hWc : IsCoCartesianTransformation (r ≫ p) (NDelta.edgeOf.{u} φ).edge W := by
    refine ⟨by rw [hgf]; exact hWq, fun v => (hlt.isCoCartesianEdge_iff _).2 ?_⟩
    refine hWP (fun k => IsCoCartesianEdge r k ∧ IsCoCartesianEdge p (r.app _ k)) ?_ (fun y => ?_) v
    · refine ⟨hpath.1, ?_⟩
      refine (congrArg (IsCoCartesianEdge p) (congrArg (r.app _) ?_)).mpr hbase
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    · refine ⟨hpath.2 y, ?_⟩
      refine (congrArg (IsCoCartesianEdge p) ?_).mpr hbase
      refine (SSet.yonedaEquiv_comp _ r).symm.trans (Eq.trans (congrArg SSet.yonedaEquiv
        (show _ = apex c ≫ r from ?_)) ?_)
      · ext d b
        exact hHr d _ b
      · rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  -- the ends
  have hcx : ι₁ ≫ coneAt z = SSet.const (apexAt z) := by
    rw [coneAt, ι₁_comp_assoc, ι₁_cone, lift_snd_assoc, apex, Category.id_comp, const_comp]
  have hcx' : ι₁ ≫ h' ≫ (fibre (r ≫ p) s').ι = SSet.const x'.1 := by
    rw [reassoc_of% hx₁, const_comp]
    rfl
  let γ : InfinityCat.cone L ⟶ (fibre (r ≫ p) s : SSet.{u}) := coneDesc h x hx
  let γ' : InfinityCat.cone L ⟶ (fibre (r ≫ p) s' : SSet.{u}) := coneDesc h' x' hx₁
  have hW₀' : ι₀ ≫ W = γ ≫ (fibre (r ≫ p) s).ι := by
    rw [hW₀ (coneAt z) (apexAt z) hcx (by rw [← hc₀, coneAt_app]; ext d w; rfl)
      (congrArg apexAt hc₀)]
    simp only [γ, coneDesc_comp, h, Subcomplex.lift_ι]
    rfl
  have hW₁' : ι₁ ≫ W = γ' ≫ (fibre (r ≫ p) s').ι := by
    rw [hW₁ (h' ≫ (fibre (r ≫ p) s').ι) x'.1 hcx'
      (by rw [hh', ← hc₁, coneAt_app]; ext d w; rfl)
      ((congrArg apexAt hc₁).trans hx'.symm)]
    simp only [γ', coneDesc_comp]
    rfl
  obtain ⟨P, hP⟩ := hq.exists_isAssociatedFunctor (NDelta.edgeOf.{u} φ)
  obtain ⟨hPh, hPc, hP₀, hP₁⟩ := id hP
  have hnat : AreNaturallyEquivalent (γ ≫ P) γ' :=
    hq.areNaturallyEquivalent_of_transformations (NDelta.edgeOf.{u} φ).tgt_eq
      (G := γ ▷ Δ[1] ≫ hPh) (G' := W)
      ⟨(Category.assoc _ _ _).trans ((congrArg (γ ▷ Δ[1] ≫ ·) hPc.1).trans (by
          rw [whiskerRight_snd_assoc]; rfl)),
        fun k => by rw [← Category.assoc, lift_whiskerRight, const_comp]; exact hPc.2 _⟩ hWc
      (by rw [ι₀_comp_assoc, hP₀, hW₀'])
      (by rw [ι₁_comp_assoc, hP₁]; exact (Category.assoc _ _ _).symm) hW₁'
  -- after the functors to the marked entries
  obtain ⟨F, hF⟩ := hq.exists_isAssociatedFunctor (NDelta.lastVertexEdge.{u} m)
  obtain ⟨G, hG⟩ := hq.exists_isAssociatedFunctor
    (NDelta.edgeOf.{u} (SimplexCategory.const ⦋0⦌ ⦋m⦌ (φ.toOrderHom (Fin.last m'))))
  have hPF : AreNaturallyEquivalent (P ≫ F') G :=
    IsAssociatedFunctor.areNaturallyEquivalent_comp_edgeOf hq
      (SimplexCategory.const_comp ⦋0⦌ φ (Fin.last m')) hP hF' hG
  have hr : h ≫ fibreMap r rfl (NDelta.pt fun _ : Fin 1 => ⦋m⦌) = SSet.const t := by
    rw [← cancel_mono (fibre p s).ι, const_comp]
    exact hzr
  obtain ⟨T, hT, a, hTa⟩ := hlt.exists_entry_action _ hx hr (Subtype.ext rfl) hF hG
  refine ⟨m, F, h, x, hF, Subcomplex.lift_ι _ _, rfl, T, hT, a, fun Y _ Φ hΦ => ?_⟩
  have key : IsColimitCocone (h ≫ P ≫ F' ≫ Φ) ((P ≫ F' ≫ Φ).app _ x) := by
    have hPFΦ := hPF.comp_right Φ
    rw [Category.assoc] at hPFΦ
    exact (isColimitCocone_comp_iff_of_areNaturallyEquivalent hPFΦ hx).2 (hTa Y Φ hΦ)
  have e₁ : ι₁ ≫ h ≫ P ≫ F' ≫ Φ = SSet.const ((P ≫ F' ≫ Φ).app _ x) := by
    rw [← Category.assoc, hx, const_comp]
  have e₂ : ι₁ ≫ h' ≫ F' ≫ Φ = SSet.const ((F' ≫ Φ).app _ x') := by
    rw [← Category.assoc, hx₁, const_comp]
  have hd : γ ≫ P ≫ F' ≫ Φ = coneDesc (h ≫ P ≫ F' ≫ Φ) ((P ≫ F' ≫ Φ).app _ x) e₁ := by
    simp only [γ, coneDesc_comp]
  have hd' : γ' ≫ F' ≫ Φ = coneDesc (h' ≫ F' ≫ Φ) ((F' ≫ Φ).app _ x') e₂ := by
    simp only [γ', coneDesc_comp]
  have hfin := hnat.comp_right (F' ≫ Φ)
  rw [Category.assoc, hd, hd'] at hfin
  exact (isColimitCocone_iff_of_coneDesc hfin).1 key

open relativeCones in
/-- **Cones that are colimits at the marked last entry exist** over a diagram whose underlying
diagram at the marked last entry has a colimit. -/
theorem IsLeftTensored.exists_isUnderlyingColimit_of_exists (hlt : IsLeftTensored p r)
    (w : (relativeDiagrams r L) _⦋0⦌)
    (hcol : ∀ (m : ℕ)
      (F : (fibre (r ≫ p) (NDelta.pt fun _ => ⦋m⦌) : SSet.{u}) ⟶ tensoredUnderlying p r),
      IsAssociatedFunctor (r ≫ p) (NDelta.lastVertexEdge m) F →
        ∀ d' : L ⟶ (fibre (r ≫ p) (NDelta.pt fun _ => ⦋m⦌) : SSet.{u}),
          d' ≫ (fibre (r ≫ p) _).ι = lift (𝟙 L) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫
            relativeDiagrams.diagram (SSet.yonedaEquiv.symm w) →
          ∃ (h : L ⊗ Δ[1] ⟶ (tensoredUnderlying p r : SSet.{u}))
            (x : (tensoredUnderlying p r : SSet.{u}) _⦋0⦌),
            ι₀ ≫ h = d' ≫ F ∧ IsColimitCocone h x) :
    ∃ z, (toDiagrams r L).app _ z = w ∧ IsUnderlyingColimit p z := by
  have hq := hlt.isCoCartesianFibration
  have := hq.1
  have := hlt.isDeltaMonoidal.isCoCartesianFibration.1
  have := hlt.isIsofibration.2.2.1
  have : Quasicategory (NDelta.{u} 1) := inferInstanceAs (Quasicategory (nerve _))
  have : Quasicategory (tensoredUnderlying p r : SSet.{u}) := inferInstance
  let U : SSet.{u} := (tensoredUnderlying p r : SSet.{u})
  let w' : Δ[0] ⟶ relativeDiagrams r L := SSet.yonedaEquiv.symm w
  let v₀ : (Δ[0] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  let d : L ⟶ M := lift (𝟙 L) (SSet.const v₀) ≫ relativeDiagrams.diagram w'
  let a : A _⦋0⦌ := (relativeDiagrams.base w').app _ v₀
  have hda : d ≫ r = SSet.const a := by
    rw [Category.assoc, relativeDiagrams.diagram_comp, lift_snd_assoc, const_comp]
  obtain ⟨m, hm⟩ := NDelta.exists_eq_len (p.app _ a)
  let s : (NDelta.{u} 1) _⦋0⦌ := NDelta.pt fun _ => ⦋m⦌
  let S : SSet.{u} := (fibre (r ≫ p) s : SSet.{u})
  let T : SSet.{u} := (fibre p s : SSet.{u})
  let rm : S ⟶ T := fibreMap r rfl s
  have : InnerFibration rm := innerFibration_fibreMap p r s
  have : Quasicategory T := inferInstance
  have hds : d ≫ r ≫ p = SSet.const s := by
    rw [reassoc_of% hda, const_comp]
    exact congrArg SSet.const hm
  let d' : L ⟶ S := Subcomplex.lift d (range_le_fibre _ _ _ hds)
  let t : T _⦋0⦌ := ⟨a, (vertex_mem_fibre_iff _ _ _).2 hm⟩
  have hd't : d' ≫ rm = SSet.const t := by
    rw [← cancel_mono (fibre p s).ι, const_comp]
    exact hda
  obtain ⟨F, hF, hE⟩ := hlt.segal m
  change S ⟶ U at F
  change IsEquivalence (lift rm F) at hE
  -- a colimit of the entries
  obtain ⟨hN, xN, hN₀, hNc⟩ := hcol m F hF d' (Subcomplex.lift_ι _ _)
  -- an inverse over `T` and the apex
  obtain ⟨J, u, c, hu₀, hu₁, hc₀, hc₁, hu, hur⟩ := hE.exists_inverse_over
  have : Quasicategory (T ⊗ U) := hE.2.1
  have : Quasicategory S := hE.1
  have hJE : AreNaturallyEquivalent (J ≫ lift rm F) (𝟙 (T ⊗ U)) := by
    obtain ⟨-, -, g, -, hg⟩ := id hE
    have e₁ : AreNaturallyEquivalent g (g ≫ lift rm F ≫ J) := by
      have eu : AreNaturallyEquivalent (𝟙 S) (lift rm F ≫ J) := ⟨u, hu₀, hu₁, hu⟩
      have := eu.comp_left g
      rwa [Category.comp_id] at this
    have e₂ : AreNaturallyEquivalent (g ≫ lift rm F ≫ J) J := by
      have := hg.comp_right J
      rwa [Category.assoc, Category.id_comp] at this
    exact ((e₁.trans_of_quasicategory e₂).symm_of_quasicategory.comp_right
      (lift rm F)).trans_of_quasicategory hg
  let y : S _⦋0⦌ := J.app _ (t, xN)
  obtain ⟨εT, -⟩ := exists_edge_of_areNaturallyEquivalent
    (hJE.symm_of_quasicategory.comp_right (fst T U)) (t, xN)
  obtain ⟨εU, hεU⟩ := exists_edge_of_areNaturallyEquivalent (hJE.comp_right (snd T U)) (t, xN)
  obtain ⟨hN', hN'₀, hN'c⟩ := hNc.exists_apex εU
    ((isInvertibleEdge_iff_edge εU).1 hεU)
  obtain ⟨x, εx, hεx, hFx⟩ := IsEquivalence.exists_edge_over
    (isIsofibration_fibreMap p r hlt.isIsofibration s) hE (y := y) (εT : Edge t (rm.app _ y))
  have hxt : rm.app _ x = t := by
    refine ((congrArg (rm.app _) εx.src_eq.symm).trans ?_).trans εT.src_eq
    exact (δ_naturality_apply rm (1 : Fin 2) εx.edge).trans (congrArg (T.δ 1) hεx)
  obtain ⟨hC, hC₀, hCc⟩ := hN'c.exists_apex (εx.map F)
    hFx
  obtain ⟨hC₁, -⟩ := id hCc
  replace hC₀ : ι₀ ≫ hC = d' ≫ F := hC₀.trans (hN'₀.trans hN₀)
  let gC : L ⊗ Δ[1] ⟶ T ⊗ U := lift (SSet.const t) hC
  -- the homotopies to the inverse
  let hom {X : SSet.{u}} (f : X ⟶ S) : Δ[1] ⊗ X ⟶ S := lift (snd _ _ ≫ f) (fst _ _) ≫ u
  let base : Δ[1] ⊗ (L ⊗ Δ[1]) ⟶ T := lift (snd _ _ ≫ gC) (fst _ _) ≫ c ≫ fst T U
  have hom₀ : ∀ {X : SSet.{u}} (f : X ⟶ S) d (x : X.obj d),
      (hom f).app d (endSimplex d 0, x) = f.app d x := fun f d x =>
    congrArg (fun φ : S ⟶ S => φ.app d (f.app d x)) hu₀
  have hom₁ : ∀ {X : SSet.{u}} (f : X ⟶ S) d (x : X.obj d),
      (hom f).app d (endSimplex d 1, x) = (f ≫ lift rm F ≫ J).app d x := fun f d x =>
    congrArg (fun φ : S ⟶ S => φ.app d (f.app d x)) hu₁
  have base₀ : ∀ d z, base.app d (endSimplex d 0, z) = (gC.app d z).1 := fun d z =>
    congrArg (fun φ : T ⊗ U ⟶ T ⊗ U => (φ.app d (gC.app d z)).1) hc₀
  have base₁ : ∀ d z, base.app d (endSimplex d 1, z) = rm.app d ((gC ≫ J).app d z) := fun d z =>
    congrArg (fun φ : T ⊗ U ⟶ T ⊗ U => (φ.app d (gC.app d z)).1) hc₁
  have homr : ∀ {X : SSet.{u}} (f : X ⟶ S) d s (x : X.obj d),
      rm.app d ((hom f).app d (s, x)) =
        (c ≫ fst T U).app d ((lift rm F).app d (f.app d x), s) := fun f d s x =>
    congrArg (fun φ : S ⊗ Δ[1] ⟶ T => φ.app d (f.app d x, s)) hur
  let cx : L ⟶ S := SSet.const x
  have hend₀ : d' ≫ lift rm F = ι₀ ≫ gC := by
    rw [comp_lift, comp_lift, hd't, hC₀, comp_const]
  have hend₁ : cx ≫ lift rm F = ι₁ ≫ gC := by
    rw [comp_lift, comp_lift, const_comp, const_comp, hxt, hC₁, comp_const]
  let S₀ : L.Subcomplex := ⊥
  obtain ⟨g, hg₀, hg₁, -⟩ := exists_homotopyOnEnds S₀
    (Δ[1] ◁ (S₀.ι ▷ Δ[1]) ≫ snd _ _ ≫ fst _ _ ≫ d') (hom d') (hom cx)
    (fun d _ b => b.2.elim) (fun d _ b => b.2.elim)
  have hcases : ∀ {d} (q : (cylinderRim S₀ : SSet.{u}).obj d),
      ∃ (b : L.obj d) (i : Fin 2),
          q = ⟨(b, endSimplex d i), end_mem_cylinderRim S₀ d b i⟩ := fun {d} q => by
    rcases (Subcomplex.mem_unionProd_iff _ _ q.1).1 q.2 with h | h
    · obtain ⟨i, hi⟩ := exists_eq_endSimplex_of_mem_boundary h
      exact ⟨q.1.1, i, Subtype.ext (Prod.ext rfl hi)⟩
    · exact h.elim
  have hinv : ∀ (k : S _⦋0⦌), IsInvertibleEdge
      (Edge.mk' (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ u))) := hu
  obtain ⟨Ψ, hΨg, hΨ₁, hΨr⟩ := exists_lift_homotopy_one (p := rm) (cylinderRim S₀)
    (mem_cylinderRim_zero S₀) g (gC ≫ J) base
    (by
      ext d q
      obtain ⟨l, i, rfl⟩ := hcases q
      fin_cases i
      · exact (hg₀ d _ l).trans ((hom₁ d' d l).trans
          (congrArg (fun φ : L ⟶ T ⊗ U => J.app d (φ.app d l)) hend₀))
      · exact (hg₁ d _ l).trans ((hom₁ cx d l).trans
          (congrArg (fun φ : L ⟶ T ⊗ U => J.app d (φ.app d l)) hend₁)))
    (by
      ext d ⟨s, q⟩
      obtain ⟨l, i, rfl⟩ := hcases q
      fin_cases i
      · exact (congrArg (rm.app d) (hg₀ d s l)).trans ((homr d' d s l).trans
          (congrArg (fun φ : L ⟶ T ⊗ U => (c ≫ fst T U).app d (φ.app d l, s)) hend₀))
      · exact (congrArg (rm.app d) (hg₁ d s l)).trans ((homr cx d s l).trans
          (congrArg (fun φ : L ⟶ T ⊗ U => (c ≫ fst T U).app d (φ.app d l, s)) hend₁)))
    (by
      ext d q
      exact (base₁ d q).symm)
    (fun m b _ _ => by
      obtain ⟨l, i, hb⟩ := hcases (⟨_, mem_cylinderRim_zero S₀
        ((L ⊗ Δ[1] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ (Fin.last _)).op b)⟩ :
          (cylinderRim S₀ : SSet.{u}) _⦋0⦌)
      rw [hb]
      fin_cases i
      · obtain ⟨I⟩ := IsInvertibleEdge.nonempty_invStruct (hinv (d'.app _ l))
        refine ⟨I.ofEq (congrArg SSet.yonedaEquiv ?_)⟩
        ext d s
        refine Eq.trans ?_ (hg₀ d s _).symm
        exact congrArg (fun z => u.app d (z, s)) (NatTrans.naturality_apply d' _ _).symm
      · obtain ⟨I⟩ := IsInvertibleEdge.nonempty_invStruct (hinv x)
        refine ⟨I.ofEq (congrArg SSet.yonedaEquiv ?_)⟩
        ext d s
        refine Eq.trans ?_ ((congrArg (fun z => g.app d (s, z))
          (Subtype.ext (Prod.ext rfl (SSet.stdSimplex.ext _ _ fun _ => rfl)))).trans
            (hg₁ d s (L.map (SimplexCategory.const d.unop ⦋0⦌ 0).op l))).symm
        rfl)
  have hΨ : ∀ d s (q : (cylinderRim S₀ : SSet.{u}).obj d), Ψ.app d (s, q.1) = g.app d (s, q) :=
    fun d s q => congrArg (fun φ : Δ[1] ⊗ (cylinderRim S₀ : SSet.{u}) ⟶ S => φ.app d (s, q)) hΨg
  have hΨd : ∀ d s l, Ψ.app d (s, (l, endSimplex d 0)) = (hom d').app d (s, l) :=
    fun d s l => (hΨ d s ⟨_, end_mem_cylinderRim S₀ d l 0⟩).trans (hg₀ d s l)
  have hΨx : ∀ d s l, Ψ.app d (s, (l, endSimplex d 1)) = (hom cx).app d (s, l) :=
    fun d s l => (hΨ d s ⟨_, end_mem_cylinderRim S₀ d l 1⟩).trans (hg₁ d s l)
  let H : (L ⊗ Δ[1]) ⊗ Δ[1] ⟶ S := lift (snd _ _) (fst _ _) ≫ Ψ
  let h : L ⊗ Δ[1] ⟶ S := ι₀ ≫ H
  let ex : Δ[1] ⟶ S := lift (SSet.const x) (𝟙 _) ≫ u
  have hh₁ : ι₁ ≫ h = SSet.const x := by
    ext d l
    exact (hΨx d _ l).trans (hom₀ cx d l)
  have hh₀ : ι₀ ≫ h = d' := by
    ext d l
    exact (hΨd d _ l).trans (hom₀ d' d l)
  have hhr : h ≫ rm = SSet.const t := by
    ext d q
    exact (congrArg (fun φ : Δ[1] ⊗ (L ⊗ Δ[1]) ⟶ T => φ.app d (endSimplex d 0, q)) hΨr).trans
      (base₀ d q)
  obtain ⟨W, hW₀, hW₁, -, hWP⟩ := exists_coneTransformation H ex (by
    ext d ⟨l, s⟩
    exact hΨx d s l)
  have hgC₁ : ι₁ ≫ gC = SSet.const ((t, F.app _ x) : (T ⊗ U : SSet.{u}) _⦋0⦌) := by
    rw [comp_lift, comp_const, hC₁]
    rfl
  have hW : AreNaturallyEquivalent (coneDesc h x hh₁) (coneDesc gC (t, F.app _ x) hgC₁ ≫ J) := by
    rw [coneDesc_comp hgC₁ J]
    refine ⟨W, hW₀ h x hh₁ rfl ?_, hW₁ _ _ _ hΨ₁ ?_, hWP (fun f => IsInvertibleEdge (Edge.mk' f))
      (hinv x) fun q => ?_⟩
    · exact (congrArg (fun z => u.app _ (z, stdSimplex.obj₀Equiv.symm 0))
        (const_app_vertex x (stdSimplex.obj₀Equiv.symm 0 : (Δ[1] : SSet.{u}) _⦋0⦌))).trans
          (congrArg (fun φ : S ⟶ S => φ.app _ x) hu₀)
    · refine ((congrArg (fun z => u.app _ (z, stdSimplex.obj₀Equiv.symm 1))
        (const_app_vertex x (stdSimplex.obj₀Equiv.symm 1 : (Δ[1] : SSet.{u}) _⦋0⦌))).trans
          (congrArg (fun φ : S ⟶ S => φ.app _ x) hu₁)).trans ?_
      exact congrArg (fun z => J.app _ (z, F.app _ x)) hxt
    · obtain ⟨l, s⟩ := q
      obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective s
      fin_cases i
      · refine isInvertibleEdge_of_edge_eq (congrArg SSet.yonedaEquiv ?_) (hinv (d'.app _ l))
        ext d s
        refine Eq.trans ?_ (hΨd d s (L.map (SimplexCategory.const d.unop ⦋0⦌ 0).op l)).symm
        exact congrArg (fun z => u.app d (z, s)) (NatTrans.naturality_apply d' _ _).symm
      · refine isInvertibleEdge_of_edge_eq (congrArg SSet.yonedaEquiv ?_) (hinv x)
        ext d s
        exact (hΨx d s (L.map (SimplexCategory.const d.unop ⦋0⦌ 0).op l)).symm
  have hJF : AreNaturallyEquivalent (J ≫ F) (snd T U) := by
    have := hJE.comp_right (snd T U)
    rwa [Category.assoc, lift_snd, Category.id_comp] at this
  have hcol : IsColimitCocone (h ≫ F) (F.app _ x) := by
    have e₁ := hW.comp_right F
    have e₂ := hJF.comp_left (coneDesc gC (t, F.app _ x) hgC₁)
    rw [Category.assoc] at e₁
    have e₃ := e₁.trans_of_quasicategory e₂
    rw [coneDesc_comp hh₁ F, coneDesc_comp hgC₁ (snd T U)] at e₃
    refine (isColimitCocone_iff_of_coneDesc e₃).2 ?_
    rw [lift_snd]
    exact hCc
  -- the cone
  obtain ⟨z, hzc, hza⟩ := relativeCones.exists_hom (p := r) (L := L) (T := Δ[0])
    ((fst L Δ[0]) ▷ Δ[1] ≫ h ≫ (fibre (r ≫ p) s).ι) (SSet.const x.1)
    (by
      rw [← Category.assoc, ι₁_comp, Category.assoc, reassoc_of% hh₁, const_comp, comp_const,
        comp_const]
      rfl)
    (by
      rw [Category.assoc, Category.assoc, const_comp, comp_const, comp_const]
      refine (congrArg (fun φ => (fst L Δ[0]) ▷ Δ[1] ≫ φ ≫ (fibre p s).ι) hhr).trans ?_
      rw [const_comp, comp_const]
      exact congrArg SSet.const (congrArg Subtype.val hxt).symm)
  have hpt : ∀ (dd : SimplexCategoryᵒᵖ) (q q' : (Δ[0] : SSet.{u}).obj dd), q = q' :=
    fun ⟨⟨n⟩⟩ q q' => SSet.stdSimplex.ext q q' fun _ => Subsingleton.elim (α := Fin 1) _ _
  refine ⟨z.app _ v₀, ?_, ?_⟩
  · have hw : z ≫ toDiagrams r L = w' := by
      refine relativeDiagrams.hom_ext ?_ ?_
      · rw [diagram_comp_toDiagrams, hzc, ι₀_comp_assoc, reassoc_of% hh₀]
        ext dd ⟨l, q⟩
        exact congrArg (fun q' => (relativeDiagrams.diagram w').app dd (l, q')) (hpt dd _ _)
      · rw [base_comp_toDiagrams, hza, const_comp]
        ext dd q
        refine Eq.trans ?_ (congrArg ((relativeDiagrams.base w').app dd)
          (hpt dd ((Δ[0] : SSet.{u}).map (SimplexCategory.const dd.unop ⦋0⦌ 0).op v₀) q))
        refine Eq.trans ?_ (NatTrans.naturality_apply (relativeDiagrams.base w')
          (SimplexCategory.const dd.unop ⦋0⦌ 0).op v₀).symm
        exact congrArg (A.map _) (congrArg Subtype.val hxt)
    refine (congrArg (fun φ : Δ[0] ⟶ relativeDiagrams r L => φ.app _ v₀) hw).trans ?_
    exact (congrArg (w'.app _) (hpt _ _ _)).trans
      (SSet.yonedaEquiv.apply_symm_apply w)
  intro m' F' hF' h' x' hh' hx'
  have hap : apexAt (z.app _ v₀) = x.1 :=
    congrArg (fun φ : (Δ[0] : SSet.{u}) ⟶ M => φ.app _ v₀) hza |>.trans (const_app_vertex _ _)
  have hmm : (NDelta.pt fun _ : Fin 1 => ⦋m'⦌ : (NDelta.{u} 1) _⦋0⦌) = s := by
    rw [← (vertex_mem_fibre_iff _ _ _).1 x'.2, hx', hap]
    exact (vertex_mem_fibre_iff _ _ _).1 x.2
  obtain rfl : m' = m := congrArg (fun v => ((nerveEquiv v).unop.shape 0).len) hmm
  obtain rfl : x' = x := Subtype.ext (hx'.trans hap)
  obtain rfl : h' = h := by
    rw [← cancel_mono (fibre (r ≫ p) s).ι, hh', coneAt_app, hzc]
    ext dd q
    rfl
  obtain ⟨G, hG₁, hG₀, hG₂⟩ := id hF
  obtain ⟨G', hG'₁, hG'₀, hG'₂⟩ := id hF'
  have hFF : AreNaturallyEquivalent F F' :=
    hq.areNaturallyEquivalent_of_transformations (NDelta.lastVertexEdge.{u} m').tgt_eq hG₁ hG'₁
      (hG₀.trans hG'₀.symm) hG₂ hG'₂
  exact (isColimitCocone_comp_iff_of_areNaturallyEquivalent (Y := U) hFF hh₁).1 hcol

variable (hM : IsPresentablyLeftTensored.{w} p r) (hKs : ∀ n, Small.{w} (L.obj n))

include hM hKs

open relativeCones in
/-- **Transports of cones that are colimits at the marked last entry are again of this kind.** -/
theorem IsPresentablyLeftTensored.isUnderlyingColimit_of_isTransportEdge
    (z z' : (relativeCones r L) _⦋0⦌) (e : Edge z z') (he : IsTransportEdge p e.edge)
    (hz : IsUnderlyingColimit p z) : IsUnderlyingColimit p z' := by
  intro m' F' hF' h' x' hh' hx'
  obtain ⟨m, F, h, x, hF, hh, hx, T, hT, a, hTa⟩ :=
    hM.1.exists_action_of_isTransportEdge z z' e he hF' hh' hx'
  have := hM.1.isCoCartesianFibration.1
  have : Quasicategory (NDelta.{u} 1) := inferInstanceAs (Quasicategory (nerve _))
  simpa using hTa _ (𝟙 _) (by
    simpa using (preservesSmallColimits_iff _).1 ((hM.2.2 T hT).2 a) L hKs _ _
      (hz m F hF h x hh hx))

open relativeCones in
/-- **Small diagrams over an object of the monoidal part have cones that are colimits at the
marked last entry.** -/
theorem IsPresentablyLeftTensored.exists_isUnderlyingColimit
    (w : (relativeDiagrams r L) _⦋0⦌) :
    ∃ z, (toDiagrams r L).app _ z = w ∧ IsUnderlyingColimit p z := by
  obtain ⟨_, hpres⟩ := hM.2.1
  exact hM.1.exists_isUnderlyingColimit_of_exists w fun m F _ d' _ =>
    hpres.hasColimitsOfShape hKs (d' ≫ F)

end InfinityCat
