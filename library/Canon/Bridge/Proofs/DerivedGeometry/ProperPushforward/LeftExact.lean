import Canon.Bridge.Proofs.DerivedGeometry.ProperPushforward.ExchangeValues
import Canon.Bridge.Proofs.DerivedGeometry.ProperPushforward.Extension
import Canon.Bridge.Proofs.DerivedGeometry.ProperPushforward.SchemeInputs
import Canon.Bridge.Proofs.InfinityCat.IndCompletion.Transformations
import Canon.Lemmas.CategoryTheory.Triangulated.AmplitudeCriteria

/-!
# The pushforward of ind-coherent sheaves extends that of coherent sheaves

Let `f` be a map of schemes almost of finite type whose pushforward of quasi-coherent sheaves keeps
coherent sheaves coherent.  The extension of the latter to ind-coherent sheaves preserves small
colimits, lies over the pushforward of quasi-coherent sheaves and is left t-exact: maps into its
value at a bounded below sheaf are maps of quasi-coherent sheaves, by adjunction and since pullbacks
of coherent sheaves are approximated by coherent ones.  So the pushforward of ind-coherent sheaves
is this extension.

See more: Gaitsgory–Rozenblyum, *A study in derived algebraic geometry* I.4, 2.1.

## Main results

* `DerivedGeometry.Prestack.isContinuousLeftExact_of_extension`: the extension is left t-exact.
* `DerivedGeometry.Prestack.isIndCoherentPushforward_iff`: the pushforward is the extension.
-/

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated CategoryTheory.Triangulated
  SSet Simplicial Opposite InfinityFoundations InfinityCat Filter

noncomputable section

namespace DerivedGeometry.Prestack

variable {k : Type u} [Field k] [CharZero k] {X Y : Prestack k} {f : X ⟶ Y}
  {ΨX : (indCoherentSheaves X : SSet.{u + 1}) ⟶ (QCoh X : SSet.{u + 1})}
  {ΨY : (indCoherentSheaves Y : SSet.{u + 1}) ⟶ (QCoh Y : SSet.{u + 1})}
  {F : (indCoherentSheaves X : SSet.{u + 1}) ⟶ (indCoherentSheaves Y : SSet.{u + 1})}
  {jX : coherentSheaves X ⟶ (indCoherentSheaves X : SSet.{u + 1})}
  {jY : coherentSheaves Y ⟶ (indCoherentSheaves Y : SSet.{u + 1})}
  {fqc : (⟨(QCoh X : SSet.{u + 1}), quasicategory_qcoh X⟩ : SSet.QCat.{u + 1}) ⟶
      ⟨(QCoh Y : SSet.{u + 1}), quasicategory_qcoh Y⟩}
  {fc : coherentSheaves X ⟶ coherentSheaves Y}

/-- Let `F` preserve small colimits, lie over pushforward and be bounded below at coherent sheaves.
Maps from a coherent sheaf into its value at a bounded below sheaf are maps of quasi-coherent
sheaves. -/
theorem IsIndExtension.bijective_map_extension (hX : IsSchemeAlmostFiniteType X)
    (hY : IsSchemeAlmostFiniteType Y) (hjX : IsIndExtension jX ΨX) (hjY : IsIndExtension jY ΨY)
    (adj : InfinityCat.Adjunction (qcohPullback f) fqc) (hFc : SSet.PreservesSmallColimits.{u} F)
    (e : AreNaturallyEquivalent (ΨX ≫ fqc.hom) (F ≫ ΨY))
    (hb : ∀ a, F.app _ (jX.app _ a) ∈ boundedBelow ΨY)
    {x : (indCoherentSheaves X : SSet.{u + 1}) _⦋0⦌} (hx : x ∈ boundedBelow ΨX)
    (b : (coherentSheaves Y) _⦋0⦌) : Function.Bijective
      ((hoFunctor.map ΨY).toFunctor.map : (hoObj (jY.app _ b) ⟶ hoObj (F.app _ x)) → _) := by
  have hCX := (isStableCategory_coherentSheaves hX).1
  have hCY := (isStableCategory_coherentSheaves hY).1
  obtain ⟨hIX, hIXc, -⟩ := isStableCategory_indCoherentSheaves hX
  obtain ⟨hIY, hIYc, -⟩ := isStableCategory_indCoherentSheaves hY
  have hQX := isStableCategory_qcoh X
  have hQY := isStableCategory_qcoh Y
  have := hCX.quasicategory
  have := hCY.quasicategory
  have := hIX.quasicategory
  have := hIY.quasicategory
  have := hQX.quasicategory
  have := hQY.quasicategory
  obtain ⟨_, _, _, _, _, φC, _, hdC⟩ := exists_isTriangulated_hoFunctor _ hCX
  obtain ⟨_, _, _, _, _, φI, _, hdI⟩ := exists_isTriangulated_hoFunctor _ hIX
  obtain ⟨_, _, _, _, _, φI', _, hdI'⟩ := exists_isTriangulated_hoFunctor _ hIY
  obtain ⟨_, _, _, _, _, φQ, _, hdQ⟩ := exists_isTriangulated_hoFunctor _ hQX
  obtain ⟨_, _, _, _, _, φQ', _, hdQ'⟩ := exists_isTriangulated_hoFunctor _ hQY
  obtain ⟨_, _⟩ := exists_isTriangulated_of_preservesSmallColimits.{u, u + 1}
    (hjX.preservesSmallColimits hX) hQX.exists_zero φI φQ hIX.exists_zero
    (hasColimitsOfShape_of_isCocomplete hIXc fun _ => inferInstance) hdI hdQ
  obtain ⟨_, _⟩ := exists_isTriangulated_of_preservesSmallColimits.{u, u + 1}
    (hjY.preservesSmallColimits hY) hQY.exists_zero φI' φQ' hIY.exists_zero
    (hasColimitsOfShape_of_isCocomplete hIYc fun _ => inferInstance) hdI' hdQ'
  obtain ⟨_, _⟩ := exists_isTriangulated_of_preservesSmallColimits.{u, u + 1} hFc hIY.exists_zero
    φI φI' hIX.exists_zero (hasColimitsOfShape_of_isCocomplete hIXc fun _ => inferInstance) hdI hdI'
  have hjx := hjX.1.isRightExact fun N _ =>
    hasColimitsOfShape_of_hasFiniteColimits (hasFiniteColimits_of_stable hIX) N
  obtain ⟨_, _⟩ := exists_isTriangulated_of_preservesPushouts
    ((isRightExact_iff_isColimitCocone jX).1 hjx _)
    (fun _ hx => isZeroVertex_app_of_isRightExact hCX hIX hjx hx) φC φI hCX.exists_zero
    (hasColimitsOfShape_of_hasFiniteColimits (hasFiniteColimits_of_stable hCX) _) hdC hdI
  let Ψ := (hoFunctor.map ΨX).toFunctor
  let Ψ' := (hoFunctor.map ΨY).toFunctor
  let Fh := (hoFunctor.map F).toFunctor
  let J := (hoFunctor.map jX).toFunctor
  let L : hoFunctor.obj (QCoh Y : SSet.{u + 1}) ⥤ hoFunctor.obj (QCoh X : SSet.{u + 1}) :=
    (hoFunctor.map (underlyingPullback f)).toFunctor
  let G : hoFunctor.obj (QCoh X : SSet.{u + 1}) ⥤ hoFunctor.obj (QCoh Y : SSet.{u + 1}) :=
    (hoFunctor.map fqc.hom).toFunctor
  let adj' : L ⊣ G := adj.homotopyCategoryAdjunction
  let CX : SSet.QCat.{u + 1} := ⟨coherentSheaves X, hCX.quasicategory⟩
  let IX : SSet.QCat.{u + 1} := ⟨(indCoherentSheaves X : SSet.{u + 1}), hIX.quasicategory⟩
  let IY : SSet.QCat.{u + 1} := ⟨(indCoherentSheaves Y : SSet.{u + 1}), hIY.quasicategory⟩
  let QX : SSet.QCat.{u + 1} := ⟨(QCoh X : SSet.{u + 1}), quasicategory_qcoh X⟩
  let QY : SSet.QCat.{u + 1} := ⟨(QCoh Y : SSet.{u + 1}), quasicategory_qcoh Y⟩
  obtain ⟨θ, θ₀, θ₁, hθ⟩ := e.symm
  let e₀ : Fh ⋙ Ψ' ≅ Ψ ⋙ G := HoCat.compositeIso (C := IX) (D := QY) (B := IY) (B' := QX)
    (p := ObjectProperty.homMk F) (f := ObjectProperty.homMk ΨY) (p' := ObjectProperty.homMk ΨX)
    (f' := fqc) θ θ₀ θ₁ hθ
  refine ProperPushforward.bijective_map_obj adj' e₀ (K := fun m => ∃ a, m = J.obj a)
    (x := hoObj x) (b := hoObj (jY.app _ b)) (fun m _ => hjX.bijective_map hX hx m.as.as) ?_ ?_ ?_
    ?_ ?_
  · rintro m _ - ⟨a, rfl⟩
    exact (hjX.bijective_map hX (hjX.app_mem_boundedBelow hX a.as.as) m.as.as).2
  · intro γ
    obtain ⟨a, l, v, h⟩ := IsIndCompletion.exists_factor_of_isCompact (B := CX) (IA := IY)
      (IB := IX) (jB := ObjectProperty.homMk jX) (IP := ObjectProperty.homMk F) hjX.1
      (fun K hK p c _ hc => hFc K hK p c hc) (hjY.1.2.2.2.2.1 b) x γ
    exact ⟨J.obj a, ⟨a, rfl⟩, l, v, h⟩
  · rintro _ ⟨a, rfl⟩
    exact hjY.bijective_map hY (hb a.as.as) _
  · rintro _ ⟨a, rfl⟩
    have hTX := isTStructure_connectiveSheaves_of_hasAffineDiagonal hX.hasAffineDiagonal hX.1.2
    obtain ⟨t, hle, hge⟩ := hTX.exists_homotopy_tStructure hdQ
    let N : hoFunctor.obj (QCoh X : SSet.{u + 1}) := hoObj ((underlyingPullback f).app _ b.1)
    have hM := truncGE_pullback_mem_coherentObjects hdQ hX hY f hle (fun F => (hge F).1) b
    have hplus : ∀ y ∈ boundedBelow ΨX, t.plus (hoObj (ΨX.app _ y)) := fun y hy => by
      obtain ⟨n, hn⟩ := hjX.exists_mem_coconnectiveUpTo hX hy
      rw [SatakeTheory.DerivedFoundations.rightOrthogonal_eq hTX, ← Set.ext hge] at hn
      exact ⟨n, ⟨(coconnectiveUpTo_neg_ge_eq φQ hQX t n).subset hn⟩⟩
    obtain ⟨n, h₁, h₂⟩ := ((ProperPushforward.eventually_bijective_truncGEπ_comp t N
      (Ψ.obj (J.obj a)) (hplus _ (hjX.app_mem_boundedBelow hX a.as.as))).and
        (ProperPushforward.eventually_bijective_truncGEπ_comp t N (Ψ.obj (hoObj x))
          (hplus x hx))).exists
    let M : (coherentSheaves X) _⦋0⦌ := ⟨_, (vertex_mem_fullSubcomplex_iff _).2 (hM n)⟩
    obtain ⟨i⟩ : Nonempty (Ψ.obj (J.obj (hoObj M)) ≅ (t.truncGE n).obj N) :=
      vertexIso_app_of_areNaturallyEquivalent hjX.2.2 M
    obtain ⟨i'⟩ : Nonempty (Ψ'.obj (hoObj (jY.app _ b)) ≅ hoObj b.1) :=
      vertexIso_app_of_areNaturallyEquivalent hjY.2.2 b
    exact ⟨_, ⟨hoObj M, rfl⟩, _,
      (ProperPushforward.bijective_comp_of_iso (L.mapIso i') i h₁).2,
      ProperPushforward.bijective_comp_of_iso (L.mapIso i') i h₂⟩
  · rintro _ _ ⟨a, rfl⟩ ⟨a', rfl⟩ n v hnv
    have hJ : J.Full := full_functor_of_isFullyFaithful (C := CX) (D := IX)
      (f := ObjectProperty.homMk jX) hjX.1.2.2.2.1
    obtain ⟨n, rfl⟩ := J.map_surjective n
    obtain ⟨Z, g, h, hT⟩ := distinguished_cocone_triangle n
    obtain ⟨v', hv'⟩ := Triangle.yoneda_exact₂ _ (J.map_distinguished _ hT) v hnv
    refine ⟨J.obj Z, ⟨Z, rfl⟩, J.map g, v', ?_, hv'.symm⟩
    exact (J.map_comp _ _).symm.trans ((congrArg J.map (comp_distTriang_mor_zero₁₂ _ hT)).trans
      (J.map_zero _ _))

/-- Pullback of quasi-coherent sheaves is right t-exact. -/
theorem pullback_mem_connectiveSheaves (f : X ⟶ Y) {F : (QCoh Y : SSet.{u + 1}) _⦋0⦌}
    (hF : F ∈ connectiveSheaves Y) : (underlyingPullback f).app _ F ∈ connectiveSheaves X :=
  fun y => by
    rw [valueTuple_pullback]
    exact hF _

/-- Pushforward of quasi-coherent sheaves is left t-exact. -/
theorem app_mem_rightOrthogonal_connectiveSheaves (hX : IsSchemeAlmostFiniteType X)
    (hY : IsSchemeAlmostFiniteType Y) (adj : InfinityCat.Adjunction (qcohPullback f) fqc)
    {x : (QCoh X : SSet.{u + 1}) _⦋0⦌} (hx : x ∈ rightOrthogonal _ (connectiveSheaves X)) :
    fqc.hom.app _ x ∈ rightOrthogonal _ (connectiveSheaves Y) := by
  have hQX := isStableCategory_qcoh X
  have hQY := isStableCategory_qcoh Y
  have := hQX.quasicategory
  have := hQY.quasicategory
  obtain ⟨_, _, _, _, _, φ, _, hd⟩ := exists_isTriangulated_hoFunctor _ hQX
  obtain ⟨_, _, _, _, _, φ', _, hd'⟩ := exists_isTriangulated_hoFunctor _ hQY
  obtain ⟨_, _⟩ := exists_isTriangulated_of_preservesSmallColimits.{u, u + 1}
    (preservesSmallColimits_underlyingPullback_field f) hQX.exists_zero φ' φ hQY.exists_zero
    (hasColimitsOfShape_of_isCocomplete (isCocomplete_qcoh Y) fun _ => inferInstance) hd' hd
  obtain ⟨t, hle, hge⟩ := (isTStructure_connectiveSheaves hX).exists_homotopy_tStructure hd
  obtain ⟨t', hle', hge'⟩ := (isTStructure_connectiveSheaves hY).exists_homotopy_tStructure hd'
  let L : hoFunctor.obj (QCoh Y : SSet.{u + 1}) ⥤ hoFunctor.obj (QCoh X : SSet.{u + 1}) :=
    (hoFunctor.map (underlyingPullback f)).toFunctor
  let G : hoFunctor.obj (QCoh X : SSet.{u + 1}) ⥤ hoFunctor.obj (QCoh Y : SSet.{u + 1}) :=
    (hoFunctor.map fqc.hom).toFunctor
  let adj' : L ⊣ G := adj.homotopyCategoryAdjunction
  have := adj'.right_adjoint_additive
  have : t.IsGE (hoObj x) 0 := ⟨(hge x).2 hx⟩
  have h := t.isGE_obj_of_adjunction t' adj' 0 (fun N m hN => ?_) (hoObj x) 0
  · rw [sub_zero] at h
    exact (hge' _).1 h.ge
  · rw [add_zero, ← t.isLE_shift_iff (L.obj N) m m 0]
    have : t.IsLE ((shiftFunctor _ m ⋙ L).obj N) 0 := ⟨(hle _).2 (pullback_mem_connectiveSheaves f
      ((hle' _).1 (t'.le_shift m m 0 (add_zero m) N hN.le)))⟩
    exact t.isLE_of_iso ((L.commShiftIso m).app N) 0

/-- An Ind-completion of the coherent sheaves has an ind-extension of their inclusion. -/
theorem exists_isIndExtension (hX : IsSchemeAlmostFiniteType X) (hjX : IsIndCompletion.{u} jX) :
    ∃ Ψ, IsIndExtension jX Ψ := by
  obtain ⟨-, -, hs, S, _, hS⟩ := isStableCategory_coherentSheaves hX
  have := hjX.fst
  have := (isStableCategory_qcoh X).quasicategory
  obtain ⟨A, _, φ, hφ⟩ := exists_small_model hs S hS
  exact (hjX.exists_isFilteredExtension hφ (fun K hK _ p => isCocomplete_qcoh X K hK p)
    (coherentSheavesIncl X)).imp fun _ h => ⟨hjX, h⟩

/-- **A functor over pushforward is left t-exact** if it preserves small colimits and is bounded
below at coherent sheaves. -/
theorem isContinuousLeftExact_of_boundedBelow (hX : IsSchemeAlmostFiniteType X)
    (hY : IsSchemeAlmostFiniteType Y) (hjX : IsIndExtension jX ΨX) (hjY : IsIndExtension jY ΨY)
    (adj : InfinityCat.Adjunction (qcohPullback f) fqc) (hFc : SSet.PreservesSmallColimits.{u} F)
    (e : AreNaturallyEquivalent (ΨX ≫ fqc.hom) (F ≫ ΨY))
    (hb : ∀ a, F.app _ (jX.app _ a) ∈ boundedBelow ΨY) : IsContinuousLeftExact ΨX ΨY F := by
  have hCY := (isStableCategory_coherentSheaves hY).1
  have hIY := isStableCategory_indCoherentSheaves hY
  have := (isStableCategory_indCoherentSheaves hX).1.quasicategory
  have := hIY.1.quasicategory
  have := quasicategory_qcoh X
  have := quasicategory_qcoh Y
  refine ⟨hFc, fun x hx => ?_⟩
  obtain ⟨hTX, hexX, -⟩ := hjX.isTStructure hX
  obtain ⟨hTY, hexY, heqY⟩ := hjY.isTStructure hY
  have h₀ {C : SSet.{u + 1}} {Q : Set (C _⦋0⦌)} {x : C _⦋0⦌} (hx : x ∈ Q) :
      x ∈ coconnectiveUpTo C Q (-0) := ⟨x, hx, ⟨Iso.refl _⟩⟩
  obtain ⟨y, hy, ⟨i⟩⟩ := hjY.1.mem_coconnectiveUpTo hCY hTY (isTStructure_connectiveSheaves hY) hexY
    heqY (hjY.preservesSmallColimits hY) hIY.2.1 (n := 0)
    (fun b => hjX.bijective_map_extension hX hY hjY adj hFc e hb (Set.mem_iUnion.2 ⟨0, h₀ hx⟩) b)
      (h₀ ((isTStructure_connectiveSheaves hY).coconnective_of_iso
        (vertexIso_app_of_areNaturallyEquivalent e x)
          (app_mem_rightOrthogonal_connectiveSheaves hX hY adj (hexX.2 x hx))))
  exact hTY.coconnective_of_iso ⟨i⟩ hy

/-- **The extension of the pushforward of coherent sheaves is the pushforward of ind-coherent
ones**: it is left t-exact and lies over the pushforward of quasi-coherent sheaves. -/
theorem isContinuousLeftExact_of_extension (hX : IsSchemeAlmostFiniteType X)
    (hY : IsSchemeAlmostFiniteType Y) (hjX : IsIndExtension jX ΨX) (hjY : IsIndExtension jY ΨY)
    (adj : InfinityCat.Adjunction (qcohPullback f) fqc)
    (hfc : fc ≫ coherentSheavesIncl Y = coherentSheavesIncl X ≫ fqc.hom)
    (hF : IsFilteredExtension.{u} jX (fc ≫ jY) F) :
    IsContinuousLeftExact ΨX ΨY F ∧ AreNaturallyEquivalent (ΨX ≫ fqc.hom) (F ≫ ΨY) := by
  obtain ⟨hCX, -, hsX, S, _, hS⟩ := isStableCategory_coherentSheaves hX
  have hCY := (isStableCategory_coherentSheaves hY).1
  have hIX := isStableCategory_indCoherentSheaves hX
  have hIY := isStableCategory_indCoherentSheaves hY
  have := hCX.quasicategory
  have := hIX.1.quasicategory
  have := hIY.1.quasicategory
  have := quasicategory_qcoh X
  have := quasicategory_qcoh Y
  obtain ⟨⟨G, ⟨A⟩⟩, -⟩ := exists_cocontinuous_rightAdjoint
    (IX := ⟨(indCoherentSheaves X : SSet.{u + 1}), hIX.1.quasicategory⟩)
    (IY := ⟨(indCoherentSheaves Y : SSet.{u + 1}), hIY.1.quasicategory⟩)
    (Ff := ObjectProperty.homMk F) hX hY hjX.1 hjY.1 adj hfc hF
  have hFc : SSet.PreservesSmallColimits.{u} F := fun _ _ _ _ hc => A.mapsToColimit hc
  have hfqc := preservesSmallColimits_of_schemes hX hY adj
  have e : AreNaturallyEquivalent (ΨX ≫ fqc.hom) (F ≫ ΨY) := by
    refine IsIndCompletion.areNaturallyEquivalent_of_comp (A := ⟨_, hCX.quasicategory⟩)
      (T := ⟨_, hIX.1.quasicategory⟩) (E := ⟨_, quasicategory_qcoh Y⟩)
      (j := ObjectProperty.homMk jX) hjX.1 hsX S hS (fun K hK _ p => isCocomplete_qcoh Y K hK p)
      (hjX.2.1.comp fun K hK p c _ hc => hfqc K hK p c hc) (hF.1.comp hjY.2.1) ?_
    have e₁ := hjX.2.2.comp_right fqc.hom
    rw [← hfc] at e₁
    exact e₁.trans ((hjY.2.2.symm.comp_left fc).trans (hF.2.symm.comp_right ΨY))
  exact ⟨isContinuousLeftExact_of_boundedBelow hX hY hjX hjY adj hFc e fun a =>
    mem_boundedBelow_of_iso hY (vertexIso_app_of_areNaturallyEquivalent hF.2 a).some.symm
      (hjY.app_mem_boundedBelow hY (fc.app _ a)), e⟩

/-- **The pushforward of ind-coherent sheaves does not depend on the choices** of the functors to
quasi-coherent sheaves and of the pushforward of these. -/
theorem IsIndCoherentPushforward.isContinuousLeftExact (h : IsIndCoherentPushforward f jX jY F)
    (hX : IsSchemeAlmostFiniteType X) (hY : IsSchemeAlmostFiniteType Y) (hjX : IsIndExtension jX ΨX)
    (hjY : IsIndExtension jY ΨY) (adj : InfinityCat.Adjunction (qcohPullback f) fqc) :
    IsContinuousLeftExact ΨX ΨY F ∧ AreNaturallyEquivalent (ΨX ≫ fqc.hom) (F ≫ ΨY) := by
  obtain ⟨ΨX', ΨY', hjX', hjY', fqc', ⟨adj'⟩, hF, e⟩ := h
  have := quasicategory_qcoh X
  have := quasicategory_qcoh Y
  refine ⟨⟨hF.1, ?_⟩, ((hjX.areNaturallyEquivalent hjX' hX).comp_right fqc.hom).trans
    (((adj.areNaturallyEquivalent_right adj' (areNaturallyEquivalent_refl _)).comp_left ΨX').trans
      (e.trans ((hjY'.areNaturallyEquivalent hjY hY).comp_left F)))⟩
  rw [hjX.setOf_app_mem_connectiveSheaves hjX' hX, hjY.setOf_app_mem_connectiveSheaves hjY' hY]
  exact hF.2

/-- **The pushforward of ind-coherent sheaves is the extension of that of coherent sheaves**, when
pushforward keeps these coherent. -/
theorem isIndCoherentPushforward_iff (hX : IsSchemeAlmostFiniteType X)
    (hY : IsSchemeAlmostFiniteType Y) (hjX : IsIndCompletion.{u} jX) (hjY : IsIndCompletion.{u} jY)
    (adj : InfinityCat.Adjunction (qcohPullback f) fqc)
    (hfc : fc ≫ coherentSheavesIncl Y = coherentSheavesIncl X ≫ fqc.hom) :
    IsIndCoherentPushforward f jX jY F ↔ IsFilteredExtension.{u} jX (fc ≫ jY) F := by
  obtain ⟨ΨX, hΨX⟩ := exists_isIndExtension hX hjX
  obtain ⟨ΨY, hΨY⟩ := exists_isIndExtension hY hjY
  refine ⟨fun h => ?_, fun h => ⟨ΨX, ΨY, hΨX, hΨY, fqc, ⟨adj⟩,
    isContinuousLeftExact_of_extension hX hY hΨX hΨY adj hfc h⟩⟩
  obtain ⟨hF, e⟩ := h.isContinuousLeftExact hX hY hΨX hΨY adj
  exact hF.isFilteredExtension hX hY hΨX hΨY e hfc

end DerivedGeometry.Prestack

end
