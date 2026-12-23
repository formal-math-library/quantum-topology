import Canon.Bridge.Proofs.HigherCat.Duals.Reflect
import Canon.HigherCat.Gamma.Witnesses.IsoNerveArrow
import Canon.Lemmas.HigherCat.AdjunctionNamed
import Canon.Lemmas.HigherCat.SegalSpaceInvariance

/-!
# Units and counits of adjunctions along fully faithful rows

A map of bisimplicial spaces with Segal rows that is bijective on the classes of arrows of the
rows `1` and `2` reflects adjunctions together with their units and counits.  Moving the 4-simplex
of an adjunction along a path keeps the components of the arrows underlying its unit and counit.

## Main definitions and results

* `CobordismGeneral.Algebras.edgeClass_map`: maps act on components of underlying arrows.
* `CobordismGeneral.Algebras.ReflectsArrows`: bijectivity on classes and reflection of composites.
* `CobordismGeneral.Algebras.exists_unitCounitCellOf_of_map`: reflection.
* `CobordismGeneral.Algebras.exists_unitCounitCellOf_of_π₀_eq`: invariance under paths.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat
  HigherCat.Bridge

noncomputable section

namespace CobordismGeneral.Algebras

section Underlying

variable {X X' : SimplicialObject SSet.{u}}

/-- A map of simplicial spaces sends underlying arrows to underlying arrows. -/
theorem edgeClass_map (φ : X ⟶ X') (u : HoArrow X) :
    HoArrow.edgeClass (u.map φ) = SSet.mapπ₀ (φ.app (op ⦋1⦌)) (HoArrow.edgeClass u) := by
  obtain ⟨x, y, c⟩ := u
  obtain ⟨c, rfl⟩ := c.mk_surjective
  simp only [HoArrow.edgeClass, HoArrow.map, SSet.mapπ₀_mk]
  exact congrArg SSet.π₀.mk (congrArg (fun k : mapSpace X x y ⟶ X' _⦋1⦌ => k.app (op ⦋0⦌) c)
    (hoPullback.map_fst _ _ _ _ _))

/-- Two maps of simplicial spaces that agree on components of arrows agree on underlying
arrows. -/
theorem edgeClass_map_eq_of_mapπ₀_eq {φ ψ : X ⟶ X'}
    (h : SSet.mapπ₀ (φ.app (op ⦋1⦌)) = SSet.mapπ₀ (ψ.app (op ⦋1⦌))) (u : HoArrow X) :
    HoArrow.edgeClass (u.map φ) = HoArrow.edgeClass (u.map ψ) := by
  rw [edgeClass_map, edgeClass_map, h]

/-- A map of simplicial spaces is bijective on the classes of arrows with given ends and reflects
composites of composable classes. -/
structure ReflectsArrows (φ : X ⟶ X') : Prop where
  bijective : ∀ x y, Function.Bijective (SSet.mapπ₀ (mapSpace.map φ x y))
  isComposite : ∀ {u v w : HoArrow X}, u.tgt = v.src → w.src = u.src → w.tgt = v.tgt →
    HoArrow.IsComposite (u.map φ) (v.map φ) (w.map φ) → HoArrow.IsComposite u v w

namespace ReflectsArrows

variable {φ : X ⟶ X'}

/-- An arrow between images of two points is the image of an arrow between the points. -/
theorem exists_lift (hφ : ReflectsArrows φ) (u : HoArrow X') {x y : (X _⦋0⦌) _⦋0⦌}
    (hs : u.src = (φ.app (op ⦋0⦌)).app (op ⦋0⦌) x)
    (ht : u.tgt = (φ.app (op ⦋0⦌)).app (op ⦋0⦌) y) :
    ∃ v : HoArrow X, v.src = x ∧ v.tgt = y ∧ v.map φ = u := by
  obtain ⟨a, b, c⟩ := u
  change a = _ at hs
  change b = _ at ht
  subst hs ht
  obtain ⟨c', rfl⟩ := (hφ.bijective x y).2 c
  exact ⟨⟨x, y, c'⟩, rfl, rfl, rfl⟩

/-- Arrows with the same ends and the same image are equal. -/
theorem eq_of_map_eq (hφ : ReflectsArrows φ) {u v : HoArrow X} (hs : u.src = v.src)
    (ht : u.tgt = v.tgt) (h : u.map φ = v.map φ) : u = v := by
  obtain ⟨x, y, c⟩ := u
  obtain ⟨x', y', c'⟩ := v
  change x = x' at hs
  change y = y' at ht
  subst hs ht
  have h' := eq_of_heq (Sigma.mk.inj (eq_of_heq (Sigma.mk.inj h).2)).2
  obtain rfl : c = c' := (hφ.bijective x y).1 h'
  rfl

/-- An arrow with image an identity is an identity. -/
theorem eq_id_of_map (hφ : ReflectsArrows φ) {u : HoArrow X} {x : (X _⦋0⦌) _⦋0⦌} (hs : u.src = x)
    (ht : u.tgt = x) (h : u.map φ = HoArrow.id ((φ.app (op ⦋0⦌)).app (op ⦋0⦌) x)) :
    u = HoArrow.id x :=
  hφ.eq_of_map_eq hs ht (h.trans (HoArrow.map_id_arrow φ x).symm)

/-- A levelwise weak equivalence of simplicial spaces with Kan levels reflects arrows. -/
theorem of_isWeakEquivalence (hX : ∀ m, SSet.KanComplex (X.obj m))
    (hX' : ∀ m, SSet.KanComplex (X'.obj m)) (hφ : ∀ m, IsWeakEquivalence (φ.app m)) :
    ReflectsArrows φ where
  bijective := mapSpace.bijective_mapπ₀_map φ hX hX' hφ
  isComposite h₁ h₂ h₃ h := HoArrow.IsComposite.of_map φ hX hX' hφ h₁ h₂ h₃ h

/-- Between Segal spaces, bijectivity on classes of arrows suffices. -/
theorem of_isSegalSpace (hX : IsSegalSpace X) (hX' : IsSegalSpace X')
    (hφ : ∀ x y, Function.Bijective (SSet.mapπ₀ (mapSpace.map φ x y))) : ReflectsArrows φ where
  bijective := hφ
  isComposite {u v w} h₁ h₂ h₃ h := by
    obtain ⟨x, y, a⟩ := u
    obtain ⟨y', z, b⟩ := v
    obtain ⟨x', z', c⟩ := w
    change y = y' at h₁
    change x' = x at h₂
    change z' = z at h₃
    subst x' y' z'
    obtain ⟨c', hc', -⟩ := existsUnique_isComposite_of_isSegalSpace X hX a b
    have h' : HoArrow.IsComposite (X := X) ⟨x, y, a⟩ ⟨y, z, b⟩ ⟨x, z, c'⟩ :=
      ⟨x, y, z, a, b, c', hc', rfl, rfl, rfl⟩
    have e := (h'.map φ).unique_of_isSegalSpace hX' h
    obtain rfl : c' = c := (hφ x z).1 (eq_of_heq (Sigma.mk.inj (eq_of_heq (Sigma.mk.inj e).2)).2)
    exact h'

end ReflectsArrows

end Underlying

variable {Y Y' : SimplicialObject (SimplicialObject SSet.{u})} (φ : Y ⟶ Y')

/-- A map that reflects arrows in the rows `1` and `2` reflects adjunctions, the unit and the
counit being images of those found. -/
theorem exists_unitCounitCellOf_of_map (h₁ : ReflectsArrows (φ.app (op ⦋1⦌)))
    (h₂ : ReflectsArrows (φ.app (op ⦋2⦌))) {ω : ((Y _⦋4⦌) _⦋0⦌) _⦋0⦌}
    {η' ε' : HoArrow (Y' _⦋1⦌)}
    (h : UnitCounitCellOf Y' (((φ.app (op ⦋4⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) ω) η' ε') :
    ∃ η ε : HoArrow (Y _⦋1⦌), UnitCounitCellOf Y ω η ε ∧ η.map (φ.app (op ⦋1⦌)) = η' ∧
      ε.map (φ.app (op ⦋1⦌)) = ε' := by
  obtain ⟨T₁, T₂, η₂, ε₂, lη₀, εl₀, ηr₀, rε₀, hTs, hTt, hT, hT', hηs, hηt, hεs, hεt, hη, hε,
    ⟨C₀, hCs, hCt, hC2, hC0, hC1⟩, ⟨D₀, hDs, hDt, hD2, hD0, hD1⟩, ⟨A₀, hAs, hAt, hA2, hA0, hA1⟩,
    ⟨B₀, hBs, hBt, hB2, hB0, hB1⟩, ⟨z₁, hz, hz'⟩, ⟨z₂, hw, hw'⟩⟩ := h
  simp only [triangleOf_map] at hTs hTt hCs hCt hDs hDt hAs hAt hBs hBt
  simp only [edgeOf_map] at hC2 hD0 hA0 hB2 hz' hw'
  obtain ⟨A, Aa, Az, rfl⟩ := h₂.exists_lift A₀ hAs hAt
  obtain ⟨B, Ba, Bz, rfl⟩ := h₂.exists_lift B₀ hBs hBt
  obtain ⟨C, Ca, Cz, rfl⟩ := h₂.exists_lift C₀ hCs hCt
  obtain ⟨D, Da, Dz, rfl⟩ := h₂.exists_lift D₀ hDs hDt
  obtain ⟨T, Ta, Tz, rfl⟩ := h₂.exists_lift T₁ hTs hTt
  obtain ⟨T', Ua, Uz, rfl⟩ := h₂.exists_lift T₂
    (x := triangleOf Y ω 2 3 4) (y := triangleOf Y ω 0 1 2)
    (hT.endpoints.1.symm.trans hTt) (hT'.endpoints.1.trans hTs)
  have hδ : ∀ (u : HoArrow (Y _⦋2⦌)) (i : Fin 3),
      (u.map (φ.app (op ⦋2⦌))).map (Y'.δ i) = (u.map (Y.δ i)).map (φ.app (op ⦋1⦌)) :=
    fun u i => HoArrow.map_map_op φ (SimplexCategory.δ i) u
  have hσ : ∀ u : HoArrow (Y _⦋1⦌),
      ((u.map (φ.app (op ⦋1⦌))).map (Y'.δ 1)).map (Y'.σ 0) =
        ((u.map (Y.δ 1)).map (Y.σ 0)).map (φ.app (op ⦋1⦌)) := fun u =>
    (congrArg (HoArrow.map (Y'.σ 0)) (HoArrow.map_map_op φ (SimplexCategory.δ 1) u :
      (u.map (φ.app (op ⦋1⦌))).map (Y'.δ 1) = (u.map (Y.δ 1)).map (φ.app (op ⦋0⦌)))).trans
      (HoArrow.map_map_op φ (SimplexCategory.σ 0) _)
  subst hC0 hC1 hD2 hD1 hA2 hA1 hB0 hB1
  rw [hδ] at hC2 hD0 hA0 hB2
  simp only [hδ, hσ] at hη hε hz hz' hw hw'
  obtain ⟨z, za, zz, rfl⟩ := h₁.exists_lift z₁
    (x := edgeOf Y ω 3 4) (y := edgeOf Y ω 1 2)
    (by
      rw [hz.endpoints.2.1, HoArrow.src_map, HoArrow.src_map, Aa,
        δ_one_triangleOf ω (by decide) (by decide)])
    (by
      rw [hz.endpoints.2.2, HoArrow.tgt_map, HoArrow.tgt_map, Bz,
        δ_one_triangleOf ω (by decide) (by decide)])
  obtain ⟨w, wa, wz, rfl⟩ := h₁.exists_lift z₂
    (x := edgeOf Y ω 0 1) (y := edgeOf Y ω 2 3)
    (by
      rw [hw.endpoints.2.1, HoArrow.src_map, HoArrow.src_map, Ca,
        δ_one_triangleOf ω (by decide) (by decide)])
    (by
      rw [hw.endpoints.2.2, HoArrow.tgt_map, HoArrow.tgt_map, Dz,
        δ_one_triangleOf ω (by decide) (by decide)])
  rw [← HoArrow.map_id_arrow] at hz' hw'
  rw [HoArrow.src_map, ← HoArrow.map_id_arrow] at hT
  rw [HoArrow.tgt_map, ← HoArrow.map_id_arrow] at hT'
  refine ⟨C.map (Y.δ 0), D.map (Y.δ 2), ⟨T, T', A.map (Y.δ 2), B.map (Y.δ 0), A.map (Y.δ 1),
    B.map (Y.δ 1), C.map (Y.δ 1), D.map (Y.δ 1), Ta, Tz,
    h₂.isComposite (Tz.trans Ua.symm) (HoArrow.src_id _)
      ((HoArrow.tgt_id _).trans (Ta.trans Uz.symm)) hT,
    h₂.isComposite (Uz.trans Ta.symm) ((HoArrow.src_id _).trans (Tz.trans Ua.symm))
      (HoArrow.tgt_id _) hT',
    ?_, ?_, ?_, ?_, h₁.isComposite ?_ ?_ ?_ hη, h₁.isComposite ?_ ?_ ?_ hε,
    ⟨C, Ca, Cz, h₁.eq_id_of_map ?_ ?_ hC2, rfl, rfl⟩,
    ⟨D, Da, Dz, rfl, h₁.eq_id_of_map ?_ ?_ hD0, rfl⟩,
    ⟨A, Aa, Az, rfl, h₁.eq_id_of_map ?_ ?_ hA0, rfl⟩,
    ⟨B, Ba, Bz, h₁.eq_id_of_map ?_ ?_ hB2, rfl, rfl⟩,
    ⟨z, h₁.isComposite ?_ ?_ ?_ hz, h₁.isComposite ?_ ?_ ?_ hz'⟩,
    ⟨w, h₁.isComposite ?_ ?_ ?_ hw, h₁.isComposite ?_ ?_ ?_ hw'⟩⟩, (hδ C 0).symm, (hδ D 2).symm⟩
  all_goals simp (disch := decide) only [HoArrow.src_map, HoArrow.tgt_map, HoArrow.src_id,
      HoArrow.tgt_id,
      Aa, Az, Ba, Bz, Ca, Cz, Da, Dz, Ta, Tz, Ua, Uz, za, zz, wa, wz, δ_zero_triangleOf,
      δ_one_triangleOf, δ_two_triangleOf]
  · exact (congrArg (fun e => ((Y.σ 0).app (op ⦋0⦌)).app (op ⦋0⦌)
      (((Y.δ 1).app (op ⦋0⦌)).app (op ⦋0⦌) e))
        (δ_zero_triangleOf ω (by decide) (by decide))).trans (σ_zero_δ_one_edgeOf ω 1 2)
  · exact ((congrArg (fun e => ((Y.σ 0).app (op ⦋0⦌)).app (op ⦋0⦌)
      (((Y.δ 1).app (op ⦋0⦌)).app (op ⦋0⦌) e))
        (δ_zero_triangleOf ω (by decide) (by decide))).trans (σ_zero_δ_one_edgeOf ω 3 4)).symm

/-- Moving the 4-simplex of an adjunction along a path keeps the components underlying the unit
and the counit. -/
theorem exists_unitCounitCellOf_of_π₀_eq (hY : ∀ a b, SSet.KanComplex ((Y.obj a).obj b))
    {ω ω' : ((Y _⦋4⦌) _⦋0⦌) _⦋0⦌} (h : SSet.π₀.mk ω = SSet.π₀.mk ω') {η ε : HoArrow (Y _⦋1⦌)}
    (hω : UnitCounitCellOf Y ω η ε) :
    ∃ η' ε', UnitCounitCellOf Y ω' η' ε' ∧ HoArrow.edgeClass η' = HoArrow.edgeClass η ∧
      HoArrow.edgeClass ε' = HoArrow.edgeClass ε := by
  have := hY (op ⦋4⦌) (op ⦋0⦌)
  obtain ⟨c, h₀, h₁⟩ :=
    (pathSpace.exists_hom_iff_nonempty_edge ω ω').2 (nonempty_edge_of_π₀_mk_eq _ h)
  let γ : (((pathBisimplicial Y) _⦋4⦌) _⦋0⦌) _⦋0⦌ := SSet.yonedaEquiv c
  have e₀ : (((pathBisimplicial.ev Y 0).app (op ⦋4⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) γ = ω :=
    (SSet.yonedaEquiv_comp _ _).symm.trans
      ((congrArg SSet.yonedaEquiv h₀).trans (SSet.yonedaEquiv_const ω))
  have e₁ : (((pathBisimplicial.ev Y 1).app (op ⦋4⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) γ = ω' :=
    (SSet.yonedaEquiv_comp _ _).symm.trans
      ((congrArg SSet.yonedaEquiv h₁).trans (SSet.yonedaEquiv_const ω'))
  have kP : ∀ a b, SSet.KanComplex (((pathBisimplicial Y).obj a).obj b) := fun a b => by
    have := hY a b
    exact kanComplex_pathSpace _
  have rows : ∀ a, ReflectsArrows ((pathBisimplicial.ev Y 0).app a) := fun a =>
    .of_isWeakEquivalence (kP a) (hY a) fun b => by
      have := hY a b
      exact isWeakEquivalence_pathSpace_ev _ 0
  subst e₀
  obtain ⟨η₀, ε₀, hγ, rfl, rfl⟩ :=
    exists_unitCounitCellOf_of_map (pathBisimplicial.ev Y 0) (rows _) (rows _) hω
  have agree : ∀ z : SSet.π₀ (((pathBisimplicial Y).obj (op ⦋1⦌)) _⦋1⦌),
      SSet.mapπ₀ (((pathBisimplicial.ev Y 1).app (op ⦋1⦌)).app (op ⦋1⦌)) z =
        SSet.mapπ₀ (((pathBisimplicial.ev Y 0).app (op ⦋1⦌)).app (op ⦋1⦌)) z := fun z => by
    have := hY (op ⦋1⦌) (op ⦋1⦌)
    obtain ⟨p, rfl⟩ := z.mk_surjective
    simp only [SSet.mapπ₀_mk]
    have hc : ∀ i : Fin 2, SSet.yonedaEquiv.symm p ≫ pathSpace.ev _ i =
        SSet.const ((pathSpace.ev ((Y.obj (op ⦋1⦌)).obj (op ⦋1⦌)) i).app (op ⦋0⦌) p) := fun i =>
      SSet.yonedaEquiv.injective (((SSet.yonedaEquiv_comp _ _).trans (congrArg
        ((pathSpace.ev _ i).app (op ⦋0⦌)) (Equiv.apply_symm_apply _ p))).trans
          (SSet.yonedaEquiv_const _).symm)
    obtain ⟨e⟩ := (pathSpace.exists_hom_iff_nonempty_edge _ _).1
      ⟨SSet.yonedaEquiv.symm p, hc 0, hc 1⟩
    exact (SSet.π₀.sound e).symm
  refine ⟨_, _, e₁ ▸ hγ.map (pathBisimplicial.ev Y 1), ?_, ?_⟩ <;>
    exact edgeClass_map_eq_of_mapπ₀_eq (funext agree) _

end CobordismGeneral.Algebras
