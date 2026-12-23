import Canon.Bridge.Proofs.HigherCat.PointedMorita.Base.ChainLifts
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Formal.PathNaturality
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Induction.Cartesian
import Canon.Lemmas.HigherCat.SegalComposition

/-!
# Lifts of triangles with pinned middle vertex

If every edge over the long side of a triangle of the base comes from a triangle with a property,
then so does every pinned one: the lifted triangle is pinned at its first and last vertices and
its image also at its middle one, compatibly with the given pins up to invertible cells.

## Main results

* `FusionFieldTheory.CosliceTwo.exists_point_lift_hoPullback_map`: surjectivity on components of
  a homotopy fibre product of squares.
* `FusionFieldTheory.CosliceTwo.exists_pinned_triangle_lift`: **lifts of pinned triangles.**
-/

universe u

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  HomotopicalAlgebra SSet.modelCategoryQuillen
open HigherCat HigherCat.Bridge

namespace FusionFieldTheory.CosliceTwo

section Squares

variable {X Y Z X₀ X₁ X₂ Y₀ Y₁ Y₂ Z₀ Z₁ Z₂ : SSet.{u}} {f : X ⟶ Z} {g : Y ⟶ Z} {f₀ : X₀ ⟶ Z₀}
  {g₀ : Y₀ ⟶ Z₀} {f₁ : X₁ ⟶ Z₁} {g₁ : Y₁ ⟶ Z₁} {f₂ : X₂ ⟶ Z₂} {g₂ : Y₂ ⟶ Z₂}
  {a₁ : X₁ ⟶ X₀} {b₁ : Y₁ ⟶ Y₀} {c₁ : Z₁ ⟶ Z₀} {a₂ : X₂ ⟶ X₀} {b₂ : Y₂ ⟶ Y₀} {c₂ : Z₂ ⟶ Z₀}
  {p₁ : X ⟶ X₁} {p₂ : X ⟶ X₂} {q₁ : Y ⟶ Y₁} {q₂ : Y ⟶ Y₂} {r₁ : Z ⟶ Z₁} {r₂ : Z ⟶ Z₂}

/-- A map of homotopy fibre products of squares is surjective on components, over a property of
the points of the first corner, when that corner's square is and the other two are homotopy
pullbacks. -/
theorem exists_point_lift_hoPullback_map
    [SSet.KanComplex X] [SSet.KanComplex Y] [SSet.KanComplex Z] [SSet.KanComplex X₀]
    [SSet.KanComplex Y₀] [SSet.KanComplex Z₀] [SSet.KanComplex X₁] [SSet.KanComplex Y₁]
    [SSet.KanComplex Z₁] [SSet.KanComplex X₂] [SSet.KanComplex Y₂] [SSet.KanComplex Z₂]
    (hp₁ : f ≫ r₁ = p₁ ≫ f₁) (hq₁ : g ≫ r₁ = q₁ ≫ g₁)
    (hp₂ : f ≫ r₂ = p₂ ≫ f₂) (hq₂ : g ≫ r₂ = q₂ ≫ g₂)
    (hf₁ : f₁ ≫ c₁ = a₁ ≫ f₀) (hg₁ : g₁ ≫ c₁ = b₁ ≫ g₀)
    (hf₂ : f₂ ≫ c₂ = a₂ ≫ f₀) (hg₂ : g₂ ≫ c₂ = b₂ ≫ g₀)
    {wX : p₁ ≫ a₁ = p₂ ≫ a₂} {wY : q₁ ≫ b₁ = q₂ ≫ b₂} {wZ : r₁ ≫ c₁ = r₂ ≫ c₂}
    (P : X _⦋0⦌ → Prop) (hP : ∀ x x', SSet.π₀.mk x = SSet.π₀.mk x' → P x → P x')
    (hX : ∀ p : (hoPullback a₁ a₂) _⦋0⦌, ∃ x, P x ∧
      SSet.π₀.mk ((hoPullback.lift wX).app (op ⦋0⦌) x) = SSet.π₀.mk p)
    (hY : IsWeakEquivalence (hoPullback.lift wY)) (hZ : IsWeakEquivalence (hoPullback.lift wZ))
    (w : hoPullback.map p₁ q₁ r₁ hp₁ hq₁ ≫ hoPullback.map a₁ b₁ c₁ hf₁ hg₁ =
      hoPullback.map p₂ q₂ r₂ hp₂ hq₂ ≫ hoPullback.map a₂ b₂ c₂ hf₂ hg₂)
    (q : (hoPullback (hoPullback.map a₁ b₁ c₁ hf₁ hg₁) (hoPullback.map a₂ b₂ c₂ hf₂ hg₂)) _⦋0⦌) :
    ∃ h : (hoPullback f g) _⦋0⦌, P ((hoPullback.fst f g).app (op ⦋0⦌) h) ∧
      SSet.π₀.mk ((hoPullback.lift w).app (op ⦋0⦌) h) = SSet.π₀.mk q := by
  have := kanComplex_hoPullback a₁ a₂
  have := kanComplex_hoPullback b₁ b₂
  have := kanComplex_hoPullback c₁ c₂
  let F := hoPullback.map f₁ f₂ f₀ hf₁.symm hf₂.symm
  let G := hoPullback.map g₁ g₂ g₀ hg₁.symm hg₂.symm
  have h₁ : f ≫ hoPullback.lift wZ = hoPullback.lift wX ≫ F := by
    rw [hoPullback.lift_map, hoPullback.comp_lift]
    exact hoPullback.lift_congr _ hp₁ hp₂
  have h₂ : g ≫ hoPullback.lift wZ = hoPullback.lift wY ≫ G := by
    rw [hoPullback.lift_map, hoPullback.comp_lift]
    exact hoPullback.lift_congr _ hq₁ hq₂
  let M := hoPullback.map (f' := F) (g' := G) (hoPullback.lift wX) (hoPullback.lift wY)
    (hoPullback.lift wZ) h₁ h₂
  let I := hoPullback.interchange hf₁ hg₁ hf₂ hg₂ hf₁.symm hf₂.symm hg₁.symm hg₂.symm
  have hI : hoPullback.lift w ≫ I = M :=
    hoPullback.lift_interchange hf₁ hg₁ hf₂ hg₂ hf₁.symm hf₂.symm hg₁.symm hg₂.symm hp₁ hq₁
      hp₂ hq₂ wX wY wZ w h₁ h₂
  let q' := I.app (op ⦋0⦌) q
  -- replace the first projection by a point of the corner
  obtain ⟨x, hx, hx'⟩ := hX ((hoPullback.fst F G).app (op ⦋0⦌) q')
  obtain ⟨Q, hQ₁, hQ₂, hQ⟩ := exists_point_of_π₀_eq (SSet.const q' : Δ[0] ⟶ hoPullback F G)
    ((hoPullback.lift wX).app (op ⦋0⦌) x) ((hoPullback.snd F G).app (op ⦋0⦌) q')
    (by rw [SSet.const_comp, SSet.yonedaEquiv_const, hx'])
    (by rw [SSet.const_comp, SSet.yonedaEquiv_const])
  let M₁ := hoPullback.map (f := f) (g := g) (f' := hoPullback.lift wX ≫ F) (g' := G) (𝟙 X)
    (hoPullback.lift wY) (hoPullback.lift wZ) (by rw [Category.id_comp, h₁]) h₂
  let M₂ := hoPullback.map (f := hoPullback.lift wX ≫ F) (g := G) (f' := F) (g' := G)
    (hoPullback.lift wX) (𝟙 _) (𝟙 _) (by simp) (by simp)
  have hM : M₁ ≫ M₂ = M := by
    refine hoPullback.hom_ext ?_ ?_ ?_ <;> simp [M, M₁, M₂]
  let Q' : Δ[0] ⟶ hoPullback (hoPullback.lift wX ≫ F) G :=
    hoPullback.mk (SSet.const x) (Q ≫ hoPullback.snd F G) (Q ≫ hoPullback.path F G)
      (by rw [Category.assoc, ← hoPullback.condition₀, reassoc_of% hQ₁, ← Category.assoc,
        SSet.const_comp])
      (by rw [Category.assoc, Category.assoc, ← hoPullback.condition₁])
  have hQ' : Q' ≫ M₂ = Q := by
    refine hoPullback.hom_ext ?_ ?_ ?_
    · rw [Category.assoc, hoPullback.map_fst, ← Category.assoc, hoPullback.mk_fst,
        SSet.const_comp, hQ₁]
    · simp [Q', M₂]
    · simp [Q', M₂]
  have hW : IsWeakEquivalence M₁ := isWeakEquivalence_hoPullback_map_of_isWeakEquivalence
    (isWeakEquivalence_id _) hY hZ _ _
  obtain ⟨c, hc⟩ := hW.bijective_mapπ₀.2 (SSet.π₀.mk (SSet.yonedaEquiv Q'))
  obtain ⟨h, rfl⟩ := SSet.π₀.mk_surjective c
  rw [SSet.mapπ₀_mk] at hc
  refine ⟨h, hP _ _ ?_ hx, ?_⟩
  · have e := π₀_mk_app_eq (hoPullback.fst (hoPullback.lift wX ≫ F) G) hc
    rw [← NatTrans.comp_app_apply, hoPullback.map_fst, Category.comp_id] at e
    refine Eq.trans ?_ e.symm
    exact congrArg SSet.π₀.mk ((SSet.yonedaEquiv_comp _ _).symm.trans
      ((congrArg SSet.yonedaEquiv (hoPullback.mk_fst _ _ _ _ _)).trans
        (SSet.yonedaEquiv_const _))).symm
  · have : IsWeakEquivalence I := isWeakEquivalence_of_isIso _
    refine this.bijective_mapπ₀.1 ?_
    rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, ← NatTrans.comp_app_apply, hI, ← hM]
    refine (π₀_mk_app_eq M₂ hc).trans ?_
    rw [← SSet.yonedaEquiv_comp, hQ', hQ, SSet.yonedaEquiv_const]

end Squares

/-- The projection of the power by three vertices to the power by the outer two is a Kan
fibration. -/
theorem fibration_vertexPower_δ_one (B : SSet.{u}) [SSet.KanComplex B] :
    Fibration ((vertexPower.flip.obj B).map (SimplexCategory.δ (1 : Fin 3)).op) := by
  rw [SSet.modelCategoryQuillen.fibration_iff]
  intro _ _ _ hj
  simp only [J, MorphismProperty.iSup_iff] at hj
  obtain ⟨k, ⟨i⟩⟩ := hj
  constructor
  intro t b sq
  obtain ⟨φ, hφ⟩ := SSet.KanComplex.hornFilling (t ≫ vertexPower.π (op ⦋2⦌) B (1 : Fin 3))
  refine ⟨⟨{ l := vertexPower.lift (op ⦋2⦌) ![b ≫ vertexPower.π (op ⦋1⦌) B (0 : Fin 2), φ,
      b ≫ vertexPower.π (op ⦋1⦌) B (1 : Fin 2)], fac_left := ?_, fac_right := ?_ }⟩⟩
  · refine vertexPower.hom_ext fun w => ?_
    rw [Category.assoc, vertexPower.lift_π]
    match w with
    | 0 =>
      have := congrArg (· ≫ vertexPower.π (op ⦋1⦌) B (0 : Fin 2)) sq.w
      simp only [Category.assoc] at this
      exact this.symm
    | 1 => exact hφ.symm
    | 2 =>
      have := congrArg (· ≫ vertexPower.π (op ⦋1⦌) B (1 : Fin 2)) sq.w
      simp only [Category.assoc] at this
      exact this.symm
  · refine vertexPower.hom_ext fun v => ?_
    rw [Category.assoc, vertexPower.flip_obj_map_π, vertexPower.lift_π]
    match v with
    | 0 => rfl
    | 1 => rfl

section Paths

variable {L : SSet.{u}} [SSet.KanComplex L]

/-- The arrow of a constant path is the identity. -/
theorem pathSpaceArrow_const (x : L _⦋0⦌) :
    pathSpaceArrow ((pathSpace.const L).app (op ⦋0⦌) x) = HoArrow.id x := by
  have hev : ∀ i, (pathSpace.ev L i).app (op ⦋0⦌) ((pathSpace.const L).app (op ⦋0⦌) x) = x :=
    fun i ↦ congrArg (fun k : L ⟶ L => k.app (op ⦋0⦌) x) (pathSpace.const_ev L i)
  have e := (existsUnique_arrow_from_const ((pathSpace.const L).app (op ⦋0⦌) x)).unique
    (y₂ := HoArrow.id ((pathSpace.const L).app (op ⦋0⦌) x))
    (existsUnique_arrow_from_const _).exists.choose_spec
    ⟨(congrArg ((pathSpace.const L).app (op ⦋0⦌)) (hev 0)).symm, rfl,
      (HoArrow.map_id_arrow _ _).trans (congrArg HoArrow.id rfl)⟩
  rw [pathSpaceArrow, e, HoArrow.map_id_arrow]
  exact congrArg HoArrow.id (hev 1)

/-- Every arrow of a constant space is the arrow of a path. -/
theorem exists_pathSpaceArrow_eq (g : HoArrow (constSimplicialSpace L)) :
    ∃ Q, pathSpaceArrow Q = g := by
  obtain ⟨x, y, e⟩ := g
  obtain ⟨u, hs, h₀, h₁⟩ := exists_arrow_pathSpace e
  have hx : (pathSpace.ev L 0).app (op ⦋0⦌) u.tgt = x := congrArg HoArrow.tgt h₀
  have hu := (existsUnique_arrow_from_const u.tgt).unique
    (existsUnique_arrow_from_const u.tgt).exists.choose_spec
    (y₂ := u) ⟨hs.trans (congrArg _ hx.symm), rfl, h₀.trans (congrArg HoArrow.id hx.symm)⟩
  exact ⟨u.tgt, by rw [pathSpaceArrow, hu, h₁]⟩

end Paths

/-- **Two points of one component of a homotopy fibre product** have their projections joined by
path arrows which commute with the arrows of their paths. -/
theorem exists_cells_of_π₀_eq {A B C : SimplicialObject SSet.{u}} {sA : IsSegalSpace A}
    {sB : IsSegalSpace B} {sC : IsSegalSpace C} [SSet.KanComplex (C _⦋0⦌)] (f : A ⟶ C)
    (g : B ⟶ C) {a a' : HoPoint sA}
    {b b' : HoPoint sB} (p p' : (hoPullback (f.app (op ⦋0⦌)) (g.app (op ⦋0⦌))) _⦋0⦌)
    (ha : (hoPullback.fst _ _).app (op ⦋0⦌) p = a.point)
    (hb : (hoPullback.snd _ _).app (op ⦋0⦌) p = b.point)
    (ha' : (hoPullback.fst _ _).app (op ⦋0⦌) p' = a'.point)
    (hb' : (hoPullback.snd _ _).app (op ⦋0⦌) p' = b'.point)
    (hpp : SSet.π₀.mk p = SSet.π₀.mk p') :
    ∃ (i : a ⟶ a') (k : b ⟶ b'), HoPoint.IsPath i ∧ HoPoint.IsPath k ∧
      ∀ (e : (HoPoint.map (hZ' := sC) f).obj a ⟶ (HoPoint.map g).obj b)
        (e' : (HoPoint.map (hZ' := sC) f).obj a' ⟶ (HoPoint.map g).obj b'),
        HoPoint.arrow e =
            (pathSpaceArrow ((hoPullback.path _ _).app (op ⦋0⦌) p)).map (constMap C) →
        HoPoint.arrow e' =
            (pathSpaceArrow ((hoPullback.path _ _).app (op ⦋0⦌) p')).map (constMap C) →
        (HoPoint.map f).map i ≫ e' = e ≫ (HoPoint.map g).map k := by
  have := sA.1 0
  have := sB.1 0
  let f₀ := f.app (op ⦋0⦌)
  let g₀ := g.app (op ⦋0⦌)
  have := kanComplex_hoPullback f₀ g₀
  have := kanComplex_pathSpace (C _⦋0⦌)
  let hP : IsSegalSpace (constSimplicialSpace (hoPullback f₀ g₀)) := isSegalSpace_const _
  let hQ : IsSegalSpace (constSimplicialSpace (pathSpace (C _⦋0⦌))) := isSegalSpace_const _
  let hK : IsSegalSpace (constSimplicialSpace (C _⦋0⦌)) := isSegalSpace_const _
  obtain ⟨t⟩ := HoPoint.nonempty_iso_of_π₀_eq (hZ := hP) (p := ⟨p⟩) (q := ⟨p'⟩) hpp
  obtain ⟨i, hi, hi'⟩ := HoPoint.exists_isPath (hZ := sA)
    ((HoPoint.arrow t.hom).map (constSpaceMap (hoPullback.fst f₀ g₀))) (p := a) (q := a') ha ha'
  obtain ⟨k, hk, hk'⟩ := HoPoint.exists_isPath (hZ := sB)
    ((HoPoint.arrow t.hom).map (constSpaceMap (hoPullback.snd f₀ g₀))) (p := b) (q := b') hb hb'
  refine ⟨i, k, hi', hk', fun e e' he he' ↦ ?_⟩
  let γ := (HoPoint.map (hZ := hP) (hZ' := hQ)
    (constSpaceMap (hoPullback.path f₀ g₀))).map t.hom
  obtain ⟨u, hu⟩ := HoPoint.exists_arrow_eq (hZ := hK)
    (pathSpaceArrow ((hoPullback.path f₀ g₀).app (op ⦋0⦌) p))
    (p := (HoPoint.map (hZ := hQ) (hZ' := hK) (constSpaceMap (pathSpace.ev _ 0))).obj
      ⟨(hoPullback.path f₀ g₀).app (op ⦋0⦌) p⟩)
    (q := (HoPoint.map (hZ := hQ) (hZ' := hK) (constSpaceMap (pathSpace.ev _ 1))).obj
      ⟨(hoPullback.path f₀ g₀).app (op ⦋0⦌) p⟩)
    (src_pathSpaceArrow _) (tgt_pathSpaceArrow _)
  obtain ⟨u', hu'⟩ := HoPoint.exists_arrow_eq (hZ := hK)
    (pathSpaceArrow ((hoPullback.path f₀ g₀).app (op ⦋0⦌) p'))
    (p := (HoPoint.map (hZ := hQ) (hZ' := hK) (constSpaceMap (pathSpace.ev _ 0))).obj
      ⟨(hoPullback.path f₀ g₀).app (op ⦋0⦌) p'⟩)
    (q := (HoPoint.map (hZ := hQ) (hZ' := hK) (constSpaceMap (pathSpace.ev _ 1))).obj
      ⟨(hoPullback.path f₀ g₀).app (op ⦋0⦌) p'⟩)
    (src_pathSpaceArrow _) (tgt_pathSpaceArrow _)
  have nat := HoPoint.pathSpaceArrow_natural γ u hu u' hu'
  have c₁ := (HoPoint.isComposite_arrow u
    ((HoPoint.map (hZ' := hK) (constSpaceMap (pathSpace.ev _ 1))).map γ)).map (constMap C)
  have c₀ := (HoPoint.isComposite_arrow
    ((HoPoint.map (hZ' := hK) (constSpaceMap (pathSpace.ev _ 0))).map γ) u').map (constMap C)
  erw [nat] at c₁
  have e₁ : ((HoPoint.arrow ((HoPoint.map (hZ' := hK) (constSpaceMap
      (pathSpace.ev _ 1))).map γ))).map (constMap C) =
      HoPoint.arrow ((HoPoint.map (hZ' := sC) g).map k) := by
    simp only [γ, HoPoint.arrow_map, HoArrow.map_map]
    rw [hk, HoArrow.map_map, HoArrow.map_map, ← constMap_naturality g, ← Category.assoc,
      ← Functor.map_comp, ← Functor.map_comp, hoPullback.condition₁]
  have e₀ : ((HoPoint.arrow ((HoPoint.map (hZ' := hK) (constSpaceMap
      (pathSpace.ev _ 0))).map γ))).map (constMap C) =
      HoPoint.arrow ((HoPoint.map (hZ' := sC) f).map i) := by
    simp only [γ, HoPoint.arrow_map, HoArrow.map_map]
    rw [hi, HoArrow.map_map, HoArrow.map_map, ← constMap_naturality f, ← Category.assoc,
      ← Functor.map_comp, ← Functor.map_comp, hoPullback.condition₀]
  let X := (HoPoint.arrow ((HoPoint.map (hZ' := hK)
    (constSpaceMap (pathSpace.ev _ 0))).map γ ≫ u')).map (constMap C)
  have d₁ : HoArrow.IsComposite (HoPoint.arrow e)
      (HoPoint.arrow ((HoPoint.map (hZ' := sC) g).map k)) X := by
    rw [he, ← hu, ← e₁]; exact c₁
  have d₀ : HoArrow.IsComposite (HoPoint.arrow ((HoPoint.map (hZ' := sC) f).map i))
      (HoPoint.arrow e') X := by
    rw [he', ← hu', ← e₀]; exact c₀
  obtain ⟨d, hd⟩ := HoPoint.exists_arrow_eq (hZ := sC) X (p := (HoPoint.map f).obj a)
    (q := (HoPoint.map g).obj b') d₁.endpoints.2.1 d₁.endpoints.2.2
  rw [← hd, HoPoint.isComposite_arrow_iff] at d₁ d₀
  exact d₀.trans d₁.symm

/-- Composites with the same arrows in other names agree. -/
theorem comp_eq_of_arrow_eq {Z : SimplicialObject SSet.{u}} {hZ : IsSegalSpace Z}
    {p s q r : HoPoint hZ} (e : p = s) (u : p ⟶ q) (u' : s ⟶ q) (v : q ⟶ r) (w w' : s ⟶ r)
    (hu : HoPoint.arrow u' = HoPoint.arrow u) (hw : HoPoint.arrow w' = HoPoint.arrow w)
    (h : u ≫ v = eqToHom e ≫ w) : u' ≫ v = w' := by
  subst e
  obtain rfl := HoPoint.arrow_injective hu
  rw [h, eqToHom_refl, Category.id_comp]
  exact (HoPoint.arrow_injective hw).symm

variable {Y Y₁ : SimplicialObject (SimplicialObject SSet.{u})} (φ : Y ⟶ Y₁)
  (hr : ∀ a, IsSegalSpace (Y.obj a)) (hc : ∀ b, IsSegalSpace (Y ⋙ (evaluation _ _).obj b))
  (hr₁ : ∀ a, IsSegalSpace (Y₁.obj a)) (hc₁ : ∀ b, IsSegalSpace (Y₁ ⋙ (evaluation _ _).obj b))
  {P : levelPoint Y 2 → Prop}
  (hP : ∀ T T', SSet.π₀.mk T = SSet.π₀.mk T' → P T → P T')
  (hA : ∀ p : (hoPullback ((φ.app (op ⦋1⦌)).app (op ⦋0⦌))
      ((Y₁.δ (1 : Fin 3)).app (op ⦋0⦌))) _⦋0⦌, ∃ T : levelPoint Y 2, P T ∧
    SSet.π₀.mk ((hoPullback.lift (congrArg (fun k => k.app (op ⦋0⦌))
      (φ.naturality (SimplexCategory.δ (1 : Fin 3)).op))).app (op ⦋0⦌) T) = SSet.π₀.mk p)

include hr hr₁ hP hA in
/-- Pinned edges over the long sides of pinned triangles lift up to paths, pinned at the outer
vertices. -/
theorem exists_pinned_point_lift
    (q : (hoPullback (((pinnedMap φ).app (op ⦋1⦌)).app (op ⦋0⦌))
      (((pinned Y₁).δ (1 : Fin 3)).app (op ⦋0⦌))) _⦋0⦌) :
    ∃ (T : levelPoint Y 2) (e : levelPoint (pinned Y) 1) (x : levelPoint (pinned Y₁) 2)
      (p : (hoPullback (((pinnedMap φ).app (op ⦋1⦌)).app (op ⦋0⦌))
        (((pinned Y₁).δ (1 : Fin 3)).app (op ⦋0⦌))) _⦋0⦌),
      P T ∧ mapPoint (pinnedι Y) e = levelMap (SimplexCategory.δ (1 : Fin 3)) T ∧
        mapPoint (pinnedι Y₁) x = mapPoint φ T ∧
        mapPoint (pinnedMap φ) e = levelMap (SimplexCategory.δ (1 : Fin 3)) x ∧
        (hoPullback.fst _ _).app (op ⦋0⦌) p = e ∧ (hoPullback.snd _ _).app (op ⦋0⦌) p = x ∧
        (hoPullback.path _ _).app (op ⦋0⦌) p =
          (pathSpace.const _).app (op ⦋0⦌) (mapPoint (pinnedMap φ) e) ∧
        SSet.π₀.mk p = SSet.π₀.mk q := by
  let Z := Y _⦋0⦌
  let Z' := Y₁ _⦋0⦌
  let d : op (⦋2⦌ : SimplexCategory) ⟶ op ⦋1⦌ := (SimplexCategory.δ (1 : Fin 3)).op
  let c₁ := ((vertexRowsMap (φ.app (op ⦋0⦌))).app (op ⦋1⦌)).app (op ⦋0⦌)
  let c₂ := ((vertexRows Z').map d).app (op ⦋0⦌)
  let b₁ := ((vertexRowsMap (pointsSpaceMap (φ.app (op ⦋0⦌)))).app (op ⦋1⦌)).app (op ⦋0⦌)
  let b₂ := ((vertexRows (discreteSpace (levelPoint Y₁ 0))).map d).app (op ⦋0⦌)
  have k₀ : ∀ b, SSet.KanComplex (Z.obj b) := fun b => (hr (op ⦋0⦌)).kanComplex_obj b
  have k₀' : ∀ b, SSet.KanComplex (Z'.obj b) := fun b => (hr₁ (op ⦋0⦌)).kanComplex_obj b
  have := k₀ (op ⦋0⦌)
  have := k₀' (op ⦋0⦌)
  have : SSet.KanComplex (discrete.obj (levelPoint Y 0)) := discrete_kanComplex _
  have : SSet.KanComplex (discrete.obj (levelPoint Y₁ 0)) := discrete_kanComplex _
  have : SSet.KanComplex (((vertexRows Z).obj (op ⦋1⦌)).obj (op ⦋0⦌)) :=
    kanComplex_vertexPower (op ⦋1⦌) (Z _⦋0⦌)
  have : ∀ n : ℕ, SSet.KanComplex (((vertexRows Z').obj (op ⦋n⦌)).obj (op ⦋0⦌)) := fun n =>
    kanComplex_vertexPower (op ⦋n⦌) (Z' _⦋0⦌)
  have : SSet.KanComplex
      (((vertexRows (discreteSpace (levelPoint Y 0))).obj (op ⦋1⦌)).obj (op ⦋0⦌)) :=
    kanComplex_vertexPower (op ⦋1⦌) (discrete.obj (levelPoint Y 0))
  have : ∀ n : ℕ, SSet.KanComplex
      (((vertexRows (discreteSpace (levelPoint Y₁ 0))).obj (op ⦋n⦌)).obj (op ⦋0⦌)) := fun n =>
    kanComplex_vertexPower (op ⦋n⦌) (discrete.obj (levelPoint Y₁ 0))
  have : Fibration c₂ := fibration_vertexPower_δ_one (Z' _⦋0⦌)
  have : Fibration b₂ := fibration_vertexPower_δ_one (discrete.obj (levelPoint Y₁ 0))
  have : SSet.KanComplex (pullback c₂ c₁) :=
    have := fibration_of_isPullback (IsPullback.of_hasPullback c₂ c₁)
    isFibrant_of_fibration (pullback.snd c₂ c₁)
  have : SSet.KanComplex (pullback b₂ b₁) :=
    have := fibration_of_isPullback (IsPullback.of_hasPullback b₂ b₁)
    isFibrant_of_fibration (pullback.snd b₂ b₁)
  have := (hr (op ⦋2⦌)).1 0
  have := (hr (op ⦋1⦌)).1 0
  have := (hr₁ (op ⦋2⦌)).1 0
  have := (hr₁ (op ⦋1⦌)).1 0
  let p₁ := (Y.δ (1 : Fin 3)).app (op ⦋0⦌)
  let p₂ := (φ.app (op ⦋2⦌)).app (op ⦋0⦌)
  have wX : p₁ ≫ (φ.app (op ⦋1⦌)).app (op ⦋0⦌) = p₂ ≫ (Y₁.δ (1 : Fin 3)).app (op ⦋0⦌) :=
    congrArg (fun k => k.app (op ⦋0⦌)) (φ.naturality d)
  let v₁ := ((vertexLeg Y).app (op ⦋1⦌)).app (op ⦋0⦌)
  let v₂ := ((vertexLeg Y₁).app (op ⦋2⦌)).app (op ⦋0⦌)
  have hv : ((vertexLeg Y).app (op ⦋1⦌)).app (op ⦋0⦌) ≫ c₁ =
      (φ.app (op ⦋1⦌)).app (op ⦋0⦌) ≫ ((vertexLeg Y₁).app (op ⦋1⦌)).app (op ⦋0⦌) :=
    congrArg (fun t => (t.app (op ⦋1⦌)).app (op ⦋0⦌)) (vertexLeg_naturality φ)
  have hm : ((markLeg Y).app (op ⦋1⦌)).app (op ⦋0⦌) ≫ c₁ =
      b₁ ≫ ((markLeg Y₁).app (op ⦋1⦌)).app (op ⦋0⦌) :=
    congrArg (fun t => (t.app (op ⦋1⦌)).app (op ⦋0⦌)) (markLeg_naturality φ)
  have hv' : v₂ ≫ c₂ = (Y₁.δ (1 : Fin 3)).app (op ⦋0⦌) ≫
      ((vertexLeg Y₁).app (op ⦋1⦌)).app (op ⦋0⦌) :=
    congrArg (fun t => t.app (op ⦋0⦌)) ((vertexLeg Y₁).naturality d).symm
  have hm' : ((markLeg Y₁).app (op ⦋2⦌)).app (op ⦋0⦌) ≫ c₂ =
      b₂ ≫ ((markLeg Y₁).app (op ⦋1⦌)).app (op ⦋0⦌) :=
    congrArg (fun t => t.app (op ⦋0⦌)) ((markLeg Y₁).naturality d).symm
  let f := pullback.lift (f := c₂) (g := c₁) (p₂ ≫ v₂) (p₁ ≫ v₁)
    (by rw [Category.assoc, hv', Category.assoc, hv, reassoc_of% wX])
  let g := pullback.map b₂ b₁ c₂ c₁ (((markLeg Y₁).app (op ⦋2⦌)).app (op ⦋0⦌))
    (((markLeg Y).app (op ⦋1⦌)).app (op ⦋0⦌)) (((markLeg Y₁).app (op ⦋1⦌)).app (op ⦋0⦌))
    hm'.symm hm.symm
  have hp₁ : f ≫ pullback.snd c₂ c₁ = p₁ ≫ v₁ := pullback.lift_snd _ _ _
  have hp₂ : f ≫ pullback.fst c₂ c₁ = p₂ ≫ v₂ := pullback.lift_fst _ _ _
  have hq₁ : g ≫ pullback.snd c₂ c₁ =
      pullback.snd b₂ b₁ ≫ ((markLeg Y).app (op ⦋1⦌)).app (op ⦋0⦌) := pullback.lift_snd _ _ _
  have hq₂ : g ≫ pullback.fst c₂ c₁ =
      pullback.fst b₂ b₁ ≫ ((markLeg Y₁).app (op ⦋2⦌)).app (op ⦋0⦌) := pullback.lift_fst _ _ _
  have w : hoPullback.map p₁ (pullback.snd b₂ b₁) (pullback.snd c₂ c₁) hp₁ hq₁ ≫
      hoPullback.map ((φ.app (op ⦋1⦌)).app (op ⦋0⦌)) b₁ c₁ hv hm =
      hoPullback.map p₂ (pullback.fst b₂ b₁) (pullback.fst c₂ c₁) hp₂ hq₂ ≫
        hoPullback.map ((Y₁.δ (1 : Fin 3)).app (op ⦋0⦌)) b₂ c₂ hv' hm' := by
    refine hoPullback.hom_ext ?_ ?_ ?_
    · simp [wX]
    · simp [pullback.condition]
    · simp [← Functor.map_comp, pullback.condition]
  obtain ⟨h, hh, hπ⟩ := exists_point_lift_hoPullback_map hp₁ hq₁ hp₂ hq₂ hv hm hv' hm'
    (wX := wX) (wY := pullback.condition.symm) (wZ := pullback.condition.symm) P hP hA
    (isWeakEquivalence_hoPullback_lift_of_isPullback (IsPullback.of_hasPullback b₂ b₁))
    (isWeakEquivalence_hoPullback_lift_of_isPullback (IsPullback.of_hasPullback c₂ c₁)) w q
  let e := (hoPullback.map p₁ (pullback.snd b₂ b₁) (pullback.snd c₂ c₁) hp₁ hq₁).app (op ⦋0⦌) h
  let x := (hoPullback.map p₂ (pullback.fst b₂ b₁) (pullback.fst c₂ c₁) hp₂ hq₂).app (op ⦋0⦌) h
  refine ⟨(hoPullback.fst f g).app (op ⦋0⦌) h, e, x, (hoPullback.lift w).app (op ⦋0⦌) h, hh,
    congrArg (fun k => k.app (op ⦋0⦌) h) (hoPullback.map_fst _ _ _ hp₁ hq₁),
    congrArg (fun k => k.app (op ⦋0⦌) h) (hoPullback.map_fst _ _ _ hp₂ hq₂),
    congrArg (fun k => k.app (op ⦋0⦌) h) w,
    congrArg (fun k => k.app (op ⦋0⦌) h) (hoPullback.lift_fst w),
    congrArg (fun k => k.app (op ⦋0⦌) h) (hoPullback.lift_snd w),
    congrArg (fun k => k.app (op ⦋0⦌) h) (hoPullback.lift_path w), hπ⟩

include hr hc hr₁ hc₁ hP hA in
/-- **Lifts of pinned triangles.** A pinned edge with a path cell from its image to the long side
of a pinned triangle gives, up to path cells, one with the same image as the long side of a
pinned triangle over a triangle with the property. -/
theorem exists_pinned_triangle_lift (e₀ : levelPoint (pinned Y) 1)
    (x₀ : levelPoint (pinned Y₁) 2)
    (j : (isPinned_pinned hr₁ hc₁).Cell (mapPoint (pinnedMap φ) e₀)
      (levelMap (SimplexCategory.δ (1 : Fin 3)) x₀))
    (hj : HoPoint.IsPath j) :
    ∃ (T : levelPoint Y 2) (e : levelPoint (pinned Y) 1) (x : levelPoint (pinned Y₁) 2)
      (hw : mapPoint (pinnedMap φ) e = levelMap (SimplexCategory.δ (1 : Fin 3)) x)
      (κ : (isPinned_pinned hr hc).Cell e e₀) (lam : (isPinned_pinned hr₁ hc₁).Cell x x₀),
      P T ∧ mapPoint (pinnedι Y) e = levelMap (SimplexCategory.δ (1 : Fin 3)) T ∧
        mapPoint (pinnedι Y₁) x = mapPoint φ T ∧ HoPoint.IsPath κ ∧ HoPoint.IsPath lam ∧
        (isPinned_pinned hr hc).mapCell (isPinned_pinned hr₁ hc₁) (pinnedMap φ) hw rfl κ ≫ j =
          (isPinned_pinned hr₁ hc₁).face _ rfl rfl lam := by
  let H := isPinned_pinned hr hc
  let H' := isPinned_pinned hr₁ hc₁
  have := (H'.segal 1).1 0
  have := (H'.segal 2).1 0
  have := (H.segal 1).1 0
  let f := (pinnedMap φ).app (op ⦋1⦌)
  let g := (pinned Y₁).δ (1 : Fin 3)
  obtain ⟨γ, hs, ht, hγ⟩ := hj
  obtain ⟨Q, rfl⟩ := exists_pathSpaceArrow_eq γ
  let q : Δ[0] ⟶ hoPullback (f.app (op ⦋0⦌)) (g.app (op ⦋0⦌)) :=
    hoPullback.mk (SSet.const e₀) (SSet.const x₀) (SSet.const Q)
      (by rw [SSet.const_comp, SSet.const_comp]
          exact congrArg SSet.const (hs.symm.trans (src_pathSpaceArrow Q)))
      (by rw [SSet.const_comp, SSet.const_comp]
          exact congrArg SSet.const (ht.symm.trans (tgt_pathSpaceArrow Q)))
  have hq : ∀ {A : SSet.{u}} (k : hoPullback (f.app (op ⦋0⦌)) (g.app (op ⦋0⦌)) ⟶ A) (z : A _⦋0⦌),
      q ≫ k = SSet.const z → k.app (op ⦋0⦌) (SSet.yonedaEquiv q) = z := fun k z hz =>
    (SSet.yonedaEquiv_comp _ _).symm.trans ((congrArg SSet.yonedaEquiv hz).trans
      (SSet.yonedaEquiv_const _))
  obtain ⟨T, e, x, p, hT, he, hx, hw, hp₁, hp₂, hp₃, hpq⟩ :=
    exists_pinned_point_lift φ hr hr₁ hP hA (SSet.yonedaEquiv q)
  obtain ⟨κ, lam, hκ, hlam, key⟩ := exists_cells_of_π₀_eq (sA := H.segal 1) (sB := H'.segal 2)
    (sC := H'.segal 1) f g (a := ⟨e⟩) (a' := ⟨e₀⟩) (b := ⟨x⟩) (b' := ⟨x₀⟩) p (SSet.yonedaEquiv q)
    hp₁ hp₂ (hq _ _ (hoPullback.mk_fst _ _ _ _ _)) (hq _ _ (hoPullback.mk_snd _ _ _ _ _)) hpq
  refine ⟨T, e, x, hw, κ, lam, hT, he, hx, hκ, hlam, ?_⟩
  refine comp_eq_of_arrow_eq (congrArg HoPoint.mk hw) _ _ j _ _
    (((IsPinned.arrow_mapCell H H' (pinnedMap φ) (hx := hw) (hy := rfl) κ)).trans
      (HoPoint.arrow_map (hZ' := H'.segal 1) f κ).symm)
    ((IsPinned.arrow_face H' _ rfl rfl lam).trans (HoPoint.arrow_map (hZ' := H'.segal 1) g lam).symm)
    (key (eqToHom (congrArg HoPoint.mk hw)) j ?_ ?_)
  · refine (HoPoint.arrow_eqToHom _).trans ?_
    refine Eq.trans ?_ (congrArg (fun Q => (pathSpaceArrow Q).map (constMap _)) hp₃).symm
    refine Eq.trans ?_ (congrArg (fun A => A.map (constMap _)) (pathSpaceArrow_const _)).symm
    exact ((HoArrow.map_id_arrow _ _).trans
      (congrArg HoArrow.id (constMap_app_zero_apply _ _))).symm
  · rw [hq _ _ (hoPullback.mk_path _ _ _ _ _)]
    exact hγ.symm

end FusionFieldTheory.CosliceTwo
