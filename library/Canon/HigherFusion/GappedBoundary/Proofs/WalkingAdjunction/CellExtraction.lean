import Canon.HigherFusion.GappedBoundary.Proofs.WalkingAdjunction.ChainPlane
import Canon.HigherFusion.GappedBoundary.Proofs.WalkingAdjunction.StrictTriangles
import Canon.Lemmas.HigherCat.AdjunctionUnit

/-!
# Strict adjunctions from adjunction cells of chains

An adjunction cell among chains of morphisms of a strictly enriched category gives an adjunction
with exact sides: its arrows project to the homotopy categories of morphisms, where horizontal
composites are composites.

## Main results

* `HigherFusion.map_δ_one_rowProj`: horizontal composites project to horizontal composites.
* `HigherFusion.exists_strictAdjunction_of_cell`
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

namespace HigherFusion

open HigherCat

/-- A composite of two morphisms is the arrow of their composite. -/
theorem eq_arrow_comp_of_isComposite {Z : SimplicialObject SSet.{u}} {hZ : IsSegalSpace Z}
    {p q r : HoPoint hZ} {f : p ⟶ q} {g : q ⟶ r} {w : HoArrow Z}
    (h : HoArrow.IsComposite (HoPoint.arrow f) (HoPoint.arrow g) w) :
    w = HoPoint.arrow (f ≫ g) := by
  obtain ⟨k, rfl⟩ := HoPoint.exists_arrow_eq (hZ := hZ) w (p := p) (q := r) h.endpoints.2.1
    h.endpoints.2.2
  rw [(HoPoint.isComposite_arrow_iff f g k).1 h]

variable {C : Type u} [EnrichedCategory (NUpleSimplicialSpace.{u} 1) C]
  {hS : ∀ a b : C, IsSegalSpace (homRow a b)} {a b c : C}

/-- A chain of two morphisms between three objects, projected to each side, composes to the
projection of its long side. -/
theorem rowProj_δ_one (pab : ((homRow a b) _⦋0⦌) _⦋0⦌) (pbc : ((homRow b c) _⦋0⦌) _⦋0⦌)
    (pac : ((homRow a c) _⦋0⦌) _⦋0⦌) (k l : SimplexCategoryᵒᵖ)
    (x : (((chainPlane C) _⦋2⦌).obj k).obj l) (hx : labelOf (planeLabel 2) x = ![a, b, c]) :
    (((chainPlane C).δ 1 ≫ rowProj a c pac).app k).app l x =
      ((lift ((chainPlane C).δ 2 ≫ rowProj a b pab) ((chainPlane C).δ 0 ≫ rowProj b c pbc) ≫
        rowComp a b c).app k).app l x := by
  obtain ⟨x₀, x₁, x₂, f, g, rfl⟩ := ComposableArrows.mk₂_surjective
    (x : ComposableArrows (LevelCat C (constIndex.op.obj k) l) 2)
  obtain rfl : x₀ = a := congrFun hx 0
  obtain rfl : x₁ = b := congrFun hx 1
  obtain rfl : x₂ = c := congrFun hx 2
  refine (rowProj_eq pac _ rfl rfl).trans ?_
  refine Eq.trans ?_ (congrArg₂ (fun u v => ((rowComp (C := C) x₀ x₁ x₂).app k).app l (u, v))
    (rowProj_eq pab _ rfl rfl) (rowProj_eq pbc _ rfl rfl)).symm
  exact ((Category.id_comp _).trans (Category.comp_id _)).trans (congrArg₂ (· ≫ ·)
    ((Category.id_comp _).trans (Category.comp_id f)).symm
    ((Category.id_comp _).trans (Category.comp_id g)).symm)

/-- **Horizontal composites project to horizontal composites.** -/
theorem map_δ_one_rowProj (pab : ((homRow a b) _⦋0⦌) _⦋0⦌) (pbc : ((homRow b c) _⦋0⦌) _⦋0⦌)
    (pac : ((homRow a c) _⦋0⦌) _⦋0⦌) {W : HoArrow ((chainPlane C) _⦋2⦌)}
    (hW : labelOf (planeLabel 2) W.src = ![a, b, c]) {p q : HomCat hS a b} {p' q' : HomCat hS b c}
    {f : p ⟶ q} {g : p' ⟶ q'}
    (hf : (W.map ((chainPlane C).δ 2)).map (rowProj a b pab) = HoPoint.arrow f)
    (hg : (W.map ((chainPlane C).δ 0)).map (rowProj b c pbc) = HoPoint.arrow g) :
    (W.map ((chainPlane C).δ 1)).map (rowProj a c pac) = HoPoint.arrow (hcomp f g) := by
  rw [HoArrow.map_map, map_eq_map_of_label (planeLabel 2) _ _ _ (rowProj_δ_one pab pbc pac) W hW,
    ← HoArrow.map_map, arrow_hcomp]
  refine congrArg (HoArrow.map (rowComp a b c)) (eq_arrow_prodHom
    (Prod.ext (congrArg HoArrow.src hf) (congrArg HoArrow.src hg))
    (Prod.ext (congrArg HoArrow.tgt hf) (congrArg HoArrow.tgt hg)) ?_ ?_)
  · rw [HoArrow.map_map, lift_fst, ← HoArrow.map_map]
    exact hf
  · rw [HoArrow.map_map, lift_snd, ← HoArrow.map_map]
    exact hg

/-- An arrow of the point is an identity. -/
theorem map_toUnit {Z : SimplicialObject SSet.{u}} (u : HoArrow Z) :
    u.map (toUnit Z) = HoArrow.id (PUnit.unit : ((𝟙_ (SimplicialObject SSet.{u})) _⦋0⦌) _⦋0⦌) := by
  obtain ⟨e, he⟩ := HoArrow.exists_eq_ofEdge (X := 𝟙_ (SimplicialObject SSet.{u}))
    (fun _ _ => Limits.IsTerminal.hom_ext CartesianMonoidalCategory.isTerminalTensorUnit _ _)
    (u.map (toUnit Z))
  rw [he, HoArrow.id_eq_ofEdge]
  exact congrArg _ (Subsingleton.elim (α := PUnit) _ _)

/-- The identity of an object, as the projection of a degenerate chain. -/
theorem rowProj_degenerate (k l : SimplexCategoryᵒᵖ)
    (x : (((chainPlane C) _⦋2⦌).obj k).obj l) (hx : labelOf (planeLabel 2) x = ![b, a, b]) :
    ((((chainPlane C).δ (0 : Fin 3) ≫ (chainPlane C).δ (1 : Fin 2)) ≫ (chainPlane C).σ (0 : Fin 1) ≫
        rowProj a a (idObj hS a).point).app k).app l x =
      ((toUnit ((chainPlane C) _⦋2⦌) ≫ rowId a).app k).app l x := by
  obtain ⟨x₀, x₁, x₂, f, g, rfl⟩ := ComposableArrows.mk₂_surjective
    (x : ComposableArrows (LevelCat C (constIndex.op.obj k) l) 2)
  obtain rfl : x₁ = a := congrFun hx 1
  exact (rowProj_eq _ _ rfl rfl).trans ((Category.id_comp _).trans (Category.comp_id _))

/-- Both triangle composites of a cell with given objects are invertible. -/
theorem exists_zigzag_of_chain (f₀ : levelObj (C := C) (k := constIndex.op.obj (op ⦋0⦌))
      (l := op ⦋0⦌) b ⟶ levelObj a)
    (f₁ : levelObj (C := C) (k := constIndex.op.obj (op ⦋0⦌)) (l := op ⦋0⦌) a ⟶ levelObj b)
    (f₂ : levelObj (C := C) (k := constIndex.op.obj (op ⦋0⦌)) (l := op ⦋0⦌) b ⟶ levelObj a)
    (f₃ : levelObj (C := C) (k := constIndex.op.obj (op ⦋0⦌)) (l := op ⦋0⦌) a ⟶ levelObj b)
    (hω : UnitCounitCell (chainPlane C) (ComposableArrows.mk₄ f₀ f₁ f₂ f₃)) :
    ∃ (η : idObj hS a ⟶ compObj (⟨f₁⟩ : HomCat hS a b) (⟨f₀⟩ : HomCat hS b a))
      (ε : compObj (⟨f₀⟩ : HomCat hS b a) (⟨f₁⟩ : HomCat hS a b) ⟶ idObj hS b),
      IsIso (zigzag η ε) ∧ IsIso (zagzig η ε) := by
  let Y := chainPlane C
  let ω : ((Y _⦋4⦌) _⦋0⦌) _⦋0⦌ := ComposableArrows.mk₄ f₀ f₁ f₂ f₃
  let l : HomCat hS a b := ⟨f₁⟩
  let l' : HomCat hS a b := ⟨f₃⟩
  let r : HomCat hS b a := ⟨f₂⟩
  let r' : HomCat hS b a := ⟨f₀⟩
  let ρaa := rowProj a a (idObj hS a).point
  let ρbb := rowProj b b (idObj hS b).point
  let ρab := rowProj a b l.point
  let ρba := rowProj b a r.point
  obtain ⟨A, B, Cc, D, T, T', hAs, hAt, hBs, hBt, hCs, hCt, hDs, hDt, hTs, hTt, hT, hT', hA, hB,
    hC, hD, hu, hv, ⟨z, hz, hz'⟩, ⟨z', hw, hw'⟩⟩ :=
    (unitCounitCell_iff_adjunctionArrows ω).1 hω
  have hT's : T'.src = triangleOf Y ω 2 3 4 := hT.endpoints.1.symm.trans hTt
  have hT't : T'.tgt = triangleOf Y ω 0 1 2 := hT'.endpoints.1.trans hTs
  have hTiso : T.IsIso := ⟨⟨T', hT⟩, ⟨T', hT'⟩⟩
  have hT'iso : T'.IsIso := by
    refine ⟨⟨T, ?_⟩, ⟨T, ?_⟩⟩
    · exact hT.endpoints.1 ▸ hT'
    · exact hT'.endpoints.1 ▸ hT
  obtain ⟨η, hη⟩ : ∃ η : idObj hS a ⟶ compObj l r,
      HoPoint.arrow η = (Cc.map (Y.δ 0)).map ρaa := by
    refine HoPoint.exists_arrow_eq _ ?_ ?_
    · rw [HoArrow.src_map, HoArrow.src_map, hCs, δ_zero_triangleOf ω (by decide) (by decide)]
      exact (rowProj_eq _ _ rfl rfl).trans ((Category.id_comp _).trans (Category.comp_id _))
    · rw [HoArrow.tgt_map, HoArrow.tgt_map, hCt, δ_zero_triangleOf ω (by decide) (by decide)]
      exact (rowProj_eq _ _ rfl rfl).trans ((Category.id_comp _).trans (Category.comp_id _))
  obtain ⟨ε, hε⟩ : ∃ ε : compObj r' l ⟶ idObj hS b,
      HoPoint.arrow ε = (D.map (Y.δ 2)).map ρbb := by
    refine HoPoint.exists_arrow_eq _ ?_ ?_
    · rw [HoArrow.src_map, HoArrow.src_map, hDs, δ_two_triangleOf]
      exact (rowProj_eq _ _ rfl rfl).trans ((Category.id_comp _).trans (Category.comp_id _))
    · rw [HoArrow.tgt_map, HoArrow.tgt_map, hDt, δ_two_triangleOf]
      exact (rowProj_eq _ _ rfl rfl).trans ((Category.id_comp _).trans (Category.comp_id _))
  obtain ⟨α, hα⟩ : ∃ α : r ⟶ r', HoPoint.arrow α = (T'.map (Y.δ 2)).map ρba := by
    refine HoPoint.exists_arrow_eq _ ?_ ?_
    · rw [HoArrow.src_map, HoArrow.src_map, hT's, δ_two_triangleOf]
      exact (rowProj_eq _ _ rfl rfl).trans ((Category.id_comp _).trans (Category.comp_id _))
    · rw [HoArrow.tgt_map, HoArrow.tgt_map, hT't, δ_two_triangleOf]
      exact (rowProj_eq _ _ rfl rfl).trans ((Category.id_comp _).trans (Category.comp_id _))
  obtain ⟨β, hβ⟩ : ∃ β : l' ⟶ l, HoPoint.arrow β = (T'.map (Y.δ 0)).map ρab := by
    refine HoPoint.exists_arrow_eq _ ?_ ?_
    · rw [HoArrow.src_map, HoArrow.src_map, hT's, δ_zero_triangleOf ω (by decide) (by decide)]
      exact (rowProj_eq _ _ rfl rfl).trans ((Category.id_comp _).trans (Category.comp_id _))
    · rw [HoArrow.tgt_map, HoArrow.tgt_map, hT't, δ_zero_triangleOf ω (by decide) (by decide)]
      exact (rowProj_eq _ _ rfl rfl).trans ((Category.id_comp _).trans (Category.comp_id _))
  have : IsIso α := (HoPoint.isIso_iff α).2 (hα ▸ (hT'iso.map _).map _)
  have : IsIso β := (HoPoint.isIso_iff β).2 (hβ ▸ (hT'iso.map _).map _)
  have hA₂ : (A.map (Y.δ 2)).map ρaa = HoPoint.arrow η := by
    have e : (((T'.map (Y.δ 0)).map (Y.δ 1)).map (Y.σ 0)).map ρaa =
        HoPoint.arrow (𝟙 (idObj hS a)) := by
      rw [HoArrow.map_map, HoArrow.map_map (Y.δ 0) (Y.δ 1), HoArrow.map_map,
        map_eq_map_of_label (planeLabel 2) _ _ _ rowProj_degenerate T'
          (show labelOf (planeLabel 2) T'.src = ![b, a, b] by
            rw [hT's]; funext i; fin_cases i <;> rfl),
        ← HoArrow.map_map, map_toUnit, HoArrow.map_id_arrow, HoPoint.arrow_id]
      rfl
    have hc := hu.map ρaa
    rw [e, ← hη] at hc
    rw [eq_arrow_comp_of_isComposite hc, Category.id_comp]
  have hT₁ : (T'.map (Y.δ 1)).map ρbb = HoPoint.arrow (hcomp α β) :=
    map_δ_one_rowProj r.point l.point _ (by rw [hT's]; funext i; fin_cases i <;> rfl) hα.symm
      hβ.symm
  have hB₀ : (B.map (Y.δ 0)).map ρbb = HoPoint.arrow (hcomp α β ≫ ε) := by
    have hc := hv.map ρbb
    rw [hT₁, ← hε] at hc
    exact eq_arrow_comp_of_isComposite hc
  have hA₀ : (A.map (Y.δ 0)).map ρab = HoPoint.arrow (𝟙 l') := by
    rw [hA, HoArrow.map_id_arrow, HoPoint.arrow_id]
    exact congrArg HoArrow.id
      ((rowProj_eq _ _ rfl rfl).trans ((Category.id_comp _).trans (Category.comp_id _)))
  have hB₂ : (B.map (Y.δ 2)).map ρab = HoPoint.arrow (𝟙 l) := by
    rw [hB, HoArrow.map_id_arrow, HoPoint.arrow_id]
    exact congrArg HoArrow.id
      ((rowProj_eq _ _ rfl rfl).trans ((Category.id_comp _).trans (Category.comp_id _)))
  have hC₂ : (Cc.map (Y.δ 2)).map ρba = HoPoint.arrow (𝟙 r') := by
    rw [hC, HoArrow.map_id_arrow, HoPoint.arrow_id]
    exact congrArg HoArrow.id
      ((rowProj_eq _ _ rfl rfl).trans ((Category.id_comp _).trans (Category.comp_id _)))
  have hD₀ : (D.map (Y.δ 0)).map ρba = HoPoint.arrow (𝟙 r) := by
    rw [hD, HoArrow.map_id_arrow, HoPoint.arrow_id]
    exact congrArg HoArrow.id
      ((rowProj_eq _ _ rfl rfl).trans ((Category.id_comp _).trans (Category.comp_id _)))
  have hA₁ : (A.map (Y.δ 1)).map ρab = HoPoint.arrow (hcomp η (𝟙 l')) :=
    map_δ_one_rowProj _ _ _ (by rw [hAs]; funext i; fin_cases i <;> rfl) hA₂ hA₀
  have hB₁ : (B.map (Y.δ 1)).map ρab = HoPoint.arrow (hcomp (𝟙 l) (hcomp α β ≫ ε)) :=
    map_δ_one_rowProj _ _ _ (by rw [hBs]; funext i; fin_cases i <;> rfl) hB₂ hB₀
  have hC₁ : (Cc.map (Y.δ 1)).map ρba = HoPoint.arrow (hcomp (𝟙 r') η) :=
    map_δ_one_rowProj _ _ _ (by rw [hCs]; funext i; fin_cases i <;> rfl) hC₂ hη.symm
  have hD₁ : (D.map (Y.δ 1)).map ρba = HoPoint.arrow (hcomp ε (𝟙 r)) :=
    map_δ_one_rowProj _ _ _ (by rw [hDs]; funext i; fin_cases i <;> rfl) hε.symm hD₀
  have h₁ : IsIso (zigzag η (hcomp α β ≫ ε)) := by
    have hc := hz.map ρab
    rw [hA₁, hB₁, ← arrow_comp_eqToHom (hcomp η (𝟙 l')) (compObj_assoc l r l')] at hc
    have ez := eq_arrow_comp_of_isComposite hc
    rw [Category.assoc, ← zigzag] at ez
    have hd := hz'.map ρab
    rw [ez] at hd
    obtain ⟨γ, hγ⟩ := HoPoint.exists_arrow_eq (hZ := hS a b) ((T.map (Y.δ 0)).map ρab)
      (p := ⟨((T.map (Y.δ 0)).map ρab).src⟩) (q := compObj (idObj hS a) l') rfl hd.endpoints.1
    have : IsIso γ := (HoPoint.isIso_iff γ).2 (by rw [hγ]; exact (hTiso.map _).map _)
    rw [← hγ, HoArrow.map_id_arrow] at hd
    have hi := eq_arrow_comp_of_isComposite hd
    have : IsIso (γ ≫ zigzag η (hcomp α β ≫ ε)) :=
      (HoPoint.isIso_iff _).2 (by rw [← hi]; exact HoArrow.isIso_id _)
    exact IsIso.of_isIso_comp_left γ _
  have h₂ : IsIso (zagzig η ε) := by
    have hc := hw.map ρba
    rw [hC₁, hD₁, ← arrow_comp_eqToHom (hcomp (𝟙 r') η) (compObj_assoc r' l r).symm] at hc
    have ez := eq_arrow_comp_of_isComposite hc
    rw [Category.assoc, ← zagzig] at ez
    have hd := hw'.map ρba
    rw [ez] at hd
    obtain ⟨γ, hγ⟩ := HoPoint.exists_arrow_eq (hZ := hS b a) ((T'.map (Y.δ 2)).map ρba)
      (p := compObj (idObj hS b) r) (q := ⟨((T'.map (Y.δ 2)).map ρba).tgt⟩)
      hd.endpoints.1.symm rfl
    have : IsIso γ := (HoPoint.isIso_iff γ).2 (by rw [hγ]; exact (hT'iso.map _).map _)
    rw [← hγ, HoArrow.map_id_arrow] at hd
    have hi := eq_arrow_comp_of_isComposite hd
    have : IsIso (zagzig η ε ≫ γ) :=
      (HoPoint.isIso_iff _).2 (by rw [← hi]; exact HoArrow.isIso_id _)
    exact IsIso.of_isIso_comp_right _ γ
  exact ⟨η ≫ hcomp (𝟙 l) α, ε, isIso_zigzag_of_copy α β η ε h₁, isIso_zagzig_of_copy α η ε h₂⟩

/-- **An adjunction cell of chains gives an adjunction with exact sides.** -/
theorem exists_strictAdjunction_of_cell (hS : ∀ a b : C, IsSegalSpace (homRow a b))
    (hf : ∀ a b : C, Canon.IsInjectivelyFibrant (homRow a b))
    {ω : (((chainPlane C) _⦋4⦌) _⦋0⦌) _⦋0⦌} (hω : UnitCounitCell (chainPlane C) ω)
    (ha : labelOf (planeLabel 4) ω 1 = a) (hb : labelOf (planeLabel 4) ω 2 = b) :
    ∃ (f : ((homRow a b) _⦋0⦌) _⦋0⦌) (g : ((homRow b a) _⦋0⦌) _⦋0⦌),
      Nonempty (StrictAdjunction f g) ∧
        edgeOf (chainPlane C) ω 1 2 = ComposableArrows.mk₁
          (X₀ := levelObj (k := constIndex.op.obj (op ⦋0⦌)) (l := op ⦋0⦌) a)
          (X₁ := levelObj b) f := by
  obtain ⟨v₀, v₁, v₂, v₃, v₄, f₀, f₁, f₂, f₃, rfl⟩ := ComposableArrows.mk₄_surjective
    (ω : ComposableArrows (LevelCat C (constIndex.op.obj (op ⦋0⦌)) (op ⦋0⦌)) 4)
  obtain ⟨A, B, Cc, D, T, T', -, -, -, -, hCs, hCt, hDs, hDt, hTs, hTt, -⟩ :=
    (unitCounitCell_iff_adjunctionArrows _).1 hω
  have eC := label_src_eq_tgt (planeLabel 2) Cc
  have eD := label_src_eq_tgt (planeLabel 2) D
  have eT := label_src_eq_tgt (planeLabel 2) T
  rw [hCs, hCt] at eC
  rw [hDs, hDt] at eD
  rw [hTs, hTt] at eT
  obtain rfl : v₁ = v₃ := congrFun eC 2
  obtain rfl : v₀ = v₂ := congrFun eD 0
  obtain rfl : v₀ = v₄ := congrFun eT 2
  obtain rfl : v₁ = a := ha
  obtain rfl : v₀ = b := hb
  obtain ⟨η, ε, h₁, h₂⟩ := exists_zigzag_of_chain (hS := hS) f₀ f₁ f₂ f₃ hω
  exact ⟨f₁, f₀, nonempty_strictAdjunction hf η ε h₁ h₂, ComposableArrows.ext₁ rfl rfl
    ((Category.id_comp _).trans (Category.comp_id _)).symm⟩

end HigherFusion
