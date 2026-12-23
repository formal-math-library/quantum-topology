/-
Coherence of the spaces of disjoint unions of allowed defect surfaces.
-/
import Canon.DefectTQFT.RTDefect.Proofs.ClassSplit.MixedCoherence
import Canon.DefectTQFT.RTDefect.Proofs.Classes.Ideal
import Canon.DefectTQFT.RTDefect.Proofs.Classes.Renaming
import Canon.DefectTQFT.RTDefect.Proofs.Classes.Union
import Canon.Lemmas.DefectTQFT.Bord.StructureMaps

/-!
# Coherence for disjoint unions of allowed surfaces

The renaming cylinders that rebracket, exchange or drop summands of allowed surfaces act as the
canonical isomorphisms of unions of mixed surfaces, so the isomorphisms of unions and the unit
satisfy the conditions of a symmetric monoidal functor.

## Main definitions and results

* `FieldTheoryResults.RTDefect.mixedRename_comp_renaming`: renaming cylinders between unions.
* `FieldTheoryResults.RTDefect.defectEmptyIso`: the space of an empty surface is the line.
* `FieldTheoryResults.RTDefect.defectSumIso_associativity`, `FieldTheoryResults.RTDefect.defectSumIso_braided`,
  `FieldTheoryResults.RTDefect.defectSumIso_leftUnitality`, `FieldTheoryResults.RTDefect.defectSumIso_rightUnitality`.
-/

open Set Function CategoryTheory MonoidalCategory TensorCat BordismB
open DefectTQFT DefectTQFT.StratifiedComplex DefectTQFT.RTDefect
open DefectTQFT.RTDefect.DefectSurface

noncomputable section

universe w v

namespace FieldTheoryResults.RTDefect

section Points

variable {D : DefectData.{w} 3} {S T U : DefectSurface D}

/-- The complex of a union of surfaces. -/
theorem complex_isSum (h : IsSum S T U) :
    U.shape.complex = sumComplex S.shape.complex T.shape.complex := by
  obtain ⟨R, v, hR, rfl, -⟩ := h
  rfl

/-- A point of the first summand in a union, with its markings. -/
theorem exists_evenPoint_isSum (h : IsSum S T U) (a : S.shape.complex.Space) :
    ∃ z : U.shape.complex.Space, z.1 = markPoint (2 * ·) S.shape.complex.vertexFinset a.1 ∧
      ∀ f g : ℕ → ℕ, (∀ v ∈ S.shape.complex.vertices, f (2 * v) = g v) →
        markPoint f U.shape.complex.vertexFinset z.1 =
          markPoint g S.shape.complex.vertexFinset a.1 := by
  obtain ⟨R, v, hR, rfl, -⟩ := h
  exact ⟨evenPoint S.shape.complex T.shape.complex a, rfl,
    fun f g hfg => markPoint_evenPoint hfg a⟩

/-- A point of the second summand in a union, with its markings. -/
theorem exists_oddPoint_isSum (h : IsSum S T U) (a : T.shape.complex.Space) :
    ∃ z : U.shape.complex.Space, z.1 = markPoint (2 * · + 1) T.shape.complex.vertexFinset a.1 ∧
      ∀ f g : ℕ → ℕ, (∀ v ∈ T.shape.complex.vertices, f (2 * v + 1) = g v) →
        markPoint f U.shape.complex.vertexFinset z.1 =
          markPoint g T.shape.complex.vertexFinset a.1 := by
  obtain ⟨R, v, hR, rfl, -⟩ := h
  exact ⟨oddPoint S.shape.complex T.shape.complex a, rfl,
    fun f g hfg => markPoint_oddPoint hfg a⟩

/-- An empty surface has no point. -/
theorem isEmpty_of_isEmptySurface (h : IsEmptySurface U) :
    IsEmpty U.toExtendedSurface.surface.carrier := by
  rw [show U.toExtendedSurface = BordismB.ExtendedSurface.empty from h]
  infer_instance

/-- The complex of an empty surface is empty. -/
theorem complex_isEmptySurface (h : IsEmptySurface U) :
    U.shape.complex = StratifiedComplex.empty D.Label 1 := by
  have hnone : ∀ s, U.shape.complex.label s = none := fun s => by
    by_contra hs
    obtain ⟨w, -⟩ := exists_support_eq (mem_faces.2 (Option.isSome_iff_ne_none.2 hs) :
      s ∈ U.shape.complex.faces)
    exact (isEmpty_of_isEmptySurface h).false (surfaceSpace U w)
  refine ext_of_isTop hnone fun s hs => ?_
  obtain ⟨x, hx, -⟩ := hs
  rw [hnone] at hx
  cases hx

/-- The marking of a complex by the identity. -/
theorem markPoint_id_space (a : S.shape.complex.Space) :
    markPoint id S.shape.complex.vertexFinset a.1 = a.1 := by
  funext v
  rw [markPoint_id]
  dsimp only
  split_ifs with hv
  · rfl
  · exact (a.2.2.1 v hv).symm

end Points

variable {k : Type v} [Field k] {ι : Type (v + 1)} {C : ι → Type (v + 1)}
  [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)]
  [∀ i, MonoidalCategory (C i)] [∀ i, MonoidalPreadditive (C i)]
  [∀ i, MonoidalLinear k (C i)] [∀ i, BraidedCategory (C i)] [∀ i, RigidCategory (C i)]
  {θ : ∀ i, 𝟭 (C i) ≅ 𝟭 (C i)} (hθ : ∀ i, IsModular k (θ i))
  {P : ∀ i j, FoldedProduct k (θ i) (θ j)}
  {E : ∀ {n : ℕ} (f : Fin n → ι), RegionProduct k fun a => θ (f a)}
  {D : ι → k} {Z : ∀ r, RTTheory k (θ r) (D r)} {val : ∀ r, WallValues (Z r)}
  {hne : ∀ r, HasStates (θ r)} (hv : ∀ r, IsWallValue (Z r) (val r)) {κ : k} (hκ : κ ≠ 0)
  (hw : IsWeightFactor val hne κ) (u : EmptyUnits val hne)

omit [∀ i, MonoidalPreadditive (C i)] [∀ i, MonoidalLinear k (C i)] in
include hv hκ hw in
/-- **A renaming cylinder between two surfaces identified with one** acts as the change of
identification when that renames the vertices. -/
theorem mixedRename_comp_renaming {L L' : DefectSurface (rtDefectData P E)}
    (hL : UsesOnly (allowedLabels P E) L.shape.complex)
    (hL' : UsesOnly (allowedLabels P E) L'.shape.complex) {f : ℕ → ℕ}
    (hf : Set.InjOn f L.shape.complex.vertices)
    (hN : L'.shape.complex = L.shape.complex.map f)
    {X : MixedSurface θ} (g₁ : MixedIso X (defectMixedSurface hθ hL))
    (g₂ : MixedIso X (defectMixedSurface hθ hL'))
    (hp : ∀ p, ∃ (z : L.shape.complex.Space) (z' : L'.shape.complex.Space),
      g₁.toDiffeomorph p = surfaceSpace L z ∧ g₂.toDiffeomorph p = surfaceSpace L' z' ∧
        z'.1 = markPoint f L.shape.complex.vertexFinset z.1)
    {A : DefectCobordism L L'} (hA : UsesOnly (allowedLabels P E) A.shape.complex)
    (hr : A.IsRenaming f) :
    mixedRename κ u g₁ ≫ mixedMap κ u (defectMixedBordism hθ hL hL' A hA) =
      mixedRename κ u g₂ := by
  let G := g₁.symm.trans g₂
  have hg : ∀ (z : L.shape.complex.Space) (z' : L'.shape.complex.Space),
      z'.1 = markPoint f L.shape.complex.vertexFinset z.1 →
        G.toDiffeomorph (surfaceSpace L z) = surfaceSpace L' z' := by
    intro z z' hz
    obtain ⟨p, hp'⟩ := g₁.toDiffeomorph.surjective (surfaceSpace L z)
    obtain ⟨w, w', h₁, h₂, h₃⟩ := hp p
    obtain rfl : w = z := (surfaceSpace L).injective (h₁.symm.trans hp')
    obtain rfl : w' = z' := Subtype.ext (h₃.trans hz.symm)
    show g₂.toDiffeomorph (g₁.toDiffeomorph.symm (surfaceSpace L w)) = _
    exact (congrArg g₂.toDiffeomorph ((congrArg g₁.toDiffeomorph.symm hp'.symm).trans
      (g₁.toDiffeomorph.symm_apply_apply p))).trans h₂
  rw [mixedMap_renaming hθ hL hL' hf hN G.toDiffeomorph G.preserves hg hv κ u G.comap_lagrangian
    hA hr, mixedRename_trans hv hκ hw]
  exact mixedRename_congr κ u (Diffeomorph.ext fun x =>
    congrArg g₂.toDiffeomorph (g₁.toDiffeomorph.symm_apply_apply x))

omit [∀ i, MonoidalPreadditive (C i)] [∀ i, MonoidalLinear k (C i)] in
include hv in
/-- A union with an unchanged second summand. -/
theorem mixedRename_whiskerRight (hκ : κ ≠ 0) (hu : u.IsMultiplicative hv)
    {X X' Y : MixedSurface θ} (g : MixedIso X X') :
    mixedRename κ u g ▷ mixedSpace val hne Y ≫ (mixedSumIso X' Y hv u).hom =
      (mixedSumIso X Y hv u).hom ≫ mixedRename κ u (g.sumCongr (MixedIso.refl Y)) := by
  rw [← mixedSumIso_rename hv hκ u hu, mixedRename_refl hv, tensorHom_id]

omit [∀ i, MonoidalPreadditive (C i)] [∀ i, MonoidalLinear k (C i)] in
include hv in
/-- A union with an unchanged first summand. -/
theorem mixedRename_whiskerLeft (hκ : κ ≠ 0) (hu : u.IsMultiplicative hv)
    {X Y Y' : MixedSurface θ} (g : MixedIso Y Y') :
    mixedSpace val hne X ◁ mixedRename κ u g ≫ (mixedSumIso X Y' hv u).hom =
      (mixedSumIso X Y hv u).hom ≫ mixedRename κ u ((MixedIso.refl X).sumCongr g) := by
  rw [← mixedSumIso_rename hv hκ u hu, mixedRename_refl hv, id_tensorHom]

omit [∀ i, MonoidalPreadditive (C i)] [∀ i, MonoidalLinear k (C i)] in
/-- **The isomorphisms of unions are associative.** -/
theorem defectSumIso_associativity (hu : u.IsMultiplicative hv)
    {R S T RS ST L L' : DefectSurface (rtDefectData P E)} (hRS : IsSum R S RS)
    (hL : IsSum RS T L) (hST : IsSum S T ST) (hL' : IsSum R ST L')
    (qR : UsesOnly (allowedLabels P E) R.shape.complex)
    (qS : UsesOnly (allowedLabels P E) S.shape.complex)
    (qT : UsesOnly (allowedLabels P E) T.shape.complex)
    (qRS : UsesOnly (allowedLabels P E) RS.shape.complex)
    (qST : UsesOnly (allowedLabels P E) ST.shape.complex)
    (qL : UsesOnly (allowedLabels P E) L.shape.complex)
    (qL' : UsesOnly (allowedLabels P E) L'.shape.complex) (A : DefectCobordism L L')
    (hA : UsesOnly (allowedLabels P E) A.shape.complex) (hr : A.IsRenaming assocRename) :
    (defectSumIso hθ hRS qR qS qRS hv hκ hw u).hom ▷
        mixedSpace val hne (defectMixedSurface hθ qT) ≫
      (defectSumIso hθ hL qRS qT qL hv hκ hw u).hom ≫
        mixedMap κ u (defectMixedBordism hθ qL qL' A hA) =
      (α_ _ _ _).hom ≫ mixedSpace val hne (defectMixedSurface hθ qR) ◁
          (defectSumIso hθ hST qS qT qST hv hκ hw u).hom ≫
        (defectSumIso hθ hL' qR qST qL' hv hκ hw u).hom := by
  have hmap : L'.shape.complex = L.shape.complex.map assocRename := by
    rw [complex_isSum hL', complex_isSum hST, complex_isSum hL, complex_isSum hRS]
    exact (map_assocRename _ _ _).symm
  let gRS := unionIso hθ hRS qR qS qRS
  let gST := unionIso hθ hST qS qT qST
  let gL := unionIso hθ hL qRS qT qL
  let gL' := unionIso hθ hL' qR qST qL'
  let g₁ := (gRS.sumCongr (MixedIso.refl _)).trans gL
  let g₂ := (MixedIso.sumAssoc (defectMixedSurface hθ qR) (defectMixedSurface hθ qS)
    (defectMixedSurface hθ qT)).trans (((MixedIso.refl _).sumCongr gST).trans gL')
  have hpt : ∀ p, ∃ (z : L.shape.complex.Space) (z' : L'.shape.complex.Space),
      g₁.toDiffeomorph p = surfaceSpace L z ∧ g₂.toDiffeomorph p = surfaceSpace L' z' ∧
        z'.1 = markPoint assocRename L.shape.complex.vertexFinset z.1 := by
    rintro ((p | p) | p)
    · obtain ⟨a, rfl⟩ := (surfaceSpace R).surjective p
      obtain ⟨y, hy, hy'⟩ := exists_evenPoint_isSum hRS a
      obtain ⟨z, hz, hz'⟩ := exists_evenPoint_isSum hL y
      obtain ⟨z', hz₁, -⟩ := exists_evenPoint_isSum hL' a
      refine ⟨z, z', (congrArg (fun q => gL.toDiffeomorph (Sum.inl q))
        (unionIso_inl hθ hRS qR qS qRS a y hy)).trans (unionIso_inl hθ hL qRS qT qL y z hz),
        unionIso_inl hθ hL' qR qST qL' a z' hz₁, hz₁.trans ?_⟩
      rw [hz' assocRename _ (fun v _ => rfl), hy' (fun v => assocRename (2 * v)) (2 * ·)
        fun v _ => assocRename_four_mul v]
    · obtain ⟨a, rfl⟩ := (surfaceSpace S).surjective p
      obtain ⟨y, hy, hy'⟩ := exists_oddPoint_isSum hRS a
      obtain ⟨z, hz, hz'⟩ := exists_evenPoint_isSum hL y
      obtain ⟨y₁, hy₁, hy₁'⟩ := exists_evenPoint_isSum hST a
      obtain ⟨z', hz₁, -⟩ := exists_oddPoint_isSum hL' y₁
      refine ⟨z, z', (congrArg (fun q => gL.toDiffeomorph (Sum.inl q))
        (unionIso_inr hθ hRS qR qS qRS a y hy)).trans (unionIso_inl hθ hL qRS qT qL y z hz),
        (congrArg (fun q => gL'.toDiffeomorph (Sum.inr q))
          (unionIso_inl hθ hST qS qT qST a y₁ hy₁)).trans
            (unionIso_inr hθ hL' qR qST qL' y₁ z' hz₁), hz₁.trans ?_⟩
      have hid := hy₁' (2 * · + 1) (fun v => 2 * (2 * v) + 1) fun v _ => rfl
      rw [hz' assocRename _ (fun v _ => rfl), hy' (fun v => assocRename (2 * v))
        (fun v => 2 * (2 * v) + 1) fun v _ => assocRename_four_mul_add_two v, hid]
    · obtain ⟨a, rfl⟩ := (surfaceSpace T).surjective p
      obtain ⟨z, hz, hz'⟩ := exists_oddPoint_isSum hL a
      obtain ⟨y₁, hy₁, hy₁'⟩ := exists_oddPoint_isSum hST a
      obtain ⟨z', hz₁, -⟩ := exists_oddPoint_isSum hL' y₁
      refine ⟨z, z', unionIso_inr hθ hL qRS qT qL a z hz,
        (congrArg (fun q => gL'.toDiffeomorph (Sum.inr q))
          (unionIso_inr hθ hST qS qT qST a y₁ hy₁)).trans
            (unionIso_inr hθ hL' qR qST qL' y₁ z' hz₁), hz₁.trans ?_⟩
      have hid := hy₁' (2 * · + 1) (fun v => 2 * (2 * v + 1) + 1) fun v _ => rfl
      rw [hz' assocRename (fun v => 2 * (2 * v + 1) + 1) fun v _ => assocRename_two_mul_add_one v,
        hid]
  have hren := mixedRename_comp_renaming hθ hv hκ hw u qL qL' injective_assocRename.injOn hmap
    g₁ g₂ hpt hA hr
  simp only [defectSumIso, Iso.trans_hom, mixedRenameIso, comp_whiskerRight,
    MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [reassoc_of% (mixedRename_whiskerRight hv u hκ hu (unionIso hθ hRS qR qS qRS)),
    reassoc_of% (mixedRename_whiskerLeft hv u hκ hu (unionIso hθ hST qS qT qST)),
    ← reassoc_of% (mixedSumIso_assoc (κ := κ) hv (defectMixedSurface hθ qR)
      (defectMixedSurface hθ qS) (defectMixedSurface hθ qT) u hu),
    reassoc_of% (mixedRename_trans hv hκ hw u (gRS.sumCongr (MixedIso.refl _)) gL), hren]
  simp only [g₂, gST, gL', mixedRename_trans hv hκ hw]

omit [∀ i, MonoidalPreadditive (C i)] [∀ i, MonoidalLinear k (C i)] in
/-- **The isomorphisms of unions are symmetric.** -/
theorem defectSumIso_braided (hu : u.IsMultiplicative hv)
    {S T U U' : DefectSurface (rtDefectData P E)} (hU : IsSum S T U) (hU' : IsSum T S U')
    (qS : UsesOnly (allowedLabels P E) S.shape.complex)
    (qT : UsesOnly (allowedLabels P E) T.shape.complex)
    (qU : UsesOnly (allowedLabels P E) U.shape.complex)
    (qU' : UsesOnly (allowedLabels P E) U'.shape.complex) (B : DefectCobordism U U')
    (hB : UsesOnly (allowedLabels P E) B.shape.complex) (hr : B.IsRenaming swapRename) :
    (defectSumIso hθ hU qS qT qU hv hκ hw u).hom ≫
        mixedMap κ u (defectMixedBordism hθ qU qU' B hB) =
      (β_ _ _).hom ≫ (defectSumIso hθ hU' qT qS qU' hv hκ hw u).hom := by
  have hmap : U'.shape.complex = U.shape.complex.map swapRename := by
    rw [complex_isSum hU', complex_isSum hU]
    exact (map_swapRename _ _).symm
  let g₁ := unionIso hθ hU qS qT qU
  let g₂ := (MixedIso.sumComm (defectMixedSurface hθ qS) (defectMixedSurface hθ qT)).trans
    (unionIso hθ hU' qT qS qU')
  have hpt : ∀ p, ∃ (z : U.shape.complex.Space) (z' : U'.shape.complex.Space),
      g₁.toDiffeomorph p = surfaceSpace U z ∧ g₂.toDiffeomorph p = surfaceSpace U' z' ∧
        z'.1 = markPoint swapRename U.shape.complex.vertexFinset z.1 := by
    rintro (p | p)
    · obtain ⟨a, rfl⟩ := (surfaceSpace S).surjective p
      obtain ⟨z, hz, hz'⟩ := exists_evenPoint_isSum hU a
      obtain ⟨z', hz₁, -⟩ := exists_oddPoint_isSum hU' a
      exact ⟨z, z', unionIso_inl hθ hU qS qT qU a z hz,
        unionIso_inr hθ hU' qT qS qU' a z' hz₁,
        hz₁.trans (hz' swapRename _ fun v _ => swapRename_two_mul v).symm⟩
    · obtain ⟨a, rfl⟩ := (surfaceSpace T).surjective p
      obtain ⟨z, hz, hz'⟩ := exists_oddPoint_isSum hU a
      obtain ⟨z', hz₁, -⟩ := exists_evenPoint_isSum hU' a
      exact ⟨z, z', unionIso_inr hθ hU qS qT qU a z hz,
        unionIso_inl hθ hU' qT qS qU' a z' hz₁,
        hz₁.trans (hz' swapRename _ fun v _ => swapRename_two_mul_add_one v).symm⟩
  simp only [defectSumIso, Iso.trans_hom, mixedRenameIso, Category.assoc]
  rw [mixedRename_comp_renaming hθ hv hκ hw u qU qU' injective_swapRename.injOn hmap g₁ g₂ hpt
      hB hr,
    ← reassoc_of% (mixedSumIso_comm (κ := κ) hv (defectMixedSurface hθ qS)
      (defectMixedSurface hθ qT) u hu), mixedRename_trans hv hκ hw]

section Units

variable {F : DefectSurface (rtDefectData P E)} (hF : IsEmptySurface F)
  (qF : UsesOnly (allowedLabels P E) F.shape.complex)

variable (val hne) in
/-- **The space of an empty surface** is the line. -/
def defectEmptyIso : 𝟙_ (ModuleCat.{v} k) ≅ mixedSpace val hne (defectMixedSurface hθ qF) :=
  mixedEmptyIso val hne _ (isEmpty_of_isEmptySurface hF)

omit [∀ i, MonoidalPreadditive (C i)] [∀ i, MonoidalLinear k (C i)] in
/-- **An empty surface is a unit on the left.** -/
theorem defectSumIso_leftUnitality (hw : IsWeightFactor val hne κ)
    {S U : DefectSurface (rtDefectData P E)} (hU : IsSum F S U)
    (qS : UsesOnly (allowedLabels P E) S.shape.complex)
    (qU : UsesOnly (allowedLabels P E) U.shape.complex) (A : DefectCobordism U S)
    (hA : UsesOnly (allowedLabels P E) A.shape.complex) (hr : A.IsRenaming fun v => v / 2) :
    (λ_ (mixedSpace val hne (defectMixedSurface hθ qS))).hom =
      (defectEmptyIso hθ val hne hF qF).hom ▷ mixedSpace val hne (defectMixedSurface hθ qS) ≫
        (defectSumIso hθ hU qF qS qU hv hκ hw (emptyUnits hv hne)).hom ≫
          mixedMap κ (emptyUnits hv hne) (defectMixedBordism hθ qU qS A hA) := by
  have hc : U.shape.complex =
      sumComplex (StratifiedComplex.empty (rtDefectData P E).Label 1) S.shape.complex := by
    rw [complex_isSum hU, complex_isEmptySurface hF]
  have hf : Set.InjOn (fun v => v / 2) U.shape.complex.vertices := by
    rw [hc]
    exact injOn_half_left _
  have hmap : S.shape.complex = U.shape.complex.map fun v => v / 2 := by
    rw [hc]
    exact (map_half_left _).symm
  let g₂ := MixedIso.emptyUnion (defectMixedSurface hθ qS) (defectMixedSurface hθ qF)
    (isEmpty_of_isEmptySurface hF)
  have hpt : ∀ p, ∃ (z : U.shape.complex.Space) (z' : S.shape.complex.Space),
      (unionIso hθ hU qF qS qU).toDiffeomorph p = surfaceSpace U z ∧
        g₂.toDiffeomorph p = surfaceSpace S z' ∧
          z'.1 = markPoint (fun v => v / 2) U.shape.complex.vertexFinset z.1 := by
    rintro (p | p)
    · exact ((isEmpty_of_isEmptySurface hF).false p).elim
    · obtain ⟨a, rfl⟩ := (surfaceSpace S).surjective p
      obtain ⟨z, hz, hz'⟩ := exists_oddPoint_isSum hU a
      exact ⟨z, a, unionIso_inr hθ hU qF qS qU a z hz, rfl,
        ((hz' _ id fun v _ => show (2 * v + 1) / 2 = v by omega).trans (markPoint_id_space a)).symm⟩
  simp only [defectSumIso, defectEmptyIso, Iso.trans_hom, mixedRenameIso, Category.assoc]
  rw [mixedRename_comp_renaming hθ hv hκ hw (emptyUnits hv hne) qU qS hf hmap _ g₂ hpt hA hr]
  exact (mixedSumIso_emptyUnion hv _ _ (isEmpty_of_isEmptySurface hF)).symm

omit [∀ i, MonoidalPreadditive (C i)] [∀ i, MonoidalLinear k (C i)] in
/-- **An empty surface is a unit on the right.** -/
theorem defectSumIso_rightUnitality (hw : IsWeightFactor val hne κ)
    {S U : DefectSurface (rtDefectData P E)} (hU : IsSum S F U)
    (qS : UsesOnly (allowedLabels P E) S.shape.complex)
    (qU : UsesOnly (allowedLabels P E) U.shape.complex) (A : DefectCobordism U S)
    (hA : UsesOnly (allowedLabels P E) A.shape.complex) (hr : A.IsRenaming fun v => v / 2) :
    (ρ_ (mixedSpace val hne (defectMixedSurface hθ qS))).hom =
      mixedSpace val hne (defectMixedSurface hθ qS) ◁ (defectEmptyIso hθ val hne hF qF).hom ≫
        (defectSumIso hθ hU qS qF qU hv hκ hw (emptyUnits hv hne)).hom ≫
          mixedMap κ (emptyUnits hv hne) (defectMixedBordism hθ qU qS A hA) := by
  have hc : U.shape.complex =
      sumComplex S.shape.complex (StratifiedComplex.empty (rtDefectData P E).Label 1) := by
    rw [complex_isSum hU, complex_isEmptySurface hF]
  have hf : Set.InjOn (fun v => v / 2) U.shape.complex.vertices := by
    rw [hc]
    exact injOn_half_right _
  have hmap : S.shape.complex = U.shape.complex.map fun v => v / 2 := by
    rw [hc]
    exact (map_half_right _).symm
  let g₂ := MixedIso.unionEmpty (defectMixedSurface hθ qS) (defectMixedSurface hθ qF)
    (isEmpty_of_isEmptySurface hF)
  have hpt : ∀ p, ∃ (z : U.shape.complex.Space) (z' : S.shape.complex.Space),
      (unionIso hθ hU qS qF qU).toDiffeomorph p = surfaceSpace U z ∧
        g₂.toDiffeomorph p = surfaceSpace S z' ∧
          z'.1 = markPoint (fun v => v / 2) U.shape.complex.vertexFinset z.1 := by
    rintro (p | p)
    · obtain ⟨a, rfl⟩ := (surfaceSpace S).surjective p
      obtain ⟨z, hz, hz'⟩ := exists_evenPoint_isSum hU a
      exact ⟨z, a, unionIso_inl hθ hU qS qF qU a z hz, rfl,
        ((hz' _ id fun v _ => show 2 * v / 2 = v by omega).trans (markPoint_id_space a)).symm⟩
    · exact ((isEmpty_of_isEmptySurface hF).false p).elim
  simp only [defectSumIso, defectEmptyIso, Iso.trans_hom, mixedRenameIso, Category.assoc]
  rw [mixedRename_comp_renaming hθ hv hκ hw (emptyUnits hv hne) qU qS hf hmap _ g₂ hpt hA hr]
  exact (mixedSumIso_unionEmpty hv _ _ (isEmpty_of_isEmptySurface hF)).symm

end Units

end FieldTheoryResults.RTDefect

end
