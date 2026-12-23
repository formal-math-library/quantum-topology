import Canon.Bridge.Proofs.InfinityCat.KanExtensions.BaseChange
import Canon.Bridge.Proofs.InfinityCat.KanExtensions.Transitivity
import Canon.Lemmas.InfinityCat.ComparisonMap

/-!
# Colimit invariance sees mapping spaces

Let `q : X ⟶ D` be a right fibration that preserves colimit cocones under precomposition, with
fibre `i : F ⟶ X` over a vertex `d`.  Every map from the fibre to a mapping space of a
quasicategory with the colimits needed for left Kan extension along `d` and `i` is homotopic to a
constant map: it extends to a cocone on `X` under the pullback of the left Kan extension of an
object along `d`, and such a cocone factors through the pullback of a colimit cocone on `D`.

See more: Lurie, *Higher topos theory*, Theorem 4.1.3.1.

## Main results

* `InfinityCat.KanExtensions.exists_cls_of_isExtendedAt`
* `InfinityCat.KanExtensions.exists_homotopy_const_of_invariance`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits
open CartesianMonoidalCategory (fst snd lift)
open SSet (mapCollage toPt_o)
open SSet.mapCollage (IsSource inclSource inclBase toBase mapSquare)
open InfinityCat.MapEdge (cls)

universe u

noncomputable section

namespace InfinityCat.KanExtensions

variable {C D E X F : SSet.{u}} [SSet.Quasicategory E]

/-- A composite of classes stays one after precomposition. -/
theorem cls_whiskerRight_of_comp (w : C ⟶ D) {f g k : D ⟶ E} {a b c : D ⊗ Δ[1] ⟶ E}
    {a₀ : SSet.ι₀ ≫ a = f} {a₁ : SSet.ι₁ ≫ a = g} {b₀ : SSet.ι₀ ≫ b = g}
    {b₁ : SSet.ι₁ ≫ b = k} {c₀ : SSet.ι₀ ≫ c = f} {c₁ : SSet.ι₁ ≫ c = k}
    (h : cls a a₀ a₁ ≫ cls b b₀ b₁ = cls c c₀ c₁) {f' g' k' : C ⟶ E}
    {a' b' c' : C ⊗ Δ[1] ⟶ E} (ha : w ▷ Δ[1] ≫ a = a') (hb : w ▷ Δ[1] ≫ b = b')
    (hc : w ▷ Δ[1] ≫ c = c')
    (a₀' : SSet.ι₀ ≫ a' = f') (a₁' : SSet.ι₁ ≫ a' = g') (b₀' : SSet.ι₀ ≫ b' = g')
    (b₁' : SSet.ι₁ ≫ b' = k') (c₀' : SSet.ι₀ ≫ c' = f') (c₁' : SSet.ι₁ ≫ c' = k') :
    cls a' a₀' a₁' ≫ cls b' b₀' b₁' = cls c' c₀' c₁' := by
  obtain ⟨σ, s₂, s₀, s₁⟩ := (MapEdge.cls_comp_cls_iff a b c a₀ a₁ b₀ b₁ c₀ c₁).1 h
  refine (MapEdge.cls_comp_cls_iff _ _ _ _ _ _ _ _ _).2 ⟨w ▷ Δ[2] ≫ σ, ?_, ?_, ?_⟩
  · rw [whisker_exchange_assoc, s₂, ha]
  · rw [whisker_exchange_assoc, s₀, hb]
  · rw [whisker_exchange_assoc, s₁, hc]

variable [SSet.Quasicategory C] [SSet.Quasicategory D]

/-- From a left extended map to any map with the same values on the source there is a
transformation whose class restricts to the identity there. -/
theorem exists_cls_of_isExtendedAt {f : C ⟶ D} {G H : mapCollage f ⟶ E} {F₀ : C ⟶ E}
    (hG : ∀ x, IsExtendedAt (IsSource f) G ((inclBase f).app _ x))
    (hGF : inclSource f ≫ G = F₀) (hHF : inclSource f ≫ H = F₀) (hF : HasColimitsAlong f F₀) :
    ∃ (t : mapCollage f ⊗ Δ[1] ⟶ E) (t₀ : SSet.ι₀ ≫ t = G) (t₁ : SSet.ι₁ ≫ t = H),
      cls (inclSource f ▷ Δ[1] ≫ t) (f := F₀) (g := F₀)
        (by rw [SSet.ι₀_comp_assoc, t₀, hGF]) (by rw [SSet.ι₁_comp_assoc, t₁, hHF]) = 𝟙 _ := by
  have := HomInitial.quasicategory_point.{u}
  let o : (Δ[0] : SSet.{u}) _⦋0⦌ := SSet.stdSimplex.obj₀Equiv.symm 0
  have hfst : ∀ {M : SSet.{u}} (y : (Δ[0] : SSet.{u}) _⦋0⦌),
      fibreIncl y ≫ fst M Δ[0] = 𝟙 M := fun y ↦ CartesianMonoidalCategory.lift_fst _ _
  obtain ⟨G₀, a, b, hG₀, a₀, a₁, b₀, b₁, ha, hb⟩ :=
    exists_isLeftExtended_span (Y := Δ[0]) (G := fst _ _ ≫ G) (H := fst _ _ ≫ H)
      (by simp only [CartesianMonoidalCategory.whiskerRight_fst_assoc, hGF, hHF])
      fun y ↦ by rw [← Category.assoc (fibreIncl y), hfst, Category.id_comp, hGF]; exact hF
  let j : mapCollage f ⟶ mapCollage f ⊗ Δ[0] := fibreIncl o
  let A := j ▷ Δ[1] ≫ a
  let B := j ▷ Δ[1] ≫ b
  have hji : inclSource f ≫ j = fibreIncl o ≫ inclSource f ▷ Δ[0] := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;> simp [j, fibreIncl, SSet.comp_const]
  have hsrc : ∀ {x : (mapCollage f ⊗ Δ[0]) ⊗ Δ[1] ⟶ E},
      (inclSource f ▷ Δ[0]) ▷ Δ[1] ≫ x = fst _ _ ≫ inclSource f ▷ Δ[0] ≫ fst _ _ ≫ G →
      inclSource f ▷ Δ[1] ≫ j ▷ Δ[1] ≫ x = fst _ _ ≫ F₀ := fun {x} hx ↦ by
    rw [← comp_whiskerRight_assoc, hji, comp_whiskerRight_assoc, hx,
      CartesianMonoidalCategory.whiskerRight_fst_assoc,
      CartesianMonoidalCategory.whiskerRight_fst_assoc, reassoc_of% hfst, hGF]
  have A₀ : SSet.ι₀ ≫ A = j ≫ G₀ := by rw [SSet.ι₀_comp_assoc, a₀]
  have A₁ : SSet.ι₁ ≫ A = G := by rw [SSet.ι₁_comp_assoc, a₁, reassoc_of% hfst]
  have B₀ : SSet.ι₀ ≫ B = j ≫ G₀ := by rw [SSet.ι₀_comp_assoc, b₀]
  have B₁ : SSet.ι₁ ≫ B = H := by rw [SSet.ι₁_comp_assoc, b₁, reassoc_of% hfst]
  have hA : IsInvertibleTransformation A := fun x ↦ by
    have hinv := isInvertibleTransformation_of_isLeftExtended a ha (a₀ ▸ hG₀) (a₁ ▸ fun x y ↦ by
      rw [← Category.assoc (fibreIncl y), hfst, Category.id_comp]; exact hG x)
    refine isInvertibleEdge_of_edge_eq (f := SSet.Edge.mk' _) ?_ (hinv (j.app _ x))
    refine congrArg SSet.yonedaEquiv ?_
    rw [← Category.assoc (lift _ _), CartesianMonoidalCategory.lift_whiskerRight, SSet.const_comp]
  have := MapEdge.isIso_cls A A₀ A₁ hA
  obtain ⟨t, t₀, t₁, ht⟩ := MapEdge.exists_cls_eq (inv (cls A A₀ A₁) ≫ cls B B₀ B₁)
  refine ⟨t, t₀, t₁, ?_⟩
  have hF₀ : inclSource f ≫ j ≫ G₀ = F₀ := by
    rw [← A₀, ← SSet.ι₀_comp_assoc, hsrc ha, SSet.ι₀_fst_assoc]
  have h := cls_whiskerRight_of_comp (inclSource f) (a₀ := A₀) (a₁ := A₁) (b₀ := t₀) (b₁ := t₁)
    (c₀ := B₀) (c₁ := B₁) (by rw [ht, IsIso.hom_inv_id_assoc]) (hsrc ha) rfl (hsrc hb)
    (f' := F₀) (g' := F₀) (k' := F₀) (SSet.ι₀_fst_assoc _ _) (SSet.ι₁_fst_assoc _ _)
    (by rw [SSet.ι₀_comp_assoc, t₀, hGF]) (by rw [SSet.ι₁_comp_assoc, t₁, hHF])
    (SSet.ι₀_fst_assoc _ _) (SSet.ι₁_fst_assoc _ _)
  rw [MapEdge.cls_fst, Category.id_comp] at h
  exact h

variable [SSet.Quasicategory X] [SSet.Quasicategory F]

omit [SSet.Quasicategory C] in
/-- If precomposition with a right fibration keeps colimit cocones, every map from its fibre over
`d` to a mapping space is homotopic to a constant one, given the colimits for left Kan extension
along `d` and along the inclusion of the fibre. -/
theorem exists_homotopy_const_of_invariance {q : X ⟶ D} (hq : SSet.IsRightFibration_o q)
    {d : D _⦋0⦌} {i : F ⟶ X}
    (hpb : IsPullback (toPt_o F) i (SSet.const d : (Δ[0] : SSet.{u}) ⟶ D) q)
    (hE : ∀ G : (Δ[0] : SSet.{u}) ⟶ E, HasColimitsAlong (SSet.const d) G) {z w : E _⦋0⦌}
    (hz : HasColimitsAlong i (SSet.const z)) (hw : HasColimitsAlong i (SSet.const w))
    (hinv : ∀ (k : D ⊗ Δ[1] ⟶ E) (e : E _⦋0⦌),
      SSet.IsColimitCylinder k e → SSet.IsColimitCylinder (q ▷ Δ[1] ≫ k) e)
    (c : F ⟶ SSet.mapSpace E z w) :
    ∃ v : (SSet.mapSpace E z w) _⦋0⦌, Nonempty (SSet.Homotopy c (SSet.const v)) := by
  have := HomInitial.quasicategory_point.{u}
  have : SSet.Quasicategory (Δ[1] : SSet.{u}) :=
    InfinityCat.quasicategory_of_iso (SSet.stdSimplex.isoNerve 1).symm
  -- the left Kan extension of `z` along `d`, with a colimit
  obtain ⟨G₁, hG₁, hG₁e⟩ := exists_isLeftExtended (SSet.const d : (Δ[0] : SSet.{u}) ⟶ D) (Y := Δ[0])
    (SSet.const z) fun _ ↦ hE _
  let o : (Δ[0] : SSet.{u}) _⦋0⦌ := SSet.stdSimplex.obj₀Equiv.symm 0
  let G := fibreIncl o ≫ G₁
  have hG : inclSource _ ≫ G = SSet.const z := by
    have e : inclSource (SSet.const d : (Δ[0] : SSet.{u}) ⟶ D) ≫ fibreIncl o =
        fibreIncl o ≫ inclSource _ ▷ Δ[0] := by
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;> simp [fibreIncl, SSet.comp_const]
    rw [reassoc_of% e, hG₁, SSet.comp_const]
  obtain ⟨k, e, hk₀, hk⟩ := exists_isColimitCylinder_inclBase_of_const hE fun x ↦ hG₁e x o
  -- its pullback to the collage of the fibre, and the given transformation extended to it
  let sq := mapSquare hpb.w.symm
  have hG' : ∀ x, IsExtendedAt (IsSource i) (sq ≫ G) ((inclBase i).app _ x) := fun x ↦
    isExtendedAt_mapSquare hq hpb G x (hG₁e _ o)
  have hG'z : inclSource i ≫ sq ≫ G = SSet.const z := by
    rw [SSet.mapCollage.inclSource_mapSquare_assoc, hG, SSet.comp_const]
  let γ := MapSpace.family c
  obtain ⟨K, hK, hKe⟩ := exists_isLeftExtended i γ fun y ↦ by
    obtain ⟨j, rfl⟩ := SSet.stdSimplex.obj₀Equiv.symm.surjective y
    obtain rfl | rfl := (by decide : ∀ a : Fin 2, a = 0 ∨ a = 1) j
    · exact (MapSpace.ι₀_family c).symm ▸ hz
    · exact (MapSpace.ι₁_family c).symm ▸ hw
  have hK₀ : inclSource i ≫ SSet.ι₀ ≫ K = SSet.const z := by
    rw [← SSet.ι₀_comp_assoc, hK, MapSpace.ι₀_family]
  have hK₁ : inclSource i ≫ SSet.ι₁ ≫ K = SSet.const w := by
    rw [← SSet.ι₁_comp_assoc, hK, MapSpace.ι₁_family]
  obtain ⟨s, s₀, s₁, hs⟩ := exists_cls_of_isExtendedAt hG' hG'z hK₀ hz
  obtain ⟨t, t₀, t₁, ht⟩ := exists_cls_of_isExtendedAt (G := SSet.ι₁ ≫ K) (H := SSet.const w)
    (fun x ↦ hKe x (SSet.stdSimplex.obj₀Equiv.symm 1)) hK₁ (SSet.comp_const _ _) hw
  obtain ⟨r, r₀, r₁, hr⟩ := MapEdge.exists_cls_eq (cls s s₀ s₁ ≫ cls K rfl rfl)
  obtain ⟨T, T₀, T₁, hT⟩ := MapEdge.exists_cls_eq (cls r r₀ r₁ ≫ cls t t₀ t₁)
  let S := inclSource i ▷ Δ[1] ≫ T
  have S₀ : SSet.ι₀ ≫ S = SSet.const z := by rw [SSet.ι₀_comp_assoc, T₀, hG'z]
  have S₁ : SSet.ι₁ ≫ S = SSet.const w := by rw [SSet.ι₁_comp_assoc, T₁, SSet.comp_const]
  have hS : cls S S₀ S₁ = MapSpace.cls c := by
    have h₁ := cls_whiskerRight_of_comp (inclSource i) hr.symm (f' := SSet.const z)
      (g' := SSet.const z) (k' := SSet.const w) rfl hK rfl
      (by rw [SSet.ι₀_comp_assoc, s₀, hG'z]) (by rw [SSet.ι₁_comp_assoc, s₁, hK₀])
      (MapSpace.ι₀_family c) (MapSpace.ι₁_family c)
      (by rw [SSet.ι₀_comp_assoc, r₀, hG'z]) (by rw [SSet.ι₁_comp_assoc, r₁, hK₁])
    have h₂ := cls_whiskerRight_of_comp (inclSource i) hT.symm (f' := SSet.const z)
      (g' := SSet.const w) (k' := SSet.const w) rfl rfl rfl
      (by rw [SSet.ι₀_comp_assoc, r₀, hG'z]) (by rw [SSet.ι₁_comp_assoc, r₁, hK₁])
      (by rw [SSet.ι₀_comp_assoc, t₀, hK₁]) (by rw [SSet.ι₁_comp_assoc, t₁, SSet.comp_const])
      S₀ S₁
    rw [hs, Category.id_comp] at h₁
    rw [ht, Category.comp_id] at h₂
    exact h₂.symm.trans h₁.symm
  -- the extension on the base is natural along the unit
  let η := inclSource (SSet.const d : (Δ[0] : SSet.{u}) ⟶ D) ▷ Δ[1] ≫ toBase _ ≫ G
  let v : E _⦋0⦌ := (inclBase (SSet.const d : (Δ[0] : SSet.{u}) ⟶ D) ≫ G).app _ d
  have η₀ : SSet.ι₀ ≫ η = SSet.const z := by
    rw [SSet.ι₀_comp_assoc, reassoc_of% SSet.mapCollage.ι₀_toBase, hG]
  have η₁ : SSet.ι₁ ≫ η = SSet.const v := by
    rw [SSet.ι₁_comp_assoc, reassoc_of% SSet.mapCollage.ι₁_toBase,
      SSet.mapCollage.inclSource_proj_assoc, SSet.const_comp]
  let dk := (SSet.const d : (Δ[0] : SSet.{u}) ⟶ D) ▷ Δ[1] ≫ k
  have dk₀ : SSet.ι₀ ≫ dk = SSet.const v := by rw [SSet.ι₀_comp_assoc, hk₀, SSet.const_comp]
  have hk₁ : SSet.ι₁ ≫ k = SSet.const e := (isColimitCocone_iff_isColimitCylinder.2 hk).choose
  have dk₁ : SSet.ι₁ ≫ dk = SSet.const e := by rw [SSet.ι₁_comp_assoc, hk₁, SSet.comp_const]
  let qk := q ▷ Δ[1] ≫ k
  have qk₀ : SSet.ι₀ ≫ qk = q ≫ inclBase _ ≫ G := by rw [SSet.ι₀_comp_assoc, hk₀]
  have qk₁ : SSet.ι₁ ≫ qk = SSet.const e := by rw [SSet.ι₁_comp_assoc, hk₁, SSet.comp_const]
  let b := inclBase i ▷ Δ[1] ≫ T
  have b₀ : SSet.ι₀ ≫ b = q ≫ inclBase _ ≫ G := by
    rw [SSet.ι₀_comp_assoc, T₀, SSet.mapCollage.inclBase_mapSquare_assoc]
  have b₁ : SSet.ι₁ ≫ b = SSet.const w := by rw [SSet.ι₁_comp_assoc, T₁, SSet.comp_const]
  obtain ⟨u, hu⟩ :=
    (isColimitCocone_iff_isColimitCylinder.2 (hinv k e hk)).exists_cls_comp_constCls_eq qk₀ qk₁
      (cls b b₀ b₁)
  obtain ⟨y, y₀, y₁, hy⟩ := MapEdge.exists_cls_eq (cls dk dk₀ dk₁ ≫ constCls Δ[0] u)
  obtain ⟨γ₀, γ₀₀, γ₀₁, hγ₀⟩ := MapEdge.exists_cls_eq (cls η η₀ η₁ ≫ cls y y₀ y₁)
  -- everything is pulled back from the point
  let p := toPt_o F
  have hp₀ : ∀ {x : (Δ[0] : SSet.{u}) ⊗ Δ[1] ⟶ E} {a : E _⦋0⦌},
      SSet.ι₀ ≫ x = SSet.const a → SSet.ι₀ ≫ p ▷ Δ[1] ≫ x = SSet.const a := fun h ↦ by
    rw [SSet.ι₀_comp_assoc, h, SSet.comp_const]
  have hp₁ : ∀ {x : (Δ[0] : SSet.{u}) ⊗ Δ[1] ⟶ E} {a : E _⦋0⦌},
      SSet.ι₁ ≫ x = SSet.const a → SSet.ι₁ ≫ p ▷ Δ[1] ≫ x = SSet.const a := fun h ↦ by
    rw [SSet.ι₁_comp_assoc, h, SSet.comp_const]
  let ib := i ▷ Δ[1] ≫ b
  have hiq : i ≫ q = p ≫ SSet.const d := hpb.w.symm
  have ib₀ : SSet.ι₀ ≫ ib = SSet.const v := by
    rw [SSet.ι₀_comp_assoc, b₀, reassoc_of% hiq, SSet.const_comp, SSet.comp_const]
  have ib₁ : SSet.ι₁ ≫ ib = SSet.const w := by rw [SSet.ι₁_comp_assoc, b₁, SSet.comp_const]
  have hb' : cls (p ▷ Δ[1] ≫ y) (hp₀ y₀) (hp₁ y₁) = cls ib ib₀ ib₁ := by
    have h₁ := cls_whiskerRight_of_comp p hy.symm rfl rfl rfl (hp₀ dk₀) (hp₁ dk₁)
      (hp₀ (ι₀_constEdge u)) (hp₁ (ι₁_constEdge u)) (hp₀ y₀) (hp₁ y₁)
    have h₂ := cls_whiskerRight_of_comp i hu (a' := p ▷ Δ[1] ≫ dk)
      (b' := p ▷ Δ[1] ≫ constEdge Δ[0] u)
      (by rw [← comp_whiskerRight_assoc, hiq, comp_whiskerRight_assoc])
      (by simp only [constEdge, CartesianMonoidalCategory.whiskerRight_snd_assoc]) rfl
      (hp₀ dk₀) (hp₁ dk₁) (hp₀ (ι₀_constEdge u)) (hp₁ (ι₁_constEdge u)) ib₀ ib₁
    exact h₁.symm.trans h₂
  let a := inclSource i ▷ Δ[1] ≫ toBase i
  have haG : a ≫ sq ≫ G = p ▷ Δ[1] ≫ η := by
    rw [Category.assoc, SSet.mapCollage.toBase_mapSquare_assoc, ← comp_whiskerRight_assoc,
      SSet.mapCollage.inclSource_mapSquare, comp_whiskerRight_assoc]
  have sqN := MapEdge.cls_square (a ▷ Δ[1] ≫ T) (f := SSet.const z) (g := SSet.const v)
    (g' := SSet.const w) (k := SSet.const w) (p ▷ Δ[1] ≫ η) ib S (fst _ _ ≫ SSet.const w)
    (hp₀ η₀) (hp₁ η₁) ib₀ ib₁ S₀ S₁ (SSet.ι₀_fst_assoc _ _) (SSet.ι₁_fst_assoc _ _)
    (by rw [SSet.ι₀_comp_assoc, T₀, haG])
    (by
      rw [← comp_whiskerRight_assoc, SSet.ι₁_comp_assoc, SSet.mapCollage.ι₁_toBase,
        SSet.mapCollage.inclSource_proj_assoc, comp_whiskerRight_assoc])
    (by rw [← comp_whiskerRight_assoc, SSet.ι₀_comp_assoc, SSet.mapCollage.ι₀_toBase,
      Category.comp_id])
    (by rw [SSet.ι₁_comp_assoc, T₁, SSet.comp_const, SSet.comp_const])
  rw [MapEdge.cls_fst, Category.comp_id, hS, ← hb'] at sqN
  have h₃ := cls_whiskerRight_of_comp p hγ₀.symm rfl rfl rfl (hp₀ η₀) (hp₁ η₁) (hp₀ y₀) (hp₁ y₁)
    (hp₀ γ₀₀) (hp₁ γ₀₁)
  obtain ⟨φ, hφ⟩ := MapSpace.exists_family_eq γ₀ γ₀₀ γ₀₁
  have hc : MapSpace.cls c = MapSpace.cls (p ≫ φ) := by
    refine sqN.symm.trans (h₃.trans ?_)
    show _ = cls (MapSpace.family (p ≫ φ)) _ _
    simp only [MapSpace.family_comp, hφ]
  obtain ⟨x, rfl⟩ : ∃ x, φ = SSet.const x :=
    ⟨SSet.yonedaEquiv φ, (SSet.yonedaEquiv.symm_apply_apply φ).symm.trans
      (SSet.yonedaEquiv_symm_zero _)⟩
  rw [SSet.comp_const] at hc
  exact ⟨x, (MapSpace.nonempty_homotopy_iff c (SSet.const x)).2 hc⟩

end InfinityCat.KanExtensions
