/-
The value of topological walls read from pictures of their smooth models.
-/
import Canon.DefectTQFT.RTDefect.Proofs.Graphs.ModelRelabel
import Canon.DefectTQFT.RTDefect.Proofs.Graphs.PictureTransport
import Canon.DefectTQFT.RTDefect.Proofs.Value.Cylinder
import Canon.DefectTQFT.RTDefect.Proofs.Value.FillingUnique

/-!
# Values from pictures

A model of walls has the map of any of its pictures followed by the flip at the outgoing circles,
which turns the negative marks into positive ones.  The value of topological walls between two
states is the map of a smooth model of them.  When pictures exist and agree, this value sees
walls up to homeomorphisms relative to the ends, follows relabellings and renumberings, and is
the plain map without walls.

## Main definitions and results

* `FieldTheoryResults.RTDefect.modelMap`, `FieldTheoryResults.RTDefect.wallValue`: the maps of models and the value.
* `FieldTheoryResults.RTDefect.PicturesDetermine`: every model has pictures, all with one map.
* `FieldTheoryResults.RTDefect.wallValue_congr`, `FieldTheoryResults.RTDefect.wallValue_plain`,
  `FieldTheoryResults.RTDefect.wallValue_reweight`, `FieldTheoryResults.RTDefect.wallValue_relabelIn`,
  `FieldTheoryResults.RTDefect.wallValue_renumber_in`, `FieldTheoryResults.RTDefect.wallValue_renumber_out`.
-/

open Set Function Filter Topology CategoryTheory MonoidalCategory BordismB DGGPR
open DefectTQFT DefectTQFT.RTDefect AlgebraicTopology
open scoped Manifold ContDiff

noncomputable section

universe v u

namespace FieldTheoryResults.RTDefect

variable {k : Type v} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {D : k} (Z : RTTheory k θ D)

/-- A flip turns the negative marks of circles into positive ones. -/
abbrev FlipMaps : Type _ :=
  ∀ ⦃S : BordismB.ExtendedSurface⦄ (P : CircleModel θ S),
    Z.obj (P.marked false) ⟶ Z.obj (P.marked true)

/-- Every model of walls has a picture and all its pictures have one map. -/
structure PicturesDetermine : Prop where
  exists_isPicture : ∀ {S S' : BordismB.ExtendedSurface} {P : CircleModel θ S}
    {P' : CircleModel θ S'} {V : BordismB S.surface S'.surface} (M : WallModel k P P' V),
    ∃ G, M.IsPicture G
  map_eq : ∀ {S S' : BordismB.ExtendedSurface} {P : CircleModel θ S} {P' : CircleModel θ S'}
    {V : BordismB S.surface S'.surface} (M : WallModel k P P' V)
    {G G' : CobordismGraph (S := P.marked true) (S' := P'.marked false) V},
    M.IsPicture G → M.IsPicture G' → ∀ n : ℤ,
      Z.map (S := P.marked true) (T := P'.marked false) ⟨V, G, n⟩ =
        Z.map (S := P.marked true) (T := P'.marked false) ⟨V, G', n⟩

variable (F : FlipMaps Z)

open Classical in
/-- The map of a model of walls at a weight: a picture followed by the flip. -/
def modelMap {S S' : BordismB.ExtendedSurface} {P : CircleModel θ S} {P' : CircleModel θ S'}
    {V : BordismB S.surface S'.surface} (M : WallModel k P P' V) (n : ℤ) :
    Z.obj (P.marked true) ⟶ Z.obj (P'.marked true) :=
  if h : ∃ G, M.IsPicture G then
    Z.map (S := P.marked true) (T := P'.marked false) ⟨V, h.choose, n⟩ ≫ F P'
  else 0

open Classical in
/-- The value of walls between two states: the map of a smooth model of them. -/
def wallValue : WallValues Z := fun _ _ _ _ V W a b =>
  if h : Nonempty (WallFilling k W a b) then modelMap Z F h.some.model V.weight else 0

variable {Z F} (hp : PicturesDetermine Z)

variable {S S' : BordismB.ExtendedSurface} {P : CircleModel θ S} {P' : CircleModel θ S'}
  {V : BordismB S.surface S'.surface}

include hp in
/-- The map of a model is read from any of its pictures. -/
theorem modelMap_eq (M : WallModel k P P' V)
    {G : CobordismGraph (S := P.marked true) (S' := P'.marked false) V} (hG : M.IsPicture G)
    (n : ℤ) :
    modelMap Z F M n = Z.map (S := P.marked true) (T := P'.marked false) ⟨V, G, n⟩ ≫ F P' := by
  rw [modelMap, dif_pos ⟨G, hG⟩, hp.map_eq M (Exists.choose_spec ⟨G, hG⟩) hG n]

variable {Wᵢ : WallPattern θ S.surface.carrier} {Wₒ : WallPattern θ S'.surface.carrier}

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- Equal graphs have equal maps, also between equal surfaces. -/
theorem map_comp_eqToHom_of_figure_eq {A B B₁ : DecoratedSurface C}
    {X : BordismB A.surface B.surface} {X₁ : BordismB A.surface B₁.surface} (hB : B = B₁)
    (hX : HEq X X₁) (G : CobordismGraph (S := A) (S' := B) X)
    (G₁ : CobordismGraph (S := A) (S' := B₁) X₁) (hfig : HEq G.figure G₁.figure) (n : ℤ) :
    Z.map (S := A) (T := B) ⟨X, G, n⟩ ≫ eqToHom (congrArg Z.obj hB) =
      Z.map (S := A) (T := B₁) ⟨X₁, G₁, n⟩ := by
  subst hB
  obtain rfl := eq_of_heq hX
  rw [eqToHom_refl, Category.comp_id]
  exact Z.isGraphTQFT.1.map_congr _ _ ⟨Diffeomorph.refl _ _ _, CGP.isBordismEquiv_refl _,
    (BordismFigure.map_id_eq G.figure).trans (eq_of_heq hfig), rfl⟩

omit [Preadditive C] [MonoidalPreadditive C] in
/-- The identity is oriented relative to the ends. -/
theorem isOrientedRelEnds_refl {M N : BordismB.ClosedOrientedManifold 2} (X : BordismB M N) :
    IsOrientedRelEnds (V := X) (V' := X) (Homeomorph.refl X.carrier) where
  apply_inEnd _ := rfl
  apply_outEnd _ := rfl
  preservesAt x := by
    have : LocallyConnectedSpace X.carrier :=
      ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace (2 + 1)) X.carrier
    obtain ⟨y, hyi, hy⟩ := ((𝓡∂ (2 + 1)).dense_interior (M := X.carrier)).exists_mem_open
      isOpen_connectedComponent ⟨x, mem_connectedComponent⟩
    exact ⟨y, hy, hyi, mdifferentiableAt_id, Manifold.Orientation.Preserves.id X.orientation y⟩

include hp

/-- **Smooth models of carried walls have one map.** -/
theorem modelMap_congr {V' : BordismB S.surface S'.surface} {W : WallPattern θ V.carrier}
    {W' : WallPattern θ V'.carrier} {a : CircleMarks Wᵢ} {b : CircleMarks Wₒ}
    {e : V.carrier ≃ₜ V'.carrier} (he : IsOrientedRelEnds e) (hW' : IsWallBordism V' W' Wᵢ Wₒ)
    (hcar : W.IsCarried e W') (E : WallFilling k W a b) (E' : WallFilling k W' a b) (n : ℤ) :
    modelMap Z F E.model n = modelMap Z F E'.model n := by
  obtain ⟨d, σ, φ, hd, hA, -, ⟨δ, hδ, hband⟩, -⟩ :=
    exists_isBordismEquiv_of_fillings he hW'.isTameOn hcar E E'
  obtain ⟨G, hG⟩ := hp.exists_isPicture E.model
  have hev : ∀ i x, ∀ᶠ p in 𝓝 ((x, 0) : (E.model.sheet i).carrier × ℝ),
      d (E.model.band i p) = E'.model.band (σ i) (φ i p.1, p.2) := fun i x => by
    have ho : ∀ᶠ p in 𝓝 ((x, 0) : (E.model.sheet i).carrier × ℝ), |p.2| < δ :=
      (continuous_abs.comp continuous_snd).continuousAt.eventually_lt continuousAt_const
        (by simpa using hδ)
    exact ho.mono fun p hp => hband i p.1 p.2 hp
  obtain ⟨G', hG', hmap⟩ := exists_isPicture_map_eq Z _ _ d hd σ hA φ hev hG
  rw [modelMap_eq hp _ hG, modelMap_eq hp _ hG', hmap]

/-- Two smooth models of the same walls have one map. -/
theorem modelMap_eq_of_filling {W : WallPattern θ V.carrier} (hW : IsWallBordism V W Wᵢ Wₒ)
    {a : CircleMarks Wᵢ} {b : CircleMarks Wₒ} (E E' : WallFilling k W a b) (n : ℤ) :
    modelMap Z F E.model n = modelMap Z F E'.model n :=
  modelMap_congr (e := Homeomorph.refl V.carrier) hp (isOrientedRelEnds_refl V) hW
    W.isCarried_refl E E' n

/-- **Homeomorphic walls of one weight have one value.** -/
theorem wallValue_congr (V V' : ExtendedBordismB S S') (W : WallPattern θ V.toBordismB.carrier)
    (W' : WallPattern θ V'.toBordismB.carrier)
    (e : V.toBordismB.carrier ≃ₜ V'.toBordismB.carrier)
    (hW' : IsWallBordism V'.toBordismB W' Wᵢ Wₒ) (he : IsOrientedRelEnds e)
    (hcar : W.IsCarried e W') (hn : V.weight = V'.weight) (a : CircleMarks Wᵢ) (b : CircleMarks Wₒ)
    (hfill : Nonempty (WallFilling k W a b)) (hfill' : Nonempty (WallFilling k W' a b)) :
    wallValue Z F V W a b = wallValue Z F V' W' a b := by
  rw [wallValue, wallValue, dif_pos hfill, dif_pos hfill', hn,
    modelMap_congr hp he hW' hcar hfill.some hfill'.some]

/-- **Changing the weight** multiplies the value, as it does the maps of the theory. -/
theorem wallValue_reweight
    (hw : ∀ {A B : DecoratedSurface C} (X : BordismB A.surface B.surface)
      (G : CobordismGraph (S := A) (S' := B) X) (n j : ℤ),
      Z.map (S := A) (T := B) ⟨X, G, n + j⟩ =
        ReshetikhinTuraev.anomalyFactor k θ D j • Z.map (S := A) (T := B) ⟨X, G, n⟩)
    (V : ExtendedBordismB S S') (W : WallPattern θ V.toBordismB.carrier) (j : ℤ)
    (a : CircleMarks Wᵢ) (b : CircleMarks Wₒ) :
    wallValue Z F ⟨V.toBordismB, V.weight + j⟩ W a b =
      ReshetikhinTuraev.anomalyFactor k θ D j • wallValue Z F V W a b := by
  simp only [wallValue]
  split_ifs with h
  · obtain ⟨G, hG⟩ := hp.exists_isPicture h.some.model
    rw [modelMap_eq hp _ hG, modelMap_eq hp _ hG]
    exact (congrArg (· ≫ F b.model) (hw (A := a.model.marked true) (B := b.model.marked false)
      V.toBordismB G V.weight j)).trans (Linear.smul_comp _ _ _ _ _ _)
  · rw [smul_zero]

/-- **Without walls** the value is the map of the bordism, when flips without circles are
equalities. -/
theorem wallValue_plain
    (hF : ∀ {S : BordismB.ExtendedSurface} (P : CircleModel θ S), P.count = 0 →
      ∀ h : P.marked false = P.marked true, F P = eqToHom (congrArg Z.obj h))
    (V : ExtendedBordismB S S') (W : WallPattern θ V.toBordismB.carrier) (a : CircleMarks Wᵢ)
    (b : CircleMarks Wₒ) (hfill : Nonempty (WallFilling k W a b)) (hsupp : W.support = ∅)
    (G : CobordismGraph (S := a.model.marked true) (S' := b.model.marked true) V.toBordismB)
    (hG : G.figure = (∅, ∅)) :
    wallValue Z F V W a b =
      Z.map (S := a.model.marked true) (T := b.model.marked true) ⟨V.toBordismB, G, V.weight⟩ := by
  rw [wallValue, dif_pos hfill]
  set M := hfill.some.model with hM
  have hsheet : IsEmpty (Fin M.count) := ⟨fun i => by
    obtain ⟨x⟩ := (M.connectedSpace i).toNonempty
    have h : M.band i (x, 0) ∈ hfill.some.motion.last '' W.support :=
      hfill.some.image_support ▸ mem_iUnion.2 ⟨i, x, rfl⟩
    simp [hsupp] at h⟩
  have hb : b.model.count = 0 :=
    Nat.eq_zero_of_not_pos fun h => hsheet.false (M.owner (.inr ⟨0, h⟩))
  have hmark : b.model.marked false = b.model.marked true := by
    have : IsEmpty (Fin b.model.count) := hb ▸ Fin.isEmpty
    simp only [CircleModel.marked]
    congr 1
    simp [range_eq_empty]
  obtain ⟨G₁, hG₁⟩ := hp.exists_isPicture M
  rw [modelMap_eq hp M hG₁, hF b.model hb hmark]
  refine map_comp_eqToHom_of_figure_eq hmark HEq.rfl G₁ G (heq_of_eq ?_) V.weight
  obtain ⟨D', N, -, hfig⟩ := hG₁
  rw [hfig, hG, iSup_of_empty]
  rfl

section Relabel

variable {S'' : BordismB.ExtendedSurface} {Wᵢ' : WallPattern θ S'.surface.carrier}
  {Wₑ : WallPattern θ S''.surface.carrier}
  (f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S'.surface.carrier)
  (hf : S.surface.orientation.Preserves S'.surface.orientation f)

omit hp in
/-- A filling over a carried state, read through the diffeomorphism of the incoming end, with
front sides which agree near the walls. -/
def fillingRelabelIn {V : BordismB S'.surface S''.surface} {hc : Wᵢ.IsCarried f Wᵢ'}
    {W W₀ : WallPattern θ V.carrier} (hcar : W.IsCarried id W₀) {a : CircleMarks Wᵢ}
    {c : CircleMarks Wₑ} (E : WallFilling k W₀ (circleMarksMap f hf hc a) c) :
    WallFilling k (S := S) (S' := S'') (V := V.relabelIn f hf) W a c where
  motion := E.motion
  motion_inEnd s x := by
    refine (E.motion_inEnd s (f x)).trans (congrArg V.inEnd ?_)
    exact congrArg (fun y => f (a.motion.toHomeomorph s y)) (f.symm_apply_apply x)
  motion_outEnd := E.motion_outEnd
  model := modelRelabelIn E.model
  image_support := by
    refine Eq.trans (congrArg (E.motion.last '' ·) ?_) E.image_support
    exact Set.ext fun x => (hcar.mem_support_iff x).symm
  front i x := by
    set y := fun r => E.motion.last.symm (E.model.band i (x, r)) with hy
    have hmem : y 0 ∈ W.support := by
      have h : E.model.band i (x, 0) ∈ E.motion.last '' W₀.support :=
        E.image_support ▸ mem_iUnion.2 ⟨i, x, rfl⟩
      obtain ⟨z, hz, he⟩ := h
      rw [hy, ← hcar.mem_support_iff]
      simpa [← he] using hz
    have hcont : Continuous y := E.motion.last.symm.continuous.comp
      ((E.model.isLocalDiffeomorph_band i).contMDiff.continuous.comp
        (continuous_const.prodMk continuous_id))
    have hev := (hcont.tendsto 0).eventually (hcar.mem_front_iff _ hmem)
    exact ⟨((E.front i x).1.and (hev.filter_mono nhdsWithin_le_nhds)).mono fun r h => h.2.1 h.1,
      ((E.front i x).2.and (hev.filter_mono nhdsWithin_le_nhds)).mono fun r h hm => h.1 (h.2.2 hm)⟩
  colour_eq i x h := (hcar.colour_eq ⟨_, h⟩).symm.trans
    (E.colour_eq i x ((hcar.mem_support_iff _).2 h))

variable {f hf}

/-- **Reading the incoming end through a diffeomorphism** composes with its operator. -/
theorem wallValue_relabelIn
    (hL : S.lagrangian.comap (singularCohomologyB.map ℝ ℝ 1 ⟨f, f.continuous⟩) = S'.lagrangian)
    (hc : Wᵢ.IsCarried f Wᵢ') (V : ExtendedBordismB S' S'')
    (W W₀ : WallPattern θ V.toBordismB.carrier)
    (hW : IsWallBordism (V.toBordismB.relabelIn f hf) W Wᵢ Wₑ) (hcar : W.IsCarried id W₀)
    (a : CircleMarks Wᵢ)
    (c : CircleMarks Wₑ)
    (h₀ : Nonempty (WallFilling k W₀ (circleMarksMap f hf hc a) c))
    (φ : Z.obj (a.model.marked true) ⟶ Z.obj ((circleMarksMap f hf hc a).model.marked true))
    (hφ : IsCylinderOperator Z.map (S := a.model.marked true)
      (T := (circleMarksMap f hf hc a).model.marked true) f φ) :
    wallValue Z F ⟨V.toBordismB.relabelIn f hf, V.weight⟩ W a c =
      φ ≫ wallValue Z F V W₀ (circleMarksMap f hf hc a) c := by
  let E := fillingRelabelIn f hf hcar h₀.some
  simp only [wallValue]
  rw [dif_pos ⟨E⟩, dif_pos h₀]
  refine (modelMap_eq_of_filling hp hW (Nonempty.some ⟨E⟩) E V.weight).trans ?_
  obtain ⟨G, hG⟩ := hp.exists_isPicture h₀.some.model
  obtain ⟨G', hG', hmap⟩ := exists_isPicture_relabelIn Z hL h₀.some.model hG hφ
  rw [modelMap_eq hp E.model hG', modelMap_eq hp _ hG]
  exact (congrArg (· ≫ F c.model) (hmap V.weight)).trans (Category.assoc _ _ _)

end Relabel

section Renumber

variable {W : WallPattern θ V.carrier} {a a' : CircleMarks Wᵢ} {b b' : CircleMarks Wₒ}

omit hp in
/-- A filling between renumbered states. -/
def fillingRenumber (hma : a.motion = a'.motion) (hmb : b.motion = b'.motion)
    (σ : Fin a.model.count ≃ Fin a'.model.count) (τ : Fin b.model.count ≃ Fin b'.model.count)
    (hσ : ∀ i, a'.model.annulus (σ i) = a.model.annulus i ∧
      a'.model.algebra (σ i) = a.model.algebra i)
    (hτ : ∀ i, b'.model.annulus (τ i) = b.model.annulus i ∧
      b'.model.algebra (τ i) = b.model.algebra i)
    (E : WallFilling k W a' b') : WallFilling k W a b where
  motion := E.motion
  motion_inEnd s x := by rw [hma]; exact E.motion_inEnd s x
  motion_outEnd s x := by rw [hmb]; exact E.motion_outEnd s x
  model := modelRenumber σ τ hσ hτ E.model
  image_support := E.image_support
  front := E.front
  colour_eq := E.colour_eq

variable (hW : IsWallBordism V W Wᵢ Wₒ)
include hW

/-- **Renumbering the circles of the incoming end** does not change values. -/
theorem wallValue_renumber_in (n : ℤ) (hfill : Nonempty (WallFilling k W a' b))
    (h : IsRenumbering a a') :
    wallValue Z F ⟨V, n⟩ W a b =
      eqToHom (congrArg Z.obj (h.marked_eq true)) ≫ wallValue Z F ⟨V, n⟩ W a' b := by
  obtain ⟨σ, hσ⟩ := h.exists_equiv
  let E := fillingRenumber h.motion_eq rfl σ (Equiv.refl _) hσ (fun _ => ⟨rfl, rfl⟩) hfill.some
  rw [wallValue, wallValue, dif_pos ⟨E⟩, dif_pos hfill,
    modelMap_eq_of_filling hp hW (Nonempty.some ⟨E⟩) E n]
  obtain ⟨G, hG⟩ := hp.exists_isPicture hfill.some.model
  obtain ⟨G', hG', hmap⟩ := exists_isPicture_renumber Z σ (Equiv.refl _) hσ (fun _ => ⟨rfl, rfl⟩)
    (h.marked_eq true) rfl hfill.some.model hG
  rw [modelMap_eq hp E.model hG', modelMap_eq hp _ hG, hmap]
  simp

/-- **Renumbering the circles of the outgoing end** does not change values, when flips do not
see the numbering. -/
theorem wallValue_renumber_out (n : ℤ) (hfill : Nonempty (WallFilling k W a b'))
    (h : IsRenumbering b b')
    (hF : F b.model ≫ eqToHom (congrArg Z.obj (h.marked_eq true)) =
      eqToHom (congrArg Z.obj (h.marked_eq false)) ≫ F b'.model) :
    wallValue Z F ⟨V, n⟩ W a b ≫ eqToHom (congrArg Z.obj (h.marked_eq true)) =
      wallValue Z F ⟨V, n⟩ W a b' := by
  obtain ⟨τ, hτ⟩ := h.exists_equiv
  let E := fillingRenumber rfl h.motion_eq (Equiv.refl _) τ (fun _ => ⟨rfl, rfl⟩) hτ hfill.some
  rw [wallValue, wallValue, dif_pos ⟨E⟩, dif_pos hfill,
    modelMap_eq_of_filling hp hW (Nonempty.some ⟨E⟩) E n]
  obtain ⟨G, hG⟩ := hp.exists_isPicture hfill.some.model
  obtain ⟨G', hG', hmap⟩ := exists_isPicture_renumber Z (Equiv.refl _) τ (fun _ => ⟨rfl, rfl⟩) hτ
    rfl (h.marked_eq false) hfill.some.model hG
  rw [modelMap_eq hp E.model hG', modelMap_eq hp _ hG, hmap]
  simp [hF]

end Renumber

end FieldTheoryResults.RTDefect

end
