/-
Isomorphisms of cocones on the discs of the plane without its origin, from one at a slit.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Extension.Values
import Canon.Bridge.Proofs.FactorizationHomology.Families.Reps
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.LocalIso
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.PolarCover

/-!
# Isomorphisms from one slit

An isomorphism of the legs at one slit of two cocones on the unions of discs of the plane without
its origin, carried round the origin by the rotations, is an isomorphism of the cocones as soon as
it agrees with its half turn on the upper and the lower half plane. It is then the only one.

* `FactorizationHomology.Bridge.hom_ext_of_slit`: maps of cocones equal at one slit are equal.
* `FactorizationHomology.Bridge.exists_iso_of_slit`: the isomorphism.
-/

universe uE vE w

open CategoryTheory Set TopologicalSpace
open scoped Real unitInterval

noncomputable section

namespace FactorizationHomology.Bridge

open FactorizationHomology.Surface DiskFunctor DiskFunctor.SliceCocone

/-! ### Paths of slits and of pairs of sectors -/

/-- A symmetric relation of two things is pairwise. -/
private theorem pairwise_fin_two {α : Fin 2 → Set puncturedPlane.{w}}
    (h : Disjoint (α 0) (α 1)) : Pairwise fun i j => Disjoint (α i) (α j) := fun i j hij => by
  fin_cases i <;> fin_cases j
  exacts [absurd rfl hij, h, h.symm, absurd rfl hij]

theorem slitHom_rotatePunctured (c θ : ℝ) :
    slitHom.{w} c ≫ rotatePunctured θ = slitHom (c + θ) := by
  rw [slitHom, sectorHom, SectorData.hom_rotatePunctured]
  refine congrArg SectorData.hom (SectorData.ext rfl rfl (IncreasingMap.ext fun x => ?_))
  change ((c + (c + 2 * π)) / 2 + (c + 2 * π - c) / π * Real.arctan x) + θ =
    (c + θ + (c + θ + 2 * π)) / 2 + (c + θ + 2 * π - (c + θ)) / π * Real.arctan x
  ring

theorem continuous_slitHom : Continuous slitHom.{w} := by
  have h : slitHom.{w} = fun c => slitHom 0 ≫ rotatePunctured c :=
    funext fun c => ((slitHom_rotatePunctured 0 c).trans (by rw [zero_add])).symm
  rw [h]
  exact (Surface.continuous_comp false _ _ _).comp
    (continuous_const.prodMk continuous_rotatePunctured)

/-- The straight path between two slits. -/
def slitPath (a b : ℝ) : Path (slitHom.{w} a) (slitHom b) :=
  (Path.segment a b).map continuous_slitHom

theorem continuous_sectorHom {T : Type*} [TopologicalSpace T] (l r : T → ℝ) (hl : Continuous l)
    (hr : Continuous r) (h : ∀ t, l t < r t) (hw : ∀ t, r t - l t ≤ 2 * π) :
    Continuous fun t => sectorHom.{w} (l t) (r t) (h t) (hw t) := by
  refine SectorData.continuous_hom (fun t => sectorData (l t) (r t) (h t) (hw t))
    continuous_snd (continuous_const (y := (0 : ℝ))) ?_
  change Continuous fun q : T × ℝ =>
    (l q.1 + r q.1) / 2 + (r q.1 - l q.1) / π * Real.arctan q.2
  fun_prop

theorem range_sectorHom_subset_slit {c c' d : ℝ} (h : c < c') (hw : c' - c ≤ 2 * π) (hc : d ≤ c)
    (hd : c' ≤ d + 2 * π) :
    range (Hom.toContinuousMap (sectorHom.{w} c c' h hw)) ⊆
      range (Hom.toContinuousMap (slitHom d)) := by
  rw [range_sectorHom, range_slitHom, ← arc_turn]
  exact preimage_mono (image_mono (Ioo_subset_Ioo hc hd))

/-- A union of planes covering the two sectors of each pair of slits, continuously in the pair. -/
theorem exists_sectorPairs :
    ∃ (U : {D : Surface.{w + 1} false // D.IsDiskUnion false})
      (T : I → ℝ → ℝ → (U.1 ⟶ puncturedPlane.{w + 1})),
      ∀ c c', c < c' → c' < c + 2 * π →
        Continuous (fun t : I => T t c c') ∧
        (∀ t : I, ∀ x, direction (Hom.toContinuousMap (T t c c') x) ≠ ((t * c : ℝ) : Real.Angle) ∧
          direction (Hom.toContinuousMap (T t c c') x) ≠
            ((π + t * (c' - π) : ℝ) : Real.Angle)) ∧
        arc c c' ∪ arc c' (c + 2 * π) ⊆ range (Hom.toContinuousMap (T 1 c c')) ∧
        T 0 c c' = T 0 0 π := by
  classical
  let g : Fin 2 → (plane false ⟶ puncturedPlane.{w + 1}) :=
    ![sectorHom 0 π Real.pi_pos (by linarith [Real.pi_pos]),
      sectorHom π (0 + 2 * π) (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]
  have hg : Pairwise fun i j =>
      Disjoint (range (Hom.toContinuousMap (g i))) (range (Hom.toContinuousMap (g j))) := by
    have h := disjoint_arc.{w + 1} Real.pi_pos
      (show π < 0 + 2 * π by linarith [Real.pi_pos])
    rw [← range_sectorHom Real.pi_pos (by linarith [Real.pi_pos]),
      ← range_sectorHom (show π < 0 + 2 * π by linarith [Real.pi_pos])
        (by linarith [Real.pi_pos])] at h
    exact pairwise_fin_two h
  obtain ⟨K, e, cov, hK, hcov, -⟩ :=
    exists_union (fun _ => Disk2Op.isDiskUnion_plane) g hg
  -- the sectors at a time, where they make sense
  let ok : ℝ → ℝ → Prop := fun a b => a < b ∧ b < a + 2 * π
  have hex : ∀ a b (h : ok a b), ∃ f : K ⟶ puncturedPlane.{w + 1}, ∀ i, cov i ≫ f =
      ![sectorHom a b h.1 (by linarith [h.2]),
        sectorHom b (a + 2 * π) h.2 (by linarith [h.1])] i := fun a b h =>
    hcov.exists_glue _ (by
      have hd := disjoint_arc.{w + 1} h.1 h.2
      rw [← range_sectorHom h.1 (by linarith [h.2]),
        ← range_sectorHom h.2 (by linarith [h.1])] at hd
      exact pairwise_fin_two hd)
  let T₀ : ∀ a b, ok a b → (K ⟶ puncturedPlane.{w + 1}) := fun a b h => (hex a b h).choose
  have hT₀ : ∀ a b (h : ok a b) i, cov i ≫ T₀ a b h =
      ![sectorHom a b h.1 (by linarith [h.2]),
        sectorHom b (a + 2 * π) h.2 (by linarith [h.1])] i :=
    fun a b h => (hex a b h).choose_spec
  let T : I → ℝ → ℝ → (K ⟶ puncturedPlane.{w + 1}) := fun t c c' =>
    if h : ok (t * c) (π + t * (c' - π)) then T₀ _ _ h else e
  refine ⟨⟨K, hK⟩, T, fun c c' h₁ h₂ => ?_⟩
  have hok : ∀ t : I, ok (t * c) (π + t * (c' - π)) := fun t => by
    have ht₀ := t.2.1
    have ht₁ := t.2.2
    have hπ := Real.pi_pos
    rcases ht₀.eq_or_lt with ht | ht
    · rw [← ht]
      exact ⟨by linarith, by linarith⟩
    · constructor <;> nlinarith
  have hT : ∀ t, T t c c' = T₀ _ _ (hok t) := fun t => dif_pos (hok t)
  have hrange : ∀ a b (h : ok a b),
      range (Hom.toContinuousMap (T₀ a b h)) = arc a b ∪ arc b (a + 2 * π) := fun a b h => by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      obtain ⟨i, z, rfl⟩ := hcov.exists_eq x
      have hz := congrArg (fun φ => Hom.toContinuousMap φ z) (hT₀ a b h i)
      simp only [Hom.toContinuousMap_comp, ContinuousMap.comp_apply] at hz
      rw [hz]
      fin_cases i
      · exact Or.inl ((range_sectorHom _ _).subset ⟨z, rfl⟩)
      · exact Or.inr ((range_sectorHom _ _).subset ⟨z, rfl⟩)
    · rintro (hy | hy)
      · rw [← range_sectorHom h.1 (by linarith [h.2])] at hy
        obtain ⟨z, rfl⟩ := hy
        exact ⟨Hom.toContinuousMap (cov 0) z,
          congrArg (fun φ => Hom.toContinuousMap φ z) (hT₀ a b h 0)⟩
      · rw [← range_sectorHom h.2 (by linarith [h.1])] at hy
        obtain ⟨z, rfl⟩ := hy
        exact ⟨Hom.toContinuousMap (cov 1) z,
          congrArg (fun φ => Hom.toContinuousMap φ z) (hT₀ a b h 1)⟩
  refine ⟨hcov.continuous_of_comp _ fun i => ?_, fun t x => ?_, ?_, ?_⟩
  · simp only [hT, hT₀]
    have ha : Continuous fun t : I => (t : ℝ) * c := by fun_prop
    have hb : Continuous fun t : I => π + (t : ℝ) * (c' - π) := by fun_prop
    fin_cases i
    · exact continuous_sectorHom _ _ ha hb _ _
    · exact continuous_sectorHom _ _ hb (ha.add continuous_const) _ _
  · rw [hT]
    exact (arc_union_arc (hok t).1 (hok t).2).subset
      ((hrange _ _ (hok t)).subset (mem_range_self x))
  · rw [hT 1, hrange _ _ (hok 1)]
    simp
  · have h₀ : ok 0 π := ⟨Real.pi_pos, by linarith [Real.pi_pos]⟩
    have hcast : ∀ a b (h : ok a b), a = 0 → b = π → T₀ a b h = T₀ 0 π h₀ := by
      rintro a b h rfl rfl
      rfl
    have h00 : ok ((0 : I) * (0 : ℝ)) (π + (0 : I) * (π - π)) :=
      ⟨by simp [Real.pi_pos], by simp; linarith [Real.pi_pos]⟩
    rw [hT 0, show T 0 0 π = T₀ _ _ h00 from dif_pos h00]
    exact (hcast _ _ (hok 0) (by simp) (by simp)).trans
      (hcast _ _ h00 (by simp) (by simp)).symm

/-! ### Squares along composed paths -/

section Squares

variable {C : Type*} [Category C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]
  {hC : ContinuousComp C} {P : C → Prop} {F : DiskFunctor hC P} {M : C}
  {E : Type uE} [Category.{vE} E] {G G' : F.PathCocone M E}

/-- Isomorphisms of legs which commute with a path of maps, pushed along a path, commute with the
path of composites. -/
theorem square_of_comp {X D : {D : C // P D}} {a a' : X.1 ⟶ D.1} (α : Path a a')
    {f f' : D.1 ⟶ M} (β : Path f f') {θ : G.cocone.leg D f ≅ G'.cocone.leg D f}
    {θ' : G.cocone.leg D f' ≅ G'.cocone.leg D f'}
    (hsq : G.action.move D β ≫ θ'.hom = θ.hom ≫ G'.action.move D β) {h h' : X.1 ⟶ M}
    (δ : Path h h') (hδ : ∀ t, α t ≫ β t = δ t) (w : a ≫ f = h) (w' : a' ≫ f' = h') :
    G.action.move X δ ≫ (crossPush G.cocone G'.cocone a' θ' w').hom =
      (crossPush G.cocone G'.cocone a θ w).hom ≫ G'.action.move X δ := by
  subst w w'
  have hh : δ.Homotopic
      ((pathPrecomp hC a β rfl rfl).trans (pathPostcomp hC α f' rfl rfl)) := by
    have h₁ : Path.Homotopic (((Path.refl a).prod β).trans (α.prod (Path.refl f'))) (α.prod β) := by
      rw [Path.trans_prod_eq_prod_trans]
      exact ⟨Path.Homotopic.prodHomotopy (Path.Homotopy.reflTrans α) (Path.Homotopy.transRefl β)⟩
    have h₂ := h₁.map ⟨_, hC X.1 D.1 M⟩
    rw [Path.map_trans] at h₂
    obtain ⟨H⟩ := h₂.symm
    exact ⟨H.cast (Path.ext (funext fun t => hδ t)) rfl⟩
  rw [G.action.move_congr X hh, G'.action.move_congr X hh, G.action.move_trans,
    G'.action.move_trans, G.action.move_postcomp, G'.action.move_postcomp, Category.assoc,
    act_crossPush, ← Category.assoc, G.action.move_precomp, G'.action.move_precomp,
    push_crossPush G.cocone G'.cocone a hsq rfl rfl, Category.assoc]

end Squares

/-! ### The isomorphism -/

variable {F : DiskFunctor.{w, w + 1} (C := Surface.{w + 1} false)
    (Surface.continuous_comp false) (Surface.IsDiskUnion false)}
  {E : Type uE} [Category.{vE} E] {G G' : F.PathCocone puncturedPlane.{w + 1} E}

/-- The plane as a union of discs. -/
abbrev planeDisks : {D : Surface.{w + 1} false // D.IsDiskUnion false} :=
  ⟨plane false, Disk2Op.isDiskUnion_plane⟩

/-- Every union of planes over the plane without its origin goes near a slit of an angle in one
turn, after shrinking. -/
theorem exists_near_slit (D : {D : Surface.{w + 1} false // D.IsDiskUnion false})
    (g : D.1 ⟶ puncturedPlane.{w + 1}) :
    ∃ (i : (diskShrinkSystem F puncturedPlane).Idx D) (c : Ico (0 : ℝ) (2 * π)),
      g ∈ ((diskShrinkSystem F puncturedPlane).shrink D i).near planeDisks
        (slitHom.{w + 1} c.1) := by
  obtain ⟨c, ρ, hρ, -, hc⟩ := exists_slit (ι := Unit)
    (fun _ => (nonempty_diskCover D.2).some) (fun _ => g) ∅
  refine ⟨⟨ρ / (π / 2), div_pos hρ Real.pi_div_two_pos⟩,
    ⟨toIcoMod Real.two_pi_pos 0 c, by simpa using toIcoMod_mem_Ico Real.two_pi_pos 0 c⟩, ?_⟩
  have h := hc ()
  rw [range_slitHom] at h
  change MapsTo _ (DiskCover.squares _ (ρ / (π / 2) * (π / 2)))
    (range (Hom.toContinuousMap (slitHom.{w + 1} (toIcoMod Real.two_pi_pos 0 c))))
  rwa [div_mul_cancel₀ _ Real.pi_div_two_pos.ne', range_slitHom, Real.Angle.coe_toIcoMod]

/-- Maps of cocones equal at one slit are equal. -/
theorem hom_ext_of_slit {m m' : G ⟶ G'}
    (h : m.hom.app planeDisks (slitHom 0) = m'.hom.app planeDisks (slitHom 0)) : m = m' := by
  refine (diskShrinkSystem F puncturedPlane).hom_ext_of_cover
    (fun _ : Ico (0 : ℝ) (2 * π) => planeDisks) (fun c => slitHom.{w + 1} c.1)
    exists_near_slit fun c => ?_
  rw [← cancel_epi (G.moveIso planeDisks (slitPath 0 c.1)).hom]
  change G.action.move planeDisks _ ≫ _ = G.action.move planeDisks _ ≫ _
  rw [m.move_comm, m'.move_comm, h]

/-- An isomorphism at one slit which agrees with its half turn on the two half planes is that of
an isomorphism of cocones. -/
theorem exists_iso_of_slit
    (ζ : G.cocone.leg planeDisks (slitHom 0) ≅ G'.cocone.leg planeDisks (slitHom 0))
    (hpair : ∀ (U : {D : Surface.{w + 1} false // D.IsDiskUnion false})
      (u v : U.1 ⟶ Surface.plane false) (h : U.1 ⟶ puncturedPlane.{w + 1})
      (hu : u ≫ slitHom 0 = h) (hv : v ≫ slitHom π = h),
      crossPush G.cocone G'.cocone u ζ hu = crossPush G.cocone G'.cocone v
        ((G.moveIso planeDisks (slitPath 0 π)).symm ≪≫ ζ ≪≫
          G'.moveIso planeDisks (slitPath 0 π)) hv) :
    ∃ e : G ≅ G', PathCocone.appIso e planeDisks (slitHom 0) = ζ := by
  let θ : ∀ c : ℝ, G.cocone.leg planeDisks (slitHom c) ≅ G'.cocone.leg planeDisks (slitHom c) :=
    fun c => (G.moveIso planeDisks (slitPath 0 c)).symm ≪≫ ζ ≪≫
      G'.moveIso planeDisks (slitPath 0 c)
  have hzero : θ 0 = ζ := by
    have hp : slitPath.{w + 1} 0 0 = Path.refl _ := Path.ext (funext fun t => by
      simp [slitPath, Path.segment])
    refine Iso.ext ?_
    change G.action.move planeDisks (slitPath 0 0).symm ≫ _ ≫ _ = _
    simp only [hp, Path.refl_symm, G.action.move_refl]
    change 𝟙 _ ≫ ζ.hom ≫ G'.action.move planeDisks (Path.refl _) = _
    rw [G'.action.move_refl, Category.id_comp, Category.comp_id]
  -- the squares along straight paths of slits
  have hlin : ∀ a b : ℝ, G.action.move planeDisks (slitPath a b) ≫ (θ b).hom =
      (θ a).hom ≫ G'.action.move planeDisks (slitPath a b) := by
    intro a b
    have hab : ((slitPath.{w + 1} 0 a).trans (slitPath a b)).Homotopic (slitPath 0 b) := by
      obtain ⟨H⟩ := SimplyConnectedSpace.paths_homotopic
        ((Path.segment (0 : ℝ) a).trans (Path.segment a b)) (Path.segment 0 b)
      refine ⟨(H.map ⟨_, continuous_slitHom.{w + 1}⟩).cast ?_ rfl⟩
      exact Path.map_trans _ _ _
    have hG := (G.action.move_trans planeDisks _ _).symm.trans (G.action.move_congr _ hab)
    have hG' := (G'.action.move_trans planeDisks _ _).symm.trans (G'.action.move_congr _ hab)
    rw [← cancel_epi (G.moveIso planeDisks (slitPath 0 a)).hom]
    change G.action.move planeDisks (slitPath 0 a) ≫ _ = G.action.move planeDisks (slitPath 0 a) ≫ _
    rw [reassoc_of% hG]
    simp only [θ, Iso.trans_hom, Iso.symm_hom, Category.assoc]
    change (G.moveIso planeDisks (slitPath 0 b)).hom ≫ (G.moveIso planeDisks (slitPath 0 b)).inv ≫
        _ ≫ G'.action.move planeDisks (slitPath 0 b) =
      (G.moveIso planeDisks (slitPath 0 a)).hom ≫ (G.moveIso planeDisks (slitPath 0 a)).inv ≫
        _ ≫ G'.action.move planeDisks (slitPath 0 a) ≫ _
    rw [Iso.hom_inv_id_assoc, Iso.hom_inv_id_assoc, ← hG']
  refine ((diskShrinkSystem F puncturedPlane).exists_iso_of_cover
    (fun _ : Ico (0 : ℝ) (2 * π) => planeDisks) (fun c => slitHom.{w + 1} c.1) exists_near_slit
    (fun D i j => ?_) (fun D i => ?_) (fun c => θ c.1) ?_).elim
    fun e he => ⟨e, (he ⟨0, le_rfl, Real.two_pi_pos⟩).trans hzero⟩
  · let c := (nonempty_diskCover D.2).some
    have hl : 0 < min i.1 j.1 / 2 := half_pos (lt_min i.2 j.2)
    have hsub : ∀ r : {r : ℝ // 0 < r}, min i.1 j.1 / 2 < r.1 →
        range (Hom.toContinuousMap (c.shrinkHom hl)) ⊆
          range (Hom.toContinuousMap (c.shrinkHom r.2)) := fun r hr =>
      (c.range_shrinkHom_subset hl).trans (c.squares_subset_range_shrinkHom r.2
        (mul_lt_mul_of_pos_right hr Real.pi_div_two_pos))
    obtain ⟨r, hr⟩ := exists_comp_eq_of_range_subset _ _
      (hsub i (by linarith [min_le_left i.1 j.1, lt_min i.2 j.2]))
    obtain ⟨r', hr'⟩ := exists_comp_eq_of_range_subset _ _
      (hsub j (by linarith [min_le_right i.1 j.1, lt_min i.2 j.2]))
    exact ⟨⟨_, hl⟩, r, r', hr, hr'⟩
  · exact ⟨𝟙 _, ⟨((nonempty_diskCover D.2).some.shrinkPath i.2).cast rfl (Category.id_comp _)⟩⟩
  · -- agreement at two slits, moved to the slits at `0` and `π`
    have key : ∀ c c' : ℝ, c < c' → c' < c + 2 * π →
        ∀ {X : {D : Surface.{w + 1} false // D.IsDiskUnion false}}
        (a b : X.1 ⟶ Surface.plane false) {h : X.1 ⟶ puncturedPlane.{w + 1}}
        (wa : a ≫ slitHom c = h) (wb : b ≫ slitHom c' = h),
        crossPush G.cocone G'.cocone a (θ c) wa = crossPush G.cocone G'.cocone b (θ c') wb := by
      intro c c' h₁ h₂ X a b h wa wb
      obtain ⟨U, T, hT⟩ := exists_sectorPairs.{w}
      obtain ⟨hcont, hdir, hsurj, h0⟩ := hT c c' h₁ h₂
      have hlift : ∀ f : I → ℝ, Continuous f →
          (∀ (t : I) x, direction (Hom.toContinuousMap (T t c c') x) ≠ (f t : Real.Angle)) →
          ∃ v : I → (U.1 ⟶ Surface.plane false), Continuous v ∧
            ∀ t, v t ≫ slitHom (f t) = T t c c' := by
        intro f hf hne
        obtain ⟨v, hv, hv'⟩ := Surface.exists_continuous_lift (slitHom.{w + 1} 0)
          (fun t => T t c c' ≫ rotatePunctured (-f t))
          ((Surface.continuous_comp false _ _ _).comp
            (hcont.prodMk (continuous_rotatePunctured.comp hf.neg))) fun t => by
          rw [range_slitHom]
          rintro _ ⟨x, rfl⟩
          simp only [mem_ofPred_eq, Hom.toContinuousMap_comp, ContinuousMap.comp_apply,
            direction_rotatePunctured, Real.Angle.coe_neg, Real.Angle.coe_zero]
          exact fun e => hne t x (neg_add_eq_zero.1 e).symm
        refine ⟨v, hv, fun t => ?_⟩
        have hr : rotatePunctured.{w + 1} (-f t) ≫ rotatePunctured (f t) = 𝟙 _ :=
          Subtype.ext (ContinuousMap.ext fun x => puncturedCoord_injective (by
            refine (puncturedCoord_rotatePunctured (f t) _).trans ?_
            refine (congrArg _ (puncturedCoord_rotatePunctured (-f t) x)).trans ?_
            rw [← mul_assoc, ← Complex.exp_add]
            simp
            rfl))
        rw [← zero_add (f t), ← slitHom_rotatePunctured, ← Category.assoc, hv', Category.assoc,
          hr, Category.comp_id]
      have hf : Continuous fun t : I => (t : ℝ) * c := by fun_prop
      have hf' : Continuous fun t : I => π + (t : ℝ) * (c' - π) := by fun_prop
      obtain ⟨v, hv, hvT⟩ := hlift _ hf fun t x => (hdir t x).1
      obtain ⟨v', hv', hvT'⟩ := hlift _ hf' fun t x => (hdir t x).2
      let δ : Path (T 0 c c') (T 1 c c') := ⟨⟨fun t => T t c c', hcont⟩, rfl, rfl⟩
      have hu : v 0 ≫ slitHom 0 = T 0 c c' := by simpa using hvT 0
      have hu₁ : v 1 ≫ slitHom c = T 1 c c' := by simpa using hvT 1
      have hu' : v' 0 ≫ slitHom π = T 0 c c' := by simpa using hvT' 0
      have hu₁' : v' 1 ≫ slitHom c' = T 1 c c' := by simpa using hvT' 1
      let α : Path (v 0) (v 1) := ⟨⟨v, hv⟩, rfl, rfl⟩
      let α' : Path (v' 0) (v' 1) := ⟨⟨v', hv'⟩, rfl, rfl⟩
      have sq := square_of_comp (G := G) (G' := G') (D := planeDisks.{w}) α (slitPath 0 c)
        (hlin 0 c) δ (fun t => by
          show v t ≫ slitHom (Path.segment (0 : ℝ) c t) = T t c c'
          rw [← hvT t]
          simp [Path.segment, AffineMap.lineMap_apply]) hu hu₁
      have sq' := square_of_comp (G := G) (G' := G') (D := planeDisks.{w}) α' (slitPath π c')
        (hlin π c') δ (fun t => by
          show v' t ≫ slitHom (Path.segment π c' t) = T t c c'
          rw [← hvT' t]
          simp [Path.segment, AffineMap.lineMap_apply, add_comm]) hu' hu₁'
      rw [hzero, hpair U (v 0) (v' 0) _ hu hu'] at sq
      have hU : crossPush G.cocone G'.cocone (v 1) (θ c) hu₁ =
          crossPush G.cocone G'.cocone (v' 1) (θ c') hu₁' :=
        Iso.ext ((cancel_epi (G.moveIso U δ).hom).1 (sq.trans sq'.symm))
      have hh : range (Hom.toContinuousMap h) ⊆ range (Hom.toContinuousMap (T 1 c c')) := by
        refine Subset.trans ?_ hsurj
        rw [arc_union_arc h₁ h₂]
        rintro _ ⟨x, rfl⟩
        refine ⟨(range_slitHom c).subset ?_, (range_slitHom c').subset ?_⟩
        · exact ⟨Hom.toContinuousMap a x, congrArg (fun φ => Hom.toContinuousMap φ x) wa⟩
        · exact ⟨Hom.toContinuousMap b x, congrArg (fun φ => Hom.toContinuousMap φ x) wb⟩
      obtain ⟨g, rfl⟩ := exists_comp_eq_of_range_subset _ _ hh
      obtain rfl : a = g ≫ v 1 := hom_eq_of_comp_eq (slitHom c)
        (by rw [wa, Category.assoc, hu₁])
      obtain rfl : b = g ≫ v' 1 := hom_eq_of_comp_eq (slitHom c')
        (by rw [wb, Category.assoc, hu₁'])
      rw [← crossPush_comp _ _ g (v 1) _ rfl (θ c) hu₁ rfl,
        ← crossPush_comp _ _ g (v' 1) _ rfl (θ c') hu₁' rfl, hU]
    intro X φ ψ a b h wa wb
    rcases lt_trichotomy φ.1 ψ.1 with hlt | heq | hgt
    · exact key φ.1 ψ.1 hlt (by linarith [φ.2.1, ψ.2.2]) a b wa wb
    · obtain rfl := Subtype.ext heq
      obtain rfl : a = b := hom_eq_of_comp_eq (slitHom φ.1) (wa.trans wb.symm)
      rfl
    · exact (key ψ.1 φ.1 hgt (by linarith [ψ.2.1, φ.2.2]) b a wb wa).symm

end FactorizationHomology.Bridge

end
