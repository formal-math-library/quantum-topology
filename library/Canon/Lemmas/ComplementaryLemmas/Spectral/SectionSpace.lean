import Canon.AlgebraicGeometry.Spectral.CartierDuality.Functor
import Canon.Lemmas.InfinityCat.Filtered.LeftLifting
import Canon.Lemmas.InfinityCat.LeftAnodyneHomotopy
import Canon.Lemmas.InfinityCat.DiscreteCoconeLifting
import Canon.Lemmas.InfinityCat.LeftFibrationHom

/-!
# Initial objects in spaces of sections

Let `X` be a left fibration over `Q × N(Fin∗)`.  The sections of `X` over a diagram in `N(Fin∗)`
form a left fibration over `Q`.

* If the diagram has an initial vertex, a section is initial as soon as its value there is.
* If the diagram is constant and `X` has an initial object `x` over its value, a section which `x`
  maps to by the legs of a colimit cocone is initial.

## Main results

* `ComplementaryLemmas.leftFibrations_sectionSpaceProj`
* `ComplementaryLemmas.isStronglyInitial_section_of_leftAnodyne`
* `ComplementaryLemmas.isStronglyInitial_section_of_isColimitCocone`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial Opposite
  Limits SSet InfinityCat

noncomputable section

namespace ComplementaryLemmas

variable {Q T K K' Z Z' : SSet.{u}} {X : T ⟶ Q ⊗ nerve (AsSmall.{u} FinBasedSet.Skel)}
  {c : K ⟶ nerve (AsSmall.{u} FinBasedSet.Skel)}

/-- The sections form a left fibration over `Q`. -/
theorem leftFibrations_sectionSpaceProj (hX : leftFibrations X)
    (c : K ⟶ nerve (AsSmall.{u} FinBasedSet.Skel)) : leftFibrations (sectionSpaceProj X c) :=
  MorphismProperty.of_isPullback (P := leftHornInclusions.rlp)
    (IsPullback.of_hasPullback ((ihom K).map X) _) (leftFibrations_ihom_map hX K)

/-- The family of sections of a map to the space of sections. -/
def sectionFamily (f : Z ⟶ sectionSpace X c) : K ⊗ Z ⟶ T :=
  uncurry (f ≫ pullback.fst _ _)

/-- The family of sections lies over the diagram. -/
theorem sectionFamily_comp (f : Z ⟶ sectionSpace X c) :
    sectionFamily f ≫ X = lift (snd _ _ ≫ f ≫ sectionSpaceProj X c) (fst _ _ ≫ c) := by
  rw [sectionFamily, ← uncurry_natural_right, Category.assoc, pullback.condition,
    ← Category.assoc, uncurry_natural_left, uncurry_curry, comp_lift, whiskerLeft_snd,
    whiskerLeft_fst_assoc]
  rfl

/-- The family of sections of a restricted parameter. -/
theorem sectionFamily_precomp (g : Z' ⟶ Z) (f : Z ⟶ sectionSpace X c) :
    sectionFamily (g ≫ f) = K ◁ g ≫ sectionFamily f := by
  rw [sectionFamily, Category.assoc, uncurry_natural_left]
  rfl

/-- The family of restricted sections. -/
theorem sectionFamily_restrict (i : K' ⟶ K) (f : Z ⟶ sectionSpace X c) :
    sectionFamily (f ≫ sectionRestrict X i c) = i ▷ Z ≫ sectionFamily f := by
  rw [sectionFamily, Category.assoc, sectionRestrict, pullback.lift_fst, ← Category.assoc,
    uncurry_natural_left, uncurry_pre, whisker_exchange_assoc, sectionFamily]
  rfl

/-- The map to the space of sections of a family of sections. -/
def sectionMap (z : Z ⟶ Q) (σ : K ⊗ Z ⟶ T) (h : σ ≫ X = lift (snd _ _ ≫ z) (fst _ _ ≫ c)) :
    Z ⟶ sectionSpace X c :=
  pullback.lift (curry σ) z (by
    apply uncurry_injective
    rw [uncurry_natural_right, uncurry_curry, h, uncurry_natural_left, uncurry_curry, comp_lift,
      whiskerLeft_snd, whiskerLeft_fst_assoc])

/-- The map of a family of sections lies over its parameter. -/
theorem sectionMap_proj (z : Z ⟶ Q) (σ : K ⊗ Z ⟶ T)
    (h : σ ≫ X = lift (snd _ _ ≫ z) (fst _ _ ≫ c)) :
    sectionMap z σ h ≫ sectionSpaceProj X c = z :=
  pullback.lift_snd _ _ _

/-- The family of sections of the map of a family. -/
theorem sectionFamily_sectionMap (z : Z ⟶ Q) (σ : K ⊗ Z ⟶ T)
    (h : σ ≫ X = lift (snd _ _ ≫ z) (fst _ _ ≫ c)) : sectionFamily (sectionMap z σ h) = σ := by
  rw [sectionFamily, sectionMap, pullback.lift_fst, uncurry_curry]

/-- A map to the space of sections is determined by its family and its parameter. -/
theorem sectionSpace_hom_ext {f g : Z ⟶ sectionSpace X c} (h : sectionFamily f = sectionFamily g)
    (h' : f ≫ sectionSpaceProj X c = g ≫ sectionSpaceProj X c) : f = g :=
  pullback.hom_ext (uncurry_injective h) h'

/-- The section over `y` that a map `s` to `T` gives. -/
def sectionVertex (y : Q _⦋0⦌) (s : K ⟶ T) (hs : s ≫ X = lift (SSet.const y) c) :
    (sectionSpace X c) _⦋0⦌ :=
  SSet.yonedaEquiv (sectionMap (SSet.const y : Δ[0] ⟶ Q) (fst K Δ[0] ≫ s)
    (by rw [Category.assoc, hs, comp_lift, comp_const, comp_const]))

/-- The section that a map gives lies over `y`. -/
theorem sectionVertex_proj (y : Q _⦋0⦌) (s : K ⟶ T) (hs : s ≫ X = lift (SSet.const y) c) :
    (sectionSpaceProj X c).app _ (sectionVertex y s hs) = y := by
  rw [sectionVertex, ← SSet.yonedaEquiv_comp, sectionMap_proj, yonedaEquiv_const]

/-- Restriction of the section over `y` that a map `s` gives. -/
theorem sectionRestrict_sectionVertex (i : K' ⟶ K) (y : Q _⦋0⦌) (s : K ⟶ T)
    (hs : s ≫ X = lift (SSet.const y) c) :
    (sectionRestrict X i c).app _ (sectionVertex y s hs) = sectionVertex y (i ≫ s)
      (by rw [Category.assoc, hs, comp_lift, comp_const]) := by
  rw [sectionVertex, ← SSet.yonedaEquiv_comp, sectionVertex]
  refine congrArg SSet.yonedaEquiv (sectionSpace_hom_ext ?_ ?_)
  · rw [sectionFamily_restrict, sectionFamily_sectionMap, sectionFamily_sectionMap,
      whiskerRight_fst_assoc]
  · rw [sectionMap_proj, Category.assoc]
    exact (congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans (sectionMap_proj _ _ _)

/-- A family of sections that starts at a given section. -/
theorem sectionFamily_of_vertex {y : Q _⦋0⦌} {s : K ⟶ T} {hs : s ≫ X = lift (SSet.const y) c}
    {f : Z ⟶ sectionSpace X c} {z : Z _⦋0⦌} (hz : f.app _ z = sectionVertex y s hs) :
    K ◁ (SSet.const z : Δ[0] ⟶ Z) ≫ sectionFamily f = fst K Δ[0] ≫ s := by
  rw [← sectionFamily_precomp, const_comp, hz, ← SSet.yonedaEquiv_symm_zero, sectionVertex,
    Equiv.symm_apply_apply, sectionFamily_sectionMap]

/-- **Sections over a diagram with an initial vertex.**  A section is initial when its value at
that vertex is. -/
theorem isStronglyInitial_section_of_leftAnodyne (hX : leftFibrations X) {k : K _⦋0⦌}
    (hk : leftAnodyne (SSet.const k : (Δ[0] : SSet.{u}) ⟶ K)) {L : SSet.{u}} {j : L ⟶ T} {π : L ⟶ Q}
    (hL : IsPullback j π X (lift (𝟙 Q) (SSet.const (c.app _ k)))) {x : L _⦋0⦌}
    (hx : IsStronglyInitial x) {y : Q _⦋0⦌} {s : K ⟶ T} (hs : s ≫ X = lift (SSet.const y) c)
    (hxs : j.app _ x = s.app _ k) : IsStronglyInitial (sectionVertex y s hs) := by
  intro n σ hσ
  let S : SSet.{u} := ∂Δ[n + 1]
  let b : Δ[0] ⟶ S := SSet.const (boundaryVertex n 0)
  let a : S ⟶ T := lift (SSet.const k) (𝟙 S) ≫ sectionFamily σ
  let v : S ⟶ Q := σ ≫ sectionSpaceProj X c
  have ha : a ≫ X = v ≫ lift (𝟙 Q) (SSet.const (c.app _ k)) := by
    rw [Category.assoc, sectionFamily_comp, comp_lift, comp_lift, lift_snd_assoc, lift_fst_assoc,
      Category.id_comp, Category.comp_id, const_comp, comp_const]
  have hxj : (SSet.const x : Δ[0] ⟶ L) ≫ j = SSet.const k ≫ s := by
    rw [const_comp, const_comp, hxs]
  have hxπ : (SSet.const x : Δ[0] ⟶ L) ≫ π = SSet.const y := by
    have h := congrArg ((SSet.const x : Δ[0] ⟶ L) ≫ · ≫ fst _ _) hL.w
    simp only [Category.assoc, lift_fst, Category.comp_id] at h
    rw [← h, reassoc_of% hxj, ← Category.assoc s, hs, lift_fst, comp_const]
  -- the values at `k` of the boundary start at `x`, so they extend
  have hb : b ≫ hL.lift a v ha = SSet.const x := by
    refine hL.hom_ext ?_ ?_
    · have e : b ≫ lift (SSet.const k) (𝟙 S) = lift (SSet.const k) (𝟙 Δ[0]) ≫ K ◁ b := by
        rw [comp_lift, lift_whiskerLeft, comp_const, Category.comp_id, Category.id_comp]
      rw [Category.assoc, hL.lift_fst, hxj, reassoc_of% e, sectionFamily_of_vertex hσ,
        lift_fst_assoc]
    · rw [Category.assoc, hL.lift_snd, hxπ, ← Category.assoc, const_comp, hσ, const_comp,
        sectionVertex_proj]
  obtain ⟨τ, hτ⟩ := hx n (hL.lift a v ha) (by
    have h := congrArg SSet.yonedaEquiv hb
    rwa [const_comp, yonedaEquiv_const, yonedaEquiv_const] at h)
  -- and the extension lifts to sections
  obtain ⟨F, hFX, hFk, hFS⟩ := hX.exists_lift_pushoutProduct (SSet.const k : Δ[0] ⟶ K)
    (∂Δ[n + 1] : (Δ[n + 1] : SSet.{u}).Subcomplex).ι (leftAnodyne_pushoutObjObjι' _ hk)
    (lift (snd _ _ ≫ τ ≫ π) (fst _ _ ≫ c)) (snd _ _ ≫ τ ≫ j) (sectionFamily σ)
    (by
      rw [Category.assoc, Category.assoc, hL.w, comp_lift, comp_lift, comp_lift, comp_lift,
        whiskerRight_snd_assoc, whiskerRight_fst_assoc, const_comp, Category.comp_id]
      simp only [comp_const])
    (by
      rw [sectionFamily_comp, comp_lift, whiskerLeft_snd_assoc, whiskerLeft_fst_assoc,
        reassoc_of% hτ, hL.lift_snd])
    (by
      have e : SSet.const k ▷ S = snd Δ[0] S ≫ lift (SSet.const k) (𝟙 S) := by
        rw [comp_lift, comp_const, Category.comp_id, ← whiskerRight_snd (SSet.const k) S]
        exact CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)
      rw [whiskerLeft_snd_assoc, reassoc_of% hτ, hL.lift_fst, e, Category.assoc])
  refine ⟨sectionMap (τ ≫ π) F hFX, sectionSpace_hom_ext ?_ ?_⟩
  · rw [sectionFamily_precomp, sectionFamily_sectionMap, hFS]
  · rw [Category.assoc, sectionMap_proj, ← Category.assoc, hτ, hL.lift_snd]

/-- Cylinders from an initial object extend along monomorphisms. -/
theorem exists_cylinder_of_isStronglyInitial {L A B : SSet.{u}} {x : L _⦋0⦌}
    (hx : IsStronglyInitial x) (i : A ⟶ B) [Mono i] (G : A ⊗ Δ[1] ⟶ L) (g : B ⟶ L)
    (h₀ : ι₀ ≫ G = SSet.const x) (h₁ : ι₁ ≫ G = i ≫ g) :
    ∃ F : B ⊗ Δ[1] ⟶ L, ι₀ ≫ F = SSet.const x ∧ ι₁ ≫ F = g ∧ i ▷ Δ[1] ≫ F = G := by
  let r : A ⟶ (Subcomplex.range i : SSet.{u}) := Subcomplex.toRange i
  have hr : r ≫ (Subcomplex.range i).ι = i := Subcomplex.toRange_ι i
  obtain ⟨F, hF₀, hF₁, hF⟩ := hx.exists_extension_ends (S := Subcomplex.range i)
    (inv r ▷ Δ[1] ≫ G) (SSet.const x) g (by rw [ι₀_comp_assoc, h₀, comp_const, comp_const])
    (by rw [ι₁_comp_assoc, h₁, ← Category.assoc, IsIso.inv_comp_eq _ |>.2 hr.symm])
    fun n b _ => InfinityCat.const_app_vertex _ _
  exact ⟨F, hF₀, hF₁, by rw [← hr, comp_whiskerRight_assoc, hF, ← comp_whiskerRight_assoc,
    IsIso.hom_inv_id, id_whiskerRight, Category.id_comp]⟩

/-- **Sections over a constant diagram.**  Let `x` be an initial object over the value of the
diagram.  A section is initial when there are maps from `x` to its values that lie over a colimit
cocone. -/
theorem isStronglyInitial_section_of_isColimitCocone (hX : leftFibrations X)
    {m : (nerve (AsSmall.{u} FinBasedSet.Skel)) _⦋0⦌} (hc : c = SSet.const m) {L : SSet.{u}}
    {j : L ⟶ T} {π : L ⟶ Q} (hL : IsPullback j π X (lift (𝟙 Q) (SSet.const m))) {x : L _⦋0⦌}
    (hx : IsStronglyInitial x) {y : Q _⦋0⦌} {h : K ⊗ Δ[1] ⟶ Q} (hh : IsColimitCocone h y)
    (e : K ⊗ Δ[1] ⟶ T) (he : e ≫ X = lift h (SSet.const m)) (he₀ : ι₀ ≫ e = SSet.const (j.app _ x))
    {s : K ⟶ T} (he₁ : ι₁ ≫ e = s) (hs : s ≫ X = lift (SSet.const y) c) :
    IsStronglyInitial (sectionVertex y s hs) := by
  subst hc
  obtain ⟨h₁, hh⟩ := hh
  have hπ : leftFibrations π := MorphismProperty.of_isPullback (P := leftHornInclusions.rlp) hL hX
  intro n σ hσ
  let S : SSet.{u} := ∂Δ[n + 1]
  let b : Δ[0] ⟶ S := SSet.const (boundaryVertex n 0)
  have hK {A B : SSet.{u}} (i : A ⟶ B) (hi : Mono i) : Mono (K ◁ i) :=
    ⟨fun p q h => CartesianMonoidalCategory.hom_ext _ _ (by simpa using h =≫ fst _ _)
      ((cancel_mono i).1 (by simpa using h =≫ snd _ _))⟩
  have := hK b (SplitMono.mono ⟨stdSimplex.isTerminalObj₀.from _,
    stdSimplex.isTerminalObj₀.hom_ext _ _⟩)
  have := hK (∂Δ[n + 1] : (Δ[n + 1] : SSet.{u}).Subcomplex).ι inferInstance
  let v : S ⟶ Q := σ ≫ sectionSpaceProj X (SSet.const m)
  have hv : b ≫ v = SSet.const y := by
    rw [← Category.assoc, const_comp, hσ, const_comp, sectionVertex_proj]
  -- the boundary and the given maps as families of objects over `m`
  let f : K ⊗ S ⟶ L := hL.lift (sectionFamily σ) (snd _ _ ≫ v) (by
    rw [sectionFamily_comp, comp_lift, Category.comp_id, comp_const, comp_const])
  let e' : K ⊗ Δ[1] ⟶ L := hL.lift e h (by rw [he, comp_lift, Category.comp_id, comp_const])
  have he'₀ : ι₀ ≫ e' = SSet.const x := hL.hom_ext
    (by rw [Category.assoc, hL.lift_fst, he₀, const_comp]) (by
      have h' := congrArg (ι₀ ≫ · ≫ fst _ _) he
      have h'' := congrArg ((SSet.const x : K ⟶ L) ≫ · ≫ fst _ _) hL.w
      simp only [Category.assoc, lift_fst, Category.comp_id] at h' h''
      rw [Category.assoc, hL.lift_snd, ← h', ← h'', reassoc_of% he₀, const_comp, const_comp]
      rfl)
  -- maps from `x` to the boundary
  obtain ⟨F, hF₀, hF₁, hF⟩ := exists_cylinder_of_isStronglyInitial hx (K ◁ b)
    (fst K Δ[0] ▷ Δ[1] ≫ e') f (by rw [ι₀_comp_assoc, he'₀, comp_const]) (by
      refine hL.hom_ext ?_ ?_
      · rw [Category.assoc, Category.assoc, Category.assoc, hL.lift_fst, hL.lift_fst,
          sectionFamily_of_vertex hσ, ι₁_comp_assoc, he₁]
      · rw [Category.assoc, Category.assoc, Category.assoc, hL.lift_snd, hL.lift_snd,
          ι₁_comp_assoc, h₁, comp_const, whiskerLeft_snd_assoc, hv, comp_const])
  -- extend their images in `Q`
  have hh₀ : ι₀ ≫ h = SSet.const (π.app _ x) := by
    rw [← const_comp, ← he'₀, Category.assoc, hL.lift_snd]
  have hFπ : ι₀ ≫ F ≫ π = fst K S ≫ ι₀ ≫ h := by
    rw [hh₀, ← Category.assoc, hF₀, const_comp, comp_const]
  have hFv : ι₁ ≫ F ≫ π = snd K S ≫ v := by rw [← Category.assoc, hF₁, hL.lift_snd]
  have hstart : b ≫ altSlice.lift (F ≫ π) v hFπ hFv =
      SSet.const (altSlice.coconeVertex h y h₁) := by
    rw [const_coconeVertex, altSlice.comp_lift]
    congr 1
    rw [reassoc_of% hF, hL.lift_snd]
  obtain ⟨τ, hτ⟩ := hh n (altSlice.lift (F ≫ π) v hFπ hFv) (by
    have h := congrArg SSet.yonedaEquiv hstart
    rwa [const_comp, yonedaEquiv_const, yonedaEquiv_const] at h)
  obtain ⟨G, w, hG₀, hG₁, rfl⟩ := altSlice.exists_lift_eq τ
  rw [altSlice.comp_lift] at hτ
  obtain ⟨hGF, hwv⟩ := altSlice.eq_of_lift_eq hτ
  -- and lift the extension
  obtain ⟨R, hRπ, hRF, hR₀⟩ := hπ.exists_homotopy_lift
    (K ◁ (∂Δ[n + 1] : (Δ[n + 1] : SSet.{u}).Subcomplex).ι) G F (SSet.const x) hGF.symm
    (by rw [hG₀, hh₀, const_comp, comp_const]) (by rw [comp_const, hF₀])
  refine ⟨sectionMap w (ι₁ ≫ R ≫ j) ?_, sectionSpace_hom_ext ?_ ?_⟩
  · rw [Category.assoc, Category.assoc, hL.w, reassoc_of% hRπ, reassoc_of% hG₁, comp_lift,
      Category.comp_id, comp_const]
    rw [comp_lift, comp_const, comp_const]
  · rw [sectionFamily_precomp, sectionFamily_sectionMap, ← ι₁_comp_assoc, reassoc_of% hRF,
      reassoc_of% hF₁, hL.lift_fst]
  · rw [Category.assoc, sectionMap_proj, hwv]

end ComplementaryLemmas
