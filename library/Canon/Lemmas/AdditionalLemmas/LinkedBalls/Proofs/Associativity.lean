/-
Composition of cobordisms of linked balls is associative up to isotopy.
-/
import Canon.Lemmas.AdditionalLemmas.LinkedBalls.Proofs.Composites
import Canon.Lemmas.AdditionalLemmas.LinkedBalls.RegionDiffeomorph
import Canon.Lemmas.FoamCategories.Ball.Witnesses.FramedComposite
import Canon.Lemmas.FurtherNotions.RadialUnits

/-!
# Associativity of composites

A composite of cobordisms of linked balls is the union of two surfaces that isotopies have
straightened at the middle sphere.  Of three cobordisms in succession the middle one can be
straightened at both its ends.  Then the union of the three surfaces is a composite in both ways.
The framings, if there are any, are joined with the surfaces.

## Main results

* `AdditionalLemmas.LinkedBalls.exists_isUnion_isUnion`: three straightened cobordisms.
* `AdditionalLemmas.LinkedBalls.equivalent_of_isComposite_isComposite`: composition is associative up to
  isotopy.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter Manifold FoamCat FloerLinks.LinkedBall FurtherNotions.LinkedBalls
open FurtherNotions.RadialUnits (carrier_eq_image_frames isComposite_of_frames_eq)

noncomputable section

namespace AdditionalLemmas.LinkedBalls

variable {W X Y Z : BallLink} {framed : Bool}

/-- The cobordism `h` is the union of `f` and `g`, which are straight at the middle sphere. -/
def IsUnion (h : BallCobordism X Z framed) (f : BallCobordism X Y framed)
    (g : BallCobordism Y Z framed) : Prop :=
  (∀ x, h.embedding x = g.embedding (f.embedding x)) ∧
    h.surface.frames = g.surface.frames ∪ Prod.map (tangentMap (𝓡∂ 4) (𝓡∂ 4) g.embedding)
      (tangentMap (𝓡∂ 4) (𝓡∂ 4) g.embedding) '' f.surface.frames ∧
    h.framing = g.framing ∪ tangentMap (𝓡∂ 4) (𝓡∂ 4) g.embedding '' f.framing

/-- A union is a composite. -/
theorem IsUnion.isComposite {h : BallCobordism X Z framed} {f : BallCobordism X Y framed}
    {g : BallCobordism Y Z framed} (hu : IsUnion h f g) : BallCobordism.IsComposite h f g :=
  isComposite_of_frames_eq hu.1 hu.2.1 hu.2.2

/-- The points of a union. -/
theorem IsUnion.carrier_eq {h : BallCobordism X Z framed} {f : BallCobordism X Y framed}
    {g : BallCobordism Y Z framed} (hu : IsUnion h f g) :
    h.surface.carrier = g.surface.carrier ∪ g.embedding '' f.surface.carrier := by
  rw [carrier_eq_image_frames h.surface, carrier_eq_image_frames g.surface,
    carrier_eq_image_frames f.surface, hu.2.1, image_union, image_image, image_image]
  rfl

/-- **Straightening three cobordisms.**  Of three cobordisms in succession the first and the second,
and the second and the third, are straight at their common sphere after isotopies. -/
theorem exists_isUnion_isUnion {k : BallCobordism W X framed} {f : BallCobordism X Y framed}
    {g : BallCobordism Y Z framed} (hkf : k.outer = f.inner) (hfg : f.outer = g.inner) :
    ∃ (k' : BallCobordism W X framed) (f' : BallCobordism X Y framed)
      (g' : BallCobordism Y Z framed) (p : BallCobordism W Y framed) (r : BallCobordism X Z framed),
      k.Equivalent k' ∧ f.Equivalent f' ∧ g.Equivalent g' ∧ IsUnion p k' f' ∧ IsUnion r f' g' := by
  -- the first two
  obtain ⟨p, U, V, φ, χ, -, hkU, hφ, -, hbV, hχ, pe, -, pf, pn⟩ :=
    exists_isComposite_of_outer_eq hkf
  have hk : ∀ x, φ 1 (k.embedding x) = k.embedding x := fun x =>
    hφ.2.2 1 _ (Or.inl (hkU (mem_range_self x)))
  have hf : ∀ x ∈ (𝓡∂ 4).boundary X.space, χ 1 (f.embedding x) = f.embedding x := fun x hx =>
    hχ.2.2 1 _ (Or.inr (mem_image_of_mem _ hx))
  obtain ⟨k₁, hk₁, ke, -, kf, kn⟩ := exists_equivalent_carry k k hφ subset_union_right
    (fun x _ => hk x) ((image_image _ _ _).trans (image_congr fun x _ => hk x))
  obtain ⟨f₁, hf₁, fe, -, ff, fn⟩ := exists_equivalent_carry f f hχ
    (hbV.trans subset_union_left) hf
    (image_interior_eq _ (fun y hy => hχ.2.2 1 y (Or.inl (hbV hy))) hf)
  -- the last two
  obtain ⟨r, U', V', φ', χ', -, hfU', hφ', -, hbV', hχ', re, -, rf, rn⟩ :=
    exists_isComposite_of_outer_eq ((BallCobordism.Equivalent.framings_eq hf₁).2.symm.trans hfg)
  have hf' : ∀ x, φ' 1 (f₁.embedding x) = f₁.embedding x := fun x =>
    hφ'.2.2 1 _ (Or.inl (hfU' (mem_range_self x)))
  have hg : ∀ y ∈ (𝓡∂ 4).boundary Y.space, χ' 1 (g.embedding y) = g.embedding y := fun y hy =>
    hχ'.2.2 1 _ (Or.inr (mem_image_of_mem _ hy))
  obtain ⟨f₂, hf₂, fe₂, -, ff₂, fn₂⟩ := exists_equivalent_carry f₁ f₁ hφ' subset_union_right
    (fun x _ => hf' x) ((image_image _ _ _).trans (image_congr fun x _ => hf' x))
  obtain ⟨g₁, hg₁, ge, -, gf, gn⟩ := exists_equivalent_carry g g hχ'
    (hbV'.trans subset_union_left) hg
    (image_interior_eq _ (fun y hy => hχ'.2.2 1 y (Or.inl (hbV' hy))) hg)
  -- the first composite, carried along
  have hp' : ∀ x, φ' 1 (p.embedding x) = p.embedding x := fun x => by rw [pe, ← fe, hf']
  obtain ⟨p₁, -, pe₁, -, pf₁, pn₁⟩ := exists_equivalent_carry p p hφ' subset_union_right
    (fun x _ => hp' x) ((image_image _ _ _).trans (image_congr fun x _ => hp' x))
  have hfs := f.contMDiff_embedding'
  have hgs := g.contMDiff_embedding'
  have e : φ' 1 ∘ (f.embedding ∘ φ 1) = f.embedding ∘ φ 1 := funext fun x => fe ▸ hf' (φ 1 x)
  refine ⟨k₁, f₂, g₁, p₁, r, hk₁, Equivalent.trans hf₁ hf₂, hg₁, ⟨fun x => ?_, ?_, ?_⟩,
    fun x => ?_, ?_, ?_⟩
  · rw [pe₁, pe, fe₂, fe, ke]
  · rw [pf₁, pf, image_union, fe₂, fe, ff₂, ff, kf, image_frames_comp hfs (φ 1).contMDiff]
    refine congrArg (_ ∪ ·) ((image_frames_comp (φ' 1).contMDiff
      (hfs.comp (φ 1).contMDiff) _).trans ?_)
    rw [e]
  · rw [pn₁, pn, image_union, fe₂, fe, fn₂, fn, kn, image_framing_comp hfs (φ 1).contMDiff]
    refine congrArg (_ ∪ ·) ((image_framing_comp (φ' 1).contMDiff
      (hfs.comp (φ 1).contMDiff) _).trans ?_)
    rw [e]
  · rw [re, ge, fe₂]
  · rw [rf, gf, ge, ff₂, image_frames_comp hgs (φ' 1).contMDiff]
    rfl
  · rw [rn, gn, ge, fn₂, image_framing_comp hgs (φ' 1).contMDiff]
    rfl

/-- The boundary of a surface consists of points of it. -/
theorem boundary_subset_carrier (S : OrientedSurface (𝓡∂ 4) X.space) : S.boundary ⊆ S.carrier := by
  obtain ⟨T, _, _, _, _, _, -, ι, -, -, -, hc, hb, -⟩ := S.exists_parametrization'
  rw [hc, hb]
  exact image_subset_range _ _

/-- A collared surface meets the boundary sphere in the curves. -/
theorem exists_eq_of_isCollaredAlong {A bd : Set X.space} {n : ℕ} {γ : Fin n → ℝ → X.space} {s : ℝ}
    {S : OrientedSurface (𝓡∂ 4) X.space} (h : IsCollaredAlong A bd γ s S) {x : X.space}
    (hx : x ∈ S.carrier) (hb : x ∈ bd) : ∃ i t, x = γ i t := by
  obtain ⟨ε, c, hε, -, h2, -, h4, -, -, h7, -⟩ := h
  obtain ⟨⟨p, τ⟩, ⟨-, hτ⟩, rfl⟩ := h4.ge hb
  obtain rfl : τ = 0 := hτ
  obtain ⟨q, ⟨hq, i, t, hit⟩, hqe⟩ := h7.le ⟨hx, _, ⟨mem_univ _, le_rfl, hε⟩, rfl⟩
  obtain rfl := h2 hq ⟨mem_univ _, le_rfl, hε⟩ hqe
  exact ⟨i, t, hit⟩

/-- The interior of the inner ball is open in the outer one. -/
theorem isOpen_image_interior (f : BallCobordism X Y framed) :
    IsOpen (f.embedding '' (𝓡∂ 4).interior X.space) := by
  obtain ⟨P, Q, -, -, hP⟩ := FloerLinks.Ball.exists_nested_diffeomorph f
  rw [show f.embedding '' (𝓡∂ 4).interior X.space = {y | ‖UnitBall.val (P.symm y)‖ < 1 / 2} from
    ext fun y => not_iff_not.1 ((FloerLinks.Ball.nested_norms hP y).1.trans not_lt.symm)]
  exact isOpen_lt (UnitBall.contMDiff_val.continuous.comp P.symm.continuous).norm continuous_const

/-- The embedding of the inner ball is open at interior points. -/
theorem image_mem_nhdsWithin (f : BallCobordism X Y framed) {x : X.space}
    (hx : x ∈ (𝓡∂ 4).interior X.space) {A M : Set X.space} (hM : M ∈ 𝓝[A] x) {A' : Set Y.space}
    (hA : ∀ x, f.embedding x ∈ A' → x ∈ A) : f.embedding '' M ∈ 𝓝[A'] f.embedding x := by
  obtain ⟨O, hO, hxO, hOM⟩ := mem_nhdsWithin.1 hM
  obtain ⟨κ⟩ := nonempty_unitCoordinates X
  have : CompactSpace X.space := κ.compactSpace
  obtain ⟨U, hU, rfl⟩ := (f.contMDiff_embedding'.continuous.isClosedEmbedding
    f.injective_embedding').isInducing.isOpen_iff.1 hO
  refine mem_nhdsWithin.2 ⟨_, (isOpen_image_interior f).inter hU, ⟨mem_image_of_mem _ hx, hxO⟩, ?_⟩
  rintro _ ⟨⟨⟨z, -, rfl⟩, hzU⟩, hz⟩
  exact ⟨z, hOM ⟨hzU, hA z hz⟩, rfl⟩

/-- The framings of three cobordisms in succession. -/
theorem IsUnion.framing_eq {k : BallCobordism W X framed} {f : BallCobordism X Y framed}
    {g : BallCobordism Y Z framed} {p : BallCobordism W Y framed} {r : BallCobordism X Z framed}
    (hr : IsUnion r f g) (hp : IsUnion p k f) :
    r.framing ∪ tangentMap (𝓡∂ 4) (𝓡∂ 4) r.embedding '' k.framing =
      g.framing ∪ tangentMap (𝓡∂ 4) (𝓡∂ 4) g.embedding '' p.framing := by
  rw [hr.2.2, hp.2.2, funext hr.1, image_union, union_assoc,
    image_framing_comp g.contMDiff_embedding' f.contMDiff_embedding']
  rfl

/-- **The framing of three cobordisms.**  Let the first and the second, and the second and the
third, of three framed cobordisms in succession be straight at their common sphere.  Then their
framings are together one of the union of the three surfaces. -/
theorem exists_framing_of_isUnion {k : BallCobordism W X true} {f : BallCobordism X Y true}
    {g : BallCobordism Y Z true} {p : BallCobordism W Y true} {r : BallCobordism X Z true}
    (hp : IsUnion p k f) (hr : IsUnion r f g) {S : OrientedSurface (𝓡∂ 4) Z.space}
    (hSc : S.carrier = r.surface.carrier ∪ r.embedding '' k.surface.carrier)
    (hSf : S.frames = r.surface.frames ∪ Prod.map (tangentMap (𝓡∂ 4) (𝓡∂ 4) r.embedding)
      (tangentMap (𝓡∂ 4) (𝓡∂ 4) r.embedding) '' k.surface.frames) :
    ∃ F : Lasagna.Surface (𝓡∂ 4) Z.space, F.carrier = S.carrier ∧ F.frames = S.frames ∧
      F.normal = r.framing ∪ tangentMap (𝓡∂ 4) (𝓡∂ 4) r.embedding '' k.framing := by
  obtain ⟨c, _, hc⟩ := exists_isCoordinate Z.exists_parametrization'
  obtain ⟨Fr, -, hFr, hFrn⟩ := r.isFraming'.2.2.1
  obtain ⟨Fk, -, hFk, hFkn⟩ := k.isFraming'.2.2.1
  obtain ⟨Fp, -, -, hFpn⟩ := p.isFraming'.2.2.1
  have hg := g.contMDiff_embedding'.mdifferentiable (by simp)
  have hgd : ∀ y, Injective (mfderiv (𝓡∂ 4) (𝓡∂ 4) g.embedding y) := fun y =>
    (bijective_mfderiv_embedding g.unframe y).1
  have hrd : ∀ x, Injective (mfderiv (𝓡∂ 4) (𝓡∂ 4) r.embedding x) := fun x =>
    (bijective_mfderiv_embedding r.unframe x).1
  have hre : r.embedding = g.embedding ∘ f.embedding := funext hr.1
  -- the first two cobordisms, carried in by the last
  have hN := hr.framing_eq hp
  have hcar : S.carrier = g.surface.carrier ∪ g.embedding '' p.surface.carrier := by
    rw [hSc, hr.carrier_eq, hp.carrier_eq, hre, image_comp, image_union, union_assoc]
  have hO := isOpen_image_interior g
  set O := g.embedding '' (𝓡∂ 4).interior Y.space
  have hrO : ∀ x, r.embedding x ∈ O := fun x =>
    hr.1 x ▸ mem_image_of_mem _ (f.range_subset_interior' (mem_range_self x))
  have hgO : ∀ v ∈ g.framing, v.proj ∉ O := fun v hv =>
    g.surface_subset' (g.bijOn_framing.mapsTo hv)
  refine exists_surface_of_locally hc.contMDiff hc.bijective_mfderiv (fun v hv v' hv' e => ?_) ?_
    fun z₀ hz₀ => ?_
  · by_cases h : v.proj ∈ O
    · obtain ⟨w, hw, rfl⟩ := (hN.le hv).resolve_left fun h' => hgO v h' h
      obtain ⟨w', hw', rfl⟩ := (hN.le hv').resolve_left fun h' => hgO v' h' (e ▸ h)
      rw [p.bijOn_framing.injOn hw hw' (g.injective_embedding' e)]
    · have key : ∀ v ∈ r.framing ∪ tangentMap (𝓡∂ 4) (𝓡∂ 4) r.embedding '' k.framing,
          v.proj ∉ O → v ∈ r.framing := fun v hv h => hv.resolve_right fun ⟨w, _, hw⟩ =>
        h (hw ▸ hrO w.proj)
      exact r.bijOn_framing.injOn (key v hv h) (key v' hv' (e ▸ h)) e
  · rintro _ (hv | ⟨v, hv, rfl⟩)
    · obtain ⟨u, w, huw, hne⟩ :=
        (FurtherTheorems.LinksInSpheres.eq_and_exists_of_mem_normal (hFrn.ge hv)).2
      exact ⟨u, w, hSf.ge (Or.inl (hFr.le huw)), hne⟩
    · exact exists_frame_tangentMap hrd (subset_union_right.trans hSf.ge)
        (hFk ▸ (FurtherTheorems.LinksInSpheres.eq_and_exists_of_mem_normal (hFkn.ge hv)).2)
  · by_cases h : z₀ ∈ O
    · have hcg := tangentMap_comp (hc.contMDiff.mdifferentiable (by simp)) hg
      obtain ⟨n, hn, hnv⟩ := exists_field_of_normal Fp (hc.contMDiff.comp g.contMDiff_embedding')
        (hc.injective.comp g.injective_embedding') fun y => by
          rw [mfderiv_comp y (hc.contMDiff.mdifferentiable (by simp) _) (hg y)]
          exact (hc.bijective_mfderiv _).1.comp (hgd y)
      refine ⟨n, hn, ?_⟩
      filter_upwards [hO.mem_nhds h] with z hz hzS
      obtain ⟨y, hy, rfl⟩ := (hcar.le hzS).resolve_left fun h' => g.surface_subset' h' hz
      obtain ⟨v, hv, rfl⟩ := p.bijOn_framing.surjOn hy
      have e := hnv v (hFpn.ge hv)
      rw [hcg] at e
      exact ⟨_, hN.ge (Or.inr (mem_image_of_mem _ hv)), rfl, e⟩
    · obtain ⟨n, hn, hnv⟩ := exists_field_of_normal Fr hc.contMDiff hc.injective fun x =>
        (hc.bijective_mfderiv x).1
      obtain ⟨κX⟩ := nonempty_unitCoordinates X
      have : CompactSpace X.space := κX.compactSpace
      refine ⟨n, hn, ?_⟩
      have hcl := (isCompact_range r.contMDiff_embedding'.continuous).isClosed
      filter_upwards [hcl.isOpen_compl.mem_nhds fun ⟨x, hx⟩ => h (hx ▸ hrO x)] with z hz hzS
      obtain ⟨v, hv, rfl⟩ := r.bijOn_framing.surjOn ((hSc.le hzS).resolve_right fun ⟨x, _, hx⟩ =>
        hz ⟨x, hx⟩)
      exact ⟨v, Or.inl hv, rfl, hnv v (hFrn.ge hv)⟩

/-- **The union of three cobordisms.**  If the first and the second, and the second and the third,
of three cobordisms in succession are straight at their common sphere, the union of all three is one
of the first with the last two and of the first two with the last. -/
theorem exists_isUnion_assoc {k : BallCobordism W X framed} {f : BallCobordism X Y framed}
    {g : BallCobordism Y Z framed} {p : BallCobordism W Y framed} {r : BallCobordism X Z framed}
    (hp : IsUnion p k f) (hr : IsUnion r f g) :
    ∃ q : BallCobordism W Z framed, IsUnion q p g ∧ IsUnion q k r := by
  obtain ⟨κ⟩ := nonempty_unitCoordinates Z
  obtain ⟨κX⟩ := nonempty_unitCoordinates X
  have : CompactSpace X.space := κX.compactSpace
  let B := k.surface.mapImmersion r.embedding r.contMDiff_embedding' r.injective_embedding'
    fun x => (bijective_mfderiv_embedding r.unframe x).1
  let B' := p.surface.mapImmersion g.embedding g.contMDiff_embedding' g.injective_embedding'
    fun x => (bijective_mfderiv_embedding g.unframe x).1
  let e : W.space → Z.space := fun w => r.embedding (k.embedding w)
  let C : Set Z.space := Z.link.carrier ∪ e '' W.link.carrier
  have hre : r.embedding = g.embedding ∘ f.embedding := funext hr.1
  have hcar : r.surface.carrier ∪ B.carrier = B'.carrier ∪ g.surface.carrier := by
    show _ ∪ r.embedding '' _ = g.embedding '' _ ∪ _
    rw [hr.carrier_eq, hp.carrier_eq, hre, image_union, image_comp, union_assoc, union_comm]
  have hfra : r.surface.frames ∪ B.frames = B'.frames ∪ g.surface.frames := by
    show _ ∪ Prod.map _ _ '' _ = Prod.map _ _ '' _ ∪ _
    rw [hr.2.1, hp.2.1, hre, image_union, image_frames_comp g.contMDiff_embedding'
      f.contMDiff_embedding', union_assoc, union_comm]
  -- boundaries
  have hZr : Z.link.carrier ⊆ r.surface.carrier := fun z hz =>
    boundary_subset_carrier _ (r.boundary_eq'.ge (Or.inl hz))
  have hZg : Z.link.carrier ⊆ g.surface.carrier := fun z hz =>
    boundary_subset_carrier _ (g.boundary_eq'.ge (Or.inl hz))
  have hXk : X.link.carrier ⊆ k.surface.carrier := fun z hz =>
    boundary_subset_carrier _ (k.boundary_eq'.ge (Or.inl hz))
  have hWk : k.embedding '' W.link.carrier ⊆ k.surface.carrier := fun z hz =>
    boundary_subset_carrier _ (k.boundary_eq'.ge (Or.inr hz))
  have heB : e '' W.link.carrier ⊆ B.carrier := by
    rintro _ ⟨w, hw, rfl⟩
    exact mem_image_of_mem _ (hWk (mem_image_of_mem _ hw))
  have hC : C ⊆ r.surface.carrier ∪ B.carrier := union_subset_union hZr heB
  obtain ⟨S, hSc, hSb, hSf⟩ := κ.exists_union r.surface B hC (fun x hx hxB => by
      rw [r.boundary_eq']
      refine or_congr_right (iff_of_false (fun h => hxB (heB h)) ?_)
      rintro ⟨z, hz, rfl⟩
      exact hxB (mem_image_of_mem _ (hXk hz)))
    (fun x hx hxr => by
      show _ ↔ x ∈ r.embedding '' k.surface.boundary
      rw [k.boundary_eq', image_union, image_image]
      refine or_congr_left (iff_of_false (fun h => hxr (hZr h)) fun h => hxr ?_)
      exact boundary_subset_carrier _ (r.boundary_eq'.ge (Or.inr h)))
    (fun x hx hxB => by
      have hxB' : x ∉ g.surface.carrier := by
        obtain ⟨z, -, rfl⟩ := hxB
        rw [hr.1]
        exact fun h => g.surface_subset' h
          (mem_image_of_mem _ (f.range_subset_interior' (mem_range_self z)))
      obtain ⟨D, i, q₀, h1, h2, h3, h4⟩ := κ.exists_param_of_notMem B' g.surface (C := C)
        (hC.trans hcar.subset) (fun z hz hzg => by
          show _ ↔ z ∈ g.embedding '' p.surface.boundary
          rw [p.boundary_eq', image_union, image_image]
          refine or_congr (iff_of_false (fun h => hzg (hZg h)) fun h => hzg ?_) ?_
          · exact boundary_subset_carrier _ (g.boundary_eq'.ge (Or.inr h))
          · exact iff_of_eq (congrArg (z ∈ ·) (image_congr fun w _ =>
              (hr.1 _).trans (congrArg g.embedding (hp.1 w).symm))))
        ((hcar.le (Or.inl hx)).resolve_right hxB') hxB'
      refine ⟨D, i, q₀, h1, h2, h3, ?_⟩
      rw [UnitCoordinates.pairs, UnitCoordinates.pairs, ← image_union, ← image_union] at h4 ⊢
      rwa [hcar, hfra])
  -- the region
  have hkr : (r.embedding '' (𝓡∂ 4).interior X.space)ᶜ ⊆ (e '' (𝓡∂ 4).interior W.space)ᶜ := by
    refine compl_subset_compl.2 ?_
    rintro _ ⟨w, -, rfl⟩
    exact mem_image_of_mem _ (k.range_subset_interior' (mem_range_self w))
  have hek : r.embedding '' (k.embedding '' (𝓡∂ 4).interior W.space)ᶜ ⊆
      (e '' (𝓡∂ 4).interior W.space)ᶜ := by
    rintro _ ⟨x, hx, rfl⟩ ⟨w, hw, he⟩
    exact hx ⟨w, hw, r.injective_embedding' he⟩
  -- the two surfaces have the link in common
  have hbd : ∀ x, r.embedding x ∉ r.embedding '' (𝓡∂ 4).interior X.space →
      x ∈ (𝓡∂ 4).boundary X.space := fun x h => by
    rw [← ModelWithCorners.compl_interior]
    exact fun hx => h (mem_image_of_mem _ hx)
  have hboth : ∀ x ∈ k.surface.carrier, r.embedding x ∉ r.embedding '' (𝓡∂ 4).interior X.space →
      r.embedding x ∈ r.surface.carrier := fun x hx hxr => by
    obtain ⟨i, t, rfl⟩ := exists_eq_of_isCollaredAlong k.collar_outer' hx (hbd x hxr)
    exact boundary_subset_carrier _ (r.boundary_eq'.ge
      (Or.inr (mem_image_of_mem _ (mem_iUnion.2 ⟨i, t, rfl⟩))))
  let q : BallCobordism W Z framed :=
    { embedding := e
      contMDiff_embedding' := r.contMDiff_embedding'.comp k.contMDiff_embedding'
      injective_embedding' := r.injective_embedding'.comp k.injective_embedding'
      preserves_embedding' := fun w =>
        Orientation.PreservesAt.comp (r.preserves_embedding' _) (k.preserves_embedding' w)
          ((r.contMDiff_embedding' _).mdifferentiableAt (by simp))
          ((k.contMDiff_embedding' w).mdifferentiableAt (by simp))
      range_subset_interior' := (range_comp_subset_range _ _).trans r.range_subset_interior'
      surface := S
      surface_subset' := hSc.le.trans (union_subset (r.surface_subset'.trans hkr)
        ((image_mono k.surface_subset').trans hek))
      boundary_eq' := hSb
      collar_outer' := by
        have h := isCollaredAlong_image (S' := S) (A' := (e '' (𝓡∂ 4).interior W.space)ᶜ)
          r.collar_outer' contMDiff_id injective_id (fun x => by
            rw [mfderiv_id]
            exact bijective_id) (fun i => Z.link.contMDiff i) (by rwa [image_id])
          (fun x hx M hM => ?_) ?_ ?_ ?_
        · rwa [image_id] at h
        · rw [image_id]
          obtain ⟨O, hO, hxO, hOM⟩ := mem_nhdsWithin.1 hM
          have hxr : x ∉ range r.embedding := fun h =>
            ((𝓡∂ 4).disjoint_interior_boundary (M := Z.space)).le_bot
              ⟨r.range_subset_interior' h, hx⟩
          exact mem_nhdsWithin.2 ⟨O ∩ (range r.embedding)ᶜ, hO.inter
            (isCompact_range r.contMDiff_embedding'.continuous).isClosed.isOpen_compl, ⟨hxO, hxr⟩,
            fun z hz => hOM ⟨hz.1.1, fun h => hz.1.2 (image_subset_range _ _ h)⟩⟩
        · rw [image_id, hSc]
          exact subset_union_left
        · rw [image_id, image_id, hSc]
          rintro z ⟨hz | ⟨x, hx, rfl⟩, hzr⟩
          exacts [hz, hboth x hx hzr]
        · simp only [tangentMap_id, Prod.map_id, image_id, hSf]
          exact subset_union_left
      collar_inner' := by
        have h := isCollaredAlong_image (S' := S) (A' := (e '' (𝓡∂ 4).interior W.space)ᶜ)
          k.collar_inner' r.contMDiff_embedding' r.injective_embedding'
          (bijective_mfderiv_embedding r.unframe)
          (fun i => k.contMDiff_embedding'.comp (W.link.contMDiff i)) hek
          (fun x hx M hM => ?_) ?_ ?_ ?_
        · rwa [image_image] at h
        · obtain ⟨w, -, rfl⟩ := hx
          exact image_mem_nhdsWithin r (k.range_subset_interior' (mem_range_self w)) hM
            fun x hx ⟨w, hw, he⟩ => hx ⟨w, hw, congrArg r.embedding he⟩
        · rw [hSc]
          exact subset_union_right
        · rw [hSc]
          rintro _ ⟨hz | hz, x, -, rfl⟩
          · obtain ⟨i, t, he⟩ := exists_eq_of_isCollaredAlong r.collar_inner' hz
              (mem_image_of_mem _ (hbd x (r.surface_subset' hz)))
            exact mem_image_of_mem _ (hXk (r.injective_embedding' he ▸ mem_iUnion.2 ⟨i, t, rfl⟩))
          · exact hz
        · rw [hSf]
          exact subset_union_right
      inner := k.inner
      outer := r.outer
      framing := r.framing ∪ tangentMap (𝓡∂ 4) (𝓡∂ 4) r.embedding '' k.framing
      isFraming' := by
        cases framed
        · exact ⟨k.isFraming'.1, r.isFraming'.2.1, by simp⟩
        · refine ⟨k.isFraming'.1, r.isFraming'.2.1, exists_framing_of_isUnion hp hr hSc hSf,
            union_subset ?_ ((subset_union_right.trans r.isFraming'.2.2.2).trans subset_union_left)⟩
          rw [show e = r.embedding ∘ k.embedding from rfl,
            ← image_framing_comp r.contMDiff_embedding' k.contMDiff_embedding']
          exact (image_mono (subset_union_left.trans k.isFraming'.2.2.2)).trans subset_union_right }
  refine ⟨q, ⟨fun w => ?_, hSf.trans (hfra.trans (union_comm _ _)), hr.framing_eq hp⟩, fun _ => rfl,
    hSf, rfl⟩
  show r.embedding _ = _
  rw [hr.1, hp.1]

/-- **Composition is associative up to isotopy.** -/
theorem equivalent_of_isComposite_isComposite {k : BallCobordism W X framed}
    {f : BallCobordism X Y framed} {g : BallCobordism Y Z framed} {p : BallCobordism W Y framed}
    {r : BallCobordism X Z framed} {q s : BallCobordism W Z framed}
    (hp : BallCobordism.IsComposite p k f) (hq : BallCobordism.IsComposite q p g)
    (hr : BallCobordism.IsComposite r f g) (hs : BallCobordism.IsComposite s k r) :
    q.Equivalent s := by
  obtain ⟨k', f', g', p', r', hk, hf, hg, hp', hr'⟩ :=
    exists_isUnion_isUnion hp.framings_eq.2.1 hr.framings_eq.2.1
  obtain ⟨q', h₁, h₂⟩ := exists_isUnion_assoc hp' hr'
  exact Equivalent.trans (equivalent_of_isComposite (equivalent_of_isComposite hk hf hp
    hp'.isComposite) hg hq h₁.isComposite) (Equivalent.symm (equivalent_of_isComposite hk
      (equivalent_of_isComposite hf hg hr hr'.isComposite) hs h₂.isComposite))

end AdditionalLemmas.LinkedBalls

end
