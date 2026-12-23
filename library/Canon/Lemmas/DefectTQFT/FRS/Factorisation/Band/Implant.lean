/-
Diffeomorphisms of a cut sheet supported in the half discs, and decompositions moved by them.
-/
import Canon.Lemmas.DefectTQFT.FRS.Existence.BlowUp
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.Band.Squeeze
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.IntervalPieces
import Canon.Lemmas.DefectTQFT.FRS.Net.Boundary
import Canon.Lemmas.DefectTQFT.FRS.Net.Transport
import Canon.Lemmas.Manifold.ImplantOn

/-!
# Decompositions off the half discs of a cut sheet

A diffeomorphism of the disc which fixes the points below a height on one side acts on a sheet cut
along an interval through a half disc, as the identity elsewhere.  Decompositions are carried by
diffeomorphisms.  With the squeeze towards the poles this gives decompositions of a cut sheet
which have only the boundary in given parts of the two half discs.

## Main definitions

* `DefectTQFT.FRS.IntervalCut.capRegion a b`: the part `-a ≤ side b * z` of a half disc.
* `DefectTQFT.Net.TrivalentNet.map`: the image of a decomposition.

## Main results

* `Manifold.exists_diffeomorph_implant_injOn`: a diffeomorphism fixed off a compact part of the
  domain of an injective local diffeomorphism acts on the target.
* `DefectTQFT.FRS.IntervalCut.exists_capMove`: the action on a cut sheet.
* `DefectTQFT.FRS.IntervalCut.exists_trivalentNet_off`: the decompositions.
* `DefectTQFT.FRS.IntervalCut.exists_marks_off`: the half discs to which they apply.
-/

open Set Function Filter
open scoped Manifold ContDiff Topology

noncomputable section

universe w v u

namespace Manifold

variable {E H E' H' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {M N : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [TopologicalSpace N] [ChartedSpace H' N] [T2Space M]

/-- A diffeomorphism of `N` which is the identity off a compact part of an open set `W` gives one
of `M` through a map which is an injective local diffeomorphism on `W`. -/
theorem exists_diffeomorph_implant_injOn [Nonempty N] {q : N → M} {W C : Set N} (hW : IsOpen W)
    (hq : ∀ z ∈ W, IsLocalDiffeomorphAt J I ∞ q z) (hinj : InjOn q W) (hC : IsCompact C)
    (hCW : C ⊆ W) (Γ : N ≃ₘ^∞⟮J, J⟯ N) (hΓ : ∀ z ∉ C, Γ z = z) :
    ∃ Φ : M ≃ₘ^∞⟮I, I⟯ M, (∀ z ∈ W, Φ (q z) = q (Γ z)) ∧ ∀ x ∉ q '' C, Φ x = x := by
  have hΓ' : ∀ z ∉ C, Γ.symm z = z := fun z hz => by
    conv_lhs => rw [← hΓ z hz]
    exact Γ.symm_apply_apply z
  have hmaps : ∀ G : N ≃ₘ^∞⟮J, J⟯ N, (∀ z ∉ C, G z = z) → MapsTo G W W := fun G hG z hz => by
    by_contra h
    exact h ((G.injective (hG _ fun h' => h (hCW h'))).symm ▸ hz)
  have hCc : IsClosed (q '' C) := (hC.image_of_continuousOn fun z hz =>
    (hq z (hCW hz)).contMDiffAt.continuousAt.continuousWithinAt).isClosed
  have hopen : ∀ z ∈ W, q '' W ∈ 𝓝 (q z) := fun z hz => by
    obtain ⟨Φ, hzΦ, hΦ⟩ := hq z hz
    refine mem_of_superset ((Φ.toOpenPartialHomeomorph.isOpen_image_of_subset_source
      (Φ.open_source.inter hW) inter_subset_left).mem_nhds ⟨z, ⟨hzΦ, hz⟩, (hΦ hzΦ).symm⟩) ?_
    rintro _ ⟨y, ⟨hyΦ, hy⟩, rfl⟩
    exact ⟨y, hy, hΦ hyΦ⟩
  have hsm : ∀ G : N ≃ₘ^∞⟮J, J⟯ N, (∀ z ∉ C, G z = z) →
      ContMDiff I I ∞ (implantOn q W G) := fun G hG x => by
    by_cases hx : x ∈ q '' W
    · obtain ⟨z, hz, rfl⟩ := hx
      have h1 : ContMDiffAt I J ∞ (invFunOn q W) (q z) :=
        (isLocalDiffeomorphAt_invFunOn hW hinj hz (hq z hz)).contMDiffAt
      have hz' : invFunOn q W (q z) = z := hinj.leftInvOn_invFunOn hz
      refine (ContMDiffAt.comp (q z) (g := q) ?_ ((G.contMDiff _).comp (q z) h1)
        ).congr_of_eventuallyEq ?_
      · simp only [comp_apply, hz']
        exact (hq _ (hmaps G hG hz)).contMDiffAt
      · filter_upwards [hopen z hz] with y hy
        rw [implantOn, if_pos hy]
        rfl
    · refine contMDiffAt_id.congr_of_eventuallyEq ?_
      filter_upwards [hCc.isOpen_compl.mem_nhds fun h => hx (image_mono hCW h)] with y hy
      exact implantOn_of_notMem_image hinj hG hy
  have hinv : ∀ G G' : N ≃ₘ^∞⟮J, J⟯ N, (∀ z ∉ C, G z = z) → (∀ z, G' (G z) = z) →
      LeftInverse (implantOn q W G') (implantOn q W G) := fun G G' hG h x => by
    by_cases hx : x ∈ q '' W
    · obtain ⟨z, hz, rfl⟩ := hx
      rw [implantOn_apply hinj G hz, implantOn_apply hinj G' (hmaps G hG hz), h]
    · rw [implantOn_of_notMem G hx, implantOn_of_notMem G' hx]
  exact ⟨⟨⟨implantOn q W Γ, implantOn q W Γ.symm, hinv Γ Γ.symm hΓ Γ.symm_apply_apply,
    hinv Γ.symm Γ hΓ' Γ.apply_symm_apply⟩, hsm Γ hΓ, hsm Γ.symm hΓ'⟩,
    fun z hz => implantOn_apply hinj Γ hz, fun x hx => implantOn_of_notMem_image hinj hΓ hx⟩

end Manifold

namespace DefectTQFT

namespace Net

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  [IsManifold (𝓡∂ 2) ∞ X] {P Q : Set X} {germ : X → Plane}
  {chart : X → OpenPartialHomeomorph X (EuclideanHalfSpace 2)}

/-- The image of a decomposition under a diffeomorphism which fixes the interior marks and
permutes those on the boundary. -/
def TrivalentNet.map (T : TrivalentNet P Q germ chart) (Φ : X ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ X)
    (hP : ∀ p ∈ P, Φ p = p) (hQ : ∀ x ∈ Q, Φ.symm x ∈ Q) :
    TrivalentNet P Q germ (fun x => Φ.symm.toHomeomorph.toOpenPartialHomeomorph ≫ₕ chart x) :=
  have hφ : IsSmoothPart Φ.toHomeomorph.toOpenPartialHomeomorph :=
    ⟨Φ.contMDiff.contMDiffOn, Φ.symm.contMDiff.contMDiffOn⟩
  have hsub : ∀ D : Disc X, D.carrier ⊆ Φ.toHomeomorph.toOpenPartialHomeomorph.source :=
    fun _ => subset_univ _
  have hmem : ∀ (s : Set X) x, Φ x ∈ Φ '' s ↔ x ∈ s := fun s x => Φ.injective.mem_set_image
  have hbd : ∀ x, (𝓡∂ 2).IsBoundaryPoint (Φ x) ↔ (𝓡∂ 2).IsBoundaryPoint x := fun x =>
    (IsLocalDiffeomorphAt.isBoundaryPoint_iff (by simp) (Φ.isLocalDiffeomorph x)).symm
  have hcomp : ∀ (s : Set X) (x : X), x ∈ s →
      Φ '' connectedComponentIn s x = connectedComponentIn (Φ '' s) (Φ x) := fun _ _ hx =>
    Φ.toHomeomorph.image_connectedComponentIn hx
  have hcore : ∀ {D : Disc X} {y : X}, y ∈ (D.map hφ (hsub D)).carrier →
      ∃ x ∈ D.carrier, Φ x = y ∧ (D.map hφ (hsub D)).coord y = D.coord x := fun {D _} hy => by
    rw [D.map_carrier hφ (hsub D)] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    exact ⟨x, hx, rfl, D.map_coord hφ (hsub D) hx⟩
  { carrier := Φ '' T.carrier
    net :=
      { isClosed := Φ.toHomeomorph.isClosedMap _ T.net.isClosed
        boundary_subset := fun y hy => by
          obtain ⟨x, rfl⟩ := Φ.surjective y
          exact mem_image_of_mem Φ (T.net.boundary_subset ((hbd x).1 hy))
        hasStar := by
          rintro _ ⟨x, hx, rfl⟩
          obtain ⟨D, n, θ, hD, h⟩ := T.net.hasStar x hx
          exact ⟨D.map hφ (hsub D), n, θ, congrArg Φ hD,
            h.map hφ (hsub D) fun y _ => hmem _ y⟩ }
    faces := fun y hy => by
      obtain ⟨x, rfl⟩ := Φ.surjective y
      have hx : x ∉ T.carrier := fun h => hy (mem_image_of_mem Φ h)
      obtain ⟨e⟩ := T.faces x hx
      have he := hcomp T.carrierᶜ x hx
      rw [image_compl_eq (show Bijective Φ from Φ.bijective)] at he
      exact ⟨((Homeomorph.setCongr he.symm).trans (Φ.toHomeomorph.image _).symm).trans e⟩
    junctions := Φ '' T.junctions
    junctions_finite := T.junctions_finite.image _
    junctions_subset := image_mono T.junctions_subset
    junctions_interior := by
      rintro _ ⟨x, hx, rfl⟩
      rw [hbd]
      exact T.junctions_interior x hx
    feet := Φ '' T.feet
    feet_finite := T.feet_finite.image _
    feet_boundary := by
      rintro _ ⟨x, hx, rfl⟩
      exact (hbd x).2 (T.feet_boundary hx)
    feet_marks := disjoint_left.2 fun y hy hyQ => by
      obtain ⟨x, hx, rfl⟩ := hy
      have h := hQ _ hyQ
      rw [Φ.symm_apply_apply] at h
      exact disjoint_left.1 T.feet_marks hx h
    trivalent := by
      rw [← image_union]
      rintro _ ⟨x, hx, rfl⟩
      obtain ⟨D, θ, hD, h⟩ := T.trivalent x hx
      exact ⟨D.map hφ (hsub D), θ, congrArg Φ hD, h.map hφ (hsub D) fun y _ => hmem _ y⟩
    straight := by
      rw [← image_union, ← image_sdiff (show Injective Φ from Φ.injective)]
      rintro _ ⟨x, hx, rfl⟩
      obtain ⟨D, t, hD, h⟩ := T.straight x hx
      exact ⟨D.map hφ (hsub D), t, congrArg Φ hD, h.map hφ (hsub D) fun y _ => hmem _ y⟩
    meets := by
      rw [← image_union]
      rintro _ ⟨x, hx, rfl⟩
      rw [← hcomp _ _ hx, ← image_inter (show Injective Φ from Φ.injective)]
      exact (T.meets x hx).image _
    disc := fun p => (T.disc p).map hφ (hsub _)
    angle := T.angle
    rad := T.rad
    rad_pos := T.rad_pos
    rad_lt := T.rad_lt
    disc_chart := fun p => by rw [← T.disc_chart p]; rfl
    disc_centre := fun p => (congrArg Φ (T.disc_centre p)).trans (hP p p.2)
    disc_off := T.disc_off
    disc_apart := fun p p' h => by
      rw [(T.disc p).map_carrier, (T.disc p').map_carrier]
      exact disjoint_image_of_injective Φ.injective (T.disc_apart p p' h)
    germ_eq := T.germ_eq
    circle_subset := fun p y hy => by
      obtain ⟨x, hx, rfl, e⟩ := hcore hy
      rw [e]
      exact fun h => mem_image_of_mem Φ (T.circle_subset p x hx h)
    around := fun p y hy => by
      obtain ⟨x, hx, rfl, e⟩ := hcore hy
      rw [e]
      exact fun h => T.around p x hx ((hmem _ x).1 h)
    junctions_around := fun p y hy => by
      obtain ⟨x, hx, rfl, e⟩ := hcore hy
      rw [e]
      exact fun h => T.junctions_around p x hx ((hmem _ x).1 h) }

omit [IsManifold (𝓡∂ 2) ∞ X] in
/-- Near a mark on the boundary a decomposition has only the boundary. -/
theorem TrivalentNet.eventually_boundary [T2Space X] (T : TrivalentNet P Q germ chart) {x : X}
    (hxQ : x ∈ Q) (hx : (𝓡∂ 2).IsBoundaryPoint x) :
    ∀ᶠ y in 𝓝 x, (y ∈ T.carrier → y ∈ (𝓡∂ 2).boundary X) ∧ y ∉ T.junctions ∪ T.feet := by
  have hxv : x ∉ T.junctions ∪ T.feet := fun h =>
    h.elim (fun h => T.junctions_interior x h hx) fun h => disjoint_left.1 T.feet_marks h hxQ
  obtain ⟨W, t, hWx, hW⟩ := T.straight x ⟨T.net.boundary_subset hx, hxv⟩
  have h0 : W.centre 0 = 0 := by
    rw [← W.isBoundaryPoint_centrePt_iff, hWx]
    exact hx
  have heq := hW.inter_eq_of_subset T.net.boundary_subset (exists_star_boundary W h0)
  filter_upwards [W.isOpen_openPart.mem_nhds (hWx ▸ W.centrePt_mem_openPart),
    (T.junctions_finite.union T.feet_finite).isClosed.isOpen_compl.mem_nhds hxv] with y hy hy'
  exact ⟨fun h => (heq.subset ⟨h, W.openPart_subset_carrier hy⟩).1, hy'⟩

end Net

namespace FRS

open FlatDisc CategoryTheory MonoidalCategory MonObj

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  {A : C} [MonObj A] {X : WorldSheet k A} {f : ℝ × ℝ → X.carrier} {ε : ℝ} {M N : Mod C A}
  {U U' : C} {ψ : boundaryFields k M N U} {ψ' : boundaryFields k N M U'}

namespace IntervalCut

variable (Y : IntervalCut X f ε M N U U' ψ ψ')

/-- The part `-a ≤ side b * z` of a half disc. -/
def capRegion (a : ℝ) (b : Bool) : Set Y.sheet.carrier :=
  Y.cap b '' {p ∈ unitDisc | -a ≤ side b * p.2}

variable {a : ℝ}

theorem flatCoord_mem_discCap (haε : a < ε) (b : Bool) {x : Carrier}
    (hx : -a ≤ side b * (flatCoord x).2) : flatCoord x ∈ discCap ε b :=
  ⟨flatCoord_mem x, by linarith⟩

theorem capRegion_eq_image (b : Bool) : Y.capRegion a b =
    (Y.cap b ∘ flatCoord) '' {x | -a ≤ side b * (flatCoord x).2} := by
  ext y
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨flatPt p, by rw [mem_ofPred_eq, flatCoord_flatPt hp.1]; exact hp.2,
      congrArg (Y.cap b) (flatCoord_flatPt hp.1)⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨_, ⟨flatCoord_mem x, hx⟩, rfl⟩

theorem isClosed_capRegion (haε : a < ε) (b : Bool) : IsClosed (Y.capRegion a b) := by
  rw [capRegion_eq_image]
  refine (IsCompact.image_of_continuousOn ?_ ((Y.contMDiffOn_cap b).continuousOn.mono
    fun x hx => flatCoord_mem_discCap haε b hx)).isClosed
  exact (isClosed_le continuous_const (continuous_const.mul
    (continuous_snd.comp contMDiff_flatCoord.continuous))).isCompact

/-- A diffeomorphism of the disc for each half disc, fixed below a height, acts on the cut
sheet. -/
theorem exists_capMove (haε : a < ε) (F : Bool → Carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ Carrier)
    (hF : ∀ b x, side b * (flatCoord x).2 ≤ -a → F b x = x) :
    ∃ Φ : Y.sheet.carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ Y.sheet.carrier,
      (∀ b x, flatCoord x ∈ discCap ε b →
        Φ (Y.cap b (flatCoord x)) = Y.cap b (flatCoord (F b x))) ∧
      ∀ y, (∀ b, y ∉ Y.capRegion a b) → Φ y = y := by
  set W : Bool → Set Carrier := fun b => flatCoord ⁻¹' discCap ε b with hWdef
  have hW : ∀ b, IsOpen (W b) := fun b => isOpen_iff_eventually.2 fun x hx => by
    have h := eventually_mem_discCap b hx
    rwa [flatPt_flatCoord] at h
  have hq : ∀ b, ∀ x ∈ W b,
      IsLocalDiffeomorphAt (𝓡∂ 2) (𝓡∂ 2) ∞ (Y.cap b ∘ flatCoord) x := fun b x hx => by
    have h := Y.isLocalDiffeomorphAt_cap b hx
    rwa [flatPt_flatCoord] at h
  have hinj : ∀ b, InjOn (Y.cap b ∘ flatCoord) (W b) := fun b x hx y hy h =>
    flatCoord_injective (Y.cap_injective b b _ _ hx hy h).2
  choose Φ hΦ hfix using fun b => Manifold.exists_diffeomorph_implant_injOn (hW b) (hq b) (hinj b)
    (C := {x | -a ≤ side b * (flatCoord x).2})
    (isClosed_le continuous_const (continuous_const.mul
      (continuous_snd.comp contMDiff_flatCoord.continuous))).isCompact
    (fun x hx => flatCoord_mem_discCap haε b hx) (F b) fun x hx => hF b x (le_of_not_ge hx)
  have hne : ∀ {b c : Bool} {x}, x ∈ W b → b ≠ c → Φ c (Y.cap b (flatCoord x)) =
      Y.cap b (flatCoord x) := fun {b c x} hx hbc => hfix c _ (by
    rintro ⟨z, hz, e⟩
    exact hbc (Y.cap_injective c b _ _ (flatCoord_mem_discCap haε c hz) hx e).1.symm)
  refine ⟨(Φ true).trans (Φ false), fun b x hx => ?_, fun y hy => ?_⟩
  · have hx' : F b x ∈ W b := by
      by_contra h
      have h' : F b (F b x) = F b x := hF b _ (le_of_not_gt fun hlt =>
        h (flatCoord_mem_discCap haε b hlt.le))
      exact h (((F b).injective h').symm ▸ hx)
    cases b
    · show Φ false (Φ true (Y.cap false (flatCoord x))) = _
      rw [hne (show x ∈ W false from hx) Bool.false_ne_true]
      exact hΦ false x hx
    · show Φ false (Φ true (Y.cap true (flatCoord x))) = _
      rw [show Φ true (Y.cap true (flatCoord x)) = Y.cap true (flatCoord (F true x)) from
        hΦ true x hx]
      exact hne hx' Bool.true_eq_false.mp
  · have h : ∀ b, Φ b y = y := fun b =>
      hfix b y fun hy' => hy b ((Y.capRegion_eq_image b).symm ▸ hy')
    show Φ false (Φ true y) = y
    rw [h, h]

/-- The old insertions lie off small parts of the half discs. -/
theorem exists_marks_off (hf : IsIntervalCollar X f ε M N) :
    ∃ a > (0 : ℝ), a < 1 ∧ a < ε ∧ (∀ p b, Y.sheet.bulkPt p ∉ Y.capRegion a b) ∧
      ∀ p b, Y.sheet.bdryPt (Y.bdryEquiv (Sum.inl p)) ∉ Y.capRegion a b := by
  have key : ∀ x ∉ f '' chord, ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ b, Y.rest x ∉ Y.capRegion a b := by
    intro x hx
    set K : Set (ℝ × ℝ) := {p ∈ unitDisc | |p.2| ≤ ε / 2} with hKdef
    have hKsub : K ⊆ discStrip ε := fun p hp => ⟨hp.1, hp.2.trans_lt (by linarith [hf.width.1])⟩
    have hKc : IsCompact K := Metric.isCompact_of_isClosed_isBounded
      ((isClosed_le (f := fun p : ℝ × ℝ => p.1 ^ 2 + p.2 ^ 2) (by fun_prop) continuous_const).inter
        (isClosed_le (continuous_abs.comp continuous_snd) continuous_const))
      ((Metric.isBounded_closedBall (x := (0 : ℝ × ℝ)) (r := 1)).subset fun p hp => by
        have h1 : p.1 ^ 2 + p.2 ^ 2 ≤ 1 := hp.1
        simp only [mem_closedBall_zero_iff, Prod.norm_def, Real.norm_eq_abs, sup_le_iff]
        refine ⟨?_, ?_⟩ <;> rw [← sq_le_one_iff_abs_le_one] <;> nlinarith)
    have hT : IsCompact (K ∩ f ⁻¹' {x}) := hKc.of_isClosed_subset
      ((hf.contMDiffOn.continuousOn.mono hKsub).preimage_isClosed_of_isClosed hKc.isClosed
        isClosed_singleton) inter_subset_left
    obtain ⟨m, hm, hmT⟩ : ∃ m > (0 : ℝ), ∀ p ∈ K ∩ f ⁻¹' {x}, m ≤ |p.2| := by
      rcases (K ∩ f ⁻¹' {x}).eq_empty_or_nonempty with h | h
      · exact ⟨1, one_pos, fun p hp => absurd hp (h.symm ▸ notMem_empty p)⟩
      obtain ⟨q, hq, hmin⟩ := hT.exists_isMinOn h (f := fun p : ℝ × ℝ => |p.2|)
        (continuous_abs.comp continuous_snd).continuousOn
      exact ⟨|q.2|, abs_pos.2 fun h0 => hx ⟨q, ⟨hq.1.1, h0⟩, hq.2⟩, hmin⟩
    filter_upwards [Ioo_mem_nhdsGT (lt_min (half_pos hf.width.1) hm)] with a ha b
    rintro ⟨p, ⟨hp, hpa⟩, e⟩
    have ha' := lt_min_iff.1 ha.2
    obtain ⟨h1, h2⟩ := (Y.overlap x hx b p ⟨hp, by linarith [hf.width.1]⟩).1 e.symm
    have habs : |p.2| = -(side b * p.2) := by
      rw [← abs_of_neg h1, abs_mul]
      cases b <;> simp [side]
    have hpK : p ∈ K ∩ f ⁻¹' {x} := ⟨⟨hp, by linarith⟩, h2.symm⟩
    linarith [hmT p hpK]
  obtain ⟨a, ha, hb, hbd⟩ := (eventually_and.2 ⟨eventually_mem_set.2 (Ioo_mem_nhdsGT
      (lt_min one_pos hf.width.1)), eventually_and.2
    ⟨eventually_all.2 fun p : X.Bulk => key _ (hf.bulk_notMem p),
      eventually_all.2 fun p : X.Bdry => key _ (hf.bdry_notMem p)⟩⟩).exists
  refine ⟨a, ha.1, (lt_min_iff.1 ha.2).1, (lt_min_iff.1 ha.2).2, fun p b => ?_, fun p b => ?_⟩
  · obtain ⟨q, rfl⟩ := Y.bulkEquiv.surjective p
    rw [(Y.bulk_old q).1]
    exact hb q b
  · rw [(Y.bdry_old p).1]
    exact hbd p b

/-- **Decompositions off the half discs.**  A cut sheet has a decomposition, ready for layouts,
with only the boundary in the parts `-c ≤ side b * z` of its half discs. -/
theorem exists_trivalentNet_off {c : ℝ} (hc : 0 < c) (hca : 2 * c < a) (ha : a < 1) (haε : a < ε)
    (hbulk : ∀ p b, Y.sheet.bulkPt p ∉ Y.capRegion a b)
    (hbdry : ∀ p b, Y.sheet.bdryPt (Y.bdryEquiv (Sum.inl p)) ∉ Y.capRegion a b) :
    ∃ (germ : Y.sheet.carrier → EuclideanSpace ℝ (Fin 2))
      (chart : Y.sheet.carrier → OpenPartialHomeomorph Y.sheet.carrier (EuclideanHalfSpace 2))
      (T : Net.TrivalentNet (range Y.sheet.bulkPt) (range Y.sheet.bdryPt) germ chart),
      (∀ p, (chart (Y.sheet.bulkPt p)).extend (𝓡∂ 2) =ᶠ[𝓝 (Y.sheet.bulkPt p)]
        (chartAt (EuclideanHalfSpace 2) (Y.sheet.bulkPt p)).extend (𝓡∂ 2)) ∧
      (∀ p, germ (Y.sheet.bulkPt p) = (Y.sheet.bulkVec p : EuclideanSpace ℝ (Fin 2))) ∧
      ∀ b, T.carrier ∩ Y.capRegion c b ⊆ (𝓡∂ 2).boundary Y.sheet.carrier ∧
        Disjoint (Y.capRegion c b) (T.junctions ∪ T.feet) ∧
        ∀ p, Disjoint (T.disc p).carrier (Y.capRegion c b) := by
  classical
  let gv : Y.sheet.Bulk → EuclideanSpace ℝ (Fin 2) := fun p => Y.sheet.bulkVec p
  set germ : Y.sheet.carrier → EuclideanSpace ℝ (Fin 2) := extend Y.sheet.bulkPt gv 0 with hgerm
  have hgp : ∀ p, germ (Y.sheet.bulkPt p) = (Y.sheet.bulkVec p : EuclideanSpace ℝ (Fin 2)) :=
    fun p => by rw [hgerm, Y.sheet.bulkPt_injective.extend_apply]
  obtain ⟨T⟩ := Net.exists_trivalentNet (P := range Y.sheet.bulkPt) (Q := range Y.sheet.bdryPt)
    (germ := germ) (finite_range _) (finite_range _) (by
      rintro _ ⟨p, rfl⟩ hb
      exact disjoint_left.1 (𝓡∂ 2).disjoint_interior_boundary (Y.sheet.bulkPt_interior p) hb)
    (range_subset_iff.2 Y.sheet.bdryPt_boundary) (by
      rintro _ ⟨p, rfl⟩
      rw [hgp]
      exact Y.sheet.bulkVec_ne_zero p)
    (chart := chartAt (EuclideanHalfSpace 2))
    fun p _ => ⟨IsManifold.chart_mem_maximalAtlas p, mem_chart_source _ p⟩
  have hpole : ∀ b, ((0 : ℝ), side b) ∈ discCap ε b := fun b => by
    cases b <;> refine ⟨by simp [unitDisc, side], ?_⟩ <;> simp [side] <;> linarith
  have hpq : ∀ b, Y.cap b (0, side b) ∈ range Y.sheet.bdryPt := fun b =>
    ⟨_, (Y.bdry_new b).1⟩
  -- where the squeeze has to take the half discs
  set Sf : Set Y.sheet.carrier :=
    {y | (y ∈ T.carrier → y ∈ (𝓡∂ 2).boundary _) ∧ y ∉ T.junctions ∪ T.feet ∧
      ∀ p, y ∉ (T.disc p).carrier}
  have hnear : ∀ b, ∀ᶠ x in 𝓝 (flatPt (0, side b)), Y.cap b (flatCoord x) ∈ Sf := fun b => by
    have hbd : (𝓡∂ 2).IsBoundaryPoint (Y.cap b (0, side b)) :=
      ((Y.cap_positive b _ (hpole b)).1).2 (by cases b <;> simp [side])
    have hdisc : ∀ᶠ y in 𝓝 (Y.cap b (0, side b)), ∀ p, y ∉ (T.disc p).carrier := by
      have : Finite ↥(range Y.sheet.bulkPt) := (finite_range _).to_subtype
      exact eventually_all.2 fun p => (T.disc p).isClosed_carrier.isOpen_compl.mem_nhds
        fun h => (T.disc p).not_isBoundaryPoint (T.disc_off p) h hbd
    have hct : Tendsto (Y.cap b ∘ flatCoord) (𝓝 (flatPt (0, side b)))
        (𝓝 (Y.cap b (0, side b))) := by
      have h := (Y.isLocalDiffeomorphAt_cap b (hpole b)).contMDiffAt.continuousAt
      rwa [ContinuousAt, comp_apply, flatCoord_flatPt (hpole b).1] at h
    filter_upwards [hct.eventually (T.eventually_boundary (hpq b) hbd), hct.eventually hdisc]
      with x h1 h2
    exact ⟨h1.1, h1.2, h2⟩
  have hball : ∀ b, ∃ r > (0 : ℝ), ∀ x : Carrier,
      (flatCoord x).1 ^ 2 + ((flatCoord x).2 - side b) ^ 2 < r →
        Y.cap b (flatCoord x) ∈ Sf := fun b => by
    have hct := contMDiffOn_flatPt.continuousOn _ (hpole b).1
    obtain ⟨r, hr, hrS⟩ := Metric.mem_nhdsWithin_iff.1 (hct (hnear b))
    refine ⟨r ^ 2, pow_pos hr 2, fun x hx => ?_⟩
    have h : flatPt (flatCoord x) ∈ {z | Y.cap b (flatCoord z) ∈ Sf} :=
      hrS ⟨by
        rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, sub_zero,
          ← abs_of_pos hr, ← sq_lt_sq, ← sq_lt_sq]
        constructor <;> nlinarith [sq_nonneg (flatCoord x).1, sq_nonneg ((flatCoord x).2 - side b)],
        flatCoord_mem x⟩
    rwa [mem_ofPred_eq, flatPt_flatCoord] at h
  choose r hr hrS using hball
  choose F hFfix hFpole hFnear using fun b =>
    FlatDisc.exists_squeeze b (w₀ := -a) (w₁ := -c) (by linarith) (by linarith) (by linarith) (hr b)
  obtain ⟨Φ, hΦcap, hΦfix⟩ := Y.exists_capMove haε F hFfix
  have hΦbulk : ∀ p, Φ (Y.sheet.bulkPt p) = Y.sheet.bulkPt p := fun p => hΦfix _ (hbulk p)
  have hΦpole : ∀ b, Φ (Y.cap b (0, side b)) = Y.cap b (0, side b) := fun b => by
    have h := hΦcap b (flatPt (0, side b)) (by rw [flatCoord_flatPt (hpole b).1]; exact hpole b)
    rwa [hFpole, flatCoord_flatPt (hpole b).1] at h
  have hΦQ : ∀ x ∈ range Y.sheet.bdryPt, Φ.symm x ∈ range Y.sheet.bdryPt := by
    rintro _ ⟨q, rfl⟩
    obtain ⟨q | b, rfl⟩ := Y.bdryEquiv.surjective q
    · have h : Φ.symm (Y.sheet.bdryPt (Y.bdryEquiv (Sum.inl q))) =
          Y.sheet.bdryPt (Y.bdryEquiv (Sum.inl q)) := by
        conv_lhs => rw [← hΦfix _ (hbdry q)]
        exact Φ.symm_apply_apply _
      rw [h]
      exact mem_range_self _
    · rw [(Y.bdry_new b).1]
      rw [show Φ.symm (Y.cap b (0, side b)) = Y.cap b (0, side b) by
        conv_lhs => rw [← hΦpole b]
        exact Φ.symm_apply_apply _]
      exact hpq b
  refine ⟨germ, _, T.map Φ (by rintro _ ⟨p, rfl⟩; exact hΦbulk p) hΦQ, fun p => ?_, hgp,
    fun b => ?_⟩
  · have hev : ∀ᶠ y in 𝓝 (Y.sheet.bulkPt p), ∀ b, y ∉ Y.capRegion a b :=
      eventually_all.2 fun b => (Y.isClosed_capRegion haε b).isOpen_compl.mem_nhds (hbulk p b)
    filter_upwards [hev] with y hy
    have h : Φ.symm y = y := by
      conv_lhs => rw [← hΦfix y hy]
      exact Φ.symm_apply_apply y
    show (𝓡∂ 2) (chartAt (EuclideanHalfSpace 2) (Y.sheet.bulkPt p) (Φ.symm y)) = _
    rw [h]
    rfl
  have hkey : ∀ x, Φ x ∈ Y.capRegion c b → x ∈ Sf := fun x hx => by
    obtain ⟨p, hp, e⟩ := hx
    set z : Carrier := (F b).symm (flatPt p)
    have hz : flatCoord z ∈ discCap ε b := by
      by_contra h
      have h' : F b z = z := hFfix b z (le_of_not_gt fun hlt =>
        h (flatCoord_mem_discCap haε b hlt.le))
      rw [(F b).apply_symm_apply] at h'
      exact h (by rw [← h', flatCoord_flatPt hp.1]; exact ⟨hp.1, by linarith [hp.2]⟩)
    have hx' : x = Y.cap b (flatCoord z) := Φ.injective (show Φ x = Φ (Y.cap b (flatCoord z)) by
      rw [hΦcap b z hz, (F b).apply_symm_apply, flatCoord_flatPt hp.1, e])
    exact hx' ▸ hrS b z (hFnear b (flatPt p) (by rw [flatCoord_flatPt hp.1]; exact hp.2))
  refine ⟨?_, disjoint_right.2 ?_, fun p => disjoint_left.2 ?_⟩
  · rintro _ ⟨⟨x, hxT, rfl⟩, hx⟩
    exact (IsLocalDiffeomorphAt.isBoundaryPoint_iff (by simp) (Φ.isLocalDiffeomorph x)).1
      ((hkey x hx).1 hxT)
  · show ∀ y ∈ Φ '' T.junctions ∪ Φ '' T.feet, y ∉ Y.capRegion c b
    rw [← image_union]
    rintro _ ⟨x, hx, rfl⟩ h
    exact (hkey x h).2.1 hx
  · intro y hy h
    have hy' : y ∈ Φ '' (T.disc p).carrier :=
      ((T.disc p).map_carrier (φ := Φ.toHomeomorph.toOpenPartialHomeomorph)
        ⟨Φ.contMDiff.contMDiffOn, Φ.symm.contMDiff.contMDiffOn⟩ (subset_univ _)).subset hy
    obtain ⟨x, hx, rfl⟩ := hy'
    exact (hkey x h).2.2 p hx

end IntervalCut

end FRS

end DefectTQFT

end
