import Canon.GarsideBaxter.DecoratedSurface
import Canon.GarsideBaxter.GroupImage
import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.WeylGroup
import Canon.Lemmas.GarsideBaxter.GroupImage.Congruence
import Canon.Lemmas.GarsideBaxter.GroupImage.Eigenlines
import Canon.Lemmas.GarsideBaxter.GroupImage.Isotopy
import Canon.Lemmas.GarsideBaxter.GroupImage.PlaneSystems

/-!
# Tests of the group action on framed local systems

On the plane with the punctures `1, i, -1, -i` each factor of the group is seen separately, and
so is the order in which the three act; on special points the Weyl group does nothing.  The other
orders give the same maps with the Weyl element carried along.  Elements compose by the law of
the product, the Weyl elements where the monodromy about the punctures is regular.  On the punctured plane with a monodromy of different eigenvalues in any frame the
images are the orderings of the eigenlines, one for each element of the Weyl group.
-/

noncomputable section

namespace GarsideBaxter.GroupImageSanity

open Filter Topology FockGoncharov PlaneSystems CategoryTheory
open scoped Classical MatrixGroups

universe u v

variable {K : Type v} [Field K] {m : ℕ} {M : Type u} [TopologicalSpace M] {P : Finset M}

/-- The standard flag everywhere. -/
def base : ℂ → Flag ℚ m := fun _ => permFlag 1

/-- The opposite flag everywhere. -/
def top : ℂ → Flag ℚ 2 := fun _ => permFlag Fin.revPerm

/-- The opposite flag at `a`, the standard one elsewhere. -/
def spot (a : ℂ) : ℂ → Flag ℚ 2 := fun z => if z = a then permFlag Fin.revPerm else permFlag 1

/-- The longest element at the puncture `i`, the identity elsewhere. -/
def longestAtI : quad → Equiv.Perm (Fin 2) := fun p => if (p : ℂ) = Complex.I then Fin.revPerm else 1

theorem flags_ne : (permFlag 1 : Flag ℚ 2) ≠ permFlag Fin.revPerm := fun h =>
  absurd (permFlag_injective h) (by decide)

theorem turn_symm_eq_one (z : ℂ) : turn.symm z = 1 ↔ z = Complex.I := by
  rw [← turn.symm_apply_apply 1, turn.symm.injective.eq_iff]
  simp [turn]

/-! ### The identity -/

/-- Every system has an image under the identity. -/
theorem identity_exists (L : FramedLocalSystem K m P) :
    ∃ L', IsGroupImage (Homeomorph.refl M) (fun _ => Iff.rfl) 1 false L L' :=
  ⟨_, _, ⟨rfl, fun _ => Eventually.of_forall fun _ =>
    ⟨fun _ => rfl, fun _ => hasRelativePosition_self _⟩⟩, rfl⟩

/-- The identity fixes every class. -/
theorem identity_isIsomorphic {L L' : FramedLocalSystem K m P}
    (h : IsGroupImage (Homeomorph.refl M) (fun _ => Iff.rfl) 1 false L L') : L.IsIsomorphic L' := by
  obtain ⟨L₁, ⟨hT, hF⟩, rfl : L' = L₁⟩ := h
  refine ⟨fun _ => 1, fun x y γ => ?_, fun p => (hF p).mono fun z hz => ?_⟩
  · rw [one_mul, inv_one, mul_one, hT]
    exact congrArg (transport L.localSystem) (Path.ext rfl)
  · rw [one_smul]
    by_cases hp : (p : M) ∈ TopManifold.boundary 2 M
    · exact hz.1 hp
    · exact eq_of_position_one (hz.2 hp)

/-- Where all marked points are special the Weyl groups act trivially. -/
theorem special_fixed (hP : ∀ p : P, (p : M) ∈ TopManifold.boundary 2 M)
    (w : P → Equiv.Perm (Fin m)) {L L' : FramedLocalSystem K m P}
    (h : IsGroupImage (Homeomorph.refl M) (fun _ => Iff.rfl) w false L L') :
    L.IsIsomorphic L' := by
  obtain ⟨L₁, ⟨hT, hF⟩, rfl : L' = L₁⟩ := h
  refine ⟨fun _ => 1, fun x y γ => ?_, fun p => (hF p).mono fun z hz => ?_⟩
  · rw [one_mul, inv_one, mul_one, hT]
    exact congrArg (transport L.localSystem) (Path.ext rfl)
  · rw [one_smul]
    exact hz.1 (hP p)

/-! ### The three factors -/

/-- A trivialisation that differs from the standard one at `2i` alone. -/
def bump (z : ↥((quad : Set ℂ)ᶜ)) : PGL(2, ℚ) :=
  if (z : ℂ) = 2 * Complex.I then Matrix.ProjGenLinGroup.mk (permGL Fin.revPerm) else 1

/-- The system with this trivialisation. -/
def bumped : FramedLocalSystem ℚ 2 quad := gaugeSystem bump fun _ => permFlag 1

/-- The homeomorphism transports the local system, not the flags alone. -/
theorem image_transport {L' : FramedLocalSystem ℚ 2 quad}
    (h : IsGroupImage turn turn_mem 1 false bumped L') {x y : ↥((quad : Set ℂ)ᶜ)} (γ : Path x y)
    (hx : (x : ℂ) = 2 * Complex.I) (hy : (y : ℂ) = 2) :
    transport L'.localSystem γ = 1 := by
  obtain ⟨L₁, ⟨hT, -⟩, rfl : L' = L₁⟩ := h
  rw [hT]
  show bump _ * (bump _)⁻¹ = 1
  rw [bump, bump, if_neg, if_neg, inv_one, mul_one]
  all_goals
    simp only [FundamentalGroupoid.map, FramedLocalSystem.restrictHomeomorph]
    simp [turn, hx, hy, Complex.ext_iff]
  norm_num



/-- The quarter turn carries the flag at `1` to `i`. -/
theorem turn_image :
    IsGroupImage turn turn_mem 1 false (plane (spot 1)) (plane (spot Complex.I)) :=
  ⟨_, isWeylImage_turn_iff.2 fun p => by
    have : spot 1 (turn.symm p) = spot Complex.I p := if_congr (turn_symm_eq_one _) rfl rfl
    rw [this]
    exact hasRelativePosition_self _, rfl⟩

/-- It does not carry it the other way round, and it does not leave it. -/
theorem turn_only_forward :
    ¬ IsGroupImage turn turn_mem 1 false (plane (spot 1)) (plane (spot (-Complex.I))) ∧
      ¬ IsGroupImage turn turn_mem 1 false (plane (spot 1)) (plane (spot 1)) := by
  constructor <;>
  · rintro ⟨L₁, hw, rfl⟩
    have := isWeylImage_turn_iff.1 hw ⟨Complex.I, by simp [quad]⟩
    have h1 : spot 1 (turn.symm Complex.I) = permFlag Fin.revPerm :=
      if_pos ((turn_symm_eq_one _).2 rfl)
    simp only [h1] at this
    rw [spot, if_neg (by norm_num [Complex.ext_iff])] at this
    exact flags_ne (eq_of_position_one this)

/-- A Weyl element at a puncture is not the identity. -/
theorem weyl_matters :
    ¬ IsGroupImage (Homeomorph.refl ℂ) (fun _ => Iff.rfl) longestAtI false
      (plane (base (m := 2))) (plane base) := by
  rintro ⟨L₁, hw, rfl⟩
  have := isWeylImage_refl_iff.1 hw ⟨Complex.I, by simp [quad]⟩
  simp only [longestAtI, base, if_true] at this
  exact absurd (eq_one_of_position_self this) (by decide)

/-- The homeomorphism acts first: the element at `i` moves the flag that came from `1`. -/
theorem weyl_after_turn :
    IsGroupImage turn turn_mem longestAtI false (plane (spot 1)) (plane base) :=
  ⟨_, isWeylImage_turn_iff.2 fun p => by
    by_cases hp : (p : ℂ) = Complex.I
    · simp only [longestAtI, spot, base, if_pos hp, if_pos ((turn_symm_eq_one _).2 hp)]
      exact position_permFlag _ _ |> fun h => by
        rwa [show Fin.revPerm * Fin.revPerm = (1 : Equiv.Perm (Fin 2)) by decide] at h
    · simp only [longestAtI, spot, base, if_neg hp, if_neg ((turn_symm_eq_one _).not.2 hp)]
      exact hasRelativePosition_self _, rfl⟩

/-- The involution alone turns standard flags into opposite ones. -/
theorem dual_only :
    IsGroupImage (Homeomorph.refl ℂ) (fun _ => Iff.rfl) 1 true (plane base) (plane top) ∧
      ¬ IsGroupImage (Homeomorph.refl ℂ) (fun _ => Iff.rfl) 1 true
        (plane (base (m := 2))) (plane base) := by
  refine ⟨⟨plane base, isWeylImage_refl_iff.2 fun _ => hasRelativePosition_self _,
    isDualSystem_plane_iff.2 fun _ => ?_⟩, ?_⟩
  · simpa [base, top] using isDualFlag_permFlag (K := ℚ) (1 : Equiv.Perm (Fin 2))
  · rintro ⟨L₁, hw, hd : IsDualSystem L₁ _⟩
    have h1 : (1 : ℂ) ∈ quad := by simp [quad]
    have := neBot ⟨1, h1⟩
    obtain ⟨z, hz, hz'⟩ := ((hd.2 ⟨1, h1⟩).and
      (eventually_position (Φ := base) hw ⟨1, h1⟩)).exists
    rw [show L₁.flag ⟨1, h1⟩ z = permFlag 1 from eq_of_position_one hz'] at hz
    exact flags_ne (hz.unique (by simpa using isDualFlag_permFlag (K := ℚ) (1 : Equiv.Perm (Fin 2))))

/-- The involution acts on the local system as well as on the flags: parallel transports become
the contragredient ones. -/
theorem dual_transport {w : P → Equiv.Perm (Fin m)} {L L' : FramedLocalSystem K m P}
    (h : IsGroupImage (Homeomorph.refl M) (fun _ => Iff.rfl) w true L L')
    {x y : ↥((P : Set M)ᶜ)} (γ : Path x y) :
    transport L'.localSystem γ = contragredient (transport L.localSystem γ) := by
  obtain ⟨L₁, hw, hd : IsDualSystem L₁ L'⟩ := h
  rw [hd.1 x y γ, hw.1]
  exact congrArg (fun δ => contragredient (transport L.localSystem δ)) (Path.ext rfl)

/-- For `m = 2` dualising does not move a class. -/
theorem dual_two_isomorphic : (plane (base (m := 2))).IsIsomorphic (plane top) :=
  ⟨fun _ => Matrix.ProjGenLinGroup.mk (permGL Fin.revPerm), fun _ _ _ => by
    rw [show transport (plane top).localSystem _ = 1 from rfl,
      show transport (plane base).localSystem _ = 1 from rfl, mul_one, mul_inv_cancel],
    fun _ => Eventually.of_forall fun _ => by
      show permFlag Fin.revPerm = (QuotientGroup.mk (permGL Fin.revPerm * permGL 1) : Flag ℚ 2)
      rw [permGL_mul, mul_one]
      rfl⟩

/-- The involution acts last: a cycle at `1` followed by dualising, for `m = 3`. -/
theorem cycle_then_dual :
    IsGroupImage (Homeomorph.refl ℂ) (fun _ => Iff.rfl)
      (fun p => if (p : ℂ) = 1 then finRotate 3 else 1) true (plane base)
      (plane fun z =>
        if z = 1 then permFlag (finRotate 3 * Fin.revPerm) else permFlag Fin.revPerm) := by
  refine ⟨plane fun z => if z = 1 then permFlag (finRotate 3) else permFlag 1,
    isWeylImage_refl_iff.2 fun p => ?_, isDualSystem_plane_iff.2 fun p => ?_⟩
  · split_ifs
    · simpa [base] using position_permFlag (K := ℚ) (1 : Equiv.Perm (Fin 3)) (finRotate 3)
    · exact hasRelativePosition_self _
  · split_ifs
    · exact isDualFlag_permFlag _
    · simpa using isDualFlag_permFlag (K := ℚ) (1 : Equiv.Perm (Fin 3))

/-! ### The relations between the factors -/

/-- Near `p` the preimages under a homeomorphism are near `h⁻¹ p`. -/
theorem tendsto_restrict_symm (h : M ≃ₜ M) (hh : ∀ x, h x ∈ P ↔ x ∈ P) (p : M) :
    Tendsto (FramedLocalSystem.restrictHomeomorph h hh).symm
      (comap Subtype.val (𝓝 p)) (comap Subtype.val (𝓝 (h.symm p))) :=
  tendsto_comap_iff.2 ((h.symm.continuous.tendsto p).comp tendsto_comap)

/-- A mapping class permutes the punctures: `h` after the Weyl element `w ∘ h` is `w` after `h`. -/
theorem weyl_commutes (h : M ≃ₜ M) (hh : ∀ x, h x ∈ P ↔ x ∈ P)
    (w : P → Equiv.Perm (Fin m)) {L L₀ : FramedLocalSystem K m P}
    (h0 : IsWeylImage (fun p => w ⟨h p, (hh p).2 p.2⟩) L L₀) :
    IsGroupImage h hh w false L (L₀.pushforward h hh) := by
  refine ⟨_, ⟨congrArg (FundamentalGroupoid.map _ ⋙ ·) h0.1, fun p => ?_⟩, rfl⟩
  have hb := TopManifold.mem_boundary_iff_of_isOpenEmbedding (n := 2) h.symm.isOpenEmbedding (p : M)
  refine ((tendsto_restrict_symm h hh p).eventually
    (h0.2 ⟨h.symm p, (hh _).1 (by simp)⟩)).mono fun z hz => ⟨fun hp => hz.1 (hb.2 hp), fun hp => ?_⟩
  have := hz.2 (mt hb.1 hp)
  simp only [] at this
  rwa [show (⟨h (h.symm p), _⟩ : P) = p from Subtype.ext (h.apply_symm_apply _)] at this

/-- The involution commutes with the mapping classes. -/
theorem dual_commutes (h : M ≃ₜ M) (hh : ∀ x, h x ∈ P ↔ x ∈ P)
    {L L₀ : FramedLocalSystem K m P} (h0 : IsDualSystem L L₀) :
    IsGroupImage h hh 1 true L (L₀.pushforward h hh) :=
  ⟨_, ⟨rfl, fun _ => Eventually.of_forall fun _ =>
    ⟨fun _ => rfl, fun _ => hasRelativePosition_self _⟩⟩,
    fun _ _ γ => h0.1 _ _ (γ.map (FramedLocalSystem.restrictHomeomorph h hh).symm.continuous),
    fun p => (tendsto_restrict_symm h hh p).eventually (h0.2 ⟨h.symm p, (hh _).1 (by simp)⟩)⟩

/-- Flags in position `w` have duals in position `w₀ w w₀`. -/
theorem position_dual {F G F' G' : Flag K m} {w : Equiv.Perm (Fin m)}
    (h : HasRelativePosition F G w) (hF : IsDualFlag F F') (hG : IsDualFlag G G') :
    HasRelativePosition F' G' (Fin.revPerm * w * Fin.revPerm) := by
  obtain ⟨g, g', rfl, rfl, e⟩ := h
  obtain rfl : g' = g * permGL w := Units.ext (e.trans (mul_permGL g w).symm)
  rw [hF.unique (isDualFlag_contragredientGL g), hG.unique (isDualFlag_contragredientGL _)]
  refine ⟨_, _, rfl, rfl, ?_⟩
  rw [map_mul, contragredientGL_permGL, mul_assoc, permGL_mul,
    show contragredientGL g * permGL (w * Fin.revPerm) =
        contragredientGL g * permGL Fin.revPerm * permGL (Fin.revPerm * w * Fin.revPerm) by
      rw [mul_assoc, permGL_mul, ← mul_assoc Fin.revPerm, ← mul_assoc Fin.revPerm,
        show Fin.revPerm * Fin.revPerm = (1 : Equiv.Perm (Fin m)) from
          Equiv.ext fun x => Fin.rev_rev x, one_mul],
    mul_permGL]

/-- The involution turns `w p` into `w₀ (w p) w₀`: the image under `(h, w, *)` is that of the dual
system under `(h, w₀ w w₀)`. -/
theorem dual_conjugates (h : M ≃ₜ M) (hh : ∀ x, h x ∈ P ↔ x ∈ P)
    (w : P → Equiv.Perm (Fin m)) {L L₀ L' : FramedLocalSystem K m P}
    (hL : IsGroupImage h hh w true L L') (h0 : IsDualSystem L L₀) :
    IsGroupImage h hh (fun p => Fin.revPerm * w p * Fin.revPerm) false L₀ L' := by
  obtain ⟨L₁, hW, hd : IsDualSystem L₁ L'⟩ := hL
  refine ⟨L', ⟨?_, fun p => ?_⟩, rfl⟩
  · refine CategoryTheory.Functor.ext (fun _ => rfl) fun X Y f => ?_
    simp only [eqToHom_refl]
    refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
    induction f using Quotient.ind with
    | _ γ =>
      refine (hd.1 _ _ γ).trans ?_
      rw [hW.1]
      exact (h0.1 _ _ (γ.map (FramedLocalSystem.restrictHomeomorph h hh).symm.continuous)).symm
  · filter_upwards [hW.2 p, hd.2 p, (tendsto_restrict_symm h hh p).eventually
      (h0.2 ⟨h.symm p, (hh _).1 (by simp)⟩)] with z h1 h2 h3
    exact ⟨fun hp => h2.unique (by rw [h1.1 hp]; exact h3),
      fun hp => position_dual (h1.2 hp) h3 h2⟩

/-! ### Classes -/

/-- **The image of a class does not depend on the representative.** -/
theorem image_of_isomorphic {h : M ≃ₜ M} {hh : ∀ x, h x ∈ P ↔ x ∈ P}
    {w : P → Equiv.Perm (Fin m)} {d : Bool} {L L₀ L' : FramedLocalSystem K m P}
    (h0 : L.IsIsomorphic L₀) (hL : IsGroupImage h hh w d L L') :
    ∃ L'', IsGroupImage h hh w d L₀ L'' ∧ L'.IsIsomorphic L'' :=
  exists_isGroupImage_of_isIsomorphic h0 hL

/-- **The image depends only on the mapping class**: along an isotopy that preserves the marked
points, the two ends of it give isomorphic images. -/
theorem image_of_isotopic [T1Space M] (F : unitInterval → M ≃ₜ M)
    (hF : Continuous fun x : unitInterval × M => F x.1 x.2) (hP : ∀ t x, F t x ∈ P ↔ x ∈ P)
    {w : P → Equiv.Perm (Fin m)} {d : Bool} {L L' : FramedLocalSystem K m P}
    (hL : IsGroupImage (F 0) (hP 0) w d L L') :
    ∃ L'', IsGroupImage (F 1) (hP 1) w d L L'' ∧ L'.IsIsomorphic L'' := by
  obtain ⟨L₁, hW, hd⟩ := hL
  obtain ⟨L₂, hW₂, h12⟩ :=
    exists_isWeylImage_of_isIsomorphic (isIsomorphic_pushforward_of_isotopy F hF hP L) hW
  cases d with
  | false =>
    obtain rfl : L' = L₁ := hd
    exact ⟨L₂, ⟨L₂, hW₂, rfl⟩, h12⟩
  | true =>
    obtain ⟨L₃, hd₃, h13⟩ := exists_isDualSystem_of_isIsomorphic h12 hd
    exact ⟨L₃, ⟨L₂, hW₂, hd₃⟩, h13⟩

/-- So it is on every decorated surface, the case of the source. -/
theorem image_of_isotopic_surface {g b : ℕ} (hS : IsDecoratedSurface M g b P)
    (F : unitInterval → M ≃ₜ M) (hF : Continuous fun x : unitInterval × M => F x.1 x.2)
    (hP : ∀ t x, F t x ∈ P ↔ x ∈ P) {w : P → Equiv.Perm (Fin m)} {d : Bool}
    {L L' : FramedLocalSystem K m P} (hL : IsGroupImage (F 0) (hP 0) w d L L') :
    ∃ L'', IsGroupImage (F 1) (hP 1) w d L L'' ∧ L'.IsIsomorphic L'' := by
  obtain ⟨D, Q, -, -, -, -, ⟨e⟩⟩ := hS.1
  have := e.symm.t2Space
  exact image_of_isotopic F hF hP hL

/-! ### Composition -/

/-- Two local systems with the same transports are equal. -/
theorem localSystem_ext {L L' : FramedLocalSystem K m P}
    (h : ∀ (x y : ↥((P : Set M)ᶜ)) (γ : Path x y),
      transport L'.localSystem γ = transport L.localSystem γ) :
    L'.localSystem = L.localSystem := by
  refine CategoryTheory.Functor.ext (fun _ => rfl) fun X Y f => ?_
  simp only [eqToHom_refl]
  refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
  induction f using Quotient.ind with
  | _ γ => exact h _ _ γ

/-- Some loop near the puncture `p` at each point near it has regular monodromy at the flag of
`p`: the monodromy about the puncture is regular semisimple. -/
def RegularNear (L : FramedLocalSystem K m P) (p : P) : Prop :=
  ∀ U ∈ 𝓝 (p : M), ∀ᶠ z : ↥((P : Set M)ᶜ) in comap Subtype.val (𝓝 (p : M)), ∃ γ : Path z z,
    (∀ t, (γ t : M) ∈ U) ∧
      DonaldsonThomas.IsRegularAt (transport L.localSystem γ) (L.flag p z)

/-- Weyl images compose by multiplication where the monodromy is regular. -/
theorem weyl_mul {w w' : P → Equiv.Perm (Fin m)} {L L₁ L₂ : FramedLocalSystem K m P}
    (h₁ : IsWeylImage w L L₁) (h₂ : IsWeylImage w' L₁ L₂)
    (hreg : ∀ p : P, (p : M) ∉ TopManifold.boundary 2 M → w p = 1 ∨ w' p = 1 ∨ RegularNear L p) :
    IsWeylImage (w * w') L L₂ := by
  refine ⟨h₂.1.trans h₁.1, fun p => ?_⟩
  obtain ⟨U, hU, hflat⟩ := L₁.flag_flat p
  obtain ⟨U', hU', hflat'⟩ := L₂.flag_flat p
  by_cases hb : (p : M) ∈ TopManifold.boundary 2 M
  · exact ((h₁.2 p).and (h₂.2 p)).mono fun z hz =>
      ⟨fun _ => (hz.2.1 hb).trans (hz.1.1 hb), fun h => absurd hb h⟩
  · rcases hreg p hb with e | e | hR
    · exact ((h₁.2 p).and (h₂.2 p)).mono fun z hz => ⟨fun h => absurd h hb, fun _ => by
        have h1 := hz.1.2 hb
        rw [e] at h1
        simpa [e, eq_of_position_one h1] using hz.2.2 hb⟩
    · exact ((h₁.2 p).and (h₂.2 p)).mono fun z hz => ⟨fun h => absurd h hb, fun _ => by
        have h2 := hz.2.2 hb
        rw [e] at h2
        simpa [e, eq_of_position_one h2] using hz.1.2 hb⟩
    · filter_upwards [h₁.2 p, h₂.2 p, hR _ (inter_mem hU hU')] with z hz₁ hz₂ ⟨γ, hγ, hA⟩
      refine ⟨fun h => absurd h hb, fun _ => ?_⟩
      have f₁ := (hflat _ _ γ fun t => (hγ t).1).symm
      have f₂ := (hflat' _ _ γ fun t => (hγ t).2).symm
      rw [h₁.1] at f₁
      rw [h₂.1, h₁.1] at f₂
      exact (hA.relativePosition_mul_iff f₁ (hz₁.2 hb) f₂).1 (hz₂.2 hb)

/-- Duality of systems is symmetric. -/
theorem dual_symm {A B : FramedLocalSystem K m P} (h : IsDualSystem A B) : IsDualSystem B A :=
  ⟨fun x y γ => by rw [h.1, contragredient_contragredient],
    fun p => (h.2 p).mono fun _ hz => hz.symm⟩

/-- Transport by a homeomorphism commutes with duality. -/
theorem dual_pushforward (h : M ≃ₜ M) (hh : ∀ x, h x ∈ P ↔ x ∈ P)
    {A B : FramedLocalSystem K m P} (h0 : IsDualSystem A B) :
    IsDualSystem (A.pushforward h hh) (B.pushforward h hh) :=
  ⟨fun _ _ γ => h0.1 _ _ (γ.map (FramedLocalSystem.restrictHomeomorph h hh).symm.continuous),
    fun p => (tendsto_restrict_symm h hh p).eventually (h0.2 ⟨h.symm p, (hh _).1 (by simp)⟩)⟩

/-- The dual of a Weyl image is the image under the conjugate element of the dual. -/
theorem weyl_dual {w : P → Equiv.Perm (Fin m)} {A A' B B' : FramedLocalSystem K m P}
    (hA : IsDualSystem A A') (hB : IsDualSystem B B') (hW : IsWeylImage w A B) :
    IsWeylImage (fun p => Fin.revPerm * w p * Fin.revPerm) A' B' := by
  refine ⟨localSystem_ext fun x y γ => by rw [hB.1, hA.1, hW.1], fun p => ?_⟩
  filter_upwards [hW.2 p, hA.2 p, hB.2 p] with z hw ha hb
  exact ⟨fun hp => hb.unique (by rw [hw.1 hp]; exact ha),
    fun hp => position_dual (hw.2 hp) ha hb⟩

/-- The second of two elements acts on an image as on the first system, with the Weyl element
carried by its homeomorphism. -/
theorem weyl_pushforward (h : M ≃ₜ M) (hh : ∀ x, h x ∈ P ↔ x ∈ P)
    {w : P → Equiv.Perm (Fin m)} {L L₀ : FramedLocalSystem K m P} (h0 : IsWeylImage w L L₀) :
    IsWeylImage (fun p => w ⟨h.symm p, (hh _).1 (by simp)⟩) (L.pushforward h hh)
      (L₀.pushforward h hh) := by
  refine ⟨congrArg (FundamentalGroupoid.map _ ⋙ ·) h0.1, fun p => ?_⟩
  have hb := TopManifold.mem_boundary_iff_of_isOpenEmbedding (n := 2) h.symm.isOpenEmbedding (p : M)
  exact ((tendsto_restrict_symm h hh p).eventually
    (h0.2 ⟨h.symm p, (hh _).1 (by simp)⟩)).mono fun z hz =>
    ⟨fun hp => hz.1 (hb.2 hp), fun hp => hz.2 (mt hb.1 hp)⟩

/-- **The product acts.**  The element `(h', w', d')` after `(h, w, d)` is the product
`(h' ∘ h, w'', d + d')`, where `w'' p` is `w (h'⁻¹ p)` times `w' p`, conjugated by `w₀` if `d`. -/
theorem composition (h h' : M ≃ₜ M) (hh : ∀ x, h x ∈ P ↔ x ∈ P)
    (hh' : ∀ x, h' x ∈ P ↔ x ∈ P) (w w' : P → Equiv.Perm (Fin m)) (d d' : Bool)
    {L L' L'' : FramedLocalSystem K m P}
    (hreg : ∀ p : P, (p : M) ∉ TopManifold.boundary 2 M →
      w ⟨h'.symm p, (hh' _).1 (by simp)⟩ = 1 ∨ w' p = 1 ∨
        RegularNear (L.pushforward (h.trans h') fun x => (hh' _).trans (hh x)) p)
    (h₁ : IsGroupImage h hh w d L L') (h₂ : IsGroupImage h' hh' w' d' L' L'') :
    IsGroupImage (h.trans h') (fun x => (hh' _).trans (hh x))
      (fun p => w ⟨h'.symm p, (hh' _).1 (by simp)⟩ *
        if d then Fin.revPerm * w' p * Fin.revPerm else w' p)
      (d != d') L L'' := by
  obtain ⟨L₁, hW, hd⟩ := h₁
  obtain ⟨L₂, hW', hd'⟩ := h₂
  have hW1 := weyl_pushforward h' hh' hW
  have hW1' : IsWeylImage (fun p => w ⟨h'.symm p, (hh' _).1 (by simp)⟩)
      (L.pushforward (h.trans h') fun x => (hh' _).trans (hh x)) (L₁.pushforward h' hh') :=
    pushforward_trans_eq L h h' hh hh' ▸ hW1
  cases d with
  | false =>
    obtain rfl : L' = L₁ := hd
    refine ⟨L₂, weyl_mul hW1' hW' hreg, ?_⟩
    cases d' <;> exact hd'
  | true =>
    have hd1 : IsDualSystem L₁ L' := hd
    have hpd : IsDualSystem (L'.pushforward h' hh') (L₁.pushforward h' hh') :=
      dual_pushforward h' hh' (dual_symm hd1)
    have key : ∀ {B : FramedLocalSystem K m P}, IsDualSystem L₂ B →
        IsWeylImage _ (L.pushforward (h.trans h') fun x => (hh' _).trans (hh x)) B :=
      fun hB => weyl_mul hW1' (weyl_dual hpd hB hW') fun p hp => (hreg p hp).imp_right
        (Or.imp_left fun e => show Fin.revPerm * w' p * Fin.revPerm = 1 by
          rw [e, mul_one]; exact Equiv.ext fun x => Fin.rev_rev x)
    cases d' with
    | false =>
      obtain rfl : L'' = L₂ := hd'
      exact ⟨_, key (isDualSystem_dualSystem L''), dual_symm (isDualSystem_dualSystem L'')⟩
    | true => exact ⟨L'', key hd', rfl⟩

/-- An image under an element has the first system as an image under the inverse. -/
theorem weyl_inverse {w : P → Equiv.Perm (Fin m)} {L L₁ : FramedLocalSystem K m P}
    (h : IsWeylImage w L L₁) : IsWeylImage w⁻¹ L₁ L :=
  ⟨h.1.symm, fun p => (h.2 p).mono fun z hz => ⟨fun hp => (hz.1 hp).symm, fun hp => by
    obtain ⟨g, g', eg, eg', e⟩ := hz.2 hp
    refine ⟨g', g, eg', eg, ?_⟩
    rw [e]
    exact (Matrix.submatrix_submatrix _ _ _ _ _).trans
      (by simp) |>.symm⟩⟩

/-- **Every element has an inverse**, for every framed local system: the inverse element takes
an image back to a representative of the class of the first system. -/
theorem inverse (h : M ≃ₜ M) (hh : ∀ x, h x ∈ P ↔ x ∈ P) (w : P → Equiv.Perm (Fin m)) (d : Bool)
    {L L' : FramedLocalSystem K m P} (hL : IsGroupImage h hh w d L L') :
    ∃ L'', IsGroupImage h.symm (fun x => by simpa using (hh (h.symm x)).symm)
        (fun p => if d then Fin.revPerm * (w ⟨h p, (hh p).2 p.2⟩)⁻¹ * Fin.revPerm
          else (w ⟨h p, (hh p).2 p.2⟩)⁻¹) d L' L'' ∧
      L.IsIsomorphic L'' := by
  have hs : ∀ x, h.symm x ∈ P ↔ x ∈ P := fun x => by simpa using (hh (h.symm x)).symm
  obtain ⟨L₁, hW, hd⟩ := hL
  have hback := weyl_inverse (weyl_pushforward h.symm hs hW)
  refine ⟨(L.pushforward h hh).pushforward h.symm hs, ?_, ?_⟩
  · cases d with
    | false =>
      obtain rfl : L' = L₁ := hd
      exact ⟨_, hback, rfl⟩
    | true =>
      exact ⟨_, weyl_dual (dual_pushforward h.symm hs hd) (isDualSystem_dualSystem _) hback,
        dual_symm (isDualSystem_dualSystem _)⟩
  · have e : (L.pushforward h hh).pushforward h.symm hs = L := by
      rw [pushforward_trans_eq]
      simp only [Homeomorph.self_trans_symm]
      exact pushforward_refl_eq L
    rw [e]
    exact ⟨fun _ => 1, fun x y γ => by simp, fun p => Eventually.of_forall fun z => by simp⟩

/-- **The image is unique up to isomorphism** where the monodromy about each puncture at which
the Weyl element is not trivial is regular. -/
theorem image_unique (h : M ≃ₜ M) (hh : ∀ x, h x ∈ P ↔ x ∈ P) (w : P → Equiv.Perm (Fin m))
    (d : Bool)
    {L L' L'' : FramedLocalSystem K m P}
    (hreg : ∀ p : P, (p : M) ∉ TopManifold.boundary 2 M →
      w p = 1 ∨ RegularNear (L.pushforward h hh) p)
    (h₁ : IsGroupImage h hh w d L L') (h₂ : IsGroupImage h hh w d L L'') :
    L'.IsIsomorphic L'' := by
  obtain ⟨L₁, hW₁, hd₁⟩ := h₁
  obtain ⟨L₂, hW₂, hd₂⟩ := h₂
  have hflag : ∀ p : P, ∀ᶠ z in comap Subtype.val (𝓝 (p : M)), L₂.flag p z = L₁.flag p z := by
    intro p
    by_cases hb : (p : M) ∈ TopManifold.boundary 2 M
    · exact ((hW₁.2 p).and (hW₂.2 p)).mono fun z hz => (hz.2.1 hb).trans (hz.1.1 hb).symm
    rcases hreg p hb with e | hR
    · exact ((hW₁.2 p).and (hW₂.2 p)).mono fun z hz => by
        have e₁ := hz.1.2 hb
        have e₂ := hz.2.2 hb
        rw [e] at e₁ e₂
        rw [eq_of_position_one e₁, eq_of_position_one e₂]
    · obtain ⟨U, hU, hflat⟩ := L₁.flag_flat p
      obtain ⟨U', hU', hflat'⟩ := L₂.flag_flat p
      filter_upwards [hW₁.2 p, hW₂.2 p, hR _ (inter_mem hU hU')] with z hz₁ hz₂ ⟨γ, hγ, hA⟩
      have f₁ := (hflat _ _ γ fun t => (hγ t).1).symm
      have f₂ := (hflat' _ _ γ fun t => (hγ t).2).symm
      rw [hW₁.1] at f₁
      rw [hW₂.1] at f₂
      have h1 := (hA.relativePosition_mul_iff f₁ (hz₁.2 hb) f₂).2 ((mul_one (w p)).symm ▸ hz₂.2 hb)
      exact eq_of_position_one h1
  have ht : L₂.localSystem = L₁.localSystem := hW₂.1.trans hW₁.1.symm
  refine ⟨fun _ => 1, fun x y γ => ?_, fun p => ?_⟩
  · rw [one_mul, inv_one, mul_one]
    cases d with
    | false => rw [show L' = L₁ from hd₁, show L'' = L₂ from hd₂, ht]
    | true => rw [hd₂.1 x y γ, hd₁.1 x y γ, ht]
  · cases d with
    | false =>
      rw [show L' = L₁ from hd₁, show L'' = L₂ from hd₂]
      exact (hflag p).mono fun z hz => by rw [one_smul, hz]
    | true =>
      filter_upwards [hflag p, hd₁.2 p, hd₂.2 p] with z hz h1 h2
      rw [hz] at h2
      rw [one_smul, h2.unique h1]

/-! ### The eigenlines of a monodromy -/

open FockGoncharov.UnipotentPuncture (origin)

theorem isGroupImage_refl_iff {w : P → Equiv.Perm (Fin m)} {L L' : FramedLocalSystem K m P} :
    IsGroupImage (Homeomorph.refl M) (fun _ => Iff.rfl) w false L L' ↔ IsWeylImage w L L' := by
  constructor
  · rintro ⟨L₁, hW, rfl : L' = L₁⟩
    exact pushforward_refl_eq L ▸ hW
  · exact fun h => ⟨L', (pushforward_refl_eq L).symm ▸ h, rfl⟩

/-- A monodromy with the eigenvalues `1, e, e², …` on the columns of any frame `g`, framed by the
columns in the order `σ`: its image under `w` is framed by the same eigenlines in the order
`σ * w`, and by no other order. -/
theorem eigenlines_image (g : GL (Fin m) ℂ) (σ τ : Equiv.Perm (Fin m))
    (w : origin → Equiv.Perm (Fin m)) :
    IsGroupImage (Homeomorph.refl ℂ) (fun _ => Iff.rfl) w false (Eigenlines.system g σ)
      (Eigenlines.system g τ) ↔ ∀ p, τ = σ * w p :=
  isGroupImage_refl_iff.trans (Eigenlines.isWeylImage_iff g)

/-- Its monodromy is regular near the puncture. -/
theorem eigenlines_regularNear (g : GL (Fin m) ℂ) (σ : Equiv.Perm (Fin m)) (p : origin) :
    RegularNear (Eigenlines.system g σ) p := fun U hU =>
  (Eigenlines.eventually_circle_mem p hU).mono fun z hz =>
    ⟨_, hz, by rw [Eigenlines.transport_circle]; exact Eigenlines.isRegularAt g σ⟩

/-- **The Weyl group permutes the framings of this local system simply transitively**: each
framing of it is the image of the first under exactly one element. -/
theorem eigenlines_torsor (g : GL (Fin m) ℂ) {L : FramedLocalSystem ℂ m origin}
    (hL : L.localSystem = (Eigenlines.system g 1).localSystem) :
    ∃! u : Equiv.Perm (Fin m), IsGroupImage (Homeomorph.refl ℂ) (fun _ => Iff.rfl) (fun _ => u)
      false (Eigenlines.system g 1) L := by
  simpa only [isGroupImage_refl_iff] using Eigenlines.exists_isWeylImage g hL

/-- Isomorphy is symmetric. -/
theorem isomorphic_symm {L L' : FramedLocalSystem K m P} (h : L.IsIsomorphic L') :
    L'.IsIsomorphic L :=
  let ⟨η, ht, hf⟩ := h
  ⟨fun x => (η x)⁻¹, fun x y γ => by rw [ht]; group,
    fun p => (hf p).mono fun z hz => by rw [hz, inv_smul_smul]⟩

/-- Isomorphy is transitive. -/
theorem isomorphic_trans {L L' L'' : FramedLocalSystem K m P} (h : L.IsIsomorphic L')
    (h' : L'.IsIsomorphic L'') : L.IsIsomorphic L'' :=
  let ⟨η, ht, hf⟩ := h
  let ⟨η', ht', hf'⟩ := h'
  ⟨fun x => η' x * η x, fun x y γ => by rw [ht', ht]; group,
    fun p => ((hf p).and (hf' p)).mono fun z hz => by rw [hz.2, hz.1, mul_smul]⟩

/-- Different elements have images that are not isomorphic: the action is free on classes. -/
theorem eigenlines_free (g : GL (Fin m) ℂ) {u v : Equiv.Perm (Fin m)}
    {L L' : FramedLocalSystem ℂ m origin}
    (hu : IsGroupImage (Homeomorph.refl ℂ) (fun _ => Iff.rfl) (fun _ => u) false
      (Eigenlines.system g 1) L)
    (hv : IsGroupImage (Homeomorph.refl ℂ) (fun _ => Iff.rfl) (fun _ => v) false
      (Eigenlines.system g 1) L')
    (h : L.IsIsomorphic L') : u = v := by
  have hreg : ∀ (x : Equiv.Perm (Fin m)) (p : origin), (p : ℂ) ∉ TopManifold.boundary 2 ℂ →
      x = 1 ∨ RegularNear ((Eigenlines.system g 1).pushforward (Homeomorph.refl ℂ)
        fun _ => Iff.rfl) p := fun _ p _ => Or.inr (by
    rw [pushforward_refl_eq]; exact eigenlines_regularNear g 1 p)
  have h₁ := image_unique _ _ _ false (fun p hp => hreg u p hp) hu
    ((eigenlines_image g 1 u fun _ => u).2 fun _ => (one_mul u).symm)
  have h₂ := image_unique _ _ _ false (fun p hp => hreg v p hp) hv
    ((eigenlines_image g 1 v fun _ => v).2 fun _ => (one_mul v).symm)
  exact Eigenlines.eq_of_isIsomorphic g (isomorphic_trans (isomorphic_symm h₁) (isomorphic_trans h h₂))

/-- In a frame that is not monomial the longest element gives the second column of the frame, not
the second coordinate line. -/
theorem eigenlines_not_coordinate :
    let g : GL (Fin 2) ℂ := Matrix.GeneralLinearGroup.mkOfDetNeZero !![1, 1; 0, 1] (by
      simp [Matrix.det_fin_two])
    IsGroupImage (Homeomorph.refl ℂ) (fun _ => Iff.rfl) (fun _ => Fin.revPerm) false
        (Eigenlines.system g 1) (Eigenlines.system g Fin.revPerm) ∧
      (Eigenlines.system g Fin.revPerm).flag ⟨0, Finset.mem_singleton_self 0⟩ ≠
        fun _ => permFlag Fin.revPerm := by
  intro g
  refine ⟨(eigenlines_image g 1 _ _).2 fun _ => (one_mul _).symm, fun h => ?_⟩
  have h' := congrFun h ⟨1, by simp⟩
  change ((g * permGL Fin.revPerm : GL (Fin 2) ℂ) : Flag ℂ 2) = permFlag Fin.revPerm at h'
  have hb : ((permGL Fin.revPerm : GL (Fin 2) ℂ) * (g * permGL Fin.revPerm)) ∈ HigherTeichmuller.borelUpper 2 ℂ := by
    have := QuotientGroup.eq.1 h'.symm
    rwa [show (permGL Fin.revPerm : GL (Fin 2) ℂ)⁻¹ = permGL Fin.revPerm from
      inv_eq_of_mul_eq_one_right (by
        rw [permGL_mul, show Fin.revPerm * Fin.revPerm = (1 : Equiv.Perm (Fin 2)) by decide]
        exact Units.ext (by simp [permGL]))] at this
  have h10 := hb (show (0 : Fin 2) < 1 by decide)
  simp [Matrix.mul_apply, permGL, g, Matrix.GeneralLinearGroup.mkOfDetNeZero, Fin.sum_univ_two,
    Matrix.one_apply, Fin.rev, Matrix.vecMul, dotProduct] at h10

/-! ### The involution for `m = 2` -/

section

open Matrix

/-- The matrix of the standard symplectic form on `K ^ 2`. -/
def symplectic : GL (Fin 2) K :=
  GeneralLinearGroup.mkOfDetNeZero !![0, 1; -1, 0] (by simp [det_fin_two])

/-- In two dimensions the outer involution is inner, and a flag is carried to its dual by the
same element. -/
theorem contragredient_two (g : PGL(2, K)) :
    contragredient g = ProjGenLinGroup.mk symplectic * g * (ProjGenLinGroup.mk symplectic)⁻¹ := by
  obtain ⟨g, rfl⟩ := ProjGenLinGroup.mk_surjective g
  rw [← map_inv, ← map_mul, ← map_mul]
  show ProjGenLinGroup.mk (contragredientGL g) = _
  have hd : (g : Matrix (Fin 2) (Fin 2) K).det ≠ 0 := (GeneralLinearGroup.det_ne_zero g)
  rw [det_fin_two] at hd
  refine (ProjGenLinGroup.mk_eq_mk_iff).2 ⟨Units.mk0 _ hd, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [contragredientGL, symplectic, inv_def, adjugate_fin_two, det_fin_two,
      Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct] <;>
      field_simp

/-- For `m = 2` an element and its composite with the involution have isomorphic images, for
every framed local system: there `Out(PGL_m)` is trivial. -/
theorem dual_trivial_two {h : M ≃ₜ M} {hh : ∀ x, h x ∈ P ↔ x ∈ P}
    {w : P → Equiv.Perm (Fin 2)} {L L' : FramedLocalSystem K 2 P}
    (hd : IsGroupImage h hh w true L L') :
    ∃ L₁, IsGroupImage h hh w false L L₁ ∧ L₁.IsIsomorphic L' := by
  obtain ⟨L₁, hw, hD : IsDualSystem L₁ L'⟩ := hd
  refine ⟨L₁, ⟨L₁, hw, rfl⟩, fun _ => ProjGenLinGroup.mk symplectic, fun x y γ => ?_,
    fun p => (hD.2 p).mono fun z hz => hz.unique ?_⟩
  · rw [hD.1 x y γ, contragredient_two]
  · generalize L₁.flag p z = G
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective G
    show IsDualFlag (g : Flag K 2) (QuotientGroup.mk (symplectic * g) : Flag K 2)
    refine (isDualFlag_mk_iff _ _).2 fun i j hij => ?_
    obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 0 := by omega
    simp [symplectic, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct]
    ring

end

end GarsideBaxter.GroupImageSanity

end
