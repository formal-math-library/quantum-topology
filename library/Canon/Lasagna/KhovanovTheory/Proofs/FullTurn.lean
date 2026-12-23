/-
A full turn of space acts trivially on Khovanov homology.
-/
import Canon.Bridge.Proofs.Knot.Movie.PlanarRefl
import Canon.Lasagna.KhovanovTheory.Proofs.Charts
import Canon.Lemmas.Diagram.RotationDiagram

/-!
# Full turns about the axis of projection

A full turn of space about the axis of projection commutes with the track to a drawn link, up to
isotopy of isotopies, and on a drawn link it is a planar isotopy that carries every dart and every
free loop to itself.  So it gives the identity.

## Main results

* `Knot.Frame.isPlanarIsotopy_turn`: the turn of a frame is a planar isotopy.
* `Lasagna.GlTwo.Chart.value_turn`: a full turn gives the identity.
-/

noncomputable section

open CategoryTheory
open scoped Manifold ContDiff

namespace Diagram.PlaneDiagram

variable {n : ℕ}

/-- A plane diagram turned. -/
def turned (D : PlaneDiagram n) (θ : ℝ) : PlaneDiagram n where
  toFun i t := planeRotation θ (D i t)
  contDiff' i := (planeRotation θ).contDiff.comp (D.contDiff' i)
  periodic' i t := congrArg (planeRotation θ) (D.periodic' i t)
  deriv_ne_zero' i t h := D.deriv_ne_zero' i t (by
    have hd : HasDerivAt (fun u => planeRotation θ (D i u))
        (planeRotation θ (deriv (D i) t)) t :=
      (planeRotation θ).hasFDerivAt.comp_hasDerivAt t
        ((D.contDiff' i).differentiable (by simp) t).hasDerivAt
    rw [hd.deriv] at h
    exact (planeRotation θ).map_eq_zero_iff.1 h)
  transversal' i j s t h hne := by
    have hd : ∀ k u, deriv (fun v => planeRotation θ (D k v)) u =
        planeRotation θ (deriv (D k) u) := fun k u =>
      ((planeRotation θ).hasFDerivAt.comp_hasDerivAt u
        ((D.contDiff' k).differentiable (by simp) u).hasDerivAt).deriv
    have hl := (D.transversal' i j s t ((planeRotation θ).injective h) hne).map'
      (planeRotation θ).toLinearEquiv.toLinearMap (LinearEquiv.ker _)
    rw [hd, hd]
    have he : (⇑(planeRotation θ) ∘ ![deriv (D i) s, deriv (D j) t]) =
        ![planeRotation θ (deriv (D i) s), planeRotation θ (deriv (D j) t)] := by
      funext k
      fin_cases k <;> rfl
    exact he ▸ hl
  no_triple' i j k s t u h h' :=
    D.no_triple' i j k s t u ((planeRotation θ).injective h) ((planeRotation θ).injective h')
  IsOver := D.IsOver
  isOver_periodic' := D.isOver_periodic'
  isOver_crossing' i s h :=
    let ⟨j, t, e, hne⟩ := D.isOver_crossing' i s h
    ⟨j, t, congrArg (planeRotation θ) e, hne⟩
  isOver_xor' i j s t h := D.isOver_xor' i j s t ((planeRotation θ).injective h)

/-- A turned diagram is the projection of the turned link. -/
theorem IsProjectionOf.turned {D : PlaneDiagram n}
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    (h : D.IsProjectionOf L) (θ : ℝ) : (D.turned θ).IsProjectionOf (L.rotZ θ) :=
  ⟨fun i t => by
      show planeRotation θ (D i t) = _
      rw [h.1, Knot.Link.rotZ_apply, vertProj_rotZ],
    fun i j s t e hne => by
      show D.IsOver i s ↔ _
      rw [h.2 i j s t ((planeRotation θ).injective e) hne, Knot.Link.rotZ_apply,
        Knot.Link.rotZ_apply, Knot.rotZ_apply_two, Knot.rotZ_apply_two]⟩

end Diagram.PlaneDiagram

namespace Knot

/-- A turn by a whole turn is the identity. -/
theorem rotZ_two_pi (p : EuclideanSpace ℝ (Fin 3)) : rotZ (2 * Real.pi) p = p := by
  rw [rotZ_apply]
  ext i; fin_cases i <;> simp

namespace Link

variable {n : ℕ} (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n)

/-- The points of a turned link are the turned points. -/
theorem carrier_rotZ (θ : ℝ) : (L.rotZ θ).carrier = Knot.rotZ θ '' L.carrier := by
  ext x
  simp only [mem_carrier, Set.mem_image, rotZ_apply]
  exact ⟨fun ⟨i, t, h⟩ => ⟨_, ⟨i, t, rfl⟩, h⟩, fun ⟨_, ⟨i, t, h⟩, h'⟩ => ⟨i, t, by rw [h, h']⟩⟩

/-- The turn by no angle keeps a link. -/
theorem rotZ_zero : L.rotZ 0 = L :=
  Link.ext fun i t => by rw [rotZ_apply, Knot.rotZ_zero]

/-- A whole turn keeps a link. -/
theorem rotZ_two_pi : L.rotZ (2 * Real.pi) = L :=
  Link.ext fun i t => by rw [rotZ_apply, Knot.rotZ_two_pi]

end Link

variable {X : Σ P : Diagram.PD, P.Orientation}

/-- A turn of a frame through whole turns is a planar isotopy that keeps every dart. -/
theorem Frame.isPlanarIsotopy_turn (F : Frame X) {θ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ)
    (h0 : θ 0 = 0) (h1 : θ 1 = 2 * Real.pi) {S : LinkCobordism F.link F.link}
    (hS : ∀ t x, (x, t) ∈ S.carrier ↔ x ∈ (F.link.rotZ (θ t)).carrier) :
    IsPlanarIsotopy F F S := by
  refine ⟨fun t => F.link.rotZ (θ t), Equiv.refl _, ⟨fun i => ?_, ?_, fun i s => ?_,
      fun t _ => hS t⟩, fun t _ => ⟨F.diagram.turned (θ t), F.isProjectionOf.turned (θ t)⟩,
    fun d d' => ?_, fun j j' => ?_, fun j d' => ?_, fun d j' => ?_⟩
  · exact contDiff_rotZ_comp (hθ.comp contDiff_fst) ((F.link.contDiff i).comp contDiff_snd)
  · show F.link.rotZ (θ 0) = F.link
    rw [h0, F.link.rotZ_zero]
  · show F.link.rotZ (θ 1) i s = F.link i s
    rw [h1, F.link.rotZ_two_pi]
  · show d = d' ↔ _
    rw [← F.carriesDart_self_iff d d']
    simp only [CarriesDart, Link.rotZ_apply, Diagram.vertProj_rotZ,
      EmbeddingLike.apply_eq_iff_eq]
  · exact ⟨fun h => by subst h; rfl, fun h => (F.loop.injective (Subtype.ext h)).symm⟩
  · exact ⟨False.elim, fun h =>
      (F.toDrawing.freeCircle j).2 (d'.1, X.1.isOver d') ((F.strand_fst d').trans h)⟩
  · exact ⟨False.elim, fun h =>
      (F.toDrawing.freeCircle j').2 (d.1, X.1.isOver d) ((F.strand_fst d).trans h.symm)⟩

end Knot

namespace Lasagna.GlTwo

/-- The turn of a space theory is the rotation about the vertical axis. -/
theorem turn_eq_rotZ (θ : ℝ) : turn θ = Knot.rotZ θ := rfl

namespace Chart

/-- A drawn link is a chart of itself. -/
def self (R : DrawnRecord) : Chart ⟨R.frame.n, R.link⟩ where
  record := R
  track := Knot.LinkCobordism.cylinder R.link
  isTrack' := ⟨_, Knot.Link.Isotopy.refl R.link, ⟨Equiv.refl _, fun _ _ => rfl⟩,
    fun _ _ => Iff.rfl⟩

/-- A link of space turned through whole turns by the angles `θ t`, as a loop of links. -/
def turnLoop {n : ℕ} (M : Knot.Link (𝓡 3) R3 n) {θ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ) {ε : ℝ}
    (hε : 0 < ε) (h0 : ∀ t < ε, θ t = 0) (h1 : ∀ t > 1 - ε, θ t = 2 * Real.pi) :
    Knot.Link.Isotopy M M where
  toFun t := M.rotZ (θ t)
  contMDiff' i := Knot.Link.contMDiff_prod_iff_contDiff.2
    (Knot.contDiff_rotZ_comp (hθ.comp contDiff_fst) ((M.contDiff i).comp contDiff_snd))
  start' := ⟨ε, hε, fun t ht => by rw [h0 t ht, M.rotZ_zero]⟩
  finish' := ⟨ε, hε, fun t ht => by rw [h1 t ht, h1 1 (by linarith)]⟩
  isReparametrization' := ⟨1, fun _ => id, fun i => ⟨contDiff_id, fun t => by simp, fun _ => rfl,
    fun t => by
      show M.rotZ (θ 1) i t = M i t
      rw [h1 1 (by linarith), M.rotZ_two_pi]⟩⟩

/-- The track of a drawn link to itself is the identity. -/
theorem toHom_self (R : DrawnRecord) :
    (self R).track.toCollared.toHom = 𝟙 R.link.toPeriodOne :=
  Knot.LinkCobordism.toHom_cylinder R.link

/-- A cobordism carried to a drawn link. -/
theorem toHom_carried_self {M : SpaceLink} (c : Chart M) (R : DrawnRecord)
    (C : Knot.LinkCobordism M.2 R.link) :
    (c.carried (self R) C).toCollared.toHom =
      c.track.reverse.toCollared.toHom ≫ C.toCollared.toHom :=
  (toHom_carried c (self R) C).trans (congrArg (c.track.reverse.toCollared.toHom ≫ ·)
    ((congrArg (C.toCollared.toHom ≫ ·) (toHom_self R)).trans (Category.comp_id _)))

/-- The reverse track of a drawn link to itself is the identity. -/
theorem toHom_self_reverse (R : DrawnRecord) :
    (self R).track.reverse.toCollared.toHom = 𝟙 R.link.toPeriodOne :=
  (Category.comp_id _).symm.trans ((congrArg ((self R).track.reverse.toCollared.toHom ≫ ·)
    (toHom_self R).symm).trans (self R).isTrack'.toHom_reverse_comp)

variable (so : StateOrders) {L : SpaceLink} (c : Chart L)

/-- Read in a drawn link, its own track gives the identity. -/
theorem value_track (r : ℤ) : c.value so (self c.record) c.track r = LinearMap.id :=
  (congrFun (DrawnRecord.value_eq_of_toHom so (S := c.carried (self c.record) c.track)
    (S' := Knot.LinkCobordism.cylinder c.record.link)
    ((toHom_carried_self c c.record c.track).trans (c.isTrack'.toHom_reverse_comp.trans
      (Knot.LinkCobordism.toHom_cylinder c.record.link).symm))) r).trans
    (DrawnRecord.value_cylinder so r)

/-- On a drawn link a full turn gives the identity. -/
theorem value_self_turn (R : DrawnRecord) {θ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ) (h0 : θ 0 = 0)
    (h1 : θ 1 = 2 * Real.pi) {S : Knot.LinkCobordism R.link R.link}
    (hS : ∀ t x, (x, t) ∈ S.carrier ↔ x ∈ (R.link.rotZ (θ t)).carrier) (r : ℤ) :
    (self R).value so (self R) S r = LinearMap.id :=
  (congrFun (DrawnRecord.value_eq_of_toHom so (S := (self R).carried (self R) S) (S' := S)
    ((toHom_carried_self (self R) R S).trans
      ((congrArg (· ≫ S.toCollared.toHom) (toHom_self_reverse R)).trans
        (Category.id_comp _)))) r).trans
    (congrFun ((DrawnRecord.isIntegralValue_value so S).eq
      (.of_isPlanarIsotopy (R.frame.isPlanarIsotopy_turn hθ h0 h1 hS))) r)

/-- A motion `f` and a turn by the angles `θ t`, sliding past one another: at `u = 0` the turn comes
first, at `u = 1` the motion. -/
def slide {n : ℕ} (f : ℝ → Knot.Link (𝓡 3) R3 n) (θ : ℝ → ℝ) (u t : ℝ) :
    Knot.Link (𝓡 3) R3 n :=
  (f (2 * t - 1 + Real.smoothTransition u)).rotZ (θ (2 * t - Real.smoothTransition u))

/-- The slide is smooth in its two parameters and the parameter of the link. -/
theorem contDiff_slide {n : ℕ} {f : ℝ → Knot.Link (𝓡 3) R3 n}
    (hf : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => f p.1 i p.2) {θ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ)
    (i : Fin n) : ContDiff ℝ ∞ fun q : (ℝ × ℝ) × ℝ => slide f θ q.1.1 q.1.2 i q.2 := by
  have hu : ContDiff ℝ ∞ fun q : (ℝ × ℝ) × ℝ => Real.smoothTransition q.1.1 :=
    Real.smoothTransition.contDiff.comp (contDiff_fst.comp contDiff_fst)
  have ht : ContDiff ℝ ∞ fun q : (ℝ × ℝ) × ℝ => 2 * q.1.2 :=
    contDiff_const.mul (contDiff_snd.comp contDiff_fst)
  exact Knot.contDiff_rotZ_comp (hθ.comp (ht.sub hu))
    ((hf i).comp (((ht.sub contDiff_const).add hu).prodMk contDiff_snd))

/-- The slide at each parameter, as an isotopy. -/
theorem exists_slideIsotopy {n : ℕ} {A A' : Knot.Link (𝓡 3) R3 n}
    (f : Knot.Link.Isotopy A A') {θ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ) {ε : ℝ} (hε : 0 < ε)
    (hfs : ∀ t < ε, f.toFun t = A) (hff : ∀ t > 1 - ε, f.toFun t = f.toFun 1)
    (h0 : ∀ t < ε, θ t = 0) (h1 : ∀ t > 1 - ε, θ t = 2 * Real.pi) (u : ℝ) :
    ∃ g : Knot.Link.Isotopy A (f.toFun 1), g.toFun = slide f.toFun θ u := by
  have hu := Real.smoothTransition.nonneg u
  have hu' := Real.smoothTransition.le_one u
  have hsm : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => slide f.toFun θ u p.1 i p.2 := fun i =>
    ContDiff.comp (g := fun q : (ℝ × ℝ) × ℝ => slide f.toFun θ q.1.1 q.1.2 i q.2)
      (f := fun p : ℝ × ℝ => ((u, p.1), p.2)) (contDiff_slide f.contDiff_apply hθ i)
      ((contDiff_const.prodMk contDiff_fst).prodMk contDiff_snd)
  have hstart : ∀ t < ε / 4, slide f.toFun θ u t = A := fun t ht => by
    rw [slide, hfs _ (by linarith), h0 _ (by linarith), Knot.Link.rotZ_zero]
  have hfin : ∀ t > 1 - ε / 4, slide f.toFun θ u t = f.toFun 1 := fun t ht => by
    rw [slide, hff _ (by linarith), h1 _ (by linarith), Knot.Link.rotZ_two_pi]
  have hone : slide f.toFun θ u 1 = f.toFun 1 := hfin 1 (by linarith)
  exact ⟨⟨slide f.toFun θ u, fun i => Knot.Link.contMDiff_prod_iff_contDiff.2 (hsm i),
    ⟨ε / 4, by linarith, hstart⟩,
    ⟨ε / 4, by linarith, fun t ht => (hfin t ht).trans hone.symm⟩,
    hone.symm ▸ Knot.Link.IsReparametrization.refl _⟩, rfl⟩

/-- The levels of a turn followed by a track. -/
theorem mem_turn_stack {n m : ℕ} {A : Knot.Link (𝓡 3) R3 n} {B : Knot.Link (𝓡 3) R3 m}
    {C : Knot.LinkCobordism A B} {f : ℝ → Knot.Link (𝓡 3) R3 n}
    (hC : ∀ t x, (x, t) ∈ C.carrier ↔ x ∈ (f t).carrier) {θ : ℝ → ℝ} {ε : ℝ} (hε : 0 < ε)
    (hfs : ∀ t < ε, f t = A) (h1 : ∀ t > 1 - ε, θ t = 2 * Real.pi)
    {S : Knot.LinkCobordism A A} (hS : ∀ t x, (x, t) ∈ S.carrier ↔ x ∈ (A.rotZ (θ t)).carrier)
    (t : ℝ) (x : R3) : (x, t) ∈ (S.stack C).carrier ↔ x ∈ (slide f θ 0 t).carrier := by
  show (t ≤ 1 / 2 ∧ (x, 2 * t) ∈ S.carrier ∨ 1 / 2 ≤ t ∧ (x, 2 * t - 1) ∈ C.carrier) ↔ _
  rw [slide, Real.smoothTransition.zero, add_zero, sub_zero, hS, hC]
  rcases lt_trichotomy t (1 / 2) with ht | ht | ht
  · rw [hfs _ (by linarith : 2 * t - 1 < ε)]
    simp only [ht.le, not_le.2 ht, true_and, false_and, or_false]
  · rw [hfs _ (by linarith : 2 * t - 1 < ε), h1 _ (by linarith : 2 * t > 1 - ε), A.rotZ_two_pi]
    simp only [ht.le, ht.ge, true_and, or_self]
  · rw [h1 _ (by linarith : 2 * t > 1 - ε), Knot.Link.rotZ_two_pi, Knot.Link.rotZ_two_pi]
    simp only [ht.le, not_le.2 ht, true_and, false_and, false_or]

/-- The levels of a track followed by a turn. -/
theorem mem_stack_turn {n m : ℕ} {A : Knot.Link (𝓡 3) R3 n} {B : Knot.Link (𝓡 3) R3 m}
    {C : Knot.LinkCobordism A B} {f : ℝ → Knot.Link (𝓡 3) R3 n}
    (hC : ∀ t x, (x, t) ∈ C.carrier ↔ x ∈ (f t).carrier) {θ : ℝ → ℝ} {ε : ℝ} (hε : 0 < ε)
    (hff : ∀ t > 1 - ε, f t = f 1) (h0 : ∀ t < ε, θ t = 0)
    {S : Knot.LinkCobordism B B} (hS : ∀ t x, (x, t) ∈ S.carrier ↔ x ∈ (B.rotZ (θ t)).carrier)
    (t : ℝ) (x : R3) : (x, t) ∈ (C.stack S).carrier ↔ x ∈ (slide f θ 1 t).carrier := by
  have hB : B.carrier = (f 1).carrier := by
    obtain ⟨δ, hδ, htop⟩ := C.top'
    ext y
    rw [← (htop 2 (by linarith)).1 y, hC 2 y, hff 2 (by linarith)]
  show (t ≤ 1 / 2 ∧ (x, 2 * t) ∈ C.carrier ∨ 1 / 2 ≤ t ∧ (x, 2 * t - 1) ∈ S.carrier) ↔ _
  rw [slide, Real.smoothTransition.one, sub_add_cancel, hS, hC, B.carrier_rotZ,
    Knot.Link.carrier_rotZ, hB]
  rcases lt_trichotomy t (1 / 2) with ht | ht | ht
  · rw [h0 _ (by linarith : 2 * t - 1 < ε), ← Knot.Link.carrier_rotZ, ← Knot.Link.carrier_rotZ,
      Knot.Link.rotZ_zero, Knot.Link.rotZ_zero]
    simp only [ht.le, not_le.2 ht, true_and, false_and, or_false]
  · rw [h0 _ (by linarith : 2 * t - 1 < ε), hff _ (by linarith : 2 * t > 1 - ε)]
    simp only [ht.le, ht.ge, true_and, ← Knot.Link.carrier_rotZ, Knot.Link.rotZ_zero, or_self]
  · rw [hff _ (by linarith : 2 * t > 1 - ε)]
    simp only [ht.le, not_le.2 ht, true_and, false_and, false_or]

/-- The turn before a track and after it are isotopic as isotopies. -/
theorem exists_isIsotopic_turn {n m : ℕ} {A : Knot.Link (𝓡 3) R3 n} {B : Knot.Link (𝓡 3) R3 m}
    {C : Knot.LinkCobordism A B} (hC : C.IsTrack) {θ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ) {ε₀ : ℝ}
    (hε₀ : 0 < ε₀) (h0 : ∀ t < ε₀, θ t = 0) (h1 : ∀ t > 1 - ε₀, θ t = 2 * Real.pi)
    {S : Knot.LinkCobordism A A} (hS : ∀ t x, (x, t) ∈ S.carrier ↔ x ∈ (A.rotZ (θ t)).carrier)
    {S' : Knot.LinkCobordism B B} (hS' : ∀ t x, (x, t) ∈ S'.carrier ↔ x ∈ (B.rotZ (θ t)).carrier) :
    ∃ (A' : Knot.Link (𝓡 3) R3 n) (g g' : Knot.Link.Isotopy A A'),
      (S.stack C).IsTrackOf g ∧ (C.stack S').IsTrackOf g' ∧
        g.toSphere.IsIsotopic g'.toSphere := by
  obtain ⟨A', f, hf⟩ := hC
  obtain ⟨ε₁, hε₁, hfs⟩ := f.start'
  obtain ⟨ε₂, hε₂, hff⟩ := f.finish'
  obtain ⟨ε, hε, hle₀, hle₁, hle₂⟩ : ∃ ε, 0 < ε ∧ ε ≤ ε₀ ∧ ε ≤ ε₁ ∧ ε ≤ ε₂ :=
    ⟨min ε₀ (min ε₁ ε₂), by positivity, min_le_left _ _,
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  have hfs' : ∀ t < ε, f.toFun t = A := fun t ht => hfs t (by linarith)
  have hff' : ∀ t > 1 - ε, f.toFun t = f.toFun 1 := fun t ht => hff t (by linarith)
  have h0' : ∀ t < ε, θ t = 0 := fun t ht => h0 t (by linarith)
  have h1' : ∀ t > 1 - ε, θ t = 2 * Real.pi := fun t ht => h1 t (by linarith)
  choose G hG using exists_slideIsotopy f hθ hε hfs' hff' h0' h1'
  refine ⟨f.toFun 1, G 0, G 1, ⟨⟨Equiv.refl _, fun _ _ => rfl⟩, fun t x => ?_⟩,
    ⟨⟨Equiv.refl _, fun _ _ => rfl⟩, fun t x => ?_⟩,
    ⟨fun u => (G u).toSphere, rfl, rfl, fun i => ?_⟩⟩
  · rw [hG]
    exact mem_turn_stack hf.2 hε hfs' h1' hS t x
  · rw [hG]
    exact mem_stack_turn hf.2 hε hff' h0' hS' t x
  · show ContMDiff _ _ _ fun p : ℝ × ℝ × ℝ => ((G p.1).toFun p.2.1).associatedSphereLink i p.2.2
    simp only [hG, Knot.Link.Isotopy.associatedSphereLink_coe]
    refine Knot.contMDiff_stereoInv.comp ?_
    exact ContMDiff.comp (I' := 𝓘(ℝ, (ℝ × ℝ) × ℝ))
      (g := fun q : (ℝ × ℝ) × ℝ => slide f.toFun θ q.1.1 q.1.2 i q.2)
      (f := fun p : ℝ × ℝ × ℝ => ((p.1, p.2.1), p.2.2))
      (contDiff_slide f.contDiff_apply hθ i).contMDiff
      ((contMDiff_fst.prodMk_space (contMDiff_fst.comp contMDiff_snd)).prodMk_space
        (contMDiff_snd.comp contMDiff_snd))

/-- **A full turn gives the identity.** -/
theorem value_turn {θ : ℝ → ℝ} {S : Knot.LinkCobordism L.2 L.2}
    (hS : IsTurnTrack (2 * Real.pi) θ S) (r : ℤ) : c.value so c S r = LinearMap.id := by
  obtain ⟨hθ, ⟨ε, hε, h0, h1⟩, hlev⟩ := hS
  have hlev' : ∀ t x, (x, t) ∈ S.carrier ↔ x ∈ (L.2.rotZ (θ t)).carrier := fun t x => by
    rw [hlev, L.2.carrier_rotZ, turn_eq_rotZ]
  let S' := (turnLoop c.record.link hθ hε h0 h1).track (Equiv.refl _) fun _ _ => rfl
  have hS' : ∀ t x, (x, t) ∈ S'.carrier ↔ x ∈ (c.record.link.rotZ (θ t)).carrier :=
    fun _ _ => Iff.rfl
  obtain ⟨_, g, g', hg, hg', hiso⟩ := exists_isIsotopic_turn c.isTrack' hθ hε h0 h1 hlev' hS'
  have key := congrFun (c.value_toSphere so (self c.record) g g' _ _ hg hg' hiso) r
  rw [c.value_stack so c (self c.record), c.value_stack so (self c.record) (self c.record),
    value_self_turn so c.record hθ (h0 0 hε) (h1 1 (by linarith)) hS', value_track] at key
  exact key

end Chart

end Lasagna.GlTwo

end
