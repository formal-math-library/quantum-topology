/-
The coefficient at the normal state and the multiples of minimal surfaces of a third move.
-/
import Canon.Lemmas.FurtherTheory.ClarkMorrisonWalker.RetractForm
import Canon.Lemmas.BarNatan.OverState
import Canon.Lemmas.BarNatan.ReidemeisterThreeCube

/-!
# The normal state of a third move

The order of the crossings in the source brings no sign at the normal state.  Between the states
that a third move lets meet the pictures are one picture or exactly one has a circle, so the
surface with minimal seams that they span is a cylinder or has the circle to bound a disc.  In
proofs the two kinds are one.  A simplification by such entries is given by the entries it fixes.

## Main definitions and results

* `ClarkMorrisonWalker.Triangle.normalCoefficient_eq`
* `ClarkMorrisonWalker.IsSpannedWithMinimalSeams`: the surfaces of both kinds.
* `ClarkMorrisonWalker.IsRuledMultiple`: an entry by a rule, a multiple of such a surface.
* `ClarkMorrisonWalker.Triangle.picturesMeet_slide`
* `ClarkMorrisonWalker.SimplifiesThenIncludes.of_fixes`, `.exists_fixes` and the same for
  `ClarkMorrisonWalker.ProjectsThenUnsimplifies`
-/

open BarNatan CategoryTheory Sum
open BarNatan.OrientedTangleDiagram (triangle triangle')

namespace ClarkMorrisonWalker

/-- The two smoothed pictures of the disk can meet in a minimal entry: they are one picture, or
exactly one of them has a circle in the disk. -/
def PicturesMeet {s : List Bool} (L L' : OrientedTangleDiagram s) (v : L.State) (w : L'.State) :
    Prop :=
  ShowsSamePicture L L' v w ∨ Xor (Nonempty (L.smoothing v).Loop) (Nonempty (L'.smoothing w).Loop)

/-- Whether two pictures meet does not depend on their order. -/
theorem PicturesMeet.symm {s : List Bool} {L L' : OrientedTangleDiagram s}
    {v : L.State} {w : L'.State} (h : PicturesMeet L L' v w) : PicturesMeet L' L w v :=
  h.imp (fun h => ⟨h.1.symm, h.2.2, h.2.1⟩) Or.symm

namespace Triangle

variable (h : Equiv.Perm (Fin 3)) (a b c : Bool) {R : Type} [CommRing R]

/-- The order of the crossings in the source brings no sign at the normal state. -/
theorem orderSign_normalState :
    let dis := fun k => normalState h a b c k == decide ((moveSide h a b c false).1.sign k = 1)
    orderSign (moveSide h a b c false).2 dis * orderSign (moveSide h a b c true).2 dis = 1 := by
  revert h a b c
  decide +kernel

/-- The coefficient at the normal state is `ω ^ 2` in a disoriented layer and `1` in an oriented
one. -/
theorem normalCoefficient_eq (ω : Rˣ) :
    normalCoefficient h a b c ω = if IsDisorientedLayer h a b c then (ω : R) ^ 2 else 1 := by
  rw [normalCoefficient, orderSign_normalState, Int.cast_one, one_mul, endCoefficient]
  split_ifs <;> simp_all [lowestCoefficient]

/-- The coefficient at `ω⁻¹` is inverse to that at `ω`. -/
theorem normalCoefficient_inv_mul (ω : Rˣ) :
    normalCoefficient h a b c ω⁻¹ * normalCoefficient h a b c ω = 1 := by
  rw [normalCoefficient_eq, normalCoefficient_eq]
  split_ifs
  · rw [← mul_pow, Units.inv_mul, one_pow]
  · exact one_mul 1

/-- The arcs and the number of loops of a smoothing of the triangle are those of its model. -/
private theorem smoothing_model (v : Fin 3 → Bool) :
    (∀ q, ((TangleDiagram.triangle h).smoothing v).pair q =
      (triModelL ((TangleDiagram.triangle h).overState v)).pair q) ∧
    Fintype.card ((TangleDiagram.triangle h).smoothing v).Loop =
      Fintype.card (triModelL ((TangleDiagram.triangle h).overState v)).Loop := by
  rw [(TangleDiagram.triangle h).smoothing_eq_overState v]
  exact triModelL_isTriModel _

/-- The arcs and the number of loops of a smoothing of the triangle after the move are those of
its model. -/
private theorem smoothing_model' (v : Fin 3 → Bool) :
    (∀ q, ((TangleDiagram.triangle' h).smoothing v).pair q =
      (triModelR ((TangleDiagram.triangle' h).overState v)).pair q) ∧
    Fintype.card ((TangleDiagram.triangle' h).smoothing v).Loop =
      Fintype.card (triModelR ((TangleDiagram.triangle' h).overState v)).Loop := by
  rw [(TangleDiagram.triangle' h).smoothing_eq_overState v]
  exact triModelR_isTriModel _

/-- A state of the retract has no circle. -/
theorem isEmpty_loop_of_isRetractState {v : Fin 3 → Bool} (hv : IsRetractState h v) :
    IsEmpty ((triangle h a b c).smoothing v).Loop := by
  have key : ∀ h : Equiv.Perm (Fin 3), ∀ v : Fin 3 → Bool, IsRetractState h v →
      Fintype.card (triModelL ((TangleDiagram.triangle h).overState v)).Loop = 0 := by
    unfold IsRetractState IsOrthogonal straightState apex
    decide +kernel
  exact Fintype.card_eq_zero_iff.1 ((smoothing_model h v).2.trans (key h v hv))

/-- A state of the retract and a state to which it slides show one picture, or only the latter
has a circle. -/
theorem picturesMeet_slide {v w : Fin 3 → Bool} (hv : IsRetractState h v) (hw : SlidesTo h v w) :
    PicturesMeet (triangle h a b c) (triangle' h a b c) v w := by
  have key : ∀ h : Equiv.Perm (Fin 3), ∀ v w : Fin 3 → Bool, IsRetractState h v → SlidesTo h v w →
      (∀ q, (triModelL ((TangleDiagram.triangle h).overState v)).pair q =
        (triModelR ((TangleDiagram.triangle' h).overState w)).pair q) ∨
        Fintype.card (triModelR ((TangleDiagram.triangle' h).overState w)).Loop ≠ 0 := by
    unfold IsRetractState IsOrthogonal SlidesTo slideState straightState apex
    decide +kernel
  have he := isEmpty_loop_of_isRetractState h a b c hv
  by_cases hl : Nonempty ((triangle' h a b c).smoothing w).Loop
  · exact .inr (.inr ⟨hl, not_nonempty_iff.2 he⟩)
  · refine .inl ⟨funext fun q => ?_, he, not_nonempty_iff.1 hl⟩
    refine ((smoothing_model h v).1 q).trans (((key h v w hv hw).resolve_right fun hc => ?_) q
      |>.trans ((smoothing_model' h w).1 q).symm)
    rw [← (smoothing_model' h w).2] at hc
    exact hl (Fintype.card_pos_iff.1 (Nat.pos_of_ne_zero hc))

/-- A state of the retract is included in no other state of the retract. -/
theorem eq_of_includesTo {v w : Fin 3 → Bool} (hw : IncludesTo h v w) (hk : IsRetractState h w) :
    w = v := by
  have key : ∀ h : Equiv.Perm (Fin 3), ¬IsRetractState h (triangleCircle (heights h)) := by
    unfold IsRetractState IsOrthogonal straightState apex
    decide +kernel
  rcases hw with rfl | ⟨-, rfl⟩
  · rfl
  · exact absurd hk (key h)

end Triangle

/-- Where `ω ^ 2 = -1` the entries back after the slide take the same coefficient. -/
theorem isSlideCoefficient_inv {R : Type} [CommRing R] {ω : Rˣ} (hω : (ω : R) ^ 2 = -1)
    (h : Equiv.Perm (Fin 3)) (a b c : Bool) :
    IsSlideCoefficient h a b c ω⁻¹ = IsSlideCoefficient h a b c ω := by
  have hinv : ((ω⁻¹ : Rˣ) : R) ^ 2 = (ω : R) ^ 2 :=
    calc ((ω⁻¹ : Rˣ) : R) ^ 2
        = ((ω⁻¹ : Rˣ) : R) ^ 2 * ((ω : R) ^ 2 * (ω : R) ^ 2) := by rw [hω]; ring
      _ = (((ω⁻¹ : Rˣ) : R) * ω) ^ 2 * (ω : R) ^ 2 := by ring
      _ = (ω : R) ^ 2 := by rw [Units.inv_mul, one_pow, one_mul]
  unfold IsSlideCoefficient
  simp only [Triangle.normalCoefficient_eq, hinv]

variable {R : Type} [CommRing R] {ω : Rˣ} {d : ℕ} {ss : Fin d → List Bool} {s₀ : List Bool}
  {D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString s₀ ss) []}
  {L L' : OrientedTangleDiagram s₀} {T : ∀ j, OrientedTangleDiagram (ss j)}
  {m : ℕ} {J : D.PieceRegion (withActive L T) → Fin m}
  {ν : Fin (Fintype.card (D.SeamLoop (withActive L T))) ≃ D.SeamLoop (withActive L T)}
  {hJ : D.IsRegionGluing (withActive L T) J}
  {m' : ℕ} {J' : D.PieceRegion (withActive L' T) → Fin m'}
  {ν' : Fin (Fintype.card (D.SeamLoop (withActive L' T))) ≃ D.SeamLoop (withActive L' T)}
  {hJ' : D.IsRegionGluing (withActive L' T) J'}

variable (D T J ν hJ J' ν' hJ') in
/-- The morphism is, with coefficient one, a surface with minimal seams that the two states span:
they agree outside the hole, where the surface is the product, and in the hole it is the surface of
genus zero that the two smoothed pictures glued at the ends of the disk span, with seams `mate` that
stay on their strands, and of degree zero. -/
def IsSpannedWithMinimalSeams (a : Fin (D.composite (withActive L T) J ν hJ).numCrossings → Bool)
    (a' : Fin (D.composite (withActive L' T) J' ν' hJ').numCrossings → Bool)
    (y : stateObject R ω (D.composite (withActive L T) J ν hJ) a ⟶
      stateObject R ω (D.composite (withActive L' T) J' ν' hJ') a') : Prop :=
  AgreesOutside L L' T a a' ∧
    ∃ mate, (StaysOnStrands L L' (holeState L T a) (holeState L' T a') mate ∧
      ∃ hm : IsSeamPairing (Diagram.PD.stateMate (actMate D T J ν hJ J' ν' hJ' mate
          (a := a) (a' := a'))),
        (Diagram.PD.stateSurface hm
          (ActJoin D T J ν hJ J' ν' hJ' fun _ _ => False)).eulerChar = 0) ∧
      ∃ hm : IsSeamPairing (Diagram.PD.stateMate (actMate D T J ν hJ J' ν' hJ' mate)),
        y = DisCob.ofSurface
          (Diagram.PD.stateSurface hm (ActJoin D T J ν hJ J' ν' hJ' fun _ _ => False))

variable (D T J ν hJ J' ν' hJ') in
/-- An entry that follows the rule `step` on the states in the hole: a multiple, by a coefficient
that the rule allows, of a surface with minimal seams that the states span, or zero where there is
none. -/
def IsRuledMultiple (step : L.State → L'.State → R → Prop)
    (a : Fin (D.composite (withActive L T) J ν hJ).numCrossings → Bool)
    (a' : Fin (D.composite (withActive L' T) J' ν' hJ').numCrossings → Bool)
    (x : stateObject R ω (D.composite (withActive L T) J ν hJ) a ⟶
      stateObject R ω (D.composite (withActive L' T) J' ν' hJ') a') : Prop :=
  let allowed := fun k y => step (holeState L T a) (holeState L' T a') k ∧
    IsSpannedWithMinimalSeams D T J ν hJ J' ν' hJ' a a' y
  (∃ k y, allowed k y ∧ x = k • y) ∨ ((∀ k y, ¬allowed k y) ∧ x = 0)

/-- States that agree outside the hole and in it are equal. -/
theorem eq_of_agreesOutside {u v : Fin (∑ j, (withActive L T j).numCrossings) → Bool}
    (ho : AgreesOutside L L T u v) (hi : holeState L T v = holeState L T u) : v = u := by
  funext x
  obtain ⟨y, rfl⟩ := (holeCrossing L T).symm.surjective x
  rcases y with y | y
  · exact congrFun hi y
  · exact (ho y).symm

/-- Between different states of which the rule only lets equal ones meet, zero is the one
multiple. -/
theorem isRuledMultiple_iff_eq_zero {step : L.State → L.State → R → Prop}
    {u v : Fin (D.composite (withActive L T) J ν hJ).numCrossings → Bool} (hne : v ≠ u)
    (hstep : ∀ k, step (holeState L T u) (holeState L T v) k → holeState L T v = holeState L T u)
    {x : stateObject R ω (D.composite (withActive L T) J ν hJ) u ⟶
      stateObject R ω (D.composite (withActive L T) J ν hJ) v} :
    IsRuledMultiple D T J ν hJ J ν hJ step u v x ↔ x = 0 :=
  have hno : ∀ k y, ¬(step (holeState L T u) (holeState L T v) k ∧
      IsSpannedWithMinimalSeams (R := R) (ω := ω) D T J ν hJ J ν hJ u v y) :=
    fun k _ hy => hne (eq_of_agreesOutside hy.2.1 (hstep k hy.1))
  ⟨fun hx => hx.elim (fun ⟨k, y, hk, _⟩ => absurd hk (hno k y)) (·.2), fun hx => .inr ⟨hno, hx⟩⟩

section Retract

variable {C : Type*} [Category C] [Preadditive C] {S S' : Type} [Fintype S] [Fintype S']
  {A : S → C} {B : S' → C} {f : ∀ v w, A v ⟶ B w} {d : ∀ v z, A v ⟶ A z} {kept : S → Prop}

open Classical in
/-- A sum over the kept states against entries that are the identity there. -/
private theorem sum_kept_comp {u : S} (hu : kept u) {δ : ∀ u₁, A u ⟶ A u₁}
    (h1 : δ u = 𝟙 _) (h0 : ∀ u₁, kept u₁ → u₁ ≠ u → δ u₁ = 0) {Z : C} (y : ∀ u₁, A u₁ ⟶ Z) :
    ∑ u₁ ∈ Finset.univ.filter kept, δ u₁ ≫ y u₁ = y u := by
  refine (Finset.sum_eq_single u (fun u₁ hm hne => ?_) fun hn => ?_).trans
    (by rw [h1, Category.id_comp])
  · rw [h0 u₁ (Finset.mem_filter.1 hm).2 hne, Limits.zero_comp]
  · exact absurd (Finset.mem_filter.2 ⟨Finset.mem_univ _, hu⟩) hn

open Classical in
/-- A sum over the kept states of entries against those that are the identity there. -/
private theorem sum_comp_kept {u : S} (hu : kept u) {δ : ∀ u₁, A u₁ ⟶ A u}
    (h1 : δ u = 𝟙 _) (h0 : ∀ u₁, kept u₁ → u₁ ≠ u → δ u₁ = 0) {Z : C} (y : ∀ u₁, Z ⟶ A u₁) :
    ∑ u₁ ∈ Finset.univ.filter kept, y u₁ ≫ δ u₁ = y u := by
  refine (Finset.sum_eq_single u (fun u₁ hm hne => ?_) fun hn => ?_).trans
    (by rw [h1, Category.comp_id])
  · rw [h0 u₁ (Finset.mem_filter.1 hm).2 hne, Limits.comp_zero]
  · exact absurd (Finset.mem_filter.2 ⟨Finset.mem_univ _, hu⟩) hn

variable {homA : (∀ v z, A v ⟶ A z) → Prop} {homB : (∀ w z, B w ⟶ B z) → Prop}
  {d' : ∀ w z, B w ⟶ B z}

omit [Fintype S'] in
open Classical in
/-- A map through an inclusion that it carries to `g'` and that a map homotopic to the identity
fixes, with no correction between kept states, simplifies and then includes. -/
theorem SimplifiesThenIncludes.of_fixes {own : ∀ u v, (A u ⟶ A v) → Prop}
    {slide : ∀ u w, (A u ⟶ B w) → Prop}
    (hzero : ∀ u v x, kept u → kept v → v ≠ u → own u v x → x = 0)
    {g : ∀ u v, A u ⟶ A v} {p : ∀ v u, A v ⟶ A u} {g' : ∀ u w, A u ⟶ B w}
    (hr : homA fun v z => ∑ u ∈ Finset.univ.filter kept, p v u ≫ g u z)
    (hf : ∀ v w, f v w = ∑ u ∈ Finset.univ.filter kept, p v u ≫ g' u w)
    (hg : ∀ u, kept u → g u u = 𝟙 _ ∧ (∀ v, v ≠ u → own u v (g u v)) ∧ (∀ w, slide u w (g' u w)) ∧
      (∀ z, ∑ v, g u v ≫ ∑ u₁ ∈ Finset.univ.filter kept, p v u₁ ≫ g u₁ z = g u z) ∧
      ∀ z, ∑ v, g u v ≫ d v z =
        ∑ u₁ ∈ Finset.univ.filter kept, (∑ v, g u v ≫ d v u₁) ≫ g u₁ z) :
    SimplifiesThenIncludes f d kept own slide homA := by
  refine ⟨g, p, g', ⟨hr, fun u hu => ⟨(hg u hu).1, fun v hne => ?_, fun u₁ hu₁ => ?_,
    (hg u hu).2.2.2.2⟩⟩, fun u w hu => (hg u hu).2.2.1 w, hf⟩
  · split_ifs with hv
    · exact hzero u v _ hu hv hne ((hg u hu).2.1 v hne)
    · exact (hg u hu).2.1 v hne
  · refine Eq.trans (Finset.sum_congr rfl fun v _ => congrArg (g u v ≫ ·) ?_)
      ((hg u hu).2.2.2.1 u₁)
    exact (sum_comp_kept hu₁ (δ := fun z => g z u₁) (hg u₁ hu₁).1
      (fun z hz hne => hzero z u₁ _ hz hu₁ hne.symm ((hg z hz).2.1 u₁ hne.symm)) (p v)).symm

omit [Fintype S'] in
open Classical in
/-- A map that simplifies and then includes carries the inclusion to the one after it, and
simplifying fixes the inclusion. -/
theorem SimplifiesThenIncludes.exists_fixes {own : ∀ u v, (A u ⟶ A v) → Prop}
    {slide : ∀ u w, (A u ⟶ B w) → Prop}
    (hc : SimplifiesThenIncludes f d kept own slide homA) :
    ∃ (g : ∀ u v, A u ⟶ A v) (p : ∀ v u, A v ⟶ A u) (g' : ∀ u w, A u ⟶ B w),
      let r := fun v z => ∑ u ∈ Finset.univ.filter kept, p v u ≫ g u z
      homA r ∧ (∀ v w, f v w = ∑ u ∈ Finset.univ.filter kept, p v u ≫ g' u w) ∧
      ∀ u, kept u → g u u = 𝟙 _ ∧ (∀ v, v ≠ u → if kept v then g u v = 0 else own u v (g u v)) ∧
        (∀ w, slide u w (g' u w)) ∧ (∀ w, ∑ v, g u v ≫ f v w = g' u w) ∧
        (∀ z, ∑ v, g u v ≫ r v z = g u z) ∧ ∀ z, ∑ v, g u v ≫ d v z =
          ∑ u₁ ∈ Finset.univ.filter kept, (∑ v, g u v ≫ d v u₁) ≫ g u₁ z := by
  obtain ⟨g, p, g', ⟨hr, hg⟩, hs, hf⟩ := hc
  have hfix : ∀ u, kept u → ∀ {Z : C} (y : ∀ u₁, A u₁ ⟶ Z),
      ∑ v, g u v ≫ ∑ u₁ ∈ Finset.univ.filter kept, p v u₁ ≫ y u₁ = y u := fun u hu Z y => by
    simp only [Preadditive.comp_sum]
    rw [Finset.sum_comm]
    simp only [← Category.assoc, ← Preadditive.sum_comp]
    refine Eq.trans (Finset.sum_congr rfl fun u₁ hm => ?_) (sum_kept_comp hu (hg u hu).1
      (fun u₁ hu₁ hne => by simpa [hu₁] using (hg u hu).2.1 u₁ hne) y)
    rw [(hg u hu).2.2.1 u₁ (Finset.mem_filter.1 hm).2]
  refine ⟨g, p, g', hr, hf, fun u hu => ⟨(hg u hu).1, (hg u hu).2.1, fun w => hs u w hu,
    fun w => ?_, fun z => hfix u hu (g · z), (hg u hu).2.2.2⟩⟩
  simp only [hf]
  exact hfix u hu (g' · w)

open Classical in
/-- A map after a projection that it carries back, with an unsimplification that fixes the
projection after it and no correction between kept states, projects and then unsimplifies. -/
theorem ProjectsThenUnsimplifies.of_fixes {own : ∀ v u, (A v ⟶ A u) → Prop}
    {slide : ∀ w u, (B w ⟶ A u) → Prop}
    (hzero : ∀ v u x, kept u → kept v → v ≠ u → own v u x → x = 0)
    {g : ∀ v u, A v ⟶ A u} {i : ∀ u w, A u ⟶ B w} {g' : ∀ w u, B w ⟶ A u}
    (hr : homB fun w z => ∑ u ∈ Finset.univ.filter kept, g' w u ≫ i u z)
    (hf : ∀ v z, f v z = ∑ u ∈ Finset.univ.filter kept, g v u ≫ i u z)
    (hg : ∀ u, kept u → g u u = 𝟙 _ ∧ (∀ v, v ≠ u → own v u (g v u)) ∧ (∀ w, slide w u (g' w u)) ∧
      (∀ v, ∑ w, f v w ≫ g' w u = g v u) ∧
      (∀ v, ∑ z, d v z ≫ g z u =
        ∑ u₁ ∈ Finset.univ.filter kept, g v u₁ ≫ ∑ z, d u₁ z ≫ g z u) ∧
      ∀ w, ∑ z, d' w z ≫ g' z u =
        ∑ u₁ ∈ Finset.univ.filter kept, g' w u₁ ≫ ∑ z, d u₁ z ≫ g z u) :
    ProjectsThenUnsimplifies f d d' kept own slide homB := by
  refine ⟨g, i, g', fun u hu => ⟨(hg u hu).1, fun v hne => ?_, (hg u hu).2.2.2.2.1⟩,
    ⟨hr, fun u hu => ⟨fun u₁ hu₁ => ?_, (hg u hu).2.2.2.2.2⟩⟩,
    fun w u hu => (hg u hu).2.2.1 w, hf⟩
  · split_ifs with hv
    · exact hzero v u _ hu hv hne ((hg u hu).2.1 v hne)
    · exact (hg u hu).2.1 v hne
  · refine Eq.trans (Finset.sum_congr rfl fun w _ => congrArg (· ≫ g' w u) ?_)
      ((hg u hu).2.2.2.1 u₁)
    rw [hf]
    exact (sum_kept_comp hu₁ (δ := g u₁) (hg u₁ hu₁).1
      (fun z hz hne => hzero u₁ z _ hz hu₁ hne.symm ((hg z hz).2.1 u₁ hne.symm)) (i · w)).symm

open Classical in
/-- A map that projects and then unsimplifies is carried back to the projection, which the
unsimplification fixes. -/
theorem ProjectsThenUnsimplifies.exists_fixes {own : ∀ v u, (A v ⟶ A u) → Prop}
    {slide : ∀ w u, (B w ⟶ A u) → Prop}
    (hc : ProjectsThenUnsimplifies f d d' kept own slide homB) :
    ∃ (g : ∀ v u, A v ⟶ A u) (i : ∀ u w, A u ⟶ B w) (g' : ∀ w u, B w ⟶ A u),
      let r := fun w z => ∑ u ∈ Finset.univ.filter kept, g' w u ≫ i u z
      homB r ∧ (∀ v z, f v z = ∑ u ∈ Finset.univ.filter kept, g v u ≫ i u z) ∧
      ∀ u, kept u → g u u = 𝟙 _ ∧ (∀ v, v ≠ u → if kept v then g v u = 0 else own v u (g v u)) ∧
        (∀ w, slide w u (g' w u)) ∧ (∀ v, ∑ w, f v w ≫ g' w u = g v u) ∧
        (∀ w, ∑ z, r w z ≫ g' z u = g' w u) ∧
        (∀ v, ∑ z, d v z ≫ g z u =
          ∑ u₁ ∈ Finset.univ.filter kept, g v u₁ ≫ ∑ z, d u₁ z ≫ g z u) ∧
        ∀ w, ∑ z, d' w z ≫ g' z u =
          ∑ u₁ ∈ Finset.univ.filter kept, g' w u₁ ≫ ∑ z, d u₁ z ≫ g z u := by
  obtain ⟨g, i, g', hg, ⟨hr, hi⟩, hs, hf⟩ := hc
  have hfix : ∀ u, kept u → ∀ {Z : C} (y : ∀ u₁, Z ⟶ A u₁),
      ∑ w, (∑ u₁ ∈ Finset.univ.filter kept, y u₁ ≫ i u₁ w) ≫ g' w u = y u := fun u hu Z y => by
    simp only [Preadditive.sum_comp]
    rw [Finset.sum_comm]
    simp only [Category.assoc, ← Preadditive.comp_sum]
    refine Eq.trans (Finset.sum_congr rfl fun u₁ hm => ?_) (sum_comp_kept hu (hg u hu).1
      (fun u₁ hu₁ hne => by simpa [hu₁] using (hg u hu).2.1 u₁ hne) y)
    rw [(hi u hu).1 u₁ (Finset.mem_filter.1 hm).2]
  refine ⟨g, i, g', hr, hf, fun u hu => ⟨(hg u hu).1, (hg u hu).2.1, fun w => hs w u hu,
    fun v => ?_, fun w => hfix u hu (g' w), (hg u hu).2.2, (hi u hu).2⟩⟩
  simp only [hf]
  exact hfix u hu (g v)

end Retract

end ClarkMorrisonWalker
