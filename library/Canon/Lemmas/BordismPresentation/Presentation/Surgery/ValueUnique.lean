/-
Uniqueness and additivity of the values of Morse functions.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Surgery.PartUnique
import Canon.Lemmas.BordismPresentation.Presentation.Surgery.ValueTransport

/-!
# Uniqueness and additivity of values

A Morse function has at most one value under rules of surgery, and across every cut at a regular
level, with critical points on both sides or not, its value is the composite of those of the two
parts.  Both are proved together by induction on the number of critical points: two cuts are
compared through the cut at both levels.

## Main results

* `BordismPresentation.Surgery.Rules.HasValue.unique`: uniqueness.
* `BordismPresentation.Surgery.Rules.HasValue.comp`: additivity.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter CategoryTheory BordismB

noncomputable section

namespace BordismPresentation

/-- The critical points of a part are in number those of the function between the levels. -/
theorem IsPart.ncard_criticalPoints {m : ℕ} {M N A B : ClosedOrientedManifold m}
    {W : BordismB M N} {f : W.carrier → ℝ} {c d : ℝ} {V : BordismB A B} {j : V.carrier → W.carrier}
    (h : IsPart W f c d V j) {a b : ℝ} (hf : IsMorseFunctionOn W f a b) :
    {v | Manifold.IsCriticalPoint (𝓡∂ (m + 1)) (f ∘ j) v}.ncard =
      {x | Manifold.IsCriticalPoint (𝓡∂ (m + 1)) f x ∧ f x ∈ Icc c d}.ncard := by
  rw [← h.image_criticalPoints hf, ncard_image_of_injective _ h.injective]

namespace Surgery.Rules

universe v u

variable {D : Type u} [Category.{v} D] {R : Rules D}
  {L M K K' : ClosedOrientedManifold 2} {W : BordismB L M} {f : W.carrier → ℝ} {a b c d : ℝ}
  {v : R.obj L ⟶ R.obj M}

/-- Without critical points the value is that of the diffeomorphism. -/
theorem HasValue.eq_map (hv : R.HasValue W f a b v)
    (hC : {x | Manifold.IsCriticalPoint (𝓡∂ (2 + 1)) f x} = ∅) :
    ∃ hx, v = R.map (Hom.mk W : L ⟶ M) hx := by
  cases hv with
  | regular h hC' hx => exact ⟨hx, rfl⟩
  | single h hC' => exact absurd (hC'.symm.trans hC) (singleton_ne_empty _)
  | cut h hcut hne₁ =>
    obtain ⟨w, hw⟩ := hne₁
    exact absurd ((hcut.criticalPoints_eq h).ge (Or.inl (mem_image_of_mem _ hw)))
      (eq_empty_iff_forall_notMem.1 hC _)

/-- With one critical point the value is that of the piece. -/
theorem HasValue.exists_piece (hv : R.HasValue W f a b v) {p : W.carrier}
    (hC : {x | Manifold.IsCriticalPoint (𝓡∂ (2 + 1)) f x} = {p}) :
    ∃ P : Piece (Hom.mk W : L ⟶ M), IsSlabPiece W f p P ∧ v = R.el P := by
  cases hv with
  | regular h hC' => exact absurd (hC.symm.trans hC') (singleton_ne_empty _)
  | @single _ _ _ _ _ _ h q hC' P hP =>
    obtain rfl : q = p := singleton_eq_singleton_iff.1 (hC'.symm.trans hC)
    exact ⟨P, hP, rfl⟩
  | cut h hcut hne₁ hne₂ =>
    have hn := hcut.ncard_eq h
    rw [hC, ncard_singleton] at hn
    have h₁ := hne₁.ncard_pos (hcut.isPart_left.isMorseFunctionOn h).1.finite_criticalPoints
    have h₂ := hne₂.ncard_pos (hcut.isPart_right.isMorseFunctionOn h).1.finite_criticalPoints
    omega

variable (R) in
/-- With one critical point, which lies above a level, the value of the piece is that of the
regular part below the level and of the piece above it. -/
theorem el_eq_map_comp_el (h : IsMorseFunctionOn W f a b) {p : W.carrier}
    (hC : {x | Manifold.IsCriticalPoint (𝓡∂ (2 + 1)) f x} = {p}) {W₁ : BordismB L K}
    {W₂ : BordismB K M} {j₁ : W₁.carrier → W.carrier} {j₂ : W₂.carrier → W.carrier}
    (hcut : IsCut W f a c b W₁ W₂ j₁ j₂) {q : W₂.carrier} (hq : j₂ q = p)
    {P : Piece (Hom.mk W : L ⟶ M)} (hP : IsSlabPiece W f p P)
    {Q : Piece (Hom.mk W₂ : K ⟶ M)} (hQ : IsSlabPiece W₂ (f ∘ j₂) q Q)
    (hx : Generation.diffeoClasses 2 (Hom.mk W₁ : L ⟶ K)) :
    R.el P = R.map _ hx ≫ R.el Q := by
  subst hq
  obtain ⟨g, hg, hW₁⟩ := id hx
  have hp : Manifold.IsCriticalPoint (𝓡∂ (2 + 1)) f (j₂ q) := hC.ge (mem_singleton _)
  have hcp : c < f (j₂ q) := lt_of_le_of_ne (hcut.isPart_right.apply_mem_Icc q).1
    (hcut.apply_ne h hp).symm
  have hjd : MDifferentiableAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) j₂ q :=
    (hcut.isPart_right.contMDiff q).mdifferentiableAt (by simp)
  let J₁ : C(W₁.carrier, W.carrier) := ⟨j₁, hcut.isPart_left.contMDiff.continuous⟩
  let J₂ : C(W₂.carrier, W.carrier) := ⟨j₂, hcut.isPart_right.contMDiff.continuous⟩
  obtain ⟨H⟩ := exists_homotopy_ends_of_mk_eq_ofDiffeo g hg hW₁
  have hsame : ∀ γ : C(Circle, K.carrier), SameCircleOn {x | -f (j₂ q) < -f x}
      (J₂.comp (W₂.inEnd.comp γ))
      (W.inEnd.comp ((g.symm.toHomeomorph : C(K.carrier, L.carrier)).comp γ)) := fun γ => by
    let S := {x | -f (j₂ q) < -f x}
    let J : C(W₁.carrier, S) := ⟨fun w => ⟨j₁ w, show -f (j₂ q) < -f (j₁ w) by
      linarith [(hcut.isPart_left.apply_mem_Icc w).2]⟩, J₁.continuous.subtype_mk _⟩
    let γ' := (g.symm.toHomeomorph : C(K.carrier, L.carrier)).comp γ
    refine ⟨(J.comp (W₁.outEnd.comp (g.toHomeomorph : C(L.carrier, K.carrier)))).comp γ',
      (J.comp W₁.inEnd).comp γ', fun u => ?_, fun u => hcut.apply_inEnd (γ' u), .inl ?_⟩
    · show j₁ (W₁.outEnd (g (g.symm (γ u)))) = j₂ (W₂.inEnd (γ u))
      rw [g.apply_symm_apply, hcut.seam]
    · exact (((ContinuousMap.Homotopic.refl J).comp ⟨H⟩).comp
        (ContinuousMap.Homotopic.refl γ')).symm
  have hnat := R.el_natural h hC hP g.symm (preserves_symm g hg)
    (Diffeomorph.refl (𝓡 2) M.carrier ∞) (preserves_refl M) (Q := Q) ?_
    (hQ.hasIndexAt.comp hjd J₂.continuous)
    (fun γ hγ => ((hQ.inCircle γ hγ).comp (F := fun x => -f x) J₂ hjd).of_sameCircleOn (hsame γ))
    fun γ hγ => ?_
  · rw [R.map_ofDiffeo_refl, Category.comp_id] at hnat
    rw [hnat, ← Category.assoc, R.map_congr hW₁ hx (Generation.diffeoClasses.ofDiffeo g hg),
      R.map_comp_map_symm g hg, Category.id_comp]
  · show ((Hom.mk W₂ : K ⟶ M) ≫ Hom.ofDiffeo (Diffeomorph.refl (𝓡 2) M.carrier ∞) _ : K ⟶ M) =
      (Hom.ofDiffeo g.symm (preserves_symm g hg) : K ⟶ L) ≫ (Hom.mk W : L ⟶ M)
    rw [Hom.ofDiffeo_refl]
    refine (Category.comp_id _).trans ?_
    have e : ((Hom.ofDiffeo g.symm (preserves_symm g hg) : K ⟶ L) ≫
        (Hom.ofDiffeo g hg : L ⟶ K) : K ⟶ K) = 𝟙 K := by
      refine (Hom.ofDiffeo_comp_ofDiffeo g.symm _ g hg).trans
        (Eq.trans ?_ (Hom.ofDiffeo_refl K))
      congr 1
      exact g.symm_trans_self
    rw [← (show ((Hom.mk W₁ : L ⟶ K) ≫ (Hom.mk W₂ : K ⟶ M) : L ⟶ M) = Hom.mk W from
      hcut.mk_comp_mk), hW₁, ← Category.assoc, e, Category.id_comp]
  · have h1 := (hQ.outCircle γ hγ).comp J₂ hjd
    rwa [show J₂.comp (W₂.outEnd.comp γ) = W.outEnd.comp
        (((Diffeomorph.refl (𝓡 2) M.carrier ∞).toHomeomorph : C(M.carrier, M.carrier)).comp γ) from
      ContinuousMap.ext fun u => hcut.apply_outEnd (γ u)] at h1

variable (R) in
/-- With one critical point, which lies below a level, the value of the piece is that of the
piece below the level and of the regular part above it. -/
theorem el_eq_el_comp_map (h : IsMorseFunctionOn W f a b) {p : W.carrier}
    (hC : {x | Manifold.IsCriticalPoint (𝓡∂ (2 + 1)) f x} = {p}) {W₁ : BordismB L K}
    {W₂ : BordismB K M} {j₁ : W₁.carrier → W.carrier} {j₂ : W₂.carrier → W.carrier}
    (hcut : IsCut W f a c b W₁ W₂ j₁ j₂) {q : W₁.carrier} (hq : j₁ q = p)
    {P : Piece (Hom.mk W : L ⟶ M)} (hP : IsSlabPiece W f p P)
    {Q : Piece (Hom.mk W₁ : L ⟶ K)} (hQ : IsSlabPiece W₁ (f ∘ j₁) q Q)
    (hx : Generation.diffeoClasses 2 (Hom.mk W₂ : K ⟶ M)) :
    R.el P = R.el Q ≫ R.map _ hx := by
  subst hq
  obtain ⟨g, hg, hW₂⟩ := id hx
  have hp : Manifold.IsCriticalPoint (𝓡∂ (2 + 1)) f (j₁ q) := hC.ge (mem_singleton _)
  have hcp : f (j₁ q) < c := lt_of_le_of_ne (hcut.isPart_left.apply_mem_Icc q).2
    (hcut.apply_ne h hp)
  have hjd : MDifferentiableAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) j₁ q :=
    (hcut.isPart_left.contMDiff q).mdifferentiableAt (by simp)
  let J₁ : C(W₁.carrier, W.carrier) := ⟨j₁, hcut.isPart_left.contMDiff.continuous⟩
  let J₂ : C(W₂.carrier, W.carrier) := ⟨j₂, hcut.isPart_right.contMDiff.continuous⟩
  obtain ⟨H⟩ := exists_homotopy_ends_of_mk_eq_ofDiffeo g hg hW₂
  have hsame : ∀ γ : C(Circle, K.carrier), SameCircleOn {x | f (j₁ q) < f x}
      (J₁.comp (W₁.outEnd.comp γ))
      (W.outEnd.comp ((g.toHomeomorph : C(K.carrier, M.carrier)).comp γ)) := fun γ => by
    let S := {x | f (j₁ q) < f x}
    let J : C(W₂.carrier, S) := ⟨fun w => ⟨j₂ w, show f (j₁ q) < f (j₂ w) by
      linarith [(hcut.isPart_right.apply_mem_Icc w).1]⟩, J₂.continuous.subtype_mk _⟩
    refine ⟨(J.comp W₂.inEnd).comp γ,
      (J.comp (W₂.outEnd.comp (g.toHomeomorph : C(K.carrier, M.carrier)))).comp γ,
      fun u => (hcut.seam (γ u)).symm, fun u => hcut.apply_outEnd (g (γ u)), .inl ?_⟩
    exact ((ContinuousMap.Homotopic.refl J).comp ⟨H⟩).comp (ContinuousMap.Homotopic.refl γ)
  have hnat := R.el_natural h hC hP (Diffeomorph.refl (𝓡 2) L.carrier ∞) (preserves_refl L)
    g hg (Q := Q) ?_ (hQ.hasIndexAt.comp hjd J₁.continuous) (fun γ hγ => ?_)
    fun γ hγ => ((hQ.outCircle γ hγ).comp J₁ hjd).of_sameCircleOn (hsame γ)
  · rw [R.map_ofDiffeo_refl, Category.id_comp] at hnat
    rw [R.map_congr hW₂ hx (Generation.diffeoClasses.ofDiffeo g hg), hnat]
  · show ((Hom.mk W₁ : L ⟶ K) ≫ (Hom.ofDiffeo g hg : K ⟶ M) : L ⟶ M) =
      (Hom.ofDiffeo (Diffeomorph.refl (𝓡 2) L.carrier ∞) (preserves_refl L) : L ⟶ L) ≫
        (Hom.mk W : L ⟶ M)
    rw [Hom.ofDiffeo_refl]
    refine Eq.trans ?_ (Category.id_comp _).symm
    rw [← hW₂]
    exact hcut.mk_comp_mk
  · have h1 := (hQ.inCircle γ hγ).comp (F := fun x => -f x) J₁ hjd
    rwa [show J₁.comp (W₁.inEnd.comp γ) = W.inEnd.comp
        (((Diffeomorph.refl (𝓡 2) L.carrier ∞).toHomeomorph : C(L.carrier, L.carrier)).comp γ) from
      ContinuousMap.ext fun u => hcut.apply_inEnd (γ u)] at h1

/-- Values of two parts between the same levels differ by those of diffeomorphisms of the ends. -/
theorem exists_compare (h : IsMorseFunctionOn W f a b) {A B A' B' : ClosedOrientedManifold 2}
    {V : BordismB A B} {j : V.carrier → W.carrier} {V' : BordismB A' B'}
    {j' : V'.carrier → W.carrier} (hV : IsPart W f c d V j) (hV' : IsPart W f c d V' j')
    {u : R.obj A ⟶ R.obj B} {u' : R.obj A' ⟶ R.obj B'} (hu : R.HasValue V (f ∘ j) c d u)
    (hu' : R.HasValue V' (f ∘ j') c d u')
    (huniq : ∀ w w', R.HasValue V' (f ∘ j') c d w → R.HasValue V' (f ∘ j') c d w' → w = w') :
    ∃ (gA : A.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ A'.carrier)
      (hA : A.orientation.Preserves A'.orientation gA)
      (gB : B.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ B'.carrier)
      (hB : B.orientation.Preserves B'.orientation gB),
      (∀ x, j' (V'.inEnd (gA x)) = j (V.inEnd x)) ∧
      (∀ y, j' (V'.outEnd (gB y)) = j (V.outEnd y)) ∧
      u ≫ R.map _ (Generation.diffeoClasses.ofDiffeo gB hB) =
        R.map _ (Generation.diffeoClasses.ofDiffeo gA hA) ≫ u' := by
  obtain ⟨ψ, gA, hA, gB, hB, hψ, hj, hin, hout, -⟩ := hV.exists_eq hV'
  obtain ⟨w, hw, e⟩ := hu.exists_transport (hV'.isMorseFunctionOn h).1 ψ hψ
    (fun x => congrArg f (hj x)) gA hA gB hB hin hout
  exact ⟨gA, hA, gB, hB, fun x => by rw [← hin, hj], fun y => by rw [← hout, hj],
    huniq _ _ hw hu' ▸ e⟩

/-- Two cuts, the first at a lower level, have the same composite values, when values are unique
for fewer critical points and the values of the two intermediate bordisms add. -/
theorem comp_eq_comp_of_lt {n : ℕ}
    (hU : ∀ {A B : ClosedOrientedManifold 2} {V : BordismB A B} {g : V.carrier → ℝ} {s t : ℝ},
      {x | Manifold.IsCriticalPoint (𝓡∂ (2 + 1)) g x}.ncard < n →
      ∀ w w', R.HasValue V g s t w → R.HasValue V g s t w' → w = w')
    (h : IsMorseFunctionOn W f a b)
    (hinj : InjOn f {x | Manifold.IsCriticalPoint (𝓡∂ (2 + 1)) f x})
    {W₁ : BordismB L K} {W₂ : BordismB K M} {j₁ : W₁.carrier → W.carrier}
    {j₂ : W₂.carrier → W.carrier} (hcut : IsCut W f a c b W₁ W₂ j₁ j₂)
    {Z₁ : BordismB L K'} {Z₂ : BordismB K' M} {i₁ : Z₁.carrier → W.carrier}
    {i₂ : Z₂.carrier → W.carrier} (hcut' : IsCut W f a d b Z₁ Z₂ i₁ i₂) (hcd : c < d)
    {v₁ : R.obj L ⟶ R.obj K} {v₂ : R.obj K ⟶ R.obj M} {z₁ : R.obj L ⟶ R.obj K'}
    {z₂ : R.obj K' ⟶ R.obj M} (hv₁ : R.HasValue W₁ (f ∘ j₁) a c v₁)
    (hz₂ : R.HasValue Z₂ (f ∘ i₂) d b z₂)
    (hn₁ : {x | Manifold.IsCriticalPoint (𝓡∂ (2 + 1)) (f ∘ j₁) x}.ncard < n)
    (hn₂ : {x | Manifold.IsCriticalPoint (𝓡∂ (2 + 1)) (f ∘ i₂) x}.ncard < n)
    (hn₃ : {x | Manifold.IsCriticalPoint (𝓡∂ (2 + 1)) f x ∧ f x ∈ Icc c d}.ncard < n)
    (hA₂ : ∀ {J : ClosedOrientedManifold 2} {Y₁ : BordismB K J} {Y₂ : BordismB J M}
      {k₁ : Y₁.carrier → W₂.carrier} {k₂ : Y₂.carrier → W₂.carrier} {y₁ y₂},
      IsCut W₂ (f ∘ j₂) c d b Y₁ Y₂ k₁ k₂ → R.HasValue Y₁ ((f ∘ j₂) ∘ k₁) c d y₁ →
      R.HasValue Y₂ ((f ∘ j₂) ∘ k₂) d b y₂ → v₂ = y₁ ≫ y₂)
    (hA₁ : ∀ {J : ClosedOrientedManifold 2} {X₁ : BordismB L J} {X₂ : BordismB J K'}
      {l₁ : X₁.carrier → Z₁.carrier} {l₂ : X₂.carrier → Z₁.carrier} {x₁ x₂},
      IsCut Z₁ (f ∘ i₁) a c d X₁ X₂ l₁ l₂ → R.HasValue X₁ ((f ∘ i₁) ∘ l₁) a c x₁ →
      R.HasValue X₂ ((f ∘ i₁) ∘ l₂) c d x₂ → z₁ = x₁ ≫ x₂) :
    v₁ ≫ v₂ = z₁ ≫ z₂ := by
  have injIn : ∀ {A B : ClosedOrientedManifold 2} (V : BordismB A B), Injective V.inEnd :=
    fun V _ _ e => congrArg Prod.snd (V.injective_inCollar e)
  have injOut : ∀ {A B : ClosedOrientedManifold 2} (V : BordismB A B), Injective V.outEnd :=
    fun V _ _ e => congrArg Prod.snd (V.injective_outCollar e)
  obtain ⟨hm₂, hC₂⟩ := hcut.isPart_right.isMorseFunctionOn h
  obtain ⟨hm₁, hC₁⟩ := hcut'.isPart_left.isMorseFunctionOn h
  -- the cut of the upper part at the higher level and of the lower part at the lower level
  obtain ⟨J, Y₁, Y₂, k₁, k₂, hY⟩ := hm₂.exists_isCut hcd hcut'.isPart_right.lt
    fun x hx hxc => hcut'.apply_ne h (hC₂.le hxc) hx
  obtain ⟨J', X₁, X₂, l₁, l₂, hX⟩ := hm₁.exists_isCut hcut.isPart_left.lt hcd
    fun x hx hxc => hcut.apply_ne h (hC₁.le hxc) hx
  have hval : ∀ {A B : ClosedOrientedManifold 2} {V : BordismB A B} {j : V.carrier → W.carrier}
      {s t : ℝ}, IsPart W f s t V j → ∃ w, R.HasValue V (f ∘ j) s t w := fun hj =>
    exists_hasValue R (hj.isMorseFunctionOn h).1 fun x hx y hy e =>
      hj.injective (hinj ((hj.isMorseFunctionOn h).2.le hx) ((hj.isMorseFunctionOn h).2.le hy) e)
  have pY₁ : IsPart W f c d Y₁ (j₂ ∘ k₁) :=
    hcut.isPart_right.comp hY.isPart_left le_rfl hcut'.isPart_right.lt.le
  have pY₂ : IsPart W f d b Y₂ (j₂ ∘ k₂) :=
    hcut.isPart_right.comp hY.isPart_right hcd.le le_rfl
  have pX₁ : IsPart W f a c X₁ (i₁ ∘ l₁) := hcut'.isPart_left.comp hX.isPart_left le_rfl hcd.le
  have pX₂ : IsPart W f c d X₂ (i₁ ∘ l₂) :=
    hcut'.isPart_left.comp hX.isPart_right hcut.isPart_left.lt.le le_rfl
  obtain ⟨y₁, hy₁⟩ := hval pY₁
  obtain ⟨y₂, hy₂⟩ := hval pY₂
  obtain ⟨x₁, hx₁⟩ := hval pX₁
  obtain ⟨x₂, hx₂⟩ := hval pX₂
  rw [hA₂ hY hy₁ hy₂, hA₁ hX hx₁ hx₂]
  obtain ⟨g₀, hg₀, g, hg, e₁, e₁', r₁⟩ := exists_compare h hcut.isPart_left pX₁ hv₁ hx₁
    (hU (by rwa [pX₁.ncard_criticalPoints h, ← hcut.isPart_left.ncard_criticalPoints h]))
  obtain ⟨g', hg', k, hk, e₂, e₂', r₂⟩ := exists_compare h pY₁ pX₂ hy₁ hx₂
    (hU (by rwa [pX₂.ncard_criticalPoints h]))
  obtain ⟨k', hk', k₀, hk₀, e₃, e₃', r₃⟩ := exists_compare h pY₂ hcut'.isPart_right hy₂ hz₂
    (hU hn₂)
  obtain rfl : g₀ = Diffeomorph.refl (𝓡 2) L.carrier ∞ := Diffeomorph.ext fun x =>
    injIn X₁ (pX₁.injective ((e₁ x).trans ((hcut.apply_inEnd x).trans
      (((congrArg i₁ (hX.apply_inEnd x)).trans (hcut'.apply_inEnd x)).symm))))
  obtain rfl : k₀ = Diffeomorph.refl (𝓡 2) M.carrier ∞ := Diffeomorph.ext fun y =>
    injOut Z₂ (hcut'.isPart_right.injective ((e₃' y).trans
      (((congrArg j₂ (hY.apply_outEnd y)).trans (hcut.apply_outEnd y)).trans
        (hcut'.apply_outEnd y).symm)))
  obtain rfl : g' = g := Diffeomorph.ext fun z =>
    injIn X₂ (pX₂.injective ((e₂ z).trans ((congrArg j₂ (hY.apply_inEnd z)).trans
      ((hcut.seam z).symm.trans ((e₁' z).symm.trans (congrArg i₁ (hX.seam (g z))))))))
  obtain rfl : k' = k := Diffeomorph.ext fun z =>
    injIn Z₂ (hcut'.isPart_right.injective ((e₃ z).trans ((congrArg j₂ (hY.seam z)).symm.trans
      ((e₂' z).symm.trans ((congrArg i₁ (hX.apply_outEnd (k z))).trans (hcut'.seam (k z)))))))
  rw [R.map_ofDiffeo_refl] at r₁ r₃
  rw [Category.id_comp] at r₁
  rw [Category.comp_id] at r₃
  rw [r₃, ← r₁, Category.assoc, Category.assoc, ← Category.assoc y₁, r₂, Category.assoc]

/-- Uniqueness and additivity together. -/
theorem unique_and_comp (R : Rules D) (n : ℕ) :
    ∀ {L M : ClosedOrientedManifold 2} {W : BordismB L M} {f : W.carrier → ℝ} {a b : ℝ},
      {x | Manifold.IsCriticalPoint (𝓡∂ (2 + 1)) f x}.ncard = n →
      (∀ w w', R.HasValue W f a b w → R.HasValue W f a b w' → w = w') ∧
      ∀ {K : ClosedOrientedManifold 2} {c : ℝ} {W₁ : BordismB L K} {W₂ : BordismB K M}
        {j₁ : W₁.carrier → W.carrier} {j₂ : W₂.carrier → W.carrier} {v v₁ v₂},
        IsCut W f a c b W₁ W₂ j₁ j₂ → R.HasValue W₁ (f ∘ j₁) a c v₁ →
        R.HasValue W₂ (f ∘ j₂) c b v₂ → R.HasValue W f a b v → v = v₁ ≫ v₂ := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  have hU : ∀ {A B : ClosedOrientedManifold 2} {V : BordismB A B} {g : V.carrier → ℝ} {s t : ℝ},
      {x | Manifold.IsCriticalPoint (𝓡∂ (2 + 1)) g x}.ncard < n →
      ∀ w w', R.HasValue V g s t w → R.HasValue V g s t w' → w = w' :=
    fun hlt => (ih _ hlt rfl).1
  -- two cuts with critical points on all four sides
  have two : ∀ {L M K K' : ClosedOrientedManifold 2} {W : BordismB L M} {f : W.carrier → ℝ}
      {a b c d : ℝ}, {x | Manifold.IsCriticalPoint (𝓡∂ (2 + 1)) f x}.ncard = n →
      IsMorseFunctionOn W f a b → InjOn f {x | Manifold.IsCriticalPoint (𝓡∂ (2 + 1)) f x} →
      ∀ {W₁ : BordismB L K} {W₂ : BordismB K M} {j₁ : W₁.carrier → W.carrier}
        {j₂ : W₂.carrier → W.carrier}, IsCut W f a c b W₁ W₂ j₁ j₂ →
        0 < {x | Manifold.IsCriticalPoint (𝓡∂ (2 + 1)) (f ∘ j₁) x}.ncard →
        0 < {x | Manifold.IsCriticalPoint (𝓡∂ (2 + 1)) (f ∘ j₂) x}.ncard →
      ∀ {Z₁ : BordismB L K'} {Z₂ : BordismB K' M} {i₁ : Z₁.carrier → W.carrier}
        {i₂ : Z₂.carrier → W.carrier}, IsCut W f a d b Z₁ Z₂ i₁ i₂ →
        0 < {x | Manifold.IsCriticalPoint (𝓡∂ (2 + 1)) (f ∘ i₁) x}.ncard →
        0 < {x | Manifold.IsCriticalPoint (𝓡∂ (2 + 1)) (f ∘ i₂) x}.ncard →
      ∀ {v₁ v₂ z₁ z₂}, R.HasValue W₁ (f ∘ j₁) a c v₁ → R.HasValue W₂ (f ∘ j₂) c b v₂ →
        R.HasValue Z₁ (f ∘ i₁) a d z₁ → R.HasValue Z₂ (f ∘ i₂) d b z₂ →
        v₁ ≫ v₂ = z₁ ≫ z₂ := by
    intro L M K K' W f a b c d hn h hinj W₁ W₂ j₁ j₂ hcut p₁ p₂ Z₁ Z₂ i₁ i₂ hcut' q₁ q₂ v₁ v₂ z₁
      z₂ hv₁ hv₂ hz₁ hz₂
    have eW := hcut.ncard_eq h
    have eZ := hcut'.ncard_eq h
    rcases lt_trichotomy c d with hcd | hcd | hcd
    · refine comp_eq_comp_of_lt (n := n) hU h hinj hcut hcut' hcd hv₁ hz₂ (by omega)
        (by omega) ?_ (fun hY h₁ h₂ => (ih _ (by omega) rfl).2 hY h₁ h₂ hv₂)
        fun hX h₁ h₂ => (ih _ (by omega) rfl).2 hX h₁ h₂ hz₁
      have hle : {x | Manifold.IsCriticalPoint (𝓡∂ (2 + 1)) f x ∧ f x ∈ Icc c d}.ncard ≤
          {x | Manifold.IsCriticalPoint (𝓡∂ (2 + 1)) (f ∘ i₁) x}.ncard := by
        rw [hcut'.isPart_left.ncard_criticalPoints h]
        exact ncard_le_ncard
          (fun x hx => ⟨hx.1, (h.apply_mem_Ioo_of_isCriticalPoint hx.1).1.le, hx.2.2⟩)
          (h.finite_criticalPoints.subset fun _ hx => hx.1)
      omega
    · subst hcd
      obtain ⟨g₀, hg₀, g, hg, e₁, e₁', r₁⟩ :=
        exists_compare h hcut.isPart_left hcut'.isPart_left hv₁ hz₁ (hU (by omega))
      obtain ⟨g', hg', k₀, hk₀, e₂, e₂', r₂⟩ :=
        exists_compare h hcut.isPart_right hcut'.isPart_right hv₂ hz₂ (hU (by omega))
      obtain rfl : g₀ = Diffeomorph.refl (𝓡 2) L.carrier ∞ := Diffeomorph.ext fun x =>
        congrArg Prod.snd (Z₁.injective_inCollar (hcut'.isPart_left.injective
          ((e₁ x).trans ((hcut.apply_inEnd x).trans (hcut'.apply_inEnd x).symm))))
      obtain rfl : k₀ = Diffeomorph.refl (𝓡 2) M.carrier ∞ := Diffeomorph.ext fun y =>
        congrArg Prod.snd (Z₂.injective_outCollar (hcut'.isPart_right.injective
          ((e₂' y).trans ((hcut.apply_outEnd y).trans (hcut'.apply_outEnd y).symm))))
      obtain rfl : g' = g := Diffeomorph.ext fun z =>
        congrArg Prod.snd (Z₂.injective_inCollar (hcut'.isPart_right.injective
          ((e₂ z).trans ((hcut.seam z).symm.trans ((e₁' z).symm.trans (hcut'.seam (g z)))))))
      rw [R.map_ofDiffeo_refl] at r₁ r₂
      rw [Category.id_comp] at r₁
      rw [Category.comp_id] at r₂
      rw [r₂, ← r₁, Category.assoc]
    · refine (comp_eq_comp_of_lt (n := n) hU h hinj hcut' hcut hcd hz₁ hv₂ (by omega)
        (by omega) ?_ (fun hY h₁ h₂ => (ih _ (by omega) rfl).2 hY h₁ h₂ hz₂)
        fun hX h₁ h₂ => (ih _ (by omega) rfl).2 hX h₁ h₂ hv₁).symm
      have hle : {x | Manifold.IsCriticalPoint (𝓡∂ (2 + 1)) f x ∧ f x ∈ Icc d c}.ncard ≤
          {x | Manifold.IsCriticalPoint (𝓡∂ (2 + 1)) (f ∘ j₁) x}.ncard := by
        rw [hcut.isPart_left.ncard_criticalPoints h]
        exact ncard_le_ncard
          (fun x hx => ⟨hx.1, (h.apply_mem_Ioo_of_isCriticalPoint hx.1).1.le, hx.2.2⟩)
          (h.finite_criticalPoints.subset fun _ hx => hx.1)
      omega
  intro L M W f a b hn
  refine ⟨fun w w' hw hw' => ?_, ?_⟩
  · cases hw with
    | regular h hC hx =>
      obtain ⟨hx', rfl⟩ := hw'.eq_map hC
      rfl
    | single h hC hP =>
      obtain ⟨P', hP', rfl⟩ := hw'.exists_piece hC
      exact R.el_eq_el_of_isSlabPiece h hC hP hP'
    | cut h hcut hne₁ hne₂ h₁ h₂ =>
      have p₁ := hne₁.ncard_pos (hcut.isPart_left.isMorseFunctionOn h).1.finite_criticalPoints
      have p₂ := hne₂.ncard_pos (hcut.isPart_right.isMorseFunctionOn h).1.finite_criticalPoints
      have e := hcut.ncard_eq h
      cases hw' with
      | regular h' hC' => rw [hC', ncard_empty] at e; omega
      | single h' hC' => rw [hC', ncard_singleton] at e; omega
      | cut h' hcut' hne₁' hne₂' h₁' h₂' =>
        exact two hn h (HasValue.cut h hcut hne₁ hne₂ h₁ h₂).injOn hcut p₁ p₂ hcut'
          (hne₁'.ncard_pos (hcut'.isPart_left.isMorseFunctionOn h).1.finite_criticalPoints)
          (hne₂'.ncard_pos (hcut'.isPart_right.isMorseFunctionOn h).1.finite_criticalPoints)
          h₁ h₂ h₁' h₂'
  · intro K c W₁ W₂ j₁ j₂ v v₁ v₂ hcut hv₁ hv₂ hv
    have h := hv.isMorseFunctionOn
    have hinj := hv.injOn
    obtain ⟨hm₁, hC₁⟩ := hcut.isPart_left.isMorseFunctionOn h
    obtain ⟨hm₂, hC₂⟩ := hcut.isPart_right.isMorseFunctionOn h
    have eW := hcut.ncard_eq h
    have zero : ∀ {A B : ClosedOrientedManifold 2} {V : BordismB A B} {g : V.carrier → ℝ}
        {s t : ℝ}, IsMorseFunctionOn V g s t →
        {x | Manifold.IsCriticalPoint (𝓡∂ (2 + 1)) g x}.ncard = 0 →
        {x | Manifold.IsCriticalPoint (𝓡∂ (2 + 1)) g x} = ∅ :=
      fun hV h0 => (ncard_eq_zero hV.finite_criticalPoints).1 h0
    rcases Nat.lt_or_ge n 2 with hn2 | hn2
    · obtain hn0 | hn1 : n = 0 ∨ n = 1 := by omega
      · obtain ⟨hx, rfl⟩ := hv.eq_map (zero h (by omega))
        obtain ⟨hx₁, rfl⟩ := hv₁.eq_map (zero hm₁ (by omega))
        obtain ⟨hx₂, rfl⟩ := hv₂.eq_map (zero hm₂ (by omega))
        rw [← R.map_comp]
        exact R.map_congr hcut.mk_comp_mk.symm _ _
      obtain ⟨p, hp⟩ := ncard_eq_one.1 (hn.trans hn1)
      obtain ⟨P, hP, rfl⟩ := hv.exists_piece hp
      rcases Nat.eq_zero_or_pos
        {x | Manifold.IsCriticalPoint (𝓡∂ (2 + 1)) (f ∘ j₁) x}.ncard with e₁ | e₁
      · obtain ⟨hx₁, rfl⟩ := hv₁.eq_map (zero hm₁ e₁)
        obtain ⟨q, hq⟩ := ncard_eq_one.1
          (show {x | Manifold.IsCriticalPoint (𝓡∂ (2 + 1)) (f ∘ j₂) x}.ncard = 1 by omega)
        obtain ⟨Q, hQ, rfl⟩ := hv₂.exists_piece hq
        exact R.el_eq_map_comp_el h hp hcut (hp.le (hC₂.le (hq.ge (mem_singleton q)))) hP hQ hx₁
      · obtain ⟨hx₂, rfl⟩ := hv₂.eq_map (zero hm₂ (by omega))
        obtain ⟨q, hq⟩ := ncard_eq_one.1
          (show {x | Manifold.IsCriticalPoint (𝓡∂ (2 + 1)) (f ∘ j₁) x}.ncard = 1 by omega)
        obtain ⟨Q, hQ, rfl⟩ := hv₁.exists_piece hq
        exact R.el_eq_el_comp_map h hp hcut (hp.le (hC₁.le (hq.ge (mem_singleton q)))) hP hQ hx₂
    cases hv with
    | regular h hC => rw [hC, ncard_empty] at hn; omega
    | single h hC => rw [hC, ncard_singleton] at hn; omega
    | cut h hcut₀ hne₁ hne₂ h₁ h₂ =>
    have p₁ := hne₁.ncard_pos (hcut₀.isPart_left.isMorseFunctionOn h).1.finite_criticalPoints
    have p₂ := hne₂.ncard_pos (hcut₀.isPart_right.isMorseFunctionOn h).1.finite_criticalPoints
    rcases Nat.eq_zero_or_pos
      {x | Manifold.IsCriticalPoint (𝓡∂ (2 + 1)) (f ∘ j₁) x}.ncard with e₁ | e₁
    · -- no critical point below the level
      cases hv₂ with
      | regular h' hC' => rw [hC', ncard_empty] at eW; omega
      | single h' hC' => rw [hC', ncard_singleton] at eW; omega
      | @cut _ J _ _ _ _ d _ h' Y₁ Y₂ k₁ k₂ hY hY₁ hY₂ y₁ y₂ hy₁ hy₂ =>
      have hcd := hY.isPart_left.lt
      have hreg : ∀ x, f x = d → ¬ Manifold.IsCriticalPoint (𝓡∂ (2 + 1)) f x := fun x hx hxc => by
        obtain ⟨w, rfl⟩ : x ∈ range j₂ := hcut.isPart_right.range_eq.ge
          ⟨hx ▸ hcd.le, hx ▸ hY.isPart_right.lt.le⟩
        exact hY.apply_ne h' (hC₂.ge hxc) hx
      obtain ⟨J', Z₁, Z₂, i₁, i₂, hZ⟩ :=
        h.exists_isCut (hcut.isPart_left.lt.trans hcd) hY.isPart_right.lt hreg
      obtain ⟨hmZ₁, hCZ₁⟩ := hZ.isPart_left.isMorseFunctionOn h
      obtain ⟨hmZ₂, hCZ₂⟩ := hZ.isPart_right.isMorseFunctionOn h
      obtain ⟨z₁, hz₁⟩ := exists_hasValue R hmZ₁ fun x hx y hy e =>
        hZ.isPart_left.injective (hinj (hCZ₁.le hx) (hCZ₁.le hy) e)
      obtain ⟨z₂, hz₂⟩ := exists_hasValue R hmZ₂ fun x hx y hy e =>
        hZ.isPart_right.injective (hinj (hCZ₂.le hx) (hCZ₂.le hy) e)
      have q₁' := hY₁.ncard_pos (hY.isPart_left.isMorseFunctionOn h').1.finite_criticalPoints
      have q₂' := hY₂.ncard_pos (hY.isPart_right.isMorseFunctionOn h').1.finite_criticalPoints
      have eY := hY.ncard_eq h'
      have eZ := hZ.ncard_eq h
      have eZ₂ : {x | Manifold.IsCriticalPoint (𝓡∂ (2 + 1)) (f ∘ i₂) x}.ncard =
          {x | Manifold.IsCriticalPoint (𝓡∂ (2 + 1)) ((f ∘ j₂) ∘ k₂) x}.ncard := by
        rw [hZ.isPart_right.ncard_criticalPoints h]
        exact ((hcut.isPart_right.comp hY.isPart_right hcd.le le_rfl).ncard_criticalPoints h).symm
      rw [two hn h hinj hcut₀ p₁ p₂ hZ (by omega) (by omega) h₁ h₂ hz₁ hz₂]
      refine (comp_eq_comp_of_lt (n := n) hU h hinj hcut hZ hcd hv₁
        hz₂ (by omega) (by omega) ?_ ?_
        fun hX h₁ h₂ => (ih _ (by omega) rfl).2 hX h₁ h₂ hz₁).symm
      · have hle : {x | Manifold.IsCriticalPoint (𝓡∂ (2 + 1)) f x ∧ f x ∈ Icc c d}.ncard ≤
            {x | Manifold.IsCriticalPoint (𝓡∂ (2 + 1)) (f ∘ i₁) x}.ncard := by
          rw [hZ.isPart_left.ncard_criticalPoints h]
          exact ncard_le_ncard
            (fun x hx => ⟨hx.1, (h.apply_mem_Ioo_of_isCriticalPoint hx.1).1.le, hx.2.2⟩)
            (h.finite_criticalPoints.subset fun _ hx => hx.1)
        omega
      · intro J'' Y₁' Y₂' k₁' k₂' y₁' y₂' hY' hy₁' hy₂'
        have f₁ : {x | Manifold.IsCriticalPoint (𝓡∂ (2 + 1)) ((f ∘ j₂) ∘ k₁') x}.ncard =
            {x | Manifold.IsCriticalPoint (𝓡∂ (2 + 1)) ((f ∘ j₂) ∘ k₁) x}.ncard := by
          rw [hY'.isPart_left.ncard_criticalPoints h', hY.isPart_left.ncard_criticalPoints h']
        have f₂ : {x | Manifold.IsCriticalPoint (𝓡∂ (2 + 1)) ((f ∘ j₂) ∘ k₂') x}.ncard =
            {x | Manifold.IsCriticalPoint (𝓡∂ (2 + 1)) ((f ∘ j₂) ∘ k₂) x}.ncard := by
          rw [hY'.isPart_right.ncard_criticalPoints h', hY.isPart_right.ncard_criticalPoints h']
        exact two (by omega) h' (HasValue.cut h' hY hY₁ hY₂ hy₁ hy₂).injOn hY q₁' q₂' hY'
          (by omega) (by omega) hy₁ hy₂ hy₁' hy₂'
    rcases Nat.eq_zero_or_pos
      {x | Manifold.IsCriticalPoint (𝓡∂ (2 + 1)) (f ∘ j₂) x}.ncard with e₂ | e₂
    · -- no critical point above the level
      cases hv₁ with
      | regular h' hC' => rw [hC', ncard_empty] at eW; omega
      | single h' hC' => rw [hC', ncard_singleton] at eW; omega
      | @cut _ J _ _ _ _ d _ h' Y₁ Y₂ k₁ k₂ hY hY₁ hY₂ y₁ y₂ hy₁ hy₂ =>
      have hdc := hY.isPart_right.lt
      have hreg : ∀ x, f x = d → ¬ Manifold.IsCriticalPoint (𝓡∂ (2 + 1)) f x := fun x hx hxc => by
        obtain ⟨w, rfl⟩ : x ∈ range j₁ := hcut.isPart_left.range_eq.ge
          ⟨hx ▸ hY.isPart_left.lt.le, hx ▸ hdc.le⟩
        exact hY.apply_ne h' (hC₁.ge hxc) hx
      obtain ⟨J', Z₁, Z₂, i₁, i₂, hZ⟩ :=
        h.exists_isCut hY.isPart_left.lt (hdc.trans hcut.isPart_right.lt) hreg
      obtain ⟨hmZ₁, hCZ₁⟩ := hZ.isPart_left.isMorseFunctionOn h
      obtain ⟨hmZ₂, hCZ₂⟩ := hZ.isPart_right.isMorseFunctionOn h
      obtain ⟨z₁, hz₁⟩ := exists_hasValue R hmZ₁ fun x hx y hy e =>
        hZ.isPart_left.injective (hinj (hCZ₁.le hx) (hCZ₁.le hy) e)
      obtain ⟨z₂, hz₂⟩ := exists_hasValue R hmZ₂ fun x hx y hy e =>
        hZ.isPart_right.injective (hinj (hCZ₂.le hx) (hCZ₂.le hy) e)
      have q₁' := hY₁.ncard_pos (hY.isPart_left.isMorseFunctionOn h').1.finite_criticalPoints
      have q₂' := hY₂.ncard_pos (hY.isPart_right.isMorseFunctionOn h').1.finite_criticalPoints
      have eY := hY.ncard_eq h'
      have eZ := hZ.ncard_eq h
      have eZ₁ : {x | Manifold.IsCriticalPoint (𝓡∂ (2 + 1)) (f ∘ i₁) x}.ncard =
          {x | Manifold.IsCriticalPoint (𝓡∂ (2 + 1)) ((f ∘ j₁) ∘ k₁) x}.ncard := by
        rw [hZ.isPart_left.ncard_criticalPoints h]
        exact ((hcut.isPart_left.comp hY.isPart_left le_rfl hdc.le).ncard_criticalPoints h).symm
      rw [two hn h hinj hcut₀ p₁ p₂ hZ (by omega) (by omega) h₁ h₂ hz₁ hz₂]
      refine comp_eq_comp_of_lt (n := n) hU h hinj hZ hcut hdc hz₁
        hv₂ (by omega) (by omega) ?_
        (fun hX h₁ h₂ => (ih _ (by omega) rfl).2 hX h₁ h₂ hz₂) ?_
      · have hle : {x | Manifold.IsCriticalPoint (𝓡∂ (2 + 1)) f x ∧ f x ∈ Icc d c}.ncard ≤
            {x | Manifold.IsCriticalPoint (𝓡∂ (2 + 1)) (f ∘ i₂) x}.ncard := by
          rw [hZ.isPart_right.ncard_criticalPoints h]
          exact ncard_le_ncard
            (fun x hx => ⟨hx.1, hx.2.1, (h.apply_mem_Ioo_of_isCriticalPoint hx.1).2.le⟩)
            (h.finite_criticalPoints.subset fun _ hx => hx.1)
        omega
      · intro J'' Y₁' Y₂' k₁' k₂' y₁' y₂' hY' hy₁' hy₂'
        have f₁ : {x | Manifold.IsCriticalPoint (𝓡∂ (2 + 1)) ((f ∘ j₁) ∘ k₁') x}.ncard =
            {x | Manifold.IsCriticalPoint (𝓡∂ (2 + 1)) ((f ∘ j₁) ∘ k₁) x}.ncard := by
          rw [hY'.isPart_left.ncard_criticalPoints h', hY.isPart_left.ncard_criticalPoints h']
        have f₂ : {x | Manifold.IsCriticalPoint (𝓡∂ (2 + 1)) ((f ∘ j₁) ∘ k₂') x}.ncard =
            {x | Manifold.IsCriticalPoint (𝓡∂ (2 + 1)) ((f ∘ j₁) ∘ k₂) x}.ncard := by
          rw [hY'.isPart_right.ncard_criticalPoints h', hY.isPart_right.ncard_criticalPoints h']
        exact two (by omega) h' (HasValue.cut h' hY hY₁ hY₂ hy₁ hy₂).injOn hY q₁' q₂' hY'
          (by omega) (by omega) hy₁ hy₂ hy₁' hy₂'
    exact two hn h hinj hcut₀ p₁ p₂ hcut e₁ e₂ h₁ h₂ hv₁ hv₂

/-- **A Morse function has one value.** -/
theorem HasValue.unique {v' : R.obj L ⟶ R.obj M} (hv : R.HasValue W f a b v)
    (hv' : R.HasValue W f a b v') : v = v' :=
  (R.unique_and_comp _ rfl).1 _ _ hv hv'

/-- **Values add across every cut**, with critical points on both sides or not. -/
theorem HasValue.comp (h : IsMorseFunctionOn W f a b)
    (hinj : InjOn f {x | Manifold.IsCriticalPoint (𝓡∂ (2 + 1)) f x}) {W₁ : BordismB L K}
    {W₂ : BordismB K M} {j₁ : W₁.carrier → W.carrier} {j₂ : W₂.carrier → W.carrier}
    (hcut : IsCut W f a c b W₁ W₂ j₁ j₂) {v₁ : R.obj L ⟶ R.obj K} {v₂ : R.obj K ⟶ R.obj M}
    (hv₁ : R.HasValue W₁ (f ∘ j₁) a c v₁) (hv₂ : R.HasValue W₂ (f ∘ j₂) c b v₂) :
    R.HasValue W f a b (v₁ ≫ v₂) := by
  obtain ⟨v, hv⟩ := exists_hasValue R h hinj
  exact (R.unique_and_comp _ rfl).2 hcut hv₁ hv₂ hv ▸ hv

end Surgery.Rules

end BordismPresentation
