/-
Pictures carried by a diffeomorphism of bordisms.
-/
import Canon.DefectTQFT.Proofs.FRS.Transport.Cobordism
import Canon.DefectTQFT.Proofs.RT.Surgery.GraphCarry
import Canon.DefectTQFT.Proofs.RTDefect.Model
import Canon.DefectTQFT.RTDefect.Proofs.Graphs.SheetNetwork
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.CutSheet.Maps
import Canon.Lemmas.Manifold.Orientation.ProdMap
import Canon.Lemmas.Manifold.SmoothDomain

/-!
# Transport of pictures

A diffeomorphism of bordisms which is the identity on the collars and which carries, near the
walls, the bicollars of one wall model to those of another carries every picture of the one to a
picture of the other: on every sheet the double, the network and its filling go along the
diffeomorphism of the sheets.  The networks lie in the walls, so nothing is asked off them.

## Main results

* `FieldTheoryResults.RTDefect.exists_isPicture_transport`: the carried picture.
* `FieldTheoryResults.RTDefect.exists_isPicture_map_eq`: it has the same map in every theory.
-/

open CategoryTheory MonoidalCategory MonObj Set Function Filter TensorCat BordismB DGGPR
  DefectTQFT DefectTQFT.FRS DefectTQFT.RTDefect AlgebraicTopology Manifold
open scoped Manifold ContDiff Topology

noncomputable section

universe v u

namespace FieldTheoryResults.RTDefect

variable {k : Type v} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C}

section Sheet

variable {A : C} [FrobeniusObj A] {X Y : WorldSheet k A}

omit [RightRigidCategory C] in
/-- A diffeomorphism of sheets of walls which carries the insertions to the insertions is an
isomorphism of world sheets. -/
theorem exists_iso_of_isWallSheet (hX : IsWallSheet X) (hY : IsWallSheet Y)
    (φ : X.carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ Y.carrier) (hφ : X.orientation.Preserves Y.orientation φ)
    (hsub : ∀ i, ∃ j, Y.bdryPt j = φ (X.bdryPt i))
    (hsur : ∀ j, ∃ i, φ (X.bdryPt i) = Y.bdryPt j) :
    ∃ f : WorldSheet.Iso X Y, f.toDiffeomorph = φ := by
  have : IsEmpty X.Bulk := hX.isEmpty_bulk
  have : IsEmpty Y.Bulk := hY.isEmpty_bulk
  choose g hg using hsub
  have hbij : Bijective g := ⟨fun i i' h => X.bdryPt_injective <| φ.injective <|
      (hg i).symm.trans ((congrArg Y.bdryPt h).trans (hg i')), fun j => by
    obtain ⟨i, hi⟩ := hsur j
    exact ⟨i, Y.bdryPt_injective ((hg i).trans hi)⟩⟩
  refine ⟨{
    toDiffeomorph := φ
    preserves := hφ
    bulkEquiv := Equiv.equivOfIsEmpty _ _
    map_bulkPt := isEmptyElim
    map_bulkVec := isEmptyElim
    bulkLeft_eq := isEmptyElim
    bulkRight_eq := isEmptyElim
    bulkField_eq := isEmptyElim
    bdryEquiv := Equiv.ofBijective g hbij
    map_bdryPt := fun b => (hg b).symm
    map_bdryVec := fun b => ?_
    bdryColour_eq := fun b => (hY.colour_eq _).trans (hX.colour_eq b).symm
    bdrySource_eq := fun b => (hY.source_eq _).trans (hX.source_eq b).symm
    bdryTarget_eq := fun b => (hY.target_eq _).trans (hX.target_eq b).symm
    bdryField_eq := fun b => (hY.field_eq _).trans (hX.field_eq b).symm
    segmentLabel_eq := fun x y _ => (hY.segmentLabel_eq y).trans (hX.segmentLabel_eq x).symm },
    rfl⟩
  have hpos : IsBoundaryPositive Y.orientation (φ (X.bdryPt b))
      (mfderiv (𝓡∂ 2) (𝓡∂ 2) φ (X.bdryPt b) (X.bdryVec b)) :=
    (isBoundaryPositive_mfderiv_iff (φ.isLocalDiffeomorph _) (hφ _) (X.bdryPt_boundary b)).2
      (hX.positive b)
  have key : ∀ (z : Y.carrier) (w : TangentSpace (𝓡∂ 2) z), z = φ (X.bdryPt b) →
      IsBoundaryPositive Y.orientation z w → ∃ c > (0 : ℝ),
        tangentCoord (mfderiv (𝓡∂ 2) (𝓡∂ 2) φ (X.bdryPt b) (X.bdryVec b)) =
          c • tangentCoord w := by
    rintro z w rfl h
    obtain ⟨σ, -, hσ⟩ := exists_sign_isBoundaryPositive Y.orientation (φ (X.bdryPt b))
    obtain ⟨h0, h1⟩ := (hσ _).1 hpos
    obtain ⟨h0', h1'⟩ := (hσ w).1 h
    have hσ0 : σ ≠ 0 := by
      rintro rfl
      simp at h1
    have hw : tangentCoord w 1 ≠ 0 := fun e => by simp [e] at h1'
    refine ⟨_ / tangentCoord w 1, (mul_div_mul_left _ _ hσ0) ▸ div_pos h1 h1',
      PiLp.ext fun i => ?_⟩
    fin_cases i
    · simp [h0, h0']
    · simp [hw]
  exact key _ _ (hg b) (hY.positive _)

/-- The product of an isomorphism of sheets with the line, of ratio one. -/
private def ambientOne (f : WorldSheet.Iso X Y) : AmbientMap f where
  ratio _ := 1
  toDiffeomorph := f.toDiffeomorph.prodCongr (Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞)
  ratio_pos _ := one_pos
  apply_eq p := Prod.ext rfl (one_mul p.2).symm

omit [RightRigidCategory C] in
private theorem preserves_ambientOne (f : WorldSheet.Iso X Y) :
    (X.orientation.prod realLine).Preserves (Y.orientation.prod realLine)
      (ambientOne f).toDiffeomorph :=
  Manifold.Orientation.Preserves.prodMap (g := id) f.preserves (fun t => realLine.preservesAt_id t)
    (f.toDiffeomorph.mdifferentiable (by simp)) mdifferentiable_id

omit [RightRigidCategory C] in
/-- The classes which extend to the region below a double go to those of the moved region. -/
private theorem lagrangian_push (D : Double X) (Φ : X.carrier × ℝ ≃ₜ Y.carrier × ℝ)
    (i : C(D.surface.surface.carrier, Y.carrier × ℝ)) (hi : ∀ s, i s = Φ (D.incl s))
    (h : Y.carrier → ℝ) (hiff : ∀ p : X.carrier × ℝ, p.2 ^ 2 ≤ D.height p.1 ↔
      (Φ p).2 ^ 2 ≤ h (Φ p).1) (hr : ∀ s, (i s).2 ^ 2 ≤ h (i s).1) :
    D.surface.lagrangian = LinearMap.range (singularCohomologyB.map ℝ ℝ 1
      (⟨fun s => ⟨i s, hr s⟩, i.continuous.subtype_mk _⟩ :
        C(D.surface.surface.carrier, {q : Y.carrier × ℝ // q.2 ^ 2 ≤ h q.1}))) := by
  refine D.lagrangian_eq.trans ?_
  refine Eq.trans ?_ (Submodule.map_id _)
  rw [← singularCohomologyB.map_id]
  refine (singularCohomologyB.map_range_eq_of_homeomorph (ContinuousMap.id _) _ _
    (Φ.subtype (q := fun y : Y.carrier × ℝ => y.2 ^ 2 ≤ h y.1) hiff) ?_ ℝ 1).symm
  ext s : 1
  exact Subtype.ext (hi s)

/-- **The carried double and filling.**  Along an isomorphism of sheets of walls a double, a
network of the prescription and its filling are carried. -/
theorem exists_double_push (f : WorldSheet.Iso X Y) (hX : IsWallSheet X) (hY : IsWallSheet Y)
    (D : Double X) {N : Network X} (hN : N.IsFRS D)
    {M : DecoratedCobordism DecoratedSurface.empty D.surface} (hM : IsCarried D N M) :
    ∃ D' : Double Y, (N.push (ambientOne f)).IsFRS D' ∧
      (∃ M', IsCarried D' (N.push (ambientOne f)) M') ∧
      ∀ x, D'.height (f.toDiffeomorph x) = (ambientOne f).ratio x ^ 2 * D.height x := by
  have : IsEmpty Y.Bulk := hY.isEmpty_bulk
  set Φ := (ambientOne f).toDiffeomorph with hΦ
  set φ := f.toDiffeomorph with hφ
  have hreg := Manifold.HalfSpace.regularEquation_comp φ.symm D.isBoundaryDefining.contMDiff
    D.isBoundaryDefining.eq_zero_iff D.isBoundaryDefining.mfderiv_ne_zero
  have hrange : Φ '' {p : X.carrier × ℝ | p.2 ^ 2 = D.height p.1} =
      {q : Y.carrier × ℝ | q.2 ^ 2 = D.height (φ.symm q.1)} := by
    ext q
    refine ⟨?_, fun hq => ⟨(φ.symm q.1, q.2), hq, Prod.ext (φ.apply_symm_apply q.1) rfl⟩⟩
    rintro ⟨p, hp, rfl⟩
    show p.2 ^ 2 = D.height (φ.symm (φ p.1))
    rwa [φ.symm_apply_apply]
  have hfst : ∀ s, MDifferentiableAt (𝓡 2) (𝓡∂ 2) (fun y => (D.incl y).1) s := fun s =>
    mdifferentiableAt_fst.comp s (D.contMDiff_incl.mdifferentiableAt (by simp))
  let inclPush : C(D.surface.surface.carrier, Y.carrier × ℝ) :=
    (⟨Φ, Φ.continuous⟩ : C(X.carrier × ℝ, Y.carrier × ℝ)).comp D.incl
  have hιr : range inclPush = {q : Y.carrier × ℝ | q.2 ^ 2 = D.height (φ.symm q.1)} := by
    rw [← hrange, ← D.range_incl, ← range_comp]
    rfl
  let D' : Double Y :=
    { height := fun y => D.height (φ.symm y)
      isBoundaryDefining := ⟨D.isBoundaryDefining.contMDiff.comp φ.symm.contMDiff,
        fun y => D.isBoundaryDefining.nonneg _, hreg.1, hreg.2⟩
      surface := D.surface
      incl := inclPush
      contMDiff_incl := Φ.contMDiff.comp D.contMDiff_incl
      injective_incl := Φ.injective.comp D.injective_incl
      injective_mfderiv_incl := fun s => by
        rw [show (inclPush : _ → _) = Φ ∘ D.incl from rfl, mfderiv_comp s
          (Φ.mdifferentiable (by simp) _) (D.contMDiff_incl.mdifferentiableAt (by simp))]
        exact (Φ.mfderivToContinuousLinearEquiv (by simp) _).injective.comp
          (D.injective_mfderiv_incl s)
      range_incl := hιr
      upper_orientation := fun s hs => Manifold.Orientation.PreservesAt.comp (g := φ)
        (f.preserves _) (D.upper_orientation s hs) (φ.mdifferentiable (by simp) _) (hfst s)
      lower_orientation := fun s hs => Manifold.Orientation.PreservesAt.comp (g := φ)
        (Manifold.Orientation.preservesAt_neg_neg_iff.2 (f.preserves _))
        (D.lower_orientation s hs) (φ.mdifferentiable (by simp) _) (hfst s)
      lagrangian_eq := ?_
      marks_bulk := isEmptyElim
      marks_bulk_opposite := isEmptyElim
      marks_bdry := fun b' => ?_
      marks_over := fun m hm => ?_ }
  · refine ⟨D', ?_, ?_, fun x => ?_⟩
    · exact Network.isFRS_push (fun x => by simp [D', ambientOne, hφ]) hN
    · obtain ⟨hw, e, he, h1, h2⟩ := hM
      have hed : ∀ x, MDifferentiableAt (𝓡∂ (2 + 1)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) e x := fun x =>
        he.contMDiff.mdifferentiableAt (by simp)
      have hh : ∀ x, D'.height (φ x) = (ambientOne f).ratio x ^ 2 * D.height x := fun x => by
        simp [D', ambientOne, hφ]
      refine ⟨M, hw, Φ ∘ e, ⟨Φ.contMDiff.comp he.contMDiff, Φ.injective.comp he.injective,
        fun x => (preserves_ambientOne f _).comp (he.preserves x) (Φ.mdifferentiable (by simp) _)
          (hed x), ?_, fun s => congrArg Φ (he.outEnd s)⟩, ?_, ?_⟩
      · rw [range_comp, he.range_eq]
        ext q
        refine ⟨?_, fun hq => ⟨(φ.symm q.1, q.2), hq, Prod.ext (φ.apply_symm_apply q.1) rfl⟩⟩
        rintro ⟨p, hp, rfl⟩
        show p.2 ^ 2 ≤ D.height (φ.symm (φ p.1))
        rwa [φ.symm_apply_apply]
      · rw [Network.strandFigure_push (F := ambientOne f) hh, ← h1, image_image]
        refine image_congr fun z _ => Network.figurePoint_ext rfl ?_ ?_ <;>
          exact mfderiv_comp_apply _ (Φ.mdifferentiable (by simp) _) (hed _) _
      · rw [Network.couponFigure_push, ← h2, image_image]
        rfl
    · simp [D', ambientOne, hφ]
  · exact lagrangian_push D Φ.toHomeomorph inclPush (fun _ => rfl) (fun y => D.height (φ.symm y))
      (fun p => by
        show _ ↔ p.2 ^ 2 ≤ D.height (φ.symm (φ p.1))
        rw [φ.symm_apply_apply]) _
  · obtain ⟨b, rfl⟩ := f.bdryEquiv.surjective b'
    obtain ⟨m, hm, hpt, hsign, hcol, hd, hpos, -⟩ := D.marks_bdry b
    refine ⟨m, hm, ?_, hsign, hcol.trans (f.bdryColour_eq b).symm, ?_,
      fun _ => hpos (hX.positive b), fun h => absurd (hY.positive _) h⟩
    · show Φ (D.incl m.pt) = _
      rw [hpt]
      exact Prod.ext (f.map_bdryPt b) rfl
    · refine (mfderiv_comp_apply m.pt (g := φ) (f := fun y => (D.incl y).1)
        (φ.mdifferentiable (by simp) _) (hfst _) m.vec).trans ?_
      rw [hd, map_zero]
      rfl
  · have : IsEmpty X.Bulk := hX.isEmpty_bulk
    obtain ⟨i, hi⟩ | ⟨b, hb⟩ := D.marks_over m hm
    · exact isEmptyElim i
    · exact Or.inr ⟨f.bdryEquiv b, (f.map_bdryPt b).symm.trans (congrArg φ hb)⟩

variable {P Q : BordismB.ClosedOrientedManifold 2} {V V' : BordismB P Q}

omit [RightRigidCategory C] in
/-- Two chains of maps with the same germ carry a point with two vectors alike. -/
private theorem pushPoint_congr {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M]
    [ChartedSpace H M] {E' H' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {M' : Type} [TopologicalSpace M']
    [ChartedSpace H' M'] {g : M → V'.carrier} {g' : M' → V'.carrier} {J : X.carrier × ℝ → M}
    {J' : X.carrier × ℝ → M'} {p : X.carrier × ℝ}
    (hJ : MDifferentiableAt ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) I J p)
    (hg : MDifferentiableAt I (𝓡∂ (2 + 1)) g (J p))
    (hJ' : MDifferentiableAt ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) I' J' p)
    (hg' : MDifferentiableAt I' (𝓡∂ (2 + 1)) g' (J' p)) (h : g ∘ J =ᶠ[𝓝 p] g' ∘ J')
    (v w : TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) p) (c : C) :
    (⟨g (J p), mfderiv I (𝓡∂ (2 + 1)) g (J p) (mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) I J p v),
      mfderiv I (𝓡∂ (2 + 1)) g (J p) (mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) I J p w), c⟩ :
        Σ x : V'.carrier, TangentSpace (𝓡∂ (2 + 1)) x × TangentSpace (𝓡∂ (2 + 1)) x × C) =
      ⟨g' (J' p), mfderiv I' (𝓡∂ (2 + 1)) g' (J' p)
          (mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) I' J' p v),
        mfderiv I' (𝓡∂ (2 + 1)) g' (J' p)
          (mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) I' J' p w), c⟩ := by
  have hd : (mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ (2 + 1)) (g ∘ J) p :
      EuclideanSpace ℝ (Fin 2) × ℝ →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1))) =
      mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ (2 + 1)) (g' ∘ J') p := h.mfderiv_eq
  have key : ∀ (y y' : V'.carrier) (a a' b b' : EuclideanSpace ℝ (Fin (2 + 1))), y = y' → a = a' →
      b = b' → (⟨y, a, b, c⟩ : Σ x : V'.carrier, TangentSpace (𝓡∂ (2 + 1)) x ×
        TangentSpace (𝓡∂ (2 + 1)) x × C) = ⟨y', a', b', c⟩ := by
    rintro _ _ _ _ _ _ rfl rfl rfl
    rfl
  exact key _ _ _ _ _ _ h.self_of_nhds
    ((mfderiv_comp_apply p hg hJ v).symm.trans ((congrArg (fun L => L v) hd).trans
      (mfderiv_comp_apply p hg' hJ' v)))
    ((mfderiv_comp_apply p hg hJ w).symm.trans ((congrArg (fun L => L w) hd).trans
      (mfderiv_comp_apply p hg' hJ' w)))

/-- A placed figure goes to the placed figure of the pushed network. -/
theorem map_placedFigure_push (hX : IsWallSheet X) (f : WorldSheet.Iso X Y) {D : Double X}
    {D' : Double Y} {N : Network X} (hN : N.IsFRS D)
    (hh : ∀ x, D'.height (f.toDiffeomorph x) = (ambientOne f).ratio x ^ 2 * D.height x)
    {B : X.carrier × ℝ → V.carrier} {B' : Y.carrier × ℝ → V'.carrier}
    (hB : ∀ p, MDifferentiableAt ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ (2 + 1)) B p)
    (hB' : ∀ p, MDifferentiableAt ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ (2 + 1)) B' p)
    (e : V.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ V'.carrier)
    (hband : ∀ x, ∀ᶠ p in 𝓝 ((x, 0) : X.carrier × ℝ),
      e (B p) = B' (f.toDiffeomorph p.1, p.2)) :
    BordismFigure.map e (placedFigure B D.height N) =
      placedFigure B' D'.height (N.push (ambientOne f)) := by
  have : IsEmpty X.Bulk := hX.isEmpty_bulk
  refine Prod.ext ?_ ?_
  · show _ '' (_ '' N.strandFigure D.height) = _ '' (N.push _).strandFigure D'.height
    rw [Network.strandFigure_push (F := ambientOne f) hh, image_image, image_image]
    have hΦ : ∀ p, (ambientOne f).toDiffeomorph p = (f.toDiffeomorph p.1, p.2) := fun p =>
      ((ambientOne f).apply_eq p).trans (Prod.ext rfl (one_mul p.2))
    generalize (ambientOne f).toDiffeomorph = Φ at hΦ ⊢
    have hpt : ∀ q : X.carrier × ℝ, q.2 = 0 → (e ∘ B) =ᶠ[𝓝 q] (B' ∘ Φ) := by
      rintro ⟨x, t⟩ rfl
      exact (hband x).mono fun p hp => by rw [comp_apply, comp_apply, hΦ, hp]
    refine image_congr fun z hz => ?_
    obtain ⟨r, s, hs, -, a, -, b, -, c, rfl⟩ := hz
    exact pushPoint_congr (g := e) (g' := B') (J := B) (J' := Φ) (hB _)
      (e.mdifferentiable (by simp) _) (Φ.mdifferentiable (by simp) _) (hB' _)
      (hpt _ (strand_snd_eq_zero hN r hs)) _ _ _
  · show _ '' (_ '' N.couponFigure) = _ '' (N.push _).couponFigure
    rw [Network.couponFigure_push, image_image, image_image]
    refine image_congr fun w hw => ?_
    obtain ⟨c, -, ρ, hρ, -⟩ := hw
    refine Prod.ext (funext fun q => ?_) rfl
    show e (B (w.1 q)) = B' ((ambientOne f).toDiffeomorph (w.1 q))
    rw [hρ q]
    exact (hband _).self_of_nhds

end Sheet

variable {S S' : BordismB.ExtendedSurface} {P : CircleModel θ S} {P' : CircleModel θ S'}
  {V V' : BordismB S.surface S'.surface}

/-- A sheet with its double, network and filling, carried along a diffeomorphism. -/
private theorem exists_sheet_transport {A A' : WallAlgebra θ} (hA : A' = A)
    {X : WorldSheet k A.obj} {Y : WorldSheet k A'.obj} (hX : IsWallSheet X) (hY : IsWallSheet Y)
    (φ : X.carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ Y.carrier) (hφ : X.orientation.Preserves Y.orientation φ)
    (hsub : ∀ i, ∃ j, Y.bdryPt j = φ (X.bdryPt i))
    (hsur : ∀ j, ∃ i, φ (X.bdryPt i) = Y.bdryPt j)
    {D : Double X} {N : Network X} (hN : N.IsFRS D) (hF : ∃ F, IsCarried D N F)
    {B : X.carrier × ℝ → V.carrier} {B' : Y.carrier × ℝ → V'.carrier}
    (hB : ∀ p, MDifferentiableAt ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ (2 + 1)) B p)
    (hB' : ∀ p, MDifferentiableAt ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ (2 + 1)) B' p)
    (e : V.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ V'.carrier)
    (hband : ∀ x, ∀ᶠ p in 𝓝 ((x, 0) : X.carrier × ℝ), e (B p) = B' (φ p.1, p.2)) :
    ∃ (D' : Double Y) (N' : Network Y), (N'.IsFRS D' ∧ ∃ F, IsCarried D' N' F) ∧
      BordismFigure.map e (placedFigure B D.height N) = placedFigure B' D'.height N' := by
  subst hA
  obtain ⟨f, rfl⟩ := exists_iso_of_isWallSheet hX hY φ hφ hsub hsur
  obtain ⟨M, hM⟩ := hF
  obtain ⟨D', h1, h2, h3⟩ := exists_double_push f hX hY D hN hM
  exact ⟨D', _, ⟨h1, h2⟩, map_placedFigure_push hX f hN h3 hB hB' e hband⟩

/-- The diffeomorphism of the sheets preserves orientation. -/
private theorem preserves_of_band (M : WallModel k P P' V) (M' : WallModel k P P' V')
    (e : V.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ V'.carrier)
    (he : V.orientation.Preserves V'.orientation e) {a : Fin M.count} {a' : Fin M'.count}
    (φ : (M.sheet a).carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ (M'.sheet a').carrier)
    (hband : ∀ x, ∀ᶠ p in 𝓝 ((x, 0) : (M.sheet a).carrier × ℝ),
      e (M.band a p) = M'.band a' (φ p.1, p.2)) :
    (M.sheet a).orientation.Preserves (M'.sheet a').orientation φ := by
  intro x
  have hd := (M.isLocalDiffeomorph_band a).contMDiff.mdifferentiableAt (x := (x, (0 : ℝ))) (by simp)
  have hd' := (M'.isLocalDiffeomorph_band a').contMDiff.mdifferentiableAt
    (x := (φ x, (0 : ℝ))) (by simp)
  have hΦd : MDifferentiableAt ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ))
      (Prod.map φ (id : ℝ → ℝ)) (x, 0) :=
    (φ.mdifferentiable (by simp) x).prodMap mdifferentiableAt_id
  have h1 : ((M.sheet a).orientation.prod realLine).PreservesAt V'.orientation
      (e ∘ M.band a) (x, 0) :=
    (he _).comp (M.preserves_band a _) (e.mdifferentiable (by simp) _) hd
  have h2 : ((M.sheet a).orientation.prod realLine).PreservesAt V'.orientation
      (M'.band a' ∘ Prod.map φ (id : ℝ → ℝ)) (x, 0) :=
    h1.congr_of_eventuallyEq ((hband x).mono fun p hp => hp)
  have h3 := Manifold.Orientation.PreservesAt.of_comp_left (f := Prod.map φ (id : ℝ → ℝ))
    (M'.preserves_band a' _) h2 hd' hΦd
  exact Manifold.Orientation.PreservesAt.fst_of_prodMap h3 (realLine.preservesAt_id _)
    ((φ.mfderivToContinuousLinearEquiv (by simp) x).bijective) (φ.mdifferentiable (by simp) x)
    mdifferentiableAt_id

/-- **Transport of pictures.**  If a diffeomorphism of the bordisms which fixes the collars and
preserves orientation carries the bicollars of the sheets of `M` near the walls to those of `M'`,
with the same colours, it carries every picture of `M` to a picture of `M'`. -/
theorem exists_isPicture_transport (M : WallModel k P P' V) (M' : WallModel k P P' V')
    (e : V.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ V'.carrier) (he : CGP.IsBordismEquiv V V' e)
    (σ : Fin M.count ≃ Fin M'.count) (hA : ∀ a, M'.algebra (σ a) = M.algebra a)
    (φ : ∀ a, (M.sheet a).carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ (M'.sheet (σ a)).carrier)
    (hband : ∀ a x, ∀ᶠ p in 𝓝 ((x, 0) : (M.sheet a).carrier × ℝ),
      e (M.band a p) = M'.band (σ a) (φ a p.1, p.2))
    {G : CobordismGraph (S := P.marked true) (S' := P'.marked false) V} (hG : M.IsPicture G) :
    ∃ G' : CobordismGraph (S := P.marked true) (S' := P'.marked false) V',
      M'.IsPicture G' ∧ G'.figure = G.figure.map e := by
  obtain ⟨hor, ⟨ε₁, hε₁, hin⟩, ε₂, hε₂, hout⟩ := he
  have hport : ∀ b, (⟨σ (M.owner b), φ _ ((M.sheet _).bdryPt (M.port b))⟩ :
      Σ c, (M'.sheet c).carrier) = ⟨M'.owner b, (M'.sheet _).bdryPt (M'.port b)⟩ := by
    intro b
    rw [M.bdryPt_port, M'.bdryPt_port]
    obtain ⟨δ, hδ, hprod⟩ := M.exists_product
    obtain ⟨δ', hδ', hprod'⟩ := M'.exists_product
    have h0 : (halfLineMk 0).1 0 = 0 :=
      (halfLineCoord_mk_of_nonneg le_rfl : halfLineCoord (halfLineMk 0) = 0)
    have hagree := (hband (M.owner b) (M.rim b (halfLineMk 0, 1))).self_of_nhds
    have key : ∀ {q : Σ c, (M'.sheet c).carrier},
        M'.band (σ (M.owner b)) (φ _ (M.rim b (halfLineMk 0, 1)), 0) = M'.band q.1 (q.2, 0) →
        (⟨σ (M.owner b), φ _ (M.rim b (halfLineMk 0, 1))⟩ : Σ c, (M'.sheet c).carrier) = q :=
      fun {q} h => congrArg
        (fun z : Σ c, (M'.sheet c).carrier × ℝ => (⟨z.1, z.2.1⟩ : Σ c, (M'.sheet c).carrier))
        (M'.injective_band (a₁ := ⟨_, (_, 0)⟩) (a₂ := ⟨q.1, (q.2, 0)⟩) h)
    refine key (q := ⟨M'.owner b, M'.rim b (halfLineMk 0, 1)⟩) ?_
    rw [← hagree]
    rcases b with i | i
    · rw [(hprod _ (h0.trans_lt hδ) 1 0).1 i, (hprod' _ (h0.trans_lt hδ') 1 0).1 i]
      exact hin _ (h0.trans_lt hε₁)
    · rw [(hprod _ (h0.trans_lt hδ) 1 0).2 i, (hprod' _ (h0.trans_lt hδ') 1 0).2 i]
      exact hout _ (h0.trans_lt hε₂)
  have hsub : ∀ a i, ∃ j, (M'.sheet (σ a)).bdryPt j = φ a ((M.sheet a).bdryPt i) := by
    intro a i
    obtain ⟨b, hb⟩ := M.exists_port a i
    cases hb
    have key : ∀ {c c' : Fin M'.count} {x : (M'.sheet c).carrier} {j : (M'.sheet c').Bdry},
        (⟨c, x⟩ : Σ c, (M'.sheet c).carrier) = ⟨c', (M'.sheet c').bdryPt j⟩ →
          ∃ j', (M'.sheet c).bdryPt j' = x := by
      intro c c' x j h
      obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.1 h
      exact ⟨j, (eq_of_heq h).symm⟩
    exact key (hport b)
  have hsur : ∀ a j, ∃ i, φ a ((M.sheet a).bdryPt i) = (M'.sheet (σ a)).bdryPt j := by
    intro a j
    obtain ⟨b, hb⟩ := M'.exists_port (σ a) j
    have h := (hport b).trans (congrArg
      (fun z : Σ c, (M'.sheet c).Bdry => (⟨z.1, (M'.sheet z.1).bdryPt z.2⟩ :
        Σ c, (M'.sheet c).carrier)) hb)
    obtain ⟨hσ, h⟩ := Sigma.mk.inj_iff.1 h
    obtain rfl := σ.injective hσ
    exact ⟨M.port b, eq_of_heq h⟩
  obtain ⟨D, N, hDN, hfig⟩ := hG
  have hall : ∀ a', ∃ (D' : Double (M'.sheet a')) (N' : Network (M'.sheet a')),
      (N'.IsFRS D' ∧ ∃ F, IsCarried D' N' F) ∧
        BordismFigure.map e (placedFigure (M.band (σ.symm a')) (D (σ.symm a')).height
          (N (σ.symm a'))) = placedFigure (M'.band a') D'.height N' := by
    intro a'
    obtain ⟨a, rfl⟩ := σ.surjective a'
    rw [σ.symm_apply_apply]
    exact exists_sheet_transport (hA a) (M.isWallSheet a) (M'.isWallSheet _) (φ a)
      (preserves_of_band M M' e hor (φ a) (hband a)) (hsub a) (hsur a) (hDN a).1 (hDN a).2
      (fun p => (M.isLocalDiffeomorph_band a).contMDiff.mdifferentiableAt (by simp))
      (fun p => (M'.isLocalDiffeomorph_band _).contMDiff.mdifferentiableAt (by simp)) e (hband a)
  choose D' N' hDN' hfig' using hall
  obtain ⟨G', hG', -⟩ := DefectTQFT.RT.exists_graphCarry G isOpen_univ
    (fun x _ => e.isLocalDiffeomorph x) (fun x _ => hor x) e.injective.injOn (subset_univ _)
    (lt_min hε₁ hε₂) (fun q hq => ⟨mem_univ _, hin q (hq.trans_le (min_le_left _ _))⟩)
    fun q hq => ⟨mem_univ _, hout q (hq.trans_le (min_le_right _ _))⟩
  refine ⟨G', ⟨D', N', hDN', ?_⟩, hG'⟩
  rw [hG', hfig]
  refine Eq.trans ?_ (iSup_congr hfig')
  refine Eq.trans ?_ (σ.symm.iSup_comp
    (g := fun a => BordismFigure.map e (placedFigure (M.band a) (D a).height (N a)))).symm
  refine Prod.ext ?_ ?_
  · simp only [BordismFigure.map, Prod.fst_iSup, iSup_eq_iUnion, image_iUnion]
  · simp only [BordismFigure.map, Prod.snd_iSup, iSup_eq_iUnion, image_iUnion]

/-- **Pictures of diffeomorphic models have the same map.** -/
theorem exists_isPicture_map_eq {D : k} (Z : RTTheory k θ D) (M : WallModel k P P' V)
    (M' : WallModel k P P' V')
    (e : V.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ V'.carrier) (he : CGP.IsBordismEquiv V V' e)
    (σ : Fin M.count ≃ Fin M'.count) (hA : ∀ a, M'.algebra (σ a) = M.algebra a)
    (φ : ∀ a, (M.sheet a).carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ (M'.sheet (σ a)).carrier)
    (hband : ∀ a x, ∀ᶠ p in 𝓝 ((x, 0) : (M.sheet a).carrier × ℝ),
      e (M.band a p) = M'.band (σ a) (φ a p.1, p.2))
    {G : CobordismGraph (S := P.marked true) (S' := P'.marked false) V} (hG : M.IsPicture G) :
    ∃ G' : CobordismGraph (S := P.marked true) (S' := P'.marked false) V', M'.IsPicture G' ∧
      ∀ n, Z.map (S := P.marked true) (T := P'.marked false) ⟨V, G, n⟩ =
        Z.map (S := P.marked true) (T := P'.marked false) ⟨V', G', n⟩ := by
  obtain ⟨G', hG', hfig⟩ := exists_isPicture_transport M M' e he σ hA φ hband hG
  exact ⟨G', hG', fun n => Z.isGraphTQFT.1.map_congr _ _ ⟨e, he, hfig.symm, rfl⟩⟩

end FieldTheoryResults.RTDefect

end
