/-
Every record of an abstract cobordism is that of a surface.
-/
import Canon.Lemmas.Checks.AbstractCobordism.Classification
import Canon.Lemmas.Manifold.LocalDiffeomorphAt
import Canon.Lemmas.OpenClosedTFT.Relations.WordGenerators
import Canon.Lemmas.OpenClosedTFT.Transformation.Generation

/-!
# Every record is that of a surface

Every value of `BarNatan.Cobordism O O'` is the record of a surface, between any two curves which
are drawn as `O` and `O'` prescribe, and there are such curves.  The surface is glued from the
generators of the category of open-closed cobordisms.

## Main results

* `Checks.AbstractCobordism.exists_isRecord`: every record is that of a surface.
* `Checks.AbstractCobordism.exists_drawing`: every smoothing is drawn as a curve.
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace Checks.AbstractCobordism

open BarNatan OpenClosedTFT

section Ends

variable {γ₀ α₀ γ α : Type} (M : MarkedSurface γ₀ α₀) {X : Type} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace 1) X] [IsManifold (𝓡∂ 1) ∞ X]
  {o : Manifold.Orientation (𝓡∂ 1) X} (P : CurvePieces o γ α)

/-- The collars of some of the marks of a surface are one collar of a curve with these pieces. -/
theorem exists_endCollar {f : γ → γ₀} {g : α → α₀} (hf : Injective f) (hg : Injective g) :
    ∃ a : EuclideanHalfSpace 1 × X → M.carrier,
      IsLocalDiffeomorph Manifold.quarterPlane Manifold.quarterPlane ∞ a ∧ Injective a ∧
      (BordismB.halfLine.prod o).Preserves M.orientation a ∧
      (∀ t c z, a (t, P.circle c z) = M.circleCollar (f c) (t, z)) ∧
      ∀ t b s, a (t, P.interval b s) = M.intervalCollar (g b) (t, s) := by
  have hex : ∀ p : EuclideanHalfSpace 1 × X, ∃ w : M.carrier,
      (∀ c z, P.circle c z = p.2 → w = M.circleCollar (f c) (p.1, z)) ∧
        ∀ b s, P.interval b s = p.2 → w = M.intervalCollar (g b) (p.1, s) := by
    rintro ⟨t, x⟩
    rcases P.cover x with ⟨c, z, rfl⟩ | ⟨b, s, rfl⟩
    · refine ⟨M.circleCollar (f c) (t, z), fun c' z' h => ?_, fun b s h => ?_⟩
      · obtain rfl : c' = c := by
          by_contra hne
          exact Set.disjoint_left.1 (P.disjoint_circle hne) ⟨z', h⟩ ⟨z, rfl⟩
        rw [P.injective_circle c' h]
      · exact absurd ⟨s, h⟩ (Set.disjoint_left.1 (P.disjoint_circle_interval c b) ⟨z, rfl⟩)
    · refine ⟨M.intervalCollar (g b) (t, s), fun c z h => ?_, fun b' s' h => ?_⟩
      · exact absurd ⟨s, rfl⟩ (Set.disjoint_left.1 (P.disjoint_circle_interval c b) ⟨z, h⟩)
      · obtain rfl : b' = b := by
          by_contra hne
          exact Set.disjoint_left.1 (P.disjoint_interval hne) ⟨s', h⟩ ⟨s, rfl⟩
        rw [P.injective_interval b' h]
  choose a hac hab using hex
  have hc : ∀ t c z, a (t, P.circle c z) = M.circleCollar (f c) (t, z) := fun t c z =>
    hac (t, P.circle c z) c z rfl
  have hb : ∀ t b s, a (t, P.interval b s) = M.intervalCollar (g b) (t, s) := fun t b s =>
    hab (t, P.interval b s) b s rfl
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hld : IsLocalDiffeomorph Manifold.quarterPlane Manifold.quarterPlane ∞ a := by
    rintro ⟨t, x⟩
    rcases P.cover x with ⟨c, z, rfl⟩ | ⟨b, s, rfl⟩
    · exact Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq (I := Manifold.quarterPlane)
        (j := Prod.map id (P.circle c)) (w := (t, z))
        (IsLocalDiffeomorph.prodMap (Diffeomorph.refl (𝓡∂ 1) _ ∞).isLocalDiffeomorph
          (P.isLocalDiffeomorph_circle c) _)
        (M.isLocalDiffeomorph_circleCollar (f c) (t, z)) (.of_forall fun p => hc p.1 c p.2)
    · exact Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq (I := Manifold.quarterPlane)
        (j := Prod.map id (P.interval b)) (w := (t, s))
        (IsLocalDiffeomorph.prodMap (Diffeomorph.refl (𝓡∂ 1) _ ∞).isLocalDiffeomorph
          (P.isLocalDiffeomorph_interval b) _)
        (M.isLocalDiffeomorph_intervalCollar (g b) (t, s)) (.of_forall fun p => hb p.1 b p.2)
  refine ⟨a, hld, ?_, ?_, hc, hb⟩
  · rintro ⟨t, x⟩ ⟨t', x'⟩ h
    rcases P.cover x with ⟨c, z, rfl⟩ | ⟨b, s, rfl⟩ <;>
      rcases P.cover x' with ⟨c', z', rfl⟩ | ⟨b', s', rfl⟩ <;> simp only [hc, hb] at h
    · obtain rfl : c = c' := by
        by_contra hne
        exact Set.disjoint_left.1 (M.disjoint_circle fun e => hne (hf e)) ⟨_, h⟩ ⟨_, rfl⟩
      exact congrArg (Prod.map id (P.circle c)) (M.injective_circleCollar _ h)
    · exact absurd ⟨_, rfl⟩ (Set.disjoint_left.1 (M.disjoint_circle_interval _ _) ⟨_, h⟩)
    · exact absurd ⟨_, h⟩ (Set.disjoint_left.1 (M.disjoint_circle_interval _ _) ⟨_, rfl⟩)
    · obtain rfl : b = b' := by
        by_contra hne
        exact Set.disjoint_left.1 (M.disjoint_interval fun e => hne (hg e)) ⟨_, h⟩ ⟨_, rfl⟩
      exact congrArg (Prod.map id (P.interval b)) (M.injective_intervalCollar _ h)
  · have key : ∀ {Z : Type} [TopologicalSpace Z] [ChartedSpace (EuclideanHalfSpace 1) Z]
        [IsManifold (𝓡∂ 1) ∞ Z] {oZ : Manifold.Orientation (𝓡∂ 1) Z} {j : Z → X}
        {m : EuclideanHalfSpace 1 × Z → M.carrier}, IsLocalDiffeomorph (𝓡∂ 1) (𝓡∂ 1) ∞ j →
        oZ.Preserves o j → (BordismB.halfLine.prod oZ).Preserves M.orientation m →
        (∀ p, a (p.1, j p.2) = m p) → ∀ t z,
        (BordismB.halfLine.prod o).PreservesAt M.orientation a (t, j z) := by
      intro Z _ _ _ oZ j m hj hjo hm h t z
      obtain rfl : m = a ∘ Prod.map id j := funext fun p => (h p).symm
      exact Manifold.Orientation.PreservesAt.of_comp_right (j := Prod.map id j) (w := (t, z))
        (Manifold.Orientation.Preserves.prodMap
          (Manifold.Orientation.Preserves.id BordismB.halfLine) hjo mdifferentiable_id
          (hj.mdifferentiable hn) (t, z)) (hm (t, z)) ((hld _).mdifferentiableAt hn)
        ((mdifferentiable_id.prodMap (hj.mdifferentiable hn)) (t, z))
    rintro ⟨t, x⟩
    rcases P.cover x with ⟨c, z, rfl⟩ | ⟨b, s, rfl⟩
    · exact key (P.isLocalDiffeomorph_circle c) (P.preserves_circle c)
        (M.preserves_circleCollar (f c)) (fun p => hc p.1 c p.2) t z
    · exact key (P.isLocalDiffeomorph_interval b) (P.preserves_interval b)
        (M.preserves_intervalCollar (g b)) (fun p => hb p.1 b p.2) t s

end Ends

section Bordism

variable {γ₀ α₀ γ α γ' α' : Type} (M : MarkedSurface γ₀ α₀) {X Y : CompactOrientedCurve}
  (P : CurvePieces X.orientation γ α) (R : CurvePieces (-Y.orientation) γ' α')

/-- A marked surface is that of a cobordism between any two curves with pieces of these numbers,
the marks being renamed. -/
theorem exists_bordism_hasDatum [Finite α₀] (σ : γ ⊕ γ' ≃ γ₀) (τ : α ⊕ α' ≃ α₀)
    {d : SurfaceDatum.{0, 0, 0} γ₀ α₀} (h : M.HasDatum d) : ∃ W : OpenClosedBordism X Y,
      (MarkedSurface.ofBordism W P R).HasDatum (d.relabel σ.symm τ.symm) := by
  obtain ⟨a, ha, hai, hao, hac, hab⟩ := exists_endCollar M P (f := σ ∘ Sum.inl) (g := τ ∘ Sum.inl)
    (σ.injective.comp Sum.inl_injective) (τ.injective.comp Sum.inl_injective)
  obtain ⟨b, hb, hbi, hbo, hbc, hbb⟩ := exists_endCollar M R (f := σ ∘ Sum.inr) (g := τ ∘ Sum.inr)
    (σ.injective.comp Sum.inr_injective) (τ.injective.comp Sum.inr_injective)
  have hdisj : Disjoint (range a) (range b) := by
    rw [Set.disjoint_left]
    rintro _ ⟨⟨t, x⟩, rfl⟩ ⟨⟨t', y⟩, h⟩
    have hσ : ∀ c c', σ (.inl c) ≠ σ (.inr c') := fun c c' h => Sum.inl_ne_inr (σ.injective h)
    have hτ : ∀ c c', τ (.inl c) ≠ τ (.inr c') := fun c c' h => Sum.inl_ne_inr (τ.injective h)
    rcases P.cover x with ⟨c, z, rfl⟩ | ⟨i, s, rfl⟩ <;>
      rcases R.cover y with ⟨c', z', rfl⟩ | ⟨i', s', rfl⟩ <;>
      simp only [hac, hab, hbc, hbb, comp_apply] at h
    · exact Set.disjoint_left.1 (M.disjoint_circle (hσ c c')) ⟨_, rfl⟩ ⟨_, h⟩
    · exact Set.disjoint_left.1 (M.disjoint_circle_interval _ _) ⟨_, rfl⟩ ⟨_, h⟩
    · exact Set.disjoint_left.1 (M.disjoint_circle_interval _ _) ⟨_, h⟩ ⟨_, rfl⟩
    · exact Set.disjoint_left.1 (M.disjoint_interval (hτ i i')) ⟨_, rfl⟩ ⟨_, h⟩
  have hend : ∀ s : Icc (0 : ℝ) 1, s = 0 ∨ s = 1 → (𝓡∂ 1).IsBoundaryPoint s := fun s hs => by
    show s ∈ (𝓡∂ 1).boundary (Icc (0 : ℝ) 1)
    rw [boundary_Icc]
    exact hs
  let W : OpenClosedBordism X Y :=
    { carrier := M.carrier
      orientation := M.orientation
      inEnd := fun x => a (Manifold.halfLineMk 0, x)
      outEnd := fun y => b (Manifold.halfLineMk 0, y)
      exists_collars := by
        refine ⟨a, b, ⟨ha, hai, hao, fun _ => rfl⟩, ⟨hb, hbi, ?_, fun _ => rfl⟩, hdisj⟩
        rw [Manifold.Orientation.prod_neg] at hbo
        exact Manifold.Orientation.neg_preserves_iff.1 hbo
      corner_mem := by
        intro w hw
        obtain ⟨i, ⟨t, s⟩, hp, rfl⟩ := M.corner_mem w hw
        have ht : t = Manifold.halfLineMk 0 := by
          refine Manifold.halfLine_ext
            (Eq.trans ?_ (Manifold.halfLineCoord_mk_of_nonneg le_rfl).symm)
          exact hp.elim (congrArg Complex.im) (congrArg Complex.im)
        have hs : s = 0 ∨ s = 1 := hp.imp (fun h => Subtype.ext (congrArg Complex.re h))
          fun h => Subtype.ext (congrArg Complex.re h)
        subst ht
        obtain ⟨i | i, rfl⟩ := τ.surjective i
        · exact Or.inl ⟨P.interval i s,
            ((P.isLocalDiffeomorph_interval i s).isBoundaryPoint_iff (by simp)).1 (hend s hs),
            hab _ _ _⟩
        · exact Or.inr ⟨R.interval i s,
            ((R.isLocalDiffeomorph_interval i s).isBoundaryPoint_iff (by simp)).1 (hend s hs),
            hbb _ _ _⟩ }
  refine ⟨W, h.map (M' := MarkedSurface.ofBordism W P R) (Homeomorph.refl M.carrier) _ _
    (fun _ => Iff.rfl) (fun c => ?_) fun i s => ?_⟩
  · obtain ⟨c | c, rfl⟩ := σ.surjective c <;> rw [σ.symm_apply_apply]
    · refine (image_id _).trans (congrArg range (funext fun z => ?_))
      exact ((MarkedSurface.circleEnd_ofBordism_inl W P R c z).trans (hac _ _ _)).symm
    · refine (image_id _).trans (congrArg range (funext fun z => ?_))
      exact ((MarkedSurface.circleEnd_ofBordism_inr W P R c z).trans (hbc _ _ _)).symm
  · obtain ⟨i | i, rfl⟩ := τ.surjective i <;> rw [τ.symm_apply_apply]
    · exact ((MarkedSurface.intervalEnd_ofBordism_inl W P R i s).trans (hab _ _ _)).symm
    · exact ((MarkedSurface.intervalEnd_ofBordism_inr W P R i s).trans (hbb _ _ _)).symm

/-- Every datum is that of a cobordism between any two curves with its pieces. -/
theorem exists_hasDatum [Finite γ] [Finite γ'] [Finite α] [Finite α']
    (d : SurfaceDatum.{0, 0, 0} (γ ⊕ γ') (α ⊕ α')) : ∃ W : OpenClosedBordism X Y,
      (MarkedSurface.ofBordism W P R).HasDatum d := by
  have htop : OpenClosedWord.IsTensorClosed ⊤ :=
    { toIsMultiplicative := inferInstance
      tensor := fun _ _ _ _ _ _ _ _ => trivial
      eqToHom := fun _ _ _ => trivial
      braiding := fun _ _ => trivial }
  obtain ⟨m, ⟨ec⟩, ⟨ea⟩⟩ := OpenClosedWord.exists_word (γ ⊕ γ') (α ⊕ α')
  obtain ⟨f, -, V, -, hV⟩ := (OpenClosedWord.planarGenerators.isGluingClosed_hasStates htop
    fun _ _ _ _ => trivial).of_finite d m ec ea
  obtain ⟨W, hW⟩ := exists_bordism_hasDatum _ P R (OpenClosedWord.stateCircles ec)
    (OpenClosedWord.stateIntervals ea) hV
  refine ⟨W, hW.of_iso ((SurfaceDatum.relabelTransIso d _ _ _ _).trans ?_)⟩
  rw [Equiv.self_trans_symm, Equiv.self_trans_symm]
  exact ⟨Equiv.refl _, fun _ => rfl, fun _ => rfl, Equiv.ext fun _ => rfl, fun _ => rfl,
    fun _ => rfl⟩

end Bordism

/-- **Every record is that of a cobordism**, between any two curves drawn as the smoothings
prescribe. -/
theorem exists_isRecord {k : ℕ} {O O' : Smoothing k} {X Y : CompactOrientedCurve}
    (P : Drawing O X) (Q : Drawing O' Y) (C : Cobordism O O') :
    ∃ W : OpenClosedBordism X Y, HasSides W P Q ∧ IsRecord W P Q C := by
  obtain ⟨d, hd⟩ := exists_describes C
  obtain ⟨W, hW⟩ := exists_hasDatum P Q.reverse d
  exact ⟨W, (hasSides_and_isRecord_iff hW).2 hd⟩

/-- Every smoothing is drawn as a curve. -/
theorem exists_drawing {k : ℕ} (O : Smoothing k) :
    ∃ X : CompactOrientedCurve, Nonempty (Drawing O X) := by
  obtain ⟨m, ⟨ec⟩, ⟨ea⟩⟩ := OpenClosedWord.exists_word O.Loop (Start k)
  let P := CurvePieces.ofSeq m.seq
  exact ⟨CompactOrientedCurve.ofSeq m.seq,
    ⟨{  circle := P.circle ∘ ec
        interval := P.interval ∘ ea
        isLocalDiffeomorph_circle := fun c => P.isLocalDiffeomorph_circle (ec c)
        isLocalDiffeomorph_interval := fun a => P.isLocalDiffeomorph_interval (ea a)
        injective_circle := fun c => P.injective_circle (ec c)
        injective_interval := fun a => P.injective_interval (ea a)
        preserves_circle := fun c => P.preserves_circle (ec c)
        preserves_interval := fun a => P.preserves_interval (ea a)
        disjoint_circle := fun _ _ h => P.disjoint_circle (ec.injective.ne h)
        disjoint_interval := fun _ _ h => P.disjoint_interval (ea.injective.ne h)
        disjoint_circle_interval := fun c a => P.disjoint_circle_interval (ec c) (ea a)
        cover := fun x => (P.cover x).imp (fun ⟨c, hc⟩ => ⟨ec.symm c, by simpa using hc⟩)
          fun ⟨a, ha⟩ => ⟨ea.symm a, by simpa using ha⟩ }⟩⟩

end Checks.AbstractCobordism
